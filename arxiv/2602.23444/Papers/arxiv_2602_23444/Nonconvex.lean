module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang and Alp Yurtsever,
"Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization",
arXiv:2602.23444 (v1), https://arxiv.org/abs/2602.23444. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2602_23444.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Holder

/-!
# Nonconvex Stationarity and Polyak–Łojasiewicz Convergence of Generalized SGDM

Momentum second-moment bounds, sublinear stationarity convergence for smooth nonconvex objectives,
Polyak–Łojasiewicz (PL) structural bridges and smooth nonconvex witnesses, and linear function-gap
convergence to a stochastic-variance neighborhood under the Polyak–Łojasiewicz condition for
constant-parameter generalized stochastic gradient descent with momentum (G-SGDM), formalizing
Section 5 of Zimeng Wang and Alp Yurtsever, *Generalized Stochastic Gradient Descent with Momentum
Methods for Smooth Optimization* (`arXiv:2602.23444v1`).

## Main declarations

* `Papers.arxiv_2602_23444.integral_norm_gsgdmConstMomentum_sq_le`: unconditional second-moment
  bound on the constant-parameter momentum sequence `m_k` in terms of geometrically discounted
  expected squared gradient norms and `σ ^ 2`.
* `Papers.arxiv_2602_23444.integral_apply_gsgdmAuxW_succ_le`: one-step expected objective descent
  along the auxiliary sequence `w_k` for constant-parameter generalized SGDM.
* `Papers.arxiv_2602_23444.avg_grad_norm_sq_nonconvex_const`,
  `Papers.arxiv_2602_23444.avg_grad_norm_sq_nonconvex_heavyBall`: `O(1 / t)` average expected
  squared gradient norm bounds for general smooth nonconvex objectives and the heavy-ball (`γ = 0`)
  specialization.
* `Papers.arxiv_2602_23444.isPolyakLojasiewicz_gradient_of_strongConvexOn`,
  `Papers.arxiv_2602_23444.gradient_plNonconvexWitness`,
  `Papers.arxiv_2602_23444.isLSmooth_plNonconvexWitness`,
  `Papers.arxiv_2602_23444.isPolyakLojasiewicz_gradient_plNonconvexWitness`,
  `Papers.arxiv_2602_23444.le_of_isLSmooth_of_isPolyakLojasiewicz`: strong convexity implies the
  Polyak–Łojasiewicz condition, global smoothness and PL dominance of the nonconvex scalar witness
  `x ↦ x ^ 2 + 3 * sin x ^ 2`, and automatic `μ ≤ L` comparison on nonconstant objectives.
* `Papers.arxiv_2602_23444.gsgdmPlLyapunov`, `Papers.arxiv_2602_23444.plStepBound`,
  `Papers.arxiv_2602_23444.le_plStepBound_iff`: accumulated-gradient Lyapunov functional and
  totalization-safe step-size bound (guarding `β = 0`).
* `Papers.arxiv_2602_23444.suboptimality_pl_const`,
  `Papers.arxiv_2602_23444.suboptimality_pl_const_min`,
  `Papers.arxiv_2602_23444.suboptimality_pl_heavyBall`: linear convergence of expected auxiliary
  suboptimality `∫ ω, (f (w_{t + 1} ω) - fStar) ∂P` to a variance neighborhood under the PL
  condition, for `β ∈ [0, 1)`, `β ∈ (0, 1)`, and the heavy-ball (`γ = 0`) specialization.

## Source correspondence

From `main.tex`, Section 5:

* `\label{lem:m-var}` (`\eqref{eq:m-bd-1}`–`\eqref{eq:m-bd-4}`):
  `Papers.arxiv_2602_23444.integral_norm_gsgdmConstMomentum_sq_le`.
* `\label{thm:nc}` (`\eqref{eq:nc-1}`–`\eqref{eq:nc-7}`):
  `Papers.arxiv_2602_23444.integral_apply_gsgdmAuxW_succ_le`,
  `Papers.arxiv_2602_23444.avg_grad_norm_sq_nonconvex_const`.
* `\eqref{eq:pl-condition}` and surrounding discussion:
  `TauCeti.IsPolyakLojasiewicz`, `TauCeti.plNonconvexWitness`,
  `TauCeti.not_convexOn_plNonconvexWitness`,
  `Papers.arxiv_2602_23444.isPolyakLojasiewicz_gradient_of_strongConvexOn`,
  `Papers.arxiv_2602_23444.gradient_plNonconvexWitness`,
  `Papers.arxiv_2602_23444.isLSmooth_plNonconvexWitness`,
  `Papers.arxiv_2602_23444.isPolyakLojasiewicz_gradient_plNonconvexWitness`,
  `Papers.arxiv_2602_23444.le_of_isLSmooth_of_isPolyakLojasiewicz`.
* `\eqref{def:varphi}`: `Papers.arxiv_2602_23444.gsgdmPlLyapunov`,
  `Papers.arxiv_2602_23444.gsgdmPlLyapunov_def`, `Papers.arxiv_2602_23444.gsgdmPlLyapunov_one`,
  `Papers.arxiv_2602_23444.gsgdmPlLyapunov_succ_of_one_le`.
* `\label{thm:pl}` (`\eqref{eq:pl-lr}`, `\eqref{def:C}`–`\eqref{eq:pl-6}`):
  `Papers.arxiv_2602_23444.plStepBound`, `Papers.arxiv_2602_23444.le_plStepBound_iff`,
  `Papers.arxiv_2602_23444.suboptimality_pl_const`,
  `Papers.arxiv_2602_23444.suboptimality_pl_const_min`.
* Concluding remark (`\eqref{eq:liu-1}`, `\eqref{eq:liu-2}`):
  `Papers.arxiv_2602_23444.avg_grad_norm_sq_nonconvex_heavyBall`,
  `Papers.arxiv_2602_23444.suboptimality_pl_heavyBall`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_2602_23444

/-! ### Algebraic and summation helpers -/

private lemma norm_add_sq_le_two_mul_add_two_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_sq_real u v
  have h2 := norm_sub_sq_real u v
  have h3 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  linarith

private lemma sq_sum_mul_le_sum_mul_sum_sq {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) :
    (∑ j ∈ s, w j * a j) ^ 2 ≤ (∑ j ∈ s, w j) * ∑ j ∈ s, w j * a j ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp : ∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i - a j) ^ 2 =
      2 * ((∑ j ∈ s, w j) * (∑ j ∈ s, w j * a j ^ 2) - (∑ j ∈ s, w j * a j) ^ 2) := by
    have h1 : (∑ i ∈ s, w i * a i ^ 2) * (∑ j ∈ s, w j) =
        ∑ i ∈ s, ∑ j ∈ s, w i * a i ^ 2 * w j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum s _ _
    have h2 : (∑ i ∈ s, w i) * (∑ j ∈ s, w j * a j ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s, w i * (w j * a j ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum s _ _
    have h3 : (∑ i ∈ s, w i * a i) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, (w i * a i) * (w j * a j) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum s _ _
    have hlin : 2 * ((∑ j ∈ s, w j) * (∑ j ∈ s, w j * a j ^ 2) - (∑ j ∈ s, w j * a j) ^ 2) =
        (∑ i ∈ s, w i * a i ^ 2) * (∑ j ∈ s, w j) +
          (∑ i ∈ s, w i) * (∑ j ∈ s, w j * a j ^ 2) -
          2 * (∑ i ∈ s, w i * a i) ^ 2 := by ring
    rw [hlin, h1, h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma sum_Icc_pow_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, r ^ (k - j)) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  induction k with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    positivity
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.sub_self, pow_zero]
    have hshift : ∑ j ∈ Finset.Icc 1 n, r ^ (n + 1 - j) =
        r * ∑ j ∈ Finset.Icc 1 n, r ^ (n - j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.succ_sub (Finset.mem_Icc.mp hj).2, pow_succ']
    rw [hshift]
    have hstep : r * (∑ j ∈ Finset.Icc 1 n, r ^ (n - j)) + 1 ≤ r * (1 / (1 - r)) + 1 := by
      linarith [mul_le_mul_of_nonneg_left ih hr0]
    have hident : r * (1 / (1 - r)) + 1 = 1 / (1 - r) := by
      have hne : 1 - r ≠ 0 := h1r.ne'
      field_simp
      ring
    linarith

private lemma double_sum_Icc_pow_pred_eq (β : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    (1 - β) * (∑ k ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * a j) +
        (∑ j ∈ Finset.Icc 1 t, β ^ (t - j) * a j) =
      ∑ k ∈ Finset.Icc 1 t, a k := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [Finset.sum_Icc_succ_top hn1, Nat.add_sub_cancel, Finset.sum_Icc_succ_top hn1,
      Nat.sub_self, pow_zero, one_mul, Finset.sum_Icc_succ_top hn1]
    have hshift : ∑ j ∈ Finset.Icc 1 n, β ^ (n + 1 - j) * a j =
        β * ∑ j ∈ Finset.Icc 1 n, β ^ (n - j) * a j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.succ_sub (Finset.mem_Icc.mp hj).2, pow_succ', mul_assoc]
    rw [hshift]
    linarith

private lemma double_sum_Icc_pow_pred_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {a : ℕ → ℝ}
    (ha : ∀ j, 1 ≤ j → 0 ≤ a j) (t : ℕ) :
    (∑ k ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * a j) ≤
      1 / (1 - β) * ∑ k ∈ Finset.Icc 1 t, a k := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hrem : 0 ≤ ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) * a j :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (pow_nonneg hβ0 _) (ha j (Finset.mem_Icc.mp hj).1)
  have heq := double_sum_Icc_pow_pred_eq β a t
  have hle : (1 - β) *
      (∑ k ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * a j) ≤
      ∑ k ∈ Finset.Icc 1 t, a k := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr h1β.le)
  rwa [← mul_assoc, one_div_mul_cancel h1β.ne', one_mul] at hmul

private lemma sum_Icc_succ_sub (F : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (∑ k ∈ Finset.Icc 1 t, (F (k + 1) - F k)) = F (t + 1) - F 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  induction m with
  | zero => simp
  | succ n ih =>
    have hprev := ih (Nat.le_add_left 1 n)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), hprev]
    ring

private lemma affine_rec_le_pow_add_div {u : ℕ → ℝ} {q ξ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hξ : 0 ≤ ξ) (hstep : ∀ k, 1 ≤ k → u (k + 1) ≤ q * u k + ξ) (t : ℕ) :
    u (t + 1) ≤ q ^ t * u 1 + ξ / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction t with
  | zero =>
    rw [pow_zero, one_mul]
    linarith [div_nonneg hξ h1q.le]
  | succ n ih =>
    have hs := hstep (n + 1) (Nat.le_add_left 1 n)
    have hmul : q * u (n + 1) ≤ q * (q ^ n * u 1 + ξ / (1 - q)) :=
      mul_le_mul_of_nonneg_left ih hq0
    have halg : q * (q ^ n * u 1 + ξ / (1 - q)) + ξ = q ^ (n + 1) * u 1 + ξ / (1 - q) := by
      have hne : 1 - q ≠ 0 := h1q.ne'
      rw [pow_succ']
      field_simp
      ring
    linarith

/-! ### Momentum second-moment bound -/

private lemma integrable_sum_finset {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ j ∈ s, Integrable (F j) P) :
    Integrable (fun ω ↦ ∑ j ∈ s, F j ω) P := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ j ∈ s, Integrable (F j) P) :
    (∫ ω, ∑ j ∈ s, F j ω ∂P) = ∑ j ∈ s, ∫ ω, F j ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hF a (Finset.mem_insert_self a s)
    have hs_int : ∀ j ∈ s, Integrable (F j) P :=
      fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ s, F j ω) P := integrable_sum_finset s hs_int
    have hfn : (fun ω ↦ ∑ j ∈ insert a s, F j ω) = fun ω ↦ F a ω + ∑ j ∈ s, F j ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfn, integral_add ha_int hsum_int, ih hs_int, Finset.sum_insert ha]

private lemma memLp_sum_smul_stochGradNoise {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} {L σ : ℝ} {β γ η : ℕ → ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (hso : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) (c : ℕ → ℝ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 ≤ j) :
    MemLp (fun ω ↦ ∑ j ∈ s, c j • stochGradNoise f β γ η x₁ g j ω) 2 P := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact MemLp.zero'
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hso.memLp_stochGradNoise (hs a (Finset.mem_insert_self a s))).const_smul (c a)).add
      (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))

private lemma integral_norm_sum_smul_stochGradNoise_sq_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} {L σ : ℝ} {β γ η : ℕ → ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (hso : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) (c : ℕ → ℝ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 ≤ j) :
    ∫ ω, ‖∑ j ∈ s, c j • stochGradNoise f β γ η x₁ g j ω‖ ^ 2 ∂P =
      ∑ j ∈ s, c j ^ 2 * ∫ ω, ‖stochGradNoise f β γ η x₁ g j ω‖ ^ 2 ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
    have hs1 : ∀ j ∈ s, 1 ≤ j := fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
    let u : Ω → E := fun ω ↦ c a • stochGradNoise f β γ η x₁ g a ω
    let v : Ω → E := fun ω ↦ ∑ j ∈ s, c j • stochGradNoise f β γ η x₁ g j ω
    have hu_L2 : MemLp u 2 P := (hso.memLp_stochGradNoise ha1).const_smul (c a)
    have hv_L2 : MemLp v 2 P := memLp_sum_smul_stochGradNoise hso c s hs1
    have hu_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P := hu_L2.integrable_norm_pow (by norm_num)
    have hv_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P := hv_L2.integrable_norm_pow (by norm_num)
    have huv_int : Integrable (fun ω ↦ 2 * ⟪u ω, v ω⟫_ℝ) P :=
      (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hu_L2 hv_L2)).const_mul 2
    have huuv_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫_ℝ) P := hu_int.add huv_int
    have hexp : (fun ω ↦ ‖∑ j ∈ insert a s, c j • stochGradNoise f β γ η x₁ g j ω‖ ^ 2) =
        fun ω ↦ (‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫_ℝ) + ‖v ω‖ ^ 2 := by
      ext ω
      rw [Finset.sum_insert ha, norm_add_sq_real]
    have horth : ∫ ω, ⟪u ω, v ω⟫_ℝ ∂P = 0 := by
      have hinner_eq : (fun ω ↦ ⟪u ω, v ω⟫_ℝ) = fun ω ↦
          ∑ j ∈ s, (c a * c j) *
            ⟪stochGradNoise f β γ η x₁ g a ω, stochGradNoise f β γ η x₁ g j ω⟫_ℝ := by
        ext ω
        simp only [u, v, inner_sum, real_inner_smul_left, real_inner_smul_right]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner_eq, integral_sum_finset s]
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have haj : a ≠ j := fun heq ↦ ha (heq ▸ hj)
        rw [integral_const_mul,
          hso.integral_inner_stochGradNoise_ne_eq_zero ha1 (hs1 j hj) haj, mul_zero]
      · intro j hj
        exact (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1
          (hso.memLp_stochGradNoise ha1) (hso.memLp_stochGradNoise (hs1 j hj)))).const_mul _
    have hu_norm : ∫ ω, ‖u ω‖ ^ 2 ∂P =
        c a ^ 2 * ∫ ω, ‖stochGradNoise f β γ η x₁ g a ω‖ ^ 2 ∂P := by
      have hpoint : (fun ω ↦ ‖u ω‖ ^ 2) =
          fun ω ↦ c a ^ 2 * ‖stochGradNoise f β γ η x₁ g a ω‖ ^ 2 := by
        ext ω
        simp only [u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hpoint, integral_const_mul]
    rw [hexp, integral_add huuv_int hv_int, integral_add hu_int huv_int,
      integral_const_mul, horth, mul_zero, add_zero, hu_norm, ih hs1, Finset.sum_insert ha]

section MomentumVariance

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Second-moment upper bound on the constant-parameter generalized SGDM momentum sequence `m_k`
under a filtered unbiased bounded-variance stochastic gradient oracle with `β ∈ [0, 1)`. -/
theorem integral_norm_gsgdmConstMomentum_sq_le
    {f : E → ℝ} {L σ β γ η : ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (hβ : β ∈ Set.Ico 0 1) (k : ℕ) :
    ∫ ω, ‖gsgdmConstMomentum β (fun j ↦ g j ω) k‖ ^ 2 ∂P ≤
      2 * (1 - β) * ∑ j ∈ Finset.Icc 1 k,
          β ^ (k - j) * ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2 ∂P +
        2 * (1 - β) / (1 + β) * σ ^ 2 := by
  have hso := horacle.isStochasticGradOracle
  obtain ⟨hβ0, hβ1⟩ := hβ
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1pβ : 0 < 1 + β := by linarith
  let gradX : ℕ → Ω → E :=
    fun j ω ↦ gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)
  let ε : ℕ → Ω → E := stochGradNoise f (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g
  let B : Ω → E := fun ω ↦ ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) • ε j ω
  have hgrad_int : ∀ j, Integrable (fun ω ↦ ‖gradX j ω‖ ^ 2) P := fun j ↦ by
    simpa only [gradX, gsgdmConstIter_eq] using
      (hso.memLp_gradient_gsgdmIter j).integrable_norm_pow (by norm_num)
  have hm_int : Integrable (fun ω ↦ ‖gsgdmConstMomentum β (fun j ↦ g j ω) k‖ ^ 2) P := by
    simpa only [gsgdmConstMomentum_eq] using
      (hso.memLp_gsgdmMomentum k).integrable_norm_pow (by norm_num)
  have hB_int : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P :=
    (memLp_sum_smul_stochGradNoise hso (fun j ↦ β ^ (k - j)) (Finset.Icc 1 k)
      fun j hj ↦ (Finset.mem_Icc.mp hj).1).integrable_norm_pow (by norm_num)
  have hpoint : ∀ ω : Ω, ‖gsgdmConstMomentum β (fun j ↦ g j ω) k‖ ^ 2 ≤
      2 * (1 - β) * (∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ‖gradX j ω‖ ^ 2) +
        2 * (1 - β) ^ 2 * ‖B ω‖ ^ 2 := fun ω ↦ by
    let A : E := ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) • gradX j ω
    have hsplit : (∑ j ∈ Finset.Icc 1 k, β ^ (k - j) • g j ω) = A + B ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_add]
      congr 1
      simp [gradX, ε, gsgdmConstIter_eq]
    have hm_norm : ‖gsgdmConstMomentum β (fun j ↦ g j ω) k‖ ^ 2 ≤
        2 * (1 - β) ^ 2 * ‖A‖ ^ 2 + 2 * (1 - β) ^ 2 * ‖B ω‖ ^ 2 := by
      rw [gsgdmConstMomentum_eq_sum, hsplit, norm_smul, Real.norm_of_nonneg h1β.le, mul_pow]
      have hy := norm_add_sq_le_two_mul_add_two_mul A (B ω)
      nlinarith [sq_nonneg (1 - β)]
    have hA_tri : ‖A‖ ≤ ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ‖gradX j ω‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ0 _)]
    have hA_sq : ‖A‖ ^ 2 ≤
        (1 / (1 - β)) * ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ‖gradX j ω‖ ^ 2 := by
      have hsq1 : ‖A‖ ^ 2 ≤ (∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ‖gradX j ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hA_tri 2
      have hcs := sq_sum_mul_le_sum_mul_sum_sq (Finset.Icc 1 k) (fun j ↦ β ^ (k - j))
        (fun j ↦ ‖gradX j ω‖) (fun j _ ↦ pow_nonneg hβ0 _)
      have hgeom := sum_Icc_pow_sub_le hβ0 hβ1 k
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ‖gradX j ω‖ ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hβ0 _) (sq_nonneg _)
      exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right hgeom hsum_nn))
    have hA_scaled : 2 * (1 - β) ^ 2 * ‖A‖ ^ 2 ≤
        2 * (1 - β) * ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ‖gradX j ω‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hA_sq (by positivity : 0 ≤ 2 * (1 - β) ^ 2)
      have hc : 2 * (1 - β) ^ 2 * (1 / (1 - β)) = 2 * (1 - β) := by
        have hne : 1 - β ≠ 0 := h1β.ne'
        field_simp
      rwa [← mul_assoc, hc] at hmul
    linarith
  have hsum_int :
      Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ‖gradX j ω‖ ^ 2) P :=
    integrable_sum_finset _ fun j _ ↦ (hgrad_int j).const_mul _
  have h1_int : Integrable
      (fun ω ↦ 2 * (1 - β) * ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ‖gradX j ω‖ ^ 2) P :=
    hsum_int.const_mul (2 * (1 - β))
  have h2_int : Integrable (fun ω ↦ 2 * (1 - β) ^ 2 * ‖B ω‖ ^ 2) P :=
    hB_int.const_mul (2 * (1 - β) ^ 2)
  have hrhs_int : Integrable (fun ω ↦
      2 * (1 - β) * (∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ‖gradX j ω‖ ^ 2) +
        2 * (1 - β) ^ 2 * ‖B ω‖ ^ 2) P := h1_int.add h2_int
  have hint_le := integral_mono hm_int hrhs_int hpoint
  rw [integral_add h1_int h2_int, integral_const_mul,
    integral_sum_finset _ (fun j _ ↦ (hgrad_int j).const_mul _)] at hint_le
  have hsum_pull : (∑ j ∈ Finset.Icc 1 k, ∫ ω, β ^ (k - j) * ‖gradX j ω‖ ^ 2 ∂P) =
      ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) * ∫ ω, ‖gradX j ω‖ ^ 2 ∂P :=
    Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hsum_pull, integral_const_mul] at hint_le
  have hB_bound : 2 * (1 - β) ^ 2 * (∫ ω, ‖B ω‖ ^ 2 ∂P) ≤ 2 * (1 - β) / (1 + β) * σ ^ 2 := by
    have hB_eq := integral_norm_sum_smul_stochGradNoise_sq_eq hso (fun j ↦ β ^ (k - j))
      (Finset.Icc 1 k) fun j hj ↦ (Finset.mem_Icc.mp hj).1
    have hB_le1 : (∫ ω, ‖B ω‖ ^ 2 ∂P) ≤
        (∑ j ∈ Finset.Icc 1 k, (β ^ 2) ^ (k - j)) * σ ^ 2 := by
      rw [hB_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [pow_right_comm β 2 (k - j)]
      exact mul_le_mul_of_nonneg_left
        (hso.integral_norm_stochGradNoise_sq_le (Finset.mem_Icc.mp hj).1) (by positivity)
    have hβ2_lt : β ^ 2 < 1 := by nlinarith
    have hgeom2 := sum_Icc_pow_sub_le (sq_nonneg β) hβ2_lt k
    have hB_le2 : (∫ ω, ‖B ω‖ ^ 2 ∂P) ≤ 1 / (1 - β ^ 2) * σ ^ 2 :=
      hB_le1.trans (mul_le_mul_of_nonneg_right hgeom2 (sq_nonneg σ))
    have hmul := mul_le_mul_of_nonneg_left hB_le2 (by positivity : 0 ≤ 2 * (1 - β) ^ 2)
    have halg : 2 * (1 - β) ^ 2 * (1 / (1 - β ^ 2) * σ ^ 2) =
        2 * (1 - β) / (1 + β) * σ ^ 2 := by
      have h1 : 1 - β ≠ 0 := h1β.ne'
      have h2 : 1 + β ≠ 0 := h1pβ.ne'
      have h3 : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
      rw [h3]
      field_simp
    rwa [halg] at hmul
  linarith

end MomentumVariance

/-! ### Nonconvex stationarity convergence -/

section NonconvexStationarity

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma inner_gradient_gsgdmAuxW_ge {f : E → ℝ} {L β γ η : ℝ}
    (hsmooth : IsLSmooth L f) (hβ1 : β < 1) (hγη : 0 < γ + η)
    (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    -(β ^ 2 * L * η ^ 2 / (4 * (1 - β) * (γ + η)) * ‖gsgdmConstMomentum β g (k - 1)‖ ^ 2) +
        (1 - L * (γ + η) / (1 - β)) * ‖gradient f (gsgdmConstIter β γ η x₁ g k)‖ ^ 2 ≤
      ⟪gradient f (gsgdmAuxW β γ η x₁ g k), gradient f (gsgdmConstIter β γ η x₁ g k)⟫_ℝ := by
  have hL : 0 < L := hsmooth.pos
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let wCur : E := gsgdmAuxW β γ η x₁ g k
  let xCur : E := gsgdmConstIter β γ η x₁ g k
  let mPrev : E := gsgdmConstMomentum β g (k - 1)
  let ρ : ℝ := (1 - β) / (2 * L * (γ + η))
  have hρ : 0 < ρ := by positivity
  let u : E := gradient f wCur - gradient f xCur
  let v : E := gradient f xCur
  have hsplit_in : ⟪gradient f wCur, gradient f xCur⟫_ℝ = ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
    have hw : gradient f wCur = u + v := by simp [u, v]
    rw [hw, inner_add_left, real_inner_self_eq_norm_sq]
  have hsq_nn : 0 ≤ ρ ^ 2 * ‖u‖ ^ 2 + 2 * ρ * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
    have h0 : 0 ≤ ‖ρ • u + v‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow,
      real_inner_smul_left] at h0
    linarith
  have huv : -(ρ / 2 * ‖u‖ ^ 2 + 1 / (2 * ρ) * ‖v‖ ^ 2) ≤ ⟪u, v⟫_ℝ := by
    have h2ρ : 0 < 2 * ρ := by positivity
    have hdiv := div_le_iff₀ h2ρ |>.mpr (by linarith : -(ρ ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      ⟪u, v⟫_ℝ * (2 * ρ))
    have halg : -(ρ ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) / (2 * ρ) =
        -(ρ / 2 * ‖u‖ ^ 2 + 1 / (2 * ρ) * ‖v‖ ^ 2) := by
      have hρ0 : ρ ≠ 0 := hρ.ne'
      field_simp
    rwa [halg] at hdiv
  have hlip : ‖u‖ ^ 2 ≤ L ^ 2 * ‖wCur - xCur‖ ^ 2 := by
    have hl := hsmooth.lipschitz_gradient xCur wCur
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hl 2
    rwa [mul_pow] at h1
  have hwx : ‖wCur - xCur‖ ^ 2 = (β * η / (1 - β)) ^ 2 * ‖mPrev‖ ^ 2 := by
    have hsh := gsgdmAuxW_eq_iter_sub_momentum γ η hβ1.ne x₁ g hk
    have hsub : wCur - xCur = -((β * η / (1 - β)) • mPrev) := by
      dsimp only [wCur, xCur, mPrev]
      rw [hsh]
      abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hu_bd : ρ / 2 * ‖u‖ ^ 2 ≤
      β ^ 2 * L * η ^ 2 / (4 * (1 - β) * (γ + η)) * ‖mPrev‖ ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ ρ / 2)
    rw [hwx] at hm1
    have hc : ρ / 2 * (L ^ 2 * ((β * η / (1 - β)) ^ 2 * ‖mPrev‖ ^ 2)) =
        β ^ 2 * L * η ^ 2 / (4 * (1 - β) * (γ + η)) * ‖mPrev‖ ^ 2 := by
      dsimp only [ρ]
      have hne1 : 1 - β ≠ 0 := h1β.ne'
      have hne2 : L ≠ 0 := hL.ne'
      have hne3 : γ + η ≠ 0 := hγη.ne'
      field_simp
      ring
    rwa [hc] at hm1
  have hv_eq : 1 / (2 * ρ) = L * (γ + η) / (1 - β) := by
    dsimp only [ρ]
    have hne1 : 1 - β ≠ 0 := h1β.ne'
    have hne2 : L ≠ 0 := hL.ne'
    have hne3 : γ + η ≠ 0 := hγη.ne'
    field_simp
  rw [hv_eq] at huv
  dsimp only [wCur, xCur, mPrev, v] at hsplit_in huv hu_bd
  linarith

/-- One-step expected objective descent along the auxiliary sequence `gsgdmAuxW` for
constant-parameter generalized SGDM with `β ∈ [0, 1)` and `0 < γ + η`. -/
theorem integral_apply_gsgdmAuxW_succ_le
    {f : E → ℝ} {L σ β γ η : ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (hβ : β ∈ Set.Ico 0 1) (hγη : 0 < γ + η) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) (k + 1)) ∂P ≤
      ∫ ω, f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) ∂P +
        β ^ 2 * L * η ^ 2 / (4 * (1 - β)) *
          ∫ ω, ‖gsgdmConstMomentum β (fun j ↦ g j ω) (k - 1)‖ ^ 2 ∂P +
        L * (γ + η) ^ 2 / 2 * σ ^ 2 -
        (γ + η - L * (γ + η) ^ 2 / (1 - β) - L * (γ + η) ^ 2 / 2) *
          ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 ∂P := by
  have hso := horacle.isStochasticGradOracle
  have hsmooth := hso.isLSmooth
  have hL : 0 < L := hsmooth.pos
  obtain ⟨_, hβ1⟩ := hβ
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hβ_ne : β ≠ 1 := hβ1.ne
  let wNext : Ω → E := fun ω ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) (k + 1)
  let wCur : Ω → E := fun ω ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k
  let xCur : Ω → E := fun ω ↦ gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k
  let mPrev : Ω → E := fun ω ↦ gsgdmConstMomentum β (fun j ↦ g j ω) (k - 1)
  have hfwNext_int : Integrable (fun ω ↦ f (wNext ω)) P :=
    hsmooth.integrable_comp (horacle.memLp_gsgdmAuxW (k + 1))
  have hfwCur_int : Integrable (fun ω ↦ f (wCur ω)) P :=
    hsmooth.integrable_comp (horacle.memLp_gsgdmAuxW k)
  have hgradW_L2 : MemLp (fun ω ↦ gradient f (wCur ω)) 2 P :=
    hsmooth.memLp_gradient_comp (horacle.memLp_gsgdmAuxW k)
  have hgradW_meas : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradient f (wCur ω)) :=
    hsmooth.continuous_gradient.comp_stronglyMeasurable (horacle.stronglyMeasurable_gsgdmAuxW hk)
  have hg_L2 : MemLp (g k) 2 P := hso.memLp_grad hk
  have hinner_int : Integrable (fun ω ↦ ⟪gradient f (wCur ω), g k ω⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgradW_L2 hg_L2)
  have hg_norm_int : Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P :=
    hg_L2.integrable_norm_pow (by norm_num)
  have hdesc_pt : ∀ ω : Ω, f (wNext ω) ≤
      f (wCur ω) - (γ + η) * ⟪gradient f (wCur ω), g k ω⟫_ℝ +
        L * (γ + η) ^ 2 / 2 * ‖g k ω‖ ^ 2 := fun ω ↦ by
    have hub := hsmooth.apply_le_add_inner_add_half_norm_sq (wCur ω) (wNext ω)
    have hdiff : wNext ω - wCur ω = -((γ + η) • g k ω) := by
      dsimp only [wNext, wCur]
      rw [gsgdmAuxW_succ γ η hβ_ne x₁ (fun j ↦ g j ω) hk]
      abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hγη.le, mul_pow] at hub
    linarith
  have hdesc_exp : ∫ ω, f (wNext ω) ∂P ≤
      ∫ ω, f (wCur ω) ∂P - (γ + η) * (∫ ω, ⟪gradient f (wCur ω), g k ω⟫_ℝ ∂P) +
        L * (γ + η) ^ 2 / 2 * ∫ ω, ‖g k ω‖ ^ 2 ∂P := by
    have hd1 : Integrable (fun ω ↦ (γ + η) * ⟪gradient f (wCur ω), g k ω⟫_ℝ) P :=
      hinner_int.const_mul (γ + η)
    have hd2 : Integrable (fun ω ↦ f (wCur ω) - (γ + η) * ⟪gradient f (wCur ω), g k ω⟫_ℝ) P :=
      hfwCur_int.sub hd1
    have hd3 : Integrable (fun ω ↦ L * (γ + η) ^ 2 / 2 * ‖g k ω‖ ^ 2) P :=
      hg_norm_int.const_mul (L * (γ + η) ^ 2 / 2)
    have hd123 : Integrable (fun ω ↦
        f (wCur ω) - (γ + η) * ⟪gradient f (wCur ω), g k ω⟫_ℝ +
          L * (γ + η) ^ 2 / 2 * ‖g k ω‖ ^ 2) P := hd2.add hd3
    have hm := integral_mono hfwNext_int hd123 hdesc_pt
    rwa [integral_add hd2 hd3, integral_sub hfwCur_int hd1, integral_const_mul,
      integral_const_mul] at hm
  have htower : ∫ ω, ⟪gradient f (wCur ω), g k ω⟫_ℝ ∂P =
      ∫ ω, ⟪gradient f (wCur ω), gradient f (xCur ω)⟫_ℝ ∂P := by
    simpa only [xCur, gsgdmConstIter_eq] using
      hso.integral_inner_stochGrad_left_eq hk hgradW_meas hgradW_L2
  have hgradX_L2 : MemLp (fun ω ↦ gradient f (xCur ω)) 2 P := by
    simpa only [xCur, gsgdmConstIter_eq] using hso.memLp_gradient_gsgdmIter k
  have hgradX_int : Integrable (fun ω ↦ ‖gradient f (xCur ω)‖ ^ 2) P :=
    hgradX_L2.integrable_norm_pow (by norm_num)
  have hmPrev_int : Integrable (fun ω ↦ ‖mPrev ω‖ ^ 2) P := by
    simpa only [mPrev, gsgdmConstMomentum_eq] using
      (hso.memLp_gsgdmMomentum (k - 1)).integrable_norm_pow (by norm_num)
  have hinnerX_int : Integrable (fun ω ↦ ⟪gradient f (wCur ω), gradient f (xCur ω)⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgradW_L2 hgradX_L2)
  have hyoung_pt : ∀ ω : Ω,
      -(β ^ 2 * L * η ^ 2 / (4 * (1 - β) * (γ + η)) * ‖mPrev ω‖ ^ 2) +
        (1 - L * (γ + η) / (1 - β)) * ‖gradient f (xCur ω)‖ ^ 2 ≤
      ⟪gradient f (wCur ω), gradient f (xCur ω)⟫_ℝ := fun ω ↦
    inner_gradient_gsgdmAuxW_ge hsmooth hβ1 hγη x₁ (fun j ↦ g j ω) hk
  have hyoung_exp :
      -(β ^ 2 * L * η ^ 2 / (4 * (1 - β) * (γ + η)) * ∫ ω, ‖mPrev ω‖ ^ 2 ∂P) +
        (1 - L * (γ + η) / (1 - β)) * ∫ ω, ‖gradient f (xCur ω)‖ ^ 2 ∂P ≤
      ∫ ω, ⟪gradient f (wCur ω), gradient f (xCur ω)⟫_ℝ ∂P := by
    have hy1 : Integrable
        (fun ω ↦ -(β ^ 2 * L * η ^ 2 / (4 * (1 - β) * (γ + η)) * ‖mPrev ω‖ ^ 2)) P :=
      (hmPrev_int.const_mul _).neg
    have hy2 : Integrable (fun ω ↦ (1 - L * (γ + η) / (1 - β)) * ‖gradient f (xCur ω)‖ ^ 2) P :=
      hgradX_int.const_mul _
    have hy12 : Integrable (fun ω ↦
        -(β ^ 2 * L * η ^ 2 / (4 * (1 - β) * (γ + η)) * ‖mPrev ω‖ ^ 2) +
          (1 - L * (γ + η) / (1 - β)) * ‖gradient f (xCur ω)‖ ^ 2) P := hy1.add hy2
    have hm := integral_mono hy12 hinnerX_int hyoung_pt
    rwa [integral_add hy1 hy2, integral_neg, integral_const_mul, integral_const_mul] at hm
  have hmul_γη := mul_le_mul_of_nonneg_left hyoung_exp hγη.le
  have hscaled_in :
      -((γ + η) * ∫ ω, ⟪gradient f (wCur ω), gradient f (xCur ω)⟫_ℝ ∂P) ≤
        β ^ 2 * L * η ^ 2 / (4 * (1 - β)) * (∫ ω, ‖mPrev ω‖ ^ 2 ∂P) -
          (γ + η - L * (γ + η) ^ 2 / (1 - β)) * ∫ ω, ‖gradient f (xCur ω)‖ ^ 2 ∂P := by
    have hc : (γ + η) *
          (-(β ^ 2 * L * η ^ 2 / (4 * (1 - β) * (γ + η)) * ∫ ω, ‖mPrev ω‖ ^ 2 ∂P) +
            (1 - L * (γ + η) / (1 - β)) * ∫ ω, ‖gradient f (xCur ω)‖ ^ 2 ∂P) =
        -(β ^ 2 * L * η ^ 2 / (4 * (1 - β)) * ∫ ω, ‖mPrev ω‖ ^ 2 ∂P) +
          (γ + η - L * (γ + η) ^ 2 / (1 - β)) * ∫ ω, ‖gradient f (xCur ω)‖ ^ 2 ∂P := by
      have hne1 : 1 - β ≠ 0 := h1β.ne'
      have hne2 : γ + η ≠ 0 := hγη.ne'
      field_simp
    linarith
  have hg_sq : ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ (∫ ω, ‖gradient f (xCur ω)‖ ^ 2 ∂P) + σ ^ 2 := by
    simpa only [xCur, gsgdmConstIter_eq] using hso.integral_norm_stochGrad_sq_le hk
  have hg_scaled := mul_le_mul_of_nonneg_left hg_sq (by positivity : 0 ≤ L * (γ + η) ^ 2 / 2)
  rw [htower] at hdesc_exp
  linarith

/-- Sublinear `O(1 / t)` stationarity bound up to a variance neighborhood for constant-parameter
generalized SGDM on smooth (not necessarily convex) objectives bounded below by `fStar`, with
`β ∈ [0, 1)`, `γ ≥ 0`, `η > 0`, and `γ + η ≤ (1 - β) / (3 * L)`. -/
theorem avg_grad_norm_sq_nonconvex_const
    {f : E → ℝ} {fStar L σ β γ η : ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (hfStar : ∀ x : E, fStar ≤ f x)
    (hβ : β ∈ Set.Ico 0 1) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hγη : γ + η ≤ (1 - β) / (3 * L)) {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
        ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 ∂P ≤
      2 * (f x₁ - fStar) / ((γ + η) * t) +
        (β ^ 2 * L * η / (1 + β) + L * (γ + η)) * σ ^ 2 := by
  have hso := horacle.isStochasticGradOracle
  have hsmooth := hso.isLSmooth
  have hL : 0 < L := hsmooth.pos
  obtain ⟨hβ0, hβ1⟩ := hβ
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1pβ : 0 < 1 + β := by linarith
  have hγη_pos : 0 < γ + η := by linarith
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  let F : ℕ → ℝ := fun k ↦ ∫ ω, f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) ∂P
  let a : ℕ → ℝ :=
    fun k ↦ ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 ∂P
  let M : ℝ := γ + η - L * (γ + η) ^ 2 / (1 - β) - L * (γ + η) ^ 2 / 2
  have ha_nn : ∀ j : ℕ, 0 ≤ a j := fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ k ∈ Finset.Icc 1 t,
      F (k + 1) - F k ≤
        β ^ 2 * L * η ^ 2 / 2 * (∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * a j) +
          (β ^ 2 * L * η ^ 2 / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2) * σ ^ 2 - M * a k := by
    intro k hk_mem
    have hk : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
    have hd := integral_apply_gsgdmAuxW_succ_le horacle ⟨hβ0, hβ1⟩ hγη_pos hk
    have hm := integral_norm_gsgdmConstMomentum_sq_le horacle ⟨hβ0, hβ1⟩ (k - 1)
    have hmul := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ β ^ 2 * L * η ^ 2 / (4 * (1 - β)))
    have hsimp : β ^ 2 * L * η ^ 2 / (4 * (1 - β)) *
        (2 * (1 - β) * (∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * a j) +
          2 * (1 - β) / (1 + β) * σ ^ 2) =
        β ^ 2 * L * η ^ 2 / 2 * (∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * a j) +
          β ^ 2 * L * η ^ 2 / (2 * (1 + β)) * σ ^ 2 := by
      have hne1 : 1 - β ≠ 0 := h1β.ne'
      have hne2 : 1 + β ≠ 0 := h1pβ.ne'
      field_simp
      ring
    rw [hsimp] at hmul
    dsimp only [F, a, M] at hd hmul ⊢
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [sum_Icc_succ_sub F ht] at hsum
  have hsum_rhs :
      (∑ k ∈ Finset.Icc 1 t,
        (β ^ 2 * L * η ^ 2 / 2 * (∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * a j) +
          (β ^ 2 * L * η ^ 2 / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2) * σ ^ 2 - M * a k)) =
      β ^ 2 * L * η ^ 2 / 2 *
        (∑ k ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * a j) +
        (β ^ 2 * L * η ^ 2 / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2) * σ ^ 2 * t -
        M * ∑ k ∈ Finset.Icc 1 t, a k := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum (Finset.Icc 1 t)
        (fun k ↦ ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * a j),
      ← Finset.mul_sum (Finset.Icc 1 t) a,
      Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul]
    ring
  rw [hsum_rhs] at hsum
  have hdbl := double_sum_Icc_pow_pred_le hβ0 hβ1 (fun j _ ↦ ha_nn j) t
  have hdbl_mul := mul_le_mul_of_nonneg_left hdbl (by positivity : 0 ≤ β ^ 2 * L * η ^ 2 / 2)
  have hF1 : F 1 = f x₁ := by
    dsimp only [F]
    simp [gsgdmAuxW_one]
  have hFt : fStar ≤ F (t + 1) := by
    have hlow : (∫ _ : Ω, fStar ∂P) ≤ F (t + 1) :=
      integral_mono (integrable_const fStar)
        (hsmooth.integrable_comp (horacle.memLp_gsgdmAuxW (t + 1))) fun ω ↦ hfStar _
    simpa using hlow
  have hcoef : (γ + η) / 2 ≤ M - β ^ 2 * L * η ^ 2 / (2 * (1 - β)) := by
    have hη_le : η ^ 2 ≤ (γ + η) ^ 2 := by nlinarith
    have hβ_sq : β ^ 2 ≤ β := by nlinarith
    have hterm : β ^ 2 * L * η ^ 2 ≤ β * L * (γ + η) ^ 2 := by
      have h1 : β ^ 2 * η ^ 2 ≤ β * (γ + η) ^ 2 :=
        mul_le_mul hβ_sq hη_le (sq_nonneg η) hβ0
      nlinarith
    have hterm_div : β ^ 2 * L * η ^ 2 / (2 * (1 - β)) ≤
        β * L * (γ + η) ^ 2 / (2 * (1 - β)) :=
      div_le_div_of_nonneg_right hterm (by positivity)
    have h3L : 3 * L * (γ + η) ≤ 1 - β := by
      have hm := mul_le_mul_of_nonneg_left hγη (by positivity : 0 ≤ 3 * L)
      rwa [mul_div_cancel₀ _ (by positivity : 3 * L ≠ 0)] at hm
    have hcomb : L * (γ + η) ^ 2 / (1 - β) + L * (γ + η) ^ 2 / 2 +
        β * L * (γ + η) ^ 2 / (2 * (1 - β)) ≤ (γ + η) / 2 := by
      have hident : L * (γ + η) ^ 2 / (1 - β) + L * (γ + η) ^ 2 / 2 +
          β * L * (γ + η) ^ 2 / (2 * (1 - β)) =
          (3 * L * (γ + η)) * (γ + η) / (2 * (1 - β)) := by
        have hne : 1 - β ≠ 0 := h1β.ne'
        field_simp
        ring
      rw [hident]
      have hm := mul_le_mul_of_nonneg_right h3L hγη_pos.le
      have hd := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ 2 * (1 - β))
      have hr : (1 - β) * (γ + η) / (2 * (1 - β)) = (γ + η) / 2 := by
        have hne : 1 - β ≠ 0 := h1β.ne'
        field_simp
      rwa [hr] at hd
    dsimp only [M]
    linarith
  have hS_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 t, a k := Finset.sum_nonneg fun k _ ↦ ha_nn k
  have hmain_sum : (γ + η) / 2 * (∑ k ∈ Finset.Icc 1 t, a k) ≤
      f x₁ - fStar +
        (β ^ 2 * L * η / (1 + β) + L * (γ + η)) * σ ^ 2 * ((γ + η) * t / 2) := by
    have hc1 : β ^ 2 * L * η ^ 2 / 2 * (1 / (1 - β) * ∑ k ∈ Finset.Icc 1 t, a k) =
        β ^ 2 * L * η ^ 2 / (2 * (1 - β)) * ∑ k ∈ Finset.Icc 1 t, a k := by
      have hne : 1 - β ≠ 0 := h1β.ne'
      field_simp
    rw [hc1] at hdbl_mul
    have hlhs_le := mul_le_mul_of_nonneg_right hcoef hS_nn
    have hnoise : (β ^ 2 * L * η ^ 2 / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2) * σ ^ 2 * t ≤
        (β ^ 2 * L * η / (1 + β) + L * (γ + η)) * σ ^ 2 * ((γ + η) * t / 2) := by
      have hη_mul : η ^ 2 ≤ η * (γ + η) := by nlinarith
      have hdiv_le : β ^ 2 * L * η ^ 2 / (2 * (1 + β)) ≤
          β ^ 2 * L * (η * (γ + η)) / (2 * (1 + β)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hη_mul (by positivity)) (by positivity)
      have hmul_st := mul_le_mul_of_nonneg_right
        (add_le_add_left hdiv_le (L * (γ + η) ^ 2 / 2)) (by positivity : 0 ≤ σ ^ 2 * t)
      have hrhs_eq : (β ^ 2 * L * (η * (γ + η)) / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2) *
          (σ ^ 2 * t) =
          (β ^ 2 * L * η / (1 + β) + L * (γ + η)) * σ ^ 2 * ((γ + η) * t / 2) := by
        have hne : 1 + β ≠ 0 := h1pβ.ne'
        field_simp
      linarith
    linarith
  have hdenom : 0 < (γ + η) * t / 2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hmain_sum hdenom.le
  have hlhs_eq : ((γ + η) / 2 * ∑ k ∈ Finset.Icc 1 t, a k) / ((γ + η) * t / 2) =
      (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, a k := by
    have hne1 : γ + η ≠ 0 := hγη_pos.ne'
    have hne2 : (t : ℝ) ≠ 0 := ht_pos.ne'
    field_simp
  have hrhs_eq : (f x₁ - fStar +
        (β ^ 2 * L * η / (1 + β) + L * (γ + η)) * σ ^ 2 * ((γ + η) * t / 2)) /
        ((γ + η) * t / 2) =
      2 * (f x₁ - fStar) / ((γ + η) * t) +
        (β ^ 2 * L * η / (1 + β) + L * (γ + η)) * σ ^ 2 := by
    have hne1 : γ + η ≠ 0 := hγη_pos.ne'
    have hne2 : (t : ℝ) ≠ 0 := ht_pos.ne'
    field_simp
  rwa [hlhs_eq, hrhs_eq] at hdiv

/-- Heavy-ball (`γ = 0`) specialization of smooth nonconvex stationarity convergence for
`β ∈ [0, 1)`, `0 < η ≤ (1 - β) / (3 * L)`, and `t ≥ 1`. -/
theorem avg_grad_norm_sq_nonconvex_heavyBall
    {f : E → ℝ} {fStar L σ β η : ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β 0 η x₁ g)
    (hfStar : ∀ x : E, fStar ≤ f x)
    (hβ : β ∈ Set.Ico 0 1) (hη : 0 < η) (hη_le : η ≤ (1 - β) / (3 * L))
    {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
        ∫ ω, ‖gradient f (gsgdmConstIter β 0 η x₁ (fun j ↦ g j ω) k)‖ ^ 2 ∂P ≤
      2 * (f x₁ - fStar) / (η * t) + (β ^ 2 / (1 + β) + 1) * L * η * σ ^ 2 := by
  have h := avg_grad_norm_sq_nonconvex_const horacle hfStar hβ le_rfl hη
    (by simpa only [zero_add] using hη_le) ht
  have hrhs : 2 * (f x₁ - fStar) / ((0 + η) * t) +
      (β ^ 2 * L * η / (1 + β) + L * (0 + η)) * σ ^ 2 =
      2 * (f x₁ - fStar) / (η * t) + (β ^ 2 / (1 + β) + 1) * L * η * σ ^ 2 := by
    have hne : 1 + β ≠ 0 := by linarith [hβ.1]
    rw [zero_add]
    field_simp
  rwa [hrhs] at h

end NonconvexStationarity

/-! ### Polyak–Łojasiewicz preliminaries, nonconvex witness, and Lyapunov functional -/

section PolyakLojasiewiczPrelims

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every differentiable `μ`-strongly convex function (`0 < μ`) on a real Hilbert space with global
minimizer `xStar` satisfies the `μ`-Polyak–Łojasiewicz gradient dominance condition with optimal
value `f xStar`. -/
theorem isPolyakLojasiewicz_gradient_of_strongConvexOn {μ : ℝ} {f : E → ℝ} {xStar : E}
    (hf : Differentiable ℝ f) (hconv : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hmin : IsMinOn f Set.univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (f xStar) f (gradient f) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨hμ, fun x ↦ ⟨hmin (Set.mem_univ x), ?_⟩⟩
  have htan := (strongConvexOn_univ_iff_gradient_lower hf).mp hconv x xStar
  have hsq : 0 ≤ ‖gradient f x‖ ^ 2 + 2 * μ * ⟪gradient f x, xStar - x⟫_ℝ +
      μ ^ 2 * ‖xStar - x‖ ^ 2 := by
    have h0 : 0 ≤ ‖gradient f x + μ • (xStar - x)‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow,
      real_inner_smul_right] at h0
    linarith
  have hmul := mul_le_mul_of_nonneg_left htan (by positivity : 0 ≤ 2 * μ)
  nlinarith

/-- Hilbert-space gradient of the nonconvex scalar witness
`TauCeti.plNonconvexWitness : t ↦ t ^ 2 + 3 * sin t ^ 2` on `ℝ`. -/
theorem gradient_plNonconvexWitness (t : ℝ) :
    gradient TauCeti.plNonconvexWitness t = 2 * t + 3 * Real.sin (2 * t) := by
  have hfd : HasFDerivAt TauCeti.plNonconvexWitness
      (innerSL ℝ (2 * t + 3 * Real.sin (2 * t))) t := by
    convert (TauCeti.hasDerivAt_plNonconvexWitness t).hasFDerivAt using 1
    ext
    simp
  exact (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    hfd).gradient

/-- Global `8`-smoothness of the nonconvex witness `TauCeti.plNonconvexWitness` on `ℝ`. -/
theorem isLSmooth_plNonconvexWitness : IsLSmooth 8 TauCeti.plNonconvexWitness := by
  rw [isLSmooth_iff]
  refine ⟨by norm_num, fun t ↦ (TauCeti.hasDerivAt_plNonconvexWitness t).differentiableAt,
    fun x y ↦ ?_⟩
  rw [gradient_plNonconvexWitness, gradient_plNonconvexWitness, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsin : |Real.sin (2 * y) - Real.sin (2 * x)| ≤ 2 * |y - x| := by
    refine (Real.abs_sin_sub_sin_le (2 * y) (2 * x)).trans ?_
    rw [show 2 * y - 2 * x = 2 * (y - x) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsplit : (2 * y + 3 * Real.sin (2 * y)) - (2 * x + 3 * Real.sin (2 * x)) =
      2 * (y - x) + 3 * (Real.sin (2 * y) - Real.sin (2 * x)) := by ring
  rw [hsplit]
  have htri := abs_add_le (2 * (y - x)) (3 * (Real.sin (2 * y) - Real.sin (2 * x)))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at htri
  linarith

/-- Global `(1 / 32)`-Polyak–Łojasiewicz dominance of `TauCeti.plNonconvexWitness` with respect to
its Hilbert gradient `gradient TauCeti.plNonconvexWitness` and optimal value `0`. -/
theorem isPolyakLojasiewicz_gradient_plNonconvexWitness :
    TauCeti.IsPolyakLojasiewicz (1 / 32) 0 TauCeti.plNonconvexWitness
      (gradient TauCeti.plNonconvexWitness) := by
  have hgrad : gradient TauCeti.plNonconvexWitness = fun t ↦ 2 * t + 3 * Real.sin (2 * t) :=
    funext gradient_plNonconvexWitness
  rw [hgrad]
  exact TauCeti.isPolyakLojasiewicz_plNonconvexWitness

/-- Parameter comparison `μ ≤ L` for any `L`-smooth function `f` satisfying the
`μ`-Polyak–Łojasiewicz condition whenever `f` is not identically equal to `fStar`. -/
theorem le_of_isLSmooth_of_isPolyakLojasiewicz {L μ fStar : ℝ} {f : E → ℝ}
    (hsmooth : IsLSmooth L f) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hne : ∃ x₀ : E, fStar < f x₀) : μ ≤ L := by
  rcases hne with ⟨x₀, hx₀⟩
  have hlow := hpl.two_mul_sub_le_norm_sq x₀
  have hupp := hsmooth.norm_gradient_sq_le_two_mul_sub hpl.le_apply x₀
  have hpos : 0 < f x₀ - fStar := sub_pos.mpr hx₀
  nlinarith

/-- Lyapunov functional `φ_k = f (w k) - fStar + C * ∑ j ∈ Finset.Icc 1 (k - 1),
β ^ (k - 1 - j) * ‖gradient f (x j)‖ ^ 2` combining auxiliary function suboptimality with
geometrically discounted gradient norms. -/
def gsgdmPlLyapunov (f : E → ℝ) (fStar C β : ℝ) (w x : ℕ → E) (k : ℕ) : ℝ :=
  f (w k) - fStar + C * ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * ‖gradient f (x j)‖ ^ 2

theorem gsgdmPlLyapunov_def (f : E → ℝ) (fStar C β : ℝ) (w x : ℕ → E) (k : ℕ) :
    gsgdmPlLyapunov f fStar C β w x k =
      f (w k) - fStar +
        C * ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * ‖gradient f (x j)‖ ^ 2 := rfl

@[simp, grind =] theorem gsgdmPlLyapunov_zero (f : E → ℝ) (fStar C β : ℝ) (w x : ℕ → E) :
    gsgdmPlLyapunov f fStar C β w x 0 = f (w 0) - fStar := by
  simp [gsgdmPlLyapunov_def]

@[simp, grind =] theorem gsgdmPlLyapunov_one (f : E → ℝ) (fStar C β : ℝ) (w x : ℕ → E) :
    gsgdmPlLyapunov f fStar C β w x 1 = f (w 1) - fStar := by
  simp [gsgdmPlLyapunov_def]

/-- One-step decomposition of `gsgdmPlLyapunov` for `k ≥ 1`. -/
theorem gsgdmPlLyapunov_succ_of_one_le (f : E → ℝ) (fStar C β : ℝ) (w x : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) :
    gsgdmPlLyapunov f fStar C β w x (k + 1) =
      f (w (k + 1)) - fStar + C * ‖gradient f (x k)‖ ^ 2 +
        β * C * ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) * ‖gradient f (x j)‖ ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [gsgdmPlLyapunov_def, Nat.add_sub_cancel, Nat.add_sub_cancel,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.sub_self, pow_zero, one_mul]
  have hshift : ∑ j ∈ Finset.Icc 1 n, β ^ (n + 1 - j) * ‖gradient f (x j)‖ ^ 2 =
      β * ∑ j ∈ Finset.Icc 1 n, β ^ (n - j) * ‖gradient f (x j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Nat.succ_sub (Finset.mem_Icc.mp hj).2, pow_succ', mul_assoc]
  rw [hshift]
  ring

end PolyakLojasiewiczPrelims

/-! ### Linear convergence under the Polyak–Łojasiewicz condition -/

section StepBound

/-- Step-size upper bound for constant-parameter generalized SGDM under the Polyak–Łojasiewicz
condition: `(1 - β) / (2 * L)` when `β = 0`, and
`min ((1 - β) / (2 * L)) ((1 - β) / (8 * β ^ 2 * L))` when `β ≠ 0` (guarding division by `0` at
`β = 0`). -/
def plStepBound (L β : ℝ) : ℝ :=
  if β = 0 then (1 - β) / (2 * L) else min ((1 - β) / (2 * L)) ((1 - β) / (8 * β ^ 2 * L))

theorem plStepBound_def (L β : ℝ) :
    plStepBound L β =
      if β = 0 then (1 - β) / (2 * L)
      else min ((1 - β) / (2 * L)) ((1 - β) / (8 * β ^ 2 * L)) := rfl

@[simp, grind =] theorem plStepBound_zero (L : ℝ) : plStepBound L 0 = 1 / (2 * L) := by
  simp [plStepBound_def]

/-- Agreement of `plStepBound L β` with `min ((1 - β) / (2 * L)) ((1 - β) / (8 * β ^ 2 * L))`
whenever `β ≠ 0`. -/
theorem plStepBound_of_ne_zero (L : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    plStepBound L β = min ((1 - β) / (2 * L)) ((1 - β) / (8 * β ^ 2 * L)) := by
  rw [plStepBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hβ]

/-- Division-free characterization of `s ≤ plStepBound L β` for `0 < L`, uniformly valid for both
`β = 0` and `β ≠ 0`. -/
theorem le_plStepBound_iff {L β s : ℝ} (hL : 0 < L) :
    s ≤ plStepBound L β ↔ s ≤ (1 - β) / (2 * L) ∧ 8 * β ^ 2 * L * s ≤ 1 - β := by
  rw [plStepBound_def]
  split_ifs with hβ
  · subst hβ
    simp
  · rw [le_min_iff]
    have hpos : 0 < 8 * β ^ 2 * L := by positivity
    rw [le_div_iff₀' hpos]

end StepBound

section PolyakLojasiewiczConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma norm_gradient_gsgdmConstIter_sq_ge_of_pl {f : E → ℝ} {L μ fStar β γ η : ℝ}
    (hsmooth : IsLSmooth L f) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hβ : β ≠ 1) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    μ * (f (gsgdmAuxW β γ η x₁ g k) - fStar) -
        μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2) * ‖gsgdmConstMomentum β g (k - 1)‖ ^ 2 ≤
      ‖gradient f (gsgdmConstIter β γ η x₁ g k)‖ ^ 2 := by
  have hμ : 0 < μ := hpl.pos
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  let wk : E := gsgdmAuxW β γ η x₁ g k
  let xk : E := gsgdmConstIter β γ η x₁ g k
  let mk : E := gsgdmConstMomentum β g (k - 1)
  have hub := hsmooth.apply_le_add_inner_add_half_norm_sq xk wk
  have hyoung : ⟪gradient f xk, wk - xk⟫_ℝ ≤
      1 / (2 * μ) * ‖gradient f xk‖ ^ 2 + μ / 2 * ‖wk - xk‖ ^ 2 := by
    have h0 : 0 ≤ ‖gradient f xk - μ • (wk - xk)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow,
      real_inner_smul_right] at h0
    have hdiv := le_div_iff₀ (by positivity : 0 < 2 * μ) |>.mpr
      (by linarith : ⟪gradient f xk, wk - xk⟫_ℝ * (2 * μ) ≤
        ‖gradient f xk‖ ^ 2 + μ ^ 2 * ‖wk - xk‖ ^ 2)
    have halg : (‖gradient f xk‖ ^ 2 + μ ^ 2 * ‖wk - xk‖ ^ 2) / (2 * μ) =
        1 / (2 * μ) * ‖gradient f xk‖ ^ 2 + μ / 2 * ‖wk - xk‖ ^ 2 := by
      have hne : μ ≠ 0 := hμ.ne'
      field_simp
    linarith
  have hwx : ‖wk - xk‖ ^ 2 = β ^ 2 * η ^ 2 / (1 - β) ^ 2 * ‖mk‖ ^ 2 := by
    have hsh := gsgdmAuxW_eq_iter_sub_momentum γ η hβ x₁ g hk
    have hsub : wk - xk = -((β * η / (1 - β)) • mk) := by
      dsimp only [wk, xk, mk]
      rw [hsh]
      abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, mul_pow]
  have hpl_xk := hpl.two_mul_sub_le_norm_sq xk
  have hcomb : 2 * μ * (f wk - f xk) ≤
      ‖gradient f xk‖ ^ 2 + μ * (μ + L) * ‖wk - xk‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (by linarith :
      f wk - f xk ≤ 1 / (2 * μ) * ‖gradient f xk‖ ^ 2 + (μ + L) / 2 * ‖wk - xk‖ ^ 2)
      (by positivity : 0 ≤ 2 * μ)
    have hr : 2 * μ * (1 / (2 * μ) * ‖gradient f xk‖ ^ 2 + (μ + L) / 2 * ‖wk - xk‖ ^ 2) =
        ‖gradient f xk‖ ^ 2 + μ * (μ + L) * ‖wk - xk‖ ^ 2 := by
      have hne : μ ≠ 0 := hμ.ne'
      field_simp
    rwa [hr] at hm
  rw [hwx] at hcomb
  have hsum : 2 * μ * (f wk - fStar) ≤
      2 * ‖gradient f xk‖ ^ 2 +
        μ * (μ + L) * (β ^ 2 * η ^ 2 / (1 - β) ^ 2 * ‖mk‖ ^ 2) := by linarith
  have hhalf : μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2) * ‖mk‖ ^ 2 =
      (1 / 2) * (μ * (μ + L) * (β ^ 2 * η ^ 2 / (1 - β) ^ 2 * ‖mk‖ ^ 2)) := by
    field_simp
  dsimp only [wk, xk, mk] at hsum hhalf
  linarith

private lemma exists_pl_lyapunov_const {L μ β γ η M : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hγη1 : γ + η ≤ (1 - β) / (2 * L)) (hγη2 : 8 * β ^ 2 * L * (γ + η) ≤ 1 - β)
    (hM : M = γ + η - L * (γ + η) ^ 2 / (1 - β) - L * (γ + η) ^ 2 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ (γ + η) / 18 ≤ M - C ∧ μ * (M - C) ≤ (1 - β) / 2 ∧
      β * C + (β ^ 2 * L * η ^ 2 / (4 * (1 - β)) +
          (M - C) * (μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2))) * (2 * (1 - β)) ≤
        C * (1 - μ * (M - C)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hγη_pos : 0 < γ + η := by linarith
  have h2L : 2 * L * (γ + η) ≤ 1 - β := by
    have hm := mul_le_mul_of_nonneg_left hγη1 (by positivity : 0 ≤ 2 * L)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * L ≠ 0)] at hm
  obtain ⟨N, hN⟩ : ∃ N : ℝ,
      N = β ^ 2 * L * η ^ 2 / 2 + M * μ * (μ + L) * β ^ 2 * η ^ 2 / (1 - β) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = 1 - β - μ * M + μ * (μ + L) * β ^ 2 * η ^ 2 / (1 - β) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = N / D := ⟨_, rfl⟩
  have hM_low : (γ + η) / 4 ≤ M := by
    have h3b : (3 - β) * L * (γ + η) ≤ (3 - β) * ((1 - β) / 2) := by
      have hpos3 : 0 ≤ 3 - β := by linarith
      nlinarith
    have hdiv : (3 - β) * L * (γ + η) / (2 * (1 - β)) ≤ 3 / 4 := by
      have hd := div_le_div_of_nonneg_right h3b (by positivity : 0 ≤ 2 * (1 - β))
      have hc : (3 - β) * ((1 - β) / 2) / (2 * (1 - β)) = (3 - β) / 4 := by
        have hne1 : 1 - β ≠ 0 := h1β.ne'
        field_simp
        ring
      rw [hc] at hd
      linarith
    have hM_eq : M = (γ + η) * (1 - (3 - β) * L * (γ + η) / (2 * (1 - β))) := by
      rw [hM]
      have hne1 : 1 - β ≠ 0 := h1β.ne'
      field_simp
      ring
    rw [hM_eq]
    have hm := mul_le_mul_of_nonneg_left (by linarith :
      (1 : ℝ) / 4 ≤ 1 - (3 - β) * L * (γ + η) / (2 * (1 - β))) hγη_pos.le
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_low
  have hM_up : M ≤ γ + η := by
    rw [hM]
    have h1 : 0 ≤ L * (γ + η) ^ 2 / (1 - β) := by positivity
    have h2 : 0 ≤ L * (γ + η) ^ 2 / 2 := by positivity
    linarith
  have hμM_le : μ * M ≤ (1 - β) / 2 := by
    have hML : M ≤ (1 - β) / (2 * L) := hM_up.trans hγη1
    have hLL : (1 - β) / (2 * L) ≤ (1 - β) / (2 * μ) :=
      div_le_div_of_nonneg_left h1β.le (by positivity) (by linarith)
    have hm := mul_le_mul_of_nonneg_left (hML.trans hLL) hμ.le
    have hc : μ * ((1 - β) / (2 * μ)) = (1 - β) / 2 := by
      have hne_μ : μ ≠ 0 := hμ.ne'
      field_simp
    rwa [hc] at hm
  have h1β_μM : (1 - β) / 2 ≤ 1 - β - μ * M := by linarith
  have hD_pos : 0 < D := by
    rw [hD]
    have hadd : 0 ≤ μ * (μ + L) * β ^ 2 * η ^ 2 / (1 - β) := by positivity
    linarith
  have hN_nn : 0 ≤ N := by rw [hN]; positivity
  have hC_nn : 0 ≤ C := by rw [hC]; exact div_nonneg hN_nn hD_pos.le
  have hη_sq_le : η ^ 2 ≤ (γ + η) ^ 2 := by nlinarith
  have hMC_num : (1 - β) / 16 * (γ + η) ≤ M * D - N := by
    have hid : M * D - N = M * (1 - β - μ * M) - β ^ 2 * L * η ^ 2 / 2 := by
      rw [hD, hN]
      ring
    rw [hid]
    have h1 : (1 - β) / 8 * (γ + η) ≤ M * (1 - β - μ * M) := by
      have ha : (1 - β) / 2 * ((γ + η) / 4) ≤ (1 - β) / 2 * M :=
        mul_le_mul_of_nonneg_left hM_low (by positivity)
      have hb : M * ((1 - β) / 2) ≤ M * (1 - β - μ * M) :=
        mul_le_mul_of_nonneg_left h1β_μM hM_pos.le
      linarith
    have h2 : β ^ 2 * L * η ^ 2 / 2 ≤ (1 - β) / 16 * (γ + η) := by
      have ha : β ^ 2 * L * η ^ 2 ≤ β ^ 2 * L * (γ + η) ^ 2 :=
        mul_le_mul_of_nonneg_left hη_sq_le (by positivity)
      have hb : 8 * (β ^ 2 * L * (γ + η) ^ 2) ≤ (1 - β) * (γ + η) := by
        have hm := mul_le_mul_of_nonneg_right hγη2 hγη_pos.le
        linarith
      linarith
    linarith
  have hD_up : D ≤ 9 / 8 * (1 - β) := by
    have hμ_prod : μ * (μ + L) ≤ 2 * L ^ 2 := by nlinarith
    have hnum_le : μ * (μ + L) * β ^ 2 * η ^ 2 ≤ (1 - β) ^ 2 / 8 := by
      have ha : μ * (μ + L) * β ^ 2 * η ^ 2 ≤ 2 * L ^ 2 * β ^ 2 * (γ + η) ^ 2 := by
        have hm1 := mul_le_mul hμ_prod hη_sq_le (sq_nonneg η) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg β)
        linarith
      have hb : (2 * L * (γ + η)) * (8 * β ^ 2 * L * (γ + η)) ≤ (1 - β) * (1 - β) :=
        mul_le_mul h2L hγη2 (by positivity) h1β.le
      linarith
    have hdiv_le : μ * (μ + L) * β ^ 2 * η ^ 2 / (1 - β) ≤ (1 - β) / 8 := by
      have hd := div_le_div_of_nonneg_right hnum_le h1β.le
      have hc : (1 - β) ^ 2 / 8 / (1 - β) = (1 - β) / 8 := by
        have hne1 : 1 - β ≠ 0 := h1β.ne'
        field_simp
      rwa [hc] at hd
    rw [hD]
    have hμM_nn : 0 ≤ μ * M := by positivity
    linarith
  have hMC_low : (γ + η) / 18 ≤ M - C := by
    have hMC_eq : M - C = (M * D - N) / D := by
      rw [hC]
      have hneD : D ≠ 0 := hD_pos.ne'
      field_simp
    rw [hMC_eq]
    have hd1 : (1 - β) / 16 * (γ + η) / D ≤ (M * D - N) / D :=
      div_le_div_of_nonneg_right hMC_num hD_pos.le
    have hd2 : (1 - β) / 16 * (γ + η) / (9 / 8 * (1 - β)) ≤ (1 - β) / 16 * (γ + η) / D :=
      div_le_div_of_nonneg_left (by positivity) hD_pos hD_up
    have hc : (1 - β) / 16 * (γ + η) / (9 / 8 * (1 - β)) = (γ + η) / 18 := by
      have hne1 : 1 - β ≠ 0 := h1β.ne'
      field_simp
      ring
    linarith
  have hμMC_le : μ * (M - C) ≤ (1 - β) / 2 := by
    have hle : M - C ≤ M := by linarith
    linarith [mul_le_mul_of_nonneg_left hle hμ.le]
  have hSk_coef :
      β * C + (β ^ 2 * L * η ^ 2 / (4 * (1 - β)) +
          (M - C) * (μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2))) * (2 * (1 - β)) ≤
        C * (1 - μ * (M - C)) := by
    have hCD : C * D = N := by rw [hC]; exact div_mul_cancel₀ N hD_pos.ne'
    have hid : β * C + (β ^ 2 * L * η ^ 2 / (4 * (1 - β)) +
          (M - C) * (μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2))) * (2 * (1 - β)) =
        C * (1 - μ * M) + (N - C * D) := by
      rw [hN, hD]
      have hne1 : 1 - β ≠ 0 := h1β.ne'
      field_simp
      ring
    rw [hid, hCD, sub_self, add_zero]
    have hC2 : 0 ≤ μ * C ^ 2 := by positivity
    nlinarith
  exact ⟨C, hC_nn, hMC_low, hμMC_le, hSk_coef⟩

private lemma pl_lyapunov_linear_combine
    {L μ β γ η σ M C Wk1 Wk gk mk Sk Φk : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγη_pos : 0 < γ + η)
    (hMC_low : (γ + η) / 18 ≤ M - C)
    (hμMC_le : μ * (M - C) ≤ (1 - β) / 2)
    (hSk_coef : β * C + (β ^ 2 * L * η ^ 2 / (4 * (1 - β)) +
        (M - C) * (μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2))) * (2 * (1 - β)) ≤
      C * (1 - μ * (M - C)))
    (hSk_nn : 0 ≤ Sk) (hΦk_nn : 0 ≤ Φk)
    (hΦk_eq : Φk = Wk + C * Sk)
    (hW_desc : Wk1 ≤ Wk + β ^ 2 * L * η ^ 2 / (4 * (1 - β)) * mk +
      L * (γ + η) ^ 2 / 2 * σ ^ 2 - M * gk)
    (hgk_low : μ * Wk - μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2) * mk ≤ gk)
    (hm_bd : mk ≤ 2 * (1 - β) * Sk + 2 * (1 - β) / (1 + β) * σ ^ 2) :
    Wk1 + C * gk + β * C * Sk ≤
      (1 - μ * (γ + η) / 18) * Φk +
        (3 * β ^ 2 * L * η ^ 2 / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2) * σ ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1pβ : 0 < 1 + β := by linarith
  have hMC_pos : 0 < M - C := lt_of_lt_of_le (by positivity) hMC_low
  have hgk_scaled := mul_le_mul_of_nonneg_left hgk_low hMC_pos.le
  have hm_coef_nn :
      0 ≤ β ^ 2 * L * η ^ 2 / (4 * (1 - β)) +
        (M - C) * (μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2)) := by positivity
  have hm_scaled := mul_le_mul_of_nonneg_left hm_bd hm_coef_nn
  have hSk_term := mul_le_mul_of_nonneg_right hSk_coef hSk_nn
  have hnoise_coef :
      (β ^ 2 * L * η ^ 2 / (4 * (1 - β)) +
          (M - C) * (μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2))) *
          (2 * (1 - β) / (1 + β)) + L * (γ + η) ^ 2 / 2 ≤
        3 * β ^ 2 * L * η ^ 2 / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2 := by
    have hsimp : (β ^ 2 * L * η ^ 2 / (4 * (1 - β)) +
          (M - C) * (μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2))) *
          (2 * (1 - β) / (1 + β)) =
        β ^ 2 * L * η ^ 2 / (2 * (1 + β)) +
          (μ * (M - C) / (1 - β)) * ((μ + L) * β ^ 2 * η ^ 2 / (1 + β)) := by
      have hne1 : 1 - β ≠ 0 := h1β.ne'
      have hne2 : 1 + β ≠ 0 := h1pβ.ne'
      field_simp
      ring
    rw [hsimp]
    have hrat : μ * (M - C) / (1 - β) ≤ 1 / 2 := by
      have hd := div_le_div_of_nonneg_right hμMC_le h1β.le
      have hc : (1 - β) / 2 / (1 - β) = (1 : ℝ) / 2 := by
        have hne1 : 1 - β ≠ 0 := h1β.ne'
        field_simp
      rwa [hc] at hd
    have hμL_sum : (μ + L) * β ^ 2 * η ^ 2 / (1 + β) ≤ 2 * L * β ^ 2 * η ^ 2 / (1 + β) := by
      refine div_le_div_of_nonneg_right ?_ h1pβ.le
      have hm := mul_le_mul_of_nonneg_right (by linarith : μ + L ≤ 2 * L)
        (by positivity : 0 ≤ β ^ 2 * η ^ 2)
      linarith
    have hprod := mul_le_mul hrat hμL_sum (by positivity) (by positivity)
    have hc2 : (1 : ℝ) / 2 * (2 * L * β ^ 2 * η ^ 2 / (1 + β)) =
        β ^ 2 * L * η ^ 2 / (1 + β) := by
      have hne2 : 1 + β ≠ 0 := h1pβ.ne'
      field_simp
    rw [hc2] at hprod
    have hadd : β ^ 2 * L * η ^ 2 / (2 * (1 + β)) + β ^ 2 * L * η ^ 2 / (1 + β) =
        3 * β ^ 2 * L * η ^ 2 / (2 * (1 + β)) := by
      have hne2 : 1 + β ≠ 0 := h1pβ.ne'
      field_simp
      ring
    linarith
  have hnoise_term := mul_le_mul_of_nonneg_right hnoise_coef (sq_nonneg σ)
  have hΦk_split : (1 - μ * (M - C)) * Wk + C * (1 - μ * (M - C)) * Sk =
      (1 - μ * (M - C)) * Φk := by
    rw [hΦk_eq]
    ring
  have hstep_MC : Wk1 + C * gk + β * C * Sk ≤
      (1 - μ * (M - C)) * Φk +
        (3 * β ^ 2 * L * η ^ 2 / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2) * σ ^ 2 := by
    linarith
  have hrate : 1 - μ * (M - C) ≤ 1 - μ * (γ + η) / 18 := by
    have hm := mul_le_mul_of_nonneg_left hMC_low hμ.le
    linarith
  linarith [mul_le_mul_of_nonneg_right hrate hΦk_nn]

private lemma integral_gsgdmPlLyapunov_eq
    {f : E → ℝ} {L σ β γ η : ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (fStar C : ℝ) (k : ℕ) :
    (∫ ω, gsgdmPlLyapunov f fStar C β
        (fun i ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) i)
        (fun i ↦ gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) i) k ∂P) =
      (∫ ω, (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) - fStar) ∂P) +
        C * ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) *
          ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2 ∂P := by
  have hso := horacle.isStochasticGradOracle
  have hsmooth := hso.isLSmooth
  have hgrad_int : ∀ j : ℕ, Integrable
      (fun ω ↦ ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2) P := fun j ↦ by
    simpa only [gsgdmConstIter_eq] using
      (hso.memLp_gradient_gsgdmIter j).integrable_norm_pow (by norm_num)
  have hfw_int : Integrable (fun ω ↦ f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) - fStar) P :=
    (hsmooth.integrable_comp (horacle.memLp_gsgdmAuxW k)).sub (integrable_const fStar)
  have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) *
      ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2) P :=
    integrable_sum_finset _ fun j _ ↦ (hgrad_int j).const_mul _
  have hC_int : Integrable (fun ω ↦ C * ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) *
      ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2) P :=
    hsum_int.const_mul C
  have hfn : (fun ω ↦ gsgdmPlLyapunov f fStar C β
        (fun i ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) i)
        (fun i ↦ gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) i) k) =
      fun ω ↦ (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) - fStar) +
        C * ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) *
          ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2 :=
    funext fun _ ↦ gsgdmPlLyapunov_def _ _ _ _ _ _ _
  rw [hfn, integral_add hfw_int hC_int, integral_const_mul,
    integral_sum_finset _ (fun j _ ↦ (hgrad_int j).const_mul _)]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Linear convergence of expected auxiliary suboptimality
`∫ ω, (f (w_{t + 1} ω) - fStar) ∂P` to a variance neighborhood for constant-parameter generalized
SGDM under the `μ`-Polyak–Łojasiewicz condition, for `β ∈ [0, 1)`, `γ ≥ 0`, `η > 0`,
`γ + η ≤ plStepBound L β`, and every `t : ℕ`. -/
theorem suboptimality_pl_const
    {f : E → ℝ} {μ fStar L σ β γ η : ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hβ : β ∈ Set.Ico 0 1) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hγη : γ + η ≤ plStepBound L β) (t : ℕ) :
    ∫ ω, (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) (t + 1)) - fStar) ∂P ≤
      (1 - μ * (γ + η) / 18) ^ t * (f x₁ - fStar) +
        (3 * β ^ 2 * η / (1 + β) + γ + η) * (9 * L / μ) * σ ^ 2 := by
  have hso := horacle.isStochasticGradOracle
  have hsmooth := hso.isLSmooth
  have hL : 0 < L := hsmooth.pos
  have hμ : 0 < μ := hpl.pos
  obtain ⟨hβ0, hβ1⟩ := hβ
  have h1pβ : 0 < 1 + β := by linarith
  have hγη_pos : 0 < γ + η := by linarith
  by_cases hne : ∃ x₀ : E, fStar < f x₀
  · have hμL : μ ≤ L := le_of_isLSmooth_of_isPolyakLojasiewicz hsmooth hpl hne
    obtain ⟨hγη1, hγη2⟩ := (le_plStepBound_iff hL).mp hγη
    obtain ⟨M, hM⟩ : ∃ M : ℝ,
        M = γ + η - L * (γ + η) ^ 2 / (1 - β) - L * (γ + η) ^ 2 / 2 := ⟨_, rfl⟩
    obtain ⟨C, hC_nn, hMC_low, hμMC_le, hSk_coef⟩ :=
      exists_pl_lyapunov_const hL hμ hμL hβ0 hβ1 hγ hη hγη1 hγη2 hM
    let Φ : ℕ → ℝ := fun k ↦
      ∫ ω, gsgdmPlLyapunov f fStar C β
        (fun i ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) i)
        (fun i ↦ gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) i) k ∂P
    obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = 1 - μ * (γ + η) / 18 := ⟨_, rfl⟩
    obtain ⟨ξ, hξ_def⟩ : ∃ ξ : ℝ,
        ξ = (3 * β ^ 2 * L * η ^ 2 / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2) * σ ^ 2 := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by
      rw [hq_def]
      have h1 : μ * ((γ + η) / 18) ≤ μ * (M - C) := mul_le_mul_of_nonneg_left hMC_low hμ.le
      linarith
    have hq1 : q < 1 := by
      rw [hq_def]
      have hp : 0 < μ * (γ + η) / 18 := by positivity
      linarith
    have hξ_nn : 0 ≤ ξ := by rw [hξ_def]; positivity
    have hgrad_int : ∀ j : ℕ, Integrable
        (fun ω ↦ ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2) P := fun j ↦ by
      simpa only [gsgdmConstIter_eq] using
        (hso.memLp_gradient_gsgdmIter j).integrable_norm_pow (by norm_num)
    have hfw_int : ∀ k : ℕ,
        Integrable (fun ω ↦ f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) - fStar) P := fun k ↦
      (hsmooth.integrable_comp (horacle.memLp_gsgdmAuxW k)).sub (integrable_const fStar)
    have hΦ_eq : ∀ k : ℕ, Φ k =
        (∫ ω, (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) - fStar) ∂P) +
          C * ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) *
            ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2 ∂P :=
      integral_gsgdmPlLyapunov_eq horacle fStar C
    have hΦ_nn : ∀ k : ℕ, 0 ≤ Φ k := fun k ↦
      integral_nonneg fun ω ↦ by
        rw [gsgdmPlLyapunov_def]
        refine add_nonneg (hpl.sub_nonneg _) (mul_nonneg hC_nn (Finset.sum_nonneg fun j _ ↦ ?_))
        exact mul_nonneg (pow_nonneg hβ0 _) (sq_nonneg _)
    have hrec : ∀ k : ℕ, 1 ≤ k → Φ (k + 1) ≤ q * Φ k + ξ := by
      intro k hk
      let gk := ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) k)‖ ^ 2 ∂P
      let mk := ∫ ω, ‖gsgdmConstMomentum β (fun j ↦ g j ω) (k - 1)‖ ^ 2 ∂P
      let Sk := ∑ j ∈ Finset.Icc 1 (k - 1), β ^ (k - 1 - j) *
          ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2 ∂P
      let Wk := ∫ ω, (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) - fStar) ∂P
      let Wk1 := ∫ ω, (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) (k + 1)) - fStar) ∂P
      have hΦ_succ : Φ (k + 1) = Wk1 + C * gk + β * C * Sk := by
        have hsplit_sum : (∑ j ∈ Finset.Icc 1 k, β ^ (k - j) *
              ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2 ∂P) =
            β * Sk + gk := by
          obtain ⟨n, hkn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
          dsimp only [Sk, gk]
          rw [hkn, Nat.add_sub_cancel, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
            Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [Nat.succ_sub (Finset.mem_Icc.mp hj).2, pow_succ', mul_assoc]
        rw [hΦ_eq (k + 1), Nat.add_sub_cancel, hsplit_sum]
        dsimp only [Wk1]
        ring
      have hW_desc : Wk1 ≤ Wk + β ^ 2 * L * η ^ 2 / (4 * (1 - β)) * mk +
          L * (γ + η) ^ 2 / 2 * σ ^ 2 - M * gk := by
        have hdesc := integral_apply_gsgdmAuxW_succ_le horacle ⟨hβ0, hβ1⟩ hγη_pos hk
        rw [← hM] at hdesc
        dsimp only [Wk1, Wk, mk, gk]
        rw [integral_sub (hsmooth.integrable_comp (horacle.memLp_gsgdmAuxW (k + 1)))
            (integrable_const fStar),
          integral_sub (hsmooth.integrable_comp (horacle.memLp_gsgdmAuxW k))
            (integrable_const fStar)]
        linarith
      have hgk_low : μ * Wk - μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2) * mk ≤ gk := by
        have hgk_pt : ∀ ω : Ω,
            μ * (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) - fStar) -
              μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2) *
                ‖gsgdmConstMomentum β (fun j ↦ g j ω) (k - 1)‖ ^ 2 ≤
            ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) k)‖ ^ 2 := fun ω ↦
          norm_gradient_gsgdmConstIter_sq_ge_of_pl hsmooth hpl hβ1.ne x₁ (fun j ↦ g j ω) hk
        have hm_int :
            Integrable (fun ω ↦ ‖gsgdmConstMomentum β (fun j ↦ g j ω) (k - 1)‖ ^ 2) P := by
          simpa only [gsgdmConstMomentum_eq] using
            (hso.memLp_gsgdmMomentum (k - 1)).integrable_norm_pow (by norm_num)
        have h1_int : Integrable
            (fun ω ↦ μ * (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) - fStar)) P :=
          (hfw_int k).const_mul μ
        have h2_int : Integrable (fun ω ↦ μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2) *
            ‖gsgdmConstMomentum β (fun j ↦ g j ω) (k - 1)‖ ^ 2) P :=
          hm_int.const_mul _
        have h12_int : Integrable (fun ω ↦
            μ * (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) - fStar) -
              μ * (μ + L) * β ^ 2 * η ^ 2 / (2 * (1 - β) ^ 2) *
                ‖gsgdmConstMomentum β (fun j ↦ g j ω) (k - 1)‖ ^ 2) P := h1_int.sub h2_int
        have hm := integral_mono h12_int (hgrad_int k) hgk_pt
        rwa [integral_sub h1_int h2_int, integral_const_mul, integral_const_mul] at hm
      have hm_bd : mk ≤ 2 * (1 - β) * Sk + 2 * (1 - β) / (1 + β) * σ ^ 2 :=
        integral_norm_gsgdmConstMomentum_sq_le horacle ⟨hβ0, hβ1⟩ (k - 1)
      have hSk_nn : 0 ≤ Sk := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (pow_nonneg hβ0 _) (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [hΦ_succ, hq_def, hξ_def]
      exact pl_lyapunov_linear_combine hL hμ hμL hβ0 hβ1 hγη_pos hMC_low hμMC_le hSk_coef
        hSk_nn (hΦ_nn k) (hΦ_eq k) hW_desc hgk_low hm_bd
    have hunroll := affine_rec_le_pow_add_div hq0 hq1 hξ_nn hrec t
    have hΦ1 : Φ 1 = f x₁ - fStar := by
      dsimp only [Φ]
      simp [gsgdmPlLyapunov_one, gsgdmAuxW_one]
    have hgap_le_Φ : ∫ ω, (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) (t + 1)) - fStar) ∂P ≤
        Φ (t + 1) := by
      rw [hΦ_eq (t + 1)]
      have htail : 0 ≤ C * ∑ j ∈ Finset.Icc 1 t, β ^ (t - j) *
          ∫ ω, ‖gradient f (gsgdmConstIter β γ η x₁ (fun i ↦ g i ω) j)‖ ^ 2 ∂P :=
        mul_nonneg hC_nn (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (pow_nonneg hβ0 _) (integral_nonneg fun _ ↦ sq_nonneg _))
      simpa only [Nat.add_sub_cancel] using le_add_of_nonneg_right htail
    have hnoise_final : ξ / (1 - q) ≤
        (3 * β ^ 2 * η / (1 + β) + γ + η) * (9 * L / μ) * σ ^ 2 := by
      have h1q_eq : 1 - q = μ * (γ + η) / 18 := by rw [hq_def]; ring
      have hη_mul : η ^ 2 ≤ η * (γ + η) := by nlinarith
      have hξ_le : ξ ≤ (3 * β ^ 2 * L * (η * (γ + η)) / (2 * (1 + β)) +
          L * (γ + η) ^ 2 / 2) * σ ^ 2 := by
        rw [hξ_def]
        refine mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (sq_nonneg σ)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hη_mul (by positivity)) (by positivity)
      rw [h1q_eq]
      have hd := div_le_div_of_nonneg_right hξ_le (by positivity : 0 ≤ μ * (γ + η) / 18)
      have hc : (3 * β ^ 2 * L * (η * (γ + η)) / (2 * (1 + β)) + L * (γ + η) ^ 2 / 2) *
            σ ^ 2 / (μ * (γ + η) / 18) =
          (3 * β ^ 2 * η / (1 + β) + γ + η) * (9 * L / μ) * σ ^ 2 := by
        have hne1 : 1 + β ≠ 0 := h1pβ.ne'
        have hne2 : μ ≠ 0 := hμ.ne'
        have hne3 : γ + η ≠ 0 := hγη_pos.ne'
        field_simp
        ring
      rwa [hc] at hd
    have hstep_end := hgap_le_Φ.trans (hunroll.trans (add_le_add_right hnoise_final _))
    rwa [hΦ1, hq_def] at hstep_end
  · push Not at hne
    have hconst : ∀ x : E, f x - fStar = 0 := fun x ↦ by
      linarith [hne x, hpl.le_apply x]
    simp only [hconst, integral_zero, mul_zero, zero_add]
    positivity

/-- Linear convergence under the `μ`-Polyak–Łojasiewicz condition in literal `min` step-size form
for strictly positive momentum `β ∈ (0, 1)`. -/
theorem suboptimality_pl_const_min
    {f : E → ℝ} {μ fStar L σ β γ η : ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hβ : β ∈ Set.Ioo 0 1) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hγη : γ + η ≤ min ((1 - β) / (2 * L)) ((1 - β) / (8 * β ^ 2 * L))) (t : ℕ) :
    ∫ ω, (f (gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) (t + 1)) - fStar) ∂P ≤
      (1 - μ * (γ + η) / 18) ^ t * (f x₁ - fStar) +
        (3 * β ^ 2 * η / (1 + β) + γ + η) * (9 * L / μ) * σ ^ 2 := by
  have hγη' : γ + η ≤ plStepBound L β := by rwa [plStepBound_of_ne_zero L hβ.1.ne']
  exact suboptimality_pl_const horacle hpl ⟨hβ.1.le, hβ.2⟩ hγ hη hγη' t

/-- Heavy-ball (`γ = 0`) specialization of linear convergence under the `μ`-Polyak–Łojasiewicz
condition for `β ∈ [0, 1)`, `0 < η ≤ plStepBound L β`, and every `t : ℕ`. -/
theorem suboptimality_pl_heavyBall
    {f : E → ℝ} {μ fStar L σ β η : ℝ} {x₁ : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β 0 η x₁ g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hβ : β ∈ Set.Ico 0 1) (hη : 0 < η) (hη_le : η ≤ plStepBound L β) (t : ℕ) :
    ∫ ω, (f (gsgdmAuxW β 0 η x₁ (fun j ↦ g j ω) (t + 1)) - fStar) ∂P ≤
      (1 - μ * η / 18) ^ t * (f x₁ - fStar) +
        (3 * β ^ 2 / (1 + β) + 1) * (9 * L / μ) * η * σ ^ 2 := by
  have h := suboptimality_pl_const horacle hpl hβ le_rfl hη
    (by simpa only [zero_add] using hη_le) t
  have hrhs : (1 - μ * (0 + η) / 18) ^ t * (f x₁ - fStar) +
      (3 * β ^ 2 * η / (1 + β) + 0 + η) * (9 * L / μ) * σ ^ 2 =
      (1 - μ * η / 18) ^ t * (f x₁ - fStar) +
        (3 * β ^ 2 / (1 + β) + 1) * (9 * L / μ) * η * σ ^ 2 := by
    have hne1 : 1 + β ≠ 0 := by linarith [hβ.1]
    have hne2 : μ ≠ 0 := hpl.pos.ne'
    rw [zero_add, add_zero]
    field_simp
  rwa [hrhs] at h

end PolyakLojasiewiczConvergence

end Papers.arxiv_2602_23444

end
