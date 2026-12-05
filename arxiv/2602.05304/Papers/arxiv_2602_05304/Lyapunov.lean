module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra Mitra, "A
   Short and Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms",
   arXiv:2602.05304 (v2), https://arxiv.org/abs/2602.05304. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05304.Defs

/-!
# Shifted-Window Lyapunov Descent for SAG, SAGA, and IAG

Approximate one-step descent, window-energy bounds on the gradient estimation error and squared
estimator norm, shifted-window identities, and one-step contraction / telescoping bounds for the
Lyapunov functional `V_k` in both strongly convex and non-convex regimes from Feng Zhu, Robert W.
Heath Jr., and Aritra Mitra, *A Short and Unified Convergence Analysis of the SAG, SAGA, and IAG
Algorithms* (`arXiv:2602.05304v2`).

## Main declarations

* `Papers.«arxiv-2602.05304».suboptGap_succ_le_of_step`, `suboptGap_sagIterate_succ_le`,
  `suboptGap_sagaIterate_succ_le`: approximate one-step descent inequality for stepsize
  `0 ≤ α ≤ 1 / (4 * L)`.
* `Papers.«arxiv-2602.05304».norm_gradError_sagGrad_sq_le`,
  `norm_gradError_sagaGrad_sq_le`, `norm_sagGrad_sq_le`, `norm_sagaGrad_sq_le`:
  window-energy bounds on `‖e_k‖ ^ 2` and `‖g_k‖ ^ 2` on `GoodStalenessEvent K τ seq`.
* `Papers.«arxiv-2602.05304».weightedWindowEnergy_succ_eq`,
  `weightedWindowEnergy_le_mul_windowEnergy`: shifted-window identities `W_{k+1} = W_k - U_k +
  τ ‖g_k‖ ^ 2` and `W_k ≤ τ U_k`.
* `Papers.«arxiv-2602.05304».lyapunovVal_sagIterate_succ_le`,
  `lyapunovVal_sagaIterate_succ_le`, `suboptGap_sagIterate_le_pow_mul_lyapunovVal`,
  `suboptGap_sagaIterate_le_pow_mul_lyapunovVal`: one-step Lyapunov contraction and `K`-step
  geometric decay in the `μ`-strongly convex case.
* `Papers.«arxiv-2602.05304».lyapunovVal_sagIterate_nonconvex_succ_le`,
  `lyapunovVal_sagaIterate_nonconvex_succ_le`, `avg_norm_gradient_sq_sagIterate_le`,
  `avg_norm_gradient_sq_sagaIterate_le`: one-step Lyapunov descent and telescoping stationarity
  bound in the non-convex case.

## Source correspondence

From `camera_ready.tex` (`arXiv:2602.05304v2`):

* Lemma 3.2 (Approximate Descent): `suboptGap_succ_le_of_step`,
  `suboptGap_sagIterate_succ_le`, `suboptGap_sagaIterate_succ_le`.
* Lemma 3.3 (Gradient Error) and Corollary 3.4 (Gradient Bound): `norm_gradError_sagGrad_sq_le`,
  `norm_gradError_sagaGrad_sq_le`, `norm_sagGrad_sq_le`, `norm_sagaGrad_sq_le`.
* Fact 3.5 and Fact 3.6: `weightedWindowEnergy_succ_eq`,
  `weightedWindowEnergy_le_mul_windowEnergy`.
* Lemma 3.7 (One-Step Recursion):
  `lyapunovVal_sagIterate_succ_le`, `lyapunovVal_sagaIterate_succ_le`,
  `suboptGap_sagIterate_le_pow_mul_lyapunovVal`, `suboptGap_sagaIterate_le_pow_mul_lyapunovVal`.
* Section 3.4 (non-convex Lyapunov descent): `lyapunovVal_sagIterate_nonconvex_succ_le`,
  `lyapunovVal_sagaIterate_nonconvex_succ_le`, `avg_norm_gradient_sq_sagIterate_le`,
  `avg_norm_gradient_sq_sagaIterate_le`.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2602_05304

/-! ### 1. Approximate one-step descent -/

section ApproxDescent

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  nlinarith

private lemma neg_inner_le_half_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : -⟪a, b⟫ ≤ (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h0 : 0 ≤ ‖a + b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real] at h0
  linarith

/-- Approximate one-step descent for any gradient-based update `x' = x - α • g` when `f` is
`L`-smooth and `0 ≤ α ≤ 1 / (4 * L)`. -/
theorem suboptGap_succ_le_of_step {N d : ℕ} {L α : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L (compositeObj f_i) (gradient (compositeObj f_i)))
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / (4 * L))
    (xStar x g : EuclideanSpace ℝ (Fin d)) :
    suboptGap f_i xStar (x - α • g) ≤
      suboptGap f_i xStar x - (α / 4) * ‖gradient (compositeObj f_i) x‖ ^ 2 +
        α * ‖gradError f_i x g‖ ^ 2 := by
  set gf := gradient (compositeObj f_i) x
  set e := gradError f_i x g
  have hg_eq : g = gf + e := by dsimp only [e, gf]; rw [gradError_def]; abel
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - α • g)
  have hdiff : (x - α • g) - x = -(α • g) := by abel
  rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hα0,
    mul_pow] at hquad
  have hinner : ⟪gf, g⟫ = ‖gf‖ ^ 2 + ⟪gf, e⟫ := by
    rw [hg_eq, inner_add_right, real_inner_self_eq_norm_sq]
  have hnorm_g : ‖g‖ ^ 2 ≤ 2 * ‖gf‖ ^ 2 + 2 * ‖e‖ ^ 2 := by
    rw [hg_eq]
    exact norm_add_sq_le_two_mul gf e
  have hyoung : -⟪gf, e⟫ ≤ (1 / 2 : ℝ) * (‖gf‖ ^ 2 + ‖e‖ ^ 2) :=
    neg_inner_le_half_sum_sq gf e
  have hLα : L * α ≤ 1 / 4 := by
    rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
    · rw [← hL0, zero_mul]
      norm_num
    · have := (le_div_iff₀' (by positivity : 0 < 4 * L)).1 hα
      linarith
  have hLα2 : L * α ^ 2 ≤ α / 4 := by
    have : L * α ^ 2 = α * (L * α) := by ring
    rw [this]
    nlinarith
  have hαL_nonneg : 0 ≤ L * α ^ 2 := mul_nonneg hsmooth.nonneg (sq_nonneg α)
  simp only [suboptGap_apply]
  nlinarith

/-- Approximate one-step descent for `sagIterate`. -/
theorem suboptGap_sagIterate_succ_le {N d : ℕ} [NeZero N] {L α : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / (4 * L))
    (seq : ℕ → Fin N) (xStar : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    suboptGap f_i xStar (sagIterate f_i seq α (k + 1)) ≤
      suboptGap f_i xStar (sagIterate f_i seq α k) -
        (α / 4) * ‖gradient (compositeObj f_i) (sagIterate f_i seq α k)‖ ^ 2 +
        α * ‖gradError f_i (sagIterate f_i seq α k)
          (sagGrad f_i seq (sagIterate f_i seq α) k)‖ ^ 2 := by
  rw [sagIterate_succ]
  exact suboptGap_succ_le_of_step (hasLipschitzGrad_compositeObj hf) hα0 hα xStar _ _

/-- Approximate one-step descent for `sagaIterate`. -/
theorem suboptGap_sagaIterate_succ_le {N d : ℕ} [NeZero N] {L α : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / (4 * L))
    (seq : ℕ → Fin N) (xStar : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    suboptGap f_i xStar (sagaIterate f_i seq α (k + 1)) ≤
      suboptGap f_i xStar (sagaIterate f_i seq α k) -
        (α / 4) * ‖gradient (compositeObj f_i) (sagaIterate f_i seq α k)‖ ^ 2 +
        α * ‖gradError f_i (sagaIterate f_i seq α k)
          (sagaGrad f_i seq (sagaIterate f_i seq α) k)‖ ^ 2 := by
  rw [sagaIterate_succ]
  exact suboptGap_succ_le_of_step (hasLipschitzGrad_compositeObj hf) hα0 hα xStar _ _

end ApproxDescent

/-! ### 2. Window-energy bounds on gradient error and squared gradient estimators -/

section GradientError

private lemma norm_sub_le_window_of_step {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    {x g_seq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hstep : ∀ m, x (m + 1) = x m - α • g_seq m)
    {s k τ : ℕ} (hsk : s ≤ k) (hstal : k - s ≤ τ) :
    ‖x s - x k‖ ≤ α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by
  have hrec : ∀ m : ℕ, m ≤ k →
      ‖x (k - m) - x k‖ ≤ α * ∑ j ∈ Finset.Icc 1 m, ‖g_seq (k - j)‖ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hsucc_eq : (k - (m + 1)) + 1 = k - m := by omega
      have h1 : x (k - m) = x (k - (m + 1)) - α • g_seq (k - (m + 1)) := by
        rw [← hsucc_eq, hstep]
      have hdiff : x (k - (m + 1)) - x k =
          α • g_seq (k - (m + 1)) + (x (k - m) - x k) := by
        rw [h1]; abel
      have htri : ‖x (k - (m + 1)) - x k‖ ≤
          α * ‖g_seq (k - (m + 1))‖ + ‖x (k - m) - x k‖ := by
        calc ‖x (k - (m + 1)) - x k‖
            = ‖α • g_seq (k - (m + 1)) + (x (k - m) - x k)‖ := by rw [hdiff]
          _ ≤ ‖α • g_seq (k - (m + 1))‖ + ‖x (k - m) - x k‖ := norm_add_le _ _
          _ = α * ‖g_seq (k - (m + 1))‖ + ‖x (k - m) - x k‖ := by
              rw [norm_smul, Real.norm_of_nonneg hα0]
      have hsum_split : ∑ j ∈ Finset.Icc 1 (m + 1), ‖g_seq (k - j)‖ =
          (∑ j ∈ Finset.Icc 1 m, ‖g_seq (k - j)‖) + ‖g_seq (k - (m + 1))‖ :=
        Finset.sum_Icc_succ_top (Nat.succ_pos m) _
      calc ‖x (k - (m + 1)) - x k‖
          ≤ α * ‖g_seq (k - (m + 1))‖ + α * ∑ j ∈ Finset.Icc 1 m, ‖g_seq (k - j)‖ := by
            linarith [ih hm_le]
        _ = α * ∑ j ∈ Finset.Icc 1 (m + 1), ‖g_seq (k - j)‖ := by
            rw [hsum_split]; ring
  have hk_sub : k - (k - s) = s := Nat.sub_sub_self hsk
  have h1 := hrec (k - s) (Nat.sub_le k s)
  rw [hk_sub] at h1
  have hsub_sum : ∑ j ∈ Finset.Icc 1 (k - s), ‖g_seq (k - j)‖ ≤
      ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hstal)
      fun _ _ _ ↦ norm_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_left hsub_sum hα0)

private lemma norm_storedGrad_sub_le_window {N d K τ : ℕ} {L α : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hα0 : 0 ≤ α) {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq)
    {x g_seq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hstep : ∀ m, x (m + 1) = x m - α • g_seq m)
    {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) (i : Fin N) :
    ‖storedGrad f_i seq x i k - gradient (f_i i) (x k)‖ ≤
      L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by
  have hvis : hasVisitedBefore seq i k := hasVisitedBefore_of_goodStalenessEvent hG hτk hkK
  rw [storedGrad_of_hasVisitedBefore _ _ _ hvis]
  have hlv_le : lastVisit seq i k ≤ k := by
    rcases hvis with ⟨s, hsk, _⟩
    exact (lastVisit_lt seq i (Nat.zero_lt_of_lt hsk)).le
  have hstal : k - lastVisit seq i k ≤ τ := staleness_le_of_goodStalenessEvent hG i hkK
  calc ‖gradient (f_i i) (x (lastVisit seq i k)) - gradient (f_i i) (x k)‖
      ≤ L * ‖x (lastVisit seq i k) - x k‖ := (hf i).lipschitz _ _
    _ ≤ L * (α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le_window_of_step hα0 hstep hlv_le hstal) (hf i).nonneg
    _ = L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by ring

private lemma sq_sum_Icc_le_mul_windowEnergy {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d))
    (τ k : ℕ) :
    (∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) ^ 2 ≤ (τ : ℝ) * windowEnergy g_seq τ k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 τ)
    (fun _ : ℕ ↦ (1 : ℝ)) (fun j ↦ ‖g_seq (k - j)‖)
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, mul_one, ← windowEnergy_def] at hcs
  exact hcs

/-- On `GoodStalenessEvent K τ seq`, the squared SAG gradient error at step `τ ≤ k ≤ K - 1`
satisfies `‖e_k‖ ^ 2 ≤ 4 * α ^ 2 * L ^ 2 * τ * U_k`. -/
theorem norm_gradError_sagGrad_sq_le {N d K τ : ℕ} [NeZero N] {L α : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hα0 : 0 ≤ α) {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq)
    {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) :
    ‖gradError f_i (sagIterate f_i seq α k) (sagGrad f_i seq (sagIterate f_i seq α) k)‖ ^ 2 ≤
      4 * α ^ 2 * L ^ 2 * (τ : ℝ) *
        windowEnergy (fun m ↦ sagGrad f_i seq (sagIterate f_i seq α) m) τ k := by
  set x := sagIterate f_i seq α
  set g_seq := fun m ↦ sagGrad f_i seq x m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hgrad_split : gradient (compositeObj f_i) (x k) =
      (1 / (N : ℝ)) • (gradient (f_i (seq k)) (x k) +
        ∑ i ∈ Finset.univ.erase (seq k), gradient (f_i i) (x k)) := by
    rw [gradient_compositeObj hf (x k)]
    congr 1
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (seq k))).symm
  have herr_eq : gradError f_i (x k) (g_seq k) =
      (1 / (N : ℝ)) • ∑ i ∈ Finset.univ.erase (seq k),
        (storedGrad f_i seq x i k - gradient (f_i i) (x k)) := by
    rw [gradError_def]
    dsimp only [g_seq]
    rw [sagGrad_eq_average, hgrad_split, ← smul_sub, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
  have hnorm_le : ‖gradError f_i (x k) (g_seq k)‖ ≤
      L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by
    rw [herr_eq, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hN_pos.le)]
    have hsum_le : ‖∑ i ∈ Finset.univ.erase (seq k),
        (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ ≤
        ∑ _i ∈ Finset.univ.erase (seq k),
          (L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        norm_storedGrad_sub_le_window hf hα0 hG (sagIterate_succ f_i seq α) hτk hkK i)
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hcard_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hterm_nn : 0 ≤ L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ :=
      mul_nonneg (mul_nonneg (hf 0).nonneg hα0) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    calc 1 / (N : ℝ) * ‖∑ i ∈ Finset.univ.erase (seq k),
          (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖
        ≤ 1 / (N : ℝ) * (((N - 1 : ℕ) : ℝ) *
            (L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hN_pos.le)
      _ ≤ 1 / (N : ℝ) * ((N : ℝ) * (L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖)) := by
          gcongr
      _ = L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by
          rw [one_div, inv_mul_cancel_left₀ hN_pos.ne']
  have hsq1 : ‖gradError f_i (x k) (g_seq k)‖ ^ 2 ≤
      (L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 := sq_sum_Icc_le_mul_windowEnergy g_seq τ k
  have hLα_nn : 0 ≤ L ^ 2 * α ^ 2 := by positivity
  have hU_nn : 0 ≤ (τ : ℝ) * windowEnergy g_seq τ k :=
    mul_nonneg (Nat.cast_nonneg _) (windowEnergy_nonneg g_seq τ k)
  calc ‖gradError f_i (x k) (g_seq k)‖ ^ 2
      ≤ L ^ 2 * α ^ 2 * (∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) ^ 2 := by
        linarith [show (L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) ^ 2 =
          L ^ 2 * α ^ 2 * (∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) ^ 2 by ring]
    _ ≤ L ^ 2 * α ^ 2 * ((τ : ℝ) * windowEnergy g_seq τ k) :=
        mul_le_mul_of_nonneg_left hsq2 hLα_nn
    _ ≤ 4 * α ^ 2 * L ^ 2 * (τ : ℝ) * windowEnergy g_seq τ k := by
        nlinarith

/-- On `GoodStalenessEvent K τ seq`, the squared SAGA gradient error at step `τ ≤ k ≤ K - 1`
satisfies `‖e_k‖ ^ 2 ≤ 4 * α ^ 2 * L ^ 2 * τ * U_k`. -/
theorem norm_gradError_sagaGrad_sq_le {N d K τ : ℕ} [NeZero N] {L α : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hα0 : 0 ≤ α) {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq)
    {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) :
    ‖gradError f_i (sagaIterate f_i seq α k) (sagaGrad f_i seq (sagaIterate f_i seq α) k)‖ ^ 2 ≤
      4 * α ^ 2 * L ^ 2 * (τ : ℝ) *
        windowEnergy (fun m ↦ sagaGrad f_i seq (sagaIterate f_i seq α) m) τ k := by
  set x := sagaIterate f_i seq α
  set g_seq := fun m ↦ sagaGrad f_i seq x m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have herr_eq : gradError f_i (x k) (g_seq k) =
      (1 / (N : ℝ)) • ∑ i : Fin N, (storedGrad f_i seq x i k - gradient (f_i i) (x k)) +
        (gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k) := by
    rw [gradError_def]
    dsimp only [g_seq]
    rw [sagaGrad_def, gradient_compositeObj hf (x k), add_sub_right_comm, ← smul_sub,
      ← Finset.sum_sub_distrib]
  have hbound_i : ∀ i : Fin N,
      ‖storedGrad f_i seq x i k - gradient (f_i i) (x k)‖ ≤
        L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := fun i ↦
    norm_storedGrad_sub_le_window hf hα0 hG (sagaIterate_succ f_i seq α) hτk hkK i
  have hnorm1 : ‖(1 / (N : ℝ)) • ∑ i : Fin N,
      (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ ≤
      L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hN_pos.le)]
    have hsum_le : ‖∑ i : Fin N, (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ ≤
        ∑ _i : Fin N, (L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hbound_i i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    calc 1 / (N : ℝ) * ‖∑ i : Fin N, (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖
        ≤ 1 / (N : ℝ) * ((N : ℝ) * (L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hN_pos.le)
      _ = L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by
          rw [one_div, inv_mul_cancel_left₀ hN_pos.ne']
  have hnorm2 : ‖gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k‖ ≤
      L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by
    rw [norm_sub_rev]
    exact hbound_i (seq k)
  have hnorm_le : ‖gradError f_i (x k) (g_seq k)‖ ≤
      2 * L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by
    calc ‖gradError f_i (x k) (g_seq k)‖
        ≤ ‖(1 / (N : ℝ)) • ∑ i : Fin N,
            (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ +
          ‖gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k‖ := by
          rw [herr_eq]; exact norm_add_le _ _
      _ ≤ 2 * L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖ := by linarith
  have hsq1 : ‖gradError f_i (x k) (g_seq k)‖ ^ 2 ≤
      (2 * L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 := sq_sum_Icc_le_mul_windowEnergy g_seq τ k
  calc ‖gradError f_i (x k) (g_seq k)‖ ^ 2
      ≤ 4 * α ^ 2 * L ^ 2 * (∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) ^ 2 := by
        linarith [show (2 * L * α * ∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) ^ 2 =
          4 * α ^ 2 * L ^ 2 * (∑ j ∈ Finset.Icc 1 τ, ‖g_seq (k - j)‖) ^ 2 by ring]
    _ ≤ 4 * α ^ 2 * L ^ 2 * ((τ : ℝ) * windowEnergy g_seq τ k) :=
        mul_le_mul_of_nonneg_left hsq2 (by positivity)
    _ = 4 * α ^ 2 * L ^ 2 * (τ : ℝ) * windowEnergy g_seq τ k := by ring

/-- Corollary: on `GoodStalenessEvent K τ seq`, the squared SAG gradient norm satisfies
`‖g_k^{SAG}‖ ^ 2 ≤ 2 ‖∇ f(x_k)‖ ^ 2 + 8 L ^ 2 τ α ^ 2 U_k` for `τ ≤ k ≤ K - 1`. -/
theorem norm_sagGrad_sq_le {N d K τ : ℕ} [NeZero N] {L α : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hα0 : 0 ≤ α) {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq)
    {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) :
    ‖sagGrad f_i seq (sagIterate f_i seq α) k‖ ^ 2 ≤
      2 * ‖gradient (compositeObj f_i) (sagIterate f_i seq α k)‖ ^ 2 +
        8 * L ^ 2 * (τ : ℝ) * α ^ 2 *
          windowEnergy (fun m ↦ sagGrad f_i seq (sagIterate f_i seq α) m) τ k := by
  set x := sagIterate f_i seq α
  set g_seq := fun m ↦ sagGrad f_i seq x m
  have hg_eq : g_seq k = gradient (compositeObj f_i) (x k) + gradError f_i (x k) (g_seq k) := by
    rw [gradError_def]; abel
  have h1 := norm_add_sq_le_two_mul
    (gradient (compositeObj f_i) (x k)) (gradError f_i (x k) (g_seq k))
  rw [← hg_eq] at h1
  have herr := norm_gradError_sagGrad_sq_le hf hα0 hG hτk hkK
  linarith

/-- Corollary: on `GoodStalenessEvent K τ seq`, the squared SAGA gradient norm satisfies
`‖g_k^{SAGA}‖ ^ 2 ≤ 2 ‖∇ f(x_k)‖ ^ 2 + 8 L ^ 2 τ α ^ 2 U_k` for `τ ≤ k ≤ K - 1`. -/
theorem norm_sagaGrad_sq_le {N d K τ : ℕ} [NeZero N] {L α : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hα0 : 0 ≤ α) {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq)
    {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) :
    ‖sagaGrad f_i seq (sagaIterate f_i seq α) k‖ ^ 2 ≤
      2 * ‖gradient (compositeObj f_i) (sagaIterate f_i seq α k)‖ ^ 2 +
        8 * L ^ 2 * (τ : ℝ) * α ^ 2 *
          windowEnergy (fun m ↦ sagaGrad f_i seq (sagaIterate f_i seq α) m) τ k := by
  set x := sagaIterate f_i seq α
  set g_seq := fun m ↦ sagaGrad f_i seq x m
  have hg_eq : g_seq k = gradient (compositeObj f_i) (x k) + gradError f_i (x k) (g_seq k) := by
    rw [gradError_def]; abel
  have h1 := norm_add_sq_le_two_mul
    (gradient (compositeObj f_i) (x k)) (gradError f_i (x k) (g_seq k))
  rw [← hg_eq] at h1
  have herr := norm_gradError_sagaGrad_sq_le hf hα0 hG hτk hkK
  linarith

end GradientError

/-! ### 3. Shifted-window energy identities and Lyapunov recursion -/

section LyapunovRecursion

/-- Fact 3.5: shifted-window identity `W_{k+1} = W_k - U_k + τ ‖g_k‖ ^ 2`. -/
theorem weightedWindowEnergy_succ_eq {d : ℕ} (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) :
    weightedWindowEnergy g_seq τ (k + 1) =
      weightedWindowEnergy g_seq τ k - windowEnergy g_seq τ k + (τ : ℝ) * ‖g_seq k‖ ^ 2 := by
  cases τ with
  | zero => simp
  | succ m =>
    have hleft : weightedWindowEnergy g_seq (m + 1) (k + 1) =
        ((m + 1 : ℕ) : ℝ) * ‖g_seq k‖ ^ 2 +
          ∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) * ‖g_seq (k - j)‖ ^ 2 := by
      simp only [weightedWindowEnergy_def]
      rw [← Finset.add_sum_erase (Finset.Icc 1 (m + 1)) _
        (Finset.mem_Icc.2 ⟨le_rfl, Nat.le_add_left 1 m⟩)]
      have h1 : (((m + 1 - 1 + 1 : ℕ) : ℝ) * ‖g_seq (k + 1 - 1)‖ ^ 2) =
          ((m + 1 : ℕ) : ℝ) * ‖g_seq k‖ ^ 2 := by simp
      rw [h1]
      congr 1
      symm
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_erase, Finset.mem_Icc]
        exact ⟨by omega, by omega, by omega⟩
      · intro j₁ _ j₂ _ h
        exact Nat.succ.inj h
      · intro b hb
        rw [Finset.mem_erase, Finset.mem_Icc] at hb
        refine ⟨b - 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hw : (m + 1 - (j + 1) + 1 : ℕ) = m + 1 - j := by omega
        have hk : (k + 1) - (j + 1) = k - j := Nat.succ_sub_succ k j
        rw [hw, hk]
    have hright : weightedWindowEnergy g_seq (m + 1) k - windowEnergy g_seq (m + 1) k =
        ∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) * ‖g_seq (k - j)‖ ^ 2 := by
      simp only [weightedWindowEnergy_def, windowEnergy_def, ← Finset.sum_sub_distrib]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      have htop : (((m + 1 - (m + 1) + 1 : ℕ) : ℝ) * ‖g_seq (k - (m + 1))‖ ^ 2 -
          ‖g_seq (k - (m + 1))‖ ^ 2) = 0 := by simp
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hw : ((m + 1 - j + 1 : ℕ) : ℝ) = ((m + 1 - j : ℕ) : ℝ) + 1 := by
        have : m + 1 - j + 1 = (m + 1 - j) + 1 := rfl
        exact_mod_cast this
      rw [hw]
      ring
    rw [hleft, hright]
    ring

/-- Fact 3.6: `W_k ≤ τ * U_k`. -/
theorem weightedWindowEnergy_le_mul_windowEnergy {d : ℕ}
    (g_seq : ℕ → EuclideanSpace ℝ (Fin d)) (τ k : ℕ) :
    weightedWindowEnergy g_seq τ k ≤ (τ : ℝ) * windowEnergy g_seq τ k := by
  simp only [weightedWindowEnergy_def, windowEnergy_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hle : ((τ - j + 1 : ℕ) : ℝ) ≤ (τ : ℝ) := by
    exact_mod_cast show τ - j + 1 ≤ τ by omega
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma inv_sixteen_mul_le_inv_four {L : ℝ} (hL : 0 < L) {τ : ℕ} (hτ : 0 < τ) :
    1 / (16 * L * (τ : ℝ)) ≤ 1 / (4 * L) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  nlinarith

/-- Intermediate one-step Lyapunov bound using only `L`-smoothness (step (c) of Lemma 3.7 and
the non-convex descent step in Section 3.4): for `α = 1 / (16 * L * τ)` (`0 < L`, `0 < τ`),
`V_{k+1} ≤ r_k - (α / 8) ‖∇ f(x_k)‖ ^ 2 + L α ^ 2 (W_k - (1 / 2) U_k)`. -/
private theorem lyapunovVal_step_c_of_bounds {N d : ℕ} {L : ℝ} (hL : 0 < L)
    {τ : ℕ} (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {x g_seq : ℕ → EuclideanSpace ℝ (Fin d)} (xStar : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hdesc : suboptGap f_i xStar (x (k + 1)) ≤
      suboptGap f_i xStar (x k) -
        ((1 / (16 * L * (τ : ℝ))) / 4) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
        (1 / (16 * L * (τ : ℝ))) * ‖gradError f_i (x k) (g_seq k)‖ ^ 2)
    (herr : ‖gradError f_i (x k) (g_seq k)‖ ^ 2 ≤
      4 * (1 / (16 * L * (τ : ℝ))) ^ 2 * L ^ 2 * (τ : ℝ) * windowEnergy g_seq τ k)
    (hg : ‖g_seq k‖ ^ 2 ≤
      2 * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
        8 * L ^ 2 * (τ : ℝ) * (1 / (16 * L * (τ : ℝ))) ^ 2 * windowEnergy g_seq τ k) :
    let α := 1 / (16 * L * (τ : ℝ))
    lyapunovVal f_i xStar L α g_seq τ x (k + 1) ≤
      suboptGap f_i xStar (x k) - (α / 8) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
        L * α ^ 2 * (weightedWindowEnergy g_seq τ k - (1 / 2 : ℝ) * windowEnergy g_seq τ k) := by
  intro α
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hLα2_nn : 0 ≤ L * α ^ 2 := mul_nonneg hL.le (sq_nonneg α)
  have hgnorm_nn : 0 ≤ ‖gradient (compositeObj f_i) (x k)‖ ^ 2 := sq_nonneg _
  have hU_nn : 0 ≤ windowEnergy g_seq τ k := windowEnergy_nonneg g_seq τ k
  have hc1 : 2 * L * (τ : ℝ) * α ^ 2 ≤ α / 8 := by
    have : 2 * L * (τ : ℝ) * α ^ 2 = α / 8 := by
      dsimp only [α]; field_simp [hL.ne', hτ_pos.ne']; norm_num
    linarith
  have hc2 : 4 * L ^ 2 * (τ : ℝ) * α ^ 3 ≤ L * α ^ 2 / 4 := by
    have : 4 * L ^ 2 * (τ : ℝ) * α ^ 3 = L * α ^ 2 / 4 := by
      dsimp only [α]; field_simp [hL.ne', hτ_pos.ne']; norm_num
    linarith
  have hc3 : 8 * L ^ 3 * (τ : ℝ) ^ 2 * α ^ 4 ≤ L * α ^ 2 / 4 := by
    have : 8 * L ^ 3 * (τ : ℝ) ^ 2 * α ^ 4 = L * α ^ 2 / 32 := by
      dsimp only [α]; field_simp [hL.ne', hτ_pos.ne']; norm_num
    linarith
  rw [lyapunovVal_apply, weightedWindowEnergy_succ_eq]
  have h1a : α * ‖gradError f_i (x k) (g_seq k)‖ ^ 2 ≤
      α * (4 * α ^ 2 * L ^ 2 * (τ : ℝ) * windowEnergy g_seq τ k) :=
    mul_le_mul_of_nonneg_left herr hα_pos.le
  have h1b : L * α ^ 2 *
      (weightedWindowEnergy g_seq τ k - windowEnergy g_seq τ k + (τ : ℝ) * ‖g_seq k‖ ^ 2) ≤
      L * α ^ 2 * (weightedWindowEnergy g_seq τ k - windowEnergy g_seq τ k +
        (τ : ℝ) * (2 * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
          8 * L ^ 2 * (τ : ℝ) * α ^ 2 * windowEnergy g_seq τ k)) := by
    refine mul_le_mul_of_nonneg_left ?_ hLα2_nn
    gcongr
  have h1 : suboptGap f_i xStar (x (k + 1)) +
      L * α ^ 2 *
        (weightedWindowEnergy g_seq τ k - windowEnergy g_seq τ k + (τ : ℝ) * ‖g_seq k‖ ^ 2) ≤
      (suboptGap f_i xStar (x k) - (α / 4) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
        α * (4 * α ^ 2 * L ^ 2 * (τ : ℝ) * windowEnergy g_seq τ k)) +
      L * α ^ 2 * (weightedWindowEnergy g_seq τ k - windowEnergy g_seq τ k +
        (τ : ℝ) * (2 * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
          8 * L ^ 2 * (τ : ℝ) * α ^ 2 * windowEnergy g_seq τ k)) := by
    linarith
  have hident :
      (suboptGap f_i xStar (x k) - (α / 4) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
        α * (4 * α ^ 2 * L ^ 2 * (τ : ℝ) * windowEnergy g_seq τ k)) +
      L * α ^ 2 * (weightedWindowEnergy g_seq τ k - windowEnergy g_seq τ k +
        (τ : ℝ) * (2 * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
          8 * L ^ 2 * (τ : ℝ) * α ^ 2 * windowEnergy g_seq τ k)) =
      suboptGap f_i xStar (x k) -
        (α / 4 - 2 * L * (τ : ℝ) * α ^ 2) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
        L * α ^ 2 * weightedWindowEnergy g_seq τ k +
        (4 * L ^ 2 * (τ : ℝ) * α ^ 3 + 8 * L ^ 3 * (τ : ℝ) ^ 2 * α ^ 4 - L * α ^ 2) *
          windowEnergy g_seq τ k := by ring
  rw [hident] at h1
  nlinarith

/-- Non-convex one-step Lyapunov descent for SAG: on `GoodStalenessEvent K τ seq` with `0 < L`,
`0 < τ`, and `α = 1 / (16 * L * τ)`, `V_{k+1} ≤ V_k - (α / 8) ‖∇ f(x_k)‖ ^ 2`
for `τ ≤ k ≤ K - 1`. -/
theorem lyapunovVal_sagIterate_nonconvex_succ_le {N d K τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq)
    (xStar : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagIterate f_i seq α
    let g_seq := fun m ↦ sagGrad f_i seq x m
    lyapunovVal f_i xStar L α g_seq τ x (k + 1) ≤
      lyapunovVal f_i xStar L α g_seq τ x k -
        (α / 8) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 := by
  intro α x g_seq
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hc := lyapunovVal_step_c_of_bounds hL hτ xStar k
    (suboptGap_sagIterate_succ_le hf hα0 (inv_sixteen_mul_le_inv_four hL hτ) seq xStar k)
    (norm_gradError_sagGrad_sq_le hf hα0 hG hτk hkK)
    (norm_sagGrad_sq_le hf hα0 hG hτk hkK)
  change lyapunovVal f_i xStar L α g_seq τ x (k + 1) ≤
      suboptGap f_i xStar (x k) - (α / 8) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
        L * α ^ 2 * (weightedWindowEnergy g_seq τ k - (1 / 2 : ℝ) * windowEnergy g_seq τ k) at hc
  have hLα2_nn : 0 ≤ L * α ^ 2 := mul_nonneg hL.le (sq_nonneg α)
  have hU_nn : 0 ≤ windowEnergy g_seq τ k := windowEnergy_nonneg g_seq τ k
  rw [lyapunovVal_apply] at hc
  rw [lyapunovVal_apply, lyapunovVal_apply]
  nlinarith

/-- Non-convex one-step Lyapunov descent for SAGA: on `GoodStalenessEvent K τ seq` with `0 < L`,
`0 < τ`, and `α = 1 / (16 * L * τ)`, `V_{k+1} ≤ V_k - (α / 8) ‖∇ f(x_k)‖ ^ 2`
for `τ ≤ k ≤ K - 1`. -/
theorem lyapunovVal_sagaIterate_nonconvex_succ_le {N d K τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq)
    (xStar : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagaIterate f_i seq α
    let g_seq := fun m ↦ sagaGrad f_i seq x m
    lyapunovVal f_i xStar L α g_seq τ x (k + 1) ≤
      lyapunovVal f_i xStar L α g_seq τ x k -
        (α / 8) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 := by
  intro α x g_seq
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hc := lyapunovVal_step_c_of_bounds hL hτ xStar k
    (suboptGap_sagaIterate_succ_le hf hα0 (inv_sixteen_mul_le_inv_four hL hτ) seq xStar k)
    (norm_gradError_sagaGrad_sq_le hf hα0 hG hτk hkK)
    (norm_sagaGrad_sq_le hf hα0 hG hτk hkK)
  change lyapunovVal f_i xStar L α g_seq τ x (k + 1) ≤
      suboptGap f_i xStar (x k) - (α / 8) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
        L * α ^ 2 * (weightedWindowEnergy g_seq τ k - (1 / 2 : ℝ) * windowEnergy g_seq τ k) at hc
  have hLα2_nn : 0 ≤ L * α ^ 2 := mul_nonneg hL.le (sq_nonneg α)
  have hU_nn : 0 ≤ windowEnergy g_seq τ k := windowEnergy_nonneg g_seq τ k
  rw [lyapunovVal_apply] at hc
  rw [lyapunovVal_apply, lyapunovVal_apply]
  nlinarith

private lemma telescoping_gradient_avg_of_descent {N d K τ : ℕ} {L : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hK : 2 * τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {x g_seq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hdesc : ∀ k, τ ≤ k → k ≤ K - 1 →
      lyapunovVal f_i xStar L (1 / (16 * L * (τ : ℝ))) g_seq τ x (k + 1) ≤
        lyapunovVal f_i xStar L (1 / (16 * L * (τ : ℝ))) g_seq τ x k -
          ((1 / (16 * L * (τ : ℝ))) / 8) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2) :
    (1 / ((K - τ : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (x k)‖ ^ 2 ≤
      256 * L * (τ : ℝ) *
        lyapunovVal f_i xStar L (1 / (16 * L * (τ : ℝ))) g_seq τ x τ / (K : ℝ) := by
  set α := 1 / (16 * L * (τ : ℝ))
  set V := fun m ↦ lyapunovVal f_i xStar L α g_seq τ x m
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hKτ_pos : (0 : ℝ) < ((K - τ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have htele : ∀ m, τ ≤ m → m ≤ K →
      (α / 8) * ∑ k ∈ Finset.Ico τ m, ‖gradient (compositeObj f_i) (x k)‖ ^ 2 ≤ V τ - V m := by
    intro m hτm hmK
    induction m with
    | zero =>
      have : τ = 0 := Nat.le_zero.1 hτm
      omega
    | succ m ih =>
      rcases eq_or_lt_of_le hτm with rfl | hlt
      · simp
      · have hτm' : τ ≤ m := Nat.lt_succ_iff.1 hlt
        have hmK' : m ≤ K - 1 := by omega
        rw [Finset.sum_Ico_succ_top hτm', mul_add]
        have hstep := hdesc m hτm' hmK'
        have hprev := ih hτm' (Nat.le_of_succ_le hmK)
        linarith
  have hVK_nn : 0 ≤ V K := by
    have hgap : 0 ≤ suboptGap f_i xStar (x K) :=
      sub_nonneg.2 (hmin (Set.mem_univ (x K)))
    exact hgap.trans (suboptGap_le_lyapunovVal f_i xStar hL.le α g_seq τ x K)
  have hsum_le : ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (x k)‖ ^ 2 ≤
      8 * V τ / α := by
    have h1 := htele K (by omega) le_rfl
    have h2 : (α / 8) * ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (x k)‖ ^ 2 ≤ V τ := by
      linarith
    rw [le_div_iff₀ hα_pos]
    linarith
  have hVτ_nn : 0 ≤ V τ := by
    have hgap : 0 ≤ suboptGap f_i xStar (x τ) :=
      sub_nonneg.2 (hmin (Set.mem_univ (x τ)))
    exact hgap.trans (suboptGap_le_lyapunovVal f_i xStar hL.le α g_seq τ x τ)
  have hK_le : (K : ℝ) ≤ 2 * ((K - τ : ℕ) : ℝ) := by
    have : K ≤ 2 * (K - τ) := by omega
    exact_mod_cast this
  calc (1 / ((K - τ : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (x k)‖ ^ 2
      ≤ (1 / ((K - τ : ℕ) : ℝ)) * (8 * V τ / α) :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hKτ_pos.le)
    _ = 128 * L * (τ : ℝ) * V τ / ((K - τ : ℕ) : ℝ) := by
        dsimp only [α]; field_simp [hL.ne', hτ_pos.ne', hKτ_pos.ne']; ring
    _ ≤ 256 * L * (τ : ℝ) * V τ / (K : ℝ) := by
        rw [div_le_div_iff₀ hKτ_pos hK_pos]
        have hcoeff_nn : 0 ≤ 128 * L * (τ : ℝ) * V τ := by positivity
        nlinarith

/-- Deterministic non-convex stationarity rate for SAG on `GoodStalenessEvent K τ seq`
when `K ≥ 2 * τ`. -/
theorem avg_norm_gradient_sq_sagIterate_le {N d K τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hK : 2 * τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagIterate f_i seq α
    let g_seq := fun m ↦ sagGrad f_i seq x m
    (1 / ((K - τ : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (x k)‖ ^ 2 ≤
      256 * L * (τ : ℝ) * lyapunovVal f_i xStar L α g_seq τ x τ / (K : ℝ) :=
  telescoping_gradient_avg_of_descent hL hτ hK hmin
    fun _ hτk hkK ↦ lyapunovVal_sagIterate_nonconvex_succ_le hL hτ hf hG xStar hτk hkK

/-- Deterministic non-convex stationarity rate for SAGA on `GoodStalenessEvent K τ seq`
when `K ≥ 2 * τ`. -/
theorem avg_norm_gradient_sq_sagaIterate_le {N d K τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hK : 2 * τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagaIterate f_i seq α
    let g_seq := fun m ↦ sagaGrad f_i seq x m
    (1 / ((K - τ : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Ico τ K, ‖gradient (compositeObj f_i) (x k)‖ ^ 2 ≤
      256 * L * (τ : ℝ) * lyapunovVal f_i xStar L α g_seq τ x τ / (K : ℝ) :=
  telescoping_gradient_avg_of_descent hL hτ hK hmin
    fun _ hτk hkK ↦ lyapunovVal_sagaIterate_nonconvex_succ_le hL hτ hf hG xStar hτk hkK

private theorem lyapunovVal_sc_succ_of_step_c {N d : ℕ} {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {τ : ℕ} (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L (compositeObj f_i) (gradient (compositeObj f_i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {x g_seq : ℕ → EuclideanSpace ℝ (Fin d)} (k : ℕ)
    (hstepc : lyapunovVal f_i xStar L (1 / (16 * L * (τ : ℝ))) g_seq τ x (k + 1) ≤
      suboptGap f_i xStar (x k) -
        ((1 / (16 * L * (τ : ℝ))) / 8) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 +
        L * (1 / (16 * L * (τ : ℝ))) ^ 2 *
          (weightedWindowEnergy g_seq τ k - (1 / 2 : ℝ) * windowEnergy g_seq τ k)) :
    let α := 1 / (16 * L * (τ : ℝ))
    lyapunovVal f_i xStar L α g_seq τ x (k + 1) ≤
      (1 - α * μ / 4) * lyapunovVal f_i xStar L α g_seq τ x k := by
  intro α
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hLα2_nn : 0 ≤ L * α ^ 2 := mul_nonneg hL.le (sq_nonneg α)
  have hpl := two_mul_mu_mul_sub_le_norm_gradient_sq hμ hconv hsmooth hmin (x k)
  have hr_part : suboptGap f_i xStar (x k) - (α / 8) * ‖gradient (compositeObj f_i) (x k)‖ ^ 2 ≤
      (1 - α * μ / 4) * suboptGap f_i xStar (x k) := by
    simp only [suboptGap_apply] at hpl ⊢
    nlinarith
  have hw_fact := weightedWindowEnergy_le_mul_windowEnergy g_seq τ k
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : ∀ y : EuclideanSpace ℝ (Fin 0), y = 0 := fun y ↦ Subsingleton.elim y 0
    simp [lyapunovVal_apply, suboptGap_apply, weightedWindowEnergy_apply, hsub]
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨⟨0, (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1, fun h ↦ by
        have := congr_fun (congr_arg (WithLp.equiv 2 (Fin d → ℝ)) h) ⟨0, hd⟩
        simp at this⟩⟩
    have hμ_le_L : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
    have hαμ_le : α * μ / 4 ≤ 1 / (2 * (τ : ℝ)) := by
      have h1 : α * μ / 4 ≤ α * L / 4 := by nlinarith
      have h2 : α * L / 4 = 1 / (64 * (τ : ℝ)) := by
        dsimp only [α]; field_simp [hL.ne', hτ_pos.ne']; norm_num
      calc α * μ / 4 ≤ α * L / 4 := h1
        _ = 1 / (64 * (τ : ℝ)) := h2
        _ ≤ 1 / (2 * (τ : ℝ)) := by gcongr; norm_num
    have hw_part : weightedWindowEnergy g_seq τ k - (1 / 2 : ℝ) * windowEnergy g_seq τ k ≤
        (1 - α * μ / 4) * weightedWindowEnergy g_seq τ k := by
      have hW_nn : 0 ≤ weightedWindowEnergy g_seq τ k := weightedWindowEnergy_nonneg g_seq τ k
      have h1 : weightedWindowEnergy g_seq τ k - (1 / 2 : ℝ) * windowEnergy g_seq τ k ≤
          (1 - 1 / (2 * (τ : ℝ))) * weightedWindowEnergy g_seq τ k := by
        have : (1 / (2 * (τ : ℝ))) * weightedWindowEnergy g_seq τ k ≤
            (1 / 2 : ℝ) * windowEnergy g_seq τ k := by
          rw [show (1 / (2 * (τ : ℝ))) * weightedWindowEnergy g_seq τ k =
            (1 / 2 : ℝ) * (weightedWindowEnergy g_seq τ k / (τ : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hτ_pos).2 hw_fact) (by norm_num)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hW_nn)
    rw [lyapunovVal_apply] at hstepc
    rw [lyapunovVal_apply, lyapunovVal_apply]
    have hdist :
        (1 - α * μ / 4) * (suboptGap f_i xStar (x k) + L * α ^ 2 * weightedWindowEnergy g_seq τ k) =
        (1 - α * μ / 4) * suboptGap f_i xStar (x k) +
          L * α ^ 2 * ((1 - α * μ / 4) * weightedWindowEnergy g_seq τ k) := by ring
    rw [hdist]
    dsimp only [α] at hstepc ⊢
    nlinarith

/-- One-step Lyapunov contraction for SAG in the `μ`-strongly convex case: on
`GoodStalenessEvent K τ seq` with `0 < L`, `0 < μ`, `0 < τ`, and `α = 1 / (16 * L * τ)`,
`V_{k+1} ≤ (1 - α * μ / 4) * V_k` for `τ ≤ k ≤ K - 1`. -/
theorem lyapunovVal_sagIterate_succ_le {N d K τ : ℕ} [NeZero N] {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq)
    {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagIterate f_i seq α
    let g_seq := fun m ↦ sagGrad f_i seq x m
    lyapunovVal f_i xStar L α g_seq τ x (k + 1) ≤
      (1 - α * μ / 4) * lyapunovVal f_i xStar L α g_seq τ x k := by
  intro α x g_seq
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  exact lyapunovVal_sc_succ_of_step_c hL hμ hτ (hasLipschitzGrad_compositeObj hf) hconv hmin k
    (lyapunovVal_step_c_of_bounds hL hτ xStar k
      (suboptGap_sagIterate_succ_le hf hα0 (inv_sixteen_mul_le_inv_four hL hτ) seq xStar k)
      (norm_gradError_sagGrad_sq_le hf hα0 hG hτk hkK)
      (norm_sagGrad_sq_le hf hα0 hG hτk hkK))

/-- One-step Lyapunov contraction for SAGA in the `μ`-strongly convex case: on
`GoodStalenessEvent K τ seq` with `0 < L`, `0 < μ`, `0 < τ`, and `α = 1 / (16 * L * τ)`,
`V_{k+1} ≤ (1 - α * μ / 4) * V_k` for `τ ≤ k ≤ K - 1`. -/
theorem lyapunovVal_sagaIterate_succ_le {N d K τ : ℕ} [NeZero N] {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq)
    {k : ℕ} (hτk : τ ≤ k) (hkK : k ≤ K - 1) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagaIterate f_i seq α
    let g_seq := fun m ↦ sagaGrad f_i seq x m
    lyapunovVal f_i xStar L α g_seq τ x (k + 1) ≤
      (1 - α * μ / 4) * lyapunovVal f_i xStar L α g_seq τ x k := by
  intro α x g_seq
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  exact lyapunovVal_sc_succ_of_step_c hL hμ hτ (hasLipschitzGrad_compositeObj hf) hconv hmin k
    (lyapunovVal_step_c_of_bounds hL hτ xStar k
      (suboptGap_sagaIterate_succ_le hf hα0 (inv_sixteen_mul_le_inv_four hL hτ) seq xStar k)
      (norm_gradError_sagaGrad_sq_le hf hα0 hG hτk hkK)
      (norm_sagaGrad_sq_le hf hα0 hG hτk hkK))

private theorem iterate_lyapunov_pow_le {N d K τ : ℕ} {L μ : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hτK : τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L (compositeObj f_i) (gradient (compositeObj f_i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {x g_seq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hstep : ∀ k, τ ≤ k → k ≤ K - 1 →
      lyapunovVal f_i xStar L (1 / (16 * L * (τ : ℝ))) g_seq τ x (k + 1) ≤
        (1 - (1 / (16 * L * (τ : ℝ))) * μ / 4) *
          lyapunovVal f_i xStar L (1 / (16 * L * (τ : ℝ))) g_seq τ x k) :
    let α := 1 / (16 * L * (τ : ℝ))
    suboptGap f_i xStar (x K) ≤
      (1 - α * μ / 4) ^ (K - τ) * lyapunovVal f_i xStar L α g_seq τ x τ := by
  intro α
  set V := fun m ↦ lyapunovVal f_i xStar L α g_seq τ x m
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : ∀ y : EuclideanSpace ℝ (Fin 0), y = 0 := fun y ↦ Subsingleton.elim y 0
    have hVτ0 : V τ = 0 := by
      simp [V, lyapunovVal_apply, suboptGap_apply, weightedWindowEnergy_apply, hsub]
    have hgap0 : suboptGap f_i xStar (x K) = 0 := by simp [suboptGap_apply, hsub]
    dsimp only [V] at hVτ0
    rw [hgap0, hVτ0, mul_zero]
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨⟨0, (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1, fun h ↦ by
        have := congr_fun (congr_arg (WithLp.equiv 2 (Fin d → ℝ)) h) ⟨0, hd⟩
        simp at this⟩⟩
    have hμ_le_L : μ ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
    have hq_nn : 0 ≤ 1 - α * μ / 4 := by
      have h1 : α * μ / 4 ≤ α * L / 4 := by nlinarith
      have h2 : α * L / 4 = 1 / (64 * (τ : ℝ)) := by
        dsimp only [α]; field_simp [hL.ne', hτ_pos.ne']; norm_num
      have h3 : (1 : ℝ) ≤ 64 * (τ : ℝ) := by
        have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
        linarith
      have h4 : 1 / (64 * (τ : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 h3
      linarith
    have hpow : ∀ m, τ ≤ m → m ≤ K → V m ≤ (1 - α * μ / 4) ^ (m - τ) * V τ := by
      intro m hτm hmK
      induction m with
      | zero =>
        have : τ = 0 := Nat.le_zero.1 hτm
        omega
      | succ m ih =>
        rcases eq_or_lt_of_le hτm with rfl | hlt
        · simp
        · have hτm' : τ ≤ m := Nat.lt_succ_iff.1 hlt
          have hmK' : m ≤ K - 1 := by omega
          have hsub_eq : m + 1 - τ = (m - τ) + 1 := by omega
          rw [hsub_eq, pow_succ', mul_assoc]
          exact (hstep m hτm' hmK').trans
            (mul_le_mul_of_nonneg_left (ih hτm' (Nat.le_of_succ_le hmK)) hq_nn)
    have hgap_le : suboptGap f_i xStar (x K) ≤ V K :=
      suboptGap_le_lyapunovVal f_i xStar hL.le α g_seq τ x K
    exact hgap_le.trans (hpow K hτK le_rfl)

/-- Iterated Lyapunov bound for SAG: on `GoodStalenessEvent K τ seq` with `0 < L`, `0 < μ`,
`0 < τ`, `τ ≤ K`, and `α = 1 / (16 * L * τ)`,
`f(x_K) - f(x^*) ≤ (1 - α * μ / 4) ^ (K - τ) * V_τ`. -/
theorem suboptGap_sagIterate_le_pow_mul_lyapunovVal {N d K τ : ℕ} [NeZero N] {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hτ : 0 < τ) (hτK : τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagIterate f_i seq α
    let g_seq := fun m ↦ sagGrad f_i seq x m
    suboptGap f_i xStar (x K) ≤
      (1 - α * μ / 4) ^ (K - τ) * lyapunovVal f_i xStar L α g_seq τ x τ :=
  iterate_lyapunov_pow_le hL hτ hτK (hasLipschitzGrad_compositeObj hf) hconv hmin
    fun _ hτk hkK ↦ lyapunovVal_sagIterate_succ_le hL hμ hτ hf hconv hmin hG hτk hkK

/-- Iterated Lyapunov bound for SAGA: on `GoodStalenessEvent K τ seq` with `0 < L`, `0 < μ`,
`0 < τ`, `τ ≤ K`, and `α = 1 / (16 * L * τ)`,
`f(x_K) - f(x^*) ≤ (1 - α * μ / 4) ^ (K - τ) * V_τ`. -/
theorem suboptGap_sagaIterate_le_pow_mul_lyapunovVal {N d K τ : ℕ} [NeZero N] {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hτ : 0 < τ) (hτK : τ ≤ K)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    (hconv : StrongConvexOn Set.univ μ (compositeObj f_i))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {seq : ℕ → Fin N} (hG : GoodStalenessEvent K τ seq) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagaIterate f_i seq α
    let g_seq := fun m ↦ sagaGrad f_i seq x m
    suboptGap f_i xStar (x K) ≤
      (1 - α * μ / 4) ^ (K - τ) * lyapunovVal f_i xStar L α g_seq τ x τ :=
  iterate_lyapunov_pow_le hL hτ hτK (hasLipschitzGrad_compositeObj hf) hconv hmin
    fun _ hτk hkK ↦ lyapunovVal_sagaIterate_succ_le hL hμ hτ hf hconv hmin hG hτk hkK

end LyapunovRecursion

end Papers.arxiv_2602_05304

end
