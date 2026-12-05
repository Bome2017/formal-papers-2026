module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.Learners

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algebraic Closure, Bregman Contraction, Switching Accounting, and Doubling

Core lemmas for `arXiv:2610.36097v1` (`lem:exact-closure`, `lem:symmetry-contraction`,
`lem:switch-accounting`, `lem:doubling`), proved under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Implicit Quadratic Regret Inequality (`lem:exact-closure`) -/

private theorem sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- Lemma `lem:exact-closure`: if `A, b, Δ ≥ 0`, `Δ + R ≥ 0`, and
`R ≤ A + b * √(Δ + R)`, then `R ≤ (3 / 2) * (A + b ^ 2) + b * √Δ`. -/
theorem exact_closure {A b Δ R : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hΔ : 0 ≤ Δ)
    (hΔR : 0 ≤ Δ + R) (hR : R ≤ A + b * Real.sqrt (Δ + R)) :
    R ≤ (3 / 2 : ℝ) * (A + b ^ 2) + b * Real.sqrt Δ := by
  by_cases hRA : R ≤ A
  · nlinarith [sq_nonneg b, mul_nonneg hb (Real.sqrt_nonneg Δ)]
  · have hsq : (R - A) ^ 2 ≤ b ^ 2 * (Δ + R) := by
      simpa [mul_pow, Real.sq_sqrt hΔR] using
        pow_le_pow_left₀ (by linarith) (by linarith : R - A ≤ b * Real.sqrt (Δ + R)) 2
    have hcs : (R - (A + b ^ 2 / 2)) ^ 2 ≤ b ^ 2 * (Δ + A + b ^ 2 / 4) := by linarith
    have hroot : R - (A + b ^ 2 / 2) ≤ b * Real.sqrt (Δ + A + b ^ 2 / 4) :=
      ((le_abs_self _).trans_eq (Real.sqrt_sq_eq_abs _).symm).trans ((Real.sqrt_le_sqrt
        hcs).trans_eq (by rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]))
    have hs1 : Real.sqrt (Δ + A + b ^ 2 / 4) ≤ Real.sqrt Δ + Real.sqrt (A + b ^ 2 / 4) :=
      add_assoc Δ A (b ^ 2 / 4) ▸ sqrt_add_le_add_sqrt hΔ (by positivity)
    have hs2 : Real.sqrt (A + b ^ 2 / 4) ≤ Real.sqrt A + b / 2 :=
      (sqrt_add_le_add_sqrt hA (by positivity)).trans_eq
        (by rw [show b ^ 2 / 4 = (b / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)])
    nlinarith [sq_nonneg (Real.sqrt A - b), Real.mul_self_sqrt hA,
      mul_le_mul_of_nonneg_left (hs1.trans (add_le_add le_rfl hs2)) hb]

/-! ### 2. Segment Contraction from Approximate Symmetry (`lem:symmetry-contraction`) -/

/-- Bregman divergence of any function vanishes on the diagonal. -/
@[simp] theorem bregmanDiv_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (G : E → ℝ) (x : E) : bregmanDiv G x x = 0 := by simp [bregmanDiv_apply]

/-- Lemma `lem:symmetry-contraction`: if `P` is convex and differentiable on open convex `D`,
`u, v ∈ D`, `A > 0`, and `D_P(u, u_t) ≥ A⁻¹ D_P(u_t, u)` on `u_t = u + t(v - u)` (`t ∈ (0, 1]`),
then `D_P(u_t, u) ≤ t ^ (1 + 1 / A) D_P(v, u)` for `t ∈ [0, 1]`. -/
theorem bregmanDiv_segment_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD_open : IsOpen D) {P : E → ℝ} (hP_conv : ConvexOn ℝ D P)
    (hP_diff : DifferentiableOn ℝ P D) {u v : E} (hu : u ∈ D) (hv : v ∈ D)
    {A : ℝ} (hA : 0 < A)
    (hsymm : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      A⁻¹ * bregmanDiv P (u + t • (v - u)) u ≤ bregmanDiv P u (u + t • (v - u))) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      bregmanDiv P (u + t • (v - u)) u ≤ t ^ (1 + 1 / A) * bregmanDiv P v u := by
  let u_t : ℝ → E := fun t ↦ u + t • (v - u); let B : ℝ → ℝ := fun t ↦ bregmanDiv P (u_t t) u
  have hB_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B ⟪∇ P (u_t t) - ∇ P u, v - u⟫_ℝ t := by
    intro t ht
    have hdt := hP_diff.differentiableAt (hD_open.mem_nhds (hP_conv.1.add_smul_sub_mem hu hv ht))
    have hPd : HasDerivAt (fun s ↦ P (u_t s)) ⟪∇ P (u_t t), v - u⟫_ℝ t := by
      simpa [u_t, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hdt.hasGradientAt.hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_id t).smul_const (v - u)).const_add u)
    have hlin := ((hasDerivAt_id t).mul_const ⟪∇ P u, v - u⟫_ℝ).const_add (P u)
    rw [show B = fun s ↦ P (u_t s) - (P u + s * ⟪∇ P u, v - u⟫_ℝ) by
      ext s; simp only [B, bregmanDiv_apply, u_t, add_sub_cancel_left, inner_smul_right]; ring,
      inner_sub_left]; exact hPd.sub (by simpa using hlin)
  let α : ℝ := 1 + 1 / A; let f : ℝ → ℝ := fun t ↦ t ^ (-α) * B t
  let f' : ℝ → ℝ := fun t ↦ (-α * t ^ (-α - 1)) * B t + t ^ (-α) * ⟪∇ P (u_t t) - ∇ P u, v - u⟫_ℝ
  have hf_d : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    simpa [Pi.mul_def, f, f'] using (Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.1.ne')).mul
      (hB_d t (Set.Ioc_subset_Icc_self ht))
  have hf'_nn : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ f' t := fun t ht ↦ by
    have hpow : t ^ (-α) = t ^ (-α - 1) * t := by
      symm; rw [← Real.rpow_add_one ht.1.ne', sub_add_cancel]
    have hdiff : t * ⟪∇ P (u_t t) - ∇ P u, v - u⟫_ℝ - B t = bregmanDiv P u (u_t t) := by
      dsimp only [B]; rw [show t * ⟪∇ P (u_t t) - ∇ P u, v - u⟫_ℝ =
        ⟪∇ P (u_t t) - ∇ P u, u_t t - u⟫_ℝ by simp [u_t, inner_smul_right], bregmanDiv_apply,
        bregmanDiv_apply, show u - u_t t = -(u_t t - u) by abel, inner_neg_right, inner_sub_left]
      ring
    rw [show f' t = t ^ (-α - 1) * (bregmanDiv P u (u_t t) - A⁻¹ * B t) by
      dsimp only [f']; rw [hpow, ← hdiff, show α = 1 + A⁻¹ by simp [α, one_div]]; ring]
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (sub_nonneg.2 (hsymm t ht))
  have hf_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc (0 : ℝ) 1)
    (fun t ht ↦ (hf_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf_d t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hf'_nn t (interior_subset ht))
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [show (1 + A⁻¹ : ℝ) ≠ 0 by positivity]
  · have hmul := mul_le_mul_of_nonneg_left
      ((hf_mono ⟨ht_pos, ht.2⟩ ⟨zero_lt_one, le_rfl⟩ ht.2).trans_eq
        (by simp [f, B, u_t] : f 1 = bregmanDiv P v u)) (Real.rpow_nonneg ht_pos.le α)
    rw [show t ^ α * f t = B t by simp [f, ← mul_assoc, ← Real.rpow_add ht_pos]] at hmul
    simpa [B, u_t, α] using hmul

/-! ### 3. Switching Accounting and Invariants (`lem:switch-accounting`) -/

private theorem ico_mem {t a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b')
    (ht : t ∈ Finset.Ico a b) : t ∈ Finset.Ico a' b' :=
  Finset.mem_Ico.2 ⟨ha.trans (Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩

private theorem mono_of_step_le (f : ℕ → ℝ) {T : ℕ} (hstep : ∀ t < T, f t ≤ f (t + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) : f i ≤ f j := by
  induction j with | zero => obtain rfl := Nat.le_zero.1 hij; rfl | succ j ih =>
    exact (Nat.eq_or_lt_of_le hij).elim (fun h ↦ by subst h; rfl) fun hlt ↦
      (ih (Nat.lt_succ_iff.1 hlt) (Nat.le_of_succ_le hj)).trans (hstep j (Nat.lt_of_succ_le hj))

private theorem eq_of_step_eq_ico (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ t ∈ Finset.Ico a b, f (t + 1) = f t) : f b = f a := by
  induction b with | zero => obtain rfl := Nat.le_zero.1 hab; rfl | succ b ih =>
    exact (Nat.eq_or_lt_of_le hab).elim (fun h ↦ by subst h; rfl) (fun hlt ↦ by
      rw [hstep b (Finset.mem_Ico.2 ⟨Nat.lt_succ_iff.1 hlt, Nat.lt_succ_self b⟩),
        ih (Nat.lt_succ_iff.1 hlt) fun t ht ↦ hstep t (ico_mem le_rfl (Nat.le_succ b) ht)])

private theorem exists_max_le (P : ℕ → Prop) (n : ℕ) (h0 : P 0) :
    ∃ m ≤ n, P m ∧ ∀ k ≤ n, P k → k ≤ m := by
  classical
  let S := (Finset.range (n + 1)).filter P
  have hm := Finset.mem_filter.1
    (S.max'_mem ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos n), h0⟩⟩)
  exact ⟨S.max' _, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm.1), hm.2,
    fun k hk hPk ↦ S.le_max' k (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hPk⟩)⟩

private theorem exists_min_ico (P : ℕ → Prop) {a b : ℕ} (hex : ∃ t ∈ Finset.Ico a b, P t) :
    ∃ m ∈ Finset.Ico a b, P m ∧ ∀ t ∈ Finset.Ico a b, P t → m ≤ t := by
  classical
  let S := (Finset.Ico a b).filter P; obtain ⟨t₀, ht₀, hPt₀⟩ := hex
  have hm := Finset.mem_filter.1 (S.min'_mem ⟨t₀, Finset.mem_filter.2 ⟨ht₀, hPt₀⟩⟩)
  exact ⟨S.min' _, hm.1, hm.2, fun t ht hPt ↦ S.min'_le t (Finset.mem_filter.2 ⟨ht, hPt⟩)⟩

/-- Abstract switching trace conditions up to horizon `T`, matching `alg:lp-hybrid`. -/
structure HybridSwitchTrace (c : ℝ) (mode : ℕ → HybridMode) (A Q M : ℕ → ℝ) (T : ℕ) : Prop where
  /-- Initial mode is FTL. -/ mode_zero : mode 0 = .ftl
  /-- Initial FTL regret counter is `0`. -/ A_zero : A 0 = 0
  /-- Initial FTRL regret counter is `0`. -/ Q_zero : Q 0 = 0
  /-- Initial running maximum is `0`. -/ M_zero : M 0 = 0
  /-- Updates and entry test on FTL rounds `t < T`. -/
  ftl_step : ∀ t < T, mode t = .ftl →
    Q (t + 1) = Q t ∧ M (t + 1) = M t ∧ 0 ≤ A (t + 1) - A t ∧ A (t + 1) - A t ≤ 2 ∧
    mode (t + 1) = if 4 * (c + M t) < A (t + 1) then .ftrl else .ftl
  /-- Updates and return test on FTRL rounds `t < T`. -/
  ftrl_step : ∀ t < T, mode t = .ftrl →
    A (t + 1) = A t ∧ Q (t + 1) - Q t ≤ 2 ∧ M (t + 1) = max (M t) (Q (t + 1)) ∧
    mode (t + 1) = if A t < 2 * (c + M (t + 1)) then .ftl else .ftrl

section TraceLemmas
variable {c : ℝ} {mode : ℕ → HybridMode} {A Q M : ℕ → ℝ} {T : ℕ}

/-- Running maximum `M` is nondecreasing up to horizon `T`. -/
theorem HybridSwitchTrace.mono_M (h : HybridSwitchTrace c mode A Q M T)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) : M i ≤ M j :=
  mono_of_step_le M (fun t ht ↦ by cases hm : mode t with
    | ftl => linarith [(h.ftl_step t ht hm).2.1]
    | ftrl => rw [(h.ftrl_step t ht hm).2.2.1]; exact le_max_left _ _) hij hj

/-- Accumulated FTL regret `A` is nondecreasing up to horizon `T`. -/
theorem HybridSwitchTrace.mono_A (h : HybridSwitchTrace c mode A Q M T)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) : A i ≤ A j :=
  mono_of_step_le A (fun t ht ↦ by cases hm : mode t with
    | ftl => linarith [(h.ftl_step t ht hm).2.2.1]
    | ftrl => exact (h.ftrl_step t ht hm).1.symm.le) hij hj

/-- `M t` is nonnegative for all `t ≤ T`. -/
theorem HybridSwitchTrace.nonneg_M (h : HybridSwitchTrace c mode A Q M T)
    {t : ℕ} (ht : t ≤ T) : 0 ≤ M t := by simpa [h.M_zero] using h.mono_M (Nat.zero_le t) ht

private theorem HybridSwitchTrace.core_invariants (h : HybridSwitchTrace c mode A Q M T)
    (hc1 : 1 < c) (hc2 : c < 2) :
    ∀ t ≤ T, Q t ≤ M t ∧ (mode t = .ftrl → 2 * (c + M t) ≤ A t) ∧ M t ≤ A t / 2 + 2 - c := by
  intro t ht; induction t with
  | zero => rw [h.Q_zero, h.M_zero, h.A_zero, h.mode_zero]; exact ⟨le_rfl, by simp, by linarith⟩
  | succ t ih =>
    have ht' := Nat.le_of_succ_le ht; obtain ⟨_, ihftrl, _⟩ := ih ht'; have := h.nonneg_M ht'
    cases hm : mode t with
    | ftl => obtain ⟨_, _, _, _, hm1⟩ := h.ftl_step t (Nat.lt_of_succ_le ht) hm
             exact ⟨by linarith, fun e ↦ by rw [hm1] at e; split_ifs at e; linarith, by linarith⟩
    | ftrl =>
      obtain ⟨hA, _, hM, hm1⟩ := h.ftrl_step t (Nat.lt_of_succ_le ht) hm; have := ihftrl hm
      exact ⟨hM ▸ le_max_right _ _, fun e ↦ by rw [hm1] at e; split_ifs at e; linarith,
        by rw [hM, hA]; exact max_le (by linarith) (by linarith)⟩

/-- `Q t ≤ M t` for all `t ≤ T`. -/
theorem HybridSwitchTrace.Q_le_M (h : HybridSwitchTrace c mode A Q M T) (hc1 : 1 < c)
    (hc2 : c < 2) {t : ℕ} (ht : t ≤ T) : Q t ≤ M t := (h.core_invariants hc1 hc2 t ht).1

/-- Before every FTRL round `t ≤ T`, `2 * (c + M t) ≤ A t`. -/
theorem HybridSwitchTrace.two_mul_add_M_le_A_of_ftrl (h : HybridSwitchTrace c mode A Q M T)
    (hc1 : 1 < c) (hc2 : c < 2) {t : ℕ} (ht : t ≤ T) (hm : mode t = .ftrl) :
    2 * (c + M t) ≤ A t := (h.core_invariants hc1 hc2 t ht).2.1 hm

/-- Running maximum bound `M t ≤ A t / 2 + 2 - c` for all `t ≤ T`. -/
theorem HybridSwitchTrace.M_le_half_A_add (h : HybridSwitchTrace c mode A Q M T) (hc1 : 1 < c)
    (hc2 : c < 2) {t : ℕ} (ht : t ≤ T) : M t ≤ A t / 2 + 2 - c :=
  (h.core_invariants hc1 hc2 t ht).2.2

/-- Balance bound `A t ≤ 4 * (c + M t) + 2` (and `A t ≤ 4 * (c + M t)` before FTL rounds). -/
theorem HybridSwitchTrace.A_le_four_mul_add_two (h : HybridSwitchTrace c mode A Q M T)
    (hc1 : 1 < c) : ∀ t ≤ T, (mode t = .ftl → A t ≤ 4 * (c + M t)) ∧ A t ≤ 4 * (c + M t) + 2 := by
  intro t ht; induction t with
  | zero => rw [h.A_zero, h.M_zero]; exact ⟨fun _ ↦ by linarith, by linarith⟩
  | succ t ih =>
    have ht' := Nat.le_of_succ_le ht; obtain ⟨ihftl, _⟩ := ih ht'; have := h.nonneg_M ht
    cases hm : mode t with
    | ftl => obtain ⟨_, _, _, _, hm1⟩ := h.ftl_step t (Nat.lt_of_succ_le ht) hm; have := ihftl hm
             exact ⟨fun e ↦ by rw [hm1] at e; split_ifs at e; linarith, by linarith⟩
    | ftrl =>
      obtain ⟨_, _, _, hm1⟩ := h.ftrl_step t (Nat.lt_of_succ_le ht) hm
      have := h.mono_M (Nat.le_succ t) ht
      exact ⟨fun e ↦ by rw [hm1] at e; split_ifs at e; linarith, by linarith⟩

/-- At every FTL state `t ≤ T`, the FTRL counter equals its running maximum: `Q t = M t`. -/
theorem HybridSwitchTrace.Q_eq_M_of_ftl (h : HybridSwitchTrace c mode A Q M T)
    (hc1 : 1 < c) (hc2 : c < 2) : ∀ {t : ℕ}, t ≤ T → mode t = .ftl → Q t = M t := by
  intro t ht; induction t with | zero => intro _; rw [h.Q_zero, h.M_zero] | succ t ih =>
    intro hm1; have ht' := Nat.le_of_succ_le ht; cases hm : mode t with
    | ftl =>
      obtain ⟨hQ, hM, _⟩ := h.ftl_step t (Nat.lt_of_succ_le ht) hm; rw [hQ, hM]; exact ih ht' hm
    | ftrl =>
      obtain ⟨_, _, hM, hm'⟩ := h.ftrl_step t (Nat.lt_of_succ_le ht) hm
      rw [hm'] at hm1; split_ifs at hm1; have := h.two_mul_add_M_le_A_of_ftrl hc1 hc2 ht' hm
      exact (lt_max_iff.1 (by rw [← hM]; linarith : M t < max (M t) (Q (t + 1)))).elim
        (False.elim ∘ lt_irrefl _) fun hlt ↦ by rw [hM, max_eq_right hlt.le]

end TraceLemmas

/-- Lemma `lem:switch-accounting`: under FTRL blockwise bounds against nondecreasing `E, C`
(`E 0 = 0`, `c ≤ C t`), `c + M T ≤ 2 E T + 3 C T` and `A T + Q T ≤ 5(2 E T + 3 C T) + 2 - c`. -/
theorem switch_accounting {c : ℝ} {mode : ℕ → HybridMode} {A Q M : ℕ → ℝ} {T : ℕ}
    (h : HybridSwitchTrace c mode A Q M T) (hc1 : 1 < c) (hc2 : c < 2)
    (E C : ℕ → ℝ) (hE0 : E 0 = 0) (hE_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ T → E i ≤ E j)
    (hC_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ T → C i ≤ C j) (hC_ge : ∀ t ≤ T, c ≤ C t)
    (hBlock : ∀ a b, a ≤ b → b ≤ T → (∀ t ∈ Finset.Ico a b, mode t = .ftrl) →
      Q b - Q a ≤ E b - E a + C b) :
    c + M T ≤ 2 * E T + 3 * C T ∧ A T + Q T ≤ 5 * (2 * E T + 3 * C T) + 2 - c := by
  have hM_run : ∀ {a b : ℕ}, a ≤ b → b ≤ T → (∀ t ∈ Finset.Ico a b, mode t = .ftrl) →
      M b - M a ≤ E b - E a + C b := by
    intro a b hab; induction b, hab using Nat.le_induction with
    | base => intro hb _; linarith [hC_ge a hb]
    | succ k hak ih =>
      intro hk hf
      rw [(h.ftrl_step k hk (hf k (Finset.mem_Ico.2 ⟨hak, Nat.lt_succ_self k⟩))).2.2.1]
      have := ih (Nat.le_of_succ_le hk) fun t ht ↦ hf t (ico_mem le_rfl (Nat.le_succ k) ht)
      have := hBlock a (k + 1) (hak.trans (Nat.le_succ k)) hk hf
      have := h.Q_le_M hc1 hc2 (hak.trans (Nat.le_of_succ_le hk))
      have := hE_mono (Nat.le_succ k) hk; have := hC_mono (Nat.le_succ k) hk
      exact sub_le_iff_le_add'.2 (max_le (by linarith) (by linarith))
  have h_ret : ∀ {b : ℕ}, 0 < b → b ≤ T → mode (b - 1) = .ftrl → mode b = .ftl →
      c + M b ≤ 2 * E b + 2 * C b := fun {b} hb0 hb hprev hcur ↦ by
    obtain ⟨k, hk_le, hk_ftl, hk_max⟩ :=
      exists_max_le (fun t ↦ mode t = .ftl) (b - 1) h.mode_zero
    have hne : k ≠ b - 1 := fun e ↦ by rw [e, hprev] at hk_ftl; cases hk_ftl
    have ha_lt_b : k + 1 < b := by omega
    have hftl := h.ftl_step k (by omega) hk_ftl
    have h_run : ∀ t ∈ Finset.Ico (k + 1) b, mode t = .ftrl := fun t ht ↦ by
      cases hmt : mode t with | ftrl => rfl | ftl =>
        exact False.elim (by have := Finset.mem_Ico.1 ht; have := hk_max t (by omega) hmt; omega)
    have h_ent : 4 * (c + M k) < A (k + 1) := by
      have hm := hftl.2.2.2.2; rw [h_run (k + 1) (Finset.mem_Ico.2 ⟨le_rfl, ha_lt_b⟩)] at hm
      split_ifs at hm; assumption
    have hAb : A (b - 1) = A (k + 1) := eq_of_step_eq_ico A (by omega) fun t ht ↦ (h.ftrl_step t
      (by have := Finset.mem_Ico.1 ht; omega) (h_run t (ico_mem le_rfl (by omega) ht))).1
    have h_rett : A (b - 1) < 2 * (c + M b) := by
      have hm := (h.ftrl_step (b - 1) (by omega) hprev).2.2.2
      rw [show (b - 1) + 1 = b by omega, hcur] at hm; split_ifs at hm; assumption
    have hMg := hM_run ha_lt_b.le hb h_run
    linarith [hftl.2.1, hE0 ▸ hE_mono (Nat.zero_le (k + 1)) (by omega)]
  let IsRet : ℕ → Prop := fun b ↦ b = 0 ∨ (0 < b ∧ mode (b - 1) = .ftrl ∧ mode b = .ftl)
  obtain ⟨b, hb_le, hb_or, hb_max⟩ := exists_max_le IsRet T (Or.inl rfl)
  have hb_prop : mode b = .ftl ∧ c + M b ≤ 2 * E b + 2 * C b := hb_or.elim (fun h0 ↦ by
    subst h0; exact ⟨h.mode_zero, by rw [h.M_zero, hE0]; linarith [hC_ge 0 (Nat.zero_le T)]⟩)
    fun ⟨hb0, hprev, hcur⟩ ↦ ⟨hcur, h_ret hb0 hb_le hprev hcur⟩
  have hEb := hE_mono hb_le le_rfl; have hCb := hC_mono hb_le le_rfl
  have hM_bound : c + M T ≤ 2 * E T + 3 * C T := by
    by_cases hex : ∃ t ∈ Finset.Ico b T, mode t = .ftrl
    · obtain ⟨k, hk_ico, hk_ftrl, hk_min⟩ := exists_min_ico (fun t ↦ mode t = .ftrl) hex
      obtain ⟨hbk_le, hk_lt_T⟩ := Finset.mem_Ico.1 hk_ico
      have hbk_lt : b < k := (eq_or_lt_of_le hbk_le).resolve_left fun e ↦ by
        rw [← e, hb_prop.1] at hk_ftrl; cases hk_ftrl
      have hMk_eq : M k = M b := eq_of_step_eq_ico M hbk_lt.le fun t ht ↦
        (h.ftl_step t (by have := Finset.mem_Ico.1 ht; omega) (by
          cases hmt : mode t with
          | ftl => rfl
          | ftrl => exact False.elim (by
              have := hk_min t (ico_mem le_rfl hk_lt_T.le ht) hmt
              have := Finset.mem_Ico.1 ht; omega))).2.1
      have hk_run : ∀ t ∈ Finset.Ico k T, mode t = .ftrl := fun t ht ↦ by
        by_contra hnot
        obtain ⟨j, hj, hj_ftl, hj_min⟩ := exists_min_ico (fun s ↦ mode s = .ftl)
          ⟨t, ht, by cases hm : mode t <;> simp_all⟩
        obtain ⟨hkj_le, hj_lt_T⟩ := Finset.mem_Ico.1 hj
        have hkj : k < j := (eq_or_lt_of_le hkj_le).resolve_left fun e ↦ by
          rw [← e, hk_ftrl] at hj_ftl; cases hj_ftl
        have hj_p : mode (j - 1) = .ftrl := by cases hmp : mode (j - 1) with
          | ftrl => rfl | ftl => exact False.elim (by
            have := hj_min (j - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩) hmp; omega)
        have := hb_max j hj_lt_T.le (Or.inr ⟨by omega, hj_p, hj_ftl⟩); omega
      linarith [hb_prop.2, hMk_eq, hE_mono hbk_lt.le hk_lt_T.le, hE_mono hk_lt_T.le le_rfl,
        hM_run hk_lt_T.le le_rfl hk_run]
    · have := eq_of_step_eq_ico M hb_le fun t ht ↦ by cases hmt : mode t with
        | ftl => exact (h.ftl_step t (Finset.mem_Ico.1 ht).2 hmt).2.1
        | ftrl => exact False.elim (hex ⟨t, ht, hmt⟩)
      linarith [hb_prop.2, hC_ge T le_rfl]
  exact ⟨hM_bound,
    by linarith [h.Q_le_M hc1 hc2 le_rfl, (h.A_le_four_mul_add_two hc1 T le_rfl).2]⟩

private theorem primalNorm_ftlSelect_le_one {d : ℕ} {p : ℝ} (hp : 1 < p)
    (y : EuclideanSpace ℝ (Fin d)) : primalNorm p (ftlSelect p y) ≤ 1 := by
  rw [primalNorm_apply, ftlSelect_apply, WithLp.ofLp_toLp]; by_cases hy : y.ofLp = 0
  · rw [show Convex.lpVecNormGrad (dualExp p) y.ofLp = 0 by
      ext i; rw [hy]; exact Convex.lpVecNormGrad_zero _ i, Convex.lpVecNorm_zero (by linarith)]
    exact zero_le_one
  · exact le_of_eq (Convex.lpVecNorm_lpVecNormGrad_eq_one (dualExp_holderConjugate hp).symm hy)

private theorem inner_le_primalNorm_mul_supportFun {d : ℕ} {p : ℝ} (hp : 1 < p)
    (x y : EuclideanSpace ℝ (Fin d)) : ⟪x, y⟫_ℝ ≤ primalNorm p x * supportFun p y := by
  rw [primalNorm_apply, supportFun_apply, PiLp.inner_apply]
  simpa [mul_comm (y.ofLp _)] using
    Convex.sum_mul_le_lpVecNorm_mul_lpVecNorm (dualExp_holderConjugate hp).symm x.ofLp y.ofLp

private theorem supportFun_nonneg {d : ℕ} (p : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    0 ≤ supportFun p a := by rw [supportFun_apply]; exact Convex.lpVecNorm_nonneg _ _

private theorem supportFun_zero {d : ℕ} {p : ℝ} (hp : 1 < p) :
    supportFun p (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  have hdr : dualExp p ≠ 0 := by rw [dualExp_apply]; exact div_ne_zero (by linarith) (by linarith)
  simp [supportFun_apply, Convex.lpVecNorm_zero hdr]

private theorem supportFun_sub_le_sub_add_inner_ftlSelect_nonneg {d : ℕ} {p : ℝ} (hp : 1 < p)
    (y θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ supportFun p (y - θ) - supportFun p y + ⟪ftlSelect p y, θ⟫_ℝ := by
  have hdr : 0 < dualExp p := by rw [dualExp_apply]; exact div_pos (by linarith) (by linarith)
  have hself : ⟪ftlSelect p y, y⟫_ℝ = supportFun p y := by
    rw [supportFun_apply, ftlSelect_apply, PiLp.inner_apply]
    simpa [mul_comm (y.ofLp _)] using Convex.inner_lpVecNormGrad_self hdr y.ofLp
  have h1 := inner_le_primalNorm_mul_supportFun hp (ftlSelect p y) (y - θ)
  rw [inner_sub_right, hself] at h1
  nlinarith [primalNorm_ftlSelect_le_one hp y, supportFun_nonneg p (y - θ)]

private theorem supportFun_sub_sub_add_inner_le_two {d : ℕ} {p : ℝ} (hp : 1 < p)
    {x y θ : EuclideanSpace ℝ (Fin d)} (hx : x ∈ lpBall d p) (hθ : supportFun p θ ≤ 1) :
    supportFun p (y - θ) - supportFun p y + ⟪x, θ⟫_ℝ ≤ 2 := by
  have htri : supportFun p (y - θ) ≤ supportFun p y + supportFun p θ := by
    simpa [sub_eq_add_neg, supportFun_apply, Convex.lpVecNorm_neg] using Convex.lpVecNorm_add_le
      (by rw [dualExp_apply, one_le_div (by linarith)]; linarith : 1 ≤ dualExp p) y.ofLp (-θ).ofLp
  have := inner_le_primalNorm_mul_supportFun hp x θ; have := mem_lpBall_iff.1 hx
  nlinarith [supportFun_nonneg p θ]

/-- State vector `y` of `algLpHybridState` tracks `negCumLoss θ t`. -/
@[simp] theorem algLpHybridState_y {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (algLpHybridState p θ t).y = negCumLoss θ t := by
  induction t with | zero => simp | succ t ih =>
    rw [algLpHybridState_succ, negCumLoss_succ]
    cases hm : (algLpHybridState p θ t).mode <;> simp [hm, ih]

/-- For `1 < p`, `A_t + Q_t` in `algLpHybridState` equals total regret of `algLpHybridAction`. -/
theorem algLpHybrid_regret_eq_add {d : ℕ} {p : ℝ} (hp : 1 < p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (algLpHybridState p θ t).A + (algLpHybridState p θ t).Q =
      regret p (algLpHybridAction p θ) θ t := by
  induction t with | zero => simp [regret_apply, supportFun_zero hp] | succ t ih =>
    rw [regret_apply, Finset.sum_range_succ, algLpHybridState_succ]; rw [regret_apply] at ih
    have hyt := algLpHybridState_y p θ t; cases hm : (algLpHybridState p θ t).mode with
    | ftl => have hx : algLpHybridAction p θ t = ftlSelect p (negCumLoss θ t) := by
               rw [algLpHybridAction_apply, hybridStateAction_apply]; simp [hm]
             rw [hybridStep_ftl p hm]; simp only [hyt, ← negCumLoss_succ, hx]; linarith
    | ftrl => have hx : algLpHybridAction p θ t =
                  actionOf p (algLpHybridState p θ t).U (negCumLoss θ t) := by
                rw [algLpHybridAction_apply, hybridStateAction_apply]; simp [hm]
              rw [hybridStep_ftrl p hm]; simp only [hyt, ← negCumLoss_succ, hx]; linarith

/-- For `1 < p`, accumulated FTL-round regret `A_t` never exceeds `ftlRegret p θ t`. -/
theorem algLpHybrid_A_le_ftlRegret {d : ℕ} {p : ℝ} (hp : 1 < p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (algLpHybridState p θ t).A ≤ ftlRegret p θ t := by
  induction t with
  | zero => simp [ftlRegret_apply, regret_apply, supportFun_zero hp]
  | succ t ih =>
    rw [ftlRegret_apply, regret_apply, Finset.sum_range_succ]
    rw [ftlRegret_apply, regret_apply] at ih; simp only [ftlSeq_apply] at ih ⊢
    have := supportFun_sub_le_sub_add_inner_ftlSelect_nonneg hp (negCumLoss θ t) (θ t)
    have hyt := algLpHybridState_y p θ t; rw [algLpHybridState_succ, negCumLoss_succ]
    cases hm : (algLpHybridState p θ t).mode with
    | ftl => rw [hybridStep_ftl p hm]; simp only [hyt]; linarith
    | ftrl => rw [hybridStep_ftrl p hm]; linarith

/-- For `2 ≤ p`, the switching constant `hybridC p = 2 ^ (1 / r)` lies strictly in `(1, 2)`. -/
theorem one_lt_hybridC_lt_two {p : ℝ} (hp : 2 ≤ p) : 1 < hybridC p ∧ hybridC p < 2 := by
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp; rw [hybridC_apply]; refine ⟨?_, ?_⟩
  · simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (one_div_pos.2 (by linarith))
  · simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_one (by linarith)).2 hr1)

/-- Specialization of `HybridSwitchTrace` to `algLpHybridState p θ` up to horizon `T`. -/
theorem algLpHybrid_isHybridSwitchTrace {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hx : ∀ t < T, (algLpHybridState p θ t).mode = .ftrl →
      actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y ∈ lpBall d p) :
    HybridSwitchTrace (hybridC p) (fun t ↦ (algLpHybridState p θ t).mode)
      (fun t ↦ (algLpHybridState p θ t).A) (fun t ↦ (algLpHybridState p θ t).Q)
      (fun t ↦ (algLpHybridState p θ t).M) T :=
  { mode_zero := by simp, A_zero := by simp, Q_zero := by simp, M_zero := by simp
    ftl_step := fun t ht hm ↦ by
      have hp1 : 1 < p := by linarith
      have := supportFun_sub_le_sub_add_inner_ftlSelect_nonneg hp1
        (algLpHybridState p θ t).y (θ t)
      have := supportFun_sub_sub_add_inner_le_two hp1
        (x := ftlSelect p (algLpHybridState p θ t).y) (y := (algLpHybridState p θ t).y)
        (mem_lpBall_iff.2 (primalNorm_ftlSelect_le_one hp1 _)) (hθ t ht)
      simp only [algLpHybridState_succ, hybridStep_ftl p hm]
      exact ⟨trivial, trivial, by linarith, by linarith, trivial⟩
    ftrl_step := fun t ht hm ↦ by
      have := supportFun_sub_sub_add_inner_le_two (by linarith)
        (y := (algLpHybridState p θ t).y) (hx t ht hm) (hθ t ht)
      simp only [algLpHybridState_succ, hybridStep_ftrl p hm]
      exact ⟨trivial, by linarith, trivial, trivial⟩ }

/-- Key running-maximum and regret bounds for `algLpHybridState p θ` from block bounds. -/
theorem algLpHybrid_switch_accounting {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hx : ∀ t < T, (algLpHybridState p θ t).mode = .ftrl →
      actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y ∈ lpBall d p)
    (E C : ℕ → ℝ) (hE0 : E 0 = 0) (hE_m : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ T → E i ≤ E j)
    (hC_m : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ T → C i ≤ C j) (hC_ge : ∀ t ≤ T, hybridC p ≤ C t)
    (hBlk : ∀ a b, a ≤ b → b ≤ T → (∀ t ∈ Finset.Ico a b, (algLpHybridState p θ t).mode = .ftrl) →
      (algLpHybridState p θ b).Q - (algLpHybridState p θ a).Q ≤ E b - E a + C b) :
    hybridC p + (algLpHybridState p θ T).M ≤ 2 * E T + 3 * C T ∧
      regret p (algLpHybridAction p θ) θ T ≤ 5 * (2 * E T + 3 * C T) + 2 - hybridC p := by
  obtain ⟨hc1, hc2⟩ := one_lt_hybridC_lt_two hp
  obtain ⟨hM, hAQ⟩ := switch_accounting (algLpHybrid_isHybridSwitchTrace hp θ T hθ hx)
    hc1 hc2 E C hE0 hE_m hC_m hC_ge hBlk
  rw [algLpHybrid_regret_eq_add (by linarith) θ T] at hAQ; exact ⟨hM, hAQ⟩

/-- Per-horizon invariants of `algLpHybridState p θ` up to `T`. -/
theorem algLpHybrid_switch_invariants {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hx : ∀ t < T, (algLpHybridState p θ t).mode = .ftrl →
      actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y ∈ lpBall d p) :
    ∀ t ≤ T, (algLpHybridState p θ t).Q ≤ (algLpHybridState p θ t).M ∧
      (algLpHybridState p θ t).M ≤ (algLpHybridState p θ t).A / 2 + 2 - hybridC p ∧
      (algLpHybridState p θ t).A ≤ 4 * (hybridC p + (algLpHybridState p θ t).M) + 2 ∧
      ((algLpHybridState p θ t).mode = .ftrl →
        2 * (hybridC p + (algLpHybridState p θ t).M) ≤ (algLpHybridState p θ t).A) := by
  have htr := algLpHybrid_isHybridSwitchTrace hp θ T hθ hx
  obtain ⟨hc1, hc2⟩ := one_lt_hybridC_lt_two hp
  exact fun t ht ↦ ⟨htr.Q_le_M hc1 hc2 ht, htr.M_le_half_A_add hc1 hc2 ht,
    (htr.A_le_four_mul_add_two hc1 t ht).2, htr.two_mul_add_M_le_A_of_ftrl hc1 hc2 ht⟩

/-- FTRL shifted-loss counter `U` in `algLpHybridState` is nondecreasing up to `T`. -/
theorem algLpHybrid_mono_U {d : ℕ} {p : ℝ} (hp : 1 < p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hx : ∀ t < T, (algLpHybridState p θ t).mode = .ftrl →
      actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y ∈ lpBall d p)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) :
    (algLpHybridState p θ i).U ≤ (algLpHybridState p θ j).U :=
  mono_of_step_le (fun t ↦ (algLpHybridState p θ t).U) (fun t ht ↦ by
    rw [algLpHybridState_succ]; cases hm : (algLpHybridState p θ t).mode with
    | ftl => rw [hybridStep_ftl p hm]
    | ftrl =>
      rw [hybridStep_ftrl p hm]; dsimp only; rw [shiftedLoss_apply]
      have h1 := inner_le_primalNorm_mul_supportFun hp
        (-actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y) (θ t)
      have hpn : primalNorm p
          (-actionOf p (algLpHybridState p θ t).U (algLpHybridState p θ t).y) ≤ 1 := by
        simpa [primalNorm_apply, Convex.lpVecNorm_neg] using mem_lpBall_iff.1 (hx t ht hm)
      rw [inner_neg_left] at h1; nlinarith [supportFun_nonneg p (θ t)]) hij hj

/-! ### 4. Doubling on the Shifted Loss (`lem:doubling`) -/

/-- Epoch budget `B_j = 2 ^ j * b` in the shifted-loss doubling scheme. -/
def doublingBudget (b : ℝ) (j : ℕ) : ℝ := (2 : ℝ) ^ j * b

/-- Pointwise unfolding of `doublingBudget`. -/
@[simp] theorem doublingBudget_apply (b : ℝ) (j : ℕ) :
    doublingBudget b j = (2 : ℝ) ^ j * b := by rfl

/-- Internal state `(epoch, start, epochLoss)` of the shifted-loss doubling scheme. -/
@[ext] structure DoublingState where
  /-- Current epoch index `j`. -/ epoch : ℕ
  /-- Start round `s₀` of the current epoch. -/ start : ℕ
  /-- Shifted loss accumulated in the current epoch prior to the current round. -/ epochLoss : ℝ

section DoublingCore
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section DoublingDefs
variable (hK : E → ℝ) (b : ℝ) (L : ℝ → ℕ → (ℕ → E) → ℕ → E) (θ : ℕ → E)

/-- Single-step state update of the shifted-loss doubling scheme. -/
def doublingStep (t : ℕ) (s : DoublingState) : DoublingState :=
  let B := doublingBudget b s.epoch; let S' := s.epochLoss + (hK (θ t) + ⟪L B s.start θ t, θ t⟫_ℝ)
  if B < S' then ⟨s.epoch + 1, t + 1, 0⟩ else ⟨s.epoch, s.start, S'⟩

/-- Pointwise unfolding of `doublingStep`. -/
theorem doublingStep_apply (t : ℕ) (s : DoublingState) : doublingStep hK b L θ t s =
    let B := doublingBudget b s.epoch
    let S' := s.epochLoss + (hK (θ t) + ⟪L B s.start θ t, θ t⟫_ℝ)
    if B < S' then ⟨s.epoch + 1, t + 1, 0⟩ else ⟨s.epoch, s.start, S'⟩ := by rfl

/-- State trajectory of the shifted-loss doubling scheme on loss stream `θ`. -/
def doublingRun : ℕ → DoublingState
  | 0 => ⟨0, 0, 0⟩ | t + 1 => doublingStep hK b L θ t (doublingRun t)

/-- Base case of `doublingRun`. -/
@[simp] theorem doublingRun_zero : doublingRun hK b L θ 0 = ⟨0, 0, 0⟩ := by rfl

/-- Recursive step of `doublingRun`. -/
@[simp] theorem doublingRun_succ (t : ℕ) :
    doublingRun hK b L θ (t + 1) = doublingStep hK b L θ t (doublingRun hK b L θ t) := by rfl

/-- Action played at round `t` by the shifted-loss doubling scheme. -/
def doublingAction (t : ℕ) : E :=
  let s := doublingRun hK b L θ t; L (doublingBudget b s.epoch) s.start θ t

/-- Pointwise unfolding of `doublingAction`. -/
theorem doublingAction_apply (t : ℕ) : doublingAction hK b L θ t =
    L (doublingBudget b (doublingRun hK b L θ t).epoch) (doublingRun hK b L θ t).start θ t := by
  rfl

/-- If base learners are causal, then `doublingRun` depends only on strictly earlier losses. -/
theorem doublingRun_causal
    (hL : ∀ B s₀ t θ₁ θ₂, (∀ r < t, θ₁ r = θ₂ r) → L B s₀ θ₁ t = L B s₀ θ₂ t)
    {t : ℕ} {θ₁ θ₂ : ℕ → E} (hθ : ∀ r < t, θ₁ r = θ₂ r) :
    doublingRun hK b L θ₁ t = doublingRun hK b L θ₂ t := by
  induction t with | zero => simp | succ t ih => simp only [doublingRun_succ, doublingStep_apply,
    ← ih fun r hr ↦ hθ r (Nat.lt_succ_of_lt hr), hθ t (Nat.lt_succ_self t),
    hL _ _ t θ₁ θ₂ fun r hr ↦ hθ r (Nat.lt_succ_of_lt hr)]

/-- If base learners are causal, then `doublingAction` is causal. -/
theorem doublingAction_causal
    (hL : ∀ B s₀ t θ₁ θ₂, (∀ r < t, θ₁ r = θ₂ r) → L B s₀ θ₁ t = L B s₀ θ₂ t)
    {t : ℕ} {θ₁ θ₂ : ℕ → E} (hθ : ∀ r < t, θ₁ r = θ₂ r) :
    doublingAction hK b L θ₁ t = doublingAction hK b L θ₂ t := by
  simp only [doublingAction_apply, doublingRun_causal hK b L hL hθ]; exact hL _ _ t θ₁ θ₂ hθ

private theorem doublingRun_start_le (t : ℕ) : (doublingRun hK b L θ t).start ≤ t := by
  induction t with | zero => simp | succ t ih =>
    simp only [doublingRun_succ, doublingStep_apply]; split_ifs <;> simp [Nat.le_succ_of_le ih]

end DoublingDefs

private theorem b_le_budget {b : ℝ} (hb : 0 < b) (j : ℕ) : b ≤ doublingBudget b j := by
  rw [doublingBudget_apply]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]

/-- If each base learner plays in `K`, then `doublingAction` plays in `K`. -/
theorem doublingAction_mem {K : Set E} (hK : E → ℝ) {b : ℝ} (hb : 0 < b)
    (L : ℝ → ℕ → (ℕ → E) → ℕ → E) (θ : ℕ → E) (hmem : ∀ B s₀ t, b ≤ B → s₀ ≤ t → L B s₀ θ t ∈ K)
    (t : ℕ) : doublingAction hK b L θ t ∈ K :=
  (doublingAction_apply hK b L θ t).symm ▸ hmem _ _ t (b_le_budget hb _) (doublingRun_start_le ..)

private theorem doublingRun_invariants {K : Set E} (hK : E → ℝ) {b C0 : ℝ} (hb : 0 < b)
    (L : ℝ → ℕ → (ℕ → E) → ℕ → E) (θ : ℕ → E) (T : ℕ)
    (h_sl : ∀ B s₀ t, b ≤ B → s₀ ≤ t → t < T →
      0 ≤ hK (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ ∧ hK (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ ≤ 2)
    (h_prefix : ∀ B s₀ e, b ≤ B → s₀ ≤ e → e ≤ T →
      (∑ t ∈ Finset.Ico s₀ e, (hK (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ)) ≤ B + 2 →
      ∀ u ∈ K, (∑ t ∈ Finset.Ico s₀ e, ⟪L B s₀ θ t - u, θ t⟫_ℝ) ≤ C0 * Real.sqrt (b * B)) :
    ∀ t ≤ T, let s := doublingRun hK b L θ t
      let sl : ℕ → ℝ := fun r ↦ hK (θ r) + ⟪doublingAction hK b L θ r, θ r⟫_ℝ
      s.start ≤ t ∧ s.epochLoss = ∑ r ∈ Finset.Ico s.start t, sl r ∧
      (0 ≤ s.epochLoss ∧ s.epochLoss ≤ doublingBudget b s.epoch) ∧
      (∀ r ∈ Finset.Ico s.start t,
        (doublingRun hK b L θ r).epoch = s.epoch ∧ (doublingRun hK b L θ r).start = s.start) ∧
      (∀ u ∈ K, ∑ r ∈ Finset.range s.start, ⟪doublingAction hK b L θ r - u, θ r⟫_ℝ ≤
        C0 * ∑ j ∈ Finset.range s.epoch, Real.sqrt (b * doublingBudget b j)) ∧
      (0 < s.epoch → doublingBudget b (s.epoch - 1) < ∑ r ∈ Finset.range s.start, sl r) := by
  let sl : ℕ → ℝ := fun r ↦ hK (θ r) + ⟪doublingAction hK b L θ r, θ r⟫_ℝ
  have hsl_b : ∀ r < T, 0 ≤ sl r ∧ sl r ≤ 2 := fun r hr ↦ by
    simpa [sl, doublingAction_apply] using
      h_sl _ _ r (b_le_budget hb _) (doublingRun_start_le hK b L θ r) hr
  intro t ht; induction t with
  | zero => exact ⟨le_rfl, by simp, ⟨le_rfl, by simp [doublingBudget_apply, hb.le]⟩,
      fun _ hr ↦ by simp at hr, fun _ _ ↦ by simp, fun h0 ↦ by simp at h0⟩
  | succ t ih =>
    have ht' := Nat.le_of_succ_le ht
    obtain ⟨ih_start, ih_loss, ⟨_, _⟩, ih_eq, ih_reg, ih_prev⟩ := ih ht'
    have hsl_t := hsl_b t (Nat.lt_of_succ_le ht)
    let s := doublingRun hK b L θ t; let B := doublingBudget b s.epoch
    let S' := s.epochLoss + sl t
    have hsucc_eq : doublingRun hK b L θ (t + 1) = if B < S' then
        ⟨s.epoch + 1, t + 1, 0⟩ else ⟨s.epoch, s.start, S'⟩ := by
      simp [doublingRun_succ, doublingStep_apply, s, B, S', sl, doublingAction_apply]
    rw [hsucc_eq]; split_ifs with htest
    · have h_ico : ∀ r ∈ Finset.Ico s.start (t + 1),
          doublingAction hK b L θ r = L B s.start θ r := fun r hr ↦
        (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hr).2)).elim
          (fun hlt ↦ by have hr' := ih_eq r (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hr).1, hlt⟩)
                        simp only [doublingAction_apply, hr'.1, hr'.2, B, s])
          (fun h_eq ↦ by subst h_eq; simp only [doublingAction_apply, B, s])
      have hc : ∑ r ∈ Finset.Ico s.start (t + 1), (hK (θ r) + ⟪L B s.start θ r, θ r⟫_ℝ) =
          ∑ r ∈ Finset.Ico s.start (t + 1), sl r :=
        Finset.sum_congr rfl fun r hr ↦ by dsimp only [sl]; rw [h_ico r hr]
      have h2 : ∑ r ∈ Finset.Ico s.start (t + 1), sl r = S' := by
        rw [Finset.sum_Ico_succ_top ih_start, ← ih_loss]
      refine ⟨le_rfl, by simp, ⟨le_rfl, (b_le_budget hb _).trans' hb.le⟩,
        fun _ hr ↦ by simp at hr, fun u hu ↦ ?_, fun _ ↦ ?_⟩
      · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive (fun r ↦
          ⟪doublingAction hK b L θ r - u, θ r⟫_ℝ) (Nat.zero_le s.start)
          (Nat.le_succ_of_le ih_start), ← Finset.range_eq_Ico, Finset.sum_range_succ, mul_add]
        exact add_le_add (ih_reg u hu) ((Finset.sum_congr rfl fun r hr ↦ by
          rw [h_ico r hr]).trans_le (h_prefix B s.start (t + 1) (b_le_budget hb _)
            (Nat.le_succ_of_le ih_start) ht (by rw [hc, h2]; linarith) u hu))
      · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive sl (Nat.zero_le s.start)
          (Nat.le_succ_of_le ih_start), h2, Nat.succ_sub_succ_eq_sub, tsub_zero]
        linarith [(Finset.sum_nonneg fun r hr ↦ (hsl_b r ((Finset.mem_Ico.1 hr).2.trans_le
          (ih_start.trans ht'))).1 : 0 ≤ ∑ r ∈ Finset.Ico 0 s.start, sl r)]
    · refine ⟨Nat.le_succ_of_le ih_start, by rw [Finset.sum_Ico_succ_top ih_start, ← ih_loss],
        ⟨by linarith, by linarith⟩, fun r hr ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1
          (Finset.mem_Ico.1 hr).2)).elim (fun hlt ↦ ih_eq r (Finset.mem_Ico.2
          ⟨(Finset.mem_Ico.1 hr).1, hlt⟩)) (fun e ↦ by subst e; exact ⟨rfl, rfl⟩),
        ih_reg, ih_prev⟩

private theorem q_lt_one : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
  (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : -(1 / 2 : ℝ) < 0)).trans_eq
    (Real.rpow_zero 2)

private theorem doubling_geom_scale {b C0 S_T : ℝ} (hb : 0 < b) (hC0 : 0 < C0)
    (J : ℕ) (hBJ : doublingBudget b J ≤ 2 * (b + S_T)) :
    C0 * ∑ j ∈ Finset.range (J + 1), Real.sqrt (b * doublingBudget b j) ≤
      (Real.sqrt 2 * C0 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * Real.sqrt (b * (b + S_T)) := by
  let q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)); have hq_pos : 0 < q := by positivity
  have h2q : q * Real.sqrt 2 = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add zero_lt_two]; norm_num
  have hsub : 0 < 1 - q := sub_pos.2 q_lt_one
  have hsum : ∀ J : ℕ, ∑ j ∈ Finset.range (J + 1), Real.sqrt (b * doublingBudget b j) ≤
      Real.sqrt (b * doublingBudget b J) / (1 - q) := fun J ↦ by
    induction J with
    | zero => rw [Finset.range_one, Finset.sum_singleton, le_div_iff₀ hsub]
              nlinarith [Real.sqrt_nonneg (b * doublingBudget b 0), hq_pos]
    | succ J ih =>
      have hprev : Real.sqrt (b * doublingBudget b J) =
          q * Real.sqrt (b * doublingBudget b (J + 1)) := by
        rw [doublingBudget_apply, doublingBudget_apply, pow_succ',
          show b * (2 * (2 : ℝ) ^ J * b) = 2 * (b * ((2 : ℝ) ^ J * b)) by ring,
          Real.sqrt_mul zero_le_two, ← mul_assoc q, h2q, one_mul]
      rw [Finset.sum_range_succ]; refine (add_le_add ih le_rfl).trans_eq ?_
      rw [hprev]; field_simp [hsub.ne']; ring
  have h_sqrt : Real.sqrt (b * doublingBudget b J) ≤ Real.sqrt 2 * Real.sqrt (b * (b + S_T)) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hBJ hb.le)).trans_eq (by
      rw [show b * (2 * (b + S_T)) = 2 * (b * (b + S_T)) by ring, Real.sqrt_mul zero_le_two])
  exact ((mul_le_mul_of_nonneg_left (hsum J) hC0.le).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left h_sqrt (div_nonneg hC0.le hsub.le)).trans_eq (by ring))

/-- Lemma `lem:doubling` (comparator-wise): `∑ t < T, ⟪x_t - u, θ_t⟫ ≤ C1 * √(b * (b + S_T))`
with `C1 = √2 * C0 / (1 - 2 ^ (-1 / 2))`. -/
theorem doubling_regretVs_le {K : Set E} (hK : E → ℝ) {b C0 : ℝ} (hb : 0 < b) (hC0 : 0 < C0)
    (L : ℝ → ℕ → (ℕ → E) → ℕ → E) (θ : ℕ → E) (T : ℕ)
    (h_sl : ∀ B s₀ t, b ≤ B → s₀ ≤ t → t < T →
      0 ≤ hK (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ ∧ hK (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ ≤ 2)
    (h_prefix : ∀ B s₀ e, b ≤ B → s₀ ≤ e → e ≤ T →
      (∑ t ∈ Finset.Ico s₀ e, (hK (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ)) ≤ B + 2 →
      ∀ u ∈ K, (∑ t ∈ Finset.Ico s₀ e, ⟪L B s₀ θ t - u, θ t⟫_ℝ) ≤ C0 * Real.sqrt (b * B)) :
    let C1 := Real.sqrt 2 * C0 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    let S_T := ∑ t ∈ Finset.range T, (hK (θ t) + ⟪doublingAction hK b L θ t, θ t⟫_ℝ)
    ∀ u ∈ K, ∑ t ∈ Finset.range T, ⟪doublingAction hK b L θ t - u, θ t⟫_ℝ ≤
      C1 * Real.sqrt (b * (b + S_T)) := by
  intro C1 S_T u hu; let sl : ℕ → ℝ := fun r ↦ hK (θ r) + ⟪doublingAction hK b L θ r, θ r⟫_ℝ
  have hsl_nn : ∀ r < T, 0 ≤ sl r := fun r hr ↦ by
    simpa [sl, doublingAction_apply] using
      (h_sl _ _ r (b_le_budget hb _) (doublingRun_start_le hK b L θ r) hr).1
  have hS_nn : 0 ≤ S_T := Finset.sum_nonneg fun r hr ↦ hsl_nn r (Finset.mem_range.1 hr)
  obtain ⟨hs_start, hs_loss, ⟨hnn_loss, hs_le⟩, hs_eq, hs_reg, hs_prev⟩ :=
    doublingRun_invariants hK hb L θ T h_sl h_prefix T le_rfl
  set s := doublingRun hK b L θ T
  conv_lhs => rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive
    (fun r ↦ ⟪doublingAction hK b L θ r - u, θ r⟫_ℝ) (Nat.zero_le s.start) hs_start,
    ← Finset.range_eq_Ico]
  have hS_split : S_T = (∑ r ∈ Finset.range s.start, sl r) + s.epochLoss := by
    dsimp [S_T]; rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive sl
      (Nat.zero_le s.start) hs_start, Finset.range_eq_Ico]; exact congrArg _ hs_loss.symm
  have h_ico : ∀ r ∈ Finset.Ico s.start T,
      doublingAction hK b L θ r = L (doublingBudget b s.epoch) s.start θ r := fun r hr ↦ by
    have hr' := hs_eq r hr; simp only [doublingAction_apply, hr'.1, hr'.2]
  have hc : ∑ r ∈ Finset.Ico s.start T, (hK (θ r) + ⟪L (doublingBudget b s.epoch) s.start θ r,
      θ r⟫_ℝ) = ∑ r ∈ Finset.Ico s.start T, sl r :=
    Finset.sum_congr rfl fun r hr ↦ by dsimp only [sl]; rw [h_ico r hr]
  have h_tail : ∑ r ∈ Finset.Ico s.start T, ⟪doublingAction hK b L θ r - u, θ r⟫_ℝ ≤
      C0 * Real.sqrt (b * doublingBudget b s.epoch) :=
    (Finset.sum_congr rfl fun r hr ↦ by rw [h_ico r hr]).trans_le
      (h_prefix (doublingBudget b s.epoch) s.start T (b_le_budget hb _) hs_start le_rfl
        (by rw [hc, ← hs_loss]; linarith) u hu)
  have hBJ : doublingBudget b s.epoch ≤ 2 * (b + S_T) := by
    cases hJ : s.epoch with
    | zero => rw [doublingBudget_apply, pow_zero, one_mul]; linarith
    | succ J' =>
      have hp := hs_prev (by rw [hJ]; exact Nat.succ_pos _)
      rw [hJ, Nat.succ_sub_succ_eq_sub, tsub_zero] at hp
      rw [show doublingBudget b (J' + 1) = 2 * doublingBudget b J' by
        simp only [doublingBudget_apply, pow_succ']; ring, hS_split]; linarith
  refine (add_le_add (hs_reg u hu) h_tail).trans ?_
  dsimp only [C1]; rw [← mul_add, ← Finset.sum_range_succ]
  exact doubling_geom_scale hb hC0 s.epoch hBJ

/-- Lemma `lem:doubling` (total `K`-regret):
`Reg_T ≤ ((3 / 2) * C1 ^ 2 + C1) * b + C1 * √(b * Δ_T)` (`C1 = √2 * C0 / (1 - 2 ^ (-1 / 2))`). -/
theorem doubling_regret_le {K : Set E} (hK : E → ℝ) (hK_le : ∀ u ∈ K, ∀ y, ⟪u, y⟫_ℝ ≤ hK y)
    (hK_att : ∀ y, ∃ u ∈ K, ⟪u, y⟫_ℝ = hK y) (hK_neg : ∀ y, hK (-y) = hK y)
    {b C0 : ℝ} (hb : 0 < b) (hC0 : 0 < C0)
    (L : ℝ → ℕ → (ℕ → E) → ℕ → E) (θ : ℕ → E) (T : ℕ)
    (h_sl : ∀ B s₀ t, b ≤ B → s₀ ≤ t → t < T →
      0 ≤ hK (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ ∧ hK (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ ≤ 2)
    (h_prefix : ∀ B s₀ e, b ≤ B → s₀ ≤ e → e ≤ T →
      (∑ t ∈ Finset.Ico s₀ e, (hK (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ)) ≤ B + 2 →
      ∀ u ∈ K, (∑ t ∈ Finset.Ico s₀ e, ⟪L B s₀ θ t - u, θ t⟫_ℝ) ≤ C0 * Real.sqrt (b * B)) :
    let C1 := Real.sqrt 2 * C0 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    let Y_T := -∑ t ∈ Finset.range T, θ t
    let regK := (∑ t ∈ Finset.range T, ⟪doublingAction hK b L θ t, θ t⟫_ℝ) + hK Y_T
    let slackK := (∑ t ∈ Finset.range T, hK (θ t)) - hK Y_T
    0 ≤ slackK ∧ regK ≤ (3 / 2 : ℝ) * C1 ^ 2 * b + C1 * Real.sqrt (b * (b + slackK)) ∧
      regK ≤ ((3 / 2 : ℝ) * C1 ^ 2 + C1) * b + C1 * Real.sqrt (b * slackK) := by
  intro C1 Y_T regK slackK
  have hslack_nn : 0 ≤ slackK := by
    obtain ⟨u, hu, hu_eq⟩ := hK_att (∑ t ∈ Finset.range T, θ t)
    have htri : hK (∑ t ∈ Finset.range T, θ t) ≤ ∑ t ∈ Finset.range T, hK (θ t) := by
      rw [← hu_eq, inner_sum]; exact Finset.sum_le_sum fun t _ ↦ hK_le u hu (θ t)
    dsimp [slackK, Y_T]; rw [hK_neg]; linarith
  obtain ⟨uStar, huStar_mem, huStar_eq⟩ := hK_att Y_T
  have hreg_eq : regK = ∑ t ∈ Finset.range T, ⟪doublingAction hK b L θ t - uStar, θ t⟫_ℝ := by
    dsimp [regK]; rw [← huStar_eq]; simp_rw [inner_sub_left, Finset.sum_sub_distrib]
    simp [Y_T, inner_neg_right, inner_sum, sub_eq_add_neg]
  let S_T := ∑ t ∈ Finset.range T, (hK (θ t) + ⟪doublingAction hK b L θ t, θ t⟫_ℝ)
  have hS_decomp : S_T = slackK + regK := by
    dsimp [S_T, slackK, regK]; rw [Finset.sum_add_distrib]; ring
  have hS_nn : 0 ≤ S_T := Finset.sum_nonneg fun t ht ↦ by rw [doublingAction_apply]; exact
    (h_sl _ _ t (b_le_budget hb _) (doublingRun_start_le hK b L θ t) (Finset.mem_range.1 ht)).1
  have hC1_nn : 0 ≤ C1 := div_nonneg (by positivity) (sub_pos.2 q_lt_one).le
  have hreg_le := hreg_eq ▸ doubling_regretVs_le hK hb hC0 L θ T h_sl h_prefix uStar huStar_mem
  have hR_le : regK ≤ 0 + (C1 * Real.sqrt b) * Real.sqrt ((b + slackK) + regK) := by
    rw [show b * (b + S_T) = b * ((b + slackK) + regK) by rw [hS_decomp]; ring,
      Real.sqrt_mul hb.le] at hreg_le; linarith
  have h_cl := exact_closure le_rfl (mul_nonneg hC1_nn (Real.sqrt_nonneg b))
    (add_nonneg hb.le hslack_nn) (by linarith) hR_le
  rw [zero_add, mul_pow, Real.sq_sqrt hb.le, mul_assoc, ← Real.sqrt_mul hb.le] at h_cl
  have h_split : Real.sqrt (b * (b + slackK)) ≤ b + Real.sqrt (b * slackK) := by
    rw [mul_add, ← sq]; exact (sqrt_add_le_add_sqrt (sq_nonneg b)
      (mul_nonneg hb.le hslack_nn)).trans_eq (by rw [Real.sqrt_sq hb.le])
  exact ⟨hslack_nn, by linarith, by nlinarith [mul_le_mul_of_nonneg_left h_split hC1_nn]⟩

end DoublingCore

/-- Specialization of `doubling_regret_le` to `lpBall d p` and `supportFun p` for `1 < p`. -/
theorem doubling_regret_lpBall {d : ℕ} {p : ℝ} (hp : 1 < p)
    {b C0 : ℝ} (hb : 0 < b) (hC0 : 0 < C0)
    (L : ℝ → ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → ℕ → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hmem : ∀ B s₀ t, b ≤ B → s₀ ≤ t → t < T → L B s₀ θ t ∈ lpBall d p)
    (h_prefix : ∀ B s₀ e, b ≤ B → s₀ ≤ e → e ≤ T →
      (∑ t ∈ Finset.Ico s₀ e, shiftedLoss p (L B s₀ θ t) (θ t)) ≤ B + 2 →
      ∀ u ∈ lpBall d p,
        (∑ t ∈ Finset.Ico s₀ e, ⟪L B s₀ θ t - u, θ t⟫_ℝ) ≤ C0 * Real.sqrt (b * B)) :
    let C1 := Real.sqrt 2 * C0 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    regret p (doublingAction (supportFun p) b L θ) θ T ≤
      ((3 / 2 : ℝ) * C1 ^ 2 + C1) * b + C1 * Real.sqrt (b * slack p θ T) := by
  have hle : ∀ u ∈ lpBall d p, ∀ y, ⟪u, y⟫_ℝ ≤ supportFun p y := fun u hu y ↦ by
    have := inner_le_primalNorm_mul_supportFun hp u y; have := mem_lpBall_iff.1 hu
    nlinarith [supportFun_nonneg p y]
  have hatt : ∀ y : EuclideanSpace ℝ (Fin d), ∃ u ∈ lpBall d p, ⟪u, y⟫_ℝ = supportFun p y := by
    intro y; obtain ⟨⟨w, hm, heq⟩, _⟩ :=
      Convex.lpVecNorm_eq_dual (dualExp_holderConjugate hp).symm y.ofLp
    exact ⟨WithLp.toLp 2 w, mem_lpBall_iff.2 (by simpa [primalNorm_apply] using hm),
      by rw [supportFun_apply, PiLp.inner_apply]; simpa [mul_comm (y.ofLp _)] using heq⟩
  have h_sl' : ∀ B s₀ t, b ≤ B → s₀ ≤ t → t < T → 0 ≤ supportFun p (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ
      ∧ supportFun p (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ ≤ 2 := fun B s₀ t hB hs0 ht ↦ by
    have hxm := hmem B s₀ t hB hs0 ht
    have hlow := hle (-L B s₀ θ t) (mem_lpBall_iff.2 (by
      simpa [primalNorm_apply, Convex.lpVecNorm_neg] using mem_lpBall_iff.1 hxm)) (θ t)
    rw [inner_neg_left] at hlow; exact ⟨by linarith, by linarith [hle _ hxm (θ t), hθ t ht]⟩
  simpa [regret_apply, slack_apply, negCumLoss_apply, cumLossNorm_apply] using
    (doubling_regret_le (supportFun p) hle hatt (fun y ↦ by
        simpa [supportFun_apply] using Convex.lpVecNorm_neg (dualExp p) y.ofLp)
      hb hC0 L θ T h_sl' (by simpa [shiftedLoss_apply] using h_prefix)).2.2

end Papers.arxiv_2610_36097
