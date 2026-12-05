module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.CheckerboardLagBounds

/-!
# Rare-Refresh Checkerboard Kernel, Mixing Profile, and Scale Bounds

Formalization of the rare-refresh checkerboard family (Sections 4.2.1–4.2.2 of
`arXiv:2610.10860`), proved under standard Lean axioms:
* state space `CheckerboardState`, block indices `BlockIdx`, explicit control/hidden block
  partition `blockSplitEquiv` and `splitTheta`, and uniform stationary law `uniformCheckerboard`;
* balanced checkerboard left-to-right kernel `checkerboardLeftRightKernel` ($K_\theta$) and
  rare-refresh transition kernel `rareRefreshMatrix` ($P_\theta$);
* `lem_checkerboard_kernel`: stochasticity, unique uniform stationarity, two-step primitivity,
  and uniform ergodicity of $P_\theta$;
* `rareRefreshMatrix_pow_eq` and `lem_common_average_mixing_coefficient`: closed-form $t$-step
  transition matrix, exact row-wise TV distances, exact $\beta$-mixing profile, and uniform
  envelopes (`rrB`, `rrW`, `rrHinge`);
* `lem_checkerboard_mixing_scales`, `eq_rr_theorem_target_scale`, and `eq_rr_theorem_J_scale`:
  worst-case mixing time bounds, average mixing time scale $2R < t_{\mathrm{mix}}^\sharp(\xi_0)
  \le 10R$, and effective-support envelope bounds.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. State space, block partition, and uniform distribution -/

section StateAndBlocks

private lemma fin_two_cases (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

/-- State space $\mathcal{X} = \mathsf{X}_{\mathrm{L}} \cup \mathsf{X}_{\mathrm{R}}$ of size $D$,
indexed by region bit `Fin 2`, block coordinate `Fin (D / 4)`, and intra-block parity `Fin 2`. -/
abbrev CheckerboardState (D : ℕ) : Type :=
  Fin 2 × Fin (D / 4) × Fin 2

theorem card_checkerboardState {D : ℕ} (hD : 4 ∣ D) :
    Fintype.card (CheckerboardState D) = D := by
  simp only [CheckerboardState, Fintype.card_prod, Fintype.card_fin]
  have hdiv := Nat.mul_div_cancel' hD
  omega

lemma neZero_div_four_of_assumption1 {R D : ℕ} (h : Assumption1 R D) : NeZero (D / 4) := by
  have hD := h.sixtyFour_le_D
  exact ⟨by omega⟩

lemma nonempty_checkerboardState {R D : ℕ} (h : Assumption1 R D) :
    Nonempty (CheckerboardState D) := by
  have := neZero_div_four_of_assumption1 h
  infer_instance

/-- Uniform distribution $\pi(x) = 1/D$ on `CheckerboardState D`. -/
noncomputable def uniformCheckerboard (D : ℕ) : CheckerboardState D → ℝ :=
  fun _ ↦ 1 / (D : ℝ)

lemma uniformCheckerboard_def (D : ℕ) :
    uniformCheckerboard D = fun _ : CheckerboardState D ↦ 1 / (D : ℝ) := by
  ext x
  rw [uniformCheckerboard]

@[simp, grind =]
lemma uniformCheckerboard_apply (D : ℕ) (x : CheckerboardState D) :
    uniformCheckerboard D x = 1 / (D : ℝ) := by
  rw [uniformCheckerboard_def]

lemma uniformCheckerboard_nonneg (D : ℕ) (x : CheckerboardState D) :
    0 ≤ uniformCheckerboard D x := by
  rw [uniformCheckerboard_apply]
  positivity

lemma uniformCheckerboard_pos {D : ℕ} (hD : 0 < D) (x : CheckerboardState D) :
    0 < uniformCheckerboard D x := by
  rw [uniformCheckerboard_apply]
  positivity

theorem isProbDist_uniformCheckerboard {D : ℕ} (hD_pos : 0 < D) (hD_dvd : 4 ∣ D) :
    IsProbDist (uniformCheckerboard D) := by
  refine ⟨uniformCheckerboard_nonneg D, ?_⟩
  simp only [uniformCheckerboard_apply, sum_const, card_univ, card_checkerboardState hD_dvd,
    nsmul_eq_mul]
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  field_simp

theorem isProbDist_uniformCheckerboard_of_assumption1 {R D : ℕ} (h : Assumption1 R D) :
    IsProbDist (uniformCheckerboard D) :=
  isProbDist_uniformCheckerboard h.pos_D h.four_dvd_D

/-- Index set of the $2M = D^2 / 16$ checkerboard $2 \times 2$ blocks $e = (a, b)$. -/
abbrev BlockIdx (D : ℕ) : Type :=
  Fin (D / 4) × Fin (D / 4)

lemma sixteen_dvd_sq {D : ℕ} (hD : 4 ∣ D) : 16 ∣ D ^ 2 := by
  obtain ⟨k, rfl⟩ := hD
  exact ⟨k ^ 2, by ring⟩

lemma thirtyTwo_dvd_sq {D : ℕ} (hD : 8 ∣ D) : 32 ∣ D ^ 2 := by
  obtain ⟨k, rfl⟩ := hD
  exact ⟨2 * k ^ 2, by ring⟩

theorem card_blockIdx {D : ℕ} (hD : 8 ∣ D) :
    Fintype.card (BlockIdx D) = D ^ 2 / 16 := by
  simp only [BlockIdx, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := hD
  have h1 : 8 * k / 4 = 2 * k := by omega
  have h2 : (8 * k) ^ 2 / 16 = 4 * k ^ 2 := by
    rw [show (8 * k) ^ 2 = 16 * (4 * k ^ 2) by ring, Nat.mul_div_right _ (by decide)]
  rw [h1, h2]
  ring

theorem card_blockIdx_eq_two_mul {D : ℕ} (hD : 8 ∣ D) :
    Fintype.card (BlockIdx D) = 2 * (D ^ 2 / 32) := by
  rw [card_blockIdx hD]
  obtain ⟨k, rfl⟩ := hD
  rw [show (8 * k) ^ 2 = 16 * (4 * k ^ 2) by ring, Nat.mul_div_right _ (by decide)]
  rw [show 16 * (4 * k ^ 2) = 32 * (2 * k ^ 2) by ring, Nat.mul_div_right _ (by decide)]
  ring

private lemma div_eight_mul_div_four {D : ℕ} (hD : 8 ∣ D) :
    (D / 8) * (D / 4) = D ^ 2 / 32 := by
  obtain ⟨k, rfl⟩ := hD
  have h1 : 8 * k / 8 = k := by omega
  have h2 : 8 * k / 4 = 2 * k := by omega
  have h3 : (8 * k) ^ 2 / 32 = 2 * k ^ 2 := by
    rw [show (8 * k) ^ 2 = 32 * (2 * k ^ 2) by ring, Nat.mul_div_right _ (by decide)]
  rw [h1, h2, h3]
  ring

/-- Explicit partition of `BlockIdx D` into $M = D^2 / 32$ control blocks (`Sum.inl`) and
$M = D^2 / 32$ hidden blocks (`Sum.inr`). -/
def blockSplitEquiv (D : ℕ) (hD : 8 ∣ D) :
    Fin (D ^ 2 / 32) ⊕ Fin (D ^ 2 / 32) ≃ BlockIdx D :=
  let hM : D ^ 2 / 32 = (D / 8) * (D / 4) := (div_eight_mul_div_four hD).symm
  let hsum : D / 8 + D / 8 = D / 4 := by
    obtain ⟨k, rfl⟩ := hD
    omega
  ((Equiv.sumCongr (finCongr hM) (finCongr hM)).trans
      (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)).trans
    (((Equiv.sumProdDistrib (Fin (D / 8)) (Fin (D / 8)) (Fin (D / 4))).symm).trans
      ((Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin (D / 4)))).trans
        (Equiv.prodCongr (finCongr hsum) (Equiv.refl (Fin (D / 4))))))

/-- Boolean indicator selecting the $M$ control blocks (`true`) vs. hidden blocks (`false`). -/
def isControlBlock (D : ℕ) (hD : 8 ∣ D) (e : BlockIdx D) : Bool :=
  ((blockSplitEquiv D hD).symm e).isLeft

lemma isControlBlock_def (D : ℕ) (hD : 8 ∣ D) (e : BlockIdx D) :
    isControlBlock D hD e = ((blockSplitEquiv D hD).symm e).isLeft := by
  rw [isControlBlock]

@[simp, grind =]
lemma isControlBlock_inl (D : ℕ) (hD : 8 ∣ D) (j : Fin (D ^ 2 / 32)) :
    isControlBlock D hD (blockSplitEquiv D hD (Sum.inl j)) = true := by
  rw [isControlBlock_def, Equiv.symm_apply_apply]
  rfl

@[simp, grind =]
lemma isControlBlock_inr (D : ℕ) (hD : 8 ∣ D) (j : Fin (D ^ 2 / 32)) :
    isControlBlock D hD (blockSplitEquiv D hD (Sum.inr j)) = false := by
  rw [isControlBlock_def, Equiv.symm_apply_apply]
  rfl

/-- Parameter vector $\theta(c, u)$ assigning $c$ to every control block and $u_j$ to hidden
block $j$. -/
def splitTheta (D : ℕ) (hD : 8 ∣ D) (c : ℝ) (u : Fin (D ^ 2 / 32) → ℝ) : BlockIdx D → ℝ :=
  fun e ↦ Sum.elim (fun _ ↦ c) u ((blockSplitEquiv D hD).symm e)

lemma splitTheta_def (D : ℕ) (hD : 8 ∣ D) (c : ℝ) (u : Fin (D ^ 2 / 32) → ℝ) :
    splitTheta D hD c u =
      fun e ↦ Sum.elim (fun _ ↦ c) u ((blockSplitEquiv D hD).symm e) := by
  ext e
  rw [splitTheta]

lemma splitTheta_apply (D : ℕ) (hD : 8 ∣ D) (c : ℝ) (u : Fin (D ^ 2 / 32) → ℝ)
    (e : BlockIdx D) :
    splitTheta D hD c u e = Sum.elim (fun _ ↦ c) u ((blockSplitEquiv D hD).symm e) := by
  rw [splitTheta_def]

@[simp, grind =]
lemma splitTheta_inl (D : ℕ) (hD : 8 ∣ D) (c : ℝ) (u : Fin (D ^ 2 / 32) → ℝ)
    (j : Fin (D ^ 2 / 32)) :
    splitTheta D hD c u (blockSplitEquiv D hD (Sum.inl j)) = c := by
  rw [splitTheta_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp, grind =]
lemma splitTheta_inr (D : ℕ) (hD : 8 ∣ D) (c : ℝ) (u : Fin (D ^ 2 / 32) → ℝ)
    (j : Fin (D ^ 2 / 32)) :
    splitTheta D hD c u (blockSplitEquiv D hD (Sum.inr j)) = u j := by
  rw [splitTheta_apply, Equiv.symm_apply_apply, Sum.elim_inr]

lemma abs_splitTheta_lt_one {D : ℕ} (hD : 8 ∣ D) {c : ℝ} {u : Fin (D ^ 2 / 32) → ℝ}
    (hc : |c| < 1) (hu : ∀ j, |u j| < 1) (e : BlockIdx D) :
    |splitTheta D hD c u e| < 1 := by
  rw [splitTheta_apply]
  cases h : (blockSplitEquiv D hD).symm e with
  | inl j => simpa using hc
  | inr j => simpa using hu j

end StateAndBlocks

/-! ### 2. Checkerboard left-to-right kernel $K_\theta$ and rare-refresh kernel $P_\theta$ -/

section Kernels

/-- Conditional left-to-right checkerboard kernel $K_\theta$ on $d = D/2$ states
`Fin (D / 4) × Fin 2`. -/
noncomputable def checkerboardLeftRightKernel (D : ℕ) (θ : BlockIdx D → ℝ) :
    Matrix (Fin (D / 4) × Fin 2) (Fin (D / 4) × Fin 2) ℝ :=
  Matrix.of fun x y ↦
    (if x.2 = y.2 then 1 + θ (x.1, y.1) else 1 - θ (x.1, y.1)) / ((D : ℝ) / 2)

lemma checkerboardLeftRightKernel_def (D : ℕ) (θ : BlockIdx D → ℝ) :
    checkerboardLeftRightKernel D θ = Matrix.of fun x y ↦
      (if x.2 = y.2 then 1 + θ (x.1, y.1) else 1 - θ (x.1, y.1)) / ((D : ℝ) / 2) := by
  ext x y
  rw [checkerboardLeftRightKernel, Matrix.of_apply]

@[simp, grind =]
lemma checkerboardLeftRightKernel_apply (D : ℕ) (θ : BlockIdx D → ℝ)
    (x y : Fin (D / 4) × Fin 2) :
    checkerboardLeftRightKernel D θ x y =
      (if x.2 = y.2 then 1 + θ (x.1, y.1) else 1 - θ (x.1, y.1)) / ((D : ℝ) / 2) := by
  rw [checkerboardLeftRightKernel_def, Matrix.of_apply]

lemma checkerboardLeftRightKernel_nonneg {D : ℕ} {θ : BlockIdx D → ℝ}
    (hθ : ∀ e, |θ e| ≤ 1) (x y : Fin (D / 4) × Fin 2) :
    0 ≤ checkerboardLeftRightKernel D θ x y := by
  rw [checkerboardLeftRightKernel_apply]
  have hbounds := abs_le.mp (hθ (x.1, y.1))
  refine div_nonneg ?_ (by positivity)
  split_ifs <;> linarith

lemma checkerboardLeftRightKernel_pos {D : ℕ} (hD : 0 < D) {θ : BlockIdx D → ℝ}
    (hθ : ∀ e, |θ e| < 1) (x y : Fin (D / 4) × Fin 2) :
    0 < checkerboardLeftRightKernel D θ x y := by
  rw [checkerboardLeftRightKernel_apply]
  have hbounds := abs_lt.mp (hθ (x.1, y.1))
  refine div_pos ?_ (by positivity)
  split_ifs <;> linarith

private lemma div_four_cast {D : ℕ} (hD : 4 ∣ D) : ((D / 4 : ℕ) : ℝ) = (D : ℝ) / 4 := by
  rw [Nat.cast_div hD (by norm_num)]
  push_cast
  rfl

theorem row_sum_checkerboardLeftRightKernel {D : ℕ} (hD_pos : 0 < D) (hD_dvd : 4 ∣ D)
    (θ : BlockIdx D → ℝ) (x : Fin (D / 4) × Fin 2) :
    ∑ y : Fin (D / 4) × Fin 2, checkerboardLeftRightKernel D θ x y = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner (b : Fin (D / 4)) :
      ∑ β : Fin 2, checkerboardLeftRightKernel D θ x (b, β) = 4 / (D : ℝ) := by
    rw [Fin.sum_univ_two]
    simp only [checkerboardLeftRightKernel_apply]
    rcases x with ⟨a, α⟩
    rcases fin_two_cases α with rfl | rfl <;> simp <;> ring
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_four_cast hD_dvd]
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  field_simp

theorem col_sum_checkerboardLeftRightKernel {D : ℕ} (hD_pos : 0 < D) (hD_dvd : 4 ∣ D)
    (θ : BlockIdx D → ℝ) (y : Fin (D / 4) × Fin 2) :
    ∑ x : Fin (D / 4) × Fin 2, checkerboardLeftRightKernel D θ x y = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner (a : Fin (D / 4)) :
      ∑ α : Fin 2, checkerboardLeftRightKernel D θ (a, α) y = 4 / (D : ℝ) := by
    rw [Fin.sum_univ_two]
    simp only [checkerboardLeftRightKernel_apply]
    rcases y with ⟨b, β⟩
    rcases fin_two_cases β with rfl | rfl <;> simp <;> ring
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_four_cast hD_dvd]
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  field_simp

theorem isStochasticMatrix_checkerboardLeftRightKernel {D : ℕ} (hD_pos : 0 < D)
    (hD_dvd : 4 ∣ D) {θ : BlockIdx D → ℝ} (hθ : ∀ e, |θ e| ≤ 1) :
    IsStochasticMatrix (checkerboardLeftRightKernel D θ) :=
  ⟨checkerboardLeftRightKernel_nonneg hθ, row_sum_checkerboardLeftRightKernel hD_pos hD_dvd θ⟩

/-- The rare-refresh checkerboard transition matrix $P_\theta$ on `CheckerboardState D`. -/
noncomputable def rareRefreshMatrix (R D : ℕ) (θ : BlockIdx D → ℝ) :
    Matrix (CheckerboardState D) (CheckerboardState D) ℝ :=
  Matrix.of fun x y ↦
    if x.1 = y.1 then
      if x.2 = y.2 then 1 - 1 / (R : ℝ) else 0
    else if x.1 = 0 then
      (1 / (R : ℝ)) * checkerboardLeftRightKernel D θ x.2 y.2
    else
      (1 / (R : ℝ)) * (2 / (D : ℝ))

lemma rareRefreshMatrix_def (R D : ℕ) (θ : BlockIdx D → ℝ) :
    rareRefreshMatrix R D θ = Matrix.of fun x y ↦
      if x.1 = y.1 then
        if x.2 = y.2 then 1 - 1 / (R : ℝ) else 0
      else if x.1 = 0 then
        (1 / (R : ℝ)) * checkerboardLeftRightKernel D θ x.2 y.2
      else
        (1 / (R : ℝ)) * (2 / (D : ℝ)) := by
  ext x y
  rw [rareRefreshMatrix, Matrix.of_apply]

@[simp, grind =]
lemma rareRefreshMatrix_apply (R D : ℕ) (θ : BlockIdx D → ℝ) (x y : CheckerboardState D) :
    rareRefreshMatrix R D θ x y =
      if x.1 = y.1 then
        if x.2 = y.2 then 1 - 1 / (R : ℝ) else 0
      else if x.1 = 0 then
        (1 / (R : ℝ)) * checkerboardLeftRightKernel D θ x.2 y.2
      else
        (1 / (R : ℝ)) * (2 / (D : ℝ)) := by
  rw [rareRefreshMatrix_def, Matrix.of_apply]

lemma rareRefreshMatrix_LL (R D : ℕ) (θ : BlockIdx D → ℝ) (u v : Fin (D / 4) × Fin 2) :
    rareRefreshMatrix R D θ (0, u) (0, v) = if u = v then 1 - 1 / (R : ℝ) else 0 := by
  simp [rareRefreshMatrix_apply]

lemma rareRefreshMatrix_LR (R D : ℕ) (θ : BlockIdx D → ℝ) (u v : Fin (D / 4) × Fin 2) :
    rareRefreshMatrix R D θ (0, u) (1, v) =
      (1 / (R : ℝ)) * checkerboardLeftRightKernel D θ u v := by
  simp [rareRefreshMatrix_apply]

lemma rareRefreshMatrix_RL (R D : ℕ) (θ : BlockIdx D → ℝ) (u v : Fin (D / 4) × Fin 2) :
    rareRefreshMatrix R D θ (1, u) (0, v) = (1 / (R : ℝ)) * (2 / (D : ℝ)) := by
  simp [rareRefreshMatrix_apply]

lemma rareRefreshMatrix_RR (R D : ℕ) (θ : BlockIdx D → ℝ) (u v : Fin (D / 4) × Fin 2) :
    rareRefreshMatrix R D θ (1, u) (1, v) = if u = v then 1 - 1 / (R : ℝ) else 0 := by
  simp [rareRefreshMatrix_apply]

end Kernels

/-! ### 3. `lem_checkerboard_kernel`: stochasticity, stationarity, primitivity, and ergodicity -/

section KernelProperties

private lemma card_half_state {D : ℕ} (hD : 4 ∣ D) :
    Fintype.card (Fin (D / 4) × Fin 2) = D / 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hdiv := Nat.mul_div_cancel' hD
  omega

private lemma half_state_cast {D : ℕ} (hD : 4 ∣ D) :
    ((Fintype.card (Fin (D / 4) × Fin 2) : ℕ) : ℝ) = (D : ℝ) / 2 := by
  rw [card_half_state hD, Nat.cast_div (dvd_trans (by decide : 2 ∣ 4) hD) (by norm_num)]
  push_cast
  rfl

theorem isStochasticMatrix_rareRefreshMatrix_of_le {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| ≤ 1) :
    IsStochasticMatrix (rareRefreshMatrix R D θ) := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hq : 0 ≤ 1 - 1 / (R : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [rareRefreshMatrix_apply]
    split_ifs
    · exact hq
    · exact le_rfl
    · exact mul_nonneg (by positivity) (checkerboardLeftRightKernel_nonneg hθ x.2 y.2)
    · positivity
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases x with ⟨r, u⟩
    rcases fin_two_cases r with rfl | rfl
    · simp only [rareRefreshMatrix_LL, rareRefreshMatrix_LR, sum_ite_eq, mem_univ, ↓reduceIte,
        ← mul_sum, row_sum_checkerboardLeftRightKernel h.pos_D h.four_dvd_D θ u, mul_one]
      ring
    · simp only [rareRefreshMatrix_RL, rareRefreshMatrix_RR, sum_const, card_univ,
        half_state_cast h.four_dvd_D, nsmul_eq_mul, sum_ite_eq, mem_univ, ↓reduceIte]
      have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
      field_simp
      ring

theorem isStochasticMatrix_rareRefreshMatrix {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) :
    IsStochasticMatrix (rareRefreshMatrix R D θ) :=
  isStochasticMatrix_rareRefreshMatrix_of_le h fun e ↦ (hθ e).le

theorem col_sum_rareRefreshMatrix {R D : ℕ} (h : Assumption1 R D) (θ : BlockIdx D → ℝ)
    (y : CheckerboardState D) :
    ∑ x : CheckerboardState D, rareRefreshMatrix R D θ x y = 1 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases y with ⟨r, v⟩
  rcases fin_two_cases r with rfl | rfl
  · simp only [rareRefreshMatrix_LL, rareRefreshMatrix_RL, sum_ite_eq', mem_univ, ↓reduceIte,
      sum_const, card_univ, half_state_cast h.four_dvd_D, nsmul_eq_mul]
    have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
    field_simp
    ring
  · simp only [rareRefreshMatrix_LR, rareRefreshMatrix_RR, ← mul_sum,
      col_sum_checkerboardLeftRightKernel h.pos_D h.four_dvd_D θ v, mul_one, sum_ite_eq',
      mem_univ, ↓reduceIte]
    ring

theorem isStationaryMeasure_rareRefreshMatrix {R D : ℕ} (h : Assumption1 R D)
    (θ : BlockIdx D → ℝ) :
    IsStationaryMeasure (rareRefreshMatrix R D θ) (uniformCheckerboard D) := by
  ext y
  simp only [Matrix.vecMul, dotProduct, uniformCheckerboard_apply, ← mul_sum,
    col_sum_rareRefreshMatrix h θ y, mul_one]

theorem rareRefreshMatrix_sq_pos {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) (x y : CheckerboardState D) :
    0 < ((rareRefreshMatrix R D θ) ^ 2) x y := by
  rw [pow_two, Matrix.mul_apply]
  have hP := isStochasticMatrix_rareRefreshMatrix h hθ
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRpos : (0 : ℝ) < R := h.R_pos_real
  have hDpos : (0 : ℝ) < D := h.D_pos_real
  have hstay : 0 < 1 - 1 / (R : ℝ) := by
    rw [sub_pos, div_lt_one hRpos]
    linarith
  have hq : 0 < 1 / (R : ℝ) := by positivity
  have hUd : 0 < 2 / (D : ℝ) := by positivity
  have hwitness (z : CheckerboardState D)
      (hz : 0 < rareRefreshMatrix R D θ x z * rareRefreshMatrix R D θ z y) :
      0 < ∑ w : CheckerboardState D, rareRefreshMatrix R D θ x w * rareRefreshMatrix R D θ w y :=
    lt_of_lt_of_le hz (single_le_sum
      (fun w _ ↦ mul_nonneg (hP.nonneg x w) (hP.nonneg w y)) (mem_univ z))
  rcases x with ⟨rx, u⟩
  rcases y with ⟨ry, v⟩
  rcases fin_two_cases rx with rfl | rfl <;> rcases fin_two_cases ry with rfl | rfl
  · refine hwitness (1, u) ?_
    rw [rareRefreshMatrix_LR, rareRefreshMatrix_RL]
    exact mul_pos (mul_pos hq (checkerboardLeftRightKernel_pos h.pos_D hθ u u)) (mul_pos hq hUd)
  · refine hwitness (1, v) ?_
    rw [rareRefreshMatrix_LR, rareRefreshMatrix_RR, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
    exact mul_pos (mul_pos hq (checkerboardLeftRightKernel_pos h.pos_D hθ u v)) hstay
  · refine hwitness (0, v) ?_
    rw [rareRefreshMatrix_RL, rareRefreshMatrix_LL, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
    exact mul_pos (mul_pos hq hUd) hstay
  · refine hwitness (0, u) ?_
    rw [rareRefreshMatrix_RL, rareRefreshMatrix_LR]
    exact mul_pos (mul_pos hq hUd)
      (mul_pos hq (checkerboardLeftRightKernel_pos h.pos_D hθ u v))

theorem isPrimitive_rareRefreshMatrix {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) :
    (rareRefreshMatrix R D θ).IsPrimitive :=
  ⟨(isStochasticMatrix_rareRefreshMatrix h hθ).nonneg, 2, by decide,
    rareRefreshMatrix_sq_pos h hθ⟩

theorem isUniformlyErgodicMatrix_rareRefreshMatrix {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) :
    isUniformlyErgodicMatrix (rareRefreshMatrix R D θ) := by
  have : Nonempty (CheckerboardState D) := nonempty_checkerboardState h
  exact isUniformlyErgodicMatrix_of_isPrimitive (isStochasticMatrix_rareRefreshMatrix h hθ)
    (isPrimitive_rareRefreshMatrix h hθ)

theorem eq_uniformCheckerboard_of_isStationaryMeasure {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) {π' : CheckerboardState D → ℝ}
    (hπ'_prob : IsProbDist π')
    (hπ'_stat : IsStationaryMeasure (rareRefreshMatrix R D θ) π') :
    π' = uniformCheckerboard D := by
  set P := rareRefreshMatrix R D θ
  set π := uniformCheckerboard D
  have hP := isStochasticMatrix_rareRefreshMatrix h hθ
  have hPrim := isPrimitive_rareRefreshMatrix h hθ
  have hπ := isStationaryMeasure_rareRefreshMatrix h θ
  have hπ_prob := isProbDist_uniformCheckerboard_of_assumption1 h
  have htend := hPrim.tendsto_maxTvDist hP hπ hπ_prob
  have hle (t : ℕ) : tvDistVec π' π ≤ P.maxTvDist π t := by
    have hpow := (hπ'_stat.pow t)
    rw [isStationaryMeasure_iff] at hpow
    calc tvDistVec π' π
        = tvDistVec (π' ᵥ* P ^ t) π := by rw [hpow]
      _ ≤ P.maxTvDist π t := Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π t hπ'_prob
  have htv_le : tvDistVec π' π ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle)
  exact tvDistVec_eq_zero_iff.mp (le_antisymm htv_le (tvDistVec_nonneg π' π))

/-- Lemma 4.2.1 (`lem:checkerboard-kernel`): $P_\theta$ is a primitive uniformly ergodic
stochastic matrix with unique stationary distribution `uniformCheckerboard D`. -/
theorem lem_checkerboard_kernel {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) :
    IsStochasticMatrix (rareRefreshMatrix R D θ) ∧
    IsStationaryMeasure (rareRefreshMatrix R D θ) (uniformCheckerboard D) ∧
    (∀ π' : CheckerboardState D → ℝ, IsProbDist π' →
      IsStationaryMeasure (rareRefreshMatrix R D θ) π' → π' = uniformCheckerboard D) ∧
    (rareRefreshMatrix R D θ).IsPrimitive ∧
    isUniformlyErgodicMatrix (rareRefreshMatrix R D θ) :=
  ⟨isStochasticMatrix_rareRefreshMatrix h hθ,
   isStationaryMeasure_rareRefreshMatrix h θ,
   fun _ hprob hstat ↦ eq_uniformCheckerboard_of_isStationaryMeasure h hθ hprob hstat,
   isPrimitive_rareRefreshMatrix h hθ,
   isUniformlyErgodicMatrix_rareRefreshMatrix h hθ⟩

end KernelProperties

/-! ### 4. Closed-form $t$-step matrix powers and `lem_common_average_mixing_coefficient` -/

section ProfileFormula

private lemma rrR_succ (R t : ℕ) :
    rrR R (t + 1) = (1 - 1 / (R : ℝ)) * rrR R t := by
  simp only [rrR_apply, pow_succ']

private lemma rrP_succ (R t : ℕ) :
    rrP R (t + 1) = (1 - 2 / (R : ℝ)) * rrP R t := by
  simp only [rrP_apply, pow_succ']

private lemma rrW_succ (R : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    rrW R (t + 1) = (1 - 1 / (R : ℝ)) * rrW R t + (1 / (R : ℝ)) * rrR R t := by
  simp only [rrW_apply, rrR_apply, Nat.add_sub_cancel]
  have hsub : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
  have hpow : (1 - 1 / (R : ℝ)) ^ t = (1 - 1 / (R : ℝ)) ^ (t - 1) * (1 - 1 / (R : ℝ)) := by
    conv_lhs => rw [hsub, pow_succ]
  rw [hpow]
  push_cast
  ring

private lemma sum_mul_ite_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (v : α) (c : ℝ) :
    ∑ w : α, f w * (if w = v then c else 0) = f v * c := by
  simp

private lemma sum_ite_left_mul {α : Type*} [Fintype α] [DecidableEq α]
    (u : α) (c : ℝ) (f : α → ℝ) :
    ∑ w : α, (if u = w then c else 0) * f w = c * f u := by
  simp

/-- Closed-form entry formula for `(rareRefreshMatrix R D θ) ^ t` for every `t ≥ 1`. -/
theorem rareRefreshMatrix_pow_eq {R D : ℕ} (h : Assumption1 R D) (θ : BlockIdx D → ℝ) :
    ∀ {t : ℕ}, 1 ≤ t → ∀ x y : CheckerboardState D,
      ((rareRefreshMatrix R D θ) ^ t) x y =
        if x.1 = y.1 then
          (if x.2 = y.2 then rrR R t else 0) +
            (1 + rrP R t - 2 * rrR R t) / (D : ℝ)
        else if x.1 = 0 then
          (1 - rrP R t - 2 * rrW R t) / (D : ℝ) +
            rrW R t * checkerboardLeftRightKernel D θ x.2 y.2
        else
          (1 - rrP R t) / (D : ℝ) := by
  have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
  have hhalf := half_state_cast h.four_dvd_D
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro x y
    rw [pow_one, rareRefreshMatrix_apply]
    simp only [rrR_apply, rrP_apply, rrW_apply, pow_one, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_one, one_mul]
    split_ifs <;> ring
  | succ t ht ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hKrow (u : Fin (D / 4) × Fin 2) :=
      row_sum_checkerboardLeftRightKernel h.pos_D h.four_dvd_D θ u
    have hKcol (v : Fin (D / 4) × Fin 2) :=
      col_sum_checkerboardLeftRightKernel h.pos_D h.four_dvd_D θ v
    rcases x with ⟨rx, u⟩
    rcases y with ⟨ry, v⟩
    rcases fin_two_cases rx with rfl | rfl <;> rcases fin_two_cases ry with rfl | rfl
    · simp_rw [ih (0, u) (0, _), ih (0, u) (1, _), rareRefreshMatrix_LL, rareRefreshMatrix_RL]
      simp only [Fin.isValue, ↓reduceIte, zero_ne_one, sum_mul_ite_eq, ← sum_mul, sum_add_distrib,
        sum_const, card_univ, hhalf, nsmul_eq_mul, ← mul_sum, hKrow u, mul_one, rrR_succ,
        rrP_succ]
      split_ifs <;> field_simp <;> ring
    · simp_rw [ih (0, u) (0, _), ih (0, u) (1, _), rareRefreshMatrix_LR, rareRefreshMatrix_RR]
      simp only [Fin.isValue, ↓reduceIte, zero_ne_one, add_mul, sum_add_distrib, mul_assoc,
        sum_ite_left_mul, ← mul_sum, hKcol v, mul_one, sum_mul_ite_eq, sum_ite_eq', mem_univ,
        rrP_succ, rrW_succ R ht]
      ring
    · simp_rw [ih (1, u) (0, _), ih (1, u) (1, _), rareRefreshMatrix_LL, rareRefreshMatrix_RL]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, sum_mul_ite_eq, ← sum_mul, sum_add_distrib,
        sum_ite_eq, mem_univ, sum_const, card_univ, hhalf, nsmul_eq_mul, rrP_succ]
      field_simp
      ring
    · simp_rw [ih (1, u) (0, _), ih (1, u) (1, _), rareRefreshMatrix_LR, rareRefreshMatrix_RR]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, ← mul_sum, hKcol v, mul_one,
        sum_mul_ite_eq, rrR_succ, rrP_succ]
      split_ifs <;> field_simp <;> ring

lemma rareRefreshMatrix_pow_LL {R D : ℕ} (h : Assumption1 R D) (θ : BlockIdx D → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (u v : Fin (D / 4) × Fin 2) :
    ((rareRefreshMatrix R D θ) ^ t) (0, u) (0, v) =
      (if u = v then rrR R t else 0) + (1 + rrP R t - 2 * rrR R t) / (D : ℝ) := by
  simpa using rareRefreshMatrix_pow_eq h θ ht (0, u) (0, v)

lemma rareRefreshMatrix_pow_LR {R D : ℕ} (h : Assumption1 R D) (θ : BlockIdx D → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (u v : Fin (D / 4) × Fin 2) :
    ((rareRefreshMatrix R D θ) ^ t) (0, u) (1, v) =
      (1 - rrP R t - 2 * rrW R t) / (D : ℝ) +
        rrW R t * checkerboardLeftRightKernel D θ u v := by
  simpa using rareRefreshMatrix_pow_eq h θ ht (0, u) (1, v)

lemma rareRefreshMatrix_pow_RL {R D : ℕ} (h : Assumption1 R D) (θ : BlockIdx D → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (u v : Fin (D / 4) × Fin 2) :
    ((rareRefreshMatrix R D θ) ^ t) (1, u) (0, v) = (1 - rrP R t) / (D : ℝ) := by
  simpa using rareRefreshMatrix_pow_eq h θ ht (1, u) (0, v)

lemma rareRefreshMatrix_pow_RR {R D : ℕ} (h : Assumption1 R D) (θ : BlockIdx D → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (u v : Fin (D / 4) × Fin 2) :
    ((rareRefreshMatrix R D θ) ^ t) (1, u) (1, v) =
      (if u = v then rrR R t else 0) + (1 + rrP R t - 2 * rrR R t) / (D : ℝ) := by
  simpa using rareRefreshMatrix_pow_eq h θ ht (1, u) (1, v)

private lemma row_sum_rareRefreshMatrix_pow {R D : ℕ} (h : Assumption1 R D)
    (θ : BlockIdx D → ℝ) {t : ℕ} (ht : 1 ≤ t) (x : CheckerboardState D) :
    ∑ y : CheckerboardState D, ((rareRefreshMatrix R D θ) ^ t) x y = 1 := by
  have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
  have hhalf := half_state_cast h.four_dvd_D
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases x with ⟨r, u⟩
  rcases fin_two_cases r with rfl | rfl
  · simp_rw [rareRefreshMatrix_pow_LL h θ ht u, rareRefreshMatrix_pow_LR h θ ht u]
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, hhalf,
      nsmul_eq_mul, ← mul_sum, row_sum_checkerboardLeftRightKernel h.pos_D h.four_dvd_D θ u,
      mul_one]
    field_simp
    ring
  · simp_rw [rareRefreshMatrix_pow_RL h θ ht u, rareRefreshMatrix_pow_RR h θ ht u]
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, hhalf,
      nsmul_eq_mul]
    field_simp
    ring

private lemma max_same_region_sub_sum {R D : ℕ} (h : Assumption1 R D) {t : ℕ} (ht : 1 ≤ t)
    (u : Fin (D / 4) × Fin 2) :
    ∑ v : Fin (D / 4) × Fin 2,
      max (((if u = v then rrR R t else 0) + (1 + rrP R t - 2 * rrR R t) / (D : ℝ)) -
        1 / (D : ℝ)) 0 =
      rrB R D t := by
  have hDpos : (0 : ℝ) < D := h.D_pos_real
  have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
  have hdiag : (rrR R t + (1 + rrP R t - 2 * rrR R t) / (D : ℝ)) - 1 / (D : ℝ) = rrB R D t := by
    rw [rrB_apply]
    field_simp
    ring
  have hoff : (1 + rrP R t - 2 * rrR R t) / (D : ℝ) - 1 / (D : ℝ) ≤ 0 := by
    have hlt := rrP_lt_rrR h ht
    have hnum : (rrP R t - 2 * rrR R t) / (D : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by linarith [rrR_pos h t]) hDpos
    have hid : (1 + rrP R t - 2 * rrR R t) / (D : ℝ) - 1 / (D : ℝ) =
        (rrP R t - 2 * rrR R t) / (D : ℝ) := by
      field_simp
      ring
    linarith
  have hpt (v : Fin (D / 4) × Fin 2) :
      max (((if u = v then rrR R t else 0) + (1 + rrP R t - 2 * rrR R t) / (D : ℝ)) -
        1 / (D : ℝ)) 0 = if v = u then rrB R D t else 0 := by
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, hdiag, max_eq_left (rrB_pos h t).le]
    · simp only [huv, Ne.symm huv, ↓reduceIte, zero_add, max_eq_right hoff]
  simp only [hpt, sum_ite_eq', mem_univ, ↓reduceIte]

private lemma max_sub_half_add_neg_sub_half {a p : ℝ} (hp : 0 ≤ p) :
    max (a - p / 2) 0 + max (-a - p / 2) 0 = max (|a| - p / 2) 0 := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, max_eq_right (by linarith : -a - p / 2 ≤ 0), add_zero]
  · rw [abs_of_nonpos ha, max_eq_right (by linarith : a - p / 2 ≤ 0), zero_add]

theorem tvDistVec_rareRefreshMatrix_pow_right {R D : ℕ} (h : Assumption1 R D)
    (θ : BlockIdx D → ℝ) {t : ℕ} (ht : 1 ≤ t) (u : Fin (D / 4) × Fin 2) :
    tvDistVec (((rareRefreshMatrix R D θ) ^ t) (1, u)) (uniformCheckerboard D) = rrB R D t := by
  have hsum : ∑ y : CheckerboardState D, ((rareRefreshMatrix R D θ) ^ t) (1, u) y =
      ∑ y : CheckerboardState D, uniformCheckerboard D y := by
    rw [row_sum_rareRefreshMatrix_pow h θ ht (1, u),
      (isProbDist_uniformCheckerboard_of_assumption1 h).sum_eq_one]
  rw [tvDistVec_eq_sum_max_sub_zero hsum, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hL : ∑ v : Fin (D / 4) × Fin 2,
      max (((rareRefreshMatrix R D θ) ^ t) (1, u) (0, v) -
        uniformCheckerboard D (0, v)) 0 = 0 := by
    refine sum_eq_zero fun v _ ↦ ?_
    rw [rareRefreshMatrix_pow_RL h θ ht u v, uniformCheckerboard_apply]
    have hneg : (1 - rrP R t) / (D : ℝ) - 1 / (D : ℝ) ≤ 0 := by
      rw [show (1 - rrP R t) / (D : ℝ) - 1 / (D : ℝ) = -(rrP R t / (D : ℝ)) by ring]
      exact neg_nonpos.mpr (div_nonneg (rrP_nonneg h t) h.D_pos_real.le)
    exact max_eq_right hneg
  have hR : ∑ v : Fin (D / 4) × Fin 2,
      max (((rareRefreshMatrix R D θ) ^ t) (1, u) (1, v) - uniformCheckerboard D (1, v)) 0 =
      rrB R D t := by
    simp_rw [rareRefreshMatrix_pow_RR h θ ht u, uniformCheckerboard_apply]
    exact max_same_region_sub_sum h ht u
  rw [hL, hR, zero_add]

theorem tvDistVec_rareRefreshMatrix_pow_left {R D : ℕ} (h : Assumption1 R D)
    (θ : BlockIdx D → ℝ) {t : ℕ} (ht : 1 ≤ t) (a : Fin (D / 4)) (α : Fin 2) :
    tvDistVec (((rareRefreshMatrix R D θ) ^ t) (0, (a, α))) (uniformCheckerboard D) =
      rrB R D t + (2 / (D : ℝ)) * ∑ b : Fin (D / 4), rrHinge R t (θ (a, b)) := by
  have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
  have hsum : ∑ y : CheckerboardState D, ((rareRefreshMatrix R D θ) ^ t) (0, (a, α)) y =
      ∑ y : CheckerboardState D, uniformCheckerboard D y := by
    rw [row_sum_rareRefreshMatrix_pow h θ ht (0, (a, α)),
      (isProbDist_uniformCheckerboard_of_assumption1 h).sum_eq_one]
  rw [tvDistVec_eq_sum_max_sub_zero hsum, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hL : ∑ v : Fin (D / 4) × Fin 2,
      max (((rareRefreshMatrix R D θ) ^ t) (0, (a, α)) (0, v) -
        uniformCheckerboard D (0, v)) 0 = rrB R D t := by
    simp_rw [rareRefreshMatrix_pow_LL h θ ht (a, α), uniformCheckerboard_apply]
    exact max_same_region_sub_sum h ht (a, α)
  have hR : ∑ v : Fin (D / 4) × Fin 2,
      max (((rareRefreshMatrix R D θ) ^ t) (0, (a, α)) (1, v) -
        uniformCheckerboard D (1, v)) 0 =
      (2 / (D : ℝ)) * ∑ b : Fin (D / 4), rrHinge R t (θ (a, b)) := by
    rw [Fintype.sum_prod_type]
    have hinner (b : Fin (D / 4)) :
        ∑ β : Fin 2,
          max (((rareRefreshMatrix R D θ) ^ t) (0, (a, α)) (1, (b, β)) -
            uniformCheckerboard D (1, (b, β))) 0 =
          (2 / (D : ℝ)) * rrHinge R t (θ (a, b)) := by
      rw [Fin.sum_univ_two, rareRefreshMatrix_pow_LR h θ ht (a, α),
        rareRefreshMatrix_pow_LR h θ ht (a, α), checkerboardLeftRightKernel_apply,
        checkerboardLeftRightKernel_apply, uniformCheckerboard_apply, uniformCheckerboard_apply]
      have hpos_coef : (0 : ℝ) ≤ 2 / (D : ℝ) := by positivity
      have hid1 : (1 - rrP R t - 2 * rrW R t) / (D : ℝ) +
          rrW R t * ((1 + θ (a, b)) / ((D : ℝ) / 2)) - 1 / (D : ℝ) =
          (2 / (D : ℝ)) * (rrW R t * θ (a, b) - rrP R t / 2) := by
        field_simp
        ring
      have hid2 : (1 - rrP R t - 2 * rrW R t) / (D : ℝ) +
          rrW R t * ((1 - θ (a, b)) / ((D : ℝ) / 2)) - 1 / (D : ℝ) =
          (2 / (D : ℝ)) * (-rrW R t * θ (a, b) - rrP R t / 2) := by
        field_simp
        ring
      have hmax_sum :
          max ((2 / (D : ℝ)) * (rrW R t * θ (a, b) - rrP R t / 2)) 0 +
            max ((2 / (D : ℝ)) * (-rrW R t * θ (a, b) - rrP R t / 2)) 0 =
            (2 / (D : ℝ)) * rrHinge R t (θ (a, b)) := by
        rw [← mul_zero (2 / (D : ℝ)), ← mul_max_of_nonneg _ _ hpos_coef,
          ← mul_max_of_nonneg _ _ hpos_coef, ← mul_add,
          show -rrW R t * θ (a, b) = -(rrW R t * θ (a, b)) by ring,
          max_sub_half_add_neg_sub_half (rrP_nonneg h t), abs_mul,
          abs_of_nonneg (rrW_nonneg h t), rrHinge_apply]
      rcases fin_two_cases α with rfl | rfl
      · rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
          ite_eq_right_iff.mpr (fun h01 ↦ by simp at h01), hid1, hid2, hmax_sum]
      · rw [ite_eq_right_iff.mpr (fun h10 ↦ by simp at h10),
          ite_eq_left_iff.mpr (fun h1 ↦ absurd rfl h1), hid2, hid1, add_comm, hmax_sum]
    simp_rw [hinner, ← mul_sum]
  rw [hL, hR]

/-- Lemma 4.2.2 (`lem:common-average-mixing-coefficient`): exact $\beta$-mixing profile
$\beta_{P_\theta}(t) = b_t + \frac{4}{D^2} \sum_{e} g_t(\theta_e)$ for every $t \ge 1$. -/
theorem lem_common_average_mixing_coefficient {R D : ℕ} (h : Assumption1 R D)
    (θ : BlockIdx D → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    betaMixingCoeff (rareRefreshMatrix R D θ) (uniformCheckerboard D) t =
      rrB R D t + (4 / (D : ℝ) ^ 2) * ∑ e : BlockIdx D, rrHinge R t (θ e) := by
  have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
  have hhalf := half_state_cast h.four_dvd_D
  have hD4 := div_four_cast h.four_dvd_D
  rw [betaMixingCoeff_def, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hleft :
      ∑ u : Fin (D / 4) × Fin 2,
        uniformCheckerboard D (0, u) *
          tvDistVec (((rareRefreshMatrix R D θ) ^ t) (0, u)) (uniformCheckerboard D) =
        (1 / 2 : ℝ) * rrB R D t +
          (4 / (D : ℝ) ^ 2) * ∑ e : BlockIdx D, rrHinge R t (θ e) := by
    rw [Fintype.sum_prod_type]
    have hpt (a : Fin (D / 4)) (α : Fin 2) :
        uniformCheckerboard D (0, (a, α)) *
          tvDistVec (((rareRefreshMatrix R D θ) ^ t) (0, (a, α))) (uniformCheckerboard D) =
          (1 / (D : ℝ)) * rrB R D t +
            (2 / (D : ℝ) ^ 2) * ∑ b : Fin (D / 4), rrHinge R t (θ (a, b)) := by
      rw [uniformCheckerboard_apply, tvDistVec_rareRefreshMatrix_pow_left h θ ht a α]
      ring
    simp_rw [hpt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_add,
      sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hD4]
    have hsum_b :
        ∑ a : Fin (D / 4),
          (2 : ℝ) * ((2 / (D : ℝ) ^ 2) * ∑ b : Fin (D / 4), rrHinge R t (θ (a, b))) =
          (4 / (D : ℝ) ^ 2) * ∑ e : BlockIdx D, rrHinge R t (θ e) := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hsum_b]
    field_simp
    ring
  have hright :
      ∑ u : Fin (D / 4) × Fin 2,
        uniformCheckerboard D (1, u) *
          tvDistVec (((rareRefreshMatrix R D θ) ^ t) (1, u)) (uniformCheckerboard D) =
        (1 / 2 : ℝ) * rrB R D t := by
    have hpt (u : Fin (D / 4) × Fin 2) :
        uniformCheckerboard D (1, u) *
          tvDistVec (((rareRefreshMatrix R D θ) ^ t) (1, u)) (uniformCheckerboard D) =
          (1 / (D : ℝ)) * rrB R D t := by
      rw [uniformCheckerboard_apply, tvDistVec_rareRefreshMatrix_pow_right h θ ht u]
    simp_rw [hpt]
    rw [sum_const, card_univ, nsmul_eq_mul, hhalf]
    field_simp
  rw [hleft, hright]
  ring

/-- Common-coefficient $\beta$-mixing profile (`eq:rr-common-profile`):
$\beta_c(t) = b_t + \frac{1}{4} g_t(c)$ for $t \ge 1$. -/
theorem betaMixingCoeff_rareRefreshMatrix_const {R D : ℕ} (h : Assumption1 R D)
    (c : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    betaMixingCoeff (rareRefreshMatrix R D (fun _ ↦ c)) (uniformCheckerboard D) t =
      rrB R D t + rrHinge R t c / 4 := by
  rw [lem_common_average_mixing_coefficient h _ ht, sum_const, card_univ,
    card_blockIdx h.eight_dvd_D, nsmul_eq_mul]
  have hcast : ((D ^ 2 / 16 : ℕ) : ℝ) = (D : ℝ) ^ 2 / 16 := by
    rw [Nat.cast_div (sixteen_dvd_sq h.four_dvd_D) (by norm_num)]
    push_cast
    rfl
  have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
  rw [hcast]
  field_simp
  ring

/-- Split-coefficient $\beta$-mixing profile (`eq:loc-split-profile`):
$\beta_{(c,u)}(t) = b_t + \frac{1}{8} g_t(c) + \frac{1}{8M} \sum_{j} g_t(u_j)$ for $t \ge 1$. -/
theorem betaMixingCoeff_rareRefreshMatrix_splitTheta {R D : ℕ} (h : Assumption1 R D)
    (c : ℝ) (u : Fin (D ^ 2 / 32) → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    betaMixingCoeff (rareRefreshMatrix R D (splitTheta D h.eight_dvd_D c u))
      (uniformCheckerboard D) t =
      rrB R D t + rrHinge R t c / 8 +
        (1 / (8 * ((D ^ 2 / 32 : ℕ) : ℝ))) *
          ∑ j : Fin (D ^ 2 / 32), rrHinge R t (u j) := by
  rw [lem_common_average_mixing_coefficient h _ ht,
    ← Equiv.sum_comp (blockSplitEquiv D h.eight_dvd_D), Fintype.sum_sum_type]
  simp only [splitTheta_inl, splitTheta_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((D ^ 2 / 32 : ℕ) : ℝ) = (D : ℝ) ^ 2 / 32 := by
    rw [Nat.cast_div (thirtyTwo_dvd_sq h.eight_dvd_D) (by norm_num)]
    push_cast
    rfl
  have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
  rw [hcast]
  field_simp
  ring

theorem tvDistVec_rareRefreshMatrix_pow_zero {R D : ℕ} (h : Assumption1 R D)
    (θ : BlockIdx D → ℝ) (x : CheckerboardState D) :
    tvDistVec (((rareRefreshMatrix R D θ) ^ 0) x) (uniformCheckerboard D) = 1 - 1 / (D : ℝ) := by
  have hDpos : (0 : ℝ) < D := h.D_pos_real
  have hD1 : 1 / (D : ℝ) ≤ 1 := by
    rw [div_le_one hDpos]
    linarith [h.D_ge_sixtyFour_real]
  have hsum : ∑ y : CheckerboardState D, ((rareRefreshMatrix R D θ) ^ 0) x y =
      ∑ y : CheckerboardState D, uniformCheckerboard D y := by
    rw [pow_zero]
    simp only [Matrix.one_apply, sum_ite_eq, mem_univ, ↓reduceIte,
      (isProbDist_uniformCheckerboard_of_assumption1 h).sum_eq_one]
  rw [tvDistVec_eq_sum_max_sub_zero hsum, pow_zero]
  have hpt (y : CheckerboardState D) :
      max ((1 : Matrix (CheckerboardState D) (CheckerboardState D) ℝ) x y -
        uniformCheckerboard D y) 0 = if y = x then 1 - 1 / (D : ℝ) else 0 := by
    simp only [Matrix.one_apply, uniformCheckerboard_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, max_eq_left (sub_nonneg.mpr hD1)]
    · simp only [hyx, Ne.symm hyx, ↓reduceIte]
      exact max_eq_right (by linarith [show (0 : ℝ) < 1 / (D : ℝ) by positivity])
  simp only [hpt, sum_ite_eq', mem_univ, ↓reduceIte]

theorem betaMixingCoeff_rareRefreshMatrix_zero {R D : ℕ} (h : Assumption1 R D)
    (θ : BlockIdx D → ℝ) :
    betaMixingCoeff (rareRefreshMatrix R D θ) (uniformCheckerboard D) 0 = 1 - 1 / (D : ℝ) := by
  rw [betaMixingCoeff_def]
  simp_rw [tvDistVec_rareRefreshMatrix_pow_zero h θ, ← sum_mul,
    (isProbDist_uniformCheckerboard_of_assumption1 h).sum_eq_one, one_mul]

theorem maxTvDist_rareRefreshMatrix_zero {R D : ℕ} (h : Assumption1 R D)
    (θ : BlockIdx D → ℝ) :
    (rareRefreshMatrix R D θ).maxTvDist (uniformCheckerboard D) 0 = 1 - 1 / (D : ℝ) := by
  have : Nonempty (CheckerboardState D) := nonempty_checkerboardState h
  rw [Matrix.maxTvDist_eq_sup']
  simp_rw [tvDistVec_rareRefreshMatrix_pow_zero h θ]
  exact sup'_const univ_nonempty (1 - 1 / (D : ℝ))

theorem maxTvDist_eq_mixingDist {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxTvDist π t = mixingDist P π t := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.maxTvDist_eq_sup']
    exact sup'_le _ _ fun x _ ↦ tvDistVec_pow_le_mixingDist P π t x
  · rw [mixingDist_le_iff (Matrix.maxTvDist_nonneg P π t)]
    intro x
    rw [Matrix.maxTvDist_eq_sup']
    exact le_sup' (f := fun y : S ↦ tvDistVec ((P ^ t) y) π) (mem_univ x)

theorem rrB_le_betaMixingCoeff {R D : ℕ} (h : Assumption1 R D) (θ : BlockIdx D → ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    rrB R D t ≤ betaMixingCoeff (rareRefreshMatrix R D θ) (uniformCheckerboard D) t := by
  rw [lem_common_average_mixing_coefficient h θ ht]
  have hnonneg : 0 ≤ (4 / (D : ℝ) ^ 2) * ∑ e : BlockIdx D, rrHinge R t (θ e) :=
    mul_nonneg (by positivity) (sum_nonneg fun e _ ↦ rrHinge_nonneg R t (θ e))
  linarith

theorem betaMixingCoeff_le_rrB_add_quarter_rrW {R D : ℕ} (h : Assumption1 R D)
    {θ : BlockIdx D → ℝ} (hθ : ∀ e, |θ e| ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    betaMixingCoeff (rareRefreshMatrix R D θ) (uniformCheckerboard D) t ≤
      rrB R D t + rrW R t / 4 := by
  rw [lem_common_average_mixing_coefficient h θ ht]
  have hhinge_le : ∑ e : BlockIdx D, rrHinge R t (θ e) ≤
      ((Fintype.card (BlockIdx D) : ℕ) : ℝ) * rrW R t := by
    calc ∑ e : BlockIdx D, rrHinge R t (θ e)
        ≤ ∑ _ : BlockIdx D, rrW R t :=
          sum_le_sum fun e _ ↦ rrHinge_le_rrW (rrW_nonneg h t) (rrP_nonneg h t) (hθ e)
      _ = ((Fintype.card (BlockIdx D) : ℕ) : ℝ) * rrW R t := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  rw [card_blockIdx h.eight_dvd_D] at hhinge_le
  have hcast : ((D ^ 2 / 16 : ℕ) : ℝ) = (D : ℝ) ^ 2 / 16 := by
    rw [Nat.cast_div (sixteen_dvd_sq h.four_dvd_D) (by norm_num)]
    push_cast
    rfl
  rw [hcast] at hhinge_le
  have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
  have hterm : (4 / (D : ℝ) ^ 2) * ∑ e : BlockIdx D, rrHinge R t (θ e) ≤ rrW R t / 4 := by
    calc (4 / (D : ℝ) ^ 2) * ∑ e : BlockIdx D, rrHinge R t (θ e)
        ≤ (4 / (D : ℝ) ^ 2) * (((D : ℝ) ^ 2 / 16) * rrW R t) := by gcongr
      _ = rrW R t / 4 := by
          field_simp
          ring
  linarith

theorem rrB_le_maxTvDist {R D : ℕ} (h : Assumption1 R D) (θ : BlockIdx D → ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    rrB R D t ≤ (rareRefreshMatrix R D θ).maxTvDist (uniformCheckerboard D) t := by
  have : Nonempty (CheckerboardState D) := nonempty_checkerboardState h
  have := neZero_div_four_of_assumption1 h
  rw [Matrix.maxTvDist_eq_sup']
  let x₀ : CheckerboardState D := (1, (0, 0))
  have htv := tvDistVec_rareRefreshMatrix_pow_right h θ ht (0, 0)
  rw [← htv]
  exact le_sup' (f := fun x : CheckerboardState D ↦
    tvDistVec (((rareRefreshMatrix R D θ) ^ t) x) (uniformCheckerboard D)) (mem_univ x₀)

theorem maxTvDist_le_rrB_add_half_rrW {R D : ℕ} (h : Assumption1 R D)
    {θ : BlockIdx D → ℝ} (hθ : ∀ e, |θ e| ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    (rareRefreshMatrix R D θ).maxTvDist (uniformCheckerboard D) t ≤ rrB R D t + rrW R t / 2 := by
  have : Nonempty (CheckerboardState D) := nonempty_checkerboardState h
  rw [Matrix.maxTvDist_eq_sup']
  refine sup'_le _ _ fun x _ ↦ ?_
  rcases x with ⟨rx, ⟨a, α⟩⟩
  rcases fin_two_cases rx with rfl | rfl
  · rw [tvDistVec_rareRefreshMatrix_pow_left h θ ht a α]
    have hsum_le : ∑ b : Fin (D / 4), rrHinge R t (θ (a, b)) ≤ ((D / 4 : ℕ) : ℝ) * rrW R t := by
      calc ∑ b : Fin (D / 4), rrHinge R t (θ (a, b))
          ≤ ∑ _ : Fin (D / 4), rrW R t :=
            sum_le_sum fun b _ ↦ rrHinge_le_rrW (rrW_nonneg h t) (rrP_nonneg h t) (hθ (a, b))
        _ = ((D / 4 : ℕ) : ℝ) * rrW R t := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_four_cast h.four_dvd_D] at hsum_le
    have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
    have hterm : (2 / (D : ℝ)) * ∑ b : Fin (D / 4), rrHinge R t (θ (a, b)) ≤ rrW R t / 2 := by
      calc (2 / (D : ℝ)) * ∑ b : Fin (D / 4), rrHinge R t (θ (a, b))
          ≤ (2 / (D : ℝ)) * (((D : ℝ) / 4) * rrW R t) := by gcongr
        _ = rrW R t / 2 := by
            field_simp
            ring
    linarith
  · rw [tvDistVec_rareRefreshMatrix_pow_right h θ ht (a, α)]
    linarith [rrW_nonneg h t]

theorem rrB_le_mixingDist {R D : ℕ} (h : Assumption1 R D) (θ : BlockIdx D → ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    rrB R D t ≤ mixingDist (rareRefreshMatrix R D θ) (uniformCheckerboard D) t := by
  have : Nonempty (CheckerboardState D) := nonempty_checkerboardState h
  rw [← maxTvDist_eq_mixingDist]
  exact rrB_le_maxTvDist h θ ht

theorem mixingDist_le_rrB_add_half_rrW {R D : ℕ} (h : Assumption1 R D)
    {θ : BlockIdx D → ℝ} (hθ : ∀ e, |θ e| ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    mixingDist (rareRefreshMatrix R D θ) (uniformCheckerboard D) t ≤ rrB R D t + rrW R t / 2 := by
  have : Nonempty (CheckerboardState D) := nonempty_checkerboardState h
  rw [← maxTvDist_eq_mixingDist]
  exact maxTvDist_le_rrB_add_half_rrW h hθ ht

end ProfileFormula

/-! ### 5. `lem_checkerboard_mixing_scales`, target scale, and effective-support scale -/

section MixingScales

theorem half_R_lt_mixingTime_rareRefreshMatrix {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) :
    R / 2 < (rareRefreshMatrix R D θ).mixingTime (uniformCheckerboard D) (1 / 4) := by
  set P := rareRefreshMatrix R D θ
  set π := uniformCheckerboard D
  have hP := isStochasticMatrix_rareRefreshMatrix h hθ
  have hPrim := isPrimitive_rareRefreshMatrix h hθ
  have hπ := isStationaryMeasure_rareRefreshMatrix h θ
  have hπ_prob := isProbDist_uniformCheckerboard_of_assumption1 h
  have hs_nat : 1 ≤ R / 2 := by
    have := h.hundred_le_R
    omega
  have hlo : 1 / 4 < P.maxTvDist π (R / 2) :=
    lt_of_lt_of_le (rrB_half_R_gt_quarter h) (rrB_le_maxTvDist h θ hs_nat)
  have hmix : P.maxTvDist π (P.mixingTime π (1 / 4)) ≤ 1 / 4 :=
    hPrim.maxTvDist_mixingTime_le hP hπ hπ_prob (by norm_num)
  by_contra! hle
  have hant : P.maxTvDist π (R / 2) ≤ P.maxTvDist π (P.mixingTime π (1 / 4)) :=
    Matrix.maxTvDist_antitone hP hπ hle
  linarith

theorem mixingTime_rareRefreshMatrix_le_four_R {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) :
    (rareRefreshMatrix R D θ).mixingTime (uniformCheckerboard D) (1 / 4) ≤ 4 * R := by
  have hs_nat : 1 ≤ 4 * R := by
    have := h.pos_R
    omega
  have hhi : (rareRefreshMatrix R D θ).maxTvDist (uniformCheckerboard D) (4 * R) ≤ 1 / 4 :=
    ((maxTvDist_le_rrB_add_half_rrW h (fun e ↦ (hθ e).le) hs_nat).trans_lt
      (rrB_add_half_rrW_four_R_lt_quarter h)).le
  exact Matrix.mixingTime_le_of_le hhi

theorem averageMixingTime_rareRefreshMatrix_le_five_mul_mixingTime {R D : ℕ}
    {θ : BlockIdx D → ℝ} (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) :
    averageMixingTime (rareRefreshMatrix R D θ) (uniformCheckerboard D) (1 / 20) ≤
      5 * (rareRefreshMatrix R D θ).mixingTime (uniformCheckerboard D) (1 / 4) := by
  have : Nonempty (CheckerboardState D) := nonempty_checkerboardState h
  set P := rareRefreshMatrix R D θ
  set π := uniformCheckerboard D
  set t₁ := P.mixingTime π (1 / 4)
  have hP := isStochasticMatrix_rareRefreshMatrix h hθ
  have hPrim := isPrimitive_rareRefreshMatrix h hθ
  have hπ := isStationaryMeasure_rareRefreshMatrix h θ
  have hπ_prob := isProbDist_uniformCheckerboard_of_assumption1 h
  have htmix : mixingDist P π t₁ ≤ 1 / 4 := by
    rw [← maxTvDist_eq_mixingDist]
    exact hPrim.maxTvDist_mixingTime_le hP hπ hπ_prob (by norm_num)
  have hpair1 : pairwiseMixingDist P t₁ ≤ 1 / 2 :=
    (pairwiseMixingDist_le_two_mul_mixingDist P π t₁).trans (by linarith)
  have hpair5 : pairwiseMixingDist P (5 * t₁) ≤ (1 / 2 : ℝ) ^ 5 := by
    refine (pairwiseMixingDist_mul_le_pow hP.nonneg hP.row_sum 5 t₁).trans ?_
    exact pow_le_pow_left₀ (pairwiseMixingDist_nonneg P t₁) hpair1 5
  have hstat : ∀ v, ∑ u, π u * P u v = π v :=
    fun v ↦ congr_fun ((isStationaryMeasure_iff P π).mp hπ) v
  have hbeta5 : betaMixingCoeff P π (5 * t₁) ≤ 1 / 20 := by
    calc betaMixingCoeff P π (5 * t₁)
        ≤ mixingDist P π (5 * t₁) := betaMixingCoeff_le_mixingDist P hπ_prob (5 * t₁)
      _ ≤ pairwiseMixingDist P (5 * t₁) :=
          mixingDist_le_pairwiseMixingDist hπ_prob.nonneg hπ_prob.sum_eq_one hstat (5 * t₁)
      _ ≤ (1 / 2 : ℝ) ^ 5 := hpair5
      _ ≤ 1 / 20 := by norm_num
  exact averageMixingTime_le_of_le hbeta5

/-- Generic target average-mixing-time scale (`eq:rr-theorem-target-scale`):
$2R < t_{\mathrm{mix}, P_\theta}^\sharp(\xi_0) \le 10R$. -/
theorem eq_rr_theorem_target_scale {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) :
    2 * R < averageMixingTime (rareRefreshMatrix R D θ) (uniformCheckerboard D) xiZero ∧
    averageMixingTime (rareRefreshMatrix R D θ) (uniformCheckerboard D) xiZero ≤ 10 * R := by
  set P := rareRefreshMatrix R D θ
  set π := uniformCheckerboard D
  have hP := isStochasticMatrix_rareRefreshMatrix h hθ
  have hUE := isUniformlyErgodicMatrix_rareRefreshMatrix h hθ
  have hπ := isStationaryMeasure_rareRefreshMatrix h θ
  have hπ_prob := isProbDist_uniformCheckerboard_of_assumption1 h
  have h2R : 1 ≤ 2 * R := by
    have := h.pos_R
    omega
  have h10R : 1 ≤ 10 * R := by
    have := h.pos_R
    omega
  refine ⟨?_, ?_⟩
  · have hlo : xiZero < betaMixingCoeff P π (2 * R) :=
      lt_of_lt_of_le (rrB_two_R_gt_xiZero h) (rrB_le_betaMixingCoeff h θ h2R)
    have hreach : betaMixingCoeff P π (averageMixingTime P π xiZero) ≤ xiZero :=
      betaMixingCoeff_averageMixingTime_le
        (hUE.exists_betaMixingCoeff_le hπ hπ_prob xiZero_pos)
    by_contra! hle
    have hant : betaMixingCoeff P π (2 * R) ≤
        betaMixingCoeff P π (averageMixingTime P π xiZero) :=
      betaMixingCoeff_antitone hP hπ_prob.nonneg hπ hle
    linarith
  · have hhi : betaMixingCoeff P π (10 * R) ≤ xiZero :=
      ((betaMixingCoeff_le_rrB_add_quarter_rrW h (fun e ↦ (hθ e).le) h10R).trans_lt
        (rrB_add_quarter_rrW_ten_R_lt_xiZero h)).le
    exact averageMixingTime_le_of_le hhi

/-- Lemma 4.2.3 (`lem:checkerboard-mixing-scales`):
$\frac{R}{2} < t_{\mathrm{mix}, P_\theta} \le 4R < 2 t_{\mathrm{mix}, P_\theta}^\sharp(1/20)
\le 10 t_{\mathrm{mix}, P_\theta}$. -/
theorem lem_checkerboard_mixing_scales {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) :
    (R : ℝ) / 2 < ((rareRefreshMatrix R D θ).mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) ∧
    (rareRefreshMatrix R D θ).mixingTime (uniformCheckerboard D) (1 / 4) ≤ 4 * R ∧
    4 * R < 2 * averageMixingTime (rareRefreshMatrix R D θ) (uniformCheckerboard D) (1 / 20) ∧
    2 * averageMixingTime (rareRefreshMatrix R D θ) (uniformCheckerboard D) (1 / 20) ≤
      10 * (rareRefreshMatrix R D θ).mixingTime (uniformCheckerboard D) (1 / 4) := by
  have hlt_nat := half_R_lt_mixingTime_rareRefreshMatrix h hθ
  have hcast : ((R / 2 : ℕ) : ℝ) = (R : ℝ) / 2 := by
    rw [Nat.cast_div h.two_dvd_R (by norm_num)]
    push_cast
    rfl
  have hlt_real : (R : ℝ) / 2 <
      ((rareRefreshMatrix R D θ).mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) := by
    rw [← hcast]
    exact_mod_cast hlt_nat
  have htarget := (eq_rr_theorem_target_scale h hθ).1
  rw [xiZero_def] at htarget
  refine ⟨hlt_real, mixingTime_rareRefreshMatrix_le_four_R h hθ, by omega, ?_⟩
  have h5 := averageMixingTime_rareRefreshMatrix_le_five_mul_mixingTime h hθ
  omega

/-- Positivity of
`averageMixingTime (rareRefreshMatrix R D θ) (uniformCheckerboard D) (xiZero * (1 - ε))`
for `0 ≤ ε < 1`. -/
theorem one_le_averageMixingTime_rareRefreshMatrix {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 ≤ averageMixingTime (rareRefreshMatrix R D θ) (uniformCheckerboard D)
      (xiZero * (1 - ε)) := by
  set P := rareRefreshMatrix R D θ
  set π := uniformCheckerboard D
  have hUE := isUniformlyErgodicMatrix_rareRefreshMatrix h hθ
  have hπ := isStationaryMeasure_rareRefreshMatrix h θ
  have hπ_prob := isProbDist_uniformCheckerboard_of_assumption1 h
  have hthresh_pos : 0 < xiZero * (1 - ε) := mul_pos xiZero_pos (sub_pos.mpr hε1)
  have hreach := betaMixingCoeff_averageMixingTime_le
    (hUE.exists_betaMixingCoeff_le hπ hπ_prob hthresh_pos)
  have h0 : xiZero * (1 - ε) < betaMixingCoeff P π 0 := by
    rw [betaMixingCoeff_rareRefreshMatrix_zero h θ, xiZero_def]
    have hD : (64 : ℝ) ≤ D := h.D_ge_sixtyFour_real
    have hinvD : 1 / (D : ℝ) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ h.D_pos_real (by norm_num)]
      linarith
    have hxi_le : (1 / 20 : ℝ) * (1 - ε) ≤ 1 / 20 := by nlinarith
    linarith
  by_contra! hlt
  have hzero : averageMixingTime P π (xiZero * (1 - ε)) = 0 := by omega
  rw [hzero] at hreach
  linarith

/-- General Cauchy–Schwarz upper bound: for any row-stochastic matrix $P$ and probability
distribution $\pi$, $\mathcal{J}_\infty^{(s)}(P) \le |S|^2$. -/
theorem lagEffectiveSupport_le_card_sq {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsProbDist π) (s : ℕ) :
    lagEffectiveSupport P π s ≤ (Fintype.card S : ℝ) ^ 2 := by
  rw [lagEffectiveSupport_def]
  have hQ_nonneg (p : S × S) : 0 ≤ stationaryPairLaw P π s p.1 p.2 :=
    stationaryPairLaw_nonneg hP hπ.nonneg s p.1 p.2
  have hQ_sum : ∑ p : S × S, stationaryPairLaw P π s p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [stationaryPairLaw_apply, ← mul_sum, (hP.pow s).row_sum, mul_one, hπ.sum_eq_one]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (S × S))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ Real.sqrt (stationaryPairLaw P π s p.1 p.2))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one,
    ← sq] at hcs
  push_cast at hcs
  have hsq : ∑ p : S × S, (Real.sqrt (stationaryPairLaw P π s p.1 p.2)) ^ 2 = 1 := by
    refine (sum_congr rfl fun p _ ↦ Real.sq_sqrt (hQ_nonneg p)).trans hQ_sum
  rw [hsq, mul_one] at hcs
  exact hcs

/-- Generic effective-support envelope scale (`eq:rr-theorem-J-scale`):
$D^2 (1 - \xi_0(1-\varepsilon))^2 \le \mathcal{J}_{\infty,\mathrm{env}}(P_\theta) \le D^2$. -/
theorem eq_rr_theorem_J_scale {R D : ℕ} {θ : BlockIdx D → ℝ}
    (h : Assumption1 R D) (hθ : ∀ e, |θ e| < 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (D : ℝ) ^ 2 * (1 - xiZero * (1 - ε)) ^ 2 ≤
      effectiveSupportEnvelope (rareRefreshMatrix R D θ) (uniformCheckerboard D) xiZero ε ∧
    effectiveSupportEnvelope (rareRefreshMatrix R D θ) (uniformCheckerboard D) xiZero ε ≤
      (D : ℝ) ^ 2 := by
  let P := rareRefreshMatrix R D θ
  let π := uniformCheckerboard D
  have hP : IsStochasticMatrix P := isStochasticMatrix_rareRefreshMatrix h hθ
  have hUE : isUniformlyErgodicMatrix P := isUniformlyErgodicMatrix_rareRefreshMatrix h hθ
  have hπ : IsStationaryMeasure P π := isStationaryMeasure_rareRefreshMatrix h θ
  have hπ_prob : IsProbDist π := isProbDist_uniformCheckerboard_of_assumption1 h
  let T := averageMixingTime P π (xiZero * (1 - ε))
  have hT1 : 1 ≤ T := one_le_averageMixingTime_rareRefreshMatrix h hθ hε0 hε1
  have hthresh_pos : 0 < xiZero * (1 - ε) := mul_pos xiZero_pos (sub_pos.mpr hε1)
  have hbetaT : betaMixingCoeff P π T ≤ xiZero * (1 - ε) :=
    betaMixingCoeff_averageMixingTime_le (hUE.exists_betaMixingCoeff_le hπ hπ_prob hthresh_pos)
  refine ⟨?_, ?_⟩
  · let Q : CheckerboardState D × CheckerboardState D → ℝ :=
      fun p ↦ stationaryPairLaw P π T p.1 p.2
    let U : CheckerboardState D × CheckerboardState D → ℝ :=
      fun p ↦ π p.1 * π p.2
    have hrow_sum : ∀ x, ∑ y, (P ^ T) x y = 1 := (hP.pow T).row_sum
    have hpi_sum : ∑ x, π x = 1 := hπ_prob.sum_eq_one
    have hQ_sum : ∑ p : CheckerboardState D × CheckerboardState D, Q p = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Q, stationaryPairLaw_apply, ← mul_sum, hrow_sum, mul_one, hpi_sum]
    have hU_sum : ∑ p : CheckerboardState D × CheckerboardState D, U p = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [U, ← mul_sum, hpi_sum, mul_one]
      exact hpi_sum
    have htv_eq : tvDistVec Q U = betaMixingCoeff P π T := by
      rw [tvDistVec_apply, betaMixingCoeff_def, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [tvDistVec_apply]
      have hpt (y : CheckerboardState D) :
          |Q (x, y) - U (x, y)| = π x * |(P ^ T) x y - π y| := by
        dsimp only [Q, U]
        rw [stationaryPairLaw_apply, ← mul_sub, abs_mul, abs_of_nonneg (hπ_prob.nonneg x)]
      simp_rw [hpt, ← mul_sum]
      ring
    have hmin_le (p : CheckerboardState D × CheckerboardState D) :
        min (Q p) (U p) ≤ Real.sqrt (Q p) / (D : ℝ) := by
      have hQp : 0 ≤ Q p := stationaryPairLaw_nonneg hP hπ_prob.nonneg T p.1 p.2
      have hDpos : (0 : ℝ) < D := h.D_pos_real
      have hUp : U p = 1 / (D : ℝ) ^ 2 := by
        dsimp only [U, π]
        simp only [uniformCheckerboard_apply]
        ring
      have hsq_le : (min (Q p) (U p)) ^ 2 ≤ (Real.sqrt (Q p) / (D : ℝ)) ^ 2 := by
        have hmin0 : 0 ≤ min (Q p) (U p) := le_min hQp (by rw [hUp]; positivity)
        calc (min (Q p) (U p)) ^ 2
            = min (Q p) (U p) * min (Q p) (U p) := sq _
          _ ≤ Q p * U p := mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin0 hQp
          _ = Q p / (D : ℝ) ^ 2 := by rw [hUp]; ring
          _ = (Real.sqrt (Q p) / (D : ℝ)) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hQp]
      have hsqrt_nonneg : 0 ≤ Real.sqrt (Q p) / (D : ℝ) := by positivity
      nlinarith [sq_nonneg (min (Q p) (U p) - Real.sqrt (Q p) / (D : ℝ))]
    have hsum_sqrt : 1 - betaMixingCoeff P π T ≤
        (1 / (D : ℝ)) * ∑ p : CheckerboardState D × CheckerboardState D, Real.sqrt (Q p) := by
      rw [← htv_eq, tvDistVec_eq_one_sub_sum_min hQ_sum hU_sum]
      calc 1 - (1 - ∑ p : CheckerboardState D × CheckerboardState D, min (Q p) (U p))
          = ∑ p : CheckerboardState D × CheckerboardState D, min (Q p) (U p) := by ring
        _ ≤ ∑ p : CheckerboardState D × CheckerboardState D, Real.sqrt (Q p) / (D : ℝ) :=
            sum_le_sum fun p _ ↦ hmin_le p
        _ = (1 / (D : ℝ)) * ∑ p : CheckerboardState D × CheckerboardState D, Real.sqrt (Q p) := by
            rw [mul_sum]
            refine sum_congr rfl fun p _ ↦ by ring
    have hDpos : (0 : ℝ) < D := h.D_pos_real
    have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
    have hDmul : (D : ℝ) * (1 - xiZero * (1 - ε)) ≤
        ∑ p : CheckerboardState D × CheckerboardState D, Real.sqrt (Q p) := by
      have h1 : (1 - xiZero * (1 - ε)) ≤ 1 - betaMixingCoeff P π T := by linarith
      calc (D : ℝ) * (1 - xiZero * (1 - ε))
          ≤ (D : ℝ) * (1 - betaMixingCoeff P π T) := by gcongr
        _ ≤ (D : ℝ) * ((1 / (D : ℝ)) * ∑ p, Real.sqrt (Q p)) := by gcongr
        _ = ∑ p, Real.sqrt (Q p) := by field_simp
    have hnonneg_lhs : 0 ≤ (D : ℝ) * (1 - xiZero * (1 - ε)) := by
      have hxi1 : xiZero * (1 - ε) ≤ 1 := by
        rw [xiZero_def]
        nlinarith
      exact mul_nonneg hDpos.le (sub_nonneg.mpr hxi1)
    have hsq_bound : (D : ℝ) ^ 2 * (1 - xiZero * (1 - ε)) ^ 2 ≤ lagEffectiveSupport P π T := by
      rw [lagEffectiveSupport_def]
      calc (D : ℝ) ^ 2 * (1 - xiZero * (1 - ε)) ^ 2
          = ((D : ℝ) * (1 - xiZero * (1 - ε))) ^ 2 := by ring
        _ ≤ (∑ p : CheckerboardState D × CheckerboardState D, Real.sqrt (Q p)) ^ 2 :=
            pow_le_pow_left₀ hnonneg_lhs hDmul 2
    exact hsq_bound.trans
      (lagEffectiveSupport_le_effectiveSupportEnvelope P π xiZero ε hT1 le_rfl)
  · rw [effectiveSupportEnvelope_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro r (rfl | ⟨s, _, _, rfl⟩)
    · positivity
    · calc lagEffectiveSupport P π s
          ≤ (Fintype.card (CheckerboardState D) : ℝ) ^ 2 :=
            lagEffectiveSupport_le_card_sq hP hπ_prob s
        _ = (D : ℝ) ^ 2 := by rw [card_checkerboardState h.four_dvd_D]

end MixingScales

end Papers.arxiv_2610_10860
