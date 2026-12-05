module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Gogikar, "Adaptive Runge-Kutta
   Step Control Buys Training Loss, Not Generalization: An Honest Compute-Matched Study of
   RK-Adam Optimizers", arXiv:2607.14516 (v1), https://arxiv.org/abs/2607.14516. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14516.ControllerSaturation

/-!
# Infinite-Horizon Concrete Saturation Witness (`∀ t : ℕ`)

Formalization of an infinite-horizon (`∀ t : ℕ`) concrete intended-domain saturation witness for
`rk3AdamRollout` on `Fin 2 → ℝ` at the paper's actual relative tolerances `ρ₁ = 0.01` and
`ρ₂ = 0.1`, from Section 5 of Akhilesh Gogikar, *"Adaptive Runge-Kutta
Step Control Buys Training Loss, Not Generalization: An Honest Compute-Matched Study of RK-Adam
Optimizers"* (`arXiv:2607.14516v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_14516.exists_fin2_rk3Adam_allSteps_saturated`: concrete `∀ t : ℕ`
  intended-domain witness on `Fin 2 → ℝ` where `0 < err_t ≤ saturationThreshold` holds at every
  step `t : ℕ`, `rk3AdamRollout` is identical for `ρ₁ = 0.01` and `ρ₂ = 0.1`, and `h_t = hmax`
  for all `t ≥ 1`.

## Source correspondence

- `main.tex` (`arXiv:2607.14516v1`):
  - Section 5, Proposition 1:
    `exists_fin2_rk3Adam_allSteps_saturated`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_14516

open NumericalAnalysis Optimization

/-! ### Infinite-Horizon (`∀ t : ℕ`) Concrete Saturation Witness on `Fin 2 → ℝ` -/

private lemma grad1D_bounds {x : ℝ} (hx : x ≤ -100) :
    (201 / 101 : ℝ) ≤ 2 - 1 / (1 + |x|) ∧ 2 - 1 / (1 + |x|) < 2 := by
  rw [abs_of_nonpos (by linarith)]
  have h1 : 0 < (1 : ℝ) / (1 + -x) := div_pos one_pos (by linarith)
  have h2 : (1 : ℝ) / (1 + -x) ≤ 1 / 101 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma grad1D_sub_of_le_zero {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    (2 - 1 / (1 + |x|)) - (2 - 1 / (1 + |y|)) = (y - x) / ((1 - x) * (1 - y)) := by
  rw [abs_of_nonpos hx, abs_of_nonpos hy]
  have h : (2 : ℝ) - 1 / (1 + -x) - (2 - 1 / (1 + -y)) = 1 / (1 + -y) - 1 / (1 + -x) := by ring
  rw [h, div_sub_div _ _ (by linarith) (by linarith)]
  ring

private lemma fin2_scalar_g2_lt_g3 (x h k₁ x₂ k₂ x₃ k₃ k₄ g₂ g₃ : ℝ)
    (hh_pos : 0 < h) (hx : x ≤ -100) (hx₂ : x₂ ≤ -100) (hx₃ : x₃ ≤ -100)
    (hk₁_lo : (201 / 101 : ℝ) ≤ k₁) (hk₂_lo : (201 / 101 : ℝ) ≤ k₂) (hk₂_hi : k₂ < 2)
    (hk₄₃ : k₄ < k₃) (hk₁_eq : k₁ = 2 - 1 / (1 + |x|)) (hk₂_eq : k₂ = 2 - 1 / (1 + |x₂|))
    (hk₃_eq : k₃ = 2 - 1 / (1 + |x₃|)) (hx₂_eq : x₂ = x - (1 / 2 * h) * k₁)
    (hx₃_eq : x₃ = x - (3 / 4 * h) * k₂)
    (hg₃_eq : g₃ = (2 / 9 : ℝ) * k₁ + (1 / 3 : ℝ) * k₂ + (4 / 9 : ℝ) * k₃)
    (hg₂_eq : g₂ = (7 / 24 : ℝ) * k₁ + (1 / 4 : ℝ) * k₂ + (1 / 3 : ℝ) * k₃ + (1 / 8 : ℝ) * k₄) :
    g₂ < g₃ := by
  have hk12_eq := grad1D_sub_of_le_zero (by linarith : x₂ ≤ 0) (by linarith : x ≤ 0)
  have hk23_eq := grad1D_sub_of_le_zero (by linarith : x₃ ≤ 0) (by linarith : x₂ ≤ 0)
  rw [← hk₁_eq, ← hk₂_eq] at hk12_eq
  rw [← hk₂_eq, ← hk₃_eq] at hk23_eq
  have hx13 : 1 - x < 1 - x₃ := by
    have : 0 < (3 / 4 * h) * k₂ := mul_pos (by linarith) (by linarith)
    linarith
  have h5_ge : h * (1005 / 202 : ℝ) ≤ 5 * (x - x₂) := by
    have h12 : 5 * (x - x₂) = h * (5 * ((1 / 2 : ℝ) * k₁)) := by rw [hx₂_eq]; ring
    rw [h12]
    exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
  have h23_le : x₂ - x₃ ≤ h * (102 / 202 : ℝ) := by
    have h23 : x₂ - x₃ = h * ((3 / 4 : ℝ) * k₂ - (1 / 2 : ℝ) * k₁) := by
      rw [hx₂_eq, hx₃_eq]; ring
    rw [h23]
    exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
  have h1 : (x₂ - x₃) * (1 - x) ≤ (h * (102 / 202 : ℝ)) * (1 - x) :=
    mul_le_mul_of_nonneg_right h23_le (by linarith)
  have h2 : (h * (102 / 202 : ℝ)) * (1 - x) < (h * (1005 / 202 : ℝ)) * (1 - x) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by norm_num) hh_pos) (by linarith)
  have h3 : (h * (1005 / 202 : ℝ)) * (1 - x) ≤ 5 * (x - x₂) * (1 - x) :=
    mul_le_mul_of_nonneg_right h5_ge (by linarith)
  have h4 : 5 * (x - x₂) * (1 - x) < 5 * (x - x₂) * (1 - x₃) :=
    mul_lt_mul_of_pos_left hx13 (lt_of_lt_of_le (mul_pos hh_pos (by norm_num)) h5_ge)
  have hnum_pos : (x₂ - x₃) * (1 - x) < 5 * (x - x₂) * (1 - x₃) :=
    lt_of_le_of_lt h1 (lt_trans h2 (lt_of_le_of_lt h3 h4))
  have hden_pos : 0 < (1 - x) * (1 - x₂) * (1 - x₃) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h5 : k₃ - k₂ < 5 * (k₂ - k₁) := by
    rw [← sub_pos]
    have hcomb : 5 * (k₂ - k₁) - (k₃ - k₂) =
        (5 * (x - x₂) * (1 - x₃) - (x₂ - x₃) * (1 - x)) /
          ((1 - x) * (1 - x₂) * (1 - x₃)) := by
      rw [hk12_eq, hk23_eq, mul_div_assoc', div_sub_div _ _
        (mul_ne_zero (by linarith) (by linarith)) (mul_ne_zero (by linarith) (by linarith)),
        div_eq_div_iff
          (mul_ne_zero (mul_ne_zero (by linarith) (by linarith))
            (mul_ne_zero (by linarith) (by linarith)))
          hden_pos.ne']
      ring
    rw [hcomb]
    exact div_pos (by linarith) hden_pos
  linarith

private lemma fin2_scalar_step_aux (x m v h : ℝ) (step : ℕ)
    (k₁ x₂ k₂ x₃ k₃ g₃ m' v' mHat vHat u x' k₄ g₂ : ℝ)
    (hh_pos : 0 < h) (hx : x ≤ -100) (hm0 : 0 ≤ m)
    (hm1 : m ≤ (1 - (9 / 10 : ℝ) ^ step) * 2)
    (hv0 : (1 - (999 / 1000 : ℝ) ^ step) * (201 / 101 : ℝ) ^ 2 ≤ v)
    (hk₁_eq : k₁ = 2 - 1 / (1 + |x|)) (hx₂_eq : x₂ = x - (1 / 2 * h) * k₁)
    (hk₂_eq : k₂ = 2 - 1 / (1 + |x₂|)) (hx₃_eq : x₃ = x - (3 / 4 * h) * k₂)
    (hk₃_eq : k₃ = 2 - 1 / (1 + |x₃|))
    (hg₃_eq : g₃ = (2 / 9 : ℝ) * k₁ + (1 / 3 : ℝ) * k₂ + (4 / 9 : ℝ) * k₃)
    (hm'_eq : m' = (9 / 10 : ℝ) * m + (1 - 9 / 10 : ℝ) * g₃)
    (hv'_eq : v' = (999 / 1000 : ℝ) * v + (1 - 999 / 1000 : ℝ) * g₃ ^ 2)
    (hmHat_eq : mHat = m' / (1 - (9 / 10 : ℝ) ^ (step + 1)))
    (hvHat_eq : vHat = v' / (1 - (999 / 1000 : ℝ) ^ (step + 1)))
    (hu_eq : u = mHat / (Real.sqrt vHat + 1 / 100000000))
    (hx'_eq : x' = x - h * u) (hk₄_eq : k₄ = 2 - 1 / (1 + |x'|))
    (hg₂_eq : g₂ = (7 / 24 : ℝ) * k₁ + (1 / 4 : ℝ) * k₂ + (1 / 3 : ℝ) * k₃ + (1 / 8 : ℝ) * k₄) :
    (201 / 101 : ℝ) ≤ g₃ ∧ g₃ < 2 ∧ (201 / 101 : ℝ) ≤ g₂ ∧ g₂ < 2 ∧ g₂ < g₃ ∧
      x' ≤ -100 ∧ 0 ≤ m' ∧ m' ≤ (1 - (9 / 10 : ℝ) ^ (step + 1)) * 2 ∧
      (1 - (999 / 1000 : ℝ) ^ (step + 1)) * (201 / 101 : ℝ) ^ 2 ≤ v' := by
  obtain ⟨hk₁_lo, hk₁_hi⟩ := hk₁_eq ▸ grad1D_bounds hx
  have hx₂_lt : x₂ < x := by
    have : 0 < (1 / 2 * h) * k₁ := mul_pos (by linarith) (by linarith)
    linarith
  have hx₂ : x₂ ≤ -100 := by linarith
  obtain ⟨hk₂_lo, hk₂_hi⟩ := hk₂_eq ▸ grad1D_bounds hx₂
  have hk₁₂ : k₁ < k₂ := by
    have hsub := grad1D_sub_of_le_zero (by linarith : x₂ ≤ 0) (by linarith : x ≤ 0)
    rw [← hk₁_eq, ← hk₂_eq] at hsub
    have hpos : 0 < (x - x₂) / ((1 - x₂) * (1 - x)) :=
      div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    linarith
  have hx₃_lt : x₃ < x₂ := by
    have : 0 < h * ((3 / 4 : ℝ) * k₂ - (1 / 2 : ℝ) * k₁) := mul_pos hh_pos (by linarith)
    linarith
  have hx₃ : x₃ ≤ -100 := by linarith
  obtain ⟨hk₃_lo, hk₃_hi⟩ := hk₃_eq ▸ grad1D_bounds hx₃
  have hg₃_lo : (201 / 101 : ℝ) ≤ g₃ := by linarith
  have hg₃_hi : g₃ < 2 := by linarith
  have hm'_lo : 0 ≤ m' := by linarith
  have hm'_hi : m' ≤ (1 - (9 / 10 : ℝ) ^ (step + 1)) * 2 := by
    have hpow : (9 / 10 : ℝ) ^ (step + 1) = (9 / 10 : ℝ) * (9 / 10 : ℝ) ^ step := by ring
    linarith
  have hv'_lo : (1 - (999 / 1000 : ℝ) ^ (step + 1)) * (201 / 101 : ℝ) ^ 2 ≤ v' := by
    have hsq : (201 / 101 : ℝ) ^ 2 ≤ g₃ ^ 2 := by gcongr
    have hpow : (999 / 1000 : ℝ) ^ (step + 1) =
        (999 / 1000 : ℝ) * (999 / 1000 : ℝ) ^ step := by ring
    linarith
  have hden1 : 0 < 1 - (9 / 10 : ℝ) ^ (step + 1) :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _))
  have hden2 : 0 < 1 - (999 / 1000 : ℝ) ^ (step + 1) :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _))
  have hmHat_lo : 0 ≤ mHat := by rw [hmHat_eq]; exact div_nonneg hm'_lo hden1.le
  have hmHat_hi : mHat ≤ 2 := by rw [hmHat_eq, div_le_iff₀ hden1, mul_comm 2]; exact hm'_hi
  have hvHat_lo : (201 / 101 : ℝ) ^ 2 ≤ vHat := by
    rw [hvHat_eq, le_div_iff₀ hden2, mul_comm]; exact hv'_lo
  have hsqrt_lo : (201 / 101 : ℝ) ≤ Real.sqrt vHat := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 201 / 101)]
    exact Real.sqrt_le_sqrt hvHat_lo
  have hu_lo : 0 ≤ u := by rw [hu_eq]; exact div_nonneg hmHat_lo (by linarith)
  have hu_hi : u ≤ 202 / 201 := by
    rw [hu_eq, div_le_iff₀ (by linarith)]
    have hmul : (202 / 201 : ℝ) * (201 / 101 : ℝ) ≤
        (202 / 201 : ℝ) * (Real.sqrt vHat + 1 / 100000000) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have hx' : x' ≤ -100 := by
    have : 0 ≤ h * u := mul_nonneg hh_pos.le hu_lo
    linarith
  have hx₃' : x₃ < x' := by
    have : h * u < h * ((3 / 4 : ℝ) * k₂) := mul_lt_mul_of_pos_left (by linarith) hh_pos
    linarith
  obtain ⟨hk₄_lo, hk₄_hi⟩ := hk₄_eq ▸ grad1D_bounds hx'
  have hk₄₃ : k₄ < k₃ := by
    have hsub := grad1D_sub_of_le_zero (by linarith : x₃ ≤ 0) (by linarith : x' ≤ 0)
    rw [← hk₃_eq, ← hk₄_eq] at hsub
    have hpos : 0 < (x' - x₃) / ((1 - x₃) * (1 - x')) :=
      div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    linarith
  have hdiff_pos : g₂ < g₃ :=
    fin2_scalar_g2_lt_g3 x h k₁ x₂ k₂ x₃ k₃ k₄ g₂ g₃ hh_pos hx hx₂ hx₃ hk₁_lo hk₂_lo hk₂_hi
      hk₄₃ hk₁_eq hk₂_eq hk₃_eq hx₂_eq hx₃_eq hg₃_eq hg₂_eq
  exact ⟨hg₃_lo, hg₃_hi, by linarith, by linarith, hdiff_pos, hx', hm'_lo, hm'_hi, hv'_lo⟩

private lemma fin2_allSteps_step_invariant (st : AdamState (Fin 2)) (h : ℝ)
    (hh_lo : (1 / 1000 : ℝ) ≤ h) (hh_hi : h ≤ 1 / 500)
    (hθ : ∀ i : Fin 2, st.params i ≤ -100)
    (hm_lo : ∀ i : Fin 2, 0 ≤ st.firstMoment i)
    (hm_hi : ∀ i : Fin 2, st.firstMoment i ≤ (1 - (9 / 10 : ℝ) ^ st.step) * 2)
    (hv_lo : ∀ i : Fin 2,
      (1 - (999 / 1000 : ℝ) ^ st.step) * (201 / 101 : ℝ) ^ 2 ≤ st.secondMoment i) :
    let cfg := adamDefaultParams
    let grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ i ↦ 2 - 1 / (1 + |θ i|)
    let next := rk3AdamStep cfg grad (2 * cfg.lr) (1 / 100000) (1 / 100) (st, h)
    0 < rk3AdamNormalizedError cfg grad (1 / 100000) (1 / 100) h st ∧
      rk3AdamNormalizedError cfg grad (1 / 100000) (1 / 100) h st ≤ saturationThreshold ∧
      (∃ i : Fin 2, rk3AdamGrad3 grad h st i ≠ rk3AdamGrad2 cfg grad h st i) ∧
      ((1 / 1000 : ℝ) ≤ next.2 ∧ next.2 ≤ 1 / 500) ∧
      (∀ i : Fin 2, next.1.params i ≤ -100) ∧
      (∀ i : Fin 2, 0 ≤ next.1.firstMoment i) ∧
      (∀ i : Fin 2, next.1.firstMoment i ≤ (1 - (9 / 10 : ℝ) ^ next.1.step) * 2) ∧
      (∀ i : Fin 2,
        (1 - (999 / 1000 : ℝ) ^ next.1.step) * (201 / 101 : ℝ) ^ 2 ≤
          next.1.secondMoment i) := by
  dsimp only
  set cfg := adamDefaultParams
  set grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ i ↦ 2 - 1 / (1 + |θ i|)
  set g₃ := rk3AdamGrad3 grad h st
  set st' := adamStep { cfg with lr := h } st g₃
  set g₂ := rk3AdamGrad2 cfg grad h st
  have hh_pos : 0 < h := lt_of_lt_of_le (by norm_num) hh_lo
  have hcoord : ∀ i : Fin 2,
      (201 / 101 : ℝ) ≤ g₃ i ∧ g₃ i < 2 ∧ (201 / 101 : ℝ) ≤ g₂ i ∧ g₂ i < 2 ∧
      g₂ i < g₃ i ∧ st'.params i ≤ -100 ∧ 0 ≤ st'.firstMoment i ∧
      st'.firstMoment i ≤ (1 - (9 / 10 : ℝ) ^ st'.step) * 2 ∧
      (1 - (999 / 1000 : ℝ) ^ st'.step) * (201 / 101 : ℝ) ^ 2 ≤ st'.secondMoment i := by
    intro i
    set x := st.params i
    set k₁ := bsStage1 grad st.params i
    set x₂ := x - (1 / 2 * h) * k₁
    set k₂ := bsStage2 grad h st.params (bsStage1 grad st.params) i
    set x₃ := x - (3 / 4 * h) * k₂
    set k₃ := bsStage3 grad h st.params (bsStage2 grad h st.params (bsStage1 grad st.params)) i
    set m' := st'.firstMoment i
    set v' := st'.secondMoment i
    set mHat := m' / (1 - (9 / 10 : ℝ) ^ (st.step + 1))
    set vHat := v' / (1 - (999 / 1000 : ℝ) ^ (st.step + 1))
    set u := mHat / (Real.sqrt vHat + 1 / 100000000)
    have hk₁_eq : k₁ = 2 - 1 / (1 + |x|) := by dsimp only [k₁]; rw [bsStage1_def]
    have hk₂_eq : k₂ = 2 - 1 / (1 + |x₂|) := by
      simp only [k₂, bsStage2_def, bsStage1_def, grad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        x, k₁, x₂]
    have hk₃_eq : k₃ = 2 - 1 / (1 + |x₃|) := by
      simp only [k₃, bsStage3_def, grad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x, k₂, x₃]
    have hg₃_eq : g₃ i = (2 / 9 : ℝ) * k₁ + (1 / 3 : ℝ) * k₂ + (4 / 9 : ℝ) * k₃ := by
      simp only [g₃, rk3AdamGrad3_def, rk3AveragedGrad_def, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, k₁, k₂, k₃]
    have hm'_eq : m' = (9 / 10 : ℝ) * st.firstMoment i + (1 - 9 / 10 : ℝ) * g₃ i := by
      dsimp only [m', st']
      rw [adamStep_firstMoment, adamDefaultParams_beta1]
    have hv'_eq : v' = (999 / 1000 : ℝ) * st.secondMoment i + (1 - 999 / 1000 : ℝ) * g₃ i ^ 2 := by
      dsimp only [v', st']
      rw [adamStep_secondMoment, adamDefaultParams_beta2]
    have hx'_eq : st'.params i = x - h * u := by
      dsimp only [st', x, u, mHat, vHat, m', v']
      rw [adamStep_params, adamStep_firstMoment, adamStep_secondMoment,
        adamDefaultParams_beta1, adamDefaultParams_beta2, adamDefaultParams_eps]
    have hg₂_eq : g₂ i =
        (7 / 24 : ℝ) * k₁ + (1 / 4 : ℝ) * k₂ + (1 / 3 : ℝ) * k₃ +
          (1 / 8 : ℝ) * grad st'.params i := by
      dsimp only [g₂]
      rw [rk3AdamGrad2_def]
      dsimp only
      rw [← rk3AdamGrad3_def]
      simp only [rk2EmbeddedGrad_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        k₁, k₂, k₃, g₃, st']
    rw [adamStep_step]
    exact fin2_scalar_step_aux x (st.firstMoment i) (st.secondMoment i) h st.step
      k₁ x₂ k₂ x₃ k₃ (g₃ i) m' v' mHat vHat u (st'.params i) (grad st'.params i) (g₂ i)
      hh_pos (hθ i) (hm_lo i) (hm_hi i) (hv_lo i)
      hk₁_eq rfl hk₂_eq rfl hk₃_eq hg₃_eq hm'_eq hv'_eq rfl rfl rfl hx'_eq rfl hg₂_eq
  have hne : ∃ i : Fin 2, g₃ i ≠ g₂ i := ⟨0, (hcoord 0).2.2.2.2.1.ne'⟩
  have herr_pos : 0 < rk3AdamNormalizedError cfg grad (1 / 100000) (1 / 100) h st := by
    rw [rk3AdamNormalizedError_def]
    exact rmsNormalizedError_pos_of_exists_ne hh_pos.ne' (by norm_num) (by norm_num) hne
  have herr_le :
      rk3AdamNormalizedError cfg grad (1 / 100000) (1 / 100) h st ≤ saturationThreshold := by
    rw [rk3AdamNormalizedError_def]
    refine (rmsNormalizedError_le_of_forall_abs_le (M := (1 / 500 : ℝ))
      (by norm_num) fun i ↦ ?_).trans (by rw [saturationThreshold_eq]; norm_num)
    rcases hcoord i with ⟨hg₃_lo, hg₃_hi, hg₂_lo, hg₂_hi, _, _⟩
    have hx_abs : (100 : ℝ) ≤ |st.params i| := by
      rw [abs_of_nonpos (by linarith [hθ i])]
      linarith [hθ i]
    have hden_pos : 0 < (1 / 100000 : ℝ) + (1 / 100 : ℝ) * |st.params i| := by linarith
    have hdiff_abs : |g₃ i - g₂ i| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [scaledErrorComponent_def, abs_div, abs_mul, abs_of_pos hh_pos, abs_of_pos hden_pos,
      div_le_iff₀ hden_pos]
    nlinarith
  have hh'_bounds :
      (1 / 1000 : ℝ) ≤ (rk3AdamStep cfg grad (2 * cfg.lr) (1 / 100000) (1 / 100) (st, h)).2 ∧
      (rk3AdamStep cfg grad (2 * cfg.lr) (1 / 100000) (1 / 100) (st, h)).2 ≤ 1 / 500 := by
    rw [rk3AdamStep_snd, controllerNextStep_eq_min_two_mul herr_pos herr_le
      (by rw [adamDefaultParams_lr]; linarith), adamDefaultParams_lr]
    exact ⟨le_min (by linarith) (by norm_num), min_le_of_right_le (by norm_num)⟩
  rw [rk3AdamStep_fst]
  exact ⟨herr_pos, herr_le, hne, hh'_bounds, fun i ↦ (hcoord i).2.2.2.2.2.1,
    fun i ↦ (hcoord i).2.2.2.2.2.2.1, fun i ↦ (hcoord i).2.2.2.2.2.2.2.1,
    fun i ↦ (hcoord i).2.2.2.2.2.2.2.2⟩

/-- **Infinite-horizon (`∀ t : ℕ`) concrete intended-domain saturation witness on `Fin 2 → ℝ`**:
for `grad θ i = 2 - 1 / (1 + |θ i|)`, `θ₀ = ![-100, -100]`, `cfg = adamDefaultParams`,
`hmax = 2 * cfg.lr`, `atol = 10⁻⁵`, `ρ₁ = 0.01`, and `ρ₂ = 0.1`, for EVERY `t : ℕ`:
`0 < err_t(ρ₁) ≤ saturationThreshold`, `0 < err_t(ρ₂) ≤ saturationThreshold`, bit-identical
`rk3AdamRollout` at `ρ₁` and `ρ₂`, and `1 ≤ t → (rk3AdamRollout ... t ...).2 = hmax`. -/
theorem exists_fin2_rk3Adam_allSteps_saturated :
    let cfg := adamDefaultParams
    let hmax := 2 * cfg.lr
    let atol : ℝ := 1 / 100000
    let ρ₁ : ℝ := 1 / 100
    let ρ₂ : ℝ := 1 / 10
    let θ₀ : Fin 2 → ℝ := ![-100, -100]
    let state₀ : AdamState (Fin 2) × ℝ := (AdamState.init θ₀, cfg.lr)
    let grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ i ↦ 2 - 1 / (1 + |θ i|)
    ∀ t : ℕ,
      let s₁ := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₁ t state₀
      let s₂ := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₂ t state₀
      0 < rk3AdamNormalizedError cfg grad atol ρ₁ s₁.2 s₁.1 ∧
        rk3AdamNormalizedError cfg grad atol ρ₁ s₁.2 s₁.1 ≤ saturationThreshold ∧
        0 < rk3AdamNormalizedError cfg grad atol ρ₂ s₂.2 s₂.1 ∧
        rk3AdamNormalizedError cfg grad atol ρ₂ s₂.2 s₂.1 ≤ saturationThreshold ∧
        s₁ = s₂ ∧
        (1 ≤ t → s₁.2 = hmax) := by
  dsimp only
  set cfg := adamDefaultParams
  set hmax := 2 * cfg.lr
  set atol : ℝ := 1 / 100000
  set ρ₁ : ℝ := 1 / 100
  set ρ₂ : ℝ := 1 / 10
  set θ₀ : Fin 2 → ℝ := ![-100, -100]
  set state₀ : AdamState (Fin 2) × ℝ := (AdamState.init θ₀, cfg.lr)
  set grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ i ↦ 2 - 1 / (1 + |θ i|)
  have hlr : cfg.lr = 1 / 1000 := adamDefaultParams_lr
  have hinv : ∀ t : ℕ,
      let s₁ := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₁ t state₀
      ((1 / 1000 : ℝ) ≤ s₁.2 ∧ s₁.2 ≤ 1 / 500) ∧
        (∀ i : Fin 2, s₁.1.params i ≤ -100) ∧
        (∀ i : Fin 2, 0 ≤ s₁.1.firstMoment i) ∧
        (∀ i : Fin 2, s₁.1.firstMoment i ≤ (1 - (9 / 10 : ℝ) ^ s₁.1.step) * 2) ∧
        (∀ i : Fin 2,
          (1 - (999 / 1000 : ℝ) ^ s₁.1.step) * (201 / 101 : ℝ) ^ 2 ≤ s₁.1.secondMoment i) := by
    intro t
    induction t with
    | zero =>
      refine ⟨⟨by rw [rk3AdamRollout_zero]; change 1 / 1000 ≤ cfg.lr; rw [hlr],
          by rw [rk3AdamRollout_zero]; change cfg.lr ≤ 1 / 500; rw [hlr]; norm_num⟩,
        fun i ↦ by fin_cases i <;> simp [state₀, θ₀], fun _ ↦ by simp [state₀],
        fun _ ↦ by simp [state₀], fun _ ↦ by simp [state₀]⟩
    | succ t ih =>
      rcases ih with ⟨hh_b, hθ_b, hm0_b, hm1_b, hv_b⟩
      set s₁ := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₁ t state₀
      have hstep := fin2_allSteps_step_invariant s₁.1 s₁.2 hh_b.1 hh_b.2 hθ_b hm0_b hm1_b hv_b
      rw [rk3AdamRollout_succ]
      exact ⟨hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1,
        hstep.2.2.2.2.2.2.2⟩
  have hsat₁ : ∀ t : ℕ,
      let s₁ := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₁ t state₀
      0 < rk3AdamNormalizedError cfg grad atol ρ₁ s₁.2 s₁.1 ∧
        rk3AdamNormalizedError cfg grad atol ρ₁ s₁.2 s₁.1 ≤ saturationThreshold ∧
        (∃ i : Fin 2, rk3AdamGrad3 grad s₁.2 s₁.1 i ≠ rk3AdamGrad2 cfg grad s₁.2 s₁.1 i) := by
    intro t
    rcases hinv t with ⟨hh_b, hθ_b, hm0_b, hm1_b, hv_b⟩
    set s₁ := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₁ t state₀
    have hstep := fin2_allSteps_step_invariant s₁.1 s₁.2 hh_b.1 hh_b.2 hθ_b hm0_b hm1_b hv_b
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.1⟩
  intro t
  set s₁ := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₁ t state₀
  set s₂ := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₂ t state₀
  have hbit : s₁ = s₂ :=
    rk3AdamRollout_bitIdentical_of_le_of_tighter_saturated cfg (fun _ ↦ grad) state₀ t
      (by change 0 < cfg.lr; rw [hlr]; norm_num)
      (by change (1 / 10 : ℝ) * cfg.lr ≤ 2 * cfg.lr; rw [hlr]; norm_num)
      (by change cfg.lr ≤ 2 * cfg.lr; rw [hlr]; norm_num)
      (by norm_num [atol]) (by norm_num [ρ₁]) (by norm_num [ρ₁, ρ₂])
      (fun k _ ↦ (hsat₁ k).2.2) (fun k _ ↦ (hsat₁ k).2.1)
  have herr₂_pos : 0 < rk3AdamNormalizedError cfg grad atol ρ₂ s₂.2 s₂.1 := by
    rw [← hbit, rk3AdamNormalizedError_def]
    exact rmsNormalizedError_pos_of_exists_ne (by linarith [(hinv t).1.1])
      (by norm_num [atol]) (by norm_num [ρ₂]) (hsat₁ t).2.2
  have herr₂_le : rk3AdamNormalizedError cfg grad atol ρ₂ s₂.2 s₂.1 ≤ saturationThreshold := by
    rw [← hbit]
    exact (rk3AdamNormalizedError_anti_rho cfg grad atol (by norm_num [atol])
      (by norm_num [ρ₁]) (by norm_num [ρ₁, ρ₂]) s₁.2 s₁.1).trans (hsat₁ t).2.1
  have hpin : 1 ≤ t → s₁.2 = hmax := fun ht ↦ by
    have hfix : s₁ = fixedScheduleRK3AdamRollout cfg (fun _ ↦ grad) hmax t state₀ :=
      rk3AdamRollout_eq_fixedSchedule_of_saturated cfg (fun _ ↦ grad) state₀ t
        (by rw [hlr]; norm_num) (by change (1 / 10 : ℝ) * cfg.lr ≤ 2 * cfg.lr; rw [hlr]; norm_num)
        (by change cfg.lr ≤ 2 * cfg.lr; rw [hlr]; norm_num)
        (fun k _ ↦ ⟨(hsat₁ k).1, (hsat₁ k).2.1⟩)
    rw [hfix, fixedScheduleRK3AdamRollout_snd cfg (fun _ ↦ grad)
      (by change 0 ≤ 2 * cfg.lr; rw [hlr]; norm_num) state₀
      (by change cfg.lr ≤ 2 * cfg.lr; rw [hlr]; norm_num) t]
    have hpow : (2 : ℝ) ^ (1 : ℕ) ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
    exact min_eq_right (by change 2 * cfg.lr ≤ 2 ^ t * cfg.lr; rw [hlr]; nlinarith)
  exact ⟨(hsat₁ t).1, (hsat₁ t).2.1, herr₂_pos, herr₂_le, hbit, hpin⟩

end Papers.arxiv_2607_14516
