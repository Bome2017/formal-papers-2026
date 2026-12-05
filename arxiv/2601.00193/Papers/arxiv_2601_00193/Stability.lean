module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00193.Defs
public import Papers.arxiv_2601_00193.GridLemmas
public import Papers.arxiv_2601_00193.ConservationSolvability

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Perturbation Stability of the TTCD Scheme

Establishes Step I perturbation stability under the coarse time-step condition, unconditional
Step III energy-norm perturbation stability, and conditional Step III $L^2$-norm perturbation
stability via `(I - μ K)⁻¹`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00193.step1_perturbation_stability`,
  `Papers.arxiv_2601_00193.step3_perturbation_energy_stability`,
  `Papers.arxiv_2601_00193.helmholtzCompactEquiv`,
  `Papers.arxiv_2601_00193.step3L2StabilityRate`,
  `Papers.arxiv_2601_00193.step3_perturbation_l2_stability`.

## Source correspondence

- `V2.tex` (`arXiv:2601.00193`), Section 5.4.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2601_00193

/-! ### 1. Crank-Nicolson Gronwall inequality and Step I perturbation stability -/

private lemma finset_icc_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma gridL2Norm_sq_le_stepSliceEnergy {μ h : ℝ} (hμ : 0 ≤ μ) (hh : 0 < h)
    {M : ℕ} [NeZero M] (u w : ZMod M → ℝ) :
    gridL2Norm h u ^ 2 ≤ stepSliceEnergy μ h u w := by
  rw [stepSliceEnergy_apply]; linarith [mul_nonneg hμ (compactSliceEnergy_nonneg hh u w)]

private lemma crank_nicolson_step_gronwall {G B : ℕ → ℝ} {τ T R : ℝ} {N : ℕ}
    (hN : 0 < N) (hτ : 0 < τ) (hNT : (N : ℝ) * τ ≤ T) (hR : 0 ≤ R)
    (hstep : 2 * R * τ < 1 / 3) (hG_nn : ∀ n ≤ N, 0 ≤ G n)
    (hB_nn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ B n)
    (hineq : ∀ n ∈ Finset.Icc 1 N,
      (1 / (2 * τ)) * (G n - G (n - 1)) ≤ R * (G n + G (n - 1)) + (1 / 2 : ℝ) * B n) :
    ∀ q ∈ Finset.Icc 0 N, G q ≤ Real.exp (6 * R * T) * max (3 / 2 : ℝ) ((3 / 2 : ℝ) * T) *
      (∑ n ∈ Finset.Icc 1 q, B n + G 0) := by
  have hRτ : 0 ≤ R * τ := mul_nonneg hR hτ.le
  have h1mx : 0 < 1 - 2 * R * τ := by linarith
  have hstep_m : ∀ m < N, G (m + 1) ≤ (1 + 6 * R * τ) * G m + (3 / 2 : ℝ) * τ * B (m + 1) := by
    intro m hm; have hm1 : m + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hm⟩
    have h2τ : (0 : ℝ) < 2 * τ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hineq (m + 1) hm1) h2τ.le
    rw [Nat.add_sub_cancel, show 2 * τ * ((1 / (2 * τ)) * (G (m + 1) - G m)) = G (m + 1) - G m
      by field_simp [h2τ.ne']] at hmul
    refine le_of_mul_le_mul_left ?_ h1mx
    calc (1 - 2 * R * τ) * G (m + 1)
        ≤ (1 + 2 * R * τ) * G m + τ * B (m + 1) := by linear_combination hmul
      _ ≤ (1 - 2 * R * τ) * (1 + 6 * R * τ) * G m +
          (1 - 2 * R * τ) * ((3 / 2 : ℝ) * τ) * B (m + 1) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (by nlinarith only [hRτ, hstep]) (hG_nn m hm.le))
          (mul_le_mul_of_nonneg_right (by nlinarith only [hτ, hstep]) (hB_nn (m + 1) hm1))
      _ = (1 - 2 * R * τ) * ((1 + 6 * R * τ) * G m + (3 / 2 : ℝ) * τ * B (m + 1)) := by ring
  have hind : ∀ q ≤ N,
      G q ≤ (1 + 6 * R * τ) ^ q * (G 0 + (3 / 2 : ℝ) * τ * ∑ n ∈ Finset.Icc 1 q, B n) := by
    intro q hq; induction q with
    | zero => simp
    | succ m ih =>
      have hm : m < N := by omega
      have h2 := (mul_le_mul_of_nonneg_left (ih hm.le)
        (by linarith only [hRτ] : 0 ≤ 1 + 6 * R * τ)).trans_eq (by rw [← mul_assoc, ← pow_succ'])
      have h3 := le_mul_of_one_le_left
        (mul_nonneg (by positivity) (hB_nn (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm⟩)))
        (one_le_pow₀ (by linarith only [hRτ] : 1 ≤ 1 + 6 * R * τ) :
          1 ≤ (1 + 6 * R * τ) ^ (m + 1))
      rw [finset_icc_succ, Finset.sum_insert (by simp)]; linarith only [hstep_m m hm, h2, h3]
  intro q hq; have hq_le := (Finset.mem_Icc.mp hq).2
  have hr_exp : (1 + 6 * R * τ) ^ q ≤ Real.exp (6 * R * T) :=
    (Real.exp_nat_mul (6 * R * τ) q ▸ pow_le_pow_left₀ (by linarith only [hRτ])
      (by linarith [Real.add_one_le_exp (6 * R * τ)] : 1 + 6 * R * τ ≤ Real.exp (6 * R * τ))
      q).trans (Real.exp_le_exp.mpr (by
        nlinarith only [hR, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq_le) hτ.le).trans hNT]))
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 q, B n := Finset.sum_nonneg fun n hn ↦
    hB_nn n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hq_le⟩)
  have hτT : τ ≤ T := by
    linarith [mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ _) hτ.le]
  have hGB : G 0 + (3 / 2 : ℝ) * τ * ∑ n ∈ Finset.Icc 1 q, B n ≤
      max (3 / 2 : ℝ) ((3 / 2 : ℝ) * T) * (∑ n ∈ Finset.Icc 1 q, B n + G 0) := by
    nlinarith only [hG_nn 0 (Nat.zero_le N), hsum_nn,
      (le_trans (by norm_num) (le_max_left _ _) : (1 : ℝ) ≤ max (3 / 2 : ℝ) ((3 / 2 : ℝ) * T)),
      ((mul_le_mul_of_nonneg_left hτT (by norm_num)).trans (le_max_right _ _) :
        (3 / 2 : ℝ) * τ ≤ max (3 / 2 : ℝ) ((3 / 2 : ℝ) * T))]
  exact (hind q hq_le).trans ((mul_le_mul hr_exp hGB
    (add_nonneg (hG_nn 0 (Nat.zero_le N)) (mul_nonneg (by positivity) hsum_nn))
    (Real.exp_pos _).le).trans_eq (by ring))

/-- Step I discrete energy and $L^2$ perturbation stability under the explicit coarse time-step
condition `2 * step1StabilityRate μ L E₀ * coarseTimeStep T N_c < 1 / 3`. -/
theorem step1_perturbation_stability {μ lam L T E₀ : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c : ℕ), 0 < N_c →
        ∀ {φ : ℝ → ℝ} {u_c w_c : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          initialDiscreteEnergy μ L hL (sampleSpatial a L M φ) ≤ E₀ →
          2 * step1StabilityRate μ L E₀ * coarseTimeStep T N_c < 1 / 3 →
          ∀ {ζ : ZMod M → ℝ} {r ε_c σ_c : ℕ → ZMod M → ℝ},
            IsStep1PerturbationDiff μ lam L T M N_c u_c w_c ζ r ε_c σ_c →
            ∀ q ∈ Finset.Icc 0 N_c,
              let h := spatialStep L M
              stepSliceEnergy μ h (ε_c q) (σ_c q) ≤
                  C * (∑ n ∈ Finset.Icc 1 q, gridL2Norm h (r n) ^ 2 +
                    stepSliceEnergy μ h ζ (σ_c 0)) ∧
                gridL2Norm h (ε_c q) ^ 2 ≤
                  C * (∑ n ∈ Finset.Icc 1 q, gridL2Norm h (r n) ^ 2 +
                    stepSliceEnergy μ h ζ (σ_c 0)) := by
  let R := step1StabilityRate μ L E₀
  refine ⟨Real.exp (6 * R * T) * max (3 / 2 : ℝ) ((3 / 2 : ℝ) * T),
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le (by norm_num) (le_max_left _ _)), ?_⟩
  intro a M _ N_c hNc φ u_c w_c hsol hE₀ hstep ζ r ε_c σ_c hpert q hq h
  have hh := spatialStep_pos hL M
  have hτ : 0 < coarseTimeStep T N_c :=
    coarseTimeStep_apply T N_c ▸ div_pos hT (Nat.cast_pos.mpr hNc)
  have hR_nn := (step1StabilityRate_pos hμ L E₀).le
  have hNT : (N_c : ℝ) * coarseTimeStep T N_c ≤ T := by
    rw [coarseTimeStep_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNc.ne')]
  have hgr := crank_nicolson_step_gronwall hNc (G := fun n ↦ stepSliceEnergy μ h (ε_c n) (σ_c n))
    (B := fun n ↦ gridL2Norm h (r n) ^ 2) hτ hNT hR_nn hstep
    (fun n _ ↦ stepSliceEnergy_nonneg hμ.le hh _ _) (fun n _ ↦ sq_nonneg _)
    (fun n hn ↦ step1_perturbation_energy_step hμ hlam hL hT hNc hsol hE₀ hpert hn) q hq
  rw [isStep1PerturbationDiff_iff] at hpert; rw [show ε_c 0 = ζ from funext hpert.2.2] at hgr
  exact ⟨hgr, (gridL2Norm_sq_le_stepSliceEnergy hμ.le hh (ε_c q) (σ_c q)).trans hgr⟩

/-! ### 2. Unconditional Step III energy-norm perturbation stability -/

private lemma fineGridCount_mul_fineTimeStep (T : ℝ) {N_c β_τ : ℕ} (hNc : 0 < N_c)
    (hβ : 0 < β_τ) : (fineGridCount N_c β_τ : ℝ) * fineTimeStep T N_c β_τ = T := by
  rw [fineTimeStep_apply, fineGridCount_apply]; push_cast
  field_simp [Nat.cast_ne_zero.mpr hβ.ne', Nat.cast_ne_zero.mpr hNc.ne']

/-- Unconditional Step III perturbation stability in the discrete slice energy and $L^2$ norms,
with zero time-step restriction and arbitrary interpolants `(u_f, w_f)`. -/
theorem step3_perturbation_energy_stability {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 0 < T)
    {M N_c β_τ : ℕ} [NeZero M] (hNc : 0 < N_c) (hβ : 0 < β_τ)
    {u_f w_f : ℕ → ZMod M → ℝ} {ζ : ZMod M → ℝ} {r_hat ε σ : ℕ → ZMod M → ℝ}
    (hpert : IsStep3PerturbationDiff μ lam L T M N_c β_τ u_f w_f ζ r_hat ε σ)
    {k : ℕ} (hk : k ∈ Finset.Icc 0 (fineGridCount N_c β_τ)) :
    let h := spatialStep L M
    stepSliceEnergy μ h (ε k) (σ k) ≤ max (2 : ℝ) (2 * T ^ 2) *
        (∑ n ∈ Finset.Icc 1 k, gridL2Norm h (r_hat n) ^ 2 + stepSliceEnergy μ h ζ (σ 0)) ∧
      gridL2Norm h (ε k) ^ 2 ≤ max (2 : ℝ) (2 * T ^ 2) *
        (∑ n ∈ Finset.Icc 1 k, gridL2Norm h (r_hat n) ^ 2 + stepSliceEnergy μ h ζ (σ 0)) := by
  intro h; have hh := spatialStep_pos hL M
  have hNf_pos : 0 < fineGridCount N_c β_τ :=
    (fineGridCount_apply N_c β_τ).symm ▸ Nat.mul_pos hβ hNc
  set τ_f := fineTimeStep T N_c β_τ
  have hτ : 0 < τ_f := by
    dsimp [τ_f]; rw [fineTimeStep_apply]; exact div_pos hT (Nat.cast_pos.mpr (Nat.mul_pos hβ hNc))
  have hNf_mul : (fineGridCount N_c β_τ : ℝ) * τ_f = T := fineGridCount_mul_fineTimeStep T hNc hβ
  let S : ℕ → ℝ := fun m ↦ stepSliceEnergy μ h (ε m) (σ m)
  have hS_nn (m : ℕ) : 0 ≤ S m := stepSliceEnergy_nonneg hμ.le hh (ε m) (σ m)
  have hl2_le_S (m : ℕ) : gridL2Norm h (ε m) ^ 2 ≤ S m :=
    gridL2Norm_sq_le_stepSliceEnergy hμ.le hh (ε m) (σ m)
  have hstep_sqrt (m : ℕ) (hm : m + 1 ≤ fineGridCount N_c β_τ) :
      Real.sqrt (S (m + 1)) ≤ Real.sqrt (S m) + τ_f * gridL2Norm h (r_hat (m + 1)) := by
    have hs := step3_perturbation_energy_step hlam hL hT hNc hβ hpert
      (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
    rw [Nat.add_sub_cancel] at hs
    have havg_le : gridL2Norm h (timeAvg ε (m + 1)) ≤
        (1 / 2 : ℝ) * (Real.sqrt (S (m + 1)) + Real.sqrt (S m)) := by
      rw [show timeAvg ε (m + 1) = (1 / 2 : ℝ) • (ε (m + 1) + ε m) from funext fun _ ↦ by
        simp [timeAvg_apply], gridL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [(gridL2Norm_add_le hh.le (ε (m + 1)) (ε m)).trans (add_le_add
        (Real.le_sqrt_of_sq_le (hl2_le_S (m + 1))) (Real.le_sqrt_of_sq_le (hl2_le_S m)))]
    have hr_in := ((le_abs_self _).trans (abs_gridInner_le hh.le (r_hat (m + 1))
      (timeAvg ε (m + 1)))).trans (mul_le_mul_of_nonneg_left havg_le (gridL2Norm_nonneg h _))
    have h2τ : (0 : ℝ) < 2 * τ_f := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hs.trans hr_in) h2τ.le
    change (1 / (2 * τ_f)) * (S (m + 1) - S m) ≤ _ at hs
    rw [show 2 * τ_f * ((1 / (2 * τ_f)) * (S (m + 1) - S m)) = S (m + 1) - S m
      by field_simp [h2τ.ne']] at hmul
    rcases eq_or_lt_of_le (hS_nn (m + 1)) with h0 | hpos
    · rw [← h0, Real.sqrt_zero]
      exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hτ.le (gridL2Norm_nonneg h _))
    · nlinarith only [hmul, Real.sq_sqrt (hS_nn (m + 1)), Real.sq_sqrt (hS_nn m),
        add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hpos) (Real.sqrt_nonneg (S m))]
  have hind : ∀ m ≤ fineGridCount N_c β_τ,
      Real.sqrt (S m) ≤ Real.sqrt (S 0) + τ_f * ∑ n ∈ Finset.Icc 1 m, gridL2Norm h (r_hat n) := by
    intro m hm; induction m with
    | zero => simp
    | succ j ih =>
      rw [finset_icc_succ, Finset.sum_insert (by simp)]
      linarith only [ih (by omega), hstep_sqrt j hm]
  have hk_le := (Finset.mem_Icc.mp hk).2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 k)
    (fun _ ↦ (1 : ℝ)) (fun n ↦ gridL2Norm h (r_hat n))
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one] at hcs
  have hkT : (k : ℝ) * τ_f ≤ T := hNf_mul ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hτ.le
  have hτT : τ_f ≤ T := hNf_mul ▸ le_mul_of_one_le_left hτ.le (Nat.one_le_cast.mpr hNf_pos)
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 k, gridL2Norm h (r_hat n) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp := Real.sq_sqrt (hS_nn k) ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) (hind k hk_le) 2
  have hkt : τ_f ^ 2 * (∑ n ∈ Finset.Icc 1 k, gridL2Norm h (r_hat n)) ^ 2 ≤
      T ^ 2 * ∑ n ∈ Finset.Icc 1 k, gridL2Norm h (r_hat n) ^ 2 :=
    ((mul_le_mul_of_nonneg_left hcs (sq_nonneg τ_f)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul hkT hτT hτ.le hT.le).trans_eq (by ring)) hsum_nn)
  rw [isStep3PerturbationDiff_iff] at hpert
  have hS0 : S 0 = stepSliceEnergy μ h ζ (σ 0) := by dsimp [S]; rw [funext hpert.2.2]
  have hfin : S k ≤ max (2 : ℝ) (2 * T ^ 2) *
      (∑ n ∈ Finset.Icc 1 k, gridL2Norm h (r_hat n) ^ 2 + stepSliceEnergy μ h ζ (σ 0)) := by
    rw [mul_add, ← hS0]
    nlinarith only [hp, hkt, Real.sq_sqrt (hS_nn 0),
      sq_nonneg (Real.sqrt (S 0) - τ_f * ∑ n ∈ Finset.Icc 1 k, gridL2Norm h (r_hat n)),
      mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) (2 * T ^ 2)) (hS_nn 0),
      mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) (2 * T ^ 2)) hsum_nn]
  exact ⟨hfin, (hl2_le_S k).trans hfin⟩

/-! ### 3. Helmholtz-Padé operator `(I - μ K)` and inverse estimates -/

private lemma compactSecondDiff_aux {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (x : ZMod M → ℝ) (p : ZMod M) :
    compactSecondDiff L hL M x p = secondDiffX (spatialStep L M) x p -
      (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (compactSecondDiff L hL M x) p +
      (0 : ZMod M → ℝ) p := by
  rw [Pi.zero_apply, add_zero]; exact (eq_compactSecondDiff_iff hL x _).mp rfl p

private lemma gridInner_compactSecondDiff_symm {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (v w : ZMod M → ℝ) :
    gridInner (spatialStep L M) (compactSecondDiff L hL M v) w =
      gridInner (spatialStep L M) v (compactSecondDiff L hL M w) := by
  set h := spatialStep L M; have hh := spatialStep_pos hL M
  have h1 := gridInner_polarized_of_compactAux hh.ne'
    (compactSecondDiff_aux hL v) (compactSecondDiff_aux hL w)
  have h2 := gridInner_polarized_of_compactAux hh.ne'
    (compactSecondDiff_aux hL w) (compactSecondDiff_aux hL v)
  simp only [gridInner_zero_right, gridInner_zero_left, mul_zero, add_zero] at h1 h2
  rw [gridInner_comm h v, h2, gridH1Inner_comm h w v,
    gridInner_comm h (compactSecondDiff L hL M w),
    gridH1Inner_comm h (compactSecondDiff L hL M w), ← h1]

private lemma centerDiffX_compactSecondDiff_comm {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (v : ZMod M → ℝ) :
    centerDiffX (spatialStep L M) (compactSecondDiff L hL M v) =
      compactSecondDiff L hL M (centerDiffX (spatialStep L M) v) := by
  set h := spatialStep L M; have hw := (eq_compactSecondDiff_iff hL v _).mp rfl
  refine (eq_compactSecondDiff_iff hL _ _).mpr fun p ↦ ?_
  have h1 := hw (p + 1); have h2 := hw (p - 1)
  have hc1 := congrFun (centerDiffX_secondDiffX_comm h v) p
  have hc2 := congrFun (centerDiffX_secondDiffX_comm h (compactSecondDiff L hL M v)) p
  simp only [centerDiffX_apply, secondDiffX_eq_threePoint] at h1 h2 hc1 hc2 ⊢
  linear_combination (1 / (2 * h)) * (h1 - h2) + hc1 - (h ^ 2 / 12) * hc2

private lemma compactSecondDiff_inner_eq {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (y : ZMod M → ℝ) :
    gridInner (spatialStep L M) (compactSecondDiff L hL M y) y =
        -compactSliceEnergy (spatialStep L M) y (compactSecondDiff L hL M y) ∧
      gridInner (spatialStep L M)
        (centerDiffX (spatialStep L M) (compactSecondDiff L hL M y)) y = 0 := by
  have hh := spatialStep_pos hL M
  have h1 := gridInner_eq_of_compactAux hh (compactSecondDiff_aux hL y)
  have h2 := gridInner_centerDiffX_of_compactAux hh.ne' (compactSecondDiff_aux hL y)
  have hc0 : centerDiffX (spatialStep L M) (0 : ZMod M → ℝ) = 0 := by
    ext p; simp [centerDiffX_apply]
  simp only [hc0, gridInner_zero_right, gridInner_zero_left, mul_zero, add_zero] at h1 h2
  exact ⟨by rw [compactSliceEnergy_apply]; linarith, h2⟩

private noncomputable def helmholtzCompactMap (μ L : ℝ) (hL : 0 < L) (M : ℕ) [NeZero M] :
    (ZMod M → ℝ) →ₗ[ℝ] (ZMod M → ℝ) :=
  LinearMap.id - μ • compactSecondDiff L hL M

private lemma gridInner_helmholtzCompactMap_self {μ L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (y : ZMod M → ℝ) :
    gridInner (spatialStep L M) (helmholtzCompactMap μ L hL M y) y =
      stepSliceEnergy μ (spatialStep L M) y (compactSecondDiff L hL M y) := by
  set h := spatialStep L M; have hh := spatialStep_pos hL M
  change gridInner h (y - μ • compactSecondDiff L hL M y) y = _
  rw [gridInner_sub_left, gridInner_smul_left, ← gridL2Norm_sq hh.le y,
    (compactSecondDiff_inner_eq hL y).1, stepSliceEnergy_apply]; ring

private lemma helmholtzCompactMap_injective {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) (M : ℕ)
    [NeZero M] : Function.Injective (helmholtzCompactMap μ L hL M) := by
  have hh := spatialStep_pos hL M; intro y₁ y₂ hy
  have h0 : helmholtzCompactMap μ L hL M (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
  have he := gridInner_helmholtzCompactMap_self (μ := μ) hL (y₁ - y₂)
  rw [h0, gridInner_zero_left, stepSliceEnergy_apply] at he
  have hnn := mul_nonneg hμ
    (compactSliceEnergy_nonneg hh (y₁ - y₂) (compactSecondDiff L hL M (y₁ - y₂)))
  exact sub_eq_zero.mp ((gridL2Norm_eq_zero_iff hh _).mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))

/-- Linear automorphism `y ↦ y - μ • compactSecondDiff L hL M y` on `ZMod M → ℝ`. -/
noncomputable def helmholtzCompactEquiv (μ L : ℝ) (hμ : 0 ≤ μ) (hL : 0 < L) (M : ℕ) [NeZero M] :
    (ZMod M → ℝ) ≃ₗ[ℝ] (ZMod M → ℝ) :=
  LinearEquiv.ofBijective (helmholtzCompactMap μ L hL M)
    ⟨helmholtzCompactMap_injective hμ hL M,
      LinearMap.injective_iff_surjective.mp (helmholtzCompactMap_injective hμ hL M)⟩

/-- Evaluation of `helmholtzCompactEquiv`. -/
@[simp]
theorem helmholtzCompactEquiv_apply (μ L : ℝ) (hμ : 0 ≤ μ) (hL : 0 < L) (M : ℕ) [NeZero M]
    (y : ZMod M → ℝ) :
    helmholtzCompactEquiv μ L hμ hL M y = y - μ • compactSecondDiff L hL M y := by rfl

private lemma helmholtzCompactEquiv_symm_inner_eq {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) {M : ℕ}
    [NeZero M] (v z : ZMod M → ℝ) :
    gridInner (spatialStep L M) (v - μ • compactSecondDiff L hL M v)
        ((helmholtzCompactEquiv μ L hμ hL M).symm z) = gridInner (spatialStep L M) v z := by
  set y := (helmholtzCompactEquiv μ L hμ hL M).symm z
  have hy : y - μ • compactSecondDiff L hL M y = z := by
    simpa only [helmholtzCompactEquiv_apply] using
      (helmholtzCompactEquiv μ L hμ hL M).apply_symm_apply z
  rw [gridInner_sub_left, gridInner_smul_left, gridInner_compactSecondDiff_symm hL v y,
    ← gridInner_smul_right, ← gridInner_sub_right, hy]

private lemma helmholtzCompactEquiv_symm_bounds {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) {M : ℕ}
    [NeZero M] (z : ZMod M → ℝ) :
    let h := spatialStep L M; let y := (helmholtzCompactEquiv μ L hμ.le hL M).symm z
    gridL2Norm h y ≤ gridL2Norm h z ∧
      gridH1Seminorm h y ≤ (1 / Real.sqrt μ) * gridL2Norm h z ∧
      gridMaxNorm y ≤ (1 / Real.sqrt L + Real.sqrt L / (2 * Real.sqrt μ)) * gridL2Norm h z ∧
      gridL2Norm h (compactSecondDiff L hL M y) ≤ (2 / μ) * gridL2Norm h z ∧
      h * gridL2Norm h (centerDiffX h (compactSecondDiff L hL M y)) ≤
        (4 / μ) * gridL2Norm h z := by
  intro h y; set Ky := compactSecondDiff L hL M y
  have hh := spatialStep_pos hL M; have hh_ne := hh.ne'
  have hy_eq : y - μ • Ky = z := by
    simpa only [helmholtzCompactEquiv_apply] using
      (helmholtzCompactEquiv μ L hμ.le hL M).apply_symm_apply z
  have he : gridL2Norm h y ^ 2 + μ * compactSliceEnergy h y Ky = gridInner h z y := by
    have h1 := gridInner_helmholtzCompactMap_self (μ := μ) hL y
    change gridInner h (y - μ • Ky) y = _ at h1; rw [hy_eq, stepSliceEnergy_apply] at h1
    exact h1.symm
  have hcs := (le_abs_self (gridInner h z y)).trans (abs_gridInner_le hh.le z y)
  have hl2_le : gridL2Norm h y ≤ gridL2Norm h z := by
    rcases eq_or_lt_of_le (gridL2Norm_nonneg h y) with hy0 | hy_pos
    · rw [← hy0]; exact gridL2Norm_nonneg h z
    · nlinarith only [he, hcs, mul_nonneg hμ.le (compactSliceEnergy_nonneg hh y Ky), hy_pos]
  have hh1_le : gridH1Seminorm h y ≤ (1 / Real.sqrt μ) * gridL2Norm h z := by
    have h1 : gridH1Seminorm h y ^ 2 ≤ (1 / μ) * gridL2Norm h z ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hμ]
      nlinarith only [he, hcs, hl2_le, compactSliceEnergy_ge hh y Ky, sq_nonneg (gridL2Norm h y),
        hμ, gridL2Norm_nonneg h z, show 0 ≤ (h ^ 2 / 18) * gridL2Norm h Ky ^ 2 by positivity]
    simpa only [Real.sqrt_mul (by positivity : 0 ≤ 1 / μ), Real.sqrt_div zero_le_one,
      Real.sqrt_one, Real.sqrt_sq (gridL2Norm_nonneg h z)] using Real.le_sqrt_of_sq_le h1
  have hmax_le : gridMaxNorm y ≤
      (1 / Real.sqrt L + Real.sqrt L / (2 * Real.sqrt μ)) * gridL2Norm h z :=
    ((gridMaxNorm_le_l2_add_h1 hL y).trans (add_le_add
      (mul_le_mul_of_nonneg_left hl2_le (by positivity))
      (mul_le_mul_of_nonneg_left hh1_le (by positivity)))).trans_eq (by ring)
  have hKy_le : gridL2Norm h Ky ≤ (2 / μ) * gridL2Norm h z := by
    have htri := gridL2Norm_add_le hh.le y ((-1 : ℝ) • z)
    rw [show y + (-1 : ℝ) • z = μ • Ky from funext fun p ↦ by
        have hp := congrFun hy_eq p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul] at hp ⊢; linarith,
      gridL2Norm_smul, gridL2Norm_smul, abs_of_pos hμ, abs_neg, abs_one, one_mul] at htri
    rw [div_mul_eq_mul_div, le_div_iff₀' hμ]; linarith only [htri, hl2_le]
  have hcKy_le : h * gridL2Norm h (centerDiffX h Ky) ≤ (4 / μ) * gridL2Norm h z :=
    ((mul_le_mul_of_nonneg_left ((gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le Ky).trans
      (gridH1Seminorm_le_two_div_step_gridL2Norm hh Ky)) hh.le).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ _ hh_ne] :
          h * ((2 / h) * gridL2Norm h Ky) = 2 * gridL2Norm h Ky)).trans
      ((mul_le_mul_of_nonneg_left hKy_le zero_le_two).trans_eq (by ring))
  exact ⟨hl2_le, hh1_le, hmax_le, hKy_le, hcKy_le⟩

/-! ### 4. Step III $L^2$-norm perturbation stability -/

private lemma gridL2Norm_compactSecondDiff_le {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (v : ZMod M → ℝ) :
    spatialStep L M * gridL2Norm (spatialStep L M) (compactSecondDiff L hL M v) ≤
      3 * gridH1Seminorm (spatialStep L M) v := by
  set h := spatialStep L M; set w := compactSecondDiff L hL M v
  have hh := spatialStep_pos hL M; have hh_ne := hh.ne'
  have hwz : padeOperator h w = secondDiffX h v := by
    rw [← padeLinearEquiv_apply L hL M w, show w = (padeLinearEquiv L hL M).symm
      (secondDiffX h v) from compactSecondDiff_apply L hL M v]
    exact (padeLinearEquiv L hL M).apply_symm_apply _
  have hcoerc := two_thirds_l2_sq_le_gridInner_padeOperator hh w
  rw [hwz, gridInner_secondDiffX_left hh_ne v w] at hcoerc
  have hcs := (le_abs_self (-gridH1Inner h v w)).trans
    (by simpa only [abs_neg] using abs_gridH1Inner_le hh.le v w)
  have hinv := mul_le_mul_of_nonneg_left
    (gridH1Seminorm_le_two_div_step_gridL2Norm hh w) (gridH1Seminorm_nonneg h v)
  rcases eq_or_lt_of_le (gridL2Norm_nonneg h w) with hw0 | hw_pos
  · rw [← hw0, mul_zero]; exact mul_nonneg (by norm_num) (gridH1Seminorm_nonneg h v)
  · have hdiv : (2 / 3 : ℝ) * gridL2Norm h w ≤ (2 / h) * gridH1Seminorm h v := by
      nlinarith only [hcoerc, hcs, hinv, hw_pos]
    have hmul := (mul_le_mul_of_nonneg_left hdiv hh.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hh_ne] :
        h * ((2 / h) * gridH1Seminorm h v) = 2 * gridH1Seminorm h v)
    linarith only [hmul, gridH1Seminorm_nonneg h v]

private lemma step2_apriori_bounds {μ lam a L T E₀ : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 0 < T) {M N_c β_τ : ℕ} [NeZero M] (hNc : 0 < N_c) (hβ : 0 < β_τ)
    {φ : ℝ → ℝ} {u_c w_c u_f w_f : ℕ → ZMod M → ℝ}
    (hsol : IsStep1Solution μ lam a L T M N_c φ u_c w_c)
    (hE₀ : initialDiscreteEnergy μ L hL (sampleSpatial a L M φ) ≤ E₀)
    (hstep2 : IsStep2Solution L M N_c β_τ u_c u_f w_f)
    {k : ℕ} (hk : k ∈ Finset.Icc 0 (fineGridCount N_c β_τ)) :
    let h := spatialStep L M
    gridL2Norm h (u_f k) ≤ Real.sqrt E₀ ∧
      gridH1Seminorm h (u_f k) ≤ Real.sqrt (E₀ / μ) ∧
      gridMaxNorm (u_f k) ≤
        (1 / Real.sqrt L) * Real.sqrt E₀ + (Real.sqrt L / 2) * Real.sqrt (E₀ / μ) ∧
      h * gridL2Norm h (w_f k) ≤ 3 * Real.sqrt (E₀ / μ) ∧
      h ^ 2 * gridMaxNorm (w_f k) ≤ 3 * Real.sqrt L * Real.sqrt (E₀ / μ) := by
  intro h; have hh := spatialStep_pos hL M
  have hap := step1_apriori_bounds hμ hlam hL hT hNc hsol
  have hc_l2 (q) (hq : q ∈ Finset.Icc 0 N_c) := (hap q hq).1.trans (Real.sqrt_le_sqrt hE₀)
  have hc_h1 (q) (hq : q ∈ Finset.Icc 0 N_c) :=
    (hap q hq).2.1.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hE₀ hμ.le))
  rw [isStep2Solution_iff] at hstep2
  have hu_k : u_f k = step2Interp β_τ u_c k := funext (hstep2.1 k hk)
  have hw_k : w_f k = compactSecondDiff L hL M (u_f k) :=
    (eq_compactSecondDiff_iff hL (u_f k) (w_f k)).mpr (hstep2.2 k hk)
  have hu_l2_h1 : gridL2Norm h (u_f k) ≤ Real.sqrt E₀ ∧
      gridH1Seminorm h (u_f k) ≤ Real.sqrt (E₀ / μ) := by
    rw [hu_k]; rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with hkeq | hklt
    · rw [show step2Interp β_τ u_c k = u_c N_c from funext fun _ ↦ by
        rw [show k = N_c * β_τ by rw [hkeq, fineGridCount_apply, Nat.mul_comm],
          step2Interp_mul_right hβ]]
      exact ⟨hc_l2 N_c (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩),
        hc_h1 N_c (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)⟩
    · rw [fineGridCount_apply] at hklt
      have hdiv : k / β_τ < N_c := Nat.div_lt_of_lt_mul hklt
      let θ : ℝ := ((k % β_τ : ℕ) : ℝ) / (β_τ : ℝ)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr <|
        (div_le_one (Nat.cast_pos.mpr hβ)).mpr <| Nat.cast_le.mpr (Nat.mod_lt k hβ).le
      rw [show step2Interp β_τ u_c k = (1 - θ) • u_c (k / β_τ) + θ • u_c (k / β_τ + 1) from
        funext fun _ ↦ by simp [step2Interp_apply, θ]]
      have hl2 := gridL2Norm_add_le hh.le ((1 - θ) • u_c (k / β_τ)) (θ • u_c (k / β_τ + 1))
      have hh1 := gridH1Seminorm_add_le hh.le ((1 - θ) • u_c (k / β_τ)) (θ • u_c (k / β_τ + 1))
      rw [gridL2Norm_smul, gridL2Norm_smul, abs_of_nonneg hθ1, abs_of_nonneg hθ0] at hl2
      rw [gridH1Seminorm_smul, gridH1Seminorm_smul, abs_of_nonneg hθ1, abs_of_nonneg hθ0] at hh1
      have hq0 := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hdiv.le⟩
      have hq1 := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hdiv⟩
      exact ⟨by linarith only [hl2, mul_le_mul_of_nonneg_left (hc_l2 _ hq0) hθ1,
          mul_le_mul_of_nonneg_left (hc_l2 _ hq1) hθ0],
        by linarith only [hh1, mul_le_mul_of_nonneg_left (hc_h1 _ hq0) hθ1,
          mul_le_mul_of_nonneg_left (hc_h1 _ hq1) hθ0]⟩
  have hu_max := (gridMaxNorm_le_l2_add_h1 hL (u_f k)).trans (add_le_add
    (mul_le_mul_of_nonneg_left hu_l2_h1.1 (by positivity))
    (mul_le_mul_of_nonneg_left hu_l2_h1.2 (by positivity)))
  have hw_l2 : h * gridL2Norm h (w_f k) ≤ 3 * Real.sqrt (E₀ / μ) :=
    hw_k ▸ (gridL2Norm_compactSecondDiff_le hL (u_f k)).trans
      (mul_le_mul_of_nonneg_left hu_l2_h1.2 (by norm_num))
  have hw_max : h ^ 2 * gridMaxNorm (w_f k) ≤ 3 * Real.sqrt L * Real.sqrt (E₀ / μ) := by
    have hh_le_L : spatialStep L M ≤ L := (spatialStep_apply L M).symm ▸
      div_le_self hL.le (Nat.one_le_cast.mpr (NeZero.pos M))
    have hsq : h ^ 2 * ((1 / Real.sqrt h) * gridL2Norm h (w_f k)) =
        Real.sqrt h * (h * gridL2Norm h (w_f k)) := by
      have h2 := (Real.sqrt_pos.mpr hh).ne'
      rw [show h ^ 2 = Real.sqrt h ^ 2 * h by rw [Real.sq_sqrt hh.le]; ring]; field_simp [h2]
    exact ((mul_le_mul_of_nonneg_left (gridMaxNorm_le_inv_sqrt_gridL2Norm hh (w_f k))
      (sq_nonneg h)).trans_eq hsq).trans ((mul_le_mul (Real.sqrt_le_sqrt hh_le_L) hw_l2
      (mul_nonneg hh.le (gridL2Norm_nonneg h _)) (Real.sqrt_nonneg L)).trans_eq (by ring))
  exact ⟨hu_l2_h1.1, hu_l2_h1.2, hu_max, hw_l2, hw_max⟩

private lemma abs_gridInner_mul_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (a b c : ZMod M → ℝ) :
    |gridInner h (fun p ↦ a p * b p) c| ≤ gridMaxNorm c * gridL2Norm h a * gridL2Norm h b := by
  have hab : |gridInner h (fun p ↦ a p * b p) c| ≤
      gridMaxNorm c * gridInner h (fun p ↦ |a p|) (fun p ↦ |b p|) := by
    rw [gridInner_apply, gridInner_apply, abs_mul, abs_of_nonneg hh]
    have hsum : |∑ p : ZMod M, (a p * b p) * c p| ≤
        ∑ p : ZMod M, gridMaxNorm c * (|a p| * |b p|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
        rw [abs_mul, abs_mul, mul_comm (gridMaxNorm c)]
        exact mul_le_mul_of_nonneg_left (abs_apply_le_gridMaxNorm c p) (by positivity))
    rw [← Finset.mul_sum] at hsum; exact (mul_le_mul_of_nonneg_left hsum hh).trans_eq (by ring)
  have hcs := abs_gridInner_le hh (fun p ↦ |a p|) (fun p ↦ |b p|)
  have hn (x : ZMod M → ℝ) : gridL2Norm h (fun p ↦ |x p|) = gridL2Norm h x := by
    simp only [gridL2Norm_apply, gridInner_apply, abs_mul_abs_self]
  rw [hn a, hn b] at hcs
  nlinarith only [hab, (le_abs_self (gridInner h (fun p ↦ |a p|) (fun p ↦ |b p|))).trans hcs,
    gridMaxNorm_nonneg c]

private lemma gridL2Norm_mul_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M] (a b : ZMod M → ℝ) :
    gridL2Norm h (fun p ↦ a p * b p) ≤ gridMaxNorm a * gridL2Norm h b := by
  have hsum : ∑ p : ZMod M, (a p * b p) * (a p * b p) ≤
      gridMaxNorm a ^ 2 * ∑ p : ZMod M, b p * b p := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
    have h1 : a p ^ 2 ≤ gridMaxNorm a ^ 2 := by
      rw [← sq_abs (a p), ← sq_abs (gridMaxNorm a)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_apply_le_gridMaxNorm a p).trans_eq (abs_of_nonneg (gridMaxNorm_nonneg a)).symm) 2
    nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_self_nonneg (b p))]
  have hsq : gridL2Norm h (fun p ↦ a p * b p) ^ 2 ≤ (gridMaxNorm a * gridL2Norm h b) ^ 2 := by
    rw [gridL2Norm_sq hh, mul_pow, gridL2Norm_sq hh, gridInner_apply, gridInner_apply]
    linarith [mul_le_mul_of_nonneg_left hsum hh]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (gridMaxNorm_nonneg a) (gridL2Norm_nonneg h b)))

private lemma gridL2Norm_advectionPsi_bound {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (v z : ZMod M → ℝ) :
    gridL2Norm h (advectionPsi h v z) ≤ (2 / 3 : ℝ) * gridMaxNorm v * gridH1Seminorm h z +
      (1 / 3 : ℝ) * gridMaxNorm z * gridH1Seminorm h v := by
  have hsm (s : (ZMod M → ℝ) → ZMod M → ℝ) (f : ZMod M ≃ ZMod M)
      (hs : ∀ w p, s w p = w (f p)) : gridMaxNorm (s z) = gridMaxNorm z :=
    le_antisymm ((gridMaxNorm_le_iff _).mpr fun p ↦ by rw [hs]; exact abs_apply_le_gridMaxNorm z _)
      ((gridMaxNorm_le_iff _).mpr fun p ↦ by
        simpa only [hs, Equiv.apply_symm_apply] using abs_apply_le_gridMaxNorm (s z) (f.symm p))
  have h1' := (gridL2Norm_mul_le hh v (centerDiffX h z)).trans
    (mul_le_mul_of_nonneg_left (gridL2Norm_centerDiffX_le_gridH1Seminorm hh z)
      (gridMaxNorm_nonneg v))
  have h2 := gridL2Norm_mul_le hh (shiftPlus z) (forwardDiffX h v)
  rw [hsm shiftPlus (Equiv.addRight 1) shiftPlus_apply,
    gridL2Norm_forwardDiffX_eq_gridH1Seminorm] at h2
  have h3 := gridL2Norm_mul_le hh (shiftMinus z) (backwardDiffX h v)
  have hb : gridL2Norm h (backwardDiffX h v) = gridH1Seminorm h v := by
    rw [gridH1Seminorm_apply, gridL2Norm_apply, gridH1Inner_apply, gridInner_apply]
  rw [hsm shiftMinus (Equiv.subRight 1) shiftMinus_apply, hb] at h3
  rw [show advectionPsi h v z = (2 / 3 : ℝ) • (fun p ↦ v p * centerDiffX h z p) +
      (1 / 6 : ℝ) • (fun p ↦ shiftPlus z p * forwardDiffX h v p) +
      (1 / 6 : ℝ) • (fun p ↦ shiftMinus z p * backwardDiffX h v p) from funext fun p ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [three_mul_advectionPsi_apply h v z p]]
  refine (gridL2Norm_add_le hh _ _).trans ((add_le_add_left (gridL2Norm_add_le hh _ _) _).trans ?_)
  rw [gridL2Norm_smul, gridL2Norm_smul, gridL2Norm_smul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  linarith only [h1', h2, h3]

/-- Explicit Step III $L^2$ stability growth rate constant depending solely on `μ`, `L`, and
an initial energy upper bound `E₀`. -/
noncomputable def step3L2StabilityRate (μ L E₀ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (Real.sqrt E₀ / Real.sqrt L + Real.sqrt L * Real.sqrt (E₀ / μ) / 2) /
      Real.sqrt μ +
    (4 / 3 : ℝ) * (1 / Real.sqrt L + Real.sqrt L / (2 * Real.sqrt μ)) * Real.sqrt (E₀ / μ) +
    Real.sqrt L * Real.sqrt (E₀ / μ) / (2 * Real.sqrt μ) + 1 / 4

/-- Unfolding identity for `step3L2StabilityRate`. -/
theorem step3L2StabilityRate_def (μ L : ℝ) :
    step3L2StabilityRate μ L = fun E₀ ↦
      (2 / 3 : ℝ) * (Real.sqrt E₀ / Real.sqrt L + Real.sqrt L * Real.sqrt (E₀ / μ) / 2) /
          Real.sqrt μ +
        (4 / 3 : ℝ) * (1 / Real.sqrt L + Real.sqrt L / (2 * Real.sqrt μ)) * Real.sqrt (E₀ / μ) +
        Real.sqrt L * Real.sqrt (E₀ / μ) / (2 * Real.sqrt μ) + 1 / 4 := by rfl

/-- Evaluation of `step3L2StabilityRate`. -/
@[simp]
theorem step3L2StabilityRate_apply (μ L E₀ : ℝ) :
    step3L2StabilityRate μ L E₀ =
      (2 / 3 : ℝ) * (Real.sqrt E₀ / Real.sqrt L + Real.sqrt L * Real.sqrt (E₀ / μ) / 2) /
          Real.sqrt μ +
        (4 / 3 : ℝ) * (1 / Real.sqrt L + Real.sqrt L / (2 * Real.sqrt μ)) * Real.sqrt (E₀ / μ) +
        Real.sqrt L * Real.sqrt (E₀ / μ) / (2 * Real.sqrt μ) + 1 / 4 := by rfl

/-- Strict positivity of `step3L2StabilityRate`. -/
theorem step3L2StabilityRate_pos (μ L E₀ : ℝ) : 0 < step3L2StabilityRate μ L E₀ := by
  rw [step3L2StabilityRate_apply]; positivity

private lemma step3_l2_one_step {μ lam a L T E₀ : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 0 < T)
    {M N_c β_τ : ℕ} [NeZero M] (hNc : 0 < N_c) (hβ : 0 < β_τ)
    {φ : ℝ → ℝ} {u_c w_c u_f w_f : ℕ → ZMod M → ℝ}
    (hsol : IsStep1Solution μ lam a L T M N_c φ u_c w_c)
    (hE₀ : initialDiscreteEnergy μ L hL (sampleSpatial a L M φ) ≤ E₀)
    (hstep2 : IsStep2Solution L M N_c β_τ u_c u_f w_f)
    {ζ : ZMod M → ℝ} {r_hat ε σ : ℕ → ZMod M → ℝ}
    (hpert : IsStep3PerturbationDiff μ lam L T M N_c β_τ u_f w_f ζ r_hat ε σ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (fineGridCount N_c β_τ)) :
    let h := spatialStep L M; let τ_f := fineTimeStep T N_c β_τ
    (1 / (2 * τ_f)) * (gridL2Norm h (ε k) ^ 2 - gridL2Norm h (ε (k - 1)) ^ 2) ≤
      step3L2StabilityRate μ L E₀ * (gridL2Norm h (ε k) ^ 2 + gridL2Norm h (ε (k - 1)) ^ 2) +
        (1 / 2 : ℝ) * gridL2Norm h (r_hat k) ^ 2 := by
  intro h τ_f; have hh := spatialStep_pos hL M
  have hτ : τ_f ≠ 0 := by
    dsimp [τ_f]; rw [fineTimeStep_apply]
    exact (div_pos hT (Nat.cast_pos.mpr (Nat.mul_pos hβ hNc))).ne'
  rw [isStep3PerturbationDiff_iff] at hpert
  have hk_m : k ∈ Finset.Icc 0 (fineGridCount N_c β_τ) :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hk).2⟩
  have hk1_m : k - 1 ∈ Finset.Icc 0 (fineGridCount N_c β_τ) :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.sub_le _ 1).trans (Finset.mem_Icc.mp hk).2⟩
  have hσk := (eq_compactSecondDiff_iff hL _ _).mpr (hpert.2.1 k hk_m)
  have hσk1 := (eq_compactSecondDiff_iff hL _ _).mpr (hpert.2.1 (k - 1) hk1_m)
  set z := timeAvg ε k; set y := (helmholtzCompactEquiv μ L hμ.le hL M).symm z
  set Ky := compactSecondDiff L hL M y
  have hy_eq : y - μ • Ky = z := by
    simpa only [helmholtzCompactEquiv_apply] using
      (helmholtzCompactEquiv μ L hμ.le hL M).apply_symm_apply z
  have havg_f (f : ℕ → ZMod M → ℝ) : timeAvg f k = (1 / 2 : ℝ) • (f k + f (k - 1)) :=
    funext fun _ ↦ by simp [timeAvg_apply]
  have hdt_σ : timeDiff τ_f σ k = compactSecondDiff L hL M (timeDiff τ_f ε k) := by
    have hd (f : ℕ → ZMod M → ℝ) : timeDiff τ_f f k = (1 / τ_f) • (f k - f (k - 1)) :=
      funext fun _ ↦ by simp [timeDiff_apply]
    rw [hd σ, hd ε, map_smul, map_sub, hσk, hσk1]
  have havg_σ : timeAvg σ k = compactSecondDiff L hL M z := by
    dsimp [z]; rw [havg_f σ, havg_f ε, map_smul, map_add, hσk, hσk1]
  have hres : r_hat k = timeDiff τ_f ε k - μ • timeDiff τ_f σ k +
      advectionPsi h (timeAvg u_f k) z - (h ^ 2 / 2) • advectionPsi h (timeAvg w_f k) z +
      centerDiffX h z - (h ^ 2 / 6) • centerDiffX h (timeAvg σ k) - lam • timeAvg σ k := by
    ext p; have hp := (hpert.1 k hk p).symm; simp only [linearStepResidual_apply] at hp
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hp
  have hKy_y : gridInner h Ky y = -compactSliceEnergy h y Ky := (compactSecondDiff_inner_eq hL y).1
  have hcd_Ky : gridInner h (centerDiffX h Ky) y = 0 := (compactSecondDiff_inner_eq hL y).2
  have hcd_lin : centerDiffX h z = centerDiffX h y - μ • centerDiffX h Ky := by
    ext p; rw [← hy_eq]
    simp only [centerDiffX_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ht1 : gridInner h (timeDiff τ_f ε k - μ • timeDiff τ_f σ k) y =
      (1 / (2 * τ_f)) * (gridL2Norm h (ε k) ^ 2 - gridL2Norm h (ε (k - 1)) ^ 2) := by
    rw [hdt_σ, helmholtzCompactEquiv_symm_inner_eq, gridInner_timeDiff_timeAvg hh.le hτ]
  have ht_cd : gridInner h (centerDiffX h z) y = 0 := by
    rw [hcd_lin, gridInner_sub_left, gridInner_smul_left, gridInner_centerDiffX_self hh.ne',
      hcd_Ky, mul_zero, sub_zero]
  have ht_cdK : gridInner h (centerDiffX h (timeAvg σ k)) y = 0 := by
    rw [havg_σ, centerDiffX_compactSecondDiff_comm hL z,
      gridInner_compactSecondDiff_symm hL (centerDiffX h z) y, hcd_lin, gridInner_sub_left,
      gridInner_smul_left, gridInner_centerDiffX_self hh.ne' Ky, mul_zero, sub_zero,
      gridInner_centerDiffX_skew hh.ne', gridInner_comm h y, hcd_Ky, neg_zero]
  have ht_lam : 0 ≤ -lam * gridInner h (timeAvg σ k) y := by
    rw [havg_σ, gridInner_compactSecondDiff_symm hL z y, ← hy_eq, gridInner_sub_left,
      gridInner_smul_left, gridInner_comm h y, hKy_y, ← gridL2Norm_sq hh.le,
      show -lam * (-compactSliceEnergy h y Ky - μ * gridL2Norm h Ky ^ 2) =
        lam * (compactSliceEnergy h y Ky + μ * gridL2Norm h Ky ^ 2) by ring]
    exact mul_nonneg hlam (add_nonneg (compactSliceEnergy_nonneg hh _ _) (by positivity))
  have hadv_eq (v : ZMod M → ℝ) :
      gridInner h (advectionPsi h v z) y = μ * gridInner h Ky (advectionPsi h v y) := by
    rw [show advectionPsi h v z = advectionPsi h v y - μ • advectionPsi h v Ky from funext fun p ↦
        by rw [← hy_eq]; simp only [advectionPsi_apply, centerDiffX_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]; ring,
      gridInner_sub_left, gridInner_smul_left, gridInner_advectionPsi_self hh.ne',
      gridInner_advectionPsi_skew hh.ne' v Ky y]; ring
  have hin_res := congrArg (fun f ↦ gridInner h f y) hres
  rw [gridInner_sub_left, gridInner_sub_left, gridInner_add_left, gridInner_sub_left,
    gridInner_add_left, gridInner_smul_left, gridInner_smul_left, gridInner_smul_left, ht1, ht_cd,
    ht_cdK, mul_zero, sub_zero, add_zero, hadv_eq (timeAvg u_f k),
    hadv_eq (timeAvg w_f k)] at hin_res
  let Au := (1 / Real.sqrt L) * Real.sqrt E₀ + (Real.sqrt L / 2) * Real.sqrt (E₀ / μ)
  let Sμ := Real.sqrt (E₀ / μ); let Ky_c := 1 / Real.sqrt L + Real.sqrt L / (2 * Real.sqrt μ)
  have hAu : 0 ≤ Au := by dsimp [Au]; positivity
  have hSμ : 0 ≤ Sμ := Real.sqrt_nonneg _; have hKy_c : 0 ≤ Ky_c := by dsimp [Ky_c]; positivity
  have hz_nn := gridL2Norm_nonneg h z
  obtain ⟨hy_l2, hy_h1, hy_max, hKy_l2, hcKy⟩ := helmholtzCompactEquiv_symm_bounds hμ hL z
  have b_k := step2_apriori_bounds hμ hlam hL hT hNc hβ hsol hE₀ hstep2 hk_m
  have b_k1 := step2_apriori_bounds hμ hlam hL hT hNc hβ hsol hE₀ hstep2 hk1_m
  dsimp only at b_k b_k1
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have huA_h1 : gridH1Seminorm h (timeAvg u_f k) ≤ Sμ := by
    rw [havg_f, gridH1Seminorm_smul, hhalf]; dsimp [Sμ]
    linarith only [gridH1Seminorm_add_le hh.le (u_f k) (u_f (k - 1)), b_k.2.1, b_k1.2.1]
  have huA_max : gridMaxNorm (timeAvg u_f k) ≤ Au := by
    rw [havg_f, gridMaxNorm_smul, hhalf]; dsimp [Au]
    linarith only [gridMaxNorm_add_le (u_f k) (u_f (k - 1)), b_k.2.2.1, b_k1.2.2.1]
  have hwA_l2 : h * gridL2Norm h (timeAvg w_f k) ≤ 3 * Sμ := by
    rw [havg_f, gridL2Norm_smul, hhalf]; dsimp [Sμ]
    linarith only [mul_le_mul_of_nonneg_left
      (gridL2Norm_add_le hh.le (w_f k) (w_f (k - 1))) hh.le, b_k.2.2.2.1, b_k1.2.2.2.1]
  have hwA_max : h ^ 2 * gridMaxNorm (timeAvg w_f k) ≤ 3 * Real.sqrt L * Sμ := by
    rw [havg_f, gridMaxNorm_smul, hhalf]; dsimp [Sμ]
    linarith only [mul_le_mul_of_nonneg_left
      (gridMaxNorm_add_le (w_f k) (w_f (k - 1))) (sq_nonneg h), b_k.2.2.2.2, b_k1.2.2.2.2]
  have hterm_u : |μ * gridInner h Ky (advectionPsi h (timeAvg u_f k) y)| ≤
      2 * ((2 / 3 : ℝ) * Au * (1 / Real.sqrt μ) + (1 / 3 : ℝ) * Ky_c * Sμ) *
        gridL2Norm h z ^ 2 := by
    have hcs := mul_le_mul_of_nonneg_left
      (abs_gridInner_le hh.le Ky (advectionPsi h (timeAvg u_f k) y)) hμ.le
    rw [← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ, ← mul_assoc] at hcs
    have hKyμ : μ * gridL2Norm h Ky ≤ 2 * gridL2Norm h z :=
      (mul_le_mul_of_nonneg_left hKy_l2 hμ.le).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ _ hμ.ne'])
    have hadv := (gridL2Norm_advectionPsi_bound hh.le (timeAvg u_f k) y).trans (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left huA_max (by norm_num)) hy_h1
        (gridH1Seminorm_nonneg h y) (mul_nonneg (by norm_num) hAu))
      (mul_le_mul (mul_le_mul_of_nonneg_left hy_max (by norm_num)) huA_h1
        (gridH1Seminorm_nonneg h _) (mul_nonneg (by norm_num) (mul_nonneg hKy_c hz_nn))))
    exact hcs.trans ((mul_le_mul hKyμ hadv (gridL2Norm_nonneg h _)
      (mul_nonneg zero_le_two hz_nn)).trans_eq (by ring))
  set wA := timeAvg w_f k
  have hterm_w : |(h ^ 2 / 2) * (μ * gridInner h Ky (advectionPsi h wA y))| ≤
      (Real.sqrt L * Sμ / Real.sqrt μ + 2 * Ky_c * Sμ) * gridL2Norm h z ^ 2 := by
    set a6 := gridInner h (fun p ↦ Ky p * centerDiffX h y p) wA
    set b6 := gridInner h (fun p ↦ wA p * centerDiffX h Ky p) y
    have hm1 : gridInner h Ky (fun p ↦ wA p * centerDiffX h y p) = a6 := by
      simp only [a6, gridInner_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hm2 : gridInner h (centerDiffX h Ky) (fun j ↦ wA j * y j) = b6 := by
      simp only [b6, gridInner_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hin_split : gridInner h Ky (advectionPsi h wA y) = (1 / 3 : ℝ) * (a6 - b6) := by
      rw [show advectionPsi h wA y = (1 / 3 : ℝ) • ((fun p ↦ wA p * centerDiffX h y p) +
          centerDiffX h (fun j ↦ wA j * y j)) from funext fun p ↦ by simp [advectionPsi_apply],
        gridInner_smul_right, gridInner_add_right, hm1, gridInner_comm h Ky (centerDiffX h _),
        gridInner_centerDiffX_skew hh.ne', gridInner_comm h (fun j ↦ wA j * y j) _, hm2]; ring
    have h6a : h ^ 2 * |a6| ≤ (6 * Real.sqrt L * Sμ / (μ * Real.sqrt μ)) * gridL2Norm h z ^ 2 :=
      ((mul_le_mul_of_nonneg_left (abs_gridInner_mul_le hh.le Ky (centerDiffX h y) wA)
        (sq_nonneg h)).trans_eq (by ring)).trans ((mul_le_mul hwA_max (mul_le_mul hKy_l2
          ((gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le y).trans hy_h1)
          (gridL2Norm_nonneg h _) (mul_nonneg (by positivity) hz_nn))
          (mul_nonneg (gridL2Norm_nonneg h _) (gridL2Norm_nonneg h _))
          (mul_nonneg (by positivity) hSμ)).trans_eq (by ring))
    have h6b : h ^ 2 * |b6| ≤ (Ky_c * 12 * Sμ / μ) * gridL2Norm h z ^ 2 :=
      ((mul_le_mul_of_nonneg_left (abs_gridInner_mul_le hh.le wA (centerDiffX h Ky) y)
        (sq_nonneg h)).trans_eq (by ring)).trans ((mul_le_mul hy_max (mul_le_mul hwA_l2 hcKy
          (mul_nonneg hh.le (gridL2Norm_nonneg h _)) (mul_nonneg (by norm_num) hSμ))
          (mul_nonneg (mul_nonneg hh.le (gridL2Norm_nonneg h _))
            (mul_nonneg hh.le (gridL2Norm_nonneg h _)))
          (mul_nonneg hKy_c hz_nn)).trans_eq (by ring))
    rw [hin_split, show (h ^ 2 / 2) * (μ * ((1 / 3 : ℝ) * (a6 - b6))) =
        (μ / 6 : ℝ) * (h ^ 2 * a6 - h ^ 2 * b6) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < μ / 6)]
    have hsub : |h ^ 2 * a6 - h ^ 2 * b6| ≤ h ^ 2 * |a6| + h ^ 2 * |b6| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)])
    have hμ_ne := hμ.ne'
    exact (mul_le_mul_of_nonneg_left (hsub.trans (add_le_add h6a h6b)) (by positivity)).trans_eq
      (by field_simp; ring)
  have hr_bd : gridInner h (r_hat k) y ≤
      (1 / 2 : ℝ) * gridL2Norm h (r_hat k) ^ 2 + (1 / 2 : ℝ) * gridL2Norm h z ^ 2 := by
    have h1 := ((le_abs_self _).trans (abs_gridInner_le hh.le (r_hat k) y)).trans
      (mul_le_mul_of_nonneg_left hy_l2 (gridL2Norm_nonneg h _))
    nlinarith only [h1, sq_nonneg (gridL2Norm h (r_hat k) - gridL2Norm h z)]
  have hrate : 2 * step3L2StabilityRate μ L E₀ * gridL2Norm h z ^ 2 =
      2 * ((2 / 3 : ℝ) * Au * (1 / Real.sqrt μ) + (1 / 3 : ℝ) * Ky_c * Sμ) *
          gridL2Norm h z ^ 2 +
        (Real.sqrt L * Sμ / Real.sqrt μ + 2 * Ky_c * Sμ) * gridL2Norm h z ^ 2 +
        (1 / 2 : ℝ) * gridL2Norm h z ^ 2 := by
    rw [step3L2StabilityRate_apply]; dsimp [Au, Sμ, Ky_c]; ring
  linarith only [hin_res, hterm_u, hterm_w, ht_lam, hr_bd, hrate,
    neg_le_abs (μ * gridInner h Ky (advectionPsi h (timeAvg u_f k) y)),
    le_abs_self ((h ^ 2 / 2) * (μ * gridInner h Ky (advectionPsi h wA y))),
    mul_le_mul_of_nonneg_left (gridL2Norm_timeAvg_sq_le hh.le ε k)
      (mul_nonneg zero_le_two (step3L2StabilityRate_pos μ L E₀).le)]

/-- Step III $L^2$-norm perturbation stability with literal $L^2$ initial perturbation data
`‖ζ‖^2`, proved via the inverse Helmholtz-Padé operator `(I - μ K)⁻¹` under the coarse-solution
energy bound and the fine time-step condition `2 * step3L2StabilityRate μ L E₀ * τ_f < 1 / 3`. -/
theorem step3_perturbation_l2_stability {μ lam L T E₀ : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 0 < T) :
    ∃ R_l2 C_l2 : ℝ, 0 < R_l2 ∧ 0 < C_l2 ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c β_τ : ℕ), 0 < N_c → 0 < β_τ →
        2 * R_l2 * fineTimeStep T N_c β_τ < 1 / 3 →
        ∀ {φ : ℝ → ℝ} {u_c w_c u_f w_f : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          initialDiscreteEnergy μ L hL (sampleSpatial a L M φ) ≤ E₀ →
          IsStep2Solution L M N_c β_τ u_c u_f w_f →
          ∀ {ζ : ZMod M → ℝ} {r_hat ε σ : ℕ → ZMod M → ℝ},
            IsStep3PerturbationDiff μ lam L T M N_c β_τ u_f w_f ζ r_hat ε σ →
            ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
              let h := spatialStep L M
              gridL2Norm h (ε k) ^ 2 ≤ C_l2 *
                (∑ n ∈ Finset.Icc 1 k, gridL2Norm h (r_hat n) ^ 2 + gridL2Norm h ζ ^ 2) := by
  let R_l2 := step3L2StabilityRate μ L E₀
  refine ⟨R_l2, Real.exp (6 * R_l2 * T) * max (3 / 2 : ℝ) ((3 / 2 : ℝ) * T),
    step3L2StabilityRate_pos μ L E₀,
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le (by norm_num) (le_max_left _ _)), ?_⟩
  intro a M _ N_c β_τ hNc hβ hstep φ u_c w_c u_f w_f hsol hE₀ hstep2 ζ r_hat ε σ hpert k hk h
  have hNf_pos : 0 < fineGridCount N_c β_τ :=
    (fineGridCount_apply N_c β_τ).symm ▸ Nat.mul_pos hβ hNc
  have hτ : 0 < fineTimeStep T N_c β_τ :=
    (fineTimeStep_apply T N_c β_τ).symm ▸ div_pos hT (Nat.cast_pos.mpr (Nat.mul_pos hβ hNc))
  have hgr := crank_nicolson_step_gronwall hNf_pos (G := fun n ↦ gridL2Norm h (ε n) ^ 2)
    (B := fun n ↦ gridL2Norm h (r_hat n) ^ 2) hτ (fineGridCount_mul_fineTimeStep T hNc hβ).le
    (step3L2StabilityRate_pos μ L E₀).le hstep (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _)
    (fun n hn ↦ step3_l2_one_step hμ hlam hL hT hNc hβ hsol hE₀ hstep2 hpert hn) k hk
  rw [isStep3PerturbationDiff_iff] at hpert; rwa [show ε 0 = ζ from funext hpert.2.2] at hgr

end Papers.arxiv_2601_00193
