module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2605_05430.TelegraphRenewal

/-!
# Closed-Interval Dirichlet Problems for the Symmetric Telegraph Process

Exact solutions and asymptotic regimes for the exit-point distribution and mean exit time of the
one-dimensional symmetric telegraph process on a closed interval `[a, b]` under standard Lean
axioms.

## Main declarations

* `hasDerivAt_telegraphExitUpperProbUncond_symm`,
  `hasDerivAt_deriv_telegraphExitUpperProbUncond_symm`,
  `hasDerivAt_telegraphMeanExitTimeUncond_symm`,
  `hasDerivAt_deriv_telegraphMeanExitTimeUncond_symm`.
* `symmTelegraphMat`, `symmTelegraphMat_sq`, `exp_smul_symmTelegraphMat`,
  `symmTelegraph_exitUpperProb_general_sol`, `symmTelegraph_meanExitTime_general_sol`.
* `telegraphExitUpperProb_symm_zero`, `telegraphExitUpperProb_symm_one`,
  `telegraphExitUpperProbUncond_symm`, `telegraphExitUpperProb_symm_zero_left`.
* `telegraphMeanExitTime_symm_zero`, `telegraphMeanExitTime_symm_one`,
  `telegraphMeanExitTimeUncond_symm`.
* `tendsto_telegraphExitUpperProb_symm_zero_velocity_atTop`,
  `tendsto_telegraphExitUpperProb_symm_one_velocity_atTop`,
  `tendsto_telegraphExitUpperProbUncond_symm_velocity_atTop`,
  `tendsto_telegraphMeanExitTime_symm_zero_velocity_atTop`,
  `tendsto_telegraphMeanExitTime_symm_one_velocity_atTop`,
  `tendsto_telegraphMeanExitTimeUncond_symm_velocity_atTop`.
* `tendsto_telegraphExitUpperProb_symm_zero_rate_atTop`,
  `tendsto_telegraphExitUpperProb_symm_one_rate_atTop`,
  `tendsto_telegraphExitUpperProbUncond_symm_rate_atTop`,
  `tendsto_telegraphMeanExitTime_symm_zero_rate_atTop`,
  `tendsto_telegraphMeanExitTime_symm_one_rate_atTop`,
  `tendsto_telegraphMeanExitTimeUncond_symm_rate_atTop`.
* `tendsto_telegraphExitUpperProb_symm_zero_hydrodynamic`,
  `tendsto_telegraphExitUpperProb_symm_one_hydrodynamic`,
  `tendsto_telegraphExitUpperProbUncond_symm_hydrodynamic`,
  `tendsto_telegraphMeanExitTime_symm_zero_hydrodynamic`,
  `tendsto_telegraphMeanExitTime_symm_one_hydrodynamic`,
  `tendsto_telegraphMeanExitTimeUncond_symm_hydrodynamic`.

## Source correspondence

Formalizes Section 2 of `arXiv:2605.05430`:
* `\label{uode}`, `\label{hode}`: second-order Laplace and Poisson ODEs for `u` and `h`.
* `\label{matrixformu}`, `\label{ujgeneralsol}`, `\label{matrixformh}`, `\label{hgeneralsol}`:
  nilpotent generator matrix `symmTelegraphMat`, matrix exponential `I + x • A`, and variation-of-
  constants general solutions.
* `\label{thm1}`, `\label{u_0sol}`, `\label{u_1sol}`, `\label{u_totsol}`, `\label{remarkab}`:
  `telegraphExitUpperProb_symm_zero`, `telegraphExitUpperProb_symm_one`,
  `telegraphExitUpperProbUncond_symm`, `telegraphExitUpperProb_symm_zero_left`.
* `\label{thm:fring}`, `\label{got1}`, `\label{got2}`, `\label{got3}`:
  `telegraphMeanExitTime_symm_zero`, `telegraphMeanExitTime_symm_one`,
  `telegraphMeanExitTimeUncond_symm`.
* Large-velocity (`c → +∞`), high-switching-rate (`λ → +∞`), and hydrodynamic
  (`c, λ → +∞`, `λ / c^2 → 1`, `\label{introd:u_totsollim}`, `\label{introd:got3limit}`) limits.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

/-! ### 1. Second-Order ODEs for Unconditional Exit Probability and Mean Exit Time -/

section UncondSecondOrderODEs

/-- Interior first derivative of the unconditional upper-exit probability `u` for the symmetric
telegraph process on `(a, b)`: `u'(x) = (lam / c) * (u₀ x - u₁ x)`. -/
theorem hasDerivAt_telegraphExitUpperProbUncond_symm {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (telegraphExitUpperProbUncond a b c c lam lam)
      ((lam / c) * (telegraphExitUpperProb a b c c lam lam 0 x -
        telegraphExitUpperProb a b c c lam lam 1 x)) x := by
  have hd₀ := hasDerivAt_telegraphExitUpperProb_zero hab hc hc hlam hlam hx
  have hd₁ := hasDerivAt_telegraphExitUpperProb_one hab hc hc hlam hlam hx
  have hfun : telegraphExitUpperProbUncond a b c c lam lam =
      fun y ↦ (telegraphExitUpperProb a b c c lam lam 0 y +
        telegraphExitUpperProb a b c c lam lam 1 y) / 2 :=
    funext fun y ↦ telegraphExitUpperProbUncond_def a b c c lam lam y
  rw [hfun]
  convert (hd₀.add hd₁).div_const 2 using 1
  ring

/-- Second-order Laplace ODE for the unconditional upper-exit probability `u` on `(a, b)`:
`u''(x) = 0`. -/
theorem hasDerivAt_deriv_telegraphExitUpperProbUncond_symm {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (deriv (telegraphExitUpperProbUncond a b c c lam lam)) 0 x := by
  have hev : deriv (telegraphExitUpperProbUncond a b c c lam lam) =ᶠ[𝓝 x]
      fun y ↦ (lam / c) * (telegraphExitUpperProb a b c c lam lam 0 y -
        telegraphExitUpperProb a b c c lam lam 1 y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_telegraphExitUpperProbUncond_symm hab hc hlam hy).deriv
  have hd₀ := hasDerivAt_telegraphExitUpperProb_zero hab hc hc hlam hlam hx
  have hd₁ := hasDerivAt_telegraphExitUpperProb_one hab hc hc hlam hlam hx
  refine (((hd₀.sub hd₁).const_mul (lam / c)).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Interior first derivative of the unconditional mean exit time `h` for the symmetric telegraph
process on `(a, b)`: `h'(x) = (lam / c) * (h₀ x - h₁ x)`. -/
theorem hasDerivAt_telegraphMeanExitTimeUncond_symm {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (telegraphMeanExitTimeUncond a b c c lam lam)
      ((lam / c) * (telegraphMeanExitTime a b c c lam lam 0 x -
        telegraphMeanExitTime a b c c lam lam 1 x)) x := by
  have hd₀ := hasDerivAt_telegraphMeanExitTime_zero hab hc hc hlam hlam hx
  have hd₁ := hasDerivAt_telegraphMeanExitTime_one hab hc hc hlam hlam hx
  have hfun : telegraphMeanExitTimeUncond a b c c lam lam =
      fun y ↦ (telegraphMeanExitTime a b c c lam lam 0 y +
        telegraphMeanExitTime a b c c lam lam 1 y) / 2 :=
    funext fun y ↦ telegraphMeanExitTimeUncond_def a b c c lam lam y
  rw [hfun]
  convert (hd₀.add hd₁).div_const 2 using 1
  ring

/-- Second-order Poisson ODE for the unconditional mean exit time `h` on `(a, b)`:
`h''(x) = -2 * lam / c ^ 2`. -/
theorem hasDerivAt_deriv_telegraphMeanExitTimeUncond_symm {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (deriv (telegraphMeanExitTimeUncond a b c c lam lam))
      (-(2 * lam / c ^ 2)) x := by
  have hev : deriv (telegraphMeanExitTimeUncond a b c c lam lam) =ᶠ[𝓝 x]
      fun y ↦ (lam / c) * (telegraphMeanExitTime a b c c lam lam 0 y -
        telegraphMeanExitTime a b c c lam lam 1 y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_telegraphMeanExitTimeUncond_symm hab hc hlam hy).deriv
  have hd₀ := hasDerivAt_telegraphMeanExitTime_zero hab hc hc hlam hlam hx
  have hd₁ := hasDerivAt_telegraphMeanExitTime_one hab hc hc hlam hlam hx
  refine (((hd₀.sub hd₁).const_mul (lam / c)).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hc.ne']
  ring

end UncondSecondOrderODEs

/-! ### 2. Generator Matrix, Nilpotency, Matrix Exponential, and General Solutions -/

section SymmGeneratorAndMatrixExp

/-- The `2 × 2` coefficient matrix `A` for the symmetric 1D telegraph first-order ODE system:
`A = [[lam / c, -(lam / c)], [lam / c, -(lam / c)]]`. -/
@[expose] def symmTelegraphMat (c lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then lam / c else -(lam / c)

theorem symmTelegraphMat_def (c lam : ℝ) :
    symmTelegraphMat c lam = Matrix.of fun _ j ↦ if j = 0 then lam / c else -(lam / c) := rfl

@[simp, grind =]
theorem symmTelegraphMat_apply (c lam : ℝ) (i j : Fin 2) :
    symmTelegraphMat c lam i j = if j = 0 then lam / c else -(lam / c) := rfl

/-- The symmetric telegraph generator matrix `symmTelegraphMat c lam` is nilpotent of index `2`. -/
theorem symmTelegraphMat_sq (c lam : ℝ) : symmTelegraphMat c lam ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Closed-form matrix exponential for the nilpotent symmetric telegraph generator:
`exp (x • A) = 1 + x • A`. -/
theorem exp_smul_symmTelegraphMat (c lam x : ℝ) :
    NormedSpace.exp (x • symmTelegraphMat c lam) = 1 + x • symmTelegraphMat c lam := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hpow : ∀ n : ℕ, (x • symmTelegraphMat c lam) ^ (n + 2) = 0 := fun n ↦ by
    rw [pow_add, smul_pow x (symmTelegraphMat c lam) 2, symmTelegraphMat_sq, smul_zero, mul_zero]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, pow_zero, pow_one]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 m, hpow m, smul_zero]

/-- Matrix-exponential general solution `exp (x • A) *ᵥ ![κ₀, κ₁]` to the homogeneous symmetric
telegraph ODE system (`\label{ujgeneralsol}`). -/
theorem symmTelegraph_exitUpperProb_general_sol (c lam κ₀ κ₁ x : ℝ) :
    (NormedSpace.exp (x • symmTelegraphMat c lam)).mulVec ![κ₀, κ₁] 0 =
      κ₀ + (κ₀ - κ₁) * (lam * x / c) ∧
    (NormedSpace.exp (x • symmTelegraphMat c lam)).mulVec ![κ₀, κ₁] 1 =
      κ₁ + (κ₀ - κ₁) * (lam * x / c) := by
  rw [exp_smul_symmTelegraphMat]
  constructor <;>
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Variation-of-constants general solution `exp ((x - a) • A) *ᵥ ![κ₀, κ₁] +
∫ y in a..x, exp ((x - y) • A) *ᵥ ![-1 / c, 1 / c]` to the nonhomogeneous symmetric mean-exit-time
ODE system (`\label{hgeneralsol}`). -/
theorem symmTelegraph_meanExitTime_general_sol {c : ℝ} (hc : c ≠ 0) (lam a κ₀ κ₁ x : ℝ) :
    let v : Fin 2 → ℝ :=
      (NormedSpace.exp ((x - a) • symmTelegraphMat c lam)).mulVec ![κ₀, κ₁] +
        ∫ y in a..x, (NormedSpace.exp ((x - y) • symmTelegraphMat c lam)).mulVec ![-1 / c, 1 / c]
    v 0 = κ₀ + (lam * κ₀ - lam * κ₁ - 1) * ((x - a) / c) - lam * ((x - a) / c) ^ 2 ∧
    v 1 = κ₁ + (lam * κ₀ - lam * κ₁ + 1) * ((x - a) / c) - lam * ((x - a) / c) ^ 2 := by
  dsimp only
  have hhom :
      (NormedSpace.exp ((x - a) • symmTelegraphMat c lam)).mulVec ![κ₀, κ₁] 0 =
        κ₀ + (κ₀ - κ₁) * (lam * (x - a) / c) ∧
      (NormedSpace.exp ((x - a) • symmTelegraphMat c lam)).mulVec ![κ₀, κ₁] 1 =
        κ₁ + (κ₀ - κ₁) * (lam * (x - a) / c) :=
    symmTelegraph_exitUpperProb_general_sol c lam κ₀ κ₁ (x - a)
  have hint_ev :
      (fun y : ℝ ↦ (NormedSpace.exp ((x - y) • symmTelegraphMat c lam)).mulVec ![-1 / c, 1 / c]) =
      fun y : ℝ ↦
        ![-(1 / c) - 2 * lam * (x - y) / c ^ 2, 1 / c - 2 * lam * (x - y) / c ^ 2] := by
    ext y i
    rw [exp_smul_symmTelegraphMat]
    fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hc]
      ring
  have hcont : Continuous
      (fun y : ℝ ↦ ![-(1 / c) - 2 * lam * (x - y) / c ^ 2,
        1 / c - 2 * lam * (x - y) / c ^ 2]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> fun_prop
  have hint_val :
      (∫ y in a..x,
        (NormedSpace.exp ((x - y) • symmTelegraphMat c lam)).mulVec ![-1 / c, 1 / c]) =
      ![-(x - a) / c - lam * ((x - a) / c) ^ 2, (x - a) / c - lam * ((x - a) / c) ^ 2] := by
    rw [hint_ev]
    ext i
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).intervalIntegral_comp_comm
        (hcont.intervalIntegrable (μ := volume) a x)
    dsimp only [ContinuousLinearMap.proj_apply] at hproj
    rw [← hproj]
    have hq_deriv : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ lam * ((x - t) / c) ^ 2)
        (-(2 * lam * (x - y) / c ^ 2)) y := by
      intro y
      have hlin : HasDerivAt (fun t : ℝ ↦ (x - t) * c⁻¹) (-c⁻¹) y := by
        simpa using ((hasDerivAt_const y x).sub (hasDerivAt_id y)).mul_const c⁻¹
      refine ((hlin.pow 2).const_mul lam).congr_deriv ?_
      simp
      ring
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have hd : ∀ y ∈ Set.uIcc a x, HasDerivAt
          (fun t : ℝ ↦ -(t / c) + lam * ((x - t) / c) ^ 2)
          (-(1 / c) - 2 * lam * (x - y) / c ^ 2) y := fun y _ ↦ by
        refine ((((hasDerivAt_id y).div_const c).neg).add (hq_deriv y)).congr_deriv ?_
        ring
      have hc0 : Continuous (fun y : ℝ ↦ -(1 / c) - 2 * lam * (x - y) / c ^ 2) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc0.intervalIntegrable a x)]
      field_simp [hc]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hd : ∀ y ∈ Set.uIcc a x, HasDerivAt
          (fun t : ℝ ↦ t / c + lam * ((x - t) / c) ^ 2)
          (1 / c - 2 * lam * (x - y) / c ^ 2) y := fun y _ ↦ by
        refine (((hasDerivAt_id y).div_const c).add (hq_deriv y)).congr_deriv ?_
        ring
      have hc1 : Continuous (fun y : ℝ ↦ 1 / c - 2 * lam * (x - y) / c ^ 2) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable a x)]
      field_simp [hc]
      ring
  rw [hint_val]
  constructor
  · simp only [Pi.add_apply, hhom.1, Matrix.cons_val_zero]
    field_simp [hc]
    ring
  · simp only [Pi.add_apply, hhom.2, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hc]
    ring

end SymmGeneratorAndMatrixExp

/-! ### 3. Exact Closed-Form Solutions (Theorems 1 and 2) -/

section SymmDirichletSolutions

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt g 0 x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : g x = g y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hlt
      (hg.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (fun w hw ↦ hd w ⟨lt_of_le_of_lt hx.1 hw.1, lt_of_lt_of_le hw.2 hy.2⟩)
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne') |>
      sub_eq_zero.mp |>.symm

private lemma eq_zero_of_symm_hom_bvp {a b k : ℝ} (hab : a < b) (hk : 0 < k) {e₀ e₁ : ℝ → ℝ}
    (hc₀ : ContinuousOn e₀ (Set.Icc a b)) (hc₁ : ContinuousOn e₁ (Set.Icc a b))
    (hd₀ : ∀ x ∈ Set.Ioo a b, HasDerivAt e₀ (k * (e₀ x - e₁ x)) x)
    (hd₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt e₁ (k * (e₀ x - e₁ x)) x)
    (hb₀ : e₀ b = 0) (ha₁ : e₁ a = 0) :
    ∀ x ∈ Set.Icc a b, e₀ x = 0 ∧ e₁ x = 0 := by
  have hd_diff : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t ↦ e₀ t - e₁ t) 0 x := fun x hx ↦
    ((hd₀ x hx).sub (hd₁ x hx)).congr_deriv (sub_self _)
  set C : ℝ := e₀ a - e₁ a
  have hdiff_eq : ∀ x ∈ Set.Icc a b, e₀ x - e₁ x = C := fun x hx ↦
    eq_of_continuousOn_Icc_of_hasDerivAt_zero (hc₀.sub hc₁) hd_diff hx ⟨le_rfl, hab.le⟩
  have he₀_lin : ∀ x ∈ Set.Icc a b, e₀ x = k * C * (x - b) := by
    intro x hx
    have hconst : e₀ x - k * C * (x - b) = e₀ b - k * C * (b - b) := by
      refine eq_of_continuousOn_Icc_of_hasDerivAt_zero
        (hc₀.sub (by fun_prop : Continuous fun t : ℝ ↦ k * C * (t - b)).continuousOn)
        (fun z hz ↦ ?_) hx ⟨hab.le, le_rfl⟩
      have hlin : HasDerivAt (fun t : ℝ ↦ k * C * (t - b)) (k * C) z := by
        simpa using ((hasDerivAt_id z).sub_const b).const_mul (k * C)
      refine ((hd₀ z hz).sub hlin).congr_deriv ?_
      rw [hdiff_eq z (Set.Ioo_subset_Icc_self hz)]
      ring
    linarith [hb₀]
  have he₁_lin : ∀ x ∈ Set.Icc a b, e₁ x = k * C * (x - a) := by
    intro x hx
    have hconst : e₁ x - k * C * (x - a) = e₁ a - k * C * (a - a) := by
      refine eq_of_continuousOn_Icc_of_hasDerivAt_zero
        (hc₁.sub (by fun_prop : Continuous fun t : ℝ ↦ k * C * (t - a)).continuousOn)
        (fun z hz ↦ ?_) hx ⟨le_rfl, hab.le⟩
      have hlin : HasDerivAt (fun t : ℝ ↦ k * C * (t - a)) (k * C) z := by
        simpa using ((hasDerivAt_id z).sub_const a).const_mul (k * C)
      refine ((hd₁ z hz).sub hlin).congr_deriv ?_
      rw [hdiff_eq z (Set.Ioo_subset_Icc_self hz)]
      ring
    linarith [ha₁]
  have hC_zero : C = 0 := by
    have ha0 := he₀_lin a ⟨le_rfl, hab.le⟩
    have hprod : C * (1 + k * (b - a)) = 0 := by
      dsimp only [C] at ha0 ⊢
      linarith [ha₁]
    have hpos : 0 < 1 + k * (b - a) := by nlinarith [sub_pos.mpr hab]
    exact (mul_eq_zero.mp hprod).resolve_right hpos.ne'
  intro x hx
  exact ⟨by simp [he₀_lin x hx, hC_zero], by simp [he₁_lin x hx, hC_zero]⟩

private lemma telegraphExitUpperProb_symm_pair {a b c lam : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    telegraphExitUpperProb a b c c lam lam 0 x = (c + lam * (x - a)) / (c + lam * (b - a)) ∧
    telegraphExitUpperProb a b c c lam lam 1 x = (lam * (x - a)) / (c + lam * (b - a)) := by
  let g₀ : ℝ → ℝ := fun t ↦ (c + lam * (t - a)) / (c + lam * (b - a))
  let g₁ : ℝ → ℝ := fun t ↦ (lam * (t - a)) / (c + lam * (b - a))
  have hden : 0 < c + lam * (b - a) := by nlinarith [sub_pos.mpr hab]
  have hg_diff : ∀ t : ℝ, g₀ t - g₁ t = c / (c + lam * (b - a)) := fun t ↦ by
    dsimp only [g₀, g₁]
    field_simp [hden.ne']
    ring
  have hd_g₀ : ∀ t ∈ Set.Ioo a b, HasDerivAt g₀ ((lam / c) * (g₀ t - g₁ t)) t := by
    intro t _
    have hlin : HasDerivAt g₀ (lam / (c + lam * (b - a))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c + lam * (s - a)) lam t :=
        ((hasDerivAt_const t c).add (((hasDerivAt_id t).sub_const a).const_mul lam)).congr_deriv
          (by ring)
      exact h1.div_const _
    refine hlin.congr_deriv ?_
    rw [hg_diff]
    field_simp [hc.ne', hden.ne']
  have hd_g₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt g₁ ((lam / c) * (g₀ t - g₁ t)) t := by
    intro t _
    have hlin : HasDerivAt g₁ (lam / (c + lam * (b - a))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ lam * (s - a)) lam t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul lam
      exact h1.div_const _
    refine hlin.congr_deriv ?_
    rw [hg_diff]
    field_simp [hc.ne', hden.ne']
  have huniq := eq_zero_of_symm_hom_bvp hab (div_pos hlam hc)
    ((continuousOn_telegraphExitUpperProb hab hc hc hlam hlam 0).sub
      (by fun_prop : Continuous g₀).continuousOn)
    ((continuousOn_telegraphExitUpperProb hab hc hc hlam hlam 1).sub
      (by fun_prop : Continuous g₁).continuousOn)
    (fun t ht ↦ by
      refine ((hasDerivAt_telegraphExitUpperProb_zero hab hc hc hlam hlam ht).sub
        (hd_g₀ t ht)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring)
    (fun t ht ↦ by
      refine ((hasDerivAt_telegraphExitUpperProb_one hab hc hc hlam hlam ht).sub
        (hd_g₁ t ht)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring)
    (by
      simp only [Pi.sub_apply, telegraphExitUpperProb_zero_right hab.le hc hc hlam hlam, g₀]
      rw [div_self hden.ne', sub_self])
    (by
      simp only [Pi.sub_apply, telegraphExitUpperProb_one_left hab hc hc hlam hlam, g₁,
        sub_self, mul_zero, zero_div])
    x hx
  exact ⟨sub_eq_zero.mp huniq.1, sub_eq_zero.mp huniq.2⟩

/-- **Theorem 1 (`\label{u_0sol}`)**: upper-endpoint exit probability from `[a, b]` for the
symmetric telegraph process starting at `x ∈ [a, b]` in direction `d₀` (rightwards). -/
theorem telegraphExitUpperProb_symm_zero {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    telegraphExitUpperProb a b c c lam lam 0 x = (c + lam * (x - a)) / (c + lam * (b - a)) :=
  (telegraphExitUpperProb_symm_pair hab hc hlam hx).1

/-- **Theorem 1 (`\label{u_1sol}`)**: upper-endpoint exit probability from `[a, b]` for the
symmetric telegraph process starting at `x ∈ [a, b]` in direction `d₁` (leftwards). -/
theorem telegraphExitUpperProb_symm_one {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    telegraphExitUpperProb a b c c lam lam 1 x = (lam * (x - a)) / (c + lam * (b - a)) :=
  (telegraphExitUpperProb_symm_pair hab hc hlam hx).2

/-- **Theorem 1 (`\label{u_totsol}`)**: unconditional upper-endpoint exit probability from `[a, b]`
for the symmetric telegraph process starting at `x ∈ [a, b]`. -/
theorem telegraphExitUpperProbUncond_symm {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    telegraphExitUpperProbUncond a b c c lam lam x =
      (1 / 2) * ((c + 2 * lam * (x - a)) / (c + lam * (b - a))) := by
  rw [telegraphExitUpperProbUncond_def, telegraphExitUpperProb_symm_zero hab hc hlam hx,
    telegraphExitUpperProb_symm_one hab hc hlam hx]
  ring

/-- **Remark (`\label{remarkab}`)**: probability that a symmetric telegraph process starting at the
lower endpoint `a` moving rightwards exits `[a, b]` through the opposite endpoint `b`. -/
theorem telegraphExitUpperProb_symm_zero_left {a b c lam : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) :
    telegraphExitUpperProb a b c c lam lam 0 a = c / (c + lam * (b - a)) := by
  rw [telegraphExitUpperProb_symm_zero hab hc hlam ⟨le_rfl, hab.le⟩]
  ring

private lemma telegraphMeanExitTime_symm_pair {a b c lam : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    telegraphMeanExitTime a b c c lam lam 0 x =
      (lam / c ^ 2) * (b - x) * (x - a) + (b - x) / c ∧
    telegraphMeanExitTime a b c c lam lam 1 x =
      (lam / c ^ 2) * (b - x) * (x - a) + (x - a) / c := by
  let g₀ : ℝ → ℝ := fun t ↦ (lam / c ^ 2) * (b - t) * (t - a) + (b - t) / c
  let g₁ : ℝ → ℝ := fun t ↦ (lam / c ^ 2) * (b - t) * (t - a) + (t - a) / c
  have hg_diff : ∀ t : ℝ, g₀ t - g₁ t = (b + a - 2 * t) / c := fun t ↦ by
    dsimp only [g₀, g₁]
    field_simp [hc.ne']
    ring
  have hd_g₀ : ∀ t ∈ Set.Ioo a b, HasDerivAt g₀ ((lam / c) * (g₀ t - g₁ t) - 1 / c) t := by
    intro t _
    have hq : HasDerivAt (fun s : ℝ ↦ (lam / c ^ 2) * (b - s) * (s - a))
        ((lam / c ^ 2) * (b + a - 2 * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (lam / c ^ 2) * (b - s)) (-(lam / c ^ 2)) t := by
        simpa using ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul (lam / c ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := by
        simpa using (hasDerivAt_id t).sub_const a
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hl : HasDerivAt (fun s : ℝ ↦ (b - s) / c) (-(1 / c)) t := by
      refine (((hasDerivAt_const t b).sub (hasDerivAt_id t)).div_const c).congr_deriv ?_
      ring
    refine (hq.add hl).congr_deriv ?_
    rw [hg_diff]
    field_simp [hc.ne']
    ring
  have hd_g₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt g₁ ((lam / c) * (g₀ t - g₁ t) + 1 / c) t := by
    intro t _
    have hq : HasDerivAt (fun s : ℝ ↦ (lam / c ^ 2) * (b - s) * (s - a))
        ((lam / c ^ 2) * (b + a - 2 * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (lam / c ^ 2) * (b - s)) (-(lam / c ^ 2)) t := by
        simpa using ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul (lam / c ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := by
        simpa using (hasDerivAt_id t).sub_const a
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hl : HasDerivAt (fun s : ℝ ↦ (s - a) / c) (1 / c) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const c
    refine (hq.add hl).congr_deriv ?_
    rw [hg_diff]
    field_simp [hc.ne']
  have huniq := eq_zero_of_symm_hom_bvp hab (div_pos hlam hc)
    ((continuousOn_telegraphMeanExitTime hab hc hc hlam hlam 0).sub
      (by fun_prop : Continuous g₀).continuousOn)
    ((continuousOn_telegraphMeanExitTime hab hc hc hlam hlam 1).sub
      (by fun_prop : Continuous g₁).continuousOn)
    (fun t ht ↦ by
      refine ((hasDerivAt_telegraphMeanExitTime_zero hab hc hc hlam hlam ht).sub
        (hd_g₀ t ht)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring)
    (fun t ht ↦ by
      refine ((hasDerivAt_telegraphMeanExitTime_one hab hc hc hlam hlam ht).sub
        (hd_g₁ t ht)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring)
    (by
      simp only [Pi.sub_apply, telegraphMeanExitTime_zero_right hab.le hc hc hlam hlam, g₀,
        sub_self, mul_zero, zero_mul, zero_div, add_zero])
    (by
      simp only [Pi.sub_apply, telegraphMeanExitTime_one_left hab.le hc hc hlam hlam, g₁,
        sub_self, mul_zero, zero_div, add_zero])
    x hx
  exact ⟨sub_eq_zero.mp huniq.1, sub_eq_zero.mp huniq.2⟩

/-- **Theorem 2 (`\label{got1}`)**: mean exit time from `[a, b]` for the symmetric telegraph
process starting at `x ∈ [a, b]` in direction `d₀` (rightwards). -/
theorem telegraphMeanExitTime_symm_zero {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    telegraphMeanExitTime a b c c lam lam 0 x =
      (lam / c ^ 2) * (b - x) * (x - a) + (b - x) / c :=
  (telegraphMeanExitTime_symm_pair hab hc hlam hx).1

/-- **Theorem 2 (`\label{got2}`)**: mean exit time from `[a, b]` for the symmetric telegraph
process starting at `x ∈ [a, b]` in direction `d₁` (leftwards). -/
theorem telegraphMeanExitTime_symm_one {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    telegraphMeanExitTime a b c c lam lam 1 x =
      (lam / c ^ 2) * (b - x) * (x - a) + (x - a) / c :=
  (telegraphMeanExitTime_symm_pair hab hc hlam hx).2

/-- **Theorem 2 (`\label{got3}`)**: unconditional mean exit time from `[a, b]` for the symmetric
telegraph process starting at `x ∈ [a, b]`. -/
theorem telegraphMeanExitTimeUncond_symm {a b c lam x : ℝ} (hab : a < b)
    (hc : 0 < c) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    telegraphMeanExitTimeUncond a b c c lam lam x =
      (lam / c ^ 2) * (b - x) * (x - a) + (b - a) / (2 * c) := by
  rw [telegraphMeanExitTimeUncond_def, telegraphMeanExitTime_symm_zero hab hc hlam hx,
    telegraphMeanExitTime_symm_one hab hc hlam hx]
  field_simp [hc.ne']
  ring

end SymmDirichletSolutions

/-! ### 4. Large-Velocity, High-Rate, and Hydrodynamic Limits -/

section SymmAsymptoticLimits

/-- High-velocity limit (`c → +∞`, fixed `λ > 0`) for `u₀(x)`: converges to `1`. -/
theorem tendsto_telegraphExitUpperProb_symm_zero_velocity_atTop {a b lam x : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun c : ℝ ↦ telegraphExitUpperProb a b c c lam lam 0 x) atTop (𝓝 1) := by
  have hev : (fun c : ℝ ↦ telegraphExitUpperProb a b c c lam lam 0 x) =ᶠ[atTop]
      fun c : ℝ ↦ (1 + lam * (x - a) * c⁻¹) / (1 + lam * (b - a) * c⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [telegraphExitUpperProb_symm_zero hab hc hlam hx]
    field_simp [hc.ne']
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun c : ℝ ↦ 1 + lam * (x - a) * c⁻¹) atTop (𝓝 (1 + lam * (x - a) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  have hden : Tendsto (fun c : ℝ ↦ 1 + lam * (b - a) * c⁻¹) atTop (𝓝 (1 + lam * (b - a) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  convert hnum.div hden (by norm_num) using 2
  · norm_num

/-- High-velocity limit (`c → +∞`, fixed `λ > 0`) for `u₁(x)`: converges to `0`. -/
theorem tendsto_telegraphExitUpperProb_symm_one_velocity_atTop {a b lam x : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun c : ℝ ↦ telegraphExitUpperProb a b c c lam lam 1 x) atTop (𝓝 0) := by
  have hev : (fun c : ℝ ↦ telegraphExitUpperProb a b c c lam lam 1 x) =ᶠ[atTop]
      fun c : ℝ ↦ (lam * (x - a) * c⁻¹) / (1 + lam * (b - a) * c⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [telegraphExitUpperProb_symm_one hab hc hlam hx]
    field_simp [hc.ne']
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun c : ℝ ↦ lam * (x - a) * c⁻¹) atTop (𝓝 (lam * (x - a) * 0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  have hden : Tendsto (fun c : ℝ ↦ 1 + lam * (b - a) * c⁻¹) atTop (𝓝 (1 + lam * (b - a) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  convert hnum.div hden (by norm_num) using 2
  · norm_num

/-- High-velocity limit (`c → +∞`, fixed `λ > 0`) for `u(x)`: converges to `1 / 2`. -/
theorem tendsto_telegraphExitUpperProbUncond_symm_velocity_atTop {a b lam x : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun c : ℝ ↦ telegraphExitUpperProbUncond a b c c lam lam x) atTop (𝓝 (1 / 2)) := by
  simp_rw [telegraphExitUpperProbUncond_def]
  have h := (tendsto_telegraphExitUpperProb_symm_zero_velocity_atTop hab hlam hx).add
    (tendsto_telegraphExitUpperProb_symm_one_velocity_atTop hab hlam hx)
  simpa using h.div_const 2

/-- High-velocity limit (`c → +∞`, fixed `λ > 0`) for `h₀(x)`: converges to `0`. -/
theorem tendsto_telegraphMeanExitTime_symm_zero_velocity_atTop {a b lam x : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun c : ℝ ↦ telegraphMeanExitTime a b c c lam lam 0 x) atTop (𝓝 0) := by
  have hev : (fun c : ℝ ↦ telegraphMeanExitTime a b c c lam lam 0 x) =ᶠ[atTop]
      fun c : ℝ ↦ lam * (b - x) * (x - a) * (c⁻¹ ^ 2) + (b - x) * c⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [telegraphMeanExitTime_symm_zero hab hc hlam hx]
    ring
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun c : ℝ ↦ lam * (b - x) * (x - a) * (c⁻¹ ^ 2)) atTop
      (𝓝 (lam * (b - x) * (x - a) * (0 ^ 2))) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2)
  have h2 : Tendsto (fun c : ℝ ↦ (b - x) * c⁻¹) atTop (𝓝 ((b - x) * 0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  convert h1.add h2 using 2
  ring

/-- High-velocity limit (`c → +∞`, fixed `λ > 0`) for `h₁(x)`: converges to `0`. -/
theorem tendsto_telegraphMeanExitTime_symm_one_velocity_atTop {a b lam x : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun c : ℝ ↦ telegraphMeanExitTime a b c c lam lam 1 x) atTop (𝓝 0) := by
  have hev : (fun c : ℝ ↦ telegraphMeanExitTime a b c c lam lam 1 x) =ᶠ[atTop]
      fun c : ℝ ↦ lam * (b - x) * (x - a) * (c⁻¹ ^ 2) + (x - a) * c⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [telegraphMeanExitTime_symm_one hab hc hlam hx]
    ring
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun c : ℝ ↦ lam * (b - x) * (x - a) * (c⁻¹ ^ 2)) atTop
      (𝓝 (lam * (b - x) * (x - a) * (0 ^ 2))) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2)
  have h2 : Tendsto (fun c : ℝ ↦ (x - a) * c⁻¹) atTop (𝓝 ((x - a) * 0)) :=
    tendsto_const_nhds.mul tendsto_inv_atTop_zero
  convert h1.add h2 using 2
  ring

/-- High-velocity limit (`c → +∞`, fixed `λ > 0`) for `h(x)`: converges to `0`. -/
theorem tendsto_telegraphMeanExitTimeUncond_symm_velocity_atTop {a b lam x : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun c : ℝ ↦ telegraphMeanExitTimeUncond a b c c lam lam x) atTop (𝓝 0) := by
  simp_rw [telegraphMeanExitTimeUncond_def]
  have h := (tendsto_telegraphMeanExitTime_symm_zero_velocity_atTop hab hlam hx).add
    (tendsto_telegraphMeanExitTime_symm_one_velocity_atTop hab hlam hx)
  simpa using h.div_const 2

/-- High-switching-rate limit (`λ → +∞`, fixed `c > 0`) for `u₀(x)`: converges to
`(x - a) / (b - a)`. -/
theorem tendsto_telegraphExitUpperProb_symm_zero_rate_atTop {a b c x : ℝ}
    (hab : a < b) (hc : 0 < c) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun lam : ℝ ↦ telegraphExitUpperProb a b c c lam lam 0 x) atTop
      (𝓝 ((x - a) / (b - a))) := by
  have hev : (fun lam : ℝ ↦ telegraphExitUpperProb a b c c lam lam 0 x) =ᶠ[atTop]
      fun lam : ℝ ↦ (c * lam⁻¹ + (x - a)) / (c * lam⁻¹ + (b - a)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [telegraphExitUpperProb_symm_zero hab hc hlam hx]
    field_simp [hlam.ne']
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun lam : ℝ ↦ c * lam⁻¹ + (x - a)) atTop (𝓝 (c * 0 + (x - a))) :=
    (tendsto_const_nhds.mul tendsto_inv_atTop_zero).add tendsto_const_nhds
  have hden : Tendsto (fun lam : ℝ ↦ c * lam⁻¹ + (b - a)) atTop (𝓝 (c * 0 + (b - a))) :=
    (tendsto_const_nhds.mul tendsto_inv_atTop_zero).add tendsto_const_nhds
  have hden_ne : c * 0 + (b - a) ≠ 0 := by linarith
  convert hnum.div hden hden_ne using 2
  · ring

/-- High-switching-rate limit (`λ → +∞`, fixed `c > 0`) for `u₁(x)`: converges to
`(x - a) / (b - a)`. -/
theorem tendsto_telegraphExitUpperProb_symm_one_rate_atTop {a b c x : ℝ}
    (hab : a < b) (hc : 0 < c) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun lam : ℝ ↦ telegraphExitUpperProb a b c c lam lam 1 x) atTop
      (𝓝 ((x - a) / (b - a))) := by
  have hev : (fun lam : ℝ ↦ telegraphExitUpperProb a b c c lam lam 1 x) =ᶠ[atTop]
      fun lam : ℝ ↦ (x - a) / (c * lam⁻¹ + (b - a)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [telegraphExitUpperProb_symm_one hab hc hlam hx]
    field_simp [hlam.ne']
  rw [tendsto_congr' hev]
  have hden : Tendsto (fun lam : ℝ ↦ c * lam⁻¹ + (b - a)) atTop (𝓝 (c * 0 + (b - a))) :=
    (tendsto_const_nhds.mul tendsto_inv_atTop_zero).add tendsto_const_nhds
  have hden_ne : c * 0 + (b - a) ≠ 0 := by linarith
  convert tendsto_const_nhds.div hden hden_ne using 2
  · ring

/-- High-switching-rate limit (`λ → +∞`, fixed `c > 0`) for `u(x)`: converges to
`(x - a) / (b - a)`. -/
theorem tendsto_telegraphExitUpperProbUncond_symm_rate_atTop {a b c x : ℝ}
    (hab : a < b) (hc : 0 < c) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun lam : ℝ ↦ telegraphExitUpperProbUncond a b c c lam lam x) atTop
      (𝓝 ((x - a) / (b - a))) := by
  simp_rw [telegraphExitUpperProbUncond_def]
  have h := (tendsto_telegraphExitUpperProb_symm_zero_rate_atTop hab hc hx).add
    (tendsto_telegraphExitUpperProb_symm_one_rate_atTop hab hc hx)
  convert h.div_const 2 using 2
  ring

/-- High-switching-rate limit (`λ → +∞`, fixed `c > 0`) for `h₀(x)` at an interior point
`x ∈ (a, b)`: diverges to `+∞`. -/
theorem tendsto_telegraphMeanExitTime_symm_zero_rate_atTop {a b c x : ℝ}
    (hab : a < b) (hc : 0 < c) (hx : x ∈ Set.Ioo a b) :
    Tendsto (fun lam : ℝ ↦ telegraphMeanExitTime a b c c lam lam 0 x) atTop atTop := by
  have hev : (fun lam : ℝ ↦ telegraphMeanExitTime a b c c lam lam 0 x) =ᶠ[atTop]
      fun lam : ℝ ↦ lam * ((b - x) * (x - a) / c ^ 2) + (b - x) / c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [telegraphMeanExitTime_symm_zero hab hc hlam (Set.Ioo_subset_Icc_self hx)]
    ring
  rw [tendsto_congr' hev]
  have hslope : 0 < (b - x) * (x - a) / c ^ 2 :=
    div_pos (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)) (sq_pos_of_pos hc)
  exact (tendsto_id.atTop_mul_const hslope).atTop_add tendsto_const_nhds

/-- High-switching-rate limit (`λ → +∞`, fixed `c > 0`) for `h₁(x)` at an interior point
`x ∈ (a, b)`: diverges to `+∞`. -/
theorem tendsto_telegraphMeanExitTime_symm_one_rate_atTop {a b c x : ℝ}
    (hab : a < b) (hc : 0 < c) (hx : x ∈ Set.Ioo a b) :
    Tendsto (fun lam : ℝ ↦ telegraphMeanExitTime a b c c lam lam 1 x) atTop atTop := by
  have hev : (fun lam : ℝ ↦ telegraphMeanExitTime a b c c lam lam 1 x) =ᶠ[atTop]
      fun lam : ℝ ↦ lam * ((b - x) * (x - a) / c ^ 2) + (x - a) / c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [telegraphMeanExitTime_symm_one hab hc hlam (Set.Ioo_subset_Icc_self hx)]
    ring
  rw [tendsto_congr' hev]
  have hslope : 0 < (b - x) * (x - a) / c ^ 2 :=
    div_pos (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)) (sq_pos_of_pos hc)
  exact (tendsto_id.atTop_mul_const hslope).atTop_add tendsto_const_nhds

/-- High-switching-rate limit (`λ → +∞`, fixed `c > 0`) for the unconditional mean exit time `h(x)`
at an interior point `x ∈ (a, b)`: diverges to `+∞`. -/
theorem tendsto_telegraphMeanExitTimeUncond_symm_rate_atTop {a b c x : ℝ}
    (hab : a < b) (hc : 0 < c) (hx : x ∈ Set.Ioo a b) :
    Tendsto (fun lam : ℝ ↦ telegraphMeanExitTimeUncond a b c c lam lam x) atTop atTop := by
  have hev : (fun lam : ℝ ↦ telegraphMeanExitTimeUncond a b c c lam lam x) =ᶠ[atTop]
      fun lam : ℝ ↦ lam * ((b - x) * (x - a) / c ^ 2) + (b - a) / (2 * c) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [telegraphMeanExitTimeUncond_symm hab hc hlam (Set.Ioo_subset_Icc_self hx)]
    ring
  rw [tendsto_congr' hev]
  have hslope : 0 < (b - x) * (x - a) / c ^ 2 :=
    div_pos (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)) (sq_pos_of_pos hc)
  exact (tendsto_id.atTop_mul_const hslope).atTop_add tendsto_const_nhds

private lemma tendsto_div_rate_zero_of_hydrodynamic {ι : Type*} {l : Filter ι} {c lam : ι → ℝ}
    (hc : Tendsto c l atTop) (hscale : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1)) :
    Tendsto (fun i ↦ c i / lam i) l (𝓝 0) := by
  have hprod : Tendsto (fun i ↦ (lam i / (c i) ^ 2) * c i) l atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one hscale hc
  have hev : (fun i ↦ c i / lam i) =ᶠ[l] fun i ↦ ((lam i / (c i) ^ 2) * c i)⁻¹ := by
    filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ))] with i hci
    field_simp [hci.ne']
  rw [tendsto_congr' hev]
  exact tendsto_inv_atTop_zero.comp hprod

/-- Hydrodynamic limit (`c, λ → +∞`, `λ / c ^ 2 → 1`) for `u₀(x)`: converges to
`(x - a) / (b - a)`. -/
theorem tendsto_telegraphExitUpperProb_symm_zero_hydrodynamic {ι : Type*} {l : Filter ι}
    {c lam : ι → ℝ} (hc : Tendsto c l atTop) (hlam : Tendsto lam l atTop)
    (hscale : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1))
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphExitUpperProb a b (c i) (c i) (lam i) (lam i) 0 x) l
      (𝓝 ((x - a) / (b - a))) := by
  have hev : (fun i ↦ telegraphExitUpperProb a b (c i) (c i) (lam i) (lam i) 0 x) =ᶠ[l]
      fun i ↦ (c i / lam i + (x - a)) / (c i / lam i + (b - a)) := by
    filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ)),
      hlam.eventually (eventually_gt_atTop (0 : ℝ))] with i hci hlami
    rw [telegraphExitUpperProb_symm_zero hab hci hlami hx]
    field_simp [hlami.ne']
  rw [tendsto_congr' hev]
  have hratio := tendsto_div_rate_zero_of_hydrodynamic hc hscale
  have hden_ne : (0 : ℝ) + (b - a) ≠ 0 := by linarith
  convert (hratio.add tendsto_const_nhds).div (hratio.add tendsto_const_nhds) hden_ne using 2
  · ring

/-- Hydrodynamic limit (`c, λ → +∞`, `λ / c ^ 2 → 1`) for `u₁(x)`: converges to
`(x - a) / (b - a)`. -/
theorem tendsto_telegraphExitUpperProb_symm_one_hydrodynamic {ι : Type*} {l : Filter ι}
    {c lam : ι → ℝ} (hc : Tendsto c l atTop) (hlam : Tendsto lam l atTop)
    (hscale : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1))
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphExitUpperProb a b (c i) (c i) (lam i) (lam i) 1 x) l
      (𝓝 ((x - a) / (b - a))) := by
  have hev : (fun i ↦ telegraphExitUpperProb a b (c i) (c i) (lam i) (lam i) 1 x) =ᶠ[l]
      fun i ↦ (x - a) / (c i / lam i + (b - a)) := by
    filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ)),
      hlam.eventually (eventually_gt_atTop (0 : ℝ))] with i hci hlami
    rw [telegraphExitUpperProb_symm_one hab hci hlami hx]
    field_simp [hlami.ne']
  rw [tendsto_congr' hev]
  have hratio := tendsto_div_rate_zero_of_hydrodynamic hc hscale
  have hden_ne : (0 : ℝ) + (b - a) ≠ 0 := by linarith
  convert tendsto_const_nhds.div (hratio.add tendsto_const_nhds) hden_ne using 2
  · ring

/-- Hydrodynamic limit (`c, λ → +∞`, `λ / c ^ 2 → 1`, `\label{introd:u_totsollim}`) for the
unconditional upper-exit probability `u(x)`: converges to `(x - a) / (b - a)`. -/
theorem tendsto_telegraphExitUpperProbUncond_symm_hydrodynamic {ι : Type*} {l : Filter ι}
    {c lam : ι → ℝ} (hc : Tendsto c l atTop) (hlam : Tendsto lam l atTop)
    (hscale : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1))
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphExitUpperProbUncond a b (c i) (c i) (lam i) (lam i) x) l
      (𝓝 ((x - a) / (b - a))) := by
  simp_rw [telegraphExitUpperProbUncond_def]
  have h := (tendsto_telegraphExitUpperProb_symm_zero_hydrodynamic hc hlam hscale hab hx).add
    (tendsto_telegraphExitUpperProb_symm_one_hydrodynamic hc hlam hscale hab hx)
  convert h.div_const 2 using 2
  ring

/-- Hydrodynamic limit (`c, λ → +∞`, `λ / c ^ 2 → 1`) for `h₀(x)`: converges to
`(b - x) * (x - a)`. -/
theorem tendsto_telegraphMeanExitTime_symm_zero_hydrodynamic {ι : Type*} {l : Filter ι}
    {c lam : ι → ℝ} (hc : Tendsto c l atTop) (hlam : Tendsto lam l atTop)
    (hscale : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1))
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphMeanExitTime a b (c i) (c i) (lam i) (lam i) 0 x) l
      (𝓝 ((b - x) * (x - a))) := by
  have hev : (fun i ↦ telegraphMeanExitTime a b (c i) (c i) (lam i) (lam i) 0 x) =ᶠ[l]
      fun i ↦ (lam i / (c i) ^ 2) * (b - x) * (x - a) + (b - x) * (c i)⁻¹ := by
    filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ)),
      hlam.eventually (eventually_gt_atTop (0 : ℝ))] with i hci hlami
    rw [telegraphMeanExitTime_symm_zero hab hci hlami hx]
    ring
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun i ↦ (lam i / (c i) ^ 2) * (b - x) * (x - a)) l
      (𝓝 (1 * (b - x) * (x - a))) :=
    (hscale.mul tendsto_const_nhds).mul tendsto_const_nhds
  have h2 : Tendsto (fun i ↦ (b - x) * (c i)⁻¹) l (𝓝 ((b - x) * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hc)
  simpa using h1.add h2

/-- Hydrodynamic limit (`c, λ → +∞`, `λ / c ^ 2 → 1`) for `h₁(x)`: converges to
`(b - x) * (x - a)`. -/
theorem tendsto_telegraphMeanExitTime_symm_one_hydrodynamic {ι : Type*} {l : Filter ι}
    {c lam : ι → ℝ} (hc : Tendsto c l atTop) (hlam : Tendsto lam l atTop)
    (hscale : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1))
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphMeanExitTime a b (c i) (c i) (lam i) (lam i) 1 x) l
      (𝓝 ((b - x) * (x - a))) := by
  have hev : (fun i ↦ telegraphMeanExitTime a b (c i) (c i) (lam i) (lam i) 1 x) =ᶠ[l]
      fun i ↦ (lam i / (c i) ^ 2) * (b - x) * (x - a) + (x - a) * (c i)⁻¹ := by
    filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ)),
      hlam.eventually (eventually_gt_atTop (0 : ℝ))] with i hci hlami
    rw [telegraphMeanExitTime_symm_one hab hci hlami hx]
    ring
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun i ↦ (lam i / (c i) ^ 2) * (b - x) * (x - a)) l
      (𝓝 (1 * (b - x) * (x - a))) :=
    (hscale.mul tendsto_const_nhds).mul tendsto_const_nhds
  have h2 : Tendsto (fun i ↦ (x - a) * (c i)⁻¹) l (𝓝 ((x - a) * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hc)
  simpa using h1.add h2

/-- Hydrodynamic limit (`c, λ → +∞`, `λ / c ^ 2 → 1`, `\label{introd:got3limit}`) for the
unconditional mean exit time `h(x)`: converges to `(b - x) * (x - a)`. -/
theorem tendsto_telegraphMeanExitTimeUncond_symm_hydrodynamic {ι : Type*} {l : Filter ι}
    {c lam : ι → ℝ} (hc : Tendsto c l atTop) (hlam : Tendsto lam l atTop)
    (hscale : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1))
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphMeanExitTimeUncond a b (c i) (c i) (lam i) (lam i) x) l
      (𝓝 ((b - x) * (x - a))) := by
  simp_rw [telegraphMeanExitTimeUncond_def]
  have h := (tendsto_telegraphMeanExitTime_symm_zero_hydrodynamic hc hlam hscale hab hx).add
    (tendsto_telegraphMeanExitTime_symm_one_hydrodynamic hc hlam hscale hab hx)
  convert h.div_const 2 using 2
  ring

end SymmAsymptoticLimits

end Papers.arxiv_2605_05430

end
