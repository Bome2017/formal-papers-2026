module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01056.NumericalReliability
public import Papers.arxiv_2605_01056.RungeKuttaStability

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Breakdown of A Priori Convergence for Non-Integer Hill GRN Systems

Formalizes Proposition 4.1(ii) (`prop:apriori`) of `arXiv:2605.01056v2`: non-integer Hill
cooperativity exponents `n` prevent any uniform a priori order-`p` error bound `(eq:apriori_bound)`
along trajectories starting at the orthant boundary (`0 < n < 1` derivative blow-up and
non-Lipschitzness, exact-trajectory `C^{⌊n⌋+2}` regularity loss at `0`, explicit RK4 order-4
failure witness at `n = 3.50918`, and non-integer complex branch corruption). All declarations live
in `namespace Papers.«arxiv-2605.01056»` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Main declarations

- `prop_apriori_hill_exactSol_not_contDiff`: exact-solution `C^{k+2}` regularity loss at `0` for
  a constitutively-driven two-gene cascade when `n ∈ (k, k + 1)`.
- `prop_apriori_hill_rk4_error_fails_of_sol`, `prop_apriori_hill_rk4_error_fails_example`:
  non-vacuous global solution of the 2-gene Hill cascade at `n = 3.50918` along which classical
  RK4 fails to satisfy any `O(h^5)` single-step error bound on `(0, 1]`.
- `prop_apriori_hill_breakdown`: bundled Proposition 4.1(ii) summary of all Hill obstructions.

## Source correspondence

- `paper2.tex`: `prop:apriori` (part `(ii)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function PropositionalLogic Real Set NumericalAnalysis
open scoped NNReal Topology ContDiff

/-! ### Proposition 4.1(ii): Hill Breakdown of `(eq:apriori_bound)` -/

private lemma eq_const_on_Ici_of_hasDerivWithinAt_zero {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f 0 (Set.Ici 0) t) {t : ℝ}
    (ht : t ∈ Set.Ici (0 : ℝ)) : f t = f 0 :=
  (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hf s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs),
        ContinuousLinearMap.toSpanSingleton_zero])
    ht le_rfl

private lemma hill_top_coord_explicit {V : Type*} {κ γ θ : V → ℝ} {n : ℝ}
    {rules : V → PropFormula V} {j : V} (hrule : rules j = .top) {x : ℝ → V → ℝ}
    (hx0 : x 0 = 0)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (multiGeneHillField κ γ θ n rules (x t)) (Set.Ici 0) t) :
    (γ j = 0 → ∀ t ≥ (0 : ℝ), x t j = κ j * t) ∧
      (γ j ≠ 0 → ∀ t ≥ (0 : ℝ), x t j = (κ j / γ j) * (1 - Real.exp (-γ j * t))) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ x s j) (κ j - γ j * x t j)
      (Set.Ici 0) t := fun t ht ↦ by
    simpa [multiGeneHillField_apply, hrule, hillEval_top, mul_one] using
      hasDerivWithinAt_pi.mp (hx t ht) j
  refine ⟨fun hγ0 t ht ↦ ?_, fun hγne t ht ↦ ?_⟩
  · have hlin : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ x r j - κ j * r) 0
        (Set.Ici 0) s := fun s hs ↦ by
      have h1 := hd s hs
      rw [hγ0, zero_mul, sub_zero] at h1
      simpa using h1.fun_sub ((hasDerivWithinAt_id s (Set.Ici 0)).const_mul (κ j))
    have hc := eq_const_on_Ici_of_hasDerivWithinAt_zero hlin ht
    simp only [hx0, Pi.zero_apply, mul_zero, sub_zero] at hc
    linarith
  · have hF : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ (x r j - κ j / γ j) * Real.exp (γ j * r)) 0 (Set.Ici 0) s :=
      fun s hs ↦ by
        have hexp : HasDerivWithinAt (fun r ↦ Real.exp (γ j * r)) (γ j * Real.exp (γ j * s))
            (Set.Ici 0) s := by
          simpa [mul_comm] using ((hasDerivWithinAt_id s (Set.Ici 0)).const_mul (γ j)).exp
        convert ((hd s hs).sub_const (κ j / γ j)).mul hexp using 1
        field_simp [hγne]; ring
    have hc := eq_const_on_Ici_of_hasDerivWithinAt_zero hF ht
    simp only [hx0, Pi.zero_apply, zero_sub, mul_zero, Real.exp_zero, mul_one] at hc
    have hdiv := congrArg (· * Real.exp (-γ j * t)) hc
    rw [mul_assoc, ← Real.exp_add, show γ j * t + -γ j * t = 0 by ring, Real.exp_zero, mul_one]
      at hdiv
    linear_combination hdiv

private lemma exists_smooth_right_inverse_top {V : Type*} {κ γ θ : V → ℝ} {n : ℝ}
    {rules : V → PropFormula V} {j : V} (hrule : rules j = .top) (hκj : 0 < κ j)
    {x : ℝ → V → ℝ} (hx0 : x 0 = 0)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (multiGeneHillField κ γ θ n rules (x t)) (Set.Ici 0) t)
    {δ : ℝ} (hδ : 0 < δ) {m : ℕ} :
    ∃ τ : ℝ → ℝ, ∃ ε > (0 : ℝ),
      ContDiffOn ℝ (m : WithTop ℕ∞) τ (Set.Ico 0 ε) ∧
        Set.MapsTo τ (Set.Ico 0 ε) (Set.Ico 0 δ) ∧ ∀ u ∈ Set.Ico 0 ε, x (τ u) j = u := by
  obtain ⟨h0, hne⟩ := hill_top_coord_explicit hrule hx0 hx
  by_cases hγj : γ j = 0
  · refine ⟨fun u ↦ u / κ j, δ * κ j, mul_pos hδ hκj, (contDiff_id.div_const (κ j)).contDiffOn,
      fun u hu ↦ ⟨div_nonneg hu.1 hκj.le, (div_lt_iff₀ hκj).mpr hu.2⟩, fun u hu ↦ ?_⟩
    rw [h0 hγj (u / κ j) (div_nonneg hu.1 hκj.le), mul_div_cancel₀ _ hκj.ne']
  · let τ : ℝ → ℝ := fun u ↦ -(γ j)⁻¹ * Real.log (1 - (γ j / κ j) * u)
    let u₁ : ℝ := κ j / (2 * |γ j|)
    have hu₁ : 0 < u₁ := div_pos hκj (mul_pos two_pos (abs_pos.mpr hγj))
    have harg_pos : ∀ u ∈ Set.Ico (0 : ℝ) u₁, 0 < 1 - (γ j / κ j) * u := fun u hu ↦ by
      have hbd : |(γ j / κ j) * u| ≤ 1 / 2 := by
        rw [abs_mul, abs_div, abs_of_pos hκj, abs_of_nonneg hu.1]
        refine (mul_le_mul_of_nonneg_left hu.2.le
          (div_nonneg (abs_nonneg (γ j)) hκj.le)).trans_eq ?_
        dsimp only [u₁]
        field_simp [hκj.ne', (abs_pos.mpr hγj).ne']
      linarith [(abs_le.mp hbd).2]
    have hτ_cd : ContDiffOn ℝ (m : WithTop ℕ∞) τ (Set.Ico 0 u₁) := fun u hu ↦
      (contDiffAt_const.mul ((contDiffAt_const.sub
        (contDiffAt_const.mul contDiffAt_id)).log (harg_pos u hu).ne')).contDiffWithinAt
    have hτ_cont : ContinuousAt τ 0 :=
      continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by norm_num))
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.continuousAt_iff.mp hτ_cont δ hδ
    let ε : ℝ := min u₁ ε₀
    have hε : 0 < ε := lt_min hu₁ hε₀
    have hτ_nn : ∀ u ∈ Set.Ico (0 : ℝ) ε, 0 ≤ τ u := fun u hu ↦ by
      have hu_u₁ : u ∈ Set.Ico 0 u₁ := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
      rcases lt_or_gt_of_ne hγj with hneg | hpos
      · have h1 : 1 ≤ 1 - (γ j / κ j) * u := by
          nlinarith [div_neg_of_neg_of_pos hneg hκj, hu.1]
        exact mul_nonneg (neg_nonneg.mpr (inv_nonpos.mpr hneg.le)) (Real.log_nonneg h1)
      · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_pos.mpr hpos).le)
          (Real.log_nonpos (harg_pos u hu_u₁).le (by nlinarith [div_pos hpos hκj, hu.1]))
    refine ⟨τ, ε, hε, hτ_cd.mono (Set.Ico_subset_Ico_right (min_le_left _ _)),
      fun u hu ↦ ⟨hτ_nn u hu, ?_⟩, fun u hu ↦ ?_⟩
    · have hdist : dist u 0 < ε₀ := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg hu.1] using
          hu.2.trans_le (min_le_right _ _)
      have hd := hball hdist
      rwa [show τ 0 = 0 by simp [τ], Real.dist_eq, sub_zero, abs_of_nonneg (hτ_nn u hu)] at hd
    · have hu_u₁ : u ∈ Set.Ico 0 u₁ := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
      rw [hne hγj (τ u) (hτ_nn u hu),
        show Real.exp (-γ j * τ u) = 1 - (γ j / κ j) * u by
          rw [show -γ j * τ u = Real.log (1 - (γ j / κ j) * u) by dsimp only [τ]; field_simp [hγj],
            Real.exp_log (harg_pos u hu_u₁)]]
      field_simp [hγj, hκj.ne']; ring

/-- **Proposition 4.1(ii) (trajectory regularity loss)**: when gene `j` is constitutively on
(`rules j = .top`), gene `i` is activated by `j` (`rules i = .var j`), and `n ∈ (k, k + 1)`, NO
exact solution of `multiGeneHillField` starting at `0` can be `C^{k+2}` at `0` along `[0, ∞)` in
coordinate `i`. -/
theorem prop_apriori_hill_exactSol_not_contDiff {V : Type*} {κ γ θ : V → ℝ} {n : ℝ}
    {rules : V → PropFormula V} {i j : V} {k : ℕ} (hrule_j : rules j = .top)
    (hrule_i : rules i = .var j) (hκi : κ i ≠ 0) (hκj : 0 < κ j) (hθj : 0 < θ j)
    (hnlo : (k : ℝ) < n) (hnhi : n < (k : ℝ) + 1) {x : ℝ → V → ℝ} (hx0 : x 0 = 0)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (multiGeneHillField κ γ θ n rules (x t)) (Set.Ici 0) t) :
    ¬ ContDiffWithinAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (fun t ↦ x t i) (Set.Ici 0) 0 := by
  intro hcd
  have hne_top : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ ∞ :=
    WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top (k + 2))
  obtain ⟨u, hu_mem, hcu⟩ := (contDiffWithinAt_iff_contDiffOn_nhds hne_top).mp hcd
  rw [insert_eq_of_mem (le_rfl : (0 : ℝ) ∈ Set.Ici 0), mem_nhdsWithin_iff_exists_mem_nhds_inter]
    at hu_mem
  obtain ⟨v, hv_mem, hvu⟩ := hu_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hv_mem
  have hx_Ico : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (fun t ↦ x t i) (Set.Ico 0 δ) :=
    hcu.mono fun t ht ↦ hvu ⟨hball (by simpa [Real.dist_eq, abs_of_nonneg ht.1] using ht.2), ht.1⟩
  have hderiv_eq : Set.EqOn (derivWithin (fun t ↦ x t i) (Set.Ico 0 δ))
      (fun t ↦ κ i * hillPos (θ j) n (x t j) - γ i * x t i) (Set.Ico 0 δ) := by
    intro t ht
    have hdt : HasDerivWithinAt (fun s ↦ x s i)
        (multiGeneHillField κ γ θ n rules (x t) i) (Set.Ico 0 δ) t :=
      (hasDerivWithinAt_pi.mp (hx t ht.1) i).mono Set.Ico_subset_Ici_self
    exact (hdt.derivWithin (uniqueDiffOn_Ico 0 δ t ht)).trans (by
      rw [multiGeneHillField_apply, hrule_i, hillEval_var])
  have hhill_x_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun t ↦ hillPos (θ j) n (x t j)) (Set.Ico 0 δ) := by
    have hle1 : ((k + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((k + 2 : ℕ) : WithTop ℕ∞) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Nat.cast_le (α := WithTop ℕ∞)).mpr (by omega : k + 1 + 1 ≤ k + 2)
    have hle2 : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 2 : ℕ) : WithTop ℕ∞) :=
      Nat.cast_le.mpr (by omega)
    have hsum := ((hx_Ico.derivWithin (uniqueDiffOn_Ico 0 δ) hle1).congr
      hderiv_eq.symm).add ((contDiffOn_const (c := γ i)).mul (hx_Ico.of_le hle2))
    refine ((contDiffOn_const (c := (κ i)⁻¹)).mul hsum).congr fun t _ ↦ ?_
    rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hκi, one_mul]
  obtain ⟨τ, ε, hε, hτ_cd, hτ_maps, hτ_inv⟩ :=
    exists_smooth_right_inverse_top hrule_j hκj hx0 hx hδ (m := k + 1)
  have hhill_Ico : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hillPos (θ j) n) (Set.Ico 0 ε) :=
    (hhill_x_cd.comp hτ_cd hτ_maps).congr fun s hs ↦ by simp [hτ_inv s hs]
  exact not_contDiffWithinAt_hillPos_zero hθj hnlo hnhi
    ((hhill_Ico 0 ⟨le_rfl, hε⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hε))

private lemma two_pow_neg_350918_gt : (0.084375 : ℝ) < (2 : ℝ) ^ (-3.50918 : ℝ) := by
  have h9 : (1.35 : ℝ) ^ (9 : ℕ) < ((2 : ℝ) ^ (4 / 9 : ℝ)) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (4 / 9 : ℝ)) 9, ← Real.rpow_mul (by norm_num),
      show (4 / 9 : ℝ) * (9 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2_49 : (1.35 : ℝ) < (2 : ℝ) ^ (4 / 9 : ℝ) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : 9 ≠ 0)).mp h9
  have hmono : (2 : ℝ) ^ (-4 + 4 / 9 : ℝ) ≤ (2 : ℝ) ^ (-3.50918 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hsplit : (2 : ℝ) ^ (-4 + 4 / 9 : ℝ) = (1 / 16 : ℝ) * (2 : ℝ) ^ (4 / 9 : ℝ) := by
    rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 by norm_num]
  have hmul := mul_lt_mul_of_pos_left h2_49 (by norm_num : (0 : ℝ) < 1 / 16)
  linarith

/-- **Proposition 4.1(ii) (RK4 order-4 failure along any solution of the 2-gene cascade)**:
for `n = 3.50918` on the 2-gene Hill system (`rules 0 = .top, rules 1 = .var 0`, `κ = 1, γ = 0,
θ = 1`, `x₀ = 0`), classical RK4 fails to satisfy any `C * h ^ 5` error bound on `(0, 1]`. -/
theorem prop_apriori_hill_rk4_error_fails_of_sol {x : ℝ → Fin 2 → ℝ} (hx0 : x 0 = 0)
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt x
        (multiGeneHillField (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 3.50918
          (fun i : Fin 2 ↦ if i = 0 then .top else .var 0) (x t)) (Set.Icc 0 1) t) :
    ¬ ∃ C : ℝ, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      ‖classicRK4Tableau.explicitStep
          (multiGeneHillField (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 3.50918
            (fun i : Fin 2 ↦ if i = 0 then .top else .var 0)) h 0 - x h‖ ≤
        C * h ^ 5 := by
  let κ : Fin 2 → ℝ := fun _ ↦ 1
  let γ : Fin 2 → ℝ := fun _ ↦ 0
  let θ : Fin 2 → ℝ := fun _ ↦ 1
  let rules : Fin 2 → PropFormula (Fin 2) := fun i ↦ if i = 0 then .top else .var 0
  let F_H := multiGeneHillField κ γ θ 3.50918 rules
  have hproj : ∀ m : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ x s m) (F_H (x t) m) (Set.Icc 0 1) t :=
    fun m t ht ↦ hasDerivWithinAt_pi.mp (hx t ht) m
  have hx_0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t 0 = t := fun t ht ↦ by
    have hconst : (x t 0 - t) = (x 0 0 - 0) :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦
          ((hproj 0 s hs).sub (hasDerivWithinAt_id s (Set.Icc 0 1))).differentiableWithinAt)
        (fun s hs ↦ by
          have hd := (hproj 0 s hs).sub (hasDerivWithinAt_id s (Set.Icc 0 1))
          rw [show F_H (x s) 0 - 1 = 0 by simp [F_H, rules, κ, γ]] at hd
          rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs),
            ContinuousLinearMap.toSpanSingleton_zero])
        ht (left_mem_Icc.mpr zero_le_one)
    simp only [hx0, Pi.zero_apply, sub_zero] at hconst; linarith
  have hx_1_ub : ∀ h ∈ Set.Icc (0 : ℝ) 1, x h 1 ≤ h ^ (4.50918 : ℝ) / 4.50918 := fun h hh ↦ by
    let g : ℝ → ℝ := fun s ↦ s ^ (4.50918 : ℝ) / 4.50918 - x s 1
    have hdg : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g (s ^ (3.50918 : ℝ) - F_H (x s) 1) s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (4.50918 : ℝ) / 4.50918) (s ^ (3.50918 : ℝ)) s := by
        convert ((Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).div_const 4.50918) using 1; norm_num
      have hd2 := (hproj 1 s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Set.Ioo_subset_Icc_self)
      exact hd1.fun_sub hd2
    have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (((continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by norm_num))).div_const _).sub
          (fun s hs ↦ (hproj 1 s hs).continuousWithinAt))
        (fun s hs ↦
          (hdg s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hsIoo.1.le, hsIoo.2.le⟩
      have hrules1 : rules 1 = .var 0 := by simp [rules]
      rw [(hdg s hsIoo).deriv]
      dsimp only [F_H]
      rw [multiGeneHillField_apply, hrules1, hillEval_var, hx_0 s hsIcc]
      simp only [κ, γ, θ, zero_mul, sub_zero, one_mul, hillPos_def, Real.one_rpow]
      have hsn := Real.rpow_nonneg hsIcc.1 (3.50918 : ℝ)
      exact sub_nonneg.mpr (div_le_self hsn (le_add_of_nonneg_right hsn))
    have h0le := hg_mono (left_mem_Icc.mpr zero_le_one) hh hh.1
    simp only [g, Real.zero_rpow (by norm_num : (4.50918 : ℝ) ≠ 0), zero_div, hx0, Pi.zero_apply,
      sub_zero] at h0le
    linarith
  have hrk4_eq : ∀ h : ℝ,
      classicRK4Tableau.explicitStep F_H h 0 1 =
        (h / 6) * (4 * hillPos 1 3.50918 (h / 2) + hillPos 1 3.50918 h) := fun h ↦ by
    obtain ⟨_, _, _, hst⟩ := classicRK4_explicitStep_formula F_H h 0
    have hF0 : F_H 0 = ![1, 0] := by
      ext i; fin_cases i <;> simp [F_H, rules, κ, γ, θ,
        hillPos_zero _ (by norm_num : (0 : ℝ) < 3.50918)]
    have hY1 : 0 + (h / 2) • F_H 0 = ![h / 2, 0] := by
      ext i; fin_cases i <;> simp [hF0, div_eq_inv_mul, mul_comm]
    have hF1 : F_H (0 + (h / 2) • F_H 0) = ![1, hillPos 1 3.50918 (h / 2)] := by
      rw [hY1]; ext i; fin_cases i <;> simp [F_H, rules, κ, γ, θ]
    have hY2 : 0 + (h / 2) • F_H (0 + (h / 2) • F_H 0) =
      ![h / 2, (h / 2) * hillPos 1 3.50918 (h / 2)] := by
      rw [hF1]; ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm]
    have hF2 : F_H (0 + (h / 2) • F_H (0 + (h / 2) • F_H 0)) = ![1, hillPos 1 3.50918 (h / 2)] := by
      rw [hY2]; ext i; fin_cases i <;> simp [F_H, rules, κ, γ, θ]
    have hY3 : 0 + h • F_H (0 + (h / 2) • F_H (0 + (h / 2) • F_H 0)) =
      ![h, h * hillPos 1 3.50918 (h / 2)] := by
      rw [hF2]; ext i; fin_cases i <;> simp
    have hF3 : F_H (0 + h • F_H (0 + (h / 2) • F_H (0 + (h / 2) • F_H 0))) =
      ![1, hillPos 1 3.50918 h] := by
      rw [hY3]; ext i; fin_cases i <;> simp [F_H, rules, κ, γ, θ]
    rw [hst, hF3, hF2, hF1, hF0]
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add]
    ring
  let c₀ : ℝ := 1.3375 / (6 * 1.001) - 1 / 4.50918
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; norm_num
  rintro ⟨C, hC⟩
  have hdiff_lb : ∀ h ∈ Set.Ioc (0 : ℝ) 0.1,
      c₀ * h ^ (4.50918 : ℝ) ≤ ‖classicRK4Tableau.explicitStep F_H h 0 - x h‖ := fun h hh ↦ by
    have hhill_lb : ∀ u ∈ Set.Icc (0 : ℝ) 0.1,
        u ^ (3.50918 : ℝ) / 1.001 ≤ hillPos 1 3.50918 u := fun u hu ↦ by
      have hu4 : u ^ (3.50918 : ℝ) ≤ (0.1 : ℝ) ^ (3 : ℝ) :=
        (Real.rpow_le_rpow hu.1 hu.2 (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num))
      norm_num at hu4
      rw [hillPos_def, Real.one_rpow]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu.1 _)
        (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hu.1 _)) (by linarith)
    have h_half := hhill_lb (h / 2) ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have h_full := hhill_lb h ⟨hh.1.le, hh.2⟩
    have hdiv_pow : (h / 2) ^ (3.50918 : ℝ) = (2 : ℝ) ^ (-3.50918 : ℝ) * h ^ (3.50918 : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hh.1.le (by norm_num),
        ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num), mul_comm]
      norm_num
    have hpow_nn : 0 ≤ h ^ (3.50918 : ℝ) := Real.rpow_nonneg hh.1.le _
    have hsum_lb : 1.3375 * h ^ (3.50918 : ℝ) / 1.001 ≤
        4 * hillPos 1 3.50918 (h / 2) + hillPos 1 3.50918 h := by
      have h2p := two_pow_neg_350918_gt
      have h1' : 1.3375 * h ^ (3.50918 : ℝ) ≤
        (4 * (2 : ℝ) ^ (-3.50918 : ℝ) + 1) * h ^ (3.50918 : ℝ) := by
        gcongr; linarith
      rw [← div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1.001),
        show (4 * (2 : ℝ) ^ (-3.50918 : ℝ) + 1) * h ^ (3.50918 : ℝ) / 1.001 =
          4 * ((h / 2) ^ (3.50918 : ℝ) / 1.001) + h ^ (3.50918 : ℝ) / 1.001 by
          rw [hdiv_pow]; ring] at h1'
      linarith
    have hpow_add : h * h ^ (3.50918 : ℝ) = h ^ (4.50918 : ℝ) := by
      have hadd := Real.rpow_add hh.1 1 3.50918
      rw [Real.rpow_one] at hadd
      rw [← hadd]
      norm_num
    have hrk_lb : (1.3375 / (6 * 1.001)) * h ^ (4.50918 : ℝ) ≤
        classicRK4Tableau.explicitStep F_H h 0 1 := by
      rw [hrk4_eq h]
      calc (1.3375 / (6 * 1.001)) * h ^ (4.50918 : ℝ)
          = (h / 6) * (1.3375 * h ^ (3.50918 : ℝ) / 1.001) := by rw [← hpow_add]; ring
        _ ≤ (h / 6) * (4 * hillPos 1 3.50918 (h / 2) + hillPos 1 3.50918 h) :=
            mul_le_mul_of_nonneg_left hsum_lb (by linarith [hh.1])
    have hx1 := hx_1_ub h ⟨hh.1.le, hh.2.trans (by norm_num)⟩
    have hcoord_le : c₀ * h ^ (4.50918 : ℝ) ≤ classicRK4Tableau.explicitStep F_H h 0 1 - x h 1 := by
      rw [show c₀ * h ^ (4.50918 : ℝ) =
        (1.3375 / (6 * 1.001)) * h ^ (4.50918 : ℝ) - h ^ (4.50918 : ℝ) / 4.50918 by
          dsimp only [c₀]; ring]
      linarith
    exact hcoord_le.trans ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        norm_le_pi_norm (classicRK4Tableau.explicitStep F_H h 0 - x h) 1))
  have hC_ge : ∀ h ∈ Set.Ioc (0 : ℝ) 0.1, c₀ ≤ C * h ^ (0.49082 : ℝ) := fun h hh ↦ by
    have hmul : c₀ * h ^ (4.50918 : ℝ) ≤ C * h ^ 5 :=
      (hdiff_lb h hh).trans (hC h ⟨hh.1, hh.2.trans (by norm_num)⟩)
    rw [show h ^ (5 : ℕ) = h ^ (0.49082 : ℝ) * h ^ (4.50918 : ℝ) by
      rw [← Real.rpow_natCast h 5, ← Real.rpow_add hh.1]; norm_num, ← mul_assoc] at hmul
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hh.1 _)
  have htend : Tendsto (fun h : ℝ ↦ C * h ^ (0.49082 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun h : ℝ ↦ C * h ^ (0.49082 : ℝ)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by norm_num)))
    simpa [Real.zero_rpow (by norm_num : (0.49082 : ℝ) ≠ 0)] using hc.continuousWithinAt.tendsto
  have hlim : c₀ ≤ 0 := ge_of_tendsto htend
    (eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 0.1)) hC_ge)
  linarith

/-- **Proposition 4.1(ii) (non-vacuous RK4 counterexample witness)**: constructs the global exact
trajectory `x` of the 2-gene Hill cascade at `n = 3.50918` starting at `0`, and proves that
classical RK4 fails to achieve an `O(h^5)` error bound near `0`. -/
theorem prop_apriori_hill_rk4_error_fails_example :
    let F_H := multiGeneHillField (fun _ : Fin 2 ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 3.50918
      (fun i : Fin 2 ↦ if i = 0 then .top else .var 0)
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt x (F_H (x t)) (Set.Icc 0 1) t) ∧
      ¬ ∃ C : ℝ, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
        ‖classicRK4Tableau.explicitStep F_H h 0 - x h‖ ≤ C * h ^ 5 := by
  intro F_H
  let g : ℝ → ℝ := fun s ↦ hillPosClamped 1 3.50918 s
  have hg_cont : Continuous g :=
    (contDiff_hillPosClamped_of_lt zero_lt_one (k := 0) (by norm_num)).continuous
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![t, ∫ s in (0 : ℝ)..t, g s]
  have hx0 : x 0 = 0 := by ext i; fin_cases i <;> simp [x]
  have hx_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt x (F_H (x t)) (Set.Icc 0 1) t := by
    intro t ht
    rw [hasDerivWithinAt_pi]
    intro i; fin_cases i
    · change HasDerivWithinAt (fun s ↦ x s 0) (F_H (x t) 0) (Set.Icc 0 1) t
      have h0 : F_H (x t) 0 = 1 := by simp [F_H, multiGeneHillField_apply]
      have hx0_fun : (fun s ↦ x s 0) = id := funext fun s ↦ by simp [x]
      rw [hx0_fun, h0]
      exact hasDerivWithinAt_id t (Set.Icc 0 1)
    · have hi := (intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable 0 t) (hg_cont.stronglyMeasurableAtFilter _ _)
          hg_cont.continuousAt).hasDerivWithinAt (s := Set.Icc 0 1)
      have hge : g t = F_H (x t) 1 := by
        simp [g, max_eq_left ht.1, F_H, multiGeneHillField_apply, x]
      simpa [x, hge] using hi
  exact ⟨x, hx0, hx_deriv, prop_apriori_hill_rk4_error_fails_of_sol hx0 hx_deriv⟩

/-- **Proposition 4.1(ii) (bundled Hill breakdown)**: summarizes all obstructions preventing an
a priori uniform convergence bound `(eq:apriori_bound)` for non-integer Hill exponents `n`. -/
theorem prop_apriori_hill_breakdown.{u} :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {κ γ θ : V → ℝ} {n : ℝ}
        {rules : V → PropFormula V} {i j : V},
        rules i = .var j → 0 < κ i → 0 < θ j → 0 < n → n < 1 →
        Tendsto (fun t ↦ deriv (fun s ↦ multiGeneHillField κ γ θ n rules (Pi.single j s) i) t)
          (𝓝[>] 0) atTop ∧
        ¬ ∃ r > (0 : ℝ), ∃ L : ℝ≥0,
          LipschitzOnWith L (multiGeneHillField κ γ θ n rules)
            {x : V → ℝ | ∀ v, x v ∈ Set.Ico (0 : ℝ) r}) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] {κ γ θ : V → ℝ} {n : ℝ}
        {rules : V → PropFormula V} {i j : V} {k : ℕ},
        rules j = .top → rules i = .var j → κ i ≠ 0 → 0 < κ j → (∀ v, 0 < θ v) →
        (k : ℝ) < n → n < (k : ℝ) + 1 →
        ContDiffOn ℝ k (multiGeneHillField κ γ θ n rules) {x : V → ℝ | ∀ v, 0 ≤ x v} ∧
        ¬ ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
            (fun t : ℝ ↦ multiGeneHillField κ γ θ n rules (Pi.single j t) i) (Set.Ici 0) 0 ∧
        ∀ {x : ℝ → V → ℝ}, x 0 = 0 →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x (multiGeneHillField κ γ θ n rules (x t)) (Set.Ici 0) t) →
          ¬ ContDiffWithinAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (fun t ↦ x t i) (Set.Ici 0) 0) ∧
    (∃ x : ℝ → Fin 2 → ℝ, x 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt x (multiGeneHillField (fun _ : Fin 2 ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
          3.50918 (fun i : Fin 2 ↦ if i = 0 then .top else .var 0) (x t)) (Set.Icc 0 1) t) ∧
      ¬ ∃ C : ℝ, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
        ‖classicRK4Tableau.explicitStep
            (multiGeneHillField (fun _ : Fin 2 ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 3.50918
              (fun i : Fin 2 ↦ if i = 0 then .top else .var 0)) h 0 - x h‖ ≤ C * h ^ 5) ∧
    (∀ {θ n x : ℝ}, 0 < θ → x < 0 → (¬ ∃ m : ℤ, n = m) →
      ((θ : ℂ) ^ (n : ℂ) + (x : ℂ) ^ (n : ℂ) ≠ 0) ∧ (complexHillPos θ n (x : ℂ)).im ≠ 0) :=
  ⟨fun hr hκ hθ hn0 hn1 ↦
      ⟨tendsto_deriv_multiGeneHillField_atTop_of_lt_one hr hκ hθ hn0 hn1,
       not_locallyLipschitz_multiGeneHillField_zero hr hκ.ne' hθ hn0 hn1⟩,
   fun hrj hri hκi hκj hθ hnlo hnhi ↦
      ⟨contDiffOn_multiGeneHillField_of_le _ _ hθ hnlo.le _,
       not_contDiffWithinAt_multiGeneHillField_zero hri hκi (hθ _) hnlo hnhi,
       fun hx0 hx ↦
         prop_apriori_hill_exactSol_not_contDiff hrj hri hκi hκj (hθ _) hnlo hnhi hx0 hx⟩,
   prop_apriori_hill_rk4_error_fails_example,
   fun hθ hx hn ↦ complexHillPos_im_ne_zero_of_neg_of_not_int hθ hx hn⟩

end Papers.arxiv_2605_01056
