module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.Defs
public import Papers.arxiv_2605_30648.ModelsAndAlgorithms
public import Papers.arxiv_2605_30648.NUSProperties
public import Papers.arxiv_2605_30648.ExamplesBinaryBandit
public import Papers.arxiv_2605_30648.SteepestDescent

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Trajectory Existence and General Convergence for Normalized Steepest Descent

Formalizes trajectory existence and the general convergence theorem (`thm:nsd-pl`) for Normalized
Steepest Descent (`NSD`) under `(H₀, H₁)` non-uniform smoothness and the uniform Łojasiewicz
condition from Section 4 (`Sections/SD.tex`) and Appendix D (`Appendix/SD-Proofs.tex`) of
`arXiv:2605.30648v1`: *Convergence of Steepest Descent and Adam under Non-Uniform Smoothness*
by Sharan Vaswani, Yifan Sun, and Reza Babanezhad, under standard Lean axioms.

## Main declarations

- **Trajectory existence & general NSD convergence (`thm:nsd-pl`)**:
  `exists_nsdTrajectory`, `nsd_convergence_pl`.

## Source correspondence

- `Sections/SD.tex` (`\label{thm:nsd-pl}`).
- `Appendix/SD-Proofs.tex` (`\label{thm:nsd-pl}`).
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators
open Set Finset

/-! ### 1. Trajectory Existence and General NSD Convergence (`thm:nsd-pl`) -/

section NSDConvergence

variable {ι : Type*} [Fintype ι]

private noncomputable def nsdSeq {ι : Type*} (η : ℕ → ℝ)
    (dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ₁ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => θ₁
  | 1 => θ₁
  | t + 2 => nsdSeq η dir θ₁ (t + 1) - η (t + 1) • dir (nsdSeq η dir θ₁ (t + 1))

/-- For any Hölder-conjugate pair `(p, q)`, objective `f`, step-size schedule `η`, and
initial point `θ₁`, there exists an NSD trajectory starting at `θ 1 = θ₁`. -/
theorem exists_nsdTrajectory {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (f : EuclideanSpace ℝ ι → ℝ) (η : ℕ → ℝ) (θ₁ : EuclideanSpace ℝ ι) :
    ∃ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ ∧ IsNSDTrajectory p f η θ := by
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x ↦ Classical.choose (exists_unit_lpNorm_inner_eq hpq (gradient f x))
  have hdir : ∀ x : EuclideanSpace ℝ ι, IsNSDDirection p (gradient f x) (dir x) := by
    intro x
    obtain ⟨hd_norm, hd_inner⟩ :=
      Classical.choose_spec (exists_unit_lpNorm_inner_eq hpq (gradient f x))
    rw [isNSDDirection_iff]
    refine ⟨hd_norm, fun u hu ↦ ?_⟩
    calc ⟪u, gradient f x⟫ ≤ |⟪u, gradient f x⟫| := le_abs_self _
      _ ≤ lpNorm p u * lpNorm q (gradient f x) := abs_inner_le_lpNorm_mul_lpNorm hpq u _
      _ ≤ 1 * lpNorm q (gradient f x) := mul_le_mul_of_nonneg_right hu (lpNorm_nonneg hq1 _)
      _ = ⟪dir x, gradient f x⟫ := by rw [one_mul, hd_inner]
  let θ : ℕ → EuclideanSpace ℝ ι := nsdSeq η dir θ₁
  refine ⟨θ, rfl, isNSDTrajectory_iff.mpr fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  exact isNSDStep_iff.mpr ⟨dir (θ (k + 1)), hdir (θ (k + 1)), rfl⟩

/-- Either `f` is identically zero or `f` attains every positive value `ε > 0`
(via discrete gradient-ascent unboundedness + Intermediate Value Theorem). -/
private theorem exists_eq_of_isUniformLojasiewicz_optVal_zero {p q : ℝ≥0∞} {H₀ H₁ τ μ ε : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f)
    (hpl : IsUniformLojasiewicz q τ μ f) (hopt : optVal f = 0) (hε : 0 < ε) :
    (∀ x : EuclideanSpace ℝ ι, f x = 0) ∨ ∃ x : EuclideanSpace ℝ ι, f x = ε := by
  by_cases hall : ∀ x : EuclideanSpace ℝ ι, f x = 0
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨x₀, hx₀_ne⟩ := hall
    have hx₀_pos : 0 < f x₀ := lt_of_le_of_ne (hf.nonneg x₀) (Ne.symm hx₀_ne)
    have hex_ge : ∃ x₁ : EuclideanSpace ℝ ι, ε ≤ f x₁ := by
      by_contra! hlt_all
      obtain ⟨hpq, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
      obtain ⟨⟨hτ0, hτ1⟩, hμ_pos, hgrad_lb⟩ := isUniformLojasiewicz_iff.mp hpl
      have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
      let c : ℝ := μ * (f x₀) ^ τ
      have hc_pos : 0 < c := mul_pos hμ_pos (Real.rpow_pos_of_pos hx₀_pos τ)
      let M : ℝ := H₀ + H₁ * ε + 1
      have hM_pos : 0 < M := by linarith [add_nonneg hH₀ (mul_nonneg hH₁ hε.le)]
      let α : ℝ := min (1 / (Real.sqrt H₁ + 1)) (c / (8 * M))
      have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
      have hstep_asc : ∀ x : EuclideanSpace ℝ ι, f x₀ ≤ f x →
          ∃ x' : EuclideanSpace ℝ ι, f x + α * c / 2 ≤ f x' := fun x hx ↦ by
        obtain ⟨d, hd_norm, hd_inner⟩ := exists_unit_lpNorm_inner_eq hpq (gradient f x)
        let x' := x + α • d
        have hdiff : x - x' = -(α • d) := by dsimp [x']; abel
        have hnorm_diff : lpNorm p (x - x') ≤ α := by
          rw [hdiff, lpNorm_neg p hp1, lpNorm_smul hp1, abs_of_nonneg hα_pos.le]
          exact mul_le_of_le_one_right hα_pos.le hd_norm
        have hsmall : Real.sqrt H₁ * lpNorm p (x - x') ≤ 1 := by
          calc Real.sqrt H₁ * lpNorm p (x - x')
              ≤ (Real.sqrt H₁ + 1) * α :=
                mul_le_mul (by linarith) hnorm_diff (lpNorm_nonneg hp1 _) (by positivity)
            _ ≤ (Real.sqrt H₁ + 1) * (1 / (Real.sqrt H₁ + 1)) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
            _ = 1 := mul_one_div_cancel (by positivity)
        have hsmall_rev : Real.sqrt H₁ * lpNorm p (x' - x) ≤ 1 := by
          simpa [lpNorm_sub_comm hp1 x' x] using hsmall
        have hdesc := nus_descent_ineq_gen hf hnus (x := x') (y := x) hsmall
        have hinner : ⟪gradient f x', x - x'⟫ =
            -α * ⟪d, gradient f x⟫ + ⟪gradient f x' - gradient f x, -(α • d)⟫ := by
          rw [hdiff, inner_neg_right, inner_smul_right, inner_neg_right, inner_smul_right,
            inner_sub_left, real_inner_comm d (gradient f x)]
          ring
        have hlip : |⟪gradient f x' - gradient f x, -(α • d)⟫| ≤
            (H₀ + H₁ * f x) * Real.exp 1 * α ^ 2 := by
          have hgl := nus_grad_lip_gen hf hnus (x := x) (y := x') hsmall_rev
          have hnorm_x'x : lpNorm p (x' - x) ≤ α := by
            simpa [lpNorm_sub_comm hp1 x' x] using hnorm_diff
          calc |⟪gradient f x' - gradient f x, -(α • d)⟫|
              ≤ lpNorm p (-(α • d)) * lpNorm q (gradient f x' - gradient f x) := by
                rw [real_inner_comm]; exact abs_inner_le_lpNorm_mul_lpNorm hpq _ _
            _ = lpNorm q (gradient f x' - gradient f x) * lpNorm p (-(α • d)) := mul_comm _ _
            _ ≤ ((H₀ + H₁ * f x) * Real.exp 1 * lpNorm p (x' - x)) * α :=
                mul_le_mul hgl (by simpa [hdiff] using hnorm_diff) (lpNorm_nonneg hp1 _)
                  (mul_nonneg (mul_nonneg (add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg x)))
                    (Real.exp_nonneg 1)) (lpNorm_nonneg hp1 _))
            _ ≤ ((H₀ + H₁ * f x) * Real.exp 1 * α) * α :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hnorm_x'x
                    (mul_nonneg (add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg x)))
                      (Real.exp_nonneg 1)))
                  hα_pos.le
            _ = (H₀ + H₁ * f x) * Real.exp 1 * α ^ 2 := by ring
        have hL_le : H₀ + H₁ * f x' ≤ M := by
          dsimp [M]; nlinarith [hf.nonneg x', hlt_all x']
        have hL_x : H₀ + H₁ * f x ≤ M := by
          dsimp [M]; nlinarith [hlt_all x]
        have hgrad_ge : c ≤ lpNorm q (gradient f x) := by
          have hg := hgrad_lb x
          rw [hopt, sub_zero] at hg
          exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀_pos.le hx hτ0.le)
            hμ_pos.le).trans hg
        have hquad1 : (H₀ + H₁ * f x') * (lpNorm p (x - x')) ^ 2 ≤ M * α ^ 2 :=
          mul_le_mul hL_le (pow_le_pow_left₀ (lpNorm_nonneg hp1 _) hnorm_diff 2)
            (sq_nonneg _) hM_pos.le
        have hquad2 : ⟪gradient f x' - gradient f x, -(α • d)⟫ ≤ M * 3 * α ^ 2 := by
          have hexp3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
          calc ⟪gradient f x' - gradient f x, -(α • d)⟫
              ≤ |⟪gradient f x' - gradient f x, -(α • d)⟫| := le_abs_self _
            _ ≤ (H₀ + H₁ * f x) * Real.exp 1 * α ^ 2 := hlip
            _ ≤ M * 3 * α ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hL_x hexp3 (Real.exp_nonneg 1) hM_pos.le) (sq_nonneg α)
        have hα_quad : 4 * M * α ^ 2 ≤ α * c / 2 := by
          have hα_le : α ≤ c / (8 * M) := min_le_right _ _
          have h1 : 4 * M * α ≤ c / 2 := by
            have := mul_le_mul_of_nonneg_left hα_le (by positivity : 0 ≤ 4 * M)
            refine this.trans_eq ?_
            field_simp [hM_pos.ne']; ring
          calc 4 * M * α ^ 2 = α * (4 * M * α) := by ring
            _ ≤ α * (c / 2) := mul_le_mul_of_nonneg_left h1 hα_pos.le
            _ = α * c / 2 := by ring
        have hαc : α * c ≤ α * ⟪d, gradient f x⟫ := by
          rw [hd_inner]; exact mul_le_mul_of_nonneg_left hgrad_ge hα_pos.le
        exact ⟨x', by linarith⟩
      have hseq : ∀ n : ℕ, ∃ x : EuclideanSpace ℝ ι, f x₀ + (n : ℝ) * (α * c / 2) ≤ f x := by
        intro n
        induction n with
        | zero => exact ⟨x₀, by simp⟩
        | succ k ih =>
          obtain ⟨x, hx⟩ := ih
          have hx0 : f x₀ ≤ f x := by linarith [show 0 ≤ (k : ℝ) * (α * c / 2) by positivity]
          obtain ⟨x', hx'⟩ := hstep_asc x hx0
          exact ⟨x', by push_cast; linarith⟩
      obtain ⟨N, hN⟩ := exists_nat_gt ((ε - f x₀) / (α * c / 2))
      obtain ⟨xN, hxN⟩ := hseq N
      have hlt := hlt_all xN
      rw [div_lt_iff₀ (by positivity)] at hN
      linarith
    obtain ⟨x₁, hx₁⟩ := hex_ge
    have : Nonempty (EuclideanSpace ℝ ι) := ⟨x₁⟩
    have hopt_lt : ⨅ θ : EuclideanSpace ℝ ι, f θ < ε := by
      rw [← optVal_def, hopt]; exact hε
    obtain ⟨x₂, hx₂⟩ := (ciInf_lt_iff hf.bddBelow_range).mp hopt_lt
    let φ : ℝ → ℝ := fun t ↦ f (x₂ + t • (x₁ - x₂))
    have hφ_cont : Continuous φ :=
      hf.contDiff.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hmem : ε ∈ Icc (φ 0) (φ 1) := by
      simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel]
      exact ⟨hx₂.le, hx₁⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hmem
    exact Or.inr ⟨x₂ + t • (x₁ - x₂), ht⟩

private lemma nsd_step_quad_bound {p q : ℝ≥0∞} {H₀ H₁ τ μ η : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f)
    (hpl : IsUniformLojasiewicz q τ μ f) (hopt : optVal f = 0)
    (hη0 : 0 ≤ η) (hη_step : Real.sqrt H₁ * η ≤ 1) {x y : EuclideanSpace ℝ ι}
    (hstep : IsNSDStep p f η x y) :
    f y ≤ f x - η * μ * (f x) ^ τ + (H₀ + H₁ * f x) * η ^ 2 := by
  have hdesc := sd_descent hf hnus hη0 hη_step hstep
  obtain ⟨_, _, hgrad_lb⟩ := isUniformLojasiewicz_iff.mp hpl
  have hgx := hgrad_lb x
  rw [hopt, sub_zero] at hgx
  have hmul : η * (μ * (f x) ^ τ) ≤ η * lpNorm q (gradient f x) :=
    mul_le_mul_of_nonneg_left hgx hη0
  linarith

private lemma convex_rpow_step_le {τ η μ H₀ H₁ M s : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hη0 : 0 ≤ η) (hμ0 : 0 ≤ μ) (hM_pos : 0 < M) (h0 : H₀ * η ^ 2 ≤ M)
    (hM : M - η * μ * M ^ τ + (H₀ + H₁ * M) * η ^ 2 ≤ M) (hs : s ∈ Set.Icc 0 M) :
    s - η * μ * s ^ τ + (H₀ + H₁ * s) * η ^ 2 ≤ M := by
  let t : ℝ := s / M
  have ht0 : 0 ≤ t := div_nonneg hs.1 hM_pos.le
  have ht1 : t ≤ 1 := (div_le_one hM_pos).mpr hs.2
  have hs_eq : s = t * M := (div_mul_cancel₀ s hM_pos.ne').symm
  have ht_rpow : t ≤ t ^ τ := by
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · rw [← ht_zero, Real.zero_rpow hτ0.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hτ1
  have hs_rpow : t * M ^ τ ≤ s ^ τ := by
    rw [hs_eq, Real.mul_rpow ht0 hM_pos.le]
    exact mul_le_mul_of_nonneg_right ht_rpow (Real.rpow_nonneg hM_pos.le τ)
  have hneg : -(η * μ * s ^ τ) ≤ -(t * (η * μ * M ^ τ)) := by
    have := mul_le_mul_of_nonneg_left hs_rpow (mul_nonneg hη0 hμ0)
    linarith
  calc s - η * μ * s ^ τ + (H₀ + H₁ * s) * η ^ 2
      ≤ t * M - t * (η * μ * M ^ τ) + (H₀ + H₁ * (t * M)) * η ^ 2 := by
        calc s - η * μ * s ^ τ + (H₀ + H₁ * s) * η ^ 2
            = t * M - η * μ * s ^ τ + (H₀ + H₁ * (t * M)) * η ^ 2 := by rw [← hs_eq]
          _ ≤ t * M - t * (η * μ * M ^ τ) + (H₀ + H₁ * (t * M)) * η ^ 2 := by linarith
    _ = (1 - t) * (H₀ * η ^ 2) + t * (M - η * μ * M ^ τ + (H₀ + H₁ * M) * η ^ 2) := by ring
    _ ≤ (1 - t) * M + t * M :=
        add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hM ht0)
    _ = M := by ring

private lemma exp_decay_hitting_time {A η δ : ℝ} (hA : 0 < A) (hη : 0 < η) (hδ : 0 < δ)
    {u : ℕ → ℝ}
    (h_inv : ∀ t : ℕ, 1 ≤ t → u t ≤ δ → u (t + 1) ≤ δ)
    (h_dec : ∀ t : ℕ, 1 ≤ t → δ < u t → u (t + 1) ≤ (1 - A * η / 2) * u t)
    {T : ℕ} (hT : (2 / (A * η)) * Real.log (max 1 (u 1 / δ)) ≤ (T : ℝ)) :
    ∀ t : ℕ, T ≤ t → u (t + 1) ≤ δ := by
  have hkeep : ∀ k m : ℕ, k ≤ m → u (k + 1) ≤ δ → u (m + 1) ≤ δ := by
    intro k m hkm huk
    induction m, hkm using Nat.le_induction with
    | base => exact huk
    | succ j hj ih => exact h_inv (j + 1) (Nat.le_add_left 1 j) ih
  suffices hhit : ∃ k ≤ T, u (k + 1) ≤ δ by
    obtain ⟨k, hkT, huk⟩ := hhit
    intro t htT
    exact hkeep k t (hkT.trans htT) huk
  by_contra! hall
  have hu1_gt : δ < u 1 := hall 0 (Nat.zero_le T)
  have hu1_pos : 0 < u 1 := hδ.trans hu1_gt
  have hmax : max 1 (u 1 / δ) = u 1 / δ := max_eq_right ((one_lt_div hδ).mpr hu1_gt).le
  rw [hmax] at hT
  have hAη_pos : 0 < A * η := mul_pos hA hη
  rcases lt_or_ge (1 - A * η / 2) 0 with hneg | hnonneg
  · have hlog_pos : 0 < Real.log (u 1 / δ) := Real.log_pos ((one_lt_div hδ).mpr hu1_gt)
    have hT_pos : 1 ≤ T := by
      by_contra hT0
      have hT0' : T = 0 := by omega
      subst hT0'
      have hpos : 0 < (2 / (A * η)) * Real.log (u 1 / δ) := by positivity
      simp only [Nat.cast_zero] at hT; linarith
    have hu2_le : u 2 ≤ 0 :=
      (h_dec 1 le_rfl hu1_gt).trans (mul_nonpos_of_nonpos_of_nonneg hneg.le hu1_pos.le)
    have hu2_gt : δ < u 2 := hall 1 hT_pos
    linarith
  · have hpow : ∀ m : ℕ, m ≤ T → u (m + 1) ≤ (1 - A * η / 2) ^ m * u 1 := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        calc u (k + 2) ≤ (1 - A * η / 2) * u (k + 1) :=
              h_dec (k + 1) (Nat.le_add_left 1 k) (hall k (Nat.le_of_succ_le hm))
          _ ≤ (1 - A * η / 2) * ((1 - A * η / 2) ^ k * u 1) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) hnonneg
          _ = (1 - A * η / 2) ^ (k + 1) * u 1 := by rw [pow_succ']; ring
    have hexp_pow : (1 - A * η / 2) ^ T ≤ Real.exp (-(T : ℝ) * (A * η / 2)) := by
      calc (1 - A * η / 2) ^ T ≤ (Real.exp (-(A * η / 2))) ^ T :=
            pow_le_pow_left₀ hnonneg (by linarith [Real.add_one_le_exp (-(A * η / 2))]) T
        _ = Real.exp (-(T : ℝ) * (A * η / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hlog_le : Real.log (u 1 / δ) ≤ (T : ℝ) * (A * η / 2) := by
      calc Real.log (u 1 / δ) = (A * η / 2) * ((2 / (A * η)) * Real.log (u 1 / δ)) := by
            field_simp [hAη_pos.ne']
        _ ≤ (A * η / 2) * (T : ℝ) := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = (T : ℝ) * (A * η / 2) := mul_comm _ _
    have hle_δ : u (T + 1) ≤ δ := by
      calc u (T + 1) ≤ (1 - A * η / 2) ^ T * u 1 := hpow T le_rfl
        _ ≤ Real.exp (-(T : ℝ) * (A * η / 2)) * u 1 :=
            mul_le_mul_of_nonneg_right hexp_pow hu1_pos.le
        _ ≤ Real.exp (-Real.log (u 1 / δ)) * u 1 :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hu1_pos.le
        _ = (u 1 / δ)⁻¹ * u 1 := by rw [Real.exp_neg, Real.exp_log (div_pos hu1_pos hδ)]
        _ = δ := by field_simp [hu1_pos.ne', hδ.ne']
    linarith [hall T le_rfl]

private lemma log_max_div_split {u ε B : ℝ} (hu : 0 ≤ u) (hε : 0 < ε) (hB : 0 ≤ B) :
    B * Real.log (max 1 (u / ε)) ≤
      (B / ε) * Real.log (max 1 (u / ε)) + B * Real.log (max 1 u) := by
  have hlog_nn : 0 ≤ Real.log (max 1 (u / ε)) := Real.log_nonneg (le_max_left 1 _)
  rcases le_or_gt ε 1 with hε1 | hε1
  · have h1_le : 1 ≤ 1 / ε := one_le_one_div hε hε1
    have hmul : 1 * Real.log (max 1 (u / ε)) ≤ (1 / ε) * Real.log (max 1 (u / ε)) :=
      mul_le_mul_of_nonneg_right h1_le hlog_nn
    have hB_mul : B * Real.log (max 1 (u / ε)) ≤ (B / ε) * Real.log (max 1 (u / ε)) := by
      calc B * Real.log (max 1 (u / ε)) = B * (1 * Real.log (max 1 (u / ε))) := by ring
        _ ≤ B * ((1 / ε) * Real.log (max 1 (u / ε))) := mul_le_mul_of_nonneg_left hmul hB
        _ = (B / ε) * Real.log (max 1 (u / ε)) := by ring
    linarith [mul_nonneg hB (Real.log_nonneg (le_max_left 1 u))]
  · have hu_div : u / ε ≤ u := div_le_self hu hε1.le
    have hmax_le : max 1 (u / ε) ≤ max 1 u := max_le_max_left 1 hu_div
    have hlog_le : Real.log (max 1 (u / ε)) ≤ Real.log (max 1 u) :=
      Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) hmax_le
    linarith [mul_le_mul_of_nonneg_left hlog_le hB,
      mul_nonneg (div_nonneg hB hε.le) hlog_nn]

private lemma phase2_conv_helper {H₀' H₁ τ μ η ηBar ε M_init : ℝ}
    (hH₀'_pos : 0 < H₀') (hH₁ : 0 ≤ H₁) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ_pos : 0 < μ) (hηBar_pos : 0 < ηBar) (hε : 0 < ε)
    (hη_eq : η = min ηBar (μ * ε ^ τ / (2 * (2 * H₀'))))
    (hinv_cond : min ηBar (μ * ε ^ τ / (2 * (2 * H₀'))) * μ * max 1 τ * ε ^ (τ - 1) ≤ 1)
    (hstay_ε : ∀ s : ℝ, s ∈ Set.Icc 0 ε → s - η * μ * s ^ τ + η ^ 2 * (2 * H₀') ≤ ε)
    {T₂ : ℕ}
    (hT₂_eq_of_gt : ε < M_init →
      T₂ = Nat.ceil (sdPhase2Threshold μ (2 * H₀') τ ηBar ε M_init))
    {u : ℕ → ℝ} (hu_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ u t)
    (hu_ub : ∀ t : ℕ, 1 ≤ t → u t ≤ H₀' / H₁ ∨ H₁ = 0)
    (hstep_u : ∀ t : ℕ, 1 ≤ t → u (t + 1) ≤ u t - η * μ * (u t) ^ τ + (H₀' + H₁ * u t) * η ^ 2)
    (hu1_le : u 1 ≤ M_init) :
    ∀ t : ℕ, T₂ ≤ t → u (t + 1) ≤ ε := by
  have hstep_2H₀ : ∀ t : ℕ, 1 ≤ t →
      u (t + 1) ≤ u t - η * μ * (u t) ^ τ + η ^ 2 * (2 * H₀') := by
    intro t ht
    have hH₁_ut : H₁ * u t ≤ H₀' := by
      rcases hu_ub t ht with hle | h1
      · rcases eq_or_lt_of_le hH₁ with h1 | h1
        · rw [← h1, zero_mul]; exact hH₀'_pos.le
        · rw [mul_comm]; exact (le_div_iff₀ h1).mp hle
      · rw [h1, zero_mul]; exact hH₀'_pos.le
    have hs := hstep_u t ht
    have h1 : H₀' + H₁ * u t ≤ 2 * H₀' := by linarith only [hH₁_ut]
    have hq : (H₀' + H₁ * u t) * η ^ 2 ≤ η ^ 2 * (2 * H₀') :=
      (mul_le_mul_of_nonneg_right h1 (sq_nonneg η)).trans_eq (mul_comm _ _)
    linarith only [hs, hq]
  have hrec_u : ∀ t : ℕ, 1 ≤ t →
      let η' := min ηBar (μ * ε ^ τ / (2 * (2 * H₀')))
      u (t + 1) ≤ u t - η' * μ * (u t) ^ τ + η' ^ 2 * (2 * H₀') := by
    intro t ht; rw [← hη_eq]; exact hstep_2H₀ t ht
  obtain ⟨_, hp2⟩ := sd_recurrence_phase2 hμ_pos (by positivity : 0 < 2 * H₀') hτ0
    hηBar_pos hε hu_nn hrec_u hinv_cond
  rcases le_or_gt (u 1) ε with hu1_ε | hu1_ε
  · intro t _
    have hstay_u : ∀ m : ℕ, u (m + 1) ≤ ε := fun m ↦ by
      induction m with
      | zero => exact hu1_ε
      | succ k ih =>
        exact (hstep_2H₀ (k + 1) (Nat.le_add_left 1 k)).trans
          (hstay_ε (u (k + 1)) ⟨hu_nn (k + 1) (Nat.le_add_left 1 k), ih⟩)
    exact hstay_u t
  · have hT₂_eq := hT₂_eq_of_gt (hu1_ε.trans_le hu1_le)
    have hthresh_mono : sdPhase2Threshold μ (2 * H₀') τ ηBar ε (u 1) ≤
        sdPhase2Threshold μ (2 * H₀') τ ηBar ε M_init := by
      rcases lt_trichotomy τ 1 with hτ_lt | rfl | hτ_gt
      · rw [sdPhase2Threshold_def, sdPhase2Threshold_def]
        simp only [hτ_lt.ne, ↓reduceIte, hτ_lt]
        have hrpow : (u 1) ^ (1 - τ) ≤ M_init ^ (1 - τ) :=
          Real.rpow_le_rpow (hu_nn 1 le_rfl) hu1_le (sub_pos.mpr hτ_lt).le
        have hmax_nn : 0 ≤ max (1 / ηBar) (2 * (2 * H₀') / (μ * ε ^ τ)) :=
          le_max_of_le_left (by positivity)
        have hden_pos : 0 < μ * (1 - τ) := mul_pos hμ_pos (sub_pos.mpr hτ_lt)
        gcongr
      · rw [sdPhase2Threshold_def, sdPhase2Threshold_def]
        simp only [↓reduceIte]
        have hlog : Real.log (u 1 / ε) ≤ Real.log (M_init / ε) :=
          Real.log_le_log (div_pos (hε.trans hu1_ε) hε) (div_le_div_of_nonneg_right hu1_le hε.le)
        have hfac_nn : 0 ≤ 2 * max (1 / ηBar) (2 * (2 * H₀') / (μ * ε)) / μ := by
          have : 0 ≤ max (1 / ηBar) (2 * (2 * H₀') / (μ * ε)) :=
            le_max_of_le_left (by positivity)
          positivity
        gcongr
      · exact absurd hτ1 (not_le_of_gt hτ_gt)
    intro t htT
    have hceil : sdPhase2Threshold μ (2 * H₀') τ ηBar ε (u 1) ≤ (t : ℝ) :=
      hthresh_mono.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hT₂_eq ▸ htT)))
    exact hp2 t hceil

private lemma nsd_conv_case2_pos {p q : ℝ≥0∞} {H₀' H₁ τ μ ε M₀ ηBar K_η L_p1 A_p1 C₁ C₂ η : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {θ₁ : EuclideanSpace ℝ ι}
    (hf : IsNonnegC2 f) (hnus' : IsNUS p q H₀' H₁ f)
    (hpl : IsUniformLojasiewicz q τ μ f) (hopt : optVal f = 0)
    (hH₀'_pos : 0 < H₀') (hH₁_pos : 0 < H₁) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hμ_pos : 0 < μ)
    (hM₀_pos : 0 < M₀) (hfθ₁_le_M₀ : f θ₁ ≤ M₀) (hδ₁_le_M₀ : H₀' / H₁ ≤ M₀)
    (hηBar_pos : 0 < ηBar) (hηBar_sqrt : ηBar ≤ 1 / Real.sqrt H₁)
    (hηBar_quad : ηBar ≤ μ / (4 * H₁ * M₀ ^ (1 - τ)))
    (hK_η_pos : 0 < K_η) (hL_p1 : L_p1 = Real.log (max 1 (f θ₁ / (H₀' / H₁))))
    (hA_p1 : A_p1 = μ / M₀ ^ (1 - τ)) (hA_p1_pos : 0 < A_p1)
    (hC₁ : C₁ = if τ = 1 then (2 / A_p1) * (K_η + 1 / ηBar) + (2 / μ) * (K_η + 1 / ηBar)
      else ((2 / A_p1) * L_p1 + (2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * K_η)
    (hC₂ : C₂ = if τ = 1 then ((2 / A_p1) * (1 / ηBar) + (2 / μ) * (1 / ηBar)) *
        Real.log (max 1 (f θ₁)) + 3
      else ((2 / A_p1) * L_p1 + (2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (1 / ηBar) + 3)
    (hε : 0 < ε) (hε_le_δ₁ : ε ≤ H₀' / H₁)
    (hη_pos : 0 < η) (hη_le_ub : η ≤ (μ / (4 * H₀')) * ε ^ τ) (hη_step : Real.sqrt H₁ * η ≤ 1)
    (hinv_η : 1 / η ≤ K_η / ε ^ τ + 1 / ηBar) (hη_eq' : η = min ηBar (μ * ε ^ τ / (2 * (2 * H₀'))))
    (hinv_cond : min ηBar (μ * ε ^ τ / (2 * (2 * H₀'))) * μ * max 1 τ * ε ^ (τ - 1) ≤ 1)
    (hstay_ε : ∀ s : ℝ, s ∈ Set.Icc 0 ε → s - η * μ * s ^ τ + η ^ 2 * (2 * H₀') ≤ ε)
    {T₂ : ℕ}
    (hT₂_gt : ε < f θ₁ → T₂ = Nat.ceil (sdPhase2Threshold μ (2 * H₀') τ ηBar ε (f θ₁)))
    (hT₂_le : (T₂ : ℝ) ≤ (if τ = 1 then
        ((2 / μ) * (K_η + 1 / ηBar) / ε) * Real.log (max 1 (f θ₁ / ε)) +
          (2 / μ) * (1 / ηBar) * Real.log (max 1 (f θ₁)) + 2
        else ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * K_η / ε ^ τ +
          ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (1 / ηBar) + 2)) :
    ∃ η' ∈ Set.Ioc 0 ((μ / (4 * H₀')) * ε ^ τ), ∃ T : ℕ,
      (T : ℝ) ≤ (if τ = 1 then (C₁ / ε) * Real.log (max 1 (f θ₁ / ε)) + C₂
        else C₁ / ε ^ τ + C₂) ∧
      ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ → IsNSDTrajectory p f (fun _ ↦ η') θ →
        ∀ t : ℕ, T ≤ t → f (θ (t + 1)) ≤ ε := by
  let δ₁ : ℝ := H₀' / H₁
  have hδ₁_pos : 0 < δ₁ := div_pos hH₀'_pos hH₁_pos
  have hδ₁_le_M₀' : δ₁ ≤ M₀ := hδ₁_le_M₀
  have hη_le_bar : η ≤ ηBar := hη_eq' ▸ min_le_left _ _
  have hη_sqrt : η ≤ 1 / Real.sqrt H₁ := hη_le_bar.trans hηBar_sqrt
  have hη_quad : η ≤ A_p1 / (4 * H₁) := by
    refine hη_le_bar.trans (hηBar_quad.trans_eq ?_)
    rw [hA_p1]; ring
  have hη_sq_H₁ : η ^ 2 ≤ 1 / H₁ := by
    calc η ^ 2 ≤ (1 / Real.sqrt H₁) ^ 2 := pow_le_pow_left₀ hη_pos.le hη_sqrt 2
      _ = 1 / H₁ := by rw [one_div_pow, Real.sq_sqrt hH₁_pos.le]
  have h0_M₀ : H₀' * η ^ 2 ≤ M₀ := by
    calc H₀' * η ^ 2 ≤ H₀' * (1 / H₁) := mul_le_mul_of_nonneg_left hη_sq_H₁ hH₀'_pos.le
      _ = δ₁ := mul_one_div H₀' H₁
      _ ≤ M₀ := hδ₁_le_M₀'
  have hM₀_step : M₀ - η * μ * M₀ ^ τ + (H₀' + H₁ * M₀) * η ^ 2 ≤ M₀ := by
    have hH₀_le : H₀' ≤ H₁ * M₀ := by rw [mul_comm]; exact (div_le_iff₀ hH₁_pos).mp hδ₁_le_M₀'
    have hAM : A_p1 * M₀ = μ * M₀ ^ τ := by
      rw [hA_p1]
      have hr : M₀ ^ τ * M₀ ^ (1 - τ) = M₀ := by
        rw [← Real.rpow_add hM₀_pos, add_sub_cancel, Real.rpow_one]
      rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hM₀_pos _).ne']
      linarith only [show μ * M₀ = μ * (M₀ ^ τ * M₀ ^ (1 - τ)) by rw [hr]]
    have hquad : 2 * H₁ * M₀ * η ^ 2 ≤ (1 / 2) * (η * μ * M₀ ^ τ) := by
      have h1 : η * (4 * H₁) ≤ A_p1 := (le_div_iff₀ (by positivity)).mp hη_quad
      calc 2 * H₁ * M₀ * η ^ 2 = (1 / 2) * η * (η * (4 * H₁)) * M₀ := by ring
        _ ≤ (1 / 2) * η * A_p1 * M₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hM₀_pos.le
        _ = (1 / 2) * (η * (A_p1 * M₀)) := by ring
        _ = (1 / 2) * (η * μ * M₀ ^ τ) := by rw [hAM]; ring
    have hpos_term : 0 ≤ η * μ * M₀ ^ τ := by positivity
    have hquad_2 : (H₀' + H₁ * M₀) * η ^ 2 ≤ 2 * H₁ * M₀ * η ^ 2 := by
      have : H₀' + H₁ * M₀ ≤ 2 * H₁ * M₀ := by linarith only [hH₀_le]
      calc (H₀' + H₁ * M₀) * η ^ 2 ≤ (2 * H₁ * M₀) * η ^ 2 :=
            mul_le_mul_of_nonneg_right this (sq_nonneg η)
        _ = 2 * H₁ * M₀ * η ^ 2 := by ring
    linarith only [hquad, hquad_2, hpos_term]
  have h0_δ₁ : H₀' * η ^ 2 ≤ δ₁ := by
    calc H₀' * η ^ 2 ≤ H₀' * (1 / H₁) := mul_le_mul_of_nonneg_left hη_sq_H₁ hH₀'_pos.le
      _ = δ₁ := mul_one_div H₀' H₁
  have hδ₁_step : δ₁ - η * μ * δ₁ ^ τ + (H₀' + H₁ * δ₁) * η ^ 2 ≤ δ₁ := by
    have hH₀_eq : H₁ * δ₁ = H₀' := mul_div_cancel₀ H₀' hH₁_pos.ne'
    have hrpow_le : δ₁ ^ (1 - τ) ≤ M₀ ^ (1 - τ) :=
      Real.rpow_le_rpow hδ₁_pos.le hδ₁_le_M₀' (sub_nonneg.mpr hτ1)
    have hA_le : A_p1 ≤ μ / δ₁ ^ (1 - τ) :=
      hA_p1 ▸ div_le_div_of_nonneg_left hμ_pos.le (Real.rpow_pos_of_pos hδ₁_pos _) hrpow_le
    have hAδ : (μ / δ₁ ^ (1 - τ)) * δ₁ = μ * δ₁ ^ τ := by
      have hr : δ₁ ^ τ * δ₁ ^ (1 - τ) = δ₁ := by
        rw [← Real.rpow_add hδ₁_pos, add_sub_cancel, Real.rpow_one]
      rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hδ₁_pos _).ne']
      linarith only [show μ * δ₁ = μ * (δ₁ ^ τ * δ₁ ^ (1 - τ)) by rw [hr]]
    have hquad : 2 * H₁ * δ₁ * η ^ 2 ≤ (1 / 2) * (η * μ * δ₁ ^ τ) := by
      have h1 : η * (4 * H₁) ≤ μ / δ₁ ^ (1 - τ) :=
        ((le_div_iff₀ (by positivity)).mp hη_quad).trans hA_le
      calc 2 * H₁ * δ₁ * η ^ 2 = (1 / 2) * η * (η * (4 * H₁)) * δ₁ := by ring
        _ ≤ (1 / 2) * η * (μ / δ₁ ^ (1 - τ)) * δ₁ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hδ₁_pos.le
        _ = (1 / 2) * (η * ((μ / δ₁ ^ (1 - τ)) * δ₁)) := by ring
        _ = (1 / 2) * (η * μ * δ₁ ^ τ) := by rw [hAδ]; ring
    have hpos_term : 0 ≤ η * μ * δ₁ ^ τ := by positivity
    have hquad_2 : (H₀' + H₁ * δ₁) * η ^ 2 ≤ 2 * H₁ * δ₁ * η ^ 2 := by
      have : H₀' + H₁ * δ₁ ≤ 2 * H₁ * δ₁ := by linarith only [hH₀_eq]
      calc (H₀' + H₁ * δ₁) * η ^ 2 ≤ (2 * H₁ * δ₁) * η ^ 2 :=
            mul_le_mul_of_nonneg_right this (sq_nonneg η)
        _ = 2 * H₁ * δ₁ * η ^ 2 := by ring
    linarith only [hquad, hquad_2, hpos_term]
  let T₁ : ℕ := if f θ₁ ≤ δ₁ then 0 else Nat.ceil ((2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁)))
  have hT₁_le : (T₁ : ℝ) ≤ (if τ = 1 then
      ((2 / A_p1) * (K_η + 1 / ηBar) / ε) * Real.log (max 1 (f θ₁ / ε)) +
        (2 / A_p1) * (1 / ηBar) * Real.log (max 1 (f θ₁)) + 1
      else ((2 / A_p1) * L_p1) * K_η / ε ^ τ + ((2 / A_p1) * L_p1) * (1 / ηBar) + 1) := by
    by_cases hτ_eq : τ = 1
    · simp only [hτ_eq, ↓reduceIte]
      by_cases hf_δ₁ : f θ₁ ≤ δ₁
      · have hT₁0 : T₁ = 0 := ite_eq_left hf_δ₁
        rw [hT₁0, Nat.cast_zero]
        have hlog1 : 0 ≤ Real.log (max 1 (f θ₁ / ε)) := Real.log_nonneg (le_max_left 1 _)
        have hlog2 : 0 ≤ Real.log (max 1 (f θ₁)) := Real.log_nonneg (le_max_left 1 _)
        positivity
      · have hT₁eq : T₁ = Nat.ceil ((2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁))) :=
          ite_eq_right hf_δ₁
        rw [hT₁eq]
        have hnn : 0 ≤ (2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁)) :=
          mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))
        have hceil_le : (Nat.ceil ((2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁))) : ℝ) ≤
            (2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁)) + 1 := (Nat.ceil_lt_add_one hnn).le
        have hdiv_le : f θ₁ / δ₁ ≤ f θ₁ / ε := div_le_div_of_nonneg_left (hf.nonneg θ₁) hε hε_le_δ₁
        have hlog_le : Real.log (max 1 (f θ₁ / δ₁)) ≤ Real.log (max 1 (f θ₁ / ε)) :=
          Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) (max_le_max_left 1 hdiv_le)
        have hinv_1 : 1 / η ≤ K_η / ε + 1 / ηBar := by simpa [hτ_eq] using hinv_η
        have hsplit := log_max_div_split (hf.nonneg θ₁) hε
          (by positivity : 0 ≤ (2 / A_p1) * (1 / ηBar))
        have hlog_nn : 0 ≤ Real.log (max 1 (f θ₁ / δ₁)) := Real.log_nonneg (le_max_left 1 _)
        have hprod : (2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁)) ≤
            ((2 / A_p1) * (K_η + 1 / ηBar) / ε) * Real.log (max 1 (f θ₁ / ε)) +
              (2 / A_p1) * (1 / ηBar) * Real.log (max 1 (f θ₁)) := by
          calc (2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁))
              = (2 / A_p1) * (1 / η) * Real.log (max 1 (f θ₁ / δ₁)) := by ring
            _ ≤ (2 / A_p1) * (K_η / ε + 1 / ηBar) * Real.log (max 1 (f θ₁ / ε)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv_1 (by positivity)) hlog_le
                  hlog_nn (by positivity)
            _ = ((2 / A_p1) * K_η / ε) * Real.log (max 1 (f θ₁ / ε)) +
                  ((2 / A_p1) * (1 / ηBar)) * Real.log (max 1 (f θ₁ / ε)) := by ring
            _ ≤ ((2 / A_p1) * K_η / ε) * Real.log (max 1 (f θ₁ / ε)) +
                  (((2 / A_p1) * (1 / ηBar) / ε) * Real.log (max 1 (f θ₁ / ε)) +
                    (2 / A_p1) * (1 / ηBar) * Real.log (max 1 (f θ₁))) :=
                add_le_add le_rfl hsplit
            _ = ((2 / A_p1) * (K_η + 1 / ηBar) / ε) * Real.log (max 1 (f θ₁ / ε)) +
                  (2 / A_p1) * (1 / ηBar) * Real.log (max 1 (f θ₁)) := by ring
        linarith only [hceil_le, hprod]
    · simp only [hτ_eq, ↓reduceIte]
      have hL_nn : 0 ≤ L_p1 := by rw [hL_p1]; exact Real.log_nonneg (le_max_left 1 _)
      by_cases hf_δ₁ : f θ₁ ≤ δ₁
      · have hT₁0 : T₁ = 0 := ite_eq_left hf_δ₁
        rw [hT₁0, Nat.cast_zero]; positivity
      · have hT₁eq : T₁ = Nat.ceil ((2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁))) :=
          ite_eq_right hf_δ₁
        rw [hT₁eq]
        have hnn : 0 ≤ (2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁)) :=
          mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))
        have hceil_le : (Nat.ceil ((2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁))) : ℝ) ≤
            (2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁)) + 1 := (Nat.ceil_lt_add_one hnn).le
        have hL_eq : Real.log (max 1 (f θ₁ / δ₁)) = L_p1 := hL_p1.symm
        have hprod : (2 / (A_p1 * η)) * Real.log (max 1 (f θ₁ / δ₁)) ≤
            ((2 / A_p1) * L_p1) * K_η / ε ^ τ + ((2 / A_p1) * L_p1) * (1 / ηBar) := by
          rw [hL_eq]
          calc (2 / (A_p1 * η)) * L_p1 = ((2 / A_p1) * L_p1) * (1 / η) := by ring
            _ ≤ ((2 / A_p1) * L_p1) * (K_η / ε ^ τ + 1 / ηBar) :=
                mul_le_mul_of_nonneg_left hinv_η (by positivity)
            _ = ((2 / A_p1) * L_p1) * K_η / ε ^ τ + ((2 / A_p1) * L_p1) * (1 / ηBar) := by ring
        linarith only [hceil_le, hprod]
  refine ⟨η, ⟨hη_pos, hη_le_ub⟩, T₁ + T₂, ?_, fun θ hθ1 htraj t htT ↦ ?_⟩
  · push_cast
    rw [hC₁, hC₂]
    by_cases hτ_eq : τ = 1
    · simp only [hτ_eq, ↓reduceIte] at hT₁_le hT₂_le ⊢
      have hsum_add : ((2 / A_p1) * (K_η + 1 / ηBar) + (2 / μ) * (K_η + 1 / ηBar)) / ε *
          Real.log (max 1 (f θ₁ / ε)) +
          (((2 / A_p1) * (1 / ηBar) + (2 / μ) * (1 / ηBar)) *
            Real.log (max 1 (f θ₁)) + 3) =
          ((2 / A_p1) * (K_η + 1 / ηBar) / ε * Real.log (max 1 (f θ₁ / ε)) +
            (2 / A_p1) * (1 / ηBar) * Real.log (max 1 (f θ₁)) + 1) +
          ((2 / μ) * (K_η + 1 / ηBar) / ε * Real.log (max 1 (f θ₁ / ε)) +
            (2 / μ) * (1 / ηBar) * Real.log (max 1 (f θ₁)) + 2) := by ring
      rw [hsum_add]; linarith only [hT₁_le, hT₂_le]
    · simp only [hτ_eq, ↓reduceIte] at hT₁_le hT₂_le ⊢
      have hsum_add : ((2 / A_p1) * L_p1 + 2 * (f θ₁) ^ (1 - τ) / (μ * (1 - τ))) *
          K_η / ε ^ τ +
          (((2 / A_p1) * L_p1 + 2 * (f θ₁) ^ (1 - τ) / (μ * (1 - τ))) *
            (1 / ηBar) + 3) =
          ((2 / A_p1) * L_p1 * K_η / ε ^ τ +
            (2 / A_p1) * L_p1 * (1 / ηBar) + 1) +
          (2 * (f θ₁) ^ (1 - τ) / (μ * (1 - τ)) * K_η / ε ^ τ +
            2 * (f θ₁) ^ (1 - τ) / (μ * (1 - τ)) * (1 / ηBar) + 2) := by ring
      rw [hsum_add]; linarith only [hT₁_le, hT₂_le]
  · have htraj' := isNSDTrajectory_iff.mp htraj
    have hbound_M₀ : ∀ m : ℕ, 1 ≤ m → f (θ m) ≤ M₀ := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => rw [hθ1]; exact hfθ₁_le_M₀
      | succ k hk ih =>
        exact (nsd_step_quad_bound hf hnus' hpl hopt hη_pos.le hη_step (htraj' k hk)).trans
          (convex_rpow_step_le hτ0 hτ1 hη_pos.le hμ_pos.le hM₀_pos h0_M₀ hM₀_step
            ⟨hf.nonneg (θ k), ih⟩)
    have h_inv_δ₁ : ∀ m : ℕ, 1 ≤ m → f (θ m) ≤ δ₁ → f (θ (m + 1)) ≤ δ₁ := fun m hm hle ↦
      (nsd_step_quad_bound hf hnus' hpl hopt hη_pos.le hη_step (htraj' m hm)).trans
        (convex_rpow_step_le hτ0 hτ1 hη_pos.le hμ_pos.le hδ₁_pos h0_δ₁ hδ₁_step
          ⟨hf.nonneg (θ m), hle⟩)
    have hhit_δ₁ : ∀ m : ℕ, T₁ ≤ m → f (θ (m + 1)) ≤ δ₁ := by
      dsimp [T₁]
      split_ifs with hf_δ₁
      · intro m _
        have hstay_δ₁ : ∀ k : ℕ, f (θ (k + 1)) ≤ δ₁ := fun k ↦ by
          induction k with
          | zero => rw [hθ1]; exact hf_δ₁
          | succ j ih => exact h_inv_δ₁ (j + 1) (Nat.le_add_left 1 j) ih
        exact hstay_δ₁ m
      · have h_dec : ∀ m : ℕ, 1 ≤ m → δ₁ < f (θ m) →
            f (θ (m + 1)) ≤ (1 - A_p1 * η / 2) * f (θ m) := by
          intro m hm hgt
          have hfm_pos : 0 < f (θ m) := hδ₁_pos.trans hgt
          have hfm_le : f (θ m) ≤ M₀ := hbound_M₀ m hm
          have hH₀_le : H₀' ≤ H₁ * f (θ m) := by
            rw [mul_comm]; exact (div_le_iff₀ hH₁_pos).mp hgt.le
          have hrpow_le : (f (θ m)) ^ (1 - τ) ≤ M₀ ^ (1 - τ) :=
            Real.rpow_le_rpow hfm_pos.le hfm_le (sub_nonneg.mpr hτ1)
          have hA_le : A_p1 * f (θ m) ≤ μ * (f (θ m)) ^ τ := by
            have h1 : A_p1 ≤ μ / (f (θ m)) ^ (1 - τ) :=
              hA_p1 ▸ div_le_div_of_nonneg_left hμ_pos.le (Real.rpow_pos_of_pos hfm_pos _) hrpow_le
            have h2 : (μ / (f (θ m)) ^ (1 - τ)) * f (θ m) = μ * (f (θ m)) ^ τ := by
              have hr : (f (θ m)) ^ τ * (f (θ m)) ^ (1 - τ) = f (θ m) := by
                rw [← Real.rpow_add hfm_pos, add_sub_cancel, Real.rpow_one]
              rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hfm_pos _).ne']
              linarith only
                [show μ * f (θ m) = μ * ((f (θ m)) ^ τ * (f (θ m)) ^ (1 - τ)) by rw [hr]]
            exact (mul_le_mul_of_nonneg_right h1 hfm_pos.le).trans_eq h2
          have hquad : 2 * H₁ * f (θ m) * η ^ 2 ≤ η * (A_p1 / 2) * f (θ m) := by
            have h1 : η * (4 * H₁) ≤ A_p1 := (le_div_iff₀ (by positivity)).mp hη_quad
            calc 2 * H₁ * f (θ m) * η ^ 2 = (1 / 2) * η * (η * (4 * H₁)) * f (θ m) := by ring
              _ ≤ (1 / 2) * η * A_p1 * f (θ m) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1 (by positivity)) hfm_pos.le
              _ = η * (A_p1 / 2) * f (θ m) := by ring
          have hd := nsd_step_quad_bound hf hnus' hpl hopt hη_pos.le hη_step (htraj' m hm)
          have hηA : η * (A_p1 * f (θ m)) ≤ η * (μ * (f (θ m)) ^ τ) :=
            mul_le_mul_of_nonneg_left hA_le hη_pos.le
          have hquad_2 : (H₀' + H₁ * f (θ m)) * η ^ 2 ≤ 2 * H₁ * f (θ m) * η ^ 2 := by
            have : H₀' + H₁ * f (θ m) ≤ 2 * H₁ * f (θ m) := by linarith only [hH₀_le]
            calc (H₀' + H₁ * f (θ m)) * η ^ 2 ≤ (2 * H₁ * f (θ m)) * η ^ 2 :=
                  mul_le_mul_of_nonneg_right this (sq_nonneg η)
              _ = 2 * H₁ * f (θ m) * η ^ 2 := by ring
          linarith only [hd, hηA, hquad, hquad_2]
        exact exp_decay_hitting_time hA_p1_pos hη_pos hδ₁_pos
          h_inv_δ₁ h_dec (by simpa [hθ1] using Nat.le_ceil _)
    have hu1_le_fθ₁ : f (θ (T₁ + 1)) ≤ f θ₁ := by
      by_cases hf_δ₁ : f θ₁ ≤ δ₁
      · have hT1_0 : T₁ = 0 := ite_eq_left hf_δ₁
        simp [hT1_0, hθ1]
      · have hf_δ₁' : δ₁ < f θ₁ := lt_of_not_ge hf_δ₁
        exact (hhit_δ₁ T₁ le_rfl).trans hf_δ₁'.le
    let u : ℕ → ℝ := fun s ↦ f (θ (T₁ + s))
    have hshift : t + 1 = T₁ + ((t - T₁) + 1) := by omega
    rw [hshift]
    exact phase2_conv_helper hH₀'_pos hH₁_pos.le hτ0 hτ1 hμ_pos hηBar_pos hε hη_eq'
      hinv_cond hstay_ε hT₂_gt (u := u) (fun s _ ↦ hf.nonneg (θ (T₁ + s)))
      (fun s hs ↦ Or.inl (by
        have hidx : T₁ + (s - 1) + 1 = T₁ + s := by omega
        simpa [u, hidx] using hhit_δ₁ (T₁ + (s - 1)) (Nat.le_add_right T₁ (s - 1))))
      (fun s hs ↦ by
        have hstep_s := nsd_step_quad_bound hf hnus' hpl hopt hη_pos.le hη_step
          (htraj' (T₁ + s) (by omega))
        simpa [u, Nat.add_assoc] using hstep_s)
      hu1_le_fθ₁ (t - T₁) (by omega)

private lemma nsd_conv_case1 {p q : ℝ≥0∞} {H₀ H₁ τ μ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f)
    (hpl : IsUniformLojasiewicz q τ μ f) (hopt : optVal f = 0)
    (θ₁ : EuclideanSpace ℝ ι) (hH₁_pos : 0 < H₁) :
    ∃ η > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ ε > 0, H₀ / H₁ < ε →
        ∃ T : ℕ, (T : ℝ) ≤ C₁ * Real.log (max 1 (f θ₁ / ε)) + C₂ ∧
          ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ → IsNSDTrajectory p f (fun _ ↦ η) θ →
            ∀ t : ℕ, T ≤ t → f (θ (t + 1)) ≤ ε := by
  obtain ⟨_, hH₀, _, _⟩ := isNUS_iff.mp hnus
  obtain ⟨⟨hτ0, hτ1⟩, hμ_pos, _⟩ := isUniformLojasiewicz_iff.mp hpl
  have hsqrt_pos : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁_pos
  let M₀ : ℝ := max (f θ₁) (H₀ / H₁)
  have hM₀_nn : 0 ≤ M₀ := le_max_of_le_left (hf.nonneg θ₁)
  rcases eq_or_lt_of_le hM₀_nn with hM₀_zero | hM₀_pos
  · have hfθ₁ : f θ₁ = 0 :=
      le_antisymm ((le_max_left _ _).trans hM₀_zero.symm.le) (hf.nonneg θ₁)
    have hH₀_zero : H₀ = 0 := by
      have h1 : H₀ / H₁ ≤ 0 := (le_max_right _ _).trans hM₀_zero.symm.le
      exact le_antisymm
        ((div_mul_cancel₀ H₀ hH₁_pos.ne') ▸ mul_nonpos_of_nonpos_of_nonneg h1 hH₁_pos.le) hH₀
    let η : ℝ := 1 / Real.sqrt H₁
    refine ⟨η, by positivity, 0, le_rfl, 0, le_rfl, fun ε hε _ ↦ ⟨0, by simp, ?_⟩⟩
    intro θ hθ1 htraj t _
    have htraj' := isNSDTrajectory_iff.mp htraj
    have hη_step : Real.sqrt H₁ * η ≤ 1 := by
      dsimp [η]; rw [mul_one_div_cancel hsqrt_pos.ne']
    have hzero : ∀ m : ℕ, 1 ≤ m → f (θ m) = 0 := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => rwa [hθ1]
      | succ k hk ih =>
        have hd := nsd_step_quad_bound hf hnus hpl hopt (by positivity) hη_step (htraj' k hk)
        rw [ih, hH₀_zero, Real.zero_rpow hτ0.ne'] at hd
        simp only [mul_zero, sub_zero, add_zero, zero_mul] at hd
        exact le_antisymm hd (hf.nonneg (θ (k + 1)))
    rw [hzero (t + 1) (Nat.le_add_left 1 t)]
    exact hε.le
  · let A : ℝ := μ / M₀ ^ (1 - τ)
    have hA_pos : 0 < A := by positivity
    let η : ℝ := min (1 / Real.sqrt H₁) (A / (4 * H₁))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_sqrt : η ≤ 1 / Real.sqrt H₁ := min_le_left _ _
    have hη_step : Real.sqrt H₁ * η ≤ 1 :=
      (mul_le_mul_of_nonneg_left hη_sqrt hsqrt_pos.le).trans_eq
        (mul_one_div_cancel hsqrt_pos.ne')
    have hη_quad : η ≤ A / (4 * H₁) := min_le_right _ _
    have hη_sq_H₁ : η ^ 2 ≤ 1 / H₁ := by
      calc η ^ 2 ≤ (1 / Real.sqrt H₁) ^ 2 := pow_le_pow_left₀ hη_pos.le hη_sqrt 2
        _ = 1 / H₁ := by rw [one_div_pow, Real.sq_sqrt hH₁_pos.le]
    have h0_M₀ : H₀ * η ^ 2 ≤ M₀ := by
      calc H₀ * η ^ 2 ≤ H₀ * (1 / H₁) := mul_le_mul_of_nonneg_left hη_sq_H₁ hH₀
        _ = H₀ / H₁ := mul_one_div H₀ H₁
        _ ≤ M₀ := le_max_right _ _
    have hM₀_step : M₀ - η * μ * M₀ ^ τ + (H₀ + H₁ * M₀) * η ^ 2 ≤ M₀ := by
      have hH₀_le : H₀ ≤ H₁ * M₀ := by
        rw [mul_comm]; exact (div_le_iff₀ hH₁_pos).mp (le_max_right _ _)
      have hAM : A * M₀ = μ * M₀ ^ τ := by
        dsimp [A]
        have hr : M₀ ^ τ * M₀ ^ (1 - τ) = M₀ := by
          rw [← Real.rpow_add hM₀_pos, add_sub_cancel, Real.rpow_one]
        rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hM₀_pos _).ne']
        linarith [show μ * M₀ = μ * (M₀ ^ τ * M₀ ^ (1 - τ)) by rw [hr]]
      have hquad : 2 * H₁ * M₀ * η ^ 2 ≤ (1 / 2) * (η * μ * M₀ ^ τ) := by
        have h1 : η * (4 * H₁) ≤ A := (le_div_iff₀ (by positivity)).mp hη_quad
        calc 2 * H₁ * M₀ * η ^ 2 = (1 / 2) * η * (η * (4 * H₁)) * M₀ := by ring
          _ ≤ (1 / 2) * η * A * M₀ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 (by positivity)) hM₀_pos.le
          _ = (1 / 2) * (η * (A * M₀)) := by ring
          _ = (1 / 2) * (η * μ * M₀ ^ τ) := by rw [hAM]; ring
      have hpos_term : 0 ≤ η * μ * M₀ ^ τ := by positivity
      have hquad_2 : (H₀ + H₁ * M₀) * η ^ 2 ≤ 2 * H₁ * M₀ * η ^ 2 := by
        nlinarith [sq_nonneg η]
      linarith
    refine ⟨η, hη_pos, 2 / (A * η), by positivity, 1, zero_le_one, fun ε hε hε_gt ↦ ?_⟩
    rcases le_or_gt (f θ₁) ε with hfθ₁_le | hfθ₁_gt
    · refine ⟨0, ?_, fun θ hθ1 htraj t _ ↦ ?_⟩
      · have hlog : 0 ≤ Real.log (max 1 (f θ₁ / ε)) := Real.log_nonneg (le_max_left 1 _)
        simp only [Nat.cast_zero]; positivity
      · have htraj' := isNSDTrajectory_iff.mp htraj
        have hbound_M₀ : ∀ m : ℕ, 1 ≤ m → f (θ m) ≤ M₀ := fun m hm ↦ by
          induction m, hm using Nat.le_induction with
          | base => rw [hθ1]; exact le_max_left _ _
          | succ k hk ih =>
            exact (nsd_step_quad_bound hf hnus hpl hopt hη_pos.le hη_step (htraj' k hk)).trans
              (convex_rpow_step_le hτ0 hτ1 hη_pos.le hμ_pos.le hM₀_pos h0_M₀ hM₀_step
                ⟨hf.nonneg (θ k), ih⟩)
        exact (hbound_M₀ (t + 1) (Nat.le_add_left 1 t)).trans (max_le hfθ₁_le hε_gt.le)
    · have hε_le_M₀ : ε ≤ M₀ := hfθ₁_gt.le.trans (le_max_left _ _)
      let T : ℕ := Nat.ceil ((2 / (A * η)) * Real.log (max 1 (f θ₁ / ε)))
      have hT_le : (T : ℝ) ≤ (2 / (A * η)) * Real.log (max 1 (f θ₁ / ε)) + 1 := by
        have hnn : 0 ≤ (2 / (A * η)) * Real.log (max 1 (f θ₁ / ε)) :=
          mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))
        exact (Nat.ceil_lt_add_one hnn).le
      have hT_ge : (2 / (A * η)) * Real.log (max 1 (f θ₁ / ε)) ≤ (T : ℝ) := Nat.le_ceil _
      have h0_ε : H₀ * η ^ 2 ≤ ε := by
        calc H₀ * η ^ 2 ≤ H₀ * (1 / H₁) := mul_le_mul_of_nonneg_left hη_sq_H₁ hH₀
          _ = H₀ / H₁ := mul_one_div H₀ H₁
          _ ≤ ε := hε_gt.le
      have hε_step : ε - η * μ * ε ^ τ + (H₀ + H₁ * ε) * η ^ 2 ≤ ε := by
        have hH₀_le : H₀ ≤ H₁ * ε := by
          rw [mul_comm]; exact (div_le_iff₀ hH₁_pos).mp hε_gt.le
        have hrpow_le : ε ^ (1 - τ) ≤ M₀ ^ (1 - τ) :=
          Real.rpow_le_rpow hε.le hε_le_M₀ (sub_nonneg.mpr hτ1)
        have hA_le : A ≤ μ / ε ^ (1 - τ) :=
          div_le_div_of_nonneg_left hμ_pos.le (Real.rpow_pos_of_pos hε _) hrpow_le
        have hAε : (μ / ε ^ (1 - τ)) * ε = μ * ε ^ τ := by
          have hr : ε ^ τ * ε ^ (1 - τ) = ε := by
            rw [← Real.rpow_add hε, add_sub_cancel, Real.rpow_one]
          rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hε _).ne']
          linarith [show μ * ε = μ * (ε ^ τ * ε ^ (1 - τ)) by rw [hr]]
        have hquad : 2 * H₁ * ε * η ^ 2 ≤ (1 / 2) * (η * μ * ε ^ τ) := by
          have h1 : η * (4 * H₁) ≤ μ / ε ^ (1 - τ) :=
            ((le_div_iff₀ (by positivity)).mp hη_quad).trans hA_le
          calc 2 * H₁ * ε * η ^ 2 = (1 / 2) * η * (η * (4 * H₁)) * ε := by ring
            _ ≤ (1 / 2) * η * (μ / ε ^ (1 - τ)) * ε :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 (by positivity)) hε.le
            _ = (1 / 2) * (η * ((μ / ε ^ (1 - τ)) * ε)) := by ring
            _ = (1 / 2) * (η * μ * ε ^ τ) := by rw [hAε]; ring
        have hpos_term : 0 ≤ η * μ * ε ^ τ := by positivity
        have hquad_2 : (H₀ + H₁ * ε) * η ^ 2 ≤ 2 * H₁ * ε * η ^ 2 := by
          nlinarith [sq_nonneg η]
        linarith
      refine ⟨T, hT_le, fun θ hθ1 htraj t htT ↦ ?_⟩
      have htraj' := isNSDTrajectory_iff.mp htraj
      have hbound_M₀ : ∀ m : ℕ, 1 ≤ m → f (θ m) ≤ M₀ := fun m hm ↦ by
        induction m, hm using Nat.le_induction with
        | base => rw [hθ1]; exact le_max_left _ _
        | succ k hk ih =>
          exact (nsd_step_quad_bound hf hnus hpl hopt hη_pos.le hη_step (htraj' k hk)).trans
            (convex_rpow_step_le hτ0 hτ1 hη_pos.le hμ_pos.le hM₀_pos h0_M₀ hM₀_step
              ⟨hf.nonneg (θ k), ih⟩)
      have h_inv : ∀ m : ℕ, 1 ≤ m → f (θ m) ≤ ε → f (θ (m + 1)) ≤ ε := fun m hm hle ↦
        (nsd_step_quad_bound hf hnus hpl hopt hη_pos.le hη_step (htraj' m hm)).trans
          (convex_rpow_step_le hτ0 hτ1 hη_pos.le hμ_pos.le hε h0_ε hε_step
            ⟨hf.nonneg (θ m), hle⟩)
      have h_dec : ∀ m : ℕ, 1 ≤ m → ε < f (θ m) → f (θ (m + 1)) ≤ (1 - A * η / 2) * f (θ m) := by
        intro m hm hgt
        have hfm_pos : 0 < f (θ m) := hε.trans hgt
        have hfm_le : f (θ m) ≤ M₀ := hbound_M₀ m hm
        have hH₀_le : H₀ ≤ H₁ * f (θ m) := by
          rw [mul_comm]; exact (div_le_iff₀ hH₁_pos).mp (hε_gt.le.trans hgt.le)
        have hrpow_le : (f (θ m)) ^ (1 - τ) ≤ M₀ ^ (1 - τ) :=
          Real.rpow_le_rpow hfm_pos.le hfm_le (sub_nonneg.mpr hτ1)
        have hA_le : A * f (θ m) ≤ μ * (f (θ m)) ^ τ := by
          have h1 : A ≤ μ / (f (θ m)) ^ (1 - τ) :=
            div_le_div_of_nonneg_left hμ_pos.le (Real.rpow_pos_of_pos hfm_pos _) hrpow_le
          have h2 : (μ / (f (θ m)) ^ (1 - τ)) * f (θ m) = μ * (f (θ m)) ^ τ := by
            have hr : (f (θ m)) ^ τ * (f (θ m)) ^ (1 - τ) = f (θ m) := by
              rw [← Real.rpow_add hfm_pos, add_sub_cancel, Real.rpow_one]
            rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hfm_pos _).ne']
            linarith [show μ * f (θ m) = μ * ((f (θ m)) ^ τ * (f (θ m)) ^ (1 - τ)) by rw [hr]]
          exact (mul_le_mul_of_nonneg_right h1 hfm_pos.le).trans_eq h2
        have hquad : 2 * H₁ * f (θ m) * η ^ 2 ≤ η * (A / 2) * f (θ m) := by
          have h1 : η * (4 * H₁) ≤ A := (le_div_iff₀ (by positivity)).mp hη_quad
          calc 2 * H₁ * f (θ m) * η ^ 2 = (1 / 2) * η * (η * (4 * H₁)) * f (θ m) := by ring
            _ ≤ (1 / 2) * η * A * f (θ m) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 (by positivity)) hfm_pos.le
            _ = η * (A / 2) * f (θ m) := by ring
        have hd := nsd_step_quad_bound hf hnus hpl hopt hη_pos.le hη_step (htraj' m hm)
        have hηA : η * (A * f (θ m)) ≤ η * (μ * (f (θ m)) ^ τ) :=
          mul_le_mul_of_nonneg_left hA_le hη_pos.le
        have hquad_2 : (H₀ + H₁ * f (θ m)) * η ^ 2 ≤ 2 * H₁ * f (θ m) * η ^ 2 := by
          nlinarith [sq_nonneg η]
        linarith
      exact exp_decay_hitting_time hA_pos hη_pos hε
        h_inv h_dec (by simpa [hθ1] using hT_ge) t htT

/-- General convergence theorem for Normalized Steepest Descent under `(H₀, H₁)` non-uniform
smoothness and uniform Łojasiewicz condition (`thm:nsd-pl`, `Sections/SD.tex:19-26`,
`Appendix/SD-Proofs.tex:44-92`). -/
theorem nsd_convergence_pl {p q : ℝ≥0∞} {H₀ H₁ τ μ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f)
    (hpl : IsUniformLojasiewicz q τ μ f) (hopt : optVal f = 0)
    (θ₁ : EuclideanSpace ℝ ι) :
    (0 < H₁ →
      ∃ η > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
        ∀ ε > 0, H₀ / H₁ < ε →
          ∃ T : ℕ, (T : ℝ) ≤ C₁ * Real.log (max 1 (f θ₁ / ε)) + C₂ ∧
            ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ → IsNSDTrajectory p f (fun _ ↦ η) θ →
              ∀ t : ℕ, T ≤ t → f (θ (t + 1)) ≤ ε) ∧
    (∃ C_η > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ ε > 0, (H₁ = 0 ∨ ε ≤ H₀ / H₁) →
        ∃ η ∈ Set.Ioc 0 (C_η * ε ^ τ), ∃ T : ℕ,
          (T : ℝ) ≤ (if τ = 1 then (C₁ / ε) * Real.log (max 1 (f θ₁ / ε)) + C₂
            else C₁ / ε ^ τ + C₂) ∧
          ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = θ₁ → IsNSDTrajectory p f (fun _ ↦ η) θ →
            ∀ t : ℕ, T ≤ t → f (θ (t + 1)) ≤ ε) := by
  obtain ⟨hpq, hH₀, hH₁, hhess⟩ := isNUS_iff.mp hnus
  obtain ⟨⟨hτ0, hτ1⟩, hμ_pos, _⟩ := isUniformLojasiewicz_iff.mp hpl
  refine ⟨nsd_conv_case1 hf hnus hpl hopt θ₁, ?_⟩
  · -- Case 2: `H₁ = 0 ∨ ε ≤ H₀ / H₁` (`η = O(ε^τ)`, `T = O(1 / ε^τ)` or `O((1/ε) ln(1/ε))`)
    let H₀' : ℝ := if H₀ = 0 then 1 else H₀
    have hH₀'_pos : 0 < H₀' := by
      dsimp [H₀']; split_ifs with h0
      · exact zero_lt_one
      · exact lt_of_le_of_ne hH₀ (Ne.symm h0)
    let M₀ : ℝ := if H₁ = 0 then max (f θ₁) 1 else max (max (f θ₁) (H₀' / H₁)) 1
    have hM₀_ge1 : 1 ≤ M₀ := by
      dsimp [M₀]; split_ifs
      · exact le_max_right _ _
      · exact le_max_right _ _
    have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge1
    have hfθ₁_le_M₀ : f θ₁ ≤ M₀ := by
      dsimp [M₀]; split_ifs
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_left _ _)
    let ηBar : ℝ := if H₁ = 0 then 1 else min (1 / Real.sqrt H₁) (μ / (4 * H₁ * M₀ ^ (1 - τ)))
    have hηBar_pos : 0 < ηBar := by
      dsimp [ηBar]; split_ifs with h1
      · exact zero_lt_one
      · have hH₁_pos : 0 < H₁ := lt_of_le_of_ne hH₁ (Ne.symm h1)
        exact lt_min (by positivity) (by positivity)
    let K_η : ℝ := 4 * H₀' / μ
    have hK_η_pos : 0 < K_η := by positivity
    let L_p1 : ℝ := if H₁ = 0 then 0 else Real.log (max 1 (f θ₁ / (H₀' / H₁)))
    have hL_p1_nn : 0 ≤ L_p1 := by
      dsimp [L_p1]; split_ifs
      · exact le_rfl
      · exact Real.log_nonneg (le_max_left 1 _)
    let A_p1 : ℝ := μ / M₀ ^ (1 - τ)
    have hA_p1_pos : 0 < A_p1 := by positivity
    let C₁_case2 : ℝ :=
      if τ = 1 then
        (2 / A_p1) * (K_η + 1 / ηBar) + (2 / μ) * (K_η + 1 / ηBar)
      else
        ((2 / A_p1) * L_p1 + (2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * K_η
    let C₂_case2 : ℝ :=
      if τ = 1 then
        ((2 / A_p1) * (1 / ηBar) + (2 / μ) * (1 / ηBar)) * Real.log (max 1 (f θ₁)) + 3
      else
        ((2 / A_p1) * L_p1 + (2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (1 / ηBar) + 3
    have hC₁_nn : 0 ≤ C₁_case2 := by
      dsimp [C₁_case2]; split_ifs with hτ_eq
      · positivity
      · have hτ_lt : τ < 1 := lt_of_le_of_ne hτ1 hτ_eq
        have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ_lt
        have hf_nn : 0 ≤ (f θ₁) ^ (1 - τ) := Real.rpow_nonneg (hf.nonneg θ₁) _
        positivity
    have hC₂_nn : 0 ≤ C₂_case2 := by
      dsimp [C₂_case2]; split_ifs with hτ_eq
      · have hlog : 0 ≤ Real.log (max 1 (f θ₁)) := Real.log_nonneg (le_max_left 1 _)
        positivity
      · have hτ_lt : τ < 1 := lt_of_le_of_ne hτ1 hτ_eq
        have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ_lt
        have hf_nn : 0 ≤ (f θ₁) ^ (1 - τ) := Real.rpow_nonneg (hf.nonneg θ₁) _
        positivity
    refine ⟨μ / (4 * H₀'), by positivity, C₁_case2, hC₁_nn, C₂_case2, hC₂_nn, ?_⟩
    intro ε hε hcase
    have hnus' : IsNUS p q H₀' H₁ f := by
      dsimp [H₀']; split_ifs with h0
      · rcases hcase with h1 | hle
        · rw [isNUS_iff]
          refine ⟨hpq, zero_le_one, hH₁, fun θ ↦ ?_⟩
          have hh := hhess θ; rw [h0, h1] at hh; rw [h1]; linarith
        · rw [h0, zero_div] at hle; linarith
      · exact hnus
    have hcase' : H₁ = 0 ∨ ε ≤ H₀' / H₁ := by
      rcases hcase with h1 | hle
      · exact Or.inl h1
      · dsimp [H₀']; split_ifs with h0
        · rcases eq_or_lt_of_le hH₁ with h1 | h1
          · exact Or.inl h1.symm
          · exfalso; rw [h0, zero_div] at hle; linarith
        · exact Or.inr hle
    let η : ℝ := min ηBar (μ * ε ^ τ / (4 * H₀'))
    have hη_pos : 0 < η := lt_min hηBar_pos (by positivity)
    have hη_le_ub : η ≤ (μ / (4 * H₀')) * ε ^ τ :=
      (min_le_right _ _).trans_eq (by ring)
    have hη_le_bar : η ≤ ηBar := min_le_left _ _
    have hη_step : Real.sqrt H₁ * η ≤ 1 := by
      rcases eq_or_lt_of_le hH₁ with h1 | h1
      · rw [← h1, Real.sqrt_zero, zero_mul]; exact zero_le_one
      · have hbar_le : ηBar ≤ 1 / Real.sqrt H₁ := by
          dsimp [ηBar]; rw [ite_eq_right h1.ne']; exact min_le_left _ _
        have hsqrt_pos : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr h1
        exact (mul_le_mul_of_nonneg_left (hη_le_bar.trans hbar_le) hsqrt_pos.le).trans_eq
          (mul_one_div_cancel hsqrt_pos.ne')
    have hinv_η : 1 / η ≤ K_η / ε ^ τ + 1 / ηBar := by
      dsimp [η, K_η]
      rcases le_total ηBar (μ * ε ^ τ / (4 * H₀')) with hle | hle
      · rw [min_eq_left hle]
        linarith only [show 0 ≤ (4 * H₀' / μ) / ε ^ τ by positivity]
      · rw [min_eq_right hle]
        have heq : 1 / (μ * ε ^ τ / (4 * H₀')) = (4 * H₀' / μ) / ε ^ τ := by
          field_simp [hμ_pos.ne', (Real.rpow_pos_of_pos hε τ).ne', hH₀'_pos.ne']
        rw [heq]; linarith only [show 0 ≤ 1 / ηBar by positivity]
    rcases exists_eq_of_isUniformLojasiewicz_optVal_zero hf hnus' hpl hopt hε with
      hall0 | ⟨x_ε, hx_ε⟩
    · refine ⟨η, ⟨hη_pos, hη_le_ub⟩, 0, ?_, fun θ _ _ t _ ↦ ?_⟩
      · simp only [Nat.cast_zero]
        split_ifs with hτ_eq
        · have hlog : 0 ≤ Real.log (max 1 (f θ₁ / ε)) := Real.log_nonneg (le_max_left 1 _)
          positivity
        · positivity
      · rw [hall0]; exact hε.le
    · have hgrad_ε := nus_grad_norm_sq_le hf hnus' x_ε
      rw [hx_ε] at hgrad_ε
      obtain ⟨_, _, hpl_lb⟩ := isUniformLojasiewicz_iff.mp hpl
      have hpl_ε := hpl_lb x_ε
      rw [hopt, sub_zero, hx_ε] at hpl_ε
      have hμ_sq : μ ^ 2 * ε ^ (2 * τ) ≤ 2 * H₀' * ε + H₁ * ε ^ 2 := by
        have h1 : (μ * ε ^ τ) ^ 2 ≤ (lpNorm q (gradient f x_ε)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpl_ε 2
        have h2 : (μ * ε ^ τ) ^ 2 = μ ^ 2 * ε ^ (2 * τ) := by
          have hr : (ε ^ τ) ^ 2 = ε ^ (2 * τ) := by
            rw [← Real.rpow_two (ε ^ τ), ← Real.rpow_mul hε.le]; ring_nf
          rw [mul_pow, hr]
        linarith only [h1, h2, hgrad_ε]
      have hH₁_ε : H₁ * ε ≤ H₀' := by
        rcases hcase' with h1 | hle
        · rw [h1, zero_mul]; exact hH₀'_pos.le
        · rcases eq_or_lt_of_le hH₁ with h1 | h1
          · rw [← h1, zero_mul]; exact hH₀'_pos.le
          · rw [mul_comm]; exact (le_div_iff₀ h1).mp hle
      have hμ_bound : μ ^ 2 * ε ^ (2 * τ) ≤ 3 * H₀' * ε := by
        have h1 : H₁ * ε ^ 2 ≤ H₀' * ε := by
          calc H₁ * ε ^ 2 = (H₁ * ε) * ε := by ring
            _ ≤ H₀' * ε := mul_le_mul_of_nonneg_right hH₁_ε hε.le
        linarith only [hμ_sq, h1]
      have hinv_34 : η * μ * ε ^ (τ - 1) ≤ 3 / 4 := by
        have hη_le' : η ≤ μ * ε ^ τ / (4 * H₀') := min_le_right _ _
        have hrpow_prod : ε ^ τ * ε ^ (τ - 1) = ε ^ (2 * τ - 1) := by
          rw [← Real.rpow_add hε]; congr 1; ring
        have hrpow_div : ε ^ (2 * τ - 1) = ε ^ (2 * τ) / ε := by
          rw [Real.rpow_sub hε, Real.rpow_one]
        calc η * μ * ε ^ (τ - 1)
            ≤ (μ * ε ^ τ / (4 * H₀')) * μ * ε ^ (τ - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_le' hμ_pos.le)
                (Real.rpow_nonneg hε.le _)
          _ = (μ ^ 2 * (ε ^ τ * ε ^ (τ - 1))) / (4 * H₀') := by ring
          _ = (μ ^ 2 * ε ^ (2 * τ)) / (4 * H₀' * ε) := by
              rw [hrpow_prod, hrpow_div]; ring
          _ ≤ (3 * H₀' * ε) / (4 * H₀' * ε) :=
              div_le_div_of_nonneg_right hμ_bound (by positivity)
          _ = 3 / 4 := by field_simp [hH₀'_pos.ne', hε.ne']
      have hinv_cond : min ηBar (μ * ε ^ τ / (2 * (2 * H₀'))) * μ * max 1 τ * ε ^ (τ - 1) ≤ 1 := by
        have hmax1 : max 1 τ = 1 := max_eq_left hτ1
        have hmin_eq : min ηBar (μ * ε ^ τ / (2 * (2 * H₀'))) = η := by
          dsimp [η]; congr 1; ring
        rw [hmin_eq, hmax1, mul_one]
        linarith only [hinv_34]
      have hη_eq' : η = min ηBar (μ * ε ^ τ / (2 * (2 * H₀'))) := by
        dsimp [η]; congr 1; ring
      have hinv_eq' : 1 / η = max (1 / ηBar) (2 * (2 * H₀') / (μ * ε ^ τ)) := by
        have hden_pos : 0 < μ * ε ^ τ / (2 * (2 * H₀')) := by positivity
        have hinv_ab : 1 / (μ * ε ^ τ / (2 * (2 * H₀'))) = 2 * (2 * H₀') / (μ * ε ^ τ) := by
          field_simp [hμ_pos.ne', (Real.rpow_pos_of_pos hε τ).ne', hH₀'_pos.ne']
        rw [hη_eq']
        rcases le_total ηBar (μ * ε ^ τ / (2 * (2 * H₀'))) with hle | hle
        · rw [min_eq_left hle, max_eq_left]
          rw [← hinv_ab]; exact one_div_le_one_div_of_le hηBar_pos hle
        · rw [min_eq_right hle, max_eq_right, hinv_ab]
          rw [← hinv_ab]; exact one_div_le_one_div_of_le hden_pos hle
      have h0_ε_step : (2 * H₀') * η ^ 2 ≤ ε := by
        have hη_le' : η ≤ μ * ε ^ τ / (4 * H₀') := min_le_right _ _
        have h1 : (2 * H₀') * η ^ 2 ≤ (1 / 2) * (η * μ * ε ^ τ) := by
          calc (2 * H₀') * η ^ 2 = (1 / 2) * η * (η * (4 * H₀')) := by ring
            _ ≤ (1 / 2) * η * (μ * ε ^ τ) :=
                mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hη_le') (by positivity)
            _ = (1 / 2) * (η * μ * ε ^ τ) := by ring
        have h2 : η * μ * ε ^ τ ≤ (3 / 4) * ε := by
          have hrpow_eq : ε ^ τ = ε ^ (τ - 1) * ε := by
            rw [← Real.rpow_add_one hε.ne']; congr 1; ring
          calc η * μ * ε ^ τ = (η * μ * ε ^ (τ - 1)) * ε := by rw [hrpow_eq]; ring
            _ ≤ (3 / 4) * ε := mul_le_mul_of_nonneg_right hinv_34 hε.le
        linarith only [h1, h2, hε]
      have hε_step : ε - η * μ * ε ^ τ + (2 * H₀' + 0 * ε) * η ^ 2 ≤ ε := by
        have hη_le' : η ≤ μ * ε ^ τ / (4 * H₀') := min_le_right _ _
        have h1 : (2 * H₀') * η ^ 2 ≤ (1 / 2) * (η * μ * ε ^ τ) := by
          calc (2 * H₀') * η ^ 2 = (1 / 2) * η * (η * (4 * H₀')) := by ring
            _ ≤ (1 / 2) * η * (μ * ε ^ τ) :=
                mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hη_le') (by positivity)
            _ = (1 / 2) * (η * μ * ε ^ τ) := by ring
        have hpos_term : 0 ≤ η * μ * ε ^ τ := by positivity
        linarith only [h1, hpos_term]
      have hstay_ε : ∀ s : ℝ, s ∈ Set.Icc 0 ε →
          s - η * μ * s ^ τ + η ^ 2 * (2 * H₀') ≤ ε := fun s hs ↦ by
        have h := convex_rpow_step_le hτ0 hτ1 hη_pos.le hμ_pos.le hε h0_ε_step hε_step hs
        linarith only [h]
      let T₂ : ℕ :=
        if f θ₁ ≤ ε then 0 else Nat.ceil (sdPhase2Threshold μ (2 * H₀') τ ηBar ε (f θ₁))
      have hT₂_gt : ε < f θ₁ →
          T₂ = Nat.ceil (sdPhase2Threshold μ (2 * H₀') τ ηBar ε (f θ₁)) := fun hgt ↦ by
        dsimp [T₂]; rw [ite_eq_right (not_le.mpr hgt)]
      have hT₂_le : (T₂ : ℝ) ≤ (if τ = 1 then
          ((2 / μ) * (K_η + 1 / ηBar) / ε) * Real.log (max 1 (f θ₁ / ε)) +
            (2 / μ) * (1 / ηBar) * Real.log (max 1 (f θ₁)) + 2
          else ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * K_η / ε ^ τ +
            ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (1 / ηBar) + 2) := by
        by_cases hτ_eq : τ = 1
        · rw [ite_eq_left hτ_eq]
          by_cases hf_ε : f θ₁ ≤ ε
          · have hT₂0 : T₂ = 0 := ite_eq_left hf_ε
            rw [hT₂0, Nat.cast_zero]
            have hlog1 : 0 ≤ Real.log (max 1 (f θ₁ / ε)) := Real.log_nonneg (le_max_left 1 _)
            have hlog2 : 0 ≤ Real.log (max 1 (f θ₁)) := Real.log_nonneg (le_max_left 1 _)
            positivity
          · have hT₂eq : T₂ =
                Nat.ceil (sdPhase2Threshold μ (2 * H₀') τ ηBar ε (f θ₁)) := ite_eq_right hf_ε
            rw [hT₂eq, hτ_eq]
            push Not at hf_ε
            have hlog_u : 0 ≤ Real.log (f θ₁ / ε) :=
              Real.log_nonneg ((one_lt_div hε).mpr hf_ε).le
            have hthresh_nn : 0 ≤ sdPhase2Threshold μ (2 * H₀') 1 ηBar ε (f θ₁) := by
              rw [sdPhase2Threshold_def, ite_eq_left rfl]; positivity
            have hceil_le : (Nat.ceil (sdPhase2Threshold μ (2 * H₀') 1 ηBar ε (f θ₁)) : ℝ) ≤
                sdPhase2Threshold μ (2 * H₀') 1 ηBar ε (f θ₁) + 1 :=
              (Nat.ceil_lt_add_one hthresh_nn).le
            have hthresh_eq : sdPhase2Threshold μ (2 * H₀') 1 ηBar ε (f θ₁) =
                (2 / μ) * (1 / η) * Real.log (f θ₁ / ε) + 1 := by
              rw [sdPhase2Threshold_def, ite_eq_left rfl]
              have hinv1 : 1 / η = max (1 / ηBar) (2 * (2 * H₀') / (μ * ε)) := by
                simpa [hτ_eq] using hinv_eq'
              rw [← hinv1]; ring
            have hlog_le : Real.log (f θ₁ / ε) ≤ Real.log (max 1 (f θ₁ / ε)) :=
              Real.log_le_log (div_pos (hε.trans hf_ε) hε) (le_max_right 1 _)
            have hinv_1 : 1 / η ≤ K_η / ε + 1 / ηBar := by simpa [hτ_eq] using hinv_η
            have hsplit := log_max_div_split (hf.nonneg θ₁) hε
              (by positivity : 0 ≤ (2 / μ) * (1 / ηBar))
            have hprod : (2 / μ) * (1 / η) * Real.log (f θ₁ / ε) ≤
                ((2 / μ) * (K_η + 1 / ηBar) / ε) * Real.log (max 1 (f θ₁ / ε)) +
                  (2 / μ) * (1 / ηBar) * Real.log (max 1 (f θ₁)) := by
              calc (2 / μ) * (1 / η) * Real.log (f θ₁ / ε)
                  ≤ (2 / μ) * (K_η / ε + 1 / ηBar) * Real.log (max 1 (f θ₁ / ε)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hinv_1 (by positivity)) hlog_le
                      hlog_u (by positivity)
                _ = ((2 / μ) * K_η / ε) * Real.log (max 1 (f θ₁ / ε)) +
                      ((2 / μ) * (1 / ηBar)) * Real.log (max 1 (f θ₁ / ε)) := by ring
                _ ≤ ((2 / μ) * K_η / ε) * Real.log (max 1 (f θ₁ / ε)) +
                      (((2 / μ) * (1 / ηBar) / ε) * Real.log (max 1 (f θ₁ / ε)) +
                        (2 / μ) * (1 / ηBar) * Real.log (max 1 (f θ₁))) :=
                    add_le_add le_rfl hsplit
                _ = ((2 / μ) * (K_η + 1 / ηBar) / ε) * Real.log (max 1 (f θ₁ / ε)) +
                      (2 / μ) * (1 / ηBar) * Real.log (max 1 (f θ₁)) := by ring
            linarith only [hceil_le, hthresh_eq, hprod]
        · rw [ite_eq_right hτ_eq]
          have hτ_lt : τ < 1 := lt_of_le_of_ne hτ1 hτ_eq
          have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ_lt
          have hf_rpow_nn : 0 ≤ (f θ₁) ^ (1 - τ) := Real.rpow_nonneg (hf.nonneg θ₁) _
          by_cases hf_ε : f θ₁ ≤ ε
          · have hT₂0 : T₂ = 0 := ite_eq_left hf_ε
            rw [hT₂0, Nat.cast_zero]; positivity
          · have hT₂eq : T₂ =
                Nat.ceil (sdPhase2Threshold μ (2 * H₀') τ ηBar ε (f θ₁)) := ite_eq_right hf_ε
            rw [hT₂eq]
            have hthresh_nn : 0 ≤ sdPhase2Threshold μ (2 * H₀') τ ηBar ε (f θ₁) := by
              rw [sdPhase2Threshold_def, ite_eq_right hτ_eq, ite_eq_left hτ_lt]; positivity
            have hceil_le : (Nat.ceil (sdPhase2Threshold μ (2 * H₀') τ ηBar ε (f θ₁)) : ℝ) ≤
                sdPhase2Threshold μ (2 * H₀') τ ηBar ε (f θ₁) + 1 :=
              (Nat.ceil_lt_add_one hthresh_nn).le
            have hthresh_eq : sdPhase2Threshold μ (2 * H₀') τ ηBar ε (f θ₁) =
                ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (1 / η) + 1 := by
              rw [sdPhase2Threshold_def, ite_eq_right hτ_eq, ite_eq_left hτ_lt, ← hinv_eq']
              ring
            have hprod : ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (1 / η) ≤
                ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * K_η / ε ^ τ +
                  ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (1 / ηBar) := by
              calc ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (1 / η)
                  ≤ ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (K_η / ε ^ τ + 1 / ηBar) :=
                    mul_le_mul_of_nonneg_left hinv_η (by positivity)
                _ = ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * K_η / ε ^ τ +
                      ((2 * (f θ₁) ^ (1 - τ)) / (μ * (1 - τ))) * (1 / ηBar) := by ring
            linarith only [hceil_le, hthresh_eq, hprod]
      rcases eq_or_lt_of_le hH₁ with hH₁_zero | hH₁_pos
      · refine ⟨η, ⟨hη_pos, hη_le_ub⟩, T₂, ?_, fun θ hθ1 htraj t htT ↦ ?_⟩
        · dsimp [C₁_case2, C₂_case2]
          by_cases hτ_eq : τ = 1
          · simp only [hτ_eq, ↓reduceIte] at hT₂_le ⊢
            have hlog1 : 0 ≤ Real.log (max 1 (f θ₁ / ε)) := Real.log_nonneg (le_max_left 1 _)
            have hlog2 : 0 ≤ Real.log (max 1 (f θ₁)) := Real.log_nonneg (le_max_left 1 _)
            have h1 : 0 ≤ (2 / A_p1) * (K_η + 1 / ηBar) / ε * Real.log (max 1 (f θ₁ / ε)) :=
              mul_nonneg (div_nonneg (mul_nonneg (div_nonneg zero_le_two hA_p1_pos.le)
                (add_nonneg hK_η_pos.le (one_div_nonneg.mpr hηBar_pos.le))) hε.le) hlog1
            have h2 : 0 ≤ (2 / A_p1) * (1 / ηBar) * Real.log (max 1 (f θ₁)) :=
              mul_nonneg (mul_nonneg (div_nonneg zero_le_two hA_p1_pos.le)
                (one_div_nonneg.mpr hηBar_pos.le)) hlog2
            have hsum_add : ((2 / A_p1) * (K_η + 1 / ηBar) + (2 / μ) * (K_η + 1 / ηBar)) / ε *
                Real.log (max 1 (f θ₁ / ε)) +
                (((2 / A_p1) * (1 / ηBar) + (2 / μ) * (1 / ηBar)) *
                  Real.log (max 1 (f θ₁)) + 3) =
                ((2 / A_p1) * (K_η + 1 / ηBar) / ε * Real.log (max 1 (f θ₁ / ε)) +
                  (2 / A_p1) * (1 / ηBar) * Real.log (max 1 (f θ₁)) + 1) +
                ((2 / μ) * (K_η + 1 / ηBar) / ε * Real.log (max 1 (f θ₁ / ε)) +
                  (2 / μ) * (1 / ηBar) * Real.log (max 1 (f θ₁)) + 2) := by ring
            rw [hsum_add]; linarith only [hT₂_le, h1, h2]
          · simp only [hτ_eq, ↓reduceIte] at hT₂_le ⊢
            have hτ_lt : τ < 1 := lt_of_le_of_ne hτ1 hτ_eq
            have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ_lt
            have h1 : 0 ≤ (2 / A_p1) * L_p1 * K_η / ε ^ τ :=
              div_nonneg (mul_nonneg (mul_nonneg (div_nonneg zero_le_two hA_p1_pos.le) hL_p1_nn)
                hK_η_pos.le) (Real.rpow_nonneg hε.le _)
            have h2 : 0 ≤ (2 / A_p1) * L_p1 * (1 / ηBar) :=
              mul_nonneg (mul_nonneg (div_nonneg zero_le_two hA_p1_pos.le) hL_p1_nn)
                (one_div_nonneg.mpr hηBar_pos.le)
            have hsum_add : ((2 / A_p1) * L_p1 + 2 * (f θ₁) ^ (1 - τ) / (μ * (1 - τ))) *
                K_η / ε ^ τ +
                (((2 / A_p1) * L_p1 + 2 * (f θ₁) ^ (1 - τ) / (μ * (1 - τ))) *
                  (1 / ηBar) + 3) =
                ((2 / A_p1) * L_p1 * K_η / ε ^ τ +
                  (2 / A_p1) * L_p1 * (1 / ηBar) + 1) +
                (2 * (f θ₁) ^ (1 - τ) / (μ * (1 - τ)) * K_η / ε ^ τ +
                  2 * (f θ₁) ^ (1 - τ) / (μ * (1 - τ)) * (1 / ηBar) + 2) := by ring
            rw [hsum_add]; linarith only [hT₂_le, h1, h2]
        · have htraj' := isNSDTrajectory_iff.mp htraj
          exact phase2_conv_helper hH₀'_pos hH₁ hτ0 hτ1 hμ_pos hηBar_pos hε hη_eq'
            hinv_cond hstay_ε hT₂_gt (u := fun m ↦ f (θ m)) (fun m _ ↦ hf.nonneg (θ m))
            (fun _ _ ↦ Or.inr hH₁_zero.symm)
            (fun m hm ↦ nsd_step_quad_bound hf hnus' hpl hopt hη_pos.le hη_step (htraj' m hm))
            (by rw [hθ1]) t htT
      · have hM₀_δ : H₀' / H₁ ≤ M₀ := by
          dsimp [M₀]; simp only [hH₁_pos.ne', ↓reduceIte]
          exact (le_max_right _ _).trans (le_max_left _ _)
        have hηBar_1 : ηBar ≤ 1 / Real.sqrt H₁ := by
          dsimp [ηBar]; simp only [hH₁_pos.ne', ↓reduceIte]; exact min_le_left _ _
        have hηBar_2 : ηBar ≤ μ / (4 * H₁ * M₀ ^ (1 - τ)) := by
          dsimp [ηBar]; simp only [hH₁_pos.ne', ↓reduceIte]; exact min_le_right _ _
        have hL_p1_eq : L_p1 = Real.log (max 1 (f θ₁ / (H₀' / H₁))) := by
          dsimp [L_p1]; simp only [hH₁_pos.ne', ↓reduceIte]
        exact nsd_conv_case2_pos hf hnus' hpl hopt hH₀'_pos hH₁_pos hτ0 hτ1 hμ_pos
          hM₀_pos hfθ₁_le_M₀ hM₀_δ hηBar_pos hηBar_1 hηBar_2 hK_η_pos hL_p1_eq
          rfl hA_p1_pos rfl rfl hε (hcase'.resolve_left hH₁_pos.ne')
          hη_pos hη_le_ub hη_step hinv_η hη_eq' hinv_cond hstay_ε hT₂_gt hT₂_le

end NSDConvergence

end Papers.arxiv_2605_30648
