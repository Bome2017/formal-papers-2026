module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Das, Nabadwip Sarkar, "Directional
   Coefficient Inequalities for Strongly Starlike Mappings in Complex Banach Spaces",
   arXiv:2610.20849, https://arxiv.org/abs/2610.20849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20849.SliceReduction
public import PaperLib.Analysis.UnivalentFunctions.StronglyStarlikeHankel
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Directional Logarithmic Coefficients and Second Hankel Determinant

Formalizes Section 7 (`pra45`–`pra50`) from Das and Sarkar (*Directional Coefficient Inequalities
for Strongly Starlike Mappings in Complex Banach Spaces*, `arXiv:2610.20849`).

## Main declarations

- `Papers.arxiv_2610_20849.directionalLogCoeff_zero` and
  `Papers.arxiv_2610_20849.IsScalarProfileMap.directionalLogCoeff_zero`: vanishing of the
  zeroth directional logarithmic coefficient (`pra46`).
- `Papers.arxiv_2610_20849.existsUnique_local_log_of_isScalarProfileMap`: existence,
  uniqueness, and convergent power series $L(\xi) = 2\sum_{n=1}^\infty \Gamma_n \xi^n$ of the
  local analytic logarithm of $g(\xi x_0)$ around $\xi = 0$ (`pra45`–`pra46`).
- `Papers.arxiv_2610_20849.directionalLogCoeff_eq_slice_logCoeff`: agreement between
  directional logarithmic coefficients $\Gamma_n$ and one-variable slice logarithmic coefficients
  $\gamma_n(f)$.
- `Papers.arxiv_2610_20849.directionalLogCoeff_one_two_three`: explicit formulas for
  $\Gamma_1, \Gamma_2, \Gamma_3$ in terms of directional coefficients $A_2, A_3, A_4$
  (`pra47`–`pra49`).
- `Papers.arxiv_2610_20849.directionalLogHankelDet_eq_slice` and
  `Papers.arxiv_2610_20849.IsScalarProfileStronglyStarlike.norm_directionalLogHankelDet_le`:
  sharp bound $|H_{2,1}^{\log}(F; x_0)| \le \alpha^2 / 4$ on $\mathcal{S}^*_\alpha(\mathbb{B})$
  (`pra50`).
- `Papers.arxiv_2610_20849.directionalLogCoeff_symExtremalMapping`,
  `Papers.arxiv_2610_20849.norm_directionalLogHankelDet_symExtremalMapping`, and
  `Papers.arxiv_2610_20849.exists_stronglyStarlike_norm_directionalLogHankelDet_eq`:
  explicit verification of sharpness at the symmetric extremal mapping `symExtremalMapping α T`
  (`pra43`, `pra50`).
-/

public section

namespace Papers.arxiv_2610_20849

open Complex Metric Set PaperLib
open scoped Topology

section PrivateHelpers

private lemma smul_mem_ball_of_sphere {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    ξ • x₀ ∈ Metric.ball (0 : X) 1 := by
  rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp hx₀, mul_one]
  exact mem_ball_zero_iff.mp hξ

private lemma normingState_eval_sphere {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) : T x₀ = 1 := by
  have h := (BishopPhelpsBollobas.mem_normingStates_iff.mp hT).2
  rw [mem_sphere_zero_iff_norm.mp hx₀] at h
  simpa using h

private lemma iteratedDeriv_const_mul_ball (c : ℂ) {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (k : ℕ) :
    ∀ z ∈ Metric.ball (0 : ℂ) r,
      iteratedDeriv k (fun t : ℂ ↦ c * f t) z = c * iteratedDeriv k f z := by
  induction k generalizing f with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero]
  | succ k ih =>
    intro z hz
    have hev : deriv (fun t : ℂ ↦ c * f t) =ᶠ[𝓝 z] fun t : ℂ ↦ c * deriv f t :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun t ht ↦
        ((hf.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt.const_mul c).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ih (hf.deriv isOpen_ball) z hz,
      ← iteratedDeriv_succ']

private lemma symExtremal_mem_stronglyStarlike {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    IsScalarProfileStronglyStarlike α (symExtremalMapping α T)
      (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) := by
  rw [symExtremalMapping_def]
  exact liftedMapping_isScalarProfileStronglyStarlike hα₀ hα₁
    (Complex.isStronglyStarlikeOfOrder_stronglyStarlikeSymExtremal hα₀ hα₁) hT

end PrivateHelpers

section LocalLogAndSeries

/-- At `n = 0`, `directionalLogCoeff g x₀ 0 = 0` whenever `g 0 = 1`. -/
theorem directionalLogCoeff_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {g : X → ℂ} (hg0 : g 0 = 1) (x₀ : X) :
    directionalLogCoeff g x₀ 0 = 0 := by
  rw [directionalLogCoeff_def, iteratedDeriv_zero, zero_smul, hg0, Complex.log_one, mul_zero,
    zero_div]

/-- For a scalar-profile mapping on a nontrivial complex normed space, `directionalLogCoeff g x₀ 0
= 0` automatically via Remark `pra7`. -/
theorem IsScalarProfileMap.directionalLogCoeff_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g)
    (x₀ : X) :
    directionalLogCoeff g x₀ 0 = 0 :=
  Papers.arxiv_2610_20849.directionalLogCoeff_zero hF.profile_zero x₀

/-- **Definition `pra45` & Equation `pra46` (Local analytic logarithm and power series)**:
For any normalized scalar-profile holomorphic mapping `F(x) = g(x) • x` on the unit ball and any
boundary direction `x₀ ∈ Metric.sphere (0 : X) 1`, there exists `0 < δ ≤ 1` and a unique
holomorphic (indeed, even among continuous) branch `L : ℂ → ℂ` on `Metric.ball 0 δ` satisfying
`L 0 = 0` and `Complex.exp (L ξ) = g (ξ • x₀)` on `Metric.ball 0 δ`. Moreover, `L` has the
convergent Taylor expansion `L ξ = ∑' n, 2 * Γ_{n + 1} * ξ ^ (n + 1)` on `Metric.ball 0 δ`. -/
theorem existsUnique_local_log_of_isScalarProfileMap {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (Metric.ball 0 δ) ∧ L 0 = 0 ∧
      (∀ ξ ∈ Metric.ball 0 δ, Complex.exp (L ξ) = g (ξ • x₀)) ∧
      (∀ L' : ℂ → ℂ, ContinuousOn L' (Metric.ball 0 δ) → L' 0 = 0 →
        (∀ ξ ∈ Metric.ball 0 δ, Complex.exp (L' ξ) = g (ξ • x₀)) →
        Set.EqOn L' L (Metric.ball 0 δ)) ∧
      ∀ ξ ∈ Metric.ball 0 δ,
        HasSum (fun n : ℕ ↦ (2 * directionalLogCoeff g x₀ (n + 1)) * ξ ^ (n + 1)) (L ξ) := by
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hnorm := mem_sphere_zero_iff_norm.mp hx₀
    rw [h0, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm
  have : Nontrivial X := ⟨⟨x₀, 0, hx₀_ne⟩⟩
  have hg0 : g 0 = 1 := hF.profile_zero
  let ψ : ℂ → ℂ := fun ξ ↦ g (ξ • x₀)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) := fun ξ hξ ↦ by
    have hg_at := hF.differentiableOn_profile.differentiableAt
      (isOpen_ball.mem_nhds (smul_mem_ball_of_sphere hx₀ hξ))
    exact (hg_at.comp ξ (differentiableAt_id.smul_const x₀)).differentiableWithinAt
  have hψ0 : ψ 0 = 1 := by simp [ψ, hg0]
  have hre0 : (0 : ℝ) < (ψ 0).re := by rw [hψ0]; simp
  have hψ_at0 : DifferentiableAt ℂ ψ 0 :=
    hψ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hopen_re : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hnhds : ψ ⁻¹' {z : ℂ | (0 : ℝ) < z.re} ∩ Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (hψ_at0.continuousAt.preimage_mem_nhds (hopen_re.mem_nhds hre0))
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min r 1
  have hδ0 : 0 < δ := lt_min hr0 one_pos
  have hδ1 : δ ≤ 1 := min_le_right r 1
  have hball_sub : Metric.ball (0 : ℂ) δ ⊆ Metric.ball (0 : ℂ) 1 :=
    fun ξ hξ ↦ (hr_sub (Metric.ball_subset_ball (min_le_left r 1) hξ)).2
  have hball_re : ∀ ξ ∈ Metric.ball (0 : ℂ) δ, (0 : ℝ) < (ψ ξ).re :=
    fun ξ hξ ↦ (hr_sub (Metric.ball_subset_ball (min_le_left r 1) hξ)).1
  have hball_slit : ∀ ξ ∈ Metric.ball (0 : ℂ) δ, ψ ξ ∈ Complex.slitPlane :=
    fun ξ hξ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hball_re ξ hξ))
  let L : ℂ → ℂ := fun ξ ↦ Complex.log (ψ ξ)
  have hL_diff : DifferentiableOn ℂ L (Metric.ball (0 : ℂ) δ) := fun ξ hξ ↦ by
    have hψ_at : DifferentiableAt ℂ ψ ξ :=
      hψ_diff.differentiableAt (isOpen_ball.mem_nhds (hball_sub hξ))
    exact ((Complex.hasDerivAt_log (hball_slit ξ hξ)).comp ξ
      hψ_at.hasDerivAt).differentiableAt.differentiableWithinAt
  have hL0 : L 0 = 0 := by simp [L, hψ0]
  have hL_exp : ∀ ξ ∈ Metric.ball (0 : ℂ) δ, Complex.exp (L ξ) = ψ ξ :=
    fun ξ hξ ↦ Complex.exp_log (Complex.slitPlane_ne_zero (hball_slit ξ hξ))
  refine ⟨δ, hδ0, hδ1, L, hL_diff, hL0, hL_exp, ?_, ?_⟩
  · intro L' hL'_cont hL'0 hL'_exp ξ hξ
    let d : ℂ → ℂ := fun t ↦ L' t - L t
    have hd_cont : ContinuousOn d (Metric.ball (0 : ℂ) δ) :=
      hL'_cont.sub hL_diff.continuousOn
    let U : Set ℂ := Metric.ball (0 : ℂ) δ ∩ d ⁻¹' Metric.ball (0 : ℂ) (2 * Real.pi)
    let V : Set ℂ := Metric.ball (0 : ℂ) δ ∩ d ⁻¹' ({(0 : ℂ)}ᶜ)
    have hU_open : IsOpen U :=
      hd_cont.isOpen_inter_preimage isOpen_ball isOpen_ball
    have hV_open : IsOpen V :=
      hd_cont.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
    have hexp1 : ∀ t ∈ Metric.ball (0 : ℂ) δ, Complex.exp (d t) = 1 := fun t ht ↦ by
      dsimp only [d]
      rw [Complex.exp_sub, hL'_exp t ht, hL_exp t ht,
        div_self (Complex.slitPlane_ne_zero (hball_slit t ht))]
    have h_int : ∀ t ∈ Metric.ball (0 : ℂ) δ, ∃ k : ℤ, d t = k * (2 * Real.pi * Complex.I) :=
      fun t ht ↦ Complex.exp_eq_one_iff.mp (hexp1 t ht)
    have h_eq_zero_of_lt : ∀ t ∈ Metric.ball (0 : ℂ) δ, ‖d t‖ < 2 * Real.pi → d t = 0 := by
      intro t ht hnorm
      obtain ⟨k, hk⟩ := h_int t ht
      have hnorm_k : ‖d t‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      rw [hnorm_k] at hnorm
      have hk_lt : |(k : ℝ)| < 1 := by
        nlinarith [Real.pi_pos]
      have hk0 : k = 0 := by
        have h1 : |k| < (1 : ℤ) := by exact_mod_cast hk_lt
        have hgt := (abs_lt.mp h1).1
        have hlt := (abs_lt.mp h1).2
        omega
      rw [hk, hk0, Int.cast_zero, zero_mul]
    have hUV : Metric.ball (0 : ℂ) δ ⊆ U ∪ V := fun t ht ↦ by
      by_cases hdt : d t = 0
      · left
        exact ⟨ht, by rw [mem_preimage, hdt]; exact mem_ball_self (by positivity)⟩
      · right
        exact ⟨ht, hdt⟩
    have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun t ⟨ht, htu⟩ ⟨_, htv⟩ ↦
      htv (h_eq_zero_of_lt t ht (mem_ball_zero_iff.mp htu))
    have h0U : (Metric.ball (0 : ℂ) δ ∩ U).Nonempty := by
      refine ⟨0, mem_ball_self hδ0, mem_ball_self hδ0, ?_⟩
      change d 0 ∈ Metric.ball (0 : ℂ) (2 * Real.pi)
      have hd0 : d 0 = 0 := by simp [d, hL'0, hL0]
      rw [hd0]
      exact mem_ball_self (by positivity)
    have hsubU : Metric.ball (0 : ℂ) δ ⊆ U :=
      (convex_ball (0 : ℂ) δ).isPreconnected.subset_left_of_subset_union hU_open hV_open
        hUV_disj hUV h0U
    have hdξ0 : d ξ = 0 := h_eq_zero_of_lt ξ hξ (mem_ball_zero_iff.mp (hsubU hξ).2)
    exact sub_eq_zero.mp hdξ0
  · intro ξ hξ
    have hsum := Complex.hasSum_taylorSeries_on_ball hL_diff hξ
    have hcoeff : ∀ k : ℕ, 2 * directionalLogCoeff g x₀ k =
        iteratedDeriv k L 0 / (k.factorial : ℂ) := fun k ↦ by
      rw [directionalLogCoeff_def]
      have hconst : iteratedDeriv k (fun t : ℂ ↦ (1 / 2 : ℂ) * L t) 0 =
          (1 / 2 : ℂ) * iteratedDeriv k L 0 :=
        iteratedDeriv_const_mul_ball (1 / 2 : ℂ) hL_diff k 0 (mem_ball_self hδ0)
      change 2 * (iteratedDeriv k (fun t : ℂ ↦ (1 / 2 : ℂ) * L t) 0 / (k.factorial : ℂ)) = _
      rw [hconst]
      ring
    have hsum0 : HasSum (fun k : ℕ ↦
        (k.factorial : ℂ)⁻¹ * (ξ ^ k * iteratedDeriv k L 0)) (L ξ) := by
      simpa [sub_zero, smul_eq_mul] using hsum
    have hs : HasSum (fun n : ℕ ↦
        ((n + 1).factorial : ℂ)⁻¹ * (ξ ^ (n + 1) * iteratedDeriv (n + 1) L 0)) (L ξ) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hsum0
      simpa [hL0] using h1
    refine hs.congr_fun fun n ↦ ?_
    rw [hcoeff (n + 1), div_eq_inv_mul]
    ring

end LocalLogAndSeries

section SliceLogCorrespondence

/-- **Slice correspondence for directional logarithmic coefficients**: for any scalar-profile map
`F(x) = g(x) • x`, `x₀ ∈ Metric.sphere (0 : X) 1`, and `T ∈ BishopPhelpsBollobas.normingStates ℂ X
x₀`, every directional logarithmic coefficient `directionalLogCoeff g x₀ n` equals the classical
logarithmic coefficient `Complex.logCoeff (sliceFunction F x₀ T) n` of the one-variable slice
function. -/
theorem directionalLogCoeff_eq_slice_logCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) (n : ℕ) :
    directionalLogCoeff g x₀ n = Complex.logCoeff (sliceFunction F x₀ T) n := by
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hnorm := mem_sphere_zero_iff_norm.mp hx₀
    rw [h0, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm
  have : Nontrivial X := ⟨⟨x₀, 0, hx₀_ne⟩⟩
  have hnorm_slice : Complex.IsNormalizedAnalytic (sliceFunction F x₀ T) :=
    hF.isNormalizedAnalytic_slice hx₀ hT
  have hTx₀ : T x₀ = 1 := normingState_eval_sphere hx₀ hT
  have hev_dslope : (fun ξ : ℂ ↦ g (ξ • x₀)) =ᶠ[𝓝 (0 : ℂ)]
      fun ξ : ℂ ↦ dslope (sliceFunction F x₀ T) 0 ξ := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun ξ hξ ↦ ?_
    dsimp only
    by_cases hξ0 : ξ = 0
    · subst hξ0
      rw [zero_smul, hF.profile_zero, hnorm_slice.dslope_zero]
    · rw [hnorm_slice.dslope_eq_div hξ0, sliceFunction_apply,
        hF.eqOn (smul_mem_ball_of_sphere hx₀ hξ), map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hTx₀, mul_one, mul_div_cancel_right₀ _ hξ0]
  have hev_log : (fun ξ : ℂ ↦ (1 / 2 : ℂ) * Complex.log (g (ξ • x₀))) =ᶠ[𝓝 (0 : ℂ)]
      fun ξ : ℂ ↦ (1 / 2 : ℂ) * Complex.log (dslope (sliceFunction F x₀ T) 0 ξ) :=
    hev_dslope.mono fun _ h ↦ congrArg (fun w : ℂ ↦ (1 / 2 : ℂ) * Complex.log w) h
  rw [directionalLogCoeff_def, Complex.logCoeff_def, hev_log.iteratedDeriv_eq n]

/-- **Equation `pra47`**: $\Gamma_1 = \frac{1}{2} A_2$. -/
theorem directionalLogCoeff_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    directionalLogCoeff g x₀ 1 = (1 / 2 : ℂ) * directionalCoeff F x₀ T 2 := by
  rw [directionalLogCoeff_eq_slice_logCoeff hF hx₀ hT 1,
    (hF.isNormalizedAnalytic_slice hx₀ hT).logCoeff_one_eq_taylorCoeffZero,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 2]
  ring

/-- **Equation `pra48`**: $\Gamma_2 = \frac{1}{2}(A_3 - \frac{1}{2} A_2^2)$. -/
theorem directionalLogCoeff_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    directionalLogCoeff g x₀ 2 =
      (1 / 2 : ℂ) * (directionalCoeff F x₀ T 3 - (1 / 2 : ℂ) * directionalCoeff F x₀ T 2 ^ 2) := by
  rw [directionalLogCoeff_eq_slice_logCoeff hF hx₀ hT 2,
    (hF.isNormalizedAnalytic_slice hx₀ hT).logCoeff_two_eq_taylorCoeffZero,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 2,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 3]
  ring

/-- **Equation `pra49`**: $\Gamma_3 = \frac{1}{2}(A_4 - A_2 A_3 + \frac{1}{3} A_2^3)$. -/
theorem directionalLogCoeff_three {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    directionalLogCoeff g x₀ 3 =
      (1 / 2 : ℂ) * (directionalCoeff F x₀ T 4 -
        directionalCoeff F x₀ T 2 * directionalCoeff F x₀ T 3 +
        (1 / 3 : ℂ) * directionalCoeff F x₀ T 2 ^ 3) := by
  rw [directionalLogCoeff_eq_slice_logCoeff hF hx₀ hT 3,
    (hF.isNormalizedAnalytic_slice hx₀ hT).logCoeff_three,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 2,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 3,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 4]
  ring

/-- **Equations `pra47`–`pra49`**: Closed-form expressions for the first three directional
logarithmic coefficients $\Gamma_1, \Gamma_2, \Gamma_3$ in terms of the directional coefficients
$A_2, A_3, A_4$. -/
theorem directionalLogCoeff_one_two_three {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    directionalLogCoeff g x₀ 1 = (1 / 2 : ℂ) * directionalCoeff F x₀ T 2 ∧
      directionalLogCoeff g x₀ 2 =
        (1 / 2 : ℂ) *
          (directionalCoeff F x₀ T 3 - (1 / 2 : ℂ) * directionalCoeff F x₀ T 2 ^ 2) ∧
      directionalLogCoeff g x₀ 3 =
        (1 / 2 : ℂ) * (directionalCoeff F x₀ T 4 -
          directionalCoeff F x₀ T 2 * directionalCoeff F x₀ T 3 +
          (1 / 3 : ℂ) * directionalCoeff F x₀ T 2 ^ 3) :=
  ⟨directionalLogCoeff_one hF hx₀ hT, directionalLogCoeff_two hF hx₀ hT,
    directionalLogCoeff_three hF hx₀ hT⟩

/-- Slice identity for the second directional logarithmic Hankel determinant:
$H_{2,1}^{\log}(F; x_0) = \Gamma_1 \Gamma_3 - \Gamma_2^2 = \gamma_1(f)\gamma_3(f) -
\gamma_2(f)^2$. -/
theorem directionalLogHankelDet_eq_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → X} {g : X → ℂ} (hF : IsScalarProfileMap F g) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    directionalLogHankelDet g x₀ = Complex.logHankelDet (sliceFunction F x₀ T) 2 1 := by
  rw [directionalLogHankelDet_def, Complex.logHankelDet_two_one,
    directionalLogCoeff_eq_slice_logCoeff hF hx₀ hT 1,
    directionalLogCoeff_eq_slice_logCoeff hF hx₀ hT 2,
    directionalLogCoeff_eq_slice_logCoeff hF hx₀ hT 3]

end SliceLogCorrespondence

section SecondLogHankel

/-- **Theorem `pra50` (Second logarithmic Hankel determinant bound)**: For every `F ∈ S*_α(𝔹)`
(`IsScalarProfileStronglyStarlike α F g`) and every `x₀ ∈ Metric.sphere (0 : X) 1`,
`‖directionalLogHankelDet g x₀‖ ≤ α ^ 2 / 4`. -/
theorem IsScalarProfileStronglyStarlike.norm_directionalLogHankelDet_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X}
    (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) :
    ‖directionalLogHankelDet g x₀‖ ≤ α ^ 2 / 4 := by
  have hx₀_norm_ne : ‖x₀‖ ≠ 0 := by
    rw [mem_sphere_zero_iff_norm.mp hx₀]
    exact one_ne_zero
  obtain ⟨T, hT⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℂ) hx₀_norm_ne
  rw [directionalLogHankelDet_eq_slice hF.isScalarProfileMap hx₀ hT]
  exact (hF.isStronglyStarlikeOfOrder_slice hx₀ hT).norm_logHankelDet_two_one_le hF.pos hF.le_one

/-- **Theorem `pra50` (Sharpness calculation at the symmetric extremal mapping)**: For `0 < α ≤ 1`,
`u ∈ Metric.sphere (0 : X) 1`, and `T ∈ BishopPhelpsBollobas.normingStates ℂ X u`, the symmetric
extremal mapping `symExtremalMapping α T` (`pra43`) satisfies `Γ₁ = 0`, `Γ₂ = α / 2`, `Γ₃ = 0`, and
`H_{2,1}^{\log} = -α^2 / 4`. -/
theorem directionalLogCoeff_symExtremalMapping {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    directionalLogCoeff (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u 1 = 0 ∧
      directionalLogCoeff (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u 2 =
        (α : ℂ) / 2 ∧
      directionalLogCoeff (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u 3 = 0 ∧
      directionalLogHankelDet (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u =
        -((α : ℂ) ^ 2 / 4) := by
  have hstar : IsScalarProfileStronglyStarlike α (symExtremalMapping α T)
      (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) :=
    symExtremal_mem_stronglyStarlike hα₀ hα₁ hT
  have hprof := hstar.isScalarProfileMap
  have hsym := Complex.isStronglyStarlikeOfOrder_stronglyStarlikeSymExtremal hα₀ hα₁
  obtain ⟨hγ1, hγ2, hγ3⟩ := directionalLogCoeff_one_two_three hprof hu hT
  have hA : ∀ k : ℕ, directionalCoeff (symExtremalMapping α T) u T k =
      Complex.taylorCoeffZero (Complex.stronglyStarlikeSymExtremal α) k := fun k ↦ by
    rw [symExtremalMapping_def]
    exact liftedMapping_directionalCoeff_eq hsym.isNormalizedAnalytic hu hT k
  obtain ⟨ha2, ha3, ha4, _⟩ := Complex.taylorCoeffZero_two_to_five_stronglyStarlikeSymExtremal α
  have hA2 : directionalCoeff (symExtremalMapping α T) u T 2 = 0 := by rw [hA 2, ha2]
  have hA3 : directionalCoeff (symExtremalMapping α T) u T 3 = (α : ℂ) := by rw [hA 3, ha3]
  have hA4 : directionalCoeff (symExtremalMapping α T) u T 4 = 0 := by rw [hA 4, ha4]
  have h1 : directionalLogCoeff (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u 1 =
      0 := by
    rw [hγ1, hA2, mul_zero]
  have h2 : directionalLogCoeff (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u 2 =
      (α : ℂ) / 2 := by
    rw [hγ2, hA2, hA3]
    ring
  have h3 : directionalLogCoeff (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u 3 =
      0 := by
    rw [hγ3, hA2, hA3, hA4]
    ring
  have hdet : directionalLogHankelDet
      (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u = -((α : ℂ) ^ 2 / 4) := by
    rw [directionalLogHankelDet_def, h1, h2, h3]
    ring
  exact ⟨h1, h2, h3, hdet⟩

/-- **Theorem `pra50` (Norm attainment at the symmetric extremal mapping)**: For `0 < α ≤ 1`,
`u ∈ Metric.sphere (0 : X) 1`, and `T ∈ BishopPhelpsBollobas.normingStates ℂ X u`,
`‖directionalLogHankelDet (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u‖ =
α ^ 2 / 4`. -/
theorem norm_directionalLogHankelDet_symExtremalMapping {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ‖directionalLogHankelDet (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) u‖ =
      α ^ 2 / 4 := by
  have hdet := (directionalLogCoeff_symExtremalMapping hα₀ hα₁ hu hT).2.2.2
  rw [hdet, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα₀.le,
    Complex.norm_ofNat]

/-- **Theorem `pra50` (Sharpness in $\mathcal{S}^*_\alpha(\mathbb{B})$)**: On any nontrivial
complex normed space `X` and for any `0 < α ≤ 1`, there exist `F, g` satisfying
`IsScalarProfileStronglyStarlike α F g` and `x₀ ∈ Metric.sphere (0 : X) 1` attaining
`‖directionalLogHankelDet g x₀‖ = α ^ 2 / 4`. -/
theorem exists_stronglyStarlike_norm_directionalLogHankelDet_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) :
    ∃ (F : X → X) (g : X → ℂ) (x₀ : X),
      IsScalarProfileStronglyStarlike α F g ∧ x₀ ∈ Metric.sphere (0 : X) 1 ∧
        ‖directionalLogHankelDet g x₀‖ = α ^ 2 / 4 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let u : X := (‖v‖ : ℝ)⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hu : u ∈ Metric.sphere (0 : X) 1 := mem_sphere_zero_iff_norm.mpr hu_norm
  obtain ⟨T, hT⟩ := BishopPhelpsBollobas.normingStates_nonempty_of_norm_ne_zero (𝕜 := ℂ)
    (by rw [hu_norm]; exact one_ne_zero)
  exact ⟨symExtremalMapping α T, liftingProfile (Complex.stronglyStarlikeSymExtremal α) T, u,
    symExtremal_mem_stronglyStarlike hα₀ hα₁ hT, hu,
    norm_directionalLogHankelDet_symExtremalMapping hα₀ hα₁ hu hT⟩

end SecondLogHankel

end Papers.arxiv_2610_20849
