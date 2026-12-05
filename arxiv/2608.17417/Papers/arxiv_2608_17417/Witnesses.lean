module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pahan Dewasurendra, Subhashini
   Jayawardhana, "Self-Bounding Regret Matching+ in Potential Games and Product-Simplex
   Optimization", arXiv:2608.17417, https://arxiv.org/abs/2608.17417. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17417.PotentialNash
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for `arXiv:2608.17417`

This module provides concrete, non-degenerate, intended-domain joint-hypothesis witnesses for all
main theorems of `arXiv:2608.17417`:

* `witness_conservation_and_sharp_charge`: a nontrivial 3-action RM+ step (`r = (1, 1, 0)`,
  `x = (1/2, 1/2, 0)`, `u = (0, 0, 1)`) with `‖r‖₁ = 2 > 0` and forward gain `D = 1/3 > 0`,
  simultaneously instantiating Lemma 1, Theorem 2, Corollary 3, and Proposition 10.
* `witness_smooth_simplex_theorem4`: a smooth quadratic objective `f(x) = x_0^2 + x_1` on `Δ_3`
  with Lipschitz gradient (`L = 2 > 0`), gradient coordinate range `G = 2 > 0`, positive range
  `Δ_f ≥ 1 > 0`, and non-KKT starting point `x₀ = (0, 0, 1)` (`Gap(x₀) = 1 > 0`), instantiating
  Theorem 4 (`smooth_simplex_uniform_regret_and_kkt_rate`).
* `witness_product_simplex_theorem5`: a coupled 2-block bilinear objective `f(x, y) = x_0 y_0` on
  `Δ_2 × Δ_2` with `L = 1 > 0`, `G = 1 > 0`, `Δ_f ≥ 1 > 0`, and mixed zero/nonzero consistent
  initial states, instantiating Theorem 5 (`cyclic_product_simplex_optimization`).
* `witness_potential_games_theorems6_to_9`: a 2-player 2×2 coordination game with exact potential
  `Φ(s) = 1_{s_0 = s_1}` (`Δ_Φ = 1 > 0`), own-action payoff range `≤ 1`, and non-equilibrium start
  `x₀ = (e_0, e_1)` (`nashGap = 1 > 0`), simultaneously instantiating Theorems 6, 7, 8, phased
  lazy RM+ (`eq:phased`), and Theorem 9.
-/

public section

namespace Papers.arxiv_2608_17417

open Finset Filter Cslib.GameTheory
open scoped RealInnerProductSpace Topology

/-! ### Witness 1: Lemma 1, Theorem 2, Corollary 3, Proposition 10 on `Fin 3` -/

/-- Non-degenerate 3-action witness confirming joint satisfiability of Lemma 1, Theorem 2,
Corollary 3, and Proposition 10 with `‖r‖₁ = 2 > 0` and forward gain `D = 1/3 > 0`. -/
theorem witness_conservation_and_sharp_charge :
    ∃ (r x u : Fin 3 → ℝ),
      IsConsistentRegretState r x ∧
      0 < l1Norm r ∧
      0 < rmPlusForwardGain r x u ∧
      2 * l1Norm (rmPlusNextState r x u) * rmPlusForwardGain r x u =
        l2Norm (rmPlusNextState r x u) ^ 2 - l2Norm r ^ 2 +
          l2Norm (rmPlusStepIncrement r x u) ^ 2 ∧
      l2Norm (rmPlusNextState r x u) - l2Norm r ≤
        Real.sqrt (Fintype.card (Fin 3) - 1 : ℕ) * rmPlusForwardGain r x u ∧
      (∀ T ≥ 1, rmPlusRegret (fun _ ↦ u) 0 x T ≤
        Real.sqrt (Fintype.card (Fin 3) - 1 : ℕ) * centeredVariation (fun _ ↦ u) T) ∧
      (∀ T : ℕ, rmPlusRegret (fun _ ↦ u) r x T ≤
        l2Norm r + Real.sqrt (Fintype.card (Fin 3) - 1 : ℕ) *
          ∑ t ∈ range T, rmPlusForwardGainAt (fun _ ↦ u) r x t) := by
  let r : Fin 3 → ℝ := ![1, 1, 0]
  let x : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let u : Fin 3 → ℝ := ![0, 0, 1]
  have hr_nn : ∀ a, 0 ≤ r a := fun a ↦ by fin_cases a <;> norm_num [r]
  have hr_sum : ∑ a : Fin 3, r a = 2 := by
    rw [Fin.sum_univ_three]
    norm_num [r]
  have hr_l1 : l1Norm r = 2 := by
    rw [l1Norm_of_nonneg hr_nn, hr_sum]
  have hr_ne : r ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0
    norm_num [r] at h
  have hx_eq : x = (∑ a, r a)⁻¹ • r := by
    funext a
    rw [hr_sum, Pi.smul_apply, smul_eq_mul]
    fin_cases a <;> norm_num [r, x]
  have hx_mix : IsMixedStrategy x := by
    rw [isMixedStrategy_iff]
    refine ⟨fun a ↦ by fin_cases a <;> norm_num [x], ?_⟩
    rw [Fin.sum_univ_three]
    norm_num [x]
  have hcons : IsConsistentRegretState r x :=
    isConsistentRegretState_iff.2 ⟨hr_nn, hx_mix, fun _ ↦ hx_eq⟩
  have hD_pos : 0 < rmPlusForwardGain r x u := by
    have hxu : ∑ a : Fin 3, x a * u a = 0 := by
      rw [Fin.sum_univ_three]
      norm_num [x, u]
    have hnext : rmPlusNextState r x u = ![1, 1, 1] := by
      funext a
      rw [rmPlusNextState_apply, rmPlusGain_apply, hxu]
      fin_cases a <;> norm_num [r, u]
    have hnext_sum : ∑ a : Fin 3, rmPlusNextState r x u a = 3 := by
      rw [hnext, Fin.sum_univ_three]
      norm_num
    have hnext_ne : rmPlusNextState r x u ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 0
      rw [hnext] at h
      norm_num at h
    have hx'_eq : rmPlusNextStrategy r x u = ![1 / 3, 1 / 3, 1 / 3] := by
      funext a
      rw [rmPlusNextStrategy_of_ne_zero hnext_ne, hnext_sum, hnext, Pi.smul_apply, smul_eq_mul]
      fin_cases a <;> norm_num
    rw [rmPlusForwardGain_eq_sum, hx'_eq, Fin.sum_univ_three]
    norm_num [x, u]
  refine ⟨r, x, u, hcons, by rw [hr_l1]; norm_num, hD_pos,
    rmPlus_exact_accounting_eq hcons u,
    rmPlus_sharp_charge hcons u,
    fun T hT ↦ ?_,
    fun T ↦ ?_⟩
  · have hcor := rmPlus_centered_variation_bound (fun _ ↦ u) hx_mix hT
    exact hcor.1.trans hcor.2
  · let Ψ : ℕ → ℝ := fun t ↦ ∑ k ∈ range t, rmPlusForwardGainAt (fun _ ↦ u) r x k
    have hdom : ∀ t < T, rmPlusForwardGainAt (fun _ ↦ u) r x t ≤ Ψ (t + 1) - Ψ t + 0 := by
      intro t _
      dsimp only [Ψ]
      rw [sum_range_succ, add_zero, add_sub_cancel_left]
    have happrox := rmPlus_approx_gain_dominance (fun _ ↦ u) hcons Ψ (fun _ ↦ 0) hdom
    simpa [Ψ] using happrox

/-! ### Witness 2: Theorem 4 on `Δ_3` with quadratic `f(x) = x_0^2 + x_1` -/

/-- Smooth non-linear quadratic objective `f(x) = x_0^2 + x_1` on `EuclideanSpace ℝ (Fin 3)`. -/
def witnessQuadObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x.ofLp 0 ^ 2 + x.ofLp 1

/-- Exact gradient of `witnessQuadObj` at every `x`. -/
theorem hasGradientAt_witnessQuadObj (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt witnessQuadObj
      (WithLp.toLp 2
        (fun a : Fin 3 ↦ if a = 0 then 2 * x.ofLp 0 else if a = 1 then 1 else 0)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  have hf : HasFDerivAt witnessQuadObj ((2 * x.ofLp 0) • p0 + p1) x := by
    have h0 := (p0.hasFDerivAt (x := x)).pow 2
    have h0' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 0 ^ 2)
        ((2 * x.ofLp 0) • p0) x := by
      simpa [p0, smul_smul] using h0
    exact h0'.add (p1.hasFDerivAt (x := x))
  convert hf using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, p0, p1,
    PiLp.proj_apply, RCLike.inner_apply, conj_trivial]
  norm_num
  ring

/-- Non-degenerate intended-domain witness for Theorem 4
(`smooth_simplex_uniform_regret_and_kkt_rate`) on `Δ_3` with `f(x) = x_0^2 + x_1`, `L = 2 > 0`,
`G = 2 > 0`, `Δ_f ≥ 1 > 0`, and non-KKT start `x₀ = (0, 0, 1)` (`Gap(x₀) = 1 > 0`). -/
theorem witness_smooth_simplex_theorem4 :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (L : NNReal) (G : ℝ) (x₀ : Fin 3 → ℝ),
      0 < (L : ℝ) ∧ 0 < G ∧ 1 ≤ simplexRange f ∧
      IsMixedStrategy x₀ ∧ 0 < simplexKKTGap f (WithLp.toLp 2 x₀) ∧
      (∀ x ∈ simplexSet (Fin 3), DifferentiableAt ℝ f x) ∧
      LipschitzOnWith L (gradient f) (simplexSet (Fin 3)) ∧
      (∀ x ∈ simplexSet (Fin 3), ∀ a b,
        |(gradient f x).ofLp a - (gradient f x).ofLp b| ≤ G) ∧
      (∀ T ≥ 1,
        let M := smoothStateBound (Fintype.card (Fin 3)) G (L : ℝ) (simplexRange f)
        let C := smoothGapConstant (Fintype.card (Fin 3)) G (L : ℝ) (simplexRange f)
        rmPlusRegret (smoothRMPlusUtility f x₀) 0 x₀ T ≤ M ∧
          ∃ t < T, simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ≤
            Real.sqrt (C / (T : ℝ))) := by
  let f := witnessQuadObj
  let L : NNReal := 2
  let G : ℝ := 2
  let x₀ : Fin 3 → ℝ := ![0, 0, 1]
  have hgrad : ∀ x, gradient f x =
      WithLp.toLp 2 (fun a : Fin 3 ↦ if a = 0 then 2 * x.ofLp 0 else if a = 1 then 1 else 0) :=
    fun x ↦ (hasGradientAt_witnessQuadObj x).gradient
  have hdiff : ∀ x ∈ simplexSet (Fin 3), DifferentiableAt ℝ f x :=
    fun x _ ↦ (hasGradientAt_witnessQuadObj x).differentiableAt
  have hlip : LipschitzOnWith L (gradient f) (simplexSet (Fin 3)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    rw [dist_eq_norm, dist_eq_norm, hgrad x, hgrad y]
    have hsq : ‖WithLp.toLp 2 (fun a : Fin 3 ↦
            if a = 0 then 2 * x.ofLp 0 else if a = 1 then 1 else 0) -
        WithLp.toLp 2 (fun a : Fin 3 ↦
            if a = 0 then 2 * y.ofLp 0 else if a = 1 then 1 else 0)‖ ^ 2 ≤
        ((L : ℝ) * ‖x - y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, L, NNReal.coe_ofNat]
      norm_num
      nlinarith [sq_nonneg (x.ofLp 1 - y.ofLp 1), sq_nonneg (x.ofLp 2 - y.ofLp 2)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hG : ∀ x ∈ simplexSet (Fin 3), ∀ a b,
      |(gradient f x).ofLp a - (gradient f x).ofLp b| ≤ G := by
    intro x hx a b
    have hmix : IsMixedStrategy x.ofLp := mem_simplexSet_iff.1 hx
    have h0_nn : 0 ≤ x.ofLp 0 := hmix.nonneg 0
    have h0_le : x.ofLp 0 ≤ 1 := by
      have h1 := hmix.sum_eq_one
      rw [Fin.sum_univ_three] at h1
      linarith [hmix.nonneg 1, hmix.nonneg 2]
    rw [hgrad x]
    fin_cases a <;> fin_cases b <;> dsimp only [G] <;> norm_num <;>
      rw [abs_le] <;> constructor <;> linarith
  have hx₀_mix : IsMixedStrategy x₀ := by
    rw [isMixedStrategy_iff]
    refine ⟨fun a ↦ by fin_cases a <;> norm_num [x₀], ?_⟩
    rw [Fin.sum_univ_three]
    norm_num [x₀]
  have hrange : 1 ≤ simplexRange f := by
    have hcont : ContinuousOn f (simplexSet (Fin 3)) :=
      fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
    have he0 : WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ) ∈ simplexSet (Fin 3) := by
      rw [mem_simplexSet_iff, isMixedStrategy_iff]
      refine ⟨fun a ↦ by fin_cases a <;> norm_num, ?_⟩
      rw [Fin.sum_univ_three]; norm_num
    have he2 : WithLp.toLp 2 x₀ ∈ simplexSet (Fin 3) := mem_simplexSet_iff.2 hx₀_mix
    have hsub := sub_le_simplexRange hcont he2 he0
    have hf0 : f (WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)) = 1 := by
      simp [f, witnessQuadObj]
    have hf2 : f (WithLp.toLp 2 x₀) = 0 := by
      simp [f, witnessQuadObj, x₀]
    linarith
  have hgap0 : 0 < simplexKKTGap f (WithLp.toLp 2 x₀) := by
    rw [simplexKKTGap_eq_sSup (f := f)]
    have he1 : WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ) ∈ simplexSet (Fin 3) := by
      rw [mem_simplexSet_iff, isMixedStrategy_iff]
      refine ⟨fun a ↦ by fin_cases a <;> norm_num, ?_⟩
      rw [Fin.sum_univ_three]; norm_num
    have hbd : BddAbove ((fun y : EuclideanSpace ℝ (Fin 3) ↦
        ⟪y - WithLp.toLp 2 x₀, gradient f (WithLp.toLp 2 x₀)⟫) '' simplexSet (Fin 3)) := by
      have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ⟪y - WithLp.toLp 2 x₀, gradient f (WithLp.toLp 2 x₀)⟫) (simplexSet (Fin 3)) :=
        ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
      exact (isCompact_simplexSet.image_of_continuousOn hcont).bddAbove
    have hval : ⟪WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ) - WithLp.toLp 2 x₀,
        gradient f (WithLp.toLp 2 x₀)⟫ = 1 := by
      rw [hgrad, PiLp.inner_apply, Fin.sum_univ_three]
      simp [x₀]
    have hle := le_csSup hbd ⟨WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ), he1, hval⟩
    linarith
  refine ⟨f, L, G, x₀, by norm_num [L], by norm_num [G], hrange, hx₀_mix, hgap0, hdiff, hlip, hG,
    fun T hT ↦ ?_⟩
  have hthm := smooth_simplex_uniform_regret_and_kkt_rate hdiff hlip hG hx₀_mix hT
  exact ⟨hthm.1.1.trans hthm.1.2, hthm.2.2.1⟩

/-! ### Witness 3: Theorem 5 on `Δ_2 × Δ_2` with coupled bilinear `f(x, y) = x_0 y_0` -/

/-- Coupled 2-block bilinear objective `f(x, y) = x_0 y_0` on
`ProductSpace (fun _ : Fin 2 ↦ Fin 2)`. -/
def witnessBilinObj (x : ProductSpace (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  blockOfProduct x 0 0 * blockOfProduct x 1 0

/-- Exact gradient of `witnessBilinObj` at every `x`. -/
theorem hasGradientAt_witnessBilinObj (x : ProductSpace (fun _ : Fin 2 ↦ Fin 2)) :
    HasGradientAt witnessBilinObj
      (mkProductSpace (S := fun _ : Fin 2 ↦ Fin 2) fun i a ↦
        if a = 0 then (if i = 0 then blockOfProduct x 1 0 else blockOfProduct x 0 0) else 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let b0 : ProductSpace (fun _ : Fin 2 ↦ Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    PiLp.proj 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) 0
  let b1 : ProductSpace (fun _ : Fin 2 ↦ Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    PiLp.proj 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) 1
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p0 : ProductSpace (fun _ : Fin 2 ↦ Fin 2) →L[ℝ] ℝ := c0.comp b0
  let p1 : ProductSpace (fun _ : Fin 2 ↦ Fin 2) →L[ℝ] ℝ := c0.comp b1
  have hp0 : ∀ y, p0 y = blockOfProduct y 0 0 := fun y ↦ (blockOfProduct_apply y 0 0).symm
  have hp1 : ∀ y, p1 y = blockOfProduct y 1 0 := fun y ↦ (blockOfProduct_apply y 1 0).symm
  have hf : HasFDerivAt witnessBilinObj ((p0 x) • p1 + (p1 x) • p0) x := by
    have hfun : witnessBilinObj = fun y ↦ p0 y * p1 y := by
      funext y
      simp only [witnessBilinObj, hp0, hp1]
    rw [hfun]
    exact (p0.hasFDerivAt (x := x)).mul (p1.hasFDerivAt (x := x))
  convert hf using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, inner_mkProductSpace]
  simp only [Fin.sum_univ_two, blockOfProduct_mkProductSpace, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hp0, hp1]
  norm_num
  ring

/-- Non-degenerate intended-domain witness for Theorem 5 (`cyclic_product_simplex_optimization`) on
`Δ_2 × Δ_2` with coupled `f(x, y) = x_0 y_0`, `L = 1 > 0`, `G = 1 > 0`, `Δ_f ≥ 1 > 0`, and mixed
zero/nonzero consistent initial states. -/
theorem witness_product_simplex_theorem5 :
    ∃ (f : ProductSpace (fun _ : Fin 2 ↦ Fin 2) → ℝ) (L : NNReal) (G : ℝ)
      (r₀ x₀ : ∀ _ : Fin 2, Fin 2 → ℝ),
      0 < (L : ℝ) ∧ 0 < G ∧ 1 ≤ productRange f ∧
      (∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) ∧
      (r₀ 0 = 0 ∧ r₀ 1 ≠ 0) ∧
      (∀ x ∈ productSimplex (fun _ : Fin 2 ↦ Fin 2), DifferentiableAt ℝ f x) ∧
      LipschitzOnWith L (gradient f) (productSimplex (fun _ : Fin 2 ↦ Fin 2)) ∧
      (∀ x ∈ productSimplex (fun _ : Fin 2 ↦ Fin 2), ∀ i (a b : Fin 2),
        |blockOfProduct (gradient f x) i a - blockOfProduct (gradient f x) i b| ≤ G) ∧
      Tendsto (fun k : ℕ ↦ productKKTGap f (cyclicEndProfile f r₀ x₀ (k + 1))) atTop (𝓝 0) := by
  let S : Fin 2 → Type := fun _ ↦ Fin 2
  let f : ProductSpace S → ℝ := witnessBilinObj
  let L : NNReal := 1
  let G : ℝ := 1
  let r₀ : ∀ i : Fin 2, S i → ℝ := fun i ↦ if i = 0 then 0 else ![1, 0]
  let x₀ : ∀ i : Fin 2, S i → ℝ := fun i ↦ if i = 0 then ![1 / 2, 1 / 2] else ![1, 0]
  have hgrad : ∀ x, gradient f x = mkProductSpace (S := S) fun i a ↦
      if a = 0 then (if i = 0 then blockOfProduct x 1 0 else blockOfProduct x 0 0) else 0 :=
    fun x ↦ (hasGradientAt_witnessBilinObj x).gradient
  have hdiff : ∀ x ∈ productSimplex S, DifferentiableAt ℝ f x :=
    fun x _ ↦ (hasGradientAt_witnessBilinObj x).differentiableAt
  have hlip : LipschitzOnWith L (gradient f) (productSimplex S) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    rw [dist_eq_norm, dist_eq_norm, hgrad x, hgrad y]
    have hsq : ‖mkProductSpace (S := S) (fun i a ↦
            if a = 0 then (if i = 0 then blockOfProduct x 1 0 else blockOfProduct x 0 0) else 0) -
          mkProductSpace (S := S) (fun i a ↦
            if a = 0 then (if i = 0 then blockOfProduct y 1 0 else blockOfProduct y 0 0)
            else 0)‖ ^ 2 ≤
        ((L : ℝ) * ‖x - y‖) ^ 2 := by
      rw [norm_sq_mkProductSpace_sub, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [l2Norm_sq, Pi.sub_apply, L, NNReal.coe_one, one_pow, one_mul,
        WithLp.ofLp_sub, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, blockOfProduct_apply, S]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
      nlinarith [sq_nonneg ((x.ofLp 0).ofLp 1 - (y.ofLp 0).ofLp 1),
        sq_nonneg ((x.ofLp 1).ofLp 1 - (y.ofLp 1).ofLp 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hG : ∀ x ∈ productSimplex S, ∀ i (a b : S i),
      |blockOfProduct (gradient f x) i a - blockOfProduct (gradient f x) i b| ≤ G := by
    intro x hx i a b
    have hmix := mem_productSimplex_iff.1 hx
    have hbound : ∀ j : Fin 2, 0 ≤ blockOfProduct x j 0 ∧ blockOfProduct x j 0 ≤ 1 := fun j ↦ by
      have hmj := hmix j
      have hsum := hmj.sum_eq_one
      rw [Fin.sum_univ_two] at hsum
      exact ⟨hmj.nonneg 0, by linarith [hmj.nonneg 1]⟩
    rw [hgrad x, blockOfProduct_mkProductSpace]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> dsimp only [G] <;> norm_num <;>
      rw [abs_le] <;> constructor <;> linarith [(hbound 0).1, (hbound 0).2,
        (hbound 1).1, (hbound 1).2]
  have hcons : ∀ i : Fin 2, IsConsistentRegretState (r₀ i) (x₀ i) := by
    intro i
    fin_cases i
    · have hx0 : IsMixedStrategy (x₀ 0) := by
        rw [isMixedStrategy_iff]
        refine ⟨fun a ↦ by fin_cases a <;> norm_num [x₀], ?_⟩
        rw [Fin.sum_univ_two]; norm_num [x₀]
      simpa [r₀] using isConsistentRegretState_zero hx0
    · have hr1_nn : ∀ a : Fin 2, 0 ≤ r₀ 1 a := fun a ↦ by fin_cases a <;> norm_num [r₀]
      have hr1_sum : ∑ a : Fin 2, r₀ 1 a = 1 := by
        rw [Fin.sum_univ_two]; norm_num [r₀]
      have hx1_eq : x₀ 1 = (∑ a, r₀ 1 a)⁻¹ • r₀ 1 := by
        funext a
        rw [hr1_sum, Pi.smul_apply, smul_eq_mul]
        fin_cases a <;> norm_num [r₀, x₀]
      have hx1_mix : IsMixedStrategy (x₀ 1) := by
        rw [isMixedStrategy_iff]
        refine ⟨fun a ↦ by fin_cases a <;> norm_num [x₀], ?_⟩
        rw [Fin.sum_univ_two]; norm_num [x₀]
      exact isConsistentRegretState_iff.2 ⟨hr1_nn, hx1_mix, fun _ ↦ hx1_eq⟩
  have hrange : 1 ≤ productRange f := by
    have hcont : ContinuousOn f (productSimplex S) :=
      fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
    let pTop : ProductSpace S := mkProductSpace (S := S) (fun _ ↦ ![1, 0])
    let pBot : ProductSpace S := mkProductSpace (S := S) (fun _ ↦ ![0, 1])
    have hpTop : pTop ∈ productSimplex S := mem_productSimplex_iff.2 fun i ↦ by
      rw [blockOfProduct_mkProductSpace, isMixedStrategy_iff]
      refine ⟨fun a ↦ by fin_cases a <;> norm_num, ?_⟩
      rw [Fin.sum_univ_two]; norm_num
    have hpBot : pBot ∈ productSimplex S := mem_productSimplex_iff.2 fun i ↦ by
      rw [blockOfProduct_mkProductSpace, isMixedStrategy_iff]
      refine ⟨fun a ↦ by fin_cases a <;> norm_num, ?_⟩
      rw [Fin.sum_univ_two]; norm_num
    have hsub := sub_le_productRange hcont hpBot hpTop
    have hfTop : f pTop = 1 := by
      simp [f, witnessBilinObj, pTop, blockOfProduct_mkProductSpace]
    have hfBot : f pBot = 0 := by
      simp [f, witnessBilinObj, pBot, blockOfProduct_mkProductSpace]
    linarith
  have hthm := cyclic_product_simplex_optimization hdiff hlip hG hcons
  refine ⟨f, L, G, r₀, x₀, by norm_num [L], by norm_num [G], hrange, hcons,
    ⟨by simp [r₀], fun h0 ↦ by have h := congrFun h0 0; norm_num [r₀] at h⟩,
    hdiff, hlip, hG, hthm.2.2.2.2⟩

/-! ### Witness 4: Theorems 6, 7, 8, Phased Lazy (`eq:phased`), and Theorem 9 -/

/-- Exact potential `Φ(s) = 1_{s_0 = s_1}` of the 2-player 2×2 coordination game. -/
def coordinationPotential (s : ∀ _ : Fin 2, Fin 2) : ℝ :=
  if s 0 = s 1 then 1 else 0

/-- The 2-player 2×2 coordination payoff game `G.payoff i s = coordinationPotential s`. -/
def coordinationGame : PayoffGame (Fin 2) (fun _ ↦ Fin 2) :=
  ⟨fun _ s ↦ coordinationPotential s⟩

/-- Non-degenerate intended-domain witness for Theorems 6, 7, 8, phased lazy RM+ (`eq:phased`),
and Theorem 9 on the 2-player 2×2 coordination game starting from the non-equilibrium profile
`x₀ = (e_0, e_1)` (`Δ_Φ = 1 > 0`, `nashGap G x₀ = 1 > 0`). -/
theorem witness_potential_games_theorems6_to_9 :
    ∃ (G : PayoffGame (Fin 2) (fun _ ↦ Fin 2)) (Φ : (∀ _ : Fin 2, Fin 2) → ℝ)
      (r₀ x₀ : ∀ _ : Fin 2, Fin 2 → ℝ),
      IsExactPotentialGame G Φ ∧
      potentialRange Φ = 1 ∧
      (∀ i s (a b : Fin 2),
        |G.payoff i (Function.update s i a) - G.payoff i (Function.update s i b)| ≤ 1) ∧
      (∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) ∧
      0 < nashGap G x₀ ∧
      (∀ i T, rmPlusRegret (altRMPlusPlayerUtility G r₀ x₀ i) (r₀ i) (x₀ i) T ≤
        Real.sqrt (Fintype.card (Fin 2) - 1 : ℕ) * potentialRange Φ) ∧
      Tendsto (altRMPlusActivationGap G r₀ x₀) atTop (𝓝 0) ∧
      (∀ ε > 0, ∃ k₀ : ℕ,
        IsEpsNash G ε (lazyRMPlusProfile G ε r₀ x₀ ((k₀ + 1) * 2)) ∧
        ((k₀ + 1 : ℕ) : ℝ) ≤ 1 + potentialMaxL1Bound Φ r₀ * potentialRange Φ / ε ^ 2) ∧
      (∀ k : ℕ,
        IsEpsNash G ((2 : ℝ)⁻¹ ^ k) (phasedLazyIter G r₀ x₀ (k + 1)).2 ∧
        (∑ j ∈ range (k + 1), (phasedLazyNonterminalCycles G r₀ x₀ j : ℝ)) ≤
          4 * potentialMaxL1Bound Φ r₀ * potentialRange Φ / (3 * ((2 : ℝ)⁻¹ ^ k) ^ 2)) ∧
      Tendsto (fun k : ℕ ↦ nashGap G (altRMPlusProfile G r₀ x₀ (k * 2))) atTop (𝓝 0) := by
  let G := coordinationGame
  let Φ := coordinationPotential
  let r₀ : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ↦ 0
  let x₀ : ∀ _ : Fin 2, Fin 2 → ℝ := fun i ↦ if i = 0 then ![1, 0] else ![0, 1]
  have hΦ : IsExactPotentialGame G Φ :=
    isExactPotentialGame_iff.2 fun _ _ _ ↦ rfl
  have hΔ : potentialRange Φ = 1 := by
    rw [potentialRange_eq_sup'_sub_inf']
    let sEq : ∀ _ : Fin 2, Fin 2 := fun _ ↦ 0
    let sNe : ∀ _ : Fin 2, Fin 2 := fun i ↦ i
    have hsup : univ.sup' univ_nonempty Φ = 1 := by
      refine le_antisymm (sup'_le _ _ fun s _ ↦ ?_) ?_
      · dsimp only [Φ, coordinationPotential]
        split_ifs <;> norm_num
      · have h1 : Φ sEq = 1 := by simp [Φ, coordinationPotential, sEq]
        rw [← h1]
        exact le_sup' Φ (mem_univ sEq)
    have hinf : univ.inf' univ_nonempty Φ = 0 := by
      refine le_antisymm ?_ (le_inf' _ _ fun s _ ↦ ?_)
      · have h0 : Φ sNe = 0 := by simp [Φ, coordinationPotential, sNe]
        rw [← h0]
        exact inf'_le Φ (mem_univ sNe)
      · dsimp only [Φ, coordinationPotential]
        split_ifs <;> norm_num
    rw [hsup, hinf, sub_zero]
  have hRange : ∀ i s (a b : Fin 2),
      |G.payoff i (Function.update s i a) - G.payoff i (Function.update s i b)| ≤ 1 := by
    intro i s a b
    dsimp only [G, coordinationGame, coordinationPotential]
    split_ifs <;> norm_num
  have hx₀_mix : ∀ i : Fin 2, IsMixedStrategy (x₀ i) := by
    intro i
    fin_cases i
    · rw [isMixedStrategy_iff]
      refine ⟨fun a ↦ by fin_cases a <;> norm_num [x₀], ?_⟩
      rw [Fin.sum_univ_two]; norm_num [x₀]
    · rw [isMixedStrategy_iff]
      refine ⟨fun a ↦ by fin_cases a <;> norm_num [x₀], ?_⟩
      rw [Fin.sum_univ_two]; norm_num [x₀]
  have hcons : ∀ i : Fin 2, IsConsistentRegretState (r₀ i) (x₀ i) :=
    fun i ↦ isConsistentRegretState_zero (hx₀_mix i)
  have hgap0 : 0 < nashGap G x₀ := by
    have hbr0 : 1 ≤ bestResponseGap G 0 x₀ := by
      rw [bestResponseGap_eq_sSup G 0 hx₀_mix]
      have hbd : BddAbove ((fun y : Fin 2 → ℝ ↦
          expectedPayoff G (Function.update x₀ 0 y) 0 - expectedPayoff G x₀ 0) ''
          { y : Fin 2 → ℝ | IsMixedStrategy y }) := by
        refine ⟨2, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have h1 : expectedPayoff G (Function.update x₀ 0 y) 0 ≤ 1 := by
          rw [expectedPayoff_eq_sum]
          have hmix_upd : ∀ j : Fin 2, IsMixedStrategy (Function.update x₀ 0 y j) := fun j ↦ by
            by_cases hj : j = 0
            · subst hj; simpa using hy
            · rw [Function.update_of_ne hj]; exact hx₀_mix j
          calc ∑ s, productWeight (Function.update x₀ 0 y) s * G.payoff 0 s
              ≤ ∑ s, productWeight (Function.update x₀ 0 y) s * 1 :=
                sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
                  (by
                    dsimp only [G, coordinationGame, coordinationPotential]
                    split_ifs <;> norm_num)
                  (productWeight_nonneg (fun j a ↦ (hmix_upd j).nonneg a) s)
            _ = 1 := by
                rw [← sum_mul, sum_productWeight (fun j ↦ (hmix_upd j).sum_eq_one), one_mul]
        have h0 : 0 ≤ expectedPayoff G x₀ 0 := by
          rw [expectedPayoff_eq_sum]
          refine sum_nonneg fun s _ ↦ mul_nonneg
            (productWeight_nonneg (fun j a ↦ (hx₀_mix j).nonneg a) s) ?_
          dsimp only [G, coordinationGame, coordinationPotential]
          split_ifs <;> norm_num
        linarith
      let y1 : Fin 2 → ℝ := ![0, 1]
      have hy1 : IsMixedStrategy y1 := by
        rw [isMixedStrategy_iff]
        refine ⟨fun a ↦ by fin_cases a <;> norm_num [y1], ?_⟩
        rw [Fin.sum_univ_two]; norm_num [y1]
      have hval : expectedPayoff G (Function.update x₀ 0 y1) 0 - expectedPayoff G x₀ 0 = 1 := by
        have hA : expectedPayoff G (Function.update x₀ 0 y1) 0 = 1 := by
          rw [expectedPayoff_eq_sum]
          have hpair : ∀ s : ∀ _ : Fin 2, Fin 2,
              productWeight (Function.update x₀ 0 y1) s * G.payoff 0 s =
              if s = (fun _ ↦ 1) then 1 else 0 := fun s ↦ by
            rw [productWeight_def, Fin.prod_univ_two]
            have h0 : s 0 = 0 ∨ s 0 = 1 := by generalize s 0 = a; fin_cases a <;> simp
            have h1 : s 1 = 0 ∨ s 1 = 1 := by generalize s 1 = a; fin_cases a <;> simp
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
            · have hne : s ≠ fun _ ↦ 1 := fun heq ↦ by
                have := congrFun heq 0; omega
              simp [h0, h1, hne, y1, x₀]
            · have hne : s ≠ fun _ ↦ 1 := fun heq ↦ by
                have := congrFun heq 0; omega
              simp [h0, h1, hne, y1, x₀]
            · have hne : s ≠ fun _ ↦ 1 := fun heq ↦ by
                have := congrFun heq 1; omega
              simp [h0, h1, hne, y1, x₀]
            · have heq : s = fun _ ↦ 1 := funext fun j ↦ by fin_cases j <;> assumption
              simp [heq, y1, x₀, G, coordinationGame, coordinationPotential]
          simp_rw [hpair, sum_ite_eq', mem_univ, ite_true]
        have hB : expectedPayoff G x₀ 0 = 0 := by
          rw [expectedPayoff_eq_sum]
          refine sum_eq_zero fun s _ ↦ ?_
          rw [productWeight_def, Fin.prod_univ_two]
          have h0 : s 0 = 0 ∨ s 0 = 1 := by generalize s 0 = a; fin_cases a <;> simp
          have h1 : s 1 = 0 ∨ s 1 = 1 := by generalize s 1 = a; fin_cases a <;> simp
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
            simp [h0, h1, x₀, G, coordinationGame, coordinationPotential]
        linarith
      exact le_csSup hbd ⟨y1, hy1, hval⟩
    have hle : bestResponseGap G 0 x₀ ≤ nashGap G x₀ := (nashGap_le_iff.1 le_rfl) 0
    linarith
  have hthm7 := potential_game_summable_activation_gaps hΦ hcons
  have hthm9 := potential_game_ordinary_cyclic_nash hΦ hRange hcons
  refine ⟨G, Φ, r₀, x₀, hΦ, hΔ, hRange, hcons, hgap0,
    fun i T ↦ potential_game_zero_init_regret hΦ hx₀_mix i T,
    hthm7.2.2.2.2,
    fun ε hε ↦ ?_,
    fun k ↦ potential_game_phased_lazy_nash hΦ hcons k,
    hthm9.2⟩
  obtain ⟨k₀, -, -, hnash, hbound, -⟩ := potential_game_lazy_nash hΦ hε hcons
  exact ⟨k₀, hnash, hbound⟩

end Papers.arxiv_2608_17417
