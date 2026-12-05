module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "A Second-Order Dynamical
   System for Solving Generalized Inverse Mixed Variational Inequality problems",
   arXiv:2601.16043, https://arxiv.org/abs/2601.16043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2601_16043.PrelimAndFProj

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Existence and Uniqueness of GIMVIP Solutions and Strong Global Trajectories

Formalization of Section 3 (`sec.existence`) of Nam Van Tran, *"A Second-Order Dynamical System
for Solving Generalized Inverse Mixed Variational Inequality problems"* (`arXiv:2601.16043`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Unique solvability of the generalized inverse mixed variational inequality problem `\eqref{pt10}`
  under coupled strong monotonicity and a contraction condition
  (`existsUnique_isGIMVIPSol_of_contraction`).
- First-order product-space reformulation `secondOrderRHS` on `WithLp 2 (H × H)` and
  $L^1$-Carathéodory-Lipschitz regularity on compact intervals `[0, c]`
  (`isCaratheodoryLipschitzOn_secondOrderRHS`).
- Definition of strong global solutions (`IsStrongGlobalSol`) to the second-order dynamical system
  `\eqref{pt12}` and global existence and uniqueness (`existsUnique_isStrongGlobalSol`).

## Source correspondence & formalization notes

- Section 3 (`sec.existence`): Theorem 3.1, Definition 3.2, and
  Theorem 3.3.
- Formalization notes: Theorem 3.1 and Theorem 3.3 implicitly assume the standing Section 2
  hypotheses that `K` is nonempty, closed, and convex, `f` is proper, convex, and lower
  semicontinuous on `K`, and `0 < γ`; Theorem 3.3 writes `v₀` in `\eqref{pt15}` for the initial
  velocity `w₁` of `\eqref{pt12}`.
-/

public section

namespace Papers.arxiv_2601_16043

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

section UniqueGIMVIP

/-- Unique existence of a solution to the GIMVIP `\eqref{pt10}` under coupled strong monotonicity
of `(T, g)`, strong monotonicity of `g`, Lipschitz continuity of `T` and `g`, and the contraction
bound `√(η^2 + β^2 - 2α) + √(1 - 2ζ + β^2) < 1`. -/
theorem existsUnique_isGIMVIPSol_of_contraction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K) {T g : H → H}
    {f : H → EReal} (hf : IsProperConvexLscOn K f) {η β ζ α : ℝ}
    (hT_lip : IsLipschitzOn Set.univ η T) (hg_lip : IsLipschitzOn Set.univ β g)
    (hg_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ ζ g)
    (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (hα_lt : α < (β ^ 2 + η ^ 2) / 2) (hζ_lt : ζ < (1 + β ^ 2) / 2)
    (hcontr : Real.sqrt (η ^ 2 + β ^ 2 - 2 * α) + Real.sqrt (1 - 2 * ζ + β ^ 2) < 1) :
    ∃! w : H, IsGIMVIPSol K T g f w := by
  by_cases hsub : Subsingleton H
  · obtain ⟨w₀, _⟩ := hf.nonempty
    refine ⟨w₀, ?_, fun w _ ↦ Subsingleton.elim w w₀⟩
    dsimp only
    rw [isGIMVIPSol_iff]
    refine ⟨by rwa [Subsingleton.elim (T w₀) w₀], ?_, fun y _ ↦ ?_⟩
    · obtain ⟨v₀, hv₀, hfv₀⟩ := hf.exists_ne_top
      rwa [Subsingleton.elim (T w₀) v₀]
    · rw [Subsingleton.elim y (T w₀), sub_self, inner_zero_right, EReal.coe_zero, zero_add]
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨w₀, v₀, hwv⟩ := exists_pair_ne H
  have hpos : 0 < ‖w₀ - v₀‖ := norm_sub_pos_iff.mpr hwv
  have hsq_pos : 0 < ‖w₀ - v₀‖ ^ 2 := sq_pos_of_pos hpos
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left
    ((norm_nonneg (T w₀ - T v₀)).trans (hT_lip w₀ (Set.mem_univ w₀) v₀ (Set.mem_univ v₀))) hpos
  have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left
    ((norm_nonneg (g w₀ - g v₀)).trans (hg_lip w₀ (Set.mem_univ w₀) v₀ (Set.mem_univ v₀))) hpos
  set q₁ : ℝ := Real.sqrt (η ^ 2 + β ^ 2 - 2 * α)
  set q₂ : ℝ := Real.sqrt (1 - 2 * ζ + β ^ 2)
  have hq₁_nn : 0 ≤ q₁ := Real.sqrt_nonneg _
  have hq₂_nn : 0 ≤ q₂ := Real.sqrt_nonneg _
  have hq₁_sq : q₁ ^ 2 = η ^ 2 + β ^ 2 - 2 * α := Real.sq_sqrt (by linarith)
  have hq₂_sq : q₂ ^ 2 = 1 - 2 * ζ + β ^ 2 := Real.sq_sqrt (by linarith)
  have hid_g : ∀ w v : H, ‖(w - v) - (g w - g v)‖ ≤ q₂ * ‖w - v‖ := by
    intro w v
    have hexp : ‖(w - v) - (g w - g v)‖ ^ 2 =
        ‖w - v‖ ^ 2 - 2 * ⟪g w - g v, w - v⟫_ℝ + ‖g w - g v‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hg_sq : ‖g w - g v‖ ^ 2 ≤ β ^ 2 * ‖w - v‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hg_lip w (Set.mem_univ w) v (Set.mem_univ v)) 2
    have hsm := hg_sm w (Set.mem_univ w) v (Set.mem_univ v)
    have hsq : ‖(w - v) - (g w - g v)‖ ^ 2 ≤ (q₂ * ‖w - v‖) ^ 2 := by
      rw [mul_pow, hq₂_sq]; linarith
    nlinarith [norm_nonneg ((w - v) - (g w - g v)), mul_nonneg hq₂_nn (norm_nonneg (w - v))]
  have hTg_diff : ∀ w v : H, ‖(T w - T v) - (g w - g v)‖ ≤ q₁ * ‖w - v‖ := by
    intro w v
    have hexp : ‖(T w - T v) - (g w - g v)‖ ^ 2 =
        ‖T w - T v‖ ^ 2 - 2 * ⟪T w - T v, g w - g v⟫_ℝ + ‖g w - g v‖ ^ 2 := norm_sub_sq_real _ _
    have hT_sq : ‖T w - T v‖ ^ 2 ≤ η ^ 2 * ‖w - v‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hT_lip w (Set.mem_univ w) v (Set.mem_univ v)) 2
    have hg_sq : ‖g w - g v‖ ^ 2 ≤ β ^ 2 * ‖w - v‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hg_lip w (Set.mem_univ w) v (Set.mem_univ v)) 2
    have hpair := hTg w (Set.mem_univ w) v (Set.mem_univ v)
    have hsq : ‖(T w - T v) - (g w - g v)‖ ^ 2 ≤ (q₁ * ‖w - v‖) ^ 2 := by
      rw [mul_pow, hq₁_sq]; linarith
    nlinarith [norm_nonneg ((T w - T v) - (g w - g v)), mul_nonneg hq₁_nn (norm_nonneg (w - v))]
  set mT : ℝ := 1 - (q₁ + q₂)
  have hmT : 0 < mT := by dsimp only [mT]; linarith
  have hTsm : IsStronglyMonotoneOperator mT T := by
    rw [isStronglyMonotoneOperator_iff]; intro w v
    have htri : ‖(w - v) - (T w - T v)‖ ≤ (q₁ + q₂) * ‖w - v‖ := by
      have heq : (w - v) - (T w - T v) =
          ((w - v) - (g w - g v)) - ((T w - T v) - (g w - g v)) := by abel
      calc ‖(w - v) - (T w - T v)‖
          ≤ ‖(w - v) - (g w - g v)‖ + ‖(T w - T v) - (g w - g v)‖ := heq ▸ norm_sub_le _ _
        _ ≤ q₂ * ‖w - v‖ + q₁ * ‖w - v‖ := add_le_add (hid_g w v) (hTg_diff w v)
        _ = (q₁ + q₂) * ‖w - v‖ := by ring
    have heq_sub : T w - T v = (w - v) - ((w - v) - (T w - T v)) := by abel
    have hsplit : ⟪T w - T v, w - v⟫_ℝ = ‖w - v‖ ^ 2 - ⟪(w - v) - (T w - T v), w - v⟫_ℝ := by
      conv_lhs => rw [heq_sub]
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hcs : ⟪(w - v) - (T w - T v), w - v⟫_ℝ ≤ (q₁ + q₂) * ‖w - v‖ ^ 2 := by
      calc ⟪(w - v) - (T w - T v), w - v⟫_ℝ
          ≤ ‖(w - v) - (T w - T v)‖ * ‖w - v‖ := real_inner_le_norm _ _
        _ ≤ ((q₁ + q₂) * ‖w - v‖) * ‖w - v‖ :=
            mul_le_mul_of_nonneg_right htri (norm_nonneg _)
        _ = (q₁ + q₂) * ‖w - v‖ ^ 2 := by ring
    rw [hsplit]; dsimp only [mT]; linarith
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle
    have h1β : 1 - β ≤ q₂ := by
      have hsub1 : (1 - β) * ‖w₀ - v₀‖ ≤ q₂ * ‖w₀ - v₀‖ := by
        calc (1 - β) * ‖w₀ - v₀‖ = ‖w₀ - v₀‖ - β * ‖w₀ - v₀‖ := by ring
          _ ≤ ‖w₀ - v₀‖ - ‖g w₀ - g v₀‖ := by
              linarith [hg_lip w₀ (Set.mem_univ w₀) v₀ (Set.mem_univ v₀)]
          _ ≤ ‖(w₀ - v₀) - (g w₀ - g v₀)‖ := norm_sub_norm_le _ _
          _ ≤ q₂ * ‖w₀ - v₀‖ := hid_g w₀ v₀
      exact le_of_mul_le_mul_right hsub1 hpos
    have hβ_le : β ≤ q₁ := by nlinarith [sq_nonneg η]
    linarith
  have hη_pos : 0 < η := by
    have h1 := (hTg w₀ (Set.mem_univ w₀) v₀ (Set.mem_univ v₀)).trans (real_inner_le_norm _ _)
    have h2 := mul_le_mul (hT_lip w₀ (Set.mem_univ w₀) v₀ (Set.mem_univ v₀))
      (hg_lip w₀ (Set.mem_univ w₀) v₀ (Set.mem_univ v₀)) (norm_nonneg _) (mul_nonneg hη hpos.le)
    have hα_le : α ≤ η * β := le_of_mul_le_mul_right (h1.trans (by nlinarith)) hsq_pos
    by_contra hle; push Not at hle
    have hη0 : η = 0 := le_antisymm hle hη
    rw [hη0, zero_mul] at hα_le; linarith
  have hT_lw : LipschitzWith η.toNNReal T := (isLipschitzOn_univ_iff_lipschitzWith hη).mp hT_lip
  let eT : H ≃ H := hTsm.toEquiv hmT hT_lw
  let F : H → H := fun u ↦ g (eT.symm u)
  set LF : ℝ := β * mT⁻¹
  have hLF_nn : 0 ≤ LF := by positivity
  have hF_lip : ∀ u v : H, ‖F u - F v‖ ≤ LF * ‖u - v‖ := by
    intro u v
    calc ‖g (eT.symm u) - g (eT.symm v)‖
        ≤ β * ‖eT.symm u - eT.symm v‖ := hg_lip _ (Set.mem_univ _) _ (Set.mem_univ _)
      _ ≤ β * (mT⁻¹ * ‖u - v‖) := mul_le_mul_of_nonneg_left
          (hTsm.norm_toEquiv_symm_sub_le hmT hT_lw u v) hβ
      _ = LF * ‖u - v‖ := by dsimp only [LF]; ring
  set MF : ℝ := α / η ^ 2
  have hMF_pos : 0 < MF := div_pos hα_pos (sq_pos_of_pos hη_pos)
  have hF_sm : IsStronglyMonotoneOperator MF F := by
    rw [isStronglyMonotoneOperator_iff]; intro u v
    set w := eT.symm u; set z := eT.symm v
    have hTw : T w = u := hTsm.apply_toEquiv_symm hmT hT_lw u
    have hTz : T z = v := hTsm.apply_toEquiv_symm hmT hT_lw v
    have huv_sq : ‖u - v‖ ^ 2 ≤ η ^ 2 * ‖w - z‖ ^ 2 := by
      rw [← hTw, ← hTz]
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hT_lip w (Set.mem_univ w) z (Set.mem_univ z)) 2
    have hdiv : ‖u - v‖ ^ 2 / η ^ 2 ≤ ‖w - z‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hη_pos)).mpr (by linarith)
    have hpair := hTg w (Set.mem_univ w) z (Set.mem_univ z)
    rw [hTw, hTz] at hpair
    calc MF * ‖u - v‖ ^ 2 = α * (‖u - v‖ ^ 2 / η ^ 2) := by dsimp only [MF]; ring
      _ ≤ α * ‖w - z‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hα_pos.le
      _ ≤ ⟪F u - F v, u - v⟫_ℝ := by rw [real_inner_comm]; exact hpair
  set τ : ℝ := MF / (LF ^ 2 + 1)
  have hden : 0 < LF ^ 2 + 1 := by positivity
  have hτ_pos : 0 < τ := div_pos hMF_pos hden
  have hτL : τ * LF ^ 2 < 2 * MF := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [sq_nonneg LF]
  have hcontr_step := hF_sm.contractingWith_sub_smul_sub hF_lip hτ_pos hτL 0
  have hP_lip := lipschitzWith_one_genFProj hKcl hf hτ_pos
  let Θ : H → H := fun u ↦ genFProj K f τ (u - τ • F u)
  have hΘ_contr : ContractingWith
      (1 * Real.toNNReal (Real.sqrt (1 - 2 * τ * MF + τ ^ 2 * LF ^ 2))) Θ := by
    refine ⟨?_, ?_⟩
    · simpa only [one_mul] using hcontr_step.1
    · change LipschitzWith (1 * Real.toNNReal (Real.sqrt (1 - 2 * τ * MF + τ ^ 2 * LF ^ 2)))
        (genFProj K f τ ∘ fun x ↦ x - τ • F x)
      simpa only [sub_zero] using hP_lip.comp hcontr_step.2
  let u_star : H := hΘ_contr.fixedPoint Θ
  have hu_fix : Θ u_star = u_star := hΘ_contr.fixedPoint_isFixedPt
  refine ⟨eT.symm u_star, ?_, fun w hw ↦ ?_⟩
  · dsimp only
    rw [← isGIMVIPSol_iff_fixedPt_genFProj hKcl hf hτ_pos]
    have hTe : T (eT.symm u_star) = u_star := hTsm.apply_toEquiv_symm hmT hT_lw u_star
    have hfix_star : genFProj K f τ (u_star - τ • F u_star) = u_star := hu_fix
    rw [hTe]; exact hfix_star.symm
  · dsimp only at hw ⊢
    have hfix_w : Function.IsFixedPt Θ (T w) := by
      have hw_fp := (isGIMVIPSol_iff_fixedPt_genFProj hKcl hf hτ_pos).mpr hw
      have hw_symm : eT.symm (T w) = w := by
        rw [← hTsm.toEquiv_apply hmT hT_lw w]; exact eT.symm_apply_apply w
      change genFProj K f τ (T w - τ • g (eT.symm (T w))) = T w
      rw [hw_symm]; exact hw_fp.symm
    have hTu : T w = u_star := hΘ_contr.fixedPoint_unique hfix_w
    rw [← eT.symm_apply_apply w, hTsm.toEquiv_apply hmT hT_lw w, hTu]

end UniqueGIMVIP

section SecondOrderODE

/-- First-order product-space vector field on `WithLp 2 (H × H)` corresponding to `\eqref{pt12}`.
-/
@[expose] noncomputable def secondOrderRHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Set H) (T g : H → H) (f : H → EReal) (γ : ℝ) (κ ρ : ℝ → ℝ)
    (t : ℝ) (ξ : WithLp 2 (H × H)) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (ξ.ofLp.2, -(κ t) • ξ.ofLp.2 - (ρ t) • residualOpA K T g f γ ξ.ofLp.1)

/-- Definitional unfolding of `secondOrderRHS`. -/
theorem secondOrderRHS_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (T g : H → H) (f : H → EReal) (γ : ℝ) (κ ρ : ℝ → ℝ) (t : ℝ)
    (ξ : WithLp 2 (H × H)) :
    secondOrderRHS K T g f γ κ ρ t ξ =
      WithLp.toLp 2 (ξ.ofLp.2, -(κ t) • ξ.ofLp.2 - (ρ t) • residualOpA K T g f γ ξ.ofLp.1) := rfl

/-- Evaluation of `secondOrderRHS` on `WithLp.toLp 2 (x, y)`. -/
@[simp]
theorem secondOrderRHS_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (T g : H → H) (f : H → EReal) (γ : ℝ) (κ ρ : ℝ → ℝ) (t : ℝ) (x y : H) :
    secondOrderRHS K T g f γ κ ρ t (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (y, -(κ t) • y - (ρ t) • residualOpA K T g f γ x) := rfl

/-- $L^1$-Carathéodory-Lipschitz regularity of `secondOrderRHS` on `[0, c]` (`0 < c`). -/
theorem isCaratheodoryLipschitzOn_secondOrderRHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {η β γ : ℝ} (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hT_lip : IsLipschitzOn Set.univ η T)
    (hg_lip : IsLipschitzOn Set.univ β g) {κ ρ : ℝ → ℝ} (hκ : IsLocallyIntegrableNonneg κ)
    (hρ : IsLocallyIntegrableNonneg ρ) {c : ℝ} (hc : 0 < c) :
    ODE.IsCaratheodoryLipschitzOn (secondOrderRHS K T g f γ κ ρ) 0 c
      (fun t ↦ 1 + Real.sqrt 2 * κ t + (2 * η + γ * β) * Real.sqrt 2 * ρ t) := by
  let τ : ℝ := 2 * η + γ * β
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  let k : ℝ → ℝ := fun t ↦ 1 + Real.sqrt 2 * κ t + τ * Real.sqrt 2 * ρ t
  have hk_nn : ∀ t ≥ 0, 0 ≤ k t := fun t ht ↦ by
    have := hκ.nonneg ht; have := hρ.nonneg ht; dsimp only [k]; positivity
  have hk_int : IntegrableOn k (Set.Icc 0 c) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((hκ.integrableOn hc).const_mul (Real.sqrt 2))).add
      ((hρ.integrableOn hc).const_mul (τ * Real.sqrt 2))
  refine ⟨hc.le, hk_int, ?_, fun ξ ↦ ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hk_nn t ht.1
  · have hmeas_eq : (fun t ↦ secondOrderRHS K T g f γ κ ρ t ξ) =
        fun t ↦ WithLp.toLp 2 (ξ.ofLp.2, (0 : H)) +
          ((-(κ t)) • WithLp.toLp 2 ((0 : H), ξ.ofLp.2) +
            (-(ρ t)) • WithLp.toLp 2 ((0 : H), residualOpA K T g f γ ξ.ofLp.1)) := by
      ext t : 1
      apply WithLp.ofLp_injective 2
      ext <;> simp [secondOrderRHS_def, sub_eq_add_neg]
    rw [hmeas_eq]
    refine aestronglyMeasurable_const.add (AEStronglyMeasurable.add ?_ ?_)
    · exact ((hκ.integrableOn hc).aestronglyMeasurable.neg).smul_const _
    · exact ((hρ.integrableOn hc).aestronglyMeasurable.neg).smul_const _
  · have h0_eq : (fun t ↦ secondOrderRHS K T g f γ κ ρ t 0) =
        fun t ↦ (-(ρ t)) • WithLp.toLp 2 ((0 : H), residualOpA K T g f γ 0) := by
      ext t : 1
      apply WithLp.ofLp_injective 2
      ext <;> simp [secondOrderRHS_def]
    rw [h0_eq]
    exact ((hρ.integrableOn hc).neg).smul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ξ ξ'
    rcases ξ with ⟨x, y⟩; rcases ξ' with ⟨x', y'⟩
    simp only [secondOrderRHS_apply]
    have hdiff : WithLp.toLp 2 (y, -(κ t) • y - (ρ t) • residualOpA K T g f γ x) -
        WithLp.toLp 2 (y', -(κ t) • y' - (ρ t) • residualOpA K T g f γ x') =
        WithLp.toLp 2 (y - y',
          (-(κ t)) • (y - y') - (ρ t) • (residualOpA K T g f γ x - residualOpA K T g f γ x')) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [smul_sub]; abel
    have hA_lip := norm_residualOpA_sub_le hKcl hf hγ hT_lip hg_lip x x'
    have hκt : 0 ≤ κ t := hκ.nonneg ht.1
    have hρt : 0 ≤ ρ t := hρ.nonneg ht.1
    have hb_norm : ‖(-(κ t)) • (y - y') -
        (ρ t) • (residualOpA K T g f γ x - residualOpA K T g f γ x')‖ ≤
        κ t * ‖y - y'‖ + τ * ρ t * ‖x - x'‖ := by
      calc ‖(-(κ t)) • (y - y') -
            (ρ t) • (residualOpA K T g f γ x - residualOpA K T g f γ x')‖
          ≤ ‖(-(κ t)) • (y - y')‖ +
              ‖(ρ t) • (residualOpA K T g f γ x - residualOpA K T g f γ x')‖ := norm_sub_le _ _
        _ = κ t * ‖y - y'‖ + ρ t * ‖residualOpA K T g f γ x - residualOpA K T g f γ x'‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hκt,
                Real.norm_of_nonneg hρt]
        _ ≤ κ t * ‖y - y'‖ + ρ t * (τ * ‖x - x'‖) := by gcongr
        _ = κ t * ‖y - y'‖ + τ * ρ t * ‖x - x'‖ := by ring
    have hb_sq : ‖(-(κ t)) • (y - y') -
        (ρ t) • (residualOpA K T g f γ x - residualOpA K T g f γ x')‖ ^ 2 ≤
        2 * (κ t) ^ 2 * ‖y - y'‖ ^ 2 + 2 * τ ^ 2 * (ρ t) ^ 2 * ‖x - x'‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hb_norm 2
      have h2 : (κ t * ‖y - y'‖ + τ * ρ t * ‖x - x'‖) ^ 2 ≤
          2 * (κ t) ^ 2 * ‖y - y'‖ ^ 2 + 2 * τ ^ 2 * (ρ t) ^ 2 * ‖x - x'‖ ^ 2 := by
        nlinarith [sq_nonneg (κ t * ‖y - y'‖ - τ * ρ t * ‖x - x'‖)]
      exact h1.trans h2
    have hξ_diff : WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x', y') =
        WithLp.toLp 2 (x - x', y - y') := rfl
    have hsq_all : ‖WithLp.toLp 2 (y - y',
        (-(κ t)) • (y - y') - (ρ t) • (residualOpA K T g f γ x - residualOpA K T g f γ x'))‖ ^ 2 ≤
        (k t * ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x', y')‖) ^ 2 := by
      have hn1 := prodL2Norm_sq (y - y')
        ((-(κ t)) • (y - y') - (ρ t) • (residualOpA K T g f γ x - residualOpA K T g f γ x'))
      rw [hξ_diff, hn1, mul_pow, prodL2Norm_sq]
      have hk_sq : (1 + 2 * (κ t) ^ 2 + 2 * τ ^ 2 * (ρ t) ^ 2) ≤ (k t) ^ 2 := by
        dsimp only [k]
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hexp_k : (1 + Real.sqrt 2 * κ t + τ * Real.sqrt 2 * ρ t) ^ 2 =
            1 + Real.sqrt 2 ^ 2 * κ t ^ 2 + Real.sqrt 2 ^ 2 * τ ^ 2 * ρ t ^ 2 +
              2 * Real.sqrt 2 * κ t + 2 * τ * Real.sqrt 2 * ρ t +
              2 * Real.sqrt 2 ^ 2 * τ * κ t * ρ t := by ring
        rw [hexp_k, hs2]
        have hrem : 0 ≤ 2 * Real.sqrt 2 * κ t + 2 * τ * Real.sqrt 2 * ρ t +
            2 * 2 * τ * κ t * ρ t := by positivity
        linarith
      have hsum : ‖y - y'‖ ^ 2 +
          ‖(-(κ t)) • (y - y') -
            (ρ t) • (residualOpA K T g f γ x - residualOpA K T g f γ x')‖ ^ 2 ≤
          (1 + 2 * (κ t) ^ 2 + 2 * τ ^ 2 * (ρ t) ^ 2) * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
        nlinarith [sq_nonneg (κ t), sq_nonneg (τ * ρ t), sq_nonneg ‖x - x'‖, sq_nonneg ‖y - y'‖]
      exact hsum.trans (mul_le_mul_of_nonneg_right hk_sq (by positivity))
    rw [hdiff]
    nlinarith [norm_nonneg (WithLp.toLp 2 (y - y',
      (-(κ t)) • (y - y') - (ρ t) • (residualOpA K T g f γ x - residualOpA K T g f γ x'))),
      mul_nonneg (hk_nn t ht.1) (norm_nonneg (WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x', y')))]

/-- Strong global solution `(w, v)` (with `v = \dot{w}` on `[0, ∞)`) to the second-order
dynamical system `\eqref{pt12}` with initial data `(w₀, w₁)`. -/
@[expose] def IsStrongGlobalSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (T g : H → H) (f : H → EReal) (γ : ℝ) (κ ρ : ℝ → ℝ) (w₀ w₁ : H)
    (w v : ℝ → H) : Prop :=
  w 0 = w₀ ∧ v 0 = w₁ ∧
  (∀ c > 0, AbsolutelyContinuousOnInterval w 0 c) ∧
  (∀ c > 0, AbsolutelyContinuousOnInterval v 0 c) ∧
  (∀ t ≥ 0, HasDerivWithinAt w (v t) (Set.Ici 0) t) ∧
  (∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c),
    HasDerivAt v (-(κ t) • v t - (ρ t) • residualOpA K T g f γ (w t)) t)

/-- Definitional unfolding of `IsStrongGlobalSol`. -/
theorem isStrongGlobalSol_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (T g : H → H) (f : H → EReal) (γ : ℝ) (κ ρ : ℝ → ℝ) (w₀ w₁ : H)
    (w v : ℝ → H) :
    IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w v =
      (w 0 = w₀ ∧ v 0 = w₁ ∧
        (∀ c > 0, AbsolutelyContinuousOnInterval w 0 c) ∧
        (∀ c > 0, AbsolutelyContinuousOnInterval v 0 c) ∧
        (∀ t ≥ 0, HasDerivWithinAt w (v t) (Set.Ici 0) t) ∧
        (∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c),
          HasDerivAt v (-(κ t) • v t - (ρ t) • residualOpA K T g f γ (w t)) t)) := rfl

/-- Equivalence characterizing `IsStrongGlobalSol`. -/
@[simp, grind =]
theorem isStrongGlobalSol_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {T g : H → H} {f : H → EReal} {γ : ℝ} {κ ρ : ℝ → ℝ} {w₀ w₁ : H}
    {w v : ℝ → H} :
    IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w v ↔
      w 0 = w₀ ∧ v 0 = w₁ ∧
      (∀ c > 0, AbsolutelyContinuousOnInterval w 0 c) ∧
      (∀ c > 0, AbsolutelyContinuousOnInterval v 0 c) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (v t) (Set.Ici 0) t) ∧
      (∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c),
        HasDerivAt v (-(κ t) • v t - (ρ t) • residualOpA K T g f γ (w t)) t) := Iff.rfl

/-- A strong global solution satisfies the second-order ODE almost everywhere on `[0, ∞)`. -/
theorem IsStrongGlobalSol.ae_hasDerivAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {T g : H → H} {f : H → EReal} {γ : ℝ} {κ ρ : ℝ → ℝ} {w₀ w₁ : H} {w v : ℝ → H}
    (hsol : IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w v) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      HasDerivAt v (-(κ t) • v t - (ρ t) • residualOpA K T g f γ (w t)) t := by
  have hunion : Set.Ici (0 : ℝ) = ⋃ n : ℕ, Set.Icc (0 : ℝ) (n + 1 : ℕ) := by
    ext t
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun ht ↦ ?_, fun ⟨_, ht, _⟩ ↦ ht⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, ht, hn.trans (by exact_mod_cast Nat.le_succ n)⟩
  rw [hunion, ae_restrict_iUnion_iff]
  exact fun n ↦ hsol.2.2.2.2.2 (n + 1 : ℕ) (by positivity)

private lemma lipschitzWith_ofLp_fst {H : Type*} [NormedAddCommGroup H] :
    LipschitzWith 1 (fun ξ : WithLp 2 (H × H) ↦ ξ.ofLp.1) := by
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hdiff : ξ₁ - ξ₂ = WithLp.toLp 2 (ξ₁.ofLp.1 - ξ₂.ofLp.1, ξ₁.ofLp.2 - ξ₂.ofLp.2) := rfl
  have hsq : ‖ξ₁.ofLp.1 - ξ₂.ofLp.1‖ ^ 2 ≤ ‖ξ₁ - ξ₂‖ ^ 2 := by
    rw [hdiff, prodL2Norm_sq]; linarith [sq_nonneg ‖ξ₁.ofLp.2 - ξ₂.ofLp.2‖]
  nlinarith [norm_nonneg (ξ₁.ofLp.1 - ξ₂.ofLp.1), norm_nonneg (ξ₁ - ξ₂)]

private lemma lipschitzWith_ofLp_snd {H : Type*} [NormedAddCommGroup H] :
    LipschitzWith 1 (fun ξ : WithLp 2 (H × H) ↦ ξ.ofLp.2) := by
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hdiff : ξ₁ - ξ₂ = WithLp.toLp 2 (ξ₁.ofLp.1 - ξ₂.ofLp.1, ξ₁.ofLp.2 - ξ₂.ofLp.2) := rfl
  have hsq : ‖ξ₁.ofLp.2 - ξ₂.ofLp.2‖ ^ 2 ≤ ‖ξ₁ - ξ₂‖ ^ 2 := by
    rw [hdiff, prodL2Norm_sq]; linarith [sq_nonneg ‖ξ₁.ofLp.1 - ξ₂.ofLp.1‖]
  nlinarith [norm_nonneg (ξ₁.ofLp.2 - ξ₂.ofLp.2), norm_nonneg (ξ₁ - ξ₂)]

private lemma lipschitzWith_toLp_pair {H : Type*} [NormedAddCommGroup H] :
    LipschitzWith (Real.toNNReal (Real.sqrt 2)) (fun q : H × H ↦ WithLp.toLp 2 q) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), dist_eq_norm, dist_eq_norm]
  have hdiff : WithLp.toLp 2 q₁ - WithLp.toLp 2 q₂ = WithLp.toLp 2 (q₁.1 - q₂.1, q₁.2 - q₂.2) := rfl
  have hsq : ‖WithLp.toLp 2 q₁ - WithLp.toLp 2 q₂‖ ^ 2 ≤ (Real.sqrt 2 * ‖q₁ - q₂‖) ^ 2 := by
    rw [hdiff, prodL2Norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    have h1 : ‖q₁.1 - q₂.1‖ ≤ ‖q₁ - q₂‖ := norm_fst_le (q₁ - q₂)
    have h2 : ‖q₁.2 - q₂.2‖ ≤ ‖q₁ - q₂‖ := norm_snd_le (q₁ - q₂)
    nlinarith [norm_nonneg (q₁.1 - q₂.1), norm_nonneg (q₁.2 - q₂.2), norm_nonneg (q₁ - q₂)]
  nlinarith [norm_nonneg (WithLp.toLp 2 q₁ - WithLp.toLp 2 q₂),
    mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (q₁ - q₂))]

private lemma hasDerivAt_ofLp_fst {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {z : ℝ → WithLp 2 (H × H)} {ξ' : WithLp 2 (H × H)} {t : ℝ} (hz : HasDerivAt z ξ' t) :
    HasDerivAt (fun s ↦ (z s).ofLp.1) ξ'.ofLp.1 t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hz ⊢
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with h hh
  have hlip := lipschitzWith_ofLp_fst.dist_le_mul (h⁻¹ • (z (t + h) - z t)) ξ'
  rw [NNReal.coe_one, one_mul] at hlip
  exact hlip.trans_lt hh

private lemma hasDerivAt_ofLp_snd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {z : ℝ → WithLp 2 (H × H)} {ξ' : WithLp 2 (H × H)} {t : ℝ} (hz : HasDerivAt z ξ' t) :
    HasDerivAt (fun s ↦ (z s).ofLp.2) ξ'.ofLp.2 t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hz ⊢
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with h hh
  have hlip := lipschitzWith_ofLp_snd.dist_le_mul (h⁻¹ • (z (t + h) - z t)) ξ'
  rw [NNReal.coe_one, one_mul] at hlip
  exact hlip.trans_lt hh

private lemma hasDerivAt_toLp_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w v : ℝ → H} {w' v' : H} {t : ℝ} (hw : HasDerivAt w w' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (w s, v s)) (WithLp.toLp 2 (w', v')) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hw hv ⊢
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hpos : 0 < ε / (Real.sqrt 2 + 1) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hw (ε / (Real.sqrt 2 + 1)) hpos,
    Metric.tendsto_nhds.mp hv (ε / (Real.sqrt 2 + 1)) hpos] with h hhw hhv
  have hlip := lipschitzWith_toLp_pair.dist_le_mul
    (h⁻¹ • ((w (t + h), v (t + h)) - (w t, v t))) (w', v')
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), Prod.dist_eq] at hlip
  have hmax : max (dist (h⁻¹ • (w (t + h) - w t)) w') (dist (h⁻¹ • (v (t + h) - v t)) v') ≤
      ε / (Real.sqrt 2 + 1) := max_le hhw.le hhv.le
  calc dist (h⁻¹ • (WithLp.toLp 2 (w (t + h), v (t + h)) - WithLp.toLp 2 (w t, v t)))
          (WithLp.toLp 2 (w', v'))
      ≤ Real.sqrt 2 * max (dist (h⁻¹ • (w (t + h) - w t)) w')
          (dist (h⁻¹ • (v (t + h) - v t)) v') := hlip
    _ ≤ Real.sqrt 2 * (ε / (Real.sqrt 2 + 1)) :=
        mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg 2)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg 2]

private lemma hasDerivWithinAt_Ici_of_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℝ → H} (hv_cont : ContinuousOn v (Set.Ici 0))
    (w₀ : H) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ w₀ + ∫ r in (0 : ℝ)..s, v r) (v t) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hcont_t : ContinuousWithinAt v (Set.Ici 0) t := hv_cont t ht
  rw [Metric.continuousWithinAt_iff] at hcont_t
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_t (ε / 2) (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ_pos),
    self_mem_nhdsWithin] with s hs_ball hs_Ici
  rw [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff] at hs_Ici
  have hs0 : 0 ≤ s := hs_Ici.1
  have hst : s ≠ t := hs_Ici.2
  rw [Metric.mem_ball, Real.dist_eq] at hs_ball
  set M : ℝ := max s t + 1
  have hM : 0 < M := by dsimp only [M]; linarith [le_max_right s t]
  have hv_int_M : IntervalIntegrable v volume 0 M :=
    (hv_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hM.le
  have hv_0t : IntervalIntegrable v volume 0 t :=
    hv_int_M.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (uIcc_of_le hM.le ▸ ⟨ht, by linarith [le_max_right s t]⟩))
  have hv_ts : IntervalIntegrable v volume t s :=
    hv_int_M.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hM.le ▸ ⟨ht, by linarith [le_max_right s t]⟩)
      (uIcc_of_le hM.le ▸ ⟨hs0, by linarith [le_max_left s t]⟩))
  have hc_ts : IntervalIntegrable (fun _ : ℝ ↦ v t) volume t s := intervalIntegrable_const
  have hadj : (∫ r in (0 : ℝ)..t, v r) + (∫ r in t..s, v r) = ∫ r in (0 : ℝ)..s, v r :=
    intervalIntegral.integral_add_adjacent_intervals hv_0t hv_ts
  have hst_sub : s - t ≠ 0 := sub_ne_zero.mpr hst
  have hslope : slope (fun r : ℝ ↦ w₀ + ∫ u in (0 : ℝ)..r, v u) t s - v t =
      (s - t)⁻¹ • ∫ r in t..s, (v r - v t) := by
    rw [slope_def_module, add_sub_add_left_eq_sub, ← hadj, add_sub_cancel_left,
      intervalIntegral.integral_sub hv_ts hc_ts, intervalIntegral.integral_const,
      smul_sub, smul_smul, inv_mul_cancel₀ hst_sub, one_smul]
  rw [dist_eq_norm, hslope, norm_smul, Real.norm_eq_abs, abs_inv]
  have hint_le : ‖∫ r in t..s, (v r - v t)‖ ≤ (ε / 2) * |s - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    have hr_u : r ∈ Set.uIcc t s := Set.uIoc_subset_uIcc hr
    have hr_nonneg : 0 ≤ r := by
      rcases le_total t s with hle | hle
      · rw [uIcc_of_le hle] at hr_u; exact ht.trans hr_u.1
      · rw [uIcc_comm, uIcc_of_le hle] at hr_u; exact hs0.trans hr_u.1
    have hr_dist : dist r t < δ := by
      rw [Real.dist_eq]
      rcases le_total t s with hle | hle
      · rw [uIcc_of_le hle] at hr_u
        rw [abs_of_nonneg (sub_nonneg.mpr hr_u.1)]
        have hs_abs : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hle)
        linarith [hr_u.2]
      · rw [uIcc_comm, uIcc_of_le hle] at hr_u
        rw [abs_of_nonpos (sub_nonpos.mpr hr_u.2), neg_sub]
        have hs_abs : |s - t| = t - s := by rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        linarith [hr_u.1]
    rw [← dist_eq_norm]; exact (hδ hr_nonneg hr_dist).le
  have habs_pos : 0 < |s - t| := abs_pos.mpr hst_sub
  calc |s - t|⁻¹ * ‖∫ r in t..s, (v r - v t)‖
      ≤ |s - t|⁻¹ * ((ε / 2) * |s - t|) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr habs_pos.le)
    _ = ε / 2 := by field_simp [habs_pos.ne']
    _ < ε := half_lt_self hε

/-- Uniqueness of strong global solutions `(w, v)` on `[0, ∞)` for fixed initial data `(w₀, w₁)`. -/
theorem IsStrongGlobalSol.unique_on_Ici {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {η β γ : ℝ} (hγ : 0 < γ)
    (hT_lip : IsLipschitzOn Set.univ η T) (hg_lip : IsLipschitzOn Set.univ β g)
    {κ ρ : ℝ → ℝ} (hκ : IsLocallyIntegrableNonneg κ) (hρ : IsLocallyIntegrableNonneg ρ)
    {w₀ w₁ : H} {w v w' v' : ℝ → H}
    (hsol : IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w v)
    (hsol' : IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w' v') :
    (∀ t ≥ 0, w' t = w t) ∧ (∀ t ≥ 0, v' t = v t) := by
  by_cases hsub : Subsingleton H
  · exact ⟨fun t _ ↦ Subsingleton.elim (w' t) (w t), fun t _ ↦ Subsingleton.elim (v' t) (v t)⟩
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne H
  have hpos : 0 < ‖x₀ - y₀‖ := norm_sub_pos_iff.mpr hxy
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left
    ((norm_nonneg (T x₀ - T y₀)).trans (hT_lip x₀ (Set.mem_univ x₀) y₀ (Set.mem_univ y₀))) hpos
  have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left
    ((norm_nonneg (g x₀ - g y₀)).trans (hg_lip x₀ (Set.mem_univ x₀) y₀ (Set.mem_univ y₀))) hpos
  let B := secondOrderRHS K T g f γ κ ρ
  let ξ₀ : WithLp 2 (H × H) := WithLp.toLp 2 (w₀, w₁)
  have hB : ∀ c > 0, ODE.IsCaratheodoryLipschitzOn B 0 c
      (fun t ↦ 1 + Real.sqrt 2 * κ t + (2 * η + γ * β) * Real.sqrt 2 * ρ t) :=
    fun c hc ↦ isCaratheodoryLipschitzOn_secondOrderRHS hKcl hf hη hβ hγ hT_lip hg_lip hκ hρ hc
  have hEqFwd : ∀ (u₁ u₂ : ℝ → H), IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ u₁ u₂ →
      ∀ (c : ℝ) (hc : 0 < c), EqOn (fun t ↦ WithLp.toLp 2 (u₁ t, u₂ t)) ((hB c hc).forwardSol ξ₀)
        (Set.Icc 0 c) := by
    intro u₁ u₂ hu c hc
    let zu : ℝ → WithLp 2 (H × H) := fun t ↦ WithLp.toLp 2 (u₁ t, u₂ t)
    have hzu_ac : AbsolutelyContinuousOnInterval zu 0 c :=
      lipschitzWith_toLp_pair.comp_absolutelyContinuousOnInterval
        ((hu.2.2.1 c hc).prodMk (hu.2.2.2.1 c hc))
    have hzu_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), HasDerivAt zu (B t (zu t)) t := by
      have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hu.2.2.2.2.2 c hc, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hne0] with t hdv ht ht0
      have hwu_t : HasDerivAt u₁ (u₂ t) t :=
        (hu.2.2.2.2.1 t ht.1).hasDerivAt (Ici_mem_nhds (ht.1.lt_of_ne' ht0))
      exact hasDerivAt_toLp_pair hwu_t hdv
    have hint :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hc.le ((hB c hc).integrableOn_comp
          (uIcc_of_le hc.le ▸ hzu_ac.continuousOn))).mp ⟨hzu_ac, hzu_ae⟩
    have hzu0 : zu 0 = ξ₀ := by
      simp only [zu, ξ₀, hu.1, hu.2.1]
    exact (hB c hc).eqOn_forwardSol_of_eq_add_intervalIntegral
      (uIcc_of_le hc.le ▸ hzu_ac.continuousOn) fun t ht ↦ by
        have h := hint t ht; rwa [hzu0] at h
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := (hEqFwd w' v' hsol' (t + 1) (by linarith) ⟨ht, by linarith⟩).trans
      (hEqFwd w v hsol (t + 1) (by linarith) ⟨ht, by linarith⟩).symm
    exact congrArg (fun ξ : WithLp 2 (H × H) ↦ ξ.ofLp.1) h
  · have h := (hEqFwd w' v' hsol' (t + 1) (by linarith) ⟨ht, by linarith⟩).trans
      (hEqFwd w v hsol (t + 1) (by linarith) ⟨ht, by linarith⟩).symm
    exact congrArg (fun ξ : WithLp 2 (H × H) ↦ ξ.ofLp.2) h

/-- Global existence and uniqueness of the strong global solution `(w, v)` to the second-order
dynamical system `\eqref{pt12}` for any initial state `(w₀, w₁) ∈ H × H`. -/
theorem existsUnique_isStrongGlobalSol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {η β γ : ℝ}
    (hγ : 0 < γ) (hT_lip : IsLipschitzOn Set.univ η T)
    (hg_lip : IsLipschitzOn Set.univ β g) {κ ρ : ℝ → ℝ} (hκ : IsLocallyIntegrableNonneg κ)
    (hρ : IsLocallyIntegrableNonneg ρ) (w₀ w₁ : H) :
    ∃ w v : ℝ → H, IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w v ∧
      ∀ w' v' : ℝ → H, IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w' v' →
        (∀ t ≥ 0, w' t = w t) ∧ (∀ t ≥ 0, v' t = v t) := by
  by_cases hsub : Subsingleton H
  · refine ⟨fun _ ↦ w₀, fun _ ↦ w₁, ⟨rfl, rfl,
      fun _ _ ↦ (LipschitzWith.const w₀).lipschitzOnWith.absolutelyContinuousOnInterval,
      fun _ _ ↦ (LipschitzWith.const w₁).lipschitzOnWith.absolutelyContinuousOnInterval,
      fun t _ ↦ Subsingleton.elim (0 : H) w₁ ▸ hasDerivWithinAt_const t (Set.Ici 0) w₀,
      fun _ _ ↦ Filter.Eventually.of_forall fun t ↦
        Subsingleton.elim (0 : H) (-(κ t) • w₁ - (ρ t) • residualOpA K T g f γ w₀) ▸
          hasDerivAt_const t w₁⟩,
      fun w' v' _ ↦ ⟨fun t _ ↦ Subsingleton.elim (w' t) w₀,
        fun t _ ↦ Subsingleton.elim (v' t) w₁⟩⟩
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne H
  have hpos : 0 < ‖x₀ - y₀‖ := norm_sub_pos_iff.mpr hxy
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left
    ((norm_nonneg (T x₀ - T y₀)).trans (hT_lip x₀ (Set.mem_univ x₀) y₀ (Set.mem_univ y₀))) hpos
  have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left
    ((norm_nonneg (g x₀ - g y₀)).trans (hg_lip x₀ (Set.mem_univ x₀) y₀ (Set.mem_univ y₀))) hpos
  let B := secondOrderRHS K T g f γ κ ρ
  let ξ₀ : WithLp 2 (H × H) := WithLp.toLp 2 (w₀, w₁)
  have hB : ∀ c > 0, ODE.IsCaratheodoryLipschitzOn B 0 c
      (fun t ↦ 1 + Real.sqrt 2 * κ t + (2 * η + γ * β) * Real.sqrt 2 * ρ t) :=
    fun c hc ↦ isCaratheodoryLipschitzOn_secondOrderRHS hKcl hf hη hβ hγ hT_lip hg_lip hκ hρ hc
  let zN (n : ℕ) : ℝ → WithLp 2 (H × H) := (hB (n + 1 : ℕ) (by positivity)).forwardSol ξ₀
  have hzN_agree : ∀ (n m : ℕ), n ≤ m → ∀ t ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ), zN m t = zN n t := by
    intro n m hnm t ht
    have hsub : Set.Icc (0 : ℝ) (n + 1 : ℕ) ⊆ Set.Icc (0 : ℝ) (m + 1 : ℕ) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hnm 1)
    exact ((hB (n + 1 : ℕ) (by positivity)).eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hB (m + 1 : ℕ) (by positivity)).continuousOn_forwardSol ξ₀ |>.mono hsub)
      (fun r hr ↦ (hB (m + 1 : ℕ) (by positivity)).forwardSol_eq_add_intervalIntegral ξ₀ r
        (hsub hr)) ht)
  let z : ℝ → WithLp 2 (H × H) := fun t ↦ zN ⌊max t 0⌋₊ t
  have hz_eq_zN : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ) → z t = zN n t := by
    intro n t ht
    set m := ⌊max t 0⌋₊
    have hmax : max t 0 = t := max_eq_left ht.1
    rcases le_total m n with hmn | hnm
    · exact (hzN_agree m n hmn t ⟨ht.1, by
        have h1 : t < ((m + 1 : ℕ) : ℝ) := by push_cast; rw [← hmax]; exact Nat.lt_floor_add_one _
        exact h1.le⟩).symm
    · exact hzN_agree n m hnm t ht
  let w : ℝ → H := fun t ↦ (z t).ofLp.1
  let v : ℝ → H := fun t ↦ (z t).ofLp.2
  have hz_ac : ∀ c > 0, AbsolutelyContinuousOnInterval z 0 c := by
    intro c hc
    obtain ⟨n, hn⟩ := exists_nat_ge c
    have hsub : Set.Icc (0 : ℝ) c ⊆ Set.Icc (0 : ℝ) (n + 1 : ℕ) :=
      Set.Icc_subset_Icc_right (hn.trans (by exact_mod_cast Nat.le_succ n))
    exact (((hB (n + 1 : ℕ) (by positivity)).absolutelyContinuousOnInterval_forwardSol ξ₀).mono
      (by rw [uIcc_of_le hc.le, uIcc_of_le (by positivity)]; exact hsub)).congr
      fun t ht ↦ (hz_eq_zN n (hsub (uIcc_of_le hc.le ▸ ht))).symm
  have hz_ae : ∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), HasDerivAt z (B t (z t)) t := by
    intro c hc
    obtain ⟨n, hn⟩ := exists_nat_ge c
    have hsub : Set.Icc (0 : ℝ) c ⊆ Set.Icc (0 : ℝ) (n + 1 : ℕ) :=
      Set.Icc_subset_Icc_right (hn.trans (by exact_mod_cast Nat.le_succ n))
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hnec : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        ((hB (n + 1 : ℕ) (by positivity)).ae_hasDerivAt_forwardSol ξ₀),
      ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0,
      ae_restrict_of_ae hnec] with t hdz ht ht0 htc
    have hmem : Set.Ioo (0 : ℝ) c ∈ 𝓝 t :=
      Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htc)
    have hcongr : z =ᶠ[𝓝 t] zN n := Filter.eventuallyEq_of_mem hmem
      fun s hs ↦ hz_eq_zN n (hsub (Ioo_subset_Icc_self hs))
    rw [hz_eq_zN n (hsub ht)]
    exact hdz.congr_of_eventuallyEq hcongr
  have hv_cont : ContinuousOn v (Set.Ici 0) := by
    intro t (ht : 0 ≤ t)
    have hc : (0 : ℝ) < t + 1 := by linarith
    have hv_on : ContinuousOn v (Set.Icc 0 (t + 1)) :=
      lipschitzWith_ofLp_snd.continuous.comp_continuousOn
        (uIcc_of_le hc.le ▸ (hz_ac (t + 1) hc).continuousOn)
    have hnhds : Set.Icc (0 : ℝ) (t + 1) ∈ nhdsWithin t (Set.Ici 0) :=
      Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t < t + 1)))
          self_mem_nhdsWithin)
        fun s hs ↦ ⟨hs.2, le_of_lt hs.1⟩
    exact (hv_on t ⟨ht, by linarith⟩).mono_left
      (le_inf inf_le_left (Filter.le_principal_iff.mpr hnhds))
  have hz0 : z 0 = ξ₀ := by
    have h2 : zN 0 0 = ξ₀ := (hB ((0 : ℕ) + 1 : ℕ) (by positivity)).forwardSol_initial ξ₀
    exact (hz_eq_zN 0 (left_mem_Icc.mpr (by positivity))).trans h2
  have hw0 : w 0 = w₀ := congrArg (fun ξ : WithLp 2 (H × H) ↦ ξ.ofLp.1) hz0
  have hv0 : v 0 = w₁ := congrArg (fun ξ : WithLp 2 (H × H) ↦ ξ.ofLp.2) hz0
  have hw_ac_all : ∀ c > 0, AbsolutelyContinuousOnInterval w 0 c := fun c hc ↦
    @LipschitzWith.comp_absolutelyContinuousOnInterval (WithLp 2 (H × H)) _ H _
      (fun ξ ↦ ξ.ofLp.1) 1 lipschitzWith_ofLp_fst z 0 c (hz_ac c hc)
  have hv_ac_all : ∀ c > 0, AbsolutelyContinuousOnInterval v 0 c := fun c hc ↦
    @LipschitzWith.comp_absolutelyContinuousOnInterval (WithLp 2 (H × H)) _ H _
      (fun ξ ↦ ξ.ofLp.2) 1 lipschitzWith_ofLp_snd z 0 c (hz_ac c hc)
  have hw_int : ∀ t ≥ 0, w t = w₀ + ∫ s in (0 : ℝ)..t, v s := by
    intro t ht
    set c : ℝ := t + 1
    have hc : 0 < c := by dsimp only [c]; linarith
    have hv_int : IntegrableOn v (Set.Icc 0 c) :=
      (hv_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    have hw_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 c), HasDerivAt w (v s) s := by
      filter_upwards [hz_ae c hc] with s hds
      exact hasDerivAt_ofLp_fst hds
    have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hc.le hv_int).mp ⟨hw_ac_all c hc, hw_ae⟩ t ⟨ht, by dsimp only [c]; linarith⟩
    rwa [hw0] at hiff
  have hsol : IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w v := by
    refine ⟨hw0, hv0, hw_ac_all, hv_ac_all, ?_, ?_⟩
    · intro t (ht : 0 ≤ t)
      refine (hasDerivWithinAt_Ici_of_integral hv_cont w₀ ht).congr_of_eventuallyEq ?_
        (by rw [hw_int t ht])
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hw_int s hs
    · intro c hc
      filter_upwards [hz_ae c hc] with t hds
      exact hasDerivAt_ofLp_snd hds
  exact ⟨w, v, hsol, fun w' v' hsol' ↦ hsol.unique_on_Ici hKcl hf hγ hT_lip hg_lip hκ hρ hsol'⟩

end SecondOrderODE

end Papers.arxiv_2601_16043
