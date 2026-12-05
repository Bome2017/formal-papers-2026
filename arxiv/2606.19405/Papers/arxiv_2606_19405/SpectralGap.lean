module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19405.EquilibriumVector
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Exponential Convergence to Equilibrium (`prop:spectral-gap-random`)

This module completes the formalization of Proposition `prop:spectral-gap-random` of
`arXiv:2606.19405v1` under standard Lean axioms, building on `GeneratorSpectrum.lean` and
`EquilibriumVector.lean`:

1. Exact closed-form triangular decay of the residual `z(t) = exp (-r * t) • n(t) - α • v`
   at the exact spectral gap rate `δ = spectralGap W θ = (E[K] - 1) * β` using the invariant
   total susceptible edge weight `∑_{i<k} (k - i) y_{i,k}(t)`.
2. `exists_normFreq_exp_bound`: for any nonnegative initial type-count vector `n₀` with positive
   active mass, the normalized joint type frequency vector `p(t) = normFreq W θ n₀ t` satisfies
   `‖p(t) - π‖ ≤ C * Real.exp (-spectralGap W θ * t)` for all `t ≥ 0` with `C > 0`.
3. `tendsto_normFreq_atTop`: topological convergence `normFreq W θ n₀ t → π` as `t → +∞`.
4. `prop_spectral_gap_random`: full bundled statement of Proposition `prop:spectral-gap-random`
   with the exact spectral gap `δ = θ.γ + r = (E[K] - 1) * β`, its eigenvalue attainment witness
   `μ = -θ.γ`, and the exact exponential decay rate `-spectralGap W θ`.
-/

public section

noncomputable section

open Filter Set
open scoped Matrix Topology Matrix.Norms.Operator

namespace Papers.arxiv_2606_19405

private lemma scalar_ode_exp_upper_of_lt {κ α B : ℝ} {u g : ℝ → ℝ}
    (hκα : α < κ) (hB : 0 ≤ B)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt u (-κ * u t + g t) t)
    (hg : ∀ t ≥ (0 : ℝ), g t ≤ B * Real.exp (-α * t)) :
    ∀ t ≥ (0 : ℝ), u t ≤ (|u 0| + B / (κ - α)) * Real.exp (-α * t) := by
  intro t ht
  have hκ_sub : 0 < κ - α := sub_pos.mpr hκα
  let K : ℝ := B / (κ - α)
  let H : ℝ → ℝ := fun s => Real.exp (κ * s) * u s - K * Real.exp ((κ - α) * s)
  have hH_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt H
      (Real.exp (κ * s) * g s - B * Real.exp ((κ - α) * s)) s := by
    intro s hs
    have hexp1 : HasDerivAt (fun τ => Real.exp (κ * τ)) (Real.exp (κ * s) * κ) s :=
      (Real.hasDerivAt_exp (κ * s)).comp s (by simpa using (hasDerivAt_id s).const_mul κ)
    have hexp2 : HasDerivAt (fun τ => Real.exp ((κ - α) * τ))
        (Real.exp ((κ - α) * s) * (κ - α)) s :=
      (Real.hasDerivAt_exp ((κ - α) * s)).comp s
        (by simpa using (hasDerivAt_id s).const_mul (κ - α))
    refine ((hexp1.mul (hderiv s hs)).sub (hexp2.const_mul K)).congr_deriv ?_
    have hK : K * (Real.exp ((κ - α) * s) * (κ - α)) = B * Real.exp ((κ - α) * s) := by
      dsimp [K]; field_simp [hκ_sub.ne']
    linarith
  have hH_anti : AntitoneOn H (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs => (hH_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hH_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hs0 : 0 ≤ s := interior_subset hs
    rw [(hH_deriv s hs0).deriv]
    have hprod : Real.exp (κ * s) * g s ≤ Real.exp (κ * s) * (B * Real.exp (-α * s)) :=
      mul_le_mul_of_nonneg_left (hg s hs0) (Real.exp_pos _).le
    have hcomb : Real.exp (κ * s) * (B * Real.exp (-α * s)) =
        B * Real.exp ((κ - α) * s) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    linarith
  have hH_le : H t ≤ H 0 := hH_anti Set.self_mem_Ici ht ht
  have hH0 : H 0 = u 0 - K := by simp [H]
  have hmul := mul_le_mul_of_nonneg_left (hH_le.trans_eq hH0) (Real.exp_pos (-κ * t)).le
  have hlhs : Real.exp (-κ * t) * H t = u t - K * Real.exp (-α * t) := by
    dsimp [H]
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero,
      one_mul, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hexp_decay : Real.exp (-κ * t) ≤ Real.exp (-α * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hκα.le) ht)
  have hrhs : Real.exp (-κ * t) * (u 0 - K) ≤ |u 0| * Real.exp (-α * t) := by
    have hK_nn : 0 ≤ K := div_nonneg hB hκ_sub.le
    calc Real.exp (-κ * t) * (u 0 - K)
        ≤ Real.exp (-κ * t) * |u 0| :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (u 0)]) (Real.exp_pos _).le
      _ ≤ Real.exp (-α * t) * |u 0| := mul_le_mul_of_nonneg_right hexp_decay (abs_nonneg _)
      _ = |u 0| * Real.exp (-α * t) := mul_comm _ _
  rw [hlhs] at hmul; linarith

private lemma scalar_ode_exp_decay_of_lt {κ α B : ℝ} {u g : ℝ → ℝ}
    (_hα : 0 < α) (hκα : α < κ) (hB : 0 ≤ B)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt u (-κ * u t + g t) t)
    (hg : ∀ t ≥ (0 : ℝ), |g t| ≤ B * Real.exp (-α * t)) :
    ∀ t ≥ (0 : ℝ), |u t| ≤ (|u 0| + B / (κ - α)) * Real.exp (-α * t) := by
  have hneg_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (-u) (-κ * (-u t) + (-g t)) t := fun t ht => by
    convert (hderiv t ht).neg using 1; ring
  have hub := scalar_ode_exp_upper_of_lt hκα hB hderiv (fun t ht => (abs_le.mp (hg t ht)).2)
  have hlb := scalar_ode_exp_upper_of_lt hκα hB hneg_deriv (fun t ht => by
    have h1 := (abs_le.mp (hg t ht)).1; linarith)
  intro t ht
  have hlb' := hlb t ht
  simp only [Pi.neg_apply, abs_neg] at hlb'
  exact abs_le.mpr ⟨by linarith, hub t ht⟩

private lemma scalar_ode_exp_upper_of_gt {κ α B : ℝ} {u g : ℝ → ℝ}
    (hκα : κ < α) (hB : 0 ≤ B)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt u (-κ * u t + g t) t)
    (hg : ∀ t ≥ (0 : ℝ), g t ≤ B * Real.exp (-α * t)) :
    ∀ t ≥ (0 : ℝ), u t ≤ (|u 0| + B / (α - κ)) * Real.exp (-κ * t) := by
  intro t ht
  have hα_sub : 0 < α - κ := sub_pos.mpr hκα
  let K : ℝ := B / (α - κ)
  let H : ℝ → ℝ := fun s => Real.exp (κ * s) * u s + K * Real.exp (-(α - κ) * s)
  have hH_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt H
      (Real.exp (κ * s) * g s - B * Real.exp (-(α - κ) * s)) s := by
    intro s hs
    have hexp1 : HasDerivAt (fun τ => Real.exp (κ * τ)) (Real.exp (κ * s) * κ) s :=
      (Real.hasDerivAt_exp (κ * s)).comp s (by simpa using (hasDerivAt_id s).const_mul κ)
    have hexp2 : HasDerivAt (fun τ => Real.exp (-(α - κ) * τ))
        (Real.exp (-(α - κ) * s) * (-(α - κ))) s :=
      (Real.hasDerivAt_exp (-(α - κ) * s)).comp s
        (by simpa using (hasDerivAt_id s).const_mul (-(α - κ)))
    refine ((hexp1.mul (hderiv s hs)).add (hexp2.const_mul K)).congr_deriv ?_
    have hK : K * (Real.exp (-(α - κ) * s) * (-(α - κ))) =
        -B * Real.exp (-(α - κ) * s) := by
      dsimp [K]; field_simp [hα_sub.ne']
    linarith
  have hH_anti : AntitoneOn H (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs => (hH_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hH_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hs0 : 0 ≤ s := interior_subset hs
    rw [(hH_deriv s hs0).deriv]
    have hprod : Real.exp (κ * s) * g s ≤ Real.exp (κ * s) * (B * Real.exp (-α * s)) :=
      mul_le_mul_of_nonneg_left (hg s hs0) (Real.exp_pos _).le
    have hcomb : Real.exp (κ * s) * (B * Real.exp (-α * s)) =
        B * Real.exp (-(α - κ) * s) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    linarith
  have hH_le : H t ≤ H 0 := hH_anti Set.self_mem_Ici ht ht
  have hH0 : H 0 = u 0 + K := by simp [H]
  have hmul := mul_le_mul_of_nonneg_left (hH_le.trans_eq hH0) (Real.exp_pos (-κ * t)).le
  have hlhs : Real.exp (-κ * t) * H t = u t + K * Real.exp (-α * t) := by
    dsimp [H]
    rw [mul_add, ← mul_assoc, ← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero,
      one_mul, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hK_nn : 0 ≤ K := div_nonneg hB hα_sub.le
  have hKexp_nn : 0 ≤ K * Real.exp (-α * t) := mul_nonneg hK_nn (Real.exp_pos _).le
  have hrhs : Real.exp (-κ * t) * (u 0 + K) ≤ (|u 0| + K) * Real.exp (-κ * t) := by
    rw [mul_comm (Real.exp (-κ * t))]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (u 0)]) (Real.exp_pos _).le
  rw [hlhs] at hmul; linarith

private lemma scalar_ode_exp_decay_of_gt {κ α B : ℝ} {u g : ℝ → ℝ}
    (_hκ : 0 < κ) (hκα : κ < α) (hB : 0 ≤ B)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt u (-κ * u t + g t) t)
    (hg : ∀ t ≥ (0 : ℝ), |g t| ≤ B * Real.exp (-α * t)) :
    ∀ t ≥ (0 : ℝ), |u t| ≤ (|u 0| + B / (α - κ)) * Real.exp (-κ * t) := by
  have hneg_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (-u) (-κ * (-u t) + (-g t)) t := fun t ht => by
    convert (hderiv t ht).neg using 1; ring
  have hub := scalar_ode_exp_upper_of_gt hκα hB hderiv (fun t ht => (abs_le.mp (hg t ht)).2)
  have hlb := scalar_ode_exp_upper_of_gt hκα hB hneg_deriv (fun t ht => by
    have h1 := (abs_le.mp (hg t ht)).1; linarith)
  intro t ht
  have hlb' := hlb t ht
  simp only [Pi.neg_apply, abs_neg] at hlb'
  exact abs_le.mpr ⟨by linarith, hub t ht⟩

/-- **Exponential convergence of normalized joint type frequencies** (`prop:spectral-gap-random`):
for any nonnegative initial type-count vector `n₀ : SupportedType W → ℝ` with positive active mass,
there exists `C > 0` such that `‖normFreq W θ n₀ t - stationaryDist hβ hW‖ ≤ C * exp (-δ * t)`
for all `t ≥ 0`, where `δ = spectralGap W θ = (W.meanDeg - 1) * θ.β`. -/
theorem exists_normFreq_exp_bound {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg)
    {n₀ : SupportedType W → ℝ} (hn₀_nn : ∀ c, 0 ≤ n₀ c)
    (hn₀_act : ∃ a : ActiveType W, 0 < n₀ a.toSupported) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ),
      ‖normFreq W θ n₀ t - stationaryDist hβ hW‖ ≤
        C * Real.exp (-spectralGap W θ * t) := by
  obtain ⟨k₀, hk₀, _, hw⟩ := exists_deg_ge_two_of_one_lt_meanDeg hW
  have : Nonempty (ActiveType W) :=
    nonempty_activeType_of_exists_pos_deg ⟨k₀, hk₀, by omega, hw⟩
  let A := generatorMatrix W θ
  let Aact := activeGeneratorMatrix W θ
  let r := dominantGrowthRate W θ
  let δ := spectralGap W θ
  have hδ_pos : 0 < δ := spectralGap_pos hβ hW
  have hδ_eq : δ = θ.γ + r := spectralGap_def W θ
  let y : ℝ → SupportedType W → ℝ :=
    fun t => Real.exp (-(r * t)) • (NormedSpace.exp (t • A) *ᵥ n₀)
  have hy_deriv : ∀ t : ℝ, HasDerivAt y ((A - r • 1) *ᵥ y t) t := by
    intro t; rw [hasDerivAt_pi]; intro c
    have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-(r * s)))
        (Real.exp (-(r * t)) * (-r)) t := by
      have h1 := ((hasDerivAt_id t).const_mul (-r)).exp
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        dsimp; rw [neg_mul])).congr_deriv (by simp [neg_mul])
    have hn_d := (hasDerivAt_pi.mp (hasDerivAt_exp_smul_generatorMatrix W θ n₀ t)) c
    have hrhs : ((A - r • 1) *ᵥ y t) c =
        (Real.exp (-(r * t)) * (-r)) * (NormedSpace.exp (t • A) *ᵥ n₀) c +
          Real.exp (-(r * t)) * (A *ᵥ (NormedSpace.exp (t • A) *ᵥ n₀)) c := by
      dsimp [y]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact (hexp_d.mul hn_d).congr_deriv hrhs.symm
  let u : ActiveType W → ℝ := fun a => ((a.1.k - a.1.i : ℕ) : ℝ)
  let S_y : ℝ → ℝ := fun t => ∑ a : ActiveType W, u a * y t a.toSupported
  have hSy_act_deriv : ∀ t : ℝ, HasDerivAt S_y 0 t := by
    intro t
    have hsum_d : HasDerivAt S_y
        (∑ a : ActiveType W, u a * ((A - r • 1) *ᵥ y t) a.toSupported) t :=
      HasDerivAt.fun_sum fun a _ =>
        ((hasDerivAt_pi.mp (hy_deriv t)) a.toSupported).const_mul (u a)
    have hzero : ∑ a : ActiveType W, u a * ((A - r • 1) *ᵥ y t) a.toSupported = 0 := by
      let yAct : ActiveType W → ℝ := fun a => y t a.toSupported
      have hrow : ∀ a : ActiveType W,
          ((A - r • 1) *ᵥ y t) a.toSupported = (Aact *ᵥ yAct) a - r * yAct a := by
        intro a
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        congr 1
        dsimp only [A, Aact, yAct]
        simp only [Matrix.mulVec, dotProduct, activeGeneratorMatrix_apply]
        symm
        refine Finset.sum_of_injOn ActiveType.toSupported
          (fun _ _ _ _ h => ActiveType.toSupported_injective W h)
          (fun _ _ => Finset.mem_univ _) ?_ (fun _ _ => rfl)
        intro c _ hc_not
        have hge : c.1.k ≤ c.1.i := by
          by_contra hlt; push Not at hlt
          exact hc_not ⟨⟨c.1, c.2.1, c.2.2, hlt⟩, Finset.mem_univ _,
            by rw [ActiveType.toSupported_def]⟩
        rw [generatorMatrix_active_row_sat_col_eq_zero W θ a c (le_antisymm c.1.hi hge),
          zero_mul]
      have hsplit : ∑ a : ActiveType W, u a * ((A - r • 1) *ᵥ y t) a.toSupported =
          u ⬝ᵥ (Aact *ᵥ yAct) - r * (u ⬝ᵥ yAct) := by
        simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hleft : u ⬝ᵥ (Aact *ᵥ yAct) = r * (u ⬝ᵥ yAct) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          activeGeneratorMatrix_transpose_mulVec_susceptible hβ hW,
          smul_dotProduct, smul_eq_mul]
      linarith [hsplit, hleft]
    rwa [hzero] at hsum_d
  have hSy_const : ∀ t : ℝ, S_y t = S_y 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hSy_act_deriv s).differentiableAt)
      (fun s => (hSy_act_deriv s).deriv) t 0
  let S_v_act : ℝ := ∑ a : ActiveType W, u a * rightEigvecRaw hβ hW a.toSupported
  have hSv_act_pos : 0 < S_v_act := by
    refine Finset.sum_pos (fun a _ => mul_pos ?_ (rightEigvecRaw_pos hβ hW _))
      Finset.univ_nonempty
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt a.2.2.2)
  have hy0 : ∀ c : SupportedType W, y 0 c = n₀ c := by
    intro c; simp [y, NormedSpace.exp_zero]
  have hSy0_pos : 0 < S_y 0 := by
    obtain ⟨a₀, ha₀⟩ := hn₀_act
    refine Finset.sum_pos' (fun a _ => ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · rw [hy0]
      exact mul_nonneg (Nat.cast_nonneg _) (hn₀_nn _)
    · rw [hy0]
      exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt a₀.2.2.2)) ha₀
  let α : ℝ := S_y 0 / S_v_act
  have hα_pos : 0 < α := div_pos hSy0_pos hSv_act_pos
  let z : ℝ → SupportedType W → ℝ := fun t c => y t c - α * rightEigvecRaw hβ hW c
  have hz_deriv : ∀ t : ℝ, HasDerivAt z ((A - r • 1) *ᵥ z t) t := by
    intro t; rw [hasDerivAt_pi]; intro c
    have hc := ((hasDerivAt_pi.mp (hy_deriv t)) c).sub_const (α * rightEigvecRaw hβ hW c)
    have hvec : z t = y t - α • rightEigvecRaw hβ hW := by
      ext c'; simp [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hαeig : (A - r • 1) *ᵥ (α • rightEigvecRaw hβ hW) = 0 := by
      rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        generatorMatrix_mulVec_rightEigvecRaw hβ hW, sub_self, smul_zero]
    have hrhs : ((A - r • 1) *ᵥ y t) c = ((A - r • 1) *ᵥ z t) c := by
      rw [hvec, Matrix.mulVec_sub, hαeig, sub_zero]
    rwa [← hrhs]
  have hz_birth_zero :
      ∀ t : ℝ, ∑ a : ActiveType W, θ.infRate a.1.k a.1.i * z t a.toSupported = 0 := by
    intro t
    have hu_zero : ∑ a : ActiveType W, u a * z t a.toSupported = 0 := by
      calc ∑ a : ActiveType W, u a * z t a.toSupported
          = ∑ a : ActiveType W, (u a * y t a.toSupported -
              α * (u a * rightEigvecRaw hβ hW a.toSupported)) :=
            Finset.sum_congr rfl fun a _ => by dsimp [z]; ring
        _ = S_y t - α * S_v_act := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = S_y 0 - (S_y 0 / S_v_act) * S_v_act := by rw [hSy_const t]
        _ = 0 := by rw [div_mul_cancel₀ _ hSv_act_pos.ne', sub_self]
    have hsum : ∑ a : ActiveType W, θ.infRate a.1.k a.1.i * z t a.toSupported =
        θ.β * ∑ a : ActiveType W, u a * z t a.toSupported := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [BranchingParams.infRate_def]; dsimp [u]; ring
    rw [hsum, hu_zero, mul_zero]
  let α_act : ℝ := δ + θ.β / 2
  have hα_act_pos : 0 < α_act := by dsimp [α_act]; linarith
  have hδα_lt : δ < α_act := by dsimp [α_act]; linarith
  have hz_act_decay : ∀ (k : ℕ) (hk : k ≤ W.maxDeg) (hwk : 0 < W.w k)
      (i : ℕ) (hik : i < k),
      ∃ C ≥ 0, ∀ t ≥ (0 : ℝ),
        |z t ⟨⟨i, k, hik.le⟩, hk, hwk⟩| ≤ C * Real.exp (-α_act * t) := by
    intro k hk hwk i
    induction i with
    | zero =>
      intro h0k
      let c : SupportedType W := ⟨⟨0, k, h0k.le⟩, hk, hwk⟩
      let κc : ℝ := δ + (k : ℝ) * θ.β
      have hκc_gt : α_act < κc := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h0k
        dsimp [α_act, κc]; nlinarith
      have hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s => z s c) (-κc * z t c + 0) t := by
        intro t _
        have hc := (hasDerivAt_pi.mp (hz_deriv t)) c
        have hcoord := generatorMatrix_mulVec_coord_zero W θ (z t) c rfl
        rw [hz_birth_zero t, mul_zero, add_zero] at hcoord
        have hrhs : ((A - r • 1) *ᵥ z t) c = -κc * z t c + 0 := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, hcoord, BranchingParams.exitRate_def,
            BranchingParams.infRate_zero]
          dsimp [κc]; rw [hδ_eq]; ring
        rwa [hrhs] at hc
      refine ⟨|z 0 c|, abs_nonneg _, fun t ht => ?_⟩
      have hdec := scalar_ode_exp_decay_of_lt hα_act_pos hκc_gt le_rfl hderiv
        (fun t _ => by simp) t ht
      simpa [zero_div, add_zero] using hdec
    | succ i ih =>
      intro hi1k
      have hik : i < k := Nat.lt_of_succ_lt hi1k
      obtain ⟨Cprev, hCprev_nn, hprev⟩ := ih hik
      let cPrev : SupportedType W := ⟨⟨i, k, hik.le⟩, hk, hwk⟩
      let c : SupportedType W := ⟨⟨i + 1, k, hi1k.le⟩, hk, hwk⟩
      let κc : ℝ := δ + ((k - (i + 1) : ℕ) : ℝ) * θ.β
      have hκc_gt : α_act < κc := by
        have hsub1 : (1 : ℝ) ≤ ((k - (i + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ k - (i + 1))
        dsimp [α_act, κc]; nlinarith
      let g : ℝ → ℝ := fun t => θ.infRate k i * z t cPrev
      let B : ℝ := θ.infRate k i * Cprev
      have hB_nn : 0 ≤ B := mul_nonneg (θ.infRate_nonneg k i) hCprev_nn
      have hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s => z s c) (-κc * z t c + g t) t := by
        intro t _
        have hc := (hasDerivAt_pi.mp (hz_deriv t)) c
        have hcoord := generatorMatrix_mulVec_coord_succ W θ (z t) c rfl
        dsimp only at hcoord
        have hprev_eq : (⟨⟨i, c.1.k, by dsimp [c]; exact hik.le⟩,
            c.2.1, c.2.2⟩ : SupportedType W) = cPrev := rfl
        have hrhs : ((A - r • 1) *ᵥ z t) c = -κc * z t c + g t := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, hcoord, hprev_eq, BranchingParams.exitRate_def,
            BranchingParams.infRate_def]
          dsimp [κc, g, c]; rw [hδ_eq]; ring
        rwa [hrhs] at hc
      have hg : ∀ t ≥ (0 : ℝ), |g t| ≤ B * Real.exp (-α_act * t) := by
        intro t ht
        dsimp [g, B]
        rw [abs_mul, abs_of_nonneg (θ.infRate_nonneg k i), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hprev t ht) (θ.infRate_nonneg k i)
      refine ⟨|z 0 c| + B / (κc - α_act),
        add_nonneg (abs_nonneg _) (div_nonneg hB_nn (sub_pos.mpr hκc_gt).le),
        scalar_ode_exp_decay_of_lt hα_act_pos hκc_gt hB_nn hderiv hg⟩
  have hy_coord_bound : ∀ c : SupportedType W,
      ∃ Cc ≥ 0, ∀ t ≥ (0 : ℝ),
        |y t c - α * rightEigvecRaw hβ hW c| ≤ Cc * Real.exp (-δ * t) := by
    intro c
    change ∃ Cc ≥ 0, ∀ t ≥ (0 : ℝ), |z t c| ≤ Cc * Real.exp (-δ * t)
    by_cases hlt : c.1.i < c.1.k
    · obtain ⟨Cc, hCc_nn, hCc⟩ := hz_act_decay c.1.k c.2.1 c.2.2 c.1.i hlt
      have hc_eq : (⟨⟨c.1.i, c.1.k, hlt.le⟩, c.2.1, c.2.2⟩ : SupportedType W) = c := by
        rcases c with ⟨⟨_, _, _⟩, _, _⟩; rfl
      rw [hc_eq] at hCc
      refine ⟨Cc, hCc_nn, fun t ht => (hCc t ht).trans ?_⟩
      have hexp_le : Real.exp (-α_act * t) ≤ Real.exp (-δ * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [α_act]; linarith) ht)
      exact mul_le_mul_of_nonneg_left hexp_le hCc_nn
    · have hsat : c.1.i = c.1.k := le_antisymm c.1.hi (Nat.not_lt.mp hlt)
      by_cases hk0 : c.1.k = 0
      · have hi0 : c.1.i = 0 := hsat.trans hk0
        have hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s => z s c) (-δ * z t c + 0) t := by
          intro t _
          have hc := (hasDerivAt_pi.mp (hz_deriv t)) c
          have hcoord := generatorMatrix_mulVec_coord_zero W θ (z t) c hi0
          rw [hz_birth_zero t, mul_zero, add_zero, hk0, BranchingParams.exitRate_self] at hcoord
          have hrhs : ((A - r • 1) *ᵥ z t) c = -δ * z t c + 0 := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, hcoord, hδ_eq]
            ring
          rwa [hrhs] at hc
        refine ⟨|z 0 c|, abs_nonneg _, fun t ht => ?_⟩
        have hdec := scalar_ode_exp_decay_of_gt hδ_pos hδα_lt le_rfl hderiv
          (fun t _ => by simp) t ht
        simpa [zero_div, add_zero] using hdec
      · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (hsat.symm ▸ hk0)
        have hik' : c.1.k = i' + 1 := hsat.symm.trans hi'
        have hi'_lt : i' < c.1.k := hik' ▸ Nat.lt_succ_self i'
        obtain ⟨Cprev, hCprev_nn, hprev⟩ := hz_act_decay c.1.k c.2.1 c.2.2 i' hi'_lt
        let cPrev : SupportedType W := ⟨⟨i', c.1.k, hi'_lt.le⟩, c.2.1, c.2.2⟩
        let g : ℝ → ℝ := fun t => θ.β * z t cPrev
        let B : ℝ := θ.β * Cprev
        have hB_nn : 0 ≤ B := mul_nonneg hβ.le hCprev_nn
        have hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s => z s c) (-δ * z t c + g t) t := by
          intro t _
          have hc := (hasDerivAt_pi.mp (hz_deriv t)) c
          have hcoord := generatorMatrix_mulVec_coord_succ W θ (z t) c hi'
          dsimp only at hcoord
          have hprev_eq : (⟨⟨i', c.1.k, by have := c.1.hi; omega⟩,
              c.2.1, c.2.2⟩ : SupportedType W) = cPrev := rfl
          have hrhs : ((A - r • 1) *ᵥ z t) c = -δ * z t c + g t := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, hcoord, hprev_eq,
              show θ.exitRate c.1.k (i' + 1) = θ.γ by rw [← hik', BranchingParams.exitRate_self],
              show θ.infRate c.1.k i' = θ.β by rw [BranchingParams.infRate_def, hik']; simp]
            dsimp [g]; rw [hδ_eq]; ring
          rwa [hrhs] at hc
        have hg : ∀ t ≥ (0 : ℝ), |g t| ≤ B * Real.exp (-α_act * t) := by
          intro t ht
          dsimp [g, B]
          rw [abs_mul, abs_of_nonneg hβ.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hprev t ht) hβ.le
        refine ⟨|z 0 c| + B / (α_act - δ),
          add_nonneg (abs_nonneg _) (div_nonneg hB_nn (sub_pos.mpr hδα_lt).le),
          scalar_ode_exp_decay_of_gt hδ_pos hδα_lt hB_nn hderiv hg⟩
  choose Cc hCc_nn hyCc using hy_coord_bound
  let Cy : ℝ := ∑ c : SupportedType W, Cc c
  have hCy_nn : 0 ≤ Cy := Finset.sum_nonneg fun c _ => hCc_nn c
  have hy_all_bound : ∀ t ≥ (0 : ℝ), ∀ c : SupportedType W,
      |y t c - α * rightEigvecRaw hβ hW c| ≤ Cy * Real.exp (-δ * t) := fun t ht c =>
    (hyCc c t ht).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun c' _ => hCc_nn c') (Finset.mem_univ c)) (Real.exp_pos _).le)
  let Sv : ℝ := ∑ c : SupportedType W, rightEigvecRaw hβ hW c
  have hSv_pos : 0 < Sv :=
    Finset.sum_pos (fun c _ => rightEigvecRaw_pos hβ hW c) Finset.univ_nonempty
  let Sy : ℝ → ℝ := fun t => ∑ c : SupportedType W, y t c
  have hSy_diff : ∀ t ≥ (0 : ℝ), |Sy t - α * Sv| ≤
      (Fintype.card (SupportedType W) : ℝ) * Cy * Real.exp (-δ * t) := by
    intro t ht
    have hsum_eq : Sy t - α * Sv =
        ∑ c : SupportedType W, (y t c - α * rightEigvecRaw hβ hW c) := by
      dsimp [Sy, Sv]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsum_eq]
    calc |∑ c : SupportedType W, (y t c - α * rightEigvecRaw hβ hW c)|
        ≤ ∑ c : SupportedType W, |y t c - α * rightEigvecRaw hβ hW c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : SupportedType W, Cy * Real.exp (-δ * t) :=
          Finset.sum_le_sum fun c _ => hy_all_bound t ht c
      _ = (Fintype.card (SupportedType W) : ℝ) * Cy * Real.exp (-δ * t) := by simp [mul_assoc]
  have hSy_pos : ∀ t ≥ (0 : ℝ), 0 < Sy t := by
    intro t ht; obtain ⟨a₀, ha₀⟩ := hn₀_act
    have hexp_nn :=
      (Matrix.isMetzler_iff_forall_exp_nonneg A).mp (generatorMatrix_isMetzler W θ) t ht
    have hterm_nn : ∀ c : SupportedType W, 0 ≤ y t c := fun c => by
      change 0 ≤ Real.exp (-(r * t)) * (NormedSpace.exp (t • A) *ᵥ n₀) c
      rw [Matrix.mulVec, dotProduct]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun c' _ => mul_nonneg (hexp_nn.apply c c') (hn₀_nn c'))
    have ha₀_pos : 0 < y t a₀.toSupported := by
      change 0 < Real.exp (-(r * t)) * (NormedSpace.exp (t • A) *ᵥ n₀) a₀.toSupported
      rw [Matrix.mulVec, dotProduct]
      refine mul_pos (Real.exp_pos _) (Finset.sum_pos'
        (fun c' _ => mul_nonneg (hexp_nn.apply a₀.toSupported c') (hn₀_nn c'))
        ⟨a₀.toSupported, Finset.mem_univ _, mul_pos
          ((generatorMatrix_isMetzler W θ).exp_smul_diag_pos ht a₀.toSupported) ha₀⟩)
    exact Finset.sum_pos' (fun c _ => hterm_nn c) ⟨a₀.toSupported, Finset.mem_univ _, ha₀_pos⟩
  let D : ℝ := (Fintype.card (SupportedType W) : ℝ) * Cy + 1
  have hD_pos : 0 < D := by positivity
  let T₀ : ℝ := max 0 (-(Real.log ((α * Sv) / (2 * D)) / δ))
  have hT₀_nn : 0 ≤ T₀ := le_max_left 0 _
  have hSy_tail : ∀ t ≥ T₀, (α * Sv) / 2 ≤ Sy t := by
    intro t ht
    have ht0 : 0 ≤ t := hT₀_nn.trans ht
    have hlog_le : (-Real.log ((α * Sv) / (2 * D))) / δ ≤ t := by
      rw [neg_div]; exact (le_max_right 0 _).trans ht
    have hmul_le : -δ * t ≤ Real.log ((α * Sv) / (2 * D)) := by
      linarith [(div_le_iff₀ hδ_pos).mp hlog_le]
    have hexp_bound : Real.exp (-δ * t) ≤ (α * Sv) / (2 * D) := by
      rw [← Real.exp_log (div_pos (mul_pos hα_pos hSv_pos) (by positivity))]
      exact Real.exp_le_exp.mpr hmul_le
    have hdiff_le : (Fintype.card (SupportedType W) : ℝ) * Cy * Real.exp (-δ * t) ≤
        (α * Sv) / 2 := by
      calc (Fintype.card (SupportedType W) : ℝ) * Cy * Real.exp (-δ * t)
          ≤ D * ((α * Sv) / (2 * D)) :=
            mul_le_mul (by dsimp [D]; linarith) hexp_bound (Real.exp_pos _).le hD_pos.le
        _ = (α * Sv) / 2 := by field_simp [hD_pos.ne']
    linarith [(abs_le.mp (hSy_diff t ht0)).1]
  have hSy_cont : Continuous Sy := by
    refine continuous_finsetSum _ fun c _ => ?_
    dsimp [y]
    have hexpA : Continuous (fun s : ℝ => NormedSpace.exp (s • A)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have hmul_cont : Continuous (fun s : ℝ => (NormedSpace.exp (s • A) *ᵥ n₀) c) := by
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun c' _ =>
        ((continuous_apply_apply c c').comp hexpA).mul continuous_const
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hmul_cont
  obtain ⟨tMin, htMin_mem, htMin⟩ := isCompact_Icc.exists_isMinOn
    (⟨(0 : ℝ), Set.left_mem_Icc.mpr hT₀_nn⟩) hSy_cont.continuousOn
  let m₀ : ℝ := min ((α * Sv) / 2) (Sy tMin)
  have hm₀_pos : 0 < m₀ := lt_min (half_pos (mul_pos hα_pos hSv_pos)) (hSy_pos tMin htMin_mem.1)
  have hSy_lower : ∀ t ≥ (0 : ℝ), m₀ ≤ Sy t := fun t ht => by
    by_cases htT : t ≤ T₀
    · exact (min_le_right _ _).trans (htMin ⟨ht, htT⟩)
    · exact (min_le_left _ _).trans (hSy_tail t (not_le.mp htT).le)
  let Nnum : ℝ := Cy * (α * Sv) + (α * Sv) * ((Fintype.card (SupportedType W) : ℝ) * Cy)
  have hNnum_nn : 0 ≤ Nnum := by positivity
  have hden_pos : 0 < m₀ * (α * Sv) := mul_pos hm₀_pos (mul_pos hα_pos hSv_pos)
  let Cfinal : ℝ := Nnum / (m₀ * (α * Sv)) + 1
  have hCfinal_pos : 0 < Cfinal := by positivity
  refine ⟨Cfinal, hCfinal_pos, fun t ht => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCfinal_pos.le (Real.exp_pos _).le)]
  intro c
  rw [Pi.sub_apply, Real.norm_eq_abs, normFreq_def, stationaryDist_def]
  have hnorm_y : (NormedSpace.exp (t • A) *ᵥ n₀) c /
      ∑ c' : SupportedType W, (NormedSpace.exp (t • A) *ᵥ n₀) c' = y t c / Sy t := by
    have hsum_y : Sy t = Real.exp (-(r * t)) *
        ∑ c' : SupportedType W, (NormedSpace.exp (t • A) *ᵥ n₀) c' := by
      dsimp [Sy, y]; rw [← Finset.mul_sum]
    rw [show y t c = Real.exp (-(r * t)) * (NormedSpace.exp (t • A) *ᵥ n₀) c from rfl, hsum_y,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hstat_α : rightEigvecRaw hβ hW c / Sv = (α * rightEigvecRaw hβ hW c) / (α * Sv) :=
    (mul_div_mul_left _ _ hα_pos.ne').symm
  rw [hnorm_y, hstat_α, div_sub_div _ _ (hSy_pos t ht).ne' (mul_pos hα_pos hSv_pos).ne', abs_div]
  have hnum_le : |y t c * (α * Sv) - Sy t * (α * rightEigvecRaw hβ hW c)| ≤
      Nnum * Real.exp (-δ * t) := by
    have hid : y t c * (α * Sv) - Sy t * (α * rightEigvecRaw hβ hW c) =
        (y t c - α * rightEigvecRaw hβ hW c) * (α * Sv) +
          (α * rightEigvecRaw hβ hW c) * (α * Sv - Sy t) := by ring
    have hv_le : rightEigvecRaw hβ hW c ≤ Sv :=
      Finset.single_le_sum (fun c' _ => (rightEigvecRaw_pos hβ hW c').le) (Finset.mem_univ c)
    calc |y t c * (α * Sv) - Sy t * (α * rightEigvecRaw hβ hW c)|
        ≤ |(y t c - α * rightEigvecRaw hβ hW c) * (α * Sv)| +
            |(α * rightEigvecRaw hβ hW c) * (α * Sv - Sy t)| := by rw [hid]; exact abs_add_le _ _
      _ = |y t c - α * rightEigvecRaw hβ hW c| * (α * Sv) +
            (α * rightEigvecRaw hβ hW c) * |Sy t - α * Sv| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_pos hSv_pos,
            abs_of_pos (rightEigvecRaw_pos hβ hW c), abs_sub_comm (α * Sv) (Sy t)]
      _ ≤ (Cy * Real.exp (-δ * t)) * (α * Sv) +
            (α * Sv) * ((Fintype.card (SupportedType W) : ℝ) * Cy * Real.exp (-δ * t)) :=
          add_le_add (mul_le_mul_of_nonneg_right (hy_all_bound t ht c) (mul_pos hα_pos hSv_pos).le)
            (mul_le_mul (mul_le_mul_of_nonneg_left hv_le hα_pos.le) (hSy_diff t ht)
              (abs_nonneg _) (mul_nonneg hα_pos.le hSv_pos.le))
      _ = Nnum * Real.exp (-δ * t) := by dsimp [Nnum]; ring
  have hden_ge : m₀ * (α * Sv) ≤ |Sy t * (α * Sv)| := by
    rw [abs_of_pos (mul_pos (hSy_pos t ht) (mul_pos hα_pos hSv_pos))]
    exact mul_le_mul_of_nonneg_right (hSy_lower t ht) (mul_pos hα_pos hSv_pos).le
  calc |y t c * (α * Sv) - Sy t * (α * rightEigvecRaw hβ hW c)| / |Sy t * (α * Sv)|
      ≤ (Nnum * Real.exp (-δ * t)) / (m₀ * (α * Sv)) :=
        div_le_div₀ (mul_nonneg hNnum_nn (Real.exp_pos _).le) hnum_le hden_pos hden_ge
    _ = (Nnum / (m₀ * (α * Sv))) * Real.exp (-δ * t) := by ring
    _ ≤ Cfinal * Real.exp (-δ * t) :=
        mul_le_mul_of_nonneg_right (by dsimp [Cfinal]; linarith) (Real.exp_pos _).le

/-- **Topological convergence of normalized joint type frequencies**:
`Tendsto (normFreq W θ n₀) atTop (𝓝 (stationaryDist hβ hW))`. -/
theorem tendsto_normFreq_atTop {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg)
    {n₀ : SupportedType W → ℝ} (hn₀_nn : ∀ c, 0 ≤ n₀ c)
    (hn₀_act : ∃ a : ActiveType W, 0 < n₀ a.toSupported) :
    Tendsto (normFreq W θ n₀) atTop (𝓝 (stationaryDist hβ hW)) := by
  obtain ⟨C, _, hbound⟩ := exists_normFreq_exp_bound hβ hW hn₀_nn hn₀_act
  have hδ : 0 < spectralGap W θ := spectralGap_pos hβ hW
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hbound t ht)
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-spectralGap W θ * t)) atTop (𝓝 (C * 0)) := by
    refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)
    have hmul : Tendsto (fun t : ℝ => -(spectralGap W θ * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_const_nhds.pos_mul_atTop hδ tendsto_id)
    exact hmul.congr (fun t => (neg_mul (spectralGap W θ) t).symm)
  simpa using hlim

/-- **Proposition `prop:spectral-gap-random` (`arXiv:2606.19405v1`)**:
For the linear ODE generator `A = generatorMatrix W θ` on the supported joint type space with
dominant Malthusian growth rate `r = dominantGrowthRate W θ` and exact spectral gap
`δ = spectralGap W θ = θ.γ + r = (W.meanDeg - 1) * θ.β`:
1. `0 < δ`, every non-dominant eigenvalue `μ ≠ r` of `A` satisfies `μ.re ≤ r - δ`, and the
   saturated eigenvalue `-θ.γ` attains `μ.re = r - δ`.
2. The equilibrium frequency vector `π = stationaryDist hβ hW` is strictly positive, sums to `1`,
   and satisfies `A *ᵥ π = r • π`.
3. For any nonnegative initial condition `n₀` with positive active mass, the normalized frequency
   vector `p(t) = normFreq W θ n₀ t` satisfies `‖p(t) - π‖ ≤ C * exp (-δ * t)` for all `t ≥ 0`
   and converges to `π` as `t → +∞`. -/
theorem prop_spectral_gap_random {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    0 < spectralGap W θ ∧
    (∀ μ ∈ spectrum ℂ ((generatorMatrix W θ).map Complex.ofReal),
      μ ≠ (dominantGrowthRate W θ : ℂ) →
        μ.re ≤ dominantGrowthRate W θ - spectralGap W θ) ∧
    (∃ μ ∈ spectrum ℂ ((generatorMatrix W θ).map Complex.ofReal),
      μ ≠ (dominantGrowthRate W θ : ℂ) ∧
        μ.re = dominantGrowthRate W θ - spectralGap W θ) ∧
    (∀ c, 0 < stationaryDist hβ hW c) ∧
    (∑ c : SupportedType W, stationaryDist hβ hW c = 1) ∧
    (generatorMatrix W θ *ᵥ stationaryDist hβ hW =
      dominantGrowthRate W θ • stationaryDist hβ hW) ∧
    (∀ {n₀ : SupportedType W → ℝ}, (∀ c, 0 ≤ n₀ c) →
      (∃ a : ActiveType W, 0 < n₀ a.toSupported) →
      (∃ C > 0, ∀ t ≥ (0 : ℝ),
        ‖normFreq W θ n₀ t - stationaryDist hβ hW‖ ≤
          C * Real.exp (-spectralGap W θ * t)) ∧
      Tendsto (normFreq W θ n₀) atTop (𝓝 (stationaryDist hβ hW))) :=
  ⟨spectralGap_pos hβ hW, fun _ => generatorMatrix_re_le_sub_spectralGap hβ hW,
    exists_nondom_eigenvalue_re_eq_sub_spectralGap hβ hW, stationaryDist_pos hβ hW,
    stationaryDist_sum_one hβ hW, generatorMatrix_mulVec_stationaryDist hβ hW,
    fun hn₀_nn hn₀_act =>
      ⟨exists_normFreq_exp_bound hβ hW hn₀_nn hn₀_act,
        tendsto_normFreq_atTop hβ hW hn₀_nn hn₀_act⟩⟩

end Papers.arxiv_2606_19405

