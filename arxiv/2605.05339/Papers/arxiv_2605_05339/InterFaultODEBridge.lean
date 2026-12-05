module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Hajieghrary, Paul Schmitt, "Passive
   Fault Tolerance through Tension-to-Thrust Feed-Forward: Hybrid Input-to-State Stability for
   Decentralized Multi-UAV Slung-Load Transport under Abrupt Cable Severance", arXiv:2605.05339
   (v1), https://arxiv.org/abs/2605.05339. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_05339.CascadeController
public import Papers.arxiv_2605_05339.HybridLyapunovBridge
public import Papers.arxiv_2605_05339.PlantAndReduction
public import Papers.arxiv_2605_05339.StabilityLemmas

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inter-Fault ODE Comparison, Uniform Tension Bounds, and Closed-Loop Error ODEs

Inter-fault affine differential-inequality integration, multi-segment Lyapunov telescoping,
uniform pre-fault tension-error bounds, channel ISS decay helpers, and the closed-loop
controller-to-error-ODE bridge for `arXiv:2605.05339v1` (Hajieghrary and Schmitt, 2026),
proved under standard Lean axioms.

## Main declarations

* `affine_decay_on_Icc_of_le`, `multiSegment_lyapunov_telescope`: inter-fault exponential decay
  and multi-segment hybrid Lyapunov telescoping across `F` severance events.
* `sum_sq_le_sq_sum_of_nonneg`, `hasDerivAt_droneChannelLyapunov`, `uniform_prefault_tension_bound`,
  `singleAgent_lyapunov_deriv_le`, `modal_channel_iss_aux`, `modal_channel_iss_2d_aux`,
  `companion_channel_iss_aux`, `companion_channel_iss_2d_aux`: uniform tension-error bounds and
  single-agent composite Lyapunov derivative bounds with separate exogenous and practical floors.
* `qpAxisActiveRegime`, `qpActiveRegime`, `closedLoop_altitude_error_ode`,
  `closedLoop_altitude_error_ode_qpScaled`, `closedLoop_horizontal_error_ode`,
  `closedLoop_horizontal_error_ode_qpScaled`: QP active-regime classifier and closed-loop
  companion-matrix error ODE derivations from `IsDroneTranslationalEOM`,
  `baselineCascadeController` (`Tff = T`), convex QP interior optimality, and
  `tension_cancellation_so3_identity`.

## Source correspondence

* `Section_III_Proposed_Method.tex` (`\eqref{eq:slot-pos}`--
  `\eqref{eq:thrust}`) and `Section_IV_Stability_Analysis.tex`.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2605_05339

/-! ### 1. Inter-Fault Affine Decay and Multi-Segment Lyapunov Telescoping -/

section InterFaultDecay

/-- Affine differential inequality integration on `[a, b]` from interior `HasDerivAt` bounds. -/
theorem affine_decay_on_Icc_of_le {Vflow v' : ℝ → ℝ} {a b alphaMin c0 : ℝ}
    (hab : a ≤ b) (hAlpha : 0 < alphaMin)
    (hCont : ContinuousOn Vflow (Set.Icc a b))
    (hDeriv : ∀ t ∈ Set.Ioo a b, HasDerivAt Vflow (v' t) t)
    (hle : ∀ t ∈ Set.Ioo a b, v' t ≤ -alphaMin * Vflow t + c0) :
    ∀ t ∈ Set.Icc a b,
      Vflow t ≤ Vflow a * Real.exp (-alphaMin * (t - a)) +
        (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (t - a))) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · set mid := (a + t) / 2
    have hMid1 : a < mid := by dsimp [mid]; linarith
    have hMid2 : mid < t := by dsimp [mid]; linarith
    have hSub : ∀ u ∈ Set.Ioo a mid,
        Vflow t ≤ Vflow u * Real.exp (-alphaMin * (t - u)) +
          (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (t - u))) := by
      intro u hu
      have hut : u < t := hu.2.trans hMid2
      have hIcoSub : Set.Ico u t ⊆ Set.Ioo a b :=
        fun s hs ↦ ⟨hu.1.trans_le hs.1, hs.2.trans_le ht.2⟩
      have hIco : ∀ s ∈ Set.Ico u t,
          Vflow s ≤ Vflow u * Real.exp (-alphaMin * (s - u)) +
            (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (s - u))) := by
        intro s hs
        exact ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico hAlpha
          (hCont.mono (fun x hx ↦ ⟨hu.1.le.trans hx.1, hx.2.le.trans ht.2⟩))
          (fun x hx ↦ (hDeriv x (hIcoSub hx)).hasDerivWithinAt)
          (fun x hx ↦ hle x (hIcoSub hx)) hs
      have hNe : (𝓝[Set.Ico u t] t).NeBot :=
        (nhdsLT_neBot t).mono (nhdsWithin_le_iff.mpr (Ico_mem_nhdsLT hut))
      have hContAt : ContinuousWithinAt Vflow (Set.Ico u t) t :=
        (hCont t ht).mono fun x hx ↦ ⟨hu.1.le.trans hx.1, hx.2.le.trans ht.2⟩
      have hRHS : ContinuousWithinAt
          (fun s ↦ Vflow u * Real.exp (-alphaMin * (s - u)) +
            (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (s - u))))
          (Set.Ico u t) t := by fun_prop
      exact le_of_tendsto_of_tendsto hContAt.tendsto hRHS.tendsto
        (eventually_nhdsWithin_of_forall hIco)
    have hNe2 : (𝓝[Set.Ioo a mid] a).NeBot :=
      (nhdsGT_neBot a).mono (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hMid1))
    have hContAtA : ContinuousWithinAt Vflow (Set.Ioo a mid) a :=
      (hCont a ⟨le_rfl, hab⟩).mono fun x hx ↦ ⟨hx.1.le, hx.2.le.trans (hMid2.le.trans ht.2)⟩
    have hRHSA : ContinuousWithinAt
        (fun u ↦ Vflow u * Real.exp (-alphaMin * (t - u)) +
          (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (t - u))))
        (Set.Ioo a mid) a := by fun_prop
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hRHSA.tendsto
      (eventually_nhdsWithin_of_forall hSub)

/-- Multi-segment hybrid Lyapunov telescoping inequality across `F` fault transitions. -/
theorem multiSegment_lyapunov_telescope {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    {tPickup T alphaMin c0 : ℝ} (hAlpha : 0 < alphaMin) (hc0 : 0 ≤ c0)
    (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    (Vseg : Fin (F + 1) → ℝ → ℝ) (v' : Fin (F + 1) → ℝ → ℝ) (chiJump : Fin F → ℝ)
    (hCont : ∀ k : Fin (F + 1),
      ContinuousOn (Vseg k) (Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k)))
    (hDeriv : ∀ k : Fin (F + 1),
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
        HasDerivAt (Vseg k) (v' k t) t)
    (hFlow : ∀ k : Fin (F + 1),
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
        v' k t ≤ -alphaMin * Vseg k t + c0)
    (hChiNonneg : ∀ m : Fin F, 0 ≤ chiJump m)
    (hJump : ∀ m : Fin F,
      Vseg m.succ (σ.tStar m) ≤ Vseg m.castSucc (σ.tStar m) + chiJump m) :
    ∀ (k : Fin (F + 1)) (t : ℝ),
      t ∈ Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k) →
      Vseg k t ≤ Vseg ⟨0, Nat.succ_pos F⟩ tPickup * Real.exp (-alphaMin * (t - tPickup)) +
        c0 / alphaMin +
        ∑ j : Fin F, if σ.tStar j ≤ t then
          chiJump j * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
  have hc0Div : 0 ≤ c0 / alphaMin := div_nonneg hc0 hAlpha.le
  have hInd : ∀ (m : ℕ) (hm : m ≤ F) (t : ℝ),
      t ∈ Set.Icc (segLeft tPickup σ.tStar ⟨m, Nat.lt_succ_of_le hm⟩)
        (segRight T σ.tStar ⟨m, Nat.lt_succ_of_le hm⟩) →
      Vseg ⟨m, Nat.lt_succ_of_le hm⟩ t ≤
        Vseg ⟨0, Nat.succ_pos F⟩ tPickup * Real.exp (-alphaMin * (t - tPickup)) +
        c0 / alphaMin +
        ∑ j : Fin F, if j.1 < m then
          chiJump j * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
    intro m
    induction m with
    | zero =>
      intro hm t ht
      have hDec := affine_decay_on_Icc_of_le
        (segLeft_le_segRight σ hHoriz0 hHorizPos ⟨0, Nat.succ_pos F⟩)
        hAlpha (hCont ⟨0, Nat.succ_pos F⟩) (hDeriv ⟨0, Nat.succ_pos F⟩)
        (hFlow ⟨0, Nat.succ_pos F⟩) t ht
      have hLeft0 : segLeft tPickup σ.tStar ⟨0, Nat.succ_pos F⟩ = tPickup := rfl
      rw [hLeft0] at hDec
      have hExpPos : 0 ≤ Real.exp (-alphaMin * (t - tPickup)) := (Real.exp_pos _).le
      have hFloor : (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (t - tPickup))) ≤
          c0 / alphaMin := mul_le_of_le_one_right hc0Div (by linarith)
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
      linarith
    | succ n ih =>
      intro hm t ht
      have hn : n < F := hm
      let kn : Fin (F + 1) := ⟨n, Nat.lt_succ_of_le hn.le⟩
      let kn1 : Fin (F + 1) := ⟨n + 1, Nat.lt_succ_of_le hm⟩
      let fn : Fin F := ⟨n, hn⟩
      have hEnd : segRight T σ.tStar kn ∈ Set.Icc (segLeft tPickup σ.tStar kn)
          (segRight T σ.tStar kn) :=
        ⟨segLeft_le_segRight σ hHoriz0 hHorizPos kn, le_rfl⟩
      have hPre := ih hn.le (segRight T σ.tStar kn) hEnd
      have hRightEq : segRight T σ.tStar kn = σ.tStar fn := segRight_castSucc fn
      rw [hRightEq] at hPre
      have hJumpN := hJump fn
      have hSuccEq : fn.succ = kn1 := rfl
      have hCastEq : fn.castSucc = kn := rfl
      rw [hSuccEq, hCastEq] at hJumpN
      have hPost : Vseg kn1 (σ.tStar fn) ≤
          Vseg ⟨0, Nat.succ_pos F⟩ tPickup * Real.exp (-alphaMin * (σ.tStar fn - tPickup)) +
          c0 / alphaMin +
          ∑ j : Fin F, if j.1 < n + 1 then
            chiJump j * Real.exp (-alphaMin * (σ.tStar fn - σ.tStar j)) else 0 := by
        have hSumSplit :
            (∑ j : Fin F, if j.1 < n + 1 then
              chiJump j * Real.exp (-alphaMin * (σ.tStar fn - σ.tStar j)) else 0) =
            (∑ j : Fin F, if j.1 < n then
              chiJump j * Real.exp (-alphaMin * (σ.tStar fn - σ.tStar j)) else 0) +
            chiJump fn := by
          have hSingle : chiJump fn =
              ∑ j : Fin F, if j = fn then chiJump j else 0 := by
            rw [Finset.sum_eq_single fn (fun j _ hj ↦ by simp [hj])
              (fun h ↦ absurd (Finset.mem_univ fn) h)]
            simp
          rw [hSingle, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjLt : j.1 < n
          · have hjNe : j ≠ fn := fun h ↦ by subst h; exact Nat.lt_irrefl n hjLt
            simp [hjLt, Nat.lt_succ_of_lt hjLt, hjNe]
          · by_cases hjEq : j = fn
            · subst hjEq
              have hfnLt : fn.1 < n + 1 := Nat.lt_succ_self n
              have hfnNotLt : ¬ (fn.1 < n) := Nat.lt_irrefl n
              simp [hfnLt, hfnNotLt]
            · have hjNotLt : ¬ (j.1 < n + 1) := by
                intro h
                exact hjEq (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hjLt)))
              simp [hjLt, hjNotLt, hjEq]
        linarith
      have hDec := affine_decay_on_Icc_of_le
        (segLeft_le_segRight σ hHoriz0 hHorizPos kn1)
        hAlpha (hCont kn1) (hDeriv kn1) (hFlow kn1) t ht
      have hLeftEq : segLeft tPickup σ.tStar kn1 = σ.tStar fn := segLeft_succ fn
      rw [hLeftEq] at hDec
      set E := Real.exp (-alphaMin * (t - σ.tStar fn))
      have hEPos : 0 ≤ E := (Real.exp_pos _).le
      have hMul1 : Vseg kn1 (σ.tStar fn) * E ≤
          (Vseg ⟨0, Nat.succ_pos F⟩ tPickup * Real.exp (-alphaMin * (σ.tStar fn - tPickup)) +
            c0 / alphaMin +
            ∑ j : Fin F, if j.1 < n + 1 then
              chiJump j * Real.exp (-alphaMin * (σ.tStar fn - σ.tStar j)) else 0) * E :=
        mul_le_mul_of_nonneg_right hPost hEPos
      have hExpInit : Real.exp (-alphaMin * (σ.tStar fn - tPickup)) * E =
          Real.exp (-alphaMin * (t - tPickup)) := by
        dsimp [E]; rw [← Real.exp_add]; congr 1; ring
      have hExpSum : (∑ j : Fin F, if j.1 < n + 1 then
            chiJump j * Real.exp (-alphaMin * (σ.tStar fn - σ.tStar j)) else 0) * E =
          ∑ j : Fin F, if j.1 < n + 1 then
            chiJump j * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        · simp
      have hCancelFloor : (c0 / alphaMin) * E + (c0 / alphaMin) * (1 - E) = c0 / alphaMin := by
        ring
      calc Vseg kn1 t
          ≤ Vseg kn1 (σ.tStar fn) * E + (c0 / alphaMin) * (1 - E) := hDec
        _ ≤ (Vseg ⟨0, Nat.succ_pos F⟩ tPickup * Real.exp (-alphaMin * (σ.tStar fn - tPickup)) +
              c0 / alphaMin +
              ∑ j : Fin F, if j.1 < n + 1 then
                chiJump j * Real.exp (-alphaMin * (σ.tStar fn - σ.tStar j)) else 0) * E +
              (c0 / alphaMin) * (1 - E) := by linarith
        _ = Vseg ⟨0, Nat.succ_pos F⟩ tPickup * Real.exp (-alphaMin * (t - tPickup)) +
              c0 / alphaMin +
              ∑ j : Fin F, if j.1 < n + 1 then
                chiJump j * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
            rw [add_mul, add_mul, mul_assoc _ _ E, hExpInit, hExpSum]
            linarith [hCancelFloor]
  intro k t ht
  have hBase := hInd k.1 (Nat.le_of_lt_succ k.2) t ht
  have hSumLe :
      (∑ j : Fin F, if j.1 < k.1 then
        chiJump j * Real.exp (-alphaMin * (t - σ.tStar j)) else 0) ≤
      ∑ j : Fin F, if σ.tStar j ≤ t then
        chiJump j * Real.exp (-alphaMin * (t - σ.tStar j)) else 0 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hjk : j.1 < k.1
    · have hkPos : 0 < k.1 := Nat.lt_of_le_of_lt (Nat.zero_le j.1) hjk
      have hLeft : segLeft tPickup σ.tStar k = σ.tStar ⟨k.1 - 1, by omega⟩ :=
        segLeft_of_pos hkPos
      have hjt : σ.tStar j ≤ t := by
        have h1 : σ.tStar j ≤ σ.tStar ⟨k.1 - 1, by omega⟩ :=
          σ.htMono.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [ht.1, hLeft]
      simp [hjk, hjt]
    · simp only [hjk, ↓reduceIte]
      split_ifs
      · exact mul_nonneg (hChiNonneg j) (Real.exp_pos _).le
      · exact le_rfl
  linarith

end InterFaultDecay

/-! ### 2. Uniform Tension Bounds and Channel ISS Decay Helpers -/

section TensionAndChannelISS

/-- Sum-of-squares vs. square-of-sum inequality for nonnegative summands. -/
theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [ih hs, mul_nonneg hfa hsum]

/-- Chain-rule derivative of `droneChannelLyapunov (symmMatrix2 a b d) (ζ s 0) (ζ s 1)`. -/
theorem hasDerivAt_droneChannelLyapunov {a b d : ℝ} {ζ : ℝ → Fin 2 → ℝ}
    {ζ' : Fin 2 → ℝ} {t : ℝ} (hζ : HasDerivAt ζ ζ' t) :
    HasDerivAt (fun s ↦ droneChannelLyapunov (symmMatrix2 a b d) (ζ s 0) (ζ s 1))
      (dotProduct ζ' (symmMatrix2 a b d *ᵥ ζ t)) t := by
  have h0 : HasDerivAt (fun s ↦ ζ s 0) (ζ' 0) t := hasDerivAt_pi.mp hζ 0
  have h1 : HasDerivAt (fun s ↦ ζ s 1) (ζ' 1) t := hasDerivAt_pi.mp hζ 1
  have hRaw := (((h0.pow 2).const_mul a).add ((h0.mul h1).const_mul (2 * b))).add
    ((h1.pow 2).const_mul d) |>.const_mul (1 / 2 : ℝ)
  refine (hRaw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [droneChannelLyapunov_def, dotProduct, mulVec, Fin.sum_univ_two, Pi.pow_apply,
      Pi.mul_apply, Pi.add_apply, symmMatrix2_apply_00, symmMatrix2_apply_01,
      symmMatrix2_apply_10, symmMatrix2_apply_11, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [dotProduct, mulVec, Fin.sum_univ_two, symmMatrix2_apply_00, symmMatrix2_apply_01,
      symmMatrix2_apply_10, symmMatrix2_apply_11]
    norm_num
    ring

private lemma tension_channel_deriv_le {kappaV alphaMin alphaT epsT dT : ℝ}
    (hKappa : 0 < kappaV) (hAlpha : 0 < alphaMin) (hAT : alphaMin ≤ alphaT) :
    kappaV * epsT * (-alphaT * epsT + dT) ≤
      -alphaMin * ((kappaV / 2) * epsT ^ 2) + (kappaV / (2 * alphaMin)) * |dT| ^ 2 := by
  rw [sq_abs]
  have hComb :
      -alphaMin * ((kappaV / 2) * epsT ^ 2) + (kappaV / (2 * alphaMin)) * dT ^ 2 -
        kappaV * epsT * (-alphaT * epsT + dT) =
      (kappaV / (2 * alphaMin)) * (alphaMin * epsT - dT) ^ 2 +
        kappaV * (alphaT - alphaMin) * epsT ^ 2 := by
    field_simp [hAlpha.ne']
    ring
  have hNonneg :
      0 ≤ (kappaV / (2 * alphaMin)) * (alphaMin * epsT - dT) ^ 2 +
        kappaV * (alphaT - alphaMin) * epsT ^ 2 :=
    add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hKappa.le (sub_nonneg.mpr hAT)) (sq_nonneg _))
  linarith

/-- Uniform pre-fault tension-error norm bound across all `F` fault transitions. -/
theorem uniform_prefault_tension_bound {N F : ℕ} {L g : ℝ} (σ : FaultSchedule N F L g)
    {tPickup T alphaMin alphaT DT Bf : ℝ}
    (hAlpha : 0 < alphaMin) (hAT : alphaMin ≤ alphaT)
    (hTauPos : 0 < pendulumPeriod L g)
    (hHoriz0 : F = 0 → tPickup ≤ T)
    (hHorizPos : ∀ h : 0 < F, tPickup < σ.tStar ⟨0, h⟩ ∧
      σ.tStar ⟨F - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ T)
    (epsT_seg : Fin (F + 1) → Fin N → ℝ → ℝ)
    (dT : Fin (F + 1) → Fin N → ℝ → ℝ)
    (bf : Fin F → Fin N → ℝ)
    (hEpsTCont : ∀ k : Fin (F + 1), ∀ i,
      ContinuousOn (epsT_seg k i) (Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k)))
    (hEpsTODEReal : ∀ k : Fin (F + 1),
      ∀ t ∈ Set.Ioo (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
        ∀ i ∈ segSurvivorSet N F σ.tStar σ.iStar k,
          HasDerivAt (fun s ↦ epsT_seg k i s) (-alphaT * epsT_seg k i t + dT k i t) t ∧
          |dT k i t| ≤ DT)
    (hEpsTJump : ∀ m : Fin F, ∀ i ∈ segSurvivorSet N F σ.tStar σ.iStar m.succ,
      epsT_seg m.succ i (σ.tStar m) = epsT_seg m.castSucc i (σ.tStar m) - bf m i)
    (hBfBound : ∀ m : Fin F, ∀ i ∈ segSurvivorSet N F σ.tStar σ.iStar m.succ,
      |bf m i| ≤ Bf) :
    ∃ M_eps : ℝ, 0 ≤ M_eps ∧
      ∀ m : Fin F,
        ‖(WithLp.toLp 2 (fun i : segSurvivorSet N F σ.tStar σ.iStar m.castSucc ↦
          epsT_seg m.castSucc i.1 (σ.tStar m)) :
          EuclideanSpace ℝ (segSurvivorSet N F σ.tStar σ.iStar m.castSucc))‖ ≤ M_eps := by
  let rhoT := dwellContraction alphaMin (pendulumPeriod L g)
  obtain ⟨hRhoPos, hRhoLt1⟩ := dwellContraction_mem_Ioo hAlpha hTauPos
  let delta0 := (1 - rhoT) / (2 * rhoT)
  have hDelta0Pos : 0 < delta0 := div_pos (sub_pos.mpr hRhoLt1) (mul_pos two_pos hRhoPos)
  let rhoHalf := (1 + rhoT) / 2
  have hRhoHalf0 : 0 ≤ rhoHalf := by dsimp [rhoHalf]; linarith
  have hRhoHalf1 : rhoHalf < 1 := by dsimp [rhoHalf]; linarith
  have hMulRho : (1 + delta0) * rhoT = rhoHalf := by
    dsimp [delta0, rhoHalf]
    have hDivCancel : (1 - rhoT) / (2 * rhoT) * rhoT = (1 - rhoT) / 2 := by
      have h1 : (1 - rhoT) / (2 * rhoT) * rhoT = ((1 - rhoT) / 2) * (rhoT / rhoT) := by ring
      rw [h1, div_self hRhoPos.ne', mul_one]
    rw [add_mul, one_mul, hDivCancel]
    ring
  let cStep := rhoT * (1 + 1 / delta0) * Bf ^ 2 + DT ^ 2 / alphaMin ^ 2
  have hcStep : 0 ≤ cStep := by positivity
  have hSegDecay : ∀ (k : Fin (F + 1)) (i : Fin N),
      i ∈ segSurvivorSet N F σ.tStar σ.iStar k →
      ∀ t ∈ Set.Icc (segLeft tPickup σ.tStar k) (segRight T σ.tStar k),
        epsT_seg k i t ^ 2 ≤
          epsT_seg k i (segLeft tPickup σ.tStar k) ^ 2 *
            Real.exp (-alphaMin * (t - segLeft tPickup σ.tStar k)) + DT ^ 2 / alphaMin ^ 2 := by
    intro k i hik t ht
    have hDec := affine_decay_on_Icc_of_le
      (Vflow := fun s ↦ epsT_seg k i s ^ 2)
      (v' := fun s ↦ 2 * epsT_seg k i s * (-alphaT * epsT_seg k i s + dT k i s))
      (segLeft_le_segRight σ hHoriz0 hHorizPos k) hAlpha ((hEpsTCont k i).pow 2)
      (fun s hs ↦ ((hEpsTODEReal k s hs i hik).1.pow 2).congr_deriv (by norm_num))
      (fun s hs ↦ by
        obtain ⟨_, hdBd⟩ := hEpsTODEReal k s hs i hik
        have h1 := tension_channel_deriv_le (kappaV := 2) zero_lt_two hAlpha hAT
          (epsT := epsT_seg k i s) (dT := dT k i s)
        have hdSq : dT k i s ^ 2 ≤ DT ^ 2 :=
          sq_le_sq' (by linarith [(abs_le.mp hdBd).1]) (abs_le.mp hdBd).2
        rw [sq_abs] at h1
        have hDiv : 2 / (2 * alphaMin) * dT k i s ^ 2 ≤ DT ^ 2 / alphaMin := by
          rw [show (2 : ℝ) / (2 * alphaMin) * dT k i s ^ 2 = dT k i s ^ 2 / alphaMin by
            field_simp [hAlpha.ne']]
          exact div_le_div_of_nonneg_right hdSq hAlpha.le
        linarith) t ht
    have hFloor : (DT ^ 2 / alphaMin) / alphaMin *
        (1 - Real.exp (-alphaMin * (t - segLeft tPickup σ.tStar k))) ≤ DT ^ 2 / alphaMin ^ 2 := by
      rw [div_div, ← sq]
      exact mul_le_of_le_one_right (by positivity)
        (by linarith [Real.exp_pos (-alphaMin * (t - segLeft tPickup σ.tStar k))])
    linarith
  let M_sq : ℝ := ∑ i : Fin N,
    ((epsT_seg ⟨0, Nat.succ_pos F⟩ i tPickup ^ 2 + DT ^ 2 / alphaMin ^ 2) +
      cStep / (1 - rhoHalf))
  have hM_sq : 0 ≤ M_sq := Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨Real.sqrt M_sq, Real.sqrt_nonneg _, fun m ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.norm_eq_abs, sq_abs]
  have hPerAgent : ∀ i : segSurvivorSet N F σ.tStar σ.iStar m.castSucc,
      epsT_seg m.castSucc i.1 (σ.tStar m) ^ 2 ≤
        (epsT_seg ⟨0, Nat.succ_pos F⟩ i.1 tPickup ^ 2 + DT ^ 2 / alphaMin ^ 2) +
          cStep / (1 - rhoHalf) := by
    intro ⟨i, hiM⟩
    have hiAll : ∀ (n : ℕ) (hn : n ≤ m.1),
        i ∈ segSurvivorSet N F σ.tStar σ.iStar ⟨n, by omega⟩ := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hnPos
      · change i ∈ segSurvivorSet N F σ.tStar σ.iStar 0
        rw [segSurvivorSet_zero]; exact Finset.mem_univ _
      · have hmPos : 0 < m.1 := lt_of_lt_of_le hnPos hn
        rw [segSurvivorSet_of_pos (by simp [hmPos])] at hiM
        rw [segSurvivorSet_of_pos hnPos]
        rw [mem_survivorSetAt_iff] at hiM ⊢
        intro j hj
        exact hiM j (hj.trans (σ.htMono.monotone (Fin.mk_le_mk.mpr (by
          simp only [Fin.val_castSucc]; omega))))
    let u : ℕ → ℝ := fun n ↦
      if h : n ≤ m.1 then epsT_seg ⟨n, by omega⟩ i (σ.tStar ⟨n, by omega⟩) ^ 2 else 0
    have hRec : ∀ n, n + 1 < m.1 + 1 → u (n + 1) ≤ rhoHalf * u n + cStep := by
      intro n hn
      have hn1 : n + 1 ≤ m.1 := Nat.lt_succ_iff.mp hn
      have hn0 : n ≤ m.1 := Nat.le_of_succ_le hn1
      simp only [u, hn1, hn0, ↓reduceDIte]
      let fn : Fin F := ⟨n, by omega⟩
      have hiSucc : i ∈ segSurvivorSet N F σ.tStar σ.iStar fn.succ := hiAll (n + 1) hn1
      have hRightLt : n + 1 < F := Nat.lt_of_le_of_lt hn1 m.isLt
      have hRightEq : segRight T σ.tStar fn.succ = σ.tStar ⟨n + 1, hRightLt⟩ :=
        segRight_of_lt (by simpa [fn] using hRightLt)
      have hDecay := hSegDecay fn.succ i hiSucc (σ.tStar ⟨n + 1, by omega⟩)
        ⟨by rw [segLeft_succ]; exact (σ.htMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))).le,
          hRightEq.ge⟩
      rw [segLeft_succ] at hDecay
      have hDwell := σ.hDwell ⟨n, by omega⟩
      dsimp at hDwell
      have hExpLe : Real.exp (-alphaMin * (σ.tStar ⟨n + 1, by omega⟩ - σ.tStar fn)) ≤ rhoT :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hJumpSq : epsT_seg fn.succ i (σ.tStar fn) ^ 2 ≤
          (1 + delta0) * epsT_seg fn.castSucc i (σ.tStar fn) ^ 2 + (1 + 1 / delta0) * Bf ^ 2 := by
        rw [hEpsTJump fn i hiSucc]
        have hYoung : (epsT_seg fn.castSucc i (σ.tStar fn) - bf fn i) ^ 2 ≤
            (1 + delta0) * epsT_seg fn.castSucc i (σ.tStar fn) ^ 2 +
              (1 + 1 / delta0) * bf fn i ^ 2 := by
          have hSq : 0 ≤ (Real.sqrt delta0 * epsT_seg fn.castSucc i (σ.tStar fn) +
              bf fn i / Real.sqrt delta0) ^ 2 := sq_nonneg _
          have hId : (Real.sqrt delta0 * epsT_seg fn.castSucc i (σ.tStar fn) +
              bf fn i / Real.sqrt delta0) ^ 2 =
              (1 + delta0) * epsT_seg fn.castSucc i (σ.tStar fn) ^ 2 +
                (1 + 1 / delta0) * bf fn i ^ 2 -
                (epsT_seg fn.castSucc i (σ.tStar fn) - bf fn i) ^ 2 := by
            rw [add_sq, mul_pow, div_pow, Real.sq_sqrt hDelta0Pos.le]
            field_simp [(Real.sqrt_pos.mpr hDelta0Pos).ne']
            ring
          linarith
        have hBfAbs := abs_le.mp (hBfBound fn i hiSucc)
        have hBfSq : bf fn i ^ 2 ≤ Bf ^ 2 := sq_le_sq' (by linarith) hBfAbs.2
        have hPos1 : 0 ≤ 1 + 1 / delta0 := by positivity
        nlinarith
      have hMul1 : epsT_seg fn.succ i (σ.tStar fn) ^ 2 *
          Real.exp (-alphaMin * (σ.tStar ⟨n + 1, by omega⟩ - σ.tStar fn)) ≤
          ((1 + delta0) * epsT_seg fn.castSucc i (σ.tStar fn) ^ 2 +
            (1 + 1 / delta0) * Bf ^ 2) * rhoT :=
        mul_le_mul hJumpSq hExpLe (Real.exp_pos _).le (by positivity)
      calc epsT_seg ⟨n + 1, by omega⟩ i (σ.tStar ⟨n + 1, by omega⟩) ^ 2
          ≤ epsT_seg fn.succ i (σ.tStar fn) ^ 2 *
              Real.exp (-alphaMin * (σ.tStar ⟨n + 1, by omega⟩ - σ.tStar fn)) +
              DT ^ 2 / alphaMin ^ 2 := hDecay
        _ ≤ ((1 + delta0) * epsT_seg fn.castSucc i (σ.tStar fn) ^ 2 +
              (1 + 1 / delta0) * Bf ^ 2) * rhoT + DT ^ 2 / alphaMin ^ 2 := by linarith
        _ = rhoHalf * epsT_seg ⟨n, by omega⟩ i (σ.tStar ⟨n, by omega⟩) ^ 2 + cStep := by
            rw [← hMulRho]; dsimp [cStep, fn]; ring
    have hu0Nonneg : 0 ≤ u 0 := by
      have h0 : 0 ≤ m.1 := Nat.zero_le m.1
      simp only [u, h0, ↓reduceDIte]
      exact sq_nonneg _
    have hUnif := (multiFault_lyapunov_uniform_bound (m.1 + 1) u hRhoHalf0 hRhoHalf1
      hu0Nonneg hcStep hRec m.1 (Nat.lt_succ_self m.1)).2
    have hmLe : m.1 ≤ m.1 := le_rfl
    have h0Le : 0 ≤ m.1 := Nat.zero_le m.1
    simp only [u, hmLe, h0Le, ↓reduceDIte] at hUnif
    change epsT_seg m.castSucc i (σ.tStar m) ^ 2 ≤
      epsT_seg ⟨0, Nat.succ_pos F⟩ i (σ.tStar ⟨0, Nat.lt_of_le_of_lt h0Le m.isLt⟩) ^ 2 +
        cStep / (1 - rhoHalf) at hUnif
    have hDec0 := hSegDecay ⟨0, Nat.succ_pos F⟩ i (hiAll 0 h0Le) (σ.tStar ⟨0, by omega⟩)
      ⟨by change segLeft tPickup σ.tStar 0 ≤ _
          rw [segLeft_zero]; exact (hHorizPos (Nat.lt_of_le_of_lt h0Le m.isLt)).1.le,
        by rw [segRight_of_lt (Nat.lt_of_le_of_lt h0Le m.isLt)]⟩
    have hExp0 : Real.exp (-alphaMin * (σ.tStar ⟨0, by omega⟩ - tPickup)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have h1 := (hHorizPos (Nat.lt_of_le_of_lt h0Le m.isLt)).1
        nlinarith)
    have hU0Le : epsT_seg ⟨0, Nat.succ_pos F⟩ i (σ.tStar ⟨0, by omega⟩) ^ 2 ≤
        epsT_seg ⟨0, Nat.succ_pos F⟩ i tPickup ^ 2 + DT ^ 2 / alphaMin ^ 2 := by
      have hL0 : segLeft tPickup σ.tStar ⟨0, Nat.succ_pos F⟩ = tPickup := rfl
      rw [hL0] at hDec0
      nlinarith [sq_nonneg (epsT_seg ⟨0, Nat.succ_pos F⟩ i tPickup)]
    linarith
  let f : Fin N → ℝ := fun i ↦
    (epsT_seg ⟨0, Nat.succ_pos F⟩ i tPickup ^ 2 + DT ^ 2 / alphaMin ^ 2) +
      cStep / (1 - rhoHalf)
  let emb : segSurvivorSet N F σ.tStar σ.iStar m.castSucc ↪ Fin N :=
    ⟨Subtype.val, Subtype.val_injective⟩
  calc ∑ i : segSurvivorSet N F σ.tStar σ.iStar m.castSucc,
          epsT_seg m.castSucc i.1 (σ.tStar m) ^ 2
      ≤ ∑ i : segSurvivorSet N F σ.tStar σ.iStar m.castSucc, f i.1 :=
        Finset.sum_le_sum fun i _ ↦ hPerAgent i
    _ = ∑ i ∈ Finset.univ.map emb, f i := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ i : Fin N, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ ↦ by dsimp [f]; positivity

/-- Single-agent composite Lyapunov derivative bound on an open inter-fault interval under the
cable-tilt ceiling `|thetaVal| ≤ thetaCMax`, 2D horizontal slot-shift rate `|sDot0|, |sDot1| ≤
cFloor`, and practical geometric/reference floor `cFloor ≥ 0`. -/
theorem singleAgent_lyapunov_deriv_le
    {aZ bZ dZ aXY bXY dXY alphaMin alphaT wZ wXY kappaV cW cQ cEta cTilt cFloor kFloor cCommon
      gZ gXY wBound qBound eta thetaCMax fMax ep0 ep1 ep2 ev0 ev1 ev2 epsT vZ' vX' vY'
      sDot0 sDot1 dZVal dXVal dYVal dTVal wDNorm wPNorm TNorm thetaVal : ℝ}
    (hwZ : 0 < wZ) (hwXY : 0 < wXY) (hKappa : 0 < kappaV) (hAlpha : 0 < alphaMin)
    (hAT : alphaMin ≤ alphaT) (hgZ : 0 < gZ) (hgXY : 0 < gXY)
    (hcW : 0 ≤ cW) (hcTilt : 0 ≤ cTilt) (hcFloor : 0 ≤ cFloor)
    (hkFloor : kFloor = cFloor + cTilt * fMax * (1 - Real.cos thetaCMax))
    (hcCommon : cCommon = 4 * (wZ * gZ + 4 * wXY * gXY + kappaV / (2 * alphaMin)))
    (hThetaMax : thetaCMax ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hTNonneg : 0 ≤ TNorm) (hTLe : TNorm ≤ fMax)
    (hTiltAbs : |thetaVal| ≤ thetaCMax)
    (hw1 : wDNorm ≤ wBound) (hw2 : wPNorm ≤ wBound)
    (hZLe : vZ' ≤
      -alphaMin * droneChannelLyapunov (symmMatrix2 aZ bZ dZ) ep2 ev2 + gZ * |dZVal| ^ 2)
    (hXLe : vX' ≤
      -alphaMin * droneChannelLyapunov (symmMatrix2 aXY bXY dXY) ep0 ev0 +
        gXY * (|sDot0| ^ 2 + |dXVal| ^ 2))
    (hYLe : vY' ≤
      -alphaMin * droneChannelLyapunov (symmMatrix2 aXY bXY dXY) ep1 ev1 +
        gXY * (|sDot1| ^ 2 + |dYVal| ^ 2))
    (hsDot0 : |sDot0| ≤ cW * (wDNorm + wPNorm) + cQ * qBound + cEta * eta + cFloor)
    (hsDot1 : |sDot1| ≤ cW * (wDNorm + wPNorm) + cQ * qBound + cEta * eta + cFloor)
    (hdZ : |dZVal| ≤ cW * (wDNorm + wPNorm) + cQ * qBound + cEta * eta + cFloor +
      cTilt * (TNorm * (1 - Real.cos thetaVal)))
    (hdX : |dXVal| ≤ cW * (wDNorm + wPNorm) + cQ * qBound + cEta * eta + cFloor)
    (hdY : |dYVal| ≤ cW * (wDNorm + wPNorm) + cQ * qBound + cEta * eta + cFloor)
    (hdT : |dTVal| ≤ cW * (wDNorm + wPNorm) + cQ * qBound + cEta * eta + cFloor) :
    wZ * vZ' + wXY * (vX' + vY') + kappaV * epsT * (-alphaT * epsT + dTVal) ≤
      -alphaMin * ((wZ * droneChannelLyapunov (symmMatrix2 aZ bZ dZ) ep2 ev2 +
        wXY * (droneChannelLyapunov (symmMatrix2 aXY bXY dXY) ep0 ev0 +
          droneChannelLyapunov (symmMatrix2 aXY bXY dXY) ep1 ev1)) +
        (kappaV / 2) * epsT ^ 2) +
      cCommon * ((2 * cW) ^ 2 * wBound ^ 2 + cQ ^ 2 * qBound ^ 2 +
        cEta ^ 2 * eta ^ 2 + kFloor ^ 2) := by
  have hTLe' := tension_channel_deriv_le hKappa hAlpha hAT (epsT := epsT) (dT := dTVal)
  have hCancel := tension_cancellation_residual_bound hTNonneg hTiltAbs hThetaMax
  have hOneSubNn : 0 ≤ 1 - Real.cos thetaCMax := sub_nonneg.mpr (Real.cos_le_one thetaCMax)
  have hTiltMax : TNorm * (1 - Real.cos thetaVal) ≤ fMax * (1 - Real.cos thetaCMax) :=
    hCancel.2.trans (mul_le_mul_of_nonneg_right hTLe hOneSubNn)
  have hkTiltNn : 0 ≤ cTilt * fMax * (1 - Real.cos thetaCMax) :=
    mul_nonneg (mul_nonneg hcTilt (hTNonneg.trans hTLe)) hOneSubNn
  have hkFloorNn : 0 ≤ kFloor := by rw [hkFloor]; linarith
  set B := (2 * cW) * wBound + cQ * qBound + cEta * eta + kFloor
  have hWindLe : cW * (wDNorm + wPNorm) ≤ (2 * cW) * wBound := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) hcW
    linarith
  have hdZBd : |dZVal| ≤ B := by
    have hMul := mul_le_mul_of_nonneg_left hTiltMax hcTilt
    dsimp [B]; rw [hkFloor]; linarith
  have hs0Bd : |sDot0| ≤ B := by dsimp [B]; rw [hkFloor]; linarith
  have hs1Bd : |sDot1| ≤ B := by dsimp [B]; rw [hkFloor]; linarith
  have hdXBd : |dXVal| ≤ B := by dsimp [B]; rw [hkFloor]; linarith
  have hdYBd : |dYVal| ≤ B := by dsimp [B]; rw [hkFloor]; linarith
  have hdTBd : |dTVal| ≤ B := by dsimp [B]; rw [hkFloor]; linarith
  have hBSq : B ^ 2 ≤
      4 * ((2 * cW) ^ 2 * wBound ^ 2 + cQ ^ 2 * qBound ^ 2 + cEta ^ 2 * eta ^ 2 + kFloor ^ 2) := by
    dsimp [B]
    have hId :
        4 * ((2 * cW) ^ 2 * wBound ^ 2 + cQ ^ 2 * qBound ^ 2 + cEta ^ 2 * eta ^ 2 + kFloor ^ 2) -
        ((2 * cW) * wBound + cQ * qBound + cEta * eta + kFloor) ^ 2 =
        ((2 * cW) * wBound - cQ * qBound) ^ 2 +
        ((2 * cW) * wBound - cEta * eta) ^ 2 +
        ((2 * cW) * wBound - kFloor) ^ 2 +
        (cQ * qBound - cEta * eta) ^ 2 +
        (cQ * qBound - kFloor) ^ 2 +
        (cEta * eta - kFloor) ^ 2 := by ring
    linarith [sq_nonneg ((2 * cW) * wBound - cQ * qBound),
      sq_nonneg ((2 * cW) * wBound - cEta * eta),
      sq_nonneg ((2 * cW) * wBound - kFloor),
      sq_nonneg (cQ * qBound - cEta * eta),
      sq_nonneg (cQ * qBound - kFloor),
      sq_nonneg (cEta * eta - kFloor)]
  have hs0Sq : |sDot0| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg sDot0]) hs0Bd
  have hs1Sq : |sDot1| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg sDot1]) hs1Bd
  have hdZSq : |dZVal| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg dZVal]) hdZBd
  have hdXSq : |dXVal| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg dXVal]) hdXBd
  have hdYSq : |dYVal| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg dYVal]) hdYBd
  have hdTSq : |dTVal| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg dTVal]) hdTBd
  have hG1 : 0 < wZ * gZ := mul_pos hwZ hgZ
  have hG2 : 0 < wXY * gXY := mul_pos hwXY hgXY
  have hG3 : 0 < kappaV / (2 * alphaMin) := div_pos hKappa (mul_pos two_pos hAlpha)
  have hDistSum : wZ * gZ * |dZVal| ^ 2 +
      wXY * (gXY * (|sDot0| ^ 2 + |dXVal| ^ 2) + gXY * (|sDot1| ^ 2 + |dYVal| ^ 2)) +
      (kappaV / (2 * alphaMin)) * |dTVal| ^ 2 ≤
      cCommon * ((2 * cW) ^ 2 * wBound ^ 2 + cQ ^ 2 * qBound ^ 2 +
        cEta ^ 2 * eta ^ 2 + kFloor ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hdZSq hG1.le
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hs0Sq hdXSq) hG2.le
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hs1Sq hdYSq) hG2.le
    have h4 := mul_le_mul_of_nonneg_left hdTSq hG3.le
    have h5 := mul_le_mul_of_nonneg_left hBSq (by positivity :
      0 ≤ wZ * gZ + 4 * wXY * gXY + kappaV / (2 * alphaMin))
    rw [hcCommon]
    linarith
  have hWZ := mul_le_mul_of_nonneg_left hZLe hwZ.le
  have hWXY := mul_le_mul_of_nonneg_left (add_le_add hXLe hYLe) hwXY.le
  linarith

/-- Modal-channel quadratic ISS inequality with general 2D forcing `![d0 t, d1 t]` (accounting for
both anti-swing slot-shift velocity `d0` and acceleration forcing `d1`). -/
theorem modal_channel_iss_2d_aux {kp kd : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    (hover : 4 * kp < kd ^ 2) {ζ : ℝ → Fin 2 → ℝ} {d0 d1 : ℝ → ℝ} {t v' : ℝ}
    (hζd : HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t + ![d0 t, d1 t]) t)
    (hVd : HasDerivAt (fun s ↦ droneChannelLyapunov (modalLyapunovP kp kd) (ζ s 0) (ζ s 1)) v' t) :
    v' ≤ -modalDecayRate kp kd *
      droneChannelLyapunov (modalLyapunovP kp kd) (ζ t 0) (ζ t 1) +
      ((kd ^ 2 + 2) / modalDecayRate kp kd) * (|d0 t| ^ 2 + |d1 t| ^ 2) := by
  obtain ⟨_, _, hαPos⟩ := modalLyapunovP_posDef_and_rate_pos hkp hkd hover
  set α := modalDecayRate kp kd
  set σ := Real.sqrt (kd ^ 2 - 4 * kp)
  have hσNonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hσSq : σ ^ 2 = kd ^ 2 - 4 * kp := Real.sq_sqrt (by linarith)
  set z1 : ℝ := ((kd + σ) / 2) * ζ t 0 + ζ t 1
  set z2 : ℝ := ((kd - σ) / 2) * ζ t 0 + ζ t 1
  set f1 : ℝ := ((kd + σ) / 2) * d0 t + d1 t
  set f2 : ℝ := ((kd - σ) / 2) * d0 t + d1 t
  have hVeq : droneChannelLyapunov (modalLyapunovP kp kd) (ζ t 0) (ζ t 1) =
      (1 / 2 : ℝ) * (z1 ^ 2 + z2 ^ 2) := by
    rw [droneChannelLyapunov_def, modalLyapunovP_def, dotProduct_symmMatrix2_eq]
    dsimp only [z1, z2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(ζ t 0 ^ 2 / 4) * hσSq
  have hMv : companionMatrix2 kp kd *ᵥ ζ t + ![d0 t, d1 t] =
      ![ζ t 1 + d0 t, -kp * ζ t 0 - kd * ζ t 1 + d1 t] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hv'eq : v' = -α * z1 ^ 2 - ((kd + σ) / 2) * z2 ^ 2 + z1 * f1 + z2 * f2 := by
    have hDer := hasDerivAt_droneChannelLyapunov (a := kd ^ 2 - 2 * kp) (b := kd) (d := 2) hζd
    have hEqP : symmMatrix2 (kd ^ 2 - 2 * kp) kd 2 = modalLyapunovP kp kd := rfl
    rw [hEqP] at hDer
    rw [HasDerivAt.unique hVd hDer, hMv]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      modalLyapunovP_apply_00, modalLyapunovP_apply_01, modalLyapunovP_apply_10,
      modalLyapunovP_apply_11, α, modalDecayRate_def, z1, z2, f1, f2]
    linear_combination (-(kd * ζ t 0 ^ 2 / 4) - ζ t 0 * ζ t 1 - ζ t 0 * d0 t / 2) * hσSq
  have hStep1 : -α * z1 ^ 2 - ((kd + σ) / 2) * z2 ^ 2 + z1 * f1 + z2 * f2 ≤
      -α * ((1 / 2 : ℝ) * (z1 ^ 2 + z2 ^ 2)) + (1 / (2 * α)) * (f1 ^ 2 + f2 ^ 2) := by
    have hKd : kd + σ = 2 * α + 2 * σ := by simp only [α, modalDecayRate_def, σ]; ring
    have hId : (-α * ((1 / 2 : ℝ) * (z1 ^ 2 + z2 ^ 2)) + (1 / (2 * α)) * (f1 ^ 2 + f2 ^ 2)) -
        (-α * z1 ^ 2 - ((kd + σ) / 2) * z2 ^ 2 + z1 * f1 + z2 * f2) =
        (1 / (2 * α)) * (α * z1 - f1) ^ 2 + σ * z2 ^ 2 + (1 / (2 * α)) * (α * z2 - f2) ^ 2 := by
      rw [hKd]; field_simp [hαPos.ne']; ring
    have hNn : 0 ≤ (1 / (2 * α)) * (α * z1 - f1) ^ 2 + σ * z2 ^ 2 +
        (1 / (2 * α)) * (α * z2 - f2) ^ 2 :=
      add_nonneg (add_nonneg (by positivity) (mul_nonneg hσNonneg (sq_nonneg z2))) (by positivity)
    linarith
  have hfSq : f1 ^ 2 + f2 ^ 2 ≤ 2 * (kd ^ 2 + 2) * (|d0 t| ^ 2 + |d1 t| ^ 2) := by
    rw [sq_abs, sq_abs]
    have h1 : f1 ^ 2 ≤ 2 * (((kd + σ) / 2) ^ 2 * d0 t ^ 2 + d1 t ^ 2) := by
      dsimp [f1]; linarith [sq_nonneg (((kd + σ) / 2) * d0 t - d1 t)]
    have h2 : f2 ^ 2 ≤ 2 * (((kd - σ) / 2) ^ 2 * d0 t ^ 2 + d1 t ^ 2) := by
      dsimp [f2]; linarith [sq_nonneg (((kd - σ) / 2) * d0 t - d1 t)]
    have hSumCoeff : ((kd + σ) / 2) ^ 2 + ((kd - σ) / 2) ^ 2 = kd ^ 2 - 2 * kp := by
      linear_combination hσSq / 2
    have hCoeffLe : kd ^ 2 - 2 * kp ≤ kd ^ 2 + 2 := by linarith
    nlinarith [sq_nonneg (d0 t), sq_nonneg (d1 t)]
  have hDivLe : (1 / (2 * α)) * (f1 ^ 2 + f2 ^ 2) ≤
      ((kd ^ 2 + 2) / α) * (|d0 t| ^ 2 + |d1 t| ^ 2) := by
    have hMul := mul_le_mul_of_nonneg_left hfSq (by positivity : 0 ≤ 1 / (2 * α))
    refine hMul.trans_eq ?_
    field_simp [hαPos.ne']
  rw [hVeq, hv'eq]
  linarith

/-- Modal-channel quadratic ISS inequality on an open inter-fault interval. -/
theorem modal_channel_iss_aux {kp kd : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    (hover : 4 * kp < kd ^ 2) {ζ : ℝ → Fin 2 → ℝ} {d : ℝ → ℝ} {t v' : ℝ}
    (hζd : HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t + ![0, d t]) t)
    (hVd : HasDerivAt (fun s ↦ droneChannelLyapunov (modalLyapunovP kp kd) (ζ s 0) (ζ s 1)) v' t) :
    v' ≤ -modalDecayRate kp kd *
      droneChannelLyapunov (modalLyapunovP kp kd) (ζ t 0) (ζ t 1) +
      (1 / modalDecayRate kp kd) * |d t| ^ 2 := by
  obtain ⟨_, _, hαPos⟩ := modalLyapunovP_posDef_and_rate_pos hkp hkd hover
  set α := modalDecayRate kp kd
  set σ := Real.sqrt (kd ^ 2 - 4 * kp)
  have hσNonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hσSq : σ ^ 2 = kd ^ 2 - 4 * kp := Real.sq_sqrt (by linarith)
  set z1 : ℝ := ((kd + σ) / 2) * ζ t 0 + ζ t 1
  set z2 : ℝ := ((kd - σ) / 2) * ζ t 0 + ζ t 1
  have hVeq : droneChannelLyapunov (modalLyapunovP kp kd) (ζ t 0) (ζ t 1) =
      (1 / 2 : ℝ) * (z1 ^ 2 + z2 ^ 2) := by
    rw [droneChannelLyapunov_def, modalLyapunovP_def, dotProduct_symmMatrix2_eq]
    dsimp only [z1, z2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(ζ t 0 ^ 2 / 4) * hσSq
  have hMv : companionMatrix2 kp kd *ᵥ ζ t + ![0, d t] =
      ![ζ t 1, -kp * ζ t 0 - kd * ζ t 1 + d t] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hv'eq : v' = -α * z1 ^ 2 - ((kd + σ) / 2) * z2 ^ 2 + (z1 + z2) * d t := by
    have hDer := hasDerivAt_droneChannelLyapunov (a := kd ^ 2 - 2 * kp) (b := kd) (d := 2) hζd
    have hEqP : symmMatrix2 (kd ^ 2 - 2 * kp) kd 2 = modalLyapunovP kp kd := rfl
    rw [hEqP] at hDer
    rw [HasDerivAt.unique hVd hDer, hMv]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      modalLyapunovP_apply_00, modalLyapunovP_apply_01, modalLyapunovP_apply_10,
      modalLyapunovP_apply_11, α, modalDecayRate_def, z1, z2, σ]
    linear_combination (-(kd * ζ t 0 ^ 2 / 4) - ζ t 0 * ζ t 1) * hσSq
  have hDiff : (-α * ((1 / 2 : ℝ) * (z1 ^ 2 + z2 ^ 2)) + (1 / α) * |d t| ^ 2) -
      (-α * z1 ^ 2 - ((kd + σ) / 2) * z2 ^ 2 + (z1 + z2) * d t) =
      (1 / (2 * α)) * (α * z1 - d t) ^ 2 +
        σ * z2 ^ 2 + (1 / (2 * α)) * (α * z2 - d t) ^ 2 := by
    have hKd : kd + σ = 2 * α + 2 * σ := by simp only [α, modalDecayRate_def, σ]; ring
    have hDiv1 : (1 / (2 * α)) * (α * z1 - d t) ^ 2 =
        (α / 2) * z1 ^ 2 - z1 * d t + (1 / (2 * α)) * d t ^ 2 := by
      field_simp [hαPos.ne']; ring
    have hDiv2 : σ * z2 ^ 2 + (1 / (2 * α)) * (α * z2 - d t) ^ 2 =
        (α / 2 + σ) * z2 ^ 2 - z2 * d t + (1 / (2 * α)) * d t ^ 2 := by
      field_simp [hαPos.ne']; ring
    have hDiv3 : (1 / α) * d t ^ 2 = (1 / (2 * α)) * d t ^ 2 + (1 / (2 * α)) * d t ^ 2 := by
      field_simp [hαPos.ne']; ring
    rw [hKd, sq_abs]
    rw [add_assoc _ (σ * z2 ^ 2) _, hDiv2, hDiv1, hDiv3]
    ring
  have hNonneg : 0 ≤ (1 / (2 * α)) * (α * z1 - d t) ^ 2 +
      σ * z2 ^ 2 + (1 / (2 * α)) * (α * z2 - d t) ^ 2 := by
    have h2 : 0 ≤ (1 / (2 * α)) * (α * z1 - d t) ^ 2 := by positivity
    have h3 : 0 ≤ σ * z2 ^ 2 := mul_nonneg hσNonneg (sq_nonneg z2)
    have h4 : 0 ≤ (1 / (2 * α)) * (α * z2 - d t) ^ 2 := by positivity
    linarith
  rw [hVeq]
  linarith

/-- Companion-matrix quadratic ISS inequality with general 2D forcing `![d0 t, d1 t]`. -/
theorem companion_channel_iss_2d_aux {kp kd ε : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {ζ : ℝ → Fin 2 → ℝ} {d0 d1 : ℝ → ℝ} {t v' : ℝ}
    (hζd : HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t + ![d0 t, d1 t]) t)
    (hVd : HasDerivAt (fun s ↦ droneChannelLyapunov (lyapunovMatrix2 kp kd) (ζ s 0) (ζ s 1)) v' t) :
    let P := lyapunovMatrix2 kp kd
    v' ≤ -((1 - ε) / lyapunovMaxEig2 kp kd) *
      droneChannelLyapunov P (ζ t 0) (ζ t 1) +
      ((P 0 0 ^ 2 + 2 * P 0 1 ^ 2 + P 1 1 ^ 2) / ε) * (|d0 t| ^ 2 + |d1 t| ^ 2) := by
  intro P
  obtain ⟨hLamPos, _⟩ := lyapunovMaxEig2_pos_and_lt_trace hkp hkd
  have hQuad : 2 * droneChannelLyapunov P (ζ t 0) (ζ t 1) ≤
      lyapunovMaxEig2 kp kd * (ζ t 0 ^ 2 + ζ t 1 ^ 2) := by
    have hRaw := symmMatrix2_quadratic_le_maxEig (P 0 0) (P 0 1) (P 1 1) (ζ t)
    have hEqP : symmMatrix2 (P 0 0) (P 0 1) (P 1 1) = P := rfl
    have hEigEq : symmMatrix2MaxEig (P 0 0) (P 0 1) (P 1 1) = lyapunovMaxEig2 kp kd := rfl
    have hVecEq : ![ζ t 0, ζ t 1] = ζ t := by ext i; fin_cases i <;> rfl
    rw [droneChannelLyapunov_def, hVecEq, ← hEqP]
    rw [hEigEq] at hRaw
    linarith [hRaw]
  have hv'eq : v' = -(1 / 2 : ℝ) * (ζ t 0 ^ 2 + ζ t 1 ^ 2) +
      ζ t 0 * (P 0 0 * d0 t + P 0 1 * d1 t) + ζ t 1 * (P 0 1 * d0 t + P 1 1 * d1 t) := by
    have hDer := hasDerivAt_droneChannelLyapunov (a := P 0 0) (b := P 0 1) (d := P 1 1) hζd
    have hEqP : symmMatrix2 (P 0 0) (P 0 1) (P 1 1) = P := rfl
    have hMv : companionMatrix2 kp kd *ᵥ ζ t + ![d0 t, d1 t] =
        ![ζ t 1 + d0 t, -kp * ζ t 0 - kd * ζ t 1 + d1 t] := by
      ext i; fin_cases i <;> simp [companionMatrix2_def, mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hEqP] at hDer
    rw [HasDerivAt.unique hVd hDer, hMv]
    simp only [P, lyapunovMatrix2_def, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, symmMatrix2_apply_00, symmMatrix2_apply_01, symmMatrix2_apply_10,
      symmMatrix2_apply_11]
    field_simp [hkp.ne', hkd.ne']
    ring
  have hDecayPart : ((1 - ε) / lyapunovMaxEig2 kp kd) *
      droneChannelLyapunov P (ζ t 0) (ζ t 1) ≤ ((1 - ε) / 2) * (ζ t 0 ^ 2 + ζ t 1 ^ 2) := by
    have hOneSub : 0 < 1 - ε := sub_pos.mpr hε.2
    rw [div_mul_eq_mul_div, div_le_iff₀ hLamPos]
    nlinarith
  set w0 := P 0 0 * d0 t + P 0 1 * d1 t
  set w1 := P 0 1 * d0 t + P 1 1 * d1 t
  have hYoung : ζ t 0 * w0 + ζ t 1 * w1 - (ε / 2) * (ζ t 0 ^ 2 + ζ t 1 ^ 2) ≤
      (1 / (2 * ε)) * (w0 ^ 2 + w1 ^ 2) := by
    have hDiff : (1 / (2 * ε)) * (w0 ^ 2 + w1 ^ 2) -
        (ζ t 0 * w0 + ζ t 1 * w1 - (ε / 2) * (ζ t 0 ^ 2 + ζ t 1 ^ 2)) =
        (1 / (2 * ε)) * ((ε * ζ t 0 - w0) ^ 2 + (ε * ζ t 1 - w1) ^ 2) := by
      field_simp [hε.1.ne']; ring
    have hEps : 0 < ε := hε.1
    linarith [show 0 ≤ (1 / (2 * ε)) * ((ε * ζ t 0 - w0) ^ 2 + (ε * ζ t 1 - w1) ^ 2) by positivity]
  have hwSq : w0 ^ 2 + w1 ^ 2 ≤
      2 * (P 0 0 ^ 2 + 2 * P 0 1 ^ 2 + P 1 1 ^ 2) * (|d0 t| ^ 2 + |d1 t| ^ 2) := by
    rw [sq_abs, sq_abs]
    have h0 : w0 ^ 2 ≤ 2 * (P 0 0 ^ 2 * d0 t ^ 2 + P 0 1 ^ 2 * d1 t ^ 2) := by
      dsimp [w0]; linarith [sq_nonneg (P 0 0 * d0 t - P 0 1 * d1 t)]
    have h1 : w1 ^ 2 ≤ 2 * (P 0 1 ^ 2 * d0 t ^ 2 + P 1 1 ^ 2 * d1 t ^ 2) := by
      dsimp [w1]; linarith [sq_nonneg (P 0 1 * d0 t - P 1 1 * d1 t)]
    nlinarith [sq_nonneg (P 0 0), sq_nonneg (P 0 1), sq_nonneg (P 1 1),
      sq_nonneg (d0 t), sq_nonneg (d1 t)]
  have hEps : 0 < ε := hε.1
  have hDiv : (1 / (2 * ε)) * (w0 ^ 2 + w1 ^ 2) ≤
      ((P 0 0 ^ 2 + 2 * P 0 1 ^ 2 + P 1 1 ^ 2) / ε) * (|d0 t| ^ 2 + |d1 t| ^ 2) := by
    have hMul := mul_le_mul_of_nonneg_left hwSq (by positivity : 0 ≤ 1 / (2 * ε))
    refine hMul.trans_eq ?_
    field_simp [hEps.ne']
  linarith

/-- Companion-matrix quadratic ISS inequality on an open inter-fault interval. -/
theorem companion_channel_iss_aux {kp kd ε : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {ζ : ℝ → Fin 2 → ℝ} {d : ℝ → ℝ} {t v' : ℝ}
    (hζd : HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t + ![0, d t]) t)
    (hVd : HasDerivAt (fun s ↦ droneChannelLyapunov (lyapunovMatrix2 kp kd) (ζ s 0) (ζ s 1)) v' t) :
    v' ≤ -((1 - ε) / lyapunovMaxEig2 kp kd) *
      droneChannelLyapunov (lyapunovMatrix2 kp kd) (ζ t 0) (ζ t 1) +
      ((lyapunovMatrix2 kp kd 0 1 ^ 2 + lyapunovMatrix2 kp kd 1 1 ^ 2) / (2 * ε)) * |d t| ^ 2 := by
  obtain ⟨hLamPos, _⟩ := lyapunovMaxEig2_pos_and_lt_trace hkp hkd
  let P := lyapunovMatrix2 kp kd
  have hQuad : 2 * droneChannelLyapunov P (ζ t 0) (ζ t 1) ≤
      lyapunovMaxEig2 kp kd * (ζ t 0 ^ 2 + ζ t 1 ^ 2) := by
    have hRaw := symmMatrix2_quadratic_le_maxEig (P 0 0) (P 0 1) (P 1 1) (ζ t)
    have hEqP : symmMatrix2 (P 0 0) (P 0 1) (P 1 1) = P := rfl
    have hEigEq : symmMatrix2MaxEig (P 0 0) (P 0 1) (P 1 1) = lyapunovMaxEig2 kp kd := rfl
    have hVecEq : ![ζ t 0, ζ t 1] = ζ t := by ext i; fin_cases i <;> rfl
    rw [droneChannelLyapunov_def, hVecEq, ← hEqP]
    rw [hEigEq] at hRaw
    linarith [hRaw]
  have hv'eq : v' = -(1 / 2 : ℝ) * (ζ t 0 ^ 2 + ζ t 1 ^ 2) +
      (P 0 1 * ζ t 0 + P 1 1 * ζ t 1) * d t := by
    have hDer := hasDerivAt_droneChannelLyapunov (a := P 0 0) (b := P 0 1) (d := P 1 1) hζd
    have hEqP : symmMatrix2 (P 0 0) (P 0 1) (P 1 1) = P := rfl
    have hMv : companionMatrix2 kp kd *ᵥ ζ t + ![0, d t] =
        ![ζ t 1, -kp * ζ t 0 - kd * ζ t 1 + d t] := by
      ext i; fin_cases i <;> simp [companionMatrix2_def, mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hEqP] at hDer
    rw [HasDerivAt.unique hVd hDer, hMv]
    simp only [P, lyapunovMatrix2_def, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, symmMatrix2_apply_00, symmMatrix2_apply_01, symmMatrix2_apply_10,
      symmMatrix2_apply_11]
    field_simp [hkp.ne', hkd.ne']
    ring
  have hDecayPart : ((1 - ε) / lyapunovMaxEig2 kp kd) *
      droneChannelLyapunov P (ζ t 0) (ζ t 1) ≤ ((1 - ε) / 2) * (ζ t 0 ^ 2 + ζ t 1 ^ 2) := by
    have hOneSub : 0 < 1 - ε := sub_pos.mpr hε.2
    rw [div_mul_eq_mul_div, div_le_iff₀ hLamPos]
    nlinarith
  have hDistPart : (P 0 1 * ζ t 0 + P 1 1 * ζ t 1) * d t - (ε / 2) * (ζ t 0 ^ 2 + ζ t 1 ^ 2) ≤
      ((P 0 1 ^ 2 + P 1 1 ^ 2) / (2 * ε)) * |d t| ^ 2 := by
    rw [sq_abs]
    have hDiff : ((P 0 1 ^ 2 + P 1 1 ^ 2) / (2 * ε)) * d t ^ 2 -
        ((P 0 1 * ζ t 0 + P 1 1 * ζ t 1) * d t - (ε / 2) * (ζ t 0 ^ 2 + ζ t 1 ^ 2)) =
        (1 / (2 * ε)) * ((ε * ζ t 0 - P 0 1 * d t) ^ 2 +
          (ε * ζ t 1 - P 1 1 * d t) ^ 2) := by field_simp [hε.1.ne']; ring
    have hNonneg : 0 ≤ (1 / (2 * ε)) * ((ε * ζ t 0 - P 0 1 * d t) ^ 2 +
        (ε * ζ t 1 - P 1 1 * d t) ^ 2) := by
      have hEps : 0 < ε := hε.1
      positivity
    linarith
  linarith

end TensionAndChannelISS

/-! ### 3. Concrete QP Active-Regime Classifier and Closed-Loop Error ODEs -/

section ClosedLoopODEBridge

/-- Per-axis active saturation face (`0 = lower`, `1 = interior`, `2 = upper`) of `Set.projIcc`. -/
noncomputable def qpAxisActiveRegime (lo hi x : ℝ) : Fin 3 :=
  if x < lo then 0 else if hi < x then 2 else 1

/-- Concrete 3-axis QP box-constraint active regime of `qpClosedFormSol` (instantiating H3 on the
actual closed-loop trajectory without an uninterpreted active-set oracle). -/
noncomputable def qpActiveRegime (wt we aTilt azMin azMax : ℝ)
    (aTarget : EuclideanSpace ℝ (Fin 3)) : Fin 3 × Fin 3 × Fin 3 :=
  let s := qpTrackingWeightRatio wt we
  (qpAxisActiveRegime (-aTilt) aTilt (s * aTarget 0),
    qpAxisActiveRegime (-aTilt) aTilt (s * aTarget 1),
    qpAxisActiveRegime azMin azMax (s * aTarget 2))

@[simp]
lemma qpActiveRegime_def (wt we aTilt azMin azMax : ℝ)
    (aTarget : EuclideanSpace ℝ (Fin 3)) :
    qpActiveRegime wt we aTilt azMin azMax aTarget =
      (qpAxisActiveRegime (-aTilt) aTilt (qpTrackingWeightRatio wt we * aTarget 0),
        qpAxisActiveRegime (-aTilt) aTilt (qpTrackingWeightRatio wt we * aTarget 1),
        qpAxisActiveRegime azMin azMax (qpTrackingWeightRatio wt we * aTarget 2)) := rfl

/-- In the interior box regime, `qpActiveRegime` evaluates identically to `(1, 1, 1)`. -/
theorem qpActiveRegime_eq_interior {wt we aTilt azMin azMax : ℝ}
    {aTarget : EuclideanSpace ℝ (Fin 3)}
    (hx : |qpTrackingWeightRatio wt we * aTarget 0| ≤ aTilt)
    (hy : |qpTrackingWeightRatio wt we * aTarget 1| ≤ aTilt)
    (hzMin : azMin ≤ qpTrackingWeightRatio wt we * aTarget 2)
    (hzMax : qpTrackingWeightRatio wt we * aTarget 2 ≤ azMax) :
    qpActiveRegime wt we aTilt azMin azMax aTarget = (1, 1, 1) := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  dsimp only [qpActiveRegime, qpAxisActiveRegime]
  simp only [not_lt.mpr hx1, not_lt.mpr hx2, not_lt.mpr hy1, not_lt.mpr hy2,
    not_lt.mpr hzMin, not_lt.mpr hzMax, ↓reduceIte]

private lemma euclideanSpace_hasDerivAt_coord {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) (j : Fin 3) :
    HasDerivAt (fun s ↦ f s j) (f' j) t :=
  hasDerivAt_pi.mp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).hasFDerivAt.comp_hasDerivAt
    t hf) j

private lemma companionMatrix2_mulVec_add (kp kd x0 x1 d0 d1 : ℝ) :
    companionMatrix2 kp kd *ᵥ ![x0, x1] + ![d0, d1] = ![x1 + d0, -kp * x0 - kd * x1 + d1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma qpClosedFormSol_eq_scaled_of_interior
    (gains : CascadeGains) (m g T : ℝ) (hm : 0 < m) (hg : 0 < g)
    (ep ev vL : EuclideanSpace ℝ (Fin 3))
    (hQPInt :
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev vL 0
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      |kappaQP * aTarget 0| ≤ qpTiltCeiling g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling g gains.thetaMax ∧
      qpVerticalMin gains.fMin T m g ≤ kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤ qpVerticalMax gains.fMax T m g) :
    qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
      (qpVerticalMin gains.fMin T m g) (qpVerticalMax gains.fMax T m g)
      (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le)
      (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev vL 0) =
      qpTrackingWeightRatio gains.wt gains.we •
        outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
          gains.kSwing ep ev vL 0 := by
  refine qpClosedFormSol_interior_eq (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
    (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le) ?_ ?_ ?_ ?_
  · simpa [qpTrackingWeightRatio_apply] using hQPInt.1
  · simpa [qpTrackingWeightRatio_apply] using hQPInt.2.1
  · simpa [qpTrackingWeightRatio_apply] using hQPInt.2.2.1
  · simpa [qpTrackingWeightRatio_apply] using hQPInt.2.2.2

/-- Exact QP-scaled closed-loop altitude error ODE bridge: in the interior QP regime
(`adStar = κ_QP • aTarget`), `baselineCascadeController` with feed-forward `Tff = T` cancels `T`
identically and yields the exact second-order companion-matrix ODE
`ζ_z' = companionMatrix2 (κ_QP * kpZ) (κ_QP * kdZ) *ᵥ ζ_z + ![0, d_z]` with **zero**
`(1 - κ_QP)` state-error term in `d_z`. -/
theorem closedLoop_altitude_error_ode_qpScaled
    (gains : CascadeGains) (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ)
    (hm : 0 < m) (hg : 0 < g)
    (pRef vRef pDrone vDrone vL Tvec wDrone : ℝ → EuclideanSpace ℝ (Fin 3))
    (att : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (omega : ℝ → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (aRef vDot : EuclideanSpace ℝ (Fin 3)) (theta : ℝ)
    (hPRef : HasDerivAt pRef (vRef t) t) (hVRef : HasDerivAt vRef aRef t)
    (hPDrone : HasDerivAt pDrone (vDrone t) t) (hVDrone : HasDerivAt vDrone vDot t)
    (obs : ℝ → LocalObservation)
    (hObs : ∀ s, obs s = ⟨⟨pDrone s, vDrone s, att s, omega s⟩, cableTension (Tvec s),
      vL s, pRef, vRef⟩)
    (hEOM : IsDroneTranslationalEOM m g vDot
      (baselineCascadeController gains deltaI m g hm hg obs t).1
      (att t) (Tvec t) (wDrone t))
    (hTensZ : Tvec t 2 = cableTension (Tvec t) * Real.cos theta)
    (hQPInt :
      let ep := slotPosError (pRef t) deltaI gains.dRope gains.kSwing gains.sMax (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) 0
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      |kappaQP * aTarget 0| ≤ qpTiltCeiling g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling g gains.thetaMax ∧
      qpVerticalMin gains.fMin (cableTension (Tvec t)) m g ≤ kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤ qpVerticalMax gains.fMax (cableTension (Tvec t)) m g) :
    let ep : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      slotPosError (pRef s) deltaI gains.dRope gains.kSwing gains.sMax (vL s) (pDrone s)
    let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ slotVelError (vRef s) (vDrone s)
    let kappaQP := qpTrackingWeightRatio gains.wt gains.we
    let fCmd := (baselineCascadeController gains deltaI m g hm hg obs t).1
    let dZ : ℝ := aRef 2 - (cableTension (Tvec t) * (1 - Real.cos theta) -
      fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m
    HasDerivAt (fun s ↦ ![ep s 2, ev s 2])
      (companionMatrix2 (kappaQP * gains.kpZ) (kappaQP * gains.kdZ) *ᵥ
        ![ep t 2, ev t 2] + ![0, dZ]) t := by
  intro ep ev kappaQP fCmd dZ
  have hepZ : ∀ s, ep s 2 = pRef s 2 + deltaI 2 + gains.dRope - pDrone s 2 := fun s ↦ by
    simp only [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, unitE3_apply,
      antiSwingShift_z, add_zero]
    norm_num
  have hevZ : ∀ s, ev s 2 = vRef s 2 - vDrone s 2 := fun s ↦ by
    simp only [ev, slotVelError_apply]
  have hDerEpZ : HasDerivAt (fun s ↦ ep s 2) (ev t 2) t := by
    have h1 := (((euclideanSpace_hasDerivAt_coord hPRef 2).add_const (deltaI 2)).add_const
      gains.dRope).sub (euclideanSpace_hasDerivAt_coord hPDrone 2)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hepZ s)).congr_deriv
      (by rw [hevZ])
  have hDerEvZ : HasDerivAt (fun s ↦ ev s 2) (aRef 2 - vDot 2) t :=
    ((euclideanSpace_hasDerivAt_coord hVRef 2).sub
      (euclideanSpace_hasDerivAt_coord hVDrone 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hevZ s)
  have hadStarEq := qpClosedFormSol_eq_scaled_of_interior gains m g (cableTension (Tvec t)) hm hg
    (ep t) (ev t) (vL t) hQPInt
  set adStar := qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
    (qpVerticalMin gains.fMin (cableTension (Tvec t)) m g)
    (qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
    (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
    (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le)
    (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing (ep t) (ev t) (vL t) 0)
  have hadStarZ : adStar 2 = kappaQP * (gains.kpZ * ep t 2 + gains.kdZ * ev t 2) := by
    rw [hadStarEq, PiLp.smul_apply, smul_eq_mul, outerTargetAccel_apply, outerTrackAccel_apply]
    simp [kappaQP]
  have hfCmdEq : fCmd = m * (g + adStar 2) + cableTension (Tvec t) := by
    dsimp [fCmd]
    rw [baselineCascadeController_def]
    dsimp only
    rw [hObs t]
    have hFeas := (isQPFeasible_iff.mp (qpClosedFormSol_feasible gains.wt gains.we
      (qpTiltCeiling g gains.thetaMax) (qpVerticalMin gains.fMin (cableTension (Tvec t)) m g)
      (qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
      (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le)
      (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing (ep t) (ev t) (vL t) 0))).2
    refine commandedThrust_eq_unclamped_of_qpVertical hm gains.hfBounds.le ?_ ?_
    · simpa [adStar, ep, ev] using hFeas.2.1
    · simpa [adStar, ep, ev] using hFeas.2.2
  have hDynZ : m * vDot 2 =
      fCmd * ((att t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) 2 - m * g -
        cableTension (Tvec t) * Real.cos theta + wDrone t 2 := by
    rw [isDroneTranslationalEOM_iff] at hEOM
    have h2 := congr_fun (congrArg WithLp.ofLp hEOM) 2
    have hUnitEq : (unitE3 : Fin 3 → ℝ) = ![0, 0, 1] := rfl
    have hUnit2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul, rotMatMulVec_apply, hUnitEq, hUnit2, mul_one, hTensZ] at h2
    exact h2
  obtain ⟨hCancelZ, _⟩ := tension_cancellation_so3_identity (att t) rfl hfCmdEq hDynZ
  have hvDotEq : vDot 2 = adStar 2 + (cableTension (Tvec t) * (1 - Real.cos theta) -
      fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m := by
    calc vDot 2 = (m * vDot 2) / m := (mul_div_cancel_left₀ _ hm.ne').symm
      _ = (m * adStar 2 + cableTension (Tvec t) * (1 - Real.cos theta) -
            fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m := by
          rw [hCancelZ]
      _ = adStar 2 + (cableTension (Tvec t) * (1 - Real.cos theta) -
            fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m := by
          field_simp [hm.ne']
          ring
  have hevDotEq : aRef 2 - vDot 2 =
      -(kappaQP * gains.kpZ) * ep t 2 - (kappaQP * gains.kdZ) * ev t 2 + dZ := by
    rw [hvDotEq, hadStarZ]; dsimp [dZ]; ring
  rw [companionMatrix2_mulVec_add, add_zero, hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hDerEpZ
  · exact hDerEvZ.congr_deriv hevDotEq

/-- Exact QP-scaled closed-loop horizontal error ODE bridge along axis `j ∈ {0, 1}` in the interior
QP regime: `ζ_j' = companionMatrix2 (κ_QP * kpXY) (κ_QP * kdXY) *ᵥ ζ_j + ![sDotJ, d_j]` with
**zero** `(ep, ev)` state-error terms in `d_j` (only reference acceleration, inner-loop attitude
mismatch, payload anti-swing velocity feed-forward, cable horizontal pull, and wind). -/
theorem closedLoop_horizontal_error_ode_qpScaled
    (gains : CascadeGains) (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ)
    (hm : 0 < m) (hg : 0 < g)
    (pRef vRef pDrone vDrone vL Tvec wDrone : ℝ → EuclideanSpace ℝ (Fin 3))
    (att : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : ℝ) (aRef vDot : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) (sDotJ horizDist : ℝ)
    (hPRef : HasDerivAt pRef (vRef t) t) (hVRef : HasDerivAt vRef aRef t)
    (hPDrone : HasDerivAt pDrone (vDrone t) t) (hVDrone : HasDerivAt vDrone vDot t)
    (hShift : HasDerivAt
      (fun s ↦ antiSwingShift gains.kSwing gains.sMax (vL s) ⟨j.1, by omega⟩) sDotJ t)
    (obs : ℝ → LocalObservation)
    (hEOM : IsDroneTranslationalEOM m g vDot
      (baselineCascadeController gains deltaI m g hm hg obs t).1
      (att t) (Tvec t) (wDrone t))
    (hQPInt :
      let ep := slotPosError (pRef t) deltaI gains.dRope gains.kSwing gains.sMax (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) 0
      let kappaQP := qpTrackingWeightRatio gains.wt gains.we
      |kappaQP * aTarget 0| ≤ qpTiltCeiling g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling g gains.thetaMax ∧
      qpVerticalMin gains.fMin (cableTension (Tvec t)) m g ≤ kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤ qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
    (hHorizAccel :
      let ep := slotPosError (pRef t) deltaI gains.dRope gains.kSwing gains.sMax (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) 0
      let aTilt := qpTiltCeiling g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin (cableTension (Tvec t)) m g
      let azMax := qpVerticalMax gains.fMax (cableTension (Tvec t)) m g
      let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTarget
      let fCmd := (baselineCascadeController gains deltaI m g hm hg obs t).1
      fCmd * ((att t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) ⟨j.1, by omega⟩ =
        m * adStar ⟨j.1, by omega⟩ + m * horizDist) :
    let ep : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      slotPosError (pRef s) deltaI gains.dRope gains.kSwing gains.sMax (vL s) (pDrone s)
    let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ slotVelError (vRef s) (vDrone s)
    let j3 : Fin 3 := ⟨j.1, by omega⟩
    let kappaQP := qpTrackingWeightRatio gains.wt gains.we
    let dJ : ℝ := aRef j3 - horizDist + (Tvec t j3 - wDrone t j3) / m +
      kappaQP * gains.wSwing * gains.kSwing * vL t j3
    HasDerivAt (fun s ↦ ![ep s j3, ev s j3])
      (companionMatrix2 (kappaQP * gains.kpXY) (kappaQP * gains.kdXY) *ᵥ
        ![ep t j3, ev t j3] + ![sDotJ, dJ]) t := by
  intro ep ev j3 kappaQP dJ
  have hj0 : unitE3 j3 = 0 := by fin_cases j <;> simp [j3]
  have hepJ : ∀ s, ep s j3 = pRef s j3 + deltaI j3 +
      antiSwingShift gains.kSwing gains.sMax (vL s) j3 - pDrone s j3 := fun s ↦ by
    simp only [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, hj0, mul_zero,
      add_zero]
  have hevJ : ∀ s, ev s j3 = vRef s j3 - vDrone s j3 := fun s ↦ by
    simp only [ev, slotVelError_apply]
  have hDerEpJ : HasDerivAt (fun s ↦ ep s j3) (ev t j3 + sDotJ) t := by
    have hShift' : HasDerivAt
        (fun s ↦ antiSwingShift gains.kSwing gains.sMax (vL s) j3) sDotJ t := hShift
    have h1 := (((euclideanSpace_hasDerivAt_coord hPRef j3).add_const (deltaI j3)).add hShift').sub
      (euclideanSpace_hasDerivAt_coord hPDrone j3)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hepJ s)).congr_deriv
      (by rw [hevJ]; ring)
  have hDerEvJ : HasDerivAt (fun s ↦ ev s j3) (aRef j3 - vDot j3) t :=
    ((euclideanSpace_hasDerivAt_coord hVRef j3).sub
      (euclideanSpace_hasDerivAt_coord hVDrone j3)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hevJ s)
  have hadStarEq := qpClosedFormSol_eq_scaled_of_interior gains m g (cableTension (Tvec t)) hm hg
    (ep t) (ev t) (vL t) hQPInt
  set adStar := qpClosedFormSol gains.wt gains.we (qpTiltCeiling g gains.thetaMax)
    (qpVerticalMin gains.fMin (cableTension (Tvec t)) m g)
    (qpVerticalMax gains.fMax (cableTension (Tvec t)) m g)
    (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
    (qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le)
    (outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing (ep t) (ev t) (vL t) 0)
  have hadStarJ : adStar j3 =
      kappaQP * (gains.kpXY * ep t j3 + gains.kdXY * ev t j3 -
        gains.wSwing * gains.kSwing * vL t j3) := by
    rw [hadStarEq, PiLp.smul_apply, smul_eq_mul, outerTargetAccel_apply, outerTrackAccel_apply]
    fin_cases j
    · simp only [j3, Fin.zero_eta, Fin.val_zero, Matrix.cons_val_zero]; ring
    · simp only [j3, Fin.mk_one, Fin.val_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hDynJ : m * vDot j3 = m * adStar j3 + m * horizDist - Tvec t j3 + wDrone t j3 := by
    rw [isDroneTranslationalEOM_iff] at hEOM
    have h2 := congr_fun (congrArg WithLp.ofLp hEOM) j3
    have hUnitEq : (unitE3 : Fin 3 → ℝ) = ![0, 0, 1] := rfl
    have hj0' : (![0, 0, 1] : Fin 3 → ℝ) j3 = 0 := by fin_cases j <;> rfl
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul, rotMatMulVec_apply, hUnitEq, hj0', mul_zero, sub_zero] at h2
    have hHoriz' : (baselineCascadeController gains deltaI m g hm hg obs t).1 *
        ((att t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) j3 =
        m * adStar j3 + m * horizDist := by
      simpa [ep, ev, adStar, j3] using hHorizAccel
    linarith
  have hvDotEq : vDot j3 = adStar j3 + horizDist - (Tvec t j3 - wDrone t j3) / m := by
    calc vDot j3 = (m * vDot j3) / m := (mul_div_cancel_left₀ _ hm.ne').symm
      _ = (m * adStar j3 + m * horizDist - Tvec t j3 + wDrone t j3) / m := by rw [hDynJ]
      _ = adStar j3 + horizDist - (Tvec t j3 - wDrone t j3) / m := by
        field_simp [hm.ne']
        ring
  have hevDotEq : aRef j3 - vDot j3 =
      -(kappaQP * gains.kpXY) * ep t j3 - (kappaQP * gains.kdXY) * ev t j3 + dJ := by
    rw [hvDotEq, hadStarJ]; dsimp [dJ]; ring
  rw [companionMatrix2_mulVec_add, hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hDerEpJ
  · exact hDerEvJ.congr_deriv hevDotEq

/-- Closed-loop altitude error ODE bridge: combining the 3D drone translational equations of
motion (`IsDroneTranslationalEOM`), the three-layer baseline cascade controller
(`baselineCascadeController` with feed-forward `Tff = T`), convex QP interior optimality, and
`tension_cancellation_so3_identity` cancels the cable tension `T` identically and yields the
second-order companion-matrix ODE `ζ_z' = companionMatrix2 kpZ kdZ *ᵥ ζ_z + ![0, d_z]` with
only the geometric tilt residual `T * (1 - cos theta)` entering `d_z`. -/
theorem closedLoop_altitude_error_ode
    (gains : CascadeGains) (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ)
    (hm : 0 < m) (hg : 0 < g)
    (pRef vRef pDrone vDrone vL Tvec wDrone : ℝ → EuclideanSpace ℝ (Fin 3))
    (att : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (omega : ℝ → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (aRef vDot : EuclideanSpace ℝ (Fin 3)) (theta : ℝ)
    (hPRef : HasDerivAt pRef (vRef t) t) (hVRef : HasDerivAt vRef aRef t)
    (hPDrone : HasDerivAt pDrone (vDrone t) t) (hVDrone : HasDerivAt vDrone vDot t)
    (obs : ℝ → LocalObservation)
    (hObs : ∀ s, obs s = ⟨⟨pDrone s, vDrone s, att s, omega s⟩, cableTension (Tvec s),
      vL s, pRef, vRef⟩)
    (hEOM : IsDroneTranslationalEOM m g vDot
      (baselineCascadeController gains deltaI m g hm hg obs t).1
      (att t) (Tvec t) (wDrone t))
    (hTensZ : Tvec t 2 = cableTension (Tvec t) * Real.cos theta)
    (hQPInt :
      let ep := slotPosError (pRef t) deltaI gains.dRope gains.kSwing gains.sMax (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) 0
      let kappaQP := gains.wt / (gains.wt + gains.we)
      |kappaQP * aTarget 0| ≤ qpTiltCeiling g gains.thetaMax ∧
      |kappaQP * aTarget 1| ≤ qpTiltCeiling g gains.thetaMax ∧
      qpVerticalMin gains.fMin (cableTension (Tvec t)) m g ≤ kappaQP * aTarget 2 ∧
      kappaQP * aTarget 2 ≤ qpVerticalMax gains.fMax (cableTension (Tvec t)) m g) :
    let ep : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      slotPosError (pRef s) deltaI gains.dRope gains.kSwing gains.sMax (vL s) (pDrone s)
    let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ slotVelError (vRef s) (vDrone s)
    let fCmd := (baselineCascadeController gains deltaI m g hm hg obs t).1
    let dZ : ℝ := aRef 2 - (cableTension (Tvec t) * (1 - Real.cos theta) -
      fCmd * (1 - (att t : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + wDrone t 2) / m +
      (1 - qpTrackingWeightRatio gains.wt gains.we) * (gains.kpZ * ep t 2 + gains.kdZ * ev t 2)
    HasDerivAt (fun s ↦ ![ep s 2, ev s 2])
      (companionMatrix2 gains.kpZ gains.kdZ *ᵥ ![ep t 2, ev t 2] + ![0, dZ]) t := by
  intro ep ev fCmd dZ
  have hScaled := closedLoop_altitude_error_ode_qpScaled gains deltaI m g hm hg pRef vRef pDrone
    vDrone vL Tvec wDrone att omega t aRef vDot theta hPRef hVRef hPDrone hVDrone obs hObs hEOM
    hTensZ (by simpa [qpTrackingWeightRatio_apply] using hQPInt)
  refine hScaled.congr_deriv ?_
  rw [companionMatrix2_mulVec_add, companionMatrix2_mulVec_add]
  ext i
  fin_cases i
  · rfl
  · dsimp only [Matrix.cons_val, dZ, fCmd, ep, ev]
    ring

/-- Closed-loop horizontal error ODE bridge along axis `j ∈ {0, 1}` when the saturated anti-swing
slot shift has derivative `sDotJ`: `ζ_j' = companionMatrix2 kpXY kdXY *ᵥ ζ_j + ![sDotJ, d_j]`. -/
theorem closedLoop_horizontal_error_ode
    (gains : CascadeGains) (deltaI : EuclideanSpace ℝ (Fin 3)) (m g : ℝ)
    (hm : 0 < m) (hg : 0 < g)
    (pRef vRef pDrone vDrone vL Tvec wDrone : ℝ → EuclideanSpace ℝ (Fin 3))
    (att : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : ℝ) (aRef vDot : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) (sDotJ horizDist : ℝ)
    (hPRef : HasDerivAt pRef (vRef t) t) (hVRef : HasDerivAt vRef aRef t)
    (hPDrone : HasDerivAt pDrone (vDrone t) t) (hVDrone : HasDerivAt vDrone vDot t)
    (hShift : HasDerivAt
      (fun s ↦ antiSwingShift gains.kSwing gains.sMax (vL s) ⟨j.1, by omega⟩) sDotJ t)
    (obs : ℝ → LocalObservation)
    (hEOM : IsDroneTranslationalEOM m g vDot
      (baselineCascadeController gains deltaI m g hm hg obs t).1
      (att t) (Tvec t) (wDrone t))
    (hHorizAccel :
      let ep := slotPosError (pRef t) deltaI gains.dRope gains.kSwing gains.sMax (vL t) (pDrone t)
      let ev := slotVelError (vRef t) (vDrone t)
      let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
        gains.kSwing ep ev (vL t) 0
      let aTilt := qpTiltCeiling g gains.thetaMax
      let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
      let azMin := qpVerticalMin gains.fMin (cableTension (Tvec t)) m g
      let azMax := qpVerticalMax gains.fMax (cableTension (Tvec t)) m g
      let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le
      let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTarget
      let fCmd := (baselineCascadeController gains deltaI m g hm hg obs t).1
      fCmd * ((att t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) ⟨j.1, by omega⟩ =
        m * adStar ⟨j.1, by omega⟩ + m * horizDist) :
    let ep : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      slotPosError (pRef s) deltaI gains.dRope gains.kSwing gains.sMax (vL s) (pDrone s)
    let ev : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ slotVelError (vRef s) (vDrone s)
    let j3 : Fin 3 := ⟨j.1, by omega⟩
    let aTarget := outerTargetAccel gains.kpXY gains.kdXY gains.kpZ gains.kdZ gains.wSwing
      gains.kSwing (ep t) (ev t) (vL t) 0
    let aTilt := qpTiltCeiling g gains.thetaMax
    let haTilt : 0 ≤ aTilt := (qpTiltCeiling_pos hg gains.thetaMax_mem_Ioo).le
    let azMin := qpVerticalMin gains.fMin (cableTension (Tvec t)) m g
    let azMax := qpVerticalMax gains.fMax (cableTension (Tvec t)) m g
    let haz : azMin ≤ azMax := qpVerticalMin_le_qpVerticalMax hm gains.hfBounds.le
    let adStar := qpClosedFormSol gains.wt gains.we aTilt azMin azMax haTilt haz aTarget
    let dJ : ℝ := aRef j3 - horizDist + (Tvec t j3 - wDrone t j3) / m +
      (gains.kpXY * ep t j3 + gains.kdXY * ev t j3 - adStar j3)
    HasDerivAt (fun s ↦ ![ep s j3, ev s j3])
      (companionMatrix2 gains.kpXY gains.kdXY *ᵥ ![ep t j3, ev t j3] + ![sDotJ, dJ]) t := by
  intro ep ev j3 aTarget aTilt haTilt azMin azMax haz adStar dJ
  have hj0 : unitE3 j3 = 0 := by fin_cases j <;> simp [j3]
  have hepJ : ∀ s, ep s j3 = pRef s j3 + deltaI j3 +
      antiSwingShift gains.kSwing gains.sMax (vL s) j3 - pDrone s j3 := fun s ↦ by
    simp only [ep, slotPosError_apply, dynamicSlotPos_apply, nominalSlotPos_apply, hj0, mul_zero,
      add_zero]
  have hevJ : ∀ s, ev s j3 = vRef s j3 - vDrone s j3 := fun s ↦ by
    simp only [ev, slotVelError_apply]
  have hDerEpJ : HasDerivAt (fun s ↦ ep s j3) (ev t j3 + sDotJ) t := by
    have hShift' : HasDerivAt
        (fun s ↦ antiSwingShift gains.kSwing gains.sMax (vL s) j3) sDotJ t := hShift
    have h1 := (((euclideanSpace_hasDerivAt_coord hPRef j3).add_const (deltaI j3)).add hShift').sub
      (euclideanSpace_hasDerivAt_coord hPDrone j3)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hepJ s)).congr_deriv
      (by rw [hevJ]; ring)
  have hDerEvJ : HasDerivAt (fun s ↦ ev s j3) (aRef j3 - vDot j3) t :=
    ((euclideanSpace_hasDerivAt_coord hVRef j3).sub
      (euclideanSpace_hasDerivAt_coord hVDrone j3)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hevJ s)
  have hDynJ : m * vDot j3 = m * adStar j3 + m * horizDist - Tvec t j3 + wDrone t j3 := by
    rw [isDroneTranslationalEOM_iff] at hEOM
    have h2 := congr_fun (congrArg WithLp.ofLp hEOM) j3
    have hUnitEq : (unitE3 : Fin 3 → ℝ) = ![0, 0, 1] := rfl
    have hj0' : (![0, 0, 1] : Fin 3 → ℝ) j3 = 0 := by fin_cases j <;> rfl
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul, rotMatMulVec_apply, hUnitEq, hj0', mul_zero, sub_zero] at h2
    have hHoriz' : (baselineCascadeController gains deltaI m g hm hg obs t).1 *
        ((att t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) j3 =
        m * adStar j3 + m * horizDist := by
      simpa [ep, ev, aTarget, aTilt, haTilt, azMin, azMax, haz, adStar, j3] using hHorizAccel
    linarith
  have hvDotEq : vDot j3 = adStar j3 + horizDist - (Tvec t j3 - wDrone t j3) / m := by
    calc vDot j3 = (m * vDot j3) / m := (mul_div_cancel_left₀ _ hm.ne').symm
      _ = (m * adStar j3 + m * horizDist - Tvec t j3 + wDrone t j3) / m := by rw [hDynJ]
      _ = adStar j3 + horizDist - (Tvec t j3 - wDrone t j3) / m := by
        field_simp [hm.ne']
        ring
  have hevDotEq : aRef j3 - vDot j3 = -gains.kpXY * ep t j3 - gains.kdXY * ev t j3 + dJ := by
    rw [hvDotEq]
    dsimp [dJ]
    ring
  rw [companionMatrix2_mulVec_add, hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hDerEpJ
  · exact hDerEvJ.congr_deriv hevDotEq

end ClosedLoopODEBridge

end Papers.arxiv_2605_05339
