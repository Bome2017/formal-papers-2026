module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Nolbert
   Morales, Santiago F. Elena, Josep Sardanyes, "Polymerase-mediated quasispecies dynamics:
   bifurcations, complementation, and robustness of τ-tipping", arXiv:2609.13310 (v1),
   https://arxiv.org/abs/2609.13310. Original paper copyright (c) 2026 Edward A. Turner,
   Francisco Crespo, Nolbert Morales, Santiago F. Elena, Josep Sardanyes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2609_13310.Defs
public import Papers.arxiv_2609_13310.DelayedInvariance
public import Papers.arxiv_2609_13310.ComplementationEquilibria
public import Papers.arxiv_2609_13310.ODEWellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Well-Posedness and Semiflow Existence for the Delayed Quasispecies Systems

Formalizes global forward existence and uniqueness on $[0, \infty)$ via the method of steps for
the four-variable delayed polymerase-mediated quasispecies system (`IsFullDDESolution`) and the
three-variable delayed complementation system (`IsCompDDESolution`) for arbitrary continuous
initial histories in $C([-\tau, 0], \mathcal{D})$ and $C([-\tau, 0], \tilde{\mathcal{D}})$ under
standard Lean axioms, supporting Sections 2.1--2.2, 3.2 (Proposition 5), and 3.3
of Edward A. Turner, Francisco Crespo, Nolbert Morales, Santiago F. Elena, and Josep Sardanyés,
*Polymerase-mediated quasispecies dynamics: bifurcations, complementation, and robustness of
$\tau$-tipping* (`arXiv:2609.13310v1`).

## Main declarations

- `Papers.arxiv_2609_13310.exists_nonautonomous_fullModel_Icc`: finite-step Picard--Lindelöf
  solver on compact intervals `[a, b]` for `fullModelRHS` driven by continuous `[0, 1]`-valued
  lagged signals.
- `Papers.arxiv_2609_13310.exists_isFullDDESolution_Ici_zero`,
  `Papers.arxiv_2609_13310.eqOn_of_isFullDDESolution_Ici_zero`: global forward existence and
  uniqueness on $[0, \infty)$ in $\mathcal{D}$ via the method of steps for every continuous
  initial history $\boldsymbol{\phi} \in C([-\tau, 0], \mathcal{D})$ ($\tau = \max(\tau_0, \tau_1)$,
  $\tau_0, \tau_1 > 0$).
- `Papers.arxiv_2609_13310.prop5_semiflow_invariantSetA_dde`: constructive semiflow corollary
  to Proposition 5, producing the unique global trajectory in $\mathcal{A}$
  for every $\boldsymbol{\phi} \in C([-\tau, 0], \mathcal{A})$.
- `Papers.arxiv_2609_13310.exists_isCompDDESolution_Ici_zero`,
  `Papers.arxiv_2609_13310.eqOn_of_isCompDDESolution_Ici_zero`: global forward existence and
  uniqueness on $[0, \infty)$ in $\tilde{\mathcal{D}}$ for every continuous initial history
  $\boldsymbol{\phi} \in C([-\tau, 0], \tilde{\mathcal{D}})$ ($\tau > 0$).

## Source correspondence

- Section 2.1 (`\label{eq:fullmodel}`, `Turner_et_al_JMB.tex` lines 144–158), Section 2.2
  (`\label{eq:DIviruses}`, lines 159–169), Section 3.2 (Proposition 5 `\label{prop:1}`, lines
  647–702), and Section 3.3 (`\label{sec:complementation}`, lines 800–809).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_13310

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

private lemma hasDerivWithinAt_fin4_iff {x : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x v S t ↔ ∀ i : Fin 4, HasDerivWithinAt (fun s ↦ x s i) (v i) S t := by
  simp_rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact hasFDerivWithinAt_pi'

/-! ### Finite-step Picard--Lindelöf solver on compact intervals `[a, b]` -/

private lemma continuousOn_fullModelRHS_lags (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ)
    {p₀ p₁ : ℝ → ℝ} {S : Set ℝ} (hp₀ : ContinuousOn p₀ S) (hp₁ : ContinuousOn p₁ S)
    (y : Fin 4 → ℝ) :
    ContinuousOn (fun t ↦ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y (p₀ t) (p₁ t)) S := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · simp only [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, fullModelRHS_zero]
    exact (((continuousOn_const.mul ((continuousOn_const.mul hp₀).add
      (continuousOn_const.mul hp₁))).mul continuousOn_const).sub continuousOn_const)
  · simp only [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, fullModelRHS_one]
    exact (((continuousOn_const.mul ((continuousOn_const.mul hp₀).add
      (continuousOn_const.mul hp₁))).mul continuousOn_const).sub continuousOn_const)
  · simp only [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, fullModelRHS_two]
    exact continuousOn_const
  · simp only [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, fullModelRHS_three]
    exact continuousOn_const

/-- Finite-step Picard--Lindelöf solver on `[a, b]` (`a ≤ b`) for the non-autonomous system
$\dot{\mathbf{x}}(t) = F(\mathbf{x}(t), p_0(t), p_1(t))$ with continuous forcing
$p_0(t), p_1(t) \in [0, 1]$ and initial condition $\mathbf{x}(a) = \mathbf{y}_0 \in \mathcal{D}$.
-/
theorem exists_nonautonomous_fullModel_Icc {r₀ r₁ μ γ k₀ k₁ ε εₚ a b : ℝ} (hab : a ≤ b)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {p₀ p₁ : ℝ → ℝ}
    (hp₀_cont : ContinuousOn p₀ (Icc a b)) (hp₁_cont : ContinuousOn p₁ (Icc a b))
    (hp₀_rng : ∀ t ∈ Icc a b, 0 ≤ p₀ t ∧ p₀ t ≤ 1)
    (hp₁_rng : ∀ t ∈ Icc a b, 0 ≤ p₁ t ∧ p₁ t ≤ 1)
    {y₀ : Fin 4 → ℝ} (hy₀ : y₀ ∈ fullDomain) :
    ∃ x : ℝ → Fin 4 → ℝ, x a = y₀ ∧
      (∀ t ∈ Icc a b, ∀ i : Fin 4,
        HasDerivWithinAt (fun s ↦ x s i)
          (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, x t ∈ fullDomain := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun _ ↦ y₀, rfl, fun t ht i ↦ ?_, fun t ht ↦ ?_⟩
    · have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]
      exact tendsto_bot
    · have hta : t = a := le_antisymm ht.2 ht.1
      rwa [hta]
  · let L := fullModelBallNormBound r₀ r₁ μ γ k₀ k₁ ε εₚ 2
    let K := fullModelBallLipConst r₀ r₁ μ γ k₀ k₁ ε εₚ 2
    have hL : (0 : ℝ) < L := fullModelBallNormBound_pos r₀ r₁ μ γ k₀ k₁ ε εₚ 2
    let δ : ℝ := 1 / (L : ℝ)
    have hδ : 0 < δ := div_pos zero_lt_one hL
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
    let N : ℕ := N₀ + 1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos N₀)
    let h : ℝ := (b - a) / (N : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hN_pos
    have hh_lt_δ : h < δ := by
      have h1 : (b - a) / δ < (N : ℝ) := lt_trans hN₀ (by dsimp [N]; push_cast; linarith)
      rw [div_lt_iff₀ hδ] at h1
      dsimp [h]; rw [div_lt_iff₀ hN_pos]; linarith
    have hsub : ∀ y ∈ fullDomain, closedBall y (1 : ℝ≥0) ⊆ closedBall (0 : Fin 4 → ℝ) 2 :=
      fun y hy z hz ↦ by
        rw [mem_closedBall, dist_eq_norm] at hz
        have hzy : ‖z - y‖ ≤ 1 := by simpa using hz
        rw [mem_closedBall, dist_zero_right]
        calc ‖z‖ = ‖(z - y) + y‖ := by simp
          _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ 2 := by linarith [norm_le_one_of_mem_fullDomain hy]
    have hstep_ex : ∀ (t₀ : ℝ), a ≤ t₀ → t₀ + h ≤ b → ∀ y ∈ fullDomain,
        ∃ α : ℝ → Fin 4 → ℝ, α t₀ = y ∧
          (∀ t ∈ Icc t₀ (t₀ + h), ∀ i : Fin 4,
            HasDerivWithinAt (fun s ↦ α s i)
              (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (α t) (p₀ t) (p₁ t) i)
              (Icc t₀ (t₀ + h)) t) ∧
          ∀ t ∈ Icc t₀ (t₀ + h), α t ∈ fullDomain := by
      intro t₀ ha_le hb_ge y hy
      have hIcc_sub : Icc t₀ (t₀ + h) ⊆ Icc a b := fun t ht ↦
        ⟨ha_le.trans ht.1, ht.2.trans hb_ge⟩
      have hpl : IsPicardLindelof
          (fun t z ↦ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ z (p₀ t) (p₁ t))
          (tmin := t₀) (tmax := t₀ + h) ⟨t₀, ⟨le_rfl, by linarith⟩⟩ y 1 0 L K := by
        refine
          { lipschitzOnWith := fun t ht ↦
              (fullModelRHS_lipschitzOnWith_ball r₀ r₁ μ γ k₀ k₁ ε εₚ zero_le_two
                (by have := hp₀_rng t (hIcc_sub ht); rw [abs_of_nonneg this.1]; linarith)
                (by have := hp₁_rng t (hIcc_sub ht); rw [abs_of_nonneg this.1]; linarith)).mono
                (hsub y hy)
            continuousOn := fun z _ ↦
              continuousOn_fullModelRHS_lags r₀ r₁ μ γ k₀ k₁ ε εₚ
                (hp₀_cont.mono hIcc_sub) (hp₁_cont.mono hIcc_sub) z
            norm_le := fun t ht z hz ↦
              fullModelRHS_norm_le_on_ball r₀ r₁ μ γ k₀ k₁ ε εₚ zero_le_two (hsub y hy hz)
                (by have := hp₀_rng t (hIcc_sub ht); rw [abs_of_nonneg this.1]; linarith)
                (by have := hp₁_rng t (hIcc_sub ht); rw [abs_of_nonneg this.1]; linarith)
            mul_max_le := by
              simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, add_sub_cancel_left,
                sub_self, max_eq_left hh_pos.le]
              calc (L : ℝ) * h ≤ (L : ℝ) * δ := by gcongr
                _ = 1 := mul_one_div_cancel hL.ne' }
      obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      have hα_comp : ∀ t ∈ Icc t₀ (t₀ + h), ∀ i : Fin 4,
          HasDerivWithinAt (fun s ↦ α s i)
            (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (α t) (p₀ t) (p₁ t) i)
            (Icc t₀ (t₀ + h)) t := fun t ht i ↦ by
        have hd := hα_deriv t ht
        exact hasDerivWithinAt_fin4_iff.mp hd i
      have hα_shift_dom : ∀ s ∈ Icc 0 h, α (t₀ + s) ∈ fullDomain :=
        mem_fullDomain_of_nonautonomous_Icc hh_pos.le hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1 hε hεp
          (fun s hs ↦ hp₀_rng (t₀ + s) (hIcc_sub ⟨by linarith [hs.1], by linarith [hs.2]⟩))
          (fun s hs ↦ hp₁_rng (t₀ + s) (hIcc_sub ⟨by linarith [hs.1], by linarith [hs.2]⟩))
          (by simpa [hα0] using hy) fun s hs i ↦ by
            have hd := (hα_comp (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ i).comp s
              ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
              (fun u (hu : u ∈ Icc 0 h) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
            simpa only [Function.comp_def, id_eq, mul_one] using hd
      refine ⟨α, hα0, hα_comp, fun t ht ↦ ?_⟩
      have hmem : t - t₀ ∈ Icc 0 h := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      simpa [add_sub_cancel] using hα_shift_dom (t - t₀) hmem
    let node : ℕ → ℝ := fun m ↦ a + (m : ℝ) * h
    have hnode_N : node N = b := by
      dsimp [node, h]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
    let stepFn : ℕ → (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun m y ↦
      if hm : m < N then
        if hy : y ∈ fullDomain then
          Classical.choose (hstep_ex (node m)
            (by dsimp [node]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hh_pos.le])
            (by
              rw [← hnode_N]; dsimp [node]
              have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
              push_cast at hm_le; nlinarith) y hy)
        else fun _ ↦ y
      else fun _ ↦ y
    have hstepFn_spec : ∀ (m : ℕ) (hm : m < N) {y : Fin 4 → ℝ} (hy : y ∈ fullDomain),
        stepFn m y (node m) = y ∧
          (∀ t ∈ Icc (node m) (node (m + 1)), ∀ i : Fin 4,
            HasDerivWithinAt (fun s ↦ stepFn m y s i)
              (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (stepFn m y t) (p₀ t) (p₁ t) i)
              (Icc (node m) (node (m + 1))) t) ∧
          ∀ t ∈ Icc (node m) (node (m + 1)), stepFn m y t ∈ fullDomain := by
      intro m hm y hy
      have hnode_succ : node (m + 1) = node m + h := by dsimp [node]; push_cast; ring
      have hspec := Classical.choose_spec (hstep_ex (node m)
        (by dsimp [node]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hh_pos.le])
        (by
          rw [← hnode_N]; dsimp [node]
          have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
          push_cast at hm_le; nlinarith) y hy)
      have hdef : stepFn m y = Classical.choose (hstep_ex (node m)
          (by dsimp [node]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hh_pos.le])
          (by
            rw [← hnode_N]; dsimp [node]
            have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
            push_cast at hm_le; nlinarith) y hy) := by
        dsimp [stepFn]; rw [dite_eq_left hm, dite_eq_left hy]
      rw [hdef, hnode_succ]; exact hspec
    let yNode : ℕ → Fin 4 → ℝ := Nat.rec y₀ (fun m prev ↦ stepFn m prev (node (m + 1)))
    have hyNode_dom : ∀ m ≤ N, yNode m ∈ fullDomain := by
      intro m hm; induction m with
      | zero => exact hy₀
      | succ m ih =>
        have hm' : m < N := Nat.lt_of_succ_le hm
        exact (hstepFn_spec m hm' (ih hm'.le)).2.2 (node (m + 1))
          ⟨by dsimp [node]; push_cast; linarith, le_rfl⟩
    let idx : ℝ → ℕ := fun t ↦ min ⌊(t - a) / h⌋₊ N₀
    have hidx_lt : ∀ t : ℝ, idx t < N := fun t ↦
      Nat.lt_succ_of_le (min_le_right _ _)
    let x : ℝ → Fin 4 → ℝ := fun t ↦ stepFn (idx t) (yNode (idx t)) t
    have hx_sub_eq : ∀ (m : ℕ) (hm : m < N) {t : ℝ}, node m ≤ t → t ≤ node (m + 1) →
        x t = stepFn m (yNode m) t := by
      intro m hm t hlo hhi
      have hym := hyNode_dom m hm.le
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · rw [(hstepFn_spec m hm hym).1]
        rcases m with _ | k
        · have hidx0 : idx (node 0) = 0 := by dsimp [idx, node]; simp
          dsimp [x]; rw [hidx0]; exact (hstepFn_spec 0 hm hym).1
        · have hm_le_N0 : k + 1 ≤ N₀ := Nat.lt_succ_iff.mp hm
          have hidx_m : idx (node (k + 1)) = k + 1 := by
            dsimp [idx, node]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh_pos.ne',
              Nat.floor_natCast, min_eq_left hm_le_N0]
          dsimp [x]; rw [hidx_m]; exact (hstepFn_spec (k + 1) hm hym).1
      · rcases eq_or_lt_of_le hhi with rfl | hlt_hi
        · by_cases hmN0 : m = N₀
          · subst hmN0
            have hidx_N0 : idx (node (m + 1)) = m := by
              dsimp [idx, node]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh_pos.ne',
                Nat.floor_natCast, min_eq_right (Nat.le_succ m)]
            dsimp [x]; rw [hidx_N0]
          · have hm1_le : m + 1 ≤ N₀ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hmN0
            have hm1_lt : m + 1 < N := Nat.lt_succ_of_le hm1_le
            have hidx_m1 : idx (node (m + 1)) = m + 1 := by
              dsimp [idx, node]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh_pos.ne',
                Nat.floor_natCast, min_eq_left hm1_le]
            dsimp [x]; rw [hidx_m1]; exact (hstepFn_spec (m + 1) hm1_lt
              (hyNode_dom (m + 1) hm1_lt.le)).1
        · have hm_le_N0 : m ≤ N₀ := Nat.lt_succ_iff.mp hm
          have hm_mul : (0 : ℝ) ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh_pos.le
          have hfl : ⌊(t - a) / h⌋₊ = m := by
            rw [Nat.floor_eq_iff (div_nonneg (by dsimp [node] at hgt; linarith) hh_pos.le)]
            refine ⟨(le_div_iff₀ hh_pos).mpr (by dsimp [node] at hgt; linarith),
              (div_lt_iff₀ hh_pos).mpr ?_⟩
            dsimp [node] at hlt_hi; push_cast at hlt_hi; linarith
          have hidx_m : idx t = m := by dsimp [idx]; rw [hfl, min_eq_left hm_le_N0]
          dsimp [x]; rw [hidx_m]
    have hxa : x a = y₀ := by
      have ha_eq : a = node 0 := by dsimp [node]; simp
      rw [ha_eq, hx_sub_eq 0 (Nat.succ_pos N₀) le_rfl (by dsimp [node]; push_cast; linarith)]
      exact (hstepFn_spec 0 (Nat.succ_pos N₀) hy₀).1
    have hcover : ∀ t ∈ Icc a b, ∃ m < N, t ∈ Icc (node m) (node (m + 1)) := by
      intro t ht
      refine ⟨idx t, hidx_lt t, ?_, ?_⟩
      · by_cases hle : ⌊(t - a) / h⌋₊ ≤ N₀
        · have hidx_eq : idx t = ⌊(t - a) / h⌋₊ := min_eq_left hle
          rw [hidx_eq]; dsimp [node]
          have h1 := (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1)
            hh_pos.le))
          linarith
        · push Not at hle
          have hidx_eq : idx t = N₀ := min_eq_right hle.le
          rw [hidx_eq]; dsimp [node]
          have h1 := (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1)
            hh_pos.le))
          have h2 : ((N₀ : ℕ) : ℝ) * h ≤ (⌊(t - a) / h⌋₊ : ℝ) * h :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle.le) hh_pos.le
          linarith
      · by_cases hle : ⌊(t - a) / h⌋₊ ≤ N₀
        · have hidx_eq : idx t = ⌊(t - a) / h⌋₊ := min_eq_left hle
          rw [hidx_eq]; dsimp [node]; push_cast
          have h1 := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((t - a) / h))
          linarith
        · push Not at hle
          have hidx_eq : idx t = N₀ := min_eq_right hle.le
          rw [hidx_eq]
          change t ≤ node N
          rw [hnode_N]; exact ht.2
    have hx_dom : ∀ t ∈ Icc a b, x t ∈ fullDomain := by
      intro t ht; obtain ⟨m, hm, htm⟩ := hcover t ht
      rw [hx_sub_eq m hm htm.1 htm.2]
      exact (hstepFn_spec m hm (hyNode_dom m hm.le)).2.2 t htm
    have hpiece_deriv : ∀ (m : ℕ) (hm : m < N) {t : ℝ}, t ∈ Icc (node m) (node (m + 1)) →
        ∀ i : Fin 4, HasDerivWithinAt (fun s ↦ x s i)
          (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i)
          (Icc (node m) (node (m + 1))) t := by
      intro m hm t htm i
      have hd := (hstepFn_spec m hm (hyNode_dom m hm.le)).2.1 t htm i
      have hcongr : EqOn (fun s ↦ stepFn m (yNode m) s i) (fun s ↦ x s i)
          (Icc (node m) (node (m + 1))) := fun s hs ↦ congrFun (hx_sub_eq m hm hs.1 hs.2).symm i
      have hval := hx_sub_eq m hm htm.1 htm.2
      rw [← hval] at hd
      exact hd.congr hcongr.symm (congrFun hval i)
    refine ⟨x, hxa, fun t ht i ↦ ?_, hx_dom⟩
    obtain ⟨m, hm, htm⟩ := hcover t ht
    have hdR := hpiece_deriv m hm htm i
    rcases eq_or_lt_of_le htm.1 with heq_lo | hgt_lo
    · rcases m with _ | k
      · have hta : t = a := by
          dsimp [node] at heq_lo
          simp only [Nat.cast_zero, zero_mul, add_zero] at heq_lo
          exact heq_lo.symm
        subst hta
        refine hdR.mono_of_mem_nhdsWithin ?_
        have hmem : Iio (node 1) ∈ 𝓝 (node 0) := Iio_mem_nhds (by dsimp [node]; push_cast; linarith)
        have ha0 : node 0 = t := by dsimp [node]; simp
        rw [← ha0]
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds hmem)) fun s hs ↦ ⟨ha0 ▸ hs.1.1, hs.2.le⟩
      · have hk_lt : k < N := Nat.lt_of_succ_lt hm
        have hdL := hpiece_deriv k hk_lt ⟨by
          dsimp [node] at heq_lo ⊢
          simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at heq_lo ⊢
          linarith, heq_lo.symm.le⟩ i
        have hdL_Iic : HasDerivWithinAt (fun s ↦ x s i)
            (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) (Iic t) t :=
          hdL.mono_of_mem_nhdsWithin (by
            have hmem : Ioi (node k) ∈ 𝓝 t := Ioi_mem_nhds (by
              dsimp [node] at heq_lo ⊢
              simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at heq_lo ⊢
              linarith)
            exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds hmem)) fun s (hs : s ∈ Iic t ∩ Ioi _) ↦
                ⟨hs.2.le, heq_lo ▸ hs.1⟩)
        have hdR_Ici : HasDerivWithinAt (fun s ↦ x s i)
            (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) (Ici t) t :=
          hdR.mono_of_mem_nhdsWithin (by
            have hmem : Iio (node (k + 2)) ∈ 𝓝 t := Iio_mem_nhds (by
              rw [← heq_lo]; dsimp [node]; push_cast; ring_nf; linarith)
            exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds hmem)) fun s (hs : s ∈ Ici t ∩ Iio _) ↦
                ⟨heq_lo.le.trans hs.1, hs.2.le⟩)
        have hfull : HasDerivAt (fun s ↦ x s i)
            (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) t := by
          have hu := hdL_Iic.union hdR_Ici
          rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
        exact hfull.hasDerivWithinAt
    · rcases eq_or_lt_of_le htm.2 with heq_hi | hlt_hi
      · by_cases hmN0 : m = N₀
        · subst hmN0
          have htb : t = b := by rw [← hnode_N]; exact heq_hi
          subst htb
          refine hdR.mono_of_mem_nhdsWithin ?_
          have hmem : Ioi (node m) ∈ 𝓝 (node (m + 1)) :=
            Ioi_mem_nhds (by
              dsimp [node]
              simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              linarith)
          rw [← hnode_N]
          exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds hmem)) fun s hs ↦ ⟨hs.2.le, hs.1.2⟩
        · have hm1_lt : m + 1 < N :=
            Nat.succ_lt_succ (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hmN0)
          have hdR_next := hpiece_deriv (m + 1) hm1_lt ⟨heq_hi.symm.le, by
            dsimp [node] at heq_hi ⊢
            simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at heq_hi ⊢
            linarith⟩ i
          have hdL_Iic : HasDerivWithinAt (fun s ↦ x s i)
              (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) (Iic t) t :=
            hdR.mono_of_mem_nhdsWithin (by
              have hmem : Ioi (node m) ∈ 𝓝 t := Ioi_mem_nhds hgt_lo
              exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                (nhdsWithin_le_nhds hmem)) fun s (hs : s ∈ Iic t ∩ Ioi _) ↦
                  ⟨hs.2.le, heq_hi ▸ hs.1⟩)
          have hdR_Ici : HasDerivWithinAt (fun s ↦ x s i)
              (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) (Ici t) t :=
            hdR_next.mono_of_mem_nhdsWithin (by
              have hmem : Iio (node (m + 2)) ∈ 𝓝 t := Iio_mem_nhds (by
                rw [heq_hi]; dsimp [node]; push_cast; ring_nf; linarith)
              exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                (nhdsWithin_le_nhds hmem)) fun s (hs : s ∈ Ici t ∩ Iio _) ↦
                  ⟨heq_hi.symm.le.trans hs.1, hs.2.le⟩)
          have hfull : HasDerivAt (fun s ↦ x s i)
              (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) t := by
            have hu := hdL_Iic.union hdR_Ici
            rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
          exact hfull.hasDerivWithinAt
      · exact (hdR.hasDerivAt (Icc_mem_nhds hgt_lo hlt_hi)).hasDerivWithinAt

/-! ### Global forward existence and uniqueness for the delayed systems via Method of Steps -/

private lemma eqOn_of_fullDDE_Icc_step {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ a b : ℝ}
    (hτ₀ : 0 ≤ τ₀) (_hτ₁ : 0 ≤ τ₁) (ha : 0 ≤ a) (hab : a ≤ b)
    {x y : ℝ → Fin 4 → ℝ}
    (hhist_eq : ∀ s ∈ Icc (-max τ₀ τ₁) a, x s = y s)
    (hstep_lag : ∀ t ∈ Icc a b, t - τ₀ ≤ a ∧ t - τ₁ ≤ a)
    (hx_dom : ∀ s ∈ Icc (-max τ₀ τ₁) b, x s ∈ fullDomain)
    (hy_dom : ∀ s ∈ Icc (-max τ₀ τ₁) b, y s ∈ fullDomain)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Icc a b))
    (hy_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ y (Icc a b)) :
    EqOn x y (Icc a b) := by
  let p₀ : ℝ → ℝ := fun t ↦ x (t - τ₀) 2
  let p₁ : ℝ → ℝ := fun t ↦ x (t - τ₁) 3
  have hp_bnd : ∀ t ∈ Icc a b, |p₀ t| ≤ 2 ∧ |p₁ t| ≤ 2 := by
    intro t ht
    obtain ⟨hl0, hl1⟩ := hstep_lag t ht
    have hm0 : t - τ₀ ∈ Icc (-max τ₀ τ₁) b :=
      ⟨by linarith [le_max_left τ₀ τ₁, ha, ht.1], hl0.trans hab⟩
    have hm1 : t - τ₁ ∈ Icc (-max τ₀ τ₁) b :=
      ⟨by linarith [le_max_right τ₀ τ₁, ha, ht.1], hl1.trans hab⟩
    have hD0 := (mem_fullDomain_iff _).mp (hx_dom _ hm0)
    have hD1 := (mem_fullDomain_iff _).mp (hx_dom _ hm1)
    exact ⟨by dsimp [p₀]; rw [abs_of_nonneg hD0.2.2.1]; linarith [hD0.2.2.2.2.2],
      by dsimp [p₁]; rw [abs_of_nonneg hD1.2.2.2.1]; linarith [hD1.2.2.2.2.2]⟩
  have hlag_eq : ∀ t ∈ Icc a b, y (t - τ₀) 2 = p₀ t ∧ y (t - τ₁) 3 = p₁ t := by
    intro t ht
    obtain ⟨hl0, hl1⟩ := hstep_lag t ht
    have hm0 : t - τ₀ ∈ Icc (-max τ₀ τ₁) a := ⟨by linarith [le_max_left τ₀ τ₁, ha, ht.1], hl0⟩
    have hm1 : t - τ₁ ∈ Icc (-max τ₀ τ₁) a := ⟨by linarith [le_max_right τ₀ τ₁, ha, ht.1], hl1⟩
    exact ⟨congrFun (hhist_eq _ hm0).symm 2, congrFun (hhist_eq _ hm1).symm 3⟩
  have hx_cont : ContinuousOn x (Icc a b) := continuousOn_pi.mpr fun i t ht ↦
    ((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hx_sol t ht i).continuousWithinAt
  have hy_cont : ContinuousOn y (Icc a b) := continuousOn_pi.mpr fun i t ht ↦
    ((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hy_sol t ht i).continuousWithinAt
  have hx_der : ∀ t ∈ Ico a b, HasDerivWithinAt x
      (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t)) (Ici t) t := fun t ht ↦
    (hasDerivWithinAt_fin4_iff.mpr fun i ↦
      (isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hx_sol t
        ⟨ht.1, ht.2.le⟩ i).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
        fun s (hs : s ∈ Ici t ∩ Iio b) ↦ ⟨ht.1.trans hs.1, hs.2.le⟩)
  have hy_der : ∀ t ∈ Ico a b, HasDerivWithinAt y
      (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (y t) (p₀ t) (p₁ t)) (Ici t) t := fun t ht ↦ by
    obtain ⟨he0, he1⟩ := hlag_eq t ⟨ht.1, ht.2.le⟩
    have h_icc : HasDerivWithinAt y
        (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (y t) (p₀ t) (p₁ t)) (Icc a b) t :=
      hasDerivWithinAt_fin4_iff.mpr fun i ↦ by
        have h1 := (isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hy_sol t ⟨ht.1, ht.2.le⟩ i
        rwa [he0, he1] at h1
    exact h_icc.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
        fun s (hs : s ∈ Ici t ∩ Iio b) ↦ ⟨ht.1.trans hs.1, hs.2.le⟩)
  have hxs : ∀ t ∈ Ico a b, x t ∈ closedBall (0 : Fin 4 → ℝ) 2 := fun t ht ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_one_of_mem_fullDomain (hx_dom t ⟨(neg_nonpos.mpr
      (le_max_of_le_left hτ₀)).trans (ha.trans ht.1), ht.2.le⟩)).trans one_le_two
  have hys : ∀ t ∈ Ico a b, y t ∈ closedBall (0 : Fin 4 → ℝ) 2 := fun t ht ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_one_of_mem_fullDomain (hy_dom t ⟨(neg_nonpos.mpr
      (le_max_of_le_left hτ₀)).trans (ha.trans ht.1), ht.2.le⟩)).trans one_le_two
  exact ODE_solution_unique_of_mem_Icc_right
    (fun t ht ↦ (fullModelRHS_lipschitzOnWith_ball r₀ r₁ μ γ k₀ k₁ ε εₚ zero_le_two
      (hp_bnd t ⟨ht.1, ht.2.le⟩).1 (hp_bnd t ⟨ht.1, ht.2.le⟩).2).mono
      (closedBall_subset_closedBall le_rfl))
    hx_cont hx_der hxs hy_cont hy_der hys
    (hhist_eq a ⟨(neg_nonpos.mpr (le_max_of_le_left hτ₀)).trans ha, le_rfl⟩)

/-- Global forward uniqueness on $[0, \infty)$ for solutions of the four-variable delayed
quasispecies system (`IsFullDDESolution`) with positive delays $\tau_0, \tau_1 > 0$ agreeing on
the initial history interval $[-\max(\tau_0, \tau_1), 0]$. -/
theorem eqOn_of_isFullDDESolution_Ici_zero {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x y : ℝ → Fin 4 → ℝ}
    (hx_hist : ∀ ξ ∈ Icc (-max τ₀ τ₁) 0, x ξ ∈ fullDomain)
    (hxy_hist : ∀ ξ ∈ Icc (-max τ₀ τ₁) 0, x ξ = y ξ)
    (hx_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Ici 0))
    (hy_sol : IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ y (Ici 0)) :
    EqOn x y (Ici 0) := by
  have hy_hist : ∀ ξ ∈ Icc (-max τ₀ τ₁) 0, y ξ ∈ fullDomain := fun ξ hξ ↦ by
    rw [← hxy_hist ξ hξ]; exact hx_hist ξ hξ
  have hx_dom := mem_fullDomain_of_isFullDDESolution hτ₀.le hτ₁.le hr₀ hr₁ hk₀ hk₁
    hμ0 hμ1 hγ0 hγ1 hε hεp hx_hist hx_sol
  have hy_dom := mem_fullDomain_of_isFullDDESolution hτ₀.le hτ₁.le hr₀ hr₁ hk₀ hk₁
    hμ0 hμ1 hγ0 hγ1 hε hεp hy_hist hy_sol
  have hx_all_dom : ∀ s ≥ -max τ₀ τ₁, x s ∈ fullDomain := fun s hs ↦
    (le_total s 0).elim (fun hs0 ↦ hx_hist s ⟨hs, hs0⟩) (hx_dom s)
  have hy_all_dom : ∀ s ≥ -max τ₀ τ₁, y s ∈ fullDomain := fun s hs ↦
    (le_total s 0).elim (fun hs0 ↦ hy_hist s ⟨hs, hs0⟩) (hy_dom s)
  let h : ℝ := min τ₀ τ₁
  have hh_pos : 0 < h := lt_min hτ₀ hτ₁
  have hstep_ind : ∀ n : ℕ, ∀ s ∈ Icc (-max τ₀ τ₁) ((n : ℝ) * h), x s = y s := by
    intro n; induction n with
    | zero =>
      intro s hs; simp only [Nat.cast_zero, zero_mul] at hs; exact hxy_hist s hs
    | succ n ih =>
      have hsub_eq : EqOn x y (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) :=
        eqOn_of_fullDDE_Icc_step hτ₀.le hτ₁.le (mul_nonneg (Nat.cast_nonneg n) hh_pos.le)
          (by push_cast; linarith) ih
          (fun t ht ↦ ⟨by have := ht.2; push_cast at this; linarith [min_le_left τ₀ τ₁],
            by have := ht.2; push_cast at this; linarith [min_le_right τ₀ τ₁]⟩)
          (fun s hs ↦ hx_all_dom s hs.1) (fun s hs ↦ hy_all_dom s hs.1)
          ((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦
            ((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hx_sol t
              ((mul_nonneg (Nat.cast_nonneg n) hh_pos.le).trans ht.1) i).mono
              fun s hs ↦ (mul_nonneg (Nat.cast_nonneg n) hh_pos.le).trans hs.1)
          ((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦
            ((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hy_sol t
              ((mul_nonneg (Nat.cast_nonneg n) hh_pos.le).trans ht.1) i).mono
              fun s hs ↦ (mul_nonneg (Nat.cast_nonneg n) hh_pos.le).trans hs.1)
      intro s hs
      rcases le_total s ((n : ℝ) * h) with hs_le | hs_ge
      · exact ih s ⟨hs.1, hs_le⟩
      · exact hsub_eq ⟨hs_ge, hs.2⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / h)
  have ht_lt : t < (n : ℝ) * h := (div_lt_iff₀ hh_pos).mp hn
  exact hstep_ind n t ⟨(neg_nonpos.mpr (le_max_of_le_left hτ₀.le)).trans ht, ht_lt.le⟩

/-- Global forward existence on $[0, \infty)$ via the method of steps for the four-variable
delayed quasispecies system (`IsFullDDESolution`) starting from any continuous initial history
$\boldsymbol{\phi} \in C([-\tau, 0], \mathcal{D})$ ($\tau = \max(\tau_0, \tau_1)$,
$\tau_0, \tau_1 > 0$). -/
theorem exists_isFullDDESolution_Ici_zero {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    (φ : C(Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ))
    (hφ : ∀ ξ : Icc (-max τ₀ τ₁) 0, φ ξ ∈ fullDomain) :
    ∃ x : ℝ → Fin 4 → ℝ, (∀ ξ : Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ) ∧
      IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Ici 0) ∧
      ∀ t ≥ 0, x t ∈ fullDomain := by
  classical
  let τ : ℝ := max τ₀ τ₁
  have hτ_nn : 0 ≤ τ := le_max_of_le_left hτ₀.le
  let h : ℝ := min τ₀ τ₁
  have hh_pos : 0 < h := lt_min hτ₀ hτ₁
  let StepState (n : ℕ) :=
    { ψ : ℝ → Fin 4 → ℝ //
      (∀ ξ : Icc (-τ) 0, ψ ξ.1 = φ ξ) ∧
      (∀ t ∈ Icc (-τ) ((n : ℝ) * h), ψ t ∈ fullDomain) ∧
      IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ ψ (Icc 0 ((n : ℝ) * h)) }
  let hbase : StepState 0 :=
    let ψ₀ : ℝ → Fin 4 → ℝ := fun t ↦ φ (projIcc (-τ) 0 (neg_nonpos.mpr hτ_nn) t)
    ⟨ψ₀, by
      refine ⟨fun ξ ↦ by dsimp [ψ₀]; rw [projIcc_val], fun t ht ↦ ?_, ?_⟩
      · simp only [Nat.cast_zero, zero_mul] at ht
        exact hφ (projIcc (-τ) 0 (neg_nonpos.mpr hτ_nn) t)
      · rw [isFullDDESolution_def]; intro t ht i
        simp only [Nat.cast_zero, zero_mul] at ht
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst ht0
        simp only [Nat.cast_zero, zero_mul]
        rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]
        exact tendsto_bot⟩
  let hstep : ∀ n : ℕ, StepState n → StepState (n + 1) :=
    fun n ⟨ψ, hψ_hist, hψ_dom, hψ_sol⟩ ↦
      let a : ℝ := (n : ℝ) * h
      let b : ℝ := ((n + 1 : ℕ) : ℝ) * h
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hh_pos.le
      have hab_lt : a < b := by dsimp [a, b]; push_cast; linarith
      have hab : a ≤ b := hab_lt.le
      have hψ_cont : ContinuousOn ψ (Icc (-τ) a) := by
        have h_union : Icc (-τ) 0 ∪ Icc 0 a = Icc (-τ) a :=
          Icc_union_Icc_eq_Icc (neg_nonpos.mpr hτ_nn) ha_nn
        have hc1 : ContinuousOn ψ (Icc (-τ) 0) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hf : (Icc (-τ) 0).domRestrict ψ = φ := by
            ext ξ i; exact congrFun (hψ_hist ξ) i
          rw [hf]; exact φ.continuous
        have hc2 : ContinuousOn ψ (Icc 0 a) := continuousOn_pi.mpr fun i t ht ↦
          ((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hψ_sol t ht i).continuousWithinAt
        rw [← h_union]
        exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
      let p₀ : ℝ → ℝ := fun t ↦ ψ (t - τ₀) 2
      let p₁ : ℝ → ℝ := fun t ↦ ψ (t - τ₁) 3
      have hlag_mem : ∀ t ∈ Icc a b, t - τ₀ ∈ Icc (-τ) a ∧ t - τ₁ ∈ Icc (-τ) a := fun t ht ↦ by
        have ht' : a ≤ t ∧ t ≤ a + h := by
          simpa [a, b, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ht
        exact ⟨⟨by dsimp [τ]; linarith [le_max_left τ₀ τ₁, ha_nn, ht'.1],
          by dsimp [h] at ht' ⊢; linarith [min_le_left τ₀ τ₁]⟩,
         ⟨by dsimp [τ]; linarith [le_max_right τ₀ τ₁, ha_nn, ht'.1],
          by dsimp [h] at ht' ⊢; linarith [min_le_right τ₀ τ₁]⟩⟩
      have hp₀_cont : ContinuousOn p₀ (Icc a b) :=
        (continuousOn_pi.mp hψ_cont 2).comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ (hlag_mem t ht).1
      have hp₁_cont : ContinuousOn p₁ (Icc a b) :=
        (continuousOn_pi.mp hψ_cont 3).comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ (hlag_mem t ht).2
      have hp₀_rng : ∀ t ∈ Icc a b, 0 ≤ p₀ t ∧ p₀ t ≤ 1 := fun t ht ↦ by
        have hD := (mem_fullDomain_iff _).mp (hψ_dom _ (hlag_mem t ht).1)
        exact ⟨hD.2.2.1, by linarith [hD.2.2.2.2.2]⟩
      have hp₁_rng : ∀ t ∈ Icc a b, 0 ≤ p₁ t ∧ p₁ t ≤ 1 := fun t ht ↦ by
        have hD := (mem_fullDomain_iff _).mp (hψ_dom _ (hlag_mem t ht).2)
        exact ⟨hD.2.2.2.1, by linarith [hD.2.2.2.2.2]⟩
      have hψa_dom : ψ a ∈ fullDomain := hψ_dom a ⟨(neg_nonpos.mpr hτ_nn).trans ha_nn, le_rfl⟩
      have hex := exists_nonautonomous_fullModel_Icc hab hr₀ hr₁ hk₀ hk₁
        hμ0 hμ1 hγ0 hγ1 hε hεp hp₀_cont hp₁_cont hp₀_rng hp₁_rng hψa_dom
      let α : ℝ → Fin 4 → ℝ := Classical.choose hex
      let ψ' : ℝ → Fin 4 → ℝ := fun t ↦ if t ≤ a then ψ t else α t
      ⟨ψ', by
        have hα_spec := Classical.choose_spec hex
        have hαa : α a = ψ a := hα_spec.1
        have hα_der := hα_spec.2.1
        have hα_dom := hα_spec.2.2
        have hψ'_le_a : ∀ t ≤ a, ψ' t = ψ t := fun t ht ↦ ite_eq_left ht
        have hψ'_ge_a : ∀ t ≥ a, ψ' t = α t := fun t ht ↦ by
          rcases eq_or_lt_of_le ht with rfl | hgt
          · simp [ψ', hαa]
          · exact ite_eq_right (not_le_of_gt hgt)
        refine ⟨fun ξ ↦ by rw [hψ'_le_a _ (ξ.2.2.trans ha_nn)]; exact hψ_hist ξ,
          fun t ht ↦ (le_total t a).elim
            (fun hle ↦ by rw [hψ'_le_a t hle]; exact hψ_dom t ⟨ht.1, hle⟩)
            (fun hge ↦ by rw [hψ'_ge_a t hge]; exact hα_dom t ⟨hge, ht.2⟩),
          (isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦ ?_⟩
        have hlag_ψ' : ψ' (t - τ₀) 2 = p₀ t ∧ ψ' (t - τ₁) 3 = p₁ t := by
          rcases le_total t a with hle | hge
          · exact ⟨by dsimp [p₀]; rw [hψ'_le_a _ (by linarith)],
              by dsimp [p₁]; rw [hψ'_le_a _ (by linarith)]⟩
          · obtain ⟨hm0, hm1⟩ := hlag_mem t ⟨hge, ht.2⟩
            exact ⟨by dsimp [p₀]; rw [hψ'_le_a _ hm0.2], by dsimp [p₁]; rw [hψ'_le_a _ hm1.2]⟩
        rw [hlag_ψ'.1, hlag_ψ'.2]
        rcases le_total t a with hle | hge
        · have hdL : HasDerivWithinAt (fun s ↦ ψ' s i)
              (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (ψ' t) (p₀ t) (p₁ t) i) (Icc 0 a) t := by
            have h1 := (isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hψ_sol t ⟨ht.1, hle⟩ i
            rw [hψ'_le_a t hle]
            exact h1.congr (fun s hs ↦ congrFun (hψ'_le_a s hs.2) i)
              (congrFun (hψ'_le_a t hle) i)
          rcases lt_or_eq_of_le hle with hlt_a | rfl
          · exact hdL.mono_of_mem_nhdsWithin (Filter.mem_of_superset
              (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt_a)))
              fun s (hs : s ∈ Icc 0 b ∩ Iio _) ↦ ⟨hs.1.1, hs.2.le⟩)
          · have hdR : HasDerivWithinAt (fun s ↦ ψ' s i)
                (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (ψ' a) (p₀ a) (p₁ a) i) (Icc a b) a := by
              have h1 := hα_der a ⟨le_rfl, hab⟩ i
              rw [hψ'_ge_a a le_rfl]
              exact h1.congr (fun s hs ↦ congrFun (hψ'_ge_a s hs.1) i)
                (congrFun (hψ'_ge_a a le_rfl) i)
            rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
            · rw [← ha0] at hdR ⊢; exact hdR
            · have hdL_Iic : HasDerivWithinAt (fun s ↦ ψ' s i)
                  (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (ψ' a) (p₀ a) (p₁ a) i) (Iic a) a :=
                hdL.mono_of_mem_nhdsWithin (Filter.mem_of_superset
                  (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds ha_pos)))
                  fun s (hs : s ∈ Iic a ∩ Ioi _) ↦ ⟨hs.2.le, hs.1⟩)
              have hdR_Ici : HasDerivWithinAt (fun s ↦ ψ' s i)
                  (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (ψ' a) (p₀ a) (p₁ a) i) (Ici a) a :=
                hdR.mono_of_mem_nhdsWithin (Filter.mem_of_superset
                  (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hab_lt)))
                  fun s (hs : s ∈ Ici a ∩ Iio _) ↦ ⟨hs.1, hs.2.le⟩)
              have hu := hdL_Iic.union hdR_Ici
              rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
              exact hu.hasDerivWithinAt
        · have hdR : HasDerivWithinAt (fun s ↦ ψ' s i)
              (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (ψ' t) (p₀ t) (p₁ t) i) (Icc a b) t := by
            have h1 := hα_der t ⟨hge, ht.2⟩ i
            rw [hψ'_ge_a t hge]
            exact h1.congr (fun s hs ↦ congrFun (hψ'_ge_a s hs.1) i)
              (congrFun (hψ'_ge_a t hge) i)
          rcases eq_or_lt_of_le hge with rfl | hgt_a
          · rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
            · rw [← ha0] at hdR ⊢; exact hdR
            · have hdL : HasDerivWithinAt (fun s ↦ ψ' s i)
                  (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (ψ' a) (p₀ a) (p₁ a) i) (Icc 0 a) a := by
                have h1 :=
                  (isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hψ_sol a ⟨ha_nn, le_rfl⟩ i
                rw [hψ'_le_a a le_rfl]
                exact h1.congr (fun s hs ↦ congrFun (hψ'_le_a s hs.2) i)
                  (congrFun (hψ'_le_a a le_rfl) i)
              have hdL_Iic : HasDerivWithinAt (fun s ↦ ψ' s i)
                  (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (ψ' a) (p₀ a) (p₁ a) i) (Iic a) a :=
                hdL.mono_of_mem_nhdsWithin (Filter.mem_of_superset
                  (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds ha_pos)))
                  fun s (hs : s ∈ Iic a ∩ Ioi _) ↦ ⟨hs.2.le, hs.1⟩)
              have hdR_Ici : HasDerivWithinAt (fun s ↦ ψ' s i)
                  (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (ψ' a) (p₀ a) (p₁ a) i) (Ici a) a :=
                hdR.mono_of_mem_nhdsWithin (Filter.mem_of_superset
                  (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hab_lt)))
                  fun s (hs : s ∈ Ici a ∩ Iio _) ↦ ⟨hs.1, hs.2.le⟩)
              have hu := hdL_Iic.union hdR_Ici
              rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
              exact hu.hasDerivWithinAt
          · exact hdR.mono_of_mem_nhdsWithin (Filter.mem_of_superset
              (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt_a)))
              fun s (hs : s ∈ Icc 0 b ∩ Ioi _) ↦ ⟨hs.2.le, hs.1.2⟩)⟩
  let seq : (n : ℕ) → StepState n := Nat.rec hbase hstep
  have hseq_agree : ∀ (m n : ℕ), m ≤ n → ∀ t ∈ Icc (-τ) ((m : ℝ) * h),
      (seq m).1 t = (seq n).1 t := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hk ih =>
      intro t ht
      rw [ih t ht]
      have h_prev : ∀ s ∈ Icc (-τ) ((k : ℝ) * h), (seq k).1 s = (seq (k + 1)).1 s := by
        intro s hs; dsimp only [seq, hstep]; exact (ite_eq_left hs.2).symm
      exact h_prev t (Icc_subset_Icc_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
        hh_pos.le) ht)
  let x : ℝ → Fin 4 → ℝ := fun t ↦
    if t ≤ 0 then φ (projIcc (-τ) 0 (neg_nonpos.mpr hτ_nn) t)
    else (seq (⌊t / h⌋₊ + 1)).1 t
  have hx_eq_seq : ∀ (n : ℕ) {t : ℝ}, -τ ≤ t → t ≤ (n : ℝ) * h → x t = (seq n).1 t := by
    intro n t hlo hhi
    rcases le_total t 0 with ht0 | ht_nn
    · simp only [x, ht0, ↓reduceIte]
      have hmem : t ∈ Icc (-τ) 0 := ⟨hlo, ht0⟩
      simpa [projIcc_of_mem _ hmem] using ((seq n).2.1 ⟨t, hmem⟩).symm
    · rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
      · simp only [x, le_rfl, ↓reduceIte]
        have hmem : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ_nn, le_rfl⟩
        simpa [projIcc_of_mem _ hmem] using ((seq n).2.1 ⟨0, hmem⟩).symm
      · simp only [x, not_le_of_gt ht_pos, ↓reduceIte]
        let m : ℕ := ⌊t / h⌋₊ + 1
        have hm_gt : t < (m : ℝ) * h := by
          dsimp [m]; push_cast
          simpa using (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (t / h))
        rcases le_total m n with hmn | hnm
        · exact hseq_agree m n hmn t ⟨hlo, hm_gt.le⟩
        · exact (hseq_agree n m hnm t ⟨hlo, hhi⟩).symm
  refine ⟨x, fun ξ ↦ by
      rw [hx_eq_seq 0 ξ.2.1 (by simp [ξ.2.2])]; exact (seq 0).2.1 ξ,
    (isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦ ?_,
    fun t ht ↦ ?_⟩
  · have ht0 : 0 ≤ t := ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / h)
    have ht_lt : t < (n : ℝ) * h := (div_lt_iff₀ hh_pos).mp hn
    have hhd := (isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp (seq n).2.2.2 t
      ⟨ht0, ht_lt.le⟩ i
    have hcongr : EqOn (fun s ↦ (seq n).1 s i) (fun s ↦ x s i) (Icc 0 ((n : ℝ) * h)) :=
      fun s hs ↦ congrFun (hx_eq_seq n ((neg_nonpos.mpr hτ_nn).trans hs.1) hs.2).symm i
    have hxt : (seq n).1 t = x t := (hx_eq_seq n ((neg_nonpos.mpr hτ_nn).trans ht0) ht_lt.le).symm
    have hlag0 : (seq n).1 (t - τ₀) 2 = x (t - τ₀) 2 := congrFun (hx_eq_seq n
      (by dsimp [τ]; linarith [le_max_left τ₀ τ₁, ht0]) (by linarith [ht_lt, hτ₀])).symm 2
    have hlag1 : (seq n).1 (t - τ₁) 3 = x (t - τ₁) 3 := congrFun (hx_eq_seq n
      (by dsimp [τ]; linarith [le_max_right τ₀ τ₁, ht0]) (by linarith [ht_lt, hτ₁])).symm 3
    rw [hxt, hlag0, hlag1] at hhd
    exact (hhd.congr hcongr.symm (congrFun hxt i).symm).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht_lt)))
        fun s (hs : s ∈ Ici 0 ∩ Iio _) ↦ ⟨hs.1, hs.2.le⟩)
  · have ht0 : 0 ≤ t := ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / h)
    have ht_lt : t < (n : ℝ) * h := (div_lt_iff₀ hh_pos).mp hn
    rw [hx_eq_seq n ((neg_nonpos.mpr hτ_nn).trans ht0) ht_lt.le]
    exact (seq n).2.2.1 t ⟨(neg_nonpos.mpr hτ_nn).trans ht0, ht_lt.le⟩

/-- Semiflow existence and invariance corollary to Proposition 5: for positive
delays $\tau_0, \tau_1 > 0$ and any continuous initial history
$\boldsymbol{\phi} \in C([-\tau, 0], \mathcal{A})$, there exists a unique global trajectory on
$[0, \infty)$ extending $\boldsymbol{\phi}$, and both $\mathbf{x}(t) \in \mathcal{A}$ and its
shifted history segment $\mathbf{x}_t \in C([-\tau, 0], \mathcal{A})$ remain in $\mathcal{A}$ for
all $t \ge 0$. -/
theorem prop5_semiflow_invariantSetA_dde {r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    (φ : C(Icc (-max τ₀ τ₁) 0, Fin 4 → ℝ))
    (hφ : ∀ ξ : Icc (-max τ₀ τ₁) 0, φ ξ ∈ invariantSetA γ μ) :
    ∃ x : ℝ → Fin 4 → ℝ,
      (∀ ξ : Icc (-max τ₀ τ₁) 0, x ξ.1 = φ ξ) ∧
      IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x (Ici 0) ∧
      (∀ y : ℝ → Fin 4 → ℝ, (∀ ξ : Icc (-max τ₀ τ₁) 0, y ξ.1 = φ ξ) →
        IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ y (Ici 0) → EqOn y x (Ici 0)) ∧
      (∀ t ≥ 0, x t ∈ invariantSetA γ μ) ∧
      ∀ t ≥ 0, ∀ (hx : ContinuousOn x (Icc (t - max τ₀ τ₁) t))
        (ξ : Icc (-max τ₀ τ₁) 0),
        historySegment (max τ₀ τ₁) x t hx ξ ∈ invariantSetA γ μ := by
  have hφ_D : ∀ ξ : Icc (-max τ₀ τ₁) 0, φ ξ ∈ fullDomain := fun ξ ↦
    ((mem_invariantSetA_iff γ μ (φ ξ)).mp (hφ ξ)).1
  obtain ⟨x, hx_hist, hx_sol, _⟩ := exists_isFullDDESolution_Ici_zero
    hτ₀ hτ₁ hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1 hε hεp φ hφ_D
  obtain ⟨hx_A, hseg_A⟩ := prop5_invariantSetA_dde hτ₀.le hτ₁.le hr₀ hr₁ hk₀ hk₁
    hμ0 hμ1 hγ0 hγ1 hε hεp φ hφ hx_hist hx_sol
  refine ⟨x, hx_hist, hx_sol, fun y hy_hist hy_sol ↦ ?_, hx_A, hseg_A⟩
  exact eqOn_of_isFullDDESolution_Ici_zero hτ₀ hτ₁ hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1 hε hεp
    (fun ξ hξ ↦ by rw [hy_hist ⟨ξ, hξ⟩]; exact hφ_D ⟨ξ, hξ⟩)
    (fun ξ hξ ↦ (hy_hist ⟨ξ, hξ⟩).trans (hx_hist ⟨ξ, hξ⟩).symm) hy_sol hx_sol

/-- Global forward existence on $[0, \infty)$ via the method of steps for the three-variable
delayed DVG complementation system (`IsCompDDESolution`) starting from any continuous initial
history $\boldsymbol{\phi} \in C([-\tau, 0], \tilde{\mathcal{D}})$ ($\tau > 0$). -/
theorem exists_isCompDDESolution_Ici_zero {r₀ μ γ k₀ ε εₚ τ : ℝ}
    (hτ : 0 < τ) (hr₀ : 0 ≤ r₀) (hk₀ : 0 ≤ k₀) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    (φ : C(Icc (-τ) 0, Fin 3 → ℝ))
    (hφ : ∀ ξ : Icc (-τ) 0, φ ξ ∈ compDomain) :
    ∃ x : ℝ → Fin 3 → ℝ, (∀ ξ : Icc (-τ) 0, x ξ.1 = φ ξ) ∧
      IsCompDDESolution r₀ μ γ k₀ ε εₚ τ x (Ici 0) ∧
      ∀ t ≥ 0, x t ∈ compDomain := by
  have hmax : max τ τ = τ := max_self τ
  let restrict : Icc (-max τ τ) 0 → Icc (-τ) 0 :=
    fun ξ ↦ ⟨ξ.1, by simpa [hmax] using ξ.2⟩
  have hrestrict : Continuous restrict := continuous_subtype_val.subtype_mk _
  let Φ : C(Icc (-max τ τ) 0, Fin 4 → ℝ) :=
    ⟨fun ξ ↦ embedCompToFull (φ (restrict ξ)),
      (continuous_pi fun i ↦ by
        fin_cases i <;> dsimp only
        · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl]
          simpa only [embedCompToFull_zero, Function.comp_def] using
            (continuous_pi_iff.mp φ.continuous 0).comp hrestrict
        · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl]
          simpa only [embedCompToFull_one, Function.comp_def] using
            (continuous_pi_iff.mp φ.continuous 1).comp hrestrict
        · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl]
          simpa only [embedCompToFull_two, Function.comp_def] using
            (continuous_pi_iff.mp φ.continuous 2).comp hrestrict
        · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]
          simp only [embedCompToFull_three]
          exact continuous_const)⟩
  obtain ⟨X, hX_hist, hX_sol, hX_dom⟩ := exists_isFullDDESolution_Ici_zero
    hτ hτ hr₀ zero_le_one hk₀ le_rfl hμ0 hμ1 hγ0 hγ1 hε hεp Φ
    fun ξ ↦ (embedCompToFull_mem_fullDomain_iff _).mpr (hφ _)
  let x : ℝ → Fin 3 → ℝ := fun t ↦ mkState3 (X t 0) (X t 1) (X t 2)
  have hX3 : ∀ t ≥ -τ, X t 3 = 0 := fun t ht ↦ by
    rcases le_total t 0 with ht0 | ht_nn
    · have hmem : t ∈ Icc (-max τ τ) 0 := by rw [hmax]; exact ⟨ht, ht0⟩
      simpa [Φ, embedCompToFull_three] using congrFun (hX_hist ⟨t, hmem⟩) 3
    · have hX_cont : ContinuousOn (fun s ↦ X s 3) (Icc 0 t) := fun s hs ↦
        (((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hX_sol s hs.1 3).mono
          Icc_subset_Ici_self).continuousWithinAt
      have hX_der : ∀ s ∈ Ico 0 t,
          HasDerivWithinAt (fun u ↦ X u 3) (-εₚ * X s 3) (Ici s) s := fun s hs ↦ by
        have h := ((isFullDDESolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hX_sol s hs.1 3).mono
          (Ici_subset_Ici.mpr hs.1)
        simpa [fullModelRHS_three, neg_mul] using h
      have h_zero_der : ∀ s ∈ Ico 0 t,
          HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (-εₚ * (0 : ℝ)) (Ici s) s := fun s _ ↦ by
        simpa using hasDerivWithinAt_const s (Ici s) (0 : ℝ)
      have hlip_lin : LipschitzOnWith ⟨|εₚ|, abs_nonneg _⟩ (fun z : ℝ ↦ -εₚ * z) univ :=
        LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
          rw [Real.dist_eq, Real.dist_eq, show -εₚ * a - -εₚ * b = -εₚ * (a - b) by ring, abs_mul,
            abs_neg]; rfl
      have h0mem : (0 : ℝ) ∈ Icc (-max τ τ) 0 := ⟨neg_nonpos.mpr (le_max_of_le_left hτ.le), le_rfl⟩
      exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hlip_lin) hX_cont hX_der
        (fun _ _ ↦ trivial) continuousOn_const h_zero_der (fun _ _ ↦ trivial)
        (by simpa [Φ, embedCompToFull_three] using congrFun (hX_hist ⟨0, h0mem⟩) 3)
        ⟨ht_nn, le_rfl⟩
  have h_embed : ∀ t ≥ -τ, embedCompToFull (x t) = X t := fun t ht ↦
    ext_state4 ((embedCompToFull_zero (x t)).trans (mkState3_zero _ _ _))
      ((embedCompToFull_one (x t)).trans (mkState3_one _ _ _))
      ((embedCompToFull_two (x t)).trans (mkState3_two _ _ _))
      ((embedCompToFull_three (x t)).trans (hX3 t ht).symm)
  refine ⟨x, fun ξ ↦ ext_state3
      (by
        dsimp [x]
        rw [mkState3_zero, hX_hist ⟨ξ.1, by rw [hmax]; exact ξ.2⟩]
        exact embedCompToFull_zero _)
      (by
        dsimp [x]
        rw [mkState3_one, hX_hist ⟨ξ.1, by rw [hmax]; exact ξ.2⟩]
        exact embedCompToFull_one _)
      (by
        dsimp [x]
        rw [mkState3_two, hX_hist ⟨ξ.1, by rw [hmax]; exact ξ.2⟩]
        exact embedCompToFull_two _),
    (isCompDDESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ τ τ x (Ici 0)).mpr ?_,
    fun t ht ↦ (embedCompToFull_mem_fullDomain_iff (x t)).mp
      (by rw [h_embed t (by linarith)]; exact hX_dom t ht)⟩
  rw [isFullDDESolution_def] at hX_sol ⊢
  intro t ht i
  have ht0 : 0 ≤ t := ht
  have h1 := hX_sol t ht i
  rw [← h_embed t (by linarith), ← h_embed (t - τ) (by linarith)] at h1
  exact h1.congr (fun s (hs : s ∈ Ici 0) ↦ by
      have hs0 : 0 ≤ s := hs
      exact congrFun (h_embed s (by linarith)) i)
    (congrFun (h_embed t (by linarith)) i)

/-- Global forward uniqueness on $[0, \infty)$ for solutions of the three-variable delayed
complementation system (`IsCompDDESolution`) with positive delay $\tau > 0$ agreeing on the
initial history interval $[-\tau, 0]$. -/
theorem eqOn_of_isCompDDESolution_Ici_zero {r₀ μ γ k₀ ε εₚ τ : ℝ}
    (hτ : 0 < τ) (hr₀ : 0 ≤ r₀) (hk₀ : 0 ≤ k₀) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x y : ℝ → Fin 3 → ℝ}
    (hx_hist : ∀ ξ ∈ Icc (-τ) 0, x ξ ∈ compDomain)
    (hxy_hist : ∀ ξ ∈ Icc (-τ) 0, x ξ = y ξ)
    (hx_sol : IsCompDDESolution r₀ μ γ k₀ ε εₚ τ x (Ici 0))
    (hy_sol : IsCompDDESolution r₀ μ γ k₀ ε εₚ τ y (Ici 0)) :
    EqOn x y (Ici 0) := by
  have hmax : max τ τ = τ := max_self τ
  have hfull := eqOn_of_isFullDDESolution_Ici_zero hτ hτ hr₀ zero_le_one hk₀ le_rfl
    hμ0 hμ1 hγ0 hγ1 hε hεp
    (x := fun t ↦ embedCompToFull (x t)) (y := fun t ↦ embedCompToFull (y t))
    (fun ξ hξ ↦ (embedCompToFull_mem_fullDomain_iff _).mpr (hx_hist ξ (by rwa [hmax] at hξ)))
    (fun ξ hξ ↦ congrArg embedCompToFull (hxy_hist ξ (by rwa [hmax] at hξ)))
    ((isCompDDESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ τ τ x (Ici 0)).mp hx_sol)
    ((isCompDDESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ τ τ y (Ici 0)).mp hy_sol)
  exact fun _ ht ↦ embedCompToFull_injective (hfull ht)

end Papers.arxiv_2609_13310

end
