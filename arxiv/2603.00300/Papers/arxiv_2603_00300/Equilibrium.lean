module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Xiaoqian Gong, Alexander Keimer,
   "Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model",
   arXiv:2603.00300, https://arxiv.org/abs/2603.00300. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00300.Model

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relative Headway--Velocity Formulation and Equilibrium Uniqueness

This module formalizes Section 3.2 of the paper: the equivalent reformulation of the
$N + 1$-vehicle Bando--FtL system in terms of space headways $h_i = x_{i-1} - x_i - l$ and
relative velocities $\Delta v_i = v_{i-1} - v_i$ when the leader travels at constant velocity
$v^*$, and existence and uniqueness of the equilibrium state $(h_i, \Delta v_i) = (V^{-1}(v^*), 0)$
for finitely and infinitely many vehicles.

## Main declarations

* `IsRelativeBandoFtLSol`: solution of the relative headway and relative velocity system
  (Definition 3.12, Eqs. (3.18a)–(3.18e)).
* `isBandoFtLSol_to_isRelativeBandoFtLSol` / `isRelativeBandoFtLSol_to_isBandoFtLSol`:
  equivalence between the position--velocity system and the relative system (Remark 3.12a,
  Eq. (3.19)).
* `IsRelativeEquilibrium` / `existsUnique_relativeEquilibrium`: existence and uniqueness of
  the equilibrium $v_i = v^*$, $h_i = h^* = V^{-1}(v^*)$ for all $i \in \{2, \dots, N + 1\}$
  (Lemma 3.11, `def: equilibrium`).
* `IsInfiniteRelativeEquilibrium` / `existsUnique_infiniteRelativeEquilibrium`: extension of
  equilibrium uniqueness to infinitely many vehicles (Remark 3.12).

## Source correspondence

* `ex_article.tex`, `assum_leading_const_v`, `system_dyn_new`, `def_h_rv`, `def: equilibrium`
  (Section 3.2).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2603_00300

/-! ### Relative headway and relative velocity formulation (Definition 3.12, Remark 3.12a) -/

/-- Reconstructed vehicle velocity $v_{k+1}(s) = v^* - \sum_{j < k} \Delta v_j(s)$ from the
relative velocities $\Delta v_j = v_j - v_{j+1}$ when $v_0 \equiv v^*$. -/
noncomputable def reconstructedVel {N : ℕ} (vStar : ℝ) (dv : Fin N → ℝ → ℝ) :
    (k : ℕ) → ℝ → ℝ
  | 0 => fun _ ↦ vStar
  | k + 1 => fun s ↦ if hk : k < N then reconstructedVel vStar dv k s - dv ⟨k, hk⟩ s else vStar

lemma reconstructedVel_zero {N : ℕ} (vStar : ℝ) (dv : Fin N → ℝ → ℝ) (s : ℝ) :
    reconstructedVel vStar dv 0 s = vStar := by
  simp [reconstructedVel]

lemma reconstructedVel_succ {N : ℕ} (vStar : ℝ) (dv : Fin N → ℝ → ℝ)
    {k : ℕ} (hk : k < N) (s : ℝ) :
    reconstructedVel vStar dv (k + 1) s = reconstructedVel vStar dv k s - dv ⟨k, hk⟩ s := by
  simp [reconstructedVel, hk]

lemma reconstructedVel_sub {N : ℕ} (vStar : ℝ) (dv : Fin N → ℝ → ℝ)
    {k : ℕ} (hk : k < N) (s : ℝ) :
    reconstructedVel vStar dv k s - reconstructedVel vStar dv (k + 1) s = dv ⟨k, hk⟩ s := by
  rw [reconstructedVel_succ vStar dv hk s]
  ring

/-- Integral solution $(h, \Delta v)$ to the relative headway and relative velocity formulation
(Definition 3.12, Eqs. (3.18a)–(3.18e)) on $[0, T]$ when the leader travels at constant velocity
$v^*$. Here $k \in \mathrm{Fin}\, N$ indexes follower $i = k + 2 \in \{2, \dots, N + 1\}$. -/
structure IsRelativeBandoFtLSol {N : ℕ} (α β : ℝ) (V : OptimalVelocityFn) (T vStar : ℝ)
    (h₀ dv₀ : Fin N → ℝ) (h dv : Fin N → ℝ → ℝ) : Prop where
  /-- Positivity of space headways $h_i(t) > 0$ on $[0, T]$. -/
  headway_pos : ∀ k : Fin N, ∀ t ∈ Icc (0 : ℝ) T, 0 < h k t
  /-- Initial conditions $(h_i(0), \Delta v_i(0)) = (h_{i,0}, \Delta v_{i,0})$. -/
  init_eq : ∀ k : Fin N, h k 0 = h₀ k ∧ dv k 0 = dv₀ k
  /-- Integrability of relative velocities $\Delta v_i$ on $[0, T]$. -/
  dv_integrable : ∀ k : Fin N, IntervalIntegrable (dv k) volume 0 T
  /-- Space headway integral equation $\dot{h}_i = \Delta v_i$. -/
  headway_eq : ∀ k : Fin N, ∀ t ∈ Icc (0 : ℝ) T,
    h k t = h₀ k + ∫ s in (0 : ℝ)..t, dv k s
  /-- Integrability of follower accelerations on $[0, T]$. -/
  acc_integrable : ∀ (k : ℕ) (hk : k < N),
    IntervalIntegrable
      (fun s ↦ bandoAcc α β V (h ⟨k, hk⟩ s) (reconstructedVel vStar dv (k + 1) s)
        (reconstructedVel vStar dv k s)) volume 0 T
  /-- Relative velocity integral equation for the first follower ($i = 2$, $k = 0$):
  $\Delta \dot{v}_2 = -\mathrm{Acc}(h_2, v_2, v^*)$. -/
  dv_zero_eq : ∀ (hN : 0 < N), ∀ t ∈ Icc (0 : ℝ) T,
    dv ⟨0, hN⟩ t = dv₀ ⟨0, hN⟩ +
      ∫ s in (0 : ℝ)..t,
        (-bandoAcc α β V (h ⟨0, hN⟩ s) (reconstructedVel vStar dv 1 s) vStar)
  /-- Relative velocity integral equation for subsequent followers ($i = k + 3 \ge 3$):
  $\Delta \dot{v}_{k+3} = \mathrm{Acc}(h_{k+2}, v_{k+2}, v_{k+1}) -
  \mathrm{Acc}(h_{k+3}, v_{k+3}, v_{k+2})$. -/
  dv_succ_eq : ∀ (k : ℕ) (hk : k + 1 < N), ∀ t ∈ Icc (0 : ℝ) T,
    dv ⟨k + 1, hk⟩ t = dv₀ ⟨k + 1, hk⟩ +
      ∫ s in (0 : ℝ)..t,
        (bandoAcc α β V (h ⟨k, Nat.lt_of_succ_lt hk⟩ s) (reconstructedVel vStar dv (k + 1) s)
            (reconstructedVel vStar dv k s) -
          bandoAcc α β V (h ⟨k + 1, hk⟩ s) (reconstructedVel vStar dv (k + 2) s)
            (reconstructedVel vStar dv (k + 1) s))

private lemma reconstructedVel_eq_of_vel {N : ℕ} {vStar : ℝ} {v : Fin (N + 1) → ℝ → ℝ}
    {s : ℝ} (hv0 : v 0 s = vStar) (k : ℕ) (hk : k ≤ N) :
    reconstructedVel vStar
      (fun (j : Fin N) u ↦ v ⟨j.1, Nat.lt_succ_of_lt j.2⟩ u - v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ u)
      k s = v ⟨k, Nat.lt_succ_of_le hk⟩ s := by
  induction k with
  | zero => exact hv0.symm
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    rw [reconstructedVel_succ vStar _ hk_lt s, ih hk_lt.le]
    ring

/-- Forward direction of Remark 3.12a: any Bando-FtL solution $(x, v)$ with constant leader
velocity $v_1 \equiv v^*$ induces a solution $(h, \Delta v)$ of the relative system via
$h_i = x_{i-1} - x_i - l$ and $\Delta v_i = v_{i-1} - v_i$. -/
theorem isBandoFtLSol_to_isRelativeBandoFtLSol
    {N : ℕ} {α β l T vStar : ℝ} {V : OptimalVelocityFn}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v : Fin (N + 1) → ℝ → ℝ}
    (hT : 0 ≤ T) (hv₀_lead : v₀ 0 = vStar)
    (hsol : IsBandoFtLSol α β l V T (fun _ ↦ vStar) x₀ v₀ x v) :
    let h₀ : Fin N → ℝ := fun k ↦
      x₀ ⟨k.1, Nat.lt_succ_of_lt k.2⟩ - x₀ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ - l
    let dv₀ : Fin N → ℝ := fun k ↦
      v₀ ⟨k.1, Nat.lt_succ_of_lt k.2⟩ - v₀ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
    let h : Fin N → ℝ → ℝ := fun k t ↦
      x ⟨k.1, Nat.lt_succ_of_lt k.2⟩ t - x ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ t - l
    let dv : Fin N → ℝ → ℝ := fun k t ↦
      v ⟨k.1, Nat.lt_succ_of_lt k.2⟩ t - v ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ t
    IsRelativeBandoFtLSol α β V T vStar h₀ dv₀ h dv := by
  intro h₀ dv₀ h dv
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h_rec_on_icc : ∀ {s : ℝ} (hs : s ∈ Icc 0 T) (k : ℕ) (hk : k ≤ N),
      reconstructedVel vStar dv k s = v ⟨k, Nat.lt_succ_of_le hk⟩ s :=
    fun hs k hk ↦ reconstructedVel_eq_of_vel (hsol.leader_vel _ hs) k hk
  refine
    { headway_pos := fun k t ht ↦ hsol.headway_pos k.1 k.2 t ht
      init_eq := fun k ↦ by
        refine ⟨?_, ?_⟩
        · dsimp [h, h₀]
          have hx1 := hsol.pos_eq ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 0 h0_mem
          have hx2 := hsol.pos_eq ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ 0 h0_mem
          simp only [intervalIntegral.integral_same, add_zero] at hx1 hx2
          rw [hx1, hx2]
        · dsimp [dv, dv₀]
          have hv1 : v ⟨k.1, Nat.lt_succ_of_lt k.2⟩ 0 = v₀ ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := by
            rcases k with ⟨_ | k', hk⟩
            · have h0_idx : (⟨0, Nat.lt_succ_of_lt hk⟩ : Fin (N + 1)) = 0 := rfl
              rw [h0_idx, hsol.leader_vel 0 h0_mem, hv₀_lead]
            · have hv := hsol.vel_eq k' (Nat.lt_of_succ_lt hk) 0 h0_mem
              simpa using hv
          have hv2 := hsol.vel_eq k.1 k.2 0 h0_mem
          simp only [intervalIntegral.integral_same, add_zero] at hv2
          rw [hv1, hv2]
      dv_integrable := fun k ↦
        (hsol.vel_integrable ⟨k.1, Nat.lt_succ_of_lt k.2⟩).sub
          (hsol.vel_integrable ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
      headway_eq := fun k t ht ↦ by
        dsimp [h, h₀]
        have hx1 := hsol.pos_eq ⟨k.1, Nat.lt_succ_of_lt k.2⟩ t ht
        have hx2 := hsol.pos_eq ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ t ht
        have hint := intervalIntegral.integral_sub
          ((hsol.vel_integrable ⟨k.1, Nat.lt_succ_of_lt k.2⟩).mono_set
            (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
          ((hsol.vel_integrable ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).mono_set
            (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
        dsimp [dv]
        rw [hint]
        linarith
      acc_integrable := fun k hk ↦ by
        refine (hsol.acc_integrable k hk).congr fun s hs ↦ ?_
        have hs_icc : s ∈ Icc 0 T := by
          rw [uIoc_of_le hT] at hs
          exact Ioc_subset_Icc_self hs
        dsimp [h]
        rw [h_rec_on_icc hs_icc (k + 1) (Nat.succ_le_of_lt hk),
          h_rec_on_icc hs_icc k (Nat.le_of_lt hk)]
      dv_zero_eq := fun hN t ht ↦ by
        have hv0_t : v 0 t = vStar := hsol.leader_vel t ht
        have hv1_t := hsol.vel_eq 0 hN t ht
        have hcongr : EqOn
            (fun s ↦ bandoAcc α β V (h ⟨0, hN⟩ s) (reconstructedVel vStar dv 1 s) vStar)
            (fun s ↦ bandoAcc α β V
              (x ⟨0, Nat.lt_succ_of_lt hN⟩ s - x ⟨1, Nat.succ_lt_succ hN⟩ s - l)
              (v ⟨1, Nat.succ_lt_succ hN⟩ s) (v ⟨0, Nat.lt_succ_of_lt hN⟩ s))
            (uIcc 0 t) := by
          intro s hs
          have hs_icc := uIcc_subset_Icc h0_mem ht hs
          dsimp [h]
          rw [h_rec_on_icc hs_icc 1 (Nat.succ_le_of_lt hN), hsol.leader_vel s hs_icc]
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_congr hcongr]
        dsimp [dv, dv₀]
        have h1_idx : (⟨0 + 1, Nat.succ_lt_succ hN⟩ : Fin (N + 1)) =
            ⟨1, Nat.succ_lt_succ hN⟩ := rfl
        rw [h1_idx] at hv1_t
        rw [hv0_t, hv1_t, hv₀_lead]
        abel
      dv_succ_eq := fun k hk t ht ↦ by
        have hk_lt : k < N := Nat.lt_of_succ_lt hk
        have hv1 := hsol.vel_eq k hk_lt t ht
        have hv2 := hsol.vel_eq (k + 1) hk t ht
        have hint1 := (hsol.acc_integrable k hk_lt).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
        have hint2 := (hsol.acc_integrable (k + 1) hk).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
        have hcongr : EqOn
            (fun s ↦
              bandoAcc α β V (h ⟨k, hk_lt⟩ s) (reconstructedVel vStar dv (k + 1) s)
                  (reconstructedVel vStar dv k s) -
                bandoAcc α β V (h ⟨k + 1, hk⟩ s) (reconstructedVel vStar dv (k + 2) s)
                  (reconstructedVel vStar dv (k + 1) s))
            (fun s ↦
              bandoAcc α β V
                  (x ⟨k, Nat.lt_succ_of_lt hk_lt⟩ s - x ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ s - l)
                  (v ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ s) (v ⟨k, Nat.lt_succ_of_lt hk_lt⟩ s) -
                bandoAcc α β V
                  (x ⟨k + 1, Nat.lt_succ_of_lt hk⟩ s - x ⟨k + 2, Nat.succ_lt_succ hk⟩ s - l)
                  (v ⟨k + 2, Nat.succ_lt_succ hk⟩ s) (v ⟨k + 1, Nat.lt_succ_of_lt hk⟩ s))
            (uIcc 0 t) := by
          intro s hs
          have hs_icc := uIcc_subset_Icc h0_mem ht hs
          dsimp [h]
          rw [h_rec_on_icc hs_icc k hk_lt.le, h_rec_on_icc hs_icc (k + 1) hk.le,
            h_rec_on_icc hs_icc (k + 2) (Nat.succ_le_of_lt hk)]
        have h2_idx : (⟨k + 1 + 1, Nat.succ_lt_succ hk⟩ : Fin (N + 1)) =
            ⟨k + 2, Nat.succ_lt_succ hk⟩ := rfl
        rw [h2_idx] at hv2 hint2
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hint1 hint2]
        dsimp [dv, dv₀]
        rw [h2_idx, hv1, hv2]
        simp only [bandoAcc_apply]
        linarith }

/-- Reconstructed initial positions $x_{i,0}$ from $x_{0,0}$ and initial headways $h_{j,0}$:
$x_{k+1,0} = x_{k,0} - h_{k,0} - l$. -/
noncomputable def reconstructedInitPos {N : ℕ} (l xLead₀ : ℝ) (h₀ : Fin N → ℝ) :
    (k : ℕ) → ℝ
  | 0 => xLead₀
  | k + 1 =>
    if hk : k < N then reconstructedInitPos l xLead₀ h₀ k - h₀ ⟨k, hk⟩ - l else xLead₀

lemma reconstructedInitPos_sub {N : ℕ} (l xLead₀ : ℝ) (h₀ : Fin N → ℝ)
    {k : ℕ} (hk : k < N) :
    reconstructedInitPos l xLead₀ h₀ k -
      reconstructedInitPos l xLead₀ h₀ (k + 1) - l = h₀ ⟨k, hk⟩ := by
  simp [reconstructedInitPos, hk]
  ring

/-- Backward direction of Remark 3.12a: any solution $(h, \Delta v)$ of the relative system with
nonnegative reconstructed velocities lifts to a solution $(x, v)$ of the original Bando-FtL system
with $v_0 \equiv v^*$. -/
theorem isRelativeBandoFtLSol_to_isBandoFtLSol
    {N : ℕ} {α β l T vStar xLead₀ : ℝ} {V : OptimalVelocityFn}
    {h₀ dv₀ : Fin N → ℝ} {h dv : Fin N → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hv_nonneg : ∀ (k : ℕ) (_hk : k ≤ N), ∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ reconstructedVel vStar dv k t)
    (hsol : IsRelativeBandoFtLSol α β V T vStar h₀ dv₀ h dv) :
    let x₀ : Fin (N + 1) → ℝ := fun i ↦ reconstructedInitPos l xLead₀ h₀ i.1
    let v₀ : Fin (N + 1) → ℝ := fun i ↦ reconstructedVel vStar (fun k _ ↦ dv₀ k) i.1 0
    let v : Fin (N + 1) → ℝ → ℝ := fun i t ↦ reconstructedVel vStar dv i.1 t
    let x : Fin (N + 1) → ℝ → ℝ := fun i t ↦ x₀ i + ∫ s in (0 : ℝ)..t, v i s
    IsBandoFtLSol α β l V T (fun _ ↦ vStar) x₀ v₀ x v := by
  intro x₀ v₀ v x
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hv_int : ∀ (k : ℕ) (hk : k ≤ N),
      IntervalIntegrable (reconstructedVel vStar dv k) volume 0 T := by
    intro k
    induction k with
    | zero =>
      intro _
      exact intervalIntegrable_const
    | succ k ih =>
      intro hk
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have hcongr : EqOn (reconstructedVel vStar dv (k + 1))
          (fun s ↦ reconstructedVel vStar dv k s - dv ⟨k, hk_lt⟩ s) (uIoc 0 T) :=
        fun s _ ↦ reconstructedVel_succ vStar dv hk_lt s
      exact ((ih hk_lt.le).sub (hsol.dv_integrable ⟨k, hk_lt⟩)).congr hcongr.symm
  have h_headway_rel : ∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
      x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l = h ⟨k, hk⟩ t := by
    intro k hk t ht
    dsimp [x, x₀, v]
    have hinit := reconstructedInitPos_sub l xLead₀ h₀ hk
    have hint1 := (hv_int k (Nat.le_of_lt hk)).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
    have hint2 := (hv_int (k + 1) (Nat.succ_le_of_lt hk)).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
    have hsub := intervalIntegral.integral_sub hint1 hint2
    have hcongr : EqOn
        (fun s ↦ reconstructedVel vStar dv k s - reconstructedVel vStar dv (k + 1) s)
        (dv ⟨k, hk⟩) (uIcc 0 t) :=
      fun s _ ↦ reconstructedVel_sub vStar dv hk s
    rw [intervalIntegral.integral_congr hcongr] at hsub
    have hheq := hsol.headway_eq ⟨k, hk⟩ t ht
    linarith
  have hv_eq_rec : ∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
      reconstructedVel vStar dv (k + 1) t =
        reconstructedVel vStar (fun j _ ↦ dv₀ j) (k + 1) 0 +
          ∫ s in (0 : ℝ)..t,
            bandoAcc α β V (h ⟨k, hk⟩ s) (reconstructedVel vStar dv (k + 1) s)
              (reconstructedVel vStar dv k s) := by
    intro k
    induction k with
    | zero =>
      intro hk t ht
      rw [reconstructedVel_succ vStar dv hk t, reconstructedVel_zero,
        reconstructedVel_succ vStar _ hk 0, reconstructedVel_zero, hsol.dv_zero_eq hk t ht]
      rw [intervalIntegral.integral_neg]
      simp_rw [reconstructedVel_zero]
      ring
    | succ k ih =>
      intro hk t ht
      have hk_lt : k < N := Nat.lt_of_succ_lt hk
      rw [reconstructedVel_succ vStar dv hk t, ih hk_lt t ht,
        reconstructedVel_succ vStar _ hk 0, hsol.dv_succ_eq k hk t ht]
      have hint1 := (hsol.acc_integrable k hk_lt).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
      have hint2 := (hsol.acc_integrable (k + 1) hk).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
      rw [intervalIntegral.integral_sub hint1 hint2]
      ring
  refine
    { leader_vel := fun _ _ ↦ rfl
      vel_nonneg := fun i t ht ↦ hv_nonneg i.1 (Nat.lt_succ_iff.mp i.2) t ht
      headway_pos := fun k hk t ht ↦ by
        rw [h_headway_rel k hk t ht]
        exact hsol.headway_pos ⟨k, hk⟩ t ht
      vel_integrable := fun i ↦ hv_int i.1 (Nat.lt_succ_iff.mp i.2)
      pos_eq := fun _ _ _ ↦ rfl
      acc_integrable := fun k hk ↦ by
        refine (hsol.acc_integrable k hk).congr fun s hs ↦ ?_
        have hs_icc : s ∈ Icc 0 T := by
          rw [uIoc_of_le hT] at hs
          exact Ioc_subset_Icc_self hs
        rw [h_headway_rel k hk s hs_icc]
      vel_eq := fun k hk t ht ↦ by
        dsimp [v, v₀]
        rw [hv_eq_rec k hk t ht]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs_icc := uIcc_subset_Icc h0_mem ht hs
        rw [h_headway_rel k hk s hs_icc, bandoAcc_apply] }

/-! ### Existence and uniqueness of equilibrium (Lemma 3.11, Remark 3.12) -/

/-- Equilibrium state $(h, \Delta v) \in \mathbb{R}_{>0}^N \times \mathbb{R}^N$ of the relative
Bando-FtL system (Lemma 3.11, `def: equilibrium`, Eqs. (3.18a)–(3.18e)) with constant leader
velocity $v^*$: every relative velocity $\Delta v_i = v_{i-1} - v_i$ vanishes and every follower
acceleration $\mathrm{Acc}(h_i, v_i, v_{i-1})$ vanishes. -/
def IsRelativeEquilibrium {N : ℕ} (α β vStar : ℝ) (V : OptimalVelocityFn)
    (hEq dvEq : Fin N → ℝ) : Prop :=
  (∀ k : Fin N, 0 < hEq k) ∧
  (∀ k : Fin N, dvEq k = 0) ∧
  (∀ (hN : 0 < N),
    -bandoAcc α β V (hEq ⟨0, hN⟩) (reconstructedVel vStar (fun k _ ↦ dvEq k) 1 0) vStar = 0) ∧
  (∀ (k : ℕ) (hk : k + 1 < N),
    bandoAcc α β V (hEq ⟨k, Nat.lt_of_succ_lt hk⟩)
        (reconstructedVel vStar (fun j _ ↦ dvEq j) (k + 1) 0)
        (reconstructedVel vStar (fun j _ ↦ dvEq j) k 0) -
      bandoAcc α β V (hEq ⟨k + 1, hk⟩)
        (reconstructedVel vStar (fun j _ ↦ dvEq j) (k + 2) 0)
        (reconstructedVel vStar (fun j _ ↦ dvEq j) (k + 1) 0) = 0)

/-- Existence and uniqueness of the equilibrium $(h_i, \Delta v_i) = (V^{-1}(v^*), 0)$ for all
$i \in \{2, \dots, N + 1\}$ (Lemma 3.11, `def: equilibrium`). -/
theorem existsUnique_relativeEquilibrium
    {N : ℕ} {α β vStar : ℝ} {V : OptimalVelocityFn}
    (hα : 0 < α) (hvStar_gt : V 0 < vStar) (hvStar_lt : vStar < V.vMax) :
    (∃! eqState : (Fin N → ℝ) × (Fin N → ℝ),
      IsRelativeEquilibrium α β vStar V eqState.1 eqState.2) ∧
    (∀ eqState : (Fin N → ℝ) × (Fin N → ℝ),
      IsRelativeEquilibrium α β vStar V eqState.1 eqState.2 ↔
        eqState.1 = (fun _ ↦ V.invVel vStar) ∧ eqState.2 = (fun _ ↦ 0)) := by
  have hvStar_ico : vStar ∈ Ico (V 0) V.vMax := ⟨hvStar_gt.le, hvStar_lt⟩
  have hhStar_pos : 0 < V.invVel vStar := V.invVel_pos ⟨hvStar_gt, hvStar_lt⟩
  let dvZero : Fin N → ℝ := fun _ ↦ 0
  have hrec_zero : ∀ (k : ℕ) (hk : k ≤ N),
      reconstructedVel vStar (fun j _ ↦ dvZero j) k 0 = vStar := by
    intro k
    induction k with
    | zero => intro _; rw [reconstructedVel_zero]
    | succ k ih =>
      intro hk
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      rw [reconstructedVel_succ vStar _ hk_lt 0, ih hk_lt.le]
      dsimp [dvZero]
      ring
  have hstar : IsRelativeEquilibrium (N := N) α β vStar V
      (fun _ ↦ V.invVel vStar) (fun _ ↦ 0) := by
    refine ⟨fun _ ↦ hhStar_pos, fun _ ↦ rfl, ?_, ?_⟩
    · intro hN
      rw [hrec_zero 1 (Nat.succ_le_of_lt hN),
        bandoAcc_eq_zero_at_eq α β V (V.apply_invVel hvStar_ico), neg_zero]
    · intro k hk
      rw [hrec_zero k (by omega), hrec_zero (k + 1) hk.le,
        hrec_zero (k + 2) (Nat.succ_le_of_lt hk),
        bandoAcc_eq_zero_at_eq α β V (V.apply_invVel hvStar_ico), sub_self]
  have huniq : ∀ eqState : (Fin N → ℝ) × (Fin N → ℝ),
      IsRelativeEquilibrium α β vStar V eqState.1 eqState.2 →
        eqState.1 = (fun _ ↦ V.invVel vStar) ∧ eqState.2 = (fun _ ↦ 0) := by
    rintro ⟨hEq, dvEq⟩ ⟨hh_pos, hdv_zero, hacc0, hacc_succ⟩
    have hdv_eq : dvEq = fun _ ↦ 0 := funext hdv_zero
    have hrec_eq : ∀ (k : ℕ) (hk : k ≤ N),
        reconstructedVel vStar (fun j _ ↦ dvEq j) k 0 = vStar := by
      rw [hdv_eq]
      exact hrec_zero
    have hacc_all : ∀ (k : ℕ) (hk : k < N), bandoAcc α β V (hEq ⟨k, hk⟩) vStar vStar = 0 := by
      intro k
      induction k with
      | zero =>
        intro hN
        have h0 := hacc0 hN
        rw [hrec_eq 1 (Nat.succ_le_of_lt hN)] at h0
        linarith
      | succ k ih =>
        intro hk
        have hk_lt : k < N := Nat.lt_of_succ_lt hk
        have hprev := ih hk_lt
        have hs := hacc_succ k hk
        rw [hrec_eq k hk_lt.le, hrec_eq (k + 1) hk.le,
          hrec_eq (k + 2) (Nat.succ_le_of_lt hk)] at hs
        linarith
    have hh_eq : hEq = fun _ ↦ V.invVel vStar := by
      ext ⟨k, hk⟩
      have ha := hacc_all k hk
      simp only [bandoAcc_apply, sub_self, zero_div, mul_zero, add_zero] at ha
      have hVh : V (hEq ⟨k, hk⟩) = vStar := by
        have : V (hEq ⟨k, hk⟩) - vStar = 0 := (mul_eq_zero.mp ha).resolve_left hα.ne'
        linarith
      exact V.strictMonoOn.injOn (hh_pos ⟨k, hk⟩).le hhStar_pos.le
        (hVh.trans (V.apply_invVel hvStar_ico).symm)
    exact ⟨hh_eq, hdv_eq⟩
  refine ⟨⟨⟨fun _ ↦ V.invVel vStar, fun _ ↦ 0⟩, hstar,
      fun eqState h ↦ Prod.ext (huniq eqState h).1 (huniq eqState h).2⟩, ?_⟩
  rintro ⟨hEq, dvEq⟩
  refine ⟨huniq ⟨hEq, dvEq⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact hstar

/-- Extension of equilibrium uniqueness to infinitely many vehicles indexed by $k \in \mathbb{N}$
(Remark 3.12). -/
def IsInfiniteRelativeEquilibrium (α β vStar : ℝ) (V : OptimalVelocityFn)
    (hEq dvEq : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < hEq k) ∧
  (∀ k : ℕ, dvEq k = 0) ∧
  (∀ k : ℕ, bandoAcc α β V (hEq k) vStar vStar = 0)

/-- Existence and uniqueness of the equilibrium $(h_k, \Delta v_k) = (V^{-1}(v^*), 0)$ for
infinitely many vehicles $k \in \mathbb{N}$ (Remark 3.12). -/
theorem existsUnique_infiniteRelativeEquilibrium
    {α β vStar : ℝ} {V : OptimalVelocityFn}
    (hα : 0 < α) (hvStar_gt : V 0 < vStar) (hvStar_lt : vStar < V.vMax) :
    (∃! eqState : (ℕ → ℝ) × (ℕ → ℝ),
      IsInfiniteRelativeEquilibrium α β vStar V eqState.1 eqState.2) ∧
    (∀ eqState : (ℕ → ℝ) × (ℕ → ℝ),
      IsInfiniteRelativeEquilibrium α β vStar V eqState.1 eqState.2 ↔
        eqState.1 = (fun _ ↦ V.invVel vStar) ∧ eqState.2 = (fun _ ↦ 0)) := by
  have hvStar_ico : vStar ∈ Ico (V 0) V.vMax := ⟨hvStar_gt.le, hvStar_lt⟩
  have hhStar_pos : 0 < V.invVel vStar := V.invVel_pos ⟨hvStar_gt, hvStar_lt⟩
  have hstar : IsInfiniteRelativeEquilibrium α β vStar V (fun _ ↦ V.invVel vStar) (fun _ ↦ 0) :=
    ⟨fun _ ↦ hhStar_pos, fun _ ↦ rfl,
      fun _ ↦ bandoAcc_eq_zero_at_eq α β V (V.apply_invVel hvStar_ico)⟩
  have huniq : ∀ eqState : (ℕ → ℝ) × (ℕ → ℝ),
      IsInfiniteRelativeEquilibrium α β vStar V eqState.1 eqState.2 →
        eqState.1 = (fun _ ↦ V.invVel vStar) ∧ eqState.2 = (fun _ ↦ 0) := by
    rintro ⟨hEq, dvEq⟩ ⟨hh_pos, hdv_zero, hacc_all⟩
    refine ⟨?_, funext hdv_zero⟩
    ext k
    have ha := hacc_all k
    simp only [bandoAcc_apply, sub_self, zero_div, mul_zero, add_zero] at ha
    have hVh : V (hEq k) = vStar := by
      have : V (hEq k) - vStar = 0 := (mul_eq_zero.mp ha).resolve_left hα.ne'
      linarith
    exact V.strictMonoOn.injOn (hh_pos k).le hhStar_pos.le
      (hVh.trans (V.apply_invVel hvStar_ico).symm)
  refine ⟨⟨⟨fun _ ↦ V.invVel vStar, fun _ ↦ 0⟩, hstar,
      fun eqState h ↦ Prod.ext (huniq eqState h).1 (huniq eqState h).2⟩, ?_⟩
  rintro ⟨hEq, dvEq⟩
  refine ⟨huniq ⟨hEq, dvEq⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact hstar

end Papers.arxiv_2603_00300
