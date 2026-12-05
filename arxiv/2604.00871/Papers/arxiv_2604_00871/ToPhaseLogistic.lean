module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, "Analytical
   characterisation of the Mi- and To-phases in HeMiTo dynamics: exponential growth and logistic
   saturation of toxic prion-like proteins", arXiv:2604.00871 (v1),
   https://arxiv.org/abs/2604.00871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BernoulliVerhulst
public import Papers.arxiv_2604_00871.HeterodimerModel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# To-Phase Dynamics and Logistic Growth Approximation

Formalization of Section 3.4 of Borgqvist (`arXiv:2604.00871v1`, Eqs. 32–46, Lemma 1, and
Theorem 3), proving under standard Lean axioms that near a linearly stable toxic steady state
`TSS = (u₂*, v₂*)`, the healthy species evolves on the slow `O(ε)` time scale and the toxic
species is locally approximated to order `O(τ³)` by a logistic growth law:

1. **Quasi steady-state of the healthy species (`lemma_quasi_at_zero`, `lemma_quasi_at_tss`,
   `lemma_quasi_gronwall_bound`)**:
   exact algebraic identity `healthyField c₁ c₂ ε f u v = ε * (v₂* - v * f(v) / f(v₂*)) -
   (c₂ + ε * v * f(v)) * (u - u₂*)` at a toxic steady-state root, stationarity at `TSS`, and
   `O(ε)` slow-manifold bounds on `|u(τ) - u₂*|` and `|du/dτ|` for trajectories initialized at
   `u(0) = u₂*`.
2. **Quasi steady-state algebraic reduction (`qssaHealthy`, `qssaPsi`, `qssaToxicField`,
   `IsQssaToxicSolOn`, `exists_local_qssaToxicSol`)**:
   solving `du/dτ = 0` yields `u = c₁ / (c₂ + ε * v * f(v))` and the reduced scalar ODE
   `dv/dτ = ε * v * Ψ(v)` with `Ψ(v) = c₁ * f(v) / (c₂ + ε * v * f(v)) - 1`, together with
   non-degeneracy `Ψ(v₂*) = 0`, `Ψ'(v₂*) < 0`, and positivity of the effective logistic growth
   rate `γ` and carrying capacity `κ` in a neighborhood of `v₂*`.
3. **Local `O(τ³)` logistic growth theorem (`logisticGrowthRate`, `logisticCarryingCapacity`,
   `logisticApprox`, `qssaToxicSol_sub_logisticApprox_isBigO`,
   `full2DTrajectory_sub_logisticApprox_bound`)**:
   equivalence of `logisticApprox γ κ v₀` with `ODE.bernoulliVerhulstSol γ κ 1 0 v₀`, matching
   derivatives up to second order at `τ = 0` to establish `v(τ) - v_log(τ) = O(τ³)` as `τ → 0`,
   and a Grönwall coupling estimate bounding the full 2D heterodimer trajectory against the
   logistic approximation.

## Main declarations

- `Papers.«arxiv-2604.00871».healthyField_eq_of_root`,
  `Papers.«arxiv-2604.00871».lemma_quasi_at_zero`,
  `Papers.«arxiv-2604.00871».lemma_quasi_at_tss`,
  `Papers.«arxiv-2604.00871».lemma_quasi_gronwall_bound`.
- `Papers.«arxiv-2604.00871».qssaHealthy`, `Papers.«arxiv-2604.00871».qssaPsi`,
  `Papers.«arxiv-2604.00871».qssaToxicField`,
  `Papers.«arxiv-2604.00871».toxicField_qssaHealthy_eq`,
  `Papers.«arxiv-2604.00871».IsQssaToxicSolOn`, `Papers.«arxiv-2604.00871».IsQssaToxicSol`,
  `Papers.«arxiv-2604.00871».exists_local_qssaToxicSol`.
- `Papers.«arxiv-2604.00871».qssaPsi_tss_eq_zero`,
  `Papers.«arxiv-2604.00871».deriv_qssaPsi_tss_neg`,
  `Papers.«arxiv-2604.00871».exists_nhds_tss_qssaPsi_deriv_neg`.
- `Papers.«arxiv-2604.00871».logisticGrowthRate`,
  `Papers.«arxiv-2604.00871».logisticCarryingCapacity`,
  `Papers.«arxiv-2604.00871».logisticApprox`,
  `Papers.«arxiv-2604.00871».logisticApprox_eq_bernoulliVerhulstSol`,
  `Papers.«arxiv-2604.00871».hasDerivAt_logisticApprox`,
  `Papers.«arxiv-2604.00871».qssaToxicSol_sub_logisticApprox_isBigO`,
  `Papers.«arxiv-2604.00871».full2DTrajectory_sub_logisticApprox_bound`.

## Source correspondence

- `2026_Borgqvist_HeMiTo_exponential_logistic_arxiv.tex`
  (`arXiv:2604.00871v1`, Section 3.4):
  - Lemma 1 (`\label{lemma:quasi}`, Eqs. `\eqref{eq:u_TSS}`–`\eqref{eq:u_time_scale}`):
    `healthyField_eq_of_root`, `lemma_quasi_at_zero`, `lemma_quasi_at_tss`,
    `lemma_quasi_gronwall_bound`.
  - Eqs. (34)–(35) (`\label{eq:scalar_v}`) and Eq. `\eqref{eq:psi}`:
    `qssaHealthy`, `qssaPsi`, `qssaToxicField`, `toxicField_qssaHealthy_eq`,
    `IsQssaToxicSolOn`, `IsQssaToxicSol`, `exists_local_qssaToxicSol`.
  - Theorem 3 (`\label{thm:logistic}`, Eqs. `\eqref{eq:logistic}`–`\eqref{eq:psi}`):
    `logisticGrowthRate`, `logisticCarryingCapacity`, `logisticApprox`,
    `logisticApprox_eq_bernoulliVerhulstSol`, `hasDerivAt_logisticApprox`,
    `qssaToxicSol_sub_logisticApprox_isBigO`, `full2DTrajectory_sub_logisticApprox_bound`.

## Formalization notes

See `README.md#formalization-notes` (§§2–3) regarding `τ = 0` vs. `τ > 0` in Lemma 1
(`\label{lemma:quasi}`, Eq. `\eqref{eq:u_TSS}`) and the QSSA scalar ODE vs. full 2D trajectory
initialized at `u(0) = u₂*` in Theorem 3 (`\label{thm:logistic}`, Eq. `\eqref{eq:logistic}`),
illustrated in `ExamplesAndErrata.lean`.
-/

public section

namespace Papers.arxiv_2604_00871

open Asymptotics Filter Set Topology

/-! ### 1. Quasi Steady-State of the Healthy Species Near TSS (Lemma 1) -/

section QuasiSteadyState

/-- Exact algebraic decomposition of `healthyField` around the toxic steady state
`u₂* = 1 / f(v₂*)` when `ε ≠ 0` and `v₂*` is a toxic steady-state root. -/
theorem healthyField_eq_of_root {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hε : ε ≠ 0) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) (u v : ℝ) :
    healthyField c₁ c₂ ε f u v =
      ε * (v₂Star - v * f v / f v₂Star) -
        (c₂ + ε * v * f v) * (u - toxicSteadyStateU f v₂Star) := by
  have hf_ne : f v₂Star ≠ 0 := hroot.2.1.ne'
  have hc := c₁_sub_div_eq_mul_of_root hε hroot
  rw [healthyField_apply, toxicSteadyStateU_apply]
  field_simp [hf_ne]
  field_simp [hf_ne] at hc
  linarith

/-- Lemma 1 (initial derivative at `τ = 0`): when `u(0) = u₂*` and `v(0) = v₀`, the healthy
species satisfies `du/dτ|_{τ = 0} = ε * (v₂* - v₀ * f(v₀) / f(v₂*))`. -/
theorem lemma_quasi_at_zero {c₁ c₂ ε v₂Star v₀ : ℝ} {f u v : ℝ → ℝ} {s : Set ℝ}
    (hε : ε ≠ 0) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star)
    (hsol : IsHeterodimerSolOn c₁ c₂ ε f u v s) (h0 : (0 : ℝ) ∈ s)
    (hu0 : u 0 = toxicSteadyStateU f v₂Star) (hv0 : v 0 = v₀) :
    HasDerivWithinAt u (ε * (v₂Star - v₀ * f v₀ / f v₂Star)) s 0 := by
  have hd := (hsol 0 h0).1
  rw [hu0, hv0, healthyField_eq_of_root hε hroot] at hd
  simpa using hd

/-- Exact stationarity at the toxic steady state: when `u = u₂*` and `v = v₂*`,
`healthyField c₁ c₂ ε f u v = 0`. -/
theorem lemma_quasi_at_tss {c₁ c₂ ε v₂Star u v : ℝ} {f : ℝ → ℝ}
    (hε : ε ≠ 0) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star)
    (hu : u = toxicSteadyStateU f v₂Star) (hv : v = v₂Star) :
    healthyField c₁ c₂ ε f u v = 0 := by
  have hf_ne : f v₂Star ≠ 0 := hroot.2.1.ne'
  rw [hu, hv, healthyField_eq_of_root hε hroot, mul_div_cancel_right₀ _ hf_ne]
  ring

/-- Comparison principle on `[0, T]`: a continuous function starting at `≤ 0` whose derivative is
`≤ 0` wherever it is strictly positive remains `≤ 0` on `[0, T]`. -/
private theorem nonpos_of_deriv_nonpos_where_pos {T : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 T))
    (hφ' : ∀ t ∈ Ioo 0 T, HasDerivAt φ (φ' t) t)
    (h0 : φ 0 ≤ 0)
    (hneg : ∀ t ∈ Ioo 0 T, 0 < φ t → φ' t ≤ 0) :
    ∀ τ ∈ Icc 0 T, φ τ ≤ 0 := by
  intro τ hτ
  by_contra! hpos
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 (fun h ↦ by subst h; linarith)
  let S : Set ℝ := {t ∈ Icc 0 τ | φ t ≤ 0}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hτ_pos.le⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨τ, fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S :=
    (hφ.mono (Icc_subset_Icc_right hτ.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht₀_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  set t₀ := sSup S
  have ht₀_lt : t₀ < τ :=
    lt_of_le_of_ne ht₀_mem.1.2 (fun h ↦ absurd (h ▸ ht₀_mem.2) (not_le_of_gt hpos))
  have hgt : ∀ t ∈ Ioc t₀ τ, 0 < φ t := by
    intro t ht
    by_contra! hle
    exact not_le_of_gt ht.1 (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  have ht₀_eq : φ t₀ = 0 := by
    refine le_antisymm ht₀_mem.2 ?_
    have hcont : ContinuousWithinAt φ (Ioi t₀) t₀ :=
      (hφ t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans hτ.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioc_mem_nhdsGT ht₀_lt) fun t ht ↦
          ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.trans hτ.2⟩)
    exact ge_of_tendsto hcont
      (Filter.mem_of_superset (Ioc_mem_nhdsGT ht₀_lt) fun t ht ↦ (hgt t ht).le)
  have hanti : AntitoneOn φ (Icc t₀ τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ τ)
      (hφ.mono (Icc_subset_Icc ht₀_mem.1.1 hτ.2)) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have ht_Ioo : t ∈ Ioo 0 T := ⟨ht₀_mem.1.1.trans_lt ht.1, ht.2.trans_le hτ.2⟩
      exact (hφ' t ht_Ioo).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht_Ioo : t ∈ Ioo 0 T := ⟨ht₀_mem.1.1.trans_lt ht.1, ht.2.trans_le hτ.2⟩
      rw [(hφ' t ht_Ioo).deriv]
      exact hneg t ht_Ioo (hgt t ⟨ht.1, ht.2.le⟩)
  have hle_t₀ : φ τ ≤ φ t₀ := hanti ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
  linarith

/-- Lemma 1 (`O(ε)` slow-manifold bound, Eq. 33): if `(u, v)` solves the heterodimer ODE on
`[0, T]` with `u(0) = u₂*`, `|v₂* - v(τ) f(v(τ)) / f(v₂*)| ≤ M`, and `0 ≤ v(τ) f(v(τ)) ≤ B`, then
`|u(τ) - u₂*| ≤ ε * M * τ` and `|du/dτ| ≤ ε * M * (1 + (c₂ + ε * B) * τ)` on `[0, T]`. -/
theorem lemma_quasi_gronwall_bound {c₁ c₂ ε v₂Star T M B : ℝ} {f u v : ℝ → ℝ}
    (hc₂ : 0 ≤ c₂) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star)
    (hsol : IsHeterodimerSolOn c₁ c₂ ε f u v (Icc 0 T))
    (hu0 : u 0 = toxicSteadyStateU f v₂Star)
    (hvM : ∀ τ ∈ Icc 0 T, |v₂Star - v τ * f (v τ) / f v₂Star| ≤ M)
    (hvB : ∀ τ ∈ Icc 0 T, 0 ≤ v τ * f (v τ) ∧ v τ * f (v τ) ≤ B) :
    ∀ τ ∈ Icc 0 T,
      |u τ - toxicSteadyStateU f v₂Star| ≤ ε * M * τ ∧
        |healthyField c₁ c₂ ε f (u τ) (v τ)| ≤ ε * M * (1 + (c₂ + ε * B) * τ) := by
  have hε_ne : ε ≠ 0 := by
    intro h0
    have h := hroot.2.2
    rw [h0, div_zero, zero_mul] at h
    linarith [hroot.1]
  set uStar := toxicSteadyStateU f v₂Star
  have hu_cont : ContinuousOn u (Icc 0 T) := hsol.continuousOn.1
  have hw_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun t ↦ u t - uStar) (healthyField c₁ c₂ ε f (u t) (v t)) t := by
    intro t ht
    have hd := (hsol t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa using hd.sub_const uStar
  have hupper : ∀ τ ∈ Icc 0 T, (u τ - uStar) - ε * M * τ ≤ 0 := by
    refine nonpos_of_deriv_nonpos_where_pos
      (φ' := fun t ↦ healthyField c₁ c₂ ε f (u t) (v t) - ε * M)
      ((hu_cont.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id))
      (fun t ht ↦ ?_) (by simp [hu0, uStar]) (fun t ht hpos ↦ ?_)
    · convert (hw_deriv t ht).sub ((hasDerivAt_id t).const_mul (ε * M)) using 1
      · ext τ; dsimp
      · ring
    · have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hw_pos : 0 < u t - uStar := by
        have hnonneg : 0 ≤ ε * M * t := by have := ht.1.le; positivity
        linarith
      have hcoeff : 0 ≤ c₂ + ε * v t * f (v t) := by
        have hvf : 0 ≤ v t * f (v t) := (hvB t ht_icc).1
        have hmul : ε * v t * f (v t) = ε * (v t * f (v t)) := by ring
        rw [hmul]
        positivity
      have hr_le : ε * (v₂Star - v t * f (v t) / f v₂Star) ≤ ε * M :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hvM t ht_icc)) hε
      rw [healthyField_eq_of_root hε_ne hroot]
      have hdiss : 0 ≤ (c₂ + ε * v t * f (v t)) * (u t - uStar) :=
        mul_nonneg hcoeff hw_pos.le
      linarith
  have hlower : ∀ τ ∈ Icc 0 T, -(u τ - uStar) - ε * M * τ ≤ 0 := by
    refine nonpos_of_deriv_nonpos_where_pos
      (φ' := fun t ↦ -healthyField c₁ c₂ ε f (u t) (v t) - ε * M)
      (((hu_cont.sub continuousOn_const).neg).sub (continuousOn_const.mul continuousOn_id))
      (fun t ht ↦ ?_) (by simp [hu0, uStar]) (fun t ht hpos ↦ ?_)
    · convert (hw_deriv t ht).neg.sub ((hasDerivAt_id t).const_mul (ε * M)) using 1
      · ext τ; dsimp
      · ring
    · have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hw_neg : u t - uStar < 0 := by
        have hnonneg : 0 ≤ ε * M * t := by have := ht.1.le; positivity
        linarith
      have hcoeff : 0 ≤ c₂ + ε * v t * f (v t) := by
        have hvf : 0 ≤ v t * f (v t) := (hvB t ht_icc).1
        have hmul : ε * v t * f (v t) = ε * (v t * f (v t)) := by ring
        rw [hmul]
        positivity
      have hr_ge : -(ε * M) ≤ ε * (v₂Star - v t * f (v t) / f v₂Star) := by
        have habs : |ε * (v₂Star - v t * f (v t) / f v₂Star)| ≤ ε * M := by
          rw [abs_mul, abs_of_nonneg hε]
          exact mul_le_mul_of_nonneg_left (hvM t ht_icc) hε
        exact (abs_le.mp habs).1
      rw [healthyField_eq_of_root hε_ne hroot]
      have hdiss : (c₂ + ε * v t * f (v t)) * (u t - uStar) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcoeff hw_neg.le
      linarith
  intro τ hτ
  have hw_abs : |u τ - uStar| ≤ ε * M * τ :=
    abs_le.mpr ⟨by linarith [hlower τ hτ], by linarith [hupper τ hτ]⟩
  refine ⟨hw_abs, ?_⟩
  rw [healthyField_eq_of_root hε_ne hroot]
  have h1 : |ε * (v₂Star - v τ * f (v τ) / f v₂Star)| ≤ ε * M := by
    rw [abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (hvM τ hτ) hε
  have hcoeff_nonneg : 0 ≤ c₂ + ε * v τ * f (v τ) := by
    have hvf : 0 ≤ v τ * f (v τ) := (hvB τ hτ).1
    have hmul : ε * v τ * f (v τ) = ε * (v τ * f (v τ)) := by ring
    rw [hmul]
    positivity
  have hcoeff_le : c₂ + ε * v τ * f (v τ) ≤ c₂ + ε * B := by
    have hmul : ε * v τ * f (v τ) = ε * (v τ * f (v τ)) := by ring
    rw [hmul]
    gcongr
    exact (hvB τ hτ).2
  have h2 : |(c₂ + ε * v τ * f (v τ)) * (u τ - uStar)| ≤ (c₂ + ε * B) * (ε * M * τ) := by
    rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    exact mul_le_mul hcoeff_le hw_abs (abs_nonneg _) (by positivity)
  calc
    |ε * (v₂Star - v τ * f (v τ) / f v₂Star) - (c₂ + ε * v τ * f (v τ)) * (u τ - uStar)|
      ≤ |ε * (v₂Star - v τ * f (v τ) / f v₂Star)| +
          |(c₂ + ε * v τ * f (v τ)) * (u τ - uStar)| := abs_sub _ _
    _ ≤ ε * M + (c₂ + ε * B) * (ε * M * τ) := add_le_add h1 h2
    _ = ε * M * (1 + (c₂ + ε * B) * τ) := by ring

end QuasiSteadyState

/-! ### 2. QSSA Algebraic Relation and Reduced Scalar ODE (Eqs. 34–35, 39) -/

section ReducedQssaOde

/-- Quasi steady-state healthy concentration `u_QSSA(v) = c₁ / (c₂ + ε * v * f(v))` (Eq. 34). -/
@[expose] noncomputable def qssaHealthy (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  c₁ / (c₂ + ε * v * f v)

theorem qssaHealthy_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) :
    qssaHealthy c₁ c₂ ε f = fun v ↦ c₁ / (c₂ + ε * v * f v) := rfl

@[simp, grind =] theorem qssaHealthy_apply (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    qssaHealthy c₁ c₂ ε f v = c₁ / (c₂ + ε * v * f v) := rfl

/-- Auxiliary QSSA function `Ψ(v) = c₁ * f(v) / (c₂ + ε * v * f(v)) - 1` (Eq. 39). -/
@[expose] noncomputable def qssaPsi (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  c₁ * f v / (c₂ + ε * v * f v) - 1

theorem qssaPsi_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) :
    qssaPsi c₁ c₂ ε f = fun v ↦ c₁ * f v / (c₂ + ε * v * f v) - 1 := rfl

@[simp, grind =] theorem qssaPsi_apply (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    qssaPsi c₁ c₂ ε f v = c₁ * f v / (c₂ + ε * v * f v) - 1 := rfl

/-- Right-hand side `ε * v * Ψ(v)` of the reduced scalar QSSA toxic ODE (Eq. 35). -/
@[expose] noncomputable def qssaToxicField (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ε * v * qssaPsi c₁ c₂ ε f v

theorem qssaToxicField_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) :
    qssaToxicField c₁ c₂ ε f = fun v ↦ ε * v * qssaPsi c₁ c₂ ε f v := rfl

@[simp, grind =] theorem qssaToxicField_apply (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    qssaToxicField c₁ c₂ ε f v = ε * v * qssaPsi c₁ c₂ ε f v := rfl

/-- Substituting `u = qssaHealthy c₁ c₂ ε f v` into `toxicField` produces
`qssaToxicField c₁ c₂ ε f v`. -/
theorem toxicField_qssaHealthy_eq (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    toxicField ε f (qssaHealthy c₁ c₂ ε f v) v = qssaToxicField c₁ c₂ ε f v := by
  simp only [toxicField_apply, qssaHealthy_apply, qssaToxicField_apply, qssaPsi_apply]
  ring

/-- Trajectory `v` solves the reduced scalar QSSA toxic ODE `dv/dτ = ε * v * Ψ(v)` within
`s ⊆ ℝ`. -/
@[expose] def IsQssaToxicSolOn (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ τ ∈ s, HasDerivWithinAt v (qssaToxicField c₁ c₂ ε f (v τ)) s τ

theorem isQssaToxicSolOn_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ → ℝ) (s : Set ℝ) :
    IsQssaToxicSolOn c₁ c₂ ε f v s =
      (∀ τ ∈ s, HasDerivWithinAt v (qssaToxicField c₁ c₂ ε f (v τ)) s τ) := rfl

@[simp, grind =] theorem isQssaToxicSolOn_iff (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ → ℝ)
    (s : Set ℝ) :
    IsQssaToxicSolOn c₁ c₂ ε f v s ↔
      ∀ τ ∈ s, HasDerivWithinAt v (qssaToxicField c₁ c₂ ε f (v τ)) s τ := Iff.rfl

/-- Subset restriction of `IsQssaToxicSolOn`. -/
theorem IsQssaToxicSolOn.mono {c₁ c₂ ε : ℝ} {f v : ℝ → ℝ} {s₁ s₂ : Set ℝ}
    (h : IsQssaToxicSolOn c₁ c₂ ε f v s₂) (hs : s₁ ⊆ s₂) :
    IsQssaToxicSolOn c₁ c₂ ε f v s₁ :=
  fun τ hτ ↦ (h τ (hs hτ)).mono hs

/-- Continuity of a QSSA toxic trajectory on `s`. -/
theorem IsQssaToxicSolOn.continuousOn {c₁ c₂ ε : ℝ} {f v : ℝ → ℝ} {s : Set ℝ}
    (h : IsQssaToxicSolOn c₁ c₂ ε f v s) :
    ContinuousOn v s :=
  fun τ hτ ↦ (h τ hτ).continuousWithinAt

/-- Interior points of `s` admit full two-sided derivatives for `IsQssaToxicSolOn`. -/
theorem IsQssaToxicSolOn.hasDerivAt {c₁ c₂ ε : ℝ} {f v : ℝ → ℝ} {s : Set ℝ} {τ : ℝ}
    (h : IsQssaToxicSolOn c₁ c₂ ε f v s) (hs : s ∈ 𝓝 τ) :
    HasDerivAt v (qssaToxicField c₁ c₂ ε f (v τ)) τ :=
  (h τ (mem_of_mem_nhds hs)).hasDerivAt hs

/-- Trajectory `v` solves the reduced scalar QSSA toxic ODE globally on `ℝ`. -/
@[expose] def IsQssaToxicSol (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ τ, HasDerivAt v (qssaToxicField c₁ c₂ ε f (v τ)) τ

theorem isQssaToxicSol_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ → ℝ) :
    IsQssaToxicSol c₁ c₂ ε f v =
      (∀ τ, HasDerivAt v (qssaToxicField c₁ c₂ ε f (v τ)) τ) := rfl

@[simp, grind =] theorem isQssaToxicSol_iff (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v : ℝ → ℝ) :
    IsQssaToxicSol c₁ c₂ ε f v ↔
      ∀ τ, HasDerivAt v (qssaToxicField c₁ c₂ ε f (v τ)) τ := Iff.rfl

/-- Local `C^n` regularity of `qssaPsi` around `v₀` when `c₂ + ε * v₀ * f(v₀) ≠ 0`. -/
private theorem contDiffAt_qssaPsi {n : ℕ} {c₁ c₂ ε v₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ n f v₀) (hden : c₂ + ε * v₀ * f v₀ ≠ 0) :
    ContDiffAt ℝ n (qssaPsi c₁ c₂ ε f) v₀ := by
  obtain ⟨U, hU_nhds, hfU⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  have hcont : ContinuousAt (fun v ↦ c₂ + ε * v * f v) v₀ :=
    continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul hf.continuousAt)
  have hne_nhds : ∀ᶠ v in 𝓝 v₀, c₂ + ε * v * f v ≠ 0 := hcont.eventually_ne hden
  obtain ⟨V, hV_sub, hV_open, hv₀_V⟩ :=
    eventually_nhds_iff.mp (Filter.inter_mem hU_nhds hne_nhds)
  have hfV : ContDiffOn ℝ n f V := hfU.mono (fun v hv ↦ (hV_sub v hv).1)
  have hdenV : ContDiffOn ℝ n (fun v ↦ c₂ + ε * v * f v) V :=
    contDiffOn_const.add ((contDiffOn_const.mul contDiffOn_id).mul hfV)
  have hpsiV : ContDiffOn ℝ n (qssaPsi c₁ c₂ ε f) V := by
    have hdiv : ContDiffOn ℝ n ((fun v ↦ c₁ * f v) / (fun v ↦ c₂ + ε * v * f v)) V :=
      (contDiffOn_const.mul hfV).div hdenV (fun v hv ↦ (hV_sub v hv).2)
    simpa [qssaPsi_def, Pi.div_def] using hdiv.sub contDiffOn_const
  exact hpsiV.contDiffAt (hV_open.mem_nhds hv₀_V)

/-- Local `C^n` regularity of `qssaToxicField` around `v₀` when `c₂ + ε * v₀ * f(v₀) ≠ 0`. -/
private theorem contDiffAt_qssaToxicField {n : ℕ} {c₁ c₂ ε v₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ n f v₀) (hden : c₂ + ε * v₀ * f v₀ ≠ 0) :
    ContDiffAt ℝ n (qssaToxicField c₁ c₂ ε f) v₀ := by
  simpa [qssaToxicField_def] using
    (contDiffAt_const.mul contDiffAt_id).mul (contDiffAt_qssaPsi hf hden)

/-- Local existence of solutions to the reduced scalar QSSA toxic ODE around `τ₀` when `f` is
`C¹` and `c₂ + ε * v₀ * f(v₀) ≠ 0`. -/
theorem exists_local_qssaToxicSol (c₁ c₂ ε v₀ τ₀ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hden : c₂ + ε * v₀ * f v₀ ≠ 0) :
    ∃ v : ℝ → ℝ, ∃ δ > (0 : ℝ),
      v τ₀ = v₀ ∧ IsQssaToxicSolOn c₁ c₂ ε f v (Ioo (τ₀ - δ) (τ₀ + δ)) := by
  have hfieldAt : ContDiffAt ℝ 1 (qssaToxicField c₁ c₂ ε f) v₀ :=
    contDiffAt_qssaToxicField hf.contDiffAt hden
  obtain ⟨v, hv0, δ, hδ, hv⟩ :=
    hfieldAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ τ₀
  exact ⟨v, δ, hδ, hv0, fun τ hτ ↦ (hv τ hτ).hasDerivWithinAt⟩

/-- At any toxic steady-state root `v₂*` (`0 < c₂`, `0 < ε`), `Ψ(v₂*) = 0`. -/
theorem qssaPsi_tss_eq_zero {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) :
    qssaPsi c₁ c₂ ε f v₂Star = 0 := by
  have hv₂ : 0 < v₂Star := hroot.1
  have hfv₂ : 0 < f v₂Star := hroot.2.1
  have hden : 0 < c₂ + ε * v₂Star * f v₂Star := by positivity
  have hc := c₁_mul_f_eq_of_root hε.ne' hroot
  rw [qssaPsi_apply, hc, div_self hden.ne', sub_self]

/-- Pointwise derivative of `qssaPsi` when `f` is differentiable at `v` and
`c₂ + ε * v * f(v) ≠ 0`. -/
theorem hasDerivAt_qssaPsi {c₁ c₂ ε v : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f v) (hden : c₂ + ε * v * f v ≠ 0) :
    HasDerivAt (qssaPsi c₁ c₂ ε f)
      (c₁ * (c₂ * deriv f v - ε * f v ^ 2) / (c₂ + ε * v * f v) ^ 2) v := by
  have hfv : HasDerivAt f (deriv f v) v := hf.hasDerivAt
  have hnum : HasDerivAt (fun x ↦ c₁ * f x) (c₁ * deriv f v) v := hfv.const_mul c₁
  have hvf : HasDerivAt (fun x ↦ x * f x) (1 * f v + v * deriv f v) v :=
    (hasDerivAt_id v).mul hfv
  have hden_d : HasDerivAt (fun x ↦ c₂ + ε * x * f x) (ε * (1 * f v + v * deriv f v)) v := by
    have heq : (fun x ↦ c₂ + ε * x * f x) = (fun x ↦ c₂ + ε * (x * f x)) := by
      ext x; ring
    rw [heq]
    exact (hvf.const_mul ε).const_add c₂
  refine ((hnum.div hden_d hden).sub_const 1).congr_deriv ?_
  field_simp [hden]
  ring

/-- Derivative formula `deriv (qssaPsi c₁ c₂ ε f) v` when `f` is differentiable at `v` and
`c₂ + ε * v * f(v) ≠ 0`. -/
theorem deriv_qssaPsi_eq {c₁ c₂ ε v : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f v) (hden : c₂ + ε * v * f v ≠ 0) :
    deriv (qssaPsi c₁ c₂ ε f) v =
      c₁ * (c₂ * deriv f v - ε * f v ^ 2) / (c₂ + ε * v * f v) ^ 2 :=
  (hasDerivAt_qssaPsi hf hden).deriv

/-- Non-degeneracy at a linearly stable toxic steady state (`0 < c₂`, `0 < ε`):
`Ψ'(v₂*) < 0`. -/
theorem deriv_qssaPsi_tss_neg {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hf : DifferentiableAt ℝ f v₂Star)
    (hstab : IsStableToxicSteadyState c₁ c₂ ε f v₂Star) :
    deriv (qssaPsi c₁ c₂ ε f) v₂Star < 0 := by
  have hv₂ : 0 < v₂Star := hstab.1.1
  have hfv₂ : 0 < f v₂Star := hstab.1.2.1
  have hf' : deriv f v₂Star ≤ 0 := hstab.2.2.2
  have hc₁ : 0 < c₁ := by
    have hsub := c₁_sub_mul_v₂Star_pos hc₂ hε.ne' hstab.1
    have hprod : 0 < ε * v₂Star := mul_pos hε hv₂
    linarith
  have hden : 0 < c₂ + ε * v₂Star * f v₂Star := by positivity
  rw [deriv_qssaPsi_eq hf hden.ne']
  have h1 : c₂ * deriv f v₂Star ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₂.le hf'
  have h2 : 0 < ε * f v₂Star ^ 2 := by positivity
  have hnum_neg : c₁ * (c₂ * deriv f v₂Star - ε * f v₂Star ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hc₁ (by linarith)
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hden)

end ReducedQssaOde

/-! ### 3. Effective Logistic Parameters and Closed-Form Logistic Approximation -/

section LogisticParameters

/-- Effective logistic growth rate `γ = ε * (Ψ(v₀) - v₀ * Ψ'(v₀))` (Eq. 37). -/
@[expose] noncomputable def logisticGrowthRate (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₀ : ℝ) : ℝ :=
  ε * (qssaPsi c₁ c₂ ε f v₀ - v₀ * deriv (qssaPsi c₁ c₂ ε f) v₀)

theorem logisticGrowthRate_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) :
    logisticGrowthRate c₁ c₂ ε f =
      fun v₀ ↦ ε * (qssaPsi c₁ c₂ ε f v₀ - v₀ * deriv (qssaPsi c₁ c₂ ε f) v₀) := rfl

@[simp, grind =] theorem logisticGrowthRate_apply (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₀ : ℝ) :
    logisticGrowthRate c₁ c₂ ε f v₀ =
      ε * (qssaPsi c₁ c₂ ε f v₀ - v₀ * deriv (qssaPsi c₁ c₂ ε f) v₀) := rfl

/-- Effective logistic carrying capacity `κ = v₀ - Ψ(v₀) / Ψ'(v₀)` (Eq. 38). -/
@[expose] noncomputable def logisticCarryingCapacity (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₀ : ℝ) : ℝ :=
  v₀ - qssaPsi c₁ c₂ ε f v₀ / deriv (qssaPsi c₁ c₂ ε f) v₀

theorem logisticCarryingCapacity_def (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) :
    logisticCarryingCapacity c₁ c₂ ε f =
      fun v₀ ↦ v₀ - qssaPsi c₁ c₂ ε f v₀ / deriv (qssaPsi c₁ c₂ ε f) v₀ := rfl

@[simp, grind =] theorem logisticCarryingCapacity_apply (c₁ c₂ ε : ℝ) (f : ℝ → ℝ) (v₀ : ℝ) :
    logisticCarryingCapacity c₁ c₂ ε f v₀ =
      v₀ - qssaPsi c₁ c₂ ε f v₀ / deriv (qssaPsi c₁ c₂ ε f) v₀ := rfl

/-- Exact algebraic relation `γ = -ε * Ψ'(v₀) * κ` when `Ψ'(v₀) ≠ 0`. -/
theorem logisticGrowthRate_eq_neg_mul {c₁ c₂ ε v₀ : ℝ} {f : ℝ → ℝ}
    (hψ' : deriv (qssaPsi c₁ c₂ ε f) v₀ ≠ 0) :
    logisticGrowthRate c₁ c₂ ε f v₀ =
      -ε * deriv (qssaPsi c₁ c₂ ε f) v₀ * logisticCarryingCapacity c₁ c₂ ε f v₀ := by
  rw [logisticGrowthRate_apply, logisticCarryingCapacity_apply]
  field_simp [hψ']
  ring

/-- Equivalence between the logistic vector field `γ * v * (1 - v / κ)` and the first-order
Taylor expansion `ε * v * (Ψ(v₀) + Ψ'(v₀) * (v - v₀))` of the QSSA vector field. -/
theorem logisticField_eq_taylor {c₁ c₂ ε v₀ : ℝ} {f : ℝ → ℝ}
    (hψ' : deriv (qssaPsi c₁ c₂ ε f) v₀ ≠ 0)
    (hκ : logisticCarryingCapacity c₁ c₂ ε f v₀ ≠ 0) (v : ℝ) :
    logisticGrowthRate c₁ c₂ ε f v₀ * v * (1 - v / logisticCarryingCapacity c₁ c₂ ε f v₀) =
      ε * v * (qssaPsi c₁ c₂ ε f v₀ + deriv (qssaPsi c₁ c₂ ε f) v₀ * (v - v₀)) := by
  rw [logisticGrowthRate_eq_neg_mul hψ']
  set κ := logisticCarryingCapacity c₁ c₂ ε f v₀
  have h1 : -ε * deriv (qssaPsi c₁ c₂ ε f) v₀ * κ * v * (1 - v / κ) =
      -ε * deriv (qssaPsi c₁ c₂ ε f) v₀ * v * (κ - v) := by
    field_simp [hκ]
  rw [h1]
  dsimp [κ]
  field_simp [hψ']
  ring

/-- At `v₀ = v₂*`, `logisticGrowthRate c₁ c₂ ε f v₂* = -ε * v₂* * Ψ'(v₂*)`. -/
theorem logisticGrowthRate_tss {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) :
    logisticGrowthRate c₁ c₂ ε f v₂Star = -ε * v₂Star * deriv (qssaPsi c₁ c₂ ε f) v₂Star := by
  rw [logisticGrowthRate_apply, qssaPsi_tss_eq_zero hc₂ hε hroot]
  ring

/-- At `v₀ = v₂*`, `logisticCarryingCapacity c₁ c₂ ε f v₂* = v₂*`. -/
theorem logisticCarryingCapacity_tss {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star) :
    logisticCarryingCapacity c₁ c₂ ε f v₂Star = v₂Star := by
  rw [logisticCarryingCapacity_apply, qssaPsi_tss_eq_zero hc₂ hε hroot, zero_div, sub_zero]

/-- Non-degeneracy in a neighborhood of `v₂*`: when `f` is `C¹` and `TSS` is linearly stable
(`0 < c₂`, `0 < ε`), there exists `δ > 0` such that for all `v ∈ (v₂* - δ, v₂* + δ)`,
`c₂ + ε * v * f(v) > 0`, `Ψ'(v) < 0`, `γ(v) > 0`, and `κ(v) > 0`. -/
theorem exists_nhds_tss_qssaPsi_deriv_neg {c₁ c₂ ε v₂Star : ℝ} {f : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hf : ContDiff ℝ 1 f)
    (hstab : IsStableToxicSteadyState c₁ c₂ ε f v₂Star) :
    ∃ δ > (0 : ℝ), ∀ v ∈ Ioo (v₂Star - δ) (v₂Star + δ),
      0 < c₂ + ε * v * f v ∧
        deriv (qssaPsi c₁ c₂ ε f) v < 0 ∧
        0 < logisticGrowthRate c₁ c₂ ε f v ∧
        0 < logisticCarryingCapacity c₁ c₂ ε f v := by
  have hv₂ : 0 < v₂Star := hstab.1.1
  have hfv₂ : 0 < f v₂Star := hstab.1.2.1
  have hden_pos : 0 < c₂ + ε * v₂Star * f v₂Star := by positivity
  have hψ'_neg : deriv (qssaPsi c₁ c₂ ε f) v₂Star < 0 :=
    deriv_qssaPsi_tss_neg hc₂ hε ((hf.differentiable one_ne_zero).differentiableAt) hstab
  have hγ_pos : 0 < logisticGrowthRate c₁ c₂ ε f v₂Star := by
    rw [logisticGrowthRate_tss hc₂ hε hstab.1]
    have h1 : 0 < ε * v₂Star := mul_pos hε hv₂
    have h2 : 0 < -deriv (qssaPsi c₁ c₂ ε f) v₂Star := neg_pos.mpr hψ'_neg
    nlinarith
  have hκ_pos : 0 < logisticCarryingCapacity c₁ c₂ ε f v₂Star := by
    rw [logisticCarryingCapacity_tss hc₂ hε hstab.1]
    exact hv₂
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hden_cont : Continuous (fun v ↦ c₂ + ε * v * f v) :=
    continuous_const.add ((continuous_const.mul continuous_id).mul hf_cont)
  have hden_nhds : ∀ᶠ v in 𝓝 v₂Star, 0 < c₂ + ε * v * f v :=
    hden_cont.continuousAt.eventually (Ioi_mem_nhds hden_pos)
  have hψ_cont : ContinuousAt (qssaPsi c₁ c₂ ε f) v₂Star :=
    (contDiffAt_qssaPsi hf.contDiffAt hden_pos.ne').continuousAt
  have hψ'_cont : ContinuousAt (deriv (qssaPsi c₁ c₂ ε f)) v₂Star := by
    have hformula : ContinuousAt
        (fun v ↦ c₁ * (c₂ * deriv f v - ε * f v ^ 2) / (c₂ + ε * v * f v) ^ 2) v₂Star := by
      refine ContinuousAt.div ?_ (hden_cont.continuousAt.pow 2) (sq_pos_of_pos hden_pos).ne'
      exact continuousAt_const.mul ((continuousAt_const.mul hf'_cont.continuousAt).sub
        (continuousAt_const.mul (hf_cont.continuousAt.pow 2)))
    refine hformula.congr ?_
    filter_upwards [hden_nhds] with v hv
    exact (deriv_qssaPsi_eq (hf.differentiable one_ne_zero).differentiableAt hv.ne').symm
  have hψ'_nhds : ∀ᶠ v in 𝓝 v₂Star, deriv (qssaPsi c₁ c₂ ε f) v < 0 :=
    hψ'_cont.eventually (Iio_mem_nhds hψ'_neg)
  have hγ_cont : ContinuousAt (logisticGrowthRate c₁ c₂ ε f) v₂Star := by
    rw [logisticGrowthRate_def]
    exact continuousAt_const.mul (hψ_cont.sub (continuousAt_id.mul hψ'_cont))
  have hκ_cont : ContinuousAt (logisticCarryingCapacity c₁ c₂ ε f) v₂Star := by
    rw [logisticCarryingCapacity_def]
    exact continuousAt_id.sub (hψ_cont.div hψ'_cont hψ'_neg.ne)
  have hall : ∀ᶠ v in 𝓝 v₂Star,
      0 < c₂ + ε * v * f v ∧
        deriv (qssaPsi c₁ c₂ ε f) v < 0 ∧
        0 < logisticGrowthRate c₁ c₂ ε f v ∧
        0 < logisticCarryingCapacity c₁ c₂ ε f v :=
    hden_nhds.and (hψ'_nhds.and
      ((hγ_cont.eventually (Ioi_mem_nhds hγ_pos)).and
        (hκ_cont.eventually (Ioi_mem_nhds hκ_pos))))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hall
  refine ⟨δ, hδ, fun v hv ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [hv.2], by linarith [hv.1]⟩

/-- Closed-form logistic growth approximation
`v_log(τ) = κ / (1 + ((κ - v₀) / v₀) * exp(-γ * τ))` (Eq. 36). -/
@[expose] noncomputable def logisticApprox (γ κ v₀ τ : ℝ) : ℝ :=
  κ / (1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ))

theorem logisticApprox_def (γ κ v₀ : ℝ) :
    logisticApprox γ κ v₀ = fun τ ↦ κ / (1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ)) := rfl

@[simp, grind =] theorem logisticApprox_apply (γ κ v₀ τ : ℝ) :
    logisticApprox γ κ v₀ τ = κ / (1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ)) := rfl

/-- Initial value `logisticApprox γ κ v₀ 0 = v₀` for `κ ≠ 0` and `v₀ ≠ 0`. -/
theorem logisticApprox_zero {γ κ v₀ : ℝ} (hκ : κ ≠ 0) (hv₀ : v₀ ≠ 0) :
    logisticApprox γ κ v₀ 0 = v₀ := by
  rw [logisticApprox_apply, mul_zero, Real.exp_zero, mul_one]
  field_simp [hκ, hv₀]
  ring

/-- Identification of `logisticApprox γ κ v₀` with the `θ = 1`, `t₀ = 0` canonical
Bernoulli–Verhulst solution `ODE.bernoulliVerhulstSol γ κ 1 0 v₀` when `0 < κ` and `0 < v₀`. -/
theorem logisticApprox_eq_bernoulliVerhulstSol {γ κ v₀ : ℝ}
    (hκ : 0 < κ) (hv₀ : 0 < v₀) (τ : ℝ) :
    logisticApprox γ κ v₀ τ = ODE.bernoulliVerhulstSol γ κ 1 0 v₀ τ := by
  rw [logisticApprox_apply, ODE.bernoulliVerhulstSol_theta_one_eq_verhulst hκ.ne', sub_zero]
  field_simp [hv₀.ne']

/-- Pointwise derivative `dv_log/dτ = γ * v_log(τ) * (1 - v_log(τ) / κ)` (Eq. 45) whenever
`κ ≠ 0` and the denominator `1 + ((κ - v₀) / v₀) * exp(-γ * τ)` is nonzero. -/
theorem hasDerivAt_logisticApprox {γ κ v₀ τ : ℝ}
    (hκ : κ ≠ 0) (hden : 1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ) ≠ 0) :
    HasDerivAt (logisticApprox γ κ v₀)
      (γ * logisticApprox γ κ v₀ τ * (1 - logisticApprox γ κ v₀ τ / κ)) τ := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (-γ * t)) (Real.exp (-γ * τ) * (-γ)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (-γ)).exp
  have hd : HasDerivAt (fun t ↦ 1 + ((κ - v₀) / v₀) * Real.exp (-γ * t))
      (((κ - v₀) / v₀) * (Real.exp (-γ * τ) * (-γ))) τ :=
    (hexp.const_mul ((κ - v₀) / v₀)).const_add 1
  have hdiv : HasDerivAt (fun t ↦ κ / (1 + ((κ - v₀) / v₀) * Real.exp (-γ * t)))
      ((0 * (1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ)) -
          κ * (((κ - v₀) / v₀) * (Real.exp (-γ * τ) * (-γ)))) /
        (1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ)) ^ 2) τ :=
    (hasDerivAt_const τ κ).div hd hden
  refine hdiv.congr_deriv ?_
  rw [logisticApprox_apply]
  set c := (κ - v₀) / v₀
  set e := Real.exp (-γ * τ)
  have h1 : 1 - κ / (1 + c * e) / κ = 1 - 1 / (1 + c * e) := by field_simp [hκ]
  rw [h1]
  field_simp [hden]
  ring

end LogisticParameters

/-! ### 4. Local `O(τ³)` Logistic Approximation and Full 2D Error Bound (Theorem 3) -/

section LogisticApproximationTheorem

/-- Local `C³` smoothness bootstrap around `τ = 0` for any solution `v` of the scalar QSSA ODE
when `f` is `C³` and `c₂ + ε * v₀ * f(v₀) ≠ 0`. -/
private theorem qssaToxicSol_contDiffOn_three {c₁ c₂ ε v₀ : ℝ} {f v : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiff ℝ 3 f) (hden : c₂ + ε * v₀ * f v₀ ≠ 0)
    (hsol : IsQssaToxicSolOn c₁ c₂ ε f v s) (hs : s ∈ 𝓝 0) (hv0 : v 0 = v₀) :
    ∃ r > (0 : ℝ), Icc (-r) r ⊆ s ∧ ContDiffOn ℝ 3 v (Ioo (-r) r) := by
  set F := qssaToxicField c₁ c₂ ε f
  have hF_at : ContDiffAt ℝ 3 F v₀ := contDiffAt_qssaToxicField hf.contDiffAt hden
  obtain ⟨U, hU_nhds, hFU⟩ := hF_at.contDiffOn (m := 3) le_rfl (by simp)
  have hv_cont : ContinuousAt v 0 := (hsol.hasDerivAt hs).continuousAt
  have hvU : ∀ᶠ τ in 𝓝 0, v τ ∈ U := by
    rw [← hv0] at hU_nhds
    exact hv_cont hU_nhds
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem hs hvU)
  set r' := r / 2
  have hr' : 0 < r' := half_pos hr
  have hsub_s : Icc (-r') r' ⊆ s := by
    intro τ hτ
    have : τ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      dsimp only [r'] at hτ
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact (hball this).1
  have hsub_U : MapsTo v (Ioo (-r') r') U := by
    intro τ hτ
    have : τ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      dsimp only [r'] at hτ
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact (hball this).2
  have hopen : IsOpen (Ioo (-r') r') := isOpen_Ioo
  have hderiv_eq : EqOn (deriv v) (F ∘ v) (Ioo (-r') r') := by
    intro τ hτ
    have hnhds : s ∈ 𝓝 τ := mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2)
      (Ioo_subset_Icc_self.trans hsub_s)
    exact (hsol.hasDerivAt hnhds).deriv
  have hv_diff : DifferentiableOn ℝ v (Ioo (-r') r') := by
    intro τ hτ
    have hnhds : s ∈ 𝓝 τ := mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2)
      (Ioo_subset_Icc_self.trans hsub_s)
    exact (hsol.hasDerivAt hnhds).differentiableAt.differentiableWithinAt
  have hv_c1 : ContDiffOn ℝ 1 v (Ioo (-r') r') := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨hv_diff, fun h ↦ absurd h (by simp), ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact ((hFU.of_le (show (0 : WithTop ℕ∞) ≤ 3 by decide)).continuousOn.comp
      hv_diff.continuousOn hsub_U).congr hderiv_eq
  have hv_c2 : ContDiffOn ℝ 2 v (Ioo (-r') r') := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨hv_diff, fun h ↦ absurd h (by simp),
      ((hFU.of_le (by decide)).comp hv_c1 hsub_U).congr hderiv_eq⟩
  have hv_c3 : ContDiffOn ℝ 3 v (Ioo (-r') r') := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨hv_diff, fun h ↦ absurd h (by simp),
      ((hFU.of_le (by decide)).comp hv_c2 hsub_U).congr hderiv_eq⟩
  exact ⟨r', hr', hsub_s, hv_c3⟩

/-- Local `C³` smoothness and ODE satisfaction around `τ = 0` for `logisticApprox γ κ v₀`
when `κ ≠ 0` and `v₀ ≠ 0`. -/
private theorem logisticApprox_contDiffOn_three {γ κ v₀ : ℝ}
    (hκ : κ ≠ 0) (hv₀ : v₀ ≠ 0) :
    ∃ r > (0 : ℝ),
      (∀ τ ∈ Ioo (-r) r, 1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ) ≠ 0) ∧
        ContDiffOn ℝ 3 (logisticApprox γ κ v₀) (Ioo (-r) r) := by
  have hden0 : 1 + ((κ - v₀) / v₀) * Real.exp (-γ * 0) ≠ 0 := by
    rw [mul_zero, Real.exp_zero, mul_one]
    have : 1 + (κ - v₀) / v₀ = κ / v₀ := by field_simp [hv₀]; ring
    rw [this]
    exact div_ne_zero hκ hv₀
  have hcont : Continuous (fun τ ↦ 1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ)) := by fun_prop
  obtain ⟨r, hr, hball⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (hcont.continuousAt.eventually_ne hden0)
  have hne : ∀ τ ∈ Ioo (-r) r, 1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ) ≠ 0 := by
    intro τ hτ
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hden_cd : ContDiff ℝ 3 (fun τ ↦ 1 + ((κ - v₀) / v₀) * Real.exp (-γ * τ)) := by fun_prop
  have hcd : ContDiffOn ℝ 3 (logisticApprox γ κ v₀) (Ioo (-r) r) := by
    simpa [logisticApprox_def, Pi.div_def] using
      contDiffOn_const.div hden_cd.contDiffOn hne
  exact ⟨r, hr, hne, hcd⟩

/-- Second iterated derivative at `τ = 0` of a QSSA toxic solution `v`. -/
private theorem qssaToxicSol_iteratedDeriv_two_zero {c₁ c₂ ε v₀ : ℝ} {f v : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiff ℝ 3 f) (hden : c₂ + ε * v₀ * f v₀ ≠ 0)
    (hsol : IsQssaToxicSolOn c₁ c₂ ε f v s) (hs : s ∈ 𝓝 0) (hv0 : v 0 = v₀) :
    deriv v 0 = qssaToxicField c₁ c₂ ε f v₀ ∧
      iteratedDeriv 2 v 0 =
        deriv (qssaToxicField c₁ c₂ ε f) v₀ * qssaToxicField c₁ c₂ ε f v₀ := by
  set F := qssaToxicField c₁ c₂ ε f
  have hv0_deriv : HasDerivAt v (F v₀) 0 := by
    rw [← hv0]
    exact hsol.hasDerivAt hs
  refine ⟨hv0_deriv.deriv, ?_⟩
  obtain ⟨r, hr, hsub_s, _⟩ := qssaToxicSol_contDiffOn_three hf hden hsol hs hv0
  have hF_at : ContDiffAt ℝ 3 F v₀ := contDiffAt_qssaToxicField hf.contDiffAt hden
  have hF_diff : DifferentiableAt ℝ F v₀ := hF_at.differentiableAt (by decide)
  rw [← hv0] at hF_diff
  have hcomp : HasDerivAt (F ∘ v) (deriv F v₀ * F v₀) 0 := by
    simpa [hv0] using hF_diff.hasDerivAt.comp 0 hv0_deriv
  have heq : deriv v =ᶠ[𝓝 0] F ∘ v := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with τ hτ
    have hnhds : s ∈ 𝓝 τ := mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2)
      (Ioo_subset_Icc_self.trans hsub_s)
    exact (hsol.hasDerivAt hnhds).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, hcomp.deriv]

/-- Second iterated derivative at `τ = 0` of `logisticApprox γ κ v₀`. -/
private theorem logisticApprox_iteratedDeriv_two_zero {γ κ v₀ : ℝ}
    (hκ : κ ≠ 0) (hv₀ : v₀ ≠ 0) :
    deriv (logisticApprox γ κ v₀) 0 = γ * v₀ * (1 - v₀ / κ) ∧
      iteratedDeriv 2 (logisticApprox γ κ v₀) 0 =
        (γ * (1 - 2 * v₀ / κ)) * (γ * v₀ * (1 - v₀ / κ)) := by
  obtain ⟨r, hr, hne, _⟩ := logisticApprox_contDiffOn_three (γ := γ) hκ hv₀
  set vLog := logisticApprox γ κ v₀
  set G : ℝ → ℝ := fun y ↦ γ * y * (1 - y / κ)
  have hvLog0 : vLog 0 = v₀ := logisticApprox_zero hκ hv₀
  have hvLog_deriv : ∀ τ ∈ Ioo (-r) r, HasDerivAt vLog (G (vLog τ)) τ :=
    fun τ hτ ↦ hasDerivAt_logisticApprox hκ (hne τ hτ)
  have hvLog0_deriv : HasDerivAt vLog (γ * v₀ * (1 - v₀ / κ)) 0 := by
    simpa [G, hvLog0] using hvLog_deriv 0 ⟨neg_lt_zero.mpr hr, hr⟩
  refine ⟨hvLog0_deriv.deriv, ?_⟩
  have hG_deriv : HasDerivAt G (γ * (1 - 2 * v₀ / κ)) v₀ := by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * v₀) v₀ := by
      have hm : HasDerivAt (fun y : ℝ ↦ y * y) (1 * v₀ + v₀ * 1) v₀ :=
        (hasDerivAt_id v₀).mul (hasDerivAt_id v₀)
      have hsq : (fun y : ℝ ↦ y ^ 2) = (fun y : ℝ ↦ y * y) := by ext y; ring
      rw [hsq]
      refine hm.congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun y ↦ γ * y - (γ / κ) * y ^ 2) (γ * 1 - (γ / κ) * (2 * v₀)) v₀ :=
      ((hasDerivAt_id v₀).const_mul γ).sub (hp.const_mul (γ / κ))
    have hG_eq : G = (fun y ↦ γ * y - (γ / κ) * y ^ 2) := by
      ext y; dsimp [G]; ring
    rw [hG_eq]
    refine h1.congr_deriv ?_
    ring
  rw [← hvLog0] at hG_deriv
  have hcomp : HasDerivAt (G ∘ vLog) ((γ * (1 - 2 * v₀ / κ)) * (γ * v₀ * (1 - v₀ / κ))) 0 := by
    simpa [hvLog0] using hG_deriv.comp 0 hvLog0_deriv
  have heq : deriv vLog =ᶠ[𝓝 0] G ∘ vLog := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with τ hτ
    exact (hvLog_deriv τ hτ).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, hcomp.deriv]

/-- Derivative of `qssaToxicField` at `v₀`: `F'(v₀) = ε * (Ψ(v₀) + v₀ * Ψ'(v₀))`. -/
private theorem deriv_qssaToxicField_eq {c₁ c₂ ε v₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hden : c₂ + ε * v₀ * f v₀ ≠ 0) :
    deriv (qssaToxicField c₁ c₂ ε f) v₀ =
      ε * (qssaPsi c₁ c₂ ε f v₀ + v₀ * deriv (qssaPsi c₁ c₂ ε f) v₀) := by
  have hψ_at : ContDiffAt ℝ 3 (qssaPsi c₁ c₂ ε f) v₀ := contDiffAt_qssaPsi hf.contDiffAt hden
  have hψ_diff : DifferentiableAt ℝ (qssaPsi c₁ c₂ ε f) v₀ := hψ_at.differentiableAt (by decide)
  have hd : HasDerivAt (fun y ↦ ε * y * qssaPsi c₁ c₂ ε f y)
      ((ε * 1) * qssaPsi c₁ c₂ ε f v₀ + (ε * v₀) * deriv (qssaPsi c₁ c₂ ε f) v₀) v₀ :=
    ((hasDerivAt_id v₀).const_mul ε).mul hψ_diff.hasDerivAt
  rw [qssaToxicField_def, hd.deriv]
  ring

/-- Taylor remainder bound on `[0, ρ]` for a `C³` function vanishing with its first two
derivatives at `0`. -/
private theorem exists_cubic_bound_on_Icc {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 3 h (Ioo (-2 * ρ) (2 * ρ)))
    (h0 : h 0 = 0) (h1 : deriv h 0 = 0) (h2 : iteratedDeriv 2 h 0 = 0) :
    ∃ C : ℝ, ∀ τ ∈ Icc 0 ρ, |h τ| ≤ C * τ ^ 3 := by
  have hsub : Icc 0 ρ ⊆ Ioo (-2 * ρ) (2 * ρ) := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h0_nhds : Ioo (-2 * ρ) (2 * ρ) ∈ 𝓝 0 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hh_at : ContDiffAt ℝ 3 h 0 := hh.contDiffAt h0_nhds
  have hunique : UniqueDiffOn ℝ (Icc 0 ρ) := uniqueDiffOn_Icc hρ
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 2) (hh.mono hsub)
  refine ⟨C, fun τ hτ ↦ ?_⟩
  have htaylor : taylorWithinEval h 2 (Icc 0 ρ) 0 τ = 0 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have hd1 : iteratedDerivWithin 1 h (Icc 0 ρ) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hunique (hh_at.of_le (by decide))
        (left_mem_Icc.mpr hρ.le), iteratedDeriv_one, h1]
    have hd2 : iteratedDerivWithin 2 h (Icc 0 ρ) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hunique (hh_at.of_le (by decide))
        (left_mem_Icc.mpr hρ.le), h2]
    simp [h0, hd1, hd2]
  have hbound := hC τ hτ
  rw [htaylor, sub_zero, Real.norm_eq_abs, sub_zero, show 2 + 1 = 3 from rfl] at hbound
  exact hbound

/-- Theorem 3 (`\label{thm:logistic}`, Eq. 36): any local solution `v` of the scalar QSSA toxic
ODE initialized at `v(0) = v₀` (`v₀ ≠ 0`, `c₂ + ε * v₀ * f(v₀) ≠ 0`, `Ψ'(v₀) ≠ 0`, `κ ≠ 0`) is
locally approximated to order `O(τ³)` as `τ → 0` by `logisticApprox γ κ v₀ τ`. -/
theorem qssaToxicSol_sub_logisticApprox_isBigO {c₁ c₂ ε v₀ : ℝ} {f v : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiff ℝ 3 f) (hden : c₂ + ε * v₀ * f v₀ ≠ 0)
    (hv₀ : v₀ ≠ 0) (hψ' : deriv (qssaPsi c₁ c₂ ε f) v₀ ≠ 0)
    (hκ : logisticCarryingCapacity c₁ c₂ ε f v₀ ≠ 0)
    (hsol : IsQssaToxicSolOn c₁ c₂ ε f v s) (hs : s ∈ 𝓝 0) (hv0 : v 0 = v₀) :
    (fun τ ↦ v τ -
      logisticApprox (logisticGrowthRate c₁ c₂ ε f v₀)
        (logisticCarryingCapacity c₁ c₂ ε f v₀) v₀ τ) =O[𝓝 0] (fun τ ↦ τ ^ 3) := by
  set γ := logisticGrowthRate c₁ c₂ ε f v₀
  set κ := logisticCarryingCapacity c₁ c₂ ε f v₀
  set vLog := logisticApprox γ κ v₀
  set h : ℝ → ℝ := fun τ ↦ v τ - vLog τ
  obtain ⟨r₁, hr₁, _, hv_c3⟩ := qssaToxicSol_contDiffOn_three hf hden hsol hs hv0
  obtain ⟨r₂, hr₂, _, hvLog_c3⟩ := logisticApprox_contDiffOn_three (γ := γ) hκ hv₀
  set ρ := min r₁ r₂ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hsub1 : Ioo (-2 * ρ) (2 * ρ) ⊆ Ioo (-r₁) r₁ := by
    intro τ hτ
    have h2ρ : 2 * ρ ≤ r₁ := by dsimp [ρ]; linarith [min_le_left r₁ r₂]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hsub2 : Ioo (-2 * ρ) (2 * ρ) ⊆ Ioo (-r₂) r₂ := by
    intro τ hτ
    have h2ρ : 2 * ρ ≤ r₂ := by dsimp [ρ]; linarith [min_le_right r₁ r₂]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hh_c3 : ContDiffOn ℝ 3 h (Ioo (-2 * ρ) (2 * ρ)) :=
    (hv_c3.mono hsub1).sub (hvLog_c3.mono hsub2)
  have h0_nhds : Ioo (-2 * ρ) (2 * ρ) ∈ 𝓝 0 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hh_at : ContDiffAt ℝ 3 h 0 := hh_c3.contDiffAt h0_nhds
  obtain ⟨hv_d1, hv_d2⟩ := qssaToxicSol_iteratedDeriv_two_zero hf hden hsol hs hv0
  obtain ⟨hvLog_d1, hvLog_d2⟩ := logisticApprox_iteratedDeriv_two_zero (γ := γ) hκ hv₀
  have hh0 : h 0 = 0 := by
    change v 0 - logisticApprox γ κ v₀ 0 = 0
    rw [hv0, logisticApprox_zero hκ hv₀, sub_self]
  have hd1_eq : deriv v 0 = deriv vLog 0 := by
    rw [hv_d1, hvLog_d1, qssaToxicField_apply,
      logisticField_eq_taylor hψ' hκ v₀, sub_self, mul_zero, add_zero]
  have hh1 : deriv h 0 = 0 := by
    have hd : HasDerivAt h (deriv v 0 - deriv vLog 0) 0 :=
      (((hv_c3.mono hsub1).contDiffAt h0_nhds).differentiableAt (by decide)).hasDerivAt.sub
        (((hvLog_c3.mono hsub2).contDiffAt h0_nhds).differentiableAt (by decide)).hasDerivAt
    rw [hd.deriv, hd1_eq, sub_self]
  have hd2_eq : iteratedDeriv 2 v 0 = iteratedDeriv 2 vLog 0 := by
    rw [hv_d2, hvLog_d2, qssaToxicField_apply, deriv_qssaToxicField_eq hf hden]
    have hF_eq : ε * qssaPsi c₁ c₂ ε f v₀ = γ * (1 - v₀ / κ) := by
      have h1 : qssaToxicField c₁ c₂ ε f v₀ = γ * v₀ * (1 - v₀ / κ) := by
        rw [← hv_d1, hd1_eq, hvLog_d1]
      rw [qssaToxicField_apply] at h1
      exact mul_right_cancel₀ hv₀ (by linear_combination h1)
    have hF'_eq : ε * (qssaPsi c₁ c₂ ε f v₀ + v₀ * deriv (qssaPsi c₁ c₂ ε f) v₀) =
        γ * (1 - 2 * v₀ / κ) := by
      have hγ_eq := logisticGrowthRate_eq_neg_mul (c₁ := c₁) (c₂ := c₂) (ε := ε) (f := f) hψ'
      change γ = -ε * deriv (qssaPsi c₁ c₂ ε f) v₀ * κ at hγ_eq
      have hκ_eq : κ = v₀ - qssaPsi c₁ c₂ ε f v₀ / deriv (qssaPsi c₁ c₂ ε f) v₀ := rfl
      rw [hγ_eq]
      have h2 : -ε * deriv (qssaPsi c₁ c₂ ε f) v₀ * κ * (1 - 2 * v₀ / κ) =
          -ε * deriv (qssaPsi c₁ c₂ ε f) v₀ * (κ - 2 * v₀) := by
        field_simp [hκ]
      rw [h2, hκ_eq]
      field_simp [hψ']
      ring
    calc
      ε * (qssaPsi c₁ c₂ ε f v₀ + v₀ * deriv (qssaPsi c₁ c₂ ε f) v₀) *
          (ε * v₀ * qssaPsi c₁ c₂ ε f v₀)
        = (ε * (qssaPsi c₁ c₂ ε f v₀ + v₀ * deriv (qssaPsi c₁ c₂ ε f) v₀)) *
            ((ε * qssaPsi c₁ c₂ ε f v₀) * v₀) := by ring
      _ = (γ * (1 - 2 * v₀ / κ)) * ((γ * (1 - v₀ / κ)) * v₀) := by rw [hF_eq, hF'_eq]
      _ = γ * (1 - 2 * v₀ / κ) * (γ * v₀ * (1 - v₀ / κ)) := by ring
  have hh2 : iteratedDeriv 2 h 0 = 0 := by
    have heq : deriv h =ᶠ[𝓝 0] fun τ ↦ deriv v τ - deriv vLog τ := by
      filter_upwards [h0_nhds] with τ hτ
      have hτ_nhds : Ioo (-2 * ρ) (2 * ρ) ∈ 𝓝 τ := Ioo_mem_nhds hτ.1 hτ.2
      have hd : HasDerivAt h (deriv v τ - deriv vLog τ) τ :=
        (((hv_c3.mono hsub1).contDiffAt hτ_nhds).differentiableAt (by decide)).hasDerivAt.sub
          (((hvLog_c3.mono hsub2).contDiffAt hτ_nhds).differentiableAt (by decide)).hasDerivAt
      exact hd.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
    have hv_d_cd : ContDiffOn ℝ 2 (deriv v) (Ioo (-2 * ρ) (2 * ρ)) := by
      have h3 : ContDiffOn ℝ ((2 : ℕ) + 1) v (Ioo (-2 * ρ) (2 * ρ)) := hv_c3.mono hsub1
      exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h3).2.2
    have hvLog_d_cd : ContDiffOn ℝ 2 (deriv vLog) (Ioo (-2 * ρ) (2 * ρ)) := by
      have h3 : ContDiffOn ℝ ((2 : ℕ) + 1) vLog (Ioo (-2 * ρ) (2 * ρ)) := hvLog_c3.mono hsub2
      exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h3).2.2
    have hd2 : HasDerivAt (fun τ ↦ deriv v τ - deriv vLog τ)
        (deriv (deriv v) 0 - deriv (deriv vLog) 0) 0 :=
      ((hv_d_cd.contDiffAt h0_nhds).differentiableAt (by decide)).hasDerivAt.sub
        ((hvLog_d_cd.contDiffAt h0_nhds).differentiableAt (by decide)).hasDerivAt
    rw [hd2.deriv, ← iteratedDeriv_one (f := v), ← iteratedDeriv_succ,
      ← iteratedDeriv_one (f := vLog), ← iteratedDeriv_succ, hd2_eq, sub_self]
  obtain ⟨C₁, hC₁⟩ := exists_cubic_bound_on_Icc hρ hh_c3 hh0 hh1 hh2
  let hNeg : ℝ → ℝ := fun τ ↦ h (-τ)
  have hhNeg_c3 : ContDiffOn ℝ 3 hNeg (Ioo (-2 * ρ) (2 * ρ)) :=
    hh_c3.comp contDiff_neg.contDiffOn (fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  have hhNeg0 : hNeg 0 = 0 := by simp [hNeg, hh0]
  have hhNeg1 : deriv hNeg 0 = 0 := by
    have hh0' : HasDerivAt h (deriv h (-0)) (-0) := by
      rw [neg_zero]
      exact (hh_at.differentiableAt (by decide)).hasDerivAt
    have hd : HasDerivAt hNeg (deriv h (-0) * (-1)) 0 :=
      hh0'.comp 0 (hasDerivAt_neg (0 : ℝ))
    rw [hd.deriv, neg_zero, hh1, zero_mul]
  have hhNeg2 : iteratedDeriv 2 hNeg 0 = 0 := by
    have heq : deriv hNeg =ᶠ[𝓝 0] fun τ ↦ -deriv h (-τ) := by
      filter_upwards [h0_nhds] with τ hτ
      have hτ_neg : -τ ∈ Ioo (-2 * ρ) (2 * ρ) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hd : HasDerivAt hNeg (deriv h (-τ) * (-1)) τ :=
        ((hh_c3.contDiffAt (Ioo_mem_nhds hτ_neg.1 hτ_neg.2)).differentiableAt
          (by decide)).hasDerivAt.comp τ (hasDerivAt_neg τ)
      rw [hd.deriv, mul_neg_one]
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
    have hh_d_cd : ContDiffOn ℝ 2 (deriv h) (Ioo (-2 * ρ) (2 * ρ)) := by
      have h3 : ContDiffOn ℝ ((2 : ℕ) + 1) h (Ioo (-2 * ρ) (2 * ρ)) := hh_c3
      exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h3).2.2
    have hhd0 : HasDerivAt (deriv h) (deriv (deriv h) (-0)) (-0) := by
      rw [neg_zero]
      exact ((hh_d_cd.contDiffAt h0_nhds).differentiableAt (by decide)).hasDerivAt
    have hcomp_neg :
        HasDerivAt (fun τ ↦ -deriv h (-τ)) (-(deriv (deriv h) (-0) * (-1))) 0 :=
      (hhd0.comp 0 (hasDerivAt_neg (0 : ℝ))).neg
    rw [hcomp_neg.deriv, neg_zero, ← iteratedDeriv_one (f := h),
      ← iteratedDeriv_succ, hh2]
    ring
  obtain ⟨C₂, hC₂⟩ := exists_cubic_bound_on_Icc hρ hhNeg_c3 hhNeg0 hhNeg1 hhNeg2
  rw [isBigO_iff]
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hρ) hρ] with τ hτ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rcases le_total 0 τ with hτ0 | hτ0
  · calc
      |h τ| ≤ C₁ * τ ^ 3 := hC₁ τ ⟨hτ0, hτ.2.le⟩
      _ ≤ max C₁ C₂ * |τ| ^ 3 := by
        rw [abs_of_nonneg hτ0]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ0 3)
  · calc
      |h τ| = |hNeg (-τ)| := by simp [hNeg]
      _ ≤ C₂ * (-τ) ^ 3 := hC₂ (-τ) ⟨neg_nonneg.mpr hτ0, by linarith [hτ.1]⟩
      _ ≤ max C₁ C₂ * |τ| ^ 3 := by
        rw [abs_of_nonpos hτ0]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (neg_nonneg.mpr hτ0) 3)

/-- Exact identity expressing the difference between the full 2D toxic vector field and the
reduced scalar QSSA vector field in terms of `healthyField` when `c₂ + ε * v * f(v) ≠ 0`. -/
theorem toxicField_sub_qssaToxicField_eq {c₁ c₂ ε : ℝ} {f : ℝ → ℝ} {u v : ℝ}
    (hden : c₂ + ε * v * f v ≠ 0) :
    toxicField ε f u v - qssaToxicField c₁ c₂ ε f v =
      -(ε * v * f v / (c₂ + ε * v * f v)) * healthyField c₁ c₂ ε f u v := by
  rw [toxicField_apply, qssaToxicField_apply, qssaPsi_apply, healthyField_apply]
  field_simp [hden]
  ring

/-- Full 2D heterodimer trajectory vs. logistic approximation bound on `[0, T]`:
combining Lemma 1 (`O(ε)` slow-manifold bound on `du/dτ`), the Lipschitz bound on `v ↦ v f(v)`
near `v₂*`, the Lipschitz bound `L_qssa` on `qssaToxicField`, and the quadratic Taylor remainder
`C₃ * τ²` of `Ψ(v_log(τ))` around `v₀` via Grönwall's inequality
(`norm_le_gronwallBound_of_norm_deriv_right_le`). -/
theorem full2DTrajectory_sub_logisticApprox_bound
    {c₁ c₂ ε v₂Star v₀ T R B L_vf L_qssa C₃ : ℝ} {f u v : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hε : 0 < ε)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hL_vf : 0 ≤ L_vf) (hC₃ : 0 ≤ C₃)
    (hv₀ : v₀ ≠ 0)
    (hroot : IsToxicSteadyStateRoot c₁ c₂ ε f v₂Star)
    (hκ : logisticCarryingCapacity c₁ c₂ ε f v₀ ≠ 0)
    (hsol : IsHeterodimerSolOn c₁ c₂ ε f u v (Icc 0 T))
    (hu0 : u 0 = toxicSteadyStateU f v₂Star) (hv0 : v 0 = v₀)
    (hvR : ∀ τ ∈ Icc 0 T, |v τ - v₂Star| ≤ R)
    (hvB : ∀ τ ∈ Icc 0 T, 0 ≤ v τ * f (v τ) ∧ v τ * f (v τ) ≤ B)
    (hvf_lip : ∀ y, |y - v₂Star| ≤ R → |y * f y - v₂Star * f v₂Star| ≤ L_vf * |y - v₂Star|)
    (hden_log : ∀ τ ∈ Icc 0 T,
      1 + ((logisticCarryingCapacity c₁ c₂ ε f v₀ - v₀) / v₀) *
        Real.exp (-logisticGrowthRate c₁ c₂ ε f v₀ * τ) ≠ 0)
    (hqssa_lip : ∀ τ ∈ Icc 0 T,
      |qssaToxicField c₁ c₂ ε f (v τ) -
        qssaToxicField c₁ c₂ ε f
          (logisticApprox (logisticGrowthRate c₁ c₂ ε f v₀)
            (logisticCarryingCapacity c₁ c₂ ε f v₀) v₀ τ)| ≤
        L_qssa * |v τ -
          logisticApprox (logisticGrowthRate c₁ c₂ ε f v₀)
            (logisticCarryingCapacity c₁ c₂ ε f v₀) v₀ τ|)
    (htaylor_rem : ∀ τ ∈ Icc 0 T,
      |qssaToxicField c₁ c₂ ε f
          (logisticApprox (logisticGrowthRate c₁ c₂ ε f v₀)
            (logisticCarryingCapacity c₁ c₂ ε f v₀) v₀ τ) -
        logisticGrowthRate c₁ c₂ ε f v₀ *
          logisticApprox (logisticGrowthRate c₁ c₂ ε f v₀)
            (logisticCarryingCapacity c₁ c₂ ε f v₀) v₀ τ *
          (1 - logisticApprox (logisticGrowthRate c₁ c₂ ε f v₀)
            (logisticCarryingCapacity c₁ c₂ ε f v₀) v₀ τ /
            logisticCarryingCapacity c₁ c₂ ε f v₀)| ≤ C₃ * τ ^ 2) :
    ∀ τ ∈ Icc 0 T,
      |v τ - logisticApprox (logisticGrowthRate c₁ c₂ ε f v₀)
        (logisticCarryingCapacity c₁ c₂ ε f v₀) v₀ τ| ≤
        gronwallBound 0 L_qssa
          (ε * (L_vf / f v₂Star * R) * (1 + (c₂ + ε * B) * T) + C₃ * T ^ 2) τ := by
  have hfv₂ : 0 < f v₂Star := hroot.2.1
  set M := L_vf / f v₂Star * R
  have hM : 0 ≤ M := by positivity
  have hvM : ∀ τ ∈ Icc 0 T, |v₂Star - v τ * f (v τ) / f v₂Star| ≤ M := by
    intro τ hτ
    have heq : v₂Star - v τ * f (v τ) / f v₂Star =
        -(v τ * f (v τ) - v₂Star * f v₂Star) / f v₂Star := by
      field_simp [hfv₂.ne']
      ring
    rw [heq, abs_div, abs_neg, abs_of_pos hfv₂]
    calc
      |v τ * f (v τ) - v₂Star * f v₂Star| / f v₂Star
        ≤ (L_vf * |v τ - v₂Star|) / f v₂Star :=
          div_le_div_of_nonneg_right (hvf_lip (v τ) (hvR τ hτ)) hfv₂.le
      _ ≤ (L_vf * R) / f v₂Star :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hvR τ hτ) hL_vf) hfv₂.le
      _ = M := by dsimp [M]; ring
  have hquasi := lemma_quasi_gronwall_bound hc₂.le hε.le hM hB hroot hsol hu0 hvM hvB
  set γ := logisticGrowthRate c₁ c₂ ε f v₀
  set κ := logisticCarryingCapacity c₁ c₂ ε f v₀
  set vLog := logisticApprox γ κ v₀
  have hvLog_deriv : ∀ τ ∈ Icc 0 T,
      HasDerivAt vLog (γ * vLog τ * (1 - vLog τ / κ)) τ :=
    fun τ hτ ↦ hasDerivAt_logisticApprox hκ (hden_log τ hτ)
  have hw_cont : ContinuousOn (fun τ ↦ v τ - vLog τ) (Icc 0 T) :=
    hsol.continuousOn.2.sub
      (fun τ hτ ↦ (hvLog_deriv τ hτ).continuousAt.continuousWithinAt)
  have hw_rderiv : ∀ τ ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ v τ - vLog τ)
        (toxicField ε f (u τ) (v τ) - γ * vLog τ * (1 - vLog τ / κ)) (Ici τ) τ := by
    intro τ hτ
    have hv_rd : HasDerivWithinAt v (toxicField ε f (u τ) (v τ)) (Ici τ) τ :=
      (hsol τ (Ico_subset_Icc_self hτ)).2.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc hτ.1 le_rfl))
    exact hv_rd.sub (hvLog_deriv τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt
  have hw0 : ‖(fun τ ↦ v τ - vLog τ) 0‖ ≤ 0 := by
    rw [Real.norm_eq_abs]
    change |v 0 - logisticApprox γ κ v₀ 0| ≤ 0
    rw [hv0, logisticApprox_zero hκ hv₀, sub_self, abs_zero]
  have hbound : ∀ τ ∈ Ico 0 T,
      ‖toxicField ε f (u τ) (v τ) - γ * vLog τ * (1 - vLog τ / κ)‖ ≤
        L_qssa * ‖(fun τ ↦ v τ - vLog τ) τ‖ +
          (ε * M * (1 + (c₂ + ε * B) * T) + C₃ * T ^ 2) := by
    intro τ hτ
    have hτ_icc : τ ∈ Icc 0 T := Ico_subset_Icc_self hτ
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hnum_nonneg : 0 ≤ ε * v τ * f (v τ) := by
      have hvf : 0 ≤ v τ * f (v τ) := (hvB τ hτ_icc).1
      have hmul : ε * v τ * f (v τ) = ε * (v τ * f (v τ)) := by ring
      rw [hmul]
      positivity
    have hden_pos : 0 < c₂ + ε * v τ * f (v τ) := by linarith [hc₂]
    have hratio : |-(ε * v τ * f (v τ) / (c₂ + ε * v τ * f (v τ)))| ≤ 1 := by
      rw [abs_neg, abs_div, abs_of_pos hden_pos, abs_of_nonneg hnum_nonneg, div_le_one hden_pos]
      linarith [hc₂]
    have h1 : |toxicField ε f (u τ) (v τ) - qssaToxicField c₁ c₂ ε f (v τ)| ≤
        ε * M * (1 + (c₂ + ε * B) * T) := by
      rw [toxicField_sub_qssaToxicField_eq hden_pos.ne', abs_mul]
      calc
        |-(ε * v τ * f (v τ) / (c₂ + ε * v τ * f (v τ)))| * |healthyField c₁ c₂ ε f (u τ) (v τ)|
          ≤ 1 * (ε * M * (1 + (c₂ + ε * B) * τ)) :=
            mul_le_mul hratio (hquasi τ hτ_icc).2 (abs_nonneg _) zero_le_one
        _ ≤ ε * M * (1 + (c₂ + ε * B) * T) := by
            rw [one_mul]
            gcongr
            exact hτ_icc.2
    have h2 : |qssaToxicField c₁ c₂ ε f (v τ) - qssaToxicField c₁ c₂ ε f (vLog τ)| ≤
        L_qssa * |v τ - vLog τ| := hqssa_lip τ hτ_icc
    have h3 : |qssaToxicField c₁ c₂ ε f (vLog τ) - γ * vLog τ * (1 - vLog τ / κ)| ≤
        C₃ * T ^ 2 :=
      (htaylor_rem τ hτ_icc).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hτ_icc.1 hτ_icc.2 2) hC₃)
    have hsplit :
        toxicField ε f (u τ) (v τ) - γ * vLog τ * (1 - vLog τ / κ) =
          (toxicField ε f (u τ) (v τ) - qssaToxicField c₁ c₂ ε f (v τ)) +
            ((qssaToxicField c₁ c₂ ε f (v τ) - qssaToxicField c₁ c₂ ε f (vLog τ)) +
              (qssaToxicField c₁ c₂ ε f (vLog τ) - γ * vLog τ * (1 - vLog τ / κ))) := by ring
    calc
      |toxicField ε f (u τ) (v τ) - γ * vLog τ * (1 - vLog τ / κ)|
        ≤ |toxicField ε f (u τ) (v τ) - qssaToxicField c₁ c₂ ε f (v τ)| +
            |(qssaToxicField c₁ c₂ ε f (v τ) - qssaToxicField c₁ c₂ ε f (vLog τ)) +
              (qssaToxicField c₁ c₂ ε f (vLog τ) - γ * vLog τ * (1 - vLog τ / κ))| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ |toxicField ε f (u τ) (v τ) - qssaToxicField c₁ c₂ ε f (v τ)| +
            (|qssaToxicField c₁ c₂ ε f (v τ) - qssaToxicField c₁ c₂ ε f (vLog τ)| +
              |qssaToxicField c₁ c₂ ε f (vLog τ) - γ * vLog τ * (1 - vLog τ / κ)|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ ε * M * (1 + (c₂ + ε * B) * T) + (L_qssa * |v τ - vLog τ| + C₃ * T ^ 2) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = L_qssa * |v τ - vLog τ| + (ε * M * (1 + (c₂ + ε * B) * T) + C₃ * T ^ 2) := by ring
  intro τ hτ
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hw_cont hw_rderiv hw0 hbound τ hτ
  simpa [Real.norm_eq_abs, sub_zero] using hg

end LogisticApproximationTheorem

end Papers.arxiv_2604_00871
