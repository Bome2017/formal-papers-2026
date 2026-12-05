module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Timoteo Carletti,
   Kevin P. O'Keeffe, "Delay-induced multistability in one-dimensional swarmalators with common
   intrinsic frequency", arXiv:2609.36293 (v1), https://arxiv.org/abs/2609.36293. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_36293.Model
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rotating Synchronized State and Stability in Delayed Swarmalators

This module formalizes Section IV.B (`Synchronized state`, Eqs. (10)–(17)) and Appendix B
(`Stability of the rotating synchronized branch`) of Rommel Tchinda Djeudjo, Timoteo Carletti,
and K. P. O'Keeffe, *Delay-induced multistability in one-dimensional swarmalators with common
intrinsic frequency* (`arXiv:2609.36293v1`).

## Main declarations

* `syncSelfConsistency`: self-consistency equation $\Omega = \omega + (J - K)\sin(\Omega\tau)$
  for the rotating synchronized branch $\xi_i(t) = \Omega t + \xi_0$,
  $\eta_i(t) = -\Omega t + \eta_0$.
* `sumOrderParam_syncTrajSum`, `diffOrderParam_syncTrajDiff`, `exists_syncSelfConsistency_mem_Icc`,
  and `exists_syncSelfConsistency`: unit scalar order parameters $r = s = 1$ along rotating
  synchronized profiles and existence of a collective frequency
  $\Omega \in [\omega - |J - K|, \omega + |J - K|]$.
* `syncPhase`, `syncCos`, `syncEffPlus`, `syncEffMinus`, `syncLinearURHS`, `syncLinearVRHS`:
  co-rotating linearized dynamics and symmetric/antisymmetric diagonalization with effective
  couplings $\mu_\pm = \cos(\Omega\tau)(K \pm J)$.
* `syncDelayCharEq`, `syncCollectiveAnsatz_deriv_iff`, and `syncDelayCharEq_root_spec`:
  Appendix B proof that for $\mu > 0$ and $\tau > 0$, every root $\lambda \in \mathbb{C}$ of
  $\lambda + \mu(1 - e^{-\lambda\tau}) = 0$ is either the neutral phase-shift root
  $\lambda = 0$ or strictly stable ($\mathrm{Re}\,\lambda < 0$).
* `IsSyncBranchStable`, `isSyncBranchStable_iff_origCouplings`,
  `isSyncBranchStable_implies_modes`, `exists_stable_sync_at_repulsive_benchmark`, and
  `exists_delay_stabilized_repulsive_sync`: exact linear stability criterion
  $\cos(\Omega\tau)(K + J) > 0 \wedge \cos(\Omega\tau)(K - J) > 0$, its translation to physical
  couplings $(J', K')$, and existence of delay-stabilized synchrony when both original
  couplings are strictly repulsive ($J' < 0$ and $K' < 0$).
* `syncMarginalDelay` and `syncMarginalDelay_spec`: explicit marginal stability curves
  $\tau_n(K) = (\pi/2 + n\pi) / (\omega + (J - K)(-1)^n)$.

## Source correspondence

* Section IV.B (`Synchronized state`, Eqs. (10)–(17)) and Appendix B (`Stability of the
  rotating synchronized branch`), `OKeeffeEtAl.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_36293

open Complex Real

/-! ### Rotating Synchronized Branch and Self-Consistency Equation -/

/-- Self-consistency equation $\Omega = \omega + (J - K)\sin(\Omega\tau)$ for the collective
frequency $\Omega$ of a rotating synchronized branch (Eq. (11)). -/
def syncSelfConsistency (J K ω τ Ω : ℝ) : Prop :=
  Ω = ω + (J - K) * Real.sin (Ω * τ)

theorem syncSelfConsistency_def (J K ω τ Ω : ℝ) :
    syncSelfConsistency J K ω τ Ω ↔ Ω = ω + (J - K) * Real.sin (Ω * τ) :=
  Iff.rfl

/-- Along a rotating synchronized trajectory $\xi_i(t) = \Omega t + \xi_0$, the sum scalar order
parameter satisfies $r(t) = 1$ for every $N \ge 1$. -/
theorem sumOrderParam_syncTrajSum {N : ℕ} (hN : 1 ≤ N) (Ω ξ₀ t : ℝ) :
    sumOrderParam N (fun _ ↦ syncTrajSum Ω ξ₀ t) = 1 := by
  rw [sumOrderParam_def]
  exact Dynamics.kuramotoOrderParam_const (by omega) (syncTrajSum Ω ξ₀ t)

/-- Along a rotating synchronized trajectory $\eta_i(t) = -\Omega t + \eta_0$, the difference
scalar order parameter satisfies $s(t) = 1$ for every $N \ge 1$. -/
theorem diffOrderParam_syncTrajDiff {N : ℕ} (hN : 1 ≤ N) (Ω η₀ t : ℝ) :
    diffOrderParam N (fun _ ↦ syncTrajDiff Ω η₀ t) = 1 := by
  rw [diffOrderParam_def]
  exact Dynamics.kuramotoOrderParam_const (by omega) (syncTrajDiff Ω η₀ t)

/-- Exact solution characterization for the rotating synchronized branch (Eqs. (10)–(11)): for
every $N \ge 1$ and arbitrary phase offsets $\xi_0, \eta_0$, the trajectory
$\xi_i(t) = \Omega t + \xi_0$, $\eta_i(t) = -\Omega t + \eta_0$ solves the transformed delayed
swarmalator system (Eqs. (5)–(6)) if and only if $\Omega = \omega + (J - K)\sin(\Omega\tau)$. -/
theorem isTransformedDelayedSwarmalatorSol_sync_iff {N : ℕ} (hN : 1 ≤ N)
    (J K ω τ Ω ξ₀ η₀ : ℝ) :
    IsTransformedDelayedSwarmalatorSol N J K ω τ
      (fun t _ ↦ syncTrajSum Ω ξ₀ t) (fun t _ ↦ syncTrajDiff Ω η₀ t) ↔
      syncSelfConsistency J K ω τ Ω := by
  have hNpos : 0 < N := by omega
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hrhs_ξ : ∀ (t : ℝ) (i : Fin N),
      sumCoordRHS N J K ω τ (fun s _ ↦ syncTrajSum Ω ξ₀ s) (fun s _ ↦ syncTrajDiff Ω η₀ s) t i =
        ω + (J - K) * Real.sin (Ω * τ) := by
    intro t i
    rw [sumCoordRHS_eq_sum]
    simp only [syncTrajSum_apply, syncTrajDiff_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h1 : Ω * (t - τ) + ξ₀ - (Ω * t + ξ₀) = -(Ω * τ) := by ring
    have h2 : -Ω * (t - τ) + η₀ - (-Ω * t + η₀) = Ω * τ := by ring
    rw [h1, h2, Real.sin_neg]
    field_simp
    ring
  have hrhs_η : ∀ (t : ℝ) (i : Fin N),
      diffCoordRHS N J K ω τ (fun s _ ↦ syncTrajSum Ω ξ₀ s) (fun s _ ↦ syncTrajDiff Ω η₀ s) t i =
        -(ω + (J - K) * Real.sin (Ω * τ)) := by
    intro t i
    rw [diffCoordRHS_eq_sum]
    simp only [syncTrajSum_apply, syncTrajDiff_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h1 : Ω * (t - τ) + ξ₀ - (Ω * t + ξ₀) = -(Ω * τ) := by ring
    have h2 : -Ω * (t - τ) + η₀ - (-Ω * t + η₀) = Ω * τ := by ring
    rw [h1, h2, Real.sin_neg]
    field_simp
    ring
  rw [isTransformedDelayedSwarmalatorSol_iff, syncSelfConsistency_def]
  constructor
  · intro h
    obtain ⟨hξ, _⟩ := h 0 ⟨0, hNpos⟩
    rw [hrhs_ξ] at hξ
    have hlin : HasDerivAt (fun s : ℝ ↦ syncTrajSum Ω ξ₀ s) Ω 0 := by
      simpa [syncTrajSum_apply] using ((hasDerivAt_id (0 : ℝ)).const_mul Ω).add_const ξ₀
    exact hlin.unique hξ
  · intro hΩ t i
    rw [hrhs_ξ, hrhs_η, ← hΩ]
    refine ⟨?_, ?_⟩
    · simpa [syncTrajSum_apply] using ((hasDerivAt_id t).const_mul Ω).add_const ξ₀
    · simpa [syncTrajDiff_apply] using ((hasDerivAt_id t).const_mul (-Ω)).add_const η₀

/-- Existence of at least one collective frequency $\Omega \in [\omega - |J - K|,
\omega + |J - K|]$ solving the synchronized self-consistency equation (Eq. (11)). -/
theorem exists_syncSelfConsistency_mem_Icc (J K ω τ : ℝ) :
    ∃ Ω ∈ Set.Icc (ω - |J - K|) (ω + |J - K|), syncSelfConsistency J K ω τ Ω := by
  let a : ℝ := ω - |J - K|
  let b : ℝ := ω + |J - K|
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [abs_nonneg (J - K)]
  let f : ℝ → ℝ := fun Ω ↦ Ω - (ω + (J - K) * Real.sin (Ω * τ))
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    dsimp [f]
    fun_prop
  have hbound : ∀ Ω : ℝ, -|J - K| ≤ (J - K) * Real.sin (Ω * τ) ∧
      (J - K) * Real.sin (Ω * τ) ≤ |J - K| := by
    intro Ω
    have habs : |(J - K) * Real.sin (Ω * τ)| ≤ |J - K| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    exact abs_le.mp habs
  have hfa : f a ≤ 0 := by
    dsimp [f, a]
    linarith [(hbound a).1]
  have hfb : 0 ≤ f b := by
    dsimp [f, b]
    linarith [(hbound b).2]
  obtain ⟨Ω, hΩ_mem, hΩ_root⟩ := intermediate_value_Icc hab hf_cont ⟨hfa, hfb⟩
  refine ⟨Ω, hΩ_mem, ?_⟩
  rw [syncSelfConsistency_def]
  dsimp [f] at hΩ_root
  linarith

/-- For every choice of couplings $(J, K)$, intrinsic frequency $\omega$, and delay $\tau$, there
exists a real collective frequency $\Omega$ solving Eq. (11). -/
theorem exists_syncSelfConsistency (J K ω τ : ℝ) :
    ∃ Ω : ℝ, syncSelfConsistency J K ω τ Ω := by
  obtain ⟨Ω, _, hΩ⟩ := exists_syncSelfConsistency_mem_Icc J K ω τ
  exact ⟨Ω, hΩ⟩

/-! ### Co-Rotating Linearization and Symmetric/Antisymmetric Diagonalization -/

/-- Accumulated delay phase $q = \Omega \tau$ of the rotating synchronized branch (Eq. (12)). -/
@[expose] def syncPhase (Ω τ : ℝ) : ℝ := Ω * τ

/-- Effective delay cosine factor $c = \cos(\Omega\tau)$ of the rotating synchronized branch
(Eq. (12)). -/
@[expose] noncomputable def syncCos (Ω τ : ℝ) : ℝ := Real.cos (syncPhase Ω τ)

/-- Effective symmetric-mode linear coupling $\mu_+ = \cos(\Omega\tau)(K + J)$ (Eq. (14a)). -/
@[expose] noncomputable def syncEffPlus (J K Ω τ : ℝ) : ℝ := syncCos Ω τ * (K + J)

/-- Effective antisymmetric-mode linear coupling $\mu_- = \cos(\Omega\tau)(K - J)$
(Eq. (14a)). -/
@[expose] noncomputable def syncEffMinus (J K Ω τ : ℝ) : ℝ := syncCos Ω τ * (K - J)

theorem syncPhase_def (Ω τ : ℝ) : syncPhase Ω τ = Ω * τ := rfl

theorem syncCos_def (Ω τ : ℝ) : syncCos Ω τ = Real.cos (Ω * τ) := rfl

theorem syncEffPlus_def (J K Ω τ : ℝ) :
    syncEffPlus J K Ω τ = Real.cos (Ω * τ) * (K + J) := rfl

theorem syncEffMinus_def (J K Ω τ : ℝ) :
    syncEffMinus J K Ω τ = Real.cos (Ω * τ) * (K - J) := rfl

/-- Finite-$N$ ensemble average $\bar{u} = N^{-1} \sum_{j=0}^{N-1} u_j$. -/
@[expose] noncomputable def ensembleMean (N : ℕ) (u : Fin N → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ j : Fin N, u j

theorem ensembleMean_def (N : ℕ) (u : Fin N → ℝ) :
    ensembleMean N u = ((N : ℝ)⁻¹) * ∑ j : Fin N, u j := rfl

theorem ensembleMean_add (N : ℕ) (u v : Fin N → ℝ) :
    ensembleMean N (fun j ↦ u j + v j) = ensembleMean N u + ensembleMean N v := by
  simp only [ensembleMean, Finset.sum_add_distrib]
  ring

theorem ensembleMean_sub (N : ℕ) (u v : Fin N → ℝ) :
    ensembleMean N (fun j ↦ u j - v j) = ensembleMean N u - ensembleMean N v := by
  simp only [ensembleMean, Finset.sum_sub_distrib]
  ring

/-- Right-hand side of the linearized co-rotating perturbation equation for
$u_i = \delta\xi_i$ (Eq. (13)). -/
noncomputable def syncLinearURHS (N : ℕ) (J K τ Ω : ℝ) (u v : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  syncCos Ω τ * (K * (ensembleMean N (u (t - τ)) - u t i) +
    J * (ensembleMean N (v (t - τ)) - v t i))

/-- Right-hand side of the linearized co-rotating perturbation equation for
$v_i = \delta\eta_i$ (Eq. (14)). -/
noncomputable def syncLinearVRHS (N : ℕ) (J K τ Ω : ℝ) (u v : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  syncCos Ω τ * (J * (ensembleMean N (u (t - τ)) - u t i) +
    K * (ensembleMean N (v (t - τ)) - v t i))

/-- Diagonalization of the symmetric perturbation mode $w_{+,i} = u_i + v_i$ with effective
coupling $\mu_+ = \cos(\Omega\tau)(K + J)$. -/
theorem syncLinearURHS_add_syncLinearVRHS (N : ℕ) (J K τ Ω : ℝ) (u v : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) :
    syncLinearURHS N J K τ Ω u v t i + syncLinearVRHS N J K τ Ω u v t i =
      syncEffPlus J K Ω τ *
        (ensembleMean N (fun j ↦ u (t - τ) j + v (t - τ) j) - (u t i + v t i)) := by
  simp only [syncLinearURHS, syncLinearVRHS, syncEffPlus, ensembleMean_add]
  ring

/-- Diagonalization of the antisymmetric perturbation mode $w_{-,i} = u_i - v_i$ with effective
coupling $\mu_- = \cos(\Omega\tau)(K - J)$. -/
theorem syncLinearURHS_sub_syncLinearVRHS (N : ℕ) (J K τ Ω : ℝ) (u v : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) :
    syncLinearURHS N J K τ Ω u v t i - syncLinearVRHS N J K τ Ω u v t i =
      syncEffMinus J K Ω τ *
        (ensembleMean N (fun j ↦ u (t - τ) j - v (t - τ) j) - (u t i - v t i)) := by
  simp only [syncLinearURHS, syncLinearVRHS, syncEffMinus, ensembleMean_sub]
  ring

/-- On the mean-zero transverse subspace ($\bar{w}(t - \tau) = 0$), the linearized operator
acts diagonally on each coordinate as multiplication by the transverse eigenvalue $-\mu$. -/
theorem syncTransverseMode_rhs_eq {N : ℕ} (μ τ : ℝ) (w : ℝ → Fin N → ℝ) {t : ℝ}
    (hmean_lag : ensembleMean N (w (t - τ)) = 0) (i : Fin N) :
    μ * (ensembleMean N (w (t - τ)) - w t i) = (-μ) * w t i := by
  rw [hmean_lag]
  ring

/-! ### Collective Delay Characteristic Equation (Eq. (15) and Appendix B) -/

/-- Collective delay characteristic equation $\lambda + \mu(1 - e^{-\lambda\tau}) = 0$
governing the ensemble-mean modes of the rotating synchronized branch (Eq. (15)). -/
def syncDelayCharEq (μ τ : ℝ) (lam : ℂ) : Prop :=
  lam + (μ : ℂ) * (1 - Complex.exp (-lam * (τ : ℂ))) = 0

theorem syncDelayCharEq_def (μ τ : ℝ) (lam : ℂ) :
    syncDelayCharEq μ τ lam ↔ lam + (μ : ℂ) * (1 - Complex.exp (-lam * (τ : ℂ))) = 0 :=
  Iff.rfl

/-- An exponential collective perturbation $W(t) = e^{\lambda t}$ solves the linearized
mean-field delay equation $\dot{W}(t) = \mu(W(t - \tau) - W(t))$ at every $t \in \mathbb{R}$
if and only if $\lambda$ satisfies `syncDelayCharEq μ τ lam`. -/
theorem syncCollectiveAnsatz_deriv_iff (μ τ : ℝ) (lam : ℂ) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)))
      ((μ : ℂ) * (Complex.exp (lam * ((t - τ : ℝ) : ℂ)) - Complex.exp (lam * (t : ℂ)))) t) ↔
      syncDelayCharEq μ τ lam := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)))
      (lam * Complex.exp (lam * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun z : ℂ ↦ lam * z) lam (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul lam
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (lam * z))
        (lam * Complex.exp (lam * (t : ℂ))) (t : ℂ) := by
      simpa [Function.comp_def, mul_comm] using
        (Complex.hasDerivAt_exp (lam * (t : ℂ))).comp (t : ℂ) h1
    exact h2.comp_ofReal
  have hexp_split : ∀ t : ℝ,
      Complex.exp (lam * ((t - τ : ℝ) : ℂ)) =
        Complex.exp (-lam * (τ : ℂ)) * Complex.exp (lam * (t : ℂ)) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_sub]
    ring
  constructor
  · intro h
    have hu := (hderiv 0).unique (h 0)
    rw [hexp_split 0] at hu
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hu
    rw [syncDelayCharEq_def]
    linear_combination hu
  · intro hchar t
    rw [syncDelayCharEq_def] at hchar
    have hcoeff : lam * Complex.exp (lam * (t : ℂ)) =
        (μ : ℂ) * (Complex.exp (lam * ((t - τ : ℝ) : ℂ)) - Complex.exp (lam * (t : ℂ))) := by
      rw [hexp_split t]
      calc
        lam * Complex.exp (lam * (t : ℂ))
            = (lam + (μ : ℂ) * (1 - Complex.exp (-lam * (τ : ℂ)))) *
                Complex.exp (lam * (t : ℂ)) +
              (μ : ℂ) * (Complex.exp (-lam * (τ : ℂ)) * Complex.exp (lam * (t : ℂ)) -
                Complex.exp (lam * (t : ℂ))) := by ring
        _ = (μ : ℂ) * (Complex.exp (-lam * (τ : ℂ)) * Complex.exp (lam * (t : ℂ)) -
              Complex.exp (lam * (t : ℂ))) := by rw [hchar, zero_mul, zero_add]
    rw [← hcoeff]
    exact hderiv t

/-- The neutral rigid-shift root $\lambda = 0$ always solves Eq. (15). -/
@[simp]
theorem syncDelayCharEq_zero (μ τ : ℝ) : syncDelayCharEq μ τ 0 := by
  simp [syncDelayCharEq]

/-- Appendix B root-location theorem: when $\mu > 0$ and $\tau > 0$, every complex root $\lambda$
of $\lambda + \mu(1 - e^{-\lambda\tau}) = 0$ is either $\lambda = 0$ or lies strictly in the
open left half-plane ($\mathrm{Re}\,\lambda < 0$). -/
theorem syncDelayCharEq_root_spec {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) {lam : ℂ}
    (hlam : syncDelayCharEq μ τ lam) :
    lam = 0 ∨ lam.re < 0 := by
  by_cases hre : lam.re < 0
  · exact Or.inr hre
  · left
    have hre_nonneg : 0 ≤ lam.re := le_of_not_gt hre
    rw [syncDelayCharEq_def] at hlam
    have hlam_eq : lam = (μ : ℂ) * (Complex.exp (-lam * (τ : ℂ)) - 1) := by
      linear_combination hlam
    have hlam_re : lam.re = μ * ((Complex.exp (-lam * (τ : ℂ))).re - 1) := by
      have h := congr_arg Complex.re hlam_eq
      simpa using h
    have hexp_arg_re : (-lam * (τ : ℂ)).re = -τ * lam.re := by
      simp
      ring
    have hexp_norm_le : ‖Complex.exp (-lam * (τ : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, hexp_arg_re, Real.exp_le_one_iff]
      nlinarith
    have hexp_re_le : (Complex.exp (-lam * (τ : ℂ))).re ≤ 1 :=
      le_trans (Complex.re_le_norm _) hexp_norm_le
    have hre_le_zero : lam.re ≤ 0 := by
      nlinarith
    have hre_zero : lam.re = 0 := le_antisymm hre_le_zero hre_nonneg
    have hexp_re_one : (Complex.exp (-lam * (τ : ℂ))).re = 1 := by
      have h0 : μ * ((Complex.exp (-lam * (τ : ℂ))).re - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hμ0 | h1
      · exact absurd hμ0 hμ.ne'
      · linarith
    have hexp_norm_one : ‖Complex.exp (-lam * (τ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, hexp_arg_re, hre_zero, mul_zero, Real.exp_zero]
    have hexp_im_zero : (Complex.exp (-lam * (τ : ℂ))).im = 0 := by
      have hsq := Complex.sq_norm (Complex.exp (-lam * (τ : ℂ)))
      rw [hexp_norm_one, Complex.normSq_apply, hexp_re_one] at hsq
      nlinarith
    have hexp_one : Complex.exp (-lam * (τ : ℂ)) = 1 := by
      apply Complex.ext
      · exact hexp_re_one
      · exact hexp_im_zero
    rw [hlam_eq, hexp_one, sub_self, mul_zero]

/-! ### Exact Linear Stability Criterion and Repulsive Delay Stabilization -/

/-- Exact linear stability condition for a rotating synchronized branch modulo the two neutral
rigid phase shifts (Eq. (16)): both effective couplings $\mu_+ = \cos(\Omega\tau)(K + J)$ and
$\mu_- = \cos(\Omega\tau)(K - J)$ are strictly positive. -/
def IsSyncBranchStable (J K τ Ω : ℝ) : Prop :=
  syncCos Ω τ * (K + J) > 0 ∧ syncCos Ω τ * (K - J) > 0

theorem isSyncBranchStable_def (J K τ Ω : ℝ) :
    IsSyncBranchStable J K τ Ω ↔ syncCos Ω τ * (K + J) > 0 ∧ syncCos Ω τ * (K - J) > 0 :=
  Iff.rfl

theorem isSyncBranchStable_iff_eff (J K τ Ω : ℝ) :
    IsSyncBranchStable J K τ Ω ↔ 0 < syncEffPlus J K Ω τ ∧ 0 < syncEffMinus J K Ω τ :=
  Iff.rfl

/-- Translation of Eq. (16) into the original spatial coupling $J' = K + J$ and phase coupling
$K' = K - J$: $J'\cos(\Omega\tau) > 0$ and $K'\cos(\Omega\tau) > 0$. -/
theorem isSyncBranchStable_iff_origCouplings (J K τ Ω : ℝ) :
    IsSyncBranchStable J K τ Ω ↔
      origSpatialCoupling J K * syncCos Ω τ > 0 ∧ origPhaseCoupling J K * syncCos Ω τ > 0 := by
  rw [isSyncBranchStable_def, origSpatialCoupling_def, origPhaseCoupling_def]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [mul_comm (syncCos Ω τ) (K + J)],
      by linarith [mul_comm (syncCos Ω τ) (K - J)]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [mul_comm (syncCos Ω τ) (K + J)],
      by linarith [mul_comm (syncCos Ω τ) (K - J)]⟩

/-- Case split of Eq. (16): either $|J| < K$ with $\cos(\Omega\tau) > 0$ (ordinary attractive
synchrony), or $K < -|J|$ with $\cos(\Omega\tau) < 0$ (delay-stabilized synchrony). -/
theorem isSyncBranchStable_iff_cases (J K τ Ω : ℝ) :
    IsSyncBranchStable J K τ Ω ↔
      (|J| < K ∧ 0 < syncCos Ω τ) ∨ (K < -|J| ∧ syncCos Ω τ < 0) := by
  rw [isSyncBranchStable_def]
  constructor
  · rintro ⟨hp, hm⟩
    rcases lt_trichotomy (syncCos Ω τ) 0 with hc_neg | hc_zero | hc_pos
    · right
      have hKJ_neg : K + J < 0 := by nlinarith
      have hKmJ_neg : K - J < 0 := by nlinarith
      refine ⟨?_, hc_neg⟩
      rw [lt_neg, abs_lt]
      constructor <;> linarith
    · rw [hc_zero, zero_mul] at hp
      exact absurd hp (lt_irrefl 0)
    · left
      have hKJ_pos : 0 < K + J := by nlinarith
      have hKmJ_pos : 0 < K - J := by nlinarith
      refine ⟨?_, hc_pos⟩
      rw [abs_lt]
      constructor <;> linarith
  · rintro (⟨hJK, hc⟩ | ⟨hJK, hc⟩)
    · rw [abs_lt] at hJK
      exact ⟨mul_pos hc (by linarith), mul_pos hc (by linarith)⟩
    · rw [lt_neg, abs_lt] at hJK
      exact ⟨mul_pos_of_neg_of_neg hc (by linarith), mul_pos_of_neg_of_neg hc (by linarith)⟩

/-- For $\tau > 0$, `IsSyncBranchStable J K τ Ω` implies that both transverse eigenvalues
$-\mu_\pm$ are strictly negative and every non-zero root of either collective delay
characteristic equation has strictly negative real part. -/
theorem isSyncBranchStable_implies_modes {J K τ Ω : ℝ} (hτ : 0 < τ)
    (hstab : IsSyncBranchStable J K τ Ω) :
    -syncEffPlus J K Ω τ < 0 ∧
      -syncEffMinus J K Ω τ < 0 ∧
      (∀ lam : ℂ, syncDelayCharEq (syncEffPlus J K Ω τ) τ lam → lam = 0 ∨ lam.re < 0) ∧
      (∀ lam : ℂ, syncDelayCharEq (syncEffMinus J K Ω τ) τ lam → lam = 0 ∨ lam.re < 0) := by
  rw [isSyncBranchStable_iff_eff] at hstab
  obtain ⟨hplus, hminus⟩ := hstab
  exact ⟨neg_lt_zero.mpr hplus, neg_lt_zero.mpr hminus,
    fun _ hlam ↦ syncDelayCharEq_root_spec hplus hτ hlam,
    fun _ hlam ↦ syncDelayCharEq_root_spec hminus hτ hlam⟩

/-- Along the straight lines $K = \pm J$, one effective transverse coefficient vanishes and the
branch is not linearly stable. -/
theorem not_isSyncBranchStable_of_eq_or_eq_neg {J K τ Ω : ℝ} (h : K = J ∨ K = -J) :
    ¬ IsSyncBranchStable J K τ Ω := by
  rw [isSyncBranchStable_def]
  rintro ⟨hp, hm⟩
  rcases h with rfl | rfl
  · simp at hm
  · simp at hp

/-- At the paper's benchmark $(J, K, \omega, \tau) = (1, -1.60, \pi/2, 0.50)$ (Table I / Fig. 1),
there exists a rotating synchronized frequency $\Omega \in (\pi, 4\pi/3)$ satisfying both the
self-consistency equation (Eq. (11)) and the linear stability criterion (Eq. (16)), even though
both original couplings $J' = -0.60 < 0$ and $K' = -2.60 < 0$ are strictly repulsive. -/
theorem exists_stable_sync_at_repulsive_benchmark :
    ∃ Ω : ℝ,
      syncSelfConsistency 1 (-1.60 : ℝ) (Real.pi / 2) (0.50 : ℝ) Ω ∧
        IsSyncBranchStable 1 (-1.60 : ℝ) (0.50 : ℝ) Ω := by
  let a : ℝ := Real.pi / 2
  let b : ℝ := 2 * Real.pi / 3
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun q ↦ 2 * q - (Real.pi / 2 + (1 - (-1.60 : ℝ)) * Real.sin q)
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    dsimp [g]
    fun_prop
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hga : g a ≤ 0 := by
    dsimp [g, a]
    rw [Real.sin_pi_div_two]
    linarith
  have hgb : 0 ≤ g b := by
    dsimp [g, b]
    have hsin_b : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hsqrt_lt : (39 : ℝ) * Real.sqrt 3 < 75 := by
      have hsq : (39 : ℝ) * Real.sqrt 3 < Real.sqrt (75 ^ 2) := by
        have h1 : (39 : ℝ) * Real.sqrt 3 = Real.sqrt (39 ^ 2 * 3) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [h1]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at hsq
    rw [hsin_b]
    linarith
  obtain ⟨q, hq_mem, hq_root⟩ := intermediate_value_Icc hab hg_cont ⟨hga, hgb⟩
  have hq_ne_a : q ≠ a := by
    intro h
    subst h
    dsimp [g, a] at hq_root
    rw [Real.sin_pi_div_two] at hq_root
    linarith
  have hq_gt : Real.pi / 2 < q := lt_of_le_of_ne hq_mem.1 (Ne.symm hq_ne_a)
  have hq_lt : q < Real.pi + Real.pi / 2 := by
    have : b < Real.pi + Real.pi / 2 := by
      dsimp [b]
      linarith [Real.pi_pos]
    exact lt_of_le_of_lt hq_mem.2 this
  have hcos_neg : Real.cos q < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hq_gt hq_lt
  refine ⟨2 * q, ?_, ?_⟩
  · rw [syncSelfConsistency_def]
    have harg : 2 * q * (0.50 : ℝ) = q := by ring
    rw [harg]
    dsimp [g] at hq_root
    linarith
  · rw [isSyncBranchStable_def, syncCos_def]
    have harg : 2 * q * (0.50 : ℝ) = q := by ring
    rw [harg]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Delay-induced synchronization in the doubly repulsive regime: there exist parameters
$(J, K, \omega, \tau, \Omega)$ with $0 < J$, $K < -J$ (so both physical couplings
$J' = K + J < 0$ and $K' = K - J < 0$ are strictly repulsive) and $0 < \tau$ admitting a
linearly stable rotating synchronized branch. -/
theorem exists_delay_stabilized_repulsive_sync :
    ∃ J K ω τ Ω : ℝ,
      0 < J ∧ K < -J ∧
        origSpatialCoupling J K < 0 ∧ origPhaseCoupling J K < 0 ∧
        0 < τ ∧ syncSelfConsistency J K ω τ Ω ∧ IsSyncBranchStable J K τ Ω := by
  obtain ⟨Ω, hsc, hstab⟩ := exists_stable_sync_at_repulsive_benchmark
  refine ⟨1, -1.60, Real.pi / 2, 0.50, Ω, by norm_num, by norm_num, ?_, ?_, by norm_num, hsc, hstab⟩
  · rw [origSpatialCoupling_def]
    norm_num
  · rw [origPhaseCoupling_def]
    norm_num

/-! ### Marginal Stability Curves (Eq. (17)) -/

/-- Explicit $n$-th marginal stability delay curve $\tau_n(K) = (\pi/2 + n\pi) /
(\omega + (J - K)(-1)^n)$ along which $\cos(\Omega\tau) = 0$ (Eq. (17)). -/
@[expose] noncomputable def syncMarginalDelay (n : ℤ) (J K ω : ℝ) : ℝ :=
  (Real.pi / 2 + (n : ℝ) * Real.pi) / (ω + (J - K) * (-1 : ℝ) ^ n)

theorem syncMarginalDelay_def (n : ℤ) (J K ω : ℝ) :
    syncMarginalDelay n J K ω =
      (Real.pi / 2 + (n : ℝ) * Real.pi) / (ω + (J - K) * (-1 : ℝ) ^ n) :=
  rfl

private lemma pi_div_two_add_int_mul_pi_ne_zero (n : ℤ) :
    Real.pi / 2 + (n : ℝ) * Real.pi ≠ 0 := by
  intro h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hhalf : (1 / 2 + (n : ℝ)) * Real.pi = 0 := by linarith
  rcases mul_eq_zero.mp hhalf with h1 | h2
  · have : (2 : ℝ) * (n : ℝ) + 1 = 0 := by linarith
    have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast this
    omega
  · exact hpi h2

/-- Whenever the denominator $\omega + (J - K)(-1)^n$ is nonzero, `syncMarginalDelay n J K ω`
is nonzero. -/
theorem syncMarginalDelay_ne_zero {n : ℤ} {J K ω : ℝ}
    (hden : ω + (J - K) * (-1 : ℝ) ^ n ≠ 0) :
    syncMarginalDelay n J K ω ≠ 0 :=
  div_ne_zero (pi_div_two_add_int_mul_pi_ne_zero n) hden

/-- Exact specification of the $n$-th marginal curve (Eq. (17)): whenever
$\omega + (J - K)(-1)^n \ne 0$ and $\tau = \tau_n(K)$, setting
$\Omega = (\pi/2 + n\pi)/\tau$ solves the synchronized self-consistency equation (Eq. (11))
with $\cos(\Omega\tau) = 0$. -/
theorem syncMarginalDelay_spec {n : ℤ} {J K ω τ : ℝ}
    (hden : ω + (J - K) * (-1 : ℝ) ^ n ≠ 0)
    (hτ : τ = syncMarginalDelay n J K ω) :
    let Ω : ℝ := (Real.pi / 2 + (n : ℝ) * Real.pi) / τ
    syncSelfConsistency J K ω τ Ω ∧ syncCos Ω τ = 0 ∧ ¬ IsSyncBranchStable J K τ Ω := by
  intro Ω
  have hτ_ne : τ ≠ 0 := hτ ▸ syncMarginalDelay_ne_zero hden
  have hnum_ne : Real.pi / 2 + (n : ℝ) * Real.pi ≠ 0 := pi_div_two_add_int_mul_pi_ne_zero n
  have hΩτ : Ω * τ = Real.pi / 2 + (n : ℝ) * Real.pi := by
    dsimp [Ω]
    exact div_mul_cancel₀ _ hτ_ne
  have hcos : syncCos Ω τ = 0 := by
    rw [syncCos_def, hΩτ, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  have hsin : Real.sin (Ω * τ) = (-1 : ℝ) ^ n := by
    rw [hΩτ, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
  have hΩ_eq : Ω = ω + (J - K) * (-1 : ℝ) ^ n := by
    dsimp [Ω]
    rw [hτ, syncMarginalDelay_def]
    field_simp [hnum_ne, hden]
    apply div_self
    intro h0
    have : Real.pi / 2 + (n : ℝ) * Real.pi = 0 := by
      have h1 : (1 + 2 * (n : ℝ)) * Real.pi = 0 := by
        rw [h0, zero_mul]
      linarith
    exact hnum_ne this
  refine ⟨?_, hcos, ?_⟩
  · rw [syncSelfConsistency_def, hsin, hΩ_eq]
  · rw [isSyncBranchStable_def, hcos, zero_mul]
    rintro ⟨h0, _⟩
    exact lt_irrefl 0 h0

end Papers.arxiv_2609_36293
