module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2608_10612.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# A Priori Conservation Laws and Pair-Potential Bounds

Conservation of total momentum and total energy along the microscopic Newtonian flow, together with
Appendix A lower bounds for pair-potential sums, weighted-force bounds, kinetic-energy bounds, and
quadratic-in-time second-moment growth bounds.

## Main declarations

* `Papers.«arxiv-2608.10612».totalMomentum_hasDerivAt_zero`,
  `Papers.«arxiv-2608.10612».totalMomentum_eq_of_isNewtonFlowSolution`,
  `Papers.«arxiv-2608.10612».totalEnergy_hasDerivAt_zero`,
  `Papers.«arxiv-2608.10612».totalEnergy_eq_of_isNewtonFlowSolution`: conservation of momentum and
  total energy along `IsNewtonFlowSolution`.
* `Papers.«arxiv-2608.10612».pair_sum_lower_bound_of_asymptotics`,
  `Papers.«arxiv-2608.10612».exists_psi_chi_bounds`: dyadic sphere-packing lower bound functions
  `Ψ` and `χ`.
* `Papers.«arxiv-2608.10612».pair_sum_lower_bound_all_ones`,
  `Papers.«arxiv-2608.10612».pair_sum_lower_bound_subset`,
  `Papers.«arxiv-2608.10612».pair_sum_lower_bound_of_nonneg`,
  `Papers.«arxiv-2608.10612».morrey_pair_sum_lower_bound`,
  `Papers.«arxiv-2608.10612».morrey_pair_sum_lower_bound_rescaled`: uniform Ruelle-type pair-sum
  lower bounds.
* `Papers.«arxiv-2608.10612».lennardJones_pair_sum_alpha_counterexample`,
  `Papers.«arxiv-2608.10612».not_forall_alpha_pair_sum_lower_bound`: compiling counterexample
  showing `(A.1)` fails for arbitrary symmetric `{0, 1}` interaction masks on sign-changing
  potentials satisfying Assumption 1.
* `Papers.«arxiv-2608.10612».weightedForce_sum_le_potential`,
  `Papers.«arxiv-2608.10612».weightedForce_sum_le_potential_rescaled`: weighted-force bound
  controlled by the pair potential.
* `Papers.«arxiv-2608.10612».kineticEnergy_le_of_totalEnergy`,
  `Papers.«arxiv-2608.10612».positionSecondMoment_le_of_totalEnergy`: uniform kinetic-energy and
  second-moment growth bounds along Newtonian trajectories.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - Section 1.1 (lines 110–138): `totalMomentum_hasDerivAt_zero`,
    `totalMomentum_eq_of_isNewtonFlowSolution`, `totalEnergy_hasDerivAt_zero`,
    `totalEnergy_eq_of_isNewtonFlowSolution`.
  - Appendix A, `\label{lem:psi_chi}` (lines 3031–3054): `pair_sum_lower_bound_of_asymptotics`,
    `exists_psi_chi_bounds`.
  - Appendix A, `\label{thm:lower_bound}` / `(A.1)` (lines 3056–3065):
    `lennardJones_pair_sum_alpha_counterexample`, `not_forall_alpha_pair_sum_lower_bound`,
    `pair_sum_lower_bound_all_ones`, `pair_sum_lower_bound_subset`,
    `pair_sum_lower_bound_of_nonneg`, `morrey_pair_sum_lower_bound`.
  - Appendix A, `\label{thm:LNbound}` / `(A.2)`–`(A.5)` (lines 3070–3101):
    `weightedForce_sum_le_potential`, `weightedForce_sum_le_potential_rescaled`.
  - Appendix A, `\label{thm:A.2}` / `(A.6)`–`(A.8)` (lines 3108–3154):
    `kineticEnergy_le_of_totalEnergy`, `positionSecondMoment_le_of_totalEnergy`.

## Formalization notes

* Lemma `\label{thm:lower_bound}` / `(A.1)` (lines 3056–3065) states a uniform lower bound
  `-n * L` for arbitrary symmetric masks `α_{ik} ∈ {0, 1}` (also with typo `y_j` in `(A.1)`).
  For sign-changing potentials satisfying `(1.2)`, such as `Φ(r) = r^(-6) - 2 * r^(-4)`, placing
  two tight clusters at unit separation with `α_{ik} = 1` only across clusters makes the sum
  `≤ -m^2` for `2 * m` particles, disproving `(A.1)` for general symmetric `α_{ik}`. The repaired
  statements hold for all-ones (`α_{ik} = 1`), subset indicators (`i ∈ S ∧ k ∈ S`), and
  nonnegative `Φ`.
* In the proof of `\label{thm:LNbound}` (line 3087), `Φ₁(r) = (δ + 1) Φ(r) - r |Φ'(r)|` need not
  be `C^1` on `(0, ∞)` when `Φ` is only `C^1`; however `Φ₁` is continuous on `(0, ∞)` with the
  same `r^s` asymptotics at `0⁺` and `+∞`, which suffices for `pair_sum_lower_bound_all_ones`.
* In the proof of `\label{thm:A.2}` (lines 3135–3154), the potential term omits the constant `K`
  (while `(1.3)` and Section 2 include `K` in `m_N * H_N`). With `totalEnergy` from `Defs.lean`,
  the kinetic bound becomes `2 * E_N + K * L * N * m`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Momentum and Energy Conservation along the Microscopic Flow -/

private lemma sum_pairForce_eq_zero {N : ℕ} (K ε : ℝ) (Φ' : ℝ → ℝ) (x : Config3 N) :
    ∑ i : Fin N, pairForce K ε Φ' x i = 0 := by
  simp_rw [pairForce_def, ← Finset.smul_sum]
  let f : Fin N → Fin N → Space3 :=
    fun i j ↦ (Φ' (‖x i - x j‖ / ε) / ‖x i - x j‖) • (x i - x j)
  have hf_diag : ∀ i : Fin N, f i i = 0 := fun i ↦ by
    dsimp [f]
    rw [sub_self, smul_zero]
  have hf_erase : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j = ∑ j : Fin N, f i j :=
    fun i ↦ by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin N)) (f i) (Finset.mem_univ i)
      rw [hf_diag i, zero_add] at h
      exact h
  have hsum_zero : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j = 0 := by
    simp_rw [hf_erase]
    have hsymm : ∀ i j : Fin N, f j i = -f i j := fun i j ↦ by
      dsimp [f]
      rw [norm_sub_rev (x j) (x i), ← neg_sub (x i) (x j), smul_neg]
    have hneg : ∑ i : Fin N, ∑ j : Fin N, f i j = -∑ i : Fin N, ∑ j : Fin N, f i j := by
      calc
        ∑ i : Fin N, ∑ j : Fin N, f i j
            = ∑ j : Fin N, ∑ i : Fin N, f i j := Finset.sum_comm
        _ = ∑ j : Fin N, ∑ i : Fin N, -f j i :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hsymm j i
        _ = -∑ i : Fin N, ∑ j : Fin N, f i j := by simp only [Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, f i j = 0 := by
      rw [two_smul]
      nth_rw 2 [hneg]
      rw [add_neg_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hsum_zero, smul_zero]

/-- Total microscopic momentum has zero time derivative along a Newtonian flow solution. -/
theorem totalMomentum_hasDerivAt_zero {N : ℕ} {I : Set ℝ} {m K ε : ℝ} {Φ' : ℝ → ℝ}
    {x u : ℝ → Config3 N} (hsol : IsNewtonFlowSolution I K ε Φ' x u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ totalMomentum m (u τ)) 0 t := by
  have hu : ∀ i : Fin N, HasDerivAt (fun τ ↦ u τ i) (pairForce K ε Φ' (x t) i) t :=
    (isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol |>.2.2 t ht
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin N, u τ i)
      (∑ i : Fin N, pairForce K ε Φ' (x t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ hu i
  rw [sum_pairForce_eq_zero] at hsum
  have hmul : HasDerivAt (fun τ ↦ m • ∑ i : Fin N, u τ i) (m • (0 : Space3)) t :=
    hsum.const_smul m
  rw [smul_zero] at hmul
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [totalMomentum_def]

/-- Total microscopic momentum is constant along a Newtonian flow solution on any convex
time domain. -/
theorem totalMomentum_eq_of_isNewtonFlowSolution {N : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {m K ε : ℝ} {Φ' : ℝ → ℝ} {x u : ℝ → Config3 N}
    (hsol : IsNewtonFlowSolution I K ε Φ' x u) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    totalMomentum m (u t) = totalMomentum m (u t₀) := by
  have hle : ‖totalMomentum m (u t) - totalMomentum m (u t₀)‖ ≤ 0 * ‖t - t₀‖ :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (totalMomentum_hasDerivAt_zero hsol hτ).hasDerivWithinAt)
      (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

private lemma hasDerivAt_norm_of_ne_zero {f : ℝ → Space3} {f' : Space3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun τ ↦ ‖f τ‖) (⟪f t, f'⟫_ℝ / ‖f t‖) t := by
  have hsq : HasDerivAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * ⟪f t, f'⟫_ℝ) t := hf.norm_sq
  have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr hne
  have hsqrt := hsq.sqrt (pow_ne_zero 2 hpos.ne')
  have hval : Real.sqrt (‖f t‖ ^ 2) = ‖f t‖ := Real.sqrt_sq hpos.le
  have hderiv : (2 * ⟪f t, f'⟫_ℝ) / (2 * Real.sqrt (‖f t‖ ^ 2)) = ⟪f t, f'⟫_ℝ / ‖f t‖ := by
    rw [hval]
    field_simp [hpos.ne']
  rw [hderiv] at hsqrt
  refine hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  exact (Real.sqrt_sq (norm_nonneg (f τ))).symm

/-- Total microscopic energy has zero time derivative along a Newtonian flow solution. -/
theorem totalEnergy_hasDerivAt_zero {N : ℕ} {I : Set ℝ} {m K ε : ℝ} {Φ Φ' : ℝ → ℝ}
    (hε : 0 < ε) (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    {x u : ℝ → Config3 N} (hsol : IsNewtonFlowSolution I K ε Φ' x u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ totalEnergy m K ε Φ (x τ) (u τ)) 0 t := by
  obtain ⟨hdist, hx, hu⟩ := (isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol
  have hkin_i : ∀ i : Fin N,
      HasDerivAt (fun τ ↦ ‖u τ i‖ ^ 2) (2 * ⟪u t i, pairForce K ε Φ' (x t) i⟫_ℝ) t :=
    fun i ↦ (hu t ht i).norm_sq
  have hkin : HasDerivAt (fun τ ↦ (m / 2) * ∑ i : Fin N, ‖u τ i‖ ^ 2)
      ((m / 2) * ∑ i : Fin N, (2 * ⟪u t i, pairForce K ε Φ' (x t) i⟫_ℝ)) t :=
    (HasDerivAt.fun_sum fun i _ ↦ hkin_i i).const_mul (m / 2)
  have hpot_pair : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun τ ↦ Φ (‖x τ i - x τ j‖ / ε))
        (Φ' (‖x t i - x t j‖ / ε) *
          (⟪x t i - x t j, u t i - u t j⟫_ℝ / (‖x t i - x t j‖ * ε))) t := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hne : x t i - x t j ≠ 0 := sub_ne_zero.mpr (hdist t ht i j hij)
    have hnorm : HasDerivAt (fun τ ↦ ‖x τ i - x τ j‖)
        (⟪x t i - x t j, u t i - u t j⟫_ℝ / ‖x t i - x t j‖) t :=
      hasDerivAt_norm_of_ne_zero ((hx t ht i).sub (hx t ht j)) hne
    have hdiv : HasDerivAt (fun τ ↦ ‖x τ i - x τ j‖ / ε)
        ((⟪x t i - x t j, u t i - u t j⟫_ℝ / ‖x t i - x t j‖) / ε) t :=
      hnorm.div_const ε
    have hpos : 0 < ‖x t i - x t j‖ / ε := div_pos (norm_pos_iff.mpr hne) hε
    have hcomp := (hΦ _ hpos).comp t hdiv
    simpa only [Function.comp_def, div_div] using hcomp
  have hpot : HasDerivAt
      (fun τ ↦ m * ((K / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Φ (‖x τ i - x τ j‖ / ε)))
      (m * ((K / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Φ' (‖x t i - x t j‖ / ε) *
          (⟪x t i - x t j, u t i - u t j⟫_ℝ / (‖x t i - x t j‖ * ε)))) t :=
    ((HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.fun_sum fun j hj ↦ hpot_pair i j hj).const_mul (K / 2)).const_mul m
  have hsum := hkin.add hpot
  let c : Fin N → Fin N → ℝ :=
    fun i j ↦ Φ' (‖x t i - x t j‖ / ε) / (‖x t i - x t j‖ * ε)
  have hkin_val : (m / 2) * ∑ i : Fin N, (2 * ⟪u t i, pairForce K ε Φ' (x t) i⟫_ℝ) =
      -(m * K) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        c i j * ⟪u t i, x t i - x t j⟫_ℝ := by
    have hpair : ∀ i : Fin N, ⟪u t i, pairForce K ε Φ' (x t) i⟫_ℝ =
        -K * ∑ j ∈ Finset.univ.erase i, c i j * ⟪u t i, x t i - x t j⟫_ℝ := fun i ↦ by
      rw [pairForce_def, real_inner_smul_right, inner_sum]
      simp_rw [real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [c]
      ring
    simp_rw [hpair, ← Finset.mul_sum]
    ring
  have hpot_val : m * ((K / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      Φ' (‖x t i - x t j‖ / ε) *
        (⟪x t i - x t j, u t i - u t j⟫_ℝ / (‖x t i - x t j‖ * ε))) =
      (m * K) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        c i j * ⟪u t i, x t i - x t j⟫_ℝ := by
    let g1 : Fin N → Fin N → ℝ := fun i j ↦ c i j * ⟪x t i - x t j, u t i⟫_ℝ
    let g2 : Fin N → Fin N → ℝ := fun i j ↦ c i j * ⟪x t i - x t j, u t j⟫_ℝ
    have hg1_diag : ∀ i : Fin N, g1 i i = 0 := fun i ↦ by
      dsimp [g1]; rw [sub_self, inner_zero_left, mul_zero]
    have hg2_diag : ∀ i : Fin N, g2 i i = 0 := fun i ↦ by
      dsimp [g2]; rw [sub_self, inner_zero_left, mul_zero]
    have hg_erase : ∀ (g : Fin N → Fin N → ℝ), (∀ i, g i i = 0) →
        ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j = ∑ j : Fin N, g i j :=
      fun g hdiag i ↦ by
        have h := Finset.add_sum_erase (Finset.univ : Finset (Fin N)) (g i) (Finset.mem_univ i)
        rw [hdiag i, zero_add] at h
        exact h
    have hsplit : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Φ' (‖x t i - x t j‖ / ε) *
          (⟪x t i - x t j, u t i - u t j⟫_ℝ / (‖x t i - x t j‖ * ε)) =
        2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, c i j * ⟪u t i, x t i - x t j⟫_ℝ := by
      have hrewrite : ∀ i j : Fin N,
          Φ' (‖x t i - x t j‖ / ε) *
            (⟪x t i - x t j, u t i - u t j⟫_ℝ / (‖x t i - x t j‖ * ε)) =
            g1 i j - g2 i j := fun i j ↦ by
        dsimp [g1, g2, c]
        rw [inner_sub_right]
        ring
      simp_rw [hrewrite, Finset.sum_sub_distrib, hg_erase g1 hg1_diag, hg_erase g2 hg2_diag]
      have hswap : ∑ i : Fin N, ∑ j : Fin N, g2 i j =
          -∑ i : Fin N, ∑ j : Fin N, g1 i j := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [g1, g2, c]
        rw [norm_sub_rev (x t i) (x t j), ← neg_sub (x t j) (x t i), inner_neg_left, mul_neg]
      rw [hswap, sub_neg_eq_add, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hg_erase g1 hg1_diag]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [g1]
      rw [real_inner_comm]
    rw [hsplit]
    ring
  rw [hkin_val, hpot_val, neg_mul, neg_add_cancel] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [totalEnergy_def, interactionEnergy_def]
  rfl

/-- Total microscopic energy is constant along a Newtonian flow solution on any convex
time domain. -/
theorem totalEnergy_eq_of_isNewtonFlowSolution {N : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {m K ε : ℝ} {Φ Φ' : ℝ → ℝ} (hε : 0 < ε) (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    {x u : ℝ → Config3 N} (hsol : IsNewtonFlowSolution I K ε Φ' x u)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    totalEnergy m K ε Φ (x t) (u t) = totalEnergy m K ε Φ (x t₀) (u t₀) := by
  have hle : ‖totalEnergy m K ε Φ (x t) (u t) - totalEnergy m K ε Φ (x t₀) (u t₀)‖ ≤
      0 * ‖t - t₀‖ :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (totalEnergy_hasDerivAt_zero hε hΦ hsol hτ).hasDerivWithinAt)
      (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-! ### 2. Lower-Bound Functions via Dyadic Sphere Packing -/

private lemma tendsto_rpow_pos_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ ↦ r ^ a) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun r : ℝ ↦ r ^ a) 0 :=
    Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
  simpa [Real.zero_rpow ha.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma packing_shell_card_le {n : ℕ} (S : Finset (Fin n)) (y : Fin n → Space3)
    (center : Space3) {h ρ : ℝ} (hh : 0 < h) (hρ : h ≤ ρ) (m : ℕ)
    (hdist_pair : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → h ≤ ‖y k₁ - y k₂‖)
    (hm : ∀ k ∈ S, ‖y k - center‖ < (2 : ℝ) ^ (m + 1) * ρ) :
    (S.card : ℝ) ≤ 512 * (2 : ℝ) ^ (3 * m) * ρ ^ 3 * h ^ (-3 : ℝ) := by
  have hρ_pos : 0 < ρ := hh.trans_le hρ
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint (fun k ↦ Metric.ball (y k) (h / 2)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    refine Set.disjoint_left.mpr fun z hzk₁ hzk₂ ↦ ?_
    rw [Metric.mem_ball] at hzk₁ hzk₂
    have htri : dist (y k₁) (y k₂) ≤ dist (y k₁) z + dist z (y k₂) :=
      dist_triangle (y k₁) z (y k₂)
    rw [dist_comm (y k₁) z] at htri
    have hdist_ge : h ≤ dist (y k₁) (y k₂) := by
      rw [dist_eq_norm]; exact hdist_pair k₁ hk₁ k₂ hk₂ hne
    linarith
  have hsub : ⋃ k ∈ S, Metric.ball (y k) (h / 2) ⊆
      Metric.ball center ((2 : ℝ) ^ (m + 2) * ρ) := by
    intro z hz
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hz
    obtain ⟨k, hk, hzk⟩ := hz
    have hkm : dist (y k) center < (2 : ℝ) ^ (m + 1) * ρ := by
      rw [dist_eq_norm]; exact hm k hk
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hhalf : h / 2 ≤ (2 : ℝ) ^ m * ρ := by nlinarith
    have hpow : (2 : ℝ) ^ m * ρ + (2 : ℝ) ^ (m + 1) * ρ < (2 : ℝ) ^ (m + 2) * ρ := by
      have hpos : 0 < (2 : ℝ) ^ m * ρ := mul_pos (by positivity) hρ_pos
      calc
        (2 : ℝ) ^ m * ρ + (2 : ℝ) ^ (m + 1) * ρ
            = 3 * ((2 : ℝ) ^ m * ρ) := by rw [pow_succ]; ring
        _ < 4 * ((2 : ℝ) ^ m * ρ) := by linarith
        _ = (2 : ℝ) ^ (m + 2) * ρ := by rw [pow_add]; ring
    rw [Metric.mem_ball]
    exact (dist_triangle z (y k) center).trans_lt (by linarith)
  have hvol_eq : volume (⋃ k ∈ S, Metric.ball (y k) (h / 2)) =
      ∑ k ∈ S, volume (Metric.ball (y k) (h / 2)) :=
    measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball
  have hvol_le : ∑ k ∈ S, volume (Metric.ball (y k) (h / 2)) ≤
      volume (Metric.ball center ((2 : ℝ) ^ (m + 2) * ρ)) :=
    hvol_eq ▸ measure_mono hsub
  simp_rw [EuclideanSpace.volume_ball_fin_three] at hvol_le
  have hpi : 0 < Real.pi * 4 / 3 := by positivity
  have h1 : ∑ _k ∈ S, ENNReal.ofReal (h / 2) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) =
      ENNReal.ofReal ((S.card : ℝ) * ((h / 2) ^ 3 * (Real.pi * 4 / 3))) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ (m + 2) * ρ) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) =
      ENNReal.ofReal (((2 : ℝ) ^ (m + 2) * ρ) ^ 3 * (Real.pi * 4 / 3)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [h1, h2, ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_assoc] at hvol_le
  have hdiv : (S.card : ℝ) * (h / 2) ^ 3 ≤ ((2 : ℝ) ^ (m + 2) * ρ) ^ 3 :=
    le_of_mul_le_mul_right hvol_le hpi
  have hpow3 : h ^ (-3 : ℝ) = (h ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hh.le, Real.rpow_natCast]
  have hh3 : 0 < (h / 2) ^ 3 := by positivity
  rw [← le_div_iff₀ hh3] at hdiv
  calc
    (S.card : ℝ) ≤ ((2 : ℝ) ^ (m + 2) * ρ) ^ 3 / (h / 2) ^ 3 := hdiv
    _ = 512 * (2 : ℝ) ^ (3 * m) * ρ ^ 3 * (h ^ 3)⁻¹ := by
      rw [pow_mul]
      have hexp : ((2 : ℝ) ^ (m + 2)) ^ 3 = 64 * ((2 : ℝ) ^ 3) ^ m := by
        calc
          ((2 : ℝ) ^ (m + 2)) ^ 3 = (4 * (2 : ℝ) ^ m) ^ 3 := by
            rw [pow_add]; ring
          _ = 64 * ((2 : ℝ) ^ m) ^ 3 := by ring
          _ = 64 * ((2 : ℝ) ^ 3) ^ m := by rw [← pow_mul, mul_comm m 3, pow_mul]
      rw [mul_pow, hexp, div_pow]
      ring
    _ = 512 * (2 : ℝ) ^ (3 * m) * ρ ^ 3 * h ^ (-3 : ℝ) := by rw [hpow3]

private lemma pair_sum_subset_packing_bound {F : ℝ → ℝ} {s r₀ M : ℝ}
    (hs : 3 < s) (hM : 0 < M)
    (hF_near : ∀ r ∈ Ioc 0 r₀, 0 ≤ F r) (hF_far : ∀ r ≥ r₀, -M * r ^ (-s) ≤ F r)
    {n : ℕ} (S : Finset (Fin n)) (y : Fin n → Space3) (center : Space3) {h : ℝ}
    (hh : 0 < h) (hdist_c : ∀ k ∈ S, h ≤ ‖y k - center‖)
    (hdist_p : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → h ≤ ‖y k₁ - y k₂‖) :
    -(512 * M * (1 - (2 : ℝ) ^ (3 - s))⁻¹) * (max h r₀) ^ (3 - s) * h ^ (-3 : ℝ) ≤
      ∑ k ∈ S, F ‖y k - center‖ := by
  let q : ℝ := (2 : ℝ) ^ (3 - s)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have hs3 : (3 - s : ℝ) < 0 := by linarith
    simpa [q] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs3
  have hSgeom_pos : 0 < (1 - q)⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
  let ρ : ℝ := max h r₀
  have hρ_h : h ≤ ρ := le_max_left h r₀
  have hρ_pos : 0 < ρ := hh.trans_le hρ_h
  let S_neg : Finset (Fin n) := S.filter (fun k ↦ r₀ ≤ ‖y k - center‖)
  have hdrop : ∑ k ∈ S_neg, F ‖y k - center‖ ≤ ∑ k ∈ S, F ‖y k - center‖ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hkS hk_not ↦ ?_
    simp only [S_neg, Finset.mem_filter, not_and, not_le] at hk_not
    have hk_lt : ‖y k - center‖ < r₀ := hk_not hkS
    have hk_pos : 0 < ‖y k - center‖ := hh.trans_le (hdist_c k hkS)
    exact hF_near _ ⟨hk_pos, hk_lt.le⟩
  have hlow : ∑ k ∈ S_neg, (-M * ‖y k - center‖ ^ (-s)) ≤ ∑ k ∈ S_neg, F ‖y k - center‖ :=
    Finset.sum_le_sum fun k hk ↦ hF_far _ (Finset.mem_filter.mp hk).2
  have hk_ge_ρ : ∀ k ∈ S_neg, ρ ≤ ‖y k - center‖ := fun k hk ↦
    max_le (hdist_c k (Finset.mem_filter.mp hk).1) (Finset.mem_filter.mp hk).2
  let R : ℝ := ∑ k ∈ S_neg, ‖y k - center‖
  have h2pow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨K_max, hK_max⟩ := (h2pow.eventually (eventually_gt_atTop (R / ρ))).exists
  have hbound_R : ∀ k ∈ S_neg, ‖y k - center‖ < (2 : ℝ) ^ K_max * ρ := fun k hk ↦ by
    have hle : ‖y k - center‖ ≤ R :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (y j - center)) hk
    exact hle.trans_lt ((div_lt_iff₀ hρ_pos).mp hK_max)
  let T : ℕ → Finset (Fin n) := fun m ↦ S_neg.filter
    (fun k ↦ (2 : ℝ) ^ m * ρ ≤ ‖y k - center‖ ∧ ‖y k - center‖ < (2 : ℝ) ^ (m + 1) * ρ)
  have hT_disj : Set.PairwiseDisjoint (Finset.range K_max : Set ℕ) T := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : (2 : ℝ) ^ (m₁ + 1) * ρ ≤ (2 : ℝ) ^ m₂ * ρ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) hρ_pos.le
      linarith
    · have hpow : (2 : ℝ) ^ (m₂ + 1) * ρ ≤ (2 : ℝ) ^ m₁ * ρ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) hρ_pos.le
      linarith
  have hcover : (Finset.range K_max).biUnion T = S_neg := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, T]
    constructor
    · rintro ⟨_, _, hk, _⟩; exact hk
    · intro hk
      have hK_pos : 0 < K_max := by
        by_contra h0
        have hK0 : K_max = 0 := Nat.eq_zero_of_not_pos h0
        have h1 := hbound_R k hk
        rw [hK0, pow_zero, one_mul] at h1
        exact (hk_ge_ρ k hk).not_gt h1
      have hex : ∃ m : ℕ, ‖y k - center‖ < (2 : ℝ) ^ (m + 1) * ρ := by
        refine ⟨K_max - 1, ?_⟩
        rw [Nat.sub_add_cancel hK_pos]
        exact hbound_R k hk
      classical
      let m := Nat.find hex
      have hm_spec : ‖y k - center‖ < (2 : ℝ) ^ (m + 1) * ρ := Nat.find_spec hex
      have hm_lt : m < K_max := by
        have hle : m ≤ K_max - 1 := Nat.find_min' hex
          (by rw [Nat.sub_add_cancel hK_pos]; exact hbound_R k hk)
        omega
      have hm_ge : (2 : ℝ) ^ m * ρ ≤ ‖y k - center‖ := by
        cases h_eq : m with
        | zero =>
          have h0 : (2 : ℝ) ^ 0 * ρ ≤ ‖y k - center‖ := by simpa using hk_ge_ρ k hk
          exact h0
        | succ m' =>
          have hlt : m' < Nat.find hex := by dsimp [m] at h_eq; omega
          exact not_lt.mp (Nat.find_min hex hlt)
      exact ⟨m, hm_lt, hk, hm_ge, hm_spec⟩
  have hshell : ∀ m : ℕ,
      -(512 * M * ρ ^ (3 - s) * h ^ (-3 : ℝ)) * q ^ m ≤
        ∑ k ∈ T m, (-M * ‖y k - center‖ ^ (-s)) := fun m ↦ by
    have hcard : ((T m).card : ℝ) ≤ 512 * (2 : ℝ) ^ (3 * m) * ρ ^ 3 * h ^ (-3 : ℝ) :=
      packing_shell_card_le (T m) y center hh hρ_h m
        (fun k₁ hk₁ k₂ hk₂ hne ↦
          hdist_p k₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).1).1
            k₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).1 hne)
        (fun k hk ↦ (Finset.mem_filter.mp hk).2.2)
    have hterm : ∀ k ∈ T m,
        -M * ((2 : ℝ) ^ m * ρ) ^ (-s) ≤ -M * ‖y k - center‖ ^ (-s) := fun k hk ↦ by
      have hk_ge : (2 : ℝ) ^ m * ρ ≤ ‖y k - center‖ := (Finset.mem_filter.mp hk).2.1
      have hrpow : ‖y k - center‖ ^ (-s) ≤ ((2 : ℝ) ^ m * ρ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hk_ge (by linarith)
      nlinarith
    have hsum_term : -M * ((T m).card : ℝ) * ((2 : ℝ) ^ m * ρ) ^ (-s) ≤
        ∑ k ∈ T m, (-M * ‖y k - center‖ ^ (-s)) := by
      calc
        -M * ((T m).card : ℝ) * ((2 : ℝ) ^ m * ρ) ^ (-s)
            = ∑ _k ∈ T m, (-M * ((2 : ℝ) ^ m * ρ) ^ (-s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ T m, (-M * ‖y k - center‖ ^ (-s)) := Finset.sum_le_sum hterm
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsplit_pow : ((2 : ℝ) ^ m * ρ) ^ (-s) = (2 : ℝ) ^ (-(s * m)) * ρ ^ (-s) := by
      rw [Real.mul_rpow h2m_pos.le hρ_pos.le, ← Real.rpow_natCast (2 : ℝ) m,
        ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    have hpow_comb : (2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ (-(s * m)) = q ^ m := by
      rw [← Real.rpow_natCast (2 : ℝ) (3 * m), ← Real.rpow_add (by norm_num)]
      have hqm : q ^ m = (2 : ℝ) ^ ((3 - s) * m) := by
        dsimp [q]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [hqm]
      congr 1; push_cast; ring
    have hρ_comb : ρ ^ (3 : ℕ) * ρ ^ (-s) = ρ ^ (3 - s) := by
      rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ_pos]
      congr 1
    have hnonneg_fac : 0 ≤ M * ((2 : ℝ) ^ m * ρ) ^ (-s) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcard hnonneg_fac
    have hcal : -(M * ((2 : ℝ) ^ m * ρ) ^ (-s) *
          (512 * (2 : ℝ) ^ (3 * m) * ρ ^ 3 * h ^ (-3 : ℝ))) =
        -(512 * M * ρ ^ (3 - s) * h ^ (-3 : ℝ)) * q ^ m := by
      rw [hsplit_pow]
      calc
        -(M * ((2 : ℝ) ^ (-(s * m)) * ρ ^ (-s)) *
            (512 * (2 : ℝ) ^ (3 * m) * ρ ^ 3 * h ^ (-3 : ℝ)))
            = -(512 * M * (ρ ^ (3 : ℕ) * ρ ^ (-s)) * h ^ (-3 : ℝ) *
                ((2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ (-(s * m)))) := by ring
        _ = -(512 * M * ρ ^ (3 - s) * h ^ (-3 : ℝ)) * q ^ m := by
          rw [hρ_comb, hpow_comb]; ring
    nlinarith [hsum_term, hmul, hcal]
  have hgeom : ∑ m ∈ Finset.range K_max, q ^ m ≤ (1 - q)⁻¹ := by
    have hsum := (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum
      (Finset.range K_max) fun m _ ↦ pow_nonneg hq0 m
    rwa [tsum_geometric_of_lt_one hq0 hq1] at hsum
  have hbi : ∑ k ∈ S_neg, (-M * ‖y k - center‖ ^ (-s)) =
      ∑ m ∈ Finset.range K_max, ∑ k ∈ T m, (-M * ‖y k - center‖ ^ (-s)) := by
    rw [← hcover, Finset.sum_biUnion hT_disj]
  have hfin : -(512 * M * ρ ^ (3 - s) * h ^ (-3 : ℝ)) * ∑ m ∈ Finset.range K_max, q ^ m ≤
      ∑ k ∈ S_neg, (-M * ‖y k - center‖ ^ (-s)) := by
    rw [hbi, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦ hshell m
  have hfac_nonneg : 0 ≤ 512 * M * ρ ^ (3 - s) * h ^ (-3 : ℝ) := by positivity
  have hgeom_mul : -(512 * M * ρ ^ (3 - s) * h ^ (-3 : ℝ)) * (1 - q)⁻¹ ≤
      -(512 * M * ρ ^ (3 - s) * h ^ (-3 : ℝ)) * ∑ m ∈ Finset.range K_max, q ^ m := by
    nlinarith [mul_le_mul_of_nonneg_left hgeom hfac_nonneg]
  have hrearr : -(512 * M * (1 - (2 : ℝ) ^ (3 - s))⁻¹) * ρ ^ (3 - s) * h ^ (-3 : ℝ) =
      -(512 * M * ρ ^ (3 - s) * h ^ (-3 : ℝ)) * (1 - q)⁻¹ := by
    dsimp [q]; ring
  rw [hrearr]
  exact hgeom_mul.trans (hfin.trans (hlow.trans hdrop))

/-- General dyadic sphere-packing lower-bound theorem for any continuous potential on `(0, ∞)`
with `r ^ s * F r → +∞` as `r → 0⁺` and `r ^ s * F r → 0` as `r → +∞` (`3 < s`). -/
theorem pair_sum_lower_bound_of_asymptotics {F : ℝ → ℝ} {s : ℝ} (hs : 3 < s)
    (hF_cont : ContinuousOn F (Ioi 0))
    (hF_zero : Tendsto (fun r ↦ r ^ s * F r) (𝓝[>] 0) atTop)
    (hF_inf : Tendsto (fun r ↦ r ^ s * F r) atTop (𝓝 0)) :
    ∃ Ψ χ : ℝ → ℝ,
      (∀ h, χ h = F h + Ψ h) ∧
      StrictMonoOn Ψ (Ioi 0) ∧
      (∀ h > 0, Ψ h < 0) ∧
      Tendsto χ (𝓝[>] 0) atTop ∧
      (∀ {n : ℕ} (y : Fin n → Space3) {h : ℝ}, 0 < h →
        (∀ i k, i ≠ k → h ≤ ‖y i - y k‖) →
        ∀ j : Fin n, Ψ h ≤ ∑ k ∈ Finset.univ.erase j, F ‖y k - y j‖) ∧
      (∀ {n : ℕ} (y : Fin n → Space3) {h : ℝ}, 0 < h →
        (∀ i k, i ≠ k → h ≤ ‖y i - y k‖) →
        ∀ {j : Fin n}, (∃ k₀ ≠ j, ‖y k₀ - y j‖ = h) →
        χ h ≤ ∑ k ∈ Finset.univ.erase j, F ‖y k - y j‖) := by
  have hev0 : ∀ᶠ r in 𝓝[>] 0, 1 ≤ r ^ s * F r := hF_zero (eventually_ge_atTop 1)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp hev0
  have hF_near : ∀ r ∈ Ioc 0 r₀, 0 ≤ F r := fun r hr ↦ by
    have h1 : 1 ≤ r ^ s * F r := hr₀_sub hr
    have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr.1 s
    exact (mul_nonneg_iff_of_pos_left hrs).mp (zero_le_one.trans h1)
  obtain ⟨b₀, hb₀⟩ := Metric.tendsto_atTop.mp hF_inf 1 zero_lt_one
  let r₂ : ℝ := max r₀ b₀
  have hg_cont : ContinuousOn (fun r ↦ r ^ s * F r) (Icc r₀ r₂) :=
    (continuousOn_id.rpow_const fun r (hr : r ∈ Icc r₀ r₂) ↦
      Or.inl (hr₀.trans_le hr.1).ne').mul
      (hF_cont.mono fun r (hr : r ∈ Icc r₀ r₂) ↦ hr₀.trans_le hr.1)
  obtain ⟨m₀, hm₀⟩ := isCompact_Icc.bddBelow_image hg_cont
  let M : ℝ := max 1 (-m₀)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left 1 (-m₀))
  have hF_far : ∀ r ≥ r₀, -M * r ^ (-s) ≤ F r := fun r hr ↦ by
    have hr_pos : 0 < r := hr₀.trans_le hr
    have hlow_g : -M ≤ r ^ s * F r := by
      rcases le_or_gt r r₂ with hr_le | hr_gt
      · exact le_trans (by linarith [le_max_right (1 : ℝ) (-m₀)]) (hm₀ ⟨r, ⟨hr, hr_le⟩, rfl⟩)
      · have hdist : |r ^ s * F r| < 1 := by
          simpa [Real.dist_eq] using hb₀ r (le_trans (le_max_right r₀ b₀) hr_gt.le)
        have h1 : -1 ≤ r ^ s * F r := (abs_lt.mp hdist).1.le
        exact le_trans (by linarith [le_max_left (1 : ℝ) (-m₀)]) h1
    have hrs_neg : 0 ≤ r ^ (-s) := (Real.rpow_pos_of_pos hr_pos (-s)).le
    have hmul := mul_le_mul_of_nonneg_left hlow_g hrs_neg
    have hid : r ^ (-s) * (r ^ s * F r) = F r := by
      rw [← mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hid] at hmul
    linarith [hmul]
  let q : ℝ := (2 : ℝ) ^ (3 - s)
  have hq1 : q < 1 := by
    have hs3 : (3 - s : ℝ) < 0 := by linarith
    simpa [q] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs3
  have hq_pos : 0 < 1 - q := sub_pos.mpr hq1
  let C₀ : ℝ := 512 * M * (1 - q)⁻¹
  have hC₀ : 0 < C₀ := by positivity
  let C₁ : ℝ := C₀ * r₀ ^ (3 - s)
  have hC₁ : 0 < C₁ := mul_pos hC₀ (Real.rpow_pos_of_pos hr₀ (3 - s))
  let Ψ : ℝ → ℝ := fun h ↦
    if h ≤ r₀ then -C₁ * h ^ (-3 : ℝ) else -C₁ * r₀ ^ (s - 3) * h ^ (-s)
  let χ : ℝ → ℝ := fun h ↦ F h + Ψ h
  have hC₁_eq : C₁ * r₀ ^ (s - 3) = C₀ := by
    dsimp [C₁]
    rw [mul_assoc, ← Real.rpow_add hr₀, sub_add_sub_cancel', sub_self, Real.rpow_zero, mul_one]
  have hmatch : -C₁ * r₀ ^ (-3 : ℝ) = -C₁ * r₀ ^ (s - 3) * r₀ ^ (-s) := by
    rw [mul_assoc, ← Real.rpow_add hr₀]
    congr 2; ring
  have hΨ_eq : ∀ h > 0,
      -(512 * M * (1 - (2 : ℝ) ^ (3 - s))⁻¹) * (max h r₀) ^ (3 - s) * h ^ (-3 : ℝ) = Ψ h :=
    fun h hh ↦ by
      dsimp [Ψ]
      split_ifs with hle
      · rw [max_eq_right hle]
        dsimp [C₁, C₀, q]; ring
      · have hlt : r₀ < h := lt_of_not_ge hle
        rw [max_eq_left hlt.le, neg_mul C₁ (r₀ ^ (s - 3)), hC₁_eq]
        have hcomb : h ^ (3 - s) * h ^ (-3 : ℝ) = h ^ (-s) := by
          rw [← Real.rpow_add hh]; congr 1; ring
        dsimp [C₀, q]
        rw [mul_assoc (-(512 * M * (1 - (2 : ℝ) ^ (3 - s))⁻¹)), hcomb, neg_mul]
  refine ⟨Ψ, χ, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    change 0 < a at ha
    change 0 < b at hb
    dsimp [Ψ]
    split_ifs with ha_le hb_le hb_le
    · have hrp : b ^ (-3 : ℝ) < a ^ (-3 : ℝ) := Real.rpow_lt_rpow_of_neg ha hab (by norm_num)
      nlinarith
    · have hle : -C₁ * a ^ (-3 : ℝ) ≤ -C₁ * r₀ ^ (-3 : ℝ) := by
        have hrp : r₀ ^ (-3 : ℝ) ≤ a ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos ha ha_le (by norm_num)
        nlinarith
      have hrp : b ^ (-s) < r₀ ^ (-s) :=
        Real.rpow_lt_rpow_of_neg hr₀ (lt_of_not_ge hb_le) (by linarith)
      have hpos : 0 < C₁ * r₀ ^ (s - 3) := mul_pos hC₁ (Real.rpow_pos_of_pos hr₀ (s - 3))
      nlinarith [hmatch]
    · exact absurd (hab.trans_le hb_le).le ha_le
    · have hrp : b ^ (-s) < a ^ (-s) := Real.rpow_lt_rpow_of_neg ha hab (by linarith)
      have hpos : 0 < C₁ * r₀ ^ (s - 3) := mul_pos hC₁ (Real.rpow_pos_of_pos hr₀ (s - 3))
      nlinarith
  · intro h hh
    dsimp [Ψ]
    split_ifs
    · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hC₁) (Real.rpow_pos_of_pos hh _)
    · have hpos : 0 < C₁ * r₀ ^ (s - 3) := mul_pos hC₁ (Real.rpow_pos_of_pos hr₀ (s - 3))
      rw [neg_mul]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (Real.rpow_pos_of_pos hh _)
  · have hsub_lim : Tendsto (fun r : ℝ ↦ r ^ s * F r - C₁ * r ^ (s - 3)) (𝓝[>] 0) atTop := by
      have hg0 : Tendsto (fun r : ℝ ↦ -(C₁ * r ^ (s - 3))) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < s - 3)).const_mul C₁).neg
      have hev_ge : ∀ᶠ r in 𝓝[>] 0, -1 ≤ -(C₁ * r ^ (s - 3)) :=
        hg0 (Ici_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      simpa [sub_eq_add_neg] using tendsto_atTop_add_right_of_le' (𝓝[>] 0) (-1) hF_zero hev_ge
    have hpow_top : Tendsto (fun r : ℝ ↦ r ^ (-s)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    have hprod : Tendsto (fun r : ℝ ↦ r ^ (-s) * (r ^ s * F r - C₁ * r ^ (s - 3)))
        (𝓝[>] 0) atTop := hpow_top.atTop_mul_atTop₀ hsub_lim
    refine hprod.congr' ?_
    filter_upwards [(nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem hr₀] with r ⟨hr_pos, hr_le⟩
    dsimp only [χ, Ψ]
    simp only [hr_le, ↓reduceIte]
    have h1 : r ^ (-s) * (r ^ s * F r) = F r := by
      rw [← mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have h2 : r ^ (-s) * (C₁ * r ^ (s - 3)) = C₁ * r ^ (-3 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hr_pos]
      congr 2; ring
    rw [mul_sub, h1, h2]
    ring
  · intro n y h hh hdist j
    have hpack := pair_sum_subset_packing_bound hs hM hF_near hF_far
      (Finset.univ.erase j) y (y j) hh
      (fun k hk ↦ hdist k j (Finset.mem_erase.mp hk).1)
      (fun k₁ _ k₂ _ hne ↦ hdist k₁ k₂ hne)
    rwa [hΨ_eq h hh] at hpack
  · intro n y h hh hdist j ⟨k₀, hk₀_ne, hk₀_eq⟩
    have hpack := pair_sum_subset_packing_bound hs hM hF_near hF_far
      ((Finset.univ.erase j).erase k₀) y (y j) hh
      (fun k hk ↦ hdist k j (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1)
      (fun k₁ _ k₂ _ hne ↦ hdist k₁ k₂ hne)
    rw [hΨ_eq h hh] at hpack
    have hsplit : ∑ k ∈ Finset.univ.erase j, F ‖y k - y j‖ =
        F ‖y k₀ - y j‖ + ∑ k ∈ (Finset.univ.erase j).erase k₀, F ‖y k - y j‖ :=
      (Finset.add_sum_erase (Finset.univ.erase j) (fun k ↦ F ‖y k - y j‖)
        (Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩)).symm
    rw [hsplit, hk₀_eq]
    change F h + Ψ h ≤ _
    linarith

/-- Lower-bound functions `Ψ` and `χ` specialized to a Morrey pair potential. -/
theorem exists_psi_chi_bounds {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ Ψ χ : ℝ → ℝ,
      (∀ h, χ h = Φ h + Ψ h) ∧
      StrictMonoOn Ψ (Ioi 0) ∧
      Tendsto χ (𝓝[>] 0) atTop ∧
      (∀ {n : ℕ} (y : Fin n → Space3) {h : ℝ}, 0 < h →
        (∀ i k, i ≠ k → h ≤ ‖y i - y k‖) →
        ∀ j : Fin n, Ψ h ≤ ∑ k ∈ Finset.univ.erase j, Φ ‖y k - y j‖) ∧
      (∀ {n : ℕ} (y : Fin n → Space3) {h : ℝ}, 0 < h →
        (∀ i k, i ≠ k → h ≤ ‖y i - y k‖) →
        ∀ {j : Fin n}, (∃ k₀ ≠ j, ‖y k₀ - y j‖ = h) →
        χ h ≤ ∑ k ∈ Finset.univ.erase j, Φ ‖y k - y j‖) := by
  obtain ⟨hs, _, hderiv, _, hzero, hinf, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  have hcont : ContinuousOn Φ (Ioi 0) :=
    fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt
  obtain ⟨Ψ, χ, hχ, hmono, _, htop, ha, hb⟩ :=
    pair_sum_lower_bound_of_asymptotics hs hcont hzero hinf
  exact ⟨Ψ, χ, hχ, hmono, htop, ha, hb⟩

/-! ### 3. Uniform Pair-Sum Lower Bounds and Arbitrary-Mask Counterexample -/

/-- Repaired uniform lower bound for all-ones interaction sums. -/
theorem pair_sum_lower_bound_all_ones {F : ℝ → ℝ} {s : ℝ} (hs : 3 < s)
    (hF_cont : ContinuousOn F (Ioi 0))
    (hF_zero : Tendsto (fun r ↦ r ^ s * F r) (𝓝[>] 0) atTop)
    (hF_inf : Tendsto (fun r ↦ r ^ s * F r) atTop (𝓝 0)) :
    ∃ L ≥ 0, ∀ (n : ℕ) (y : Fin n → Space3), Function.Injective y →
      -(n : ℝ) * L ≤ ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖ := by
  obtain ⟨Ψ, χ, _, hΨ_mono, hΨ_neg, hχ_top, ha, hb⟩ :=
    pair_sum_lower_bound_of_asymptotics hs hF_cont hF_zero hF_inf
  obtain ⟨h₀, hh₀, hh₀_sub⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp
    (hχ_top (eventually_ge_atTop 0))
  let L : ℝ := -Ψ h₀
  have hL : 0 ≤ L := by linarith [hΨ_neg h₀ hh₀]
  refine ⟨L, hL, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    rcases le_or_gt n 1 with hn1 | hn2
    · have hzero : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
        exfalso
        have hne : k ≠ i := (Finset.mem_erase.mp hk).1
        omega
      rw [hzero]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · let pairs : Finset (Fin n × Fin n) := Finset.univ.offDiag
      have hp_ne : pairs.Nonempty := by
        refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
        simp [pairs, Finset.mem_offDiag]
      let dists : Finset ℝ := pairs.image (fun p : Fin n × Fin n ↦ ‖y p.1 - y p.2‖)
      have hd_ne : dists.Nonempty := hp_ne.image _
      let h : ℝ := dists.min' hd_ne
      obtain ⟨⟨j₀, k₀⟩, hjk_mem, hjk_eq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hd_ne)
      have hjk_eq' : ‖y j₀ - y k₀‖ = h := hjk_eq
      have hj₀k₀ : j₀ ≠ k₀ := (Finset.mem_offDiag.mp hjk_mem).2.2
      have hh : 0 < h := by
        rw [← hjk_eq', norm_pos_iff, sub_ne_zero]
        exact fun heq ↦ hj₀k₀ (hy heq)
      have hdist_min : ∀ i k : Fin n, i ≠ k → h ≤ ‖y i - y k‖ := fun i k hik ↦
        Finset.min'_le dists _ (Finset.mem_image.mpr ⟨(i, k), by
          simp [pairs, Finset.mem_offDiag, hik], rfl⟩)
      rcases le_or_gt h₀ h with h_ge | h_lt
      · have hΨ_le : -L ≤ Ψ h := by
          have := hΨ_mono.monotoneOn hh₀ hh h_ge
          linarith
        have hrow : ∀ i : Fin n, -L ≤ ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖ := fun i ↦ by
          have h1 := ha y hh hdist_min i
          have heq : ∑ k ∈ Finset.univ.erase i, F ‖y k - y i‖ =
              ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖ :=
            Finset.sum_congr rfl fun k _ ↦ by rw [norm_sub_rev]
          linarith
        calc
          -(n : ℝ) * L = ∑ _i : Fin n, (-L) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖ :=
            Finset.sum_le_sum fun i _ ↦ hrow i
      · have hk₀_eq : ‖y k₀ - y j₀‖ = h := by rw [norm_sub_rev, hjk_eq']
        have hχ_ge : 0 ≤ χ h := hh₀_sub ⟨hh, h_lt.le⟩
        have hrow_j₀ : 0 ≤ ∑ k ∈ Finset.univ.erase j₀, F ‖y k - y j₀‖ :=
          hχ_ge.trans (hb y hh hdist_min ⟨k₀, hj₀k₀.symm, hk₀_eq⟩)
        let S := Finset.univ.erase j₀
        have hS_card : S.card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        let e0 : S ≃ Fin (n - 1) := (Finset.equivFin S).trans (finCongr hS_card)
        let e1 : Fin (n - 1) ≃ S := e0.symm
        let y' : Fin (n - 1) → Space3 := fun a ↦ y (e1 a).1
        have hy' : Function.Injective y' := fun a b hab ↦
          e1.injective (Subtype.ext (hy hab))
        have hIH := ih (n - 1) (by omega) y' hy'
        have hsum_eq : ∑ a : Fin (n - 1), ∑ b ∈ Finset.univ.erase a, F ‖y' a - y' b‖ =
            ∑ i ∈ S, ∑ k ∈ S.erase i, F ‖y i - y k‖ := by
          rw [← Finset.sum_coe_sort S]
          refine Fintype.sum_equiv e1 _ _ fun a ↦ ?_
          refine Finset.sum_bij (fun b _ ↦ (e1 b).1) ?_ ?_ ?_ ?_
          · intro b hb
            rw [Finset.mem_erase] at hb ⊢
            exact ⟨fun heq ↦ hb.1 (e1.injective (Subtype.ext heq)), (e1 b).2⟩
          · intro b₁ _ b₂ _ heq
            exact e1.injective (Subtype.ext heq)
          · intro k hk
            rw [Finset.mem_erase] at hk
            refine ⟨e0 ⟨k, hk.2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · intro heq
              apply hk.1
              have : (e1 (e0 ⟨k, hk.2⟩) : Fin n) = (e1 a : Fin n) :=
                congr_arg Subtype.val (congr_arg e1 heq)
              simpa [e1] using this
            · simp [e1]
          · intro _ _; rfl
        have hsplit : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖ =
            ∑ i ∈ S, ∑ k ∈ S.erase i, F ‖y i - y k‖ +
              2 * ∑ k ∈ S, F ‖y k - y j₀‖ := by
          have hout : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖ =
              (∑ k ∈ S, F ‖y j₀ - y k‖) + ∑ i ∈ S, ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖ :=
            (Finset.add_sum_erase Finset.univ
              (fun i ↦ ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖) (Finset.mem_univ j₀)).symm
          have hin : ∀ i ∈ S, ∑ k ∈ Finset.univ.erase i, F ‖y i - y k‖ =
              F ‖y i - y j₀‖ + ∑ k ∈ S.erase i, F ‖y i - y k‖ := fun i hi ↦ by
            have hj₀_mem : j₀ ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ _⟩
            have h := (Finset.add_sum_erase (Finset.univ.erase i)
              (fun k ↦ F ‖y i - y k‖) hj₀_mem).symm
            have herase : (Finset.univ.erase i).erase j₀ = S.erase i := by
              ext k; simp only [S, Finset.mem_erase, and_left_comm]
            rwa [herase] at h
          rw [hout, Finset.sum_congr rfl hin, Finset.sum_add_distrib]
          have hrev1 : ∑ k ∈ S, F ‖y j₀ - y k‖ = ∑ k ∈ S, F ‖y k - y j₀‖ :=
            Finset.sum_congr rfl fun k _ ↦ by rw [norm_sub_rev]
          rw [hrev1]
          ring
        have hcast : -((n : ℝ) * L) ≤ -(((n - 1 : ℕ) : ℝ) * L) := by
          have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          nlinarith
        rw [hsplit]
        linarith [hIH, hsum_eq, hrow_j₀, hcast]

/-- Repaired uniform lower bound for subset-indicator masks `i ∈ S ∧ k ∈ S`. -/
theorem pair_sum_lower_bound_subset {F : ℝ → ℝ} {s : ℝ} (hs : 3 < s)
    (hF_cont : ContinuousOn F (Ioi 0))
    (hF_zero : Tendsto (fun r ↦ r ^ s * F r) (𝓝[>] 0) atTop)
    (hF_inf : Tendsto (fun r ↦ r ^ s * F r) atTop (𝓝 0)) :
    ∃ L ≥ 0, ∀ (n : ℕ) (y : Fin n → Space3) (S : Finset (Fin n)), Function.Injective y →
      -(n : ℝ) * L ≤ ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
        (if i ∈ S ∧ k ∈ S then F ‖y i - y k‖ else 0) := by
  obtain ⟨L, hL, hbound⟩ := pair_sum_lower_bound_all_ones hs hF_cont hF_zero hF_inf
  refine ⟨L, hL, fun n y S hy ↦ ?_⟩
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  let yS : Fin S.card → Space3 := fun a ↦ y (e a).1
  have hyS : Function.Injective yS := fun a b hab ↦ e.injective (Subtype.ext (hy hab))
  have hS := hbound S.card yS hyS
  have hsum_eq : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
      (if i ∈ S ∧ k ∈ S then F ‖y i - y k‖ else 0) =
      ∑ a : Fin S.card, ∑ b ∈ Finset.univ.erase a, F ‖yS a - yS b‖ := by
    have h1 : ∀ i : Fin n, ∑ k ∈ Finset.univ.erase i,
        (if i ∈ S ∧ k ∈ S then F ‖y i - y k‖ else 0) =
        if i ∈ S then ∑ k ∈ S.erase i, F ‖y i - y k‖ else 0 := fun i ↦ by
      split_ifs with hi
      · simp only [hi, true_and]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      · simp [hi]
    simp_rw [h1, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ S) = S := by ext i; simp
    rw [hfilt, ← Finset.sum_coe_sort S]
    symm
    refine Fintype.sum_equiv e _ _ fun a ↦ ?_
    refine Finset.sum_bij (fun b _ ↦ (e b).1) ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_erase] at hb ⊢
      exact ⟨fun heq ↦ hb.1 (e.injective (Subtype.ext heq)), (e b).2⟩
    · intro b₁ _ b₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro k hk
      rw [Finset.mem_erase] at hk
      refine ⟨e.symm ⟨k, hk.2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro heq
        apply hk.1
        have : (e (e.symm ⟨k, hk.2⟩) : Fin n) = (e a : Fin n) :=
          congr_arg Subtype.val (congr_arg e heq)
        simpa using this
      · simp
    · intro _ _; rfl
  have hcard : (S.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  rw [hsum_eq]
  nlinarith

/-- Uniform nonnegativity lower bound for arbitrary masks when `F ≥ 0` on `(0, ∞)`. -/
theorem pair_sum_lower_bound_of_nonneg {F : ℝ → ℝ} (hF : ∀ r > 0, 0 ≤ F r)
    {n : ℕ} (y : Fin n → Space3) (hy : Function.Injective y) (α : Fin n → Fin n → Bool) :
    0 ≤ ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, (if α i k then F ‖y i - y k‖ else 0) := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k hk ↦ ?_
  split_ifs
  · have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    have hpos : 0 < ‖y i - y k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne (hy h).symm)
    exact hF _ hpos
  · exact le_rfl

/-- Uniform lower bound for a Morrey pair potential over distinct particle configurations. -/
theorem morrey_pair_sum_lower_bound {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ (n : ℕ) (y : Fin n → Space3), Function.Injective y →
      -(n : ℝ) * L ≤ ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, Φ ‖y i - y k‖ := by
  obtain ⟨hs, _, hderiv, _, hzero, hinf, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  have hcont : ContinuousOn Φ (Ioi 0) :=
    fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt
  exact pair_sum_lower_bound_all_ones hs hcont hzero hinf

/-- Rescaled uniform lower bound for `Φ (‖x i - x k‖ / ε)` with `ε > 0`. -/
theorem morrey_pair_sum_lower_bound_rescaled {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ (n : ℕ) (x : Fin n → Space3), Function.Injective x →
      -(n : ℝ) * L ≤ ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, Φ (‖x i - x k‖ / ε) := by
  obtain ⟨L, hL, hbound⟩ := morrey_pair_sum_lower_bound hΦ
  refine ⟨L, hL, fun {ε} hε n x hx ↦ ?_⟩
  let y : Fin n → Space3 := fun i ↦ ε⁻¹ • x i
  have hy : Function.Injective y := fun i j hij ↦
    hx (smul_right_injective Space3 (inv_ne_zero hε.ne') hij)
  have hnorm : ∀ i k : Fin n, ‖y i - y k‖ = ‖x i - x k‖ / ε := fun i k ↦ by
    dsimp [y]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
  simpa only [hnorm] using hbound n y hy

/-- Explicit counterexample showing that the Lennard-Jones-type potential violates the masked
lower-bound inequality when arbitrary symmetric `{0, 1}` interaction masks are allowed. -/
theorem lennardJones_pair_sum_alpha_counterexample :
    ∀ L : ℝ, 0 ≤ L → ∃ (n : ℕ) (y : Fin n → Space3) (α : Fin n → Fin n → Bool),
      Function.Injective y ∧ (∀ i k, α i k = α k i) ∧
      ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
        (if α i k then (‖y i - y k‖ ^ (-6 : ℝ) - 2 * ‖y i - y k‖ ^ (-4 : ℝ)) else 0) <
        -(n : ℝ) * L := by
  intro L hL
  let m : ℕ := Nat.floor (2 * L) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : 2 * L < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one (2 * L)
  let e₁ : Space3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₁_zero : e₁ 0 = 1 := by simp [e₁]
  let coeff : Fin (m + m) → ℝ := fun i ↦
    if i.val < m then (i.val : ℝ) / (100 * (m : ℝ))
    else 1 + ((i.val - m : ℕ) : ℝ) / (100 * (m : ℝ))
  let y : Fin (m + m) → Space3 := fun i ↦ coeff i • e₁
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hy_inj : Function.Injective y := by
    intro i j hij
    have hc : coeff i = coeff j := by
      have h0 := congr_arg (fun v : Space3 ↦ v 0) hij
      simpa [y, he₁_zero] using h0
    dsimp [coeff] at hc
    split_ifs at hc with hi hj hj
    · have hval : (i.val : ℝ) = (j.val : ℝ) := by
        have h100 : (0 : ℝ) < 100 * (m : ℝ) := by positivity
        exact (div_left_inj₀ h100.ne').mp hc
      exact Fin.ext (by exact_mod_cast hval)
    · have hi_lt : (i.val : ℝ) / (100 * (m : ℝ)) < 1 := by
        have : (i.val : ℝ) < (m : ℝ) := by exact_mod_cast hi
        rw [div_lt_one (by positivity)]
        linarith
      have hj_ge : (1 : ℝ) ≤ 1 + ((j.val - m : ℕ) : ℝ) / (100 * (m : ℝ)) := by
        have : (0 : ℝ) ≤ ((j.val - m : ℕ) : ℝ) / (100 * (m : ℝ)) := by positivity
        linarith
      linarith
    · have hj_lt : (j.val : ℝ) / (100 * (m : ℝ)) < 1 := by
        have : (j.val : ℝ) < (m : ℝ) := by exact_mod_cast hj
        rw [div_lt_one (by positivity)]
        linarith
      have hi_ge : (1 : ℝ) ≤ 1 + ((i.val - m : ℕ) : ℝ) / (100 * (m : ℝ)) := by
        have : (0 : ℝ) ≤ ((i.val - m : ℕ) : ℝ) / (100 * (m : ℝ)) := by positivity
        linarith
      linarith
    · have hval : ((i.val - m : ℕ) : ℝ) = ((j.val - m : ℕ) : ℝ) := by
        have h100 : (0 : ℝ) < 100 * (m : ℝ) := by positivity
        exact (div_left_inj₀ h100.ne').mp (by linarith)
      have hsub : i.val - m = j.val - m := by exact_mod_cast hval
      have hi_ge : m ≤ i.val := not_lt.mp hi
      have hj_ge : m ≤ j.val := not_lt.mp hj
      exact Fin.ext (by omega)
  let α : Fin (m + m) → Fin (m + m) → Bool :=
    fun i k ↦ decide ((i.val < m ∧ m ≤ k.val) ∨ (m ≤ i.val ∧ k.val < m))
  have hα_symm : ∀ i k, α i k = α k i := fun i k ↦ by
    dsimp [α]
    rw [decide_eq_decide]
    tauto
  have hΦ_cross : ∀ i k : Fin (m + m), α i k = true →
      ‖y i - y k‖ ^ (-6 : ℝ) - 2 * ‖y i - y k‖ ^ (-4 : ℝ) ≤ -(1 / 2 : ℝ) := by
    intro i k hα
    have hbounds : 0.99 ≤ ‖y i - y k‖ ∧ ‖y i - y k‖ ≤ 1.01 := by
      have hnorm : ‖y i - y k‖ = |coeff i - coeff k| := by
        dsimp [y]
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
      have hcase : (i.val < m ∧ m ≤ k.val) ∨ (m ≤ i.val ∧ k.val < m) := by
        simpa [α] using hα
      have hsub_bound : ∀ {a b : Fin (m + m)}, a.val < m → m ≤ b.val →
          0.99 ≤ |coeff a - coeff b| ∧ |coeff a - coeff b| ≤ 1.01 := fun {a b} ha hb ↦ by
        have ha_nn : 0 ≤ (a.val : ℝ) / (100 * (m : ℝ)) := by positivity
        have ha_lt : (a.val : ℝ) / (100 * (m : ℝ)) ≤ 0.01 := by
          have : (a.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha.le
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hb_nn : 0 ≤ ((b.val - m : ℕ) : ℝ) / (100 * (m : ℝ)) := by positivity
        have hb_lt : ((b.val - m : ℕ) : ℝ) / (100 * (m : ℝ)) ≤ 0.01 := by
          have hb_sub : b.val - m < m := by omega
          have : ((b.val - m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hb_sub.le
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hca : coeff a = (a.val : ℝ) / (100 * (m : ℝ)) := by
          simp only [coeff, ha, ↓reduceIte]
        have hcb : coeff b = 1 + ((b.val - m : ℕ) : ℝ) / (100 * (m : ℝ)) := by
          simp only [coeff, not_lt.mpr hb, ↓reduceIte]
        have hneg : coeff a - coeff b < 0 := by rw [hca, hcb]; linarith
        rw [abs_of_neg hneg, hca, hcb]
        constructor <;> linarith
      rw [hnorm]
      rcases hcase with ⟨hi, hk⟩ | ⟨hi, hk⟩
      · exact hsub_bound hi hk
      · rw [abs_sub_comm]
        exact hsub_bound hk hi
    have hr_pos : 0 < ‖y i - y k‖ := by linarith [hbounds.1]
    have h6 : ‖y i - y k‖ ^ (-6 : ℝ) ≤ (0.99 : ℝ) ^ (-6 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hbounds.1 (by norm_num)
    have h4 : (1.01 : ℝ) ^ (-4 : ℝ) ≤ ‖y i - y k‖ ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr_pos hbounds.2 (by norm_num)
    have hnum6 : (0.99 : ℝ) ^ (-6 : ℝ) = ((0.99 : ℝ) ^ (6 : ℕ))⁻¹ := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    have hnum4 : (1.01 : ℝ) ^ (-4 : ℝ) = ((1.01 : ℝ) ^ (4 : ℕ))⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    rw [hnum6] at h6
    rw [hnum4] at h4
    norm_num at h6 h4 ⊢
    linarith
  have hsum_le : ∑ i : Fin (m + m), ∑ k ∈ Finset.univ.erase i,
      (if α i k then (‖y i - y k‖ ^ (-6 : ℝ) - 2 * ‖y i - y k‖ ^ (-4 : ℝ)) else 0) ≤
      -(m : ℝ) ^ 2 := by
    have h1 : ∑ i : Fin (m + m), ∑ k ∈ Finset.univ.erase i,
        (if α i k then (‖y i - y k‖ ^ (-6 : ℝ) - 2 * ‖y i - y k‖ ^ (-4 : ℝ)) else 0) ≤
        ∑ i : Fin (m + m), ∑ k ∈ Finset.univ.erase i,
          (if α i k then -(1 / 2 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs with hα
      · exact hΦ_cross i k hα
      · exact le_rfl
    have hdiag : ∀ i : Fin (m + m), α i i = false := fun i ↦ by
      dsimp [α]; rw [decide_eq_false_iff_not]; omega
    have h2 : ∑ i : Fin (m + m), ∑ k ∈ Finset.univ.erase i,
        (if α i k then -(1 / 2 : ℝ) else 0) =
        ∑ i : Fin (m + m), ∑ k : Fin (m + m), (if α i k then -(1 / 2 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + m)))
        (fun k ↦ if α i k then -(1 / 2 : ℝ) else 0) (Finset.mem_univ i)
      simp only [hdiag i, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      exact h
    have h3 : ∑ i : Fin (m + m), ∑ k : Fin (m + m), (if α i k then -(1 / 2 : ℝ) else 0) =
        -(m : ℝ) ^ 2 := by
      rw [Fin.sum_univ_add]
      simp_rw [Fin.sum_univ_add]
      have hcc : ∀ i j : Fin m, α (Fin.castAdd m i) (Fin.castAdd m j) = false := fun i j ↦ by
        simp only [α, decide_eq_false_iff_not, Fin.val_castAdd]
        have := i.isLt; have := j.isLt; omega
      have hcn : ∀ i j : Fin m, α (Fin.castAdd m i) (j.addNat m) = true := fun i j ↦ by
        simp only [α, decide_eq_true_eq, Fin.val_castAdd, Fin.val_addNat]
        have := i.isLt; omega
      have hnc : ∀ i j : Fin m, α (i.addNat m) (Fin.castAdd m j) = true := fun i j ↦ by
        simp only [α, decide_eq_true_eq, Fin.val_castAdd, Fin.val_addNat]
        have := j.isLt; omega
      have hnn : ∀ i j : Fin m, α (i.addNat m) (j.addNat m) = false := fun i j ↦ by
        simp only [α, decide_eq_false_iff_not, Fin.val_addNat]
        omega
      simp [hcc, hcn, hnc, hnn]
      ring
    linarith [h1, h2, h3]
  refine ⟨m + m, y, α, hy_inj, hα_symm, ?_⟩
  have hlt : -(m : ℝ) ^ 2 < -((m + m : ℕ) : ℝ) * L := by
    push_cast
    nlinarith
  exact hsum_le.trans_lt hlt

/-- The Lennard-Jones-type potential satisfies `HasMorreyPairPotential` yet refutes the
unrestricted symmetric-mask lower-bound statement. -/
theorem not_forall_alpha_pair_sum_lower_bound :
    ∃ (Φ Φ' : ℝ → ℝ) (s δ : ℝ), HasMorreyPairPotential Φ Φ' s δ ∧
      ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (y : Fin n → Space3) (α : Fin n → Fin n → Bool),
        Function.Injective y → (∀ i k, α i k = α k i) →
        -(n : ℝ) * L ≤ ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
          (if α i k then Φ ‖y i - y k‖ else 0) := by
  refine ⟨fun r ↦ r ^ (-6 : ℝ) - 2 * r ^ (-4 : ℝ),
    fun r ↦ -6 * r ^ (-7 : ℝ) + 8 * r ^ (-5 : ℝ), 7 / 2, 6,
    hasMorreyPairPotential_lennardJones_witness.1, ?_⟩
  rintro ⟨L, hL, hbound⟩
  obtain ⟨n, y, α, hy, hα, hlt⟩ := lennardJones_pair_sum_alpha_counterexample L hL
  exact hlt.not_ge (hbound n y α hy hα)

/-! ### 4. Weighted-Force Bound -/

/-- Weighted-force sum controlled by the pair potential plus a uniform constant. -/
theorem weightedForce_sum_le_potential {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L₁ ≥ 0, ∀ (N : ℕ) [NeZero N] (y : Fin N → Space3), Function.Injective y →
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ‖y i - y k‖ * |Φ' ‖y i - y k‖| ≤
        (δ + 1) * (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Φ ‖y i - y k‖ + L₁ := by
  obtain ⟨hs, _, hderiv, hΦ'_cont, hΦ_zero, hΦ_inf, hΦ'_inf, hbdd, hlimsup⟩ :=
    (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  let Φ₁ : ℝ → ℝ := fun r ↦ (δ + 1) * Φ r - r * |Φ' r|
  have hΦ_cont : ContinuousOn Φ (Ioi 0) :=
    fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt
  have hΦ₁_cont : ContinuousOn Φ₁ (Ioi 0) :=
    (continuousOn_const.mul hΦ_cont).sub (continuousOn_id.mul hΦ'_cont.abs)
  have hΦ₁_zero : Tendsto (fun r ↦ r ^ s * Φ₁ r) (𝓝[>] 0) atTop := by
    have hev_ratio : ∀ᶠ r in 𝓝[>] 0, |r * Φ' r| / Φ r < δ + 1 / 2 :=
      eventually_lt_of_limsup_lt (by rw [hlimsup]; linarith) hbdd
    have hev_pos : ∀ᶠ r in 𝓝[>] 0, 1 ≤ r ^ s * Φ r := hΦ_zero (eventually_ge_atTop 1)
    have hev_lb : ∀ᶠ r in 𝓝[>] 0, (1 / 2 : ℝ) * (r ^ s * Φ r) ≤ r ^ s * Φ₁ r := by
      filter_upwards [hev_ratio, hev_pos, self_mem_nhdsWithin] with r hr_rat hr_one hr_pos
      change 0 < r at hr_pos
      have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr_pos s
      have hΦpos : 0 < Φ r := (mul_pos_iff_of_pos_left hrs).mp (zero_lt_one.trans_le hr_one)
      have hlt : |r * Φ' r| < (δ + 1 / 2) * Φ r := (div_lt_iff₀ hΦpos).mp hr_rat
      have hmul : r * |Φ' r| = |r * Φ' r| := by rw [abs_mul, abs_of_pos hr_pos]
      have hΦ₁_gt : (1 / 2 : ℝ) * Φ r ≤ Φ₁ r := by
        dsimp [Φ₁]; linarith [hlt, hmul]
      nlinarith [mul_le_mul_of_nonneg_left hΦ₁_gt hrs.le]
    exact tendsto_atTop_mono' (𝓝[>] 0) hev_lb
      (hΦ_zero.const_mul_atTop' (by norm_num : (0 : ℝ) < 1 / 2))
  have hΦ₁_inf : Tendsto (fun r ↦ r ^ s * Φ₁ r) atTop (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ ↦ (δ + 1) * (r ^ s * Φ r) - |r ^ (s + 1) * Φ' r|)
        atTop (𝓝 ((δ + 1) * 0 - |0|)) :=
      (hΦ_inf.const_mul (δ + 1)).sub hΦ'_inf.abs
    rw [mul_zero, abs_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpow : r ^ s * r = r ^ (s + 1) := (Real.rpow_add_one hr.ne' s).symm
    have hpos : 0 < r ^ (s + 1) := Real.rpow_pos_of_pos hr (s + 1)
    dsimp [Φ₁]
    rw [mul_sub, mul_left_comm (r ^ s) (δ + 1), ← mul_assoc (r ^ s) r, hpow,
      ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
  obtain ⟨L₁, hL₁, hbound⟩ := pair_sum_lower_bound_all_ones hs hΦ₁_cont hΦ₁_zero hΦ₁_inf
  refine ⟨L₁, hL₁, fun N _ y hy ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum_lb := hbound N y hy
  have hsplit : ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Φ₁ ‖y i - y k‖ =
      (δ + 1) * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Φ ‖y i - y k‖ -
        ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ‖y i - y k‖ * |Φ' ‖y i - y k‖| := by
    simp_rw [Φ₁, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit] at hsum_lb
  have hmul_inv := mul_le_mul_of_nonneg_left
    (show ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ‖y i - y k‖ * |Φ' ‖y i - y k‖| ≤
        (δ + 1) * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Φ ‖y i - y k‖ + (N : ℝ) * L₁ by
      linarith) (inv_nonneg.mpr hN_pos.le)
  have hinv_N : (N : ℝ)⁻¹ * ((N : ℝ) * L₁) = L₁ := by field_simp [hN_pos.ne']
  rw [mul_add, ← mul_assoc (N : ℝ)⁻¹ (δ + 1), mul_comm (N : ℝ)⁻¹ (δ + 1), hinv_N] at hmul_inv
  exact hmul_inv

/-- Rescaled weighted-force bound for `x : Fin N → Space3` at interaction scale `ε > 0`. -/
theorem weightedForce_sum_le_potential_rescaled {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L₁ ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∀ (N : ℕ) [NeZero N] (x : Fin N → Space3),
      Function.Injective x →
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        (‖x i - x k‖ / ε) * |Φ' (‖x i - x k‖ / ε)| ≤
        (δ + 1) * (N : ℝ)⁻¹ *
          ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Φ (‖x i - x k‖ / ε) + L₁ := by
  obtain ⟨L₁, hL₁, hbound⟩ := weightedForce_sum_le_potential hΦ
  refine ⟨L₁, hL₁, fun {ε} hε N _ x hx ↦ ?_⟩
  let y : Fin N → Space3 := fun i ↦ ε⁻¹ • x i
  have hy : Function.Injective y := fun i j hij ↦
    hx (smul_right_injective Space3 (inv_ne_zero hε.ne') hij)
  have hnorm : ∀ i k : Fin N, ‖y i - y k‖ = ‖x i - x k‖ / ε := fun i k ↦ by
    dsimp [y]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
  simpa only [hnorm] using hbound N y hy

/-! ### 5. Uniform Kinetic Energy and Second-Moment Growth Bounds -/

private lemma kineticEnergy_le_of_pair_bound {N : ℕ} {m K ε L : ℝ} {Φ : ℝ → ℝ}
    {x u : Config3 N} (hm : 0 ≤ m) (hK : 0 ≤ K)
    (hpair : -(N : ℝ) * L ≤ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Φ (‖x i - x k‖ / ε)) :
    m * ∑ i : Fin N, ‖u i‖ ^ 2 ≤ 2 * totalEnergy m K ε Φ x u + K * L * (N : ℝ) * m := by
  rw [totalEnergy_def, interactionEnergy_def]
  have hmK : 0 ≤ m * K := mul_nonneg hm hK
  have hmul : -(N : ℝ) * L * (m * K) ≤
      (m * K) * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Φ (‖x i - x k‖ / ε) := by
    nlinarith [mul_le_mul_of_nonneg_left hpair hmK]
  linarith

private lemma positionSecondMoment_le_of_kinetic_bound {N : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {m A : ℝ} {x u : ℝ → Config3 N} (hm : 0 ≤ m)
    (hx : ∀ τ ∈ I, ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (u τ i) τ)
    (hkin : ∀ τ ∈ I, m * ∑ i : Fin N, ‖u τ i‖ ^ 2 ≤ A)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    m * ∑ i : Fin N, ‖x t i‖ ^ 2 ≤
      (Real.sqrt (m * ∑ i : Fin N, ‖x t₀ i‖ ^ 2) + Real.sqrt A * |t - t₀|) ^ 2 := by
  let f : ℝ → ℝ := fun τ ↦ m * ∑ i : Fin N, ‖x τ i‖ ^ 2
  have hf_nn : ∀ τ : ℝ, 0 ≤ f τ := fun τ ↦
    mul_nonneg hm (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA : 0 ≤ A := (mul_nonneg hm (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hkin t₀ ht₀)
  have hf_deriv : ∀ τ ∈ I, HasDerivAt f (2 * m * ∑ i : Fin N, ⟪x τ i, u τ i⟫_ℝ) τ :=
    fun τ hτ ↦ by
      have hs : HasDerivAt f (m * ∑ i : Fin N, 2 * ⟪x τ i, u τ i⟫_ℝ) τ :=
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hx τ hτ i).norm_sq).const_mul m
      have hd : m * ∑ i : Fin N, 2 * ⟪x τ i, u τ i⟫_ℝ =
          2 * m * ∑ i : Fin N, ⟪x τ i, u τ i⟫_ℝ := by
        rw [← Finset.mul_sum]; ring
      exact hd ▸ hs
  have hreg : ∀ η > 0, Real.sqrt (f t + η) ≤ Real.sqrt (f t₀ + η) + Real.sqrt A * |t - t₀| := by
    intro η hη
    let g : ℝ → ℝ := fun τ ↦ Real.sqrt (f τ + η)
    have hg_deriv : ∀ τ ∈ I,
        HasDerivAt g ((2 * m * ∑ i : Fin N, ⟪x τ i, u τ i⟫_ℝ) / (2 * g τ)) τ := by
      intro τ hτ
      have hpos : f τ + η ≠ 0 := by linarith [hf_nn τ]
      exact ((hf_deriv τ hτ).add_const η).sqrt hpos
    have hg_bound : ∀ τ ∈ I,
        ‖(2 * m * ∑ i : Fin N, ⟪x τ i, u τ i⟫_ℝ) / (2 * g τ)‖ ≤ Real.sqrt A := by
      intro τ hτ
      have hg_pos : 0 < g τ := Real.sqrt_pos.mpr (by linarith [hf_nn τ])
      have hcs1 : |∑ i : Fin N, ⟪x τ i, u τ i⟫_ℝ| ≤ ∑ i : Fin N, ‖x τ i‖ * ‖u τ i‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (x τ i) (u τ i))
      have hcs2 : (∑ i : Fin N, ‖x τ i‖ * ‖u τ i‖) ^ 2 ≤
          (∑ i : Fin N, ‖x τ i‖ ^ 2) * (∑ i : Fin N, ‖u τ i‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖x τ i‖) (fun i ↦ ‖u τ i‖)
      have hsq_le : (m * ∑ i : Fin N, ‖x τ i‖ * ‖u τ i‖) ^ 2 ≤ (g τ * Real.sqrt A) ^ 2 := by
        calc
          (m * ∑ i : Fin N, ‖x τ i‖ * ‖u τ i‖) ^ 2
              = m ^ 2 * (∑ i : Fin N, ‖x τ i‖ * ‖u τ i‖) ^ 2 := by ring
          _ ≤ m ^ 2 * ((∑ i : Fin N, ‖x τ i‖ ^ 2) * (∑ i : Fin N, ‖u τ i‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg m)
          _ = f τ * (m * ∑ i : Fin N, ‖u τ i‖ ^ 2) := by dsimp [f]; ring
          _ ≤ (f τ + η) * A := by
            have hf_le : f τ ≤ f τ + η := by linarith
            exact mul_le_mul hf_le (hkin τ hτ)
              (mul_nonneg hm (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by linarith [hf_nn τ])
          _ = (g τ * Real.sqrt A) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith [hf_nn τ]), Real.sq_sqrt hA]
      have habs_cs : |m * ∑ i : Fin N, ⟪x τ i, u τ i⟫_ℝ| ≤ m * ∑ i : Fin N, ‖x τ i‖ * ‖u τ i‖ := by
        rw [abs_mul, abs_of_nonneg hm]
        exact mul_le_mul_of_nonneg_left hcs1 hm
      have habs_sq : |m * ∑ i : Fin N, ⟪x τ i, u τ i⟫_ℝ| ≤ g τ * Real.sqrt A := by
        have hsqrt_le := Real.sqrt_le_sqrt
          ((pow_le_pow_left₀ (abs_nonneg _) habs_cs 2).trans hsq_le)
        rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (mul_nonneg hg_pos.le (Real.sqrt_nonneg A))]
          at hsqrt_le
      have hnorm_eq : ‖(2 * m * ∑ i : Fin N, ⟪x τ i, u τ i⟫_ℝ) / (2 * g τ)‖ =
          |m * ∑ i : Fin N, ⟪x τ i, u τ i⟫_ℝ| / g τ := by
        rw [mul_assoc 2 m _, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
          Real.norm_eq_abs, abs_div, abs_of_pos hg_pos]
      rw [hnorm_eq, div_le_iff₀ hg_pos, mul_comm (Real.sqrt A)]
      exact habs_sq
    have hmvt := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hg_deriv τ hτ).hasDerivWithinAt) hg_bound ht₀ ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    linarith [le_abs_self (g t - g t₀)]
  have hlim_c : ∀ c : ℝ, Tendsto (fun η : ℝ ↦ Real.sqrt (c + η)) (𝓝[>] 0) (𝓝 (Real.sqrt c)) :=
    fun c ↦ by
      have hc : ContinuousAt (fun η : ℝ ↦ Real.sqrt (c + η)) 0 :=
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsqrt_le : Real.sqrt (f t) ≤ Real.sqrt (f t₀) + Real.sqrt A * |t - t₀| :=
    le_of_tendsto_of_tendsto (hlim_c (f t))
      ((hlim_c (f t₀)).add tendsto_const_nhds)
      (eventually_nhdsWithin_of_forall fun η hη ↦ hreg η hη)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (f t)) hsqrt_le 2
  rwa [Real.sq_sqrt (hf_nn t)] at hsq

/-- Uniform kinetic-energy bound controlled by conserved total energy and particle mass. -/
theorem kineticEnergy_le_of_totalEnergy {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {N : ℕ} {I : Set ℝ}, Convex ℝ I →
      ∀ {m K ε : ℝ}, 0 < m → 0 ≤ K → 0 < ε →
      ∀ {x u : ℝ → Config3 N}, IsNewtonFlowSolution I K ε Φ' x u →
      ∀ {t₀ t : ℝ}, t₀ ∈ I → t ∈ I →
        m * ∑ i : Fin N, ‖u t i‖ ^ 2 ≤
          2 * totalEnergy m K ε Φ (x t₀) (u t₀) + K * L * (N : ℝ) * m := by
  obtain ⟨L, hL, hbound⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  refine ⟨L, hL, fun {N I} hI {m K ε} hm hK hε {x u} hsol {t₀ t} ht₀ ht ↦ ?_⟩
  have hderiv : ∀ r > 0, HasDerivAt Φ (Φ' r) r :=
    ((hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ).2.2.1
  have hE_eq := totalEnergy_eq_of_isNewtonFlowSolution (m := m) hI hε hderiv hsol ht ht₀
  have hx_inj : Function.Injective (x t) := fun i j hij ↦ by
    by_contra hne
    exact ((isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol).1 t ht i j hne hij
  have hle := kineticEnergy_le_of_pair_bound (u := u t) hm.le hK (hbound hε _ (x t) hx_inj)
  rwa [hE_eq] at hle

/-- Quadratic-in-time second-moment growth bound for particle positions along a Newtonian flow
solution. -/
theorem positionSecondMoment_le_of_totalEnergy {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {N : ℕ} {I : Set ℝ}, Convex ℝ I →
      ∀ {m K ε : ℝ}, 0 < m → 0 ≤ K → 0 < ε →
      ∀ {x u : ℝ → Config3 N}, IsNewtonFlowSolution I K ε Φ' x u →
      ∀ {t₀ t : ℝ}, t₀ ∈ I → t ∈ I →
        m * ∑ i : Fin N, ‖x t i‖ ^ 2 ≤
          (Real.sqrt (m * ∑ i : Fin N, ‖x t₀ i‖ ^ 2) +
            Real.sqrt (2 * totalEnergy m K ε Φ (x t₀) (u t₀) + K * L * (N : ℝ) * m) *
              |t - t₀|) ^ 2 := by
  obtain ⟨L, hL, hkin_bound⟩ := kineticEnergy_le_of_totalEnergy hΦ
  refine ⟨L, hL, fun {N I} hI {m K ε} hm hK hε {x u} hsol {t₀ t} ht₀ ht ↦ ?_⟩
  exact positionSecondMoment_le_of_kinetic_bound hI hm.le
    ((isNewtonFlowSolution_iff I K ε Φ' x u).mp hsol).2.1
    (fun τ hτ ↦ hkin_bound hI hm hK hε hsol ht₀ hτ) ht₀ ht

end Papers.arxiv_2608_10612
