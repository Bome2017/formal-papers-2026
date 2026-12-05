module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi,
"From torpid to rapid mixing: group averaging for a weakly interacting Ising star",
arXiv:2609.15023v1, https://arxiv.org/abs/2609.15023v1.
Original paper copyright (c) 2026 Michael C. H. Choi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2609.15023/README.md.
-/

public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import Papers.arxiv_2609_15023.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Upper Bound on the Original Spectral Gap (Slow Mixing) for the Ising Star

Interpolated relative-spin partition function $\Xi_\beta(a)$, stationary cut flow across the
centre-spin half-space $D = \{x : x_0 = +1\}$, conditional single-spin magnetization bounds,
log-partition differentiation, and the exponentially small spectral-gap upper bound for the
original lazified single-site Metropolis dynamics $P_\beta$ (`arXiv:2609.15023v1`).

## Main declarations

- **Interpolated relative-spin partition function**: `isingStarInterpPartition`,
  `isingStarInterpPartition_def`, `isingStarInterpPartition_pos`, `isingStarInterpPartition_one`,
  `isingStarInterpPartition_zero`, `isingStarInterpPartition_eq_sum_cosh`,
  `isingStarInterpPartition_zero_le`.
- **Centre-spin cut flow and ratio bound**: `isingStarPosCentreSet`, `isingStarPosCentreSet_def`,
  `mem_isingStarPosCentreSet_iff`, `instDecidablePredMemIsingStarPosCentreSet`,
  `isingStarCentreCutFlow`, `isingStarCentreCutFlow_def`,
  `l2Var_indicator_isingStarPosCentreSet`, `dirichletEnergy_indicator_isingStarPosCentreSet`,
  `isingStarCentreCutFlow_eq`, `isingStarCentreCutFlow_le`,
  `spectralGap_isingStarMetropolis_le_ratio`.
- **Interpolated distribution, magnetization, and log-partition bound**: `isingStarInterpDist`,
  `isingStarInterpDist_def`, `isingStarInterpDist_pos`, `isingStarInterpDist_nonneg`,
  `sum_isingStarInterpDist_eq_one`, `isProbDist_isingStarInterpDist`,
  `isingStarInterp_expect_spin_ge`, `isingStarInterp_expect_relSum_ge`,
  `hasDerivAt_log_isingStarInterpPartition`, `isingStarInterpPartition_mul_cosh_pow_le`.
- **Slow-mixing spectral gap bound**: `spectralGap_isingStarMetropolis_le`.

## Source correspondence

`torpid-to-rapid_v7.tex`:
- Section 2.2 (`\label{subsec:slow}`, lines 263–368):
  - Definition of $\Xi_\beta(a)$ (lines 272–277): `isingStarInterpPartition`,
    `isingStarInterpPartition_one`.
  - Centre-spin cut $D = \{x : x_0 = +1\}$, stationary flow $\mathcal{F}_\beta(D, D^c)$, and
    `\eqref{eq:gapratio}` (lines 277–291): `isingStarPosCentreSet`, `isingStarCentreCutFlow`,
    `l2Var_indicator_isingStarPosCentreSet`, `dirichletEnergy_indicator_isingStarPosCentreSet`,
    `isingStarCentreCutFlow_eq`, `isingStarCentreCutFlow_le`,
    `spectralGap_isingStarMetropolis_le_ratio`.
  - Spin-reversal symmetry `\eqref{eq:tiltstart}` (lines 293–298):
    `isingStarInterpPartition_eq_sum_cosh`, `isingStarInterpPartition_zero_le`.
  - Tilted expectation $\mathbb{E}_a$, conditional magnetization bound, and log-partition
    derivative bound (lines 299–366): `isingStarInterpDist`, `isingStarInterp_expect_spin_ge`,
    `isingStarInterp_expect_relSum_ge`, `hasDerivAt_log_isingStarInterpPartition`,
    `isingStarInterpPartition_mul_cosh_pow_le`.
  - Proposition 2.2 (`\label{prop:slowgap}`) and `\eqref{eq:slowgapmain}` (lines 105–109,
    267–269): `spectralGap_isingStarMetropolis_le` (proved in the natural generality `0 < d` and
    `isingStarKappa K ≤ 1` without requiring diagonal vanishing $K_{ii} = 0$, hence in particular
    for `3 ≤ d` and `isingStarKappa K < 1`).
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2609_15023

/-! ### 1. Interpolated relative-spin partition function -/

section InterpPartition

variable {d : ℕ} (β a : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)

/-- Interpolated relative-spin partition function
$\Xi_\beta(a) = \sum_{z \in \{-1, +1\}^{d - 1}} e^{\beta [a S(z) + V(z)]}$. -/
noncomputable def isingStarInterpPartition : ℝ :=
  ∑ z : Fin (d - 1) → Bool,
    Real.exp (β * (a * isingStarRelSum z + isingStarRelInteraction K z))

theorem isingStarInterpPartition_def :
    isingStarInterpPartition β a K =
      ∑ z : Fin (d - 1) → Bool,
        Real.exp (β * (a * isingStarRelSum z + isingStarRelInteraction K z)) := rfl

/-- The interpolated relative-spin partition function $\Xi_\beta(a)$ is strictly positive. -/
theorem isingStarInterpPartition_pos : 0 < isingStarInterpPartition β a K :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Evaluation at $a = 0$: $\Xi_\beta(0) = \sum_z e^{\beta V(z)}$. -/
theorem isingStarInterpPartition_zero :
    isingStarInterpPartition β 0 K =
      ∑ z : Fin (d - 1) → Bool, Real.exp (β * isingStarRelInteraction K z) := by
  simp [isingStarInterpPartition_def]

/-- Evaluation at $a = 1$: $\Xi_\beta(1) = \mathcal{Z}_\beta / 2$ for `0 < d`. -/
theorem isingStarInterpPartition_one (hd : 0 < d) :
    isingStarInterpPartition β 1 K = isingStarPartition β K / 2 := by
  rw [isingStarInterpPartition_def, isingStarPartition_eq_two_mul_sum hd]
  simp only [one_mul]; ring

/-- Spin-reversal hyperbolic-cosine representation
$\Xi_\beta(a) = \sum_z e^{\beta V(z)} \cosh(\beta a S(z))$. -/
theorem isingStarInterpPartition_eq_sum_cosh :
    isingStarInterpPartition β a K =
      ∑ z : Fin (d - 1) → Bool,
        Real.exp (β * isingStarRelInteraction K z) *
          Real.cosh (β * a * isingStarRelSum z) := by
  let e : (Fin (d - 1) → Bool) ≃ (Fin (d - 1) → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  have hflip : isingStarInterpPartition β a K =
      ∑ z : Fin (d - 1) → Bool,
        Real.exp (β * (-a * isingStarRelSum z + isingStarRelInteraction K z)) := by
    rw [isingStarInterpPartition_def, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [e, isingStarRelSum_flipConfig, isingStarRelInteraction_flipConfig]
  have h2 : 2 * isingStarInterpPartition β a K =
      ∑ z : Fin (d - 1) → Bool,
        2 * (Real.exp (β * isingStarRelInteraction K z) *
          Real.cosh (β * a * isingStarRelSum z)) := by
    calc 2 * isingStarInterpPartition β a K
        = isingStarInterpPartition β a K + isingStarInterpPartition β a K := by ring
      _ = (∑ z : Fin (d - 1) → Bool,
            Real.exp (β * (a * isingStarRelSum z + isingStarRelInteraction K z))) +
            ∑ z : Fin (d - 1) → Bool,
              Real.exp (β * (-a * isingStarRelSum z + isingStarRelInteraction K z)) :=
            congrArg₂ (· + ·) (isingStarInterpPartition_def β a K) hflip
      _ = ∑ z : Fin (d - 1) → Bool,
            (Real.exp (β * (a * isingStarRelSum z + isingStarRelInteraction K z)) +
              Real.exp (β * (-a * isingStarRelSum z + isingStarRelInteraction K z))) :=
            Finset.sum_add_distrib.symm
      _ = ∑ z : Fin (d - 1) → Bool,
            2 * (Real.exp (β * isingStarRelInteraction K z) *
              Real.cosh (β * a * isingStarRelSum z)) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Real.cosh_eq, show β * (a * isingStarRelSum z + isingStarRelInteraction K z) =
                β * isingStarRelInteraction K z + β * a * isingStarRelSum z by ring,
              show β * (-a * isingStarRelSum z + isingStarRelInteraction K z) =
                β * isingStarRelInteraction K z + -(β * a * isingStarRelSum z) by ring,
              Real.exp_add, Real.exp_add]
            ring
  rw [← Finset.mul_sum] at h2
  linarith

/-- Tilt monotonicity at $a = 0$: $\Xi_\beta(0) \le \Xi_\beta(a)$ for all $\beta, a \in \mathbb{R}$.
-/
theorem isingStarInterpPartition_zero_le :
    isingStarInterpPartition β 0 K ≤ isingStarInterpPartition β a K := by
  rw [isingStarInterpPartition_zero, isingStarInterpPartition_eq_sum_cosh]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh _)

end InterpPartition

/-! ### 2. Centre-spin cut flow and partition-ratio spectral gap bound -/

section CentreCutFlow

/-- Positive-centre half-space $D = \{x \in \{-1, +1\}^d : x_0 = +1\}$ (`0 < d`). -/
def isingStarPosCentreSet (d : ℕ) (hd : 0 < d) : Set (Fin d → Bool) :=
  {x | x (isingStarCentre hd) = true}

theorem isingStarPosCentreSet_def (d : ℕ) (hd : 0 < d) :
    isingStarPosCentreSet d hd = {x | x (isingStarCentre hd) = true} := rfl

@[simp, grind =] theorem mem_isingStarPosCentreSet_iff (d : ℕ) (hd : 0 < d) (x : Fin d → Bool) :
    x ∈ isingStarPosCentreSet d hd ↔ x (isingStarCentre hd) = true := Iff.rfl

/-- Decidable membership predicate for `isingStarPosCentreSet`. -/
instance instDecidablePredMemIsingStarPosCentreSet (d : ℕ) (hd : 0 < d) :
    DecidablePred (· ∈ isingStarPosCentreSet d hd) :=
  fun x ↦ decidable_of_iff (x (isingStarCentre hd) = true)
    (mem_isingStarPosCentreSet_iff d hd x).symm

private lemma flipConfig_mem_isingStarPosCentreSet_iff (d : ℕ) (hd : 0 < d)
    (x : Fin d → Bool) :
    flipConfig x ∈ isingStarPosCentreSet d hd ↔ x ∉ isingStarPosCentreSet d hd := by
  simp only [mem_isingStarPosCentreSet_iff, flipConfig_apply]
  cases x (isingStarCentre hd) <;> decide

private lemma sum_indicator_isingStarPosCentreSet {d : ℕ} (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    (∑ x : Fin d → Bool, (isingStarPosCentreSet d hd).indicator (isingStarGibbs β K) x) =
      1 / 2 := by
  let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  have hcompl : (∑ x : Fin d → Bool,
        (isingStarPosCentreSet d hd).indicator (isingStarGibbs β K) x) =
      ∑ x : Fin d → Bool,
        if x ∉ isingStarPosCentreSet d hd then isingStarGibbs β K x else 0 := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Set.indicator_apply,
      flipConfig_mem_isingStarPosCentreSet_iff, isingStarGibbs_flipConfig]
  have hadd : (∑ x : Fin d → Bool,
        (isingStarPosCentreSet d hd).indicator (isingStarGibbs β K) x) +
      (∑ x : Fin d → Bool,
        (isingStarPosCentreSet d hd).indicator (isingStarGibbs β K) x) =
      ∑ x : Fin d → Bool, isingStarGibbs β K x := by
    conv_lhs =>
      arg 2
      rw [hcompl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ isingStarPosCentreSet d hd <;> simp [hx]
  rw [sum_isingStarGibbs_eq_one] at hadd
  linarith

/-- Stationary variance of $\mathbf{1}_D$ under $\pi_\beta$ equals $1 / 4$ (`0 < d`). -/
theorem l2Var_indicator_isingStarPosCentreSet {d : ℕ} (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    l2Var (isingStarGibbs β K) (Set.indicator (isingStarPosCentreSet d hd) 1) = 1 / 4 := by
  rw [l2Var_indicator, sum_indicator_isingStarPosCentreSet hd β K]
  norm_num

/-- Stationary cut flow $\mathcal{F}_\beta(D, D^c) = \sum_{x \in D,\, y \notin D}
\pi_\beta(x)\,P_\beta(x, y)$ across the centre-spin half-space $D$. -/
noncomputable def isingStarCentreCutFlow {d : ℕ} (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : ℝ :=
  ∑ x : Fin d → Bool, ∑ y : Fin d → Bool,
    if x ∈ isingStarPosCentreSet d hd ∧ y ∉ isingStarPosCentreSet d hd then
      isingStarGibbs β K x * isingStarMetropolis β K x y
    else 0

theorem isingStarCentreCutFlow_def {d : ℕ} (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    isingStarCentreCutFlow hd β K =
      ∑ x : Fin d → Bool, ∑ y : Fin d → Bool,
        if x ∈ isingStarPosCentreSet d hd ∧ y ∉ isingStarPosCentreSet d hd then
          isingStarGibbs β K x * isingStarMetropolis β K x y
        else 0 := rfl

/-- The Dirichlet energy of $\mathbf{1}_D$ equals the centre-spin cut flow
$\mathcal{F}_\beta(D, D^c)$ (`0 < d`). -/
theorem dirichletEnergy_indicator_isingStarPosCentreSet {d : ℕ} (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    (isingStarMetropolis β K).dirichletEnergy (isingStarGibbs β K)
        (Set.indicator (isingStarPosCentreSet d hd) 1) =
      isingStarCentreCutFlow hd β K := by
  rw [Matrix.dirichletEnergy_indicator (isStochasticMatrix_isingStarMetropolis hd β K)
    (isReversibleMeasure_isingStarMetropolis β K), isingStarCentreCutFlow_def]

/-- Exact relative-spin formula for the centre-spin cut flow $\mathcal{F}_\beta(D, D^c)$:
$$\mathcal{F}_\beta(D, D^c) = \frac{1}{4d\,\Xi_\beta(1)}
\sum_{z \in \{-1, +1\}^{d - 1}} e^{\beta [S(z) + V(z)]} \min\{1, e^{-2\beta S(z)}\}.$$ -/
theorem isingStarCentreCutFlow_eq {d : ℕ} (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    isingStarCentreCutFlow hd β K =
      (∑ z : Fin (d - 1) → Bool,
        Real.exp (β * (isingStarRelSum z + isingStarRelInteraction K z)) *
          min 1 (Real.exp (-2 * β * isingStarRelSum z))) /
        (4 * (d : ℝ) * isingStarInterpPartition β 1 K) := by
  have hinner : ∀ x : Fin d → Bool,
      (∑ y : Fin d → Bool,
        if x ∈ isingStarPosCentreSet d hd ∧ y ∉ isingStarPosCentreSet d hd then
          isingStarGibbs β K x * isingStarMetropolis β K x y
        else 0) =
      if x ∈ isingStarPosCentreSet d hd then
        isingStarGibbs β K x *
          isingStarMetropolis β K x (isingFlipSite x (isingStarCentre hd))
      else 0 := fun x ↦ by
    by_cases hx : x ∈ isingStarPosCentreSet d hd
    · simp only [hx, true_and, ↓reduceIte]
      have hy₀ : isingFlipSite x (isingStarCentre hd) ∉ isingStarPosCentreSet d hd := by
        rw [mem_isingStarPosCentreSet_iff] at hx ⊢
        rw [isingFlipSite_same, hx]
        decide
      rw [Finset.sum_eq_single (isingFlipSite x (isingStarCentre hd))]
      · simp [hy₀]
      · intro y _ hy_ne
        by_cases hy : y ∈ isingStarPosCentreSet d hd
        · simp [hy]
        · have hyx : y ≠ x := fun h ↦ hy (h ▸ hx)
          have hflip : ∀ k : Fin d, y ≠ isingFlipSite x k := fun k hk ↦ by
            by_cases hk0 : k = isingStarCentre hd
            · exact hy_ne (hk0 ▸ hk)
            · apply hy
              rw [mem_isingStarPosCentreSet_iff, hk, isingFlipSite_ne x (Ne.symm hk0)]
              exact (mem_isingStarPosCentreSet_iff d hd x).mp hx
          simp [hy, isingStarMetropolis_eq_zero_of_ne β K hyx.symm hflip]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [hx]
  rw [isingStarCentreCutFlow_def]
  simp_rw [hinner]
  rw [← Equiv.sum_comp (isingStarCentreRelEquiv hd).symm, Fintype.sum_prod_type, Fintype.sum_bool]
  have hfalse : ∀ z : Fin (d - 1) → Bool,
      (isingStarCentreRelEquiv hd).symm (false, z) ∉ isingStarPosCentreSet d hd := by
    intro z hz
    have h0 := congrArg Prod.fst
      ((isingStarCentreRelEquiv hd).apply_symm_apply (false, z))
    rw [isingStarCentreRelEquiv_apply] at h0
    rw [mem_isingStarPosCentreSet_iff, isingStarCentre_def] at hz
    simp_all
  have htrue : ∀ z : Fin (d - 1) → Bool,
      (isingStarCentreRelEquiv hd).symm (true, z) ∈ isingStarPosCentreSet d hd := by
    intro z
    have h0 := congrArg Prod.fst
      ((isingStarCentreRelEquiv hd).apply_symm_apply (true, z))
    rw [isingStarCentreRelEquiv_apply] at h0
    rw [mem_isingStarPosCentreSet_iff, isingStarCentre_def]
    exact h0
  have hterm : ∀ z : Fin (d - 1) → Bool,
      isingStarGibbs β K ((isingStarCentreRelEquiv hd).symm (true, z)) *
        isingStarMetropolis β K ((isingStarCentreRelEquiv hd).symm (true, z))
          (isingFlipSite ((isingStarCentreRelEquiv hd).symm (true, z)) (isingStarCentre hd)) =
      (Real.exp (β * (isingStarRelSum z + isingStarRelInteraction K z)) *
        min 1 (Real.exp (-2 * β * isingStarRelSum z))) /
        (4 * (d : ℝ) * isingStarInterpPartition β 1 K) := fun z ↦ by
    set x₀ := (isingStarCentreRelEquiv hd).symm (true, z)
    have hrel : isingStarRelSpin x₀ = z := isingStarRelSpin_isingStarCentreRelEquiv_symm hd true z
    rw [isingStarGibbs_def, isingStarMetropolis_flip, isingStarHamiltonian_eq_neg_add_rel hd K x₀,
      isingStarHamiltonian_eq_neg_add_rel hd K (isingFlipSite x₀ (isingStarCentre hd)),
      isingStarRelSpin_isingFlipSite_centre hd x₀, hrel, isingStarRelSum_flipConfig,
      isingStarRelInteraction_flipConfig, isingStarPartition_eq_two_mul_sum hd,
      show ∑ w : Fin (d - 1) → Bool,
          Real.exp (β * (isingStarRelSum w + isingStarRelInteraction K w)) =
        isingStarInterpPartition β 1 K by simp [isingStarInterpPartition_def]]
    rw [show -β * -(isingStarRelSum z + isingStarRelInteraction K z) =
        β * (isingStarRelSum z + isingStarRelInteraction K z) by ring,
      show -β * (-(-isingStarRelSum z + isingStarRelInteraction K z) -
          -(isingStarRelSum z + isingStarRelInteraction K z)) =
        -2 * β * isingStarRelSum z by ring]
    ring
  simp only [htrue, hfalse, ↓reduceIte, hterm, Finset.sum_const_zero, add_zero, ← Finset.sum_div]

/-- Cut-flow upper bound $\mathcal{F}_\beta(D, D^c) \le \Xi_\beta(0) / (4 d\,\Xi_\beta(1))$
for `0 < d`. -/
theorem isingStarCentreCutFlow_le {d : ℕ} (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    isingStarCentreCutFlow hd β K ≤
      isingStarInterpPartition β 0 K / (4 * (d : ℝ) * isingStarInterpPartition β 1 K) := by
  rw [isingStarCentreCutFlow_eq hd β K, isingStarInterpPartition_zero]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hden_pos : 0 < 4 * (d : ℝ) * isingStarInterpPartition β 1 K :=
    mul_pos (mul_pos (by norm_num) hd_pos) (isingStarInterpPartition_pos β 1 K)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ ↦ ?_) hden_pos.le
  have hexp_le (u : ℝ) : Real.exp u * min 1 (Real.exp (-2 * u)) ≤ 1 := by
    by_cases hu : 0 ≤ u
    · calc Real.exp u * min 1 (Real.exp (-2 * u))
          ≤ Real.exp u * Real.exp (-2 * u) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
        _ = Real.exp (-u) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    · calc Real.exp u * min 1 (Real.exp (-2 * u))
          ≤ Real.exp u * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
        _ = Real.exp u := mul_one _
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc Real.exp (β * (isingStarRelSum z + isingStarRelInteraction K z)) *
        min 1 (Real.exp (-2 * β * isingStarRelSum z))
      = Real.exp (β * isingStarRelInteraction K z) *
          (Real.exp (β * isingStarRelSum z) * min 1 (Real.exp (-2 * (β * isingStarRelSum z)))) :=
        by rw [show β * (isingStarRelSum z + isingStarRelInteraction K z) =
            β * isingStarRelInteraction K z + β * isingStarRelSum z by ring,
          Real.exp_add, show -2 * β * isingStarRelSum z = -2 * (β * isingStarRelSum z) by ring,
          mul_assoc]
    _ ≤ Real.exp (β * isingStarRelInteraction K z) * 1 :=
        mul_le_mul_of_nonneg_left (hexp_le (β * isingStarRelSum z)) (Real.exp_pos _).le
    _ = Real.exp (β * isingStarRelInteraction K z) := mul_one _

/-- Partition-ratio upper bound on the Metropolis spectral gap (`0 < d`):
$\gamma(P_\beta) \le \Xi_\beta(0) / (d\,\Xi_\beta(1))$. -/
theorem spectralGap_isingStarMetropolis_le_ratio {d : ℕ} (hd : 0 < d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    (isingStarMetropolis β K).spectralGap ≤
      isingStarInterpPartition β 0 K / ((d : ℝ) * isingStarInterpPartition β 1 K) := by
  have hvar := Matrix.spectralGap_mul_l2Var_le_dirichletEnergy
    (isStochasticMatrix_isingStarMetropolis hd β K)
    (isReversibleMeasure_isingStarMetropolis β K)
    (isProbDist_isingStarGibbs β K) (isingStarGibbs_pos β K)
    (Set.indicator (isingStarPosCentreSet d hd) 1)
  rw [l2Var_indicator_isingStarPosCentreSet hd β K,
    dirichletEnergy_indicator_isingStarPosCentreSet hd β K] at hvar
  have hle := hvar.trans (isingStarCentreCutFlow_le hd β K)
  have heq : 4 * (isingStarInterpPartition β 0 K / (4 * (d : ℝ) * isingStarInterpPartition β 1 K)) =
      isingStarInterpPartition β 0 K / ((d : ℝ) * isingStarInterpPartition β 1 K) := by ring
  linarith

end CentreCutFlow

/-! ### 3. Interpolated distribution, magnetization lower bound, and log-partition bound -/

section InterpMagnetization

/-- Interpolated probability distribution on relative spins `Fin (d - 1) → Bool`, assigning mass
$e^{\beta [a S(z) + V(z)]} / \Xi_\beta(a)$. -/
noncomputable def isingStarInterpDist {d : ℕ} (β a : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (z : Fin (d - 1) → Bool) : ℝ :=
  Real.exp (β * (a * isingStarRelSum z + isingStarRelInteraction K z)) /
    isingStarInterpPartition β a K

theorem isingStarInterpDist_def {d : ℕ} (β a : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (z : Fin (d - 1) → Bool) :
    isingStarInterpDist β a K z =
      Real.exp (β * (a * isingStarRelSum z + isingStarRelInteraction K z)) /
        isingStarInterpPartition β a K := rfl

/-- Every probability mass of `isingStarInterpDist β a K` is strictly positive. -/
theorem isingStarInterpDist_pos {d : ℕ} (β a : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (z : Fin (d - 1) → Bool) :
    0 < isingStarInterpDist β a K z :=
  div_pos (Real.exp_pos _) (isingStarInterpPartition_pos β a K)

/-- Every probability mass of `isingStarInterpDist β a K` is nonnegative. -/
theorem isingStarInterpDist_nonneg {d : ℕ} (β a : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (z : Fin (d - 1) → Bool) :
    0 ≤ isingStarInterpDist β a K z := (isingStarInterpDist_pos β a K z).le

/-- The interpolated probabilities `isingStarInterpDist β a K` sum to $1$. -/
theorem sum_isingStarInterpDist_eq_one {d : ℕ} (β a : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    (∑ z : Fin (d - 1) → Bool, isingStarInterpDist β a K z) = 1 := by
  simp only [isingStarInterpDist_def, ← Finset.sum_div, ← isingStarInterpPartition_def]
  exact div_self (isingStarInterpPartition_pos β a K).ne'

/-- `isingStarInterpDist β a K` is a probability distribution on `Fin (d - 1) → Bool`. -/
theorem isProbDist_isingStarInterpDist {d : ℕ} (β a : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) : IsProbDist (isingStarInterpDist β a K) :=
  isProbDist_iff.mpr ⟨isingStarInterpDist_nonneg β a K, sum_isingStarInterpDist_eq_one β a K⟩

private lemma tanh_eq_one_sub_two_div (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq]
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hpos : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  rw [h1, Real.exp_neg]
  field_simp [hexp, hpos]
  ring

private lemma monotone_tanh : Monotone Real.tanh := by
  intro x y hxy
  rw [tanh_eq_one_sub_two_div x, tanh_eq_one_sub_two_div y]
  have hle : Real.exp (2 * x) + 1 ≤ Real.exp (2 * y) + 1 := by
    linarith [Real.exp_le_exp.mpr (by linarith : 2 * x ≤ 2 * y)]
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 < Real.exp (2 * x) + 1) hle
  linarith

private lemma sum_filter_add_isingFlipSite {m : ℕ} (i : Fin m) (F : (Fin m → Bool) → ℝ) :
    (∑ z : Fin m → Bool, F z) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin m → Bool ↦ z i = true),
        (F z + F (isingFlipSite z i)) := by
  let T : Finset (Fin m → Bool) := Finset.univ.filter (fun z : Fin m → Bool ↦ z i = true)
  have hsplit := Finset.sum_add_sum_compl T F
  have hcompl : (∑ z ∈ Tᶜ, F z) = ∑ z ∈ T, F (isingFlipSite z i) := by
    refine (Finset.sum_bij (fun z _ ↦ isingFlipSite z i) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro z hz
      simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [isingFlipSite_same, hz]
      decide
    · intro z₁ _ z₂ _ h
      exact isingFlipSite_injective_config i h
    · intro w hw
      refine ⟨isingFlipSite w i, ?_, isingFlipSite_isingFlipSite w i⟩
      simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [isingFlipSite_same]
      cases hwi : w i <;> simp_all
  rw [← hsplit, hcompl, ← Finset.sum_add_distrib]

/-- Single-spin magnetization lower bound under the interpolated distribution (`0 ≤ β`, symmetric
`K`): $\mathbb{E}_a[Z_i] \ge \tanh(\beta(a - \kappa))$ for every coordinate `i : Fin (d - 1)`. -/
theorem isingStarInterp_expect_spin_ge {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (a : ℝ)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm) (i : Fin (d - 1)) :
    Real.tanh (β * (a - isingStarKappa K)) ≤
      ∑ z : Fin (d - 1) → Bool, isingStarInterpDist β a K z * isingSpin (z i) := by
  let w : (Fin (d - 1) → Bool) → ℝ := fun z ↦
    Real.exp (β * (a * isingStarRelSum z + isingStarRelInteraction K z))
  let T : Finset (Fin (d - 1) → Bool) :=
    Finset.univ.filter (fun z : Fin (d - 1) → Bool ↦ z i = true)
  have hZ : isingStarInterpPartition β a K = ∑ z ∈ T, (w z + w (isingFlipSite z i)) := by
    rw [isingStarInterpPartition_def]
    exact sum_filter_add_isingFlipSite i w
  have hnum : (∑ z : Fin (d - 1) → Bool, w z * isingSpin (z i)) =
      ∑ z ∈ T, (w z - w (isingFlipSite z i)) := by
    rw [sum_filter_add_isingFlipSite i (fun z ↦ w z * isingSpin (z i))]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzi : z i = true := (Finset.mem_filter.mp hz).2
    rw [isingFlipSite_same, hzi, isingSpin_not, isingSpin_true]
    ring
  have hpt : ∀ z ∈ T,
      Real.tanh (β * (a - isingStarKappa K)) * (w z + w (isingFlipSite z i)) ≤
        w z - w (isingFlipSite z i) := fun z hz ↦ by
    have hzi : z i = true := (Finset.mem_filter.mp hz).2
    have hspin : isingSpin (z i) = 1 := by rw [hzi, isingSpin_true]
    set u : ℝ := a + ∑ j ∈ Finset.univ.erase i, K i j * isingSpin (z j)
    set E : ℝ := a * isingStarRelSum z + isingStarRelInteraction K z
    have hdiff : (a * isingStarRelSum (isingFlipSite z i) +
          isingStarRelInteraction K (isingFlipSite z i)) - E = -2 * u := by
      have hS := isingStarRelSum_isingFlipSite_sub z i
      have hV := isingStarRelInteraction_isingFlipSite_sub hK_symm z i
      rw [hspin, mul_one] at hS hV
      dsimp only [E, u]
      linear_combination a * hS + hV
    have hw_eq : w z = Real.exp (β * (E - u)) * Real.exp (β * u) := by
      dsimp only [w, E]
      rw [← Real.exp_add]
      congr 1; ring
    have hwf_eq : w (isingFlipSite z i) = Real.exp (β * (E - u)) * Real.exp (-(β * u)) := by
      dsimp only [w]
      rw [show a * isingStarRelSum (isingFlipSite z i) +
          isingStarRelInteraction K (isingFlipSite z i) = E - 2 * u by linarith,
        ← Real.exp_add]
      congr 1; ring
    have hexp_pos : 0 < Real.exp (β * u) + Real.exp (-(β * u)) := by positivity
    have hpair : w z - w (isingFlipSite z i) =
        Real.tanh (β * u) * (w z + w (isingFlipSite z i)) := by
      rw [hw_eq, hwf_eq, Real.tanh_eq]
      field_simp [hexp_pos.ne']
    have hu_ge : a - isingStarKappa K ≤ u := by
      have habs := (abs_le.mp (abs_sum_erase_mul_isingSpin_le_isingStarKappa K z i)).1
      dsimp only [u]; linarith
    have htanh_le : Real.tanh (β * (a - isingStarKappa K)) ≤ Real.tanh (β * u) :=
      monotone_tanh (mul_le_mul_of_nonneg_left hu_ge hβ)
    have hsum_nn : 0 ≤ w z + w (isingFlipSite z i) :=
      add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    rw [hpair]
    exact mul_le_mul_of_nonneg_right htanh_le hsum_nn
  have htot : Real.tanh (β * (a - isingStarKappa K)) * isingStarInterpPartition β a K ≤
      ∑ z : Fin (d - 1) → Bool, w z * isingSpin (z i) := by
    rw [hZ, hnum, Finset.mul_sum]
    exact Finset.sum_le_sum hpt
  rw [← le_div_iff₀ (isingStarInterpPartition_pos β a K)] at htot
  simpa only [isingStarInterpDist_def, w, div_mul_eq_mul_div, ← Finset.sum_div] using htot

/-- Magnetization lower bound $\mathbb{E}_a[S(Z)] \ge (d - 1) \tanh(\beta(a - \kappa))$
(`0 ≤ β`, symmetric `K`). -/
theorem isingStarInterp_expect_relSum_ge {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (a : ℝ)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm) :
    ((d - 1 : ℕ) : ℝ) * Real.tanh (β * (a - isingStarKappa K)) ≤
      ∑ z : Fin (d - 1) → Bool, isingStarInterpDist β a K z * isingStarRelSum z := by
  simp_rw [isingStarRelSum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (by simp)
    (Finset.sum_le_sum fun i _ ↦ isingStarInterp_expect_spin_ge hβ a hK_symm i)

/-- Derivative of the interpolated log-partition function:
$\frac{d}{da} \log \Xi_\beta(a) = \beta\,\mathbb{E}_a[S(Z)]$. -/
theorem hasDerivAt_log_isingStarInterpPartition {d : ℕ} (β a : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    HasDerivAt (fun t ↦ Real.log (isingStarInterpPartition β t K))
      (β * ∑ z : Fin (d - 1) → Bool, isingStarInterpDist β a K z * isingStarRelSum z) a := by
  have hterm : ∀ z ∈ (Finset.univ : Finset (Fin (d - 1) → Bool)),
      HasDerivAt (fun t ↦ Real.exp (β * (t * isingStarRelSum z + isingStarRelInteraction K z)))
        (Real.exp (β * (a * isingStarRelSum z + isingStarRelInteraction K z)) *
          (β * isingStarRelSum z)) a := fun z _ ↦ by
    have hlin : HasDerivAt (fun t ↦ β * (t * isingStarRelSum z + isingStarRelInteraction K z))
        (β * isingStarRelSum z) a := by
      simpa using (((hasDerivAt_id a).mul_const (isingStarRelSum z)).add_const
        (isingStarRelInteraction K z)).const_mul β
    exact hlin.exp
  have hZ : HasDerivAt (fun t ↦ isingStarInterpPartition β t K)
      (∑ z : Fin (d - 1) → Bool,
        Real.exp (β * (a * isingStarRelSum z + isingStarRelInteraction K z)) *
          (β * isingStarRelSum z)) a := by
    simpa only [isingStarInterpPartition_def] using HasDerivAt.fun_sum hterm
  have hlog := hZ.log (isingStarInterpPartition_pos β a K).ne'
  convert hlog using 1
  simp only [isingStarInterpDist_def, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- Mean-value log-partition growth bound:
$\Xi_\beta(0) \cosh^{d - 1}(\beta(1 - \kappa)) \le \Xi_\beta(1)$
when `0 ≤ β`, `K` is symmetric, and `isingStarKappa K ≤ 1`. -/
theorem isingStarInterpPartition_mul_cosh_pow_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1) :
    isingStarInterpPartition β 0 K *
        (Real.cosh (β * (1 - isingStarKappa K))) ^ (d - 1) ≤
      isingStarInterpPartition β 1 K := by
  set κ : ℝ := isingStarKappa K
  let g : ℝ → ℝ := fun a ↦
    Real.log (isingStarInterpPartition β a K) -
      ((d - 1 : ℕ) : ℝ) * Real.log (Real.cosh (β * (a - κ)))
  let g' : ℝ → ℝ := fun a ↦
    β * (∑ z : Fin (d - 1) → Bool, isingStarInterpDist β a K z * isingStarRelSum z) -
      ((d - 1 : ℕ) : ℝ) * β * Real.tanh (β * (a - κ))
  have hg_deriv : ∀ a : ℝ, HasDerivAt g (g' a) a := fun a ↦ by
    have h1 := hasDerivAt_log_isingStarInterpPartition β a K
    have hlin : HasDerivAt (fun t ↦ β * (t - κ)) β a := by
      simpa using ((hasDerivAt_id a).sub_const κ).const_mul β
    have h2 : HasDerivAt (fun t ↦ ((d - 1 : ℕ) : ℝ) * Real.log (Real.cosh (β * (t - κ))))
        (((d - 1 : ℕ) : ℝ) * β * Real.tanh (β * (a - κ))) a := by
      have hlog := (hlin.cosh.log (Real.cosh_pos _).ne').const_mul ((d - 1 : ℕ) : ℝ)
      convert hlog using 1
      rw [Real.tanh_eq_sinh_div_cosh]
      ring
    exact h1.sub h2
  have hg_nonneg : ∀ a : ℝ, 0 ≤ g' a := fun a ↦ by
    dsimp only [g']
    have hmag := mul_le_mul_of_nonneg_left (isingStarInterp_expect_relSum_ge hβ a hK_symm) hβ
    linarith
  have hg_mono : Monotone g := monotone_of_hasDerivAt_nonneg hg_deriv hg_nonneg
  have hle_log : g κ ≤ g 1 := hg_mono hκ
  have hκ_zero : ((d - 1 : ℕ) : ℝ) * Real.log (Real.cosh (β * (κ - κ))) = 0 := by
    simp
  have hlog_div : ((d - 1 : ℕ) : ℝ) * Real.log (Real.cosh (β * (1 - κ))) ≤
      Real.log (isingStarInterpPartition β 1 K / isingStarInterpPartition β κ K) := by
    dsimp only [g] at hle_log
    rw [hκ_zero, sub_zero] at hle_log
    rw [Real.log_div (isingStarInterpPartition_pos β 1 K).ne'
      (isingStarInterpPartition_pos β κ K).ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_div
  have hcosh_pow_pos : 0 < (Real.cosh (β * (1 - κ))) ^ (d - 1) := pow_pos (Real.cosh_pos _) _
  rw [← Real.log_pow, Real.exp_log hcosh_pow_pos,
    Real.exp_log (div_pos (isingStarInterpPartition_pos β 1 K)
      (isingStarInterpPartition_pos β κ K)),
    le_div_iff₀ (isingStarInterpPartition_pos β κ K), mul_comm] at hexp
  have hstart : isingStarInterpPartition β 0 K * (Real.cosh (β * (1 - κ))) ^ (d - 1) ≤
      isingStarInterpPartition β κ K * (Real.cosh (β * (1 - κ))) ^ (d - 1) :=
    mul_le_mul_of_nonneg_right (isingStarInterpPartition_zero_le β κ K) hcosh_pow_pos.le
  exact hstart.trans hexp

end InterpMagnetization

/-! ### 4. Upper bound on the original Metropolis spectral gap -/

section SlowMixingGap

/-- Exponentially small upper bound on the spectral gap of the original single-site Metropolis
dynamics (`0 < d`, `0 ≤ β`, symmetric `K`, `isingStarKappa K ≤ 1`):
$$\gamma(P_\beta) \le \frac{1}{d \cosh^{d - 1}(\beta (1 - \kappa))}.$$ -/
theorem spectralGap_isingStarMetropolis_le {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm)
    (hκ : isingStarKappa K ≤ 1) :
    (isingStarMetropolis β K).spectralGap ≤
      1 / ((d : ℝ) * (Real.cosh (β * (1 - isingStarKappa K))) ^ (d - 1)) := by
  have hratio := spectralGap_isingStarMetropolis_le_ratio hd β K
  have hpart := isingStarInterpPartition_mul_cosh_pow_le hβ hK_symm hκ
  set C : ℝ := (Real.cosh (β * (1 - isingStarKappa K))) ^ (d - 1)
  have hC_pos : 0 < C := pow_pos (Real.cosh_pos _) _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hZ1_pos : 0 < isingStarInterpPartition β 1 K := isingStarInterpPartition_pos β 1 K
  have hdiv : isingStarInterpPartition β 0 K / ((d : ℝ) * isingStarInterpPartition β 1 K) ≤
      1 / ((d : ℝ) * C) := by
    calc isingStarInterpPartition β 0 K / ((d : ℝ) * isingStarInterpPartition β 1 K)
        = (isingStarInterpPartition β 0 K * C) /
            ((d : ℝ) * C * isingStarInterpPartition β 1 K) := by
          field_simp [hC_pos.ne', hd_pos.ne', hZ1_pos.ne']
      _ ≤ isingStarInterpPartition β 1 K / ((d : ℝ) * C * isingStarInterpPartition β 1 K) :=
          div_le_div_of_nonneg_right hpart (by positivity)
      _ = 1 / ((d : ℝ) * C) := by
          field_simp [hC_pos.ne', hd_pos.ne', hZ1_pos.ne']
  exact hratio.trans hdiv

end SlowMixingGap

end Papers.arxiv_2609_15023
