module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, Masakiyo Miyazawa,
   Yutaka Sakuma, "Diffusion limit for the stationary distribution of a history-dependent
   two-level M/M/1 queue", arXiv:2601.02705, https://arxiv.org/abs/2601.02705. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2601_02705.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# History-Dependent Two-Level M/M/1 Queue: Stationary Distribution

This module formalizes the exact stationary distribution, uniqueness and stability threshold
characterization, and closed-form expressions of the history-dependent two-level $M/M/1$ queue
(`arXiv:2601.02705`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_02705.stationaryWeight`: unnormalized stationary weights on `QueueState`
  normalized by `stationaryWeight ... (0, 1) = 1`.
- `Papers.arxiv_2601_02705.stationaryNormSum`, `Papers.arxiv_2601_02705.piZero`,
  `Papers.arxiv_2601_02705.stationaryPi`: normalizing denominator, boundary atom $\pi(0, 1)$, and
  normalized stationary probabilities $\pi(\ell, k)$.
- `Papers.arxiv_2601_02705.isStationaryBalance_stationaryPi`,
  `Papers.arxiv_2601_02705.hasSum_stationaryPi`, `Papers.arxiv_2601_02705.stationaryPi_unique`,
  `Papers.arxiv_2601_02705.exists_stationary_distribution_iff`: exact stationary distribution,
  uniqueness, and necessary and sufficient stability threshold $\rho_2 < 1$.
- `Papers.arxiv_2601_02705.stationaryPi_S21_eq`,
  `Papers.arxiv_2601_02705.stationaryPi_S12_eq`,
  `Papers.arxiv_2601_02705.stationaryPi_S22_eq`,
  `Papers.arxiv_2601_02705.piZero_eq_closed`: closed-form representations distinguishing
  $\rho_1 \neq 1$ and $\rho_1 = 1$.

## Source correspondence

- Section 2 (`thr:sta exact`, `\eqn{stability}`, `\eqn{sta exact1}`, `\eqn{pi0 exact}`) and
  Appendix A (`\app{pi}`): `stationaryWeight`, `stationaryNormSum`, `piZero`, `stationaryPi`,
  `isStationaryBalance_stationaryPi`, `hasSum_stationaryPi`, `stationaryPi_unique`,
  `exists_stationary_distribution_iff`.
- Section 2 closed-form remark (`rem:closed form`): `stationaryPi_S21_eq`, `stationaryPi_S12_eq`,
  `stationaryPi_S22_eq`, `piZero_eq_closed`.

## Formalization notes

In the Section 2 closed-form remark (`rem:closed form`) of `arXiv:2601.02705`, the displayed
closed-form expression for $(\ell, k) \in S_{2,2}$ contains two exponent discrepancies:
$1 - \rho_2^{\ell_u - \ell_d}$ appears in place of $1 - \rho_2^{\ell_u - \ell_d + 2}$, and
$\rho_2^{\ell - \ell_u + 1}$ appears in place of $\rho_2^{\ell - (\ell_u + 1)}$. The corresponding
formula in the stationary distribution theorem (`thr:sta exact`, `\eqn{sta exact1}`) has the exact
exponents, and `stationaryPi_S22_eq` formalizes the corrected closed-form expression.
-/

@[expose] public section

namespace Papers.arxiv_2601_02705

open Filter Finset
open scoped Topology

/-! ### Unnormalized stationary weights and normalization constant -/

/-- Unnormalized stationary weight on `QueueState ℓd ℓu`, scaled so that the weight at `(0, 1)`
equals `1` when `0 < ℓd`. -/
noncomputable def stationaryWeight (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ)
    (x : QueueState ℓd ℓu) : ℝ :=
  let r1 := rho1 lam1 mu1; let r2 := rho2 lam2 mu2; let r12 := rho12 lam1 mu2
  match x.bg with
  | .one =>
      if x.level < ℓd then r1 ^ x.level
      else (phiAux r1 ℓu - phiAux r1 (x.level - 1)) / phiAux r1 (ℓu - ℓd + 1)
  | .two =>
      if x.level ≤ ℓu then
        (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) *
          ((1 - r2 ^ (x.level - (ℓd - 1))) / (1 - r2)) * r12
      else
        (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) *
          ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * r12 * r2 ^ (x.level - (ℓu + 1))

lemma stationaryWeight_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (x : QueueState ℓd ℓu) :
    stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 x =
      let r1 := rho1 lam1 mu1; let r2 := rho2 lam2 mu2; let r12 := rho12 lam1 mu2
      match x.bg with
      | .one =>
          if x.level < ℓd then r1 ^ x.level
          else (phiAux r1 ℓu - phiAux r1 (x.level - 1)) / phiAux r1 (ℓu - ℓd + 1)
      | .two =>
          if x.level ≤ ℓu then
            (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) *
              ((1 - r2 ^ (x.level - (ℓd - 1))) / (1 - r2)) * r12
          else
            (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) *
              ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * r12 * r2 ^ (x.level - (ℓu + 1)) := rfl

@[simp, grind =] lemma stationaryWeight_mk1_lt {ℓd ℓu ℓ : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (hlt : ℓ < ℓd) (hle : ℓ ≤ ℓu) :
    stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ hle) =
      (rho1 lam1 mu1) ^ ℓ := by simp [stationaryWeight_def, hlt]

@[simp, grind =] lemma stationaryWeight_mk1_ge {ℓd ℓu ℓ : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (hge : ℓd ≤ ℓ) (hle : ℓ ≤ ℓu) :
    stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ hle) =
      (phiAux (rho1 lam1 mu1) ℓu - phiAux (rho1 lam1 mu1) (ℓ - 1)) /
        phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) := by
  simp [stationaryWeight_def, Nat.not_lt.mpr hge]

@[simp, grind =] lemma stationaryWeight_mk2_le {ℓd ℓu ℓ : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (hge : ℓd ≤ ℓ) (hle : ℓ ≤ ℓu) :
    stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 ℓ hge) =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((1 - rho2 lam2 mu2 ^ (ℓ - (ℓd - 1))) / (1 - rho2 lam2 mu2)) * rho12 lam1 mu2 := by
  simp [stationaryWeight_def, hle]

@[simp, grind =] lemma stationaryWeight_mk2_gt {ℓd ℓu ℓ : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (hge : ℓd ≤ ℓ) (hgt : ℓu < ℓ) :
    stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 ℓ hge) =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((1 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2)) / (1 - rho2 lam2 mu2)) *
        rho12 lam1 mu2 * rho2 lam2 mu2 ^ (ℓ - (ℓu + 1)) := by
  simp [stationaryWeight_def, Nat.not_le.mpr hgt]

lemma stationaryWeight_zero_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    (lam1 lam2 mu1 mu2 : ℝ) :
    stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 0 (Nat.zero_le ℓu)) = 1 := by
  simp [stationaryWeight_mk1_lt lam1 lam2 mu1 mu2 hℓd (Nat.zero_le ℓu)]

/-- Strict positivity of `stationaryWeight` on every state under positive rates and
$\rho_2 < 1$. -/
lemma stationaryWeight_pos {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (x : QueueState ℓd ℓu) :
    0 < stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 x := by
  have hr1_pos : 0 < rho1 lam1 mu1 := div_pos hlam1 hmu1
  have hr2_pos : 0 < rho2 lam2 mu2 := div_pos hlam2 hmu2
  have hr12_pos : 0 < rho12 lam1 mu2 := div_pos hlam1 hmu2
  have hphi_den : 0 < phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) := phiAux_pos hr1_pos.le _
  have h1r2 : 0 < 1 - rho2 lam2 mu2 := sub_pos.mpr hr2
  rcases x with ⟨⟨ℓ, bg⟩, hx⟩
  rcases bg with _ | _
  · have hle : ℓ ≤ ℓu := (inStateSpace_one ℓd ℓu ℓ).mp hx
    change 0 < stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ hle)
    by_cases hlt : ℓ < ℓd
    · rw [stationaryWeight_mk1_lt _ _ _ _ hlt hle]; exact pow_pos hr1_pos _
    · rw [stationaryWeight_mk1_ge _ _ _ _ (Nat.le_of_not_lt hlt) hle]
      exact div_pos (phiAux_sub_pos hr1_pos (by omega)) hphi_den
  · have hge : ℓd ≤ ℓ := (inStateSpace_two ℓd ℓu ℓ).mp hx
    change 0 < stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 ℓ hge)
    by_cases hle : ℓ ≤ ℓu
    · rw [stationaryWeight_mk2_le _ _ _ _ hge hle]
      have hpow : rho2 lam2 mu2 ^ (ℓ - (ℓd - 1)) < 1 := pow_lt_one₀ hr2_pos.le hr2 (by omega)
      exact mul_pos (mul_pos (div_pos (pow_pos hr1_pos _) hphi_den)
        (div_pos (sub_pos.mpr hpow) h1r2)) hr12_pos
    · rw [stationaryWeight_mk2_gt _ _ _ _ hge (Nat.lt_of_not_le hle)]
      have hpow : rho2 lam2 mu2 ^ (ℓu - ℓd + 2) < 1 := pow_lt_one₀ hr2_pos.le hr2 (by omega)
      exact mul_pos (mul_pos (mul_pos (div_pos (pow_pos hr1_pos _) hphi_den)
        (div_pos (sub_pos.mpr hpow) h1r2)) hr12_pos) (pow_pos hr2_pos _)

/-- Nonnegativity of `stationaryWeight` on every state under positive rates and $\rho_2 < 1$. -/
lemma stationaryWeight_nonneg {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (x : QueueState ℓd ℓu) :
    0 ≤ stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 x :=
  (stationaryWeight_pos hℓd hlam1 hlam2 hmu1 hmu2 hr2 x).le

/-- Total unnormalized stationary weight sum over the entire state space `QueueState ℓd ℓu`. -/
noncomputable def stationaryNormSum (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) : ℝ :=
  let r1 := rho1 lam1 mu1; let r2 := rho2 lam2 mu2; let r12 := rho12 lam1 mu2
  phiAux r1 (ℓd - 1) +
    (∑ ℓ ∈ Icc ℓd ℓu, (phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1)) +
    (r12 * r1 ^ ℓu * ((ℓu - ℓd : ℕ) + 2)) / (phiAux r1 (ℓu - ℓd + 1) * (1 - r2))

lemma stationaryNormSum_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    stationaryNormSum ℓd ℓu lam1 lam2 mu1 mu2 =
      let r1 := rho1 lam1 mu1; let r2 := rho2 lam2 mu2; let r12 := rho12 lam1 mu2
      phiAux r1 (ℓd - 1) +
        (∑ ℓ ∈ Icc ℓd ℓu, (phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1)) +
        (r12 * r1 ^ ℓu * ((ℓu - ℓd : ℕ) + 2)) / (phiAux r1 (ℓu - ℓd + 1) * (1 - r2)) := rfl

/-- Boundary stationary probability $\pi(0, 1) = (\mathrm{stationaryNormSum})^{-1}$. -/
noncomputable def piZero (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) : ℝ :=
  (stationaryNormSum ℓd ℓu lam1 lam2 mu1 mu2)⁻¹

lemma piZero_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    piZero ℓd ℓu lam1 lam2 mu1 mu2 = (stationaryNormSum ℓd ℓu lam1 lam2 mu1 mu2)⁻¹ := rfl

/-- Normalized stationary distribution $\pi(\ell, k)$ on `QueueState ℓd ℓu`. -/
noncomputable def stationaryPi (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ)
    (x : QueueState ℓd ℓu) : ℝ :=
  stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 x * piZero ℓd ℓu lam1 lam2 mu1 mu2

lemma stationaryPi_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) (x : QueueState ℓd ℓu) :
    stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x =
      stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 x * piZero ℓd ℓu lam1 lam2 mu1 mu2 := rfl

lemma stationaryPi_zero_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    (lam1 lam2 mu1 mu2 : ℝ) :
    stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 0 (Nat.zero_le ℓu)) =
      piZero ℓd ℓu lam1 lam2 mu1 mu2 := by simp [stationaryPi_def, hℓd]

@[simp, grind =] lemma stationaryPi_mk1_lt {ℓd ℓu ℓ : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (hlt : ℓ < ℓd) (hle : ℓ ≤ ℓu) :
    stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ hle) =
      (rho1 lam1 mu1) ^ ℓ * piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  simp [stationaryPi_def, hlt]

@[simp, grind =] lemma stationaryPi_mk1_ge {ℓd ℓu ℓ : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (hge : ℓd ≤ ℓ) (hle : ℓ ≤ ℓu) :
    stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ hle) =
      ((phiAux (rho1 lam1 mu1) ℓu - phiAux (rho1 lam1 mu1) (ℓ - 1)) /
        phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) * piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  simp [stationaryPi_def, hge]

@[simp, grind =] lemma stationaryPi_mk2_le {ℓd ℓu ℓ : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (hge : ℓd ≤ ℓ) (hle : ℓ ≤ ℓu) :
    stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 ℓ hge) =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((1 - rho2 lam2 mu2 ^ (ℓ - (ℓd - 1))) / (1 - rho2 lam2 mu2)) *
        rho12 lam1 mu2 * piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  simp [stationaryPi_def, hle]

@[simp, grind =] lemma stationaryPi_mk2_gt {ℓd ℓu ℓ : ℕ} (lam1 lam2 mu1 mu2 : ℝ)
    (hge : ℓd ≤ ℓ) (hgt : ℓu < ℓ) :
    stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 ℓ hge) =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((1 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2)) / (1 - rho2 lam2 mu2)) *
        rho12 lam1 mu2 * rho2 lam2 mu2 ^ (ℓ - (ℓu + 1)) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  simp [stationaryPi_def, hgt]

/-- Strict positivity of `stationaryNormSum`. -/
lemma stationaryNormSum_pos {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    0 < stationaryNormSum ℓd ℓu lam1 lam2 mu1 mu2 := by
  have hr1_pos : 0 < rho1 lam1 mu1 := div_pos hlam1 hmu1
  have h1 : 0 < phiAux (rho1 lam1 mu1) (ℓd - 1) := phiAux_pos hr1_pos.le _
  have h2 : 0 ≤ ∑ ℓ ∈ Icc ℓd ℓu, (phiAux (rho1 lam1 mu1) ℓu - phiAux (rho1 lam1 mu1) (ℓ - 1)) /
      phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) :=
    sum_nonneg fun ℓ hmem ↦ by
      have hmem' := mem_Icc.mp hmem
      exact div_nonneg (phiAux_sub_pos hr1_pos (by omega)).le (phiAux_pos hr1_pos.le _).le
  have hr12_pos : 0 < rho12 lam1 mu2 := div_pos hlam1 hmu2
  have hphi_den : 0 < phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) := phiAux_pos hr1_pos.le _
  have h1r2 : 0 < 1 - rho2 lam2 mu2 := sub_pos.mpr hr2
  have h3 : 0 ≤ (rho12 lam1 mu2 * rho1 lam1 mu1 ^ ℓu * ((ℓu - ℓd : ℕ) + 2)) /
      (phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) * (1 - rho2 lam2 mu2)) := by positivity
  rw [stationaryNormSum_def]; linarith

lemma piZero_pos {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    0 < piZero ℓd ℓu lam1 lam2 mu1 mu2 :=
  inv_pos.mpr (stationaryNormSum_pos hℓd hlam1 hmu1 hmu2 hr2)

lemma stationaryPi_pos {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (x : QueueState ℓd ℓu) :
    0 < stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x :=
  mul_pos (stationaryWeight_pos hℓd hlam1 hlam2 hmu1 hmu2 hr2 x)
    (piZero_pos hℓd hlam1 hmu1 hmu2 hr2)

lemma stationaryPi_nonneg {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (x : QueueState ℓd ℓu) :
    0 ≤ stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x :=
  (stationaryPi_pos hℓd hlam1 hlam2 hmu1 hmu2 hr2 x).le

/-! ### Auxiliary `phiAux` identities and `QueueState` partition sums -/

private lemma phiAux_one_eq (i : ℕ) : phiAux (1 : ℝ) i = (i : ℝ) + 1 := by
  rw [phiAux_eq_closed]; simp

private lemma phiAux_ne_one_eq {r : ℝ} (hr : r ≠ 1) (i : ℕ) :
    phiAux r i = (1 - r ^ (i + 1)) / (1 - r) := by rw [phiAux_eq_closed, ite_eq_left hr]

private lemma phiAux_succ_shift (r : ℝ) (i : ℕ) : phiAux r (i + 1) = 1 + r * phiAux r i := by
  induction i with
  | zero => simp [phiAux_succ]
  | succ i ih =>
      rw [phiAux_succ r (i + 1)]
      conv_rhs => rw [phiAux_succ r i]
      rw [ih]; ring

private lemma phiAux_rec_step (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (r + 1) * phiAux r k - r * phiAux r (k - 1) = phiAux r (k + 1) := by
  rcases k with _ | m
  · omega
  · rw [Nat.add_sub_cancel, phiAux_succ r (m + 1), phiAux_succ r m]; ring

private lemma phiAux_sub_eq_pow_mul (r : ℝ) {k i : ℕ} (hki : k < i) :
    phiAux r i - phiAux r k = r ^ (k + 1) * phiAux r (i - (k + 1)) := by
  rw [phiAux_sub_eq_sum hki.le]
  have hIoc : Ioc k i = Ico (k + 1) (i + 1) := by ext j; simp only [mem_Ioc, mem_Ico]; omega
  rw [hIoc, sum_Ico_eq_sum_range, phiAux_def, show i + 1 - (k + 1) = i - (k + 1) + 1 by omega,
    mul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [← pow_add]

private lemma sum_phiAux_add_tail {r : ℝ} (hr : r ≠ 1) (N : ℕ) :
    (∑ k ∈ range N, (1 - r ^ (k + 1)) / (1 - r)) + (1 - r ^ (N + 1)) / (1 - r) ^ 2 =
      ((N : ℝ) + 1) / (1 - r) := by
  have hphi : (1 - r ^ (N + 1)) / (1 - r) = 1 + ∑ k ∈ range N, r ^ (k + 1) := by
    rw [← phiAux_ne_one_eq hr N, phiAux_def, sum_range_succ']; ring
  calc (∑ k ∈ range N, (1 - r ^ (k + 1)) / (1 - r)) + (1 - r ^ (N + 1)) / (1 - r) ^ 2
      = ((∑ k ∈ range N, (1 - r ^ (k + 1))) + (1 - r ^ (N + 1)) / (1 - r)) / (1 - r) := by
          rw [← sum_div, add_div, div_div, sq]
    _ = ((N : ℝ) - ∑ k ∈ range N, r ^ (k + 1) + (1 + ∑ k ∈ range N, r ^ (k + 1))) /
          (1 - r) := by rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, hphi]
    _ = ((N : ℝ) + 1) / (1 - r) := by ring

private lemma sum_Icc_linear (ℓd ℓu : ℕ) (hℓ : ℓd ≤ ℓu) :
    ∑ ℓ ∈ Icc ℓd ℓu, (((ℓu : ℝ) + 1) - (ℓ : ℝ)) =
      (((ℓu - ℓd : ℕ) : ℝ) + 1) * (((ℓu - ℓd : ℕ) : ℝ) + 2) / 2 := by
  have hlu : ℓu = ℓd + (ℓu - ℓd) := by omega
  have hluR : (ℓu : ℝ) = (ℓd : ℝ) + ((ℓu - ℓd : ℕ) : ℝ) := by exact_mod_cast hlu
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    show ℓu + 1 - ℓd = (ℓu - ℓd) + 1 by omega]
  have hcast : ∀ k ∈ range ((ℓu - ℓd) + 1),
      ((ℓu : ℝ) + 1 - ((ℓd + k : ℕ) : ℝ)) = (((ℓu - ℓd) - k : ℕ) : ℝ) + 1 := fun k hk ↦ by
    have hkd : k ≤ ℓu - ℓd := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.cast_sub hkd, Nat.cast_add, hluR]; ring
  rw [sum_congr rfl hcast]
  have href : (∑ k ∈ range ((ℓu - ℓd) + 1), ((((ℓu - ℓd) - k : ℕ) : ℝ) + 1)) =
      ∑ k ∈ range ((ℓu - ℓd) + 1), ((k : ℝ) + 1) := by
    simpa [Nat.add_sub_cancel] using sum_range_reflect (fun k ↦ (k : ℝ) + 1) ((ℓu - ℓd) + 1)
  rw [href]
  induction (ℓu - ℓd) with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Equivalence between `Fin (ℓu + 1) ⊕ ℕ` and `QueueState ℓd ℓu`. -/
def queueStateEquiv (ℓd ℓu : ℕ) : Fin (ℓu + 1) ⊕ ℕ ≃ QueueState ℓd ℓu where
  toFun
    | .inl k => QueueState.mk1 k.1 (Nat.lt_succ_iff.mp k.2)
    | .inr m => QueueState.mk2 (ℓd + m) (Nat.le_add_right ℓd m)
  invFun x :=
    match hbg : x.bg with
    | .one => .inl ⟨x.level, Nat.lt_succ_iff.mpr (by
        rcases x.2 with ⟨_, h1⟩ | ⟨h2, _⟩
        · exact h1
        · exact absurd (hbg.symm.trans h2) (by decide))⟩
    | .two => .inr (x.level - ℓd)
  left_inv z := by rcases z with k | m <;> simp
  right_inv x := by
    rcases x with ⟨⟨ℓ, bg⟩, hx⟩
    rcases bg with _ | _
    · exact QueueState.ext rfl rfl
    · have hge : ℓd ≤ ℓ := (inStateSpace_two ℓd ℓu ℓ).mp hx
      exact QueueState.ext
        (by change (QueueState.mk2 (ℓd + (ℓ - ℓd)) (Nat.le_add_right ℓd _)).level = ℓ
            rw [QueueState.mk2_level]; omega)
        rfl

private noncomputable def mk1Term (ℓd ℓu : ℕ) (f : QueueState ℓd ℓu → ℝ) (ℓ : ℕ) : ℝ :=
  if h : ℓ ≤ ℓu then f (QueueState.mk1 ℓ h) else 0

private lemma sum_fin_mk1_eq (ℓd ℓu : ℕ) (hℓ : ℓd ≤ ℓu) (f : QueueState ℓd ℓu → ℝ) :
    (∑ k : Fin (ℓu + 1), f (QueueState.mk1 k.1 (Nat.lt_succ_iff.mp k.2))) =
      (∑ ℓ ∈ (range ℓd).attach,
        f (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ))) +
        ∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk1 ℓ.1 (mem_Icc.mp ℓ.2).2) := by
  have h1 : (∑ k : Fin (ℓu + 1), f (QueueState.mk1 k.1 (Nat.lt_succ_iff.mp k.2))) =
      ∑ ℓ ∈ range (ℓu + 1), mk1Term ℓd ℓu f ℓ := by
    rw [show (∑ k : Fin (ℓu + 1), f (QueueState.mk1 k.1 (Nat.lt_succ_iff.mp k.2))) =
        ∑ k : Fin (ℓu + 1), mk1Term ℓd ℓu f k.1 from
      sum_congr rfl fun k _ ↦ by simp [mk1Term, Nat.lt_succ_iff.mp k.2], Fin.sum_univ_eq_sum_range]
  have h2 : ∑ ℓ ∈ range (ℓu + 1), mk1Term ℓd ℓu f ℓ =
      (∑ ℓ ∈ range ℓd, mk1Term ℓd ℓu f ℓ) + ∑ ℓ ∈ Icc ℓd ℓu, mk1Term ℓd ℓu f ℓ := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range, ← Ico_add_one_right_eq_Icc]
    exact (sum_Ico_consecutive (mk1Term ℓd ℓu f) (Nat.zero_le ℓd) (Nat.le_succ_of_le hℓ)).symm
  rw [h1, h2]
  congr 1
  · rw [← sum_attach (range ℓd) (mk1Term ℓd ℓu f)]
    exact sum_congr rfl fun ℓ _ ↦ by simp [mk1Term, le_trans (mem_range.mp ℓ.2).le hℓ]
  · rw [← sum_attach (Icc ℓd ℓu) (mk1Term ℓd ℓu f)]
    exact sum_congr rfl fun ℓ _ ↦ by simp [mk1Term, (mem_Icc.mp ℓ.2).2]

/-- Equivalence between `HasSum f s` on `QueueState ℓd ℓu` and its four-region decomposition. -/
lemma hasSum_queueState_iff {ℓd ℓu : ℕ} (hℓ : ℓd ≤ ℓu) (f : QueueState ℓd ℓu → ℝ) (s : ℝ) :
    HasSum f s ↔
      HasSum (fun m : ℕ ↦ f (QueueState.mk2 (ℓu + 1 + m) (by omega)))
        (s - ((∑ ℓ ∈ (range ℓd).attach,
            f (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ))) +
          (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk1 ℓ.1 (mem_Icc.mp ℓ.2).2)) +
          (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1)))) := by
  let e := queueStateEquiv ℓd ℓu
  rw [← e.hasSum_iff]
  let s1 := (∑ ℓ ∈ (range ℓd).attach,
      f (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ))) +
    ∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk1 ℓ.1 (mem_Icc.mp ℓ.2).2)
  have hfin : HasSum ((f ∘ e) ∘ Sum.inl) s1 := by
    have hs := hasSum_fintype ((f ∘ e) ∘ Sum.inl)
    rwa [show (∑ k : Fin (ℓu + 1), ((f ∘ e) ∘ Sum.inl) k) = s1 by
      simpa [e, queueStateEquiv, s1] using sum_fin_mk1_eq ℓd ℓu hℓ f] at hs
  have hsplit : HasSum (f ∘ e) s ↔ HasSum ((f ∘ e) ∘ Sum.inr) (s - s1) := by
    constructor
    · intro h
      have h0 : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
      have hfin0 : HasSum (Sum.elim ((f ∘ e) ∘ Sum.inl) (fun _ : ℕ ↦ (0 : ℝ))) (s1 + 0) :=
        HasSum.sum hfin h0
      have hsub := h.sub hfin0
      rw [add_zero] at hsub
      have hinr : HasSum (fun z : Fin (ℓu + 1) ⊕ ℕ ↦ if z.isRight then f (e z) else 0)
          (s - s1) := hsub.congr_fun fun z ↦ by rcases z with k | m <;> simp
      have hcomp := (Sum.inr_injective.hasSum_iff
        (f := fun z : Fin (ℓu + 1) ⊕ ℕ ↦ if z.isRight then f (e z) else 0)
        (fun z hz ↦ by
          rcases z with k | m
          · rfl
          · exact absurd ⟨m, rfl⟩ hz)).mpr hinr
      exact hcomp.congr_fun fun _ ↦ by simp
    · intro h; have hsum := hfin.sum h; rwa [add_sub_cancel] at hsum
  rw [hsplit]
  have hnat : HasSum (fun m : ℕ ↦ f (QueueState.mk2 (ℓu + 1 + m) (by omega)))
      (s - s1 - ∑ m ∈ range (ℓu + 1 - ℓd),
        f (QueueState.mk2 (ℓd + m) (Nat.le_add_right ℓd m))) ↔
      HasSum ((f ∘ e) ∘ Sum.inr) (s - s1) := by
    rw [← hasSum_nat_add_iff' (f := ((f ∘ e) ∘ Sum.inr)) (ℓu + 1 - ℓd) (g := s - s1)]
    refine iff_of_eq (congrArg (fun g ↦ HasSum g _) ?_)
    ext m
    congr 1
    exact QueueState.ext (by
      change (QueueState.mk2 (ℓu + 1 + m) (by omega) : QueueState ℓd ℓu).level =
        (QueueState.mk2 (ℓd + (m + (ℓu + 1 - ℓd))) (Nat.le_add_right _ _)).level
      rw [QueueState.mk2_level, QueueState.mk2_level]; omega) rfl
  rw [← hnat]
  have hIcc : ∑ m ∈ range (ℓu + 1 - ℓd), f (QueueState.mk2 (ℓd + m) (Nat.le_add_right ℓd m)) =
      ∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1) := by
    have h1 : ∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1) =
        ∑ ℓ ∈ (Icc ℓd ℓu).attach,
          (if h : ℓd ≤ ℓ.1 then f (QueueState.mk2 ℓ.1 h) else 0) :=
      sum_congr rfl fun ℓ _ ↦
        (dite_eq_left (t := fun h ↦ f (QueueState.mk2 ℓ.1 h))
          (e := fun _ ↦ 0) (mem_Icc.mp ℓ.2).1).symm
    rw [h1, sum_attach (Icc ℓd ℓu) (fun ℓ ↦ if h : ℓd ≤ ℓ then f (QueueState.mk2 ℓ h) else 0),
      ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    exact sum_congr rfl fun m _ ↦
      (dite_eq_left (t := fun h ↦ f (QueueState.mk2 (ℓd + m) h))
        (e := fun _ ↦ 0) (Nat.le_add_right ℓd m)).symm
  rw [hIcc, show s - s1 - ∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1) =
      s - ((∑ ℓ ∈ (range ℓd).attach,
          f (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ))) +
        (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk1 ℓ.1 (mem_Icc.mp ℓ.2).2)) +
        (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1))) by
    dsimp only [s1]; ring]

lemma summable_queueState_iff {ℓd ℓu : ℕ} (hℓ : ℓd ≤ ℓu) (f : QueueState ℓd ℓu → ℝ) :
    Summable f ↔ Summable (fun m : ℕ ↦ f (QueueState.mk2 (ℓu + 1 + m) (by omega))) := by
  constructor
  · intro hf
    exact hf.comp_injective fun m n hmn ↦ by
      have := congrArg QueueState.level hmn; simp only [QueueState.mk2_level] at this; omega
  · rintro ⟨s22, hs22⟩
    let s := (∑ ℓ ∈ (range ℓd).attach,
        f (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ))) +
      (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk1 ℓ.1 (mem_Icc.mp ℓ.2).2)) +
      (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1)) + s22
    exact ⟨s, (hasSum_queueState_iff hℓ f s).mpr (by simpa [s] using hs22)⟩

lemma tsum_queueState_eq {ℓd ℓu : ℕ} (hℓ : ℓd ≤ ℓu) {f : QueueState ℓd ℓu → ℝ}
    (hf : Summable f) :
    (∑' x : QueueState ℓd ℓu, f x) =
      (∑ ℓ ∈ (range ℓd).attach,
          f (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ))) +
        (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk1 ℓ.1 (mem_Icc.mp ℓ.2).2)) +
        (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1)) +
        ∑' m : ℕ, f (QueueState.mk2 (ℓu + 1 + m) (by omega)) := by
  have htail := (summable_queueState_iff hℓ f).mp hf
  have hsum : HasSum f ((∑ ℓ ∈ (range ℓd).attach,
        f (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ))) +
      (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk1 ℓ.1 (mem_Icc.mp ℓ.2).2)) +
      (∑ ℓ ∈ (Icc ℓd ℓu).attach, f (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1)) +
      ∑' m : ℕ, f (QueueState.mk2 (ℓu + 1 + m) (by omega))) := by
    rw [hasSum_queueState_iff hℓ]; simpa [add_sub_cancel_left] using htail.hasSum
  exact hsum.tsum_eq

/-! ### Summability and normalization of `stationaryWeight` and `stationaryPi` -/

/-- The unnormalized weights `stationaryWeight` sum to `stationaryNormSum`. -/
theorem hasSum_stationaryWeight {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam2 : 0 < lam2) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    HasSum (stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2)
      (stationaryNormSum ℓd ℓu lam1 lam2 mu1 mu2) := by
  let r1 := rho1 lam1 mu1; let r2 := rho2 lam2 mu2; let r12 := rho12 lam1 mu2
  have hr2_nn : 0 ≤ r2 := (div_pos hlam2 hmu2).le
  rw [hasSum_queueState_iff hℓ.le]
  have hs11 : ∑ ℓ ∈ (range ℓd).attach, stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le)) = phiAux r1 (ℓd - 1) := by
    rw [sum_congr rfl fun ℓ _ ↦ stationaryWeight_mk1_lt lam1 lam2 mu1 mu2 (mem_range.mp ℓ.2) _,
      sum_attach (range ℓd) (fun ℓ ↦ r1 ^ ℓ), phiAux_def, show ℓd - 1 + 1 = ℓd by omega]
  have hs21 : ∑ ℓ ∈ (Icc ℓd ℓu).attach, stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk1 ℓ.1 (mem_Icc.mp ℓ.2).2) =
      ∑ ℓ ∈ Icc ℓd ℓu, (phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1) := by
    rw [sum_congr rfl fun ℓ _ ↦ stationaryWeight_mk1_ge lam1 lam2 mu1 mu2 (mem_Icc.mp ℓ.2).1 _,
      sum_attach (Icc ℓd ℓu)
        (fun ℓ ↦ (phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1))]
  let c := (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) * r12
  have hs12 : ∑ ℓ ∈ (Icc ℓd ℓu).attach, stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2
      (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1) =
      c * ∑ k ∈ range (ℓu - ℓd + 1), (1 - r2 ^ (k + 1)) / (1 - r2) := by
    have hc : ∀ ℓ ∈ (Icc ℓd ℓu).attach, stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2
        (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1) =
        c * ((1 - r2 ^ (ℓ.1 - (ℓd - 1))) / (1 - r2)) := fun ℓ _ ↦ by
      rw [stationaryWeight_mk2_le lam1 lam2 mu1 mu2 _ (mem_Icc.mp ℓ.2).2]
      dsimp only [c, r1, r2, r12]; ring
    rw [sum_congr rfl hc, sum_attach (Icc ℓd ℓu)
      (fun ℓ ↦ c * ((1 - r2 ^ (ℓ - (ℓd - 1))) / (1 - r2))),
      ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
      show ℓu + 1 - ℓd = ℓu - ℓd + 1 by omega, mul_sum]
    exact sum_congr rfl fun k _ ↦ by rw [show ℓd + k - (ℓd - 1) = k + 1 by omega]
  have hgeom : HasSum (fun m : ℕ ↦ c * ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * r2 ^ m)
      (c * ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * (1 - r2)⁻¹) :=
    (hasSum_geometric_of_lt_one hr2_nn hr2).mul_left _
  have htail_eq : (fun m : ℕ ↦
      stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 (ℓu + 1 + m) (by omega))) =
      fun m : ℕ ↦ c * ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * r2 ^ m := by
    ext m
    rw [stationaryWeight_mk2_gt lam1 lam2 mu1 mu2 (by omega) (by omega),
      show ℓu + 1 + m - (ℓu + 1) = m by omega]; dsimp only [c, r1, r2, r12]; ring
  have hsum_tail : stationaryNormSum ℓd ℓu lam1 lam2 mu1 mu2 -
      ((∑ ℓ ∈ (range ℓd).attach, stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2
          (QueueState.mk1 ℓ.1 (le_trans (mem_range.mp ℓ.2).le hℓ.le))) +
        (∑ ℓ ∈ (Icc ℓd ℓu).attach, stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2
          (QueueState.mk1 ℓ.1 (mem_Icc.mp ℓ.2).2)) +
        (∑ ℓ ∈ (Icc ℓd ℓu).attach, stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2
          (QueueState.mk2 ℓ.1 (mem_Icc.mp ℓ.2).1))) =
      c * ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * (1 - r2)⁻¹ := by
    rw [hs11, hs21, hs12, stationaryNormSum_def]
    have haux : (∑ k ∈ range (ℓu - ℓd + 1), (1 - r2 ^ (k + 1)) / (1 - r2)) +
        (1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2) ^ 2 =
        (((ℓu - ℓd : ℕ) : ℝ) + 2) / (1 - r2) := by
      have h := sum_phiAux_add_tail hr2.ne (ℓu - ℓd + 1)
      rw [show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega] at h
      simpa [r2, Nat.cast_add] using by
        rw [show ((ℓu - ℓd + 1 : ℕ) : ℝ) + 1 = ((ℓu - ℓd : ℕ) : ℝ) + 2 by push_cast; ring] at h
        exact h
    have h12 : c * ∑ k ∈ range (ℓu - ℓd + 1), (1 - r2 ^ (k + 1)) / (1 - r2) +
        c * ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * (1 - r2)⁻¹ =
        (r12 * r1 ^ ℓu * ((ℓu - ℓd : ℕ) + 2)) / (phiAux r1 (ℓu - ℓd + 1) * (1 - r2)) := by
      have hfac : c * ∑ k ∈ range (ℓu - ℓd + 1), (1 - r2 ^ (k + 1)) / (1 - r2) +
          c * ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * (1 - r2)⁻¹ =
          c * ((∑ k ∈ range (ℓu - ℓd + 1), (1 - r2 ^ (k + 1)) / (1 - r2)) +
            (1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2) ^ 2) := by
        have hdiv : ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * (1 - r2)⁻¹ =
            (1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2) ^ 2 := by rw [← div_eq_mul_inv, div_div, ← sq]
        rw [mul_assoc c ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) (1 - r2)⁻¹, hdiv]
        dsimp only [c]; ring
      rw [hfac, haux]; dsimp only [c]; rw [div_mul_eq_mul_div, div_mul_div_comm]; ring
    linarith
  rw [htail_eq, hsum_tail]; exact hgeom

lemma summable_stationaryWeight {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam2 : 0 < lam2) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    Summable (stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2) :=
  (hasSum_stationaryWeight hℓd hℓ hlam2 hmu2 hr2).summable

theorem hasSum_stationaryPi {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    HasSum (stationaryPi ℓd ℓu lam1 lam2 mu1 mu2) 1 := by
  have hpos := @stationaryNormSum_pos ℓd ℓu hℓd lam1 lam2 mu1 mu2 hlam1 hmu1 hmu2 hr2
  have hmul := (hasSum_stationaryWeight (lam1 := lam1) (mu1 := mu1) hℓd hℓ hlam2 hmu2 hr2).mul_right
    (piZero ℓd ℓu lam1 lam2 mu1 mu2)
  rwa [piZero_def, mul_inv_cancel₀ hpos.ne'] at hmul

lemma summable_stationaryPi {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    Summable (stationaryPi ℓd ℓu lam1 lam2 mu1 mu2) :=
  (hasSum_stationaryPi hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2).summable

/-! ### Global balance, uniqueness, and exact stability threshold -/

private lemma balance_stationaryWeight_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2)
    (hr2 : rho2 lam2 mu2 < 1) (ℓ : ℕ) (hy_le : ℓ ≤ ℓu) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2
      (stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2) (QueueState.mk1 ℓ hy_le) = 0 := by
  set r1 := rho1 lam1 mu1; set r2 := rho2 lam2 mu2; set r12 := rho12 lam1 mu2
  have hr1_nn : 0 ≤ r1 := (div_pos hlam1 hmu1).le
  have hphi_ne : phiAux r1 (ℓu - ℓd + 1) ≠ 0 := (phiAux_pos hr1_nn _).ne'
  have h1r2_ne : 1 - r2 ≠ 0 := (sub_pos.mpr hr2).ne'
  have hr1_eq : mu1 * r1 = lam1 := mul_div_cancel₀ lam1 hmu1.ne'
  have hr12_eq : mu2 * r12 = lam1 := mul_div_cancel₀ lam1 hmu2.ne'
  by_cases h0 : ℓ = 0
  · subst ℓ
    by_cases h1 : ℓd = 1
    · subst h1
      rw [balanceResidual_zero_one_eq_of_eq_one hℓ, stationaryWeight_zero_one (by omega),
        stationaryWeight_mk1_ge _ _ _ _ le_rfl hℓ.le,
        stationaryWeight_mk2_le _ _ _ _ le_rfl hℓ.le]
      simp only [Nat.sub_self, phiAux_zero, pow_one, mul_one,
        show 1 - (1 - 1) = 1 by omega, show ℓu - 1 + 1 = ℓu by omega]
      rw [show rho1 lam1 mu1 = r1 from rfl, show rho2 lam2 mu2 = r2 from rfl,
        show rho12 lam1 mu2 = r12 from rfl, div_self h1r2_ne, mul_one]
      have hnum : mu1 * (phiAux r1 ℓu - 1) + mu2 * (r1 ^ ℓu * r12) = lam1 * phiAux r1 ℓu := by
        have hsub : phiAux r1 ℓu - 1 = ∑ j ∈ range ℓu, r1 ^ (j + 1) := by
          rw [phiAux_def, sum_range_succ']; ring
        calc mu1 * (phiAux r1 ℓu - 1) + mu2 * (r1 ^ ℓu * r12)
            = (∑ j ∈ range ℓu, (mu1 * r1) * r1 ^ j) + (mu2 * r12) * r1 ^ ℓu := by
                rw [hsub, mul_sum]; congr 1
                · exact sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
                · ring
          _ = lam1 * phiAux r1 ℓu := by
                rw [hr1_eq, hr12_eq, ← mul_sum, phiAux_def, sum_range_succ]; ring
      have hphiu : phiAux r1 ℓu ≠ 0 := (phiAux_pos hr1_nn ℓu).ne'
      field_simp [hphiu]; linarith
    · rw [balanceResidual_zero_one_eq_of_two_le (by omega) hℓ,
        stationaryWeight_mk1_lt _ _ _ _ (by omega : 1 < ℓd) (by omega),
        stationaryWeight_mk1_lt _ _ _ _ hℓd (by omega)]
      simp only [pow_zero, pow_one]; linarith [hr1_eq]
  · have hpos : 0 < ℓ := Nat.pos_of_ne_zero h0
    by_cases hlt : ℓ < ℓd
    · by_cases hcr : ℓ + 1 = ℓd
      · have heq : ℓ = ℓd - 1 := by omega
        subst heq
        rw [balanceResidual_ld_sub_one_eq (by omega) hℓ,
          stationaryWeight_mk1_lt _ _ _ _ (by omega : ℓd - 2 < ℓd) (by omega),
          stationaryWeight_mk1_ge _ _ _ _ le_rfl hℓ.le,
          stationaryWeight_mk2_le _ _ _ _ le_rfl hℓ.le,
          stationaryWeight_mk1_lt _ _ _ _ hlt hy_le,
          show ℓd - (ℓd - 1) = 1 by omega, pow_one,
          show rho2 lam2 mu2 = r2 from rfl, div_self h1r2_ne, mul_one]
        have hphi_sub : phiAux r1 ℓu - phiAux r1 (ℓd - 1) = r1 ^ ℓd * phiAux r1 (ℓu - ℓd) := by
          simpa [Nat.sub_add_cancel hℓd] using phiAux_sub_eq_pow_mul r1 (by omega : ℓd - 1 < ℓu)
        have hpow1 : lam1 * r1 ^ (ℓd - 2) = mu1 * r1 ^ (ℓd - 1) := by
          rw [show ℓd - 1 = (ℓd - 2) + 1 by omega, pow_succ', ← hr1_eq]; ring
        have hpow2 : r1 ^ ℓu = r1 ^ (ℓd - 1) * r1 ^ (ℓu - ℓd + 1) := by
          rw [← pow_add]; congr 1; omega
        have hpow_d : r1 ^ ℓd = r1 ^ (ℓd - 1) * r1 := by rw [← pow_succ]; congr 1; omega
        rw [show rho1 lam1 mu1 = r1 from rfl, show rho12 lam1 mu2 = r12 from rfl, hphi_sub]
        rw [show lam1 * r1 ^ (ℓd - 2) + mu1 * (r1 ^ ℓd * phiAux r1 (ℓu - ℓd) /
            phiAux r1 (ℓu - ℓd + 1)) + mu2 * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) * r12) -
            (lam1 + mu1) * r1 ^ (ℓd - 1) =
            (mu1 * (r1 ^ ℓd * phiAux r1 (ℓu - ℓd)) + (mu2 * r12) * r1 ^ ℓu -
              lam1 * r1 ^ (ℓd - 1) * phiAux r1 (ℓu - ℓd + 1)) / phiAux r1 (ℓu - ℓd + 1) by
          rw [hpow1]; field_simp [hphi_ne]; ring]
        rw [div_eq_zero_iff]; left
        rw [hpow_d, show mu1 * (r1 ^ (ℓd - 1) * r1 * phiAux r1 (ℓu - ℓd)) =
            (mu1 * r1) * r1 ^ (ℓd - 1) * phiAux r1 (ℓu - ℓd) by ring,
          hr1_eq, hr12_eq, hpow2, phiAux_succ]; ring
      · rw [balanceResidual_mk1_interior hpos (by omega : ℓ < ℓu) hcr,
          stationaryWeight_mk1_lt _ _ _ _ (by omega : ℓ - 1 < ℓd) (by omega),
          stationaryWeight_mk1_lt _ _ _ _ (by omega : ℓ + 1 < ℓd) (by omega),
          stationaryWeight_mk1_lt _ _ _ _ hlt hy_le]
        have hpow1 : r1 ^ ℓ = r1 ^ (ℓ - 1) * r1 := by rw [← pow_succ]; congr 1; omega
        have hpow2 : r1 ^ (ℓ + 1) = r1 ^ (ℓ - 1) * r1 ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [show rho1 lam1 mu1 = r1 from rfl, hpow1, hpow2]
        calc lam1 * r1 ^ (ℓ - 1) + mu1 * (r1 ^ (ℓ - 1) * r1 ^ 2) -
              (lam1 + mu1) * (r1 ^ (ℓ - 1) * r1)
            = r1 ^ (ℓ - 1) * (lam1 + (mu1 * r1) * r1 - lam1 * r1 - (mu1 * r1)) := by ring
          _ = 0 := by rw [hr1_eq]; ring
    · have hge : ℓd ≤ ℓ := Nat.le_of_not_lt hlt
      by_cases hlu : ℓ = ℓu
      · subst ℓ
        rw [balanceResidual_lu_one_eq hℓd hℓ,
          stationaryWeight_mk1_ge _ _ _ _ (by omega : ℓd ≤ ℓu - 1) (by omega),
          stationaryWeight_mk1_ge _ _ _ _ hℓ.le le_rfl]
        have hs1 : phiAux r1 ℓu - phiAux r1 (ℓu - 1) = r1 ^ ℓu := by
          have h := phiAux_succ r1 (ℓu - 1); rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓu)] at h
          linarith
        have hs2 : phiAux r1 ℓu - phiAux r1 (ℓu - 1 - 1) = r1 ^ (ℓu - 1) + r1 ^ ℓu := by
          have h1' := phiAux_succ r1 (ℓu - 1); have h2' := phiAux_succ r1 (ℓu - 2)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓu)] at h1'
          rw [show ℓu - 2 + 1 = ℓu - 1 by omega] at h2'
          rw [show ℓu - 1 - 1 = ℓu - 2 by omega]; linarith
        have hpow : r1 ^ ℓu = r1 ^ (ℓu - 1) * r1 := by rw [← pow_succ]; congr 1; omega
        rw [show rho1 lam1 mu1 = r1 from rfl, hs2, hs1, hpow]
        rw [show lam1 * ((r1 ^ (ℓu - 1) + r1 ^ (ℓu - 1) * r1) / phiAux r1 (ℓu - ℓd + 1)) -
            (lam1 + mu1) * (r1 ^ (ℓu - 1) * r1 / phiAux r1 (ℓu - ℓd + 1)) =
            (r1 ^ (ℓu - 1) * (lam1 - (mu1 * r1))) / phiAux r1 (ℓu - ℓd + 1) by ring,
          hr1_eq]; ring
      · have hlt_u : ℓ < ℓu := lt_of_le_of_ne hy_le hlu
        rw [balanceResidual_mk1_interior hpos hlt_u (by omega),
          stationaryWeight_mk1_ge _ _ _ _ (by omega : ℓd ≤ ℓ + 1) hlt_u,
          stationaryWeight_mk1_ge _ _ _ _ hge hy_le]
        have hs_up : phiAux r1 ℓu - phiAux r1 (ℓ + 1 - 1) =
            phiAux r1 ℓu - phiAux r1 (ℓ - 1) - r1 ^ ℓ := by
          have h := phiAux_succ r1 (ℓ - 1); rw [Nat.sub_add_cancel hpos] at h
          rw [Nat.add_sub_cancel]; linarith
        by_cases hld_eq : ℓ = ℓd
        · subst ℓ
          rw [stationaryWeight_mk1_lt _ _ _ _ (by omega : ℓd - 1 < ℓd) (by omega)]
          have hsub_d : phiAux r1 ℓu - phiAux r1 (ℓd - 1) = r1 ^ ℓd * phiAux r1 (ℓu - ℓd) := by
            simpa [Nat.sub_add_cancel hℓd] using phiAux_sub_eq_pow_mul r1 (by omega : ℓd - 1 < ℓu)
          have hpow_d : r1 ^ ℓd = r1 ^ (ℓd - 1) * r1 := by rw [← pow_succ]; congr 1; omega
          rw [show rho1 lam1 mu1 = r1 from rfl, hs_up, phiAux_succ_shift, hsub_d, hpow_d]
          rw [show lam1 * r1 ^ (ℓd - 1) + mu1 * ((r1 ^ (ℓd - 1) * r1 * phiAux r1 (ℓu - ℓd) -
              r1 ^ (ℓd - 1) * r1) / (1 + r1 * phiAux r1 (ℓu - ℓd))) -
              (lam1 + mu1) * (r1 ^ (ℓd - 1) * r1 * phiAux r1 (ℓu - ℓd) /
                (1 + r1 * phiAux r1 (ℓu - ℓd))) =
              (r1 ^ (ℓd - 1) * (lam1 - (mu1 * r1))) / (1 + r1 * phiAux r1 (ℓu - ℓd)) by
            have hnz : 1 + r1 * phiAux r1 (ℓu - ℓd) ≠ 0 := by
              rw [← phiAux_succ_shift]; exact hphi_ne
            field_simp [hnz]; ring, hr1_eq]; ring
        · rw [stationaryWeight_mk1_ge _ _ _ _ (by omega : ℓd ≤ ℓ - 1) (by omega)]
          have hs_dn : phiAux r1 ℓu - phiAux r1 (ℓ - 1 - 1) =
              phiAux r1 ℓu - phiAux r1 (ℓ - 1) + r1 ^ (ℓ - 1) := by
            have h := phiAux_succ r1 (ℓ - 1 - 1); rw [show ℓ - 1 - 1 + 1 = ℓ - 1 by omega] at h
            linarith
          have hpow : r1 ^ ℓ = r1 ^ (ℓ - 1) * r1 := by rw [← pow_succ]; congr 1; omega
          rw [show rho1 lam1 mu1 = r1 from rfl, hs_dn, hs_up, hpow]
          rw [show lam1 * ((phiAux r1 ℓu - phiAux r1 (ℓ - 1) + r1 ^ (ℓ - 1)) /
                phiAux r1 (ℓu - ℓd + 1)) +
              mu1 * ((phiAux r1 ℓu - phiAux r1 (ℓ - 1) - r1 ^ (ℓ - 1) * r1) /
                phiAux r1 (ℓu - ℓd + 1)) -
              (lam1 + mu1) * ((phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1)) =
              (r1 ^ (ℓ - 1) * (lam1 - (mu1 * r1))) / phiAux r1 (ℓu - ℓd + 1) by ring,
            hr1_eq]; ring

private lemma balance_stationaryWeight_two {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (ℓ : ℕ) (hy_ge : ℓd ≤ ℓ) :
    balanceResidual ℓd ℓu lam1 lam2 mu1 mu2
      (stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2) (QueueState.mk2 ℓ hy_ge) = 0 := by
  set r1 := rho1 lam1 mu1; set r2 := rho2 lam2 mu2; set r12 := rho12 lam1 mu2
  have h1r2_ne : 1 - r2 ≠ 0 := (sub_pos.mpr hr2).ne'
  have hr2_eq : mu2 * r2 = lam2 := mul_div_cancel₀ lam2 hmu2.ne'
  have hr12_eq : mu2 * r12 = lam1 := mul_div_cancel₀ lam1 hmu2.ne'
  by_cases hld_eq : ℓ = ℓd
  · subst ℓ
    rw [balanceResidual_ld_two_eq hℓ,
      stationaryWeight_mk2_le _ _ _ _ (by omega : ℓd ≤ ℓd + 1) hℓ,
      stationaryWeight_mk2_le _ _ _ _ le_rfl hℓ.le,
      show rho1 lam1 mu1 = r1 from rfl, show rho2 lam2 mu2 = r2 from rfl,
      show rho12 lam1 mu2 = r12 from rfl,
      show ℓd + 1 - (ℓd - 1) = 2 by omega, show ℓd - (ℓd - 1) = 1 by omega, pow_one,
      div_self h1r2_ne, mul_one,
      show (1 - r2 ^ 2) / (1 - r2) = 1 + r2 by
        rw [show 1 - r2 ^ 2 = (1 + r2) * (1 - r2) by ring, mul_div_cancel_right₀ _ h1r2_ne]]
    calc mu2 * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) * (1 + r2) * r12) -
          (lam2 + mu2) * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) * r12)
        = r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) * r12 * (mu2 * r2 - lam2) := by ring
      _ = 0 := by rw [hr2_eq]; ring
  · have hgt_d : ℓd < ℓ := lt_of_le_of_ne hy_ge (Ne.symm hld_eq)
    by_cases hle : ℓ ≤ ℓu
    · rw [balanceResidual_mk2_interior hgt_d (by omega),
        stationaryWeight_mk2_le _ _ _ _ (by omega : ℓd ≤ ℓ - 1) (by omega),
        stationaryWeight_mk2_le _ _ _ _ hy_ge hle]
      have hup : stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 (ℓ + 1) (by omega)) =
          (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) *
            ((1 - r2 ^ (ℓ - (ℓd - 1) + 1)) / (1 - r2)) * r12 := by
        by_cases hlt_u : ℓ + 1 ≤ ℓu
        · rw [stationaryWeight_mk2_le _ _ _ _ (by omega) hlt_u,
            show ℓ + 1 - (ℓd - 1) = ℓ - (ℓd - 1) + 1 by omega]
        · rw [stationaryWeight_mk2_gt _ _ _ _ (by omega) (Nat.lt_of_not_le hlt_u),
            show ℓ + 1 - (ℓu + 1) = 0 by omega, pow_zero, mul_one,
            show ℓ - (ℓd - 1) + 1 = ℓu - ℓd + 2 by omega]
      rw [show stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2
          (QueueState.mk2 (ℓ + 1) (Nat.le_trans hy_ge (Nat.le_succ _))) = _ from hup,
        show rho1 lam1 mu1 = r1 from rfl, show rho2 lam2 mu2 = r2 from rfl,
        show rho12 lam1 mu2 = r12 from rfl]
      let k := ℓ - ℓd
      have hk0 : ℓ - 1 - (ℓd - 1) = k := by omega
      have hk1 : ℓ - (ℓd - 1) = k + 1 := by omega
      have hk2 : ℓ - (ℓd - 1) + 1 = k + 2 := by omega
      rw [hk2, hk1, hk0, pow_add r2 k 2, pow_add r2 k 1, pow_one]
      rw [show lam2 * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) * ((1 - r2 ^ k) / (1 - r2)) * r12) +
            mu2 * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) *
              ((1 - r2 ^ k * r2 ^ 2) / (1 - r2)) * r12) -
            (lam2 + mu2) * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) *
              ((1 - r2 ^ k * r2) / (1 - r2)) * r12) =
            (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) * r12 * r2 ^ k * (1 - r2) *
              (mu2 * r2 - lam2)) / (1 - r2) by field_simp [h1r2_ne]; ring,
        hr2_eq]; ring
    · have hgt_u : ℓu < ℓ := Nat.lt_of_not_le hle
      by_cases hlu1 : ℓ = ℓu + 1
      · subst ℓ
        rw [balanceResidual_lu_succ_two_eq hℓ,
          stationaryWeight_mk2_le _ _ _ _ hℓ.le le_rfl,
          stationaryWeight_mk2_gt _ _ _ _ (by omega : ℓd ≤ ℓu + 2) (by omega),
          stationaryWeight_mk1_ge _ _ _ _ hℓ.le le_rfl,
          stationaryWeight_mk2_gt _ _ _ _ (by omega : ℓd ≤ ℓu + 1) (by omega),
          show rho1 lam1 mu1 = r1 from rfl, show rho2 lam2 mu2 = r2 from rfl,
          show rho12 lam1 mu2 = r12 from rfl]
        have hs1 : phiAux r1 ℓu - phiAux r1 (ℓu - 1) = r1 ^ ℓu := by
          have h := phiAux_succ r1 (ℓu - 1); rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓu)] at h
          linarith
        have hK1 : ℓu - (ℓd - 1) = ℓu - ℓd + 1 := by omega
        have hK2 : r2 ^ (ℓu - ℓd + 2) = r2 ^ (ℓu - ℓd + 1) * r2 := by
          rw [show ℓu - ℓd + 2 = (ℓu - ℓd + 1) + 1 by omega, pow_succ]
        rw [hs1, show ℓu + 2 - (ℓu + 1) = 1 by omega, show ℓu + 1 - (ℓu + 1) = 0 by omega,
          hK1, hK2, pow_one, pow_zero, mul_one, ← hr12_eq, ← hr2_eq]
        rw [show mu2 * r2 * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) *
                ((1 - r2 ^ (ℓu - ℓd + 1)) / (1 - r2)) * r12) +
              mu2 * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) *
                ((1 - r2 ^ (ℓu - ℓd + 1) * r2) / (1 - r2)) * r12 * r2) +
              mu2 * r12 * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) -
              (mu2 * r2 + mu2) * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) *
                ((1 - r2 ^ (ℓu - ℓd + 1) * r2) / (1 - r2)) * r12) =
              r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) * mu2 * r12 * (-(1 - r2) / (1 - r2) + 1) by
            ring,
          neg_div, div_self h1r2_ne]
        ring
      · rw [balanceResidual_mk2_interior hgt_d hlu1,
          stationaryWeight_mk2_gt _ _ _ _ (by omega : ℓd ≤ ℓ - 1) (by omega),
          stationaryWeight_mk2_gt _ _ _ _ (by omega : ℓd ≤ ℓ + 1) (by omega),
          stationaryWeight_mk2_gt _ _ _ _ hy_ge hgt_u,
          show rho1 lam1 mu1 = r1 from rfl, show rho2 lam2 mu2 = r2 from rfl,
          show rho12 lam1 mu2 = r12 from rfl]
        let m := ℓ - 1 - (ℓu + 1)
        have hm0 : ℓ - 1 - (ℓu + 1) = m := rfl
        have hm1 : ℓ - (ℓu + 1) = m + 1 := by omega
        have hm2 : ℓ + 1 - (ℓu + 1) = m + 2 := by omega
        rw [hm0, hm1, hm2, pow_add r2 m 2, pow_add r2 m 1, pow_one]
        calc lam2 * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) *
              ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * r12 * r2 ^ m) +
              mu2 * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) *
              ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * r12 * (r2 ^ m * r2 ^ 2)) -
              (lam2 + mu2) * (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) *
              ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * r12 * (r2 ^ m * r2))
            = (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) *
                ((1 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2)) * r12 * r2 ^ m) *
                (lam2 - (mu2 * r2) + ((mu2 * r2) - lam2) * r2) := by ring
          _ = 0 := by rw [hr2_eq]; ring

/-- `stationaryWeight` satisfies the global balance equation $\nu Q = 0$. -/
theorem isStationaryBalance_stationaryWeight {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hmu1 : 0 < mu1)
    (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2
      (stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2) := by
  rw [isStationaryBalance_iff_balanceResidual]
  rintro ⟨⟨ℓ, bg⟩, hy⟩
  rcases bg with _ | _
  · exact balance_stationaryWeight_one hℓd hℓ hlam1 hmu1 hmu2 hr2 ℓ
      ((inStateSpace_one ℓd ℓu ℓ).mp hy)
  · exact balance_stationaryWeight_two hℓd hℓ hmu2 hr2 ℓ ((inStateSpace_two ℓd ℓu ℓ).mp hy)

/-- `stationaryPi` satisfies the global balance equation $\pi Q = 0$. -/
theorem isStationaryBalance_stationaryPi {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hmu1 : 0 < mu1)
    (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2
      (stationaryPi ℓd ℓu lam1 lam2 mu1 mu2) := by
  intro y
  have h := (isStationaryBalance_stationaryWeight hℓd hℓ hlam1 hmu1 hmu2 hr2 y).mul_right
    (piZero ℓd ℓu lam1 lam2 mu1 mu2)
  rw [zero_mul] at h
  exact h.congr_fun fun x ↦ by dsimp only [stationaryPi]; ring

/-! ### Uniqueness and necessity of $\rho_2 < 1$ -/

private lemma stationary_tail_ratio {ℓd ℓu : ℕ} (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hmu2 : 0 < mu2) {ν : QueueState ℓd ℓu → ℝ}
    (hbal : IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2 ν) (hsumm : Summable ν) (m : ℕ) :
    ν (QueueState.mk2 (ℓu + 1 + m) (by omega)) =
      (rho2 lam2 mu2) ^ m * ν (QueueState.mk2 (ℓu + 1) (by omega)) := by
  rw [isStationaryBalance_iff_balanceResidual] at hbal
  let f : ℕ → ℝ := fun k ↦ ν (QueueState.mk2 (ℓu + 1 + k) (by omega))
  have hstep : ∀ k : ℕ, mu2 * f (k + 2) - lam2 * f (k + 1) = mu2 * f (k + 1) - lam2 * f k := by
    intro k
    have hk := hbal (QueueState.mk2 (ℓu + 2 + k) (by omega))
    rw [balanceResidual_mk2_interior (by omega : ℓd < ℓu + 2 + k) (by omega)] at hk
    have e1 : (QueueState.mk2 (ℓu + 2 + k - 1) (by omega) : QueueState ℓd ℓu) =
        QueueState.mk2 (ℓu + 1 + k) (by omega) := QueueState.ext (by simp) rfl
    have e2 : (QueueState.mk2 (ℓu + 2 + k + 1) (by omega) : QueueState ℓd ℓu) =
        QueueState.mk2 (ℓu + 1 + (k + 2)) (by omega) := QueueState.ext (by simp; omega) rfl
    have e3 : (QueueState.mk2 (ℓu + 2 + k) (by omega) : QueueState ℓd ℓu) =
        QueueState.mk2 (ℓu + 1 + (k + 1)) (by omega) := QueueState.ext (by simp; omega) rfl
    rw [e1, e2, e3] at hk
    change lam2 * f k + mu2 * f (k + 2) - (lam2 + mu2) * f (k + 1) = 0 at hk
    linarith
  have hconst : ∀ k : ℕ, mu2 * f (k + 1) - lam2 * f k = mu2 * f 1 - lam2 * f 0 := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [hstep k, ih]
  have hf_summ : Summable f := hsumm.comp_injective fun i j hij ↦ by
    have := congrArg QueueState.level hij; simp only [QueueState.mk2_level] at this; omega
  have hf_tends := hf_summ.tendsto_atTop_zero
  have hdiff_tends : Tendsto (fun k ↦ mu2 * f (k + 1) - lam2 * f k) atTop (𝓝 0) := by
    simpa [mul_zero, sub_zero] using
      ((hf_tends.comp (tendsto_add_atTop_nat 1)).const_mul mu2).sub (hf_tends.const_mul lam2)
  have hzero : mu2 * f 1 - lam2 * f 0 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hdiff_tends.congr fun k ↦ hconst k)
  have hrec : ∀ k : ℕ, f (k + 1) = rho2 lam2 mu2 * f k := fun k ↦ by
    have hk := (hconst k).trans hzero; rw [rho2_apply]; field_simp [hmu2.ne']; linarith
  change f m = rho2 lam2 mu2 ^ m * f 0
  induction m with | zero => simp | succ m ih => rw [hrec m, ih, pow_succ']; ring

private lemma stationary_s2_phi {ℓd ℓu : ℕ} (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hmu2 : 0 < mu2) {ν : QueueState ℓd ℓu → ℝ}
    (hbal : IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2 ν) (hsumm : Summable ν) :
    (ν (QueueState.mk2 ℓd le_rfl) = rho12 lam1 mu2 * ν (QueueState.mk1 ℓu le_rfl)) ∧
      (∀ k : ℕ, (hk : k ≤ ℓu - ℓd + 1) →
        ν (QueueState.mk2 (ℓd + k) (by omega)) =
          phiAux (rho2 lam2 mu2) k * rho12 lam1 mu2 * ν (QueueState.mk1 ℓu le_rfl)) := by
  have htail1 := stationary_tail_ratio hℓ hmu2 hbal hsumm 1
  rw [isStationaryBalance_iff_balanceResidual] at hbal
  have hlu1 := hbal (QueueState.mk2 (ℓu + 1) (by omega))
  rw [balanceResidual_lu_succ_two_eq hℓ] at hlu1
  have htail_eq : mu2 * ν (QueueState.mk2 (ℓu + 2) (by omega)) =
      lam2 * ν (QueueState.mk2 (ℓu + 1) (by omega)) := by
    have ht : ν (QueueState.mk2 (ℓu + 2) (by omega)) =
        rho2 lam2 mu2 * ν (QueueState.mk2 (ℓu + 1) (by omega)) := by
      simpa [pow_one, add_assoc] using htail1
    rw [ht, rho2_apply]; field_simp [hmu2.ne']
  have hld := hbal (QueueState.mk2 ℓd le_rfl)
  rw [balanceResidual_ld_two_eq hℓ] at hld
  have hs12_step : ∀ k : ℕ, (hk : k ≤ ℓu - ℓd) →
      mu2 * ν (QueueState.mk2 (ℓd + k + 1) (by omega)) -
        lam2 * ν (QueueState.mk2 (ℓd + k) (by omega)) = mu2 * ν (QueueState.mk2 ℓd le_rfl) := by
    intro k hk
    induction k with
    | zero => simpa using show mu2 * ν (QueueState.mk2 (ℓd + 1) (by omega)) -
        lam2 * ν (QueueState.mk2 ℓd le_rfl) = mu2 * ν (QueueState.mk2 ℓd le_rfl) by linarith
    | succ k ih =>
        have hmid := hbal (QueueState.mk2 (ℓd + k + 1) (by omega))
        rw [balanceResidual_mk2_interior (by omega : ℓd < ℓd + k + 1) (by omega)] at hmid
        have e1 : (QueueState.mk2 (ℓd + k + 1 - 1) (by omega) : QueueState ℓd ℓu) =
            QueueState.mk2 (ℓd + k) (by omega) := QueueState.ext (by simp) rfl
        have e2 : (QueueState.mk2 (ℓd + k + 1 + 1) (by omega) : QueueState ℓd ℓu) =
            QueueState.mk2 (ℓd + (k + 1) + 1) (by omega) := QueueState.ext (by simp; omega) rfl
        have e3 : (QueueState.mk2 (ℓd + k + 1) (by omega) : QueueState ℓd ℓu) =
            QueueState.mk2 (ℓd + (k + 1)) (by omega) := QueueState.ext (by simp; omega) rfl
        rw [e1, e2, e3] at hmid
        have ih' := ih (by omega)
        rw [show (QueueState.mk2 (ℓd + k + 1) (by omega) : QueueState ℓd ℓu) =
            QueueState.mk2 (ℓd + (k + 1)) (by omega) from e3] at ih'
        linarith
  have htop_k := hs12_step (ℓu - ℓd) le_rfl
  have e_lu : (QueueState.mk2 (ℓd + (ℓu - ℓd)) (by omega) : QueueState ℓd ℓu) =
      QueueState.mk2 ℓu (by omega) := QueueState.ext (by simp; omega) rfl
  have e_lu1 : (QueueState.mk2 (ℓd + (ℓu - ℓd) + 1) (by omega) : QueueState ℓd ℓu) =
      QueueState.mk2 (ℓu + 1) (by omega) := QueueState.ext (by simp; omega) rfl
  rw [e_lu, e_lu1] at htop_k
  have h_ld_val : ν (QueueState.mk2 ℓd le_rfl) = rho12 lam1 mu2 * ν (QueueState.mk1 ℓu le_rfl) := by
    rw [rho12_apply]; field_simp [hmu2.ne']; linarith
  refine ⟨h_ld_val, fun k hk ↦ ?_⟩
  induction k with
  | zero => simpa using h_ld_val
  | succ k ih =>
      have hs := hs12_step k (by omega)
      have hsucc : ν (QueueState.mk2 (ℓd + k + 1) (by omega)) =
          rho2 lam2 mu2 * ν (QueueState.mk2 (ℓd + k) (by omega)) +
            ν (QueueState.mk2 ℓd le_rfl) := by
        rw [rho2_apply]; field_simp [hmu2.ne']; linarith
      have hsame : (QueueState.mk2 (ℓd + (k + 1)) (by omega) : QueueState ℓd ℓu) =
          QueueState.mk2 (ℓd + k + 1) (by omega) := QueueState.ext (by simp; omega) rfl
      rw [hsame, hsucc, ih (by omega), h_ld_val, phiAux_succ_shift]; ring

private lemma stationary_s1_phi {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hmu1 : 0 < mu1)
    {ν : QueueState ℓd ℓu → ℝ} (hbal : IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2 ν) :
    (∀ k : ℕ, (hk : k ≤ ℓu - ℓd + 1) →
      (rho1 lam1 mu1) ^ k * ν (QueueState.mk1 (ℓu - k) (by omega)) =
        phiAux (rho1 lam1 mu1) k * ν (QueueState.mk1 ℓu le_rfl)) ∧
      (∀ ℓ : ℕ, (hℓ_lt : ℓ ≤ ℓd - 1) →
        ν (QueueState.mk1 ℓ (by omega)) =
          (rho1 lam1 mu1) ^ ℓ * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) := by
  rw [isStationaryBalance_iff_balanceResidual] at hbal
  set r1 := rho1 lam1 mu1
  have hr1_eq : mu1 * r1 = lam1 := mul_div_cancel₀ lam1 hmu1.ne'
  have hback : ∀ k : ℕ, (hk : k ≤ ℓu - ℓd + 1) →
      r1 ^ k * ν (QueueState.mk1 (ℓu - k) (by omega)) =
        phiAux r1 k * ν (QueueState.mk1 ℓu le_rfl) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk
        rcases k with _ | k
        · simp
        · rcases k with _ | k
          · have hlu := hbal (QueueState.mk1 ℓu le_rfl)
            rw [balanceResidual_lu_one_eq hℓd hℓ] at hlu
            have h1 : r1 * ν (QueueState.mk1 (ℓu - 1) (by omega)) =
                (1 + r1) * ν (QueueState.mk1 ℓu le_rfl) := by
              rw [show r1 = rho1 lam1 mu1 from rfl, rho1_apply]; field_simp [hmu1.ne']; linarith
            simpa [phiAux_succ] using h1
          · set j := ℓu - (k + 1)
            have hmid := hbal (QueueState.mk1 j (by omega))
            rw [balanceResidual_mk1_interior (by omega : 0 < j) (by omega : j < ℓu)
              (by omega : j + 1 ≠ ℓd)] at hmid
            have e_prev : (QueueState.mk1 (j - 1) (by omega) : QueueState ℓd ℓu) =
                QueueState.mk1 (ℓu - (k + 2)) (by omega) := QueueState.ext (by simp [j]; omega) rfl
            have e_next : (QueueState.mk1 (j + 1) (by omega) : QueueState ℓd ℓu) =
                QueueState.mk1 (ℓu - k) (by omega) := QueueState.ext (by simp [j]; omega) rfl
            rw [e_prev, e_next] at hmid
            have ih1 := ih (k + 1) (by omega) (by omega)
            have ih0 := ih k (by omega) (by omega)
            have hdiv : lam1 * ν (QueueState.mk1 (ℓu - (k + 2)) (by omega)) +
                mu1 * ν (QueueState.mk1 (ℓu - k) (by omega)) =
                (lam1 + mu1) * ν (QueueState.mk1 j (by omega)) := by linarith
            have hr_lam : (r1 ^ (k + 1) / mu1) * lam1 = r1 ^ (k + 2) := by
              rw [← hr1_eq, pow_succ]; field_simp [hmu1.ne']; ring
            have hr_mu : (r1 ^ (k + 1) / mu1) * mu1 = r1 ^ (k + 1) := by field_simp [hmu1.ne']
            have hr_lm : (r1 ^ (k + 1) / mu1) * (lam1 + mu1) = (r1 + 1) * r1 ^ (k + 1) := by
              rw [← hr1_eq]; field_simp [hmu1.ne']
            have hstep_mul : r1 ^ (k + 2) * ν (QueueState.mk1 (ℓu - (k + 2)) (by omega)) +
                r1 * (r1 ^ k * ν (QueueState.mk1 (ℓu - k) (by omega))) =
                (r1 + 1) * (r1 ^ (k + 1) * ν (QueueState.mk1 j (by omega))) := by
              calc r1 ^ (k + 2) * ν (QueueState.mk1 (ℓu - (k + 2)) (by omega)) +
                    r1 * (r1 ^ k * ν (QueueState.mk1 (ℓu - k) (by omega)))
                  = (r1 ^ (k + 1) / mu1) * lam1 * ν (QueueState.mk1 (ℓu - (k + 2)) (by omega)) +
                      (r1 ^ (k + 1) / mu1) * mu1 * ν (QueueState.mk1 (ℓu - k) (by omega)) := by
                    rw [hr_lam, hr_mu, pow_succ' r1 k]; ring
                _ = (r1 ^ (k + 1) / mu1) * ((lam1 + mu1) * ν (QueueState.mk1 j (by omega))) := by
                    rw [← hdiv]; ring
                _ = _ := by rw [← mul_assoc, hr_lm]; ring
            rw [ih0, ih1] at hstep_mul
            change r1 ^ (k + 2) * ν (QueueState.mk1 (ℓu - (k + 2)) (by omega)) =
              phiAux r1 (k + 2) * ν (QueueState.mk1 ℓu le_rfl)
            have hrec : (r1 + 1) * phiAux r1 (k + 1) - r1 * phiAux r1 k = phiAux r1 (k + 2) := by
              simpa [Nat.add_sub_cancel] using phiAux_rec_step r1 (Nat.succ_pos k)
            rw [← hrec]; linarith
  refine ⟨hback, fun ℓ hℓ_lt ↦ ?_⟩
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
      rcases ℓ with _ | ℓ
      · simp
      · rcases ℓ with _ | ℓ
        · have h0 := hbal (QueueState.mk1 0 (Nat.zero_le ℓu))
          rw [balanceResidual_zero_one_eq_of_two_le (by omega) hℓ] at h0
          have h1 : ν (QueueState.mk1 1 (by omega)) =
              r1 * ν (QueueState.mk1 0 (Nat.zero_le ℓu)) := by
            rw [show r1 = rho1 lam1 mu1 from rfl, rho1_apply]; field_simp [hmu1.ne']; linarith
          simpa using h1
        · have hmid := hbal (QueueState.mk1 (ℓ + 1) (by omega))
          rw [balanceResidual_mk1_interior (Nat.succ_pos ℓ) (by omega : ℓ + 1 < ℓu)
            (by omega : (ℓ + 1) + 1 ≠ ℓd)] at hmid
          have e_prev : (QueueState.mk1 (ℓ + 1 - 1) (by omega) : QueueState ℓd ℓu) =
              QueueState.mk1 ℓ (by omega) := QueueState.ext (by simp) rfl
          have e_next : (QueueState.mk1 (ℓ + 1 + 1) (by omega) : QueueState ℓd ℓu) =
              QueueState.mk1 (ℓ + 2) (by omega) := QueueState.ext (by simp) rfl
          rw [e_prev, e_next, ih ℓ (by omega) (by omega), ih (ℓ + 1) (by omega) (by omega)] at hmid
          have hsolve : mu1 * ν (QueueState.mk1 (ℓ + 2) (by omega)) =
              mu1 * (r1 ^ (ℓ + 2) * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) := by
            have hh : lam1 * (r1 ^ ℓ * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) +
                mu1 * ν (QueueState.mk1 (ℓ + 2) (by omega)) =
                (lam1 + mu1) * (r1 ^ (ℓ + 1) * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) := by
              linarith
            set B := r1 ^ ℓ * r1 * ν (QueueState.mk1 0 (Nat.zero_le ℓu))
            have hh1 : lam1 * (r1 ^ ℓ * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) = mu1 * B := by
              rw [← hr1_eq]; dsimp [B]; ring
            have hh2 : (lam1 + mu1) * (r1 ^ (ℓ + 1) * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) =
                (mu1 * r1 + mu1) * B := by
              rw [← hr1_eq, pow_succ r1 ℓ]
            have hh3 : mu1 * (r1 ^ (ℓ + 2) * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) =
                mu1 * r1 * B := by
              rw [pow_succ r1 (ℓ + 1), pow_succ r1 ℓ]; dsimp [B]; ring
            rw [hh1, hh2] at hh; rw [hh3]; linarith
          exact mul_left_cancel₀ hmu1.ne' hsolve

private lemma eq_phiAux_of_isStationaryBalance {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2)
    {ν : QueueState ℓd ℓu → ℝ} (hbal : IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2 ν)
    (hsumm : Summable ν) :
    (ν (QueueState.mk1 ℓu le_rfl) =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ν (QueueState.mk1 0 (Nat.zero_le ℓu))) ∧
      (∀ m : ℕ, ν (QueueState.mk2 (ℓu + 1 + m) (by omega)) =
        (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
          phiAux (rho2 lam2 mu2) (ℓu - ℓd + 1) * rho12 lam1 mu2 *
          (rho2 lam2 mu2) ^ m * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) := by
  have ⟨_, hs2⟩ := stationary_s2_phi hℓ hmu2 hbal hsumm
  have ⟨hback, hfwd⟩ := stationary_s1_phi hℓd hℓ hmu1 hbal
  have hlink := hback (ℓu - ℓd + 1) le_rfl
  have e_ld1 : (QueueState.mk1 (ℓu - (ℓu - ℓd + 1)) (by omega) : QueueState ℓd ℓu) =
      QueueState.mk1 (ℓd - 1) (by omega) := QueueState.ext (by simp; omega) rfl
  rw [e_ld1, hfwd (ℓd - 1) le_rfl] at hlink
  have hpow : rho1 lam1 mu1 ^ (ℓu - ℓd + 1) * rho1 lam1 mu1 ^ (ℓd - 1) =
      rho1 lam1 mu1 ^ ℓu := by rw [← pow_add]; congr 1; omega
  have hphi_ne : phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) ≠ 0 :=
    (phiAux_pos (div_pos hlam1 hmu1).le _).ne'
  have hlu : ν (QueueState.mk1 ℓu le_rfl) =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ν (QueueState.mk1 0 (Nat.zero_le ℓu)) := by
    have hmul : phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) * ν (QueueState.mk1 ℓu le_rfl) =
        rho1 lam1 mu1 ^ ℓu * ν (QueueState.mk1 0 (Nat.zero_le ℓu)) := by
      calc phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) * ν (QueueState.mk1 ℓu le_rfl)
          = rho1 lam1 mu1 ^ (ℓu - ℓd + 1) *
              (rho1 lam1 mu1 ^ (ℓd - 1) * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) := hlink.symm
        _ = rho1 lam1 mu1 ^ ℓu * ν (QueueState.mk1 0 (Nat.zero_le ℓu)) := by
              rw [← mul_assoc, hpow]
    field_simp [hphi_ne]; linarith
  refine ⟨hlu, fun m ↦ ?_⟩
  rw [stationary_tail_ratio hℓ hmu2 hbal hsumm m]
  have hs_top := hs2 (ℓu - ℓd + 1) le_rfl
  have e_top : (QueueState.mk2 (ℓd + (ℓu - ℓd + 1)) (by omega) : QueueState ℓd ℓu) =
      QueueState.mk2 (ℓu + 1) (by omega) := QueueState.ext (by simp; omega) rfl
  rw [e_top, hlu] at hs_top; rw [hs_top]; ring

/-- Any summable solution $\nu$ of the global balance equations $\nu Q = 0$ is a scalar multiple
$\nu(0, 1) \cdot \mathrm{stationaryWeight}$ of `stationaryWeight`. -/
theorem eq_mul_stationaryWeight_of_isStationaryBalance {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    {ν : QueueState ℓd ℓu → ℝ} (hbal : IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2 ν)
    (hsumm : Summable ν) (x : QueueState ℓd ℓu) :
    ν x = stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 x * ν (QueueState.mk1 0 (Nat.zero_le ℓu)) := by
  have hr1_pos : 0 < rho1 lam1 mu1 := div_pos hlam1 hmu1
  have hr2_ne : rho2 lam2 mu2 ≠ 1 := hr2.ne
  have ⟨_, hs2⟩ := stationary_s2_phi hℓ hmu2 hbal hsumm
  have ⟨hback, hfwd⟩ := stationary_s1_phi hℓd hℓ hmu1 hbal
  have ⟨hlu, htail⟩ := eq_phiAux_of_isStationaryBalance hℓd hℓ hlam1 hmu1 hmu2 hbal hsumm
  rcases x with ⟨⟨ℓ, bg⟩, hx⟩
  rcases bg with _ | _
  · have hle : ℓ ≤ ℓu := (inStateSpace_one ℓd ℓu ℓ).mp hx
    change ν (QueueState.mk1 ℓ hle) =
      stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk1 ℓ hle) *
        ν (QueueState.mk1 0 (Nat.zero_le ℓu))
    by_cases hlt : ℓ < ℓd
    · rw [stationaryWeight_mk1_lt _ _ _ _ hlt hle, hfwd ℓ (by omega)]
    · rw [stationaryWeight_mk1_ge _ _ _ _ (Nat.le_of_not_lt hlt) hle]
      have hk := hback (ℓu - ℓ) (by omega)
      have e_lk : (QueueState.mk1 (ℓu - (ℓu - ℓ)) (by omega) : QueueState ℓd ℓu) =
          QueueState.mk1 ℓ hle := QueueState.ext (by simp; omega) rfl
      rw [e_lk, hlu] at hk
      have hsub : phiAux (rho1 lam1 mu1) ℓu - phiAux (rho1 lam1 mu1) (ℓ - 1) =
          rho1 lam1 mu1 ^ ℓ * phiAux (rho1 lam1 mu1) (ℓu - ℓ) := by
        have h := phiAux_sub_eq_pow_mul (rho1 lam1 mu1) (by omega : ℓ - 1 < ℓu)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at h
      have hpow : rho1 lam1 mu1 ^ (ℓu - ℓ) * rho1 lam1 mu1 ^ ℓ = rho1 lam1 mu1 ^ ℓu := by
        rw [← pow_add]; congr 1; omega
      rw [hsub]
      apply mul_left_cancel₀ (pow_pos hr1_pos (ℓu - ℓ)).ne'
      calc rho1 lam1 mu1 ^ (ℓu - ℓ) * ν (QueueState.mk1 ℓ hle)
          = phiAux (rho1 lam1 mu1) (ℓu - ℓ) *
              ((rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
                ν (QueueState.mk1 0 (Nat.zero_le ℓu))) := hk
        _ = ((rho1 lam1 mu1 ^ (ℓu - ℓ) * rho1 lam1 mu1 ^ ℓ) *
              phiAux (rho1 lam1 mu1) (ℓu - ℓ) /
              phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
              ν (QueueState.mk1 0 (Nat.zero_le ℓu)) := by rw [hpow]; ring
        _ = _ := by ring
  · have hge : ℓd ≤ ℓ := (inStateSpace_two ℓd ℓu ℓ).mp hx
    change ν (QueueState.mk2 ℓ hge) =
      stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 (QueueState.mk2 ℓ hge) *
        ν (QueueState.mk1 0 (Nat.zero_le ℓu))
    by_cases hle : ℓ ≤ ℓu
    · rw [stationaryWeight_mk2_le _ _ _ _ hge hle]
      have hk := hs2 (ℓ - ℓd) (by omega)
      have e_lk : (QueueState.mk2 (ℓd + (ℓ - ℓd)) (by omega) : QueueState ℓd ℓu) =
          QueueState.mk2 ℓ hge := QueueState.ext (by simp; omega) rfl
      rw [e_lk, hlu, phiAux_ne_one_eq hr2_ne, show ℓ - ℓd + 1 = ℓ - (ℓd - 1) by omega] at hk
      rw [hk]; ring
    · rw [stationaryWeight_mk2_gt _ _ _ _ hge (Nat.lt_of_not_le hle)]
      have hm := htail (ℓ - (ℓu + 1))
      have e_m : (QueueState.mk2 (ℓu + 1 + (ℓ - (ℓu + 1))) (by omega) : QueueState ℓd ℓu) =
          QueueState.mk2 ℓ hge := QueueState.ext (by simp; omega) rfl
      rw [e_m, phiAux_ne_one_eq hr2_ne, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega] at hm
      rw [hm]

/-- Uniqueness of the stationary probability distribution whenever $\rho_2 < 1$. -/
theorem stationaryPi_unique {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    {ν : QueueState ℓd ℓu → ℝ} (hsum : HasSum ν 1)
    (hbal : IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2 ν) :
    ν = stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 := by
  have heq : ∀ x, ν x = stationaryWeight ℓd ℓu lam1 lam2 mu1 mu2 x *
      ν (QueueState.mk1 0 (Nat.zero_le ℓu)) :=
    eq_mul_stationaryWeight_of_isStationaryBalance hℓd hℓ hlam1 hmu1 hmu2 hr2 hbal hsum.summable
  have hsum_eq : HasSum ν
      (stationaryNormSum ℓd ℓu lam1 lam2 mu1 mu2 * ν (QueueState.mk1 0 (Nat.zero_le ℓu))) :=
    ((hasSum_stationaryWeight hℓd hℓ hlam2 hmu2 hr2).mul_right
      (ν (QueueState.mk1 0 (Nat.zero_le ℓu)))).congr_fun fun x ↦ heq x
  have hpi0 : ν (QueueState.mk1 0 (Nat.zero_le ℓu)) = piZero ℓd ℓu lam1 lam2 mu1 mu2 :=
    eq_inv_of_mul_eq_one_right (hsum_eq.unique hsum)
  ext x; rw [heq x, hpi0, stationaryPi_def]

/-- Necessary and sufficient stability condition: a stationary probability distribution exists on
`QueueState ℓd ℓu` if and only if $\rho_2 < 1$. -/
theorem exists_stationary_distribution_iff {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) :
    (∃ ν : QueueState ℓd ℓu → ℝ, (∀ x, 0 ≤ ν x) ∧ HasSum ν 1 ∧
      IsStationaryBalance ℓd ℓu lam1 lam2 mu1 mu2 ν) ↔
      rho2 lam2 mu2 < 1 := by
  constructor
  · rintro ⟨ν, hnn, hsum, hbal⟩
    have hr1_pos : 0 < rho1 lam1 mu1 := div_pos hlam1 hmu1
    have hr2_pos : 0 < rho2 lam2 mu2 := div_pos hlam2 hmu2
    have hr12_pos : 0 < rho12 lam1 mu2 := div_pos hlam1 hmu2
    have ⟨hlu, htail⟩ := eq_phiAux_of_isStationaryBalance hℓd hℓ hlam1 hmu1 hmu2 hbal hsum.summable
    have h0_pos : 0 < ν (QueueState.mk1 0 (Nat.zero_le ℓu)) := by
      by_contra hle0
      have h0 : ν (QueueState.mk1 0 (Nat.zero_le ℓu)) = 0 := le_antisymm (not_lt.mp hle0) (hnn _)
      have ⟨hback, hfwd⟩ := stationary_s1_phi hℓd hℓ hmu1 hbal
      have ⟨_, hs2⟩ := stationary_s2_phi hℓ hmu2 hbal hsum.summable
      have hlu0 : ν (QueueState.mk1 ℓu le_rfl) = 0 := by simp [hlu, h0]
      have hν_zero : ∀ x, ν x = 0 := fun x ↦ by
        rcases x with ⟨⟨ℓ, bg⟩, hx⟩
        rcases bg with _ | _
        · have hle : ℓ ≤ ℓu := (inStateSpace_one ℓd ℓu ℓ).mp hx
          change ν (QueueState.mk1 ℓ hle) = 0
          by_cases hlt : ℓ < ℓd
          · simp [hfwd ℓ (by omega), h0]
          · have hk := hback (ℓu - ℓ) (by omega)
            have e_lk : (QueueState.mk1 (ℓu - (ℓu - ℓ)) (by omega) : QueueState ℓd ℓu) =
                QueueState.mk1 ℓ hle := QueueState.ext (by simp; omega) rfl
            rw [e_lk, hlu0, mul_zero] at hk
            exact (mul_eq_zero.mp hk).resolve_left (pow_pos hr1_pos _).ne'
        · have hge : ℓd ≤ ℓ := (inStateSpace_two ℓd ℓu ℓ).mp hx
          change ν (QueueState.mk2 ℓ hge) = 0
          by_cases hle : ℓ ≤ ℓu
          · have hk := hs2 (ℓ - ℓd) (by omega)
            have e_lk : (QueueState.mk2 (ℓd + (ℓ - ℓd)) (by omega) : QueueState ℓd ℓu) =
                QueueState.mk2 ℓ hge := QueueState.ext (by simp; omega) rfl
            rw [e_lk, hlu0, mul_zero] at hk; exact hk
          · have hm := htail (ℓ - (ℓu + 1))
            have e_m : (QueueState.mk2 (ℓu + 1 + (ℓ - (ℓu + 1))) (by omega) : QueueState ℓd ℓu) =
                QueueState.mk2 ℓ hge := QueueState.ext (by simp; omega) rfl
            rw [e_m, h0, mul_zero] at hm; exact hm
      have hzero_sum : HasSum ν 0 :=
        (hasSum_zero : HasSum (fun _ : QueueState ℓd ℓu ↦ (0 : ℝ)) 0).congr_fun hν_zero
      exact zero_ne_one (hzero_sum.unique hsum)
    let c := (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
      phiAux (rho2 lam2 mu2) (ℓu - ℓd + 1) * rho12 lam1 mu2 *
      ν (QueueState.mk1 0 (Nat.zero_le ℓu))
    have hcoeff_pos : 0 < c := by
      have h1 := div_pos (pow_pos hr1_pos ℓu) (phiAux_pos hr1_pos.le (ℓu - ℓd + 1))
      have h2 := phiAux_pos hr2_pos.le (ℓu - ℓd + 1)
      positivity
    have htail_summ := (summable_queueState_iff hℓ.le ν).mp hsum.summable
    have hgeom_summ : Summable (fun m : ℕ ↦ rho2 lam2 mu2 ^ m) := by
      have hsm : Summable (fun m : ℕ ↦ c * rho2 lam2 mu2 ^ m) :=
        htail_summ.congr fun m ↦ by rw [htail m]; dsimp only [c]; ring
      refine (hsm.mul_left c⁻¹).congr fun m ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hcoeff_pos.ne', one_mul]
    have hnorm := summable_geometric_iff_norm_lt_one.mp hgeom_summ
    rwa [Real.norm_of_nonneg hr2_pos.le] at hnorm
  · intro hr2
    exact ⟨stationaryPi ℓd ℓu lam1 lam2 mu1 mu2,
      stationaryPi_nonneg hℓd hlam1 hlam2 hmu1 hmu2 hr2,
      hasSum_stationaryPi hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2,
      isStationaryBalance_stationaryPi hℓd hℓ hlam1 hmu1 hmu2 hr2⟩

/-! ### Closed-form expressions -/

private lemma r1_top_ratio_eq (ℓd ℓu : ℕ) (r1 : ℝ) :
    r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) =
      if r1 ≠ 1 then (r1 ^ ℓu - r1 ^ (ℓu + 1)) / (1 - r1 ^ (ℓu - ℓd + 2))
      else 1 / ((ℓu - ℓd + 2 : ℕ) : ℝ) := by
  by_cases hr1 : r1 = 1
  · rw [ite_eq_right (not_not.mpr hr1), hr1, one_pow, phiAux_one_eq]; congr 1; push_cast; ring
  · rw [ite_eq_left hr1, phiAux_ne_one_eq hr1, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega,
      div_div_eq_mul_div, pow_succ]; ring

/-- Closed-form expression for `stationaryPi` on $S_{2,1}$, separating $\rho_1 \neq 1$ and
$\rho_1 = 1$. -/
theorem stationaryPi_S21_eq {ℓd ℓu : ℕ} (hℓd : 0 < ℓd)
    (lam1 lam2 mu1 mu2 : ℝ) {x : QueueState ℓd ℓu} (hx : x ∈ S21Set ℓd ℓu) :
    stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x =
      (if rho1 lam1 mu1 ≠ 1 then
        (rho1 lam1 mu1 ^ x.level - rho1 lam1 mu1 ^ (ℓu + 1)) /
          (1 - rho1 lam1 mu1 ^ (ℓu - ℓd + 2))
      else
        ((ℓu + 1 - x.level : ℕ) : ℝ) / ((ℓu - ℓd + 2 : ℕ) : ℝ)) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [mem_S21Set] at hx
  have hle : x.level ≤ ℓu := by
    rcases x.2 with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact h1
    · exact absurd (hx.1.symm.trans h2) (by decide)
  have hx_eq : x = QueueState.mk1 x.level hle := QueueState.ext rfl hx.1
  rw [hx_eq, stationaryPi_mk1_ge lam1 lam2 mu1 mu2 hx.2 hle, QueueState.mk1_level]
  congr 1
  set r1 := rho1 lam1 mu1
  by_cases hr1 : r1 = 1
  · rw [ite_eq_right (not_not.mpr hr1), hr1, phiAux_one_eq, phiAux_one_eq, phiAux_one_eq,
      show ((x.level - 1 : ℕ) : ℝ) + 1 = (x.level : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
      show ((ℓu - ℓd + 1 : ℕ) : ℝ) + 1 = ((ℓu - ℓd + 2 : ℕ) : ℝ) by push_cast; ring,
      show ((ℓu + 1 - x.level : ℕ) : ℝ) = (ℓu : ℝ) + 1 - (x.level : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]]
  · rw [ite_eq_left hr1, phiAux_ne_one_eq hr1, phiAux_ne_one_eq hr1, phiAux_ne_one_eq hr1,
      show x.level - 1 + 1 = x.level by omega, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega]
    field_simp [sub_ne_zero.mpr (Ne.symm hr1)]; ring

/-- Closed-form expression for `stationaryPi` on $S_{1,2}$, separating $\rho_1 \neq 1$ and
$\rho_1 = 1$. -/
theorem stationaryPi_S12_eq {ℓd ℓu : ℕ}
    (lam1 lam2 mu1 mu2 : ℝ) {x : QueueState ℓd ℓu} (hx : x ∈ S12Set ℓd ℓu) :
    stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x =
      (if rho1 lam1 mu1 ≠ 1 then
        (rho1 lam1 mu1 ^ ℓu - rho1 lam1 mu1 ^ (ℓu + 1)) /
          (1 - rho1 lam1 mu1 ^ (ℓu - ℓd + 2))
      else
        1 / ((ℓu - ℓd + 2 : ℕ) : ℝ)) *
        ((1 - rho2 lam2 mu2 ^ (x.level - (ℓd - 1))) / (1 - rho2 lam2 mu2)) *
        rho12 lam1 mu2 * piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [mem_S12Set] at hx
  have hge : ℓd ≤ x.level := by
    rcases x.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd (hx.1.symm.trans h1) (by decide)
    · exact h2
  have hx_eq : x = QueueState.mk2 x.level hge := QueueState.ext rfl hx.1
  rw [hx_eq, stationaryPi_mk2_le lam1 lam2 mu1 mu2 hge hx.2, QueueState.mk2_level,
    r1_top_ratio_eq]

/-- Closed-form expression for `stationaryPi` on $S_{2,2}$ with exact geometric exponents
$\ell_u - \ell_d + 2$ and $\ell - (\ell_u + 1)$. -/
theorem stationaryPi_S22_eq {ℓd ℓu : ℕ}
    (lam1 lam2 mu1 mu2 : ℝ) {x : QueueState ℓd ℓu} (hx : x ∈ S22Set ℓd ℓu) :
    stationaryPi ℓd ℓu lam1 lam2 mu1 mu2 x =
      (if rho1 lam1 mu1 ≠ 1 then
        (rho1 lam1 mu1 ^ ℓu - rho1 lam1 mu1 ^ (ℓu + 1)) /
          (1 - rho1 lam1 mu1 ^ (ℓu - ℓd + 2))
      else
        1 / ((ℓu - ℓd + 2 : ℕ) : ℝ)) *
        ((1 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2)) / (1 - rho2 lam2 mu2)) *
        rho12 lam1 mu2 * rho2 lam2 mu2 ^ (x.level - (ℓu + 1)) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [mem_S22Set] at hx
  have hge : ℓd ≤ x.level := by
    rcases x.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd (hx.1.symm.trans h1) (by decide)
    · exact h2
  have hx_eq : x = QueueState.mk2 x.level hge := QueueState.ext rfl hx.1
  rw [hx_eq, stationaryPi_mk2_gt lam1 lam2 mu1 mu2 hge hx.2, QueueState.mk2_level,
    r1_top_ratio_eq]

/-- Closed-form expression for the boundary stationary probability $\pi(0, 1)$, separating
$\rho_1 \neq 1$ and $\rho_1 = 1$. -/
theorem piZero_eq_closed {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1)
    (hmu1 : 0 < mu1) (hr2 : rho2 lam2 mu2 < 1) :
    piZero ℓd ℓu lam1 lam2 mu1 mu2 =
      let r1 := rho1 lam1 mu1; let r2 := rho2 lam2 mu2; let r12 := rho12 lam1 mu2
      let k := ((ℓu - ℓd : ℕ) : ℝ) + 2
      if r1 ≠ 1 then
        (1 / (1 - r1) - r1 ^ (ℓu + 1) * k / (1 - r1 ^ (ℓu - ℓd + 2)) +
          r12 * (r1 ^ ℓu - r1 ^ (ℓu + 1)) * k /
            ((1 - r1 ^ (ℓu - ℓd + 2)) * (1 - r2)))⁻¹
      else
        (((ℓu : ℝ) + (ℓd : ℝ) + 1) / 2 + r12 / (1 - r2))⁻¹ := by
  rw [piZero_def, stationaryNormSum_def]
  dsimp only
  set r1 := rho1 lam1 mu1; set r2 := rho2 lam2 mu2; set r12 := rho12 lam1 mu2
  by_cases hr1 : r1 = 1
  · rw [ite_eq_right (not_not.mpr hr1), hr1]
    congr 1
    have hsum_terms : ∑ ℓ ∈ Icc ℓd ℓu,
        (phiAux 1 ℓu - phiAux 1 (ℓ - 1)) / phiAux 1 (ℓu - ℓd + 1) =
        (((ℓu - ℓd : ℕ) : ℝ) + 1) / 2 := by
      have hcongr : ∀ ℓ ∈ Icc ℓd ℓu,
          (phiAux 1 ℓu - phiAux 1 (ℓ - 1)) / phiAux 1 (ℓu - ℓd + 1) =
            (((ℓu : ℝ) + 1) - (ℓ : ℝ)) / (((ℓu - ℓd : ℕ) : ℝ) + 2) := fun ℓ hmem ↦ by
        have hmem' := mem_Icc.mp hmem
        rw [phiAux_one_eq, phiAux_one_eq, phiAux_one_eq, Nat.cast_sub (by omega : 1 ≤ ℓ),
          Nat.cast_one,
          show ((ℓu - ℓd + 1 : ℕ) : ℝ) + 1 = ((ℓu - ℓd : ℕ) : ℝ) + 2 by push_cast; ring]
        ring
      rw [sum_congr rfl hcongr, ← sum_div, sum_Icc_linear ℓd ℓu hℓ.le]
      have hk_pos : (0 : ℝ) < ((ℓu - ℓd : ℕ) : ℝ) + 2 := by positivity
      field_simp [hk_pos.ne']
    have hk_ne : ((ℓu - ℓd : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have h1r2_ne : 1 - r2 ≠ 0 := (sub_pos.mpr hr2).ne'
    rw [hsum_terms, phiAux_one_eq, phiAux_one_eq,
      show ((ℓd - 1 : ℕ) : ℝ) + 1 = (ℓd : ℝ) by rw [Nat.cast_sub hℓd, Nat.cast_one]; ring,
      show ((ℓu - ℓd + 1 : ℕ) : ℝ) + 1 = ((ℓu - ℓd : ℕ) : ℝ) + 2 by push_cast; ring,
      one_pow, mul_one]
    field_simp [hk_ne, h1r2_ne]; rw [Nat.cast_sub hℓ.le]; ring
  · rw [ite_eq_left hr1]
    congr 1
    have hr1_pos : 0 < r1 := div_pos hlam1 hmu1
    have h1r1 : 1 - r1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have h1r2 : 1 - r2 ≠ 0 := (sub_pos.mpr hr2).ne'
    have hpow_ne : 1 - r1 ^ (ℓu - ℓd + 2) ≠ 0 := fun heq ↦ by
      have h1 : r1 ^ (ℓu - ℓd + 2) = 1 := (sub_eq_zero.mp heq).symm
      rcases lt_or_gt_of_ne hr1 with hlt | hgt
      · exact (pow_lt_one₀ hr1_pos.le hlt (by omega)).ne h1
      · exact (one_lt_pow₀ hgt (by omega)).ne' h1
    have hexp_d : ℓd - 1 + 1 = ℓd := by omega
    have hsum_terms : ∑ ℓ ∈ Icc ℓd ℓu,
        (phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1) =
        ((r1 ^ ℓd - r1 ^ (ℓu + 1)) / (1 - r1) -
          (((ℓu - ℓd : ℕ) : ℝ) + 1) * r1 ^ (ℓu + 1)) / (1 - r1 ^ (ℓu - ℓd + 2)) := by
      have hcongr : ∀ ℓ ∈ Icc ℓd ℓu,
          (phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1) =
            (r1 ^ ℓ - r1 ^ (ℓu + 1)) / (1 - r1 ^ (ℓu - ℓd + 2)) := fun ℓ hmem ↦ by
        have hmem' := mem_Icc.mp hmem
        rw [phiAux_ne_one_eq hr1, phiAux_ne_one_eq hr1, phiAux_ne_one_eq hr1,
          show ℓ - 1 + 1 = ℓ by omega, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega]
        field_simp [h1r1]; ring
      have hgeom_icc : ∑ ℓ ∈ Icc ℓd ℓu, r1 ^ ℓ = (r1 ^ ℓd - r1 ^ (ℓu + 1)) / (1 - r1) := by
        have hsub := phiAux_sub_eq_sum (r := r1) (k := ℓd - 1) (i := ℓu) (by omega)
        have hIoc : Ioc (ℓd - 1) ℓu = Icc ℓd ℓu := by
          ext ℓ; simp only [mem_Ioc, mem_Icc]; omega
        rw [hIoc, phiAux_ne_one_eq hr1, phiAux_ne_one_eq hr1, hexp_d] at hsub; rw [← hsub]; ring
      have hcard : (#(Icc ℓd ℓu) : ℝ) = ((ℓu - ℓd : ℕ) : ℝ) + 1 := by
        rw [Nat.card_Icc]; norm_cast; omega
      rw [sum_congr rfl hcongr, ← sum_div, sum_sub_distrib, hgeom_icc, sum_const, nsmul_eq_mul,
        hcard]
    have hpow_merge : r1 ^ ℓd * r1 ^ (ℓu - ℓd + 2) = r1 ^ (ℓu + 2) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (r12 * r1 ^ ℓu * (((ℓu - ℓd : ℕ) : ℝ) + 2)) /
        (((1 - r1 ^ (ℓu - ℓd + 2)) / (1 - r1)) * (1 - r2)) =
        r12 * (r1 ^ ℓu - r1 ^ (ℓu + 1)) * (((ℓu - ℓd : ℕ) : ℝ) + 2) /
          ((1 - r1 ^ (ℓu - ℓd + 2)) * (1 - r2)) := by
      rw [pow_succ r1 ℓu]; field_simp [h1r1, h1r2, hpow_ne]
    rw [hsum_terms, phiAux_ne_one_eq hr1, phiAux_ne_one_eq hr1, hexp_d,
      show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega, h3]
    congr 1
    field_simp [h1r1, hpow_ne]
    have hnum : (1 - r1 ^ ℓd) * (1 - r1 ^ (ℓu - ℓd + 2)) +
        (r1 ^ ℓd - r1 ^ (ℓu + 1) - (1 - r1) * r1 ^ (ℓu + 1) * (((ℓu - ℓd : ℕ) : ℝ) + 1)) =
        1 - r1 ^ (ℓu - ℓd + 2) + r1 ^ ℓd * r1 ^ (ℓu - ℓd + 2) - r1 ^ (ℓu + 1) -
          (1 - r1) * r1 ^ (ℓu + 1) * (((ℓu - ℓd : ℕ) : ℝ) + 1) := by ring
    rw [hnum, hpow_merge, pow_succ r1 (ℓu + 1)]; ring

end Papers.arxiv_2601_02705

