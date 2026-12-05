module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Gates, "Finite-Resolution
   Information from Collision Statistics", arXiv:2606.01218 (v1),
   https://arxiv.org/abs/2606.01218v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01218.Preliminaries

import PaperLib.InformationTheory.Renyi.Entropy
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Collision Order as a Resolution Parameter and Non-Identifiability from Finite Collision Moments

Formalization under standard Lean axioms of Section 5, Section 6, the concentration-filter
diagnostics of Section 7.3, and the Simpson/Hill diversity identities of
Section 8 of Alexander J. Gates, *Finite-Resolution Information from
Collision Statistics*, `arXiv:2606.01218v1`.

## Main declarations

- **Convergence toward the largest probability (§5.1, Lemma 1 `\label{lem:ck-root}`)**:
  `maxProb_rpow_le_collisionProb`, `collisionProb_le_card_mul_maxProb_rpow`,
  `maxProb_le_collisionProb_rpow_inv`, `collisionProb_rpow_inv_le`,
  `tendsto_collisionProb_rpow_inv_atTop`, `tendsto_collisionProb_rpow_inv_natCast_atTop`,
  `tendsto_renyiEntropy_natCast_atTop`.
- **Tail suppression (§5.2, Lemma 2 `\label{lem:tail-suppression}`)**:
  `topCollisionRatio`, `topCollisionRatio_def`, `topCollisionRatio_nonneg`,
  `topCollisionRatio_le_one`, `one_sub_topCollisionRatio_eq`, `one_sub_topCollisionRatio_le`,
  `tendsto_one_sub_topCollisionRatio_zero`, `pmfTopCollisionRatio`, `pmfTopCollisionRatio_def`,
  `pmfTopCollisionRatio_eq_div_collisionProb`, `one_sub_pmfTopCollisionRatio_le`,
  `tendsto_one_sub_pmfTopCollisionRatio_zero`.
- **Effective support, concentration filter, and Simpson diversity (§5.3, §7.3, §8)**:
  `effectiveSupport`, `effectiveSupport_def`, `effectiveSupport_pos`, `one_le_effectiveSupport`,
  `effectiveSupport_one`, `effectiveSupport_of_ne_one`, `effectiveSupport_two`,
  `effectiveSupport_map_equiv`, `tendsto_effectiveSupport_one`, `tendsto_effectiveSupport_atTop`,
  `tendsto_effectiveSupport_natCast_atTop`, `antitoneOn_renyiEntropy`,
  `antitoneOn_effectiveSupport`, `collisionStateWeight`, `collisionStateWeight_def`,
  `collisionStateWeight_nonneg`, `sum_collisionStateWeight`, `collisionStateWeight_le_one`,
  `effectiveContributingStates`, `effectiveContributingStates_def`,
  `effectiveContributingStates_eq_sq_div`, `effectiveContributingStates_pos`,
  `effectiveContributingStates_uniformFintype`, `tendsto_effectiveContributingStates_atTop`,
  `tendsto_effectiveContributingStates_natCast_atTop`,
  `tendsto_effectiveContributingStates_one_of_unique_max`, `simpsonDiversity`,
  `simpsonDiversity_def`, `simpsonDiversity_nonneg`, `simpsonDiversity_lt_one`,
  `effectiveSupport_two_eq_inv_one_sub_simpsonDiversity`,
  `renyiEntropy_two_eq_log_effectiveSupport_two`.
- **Non-identifiability from finite collision moments and full moment recovery (§6)**:
  `exampleDistP`, `exampleDistQ`, `collisionProb_two_exampleDistP`,
  `collisionProb_two_exampleDistQ`, `collisionProb_two_exampleDistP_eq_Q`,
  `shannonEntropy_exampleDistP`, `shannonEntropy_exampleDistQ`, `shannonEntropy_exampleDistP_ne_Q`,
  `collisionProb_three_exampleDistP`, `collisionProb_three_exampleDistQ`,
  `collisionProb_three_exampleDistP_ne_Q`, `maxProb_exampleDistQ`,
  `tendsto_effectiveContributingStates_exampleDistQ`,
  `tendsto_effectiveContributingStates_natCast_exampleDistQ`, `esymm_eq_of_sum_pow_eq`,
  `sum_pow_eq_of_esymm_eq`, `prod_X_sub_C_eq_of_collisionProb_eq`,
  `multiset_toReal_eq_of_collisionProb_eq`, `multiset_toReal_eq_of_collisionProb_Icc_two_eq`,
  `shannonEntropy_eq_of_collisionProb_eq`, `shannonEntropy_eq_of_collisionProb_Icc_two_eq`,
  `collisionProb_eq_of_collisionProb_Icc_two_eq`,
  `exists_interior_pmf_collisionProb_eq_and_shannonEntropy_ne`,
  `exists_pmf_collisionProb_eq_and_shannonEntropy_ne`,
  `not_exists_shannonEntropy_from_collisionProb`.

## Source correspondence

- `Gates_collisionapprox_05_08_26.tex`:
  - Section 5 (`\label{sec:resolution}`, lines 1308–1518, Lemmas 1–2):
    `maxProb_rpow_le_collisionProb` through `antitoneOn_effectiveSupport`.
  - Section 6 (`\label{sec:nonidentifiability}`, lines 1522–1814, Theorem 2):
    `exampleDistP` through `not_exists_shannonEntropy_from_collisionProb`.
  - Section 7.3 (`\label{sec:collision-resolution-experiment}`, lines 1974–2037):
    `collisionStateWeight` through `tendsto_effectiveContributingStates_one_of_unique_max`, plus
    the concrete collapse witness `tendsto_effectiveContributingStates_exampleDistQ`.
  - Section 8 (`\label{sec:discussion}`, lines 2118–2126):
    `simpsonDiversity` through `renyiEntropy_two_eq_log_effectiveSupport_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2606_01218

variable {X X' : Type*}

/-! ### 1. Convergence Toward the Largest Probability (§5.1, Lemma 1) -/

section RootConvergence

private lemma pmf_toReal_nonneg' (P : PMF X) (x : X) : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg

/-- For $\alpha > 0$, the maximum state probability raised to power $\alpha$ is bounded above by
the order-$\alpha$ collision probability: $p_{\max}^\alpha \le C_\alpha(P)$. -/
theorem maxProb_rpow_le_collisionProb [Fintype X] {α : ℝ} (hα : 0 < α) (P : PMF X) :
    maxProb P ^ α ≤ collisionProb α P := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_maxProb P
  refine (Real.rpow_le_rpow (maxProb_pos P).le hx₀.ge hα.le).trans ?_
  rw [collisionProb_def]
  exact Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg (pmf_toReal_nonneg' P x) α)
    (Finset.mem_univ x₀)

/-- For $\alpha > 0$, the order-$\alpha$ collision probability is bounded above by the alphabet
size times $p_{\max}^\alpha$: $C_\alpha(P) \le |X| \, p_{\max}^\alpha$. -/
theorem collisionProb_le_card_mul_maxProb_rpow [Fintype X] {α : ℝ} (hα : 0 < α) (P : PMF X) :
    collisionProb α P ≤ (Fintype.card X : ℝ) * maxProb P ^ α := by
  rw [collisionProb_def]
  refine (Finset.sum_le_sum fun x _ ↦
    Real.rpow_le_rpow (pmf_toReal_nonneg' P x) (le_maxProb P x) hα.le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Lower bound on the $\alpha$-th root of the collision probability for $\alpha > 0$:
$p_{\max} \le C_\alpha(P)^{1/\alpha}$. -/
theorem maxProb_le_collisionProb_rpow_inv [Fintype X] {α : ℝ} (hα : 0 < α) (P : PMF X) :
    maxProb P ≤ collisionProb α P ^ (1 / α) := by
  have hm : 0 ≤ maxProb P := (maxProb_pos P).le
  have h1 : (maxProb P ^ α) ^ (1 / α) ≤ collisionProb α P ^ (1 / α) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hm α) (maxProb_rpow_le_collisionProb hα P)
      (one_div_nonneg.mpr hα.le)
  rwa [← Real.rpow_mul hm, mul_one_div_cancel hα.ne', Real.rpow_one] at h1

/-- Upper bound on the $\alpha$-th root of the collision probability for $\alpha > 0$:
$C_\alpha(P)^{1/\alpha} \le |X|^{1/\alpha} p_{\max}$. -/
theorem collisionProb_rpow_inv_le [Fintype X] {α : ℝ} (hα : 0 < α) (P : PMF X) :
    collisionProb α P ^ (1 / α) ≤ (Fintype.card X : ℝ) ^ (1 / α) * maxProb P := by
  have hm : 0 ≤ maxProb P := (maxProb_pos P).le
  have h1 : collisionProb α P ^ (1 / α) ≤ ((Fintype.card X : ℝ) * maxProb P ^ α) ^ (1 / α) :=
    Real.rpow_le_rpow (collisionProb_nonneg α P) (collisionProb_le_card_mul_maxProb_rpow hα P)
      (one_div_nonneg.mpr hα.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hm α), ← Real.rpow_mul hm,
    mul_one_div_cancel hα.ne', Real.rpow_one] at h1
  exact h1

/-- Convergence of the $\alpha$-th root of the collision probability to the maximum state
probability as $\alpha \to \infty$: $\lim_{\alpha \to \infty} C_\alpha(P)^{1/\alpha} = p_{\max}$. -/
theorem tendsto_collisionProb_rpow_inv_atTop [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun α : ℝ ↦ collisionProb α P ^ (1 / α)) Filter.atTop (nhds (maxProb P)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card X :=
    Nat.cast_pos.mpr (@Fintype.card_pos X _ P.support_nonempty.nonempty)
  have hinv : Filter.Tendsto (fun α : ℝ ↦ 1 / α) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hrpow : Filter.Tendsto (fun α : ℝ ↦ (Fintype.card X : ℝ) ^ (1 / α)) Filter.atTop
      (nhds 1) := by
    have h0 := ((Real.continuous_const_rpow hcard_pos.ne').tendsto 0).comp hinv
    rwa [Real.rpow_zero] at h0
  have hupper : Filter.Tendsto (fun α : ℝ ↦ (Fintype.card X : ℝ) ^ (1 / α) * maxProb P)
      Filter.atTop (nhds (maxProb P)) := by
    simpa using hrpow.mul (tendsto_const_nhds (x := maxProb P))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact maxProb_le_collisionProb_rpow_inv hα P
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact collisionProb_rpow_inv_le hα P

/-- Convergence of integer collision roots $C_k(P)^{1/k}$ to the maximum state probability
$p_{\max}$ as $k \to \infty$. -/
theorem tendsto_collisionProb_rpow_inv_natCast_atTop [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun k : ℕ ↦ collisionProb (k : ℝ) P ^ (1 / (k : ℝ)))
      Filter.atTop (nhds (maxProb P)) :=
  (tendsto_collisionProb_rpow_inv_atTop P).comp tendsto_natCast_atTop_atTop

/-- Convergence of integer-order Rényi entropies $H_k(P)$ to the min-entropy
$H_\infty(P) = -\log p_{\max}$ as $k \to \infty$. -/
theorem tendsto_renyiEntropy_natCast_atTop [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun k : ℕ ↦ renyiEntropy (k : ℝ) P) Filter.atTop (nhds (minEntropy P)) :=
  (tendsto_renyiEntropy_atTop P).comp tendsto_natCast_atTop_atTop

end RootConvergence

/-! ### 2. Tail Suppression (§5.2, Lemma 2) -/

section TailSuppression

/-- The top-$s$ contribution fraction
$R_s(k) = \left(\sum_{i < s} p_i^k\right) / \left(\sum_{i < m} p_i^k\right)$
to the order-$k$ collision probability of a vector $p : \mathrm{Fin}\,m \to \mathbb{R}$. -/
noncomputable def topCollisionRatio {m : ℕ} (p : Fin m → ℝ) (s : ℕ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < s), p i ^ k) / (∑ i : Fin m, p i ^ k)

/-- Definitional unfolding of `topCollisionRatio`. -/
lemma topCollisionRatio_def {m : ℕ} (p : Fin m → ℝ) (s : ℕ) (k : ℕ) :
    topCollisionRatio p s k =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < s), p i ^ k) / (∑ i : Fin m, p i ^ k) :=
  rfl

/-- For a nonnegative vector $p$, the top-$s$ collision contribution fraction $R_s(k)$ is
nonnegative. -/
theorem topCollisionRatio_nonneg {m : ℕ} {p : Fin m → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (s k : ℕ) :
    0 ≤ topCollisionRatio p s k :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hp_nonneg i) k)
    (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hp_nonneg i) k)

/-- For a nonnegative vector $p$, the top-$s$ collision contribution fraction $R_s(k)$ is at most
$1$. -/
theorem topCollisionRatio_le_one {m : ℕ} {p : Fin m → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (s k : ℕ) :
    topCollisionRatio p s k ≤ 1 := by
  rw [topCollisionRatio_def]
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hp_nonneg i) k)
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ pow_nonneg (hp_nonneg i) k

private lemma card_filter_lt_eq {m s : ℕ} (hsm : s ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.1 < s)).card = s := by
  conv_rhs => rw [← Fintype.card_fin s, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (j : Fin s) _ ↦ (⟨j.1, j.2.trans_le hsm⟩ : Fin m))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)

private lemma card_filter_not_lt_eq {m s : ℕ} (hsm : s ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < s)).card = m - s := by
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (p := fun i : Fin m ↦ i.1 < s)
  rw [card_filter_lt_eq hsm, Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- Exact complement representation of the tail contribution fraction:
$1 - R_s(k) = \left(\sum_{i \ge s} p_i^k\right) / \left(\sum_{i < m} p_i^k\right)$. -/
theorem one_sub_topCollisionRatio_eq {m s k : ℕ} {p : Fin m → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (hs0 : 1 ≤ s) (hsm : s < m)
    (hps : 0 < p ⟨s - 1, (Nat.sub_lt_of_pos_le one_pos hs0).trans hsm⟩) :
    1 - topCollisionRatio p s k =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < s), p i ^ k) / (∑ i : Fin m, p i ^ k) := by
  have hden_pos : 0 < ∑ i : Fin m, p i ^ k :=
    lt_of_lt_of_le (pow_pos hps k)
      (Finset.single_le_sum (fun i _ ↦ pow_nonneg (hp_nonneg i) k) (Finset.mem_univ _))
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i : Fin m ↦ i.1 < s) (f := fun i : Fin m ↦ p i ^ k)
  rw [topCollisionRatio_def, one_sub_div hden_pos.ne', ← hsplit, add_sub_cancel_left]

/-- Exponential tail suppression of lower-probability states: for a nonincreasing nonnegative vector
$p_0 \ge p_1 \ge \cdots \ge p_{m-1} \ge 0$ and $1 \le s < m$ with $p_{s-1} > 0$,
$1 - R_s(k) \le \frac{m - s}{s} (p_s / p_{s-1})^k$. -/
theorem one_sub_topCollisionRatio_le {m s k : ℕ} {p : Fin m → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_anti : Antitone p) (hs0 : 1 ≤ s) (hsm : s < m) (hps : 0 < p ⟨s - 1, by omega⟩) :
    1 - topCollisionRatio p s k ≤
      ((m - s : ℕ) : ℝ) / (s : ℝ) * (p ⟨s, hsm⟩ / p ⟨s - 1, by omega⟩) ^ k := by
  let i_top : Fin m := ⟨s - 1, by omega⟩
  let i_tail : Fin m := ⟨s, hsm⟩
  let S_top : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < s)
  let S_tail : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < s)
  have htop_bound : (s : ℝ) * p i_top ^ k ≤ ∑ i ∈ S_top, p i ^ k := by
    have h1 : ∑ _i ∈ S_top, p i_top ^ k ≤ ∑ i ∈ S_top, p i ^ k :=
      Finset.sum_le_sum fun i hi ↦ by
        have hilt : i.1 < s := (Finset.mem_filter.mp hi).2
        exact pow_le_pow_left₀ hps.le (hp_anti (Fin.le_def.mpr (by dsimp [i_top]; omega))) k
    rwa [Finset.sum_const, card_filter_lt_eq hsm.le, nsmul_eq_mul] at h1
  have htail_bound : ∑ i ∈ S_tail, p i ^ k ≤ ((m - s : ℕ) : ℝ) * p i_tail ^ k := by
    have h2 : ∑ i ∈ S_tail, p i ^ k ≤ ∑ _i ∈ S_tail, p i_tail ^ k :=
      Finset.sum_le_sum fun i hi ↦ by
        have hige : ¬ i.1 < s := (Finset.mem_filter.mp hi).2
        exact pow_le_pow_left₀ (hp_nonneg i) (hp_anti (Fin.le_def.mpr (by dsimp [i_tail]; omega))) k
    rwa [Finset.sum_const, card_filter_not_lt_eq hsm.le, nsmul_eq_mul] at h2
  have htop_pos : 0 < (s : ℝ) * p i_top ^ k := mul_pos (Nat.cast_pos.mpr hs0) (pow_pos hps k)
  have hsum_top_pos : 0 < ∑ i ∈ S_top, p i ^ k := htop_pos.trans_le htop_bound
  have htail_nonneg : 0 ≤ ∑ i ∈ S_tail, p i ^ k :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (hp_nonneg i) k
  have htop_le_univ : ∑ i ∈ S_top, p i ^ k ≤ ∑ i : Fin m, p i ^ k :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ pow_nonneg (hp_nonneg i) k
  rw [one_sub_topCollisionRatio_eq hp_nonneg hs0 hsm hps]
  change (∑ i ∈ S_tail, p i ^ k) / (∑ i : Fin m, p i ^ k) ≤
    ((m - s : ℕ) : ℝ) / (s : ℝ) * (p i_tail / p i_top) ^ k
  calc (∑ i ∈ S_tail, p i ^ k) / (∑ i : Fin m, p i ^ k)
      ≤ (∑ i ∈ S_tail, p i ^ k) / (∑ i ∈ S_top, p i ^ k) :=
        div_le_div_of_nonneg_left htail_nonneg hsum_top_pos htop_le_univ
    _ ≤ (((m - s : ℕ) : ℝ) * p i_tail ^ k) / ((s : ℝ) * p i_top ^ k) :=
        div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp_nonneg i_tail) k))
          htail_bound htop_pos htop_bound
    _ = ((m - s : ℕ) : ℝ) / (s : ℝ) * (p i_tail / p i_top) ^ k := by rw [div_pow, mul_div_mul_comm]

/-- When there is a strict gap $p_s < p_{s-1}$ after the top $s$ states, the tail contribution
$1 - R_s(k)$ decays to $0$ as $k \to \infty$. -/
theorem tendsto_one_sub_topCollisionRatio_zero {m s : ℕ} {p : Fin m → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) (hs0 : 1 ≤ s) (hsm : s < m)
    (hstrict : p ⟨s, hsm⟩ < p ⟨s - 1, by omega⟩) :
    Filter.Tendsto (fun k : ℕ ↦ 1 - topCollisionRatio p s k) Filter.atTop (nhds 0) := by
  have hps : 0 < p ⟨s - 1, by omega⟩ := lt_of_le_of_lt (hp_nonneg ⟨s, hsm⟩) hstrict
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (p ⟨s, hsm⟩ / p ⟨s - 1, by omega⟩) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hp_nonneg ⟨s, hsm⟩) hps.le)
      ((div_lt_one hps).mpr hstrict)
  have hupper : Filter.Tendsto
      (fun k : ℕ ↦ ((m - s : ℕ) : ℝ) / (s : ℝ) * (p ⟨s, hsm⟩ / p ⟨s - 1, by omega⟩) ^ k)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ((m - s : ℕ) : ℝ) / (s : ℝ))).mul hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k ↦ sub_nonneg.mpr (topCollisionRatio_le_one hp_nonneg s k))
    (fun k ↦ one_sub_topCollisionRatio_le hp_nonneg hp_anti hs0 hsm hps)

/-- Top-$s$ collision contribution fraction $R_s(k)$ for a probability mass function
$P : \mathrm{PMF}(\mathrm{Fin}\,m)$. -/
noncomputable def pmfTopCollisionRatio {m : ℕ} (P : PMF (Fin m)) (s k : ℕ) : ℝ :=
  topCollisionRatio (fun i ↦ (P i).toReal) s k

/-- Definitional unfolding of `pmfTopCollisionRatio`. -/
lemma pmfTopCollisionRatio_def {m : ℕ} (P : PMF (Fin m)) (s k : ℕ) :
    pmfTopCollisionRatio P s k = topCollisionRatio (fun i ↦ (P i).toReal) s k := rfl

/-- Expression of `pmfTopCollisionRatio P s k` with denominator `collisionProb (k : ℝ) P`. -/
theorem pmfTopCollisionRatio_eq_div_collisionProb {m : ℕ} (P : PMF (Fin m)) (s k : ℕ) :
    pmfTopCollisionRatio P s k =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < s), (P i).toReal ^ k) /
        collisionProb (k : ℝ) P := by
  rw [pmfTopCollisionRatio_def, topCollisionRatio_def, collisionProb_natCast]

/-- Exponential tail suppression bound for an ordered probability mass function
$P : \mathrm{PMF}(\mathrm{Fin}\,m)$. -/
theorem one_sub_pmfTopCollisionRatio_le {m s k : ℕ} (P : PMF (Fin m))
    (hp_anti : Antitone (fun i : Fin m ↦ (P i).toReal)) (hs0 : 1 ≤ s) (hsm : s < m)
    (hps : 0 < (P ⟨s - 1, by omega⟩).toReal) :
    1 - pmfTopCollisionRatio P s k ≤
      ((m - s : ℕ) : ℝ) / (s : ℝ) *
        ((P ⟨s, hsm⟩).toReal / (P ⟨s - 1, by omega⟩).toReal) ^ k :=
  one_sub_topCollisionRatio_le (fun _ ↦ ENNReal.toReal_nonneg) hp_anti hs0 hsm hps

/-- Exponential decay of the tail collision contribution for an ordered probability mass function
$P : \mathrm{PMF}(\mathrm{Fin}\,m)$ when $P(s) < P(s - 1)$. -/
theorem tendsto_one_sub_pmfTopCollisionRatio_zero {m s : ℕ} (P : PMF (Fin m))
    (hp_anti : Antitone (fun i : Fin m ↦ (P i).toReal)) (hs0 : 1 ≤ s) (hsm : s < m)
    (hstrict : (P ⟨s, hsm⟩).toReal < (P ⟨s - 1, by omega⟩).toReal) :
    Filter.Tendsto (fun k : ℕ ↦ 1 - pmfTopCollisionRatio P s k) Filter.atTop (nhds 0) :=
  tendsto_one_sub_topCollisionRatio_zero (fun _ ↦ ENNReal.toReal_nonneg) hp_anti hs0 hsm hstrict

end TailSuppression

/-! ### 3. Effective Support, Concentration Filter, and Simpson Diversity (§5.3, §7.3, §8) -/

section EffectiveSupportAndDiversity

/-- The order-$\alpha$ effective support (or Hill diversity number)
$S_\alpha(P) = \exp(H_\alpha(P))$ of a discrete distribution $P$. -/
noncomputable def effectiveSupport [Fintype X] (α : ℝ) (P : PMF X) : ℝ :=
  Real.exp (renyiEntropy α P)

/-- Definitional unfolding of `effectiveSupport`. -/
lemma effectiveSupport_def [Fintype X] (α : ℝ) (P : PMF X) :
    effectiveSupport α P = Real.exp (renyiEntropy α P) := rfl

/-- The effective support $S_\alpha(P)$ is strictly positive. -/
theorem effectiveSupport_pos [Fintype X] (α : ℝ) (P : PMF X) : 0 < effectiveSupport α P :=
  Real.exp_pos _

/-- For $\alpha > 0$, the effective support satisfies $1 \le S_\alpha(P)$. -/
theorem one_le_effectiveSupport [Fintype X] {α : ℝ} (hα : 0 < α) (P : PMF X) :
    1 ≤ effectiveSupport α P :=
  Real.one_le_exp (renyiEntropy_nonneg hα P)

/-- At order $\alpha = 1$, the effective support reduces to the Shannon effective support
$S_1(P) = \exp(H(P))$. -/
@[simp, grind =]
theorem effectiveSupport_one [Fintype X] (P : PMF X) :
    effectiveSupport 1 P = Real.exp (shannonEntropy P) := by simp [effectiveSupport_def]

/-- For $\alpha > 0$ with $\alpha \neq 1$, the effective support is given directly in terms of the
collision probability by $S_\alpha(P) = C_\alpha(P)^{1/(1 - \alpha)}$. -/
theorem effectiveSupport_of_ne_one [Fintype X] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (P : PMF X) :
    effectiveSupport α P = collisionProb α P ^ (1 / (1 - α)) := by
  rw [effectiveSupport_def, renyiEntropy_of_ne_one hα1,
    Real.rpow_def_of_pos (collisionProb_pos hα0 P), one_div, mul_comm]

/-- At order $\alpha = 2$, the effective support is the reciprocal of the pair-collision
probability: $S_2(P) = 1 / C_2(P)$. -/
theorem effectiveSupport_two [Fintype X] (P : PMF X) :
    effectiveSupport 2 P = 1 / collisionProb 2 P := by
  rw [effectiveSupport_def, renyiEntropy_two, Real.exp_neg,
    Real.exp_log (collisionProb_pos two_pos P), one_div]

/-- Invariance of `effectiveSupport` under relabeling of the alphabet $X$. -/
theorem effectiveSupport_map_equiv [Fintype X] [Fintype X'] (α : ℝ) (P : PMF X) (e : X ≃ X') :
    effectiveSupport α (P.map e) = effectiveSupport α P := by
  simp [effectiveSupport_def, renyiEntropy_map_equiv]

/-- Continuity of the effective support at the Shannon point $\alpha = 1$:
$\lim_{\alpha \to 1} S_\alpha(P) = S_1(P) = \exp(H(P))$. -/
theorem tendsto_effectiveSupport_one [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun α : ℝ ↦ effectiveSupport α P) (nhds 1) (nhds (effectiveSupport 1 P)) := by
  rw [effectiveSupport_one]
  exact (Real.continuous_exp.tendsto _).comp (tendsto_renyiEntropy_one P)

/-- As $\alpha \to \infty$, the effective support converges to the reciprocal of the maximum
probability: $\lim_{\alpha \to \infty} S_\alpha(P) = 1 / p_{\max}$. -/
theorem tendsto_effectiveSupport_atTop [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun α : ℝ ↦ effectiveSupport α P) Filter.atTop (nhds (1 / maxProb P)) := by
  have hexp : Real.exp (minEntropy P) = 1 / maxProb P := by
    rw [minEntropy_def, Real.exp_neg, Real.exp_log (maxProb_pos P), one_div]
  rw [← hexp]
  exact (Real.continuous_exp.tendsto _).comp (tendsto_renyiEntropy_atTop P)

/-- Integer-order effective support limit $\lim_{k \to \infty} S_k(P) = 1 / p_{\max}$. -/
theorem tendsto_effectiveSupport_natCast_atTop [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun k : ℕ ↦ effectiveSupport (k : ℝ) P)
      Filter.atTop (nhds (1 / maxProb P)) :=
  (tendsto_effectiveSupport_atTop P).comp tendsto_natCast_atTop_atTop

private lemma ofReal_renyiEntropy_eq_pmfRenyiEntropy [Fintype X] {α : ℝ} (hα : 0 < α)
    (P : PMF X) :
    ENNReal.ofReal (renyiEntropy α P) =
      InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) P := by
  by_cases hα1 : α = 1
  · subst hα1
    rw [renyiEntropy_one, shannonEntropy_eq_neg_sum, ENNReal.ofReal_one,
      InformationTheory.pmfRenyiEntropy_one, InformationTheory.pmfShannonEntropy_fintype]
    congr 1; rw [← Finset.sum_neg_distrib]; simp_rw [neg_mul]
  · have h0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα
    have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
      hα1 (by simpa [ENNReal.toReal_ofReal hα.le] using congrArg ENNReal.toReal h)
    rw [InformationTheory.pmfRenyiEntropy_fintype h0 h1 ENNReal.ofReal_ne_top P,
      ENNReal.toReal_ofReal hα.le, renyiEntropy_of_ne_one hα1, collisionProb_def]

/-- For every distribution $P$ on a finite alphabet $X$, the Rényi entropy
$\alpha \mapsto H_\alpha(P)$ is antitone (nonincreasing) on $(0, \infty)$. -/
theorem antitoneOn_renyiEntropy [Fintype X] (P : PMF X) :
    AntitoneOn (fun α : ℝ ↦ renyiEntropy α P) (Set.Ioi 0) := by
  intro α hα β hβ hab
  have hle : ENNReal.ofReal (renyiEntropy β P) ≤ ENNReal.ofReal (renyiEntropy α P) := by
    rw [ofReal_renyiEntropy_eq_pmfRenyiEntropy hβ P, ofReal_renyiEntropy_eq_pmfRenyiEntropy hα P]
    exact InformationTheory.pmfRenyiEntropy_anti P (ENNReal.ofReal_le_ofReal hab)
  exact (ENNReal.ofReal_le_ofReal_iff (renyiEntropy_nonneg hα P)).mp hle

/-- For every distribution $P$ on a finite alphabet $X$, the effective support
$\alpha \mapsto S_\alpha(P) = \exp(H_\alpha(P))$ is antitone (nonincreasing) on $(0, \infty)$. -/
theorem antitoneOn_effectiveSupport [Fintype X] (P : PMF X) :
    AntitoneOn (fun α : ℝ ↦ effectiveSupport α P) (Set.Ioi 0) :=
  fun _ ha _ hb hab ↦ Real.exp_le_exp.mpr (antitoneOn_renyiEntropy P ha hb hab)

/-- State-level normalized contribution $w_x^{(k)} = P(x)^k / C_k(P)$ of state $x \in X$ to the
order-$k$ collision probability $C_k(P)$. -/
noncomputable def collisionStateWeight [Fintype X] (k : ℝ) (P : PMF X) (x : X) : ℝ :=
  (P x).toReal ^ k / collisionProb k P

/-- Definitional unfolding of `collisionStateWeight`. -/
lemma collisionStateWeight_def [Fintype X] (k : ℝ) (P : PMF X) (x : X) :
    collisionStateWeight k P x = (P x).toReal ^ k / collisionProb k P := rfl

/-- The normalized state-level collision weight $w_x^{(k)}$ is nonnegative. -/
theorem collisionStateWeight_nonneg [Fintype X] (k : ℝ) (P : PMF X) (x : X) :
    0 ≤ collisionStateWeight k P x :=
  div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg k) (collisionProb_nonneg k P)

/-- For $k > 0$, the normalized state-level collision weights sum to $1$:
$\sum_{x \in X} w_x^{(k)} = 1$. -/
theorem sum_collisionStateWeight [Fintype X] {k : ℝ} (hk : 0 < k) (P : PMF X) :
    ∑ x : X, collisionStateWeight k P x = 1 := by
  simp_rw [collisionStateWeight_def, ← Finset.sum_div, ← collisionProb_def]
  exact div_self (collisionProb_pos hk P).ne'

/-- For $k > 0$, every normalized state-level collision weight is at most $1$. -/
theorem collisionStateWeight_le_one [Fintype X] {k : ℝ} (hk : 0 < k) (P : PMF X) (x : X) :
    collisionStateWeight k P x ≤ 1 := by
  rw [← sum_collisionStateWeight hk P]
  exact Finset.single_le_sum (fun y _ ↦ collisionStateWeight_nonneg k P y) (Finset.mem_univ x)

/-- Effective number of contributing states
$N_{\mathrm{eff}}^{(k)}(P) = \left(\sum_{x \in X} (w_x^{(k)})^2\right)^{-1}$ at collision order
$k$. -/
noncomputable def effectiveContributingStates [Fintype X] (k : ℝ) (P : PMF X) : ℝ :=
  (∑ x : X, collisionStateWeight k P x ^ 2)⁻¹

/-- Definitional unfolding of `effectiveContributingStates`. -/
lemma effectiveContributingStates_def [Fintype X] (k : ℝ) (P : PMF X) :
    effectiveContributingStates k P = (∑ x : X, collisionStateWeight k P x ^ 2)⁻¹ := rfl

/-- Algebraic expression of the effective number of contributing states in terms of collision
probabilities of orders $k$ and $2k$: $N_{\mathrm{eff}}^{(k)}(P) = C_k(P)^2 / C_{2k}(P)$. -/
theorem effectiveContributingStates_eq_sq_div [Fintype X] (k : ℝ) (P : PMF X) :
    effectiveContributingStates k P = collisionProb k P ^ 2 / collisionProb (2 * k) P := by
  rw [effectiveContributingStates_def]
  have hterm : ∀ x : X,
      collisionStateWeight k P x ^ 2 = (P x).toReal ^ (2 * k) / collisionProb k P ^ 2 := fun x ↦ by
    rw [collisionStateWeight_def, div_pow]; congr 1
    rw [← Real.rpow_natCast ((P x).toReal ^ k) 2,
      ← Real.rpow_mul ENNReal.toReal_nonneg, Nat.cast_ofNat, mul_comm]
  simp_rw [hterm, ← Finset.sum_div, ← collisionProb_def, inv_div]

/-- For $k > 0$, the effective number of contributing states is strictly positive. -/
theorem effectiveContributingStates_pos [Fintype X] {k : ℝ} (hk : 0 < k) (P : PMF X) :
    0 < effectiveContributingStates k P := by
  rw [effectiveContributingStates_eq_sq_div]
  exact div_pos (sq_pos_of_pos (collisionProb_pos hk P))
    (collisionProb_pos (mul_pos two_pos hk) P)

/-- For the uniform distribution on a finite nonempty alphabet $X$, all states contribute equally
at every collision order $k > 0$, so $N_{\mathrm{eff}}^{(k)}$ equals the full support size $|X|$. -/
theorem effectiveContributingStates_uniformFintype [Fintype X] [Nonempty X] {k : ℝ}
    (hk : 0 < k) :
    effectiveContributingStates k (PMF.uniformFintype X) = (Fintype.card X : ℝ) := by
  have hm_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hck_ne : collisionProb k (PMF.uniformFintype X) ≠ 0 :=
    (collisionProb_pos hk (PMF.uniformFintype X)).ne'
  have hweight : ∀ x : X,
      collisionStateWeight k (PMF.uniformFintype X) x = (Fintype.card X : ℝ)⁻¹ := fun x ↦ by
    rw [collisionStateWeight_def]
    have hsum : collisionProb k (PMF.uniformFintype X) =
        (Fintype.card X : ℝ) * (PMF.uniformFintype X x).toReal ^ k := by
      simp [collisionProb_def, nsmul_eq_mul]
    have hnum_ne : (PMF.uniformFintype X x).toReal ^ k ≠ 0 := fun hzero ↦
      hck_ne (by rw [hsum, hzero, mul_zero])
    rw [hsum, inv_eq_one_div, div_mul_eq_div_div_swap, div_self hnum_ne]
  simp_rw [effectiveContributingStates_def, hweight, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sq, mul_inv_cancel_left₀ hm_pos.ne', inv_inv]

private lemma tendsto_collisionProb_div_maxProb_rpow [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun k : ℝ ↦ collisionProb k P / maxProb P ^ k) Filter.atTop
      (nhds ((Finset.univ.filter fun x : X ↦ (P x).toReal = maxProb P).card : ℝ)) := by
  have hm_pos : 0 < maxProb P := maxProb_pos P
  have hterm : ∀ x : X,
      Filter.Tendsto (fun k : ℝ ↦ ((P x).toReal / maxProb P) ^ k) Filter.atTop
        (nhds (if (P x).toReal = maxProb P then (1 : ℝ) else 0)) := fun x ↦ by
    split_ifs with hx
    · simp only [hx, div_self hm_pos.ne', Real.one_rpow]
      exact tendsto_const_nhds
    · have hlt : (P x).toReal < maxProb P := lt_of_le_of_ne (le_maxProb P x) hx
      have hnonneg : 0 ≤ (P x).toReal / maxProb P :=
        div_nonneg ENNReal.toReal_nonneg hm_pos.le
      exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith) ((div_lt_one hm_pos).mpr hlt)
  have hsum : Filter.Tendsto (fun k : ℝ ↦ ∑ x : X, ((P x).toReal / maxProb P) ^ k) Filter.atTop
      (nhds (∑ x : X, if (P x).toReal = maxProb P then (1 : ℝ) else 0)) := by
    classical
    suffices ∀ s : Finset X,
        Filter.Tendsto (fun k : ℝ ↦ ∑ x ∈ s, ((P x).toReal / maxProb P) ^ k) Filter.atTop
          (nhds (∑ x ∈ s, if (P x).toReal = maxProb P then (1 : ℝ) else 0)) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simpa [Finset.sum_insert ha] using (hterm a).add ih
  rw [Finset.sum_boole] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [collisionProb_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ Real.div_rpow ENNReal.toReal_nonneg hm_pos.le k

/-- As the collision order $k \to \infty$, the effective number of contributing states
$N_{\mathrm{eff}}^{(k)}(P)$ converges to the multiplicity $|\{x \in X : P(x) = p_{\max}\}|$ of the
maximum state probability. -/
theorem tendsto_effectiveContributingStates_atTop [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun k : ℝ ↦ effectiveContributingStates k P) Filter.atTop
      (nhds ((Finset.univ.filter fun x : X ↦ (P x).toReal = maxProb P).card : ℝ)) := by
  let M : ℝ := ((Finset.univ.filter fun x : X ↦ (P x).toReal = maxProb P).card : ℝ)
  have hM_pos : 0 < M := by
    obtain ⟨x₀, hx₀⟩ := exists_eq_maxProb P
    exact Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩)
  have hnum : Filter.Tendsto (fun k : ℝ ↦ (collisionProb k P / maxProb P ^ k) ^ 2)
      Filter.atTop (nhds (M ^ 2)) :=
    (tendsto_collisionProb_div_maxProb_rpow P).pow 2
  have hden : Filter.Tendsto (fun k : ℝ ↦ collisionProb (2 * k) P / maxProb P ^ (2 * k))
      Filter.atTop (nhds M) :=
    (tendsto_collisionProb_div_maxProb_rpow P).comp
      (Filter.Tendsto.const_mul_atTop two_pos tendsto_id)
  have hdiv : Filter.Tendsto
      (fun k : ℝ ↦ (collisionProb k P / maxProb P ^ k) ^ 2 /
        (collisionProb (2 * k) P / maxProb P ^ (2 * k)))
      Filter.atTop (nhds (M ^ 2 / M)) := hnum.div hden hM_pos.ne'
  rw [sq, mul_div_cancel_right₀ M hM_pos.ne'] at hdiv
  refine hdiv.congr fun k ↦ ?_
  have hm_pos : 0 < maxProb P := maxProb_pos P
  have hpow : (maxProb P ^ k) ^ 2 = maxProb P ^ (2 * k) := by
    rw [← Real.rpow_natCast (maxProb P ^ k) 2, ← Real.rpow_mul hm_pos.le, Nat.cast_ofNat, mul_comm]
  rw [effectiveContributingStates_eq_sq_div, div_pow, hpow,
    div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hm_pos (2 * k)).ne']

/-- Integer-order concentration limit: as $k \to \infty$ over $\mathbb{N}$,
$N_{\mathrm{eff}}^{(k)}(P)$ converges to the multiplicity $|\{x \in X : P(x) = p_{\max}\}|$ of the
maximum state probability. -/
theorem tendsto_effectiveContributingStates_natCast_atTop [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun k : ℕ ↦ effectiveContributingStates (k : ℝ) P) Filter.atTop
      (nhds ((Finset.univ.filter fun x : X ↦ (P x).toReal = maxProb P).card : ℝ)) :=
  (tendsto_effectiveContributingStates_atTop P).comp tendsto_natCast_atTop_atTop

/-- Whenever $P$ has a unique maximum-probability state, the effective number of contributing states
collapses to $1$ as $k \to \infty$: $\lim_{k \to \infty} N_{\mathrm{eff}}^{(k)}(P) = 1$. -/
theorem tendsto_effectiveContributingStates_one_of_unique_max [Fintype X] (P : PMF X)
    (huniq : ∃! x : X, (P x).toReal = maxProb P) :
    Filter.Tendsto (fun k : ℝ ↦ effectiveContributingStates k P) Filter.atTop (nhds 1) := by
  obtain ⟨x₀, hx₀, hunique⟩ := huniq
  have hfilter : (Finset.univ.filter fun x : X ↦ (P x).toReal = maxProb P) = {x₀} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hunique x, fun h ↦ h ▸ hx₀⟩
  simpa [hfilter] using tendsto_effectiveContributingStates_atTop P

/-- Simpson's diversity index $1 - C_2(P) = 1 - \sum_{x \in X} P(x)^2$, the probability that two
independent draws from $P$ belong to distinct categories. -/
noncomputable def simpsonDiversity [Fintype X] (P : PMF X) : ℝ := 1 - collisionProb 2 P

/-- Definitional unfolding of `simpsonDiversity`. -/
lemma simpsonDiversity_def [Fintype X] (P : PMF X) :
    simpsonDiversity P = 1 - collisionProb 2 P := rfl

/-- Simpson's diversity index is nonnegative. -/
theorem simpsonDiversity_nonneg [Fintype X] (P : PMF X) : 0 ≤ simpsonDiversity P :=
  sub_nonneg.mpr (collisionProb_le_one one_le_two P)

/-- Simpson's diversity index is strictly less than $1$. -/
theorem simpsonDiversity_lt_one [Fintype X] (P : PMF X) : simpsonDiversity P < 1 :=
  sub_lt_self 1 (collisionProb_pos two_pos P)

/-- The order-two effective support (Hill number $S_2(P) = 1 / C_2(P)$) is the reciprocal of one
minus Simpson's diversity index. -/
theorem effectiveSupport_two_eq_inv_one_sub_simpsonDiversity [Fintype X] (P : PMF X) :
    effectiveSupport 2 P = 1 / (1 - simpsonDiversity P) := by
  rw [effectiveSupport_two, simpsonDiversity_def, sub_sub_cancel]

/-- The order-two Rényi collision entropy $H_2(P)$ equals the logarithm of the order-two effective
support (inverse Simpson concentration) $S_2(P)$. -/
theorem renyiEntropy_two_eq_log_effectiveSupport_two [Fintype X] (P : PMF X) :
    renyiEntropy 2 P = Real.log (effectiveSupport 2 P) := by
  rw [effectiveSupport_def, Real.log_exp]

end EffectiveSupportAndDiversity

/-! ### 4. Illustrative Three-Symbol Non-Identifiability Example (§6.1) -/

section ThreeSymbolExample

private lemma sum_exampleDistP_weights :
    ∑ i : Fin 3, (![(1 / 2 : ℝ≥0∞), 1 / 2, 0] : Fin 3 → ℝ≥0∞) i = 1 := by
  rw [Fin.sum_univ_three]; dsimp; rw [add_zero]; exact ENNReal.add_halves 1

private lemma sum_exampleDistQ_weights :
    ∑ i : Fin 3, (![(2 / 3 : ℝ≥0∞), 1 / 6, 1 / 6] : Fin 3 → ℝ≥0∞) i = 1 := by
  rw [Fin.sum_univ_three]; dsimp
  have h23 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have h16 : (1 / 6 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h23, h16⟩,
    h16⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h23, h16⟩) h16, ENNReal.toReal_add h23 h16,
    ENNReal.toReal_div, ENNReal.toReal_div]
  norm_num

/-- The 3-symbol distribution $P = (1/2, 1/2, 0)$. -/
noncomputable def exampleDistP : PMF (Fin 3) :=
  PMF.ofFintype ![(1 / 2 : ℝ≥0∞), 1 / 2, 0] (by exact sum_exampleDistP_weights)

/-- The 3-symbol distribution $Q = (2/3, 1/6, 1/6)$. -/
noncomputable def exampleDistQ : PMF (Fin 3) :=
  PMF.ofFintype ![(2 / 3 : ℝ≥0∞), 1 / 6, 1 / 6] (by exact sum_exampleDistQ_weights)

/-- Real probability mass of `exampleDistP` at symbol $0$. -/
@[simp, grind =]
lemma exampleDistP_toReal_zero : (exampleDistP 0).toReal = 1 / 2 := by
  change (1 / 2 : ℝ≥0∞).toReal = 1 / 2; rw [ENNReal.toReal_div]; norm_num

/-- Real probability mass of `exampleDistP` at symbol $1$. -/
@[simp, grind =]
lemma exampleDistP_toReal_one : (exampleDistP 1).toReal = 1 / 2 := by
  change (1 / 2 : ℝ≥0∞).toReal = 1 / 2; rw [ENNReal.toReal_div]; norm_num

/-- Real probability mass of `exampleDistP` at symbol $2$. -/
@[simp, grind =]
lemma exampleDistP_toReal_two : (exampleDistP 2).toReal = 0 := rfl

/-- Real probability mass of `exampleDistQ` at symbol $0$. -/
@[simp, grind =]
lemma exampleDistQ_toReal_zero : (exampleDistQ 0).toReal = 2 / 3 := by
  change (2 / 3 : ℝ≥0∞).toReal = 2 / 3; rw [ENNReal.toReal_div]; norm_num

/-- Real probability mass of `exampleDistQ` at symbol $1$. -/
@[simp, grind =]
lemma exampleDistQ_toReal_one : (exampleDistQ 1).toReal = 1 / 6 := by
  change (1 / 6 : ℝ≥0∞).toReal = 1 / 6; rw [ENNReal.toReal_div]; norm_num

/-- Real probability mass of `exampleDistQ` at symbol $2$. -/
@[simp, grind =]
lemma exampleDistQ_toReal_two : (exampleDistQ 2).toReal = 1 / 6 := by
  change (1 / 6 : ℝ≥0∞).toReal = 1 / 6; rw [ENNReal.toReal_div]; norm_num

/-- The pair-collision probability of $P = (1/2, 1/2, 0)$ is $C_2(P) = 1/2$. -/
theorem collisionProb_two_exampleDistP : collisionProb 2 exampleDistP = 1 / 2 := by
  rw [collisionProb_def, Fin.sum_univ_three]; norm_num

/-- The pair-collision probability of $Q = (2/3, 1/6, 1/6)$ is $C_2(Q) = 1/2$. -/
theorem collisionProb_two_exampleDistQ : collisionProb 2 exampleDistQ = 1 / 2 := by
  rw [collisionProb_def, Fin.sum_univ_three]; norm_num

/-- The distributions $P = (1/2, 1/2, 0)$ and $Q = (2/3, 1/6, 1/6)$ have identical pair-collision
probability $C_2(P) = C_2(Q) = 1/2$. -/
theorem collisionProb_two_exampleDistP_eq_Q :
    collisionProb 2 exampleDistP = collisionProb 2 exampleDistQ := by
  rw [collisionProb_two_exampleDistP, collisionProb_two_exampleDistQ]

/-- The Shannon entropy of $P = (1/2, 1/2, 0)$ is $H(P) = \log 2$. -/
theorem shannonEntropy_exampleDistP : shannonEntropy exampleDistP = Real.log 2 := by
  rw [shannonEntropy_eq_neg_sum, Fin.sum_univ_three]
  simp only [exampleDistP_toReal_zero, exampleDistP_toReal_one, exampleDistP_toReal_two, one_div,
    Real.log_inv, Real.log_zero, mul_zero, add_zero]; ring

/-- The Shannon entropy of $Q = (2/3, 1/6, 1/6)$ is
$H(Q) = -\frac{2}{3} \log \frac{2}{3} - 2 \cdot \frac{1}{6} \log \frac{1}{6}$. -/
theorem shannonEntropy_exampleDistQ :
    shannonEntropy exampleDistQ =
      -(2 / 3 : ℝ) * Real.log (2 / 3) - 2 * ((1 / 6 : ℝ) * Real.log (1 / 6)) := by
  rw [shannonEntropy_eq_neg_sum, Fin.sum_univ_three]
  simp only [exampleDistQ_toReal_zero, exampleDistQ_toReal_one, exampleDistQ_toReal_two]; ring

/-- Although $C_2(P) = C_2(Q)$, the Shannon entropies of $P = (1/2, 1/2, 0)$ and
$Q = (2/3, 1/6, 1/6)$ are distinct: $H(P) \neq H(Q)$. -/
theorem shannonEntropy_exampleDistP_ne_Q :
    shannonEntropy exampleDistP ≠ shannonEntropy exampleDistQ := by
  rw [shannonEntropy_exampleDistP, shannonEntropy_exampleDistQ]
  have hlog23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog16 : Real.log (1 / 6 : ℝ) = -(Real.log 2 + Real.log 3) := by
    rw [one_div, Real.log_inv, show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog23, hlog16]
  intro hEq
  have hlin : 4 * Real.log 2 = 3 * Real.log 3 := by linarith
  have hpow2 : (4 : ℝ) * Real.log 2 = Real.log 16 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hpow3 : (3 : ℝ) * Real.log 3 = Real.log 27 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hlt : Real.log 16 < Real.log 27 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- The triplet-collision probability of $P = (1/2, 1/2, 0)$ is $C_3(P) = 1/4$. -/
theorem collisionProb_three_exampleDistP : collisionProb 3 exampleDistP = 1 / 4 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, collisionProb_natCast, Fin.sum_univ_three]
  norm_num

/-- The triplet-collision probability of $Q = (2/3, 1/6, 1/6)$ is $C_3(Q) = 11/36$. -/
theorem collisionProb_three_exampleDistQ : collisionProb 3 exampleDistQ = 11 / 36 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, collisionProb_natCast, Fin.sum_univ_three]
  norm_num

/-- Higher-order collision probabilities distinguish $P$ and $Q$:
$C_3(P) = 1/4 \neq 11/36 = C_3(Q)$. -/
theorem collisionProb_three_exampleDistP_ne_Q :
    collisionProb 3 exampleDistP ≠ collisionProb 3 exampleDistQ := by
  rw [collisionProb_three_exampleDistP, collisionProb_three_exampleDistQ]; norm_num

/-- The maximum state probability of $Q = (2/3, 1/6, 1/6)$ is $p_{\max}(Q) = 2/3$. -/
theorem maxProb_exampleDistQ : maxProb exampleDistQ = 2 / 3 := by
  apply le_antisymm
  · rw [maxProb_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> simp <;> norm_num
  · simpa using le_maxProb exampleDistQ 0

/-- For $Q = (2/3, 1/6, 1/6)$ on the 3-symbol alphabet, symbol $0$ uniquely attains the maximum
probability, so $N_{\mathrm{eff}}^{(k)}(Q) \to 1$ as $k \to \infty$ (strictly below the full
alphabet size $3$). -/
theorem tendsto_effectiveContributingStates_exampleDistQ :
    Filter.Tendsto (fun k : ℝ ↦ effectiveContributingStates k exampleDistQ) Filter.atTop
      (nhds 1) := by
  refine tendsto_effectiveContributingStates_one_of_unique_max exampleDistQ ⟨0, ?_, ?_⟩
  · dsimp only; rw [maxProb_exampleDistQ, exampleDistQ_toReal_zero]
  · intro x hx
    rw [maxProb_exampleDistQ] at hx
    fin_cases x
    · rfl
    · simp at hx; norm_num at hx
    · simp at hx; norm_num at hx

/-- Integer-order concentration collapse $N_{\mathrm{eff}}^{(k)}(Q) \to 1$ as $k \to \infty$ for
$Q = (2/3, 1/6, 1/6)$. -/
theorem tendsto_effectiveContributingStates_natCast_exampleDistQ :
    Filter.Tendsto (fun k : ℕ ↦ effectiveContributingStates (k : ℝ) exampleDistQ) Filter.atTop
      (nhds 1) :=
  tendsto_effectiveContributingStates_exampleDistQ.comp tendsto_natCast_atTop_atTop

end ThreeSymbolExample

/-! ### 5. Newton's Identities, Vieta's Formula, and Full Moment Recovery (§6.3) -/

section FullMomentRecovery

private lemma aeval_psum_eq_sum_pow {m : ℕ} (p : Fin m → ℝ) (k : ℕ) :
    MvPolynomial.aeval p (MvPolynomial.psum (Fin m) ℝ k) = ∑ i : Fin m, p i ^ k := by
  simp [MvPolynomial.psum]

private lemma mul_multiset_esymm_eq_sum {m : ℕ} (p : Fin m → ℝ) (k : ℕ) :
    (k : ℝ) * (Finset.univ.val.map p).esymm k =
      (-1 : ℝ) ^ (k + 1) * ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1 : ℝ) ^ a.1 * (Finset.univ.val.map p).esymm a.1 * (∑ i : Fin m, p i ^ a.2) := by
  have h := congrArg (MvPolynomial.aeval p) (MvPolynomial.mul_esymm_eq_sum (Fin m) ℝ k)
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, aeval_psum_eq_sum_pow] using h

private lemma sum_pow_eq_mul_multiset_esymm_sub_sum {m : ℕ} (p : Fin m → ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ i : Fin m, p i ^ k =
      (-1 : ℝ) ^ (k + 1) * (k : ℝ) * (Finset.univ.val.map p).esymm k -
        ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1 : ℝ) ^ a.1 * (Finset.univ.val.map p).esymm a.1 * (∑ i : Fin m, p i ^ a.2) := by
  have h := congrArg (MvPolynomial.aeval p) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℝ k hk)
  simpa only [map_sub, map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, aeval_psum_eq_sum_pow] using h

/-- By Newton's identities, if two vectors $p, q : \mathrm{Fin}\,m \to \mathbb{R}$ share the first
$r$ power sums $\sum_i p_i^j = \sum_i q_i^j$ ($1 \le j \le r$), then they share all elementary
symmetric polynomials $e_k$ of degree $k \le r$. -/
theorem esymm_eq_of_sum_pow_eq {m r : ℕ} {p q : Fin m → ℝ}
    (hpow : ∀ j ∈ Finset.Icc 1 r, ∑ i : Fin m, p i ^ j = ∑ i : Fin m, q i ^ j) :
    ∀ k ≤ r, (Finset.univ.val.map p).esymm k = (Finset.univ.val.map q).esymm k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkr; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne') ?_
      rw [mul_multiset_esymm_eq_sum p k, mul_multiset_esymm_eq_sum q k]; congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (ha.2.le.trans hkr), hpow a.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- Converse Newton-identity induction: if two vectors $p, q : \mathrm{Fin}\,m \to \mathbb{R}$ share
all elementary symmetric polynomials $e_k$ for $1 \le k \le r$, then they share all power sums
$\sum_i p_i^k = \sum_i q_i^k$ for $1 \le k \le r$. -/
theorem sum_pow_eq_of_esymm_eq {m r : ℕ} {p q : Fin m → ℝ}
    (hesymm : ∀ k ∈ Finset.Icc 1 r,
      (Finset.univ.val.map p).esymm k = (Finset.univ.val.map q).esymm k) :
    ∀ k ∈ Finset.Icc 1 r, ∑ i : Fin m, p i ^ k = ∑ i : Fin m, q i ^ k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
    rw [sum_pow_eq_mul_multiset_esymm_sub_sum p hk1,
      sum_pow_eq_mul_multiset_esymm_sub_sum q hk1, hesymm k hk]; congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
    rw [hesymm a.1 (Finset.mem_Icc.mpr ⟨ha.2.1, ha.2.2.le.trans hkr⟩),
      ih a.2 (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- If two distributions $P, Q : \mathrm{PMF}(\mathrm{Fin}\,m)$ have equal collision probabilities
$C_k(P) = C_k(Q)$ for $1 \le k \le m$, then their monic nodal polynomials
$\prod_{i} (X - C(P(i)))$ and $\prod_{i} (X - C(Q(i)))$ are identical. -/
theorem prod_X_sub_C_eq_of_collisionProb_eq {m : ℕ} {P Q : PMF (Fin m)}
    (h : ∀ k ∈ Finset.Icc 1 m, collisionProb (k : ℝ) P = collisionProb (k : ℝ) Q) :
    (∏ i : Fin m, (Polynomial.X - Polynomial.C (P i).toReal)) =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (Q i).toReal) := by
  let p : Fin m → ℝ := fun i ↦ (P i).toReal
  let q : Fin m → ℝ := fun i ↦ (Q i).toReal
  have hesymm := esymm_eq_of_sum_pow_eq (p := p) (q := q) fun j hj ↦ by
    simpa [p, q, collisionProb_natCast] using h j hj
  have hprod : ∀ f : Fin m → ℝ,
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (f i))) =
        ((Finset.univ.val.map f).map fun t ↦ Polynomial.X - Polynomial.C t).prod := fun f ↦ by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  rw [hprod p, hprod q, Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm,
    Multiset.card_map, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [hesymm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Full moment recovery of the probability multiset: on an $m$-symbol alphabet, the collision
moments $C_1(P), \ldots, C_m(P)$ uniquely determine the multiset of state probabilities
$\{P(0), \ldots, P(m - 1)\}$. -/
theorem multiset_toReal_eq_of_collisionProb_eq {m : ℕ} {P Q : PMF (Fin m)}
    (h : ∀ k ∈ Finset.Icc 1 m, collisionProb (k : ℝ) P = collisionProb (k : ℝ) Q) :
    Finset.univ.val.map (fun i : Fin m ↦ (P i).toReal) =
      Finset.univ.val.map (fun i : Fin m ↦ (Q i).toReal) := by
  have hpoly := prod_X_sub_C_eq_of_collisionProb_eq h
  have hroots : ∀ f : Fin m → ℝ,
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := fun f ↦ by
    have hmap : Multiset.map (fun i : Fin m ↦ Polynomial.X - Polynomial.C (f i)) Finset.univ.val =
        (Finset.univ.val.map f).map (fun t ↦ Polynomial.X - Polynomial.C t) := by
      rw [Multiset.map_map]; rfl
    rw [Finset.prod_eq_multiset_prod, hmap, Polynomial.roots_multiset_prod_X_sub_C]
  rw [← hroots (fun i ↦ (P i).toReal), ← hroots (fun i ↦ (Q i).toReal), hpoly]

/-- Since $C_1(P) = 1 = C_1(Q)$ holds automatically for all probability distributions, equality of
$C_2, \ldots, C_m$ suffices to recover the probability multiset on $m$ symbols. -/
theorem multiset_toReal_eq_of_collisionProb_Icc_two_eq {m : ℕ} {P Q : PMF (Fin m)}
    (h : ∀ k ∈ Finset.Icc 2 m, collisionProb (k : ℝ) P = collisionProb (k : ℝ) Q) :
    Finset.univ.val.map (fun i : Fin m ↦ (P i).toReal) =
      Finset.univ.val.map (fun i : Fin m ↦ (Q i).toReal) :=
  multiset_toReal_eq_of_collisionProb_eq fun k hk ↦ by
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp
    · exact h k (Finset.mem_Icc.mpr ⟨hk2, hkm⟩)

/-- Full moment recovery of Shannon entropy: on an $m$-symbol alphabet, if $C_k(P) = C_k(Q)$ for
$1 \le k \le m$, then $H(P) = H(Q)$. -/
theorem shannonEntropy_eq_of_collisionProb_eq {m : ℕ} {P Q : PMF (Fin m)}
    (h : ∀ k ∈ Finset.Icc 1 m, collisionProb (k : ℝ) P = collisionProb (k : ℝ) Q) :
    shannonEntropy P = shannonEntropy Q := by
  have hms := multiset_toReal_eq_of_collisionProb_eq h
  have hsum : ∀ R : PMF (Fin m), shannonEntropy R =
      -(((Finset.univ.val.map fun i : Fin m ↦ (R i).toReal).map
          fun t : ℝ ↦ t * Real.log t).sum) := fun R ↦ by
    rw [shannonEntropy_eq_neg_sum, Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]
  rw [hsum P, hsum Q, hms]

/-- On an $m$-symbol alphabet, equality of the collision probabilities $C_2, \ldots, C_m$ uniquely
determines Shannon entropy $H(P) = H(Q)$. -/
theorem shannonEntropy_eq_of_collisionProb_Icc_two_eq {m : ℕ} {P Q : PMF (Fin m)}
    (h : ∀ k ∈ Finset.Icc 2 m, collisionProb (k : ℝ) P = collisionProb (k : ℝ) Q) :
    shannonEntropy P = shannonEntropy Q :=
  shannonEntropy_eq_of_collisionProb_eq fun k hk ↦ by
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp
    · exact h k (Finset.mem_Icc.mpr ⟨hk2, hkm⟩)

/-- On an $m$-symbol alphabet, equality of the collision probabilities $C_2, \ldots, C_m$ implies
equality of $C_\alpha(P) = C_\alpha(Q)$ at every real order $\alpha \in \mathbb{R}$. -/
theorem collisionProb_eq_of_collisionProb_Icc_two_eq {m : ℕ} {P Q : PMF (Fin m)}
    (h : ∀ k ∈ Finset.Icc 2 m, collisionProb (k : ℝ) P = collisionProb (k : ℝ) Q) (α : ℝ) :
    collisionProb α P = collisionProb α Q := by
  have hms := multiset_toReal_eq_of_collisionProb_Icc_two_eq h
  have hsum : ∀ R : PMF (Fin m), collisionProb α R =
      (((Finset.univ.val.map fun i : Fin m ↦ (R i).toReal).map fun t : ℝ ↦ t ^ α).sum) := fun R ↦ by
    rw [collisionProb_def, Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]
  rw [hsum P, hsum Q, hms]

end FullMomentRecovery

/-! ### 6. General Non-Identifiability from Finite Collision Moments (§6.2, Theorem 2) -/

section GeneralNonIdentifiability

private noncomputable def pmfOfProbVec {m : ℕ} (p : Fin m → ℝ)
    (hp_pos : ∀ i : Fin m, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) : PMF (Fin m) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hp_pos i).le, hp_sum, ENNReal.ofReal_one])

@[simp]
private lemma pmfOfProbVec_toReal {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ i : Fin m, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) (i : Fin m) :
    (pmfOfProbVec p hp_pos hp_sum i).toReal = p i :=
  ENNReal.toReal_ofReal (hp_pos i).le

private lemma collisionProb_natCast_pmfOfProbVec {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ i : Fin m, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) :
    collisionProb (k : ℝ) (pmfOfProbVec p hp_pos hp_sum) = ∑ i : Fin m, p i ^ k := by
  simp [collisionProb_natCast, pmfOfProbVec_toReal]

private lemma shannonEntropy_pmfOfProbVec {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ i : Fin m, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    shannonEntropy (pmfOfProbVec p hp_pos hp_sum) = -∑ i : Fin m, p i * Real.log (p i) := by
  simp [shannonEntropy_eq_neg_sum, pmfOfProbVec_toReal]

private lemma not_exists_poly_degree_lt_eval_eq_log_add_one {r : ℕ} (hr : 1 ≤ r)
    {p : Fin (r + 1) → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_mono : StrictMono p) :
    ¬ ∃ L : ℝ[X], L.degree < r ∧ ∀ i : Fin (r + 1), L.eval (p i) = Real.log (p i) + 1 := by
  rintro ⟨L, hL_deg, hL_eval⟩
  let g : ℝ → ℝ := fun x ↦ Real.log x + 1 - L.eval x
  have hrolle : ∀ j : Fin r,
      ∃ c ∈ Set.Ioo (p j.castSucc) (p j.succ), c⁻¹ - L.derivative.eval c = 0 := fun j ↦ by
    have hj_pos : 0 < p j.castSucc := hp_pos j.castSucc
    have hsub : Set.Icc (p j.castSucc) (p j.succ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx ↦
      Set.mem_compl_singleton_iff.mpr (hj_pos.trans_le (Set.mem_Icc.mp hx).1).ne'
    have hg_cont : ContinuousOn g (Set.Icc (p j.castSucc) (p j.succ)) :=
      ((Real.continuousOn_log.mono hsub).add continuousOn_const).sub L.continuousOn
    exact exists_hasDerivAt_eq_zero (hp_mono Fin.castSucc_lt_succ) hg_cont
      (by simp [g, hL_eval j.castSucc, hL_eval j.succ]) fun x hx ↦
        ((Real.hasDerivAt_log (hj_pos.trans hx.1).ne').add_const 1).sub (L.hasDerivAt x)
  choose c hc_mem hc_deriv using hrolle
  have hc_mono : StrictMono c := fun j₁ j₂ hj₁₂ ↦
    ((hc_mem j₁).2.trans_le (hp_mono.monotone (Fin.succ_le_castSucc_iff.mpr hj₁₂))).trans
      (hc_mem j₂).1
  let Q : ℝ[X] := Polynomial.X * L.derivative - 1
  have hQ_eval : ∀ j : Fin r, Q.eval (c j) = 0 := fun j ↦ by
    have hcj_pos : 0 < c j := (hp_pos j.castSucc).trans (hc_mem j).1
    simp [Q, (sub_eq_zero.mp (hc_deriv j)).symm, mul_inv_cancel₀ hcj_pos.ne']
  have hQ_deg : Q.degree < (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hr.trans hm)
    have hL_coeff := (Polynomial.degree_lt_iff_coeff_zero L r).mp hL_deg (k + 1) hm
    simp [Q, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_one, hL_coeff]
  have hQ_zero : Q = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hc_mono.injective.injOn
      hQ_deg (fun j _ ↦ hQ_eval j)
  have hQ0 : Q.eval 0 = 0 := by rw [hQ_zero, Polynomial.eval_zero]
  simp [Q] at hQ0

private lemma sum_log_add_one_div_prod_sub_ne_zero {r : ℕ} (hr : 1 ≤ r)
    {p : Fin (r + 1) → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_mono : StrictMono p) :
    ∑ i : Fin (r + 1),
      (Real.log (p i) + 1) / (∏ j ∈ Finset.univ.erase i, (p i - p j)) ≠ 0 := by
  have hp_inj : Set.InjOn p (Finset.univ : Finset (Fin (r + 1))) := hp_mono.injective.injOn
  let L : ℝ[X] := Lagrange.interpolate Finset.univ p (fun i ↦ Real.log (p i) + 1)
  have hL_deg : L.degree < (Finset.univ : Finset (Fin (r + 1))).card :=
    Lagrange.degree_interpolate_lt _ hp_inj
  have hL_eval : ∀ i : Fin (r + 1), L.eval (p i) = Real.log (p i) + 1 := fun i ↦
    Lagrange.eval_interpolate_at_node _ hp_inj (Finset.mem_univ i)
  have hcoeff := Lagrange.coeff_eq_sum hp_inj hL_deg
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hcoeff
  simp_rw [hL_eval] at hcoeff
  rw [← hcoeff]; intro hzero
  refine not_exists_poly_degree_lt_eval_eq_log_add_one hr hp_pos hp_mono ⟨L, ?_, hL_eval⟩
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
  rcases eq_or_lt_of_le hm with rfl | hgt
  · exact hzero
  · rw [Finset.card_univ, Fintype.card_fin] at hL_deg
    exact (Polynomial.degree_lt_iff_coeff_zero L (r + 1)).mp hL_deg m hgt

private lemma nodal_eq_sub_C_of_eval_eq {n : ℕ} (hn : 1 ≤ n) {p q : Fin n → ℝ} {ε : ℝ}
    (hq_inj : Function.Injective q)
    (hq_eval : ∀ i : Fin n, (Lagrange.nodal Finset.univ p).eval (q i) = ε) :
    Lagrange.nodal Finset.univ q = Lagrange.nodal Finset.univ p - Polynomial.C ε := by
  let A : ℝ[X] := Lagrange.nodal Finset.univ p
  have hdeg_lt : (Polynomial.C ε).degree < A.degree := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]; exact_mod_cast hn
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hq_inj.injOn
    (by rw [Lagrange.degree_nodal])
    (by rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Lagrange.degree_nodal,
      Lagrange.degree_nodal])
    (by rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt, Lagrange.nodal_monic.leadingCoeff,
      Lagrange.nodal_monic.leadingCoeff])
    fun i hi ↦ by
      rw [Lagrange.eval_nodal_at_node hi, Polynomial.eval_sub, Polynomial.eval_C, hq_eval i,
        sub_self]

private lemma sum_pow_eq_of_nodal_eval_eq {r : ℕ} {p q : Fin (r + 1) → ℝ} {ε : ℝ}
    (hq_inj : Function.Injective q)
    (hq_eval : ∀ i : Fin (r + 1), (Lagrange.nodal Finset.univ p).eval (q i) = ε) :
    ∀ k ∈ Finset.Icc 1 r, ∑ i : Fin (r + 1), q i ^ k = ∑ i : Fin (r + 1), p i ^ k := by
  have hnodal := nodal_eq_sub_C_of_eval_eq (Nat.succ_pos r) hq_inj hq_eval
  have hvieta : ∀ (v : Fin (r + 1) → ℝ) (k : ℕ), k ≤ r + 1 →
      (Lagrange.nodal Finset.univ v).coeff (r + 1 - k) =
        (-1 : ℝ) ^ k * (Finset.univ.val.map v).esymm k := fun v k hk ↦ by
    have hmap : Lagrange.nodal Finset.univ v =
        ((Finset.univ.val.map v).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
    have hcard : Multiset.card (Finset.univ.val.map v) = r + 1 := by
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    have hle : r + 1 - k ≤ Multiset.card (Finset.univ.val.map v) := by
      rw [hcard]; exact Nat.sub_le (r + 1) k
    have hsub : Multiset.card (Finset.univ.val.map v) - (r + 1 - k) = k := by rw [hcard]; omega
    rw [hmap, Multiset.prod_X_sub_C_coeff _ hle, hsub]
  refine sum_pow_eq_of_esymm_eq fun k hk ↦ ?_
  obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
  have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff (r + 1 - k)) hnodal
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (by omega), sub_zero,
    hvieta q k (by omega), hvieta p k (by omega)] at hcoeff
  exact mul_left_cancel₀ (pow_ne_zero k (by norm_num)) hcoeff

private lemma exists_interior_probVec_sum_pow_eq_and_entropy_ne_succ {r : ℕ} (hr : 2 ≤ r) :
    ∃ p q : Fin (r + 1) → ℝ,
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧
      (∀ k ∈ Finset.Icc 1 r, ∑ i : Fin (r + 1), p i ^ k = ∑ i : Fin (r + 1), q i ^ k) ∧
      (-∑ i : Fin (r + 1), p i * Real.log (p i) ≠ -∑ i : Fin (r + 1), q i * Real.log (q i)) := by
  let S : ℝ := ∑ j : Fin (r + 1), ((j.1 + 1 : ℕ) : ℝ)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ Nat.cast_pos.mpr (Nat.succ_pos j.1)) Finset.univ_nonempty
  let p : Fin (r + 1) → ℝ := fun i ↦ ((i.1 + 1 : ℕ) : ℝ) / S
  have hp_pos : ∀ i : Fin (r + 1), 0 < p i := fun i ↦
    div_pos (Nat.cast_pos.mpr (Nat.succ_pos i.1)) hS_pos
  have hp_sum : ∑ i : Fin (r + 1), p i = 1 := by
    simp only [p, ← Finset.sum_div]; exact div_self hS_pos.ne'
  have hp_mono : StrictMono p := fun i j hij ↦
    div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) hS_pos
  let A : ℝ[X] := Lagrange.nodal Finset.univ p
  have hA_eval : ∀ i : Fin (r + 1), A.eval (p i) = 0 := fun i ↦
    Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  have hA'_eq : ∀ i : Fin (r + 1),
      A.derivative.eval (p i) = ∏ j ∈ Finset.univ.erase i, (p i - p j) := fun i ↦
    (Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i)).trans Lagrange.eval_nodal
  have hA'_ne : ∀ i : Fin (r + 1), A.derivative.eval (p i) ≠ 0 := fun i ↦ by
    rw [hA'_eq i]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hp_mono.injective.ne (Finset.ne_of_mem_erase hj).symm)
  let y : Fin (r + 1) → ℝ → ℝ := fun i ↦
    (A.hasStrictDerivAt (p i)).localInverse (fun x ↦ A.eval x) (A.derivative.eval (p i)) (p i)
      (hA'_ne i)
  have hy_zero : ∀ i : Fin (r + 1), y i 0 = p i := fun i ↦ by
    simpa [y, hA_eval i] using
      ((A.hasStrictDerivAt (p i)).eventually_left_inverse (hA'_ne i)).self_of_nhds
  have hy_deriv : ∀ i : Fin (r + 1), HasDerivAt (y i) (A.derivative.eval (p i))⁻¹ 0 := fun i ↦ by
    simpa [y, hA_eval i] using ((A.hasStrictDerivAt (p i)).to_localInverse (hA'_ne i)).hasDerivAt
  have hy_right : ∀ i : Fin (r + 1), ∀ᶠ ε in nhds 0, A.eval (y i ε) = ε := fun i ↦ by
    simpa [y, hA_eval i] using (A.hasStrictDerivAt (p i)).eventually_right_inverse (hA'_ne i)
  have hy_pos : ∀ i : Fin (r + 1), ∀ᶠ ε in nhds 0, 0 < y i ε := fun i ↦ by
    have hcont : ContinuousAt (y i) 0 := (hy_deriv i).continuousAt
    rw [ContinuousAt, hy_zero i] at hcont; exact hcont.eventually (lt_mem_nhds (hp_pos i))
  have hy_sep : ∀ i j : Fin (r + 1), ∀ᶠ ε in nhds 0, i ≠ j → y i ε ≠ y j ε := fun i j ↦ by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ (hne hij).elim
    · have hcont : ContinuousAt (fun ε ↦ y i ε - y j ε) 0 :=
        (hy_deriv i).continuousAt.sub (hy_deriv j).continuousAt
      have hne0 : (fun ε ↦ y i ε - y j ε) 0 ≠ 0 := by
        dsimp; rw [hy_zero i, hy_zero j]; exact sub_ne_zero.mpr (hp_mono.injective.ne hij)
      exact (hcont.tendsto.eventually (isOpen_compl_singleton.mem_nhds hne0)).mono
        fun ε hε _ ↦ sub_ne_zero.mp hε
  have h_ev : ∀ᶠ ε in nhds 0,
      (∀ i : Fin (r + 1), 0 < y i ε) ∧ Function.Injective (fun i : Fin (r + 1) ↦ y i ε) ∧
      (∀ i : Fin (r + 1), A.eval (y i ε) = ε) := by
    have hsep_all : ∀ᶠ ε in nhds 0, ∀ i j : Fin (r + 1), i ≠ j → y i ε ≠ y j ε :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hy_sep i)
    refine ((Filter.eventually_all.mpr hy_pos).and
      (hsep_all.and (Filter.eventually_all.mpr hy_right))).mono ?_
    rintro ε ⟨hpos, hsep, heval⟩
    exact ⟨hpos, fun i j hij ↦ by_contra fun hne ↦ hsep i j hne hij, heval⟩
  let H_curve : ℝ → ℝ := fun ε ↦ -∑ i : Fin (r + 1), y i ε * Real.log (y i ε)
  have hH_zero : H_curve 0 = -∑ i : Fin (r + 1), p i * Real.log (p i) := by simp [H_curve, hy_zero]
  have hH_deriv : HasDerivAt H_curve
      (-∑ i : Fin (r + 1),
        (Real.log (p i) + 1) / (∏ j ∈ Finset.univ.erase i, (p i - p j))) 0 := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_).neg
    have hlog : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log (p i) + 1) (y i 0) := by
      rw [hy_zero i]; exact Real.hasDerivAt_mul_log (hp_pos i).ne'
    have hcomp := hlog.comp (0 : ℝ) (hy_deriv i)
    rwa [hA'_eq i, ← div_eq_mul_inv] at hcomp
  have hD'_ne : (-∑ i : Fin (r + 1),
      (Real.log (p i) + 1) / (∏ j ∈ Finset.univ.erase i, (p i - p j))) ≠ 0 :=
    neg_ne_zero.mpr (sum_log_add_one_div_prod_sub_ne_zero (by omega) hp_pos hp_mono)
  have hex : ∃ ε : ℝ,
      ((∀ i : Fin (r + 1), 0 < y i ε) ∧ Function.Injective (fun i : Fin (r + 1) ↦ y i ε) ∧
        (∀ i : Fin (r + 1), A.eval (y i ε) = ε)) ∧ H_curve ε ≠ H_curve 0 := by
    by_contra hno; push Not at hno
    have hzero : HasDerivAt H_curve 0 0 :=
      (hasDerivAt_const (0 : ℝ) (H_curve 0)).congr_of_eventuallyEq (h_ev.mono hno)
    exact hD'_ne (hH_deriv.unique hzero)
  obtain ⟨ε, ⟨hq_pos, hq_inj, hq_eval⟩, hH_ne⟩ := hex
  let q : Fin (r + 1) → ℝ := fun i ↦ y i ε
  have hpow := sum_pow_eq_of_nodal_eval_eq hq_inj hq_eval
  have hq_sum : ∑ i : Fin (r + 1), q i = 1 := by
    simpa [hp_sum] using hpow 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  refine ⟨p, q, hp_pos, hp_sum, hq_pos, hq_sum, fun k hk ↦ (hpow k hk).symm, ?_⟩
  rw [← hH_zero]; exact hH_ne.symm

private noncomputable def extendProbVec {r : ℕ} (m : ℕ) (v : Fin (r + 1) → ℝ) (i : Fin m) : ℝ :=
  if h : i.1 < r + 1 then (1 / 2 : ℝ) * v ⟨i.1, h⟩ else 1 / (2 * ((m - (r + 1) : ℕ) : ℝ))

private lemma sum_extendProbVec {r m : ℕ} (hm : r + 1 ≤ m) (v : Fin (r + 1) → ℝ) (f : ℝ → ℝ) :
    ∑ i : Fin m, f (extendProbVec m v i) =
      (∑ j : Fin (r + 1), f ((1 / 2 : ℝ) * v j)) +
        ((m - (r + 1) : ℕ) : ℝ) * f (1 / (2 * ((m - (r + 1) : ℕ) : ℝ))) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i : Fin m ↦ i.1 < r + 1)]
  congr 1
  · refine Finset.sum_bij
      (fun (i : Fin m) (hi : i ∈ Finset.univ.filter fun i : Fin m ↦ i.1 < r + 1) ↦
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (r + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, j.2.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun i hi ↦ by simp [extendProbVec, (Finset.mem_filter.mp hi).2])
  · have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < r + 1),
        f (extendProbVec m v i) = f (1 / (2 * ((m - (r + 1) : ℕ) : ℝ))) := fun i hi ↦ by
      simp [extendProbVec, (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_not_lt_eq hm, nsmul_eq_mul]

/-- Interior-simplex non-identifiability from finite collision moments: for every $r \ge 2$ and
every alphabet size $m \ge r + 1$, there exist two distinct probability distributions
$P, Q : \mathrm{PMF}(\mathrm{Fin}\,m)$ in the interior of the $m$-symbol probability simplex
($P(i) > 0$ and $Q(i) > 0$ for all $i$) such that $C_k(P) = C_k(Q)$ for all $k = 2, \ldots, r$,
while $H(P) \neq H(Q)$. -/
theorem exists_interior_pmf_collisionProb_eq_and_shannonEntropy_ne {r m : ℕ} (hr : 2 ≤ r)
    (hm : r + 1 ≤ m) :
    ∃ P Q : PMF (Fin m),
      (∀ i : Fin m, 0 < (P i).toReal) ∧ (∀ i : Fin m, 0 < (Q i).toReal) ∧ P ≠ Q ∧
      (∀ k ∈ Finset.Icc 2 r, collisionProb (k : ℝ) P = collisionProb (k : ℝ) Q) ∧
      shannonEntropy P ≠ shannonEntropy Q := by
  obtain ⟨p₀, q₀, hp₀_pos, hp₀_sum, hq₀_pos, hq₀_sum, hpow₀, hent₀⟩ :=
    exists_interior_probVec_sum_pow_eq_and_entropy_ne_succ hr
  rcases eq_or_lt_of_le hm with hEq | hlt
  · subst hEq
    let P := pmfOfProbVec p₀ hp₀_pos hp₀_sum
    let Q := pmfOfProbVec q₀ hq₀_pos hq₀_sum
    have hH_ne : shannonEntropy P ≠ shannonEntropy Q := by
      simpa [P, Q, shannonEntropy_pmfOfProbVec] using hent₀
    refine ⟨P, Q, fun i ↦ by simpa [P] using hp₀_pos i, fun i ↦ by simpa [Q] using hq₀_pos i,
      fun hPQ ↦ hH_ne (congrArg shannonEntropy hPQ), fun k hk ↦ ?_, hH_ne⟩
    obtain ⟨hk2, hkr⟩ := Finset.mem_Icc.mp hk
    simpa [P, Q, collisionProb_natCast_pmfOfProbVec] using
      hpow₀ k (Finset.mem_Icc.mpr ⟨by omega, hkr⟩)
  · have hrem_pos : (0 : ℝ) < ((m - (r + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    let p : Fin m → ℝ := extendProbVec m p₀
    let q : Fin m → ℝ := extendProbVec m q₀
    have hp_pos : ∀ i : Fin m, 0 < p i := fun i ↦ by
      dsimp [p, extendProbVec]; split_ifs with h
      · exact mul_pos (by norm_num) (hp₀_pos ⟨i.1, h⟩)
      · exact div_pos one_pos (mul_pos two_pos hrem_pos)
    have hq_pos : ∀ i : Fin m, 0 < q i := fun i ↦ by
      dsimp [q, extendProbVec]; split_ifs with h
      · exact mul_pos (by norm_num) (hq₀_pos ⟨i.1, h⟩)
      · exact div_pos one_pos (mul_pos two_pos hrem_pos)
    have hext_sum : ∀ {v : Fin (r + 1) → ℝ},
        (∑ j, v j = 1) → ∑ i : Fin m, extendProbVec m v i = 1 := fun {v} hv ↦ by
      rw [sum_extendProbVec hm v (fun t ↦ t), ← Finset.mul_sum, hv, mul_one]
      have hne : ((m - (r + 1) : ℕ) : ℝ) ≠ 0 := hrem_pos.ne'
      field_simp [hne]; ring
    let P := pmfOfProbVec p hp_pos (hext_sum hp₀_sum)
    let Q := pmfOfProbVec q hq_pos (hext_sum hq₀_sum)
    have hpow : ∀ k ∈ Finset.Icc 2 r, collisionProb (k : ℝ) P = collisionProb (k : ℝ) Q :=
      fun k hk ↦ by
        obtain ⟨hk2, hkr⟩ := Finset.mem_Icc.mp hk
        rw [collisionProb_natCast_pmfOfProbVec, collisionProb_natCast_pmfOfProbVec,
          sum_extendProbVec hm p₀ (fun t ↦ t ^ k), sum_extendProbVec hm q₀ (fun t ↦ t ^ k)]
        congr 1; simp_rw [mul_pow, ← Finset.mul_sum]
        rw [hpow₀ k (Finset.mem_Icc.mpr ⟨by omega, hkr⟩)]
    have hH_ext : ∀ {v : Fin (r + 1) → ℝ}, (∀ j, 0 < v j) → (∑ j, v j = 1) →
        ∑ i : Fin m, extendProbVec m v i * Real.log (extendProbVec m v i) =
          (1 / 2 : ℝ) * Real.log (1 / 2) +
            (1 / 2 : ℝ) * (∑ j : Fin (r + 1), v j * Real.log (v j)) +
            ((m - (r + 1) : ℕ) : ℝ) *
              ((1 / (2 * ((m - (r + 1) : ℕ) : ℝ))) *
                Real.log (1 / (2 * ((m - (r + 1) : ℕ) : ℝ)))) := fun {v} hv_pos hv_sum ↦ by
      rw [sum_extendProbVec hm v (fun t ↦ t * Real.log t)]; congr 1
      have hterm : ∀ j : Fin (r + 1),
          ((1 / 2 : ℝ) * v j) * Real.log ((1 / 2 : ℝ) * v j) =
            (1 / 2 : ℝ) * Real.log (1 / 2) * v j + (1 / 2 : ℝ) * (v j * Real.log (v j)) :=
        fun j ↦ by rw [Real.log_mul (by norm_num) (hv_pos j).ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_one]
    have hH_ne : shannonEntropy P ≠ shannonEntropy Q := by
      rw [shannonEntropy_pmfOfProbVec, shannonEntropy_pmfOfProbVec]
      change -∑ i : Fin m, extendProbVec m p₀ i * Real.log (extendProbVec m p₀ i) ≠
        -∑ i : Fin m, extendProbVec m q₀ i * Real.log (extendProbVec m q₀ i)
      rw [hH_ext hp₀_pos hp₀_sum, hH_ext hq₀_pos hq₀_sum]
      intro hEq; apply hent₀; linarith
    exact ⟨P, Q, fun i ↦ by simpa [P] using hp_pos i, fun i ↦ by simpa [Q] using hq_pos i,
      fun hPQ ↦ hH_ne (congrArg shannonEntropy hPQ), hpow, hH_ne⟩

/-- Non-identifiability of Shannon entropy from finite collision moments: for any $r \ge 2$ and any
alphabet size $m \ge r + 1$, there exist two distinct probability distributions
$P, Q : \mathrm{PMF}(\mathrm{Fin}\,m)$ such that $C_k(P) = C_k(Q)$ for all $k = 2, \ldots, r$,
but $H(P) \neq H(Q)$. -/
theorem exists_pmf_collisionProb_eq_and_shannonEntropy_ne {r m : ℕ} (hr : 2 ≤ r)
    (hm : r + 1 ≤ m) :
    ∃ P Q : PMF (Fin m),
      P ≠ Q ∧ (∀ k ∈ Finset.Icc 2 r, collisionProb (k : ℝ) P = collisionProb (k : ℝ) Q) ∧
      shannonEntropy P ≠ shannonEntropy Q := by
  obtain ⟨P, Q, _, _, hne, hcoll, hent⟩ :=
    exists_interior_pmf_collisionProb_eq_and_shannonEntropy_ne hr hm
  exact ⟨P, Q, hne, hcoll, hent⟩

/-- For $r \ge 2$ and $m \ge r + 1$, no function of the finite collision moment sequence
$(C_2(P), \ldots, C_r(P))$ can recover the Shannon entropy $H(P)$ across all distributions
$P : \mathrm{PMF}(\mathrm{Fin}\,m)$. -/
theorem not_exists_shannonEntropy_from_collisionProb {r m : ℕ} (hr : 2 ≤ r) (hm : r + 1 ≤ m) :
    ¬ ∃ φ : (Finset.Icc 2 r → ℝ) → ℝ,
      ∀ P : PMF (Fin m), shannonEntropy P = φ (fun k ↦ collisionProb (k.1 : ℝ) P) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨P, Q, _, hcoll, hent⟩ := exists_pmf_collisionProb_eq_and_shannonEntropy_ne hr hm
  apply hent; rw [hφ P, hφ Q]; congr 1; ext k; exact hcoll k.1 k.2

end GeneralNonIdentifiability

end Papers.arxiv_2606_01218
