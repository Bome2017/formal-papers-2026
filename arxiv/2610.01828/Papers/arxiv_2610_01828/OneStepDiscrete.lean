module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, V. Arvind
   Rameshwar, "The Asymptotics of Language Model Alignment with Memory", arXiv:2610.01828 (v1),
   https://arxiv.org/abs/2610.01828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01828.ProblemSetup

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Single-Step Discrete Uniform Alignment: Lemma 6.4 and Theorem 2.7

This module formalizes Section 2.4 (`Theorem 2.7`), Section 6.1 (`Discrete Case`, `Lemma 6.4`),
and Appendices M–N of Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`):

1. **Discrete uniform grid setup on `Y_d = {1/d, ..., d/d}`** (Section 2.4 & Section 6.1):
   - `uniformGridDist d i = 1 / d`, `discreteLogReward b β n d i`, and
     `powerSum d k = ∑ j ∈ Finset.Icc 1 d, (j : ℝ) ^ k` (`S_{d, k}`).
   - Closed-form Best-of-`n` distribution `bestOfNDist_uniformGridDist` (Eq. (34)),
     exponentially tilted distribution `expTiltedDist_uniformGridDist` (Eq. (37)), and exact
     finite-`d` KL divergence `discreteKLDiv_bestOfNDist_expTiltedDist_uniformGridDist`.
2. **KL feasibility bound (`Lemma 6.4`)**:
   - Likelihood-ratio monotonicity `monotone_likelihoodRatio_uniformGridDist`, majorization
     inequality `discreteKLDiv_expTiltedDist_le_bestOfNDist_uniformGridDist`, continuous-limit
     upper bound `discreteKLDiv_bestOfNDist_uniformGridDist_le`, and combined bound
     `discreteKLDiv_expTiltedDist_uniformGridDist_le`.
3. **Asymptotic `O(1/d²)` KL separation (`Theorem 2.7`)**:
   - `discreteKLDiv_bestOfNDist_expTiltedDist_isBigO`,
     `tendsto_sq_mul_discreteKLDiv_bestOfNDist_expTiltedDist`, and `discrete_KL_separation`.

## Source correspondence

* `main_content.tex` (Section 2.4, lines 212–220; Section 6.1,
  lines 461–485) and `appendices_content.tex` (Appendices M–N,
  lines 396–489).
-/

@[expose] public section

open Asymptotics Filter Finset InformationTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2610_01828

/-! ### 1. Discrete uniform grid setup and exact distributions (Eq. (34), (37)) -/

section DiscreteSetup

/-- Discrete uniform distribution `Q(y_i) = 1 / d` on `Y_d = {1/d, ..., d/d}` indexed by `Fin d`. -/
noncomputable def uniformGridDist (d : ℕ) : Fin d → ℝ := fun _ ↦ 1 / (d : ℝ)

/-- Definitional expansion of `uniformGridDist`. -/
theorem uniformGridDist_def (d : ℕ) : uniformGridDist d = fun _ : Fin d ↦ 1 / (d : ℝ) := rfl

/-- Pointwise evaluation of `uniformGridDist`. -/
@[simp] theorem uniformGridDist_apply (d : ℕ) (i : Fin d) : uniformGridDist d i = 1 / (d : ℝ) := rfl

/-- `uniformGridDist d` is a valid probability distribution whenever `1 ≤ d`. -/
theorem isProbDist_uniformGridDist {d : ℕ} (hd : 1 ≤ d) : IsProbDist (uniformGridDist d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨fun _ ↦ div_nonneg zero_le_one hd_pos.le, ?_⟩
  simp only [uniformGridDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_one_div_cancel hd_pos.ne'

/-- Logarithmic reward `r(y_i) = b + ((n - 1) / β) * log ((i + 1) / d)` on `Y_d`. -/
noncomputable def discreteLogReward (b β : ℝ) (n d : ℕ) (i : Fin d) : ℝ :=
  b + ((n - 1 : ℝ) / β) * Real.log (((i : ℕ) + 1 : ℝ) / d)

/-- Definitional expansion of `discreteLogReward`. -/
theorem discreteLogReward_def (b β : ℝ) (n d : ℕ) :
    discreteLogReward b β n d =
      fun i : Fin d ↦ b + ((n - 1 : ℝ) / β) * Real.log (((i : ℕ) + 1 : ℝ) / d) := rfl

/-- Pointwise evaluation of `discreteLogReward`. -/
@[simp] theorem discreteLogReward_apply (b β : ℝ) (n d : ℕ) (i : Fin d) :
    discreteLogReward b β n d i = b + ((n - 1 : ℝ) / β) * Real.log (((i : ℕ) + 1 : ℝ) / d) := rfl

/-- Power sum `S_{d, k} = ∑_{j=1}^d j^k`. -/
noncomputable def powerSum (d k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 d, (j : ℝ) ^ k

/-- Definitional expansion of `powerSum`. -/
theorem powerSum_def (d k : ℕ) : powerSum d k = ∑ j ∈ Finset.Icc 1 d, (j : ℝ) ^ k := rfl

/-- Pointwise evaluation of `powerSum`. -/
@[simp] theorem powerSum_apply (d k : ℕ) : powerSum d k = ∑ j ∈ Finset.Icc 1 d, (j : ℝ) ^ k := rfl

/-- Strict positivity of `powerSum d k` for `1 ≤ d`. -/
theorem powerSum_pos {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : 0 < powerSum d k := by
  rw [powerSum_apply]
  exact Finset.sum_pos (fun j hj ↦ pow_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) k)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd⟩⟩

/-- Strict monotonicity of `discreteLogReward b β n d` on `Fin d` for `β > 0` and `n ≥ 2`. -/
theorem strictMono_discreteLogReward {b β : ℝ} (hβ : 0 < β) {n d : ℕ} (hn : 2 ≤ n) :
    StrictMono (discreteLogReward b β n d) := by
  intro i j hij
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Fin.pos i)
  have hn_pos : (0 : ℝ) < (n - 1 : ℝ) / β :=
    div_pos (by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith) hβ
  have hij_lt : ((i : ℕ) + 1 : ℝ) / d < ((j : ℕ) + 1 : ℝ) / d := by
    gcongr; exact Fin.lt_def.mp hij
  have hlog := mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) hij_lt) hn_pos
  simp only [discreteLogReward_apply]; linarith

private lemma sum_uniformGridDist_filter_le (d : ℕ) (i : Fin d) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin d ↦ z ≤ i), uniformGridDist d z) =
      ((i : ℕ) + 1 : ℝ) / d := by
  have hcard : (Finset.univ.filter (fun z : Fin d ↦ z ≤ i)).card = (i : ℕ) + 1 := by
    symm; rw [← Finset.card_fin ((i : ℕ) + 1)]
    refine Finset.card_bij (fun (k : Fin ((i : ℕ) + 1)) _ ↦ (⟨k, by omega⟩ : Fin d))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by simp; omega)⟩)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun z hz ↦ ?_)
    have hzi : (z : ℕ) ≤ (i : ℕ) := Fin.le_def.mp (Finset.mem_filter.mp hz).2
    exact ⟨⟨z, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [uniformGridDist_apply, hcard, div_eq_mul_inv]

private lemma sum_uniformGridDist_filter_lt (d : ℕ) (i : Fin d) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin d ↦ z < i), uniformGridDist d z) =
      ((i : ℕ) : ℝ) / d := by
  have hcard : (Finset.univ.filter (fun z : Fin d ↦ z < i)).card = (i : ℕ) := by
    symm; rw [← Finset.card_fin (i : ℕ)]
    refine Finset.card_bij (fun (k : Fin (i : ℕ)) _ ↦ (⟨k, by omega⟩ : Fin d))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp)⟩)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun z hz ↦ ?_)
    have hzi : (z : ℕ) < (i : ℕ) := Fin.lt_def.mp (Finset.mem_filter.mp hz).2
    exact ⟨⟨z, hzi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [uniformGridDist_apply, hcard, div_eq_mul_inv]

/-- Closed-form Best-of-`n` distribution on the discrete uniform grid (Eq. (34)):
`q^{best}_n(y_i) = ((i + 1)^n - i^n) / d^n`. -/
theorem bestOfNDist_uniformGridDist (b : ℝ) {β : ℝ} (hβ : 0 < β) {n d : ℕ}
    (hn : 2 ≤ n) (i : Fin d) :
    bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i =
      ((((i : ℕ) + 1 : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (d : ℝ) ^ n) := by
  have hmono := strictMono_discreteLogReward (b := b) (d := d) hβ hn
  rw [bestOfNDist_eq_sub_pow_of_injective (uniformGridDist d) hmono.injective (n - 1) i,
    Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hle : (Finset.univ.filter fun z : Fin d ↦
      discreteLogReward b β n d z ≤ discreteLogReward b β n d i) =
      Finset.univ.filter (fun z : Fin d ↦ z ≤ i) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmono.le_iff_le]
  have hlt : (Finset.univ.filter fun z : Fin d ↦
      discreteLogReward b β n d z < discreteLogReward b β n d i) =
      Finset.univ.filter (fun z : Fin d ↦ z < i) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmono.lt_iff_lt]
  rw [hle, hlt, sum_uniformGridDist_filter_le, sum_uniformGridDist_filter_lt,
    div_pow, div_pow, sub_div]

private lemma uniformGridDist_mul_exp_discreteLogReward (b : ℝ) {β : ℝ} (hβ : 0 < β)
    {n d : ℕ} (hn : 2 ≤ n) (j : Fin d) :
    uniformGridDist d j * Real.exp (β * discreteLogReward b β n d j) =
      (Real.exp (β * b) / (d : ℝ) ^ n) * (((j : ℕ) + 1 : ℝ) ^ (n - 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Fin.pos j)
  have hj_pos : (0 : ℝ) < ((j : ℕ) + 1 : ℝ) / d := by positivity
  rw [uniformGridDist_apply, discreteLogReward_apply]
  have harg : β * (b + ((n - 1 : ℝ) / β) * Real.log (((j : ℕ) + 1 : ℝ) / d)) =
      β * b + ((n - 1 : ℕ) : ℝ) * Real.log (((j : ℕ) + 1 : ℝ) / d) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hβ.ne']
  rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hj_pos, div_pow]
  have hdn : (d : ℝ) * (d : ℝ) ^ (n - 1) = (d : ℝ) ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  rw [← hdn]; field_simp [hd_pos.ne']

private lemma sum_fin_succ_pow (d m : ℕ) :
    (∑ j : Fin d, (((j : ℕ) + 1 : ℝ) ^ m)) = powerSum d m := by
  rw [powerSum_apply]
  refine Finset.sum_bij (fun (j : Fin d) _ ↦ (j : ℕ) + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt j.isLt⟩)
    (fun a _ b _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by
      have h1 := (Finset.mem_Icc.mp hk).1
      have h2 := (Finset.mem_Icc.mp hk).2
      omega⟩, Finset.mem_univ _,
      by dsimp only; have := (Finset.mem_Icc.mp hk).1; omega⟩)
    (fun j _ ↦ by simp)

/-- Closed-form exponentially tilted distribution on the discrete uniform grid (Eq. (37)):
`q_β(y_i) = (i + 1)^{n - 1} / S_{d, n - 1}`, independent of `b` and `β > 0`. -/
theorem expTiltedDist_uniformGridDist (b : ℝ) {β : ℝ} (hβ : 0 < β) {n d : ℕ}
    (hn : 2 ≤ n) (i : Fin d) :
    expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β i =
      (((i : ℕ) + 1 : ℝ) ^ (n - 1)) / powerSum d (n - 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Fin.pos i)
  have hpart : tiltedPartition (uniformGridDist d) (discreteLogReward b β n d) β =
      (Real.exp (β * b) / (d : ℝ) ^ n) * powerSum d (n - 1) := by
    rw [tiltedPartition_def]
    simp_rw [uniformGridDist_mul_exp_discreteLogReward b hβ hn]
    rw [← Finset.mul_sum, sum_fin_succ_pow]
  rw [expTiltedDist_def, uniformGridDist_mul_exp_discreteLogReward b hβ hn i, hpart,
    mul_div_mul_left _ _ (div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ hd_pos.ne'))]

/-- Exact finite-`d` KL divergence `d_KL(q^{best}_n, q_β)` on the discrete uniform grid
(Section 6.1, Eq. (483)). -/
theorem discreteKLDiv_bestOfNDist_expTiltedDist_uniformGridDist (b : ℝ) {β : ℝ} (hβ : 0 < β)
    {n d : ℕ} (hn : 2 ≤ n) :
    discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
      (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β) =
      ∑ i : Fin d,
        ((((i : ℕ) + 1 : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (d : ℝ) ^ n) *
          Real.log (((((i : ℕ) + 1 : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (d : ℝ) ^ n) *
            (powerSum d (n - 1) / (((i : ℕ) + 1 : ℝ) ^ (n - 1)))) := by
  rw [discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bestOfNDist_uniformGridDist b hβ hn i, expTiltedDist_uniformGridDist b hβ hn i,
    div_div_eq_mul_div, mul_div_assoc]

end DiscreteSetup

/-! ### 2. KL feasibility bound for tilted distribution (Lemma 6.4) -/

section Lemma63

private lemma unitRatio_eq_geom_sum (n k : ℕ) (hn : 1 ≤ n) :
    (((k + 1 : ℝ) ^ n - (k : ℝ) ^ n) / ((k + 1 : ℝ) ^ (n - 1))) =
      ∑ m ∈ Finset.range n, (1 - 1 / ((k + 1 : ℝ))) ^ m := by
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hgeom := geom_sum_mul (1 - 1 / ((k + 1 : ℝ))) n
  have hsub : 1 - 1 / ((k + 1 : ℝ)) - 1 = -(1 / ((k + 1 : ℝ))) := by ring
  have hpow : (1 - 1 / ((k + 1 : ℝ))) ^ n = (k : ℝ) ^ n / ((k + 1 : ℝ) ^ n) := by
    have : 1 - 1 / ((k + 1 : ℝ)) = (k : ℝ) / ((k + 1 : ℝ)) := by field_simp [hk1_pos.ne']; ring
    rw [this, div_pow]
  rw [hsub, hpow] at hgeom
  have hneg : (∑ m ∈ Finset.range n, (1 - 1 / ((k + 1 : ℝ))) ^ m) * (1 / ((k + 1 : ℝ))) =
      1 - (k : ℝ) ^ n / ((k + 1 : ℝ) ^ n) := by linarith
  have hmul : (∑ m ∈ Finset.range n, (1 - 1 / ((k + 1 : ℝ))) ^ m) =
      (1 - (k : ℝ) ^ n / ((k + 1 : ℝ) ^ n)) * ((k + 1 : ℝ)) := by
    calc (∑ m ∈ Finset.range n, (1 - 1 / ((k + 1 : ℝ))) ^ m)
        = ((∑ m ∈ Finset.range n, (1 - 1 / ((k + 1 : ℝ))) ^ m) * (1 / ((k + 1 : ℝ)))) *
            ((k + 1 : ℝ)) := by field_simp [hk1_pos.ne']
      _ = (1 - (k : ℝ) ^ n / ((k + 1 : ℝ) ^ n)) * ((k + 1 : ℝ)) := by rw [hneg]
  rw [hmul]
  have hkn : (k + 1 : ℝ) ^ n = (k + 1 : ℝ) * (k + 1 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hkn]; field_simp [hk1_pos.ne']

private lemma unitRatio_mono {n : ℕ} (hn : 2 ≤ n) :
    Monotone (fun k : ℕ ↦ (((k + 1 : ℝ) ^ n - (k : ℝ) ^ n) / ((k + 1 : ℝ) ^ (n - 1)))) := by
  intro k₁ k₂ hk; dsimp only
  rw [unitRatio_eq_geom_sum n k₁ (by omega), unitRatio_eq_geom_sum n k₂ (by omega)]
  refine Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ ?_ ?_ m
  · have : 1 / ((k₁ + 1 : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k₁ + 1)) (by positivity)
    linarith
  · have hdiv : 1 / ((k₂ + 1 : ℝ)) ≤ 1 / ((k₁ + 1 : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k₁ + 1 ≤ k₂ + 1))
    linarith

/-- Monotonicity of the likelihood ratio `q^{best}_n(y_i) / q_β(y_i)` on `Fin d`
(Appendix M, Eq. (401)). -/
theorem monotone_likelihoodRatio_uniformGridDist (b : ℝ) {β : ℝ} (hβ : 0 < β) {n d : ℕ}
    (hn : 2 ≤ n) :
    Monotone (fun i : Fin d ↦
      bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i /
        expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β i) := by
  intro i j hij; dsimp only
  have hd1 : 1 ≤ d := Fin.pos i
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hS_pos : 0 < powerSum d (n - 1) := powerSum_pos hd1 (n - 1)
  have hrew : ∀ x : Fin d,
      bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) x /
        expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β x =
        (powerSum d (n - 1) / (d : ℝ) ^ n) *
          ((((x : ℕ) + 1 : ℝ) ^ n - ((x : ℕ) : ℝ) ^ n) / (((x : ℕ) + 1 : ℝ) ^ (n - 1))) := by
    intro x
    rw [bestOfNDist_uniformGridDist b hβ hn x, expTiltedDist_uniformGridDist b hβ hn x]
    have hx_ne : (((x : ℕ) + 1 : ℝ) ^ (n - 1)) ≠ 0 := by positivity
    field_simp [hd_pos.ne', hS_pos.ne', hx_ne]
  rw [hrew i, hrew j]
  exact mul_le_mul_of_nonneg_left (unitRatio_mono hn (Fin.le_def.mp hij)) (by positivity)

private lemma mul_log_sub_mul_log_ge {u m : ℝ} (hu : 0 ≤ u) (hm : 0 < m) :
    (Real.log m + 1) * (u - m) ≤ u * Real.log u - m * Real.log m := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hm hu_pos)
    rw [Real.log_div hm.ne' hu_pos.ne', div_sub_one hu_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    rw [mul_div_cancel₀ _ hu_pos.ne'] at hmul
    linarith

private lemma exists_crossing_of_monotone_ratio {d : ℕ} (hd : 1 ≤ d) {p q : Fin d → ℝ}
    (hq_pos : ∀ i, 0 < q i) (hsum : ∑ i : Fin d, p i = ∑ i : Fin d, q i)
    (hmono : Monotone (fun i ↦ p i / q i)) :
    ∃ i₀ : Fin d, (∀ i ≤ i₀, p i ≤ q i) ∧ (∀ i, i₀ < i → q i ≤ p i) := by
  by_cases hall_le : ∀ i : Fin d, p i / q i ≤ 1
  · refine ⟨⟨d - 1, by omega⟩, fun i _ ↦ (div_le_one (hq_pos i)).mp (hall_le i), fun i hi ↦ ?_⟩
    exfalso; have hlt := Fin.lt_def.mp hi; dsimp only at hlt; have := i.isLt; omega
  · push Not at hall_le
    by_cases hex_le : ∃ i : Fin d, p i / q i ≤ 1
    · let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ p i / q i ≤ 1)
      have hS_ne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex_le; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨S.max' hS_ne, fun i hi ↦ (div_le_one (hq_pos i)).mp
        ((hmono hi).trans (Finset.mem_filter.mp (S.max'_mem hS_ne)).2), fun i hi ↦ ?_⟩
      have hgt : 1 < p i / q i := by
        by_contra hle
        exact (not_lt_of_ge (S.le_max' i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩))) hi
      exact ((one_lt_div (hq_pos i)).mp hgt).le
    · push Not at hex_le; exfalso
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have hlt : ∑ i : Fin d, q i < ∑ i : Fin d, p i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          fun i _ ↦ (one_lt_div (hq_pos i)).mp (hex_le i)
      linarith

/-- Majorization KL inequality on the discrete uniform grid (Appendix M, Eq. (409)):
`d_KL(q_β, Q) ≤ d_KL(q^{best}_n, Q)`. -/
theorem discreteKLDiv_expTiltedDist_le_bestOfNDist_uniformGridDist (b : ℝ) {β : ℝ} (hβ : 0 < β)
    {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    discreteKLDiv (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β)
      (uniformGridDist d) ≤
      discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
        (uniformGridDist d) := by
  let Q := uniformGridDist d
  let r := discreteLogReward b β n d
  let p := bestOfNDist Q r (n - 1)
  let q := expTiltedDist Q r β
  have hQ : IsProbDist Q := isProbDist_uniformGridDist hd
  have hp : IsProbDist p := isProbDist_bestOfNDist hQ r (n - 1)
  have hq : IsProbDist q := isProbDist_expTiltedDist hQ r β
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hS_pos : 0 < powerSum d (n - 1) := powerSum_pos hd (n - 1)
  have hq_pos : ∀ i : Fin d, 0 < q i := fun i ↦ by
    dsimp [q, Q, r]; rw [expTiltedDist_uniformGridDist b hβ hn i]; positivity
  have hp_pos : ∀ i : Fin d, 0 < p i := fun i ↦ by
    dsimp [p, Q, r]; rw [bestOfNDist_uniformGridDist b hβ hn i]
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (Nat.cast_nonneg _) (by omega)))
      (pow_pos hd_pos n)
  have hq_mono : Monotone q := fun i j hij ↦ by
    dsimp [q, Q, r]
    rw [expTiltedDist_uniformGridDist b hβ hn i, expTiltedDist_uniformGridDist b hβ hn j]
    gcongr; exact Fin.le_def.mp hij
  obtain ⟨i₀, hi₀_le, hi₀_gt⟩ := exists_crossing_of_monotone_ratio hd hq_pos
    (hp.sum_eq_one.trans hq.sum_eq_one.symm) (monotone_likelihoodRatio_uniformGridDist b hβ hn)
  have hdiff : discreteKLDiv p Q - discreteKLDiv q Q =
      ∑ i : Fin d, (p i * Real.log (p i) - q i * Real.log (q i)) := by
    rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin d,
        p i * Real.log (p i / Q i) - q i * Real.log (q i / Q i) =
          (p i * Real.log (p i) - q i * Real.log (q i)) + (p i - q i) * Real.log d := fun i ↦ by
      have hQi : Q i = (d : ℝ)⁻¹ := one_div (d : ℝ)
      rw [hQi, div_inv_eq_mul, div_inv_eq_mul,
        Real.log_mul (hp_pos i).ne' hd_pos.ne', Real.log_mul (hq_pos i).ne' hd_pos.ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hp.sum_eq_one, hq.sum_eq_one, sub_self, zero_mul, add_zero]
  have htan : ∑ i : Fin d, (Real.log (q i) + 1) * (p i - q i) ≤
      ∑ i : Fin d, (p i * Real.log (p i) - q i * Real.log (q i)) :=
    Finset.sum_le_sum fun i _ ↦ mul_log_sub_mul_log_ge (hp_pos i).le (hq_pos i)
  have hlin : ∑ i : Fin d, (Real.log (q i) + 1) * (p i - q i) =
      ∑ i : Fin d, Real.log (q i) * (p i - q i) := by
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hp.sum_eq_one, hq.sum_eq_one, sub_self, add_zero]
  have hcross : 0 ≤ ∑ i : Fin d, Real.log (q i) * (p i - q i) := by
    calc (0 : ℝ) = ∑ i : Fin d, Real.log (q i₀) * (p i - q i) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one,
            sub_self, mul_zero]
      _ ≤ ∑ i : Fin d, Real.log (q i) * (p i - q i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases le_or_gt i i₀ with hle | hgt
          · have := Real.log_le_log (hq_pos i) (hq_mono hle)
            have := sub_nonpos.mpr (hi₀_le i hle)
            nlinarith
          · have := Real.log_le_log (hq_pos i₀) (hq_mono hgt.le)
            have := sub_nonneg.mpr (hi₀_gt i hgt)
            nlinarith
  linarith

private noncomputable def klAntideriv (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x ^ n * Real.log ((n : ℝ) * x ^ (n - 1)) - ((n - 1 : ℝ) / n) * x ^ n

private lemma continuous_klAntideriv {n : ℕ} (hn : 2 ≤ n) : Continuous (klAntideriv n) := by
  have hn1 : 1 ≤ n := by omega
  let g : ℝ → ℝ := fun x ↦
    if x ≤ 0 then 0 else
      x ^ n * Real.log (n : ℝ) + ((n - 1 : ℕ) : ℝ) * (x ^ (n - 1) * (x * Real.log x)) -
        ((n - 1 : ℝ) / n) * x ^ n
  have heq : klAntideriv n = g := by
    ext x; dsimp [klAntideriv, g]; split_ifs with hx
    · rfl
    · push Not at hx
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Real.log_mul hn_pos.ne' (pow_ne_zero _ hx.ne'), Real.log_pow,
        show x ^ n = x ^ (n - 1) * x by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]]
      ring
  rw [heq]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun x hx0 ↦ ?_
  · exact ((continuous_pow n).mul continuous_const).add
      (continuous_const.mul ((continuous_pow (n - 1)).mul Real.continuous_mul_log)) |>.sub
      (continuous_const.mul (continuous_pow n))
  · simp [hx0, zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0)]

private lemma hasDerivAt_klAntideriv {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (klAntideriv n) ((n : ℝ) * x ^ (n - 1) * Real.log ((n : ℝ) * x ^ (n - 1))) x := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hev : klAntideriv n =ᶠ[𝓝 x]
      fun y ↦ y ^ n * Real.log ((n : ℝ) * y ^ (n - 1)) - ((n - 1 : ℝ) / n) * y ^ n := by
    filter_upwards [Ioi_mem_nhds hx] with y hy; simp [klAntideriv, not_le.mpr hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
    simpa using hasDerivAt_pow n x
  have h2 : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * y ^ (n - 1))
      ((n : ℝ) * (((n - 1 : ℕ) : ℝ) * x ^ (n - 2))) x := by
    have hp := (hasDerivAt_pow (n - 1) x).const_mul (n : ℝ)
    rwa [show n - 1 - 1 = n - 2 by omega] at hp
  refine ((h1.mul (h2.log (by positivity))).sub (h1.const_mul ((n - 1 : ℝ) / n))).congr_deriv ?_
  rw [Nat.cast_sub hn1, Nat.cast_one,
    show x ^ n = x ^ (n - 2) * x ^ 2 by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ n), pow_add],
    show x ^ (n - 1) = x ^ (n - 2) * x by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 1),
        show n - 1 - 1 = n - 2 by omega, pow_succ]]
  field_simp [hx.ne', hn_pos.ne']; ring

private lemma klAntideriv_sub_ge {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    let m := (b ^ n - a ^ n) / (b - a)
    (b - a) * (m * Real.log m) ≤ klAntideriv n b - klAntideriv n a := by
  intro m
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hm_pos : 0 < m := div_pos (sub_pos.mpr (pow_lt_pow_left₀ hab ha (by omega))) hba_pos
  let H : ℝ → ℝ := fun x ↦
    klAntideriv n x - (m * Real.log m * x + (Real.log m + 1) * (x ^ n - m * x))
  have hderiv_at : ∀ x ∈ interior (Set.Icc a b),
      HasDerivAt H
        ((n : ℝ) * x ^ (n - 1) * Real.log ((n : ℝ) * x ^ (n - 1)) -
          (m * Real.log m + (Real.log m + 1) * ((n : ℝ) * x ^ (n - 1) - m))) x := by
    intro x hx; rw [interior_Icc] at hx
    refine (hasDerivAt_klAntideriv hn (lt_of_le_of_lt ha hx.1)).sub ?_
    have hx1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
    have hxn : HasDerivAt (fun y : ℝ ↦ y ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
      simpa using hasDerivAt_pow n x
    exact ((hx1.const_mul (m * Real.log m)).add
      ((hxn.sub (hx1.const_mul m)).const_mul (Real.log m + 1))).congr_deriv (by ring)
  have hmono : MonotoneOn H (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((continuous_klAntideriv hn).continuousOn.sub (by fun_prop))
      (fun x hx ↦ (hderiv_at x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv_at x hx).deriv]
        have hx' := interior_Icc (α := ℝ) ▸ hx
        have hx_pos : 0 < x := lt_of_le_of_lt ha hx'.1
        have htan := mul_log_sub_mul_log_ge (u := (n : ℝ) * x ^ (n - 1)) (by positivity) hm_pos
        linarith)
  have hle := hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab.le
  dsimp [H] at hle
  have hbn : b ^ n - a ^ n = m * (b - a) := (div_mul_cancel₀ _ hba_pos.ne').symm
  have hbn_log : Real.log m * (b ^ n - a ^ n) = Real.log m * (m * (b - a)) :=
    congr_arg (Real.log m * ·) hbn
  ring_nf at hle hbn hbn_log ⊢; linarith

private lemma sum_fin_succ_sub (f : ℕ → ℝ) (d : ℕ) :
    (∑ i : Fin d, (f ((i : ℕ) + 1) - f (i : ℕ))) = f d - f 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

/-- Continuous-limit KL upper bound for Best-of-`n` on the discrete uniform grid
(Appendix M, Eq. (418)–(424)): `d_KL(q^{best}_n, Q) ≤ log n - (n - 1) / n`. -/
theorem discreteKLDiv_bestOfNDist_uniformGridDist_le (b : ℝ) {β : ℝ} (hβ : 0 < β) {n d : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) :
    discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
      (uniformGridDist d) ≤ Real.log n - (n - 1 : ℝ) / n := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdn : (d : ℝ) * (d : ℝ) ^ (n - 1) = (d : ℝ) ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  rw [discreteKLDiv_eq_sum]
  have hterm : ∀ i : Fin d,
      bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i *
        Real.log (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i /
          uniformGridDist d i) ≤
        klAntideriv n (((i : ℕ) + 1 : ℝ) / d) - klAntideriv n ((i : ℝ) / d) := by
    intro i
    rw [bestOfNDist_uniformGridDist b hβ hn i, uniformGridDist_apply]
    have hstep := klAntideriv_sub_ge hn (by positivity : (0 : ℝ) ≤ (i : ℝ) / d)
      (by gcongr; linarith : (i : ℝ) / d < ((i : ℕ) + 1 : ℝ) / d)
    have hba : ((i : ℕ) + 1 : ℝ) / d - (i : ℝ) / d = 1 / (d : ℝ) := by ring
    have hm : ((((i : ℕ) + 1 : ℝ) / d) ^ n - ((i : ℝ) / d) ^ n) /
        (((i : ℕ) + 1 : ℝ) / d - (i : ℝ) / d) =
        (((i : ℕ) + 1 : ℝ) ^ n - ((i : ℝ) ^ n)) / (d : ℝ) ^ (n - 1) := by
      rw [hba, div_pow, div_pow, sub_div, ← hdn]; field_simp [hd_pos.ne']
    have hdiv : ((((i : ℕ) + 1 : ℝ) ^ n - ((i : ℝ) ^ n)) / (d : ℝ) ^ n) / (1 / (d : ℝ)) =
        (((i : ℕ) + 1 : ℝ) ^ n - ((i : ℝ) ^ n)) / (d : ℝ) ^ (n - 1) := by
      rw [← hdn]; field_simp [hd_pos.ne']
    rw [hdiv]
    have hmul_eq : ((((i : ℕ) + 1 : ℝ) ^ n - ((i : ℝ) ^ n)) / (d : ℝ) ^ n) *
        Real.log ((((i : ℕ) + 1 : ℝ) ^ n - ((i : ℝ) ^ n)) / (d : ℝ) ^ (n - 1)) =
        (((i : ℕ) + 1 : ℝ) / d - (i : ℝ) / d) *
          (((((i : ℕ) + 1 : ℝ) / d) ^ n - ((i : ℝ) / d) ^ n) /
            (((i : ℕ) + 1 : ℝ) / d - (i : ℝ) / d) *
            Real.log (((((i : ℕ) + 1 : ℝ) / d) ^ n - ((i : ℝ) / d) ^ n) /
              (((i : ℕ) + 1 : ℝ) / d - (i : ℝ) / d))) := by
      rw [hm, hba, ← hdn]; ring
    linarith
  calc ∑ i : Fin d,
        bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i *
          Real.log (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i /
            uniformGridDist d i)
      ≤ ∑ i : Fin d, (klAntideriv n (((i : ℕ) + 1 : ℝ) / d) - klAntideriv n ((i : ℝ) / d)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = klAntideriv n ((d : ℝ) / d) - klAntideriv n ((0 : ℝ) / d) := by
        simpa using sum_fin_succ_sub (fun k : ℕ ↦ klAntideriv n ((k : ℝ) / d)) d
    _ = Real.log n - (n - 1 : ℝ) / n := by
        rw [div_self hd_pos.ne', zero_div]; simp [klAntideriv]

/-- **Lemma 6.4 (`lem:dKL_discrete_Q`)**: For `d ≥ 1`, `n ≥ 2`, and `β > 0`, the exponentially
tilted distribution `q_β` on `Y_d` satisfies `d_KL(q_β, Q) ≤ log n - (n - 1) / n`. -/
theorem discreteKLDiv_expTiltedDist_uniformGridDist_le (b : ℝ) {β : ℝ} (hβ : 0 < β) {n d : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) :
    discreteKLDiv (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β)
      (uniformGridDist d) ≤ Real.log n - (n - 1 : ℝ) / n :=
  (discreteKLDiv_expTiltedDist_le_bestOfNDist_uniformGridDist b hβ hn hd).trans
    (discreteKLDiv_bestOfNDist_uniformGridDist_le b hβ hn hd)

end Lemma63

/-! ### 3. Asymptotic `O(1/d²)` KL separation (Theorem 2.7) -/

section Theorem27

private lemma sub_pow_two_expansion (n : ℕ) (hn : 3 ≤ n) (x : ℝ) :
    x ^ n - (x - 1) ^ n - ((n : ℝ) * x ^ (n - 1) - (n * (n - 1) : ℝ) / 2 * x ^ (n - 2)) =
      -(∑ m ∈ Finset.range (n - 2), x ^ m * (-1 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ)) := by
  rw [show x - 1 = x + (-1 : ℝ) by ring, add_pow,
    show n + 1 = (n - 2) + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, show (n - 2) + 2 = n by omega, show (n - 2) + 1 = n - 1 by omega]
  have hch1 : Nat.choose n (n - 1) = n := by
    rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
      Nat.choose_one_right]
  have hch2 : (Nat.choose n (n - 2) : ℝ) = (n * (n - 1) : ℝ) / 2 := by
    rw [← Nat.choose_symm (by omega : n - 2 ≤ n), show n - (n - 2) = 2 by omega,
      Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
  rw [Nat.sub_self, show n - (n - 1) = 1 by omega, show n - (n - 2) = 2 by omega,
    Nat.choose_self, hch1, hch2]
  simp only [mul_one, pow_zero, Nat.cast_one, pow_one]; ring

private lemma exists_unitRatio_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ℕ, 1 ≤ i →
      |(((i : ℝ) ^ n - ((i - 1 : ℕ) : ℝ) ^ n) / (i : ℝ) ^ (n - 1)) -
        ((n : ℝ) - (n * (n - 1) : ℝ) / (2 * (i : ℝ)))| ≤ M / (i : ℝ) ^ 2 := by
  refine ⟨∑ m ∈ Finset.range (n - 2), (Nat.choose n m : ℝ),
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, fun i hi ↦ ?_⟩
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub hi, Nat.cast_one]
  have hpow1 : (i : ℝ) ^ (n - 1) = (i : ℝ) ^ (n - 2) * (i : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 1),
      show n - 1 - 1 = n - 2 by omega, pow_succ]
  have hpow2 : (i : ℝ) ^ (n - 1) = (i : ℝ) ^ (n - 3) * (i : ℝ) ^ 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ n - 1),
      show n - 1 - 2 = n - 3 by omega, pow_add]
  have hdiv_main : ((n : ℝ) * (i : ℝ) ^ (n - 1) - (n * (n - 1) : ℝ) / 2 * (i : ℝ) ^ (n - 2)) /
      (i : ℝ) ^ (n - 1) = (n : ℝ) - (n * (n - 1) : ℝ) / (2 * (i : ℝ)) := by
    rw [hpow1]; field_simp [hi_pos.ne']
  rw [← hdiv_main, ← sub_div, abs_div, abs_of_pos (pow_pos hi_pos _), sub_pow_two_expansion n hn,
    abs_neg]
  have hsum_le :
      |∑ m ∈ Finset.range (n - 2), (i : ℝ) ^ m * (-1 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ)| ≤
        (∑ m ∈ Finset.range (n - 2), (Nat.choose n m : ℝ)) * (i : ℝ) ^ (n - 3) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm_le : m ≤ n - 3 := by have := Finset.mem_range.mp hm; omega
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hi_pos.le _), abs_pow, abs_neg, abs_one,
      one_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hi) hm_le) (Nat.cast_nonneg _)
  calc |∑ m ∈ Finset.range (n - 2), (i : ℝ) ^ m * (-1 : ℝ) ^ (n - m) * (Nat.choose n m : ℝ)| /
        (i : ℝ) ^ (n - 1)
      ≤ ((∑ m ∈ Finset.range (n - 2), (Nat.choose n m : ℝ)) * (i : ℝ) ^ (n - 3)) /
          (i : ℝ) ^ (n - 1) := div_le_div_of_nonneg_right hsum_le (pow_nonneg hi_pos.le _)
    _ = (∑ m ∈ Finset.range (n - 2), (Nat.choose n m : ℝ)) / (i : ℝ) ^ 2 := by
        rw [hpow2]; field_simp [hi_pos.ne']

private lemma add_pow_two_expansion (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    (x + 1) ^ (k + 1) - x ^ (k + 1) =
      ((k + 1 : ℕ) : ℝ) * x ^ k + ((k + 1) * k : ℝ) / 2 * x ^ (k - 1) +
        ∑ m ∈ Finset.range (k - 1), x ^ m * (Nat.choose (k + 1) m : ℝ) := by
  rw [add_pow, show k + 2 = (k - 1) + 3 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, show (k - 1) + 2 = k + 1 by omega,
    show (k - 1) + 1 = k by omega]
  have hchk : Nat.choose (k + 1) k = k + 1 := by
    rw [← Nat.choose_symm (by omega : k ≤ k + 1), show k + 1 - k = 1 by omega,
      Nat.choose_one_right]
  have hchk1 : (Nat.choose (k + 1) (k - 1) : ℝ) = ((k + 1) * k : ℝ) / 2 := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k + 1), show k + 1 - (k - 1) = 2 by omega,
      Nat.choose_two_right,
      Nat.cast_div (Nat.even_mul_pred_self (k + 1)).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k + 1), Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]; ring
  simp only [one_pow, mul_one, Nat.choose_self, hchk, hchk1, Nat.cast_add, Nat.cast_one]; ring

private lemma exists_powerSum_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d →
      |powerSum d k - ((d : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (d : ℝ) ^ k / 2)| ≤
        C * (d : ℝ) ^ (k - 1) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let B : ℝ := (∑ m ∈ Finset.range (k - 1), (Nat.choose (k + 1) m : ℝ)) / ((k : ℝ) + 1) +
    (∑ m ∈ Finset.range (k - 1), (Nat.choose k m : ℝ)) / 2
  refine ⟨2 * B + 1, by positivity, fun d hd ↦ ?_⟩
  have hpowk_exp : ∀ x : ℝ, (x + 1) ^ k - x ^ k =
      (k : ℝ) * x ^ (k - 1) + ∑ m ∈ Finset.range (k - 1), x ^ m * (Nat.choose k m : ℝ) := fun x ↦ by
    rw [add_pow, show k + 1 = (k - 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      show (k - 1) + 1 = k by omega]
    have hch : Nat.choose k (k - 1) = k := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
        Nat.choose_one_right]
    simp only [one_pow, mul_one, Nat.sub_self, Nat.choose_self, Nat.cast_one, hch]; ring
  let T : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (k + 1) / ((k : ℝ) + 1) - (m : ℝ) ^ k / 2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hstep : ∀ i : Fin d,
      |(((i : ℕ) + 1 : ℝ) ^ k) - (T ((i : ℕ) + 2) - T ((i : ℕ) + 1))| ≤
        B * (((i : ℕ) + 1 : ℝ) ^ (k - 2)) := by
    intro i
    have hj_ge1 : (1 : ℝ) ≤ ((i : ℕ) + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ (i : ℕ) + 1)
    have hid : (((i : ℕ) + 1 : ℝ) ^ k) - (T ((i : ℕ) + 2) - T ((i : ℕ) + 1)) =
        (∑ m ∈ Finset.range (k - 1), (((i : ℕ) + 1 : ℝ) ^ m) * (Nat.choose k m : ℝ)) / 2 -
        (∑ m ∈ Finset.range (k - 1), (((i : ℕ) + 1 : ℝ) ^ m) * (Nat.choose (k + 1) m : ℝ)) /
          ((k : ℝ) + 1) := by
      dsimp [T]
      have h2 : (((i : ℕ) + 2 : ℕ) : ℝ) = ((i : ℕ) + 1 : ℝ) + 1 := by push_cast; ring
      have h1 : (((i : ℕ) + 1 : ℕ) : ℝ) = ((i : ℕ) + 1 : ℝ) := by push_cast; ring
      rw [h2, h1, show (((i : ℕ) + 1 : ℝ) + 1) ^ (k + 1) / ((k : ℝ) + 1) -
          (((i : ℕ) + 1 : ℝ) + 1) ^ k / 2 -
          (((i : ℕ) + 1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) - ((i : ℕ) + 1 : ℝ) ^ k / 2) =
          ((((i : ℕ) + 1 : ℝ) + 1) ^ (k + 1) - ((i : ℕ) + 1 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) -
            ((((i : ℕ) + 1 : ℝ) + 1) ^ k - ((i : ℕ) + 1 : ℝ) ^ k) / 2 by ring,
        add_pow_two_expansion k hk (((i : ℕ) + 1 : ℝ)), hpowk_exp (((i : ℕ) + 1 : ℝ))]
      push_cast; field_simp [hk1_pos.ne']; ring
    rw [hid]
    have hb : ∀ f : ℕ → ℝ, (∀ m, 0 ≤ f m) →
        |∑ m ∈ Finset.range (k - 1), (((i : ℕ) + 1 : ℝ) ^ m) * f m| ≤
          (∑ m ∈ Finset.range (k - 1), f m) * (((i : ℕ) + 1 : ℝ) ^ (k - 2)) := fun f hf ↦ by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm_le : m ≤ k - 2 := by have := Finset.mem_range.mp hm; omega
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (hf m)), mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj_ge1 hm_le) (hf m)
    have htri := (abs_add_le
      ((∑ m ∈ Finset.range (k - 1), (((i : ℕ) + 1 : ℝ) ^ m) * (Nat.choose k m : ℝ)) / 2)
      (-((∑ m ∈ Finset.range (k - 1), (((i : ℕ) + 1 : ℝ) ^ m) * (Nat.choose (k + 1) m : ℝ)) /
        ((k : ℝ) + 1)))).trans (by rw [abs_neg])
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_div, abs_of_pos hk1_pos] at htri
    have hd1 := div_le_div_of_nonneg_right
      (hb (fun m ↦ (Nat.choose k m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)) (by positivity : (0 : ℝ) ≤ 2)
    have hd2 := div_le_div_of_nonneg_right
      (hb (fun m ↦ (Nat.choose (k + 1) m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)) hk1_pos.le
    dsimp [B]
    rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_eq_add_neg] at *
    linarith
  have hsum_err : |powerSum d k - (T (d + 1) - T 1)| ≤ B * (d : ℝ) ^ (k - 1) := by
    rw [← sum_fin_succ_pow, ← sum_fin_succ_sub (fun m ↦ T (m + 1)) d, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin d, ((((i : ℕ) + 1 : ℝ) ^ k) - (T ((i : ℕ) + 2) - T ((i : ℕ) + 1)))|
        ≤ ∑ i : Fin d, |(((i : ℕ) + 1 : ℝ) ^ k) - (T ((i : ℕ) + 2) - T ((i : ℕ) + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, B * (d : ℝ) ^ (k - 2) := Finset.sum_le_sum fun i _ ↦
          (hstep i).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast i.isLt) _) (by positivity))
      _ = B * ((d : ℝ) * (d : ℝ) ^ (k - 2)) := by simp; ring
      _ ≤ B * (d : ℝ) ^ (k - 1) := by
          rcases eq_or_lt_of_le hk with rfl | hk2
          · simp [B]
          · rw [show (d : ℝ) * (d : ℝ) ^ (k - 2) = (d : ℝ) ^ (k - 1) by
              conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k - 1),
                show k - 1 - 1 = k - 2 by omega, pow_succ']]
  have hend_err : |(T (d + 1) - T 1) -
      ((d : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (d : ℝ) ^ k / 2)| ≤ (B + 1) * (d : ℝ) ^ (k - 1) := by
    have hid2 : (T (d + 1) - T 1) - ((d : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (d : ℝ) ^ k / 2) =
        ((∑ m ∈ Finset.range (k - 1), (d : ℝ) ^ m * (Nat.choose (k + 1) m : ℝ)) / ((k : ℝ) + 1) -
          (∑ m ∈ Finset.range (k - 1), (d : ℝ) ^ m * (Nat.choose k m : ℝ)) / 2) +
        (1 / 2 - 1 / ((k : ℝ) + 1)) := by
      dsimp [T]; push_cast; simp only [one_pow]
      rw [show ((d : ℝ) + 1) ^ (k + 1) / ((k : ℝ) + 1) - ((d : ℝ) + 1) ^ k / 2 -
            (1 / ((k : ℝ) + 1) - 1 / 2) -
            ((d : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (d : ℝ) ^ k / 2) =
          (((d : ℝ) + 1) ^ (k + 1) - (d : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) -
            (((d : ℝ) + 1) ^ k - (d : ℝ) ^ k) / 2 - (d : ℝ) ^ k +
            (1 / 2 - 1 / ((k : ℝ) + 1)) by ring,
        add_pow_two_expansion k hk (d : ℝ), hpowk_exp (d : ℝ)]
      push_cast; field_simp [hk1_pos.ne']; ring
    rw [hid2]
    have hb : ∀ f : ℕ → ℝ, (∀ m, 0 ≤ f m) →
        |∑ m ∈ Finset.range (k - 1), (d : ℝ) ^ m * f m| ≤
          (∑ m ∈ Finset.range (k - 1), f m) * (d : ℝ) ^ (k - 1) := fun f hf ↦ by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm_le : m ≤ k - 1 := by have := Finset.mem_range.mp hm; omega
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hd_pos.le _) (hf m)), mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd_ge1 hm_le) (hf m)
    have ht1 := abs_add_le
      ((∑ m ∈ Finset.range (k - 1), (d : ℝ) ^ m * (Nat.choose (k + 1) m : ℝ)) / ((k : ℝ) + 1) -
        (∑ m ∈ Finset.range (k - 1), (d : ℝ) ^ m * (Nat.choose k m : ℝ)) / 2)
      (1 / 2 - 1 / ((k : ℝ) + 1))
    have ht2 := (abs_add_le
      ((∑ m ∈ Finset.range (k - 1), (d : ℝ) ^ m * (Nat.choose (k + 1) m : ℝ)) / ((k : ℝ) + 1))
      (-((∑ m ∈ Finset.range (k - 1), (d : ℝ) ^ m * (Nat.choose k m : ℝ)) / 2))).trans
      (by rw [abs_neg])
    rw [abs_div, abs_of_pos hk1_pos, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2),
      ← sub_eq_add_neg] at ht2
    have hconst : |1 / 2 - 1 / ((k : ℝ) + 1)| ≤ 1 * (d : ℝ) ^ (k - 1) := by
      have h1 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hk1_pos.le
      have h3 : (1 : ℝ) ≤ (d : ℝ) ^ (k - 1) := one_le_pow₀ hd_ge1
      rw [abs_le]; constructor <;> linarith
    have hd1 := div_le_div_of_nonneg_right
      (hb (fun m ↦ (Nat.choose (k + 1) m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)) hk1_pos.le
    have hd2 := div_le_div_of_nonneg_right
      (hb (fun m ↦ (Nat.choose k m : ℝ)) (fun _ ↦ Nat.cast_nonneg _)) (by positivity : (0 : ℝ) ≤ 2)
    dsimp [B]
    linarith [show ((∑ m ∈ Finset.range (k - 1), (Nat.choose (k + 1) m : ℝ)) / ((k : ℝ) + 1) +
        (∑ m ∈ Finset.range (k - 1), (Nat.choose k m : ℝ)) / 2 + 1) * (d : ℝ) ^ (k - 1) =
        ((∑ m ∈ Finset.range (k - 1), (Nat.choose (k + 1) m : ℝ)) * (d : ℝ) ^ (k - 1)) /
          ((k : ℝ) + 1) +
        ((∑ m ∈ Finset.range (k - 1), (Nat.choose k m : ℝ)) * (d : ℝ) ^ (k - 1)) / 2 +
        1 * (d : ℝ) ^ (k - 1) by ring]
  have hcomb := abs_add_le (powerSum d k - (T (d + 1) - T 1))
    ((T (d + 1) - T 1) - ((d : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (d : ℝ) ^ k / 2))
  rw [show powerSum d k - ((d : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (d : ℝ) ^ k / 2) =
      (powerSum d k - (T (d + 1) - T 1)) +
      ((T (d + 1) - T 1) - ((d : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (d : ℝ) ^ k / 2)) by ring]
  linarith [show (2 * B + 1) * (d : ℝ) ^ (k - 1) =
    B * (d : ℝ) ^ (k - 1) + (B + 1) * (d : ℝ) ^ (k - 1) by ring]

private lemma powerSum_le_pow_succ (d k : ℕ) : powerSum d k ≤ (d : ℝ) ^ (k + 1) := by
  rw [powerSum_apply]
  calc ∑ j ∈ Finset.Icc 1 d, (j : ℝ) ^ k
      ≤ ∑ _j ∈ Finset.Icc 1 d, (d : ℝ) ^ k := Finset.sum_le_sum fun j hj ↦
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hj).2) k
    _ = (d : ℝ) ^ (k + 1) := by simp [Nat.card_Icc, pow_succ']

private lemma exists_powerSum_sub_ratio_bound {n r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, 1 ≤ d → (d : ℝ) ^ n / (2 * (n : ℝ)) ≤ powerSum d (n - 1) →
      |powerSum d (n - r) / powerSum d (n - 1) -
        (n : ℝ) / (((n : ℝ) - (r : ℝ) + 1) * (d : ℝ) ^ (r - 1))| ≤ K / (d : ℝ) ^ r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnr_cast : ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; push_cast at hnr_cast
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) + 1 := by linarith
  obtain ⟨C₁, hC1_nn, hC1⟩ := exists_powerSum_bound (n - 1) (by omega)
  obtain ⟨Cr, hCr_nn, hCr⟩ := exists_powerSum_bound (n - r) (by omega)
  refine ⟨2 * (n : ℝ) * ((n : ℝ) * Cr + (n : ℝ) + (n : ℝ) * C₁), by positivity,
    fun d hd hS_lower ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hS_pos : 0 < powerSum d (n - 1) := powerSum_pos hd (n - 1)
  have hS1 := hC1 d hd
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show n - 1 + 1 = n by omega, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring] at hS1
  have hSr := hCr d hd
  rw [Nat.cast_sub (by omega : r ≤ n)] at hSr
  have hdn_r : (d : ℝ) ^ n = (d : ℝ) ^ (n - r) * (d : ℝ) ^ r := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : r ≤ n), pow_add]
  have hdn_r1 : (d : ℝ) ^ (n - 1) = (d : ℝ) ^ (n - r) * (d : ℝ) ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : r - 1 ≤ n - 1),
      show n - 1 - (r - 1) = n - r by omega, pow_add]
  have hnum : |((n : ℝ) - (r : ℝ) + 1) * powerSum d (n - r) -
      (n : ℝ) * (powerSum d (n - 1) / (d : ℝ) ^ (r - 1))| ≤
      ((n : ℝ) * Cr + (n : ℝ) + (n : ℝ) * C₁) * (d : ℝ) ^ (n - r) := by
    have hpow_eq : (d : ℝ) ^ n / (d : ℝ) ^ (r - 1) = (d : ℝ) ^ (n - r + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : r - 1 ≤ n),
        show n - (r - 1) = n - r + 1 by omega, pow_add]
      field_simp [hd_pos.ne']
    have hdiv_r1 : (d : ℝ) ^ (n - 1) / (d : ℝ) ^ (r - 1) = (d : ℝ) ^ (n - r) := by
      rw [hdn_r1]; field_simp [hd_pos.ne']
    have hid : ((n : ℝ) - (r : ℝ) + 1) * powerSum d (n - r) -
        (n : ℝ) * (powerSum d (n - 1) / (d : ℝ) ^ (r - 1)) =
        ((n : ℝ) - (r : ℝ) + 1) *
          (powerSum d (n - r) - ((d : ℝ) ^ (n - r + 1) / ((n : ℝ) - (r : ℝ) + 1) +
            (d : ℝ) ^ (n - r) / 2)) +
        (((n : ℝ) - (r : ℝ) + 1) / 2) * (d : ℝ) ^ (n - r) -
        ((n : ℝ) / (d : ℝ) ^ (r - 1)) *
          (powerSum d (n - 1) - ((d : ℝ) ^ n / (n : ℝ) + (d : ℝ) ^ (n - 1) / 2)) -
        ((n : ℝ) / 2) * ((d : ℝ) ^ (n - 1) / (d : ℝ) ^ (r - 1)) := by
      rw [← hpow_eq]; field_simp [hnr_pos.ne', hn_pos.ne', hd_pos.ne']; ring
    rw [hid, hdiv_r1]
    have htri1 := (abs_add_le
      (((n : ℝ) - (r : ℝ) + 1) *
          (powerSum d (n - r) - ((d : ℝ) ^ (n - r + 1) / ((n : ℝ) - (r : ℝ) + 1) +
            (d : ℝ) ^ (n - r) / 2)) +
        (((n : ℝ) - (r : ℝ) + 1) / 2) * (d : ℝ) ^ (n - r) -
        ((n : ℝ) / (d : ℝ) ^ (r - 1)) *
          (powerSum d (n - 1) - ((d : ℝ) ^ n / (n : ℝ) + (d : ℝ) ^ (n - 1) / 2)))
      (-(((n : ℝ) / 2) * (d : ℝ) ^ (n - r)))).trans (by rw [abs_neg])
    have htri2 := (abs_add_le
      (((n : ℝ) - (r : ℝ) + 1) *
          (powerSum d (n - r) - ((d : ℝ) ^ (n - r + 1) / ((n : ℝ) - (r : ℝ) + 1) +
            (d : ℝ) ^ (n - r) / 2)) +
        (((n : ℝ) - (r : ℝ) + 1) / 2) * (d : ℝ) ^ (n - r))
      (-(((n : ℝ) / (d : ℝ) ^ (r - 1)) *
          (powerSum d (n - 1) - ((d : ℝ) ^ n / (n : ℝ) + (d : ℝ) ^ (n - 1) / 2))))).trans
      (by rw [abs_neg])
    have htri3 := abs_add_le
      (((n : ℝ) - (r : ℝ) + 1) *
          (powerSum d (n - r) - ((d : ℝ) ^ (n - r + 1) / ((n : ℝ) - (r : ℝ) + 1) +
            (d : ℝ) ^ (n - r) / 2)))
      ((((n : ℝ) - (r : ℝ) + 1) / 2) * (d : ℝ) ^ (n - r))
    simp only [abs_mul, abs_of_pos hnr_pos,
      abs_of_pos (div_pos hn_pos (pow_pos hd_pos (r - 1))),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((n : ℝ) - (r : ℝ) + 1) / 2) * (d : ℝ) ^ (n - r)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) / 2) * (d : ℝ) ^ (n - r))]
      at htri1 htri2 htri3
    have hSr_le : ((n : ℝ) - (r : ℝ) + 1) * (Cr * (d : ℝ) ^ (n - r - 1)) ≤
        (n : ℝ) * Cr * (d : ℝ) ^ (n - r) := by
      have hpow : (d : ℝ) ^ (n - r - 1) ≤ (d : ℝ) ^ (n - r) :=
        pow_le_pow_right₀ hd_ge1 (by omega)
      have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      have hle_n : (n : ℝ) - (r : ℝ) + 1 ≤ (n : ℝ) := by linarith
      calc ((n : ℝ) - (r : ℝ) + 1) * (Cr * (d : ℝ) ^ (n - r - 1))
          ≤ (n : ℝ) * (Cr * (d : ℝ) ^ (n - r)) :=
            mul_le_mul hle_n (mul_le_mul_of_nonneg_left hpow hCr_nn) (by positivity) hn_pos.le
        _ = (n : ℝ) * Cr * (d : ℝ) ^ (n - r) := by ring
    have hS1_le : ((n : ℝ) / (d : ℝ) ^ (r - 1)) * (C₁ * (d : ℝ) ^ (n - 2)) ≤
        (n : ℝ) * C₁ * (d : ℝ) ^ (n - r) := by
      have hpow_le : (d : ℝ) ^ (n - 2) ≤ (d : ℝ) ^ (n - r) * (d : ℝ) ^ (r - 1) := by
        rw [← hdn_r1]; exact pow_le_pow_right₀ hd_ge1 (by omega)
      calc ((n : ℝ) / (d : ℝ) ^ (r - 1)) * (C₁ * (d : ℝ) ^ (n - 2))
          ≤ ((n : ℝ) / (d : ℝ) ^ (r - 1)) * (C₁ * ((d : ℝ) ^ (n - r) * (d : ℝ) ^ (r - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC1_nn) (by positivity)
        _ = (n : ℝ) * C₁ * (d : ℝ) ^ (n - r) := by field_simp [hd_pos.ne']
    have hcancel : (((n : ℝ) - (r : ℝ) + 1) / 2) * (d : ℝ) ^ (n - r) +
        ((n : ℝ) / 2) * (d : ℝ) ^ (n - r) ≤ (n : ℝ) * (d : ℝ) ^ (n - r) := by
      have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      nlinarith [pow_nonneg hd_pos.le (n - r)]
    have htri123 : |((n : ℝ) - (r : ℝ) + 1) *
          (powerSum d (n - r) - ((d : ℝ) ^ (n - r + 1) / ((n : ℝ) - (r : ℝ) + 1) +
            (d : ℝ) ^ (n - r) / 2)) +
        (((n : ℝ) - (r : ℝ) + 1) / 2) * (d : ℝ) ^ (n - r) -
        ((n : ℝ) / (d : ℝ) ^ (r - 1)) *
          (powerSum d (n - 1) - ((d : ℝ) ^ n / (n : ℝ) + (d : ℝ) ^ (n - 1) / 2)) -
        ((n : ℝ) / 2) * (d : ℝ) ^ (n - r)| ≤
        ((n : ℝ) - (r : ℝ) + 1) *
          |powerSum d (n - r) - ((d : ℝ) ^ (n - r + 1) / ((n : ℝ) - (r : ℝ) + 1) +
            (d : ℝ) ^ (n - r) / 2)| +
        (((n : ℝ) - (r : ℝ) + 1) / 2) * (d : ℝ) ^ (n - r) +
        ((n : ℝ) / (d : ℝ) ^ (r - 1)) *
          |powerSum d (n - 1) - ((d : ℝ) ^ n / (n : ℝ) + (d : ℝ) ^ (n - 1) / 2)| +
        ((n : ℝ) / 2) * (d : ℝ) ^ (n - r) :=
      (htri1.trans (add_le_add_left htri2 _)).trans
        (add_le_add_left (add_le_add_left htri3 _) _)
    have h1 := mul_le_mul_of_nonneg_left hSr hnr_pos.le
    have h2 := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ (n : ℝ) / (d : ℝ) ^ (r - 1))
    rw [show n - 1 - 1 = n - 2 by omega] at h2
    linarith [htri123, show ((n : ℝ) * Cr + (n : ℝ) + (n : ℝ) * C₁) * (d : ℝ) ^ (n - r) =
      (n : ℝ) * Cr * (d : ℝ) ^ (n - r) + (n : ℝ) * (d : ℝ) ^ (n - r) +
        (n : ℝ) * C₁ * (d : ℝ) ^ (n - r) by ring]
  have heq : powerSum d (n - r) / powerSum d (n - 1) -
      (n : ℝ) / (((n : ℝ) - (r : ℝ) + 1) * (d : ℝ) ^ (r - 1)) =
      (((n : ℝ) - (r : ℝ) + 1) * powerSum d (n - r) -
        (n : ℝ) * (powerSum d (n - 1) / (d : ℝ) ^ (r - 1))) /
        (((n : ℝ) - (r : ℝ) + 1) * powerSum d (n - 1)) := by
    field_simp [hnr_pos.ne', hS_pos.ne', hd_pos.ne']
  rw [heq, abs_div, abs_of_pos (mul_pos hnr_pos hS_pos)]
  calc |((n : ℝ) - (r : ℝ) + 1) * powerSum d (n - r) -
          (n : ℝ) * (powerSum d (n - 1) / (d : ℝ) ^ (r - 1))| /
        (((n : ℝ) - (r : ℝ) + 1) * powerSum d (n - 1))
      ≤ (((n : ℝ) * Cr + (n : ℝ) + (n : ℝ) * C₁) * (d : ℝ) ^ (n - r)) /
          (((n : ℝ) - (r : ℝ) + 1) * ((d : ℝ) ^ n / (2 * (n : ℝ)))) :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_left hS_lower hnr_pos.le)
    _ = (2 * (n : ℝ) * ((n : ℝ) * Cr + (n : ℝ) + (n : ℝ) * C₁)) /
          (((n : ℝ) - (r : ℝ) + 1) * (d : ℝ) ^ r) := by
        rw [hdn_r]; field_simp [hd_pos.ne', hnr_pos.ne', hn_pos.ne']
    _ ≤ (2 * (n : ℝ) * ((n : ℝ) * Cr + (n : ℝ) + (n : ℝ) * C₁)) / (d : ℝ) ^ r := by
        refine div_le_div_of_nonneg_left (by positivity) (pow_pos hd_pos r) ?_
        have : (1 : ℝ) ≤ (n : ℝ) - (r : ℝ) + 1 := by linarith
        nlinarith [pow_pos hd_pos r]

private lemma signed_cubic_log_bound {c s x : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hs : s = 1 ∨ s = -1) (hx : c ≤ 1 + x) :
    s * ((1 + x) * Real.log (1 + x) - (x + x ^ 2 / 2)) ≤ |x| ^ 3 / (6 * c) := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - (t + t ^ 2 / 2)
  have hg_deriv : ∀ t : ℝ, c ≤ 1 + t → HasDerivAt g (Real.log (1 + t) - t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := lt_of_lt_of_le hc ht
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    refine ((h1.mul (h1.log h1t.ne')).sub
      ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv ?_
    field_simp [h1t.ne']; ring
  have hg'_deriv : ∀ t : ℝ, c ≤ 1 + t →
      HasDerivAt (fun u : ℝ ↦ Real.log (1 + u) - u) (-t / (1 + t)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := lt_of_lt_of_le hc ht
    refine (((hasDerivAt_id t).const_add 1).log h1t.ne' |>.sub (hasDerivAt_id t)).congr_deriv ?_
    simp only [id_eq]; field_simp [h1t.ne']; ring
  have hsign : ∀ t : ℝ, c ≤ 1 + t → 0 ≤ 1 / c + s / (1 + t) ∧ 0 ≤ 1 / c - s / (1 + t) :=
    fun t ht ↦ by
      have h1t : 0 < 1 + t := lt_of_lt_of_le hc ht
      have hinv : 1 / (1 + t) ≤ 1 / c := one_div_le_one_div_of_le hc ht
      have hc_inv_nn : 0 ≤ 1 / c := by positivity
      have hinv_nn : 0 ≤ 1 / (1 + t) := by positivity
      rcases hs with rfl | rfl
      · exact ⟨by positivity, by linarith⟩
      · have : -1 / (1 + t) = -(1 / (1 + t)) := by ring
        rw [this]; exact ⟨by linarith, by linarith⟩
  rcases le_or_gt 0 x with hx0 | hx0
  · let f' : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * c) - s * (Real.log (1 + t) - t)
    let f : ℝ → ℝ := fun t ↦ t ^ 3 / (6 * c) - s * g t
    have hf'_mono : MonotoneOn f' (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (((continuous_pow 2).div_const _).continuousOn.sub (continuousOn_const.mul
          ((Real.continuousOn_log.comp (by fun_prop) fun t ht ↦
            ne_of_gt (by linarith [ht.1, hc])).sub continuousOn_id)))
        (fun t ht ↦ (((hasDerivAt_pow 2 t).div_const (2 * c)).sub
          ((hg'_deriv t (by rw [interior_Icc] at ht; linarith [ht.1, hc1])).const_mul
            s)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have hht : c ≤ 1 + t := by linarith [ht.1, hc1]
          have h1t : 0 < 1 + t := lt_of_lt_of_le hc hht
          have hd : HasDerivAt f' (t * (1 / c + s / (1 + t))) t :=
            (((hasDerivAt_pow 2 t).div_const (2 * c)).sub
              ((hg'_deriv t hht).const_mul s)).congr_deriv (by
                field_simp [hc.ne', h1t.ne']; ring)
          rw [hd.deriv]; exact mul_nonneg ht.1.le (hsign t hht).1)
    have hf_mono : MonotoneOn f (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (((continuous_pow 3).div_const _).continuousOn.sub (continuousOn_const.mul
          ((ContinuousOn.mul (by fun_prop) (Real.continuousOn_log.comp (by fun_prop) fun t ht ↦
            ne_of_gt (by linarith [ht.1, hc]))).sub (by fun_prop))))
        (fun t ht ↦ (((hasDerivAt_pow 3 t).div_const (6 * c)).sub
          ((hg_deriv t (by rw [interior_Icc] at ht; linarith [ht.1, hc1])).const_mul
            s)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have hd : HasDerivAt f (f' t) t :=
            (((hasDerivAt_pow 3 t).div_const (6 * c)).sub
              ((hg_deriv t (by linarith [ht.1, hc1])).const_mul s)).congr_deriv (by
                dsimp [f']; field_simp [hc.ne']; ring)
          rw [hd.deriv]
          have h0 := hf'_mono (Set.left_mem_Icc.mpr hx0) ⟨ht.1.le, ht.2.le⟩ ht.1.le
          simpa [f'] using h0)
    have hge := hf_mono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    simp only [f, g, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, Real.log_one,
      mul_zero, zero_add] at hge
    rw [abs_of_nonneg hx0]; linarith
  · let f' : ℝ → ℝ := fun t ↦ -(t ^ 2 / (2 * c)) - s * (Real.log (1 + t) - t)
    let f : ℝ → ℝ := fun t ↦ -(t ^ 3 / (6 * c)) - s * g t
    have hf'_mono : MonotoneOn f' (Set.Icc x 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x 0)
        ((((continuous_pow 2).div_const _).neg).continuousOn.sub (continuousOn_const.mul
          ((Real.continuousOn_log.comp (by fun_prop) fun t ht ↦
            ne_of_gt (by linarith [ht.1, hc, hx])).sub continuousOn_id)))
        (fun t ht ↦ ((((hasDerivAt_pow 2 t).div_const (2 * c)).neg).sub
          ((hg'_deriv t (by rw [interior_Icc] at ht; linarith [ht.1, hx])).const_mul
            s)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have hht : c ≤ 1 + t := by linarith [ht.1, hx]
          have h1t : 0 < 1 + t := lt_of_lt_of_le hc hht
          have hd : HasDerivAt f' ((-t) * (1 / c - s / (1 + t))) t :=
            ((((hasDerivAt_pow 2 t).div_const (2 * c)).neg).sub
              ((hg'_deriv t hht).const_mul s)).congr_deriv (by
                field_simp [hc.ne', h1t.ne']; ring)
          rw [hd.deriv]; exact mul_nonneg (by linarith [ht.2]) (hsign t hht).2)
    have hf_anti : AntitoneOn f (Set.Icc x 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 0)
        ((((continuous_pow 3).div_const _).neg).continuousOn.sub (continuousOn_const.mul
          ((ContinuousOn.mul (by fun_prop) (Real.continuousOn_log.comp (by fun_prop) fun t ht ↦
            ne_of_gt (by linarith [ht.1, hc, hx]))).sub (by fun_prop))))
        (fun t ht ↦ ((((hasDerivAt_pow 3 t).div_const (6 * c)).neg).sub
          ((hg_deriv t (by rw [interior_Icc] at ht; linarith [ht.1, hx])).const_mul
            s)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have hd : HasDerivAt f (f' t) t :=
            ((((hasDerivAt_pow 3 t).div_const (6 * c)).neg).sub
              ((hg_deriv t (by linarith [ht.1, hx])).const_mul s)).congr_deriv (by
                dsimp [f']; field_simp [hc.ne']; ring)
          rw [hd.deriv]
          have h0 := hf'_mono ⟨ht.1.le, ht.2.le⟩ (Set.right_mem_Icc.mpr hx0.le) ht.2.le
          simpa [f'] using h0)
    have hle := hf_anti (Set.left_mem_Icc.mpr hx0.le) (Set.right_mem_Icc.mpr hx0.le) hx0.le
    simp only [f, g, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      zero_div, neg_zero, add_zero, sub_self, Real.log_one, mul_zero] at hle
    rw [abs_of_neg hx0]
    have hneg3 : (-x) ^ 3 / (6 * c) = -(x ^ 3 / (6 * c)) := by ring
    rw [hneg3]; linarith

private lemma cubic_log_taylor_bound {c x : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hx : c ≤ 1 + x) :
    |(1 + x) * Real.log (1 + x) - (x + x ^ 2 / 2)| ≤ |x| ^ 3 / (6 * c) :=
  abs_le.mpr
    ⟨by have := signed_cubic_log_bound hc hc1 (Or.inr rfl) hx; linarith,
     by simpa using signed_cubic_log_bound hc hc1 (Or.inl rfl) hx⟩

private lemma exists_delta_expansion {n : ℕ} (hn : 4 ≤ n) :
    ∃ (K₁ K₂ : ℝ) (d₀ : ℕ), 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (b β : ℝ), 0 < β → ∀ d : ℕ, d₀ ≤ d →
        (d : ℝ) ^ n / (2 * (n : ℝ)) ≤ powerSum d (n - 1) ∧
        ∀ i : Fin d,
          let δ := bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i /
            expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β i - 1
          let δ₀ := (n : ℝ) / (2 * (d : ℝ)) - ((n : ℝ) - 1) / (2 * (((i : ℕ) + 1 : ℝ)))
          1 / (2 * (n : ℝ)) ≤ 1 + δ ∧
          |δ - δ₀| ≤ K₁ / (((i : ℕ) + 1 : ℝ) ^ 2) ∧
          |δ| ≤ K₂ / (((i : ℕ) + 1 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  obtain ⟨M, hM_nn, hM⟩ := exists_unitRatio_bound (n := n) (by omega)
  obtain ⟨C₁, hC1_nn, hC1⟩ := exists_powerSum_bound (n - 1) (by omega)
  let K₁ : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 4 + C₁ * ((n : ℝ) + M) + (1 / (n : ℝ) + 1) * M
  let K₂ : ℝ := (n : ℝ) / 2 + ((n : ℝ) - 1) / 2 + K₁
  refine ⟨K₁, K₂, Nat.ceil (2 * (n : ℝ) * C₁) + 2, by positivity, by positivity,
    fun b β hβ d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hS_pos : 0 < powerSum d (n - 1) := powerSum_pos hd1 (n - 1)
  have hS1 := hC1 d hd1
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show n - 1 + 1 = n by omega, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring] at hS1
  have hdn_pow : (d : ℝ) ^ n = (d : ℝ) ^ (n - 1) * (d : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
  have hdn_pow2 : (d : ℝ) ^ n = (d : ℝ) ^ (n - 2) * (d : ℝ) ^ 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ n), pow_add]
  have hd_large : 2 * (n : ℝ) * C₁ ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * (n : ℝ) * C₁) ≤ d))
  have hS_lower : (d : ℝ) ^ n / (2 * (n : ℝ)) ≤ powerSum d (n - 1) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hmul : C₁ ≤ (d : ℝ) ^ 2 / (2 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((d : ℝ) - 1)]
    have hrem : C₁ * (d : ℝ) ^ (n - 2) ≤ (d : ℝ) ^ n / (2 * (n : ℝ)) := by
      rw [hdn_pow2]
      calc C₁ * (d : ℝ) ^ (n - 2) ≤ ((d : ℝ) ^ 2 / (2 * (n : ℝ))) * (d : ℝ) ^ (n - 2) :=
            mul_le_mul_of_nonneg_right hmul (pow_nonneg hd_pos.le _)
        _ = (d : ℝ) ^ (n - 2) * (d : ℝ) ^ 2 / (2 * (n : ℝ)) := by ring
    have hlow := (abs_sub_le_iff.mp hS1).2
    rw [show n - 1 - 1 = n - 2 by omega] at hlow
    have hhalf : (d : ℝ) ^ n / (2 * (n : ℝ)) ≤ (d : ℝ) ^ n / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith)
    have hnonneg2 : (0 : ℝ) ≤ (d : ℝ) ^ (n - 1) / 2 := by positivity
    linarith [show (d : ℝ) ^ n / (n : ℝ) - (d : ℝ) ^ n / (2 * (n : ℝ)) =
      (d : ℝ) ^ n / (2 * (n : ℝ)) by ring]
  refine ⟨hS_lower, fun i ↦ ?_⟩; dsimp only
  let k : ℕ := (i : ℕ) + 1
  have hk1 : 1 ≤ k := by omega
  have hkd : k ≤ d := i.isLt
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkd_le : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hratio_id : bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i /
      expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β i =
      (powerSum d (n - 1) / (d : ℝ) ^ n) *
        (((k : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (k : ℝ) ^ (n - 1)) := by
    let S := powerSum d (n - 1); have hS_ne : S ≠ 0 := hS_pos.ne'
    rw [bestOfNDist_uniformGridDist b hβ (by omega) i,
      expTiltedDist_uniformGridDist b hβ (by omega) i]
    change ((((i : ℕ) + 1 : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (d : ℝ) ^ n) /
        ((((i : ℕ) + 1 : ℝ) ^ (n - 1)) / S) =
      (S / (d : ℝ) ^ n) * (((k : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (k : ℝ) ^ (n - 1))
    have hx_ne : ((k : ℝ) ^ (n - 1)) ≠ 0 := by positivity
    dsimp [k]; push_cast; field_simp [hd_pos.ne', hS_ne, hx_ne]
  have h1δ_lower : 1 / (2 * (n : ℝ)) ≤
      1 + (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i /
        expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β i - 1) := by
    rw [add_sub_cancel, hratio_id]
    have hS_rat : 1 / (2 * (n : ℝ)) ≤ powerSum d (n - 1) / (d : ℝ) ^ n := by
      rw [le_div_iff₀ (pow_pos hd_pos n), one_div_mul_eq_div]; exact hS_lower
    have hunit_ge1 : (1 : ℝ) ≤ (((k : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (k : ℝ) ^ (n - 1)) := by
      have hmono := unitRatio_mono (by omega : 2 ≤ n) (Nat.zero_le (i : ℕ))
      simp only [Nat.cast_zero, zero_add, zero_pow (by omega : n ≠ 0), one_pow,
        sub_zero, div_one] at hmono
      dsimp [k]; push_cast; exact hmono
    calc 1 / (2 * (n : ℝ)) = (1 / (2 * (n : ℝ))) * 1 := (mul_one _).symm
      _ ≤ (powerSum d (n - 1) / (d : ℝ) ^ n) *
          (((k : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (k : ℝ) ^ (n - 1)) :=
        mul_le_mul hS_rat hunit_ge1 zero_le_one (by positivity)
  have hM_k := hM k hk1; have hkm1 : ((k - 1 : ℕ) : ℝ) = ((i : ℕ) : ℝ) := by dsimp [k]
  rw [hkm1] at hM_k
  let α_d := powerSum d (n - 1) / (d : ℝ) ^ n - (1 / (n : ℝ) + 1 / (2 * (d : ℝ)))
  let β_k := (((k : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (k : ℝ) ^ (n - 1)) -
    ((n : ℝ) - (n * (n - 1) : ℝ) / (2 * (k : ℝ)))
  have hα_bound : |α_d| ≤ C₁ / (d : ℝ) ^ 2 := by
    have hdiv : ((d : ℝ) ^ n / (n : ℝ) + (d : ℝ) ^ (n - 1) / 2) / (d : ℝ) ^ n =
        1 / (n : ℝ) + 1 / (2 * (d : ℝ)) := by
      rw [hdn_pow]; field_simp [hd_pos.ne', hn_pos.ne']
    dsimp [α_d]; rw [← hdiv, ← sub_div, abs_div, abs_of_pos (pow_pos hd_pos n)]
    calc |powerSum d (n - 1) - ((d : ℝ) ^ n / (n : ℝ) + (d : ℝ) ^ (n - 1) / 2)| / (d : ℝ) ^ n
        ≤ (C₁ * (d : ℝ) ^ (n - 2)) / (d : ℝ) ^ n :=
          div_le_div_of_nonneg_right hS1 (pow_nonneg hd_pos.le n)
      _ = C₁ / (d : ℝ) ^ 2 := by rw [hdn_pow2]; field_simp [hd_pos.ne']
  have hβ_abs : |((n : ℝ) - (n * (n - 1) : ℝ) / (2 * (k : ℝ))) + β_k| ≤ (n : ℝ) + M := by
    have hunit_nn : 0 ≤ (((k : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (k : ℝ) ^ (n - 1)) := by
      have : ((i : ℕ) : ℝ) ≤ (k : ℝ) := by dsimp [k]; push_cast; linarith
      exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) this n))
        (by positivity)
    have hsum_eq : ((n : ℝ) - (n * (n - 1) : ℝ) / (2 * (k : ℝ))) + β_k =
        (((k : ℝ) ^ n - ((i : ℕ) : ℝ) ^ n) / (k : ℝ) ^ (n - 1)) := by dsimp [β_k]; ring
    have hM_le : M / (k : ℝ) ^ 2 ≤ M := div_le_self hM_nn (one_le_pow₀ hk_ge1)
    have hle_n : (n : ℝ) - (n * (n - 1) : ℝ) / (2 * (k : ℝ)) ≤ (n : ℝ) :=
      sub_le_self _ (by positivity)
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hM_k).2]
  have hδ_diff : |bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i /
      expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β i - 1 -
      ((n : ℝ) / (2 * (d : ℝ)) - ((n : ℝ) - 1) / (2 * (k : ℝ)))| ≤ K₁ / (k : ℝ) ^ 2 := by
    rw [show bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i /
        expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β i - 1 -
        ((n : ℝ) / (2 * (d : ℝ)) - ((n : ℝ) - 1) / (2 * (k : ℝ))) =
        -(((n : ℝ) * ((n : ℝ) - 1)) / (4 * (d : ℝ) * (k : ℝ))) +
          α_d * (((n : ℝ) - (n * (n - 1) : ℝ) / (2 * (k : ℝ))) + β_k) +
          (1 / (n : ℝ) + 1 / (2 * (d : ℝ))) * β_k by
      rw [hratio_id]; dsimp [α_d, β_k]; field_simp [hd_pos.ne', hk_pos.ne', hn_pos.ne']; ring]
    have hinv_d2 : 1 / (d : ℝ) ^ 2 ≤ 1 / (k : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (sq_le_sq.mpr (by
        rw [abs_of_pos hk_pos, abs_of_pos hd_pos]; exact hkd_le))
    have hinv_dk : 1 / ((d : ℝ) * (k : ℝ)) ≤ 1 / (k : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (by nlinarith)
    have ht1 : |-(((n : ℝ) * ((n : ℝ) - 1)) / (4 * (d : ℝ) * (k : ℝ)))| ≤
        ((n : ℝ) * ((n : ℝ) - 1) / 4) / (k : ℝ) ^ 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      calc ((n : ℝ) * ((n : ℝ) - 1)) / (4 * (d : ℝ) * (k : ℝ))
          = ((n : ℝ) * ((n : ℝ) - 1) / 4) * (1 / ((d : ℝ) * (k : ℝ))) := by ring
        _ ≤ ((n : ℝ) * ((n : ℝ) - 1) / 4) * (1 / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_dk (by positivity)
        _ = ((n : ℝ) * ((n : ℝ) - 1) / 4) / (k : ℝ) ^ 2 := by ring
    have ht2 : |α_d * (((n : ℝ) - (n * (n - 1) : ℝ) / (2 * (k : ℝ))) + β_k)| ≤
        (C₁ * ((n : ℝ) + M)) / (k : ℝ) ^ 2 := by
      rw [abs_mul]
      calc |α_d| * |((n : ℝ) - (n * (n - 1) : ℝ) / (2 * (k : ℝ))) + β_k|
          ≤ (C₁ / (d : ℝ) ^ 2) * ((n : ℝ) + M) :=
            mul_le_mul hα_bound hβ_abs (abs_nonneg _) (by positivity)
        _ = (C₁ * ((n : ℝ) + M)) * (1 / (d : ℝ) ^ 2) := by ring
        _ ≤ (C₁ * ((n : ℝ) + M)) * (1 / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv_d2 (by positivity)
        _ = (C₁ * ((n : ℝ) + M)) / (k : ℝ) ^ 2 := by ring
    have ht3 : |(1 / (n : ℝ) + 1 / (2 * (d : ℝ))) * β_k| ≤
        ((1 / (n : ℝ) + 1) * M) / (k : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hfac : 1 / (n : ℝ) + 1 / (2 * (d : ℝ)) ≤ 1 / (n : ℝ) + 1 := by
        have : 1 / (2 * (d : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      calc (1 / (n : ℝ) + 1 / (2 * (d : ℝ))) * |β_k|
          ≤ (1 / (n : ℝ) + 1) * (M / (k : ℝ) ^ 2) :=
            mul_le_mul hfac hM_k (abs_nonneg _) (by positivity)
        _ = ((1 / (n : ℝ) + 1) * M) / (k : ℝ) ^ 2 := by ring
    have htri1 := abs_add_le
      (-(((n : ℝ) * ((n : ℝ) - 1)) / (4 * (d : ℝ) * (k : ℝ))) +
        α_d * (((n : ℝ) - (n * (n - 1) : ℝ) / (2 * (k : ℝ))) + β_k))
      ((1 / (n : ℝ) + 1 / (2 * (d : ℝ))) * β_k)
    have htri2 := abs_add_le
      (-(((n : ℝ) * ((n : ℝ) - 1)) / (4 * (d : ℝ) * (k : ℝ))))
      (α_d * (((n : ℝ) - (n * (n - 1) : ℝ) / (2 * (k : ℝ))) + β_k))
    dsimp [K₁]; rw [add_div, add_div]; linarith
  have hδ₀_bound : |(n : ℝ) / (2 * (d : ℝ)) - ((n : ℝ) - 1) / (2 * (k : ℝ))| ≤
      ((n : ℝ) / 2 + ((n : ℝ) - 1) / 2) / (k : ℝ) := by
    have htri : |(n : ℝ) / (2 * (d : ℝ)) - ((n : ℝ) - 1) / (2 * (k : ℝ))| ≤
        (n : ℝ) / (2 * (d : ℝ)) + ((n : ℝ) - 1) / (2 * (k : ℝ)) := by
      have h0 := abs_add_le ((n : ℝ) / (2 * (d : ℝ))) (-(((n : ℝ) - 1) / (2 * (k : ℝ))))
      rw [abs_neg, ← sub_eq_add_neg, abs_of_nonneg (div_nonneg hn_pos.le (by positivity)),
        abs_of_nonneg (div_nonneg hn1_pos.le (by positivity))] at h0
      exact h0
    have h1 : (n : ℝ) / (2 * (d : ℝ)) ≤ ((n : ℝ) / 2) / (k : ℝ) := by
      calc (n : ℝ) / (2 * (d : ℝ)) = ((n : ℝ) / 2) / (d : ℝ) := by ring
        _ ≤ ((n : ℝ) / 2) / (k : ℝ) := div_le_div_of_nonneg_left (by positivity) hk_pos hkd_le
    have h2 : ((n : ℝ) - 1) / (2 * (k : ℝ)) = (((n : ℝ) - 1) / 2) / (k : ℝ) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [add_div]; linarith
  dsimp [k] at hδ_diff hδ₀_bound; simp only [Nat.cast_add, Nat.cast_one] at hδ_diff hδ₀_bound
  refine ⟨h1δ_lower, hδ_diff, ?_⟩
  have htri := abs_add_le
    (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1) i /
      expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β i - 1 -
      ((n : ℝ) / (2 * (d : ℝ)) - ((n : ℝ) - 1) / (2 * (((i : ℕ) + 1 : ℝ)))))
    ((n : ℝ) / (2 * (d : ℝ)) - ((n : ℝ) - 1) / (2 * (((i : ℕ) + 1 : ℝ))))
  rw [sub_add_cancel] at htri
  have hsq : K₁ / (((i : ℕ) + 1 : ℝ) ^ 2) ≤ K₁ / (((i : ℕ) + 1 : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  dsimp [K₂]; rw [add_div]; linarith

/-- **Theorem 2.7 (`thm:discrete_KL_separation`, asymptotic `O(1/d³)` remainder)**: For `n ≥ 4`,
`β > 0`, and `b : ℝ`,
`d_KL(q^{best}_n, q_β) - (n / (8 * (n - 2))) * (1 / d²) = O(1 / d³)` as `d → ∞`. -/
theorem discreteKLDiv_bestOfNDist_expTiltedDist_isBigO (b : ℝ) {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (hn : 4 ≤ n) :
    (fun d : ℕ ↦
      discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
        (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β) -
        ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2))
      =O[atTop] (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  obtain ⟨K₁, K₂, d₀, hK1_nn, hK2_nn, hδ_exp⟩ := exists_delta_expansion hn
  obtain ⟨R₂, hR2_nn, hR2⟩ :=
    exists_powerSum_sub_ratio_bound (n := n) (r := 2) (by norm_num) (by omega)
  obtain ⟨R₃, hR3_nn, hR3⟩ :=
    exists_powerSum_sub_ratio_bound (n := n) (r := 3) (by norm_num) (by omega)
  let c₀ : ℝ := 1 / (2 * (n : ℝ))
  let K₃ : ℝ := K₂ ^ 3 / (6 * c₀) + (K₁ * (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2)) / 2
  let K₄ : ℝ := 2 * (n : ℝ) * K₃ +
    ((n : ℝ) * ((n : ℝ) - 1) / 4) * R₂ + (((n : ℝ) - 1) ^ 2 / 8) * R₃
  refine IsBigO.of_bound (max K₄ 0) (eventually_atTop.mpr ⟨max d₀ 1, fun d hd ↦ ?_⟩)
  have hd1 : 1 ≤ d := (le_max_right d₀ 1).trans hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hS_pos : 0 < powerSum d (n - 1) := powerSum_pos hd1 (n - 1)
  obtain ⟨hS_lower, hδ_i⟩ := hδ_exp b β hβ d ((le_max_left d₀ 1).trans hd)
  let Q := uniformGridDist d; let r := discreteLogReward b β n d
  let p := bestOfNDist Q r (n - 1); let q := expTiltedDist Q r β
  have hQ : IsProbDist Q := isProbDist_uniformGridDist hd1
  have hp : IsProbDist p := isProbDist_bestOfNDist hQ r (n - 1)
  have hq : IsProbDist q := isProbDist_expTiltedDist hQ r β
  let δ : Fin d → ℝ := fun i ↦ p i / q i - 1
  let δ₀ : Fin d → ℝ := fun i ↦
    (n : ℝ) / (2 * (d : ℝ)) - ((n : ℝ) - 1) / (2 * (((i : ℕ) + 1 : ℝ)))
  have hq_pos : ∀ i : Fin d, 0 < q i := fun i ↦ by
    dsimp [q, Q, r]; rw [expTiltedDist_uniformGridDist b hβ (by omega) i]; positivity
  have h1δ : ∀ i : Fin d, 1 + δ i = p i / q i := fun i ↦ by dsimp [δ]; ring
  have hsum_δ : ∑ i : Fin d, q i * δ i = 0 := by
    have hterm : ∀ i : Fin d, q i * δ i = p i - q i := fun i ↦ by
      dsimp [δ]; rw [mul_sub, mul_div_cancel₀ _ (hq_pos i).ne', mul_one]
    simp_rw [hterm, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  have hkl_split : discreteKLDiv p q - (1 / 2) * ∑ i : Fin d, q i * δ₀ i ^ 2 =
      ∑ i : Fin d, q i * ((1 + δ i) * Real.log (1 + δ i) - (δ i + δ i ^ 2 / 2)) +
        (1 / 2) * ∑ i : Fin d, q i * (δ i ^ 2 - δ₀ i ^ 2) := by
    rw [discreteKLDiv_eq_sum]
    have hterm : ∀ i : Fin d, p i * Real.log (p i / q i) =
        q i * ((1 + δ i) * Real.log (1 + δ i) - (δ i + δ i ^ 2 / 2)) +
          q i * δ i + (1 / 2) * (q i * δ i ^ 2) := fun i ↦ by
      have hpi : p i = q i * (1 + δ i) := by rw [h1δ i, mul_div_cancel₀ _ (hq_pos i).ne']
      rw [hpi, mul_div_cancel_left₀ _ (hq_pos i).ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    rw [hsum_δ, ← Finset.mul_sum]; ring
  have hsum_inv3 : ∑ i : Fin d, q i / (((i : ℕ) + 1 : ℝ) ^ 3) ≤ 2 * (n : ℝ) / (d : ℝ) ^ 3 := by
    let S := powerSum d (n - 1); have hS_ne : S ≠ 0 := hS_pos.ne'
    have hterm : ∀ i : Fin d,
        q i / (((i : ℕ) + 1 : ℝ) ^ 3) = (((i : ℕ) + 1 : ℝ) ^ (n - 4)) / S := fun i ↦ by
      dsimp [q, Q, r]; rw [expTiltedDist_uniformGridDist b hβ (by omega) i]
      change ((((i : ℕ) + 1 : ℝ) ^ (n - 1)) / S) / (((i : ℕ) + 1 : ℝ) ^ 3) = _
      have hpow : (((i : ℕ) + 1 : ℝ) ^ (n - 1)) =
          (((i : ℕ) + 1 : ℝ) ^ (n - 4)) * (((i : ℕ) + 1 : ℝ) ^ 3) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 3 ≤ n - 1),
          show n - 1 - 3 = n - 4 by omega, pow_add]
      rw [hpow]; field_simp [hS_ne, (by positivity : (((i : ℕ) + 1 : ℝ) ^ 3) ≠ 0)]
    simp_rw [hterm, ← Finset.sum_div, sum_fin_succ_pow]
    have hS_n4 : powerSum d (n - 4) ≤ (d : ℝ) ^ (n - 3) := by
      simpa [show n - 4 + 1 = n - 3 by omega] using powerSum_le_pow_succ d (n - 4)
    have hdn_pow3 : (d : ℝ) ^ n = (d : ℝ) ^ (n - 3) * (d : ℝ) ^ 3 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 3 ≤ n), pow_add]
    calc powerSum d (n - 4) / S
        ≤ (d : ℝ) ^ (n - 3) / ((d : ℝ) ^ n / (2 * (n : ℝ))) :=
          div_le_div₀ (by positivity) hS_n4 (by positivity) hS_lower
      _ = 2 * (n : ℝ) / (d : ℝ) ^ 3 := by rw [hdn_pow3]; field_simp [hd_pos.ne', hn_pos.ne']
  have herr_bound : |discreteKLDiv p q - (1 / 2) * ∑ i : Fin d, q i * δ₀ i ^ 2| ≤
      (2 * (n : ℝ) * K₃) / (d : ℝ) ^ 3 := by
    rw [hkl_split]
    have hb1 : |∑ i : Fin d, q i * ((1 + δ i) * Real.log (1 + δ i) - (δ i + δ i ^ 2 / 2))| ≤
        (K₂ ^ 3 / (6 * c₀)) * ∑ i : Fin d, q i / (((i : ℕ) + 1 : ℝ) ^ 3) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rcases hδ_i i with ⟨h1_low, _, hδ_b⟩
      rw [abs_mul, abs_of_pos (hq_pos i)]
      have hc0_le1 : c₀ ≤ 1 := by
        dsimp [c₀]; exact div_le_one_of_le₀ (by linarith) (by positivity)
      have ht := (cubic_log_taylor_bound (by positivity : 0 < c₀) hc0_le1 h1_low).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hδ_b 3) (by positivity))
      calc q i * |(1 + δ i) * Real.log (1 + δ i) - (δ i + δ i ^ 2 / 2)|
          ≤ q i * ((K₂ / (((i : ℕ) + 1 : ℝ))) ^ 3 / (6 * c₀)) :=
            mul_le_mul_of_nonneg_left ht (hq_pos i).le
        _ = (K₂ ^ 3 / (6 * c₀)) * (q i / (((i : ℕ) + 1 : ℝ) ^ 3)) := by rw [div_pow]; ring
    have hb2 : |(1 / 2) * ∑ i : Fin d, q i * (δ i ^ 2 - δ₀ i ^ 2)| ≤
        ((K₁ * (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2)) / 2) *
          ∑ i : Fin d, q i / (((i : ℕ) + 1 : ℝ) ^ 3) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      calc (1 / 2) * |∑ i : Fin d, q i * (δ i ^ 2 - δ₀ i ^ 2)|
          ≤ (1 / 2) * ∑ i : Fin d,
              q i * ((K₁ * (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2)) / (((i : ℕ) + 1 : ℝ) ^ 3)) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
            rcases hδ_i i with ⟨_, hδ_d, hδ_b⟩
            rw [abs_mul, abs_of_pos (hq_pos i)]
            have hδ₀_b : |δ₀ i| ≤ ((n : ℝ) / 2 + ((n : ℝ) - 1) / 2) / (((i : ℕ) + 1 : ℝ)) := by
              have hk_pos : (0 : ℝ) < ((i : ℕ) + 1 : ℝ) := by positivity
              have hkd : ((i : ℕ) + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast i.isLt
              have htri : |δ₀ i| ≤
                  (n : ℝ) / (2 * (d : ℝ)) + ((n : ℝ) - 1) / (2 * (((i : ℕ) + 1 : ℝ))) := by
                dsimp [δ₀]
                have h0 := abs_add_le ((n : ℝ) / (2 * (d : ℝ)))
                  (-(((n : ℝ) - 1) / (2 * (((i : ℕ) + 1 : ℝ)))))
                rw [abs_neg, ← sub_eq_add_neg, abs_of_nonneg (div_nonneg hn_pos.le (by positivity)),
                  abs_of_nonneg (div_nonneg hn1_pos.le (by positivity))] at h0
                exact h0
              have h1 : (n : ℝ) / (2 * (d : ℝ)) ≤ ((n : ℝ) / 2) / (((i : ℕ) + 1 : ℝ)) := by
                calc (n : ℝ) / (2 * (d : ℝ)) = ((n : ℝ) / 2) / (d : ℝ) := by ring
                  _ ≤ ((n : ℝ) / 2) / (((i : ℕ) + 1 : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) hk_pos hkd
              have h2 : ((n : ℝ) - 1) / (2 * (((i : ℕ) + 1 : ℝ))) =
                  (((n : ℝ) - 1) / 2) / (((i : ℕ) + 1 : ℝ)) := by
                simp only [div_eq_mul_inv, mul_inv]; ring
              rw [add_div]; linarith
            have hsq_diff : |δ i ^ 2 - δ₀ i ^ 2| ≤
                (K₁ * (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2)) / (((i : ℕ) + 1 : ℝ) ^ 3) := by
              have hk_pos : (0 : ℝ) < ((i : ℕ) + 1 : ℝ) := by positivity
              rw [show δ i ^ 2 - δ₀ i ^ 2 = (δ i - δ₀ i) * (δ i + δ₀ i) by ring, abs_mul]
              have hsum_abs : |δ i + δ₀ i| ≤
                  (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2) / (((i : ℕ) + 1 : ℝ)) := by
                have := (abs_add_le (δ i) (δ₀ i)).trans (add_le_add hδ_b hδ₀_b)
                linarith [show (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2) / (((i : ℕ) + 1 : ℝ)) =
                  K₂ / (((i : ℕ) + 1 : ℝ)) +
                    ((n : ℝ) / 2 + ((n : ℝ) - 1) / 2) / (((i : ℕ) + 1 : ℝ)) by ring]
              calc |δ i - δ₀ i| * |δ i + δ₀ i|
                  ≤ (K₁ / (((i : ℕ) + 1 : ℝ) ^ 2)) *
                      ((K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2) / (((i : ℕ) + 1 : ℝ))) :=
                    mul_le_mul hδ_d hsum_abs (abs_nonneg _) (by positivity)
                _ = (K₁ * (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2)) /
                      (((i : ℕ) + 1 : ℝ) ^ 3) := by field_simp [hk_pos.ne']
            exact mul_le_mul_of_nonneg_left hsq_diff (hq_pos i).le
        _ = ((K₁ * (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2)) / 2) *
              ∑ i : Fin d, q i / (((i : ℕ) + 1 : ℝ) ^ 3) := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [div_eq_mul_inv]; ring
    calc |∑ i : Fin d, q i * ((1 + δ i) * Real.log (1 + δ i) - (δ i + δ i ^ 2 / 2)) +
            (1 / 2) * ∑ i : Fin d, q i * (δ i ^ 2 - δ₀ i ^ 2)|
        ≤ |∑ i : Fin d, q i * ((1 + δ i) * Real.log (1 + δ i) - (δ i + δ i ^ 2 / 2))| +
            |(1 / 2) * ∑ i : Fin d, q i * (δ i ^ 2 - δ₀ i ^ 2)| := abs_add_le _ _
      _ ≤ K₃ * ∑ i : Fin d, q i / (((i : ℕ) + 1 : ℝ) ^ 3) := by
          dsimp [K₃]; linarith [show (K₂ ^ 3 / (6 * c₀) +
            (K₁ * (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2)) / 2) *
            ∑ i : Fin d, q i / (((i : ℕ) + 1 : ℝ) ^ 3) =
            (K₂ ^ 3 / (6 * c₀)) * ∑ i : Fin d, q i / (((i : ℕ) + 1 : ℝ) ^ 3) +
            ((K₁ * (K₂ + (n : ℝ) / 2 + ((n : ℝ) - 1) / 2)) / 2) *
              ∑ i : Fin d, q i / (((i : ℕ) + 1 : ℝ) ^ 3) by ring]
      _ ≤ K₃ * (2 * (n : ℝ) / (d : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hsum_inv3 (by positivity)
      _ = (2 * (n : ℝ) * K₃) / (d : ℝ) ^ 3 := by ring
  have hmain_id : (1 / 2) * ∑ i : Fin d, q i * δ₀ i ^ 2 = (n : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) -
      ((n : ℝ) * ((n : ℝ) - 1) / (4 * (d : ℝ))) * (powerSum d (n - 2) / powerSum d (n - 1)) +
      (((n : ℝ) - 1) ^ 2 / 8) * (powerSum d (n - 3) / powerSum d (n - 1)) := by
    let S := powerSum d (n - 1); have hS_ne : S ≠ 0 := hS_pos.ne'
    have hterm : ∀ i : Fin d, q i * δ₀ i ^ 2 =
        ((n : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2)) * ((((i : ℕ) + 1 : ℝ) ^ (n - 1)) / S) -
        ((n : ℝ) * ((n : ℝ) - 1) / (2 * (d : ℝ))) * ((((i : ℕ) + 1 : ℝ) ^ (n - 2)) / S) +
        (((n : ℝ) - 1) ^ 2 / 4) * ((((i : ℕ) + 1 : ℝ) ^ (n - 3)) / S) := fun i ↦ by
      dsimp [q, Q, r, δ₀]; rw [expTiltedDist_uniformGridDist b hβ (by omega) i]
      change ((((i : ℕ) + 1 : ℝ) ^ (n - 1)) / S) *
          ((n : ℝ) / (2 * (d : ℝ)) - ((n : ℝ) - 1) / (2 * (((i : ℕ) + 1 : ℝ)))) ^ 2 = _
      have hpow12 : (((i : ℕ) + 1 : ℝ) ^ (n - 2)) =
          (((i : ℕ) + 1 : ℝ) ^ (n - 3)) * (((i : ℕ) + 1 : ℝ)) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 2),
          show n - 2 - 1 = n - 3 by omega, pow_succ]
      have hpow2 : (((i : ℕ) + 1 : ℝ) ^ (n - 1)) =
          (((i : ℕ) + 1 : ℝ) ^ (n - 3)) * (((i : ℕ) + 1 : ℝ) ^ 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ n - 1),
          show n - 1 - 2 = n - 3 by omega, pow_add]
      rw [hpow2, hpow12]
      field_simp [(by positivity : (((i : ℕ) + 1 : ℝ)) ≠ 0), hS_ne, hd_pos.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, sum_fin_succ_pow]
    rw [div_self hS_ne, mul_one]; ring
  have hratio_n2 := hR2 d hd1 hS_lower
  have hratio_n3 := hR3 d hd1 hS_lower
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hratio_n2 hratio_n3
  rw [show (n : ℝ) - 2 + 1 = (n : ℝ) - 1 by ring] at hratio_n2
  rw [show (n : ℝ) - 3 + 1 = (n : ℝ) - 2 by ring] at hratio_n3
  have hmain_err : |(1 / 2) * ∑ i : Fin d, q i * δ₀ i ^ 2 -
      ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2)| ≤
      (((n : ℝ) * ((n : ℝ) - 1) / 4) * R₂ + (((n : ℝ) - 1) ^ 2 / 8) * R₃) / (d : ℝ) ^ 3 := by
    rw [show (1 / 2) * ∑ i : Fin d, q i * δ₀ i ^ 2 -
        ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2) = (((n : ℝ) - 1) ^ 2 / 8) *
          (powerSum d (n - 3) / powerSum d (n - 1) - (n : ℝ) / (((n : ℝ) - 2) * (d : ℝ) ^ 2)) -
        ((n : ℝ) * ((n : ℝ) - 1) / (4 * (d : ℝ))) *
          (powerSum d (n - 2) / powerSum d (n - 1) - (n : ℝ) / (((n : ℝ) - 1) * (d : ℝ))) by
      rw [hmain_id]; field_simp [hd_pos.ne', hn1_pos.ne', hn2_pos.ne']; ring, add_div]
    have htri : |(((n : ℝ) - 1) ^ 2 / 8) *
          (powerSum d (n - 3) / powerSum d (n - 1) - (n : ℝ) / (((n : ℝ) - 2) * (d : ℝ) ^ 2)) -
        ((n : ℝ) * ((n : ℝ) - 1) / (4 * (d : ℝ))) *
          (powerSum d (n - 2) / powerSum d (n - 1) - (n : ℝ) / (((n : ℝ) - 1) * (d : ℝ)))| ≤
        (((n : ℝ) - 1) ^ 2 / 8) *
          |powerSum d (n - 3) / powerSum d (n - 1) - (n : ℝ) / (((n : ℝ) - 2) * (d : ℝ) ^ 2)| +
        ((n : ℝ) * ((n : ℝ) - 1) / (4 * (d : ℝ))) *
          |powerSum d (n - 2) / powerSum d (n - 1) - (n : ℝ) / (((n : ℝ) - 1) * (d : ℝ))| := by
      have h1 := abs_add_le
        ((((n : ℝ) - 1) ^ 2 / 8) * (powerSum d (n - 3) / powerSum d (n - 1) -
          (n : ℝ) / (((n : ℝ) - 2) * (d : ℝ) ^ 2)))
        (-(((n : ℝ) * ((n : ℝ) - 1) / (4 * (d : ℝ))) * (powerSum d (n - 2) / powerSum d (n - 1) -
          (n : ℝ) / (((n : ℝ) - 1) * (d : ℝ)))))
      rw [abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 / 8),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / (4 * (d : ℝ)))] at h1
      simpa [sub_eq_add_neg] using h1
    have hb_n3 := mul_le_mul_of_nonneg_left hratio_n3
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 / 8)
    have hb_n2 := mul_le_mul_of_nonneg_left hratio_n2
      (by positivity : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / (4 * (d : ℝ)))
    linarith [show ((n : ℝ) * ((n : ℝ) - 1) / (4 * (d : ℝ))) * (R₂ / (d : ℝ) ^ 2) =
        (((n : ℝ) * ((n : ℝ) - 1) / 4) * R₂) / (d : ℝ) ^ 3 by ring,
      show (((n : ℝ) - 1) ^ 2 / 8) * (R₃ / (d : ℝ) ^ 3) =
        ((((n : ℝ) - 1) ^ 2 / 8) * R₃) / (d : ℝ) ^ 3 by ring]
  have htot := abs_add_le (discreteKLDiv p q - (1 / 2) * ∑ i : Fin d, q i * δ₀ i ^ 2)
    ((1 / 2) * ∑ i : Fin d, q i * δ₀ i ^ 2 - ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (d : ℝ) ^ 3)]
  have hbound_K4 :
      |discreteKLDiv p q - ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2)| ≤
        K₄ * (1 / (d : ℝ) ^ 3) := by
    rw [show discreteKLDiv p q - ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2) =
        (discreteKLDiv p q - (1 / 2) * ∑ i : Fin d, q i * δ₀ i ^ 2) +
        ((1 / 2) * ∑ i : Fin d, q i * δ₀ i ^ 2 -
          ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2)) by ring]
    dsimp [K₄]
    have hdiv_mul : ∀ A : ℝ, A / (d : ℝ) ^ 3 = A * (1 / (d : ℝ) ^ 3) := fun _ ↦ by ring
    linarith [hdiv_mul (2 * (n : ℝ) * K₃),
      hdiv_mul (((n : ℝ) * ((n : ℝ) - 1) / 4) * R₂ + (((n : ℝ) - 1) ^ 2 / 8) * R₃)]
  exact hbound_K4.trans (mul_le_mul_of_nonneg_right (le_max_left K₄ 0) (by positivity))

/-- **Theorem 2.7 (`thm:discrete_KL_separation`, exact rescaled limit)**: For `n ≥ 4`, `β > 0`,
and `b : ℝ`, `lim_{d → ∞} d² · d_KL(q^{best}_n, q_β) = n / (8 * (n - 2))`. -/
theorem tendsto_sq_mul_discreteKLDiv_bestOfNDist_expTiltedDist (b : ℝ) {β : ℝ} (hβ : 0 < β)
    {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 *
      discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
        (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β))
      atTop (𝓝 ((n : ℝ) / (8 * ((n : ℝ) - 2)))) := by
  obtain ⟨C, hC⟩ := (discreteKLDiv_bestOfNDist_expTiltedDist_isBigO b hβ hn).bound
  have hdiff_tendsto : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 *
      discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
        (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β) -
      (n : ℝ) / (8 * ((n : ℝ) - 2))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (g := fun d : ℕ ↦ C * (d : ℝ)⁻¹) ?_ ?_)
    · obtain ⟨N, hN⟩ := eventually_atTop.mp hC
      refine eventually_atTop.mpr ⟨max N 1, fun d hd ↦ ?_⟩
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have h1 := hN d ((le_max_left N 1).trans hd)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (d : ℝ) ^ 3)] at h1
      rw [Real.norm_eq_abs, show (d : ℝ) ^ 2 *
          discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
            (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β) -
          (n : ℝ) / (8 * ((n : ℝ) - 2)) = (d : ℝ) ^ 2 *
          (discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
            (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β) -
            ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2)) by field_simp [hd_pos.ne'],
        abs_mul, abs_of_pos (sq_pos_of_pos hd_pos)]
      calc (d : ℝ) ^ 2 *
            |discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d)
              (n - 1)) (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β) -
              ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2)|
          ≤ (d : ℝ) ^ 2 * (C * (1 / (d : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = C * (d : ℝ)⁻¹ := by field_simp [hd_pos.ne']
    · simpa using (tendsto_const_nhds (x := C)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa using hdiff_tendsto.add (tendsto_const_nhds (x := (n : ℝ) / (8 * ((n : ℝ) - 2))))

/-- **Theorem 2.7 (`thm:discrete_KL_separation`, full statement)**: For `n ≥ 4`, `β > 0`, and
`b : ℝ`, on the uniform discrete grid `Y_d` with logarithmic reward `r`:
1. `d_KL(q^{best}_n, q_β) - (n / (8 * (n - 2))) * (1 / d²) = O(1 / d³)` as `d → ∞`,
2. `lim_{d → ∞} d² · d_KL(q^{best}_n, q_β) = n / (8 * (n - 2))`, and
3. `d_KL(q_β, Q) ≤ log n - (n - 1) / n` for every `d ≥ 1`. -/
theorem discrete_KL_separation (b : ℝ) {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 4 ≤ n) :
    ((fun d : ℕ ↦
      discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
        (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β) -
        ((n : ℝ) / (8 * ((n : ℝ) - 2))) * (1 / (d : ℝ) ^ 2))
      =O[atTop] (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ 3)) ∧
    Tendsto (fun d : ℕ ↦
      (d : ℝ) ^ 2 *
        discreteKLDiv (bestOfNDist (uniformGridDist d) (discreteLogReward b β n d) (n - 1))
          (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β))
      atTop (𝓝 ((n : ℝ) / (8 * ((n : ℝ) - 2)))) ∧
    (∀ d : ℕ, 1 ≤ d →
      discreteKLDiv (expTiltedDist (uniformGridDist d) (discreteLogReward b β n d) β)
        (uniformGridDist d) ≤ Real.log n - (n - 1 : ℝ) / n) :=
  ⟨discreteKLDiv_bestOfNDist_expTiltedDist_isBigO b hβ hn,
   tendsto_sq_mul_discreteKLDiv_bestOfNDist_expTiltedDist b hβ hn,
   fun _ hd ↦ discreteKLDiv_expTiltedDist_uniformGridDist_le b hβ (by omega) hd⟩

end Theorem27

end Papers.arxiv_2610_01828
