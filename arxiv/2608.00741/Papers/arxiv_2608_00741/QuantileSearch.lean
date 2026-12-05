module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.GroverSampler

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Budget Quantum Quantile Search

This module implements Stage 2 (`quantum_quantile_search`) of the Kothari–O'Donnell quantum mean
estimator on top of `GroverSampler`: in `O(1 / ε)` queries it outputs a nonnegative threshold `q`
with tail probability `Pr_p[|Y| > q] ≤ (ε / 100)²` and upper bound `q ≤ 192 * T_Q * σ` via
Belovs' hybrid bound, failing with probability at most `3 / 64`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Fixed-Budget Quantum Quantile Search (Stage 2) -/

/-- Elementary integer query bound for the halving-round quantile schedule. -/
private theorem sum_quantile_schedule_le (R : ℕ) :
    ∑ s ∈ Finset.range R, 8 * (R - s + 6) * (2 * 2 ^ ((s + 1) / 2 + 1) + 1) ≤
      6000 * 2 ^ (R / 2 + 1) := by
  -- Use `2 * 2^((s+1)/2 + 1) + 1 ≤ 5 * 2^((s+1)/2)` and induction by 2 (or over `R`)
  have h1 : ∀ s : ℕ, 2 * 2 ^ ((s + 1) / 2 + 1) + 1 ≤ 5 * 2 ^ ((s + 1) / 2) := fun s ↦ by
    have hp : 1 ≤ 2 ^ ((s + 1) / 2) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  -- Even simpler: prove for `R ≤ 2 * M` by induction on `M`!
  suffices hM : ∀ M : ℕ, ∑ s ∈ Finset.range (2 * M), (2 * M - s + 6) * 2 ^ ((s + 1) / 2) ≤
      120 * 2 ^ M by
    let M : ℕ := R / 2 + 1
    have hRM : R ≤ 2 * M := by dsimp [M]; omega
    calc ∑ s ∈ Finset.range R, 8 * (R - s + 6) * (2 * 2 ^ ((s + 1) / 2 + 1) + 1)
        ≤ ∑ s ∈ Finset.range R, 40 * ((2 * M - s + 6) * 2 ^ ((s + 1) / 2)) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have h1s := h1 s
          have h2s : R - s + 6 ≤ 2 * M - s + 6 := by omega
          calc 8 * (R - s + 6) * (2 * 2 ^ ((s + 1) / 2 + 1) + 1)
              ≤ 8 * (2 * M - s + 6) * (5 * 2 ^ ((s + 1) / 2)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 8 h2s) h1s
            _ = 40 * ((2 * M - s + 6) * 2 ^ ((s + 1) / 2)) := by ring
      _ = 40 * ∑ s ∈ Finset.range R, (2 * M - s + 6) * 2 ^ ((s + 1) / 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 40 * ∑ s ∈ Finset.range (2 * M), (2 * M - s + 6) * 2 ^ ((s + 1) / 2) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono hRM) fun _ _ _ ↦ Nat.zero_le _)
      _ ≤ 40 * (120 * 2 ^ M) := Nat.mul_le_mul_left _ (hM M)
      _ ≤ 6000 * 2 ^ (R / 2 + 1) := by dsimp [M]; omega
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hshift : ∑ s ∈ Finset.range (2 * M), (2 * M + 1 + 1 - s + 6) * 2 ^ ((s + 1) / 2) =
        ∑ s ∈ Finset.range (2 * M), (2 * M - s + 6) * 2 ^ ((s + 1) / 2) +
          2 * ∑ s ∈ Finset.range (2 * M), 2 ^ ((s + 1) / 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs' : s < 2 * M := Finset.mem_range.mp hs
      have : 2 * M + 1 + 1 - s + 6 = (2 * M - s + 6) + 2 := by omega
      rw [this]; ring
    have hgeom_all : ∀ n : ℕ, ∑ s ∈ Finset.range (2 * n), 2 ^ ((s + 1) / 2) ≤ 3 * 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ihk =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        have ha : (2 * k + 1) / 2 = k := by omega
        have hb : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [ha, hb, pow_succ]; omega
    have hgeom := hgeom_all M
    have hlast1 : (2 * M + 1 + 1 - 2 * M + 6) * 2 ^ ((2 * M + 1) / 2) = 8 * 2 ^ M := by
      rw [show 2 * M + 1 + 1 - 2 * M + 6 = 8 by omega, show (2 * M + 1) / 2 = M by omega]
    have hlast2 : (2 * M + 1 + 1 - (2 * M + 1) + 6) * 2 ^ ((2 * M + 1 + 1) / 2) = 14 * 2 ^ M := by
      rw [show 2 * M + 1 + 1 - (2 * M + 1) + 6 = 7 by omega,
        show (2 * M + 1 + 1) / 2 = M + 1 by omega, pow_succ]
      ring
    rw [hshift, hlast1, hlast2, pow_succ]
    omega

/-- Coupled tail-truncated purified oracle: moving all mass of `{ω | B < |Y ω|}` onto a point
`ω₀` with `|Y ω₀| ≤ B` produces a purified oracle `U'` for the truncated PMF `p'` with operator
distance `‖U' v - U v‖ ≤ √(2 τ) ‖v‖`, where `τ = Pr_p[B < |Y|]`. -/
private theorem exists_coupled_truncated_oracle {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] {p : PMF Ω} {init : Ω × G}
    {U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)}
    (hU : IsPurifiedOracle p init U) (Y : Ω → ℝ) {B : ℝ}
    (hτ_lt : (p.toOuterMeasure {ω | B < |Y ω|}).toReal < 1) :
    ∃ (p' : PMF Ω) (U' : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
      IsPurifiedOracle p' init U' ∧
      (∀ ω ∈ p'.support, |Y ω| ≤ B) ∧
      ∀ v : EuclideanSpace ℂ (Ω × G),
        ‖U' v - U v‖ ≤
          Real.sqrt (2 * (p.toOuterMeasure {ω | B < |Y ω|}).toReal) * ‖v‖ := by
  classical
  rcases isPurifiedOracle_iff.mp hU with ⟨φ, hφ_norm, hU_eq⟩
  set τ : ℝ := (p.toOuterMeasure {ω | B < |Y ω|}).toReal
  have hτ_eq : τ = ∑ ω : Ω, if B < |Y ω| then (p ω).toReal else 0 := by
    rw [show τ = (p.toOuterMeasure {ω | B < |Y ω|}).toReal from rfl,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun ω _ ↦ by by_cases h : B < |Y ω| <;> simp [h]
  have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
  -- There exists `ω₀` with `|Y ω₀| ≤ B` (otherwise `τ = 1`, contradicting `hτ_lt`)
  have hex0 : ∃ ω₀ : Ω, |Y ω₀| ≤ B := by
    by_contra hall
    push Not at hall
    have h1 : τ = 1 := by
      rw [hτ_eq]
      have : ∀ ω : Ω, (if B < |Y ω| then (p ω).toReal else 0) = (p ω).toReal := fun ω ↦ by
        simp [hall ω]
      simp_rw [this]
      exact Cslib.Probability.PMF.sum_toReal p
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex0
  let w : Ω → ℝ := fun ω ↦
    if B < |Y ω| then 0 else if ω = ω₀ then (p ω₀).toReal + τ else (p ω).toReal
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ by
    dsimp [w]; split_ifs <;> positivity
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    have hsplit : ∑ ω : Ω, w ω =
        (∑ ω : Ω, if B < |Y ω| then 0 else (p ω).toReal) + τ := by
      have hnot0 : ¬ (B < |Y ω₀|) := not_lt.mpr hω₀
      have hterm : ∀ ω : Ω, w ω =
          (if B < |Y ω| then 0 else (p ω).toReal) + (if ω = ω₀ then τ else 0) := fun ω ↦ by
        dsimp [w]
        by_cases h1 : B < |Y ω|
        · have hne : ω ≠ ω₀ := fun heq ↦ hnot0 (heq ▸ h1)
          simp [h1, hne]
        · by_cases h2 : ω = ω₀ <;> simp [h1, h2, hnot0]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ω₀]
      · simp
      · intro ω _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit, hτ_eq, ← Finset.sum_add_distrib]
    have hsum1 : ∀ ω : Ω, (if B < |Y ω| then 0 else (p ω).toReal) +
        (if B < |Y ω| then (p ω).toReal else 0) = (p ω).toReal := fun ω ↦ by
      by_cases h : B < |Y ω| <;> simp [h]
    simp_rw [hsum1]
    exact Cslib.Probability.PMF.sum_toReal p
  let p' : PMF Ω := pmfOfWeights w hw_nn hw_sum
  have hp'_toReal : ∀ ω, (p' ω).toReal = w ω := fun ω ↦ pmfOfWeights_toReal hw_nn hw_sum ω
  let ψ : EuclideanSpace ℂ (Ω × G) := U (ket init)
  let ψ' : EuclideanSpace ℂ (Ω × G) :=
    ∑ ω : Ω, ((Real.sqrt (p' ω).toReal : ℝ) : ℂ) • prodState (ket ω) (φ ω)
  have hψ_norm : ‖ψ‖ = 1 := by rw [U.norm_map, norm_ket]
  have hψ'_norm : ‖ψ'‖ = 1 := by
    have hsq : ‖ψ'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hcoord : ∀ ω g, ψ'.ofLp (ω, g) =
          ((Real.sqrt (p' ω).toReal : ℝ) : ℂ) * (φ ω).ofLp g := fun ω g ↦ by
        simp only [ψ', ofLp_sum]
        rw [Finset.sum_eq_single ω]
        · simp [prodState_apply, ket_apply]
        · intro ω' _ hne; simp [prodState_apply, ket_apply, hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc ∑ ω : Ω, ∑ g : G, ‖ψ'.ofLp (ω, g)‖ ^ 2
          = ∑ ω : Ω, (p' ω).toReal * ∑ g : G, ‖(φ ω).ofLp g‖ ^ 2 := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [hcoord ω g, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              Real.sq_sqrt ENNReal.toReal_nonneg]
        _ = ∑ ω : Ω, (p' ω).toReal := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            have h1 := congrArg (· ^ 2) (hφ_norm ω)
            rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
            rw [h1, mul_one]
        _ = 1 := Cslib.Probability.PMF.sum_toReal p'
    nlinarith [norm_nonneg ψ']
  have hcoord_ψ : ∀ ω g, ψ.ofLp (ω, g) =
      ((Real.sqrt (p ω).toReal : ℝ) : ℂ) * (φ ω).ofLp g := fun ω g ↦ by
    simp only [ψ, hU_eq, ofLp_sum]
    rw [Finset.sum_eq_single ω]
    · simp [prodState_apply, ket_apply]
    · intro ω' _ hne; simp [prodState_apply, ket_apply, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoord_ψ' : ∀ ω g, ψ'.ofLp (ω, g) =
      ((Real.sqrt (p' ω).toReal : ℝ) : ℂ) * (φ ω).ofLp g := fun ω g ↦ by
    simp only [ψ', ofLp_sum]
    rw [Finset.sum_eq_single ω]
    · simp [prodState_apply, ket_apply]
    · intro ω' _ hne; simp [prodState_apply, ket_apply, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinner_eq : inner ℂ ψ ψ' =
      ((∑ ω : Ω, Real.sqrt (p ω).toReal * Real.sqrt (p' ω).toReal : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ x : Ω × G, ψ'.ofLp x * star (ψ.ofLp x) = _
    rw [Fintype.sum_prod_type, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have h1 : ∀ g : G, ψ'.ofLp (ω, g) * star (ψ.ofLp (ω, g)) =
        ((Real.sqrt (p ω).toReal * Real.sqrt (p' ω).toReal : ℝ) : ℂ) *
          (((‖(φ ω).ofLp g‖ ^ 2 : ℝ) : ℂ)) := fun g ↦ by
      rw [hcoord_ψ ω g, hcoord_ψ' ω g, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]
      have hnorm : (φ ω).ofLp g * (starRingEnd ℂ) ((φ ω).ofLp g) =
        ((‖(φ ω).ofLp g‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc _ = ((Real.sqrt (p ω).toReal : ℝ) : ℂ) * ((Real.sqrt (p' ω).toReal : ℝ) : ℂ) *
              ((φ ω).ofLp g * (starRingEnd ℂ) ((φ ω).ofLp g)) := by ring
        _ = _ := by rw [hnorm]
    simp_rw [h1, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have hφ1 := congrArg (· ^ 2) (hφ_norm ω)
    rw [EuclideanSpace.norm_sq_eq, one_pow] at hφ1
    rw [hφ1, Complex.ofReal_one, mul_one]
  have him : (inner ℂ ψ ψ').im = 0 := by rw [hinner_eq, Complex.ofReal_im]
  have hre : 0 ≤ (inner ℂ ψ ψ').re := by
    rw [hinner_eq, Complex.ofReal_re]
    exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hdiff_le : ‖ψ - ψ'‖ ≤ Real.sqrt (2 * τ) := by
    have hsq : ‖ψ - ψ'‖ ^ 2 ≤ 2 * τ := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hslice : ∀ ω : Ω, ∑ g : G, ‖(ψ - ψ').ofLp (ω, g)‖ ^ 2 =
          (Real.sqrt (p ω).toReal - Real.sqrt (p' ω).toReal) ^ 2 := fun ω ↦ by
        have h1 : ∀ g : G, ‖(ψ - ψ').ofLp (ω, g)‖ ^ 2 =
            (Real.sqrt (p ω).toReal - Real.sqrt (p' ω).toReal) ^ 2 * ‖(φ ω).ofLp g‖ ^ 2 :=
          fun g ↦ by
            change ‖ψ.ofLp (ω, g) - ψ'.ofLp (ω, g)‖ ^ 2 = _
            rw [hcoord_ψ ω g, hcoord_ψ' ω g, ← sub_mul, ← Complex.ofReal_sub, norm_mul, mul_pow,
              Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [h1, ← Finset.mul_sum]
        have hφ1 := congrArg (· ^ 2) (hφ_norm ω)
        rw [EuclideanSpace.norm_sq_eq, one_pow] at hφ1
        rw [hφ1, mul_one]
      simp_rw [hslice, hp'_toReal]
      have hterm : ∀ ω : Ω,
          (Real.sqrt (p ω).toReal - Real.sqrt (w ω)) ^ 2 ≤
            (if B < |Y ω| then (p ω).toReal else 0) + (if ω = ω₀ then τ else 0) := fun ω ↦ by
        dsimp [w]
        by_cases h1 : B < |Y ω|
        · have hne : ω ≠ ω₀ := fun heq ↦ (not_lt.mpr hω₀) (heq ▸ h1)
          simp only [h1, hne, ite_true, ite_false, Real.sqrt_zero, sub_zero, add_zero,
            Real.sq_sqrt ENNReal.toReal_nonneg, le_rfl]
        · by_cases h2 : ω = ω₀
          · subst h2
            simp only [h1, ite_false, ite_true, zero_add]
            have ha := ENNReal.toReal_nonneg (a := p ω)
            have hab : (p ω).toReal ≤ (p ω).toReal + τ := by linarith
            have hge : (p ω).toReal ≤ Real.sqrt ((p ω).toReal) * Real.sqrt ((p ω).toReal + τ) := by
              calc (p ω).toReal = Real.sqrt ((p ω).toReal) * Real.sqrt ((p ω).toReal) :=
                    (Real.mul_self_sqrt ha).symm
                _ ≤ Real.sqrt ((p ω).toReal) * Real.sqrt ((p ω).toReal + τ) :=
                    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _)
            nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (show 0 ≤ (p ω).toReal + τ by linarith)]
          · simp [h1, h2]
      calc ∑ ω : Ω, (Real.sqrt (p ω).toReal - Real.sqrt (w ω)) ^ 2
          ≤ ∑ ω : Ω, ((if B < |Y ω| then (p ω).toReal else 0) + (if ω = ω₀ then τ else 0)) :=
            Finset.sum_le_sum fun ω _ ↦ hterm ω
        _ = τ + τ := by
            rw [Finset.sum_add_distrib, ← hτ_eq]
            congr 1
            rw [Finset.sum_eq_single ω₀]
            · simp
            · intro ω _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = 2 * τ := by ring
    nlinarith [norm_nonneg (ψ - ψ'), Real.sqrt_nonneg (2 * τ),
      Real.sq_sqrt (show 0 ≤ 2 * τ by linarith)]
  let Rot := planarRotation ψ ψ' hψ_norm hψ'_norm him hre
  let U' := U.trans Rot
  refine ⟨p', U', isPurifiedOracle_iff.mpr ⟨φ, hφ_norm, ?_⟩, fun ω hω ↦ ?_, fun v ↦ ?_⟩
  · simp only [U', Rot, LinearIsometryEquiv.trans_apply]
    exact planarRotation_apply_left ψ ψ' hψ_norm hψ'_norm him hre
  · by_contra hgt
    push Not at hgt
    have hz : (p' ω).toReal = 0 := by rw [hp'_toReal]; simp [w, hgt]
    have hp'0 : p' ω = 0 := (ENNReal.toReal_eq_zero_iff (p' ω)).mp hz |>.resolve_right
      (PMF.apply_ne_top p' ω)
    exact ((p'.mem_support_iff ω).mp hω) hp'0
  · calc ‖U' v - U v‖ = ‖Rot (U v) - U v‖ := rfl
      _ ≤ ‖ψ - ψ'‖ * ‖U v‖ := norm_planarRotation_sub_le ψ ψ' hψ_norm hψ'_norm him hre (U v)
      _ = ‖ψ - ψ'‖ * ‖v‖ := by rw [U.norm_map]
      _ ≤ Real.sqrt (2 * τ) * ‖v‖ := mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg v)

/-- Product-event probability for an i.i.d. PMF `iid μ N`. -/
private theorem iid_toOuterMeasure_pi_toReal {α : Type*} [Finite α] (μ : PMF α) (N : ℕ)
    (P : α → Prop) :
    ((Cslib.Probability.PMF.iid μ N).toOuterMeasure {v | ∀ j : Fin N, P (v j)}).toReal =
      (μ.toOuterMeasure {y | P y}).toReal ^ N := by
  classical
  cases nonempty_fintype α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  calc _ = ∑ v : Fin N → α, ∏ j : Fin N, if P (v j) then (μ (v j)).toReal else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hall : ∀ j : Fin N, P (v j)
        · have hmem : v ∈ {v | ∀ j : Fin N, P (v j)} := hall
          simp only [hmem, ite_true, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
          exact Finset.prod_congr rfl fun j _ ↦ by simp [hall j]
        · have hnmem : v ∉ {v | ∀ j : Fin N, P (v j)} := hall
          simp only [hnmem, ite_false]
          push Not at hall
          rcases hall with ⟨j₀, hj₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    _ = ∏ _j : Fin N, ∑ y : α, if P y then (μ y).toReal else 0 :=
        (Fintype.prod_sum (fun (_ : Fin N) (y : α) ↦ if P y then (μ y).toReal else 0)).symm
    _ = (∑ y : α, if P y then (μ y).toReal else 0) ^ N := by simp [Finset.prod_const]
    _ = _ := by congr 1

/-- **Fixed-budget Quantum Quantile Search (Stage 2 of Kothari–O'Donnell)**:
given `Y : Ω → ℝ` and `ε ∈ (0, 1)`, produces a circuit `C` making `T_Q` queries with
`1 ≤ T_Q` and `(T_Q : ℝ) ≤ 2400000 / ε` and an output threshold `q ≥ 0` such that for any `p`,
any purified oracle `U` of `p`, and any `σ ≥ 0` with `rvSecondMoment p Y ≤ 17 * σ ^ 2`:
1. `Pr[Pr_p[|Y| > q] > (ε / 100)²] ≤ 1 / 64`, and
2. `Pr[q > 192 * T_Q * σ] ≤ 1 / 32`. -/
theorem quantum_quantile_search {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (Y : Ω → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Ω × G) W) (q : (Ω × G) × OracleMode × W → ℝ),
      1 ≤ C.queries ∧
      (C.queries : ℝ) ≤ 2400000 / ε ∧
      (∀ z, 0 ≤ q z) ∧
      ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
        IsPurifiedOracle p init U →
        ((C.outputDist U).toOuterMeasure
          {z | (ε / 100) ^ 2 < (p.toOuterMeasure {ω | q z < |Y ω|}).toReal}).toReal ≤ 1 / 64 ∧
        ∀ σ : ℝ, 0 ≤ σ → rvSecondMoment p Y ≤ 17 * σ ^ 2 →
          ((C.outputDist U).toOuterMeasure
            {z | 192 * (C.queries : ℝ) * σ < q z}).toReal ≤ 1 / 32 := by
  classical
  have : Nonempty (Ω × G) := ⟨init⟩
  let R : ℕ := Nat.clog 2 (Nat.ceil (10000 / ε ^ 2))
  have hR_pos : 1 ≤ R := by
    have hgt : 1 < Nat.ceil (10000 / ε ^ 2) := by
      have : (1 : ℝ) < 10000 / ε ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hε0)]
        nlinarith
      exact Nat.one_lt_cast.mp (this.trans_le (Nat.le_ceil _))
    exact Nat.clog_pos (by norm_num) hgt
  have h2R_ge : 10000 / ε ^ 2 ≤ (2 : ℝ) ^ R := by
    have h1 : Nat.ceil (10000 / ε ^ 2) ≤ 2 ^ R := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h2R_le : (2 : ℝ) ^ R ≤ 40000 / ε ^ 2 := by
    have h1 : 2 ^ R < 2 * Nat.ceil (10000 / ε ^ 2) := by
      have hpred : 2 ^ (R - 1) < Nat.ceil (10000 / ε ^ 2) := by
        by_contra hle
        push Not at hle
        have hclog : R ≤ R - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
        omega
      rw [show R = (R - 1) + 1 by omega, pow_succ']
      omega
    have h2 : (Nat.ceil (10000 / ε ^ 2) : ℝ) < 10000 / ε ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (1 : ℝ) ≤ 10000 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
    have h4 : 4 * (10000 / ε ^ 2) = 40000 / ε ^ 2 := by ring
    have h1r : (2 : ℝ) ^ R < 2 * (Nat.ceil (10000 / ε ^ 2) : ℝ) := by exact_mod_cast h1
    linarith
  -- Inductively build `r` rounds (`r ≤ R`), maintaining:
  -- (a) exact query count `∑_{s < r} 8 (R - s + 6) (2 * 2^((s+1)/2 + 1) + 1)`
  -- (b) `0 ≤ q z`
  -- (c) support preservation: `0 < outputDist U z → q z ∈ {0} ∪ {|Y ω| : ω ∈ p.support}`
  -- (d) tail invariant: `Pr[Pr_p[|Y| > q] > 1 / 2^r] ≤ ∑_{s < r} (1 / 2)^(R - s + 6)`
  suffices hrec : ∀ r : ℕ, r ≤ R →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (C : QuantumOracleCircuit (Ω × G) W) (q : (Ω × G) × OracleMode × W → ℝ),
        C.queries = ∑ s ∈ Finset.range r, 8 * (R - s + 6) * (2 * 2 ^ ((s + 1) / 2 + 1) + 1) ∧
        (∀ z, 0 ≤ q z) ∧
        (∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
          IsPurifiedOracle p init U →
          ∀ z, 0 < (C.outputDist U z).toReal →
            q z = 0 ∨ ∃ ω ∈ p.support, q z = |Y ω|) ∧
        ∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
          IsPurifiedOracle p init U →
          ((C.outputDist U).toOuterMeasure
            {z | (1 / (2 : ℝ) ^ r) < (p.toOuterMeasure {ω | q z < |Y ω|}).toReal}).toReal ≤
            ∑ s ∈ Finset.range r, (1 / 2 : ℝ) ^ (R - s + 6) by
    obtain ⟨W, hF, hD, C, q, hq_eq, hq_nn, hsupp, htail⟩ := hrec R le_rfl
    have hq_pos : 1 ≤ C.queries := by
      rw [hq_eq]
      have h0 : 0 ∈ Finset.range R := Finset.mem_range.mpr hR_pos
      have hterm : 1 ≤ 8 * (R - 0 + 6) * (2 * 2 ^ ((0 + 1) / 2 + 1) + 1) := by omega
      exact hterm.trans (Finset.single_le_sum
        (f := fun s ↦ 8 * (R - s + 6) * (2 * 2 ^ ((s + 1) / 2 + 1) + 1))
        (fun _ _ ↦ Nat.zero_le _) h0)
    have hq_ub : (C.queries : ℝ) ≤ 2400000 / ε := by
      have hle := sum_quantile_schedule_le R
      rw [← hq_eq] at hle
      have hpow_le : ((2 ^ (R / 2 + 1) : ℕ) : ℝ) ≤ 400 / ε := by
        have hsq : ((2 ^ (R / 2 + 1) : ℕ) : ℝ) ^ 2 ≤ (400 / ε) ^ 2 := by
          have h1 : (2 : ℝ) ^ (2 * (R / 2)) ≤ (2 : ℝ) ^ R :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h2 : ((2 ^ (R / 2 + 1) : ℕ) : ℝ) ^ 2 = 4 * (2 : ℝ) ^ (2 * (R / 2)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
              show (R / 2 + 1) * 2 = 2 * (R / 2) + 2 by omega, pow_add]
            ring
          rw [h2, div_pow]
          have : (400 : ℝ) ^ 2 / ε ^ 2 = 4 * (40000 / ε ^ 2) := by ring
          linarith
        nlinarith [show (0 : ℝ) ≤ (2 ^ (R / 2 + 1) : ℕ) by positivity,
          show (0 : ℝ) ≤ 400 / ε by positivity]
      have hler : (C.queries : ℝ) ≤ 6000 * ((2 ^ (R / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hle
      calc (C.queries : ℝ) ≤ 6000 * (400 / ε) := by linarith
        _ = 2400000 / ε := by ring
    refine ⟨W, hF, hD, C, q, hq_pos, hq_ub, hq_nn, fun p U hU ↦ ⟨?_, fun σ hσ hM2 ↦ ?_⟩⟩
    · -- Lower tail bound `≤ 1 / 64`
      have hinv_le : 1 / (2 : ℝ) ^ R ≤ (ε / 100) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ (sq_pos_of_pos hε0)).mp h2R_ge
        linarith
      have hmono : ((C.outputDist U).toOuterMeasure
          {z | (ε / 100) ^ 2 < (p.toOuterMeasure {ω | q z < |Y ω|}).toReal}).toReal ≤
          ((C.outputDist U).toOuterMeasure
            {z | 1 / (2 : ℝ) ^ R < (p.toOuterMeasure {ω | q z < |Y ω|}).toReal}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono (C.outputDist U) fun z hz ↦
          lt_of_le_of_lt hinv_le hz
      have hgeom : ∑ s ∈ Finset.range R, (1 / 2 : ℝ) ^ (R - s + 6) ≤ 1 / 64 := by
        have hind : ∀ n : ℕ, ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - s + 6) =
            (1 / 64 : ℝ) * (1 - 1 / (2 : ℝ) ^ n) := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ]
            have hshift : ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ (n + 1 - s + 6) =
                (1 / 2 : ℝ) * ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - s + 6) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hs' : s < n := Finset.mem_range.mp hs
              rw [show n + 1 - s + 6 = (n - s + 6) + 1 by omega, pow_succ']
            rw [hshift, ihn, show n + 1 - n + 6 = 7 by omega, pow_succ]
            ring
        rw [hind R]
        have : 0 ≤ 1 / (2 : ℝ) ^ R := by positivity
        linarith
      exact hmono.trans ((htail p U hU).trans hgeom)
    · -- Upper bound `Pr[q > 192 * C.queries * σ] ≤ 1 / 32` via Belovs' hybrid lemma!
      let _ : Fintype W := hF
      let _ : DecidableEq W := hD
      set Bmax : ℝ := 192 * (C.queries : ℝ) * σ
      by_cases hσ0 : σ = 0
      · subst hσ0
        have hY0 : ∀ ω ∈ p.support, Y ω = 0 := by
          intro ω hω
          have hsum0 : rvSecondMoment p Y = 0 :=
            le_antisymm (by simpa using hM2) (rvSecondMoment_nonneg p Y)
          rw [rvSecondMoment_eq] at hsum0
          have hterm0 : (p ω).toReal * (Y ω) ^ 2 = 0 := by
            have hnn : ∀ ω' ∈ (Finset.univ : Finset Ω), 0 ≤ (p ω').toReal * (Y ω') ^ 2 :=
              fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
            exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 ω (Finset.mem_univ ω)
          have hp_pos : 0 < (p ω).toReal :=
            ENNReal.toReal_pos ((p.mem_support_iff ω).mp hω) (PMF.apply_ne_top p ω)
          rcases mul_eq_zero.mp hterm0 with h | h
          · linarith
          · exact sq_eq_zero_iff.mp h
        have hz0 : ((C.outputDist U).toOuterMeasure {z | Bmax < q z}).toReal = 0 := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hpz : 0 < (C.outputDist U z).toReal
          · have hqz : q z = 0 := by
              rcases hsupp p U hU z hpz with h | ⟨ω, hω, hqω⟩
              · exact h
              · rw [hqω, hY0 ω hω, abs_zero]
            have hnot : ¬ (Bmax < q z) := by simp [Bmax, hqz]
            simp [hnot]
          · have : (C.outputDist U z).toReal = 0 :=
              le_antisymm (not_lt.mp hpz) ENNReal.toReal_nonneg
            simp [this]
        rw [hz0]; norm_num
      · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
        have hT_ge1 : (1 : ℝ) ≤ (C.queries : ℝ) := Nat.one_le_cast.mpr hq_pos
        have hBmax_pos : 0 < Bmax := by dsimp [Bmax]; positivity
        set τ : ℝ := (p.toOuterMeasure {ω | Bmax < |Y ω|}).toReal
        have hτ_le : τ ≤ 17 * σ ^ 2 / Bmax ^ 2 :=
          (markov_sq_rv p Y hBmax_pos).trans (div_le_div_of_nonneg_right hM2 (sq_nonneg _))
        have hτ_lt1 : τ < 1 := by
          have h1 : 17 * σ ^ 2 / Bmax ^ 2 = 17 / (192 ^ 2 * (C.queries : ℝ) ^ 2) := by
            dsimp [Bmax]; field_simp
          rw [h1] at hτ_le
          have hden : (192 : ℝ) ^ 2 ≤ 192 ^ 2 * (C.queries : ℝ) ^ 2 := by nlinarith
          have h2 : 17 / (192 ^ 2 * (C.queries : ℝ) ^ 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          exact hτ_le.trans_lt h2
        obtain ⟨p', U', hU', hp'_bdd, hU_diff⟩ := exists_coupled_truncated_oracle hU Y hτ_lt1
        let acc : Finset ((Ω × G) × OracleMode × W) := Finset.univ.filter fun z ↦ Bmax < q z
        have hacc_eq : ∀ V : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G),
            ((C.outputDist V).toOuterMeasure {z | Bmax < q z}).toReal = C.acceptProb acc V := by
          intro V
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
            QuantumOracleCircuit.acceptProb_eq_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hz : Bmax < q z
          · simp [hz, QuantumOracleCircuit.outputDist_apply]
          · simp [hz]
        have hacc_p' : C.acceptProb acc U' = 0 := by
          rw [← hacc_eq U', Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hpz : 0 < (C.outputDist U' z).toReal
          · have hle : q z ≤ Bmax := by
              rcases hsupp p' U' hU' z hpz with h | ⟨ω, hω, hqω⟩
              · rw [h]; exact hBmax_pos.le
              · rw [hqω]; exact hp'_bdd ω hω
            simp [not_lt.mpr hle]
          · have : (C.outputDist U' z).toReal = 0 :=
              le_antisymm (not_lt.mp hpz) ENNReal.toReal_nonneg
            simp [this]
        have hhyb := C.abs_acceptProb_sub_le acc (Real.sqrt_nonneg _) hU_diff
        rw [hacc_p', zero_sub, abs_neg, abs_of_nonneg (by
          rw [← hacc_eq U]; exact ENNReal.toReal_nonneg)] at hhyb
        rw [hacc_eq U]
        have h2τ_le : 2 * τ ≤ (6 * σ / Bmax) ^ 2 := by
          rw [div_pow]
          have : 2 * (17 * σ ^ 2 / Bmax ^ 2) = 34 * σ ^ 2 / Bmax ^ 2 := by ring
          have h34 : 34 * σ ^ 2 / Bmax ^ 2 ≤ (6 * σ) ^ 2 / Bmax ^ 2 := by
            apply div_le_div_of_nonneg_right _ (sq_nonneg _)
            nlinarith
          linarith
        have hsqrt_le : Real.sqrt (2 * τ) ≤ 6 * σ / Bmax := by
          calc Real.sqrt (2 * τ) ≤ Real.sqrt ((6 * σ / Bmax) ^ 2) := Real.sqrt_le_sqrt h2τ_le
            _ = 6 * σ / Bmax := Real.sqrt_sq (by positivity)
        have hfinal : (C.queries : ℝ) * (6 * σ / Bmax) = 1 / 32 := by
          dsimp [Bmax]; field_simp; ring
        calc C.acceptProb acc U
            ≤ (C.queries : ℝ) * Real.sqrt (2 * τ) := hhyb
          _ ≤ (C.queries : ℝ) * (6 * σ / Bmax) :=
              mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)
          _ = 1 / 32 := hfinal
  -- Prove the inductive claim `hrec`
  intro r hrR
  induction r with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance,
      QuantumOracleCircuit.ofPMF init (PMF.pure ()), fun _ ↦ 0,
        by rw [QuantumOracleCircuit.queries_ofPMF]; simp,
      fun _ ↦ le_rfl, fun _ _ _ _ _ ↦ Or.inl rfl, fun p _ _ ↦ ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, div_one]
    have hempty : {z : (Ω × G) × OracleMode × Unit |
        1 < (p.toOuterMeasure {ω | 0 < |Y ω|}).toReal} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h1 : (p.toOuterMeasure {ω | 0 < |Y ω|}).toReal ≤ 1 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        calc ∑ ω : Ω, (if ω ∈ {ω | 0 < |Y ω|} then (p ω).toReal else 0)
            ≤ ∑ ω : Ω, (p ω).toReal := Finset.sum_le_sum fun _ _ ↦ by
              split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
          _ = 1 := Cslib.Probability.PMF.sum_toReal p
      exact h1
    rw [hempty]; simp
  | succ s ih =>
    obtain ⟨W₁, hF₁, hD₁, C₁, q₁, hq₁, hq₁_nn, hsupp₁, htail₁⟩ := ih (by omega)
    let _ : Fintype W₁ := hF₁
    let _ : DecidableEq W₁ := hD₁
    let Ns : ℕ := 8 * (R - s + 6)
    let Bs : ℕ := 2 ^ ((s + 1) / 2 + 1)
    have hBs1 : 1 ≤ Bs := Nat.one_le_two_pow
    -- For each `x₁`, build `Ns` i.i.d. copies of `groverSampleCircuit` for `P(ω) := q₁ x₁ < |Y ω|`
    have hstep_ex : ∀ x₁ : (Ω × G) × OracleMode × W₁,
        ∃ (W₂ : Type) (_ : Fintype W₂) (C₂ : QuantumOracleCircuit (Ω × G) W₂)
          (q₂ : (Ω × G) × OracleMode × W₂ → ℝ),
          C₂.queries = Ns * (2 * (Bs - 1) + 1) ∧
          (∀ x₂, q₁ x₁ ≤ q₂ x₂) ∧
          (∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
            IsPurifiedOracle p init U →
            ∀ x₂, 0 < (C₂.outputDist U x₂).toReal →
              q₂ x₂ = q₁ x₁ ∨ ∃ ω ∈ p.support, q₂ x₂ = |Y ω|) ∧
          (∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
            IsPurifiedOracle p init U →
            (p.toOuterMeasure {ω | q₁ x₁ < |Y ω|}).toReal ≤ 1 / (2 : ℝ) ^ s →
            ((C₂.outputDist U).toOuterMeasure
              {x₂ | 1 / (2 : ℝ) ^ (s + 1) < (p.toOuterMeasure {ω | q₂ x₂ < |Y ω|}).toReal}).toReal ≤
              (1 / 2 : ℝ) ^ (R - s + 6)) := by
      intro x₁
      obtain ⟨Cg, hqg, hgsupp, hghit⟩ :=
        exists_groverSampleCircuit init (fun ω ↦ q₁ x₁ < |Y ω|) Bs hBs1
      have : Nonempty (Bool × Fin Bs) := ⟨(false, ⟨0, by omega⟩)⟩
      obtain ⟨W₂, hF₂, C₂, out₂, hq₂, hout₂⟩ := QuantumOracleCircuit.exists_replicate Cg Ns
      let _ : Fintype W₂ := hF₂
      -- Output threshold: `max` of `q₁ x₁` and all `|Y ω_j|` for `j : Fin Ns`
      let q₂ : (Ω × G) × OracleMode × W₂ → ℝ := fun x₂ ↦
        (Finset.univ.image fun j : Fin Ns ↦ |Y (out₂ x₂ j).1.1|).fold max (q₁ x₁) id
      have hq₂_ge_base : ∀ x₂, q₁ x₁ ≤ q₂ x₂ := fun x₂ ↦ by
        dsimp [q₂]
        exact (Finset.le_fold_max (q₁ x₁)).mpr (Or.inl le_rfl)
      have hq₂_ge_sample : ∀ x₂ (j : Fin Ns), |Y (out₂ x₂ j).1.1| ≤ q₂ x₂ := fun x₂ j ↦ by
        dsimp [q₂]
        exact (Finset.le_fold_max _).mpr
          (Or.inr ⟨|Y (out₂ x₂ j).1.1|, Finset.mem_image_of_mem _ (Finset.mem_univ j), le_rfl⟩)
      have hq₂_mem : ∀ x₂, q₂ x₂ = q₁ x₁ ∨ ∃ j : Fin Ns, q₂ x₂ = |Y (out₂ x₂ j).1.1| := by
        intro x₂
        have hfold : ∀ (S : Finset ℝ) (b : ℝ),
            S.fold max b id = b ∨ ∃ r ∈ S, S.fold max b id = r := by
          intro S
          refine Finset.induction_on S (fun b ↦ Or.inl rfl) fun a S ha ih b ↦ ?_
          rw [Finset.fold_insert ha]
          change max a (S.fold max b id) = b ∨ ∃ r ∈ insert a S, max a (S.fold max b id) = r
          rcases max_choice a (S.fold max b id) with hm | hm
          · rw [hm]; exact Or.inr ⟨a, Finset.mem_insert_self _ _, rfl⟩
          · rw [hm]
            rcases ih b with h | ⟨r, hr, hEq⟩
            · exact Or.inl h
            · exact Or.inr ⟨r, Finset.mem_insert_of_mem hr, hEq⟩
        rcases hfold (Finset.univ.image fun j : Fin Ns ↦ |Y (out₂ x₂ j).1.1|) (q₁ x₁) with h | ⟨r,
          hr, hEq⟩
        · exact Or.inl h
        · rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
          exact Or.inr ⟨j, hEq⟩
      refine ⟨W₂, hF₂, C₂, q₂, by rw [hq₂, hqg], hq₂_ge_base, fun p U hU x₂ hx₂ ↦ ?_,
        fun p U hU hprev ↦ ?_⟩
      · rcases hq₂_mem x₂ with h | ⟨j, hEq⟩
        · exact Or.inl h
        · right
          refine ⟨(out₂ x₂ j).1.1, ?_, hEq⟩
          apply hgsupp p U hU (out₂ x₂ j)
          -- Since `x₂ ∈ (C₂.outputDist U).support`, `out₂ x₂ ∈ (iid (Cg.outputDist U) Ns).support`
          have hmem : out₂ x₂ ∈ ((C₂.outputDist U).map out₂).support := by
            rw [PMF.mem_support_iff]
            intro hzero
            have hle : C₂.outputDist U x₂ ≤ ((C₂.outputDist U).map out₂) (out₂ x₂) := by
              rw [PMF.map_apply]
              exact le_trans (by simp) (le_tsum _ x₂)
            rw [hzero] at hle
            have hx0 : C₂.outputDist U x₂ = 0 := le_antisymm hle zero_le
            rw [hx0] at hx₂; simp at hx₂
          rw [hout₂ U, Cslib.Probability.PMF.mem_support_iid_iff] at hmem
          exact ENNReal.toReal_pos (((Cg.outputDist U).mem_support_iff _).mp (hmem j))
            (PMF.apply_ne_top _ _)
      · -- Tail halving probability bound `≤ (1 / 2)^(R - s + 6)`
        set pg : ℝ := (p.toOuterMeasure {ω | q₁ x₁ < |Y ω|}).toReal
        by_cases hdone : pg ≤ 1 / (2 : ℝ) ^ (s + 1)
        · have hempty : {x₂ : (Ω × G) × OracleMode × W₂ |
              1 / (2 : ℝ) ^ (s + 1) < (p.toOuterMeasure {ω | q₂ x₂ < |Y ω|}).toReal} = ∅ := by
            ext x₂
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
            have hmono : (p.toOuterMeasure {ω | q₂ x₂ < |Y ω|}).toReal ≤ pg :=
              Cslib.Probability.PMF.toOuterMeasure_toReal_mono p fun ω hω ↦
                lt_of_le_of_lt (hq₂_ge_base x₂) hω
            exact hmono.trans hdone
          rw [hempty]; simp
        · push Not at hdone
          have hpg_pos : 0 < pg := lt_trans (by positivity) hdone
          -- Define `q_star` = largest `|Y ω|` with `Pr_p[|Y| ≥ |Y ω|] ≥ 1 / 2^(s + 1)`
          let cand : Finset ℝ :=
            (Finset.univ.filter fun ω : Ω ↦
              1 / (2 : ℝ) ^ (s + 1) ≤ (p.toOuterMeasure {ω' | |Y ω| ≤ |Y ω'|}).toReal).image
              (fun ω ↦ |Y ω|)
          have hcand_ne : cand.Nonempty := by
            let tail : Finset Ω := Finset.univ.filter fun ω : Ω ↦ q₁ x₁ < |Y ω|
            have htail_ne : tail.Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hpg0 : pg = 0 := by
                rw [show pg = (p.toOuterMeasure {ω | q₁ x₁ < |Y ω|}).toReal from rfl,
                  Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
                refine Finset.sum_eq_zero fun ω _ ↦ ?_
                have : ¬ (q₁ x₁ < |Y ω|) := fun h ↦ by
                  have : ω ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                  rw [hemp] at this; exact Finset.notMem_empty _ this
                simp [this]
              linarith
            obtain ⟨ω_min, hω_min_mem, hω_min_le⟩ :=
              Finset.exists_min_image tail (fun ω ↦ |Y ω|) htail_ne
            refine ⟨|Y ω_min|, Finset.mem_image.mpr ⟨ω_min, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
            refine hdone.le.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono p fun ω hω ↦ ?_)
            exact hω_min_le ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩)
          let q_star : ℝ := cand.max' hcand_ne
          have hq_star_mem : q_star ∈ cand := Finset.max'_mem cand hcand_ne
          rcases Finset.mem_image.mp hq_star_mem with ⟨ω_star, hω_star_flt, hω_star_eq⟩
          have hq_star_prob : 1 / (2 : ℝ) ^ (s + 1) ≤
              (p.toOuterMeasure {ω | q_star ≤ |Y ω|}).toReal := by
            rw [← hω_star_eq]; exact (Finset.mem_filter.mp hω_star_flt).2
          have hq_star_gt : q₁ x₁ < q_star := by
            let tail : Finset Ω := Finset.univ.filter fun ω : Ω ↦ q₁ x₁ < |Y ω|
            have htail_ne : tail.Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hpg0 : pg = 0 := by
                rw [show pg = (p.toOuterMeasure {ω | q₁ x₁ < |Y ω|}).toReal from rfl,
                  Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
                refine Finset.sum_eq_zero fun ω _ ↦ ?_
                have : ¬ (q₁ x₁ < |Y ω|) := fun h ↦ by
                  have : ω ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                  rw [hemp] at this; exact Finset.notMem_empty _ this
                simp [this]
              linarith
            obtain ⟨ω_min, hω_min_mem, hω_min_le⟩ :=
              Finset.exists_min_image tail (fun ω ↦ |Y ω|) htail_ne
            have hmin_in : |Y ω_min| ∈ cand := by
              refine Finset.mem_image.mpr ⟨ω_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                rfl⟩
              exact hdone.le.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono p fun ω hω ↦
                hω_min_le ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩))
            have hle : |Y ω_min| ≤ q_star := Finset.le_max' cand _ hmin_in
            exact lt_of_lt_of_le (Finset.mem_filter.mp hω_min_mem).2 hle
          have hq_star_strict : (p.toOuterMeasure {ω | q_star < |Y ω|}).toReal ≤
              1 / (2 : ℝ) ^ (s + 1) := by
            let above : Finset Ω := Finset.univ.filter fun ω : Ω ↦ q_star < |Y ω|
            by_cases hab : above.Nonempty
            · obtain ⟨ω_ab, hω_ab_mem, hω_ab_le⟩ :=
              Finset.exists_min_image above (fun ω ↦ |Y ω|) hab
              have hgt : q_star < |Y ω_ab| := (Finset.mem_filter.mp hω_ab_mem).2
              have hnot_in : |Y ω_ab| ∉ cand := fun hin ↦
                not_le.mpr hgt (Finset.le_max' cand _ hin)
              have hlt : (p.toOuterMeasure {ω | |Y ω_ab| ≤ |Y ω|}).toReal <
                  1 / (2 : ℝ) ^ (s + 1) := by
                by_contra hge; push Not at hge
                exact hnot_in (Finset.mem_image.mpr
                  ⟨ω_ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩, rfl⟩)
              have hsub : (p.toOuterMeasure {ω | q_star < |Y ω|}).toReal ≤
                  (p.toOuterMeasure {ω | |Y ω_ab| ≤ |Y ω|}).toReal :=
                Cslib.Probability.PMF.toOuterMeasure_toReal_mono p fun ω hω ↦
                  hω_ab_le ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩)
              exact (hsub.trans_lt hlt).le
            · rw [Finset.not_nonempty_iff_eq_empty] at hab
              have hz : (p.toOuterMeasure {ω | q_star < |Y ω|}).toReal = 0 := by
                rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
                refine Finset.sum_eq_zero fun ω _ ↦ ?_
                have : ¬ (q_star < |Y ω|) := fun h ↦ by
                  have : ω ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                  rw [hab] at this; exact Finset.notMem_empty _ this
                simp [this]
              rw [hz]; positivity
          -- Apply `hghit` to `S_top ω := q_star ≤ |Y ω|`
          have htop_ge : pg / 2 ≤ (p.toOuterMeasure {ω | q_star ≤ |Y ω|}).toReal := by
            have : pg / 2 ≤ 1 / (2 : ℝ) ^ (s + 1) := by
              rw [pow_succ]; linarith [show (1 / ((2 : ℝ) ^ s * 2)) = (1 / (2 : ℝ) ^ s) / 2 by ring]
            exact this.trans hq_star_prob
          have hBs_ge : 1 ≤ (Bs : ℝ) * Real.sqrt pg := by
            have hsq : 1 ≤ ((Bs : ℝ) * Real.sqrt pg) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hpg_pos.le]
              have hBs2 : (2 : ℝ) ^ (s + 1) ≤ (Bs : ℝ) ^ 2 := by
                have hnat : 2 ^ (s + 1) ≤ Bs ^ 2 := by
                  dsimp [Bs]
                  rw [← pow_mul]
                  exact Nat.pow_le_pow_right (by norm_num) (by omega)
                exact_mod_cast hnat
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 1) * pg := by
                have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (s + 1))).mp hdone
                linarith
              nlinarith [hpg_pos]
            nlinarith [mul_nonneg (Nat.cast_nonneg Bs) (Real.sqrt_nonneg pg)]
          have hhit := hghit p U hU (fun ω ↦ q_star ≤ |Y ω|)
            (fun ω hω ↦ lt_of_lt_of_le hq_star_gt hω) hpg_pos htop_ge hBs_ge
          -- Each of the `Ns` i.i.d. samples hits `S_top` with prob `≥ 1 / 8`;
          -- if ANY hits, `q₂ x₂ ≥ q_star`, so `Pr[|Y| > q₂ x₂] ≤ 1 / 2^(s + 1)`!
          let miss : ((Ω × G) × OracleMode × (Bool × Fin Bs)) → Prop :=
            fun y ↦ ¬ (q_star ≤ |Y y.1.1| ∧ y.2.2.1 = true)
          have hmiss_prob : ((Cg.outputDist U).toOuterMeasure {y | miss y}).toReal ≤ 7 / 8 := by
            have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (Cg.outputDist U)
              {y | q_star ≤ |Y y.1.1| ∧ y.2.2.1 = true}
            have hset : {y | miss y} = ({y | q_star ≤ |Y y.1.1| ∧ y.2.2.1 = true})ᶜ := rfl
            rw [hset]; linarith
          -- Pull back through `out₂` and use i.i.d. product
          have hprob_le : ((C₂.outputDist U).toOuterMeasure
              {x₂ | 1 / (2 : ℝ) ^ (s + 1) < (p.toOuterMeasure {ω | q₂ x₂ < |Y ω|}).toReal}).toReal ≤
              ((Cslib.Probability.PMF.iid (Cg.outputDist U) Ns).toOuterMeasure
                {v | ∀ j : Fin Ns, miss (v j)}).toReal := by
            rw [← hout₂ U, pmf_map_toOuterMeasure_toReal]
            apply Cslib.Probability.PMF.toOuterMeasure_toReal_mono
            intro x₂ hx₂ j hhit_j
            have hge_q : q_star ≤ q₂ x₂ := hhit_j.1.trans (hq₂_ge_sample x₂ j)
            have hle_tail : (p.toOuterMeasure {ω | q₂ x₂ < |Y ω|}).toReal ≤
                1 / (2 : ℝ) ^ (s + 1) :=
              (Cslib.Probability.PMF.toOuterMeasure_toReal_mono p fun ω hω ↦
                lt_of_le_of_lt hge_q hω).trans hq_star_strict
            exact not_lt.mpr hle_tail hx₂
          have hiid_prod : ((Cslib.Probability.PMF.iid (Cg.outputDist U) Ns).toOuterMeasure
              {v | ∀ j : Fin Ns, miss (v j)}).toReal =
              ((Cg.outputDist U).toOuterMeasure {y | miss y}).toReal ^ Ns :=
            iid_toOuterMeasure_pi_toReal (Cg.outputDist U) Ns miss
          have hpow_le : ((Cg.outputDist U).toOuterMeasure {y | miss y}).toReal ^ Ns ≤
              (1 / 2 : ℝ) ^ (R - s + 6) := by
            calc ((Cg.outputDist U).toOuterMeasure {y | miss y}).toReal ^ Ns
                ≤ (1 - 1 / 8 : ℝ) ^ Ns :=
                  pow_le_pow_left₀ ENNReal.toReal_nonneg (by linarith) Ns
              _ ≤ Real.exp (-((R - s + 6 : ℕ) : ℝ)) :=
                  Real.one_sub_pow_le_exp (by norm_num) (by dsimp [Ns]; push_cast; ring_nf; rfl)
              _ ≤ (1 / 2 : ℝ) ^ (R - s + 6) := Real.exp_le_half_pow (R - s + 6) le_rfl
          exact hprob_le.trans (hiid_prod.le.trans hpow_le)
    -- Compose `C₁` with `C₂fam` via `exists_seq_var`!
    choose W₂fam hF₂fam C₂fam q₂fam hq₂fam hge₂fam hsupp₂fam htail₂fam using hstep_ex
    let _ : ∀ x₁, Fintype (W₂fam x₁) := hF₂fam
    let T₂ : ℕ := Ns * (2 * Bs + 1)
    have hT₂_le : ∀ x₁, (C₂fam x₁).queries ≤ T₂ := fun x₁ ↦ by
      rw [hq₂fam x₁]; dsimp only [T₂]; exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨Wseq, hFseq, Cseq, outseq, hqseq, houtseq⟩ :=
      QuantumOracleCircuit.exists_seq_var C₁ T₂ W₂fam C₂fam hT₂_le
    let q_seq : (Ω × G) × OracleMode × Wseq → ℝ := fun z ↦ q₂fam (outseq z).1 (outseq z).2
    have hq_exact : Cseq.queries =
        ∑ k ∈ Finset.range (s + 1), 8 * (R - k + 6) * (2 * 2 ^ ((k + 1) / 2 + 1) + 1) := by
      rw [hqseq, hq₁, Finset.sum_range_succ]
    refine ⟨Wseq, hFseq, Classical.decEq Wseq, Cseq, q_seq, hq_exact,
      fun z ↦ (hq₁_nn (outseq z).1).trans (hge₂fam (outseq z).1 (outseq z).2),
      fun p U hU z hz ↦ ?_, fun p U hU ↦ ?_⟩
    · -- Support preservation through `exists_seq_var`
      have hmem : outseq z ∈ ((Cseq.outputDist U).map outseq).support := by
        rw [PMF.mem_support_iff]
        intro hzero
        have hle : Cseq.outputDist U z ≤ ((Cseq.outputDist U).map outseq) (outseq z) := by
          rw [PMF.map_apply]
          exact le_trans (by simp) (le_tsum _ z)
        rw [hzero] at hle
        have hz0 : Cseq.outputDist U z = 0 := le_antisymm hle zero_le
        rw [hz0] at hz; simp at hz
      rw [houtseq U] at hmem
      have hpos : 0 < (((C₁.outputDist U).bind fun x₁ ↦
          ((C₂fam x₁).outputDist U).map fun x₂ ↦
            (⟨x₁, x₂⟩ : Σ x₁, (Ω × G) × OracleMode × W₂fam x₁)) (outseq z)).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmem) (PMF.apply_ne_top _ _)
      rw [pmf_sigmaBind_apply_toReal] at hpos
      have hpos1 : 0 < (C₁.outputDist U (outseq z).1).toReal := by
        by_contra hle; push Not at hle
        have : (C₁.outputDist U (outseq z).1).toReal = 0 :=
          le_antisymm hle ENNReal.toReal_nonneg
        rw [this, zero_mul] at hpos; exact lt_irrefl 0 hpos
      have hpos2 : 0 < ((C₂fam (outseq z).1).outputDist U (outseq z).2).toReal := by
        by_contra hle; push Not at hle
        have : ((C₂fam (outseq z).1).outputDist U (outseq z).2).toReal = 0 :=
          le_antisymm hle ENNReal.toReal_nonneg
        rw [this, mul_zero] at hpos; exact lt_irrefl 0 hpos
      rcases hsupp₂fam (outseq z).1 p U hU (outseq z).2 hpos2 with hEq | ⟨ω, hω, hEq⟩
      · rw [show q_seq z = q₂fam (outseq z).1 (outseq z).2 from rfl, hEq]
        exact hsupp₁ p U hU (outseq z).1 hpos1
      · exact Or.inr ⟨ω, hω, hEq⟩
    · -- Tail bound via `pmf_sigmaBind_bad_le`
      let Bad (w : Σ x₁ : (Ω × G) × OracleMode × W₁, (Ω × G) × OracleMode × W₂fam x₁) : Prop :=
        1 / (2 : ℝ) ^ (s + 1) < (p.toOuterMeasure {ω | q₂fam w.1 w.2 < |Y ω|}).toReal
      let Good₁ (x₁ : (Ω × G) × OracleMode × W₁) : Prop :=
        (p.toOuterMeasure {ω | q₁ x₁ < |Y ω|}).toReal ≤ 1 / (2 : ℝ) ^ s
      have hpush : ((Cseq.outputDist U).toOuterMeasure
          {z | 1 / (2 : ℝ) ^ (s + 1) < (p.toOuterMeasure {ω | q_seq z < |Y ω|}).toReal}).toReal =
          (((Cseq.outputDist U).map outseq).toOuterMeasure {w | Bad w}).toReal := by
        rw [pmf_map_toOuterMeasure_toReal]; rfl
      rw [hpush, houtseq U, Finset.sum_range_succ]
      have h1 : ((C₁.outputDist U).toOuterMeasure {x₁ | ¬ Good₁ x₁}).toReal ≤
          ∑ k ∈ Finset.range s, (1 / 2 : ℝ) ^ (R - k + 6) := by
        have hset : {x₁ | ¬ Good₁ x₁} =
            {x₁ | 1 / (2 : ℝ) ^ s < (p.toOuterMeasure {ω | q₁ x₁ < |Y ω|}).toReal} := by
          ext x₁; simp [Good₁]
        rw [hset]
        exact htail₁ p U hU
      exact pmf_sigmaBind_bad_le (C₁.outputDist U) (fun x₁ ↦ (C₂fam x₁).outputDist U)
        Good₁ Bad (by positivity) h1 fun x₁ hg ↦ htail₂fam x₁ p U hU hg

end Papers.arxiv_2608_00741
