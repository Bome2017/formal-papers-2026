module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clement Boateng Ampadu, "Derivative Type
   Mapping Theorem for the Interpolative Berinde Weak Contraction in Metric Spaces with
   Application", arXiv:2604.14157 (v1), https://arxiv.org/abs/2604.14157. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2604_14157.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Theorem 1.5 Repair, Theorem 2.3 Refutations, and Example 2.4 (arXiv:2604.14157v1)

Formalizes:
- **Sharp repair of Theorem 1.5 (L118-L120)**: `thm_1_5_repaired` proves existence, uniqueness,
  and Picard iterate convergence under `ContinuousOn (derivWithin φ (Ici 0)) (Ici 0)` and
  `[Nonempty X]`.
- **Counterexample disproofs of Theorem 2.3 (L135-L136)** on the canonical bounded complete metric
  space `I = Set.Icc (0 : ℝ) 1` (`unitInterval`) with the quadratic kernel `halfSqKernel` and
  `twoFixedMap x := min x (1 / 2)`: `not_thm_2_3_uniqueness` and `not_thm_2_3_convergence`
  disprove uniqueness and universal convergence even for continuous $C^1$ kernels with
  `derivWithin φ (Ici 0) 0 = 0`, complementing `not_thm_2_3_existence` in `OscillatingKernel.lean`.
- **Standing-hypothesis non-vacuity**: `thm_1_5_repaired_hypotheses_nonvacuous` witnesses the
  hypotheses of `thm_1_5_repaired` via a non-constant contraction `x ↦ x / 2` on `I`, and
  `thm_2_3_standing_hypotheses_nonvacuous` witnesses all standing and local hypotheses of
  Theorem 2.3 on `I = [0, 1]` with `halfSqKernel` and the non-constant map `twoFixedMap`.
- **Collapse if unguarded**: `const_of_isInterpolativeBerindeDerivative_all_of_fixedPt`
  shows why Definition 2.1 must restrict to `X \ Fix(T)`: extending the inequality to all of `X`
  forces any map with a fixed point and `φ'(0) = 0` to be constant.
- **Example 2.4 (`L170-L180`, `PQ.jpg`)**: formalizes `ex24Map x = x^2 / 3` on `I` and
  `ex24Kernel t = t^3`, proves `isFixedPt_ex24Map_iff` and `existsUnique_fixedPt_ex24Map`, and
  formally disproves the paper's claim that `(ex24Map, ex24Kernel)` satisfies Definition 2.1 both
  at `λ = α = 1/2` and for all `λ ∈ [0, 1)`, `α ∈ (0, 1)` (`not_ex24_contractive_ineq` and
  `not_isInterpolativeBerindeDerivative_ex24Map`).

## Main declarations

- `Papers.«arxiv-2604.14157».thm_1_5_repaired`,
  `Papers.«arxiv-2604.14157».thm_1_5_repaired_hypotheses_nonvacuous`: sharp repair of Theorem 1.5
  under continuity of `derivWithin φ (Ici 0)` on `[0, ∞)` and `[Nonempty X]`, with non-vacuity.
- `Papers.«arxiv-2604.14157».not_thm_2_3_uniqueness`,
  `Papers.«arxiv-2604.14157».not_thm_2_3_convergence`: refutations of uniqueness and convergence
  in Theorem 2.3 on `unitInterval` with `halfSqKernel`.
- `Papers.«arxiv-2604.14157».thm_2_3_standing_hypotheses_nonvacuous`: non-vacuity of the standing
  and local hypotheses of Theorem 2.3 via the non-constant map `twoFixedMap`.
- `Papers.«arxiv-2604.14157».const_of_isInterpolativeBerindeDerivative_all_of_fixedPt`: collapse
  of Definition 2.1 if quantified over all `X`.
- `Papers.«arxiv-2604.14157».isFixedPt_ex24Map_iff`,
  `Papers.«arxiv-2604.14157».existsUnique_fixedPt_ex24Map`,
  `Papers.«arxiv-2604.14157».not_isInterpolativeBerindeDerivativeWith_ex24Map_half_half`,
  `Papers.«arxiv-2604.14157».not_isInterpolativeBerindeDerivative_ex24Map`,
  `Papers.«arxiv-2604.14157».not_ex24_contractive_ineq`:
  Example 2.4 fixed-point verification and counterexamples to Definition 2.1.

## Source correspondence

- Theorem 1.5 (L118-L120): `thm_1_5_repaired`, `thm_1_5_repaired_hypotheses_nonvacuous`.
- Theorem 2.3 (L135-L136): `not_thm_2_3_uniqueness`, `not_thm_2_3_convergence`,
  `thm_2_3_standing_hypotheses_nonvacuous`.
- Definition 2.1 & proof step at L161-L166:
  `const_of_isInterpolativeBerindeDerivative_all_of_fixedPt`.
- Example 2.4 (L170-L180, `PQ.jpg`): `ex24Map`, `ex24Kernel`,
  `isFixedPt_ex24Map_iff`, `existsUnique_fixedPt_ex24Map`,
  `not_isInterpolativeBerindeDerivativeWith_ex24Map_half_half`,
  `not_isInterpolativeBerindeDerivative_ex24Map`, `not_ex24_contractive_ineq`.
-/

public section

namespace Papers.arxiv_2604_14157

open Filter Function Metric Set
open scoped Topology unitInterval

/-! ### Sharp Repair of Derivative Contraction Fixed-Point Theorem -/

/-- If `(X, d)` is a nonempty, complete, `d`-bounded metric space, `T : X → X` is a contraction
of the derivative type with kernel `φ`, and `derivWithin φ (Ici 0)` is continuous on `[0, ∞)`,
then `T` has a unique fixed point `z` and every Picard orbit `T^[n] x` converges to `z`. -/
theorem thm_1_5_repaired {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [BoundedSpace X] {φ : ℝ → ℝ} {T : X → X}
    (hφ : IsDerivativeKernel φ)
    (hcont' : ContinuousOn (derivWithin φ (Ici 0)) (Ici 0))
    (hT : IsDerivativeContraction φ T) :
    ∃! z : X, IsFixedPt T z ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 z) := by
  have hT' := hT
  rw [isDerivativeContraction_iff] at hT'
  obtain ⟨_, k, hk, hineq⟩ := hT'
  have hk0 : 0 ≤ k := hk.1
  have hk1 : k < 1 := hk.2
  have hzero : derivWithin φ (Ici 0) 0 = 0 := hT.derivWithin_zero_eq_zero
  let ψ : ℝ → ℝ := derivWithin φ (Ici 0)
  have hψ_pos : ∀ t : ℝ, 0 < t → 0 < ψ t := by
    have hφ' := hφ
    rw [isDerivativeKernel_iff] at hφ'
    exact hφ'.2.2
  have hψ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ ψ t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact hzero.ge
    · exact (hψ_pos t hpos).le
  have hstep : ∀ x y : X, ∀ n : ℕ, ψ (dist (T^[n] x) (T^[n] y)) ≤ k ^ n * ψ (dist x y) := by
    intro x y n
    induction n with
    | zero => simp [ψ]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc ψ (dist (T (T^[n] x)) (T (T^[n] y)))
          ≤ k * ψ (dist (T^[n] x) (T^[n] y)) := hineq _ _
        _ ≤ k * (k ^ n * ψ (dist x y)) := mul_le_mul_of_nonneg_left ih hk0
        _ = k ^ (n + 1) * ψ (dist x y) := by ring
  have htend_zero : ∀ {s : ℕ → ℝ}, (∀ n, 0 ≤ s n) →
      (∀ n, s n ≤ Metric.diam (Set.univ : Set X)) →
      Tendsto (fun n ↦ ψ (s n)) atTop (𝓝 0) → Tendsto s atTop (𝓝 0) := by
    intro s hs_nonneg hs_diam hψs
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := Metric.diam (Set.univ : Set X)
    by_cases hεD : D < ε
    · refine ⟨0, fun n _ ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nonneg n)]
      exact lt_of_le_of_lt (hs_diam n) hεD
    · have hε_le_D : ε ≤ D := not_lt.mp hεD
      have hcompact : IsCompact (Icc ε D) := isCompact_Icc
      have hne_Icc : (Icc ε D).Nonempty := ⟨ε, le_rfl, hε_le_D⟩
      have hcont_sub : ContinuousOn ψ (Icc ε D) :=
        hcont'.mono (fun t ht ↦ mem_Ici.mpr (le_trans hε.le ht.1))
      obtain ⟨t0, ht0_mem, ht0_min⟩ := hcompact.exists_isMinOn hne_Icc hcont_sub
      have hm_pos : 0 < ψ t0 := hψ_pos t0 (lt_of_lt_of_le hε ht0_mem.1)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψs (ψ t0) hm_pos
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt : ψ (s n) < ψ t0 := by
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψ_nonneg (s n) (hs_nonneg n))] at this
        exact this
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nonneg n)]
      by_contra hnot
      have hge : ε ≤ s n := not_lt.mp hnot
      exact absurd (ht0_min ⟨hge, hs_diam n⟩) (not_le.mpr hlt)
  let x0 : X := Classical.arbitrary X
  have hcauchy_seq : ∀ x : X, CauchySeq (fun n ↦ T^[n] x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let D : ℝ := Metric.diam (Set.univ : Set X)
    by_cases hεD : D < ε
    · refine ⟨0, fun m _ n _ ↦ ?_⟩
      exact lt_of_le_of_lt (dist_le_diam_univ (T^[m] x) (T^[n] x)) hεD
    · have hε_le_D : ε ≤ D := not_lt.mp hεD
      have hcompact : IsCompact (Icc ε D) := isCompact_Icc
      have hne_Icc : (Icc ε D).Nonempty := ⟨ε, le_rfl, hε_le_D⟩
      have hcont_sub : ContinuousOn ψ (Icc ε D) :=
        hcont'.mono (fun t ht ↦ mem_Ici.mpr (le_trans hε.le ht.1))
      obtain ⟨t0, ht0_mem, ht0_min⟩ := hcompact.exists_isMinOn hne_Icc hcont_sub
      have hm_pos : 0 < ψ t0 := hψ_pos t0 (lt_of_lt_of_le hε ht0_mem.1)
      have hψ_bdd : ∀ u v : X, ψ (dist u v) ≤
          sSup (ψ '' Icc (0 : ℝ) D) := by
        intro u v
        have hcomp0 : IsCompact (ψ '' Icc (0 : ℝ) D) :=
          isCompact_Icc.image_of_continuousOn
            (hcont'.mono fun t ht ↦ mem_Ici.mpr ht.1)
        refine le_csSup hcomp0.bddAbove ?_
        refine ⟨dist u v, ⟨dist_nonneg, dist_le_diam_univ u v⟩, rfl⟩
      let M : ℝ := sSup (ψ '' Icc (0 : ℝ) D)
      have hM0 : 0 ≤ M := by
        have hmem0 : ψ 0 ∈ ψ '' Icc (0 : ℝ) D :=
          ⟨0, ⟨le_rfl, le_trans hε.le hε_le_D⟩, rfl⟩
        have hcomp0 : IsCompact (ψ '' Icc (0 : ℝ) D) :=
          isCompact_Icc.image_of_continuousOn
            (hcont'.mono fun t ht ↦ mem_Ici.mpr ht.1)
        calc 0 = ψ 0 := hzero.symm
          _ ≤ M := le_csSup hcomp0.bddAbove hmem0
      have hpow_lim : Tendsto (fun n : ℕ ↦ k ^ n * M) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const M
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_lim (ψ t0) hm_pos
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]
        exact this n hn m hm (le_of_not_ge hmn)
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hψ_le : ψ (dist (T^[m] x) (T^[m + p] x)) ≤ k ^ m * M := by
        calc ψ (dist (T^[m] x) (T^[m + p] x))
            = ψ (dist (T^[m] x) (T^[m] (T^[p] x))) := by
              rw [Function.iterate_add_apply]
          _ ≤ k ^ m * ψ (dist x (T^[p] x)) := hstep x (T^[p] x) m
          _ ≤ k ^ m * M :=
              mul_le_mul_of_nonneg_left (hψ_bdd x (T^[p] x)) (pow_nonneg hk0 m)
      have hkM_lt : k ^ m * M < ψ t0 := by
        have := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hk0 m) hM0)] at this
        exact this
      by_contra hnot
      have hge : ε ≤ dist (T^[m] x) (T^[m + p] x) := not_lt.mp hnot
      have hle_D : dist (T^[m] x) (T^[m + p] x) ≤ D := dist_le_diam_univ _ _
      exact absurd (ht0_min ⟨hge, hle_D⟩) (not_le.mpr (lt_of_le_of_lt hψ_le hkM_lt))
  obtain ⟨z, hz⟩ := CompleteSpace.complete (hcauchy_seq x0)
  change Tendsto (fun n ↦ T^[n] x0) atTop (𝓝 z) at hz
  have hconv : ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 z) := by
    intro x
    have hψ_lim : Tendsto (fun n ↦ ψ (dist (T^[n] x) (T^[n] x0))) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n : ℕ ↦ k ^ n * ψ (dist x x0)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const (ψ (dist x x0))
      exact squeeze_zero (fun n ↦ hψ_nonneg _ dist_nonneg) (fun n ↦ hstep x x0 n) hupper
    have hd_lim : Tendsto (fun n ↦ dist (T^[n] x) (T^[n] x0)) atTop (𝓝 0) :=
      htend_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_le_diam_univ _ _) hψ_lim
    rw [Metric.tendsto_atTop] at hz hd_lim ⊢
    intro ε hε
    obtain ⟨N1, hN1⟩ := hz (ε / 2) (half_pos hε)
    obtain ⟨N2, hN2⟩ := hd_lim (ε / 2) (half_pos hε)
    refine ⟨max N1 N2, fun n hn ↦ ?_⟩
    have h1 := hN1 n (le_trans (le_max_left _ _) hn)
    have h2 := hN2 n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
    calc dist (T^[n] x) z
        ≤ dist (T^[n] x) (T^[n] x0) + dist (T^[n] x0) z := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε
  have hfix : IsFixedPt T z := by
    have hconv_Tz : Tendsto (fun n ↦ T^[n] (T z)) atTop (𝓝 z) := hconv (T z)
    have hz1 : Tendsto (fun n ↦ T^[n + 1] z) atTop (𝓝 z) := by
      simpa [Function.iterate_succ_apply] using hconv_Tz
    have hTz_lim : Tendsto (fun n ↦ dist (T z) (T^[n + 1] z)) atTop (𝓝 (dist (T z) z)) :=
      tendsto_const_nhds.dist hz1
    have hψ_Tz : Tendsto (fun n ↦ ψ (dist (T z) (T^[n + 1] z))) atTop (𝓝 (ψ (dist (T z) z))) :=
      (hcont'.continuousWithinAt (mem_Ici.mpr dist_nonneg)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTz_lim
          (Filter.Eventually.of_forall fun _ ↦ mem_Ici.mpr dist_nonneg))
    have hbound : ∀ n : ℕ, ψ (dist (T z) (T^[n + 1] z)) ≤ k * ψ (dist z (T^[n] z)) := by
      intro n
      rw [Function.iterate_succ_apply']
      exact hineq z (T^[n] z)
    have hrhs : Tendsto (fun n ↦ k * ψ (dist z (T^[n] z))) atTop (𝓝 (k * ψ (dist z z))) := by
      have hconv_z := hconv z
      have hd_lim : Tendsto (fun n ↦ dist z (T^[n] z)) atTop (𝓝 (dist z z)) :=
        tendsto_const_nhds.dist hconv_z
      have hψ_lim : Tendsto (fun n ↦ ψ (dist z (T^[n] z))) atTop (𝓝 (ψ (dist z z))) :=
        (hcont'.continuousWithinAt (mem_Ici.mpr dist_nonneg)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd_lim
            (Filter.Eventually.of_forall fun _ ↦ mem_Ici.mpr dist_nonneg))
      exact tendsto_const_nhds.mul hψ_lim
    rw [dist_self] at hrhs
    change Tendsto (fun n ↦ k * ψ (dist z (T^[n] z))) atTop (𝓝 (k * ψ 0)) at hrhs
    rw [show ψ 0 = 0 from hzero, mul_zero] at hrhs
    have hle0 : ψ (dist (T z) z) ≤ 0 := le_of_tendsto_of_tendsto' hψ_Tz hrhs hbound
    by_contra hne
    have hpos : 0 < dist (T z) z := dist_pos.mpr hne
    have hψpos : 0 < ψ (dist (T z) z) := hψ_pos (dist (T z) z) hpos
    linarith
  refine ⟨z, ⟨hfix, hconv⟩, fun w ⟨hw, _⟩ ↦ hT.eq_of_isFixedPt hw hfix⟩

/-- Non-vacuity of all standing and local hypotheses of `thm_1_5_repaired`: on the non-degenerate
compact metric space `I = [0, 1]` (`0 ≠ 1`), `halfSqKernel` satisfies `IsDerivativeKernel` with
continuous derivative on `[0, ∞)`, and `x ↦ x / 2` is a non-constant derivative contraction with
constant `k = 1 / 2`. -/
theorem thm_1_5_repaired_hypotheses_nonvacuous :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : Nonempty X)
      (_ : BoundedSpace X) (φ : ℝ → ℝ) (T : X → X),
      (∃ a b : X, a ≠ b) ∧ (∃ x y : X, T x ≠ T y) ∧
        IsDerivativeKernel φ ∧ ContinuousOn (derivWithin φ (Ici 0)) (Ici 0) ∧
        IsDerivativeContraction φ T := by
  let T : I → I := fun x ↦ ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
  have hT_nonconst : ∃ x y : I, T x ≠ T y := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have hv := congrArg Subtype.val h
    norm_num [T] at hv
  have hcont : ContinuousOn (derivWithin halfSqKernel (Ici 0)) (Ici 0) :=
    ContinuousOn.congr continuousOn_id fun t ht ↦ derivWithin_halfSqKernel ht
  have hcontr : IsDerivativeContraction halfSqKernel T := by
    rw [isDerivativeContraction_iff]
    refine ⟨isDerivativeKernel_halfSqKernel, 1 / 2, ⟨by norm_num, by norm_num⟩, fun x y ↦ ?_⟩
    rw [derivWithin_halfSqKernel dist_nonneg, derivWithin_halfSqKernel dist_nonneg,
      Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp [T]
    rw [show (x : ℝ) / 2 - (y : ℝ) / 2 = (1 / 2) * ((x : ℝ) - (y : ℝ)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact ⟨I, inferInstance, inferInstance, inferInstance, inferInstance,
    halfSqKernel, T, ⟨0, 1, by norm_num⟩, hT_nonconst,
    isDerivativeKernel_halfSqKernel, hcont, hcontr⟩

/-! ### Refutations of Uniqueness and Convergence on `I = [0, 1]` -/

/-- Projection `x ↦ min x (1 / 2)` on the unit interval `I = [0, 1]`. -/
noncomputable def twoFixedMap (x : I) : I :=
  ⟨min (x : ℝ) (1 / 2), ⟨le_min x.2.1 (by norm_num), min_le_of_left_le x.2.2⟩⟩

lemma twoFixedMap_def (x : I) :
    (twoFixedMap x : ℝ) = min (x : ℝ) (1 / 2) := by
  unfold twoFixedMap; rfl

@[simp, grind =]
lemma twoFixedMap_coe (x : I) : (twoFixedMap x : ℝ) = min (x : ℝ) (1 / 2) := by
  rw [twoFixedMap_def]

/-- Fixed-point characterization for `twoFixedMap`: `IsFixedPt twoFixedMap x ↔ x ≤ 1 / 2`. -/
lemma isFixedPt_twoFixedMap_iff (x : I) : IsFixedPt twoFixedMap x ↔ (x : ℝ) ≤ 1 / 2 := by
  rw [IsFixedPt, Subtype.ext_iff, twoFixedMap_coe, min_eq_left_iff]

/-- `0` is a fixed point of `twoFixedMap`. -/
lemma twoFixedMap_zero : IsFixedPt twoFixedMap (0 : I) := by
  rw [isFixedPt_twoFixedMap_iff]; norm_num

/-- `1 / 2` is a fixed point of `twoFixedMap`. -/
lemma twoFixedMap_half : IsFixedPt twoFixedMap ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [isFixedPt_twoFixedMap_iff]

/-- Explicit formula for the `n`-th iterate of `twoFixedMap`. -/
lemma twoFixedMap_iter (n : ℕ) (x : I) :
    ((twoFixedMap^[n] x : I) : ℝ) = if n = 0 then (x : ℝ) else min (x : ℝ) (1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', twoFixedMap_coe, ih]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]

/-- On `I = [0, 1]`, `twoFixedMap x = min x (1/2)` satisfies
`IsInterpolativeBerindeDerivativeWith halfSqKernel (1 / 2) (1 / 2) twoFixedMap` because all
non-fixed points satisfy `x > 1/2` and map to `1/2`, making the left-hand side `0`. -/
theorem isInterpolativeBerindeDerivativeWith_twoFixedMap :
    IsInterpolativeBerindeDerivativeWith halfSqKernel (1 / 2) (1 / 2) twoFixedMap := by
  rw [isInterpolativeBerindeDerivativeWith_iff]
  refine ⟨isDerivativeKernel_halfSqKernel, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun x y hx hy ↦ ?_⟩
  rw [isFixedPt_twoFixedMap_iff] at hx hy
  push Not at hx hy
  have htx : twoFixedMap x = ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext; rw [twoFixedMap_coe]; exact min_eq_right hx.le
  have hty : twoFixedMap y = ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext; rw [twoFixedMap_coe]; exact min_eq_right hy.le
  rw [htx, hty, dist_self, derivWithin_halfSqKernel le_rfl]
  rw [derivWithin_halfSqKernel dist_nonneg, derivWithin_halfSqKernel dist_nonneg]
  have h1 : (0 : ℝ) ≤ dist x y := dist_nonneg
  have h2 : (0 : ℝ) ≤ dist x ⟨1 / 2, by norm_num, by norm_num⟩ := dist_nonneg
  positivity

/-- `twoFixedMap` is an interpolative Berinde weak operator of the derivative type with kernel
`halfSqKernel`. -/
theorem isInterpolativeBerindeDerivative_twoFixedMap :
    IsInterpolativeBerindeDerivative halfSqKernel twoFixedMap := by
  rw [isInterpolativeBerindeDerivative_iff]
  exact ⟨1 / 2, 1 / 2, isInterpolativeBerindeDerivativeWith_twoFixedMap⟩

/-- Disproof of fixed-point uniqueness for interpolative Berinde weak operators of the
derivative type even on compact `I = [0, 1]` with `φ = halfSqKernel` (`φ(t) = t^2 / 2`, smooth
with `φ'(0) = 0`). -/
theorem not_thm_2_3_uniqueness :
    ¬ (∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X] [BoundedSpace X]
        (φ : ℝ → ℝ) (T : X → X),
        IsDerivativeKernel φ → ContinuousOn (derivWithin φ (Ici 0)) (Ici 0) →
        derivWithin φ (Ici 0) 0 = 0 →
        IsInterpolativeBerindeDerivative φ T →
          ∃! xStar : X, IsFixedPt T xStar) := by
  intro h
  have hcont : ContinuousOn (derivWithin halfSqKernel (Ici 0)) (Ici 0) := by
    refine ContinuousOn.congr continuousOn_id fun t ht ↦ derivWithin_halfSqKernel ht
  obtain ⟨xStar, _, huniq⟩ := h I halfSqKernel twoFixedMap
    isDerivativeKernel_halfSqKernel hcont (derivWithin_halfSqKernel le_rfl)
    isInterpolativeBerindeDerivative_twoFixedMap
  let halfPt : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0_eq : (0 : I) = xStar := huniq 0 twoFixedMap_zero
  have hhalf_eq : halfPt = xStar := huniq halfPt twoFixedMap_half
  have hne : (0 : I) ≠ halfPt := by
    intro heq
    have := congrArg Subtype.val heq
    norm_num [halfPt] at this
  exact hne (h0_eq.trans hhalf_eq.symm)

/-- Disproof of universal Picard convergence for interpolative Berinde weak operators of the
derivative type even on compact `I = [0, 1]` with `φ = halfSqKernel` (`φ(t) = t^2 / 2`, smooth
with `φ'(0) = 0`): no point `xStar ∈ I` can be the common limit of Picard iterates from both `0`
and `1/2`. -/
theorem not_thm_2_3_convergence :
    ¬ (∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X] [BoundedSpace X]
        (φ : ℝ → ℝ) (T : X → X),
        IsDerivativeKernel φ → ContinuousOn (derivWithin φ (Ici 0)) (Ici 0) →
        derivWithin φ (Ici 0) 0 = 0 →
        IsInterpolativeBerindeDerivative φ T →
          ∃ xStar : X, IsFixedPt T xStar ∧
            ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 xStar)) := by
  intro h
  have hcont : ContinuousOn (derivWithin halfSqKernel (Ici 0)) (Ici 0) := by
    refine ContinuousOn.congr continuousOn_id fun t ht ↦ derivWithin_halfSqKernel ht
  obtain ⟨xStar, _, hconv⟩ := h I halfSqKernel twoFixedMap
    isDerivativeKernel_halfSqKernel hcont (derivWithin_halfSqKernel le_rfl)
    isInterpolativeBerindeDerivative_twoFixedMap
  have hlim_zero : Tendsto (fun n ↦ twoFixedMap^[n] (0 : I)) atTop (𝓝 xStar) := hconv 0
  have hzero_const : (fun n : ℕ ↦ twoFixedMap^[n] (0 : I)) = fun _ ↦ (0 : I) := by
    ext n
    rw [twoFixedMap_iter]
    split_ifs <;> norm_num
  have hlim_zero' : Tendsto (fun _ : ℕ ↦ (0 : I)) atTop (𝓝 xStar) := by
    simpa [hzero_const] using hlim_zero
  have h0_eq : (0 : I) = xStar := tendsto_nhds_unique tendsto_const_nhds hlim_zero'
  let halfPt : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlim_half : Tendsto (fun n ↦ twoFixedMap^[n] halfPt) atTop (𝓝 xStar) := hconv halfPt
  have hhalf_const : (fun n : ℕ ↦ twoFixedMap^[n] halfPt) = fun _ ↦ halfPt := by
    ext n
    rw [twoFixedMap_iter]
    split_ifs <;> norm_num [halfPt]
  have hlim_half' : Tendsto (fun _ : ℕ ↦ halfPt) atTop (𝓝 xStar) := by
    simpa [hhalf_const] using hlim_half
  have hhalf_eq : halfPt = xStar := tendsto_nhds_unique tendsto_const_nhds hlim_half'
  have hne : (0 : I) ≠ halfPt := by
    intro heq
    have := congrArg Subtype.val heq
    norm_num [halfPt] at this
  exact hne (h0_eq.trans hhalf_eq.symm)

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

/-- Constant contraction `x ↦ 0` on the non-degenerate compact metric space `I = [0, 1]`. -/
noncomputable def constZeroMap (_ : I) : I := 0

lemma constZeroMap_def (x : I) : constZeroMap x = 0 := by
  unfold constZeroMap; rfl

@[simp, grind =]
lemma constZeroMap_apply (x : I) : constZeroMap x = 0 := by
  rw [constZeroMap_def]

/-- `constZeroMap` satisfies `IsInterpolativeBerindeDerivativeWith halfSqKernel (1 / 2) (1 / 2)`.
-/
theorem isInterpolativeBerindeDerivativeWith_constZeroMap :
    IsInterpolativeBerindeDerivativeWith halfSqKernel (1 / 2) (1 / 2) constZeroMap := by
  rw [isInterpolativeBerindeDerivativeWith_iff]
  refine ⟨isDerivativeKernel_halfSqKernel, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun x y _ _ ↦ ?_⟩
  rw [constZeroMap_apply, constZeroMap_apply, dist_self, derivWithin_halfSqKernel le_rfl,
    derivWithin_halfSqKernel dist_nonneg, derivWithin_halfSqKernel dist_nonneg]
  have h1 : 0 ≤ dist x y := dist_nonneg
  have h2 : 0 ≤ dist x (0 : I) := dist_nonneg
  positivity

/-- `constZeroMap` is an interpolative Berinde weak operator of the derivative type with kernel
`halfSqKernel`. -/
theorem isInterpolativeBerindeDerivative_constZeroMap :
    IsInterpolativeBerindeDerivative halfSqKernel constZeroMap := by
  rw [isInterpolativeBerindeDerivative_iff]
  exact ⟨1 / 2, 1 / 2, isInterpolativeBerindeDerivativeWith_constZeroMap⟩

/-- Non-vacuity of all standing and local hypotheses of the derivative-type interpolative Berinde
contraction setup: on the non-degenerate compact metric space `I = [0, 1]` (`0 ≠ 1`),
`halfSqKernel` satisfies `IsDerivativeKernel` (with continuous derivative on `[0, ∞)` and
`φ'(0) = 0`) and `twoFixedMap` is a non-constant map (`twoFixedMap 0 ≠ twoFixedMap 1`)
satisfying `IsInterpolativeBerindeDerivative halfSqKernel twoFixedMap`. -/
theorem thm_2_3_standing_hypotheses_nonvacuous :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : Nonempty X)
      (_ : BoundedSpace X) (φ : ℝ → ℝ) (T : X → X),
      (∃ a b : X, a ≠ b) ∧ (∃ x y : X, T x ≠ T y) ∧
        IsDerivativeKernel φ ∧ ContinuousOn (derivWithin φ (Ici 0)) (Ici 0) ∧
        derivWithin φ (Ici 0) 0 = 0 ∧ IsInterpolativeBerindeDerivative φ T := by
  have hT_nonconst : ∃ x y : I, twoFixedMap x ≠ twoFixedMap y := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have hv := congrArg Subtype.val h
    rw [twoFixedMap_coe, twoFixedMap_coe] at hv
    norm_num at hv
  have hcont : ContinuousOn (derivWithin halfSqKernel (Ici 0)) (Ici 0) :=
    ContinuousOn.congr continuousOn_id fun t ht ↦ derivWithin_halfSqKernel ht
  exact ⟨I, inferInstance, inferInstance, inferInstance, inferInstance,
    halfSqKernel, twoFixedMap, ⟨0, 1, by norm_num⟩, hT_nonconst,
    isDerivativeKernel_halfSqKernel, hcont, derivWithin_halfSqKernel le_rfl,
    isInterpolativeBerindeDerivative_twoFixedMap⟩

/-! ### Why the Derivative Berinde Inequality Must Exclude Fixed Points -/

/-- If the derivative-type interpolative Berinde inequality were quantified over all `x, y ∈ X`
(including fixed points) and `derivWithin φ (Ici 0) 0 = 0`, then any map with a fixed point
`xStar` would collapse to the constant map `T y = xStar`. -/
theorem const_of_isInterpolativeBerindeDerivative_all_of_fixedPt {X : Type*} [MetricSpace X]
    {φ : ℝ → ℝ} {lam alpha : ℝ} {T : X → X}
    (hφ : IsDerivativeKernel φ)
    (hzero : derivWithin φ (Ici 0) 0 = 0)
    (halpha : alpha ∈ Ioo (0 : ℝ) 1)
    (hineq : ∀ x y : X, derivWithin φ (Ici 0) (dist (T x) (T y)) ≤
      lam * (derivWithin φ (Ici 0) (dist x y)) ^ alpha *
        (derivWithin φ (Ici 0) (dist x (T x))) ^ (1 - alpha))
    {xStar : X} (hxStar : IsFixedPt T xStar) :
    ∀ y : X, T y = xStar := by
  intro y
  have h1 := hineq xStar y
  rw [hxStar.eq, dist_self, hzero] at h1
  have h1a : 1 - alpha ≠ 0 := by linarith [halpha.2]
  rw [Real.zero_rpow h1a, mul_zero] at h1
  by_contra hne
  have hpos : 0 < dist xStar (T y) := dist_pos.mpr (Ne.symm hne)
  have hφ' := hφ
  rw [isDerivativeKernel_iff] at hφ'
  have hdpos : 0 < derivWithin φ (Ici 0) (dist xStar (T y)) := hφ'.2.2 _ hpos
  linarith

/-! ### Example 2.4 (`L170-L180`, `PQ.jpg`) -/

/-- Quadratic contracting self-map `T(x) = x^2 / 3` on `I = [0, 1]`. -/
noncomputable def ex24Map (x : I) : I :=
  ⟨(x : ℝ) ^ 2 / 3,
    ⟨by positivity, by nlinarith [x.2.1, x.2.2]⟩⟩

lemma ex24Map_def (x : I) : (ex24Map x : ℝ) = (x : ℝ) ^ 2 / 3 := by
  unfold ex24Map; rfl

@[simp, grind =]
lemma ex24Map_coe (x : I) : (ex24Map x : ℝ) = (x : ℝ) ^ 2 / 3 := by
  rw [ex24Map_def]

/-- Cubic derivative kernel `φ(t) = t^3` on `[0, ∞)`. -/
noncomputable def ex24Kernel (t : ℝ) : ℝ := t ^ 3

lemma ex24Kernel_def (t : ℝ) : ex24Kernel t = t ^ 3 := by
  unfold ex24Kernel; rfl

@[simp, grind =]
lemma ex24Kernel_apply (t : ℝ) : ex24Kernel t = t ^ 3 := by
  rw [ex24Kernel_def]

/-- On `[0, ∞)`, `derivWithin ex24Kernel (Ici 0) t = 3 * t ^ 2` for `0 ≤ t`. -/
@[simp]
theorem derivWithin_ex24Kernel {t : ℝ} (ht : 0 ≤ t) :
    derivWithin ex24Kernel (Ici 0) t = 3 * t ^ 2 := by
  have hd : HasDerivAt ex24Kernel (3 * t ^ 2) t := by
    have heq : ex24Kernel = fun s : ℝ ↦ s ^ 3 := funext ex24Kernel_def
    rw [heq]
    simpa using hasDerivAt_pow 3 t
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- `ex24Kernel` satisfies `IsDerivativeKernel`. -/
theorem isDerivativeKernel_ex24Kernel : IsDerivativeKernel ex24Kernel := by
  rw [isDerivativeKernel_iff]
  refine ⟨fun t ht ↦ ?_, ?_, fun ε hε ↦ ?_⟩
  · change 0 ≤ ex24Kernel t
    rw [ex24Kernel_apply]
    exact pow_nonneg (mem_Ici.mp ht) 3
  · have heq : ex24Kernel = fun s : ℝ ↦ s ^ 3 := funext ex24Kernel_def
    rw [heq]
    exact (differentiable_pow 3).differentiableOn
  · rw [derivWithin_ex24Kernel hε.le]
    positivity

/-- Fixed-point characterization for `ex24Map`: `IsFixedPt ex24Map x ↔ x = 0`. -/
theorem isFixedPt_ex24Map_iff (x : I) : IsFixedPt ex24Map x ↔ x = 0 := by
  constructor
  · intro hx
    dsimp [IsFixedPt] at hx
    rw [Subtype.ext_iff, ex24Map_coe] at hx
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hval : (x : ℝ) = 0 := by nlinarith
    exact Subtype.ext hval
  · rintro rfl
    dsimp [IsFixedPt]
    rw [Subtype.ext_iff, ex24Map_coe]
    norm_num

/-- On `I = [0, 1]`, `0` is the unique fixed point of `ex24Map` (`x ↦ x^2 / 3`). -/
theorem existsUnique_fixedPt_ex24Map : ∃! x : I, IsFixedPt ex24Map x :=
  ⟨0, (isFixedPt_ex24Map_iff 0).mpr rfl, fun y hy ↦ (isFixedPt_ex24Map_iff y).mp hy⟩

/-- Refutes the interpolative Berinde derivative condition for `(ex24Map, ex24Kernel)` at
`λ = α = 1 / 2`: at `(x, y) = (1 / 10, 1)`, both points are non-fixed, yet `0.3267 > 0.1305`. -/
theorem not_isInterpolativeBerindeDerivativeWith_ex24Map_half_half :
    ¬ IsInterpolativeBerindeDerivativeWith ex24Kernel (1 / 2) (1 / 2) ex24Map := by
  rw [isInterpolativeBerindeDerivativeWith_iff]
  rintro ⟨_, _, _, hineq⟩
  let x0 : I := ⟨1 / 10, by norm_num, by norm_num⟩
  let y0 : I := ⟨1, by norm_num, by norm_num⟩
  have hx0 : ¬ IsFixedPt ex24Map x0 := by
    intro h
    have hv := congrArg Subtype.val h
    rw [ex24Map_coe] at hv
    norm_num [x0] at hv
  have hy0 : ¬ IsFixedPt ex24Map y0 := by
    intro h
    have hv := congrArg Subtype.val h
    rw [ex24Map_coe] at hv
    norm_num [y0] at hv
  have h := hineq x0 y0 hx0 hy0
  rw [derivWithin_ex24Kernel dist_nonneg, derivWithin_ex24Kernel dist_nonneg,
    derivWithin_ex24Kernel dist_nonneg] at h
  have hd_txy : dist (ex24Map x0) (ex24Map y0) = (99 / 300 : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, ex24Map_coe, ex24Map_coe]
    norm_num [x0, y0]
  have hd_xy : dist x0 y0 = (9 / 10 : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    norm_num [x0, y0]
  have hd_xTx : dist x0 (ex24Map x0) = (29 / 300 : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, ex24Map_coe]
    norm_num [x0]
  rw [hd_txy, hd_xy, hd_xTx] at h
  have hmul_sq : (3 * (9 / 10 : ℝ) ^ 2) * (3 * (29 / 300 : ℝ) ^ 2) ≤ (27 / 100 : ℝ) ^ 2 := by
    norm_num
  have hp1 : ((3 * (9 / 10 : ℝ) ^ 2) ^ (1 / 2 : ℝ)) *
      ((3 * (29 / 300 : ℝ) ^ 2) ^ (1 - (1 / 2 : ℝ))) ≤ (27 / 100 : ℝ) := by
    have hexp : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hexp, ← Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hmul_sq⟩
  linarith

/-- Disproves `IsInterpolativeBerindeDerivative ex24Kernel ex24Map` for ALL `λ ∈ [0, 1)` and
`α ∈ (0, 1)`: as `x → 0+` with `y = 1`, the left-hand side converges to `1 / 3` while the
right-hand side converges to `0`. -/
theorem not_isInterpolativeBerindeDerivative_ex24Map :
    ¬ IsInterpolativeBerindeDerivative ex24Kernel ex24Map := by
  rw [isInterpolativeBerindeDerivative_iff]
  rintro ⟨lam, alpha, h⟩
  rw [isInterpolativeBerindeDerivativeWith_iff] at h
  obtain ⟨_, _, halpha, hineq⟩ := h
  let y0 : I := ⟨1, by norm_num, by norm_num⟩
  have hy0 : ¬ IsFixedPt ex24Map y0 := by
    intro hfix
    have hv := congrArg Subtype.val hfix
    rw [ex24Map_coe] at hv
    norm_num [y0] at hv
  let xseq : ℕ → I := fun n ↦
    ⟨(1 / 2 : ℝ) ^ (n + 1), by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hxseq : ∀ n : ℕ, ¬ IsFixedPt ex24Map (xseq n) := by
    intro n hfix
    have hv := congrArg Subtype.val hfix
    rw [ex24Map_coe] at hv
    dsimp [xseq] at hv
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 : ℝ) := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hbound : ∀ n : ℕ,
      derivWithin ex24Kernel (Ici 0) (dist (ex24Map (xseq n)) (ex24Map y0)) ≤
        lam * (derivWithin ex24Kernel (Ici 0) (dist (xseq n) y0)) ^ alpha *
          (derivWithin ex24Kernel (Ici 0) (dist (xseq n) (ex24Map (xseq n)))) ^ (1 - alpha) :=
    fun n ↦ hineq (xseq n) y0 (hxseq n) hy0
  have hx_tend : Tendsto (fun n ↦ (xseq n : ℝ)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hp.comp (tendsto_add_atTop_nat 1)
  have hlhs_tend : Tendsto
      (fun n ↦ derivWithin ex24Kernel (Ici 0) (dist (ex24Map (xseq n)) (ex24Map y0)))
      atTop (𝓝 (1 / 3)) := by
    have heq : (fun n ↦ derivWithin ex24Kernel (Ici 0) (dist (ex24Map (xseq n)) (ex24Map y0))) =
        fun n ↦ 3 * ((xseq n : ℝ) ^ 2 / 3 - 1 / 3) ^ 2 := by
      ext n
      rw [derivWithin_ex24Kernel dist_nonneg, Subtype.dist_eq, Real.dist_eq, ex24Map_coe,
        ex24Map_coe, sq_abs]
      norm_num [y0]
    rw [heq]
    have hc : Continuous (fun r : ℝ ↦ 3 * (r ^ 2 / 3 - 1 / 3) ^ 2) := by fun_prop
    have hlim : Tendsto (fun n ↦ 3 * ((xseq n : ℝ) ^ 2 / 3 - 1 / 3) ^ 2)
        atTop (𝓝 (3 * ((0 : ℝ) ^ 2 / 3 - 1 / 3) ^ 2)) :=
      hc.continuousAt.tendsto.comp hx_tend
    have hval : (3 : ℝ) * ((0 : ℝ) ^ 2 / 3 - 1 / 3) ^ 2 = 1 / 3 := by norm_num
    rwa [hval] at hlim
  have hrhs_tend : Tendsto
      (fun n ↦ lam * (derivWithin ex24Kernel (Ici 0) (dist (xseq n) y0)) ^ alpha *
        (derivWithin ex24Kernel (Ici 0) (dist (xseq n) (ex24Map (xseq n)))) ^ (1 - alpha))
      atTop (𝓝 0) := by
    have hd1_tend : Tendsto (fun n ↦ (derivWithin ex24Kernel (Ici 0) (dist (xseq n) y0)) ^ alpha)
        atTop (𝓝 (3 ^ alpha)) := by
      have heq : (fun n ↦ derivWithin ex24Kernel (Ici 0) (dist (xseq n) y0)) =
          fun n ↦ 3 * ((xseq n : ℝ) - 1) ^ 2 := by
        ext n
        rw [derivWithin_ex24Kernel dist_nonneg, Subtype.dist_eq, Real.dist_eq, sq_abs]
      have h3 : Tendsto (fun n ↦ derivWithin ex24Kernel (Ici 0) (dist (xseq n) y0))
          atTop (𝓝 3) := by
        rw [heq]
        have hc : Continuous (fun r : ℝ ↦ 3 * (r - 1) ^ 2) := by fun_prop
        have hlim := hc.continuousAt.tendsto.comp hx_tend
        have hval : (3 : ℝ) * ((0 : ℝ) - 1) ^ 2 = 3 := by norm_num
        rwa [hval] at hlim
      exact (continuous_id.rpow_const fun _ ↦ Or.inr halpha.1.le).continuousAt.tendsto.comp h3
    have hd2_tend : Tendsto
        (fun n ↦ (derivWithin ex24Kernel (Ici 0)
          (dist (xseq n) (ex24Map (xseq n)))) ^ (1 - alpha))
        atTop (𝓝 0) := by
      have heq2 : (fun n ↦ derivWithin ex24Kernel (Ici 0) (dist (xseq n) (ex24Map (xseq n)))) =
          fun n ↦ 3 * ((xseq n : ℝ) - (xseq n : ℝ) ^ 2 / 3) ^ 2 := by
        ext n
        rw [derivWithin_ex24Kernel dist_nonneg, Subtype.dist_eq, Real.dist_eq, ex24Map_coe, sq_abs]
      have h0 : Tendsto
          (fun n ↦ derivWithin ex24Kernel (Ici 0) (dist (xseq n) (ex24Map (xseq n))))
          atTop (𝓝 0) := by
        rw [heq2]
        have hc : Continuous (fun r : ℝ ↦ 3 * (r - r ^ 2 / 3) ^ 2) := by fun_prop
        have hlim := hc.continuousAt.tendsto.comp hx_tend
        have hval : (3 : ℝ) * ((0 : ℝ) - (0 : ℝ) ^ 2 / 3) ^ 2 = 0 := by norm_num
        rwa [hval] at hlim
      have h1a : 0 < 1 - alpha := by linarith [halpha.2]
      have hpow_c : Continuous (fun x : ℝ ↦ x ^ (1 - alpha)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr h1a.le
      have hp : Tendsto (fun n ↦ (derivWithin ex24Kernel (Ici 0)
          (dist (xseq n) (ex24Map (xseq n)))) ^ (1 - alpha)) atTop (𝓝 ((0 : ℝ) ^ (1 - alpha))) :=
        hpow_c.continuousAt.tendsto.comp h0
      have hz : (0 : ℝ) ^ (1 - alpha) = 0 := Real.zero_rpow h1a.ne'
      rwa [hz] at hp
    have hprod : Tendsto
        (fun n ↦ lam * (derivWithin ex24Kernel (Ici 0) (dist (xseq n) y0)) ^ alpha *
          (derivWithin ex24Kernel (Ici 0) (dist (xseq n) (ex24Map (xseq n)))) ^ (1 - alpha))
        atTop (𝓝 (lam * (3 ^ alpha) * 0)) :=
      (tendsto_const_nhds.mul hd1_tend).mul hd2_tend
    simpa using hprod
  have hle : (1 / 3 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hbound
  norm_num at hle

/-- Direct refutation of the Definition 2.1 contractive inequality for `(ex24Map, ex24Kernel)`
for all `λ ∈ [0, 1)` and `α ∈ (0, 1)`, deduced from `not_isInterpolativeBerindeDerivative_ex24Map`
and `isDerivativeKernel_ex24Kernel`. -/
theorem not_ex24_contractive_ineq :
    ∀ lam ∈ Ico (0 : ℝ) 1, ∀ alpha ∈ Ioo (0 : ℝ) 1,
      ¬ ∀ x y : I, ¬ IsFixedPt ex24Map x → ¬ IsFixedPt ex24Map y →
        derivWithin ex24Kernel (Ici 0) (dist (ex24Map x) (ex24Map y)) ≤
          lam * (derivWithin ex24Kernel (Ici 0) (dist x y)) ^ alpha *
            (derivWithin ex24Kernel (Ici 0) (dist x (ex24Map x))) ^ (1 - alpha) := by
  intro lam hlam alpha halpha hineq
  apply not_isInterpolativeBerindeDerivative_ex24Map
  rw [isInterpolativeBerindeDerivative_iff]
  refine ⟨lam, alpha, ?_⟩
  rw [isInterpolativeBerindeDerivativeWith_iff]
  exact ⟨isDerivativeKernel_ex24Kernel, hlam, halpha, hineq⟩

end Papers.arxiv_2604_14157
