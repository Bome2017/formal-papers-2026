module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01535.Defs
public import Papers.arxiv_2605_01535.IteratedConstruction

/-!
# Sobolev Energy Bounds and Weak Quasiregularity of the Iterated Limit

This module formalizes Step 2 of Section 2 (`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`, lines 446–466 and 520–523):

1. **Finite-stage annular exhaustion and weak derivative formula**
   (`Papers.«arxiv-2605.01535».partialAnnuli`,
   `Papers.«arxiv-2605.01535».volume_sdiff_partialAnnuli_union_level_eq_zero`,
   `Papers.«arxiv-2605.01535».weakFDeriv_iteratedApprox_ae_eq`):
   up to a Lebesgue null set, `Ω` is partitioned into the stage-`k₀` inner open set `U k₀` (where
   `DF_{k₀} = a ^ (-k₀ * α) • Id` a.e.) and the finite union `partialAnnuli c r a k₀` of annuli
   from levels `0 ≤ k < k₀` (where `DF_{k₀} = iteratedDerivField c r a α` everywhere).
2. **Uniform $W^{1, p}(\Omega)$ bound and $W^{1, p}(\Omega)$ limit**
   (`Papers.«arxiv-2605.01535».memLp_iteratedDerivField_and_tendsto_weakFDeriv`,
   `Papers.«arxiv-2605.01535».memW1p_iteratedPointwiseLimit`):
   whenever `p * α < finrank ℝ E` and the weighted $L^p$ step series
   `∑ k, a ^ (-(k + 1) * α) * δ k * (a ^ (k * finrank ℝ E)) ^ (1 / p)` converges,
   `iteratedPointwiseLimit c r a α ∈ W^{1, p}(Ω)` with weak derivative equal a.e. to
   `iteratedDerivField c r a α`.
3. **Weak $K$-quasiregularity of the limit**
   (`Papers.«arxiv-2605.01535».isWeaklyQuasiregular_of_weakFDeriv_ae_eq_iteratedDerivField`):
   since `det DΦ ≤ 0` and `max_{S^{n-1}} |DΦ ξ| ≤ K min_{S^{n-1}} |DΦ ξ|` hold on every annulus,
   any `W^{1, 1}_loc` map whose weak derivative agrees a.e. with `iteratedDerivField c r a α` is
   weakly `K`-quasiregular.

## Main declarations

* `Papers.«arxiv-2605.01535».partialAnnuli`,
  `Papers.«arxiv-2605.01535».volume_sdiff_partialAnnuli_union_level_eq_zero`,
  `Papers.«arxiv-2605.01535».weakFDeriv_iteratedApprox_ae_eq`.
* `Papers.«arxiv-2605.01535».memLp_iteratedDerivField_and_tendsto_weakFDeriv`,
  `Papers.«arxiv-2605.01535».memW1p_iteratedPointwiseLimit`.
* `Papers.«arxiv-2605.01535».isWeaklyQuasiregular_of_weakFDeriv_ae_eq_iteratedDerivField`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 434–443 (`\eqref{zero null set}`, `\eqref{easy}`):
    `volume_sdiff_partialAnnuli_union_level_eq_zero`,
    `isWeaklyQuasiregular_of_weakFDeriv_ae_eq_iteratedDerivField`.
  * Lines 446–466 and 520–523:
    `weakFDeriv_iteratedApprox_ae_eq`,
    `memLp_iteratedDerivField_and_tendsto_weakFDeriv`,
    `memW1p_iteratedPointwiseLimit`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Sobolev TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_01535

section IteratedSobolevAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Union of all open concentric annuli `ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)`
at levels `0 ≤ k < k₀`. -/
def partialAnnuli (c : ℕ → ℕ → E) (r : ℕ → ℕ → ℝ) (a : ℝ) (k₀ : ℕ) : Set E :=
  ⋃ k < k₀, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma measurableSet_partialAnnuli (c : ℕ → ℕ → E) (r : ℕ → ℕ → ℝ) (a : ℝ) (k₀ : ℕ) :
    MeasurableSet (partialAnnuli c r a k₀) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_ball.diff isClosed_closedBall.measurableSet

/-- **Finite-stage annular exhaustion**: for every `k₀ : ℕ`, `(Ω : Set E)` is covered up to a
Lebesgue null set by `U k₀ ∪ partialAnnuli c r a k₀`. -/
theorem volume_sdiff_partialAnnuli_union_level_eq_zero (hn : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {a : ℝ} {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = (Ω : Set E))
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    (k₀ : ℕ) :
    volume ((Ω : Set E) \ (U k₀ ∪ partialAnnuli c r a k₀)) = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let A : ℕ → Set E := fun k ↦
    ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))
  let N : ℕ → Set E := fun k ↦ U k \ (U (k + 1) ∪ A k)
  have hN_null : ∀ k, volume (N k) = 0 := fun k ↦ by
    simp only [N, hUsucc k, A]
    exact (hpack k).volume_sdiff_scaled_ball_union_annuli_eq_zero a
  have hsub : (Ω : Set E) \ (U k₀ ∪ partialAnnuli c r a k₀) ⊆ ⋃ k < k₀, N k := by
    induction k₀ with
    | zero =>
      intro x hx
      exact False.elim (hx.2 (Or.inl (hU0.symm ▸ hx.1)))
    | succ k ih =>
      intro x hx
      by_cases hxUk : x ∈ U k
      · by_cases hxUk1 : x ∈ U (k + 1)
        · exact False.elim (hx.2 (Or.inl hxUk1))
        · by_cases hxAk : x ∈ A k
          · exact False.elim (hx.2 (Or.inr (mem_iUnion₂.2 ⟨k, Nat.lt_succ_self k, hxAk⟩)))
          · refine mem_iUnion₂.2 ⟨k, Nat.lt_succ_self k, hxUk, ?_⟩
            rintro (h1 | h2)
            · exact hxUk1 h1
            · exact hxAk h2
      · have hx_prev : x ∈ (Ω : Set E) \ (U k ∪ partialAnnuli c r a k) := by
          refine ⟨hx.1, fun hmem ↦ ?_⟩
          rcases hmem with hxUk' | hxPk
          · exact hxUk hxUk'
          · rcases mem_iUnion₂.1 hxPk with ⟨m, hm, hxm⟩
            exact hx.2 (Or.inr (mem_iUnion₂.2 ⟨m, Nat.lt_succ_of_lt hm, hxm⟩))
        rcases mem_iUnion₂.1 (ih hx_prev) with ⟨m, hm, hxm⟩
        exact mem_iUnion₂.2 ⟨m, Nat.lt_succ_of_lt hm, hxm⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun k ↦ measure_iUnion_null fun _ ↦ hN_null k

/-- **Almost-everywhere weak derivative of `iteratedApprox c r a α k₀`** on `Ω`: on
`partialAnnuli c r a k₀` it equals `iteratedDerivField c r a α`, and on `U k₀` it equals the
scalar dilation `(a ^ (-k₀ * α)) • Id`. -/
theorem weakFDeriv_iteratedApprox_ae_eq (hn : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = (Ω : Set E))
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) (k₀ : ℕ) :
    weakFDeriv Ω (iteratedApprox c r a α k₀) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦
        have := Classical.dec (x ∈ partialAnnuli c r a k₀)
        if x ∈ partialAnnuli c r a k₀ then iteratedDerivField c r a α x
        else (a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E := by
  classical
  obtain ⟨M, hM⟩ := lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα k₀
  have hloc : LocallyLipschitzOn (Ω : Set E) (iteratedApprox c r a α k₀) := fun x _ ↦
    let ⟨K', t, ht, hKt⟩ := hM.locallyLipschitz x
    ⟨K', t, mem_nhdsWithin_of_mem_nhds ht, hKt⟩
  have hfderiv_ae :
      weakFDeriv Ω (iteratedApprox c r a α k₀) =ᵐ[volume.restrict (Ω : Set E)]
        fderiv ℝ (iteratedApprox c r a α k₀) :=
    (hloc.memW1pLoc (q := 1)).2
  have hexh : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      x ∈ U k₀ ∪ partialAnnuli c r a k₀ := by
    rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet]
    have hset : {x | ¬ x ∈ U k₀ ∪ partialAnnuli c r a k₀} ∩ (Ω : Set E) =
        (Ω : Set E) \ (U k₀ ∪ partialAnnuli c r a k₀) := by
      ext x; simp [and_comm]
    rw [hset]
    exact volume_sdiff_partialAnnuli_union_level_eq_zero hn hU0 hUsucc hpack k₀
  filter_upwards [hfderiv_ae, hexh] with x hfd hx_union
  rw [hfd]
  by_cases hxP : x ∈ partialAnnuli c r a k₀
  · simp only [hxP, ↓reduceIte]
    rcases mem_iUnion₂.1 hxP with ⟨k, hk, hxk⟩
    rcases mem_iUnion.1 hxk with ⟨j, hxj⟩
    have hA_open : IsOpen (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hev : iteratedApprox c r a α k₀ =ᶠ[𝓝 x]
        radialInversion (c k j) (r k j)
          (iteratedApprox c r a α k (c k j)) (a ^ (-(k : ℝ) * α)) α := by
      filter_upwards [hA_open.mem_nhds hxj] with w hw
      exact iteratedApprox_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hw hk
    have hx_ne : x ≠ c k j := by
      intro hceq
      have hnot := hxj.2
      rw [mem_closedBall, dist_eq_norm, hceq, sub_self, norm_zero, not_le] at hnot
      linarith [mul_pos ha ((hpack k).radius_pos j)]
    have hder : HasFDerivAt (iteratedApprox c r a α k₀)
        (radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x) x :=
      (hasFDerivAt_radialInversion ((hpack k).radius_pos j)
        (iteratedApprox c r a α k (c k j)) (a ^ (-(k : ℝ) * α)) α hx_ne).congr_of_eventuallyEq hev
    rw [hder.fderiv,
      iteratedDerivField_eq_radialInversionDeriv_of_mem_annulus ha1 hUsucc hpack α hxj]
  · simp only [hxP, ↓reduceIte]
    have hxU : x ∈ U k₀ := hx_union.resolve_right hxP
    cases k₀ with
    | zero =>
      have hid : iteratedApprox c r a α 0 = id := funext fun _ ↦ rfl
      rw [hid, fderiv_id]
      simp
    | succ m =>
      rw [hUsucc m] at hxU
      rcases mem_iUnion.1 hxU with ⟨j, hxj⟩
      have hev : iteratedApprox c r a α (m + 1) =ᶠ[𝓝 x]
          fun w ↦ iteratedApprox c r a α m (c m j) +
            (a ^ (-((m + 1 : ℕ) : ℝ) * α)) • (w - c m j) := by
        filter_upwards [isOpen_ball.mem_nhds hxj] with w hw
        exact iteratedApprox_eq_affine_on_inner_ball ha ha1 hpack α m j hw
      have haff_der : HasFDerivAt
          (fun w ↦ iteratedApprox c r a α m (c m j) +
            (a ^ (-((m + 1 : ℕ) : ℝ) * α)) • (w - c m j))
          ((a ^ (-((m + 1 : ℕ) : ℝ) * α)) • ContinuousLinearMap.id ℝ E) x := by
        simpa using ((hasFDerivAt_id x).sub_const (c m j)).const_smul
          (a ^ (-((m + 1 : ℕ) : ℝ) * α)) |>.const_add (iteratedApprox c r a α m (c m j))
      exact (haff_der.congr_of_eventuallyEq hev).fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_radialInversionDeriv {a : ℝ} {y : E} {r t α : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hα : 1 ≤ α) :
    ContinuousOn (radialInversionDeriv y r t α) (ball y r \ closedBall y (a * r)) := by
  have hsmulR_cont : Continuous (fun x : E ↦ (innerSL ℝ (x - y)).smulRight (x - y)) := by
    have hcomp : (fun x : E ↦ (innerSL ℝ (x - y)).smulRight (x - y)) =
        fun x : E ↦ ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ (x - y)) (x - y) := by
      ext x v; simp [sub_smul]
    rw [hcomp]
    exact (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
      (((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).prodMk
        (continuous_id.sub continuous_const))
  have hnorm_ne : ∀ x ∈ ball y r \ closedBall y (a * r), ‖x - y‖ ≠ 0 := by
    intro x hx h0
    have hnot := hx.2
    rw [mem_closedBall, dist_eq_norm, h0, not_le] at hnot
    linarith [mul_pos ha hr]
  have hc_cont : ContinuousOn (fun x ↦ t * (r / ‖x - y‖) ^ α)
      (ball y r \ closedBall y (a * r)) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ ?_)
    · exact continuousOn_const.div (by fun_prop) hnorm_ne
    · intro _ _; exact Or.inr (zero_le_one.trans hα)
  have hcoef_cont : ContinuousOn (fun x ↦ α / ‖x - y‖ ^ 2)
      (ball y r \ closedBall y (a * r)) :=
    continuousOn_const.div (by fun_prop) fun x hx ↦ pow_ne_zero 2 (hnorm_ne x hx)
  have heq : radialInversionDeriv y r t α = fun x ↦
      (t * (r / ‖x - y‖) ^ α) •
        (ContinuousLinearMap.id ℝ E -
          (α / ‖x - y‖ ^ 2) • (innerSL ℝ (x - y)).smulRight (x - y)) := by
    ext x v
    simp only [radialInversionDeriv_apply, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  rw [heq]
  exact hc_cont.smul (continuousOn_const.sub (hcoef_cont.smul hsmulR_cont.continuousOn))

private lemma aestronglyMeasurable_iteratedDerivField (hn : 1 ≤ finrank ℝ E)
    {Ω : Opens E} (hΩfin : volume (Ω : Set E) ≠ ⊤) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = (Ω : Set E))
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) :
    AEStronglyMeasurable (iteratedDerivField c r a α) (volume.restrict (Ω : Set E)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let A : ℕ × ℕ → Set E := fun p ↦
    ball (c p.1 p.2) (r p.1 p.2) \ closedBall (c p.1 p.2) (a * r p.1 p.2)
  have hA_meas : ∀ p, MeasurableSet (A p) := fun p ↦
    measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hA_sub : (⋃ p : ℕ × ℕ, A p) ⊆ (Ω : Set E) := by
    refine iUnion_subset fun p ↦ ?_
    have hanti := antitone_iteratedPacking ha1.le hUsucc hpack
    exact sdiff_subset.trans (((hpack p.1).ball_subset p.2).trans (hU0 ▸ hanti (Nat.zero_le p.1)))
  have h_on_union : AEStronglyMeasurable (iteratedDerivField c r a α)
      (volume.restrict (⋃ p : ℕ × ℕ, A p)) := by
    rw [aestronglyMeasurable_iUnion_iff]
    intro p
    refine AEStronglyMeasurable.congr
      (f := radialInversionDeriv (c p.1 p.2) (r p.1 p.2) (a ^ (-(p.1 : ℝ) * α)) α)
      ((continuousOn_radialInversionDeriv ha ((hpack p.1).radius_pos p.2) hα).aestronglyMeasurable
        (hA_meas p)) ?_
    filter_upwards [ae_restrict_mem (hA_meas p)] with x hx
    exact (iteratedDerivField_eq_radialInversionDeriv_of_mem_annulus ha1 hUsucc hpack α hx).symm
  have hnull : volume ((Ω : Set E) \ ⋃ p : ℕ × ℕ, A p) = 0 := by
    have heq : (⋃ p : ℕ × ℕ, A p) = ⋃ k, ⋃ j, A (k, j) := by
      ext x; simp [Prod.exists]
    rw [heq]
    exact volume_diff_iUnion_iteratedPacking_annuli_eq_zero hΩfin ha ha1 hU0 hUsucc hpack
  have hcongr : volume.restrict (⋃ p : ℕ × ℕ, A p) = volume.restrict (Ω : Set E) := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    have hempty : (⋃ p : ℕ × ℕ, A p) \ (Ω : Set E) = ∅ := sdiff_eq_empty.2 hA_sub
    refine ⟨?_, hnull⟩
    rw [hempty]
    simp
  rwa [← hcongr]

private lemma enorm_sub_rpow_le_two_rpow {H : Type*} [NormedAddCommGroup H] (u v : H)
    {p : ℝ} (hp : 0 ≤ p) :
    ‖u - v‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖u‖ₑ ^ p + ‖v‖ₑ ^ p) := by
  have h1 : ‖u - v‖ₑ ≤ ‖u‖ₑ + ‖v‖ₑ := eNorm_sub_le
  have h2 : ‖u‖ₑ + ‖v‖ₑ ≤ 2 * max ‖u‖ₑ ‖v‖ₑ := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc ‖u - v‖ₑ ^ p ≤ (2 * max ‖u‖ₑ ‖v‖ₑ) ^ p :=
        ENNReal.rpow_le_rpow (h1.trans h2) hp
    _ = (2 : ℝ≥0∞) ^ p * (max ‖u‖ₑ ‖v‖ₑ) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (‖u‖ₑ ^ p + ‖v‖ₑ ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rcases le_total ‖u‖ₑ ‖v‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

private lemma summable_and_tsum_rpow_finrank [Nontrivial E]
    {U : Set E} {c : ℕ → E} {r : ℕ → ℝ}
    (hpack : IsExactBallPacking U c r) (hUfin : volume U ≠ ⊤) :
    Summable (fun j : ℕ ↦ r j ^ finrank ℝ E) ∧
      (∑' j : ℕ, r j ^ finrank ℝ E) * volume.real (ball (0 : E) 1) = volume.real U := by
  have hω_pos : 0 < volume (ball (0 : E) 1) := measure_ball_pos volume (0 : E) zero_lt_one
  have hvol_ball : ∀ j : ℕ,
      volume (ball (c j) (r j)) =
        ENNReal.ofReal (r j ^ finrank ℝ E) * volume (ball (0 : E) 1) := fun j ↦
    Measure.addHaar_ball volume (c j) (hpack.radius_pos j).le
  have htsum_eq :
      (∑' j : ℕ, ENNReal.ofReal (r j ^ finrank ℝ E)) * volume (ball (0 : E) 1) = volume U := by
    rw [← ENNReal.tsum_mul_right]
    simp_rw [← hvol_ball]
    exact hpack.tsum_volume_ball_eq
  have htsum_ne_top : (∑' j : ℕ, ENNReal.ofReal (r j ^ finrank ℝ E)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_mul hω_pos.ne'] at htsum_eq
    exact hUfin htsum_eq.symm
  have hsum_real : Summable (fun j : ℕ ↦ r j ^ finrank ℝ E) := by
    have h1 := ENNReal.summable_toReal htsum_ne_top
    refine h1.congr fun j ↦ ?_
    exact ENNReal.toReal_ofReal (pow_nonneg (hpack.radius_pos j).le _)
  refine ⟨hsum_real, ?_⟩
  have hofReal_tsum :
      ENNReal.ofReal (∑' j : ℕ, r j ^ finrank ℝ E) =
        ∑' j : ℕ, ENNReal.ofReal (r j ^ finrank ℝ E) :=
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg (hpack.radius_pos j).le _) hsum_real
  have htoReal := congrArg ENNReal.toReal htsum_eq
  rw [ENNReal.toReal_mul, ← hofReal_tsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ pow_nonneg (hpack.radius_pos j).le _)] at htoReal
  exact htoReal

/-- **$L^p$ integrability of `iteratedDerivField` and strong $L^p$ convergence of `DF_{k₀}`**
(`arXiv:2605.01535`, eq. (2.5) / `\eqref{energy in one}` and display below it): whenever
`2 ≤ finrank ℝ E`, `volume (Ω : Set E) ≠ ⊤`, and `p.toReal * α < finrank ℝ E`,
`iteratedDerivField c r a α ∈ L^p(Ω)` and
`∫⁻ x in Ω, ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x - iteratedDerivField c r a α x‖ₑ ^ p.toReal`
tends to `0` as `k₀ → ∞`. -/
theorem memLp_iteratedDerivField_and_tendsto_weakFDeriv (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} (hΩfin : volume (Ω : Set E) ≠ ⊤) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = (Ω : Set E))
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hcrit : p.toReal * α < (finrank ℝ E : ℝ)) :
    MemLp (iteratedDerivField c r a α) p (volume.restrict (Ω : Set E)) ∧
      Tendsto (fun k₀ ↦ ∫⁻ x in (Ω : Set E),
        ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x - iteratedDerivField c r a α x‖ₑ ^ p.toReal)
        atTop (𝓝 0) := by
  classical
  have hdim_pos : 0 < finrank ℝ E := Nat.lt_of_lt_of_le (by decide) hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let A : ℕ × ℕ → Set E := fun p' ↦
    ball (c p'.1 p'.2) (r p'.1 p'.2) \ closedBall (c p'.1 p'.2) (a * r p'.1 p'.2)
  have hA_meas : ∀ p', MeasurableSet (A p') := fun p' ↦
    measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hA_disj : Pairwise (Function.onFun Disjoint A) :=
    pairwise_disjoint_iteratedPacking_annuli ha1 hUsucc hpack
  have hA_sub : (⋃ p' : ℕ × ℕ, A p') ⊆ (Ω : Set E) := by
    refine iUnion_subset fun p' ↦ ?_
    have hanti := antitone_iteratedPacking ha1.le hUsucc hpack
    exact sdiff_subset.trans
      (((hpack p'.1).ball_subset p'.2).trans (hU0 ▸ hanti (Nat.zero_le p'.1)))
  have hnull : volume ((Ω : Set E) \ ⋃ p' : ℕ × ℕ, A p') = 0 := by
    have heq : (⋃ p' : ℕ × ℕ, A p') = ⋃ k, ⋃ j, A (k, j) := by
      ext x; simp [Prod.exists]
    rw [heq]
    exact volume_diff_iUnion_iteratedPacking_annuli_eq_zero hΩfin ha ha1 hU0 hUsucc hpack
  have hcongr_meas : volume.restrict (⋃ p' : ℕ × ℕ, A p') = volume.restrict (Ω : Set E) := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    have hempty : (⋃ p' : ℕ × ℕ, A p') \ (Ω : Set E) = ∅ := sdiff_eq_empty.2 hA_sub
    refine ⟨?_, hnull⟩
    rw [hempty]
    simp
  set C₀ : ℝ :=
    (finrank ℝ E : ℝ) * max 1 (α - 1) ^ p.toReal / ((finrank ℝ E : ℝ) - p.toReal * α)
  have hC₀ : 0 ≤ C₀ := by
    have hden : 0 < (finrank ℝ E : ℝ) - p.toReal * α := sub_pos.2 hcrit
    have hM : 0 ≤ max 1 (α - 1) := le_trans zero_le_one (le_max_left _ _)
    positivity
  set C₁ : ℝ := C₀ * volume.real (ball (0 : E) 1)
  have hC₁ : 0 ≤ C₁ := mul_nonneg hC₀ measureReal_nonneg
  set q : ℝ := a ^ ((finrank ℝ E : ℝ) - p.toReal * α)
  have hq0 : 0 ≤ q := Real.rpow_nonneg ha.le _
  have hq1 : q < 1 := Real.rpow_lt_one ha.le ha1 (sub_pos.2 hcrit)
  have hann_bound : ∀ (k j : ℕ),
      ∫⁻ x in A (k, j), ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal ≤
        ENNReal.ofReal (C₁ * (a ^ (-(k : ℝ) * α)) ^ p.toReal * (r k j) ^ finrank ℝ E) := by
    intro k j
    let g : E → ℝ := fun x ↦
      ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x‖ ^ p.toReal
    have hg_cont : ContinuousOn g (A (k, j)) :=
      (continuousOn_radialInversionDeriv ha ((hpack k).radius_pos j) hα).norm.rpow_const
        fun _ _ ↦ Or.inr hp_pos.le
    have hg_bdd : ∀ x ∈ A (k, j),
        ‖g x‖ ≤ (max 1 (α - 1) * a ^ (-(k : ℝ) * α) * a ^ (-α)) ^ p.toReal := by
      intro x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hxa : a * r k j ≤ ‖x - c k j‖ := by
        have hnot := hx.2; rw [mem_closedBall, dist_eq_norm, not_le] at hnot; exact hnot.le
      have hxy : x ≠ c k j := by
        intro hceq; rw [hceq, sub_self, norm_zero] at hxa
        linarith [mul_pos ha ((hpack k).radius_pos j)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
      calc ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x‖
          ≤ max 1 (α - 1) * a ^ (-(k : ℝ) * α) * (r k j / ‖x - c k j‖) ^ α :=
            opNorm_radialInversionDeriv_le ((hpack k).radius_pos j)
              (Real.rpow_nonneg ha.le _) hα hxy
        _ ≤ max 1 (α - 1) * a ^ (-(k : ℝ) * α) * a ^ (-α) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdiv : r k j / ‖x - c k j‖ ≤ a⁻¹ := by
              rw [div_le_iff₀ ((mul_pos ha ((hpack k).radius_pos j)).trans_le hxa)]
              calc r k j = a⁻¹ * (a * r k j) := by
                    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
                _ ≤ a⁻¹ * ‖x - c k j‖ := mul_le_mul_of_nonneg_left hxa (inv_nonneg.2 ha.le)
            rw [Real.rpow_neg ha.le, ← Real.inv_rpow ha.le]
            exact Real.rpow_le_rpow
              (div_nonneg ((hpack k).radius_pos j).le
                ((mul_pos ha ((hpack k).radius_pos j)).trans_le hxa).le)
              hdiv (zero_le_one.trans hα)
    have hA_fin : volume (A (k, j)) < ∞ :=
      lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
    have hg_int : IntegrableOn g (A (k, j)) :=
      IntegrableOn.of_bound hA_fin (hg_cont.aestronglyMeasurable (hA_meas (k, j))) _
        ((ae_restrict_mem (hA_meas (k, j))).mono fun x hx ↦ hg_bdd x hx)
    have hcongr_fun :
        ∫⁻ x in A (k, j), ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal =
          ∫⁻ x in A (k, j), ENNReal.ofReal (g x) := by
      refine setLIntegral_congr_fun (hA_meas (k, j)) fun x hx ↦ ?_
      rw [iteratedDerivField_eq_radialInversionDeriv_of_mem_annulus ha1 hUsucc hpack α hx]
      dsimp [g]
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [hcongr_fun, ← ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hint_le := setIntegral_opNorm_radialInversion_le hn (c k j) ((hpack k).radius_pos j)
      ha ha1 (t := a ^ (-(k : ℝ) * α)) (Real.rpow_nonneg ha.le _) hα hp_pos.le hcrit
    have hconst_eq :
        ((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) * max 1 (α - 1) ^ p.toReal /
            ((finrank ℝ E : ℝ) - p.toReal * α)) * (a ^ (-(k : ℝ) * α)) ^ p.toReal *
          r k j ^ finrank ℝ E =
        C₁ * (a ^ (-(k : ℝ) * α)) ^ p.toReal * r k j ^ finrank ℝ E := by
      dsimp [C₁, C₀]; ring
    rw [hconst_eq] at hint_le
    exact ENNReal.ofReal_le_ofReal hint_le
  have hlevel_bound : ∀ k : ℕ,
      (∑' j : ℕ, ∫⁻ x in A (k, j), ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal) ≤
        ENNReal.ofReal (C₀ * volume.real (Ω : Set E) * q ^ k) := by
    intro k
    have hUk_fin : volume (U k) ≠ ⊤ := by
      rw [volume_iteratedPacking_eq ha ha1 hU0 hUsucc hpack k]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩfin
    obtain ⟨hsum_r, htsum_r⟩ := summable_and_tsum_rpow_finrank (hpack k) hUk_fin
    have hsum_term : Summable (fun j : ℕ ↦
        C₁ * (a ^ (-(k : ℝ) * α)) ^ p.toReal * (r k j) ^ finrank ℝ E) :=
      hsum_r.mul_left _
    have hnn_term : ∀ j : ℕ,
        0 ≤ C₁ * (a ^ (-(k : ℝ) * α)) ^ p.toReal * (r k j) ^ finrank ℝ E := fun j ↦
      mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg (Real.rpow_nonneg ha.le _) _))
        (pow_nonneg ((hpack k).radius_pos j).le _)
    calc (∑' j : ℕ, ∫⁻ x in A (k, j), ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal)
        ≤ ∑' j : ℕ, ENNReal.ofReal
            (C₁ * (a ^ (-(k : ℝ) * α)) ^ p.toReal * (r k j) ^ finrank ℝ E) :=
          tsum_le_tsum (fun j ↦ hann_bound k j)
      _ = ENNReal.ofReal (∑' j : ℕ,
            C₁ * (a ^ (-(k : ℝ) * α)) ^ p.toReal * (r k j) ^ finrank ℝ E) :=
          (ENNReal.ofReal_tsum_of_nonneg hnn_term hsum_term).symm
      _ = ENNReal.ofReal (C₁ * (a ^ (-(k : ℝ) * α)) ^ p.toReal *
            (∑' j : ℕ, (r k j) ^ finrank ℝ E)) := by rw [tsum_mul_left]
      _ = ENNReal.ofReal (C₀ * volume.real (Ω : Set E) * q ^ k) := by
          congr 1
          have hpow_eq : (a ^ (-(k : ℝ) * α)) ^ p.toReal * a ^ (k * finrank ℝ E) = q ^ k := by
            rw [← Real.rpow_mul ha.le, ← Real.rpow_natCast a (k * finrank ℝ E),
              ← Real.rpow_add ha, ← Real.rpow_natCast q k]
            dsimp [q]
            rw [← Real.rpow_mul ha.le]
            congr 1
            push_cast
            ring
          calc C₁ * (a ^ (-(k : ℝ) * α)) ^ p.toReal * (∑' j : ℕ, (r k j) ^ finrank ℝ E)
              = C₀ * (a ^ (-(k : ℝ) * α)) ^ p.toReal *
                  ((∑' j : ℕ, (r k j) ^ finrank ℝ E) * volume.real (ball (0 : E) 1)) := by
                dsimp [C₁]; ring
            _ = C₀ * (a ^ (-(k : ℝ) * α)) ^ p.toReal * volume.real (U k) := by rw [htsum_r]
            _ = C₀ * (a ^ (-(k : ℝ) * α)) ^ p.toReal *
                  (a ^ (k * finrank ℝ E) * volume.real (Ω : Set E)) := by
                change C₀ * (a ^ (-(k : ℝ) * α)) ^ p.toReal * (volume (U k)).toReal = _
                rw [volume_iteratedPacking_eq ha ha1 hU0 hUsucc hpack k,
                  ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
                rfl
            _ = C₀ * volume.real (Ω : Set E) *
                  ((a ^ (-(k : ℝ) * α)) ^ p.toReal * a ^ (k * finrank ℝ E)) := by ring
            _ = C₀ * volume.real (Ω : Set E) * q ^ k := by rw [hpow_eq]
  have hgeom_sum : Summable (fun k : ℕ ↦ C₀ * volume.real (Ω : Set E) * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hmeas_deriv : AEStronglyMeasurable (iteratedDerivField c r a α)
      (volume.restrict (Ω : Set E)) :=
    aestronglyMeasurable_iteratedDerivField (by omega) hΩfin ha ha1 hU0 hUsucc hpack hα
  have htotal_lt_top :
      ∫⁻ x in (Ω : Set E), ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal < ∞ := by
    rw [← hcongr_meas, lintegral_iUnion hA_meas hA_disj, tsum_prod']
    calc (∑' k : ℕ, ∑' j : ℕ, ∫⁻ x in A (k, j), ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal)
        ≤ ∑' k : ℕ, ENNReal.ofReal (C₀ * volume.real (Ω : Set E) * q ^ k) :=
          tsum_le_tsum hlevel_bound
      _ = ENNReal.ofReal (∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg (mul_nonneg hC₀ measureReal_nonneg) (pow_nonneg hq0 _))
            hgeom_sum).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hmemLp_deriv : MemLp (iteratedDerivField c r a α) p (volume.restrict (Ω : Set E)) :=
    memLp_iff.2 <| by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas_deriv]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le) htotal_lt_top.ne
  refine ⟨hmemLp_deriv, ?_⟩
  let twoPow : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p.toReal
  have htwoPow_ne_top : twoPow ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top
  let tail1 : ℕ → ℝ≥0∞ := fun k₀ ↦
    twoPow * (ENNReal.ofReal (q ^ k₀) * volume (Ω : Set E))
  let tail2 : ℕ → ℝ≥0∞ := fun k₀ ↦
    twoPow *
      ENNReal.ofReal ((∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ k) -
        ∑ k ∈ Finset.range k₀, C₀ * volume.real (Ω : Set E) * q ^ k)
  have hbound_k₀ : ∀ k₀ : ℕ,
      ∫⁻ x in (Ω : Set E),
          ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x - iteratedDerivField c r a α x‖ₑ ^ p.toReal ≤
        tail1 k₀ + tail2 k₀ := by
    intro k₀
    have hsplit_set :
        ∫⁻ x in (Ω : Set E),
            ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x -
              iteratedDerivField c r a α x‖ₑ ^ p.toReal =
          (∫⁻ x in (Ω : Set E) ∩ partialAnnuli c r a k₀,
              ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x -
                iteratedDerivField c r a α x‖ₑ ^ p.toReal) +
            ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
              ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x -
                iteratedDerivField c r a α x‖ₑ ^ p.toReal :=
      (lintegral_inter_add_sdiff _ _ (measurableSet_partialAnnuli c r a k₀)).symm
    have hterm_zero :
        ∫⁻ x in (Ω : Set E) ∩ partialAnnuli c r a k₀,
            ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x -
              iteratedDerivField c r a α x‖ₑ ^ p.toReal = 0 := by
      have hfd := weakFDeriv_iteratedApprox_ae_eq (by omega) ha ha1 hU0 hUsucc hpack hα k₀
      have hfd_int :
          weakFDeriv Ω (iteratedApprox c r a α k₀) =ᵐ[
            volume.restrict ((Ω : Set E) ∩ partialAnnuli c r a k₀)]
            fun x ↦
              have := Classical.dec (x ∈ partialAnnuli c r a k₀)
              if x ∈ partialAnnuli c r a k₀ then iteratedDerivField c r a α x
              else (a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E :=
        ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hfd
      have hae_zero :
          (fun x ↦ ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x -
              iteratedDerivField c r a α x‖ₑ ^ p.toReal) =ᵐ[
            volume.restrict ((Ω : Set E) ∩ partialAnnuli c r a k₀)] fun _ ↦ 0 := by
        have hmem_ae : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ partialAnnuli c r a k₀),
            x ∈ (Ω : Set E) ∩ partialAnnuli c r a k₀ :=
          ae_restrict_mem (Ω.isOpen.measurableSet.inter (measurableSet_partialAnnuli c r a k₀))
        filter_upwards [hfd_int, hmem_ae] with x hx hx_int
        simp only [hx, hx_int.2, ↓reduceIte, sub_self, eNorm_zero,
          ENNReal.zero_rpow_of_pos hp_pos]
      rw [lintegral_congr_ae hae_zero, lintegral_zero]
    have hterm_diff :
        ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
            ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x -
              iteratedDerivField c r a α x‖ₑ ^ p.toReal ≤
          twoPow *
            ((∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
                ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x‖ₑ ^ p.toReal) +
              ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
                ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal) := by
      obtain ⟨M₀, hM₀⟩ := lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα k₀
      have hloc₀ : LocallyLipschitzOn (Ω : Set E) (iteratedApprox c r a α k₀) := fun x _ ↦
        let ⟨K', t, ht, hKt⟩ := hM₀.locallyLipschitz x
        ⟨K', t, mem_nhdsWithin_of_mem_nhds ht, hKt⟩
      have hmeas_wk : AEStronglyMeasurable (weakFDeriv Ω (iteratedApprox c r a α k₀))
          (volume.restrict ((Ω : Set E) \ partialAnnuli c r a k₀)) := by
        have hae₀ : weakFDeriv Ω (iteratedApprox c r a α k₀) =ᵐ[volume.restrict (Ω : Set E)]
            fderiv ℝ (iteratedApprox c r a α k₀) :=
          (hloc₀.memW1pLoc (q := p)).2
        exact ((measurable_fderiv ℝ _).aestronglyMeasurable.congr hae₀.symm).mono_measure
          (Measure.restrict_mono sdiff_subset le_rfl)
      calc ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
              ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x -
                iteratedDerivField c r a α x‖ₑ ^ p.toReal
          ≤ ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
              (twoPow *
                (‖weakFDeriv Ω (iteratedApprox c r a α k₀) x‖ₑ ^ p.toReal +
                  ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal)) :=
            lintegral_mono fun x ↦ enorm_sub_rpow_le_two_rpow _ _ hp_pos.le
        _ = twoPow *
              ((∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
                  ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x‖ₑ ^ p.toReal) +
                ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
                  ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal) := by
            rw [lintegral_const_mul' _ _ htwoPow_ne_top,
              lintegral_add_left' (hmeas_wk.eNorm.pow_const p.toReal)]
    have hwk_tail :
        ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
            ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x‖ₑ ^ p.toReal ≤
          ENNReal.ofReal (q ^ k₀) * volume (Ω : Set E) := by
      have hfd := weakFDeriv_iteratedApprox_ae_eq (by omega) ha ha1 hU0 hUsucc hpack hα k₀
      have hsub_u : (Ω : Set E) \ partialAnnuli c r a k₀ ⊆
          U k₀ ∪ ((Ω : Set E) \ (U k₀ ∪ partialAnnuli c r a k₀)) := by
        intro x hx
        by_cases hxU : x ∈ U k₀
        · exact Or.inl hxU
        · exact Or.inr ⟨hx.1, fun hmem ↦ hmem.elim hxU hx.2⟩
      have hvol_le : volume ((Ω : Set E) \ partialAnnuli c r a k₀) ≤
          ENNReal.ofReal (a ^ (k₀ * finrank ℝ E)) * volume (Ω : Set E) := by
        calc volume ((Ω : Set E) \ partialAnnuli c r a k₀)
            ≤ volume (U k₀ ∪ ((Ω : Set E) \ (U k₀ ∪ partialAnnuli c r a k₀))) :=
              measure_mono hsub_u
          _ ≤ volume (U k₀) + volume ((Ω : Set E) \ (U k₀ ∪ partialAnnuli c r a k₀)) :=
              measure_union_le _ _
          _ = ENNReal.ofReal (a ^ (k₀ * finrank ℝ E)) * volume (Ω : Set E) := by
              rw [volume_sdiff_partialAnnuli_union_level_eq_zero (by omega) hU0 hUsucc hpack k₀,
                add_zero, volume_iteratedPacking_eq ha ha1 hU0 hUsucc hpack k₀]
      have hfd_sub :
          weakFDeriv Ω (iteratedApprox c r a α k₀) =ᵐ[
            volume.restrict ((Ω : Set E) \ partialAnnuli c r a k₀)]
            fun x ↦
              have := Classical.dec (x ∈ partialAnnuli c r a k₀)
              if x ∈ partialAnnuli c r a k₀ then iteratedDerivField c r a α x
              else (a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E :=
        ae_mono (Measure.restrict_mono sdiff_subset le_rfl) hfd
      have hconst_val :
          ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
              ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x‖ₑ ^ p.toReal =
            ∫⁻ _ in (Ω : Set E) \ partialAnnuli c r a k₀,
              ‖(a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E‖ₑ ^ p.toReal := by
        refine lintegral_congr_ae ?_
        have hmem_ae : ∀ᵐ x ∂volume.restrict ((Ω : Set E) \ partialAnnuli c r a k₀),
            x ∈ (Ω : Set E) \ partialAnnuli c r a k₀ :=
          ae_restrict_mem (Ω.isOpen.measurableSet.diff (measurableSet_partialAnnuli c r a k₀))
        filter_upwards [hfd_sub, hmem_ae] with x hx hx_diff
        simp only [hx, hx_diff.2, ↓reduceIte]
      rw [hconst_val, setLIntegral_const]
      have hnorm_id : ‖(a ^ (-(k₀ : ℝ) * α)) • ContinuousLinearMap.id ℝ E‖ₑ ^ p.toReal =
          ENNReal.ofReal ((a ^ (-(k₀ : ℝ) * α)) ^ p.toReal) := by
        rw [← ofReal_norm, norm_smul, ContinuousLinearMap.norm_id, mul_one,
          Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha.le _) hp_pos.le]
      rw [hnorm_id]
      calc ENNReal.ofReal ((a ^ (-(k₀ : ℝ) * α)) ^ p.toReal) *
              volume ((Ω : Set E) \ partialAnnuli c r a k₀)
          ≤ ENNReal.ofReal ((a ^ (-(k₀ : ℝ) * α)) ^ p.toReal) *
              (ENNReal.ofReal (a ^ (k₀ * finrank ℝ E)) * volume (Ω : Set E)) :=
            mul_le_mul_right hvol_le _
        _ = ENNReal.ofReal (q ^ k₀) * volume (Ω : Set E) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg ha.le _) _)]
            congr 2
            rw [← Real.rpow_mul ha.le, ← Real.rpow_natCast a (k₀ * finrank ℝ E),
              ← Real.rpow_add ha, ← Real.rpow_natCast q k₀]
            dsimp [q]
            rw [← Real.rpow_mul ha.le]
            congr 1
            push_cast
            ring
    have hg_tail :
        ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
            ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal ≤
          ENNReal.ofReal ((∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ k) -
            ∑ k ∈ Finset.range k₀, C₀ * volume.real (Ω : Set E) * q ^ k) := by
      have hsub_ann : (Ω : Set E) \ partialAnnuli c r a k₀ ⊆
          (⋃ p' : {p' : ℕ × ℕ // k₀ ≤ p'.1}, A p'.1) ∪ ((Ω : Set E) \ ⋃ p' : ℕ × ℕ, A p') := by
        intro x hx
        by_cases hx_all : x ∈ ⋃ p' : ℕ × ℕ, A p'
        · rcases mem_iUnion.1 hx_all with ⟨p', hxp'⟩
          by_cases hk : k₀ ≤ p'.1
          · exact Or.inl (mem_iUnion.2 ⟨⟨p', hk⟩, hxp'⟩)
          · push Not at hk
            exact False.elim (hx.2 (mem_iUnion₂.2 ⟨p'.1, hk, mem_iUnion.2 ⟨p'.2, hxp'⟩⟩))
        · exact Or.inr ⟨hx.1, hx_all⟩
      have hdisj_sub :
          Pairwise (Function.onFun Disjoint fun p' : {p' : ℕ × ℕ // k₀ ≤ p'.1} ↦ A p'.1) :=
        fun p₁ p₂ hne ↦ hA_disj (fun h ↦ hne (Subtype.ext h))
      calc ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
              ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal
          ≤ ∫⁻ x in (⋃ p' : {p' : ℕ × ℕ // k₀ ≤ p'.1}, A p'.1) ∪
                ((Ω : Set E) \ ⋃ p' : ℕ × ℕ, A p'),
              ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal := lintegral_mono_set hsub_ann
        _ ≤ (∫⁻ x in ⋃ p' : {p' : ℕ × ℕ // k₀ ≤ p'.1}, A p'.1,
                ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal) +
              ∫⁻ x in (Ω : Set E) \ ⋃ p' : ℕ × ℕ, A p',
                ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal := lintegral_union_le _ _ _
        _ = ∑' p' : {p' : ℕ × ℕ // k₀ ≤ p'.1},
              ∫⁻ x in A p'.1, ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal := by
            rw [setLIntegral_measure_zero _ _ hnull, add_zero,
              lintegral_iUnion (s := fun p' : {p' : ℕ × ℕ // k₀ ≤ p'.1} ↦ A p'.1)
                (fun p' ↦ hA_meas p'.1) hdisj_sub]
        _ = ∑' p' : ℕ × ℕ,
              if k₀ ≤ p'.1 then
                ∫⁻ x in A p', ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal
              else 0 := by
            have hsub_eq := tsum_subtype {p' : ℕ × ℕ | k₀ ≤ p'.1}
              (fun p' ↦ ∫⁻ x in A p', ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal)
            simp only [Set.indicator_apply] at hsub_eq
            exact hsub_eq
        _ = ∑' k : ℕ, ∑' j : ℕ,
              if k₀ ≤ k then ∫⁻ x in A (k, j), ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal else 0 :=
            tsum_prod'
        _ ≤ ∑' k : ℕ, ENNReal.ofReal
              (if k₀ ≤ k then C₀ * volume.real (Ω : Set E) * q ^ k else 0) := by
            refine tsum_le_tsum fun k ↦ ?_
            by_cases hk : k₀ ≤ k
            · simp only [hk, ↓reduceIte]
              exact hlevel_bound k
            · simp [hk]
        _ = ENNReal.ofReal (∑' k : ℕ,
              if k₀ ≤ k then C₀ * volume.real (Ω : Set E) * q ^ k else 0) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun k ↦ by
                split_ifs
                · exact mul_nonneg (mul_nonneg hC₀ measureReal_nonneg) (pow_nonneg hq0 _)
                · exact le_rfl)
              (hgeom_sum.indicator {k | k₀ ≤ k} |>.congr fun k ↦ by
                simp [Set.indicator_apply])).symm
        _ = ENNReal.ofReal ((∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ k) -
              ∑ k ∈ Finset.range k₀, C₀ * volume.real (Ω : Set E) * q ^ k) := by
            congr 1
            have hsplit_sum := hgeom_sum.sum_add_tsum_nat_add k₀
            have hshift :
                (∑' k : ℕ, if k₀ ≤ k then C₀ * volume.real (Ω : Set E) * q ^ k else 0) =
                  ∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ (k + k₀) := by
              have hcomp : (fun k : ℕ ↦ C₀ * volume.real (Ω : Set E) * q ^ (k + k₀)) =
                  (fun m : ℕ ↦ if k₀ ≤ m then C₀ * volume.real (Ω : Set E) * q ^ m else 0) ∘
                    (fun k : ℕ ↦ k + k₀) := by
                ext k; simp
              rw [hcomp]
              refine (Function.Injective.tsum_eq
                (fun _ _ h ↦ Nat.add_right_cancel h) fun m hm ↦ ?_).symm
              by_contra hnot_mem
              have hlt : ¬ k₀ ≤ m := fun hle ↦ hnot_mem ⟨m - k₀, Nat.sub_add_cancel hle⟩
              simp [hlt] at hm
            rw [hshift]
            linarith
    rw [hsplit_set, hterm_zero, zero_add]
    calc ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
            ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x -
              iteratedDerivField c r a α x‖ₑ ^ p.toReal
        ≤ twoPow *
            ((∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
                ‖weakFDeriv Ω (iteratedApprox c r a α k₀) x‖ₑ ^ p.toReal) +
              ∫⁻ x in (Ω : Set E) \ partialAnnuli c r a k₀,
                ‖iteratedDerivField c r a α x‖ₑ ^ p.toReal) := hterm_diff
      _ ≤ twoPow *
            (ENNReal.ofReal (q ^ k₀) * volume (Ω : Set E) +
              ENNReal.ofReal ((∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ k) -
                ∑ k ∈ Finset.range k₀, C₀ * volume.real (Ω : Set E) * q ^ k)) :=
          mul_le_mul_right (add_le_add hwk_tail hg_tail) _
      _ = tail1 k₀ + tail2 k₀ := mul_add _ _ _
  have htend1 : Tendsto tail1 atTop (𝓝 0) := by
    have hq_lim : Tendsto (fun k₀ : ℕ ↦ ENNReal.ofReal (q ^ k₀)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    simpa [tail1] using ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.mul_const hq_lim (Or.inr hΩfin)) (Or.inr htwoPow_ne_top)
  have htend2 : Tendsto tail2 atTop (𝓝 0) := by
    have hsub_lim : Tendsto (fun k₀ : ℕ ↦
        (∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ k) -
          ∑ k ∈ Finset.range k₀, C₀ * volume.real (Ω : Set E) * q ^ k) atTop (𝓝 0) := by
      have hlim : Tendsto (fun k₀ : ℕ ↦
          (∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ k) -
            ∑ k ∈ Finset.range k₀, C₀ * volume.real (Ω : Set E) * q ^ k) atTop
          (𝓝 ((∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ k) -
            ∑' k : ℕ, C₀ * volume.real (Ω : Set E) * q ^ k)) :=
        tendsto_const_nhds.sub hgeom_sum.hasSum.tendsto_sum_nat
      rw [sub_self] at hlim
      exact hlim
    simpa [tail2, ENNReal.ofReal_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal hsub_lim) (Or.inr htwoPow_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using htend1.add htend2) (fun _ ↦ bot_le) hbound_k₀

/-- **$W^{1, p}(\Omega)$ membership of `iteratedPointwiseLimit`** (`arXiv:2605.01535`, lines 458–466
and 520–523): on any bounded open set `Ω` with `2 ≤ finrank ℝ E`, `p.toReal * α < finrank ℝ E`,
and summable weighted $L^p$ step sizes `∑ k, a ^ (-(k + 1) * α) * δ k * (a ^ (k * n)) ^ (1 / p)`,
`iteratedPointwiseLimit c r a α` belongs to `W^{1, p}(Ω)` and has weak derivative equal a.e. to
`iteratedDerivField c r a α`. -/
theorem memW1p_iteratedPointwiseLimit (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} (hΩbdd : Bornology.IsBounded (Ω : Set E)) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = (Ω : Set E))
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {α : ℝ} (hα : 1 ≤ α) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k) (hr_le : ∀ k j, r k j ≤ δ k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hcrit : p.toReal * α < (finrank ℝ E : ℝ))
    (hsum_Lp : Summable (fun k : ℕ ↦
      a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k * (a ^ (k * finrank ℝ E)) ^ (1 / p.toReal))) :
    MemW1p p Ω (iteratedPointwiseLimit c r a α) ∧
      weakFDeriv Ω (iteratedPointwiseLimit c r a α) =ᵐ[volume.restrict (Ω : Set E)]
        iteratedDerivField c r a α := by
  have hdim_pos : 0 < finrank ℝ E := Nat.lt_of_lt_of_le (by decide) hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  have hΩfin : volume (Ω : Set E) ≠ ⊤ := hΩbdd.measure_lt_top.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hlip_mem : ∀ k : ℕ, MemW1p p Ω (iteratedApprox c r a α k) := fun k ↦ by
    obtain ⟨M, hM⟩ := lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα k
    obtain ⟨K₀, hK₀⟩ := hΩbdd.subset_closedBall (0 : E)
    have hloc : LocallyLipschitzOn (Ω : Set E) (iteratedApprox c r a α k) := fun x _ ↦
      let ⟨K', t, ht, hKt⟩ := hM.locallyLipschitz x
      ⟨K', t, mem_nhdsWithin_of_mem_nhds ht, hKt⟩
    have hw1p_cb : MemW1pLoc volume Ω p (iteratedApprox c r a α k) :=
      (hloc.memW1pLoc (q := p)).1
    have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
      ⟨by simpa using hΩbdd.measure_lt_top⟩
    have hmem_f : MemLp (iteratedApprox c r a α k) p (volume.restrict (Ω : Set E)) := by
      refine MemLp.of_bound hM.continuous.aestronglyMeasurable
        (‖iteratedApprox c r a α k 0‖ + (M : ℝ) * max K₀ 0) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hx_cb : ‖x‖ ≤ max K₀ 0 := by
        have h1 := mem_closedBall_zero_iff.1 (hK₀ hx)
        exact h1.trans (le_max_left _ _)
      have hlip0 := hM.dist_le_mul x 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip0
      have htri := norm_le_insert' (iteratedApprox c r a α k x) (iteratedApprox c r a α k 0)
      have hmul_cb : (M : ℝ) * ‖x‖ ≤ (M : ℝ) * max K₀ 0 :=
        mul_le_mul_of_nonneg_left hx_cb (NNReal.coe_nonneg M)
      linarith
    have hmem_df : MemLp (weakFDeriv Ω (iteratedApprox c r a α k)) p
        (volume.restrict (Ω : Set E)) := by
      have hae : weakFDeriv Ω (iteratedApprox c r a α k) =ᵐ[volume.restrict (Ω : Set E)]
          fderiv ℝ (iteratedApprox c r a α k) :=
        (hloc.memW1pLoc (q := p)).2
      have hbound : ∀ x ∈ (Ω : Set E), ‖fderiv ℝ (iteratedApprox c r a α k) x‖ ≤ M := fun x _ ↦
        norm_fderiv_le_of_lipschitz ℝ hM
      have htop : MemLp (fderiv ℝ (iteratedApprox c r a α k)) ∞ (volume.restrict (Ω : Set E)) :=
        memLp_top_of_bound (measurable_fderiv ℝ _).aestronglyMeasurable M
          ((ae_restrict_mem Ω.isOpen.measurableSet).mono hbound)
      exact (htop.mono_exponent le_top).ae_eq hae.symm
    exact memW1p_def.2 ⟨hmem_f, weakFDeriv Ω (iteratedApprox c r a α k),
      memW1pLoc_hasWeakFDerivOn_weakFDeriv hw1p_cb, hmem_df⟩
  let b : ℕ → ℝ := fun k ↦
    2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k *
      (a ^ (k * finrank ℝ E)) ^ (1 / p.toReal) * (volume.real (Ω : Set E)) ^ (1 / p.toReal)
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by
    dsimp [b]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg zero_le_two (Real.rpow_nonneg ha.le _)) (hδ k))
      (Real.rpow_nonneg (pow_nonneg ha.le _) _))
      (Real.rpow_nonneg measureReal_nonneg _)
  have hb_sum : Summable b := by
    have h1 : Summable (fun k : ℕ ↦ 2 * (a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k *
        (a ^ (k * finrank ℝ E)) ^ (1 / p.toReal)) * (volume.real (Ω : Set E)) ^ (1 / p.toReal)) :=
      (hsum_Lp.mul_left 2).mul_right _
    refine h1.congr fun k ↦ ?_
    dsimp [b]; ring
  have hstep_eLp : ∀ k : ℕ,
      eLpNorm (fun x ↦ iteratedApprox c r a α (k + 1) x - iteratedApprox c r a α k x) p
        (volume.restrict (Ω : Set E)) ≤ ENNReal.ofReal (b k) := by
    intro k
    have hmeas_diff : AEStronglyMeasurable
        (fun x ↦ iteratedApprox c r a α (k + 1) x - iteratedApprox c r a α k x)
        (volume.restrict (Ω : Set E)) :=
      ((hlip_mem (k + 1)).memLp.sub (hlip_mem k).memLp).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas_diff]
    have hsupp :
        ∫⁻ x in (Ω : Set E),
            ‖iteratedApprox c r a α (k + 1) x - iteratedApprox c r a α k x‖ₑ ^ p.toReal ≤
          ENNReal.ofReal ((2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k) ^ p.toReal) *
            volume (U k) := by
      have hzero_out : ∀ x ∈ (Ω : Set E) \ U k,
          ‖iteratedApprox c r a α (k + 1) x - iteratedApprox c r a α k x‖ₑ ^ p.toReal = 0 := by
        intro x hx
        have hnot_ball : x ∉ ⋃ j, ball (c k j) (r k j) := fun hmem ↦
          hx.2 ((hpack k).iUnion_ball_subset hmem)
        rw [iteratedApprox_succ_of_not_mem_iUnion c r a α k hnot_ball, sub_self, eNorm_zero,
          ENNReal.zero_rpow_of_pos hp_pos]
      have hU_sub : U k ⊆ (Ω : Set E) := by
        have hanti := antitone_iteratedPacking ha1.le hUsucc hpack
        exact hU0 ▸ hanti (Nat.zero_le k)
      have hU_meas : MeasurableSet (U k) :=
        (isOpen_iteratedPacking Ω.isOpen hU0 hUsucc k).measurableSet
      rw [← lintegral_inter_add_sdiff _ _ hU_meas, inter_eq_right.2 hU_sub,
        setLIntegral_congr_fun (Ω.isOpen.measurableSet.diff hU_meas) hzero_out,
        lintegral_zero, add_zero]
      calc ∫⁻ x in U k,
              ‖iteratedApprox c r a α (k + 1) x - iteratedApprox c r a α k x‖ₑ ^ p.toReal
          ≤ ∫⁻ _ in U k,
              ENNReal.ofReal ((2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k) ^ p.toReal) := by
            refine setLIntegral_mono' hU_meas fun x _ ↦ ?_
            have hbd := norm_iteratedApprox_succ_sub_le ha ha1 hUsucc hpack hα hδ hr_le k x
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hbd hp_pos.le)
        _ = ENNReal.ofReal ((2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k) ^ p.toReal) *
              volume (U k) := setLIntegral_const _ _
    have hvol_Uk : volume (U k) =
        ENNReal.ofReal (a ^ (k * finrank ℝ E) * volume.real (Ω : Set E)) := by
      rw [volume_iteratedPacking_eq ha ha1 hU0 hUsucc hpack k,
        ← ENNReal.ofReal_toReal hΩfin, ← ENNReal.ofReal_mul (pow_nonneg ha.le _)]
      rfl
    have hprod_nonneg : 0 ≤ (2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k) ^ p.toReal *
        (a ^ (k * finrank ℝ E) * volume.real (Ω : Set E)) :=
      mul_nonneg
        (Real.rpow_nonneg
          (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg ha.le _)) (hδ k)) _)
        (mul_nonneg (pow_nonneg ha.le _) measureReal_nonneg)
    calc (∫⁻ x in (Ω : Set E),
            ‖iteratedApprox c r a α (k + 1) x - iteratedApprox c r a α k x‖ₑ ^ p.toReal) ^
            (1 / p.toReal)
        ≤ (ENNReal.ofReal ((2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k) ^ p.toReal) *
            ENNReal.ofReal (a ^ (k * finrank ℝ E) * volume.real (Ω : Set E))) ^
            (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (hvol_Uk ▸ hsupp) (one_div_nonneg.2 hp_pos.le)
      _ = ENNReal.ofReal (((2 * a ^ (-((k + 1 : ℕ) : ℝ) * α) * δ k) ^ p.toReal *
            (a ^ (k * finrank ℝ E) * volume.real (Ω : Set E))) ^ (1 / p.toReal)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg
                (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg ha.le _)) (hδ k)) _),
            ENNReal.ofReal_rpow_of_nonneg hprod_nonneg (one_div_nonneg.2 hp_pos.le)]
      _ = ENNReal.ofReal (b k) := by
          congr 1
          rw [Real.mul_rpow (Real.rpow_nonneg
                (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg ha.le _)) (hδ k)) _)
                (mul_nonneg (pow_nonneg ha.le _) measureReal_nonneg),
            ← Real.rpow_mul (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg ha.le _)) (hδ k)),
            mul_one_div_cancel hp_pos.ne', Real.rpow_one,
            Real.mul_rpow (pow_nonneg ha.le _) measureReal_nonneg]
          dsimp [b]; ring
  have hrange_eLp : ∀ {k₀ m : ℕ}, k₀ ≤ m →
      eLpNorm (fun x ↦ iteratedApprox c r a α m x - iteratedApprox c r a α k₀ x) p
        (volume.restrict (Ω : Set E)) ≤ ∑ i ∈ Finset.Ico k₀ m, ENNReal.ofReal (b i) := by
    intro k₀ m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hfun_eq :
          (fun x ↦ iteratedApprox c r a α (k₀ + d + 1) x - iteratedApprox c r a α k₀ x) =
            (fun x ↦ iteratedApprox c r a α (k₀ + d + 1) x - iteratedApprox c r a α (k₀ + d) x) +
              (fun x ↦ iteratedApprox c r a α (k₀ + d) x - iteratedApprox c r a α k₀ x) := by
        ext x; simp
      rw [hfun_eq]
      calc eLpNorm ((fun x ↦ iteratedApprox c r a α (k₀ + d + 1) x -
              iteratedApprox c r a α (k₀ + d) x) +
            (fun x ↦ iteratedApprox c r a α (k₀ + d) x - iteratedApprox c r a α k₀ x)) p
            (volume.restrict (Ω : Set E))
          ≤ eLpNorm (fun x ↦ iteratedApprox c r a α (k₀ + d + 1) x -
              iteratedApprox c r a α (k₀ + d) x) p (volume.restrict (Ω : Set E)) +
            eLpNorm (fun x ↦ iteratedApprox c r a α (k₀ + d) x -
              iteratedApprox c r a α k₀ x) p (volume.restrict (Ω : Set E)) :=
            eLpNorm_add_le hp1
        _ ≤ ENNReal.ofReal (b (k₀ + d)) + ∑ i ∈ Finset.Ico k₀ (k₀ + d), ENNReal.ofReal (b i) :=
            add_le_add (hstep_eLp (k₀ + d)) (ih (Nat.le_add_right k₀ d))
        _ = ∑ i ∈ Finset.Ico k₀ (k₀ + d + 1), ENNReal.ofReal (b i) := by
            rw [Finset.sum_Ico_succ_top (Nat.le_add_right k₀ d), add_comm]
  have hae_lim : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      Tendsto (fun m ↦ iteratedApprox c r a α m x) atTop
        (𝓝 (iteratedPointwiseLimit c r a α x)) := by
    have hnull_ann : ∀ᵐ x ∂volume.restrict (Ω : Set E),
        x ∈ ⋃ k, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
      rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet]
      have hset : {x | ¬ x ∈ ⋃ k, ⋃ j,
          (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))} ∩ (Ω : Set E) =
          (Ω : Set E) \ ⋃ k, ⋃ j,
            (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
        ext x; simp [and_comm]
      rw [hset]
      exact volume_diff_iUnion_iteratedPacking_annuli_eq_zero hΩfin ha ha1 hU0 hUsucc hpack
    filter_upwards [hnull_ann] with x hx
    rcases mem_iUnion.1 hx with ⟨k, hxk⟩
    rcases mem_iUnion.1 hxk with ⟨j, hxj⟩
    have hev : ∀ᶠ m in atTop,
        iteratedApprox c r a α m x = iteratedPointwiseLimit c r a α x := by
      filter_upwards [eventually_ge_atTop (k + 1)] with m hm
      rw [iteratedApprox_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hxj hm,
        iteratedPointwiseLimit_eq_radialInversion_of_mem_annulus ha1 hUsucc hpack α hxj]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hae_meas_lim : AEStronglyMeasurable (iteratedPointwiseLimit c r a α)
      (volume.restrict (Ω : Set E)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hlip_mem m).memLp.aestronglyMeasurable) hae_lim
  have hfatou_tail : ∀ k₀ : ℕ,
      ∫⁻ x in (Ω : Set E),
          ‖iteratedApprox c r a α k₀ x - iteratedPointwiseLimit c r a α x‖ₑ ^ p.toReal ≤
        (ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)) ^ p.toReal := by
    intro k₀
    have hae_eq_liminf :
        (fun x ↦ ‖iteratedApprox c r a α k₀ x - iteratedPointwiseLimit c r a α x‖ₑ ^ p.toReal) =ᵐ[
          volume.restrict (Ω : Set E)]
          fun x ↦ liminf (fun m ↦
            ‖iteratedApprox c r a α k₀ x - iteratedApprox c r a α m x‖ₑ ^ p.toReal) atTop := by
      filter_upwards [hae_lim] with x hx
      have ht : Tendsto (fun m ↦
          ‖iteratedApprox c r a α k₀ x - iteratedApprox c r a α m x‖ₑ ^ p.toReal) atTop
          (𝓝 (‖iteratedApprox c r a α k₀ x - iteratedPointwiseLimit c r a α x‖ₑ ^ p.toReal)) :=
        ((ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto).comp
          ((tendsto_const_nhds.sub hx).eNorm)
      exact ht.liminf_eq.symm
    have hmeas_seq : ∀ m : ℕ, Measurable (fun x ↦
        ‖iteratedApprox c r a α k₀ x - iteratedApprox c r a α m x‖ₑ ^ p.toReal) := fun m ↦ by
      have hcont_sub : Continuous (fun x ↦
          ‖iteratedApprox c r a α k₀ x - iteratedApprox c r a α m x‖ₑ) :=
        ((lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα k₀).choose_spec.continuous.sub
          (lipschitzWith_iteratedApprox ha ha1 hUsucc hpack hα m).choose_spec.continuous).eNorm
      exact ((ENNReal.continuous_rpow_const (y := p.toReal)).comp hcont_sub).measurable
    have hle_const : ∀ᶠ m in atTop,
        ∫⁻ x in (Ω : Set E),
            ‖iteratedApprox c r a α k₀ x - iteratedApprox c r a α m x‖ₑ ^ p.toReal ≤
          (ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)) ^ p.toReal := by
      filter_upwards [eventually_ge_atTop k₀] with m hm
      have hmeas_d : AEStronglyMeasurable
          (fun x ↦ iteratedApprox c r a α m x - iteratedApprox c r a α k₀ x)
          (volume.restrict (Ω : Set E)) :=
        ((hlip_mem m).memLp.sub (hlip_mem k₀).memLp).aestronglyMeasurable
      have hnorm_symm :
          ∫⁻ x in (Ω : Set E),
              ‖iteratedApprox c r a α k₀ x - iteratedApprox c r a α m x‖ₑ ^ p.toReal =
            (eLpNorm (fun x ↦ iteratedApprox c r a α m x - iteratedApprox c r a α k₀ x) p
              (volume.restrict (Ω : Set E))) ^ p.toReal := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas_d,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
        refine lintegral_congr fun x ↦ ?_
        rw [eNorm_sub_rev]
      rw [hnorm_symm]
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      calc eLpNorm (fun x ↦ iteratedApprox c r a α m x - iteratedApprox c r a α k₀ x) p
              (volume.restrict (Ω : Set E))
          ≤ ∑ i ∈ Finset.Ico k₀ m, ENNReal.ofReal (b i) := hrange_eLp hm
        _ = ENNReal.ofReal (∑ i ∈ Finset.Ico k₀ m, b i) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hb_nn i).symm
        _ ≤ ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hle_tsum : ∑ i ∈ Finset.range m, b i ≤ ∑' i : ℕ, b i :=
              hb_sum.sum_le_tsum (Finset.range m) (fun i _ ↦ hb_nn i)
            rw [Finset.sum_Ico_eq_sub _ hm]
            linarith
    calc ∫⁻ x in (Ω : Set E),
            ‖iteratedApprox c r a α k₀ x - iteratedPointwiseLimit c r a α x‖ₑ ^ p.toReal
        = ∫⁻ x in (Ω : Set E), liminf (fun m ↦
            ‖iteratedApprox c r a α k₀ x - iteratedApprox c r a α m x‖ₑ ^ p.toReal) atTop :=
          lintegral_congr_ae hae_eq_liminf
      _ ≤ liminf (fun m ↦ ∫⁻ x in (Ω : Set E),
            ‖iteratedApprox c r a α k₀ x - iteratedApprox c r a α m x‖ₑ ^ p.toReal) atTop :=
          lintegral_liminf_le hmeas_seq
      _ ≤ (ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)) ^ p.toReal :=
          liminf_le_of_le (by isBoundedDefault) fun b₁ hb₁ ↦ by
            obtain ⟨m, hm⟩ := (hb₁.and hle_const).exists
            exact hm.1.trans hm.2
  have hmemLp_lim : MemLp (iteratedPointwiseLimit c r a α) p (volume.restrict (Ω : Set E)) := by
    have hdiff0 : MemLp (fun x ↦ iteratedApprox c r a α 0 x - iteratedPointwiseLimit c r a α x) p
        (volume.restrict (Ω : Set E)) := by
      have hmeas0 : AEStronglyMeasurable
          (fun x ↦ iteratedApprox c r a α 0 x - iteratedPointwiseLimit c r a α x)
          (volume.restrict (Ω : Set E)) :=
        ((hlip_mem 0).memLp.aestronglyMeasurable).sub hae_meas_lim
      exact memLp_iff.2 <| by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas0]
        exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le)
          (lt_of_le_of_lt (hfatou_tail 0)
            (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_lt_top.ne)).ne
    have heq_sub : iteratedPointwiseLimit c r a α =
        iteratedApprox c r a α 0 -
          (fun x ↦ iteratedApprox c r a α 0 x - iteratedPointwiseLimit c r a α x) := by
      ext x; simp
    rw [heq_sub]
    exact (hlip_mem 0).memLp.sub hdiff0
  have hf_lim : Tendsto (fun k₀ ↦ ∫⁻ x in (Ω : Set E),
      ‖iteratedApprox c r a α k₀ x - iteratedPointwiseLimit c r a α x‖ₑ ^ p.toReal)
      atTop (𝓝 0) := by
    have ht : Tendsto (fun k₀ : ℕ ↦
        (ENNReal.ofReal ((∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)) ^ p.toReal)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun k₀ : ℕ ↦ (∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)
          atTop (𝓝 0) := by
        have hlim : Tendsto (fun k₀ : ℕ ↦ (∑' i : ℕ, b i) - ∑ i ∈ Finset.range k₀, b i)
            atTop (𝓝 ((∑' i : ℕ, b i) - ∑' i : ℕ, b i)) :=
          tendsto_const_nhds.sub hb_sum.hasSum.tendsto_sum_nat
        rw [sub_self] at hlim
        exact hlim
      have hc :=
        ((ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt (x := 0)).tendsto
      rw [ENNReal.zero_rpow_of_pos hp_pos] at hc
      exact hc.comp (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsub)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le)
      hfatou_tail
  obtain ⟨hmemLp_deriv, hG_lim⟩ := memLp_iteratedDerivField_and_tendsto_weakFDeriv hn hΩfin ha ha1
    hU0 hUsucc hpack hα hp1 hptop hcrit
  exact Sobolev.memW1p_of_tendsto_lintegral hp1 hptop hlip_mem hmemLp_lim hmemLp_deriv hf_lim hG_lim

/-- **Weak `K`-quasiregularity from `iteratedDerivField`** (`arXiv:2605.01535`, lines 441–442):
any `W^{1, 1}_loc(Ω; E)` mapping whose weak derivative equals `iteratedDerivField c r a α`
almost everywhere on `Ω` (with `1 < α` and `max 1 (α - 1) / min 1 (α - 1) ≤ K`) is weakly
`K`-quasiregular on `Ω`. -/
theorem isWeaklyQuasiregular_of_weakFDeriv_ae_eq_iteratedDerivField (hn : 1 ≤ finrank ℝ E)
    {Ω : Opens E} (hΩfin : volume (Ω : Set E) ≠ ⊤) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {U : ℕ → Set E} {c : ℕ → ℕ → E} {r : ℕ → ℕ → ℝ}
    (hU0 : U 0 = (Ω : Set E))
    (hUsucc : ∀ k, U (k + 1) = ⋃ j, ball (c k j) (a * r k j))
    (hpack : ∀ k, IsExactBallPacking (U k) (c k) (r k))
    {K α : ℝ} (hK : 1 ≤ K) (hα : 1 < α)
    (hK_dil : max 1 (α - 1) / min 1 (α - 1) ≤ K)
    {f : E → E} (hfW : MemW1pLoc volume Ω 1 f)
    (hfD : weakFDeriv Ω f =ᵐ[volume.restrict (Ω : Set E)] iteratedDerivField c r a α) :
    IsWeaklyQuasiregular K Ω f := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnull_ann : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      x ∈ ⋃ k, ⋃ j, (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
    rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet]
    have hset : {x | ¬ x ∈ ⋃ k, ⋃ j,
        (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j))} ∩ (Ω : Set E) =
        (Ω : Set E) \ ⋃ k, ⋃ j,
          (ball (c k j) (r k j) \ closedBall (c k j) (a * r k j)) := by
      ext x; simp [and_comm]
    rw [hset]
    exact volume_diff_iUnion_iteratedPacking_annuli_eq_zero hΩfin ha ha1 hU0 hUsucc hpack
  rw [isWeaklyQuasiregular_iff]
  refine ⟨hK, hfW, Or.inr ?_, ?_⟩
  · filter_upwards [hfD, hnull_ann] with x hfd hx
    rcases mem_iUnion.1 hx with ⟨k, hxk⟩
    rcases mem_iUnion.1 hxk with ⟨j, hxj⟩
    have hx_ne : x ≠ c k j := by
      intro hceq
      have hnot := hxj.2
      rw [mem_closedBall, dist_eq_norm, hceq, sub_self, norm_zero, not_le] at hnot
      linarith [mul_pos ha ((hpack k).radius_pos j)]
    rw [hfd, iteratedDerivField_eq_radialInversionDeriv_of_mem_annulus ha1 hUsucc hpack α hxj,
      det_radialInversionDeriv hn (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α hx_ne]
    have h1 : 0 ≤ α - 1 := by linarith
    have h2 : 0 ≤ (a ^ (-(k : ℝ) * α) * (r k j / ‖x - c k j‖) ^ α) ^ finrank ℝ E :=
      pow_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _)
        (Real.rpow_nonneg (div_nonneg ((hpack k).radius_pos j).le (norm_nonneg _)) _)) _
    nlinarith
  · filter_upwards [hfD, hnull_ann] with x hfd hx ξ hξ η hη
    rcases mem_iUnion.1 hx with ⟨k, hxk⟩
    rcases mem_iUnion.1 hxk with ⟨j, hxj⟩
    have hx_ne : x ≠ c k j := by
      intro hceq
      have hnot := hxj.2
      rw [mem_closedBall, dist_eq_norm, hceq, sub_self, norm_zero, not_le] at hnot
      linarith [mul_pos ha ((hpack k).radius_pos j)]
    rw [hfd, iteratedDerivField_eq_radialInversionDeriv_of_mem_annulus ha1 hUsucc hpack α hxj]
    calc ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x ξ‖
        ≤ (max 1 (α - 1) / min 1 (α - 1)) *
            ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x η‖ :=
          radialInversionDeriv_sphere_bound ((hpack k).radius_pos j)
            (Real.rpow_nonneg ha.le _) hα hx_ne hξ hη
      _ ≤ K * ‖radialInversionDeriv (c k j) (r k j) (a ^ (-(k : ℝ) * α)) α x η‖ :=
          mul_le_mul_of_nonneg_right hK_dil (norm_nonneg _)

end IteratedSobolevAnalysis

end Papers.arxiv_2605_01535
