module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum, II", arXiv:2610.19545, https://arxiv.org/abs/2610.19545. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19545.NormalizedOrbit

import Papers.arxiv_2610_19545.LimitWeights
import Papers.arxiv_2610_19545.AngleSelection
import Mathlib.Analysis.Complex.Circle

/-!
# Finite-to-Infinite Column Convergence and Monotone Sufficiency (`arXiv:2610.19545v1`, Section 4)

Formalization of the finite-to-infinite analysis-column convergence and the sufficiency
construction for nondecreasing prescribed radii `0 < r_0 ≤ r_1 ≤ ... < 1` tending to `1` from
James Tian, *Normalized Orbit Frames and Essential Spectrum, II* (`arXiv:2610.19545v1`,
`orbit2.tex`):

1. Strong `ℓ²(ℕ, ℂ)` norm convergence from coordinatewise convergence together with eventual unit
   norm (`tendsto_lp_two_of_tendsto_coord_of_norm_eq_one`), proved under standard Lean axioms via
   weak convergence against finitely supported coordinate truncations and the Hilbert-space norm
   identity.
2. Uniform-`Q(ε)` normalized orbit frame construction for nondecreasing radii `0 < r_j < 1`
   tending to `1` with divergent defect series `∑ (1 - r_j²) = ∞`
   (`exists_normalizedOrbit_frame_of_monotone`), proved under standard Lean axioms together with
   the Bownik–Londner Riesz selector megatheorem `InnerProductSpace.bownikLondner_selector`.

## Main declarations

* `Papers.arxiv_2610_19545.tendsto_lp_two_of_tendsto_coord_of_norm_eq_one`: coordinatewise
  convergence of eventually unit-norm vectors in `ℓ²(ℕ, ℂ)` to a unit-norm limit implies strong
  `ℓ²(ℕ, ℂ)` convergence.
* `Papers.arxiv_2610_19545.exists_normalizedOrbit_frame_of_monotone`: uniform-`Q(ε)` normalized
  orbit frame construction for nondecreasing radii `0 < r_j < 1` tending to `1` with divergent
  defect series `∑ (1 - r_j²) = ∞`.

## Source correspondence

* `orbit2.tex`, lines 890–910: unit norm of the
  limiting analysis columns and strong `ℓ²` convergence from coordinatewise convergence plus norm
  one (`tendsto_lp_two_of_tendsto_coord_of_norm_eq_one`).
* `orbit2.tex`, lines 837–945: sufficiency `(2) → (1)` for nondecreasing radii by passing finite
  Riesz
  inequalities on normalized columns along a compact-product subsequence and extending from
  finitely supported vectors to `ℓ²(ℕ, ℂ)` (`exists_normalizedOrbit_frame_of_monotone`).

## Formalization Notes

None.
-/

public section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace ENNReal lp

namespace Papers.arxiv_2610_19545

/-! ### Strong `ℓ²(ℕ, ℂ)` convergence from coordinatewise convergence and unit norms -/

section NormConvergence

private lemma tendsto_finset_sum_atTop {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℕ → E) (L : ι → E)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have hhead := hf i (Finset.mem_insert_self i s)
    have htail := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using hhead.add htail

private lemma lp_finset_sum_apply {ι : Type*} (s : Finset ι)
    (v : ι → lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (∑ i ∈ s, v i) n = ∑ i ∈ s, v i n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, lp.coeFn_add, Pi.add_apply, ih]

private lemma lp_two_summable_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)

private lemma lp_two_tsum_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∑' n : ℕ, ‖x n‖ ^ 2 = ‖x‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
  rw [h2] at hn
  simpa [Real.rpow_two] using hn.symm

private lemma memℓp_two_of_summable_norm_sq {f : ℕ → ℂ}
    (hf : Summable (fun n : ℕ ↦ ‖f n‖ ^ 2)) :
    Memℓp f 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  simpa [h2, Real.rpow_two] using hf

private lemma tendsto_sum_range_single_lp_two (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, lp.single 2 n (v n)) atTop (𝓝 v) :=
  (lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) v).tendsto_sum_nat

private lemma inner_sum_range_single_right (x v : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) :
    ⟪x, ∑ n ∈ Finset.range N, lp.single 2 n (v n)⟫_ℂ =
      ∑ n ∈ Finset.range N, v n * star (x n) := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun n _hn ↦ ?_
  have hleft : ⟪lp.single 2 n (v n), x⟫_ℂ = star (v n) * x n := by
    rw [lp.inner_single_left]
    simp [RCLike.inner_apply, mul_comm]
  have hright : ⟪x, lp.single 2 n (v n)⟫_ℂ = star ⟪lp.single 2 n (v n), x⟫_ℂ :=
    (inner_conj_symm x (lp.single 2 n (v n))).symm
  rw [hright, hleft, star_mul', star_star, mul_comm]

private lemma tendsto_inner_of_tendsto_coord_of_norm_eq_one
    {u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2} {w : lp (fun _ : ℕ ↦ ℂ) 2}
    (hu_norm : ∀ᶠ m in atTop, ‖u m‖ = 1) (hw_norm : ‖w‖ = 1)
    (hcoord : ∀ n : ℕ, Tendsto (fun m ↦ u m n) atTop (𝓝 (w n)))
    (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun m ↦ ⟪u m, v⟫_ℂ) atTop (𝓝 ⟪w, v⟫_ℂ) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_sum_range_single_lp_two v) (δ / 4) (by positivity)
  let vN : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ n ∈ Finset.range N, lp.single 2 n (v n)
  have hvN_dist : ‖v - vN‖ < δ / 4 := by
    simpa [dist_eq_norm, norm_sub_rev, vN] using hN N le_rfl
  have hfin_tendsto : Tendsto (fun m ↦ ⟪u m, vN⟫_ℂ) atTop (𝓝 ⟪w, vN⟫_ℂ) := by
    simp_rw [vN, inner_sum_range_single_right]
    refine tendsto_finset_sum_atTop (Finset.range N)
      (fun n m ↦ v n * star (u m n)) (fun n ↦ v n * star (w n)) fun n _hn ↦ ?_
    exact tendsto_const_nhds.mul (continuous_star.continuousAt.tendsto.comp (hcoord n))
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hfin_tendsto (δ / 2) (by positivity)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hu_norm
  refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
  have hm₁ : M₁ ≤ m := (le_max_left M₁ M₂).trans hm
  have hm₂ : M₂ ≤ m := (le_max_right M₁ M₂).trans hm
  have hmid : ‖⟪u m, vN⟫_ℂ - ⟪w, vN⟫_ℂ‖ < δ / 2 := by
    simpa [dist_eq_norm] using hM₁ m hm₁
  have htail₁ : ‖⟪u m, v - vN⟫_ℂ‖ ≤ δ / 4 := by
    calc ‖⟪u m, v - vN⟫_ℂ‖
        ≤ ‖u m‖ * ‖v - vN‖ := norm_inner_le_norm (u m) (v - vN)
      _ = ‖v - vN‖ := by rw [hM₂ m hm₂, one_mul]
      _ ≤ δ / 4 := hvN_dist.le
  have htail₂ : ‖⟪w, vN - v⟫_ℂ‖ ≤ δ / 4 := by
    calc ‖⟪w, vN - v⟫_ℂ‖
        ≤ ‖w‖ * ‖vN - v‖ := norm_inner_le_norm w (vN - v)
      _ = ‖v - vN‖ := by rw [hw_norm, one_mul, norm_sub_rev]
      _ ≤ δ / 4 := hvN_dist.le
  have hsplit : ⟪u m, v⟫_ℂ - ⟪w, v⟫_ℂ =
      ⟪u m, v - vN⟫_ℂ + (⟪u m, vN⟫_ℂ - ⟪w, vN⟫_ℂ) + ⟪w, vN - v⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [dist_eq_norm, hsplit]
  have htri₁ := norm_add_le (⟪u m, v - vN⟫_ℂ + (⟪u m, vN⟫_ℂ - ⟪w, vN⟫_ℂ)) ⟪w, vN - v⟫_ℂ
  have htri₂ := norm_add_le ⟪u m, v - vN⟫_ℂ (⟪u m, vN⟫_ℂ - ⟪w, vN⟫_ℂ)
  linarith

/-- If a sequence `u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2` eventually has unit `ℓ²` norm and converges
coordinatewise to a unit-norm vector `w : lp (fun _ : ℕ ↦ ℂ) 2`, then `u` converges to `w` in
`ℓ²(ℕ, ℂ)` norm. -/
theorem tendsto_lp_two_of_tendsto_coord_of_norm_eq_one
    {u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2} {w : lp (fun _ : ℕ ↦ ℂ) 2}
    (hu_norm : ∀ᶠ m in atTop, ‖u m‖ = 1) (hw_norm : ‖w‖ = 1)
    (hcoord : ∀ n : ℕ, Tendsto (fun m ↦ u m n) atTop (𝓝 (w n))) :
    Tendsto u atTop (𝓝 w) := by
  have hinner := tendsto_inner_of_tendsto_coord_of_norm_eq_one hu_norm hw_norm hcoord w
  have hww : RCLike.re ⟪w, w⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [hw_norm]
  have hre : Tendsto (fun m ↦ RCLike.re ⟪u m, w⟫_ℂ) atTop (𝓝 1) := by
    rw [← hww]
    exact RCLike.continuous_re.continuousAt.tendsto.comp hinner
  have hsq_eq : ∀ᶠ m in atTop, ‖u m - w‖ ^ 2 = (2 : ℝ) - 2 * RCLike.re ⟪u m, w⟫_ℂ := by
    filter_upwards [hu_norm] with m hum
    rw [norm_sub_sq (𝕜 := ℂ), hum, hw_norm]
    ring
  have hsq_zero : Tendsto (fun m ↦ ‖u m - w‖ ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun m ↦ (2 : ℝ) - 2 * RCLike.re ⟪u m, w⟫_ℂ) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (hre.const_mul 2)
    exact hrhs.congr' (EventuallyEq.symm hsq_eq)
  have hnorm_zero : Tendsto (fun m ↦ ‖u m - w‖) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun m ↦ ?_
    exact Real.sqrt_sq (norm_nonneg (u m - w))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero

end NormConvergence

/-! ### Sufficiency construction for nondecreasing prescribed radii -/

section MonotoneSufficiency

private noncomputable def finiteMoment {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k n : ℕ) : ℝ :=
  ∑ i : Fin (k + 1), finiteScalingWeights hQ hr_pos hr_mono k i ^ 2 * r i.1 ^ (2 * n)

private lemma finiteMoment_pos {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k n : ℕ) :
    0 < finiteMoment hQ hr_pos hr_mono k n := by
  refine Finset.sum_pos (fun i _hi ↦ ?_) ⟨⟨0, Nat.succ_pos k⟩, Finset.mem_univ _⟩
  exact mul_pos (sq_pos_of_pos (finiteScalingWeights_pos hQ hr_pos hr_mono k i))
    (pow_pos (hr_pos i.1) (2 * n))

private noncomputable def finiteArray {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k : ℕ)
    (j : Fin (k + 1)) (n : Fin (Q * (k + 1))) : ℝ :=
  finiteScalingWeights hQ hr_pos hr_mono k j * r j.1 ^ n.1 /
    Real.sqrt (finiteMoment hQ hr_pos hr_mono k n.1)

private lemma finiteArray_sq {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k : ℕ)
    (j : Fin (k + 1)) (n : Fin (Q * (k + 1))) :
    finiteArray hQ hr_pos hr_mono k j n ^ 2 =
      (finiteScalingWeights hQ hr_pos hr_mono k j ^ 2 * r j.1 ^ (2 * n.1)) /
        finiteMoment hQ hr_pos hr_mono k n.1 := by
  dsimp [finiteArray]
  rw [div_pow, Real.sq_sqrt (finiteMoment_pos hQ hr_pos hr_mono k n.1).le, mul_pow,
    ← pow_mul, mul_comm n.1 2]

private lemma finiteArray_row_sum {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k : ℕ)
    (n : Fin (Q * (k + 1))) :
    ∑ j : Fin (k + 1), finiteArray hQ hr_pos hr_mono k j n ^ 2 = 1 := by
  simp_rw [finiteArray_sq hQ hr_pos hr_mono k _ n, ← Finset.sum_div]
  exact div_self (finiteMoment_pos hQ hr_pos hr_mono k n.1).ne'

private lemma finiteArray_col_sum {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (k : ℕ)
    (j : Fin (k + 1)) :
    ∑ n : Fin (Q * (k + 1)), finiteArray hQ hr_pos hr_mono k j n ^ 2 = (Q : ℝ) := by
  simp_rw [finiteArray_sq hQ hr_pos hr_mono k j]
  rw [Fin.sum_univ_eq_sum_range
    (fun n ↦ (finiteScalingWeights hQ hr_pos hr_mono k j ^ 2 * r j.1 ^ (2 * n)) /
      finiteMoment hQ hr_pos hr_mono k n) (Q * (k + 1))]
  exact finiteScalingWeights_col_sum hQ hr_pos hr_mono k j

private noncomputable def extendFiniteCircle
    (θFin : ∀ k : ℕ, Fin (k + 1) → ℝ) (k j : ℕ) : Circle :=
  if hj : j < k + 1 then Circle.exp (θFin k ⟨j, hj⟩) else 1

private lemma coe_extendFiniteCircle_of_lt
    (θFin : ∀ k : ℕ, Fin (k + 1) → ℝ) {k j : ℕ} (hj : j < k + 1) (n : ℕ) :
    ((extendFiniteCircle θFin k j : ℂ) ^ n) =
      Complex.exp ((n : ℂ) * (θFin k ⟨j, hj⟩ : ℂ) * Complex.I) := by
  have heq : extendFiniteCircle θFin k j = Circle.exp (θFin k ⟨j, hj⟩) := by
    dsimp [extendFiniteCircle]
    split_ifs
    rfl
  rw [heq, Circle.coe_exp, ← Complex.exp_nat_mul]
  ring_nf

private noncomputable def finiteColumn {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r)
    (θFin : ∀ k : ℕ, Fin (k + 1) → ℝ) (k j : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n : ℕ ↦
    if hj : j < k + 1 then
      if hn : n < Q * (k + 1) then
        (((finiteArray hQ hr_pos hr_mono k ⟨j, hj⟩ ⟨n, hn⟩ / Real.sqrt (Q : ℝ) : ℝ) : ℂ) *
          star ((extendFiniteCircle θFin k j : ℂ) ^ n))
      else 0
    else 0,
  memℓp_two_of_summable_norm_sq <|
    summable_of_ne_finset_zero (s := Finset.range (Q * (k + 1))) fun n hn ↦ by
      have hn' : ¬ n < Q * (k + 1) := Finset.mem_range.not.mp hn
      by_cases hj : j < k + 1 <;> simp [hj, hn']⟩

private lemma finiteColumn_apply_of_lt {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r)
    (θFin : ∀ k : ℕ, Fin (k + 1) → ℝ) {k j n : ℕ}
    (hj : j < k + 1) (hn : n < Q * (k + 1)) :
    finiteColumn hQ hr_pos hr_mono θFin k j n =
      (((finiteArray hQ hr_pos hr_mono k ⟨j, hj⟩ ⟨n, hn⟩ / Real.sqrt (Q : ℝ) : ℝ) : ℂ) *
        star ((extendFiniteCircle θFin k j : ℂ) ^ n)) := by
  change (if h₁ : j < k + 1 then if h₂ : n < Q * (k + 1) then _ else 0 else 0) = _
  split_ifs
  rfl

private lemma finiteColumn_apply_of_not_lt_row {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r)
    (θFin : ∀ k : ℕ, Fin (k + 1) → ℝ) (k j : ℕ) {n : ℕ} (hn : ¬ n < Q * (k + 1)) :
    finiteColumn hQ hr_pos hr_mono θFin k j n = 0 := by
  change (if h₁ : j < k + 1 then if h₂ : n < Q * (k + 1) then _ else 0 else 0) = 0
  split_ifs <;> rfl

private lemma norm_finiteColumn_eq_one {Q : ℕ} (hQ : 0 < Q) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r)
    (θFin : ∀ k : ℕ, Fin (k + 1) → ℝ) {k j : ℕ} (hj : j < k + 1) :
    ‖finiteColumn hQ hr_pos hr_mono θFin k j‖ = 1 := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hsq : ‖finiteColumn hQ hr_pos hr_mono θFin k j‖ ^ 2 = 1 := by
    rw [← lp_two_tsum_norm_sq,
      tsum_eq_sum (s := Finset.range (Q * (k + 1))) fun n hn ↦ by
        rw [finiteColumn_apply_of_not_lt_row hQ hr_pos hr_mono θFin k j
          (Finset.mem_range.not.mp hn), norm_zero, zero_pow two_ne_zero]]
    rw [← Fin.sum_univ_eq_sum_range]
    have hterm : ∀ n : Fin (Q * (k + 1)),
        ‖(finiteColumn hQ hr_pos hr_mono θFin k j : ℕ → ℂ) n.1‖ ^ 2 =
          finiteArray hQ hr_pos hr_mono k ⟨j, hj⟩ n ^ 2 / (Q : ℝ) := by
      intro n
      rw [finiteColumn_apply_of_lt hQ hr_pos hr_mono θFin hj n.2, norm_mul, norm_star,
        norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, div_pow, Real.sq_sqrt hQ_pos.le]
    simp_rw [hterm, ← Finset.sum_div, finiteArray_col_sum hQ hr_pos hr_mono k ⟨j, hj⟩,
      div_self hQ_pos.ne']
  nlinarith [norm_nonneg (finiteColumn hQ hr_pos hr_mono θFin k j)]

private lemma finiteColumn_riesz_bounds {Q : ℕ} (hQ : 0 < Q) {ε : ℝ}
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r)
    (θFin : ∀ k : ℕ, Fin (k + 1) → ℝ) (k : ℕ)
    (hθ : ∀ h : EuclideanSpace ℂ (Fin (k + 1)),
      (Q : ℝ) * (1 - ε) * ‖h‖ ^ 2 ≤
        ∑ n : Fin (Q * (k + 1)),
          ‖⟪finiteModulatedOrbit (finiteArray hQ hr_pos hr_mono k) (θFin k) n, h⟫_ℂ‖ ^ 2 ∧
      ∑ n : Fin (Q * (k + 1)),
          ‖⟪finiteModulatedOrbit (finiteArray hQ hr_pos hr_mono k) (θFin k) n, h⟫_ℂ‖ ^ 2 ≤
        (Q : ℝ) * (1 + ε) * ‖h‖ ^ 2)
    {s : Finset ℕ} (hs : ∀ j ∈ s, j < k + 1) (c : ℕ → ℂ) :
    (1 - ε) * (∑ j ∈ s, ‖c j‖ ^ 2) ≤
      ‖∑ j ∈ s, c j • finiteColumn hQ hr_pos hr_mono θFin k j‖ ^ 2 ∧
    ‖∑ j ∈ s, c j • finiteColumn hQ hr_pos hr_mono θFin k j‖ ^ 2 ≤
      (1 + ε) * (∑ j ∈ s, ‖c j‖ ^ 2) := by
  classical
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hsum_fin : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M),
      (∑ j : Fin (k + 1), if j.1 ∈ s then f j.1 else 0) = ∑ m ∈ s, f m := by
    intro M _inst f
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij Fin.val (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun i _hi j _hj hij ↦ Fin.ext hij)
      (fun m hm ↦ ⟨⟨m, hs m hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩)
      (fun _j _hj ↦ rfl)
  let h : EuclideanSpace ℂ (Fin (k + 1)) :=
    WithLp.toLp 2 fun j : Fin (k + 1) ↦ if j.1 ∈ s then c j.1 else 0
  have hh_sq : ‖h‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← hsum_fin (fun m ↦ ‖c m‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    simp only [h]
    by_cases hjs : j.1 ∈ s <;> simp [hjs]
  let vec : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ j ∈ s, c j • finiteColumn hQ hr_pos hr_mono θFin k j
  have hvec_apply : ∀ n : ℕ,
      vec n = ∑ j ∈ s, c j * finiteColumn hQ hr_pos hr_mono θFin k j n := by
    intro n
    dsimp [vec]
    rw [lp_finset_sum_apply]
    exact Finset.sum_congr rfl fun j _hj ↦ rfl
  have hvec_zero : ∀ n : ℕ, ¬ n < Q * (k + 1) → vec n = 0 := by
    intro n hn
    rw [hvec_apply]
    refine Finset.sum_eq_zero fun j _hj ↦ ?_
    rw [finiteColumn_apply_of_not_lt_row hQ hr_pos hr_mono θFin k j hn, mul_zero]
  have hvec_lt : ∀ n : Fin (Q * (k + 1)),
      ‖vec n.1‖ ^ 2 =
        ‖⟪finiteModulatedOrbit (finiteArray hQ hr_pos hr_mono k) (θFin k) n, h⟫_ℂ‖ ^ 2 /
          (Q : ℝ) := by
    intro n
    have hcoord :
        vec n.1 =
          (((Real.sqrt (Q : ℝ))⁻¹ : ℝ) : ℂ) *
            ⟪finiteModulatedOrbit (finiteArray hQ hr_pos hr_mono k) (θFin k) n, h⟫_ℂ := by
      rw [hvec_apply, ← hsum_fin (fun m ↦ c m * finiteColumn hQ hr_pos hr_mono θFin k m n.1),
        PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _hj ↦ ?_
      simp only [h]
      by_cases hjs : j.1 ∈ s
      · simp only [hjs, ↓reduceIte, RCLike.inner_apply, finiteModulatedOrbit_apply]
        rw [finiteColumn_apply_of_lt hQ hr_pos hr_mono θFin j.2 n.2,
          coe_extendFiniteCircle_of_lt θFin j.2 n.1, map_mul, Complex.conj_ofReal,
          starRingEnd_apply, div_eq_mul_inv]
        push_cast
        ring
      · simp [hjs]
    rw [hcoord, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt hQ_pos.le, inv_mul_eq_div]
  have hvec_norm :
      ‖vec‖ ^ 2 =
        (∑ n : Fin (Q * (k + 1)),
          ‖⟪finiteModulatedOrbit (finiteArray hQ hr_pos hr_mono k) (θFin k) n, h⟫_ℂ‖ ^ 2) /
          (Q : ℝ) := by
    rw [← lp_two_tsum_norm_sq,
      tsum_eq_sum (s := Finset.range (Q * (k + 1))) fun n hn ↦ by
        rw [hvec_zero n (Finset.mem_range.not.mp hn), norm_zero, zero_pow two_ne_zero]]
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hvec_lt, ← Finset.sum_div]
  obtain ⟨hlow, hhigh⟩ := hθ h
  rw [hh_sq] at hlow hhigh
  rw [show ‖∑ j ∈ s, c j • finiteColumn hQ hr_pos hr_mono θFin k j‖ ^ 2 = ‖vec‖ ^ 2 from rfl,
    hvec_norm]
  exact ⟨(le_div_iff₀' hQ_pos).mpr (by linarith), (div_le_iff₀' hQ_pos).mpr (by linarith)⟩

private lemma diagonalCLM_apply_single_one (d : lp (fun _ : ℕ ↦ ℂ) ⊤) (j : ℕ) :
    lp.diagonalCLM (p := 2) d (lp.single 2 j 1) = d j • lp.single 2 j 1 := by
  ext i
  rw [lp.diagonalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- For every `ε ∈ (0, 1)`, there exists a positive integer `Q` depending only on `ε` such that
for every nondecreasing sequence `r : ℕ → ℝ` in `(0, 1)` converging to `1` with divergent defect
series `¬ Summable (fun j ↦ 1 - r j ^ 2)`, there exist a normal operator `T` on `ℓ²(ℕ, ℂ)`,
eigenvalues `lam : ℕ → ℂ` with `‖lam j‖ = r j` and
`T (lp.single 2 j 1) = lam j • lp.single 2 j 1`, and a unit vector `g` with non-vanishing
iterates `(T ^ n) g ≠ 0` such that `normalizedOrbit T g` is a Hilbert frame with bounds
`Q * (1 - ε)` and `Q * (1 + ε)`. -/
theorem exists_normalizedOrbit_frame_of_monotone {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ {r : ℕ → ℝ}, (∀ j, 0 < r j) → (∀ j, r j < 1) → Monotone r →
        Tendsto r atTop (𝓝 1) → ¬ Summable (fun j ↦ 1 - r j ^ 2) →
        ∃ (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
          (lam : ℕ → ℂ) (g : lp (fun _ : ℕ ↦ ℂ) 2),
          (∀ j, ‖lam j‖ = r j) ∧ IsStarNormal T ∧
          (∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1) ∧
          ‖g‖ = 1 ∧ (∀ n : ℕ, (T ^ n) g ≠ 0) ∧
          IsHilbertFrame ℂ (normalizedOrbit T g)
            ((Q : ℝ) * (1 - ε)) ((Q : ℝ) * (1 + ε)) := by
  obtain ⟨Q, hQ, hprop⟩ := prop_4_1 hε₀ hε₁
  refine ⟨Q, hQ, fun {r} hr_pos hr_lt hr_mono hr_lim hr_div ↦ ?_⟩
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let gFin := finiteScalingWeights hQ hr_pos hr_mono
  have hθ_ex : ∀ k : ℕ, ∃ θ : Fin (k + 1) → ℝ,
      ∀ h : EuclideanSpace ℂ (Fin (k + 1)),
        (Q : ℝ) * (1 - ε) * ‖h‖ ^ 2 ≤
          ∑ n : Fin (Q * (k + 1)),
            ‖⟪finiteModulatedOrbit (finiteArray hQ hr_pos hr_mono k) θ n, h⟫_ℂ‖ ^ 2 ∧
        ∑ n : Fin (Q * (k + 1)),
            ‖⟪finiteModulatedOrbit (finiteArray hQ hr_pos hr_mono k) θ n, h⟫_ℂ‖ ^ 2 ≤
          (Q : ℝ) * (1 + ε) * ‖h‖ ^ 2 :=
    fun k ↦ hprop (k + 1) (finiteArray hQ hr_pos hr_mono k)
      (finiteArray_row_sum hQ hr_pos hr_mono k)
      (finiteArray_col_sum hQ hr_pos hr_mono k)
  choose θFin hθFin using hθ_ex
  let seq : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) × (ℕ → Circle) := fun k ↦
    (fun j ↦ ⟨extendFiniteWeights gFin k j,
        extendFiniteWeights_mem_Icc (finiteScalingWeights_pos hQ hr_pos hr_mono)
          (finiteScalingWeights_sum_sq hQ hr_pos hr_mono) k j⟩,
      fun j ↦ extendFiniteCircle θFin k j)
  obtain ⟨⟨gBox, z⟩, φ, hφ, hseq_lim⟩ := CompactSpace.tendsto_subseq seq
  let g : ℕ → ℝ := fun j ↦ (gBox j : ℝ)
  have hg_lim : ∀ j : ℕ,
      Tendsto (fun m ↦ extendFiniteWeights gFin (φ m) j) atTop (𝓝 (g j)) := fun j ↦
    continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp
        hseq_lim))
  have hz_lim : ∀ j : ℕ,
      Tendsto (fun m ↦ (extendFiniteCircle θFin (φ m) j : ℂ)) atTop (𝓝 (z j : ℂ)) := fun j ↦
    continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
        hseq_lim))
  obtain ⟨hg_pos, hg_summ, hg_sum1, hm_summ, hm_pos, hm_lim, hcol_summ, hcol_eq⟩ :=
    exists_limitWeights_of_subseq hQ hr_pos hr_lt hr_mono hr_lim hr_div hφ hg_lim
  let mLim : ℕ → ℝ := fun n ↦ ∑' j : ℕ, g j ^ 2 * r j ^ (2 * n)
  let uLim : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun j ↦
    ⟨fun n : ℕ ↦
      (((g j * r j ^ n / Real.sqrt ((Q : ℝ) * mLim n) : ℝ) : ℂ) * star ((z j : ℂ) ^ n)),
    memℓp_two_of_summable_norm_sq <| by
      have hterm : (fun n : ℕ ↦
          ‖(((g j * r j ^ n / Real.sqrt ((Q : ℝ) * mLim n) : ℝ) : ℂ) *
            star ((z j : ℂ) ^ n))‖ ^ 2) =
          fun n : ℕ ↦ ((Q : ℝ))⁻¹ * ((g j ^ 2 * r j ^ (2 * n)) / mLim n) := by
        ext n
        rw [norm_mul, norm_star, norm_pow, Circle.norm_coe, one_pow, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt (mul_pos hQ_pos (hm_pos n)).le, mul_pow, ← pow_mul, mul_comm n 2]
        ring
      rw [hterm]
      exact (hcol_summ j).mul_left ((Q : ℝ))⁻¹⟩
  have huLim_norm : ∀ j : ℕ, ‖uLim j‖ = 1 := by
    intro j
    have hsq : ‖uLim j‖ ^ 2 = 1 := by
      rw [← lp_two_tsum_norm_sq]
      have hterm : (fun n : ℕ ↦ ‖(uLim j : ℕ → ℂ) n‖ ^ 2) =
          fun n : ℕ ↦ ((Q : ℝ))⁻¹ * ((g j ^ 2 * r j ^ (2 * n)) / mLim n) := by
        ext n
        simp only [uLim]
        rw [norm_mul, norm_star, norm_pow, Circle.norm_coe, one_pow, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt (mul_pos hQ_pos (hm_pos n)).le, mul_pow, ← pow_mul, mul_comm n 2]
        ring
      rw [hterm, tsum_mul_left, hcol_eq j, inv_mul_cancel₀ hQ_pos.ne']
    nlinarith [norm_nonneg (uLim j)]
  have hu_tendsto : ∀ j : ℕ,
      Tendsto (fun m ↦ finiteColumn hQ hr_pos hr_mono θFin (φ m) j) atTop (𝓝 (uLim j)) := by
    intro j
    refine tendsto_lp_two_of_tendsto_coord_of_norm_eq_one ?_ (huLim_norm j) fun n ↦ ?_
    · filter_upwards [eventually_ge_atTop j] with m hm
      have hjm : j < φ m + 1 := Nat.lt_succ_of_le (hm.trans (hφ.id_le m))
      exact norm_finiteColumn_eq_one hQ hr_pos hr_mono θFin hjm
    · have hreal : Tendsto
          (fun m ↦ extendFiniteWeights gFin (φ m) j * r j ^ n /
            Real.sqrt ((Q : ℝ) * finiteMoment hQ hr_pos hr_mono (φ m) n))
          atTop (𝓝 (g j * r j ^ n / Real.sqrt ((Q : ℝ) * mLim n))) :=
        ((hg_lim j).mul_const (r j ^ n)).div
          (Real.continuous_sqrt.continuousAt.tendsto.comp ((hm_lim n).const_mul (Q : ℝ)))
          (Real.sqrt_pos.mpr (mul_pos hQ_pos (hm_pos n))).ne'
      have hphase : Tendsto (fun m ↦ star ((extendFiniteCircle θFin (φ m) j : ℂ) ^ n)) atTop
          (𝓝 (star ((z j : ℂ) ^ n))) :=
        continuous_star.continuousAt.tendsto.comp ((hz_lim j).pow n)
      refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).mul hphase).congr' ?_
      filter_upwards [eventually_ge_atTop (max j n)] with m hm
      have hjm : j < φ m + 1 :=
        Nat.lt_succ_of_le (((le_max_left j n).trans hm).trans (hφ.id_le m))
      have hnm : n < Q * (φ m + 1) := by
        have hn1 : n < φ m + 1 :=
          Nat.lt_succ_of_le (((le_max_right j n).trans hm).trans (hφ.id_le m))
        calc n < 1 * (φ m + 1) := by rw [one_mul]; exact hn1
          _ ≤ Q * (φ m + 1) := Nat.mul_le_mul_right (φ m + 1) hQ
      dsimp only [Function.comp_apply]
      rw [finiteColumn_apply_of_lt hQ hr_pos hr_mono θFin hjm hnm]
      dsimp only [finiteArray]
      rw [extendFiniteWeights_of_lt (gFin := gFin) hjm, div_div,
        ← Real.sqrt_mul (finiteMoment_pos hQ hr_pos hr_mono (φ m) n).le,
        mul_comm (finiteMoment hQ hr_pos hr_mono (φ m) n) (Q : ℝ)]
  have hriesz_uLim : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      (1 - ε) * (∑ j ∈ s, ‖c j‖ ^ 2) ≤ ‖∑ j ∈ s, c j • uLim j‖ ^ 2 ∧
      ‖∑ j ∈ s, c j • uLim j‖ ^ 2 ≤ (1 + ε) * (∑ j ∈ s, ‖c j‖ ^ 2) := by
    intro s c
    have hv := tendsto_finset_sum_atTop s
      (fun j m ↦ c j • finiteColumn hQ hr_pos hr_mono θFin (φ m) j) (fun j ↦ c j • uLim j)
      fun j _hj ↦ (hu_tendsto j).const_smul (c j)
    have hsum_tend := (continuous_norm.continuousAt.tendsto.comp hv).pow 2
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ j ∈ s, j < K₀ + 1 :=
      ⟨s.sup id, fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
    have hev : ∀ᶠ m in atTop,
        (1 - ε) * (∑ j ∈ s, ‖c j‖ ^ 2) ≤
          ‖∑ j ∈ s, c j • finiteColumn hQ hr_pos hr_mono θFin (φ m) j‖ ^ 2 ∧
        ‖∑ j ∈ s, c j • finiteColumn hQ hr_pos hr_mono θFin (φ m) j‖ ^ 2 ≤
          (1 + ε) * (∑ j ∈ s, ‖c j‖ ^ 2) := by
      filter_upwards [eventually_ge_atTop K₀] with m hm
      refine finiteColumn_riesz_bounds hQ hr_pos hr_mono θFin (φ m) (hθFin (φ m))
        (fun j hj ↦ ?_) c
      exact (hK₀ j hj).trans_le (Nat.add_le_add_right (hm.trans (hφ.id_le m)) 1)
    exact ⟨ge_of_tendsto hsum_tend (hev.mono fun _m hm ↦ hm.1),
      le_of_tendsto hsum_tend (hev.mono fun _m hm ↦ hm.2)⟩
  let lam : ℕ → ℂ := fun j ↦ (r j : ℂ) * (z j : ℂ)
  have hlam_norm : ∀ j : ℕ, ‖lam j‖ = r j := fun j ↦ by
    simp only [lam, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos j),
      Circle.norm_coe, mul_one]
  let d : lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨lam, memℓp_infty ⟨1, by
    rintro y ⟨j, rfl⟩
    change ‖lam j‖ ≤ 1
    rw [hlam_norm j]
    exact (hr_lt j).le⟩⟩
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.diagonalCLM (p := 2) d
  have hT_single : ∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1 :=
    diagonalCLM_apply_single_one d
  let gVec : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun j : ℕ ↦ (g j : ℂ),
    memℓp_two_of_summable_norm_sq <| by
      refine hg_summ.congr fun j ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]⟩
  have hgVec_norm : ‖gVec‖ = 1 := by
    have hsq : ‖gVec‖ ^ 2 = 1 := by
      rw [← lp_two_tsum_norm_sq, ← hg_sum1]
      refine tsum_congr fun j ↦ ?_
      change ‖(g j : ℂ)‖ ^ 2 = g j ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg gVec]
  have hiter_norm_sq : ∀ n : ℕ, ‖(T ^ n) gVec‖ ^ 2 = mLim n := by
    intro n
    rw [← lp_two_tsum_norm_sq]
    refine tsum_congr fun j ↦ ?_
    dsimp [T]
    rw [diagonalCLM_pow_apply, norm_mul, norm_pow]
    change (‖lam j‖ ^ n * ‖(g j : ℂ)‖) ^ 2 = g j ^ 2 * r j ^ (2 * n)
    rw [hlam_norm j, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul,
      mul_comm n 2, mul_comm]
  have hiter_norm : ∀ n : ℕ, ‖(T ^ n) gVec‖ = Real.sqrt (mLim n) := fun n ↦ by
    rw [← hiter_norm_sq n, Real.sqrt_sq (norm_nonneg ((T ^ n) gVec))]
  have hiter_ne : ∀ n : ℕ, (T ^ n) gVec ≠ 0 := fun n ↦ by
    rw [← norm_ne_zero_iff, hiter_norm n]
    exact (Real.sqrt_pos.mpr (hm_pos n)).ne'
  have horbit_star : ∀ j n : ℕ,
      star (normalizedOrbit T gVec n j) =
        ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) * uLim j n := by
    intro j n
    rw [normalizedOrbit_apply, hiter_norm n]
    change star ((((Real.sqrt (mLim n))⁻¹ : ℝ) : ℂ) * (((T ^ n) gVec) j)) =
      ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) * uLim j n
    dsimp [T, uLim]
    rw [diagonalCLM_pow_apply]
    change star ((((Real.sqrt (mLim n))⁻¹ : ℝ) : ℂ) * (lam j ^ n * (g j : ℂ))) = _
    simp only [lam, mul_pow, star_mul', RCLike.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_pow, Real.sqrt_mul hQ_pos.le]
    have hsqrt_ne : ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hQ_pos).ne'
    push_cast
    field_simp [hsqrt_ne]
  have hframe : IsHilbertFrame ℂ (normalizedOrbit T gVec)
      ((Q : ℝ) * (1 - ε)) ((Q : ℝ) * (1 + ε)) := by
    rw [isHilbertFrame_iff]
    refine ⟨mul_pos hQ_pos (sub_pos.mpr hε₁),
      mul_le_mul_of_nonneg_left (by linarith) hQ_pos.le, fun h ↦ ?_⟩
    let U : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun N ↦ ∑ j ∈ Finset.range N, h j • uLim j
    have hU_cauchy : CauchySeq U := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      have h1e : 0 < 1 + ε := by linarith
      have hs_cauchy : CauchySeq (fun N : ℕ ↦ ∑ j ∈ Finset.range N, ‖h j‖ ^ 2) :=
        (lp_two_summable_norm_sq h).hasSum.tendsto_sum_nat.cauchySeq
      obtain ⟨N₀, hN₀⟩ :=
        Metric.cauchySeq_iff.mp hs_cauchy (δ ^ 2 / (1 + ε)) (div_pos (sq_pos_of_pos hδ) h1e)
      refine ⟨N₀, fun M hM N hN ↦ ?_⟩
      have hbound : ∀ {A B : ℕ}, N₀ ≤ A → A ≤ B → dist (U B) (U A) < δ := by
        intro A B hA hAB
        have hsub : U B - U A = ∑ j ∈ Finset.Ico A B, h j • uLim j := by
          dsimp [U]
          rw [← Finset.sum_range_add_sum_Ico _ hAB, add_sub_cancel_left]
        have hup := (hriesz_uLim (Finset.Ico A B) (fun j ↦ h j)).2
        have hsum_sub :
            ∑ j ∈ Finset.Ico A B, ‖h j‖ ^ 2 =
              (∑ j ∈ Finset.range B, ‖h j‖ ^ 2) - ∑ j ∈ Finset.range A, ‖h j‖ ^ 2 := by
          rw [← Finset.sum_range_add_sum_Ico _ hAB, add_sub_cancel_left]
        have hdist_s := hN₀ B (hA.trans hAB) A hA
        rw [Real.dist_eq, ← hsum_sub,
          abs_of_nonneg (Finset.sum_nonneg fun j _hj ↦ sq_nonneg ‖h j‖)] at hdist_s
        have hsq_lt : ‖U B - U A‖ ^ 2 < δ ^ 2 := by
          rw [hsub]
          calc ‖∑ j ∈ Finset.Ico A B, h j • uLim j‖ ^ 2
              ≤ (1 + ε) * (∑ j ∈ Finset.Ico A B, ‖h j‖ ^ 2) := hup
            _ < (1 + ε) * (δ ^ 2 / (1 + ε)) := mul_lt_mul_of_pos_left hdist_s h1e
            _ = δ ^ 2 := mul_div_cancel₀ (δ ^ 2) h1e.ne'
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (U B - U A)]
      rcases le_total M N with hMN | hNM
      · rw [dist_comm]
        exact hbound hM hMN
      · exact hbound hN hNM
    obtain ⟨Uh, hUh⟩ := cauchySeq_tendsto_of_complete hU_cauchy
    have hinner_eq : ∀ n : ℕ,
        ⟪normalizedOrbit T gVec n, h⟫_ℂ = ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) * Uh n := by
      intro n
      have htrunc_inner :
          Tendsto
            (fun N : ℕ ↦
              ⟪normalizedOrbit T gVec n, ∑ j ∈ Finset.range N, lp.single 2 j (h j)⟫_ℂ)
            atTop
            (𝓝 ⟪normalizedOrbit T gVec n, h⟫_ℂ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp
          (tendsto_sum_range_single_lp_two h)
      have hU_coord : Tendsto (fun N : ℕ ↦ U N n) atTop (𝓝 (Uh n)) := by
        rw [Metric.tendsto_atTop] at hUh ⊢
        intro δ hδ
        obtain ⟨N₀, hN₀⟩ := hUh δ hδ
        refine ⟨N₀, fun N hN ↦ lt_of_le_of_lt ?_ (hN₀ N hN)⟩
        simpa [dist_eq_norm] using
          lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (U N - Uh) n
      have hrhs_tend :
          Tendsto (fun N : ℕ ↦ ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) * U N n) atTop
            (𝓝 (((Real.sqrt (Q : ℝ) : ℝ) : ℂ) * Uh n)) :=
        hU_coord.const_mul (((Real.sqrt (Q : ℝ) : ℝ) : ℂ))
      have heq_N : ∀ N : ℕ,
          ⟪normalizedOrbit T gVec n, ∑ j ∈ Finset.range N, lp.single 2 j (h j)⟫_ℂ =
            ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) * U N n := by
        intro N
        rw [inner_sum_range_single_right]
        have hU_apply : U N n = ∑ j ∈ Finset.range N, h j * uLim j n := by
          dsimp [U]
          rw [lp_finset_sum_apply]
          exact Finset.sum_congr rfl fun j _hj ↦ rfl
        rw [hU_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _hj ↦ ?_
        rw [horbit_star j n]
        ring
      exact tendsto_nhds_unique htrunc_inner (hrhs_tend.congr fun N ↦ (heq_N N).symm)
    have hterm_sq : (fun n : ℕ ↦ ‖⟪normalizedOrbit T gVec n, h⟫_ℂ‖ ^ 2) =
        fun n : ℕ ↦ (Q : ℝ) * ‖Uh n‖ ^ 2 := by
      ext n
      rw [hinner_eq n, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt hQ_pos.le]
    have hsumm : Summable (fun n : ℕ ↦ ‖⟪normalizedOrbit T gVec n, h⟫_ℂ‖ ^ 2) := by
      rw [hterm_sq]
      exact (lp_two_summable_norm_sq Uh).mul_left (Q : ℝ)
    have htsum : (∑' n : ℕ, ‖⟪normalizedOrbit T gVec n, h⟫_ℂ‖ ^ 2) = (Q : ℝ) * ‖Uh‖ ^ 2 := by
      rw [hterm_sq, tsum_mul_left, lp_two_tsum_norm_sq Uh]
    have hUh_norm_tend : Tendsto (fun N : ℕ ↦ ‖U N‖ ^ 2) atTop (𝓝 (‖Uh‖ ^ 2)) :=
      (continuous_norm.continuousAt.tendsto.comp hUh).pow 2
    have hh_sum_tend :
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, ‖h j‖ ^ 2) atTop (𝓝 (‖h‖ ^ 2)) := by
      rw [← lp_two_tsum_norm_sq h]
      exact (lp_two_summable_norm_sq h).hasSum.tendsto_sum_nat
    have hUh_low : (1 - ε) * ‖h‖ ^ 2 ≤ ‖Uh‖ ^ 2 :=
      le_of_tendsto_of_tendsto (hh_sum_tend.const_mul (1 - ε)) hUh_norm_tend
        (Eventually.of_forall fun N ↦ (hriesz_uLim (Finset.range N) (fun j ↦ h j)).1)
    have hUh_high : ‖Uh‖ ^ 2 ≤ (1 + ε) * ‖h‖ ^ 2 :=
      le_of_tendsto_of_tendsto hUh_norm_tend (hh_sum_tend.const_mul (1 + ε))
        (Eventually.of_forall fun N ↦ (hriesz_uLim (Finset.range N) (fun j ↦ h j)).2)
    rw [htsum]
    exact ⟨hsumm,
      by nlinarith [mul_le_mul_of_nonneg_left hUh_low hQ_pos.le],
      by nlinarith [mul_le_mul_of_nonneg_left hUh_high hQ_pos.le]⟩
  exact ⟨T, lam, gVec, hlam_norm, isStarNormal_diagonalCLM d, hT_single, hgVec_norm, hiter_ne,
    hframe⟩

end MonotoneSufficiency

end Papers.arxiv_2610_19545
