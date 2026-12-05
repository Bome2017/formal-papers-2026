module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debraj Banerjee, Santanu Mahapatra, Kunal N. Chaudhury,
"Local-Minima-Preserving Continuous Relaxation of Ising Problems",
arXiv:2606.30333 (v1), https://arxiv.org/abs/2606.30333.
Original paper copyright (c) 2026 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.Qubo.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Hypercube Optimality, Spin Sign Projection, and Admissible Attractors

Continuous hypercube geometry and first-order optimality criteria on `EuclideanSpace ℝ (Fin n)`
(in `namespace Papers.arxiv_2606_30333`):

1. The scaled hypercube `Papers.arxiv_2606_30333.scaledCube`, its vertex set
   `Papers.arxiv_2606_30333.scaledSpinCube`, and the coordinatewise sign projection
   `Papers.arxiv_2606_30333.signVec`.
2. First-order necessary (`Papers.arxiv_2606_30333.mul_fderiv_single_nonpos_of_isLocalMinOn`)
   and sufficient (`Papers.arxiv_2606_30333.isStrictLocalMinOn_of_mul_fderiv_single_neg`)
   optimality conditions at hypercube vertices.
3. The admissibility predicate `Papers.arxiv_2606_30333.IsAdmissibleAttractor` for
   twice-differentiable scalar attractor functions and the odd-derivative helper for even
   functions.

## Main declarations

- `Papers.arxiv_2606_30333.scaledCube`, `Papers.arxiv_2606_30333.scaledSpinCube`,
  `Papers.arxiv_2606_30333.signVec`, `Papers.arxiv_2606_30333.isIsingSpinVec_signVec`,
  `Papers.arxiv_2606_30333.signVec_toLp_smul_of_pos`,
  `Papers.arxiv_2606_30333.toLp_smul_signVec_of_mem_scaledSpinCube`,
  `Papers.arxiv_2606_30333.mem_scaledSpinCube_iff_exists_isIsingSpinVec`.
- `Papers.arxiv_2606_30333.mul_fderiv_single_nonpos_of_isLocalMinOn`,
  `Papers.arxiv_2606_30333.isStrictLocalMinOn_of_mul_fderiv_single_neg`,
  `Papers.arxiv_2606_30333.isLocalMinOn_of_mul_fderiv_single_neg`.
- `Papers.arxiv_2606_30333.IsAdmissibleAttractor`,
  `Papers.arxiv_2606_30333.IsAdmissibleAttractor.mono_margin`,
  `Papers.arxiv_2606_30333.deriv_neg_eq_neg_deriv`.

## Source correspondence

- Section 2 (`\bbH_n`, `\lambda \bbH_n`, `\lambda \bbQ_n`, `\sign`): `scaledCube`,
  `scaledSpinCube`, `signVec`.
- `\label{lemma:local_opt_cube}`: `mul_fderiv_single_nonpos_of_isLocalMinOn`,
  `isStrictLocalMinOn_of_mul_fderiv_single_neg`, `isLocalMinOn_of_mul_fderiv_single_neg`.
- `\label{def:admissible_attractor}`: `IsAdmissibleAttractor`, `deriv_neg_eq_neg_deriv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_30333

/-! ### Scaled hypercube, corners, and sign mapping -/

section HypercubeAndSign

/-- The scaled continuous hypercube `[-r, r]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def scaledCube (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (-r) r}

/-- Definitional formula for `scaledCube`. -/
theorem scaledCube_def (n : ℕ) (r : ℝ) :
    scaledCube n r = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (-r) r} := rfl

@[simp, grind =]
theorem mem_scaledCube_iff {n : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ scaledCube n r ↔ ∀ i, x i ∈ Set.Icc (-r) r := Iff.rfl

/-- `scaledCube n r` is convex. -/
theorem convex_scaledCube (n : ℕ) (r : ℝ) : Convex ℝ (scaledCube n r) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlo : a * (-r) + b * (-r) = -r := by rw [← add_mul, hab, one_mul]
  have hhi : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩

/-- `scaledCube n r` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_scaledCube (n : ℕ) (r : ℝ) : IsClosed (scaledCube n r) := by
  have heq : scaledCube n r =
      ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | x i ∈ Set.Icc (-r) r} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- The scaled hypercube corner set `{-r, r}^n` in `EuclideanSpace ℝ (Fin n)`. -/
def scaledSpinCube (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i = r ∨ x i = -r}

/-- Definitional formula for `scaledSpinCube`. -/
theorem scaledSpinCube_def (n : ℕ) (r : ℝ) :
    scaledSpinCube n r = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i = r ∨ x i = -r} := rfl

@[simp, grind =]
theorem mem_scaledSpinCube_iff {n : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ scaledSpinCube n r ↔ ∀ i, x i = r ∨ x i = -r := Iff.rfl

/-- For `0 ≤ r`, every corner in `scaledSpinCube n r` lies in `scaledCube n r`. -/
theorem scaledSpinCube_subset_scaledCube {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    scaledSpinCube n r ⊆ scaledCube n r := fun _ hx i ↦ by
  rcases hx i with h1 | hm1
  · rw [h1]; exact ⟨by linarith, le_rfl⟩
  · rw [hm1]; exact ⟨le_rfl, by linarith⟩

/-- Scaling any Ising spin vector `s` by `r` produces a point in `scaledSpinCube n r`. -/
theorem toLp_smul_mem_scaledSpinCube {n : ℕ} (r : ℝ) {s : Fin n → ℝ}
    (hs : Optimization.Qubo.IsIsingSpinVec s) :
    WithLp.toLp 2 (r • s) ∈ scaledSpinCube n r := fun i ↦ by
  rcases hs i with h1 | hm1
  · left; simp [h1]
  · right; simp [hm1]

/-- Elementwise sign map sending nonnegative coordinates to `1` and negative coordinates to `-1`. -/
noncomputable def signVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ := by
  classical exact fun i ↦ if 0 ≤ x i then 1 else -1

/-- Definitional formula for `signVec`. -/
theorem signVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    signVec x = by classical exact fun i ↦ if 0 ≤ x i then 1 else -1 := rfl

@[simp, grind =]
theorem signVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    signVec x i = by classical exact if 0 ≤ x i then 1 else -1 := rfl

/-- `signVec x` is always an Ising spin vector. -/
theorem isIsingSpinVec_signVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.Qubo.IsIsingSpinVec (signVec x) := fun i ↦ by
  classical
  rw [signVec_apply]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- For `0 < r`, `signVec` inverts scaling `s ↦ WithLp.toLp 2 (r • s)` on `{-1, 1}^n`. -/
theorem signVec_toLp_smul_of_pos {n : ℕ} {r : ℝ} (hr : 0 < r) {s : Fin n → ℝ}
    (hs : Optimization.Qubo.IsIsingSpinVec s) :
    signVec (WithLp.toLp 2 (r • s)) = s := by
  classical
  ext i
  rw [signVec_apply]
  rcases hs i with h1 | hm1
  · simp [h1, hr.le]
  · simp [hm1, not_le.mpr hr]

/-- For `0 < r`, scaling `signVec x` by `r` recovers any corner `x ∈ scaledSpinCube n r`. -/
theorem toLp_smul_signVec_of_mem_scaledSpinCube {n : ℕ} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ scaledSpinCube n r) :
    WithLp.toLp 2 (r • signVec x) = x := by
  classical
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, signVec_apply]
  rcases hx i with h1 | hm1
  · rw [h1]; split_ifs with h <;> [exact mul_one r; exact absurd hr.le h]
  · rw [hm1]
    split_ifs with h
    · exact absurd h (not_le.mpr (neg_lt_zero.mpr hr))
    · exact mul_neg_one r

/-- For `0 < r`, `x ∈ scaledSpinCube n r` iff `x = WithLp.toLp 2 (r • s)` for an Ising spin vector
`s`. -/
theorem mem_scaledSpinCube_iff_exists_isIsingSpinVec {n : ℕ} {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ scaledSpinCube n r ↔
      ∃ s : Fin n → ℝ, Optimization.Qubo.IsIsingSpinVec s ∧ x = WithLp.toLp 2 (r • s) := by
  constructor
  · intro hx
    exact ⟨signVec x, isIsingSpinVec_signVec x,
      (toLp_smul_signVec_of_mem_scaledSpinCube hr hx).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact toLp_smul_mem_scaledSpinCube r hs

end HypercubeAndSign

/-! ### First-order optimality conditions at hypercube corners -/

section HypercubeCornerOptimality

private lemma deriv_nonneg_of_isLocalMinOn_Ici {φ : ℝ → ℝ} {dφ : ℝ}
    (hmin : IsLocalMinOn φ (Set.Ici (0 : ℝ)) 0) (hderiv : HasDerivAt φ dφ 0) : 0 ≤ dφ := by
  by_contra hneg
  push Not at hneg
  have hslope : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 dφ) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  have hIci_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ) :=
    nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ht.le
  have hlt_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < φ 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with t ht ht_gt
    have ht_pos : 0 < t := ht_gt
    rw [slope_def_field, sub_zero, div_lt_iff₀ ht_pos] at ht
    linarith [ht, mul_neg_of_neg_of_pos hneg ht_pos]
  have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 ≤ φ t := hIci_le hmin
  obtain ⟨t, ht_lt, ht_le⟩ := (hlt_ev.and hle_ev).exists
  linarith

/-- **Necessary condition at a hypercube vertex**: if `x ∈ {-r, r}^n` (`0 < r`) is a local
minimizer of a differentiable function `g` over `[-r, r]^n`, then `x i * ∂_i g(x) ≤ 0` for all
`i`. -/
theorem mul_fderiv_single_nonpos_of_isLocalMinOn {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ scaledSpinCube n r) (hg : DifferentiableAt ℝ g x)
    (hmin : IsLocalMinOn g (scaledCube n r) x) (i : Fin n) :
    x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) ≤ 0 := by
  let d : EuclideanSpace ℝ (Fin n) := -(x i / r) • EuclideanSpace.single i (1 : ℝ)
  let φ : ℝ → ℝ := fun t ↦ g (x + t • d)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hφ_deriv : HasDerivAt φ (fderiv ℝ g x d) 0 := by
    have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hg.hasFDerivAt
    exact hg'.comp_hasDerivAt 0 hline
  have hfeas : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ), x + t • d ∈ scaledCube n r := by
    have hIio : Set.Iio (2 * r) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hIio, self_mem_nhdsWithin] with t ht2 ht0
    intro j
    change x j + t * (-(x i / r) * Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) j) ∈
      Set.Icc (-r) r
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, mul_one]
      have ht_le : t ≤ 2 * r := ht2.le
      have ht_nonneg : 0 ≤ t := ht0
      have hcoef : (1 - t / r) ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor
        · have : t / r ≤ 2 := (div_le_iff₀ hr).mpr (by linarith)
          linarith
        · have : 0 ≤ t / r := div_nonneg ht_nonneg hr.le
          linarith
      have heq : x j + t * -(x j / r) = (1 - t / r) * x j := by
        field_simp [hr.ne']
        ring
      rw [heq]
      rcases hx j with hj_pos | hj_neg
      · rw [hj_pos]
        exact ⟨by nlinarith [hcoef.1, hcoef.2], by nlinarith [hcoef.1, hcoef.2]⟩
      · rw [hj_neg]
        exact ⟨by nlinarith [hcoef.1, hcoef.2], by nlinarith [hcoef.1, hcoef.2]⟩
    · simp only [Pi.single_eq_of_ne hj, mul_zero, add_zero]
      exact scaledSpinCube_subset_scaledCube hr.le hx j
  have hcont_line : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[Set.Ici (0 : ℝ)] (0 : ℝ))
      (𝓝[scaledCube n r] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hfeas⟩
    have hc : ContinuousAt (fun t : ℝ ↦ x + t • d) 0 := (by fun_prop : Continuous _).continuousAt
    have h0 : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa only [ContinuousAt, zero_smul, add_zero] using hc
    exact h0.mono_left nhdsWithin_le_nhds
  have hφ_min : IsLocalMinOn φ (Set.Ici (0 : ℝ)) 0 := by
    change ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ), φ 0 ≤ φ t
    simpa [φ] using hcont_line.eventually hmin
  have hnn : 0 ≤ fderiv ℝ g x d := deriv_nonneg_of_isLocalMinOn_Ici hφ_min hφ_deriv
  have hd_val : fderiv ℝ g x d = -(x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) / r) := by
    simp only [d, map_smul, smul_eq_mul]
    ring
  rw [hd_val] at hnn
  have hdiv_nonpos : x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) / r ≤ 0 := by linarith
  rcases div_nonpos_iff.mp hdiv_nonpos with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd h2 (not_le.mpr hr)
  · exact h1

private lemma sum_ofLp_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  ext j
  simp [Pi.single_apply]

private lemma norm_le_sum_abs_euclid {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v i| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsq : ∑ i : Fin n, (v i) ^ 2 = ∑ i : Fin n, |v i| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs (v i)).symm
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)

/-- **Sufficient condition at a hypercube vertex**: if `x ∈ {-r, r}^n` (`0 < r`), `g` is
differentiable at `x`, and `x i * ∂_i g(x) < 0` for every `i`, then `x` is a strict local
minimizer of `g` over `[-r, r]^n`. -/
theorem isStrictLocalMinOn_of_mul_fderiv_single_neg {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ scaledSpinCube n r) (hg : DifferentiableAt ℝ g x)
    (hneg : ∀ i : Fin n, x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) < 0) :
    Optimization.IsStrictLocalMinOn g (scaledCube n r) x := by
  refine ⟨scaledSpinCube_subset_scaledCube hr.le hx, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Eventually.of_forall fun y _ hyne ↦ False.elim ?_
    exact hyne (by ext i; exact Fin.elim0 i)
  · have : NeZero n := ⟨hn.ne'⟩
    let partialAbs : Fin n → ℝ := fun i ↦ |fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))|
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty partialAbs
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro i _
      have hni := hneg i
      have hne0 : fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hni; exact lt_irrefl 0 hni
      exact abs_pos.mpr hne0
    have hgrad_lb : ∀ y ∈ scaledCube n r, m * ‖y - x‖ ≤ fderiv ℝ g x (y - x) := by
      intro y hy
      have hdecomp : fderiv ℝ g x (y - x) =
          ∑ i : Fin n, (y i - x i) * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
        conv_lhs => rw [← sum_ofLp_smul_single (y - x)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [map_smul, smul_eq_mul]
      have hterm : ∀ i : Fin n,
          m * |y i - x i| ≤ (y i - x i) * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
        intro i
        have hm_le : m ≤ |fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))| :=
          Finset.inf'_le partialAbs (Finset.mem_univ i)
        have hmul_pos : m * |y i - x i| ≤
            |y i - x i| * |fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))| := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hm_le (abs_nonneg _)
        refine hmul_pos.trans_eq ?_
        rw [← abs_mul]
        rcases hx i with hxi_pos | hxi_neg
        · have hy_le : y i - x i ≤ 0 := by linarith [(hy i).2, hxi_pos]
          have hd_neg : fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) < 0 := by
            have hni := hneg i
            rw [hxi_pos] at hni
            nlinarith
          have hprod_nn : 0 ≤ (y i - x i) * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) :=
            mul_nonneg_of_nonpos_of_nonpos hy_le hd_neg.le
          exact abs_of_nonneg hprod_nn
        · have hy_ge : 0 ≤ y i - x i := by linarith [(hy i).1, hxi_neg]
          have hd_pos : 0 < fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
            have hni := hneg i
            rw [hxi_neg] at hni
            nlinarith
          have hprod_nn : 0 ≤ (y i - x i) * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) :=
            mul_nonneg hy_ge hd_pos.le
          exact abs_of_nonneg hprod_nn
      calc
        m * ‖y - x‖ ≤ m * ∑ i : Fin n, |y i - x i| := by
          refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
          simpa using norm_le_sum_abs_euclid (y - x)
        _ = ∑ i : Fin n, m * |y i - x i| := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin n, (y i - x i) * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = fderiv ℝ g x (y - x) := hdecomp.symm
    have ho : ∀ᶠ y in 𝓝 x, ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ (m / 2) * ‖y - x‖ :=
      Asymptotics.isLittleO_iff.mp hg.hasFDerivAt.isLittleO (half_pos hm_pos)
    filter_upwards [ho] with y hy hyCube hyne
    have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne)
    rw [Real.norm_eq_abs, abs_le] at hy
    have h2 := hgrad_lb y hyCube
    linarith [hy.1, h2, mul_pos (half_pos hm_pos) hnorm_pos]

/-- Local-minimizer consequence of `isStrictLocalMinOn_of_mul_fderiv_single_neg`. -/
theorem isLocalMinOn_of_mul_fderiv_single_neg {n : ℕ} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ scaledSpinCube n r) (hg : DifferentiableAt ℝ g x)
    (hneg : ∀ i : Fin n, x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) < 0) :
    IsLocalMinOn g (scaledCube n r) x :=
  (isStrictLocalMinOn_of_mul_fderiv_single_neg hr hx hg hneg).isLocalMinOn

end HypercubeCornerOptimality

/-! ### Admissible attractor functions -/

section AdmissibleAttractor

/-- Admissibility conditions for a twice-differentiable scalar attractor `f : ℝ → ℝ` with respect
to hypercube radius `r` (`λ`) and violation margin `γ`:
1. Symmetry: `f (-x) = f x` for all `x`;
2. Concavity: `f''(x) < 0` on the open interval `|x| < r`;
3. Boundary attraction: `f'(r) < 0`;
4. Robustness: `0 < f'(r) + r * γ`. -/
def IsAdmissibleAttractor (r γ : ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    (∀ x, f (-x) = f x) ∧
    (∀ x, |x| < r → deriv (deriv f) x < 0) ∧
    deriv f r < 0 ∧
    0 < deriv f r + r * γ

/-- Definitional formula for `IsAdmissibleAttractor`. -/
theorem isAdmissibleAttractor_def (r γ : ℝ) (f : ℝ → ℝ) :
    IsAdmissibleAttractor r γ f =
      (Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
        (∀ x, f (-x) = f x) ∧
        (∀ x, |x| < r → deriv (deriv f) x < 0) ∧
        deriv f r < 0 ∧
        0 < deriv f r + r * γ) := rfl

@[simp, grind =]
theorem isAdmissibleAttractor_iff (r γ : ℝ) (f : ℝ → ℝ) :
    IsAdmissibleAttractor r γ f ↔
      Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
        (∀ x, f (-x) = f x) ∧
        (∀ x, |x| < r → deriv (deriv f) x < 0) ∧
        deriv f r < 0 ∧
        0 < deriv f r + r * γ := Iff.rfl

/-- An admissible attractor is differentiable everywhere. -/
theorem IsAdmissibleAttractor.differentiable {r γ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleAttractor r γ f) : Differentiable ℝ f := hf.1

/-- An admissible attractor has a differentiable first derivative everywhere. -/
theorem IsAdmissibleAttractor.differentiable_deriv {r γ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleAttractor r γ f) : Differentiable ℝ (deriv f) := hf.2.1

/-- Symmetry of an admissible attractor. -/
theorem IsAdmissibleAttractor.even {r γ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleAttractor r γ f) (x : ℝ) : f (-x) = f x := hf.2.2.1 x

/-- Strict interior concavity of an admissible attractor on `(-r, r)`. -/
theorem IsAdmissibleAttractor.secondDeriv_neg {r γ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleAttractor r γ f) {x : ℝ} (hx : |x| < r) :
    deriv (deriv f) x < 0 := hf.2.2.2.1 x hx

/-- Boundary attraction of an admissible attractor at `r`. -/
theorem IsAdmissibleAttractor.deriv_at_radius_neg {r γ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleAttractor r γ f) : deriv f r < 0 := hf.2.2.2.2.1

/-- Robustness margin inequality of an admissible attractor. -/
theorem IsAdmissibleAttractor.robustness {r γ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleAttractor r γ f) : 0 < deriv f r + r * γ := hf.2.2.2.2.2

/-- Monotonicity of admissibility with respect to larger violation margins `γ₁ ≤ γ₂` when
`0 ≤ r`. -/
theorem IsAdmissibleAttractor.mono_margin {r γ₁ γ₂ : ℝ} (hr : 0 ≤ r) (hγ : γ₁ ≤ γ₂)
    {f : ℝ → ℝ} (hf : IsAdmissibleAttractor r γ₁ f) : IsAdmissibleAttractor r γ₂ f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, by nlinarith [hf.2.2.2.2.2]⟩

/-- The derivative of an even differentiable function is odd: `deriv f (-x) = -deriv f x`. -/
theorem deriv_neg_eq_neg_deriv {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    {x : ℝ} (hfx : DifferentiableAt ℝ f x) (hfneg : DifferentiableAt ℝ f (-x)) :
    deriv f (-x) = -deriv f x := by
  have hcomp : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x :=
    hfneg.hasDerivAt.comp x (hasDerivAt_id x).neg
  have heq : (fun y ↦ f (-y)) = f := funext heven
  rw [heq] at hcomp
  have hderiv := hcomp.unique hfx.hasDerivAt
  linarith

end AdmissibleAttractor

end Papers.arxiv_2606_30333
