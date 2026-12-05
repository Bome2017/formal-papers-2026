module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2609_28503.Kernel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Curvature, Uniform Bounds, and Reference-Lattice Identities for Periodic Riesz Kernels

This module formalizes the $C^2$ regularity and strict convexity (image-series second derivative)
of the periodic one-dimensional Riesz kernel $g_N$ on $(0, N)$, the $N$-uniform Hölder, curvature,
and local approximation estimates with an explicit constant `kernelBoundConst`, and the
reference-lattice summation and locally uniform convergence identities from Yan Ru Pei, "Uniform
displacement bounds and Gibbs limits for periodic one-dimensional Riesz gases"
(`arXiv:2609.28503v1`), under standard Lean axioms.

## Main declarations

- `contDiffOn_periodicKernel`, `deriv2_periodicKernel_eq_tsum`, `deriv2_periodicKernel_pos`:
  $C^2$ regularity of $g_N$ on $(0, N)$, the image-series curvature formula
  $g_N''(r) = a (1 - a) \sum_{\ell \in \mathbb{Z}} |r + \ell N|^{a - 2}$, and positivity
  $g_N''(r) > 0$.
- `deriv2_periodicKernel_ge_term`, `deriv2_periodicKernel_ge_circleDist`,
  `deriv2_periodicKernel_ge_circleDist_of_not_int_mul`: single-image and nearest-image curvature
  lower bounds $g_N''(r) \ge a (1 - a) d_N(r, 0)^{a - 2}$ used in the electrical network
  comparison.
- `kernelBoundConst`, `kernelBoundConst_pos`, `periodicKernel_sub_le_circleDist_rpow`,
  `periodicKernel_sub_le_abs_rpow`, `deriv2_periodicKernel_pos_of_not_int_mul`,
  `deriv2_periodicKernel_le_circleDist`, `periodicKernel_sub_zero_sub_lineKernel_le`,
  `lineKernel_sub_le_abs_rpow`, `exists_kernelBounds`: $N$-uniform Hölder, curvature, and local
  comparison bounds for $g_N$ and $g$.
- `referenceLattice_periodic_sum`, `referenceLattice_line_tendstoLocallyUniformly`,
  `referenceLattice_line_limit`: block summation over $N$ consecutive integers and locally uniform
  convergence of symmetric line-lattice sums to $g_1(x - U) - g_1(x' - U)$.

## Source correspondence

- : `contDiffOn_periodicKernel`, `deriv2_periodicKernel_eq_tsum`,
  `deriv2_periodicKernel_pos`, `deriv2_periodicKernel_ge_term`,
  `deriv2_periodicKernel_ge_circleDist`.
- , , ,
  : `kernelBoundConst`, `periodicKernel_sub_le_circleDist_rpow`,
  `periodicKernel_sub_le_abs_rpow`, `deriv2_periodicKernel_pos_of_not_int_mul`,
  `deriv2_periodicKernel_le_circleDist`, `periodicKernel_sub_zero_sub_lineKernel_le`,
  `lineKernel_sub_le_abs_rpow`, `exists_kernelBounds`.
- , , :
  `referenceLattice_periodic_sum`, `referenceLattice_line_tendstoLocallyUniformly`,
  `referenceLattice_line_limit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Private auxiliary bounds -/

private abbrev shiftNode (N m : ℕ) : ℝ := ((m + 1 : ℕ) : ℝ) * (N : ℝ)

private lemma shiftNode_pos {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : 0 < shiftNode N m := by
  dsimp [shiftNode]; positivity

private lemma shiftNode_ge {N : ℕ} (m : ℕ) : (N : ℝ) ≤ shiftNode N m := by
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  dsimp [shiftNode]; nlinarith

private lemma summable_inv_nat_add_one_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
  simpa [Function.comp_def, add_comm] using
    (Real.summable_nat_rpow_inv.mpr hp).comp_injective (add_left_injective 1)

private lemma summable_two_sub_mul {a : ℝ} (ha1 : a < 1) (c : ℝ) :
    Summable fun m : ℕ ↦ c * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ :=
  Summable.mul_left c (summable_inv_nat_add_one_rpow (by linarith : 1 < 2 - a))

private lemma rpow_sub_two_nat_mul_eq (a : ℝ) (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (shiftNode N m) ^ (a - 2) = (N : ℝ) ^ (a - 2) * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ := by
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  dsimp [shiftNode]
  rw [Real.mul_rpow hm1.le hNpos.le, ← Real.rpow_neg hm1.le,
    show -(2 - a) = a - 2 by ring, mul_comm]

private lemma hasDerivAt_rpow_add_const {a c t : ℝ} (ht : 0 < t + c) :
    HasDerivAt (fun x : ℝ ↦ (x + c) ^ a) (a * (t + c) ^ (a - 1)) t := by
  simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := a) (x := t + c)
    (Or.inl ht.ne')).comp t ((hasDerivAt_id t).add_const c)

private lemma hasDerivAt_rpow_const_sub {a c t : ℝ} (ht : 0 < c - t) :
    HasDerivAt (fun x : ℝ ↦ (c - x) ^ a) (-a * (c - t) ^ (a - 1)) t := by
  simpa [Function.comp_def, neg_mul] using (Real.hasDerivAt_rpow_const (p := a) (x := c - t)
    (Or.inl ht.ne')).comp t ((hasDerivAt_id t).const_sub c)

private lemma tsum_int_eq_zero_add_nat_pairs {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf : Summable f) :
    ∑' ℓ : ℤ, f ℓ = f 0 + ∑' m : ℕ, (f ((m + 1 : ℕ) : ℤ) + f (-((m + 1 : ℕ) : ℤ))) := by
  obtain ⟨hp, hn⟩ := summable_int_iff_summable_nat_and_neg.mp hf
  have hadd := (((summable_nat_add_iff 1).mpr hp).tsum_add
    ((summable_nat_add_iff 1).mpr hn)).symm
  rw [Summable.tsum_of_nat_of_neg hp hn, hp.tsum_eq_zero_add, hn.tsum_eq_zero_add, ← hadd]
  simp only [Nat.cast_zero, neg_zero]
  abel

private lemma integrableOn_Ioc_rpow_of_lt_zero {p R : ℝ} (hp : -1 < p) (hR : 0 < R) :
    IntegrableOn (fun u : ℝ ↦ u ^ p) (Ioc 0 R) := by
  simpa [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] using
    (intervalIntegral.intervalIntegrable_rpow' hp :
      IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 R)

/-! ### Second derivative and strict convexity -/

private noncomputable def imagePairDeriv1 (a : ℝ) (N m : ℕ) (r : ℝ) : ℝ :=
  a * (r + shiftNode N m) ^ (a - 1) - a * (shiftNode N m - r) ^ (a - 1)

private noncomputable def imagePairDeriv2 (a : ℝ) (N m : ℕ) (r : ℝ) : ℝ :=
  a * (a - 1) * (r + shiftNode N m) ^ (a - 2) + a * (a - 1) * (shiftNode N m - r) ^ (a - 2)

private noncomputable def kernelDeriv1Expr (a : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  -a * r ^ (a - 1) - imagePairDeriv1 a N 0 r - ∑' m : ℕ, imagePairDeriv1 a N (m + 1) r

private noncomputable def kernelDeriv2Expr (a : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  -a * (a - 1) * r ^ (a - 2) - imagePairDeriv2 a N 0 r - ∑' m : ℕ, imagePairDeriv2 a N (m + 1) r

private lemma hasDerivAt_imagePairTerm {a : ℝ} {N : ℕ} (m : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hrN : r < (N : ℝ)) : HasDerivAt (imagePairTerm a N m) (imagePairDeriv1 a N m r) r := by
  have hmN := shiftNode_ge (N := N) m
  have hd : HasDerivAt
      (fun y : ℝ ↦ (y + shiftNode N m) ^ a + (shiftNode N m - y) ^ a - 2 * (shiftNode N m) ^ a)
      (imagePairDeriv1 a N m r) r := by
    convert ((hasDerivAt_rpow_add_const (a := a) (by linarith : 0 < r + shiftNode N m)).add
      (hasDerivAt_rpow_const_sub (a := a) (by linarith : 0 < shiftNode N m - r))).sub_const
      (2 * (shiftNode N m) ^ a) using 1
    dsimp [imagePairDeriv1]; ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hr0, eventually_lt_nhds hrN] with x hx0 hxN
  rw [imagePairTerm_def]
  change |x + shiftNode N m| ^ a + |x - shiftNode N m| ^ a - 2 * (shiftNode N m) ^ a = _
  rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith), neg_sub]

private lemma hasDerivAt_imagePairDeriv1 {a : ℝ} {N : ℕ} (m : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hrN : r < (N : ℝ)) : HasDerivAt (imagePairDeriv1 a N m) (imagePairDeriv2 a N m r) r := by
  have hmN := shiftNode_ge (N := N) m
  convert (((hasDerivAt_rpow_add_const (a := a - 1) (by linarith : 0 < r + shiftNode N m)).const_mul
    a).sub ((hasDerivAt_rpow_const_sub (a := a - 1) (by linarith : 0 < shiftNode N m - r)).const_mul
    a)) using 1
  · ext y; simp [imagePairDeriv1]
  · dsimp [imagePairDeriv2]; rw [show a - 1 - 1 = a - 2 by ring]; ring

private lemma imagePairDeriv2_norm_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hrN : r < (N : ℝ)) :
    ‖imagePairDeriv2 a N (m + 1) r‖ ≤
      2 * a * (1 - a) * (N : ℝ) ^ (a - 2) * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ := by
  have hm_pos := shiftNode_pos hN m
  have ha_neg : a * (a - 1) ≤ 0 := by nlinarith
  have hp : ∀ s : ℝ, shiftNode N m ≤ s →
      s ^ (a - 2) ≤ (N : ℝ) ^ (a - 2) * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ := fun s hs ↦
    (Real.rpow_le_rpow_of_nonpos hm_pos hs (by linarith : a - 2 ≤ 0)).trans_eq
      (rpow_sub_two_nat_mul_eq a m hN)
  rw [Real.norm_eq_abs, abs_of_nonpos (by
    dsimp [imagePairDeriv2, shiftNode]
    have := Real.rpow_pos_of_pos (by positivity : 0 < r + ((m + 1 + 1 : ℕ) : ℝ) * (N : ℝ)) (a - 2)
    have := Real.rpow_pos_of_pos
      (by push_cast; nlinarith : 0 < ((m + 1 + 1 : ℕ) : ℝ) * (N : ℝ) - r) (a - 2)
    nlinarith)]
  dsimp [imagePairDeriv2]
  have hp1 := mul_le_mul_of_nonpos_left
    (hp (r + shiftNode N (m + 1)) (by dsimp [shiftNode]; push_cast; linarith)) ha_neg
  have hp2 := mul_le_mul_of_nonpos_left
    (hp (shiftNode N (m + 1) - r) (by dsimp [shiftNode]; push_cast; linarith)) ha_neg
  linarith

private lemma imagePairDeriv1_norm_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hrN : r < (N : ℝ)) :
    ‖imagePairDeriv1 a N (m + 1) r‖ ≤
      2 * a * (1 - a) * (N : ℝ) ^ (a - 1) * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set x₁ := shiftNode N (m + 1) - r
  set x₂ := r + shiftNode N (m + 1)
  have hx_lo : shiftNode N m ≤ x₁ := by dsimp [x₁, shiftNode]; push_cast; linarith
  have hx₁₂ : x₁ ≤ x₂ := by dsimp [x₁, x₂]; linarith
  have hm_pos := shiftNode_pos hN m
  have hmvt := (convex_Icc x₁ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ a * t ^ (a - 1)) (f' := fun t : ℝ ↦ a * (a - 1) * t ^ (a - 2))
    (C := a * (1 - a) * (shiftNode N m) ^ (a - 2))
    (fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le hm_pos (hx_lo.trans ht.1)
      convert (((hasDerivAt_id t).rpow_const (p := a - 1)
        (Or.inl ht0.ne')).const_mul a).hasDerivWithinAt using 1
      · ext x; simp
      · simp [show a - 1 - 1 = a - 2 by ring]; ring)
    (fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le hm_pos (hx_lo.trans ht.1)
      have ha_neg : a * (a - 1) ≤ 0 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg ha_neg (Real.rpow_nonneg ht0.le _))]
      have hmul := mul_le_mul_of_nonpos_left
        (Real.rpow_le_rpow_of_nonpos hm_pos (hx_lo.trans ht.1) (by linarith : a - 2 ≤ 0)) ha_neg
      ring_nf at hmul ⊢; linarith) ⟨le_rfl, hx₁₂⟩ ⟨hx₁₂, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x₂ - x₁),
    rpow_sub_two_nat_mul_eq a m hN] at hmvt
  rw [Real.norm_eq_abs, show imagePairDeriv1 a N (m + 1) r = a * x₂ ^ (a - 1) - a * x₁ ^ (a - 1)
      from rfl,
    show (N : ℝ) ^ (a - 1) = (N : ℝ) ^ (a - 2) * (N : ℝ) by
      rw [show a - 1 = (a - 2) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one] ]
  have : x₂ - x₁ ≤ 2 * (N : ℝ) := by dsimp [x₁, x₂]; linarith
  nlinarith [show 0 ≤ a * (1 - a) * ((N : ℝ) ^ (a - 2) * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹) by
    positivity]

private lemma hasDerivAt_periodicKernel_on_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ r ∈ Ioo 0 (N : ℝ), HasDerivAt (periodicKernel a N) (kernelDeriv1Expr a N r) r) ∧
    (∀ r ∈ Ioo 0 (N : ℝ), HasDerivAt (kernelDeriv1Expr a N) (kernelDeriv2Expr a N r) r) := by
  have hsum_u1 := summable_two_sub_mul ha1 (2 * a * (1 - a) * (N : ℝ) ^ (a - 1))
  have hsum_u2 := summable_two_sub_mul ha1 (2 * a * (1 - a) * (N : ℝ) ^ (a - 2))
  have hmid : (N : ℝ) / 2 ∈ Ioo 0 (N : ℝ) := ⟨by positivity, half_lt_self (by positivity)⟩
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have d0 : HasDerivAt (fun y : ℝ ↦ periodicKernel a N 0 - y ^ a - imagePairTerm a N 0 y)
        (-a * r ^ (a - 1) - imagePairDeriv1 a N 0 r) r := by
      convert ((hasDerivAt_const r (periodicKernel a N 0)).sub (Real.hasDerivAt_rpow_const
        (Or.inl hr.1.ne'))).sub (hasDerivAt_imagePairTerm 0 hr.1 hr.2) using 1
      ring
    refine (d0.sub (hasDerivAt_tsum_of_isPreconnected hsum_u1 isOpen_Ioo
      (convex_Ioo 0 (N : ℝ)).isPreconnected
      (fun m y hy ↦ hasDerivAt_imagePairTerm (m + 1) hy.1 hy.2)
      (fun m y hy ↦ imagePairDeriv1_norm_le ha0 ha1 hN m hy.1 hy.2) hmid
      ((summable_nat_add_iff 1).mpr (summable_imageSeries ha0 ha1 hN ((N : ℝ) / 2))) hr)
      ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    change periodicKernel a N x =
      (periodicKernel a N 0 - x ^ a - imagePairTerm a N 0 x) - ∑' m : ℕ, imagePairTerm a N (m + 1) x
    have h1' : periodicKernel a N x - periodicKernel a N 0 =
        -x ^ a - ∑' m : ℕ, imagePairTerm a N m x := by
      have himg := (imageKernel_eq_periodicKernel_sub_zero ha0 ha1 hN x).symm
      rwa [imageKernel_def, abs_of_pos hx.1] at himg
    rw [(summable_imageSeries ha0 ha1 hN x).tsum_eq_zero_add] at h1'
    linarith
  · have d0 : HasDerivAt (fun y : ℝ ↦ -a * y ^ (a - 1) - imagePairDeriv1 a N 0 y)
        (-a * (a - 1) * r ^ (a - 2) - imagePairDeriv2 a N 0 r) r := by
      convert ((Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).const_mul (-a)).sub
        (hasDerivAt_imagePairDeriv1 0 hr.1 hr.2) using 1
      rw [show a - 1 - 1 = a - 2 by ring]; ring
    exact d0.sub (hasDerivAt_tsum_of_isPreconnected hsum_u2 isOpen_Ioo
      (convex_Ioo 0 (N : ℝ)).isPreconnected
      (fun m y hy ↦ hasDerivAt_imagePairDeriv1 (m + 1) hy.1 hy.2)
      (fun m y hy ↦ imagePairDeriv2_norm_le ha0 ha1 hN m hy.1 hy.2) hmid
      (.of_norm_bounded hsum_u1 fun m ↦ imagePairDeriv1_norm_le ha0 ha1 hN m hmid.1 hmid.2) hr)

/-- Second-order continuous differentiability ($C^2$) of `periodicKernel a N` on $(0, N)$ for
$a \in (0, 1)$ and $N \ge 1$. -/
theorem contDiffOn_periodicKernel {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) : ContDiffOn ℝ 2 (periodicKernel a N) (Ioo 0 (N : ℝ)) := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_periodicKernel_on_Ioo ha0 ha1 hN
  have hderiv1_eq : EqOn (deriv (periodicKernel a N)) (kernelDeriv1Expr a N) (Ioo 0 (N : ℝ)) :=
    fun x hx ↦ (hd1 x hx).deriv
  have hcont_d2 : ∀ m : ℕ, ContinuousOn (imagePairDeriv2 a N m) (Ioo 0 (N : ℝ)) := fun m ↦ by
    have hmN := shiftNode_ge (N := N) m
    unfold imagePairDeriv2
    exact (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun x : ℝ ↦
        x + shiftNode N m) (Ioo 0 (N : ℝ))).rpow_const
        (by rintro x ⟨hx1, _⟩; exact Or.inl (by linarith)))).add
      (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun x : ℝ ↦
        shiftNode N m - x) (Ioo 0 (N : ℝ))).rpow_const
        (by rintro x ⟨_, hx2⟩; exact Or.inl (by linarith))))
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨DifferentiableOn.congr (fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt)
    hderiv1_eq, fun h ↦ absurd h (by simp), contDiffOn_zero.mpr
      (ContinuousOn.congr (f := kernelDeriv2Expr a N) ?_ (fun x hx ↦ by
        rw [Filter.EventuallyEq.deriv_eq (hderiv1_eq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))]
        exact (hd2 x hx).deriv))⟩
  unfold kernelDeriv2Expr
  refine ((continuousOn_const.mul
    (continuousOn_id.rpow_const (by rintro x ⟨hx1, _⟩; exact Or.inl hx1.ne'))).sub
    (hcont_d2 0)).sub (continuousOn_tsum (s := Ioo 0 (N : ℝ)) (fun m ↦ hcont_d2 (m + 1))
      (u := fun m : ℕ ↦ 2 * a * (1 - a) * (N : ℝ) ^ (a - 2) * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹)
      (summable_two_sub_mul ha1 (2 * a * (1 - a) * (N : ℝ) ^ (a - 2)))
      (by rintro m x ⟨hx1, hx2⟩; exact imagePairDeriv2_norm_le ha0 ha1 hN m hx1 hx2))

private lemma summable_int_rpow_sub_two {a : ℝ} (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr0 : 0 < r) (hrN : r < (N : ℝ)) :
    Summable fun ℓ : ℤ ↦ |r + (ℓ : ℝ) * (N : ℝ)| ^ (a - 2) := by
  rw [summable_int_iff_summable_nat_and_neg]; refine ⟨?_, ?_⟩
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun m ↦ ?_)
      (summable_two_sub_mul ha1 ((N : ℝ) ^ (a - 2)))
    rw [show r + (((m + 1 : ℕ) : ℤ) : ℝ) * (N : ℝ) = r + shiftNode N m by
      dsimp [shiftNode]; push_cast; ring, abs_of_pos (by linarith [shiftNode_pos hN m])]
    exact (Real.rpow_le_rpow_of_nonpos (shiftNode_pos hN m)
      (by linarith) (by linarith)).trans_eq (rpow_sub_two_nat_mul_eq a m hN)
  · rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun m ↦ ?_)
      (summable_two_sub_mul ha1 ((N : ℝ) ^ (a - 2)))
    have hmN := shiftNode_ge (N := N) (m + 1); simp only [Int.cast_neg, Int.cast_natCast, neg_mul]
    rw [show r + -(((m + 2 : ℕ) : ℝ) * (N : ℝ)) = -(shiftNode N (m + 1) - r) by
        dsimp [shiftNode]; push_cast; ring, abs_neg, abs_of_pos (by linarith)]
    exact (Real.rpow_le_rpow_of_nonpos (shiftNode_pos hN m)
      (by dsimp [shiftNode]; push_cast; linarith) (by linarith)).trans_eq
      (rpow_sub_two_nat_mul_eq a m hN)

private lemma tsum_int_rpow_sub_two_eq {a : ℝ} (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr0 : 0 < r) (hrN : r < (N : ℝ)) :
    ∑' ℓ : ℤ, |r + (ℓ : ℝ) * (N : ℝ)| ^ (a - 2) =
      r ^ (a - 2) + ∑' m : ℕ, (|r + shiftNode N m| ^ (a - 2) + |r - shiftNode N m| ^ (a - 2)) := by
  rw [tsum_int_eq_zero_add_nat_pairs (summable_int_rpow_sub_two ha1 hN hr0 hrN), Int.cast_zero,
    zero_mul, add_zero, abs_of_pos hr0]
  congr 1; refine tsum_congr fun m ↦ ?_; dsimp [shiftNode]; congr 3; push_cast; ring

/-- Image-series curvature formula
$g_N''(r) = a(1 - a) \sum_{\ell \in \mathbb{Z}} |r + \ell N|^{a - 2}$ for $r \in (0, N)$. -/
theorem deriv2_periodicKernel_eq_tsum {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 < r) (hrN : r < (N : ℝ)) :
    deriv (deriv (periodicKernel a N)) r =
      a * (1 - a) * ∑' ℓ : ℤ, |r + (ℓ : ℝ) * (N : ℝ)| ^ (a - 2) := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_periodicKernel_on_Ioo ha0 ha1 hN
  rw [Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hr0, hrN⟩] with x hx; exact (hd1 x hx).deriv),
    (hd2 r ⟨hr0, hrN⟩).deriv, tsum_int_rpow_sub_two_eq ha1 hN hr0 hrN]
  dsimp [kernelDeriv2Expr]
  have hpair_eq : ∀ m : ℕ, imagePairDeriv2 a N m r =
      -(a * (1 - a)) * (|r + shiftNode N m| ^ (a - 2) + |r - shiftNode N m| ^ (a - 2)) := fun m ↦ by
    have hmN := shiftNode_ge (N := N) m; dsimp [imagePairDeriv2]
    rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith), neg_sub]; ring
  have hpair := summable_int_iff_summable_nat_and_neg.mp
    (summable_int_rpow_sub_two ha1 hN hr0 hrN)
  have hpos_s : Summable fun m : ℕ ↦ |r + shiftNode N m| ^ (a - 2) := by
    simpa [shiftNode, Nat.cast_add] using (summable_nat_add_iff 1).mpr hpair.1
  have hneg_s : Summable fun m : ℕ ↦ |r - shiftNode N m| ^ (a - 2) :=
    ((summable_nat_add_iff 1).mpr hpair.2).congr fun m ↦ by
      dsimp [shiftNode]; congr 2; push_cast; ring
  have hsum_pairs : Summable fun m : ℕ ↦
      |r + shiftNode N m| ^ (a - 2) + |r - shiftNode N m| ^ (a - 2) :=
    hpos_s.add hneg_s
  rw [show ∑' m : ℕ, imagePairDeriv2 a N (m + 1) r = -(a * (1 - a)) * ∑' m : ℕ,
      (|r + shiftNode N (m + 1)| ^ (a - 2) + |r - shiftNode N (m + 1)| ^ (a - 2)) by
      simp_rw [hpair_eq, tsum_mul_left], hpair_eq 0, hsum_pairs.tsum_eq_zero_add]
  ring

/-- Strict positivity $g_N''(r) > 0$ of the second derivative on $(0, N)$. -/
theorem deriv2_periodicKernel_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 < r) (hrN : r < (N : ℝ)) :
    0 < deriv (deriv (periodicKernel a N)) r := by
  rw [deriv2_periodicKernel_eq_tsum ha0 ha1 hN hr0 hrN]
  exact mul_pos (by nlinarith) ((summable_int_rpow_sub_two ha1 hN hr0 hrN).tsum_pos
    (fun ℓ ↦ Real.rpow_nonneg (abs_nonneg _) _) (0 : ℤ)
    (by simpa [abs_of_pos hr0] using Real.rpow_pos_of_pos hr0 (a - 2)))

/-- Lower bound $a(1 - a)|r + \ell N|^{a - 2} \le g_N''(r)$ from any single image term $\ell \in
\mathbb{Z}$ for $r \in (0, N)$. -/
theorem deriv2_periodicKernel_ge_term {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 < r) (hrN : r < (N : ℝ)) (ℓ : ℤ) :
    a * (1 - a) * |r + (ℓ : ℝ) * (N : ℝ)| ^ (a - 2) ≤
      deriv (deriv (periodicKernel a N)) r := by
  rw [deriv2_periodicKernel_eq_tsum ha0 ha1 hN hr0 hrN]
  exact mul_le_mul_of_nonneg_left
    ((summable_int_rpow_sub_two ha1 hN hr0 hrN).le_tsum ℓ
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (by nlinarith)

/-- Nearest-image lower bound $a(1 - a) d_N(r, 0)^{a - 2} \le g_N''(r)$ on $(0, N)$. -/
theorem deriv2_periodicKernel_ge_circleDist {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 < r) (hrN : r < (N : ℝ)) :
    a * (1 - a) * circleDist N r 0 ^ (a - 2) ≤
      deriv (deriv (periodicKernel a N)) r := by
  rw [circleDist_zero_eq hr0.le hrN.le]
  by_cases hhalf : r ≤ (N : ℝ) / 2
  · rw [min_eq_left (by linarith)]
    simpa [abs_of_pos hr0] using deriv2_periodicKernel_ge_term ha0 ha1 hN hr0 hrN 0
  · push Not at hhalf
    rw [min_eq_right (by linarith)]
    have hterm := deriv2_periodicKernel_ge_term ha0 ha1 hN hr0 hrN (-1)
    rwa [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg,
      abs_of_nonpos (by linarith), neg_sub] at hterm

/-! ### Uniform kernel bounds -/

private lemma deriv_periodicKernel_symm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 < r) (hrN : r < (N : ℝ)) :
    deriv (periodicKernel a N) ((N : ℝ) - r) = -deriv (periodicKernel a N) r := by
  have hd_eq : deriv (periodicKernel a N) r = -deriv (periodicKernel a N) ((N : ℝ) - r) := by
    conv_lhs => rw [show periodicKernel a N = fun x : ℝ ↦ periodicKernel a N ((N : ℝ) - x) from
      funext fun x ↦ (periodicKernel_refl a N x).symm]
    simpa [Function.comp_def, mul_neg_one] using
      ((((hasDerivAt_periodicKernel_on_Ioo ha0 ha1 hN).1 ((N : ℝ) - r)
        ⟨by linarith, by linarith⟩).differentiableAt.hasDerivAt).comp r
        ((hasDerivAt_id r).const_sub (N : ℝ))).deriv
  linarith

private lemma deriv2_periodicKernel_shift (a : ℝ) (N : ℕ) (r : ℝ) (m : ℤ) :
    deriv (deriv (periodicKernel a N)) (r + (m : ℝ) * (N : ℝ)) =
      deriv (deriv (periodicKernel a N)) r := by
  rw [← deriv_comp_add_const (deriv (periodicKernel a N)) ((m : ℝ) * (N : ℝ)) r,
    show (fun x : ℝ ↦ deriv (periodicKernel a N) (x + (m : ℝ) * (N : ℝ))) =
      deriv (periodicKernel a N) from funext fun x ↦ by
        rw [← deriv_comp_add_const (periodicKernel a N) ((m : ℝ) * (N : ℝ)) x,
          show (fun y : ℝ ↦ periodicKernel a N (y + (m : ℝ) * (N : ℝ))) = periodicKernel a N from
            funext fun y ↦ periodicKernel_add_intCast a N y m] ]

private noncomputable def rieszTailSum (a : ℝ) : ℝ := ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹

private lemma rieszTailSum_nonneg {a : ℝ} : 0 ≤ rieszTailSum a :=
  tsum_nonneg (L := SummationFilter.unconditional ℕ) fun _ ↦ by positivity

private lemma unit_shift_bounds {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    0 ≤ x - (⌊x / (N : ℝ)⌋ : ℝ) * (N : ℝ) ∧ x - (⌊x / (N : ℝ)⌋ : ℝ) * (N : ℝ) < (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  exact ⟨by have := Int.floor_le (x / (N : ℝ)); rw [le_div_iff₀ hNpos] at this; linarith,
    by have := Int.lt_floor_add_one (x / (N : ℝ)); rw [div_lt_iff₀ hNpos] at this; linarith⟩

/-- Nearest-image lower bound $a(1 - a) d_N(r, 0)^{a - 2} \le g_N''(r)$ for every $r \notin N
\mathbb{Z}$. -/
theorem deriv2_periodicKernel_ge_circleDist_of_not_int_mul {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr_ne : ∀ m : ℤ, r ≠ (m : ℝ) * (N : ℝ)) :
    a * (1 - a) * circleDist N r 0 ^ (a - 2) ≤
      deriv (deriv (periodicKernel a N)) r := by
  set m₀ : ℤ := ⌊r / (N : ℝ)⌋
  set u := r - (m₀ : ℝ) * (N : ℝ)
  obtain ⟨hu_ge, hu_lt⟩ := unit_shift_bounds hN r
  have hu_pos : 0 < u := lt_of_le_of_ne hu_ge fun h ↦ hr_ne m₀ (by dsimp [u] at h; linarith)
  rw [show deriv (deriv (periodicKernel a N)) r = deriv (deriv (periodicKernel a N)) u by
      simpa [u, sub_add_cancel] using deriv2_periodicKernel_shift a N u m₀,
    show circleDist N r 0 = circleDist N u 0 by
      simpa [u, sub_add_cancel] using circleDist_add_intCast N u 0 m₀]
  exact deriv2_periodicKernel_ge_circleDist ha0 ha1 hN hu_pos hu_lt

private lemma kernelBounds_curv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr_ne : ∀ m : ℤ, r ≠ (m : ℝ) * (N : ℝ)) :
    0 < deriv (deriv (periodicKernel a N)) r ∧ deriv (deriv (periodicKernel a N)) r ≤
        a * (1 - a) * (2 + 2 * rieszTailSum a) * circleDist N r 0 ^ (a - 2) := by
  set m₀ : ℤ := ⌊r / (N : ℝ)⌋; set u := r - (m₀ : ℝ) * (N : ℝ)
  obtain ⟨hu_ge, hu_lt⟩ := unit_shift_bounds hN r
  have hu_pos : 0 < u := lt_of_le_of_ne hu_ge fun h ↦ hr_ne m₀ (by dsimp [u] at h; linarith)
  rw [show deriv (deriv (periodicKernel a N)) r = deriv (deriv (periodicKernel a N)) u by
      simpa [u, sub_add_cancel] using deriv2_periodicKernel_shift a N u m₀,
    show circleDist N r 0 = circleDist N u 0 by
      simpa [u, sub_add_cancel] using circleDist_add_intCast N u 0 m₀,
    circleDist_zero_eq hu_pos.le hu_lt.le]
  refine ⟨deriv2_periodicKernel_pos ha0 ha1 hN hu_pos hu_lt, ?_⟩
  rw [deriv2_periodicKernel_eq_tsum ha0 ha1 hN hu_pos hu_lt,
    tsum_int_rpow_sub_two_eq ha1 hN hu_pos hu_lt]
  set d := min u ((N : ℝ) - u); have hd_pos : 0 < d := lt_min hu_pos (by linarith)
  have hpair := summable_int_iff_summable_nat_and_neg.mp
    (summable_int_rpow_sub_two ha1 hN hu_pos hu_lt)
  have hpos_int : Summable fun m : ℕ ↦ |u + shiftNode N m| ^ (a - 2) := by
    simpa [shiftNode, Nat.cast_add] using (summable_nat_add_iff 1).mpr hpair.1
  have hneg_int : Summable fun m : ℕ ↦ |u - shiftNode N m| ^ (a - 2) :=
    ((summable_nat_add_iff 1).mpr hpair.2).congr fun m ↦ by
      dsimp [shiftNode]; congr 2; push_cast; ring
  rw [hpos_int.tsum_add hneg_int, hneg_int.tsum_eq_zero_add,
    show |u - shiftNode N 0| ^ (a - 2) = ((N : ℝ) - u) ^ (a - 2) by
      dsimp [shiftNode]; simp [abs_of_nonpos (by linarith : u - (N : ℝ) ≤ 0)],
    add_left_comm (∑' m : ℕ, |u + shiftNode N m| ^ (a - 2)), ← add_assoc,
    ← hpos_int.tsum_add ((summable_nat_add_iff 1).mpr hneg_int)]
  have := Real.rpow_le_rpow_of_nonpos hd_pos (min_le_left u ((N : ℝ) - u)) (by linarith : a - 2 ≤ 0)
  have := Real.rpow_le_rpow_of_nonpos hd_pos (min_le_right _ _) (by linarith : a - 2 ≤ 0)
  have htail : ∑' m : ℕ, (|u + shiftNode N m| ^ (a - 2) + |u - shiftNode N (m + 1)| ^ (a - 2)) ≤
      2 * rieszTailSum a * d ^ (a - 2) := by
    refine ((hpos_int.add ((summable_nat_add_iff 1).mpr hneg_int)).tsum_le_tsum (fun m ↦ ?_)
      (summable_two_sub_mul ha1 (2 * d ^ (a - 2)))).trans_eq
      (by rw [tsum_mul_left]; unfold rieszTailSum; ring)
    have hmN := shiftNode_ge (N := N) (m + 1)
    have hp1 : |u + shiftNode N m| ^ (a - 2) ≤ (shiftNode N m) ^ (a - 2) :=
      Real.rpow_le_rpow_of_nonpos (shiftNode_pos hN m)
        (by rw [abs_of_pos (by linarith [shiftNode_pos hN m])]; linarith) (by linarith : a - 2 ≤ 0)
    have hp2 : |u - shiftNode N (m + 1)| ^ (a - 2) ≤ (shiftNode N m) ^ (a - 2) :=
      Real.rpow_le_rpow_of_nonpos (shiftNode_pos hN m)
        (by rw [abs_of_nonpos (by linarith)]; dsimp [shiftNode] at hmN ⊢; push_cast; linarith)
        (by linarith : a - 2 ≤ 0)
    have hdN := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd_pos
      ((min_le_left u ((N : ℝ) - u)).trans hu_lt.le) (by linarith : a - 2 ≤ 0))
      (by positivity : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹)
    rw [rpow_sub_two_nat_mul_eq a m hN] at hp1 hp2; linarith
  nlinarith [show 0 < a * (1 - a) by nlinarith]

private lemma periodicKernel_holder_on_half {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyN : y ≤ (N : ℝ) / 2) :
    |periodicKernel a N y - periodicKernel a N x| ≤ (2 + 2 * rieszTailSum a) * (y - x) ^ a := by
  rcases eq_or_lt_of_le hxy with rfl | hlt; · simp [Real.zero_rpow ha0.ne']
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set K := 2 + 2 * rieszTailSum a; set C_curv := a * (1 - a) * K
  have hK_nn : 0 ≤ K := by dsimp [K]; linarith [rieszTailSum_nonneg (a := a)]
  have hc2 : ContDiffOn ℝ ((1 : ℕ) + 1) (periodicKernel a N) (Ioo 0 (N : ℝ)) := by
    simpa [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl] using contDiffOn_periodicKernel ha0 ha1 hN
  have hsp2 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hc2
  have hsp1 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp (by simpa using hsp2.2.2 :
      ContDiffOn ℝ ((0 : ℕ) + 1) (deriv (periodicKernel a N)) (Ioo 0 (N : ℝ)))
  have hd1_half : ∀ t ∈ Ioc 0 ((N : ℝ) / 2),
      |deriv (periodicKernel a N) t| ≤ (C_curv / (1 - a)) * t ^ (a - 1) := by
    intro t ht; have hsub : Icc t ((N : ℝ) / 2) ⊆ Ioo 0 (N : ℝ) :=
      fun s hs ↦ ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 (by linarith)⟩
    have hint2 : IntervalIntegrable (deriv (deriv (periodicKernel a N))) volume t ((N : ℝ) / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
        ((((contDiffOn_zero.mp hsp1.2.2).mono hsub).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
      ((contDiffOn_zero.mp (hsp2.2.2.of_le (by simp))).mono hsub)
      (fun s hs ↦ ((hsp1.1 s (hsub (Ioo_subset_Icc_self hs))).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub (Ioo_subset_Icc_self hs)))).hasDerivAt) hint2
    have hmid0 : deriv (periodicKernel a N) ((N : ℝ) / 2) = 0 := by
      have := deriv_periodicKernel_symm ha0 ha1 hN (by linarith : 0 < (N : ℝ) / 2) (by linarith)
      rw [show (N : ℝ) - (N : ℝ) / 2 = (N : ℝ) / 2 by ring] at this; linarith
    rw [hmid0, zero_sub] at hftc
    have hbd : |deriv (periodicKernel a N) t| ≤ ∫ s in t..((N : ℝ) / 2), C_curv * s ^ (a - 2) := by
      rw [← abs_neg, ← hftc, abs_of_nonneg (by
        rw [intervalIntegral.integral_of_le ht.2]; exact setIntegral_nonneg measurableSet_Ioc
          fun s hs ↦ (deriv2_periodicKernel_pos ha0 ha1 hN
            (hsub (Ioc_subset_Icc_self hs)).1 (hsub (Ioc_subset_Icc_self hs)).2).le)]
      refine intervalIntegral.integral_mono_on ht.2 hint2 ((intervalIntegral.intervalIntegrable_rpow
        (Or.inr (by rw [uIcc_of_le ht.2]; intro h0; linarith [ht.1, h0.1]))).const_mul C_curv)
        fun s hs ↦ ?_
      have hb := (kernelBounds_curv ha0 ha1 hN (r := s) fun m hm ↦ by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (Int.cast_pos.mp (pos_of_mul_pos_left (hm ▸ (hsub hs).1) hNpos.le))
        have := mul_le_mul_of_nonneg_right hm1 hNpos.le; linarith [hs.2]).2
      rwa [circleDist_zero_eq (hsub hs).1.le (hsub hs).2.le, min_eq_left (by linarith [hs.2])] at hb
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, by
      rw [uIcc_of_le ht.2]; intro h0; linarith [ht.1, h0.1]⟩), show a - 2 + 1 = a - 1 by ring,
      show C_curv * ((((N : ℝ) / 2) ^ (a - 1) - t ^ (a - 1)) / (a - 1)) =
        (C_curv / (1 - a)) * (t ^ (a - 1) - ((N : ℝ) / 2) ^ (a - 1)) by
        field_simp [show a - 1 ≠ 0 by linarith, show 1 - a ≠ 0 by linarith]; ring] at hbd
    have : 0 ≤ C_curv / (1 - a) :=
      div_nonneg (mul_nonneg (by nlinarith) (by linarith [hK_nn])) (by linarith)
    nlinarith [show 0 ≤ ((N : ℝ) / 2) ^ (a - 1) by positivity]
  have hsub : ∀ s ∈ Ioo x y, s ∈ Ioo 0 (N : ℝ) :=
    fun s hs ↦ ⟨lt_of_le_of_lt hx0 hs.1, lt_of_lt_of_le hs.2 (by linarith)⟩
  have hint_r_Ioc : IntegrableOn (fun s : ℝ ↦ (C_curv / (1 - a)) * s ^ (a - 1)) (Ioc x y) :=
    ((integrableOn_Ioc_rpow_of_lt_zero (by linarith : -1 < a - 1)
      (lt_of_le_of_lt hx0 hlt)).mono_set (Ioc_subset_Ioc_left hx0)).const_mul _
  have hint_l : IntervalIntegrable (deriv (periodicKernel a N)) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]; refine hint_r_Ioc.mono' ?_ ?_
    · rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at *
      exact ((contDiffOn_zero.mp (hsp2.2.2.of_le (by simp))).mono hsub).aestronglyMeasurable
        isOpen_Ioo.measurableSet
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with s hs
      rw [Real.norm_eq_abs]; exact hd1_half s ⟨(hsub s hs).1, hs.2.le.trans hyN⟩
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    ((continuous_periodicKernel ha0 N).continuousOn.mono (subset_univ _)) (fun s hs ↦
      ((hsp2.1 s (hsub s hs)).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub s hs))).hasDerivAt) hint_l]
  calc |∫ s in x..y, deriv (periodicKernel a N) s| ≤ ∫ s in x..y, |deriv (periodicKernel a N) s| :=
        intervalIntegral.abs_integral_le_integral_abs hxy
    _ ≤ ∫ s in x..y, (C_curv / (1 - a)) * s ^ (a - 1) := by
        refine intervalIntegral.integral_mono_ae_restrict hxy hint_l.abs
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr hint_r_Ioc) ?_
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with s hs
        exact hd1_half s ⟨(hsub s hs).1, hs.2.le.trans hyN⟩
    _ = K * (y ^ a - x ^ a) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1)), sub_add_cancel]
        dsimp [K, C_curv]; field_simp [ha0.ne', show 1 - a ≠ 0 by linarith]
    _ ≤ K * (y - x) ^ a := by
        have := Real.rpow_add_le_add_rpow hx0 (sub_nonneg.mpr hxy) ha0.le ha1.le
        rw [add_sub_cancel] at this; nlinarith

private lemma kernelBounds_holder {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N)
    (r r' : ℝ) : |periodicKernel a N r - periodicKernel a N r'| ≤
      4 * (2 + 2 * rieszTailSum a) * circleDist N r r' ^ a := by
  set K := 2 + 2 * rieszTailSum a
  have hK_nn : 0 ≤ K := by dsimp [K]; linarith [rieszTailSum_nonneg (a := a)]
  have hstep : ∀ {p q δ : ℝ}, 0 ≤ p → p ≤ q → q ≤ (N : ℝ) / 2 → q - p ≤ δ →
      |periodicKernel a N q - periodicKernel a N p| ≤ K * δ ^ a := fun hp pq hq hqd ↦
    (periodicKernel_holder_on_half ha0 ha1 hN hp pq hq).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr pq) hqd ha0.le) hK_nn)
  have hshift_any : ∀ (y δ : ℝ), 0 ≤ δ → δ ≤ (N : ℝ) / 2 →
      |periodicKernel a N (y + δ) - periodicKernel a N y| ≤ 4 * K * δ ^ a := by
    intro y δ hδ0 hδ_half; set m : ℤ := ⌊y / (N : ℝ)⌋; set u := y - (m : ℝ) * (N : ℝ)
    obtain ⟨hu0, huN⟩ := unit_shift_bounds hN y
    rw [show y = u + (m : ℝ) * (N : ℝ) by dsimp [u]; ring, add_right_comm,
      periodicKernel_add_intCast, periodicKernel_add_intCast]
    by_cases h1 : u + δ ≤ (N : ℝ) / 2
    · exact (hstep (δ := δ) hu0 (by linarith) h1 (by linarith)).trans
        (by nlinarith [Real.rpow_nonneg hδ0 a])
    · push Not at h1; by_cases h2 : (N : ℝ) / 2 ≤ u
      · by_cases h3 : u + δ ≤ (N : ℝ)
        · rw [← periodicKernel_refl a N (u + δ), ← periodicKernel_refl a N u, abs_sub_comm]
          exact (hstep (δ := δ) (sub_nonneg.mpr h3) (by linarith) (by linarith) (by linarith)).trans
            (by nlinarith [Real.rpow_nonneg hδ0 a])
        · push Not at h3
          rw [show periodicKernel a N (u + δ) = periodicKernel a N (u + δ - (N : ℝ)) by
            simpa [sub_add_cancel] using periodicKernel_add_intCast a N (u + δ - (N : ℝ)) 1,
            ← periodicKernel_refl a N u]
          have hb1 := hstep (δ := δ) le_rfl (by linarith : (0 : ℝ) ≤ u + δ - (N : ℝ))
            (by linarith) (by linarith)
          have hb2 := hstep (δ := δ) le_rfl (sub_nonneg.mpr huN.le) (by linarith) (by linarith)
          have := abs_sub_le (periodicKernel a N (u + δ - (N : ℝ))) (periodicKernel a N 0)
            (periodicKernel a N ((N : ℝ) - u))
          rw [abs_sub_comm (periodicKernel a N 0)] at this; nlinarith [Real.rpow_nonneg hδ0 a]
      · push Not at h2
        have hb1 := hstep (δ := δ) hu0 h2.le le_rfl (by linarith : (N : ℝ) / 2 - u ≤ δ)
        have hb2 : |periodicKernel a N (u + δ) - periodicKernel a N ((N : ℝ) / 2)| ≤ K * δ ^ a := by
          rw [← periodicKernel_refl a N (u + δ), ← periodicKernel_refl a N ((N : ℝ) / 2),
            abs_sub_comm]
          exact hstep (δ := δ) (by linarith) (by linarith) (by linarith) (by linarith)
        have := abs_sub_le (periodicKernel a N (u + δ)) (periodicKernel a N ((N : ℝ) / 2))
          (periodicKernel a N u); nlinarith [Real.rpow_nonneg hδ0 a]
  set d := circleDist N r r'; have hd_half : d ≤ (N : ℝ) / 2 := circleDist_le_half hN r r'
  set k : ℤ := round ((r - r') / (N : ℝ)); set δ := r - r' - (k : ℝ) * (N : ℝ)
  have hd_eq : d = |δ| := by dsimp [d, δ, k]; rw [circleDist_def]
  rcases le_total 0 δ with hδ0 | hδ0
  · have hδd : d = δ := hd_eq.trans (abs_of_nonneg hδ0)
    rw [show r = r' + δ + (k : ℝ) * (N : ℝ) by dsimp [δ]; ring, periodicKernel_add_intCast, hδd]
    exact hshift_any r' δ hδ0 (hδd ▸ hd_half)
  · have hδd : d = -δ := hd_eq.trans (abs_of_nonpos hδ0)
    rw [show r' = r + (-δ) + ((-k : ℤ) : ℝ) * (N : ℝ) by dsimp [δ]; push_cast; ring,
      periodicKernel_add_intCast, abs_sub_comm, hδd]
    exact hshift_any r (-δ) (neg_nonneg.mpr hδ0) (hδd ▸ hd_half)

private lemma kernelBounds_local {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hLN : 4 * L ≤ (N : ℝ)) {r : ℝ} (hrL : |r| ≤ L) :
    |periodicKernel a N r - periodicKernel a N 0 - lineKernel a r| ≤
      2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * rieszTailSum a * L ^ 2 * (N : ℝ) ^ (a - 2) := by
  have hN1 : 1 ≤ N := by by_contra h0; push Not at h0; interval_cases N; simp at hLN; linarith
  have himg := (imageKernel_eq_periodicKernel_sub_zero ha0 ha1 hN1 r).symm
  rw [imageKernel_def] at himg
  rw [himg, lineKernel_def, show -|r| ^ a - (∑' m : ℕ, imagePairTerm a N m r) - (-|r| ^ a) =
      -(∑' m : ℕ, imagePairTerm a N m r) by ring, abs_neg]
  set C := 2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * L ^ 2 * (N : ℝ) ^ (a - 2)
  refine (norm_tsum_le_tsum_norm (summable_imageSeries ha0 ha1 hN1 r).norm).trans
    (((summable_imageSeries ha0 ha1 hN1 r).norm.tsum_le_tsum (fun m ↦ ?_)
      (summable_two_sub_mul ha1 C)).trans_eq
      (by rw [tsum_mul_left]; dsimp [C]; unfold rieszTailSum; ring))
  have hmN := shiftNode_ge (N := N) m
  rw [Real.norm_eq_abs]
  refine (abs_imagePairTerm_le ha0 ha1 hN1 m (by dsimp [shiftNode] at hmN; linarith)).trans ?_
  have : r ^ 2 ≤ L ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
  dsimp [C]
  nlinarith [show 0 ≤ 2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) *
    ((N : ℝ) ^ (a - 2) * (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹) by positivity]

/-- Explicit $N$-independent kernel bound constant $b_a$ for $a \in (0, 1)$. -/
noncomputable def kernelBoundConst (a : ℝ) : ℝ :=
  max (4 * (2 + 2 * ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹))
    (max (a * (1 - a) * (2 + 2 * ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹))
      (2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) *
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹))

theorem kernelBoundConst_def (a : ℝ) :
    kernelBoundConst a =
      max (4 * (2 + 2 * ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹))
        (max (a * (1 - a) * (2 + 2 * ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹))
          (2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) *
            ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (2 - a))⁻¹)) := by
  rfl

/-- Strict positivity $0 < b_a$ of `kernelBoundConst a`. -/
theorem kernelBoundConst_pos {a : ℝ} : 0 < kernelBoundConst a := by
  unfold kernelBoundConst
  have h1 : 0 < 4 * (2 + 2 * rieszTailSum a) := by linarith [rieszTailSum_nonneg (a := a)]
  exact lt_of_lt_of_le h1 (le_max_left _ _)

/-- Uniform $a$-Hölder bound $|g_N(r) - g_N(r')| \le b_a d_N(r, r')^a$ on $\mathbb{T}_N$. -/
theorem periodicKernel_sub_le_circleDist_rpow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) (r r' : ℝ) :
    |periodicKernel a N r - periodicKernel a N r'| ≤
      kernelBoundConst a * circleDist N r r' ^ a :=
  (kernelBounds_holder ha0 ha1 hN r r').trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (circleDist_nonneg N r r') _))

/-- Uniform Euclidean $a$-Hölder bound $|g_N(r) - g_N(r')| \le b_a |r - r'|^a$. -/
theorem periodicKernel_sub_le_abs_rpow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) (r r' : ℝ) :
    |periodicKernel a N r - periodicKernel a N r'| ≤ kernelBoundConst a * |r - r'| ^ a :=
  (periodicKernel_sub_le_circleDist_rpow ha0 ha1 hN r r').trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (circleDist_nonneg N r r') (circleDist_le_abs N r r') ha0.le)
      kernelBoundConst_pos.le)

/-- Strict positivity $g_N''(r) > 0$ for every $r \notin N \mathbb{Z}$. -/
theorem deriv2_periodicKernel_pos_of_not_int_mul {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr_ne : ∀ m : ℤ, r ≠ (m : ℝ) * (N : ℝ)) :
    0 < deriv (deriv (periodicKernel a N)) r :=
  (kernelBounds_curv ha0 ha1 hN hr_ne).1

/-- Uniform curvature upper bound $g_N''(r) \le b_a d_N(r, 0)^{a - 2}$ for $r \notin N
\mathbb{Z}$. -/
theorem deriv2_periodicKernel_le_circleDist {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr_ne : ∀ m : ℤ, r ≠ (m : ℝ) * (N : ℝ)) :
    deriv (deriv (periodicKernel a N)) r ≤
      kernelBoundConst a * circleDist N r 0 ^ (a - 2) :=
  (kernelBounds_curv ha0 ha1 hN hr_ne).2.trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (circleDist_nonneg N r 0) _))

/-- Uniform local approximation bound $|g_N(r) - g_N(0) - g(r)| \le b_a L^2 N^{a - 2}$ for
$L > 0$, $N \ge 4 L$, and $|r| \le L$. -/
theorem periodicKernel_sub_zero_sub_lineKernel_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hLN : 4 * L ≤ (N : ℝ)) {r : ℝ} (hrL : |r| ≤ L) :
    |periodicKernel a N r - periodicKernel a N 0 - lineKernel a r| ≤
      kernelBoundConst a * L ^ 2 * (N : ℝ) ^ (a - 2) := by
  refine (kernelBounds_local ha0 ha1 hL hLN hrL).trans ?_
  have hle : 2 * a * (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * rieszTailSum a ≤ kernelBoundConst a :=
    (le_max_right _ _).trans (le_max_right _ _)
  nlinarith [show 0 ≤ L ^ 2 * (N : ℝ) ^ (a - 2) by positivity]

/-- Euclidean $a$-Hölder bound $|g(r) - g(r')| \le |r - r'|^a$ with constant $1$ for `lineKernel`.
-/
theorem lineKernel_sub_le_abs_rpow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (r r' : ℝ) :
    |lineKernel a r - lineKernel a r'| ≤ |r - r'| ^ a := by
  rw [lineKernel_def, lineKernel_def, neg_sub_neg, abs_sub_comm, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have := Real.rpow_le_rpow (abs_nonneg _)
      (by simpa [sub_add_cancel] using abs_add_le r' (r - r')) ha0.le
    have := Real.rpow_add_le_add_rpow (abs_nonneg r') (abs_nonneg (r - r')) ha0.le ha1.le
    linarith
  · have h1 := Real.rpow_le_rpow (abs_nonneg _)
      (by simpa [sub_add_cancel] using abs_add_le r (r' - r)) ha0.le
    have h2 := Real.rpow_add_le_add_rpow (abs_nonneg r) (abs_nonneg (r' - r)) ha0.le ha1.le
    rw [abs_sub_comm] at h1 h2
    linarith

/-- Combined $N$-uniform Hölder, curvature, and local comparison bounds for $g_N$ and $g$. -/
theorem exists_kernelBounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ b_a : ℝ, 0 < b_a ∧
      (∀ N : ℕ, 1 ≤ N → ∀ r r' : ℝ,
        |periodicKernel a N r - periodicKernel a N r'| ≤ b_a * circleDist N r r' ^ a ∧
          b_a * circleDist N r r' ^ a ≤ b_a * |r - r'| ^ a) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ r : ℝ, (∀ m : ℤ, r ≠ (m : ℝ) * (N : ℝ)) →
        0 < deriv (deriv (periodicKernel a N)) r ∧
          deriv (deriv (periodicKernel a N)) r ≤ b_a * circleDist N r 0 ^ (a - 2)) ∧
      (∀ L : ℝ, 0 < L → ∀ N : ℕ, 4 * L ≤ (N : ℝ) → ∀ r : ℝ, |r| ≤ L →
        |periodicKernel a N r - periodicKernel a N 0 - lineKernel a r| ≤
          b_a * L ^ 2 * (N : ℝ) ^ (a - 2)) ∧
      (∀ r r' : ℝ, |lineKernel a r - lineKernel a r'| ≤ |r - r'| ^ a) :=
  ⟨kernelBoundConst a, kernelBoundConst_pos,
    fun N hN r r' ↦ ⟨periodicKernel_sub_le_circleDist_rpow ha0 ha1 hN r r',
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (circleDist_nonneg N r r') (circleDist_le_abs N r r') ha0.le)
        kernelBoundConst_pos.le⟩,
    fun _ hN _ hr_ne ↦ ⟨deriv2_periodicKernel_pos_of_not_int_mul ha0 ha1 hN hr_ne,
      deriv2_periodicKernel_le_circleDist ha0 ha1 hN hr_ne⟩,
    fun _ hL _ hLN _ hrL ↦ periodicKernel_sub_zero_sub_lineKernel_le ha0 ha1 hL hLN hrL,
    lineKernel_sub_le_abs_rpow ha0 ha1⟩

/-! ### Reference-lattice identities -/

private noncomputable def cosRieszTerm (a : ℝ) (N k : ℕ) (r : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * r / (N : ℝ)) / ((k + 1 : ℕ) : ℝ) ^ (1 + a)

private lemma summable_cosRieszTerm {a : ℝ} (ha0 : 0 < a) (N : ℕ) (r : ℝ) :
    Summable fun k : ℕ ↦ cosRieszTerm a N k r :=
  .of_norm_bounded (summable_inv_nat_add_one_rpow (by linarith : 1 < 1 + a)) fun k ↦ by
    rw [cosRieszTerm, Real.norm_eq_abs, abs_div, div_eq_mul_inv,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)) _)]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

private lemma sum_Ico_periodicKernel {a : ℝ} (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) (m₀ : ℤ) (t : ℝ) :
    ∑ j ∈ Finset.Ico m₀ (m₀ + (N : ℤ)), periodicKernel a N (t - (j : ℝ)) =
      periodicKernel a 1 t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show Finset.Ico m₀ (m₀ + (N : ℤ)) = (Finset.range N).image (fun j : ℕ ↦ m₀ + (j : ℤ)) from by
        ext z; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun h ↦ ⟨(z - m₀).toNat, by omega, by omega⟩, fun ⟨j, hj, h⟩ ↦ by omega⟩,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    ← show periodicKernel a 1 (t - (m₀ : ℝ)) = periodicKernel a 1 t by
      simpa [mul_one, sub_add_cancel] using (periodicKernel_add_intCast a 1 (t - (m₀ : ℝ)) m₀).symm]
  simp only [Int.cast_add, Int.cast_natCast, ← sub_sub]; set u := t - (m₀ : ℝ)
  simp_rw [periodicKernel_def]
  change ∑ j ∈ Finset.range N, 2 * rieszConst a * (N : ℝ) ^ a *
      ∑' k : ℕ, cosRieszTerm a N k (u - (j : ℝ)) =
    2 * rieszConst a * ((1 : ℕ) : ℝ) ^ a * ∑' m : ℕ, cosRieszTerm a 1 m u
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (s := Finset.range N)
    (fun j _ ↦ summable_cosRieszTerm ha0 N (u - (j : ℝ)))]
  simp_rw [show ∀ k : ℕ, ∑ j ∈ Finset.range N, cosRieszTerm a N k (u - (j : ℝ)) =
      if N ∣ (k + 1) then (N : ℝ) * cosRieszTerm a N k u else 0 from fun k ↦ by
    unfold cosRieszTerm; set ω := 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    simp_rw [show ∀ x : ℝ, 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / (N : ℝ) = ω * x from fun x ↦ by
      dsimp [ω]; ring]; rw [← Finset.sum_div]; split_ifs with hdvd
    · rcases hdvd with ⟨m, hm⟩
      rw [Finset.sum_congr rfl (fun j _ ↦ by
        have hk_cast : ((k + 1 : ℕ) : ℝ) = (N : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [show ω * (u - (j : ℝ)) = ω * u + (-((m : ℤ) * (j : ℤ)) : ℤ) * (2 * Real.pi) by
          dsimp [ω]; rw [hk_cast]; push_cast; field_simp [hNpos.ne']; ring,
          Real.cos_add_int_mul_two_pi]), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_assoc]
    · suffices h0 : ∑ j ∈ Finset.range N, Real.cos (ω * (u - (j : ℝ))) = 0 by rw [h0, zero_div]
      set ζ := Complex.exp (-(ω : ℂ) * Complex.I)
      have hζN : ζ ^ N = 1 := by
        dsimp [ζ, ω]; rw [← Complex.exp_nat_mul]
        convert Complex.exp_int_mul_two_pi_mul_I (-((k + 1 : ℕ) : ℤ)) using 2
        simp only [Int.cast_neg, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_ofNat]; field_simp [hNneC]
      have hζ1 : ζ ≠ 1 := fun h1 ↦ by
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
        have him : -ω = (n : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hn
        have hmulN := (div_eq_iff hNpos.ne').mp (by dsimp [ω] at him; linarith :
          2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (N : ℝ) = -((n : ℝ) * (2 * Real.pi)))
        have heqZ : ((k + 1 : ℕ) : ℤ) = (-n) * (N : ℤ) := Int.cast_injective (α := ℝ) (by
          rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
          exact mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linear_combination hmulN))
        have hnn : 0 ≤ -n := by
          have hk_pos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
          have hN_posZ : (0 : ℤ) < (N : ℤ) := by omega
          nlinarith
        refine hdvd ⟨(-n).toNat, Int.ofNat_inj.mp ?_⟩
        rw [Nat.cast_mul, Int.toNat_of_nonneg hnn, mul_comm]
        exact heqZ
      have hre_sum :
          (Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I) * ∑ j ∈ Finset.range N, ζ ^ j).re = 0 := by
        rw [geom_sum_eq hζ1, hζN, sub_self, zero_div, mul_zero, Complex.zero_re]
      rw [Finset.mul_sum, Complex.re_sum] at hre_sum; rw [← hre_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
      congr 2; push_cast; ring]
  let emb : ℕ → ℕ := fun m ↦ N * (m + 1) - 1
  have hemb1 : ∀ m : ℕ, emb m + 1 = N * (m + 1) :=
    fun m ↦ Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.succ_pos m))
  have hemb_inj : Function.Injective emb := fun m₁ m₂ h ↦
    Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hN (by rw [← hemb1 m₁, ← hemb1 m₂, h]))
  rw [← Function.Injective.tsum_eq hemb_inj (fun k hk ↦ by
        have hd : N ∣ (k + 1) := by
          by_contra h; exact Function.mem_support.mp hk (ite_eq_right_iff.mpr fun hd ↦ absurd hd h)
        rcases hd with ⟨_ | m, hm⟩ <;> [simp at hm; exact ⟨m, by have := hemb1 m; omega⟩])]
  simp_rw [show ∀ m : ℕ, (if N ∣ (emb m + 1) then (N : ℝ) * cosRieszTerm a N (emb m) u else 0) =
      (N : ℝ) ^ (-a) * cosRieszTerm a 1 m u from fun m ↦ by
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨m + 1, hemb1 m⟩ hnot)]
    unfold cosRieszTerm; simp only [Nat.cast_one, div_one, hemb1 m, Nat.cast_mul]
    rw [Real.mul_rpow hNpos.le (by positivity),
      show 2 * Real.pi * ((N : ℝ) * ((m + 1 : ℕ) : ℝ)) * u / (N : ℝ) =
        2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u by field_simp [hNpos.ne'],
      Real.rpow_add hNpos, Real.rpow_one, Real.rpow_neg hNpos.le]
    field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos a).ne',
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) (1 + a)).ne'],
    tsum_mul_left]
  have hNa : (N : ℝ) ^ a * (N : ℝ) ^ (-a) = 1 := by
    rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
  simp only [Nat.cast_one, Real.one_rpow, mul_one]
  linear_combination (2 * rieszConst a * ∑' m : ℕ, cosRieszTerm a 1 m u) * hNa

/-- Block summation identity over $N$ consecutive integers:
$\sum_{j = m_0}^{m_0 + N - 1} (g_N(x - j - U) - g_N(x' - j - U)) = g_1(x - U) - g_1(x' - U)$
for $a > 0$ and $N \ge 1$. -/
theorem referenceLattice_periodic_sum {a : ℝ} (ha0 : 0 < a) {N : ℕ} (hN : 1 ≤ N)
    (m₀ : ℤ) (U x x' : ℝ) :
    ∑ j ∈ Finset.Ico m₀ (m₀ + (N : ℤ)),
      (periodicKernel a N (x - (j : ℝ) - U) - periodicKernel a N (x' - (j : ℝ) - U)) =
      periodicKernel a 1 (x - U) - periodicKernel a 1 (x' - U) := by
  rw [Finset.sum_sub_distrib]
  simp_rw [show ∀ j : ℤ, periodicKernel a N (x - (j : ℝ) - U) = periodicKernel a N (x - U - (j : ℝ))
      from fun j ↦ by congr 1; ring,
    show ∀ j : ℤ, periodicKernel a N (x' - (j : ℝ) - U) = periodicKernel a N (x' - U - (j : ℝ))
      from fun j ↦ by congr 1; ring, sum_Ico_periodicKernel ha0 hN m₀]

/-- Locally uniform convergence of the symmetric line-lattice sums
$\sum_{j = -m}^{m} (g(x - j - U) - g(x' - j - U))$ to $g_1(x - U) - g_1(x' - U)$ on
$\mathbb{R}^3$. -/
theorem referenceLattice_line_tendstoLocallyUniformly {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    TendstoLocallyUniformly (fun (m : ℕ) (p : ℝ × ℝ × ℝ) ↦ ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (lineKernel a (p.1 - (j : ℝ) - p.2.2) - lineKernel a (p.2.1 - (j : ℝ) - p.2.2)))
      (fun p : ℝ × ℝ × ℝ ↦ periodicKernel a 1 (p.1 - p.2.2) - periodicKernel a 1 (p.2.1 - p.2.2))
      atTop := by
  have hsingle : ∀ (m : ℕ) (t : ℝ), ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      lineKernel a (t - (j : ℝ)) = partialImageKernel a 1 m t -
        ∑ ℓ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |(ℓ : ℝ) * ((1 : ℕ) : ℝ)| ^ a := fun m t ↦ by
    simp_rw [lineKernel_def]
    rw [partialImageKernel_def,
      show ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (-|t - (j : ℝ)| ^ a) =
        -∑ ℓ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), |t + (ℓ : ℝ) * ((1 : ℕ) : ℝ)| ^ a by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_bij (fun j _ ↦ -j)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun ℓ hℓ ↦ ⟨-ℓ, by simp only [Finset.mem_Icc] at hℓ ⊢; omega, by ring⟩)
        (fun j _ ↦ by simp only [Int.cast_neg, Nat.cast_one, mul_one, sub_eq_add_neg]),
      Finset.sum_sub_distrib]
    ring
  simp_rw [show ∀ (m : ℕ) (p : ℝ × ℝ × ℝ), ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (lineKernel a (p.1 - (j : ℝ) - p.2.2) - lineKernel a (p.2.1 - (j : ℝ) - p.2.2)) =
      partialImageKernel a 1 m (p.1 - p.2.2) - partialImageKernel a 1 m (p.2.1 - p.2.2) by
      intro m p; rw [Finset.sum_sub_distrib]
      simp_rw [show ∀ j : ℤ, lineKernel a (p.1 - (j : ℝ) - p.2.2) =
          lineKernel a (p.1 - p.2.2 - (j : ℝ)) from fun j ↦ by congr 1; ring,
        show ∀ j : ℤ, lineKernel a (p.2.1 - (j : ℝ) - p.2.2) =
          lineKernel a (p.2.1 - p.2.2 - (j : ℝ)) from fun j ↦ by congr 1; ring, hsingle]; ring,
    show ∀ p : ℝ × ℝ × ℝ,
      periodicKernel a 1 (p.1 - p.2.2) - periodicKernel a 1 (p.2.1 - p.2.2) =
        imageKernel a 1 (p.1 - p.2.2) - imageKernel a 1 (p.2.1 - p.2.2) from fun p ↦ by
      have h1 := imageKernel_eq_periodicKernel_sub_zero ha0 ha1 le_rfl (p.1 - p.2.2)
      have h2 := imageKernel_eq_periodicKernel_sub_zero ha0 ha1 le_rfl (p.2.1 - p.2.2)
      linarith]
  rw [Metric.tendstoLocallyUniformly_iff]; intro ε hε p₀
  set R := |p₀.1| + |p₀.2.1| + |p₀.2.2| + 4
  refine ⟨Metric.ball p₀ 1, Metric.ball_mem_nhds p₀ zero_lt_one, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_partialImageKernel ha0 ha1 le_rfl R) (ε / 2) (half_pos hε)] with m hm p hp
  have hp_dist : dist p p₀ < 1 := hp
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff,
    Real.dist_eq, Real.dist_eq, Real.dist_eq] at hp_dist
  have hmem : ∀ x x₀ y y₀ z₀ : ℝ, |x - x₀| < 1 → |y - y₀| < 1 →
      |x₀| + |y₀| + |z₀| + 4 = R → x - y ∈ Icc (-R) R := fun x x₀ y y₀ z₀ hx hy hR ↦
    abs_le.mp (calc |x - y| = |(x - x₀) - (y - y₀) + (x₀ - y₀)| := by congr 1; ring
      _ ≤ |x - x₀| + |y - y₀| + (|x₀| + |y₀|) :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
      _ ≤ R := by linarith [abs_nonneg z₀])
  set d1 := p.1 - p.2.2; set d2 := p.2.1 - p.2.2
  have hd1 := hm d1 (hmem p.1 p₀.1 p.2.2 p₀.2.2 p₀.2.1 hp_dist.1 hp_dist.2.2 (by dsimp [R]; ring))
  have hd2 := hm d2 (hmem p.2.1 p₀.2.1 p.2.2 p₀.2.2 p₀.1 hp_dist.2.1 hp_dist.2.2
    (by dsimp [R]; ring))
  rw [Real.dist_eq] at hd1 hd2 ⊢
  have := abs_sub (imageKernel a 1 d1 - partialImageKernel a 1 m d1)
    (imageKernel a 1 d2 - partialImageKernel a 1 m d2)
  rw [show (imageKernel a 1 d1 - imageKernel a 1 d2) -
    (partialImageKernel a 1 m d1 - partialImageKernel a 1 m d2) =
    (imageKernel a 1 d1 - partialImageKernel a 1 m d1) -
      (imageKernel a 1 d2 - partialImageKernel a 1 m d2) by ring]; linarith

/-- Pointwise convergence of the symmetric line-lattice sums
$\sum_{j = -m}^{m} (g(x - j - U) - g(x' - j - U))$ to $g_1(x - U) - g_1(x' - U)$. -/
theorem referenceLattice_line_limit {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (U x x' : ℝ) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      (lineKernel a (x - (j : ℝ) - U) - lineKernel a (x' - (j : ℝ) - U)))
      atTop (𝓝 (periodicKernel a 1 (x - U) - periodicKernel a 1 (x' - U))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨t, ht_nhds, ht_unif⟩ := Metric.tendstoLocallyUniformly_iff.mp
    (referenceLattice_line_tendstoLocallyUniformly ha0 ha1) ε hε (x, x', U)
  filter_upwards [ht_unif] with m hm; simpa [dist_comm] using hm _ (mem_of_mem_nhds ht_nhds)

end Papers.arxiv_2609_28503
