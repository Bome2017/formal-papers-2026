/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose de Brito, Felipe Lara, Tran Van Thang,
   "Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions", arXiv:2601.06970,
   https://arxiv.org/abs/2601.06970. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_06970/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Basic
public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Coercivity
import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Criteria
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Preliminaries for Splitting Proximal Point Algorithms (`arXiv:2601.06970`)

This module formalizes Section 2 of José de Brito, Felipe Lara, and Tran
Van Thang, *Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions*
(`arXiv:2601.06970`):

- Inner-product and affine-combination norm-square identities (`\eqref{3:points}`,
  `\eqref{iden:1}`).
- Extended-real strong convexity vs. strong quasiconvexity (`\eqref{strong:convex}`,
  `\eqref{strong:quasiconvex}`), including the nonconvex strongly quasiconvex witness
  `x ↦ √x` on `[0, r]`.
- The coercivity hierarchy (`2`-supercoercive → norm-coercive → `2`-weakly coercive) and
  existence/uniqueness of minimizers and constrained proximal points,
  bridged to `VariationalAnalysis`.
- Example 2.1: sharp characterization of `-x^2 - x` on `[0, r]` (repaired to
  `r / (r + 1) ≤ β`, with nonconvexity on `[0, r]` for `0 < r`) and prox-convexity of
  `5 * x + log (10 * x + 1)` on `[1, 2]` for `β > 1 / 5`.
- Lemma 2.1 (`\label{Lem2.1}`, repaired): separable sum preservation of prox-convexity on
  Euclidean product spaces under a common parameter `β > 0` and common modulus `α > 0`.
- Gutiérrez's subdifferential (`\partial^{\le}`, `Papers.arxiv_2601_06970.gutierrezSubdiff`) and
  Lemma 2.2: strong quasiconvexity plus
  `(1 / 2)(z - x̄) ∈ ∂^≤(h + δ_K)(x̄)` for all `z` implies `IsProxConvexAtOn (1 / 2) 1 h K K`,
  accompanied by a non-vacuity witness.
- Remark 2.1: independence of strong quasiconvexity (`x ↦ √x`) and
  prox-convexity (constant functions).
- Rescaled subdifferential inclusion (`\eqref{equa7}`), single-valuedness / firm nonexpansiveness,
  rescaled Moreau envelope evaluation, and Lemma 2.3 (`\label{lemma1}` / `\eqref{equa6}`).

## Main declarations

- `Papers.arxiv_2601_06970.inner_sub_eq_half_norm_sq` (`\eqref{3:points}`),
  `Papers.arxiv_2601_06970.norm_add_smul_sq` (`\eqref{iden:1}`)
- `Papers.arxiv_2601_06970.strongConvexOn_isStronglyQuasiconvexERealOn`,
  `Papers.arxiv_2601_06970.twoSupercoerciveOn_isNormCoerciveOn`,
  `Papers.arxiv_2601_06970.normCoerciveOn_isTwoWeaklyCoerciveOn`
- `Papers.arxiv_2601_06970.stronglyQuasiconvex_isTwoSupercoerciveOn`,
  `Papers.arxiv_2601_06970.stronglyQuasiconvex_existsUnique_isMinOn`,
  `Papers.arxiv_2601_06970.twoWeaklyCoercive_nonempty_proxSetOn`
- `Papers.arxiv_2601_06970.sqrt_isStronglyQuasiconvexERealOn_Icc`,
  `Papers.arxiv_2601_06970.not_convexOn_sqrt_Icc`
- `Papers.arxiv_2601_06970.exam22_part_i_repaired` (`\label{exam2.2}` i),
  `Papers.arxiv_2601_06970.not_convexOn_neg_sq_sub_Icc`,
  `Papers.arxiv_2601_06970.exam22_part_ii` (`\label{exam2.2}` ii),
  `Papers.arxiv_2601_06970.not_convexOn_five_mul_add_log_Icc`
- `Papers.arxiv_2601_06970.convex_isProxConvexAtOn_one`,
  `Papers.arxiv_2601_06970.separable_sum_isProxConvexOn` (`\label{Lem2.1}`, repaired)
- `Papers.arxiv_2601_06970.gutierrezSubdiff`, `Papers.arxiv_2601_06970.gutierrezSubdiff_def`,
  `Papers.arxiv_2601_06970.mem_gutierrezSubdiff_iff`
- `proxConvex_of_stronglyQuasiconvex_gutierrezSubdiff`, `exists_witness_lemma22`
- `Papers.arxiv_2601_06970.sqrt_isStronglyQuasiconvex_and_not_isProxConvexOn`,
  `Papers.arxiv_2601_06970.const_isProxConvexOn_and_not_stronglyQuasiconvex`
- `Papers.arxiv_2601_06970.proxOn_sub_mem_subdifferential_rescaled` (`\eqref{equa7}`),
  `Papers.arxiv_2601_06970.proxOn_subsingleton_and_firmlyNonexpansive`,
  `Papers.arxiv_2601_06970.three_point_prox_descent` (`\label{lemma1}`, `\eqref{equa6}`)
-/

public section

namespace Papers.arxiv_2601_06970

open Filter Metric Set Topology VariationalAnalysis PaperLib.VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

section HilbertIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-point inner-product norm-square identity (`\eqref{3:points}`):
`⟪x - z, y - x⟫_ℝ = (1 / 2) * ‖z - y‖ ^ 2 - (1 / 2) * ‖x - z‖ ^ 2 - (1 / 2) * ‖y - x‖ ^ 2`. -/
theorem inner_sub_eq_half_norm_sq (x y z : H) :
    ⟪x - z, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ‖z - y‖ ^ 2 - (1 / 2 : ℝ) * ‖x - z‖ ^ 2 - (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  have hpol : ‖z - y‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪x - z, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [show z - y = -((x - z) + (y - x)) by abel, norm_neg,
      norm_add_sq_real (x - z) (y - x)]
  linarith

/-- Affine combination norm-square identity (`\eqref{iden:1}`):
`‖β • x + (1 - β) • y‖ ^ 2 = β * ‖x‖ ^ 2 + (1 - β) * ‖y‖ ^ 2 - β * (1 - β) * ‖x - y‖ ^ 2`. -/
theorem norm_add_smul_sq (x y : H) (β : ℝ) :
    ‖β • x + (1 - β) • y‖ ^ 2 =
      β * ‖x‖ ^ 2 + (1 - β) * ‖y‖ ^ 2 - β * (1 - β) * ‖x - y‖ ^ 2 := by
  have hsplit : β • x + (1 - β) • y = y + β • (x - y) := by module
  rw [hsplit, norm_add_sq_real y (β • (x - y)), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  have hnorm_sub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real x y, real_inner_comm]
  have hinner : ⟪y, x - y⟫_ℝ = ⟪y, x⟫_ℝ - ‖y‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hinner, hnorm_sub]
  ring

end HilbertIdentities

section CoercivityAndQuasiconvexRecalls

/-- Every `γ`-strongly convex function (`γ ≥ 0`) is `γ`-strongly quasiconvex. -/
theorem strongConvexOn_isStronglyQuasiconvexERealOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} {g : E → ℝ} {S : Set E} (hγ : 0 ≤ γ) (hg : StrongConvexOn S γ g) :
    IsStronglyQuasiconvexERealOn γ (fun x ↦ (g x : EReal)) S :=
  hg.isStronglyQuasiconvexERealOn hγ

/-- Every `2`-supercoercive function on `K` is norm-coercive on `K`. -/
theorem twoSupercoerciveOn_isNormCoerciveOn {E : Type*} [SeminormedAddCommGroup E]
    {h : E → EReal} {K : Set E} (hh : IsTwoSupercoerciveOn h K) :
    TauCeti.IsNormCoerciveOn h K :=
  hh.isNormCoerciveOn

/-- Every norm-coercive function on `K` is `2`-weakly coercive on `K`. -/
theorem normCoerciveOn_isTwoWeaklyCoerciveOn {E : Type*} [SeminormedAddCommGroup E]
    {h : E → EReal} {K : Set E} (hh : TauCeti.IsNormCoerciveOn h K) :
    IsTwoWeaklyCoerciveOn h K :=
  isTwoWeaklyCoerciveOn_of_isNormCoerciveOn hh

/-- Every lsc `γ`-strongly quasiconvex function (`γ > 0`) on closed `K` in a proper normed space
is `2`-supercoercive on `K`. -/
theorem stronglyQuasiconvex_isTwoSupercoerciveOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {γ : ℝ} {h : E → EReal} {K : Set E} (hγ : 0 < γ)
    (hK : IsClosed K) (hlsc : LowerSemicontinuousOn h K) (hh : IsStronglyQuasiconvexERealOn γ h K)
    (hbot : ∀ y ∈ K, h y ≠ ⊥) (hdom : ∃ x₀ ∈ K, h x₀ ≠ ⊤) : IsTwoSupercoerciveOn h K :=
  hh.isTwoSupercoerciveOn hγ hK hlsc hbot hdom

/-- Every lsc `γ`-strongly quasiconvex function (`γ > 0`) on closed `K` in a proper normed space
attains a unique global minimum on `K`. -/
theorem stronglyQuasiconvex_existsUnique_isMinOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {γ : ℝ} {h : E → EReal} {K : Set E} (hγ : 0 < γ)
    (hK : IsClosed K) (hlsc : LowerSemicontinuousOn h K) (hh : IsStronglyQuasiconvexERealOn γ h K)
    (hbot : ∀ y ∈ K, h y ≠ ⊥) (hdom : ∃ x₀ ∈ K, h x₀ ≠ ⊤) :
    ∃! x_star : E, x_star ∈ K ∧ IsMinOn h K x_star :=
  hh.existsUnique_isMinOn hγ hK hlsc hbot hdom

/-- For any lsc `2`-weakly coercive proper function on closed `K` in a proper normed space,
`proxSetOn h K β z` is nonempty for every `β > 0` and `z`. -/
theorem twoWeaklyCoercive_nonempty_proxSetOn {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {h : E → EReal} {K : Set E} (hK : IsClosed K) (hlsc : LowerSemicontinuousOn h K)
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ x₀ ∈ K, h x₀ ≠ ⊤) (hwc : IsTwoWeaklyCoerciveOn h K)
    {β : ℝ≥0} (hβ : 0 < β) (z : E) : (proxSetOn h K β z).Nonempty :=
  hwc.nonempty_proxSetOn hK hlsc hbot hdom hβ z

end CoercivityAndQuasiconvexRecalls

section ExamplesAndSeparableSum

/-- On any bounded interval `[0, r]` (`r > 0`), `x ↦ Real.sqrt x` is strongly quasiconvex with
modulus `(r * Real.sqrt r)⁻¹ > 0`. -/
theorem sqrt_isStronglyQuasiconvexERealOn_Icc {r : ℝ} (hr : 0 < r) :
    IsStronglyQuasiconvexERealOn (r * Real.sqrt r)⁻¹
      (fun x : ℝ ↦ (Real.sqrt x : EReal)) (Set.Icc 0 r) := by
  have hsqrt_r : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  refine isStronglyQuasiconvexERealOn_coe_iff.mpr ⟨by positivity, convex_Icc 0 r, ?_⟩
  intro x y hx hy t ht0 ht1
  wlog hxy : x ≤ y generalizing x y t
  · have hw := this hy hx (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) (le_of_not_ge hxy)
    rw [show (1 - t) • x + (1 - (1 - t)) • y = t • y + (1 - t) • x by simp only [smul_eq_mul]; ring,
      max_comm, norm_sub_rev y x] at hw
    rwa [show (1 - t) * (1 - (1 - t)) = t * (1 - t) by ring] at hw
  · simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    rw [max_eq_left (Real.sqrt_le_sqrt hxy)]
    set m : ℝ := t * y + (1 - t) * x
    have hm0 : 0 ≤ m := add_nonneg (mul_nonneg ht0 hy.1) (mul_nonneg (sub_nonneg.mpr ht1) hx.1)
    have hmy : m ≤ y := by nlinarith [hx.1, hy.1]
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero]
      rw [show m = x by dsimp [m]; ring]
    · have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy_lt
      have hpos : 0 < Real.sqrt y + Real.sqrt m :=
        add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hy_pos) (Real.sqrt_nonneg m)
      have hsqrt_diff : Real.sqrt y - Real.sqrt m = (y - m) / (Real.sqrt y + Real.sqrt m) := by
        rw [eq_div_iff hpos.ne', show (Real.sqrt y - Real.sqrt m) * (Real.sqrt y + Real.sqrt m) =
          Real.sqrt y ^ 2 - Real.sqrt m ^ 2 by ring, Real.sq_sqrt hy.1, Real.sq_sqrt hm0]
      have hden_le : Real.sqrt y + Real.sqrt m ≤ 2 * Real.sqrt r := by
        linarith [Real.sqrt_le_sqrt hmy, Real.sqrt_le_sqrt hy.2]
      have hlb : ((1 - t) * (y - x)) / (2 * Real.sqrt r) ≤ Real.sqrt y - Real.sqrt m := by
        rw [hsqrt_diff, show y - m = (1 - t) * (y - x) by dsimp [m]; ring]
        exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hxy))
          hpos hden_le
      have hquad_le :
          t * (1 - t) * ((r * Real.sqrt r)⁻¹ / 2) * (x - y) ^ 2 ≤
            ((1 - t) * (y - x)) / (2 * Real.sqrt r) := by
        have hstep1 : t * (y - x) ≤ r := by
          have := mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr hxy)
          linarith [hx.1, hy.2]
        have hstep2 :
            t * (1 - t) * ((r * Real.sqrt r)⁻¹ / 2) * (y - x) ^ 2 ≤
              (1 - t) * (y - x) * r * ((r * Real.sqrt r)⁻¹ / 2) := by
          have := mul_le_mul_of_nonneg_left hstep1
            (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hxy))
          have hpos_c : 0 ≤ (r * Real.sqrt r)⁻¹ / 2 := by positivity
          nlinarith
        have hid : (1 - t) * (y - x) * r * ((r * Real.sqrt r)⁻¹ / 2) =
            ((1 - t) * (y - x)) / (2 * Real.sqrt r) := by field_simp [hr.ne', hsqrt_r.ne']
        nlinarith [hstep2, hid]
      linarith

/-- `Real.sqrt` is not convex on `[0, r]` for any `r > 0`. -/
theorem not_convexOn_sqrt_Icc {r : ℝ} (hr : 0 < r) :
    ¬ ConvexOn ℝ (Set.Icc 0 r) Real.sqrt := by
  intro hconv
  have hineq := hconv.2 ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sqrt_zero] at hineq
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  rw [Real.sqrt_mul (by norm_num) r] at hineq
  have hle : Real.sqrt (1 / 2) ≤ 1 / 2 := by
    have hmul_le : (Real.sqrt (1 / 2) - 1 / 2) * Real.sqrt r ≤ 0 := by linarith
    exact sub_nonpos.mp ((mul_nonpos_iff.mp hmul_le).elim
      (fun ⟨_, hb⟩ ↦ absurd hsqrt_pos (not_lt.mpr hb)) (fun ⟨ha, _⟩ ↦ ha))
  have hsq : (1 / 2 : ℝ) ≤ (1 / 2) ^ 2 := by
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  norm_num at hsq

/-- Repaired Example 2.1(i) (`\label{exam2.2}` part i): `x ↦ -x ^ 2 - x` satisfies
`IsProxConvexAtOn 1 β _ (Set.Icc 0 r) (Set.Icc 0 r)` (`r ≥ 0`, `β > 0`) if and only if
`r / (r + 1) ≤ (β : ℝ)`. -/
theorem exam22_part_i_repaired {r : ℝ} (hr : 0 ≤ r) {β : ℝ≥0} (hβ : 0 < β) :
    IsProxConvexAtOn 1 β (fun x : ℝ ↦ ((-x ^ 2 - x : ℝ) : EReal))
      (Set.Icc 0 r) (Set.Icc 0 r) ↔ r / (r + 1) ≤ (β : ℝ) := by
  simpa using isProxConvexAtOn_neg_sq_sub_iff_le_beta (a := 1) (b := 1)
    one_pos zero_le_one hr (by linarith) hβ

/-- `x ↦ -x ^ 2 - x` is not convex on `[0, r]` whenever `0 < r`. -/
theorem not_convexOn_neg_sq_sub_Icc {r : ℝ} (hr : 0 < r) :
    ¬ ConvexOn ℝ (Set.Icc 0 r) (fun x : ℝ ↦ -x ^ 2 - x) := by
  intro hconv
  have hineq := hconv.2 ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, sub_zero] at hineq
  linarith [sq_pos_of_pos hr]

/-- Example 2.1(ii) (`\label{exam2.2}` part ii): `x ↦ 5 * x + log (10 * x + 1)` satisfies
`IsProxConvexAtOn 1 β _ (Set.Icc 1 2) (Set.Icc 1 2)` for every `β > 1 / 5`. -/
theorem exam22_part_ii {β : ℝ≥0} (hβ : (1 / 5 : ℝ) < β) :
    IsProxConvexAtOn 1 β (fun x : ℝ ↦ ((5 * x + Real.log (10 * x + 1) : ℝ) : EReal))
      (Set.Icc 1 2) (Set.Icc 1 2) := by
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.log (10 * x + 1)) (Set.Icc 1 2) := by
    intro x hx y _ hxy
    exact Real.log_le_log (by linarith [hx.1]) (by linarith)
  exact isProxConvexAtOn_one_Icc_mul_add_monotoneOn (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 5) (NNReal.coe_pos.mp (lt_trans (by norm_num) hβ))
    (le_of_lt (by linarith)) hmono

/-- `x ↦ 5 * x + Real.log (10 * x + 1)` is not convex on `[1, 2]`. -/
theorem not_convexOn_five_mul_add_log_Icc :
    ¬ ConvexOn ℝ (Set.Icc 1 2) (fun x : ℝ ↦ 5 * x + Real.log (10 * x + 1)) := by
  intro hconv
  have hineq := hconv.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  rw [show (10 * (1 / 2 * 1 + 1 / 2 * 2) + 1 : ℝ) = 16 by norm_num,
    show (10 * 1 + 1 : ℝ) = 11 by norm_num, show (10 * 2 + 1 : ℝ) = 21 by norm_num] at hineq
  have h256_le : Real.log (16 * 16) ≤ Real.log (11 * 21) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hle := (Real.log_le_log_iff (by norm_num) (by norm_num)).mp h256_le
  norm_num at hle

/-- Every proper lsc convex functional on a closed convex set in a complete real inner product
space is prox-convex with modulus `1` for every `β > 0`. -/
theorem convex_isProxConvexAtOn_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} {h : H → EReal} {β : ℝ≥0} (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuousOn h K) (hβ : 0 < β) : IsProxConvexAtOn 1 β h K Set.univ :=
  isProxConvexAtOn_one_of_convex_epigraph hK_closed hK_conv hbot hdom hconv hlsc hβ

/-- Repaired Lemma 2.1: on a finite Euclidean product
`PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i)))`, if each component `g i` is prox-convex
on closed `C i` with a **common** modulus `α > 0` at a **common** parameter `β > 0`, then
`x ↦ ∑ i, g i (x i)` is `IsProxConvexOn β` with modulus `α` on `WithLp.ofLp ⁻¹' Set.univ.pi C`. -/
theorem separable_sum_isProxConvexOn {N : ℕ} {d : Fin N → ℕ}
    {C : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (d i)))}
    {g : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i)) → EReal}
    {α : ℝ} {β : ℝ≥0} (hα : 0 < α) (hβ : 0 < β)
    (hclosed : ∀ i, IsClosed (C i)) (hbot : ∀ i y, g i y ≠ ⊥)
    (hdom : ∀ i, ∃ y₀ ∈ C i, g i y₀ ≠ ⊤)
    (hh : ∀ i, IsProxConvexAtOn α β (g i) (C i) (C i)) :
    IsProxConvexAtOn α β
      (fun x : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))) ↦ ∑ i, g i (x i))
      (WithLp.ofLp ⁻¹' Set.univ.pi C) (WithLp.ofLp ⁻¹' Set.univ.pi C) ∧
    IsProxConvexOn β
      (fun x : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i))) ↦ ∑ i, g i (x i))
      (WithLp.ofLp ⁻¹' Set.univ.pi C) :=
  ⟨IsProxConvexAtOn.piLp_sum hα hβ hbot hdom hh,
    IsProxConvexOn.piLp_sum hα hβ hclosed hbot hdom hh⟩

end ExamplesAndSeparableSum

section GutierrezAndLemma22

/-- The Gutiérrez subdifferential `\partial^{\le}_B φ(x)` of an extended-real functional
`φ : E → EReal` at `x`: elements `ξ` with `φ x` finite that satisfy the subgradient minorization
inequality `φ x + B (y - x) ξ ≤ φ y` on the sublevel set `{y | φ y ≤ φ x}`. -/
@[expose] def gutierrezSubdiff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ : E → EReal) (x : E) : Set F :=
  {ξ | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ ∀ y, φ y ≤ φ x → φ x + (B (y - x) ξ : EReal) ≤ φ y}

/-- Definitional unfolding of `Papers.arxiv_2601_06970.gutierrezSubdiff`. -/
theorem gutierrezSubdiff_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ : E → EReal) (x : E) :
    gutierrezSubdiff B φ x =
      {ξ | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ ∀ y, φ y ≤ φ x → φ x + (B (y - x) ξ : EReal) ≤ φ y} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2601_06970.gutierrezSubdiff`. -/
@[simp, grind =]
theorem mem_gutierrezSubdiff_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal} {x : E} {ξ : F} :
    ξ ∈ gutierrezSubdiff B φ x ↔
      φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ ∀ y, φ y ≤ φ x → φ x + (B (y - x) ξ : EReal) ≤ φ y :=
  Iff.rfl

private lemma gutierrez_step_eq_of_two_thirds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {h : H → EReal}
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    (hb : ∀ z : H, ∃ xbar : H, proxSetOn h K 1 z = {xbar} ∧
      (1 / 2 : ℝ) • (z - xbar) ∈
        gutierrezSubdiff (innerₗ H) (fun y ↦ h y + charIndicator K y) xbar)
    (z xbar : H) (hz_eq : proxSetOn h K 1 z = {xbar})
    (hsub_z : (1 / 2 : ℝ) • (z - xbar) ∈
      gutierrezSubdiff (innerₗ H) (fun y ↦ h y + charIndicator K y) xbar) :
    proxSetOn h K 1 (xbar + (2 / 3 : ℝ) • (z - xbar)) = {xbar} := by
  set z₁ : H := xbar + (2 / 3 : ℝ) • (z - xbar)
  obtain ⟨xbar₁, hz₁_eq, _⟩ := hb z₁
  have hxbar_mem : xbar ∈ proxSetOn h K 1 z := hz_eq ▸ mem_singleton xbar
  have hxbar₁_mem : xbar₁ ∈ proxSetOn h K 1 z₁ := hz₁_eq ▸ mem_singleton xbar₁
  have hxbarK : xbar ∈ K := mem_of_mem_proxSetOn one_pos hbot hdom hxbar_mem
  have hxbar₁K : xbar₁ ∈ K := mem_of_mem_proxSetOn one_pos hbot hdom hxbar₁_mem
  have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn one_pos hdom hxbar_mem
  have hxbar₁_top : h xbar₁ ≠ ⊤ := apply_ne_top_of_mem_proxSetOn one_pos hdom hxbar₁_mem
  have h1 := apply_add_le_apply_add_of_mem_proxSetOn one_pos hbot hdom hxbar_mem hxbar₁K
  have h2 := apply_add_le_apply_add_of_mem_proxSetOn one_pos hbot hdom hxbar₁_mem hxbarK
  simp only [NNReal.coe_one, mul_one, dist_eq_norm] at h1 h2
  rw [← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_toReal hxbar₁_top (hbot xbar₁),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  have hnorm_sum :
      (‖z - xbar‖ ^ 2 - ‖z - xbar₁‖ ^ 2) + (‖z₁ - xbar₁‖ ^ 2 - ‖z₁ - xbar‖ ^ 2) ≤ 0 := by
    linarith
  have hinner_id :
      (‖z - xbar‖ ^ 2 - ‖z - xbar₁‖ ^ 2) + (‖z₁ - xbar₁‖ ^ 2 - ‖z₁ - xbar‖ ^ 2) =
        -(2 / 3 : ℝ) * ⟪xbar - z, xbar₁ - xbar⟫_ℝ := by
    have hz₁_sub : z₁ - xbar = (2 / 3 : ℝ) • (z - xbar) := by dsimp only [z₁]; module
    have hsplit1 : z - xbar₁ = (z - xbar) - (xbar₁ - xbar) := by abel
    have hsplit2 : z₁ - xbar₁ = (z₁ - xbar) - (xbar₁ - xbar) := by abel
    rw [hsplit1, hsplit2, norm_sub_sq_real (z - xbar) (xbar₁ - xbar),
      norm_sub_sq_real (z₁ - xbar) (xbar₁ - xbar), hz₁_sub, real_inner_smul_left,
      show xbar - z = -(z - xbar) by abel, inner_neg_left]
    ring
  have hinner_nonneg : 0 ≤ ⟪xbar - z, xbar₁ - xbar⟫_ℝ := by
    rw [hinner_id] at hnorm_sum
    linarith
  have hupper_diff :
      (h xbar₁).toReal - (h xbar).toReal ≤
        -(2 / 3 : ℝ) * ⟪xbar - z, xbar₁ - xbar⟫_ℝ - (1 / 2 : ℝ) * ‖xbar₁ - xbar‖ ^ 2 := by
    have hz₁_sub : z₁ - xbar = -(2 / 3 : ℝ) • (xbar - z) := by dsimp only [z₁]; module
    have hsplit2 : z₁ - xbar₁ = (z₁ - xbar) - (xbar₁ - xbar) := by abel
    have hpol :
        (‖z₁ - xbar‖ ^ 2 - ‖z₁ - xbar₁‖ ^ 2) / 2 =
          -(2 / 3 : ℝ) * ⟪xbar - z, xbar₁ - xbar⟫_ℝ - (1 / 2 : ℝ) * ‖xbar₁ - xbar‖ ^ 2 := by
      rw [hsplit2, norm_sub_sq_real (z₁ - xbar) (xbar₁ - xbar), hz₁_sub, neg_smul,
        inner_neg_left, real_inner_smul_left]
      ring
    linarith
  have hle_val : h xbar₁ ≤ h xbar := by
    rw [← EReal.coe_toReal hxbar₁_top (hbot xbar₁), ← EReal.coe_toReal hxbar_top (hbot xbar),
      EReal.coe_le_coe_iff]
    have hsq0 : 0 ≤ (1 / 2 : ℝ) * ‖xbar₁ - xbar‖ ^ 2 := by positivity
    linarith
  have hsub_ind : h xbar₁ + charIndicator K xbar₁ ≤ h xbar + charIndicator K xbar := by
    simpa only [charIndicator_of_mem hxbar₁K, charIndicator_of_mem hxbarK, add_zero] using hle_val
  have hgut := (mem_gutierrezSubdiff_iff (innerₗ H)).mp hsub_z |>.2.2 xbar₁ hsub_ind
  rw [charIndicator_of_mem hxbarK, charIndicator_of_mem hxbar₁K, add_zero, add_zero,
    innerₗ_apply_apply, real_inner_smul_right] at hgut
  rw [← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_toReal hxbar₁_top (hbot xbar₁),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hgut
  have hcomm : ⟪xbar₁ - xbar, z - xbar⟫_ℝ = -⟪xbar - z, xbar₁ - xbar⟫_ℝ := by
    rw [show z - xbar = -(xbar - z) by abel, inner_neg_right, real_inner_comm]
  rw [hcomm] at hgut
  have hcollapse :
      (1 / 6 : ℝ) * ⟪xbar - z, xbar₁ - xbar⟫_ℝ + (1 / 2 : ℝ) * ‖xbar₁ - xbar‖ ^ 2 ≤ 0 := by
    linarith
  have hnorm0 : ‖xbar₁ - xbar‖ = 0 := by
    have hsq_le : ‖xbar₁ - xbar‖ ^ 2 ≤ 0 := by linarith
    nlinarith [sq_nonneg ‖xbar₁ - xbar‖, norm_nonneg (xbar₁ - xbar)]
  have heq : xbar₁ = xbar := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  simpa only [heq] using hz₁_eq

/-- **Lemma 2.2**: on any real inner product space `H`, if `h : H → EReal`
with `∀ y, h y ≠ ⊥` and `∃ y₀ ∈ K, h y₀ ≠ ⊤` satisfies
(a) `IsStronglyQuasiconvexERealOn η h K` with `η > 0`, and
(b) for every `z : H`, `proxSetOn h K 1 z = {xbar}` and
`(1 / 2 : ℝ) • (z - xbar) ∈ gutierrezSubdiff (innerₗ H) (fun y ↦ h y + charIndicator K y) xbar`,
then `IsProxConvexAtOn (1 / 2) 1 h K K` (and `IsProxConvexOn 1 h K` when `K` is closed). -/
theorem proxConvex_of_stronglyQuasiconvex_gutierrezSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Set H} {h : H → EReal} {η : ℝ}
    (hη : 0 < η) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    (ha : IsStronglyQuasiconvexERealOn η h K)
    (hb : ∀ z : H, ∃ xbar : H, proxSetOn h K 1 z = {xbar} ∧
      (1 / 2 : ℝ) • (z - xbar) ∈
        gutierrezSubdiff (innerₗ H) (fun y ↦ h y + charIndicator K y) xbar) :
    IsProxConvexAtOn (1 / 2) 1 h K K := by
  have hprox_iter : ∀ z xbar : H, proxSetOn h K 1 z = {xbar} →
      ∀ k : ℕ, proxSetOn h K 1 (xbar + ((2 / 3 : ℝ) ^ k) • (z - xbar)) = {xbar} := by
    intro z xbar hz k
    induction k generalizing z with
    | zero => simpa using hz
    | succ k ih =>
      obtain ⟨p, hp_eq, hp_sub⟩ := hb z
      have hpx : p = xbar := by
        have hmem : p ∈ proxSetOn h K 1 z := hp_eq ▸ mem_singleton p
        rwa [hz, mem_singleton_iff] at hmem
      subst hpx
      have hz₁_eq : proxSetOn h K 1 (p + (2 / 3 : ℝ) • (z - p)) = {p} :=
        gutierrez_step_eq_of_two_thirds hbot hdom hb z p hz hp_sub
      have harg :
          p + ((2 / 3 : ℝ) ^ (k + 1)) • (z - p) =
            p + ((2 / 3 : ℝ) ^ k) • ((p + (2 / 3 : ℝ) • (z - p)) - p) := by
        rw [add_sub_cancel_left, smul_smul, pow_succ]
      rw [harg]
      exact ih (p + (2 / 3 : ℝ) • (z - p)) hz₁_eq
  have hnear_min : ∀ z xbar : H, proxSetOn h K 1 z = {xbar} →
      ∀ u ∈ K, h u ≠ ⊤ →
        (h xbar).toReal ≤ (h u).toReal + ‖u - xbar‖ ^ 2 / 2 := by
    intro z xbar hz u huK hut
    have hxbar_mem : xbar ∈ proxSetOn h K 1 z := hz ▸ mem_singleton xbar
    have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn one_pos hdom hxbar_mem
    let lhsSeq : ℕ → ℝ := fun k ↦
      (h xbar).toReal + ‖(xbar + ((2 / 3 : ℝ) ^ k) • (z - xbar)) - xbar‖ ^ 2 / 2
    let rhsSeq : ℕ → ℝ := fun k ↦
      (h u).toReal + ‖(xbar + ((2 / 3 : ℝ) ^ k) • (z - xbar)) - u‖ ^ 2 / 2
    have hle_seq : ∀ k : ℕ, lhsSeq k ≤ rhsSeq k := fun k ↦ by
      have hk_mem : xbar ∈ proxSetOn h K 1 (xbar + ((2 / 3 : ℝ) ^ k) • (z - xbar)) :=
        (hprox_iter z xbar hz k) ▸ mem_singleton xbar
      have hmin := apply_add_le_apply_add_of_mem_proxSetOn one_pos hbot hdom hk_mem huK
      simp only [NNReal.coe_one, mul_one, dist_eq_norm] at hmin
      dsimp only [lhsSeq, rhsSeq]
      rw [← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_toReal hut (hbot u),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      exact hmin
    have htend0 : Tendsto (fun k : ℕ ↦ ((2 / 3 : ℝ) ^ k) • (z - xbar)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [zero_smul] using hpow.smul_const (z - xbar)
    have hlhs_lim : Tendsto lhsSeq atTop (𝓝 ((h xbar).toReal)) := by
      have hzero :
          Tendsto (fun k : ℕ ↦ ‖(xbar + ((2 / 3 : ℝ) ^ k) • (z - xbar)) - xbar‖ ^ 2 / 2)
            atTop (𝓝 0) := by
        have h1 :
            (fun k : ℕ ↦ ‖(xbar + ((2 / 3 : ℝ) ^ k) • (z - xbar)) - xbar‖ ^ 2 / 2) =
              fun k ↦ ‖((2 / 3 : ℝ) ^ k) • (z - xbar)‖ ^ 2 / 2 := by
          ext k; rw [add_sub_cancel_left]
        rw [h1]
        simpa using ((htend0.norm.pow 2).div_const 2)
      simpa only [add_zero] using tendsto_const_nhds.add hzero
    have hrhs_lim : Tendsto rhsSeq atTop (𝓝 ((h u).toReal + ‖u - xbar‖ ^ 2 / 2)) := by
      have hnorm :
          Tendsto (fun k : ℕ ↦ ‖(xbar + ((2 / 3 : ℝ) ^ k) • (z - xbar)) - u‖ ^ 2 / 2)
            atTop (𝓝 (‖xbar - u‖ ^ 2 / 2)) := by
        have h1 :
            Tendsto (fun k : ℕ ↦ (xbar + ((2 / 3 : ℝ) ^ k) • (z - xbar)) - u)
              atTop (𝓝 (xbar - u)) := by
          simpa using ((tendsto_const_nhds.add htend0).sub tendsto_const_nhds)
        exact (h1.norm.pow 2).div_const 2
      rw [norm_sub_rev xbar u] at hnorm
      exact tendsto_const_nhds.add hnorm
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hle_seq)
  have hstrict_min : ∀ z xbar : H, proxSetOn h K 1 z = {xbar} →
      ∀ u ∈ K, h u ≤ h xbar → u = xbar := by
    intro z xbar hz u huK hle
    have hxbar_mem : xbar ∈ proxSetOn h K 1 z := hz ▸ mem_singleton xbar
    have hxbarK : xbar ∈ K := mem_of_mem_proxSetOn one_pos hbot hdom hxbar_mem
    have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn one_pos hdom hxbar_mem
    have hu_top : h u ≠ ⊤ := ne_top_of_le_ne_top hxbar_top hle
    set t : ℝ := min (1 / 2 : ℝ) (η / (2 + η))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hη (by linarith))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_eta : t ≤ η / (2 + η) := min_le_right _ _
    have ht1 : t ≤ 1 := ht_le_half.trans (by norm_num)
    set w : H := t • u + (1 - t) • xbar
    have hw_mem : w ∈ {y ∈ K | h y ≠ ⊤} :=
      (isStronglyQuasiconvexERealOn_iff.mp ha).2.1 ⟨huK, hu_top⟩ ⟨hxbarK, hxbar_top⟩
        ht_pos.le (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    have hsq := (isStronglyQuasiconvexERealOn_iff.mp ha).2.2 hxbarK huK hxbar_top hu_top
      ht_pos.le ht1
    rw [max_eq_right hle] at hsq
    change h w ≤ _ at hsq
    rw [← EReal.coe_toReal hw_mem.2 (hbot w), ← EReal.coe_toReal hxbar_top (hbot xbar),
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsq
    have hnear := hnear_min z xbar hz w hw_mem.1 hw_mem.2
    have hw_sub : w - xbar = t • (u - xbar) := by dsimp only [w]; module
    have hw_norm : ‖w - xbar‖ ^ 2 = t ^ 2 * ‖xbar - u‖ ^ 2 := by
      rw [hw_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev u xbar]
    rw [hw_norm] at hnear
    have hcomb : t * ((1 - t) * η - t) * ‖xbar - u‖ ^ 2 / 2 ≤ 0 := by linarith
    have hgap_pos : 0 < (1 - t) * η - t := by
      have hmul : t * (2 + η) ≤ η := (le_div_iff₀ (by linarith : 0 < 2 + η)).mp ht_le_eta
      linarith
    have hnorm0 : ‖xbar - u‖ = 0 := by
      have h1 : t * ((1 - t) * η - t) * ‖xbar - u‖ ^ 2 ≤ 0 := by linarith
      have h2 : ‖xbar - u‖ ^ 2 ≤ 0 :=
        (mul_nonpos_iff.mp h1).elim (fun ⟨_, h⟩ ↦ h)
          (fun ⟨h, _⟩ ↦ absurd (mul_pos ht_pos hgap_pos) (not_lt.mpr h))
      nlinarith [sq_nonneg ‖xbar - u‖, norm_nonneg (xbar - u)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hconst_prox : ∀ z₁ z₂ : H, ∀ p₁ p₂ : H,
      proxSetOn h K 1 z₁ = {p₁} → proxSetOn h K 1 z₂ = {p₂} → p₁ = p₂ := by
    intro z₁ z₂ p₁ p₂ hz₁ hz₂
    have hp₁K : p₁ ∈ K := mem_of_mem_proxSetOn one_pos hbot hdom (hz₁ ▸ mem_singleton p₁)
    have hp₂K : p₂ ∈ K := mem_of_mem_proxSetOn one_pos hbot hdom (hz₂ ▸ mem_singleton p₂)
    rcases le_total (h p₁) (h p₂) with h12 | h21
    · exact hstrict_min z₂ p₂ hz₂ p₁ hp₁K h12
    · exact (hstrict_min z₁ p₁ hz₁ p₂ hp₂K h21).symm
  obtain ⟨p₀, hp₀_eq, _⟩ := hb 0
  have hdom_subsingleton : ∀ y ∈ K, h y ≠ ⊤ → y = p₀ := by
    intro y hyK hyt
    by_contra hne
    have hp₀_mem : p₀ ∈ proxSetOn h K 1 0 := hp₀_eq ▸ mem_singleton p₀
    have hp₀_top : h p₀ ≠ ⊤ := apply_ne_top_of_mem_proxSetOn one_pos hdom hp₀_mem
    have hnorm_pos : 0 < ‖y - p₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    set s : ℝ := ((h y).toReal - (h p₀).toReal + 1) / ‖y - p₀‖ ^ 2 + 1
    set z_s : H := p₀ + s • (y - p₀)
    obtain ⟨p_s, hps_eq, _⟩ := hb z_s
    have hps : p_s = p₀ := hconst_prox z_s 0 p_s p₀ hps_eq hp₀_eq
    have hp₀_s : p₀ ∈ proxSetOn h K 1 z_s := hps ▸ (hps_eq ▸ mem_singleton p_s)
    have hmin := apply_add_le_apply_add_of_mem_proxSetOn one_pos hbot hdom hp₀_s hyK
    simp only [NNReal.coe_one, mul_one, dist_eq_norm] at hmin
    rw [← EReal.coe_toReal hp₀_top (hbot p₀), ← EReal.coe_toReal hyt (hbot y),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    have hz_p₀ : z_s - p₀ = s • (y - p₀) := by dsimp only [z_s]; module
    have hz_y : z_s - y = (s - 1) • (y - p₀) := by dsimp only [z_s]; module
    rw [hz_p₀, hz_y, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at hmin
    have hcancel : (s - 1 / 2) * ‖y - p₀‖ ^ 2 ≤ (h y).toReal - (h p₀).toReal := by linarith
    have hs_val : (s - 1 / 2) * ‖y - p₀‖ ^ 2 =
        (h y).toReal - (h p₀).toReal + 1 + ‖y - p₀‖ ^ 2 / 2 := by
      dsimp only [s]
      rw [add_sub_assoc, add_mul, div_mul_cancel₀ _ hnorm_pos.ne']
      ring
    linarith
  refine isProxConvexAtOn_iff.mpr ⟨by norm_num, one_pos, fun z _ ↦ ?_⟩
  obtain ⟨xbar, hz_eq, _⟩ := hb z
  refine ⟨⟨xbar, hz_eq ▸ mem_singleton xbar⟩, fun p hp x hxK ↦ ?_⟩
  have hpx : p = xbar := by rwa [hz_eq, mem_singleton_iff] at hp
  rw [hpx]
  rcases eq_or_ne (h x) ⊤ with hxt | hxt
  · rw [hxt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have hx_p₀ : x = p₀ := hdom_subsingleton x hxK hxt
    have hxbar_p₀ : xbar = p₀ := hconst_prox z 0 xbar p₀ hz_eq hp₀_eq
    rw [hx_p₀, hxbar_p₀, sub_self, inner_zero_right, mul_zero, EReal.coe_zero, add_zero]

/-- Non-vacuity witness for Lemma 2.2: `K = Set.univ` and
`h = charIndicator {0}` on `ℝ` satisfy all standing hypotheses, conditions (a)–(b), and the
conclusion of Lemma 2.2. As shown inside `proxConvex_of_stronglyQuasiconvex_gutierrezSubdiff`,
every function satisfying hypotheses (a) and (b) necessarily has a singleton effective domain on
`K`, making `charIndicator {0}` the canonical witness. -/
theorem exists_witness_lemma22 :
    let K : Set ℝ := Set.univ
    let h : ℝ → EReal := charIndicator {0}
    IsClosed K ∧ Convex ℝ K ∧ LowerSemicontinuousOn h K ∧ (∀ y, h y ≠ ⊥) ∧
      (∃ y₀ ∈ K, h y₀ ≠ ⊤) ∧ IsStronglyQuasiconvexERealOn 1 h K ∧
      (∀ z : ℝ, ∃ xbar : ℝ, proxSetOn h K 1 z = {xbar} ∧
        (1 / 2 : ℝ) • (z - xbar) ∈
          gutierrezSubdiff (innerₗ ℝ) (fun y ↦ h y + charIndicator K y) xbar) ∧
      IsProxConvexAtOn (1 / 2) 1 h K K := by
  let K : Set ℝ := Set.univ
  let h : ℝ → EReal := charIndicator ({0} : Set ℝ)
  have h0_val : h 0 = 0 := charIndicator_of_mem (mem_singleton 0)
  have hbot : ∀ y, h y ≠ ⊥ := fun y ↦ charIndicator_ne_bot _ y
  have hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤ := ⟨0, mem_univ 0, by rw [h0_val]; exact EReal.zero_ne_top⟩
  have hdom_eq : {x ∈ K | h x ≠ ⊤} = ({0} : Set ℝ) := by
    ext x; by_cases hx : x = 0 <;> simp [K, h, hx]
  have ha : IsStronglyQuasiconvexERealOn 1 h K := by
    refine isStronglyQuasiconvexERealOn_iff.mpr ⟨zero_le_one, hdom_eq ▸ convex_singleton 0, ?_⟩
    intro x y _ _ hxt hyt t _ _
    have hx0 : x = 0 := by by_contra hne; exact hxt (charIndicator_of_notMem hne)
    have hy0 : y = 0 := by by_contra hne; exact hyt (charIndicator_of_notMem hne)
    subst hx0 hy0; simp [h]
  have hb : ∀ z : ℝ, ∃ xbar : ℝ, proxSetOn h K 1 z = {xbar} ∧
      (1 / 2 : ℝ) • (z - xbar) ∈
        gutierrezSubdiff (innerₗ ℝ) (fun y ↦ h y + charIndicator K y) xbar := by
    intro z; refine ⟨0, ?_, ?_⟩
    · ext y
      rw [mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff, mem_singleton_iff]
      refine ⟨fun hmin ↦ ?_, fun h0 w ↦ ?_⟩
      · have hmin0 := hmin 0; by_contra hy0
        have hy_top : h y = ⊤ := charIndicator_of_notMem (mem_singleton_iff.not.mpr hy0)
        simp only [K, charIndicator_univ, Pi.zero_apply, add_zero, hy_top,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hmin0
        rw [h0_val, zero_add] at hmin0
        exact EReal.coe_ne_top _ hmin0
      · subst h0; by_cases hw : w = 0
        · subst hw; exact le_rfl
        · have hw_top : h w = ⊤ := charIndicator_of_notMem (mem_singleton_iff.not.mpr hw)
          simp only [K, charIndicator_univ, Pi.zero_apply, add_zero, hw_top,
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
    · rw [mem_gutierrezSubdiff_iff]
      refine ⟨by simp [h, K], by simp [h, K], fun y hy ↦ ?_⟩
      by_cases hy0 : y = 0
      · subst hy0; simp [h, K]
      · have hy_top : h y = ⊤ := charIndicator_of_notMem (mem_singleton_iff.not.mpr hy0)
        simp only [K, charIndicator_univ, Pi.zero_apply, add_zero, hy_top, top_le_iff] at hy
        rw [h0_val] at hy
        exact absurd hy EReal.zero_ne_top
  exact ⟨isClosed_univ, convex_univ,
    (lowerSemicontinuous_charIndicator_iff.mpr isClosed_singleton).lowerSemicontinuousOn K,
    hbot, hdom, ha, hb,
    proxConvex_of_stronglyQuasiconvex_gutierrezSubdiff one_pos hbot hdom ha hb⟩

/-- Remark 2.1 (`\label{not:equals}`, first half): `x ↦ Real.sqrt x` is strongly quasiconvex
on `[0, 9]` (and on `[0, 1]`), yet fails to be prox-convex on `[0, 9]` at `β = 1` (and fails to
be prox-convex on `[0, 1]` at `β = 1 / 27`). -/
theorem sqrt_isStronglyQuasiconvex_and_not_isProxConvexOn :
    IsStronglyQuasiconvexERealOn (9 * Real.sqrt 9)⁻¹
        (fun x : ℝ ↦ (Real.sqrt x : EReal)) (Set.Icc 0 9) ∧
      ¬ IsProxConvexOn 1 (fun x : ℝ ↦ (Real.sqrt x : EReal)) (Set.Icc 0 9) ∧
      IsStronglyQuasiconvexERealOn (1 * Real.sqrt 1)⁻¹
        (fun x : ℝ ↦ (Real.sqrt x : EReal)) (Set.Icc 0 1) ∧
      ¬ IsProxConvexOn (1 / 27 : ℝ≥0) (fun x : ℝ ↦ (Real.sqrt x : EReal)) (Set.Icc 0 1) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnot9 : ¬ IsProxConvexOn 1 (fun x : ℝ ↦ (Real.sqrt x : EReal)) (Set.Icc 0 9) := by
    intro hpc; obtain ⟨_, _, _, α, hα, hat⟩ := isProxConvexOn_iff.mp hpc
    set K : Set ℝ := Set.Icc 0 9; set q : ℝ → EReal := fun x ↦ (Real.sqrt x : EReal)
    have hmin4 : (4 : ℝ) ∈ proxSetOn q K 1 (17 / 4) := by
      rw [mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]; intro y
      by_cases hyK : y ∈ K
      · rw [charIndicator_of_mem (⟨by norm_num, by norm_num⟩ : (4 : ℝ) ∈ K),
          charIndicator_of_mem hyK, add_zero, add_zero, dist_eq_norm, dist_eq_norm,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        set t : ℝ := Real.sqrt y
        have hdiff : (t + (17 / 4 - t ^ 2) ^ 2 / (2 * (1 : ℝ≥0))) -
            (Real.sqrt 4 + (17 / 4 - 4) ^ 2 / (2 * (1 : ℝ≥0))) =
            (1 / 2 : ℝ) * (t - 2) ^ 2 * ((t + 2) ^ 2 - 1 / 2) := by rw [hsqrt4]; norm_num; ring
        have hpos_rhs : 0 ≤ (1 / 2 : ℝ) * (t - 2) ^ 2 * ((t + 2) ^ 2 - 1 / 2) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by nlinarith [Real.sqrt_nonneg y])
        rw [Real.sq_sqrt hyK.1] at hdiff; linarith
      · rw [charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    have hzK : (17 / 4 : ℝ) ∈ K := ⟨by norm_num, by norm_num⟩
    have hat' := isProxConvexAtOn_iff.mp hat
    have h0 := (hat'.2.2 hzK).2 hmin4 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ K)
    have h9 := (hat'.2.2 hzK).2 hmin4 (⟨by norm_num, by norm_num⟩ : (9 : ℝ) ∈ K)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h0 h9
    simp only [NNReal.coe_one, div_one, RCLike.inner_apply, conj_trivial,
      Real.sqrt_zero, hsqrt4, hsqrt9] at h0 h9
    linarith
  have hnot1 :
      ¬ IsProxConvexOn (1 / 27 : ℝ≥0) (fun x : ℝ ↦ (Real.sqrt x : EReal)) (Set.Icc 0 1) := by
    intro hpc; obtain ⟨_, _, _, α, hα, hat⟩ := isProxConvexOn_iff.mp hpc
    set K : Set ℝ := Set.Icc 0 1; set q : ℝ → EReal := fun x ↦ (Real.sqrt x : EReal)
    set β : ℝ≥0 := 1 / 27
    have hβ_val : (β : ℝ) = 1 / 27 := by simp [β]
    have hsqrt49 : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
      rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hmin : (4 / 9 : ℝ) ∈ proxSetOn q K β (17 / 36) := by
      rw [mem_proxSetOn_iff_isMinOn (by positivity), isMinOn_univ_iff]; intro y
      by_cases hyK : y ∈ K
      · rw [charIndicator_of_mem (⟨by norm_num, by norm_num⟩ : (4 / 9 : ℝ) ∈ K),
          charIndicator_of_mem hyK, add_zero, add_zero, dist_eq_norm, dist_eq_norm,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        set t : ℝ := Real.sqrt (9 * y)
        have hsy : Real.sqrt y = t / 3 := by
          have hs : Real.sqrt (9 * y) = 3 * Real.sqrt y := by
            rw [Real.sqrt_mul (by norm_num), hsqrt9]
          linarith
        have hy_eq : y = t ^ 2 / 9 := by linarith [Real.sq_sqrt (by linarith [hyK.1] : 0 ≤ 9 * y)]
        have hdiff : (Real.sqrt y + (17 / 36 - y) ^ 2 / (2 * (β : ℝ))) -
            (Real.sqrt (4 / 9) + (17 / 36 - 4 / 9) ^ 2 / (2 * (β : ℝ))) =
            (1 / 6 : ℝ) * (t - 2) ^ 2 * ((t + 2) ^ 2 - 1 / 2) := by
          rw [hsy, hy_eq, hsqrt49, hβ_val]; ring
        have hpos_rhs : 0 ≤ (1 / 6 : ℝ) * (t - 2) ^ 2 * ((t + 2) ^ 2 - 1 / 2) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (by nlinarith [Real.sqrt_nonneg (9 * y)])
        linarith
      · rw [charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    have hzK : (17 / 36 : ℝ) ∈ K := ⟨by norm_num, by norm_num⟩
    have hat' := isProxConvexAtOn_iff.mp hat
    have h0 := (hat'.2.2 hzK).2 hmin (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ K)
    have h1 := (hat'.2.2 hzK).2 hmin (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ K)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h0 h1
    simp only [RCLike.inner_apply, conj_trivial, Real.sqrt_zero, Real.sqrt_one,
      hsqrt49, hβ_val] at h0 h1
    linarith
  exact ⟨sqrt_isStronglyQuasiconvexERealOn_Icc (by norm_num), hnot9,
    sqrt_isStronglyQuasiconvexERealOn_Icc one_pos, hnot1⟩

/-- Remark 2.1 (`\label{not:equals}`, second half): on any nontrivial complete real inner product
space, every constant function is prox-convex globally for every `β > 0`, yet fails `γ`-strong
quasiconvexity for every `γ > 0`. -/
theorem const_isProxConvexOn_and_not_stronglyQuasiconvex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (c : ℝ) {β : ℝ≥0} (hβ : 0 < β) :
    IsProxConvexOn β (fun _ : H ↦ (c : EReal)) Set.univ ∧
      ∀ γ > (0 : ℝ), ¬ IsStronglyQuasiconvexERealOn γ (fun _ : H ↦ (c : EReal)) Set.univ := by
  refine ⟨isProxConvexOn_of_convex_epigraph isClosed_univ convex_univ
    (fun _ ↦ EReal.coe_ne_bot c) ⟨0, mem_univ 0, EReal.coe_ne_top c⟩ ?_
    (continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _) hβ, fun γ hγ hsqc ↦ ?_⟩
  · rw [show {p : H × ℝ | (c : EReal) ≤ (p.2 : EReal)} = Set.univ ×ˢ Set.Ici c by ext p; simp]
    exact convex_univ.prod (convex_Ici c)
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hineq := (isStronglyQuasiconvexERealOn_coe_iff.mp hsqc).2.2
      (mem_univ (0 : H)) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    simp only [max_self, zero_sub, norm_neg] at hineq
    have hdrop : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) * (γ / 2) * ‖v‖ ^ 2 := by positivity
    linarith

end GutierrezAndLemma22

section OperatorCalculusAndLemma23

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Rescaled convex subdifferential inclusion (`\eqref{equa7}`), firm nonexpansiveness of
`proxOn`, and rescaled Moreau envelope evaluation for prox-convex functions. -/
theorem proxOn_sub_mem_subdifferential_rescaled {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z : H} (hz : z ∈ S) :
    z - proxOn h K β z ∈ TauCeti.subdifferential (innerₗ H)
      (fun y ↦ (((β : ℝ) / α : ℝ) : EReal) * (h y + charIndicator K y)) (proxOn h K β z) ∧
    proxSetOn h K (β / ⟨α, hh.alpha_pos.le⟩) z = proxSetOn h K β z ∧
    TauCeti.moreauYosida (fun y ↦ h y + charIndicator K y) (β / ⟨α, hh.alpha_pos.le⟩) z =
      h (proxOn h K β z) + ((α / (2 * (β : ℝ)) * ‖z - proxOn h K β z‖ ^ 2 : ℝ) : EReal) :=
  ⟨hh.sub_mem_subdifferential_rescaled hbot hdom hz (hh.proxOn_mem_proxSetOn hz),
    hh.proxSetOn_div_eq hbot hdom hz, hh.moreauYosida_div_eq hbot hdom hz⟩

/-- Single-valuedness and firm nonexpansiveness of `proxOn` for a prox-convex functional. -/
theorem proxOn_subsingleton_and_firmlyNonexpansive {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) :
    (∀ z ∈ S, (proxSetOn h K β z).Subsingleton) ∧
    (∀ z₁ ∈ S, ∀ z₂ ∈ S,
      ‖proxOn h K β z₁ - proxOn h K β z₂‖ ^ 2 ≤
        ⟪proxOn h K β z₁ - proxOn h K β z₂, z₁ - z₂⟫_ℝ) :=
  ⟨fun _ hz ↦ hh.subsingleton_proxSetOn hbot hdom hz,
   fun _ hz₁ _ hz₂ ↦ hh.norm_proxOn_sub_sq_le_inner hbot hdom hz₁ hz₂⟩

/-- Lemma 2.3 (`\label{lemma1}` / `\eqref{equa6}`): three-point proximal descent inequality for
prox-convex functionals. -/
theorem three_point_prox_descent {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z xbar x : H} (hz : z ∈ S) (hxbar : xbar ∈ proxSetOn h K β z) (hx : x ∈ K)
    (hxt : h x ≠ ⊤) :
    (h xbar).toReal - (h x).toReal ≤
      α / (2 * (β : ℝ)) * (‖z - x‖ ^ 2 - ‖xbar - x‖ ^ 2) :=
  hh.toReal_sub_le_half_norm_sq hbot hdom hz hxbar hx hxt

end OperatorCalculusAndLemma23

end Papers.arxiv_2601_06970
