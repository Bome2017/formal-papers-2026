module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongchan Lee, Ilmun Kim, "A Sharper
   Hoeffding Bound for Weighted Sums of Exchangeable Random Variables", arXiv:2608.04900,
   https://arxiv.org/abs/2608.04900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Two-Level Extremizers for Symmetric Exponential Slice Objectives

This module formalizes the two-level structural reduction for symmetric exponential variational
problems on zero-sum Euclidean sphere sections:

1. **Cubic nodal polynomial and fifth-derivative positivity**: on an order-connected interval
   $I \subseteq \mathbb{R}$, for distinct $x_0, x_1, x_2 \in I$, $p(t) = \prod_{j=0}^2 (t - x_j)$,
   and $h \in C^5(I)$ with $h(x_i) = 0$ and $h^{(5)} > 0$ on $I$, one has
   $\sum_{i=0}^2 h'(x_i) / p'(x_i)^2 > 0$.
2. **Three-coordinate sphere sections**: on $C_{s,q} = \{x \in \mathbb{R}^3 : \sum_i x_i = s,\
   \sum_i x_i^2 = q\}$, $G(x) = A \sum_i e^{x_i} + B \sum_i e^{-x_i}$ ($A, B \ge 0$, $A + B > 0$)
   admits no maximizer with distinct coordinates and attains its maximum for $q \ge s^2 / 3$ at a
   point with at least two equal coordinates.
3. **Hamming-slice log-MGF reduction**: for $1 \le k < N$ and $\rho \ge 0$, the slice log-MGF
   $F_{N,k}(y) = \log(e_k(e^{y_1}, \ldots, e^{y_N}) / \binom{N}{k})$ attains its maximum over
   $\{y \in \mathbb{R}^N : \sum_i y_i = 0,\ \|y\|_2 = \rho\}$ at a vector with at most two distinct
   coordinate values, admitting a canonical centered subset-indicator parameterization.

## Main declarations

- `Papers.arxiv_2608_04900.cubicNodalPoly`, `Papers.arxiv_2608_04900.cubicNodalDeriv`,
  `Papers.arxiv_2608_04900.sum_inv_cubicNodalDeriv_eq_zero`,
  `Papers.arxiv_2608_04900.sum_div_cubicNodalDeriv_eq_zero`,
  `Papers.arxiv_2608_04900.sum_derivWithin_div_cubicNodalDeriv_sq_pos`,
  `Papers.arxiv_2608_04900.sum_deriv_div_cubicNodalDeriv_sq_pos`.
- `Papers.arxiv_2608_04900.sphereSection3`, `Papers.arxiv_2608_04900.symmExpObj`,
  `Papers.arxiv_2608_04900.not_isMaxOn_symmExpObj_of_injective`,
  `Papers.arxiv_2608_04900.eq_coord_of_isMaxOn_symmExpObj`,
  `Papers.arxiv_2608_04900.exists_isMaxOn_symmExpObj_eq_coord`.
- `Papers.arxiv_2608_04900.zeroSumSphere`, `Papers.arxiv_2608_04900.sliceLogMGF`,
  `Papers.arxiv_2608_04900.sliceLogMGF_eq_log_sum_powersetCard`,
  `Papers.arxiv_2608_04900.card_image_le_two_of_isMaxOn_sliceLogMGF`,
  `Papers.arxiv_2608_04900.exists_isMaxOn_sliceLogMGF_card_image_le_two`,
  `Papers.arxiv_2608_04900.exists_two_level_decomp_of_card_image_le_two`.

## Source correspondence

- `\label{lem:algebraic}` (`Arxiv.tex`): `Papers.arxiv_2608_04900.cubicNodalPoly`,
  `Papers.arxiv_2608_04900.cubicNodalDeriv`,
  `Papers.arxiv_2608_04900.sum_derivWithin_div_cubicNodalDeriv_sq_pos`,
  `Papers.arxiv_2608_04900.sum_deriv_div_cubicNodalDeriv_sq_pos`.
- `\label{lem:three-point}` (`Arxiv.tex`): `Papers.arxiv_2608_04900.sphereSection3`,
  `Papers.arxiv_2608_04900.symmExpObj`,
  `Papers.arxiv_2608_04900.sum_inv_cubicNodalDeriv_eq_zero`,
  `Papers.arxiv_2608_04900.sum_div_cubicNodalDeriv_eq_zero`,
  `Papers.arxiv_2608_04900.not_isMaxOn_symmExpObj_of_injective`,
  `Papers.arxiv_2608_04900.eq_coord_of_isMaxOn_symmExpObj`,
  `Papers.arxiv_2608_04900.exists_isMaxOn_symmExpObj_eq_coord`.
- `\label{prop:two-level}` and `\eqref{eq:d-value}` (`Arxiv.tex`):
  `Papers.arxiv_2608_04900.zeroSumSphere`, `Papers.arxiv_2608_04900.sliceLogMGF`,
  `Papers.arxiv_2608_04900.sliceLogMGF_eq_log_sum_powersetCard`,
  `Papers.arxiv_2608_04900.card_image_le_two_of_isMaxOn_sliceLogMGF`,
  `Papers.arxiv_2608_04900.exists_isMaxOn_sliceLogMGF_card_image_le_two`,
  `Papers.arxiv_2608_04900.exists_two_level_decomp_of_card_image_le_two`.
-/

@[expose] public section

noncomputable section

open scoped Finset Topology

namespace Papers.arxiv_2608_04900

/-! ### Cubic nodal polynomials and fifth-derivative positivity -/

/-- The monic cubic nodal polynomial $p(t) = \prod_{j=0}^2 (t - x_j)$ associated with `x`. -/
def cubicNodalPoly (x : Fin 3 → ℝ) (t : ℝ) : ℝ := ∏ j : Fin 3, (t - x j)

theorem cubicNodalPoly_def (x : Fin 3 → ℝ) (t : ℝ) :
    cubicNodalPoly x t = ∏ j : Fin 3, (t - x j) := rfl

/-- The derivative $p'(x_i)$ of `cubicNodalPoly x` evaluated at the $i$-th node $x_i$. -/
def cubicNodalDeriv (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := deriv (cubicNodalPoly x) (x i)

theorem cubicNodalDeriv_def (x : Fin 3 → ℝ) (i : Fin 3) :
    cubicNodalDeriv x i = deriv (cubicNodalPoly x) (x i) := rfl

@[simp]
theorem cubicNodalDeriv_eq_prod_erase (x : Fin 3 → ℝ) (i : Fin 3) :
    cubicNodalDeriv x i = ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  rw [cubicNodalDeriv_def]
  let g : ℝ → ℝ := fun t ↦ ∏ j ∈ Finset.univ.erase i, (t - x j)
  have hpoly : cubicNodalPoly x = fun t ↦ (t - x i) * g t := funext fun t ↦
    (Finset.mul_prod_erase Finset.univ (fun j ↦ t - x j) (Finset.mem_univ i)).symm
  have hg : DifferentiableAt ℝ g (x i) := by fun_prop
  rw [hpoly, (((hasDerivAt_id' (x i)).sub_const (x i)).fun_mul hg.hasDerivAt).deriv]
  simp [g]

/-- For pairwise distinct nodes `x : Fin 3 → ℝ`, every nodal derivative $p'(x_i)$ is nonzero. -/
theorem cubicNodalDeriv_ne_zero {x : Fin 3 → ℝ} (hx : Function.Injective x) (i : Fin 3) :
    cubicNodalDeriv x i ≠ 0 := by
  rw [cubicNodalDeriv_eq_prod_erase]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hj).symm)

private lemma prod_erase_fin_three (f : Fin 3 → ℝ) :
    (∏ j ∈ Finset.univ.erase (0 : Fin 3), f j) = f 1 * f 2 ∧
    (∏ j ∈ Finset.univ.erase (1 : Fin 3), f j) = f 0 * f 2 ∧
    (∏ j ∈ Finset.univ.erase (2 : Fin 3), f j) = f 0 * f 1 :=
  ⟨by rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)],
   by rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)],
   by rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]⟩

/-- For pairwise distinct nodes $x_0, x_1, x_2 \in \mathbb{R}$, $\sum_{i=0}^2 1 / p'(x_i) = 0$. -/
theorem sum_inv_cubicNodalDeriv_eq_zero {x : Fin 3 → ℝ} (hx : Function.Injective x) :
    ∑ i : Fin 3, (cubicNodalDeriv x i)⁻¹ = 0 := by
  rw [Fin.sum_univ_three]; simp only [cubicNodalDeriv_eq_prod_erase, (prod_erase_fin_three _).1,
    (prod_erase_fin_three _).2.1, (prod_erase_fin_three _).2.2]
  have hne : ∀ i j : Fin 3, i ≠ j → x i - x j ≠ 0 := fun i j h ↦ sub_ne_zero.mpr (hx.ne h)
  have := hne 0 1 (by decide); have := hne 1 0 (by decide); have := hne 0 2 (by decide)
  have := hne 2 0 (by decide); have := hne 1 2 (by decide); have := hne 2 1 (by decide)
  field_simp; ring

/-- For pairwise distinct nodes $x_0, x_1, x_2 \in \mathbb{R}$, $\sum_{i=0}^2 x_i / p'(x_i) = 0$. -/
theorem sum_div_cubicNodalDeriv_eq_zero {x : Fin 3 → ℝ} (hx : Function.Injective x) :
    ∑ i : Fin 3, x i / cubicNodalDeriv x i = 0 := by
  rw [Fin.sum_univ_three]; simp only [cubicNodalDeriv_eq_prod_erase, (prod_erase_fin_three _).1,
    (prod_erase_fin_three _).2.1, (prod_erase_fin_three _).2.2]
  have hne : ∀ i j : Fin 3, i ≠ j → x i - x j ≠ 0 := fun i j h ↦ sub_ne_zero.mpr (hx.ne h)
  have := hne 0 1 (by decide); have := hne 1 0 (by decide); have := hne 0 2 (by decide)
  have := hne 2 0 (by decide); have := hne 1 2 (by decide); have := hne 2 1 (by decide)
  field_simp; ring

private lemma uniqueDiffOn_of_ordConnected_two_pts {I : Set ℝ} (hI : I.OrdConnected)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ I) (hy₂ : y₂ ∈ I) (hne : y₁ ≠ y₂) : UniqueDiffOn ℝ I := fun t ht ↦ by
  by_cases hty₁ : y₁ = t
  · subst hty₁
    exact (uniqueDiffOn_uIcc hne.symm y₁ Set.right_mem_uIcc).mono (hI.uIcc_subset hy₂ hy₁)
  · exact (uniqueDiffOn_uIcc hty₁ t Set.right_mem_uIcc).mono (hI.uIcc_subset hy₁ ht)

private def hermiteQuintic (x d : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, d i * ((t - x i) * (∏ j ∈ Finset.univ.erase i, (t - x j)) ^ 2 /
    cubicNodalDeriv x i ^ 2)

private lemma contDiff_five_hermiteQuintic (x d : Fin 3 → ℝ) :
    ContDiff ℝ 5 (hermiteQuintic x d) := by unfold hermiteQuintic; fun_prop

private lemma hermiteQuintic_apply_node (x d : Fin 3 → ℝ) (m : Fin 3) :
    hermiteQuintic x d (x m) = 0 := by
  unfold hermiteQuintic; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hmi : m = i
  · subst hmi; simp
  · have hm : m ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩
    simp [Finset.prod_eq_zero hm (f := fun j ↦ x m - x j) (sub_self (x m))]

private lemma hasDerivAt_hermiteQuintic_node {x : Fin 3 → ℝ} (hx : Function.Injective x)
    (d : Fin 3 → ℝ) (m : Fin 3) : HasDerivAt (hermiteQuintic x d) (d m) (x m) := by
  unfold hermiteQuintic
  have hterm : ∀ i : Fin 3,
      HasDerivAt (fun t ↦ d i * ((t - x i) * (∏ j ∈ Finset.univ.erase i, (t - x j)) ^ 2 /
        cubicNodalDeriv x i ^ 2)) (if i = m then d m else 0) (x m) := by
    intro i
    let p : ℝ → ℝ := fun t ↦ ∏ j ∈ Finset.univ.erase i, (t - x j)
    have hp : DifferentiableAt ℝ p (x m) := by fun_prop
    have hp2 : HasDerivAt (fun t ↦ p t ^ 2) (2 * p (x m) * deriv p (x m)) (x m) :=
      (hp.hasDerivAt.fun_pow 2).congr_deriv (by ring)
    have hlin : HasDerivAt (fun t ↦ t - x i) 1 (x m) := (hasDerivAt_id' (x m)).sub_const (x i)
    refine (((hlin.fun_mul hp2).div_const (cubicNodalDeriv x i ^ 2)).const_mul (d i)).congr_deriv ?_
    by_cases him : i = m
    · subst him
      have hc : (∏ j ∈ Finset.univ.erase i, (x i - x j)) ^ 2 ≠ 0 := by
        rw [← cubicNodalDeriv_eq_prod_erase]; exact pow_ne_zero 2 (cubicNodalDeriv_ne_zero hx i)
      simp only [p, cubicNodalDeriv_eq_prod_erase, sub_self, zero_mul, add_zero, one_mul,
        ↓reduceIte, div_self hc, mul_one]
    · have hm : m ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm him, Finset.mem_univ m⟩
      have hpm : p (x m) = 0 := Finset.prod_eq_zero hm (sub_self (x m))
      simp [him, hpm]
  simpa using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun i _ ↦ hterm i

private lemma iteratedDeriv_five_monicQuintic (a b c t : ℝ) :
    iteratedDeriv 5 (fun s ↦ (s - a) * ((s - b) * (s - c)) ^ 2) t = 120 := by
  let c₄ : ℝ := -(a + 2 * b + 2 * c); let c₃ : ℝ := 2 * a * (b + c) + (b + c) ^ 2 + 2 * b * c
  let c₂ : ℝ := -(a * (b + c) ^ 2 + 2 * a * b * c + 2 * b * c * (b + c))
  let c₁ : ℝ := 2 * a * b * c * (b + c) + b ^ 2 * c ^ 2; let c₀ : ℝ := -a * b ^ 2 * c ^ 2
  let P₀ : ℝ → ℝ := fun s ↦ s ^ 5 + c₄ * s ^ 4 + c₃ * s ^ 3 + c₂ * s ^ 2 + c₁ * s + c₀
  let P₁ : ℝ → ℝ := fun s ↦ 5 * s ^ 4 + 4 * c₄ * s ^ 3 + 3 * c₃ * s ^ 2 + 2 * c₂ * s + c₁
  let P₂ : ℝ → ℝ := fun s ↦ 20 * s ^ 3 + 12 * c₄ * s ^ 2 + 6 * c₃ * s + 2 * c₂
  let P₃ : ℝ → ℝ := fun s ↦ 60 * s ^ 2 + 24 * c₄ * s + 6 * c₃
  let P₄ : ℝ → ℝ := fun s ↦ 120 * s + 24 * c₄
  have hP : (fun s ↦ (s - a) * ((s - b) * (s - c)) ^ 2) = P₀ := by
    ext s; simp only [P₀, c₄, c₃, c₂, c₁, c₀]; ring
  have hd₀ : deriv P₀ = P₁ := funext fun s ↦ HasDerivAt.deriv <|
    ((((((hasDerivAt_pow 5 s).fun_add ((hasDerivAt_pow 4 s).const_mul c₄)).fun_add
      ((hasDerivAt_pow 3 s).const_mul c₃)).fun_add ((hasDerivAt_pow 2 s).const_mul c₂)).fun_add
      ((hasDerivAt_id' s).const_mul c₁)).add_const c₀).congr_deriv (by simp only [P₁]; ring)
  have hd₁ : deriv P₁ = P₂ := funext fun s ↦ HasDerivAt.deriv <|
    ((((((hasDerivAt_pow 4 s).const_mul 5).fun_add
      ((hasDerivAt_pow 3 s).const_mul (4 * c₄))).fun_add
      ((hasDerivAt_pow 2 s).const_mul (3 * c₃))).fun_add
      ((hasDerivAt_id' s).const_mul (2 * c₂))).add_const c₁).congr_deriv (by simp only [P₂]; ring)
  have hd₂ : deriv P₂ = P₃ := funext fun s ↦ HasDerivAt.deriv <|
    (((((hasDerivAt_pow 3 s).const_mul 20).fun_add
      ((hasDerivAt_pow 2 s).const_mul (12 * c₄))).fun_add
      ((hasDerivAt_id' s).const_mul (6 * c₃))).add_const (2 * c₂)).congr_deriv
      (by simp only [P₃]; ring)
  have hd₃ : deriv P₃ = P₄ := funext fun s ↦ HasDerivAt.deriv <|
    ((((hasDerivAt_pow 2 s).const_mul 60).fun_add
      ((hasDerivAt_id' s).const_mul (24 * c₄))).add_const (6 * c₃)).congr_deriv
      (by simp only [P₄]; ring)
  have hd₄ : deriv P₄ = fun _ ↦ 120 := funext fun s ↦ HasDerivAt.deriv <|
    (((hasDerivAt_id' s).const_mul (120 : ℝ)).add_const (24 * c₄)).congr_deriv (by ring)
  rw [hP, iteratedDeriv_eq_iterate]; simp [Function.comp_def, hd₀, hd₁, hd₂, hd₃, hd₄]

private lemma iteratedDeriv_five_hermiteQuintic (x d : Fin 3 → ℝ) (t : ℝ) :
    iteratedDeriv 5 (hermiteQuintic x d) t = 120 * ∑ i : Fin 3, d i / cubicNodalDeriv x i ^ 2 := by
  unfold hermiteQuintic
  have hsum : iteratedDeriv 5 (fun s ↦ ∑ i : Fin 3,
      d i * ((s - x i) * (∏ j ∈ Finset.univ.erase i, (s - x j)) ^ 2 / cubicNodalDeriv x i ^ 2)) t =
      ∑ i : Fin 3, iteratedDeriv 5 (fun s ↦ d i * ((s - x i) *
        (∏ j ∈ Finset.univ.erase i, (s - x j)) ^ 2 / cubicNodalDeriv x i ^ 2)) t := by
    simpa only [iteratedDerivWithin_univ] using
      iteratedDerivWithin_fun_sum (Set.mem_univ t) uniqueDiffOn_univ fun i _ ↦ by fun_prop
  rw [hsum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfactor : (fun s ↦ d i * ((s - x i) * (∏ j ∈ Finset.univ.erase i, (s - x j)) ^ 2 /
      cubicNodalDeriv x i ^ 2)) = fun s ↦ (d i / cubicNodalDeriv x i ^ 2) *
        ((s - x i) * (∏ j ∈ Finset.univ.erase i, (s - x j)) ^ 2) := funext fun _ ↦ by ring
  rw [hfactor, iteratedDeriv_const_mul_field]
  have hquint : iteratedDeriv 5 (fun s ↦ (s - x i) *
      (∏ j ∈ Finset.univ.erase i, (s - x j)) ^ 2) t = 120 := by
    fin_cases i
    · simp_rw [Fin.zero_eta, (prod_erase_fin_three _).1]
      exact iteratedDeriv_five_monicQuintic (x 0) (x 1) (x 2) t
    · simp_rw [Fin.mk_one, (prod_erase_fin_three _).2.1]
      exact iteratedDeriv_five_monicQuintic (x 1) (x 0) (x 2) t
    · simp_rw [Fin.reduceFinMk, (prod_erase_fin_three _).2.2]
      exact iteratedDeriv_five_monicQuintic (x 2) (x 0) (x 1) t
  rw [hquint]; ring

private lemma rolle_iteratedDerivWithin {I : Set ℝ} (hI : I.OrdConnected) (uI : UniqueDiffOn ℝ I)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 5 g I) (m : ℕ) (hm : m < 5) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a < b) (hza : iteratedDerivWithin m g I a = 0) (hzb : iteratedDerivWithin m g I b = 0) :
    ∃ ξ ∈ I, (a < ξ ∧ ξ < b) ∧ iteratedDerivWithin (m + 1) g I ξ = 0 := by
  have hsub : Set.Icc a b ⊆ I := hI.out ha hb
  have hcont : ContinuousOn (iteratedDerivWithin m g I) (Set.Icc a b) :=
    (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hm.le) uI).mono hsub
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (iteratedDerivWithin m g I) (iteratedDerivWithin (m + 1) g I t) t := fun t ht ↦ by
    rw [iteratedDerivWithin_succ]
    exact (hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm) uI t
      (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt.hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
  obtain ⟨ξ, hξ, hz⟩ := exists_hasDerivAt_eq_zero hab hcont (hza.trans hzb.symm) hderiv
  exact ⟨ξ, hsub (Set.Ioo_subset_Icc_self hξ), hξ, hz⟩

/-- Let $I \subseteq \mathbb{R}$ be an order-connected interval, let $h \in C^5(I)$, and let
$x_0, x_1, x_2 \in I$ be pairwise distinct with cubic nodal polynomial
$p(t) = \prod_{j=0}^2 (t - x_j)$. If $h(x_i) = 0$ for each $i$ and the fifth derivative of $h$
within $I$ is strictly positive throughout $I$, then $\sum_{i=0}^2 h'(x_i) / p'(x_i)^2 > 0$. -/
theorem sum_derivWithin_div_cubicNodalDeriv_sq_pos
    {I : Set ℝ} (hI : I.OrdConnected) {h : ℝ → ℝ} (hh : ContDiffOn ℝ 5 h I)
    {x : Fin 3 → ℝ} (hx_mem : ∀ i, x i ∈ I) (hx_inj : Function.Injective x)
    (hh_zero : ∀ i, h (x i) = 0)
    (hh5 : ∀ t ∈ I, 0 < iteratedDerivWithin 5 h I t) :
    0 < ∑ i : Fin 3, derivWithin h I (x i) / cubicNodalDeriv x i ^ 2 := by
  have uI : UniqueDiffOn ℝ I :=
    uniqueDiffOn_of_ordConnected_two_pts hI (hx_mem 0) (hx_mem 1) (hx_inj.ne (by decide))
  let d : Fin 3 → ℝ := fun i ↦ derivWithin h I (x i)
  let H : ℝ → ℝ := hermiteQuintic x d; let g : ℝ → ℝ := h - H
  have hH : ContDiff ℝ 5 H := contDiff_five_hermiteQuintic x d
  have hg : ContDiffOn ℝ 5 g I := hh.sub hH.contDiffOn
  have hg0 : ∀ i, iteratedDerivWithin 0 g I (x i) = 0 := fun i ↦ by
    simp [g, H, hh_zero i, hermiteQuintic_apply_node]
  have hg1 : ∀ i, iteratedDerivWithin 1 g I (x i) = 0 := fun i ↦ by
    rw [iteratedDerivWithin_one]
    have hdh : HasDerivWithinAt h (d i) I (x i) :=
      (hh.differentiableOn (by norm_num) (x i) (hx_mem i)).hasDerivWithinAt
    have hdH : HasDerivWithinAt H (d i) I (x i) :=
      (hasDerivAt_hermiteQuintic_node hx_inj d i).hasDerivWithinAt
    simpa [g] using (hdh.sub hdH).derivWithin (uI (x i) (hx_mem i))
  let σ := Tuple.sort x
  have hsm : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx_inj.comp σ.injective)
  have ha : x (σ 0) ∈ I := hx_mem (σ 0); have hb : x (σ 1) ∈ I := hx_mem (σ 1)
  have hc : x (σ 2) ∈ I := hx_mem (σ 2)
  have hab : x (σ 0) < x (σ 1) := hsm (by decide : (0 : Fin 3) < 1)
  have hbc : x (σ 1) < x (σ 2) := hsm (by decide : (1 : Fin 3) < 2)
  let R := rolle_iteratedDerivWithin hI uI hg
  obtain ⟨ξ₁, hξ₁I, hξ₁, hzξ₁⟩ := R 0 (by omega) ha hb hab (hg0 (σ 0)) (hg0 (σ 1))
  obtain ⟨ξ₂, hξ₂I, hξ₂, hzξ₂⟩ := R 0 (by omega) hb hc hbc (hg0 (σ 1)) (hg0 (σ 2))
  obtain ⟨η₁, hη₁I, hη₁, hzη₁⟩ := R 1 (by omega) ha hξ₁I hξ₁.1 (hg1 (σ 0)) hzξ₁
  obtain ⟨η₂, hη₂I, hη₂, hzη₂⟩ := R 1 (by omega) hξ₁I hb hξ₁.2 hzξ₁ (hg1 (σ 1))
  obtain ⟨η₃, hη₃I, hη₃, hzη₃⟩ := R 1 (by omega) hb hξ₂I hξ₂.1 (hg1 (σ 1)) hzξ₂
  obtain ⟨η₄, hη₄I, hη₄, hzη₄⟩ := R 1 (by omega) hξ₂I hc hξ₂.2 hzξ₂ (hg1 (σ 2))
  obtain ⟨ζ₁, hζ₁I, hζ₁, hzζ₁⟩ := R 2 (by omega) hη₁I hη₂I (hη₁.2.trans hη₂.1) hzη₁ hzη₂
  obtain ⟨ζ₂, hζ₂I, hζ₂, hzζ₂⟩ := R 2 (by omega) hη₂I hη₃I (hη₂.2.trans hη₃.1) hzη₂ hzη₃
  obtain ⟨ζ₃, hζ₃I, hζ₃, hzζ₃⟩ := R 2 (by omega) hη₃I hη₄I (hη₃.2.trans hη₄.1) hzη₃ hzη₄
  obtain ⟨ω₁, hω₁I, hω₁, hzω₁⟩ := R 3 (by omega) hζ₁I hζ₂I (hζ₁.2.trans hζ₂.1) hzζ₁ hzζ₂
  obtain ⟨ω₂, hω₂I, hω₂, hzω₂⟩ := R 3 (by omega) hζ₂I hζ₃I (hζ₂.2.trans hζ₃.1) hzζ₂ hzζ₃
  obtain ⟨ξ, hξI, _, hzξ⟩ := R 4 (by omega) hω₁I hω₂I (hω₁.2.trans hω₂.1) hzω₁ hzω₂
  have hsub5 : iteratedDerivWithin 5 g I ξ =
      iteratedDerivWithin 5 h I ξ - iteratedDerivWithin 5 H I ξ :=
    iteratedDerivWithin_sub hξI uI (hh ξ hξI) hH.contDiffAt.contDiffWithinAt
  have hH5 : iteratedDerivWithin 5 H I ξ = 120 * ∑ i : Fin 3, d i / cubicNodalDeriv x i ^ 2 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv uI hH.contDiffAt hξI]
    exact iteratedDeriv_five_hermiteQuintic x d ξ
  have hpos5 : 0 < iteratedDerivWithin 5 h I ξ := hh5 ξ hξI
  linarith

/-- Specialization of `sum_derivWithin_div_cubicNodalDeriv_sq_pos` to functions
$h \in C^5(\mathbb{R})$ defined on the entire real line. -/
theorem sum_deriv_div_cubicNodalDeriv_sq_pos
    {h : ℝ → ℝ} (hh : ContDiff ℝ 5 h) {x : Fin 3 → ℝ} (hx_inj : Function.Injective x)
    (hh_zero : ∀ i, h (x i) = 0) (hh5 : ∀ t, 0 < iteratedDeriv 5 h t) :
    0 < ∑ i : Fin 3, deriv h (x i) / cubicNodalDeriv x i ^ 2 := by
  have hmain := sum_derivWithin_div_cubicNodalDeriv_sq_pos Set.ordConnected_univ hh.contDiffOn
    (fun _ ↦ Set.mem_univ _) hx_inj hh_zero fun t _ ↦ by
      rw [iteratedDerivWithin_univ]; exact hh5 t
  simpa only [derivWithin_univ] using hmain

/-! ### Three-coordinate sphere sections and symmetric exponential objectives -/

/-- The three-coordinate sphere section
$C_{s,q} = \{x \in \mathbb{R}^3 : \sum_{i=0}^2 x_i = s,\ \sum_{i=0}^2 x_i^2 = q\}$. -/
def sphereSection3 (s q : ℝ) : Set (Fin 3 → ℝ) :=
  {x | (∑ i : Fin 3, x i) = s ∧ (∑ i : Fin 3, x i ^ 2) = q}

theorem sphereSection3_def (s q : ℝ) :
    sphereSection3 s q = {x | (∑ i : Fin 3, x i) = s ∧ (∑ i : Fin 3, x i ^ 2) = q} := rfl

@[simp, grind =]
theorem mem_sphereSection3_iff {s q : ℝ} {x : Fin 3 → ℝ} :
    x ∈ sphereSection3 s q ↔ (∑ i : Fin 3, x i) = s ∧ (∑ i : Fin 3, x i ^ 2) = q := Iff.rfl

/-- The symmetric exponential objective
$G(x) = A \sum_{i=0}^2 e^{x_i} + B \sum_{i=0}^2 e^{-x_i}$ on $\mathbb{R}^3$. -/
def symmExpObj (A B : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  A * (∑ i : Fin 3, Real.exp (x i)) + B * (∑ i : Fin 3, Real.exp (-x i))

theorem symmExpObj_def (A B : ℝ) (x : Fin 3 → ℝ) :
    symmExpObj A B x = A * (∑ i : Fin 3, Real.exp (x i)) + B * (∑ i : Fin 3, Real.exp (-x i)) :=
  rfl

/-- Every three-coordinate sphere section $C_{s,q}$ is compact. -/
theorem isCompact_sphereSection3 (s q : ℝ) : IsCompact (sphereSection3 s q) := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨Real.sqrt (max q 0), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i ↦ Real.abs_le_sqrt (((Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j))
    (Finset.mem_univ i)).trans hx.2.le).trans (le_max_left q 0))

/-- The sphere section $C_{s,q}$ is nonempty whenever $s^2 / 3 \le q$. -/
theorem nonempty_sphereSection3 {s q : ℝ} (hq : s ^ 2 / 3 ≤ q) :
    (sphereSection3 s q).Nonempty := by
  let δ : ℝ := Real.sqrt ((q - s ^ 2 / 3) / 6)
  have hδ_sq : δ ^ 2 = (q - s ^ 2 / 3) / 6 := Real.sq_sqrt (by linarith)
  refine ⟨![s / 3 + δ, s / 3 + δ, s / 3 - 2 * δ], ?_⟩
  rw [mem_sphereSection3_iff, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by ring, by linear_combination 6 * hδ_sq⟩

private lemma second_deriv_nonpos_of_isLocalMax {F F' : ℝ → ℝ} {L : ℝ} (hmax : IsLocalMax F 0)
    (hF' : ∀ᶠ ε in 𝓝 0, HasDerivAt F (F' ε) ε) (hF'0 : F' 0 = 0) (hF'' : HasDerivAt F' L 0) :
    L ≤ 0 := by
  by_contra! hL
  have hpos_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F' t := by
    have htend_gt : Filter.Tendsto (slope F' 0) (𝓝[>] 0) (𝓝 L) :=
      (hasDerivAt_iff_tendsto_slope.mp hF'').mono_left
        (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
    filter_upwards [htend_gt.eventually (Ioi_mem_nhds hL), self_mem_nhdsWithin] with t ht ht_pos
    rw [slope_def_field, hF'0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht_pos).mp ht
  rw [eventually_nhdsWithin_iff] at hpos_slope
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hmax.and (hF'.and hpos_slope))
  let t₁ : ℝ := δ / 2; have ht₁_pos : 0 < t₁ := half_pos hδ_pos
  have hsub : ∀ t ∈ Set.Icc 0 t₁, dist t 0 < δ := fun t ht ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt (half_lt_self hδ_pos)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' ht₁_pos
    (fun t ht ↦ (hδ (hsub t ht)).2.1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hδ (hsub t (Set.Ioo_subset_Icc_self ht))).2.1)
  have hFc_pos : 0 < F' c := (hδ (hsub c (Set.Ioo_subset_Icc_self hc))).2.2 hc.1
  have hFt₁_le : F t₁ ≤ F 0 := (hδ (hsub t₁ ⟨ht₁_pos.le, le_rfl⟩)).1
  rw [hslope, sub_zero] at hFc_pos
  have := (div_pos_iff_of_pos_right ht₁_pos).mp hFc_pos; linarith

private lemma iteratedDeriv_five_symmExpAux (A B α β t : ℝ) :
    iteratedDeriv 5 (fun s ↦ A * Real.exp s - B * Real.exp (-s) - α - β * s) t =
      A * Real.exp t + B * Real.exp (-t) := by
  let g₀ : ℝ → ℝ := fun s ↦ A * Real.exp s - B * Real.exp (-s) - α - β * s
  let g₁ : ℝ → ℝ := fun s ↦ A * Real.exp s + B * Real.exp (-s) - β
  let g₂ : ℝ → ℝ := fun s ↦ A * Real.exp s - B * Real.exp (-s)
  let g₃ : ℝ → ℝ := fun s ↦ A * Real.exp s + B * Real.exp (-s)
  have hexp_neg : ∀ s, HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-s)) s := fun s ↦
    (hasDerivAt_id' s).fun_neg.exp.congr_deriv (by ring)
  have hd₀ : deriv g₀ = g₁ := funext fun s ↦ HasDerivAt.deriv <|
    (((((Real.hasDerivAt_exp s).const_mul A).fun_sub ((hexp_neg s).const_mul B)).sub_const α
      |>.fun_sub ((hasDerivAt_id' s).const_mul β))).congr_deriv (by simp only [g₁]; ring)
  have hd₁ : deriv g₁ = g₂ := funext fun s ↦ HasDerivAt.deriv <|
    ((((Real.hasDerivAt_exp s).const_mul A).fun_add
      ((hexp_neg s).const_mul B)).sub_const β).congr_deriv (by simp only [g₂]; ring)
  have hd₂ : deriv g₂ = g₃ := funext fun s ↦ HasDerivAt.deriv <|
    (((Real.hasDerivAt_exp s).const_mul A).fun_sub ((hexp_neg s).const_mul B)).congr_deriv
      (by simp only [g₃]; ring)
  have hd₃ : deriv g₃ = g₂ := funext fun s ↦ HasDerivAt.deriv <|
    (((Real.hasDerivAt_exp s).const_mul A).fun_add ((hexp_neg s).const_mul B)).congr_deriv
      (by simp only [g₂]; ring)
  change iteratedDeriv 5 g₀ t = g₃ t; rw [iteratedDeriv_eq_iterate]
  simp [Function.comp_def, hd₀, hd₁, hd₂, hd₃]

private lemma exists_local_curve_sphereSection3 {s q : ℝ} {x η : Fin 3 → ℝ}
    (hx : x ∈ sphereSection3 s q) (hx_inj : Function.Injective x)
    (hη_sum : η 0 + η 1 + η 2 = 0) (hη_xsum : x 0 * η 0 + x 1 * η 1 + x 2 * η 2 = 0) :
    ∃ (u v z u' v' : ℝ → ℝ) (R₂ : ℝ),
      u 0 = x 0 ∧ v 0 = x 1 ∧ z 0 = x 2 ∧ u' 0 = η 0 ∧ v' 0 = η 1 ∧
      (∀ᶠ ε in 𝓝 0, ![u ε, v ε, z ε] ∈ sphereSection3 s q ∧
        HasDerivAt u (u' ε) ε ∧ HasDerivAt v (v' ε) ε ∧ HasDerivAt z (η 2) ε) ∧
      HasDerivAt u' (R₂ / 2) 0 ∧ HasDerivAt v' (-R₂ / 2) 0 ∧
      (η 0 ^ 2 + x 0 * (R₂ / 2)) + (η 1 ^ 2 + x 1 * (-R₂ / 2)) + η 2 ^ 2 = 0 := by
  rcases hx with ⟨hx_sum, hx_sq⟩; rw [Fin.sum_univ_three] at hx_sum hx_sq
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (by decide))
  let z : ℝ → ℝ := fun ε ↦ x 2 + ε * η 2; let S : ℝ → ℝ := fun ε ↦ s - z ε
  let Q : ℝ → ℝ := fun ε ↦ q - z ε ^ 2; let D : ℝ → ℝ := fun ε ↦ 2 * Q ε - S ε ^ 2
  have hD0 : D 0 = (x 0 - x 1) ^ 2 := by
    simp only [D, Q, S, z, zero_mul, add_zero, ← hx_sq, ← hx_sum]; ring
  have hD0_pos : 0 < D 0 := hD0 ▸ sq_pos_of_ne_zero h01
  let sgn : ℝ := if x 1 ≤ x 0 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let r : ℝ → ℝ := fun ε ↦ sgn * Real.sqrt (D ε)
  have hr0 : r 0 = x 0 - x 1 := by
    simp only [r, hD0, Real.sqrt_sq_eq_abs, sgn]; split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), one_mul]
    · rw [abs_of_neg (sub_lt_zero.mpr (lt_of_not_ge hle))]; ring
  let u : ℝ → ℝ := fun ε ↦ (S ε + r ε) / 2; let v : ℝ → ℝ := fun ε ↦ (S ε - r ε) / 2
  have hu0 : u 0 = x 0 := by simp only [u, S, z, zero_mul, add_zero, hr0, ← hx_sum]; ring
  have hv0 : v 0 = x 1 := by simp only [v, S, z, zero_mul, add_zero, hr0, ← hx_sum]; ring
  have hz0 : z 0 = x 2 := by simp [z]
  have hz_d : ∀ ε, HasDerivAt z (η 2) ε := fun ε ↦
    (((hasDerivAt_id' ε).mul_const (η 2)).const_add (x 2)).congr_deriv (by ring)
  let D' : ℝ → ℝ := fun ε ↦ (-4 * z ε + 2 * S ε) * η 2
  have hD_deriv : ∀ ε, HasDerivAt D (D' ε) ε := fun ε ↦ by
    have hQ_d : HasDerivAt Q (-2 * z ε * η 2) ε :=
      (((hz_d ε).fun_pow 2).const_sub q).congr_deriv (by ring)
    exact ((hQ_d.const_mul 2).fun_sub (((hz_d ε).const_sub s).fun_pow 2)).congr_deriv
      (by simp only [D']; ring)
  let r' : ℝ → ℝ := fun ε ↦ sgn * (D' ε / (2 * Real.sqrt (D ε)))
  let u' : ℝ → ℝ := fun ε ↦ (-η 2 + r' ε) / 2; let v' : ℝ → ℝ := fun ε ↦ (-η 2 - r' ε) / 2
  have hr_deriv : ∀ ε, 0 < D ε → HasDerivAt r (r' ε) ε := fun ε hDε ↦
    ((hD_deriv ε).sqrt hDε.ne').const_mul sgn
  have hu_deriv : ∀ ε, 0 < D ε → HasDerivAt u (u' ε) ε := fun ε hDε ↦
    (((hz_d ε).const_sub s).fun_add (hr_deriv ε hDε)).div_const 2
  have hv_deriv : ∀ ε, 0 < D ε → HasDerivAt v (v' ε) ε := fun ε hDε ↦
    (((hz_d ε).const_sub s).fun_sub (hr_deriv ε hDε)).div_const 2
  have hr'0 : r' 0 = η 0 - η 1 := by
    have hD'0 : D' 0 = 2 * (x 0 - x 1) * (η 0 - η 1) := by
      simp only [D', S, z, zero_mul, add_zero, ← hx_sum]
      linear_combination -4 * hη_xsum + 2 * (x 0 + x 1) * hη_sum
    have hsqrt_ne : Real.sqrt (D 0) ≠ 0 := (Real.sqrt_pos.mpr hD0_pos).ne'
    have hsgn_sqrt : sgn * (x 0 - x 1) = Real.sqrt (D 0) :=
      (by rw [← hr0]; ring : sgn * (x 0 - x 1) = sgn ^ 2 * Real.sqrt (D 0)).trans
        (by rw [hsgn_sq, one_mul])
    exact (by simp only [r', hD'0]; ring :
      r' 0 = (sgn * (x 0 - x 1)) / Real.sqrt (D 0) * (η 0 - η 1)).trans
      (by rw [hsgn_sqrt, div_self hsqrt_ne, one_mul])
  have hu'0 : u' 0 = η 0 := by simp only [u', hr'0]; linarith
  have hv'0 : v' 0 = η 1 := by simp only [v', hr'0]; linarith
  have hD_nhds : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < D ε :=
    (hD_deriv 0).continuousAt.eventually (Ioi_mem_nhds hD0_pos)
  have hD'_d0 : HasDerivAt D' (-6 * η 2 ^ 2) 0 :=
    ((((hz_d 0).const_mul (-4)).fun_add (((hz_d 0).const_sub s).const_mul 2)).mul_const
      (η 2)).congr_deriv (by ring)
  have hden_ne : 2 * Real.sqrt (D 0) ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hD0_pos).ne'
  have hr'_diff : DifferentiableAt ℝ r' 0 :=
    ((hD'_d0.div (((hD_deriv 0).sqrt hD0_pos.ne').const_mul 2) hden_ne).const_mul
      sgn).differentiableAt
  let R₂ : ℝ := deriv r' 0
  have hu'_d0 : HasDerivAt u' (R₂ / 2) 0 := (hr'_diff.hasDerivAt.const_add (-η 2)).div_const 2
  have hv'_d0 : HasDerivAt v' (-R₂ / 2) 0 :=
    ((hr'_diff.hasDerivAt.const_sub (-η 2)).div_const 2).congr_deriv (by ring)
  have horth_ev : (fun ε ↦ u ε * u' ε + v ε * v' ε + z ε * η 2) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hD_nhds] with ε hDε
    have hsqrt_ne : Real.sqrt (D ε) ≠ 0 := (Real.sqrt_pos.mpr hDε).ne'
    have hrr' : r ε * r' ε = D' ε / 2 :=
      (by simp only [r, r']; ring :
        r ε * r' ε = sgn ^ 2 * (Real.sqrt (D ε) * (D' ε / (2 * Real.sqrt (D ε))))).trans
        (by rw [hsgn_sq, one_mul]; field_simp [hsqrt_ne])
    exact (by simp only [u, v, u', v']; ring :
      u ε * u' ε + v ε * v' ε + z ε * η 2 = (-S ε * η 2 + r ε * r' ε) / 2 + z ε * η 2).trans
      (by rw [hrr']; simp only [D', S]; ring)
  have horth_d0 : HasDerivAt (fun ε ↦ u ε * u' ε + v ε * v' ε + z ε * η 2)
      ((η 0 ^ 2 + x 0 * (R₂ / 2)) + (η 1 ^ 2 + x 1 * (-R₂ / 2)) + η 2 ^ 2) 0 :=
    ((((hu_deriv 0 hD0_pos).fun_mul hu'_d0).fun_add
      ((hv_deriv 0 hD0_pos).fun_mul hv'_d0)).fun_add
      ((hz_d 0).mul_const (η 2))).congr_deriv (by simp only [hu0, hv0, hu'0, hv'0]; ring)
  have horth_id : (η 0 ^ 2 + x 0 * (R₂ / 2)) + (η 1 ^ 2 + x 1 * (-R₂ / 2)) + η 2 ^ 2 = 0 :=
    horth_d0.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq horth_ev)
  refine ⟨u, v, z, u', v', R₂, hu0, hv0, hz0, hu'0, hv'0, ?_, hu'_d0, hv'_d0, horth_id⟩
  filter_upwards [hD_nhds] with ε hDε; refine ⟨?_, hu_deriv ε hDε, hv_deriv ε hDε, hz_d ε⟩
  have hr_sq : r ε ^ 2 = D ε := (by ring : r ε ^ 2 = sgn ^ 2 * Real.sqrt (D ε) ^ 2).trans
    (by rw [hsgn_sq, one_mul, Real.sq_sqrt hDε.le])
  rw [mem_sphereSection3_iff, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, u, v, S]
  refine ⟨by ring, ?_⟩
  have hcalc : ((s - z ε + r ε) / 2) ^ 2 + ((s - z ε - r ε) / 2) ^ 2 + z ε ^ 2 =
      ((s - z ε) ^ 2 + r ε ^ 2) / 2 + z ε ^ 2 := by ring
  rw [hcalc, hr_sq]; simp only [D, Q, S]; ring

/-- If $A, B \ge 0$ with $A + B > 0$, no point $x \in C_{s,q}$ with three pairwise distinct
coordinates can maximize `symmExpObj A B` on $C_{s,q}$. -/
theorem not_isMaxOn_symmExpObj_of_injective
    {A B s q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    {x : Fin 3 → ℝ} (hx : x ∈ sphereSection3 s q) (hx_inj : Function.Injective x) :
    ¬ IsMaxOn (symmExpObj A B) (sphereSection3 s q) x := fun hmax ↦ by
  obtain ⟨η, hη_def⟩ : ∃ η : Fin 3 → ℝ, ∀ i, η i = (cubicNodalDeriv x i)⁻¹ :=
    ⟨fun i ↦ (cubicNodalDeriv x i)⁻¹, fun _ ↦ rfl⟩
  have hη_ne : ∀ i, η i ≠ 0 := fun i ↦
    (hη_def i).symm ▸ inv_ne_zero (cubicNodalDeriv_ne_zero hx_inj i)
  have hη_sum : η 0 + η 1 + η 2 = 0 := by
    have h := sum_inv_cubicNodalDeriv_eq_zero hx_inj
    rwa [Fin.sum_univ_three, ← hη_def 0, ← hη_def 1, ← hη_def 2] at h
  have hη_xsum : x 0 * η 0 + x 1 * η 1 + x 2 * η 2 = 0 := by
    have h := sum_div_cubicNodalDeriv_eq_zero hx_inj
    rwa [Fin.sum_univ_three, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ← hη_def 0, ← hη_def 1, ← hη_def 2] at h
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (by decide))
  obtain ⟨u, v, z, u', v', R₂, hu0, hv0, hz0, hu'0, hv'0, hcurve, hu'_d0, hv'_d0, horth_id⟩ :=
    exists_local_curve_sphereSection3 hx hx_inj hη_sum hη_xsum
  let φ : ℝ → ℝ := fun t ↦ A * Real.exp t + B * Real.exp (-t)
  let φ' : ℝ → ℝ := fun t ↦ A * Real.exp t - B * Real.exp (-t)
  let φ'' : ℝ → ℝ := fun t ↦ A * Real.exp t + B * Real.exp (-t)
  have hexp_neg : ∀ t, HasDerivAt (fun w ↦ Real.exp (-w)) (-Real.exp (-t)) t := fun t ↦
    (hasDerivAt_id' t).fun_neg.exp.congr_deriv (by ring)
  have hφ_d : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦
    (((Real.hasDerivAt_exp t).const_mul A).fun_add ((hexp_neg t).const_mul B)).congr_deriv
      (by simp only [φ']; ring)
  have hφ'_d : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦
    (((Real.hasDerivAt_exp t).const_mul A).fun_sub ((hexp_neg t).const_mul B)).congr_deriv
      (by simp only [φ'']; ring)
  let F : ℝ → ℝ := fun ε ↦ symmExpObj A B ![u ε, v ε, z ε]
  let F' : ℝ → ℝ := fun ε ↦ φ' (u ε) * u' ε + φ' (v ε) * v' ε + φ' (z ε) * η 2
  have hF_eq : F = fun ε ↦ φ (u ε) + φ (v ε) + φ (z ε) := funext fun ε ↦ by
    simp only [F, symmExpObj, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, φ]; ring
  have hF_deriv : ∀ᶠ ε in 𝓝 0, HasDerivAt F (F' ε) ε := by
    filter_upwards [hcurve] with ε ⟨_, hu_d, hv_d, hz_d⟩; rw [hF_eq]
    exact (((hφ_d (u ε)).comp ε hu_d).fun_add ((hφ_d (v ε)).comp ε hv_d)).fun_add
      ((hφ_d (z ε)).comp ε hz_d)
  have hγ0 : ![u 0, v 0, z 0] = x := by ext i; fin_cases i <;> simp [hu0, hv0, hz0]
  have hF_locMax : IsLocalMax F 0 := by
    filter_upwards [hcurve] with ε ⟨hmem, _⟩; simpa [F, hγ0] using hmax hmem
  have hF'0 : F' 0 = 0 := hF_locMax.hasDerivAt_eq_zero hF_deriv.self_of_nhds
  have hfirst : φ' (x 0) * η 0 + φ' (x 1) * η 1 + φ' (x 2) * η 2 = 0 := by
    simpa only [F', hu0, hv0, hz0, hu'0, hv'0] using hF'0
  let β : ℝ := (φ' (x 0) - φ' (x 1)) / (x 0 - x 1); let α : ℝ := φ' (x 0) - β * x 0
  have hlag0 : φ' (x 0) = α + β * x 0 := by simp [α]
  have hlag1 : φ' (x 1) = α + β * x 1 := by simp only [α, β]; field_simp [h01]; ring
  have hlag2 : φ' (x 2) = α + β * x 2 := by
    have hrem : (φ' (x 2) - (α + β * x 2)) * η 2 = 0 := by
      linear_combination hfirst - α * hη_sum - β * hη_xsum - η 0 * hlag0 - η 1 * hlag1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hrem).resolve_right (hη_ne 2))
  have hlag : ∀ i : Fin 3, φ' (x i) = α + β * x i := fun i ↦ by
    fin_cases i; exacts [hlag0, hlag1, hlag2]
  let L : ℝ := (φ'' (x 0) * η 0 ^ 2 + φ' (x 0) * (R₂ / 2)) +
    (φ'' (x 1) * η 1 ^ 2 + φ' (x 1) * (-R₂ / 2)) + φ'' (x 2) * η 2 ^ 2
  have hF'' : HasDerivAt F' L 0 := by
    rcases hcurve.self_of_nhds with ⟨_, hu_d0, hv_d0, hz_d0⟩
    exact ((((hφ'_d (u 0)).comp 0 hu_d0).fun_mul hu'_d0 |>.fun_add
      (((hφ'_d (v 0)).comp 0 hv_d0).fun_mul hv'_d0)).fun_add
      (((hφ'_d (z 0)).comp 0 hz_d0).mul_const (η 2))).congr_deriv
      (by dsimp only [Function.comp_apply, L]; rw [hu0, hv0, hz0, hu'0, hv'0]; ring)
  have hL_nonpos : L ≤ 0 := second_deriv_nonpos_of_isLocalMax hF_locMax hF_deriv hF'0 hF''
  have hL_eq : L = (φ'' (x 0) - β) * η 0 ^ 2 + (φ'' (x 1) - β) * η 1 ^ 2 +
      (φ'' (x 2) - β) * η 2 ^ 2 := by
    simp only [L, hlag0, hlag1]; linear_combination β * horth_id
  let h : ℝ → ℝ := fun t ↦ φ' t - α - β * t
  have hh_smooth : ContDiff ℝ 5 h := by unfold h φ'; fun_prop
  have hh_zero : ∀ i, h (x i) = 0 := fun i ↦ by simp only [h, hlag i]; ring
  have hh5 : ∀ t, 0 < iteratedDeriv 5 h t := fun t ↦ by
    rw [iteratedDeriv_five_symmExpAux A B α β t]
    let m : ℝ := min (Real.exp t) (Real.exp (-t))
    have hm_pos : 0 < m := lt_min (Real.exp_pos t) (Real.exp_pos (-t))
    have hAm : A * m ≤ A * Real.exp t := mul_le_mul_of_nonneg_left (min_le_left _ _) hA
    have hBm : B * m ≤ B * Real.exp (-t) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB
    have := mul_pos hAB hm_pos; linarith
  have hpos := sum_deriv_div_cubicNodalDeriv_sq_pos hh_smooth hx_inj hh_zero hh5
  have hderiv_h : ∀ i, deriv h (x i) = φ'' (x i) - β := fun i ↦ HasDerivAt.deriv <|
    (((hφ'_d (x i)).sub_const α).fun_sub ((hasDerivAt_id' (x i)).const_mul β)).congr_deriv (by ring)
  rw [Fin.sum_univ_three, hderiv_h 0, hderiv_h 1, hderiv_h 2] at hpos
  simp only [div_eq_mul_inv, ← inv_pow] at hpos
  rw [← hη_def 0, ← hη_def 1, ← hη_def 2] at hpos; linarith

/-- If $A, B \ge 0$ with $A + B > 0$, every maximizer of `symmExpObj A B` on $C_{s,q}$ has at least
two equal coordinates. -/
theorem eq_coord_of_isMaxOn_symmExpObj {A B s q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    {x : Fin 3 → ℝ} (hx : x ∈ sphereSection3 s q)
    (hmax : IsMaxOn (symmExpObj A B) (sphereSection3 s q) x) : ∃ i j, i ≠ j ∧ x i = x j := by
  by_contra! hdist; exact not_isMaxOn_symmExpObj_of_injective hA hB hAB hx
    (fun i j hij ↦ by by_contra hne; exact hdist i j hne hij) hmax

/-- For $A, B \ge 0$ with $A + B > 0$ and $s^2 / 3 \le q$, `symmExpObj A B` attains its maximum on
$C_{s,q}$ at a point with at least two equal coordinates. -/
theorem exists_isMaxOn_symmExpObj_eq_coord {A B s q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hq : s ^ 2 / 3 ≤ q) :
    ∃ x ∈ sphereSection3 s q, IsMaxOn (symmExpObj A B) (sphereSection3 s q) x ∧
      ∃ i j : Fin 3, i ≠ j ∧ x i = x j := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphereSection3 s q).exists_isMaxOn (nonempty_sphereSection3 hq)
    (show Continuous (symmExpObj A B) by unfold symmExpObj; fun_prop).continuousOn
  exact ⟨x, hx, hmax, eq_coord_of_isMaxOn_symmExpObj hA hB hAB hx hmax⟩

/-! ### Zero-sum Euclidean spheres and the Hamming-slice log-MGF -/

/-- The zero-sum Euclidean sphere $\{y \in \mathbb{R}^N : \sum_i y_i = 0,\ \|y\|_2 = \rho\}$ in
`EuclideanSpace ℝ (Fin N)`. -/
def zeroSumSphere (N : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | (∑ i : Fin N, y.ofLp i) = 0 ∧ ‖y‖ = ρ}

theorem zeroSumSphere_def (N : ℕ) (ρ : ℝ) :
    zeroSumSphere N ρ = {y | (∑ i : Fin N, y.ofLp i) = 0 ∧ ‖y‖ = ρ} := rfl

@[simp, grind =]
theorem mem_zeroSumSphere_iff {N : ℕ} {ρ : ℝ} {y : EuclideanSpace ℝ (Fin N)} :
    y ∈ zeroSumSphere N ρ ↔ (∑ i : Fin N, y.ofLp i) = 0 ∧ ‖y‖ = ρ := Iff.rfl

/-- For every dimension $N$ and radius $\rho$, `zeroSumSphere N ρ` is compact. -/
theorem isCompact_zeroSumSphere (N : ℕ) (ρ : ℝ) : IsCompact (zeroSumSphere N ρ) := by
  have heq : zeroSumSphere N ρ =
      {y : EuclideanSpace ℝ (Fin N) | (∑ i : Fin N, y.ofLp i) = 0} ∩ Metric.sphere 0 ρ := by
    ext y; simp [zeroSumSphere]
  exact heq ▸ (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) ρ).inter_left
    (isClosed_eq (by fun_prop) continuous_const)

/-- For $N \ge 2$ and $\rho \ge 0$, `zeroSumSphere N ρ` is nonempty. -/
theorem nonempty_zeroSumSphere {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (zeroSumSphere N ρ).Nonempty := by
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let c : ℝ := ρ / Real.sqrt 2
  let y : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun i : Fin N ↦ if i = i₀ then c else if i = i₁ then -c else 0)
  have hpair : ∀ g : ℝ → ℝ, g 0 = 0 → ∑ i : Fin N, g (y.ofLp i) = g c + g (-c) := fun g hg0 ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, g (y.ofLp i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [y, hg0, Finset.ne_of_mem_erase hi,
          Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)]
    simp [y, h01.symm, hrest]
  refine ⟨y, mem_zeroSumSphere_iff.mpr ⟨by simpa using hpair id rfl, ?_⟩⟩
  have hnorm_sq : ∑ i : Fin N, ‖y i‖ ^ 2 = ρ ^ 2 := by
    have h := hpair (fun t ↦ ‖t‖ ^ 2) (by simp)
    simpa [Real.norm_eq_abs, show c ^ 2 = ρ ^ 2 / 2 by simp [c, div_pow]] using h
  rw [EuclideanSpace.norm_eq, hnorm_sq, Real.sqrt_sq hρ]

/-- The normalized Hamming-slice log-moment-generating function
$F_{N,k}(y) = \log(e_k(e^{y_1}, \ldots, e^{y_N}) / \binom{N}{k})$ on `EuclideanSpace ℝ (Fin N)`. -/
def sliceLogMGF (N k : ℕ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.log (((MvPolynomial.esymm (Fin N) ℝ k).eval (fun i : Fin N ↦ Real.exp (y.ofLp i))) /
    (N.choose k : ℝ))

theorem sliceLogMGF_def (N k : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    sliceLogMGF N k y =
      Real.log (((MvPolynomial.esymm (Fin N) ℝ k).eval (fun i : Fin N ↦ Real.exp (y.ofLp i))) /
        (N.choose k : ℝ)) := rfl

private lemma eval_esymm_exp_eq_sum_powersetCard (N k : ℕ) (w : Fin N → ℝ) :
    (MvPolynomial.esymm (Fin N) ℝ k).eval (fun i : Fin N ↦ Real.exp (w i)) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, Real.exp (∑ i ∈ S, w i) := by
  rw [MvPolynomial.esymm, map_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_prod, Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ MvPolynomial.eval_X i

/-- Subset-sum form of `sliceLogMGF N k y` over $k$-element subsets of $\mathrm{Fin}\,N$. -/
theorem sliceLogMGF_eq_log_sum_powersetCard (N k : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    sliceLogMGF N k y = Real.log ((∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      Real.exp (∑ i ∈ S, y.ofLp i)) / (N.choose k : ℝ)) := by
  rw [sliceLogMGF_def, eval_esymm_exp_eq_sum_powersetCard]

/-- Whenever $k \le N$, the normalized symmetric sum inside `sliceLogMGF N k y` is positive. -/
theorem esymm_exp_div_choose_pos {N k : ℕ} (hk : k ≤ N) (y : EuclideanSpace ℝ (Fin N)) :
    0 < ((MvPolynomial.esymm (Fin N) ℝ k).eval (fun i : Fin N ↦ Real.exp (y.ofLp i))) /
      (N.choose k : ℝ) := by
  rw [eval_esymm_exp_eq_sum_powersetCard]
  exact div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    (Finset.powersetCard_nonempty.mpr (by simpa using hk))) (Nat.cast_pos.mpr (Nat.choose_pos hk))

private lemma continuous_sliceLogMGF {N k : ℕ} (hk : k ≤ N) : Continuous (sliceLogMGF N k) := by
  rw [funext (sliceLogMGF_eq_log_sum_powersetCard N k)]
  refine Continuous.log (by fun_prop) fun y ↦ ?_
  have hpos := esymm_exp_div_choose_pos hk y
  rw [eval_esymm_exp_eq_sum_powersetCard] at hpos; exact hpos.ne'

private lemma sum_powerset_fin_three_exp (C : ℕ → ℝ) {s q : ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ sphereSection3 s q) :
    (∑ I ∈ (Finset.univ : Finset (Fin 3)).powerset, Real.exp (∑ m ∈ I, x m) * C (#I)) =
      C 0 + symmExpObj (C 1) (C 2 * Real.exp s) x + C 3 * Real.exp s := by
  have hs : x 0 + x 1 + x 2 = s := by simpa [Fin.sum_univ_three] using hx.1
  rw [show (Finset.univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; simp only [Finset.card_empty, Finset.sum_empty, Real.exp_zero,
    Finset.card_singleton, Finset.sum_singleton]
  rw [show #({0, 1} : Finset (Fin 3)) = 2 by decide, show #({0, 2} : Finset (Fin 3)) = 2 by decide,
    show #({1, 2} : Finset (Fin 3)) = 2 by decide, show #({0, 1, 2} : Finset (Fin 3)) = 3 by decide,
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    show x 0 + x 1 = s + -x 2 by linarith, show x 0 + x 2 = s + -x 1 by linarith,
    show x 1 + x 2 = s + -x 0 by linarith, show x 0 + (s + -x 0) = s by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, symmExpObj, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

private lemma split_sum_powersetCard_three {N : ℕ} (k : ℕ) {idx : Fin 3 → Fin N}
    (hidx : Function.Injective idx) (y w : Fin N → ℝ) (x : Fin 3 → ℝ)
    (hw_idx : ∀ m, w (idx m) = x m)
    (hw_rest : ∀ i ∈ (Finset.univ : Finset (Fin N)) \ Finset.univ.image idx, w i = y i) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, Real.exp (∑ i ∈ S, w i)) =
      ∑ I ∈ (Finset.univ : Finset (Fin 3)).powerset,
        Real.exp (∑ m ∈ I, x m) *
          (∑ U ∈ ((Finset.univ \ Finset.univ.image idx).powerset).filter (fun U ↦ #I + #U = k),
            Real.exp (∑ i ∈ U, y i)) := by
  classical
  let T : Finset (Fin N) := Finset.univ.image idx; let R : Finset (Fin N) := Finset.univ \ T
  have hdisj : Disjoint T R := disjoint_sdiff_self_right
  have hunion : T ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
  let P : Finset (Finset (Fin N) × Finset (Fin N)) :=
    (T.powerset ×ˢ R.powerset).filter fun p ↦ #p.1 + #p.2 = k
  have hbij : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, Real.exp (∑ i ∈ S, w i)) =
      ∑ p ∈ P, Real.exp (∑ i ∈ p.1, w i) * Real.exp (∑ i ∈ p.2, y i) := by
    symm; refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_card⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_union_of_disjoint
          (hdisj.mono (Finset.mem_powerset.mp hp1) (Finset.mem_powerset.mp hp2)), hp_card]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1 with ⟨hp₁1, hp₁2⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1 with ⟨hp₂1, hp₂2⟩
      have h1 : ∀ {A B : Finset (Fin N)}, A ⊆ T → B ⊆ R → (A ∪ B) ∩ T = A := fun hAT hBR ↦ by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hAT,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hBR), Finset.union_empty]
      have h2 : ∀ {A B : Finset (Fin N)}, A ⊆ T → B ⊆ R → (A ∪ B) ∩ R = B := fun hAT hBR ↦ by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hAT),
          Finset.inter_eq_left.mpr hBR, Finset.empty_union]
      ext1
      · rw [← h1 (Finset.mem_powerset.mp hp₁1) (Finset.mem_powerset.mp hp₁2), heq,
          h1 (Finset.mem_powerset.mp hp₂1) (Finset.mem_powerset.mp hp₂2)]
      · rw [← h2 (Finset.mem_powerset.mp hp₁1) (Finset.mem_powerset.mp hp₁2), heq,
          h2 (Finset.mem_powerset.mp hp₂1) (Finset.mem_powerset.mp hp₂2)]
    · intro S hS; refine ⟨(S ∩ T, S ∩ R), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        exact ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, by
          rw [← Finset.card_union_of_disjoint
            (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
            ← Finset.inter_union_distrib_left, hunion, Finset.inter_univ,
            (Finset.mem_powersetCard.mp hS).2]⟩
      · rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
    · intro p hp
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
      rw [Finset.sum_union (hdisj.mono (Finset.mem_powerset.mp hp1) (Finset.mem_powerset.mp hp2)),
        Real.exp_add]; congr 2
      exact Finset.sum_congr rfl fun i hi ↦ (hw_rest i (Finset.mem_powerset.mp hp2 hi)).symm
  rw [hbij]
  have hprod_sum : (∑ p ∈ P, Real.exp (∑ i ∈ p.1, w i) * Real.exp (∑ i ∈ p.2, y i)) =
      ∑ J ∈ T.powerset, Real.exp (∑ i ∈ J, w i) *
        (∑ U ∈ R.powerset.filter (fun U ↦ #J + #U = k), Real.exp (∑ i ∈ U, y i)) := by
    simp_rw [P, Finset.sum_filter, Finset.sum_product, Finset.mul_sum, mul_ite, mul_zero]
  rw [hprod_sum, Finset.powerset_image, Finset.sum_image (fun _ _ _ _ h ↦
    Finset.image_injective hidx h)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.card_image_of_injective I hidx, Finset.sum_image hidx.injOn]; congr 2
  exact Finset.sum_congr rfl fun m _ ↦ hw_idx m

private lemma exists_three_distinct_indices {N : ℕ} {f : Fin N → ℝ}
    (hgt : 3 ≤ #(Finset.univ.image f)) : ∃ idx : Fin 3 → Fin N, Function.Injective (f ∘ idx) := by
  classical
  obtain ⟨V, hV_sub, hV_card⟩ := Finset.exists_subset_card_eq hgt
  let eV : Fin 3 ≃ V := (Fintype.equivFinOfCardEq (by simp [hV_card])).symm
  have hmem_im : ∀ m : Fin 3, ∃ i : Fin N, f i = (eV m).1 := fun m ↦ by simpa using hV_sub (eV m).2
  refine ⟨fun m ↦ (hmem_im m).choose, fun m₁ m₂ hm ↦ eV.injective ?_⟩
  ext; simpa only [Function.comp_apply, (hmem_im _).choose_spec] using hm

/-- For $1 \le k < N$, every global maximizer of `sliceLogMGF N k` on `zeroSumSphere N ρ` takes at
most two distinct coordinate values. -/
theorem card_image_le_two_of_isMaxOn_sliceLogMGF
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) {ρ : ℝ}
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ zeroSumSphere N ρ)
    (hmax : IsMaxOn (sliceLogMGF N k) (zeroSumSphere N ρ) y) :
    #(Finset.univ.image y.ofLp) ≤ 2 := by
  classical
  by_contra! hgt
  obtain ⟨idx, hx₀_inj⟩ := exists_three_distinct_indices (f := y.ofLp) hgt
  have hidx_inj : Function.Injective idx := Function.Injective.of_comp (f := y.ofLp) hx₀_inj
  let x₀ : Fin 3 → ℝ := y.ofLp ∘ idx
  let T : Finset (Fin N) := Finset.univ.image idx; let R : Finset (Fin N) := Finset.univ \ T
  have hT_card : #T = 3 := by rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  have h3N : 3 ≤ N := by simpa [hT_card] using Finset.card_le_univ T
  have hR_card : #R = N - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_fin, hT_card]
  let s : ℝ := ∑ m : Fin 3, x₀ m; let q : ℝ := ∑ m : Fin 3, x₀ m ^ 2
  have hx₀_mem : x₀ ∈ sphereSection3 s q := ⟨rfl, rfl⟩
  let C : ℕ → ℝ := fun j ↦
    ∑ U ∈ R.powerset.filter (fun U ↦ j + #U = k), Real.exp (∑ i ∈ U, y.ofLp i)
  have hC_nonneg : ∀ j, 0 ≤ C j := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hAB_pos : 0 < C 1 + C 2 * Real.exp s := by
    have hpos_C : ∀ {j : ℕ}, k - j ≤ N - 3 → j ≤ k → 0 < C j := fun {j} h1 h2 ↦ by
      obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq (s := R) (n := k - j)
        (by rw [hR_card]; exact h1)
      have hU_mem : U ∈ R.powerset.filter (fun U ↦ j + #U = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU_sub, by omega⟩
      exact lt_of_lt_of_le (Real.exp_pos _)
        (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) hU_mem)
    by_cases hk2 : k ≤ N - 2
    · exact add_pos_of_pos_of_nonneg (hpos_C (by omega) hk1)
        (mul_nonneg (hC_nonneg 2) (Real.exp_pos s).le)
    · exact add_pos_of_nonneg_of_pos (hC_nonneg 1)
        (mul_pos (hpos_C (by omega) (by omega)) (Real.exp_pos s))
  let liftVec : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin N) := fun x ↦
    WithLp.toLp 2 (fun i : Fin N ↦ if h : ∃ m : Fin 3, idx m = i then x h.choose else y.ofLp i)
  have hlift_idx : ∀ (x : Fin 3 → ℝ) (m : Fin 3), (liftVec x).ofLp (idx m) = x m := fun x m ↦ by
    have hex : ∃ m' : Fin 3, idx m' = idx m := ⟨m, rfl⟩
    simp only [liftVec, hex, ↓reduceDIte]; rw [hidx_inj hex.choose_spec]
  have hlift_rest : ∀ (x : Fin 3 → ℝ) (i : Fin N), i ∈ R → (liftVec x).ofLp i = y.ofLp i :=
    fun x i hi ↦ by
      have hnot : ¬ ∃ m : Fin 3, idx m = i := fun ⟨m, hm⟩ ↦
        (Finset.mem_sdiff.mp hi).2 (hm ▸ Finset.mem_image_of_mem idx (Finset.mem_univ m))
      simp only [liftVec, hnot, ↓reduceDIte]
  have hlift_x₀ : liftVec x₀ = y := by
    ext i; by_cases hi : i ∈ R
    · exact hlift_rest x₀ i hi
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (by
        by_contra hnotT; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnotT⟩) : i ∈ T)
      exact hlift_idx x₀ m
  have hdisj : Disjoint T R := disjoint_sdiff_self_right
  have hunion : T ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
  have hlift_mem : ∀ x ∈ sphereSection3 s q, liftVec x ∈ zeroSumSphere N ρ := fun x hx ↦ by
    rcases mem_zeroSumSphere_iff.mp hy with ⟨hy_sum, hy_norm⟩
    have hρ_nonneg : 0 ≤ ρ := hy_norm ▸ norm_nonneg y
    have hsplit : ∀ (g : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin N)),
        (∑ i : Fin N, g (z.ofLp i)) = (∑ m : Fin 3, g (z.ofLp (idx m))) + ∑ i ∈ R, g (z.ofLp i) :=
      fun g z ↦ by rw [← hunion, Finset.sum_union hdisj, Finset.sum_image hidx_inj.injOn]
    have hsum_eq : ∑ i : Fin N, (liftVec x).ofLp i = 0 := by
      have hL := hsplit id (liftVec x); have hR := hsplit id y
      have h1 : (∑ m : Fin 3, (liftVec x).ofLp (idx m)) = s := by simpa only [hlift_idx] using hx.1
      have h2 : (∑ i ∈ R, (liftVec x).ofLp i) = ∑ i ∈ R, y.ofLp i :=
        Finset.sum_congr rfl fun i hi ↦ hlift_rest x i hi
      dsimp only [id] at hL hR; rw [hy_sum] at hR; change 0 = s + ∑ i ∈ R, y.ofLp i at hR; linarith
    have hnorm_eq : ‖liftVec x‖ = ρ := by
      have hL := hsplit (fun t ↦ t ^ 2) (liftVec x); have hR := hsplit (fun t ↦ t ^ 2) y
      have h1 : (∑ m : Fin 3, (liftVec x).ofLp (idx m) ^ 2) = q := by
        simpa only [hlift_idx] using hx.2
      have h2 : (∑ i ∈ R, (liftVec x).ofLp i ^ 2) = ∑ i ∈ R, y.ofLp i ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hlift_rest x i hi]
      have h3 : ∑ i : Fin N, y.ofLp i ^ 2 = ρ ^ 2 := by
        rw [← hy_norm, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
      dsimp only at hL hR
      have hsq : ∑ i : Fin N, ‖(liftVec x) i‖ ^ 2 = ρ ^ 2 := by
        have hn : (∑ i : Fin N, ‖(liftVec x) i‖ ^ 2) = ∑ i : Fin N, (liftVec x).ofLp i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
        rw [hn, hL, h1, h2]; rw [hR] at h3; change q + ∑ i ∈ R, y.ofLp i ^ 2 = ρ ^ 2 at h3; exact h3
      rw [EuclideanSpace.norm_eq, hsq, Real.sqrt_sq hρ_nonneg]
    exact mem_zeroSumSphere_iff.mpr ⟨hsum_eq, hnorm_eq⟩
  have hchoose_pos : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN.le)
  have hx₀_max : IsMaxOn (symmExpObj (C 1) (C 2 * Real.exp s)) (sphereSection3 s q) x₀ :=
    fun x hx ↦ by
      change symmExpObj (C 1) (C 2 * Real.exp s) x ≤ symmExpObj (C 1) (C 2 * Real.exp s) x₀
      have hle_log : sliceLogMGF N k (liftVec x) ≤ sliceLogMGF N k (liftVec x₀) :=
        hlift_x₀.symm ▸ hmax (hlift_mem x hx)
      rw [sliceLogMGF_def, sliceLogMGF_def,
        Real.log_le_log_iff (esymm_exp_div_choose_pos hkN.le (liftVec x))
          (esymm_exp_div_choose_pos hkN.le (liftVec x₀)),
        div_le_div_iff_of_pos_right hchoose_pos, eval_esymm_exp_eq_sum_powersetCard,
        eval_esymm_exp_eq_sum_powersetCard,
        split_sum_powersetCard_three k hidx_inj y.ofLp (liftVec x).ofLp x (hlift_idx x)
          (hlift_rest x),
        split_sum_powersetCard_three k hidx_inj y.ofLp (liftVec x₀).ofLp x₀ (hlift_idx x₀)
          (hlift_rest x₀),
        sum_powerset_fin_three_exp C hx, sum_powerset_fin_three_exp C hx₀_mem] at hle_log
      linarith
  exact not_isMaxOn_symmExpObj_of_injective (hC_nonneg 1)
    (mul_nonneg (hC_nonneg 2) (Real.exp_pos s).le) hAB_pos hx₀_mem hx₀_inj hx₀_max

/-- For $1 \le k < N$ and $\rho \ge 0$, the Hamming-slice log-moment-generating function
`sliceLogMGF N k` attains its maximum over `zeroSumSphere N ρ` at a vector taking at most two
distinct coordinate values. -/
theorem exists_isMaxOn_sliceLogMGF_card_image_le_two
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ y ∈ zeroSumSphere N ρ,
      IsMaxOn (sliceLogMGF N k) (zeroSumSphere N ρ) y ∧
      #(Finset.univ.image y.ofLp) ≤ 2 := by
  have hne := nonempty_zeroSumSphere (lt_of_le_of_lt hk1 hkN) hρ
  obtain ⟨y, hy, hmax⟩ := (isCompact_zeroSumSphere N ρ).exists_isMaxOn hne
    (continuous_sliceLogMGF hkN.le).continuousOn
  exact ⟨y, hy, hmax, card_image_le_two_of_isMaxOn_sliceLogMGF hk1 hkN hy hmax⟩

/-- Centered two-level subset parameterization: for $N \ge 2$, every vector
`y ∈ zeroSumSphere N ρ` taking at most two distinct coordinate values admits a proper nonempty
subset $A \subset \mathrm{Fin}\,N$ ($1 \le |A| < N$) and a level gap $d \in \mathbb{R}$ such that
$y_i = \frac{N - |A|}{N} d$ on $A$, $y_i = -\frac{|A|}{N} d$ outside $A$,
$d^2 = \rho^2 \frac{N}{|A|(N - |A|)}$, and for every $S \subseteq \mathrm{Fin}\,N$,
$\sum_{i \in S} y_i = d (|S \cap A| - |S| \cdot |A| / N)$. -/
theorem exists_two_level_decomp_of_card_image_le_two
    {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ zeroSumSphere N ρ) (hcard : #(Finset.univ.image y.ofLp) ≤ 2) :
    ∃ (A : Finset (Fin N)) (d : ℝ),
      1 ≤ #A ∧ #A < N ∧
      (∀ i : Fin N, y.ofLp i =
        if i ∈ A then ((N - #A : ℝ) / N) * d else -((#A : ℝ) / N) * d) ∧
      d ^ 2 = ρ ^ 2 * N / ((#A : ℝ) * (N - #A : ℝ)) ∧
      ∀ S : Finset (Fin N), ∑ i ∈ S, y.ofLp i = d * ((#(S ∩ A) : ℝ) - (#S * #A : ℝ) / N) := by
  classical
  rcases mem_zeroSumSphere_iff.mp hy with ⟨hy_sum, hy_norm⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let i₀ : Fin N := ⟨0, by omega⟩
  by_cases hall : ∀ i : Fin N, y.ofLp i = y.ofLp i₀
  · have hval0 : y.ofLp i₀ = 0 := by
      have hs : ∑ i : Fin N, y.ofLp i = (N : ℝ) * y.ofLp i₀ := by simp [hall]
      exact (mul_eq_zero.mp (hy_sum ▸ hs).symm).resolve_left hN_ne
    have hy0 : ∀ i : Fin N, y.ofLp i = 0 := fun i ↦ (hall i).trans hval0
    have hρ0 : ρ = 0 := sq_eq_zero_iff.mp <| hy_norm ▸ by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show y i = 0 from hy0 i]
    exact ⟨{i₀}, 0, by simp, by simp; omega, fun i ↦ by simp [hy0 i], by simp [hρ0],
      fun S ↦ by simp [hy0]⟩
  · push Not at hall; obtain ⟨i₁, hi₁⟩ := hall
    let α : ℝ := y.ofLp i₀; let β : ℝ := y.ofLp i₁; have hαβ : α ≠ β := hi₁.symm
    let A : Finset (Fin N) := Finset.univ.filter fun i ↦ y.ofLp i = α
    have hA1 : 1 ≤ #A := Finset.one_le_card.mpr ⟨i₀, by simp [A, α]⟩
    have hAN : #A < N := by
      have hi₁A : i₁ ∉ A := by simp [A, α, hi₁]
      simpa using Finset.card_lt_card
        ⟨Finset.subset_univ A, fun hsub ↦ hi₁A (hsub (Finset.mem_univ i₁))⟩
    have hval_two : ∀ i : Fin N, y.ofLp i = α ∨ y.ofLp i = β := fun i ↦ by
      by_contra! hne
      have hsub : ({α, β, y.ofLp i} : Finset ℝ) ⊆ Finset.univ.image y.ofLp := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_image_of_mem y.ofLp (Finset.mem_univ i₀)
        · rcases Finset.mem_insert.mp hv' with rfl | hv''
          · exact Finset.mem_image_of_mem y.ofLp (Finset.mem_univ i₁)
          · exact Finset.mem_singleton.mp hv'' ▸ Finset.mem_image_of_mem y.ofLp (Finset.mem_univ i)
      have hc3 : #({α, β, y.ofLp i} : Finset ℝ) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hαβ, hne.1.symm]), Finset.card_pair hne.2.symm]
      have := Finset.card_le_card hsub; omega
    have hy_ite : ∀ i : Fin N, y.ofLp i = if i ∈ A then α else β := fun i ↦ by
      by_cases hi : i ∈ A
      · simp [(Finset.mem_filter.mp hi).2, hi]
      · simp [hi, (hval_two i).resolve_left fun h ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)]
    let mR : ℝ := #A; let nR : ℝ := N - mR; have hmn : nR + mR = N := sub_add_cancel (N : ℝ) mR
    have hpart : ∀ (S : Finset (Fin N)) (g : ℝ → ℝ),
        (∑ i ∈ S, g (y.ofLp i)) = (#(S ∩ A) : ℝ) * g α + (#(S \ A) : ℝ) * g β := fun S g ↦ by
      have h1 : (∑ i ∈ S ∩ A, g (y.ofLp i)) = (#(S ∩ A) : ℝ) * g α :=
        (Finset.sum_congr rfl fun i hi ↦ by
          simpa [(Finset.mem_inter.mp hi).2] using congrArg g (hy_ite i)).trans (by simp)
      have h2 : (∑ i ∈ S \ A, g (y.ofLp i)) = (#(S \ A) : ℝ) * g β :=
        (Finset.sum_congr rfl fun i hi ↦ by
          simpa [(Finset.mem_sdiff.mp hi).2] using congrArg g (hy_ite i)).trans (by simp)
      conv_lhs => rw [← Finset.sdiff_union_inter S A]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter S A), h1, h2, add_comm]
    have hAc_r : (#(Finset.univ \ A) : ℝ) = nR := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin, Nat.cast_sub hAN.le]
    have hA_univ : Finset.univ ∩ A = A := Finset.univ_inter A
    have hlin : mR * α + nR * β = 0 := by
      have hs := hpart Finset.univ id; dsimp only [id] at hs
      rw [hy_sum, hA_univ, hAc_r] at hs; exact hs.symm
    let d : ℝ := α - β
    have hα : α = (nR / N) * d := by field_simp [hN_ne]; simp only [d, nR]; linarith
    have hβ : β = -(mR / N) * d := by field_simp [hN_ne]; simp only [d]; linarith
    have hsq_sum : mR * α ^ 2 + nR * β ^ 2 = ρ ^ 2 := by
      have hs := hpart Finset.univ (fun t ↦ t ^ 2)
      have h1 : ρ ^ 2 = ∑ i : Fin N, y.ofLp i ^ 2 := by
        rw [← hy_norm, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
      dsimp only at hs; rw [← h1, hA_univ, hAc_r] at hs; exact hs.symm
    have hm_pos : 0 < mR := Nat.cast_pos.mpr (by omega)
    have hn_pos : 0 < nR := sub_pos.mpr (Nat.cast_lt.mpr hAN)
    have hd_sq : d ^ 2 = ρ ^ 2 * N / (mR * nR) := by
      have hprod_ne : mR * nR ≠ 0 := mul_ne_zero hm_pos.ne' hn_pos.ne'
      rw [hα, hβ] at hsq_sum; field_simp [hN_ne, hprod_ne] at hsq_sum ⊢
      rw [hmn] at hsq_sum; exact mul_right_cancel₀ hN_ne (by linear_combination hsq_sum)
    refine ⟨A, d, hA1, hAN, fun i ↦ by rw [hy_ite i, hα, hβ], hd_sq, fun S ↦ ?_⟩
    have hS_card : (#(S \ A) : ℝ) = (#S : ℝ) - (#(S ∩ A) : ℝ) := by
      have hc : #(S \ A) + #(S ∩ A) = #S := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S A),
          Finset.sdiff_union_inter]
      have hcast : ((#(S \ A) + #(S ∩ A) : ℕ) : ℝ) = (#S : ℝ) := by exact_mod_cast hc
      push_cast at hcast; linarith
    have hs := hpart S id; dsimp only [id] at hs
    rw [hs, hS_card, hα, hβ]; field_simp [hN_ne]; linear_combination -d * (#(S ∩ A) : ℝ) * hmn

end Papers.arxiv_2608_04900
