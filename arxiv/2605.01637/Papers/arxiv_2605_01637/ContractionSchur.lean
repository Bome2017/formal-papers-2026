module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gorgi Pavlov, "The Banach-Butterfly
   Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions",
   arXiv:2605.01637 (v1), https://arxiv.org/abs/2605.01637. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01637.Defs
public import PaperLib.Analysis.BooleanFunction.Majority
public import PaperLib.Analysis.BooleanFunction.Tribes
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Convex.StrictMajorization
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Order.Basic

/-!
# Contraction Bounds, Schur-Convexity, and Scaling Classes for the BBT Invariant

Formalizes the analytic bounds, majorization monotonicity, extremal influence profiles, and
canonical Boolean scaling classes from Section 3.3 of Gorgi Pavlov, *The Banach-Butterfly
Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions*
(`arXiv:2605.01637v1`), proved under standard Lean axioms:

- Strict monotonicity, strict concavity, and $[t/2, t]$ interval bounds for the scalar layer
  profile $\varphi(t) = t / (1 + t)$, yielding the coarse bounds
  $2^{-I(f)} \le \mu(f) \le 2^{-I(f)/2}$ and the tight Jensen lower bound
  $\log_2 \mu(f) \ge -I(f) / (1 + I(f)/n)$.
- Permutation invariance, Schur-concavity, and strict Karamata majorization monotonicity of
  $\Phi(\mathbf{x}) = \sum_\ell x_\ell / (1 + x_\ell)$, together with Schur-convexity of
  $\mu(\mathbf{x}) = 2^{-\Phi(\mathbf{x})}$, uniform-profile minimization at fixed sum $I$, and
  extremal concentration maximization on both $[0, \infty)^n$ and $[0, 1]^n$.
- Exact and asymptotic scaling classifications of $\mu(f)$ across parity, odd majority, dictator,
  tribes, and conjunction/disjunction families.

## Main declarations

- `Papers.arxiv_2605_01637.strictMonoOn_bbtScalarPhi`,
  `Papers.arxiv_2605_01637.strictConcaveOn_bbtScalarPhi`,
  `Papers.arxiv_2605_01637.bbtInvariant_coarse_bounds`,
  `Papers.arxiv_2605_01637.log2_bbtInvariant_ge_jensen`,
  `Papers.arxiv_2605_01637.rpow_jensen_le_bbtInvariant`.
- `Papers.arxiv_2605_01637.bbtVectorMu`,
  `Papers.arxiv_2605_01637.isSchurConcaveOn_nonneg_bbtPhi`,
  `Papers.arxiv_2605_01637.bbtPhi_lt_of_majorizedBy`,
  `Papers.arxiv_2605_01637.isSchurConvexOn_nonneg_bbtVectorMu`,
  `Papers.arxiv_2605_01637.bbtVectorMu_gt_of_majorizedBy`,
  `Papers.arxiv_2605_01637.bbtVectorMu_uniform_le`,
  `Papers.arxiv_2605_01637.singleCoordProfile`,
  `Papers.arxiv_2605_01637.boxPackedProfile`,
  `Papers.arxiv_2605_01637.bbtVectorMu_le_boxPackedProfile`,
  `Papers.arxiv_2605_01637.bbtInvariant_gt_of_influence_majorized`.
- `Papers.arxiv_2605_01637.parityFun`, `Papers.arxiv_2605_01637.bbtInvariant_parityFun`,
  `Papers.arxiv_2605_01637.bbtInvariant_majorityFun`,
  `Papers.arxiv_2605_01637.isTheta_neg_log2_bbtInvariant_majorityFun`,
  `Papers.arxiv_2605_01637.dictatorFun`, `Papers.arxiv_2605_01637.bbtInvariant_dictatorFun`,
  `Papers.arxiv_2605_01637.disjointOrOfAnds`,
  `Papers.arxiv_2605_01637.not_isTheta_disjointOrOfAnds_clog`,
  `Papers.arxiv_2605_01637.tribesFinFun`,
  `Papers.arxiv_2605_01637.isTheta_neg_log2_bbtInvariant_tribesFinFun`,
  `Papers.arxiv_2605_01637.andFun`, `Papers.arxiv_2605_01637.orFun`,
  `Papers.arxiv_2605_01637.tendsto_bbtInvariant_andFun`,
  `Papers.arxiv_2605_01637.tendsto_bbtInvariant_orFun`.

## Source correspondence

- `bbt_paper.tex` (`arXiv:2605.01637v1`):
  - Section 3.3 (`\label{thm:margin_bounds}`, L259–281): `strictMonoOn_bbtScalarPhi`,
    `strictConcaveOn_bbtScalarPhi`, `bbtScalarPhi_bounds_on_Icc`, `bbtInvariant_coarse_bounds`,
    `log2_bbtInvariant_ge_jensen`, `rpow_jensen_le_bbtInvariant`, `jensen_bound_ge_coarse_bound`,
    `jensen_bound_gt_coarse_bound_of_pos`, `coarse_lower_lt_bbtInvariant_of_pos`.
  - Section 3.3 (`\label{thm:schur}`, L283–297): `bbtVectorMu`, `bbtScalarPhi_schurOstrowski_neg`,
    `isPermInvariant_bbtPhi`, `isSchurConcaveOn_nonneg_bbtPhi`, `isSchurConcaveOn_unitCube_bbtPhi`,
    `bbtPhi_lt_of_majorizedBy`, `isSchurConvexOn_nonneg_bbtVectorMu`,
    `isSchurConvexOn_unitCube_bbtVectorMu`, `bbtVectorMu_gt_of_majorizedBy`,
    `uniformProfile_majorizedBy`, `bbtVectorMu_uniform_le`, `bbtVectorMu_uniform_lt_of_ne`,
    `no_single_coord_unitCube_of_one_lt_sum`, `parity_fin2_unitCube_no_single_coord`,
    `singleCoordProfile`, `bbtVectorMu_le_singleCoordProfile`, `boxPackedProfile`,
    `majorizedBy_boxPackedProfile`, `bbtVectorMu_le_boxPackedProfile`,
    `bbtVectorMu_lt_boxPackedProfile_iff`, `bbtInvariant_gt_of_influence_majorized`,
    `bbtInvariant_gt_of_totalInf_eq_and_weaklySubmajorizedBy`.
  - Section 3.3 (`\label{cor:scaling}`, L299–322): `parityFun`, `bbtInvariant_parityFun`,
    `coordInf_majorityFun_eq_div`, `bbtInvariant_majorityFun`,
    `isTheta_neg_log2_bbtInvariant_majorityFun`, `dictatorFun`, `bbtInvariant_dictatorFun`,
    `disjointOrOfAnds`, `totalInf_disjointOrOfAnds_clog_le`, `not_isTheta_disjointOrOfAnds_clog`,
    `tribesFinEquiv`, `tribesFinFun`, `isTheta_totalInf_tribesFinFun`,
    `isTheta_neg_log2_bbtInvariant_tribesFinFun`, `andFun`, `orFun`, `tendsto_totalInf_andFun`,
    `tendsto_bbtInvariant_andFun`, `tendsto_bbtInvariant_orFun`.

## Formalization Notes

1. **Fixed-sum maximizer on $[0, 1]^n$ (`\label{thm:schur}`, `bbt_paper.tex:288`)**: For vectors
   $\mathbf{x} \in [0, 1]^n$ with fixed sum $I \in (1, n]$, no vector supported on at most one
   coordinate in $[0, 1]^n$ can have coordinate sum $I$ (`no_single_coord_unitCube_of_one_lt_sum`,
   realized by two-variable parity in `parity_fin2_unitCube_no_single_coord`). Single-coordinate
   concentration $(I, 0, \dots, 0)$ maximizes $\mu$ on $[0, \infty)^n$ and on $[0, 1]^n$ when
   $I \le 1$ (`bbtVectorMu_le_singleCoordProfile`), whereas on $[0, 1]^n$ for arbitrary
   $I \in [0, n]$ the unique maximizer up to coordinate permutation is the greedy box-packed
   profile `boxPackedProfile` (`bbtVectorMu_le_boxPackedProfile`,
   `bbtVectorMu_lt_boxPackedProfile_iff`).
2. **Tribes width parameterization (`\label{cor:scaling}`, `bbt_paper.tex:309`)**: A disjoint
   OR-of-ANDs on $n$ variables with literal width $w = \lceil \log_2 n \rceil$ satisfies
   $I(f) \le 2$ and $-\log_2 \mu(f) \le 2$ for every $n \ge 2$ (`totalInf_disjointOrOfAnds_clog_le`,
   `neg_log2_bbtInvariant_disjointOrOfAnds_clog_le`), refuting $-\log_2 \mu(f) = \Theta(\log n)$
   (`not_isTheta_disjointOrOfAnds_clog`). On the canonical Ben-Or–Linial tribes family
   `tribesFinFun w` of dimension $n_w = w \cdot 2^w$ (where $w = \log_2 n_w - \log_2 \log_2 n_w +
   o(1)$), both $I(f) = \Theta(\log n_w)$ and $-\log_2 \mu(f) = \Theta(\log n_w)$ hold
   (`isTheta_totalInf_tribesFinFun`, `isTheta_neg_log2_bbtInvariant_tribesFinFun`).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_01637

open scoped BigOperators
open BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

/-! ### Section 3.3 (Part 1): Contraction Bounds and Jensen Tightening -/

/-- The scalar profile $\varphi(t) = t / (1 + t)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_bbtScalarPhi : StrictMonoOn bbtScalarPhi (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [bbtScalarPhi_apply, bbtScalarPhi_apply, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The scalar profile $\varphi(t) = t / (1 + t)$ is strictly concave on $[0, \infty)$. -/
theorem strictConcaveOn_bbtScalarPhi : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) bbtScalarPhi := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul, bbtScalarPhi_apply]
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hxy_pos : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)
  have hxy1 : 0 < 1 + (a * x + b * y) := by linarith
  have hdiff : (a * x + b * y) / (1 + (a * x + b * y)) -
      (a * (x / (1 + x)) + b * (y / (1 + y))) =
      a * b * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + (a * x + b * y))) := by
    have hb_eq : b = 1 - a := by linarith
    field_simp [hx1.ne', hy1.ne', hxy1.ne']
    subst hb_eq
    ring
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hrhs : 0 < a * b * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + (a * x + b * y))) := by
    positivity
  linarith

/-- On $[0, 1]$, the scalar contraction profile satisfies $t / 2 \le t / (1 + t) \le t$. -/
theorem bbtScalarPhi_bounds_on_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t / 2 ≤ bbtScalarPhi t ∧ bbtScalarPhi t ≤ t := by
  rcases ht with ⟨ht0, ht1⟩
  have h1 : 0 < 1 + t := by linarith
  rw [bbtScalarPhi_apply]
  refine ⟨(div_le_div_iff₀ zero_lt_two h1).mpr (by nlinarith),
    (div_le_iff₀ h1).mpr (by nlinarith)⟩

private lemma bbtPhi_influenceVec_bounds {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) :
    totalInf f / 2 ≤ bbtPhi (influenceVec f) ∧ bbtPhi (influenceVec f) ≤ totalInf f := by
  rw [bbtPhi_def, totalInf_def]
  simp_rw [influenceVec_apply]
  refine ⟨?_, Finset.sum_le_sum fun ℓ _ ↦
    (bbtScalarPhi_bounds_on_Icc (coordInf_mem_Icc hf ℓ)).2⟩
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun ℓ _ ↦ (bbtScalarPhi_bounds_on_Icc (coordInf_mem_Icc hf ℓ)).1

/-- **Coarse Contraction Bounds**: for any Boolean-valued function $f$ on $n$ variables,
$2^{-I(f)} \le \mu(f) \le 2^{-I(f)/2}$. -/
theorem bbtInvariant_coarse_bounds {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) :
    (2 : ℝ) ^ (- totalInf f) ≤ bbtInvariant f ∧
      bbtInvariant f ≤ (2 : ℝ) ^ (- totalInf f / 2) := by
  obtain ⟨hlo, hhi⟩ := bbtPhi_influenceVec_bounds hf
  rw [bbtInvariant_eq_rpow_neg_bbtPhi]
  exact ⟨Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith),
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)⟩

/-- **Tight Jensen Lower Bound (Logarithmic Form)**: for $n > 0$ and any Boolean-valued function
$f$ on $n$ variables, $\log_2 \mu(f) \ge -\frac{I(f)}{1 + I(f)/n}$. -/
theorem log2_bbtInvariant_ge_jensen {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) :
    - (totalInf f / (1 + totalInf f / (n : ℝ))) ≤ Real.logb 2 (bbtInvariant f) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw_nonneg : ∀ ℓ ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ((n : ℝ)⁻¹ : ℝ) :=
    fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ _ℓ ∈ (Finset.univ : Finset (Fin n)), ((n : ℝ)⁻¹ : ℝ) = 1 := by
    simp [hn_pos.ne']
  have hmem : ∀ ℓ ∈ (Finset.univ : Finset (Fin n)), coordInf ℓ f ∈ Set.Ici (0 : ℝ) :=
    fun ℓ _ ↦ (coordInf_mem_Icc hf ℓ).1
  have hjensen := strictConcaveOn_bbtScalarPhi.concaveOn.le_map_sum hw_nonneg hw_sum hmem
  simp only [smul_eq_mul, ← Finset.mul_sum, ← totalInf_def, bbtScalarPhi_apply] at hjensen
  have hphi_eq : bbtPhi (influenceVec f) = ∑ ℓ : Fin n, coordInf ℓ f / (1 + coordInf ℓ f) := by
    rw [bbtPhi_apply]
    simp only [influenceVec_apply]
  rw [← hphi_eq] at hjensen
  have hphi_le : bbtPhi (influenceVec f) ≤ totalInf f / (1 + totalInf f / (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
    have h0 : 0 ≤ totalInf f := (totalInf_mem_Icc hf).1
    have hden : 0 < 1 + totalInf f / (n : ℝ) := by positivity
    have hlhs : (n : ℝ) * ((n : ℝ)⁻¹ * bbtPhi (influenceVec f)) = bbtPhi (influenceVec f) := by
      field_simp [hn_pos.ne']
    have hrhs : (n : ℝ) * ((n : ℝ)⁻¹ * totalInf f / (1 + (n : ℝ)⁻¹ * totalInf f)) =
        totalInf f / (1 + totalInf f / (n : ℝ)) := by
      rw [inv_mul_eq_div]
      field_simp [hn_pos.ne', hden.ne']
    linarith
  rw [log2_bbtInvariant_eq_neg_bbtPhi]
  linarith

/-- **Tight Jensen Lower Bound (Multiplicative Form)**: for $n > 0$ and any Boolean-valued
function $f$ on $n$ variables, $2^{-I(f)/(1 + I(f)/n)} \le \mu(f)$. -/
theorem rpow_jensen_le_bbtInvariant {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) :
    (2 : ℝ) ^ (- (totalInf f / (1 + totalInf f / (n : ℝ)))) ≤ bbtInvariant f := by
  have hlog := log2_bbtInvariant_ge_jensen hn hf
  rw [log2_bbtInvariant_eq_neg_bbtPhi] at hlog
  rw [bbtInvariant_eq_rpow_neg_bbtPhi]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two hlog

/-- For $n > 0$ and any Boolean-valued function $f$, the Jensen exponent bound always dominates
the coarse lower bound $-I(f) \le -I(f)/(1 + I(f)/n)$. -/
theorem jensen_bound_ge_coarse_bound {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) :
    - totalInf f ≤ - (totalInf f / (1 + totalInf f / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hI0 : 0 ≤ totalInf f := (totalInf_mem_Icc hf).1
  have hden : 1 ≤ 1 + totalInf f / (n : ℝ) := le_add_of_nonneg_right (div_nonneg hI0 hn_pos.le)
  have hle : totalInf f / (1 + totalInf f / (n : ℝ)) ≤ totalInf f := div_le_self hI0 hden
  linarith

/-- Whenever $n > 0$ and $I(f) > 0$, the Jensen exponent bound is strictly tighter than the coarse
lower bound $-I(f)$. -/
theorem jensen_bound_gt_coarse_bound_of_pos {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → ℝ}
    (hpos : 0 < totalInf f) :
    - totalInf f < - (totalInf f / (1 + totalInf f / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 1 < 1 + totalInf f / (n : ℝ) := lt_add_of_pos_right 1 (div_pos hpos hn_pos)
  have hlt : totalInf f / (1 + totalInf f / (n : ℝ)) < totalInf f := div_lt_self hpos hden
  linarith

/-- Whenever $n > 0$ and a Boolean-valued function $f$ has positive total influence $I(f) > 0$,
the coarse multiplicative lower bound $2^{-I(f)}$ is strictly smaller than $\mu(f)$. -/
theorem coarse_lower_lt_bbtInvariant_of_pos {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) (hpos : 0 < totalInf f) :
    (2 : ℝ) ^ (- totalInf f) < bbtInvariant f :=
  (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (jensen_bound_gt_coarse_bound_of_pos hn hpos)).trans_le (rpow_jensen_le_bbtInvariant hn hf)

/-! ### Section 3.3 (Part 2): Schur-Convexity, Influence Majorization, and Extremal Profiles -/

/-- Vector-level Banach–Butterfly contraction functional $\mu(\mathbf{x}) = 2^{-\Phi(\mathbf{x})}$
on $\mathbb{R}^n$. -/
def bbtVectorMu {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (2 : ℝ) ^ (- bbtPhi x)

lemma bbtVectorMu_def {n : ℕ} (x : Fin n → ℝ) :
    bbtVectorMu x = (2 : ℝ) ^ (- bbtPhi x) := by rfl

@[simp, grind =] lemma bbtVectorMu_apply {n : ℕ} (x : Fin n → ℝ) :
    bbtVectorMu x = (2 : ℝ) ^ (- ∑ ℓ : Fin n, x ℓ / (1 + x ℓ)) := by
  rw [bbtVectorMu_def, bbtPhi_apply]

/-- The BBT contraction invariant of $f$ equals `bbtVectorMu` evaluated on `influenceVec f`. -/
theorem bbtInvariant_eq_bbtVectorMu {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    bbtInvariant f = bbtVectorMu (influenceVec f) :=
  bbtInvariant_eq_rpow_neg_bbtPhi f

/-- Schur–Ostrowski strict derivative-difference inequality for $\varphi'(t) = 1 / (1 + t)^2$ on
$[0, \infty)$: for distinct $x, y \ge 0$, $(x - y)\,(\varphi'(x) - \varphi'(y)) < 0$. -/
theorem bbtScalarPhi_schurOstrowski_neg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    (x - y) * (1 / (1 + x) ^ 2 - 1 / (1 + y) ^ 2) < 0 := by
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hsum : 0 < 2 + x + y := by linarith
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hid : (x - y) * (1 / (1 + x) ^ 2 - 1 / (1 + y) ^ 2) =
      - ((x - y) ^ 2 * (2 + x + y) / ((1 + x) ^ 2 * (1 + y) ^ 2)) := by
    field_simp [hx1.ne', hy1.ne']
    ring
  rw [hid]
  have hpos : 0 < (x - y) ^ 2 * (2 + x + y) / ((1 + x) ^ 2 * (1 + y) ^ 2) := by positivity
  linarith

/-- Coordinate-permutation invariance of $\Phi(\mathbf{x}) = \sum_\ell x_\ell / (1 + x_\ell)$. -/
theorem isPermInvariant_bbtPhi (n : ℕ) : TauCeti.IsPermInvariant (@bbtPhi n) := by
  rw [TauCeti.isPermInvariant_iff]
  intro x σ
  rw [bbtPhi_def, bbtPhi_def]
  exact Equiv.sum_comp σ (fun ℓ ↦ bbtScalarPhi (x ℓ))

/-- Coordinate-permutation invariance of $\mu(\mathbf{x}) = 2^{-\Phi(\mathbf{x})}$. -/
theorem isPermInvariant_bbtVectorMu (n : ℕ) : TauCeti.IsPermInvariant (@bbtVectorMu n) := by
  rw [TauCeti.isPermInvariant_iff]
  intro x σ
  rw [bbtVectorMu_def, bbtVectorMu_def,
    TauCeti.isPermInvariant_iff.mp (isPermInvariant_bbtPhi n) x σ]

/-- Schur-concavity of $\Phi$ on the nonnegative orthant $[0, \infty)^n$. -/
theorem isSchurConcaveOn_nonneg_bbtPhi (n : ℕ) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ ℓ, 0 ≤ x ℓ} bbtPhi := by
  have h := strictConcaveOn_bbtScalarPhi.concaveOn.isSchurConcaveOn_sum (n := n)
  have hfun : (fun x : Fin n → ℝ ↦ ∑ ℓ : Fin n, bbtScalarPhi (x ℓ)) = bbtPhi :=
    funext fun x ↦ (bbtPhi_def x).symm
  simpa only [Set.mem_Ici, hfun] using h

/-- Schur-concavity of $\Phi$ on the unit hypercube $[0, 1]^n$. -/
theorem isSchurConcaveOn_unitCube_bbtPhi (n : ℕ) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ ℓ, x ℓ ∈ Set.Icc (0 : ℝ) 1} bbtPhi :=
  (isSchurConcaveOn_nonneg_bbtPhi n).mono fun _ hx ℓ ↦ (hx ℓ).1

/-- **Strict Schur-Concavity of $\Phi$**: if $\mathbf{x} \in [0, \infty)^n$ majorizes $\mathbf{y}$
(`TauCeti.MajorizedBy y x`, i.e. $\mathbf{y} \prec \mathbf{x}$) and $\mathbf{x}$ is not a
coordinate permutation of $\mathbf{y}$, then $\Phi(\mathbf{x}) < \Phi(\mathbf{y})$. -/
theorem bbtPhi_lt_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ ℓ, 0 ≤ x ℓ)
    (hmaj : TauCeti.MajorizedBy y x)
    (hperm : ¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) :
    bbtPhi x < bbtPhi y := by
  have hne : TauCeti.decSort y ≠ TauCeti.decSort x := fun hsort ↦
    hperm (TauCeti.decSort_eq_iff_exists_perm.mp hsort.symm)
  simpa only [bbtPhi_def] using
    hmaj.sum_comp_gt_of_strictConcaveOn strictConcaveOn_bbtScalarPhi hx hne

/-- Schur-convexity of $\mu(\mathbf{x}) = 2^{-\Phi(\mathbf{x})}$ on $[0, \infty)^n$. -/
theorem isSchurConvexOn_nonneg_bbtVectorMu (n : ℕ) :
    TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ ℓ, 0 ≤ x ℓ} bbtVectorMu := by
  have hanti : Antitone (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) :=
    fun a b hab ↦ Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hab)
  exact (isSchurConcaveOn_nonneg_bbtPhi n).comp_antitone hanti

/-- Schur-convexity of $\mu(\mathbf{x}) = 2^{-\Phi(\mathbf{x})}$ on $[0, 1]^n$. -/
theorem isSchurConvexOn_unitCube_bbtVectorMu (n : ℕ) :
    TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ ℓ, x ℓ ∈ Set.Icc (0 : ℝ) 1} bbtVectorMu :=
  (isSchurConvexOn_nonneg_bbtVectorMu n).mono fun _ hx ℓ ↦ (hx ℓ).1

/-- **Strict Schur-Convexity of $\mu$**: if $\mathbf{x} \in [0, \infty)^n$ majorizes $\mathbf{y}$
(`TauCeti.MajorizedBy y x`) and $\mathbf{x}$ is not a coordinate permutation of $\mathbf{y}$, then
$\mu(\mathbf{y}) < \mu(\mathbf{x})$. -/
theorem bbtVectorMu_gt_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ ℓ, 0 ≤ x ℓ)
    (hmaj : TauCeti.MajorizedBy y x)
    (hperm : ¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) :
    bbtVectorMu y < bbtVectorMu x := by
  rw [bbtVectorMu_def, bbtVectorMu_def]
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (neg_lt_neg (bbtPhi_lt_of_majorizedBy hx hmaj hperm))

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
  have hbij : Finset.univ.filter (fun i : Fin n ↦ i.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- For $n > 0$, the uniform vector $(I/n, \dots, I/n)$ is majorized by every vector
$\mathbf{x} \in \mathbb{R}^n$ with coordinate sum $\sum_\ell x_\ell = I$. -/
theorem uniformProfile_majorizedBy {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {I : ℝ}
    (hsum : ∑ ℓ : Fin n, x ℓ = I) :
    TauCeti.MajorizedBy (fun _ : Fin n ↦ I / (n : ℝ)) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort x)]
    set m := min k n
    have hmn : m ≤ n := min_le_right k n
    have hconst_anti : Antitone (fun _ : Fin n ↦ I / (n : ℝ)) := fun _ _ _ ↦ le_rfl
    rw [TauCeti.decSort_eq_self_of_antitone hconst_anti, TauCeti.prefixSum_def]
    simp only [Finset.sum_const, card_filter_val_lt hmn, nsmul_eq_mul]
    set u := TauCeti.decSort x
    have hu_anti : Antitone u := TauCeti.decSort_antitone x
    have hu_sum : ∑ i : Fin n, u i = I := (TauCeti.sum_decSort x).trans hsum
    rcases eq_or_ne m 0 with hm0 | hm_ne
    · rw [hm0]
      simp [TauCeti.prefixSum_zero]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
      rcases eq_or_lt_of_le hmn with hmeq | hmlt
      · rw [hmeq, TauCeti.prefixSum_of_le le_rfl, hu_sum, mul_div_cancel₀ I hn_pos.ne']
      · let A := Finset.univ.filter (fun i : Fin n ↦ i.val < m)
        let B := Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < m)
        have hAcard : A.card = m := card_filter_val_lt hmn
        have hpart : A ∪ B = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
          exact ⟨fun _ ↦ trivial, fun _ ↦ em (i.val < m)⟩
        have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
        have hBcard : B.card = n - m := by
          have hc := Finset.card_union_of_disjoint hdisj
          rw [hpart, Finset.card_univ, Fintype.card_fin, hAcard] at hc; omega
        let piv : Fin n := ⟨m - 1, by omega⟩
        have hA_ge : (m : ℝ) * u piv ≤ TauCeti.prefixSum m u := by
          rw [TauCeti.prefixSum_def]
          refine (by simp [hAcard] : (m : ℝ) * u piv = ∑ _i ∈ A, u piv).trans_le
            (Finset.sum_le_sum fun i hi ↦ ?_)
          exact hu_anti <| Fin.le_def.mpr <| by
            have := (Finset.mem_filter.mp hi).2; dsimp [piv]; omega
        have hB_le : ∑ i ∈ B, u i ≤ ((n - m : ℕ) : ℝ) * u piv := by
          refine (Finset.sum_le_sum (g := fun _ ↦ u piv) fun i hi ↦ ?_).trans_eq (by simp [hBcard])
          exact hu_anti <| Fin.le_def.mpr <| by
            have := (Finset.mem_filter.mp hi).2; dsimp [piv]; omega
        have htot : TauCeti.prefixSum m u + ∑ i ∈ B, u i = I := by
          rw [TauCeti.prefixSum_def, ← Finset.sum_union hdisj, hpart, hu_sum]
        have h1 : (m : ℝ) * ∑ i ∈ B, u i ≤ ((n : ℝ) - (m : ℝ)) * TauCeti.prefixSum m u := by
          have ha := mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg m)
          have hb := mul_le_mul_of_nonneg_left hA_ge (sub_nonneg.mpr (Nat.cast_le.mpr hmn))
          rw [Nat.cast_sub hmn] at ha; linarith
        rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith
  · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ I hn_pos.ne', hsum]

/-- Among vectors in $[0, \infty)^n$ with fixed coordinate sum $I$, the uniform vector
$(I/n, \dots, I/n)$ minimizes $\mu(\mathbf{x})$. -/
theorem bbtVectorMu_uniform_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {I : ℝ}
    (hx : ∀ ℓ, 0 ≤ x ℓ) (hsum : ∑ ℓ : Fin n, x ℓ = I) :
    bbtVectorMu (fun _ : Fin n ↦ I / (n : ℝ)) ≤ bbtVectorMu x := by
  have hI0 : 0 ≤ I := hsum ▸ Finset.sum_nonneg fun ℓ _ ↦ hx ℓ
  have hunif : ∀ ℓ : Fin n, 0 ≤ I / (n : ℝ) := fun _ ↦ div_nonneg hI0 (Nat.cast_nonneg n)
  exact TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_nonneg_bbtVectorMu n)
    hunif hx (uniformProfile_majorizedBy hn hsum)

/-- Among vectors in $[0, \infty)^n$ with fixed sum $I$, any non-uniform vector achieves strictly
larger $\mu(\mathbf{x})$ than the uniform profile $(I/n, \dots, I/n)$. -/
theorem bbtVectorMu_uniform_lt_of_ne {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {I : ℝ}
    (hx : ∀ ℓ, 0 ≤ x ℓ) (hsum : ∑ ℓ : Fin n, x ℓ = I)
    (hne : x ≠ fun _ : Fin n ↦ I / (n : ℝ)) :
    bbtVectorMu (fun _ : Fin n ↦ I / (n : ℝ)) < bbtVectorMu x :=
  bbtVectorMu_gt_of_majorizedBy hx (uniformProfile_majorizedBy hn hsum) fun ⟨_, hσ⟩ ↦ hne hσ

/-! #### Errata #1 Counterexample and Sharp Repairs for Fixed-Sum Maximization -/

/-- **Counterexample to Single-Coordinate Maximization on $[0, 1]^n$ for $I > 1$**: when $I > 1$,
no vector in $[0, 1]^n$ supported on at most one coordinate can have coordinate sum $I$. -/
theorem no_single_coord_unitCube_of_one_lt_sum {n : ℕ} {I : ℝ} (hI : 1 < I) :
    ¬ ∃ x : Fin n → ℝ,
      (∀ ℓ : Fin n, x ℓ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ ℓ : Fin n, x ℓ = I) ∧
      (Finset.univ.filter (fun ℓ : Fin n ↦ x ℓ ≠ 0)).card ≤ 1 := by
  rintro ⟨x, hx, hsum, hcard⟩
  let S := Finset.univ.filter (fun ℓ : Fin n ↦ x ℓ ≠ 0)
  have hsum_eq : ∑ ℓ : Fin n, x ℓ = ∑ ℓ ∈ S, x ℓ :=
    (Finset.sum_subset (Finset.subset_univ S) fun ℓ _ hnot ↦ by simpa [S] using hnot).symm
  have hle : ∑ ℓ ∈ S, x ℓ ≤ 1 := by
    calc
      ∑ ℓ ∈ S, x ℓ ≤ ∑ _ℓ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ (hx ℓ).2
      _ = (S.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  linarith

private lemma coordInf_walshChar {n : ℕ} (S : Finset (Fin n)) (ℓ : Fin n) :
    coordInf ℓ (walshChar S) = if ℓ ∈ S then 1 else 0 := by
  rw [coordInf_eq_sum_fourierCoeff_sq]
  have hsq : ∀ T : Finset (Fin n), fourierCoeff (walshChar S) T ^ 2 = if T = S then 1 else 0 :=
    fun T ↦ by
      rw [fourierCoeff_walshChar]
      by_cases hTS : S = T
      · subst hTS; simp
      · simp [hTS, Ne.symm hTS]
  simp_rw [hsq]
  by_cases hℓ : ℓ ∈ S <;> simp [hℓ]

/-- Concrete Boolean-function witness for the $[0, 1]^n$ single-coordinate obstruction: the
two-variable parity character `walshChar Finset.univ` on `Fin 2` is Boolean-valued, its influence
vector lies in $[0, 1]^2$ with total influence $2 > 1$, and no single-coordinate vector in
$[0, 1]^2$ has coordinate sum equal to its total influence. -/
theorem parity_fin2_unitCube_no_single_coord :
    let f : (Fin 2 → Bool) → ℝ := walshChar Finset.univ
    IsBoolValued f ∧
      (∀ ℓ : Fin 2, influenceVec f ℓ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ ℓ : Fin 2, influenceVec f ℓ) = 2 ∧
      ¬ ∃ x : Fin 2 → ℝ,
        (∀ ℓ : Fin 2, x ℓ ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ ℓ : Fin 2, x ℓ = ∑ ℓ : Fin 2, influenceVec f ℓ) ∧
        (Finset.univ.filter (fun ℓ : Fin 2 ↦ x ℓ ≠ 0)).card ≤ 1 := by
  intro f
  have hf : IsBoolValued f := fun x ↦ walshChar_eq_one_or_neg_one Finset.univ x
  have hsum : (∑ ℓ : Fin 2, influenceVec f ℓ) = 2 := by
    simp [f, influenceVec_apply, coordInf_walshChar]
  refine ⟨hf, fun ℓ ↦ by rw [influenceVec_apply]; exact coordInf_mem_Icc hf ℓ, hsum, ?_⟩
  rw [hsum]
  exact no_single_coord_unitCube_of_one_lt_sum one_lt_two

/-- Single-coordinate concentration profile $(I, 0, \dots, 0) \in \mathbb{R}^n$ for $n > 0$. -/
def singleCoordProfile (n : ℕ) (hn : 0 < n) (I : ℝ) : Fin n → ℝ :=
  fun ℓ ↦ if ℓ = ⟨0, hn⟩ then I else 0

lemma singleCoordProfile_def (n : ℕ) (hn : 0 < n) (I : ℝ) :
    singleCoordProfile n hn I = fun ℓ ↦ if ℓ = ⟨0, hn⟩ then I else 0 := by rfl

@[simp, grind =] lemma singleCoordProfile_apply (n : ℕ) (hn : 0 < n) (I : ℝ) (ℓ : Fin n) :
    singleCoordProfile n hn I ℓ = if ℓ = ⟨0, hn⟩ then I else 0 := by rfl

/-- Coordinate sum of `singleCoordProfile n hn I` equals $I$. -/
theorem sum_singleCoordProfile (n : ℕ) (hn : 0 < n) (I : ℝ) :
    ∑ ℓ : Fin n, singleCoordProfile n hn I ℓ = I := by
  simp [singleCoordProfile_apply]

/-- When $I \in [0, 1]$, `singleCoordProfile n hn I` lies in the unit hypercube $[0, 1]^n$. -/
theorem singleCoordProfile_mem_unitCube {n : ℕ} (hn : 0 < n) {I : ℝ}
    (hI : I ∈ Set.Icc (0 : ℝ) 1) (ℓ : Fin n) :
    singleCoordProfile n hn I ℓ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [singleCoordProfile_apply]
  split_ifs
  · exact hI
  · exact ⟨le_rfl, zero_le_one⟩

/-- Every nonnegative vector $\mathbf{x} \in [0, \infty)^n$ with coordinate sum $I$ is majorized by
`singleCoordProfile n hn I` $= (I, 0, \dots, 0)$. -/
theorem majorizedBy_singleCoordProfile {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {I : ℝ}
    (hx : ∀ ℓ, 0 ≤ x ℓ) (hsum : ∑ ℓ : Fin n, x ℓ = I) :
    TauCeti.MajorizedBy x (singleCoordProfile n hn I) := by
  have hI0 : 0 ≤ I := hsum ▸ Finset.sum_nonneg fun ℓ _ ↦ hx ℓ
  have hanti : Antitone (singleCoordProfile n hn I) := fun i j hij ↦ by
    simp only [singleCoordProfile_apply]
    split_ifs with hi hj hj
    · exact le_rfl
    · subst hi; exact absurd (Fin.ext (Nat.eq_zero_of_le_zero hij)) hj
    · exact hI0
    · exact le_rfl
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum.trans (sum_singleCoordProfile n hn I).symm⟩
  rw [TauCeti.decSort_eq_self_of_antitone hanti]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [TauCeti.prefixSum_zero]
  · have hps_single : TauCeti.prefixSum k (singleCoordProfile n hn I) = I := by
      rw [TauCeti.prefixSum_def]
      have hmem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
        simp [hk_pos]
      rw [← Finset.add_sum_erase _ _ hmem, singleCoordProfile_apply]
      simp only [↓reduceIte]
      have hzero : ∑ i ∈ (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).erase ⟨0, hn⟩,
          singleCoordProfile n hn I i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [singleCoordProfile_apply, (Finset.mem_erase.mp hi).1]
      rw [hzero, add_zero]
    rw [hps_single, TauCeti.prefixSum_def]
    have hdec_nonneg : ∀ i : Fin n, 0 ≤ TauCeti.decSort x i := fun i ↦ by
      rw [TauCeti.decSort_eq_comp_sortDesc]; exact hx _
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), TauCeti.decSort x i ≤
          ∑ i : Fin n, TauCeti.decSort x i := Finset.sum_le_univ_sum_of_nonneg hdec_nonneg
      _ = I := (TauCeti.sum_decSort x).trans hsum

/-- **Sharp Repair on $[0, \infty)^n$ (and on $[0, 1]^n$ when $I \le 1$)**: among all nonnegative
vectors $\mathbf{x} \in [0, \infty)^n$ with sum $I$, `singleCoordProfile n hn I` maximizes
$\mu(\mathbf{x})$. -/
theorem bbtVectorMu_le_singleCoordProfile {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {I : ℝ}
    (hx : ∀ ℓ, 0 ≤ x ℓ) (hsum : ∑ ℓ : Fin n, x ℓ = I) :
    bbtVectorMu x ≤ bbtVectorMu (singleCoordProfile n hn I) := by
  have hI0 : 0 ≤ I := hsum ▸ Finset.sum_nonneg fun ℓ _ ↦ hx ℓ
  have hsingle_nn : ∀ ℓ : Fin n, 0 ≤ singleCoordProfile n hn I ℓ := fun ℓ ↦ by
    rw [singleCoordProfile_apply]; split_ifs <;> [exact hI0; exact le_rfl]
  exact TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_nonneg_bbtVectorMu n)
    hx hsingle_nn (majorizedBy_singleCoordProfile hn hx hsum)

/-- Greedy box-packed concentration profile on $[0, 1]^n$ with sum $I \in [0, n]$, given by
$(\min(1, \max(0, I - \ell)))_{\ell = 0}^{n - 1} =
(\underbrace{1, \dots, 1}_{\lfloor I \rfloor}, I - \lfloor I \rfloor, 0, \dots, 0)$. -/
def boxPackedProfile (n : ℕ) (I : ℝ) : Fin n → ℝ :=
  fun ℓ ↦ min 1 (max 0 (I - (ℓ.val : ℝ)))

lemma boxPackedProfile_def (n : ℕ) (I : ℝ) :
    boxPackedProfile n I = fun ℓ ↦ min 1 (max 0 (I - (ℓ.val : ℝ))) := by rfl

@[simp, grind =] lemma boxPackedProfile_apply (n : ℕ) (I : ℝ) (ℓ : Fin n) :
    boxPackedProfile n I ℓ = min 1 (max 0 (I - (ℓ.val : ℝ))) := by rfl

/-- Every coordinate of `boxPackedProfile n I` lies in $[0, 1]$. -/
theorem boxPackedProfile_mem_Icc (n : ℕ) (I : ℝ) (ℓ : Fin n) :
    boxPackedProfile n I ℓ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [boxPackedProfile_apply]
  exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

/-- `boxPackedProfile n I` is coordinatewise antitone (nonincreasing). -/
theorem boxPackedProfile_antitone (n : ℕ) (I : ℝ) : Antitone (boxPackedProfile n I) := by
  intro i j hij
  simp only [boxPackedProfile_apply]
  have hij_cast : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
  exact min_le_min_left 1 (max_le_max_left 0 (by linarith))

/-- For $k \le n$ and $I \ge 0$, the length-$k$ prefix sum of `boxPackedProfile n I` equals
$\min(k, I)$. -/
theorem prefixSum_boxPackedProfile {n k : ℕ} (hk : k ≤ n) {I : ℝ} (hI : 0 ≤ I) :
    TauCeti.prefixSum k (boxPackedProfile n I) = min (k : ℝ) I := by
  induction k with
  | zero => rw [TauCeti.prefixSum_zero, Nat.cast_zero, min_eq_left hI]
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_le hk
    rw [TauCeti.prefixSum_succ hm_lt, ih hm_lt.le, boxPackedProfile_apply]
    simp only [Nat.cast_succ]
    rcases le_total I (m : ℝ) with hIm | hmI
    · have hmax : max 0 (I - (m : ℝ)) = 0 := max_eq_left (by linarith)
      rw [min_eq_right hIm, hmax, min_eq_right zero_le_one, add_zero,
        min_eq_right (by linarith : I ≤ (m : ℝ) + 1)]
    · rcases le_total I ((m : ℝ) + 1) with hIm1 | hm1I
      · have hmax : max 0 (I - (m : ℝ)) = I - (m : ℝ) := max_eq_right (by linarith)
        rw [min_eq_left hmI, hmax, min_eq_right (by linarith : I - (m : ℝ) ≤ 1), min_eq_right hIm1]
        ring
      · have hmax : max 0 (I - (m : ℝ)) = I - (m : ℝ) := max_eq_right (by linarith)
        rw [min_eq_left hmI, hmax, min_eq_left (by linarith : 1 ≤ I - (m : ℝ)), min_eq_left hm1I]

/-- For $I \in [0, n]$, the coordinates of `boxPackedProfile n I` sum to $I$. -/
theorem sum_boxPackedProfile {n : ℕ} {I : ℝ} (hI : I ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
    ∑ ℓ : Fin n, boxPackedProfile n I ℓ = I := by
  rw [← TauCeti.prefixSum_of_le le_rfl, prefixSum_boxPackedProfile le_rfl hI.1, min_eq_right hI.2]

/-- **Extremal Majorization on $[0, 1]^n$**: every vector $\mathbf{x} \in [0, 1]^n$ with coordinate
sum $I$ is majorized by `boxPackedProfile n I`. -/
theorem majorizedBy_boxPackedProfile {n : ℕ} {x : Fin n → ℝ} {I : ℝ}
    (hx : ∀ ℓ : Fin n, x ℓ ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ ℓ : Fin n, x ℓ = I) :
    TauCeti.MajorizedBy x (boxPackedProfile n I) := by
  have hI0 : 0 ≤ I := hsum ▸ Finset.sum_nonneg fun ℓ _ ↦ (hx ℓ).1
  have hIn : I ≤ (n : ℝ) := hsum ▸
    (Finset.sum_le_sum fun ℓ _ ↦ (hx ℓ).2).trans_eq (by simp)
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum.trans (sum_boxPackedProfile ⟨hI0, hIn⟩).symm⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort (boxPackedProfile n I)),
    TauCeti.decSort_eq_self_of_antitone (boxPackedProfile_antitone n I),
    prefixSum_boxPackedProfile (min_le_right k n) hI0]
  set m := min k n
  have hmn : m ≤ n := min_le_right k n
  have hdec_mem : ∀ i : Fin n, TauCeti.decSort x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact hx _
  refine le_min ?_ ?_
  · rw [TauCeti.prefixSum_def]
    exact (Finset.sum_le_sum fun i _ ↦ (hdec_mem i).2).trans_eq (by simp [card_filter_val_lt hmn])
  · rw [TauCeti.prefixSum_def]
    exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hdec_mem i).1).trans_eq
      ((TauCeti.sum_decSort x).trans hsum)

/-- **Sharp Repair on $[0, 1]^n$**: for every $\mathbf{x} \in [0, 1]^n$ with coordinate sum $I$,
$\mu(\mathbf{x}) \le \mu(\mathrm{boxPackedProfile}\,n\,I)$. -/
theorem bbtVectorMu_le_boxPackedProfile {n : ℕ} {x : Fin n → ℝ} {I : ℝ}
    (hx : ∀ ℓ : Fin n, x ℓ ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ ℓ : Fin n, x ℓ = I) :
    bbtVectorMu x ≤ bbtVectorMu (boxPackedProfile n I) :=
  TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_unitCube_bbtVectorMu n)
    hx (boxPackedProfile_mem_Icc n I) (majorizedBy_boxPackedProfile hx hsum)

/-- Strict optimality of `boxPackedProfile n I` on $[0, 1]^n$: for $\mathbf{x} \in [0, 1]^n$ with
sum $I$, $\mu(\mathbf{x}) < \mu(\mathrm{boxPackedProfile}\,n\,I)$ holds if and only if $\mathbf{x}$
is not a coordinate permutation of `boxPackedProfile n I`. -/
theorem bbtVectorMu_lt_boxPackedProfile_iff {n : ℕ} {x : Fin n → ℝ} {I : ℝ}
    (hx : ∀ ℓ : Fin n, x ℓ ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ ℓ : Fin n, x ℓ = I) :
    bbtVectorMu x < bbtVectorMu (boxPackedProfile n I) ↔
      ¬ ∃ σ : Equiv.Perm (Fin n), x = boxPackedProfile n I ∘ σ := by
  refine ⟨fun hlt ⟨σ, hσ⟩ ↦ ?_, fun hperm ↦ ?_⟩
  · rw [hσ, TauCeti.isPermInvariant_iff.mp (isPermInvariant_bbtVectorMu n)
      (boxPackedProfile n I) σ] at hlt
    exact lt_irrefl _ hlt
  · refine bbtVectorMu_gt_of_majorizedBy (fun ℓ ↦ (boxPackedProfile_mem_Icc n I ℓ).1)
      (majorizedBy_boxPackedProfile hx hsum) fun ⟨σ, hσ⟩ ↦ hperm ⟨σ.symm, ?_⟩
    ext ℓ
    simpa [Function.comp_apply] using congr_fun hσ.symm (σ.symm ℓ)

/-! #### Strict Ordering of Boolean Functions by Influence Majorization -/

/-- Influence majorization implies equal total influence $I(f) = I(g)$. -/
theorem totalInf_eq_of_influence_majorized {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hmaj : TauCeti.MajorizedBy (influenceVec g) (influenceVec f)) :
    totalInf f = totalInf g := by
  rw [← sum_influenceVec f, ← sum_influenceVec g]
  exact hmaj.sum_eq.symm

/-- Non-strict ordering of Boolean functions under influence majorization on $[0, 1]^n$. -/
theorem bbtInvariant_le_of_influence_majorized {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hmaj : TauCeti.MajorizedBy (influenceVec g) (influenceVec f)) :
    bbtInvariant g ≤ bbtInvariant f := by
  rw [bbtInvariant_eq_bbtVectorMu, bbtInvariant_eq_bbtVectorMu]
  exact TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_unitCube_bbtVectorMu n)
    (fun ℓ ↦ by rw [influenceVec_apply]; exact coordInf_mem_Icc hg ℓ)
    (fun ℓ ↦ by rw [influenceVec_apply]; exact coordInf_mem_Icc hf ℓ) hmaj

/-- **Strict Ordering by Influence Majorization**: if the influence vector of $f$ majorizes that of
$g$ (`TauCeti.MajorizedBy (influenceVec g) (influenceVec f)`) and the two influence vectors are not
coordinate permutations of each other, then $\mu(g) < \mu(f)$. -/
theorem bbtInvariant_gt_of_influence_majorized {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hmaj : TauCeti.MajorizedBy (influenceVec g) (influenceVec f))
    (hperm : ¬ ∃ σ : Equiv.Perm (Fin n), influenceVec f = influenceVec g ∘ σ) :
    bbtInvariant g < bbtInvariant f := by
  rw [bbtInvariant_eq_bbtVectorMu, bbtInvariant_eq_bbtVectorMu]
  exact bbtVectorMu_gt_of_majorizedBy
    (fun ℓ ↦ by rw [influenceVec_apply]; exact coordInf_nonneg ℓ f) hmaj hperm

/-- Equivalent equal-total-influence formulation: if $I(f) = I(g)$, `influenceVec g` is weakly
submajorized by `influenceVec f`, and the influence vectors are not coordinate permutations of one
another, then $\mu(g) < \mu(f)$. -/
theorem bbtInvariant_gt_of_totalInf_eq_and_weaklySubmajorizedBy {n : ℕ}
    {f g : (Fin n → Bool) → ℝ} (hI : totalInf f = totalInf g)
    (hsub : TauCeti.WeaklySubmajorizedBy (influenceVec g) (influenceVec f))
    (hperm : ¬ ∃ σ : Equiv.Perm (Fin n), influenceVec f = influenceVec g ∘ σ) :
    bbtInvariant g < bbtInvariant f :=
  bbtInvariant_gt_of_influence_majorized
    (TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr
      ⟨hsub, by rw [sum_influenceVec, sum_influenceVec, hI]⟩)
    hperm

/-! ### Section 3.3 (Part 3): Canonical Scaling Classes -/

private lemma isTheta_neg_log2_bbtInvariant_totalInf {α : Type*} {l : Filter α} {d : α → ℕ}
    {F : ∀ a : α, (Fin (d a) → Bool) → ℝ} (hF : ∀ a, IsBoolValued (F a)) :
    Asymptotics.IsTheta l
      (fun a ↦ - Real.logb 2 (bbtInvariant (F a)))
      (fun a ↦ totalInf (F a)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
  · exact Filter.Eventually.of_forall fun a ↦ by
      obtain ⟨hlo, hhi⟩ := bbtPhi_influenceVec_bounds (hF a)
      have h0 : 0 ≤ totalInf (F a) := totalInf_nonneg _
      rw [log2_bbtInvariant_eq_neg_bbtPhi, neg_neg, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg h0, one_mul]
      exact hhi
  · exact Filter.Eventually.of_forall fun a ↦ by
      obtain ⟨hlo, _⟩ := bbtPhi_influenceVec_bounds (hF a)
      have h0 : 0 ≤ totalInf (F a) := totalInf_nonneg _
      rw [log2_bbtInvariant_eq_neg_bbtPhi, neg_neg, Real.norm_of_nonneg h0,
        Real.norm_of_nonneg (by linarith)]
      linarith

/-! #### (i) Parity -/

/-- The $n$-variable parity function $\chi_{[n]}(x) = \prod_{\ell=0}^{n-1} \sigma(x_\ell)$. -/
def parityFun (n : ℕ) : (Fin n → Bool) → ℝ :=
  walshChar Finset.univ

lemma parityFun_def (n : ℕ) : parityFun n = walshChar Finset.univ := by rfl

@[simp, grind =] lemma parityFun_apply (n : ℕ) (x : Fin n → Bool) :
    parityFun n x = ∏ ℓ : Fin n, boolSign (x ℓ) := by
  rw [parityFun_def, walshChar_def]

/-- `parityFun n` is Boolean-valued ($\pm 1$). -/
theorem isBoolValued_parityFun (n : ℕ) : IsBoolValued (parityFun n) :=
  fun x ↦ walshChar_eq_one_or_neg_one Finset.univ x

/-- Every coordinate of `parityFun n` has unit influence $\mathrm{Inf}_\ell = 1$. -/
@[simp] theorem coordInf_parityFun (n : ℕ) (ℓ : Fin n) : coordInf ℓ (parityFun n) = 1 := by
  simp [parityFun_def, coordInf_walshChar]

/-- Every adaptive Banach exponent of `parityFun n` equals $p_\ell = 2$. -/
theorem bbtExp_parityFun (n : ℕ) (ℓ : Fin n) : bbtExp ℓ (parityFun n) = 2 := by
  rw [bbtExp_apply, coordInf_parityFun]
  norm_num

/-- Total influence of `parityFun n` equals $n$. -/
@[simp] theorem totalInf_parityFun (n : ℕ) : totalInf (parityFun n) = (n : ℝ) := by
  rw [totalInf_def]
  simp

/-- Exact BBT contraction invariant of `parityFun n`: $\mu(\mathrm{Parity}_n) = 2^{-n/2}$. -/
theorem bbtInvariant_parityFun (n : ℕ) :
    bbtInvariant (parityFun n) = (2 : ℝ) ^ (- (n : ℝ) / 2) := by
  rw [bbtInvariant_eq_rpow_neg_bbtPhi, bbtPhi_apply]
  simp only [influenceVec_apply, coordInf_parityFun]
  norm_num
  ring_nf

/-- For $n > 0$, the Jensen lower bound matches $\log_2 \mu(\mathrm{Parity}_n) = -n/2$ with
equality. -/
theorem jensen_bound_eq_log2_bbtInvariant_parityFun {n : ℕ} (hn : 0 < n) :
    - (totalInf (parityFun n) / (1 + totalInf (parityFun n) / (n : ℝ))) =
      Real.logb 2 (bbtInvariant (parityFun n)) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [totalInf_parityFun, bbtInvariant_parityFun, Real.logb_rpow two_pos one_lt_two.ne',
    div_self hn_ne]
  ring

/-! #### (ii) Odd Majority -/

/-- By permutation symmetry of `majorityFun k` on $2k + 1$ variables, every coordinate influence
equals $I(\mathrm{Maj}_{2k+1}) / (2k + 1)$. -/
theorem coordInf_majorityFun_eq_div (k : ℕ) (ℓ : Fin (2 * k + 1)) :
    coordInf ℓ (majorityFun k) = totalInf (majorityFun k) / ((2 * k + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  rw [coordInf_majorityFun, totalInf_majorityFun]
  field_simp [hn_pos.ne']

/-- Exact BBT contraction invariant of odd majority on $n = 2k + 1$ variables:
$\mu(\mathrm{Maj}_{2k+1}) = 2^{-(2k+1) I / ((2k+1) + I)}$ where $I = I(\mathrm{Maj}_{2k+1})$. -/
theorem bbtInvariant_majorityFun (k : ℕ) :
    bbtInvariant (majorityFun k) =
      (2 : ℝ) ^ (- (((2 * k + 1 : ℕ) : ℝ) * totalInf (majorityFun k) /
        (((2 * k + 1 : ℕ) : ℝ) + totalInf (majorityFun k)))) := by
  set N : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  set I : ℝ := totalInf (majorityFun k)
  have hN : 0 < N := by positivity
  have hI0 : 0 ≤ I := totalInf_nonneg _
  have hNI : 0 < N + I := by linarith
  have hphi : bbtPhi (influenceVec (majorityFun k)) = N * I / (N + I) := by
    rw [bbtPhi_apply]
    simp_rw [influenceVec_apply, coordInf_majorityFun_eq_div]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change N * (I / N / (1 + I / N)) = N * I / (N + I)
    have hden : 1 + I / N ≠ 0 := by positivity
    field_simp [hN.ne', hNI.ne', hden]
  rw [bbtInvariant_eq_rpow_neg_bbtPhi, hphi]

/-- Asymptotic contraction scaling of odd majority:
$-\log_2 \mu(\mathrm{Maj}_{2k+1}) = \Theta(\sqrt{2k + 1})$ as $k \to \infty$. -/
theorem isTheta_neg_log2_bbtInvariant_majorityFun :
    Asymptotics.IsTheta Filter.atTop
      (fun k : ℕ ↦ - Real.logb 2 (bbtInvariant (majorityFun k)))
      (fun k : ℕ ↦ Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) :=
  (isTheta_neg_log2_bbtInvariant_totalInf isBoolValued_majorityFun).trans
    isTheta_totalInf_majorityFun

/-! #### (iii) Dictator -/

/-- The $k$-th dictator function $x \mapsto \sigma(x_k)$ on $n$ Boolean variables. -/
def dictatorFun (n : ℕ) (k : Fin n) (x : Fin n → Bool) : ℝ :=
  boolSign (x k)

lemma dictatorFun_def (n : ℕ) (k : Fin n) :
    dictatorFun n k = fun x ↦ boolSign (x k) := by rfl

@[simp, grind =] lemma dictatorFun_apply (n : ℕ) (k : Fin n) (x : Fin n → Bool) :
    dictatorFun n k x = boolSign (x k) := by rfl

private lemma dictatorFun_eq_walshChar (n : ℕ) (k : Fin n) :
    dictatorFun n k = walshChar {k} := by
  ext x
  rw [dictatorFun_apply, walshChar_singleton]

/-- `dictatorFun n k` is Boolean-valued ($\pm 1$). -/
theorem isBoolValued_dictatorFun (n : ℕ) (k : Fin n) : IsBoolValued (dictatorFun n k) :=
  fun x ↦ boolSign_eq_one_or_neg_one (x k)

/-- Coordinate influences of `dictatorFun n k`: $\mathrm{Inf}_\ell = 1$ for $\ell = k$ and $0$
otherwise. -/
theorem coordInf_dictatorFun {n : ℕ} (k ℓ : Fin n) :
    coordInf ℓ (dictatorFun n k) = if ℓ = k then 1 else 0 := by
  rw [dictatorFun_eq_walshChar, coordInf_walshChar]
  simp

/-- Total influence of `dictatorFun n k` equals $1$. -/
@[simp] theorem totalInf_dictatorFun {n : ℕ} (k : Fin n) :
    totalInf (dictatorFun n k) = 1 := by
  rw [totalInf_def]
  simp [coordInf_dictatorFun]

/-- Dimension-independent BBT contraction invariant of a dictator:
$\mu(\mathrm{Dict}_{n, k}) = 2^{-1/2}$. -/
theorem bbtInvariant_dictatorFun {n : ℕ} (k : Fin n) :
    bbtInvariant (dictatorFun n k) = (2 : ℝ) ^ (- (1 / 2 : ℝ)) := by
  have hphi : bbtPhi (influenceVec (dictatorFun n k)) = 1 / 2 := by
    rw [bbtPhi_apply]
    have hterm : ∀ ℓ : Fin n,
        influenceVec (dictatorFun n k) ℓ / (1 + influenceVec (dictatorFun n k) ℓ) =
          if ℓ = k then (1 / 2 : ℝ) else 0 := fun ℓ ↦ by
      rw [influenceVec_apply, coordInf_dictatorFun]
      split_ifs <;> norm_num
    simp_rw [hterm]
    simp
  rw [bbtInvariant_eq_rpow_neg_bbtPhi, hphi]

/-! #### (iv) Tribes: Width $\lceil \log_2 n \rceil$ Counterexample and Ben-Or–Linial Repair -/

/-- Coordinate index $t \cdot w + j \in \mathrm{Fin}\,n$ of position $j$ in tribe $t$. -/
def tribeCoordIdx {n w : ℕ} (t : Fin (n / w)) (j : Fin w) : Fin n :=
  ⟨t.val * w + j.val,
    calc
      t.val * w + j.val < t.val * w + w := Nat.add_lt_add_left j.isLt _
      _ = (t.val + 1) * w := (Nat.succ_mul t.val w).symm
      _ ≤ (n / w) * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt t.isLt)
      _ ≤ n := Nat.div_mul_le_self n w⟩

lemma tribeCoordIdx_def {n w : ℕ} (t : Fin (n / w)) (j : Fin w) :
    (tribeCoordIdx t j).val = t.val * w + j.val := by rfl

@[simp, grind =] lemma val_tribeCoordIdx {n w : ℕ} (t : Fin (n / w)) (j : Fin w) :
    (tribeCoordIdx t j : ℕ) = t.val * w + j.val := by rfl

/-- Disjoint OR-of-ANDs on $n$ variables of tribe width $w$: when $w \ge 1$, partitions the first
$\lfloor n / w \rfloor \cdot w$ coordinates into $\lfloor n / w \rfloor$ disjoint tribes of width
$w$, returning $-1$ if at least one tribe is identically `true` and $+1$ otherwise (returning $+1$
when $w = 0$). -/
def disjointOrOfAnds (n w : ℕ) (x : Fin n → Bool) : ℝ :=
  if 1 ≤ w then
    if ∃ t : Fin (n / w), ∀ j : Fin w, x (tribeCoordIdx t j) = true then -1 else 1
  else 1

lemma disjointOrOfAnds_def (n w : ℕ) (x : Fin n → Bool) :
    disjointOrOfAnds n w x =
      if 1 ≤ w then
        if ∃ t : Fin (n / w), ∀ j : Fin w, x (tribeCoordIdx t j) = true then -1 else 1
      else 1 := by rfl

lemma disjointOrOfAnds_apply_of_one_le {n w : ℕ} (hw : 1 ≤ w) (x : Fin n → Bool) :
    disjointOrOfAnds n w x =
      if ∃ t : Fin (n / w), ∀ j : Fin w, x (tribeCoordIdx t j) = true then -1 else 1 := by
  rw [disjointOrOfAnds_def]
  simp only [hw, ↓reduceIte]

/-- `disjointOrOfAnds n w` is Boolean-valued ($\pm 1$). -/
theorem isBoolValued_disjointOrOfAnds (n w : ℕ) : IsBoolValued (disjointOrOfAnds n w) := by
  intro x
  rw [disjointOrOfAnds_def]
  split_ifs <;> simp

private lemma card_subcube_true {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ i ∈ S, x i = true)).card =
      2 ^ (n - S.card) := by
  let U := Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ i ∈ S, x i = true)
  let P := Sᶜ.powerset
  have hbij : U.card = P.card := by
    refine Finset.card_bij
      (fun x _ ↦ Finset.univ.filter (fun i : Fin n ↦ x i = false))
      (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ heq ↦ ?_)
      (fun T hT ↦ ?_)
    · rw [Finset.mem_powerset]
      intro i hi
      have hx_false : x i = false := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_compl]
      intro hiS
      have hx_true : x i = true := (Finset.mem_filter.mp hx).2 i hiS
      exact Bool.false_ne_true (hx_false.symm.trans hx_true)
    · ext i
      have hiff := Finset.ext_iff.mp heq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      cases hx₁ : x₁ i <;> cases hx₂ : x₂ i <;> simp_all
    · refine ⟨fun i ↦ decide (i ∉ T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiS ↦
        decide_eq_true fun hiT ↦ (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hiT)) hiS⟩, ?_⟩
      ext i; simp
  rw [hbij, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

/-- Unused coordinates $\ell \ge \lfloor n / w \rfloor \cdot w$ have zero coordinate influence in
`disjointOrOfAnds n w`. -/
theorem coordInf_disjointOrOfAnds_eq_zero_of_ge {n w : ℕ} (hw : 1 ≤ w) {ℓ : Fin n}
    (hℓ : (n / w) * w ≤ ℓ.val) :
    coordInf ℓ (disjointOrOfAnds n w) = 0 := by
  rw [(coordInf_eq_prob_and_fourier (isBoolValued_disjointOrOfAnds n w) ℓ).1]
  have hempty : Finset.univ.filter
      (fun x : Fin n → Bool ↦
        disjointOrOfAnds n w x ≠ disjointOrOfAnds n w (flipCoord ℓ x)) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_not]
    rw [disjointOrOfAnds_apply_of_one_le hw, disjointOrOfAnds_apply_of_one_le hw]
    have hiff : (∃ t : Fin (n / w), ∀ j : Fin w, x (tribeCoordIdx t j) = true) ↔
        (∃ t : Fin (n / w), ∀ j : Fin w, flipCoord ℓ x (tribeCoordIdx t j) = true) := by
      refine exists_congr fun t ↦ forall_congr' fun j ↦ ?_
      have hne : tribeCoordIdx t j ≠ ℓ := fun heq ↦ by
        have hv : t.val * w + j.val = ℓ.val := congr_arg Fin.val heq
        have hlt_prod : t.val * w + j.val < (n / w) * w :=
          (Nat.add_lt_add_left j.isLt _).trans_le
            ((Nat.succ_mul t.val w).symm ▸ Nat.mul_le_mul_right w (Nat.succ_le_of_lt t.isLt))
        omega
      rw [flipCoord_of_ne x hne]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.mp h₁) h₂
    · exact absurd (hiff.mpr h₂) h₁
    · rfl
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Every coordinate influence of `disjointOrOfAnds n w` ($w \ge 1$) is at most $2 / 2^w$. -/
theorem coordInf_disjointOrOfAnds_le {n w : ℕ} (hw : 1 ≤ w) (ℓ : Fin n) :
    coordInf ℓ (disjointOrOfAnds n w) ≤ (2 : ℝ) / (2 : ℝ) ^ w := by
  rcases le_or_gt ((n / w) * w) ℓ.val with hge | hlt
  · rw [coordInf_disjointOrOfAnds_eq_zero_of_ge hw hge]
    positivity
  · rw [(coordInf_eq_prob_and_fourier (isBoolValued_disjointOrOfAnds n w) ℓ).1]
    have hw_pos : 0 < w := hw
    have hdiv_lt : ℓ.val / w < n / w := (Nat.div_lt_iff_lt_mul hw_pos).mpr hlt
    let t₀ : Fin (n / w) := ⟨ℓ.val / w, hdiv_lt⟩
    let j₀ : Fin w := ⟨ℓ.val % w, Nat.mod_lt _ hw_pos⟩
    let emb : Fin w ↪ Fin n :=
      ⟨fun j ↦ tribeCoordIdx t₀ j,
       fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congr_arg Fin.val h))⟩
    let S : Finset (Fin n) := (Finset.univ.erase j₀).map emb
    have hScard : S.card = w - 1 := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
        Fintype.card_fin]
    have hsub : Finset.univ.filter
        (fun x : Fin n → Bool ↦
          disjointOrOfAnds n w x ≠ disjointOrOfAnds n w (flipCoord ℓ x)) ⊆
        Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ i ∈ S, x i = true) := by
      intro x hx
      have hneq : disjointOrOfAnds n w x ≠ disjointOrOfAnds n w (flipCoord ℓ x) :=
        (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, fun i hi ↦ ?_⟩
      obtain ⟨j, hj_erase, rfl⟩ := Finset.mem_map.mp hi
      have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj_erase
      by_contra hfalse
      have hx_false : x (emb j) = false := Bool.eq_false_iff.mpr hfalse
      have hemb_ne_ℓ : emb j ≠ ℓ := fun heq ↦ hj_ne <| Fin.ext <| by
        have hv : (ℓ.val / w) * w + j.val = ℓ.val := congr_arg Fin.val heq
        have hdm : w * (ℓ.val / w) + ℓ.val % w = ℓ.val := Nat.div_add_mod ℓ.val w
        have hcomm : w * (ℓ.val / w) = (ℓ.val / w) * w := Nat.mul_comm _ _
        dsimp [j₀]; omega
      have hflip_false : flipCoord ℓ x (emb j) = false := by
        rw [flipCoord_of_ne x hemb_ne_ℓ, hx_false]
      apply hneq
      rw [disjointOrOfAnds_apply_of_one_le hw, disjointOrOfAnds_apply_of_one_le hw]
      have hiff : (∃ t : Fin (n / w), ∀ j' : Fin w, x (tribeCoordIdx t j') = true) ↔
          (∃ t : Fin (n / w), ∀ j' : Fin w, flipCoord ℓ x (tribeCoordIdx t j') = true) := by
        refine exists_congr fun t ↦ ?_
        by_cases ht : t = t₀
        · subst ht
          have hx0 : x (tribeCoordIdx t₀ j) = false := hx_false
          have hf0 : flipCoord ℓ x (tribeCoordIdx t₀ j) = false := hflip_false
          exact ⟨fun hall ↦ (Bool.false_ne_true (hx0.symm.trans (hall j))).elim,
            fun hall ↦ (Bool.false_ne_true (hf0.symm.trans (hall j))).elim⟩
        · refine forall_congr' fun j' ↦ ?_
          have hne' : tribeCoordIdx t j' ≠ ℓ := fun heq ↦ ht <| Fin.ext <| by
            have hv : t.val * w + j'.val = ℓ.val := congr_arg Fin.val heq
            have hdiv : (t.val * w + j'.val) / w = t.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt j'.isLt, add_zero]
            rw [hv] at hdiv; exact hdiv.symm
          rw [flipCoord_of_ne x hne']
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (hiff.mp h₁) h₂
      · exact absurd (hiff.mpr h₂) h₁
      · rfl
    have hcard_le : (Finset.univ.filter
        (fun x : Fin n → Bool ↦
          disjointOrOfAnds n w x ≠ disjointOrOfAnds n w (flipCoord ℓ x))).card ≤
        2 ^ (n - (w - 1)) := by
      rw [← hScard, ← card_subcube_true S]
      exact Finset.card_le_card hsub
    have hw_le_n : w ≤ n := by
      have h1 : 1 ≤ n / w := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hdiv_lt)
      have h2 := Nat.mul_le_mul_right w h1
      have h3 := Nat.div_mul_le_self n w
      omega
    have hexp : n - (w - 1) + w = n + 1 := by omega
    have hpow_eq : (2 : ℝ) ^ (n - (w - 1)) / (2 : ℝ) ^ n = (2 : ℝ) / (2 : ℝ) ^ w := by
      rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, hexp, pow_succ, mul_comm]
    calc
      ((Finset.univ.filter (fun x : Fin n → Bool ↦
          disjointOrOfAnds n w x ≠ disjointOrOfAnds n w (flipCoord ℓ x))).card : ℝ) /
          (2 : ℝ) ^ n ≤
          ((2 ^ (n - (w - 1)) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = (2 : ℝ) / (2 : ℝ) ^ w := by push_cast; exact hpow_eq

/-- **Errata #2 Counterexample (Total Influence)**: for every $n \ge 2$, the disjoint OR-of-ANDs
of literal width $w = \lceil \log_2 n \rceil$ (`Nat.clog 2 n`) has total influence at most $2$. -/
theorem totalInf_disjointOrOfAnds_clog_le {n : ℕ} (hn : 2 ≤ n) :
    totalInf (disjointOrOfAnds n (Nat.clog 2 n)) ≤ 2 := by
  have hw : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two hn
  have hn_le_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  have hcast : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast hn_le_pow
  rw [totalInf_def]
  calc
    ∑ ℓ : Fin n, coordInf ℓ (disjointOrOfAnds n (Nat.clog 2 n)) ≤
        ∑ _ℓ : Fin n, (2 : ℝ) / (2 : ℝ) ^ Nat.clog 2 n :=
      Finset.sum_le_sum fun ℓ _ ↦ coordInf_disjointOrOfAnds_le hw ℓ
    _ = (n : ℝ) * ((2 : ℝ) / (2 : ℝ) ^ Nat.clog 2 n) := by simp
    _ = 2 * ((n : ℝ) / (2 : ℝ) ^ Nat.clog 2 n) := by ring
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hcast) zero_le_two
    _ = 2 := mul_one 2

/-- **Errata #2 Counterexample (BBT Invariant)**: for every $n \ge 2$, the disjoint OR-of-ANDs of
literal width $\lceil \log_2 n \rceil$ satisfies $-\log_2 \mu(f) \le 2$. -/
theorem neg_log2_bbtInvariant_disjointOrOfAnds_clog_le {n : ℕ} (hn : 2 ≤ n) :
    - Real.logb 2 (bbtInvariant (disjointOrOfAnds n (Nat.clog 2 n))) ≤ 2 := by
  rw [log2_bbtInvariant_eq_neg_bbtPhi, neg_neg]
  exact (bbtPhi_influenceVec_bounds (isBoolValued_disjointOrOfAnds n (Nat.clog 2 n))).2.trans
    (totalInf_disjointOrOfAnds_clog_le hn)

/-- **Errata #2 Disproof of $\Theta(\log n)$ Scaling at Width $\lceil \log_2 n \rceil$**:
$-\log_2 \mu(\mathrm{disjointOrOfAnds}\,n\,\lceil \log_2 n \rceil)$ is not $\Theta(\log n)$ as
$n \to \infty$. -/
theorem not_isTheta_disjointOrOfAnds_clog :
    ¬ Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ ↦ - Real.logb 2 (bbtInvariant (disjointOrOfAnds n (Nat.clog 2 n))))
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  intro hTheta
  obtain ⟨c, hc⟩ := hTheta.2.bound
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hc
  set B : ℝ := max (2 * max c 0) 0 + 1
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (Real.exp B) ((max N₀ 2 : ℕ) : ℝ))
  have hn_exp : Real.exp B < (n : ℝ) := (le_max_left _ _).trans_lt hn_gt
  have hn_cast : ((max N₀ 2 : ℕ) : ℝ) < (n : ℝ) := (le_max_right _ _).trans_lt hn_gt
  have hn_max : max N₀ 2 ≤ n := (Nat.cast_lt.mp hn_cast).le
  have hn_N₀ : N₀ ≤ n := (le_max_left N₀ 2).trans hn_max
  have hn_2 : 2 ≤ n := (le_max_right N₀ 2).trans hn_max
  have hbound := hN₀ n hn_N₀
  have hg_nonneg :
      0 ≤ - Real.logb 2 (bbtInvariant (disjointOrOfAnds n (Nat.clog 2 n))) := by
    rw [log2_bbtInvariant_eq_neg_bbtPhi, neg_neg]
    have hlo := (bbtPhi_influenceVec_bounds (isBoolValued_disjointOrOfAnds n (Nat.clog 2 n))).1
    have h0 : 0 ≤ totalInf (disjointOrOfAnds n (Nat.clog 2 n)) := totalInf_nonneg _
    linarith
  have hg_le : - Real.logb 2 (bbtInvariant (disjointOrOfAnds n (Nat.clog 2 n))) ≤ 2 :=
    neg_log2_bbtInvariant_disjointOrOfAnds_clog_le hn_2
  have hlog_gt : B < Real.log (n : ℝ) := by
    rw [← Real.log_exp B]
    exact Real.log_lt_log (Real.exp_pos B) hn_exp
  have hB_pos : 0 < B := by positivity
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hg_nonneg] at hbound
  have hle_B : Real.log (n : ℝ) ≤ 2 * max c 0 := by
    calc
      Real.log (n : ℝ) ≤ c *
          (- Real.logb 2 (bbtInvariant (disjointOrOfAnds n (Nat.clog 2 n)))) := hbound
      _ ≤ max c 0 * (- Real.logb 2 (bbtInvariant (disjointOrOfAnds n (Nat.clog 2 n)))) :=
        mul_le_mul_of_nonneg_right (le_max_left c 0) hg_nonneg
      _ ≤ max c 0 * 2 := mul_le_mul_of_nonneg_left hg_le (le_max_right c 0)
      _ = 2 * max c 0 := mul_comm _ _
  have hB_ge : 2 * max c 0 ≤ max (2 * max c 0) 0 := le_max_left _ _
  linarith

/-- Canonical coordinate equivalence `TribesIdx w ≃ Fin (w * 2 ^ w)` flattening the
Ben-Or–Linial product index space $\mathrm{Fin}(2^w) \times \mathrm{Fin}\,w$. -/
def tribesFinEquiv (w : ℕ) : TribesIdx w ≃ Fin (w * 2 ^ w) :=
  (Equiv.prodComm (Fin (2 ^ w)) (Fin w)).trans finProdFinEquiv

lemma tribesFinEquiv_def (w : ℕ) :
    tribesFinEquiv w = (Equiv.prodComm (Fin (2 ^ w)) (Fin w)).trans finProdFinEquiv := by rfl

/-- Canonical Ben-Or–Linial tribes function transported to `Fin (w * 2 ^ w) → Bool`. -/
def tribesFinFun (w : ℕ) (x : Fin (w * 2 ^ w) → Bool) : ℝ :=
  tribesFun w (fun rc ↦ x (tribesFinEquiv w rc))

lemma tribesFinFun_def (w : ℕ) :
    tribesFinFun w = fun x ↦ tribesFun w (fun rc ↦ x (tribesFinEquiv w rc)) := by rfl

@[simp, grind =] lemma tribesFinFun_apply (w : ℕ) (x : Fin (w * 2 ^ w) → Bool) :
    tribesFinFun w x = tribesFun w (fun rc ↦ x (tribesFinEquiv w rc)) := by rfl

/-- `tribesFinFun w` is Boolean-valued ($\pm 1$). -/
theorem isBoolValued_tribesFinFun (w : ℕ) : IsBoolValued (tribesFinFun w) :=
  fun x ↦ isBoolValued_tribesFun w (fun rc ↦ x (tribesFinEquiv w rc))

/-- Coordinate influence of `tribesFinFun w` at $\ell$ equals the coordinate influence of
`tribesFun w` at `(tribesFinEquiv w).symm ℓ`. -/
theorem coordInf_tribesFinFun (w : ℕ) (ℓ : Fin (w * 2 ^ w)) :
    coordInf ℓ (tribesFinFun w) = coordInf ((tribesFinEquiv w).symm ℓ) (tribesFun w) := by
  let e := tribesFinEquiv w
  let rc := e.symm ℓ
  have hupd : ∀ (x : Fin (w * 2 ^ w) → Bool) (b : Bool),
      (fun p : TribesIdx w ↦ Function.update x ℓ b (e p)) =
        Function.update (fun p : TribesIdx w ↦ x (e p)) rc b := fun x b ↦ by
    ext p
    by_cases hp : p = rc
    · subst hp
      simp [rc, e]
    · have he_ne : e p ≠ ℓ := fun h ↦ hp (by dsimp [rc]; rw [← h, e.symm_apply_apply])
      rw [Function.update_of_ne he_ne, Function.update_of_ne hp]
  have hdiff : ∀ x : Fin (w * 2 ^ w) → Bool,
      coordDiff ℓ (tribesFinFun w) x = coordDiff rc (tribesFun w) (fun p ↦ x (e p)) := fun x ↦ by
    rw [coordDiff_apply, coordDiff_apply, tribesFinFun_apply, tribesFinFun_apply, hupd x false,
      hupd x true]
  let E : (Fin (w * 2 ^ w) → Bool) ≃ (TribesIdx w → Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).symm
  have hE : ∀ x : Fin (w * 2 ^ w) → Bool, E x = fun p ↦ x (e p) := fun _ ↦ rfl
  rw [coordInf_def, coordInf_def]
  simp_rw [hdiff, ← hE]
  rw [cubeExpect_def, cubeExpect_def, Fintype.card_fin, card_tribesIdx]
  congr 1
  rw [show (@Finset.univ (Fin (w * 2 ^ w) → Bool) instFintypeBoolCube) =
      (@Finset.univ (Fin (w * 2 ^ w) → Bool) _) by ext x; simp,
    show (@Finset.univ (TribesIdx w → Bool) instFintypeBoolCube) =
      (@Finset.univ (TribesIdx w → Bool) _) by ext y; simp]
  exact E.sum_comp (fun y ↦ coordDiff rc (tribesFun w) y ^ 2)

/-- `tribesFinFun w` and `tribesFun w` have identical total influence. -/
theorem totalInf_tribesFinFun (w : ℕ) :
    totalInf (tribesFinFun w) = totalInf (tribesFun w) := by
  rw [totalInf_def, totalInf_def]
  simp_rw [coordInf_tribesFinFun]
  exact (tribesFinEquiv w).symm.sum_comp (fun rc ↦ coordInf rc (tribesFun w))

/-- Second-order influence expansion of $-\log_2 \mu(f)$: for every Boolean function $f$,
$I(f) - \sum_\ell \mathrm{Inf}_\ell(f)^2 \le -\log_2 \mu(f) \le I(f)$. -/
theorem neg_log2_bbtInvariant_sub_sq_bounds {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    totalInf f - (∑ ℓ : Fin n, coordInf ℓ f ^ 2) ≤ - Real.logb 2 (bbtInvariant f) ∧
      - Real.logb 2 (bbtInvariant f) ≤ totalInf f := by
  rw [log2_bbtInvariant_eq_neg_bbtPhi, neg_neg, bbtPhi_apply, totalInf_def,
    ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_le_sum fun ℓ _ ↦ ?_, Finset.sum_le_sum fun ℓ _ ↦ ?_⟩
  · have ht : 0 ≤ coordInf ℓ f := coordInf_nonneg ℓ f
    have h1 : 0 < 1 + coordInf ℓ f := by linarith
    rw [influenceVec_apply, le_div_iff₀ h1]
    nlinarith [pow_nonneg ht 3]
  · have ht : 0 ≤ coordInf ℓ f := coordInf_nonneg ℓ f
    have h1 : 1 ≤ 1 + coordInf ℓ f := by linarith
    rw [influenceVec_apply]
    exact div_le_self ht h1

private lemma tribesFinFun_totalInf_sandwich {w : ℕ} (hw : 1 ≤ w) :
    (w : ℝ) / 2 ≤ totalInf (tribesFinFun w) ∧ totalInf (tribesFinFun w) ≤ 2 * (w : ℝ) := by
  rw [totalInf_tribesFinFun, totalInf_tribesFun hw]
  set q : ℝ := 1 - (2 : ℝ)⁻¹ ^ w
  have hinv_le : (2 : ℝ)⁻¹ ^ w ≤ 1 / 2 := by
    calc
      (2 : ℝ)⁻¹ ^ w ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hw
      _ = 1 / 2 := by norm_num
  have hinv_pos : 0 < (2 : ℝ)⁻¹ ^ w := by positivity
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hpow_le : q ^ (2 ^ w - 1) ≤ 1 := pow_le_one₀ hq0 hq1
  have hprob : (1 : ℝ) / 4 ≤ q ^ (2 ^ w) := one_fourth_le_prob_tribesFun hw
  have h2w_pos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hpow_ge : (1 : ℝ) / 4 ≤ q ^ (2 ^ w - 1) := by
    have hsplit : 2 ^ w = (2 ^ w - 1) + 1 := (Nat.sub_add_cancel h2w_pos).symm
    have hmul : q ^ (2 ^ w) ≤ q ^ (2 ^ w - 1) := by
      rw [hsplit, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hq0 _) hq1
    exact hprob.trans hmul
  have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  exact ⟨by nlinarith, by nlinarith⟩

private lemma log_tribes_dim_sandwich {w : ℕ} (hw : 1 ≤ w) :
    (w : ℝ) * Real.log 2 ≤ Real.log ((w * 2 ^ w : ℕ) : ℝ) ∧
      Real.log ((w * 2 ^ w : ℕ) : ℝ) ≤ 2 * (w : ℝ) * Real.log 2 := by
  have hlo_nat : 2 ^ w ≤ w * 2 ^ w := Nat.le_mul_of_pos_left (2 ^ w) hw
  have hhi_nat : w * 2 ^ w ≤ 2 ^ (2 * w) := by
    have hw_le : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
    calc
      w * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right (2 ^ w) hw_le
      _ = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
  have hlo_real : ((2 ^ w : ℕ) : ℝ) ≤ ((w * 2 ^ w : ℕ) : ℝ) := Nat.cast_le.mpr hlo_nat
  have hhi_real : ((w * 2 ^ w : ℕ) : ℝ) ≤ ((2 ^ (2 * w) : ℕ) : ℝ) := Nat.cast_le.mpr hhi_nat
  have h2w_pos : (0 : ℝ) < ((2 ^ w : ℕ) : ℝ) := by positivity
  have hdim_pos : (0 : ℝ) < ((w * 2 ^ w : ℕ) : ℝ) := h2w_pos.trans_le hlo_real
  refine ⟨?_, ?_⟩
  · have hle := Real.log_le_log h2w_pos hlo_real
    simpa [Nat.cast_pow, Real.log_pow] using hle
  · have hle := Real.log_le_log hdim_pos hhi_real
    simpa [Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_assoc] using hle

/-- **Sharp Repair (Total Influence of Canonical Tribes)**: on the Ben-Or–Linial tribes family of
dimension $n_w = w \cdot 2^w$, $I(\mathrm{Tribes}_w) = \Theta(\log n_w)$ as $w \to \infty$. -/
theorem isTheta_totalInf_tribesFinFun :
    Asymptotics.IsTheta Filter.atTop
      (fun w : ℕ ↦ totalInf (tribesFinFun w))
      (fun w : ℕ ↦ Real.log ((w * 2 ^ w : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Asymptotics.IsBigO.of_bound (2 / Real.log 2) ?_,
    Asymptotics.IsBigO.of_bound (4 * Real.log 2) ?_⟩
  · refine Filter.eventually_atTop.mpr ⟨1, fun w hw ↦ ?_⟩
    obtain ⟨hI_lo, hI_hi⟩ := tribesFinFun_totalInf_sandwich hw
    obtain ⟨hL_lo, _⟩ := log_tribes_dim_sandwich hw
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hL0 : 0 ≤ Real.log ((w * 2 ^ w : ℕ) : ℝ) := (mul_nonneg hw0 hlog2.le).trans hL_lo
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hL0]
    have hdiv : (w : ℝ) ≤ Real.log ((w * 2 ^ w : ℕ) : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hL_lo
    calc
      totalInf (tribesFinFun w) ≤ 2 * (w : ℝ) := hI_hi
      _ ≤ 2 * (Real.log ((w * 2 ^ w : ℕ) : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hdiv zero_le_two
      _ = 2 / Real.log 2 * Real.log ((w * 2 ^ w : ℕ) : ℝ) := by ring
  · refine Filter.eventually_atTop.mpr ⟨1, fun w hw ↦ ?_⟩
    obtain ⟨hI_lo, _⟩ := tribesFinFun_totalInf_sandwich hw
    obtain ⟨hL_lo, hL_hi⟩ := log_tribes_dim_sandwich hw
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hL0 : 0 ≤ Real.log ((w * 2 ^ w : ℕ) : ℝ) := (mul_nonneg hw0 hlog2.le).trans hL_lo
    rw [Real.norm_of_nonneg hL0, Real.norm_of_nonneg (by linarith)]
    nlinarith

/-- **Sharp Repair (BBT Invariant of Canonical Tribes)**: on the Ben-Or–Linial tribes family of
dimension $n_w = w \cdot 2^w$, $-\log_2 \mu(\mathrm{Tribes}_w) = \Theta(\log n_w)$ as
$w \to \infty$. -/
theorem isTheta_neg_log2_bbtInvariant_tribesFinFun :
    Asymptotics.IsTheta Filter.atTop
      (fun w : ℕ ↦ - Real.logb 2 (bbtInvariant (tribesFinFun w)))
      (fun w : ℕ ↦ Real.log ((w * 2 ^ w : ℕ) : ℝ)) :=
  (isTheta_neg_log2_bbtInvariant_totalInf isBoolValued_tribesFinFun).trans
    isTheta_totalInf_tribesFinFun

/-! #### (v) Conjunction (AND) and Disjunction (OR) -/

/-- The $n$-variable conjunction function in $\{\pm 1\}$ encoding, returning $+1$ iff every input
bit is `false` ($\sigma(x_\ell) = +1$) and $-1$ otherwise. -/
def andFun (n : ℕ) (x : Fin n → Bool) : ℝ :=
  if ∀ ℓ : Fin n, x ℓ = false then 1 else -1

lemma andFun_def (n : ℕ) (x : Fin n → Bool) :
    andFun n x = if ∀ ℓ : Fin n, x ℓ = false then 1 else -1 := by rfl

@[simp, grind =] lemma andFun_apply (n : ℕ) (x : Fin n → Bool) :
    andFun n x = if ∀ ℓ : Fin n, x ℓ = false then 1 else -1 := by rfl

/-- The $n$-variable disjunction function in $\{\pm 1\}$ encoding, returning $-1$ iff every input
bit is `true` ($\sigma(x_\ell) = -1$) and $+1$ otherwise. -/
def orFun (n : ℕ) (x : Fin n → Bool) : ℝ :=
  if ∀ ℓ : Fin n, x ℓ = true then -1 else 1

lemma orFun_def (n : ℕ) (x : Fin n → Bool) :
    orFun n x = if ∀ ℓ : Fin n, x ℓ = true then -1 else 1 := by rfl

@[simp, grind =] lemma orFun_apply (n : ℕ) (x : Fin n → Bool) :
    orFun n x = if ∀ ℓ : Fin n, x ℓ = true then -1 else 1 := by rfl

private lemma orFun_eq_neg_andFun_compl (n : ℕ) (x : Fin n → Bool) :
    orFun n x = - andFun n (fun ℓ ↦ !x ℓ) := by
  rw [orFun_apply, andFun_apply]
  have hiff : (∀ ℓ : Fin n, x ℓ = true) ↔ (∀ ℓ : Fin n, (!x ℓ) = false) :=
    forall_congr' fun ℓ ↦ by cases x ℓ <;> simp
  split_ifs with h₁ h₂ h₂
  · norm_num
  · exact absurd (hiff.mp h₁) h₂
  · exact absurd (hiff.mpr h₂) h₁
  · norm_num

/-- `andFun n` is Boolean-valued ($\pm 1$). -/
theorem isBoolValued_andFun (n : ℕ) : IsBoolValued (andFun n) := by
  intro x
  rw [andFun_apply]
  split_ifs <;> simp

/-- `orFun n` is Boolean-valued ($\pm 1$). -/
theorem isBoolValued_orFun (n : ℕ) : IsBoolValued (orFun n) := by
  intro x
  rw [orFun_apply]
  split_ifs <;> simp

/-- For $n \ge 1$, every coordinate of `andFun n` has influence $2^{-(n - 1)}$. -/
theorem coordInf_andFun {n : ℕ} (hn : 1 ≤ n) (ℓ : Fin n) :
    coordInf ℓ (andFun n) = 1 / (2 : ℝ) ^ (n - 1) := by
  rw [(coordInf_eq_prob_and_fourier (isBoolValued_andFun n) ℓ).1]
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := Function.update x₀ ℓ true
  have hne01 : x₀ ≠ x₁ := fun h ↦ by
    have := congr_fun h ℓ
    simp [x₀, x₁] at this
  have hset : Finset.univ.filter
      (fun x : Fin n → Bool ↦ andFun n x ≠ andFun n (flipCoord ℓ x)) = {x₀, x₁} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hneq ↦ ?_, fun hx ↦ ?_⟩
    · have hall_other : ∀ j : Fin n, j ≠ ℓ → x j = false := by
        intro j hj
        by_contra htrue
        have hxj : x j = true := Bool.eq_true_of_not_eq_false htrue
        have hflipj : flipCoord ℓ x j = true := by rw [flipCoord_of_ne x hj, hxj]
        apply hneq
        rw [andFun_apply, andFun_apply]
        have hn₁ : ¬ ∀ i : Fin n, x i = false := fun h ↦
          Bool.noConfusion (hxj.symm.trans (h j))
        have hn₂ : ¬ ∀ i : Fin n, flipCoord ℓ x i = false := fun h ↦
          Bool.noConfusion (hflipj.symm.trans (h j))
        simp [hn₁, hn₂]
      cases hxℓ : x ℓ
      · left
        ext j
        by_cases hj : j = ℓ
        · subst hj; exact hxℓ
        · exact hall_other j hj
      · right
        ext j
        by_cases hj : j = ℓ
        · subst hj; simp [x₁, hxℓ]
        · simp [x₁, x₀, Function.update_of_ne hj, hall_other j hj]
    · rcases hx with rfl | rfl
      · have hp₀ : ∀ i : Fin n, x₀ i = false := fun _ ↦ rfl
        have hn₀ : ¬ ∀ i : Fin n, flipCoord ℓ x₀ i = false := fun h ↦ by
          have := h ℓ; simp [x₀, flipCoord_same] at this
        simp only [andFun_apply, hp₀, hn₀, ↓reduceIte]; norm_num
      · have hn₁ : ¬ ∀ i : Fin n, x₁ i = false := fun h ↦ by
          have := h ℓ; simp [x₁] at this
        have hp₁ : ∀ i : Fin n, flipCoord ℓ x₁ i = false := fun j ↦ by
          by_cases hj : j = ℓ
          · subst hj; simp [x₁, flipCoord_same]
          · simp [x₁, x₀, flipCoord_of_ne _ hj, Function.update_of_ne hj]
        simp only [andFun_apply, hn₁, hp₁, ↓reduceIte]; norm_num
  rw [hset, Finset.card_pair hne01]
  have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [hsplit, pow_succ]
  have hpow : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  push_cast; field_simp [hpow]

/-- For $n \ge 1$, every coordinate of `orFun n` has influence $2^{-(n - 1)}$. -/
theorem coordInf_orFun {n : ℕ} (hn : 1 ≤ n) (ℓ : Fin n) :
    coordInf ℓ (orFun n) = 1 / (2 : ℝ) ^ (n - 1) := by
  have heq : coordInf ℓ (orFun n) = coordInf ℓ (andFun n) := by
    let cEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x j ↦ !x j, invFun := fun x j ↦ !x j
        left_inv := fun x ↦ by ext j; simp
        right_inv := fun x ↦ by ext j; simp }
    have hdiff_sq : ∀ x : Fin n → Bool,
        coordDiff ℓ (orFun n) x ^ 2 = coordDiff ℓ (andFun n) (cEquiv x) ^ 2 := fun x ↦ by
      rw [coordDiff_apply, coordDiff_apply, orFun_eq_neg_andFun_compl, orFun_eq_neg_andFun_compl]
      have hu1 : (fun j : Fin n ↦ !Function.update x ℓ false j) =
          Function.update (cEquiv x) ℓ true := by
        ext j; by_cases hj : j = ℓ
        · subst hj; simp [cEquiv]
        · simp [cEquiv, hj]
      have hu2 : (fun j : Fin n ↦ !Function.update x ℓ true j) =
          Function.update (cEquiv x) ℓ false := by
        ext j; by_cases hj : j = ℓ
        · subst hj; simp [cEquiv]
        · simp [cEquiv, hj]
      rw [hu1, hu2]; ring
    rw [coordInf_def, coordInf_def]; simp_rw [hdiff_sq]
    exact cubeExpect_comp_equiv cEquiv (fun y ↦ coordDiff ℓ (andFun n) y ^ 2)
  rw [heq, coordInf_andFun hn]

/-- For $n \ge 1$, the total influence of `andFun n` equals $n / 2^{n - 1}$. -/
theorem totalInf_andFun {n : ℕ} (hn : 1 ≤ n) :
    totalInf (andFun n) = (n : ℝ) / (2 : ℝ) ^ (n - 1) := by
  rw [totalInf_def]
  simp [coordInf_andFun hn, div_eq_mul_inv]

/-- For $n \ge 1$, the total influence of `orFun n` equals $n / 2^{n - 1}$. -/
theorem totalInf_orFun {n : ℕ} (hn : 1 ≤ n) :
    totalInf (orFun n) = (n : ℝ) / (2 : ℝ) ^ (n - 1) := by
  rw [totalInf_def]
  simp [coordInf_orFun hn, div_eq_mul_inv]

private lemma sq_le_two_pow_of_four_le {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ m ih =>
    have hstep : (4 + (m + 1)) ^ 2 ≤ 2 * (4 + m) ^ 2 := by nlinarith
    have hpow : 2 ^ (4 + (m + 1)) = 2 * 2 ^ (4 + m) := by
      rw [show 4 + (m + 1) = (4 + m) + 1 by omega, pow_succ, mul_comm]
    linarith [ih (Nat.le_add_right 4 m)]

private lemma tendsto_nat_div_two_pow_pred :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ (n - 1)) Filter.atTop (nhds 0) := by
  have h_upper : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Filter.Eventually.of_forall fun n ↦ by positivity)
    (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  have hsq : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast sq_le_two_pow_of_four_le hn
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  rw [div_le_div_iff₀ hp_pos hn_pos]
  linarith

/-- Total influence of `andFun n` tends to $0$ as $n \to \infty$. -/
theorem tendsto_totalInf_andFun :
    Filter.Tendsto (fun n : ℕ ↦ totalInf (andFun n)) Filter.atTop (nhds 0) := by
  refine tendsto_nat_div_two_pow_pred.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (totalInf_andFun hn).symm

/-- Total influence of `orFun n` tends to $0$ as $n \to \infty$. -/
theorem tendsto_totalInf_orFun :
    Filter.Tendsto (fun n : ℕ ↦ totalInf (orFun n)) Filter.atTop (nhds 0) := by
  refine tendsto_nat_div_two_pow_pred.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (totalInf_orFun hn).symm

private lemma tendsto_bbtInvariant_of_tendsto_totalInf_zero {F : ∀ n : ℕ, (Fin n → Bool) → ℝ}
    (hF : ∀ n, IsBoolValued (F n))
    (htend : Filter.Tendsto (fun n : ℕ ↦ totalInf (F n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ bbtInvariant (F n)) Filter.atTop (nhds 1) := by
  have hcont : Continuous (fun t : ℝ ↦ (2 : ℝ) ^ t) := Real.continuous_const_rpow two_pos.ne'
  have hlo_lim :
      Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (- totalInf (F n))) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ - totalInf (F n)) Filter.atTop (nhds 0) := by
      simpa using htend.neg
    simpa [Function.comp_def] using (hcont.tendsto 0).comp h1
  have hhi_lim :
      Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (- totalInf (F n) / 2)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ - totalInf (F n) / 2) Filter.atTop (nhds 0) := by
      simpa using htend.neg.div_const (2 : ℝ)
    simpa [Function.comp_def] using (hcont.tendsto 0).comp h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim
    (fun n ↦ (bbtInvariant_coarse_bounds (hF n)).1)
    (fun n ↦ (bbtInvariant_coarse_bounds (hF n)).2)

/-- The BBT contraction invariant of `andFun n` converges to $1$ as $n \to \infty$. -/
theorem tendsto_bbtInvariant_andFun :
    Filter.Tendsto (fun n : ℕ ↦ bbtInvariant (andFun n)) Filter.atTop (nhds 1) :=
  tendsto_bbtInvariant_of_tendsto_totalInf_zero isBoolValued_andFun tendsto_totalInf_andFun

/-- The BBT contraction invariant of `orFun n` converges to $1$ as $n \to \infty$. -/
theorem tendsto_bbtInvariant_orFun :
    Filter.Tendsto (fun n : ℕ ↦ bbtInvariant (orFun n)) Filter.atTop (nhds 1) :=
  tendsto_bbtInvariant_of_tendsto_totalInf_zero isBoolValued_orFun tendsto_totalInf_orFun

end Papers.arxiv_2605_01637
end
