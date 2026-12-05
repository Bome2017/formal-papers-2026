module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glaydston C. Bento, Boris S. Mordukhovich,
   Tiago S. Mota, Antoine Soubeyran, "Convergence Rates for the Alternating Minimization
   Algorithm in Structured Nonsmooth and Nonconvex Optimization", arXiv:2601.22850,
   https://arxiv.org/abs/2601.22850v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_22850/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Sign

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.MoreauKL
import PaperLib.Optimization.VariationalAnalysis.SeparableKL
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Calculus of Polyak–Łojasiewicz–Kurdyka Exponents and Sharpness Examples

This module formalizes under standard Lean axioms the Polyak–Łojasiewicz–Kurdyka (PLK) exponent
calculus and all five illustrative examples of Section 3 of Bento, Mordukhovich, Mota, and
Soubeyran (arXiv:2601.22850v1):

1. **Consistency of structured costs with lower PLK exponents**: for $L(x) = |x|^{3/2} + x^2$, $0$
   is the unique global minimizer, $|x|^{3/2}$ has minimal PLK exponent $1/3$, $x^2$ has
   $2$-Lipschitz derivative and minimal PLK exponent $1/2$, and $L$ satisfies the global cubic/power
   derivative bounds and has minimal PLK exponent $1/3$ at $0$.
2. **Block-separable sum PLK calculus**: exact coordinatewise Fréchet and Mordukhovich limiting
   subdifferential decompositions for $f(x) = \sum_{j=1}^m f_j(x_j)$ on $\mathrm{PiLp}\,2\,E$, and
   the PLK exponent rule $\alpha = \max_{1 \le j \le m} \alpha_j$.
3. **Proximally perturbed potential PLK calculus**: for $F(x, y) = f(x) + \frac{\beta}{2}\|x-y\|^2$
   on $\mathrm{WithLp}\,2\,(E \times E)$ with $\beta > 0$ and $\alpha \in [1/2, 1)$,
   `HasSubdiffLojasiewiczAt f xBar α` transfers to `proxPerturbedCost f β` at $(\bar x, \bar x)$.
4. **Minimal PLK exponents and sharpness examples**: minimality of $\max_j \alpha_j$ at blockwise
   critical points (illustrated on $|x|^{3/2} + y^2$), failure of minimality at noncritical points
   ($x^2 + y$), failure of the separable $\max$-rule under coupling
   ($|x|^{3/2} + |y|^{3/2} + (x - y)^2$ with exponent $1/3$), and subdifferential analysis of
   $|x| + |y| + (x - y)^2$ alongside the genuine proximally perturbed potential $|x| + (x - y)^2$.

## Main declarations

- `IsMinimalLojasiewiczExponentAt`: minimal subdifferential Łojasiewicz exponent predicate.
- `example1Fun`, `example1Cost`, `example1_deriv_cube_ge`, `example1_deriv_rpow_one_third_le`,
  `hasSubdiffLojasiewiczAt_example1Cost`, `isMinimalLojasiewiczExponentAt_example1Cost`.
- `blockSeparableSum`, `mem_frechetSubdiff_blockSeparableSum_iff`,
  `mem_limitingSubdiff_blockSeparableSum_iff`, `hasSubdiffLojasiewiczAt_blockSeparableSum`.
- `proxPerturbedCost`, `hasSubdiffLojasiewiczAt_proxPerturbedCost`.
- `isMinimalLojasiewiczExponentAt_blockSeparableSum`, `example2Cost`,
  `isMinimalLojasiewiczExponentAt_example2Cost`, `example3Cost`,
  `hasSubdiffLojasiewiczAt_example3Cost`, `exists_satisfiesSubdiffKLOn_example3Cost_zero`.
- `example4Fun`, `example4Cost`, `hasSubdiffLojasiewiczAt_example4Cost`.
- `example5Fun`, `example5Cost`, `hasSubdiffLojasiewiczAt_example5Cost`,
  `exists_satisfiesSubdiffKLOn_example5Cost_zero`,
  `not_hasSubdiffLojasiewiczAt_proxPerturbedCost_abs_lt_half`.

## Source correspondence

Anchored to `ProximalAlternating30January2026.tex`, Section 3:
- `\label{exa1}`, `\label{even}`: `example1Fun`, `example1Cost`, `isMinOn_example1Fun_zero`,
  `example1Fun_eq_zero_iff`, `isMinimalLojasiewiczExponentAt_abs_three_halves`,
  `lipschitzWith_deriv_sq`, `isMinimalLojasiewiczExponentAt_sq`, `contDiff_example1Fun`,
  `hasDerivAt_example1Fun`, `example1_deriv_cube_ge`, `example1_deriv_rpow_one_third_le`,
  `hasSubdiffLojasiewiczAt_example1Cost`, `isMinimalLojasiewiczExponentAt_example1Cost`.
- `\label{funcaocoordenada}`, `\label{sum}`: `blockSeparableSum`,
  `mem_frechetSubdiff_blockSeparableSum_iff`, `mem_limitingSubdiff_blockSeparableSum_iff`,
  `hasSubdiffLojasiewiczAt_blockSeparableSum` (`GENERALIZES`: requires only lower semicontinuity
  and non-`⊥` values on arbitrary real normed blocks $E_j$).
- `\label{meiobloco}`, `\label{prox}`: `proxPerturbedCost`,
  `hasSubdiffLojasiewiczAt_proxPerturbedCost` (`GENERALIZES`: holds on arbitrary real inner product
  spaces without extra properness or lower semicontinuity hypotheses).
- `\label{exa2}`: `IsMinimalLojasiewiczExponentAt`,
  `isMinimalLojasiewiczExponentAt_blockSeparableSum`, `example2Cost`,
  `isMinimalLojasiewiczExponentAt_example2Cost`.
- `\label{exa3}`: `example3Cost`, `hasSubdiffLojasiewiczAt_example3Cost`,
  `exists_satisfiesSubdiffKLOn_example3Cost_zero`.
- `\label{exe4}`, `\label{L1}`: `example4Fun`, `example4Cost`, `contDiff_example4Fun`,
  `hasFDerivAt_example4Fun`, `norm_sq_fderiv_example4Fun`, `norm_cube_fderiv_example4Fun_ge`,
  `hasSubdiffLojasiewiczAt_example4Cost`.
- `\label{exa5}`: `example5Fun`, `example5Cost`, `zero_mem_limitingSubdiff_example5Cost`,
  `norm_sq_fderiv_example5Fun`, `half_le_norm_of_mem_limitingSubdiff_example5Cost`,
  `example5_displayed_bound`, `hasSubdiffLojasiewiczAt_example5Cost`,
  `exists_satisfiesSubdiffKLOn_example5Cost_zero`,
  `not_hasSubdiffLojasiewiczAt_proxPerturbedCost_abs_lt_half`.

## Formalization Notes

In `ProximalAlternating30January2026.tex` (`arXiv:2601.22850v1`),
Example 3.7 (`\label{exa5}`, lines 310–334), for $L(x, y) = |x| + |y| + (x - y)^2$ at the critical
point $(0, 0)$, the displayed inequality on line 332 establishes that near $(0, 0)$ the gradient
norm (and, on the coordinate axes, every limiting subgradient norm) is bounded below by a positive
constant $c > 0$, hence exceeds $M (|x| + |y| + (x - y)^2)^q$ for every $q \in [0, 1)$. The
concluding clause on line 334 ("which indicates the violation of the exponent PLK condition")
inadvertently states the opposite of what that inequality proves: $L$ in fact satisfies the
exponent PLK condition at $(0, 0)$ for every $q \in [0, 1)$
(`hasSubdiffLojasiewiczAt_example5Cost`, `exists_satisfiesSubdiffKLOn_example5Cost_zero`). By
contrast, the genuine proximally perturbed potential $F(x, y) = |x| + (x - y)^2$ of form
`\eqref{prox}` violates the exponent PLK condition at $(0, 0)$ for every $q \in (0, 1/2)$
(`not_hasSubdiffLojasiewiczAt_proxPerturbedCost_abs_lt_half`) and at $q = 0$.
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2601_22850

/-! ### Minimal Subdifferential Łojasiewicz Exponents -/

/-- A number $q \in (0, 1)$ is the *minimal subdifferential Łojasiewicz exponent* of an
extended-real functional $h : E \to \overline{\mathbb{R}}$ at $\bar x$ if $h$ satisfies
`HasSubdiffLojasiewiczAt h xBar q` and fails `HasSubdiffLojasiewiczAt h xBar q'` for every smaller
exponent $q' \in (0, q)$. -/
def IsMinimalLojasiewiczExponentAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → EReal) (xBar : E) (q : ℝ) : Prop :=
  HasSubdiffLojasiewiczAt h xBar q ∧ ∀ q' ∈ Set.Ioo 0 q, ¬ HasSubdiffLojasiewiczAt h xBar q'

/-- Definitional unfolding of `IsMinimalLojasiewiczExponentAt`. -/
theorem isMinimalLojasiewiczExponentAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → EReal) (xBar : E) (q : ℝ) :
    IsMinimalLojasiewiczExponentAt h xBar q =
      (HasSubdiffLojasiewiczAt h xBar q ∧
        ∀ q' ∈ Set.Ioo 0 q, ¬ HasSubdiffLojasiewiczAt h xBar q') := rfl

/-- Logical equivalence characterizing `IsMinimalLojasiewiczExponentAt`. -/
@[simp, grind =]
theorem isMinimalLojasiewiczExponentAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → EReal} {xBar : E} {q : ℝ} :
    IsMinimalLojasiewiczExponentAt h xBar q ↔
      HasSubdiffLojasiewiczAt h xBar q ∧
        ∀ q' ∈ Set.Ioo 0 q, ¬ HasSubdiffLojasiewiczAt h xBar q' := Iff.rfl

/-! ### Scalar Power Helpers and Consistency with Lower PLK Exponents -/

private lemma abs_three_halves_deriv_eq (x : ℝ) :
    (if 0 ≤ x then (3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1)
      else -((3 / 2 : ℝ) * (-x) ^ ((3 / 2 : ℝ) - 1))) =
      (3 / 2 : ℝ) * Real.sign x * |x| ^ (1 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx.not_ge, Real.sign_of_neg hx, abs_of_neg hx]
  · simp
  · simp [hx.le, Real.sign_of_pos hx, abs_of_pos hx]

private lemma hasDerivAt_abs_three_halves (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ))
      ((3 / 2 : ℝ) * Real.sign x * |x| ^ (1 / 2 : ℝ)) x := by
  rw [← abs_three_halves_deriv_eq x]
  exact VariationalAnalysis.hasDerivAt_abs_rpow (by norm_num : (1 : ℝ) < 3 / 2) x

private lemma abs_sign_mul_rpow_half (x : ℝ) :
    |Real.sign x * |x| ^ (1 / 2 : ℝ)| = |x| ^ (1 / 2 : ℝ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, neg_one_mul, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  · simp
  · rw [Real.sign_of_pos hx, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]

private lemma norm_fderiv_real_of_hasDerivAt {g : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt g d x) :
    ‖fderiv ℝ g x‖ = |d| := by rw [hd.hasFDerivAt.fderiv]; simp [Real.norm_eq_abs]

private lemma rpow_half_sq (x : ℝ) : (|x| ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = |x| := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num

private lemma rpow_half_cube (x : ℝ) : (|x| ^ (1 / 2 : ℝ)) ^ (3 : ℕ) = |x| ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num

/-- One-dimensional structured cost $L(x) = |x|^{3/2} + x^2$ exhibiting a lower PLK exponent
$q = 1/3$ despite having a smooth quadratic component with $2$-Lipschitz derivative. -/
noncomputable def example1Fun (x : ℝ) : ℝ := |x| ^ (3 / 2 : ℝ) + x ^ 2

/-- Definitional unfolding of `example1Fun`. -/
theorem example1Fun_def : example1Fun = fun x : ℝ ↦ |x| ^ (3 / 2 : ℝ) + x ^ 2 := rfl

/-- Pointwise evaluation of `example1Fun`. -/
@[simp, grind =]
theorem example1Fun_apply (x : ℝ) : example1Fun x = |x| ^ (3 / 2 : ℝ) + x ^ 2 := rfl

/-- Extended-real coercion of `example1Fun`. -/
noncomputable def example1Cost (x : ℝ) : EReal := (example1Fun x : EReal)

/-- Definitional unfolding of `example1Cost`. -/
theorem example1Cost_def : example1Cost = fun x : ℝ ↦ (example1Fun x : EReal) := rfl

/-- Pointwise evaluation of `example1Cost`. -/
@[simp, grind =]
theorem example1Cost_apply (x : ℝ) : example1Cost x = (example1Fun x : EReal) := rfl

/-- `example1Fun` vanishes at the origin. -/
theorem example1Fun_zero : example1Fun 0 = 0 := by simp [example1Fun]

/-- `example1Fun` is nonnegative everywhere on $\mathbb{R}$. -/
theorem example1Fun_nonneg (x : ℝ) : 0 ≤ example1Fun x :=
  add_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (sq_nonneg x)

/-- `0` is the unique root (and hence unique global minimizer) of `example1Fun`. -/
theorem example1Fun_eq_zero_iff (x : ℝ) : example1Fun x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ sq_eq_zero_iff.1 ?_, fun hx ↦ hx ▸ example1Fun_zero⟩
  linarith [example1Fun_apply x, Real.rpow_nonneg (abs_nonneg x) (3 / 2 : ℝ), sq_nonneg x]

/-- `0` is a global minimizer of `example1Fun` on $\mathbb{R}$. -/
theorem isMinOn_example1Fun_zero : IsMinOn example1Fun Set.univ 0 :=
  isMinOn_univ_iff.2 fun x ↦ example1Fun_zero.symm ▸ example1Fun_nonneg x

/-- `0` is a global minimizer of `example1Cost` on $\mathbb{R}$. -/
theorem isMinOn_example1Cost_zero : IsMinOn example1Cost Set.univ 0 :=
  isMinOn_univ_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 (isMinOn_example1Fun_zero (Set.mem_univ x))

/-- The derivative of $Q(x) = x^2$ is $2$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_deriv_sq : LipschitzWith 2 (deriv fun x : ℝ ↦ x ^ 2) := by
  rw [show (deriv fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ (2 : ℝ) * x by ext x; simp]
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma not_hasSubdiffLojasiewiczAt_of_ray {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} {xBar : E} {γ : ℝ → E} {p s M K q : ℝ}
    (hp : 0 < p) (hM : 0 < M) (hK : 0 < K) (hq_pos : 0 < q) (hpq : p * q < s)
    (hdist : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), dist (γ t) xBar ≤ t)
    (hfin : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), φ (γ t) ≠ ⊥ ∧ φ (γ t) ≠ ⊤)
    (hval : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      t ^ p ≤ (φ (γ t)).toReal - (φ xBar).toReal ∧
        (φ (γ t)).toReal - (φ xBar).toReal ≤ M * t ^ p)
    (hsub : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ ξ ∈ limitingSubdiff φ (γ t), ‖ξ‖ ≤ K * t ^ s) :
    ¬ HasSubdiffLojasiewiczAt φ xBar q := by
  intro hkl
  rcases hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.1 hkl with
    ⟨_, _, _, U, hU, η, hη, c, hc, hineq⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hexp_pos : 0 < s - p * q := sub_pos.2 hpq
  let t : ℝ := min (1 / 4) (min (r / 2) (min ((η / (2 * M)) ^ (1 / p))
    ((c / (2 * K)) ^ (1 / (s - p * q)))))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hr)
    (lt_min (Real.rpow_pos_of_pos (div_pos hη (by positivity)) _)
      (Real.rpow_pos_of_pos (div_pos hc (by positivity)) _)))
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ht_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hγ_ball : γ t ∈ Metric.ball xBar r := Metric.mem_ball.2 <|
    (hdist t ht_mem).trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self hr))
  have htp_le : t ^ p ≤ η / (2 * M) := by
    calc t ^ p ≤ ((η / (2 * M)) ^ (1 / p)) ^ p := Real.rpow_le_rpow ht_pos.le
          (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)) hp.le
      _ = η / (2 * M) := by
          rw [← Real.rpow_mul (div_pos hη (by positivity)).le, one_div_mul_cancel hp.ne',
            Real.rpow_one]
  have hMtp_lt : M * t ^ p < η := by
    have h1 := mul_le_mul_of_nonneg_left htp_le hM.le
    have h2 : M * (η / (2 * M)) = η / 2 := by field_simp [hM.ne']
    linarith
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
  have hIoo : (φ (γ t)).toReal ∈ Set.Ioo (φ xBar).toReal ((φ xBar).toReal + η) :=
    ⟨by linarith [(hval t ht_mem).1], by linarith [(hval t ht_mem).2, hMtp_lt]⟩
  obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsub t ht_mem
  have hbd := hineq (γ t) (hrU hγ_ball) (hfin t ht_mem).1 (hfin t ht_mem).2 hIoo ξ hξ_mem
  have hval_q : t ^ (p * q) ≤ ((φ (γ t)).toReal - (φ xBar).toReal) ^ q := by
    rw [Real.rpow_mul ht_pos.le]
    exact Real.rpow_le_rpow htp_pos.le (hval t ht_mem).1 hq_pos.le
  have hts_le : t ^ (s - p * q) ≤ c / (2 * K) := by
    calc t ^ (s - p * q) ≤ ((c / (2 * K)) ^ (1 / (s - p * q))) ^ (s - p * q) :=
          Real.rpow_le_rpow ht_pos.le
            (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)) hexp_pos.le
      _ = c / (2 * K) := by
          rw [← Real.rpow_mul (div_pos hc (by positivity)).le, one_div_mul_cancel hexp_pos.ne',
            Real.rpow_one]
  have hsplit : t ^ s = t ^ (s - p * q) * t ^ (p * q) := by
    rw [← Real.rpow_add ht_pos, sub_add_cancel]
  have hpq_pos : 0 < t ^ (p * q) := Real.rpow_pos_of_pos ht_pos _
  have hc_le : c * t ^ (p * q) ≤ K * t ^ s :=
    (mul_le_mul_of_nonneg_left hval_q hc.le).trans (hbd.trans hξ_norm)
  have hKts_le : K * t ^ s ≤ (c / 2) * t ^ (p * q) := by
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hpq_pos.le
    calc K * t ^ (s - p * q) ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left hts_le hK.le
      _ = c / 2 := by field_simp [hK.ne']
  nlinarith

/-- The quadratic function $x \mapsto x^2$ has minimal subdifferential Łojasiewicz exponent $1/2$
at $0$. -/
theorem isMinimalLojasiewiczExponentAt_sq :
    IsMinimalLojasiewiczExponentAt (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0 (1 / 2) := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2
  let φ : ℝ → EReal := fun x ↦ (g x : EReal)
  have hg_cd : ∀ y : ℝ, ContDiffAt ℝ 1 g y := fun y ↦ (contDiff_id.pow 2).contDiffAt
  have hg_hd : ∀ y : ℝ, HasDerivAt g (2 * y) y := fun y ↦ by simpa [g] using hasDerivAt_pow 2 y
  refine ⟨?_, fun q hq ↦ not_hasSubdiffLojasiewiczAt_of_ray (γ := fun t ↦ t) (s := 1)
    zero_lt_two zero_lt_one zero_lt_two hq.1 (by linarith [hq.2])
    (fun t ht ↦ by simp [abs_of_pos ht.1])
    (fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩)
    (fun t _ ↦ by
      simp only [EReal.toReal_coe, zero_pow two_ne_zero, sub_zero, Real.rpow_two, one_mul, le_rfl,
        and_self])
    (fun t ht ↦ ⟨fderiv ℝ g t, ?_, ?_⟩)⟩
  · rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 2, by norm_num, fun y _ _ _ _ ξ hξ ↦ ?_⟩
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd y), Set.mem_singleton_iff] at hξ
    rw [hξ, norm_fderiv_real_of_hasDerivAt (hg_hd y)]
    have hrpow : ((φ y).toReal - (φ 0).toReal) ^ (1 / 2 : ℝ) = |y| := by
      simp only [φ, g, EReal.toReal_coe, zero_pow two_ne_zero, sub_zero,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    change 2 * ((φ y).toReal - (φ 0).toReal) ^ (1 / 2 : ℝ) ≤ |2 * y|
    rw [hrpow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · change fderiv ℝ g t ∈ limitingSubdiff φ t
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd t)]; exact Set.mem_singleton _
  · rw [norm_fderiv_real_of_hasDerivAt (hg_hd t), Real.rpow_one, abs_of_pos (by linarith [ht.1])]

/-- The nonsmooth $C^1$ power function $x \mapsto |x|^{3/2}$ has minimal subdifferential
Łojasiewicz exponent $1/3$ at $0$. -/
theorem isMinimalLojasiewiczExponentAt_abs_three_halves :
    IsMinimalLojasiewiczExponentAt (fun x : ℝ ↦ ((|x| ^ (3 / 2 : ℝ) : ℝ) : EReal)) 0 (1 / 3) := by
  let g : ℝ → ℝ := fun x ↦ |x| ^ (3 / 2 : ℝ)
  let φ : ℝ → EReal := fun x ↦ (g x : EReal)
  have hg_cd : ∀ y : ℝ, ContDiffAt ℝ 1 g y :=
    fun y ↦ (VariationalAnalysis.contDiff_abs_rpow (by norm_num : (1 : ℝ) < 3 / 2)).contDiffAt
  refine ⟨?_, fun q hq ↦ not_hasSubdiffLojasiewiczAt_of_ray (γ := fun t ↦ t) (s := 1 / 2)
    (by norm_num : (0 : ℝ) < 3 / 2) zero_lt_one (by norm_num : (0 : ℝ) < 3 / 2)
    hq.1 (by linarith [hq.2])
    (fun t ht ↦ by simp [abs_of_pos ht.1])
    (fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩)
    (fun t ht ↦ by simp [abs_of_pos ht.1]) (fun t ht ↦ ⟨fderiv ℝ g t, ?_, ?_⟩)⟩
  · rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 3 / 2, by norm_num, fun y _ _ _ _ ξ hξ ↦ ?_⟩
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd y), Set.mem_singleton_iff] at hξ
    rw [hξ, norm_fderiv_real_of_hasDerivAt (hasDerivAt_abs_three_halves y), mul_assoc, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_sign_mul_rpow_half]
    have hrpow : ((φ y).toReal - (φ 0).toReal) ^ (1 / 3 : ℝ) = |y| ^ (1 / 2 : ℝ) := by
      simp only [φ, g, EReal.toReal_coe, abs_zero,
        Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), sub_zero]
      rw [← Real.rpow_mul (abs_nonneg y)]; norm_num
    change (3 / 2 : ℝ) * ((φ y).toReal - (φ 0).toReal) ^ (1 / 3 : ℝ) ≤
      (3 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ)
    rw [hrpow]
  · change fderiv ℝ g t ∈ limitingSubdiff φ t
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd t)]; exact Set.mem_singleton _
  · rw [norm_fderiv_real_of_hasDerivAt (hasDerivAt_abs_three_halves t), mul_assoc, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_sign_mul_rpow_half, abs_of_pos ht.1]

/-- `example1Fun` is continuously differentiable ($C^1$) on $\mathbb{R}$. -/
theorem contDiff_example1Fun : ContDiff ℝ 1 example1Fun :=
  (VariationalAnalysis.contDiff_abs_rpow (by norm_num : (1 : ℝ) < 3 / 2)).add (contDiff_id.pow 2)

/-- Exact scalar derivative of `example1Fun` at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_example1Fun (x : ℝ) :
    HasDerivAt example1Fun ((3 / 2 : ℝ) * Real.sign x * |x| ^ (1 / 2 : ℝ) + 2 * x) x := by
  rw [example1Fun_def]
  exact (hasDerivAt_abs_three_halves x).fun_add (by simpa using hasDerivAt_pow 2 x)

private lemma abs_deriv_example1Fun_eq (x : ℝ) :
    |(3 / 2 : ℝ) * Real.sign x * |x| ^ (1 / 2 : ℝ) + 2 * x| =
      (3 / 2 : ℝ) * |x| ^ (1 / 2 : ℝ) + 2 * |x| := by
  have hu : 0 ≤ |x| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg x) _
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [show (3 / 2 : ℝ) * Real.sign x * |x| ^ (1 / 2 : ℝ) + 2 * x =
        -((3 / 2 : ℝ) * |x| ^ (1 / 2 : ℝ) + 2 * |x|) by
        rw [Real.sign_of_neg hx, abs_of_neg hx]; ring,
      abs_neg, abs_of_nonneg (by positivity)]
  · simp
  · rw [show (3 / 2 : ℝ) * Real.sign x * |x| ^ (1 / 2 : ℝ) + 2 * x =
        (3 / 2 : ℝ) * |x| ^ (1 / 2 : ℝ) + 2 * |x| by
        rw [Real.sign_of_pos hx, abs_of_pos hx]; ring,
      abs_of_nonneg (by positivity)]

/-- Global cubic derivative lower bound for $L(x) = |x|^{3/2} + x^2$ across all $x \in \mathbb{R}$:
$\left|\frac{3}{2}\mathrm{sign}(x)|x|^{1/2} + 2x\right|^3 \ge |x|^{3/2} + x^2$. -/
theorem example1_deriv_cube_ge (x : ℝ) :
    |x| ^ (3 / 2 : ℝ) + x ^ 2 ≤
      |(3 / 2 : ℝ) * Real.sign x * |x| ^ (1 / 2 : ℝ) + 2 * x| ^ 3 := by
  let u : ℝ := |x| ^ (1 / 2 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg (abs_nonneg x) _
  have hu2 : u ^ 2 = |x| := rpow_half_sq x
  have hu3 : u ^ 3 = |x| ^ (3 / 2 : ℝ) := rpow_half_cube x
  have hu4 : u ^ 4 = x ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, sq_abs]
  rw [abs_deriv_example1Fun_eq, ← hu3, ← hu4]
  change u ^ 3 + u ^ 4 ≤ ((3 / 2 : ℝ) * u + 2 * |x|) ^ 3
  rw [← hu2]
  nlinarith [pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5, pow_nonneg hu 6]

/-- Global $1/3$-power derivative inequality for $L(x) = |x|^{3/2} + x^2$ across all
$x \in \mathbb{R}$:
$\frac{1}{5}(|x|^{3/2} + x^2)^{1/3} \le \left|\frac{3}{2}\mathrm{sign}(x)|x|^{1/2} + 2x\right|$. -/
theorem example1_deriv_rpow_one_third_le (x : ℝ) :
    (1 / 5 : ℝ) * (|x| ^ (3 / 2 : ℝ) + x ^ 2) ^ (1 / 3 : ℝ) ≤
      |(3 / 2 : ℝ) * Real.sign x * |x| ^ (1 / 2 : ℝ) + 2 * x| := by
  have hsum_nn : 0 ≤ |x| ^ (3 / 2 : ℝ) + x ^ 2 := example1Fun_nonneg x
  have hpow := Real.rpow_le_rpow hsum_nn (example1_deriv_cube_ge x) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (abs_nonneg _),
    show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  linarith [Real.rpow_nonneg hsum_nn (1 / 3 : ℝ)]

/-- `example1Cost` satisfies the subdifferential Łojasiewicz property at $0$ with lower exponent
$1/3 < 1/2$. -/
theorem hasSubdiffLojasiewiczAt_example1Cost :
    HasSubdiffLojasiewiczAt example1Cost 0 (1 / 3) := by
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
    Set.univ, Filter.univ_mem, 1, zero_lt_one, 1 / 5, by norm_num, fun y _ _ _ _ ξ hξ ↦ ?_⟩
  rw [example1Cost_def,
    limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiff_example1Fun.contDiffAt,
    Set.mem_singleton_iff] at hξ
  rw [hξ, norm_fderiv_real_of_hasDerivAt (hasDerivAt_example1Fun y),
    example1Cost_apply y, example1Cost_apply 0, example1Fun_zero, EReal.coe_zero,
    EReal.toReal_zero, sub_zero, EReal.toReal_coe, example1Fun_apply]
  exact example1_deriv_rpow_one_third_le y

/-- The lower exponent $1/3$ is the minimal subdifferential Łojasiewicz exponent of `example1Cost`
at $0$. -/
theorem isMinimalLojasiewiczExponentAt_example1Cost :
    IsMinimalLojasiewiczExponentAt example1Cost 0 (1 / 3) := by
  refine ⟨hasSubdiffLojasiewiczAt_example1Cost, fun q hq ↦
    not_hasSubdiffLojasiewiczAt_of_ray (γ := fun t ↦ t) (s := 1 / 2)
      (by norm_num : (0 : ℝ) < 3 / 2) zero_lt_two (by norm_num : (0 : ℝ) < 4)
      hq.1 (by linarith [hq.2])
      (fun t ht ↦ by simp [abs_of_pos ht.1])
      (fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩)
      (fun t ht ↦ ?_) (fun t ht ↦ ⟨fderiv ℝ example1Fun t, ?_, ?_⟩)⟩
  · simp only [example1Cost_apply, EReal.toReal_coe, example1Fun_apply, abs_of_pos ht.1]
    have h0 : |0| ^ (3 / 2 : ℝ) + (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, sub_zero]
    have hsq_le : t ^ 2 ≤ t ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast t 2]
      exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.le.trans (by norm_num)) (by norm_num)
    exact ⟨by linarith [sq_nonneg t], by linarith⟩
  · rw [example1Cost_def,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiff_example1Fun.contDiffAt]
    exact Set.mem_singleton _
  · rw [norm_fderiv_real_of_hasDerivAt (hasDerivAt_example1Fun t),
      abs_deriv_example1Fun_eq, abs_of_pos ht.1]
    have ht_le : t ≤ t ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.le.trans (by norm_num)) (by norm_num)
    linarith [Real.rpow_nonneg ht.1.le (1 / 2 : ℝ)]

/-! ### Block-Separable Sum Subdifferential and PLK Calculus -/

/-- Block-separable sum $x \mapsto \sum_{j=1}^m f_j(x_j)$ of extended-real functionals
$f_j : E_j \to \overline{\mathbb{R}}$ on the Euclidean block product space $\mathrm{PiLp}\,2\,E$. -/
noncomputable def blockSeparableSum {m : ℕ} {E : Fin m → Type*}
    (f : ∀ j, E j → EReal) (x : PiLp 2 E) : EReal :=
  ∑ j : Fin m, f j (x j)

/-- Definitional unfolding of `blockSeparableSum`. -/
theorem blockSeparableSum_def {m : ℕ} {E : Fin m → Type*} (f : ∀ j, E j → EReal) :
    blockSeparableSum f = fun x : PiLp 2 E ↦ ∑ j : Fin m, f j (x j) := rfl

/-- Pointwise evaluation of `blockSeparableSum`. -/
@[simp, grind =]
theorem blockSeparableSum_apply {m : ℕ} {E : Fin m → Type*}
    (f : ∀ j, E j → EReal) (x : PiLp 2 E) :
    blockSeparableSum f x = ∑ j : Fin m, f j (x j) := rfl

/-- Continuous linear injection of the $j$-th block $E_j$ into $\mathrm{PiLp}\,2\,E$. -/
noncomputable def blockSingleL {m : ℕ} (E : Fin m → Type*)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] (j : Fin m) :
    E j →L[ℝ] PiLp 2 E :=
  ((PiLp.continuousLinearEquiv 2 ℝ E).symm : (∀ i, E i) →L[ℝ] PiLp 2 E).comp
    (ContinuousLinearMap.single (R := ℝ) (φ := E) j)

/-- Definitional unfolding of `blockSingleL`. -/
theorem blockSingleL_def {m : ℕ} (E : Fin m → Type*)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] (j : Fin m) :
    blockSingleL E j =
      ((PiLp.continuousLinearEquiv 2 ℝ E).symm : (∀ i, E i) →L[ℝ] PiLp 2 E).comp
        (ContinuousLinearMap.single (R := ℝ) (φ := E) j) := rfl

/-- Pointwise evaluation of `blockSingleL`. -/
@[simp, grind =]
theorem blockSingleL_apply {m : ℕ} {E : Fin m → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (j : Fin m) (u : E j) :
    blockSingleL E j u = PiLp.single 2 j u := rfl

private lemma norm_comp_blockSingleL_le {m : ℕ} {E : Fin m → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (ξ : PiLp 2 E →L[ℝ] ℝ) (j : Fin m) :
    ‖ξ.comp (blockSingleL E j)‖ ≤ ‖ξ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun u ↦ by
    calc ‖(ξ.comp (blockSingleL E j)) u‖
        = ‖ξ (PiLp.single 2 j u)‖ := rfl
      _ ≤ ‖ξ‖ * ‖PiLp.single 2 j u‖ := ξ.le_opNorm _
      _ = ‖ξ‖ * ‖u‖ := by rw [PiLp.norm_single]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (h : ∀ i ∈ s, a i ≠ ⊥) : (∑ i ∈ s, a i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ne_eq, EReal.add_eq_bot_iff]; push Not
    exact ⟨h i (Finset.mem_insert_self i s), ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)⟩

private lemma ereal_mem_ne_top_of_sum_ne_top {ι : Type*} {s : Finset ι} {a : ι → EReal}
    (hbot : ∀ i ∈ s, a i ≠ ⊥) (htop : (∑ i ∈ s, a i) ≠ ⊤) {j : ι} (hj : j ∈ s) : a j ≠ ⊤ := by
  classical
  intro htop_j; apply htop; rw [← Finset.add_sum_erase s a hj, htop_j]
  exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi))

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, (a i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, EReal.coe_add, ih, Finset.sum_insert hi]

private lemma ereal_sum_eq_coe_sum_toReal {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (hbot : ∀ i ∈ s, a i ≠ ⊥) (htop : ∀ i ∈ s, a i ≠ ⊤) :
    (∑ i ∈ s, a i) = ((∑ i ∈ s, (a i).toReal : ℝ) : EReal) := by
  rw [ereal_coe_finset_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (htop i hi) (hbot i hi)).symm

private lemma clm_sum_blockSingleL_proj {m : ℕ} {E : Fin m → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (ξ : PiLp 2 E →L[ℝ] ℝ) :
    (∑ j : Fin m, (ξ.comp (blockSingleL E j)).comp (PiLp.proj 2 E j)) = ξ := by
  ext x
  have hx : x = ∑ j : Fin m, blockSingleL E j (x j) := by ext i; simp
  conv_rhs => rw [hx, map_sum]
  simp

/-- Exact coordinatewise characterization of the Fréchet subdifferential of `blockSeparableSum f`
on $\mathrm{PiLp}\,2\,E$ when no summand takes the value $-\infty$. -/
theorem mem_frechetSubdiff_blockSeparableSum_iff {m : ℕ} {E : Fin m → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {f : ∀ j, E j → EReal} (hbot : ∀ j z, f j z ≠ ⊥)
    {x : PiLp 2 E} {ξ : PiLp 2 E →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (blockSeparableSum f) x ↔
      ∀ j : Fin m, ξ.comp (blockSingleL E j) ∈ frechetSubdiff (f j) (x j) := by
  constructor
  · rintro ⟨_, htop_sum, hineq⟩ j
    have htop_all : ∀ i : Fin m, f i (x i) ≠ ⊤ := fun i ↦
      ereal_mem_ne_top_of_sum_ne_top (fun k _ ↦ hbot k (x k)) htop_sum (Finset.mem_univ i)
    refine ⟨hbot j (x j), htop_all j, fun ε hε ↦ ?_⟩
    let upd : E j → PiLp 2 E := fun u ↦ x + blockSingleL E j (u - x j)
    have hupd_cont : ContinuousAt upd (x j) := continuousAt_const.add
      (((blockSingleL E j).continuous.continuousAt).comp (continuousAt_id.sub continuousAt_const))
    have hupd_tendsto : Tendsto upd (𝓝 (x j)) (𝓝 x) := by
      simpa [show upd (x j) = x by simp [upd]] using hupd_cont.tendsto
    filter_upwards [hupd_tendsto.eventually (hineq ε hε)] with u hu
    have hdiff : upd u - x = blockSingleL E j (u - x j) := add_sub_cancel_left _ _
    have hnorm : ‖upd u - x‖ = ‖u - x j‖ := by rw [hdiff, blockSingleL_apply, PiLp.norm_single]
    have hupd_j : (upd u) j = u := by simp [upd, PiLp.single_eq_same]
    have hupd_ne : ∀ i : Fin m, i ≠ j → (upd u) i = x i :=
      fun i hij ↦ by simp [upd, Pi.single_eq_of_ne hij]
    let rest : ℝ := ∑ i ∈ Finset.univ.erase j, (f i (x i)).toReal
    have hsum_x : (blockSeparableSum f x).toReal = (f j (x j)).toReal + rest := by
      rw [blockSeparableSum_apply,
        ereal_sum_eq_coe_sum_toReal Finset.univ (fun i _ ↦ hbot i (x i)) (fun i _ ↦ htop_all i),
        EReal.toReal_coe, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hsum_u : blockSeparableSum f (upd u) = f j u + (rest : EReal) := by
      rw [blockSeparableSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hupd_j]; congr 1
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hupd_ne i (Finset.ne_of_mem_erase hi)]]
      exact ereal_sum_eq_coe_sum_toReal _ (fun i _ ↦ hbot i (x i)) (fun i _ ↦ htop_all i)
    rw [hnorm, hdiff, hsum_x, hsum_u] at hu
    cases hfu : f j u with
    | bot => exact False.elim (hbot j u hfu)
    | top => exact le_top
    | coe val =>
      rw [hfu, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu; rw [EReal.coe_le_coe_iff]
      change (f j (x j)).toReal + ξ (blockSingleL E j (u - x j)) - ε * ‖u - x j‖ ≤ val; linarith
  · intro h
    let e := PiLp.continuousLinearEquiv 2 ℝ E
    have hpulled := (mem_frechetSubdiff_comp_continuousLinearEquiv e
      (φ := fun y : ∀ j, E j ↦ ∑ j : Fin m, f j (y j)) (x := x)).2
      (mem_frechetSubdiff_sum_pi (F := E) (x := e x) (ξ := fun j ↦ ξ.comp (blockSingleL E j)) h)
    have hlin : (∑ j : Fin m, (ξ.comp (blockSingleL E j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := E) j)).comp (e : PiLp 2 E →L[ℝ] ∀ j, E j) = ξ := by
      (conv_rhs => rw [← clm_sum_blockSingleL_proj ξ]); ext v; simp [e]
    rwa [hlin] at hpulled

/-- Exact coordinatewise characterization of the Mordukhovich limiting subdifferential of
`blockSeparableSum f` on $\mathrm{PiLp}\,2\,E$ for lower semicontinuous summands avoiding
$-\infty$. -/
theorem mem_limitingSubdiff_blockSeparableSum_iff {m : ℕ} {E : Fin m → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {f : ∀ j, E j → EReal} (hbot : ∀ j z, f j z ≠ ⊥)
    (hlsc : ∀ j, LowerSemicontinuous (f j))
    {x : PiLp 2 E} {ξ : PiLp 2 E →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff (blockSeparableSum f) x ↔
      ∀ j : Fin m, ξ.comp (blockSingleL E j) ∈ limitingSubdiff (f j) (x j) := by
  constructor
  · rintro ⟨_, htop_sum, u, η, hmem, hu, hval, hη⟩ j
    have htop_x : ∀ i : Fin m, f i (x i) ≠ ⊤ := fun i ↦
      ereal_mem_ne_top_of_sum_ne_top (fun k _ ↦ hbot k (x k)) htop_sum (Finset.mem_univ i)
    have hfre_j : ∀ n i, (η n).comp (blockSingleL E i) ∈ frechetSubdiff (f i) (u n i) :=
      fun n i ↦ (mem_frechetSubdiff_blockSeparableSum_iff hbot).1 (hmem n) i
    have hsum_x : (blockSeparableSum f x).toReal = ∑ i : Fin m, (f i (x i)).toReal := by
      rw [blockSeparableSum_apply,
        ereal_sum_eq_coe_sum_toReal Finset.univ (fun i _ ↦ hbot i (x i)) (fun i _ ↦ htop_x i),
        EReal.toReal_coe]
    have hsum_n : ∀ n, (blockSeparableSum f (u n)).toReal =
        ∑ i : Fin m, (f i (u n i)).toReal := fun n ↦ by
      rw [blockSeparableSum_apply, ereal_sum_eq_coe_sum_toReal Finset.univ
        (fun i _ ↦ (hfre_j n i).1) (fun i _ ↦ (hfre_j n i).2.1), EReal.toReal_coe]
    have hu_coord : ∀ i : Fin m, Tendsto (fun n ↦ u n i) atTop (𝓝 (x i)) :=
      fun i ↦ ((PiLp.continuous_apply 2 E i).tendsto x).comp hu
    have hcomp_cont : Continuous (fun ω : PiLp 2 E →L[ℝ] ℝ ↦ ω.comp (blockSingleL E j)) :=
      ((ContinuousLinearMap.compL ℝ (E j) (PiLp 2 E) ℝ).flip (blockSingleL E j)).continuous
    refine ⟨hbot j (x j), htop_x j, fun n ↦ u n j, fun n ↦ (η n).comp (blockSingleL E j),
      fun n ↦ hfre_j n j, hu_coord j, Metric.tendsto_atTop.2 fun ε hε ↦ ?_,
      (hcomp_cont.tendsto ξ).comp hη⟩
    let δ : ℝ := ε / (2 * ((m : ℝ) + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hlsc_ev : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ∀ᶠ n in atTop, (f i (x i)).toReal - δ < (f i (u n i)).toReal := fun i _ ↦ by
      have hlt : (((f i (x i)).toReal - δ : ℝ) : EReal) < f i (x i) := by
        conv_rhs => rw [← EReal.coe_toReal (htop_x i) (hbot i (x i))]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [(hu_coord i).eventually ((hlsc i).lowerSemicontinuousAt (x i) _ hlt)] with
        n hn
      exact EReal.coe_lt_coe_iff.1
        (by rwa [EReal.coe_toReal (hfre_j n i).2.1 (hfre_j n i).1] : _ < _)
    have hsum_ev : ∀ᶠ n in atTop,
        |(∑ i : Fin m, (f i (u n i)).toReal) - (∑ i : Fin m, (f i (x i)).toReal)| < ε / 2 := by
      filter_upwards [(Metric.tendsto_nhds.1 hval) (ε / 2) (half_pos hε)] with n hn
      rwa [Real.dist_eq, hsum_n n, hsum_x] at hn
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (((Filter.eventually_all_finset Finset.univ).2 hlsc_ev).and hsum_ev)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlow, htot⟩ := hN n hn
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, ?_⟩
    · have hδ_lt : δ < ε := div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith [hlow j (Finset.mem_univ j)]
    · have herase_low : ∑ i ∈ Finset.univ.erase j, (-δ) ≤
          ∑ i ∈ Finset.univ.erase j, ((f i (u n i)).toReal - (f i (x i)).toReal) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [hlow i (Finset.mem_univ i)]
      rw [Finset.sum_const, nsmul_eq_mul] at herase_low
      have hcard_le : ((Finset.univ.erase j).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (Finset.univ.erase j)).trans_eq (Fintype.card_fin m)
      have hsplit : (∑ i : Fin m, (f i (u n i)).toReal) - (∑ i : Fin m, (f i (x i)).toReal) =
          ((f j (u n j)).toReal - (f j (x j)).toReal) +
            ∑ i ∈ Finset.univ.erase j, ((f i (u n i)).toReal - (f i (x i)).toReal) := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hmδ : (m : ℝ) * δ < ε / 2 := by
        dsimp [δ]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
      nlinarith [(abs_lt.1 htot).2]
  · intro h
    let e := PiLp.continuousLinearEquiv 2 ℝ E
    have hpulled := (mem_limitingSubdiff_comp_continuousLinearEquiv e
      (φ := fun y : ∀ j, E j ↦ ∑ j : Fin m, f j (y j)) (x := x)).2
      (mem_limitingSubdiff_sum_pi (F := E) (x := e x) (ξ := fun j ↦ ξ.comp (blockSingleL E j)) h)
    have hlin : (∑ j : Fin m, (ξ.comp (blockSingleL E j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := E) j)).comp (e : PiLp 2 E →L[ℝ] ∀ j, E j) = ξ := by
      (conv_rhs => rw [← clm_sum_blockSingleL_proj ξ]); ext v; simp [e]
    rwa [hlin] at hpulled

/-- **Block-separable sum PLK exponent calculus**: if $m > 0$ and each block functional
$f_j : E_j \to \overline{\mathbb{R}}$ ($j \in \mathrm{Fin}\,m$) is lower semicontinuous, avoids
$-\infty$, and satisfies `HasSubdiffLojasiewiczAt (f j) (xBar j) (α j)`, then
`blockSeparableSum f` on $\mathrm{PiLp}\,2\,E$ satisfies `HasSubdiffLojasiewiczAt` at `xBar` with
exponent $\max_{j} \alpha_j$. -/
theorem hasSubdiffLojasiewiczAt_blockSeparableSum {m : ℕ} (hm : 0 < m)
    {E : Fin m → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {f : ∀ j, E j → EReal} {α : Fin m → ℝ} {xBar : PiLp 2 E}
    (hbot : ∀ j z, f j z ≠ ⊥)
    (hlsc : ∀ j, LowerSemicontinuous (f j))
    (hkl : ∀ j, HasSubdiffLojasiewiczAt (f j) (xBar j) (α j)) :
    HasSubdiffLojasiewiczAt (blockSeparableSum f) xBar
      (Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)) α) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)
  set αMax : ℝ := Finset.univ.sup' hne α
  have hαMax_Ioo : αMax ∈ Set.Ioo 0 1 :=
    ⟨((hkl ⟨0, hm⟩).1.1).trans_le (Finset.le_sup' α (Finset.mem_univ _)),
      (Finset.sup'_lt_iff hne).2 fun j _ ↦ (hkl j).1.2⟩
  have hkl_unp : ∀ j, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ y ∈ Metric.ball (xBar j) r, f j y ≠ ⊥ → f j y ≠ ⊤ →
        (f j y).toReal ∈ Set.Ioo (f j (xBar j)).toReal ((f j (xBar j)).toReal + η) →
        ∀ ξj ∈ limitingSubdiff (f j) y,
          c * ((f j y).toReal - (f j (xBar j)).toReal) ^ (α j) ≤ ‖ξj‖ := fun j ↦ by
    obtain ⟨_, _, _, U, hU, η, hη, c, hc, hineq⟩ :=
      hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.1 (hkl j)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨r, hr, η, hη, c, hc, fun y hy ↦ hineq y (hrU hy)⟩
  choose r hr η hη c hc hineq using hkl_unp
  let ηMin : ℝ := min 1 (Finset.univ.inf' hne η)
  have hηMin_pos : 0 < ηMin := lt_min zero_lt_one ((Finset.lt_inf'_iff hne).2 fun j _ ↦ hη j)
  let εLsc : ℝ := ηMin / (2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hεLsc_pos : 0 < εLsc := div_pos hηMin_pos (by positivity)
  have hlsc_ball : ∀ j : Fin m, ∃ rL > (0 : ℝ), ∀ y ∈ Metric.ball (xBar j) rL,
      (((f j (xBar j)).toReal - εLsc : ℝ) : EReal) < f j y := fun j ↦ by
    have hlt : (((f j (xBar j)).toReal - εLsc : ℝ) : EReal) < f j (xBar j) := by
      conv_rhs => rw [← EReal.coe_toReal (hkl j).2.2.1 (hkl j).2.1]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    exact Metric.mem_nhds_iff.1 ((hlsc j).lowerSemicontinuousAt (xBar j) _ hlt)
  choose rL hrL hlsc_ineq using hlsc_ball
  let R : ℝ := Finset.univ.inf' hne fun j ↦ min (r j) (rL j)
  have hR_pos : 0 < R := (Finset.lt_inf'_iff hne).2 fun j _ ↦ lt_min (hr j) (hrL j)
  let cMin : ℝ := Finset.univ.inf' hne c
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff hne).2 fun j _ ↦ hc j
  have hxBar_sum : blockSeparableSum f xBar =
      ((∑ j : Fin m, (f j (xBar j)).toReal : ℝ) : EReal) :=
    ereal_sum_eq_coe_sum_toReal Finset.univ (fun j _ ↦ hbot j (xBar j))
      (fun j _ ↦ (hkl j).2.2.1)
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨hαMax_Ioo, by rw [hxBar_sum]; exact EReal.coe_ne_bot _,
    by rw [hxBar_sum]; exact EReal.coe_ne_top _,
    Metric.ball xBar R, Metric.ball_mem_nhds xBar hR_pos, ηMin / 2, half_pos hηMin_pos,
    cMin * (m : ℝ) ^ (-αMax), mul_pos hcMin_pos (Real.rpow_pos_of_pos hm_pos _),
    fun y hy _ hytop hyval ξ hξ ↦ ?_⟩
  have hytop_j : ∀ j : Fin m, f j (y j) ≠ ⊤ := fun j ↦
    ereal_mem_ne_top_of_sum_ne_top (fun i _ ↦ hbot i (y i)) hytop (Finset.mem_univ j)
  have hy_sum : (blockSeparableSum f y).toReal = ∑ j : Fin m, (f j (y j)).toReal := by
    rw [blockSeparableSum_apply,
      ereal_sum_eq_coe_sum_toReal Finset.univ (fun j _ ↦ hbot j (y j)) (fun j _ ↦ hytop_j j),
      EReal.toReal_coe]
  set S : ℝ := (blockSeparableSum f y).toReal - (blockSeparableSum f xBar).toReal
  have hS_pos : 0 < S := sub_pos.2 hyval.1
  have hS_eq : S = ∑ j : Fin m, ((f j (y j)).toReal - (f j (xBar j)).toReal) := by
    simp only [S, hy_sum, hxBar_sum, EReal.toReal_coe, Finset.sum_sub_distrib]
  have hex_j : ∃ j : Fin m, S / (m : ℝ) ≤ (f j (y j)).toReal - (f j (xBar j)).toReal := by
    by_contra! hlt_all
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne (g := fun _ ↦ S / (m : ℝ)) fun j _ ↦ hlt_all j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ S hm_pos.ne'] at hsum_lt
    linarith [hS_eq]
  obtain ⟨j, hj_ge⟩ := hex_j
  set dj : ℝ := (f j (y j)).toReal - (f j (xBar j)).toReal
  have hdj_pos : 0 < dj := (div_pos hS_pos hm_pos).trans_le hj_ge
  have hy_coord_dist : ∀ i : Fin m, dist (y i) (xBar i) < min (r i) (rL i) := fun i ↦
    (PiLp.dist_apply_le y xBar i).trans_lt
      ((Metric.mem_ball.1 hy).trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
  have hlow_all : ∀ i : Fin m, -εLsc < (f i (y i)).toReal - (f i (xBar i)).toReal := fun i ↦ by
    have h1 := hlsc_ineq i (y i) (Metric.mem_ball.2 ((hy_coord_dist i).trans_le (min_le_right _ _)))
    rw [← EReal.coe_toReal (hytop_j i) (hbot i (y i))] at h1
    linarith [EReal.coe_lt_coe_iff.1 h1]
  have hdj_lt_ηMin : dj < ηMin := by
    have herase : ∑ i ∈ Finset.univ.erase j, (-εLsc) ≤
        ∑ i ∈ Finset.univ.erase j, ((f i (y i)).toReal - (f i (xBar i)).toReal) :=
      Finset.sum_le_sum fun i _ ↦ (hlow_all i).le
    rw [Finset.sum_const, nsmul_eq_mul] at herase
    have hcard_le : ((Finset.univ.erase j).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.erase j)).trans_eq (Fintype.card_fin m)
    have hsplit : S = dj +
        ∑ i ∈ Finset.univ.erase j, ((f i (y i)).toReal - (f i (xBar i)).toReal) := by
      rw [hS_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hmε : (m : ℝ) * εLsc = ηMin / 2 := by dsimp [εLsc]; field_simp [hm_pos.ne']
    nlinarith [hyval.2]
  have hkl_j := hineq j (y j) (Metric.mem_ball.2 ((hy_coord_dist j).trans_le (min_le_left _ _)))
    (hbot j (y j)) (hytop_j j)
    ⟨by linarith [hdj_pos],
      by linarith [hdj_lt_ηMin.trans_le ((min_le_right _ _).trans
        (Finset.inf'_le η (Finset.mem_univ j)))]⟩
    (ξ.comp (blockSingleL E j)) ((mem_limitingSubdiff_blockSeparableSum_iff hbot hlsc).1 hξ j)
  calc cMin * (m : ℝ) ^ (-αMax) * S ^ αMax
      = cMin * (S / (m : ℝ)) ^ αMax := by
        rw [Real.div_rpow hS_pos.le hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le,
          mul_assoc, mul_comm (S ^ αMax)]
    _ ≤ cMin * dj ^ αMax := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_pos hS_pos hm_pos).le hj_ge hαMax_Ioo.1.le) hcMin_pos.le
    _ ≤ cMin * dj ^ (α j) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hdj_pos (hdj_lt_ηMin.le.trans (min_le_left _ _))
          (Finset.le_sup' α (Finset.mem_univ j))) hcMin_pos.le
    _ ≤ c j * dj ^ (α j) := mul_le_mul_of_nonneg_right (Finset.inf'_le c (Finset.mem_univ j))
        (Real.rpow_nonneg hdj_pos.le _)
    _ ≤ ‖ξ.comp (blockSingleL E j)‖ := hkl_j
    _ ≤ ‖ξ‖ := norm_comp_blockSingleL_le ξ j

/-! ### Proximally Perturbed Potential PLK Calculus -/

/-- Proximally perturbed potential $F(x, y) := f(x) + \frac{\beta}{2}\|x - y\|^2$ on the Euclidean
product space $\mathrm{WithLp}\,2\,(E \times E)$. -/
noncomputable def proxPerturbedCost {E : Type*} [NormedAddCommGroup E]
    (f : E → EReal) (β : ℝ) (z : WithLp 2 (E × E)) : EReal :=
  f z.fst + (((β / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `proxPerturbedCost`. -/
theorem proxPerturbedCost_def {E : Type*} [NormedAddCommGroup E]
    (f : E → EReal) (β : ℝ) :
    proxPerturbedCost f β =
      fun z : WithLp 2 (E × E) ↦ f z.fst + (((β / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) := rfl

/-- Componentwise evaluation of `proxPerturbedCost`. -/
@[simp, grind =]
theorem proxPerturbedCost_apply {E : Type*} [NormedAddCommGroup E]
    (f : E → EReal) (β : ℝ) (z : WithLp 2 (E × E)) :
    proxPerturbedCost f β z = f z.fst + (((β / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) := rfl

/-- **Proximally perturbed potential PLK exponent transfer**: on any real inner product space $E$,
if $\alpha \in [1/2, 1)$, $\beta > 0$, and $f : E \to \overline{\mathbb{R}}$ satisfies
`HasSubdiffLojasiewiczAt f xBar α`, then `proxPerturbedCost f β` satisfies
`HasSubdiffLojasiewiczAt` at $(\bar x, \bar x)$ with the same exponent $\alpha$. -/
theorem hasSubdiffLojasiewiczAt_proxPerturbedCost {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {xBar : E} {α β : ℝ}
    (hα : α ∈ Set.Ico (1 / 2) 1) (hβ : 0 < β)
    (hkl : HasSubdiffLojasiewiczAt f xBar α) :
    HasSubdiffLojasiewiczAt (proxPerturbedCost f β) (WithLp.toLp 2 (xBar, xBar)) α := by
  let swap : WithLp 2 (E × E) ≃L[ℝ] WithLp 2 (E × E) :=
    (LinearIsometryEquiv.withLpProdComm 2 ℝ E E).toContinuousLinearEquiv
  have hfun : proxPerturbedCost f β = highOrderProxJoint f 2 (1 / β) ∘ swap := by
    ext z
    simp only [Function.comp_apply, proxPerturbedCost_apply, highOrderProxJoint_apply,
      highOrderProxObj_apply]
    change f z.fst + (((β / 2) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) =
      f z.fst + ((‖z.snd - z.fst‖ ^ (2 : ℝ) / (2 * (1 / β)) : ℝ) : EReal)
    rw [norm_sub_rev z.snd z.fst, Real.rpow_two]; congr 2; field_simp [hβ.ne']
  have hdiag := hasSubdiffLojasiewiczAt_highOrderProxJoint_diag one_lt_two (one_div_pos.2 hβ)
    (by norm_num; exact hα) hkl
  rw [hfun]
  exact (hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv swap).2 hdiag

/-! ### Minimality of Block-Separable PLK Exponents at Critical Points -/

/-- **Minimality of $\max_j \alpha_j$ at blockwise critical points**: if $m > 0$ and each block
functional $f_j : E_j \to \overline{\mathbb{R}}$ is lower semicontinuous, avoids $-\infty$, has a
critical point at $\bar x_j$ ($0 \in \partial f_j(\bar x_j)$), and has minimal Łojasiewicz exponent
$\alpha_j$ at $\bar x_j$, then `blockSeparableSum f` has minimal Łojasiewicz exponent
$\max_j \alpha_j$ at $\bar x$. -/
theorem isMinimalLojasiewiczExponentAt_blockSeparableSum {m : ℕ} (hm : 0 < m)
    {E : Fin m → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {f : ∀ j, E j → EReal} {α : Fin m → ℝ} {xBar : PiLp 2 E}
    (hbot : ∀ j z, f j z ≠ ⊥)
    (hlsc : ∀ j, LowerSemicontinuous (f j))
    (hcrit : ∀ j, (0 : E j →L[ℝ] ℝ) ∈ limitingSubdiff (f j) (xBar j))
    (hmin : ∀ j, IsMinimalLojasiewiczExponentAt (f j) (xBar j) (α j)) :
    IsMinimalLojasiewiczExponentAt (blockSeparableSum f) xBar
      (Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)) α) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)
  refine ⟨hasSubdiffLojasiewiczAt_blockSeparableSum hm hbot hlsc fun j ↦ (hmin j).1,
    fun q hq hkl_sum ↦ ?_⟩
  obtain ⟨j, _, hj_lt⟩ := (Finset.lt_sup'_iff hne).1 hq.2
  refine (hmin j).2 q ⟨hq.1, hj_lt⟩ ?_
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm] at hkl_sum ⊢
  rcases hkl_sum with ⟨hq_Ioo, _, _, U, hU, η, hη, c, hc, hineq⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨hq_Ioo, (hmin j).1.2.1, (hmin j).1.2.2.1,
    Metric.ball (xBar j) r, Metric.ball_mem_nhds (xBar j) hr, η, hη, c, hc,
    fun u hu _ _ huval ξj hξj ↦ ?_⟩
  let z : PiLp 2 E := xBar + blockSingleL E j (u - xBar j)
  have hz_ball : z ∈ Metric.ball xBar r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, blockSingleL_apply, PiLp.norm_single]
    rwa [Metric.mem_ball, dist_eq_norm] at hu
  have hz_j : z j = u := by simp [z, PiLp.single_eq_same]
  have hz_ne : ∀ i : Fin m, i ≠ j → z i = xBar i :=
    fun i hij ↦ by simp [z, Pi.single_eq_of_ne hij]
  let ξ : PiLp 2 E →L[ℝ] ℝ := ξj.comp (PiLp.proj 2 E j)
  have hξ_mem : ξ ∈ limitingSubdiff (blockSeparableSum f) z := by
    rw [mem_limitingSubdiff_blockSeparableSum_iff hbot hlsc]; intro i
    by_cases hij : i = j
    · subst hij
      rw [show ξ.comp (blockSingleL E i) = ξj by ext v; simp [ξ, PiLp.single_eq_same], hz_j]
      exact hξj
    · rw [show ξ.comp (blockSingleL E i) = 0 by ext v; simp [ξ, Pi.single_eq_of_ne (Ne.symm hij)],
        hz_ne i hij]
      exact hcrit i
  have htop_xBar : ∀ i : Fin m, f i (xBar i) ≠ ⊤ := fun i ↦ (hmin i).1.2.2.1
  have htop_z : ∀ i : Fin m, f i (z i) ≠ ⊤ := fun i ↦ by
    by_cases hij : i = j
    · subst hij; rwa [hz_j]
    · rw [hz_ne i hij]; exact htop_xBar i
  have hz_sum : blockSeparableSum f z = ((∑ i : Fin m, (f i (z i)).toReal : ℝ) : EReal) :=
    ereal_sum_eq_coe_sum_toReal Finset.univ (fun i _ ↦ hbot i (z i)) (fun i _ ↦ htop_z i)
  have hxBar_sum : blockSeparableSum f xBar =
      ((∑ i : Fin m, (f i (xBar i)).toReal : ℝ) : EReal) :=
    ereal_sum_eq_coe_sum_toReal Finset.univ (fun i _ ↦ hbot i (xBar i)) (fun i _ ↦ htop_xBar i)
  have hdiff_eq : (blockSeparableSum f z).toReal - (blockSeparableSum f xBar).toReal =
      (f j u).toReal - (f j (xBar j)).toReal := by
    rw [hz_sum, hxBar_sum, EReal.toReal_coe, EReal.toReal_coe,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i ↦ (f i (xBar i)).toReal) (Finset.mem_univ j), hz_j,
      Finset.sum_congr rfl fun i hi ↦ by rw [hz_ne i (Finset.ne_of_mem_erase hi)]]
    ring
  have hbd := hineq z (hrU hz_ball) (by rw [hz_sum]; exact EReal.coe_ne_bot _)
    (by rw [hz_sum]; exact EReal.coe_ne_top _)
    ⟨by linarith [huval.1, hdiff_eq], by linarith [huval.2, hdiff_eq]⟩ ξ hξ_mem
  rw [hdiff_eq] at hbd
  refine hbd.trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξj) fun w ↦ ?_)
  exact (ξj.le_opNorm (w j)).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j)
    (norm_nonneg ξj))

/-- Two-block separable function $f(x, y) = |x|^{3/2} + y^2$ on $\mathrm{WithLp}\,2\,(\mathbb{R}
\times \mathbb{R})$ attaining minimal PLK exponent $\max\{1/3, 1/2\} = 1/2$ at $(0, 0)$. -/
noncomputable def example2Cost (z : WithLp 2 (ℝ × ℝ)) : EReal :=
  ((|z.fst| ^ (3 / 2 : ℝ) + z.snd ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `example2Cost`. -/
theorem example2Cost_def :
    example2Cost = fun z : WithLp 2 (ℝ × ℝ) ↦
      ((|z.fst| ^ (3 / 2 : ℝ) + z.snd ^ 2 : ℝ) : EReal) := rfl

/-- Componentwise evaluation of `example2Cost`. -/
@[simp, grind =]
theorem example2Cost_apply (z : WithLp 2 (ℝ × ℝ)) :
    example2Cost z = ((|z.fst| ^ (3 / 2 : ℝ) + z.snd ^ 2 : ℝ) : EReal) := rfl

/-- `example2Cost` ($f(x, y) = |x|^{3/2} + y^2$) has minimal subdifferential Łojasiewicz exponent
$1/2$ at the origin $(0, 0) \in \mathrm{WithLp}\,2\,(\mathbb{R} \times \mathbb{R})$. -/
theorem isMinimalLojasiewiczExponentAt_example2Cost :
    IsMinimalLojasiewiczExponentAt example2Cost 0 (1 / 2) := by
  let E2 : Fin 2 → Type := fun _ ↦ ℝ
  let f2 : ∀ j : Fin 2, E2 j → EReal :=
    Fin.cases (fun x : ℝ ↦ ((|x| ^ (3 / 2 : ℝ) : ℝ) : EReal))
      (fun _ x ↦ ((x ^ 2 : ℝ) : EReal))
  let α2 : Fin 2 → ℝ := ![1 / 3, 1 / 2]
  let iso : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] PiLp 2 E2 :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).trans
        ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm)
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_two]; rfl }
  have hcomp : blockSeparableSum f2 ∘ iso.toContinuousLinearEquiv = example2Cost := by
    ext z; simp only [Function.comp_apply, blockSeparableSum_apply, Fin.sum_univ_two,
      example2Cost_apply, EReal.coe_add]; rfl
  have hbot : ∀ j : Fin 2, ∀ x : E2 j, f2 j x ≠ ⊥ := fun j _ ↦ by
    fin_cases j <;> exact EReal.coe_ne_bot _
  have hlsc : ∀ j : Fin 2, LowerSemicontinuous (f2 j) := fun j ↦ by
    fin_cases j
    · exact (continuous_coe_real_ereal.comp (VariationalAnalysis.contDiff_abs_rpow
        (by norm_num : (1 : ℝ) < 3 / 2)).continuous).lowerSemicontinuous
    · exact (continuous_coe_real_ereal.comp (continuous_id.pow 2)).lowerSemicontinuous
  have hcrit : ∀ j : Fin 2, (0 : E2 j →L[ℝ] ℝ) ∈ limitingSubdiff (f2 j) ((0 : PiLp 2 E2) j) := by
    intro j; fin_cases j
    · exact zero_mem_limitingSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (Filter.Eventually.of_forall fun x ↦
          EReal.coe_le_coe_iff.2 (by simp [Real.rpow_nonneg (abs_nonneg x)]))
    · exact zero_mem_limitingSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (Filter.Eventually.of_forall fun x ↦ EReal.coe_le_coe_iff.2 (by simp [sq_nonneg x]))
  have hmin2 : ∀ j : Fin 2, IsMinimalLojasiewiczExponentAt (f2 j) ((0 : PiLp 2 E2) j) (α2 j) := by
    intro j; fin_cases j
    · exact isMinimalLojasiewiczExponentAt_abs_three_halves
    · exact isMinimalLojasiewiczExponentAt_sq
  have hres := isMinimalLojasiewiczExponentAt_blockSeparableSum (by decide : 0 < 2)
    hbot hlsc hcrit hmin2
  have hsup : Finset.univ.sup'
      (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (by decide : 0 < 2))) α2 =
      (1 / 2 : ℝ) := by
    refine le_antisymm ((Finset.sup'_le_iff _ α2).2 fun j _ ↦ ?_)
      ((by simp [α2] : (1 / 2 : ℝ) = α2 1).trans_le (Finset.le_sup' α2 (Finset.mem_univ 1)))
    fin_cases j
    · simp [α2]; norm_num
    · simp [α2]
  rw [hsup] at hres
  have hiso0 : iso.toContinuousLinearEquiv 0 = 0 := map_zero _
  refine ⟨?_, fun q hq hkl ↦ hres.2 q hq ?_⟩
  · have h1 := (hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv
      iso.toContinuousLinearEquiv (x := (0 : WithLp 2 (ℝ × ℝ)))).2 (hiso0.symm ▸ hres.1)
    rwa [hcomp] at h1
  · rw [← hcomp] at hkl
    have h1 := (hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv
      iso.toContinuousLinearEquiv (x := (0 : WithLp 2 (ℝ × ℝ)))).1 hkl
    rwa [hiso0] at h1

/-! ### Noncritical Block-Separable Sum and Coupled Bifunction Examples -/

private noncomputable def subCoordsL : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  WithLp.fstL 2 ℝ ℝ ℝ - WithLp.sndL 2 ℝ ℝ ℝ

private lemma contDiff_sub_sq : ContDiff ℝ 1 (fun z : WithLp 2 (ℝ × ℝ) ↦ (z.fst - z.snd) ^ 2) :=
  (contDiff_id.pow 2).comp subCoordsL.contDiff

private lemma hasFDerivAt_sub_sq (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ (w.fst - w.snd) ^ 2)
      ((2 * (z.fst - z.snd)) • subCoordsL) z := by
  refine (((hasDerivAt_pow 2 (subCoordsL z)).hasFDerivAt).comp z
    subCoordsL.hasFDerivAt).congr_fderiv ?_
  ext v; simp [subCoordsL]; ring

/-- Noncritical block-separable cost $f(x, y) = x^2 + y$ on
$\mathrm{WithLp}\,2\,(\mathbb{R} \times \mathbb{R})$, whose gradient $(2x, 1)$ never vanishes. -/
noncomputable def example3Cost (z : WithLp 2 (ℝ × ℝ)) : EReal :=
  ((z.fst ^ 2 + z.snd : ℝ) : EReal)

/-- Definitional unfolding of `example3Cost`. -/
theorem example3Cost_def :
    example3Cost = fun z : WithLp 2 (ℝ × ℝ) ↦ ((z.fst ^ 2 + z.snd : ℝ) : EReal) := rfl

/-- Componentwise evaluation of `example3Cost`. -/
@[simp, grind =]
theorem example3Cost_apply (z : WithLp 2 (ℝ × ℝ)) :
    example3Cost z = ((z.fst ^ 2 + z.snd : ℝ) : EReal) := rfl

private lemma one_le_norm_of_mem_limitingSubdiff_example3Cost {z : WithLp 2 (ℝ × ℝ)}
    {ξ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} (hξ : ξ ∈ limitingSubdiff example3Cost z) : 1 ≤ ‖ξ‖ := by
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun w ↦ w.fst ^ 2 + w.snd
  have hg_cd : ContDiff ℝ 1 g :=
    ((contDiff_id.pow 2).comp (WithLp.fstL 2 ℝ ℝ ℝ).contDiff).add (WithLp.sndL 2 ℝ ℝ ℝ).contDiff
  have hg_fd : HasFDerivAt g
      ((2 * z.fst) • WithLp.fstL 2 ℝ ℝ ℝ + WithLp.sndL 2 ℝ ℝ ℝ) z := by
    have h1 := ((hasDerivAt_pow 2 ((WithLp.fstL 2 ℝ ℝ ℝ) z)).hasFDerivAt).comp z
      (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
    refine (h1.add (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    ext v; simp; ring
  rw [example3Cost_def, limitingSubdiff_coe_eq_singleton_of_contDiffAt hg_cd.contDiffAt,
    Set.mem_singleton_iff, hg_fd.fderiv] at hξ
  have hle := ξ.le_opNorm (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
  rw [show ξ (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) = 1 by simp [hξ], WithLp.norm_toLp_snd] at hle
  simpa using hle

/-- For every reference point $\bar z \in \mathrm{WithLp}\,2\,(\mathbb{R} \times \mathbb{R})$ and
every $q \in (0, 1)$, `example3Cost` ($f(x, y) = x^2 + y$) satisfies `HasSubdiffLojasiewiczAt` at
$\bar z$ with exponent $q$, showing that the separable $\max$-formula need not be minimal when a
block is noncritical. -/
theorem hasSubdiffLojasiewiczAt_example3Cost (zBar : WithLp 2 (ℝ × ℝ)) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 1) : HasSubdiffLojasiewiczAt example3Cost zBar q := by
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨hq, EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem, 1, zero_lt_one,
    1, zero_lt_one, fun z _ _ _ hzval ξ hξ ↦ ?_⟩
  have ht_pos : 0 < (example3Cost z).toReal - (example3Cost zBar).toReal := sub_pos.2 hzval.1
  calc (1 : ℝ) * ((example3Cost z).toReal - (example3Cost zBar).toReal) ^ q
      ≤ 1 * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one ht_pos.le (by linarith [hzval.2]) hq.1.le) zero_le_one
    _ = 1 := one_mul 1
    _ ≤ ‖ξ‖ := one_le_norm_of_mem_limitingSubdiff_example3Cost hξ

/-- Full $[0, 1)$ exponent PLK property of `example3Cost` (including $q = 0$) at every point
$\bar z \in \mathrm{WithLp}\,2\,(\mathbb{R} \times \mathbb{R})$. -/
theorem exists_satisfiesSubdiffKLOn_example3Cost_zero (zBar : WithLp 2 (ℝ × ℝ)) {q : ℝ}
    (hq : q ∈ Set.Ico 0 1) :
    example3Cost zBar ≠ ⊥ ∧ example3Cost zBar ≠ ⊤ ∧
      ∃ U ∈ 𝓝 zBar, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
        SatisfiesSubdiffKLOn example3Cost U (example3Cost zBar).toReal η
          (TauCeti.lojasiewiczProfile c q) := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem, 1, zero_lt_one,
    1, zero_lt_one, TauCeti.isDesingularizingOn_lojasiewiczProfile zero_lt_one zero_lt_one hq,
    fun z _ _ _ hzval ξ hξ ↦ ?_⟩
  set t : ℝ := (example3Cost z).toReal - (example3Cost zBar).toReal
  have ht_pos : 0 < t := sub_pos.2 hzval.1
  rw [TauCeti.deriv_lojasiewiczProfile hq.2 ht_pos, one_mul]
  have hge1 : 1 ≤ t ^ (-q) := by
    rw [Real.rpow_neg ht_pos.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos ht_pos q) |>.2
      (Real.rpow_le_one ht_pos.le (by linarith [hzval.2]) hq.1)
  nlinarith [one_le_norm_of_mem_limitingSubdiff_example3Cost hξ]

/-- Coupled non-separable bifunction $L(x, y) = |x|^{3/2} + |y|^{3/2} + (x - y)^2$ on
$\mathrm{WithLp}\,2\,(\mathbb{R} \times \mathbb{R})$ achieving lower PLK exponent $1/3 < 1/2$ at
$(0, 0)$. -/
noncomputable def example4Fun (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  |z.fst| ^ (3 / 2 : ℝ) + |z.snd| ^ (3 / 2 : ℝ) + (z.fst - z.snd) ^ 2

/-- Definitional unfolding of `example4Fun`. -/
theorem example4Fun_def :
    example4Fun = fun z : WithLp 2 (ℝ × ℝ) ↦
      |z.fst| ^ (3 / 2 : ℝ) + |z.snd| ^ (3 / 2 : ℝ) + (z.fst - z.snd) ^ 2 := rfl

/-- Componentwise evaluation of `example4Fun`. -/
@[simp, grind =]
theorem example4Fun_apply (z : WithLp 2 (ℝ × ℝ)) :
    example4Fun z = |z.fst| ^ (3 / 2 : ℝ) + |z.snd| ^ (3 / 2 : ℝ) + (z.fst - z.snd) ^ 2 := rfl

/-- Extended-real coercion of `example4Fun`. -/
noncomputable def example4Cost (z : WithLp 2 (ℝ × ℝ)) : EReal := (example4Fun z : EReal)

/-- Definitional unfolding of `example4Cost`. -/
theorem example4Cost_def : example4Cost = fun z : WithLp 2 (ℝ × ℝ) ↦ (example4Fun z : EReal) := rfl

/-- Componentwise evaluation of `example4Cost`. -/
@[simp, grind =]
theorem example4Cost_apply (z : WithLp 2 (ℝ × ℝ)) : example4Cost z = (example4Fun z : EReal) := rfl

/-- `example4Fun` is continuously differentiable ($C^1$) on
$\mathrm{WithLp}\,2\,(\mathbb{R} \times \mathbb{R})$. -/
theorem contDiff_example4Fun : ContDiff ℝ 1 example4Fun := by
  have hc32 := VariationalAnalysis.contDiff_abs_rpow (by norm_num : (1 : ℝ) < 3 / 2)
  exact ((hc32.comp (WithLp.fstL 2 ℝ ℝ ℝ).contDiff).add
    (hc32.comp (WithLp.sndL 2 ℝ ℝ ℝ).contDiff)).add contDiff_sub_sq

/-- Exact Fréchet derivative of `example4Fun` at every
$z = (x, y) \in \mathrm{WithLp}\,2\,(\mathbb{R} \times \mathbb{R})$. -/
theorem hasFDerivAt_example4Fun (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt example4Fun
      (innerSL ℝ (WithLp.toLp 2
        ((3 / 2 : ℝ) * Real.sign z.fst * |z.fst| ^ (1 / 2 : ℝ) + 2 * (z.fst - z.snd),
         (3 / 2 : ℝ) * Real.sign z.snd * |z.snd| ^ (1 / 2 : ℝ) - 2 * (z.fst - z.snd)))) z := by
  have h1 := (hasDerivAt_abs_three_halves ((WithLp.fstL 2 ℝ ℝ ℝ) z)).hasFDerivAt.comp z
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have h2 := (hasDerivAt_abs_three_halves ((WithLp.sndL 2 ℝ ℝ ℝ) z)).hasFDerivAt.comp z
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  refine ((h1.add h2).add (hasFDerivAt_sub_sq z)).congr_fderiv ?_
  ext v; simp [subCoordsL]; ring

private lemma sign_mul_rpow_half_sq (x : ℝ) :
    (Real.sign x * |x| ^ (1 / 2 : ℝ)) ^ 2 = |x| := by
  rw [← sq_abs, abs_sign_mul_rpow_half, rpow_half_sq]

private lemma monotone_sign_mul_rpow_half :
    Monotone (fun t : ℝ ↦ Real.sign t * |t| ^ (1 / 2 : ℝ)) := by
  intro x y hxy; dsimp only
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hx, Real.sign_of_neg hy, abs_of_neg hx, abs_of_neg hy]
      linarith [Real.rpow_le_rpow (by linarith) (by linarith : -y ≤ -x)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · rw [Real.sign_of_neg hx, Real.sign_zero, zero_mul]
      nlinarith [Real.rpow_nonneg (abs_nonneg x) (1 / 2 : ℝ)]
    · rw [Real.sign_of_neg hx, Real.sign_of_pos hy]
      nlinarith [Real.rpow_nonneg (abs_nonneg x) (1 / 2 : ℝ),
        Real.rpow_nonneg (abs_nonneg y) (1 / 2 : ℝ)]
  · rw [Real.sign_zero, zero_mul]
    rcases eq_or_lt_of_le hxy with rfl | hy
    · simp
    · rw [Real.sign_of_pos hy, one_mul]; exact Real.rpow_nonneg (abs_nonneg y) _
  · have hy : 0 < y := hx.trans_le hxy
    rw [Real.sign_of_pos hx, Real.sign_of_pos hy, one_mul, one_mul, abs_of_pos hx, abs_of_pos hy]
    exact Real.rpow_le_rpow hx.le hxy (by norm_num)

/-- Exact squared Euclidean norm of $\nabla L(x, y)$ for `example4Fun`:
$\|\nabla L(x, y)\|^2 = \frac{9}{4}(|x| + |y|) + 8(x - y)^2 +
6(x - y)(\mathrm{sign}(x)|x|^{1/2} - \mathrm{sign}(y)|y|^{1/2})$. -/
theorem norm_sq_fderiv_example4Fun (z : WithLp 2 (ℝ × ℝ)) :
    ‖fderiv ℝ example4Fun z‖ ^ 2 =
      (9 / 4 : ℝ) * (|z.fst| + |z.snd|) + 8 * (z.fst - z.snd) ^ 2 +
        6 * (z.fst - z.snd) *
          (Real.sign z.fst * |z.fst| ^ (1 / 2 : ℝ) -
            Real.sign z.snd * |z.snd| ^ (1 / 2 : ℝ)) := by
  rw [(hasFDerivAt_example4Fun z).fderiv, innerSL_apply_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  linear_combination (9 / 4 : ℝ) * sign_mul_rpow_half_sq z.fst +
    (9 / 4 : ℝ) * sign_mul_rpow_half_sq z.snd

/-- On `Metric.ball 0 (1 / 16)`, `example4Fun` satisfies the cubic gradient bound
$|x|^{3/2} + |y|^{3/2} + (x - y)^2 \le \|\nabla L(x, y)\|^3$. -/
theorem norm_cube_fderiv_example4Fun_ge {z : WithLp 2 (ℝ × ℝ)}
    (hz : z ∈ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (1 / 16)) :
    example4Fun z ≤ ‖fderiv ℝ example4Fun z‖ ^ 3 := by
  have hnorm_lt : ‖z‖ < 1 / 16 := by simpa using Metric.mem_ball.1 hz
  have hfst_lt : |z.fst| ≤ 1 / 16 := by
    simpa [Real.norm_eq_abs] using (WithLp.norm_fst_le _ z).trans hnorm_lt.le
  have hsnd_lt : |z.snd| ≤ 1 / 16 := by
    simpa [Real.norm_eq_abs] using (WithLp.norm_snd_le _ z).trans hnorm_lt.le
  let u : ℝ := |z.fst| ^ (1 / 2 : ℝ)
  let v : ℝ := |z.snd| ^ (1 / 2 : ℝ)
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (abs_nonneg _) _
  have hv_nn : 0 ≤ v := Real.rpow_nonneg (abs_nonneg _) _
  have hu2 : u ^ 2 = |z.fst| := rpow_half_sq z.fst
  have hv2 : v ^ 2 = |z.snd| := rpow_half_sq z.snd
  have hu3 : u ^ 3 = |z.fst| ^ (3 / 2 : ℝ) := rpow_half_cube z.fst
  have hv3 : v ^ 3 = |z.snd| ^ (3 / 2 : ℝ) := rpow_half_cube z.snd
  have hu_le : u ≤ 1 / 4 := by
    have h1 : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [hu2]; linarith
    exact (abs_le_of_sq_le_sq' h1 (by norm_num)).2
  have hv_le : v ≤ 1 / 4 := by
    have h1 : v ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [hv2]; linarith
    exact (abs_le_of_sq_le_sq' h1 (by norm_num)).2
  have hcross_nn : 0 ≤ (z.fst - z.snd) *
      (Real.sign z.fst * |z.fst| ^ (1 / 2 : ℝ) - Real.sign z.snd * |z.snd| ^ (1 / 2 : ℝ)) := by
    rcases le_total z.fst z.snd with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle)
        (sub_nonpos.2 (monotone_sign_mul_rpow_half hle))
    · exact mul_nonneg (sub_nonneg.2 hge) (sub_nonneg.2 (monotone_sign_mul_rpow_half hge))
  have hgrad_sq_ge : (9 / 4 : ℝ) * (u ^ 2 + v ^ 2) ≤ ‖fderiv ℝ example4Fun z‖ ^ 2 := by
    rw [norm_sq_fderiv_example4Fun, hu2, hv2]
    linarith [sq_nonneg (z.fst - z.snd), hcross_nn]
  have hdiff_sq_le : (z.fst - z.snd) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by
    have htri : |z.fst - z.snd| ≤ u ^ 2 + v ^ 2 := by rw [hu2, hv2]; exact abs_sub z.fst z.snd
    calc (z.fst - z.snd) ^ 2 = |z.fst - z.snd| ^ 2 := (sq_abs _).symm
      _ ≤ (u ^ 2 + v ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
      _ = 2 * (u ^ 4 + v ^ 4) - (u ^ 2 - v ^ 2) ^ 2 := by ring
      _ ≤ 2 * (u ^ 4 + v ^ 4) := sub_le_self _ (sq_nonneg _)
  have hu4_le : 2 * u ^ 4 ≤ (1 / 2 : ℝ) * u ^ 3 := by
    calc 2 * u ^ 4 = (2 * u) * u ^ 3 := by ring
      _ ≤ (1 / 2 : ℝ) * u ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu_nn 3)
  have hv4_le : 2 * v ^ 4 ≤ (1 / 2 : ℝ) * v ^ 3 := by
    calc 2 * v ^ 4 = (2 * v) * v ^ 3 := by ring
      _ ≤ (1 / 2 : ℝ) * v ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hv_nn 3)
  have hval_le : example4Fun z ≤ (3 / 2 : ℝ) * (u ^ 3 + v ^ 3) := by
    rw [example4Fun_apply, ← hu3, ← hv3]; linarith
  have hval_nn : 0 ≤ example4Fun z := by rw [example4Fun_apply]; positivity
  have hsq_final : (example4Fun z) ^ 2 ≤ (‖fderiv ℝ example4Fun z‖ ^ 3) ^ 2 := by
    calc (example4Fun z) ^ 2
        ≤ ((3 / 2 : ℝ) * (u ^ 3 + v ^ 3)) ^ 2 := pow_le_pow_left₀ hval_nn hval_le 2
      _ = (9 / 2 : ℝ) * (u ^ 6 + v ^ 6) - (9 / 4 : ℝ) * (u ^ 3 - v ^ 3) ^ 2 := by ring
      _ ≤ (9 / 2 : ℝ) * (u ^ 6 + v ^ 6) := sub_le_self _ (by positivity)
      _ ≤ (9 / 2 : ℝ) * (u ^ 6 + v ^ 6) +
            ((441 / 64 : ℝ) * (u ^ 6 + v ^ 6) +
              (2187 / 64 : ℝ) * (u ^ 4 * v ^ 2 + u ^ 2 * v ^ 4)) :=
          le_add_of_nonneg_right (by positivity)
      _ = ((9 / 4 : ℝ) * (u ^ 2 + v ^ 2)) ^ 3 := by ring
      _ ≤ (‖fderiv ℝ example4Fun z‖ ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hgrad_sq_ge 3
      _ = (‖fderiv ℝ example4Fun z‖ ^ 3) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq_final (pow_nonneg (norm_nonneg _) 3)).2

/-- `example4Cost` ($L(x, y) = |x|^{3/2} + |y|^{3/2} + (x - y)^2$) satisfies
`HasSubdiffLojasiewiczAt` at $(0, 0)$ with lower exponent $1/3 < 1/2$. -/
theorem hasSubdiffLojasiewiczAt_example4Cost :
    HasSubdiffLojasiewiczAt example4Cost 0 (1 / 3) := by
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
    Metric.ball 0 (1 / 16), Metric.ball_mem_nhds 0 (by norm_num), 1, zero_lt_one,
    1, zero_lt_one, fun z hz _ _ hzval ξ hξ ↦ ?_⟩
  rw [example4Cost_def,
    limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiff_example4Fun.contDiffAt,
    Set.mem_singleton_iff] at hξ
  have hz0 : (example4Cost 0).toReal = 0 := by simp [example4Cost, example4Fun]
  rw [hξ, hz0, sub_zero, one_mul, example4Cost_apply, EReal.toReal_coe]
  have hval_nn : 0 ≤ example4Fun z := by
    have hpos := hzval.1; rw [hz0, example4Cost_apply, EReal.toReal_coe] at hpos; exact hpos.le
  have hpow := Real.rpow_le_rpow hval_nn (norm_cube_fderiv_example4Fun_ge hz)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul (norm_nonneg _),
    show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow

/-! ### Nonsmooth Coupled Bifunction vs. Proximally Perturbed Structure -/

/-- Nonsmooth coupled bifunction $L(x, y) = |x| + |y| + (x - y)^2$ on
$\mathrm{WithLp}\,2\,(\mathbb{R} \times \mathbb{R})$. -/
noncomputable def example5Fun (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  |z.fst| + |z.snd| + (z.fst - z.snd) ^ 2

/-- Definitional unfolding of `example5Fun`. -/
theorem example5Fun_def :
    example5Fun = fun z : WithLp 2 (ℝ × ℝ) ↦ |z.fst| + |z.snd| + (z.fst - z.snd) ^ 2 := rfl

/-- Componentwise evaluation of `example5Fun`. -/
@[simp, grind =]
theorem example5Fun_apply (z : WithLp 2 (ℝ × ℝ)) :
    example5Fun z = |z.fst| + |z.snd| + (z.fst - z.snd) ^ 2 := rfl

/-- Extended-real coercion of `example5Fun`. -/
noncomputable def example5Cost (z : WithLp 2 (ℝ × ℝ)) : EReal := (example5Fun z : EReal)

/-- Definitional unfolding of `example5Cost`. -/
theorem example5Cost_def : example5Cost = fun z : WithLp 2 (ℝ × ℝ) ↦ (example5Fun z : EReal) := rfl

/-- Componentwise evaluation of `example5Cost`. -/
@[simp, grind =]
theorem example5Cost_apply (z : WithLp 2 (ℝ × ℝ)) : example5Cost z = (example5Fun z : EReal) := rfl

/-- The origin $(0, 0)$ is a global minimizer of `example5Fun`. -/
theorem isMinOn_example5Fun_zero : IsMinOn example5Fun Set.univ 0 :=
  isMinOn_univ_iff.2 fun z ↦ by
    simp only [example5Fun_apply, WithLp.zero_fst, WithLp.zero_snd, abs_zero, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]; positivity

/-- The origin $(0, 0)$ is a Mordukhovich critical point of `example5Cost`. -/
theorem zero_mem_limitingSubdiff_example5Cost :
    (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) ∈ limitingSubdiff example5Cost 0 :=
  zero_mem_limitingSubdiff_of_isMinOn (EReal.coe_ne_bot _) (EReal.coe_ne_top _) Filter.univ_mem
    (isMinOn_univ_iff.2 fun z ↦ EReal.coe_le_coe_iff.2 (isMinOn_example5Fun_zero (Set.mem_univ z)))

private lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ |t|) (Real.sign x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Real.sign_of_neg hlt]
    exact (hasDerivAt_neg x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ abs_of_neg ht)
  · rw [Real.sign_of_pos hgt]
    exact (hasDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ abs_of_pos ht)

private lemma contDiffAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (fun t : ℝ ↦ |t|) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact contDiff_id.neg.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ abs_of_neg ht)
  · exact contDiff_id.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ abs_of_pos ht)

/-- At every point $z = (x, y)$ away from both coordinate axes ($x \ne 0$, $y \ne 0$),
`example5Fun` has Fréchet derivative $(\mathrm{sign}(x) + 2(x - y), \mathrm{sign}(y) - 2(x - y))$.
-/
theorem hasFDerivAt_example5Fun_of_ne_zero {z : WithLp 2 (ℝ × ℝ)}
    (hx : z.fst ≠ 0) (hy : z.snd ≠ 0) :
    HasFDerivAt example5Fun
      (innerSL ℝ (WithLp.toLp 2
        (Real.sign z.fst + 2 * (z.fst - z.snd),
         Real.sign z.snd - 2 * (z.fst - z.snd)))) z := by
  have h1 := (hasDerivAt_abs_of_ne_zero (by simpa using hx)).hasFDerivAt.comp z
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have h2 := (hasDerivAt_abs_of_ne_zero (by simpa using hy)).hasFDerivAt.comp z
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  refine ((h1.add h2).add (hasFDerivAt_sub_sq z)).congr_fderiv ?_
  ext v; simp [subCoordsL]; ring

/-- Exact squared Euclidean norm of $\nabla L(x, y)$ for `example5Fun` when $x \ne 0$ and
$y \ne 0$:
$\|\nabla L(x, y)\|^2 = 2 + 8(x - y)^2 + 4(x - y)(\mathrm{sign}(x) - \mathrm{sign}(y))$. -/
theorem norm_sq_fderiv_example5Fun {z : WithLp 2 (ℝ × ℝ)}
    (hx : z.fst ≠ 0) (hy : z.snd ≠ 0) :
    ‖fderiv ℝ example5Fun z‖ ^ 2 =
      2 + 8 * (z.fst - z.snd) ^ 2 +
        4 * (z.fst - z.snd) * (Real.sign z.fst - Real.sign z.snd) := by
  rw [(hasFDerivAt_example5Fun_of_ne_zero hx hy).fderiv, innerSL_apply_norm,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  have hsx : Real.sign z.fst ^ 2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero z.fst hx with h | h <;> rw [h] <;> norm_num
  have hsy : Real.sign z.snd ^ 2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero z.snd hy with h | h <;> rw [h] <;> norm_num
  linear_combination hsx + hsy

private lemma half_le_norm_of_mem_limitingSubdiff_example5Cost_of_snd_ne_zero
    {z : WithLp 2 (ℝ × ℝ)} (hz : z ∈ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (1 / 16))
    (hy : z.snd ≠ 0) {ξ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff example5Cost z) : (1 / 2 : ℝ) ≤ ‖ξ‖ := by
  let φAbs : ℝ → EReal := fun t ↦ ((|t| : ℝ) : EReal)
  let q : WithLp 2 (ℝ × ℝ) → ℝ := fun w ↦ |w.snd| + (w.fst - w.snd) ^ 2
  have hcost_eq : example5Cost = fun w : WithLp 2 (ℝ × ℝ) ↦ φAbs w.fst + (q w : EReal) := by
    ext w; simp only [example5Cost_apply, example5Fun_apply, φAbs, q, ← EReal.coe_add]; congr 1
    ring
  have hq_cd : ContDiffAt ℝ 1 q z :=
    ((contDiffAt_abs_of_ne_zero (by simpa using hy)).comp z
      (WithLp.sndL 2 ℝ ℝ ℝ).contDiff.contDiffAt).add contDiff_sub_sq.contDiffAt
  have hq_fd : HasFDerivAt q
      ((2 * (z.fst - z.snd)) • WithLp.fstL 2 ℝ ℝ ℝ +
        (Real.sign z.snd - 2 * (z.fst - z.snd)) • WithLp.sndL 2 ℝ ℝ ℝ) z := by
    have h1 := (hasDerivAt_abs_of_ne_zero (by simpa using hy)).hasFDerivAt.comp z
      (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
    refine (h1.add (hasFDerivAt_sub_sq z)).congr_fderiv ?_
    ext v; simp [subCoordsL]; ring
  rw [hcost_eq, mem_limitingSubdiff_withLp_fst_add_coe_iff (φ := φAbs) hq_cd] at hξ
  have hinr := DFunLike.congr_fun hξ.2 (1 : ℝ)
  rw [hq_fd.fderiv] at hinr
  have heval : ξ (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) = Real.sign z.snd - 2 * (z.fst - z.snd) := by
    simpa using hinr
  have hle_op : |ξ (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))| ≤ ‖ξ‖ := by
    have h1 := ξ.le_opNorm (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
    rwa [WithLp.norm_toLp_snd, norm_one, mul_one, Real.norm_eq_abs] at h1
  have hnorm_lt : ‖z‖ < 1 / 16 := by simpa using Metric.mem_ball.1 hz
  have hdiff_lt : |2 * (z.fst - z.snd)| ≤ 1 / 4 := by
    have hfst : |z.fst| ≤ 1 / 16 := by
      simpa [Real.norm_eq_abs] using (WithLp.norm_fst_le _ z).trans hnorm_lt.le
    have hsnd : |z.snd| ≤ 1 / 16 := by
      simpa [Real.norm_eq_abs] using (WithLp.norm_snd_le _ z).trans hnorm_lt.le
    rw [abs_mul, abs_of_pos zero_lt_two]; linarith [abs_sub z.fst z.snd]
  have hsign_abs : |Real.sign z.snd| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero z.snd hy with h | h <;> simp [h]
  rw [heval] at hle_op
  linarith [abs_sub_abs_le_abs_sub (Real.sign z.snd) (2 * (z.fst - z.snd))]

/-- Uniform positive subgradient lower bound across the entire punctured ball around $(0, 0)$
(including both coordinate axes): for every $z \in B(0, 1/16) \setminus \{0\}$ and every
$\xi \in \partial L(z)$ of `example5Cost`, $1/2 \le \|\xi\|$. -/
theorem half_le_norm_of_mem_limitingSubdiff_example5Cost {z : WithLp 2 (ℝ × ℝ)}
    (hz : z ∈ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (1 / 16)) (hz0 : z ≠ 0)
    {ξ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ} (hξ : ξ ∈ limitingSubdiff example5Cost z) :
    (1 / 2 : ℝ) ≤ ‖ξ‖ := by
  by_cases hy : z.snd ≠ 0
  · exact half_le_norm_of_mem_limitingSubdiff_example5Cost_of_snd_ne_zero hz hy hξ
  · push Not at hy
    have hx : z.fst ≠ 0 := fun hx ↦ hz0 (WithLp.ofLp_injective 2 (Prod.ext hx hy))
    let swapIso := LinearIsometryEquiv.withLpProdComm 2 ℝ ℝ ℝ
    let swap : WithLp 2 (ℝ × ℝ) ≃L[ℝ] WithLp 2 (ℝ × ℝ) := swapIso.toContinuousLinearEquiv
    have hcost_swap : example5Cost ∘ swap = example5Cost := by
      ext w; simp only [Function.comp_apply, example5Cost_apply, example5Fun_apply]
      change (((w.snd |> abs) + |w.fst| + (w.snd - w.fst) ^ 2 : ℝ) : EReal) = _
      congr 1; ring
    have hξ_swap : ξ.comp (swap : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)) ∈
        limitingSubdiff example5Cost (swap z) := by
      refine (mem_limitingSubdiff_comp_continuousLinearEquiv swap).1 ?_
      rwa [hcost_swap, show (ξ.comp (swap : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ))).comp
        (swap : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)) = ξ by ext v; rfl]
    have hsz_ball : swap z ∈ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (1 / 16) := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢; simpa [swap] using hz
    refine (half_le_norm_of_mem_limitingSubdiff_example5Cost_of_snd_ne_zero hsz_ball hx
      hξ_swap).trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun v ↦ ?_)
    exact (ξ.le_opNorm (swapIso v)).trans_eq (by rw [swapIso.norm_map])

/-- Exact formalization of the displayed gradient bound for `example5Fun` near the origin: for
every $q \in [0, 1)$, on $U = B(0, 1/16)$ away from the coordinate axes,
$\|\nabla L(x, y)\| \ge 1 \ge (|x| + |y| + (x - y)^2)^q$. -/
theorem example5_displayed_bound {q : ℝ} (hq : q ∈ Set.Ico 0 1)
    {z : WithLp 2 (ℝ × ℝ)} (hz : z ∈ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (1 / 16))
    (hx : z.fst ≠ 0) (hy : z.snd ≠ 0) :
    (example5Fun z) ^ q ≤ 1 ∧ 1 ≤ ‖fderiv ℝ example5Fun z‖ := by
  have hnorm_lt : ‖z‖ < 1 / 16 := by simpa using Metric.mem_ball.1 hz
  have hfst : |z.fst| ≤ 1 / 16 := by
    simpa [Real.norm_eq_abs] using (WithLp.norm_fst_le _ z).trans hnorm_lt.le
  have hsnd : |z.snd| ≤ 1 / 16 := by
    simpa [Real.norm_eq_abs] using (WithLp.norm_snd_le _ z).trans hnorm_lt.le
  have hdiff : |z.fst - z.snd| ≤ 1 / 8 := by linarith [abs_sub z.fst z.snd]
  refine ⟨Real.rpow_le_one (by rw [example5Fun_apply]; positivity) ?_ hq.1, ?_⟩
  · have hsq : (z.fst - z.snd) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [example5Fun_apply]; linarith
  · have hsq_ge1 : 1 ≤ ‖fderiv ℝ example5Fun z‖ ^ 2 := by
      rw [norm_sq_fderiv_example5Fun hx hy]
      have hs1 : |Real.sign z.fst| ≤ 1 := by
        rcases Real.sign_apply_eq z.fst with h | h | h <;> simp [h]
      have hs2 : |Real.sign z.snd| ≤ 1 := by
        rcases Real.sign_apply_eq z.snd with h | h | h <;> simp [h]
      have hsign_diff : |Real.sign z.fst - Real.sign z.snd| ≤ 2 := by
        linarith [abs_sub (Real.sign z.fst) (Real.sign z.snd)]
      have hprod : |4 * (z.fst - z.snd) * (Real.sign z.fst - Real.sign z.snd)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        nlinarith [abs_nonneg (z.fst - z.snd)]
      linarith [(abs_le.1 hprod).1, sq_nonneg (z.fst - z.snd)]
    nlinarith [norm_nonneg (fderiv ℝ example5Fun z)]

/-- `example5Cost` ($L(x, y) = |x| + |y| + (x - y)^2$) **satisfies** `HasSubdiffLojasiewiczAt` at
$(0, 0)$ for **every** exponent $q \in (0, 1)$. -/
theorem hasSubdiffLojasiewiczAt_example5Cost {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    HasSubdiffLojasiewiczAt example5Cost 0 q := by
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨hq, EReal.coe_ne_bot _, EReal.coe_ne_top _,
    Metric.ball 0 (1 / 16), Metric.ball_mem_nhds 0 (by norm_num), 1, zero_lt_one,
    1 / 2, by norm_num, fun z hz _ _ hzval ξ hξ ↦ ?_⟩
  have hz_ne0 : z ≠ 0 := fun h ↦ by subst h; linarith [hzval.1]
  have ht_pos : 0 < (example5Cost z).toReal - (example5Cost 0).toReal := sub_pos.2 hzval.1
  calc (1 / 2 : ℝ) * ((example5Cost z).toReal - (example5Cost 0).toReal) ^ q
      ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one ht_pos.le (by linarith [hzval.2]) hq.1.le) (by norm_num)
    _ = 1 / 2 := mul_one _
    _ ≤ ‖ξ‖ := half_le_norm_of_mem_limitingSubdiff_example5Cost hz hz_ne0 hξ

/-- Full $[0, 1)$ exponent PLK property of `example5Cost` at $(0, 0)$ (including $q = 0$). -/
theorem exists_satisfiesSubdiffKLOn_example5Cost_zero {q : ℝ} (hq : q ∈ Set.Ico 0 1) :
    example5Cost 0 ≠ ⊥ ∧ example5Cost 0 ≠ ⊤ ∧
      ∃ U ∈ 𝓝 (0 : WithLp 2 (ℝ × ℝ)), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
        SatisfiesSubdiffKLOn example5Cost U (example5Cost 0).toReal η
          (TauCeti.lojasiewiczProfile c q) := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
    Metric.ball 0 (1 / 16), Metric.ball_mem_nhds 0 (by norm_num), 1, zero_lt_one,
    2, zero_lt_two, TauCeti.isDesingularizingOn_lojasiewiczProfile zero_lt_one zero_lt_two hq,
    fun z hz _ _ hzval ξ hξ ↦ ?_⟩
  have hz_ne0 : z ≠ 0 := fun h ↦ by subst h; linarith [hzval.1]
  set t : ℝ := (example5Cost z).toReal - (example5Cost 0).toReal
  have ht_pos : 0 < t := sub_pos.2 hzval.1
  rw [TauCeti.deriv_lojasiewiczProfile hq.2 ht_pos]
  have hge1 : 1 ≤ t ^ (-q) := by
    rw [Real.rpow_neg ht_pos.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos ht_pos q) |>.2
      (Real.rpow_le_one ht_pos.le (by linarith [hzval.2]) hq.1)
  nlinarith [half_le_norm_of_mem_limitingSubdiff_example5Cost hz hz_ne0 hξ]

/-- Sharpness contrast for the genuine proximally perturbed potential
$F(x, y) = |x| + (x - y)^2 = \mathrm{proxPerturbedCost}\,(x \mapsto |x|)\,2\,(x, y)$: although
$x \mapsto |x|$ satisfies the exponent PLK property at $0$ for every $q \in [0, 1)$,
`proxPerturbedCost (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 2` **violates** `HasSubdiffLojasiewiczAt`
at $(0, 0)$ for every lower exponent $q \in (0, 1/2)$. -/
theorem not_hasSubdiffLojasiewiczAt_proxPerturbedCost_abs_lt_half {q : ℝ}
    (hq : q ∈ Set.Ioo 0 (1 / 2)) :
    ¬ HasSubdiffLojasiewiczAt
        (proxPerturbedCost (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 2) 0 q := by
  let φAbs : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  refine not_hasSubdiffLojasiewiczAt_of_ray (s := 1)
    (γ := fun t : ℝ ↦ WithLp.toLp 2 ((0 : ℝ), t))
    zero_lt_two zero_lt_one zero_lt_two hq.1 (by linarith [hq.2])
    (fun t ht ↦ by rw [dist_zero_right, WithLp.norm_toLp_snd, Real.norm_eq_abs, abs_of_pos ht.1])
    (fun t _ ↦ ?_) (fun t _ ↦ ?_) (fun t ht ↦ ?_)
  · rw [proxPerturbedCost_apply, WithLp.toLp_fst, WithLp.toLp_snd, abs_zero, EReal.coe_zero,
      zero_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · rw [proxPerturbedCost_apply, proxPerturbedCost_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.zero_fst, WithLp.zero_snd, abs_zero, EReal.coe_zero, zero_add, zero_add, sub_self,
      norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, EReal.toReal_zero, sub_zero,
      EReal.toReal_coe, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs, Real.rpow_two]
    exact ⟨by linarith, by linarith⟩
  · let ξ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := (2 * t) • WithLp.sndL 2 ℝ ℝ ℝ
    refine ⟨ξ, ?_, ?_⟩
    · have hfun : proxPerturbedCost φAbs 2 =
          fun z : WithLp 2 (ℝ × ℝ) ↦ φAbs z.fst + (((z.fst - z.snd) ^ 2 : ℝ) : EReal) := by
        ext z; simp [proxPerturbedCost_apply]
      rw [hfun, mem_limitingSubdiff_withLp_fst_add_coe_iff (φ := φAbs) contDiff_sub_sq.contDiffAt,
        (hasFDerivAt_sub_sq (WithLp.toLp 2 ((0 : ℝ), t))).fderiv]
      refine ⟨?_, ContinuousLinearMap.ext fun u ↦ by simp [ξ, subCoordsL]⟩
      rw [show (ξ - (2 * ((WithLp.toLp 2 ((0 : ℝ), t)).fst -
            (WithLp.toLp 2 ((0 : ℝ), t)).snd)) • subCoordsL).comp
            (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
              ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) =
            (2 * t) • ContinuousLinearMap.id ℝ ℝ from
          ContinuousLinearMap.ext fun u ↦ by simp [ξ, subCoordsL]]
      refine frechetSubdiff_subset_limitingSubdiff _ _
        ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
          fun ε hε ↦ Filter.Eventually.of_forall fun u ↦ EReal.coe_le_coe_iff.2 ?_⟩
      simp only [φAbs, WithLp.toLp_fst, abs_zero, EReal.coe_zero, EReal.toReal_zero, sub_zero,
        zero_add, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self u) (by linarith [ht.1] : 0 ≤ 2 * t)
      have h2 := mul_le_mul_of_nonneg_right (by linarith [ht.2] : 2 * t ≤ 1) (abs_nonneg u)
      nlinarith [abs_nonneg u]
    · rw [Real.rpow_one]
      exact ContinuousLinearMap.opNorm_le_bound _ (by linarith [ht.1]) fun v ↦ by
        calc ‖ξ v‖ = |2 * t * v.snd| := by simp [ξ, smul_eq_mul]
          _ = 2 * t * |v.snd| := by rw [abs_mul, abs_of_pos (by linarith [ht.1])]
          _ ≤ 2 * t * ‖v‖ := mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using WithLp.norm_snd_le _ v) (by linarith [ht.1])

end Papers.arxiv_2601_22850
