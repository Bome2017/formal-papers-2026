module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Wang, Ze-Hua Zhou, "Convex-cyclic and
   super convex-cyclic weighted shifts", arXiv:2610.26978, https://arxiv.org/abs/2610.26978.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26978.WeightedShiftDefs

/-!
# Convex-Cyclic and Super Convex-Cyclic Bilateral Weighted Backward Shifts

This module formalizes Section 3 of Cui Wang and Ze-Hua Zhou,
*Convex-cyclic and super convex-cyclic weighted shifts* (`arXiv:2610.26978`), on bilateral
weighted backward shifts $B$ on $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$):

1. Algebraic bridge identities relating the $(n+1)$-term weight products $\prod_{s=0}^n w_{j-s}$
   and $\prod_{s=0}^n w_{j+s}$ of Section 3 to the $n$-term products occurring in $B^n(e_j)$ and
   $S^n(e_j)$, together with the guarded `Filter.liminf` characterization for eventually
   nonnegative real sequences.
2. **Theorem 3.1**: sufficient condition for a bilateral weighted backward shift on
   $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$) with positive weights to satisfy the
   Convex-Cyclicity Criterion and be convex-cyclic, in both the `∃ᶠ n in atTop` formulation and
   the `Filter.liminf` formulation.
3. **Theorem 3.2 (sharp repair and counterexample to the unrepaired $1/n$ factor)**:
   - Sharp repair of Theorem 3.2 showing that $B$ satisfies the Super Convex-Cyclicity Criterion
     and is super convex-cyclic when the cancelled product condition holds.
   - Genuine-carrier counterexample on $\ell^1(\mathbb{Z}, \mathbb{K})$ with constant positive
     weights $w_n = 2$ showing that $w$ satisfies the literal unrepaired Theorem 3.2 condition
     containing the extra $1/n$ factor while the resulting bilateral weighted backward shift $B$
     is not super convex-cyclic (`¬ IsSuperConvexCyclic B`).
4. Concrete bilateral weight sequence $w_m = 2^{-1}$ for $m \le 0$ and $w_m = 2$ for $m > 0$
   jointly inhabiting all hypotheses of Theorem 3.1 and Theorem 3.2 on
   $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$).

## Main declarations

* `Papers.arxiv_2610_26978.prod_range_succ_sub_eq_mul_prod_range`,
  `Papers.arxiv_2610_26978.prod_range_sub_eq_inv_mul_prod_range_succ`,
  `Papers.arxiv_2610_26978.prod_range_succ_add_eq_mul_prod_range`, and
  `Papers.arxiv_2610_26978.inv_prod_range_add_one_eq_mul_inv_prod_range_succ`:
  algebraic bridge identities connecting $(n+1)$-term and $n$-term weight products.
* `Papers.arxiv_2610_26978.liminf_eq_zero_and_isCoboundedUnder_iff_frequently_lt`:
  for an eventually nonnegative sequence $f : \mathbb{N} \to \mathbb{R}$,
  $\liminf_{n \to \infty} f(n) = 0$ (with coboundedness) is equivalent to
  $\forall \varepsilon > 0,\ \exists^\infty n,\ f(n) < \varepsilon$.
* `Papers.arxiv_2610_26978.convexCyclicityCriterion_bilateralWeightedBackwardShift` and
  `Papers.arxiv_2610_26978.isConvexCyclic_bilateralWeightedBackwardShift`: Theorem 3.1.
* `Papers.arxiv_2610_26978.superConvexCyclicityCriterion_bilateralWeightedBackwardShift` and
  `Papers.arxiv_2610_26978.isSuperConvexCyclic_bilateralWeightedBackwardShift`: repaired
  Theorem 3.2.
* `Papers.arxiv_2610_26978.unrepaired_thm32_condition_constTwoWeight`,
  `Papers.arxiv_2610_26978.unrepaired_thm43_thm46_condition_constTwoWeight`, and
  `Papers.arxiv_2610_26978.not_isSuperConvexCyclic_bilateralWeightedBackwardShift_constTwo`:
  counterexample on $\ell^1(\mathbb{Z}, \mathbb{K})$ to the literal unrepaired Theorem 3.2.
* `Papers.arxiv_2610_26978.isConvexCyclic_bilateralWeightedBackwardShift_exampleWeight` and
  `Papers.arxiv_2610_26978.isSuperConvexCyclic_bilateralWeightedBackwardShift_exampleWeight`:
  joint non-vacuity witnesses for Theorem 3.1 and Theorem 3.2.

## Source correspondence

* `superconvex-cyclic_WZ_.tex`, lines 206–245 (Theorem 3.1 and its
  proof).
* `superconvex-cyclic_WZ_.tex`, lines 247–272 (Theorem 3.2 and its
  proof).

## Formalization Notes

* In Theorem 3.2 (`superconvex-cyclic_WZ_.tex`, lines 250, 254, 260–262), the displayed condition
  (3.5) includes an extra factor $\frac{1}{n}$ in
  $\frac{1}{n}(\prod_{s=0}^n w_{h-s})(\prod_{s=0}^n w_{j+s})^{-1}$ because line 261 writes
  $\|\frac{1}{n_k} P_k(B)(1 - B)(e_h)\| \|S_k(e_j)\|$ even though the Cesàro convex polynomial
  $P_k(x) = \frac{1}{n_k}(1 + \dots + x^{n_k-1})$ already contains the $\frac{1}{n_k}$ factor.
  When multiplying $\|P_k(B)(1 - B)(e_h)\|$ by $\|S_k(e_j)\|$, the factors $\frac{1}{n_k}$ and
  $n_k$ cancel. We prove both the sharp repaired Theorem 3.2 without the extra $\frac{1}{n}$
  factor and a counterexample on $\ell^1(\mathbb{Z}, \mathbb{K})$ with constant weight $w_m = 2$
  refuting the literal unrepaired statement.
-/

public section

namespace Papers.arxiv_2610_26978

open Filter Topology Dynamics SequenceSpace ContinuousLinearMap
open scoped ENNReal Polynomial

section WeightProductBridgesAndLiminf

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Reindexing identity splitting off the $s = 0$ factor of $\prod_{s=0}^n w_{j-s}$:
$$\prod_{s=0}^n w_{j-s} = w_j \prod_{s=0}^{n-1} w_{j-1-s}.$$ -/
theorem prod_range_succ_sub_eq_mul_prod_range (w : ℤ → ℝ) (j : ℤ) (n : ℕ) :
    (∏ s ∈ Finset.range (n + 1), w (j - (s : ℤ))) =
      w j * ∏ s ∈ Finset.range n, w (j - 1 - (s : ℤ)) := by
  rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
  refine congrArg (w j * ·) (Finset.prod_congr rfl fun s _ ↦ ?_)
  push_cast
  ring_nf

/-- Bridge identity expressing $\prod_{s=0}^{n-1} w_{j-s}$ in terms of
$\prod_{s=0}^n w_{j+1-s}$ when $w_{j+1} \neq 0$:
$$\prod_{s=0}^{n-1} w_{j-s} = w_{j+1}^{-1} \prod_{s=0}^n w_{j+1-s}.$$ -/
theorem prod_range_sub_eq_inv_mul_prod_range_succ (w : ℤ → ℝ) {j : ℤ}
    (hw : w (j + 1) ≠ 0) (n : ℕ) :
    (∏ s ∈ Finset.range n, w (j - (s : ℤ))) =
      (w (j + 1))⁻¹ * ∏ s ∈ Finset.range (n + 1), w (j + 1 - (s : ℤ)) := by
  rw [prod_range_succ_sub_eq_mul_prod_range w (j + 1) n, add_sub_cancel_right,
    inv_mul_cancel_left₀ hw]

/-- Reindexing identity splitting off the $s = 0$ factor of $\prod_{s=0}^n w_{j+s}$:
$$\prod_{s=0}^n w_{j+s} = w_j \prod_{s=0}^{n-1} w_{j+s+1}.$$ -/
theorem prod_range_succ_add_eq_mul_prod_range (w : ℤ → ℝ) (j : ℤ) (n : ℕ) :
    (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ))) =
      w j * ∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1) := by
  rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  refine congrArg (w j * ·) (Finset.prod_congr rfl fun s _ ↦ ?_)
  push_cast
  ring_nf

/-- Bridge identity expressing $\left(\prod_{s=0}^{n-1} w_{j+s+1}\right)^{-1}$ in terms of
$\left(\prod_{s=0}^n w_{j+s}\right)^{-1}$ when $w_j \neq 0$:
$$\left(\prod_{s=0}^{n-1} w_{j+s+1}\right)^{-1}
  = w_j \left(\prod_{s=0}^n w_{j+s}\right)^{-1}.$$ -/
theorem inv_prod_range_add_one_eq_mul_inv_prod_range_succ (w : ℤ → ℝ) {j : ℤ}
    (hw : w j ≠ 0) (n : ℕ) :
    (∏ s ∈ Finset.range n, w (j + (s : ℤ) + 1))⁻¹ =
      w j * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹ := by
  rw [prod_range_succ_add_eq_mul_prod_range w j n, mul_inv, mul_inv_cancel_left₀ hw]

private lemma norm_ofReal_weight_of_pos {w : ℤ → ℝ} (hw_pos : ∀ m : ℤ, 0 < w m) (m : ℤ) :
    ‖(w m : 𝕜)‖ = w m := by
  rw [RCLike.norm_ofReal, abs_of_pos (hw_pos m)]

/-- Guarded `Filter.liminf` characterization of $\liminf_{n \to \infty} f(n) = 0$ for an
eventually nonnegative real sequence $f : \mathbb{N} \to \mathbb{R}$:
$$\left(\liminf_{n \to \infty} f(n) = 0 \;\wedge\;
  \mathrm{IsCoboundedUnder}\ (\cdot \ge \cdot)\ \mathrm{atTop}\ f\right)
  \Longleftrightarrow
  \forall \varepsilon > 0,\ \exists^\infty n \in \mathrm{atTop},\ f(n) < \varepsilon.$$ -/
theorem liminf_eq_zero_and_isCoboundedUnder_iff_frequently_lt {f : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) :
    (Filter.liminf f atTop = 0 ∧ Filter.IsCoboundedUnder (· ≥ ·) atTop f) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, f n < ε := by
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop f := ⟨0, hf⟩
  constructor
  · rintro ⟨hlim, hcob⟩ ε hε
    refine Filter.frequently_lt_of_liminf_lt hcob ?_
    linarith
  · intro hfreq
    have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop f :=
      Filter.IsCoboundedUnder.of_frequently_le ((hfreq 1 one_pos).mono fun n hn ↦ hn.le)
    refine ⟨?_, hcob⟩
    refine le_antisymm ?_ (Filter.le_liminf_of_le hcob hf)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le ((hfreq ε hε).mono fun n hn ↦ hn.le) hbdd

end WeightProductBridgesAndLiminf

section Theorem31ConvexCyclicity

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma eventually_mem_Icc_succ_nat (j : ℤ) :
    ∀ᶠ k : ℕ in atTop, j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) :=
  (eventually_ge_atTop j.natAbs).mono fun _ hk ↦ Finset.mem_Icc.mpr (by omega)

private lemma eventually_add_one_mem_Icc_succ_nat (j : ℤ) :
    ∀ᶠ k : ℕ in atTop, j + 1 ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) :=
  (eventually_ge_atTop j.natAbs).mono fun _ hk ↦ Finset.mem_Icc.mpr (by omega)

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

/-- **Theorem 3.1 (Convex-Cyclicity Criterion for bilateral weighted backward shifts)**: for
$1 \le p < \infty$ and a bilateral weighted backward shift
$B = \mathrm{bilateralWeightedBackwardShift}\ p\ w\ hbdd$ on $\ell^p(\mathbb{Z}, \mathbb{K})$ with
positive real weights $w_m > 0$, if for every $q \in \mathbb{N}$ and $\varepsilon > 0$ there exist
arbitrarily large $n \in \mathbb{N}$ such that for all $j \in [-q, q]$,
$$\max\left\{\frac{1}{n} \prod_{s=0}^n w_{j-s},\;
  n \left(\prod_{s=0}^n w_{j+s}\right)^{-1}\right\} < \varepsilon,$$
then $B$ satisfies `ConvexCyclicityCriterion B`. -/
theorem convexCyclicityCriterion_bilateralWeightedBackwardShift (hp : p ≠ ⊤) (w : ℤ → ℝ)
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M)
    (hcond : ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        max ((n : ℝ)⁻¹ * ∏ s ∈ Finset.range (n + 1), w (j - (s : ℤ)))
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹) < ε) :
    ConvexCyclicityCriterion
      (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have hex (k : ℕ) :
      ∃ n ≥ k + 1, ∀ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
        max ((n : ℝ)⁻¹ * ∏ s ∈ Finset.range (n + 1), w (j - (s : ℤ)))
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹) < ((k : ℝ) + 1)⁻¹ :=
    Filter.frequently_atTop.mp (hcond (k + 1) (((k : ℝ) + 1)⁻¹) (by positivity)) (k + 1)
  choose n hn_ge hn_lt using hex
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hn_ge k)) tendsto_id
  have hw_ne (m : ℤ) : (w m : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (hw_pos m).ne'
  have hbwd (j : ℤ) :
      Tendsto (fun k : ℕ ↦ ((n k : ℝ))⁻¹ * ∏ s ∈ Finset.range (n k), ‖(w (j - (s : ℤ)) : 𝕜)‖)
        atTop (nhds 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ (w (j + 1))⁻¹ * ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_inv_nat_add_one.const_mul (w (j + 1))⁻¹
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_add_one_mem_Icc_succ_nat j).mono fun k hk ↦ ?_) hlim
    have hnorm :
        (∏ s ∈ Finset.range (n k), ‖(w (j - (s : ℤ)) : 𝕜)‖) =
          ∏ s ∈ Finset.range (n k), w (j - (s : ℤ)) :=
      Finset.prod_congr rfl fun s _ ↦ norm_ofReal_weight_of_pos hw_pos (j - (s : ℤ))
    rw [hnorm, prod_range_sub_eq_inv_mul_prod_range_succ w (hw_pos (j + 1)).ne' (n k)]
    calc
      (n k : ℝ)⁻¹ * ((w (j + 1))⁻¹ * ∏ s ∈ Finset.range (n k + 1), w (j + 1 - (s : ℤ)))
        = (w (j + 1))⁻¹ * ((n k : ℝ)⁻¹ * ∏ s ∈ Finset.range (n k + 1), w (j + 1 - (s : ℤ))) := by
            ring
      _ ≤ (w (j + 1))⁻¹ * ((k : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left
            ((le_max_left _ _).trans (hn_lt k (j + 1) hk).le)
            (inv_nonneg.mpr (hw_pos (j + 1)).le)
  have hfwd (j : ℤ) :
      Tendsto (fun k : ℕ ↦ (n k : ℝ) * (∏ s ∈ Finset.range (n k), ‖(w (j + (s : ℤ) + 1) : 𝕜)‖)⁻¹)
        atTop (nhds 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ w j * ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_inv_nat_add_one.const_mul (w j)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_mem_Icc_succ_nat j).mono fun k hk ↦ ?_) hlim
    have hnorm :
        (∏ s ∈ Finset.range (n k), ‖(w (j + (s : ℤ) + 1) : 𝕜)‖) =
          ∏ s ∈ Finset.range (n k), w (j + (s : ℤ) + 1) :=
      Finset.prod_congr rfl fun s _ ↦ norm_ofReal_weight_of_pos hw_pos (j + (s : ℤ) + 1)
    rw [hnorm, inv_prod_range_add_one_eq_mul_inv_prod_range_succ w (hw_pos j).ne' (n k)]
    calc
      (n k : ℝ) * (w j * (∏ s ∈ Finset.range (n k + 1), w (j + (s : ℤ)))⁻¹)
        = w j * ((n k : ℝ) * (∏ s ∈ Finset.range (n k + 1), w (j + (s : ℤ)))⁻¹) := by ring
      _ ≤ w j * ((k : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left
            ((le_max_right _ _).trans (hn_lt k j hk).le)
            (hw_pos j).le
  exact convexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq
    hp (fun m : ℤ ↦ (w m : 𝕜)) hw_ne hbdd hn_top hbwd hfwd

/-- **Theorem 3.1 (Convex-cyclicity of bilateral weighted backward shifts)**: under the
hypotheses of `convexCyclicityCriterion_bilateralWeightedBackwardShift`,
`bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd` is convex-cyclic. -/
theorem isConvexCyclic_bilateralWeightedBackwardShift (hp : p ≠ ⊤) (w : ℤ → ℝ)
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M)
    (hcond : ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        max ((n : ℝ)⁻¹ * ∏ s ∈ Finset.range (n + 1), w (j - (s : ℤ)))
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹) < ε) :
    IsConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isConvexCyclic_of_convexCyclicityCriterion
    (convexCyclicityCriterion_bilateralWeightedBackwardShift hp w hw_pos hbdd hcond)

/-- **Theorem 3.1 (`Filter.liminf` formulation of the Convex-Cyclicity Criterion)**: if for every
$q \in \mathbb{N}$ the sequence
$$n \mapsto \max_{|j| \le q} \max\left\{\frac{1}{n} \prod_{s=0}^n w_{j-s},\;
  n \left(\prod_{s=0}^n w_{j+s}\right)^{-1}\right\}$$
has `Filter.liminf` equal to $0$ and is cobounded above along `atTop`, then
`bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd` satisfies
`ConvexCyclicityCriterion`. -/
theorem convexCyclicityCriterion_bilateralWeightedBackwardShift_of_liminf (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M)
    (hliminf : ∀ q : ℕ,
      let f : ℕ → ℝ := fun n ↦
        (Finset.Icc (-(q : ℤ)) (q : ℤ)).sup' (Finset.nonempty_Icc.mpr (by omega)) fun j ↦
          max ((n : ℝ)⁻¹ * ∏ s ∈ Finset.range (n + 1), w (j - (s : ℤ)))
            ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
      Filter.liminf f atTop = 0 ∧ Filter.IsCoboundedUnder (· ≥ ·) atTop f) :
    ConvexCyclicityCriterion
      (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  refine convexCyclicityCriterion_bilateralWeightedBackwardShift hp w hw_pos hbdd fun q ε hε ↦ ?_
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(q : ℤ)) (q : ℤ) := Finset.mem_Icc.mpr (by omega)
  have hf_nonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ (Finset.Icc (-(q : ℤ)) (q : ℤ)).sup' (Finset.nonempty_Icc.mpr (by omega)) fun j ↦
        max ((n : ℝ)⁻¹ * ∏ s ∈ Finset.range (n + 1), w (j - (s : ℤ)))
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹) := by
    refine Eventually.of_forall fun n ↦ ?_
    have h0 : 0 ≤ max ((n : ℝ)⁻¹ * ∏ s ∈ Finset.range (n + 1), w (0 - (s : ℤ)))
        ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (0 + (s : ℤ)))⁻¹) :=
      le_trans (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.prod_nonneg fun s _ ↦ (hw_pos _).le)) (le_max_left _ _)
    exact h0.trans (Finset.le_sup' (f := fun j ↦
      max ((n : ℝ)⁻¹ * ∏ s ∈ Finset.range (n + 1), w (j - (s : ℤ)))
        ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)) h0_mem)
  have hfreq :=
    (liminf_eq_zero_and_isCoboundedUnder_iff_frequently_lt hf_nonneg).mp (hliminf q) ε hε
  exact hfreq.mono fun n hn ↦ (Finset.sup'_lt_iff _).mp hn

/-- **Theorem 3.1 (`Filter.liminf` formulation)**: if for every $q \in \mathbb{N}$ the sequence
$$n \mapsto \max_{|j| \le q} \max\left\{\frac{1}{n} \prod_{s=0}^n w_{j-s},\;
  n \left(\prod_{s=0}^n w_{j+s}\right)^{-1}\right\}$$
has `Filter.liminf` equal to $0$ and is cobounded above along `atTop`, then
`bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd` is convex-cyclic. -/
theorem isConvexCyclic_bilateralWeightedBackwardShift_of_liminf (hp : p ≠ ⊤) (w : ℤ → ℝ)
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M)
    (hliminf : ∀ q : ℕ,
      let f : ℕ → ℝ := fun n ↦
        (Finset.Icc (-(q : ℤ)) (q : ℤ)).sup' (Finset.nonempty_Icc.mpr (by omega)) fun j ↦
          max ((n : ℝ)⁻¹ * ∏ s ∈ Finset.range (n + 1), w (j - (s : ℤ)))
            ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
      Filter.liminf f atTop = 0 ∧ Filter.IsCoboundedUnder (· ≥ ·) atTop f) :
    IsConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isConvexCyclic_of_convexCyclicityCriterion
    (convexCyclicityCriterion_bilateralWeightedBackwardShift_of_liminf hp w hw_pos hbdd hliminf)

end Theorem31ConvexCyclicity

section Theorem32RepairedSuperConvexCyclicity

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Theorem 3.2 (Repaired Super Convex-Cyclicity Criterion for bilateral weighted backward
shifts)**: for $1 \le p < \infty$ and a bilateral weighted backward shift
$B = \mathrm{bilateralWeightedBackwardShift}\ p\ w\ hbdd$ on $\ell^p(\mathbb{Z}, \mathbb{K})$ with
positive real weights $w_m > 0$, if for every $q \in \mathbb{N}$ and $\varepsilon > 0$ there exist
arbitrarily large $n \in \mathbb{N}$ such that for all $h, j \in [-q, q]$,
$$\max\left\{\left(\prod_{s=0}^n w_{h-s}\right) \left(\prod_{s=0}^n w_{j+s}\right)^{-1},\;
  n \left(\prod_{s=0}^n w_{j+s}\right)^{-1}\right\} < \varepsilon,$$
then $B$ satisfies `SuperConvexCyclicityCriterion B`. -/
theorem superConvexCyclicityCriterion_bilateralWeightedBackwardShift (hp : p ≠ ⊤) (w : ℤ → ℝ)
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M)
    (hcond : ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∀ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        max ((∏ s ∈ Finset.range (n + 1), w (h - (s : ℤ))) *
            (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹) < ε) :
    SuperConvexCyclicityCriterion
      (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have hex (k : ℕ) :
      ∃ n ≥ k + 1,
        ∀ h ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
          ∀ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
            max ((∏ s ∈ Finset.range (n + 1), w (h - (s : ℤ))) *
                (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
              ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹) < ((k : ℝ) + 1)⁻¹ :=
    Filter.frequently_atTop.mp (hcond (k + 1) (((k : ℝ) + 1)⁻¹) (by positivity)) (k + 1)
  choose n hn_ge hn_lt using hex
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hn_ge k)) tendsto_id
  have hw_ne (m : ℤ) : (w m : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (hw_pos m).ne'
  have hprod (h j : ℤ) :
      Tendsto (fun k : ℕ ↦
        (∏ s ∈ Finset.range (n k), ‖(w (h - (s : ℤ)) : 𝕜)‖) *
          (∏ s ∈ Finset.range (n k), ‖(w (j + (s : ℤ) + 1) : 𝕜)‖)⁻¹)
        atTop (nhds 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ ((w (h + 1))⁻¹ * w j) * ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_inv_nat_add_one.const_mul ((w (h + 1))⁻¹ * w j)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (((eventually_add_one_mem_Icc_succ_nat h).and (eventually_mem_Icc_succ_nat j)).mono
        fun k ⟨hhk, hjk⟩ ↦ ?_) hlim
    have hnorm1 :
        (∏ s ∈ Finset.range (n k), ‖(w (h - (s : ℤ)) : 𝕜)‖) =
          ∏ s ∈ Finset.range (n k), w (h - (s : ℤ)) :=
      Finset.prod_congr rfl fun s _ ↦ norm_ofReal_weight_of_pos hw_pos (h - (s : ℤ))
    have hnorm2 :
        (∏ s ∈ Finset.range (n k), ‖(w (j + (s : ℤ) + 1) : 𝕜)‖) =
          ∏ s ∈ Finset.range (n k), w (j + (s : ℤ) + 1) :=
      Finset.prod_congr rfl fun s _ ↦ norm_ofReal_weight_of_pos hw_pos (j + (s : ℤ) + 1)
    rw [hnorm1, hnorm2, prod_range_sub_eq_inv_mul_prod_range_succ w (hw_pos (h + 1)).ne' (n k),
      inv_prod_range_add_one_eq_mul_inv_prod_range_succ w (hw_pos j).ne' (n k)]
    have hc_nonneg : 0 ≤ (w (h + 1))⁻¹ * w j :=
      mul_nonneg (inv_nonneg.mpr (hw_pos (h + 1)).le) (hw_pos j).le
    calc
      ((w (h + 1))⁻¹ * ∏ s ∈ Finset.range (n k + 1), w (h + 1 - (s : ℤ))) *
          (w j * (∏ s ∈ Finset.range (n k + 1), w (j + (s : ℤ)))⁻¹)
        = ((w (h + 1))⁻¹ * w j) *
            ((∏ s ∈ Finset.range (n k + 1), w (h + 1 - (s : ℤ))) *
              (∏ s ∈ Finset.range (n k + 1), w (j + (s : ℤ)))⁻¹) := by ring
      _ ≤ ((w (h + 1))⁻¹ * w j) * ((k : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left
            ((le_max_left _ _).trans (hn_lt k (h + 1) hhk j hjk).le)
            hc_nonneg
  have hfwd (j : ℤ) :
      Tendsto (fun k : ℕ ↦ (n k : ℝ) * (∏ s ∈ Finset.range (n k), ‖(w (j + (s : ℤ) + 1) : 𝕜)‖)⁻¹)
        atTop (nhds 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ w j * ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_inv_nat_add_one.const_mul (w j)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_mem_Icc_succ_nat j).mono fun k hjk ↦ ?_) hlim
    have hnorm :
        (∏ s ∈ Finset.range (n k), ‖(w (j + (s : ℤ) + 1) : 𝕜)‖) =
          ∏ s ∈ Finset.range (n k), w (j + (s : ℤ) + 1) :=
      Finset.prod_congr rfl fun s _ ↦ norm_ofReal_weight_of_pos hw_pos (j + (s : ℤ) + 1)
    rw [hnorm, inv_prod_range_add_one_eq_mul_inv_prod_range_succ w (hw_pos j).ne' (n k)]
    calc
      (n k : ℝ) * (w j * (∏ s ∈ Finset.range (n k + 1), w (j + (s : ℤ)))⁻¹)
        = w j * ((n k : ℝ) * (∏ s ∈ Finset.range (n k + 1), w (j + (s : ℤ)))⁻¹) := by ring
      _ ≤ w j * ((k : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left
            ((le_max_right _ _).trans (hn_lt k j hjk j hjk).le)
            (hw_pos j).le
  exact superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_subseq
    hp (fun m : ℤ ↦ (w m : 𝕜)) hw_ne hbdd hn_top hprod hfwd

/-- **Theorem 3.2 (Repaired super convex-cyclicity of bilateral weighted backward shifts)**:
under the hypotheses of `superConvexCyclicityCriterion_bilateralWeightedBackwardShift`,
`bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd` is super convex-cyclic. -/
theorem isSuperConvexCyclic_bilateralWeightedBackwardShift (hp : p ≠ ⊤) (w : ℤ → ℝ)
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M)
    (hcond : ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∀ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        max ((∏ s ∈ Finset.range (n + 1), w (h - (s : ℤ))) *
            (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹) < ε) :
    IsSuperConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isSuperConvexCyclic_of_superConvexCyclicityCriterion
    (superConvexCyclicityCriterion_bilateralWeightedBackwardShift hp w hw_pos hbdd hcond)

/-- **Theorem 3.2 (Repaired `Filter.liminf` formulation of the Super Convex-Cyclicity
Criterion)**: if for every $q \in \mathbb{N}$ the sequence
$$n \mapsto \max_{|h|, |j| \le q} \max\left\{\left(\prod_{s=0}^n w_{h-s}\right)
  \left(\prod_{s=0}^n w_{j+s}\right)^{-1},\;
  n \left(\prod_{s=0}^n w_{j+s}\right)^{-1}\right\}$$
has `Filter.liminf` equal to $0$ and is cobounded above along `atTop`, then
`bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd` satisfies
`SuperConvexCyclicityCriterion`. -/
theorem superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_liminf (hp : p ≠ ⊤)
    (w : ℤ → ℝ) (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M)
    (hliminf : ∀ q : ℕ,
      let I : Finset ℤ := Finset.Icc (-(q : ℤ)) (q : ℤ)
      let hI : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
      let f : ℕ → ℝ := fun n ↦
        I.sup' hI fun h ↦ I.sup' hI fun j ↦
          max ((∏ s ∈ Finset.range (n + 1), w (h - (s : ℤ))) *
              (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
            ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
      Filter.liminf f atTop = 0 ∧ Filter.IsCoboundedUnder (· ≥ ·) atTop f) :
    SuperConvexCyclicityCriterion
      (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  refine superConvexCyclicityCriterion_bilateralWeightedBackwardShift
    hp w hw_pos hbdd fun q ε hε ↦ ?_
  let I : Finset ℤ := Finset.Icc (-(q : ℤ)) (q : ℤ)
  have hI : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have h0_mem : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr (by omega)
  let term : ℕ → ℤ → ℤ → ℝ := fun n h j ↦
    max ((∏ s ∈ Finset.range (n + 1), w (h - (s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
      ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
  have hf_nonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ I.sup' hI fun h ↦ I.sup' hI fun j ↦ term n h j := by
    refine Eventually.of_forall fun n ↦ ?_
    have h00 : 0 ≤ term n 0 0 :=
      le_trans (mul_nonneg (Finset.prod_nonneg fun s _ ↦ (hw_pos _).le)
        (inv_nonneg.mpr (Finset.prod_nonneg fun s _ ↦ (hw_pos _).le))) (le_max_left _ _)
    have h0 : 0 ≤ I.sup' hI fun j ↦ term n 0 j :=
      h00.trans (Finset.le_sup' (f := fun j ↦ term n 0 j) h0_mem)
    exact h0.trans (Finset.le_sup' (f := fun h ↦ I.sup' hI fun j ↦ term n h j) h0_mem)
  have hfreq :=
    (liminf_eq_zero_and_isCoboundedUnder_iff_frequently_lt hf_nonneg).mp (hliminf q) ε hε
  refine hfreq.mono fun n hn h hh j hj ↦ ?_
  have hn1 := (Finset.sup'_lt_iff hI).mp hn h hh
  exact (Finset.sup'_lt_iff hI).mp hn1 j hj

/-- **Theorem 3.2 (Repaired `Filter.liminf` formulation)**: if for every $q \in \mathbb{N}$ the
sequence
$$n \mapsto \max_{|h|, |j| \le q} \max\left\{\left(\prod_{s=0}^n w_{h-s}\right)
  \left(\prod_{s=0}^n w_{j+s}\right)^{-1},\;
  n \left(\prod_{s=0}^n w_{j+s}\right)^{-1}\right\}$$
has `Filter.liminf` equal to $0$ and is cobounded above along `atTop`, then
`bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd` is super convex-cyclic. -/
theorem isSuperConvexCyclic_bilateralWeightedBackwardShift_of_liminf (hp : p ≠ ⊤) (w : ℤ → ℝ)
    (hw_pos : ∀ m : ℤ, 0 < w m) (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(w m : 𝕜)‖ ≤ M)
    (hliminf : ∀ q : ℕ,
      let I : Finset ℤ := Finset.Icc (-(q : ℤ)) (q : ℤ)
      let hI : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
      let f : ℕ → ℝ := fun n ↦
        I.sup' hI fun h ↦ I.sup' hI fun j ↦
          max ((∏ s ∈ Finset.range (n + 1), w (h - (s : ℤ))) *
              (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
            ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), w (j + (s : ℤ)))⁻¹)
      Filter.liminf f atTop = 0 ∧ Filter.IsCoboundedUnder (· ≥ ·) atTop f) :
    IsSuperConvexCyclic (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (w m : 𝕜)) hbdd) := by
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ 𝕜) p) := secondCountableTopology_lp_int hp
  exact isSuperConvexCyclic_of_superConvexCyclicityCriterion
    (superConvexCyclicityCriterion_bilateralWeightedBackwardShift_of_liminf
      hp w hw_pos hbdd hliminf)

end Theorem32RepairedSuperConvexCyclicity

section CounterexampleUnrepairedTheorem32

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Constant positive bilateral weight sequence $w_m = 2$ for all $m \in \mathbb{Z}$, used as the
counterexample refuting the literal unrepaired condition (3.5) of Theorem 3.2 (and Theorems 4.3(ii)
and 4.6(ii)) containing the extra $\frac{1}{n}$ factor. -/
def constTwoWeight : ℤ → ℝ := fun _ ↦ 2

/-- Definitional equality for `constTwoWeight`. -/
lemma constTwoWeight_def : constTwoWeight = fun _ : ℤ ↦ (2 : ℝ) := by
  rfl

/-- Pointwise evaluation of `constTwoWeight`. -/
@[simp, grind =]
lemma constTwoWeight_apply (m : ℤ) : constTwoWeight m = 2 := by
  rfl

/-- `constTwoWeight` is strictly positive everywhere. -/
theorem constTwoWeight_pos (m : ℤ) : 0 < constTwoWeight m := by
  simp

/-- `constTwoWeight` is bounded below by $2 > 0$ (hence defines an invertible bilateral shift). -/
theorem two_le_constTwoWeight (m : ℤ) : 2 ≤ constTwoWeight m := by
  simp

/-- `constTwoWeight` is bounded above in norm by $2$. -/
theorem bdd_constTwoWeight : ∃ M : ℝ, ∀ m : ℤ, ‖(constTwoWeight m : 𝕜)‖ ≤ M :=
  ⟨2, fun _ ↦ by simp⟩

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma nat_mul_add_one_le_two_pow_succ (n : ℕ) : n * (n + 1) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := nat_add_one_le_two_pow k
    have hring : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 * 2 ^ k := by
      rw [pow_succ, pow_succ]
      ring
    omega

private lemma real_mul_inv_two_pow_succ_le_inv_add_one (n : ℕ) :
    (n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (n : ℝ) * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast nat_mul_add_one_le_two_pow_succ n
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hpow_pos hn1_pos, one_mul]
  exact hle

private lemma tendsto_nat_mul_inv_two_pow_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹) atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ by positivity) real_mul_inv_two_pow_succ_le_inv_add_one
    tendsto_inv_nat_add_one

/-- Every $n$-term product of `constTwoWeight` equals $2^n$. -/
theorem prod_range_constTwoWeight (f : ℕ → ℤ) (n : ℕ) :
    (∏ s ∈ Finset.range n, constTwoWeight (f s)) = (2 : ℝ) ^ n := by
  simp

/-- For `constTwoWeight` ($w_m = 2$), the literal unrepaired first quantity
$\frac{1}{n} \left(\prod_{s=0}^n w_{h-s}\right) \left(\prod_{s=0}^n w_{j+s}\right)^{-1}$ of
equation (3.5) equals $\frac{1}{n}$ and converges to $0$ as $n \to \infty$ for all
$h, j \in \mathbb{Z}$. -/
theorem tendsto_unrepaired_thm32_prod_constTwoWeight (h j : ℤ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (∏ s ∈ Finset.range (n + 1), constTwoWeight (h - (s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), constTwoWeight (j + (s : ℤ)))⁻¹)
      atTop (nhds 0) := by
  have hcongr :
      (fun n : ℕ ↦
        (n : ℝ)⁻¹ * (∏ s ∈ Finset.range (n + 1), constTwoWeight (h - (s : ℤ))) *
          (∏ s ∈ Finset.range (n + 1), constTwoWeight (j + (s : ℤ)))⁻¹) =
        fun n : ℕ ↦ (n : ℝ)⁻¹ := by
    ext n
    have hpow_ne : ((2 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
    rw [prod_range_constTwoWeight, prod_range_constTwoWeight, mul_assoc,
      mul_inv_cancel₀ hpow_ne, mul_one]
  rw [hcongr]
  exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- For `constTwoWeight` ($w_m = 2$), the second quantity
$n \left(\prod_{s=0}^n w_{j+s}\right)^{-1} = n \cdot 2^{-(n+1)}$ of equation (3.5) converges to
$0$ as $n \to \infty$ for all $j \in \mathbb{Z}$. -/
theorem tendsto_unrepaired_thm32_fwd_constTwoWeight (j : ℤ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * (∏ s ∈ Finset.range (n + 1), constTwoWeight (j + (s : ℤ)))⁻¹)
      atTop (nhds 0) := by
  simpa only [prod_range_constTwoWeight] using tendsto_nat_mul_inv_two_pow_succ

/-- `constTwoWeight` satisfies the literal unrepaired condition (3.5) of Theorem 3.2 (and
Theorems 4.3(ii) and 4.6(ii)) containing the extra $\frac{1}{n}$ factor. -/
theorem unrepaired_thm32_condition_constTwoWeight :
    ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∀ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        max ((n : ℝ)⁻¹ * (∏ s ∈ Finset.range (n + 1), constTwoWeight (h - (s : ℤ))) *
            (∏ s ∈ Finset.range (n + 1), constTwoWeight (j + (s : ℤ)))⁻¹)
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), constTwoWeight (j + (s : ℤ)))⁻¹) < ε := by
  intro q ε hε
  have h1 : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ < ε :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹ < ε :=
    tendsto_nat_mul_inv_two_pow_succ.eventually (gt_mem_nhds hε)
  refine (h1.and h2).frequently.mono fun n ⟨hn1, hn2⟩ h _ j _ ↦ ?_
  have hpow_ne : ((2 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
  rw [prod_range_constTwoWeight, prod_range_constTwoWeight, mul_assoc,
    mul_inv_cancel₀ hpow_ne, mul_one]
  exact max_lt hn1 hn2

/-- `constTwoWeight` satisfies the literal unrepaired condition of Theorem 4.3(ii) and
Theorem 4.6(ii) containing the extra $\frac{1}{n}$ factor. -/
theorem unrepaired_thm43_thm46_condition_constTwoWeight :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      max ((n : ℝ)⁻¹ * (∏ s ∈ Finset.range (n + 1), constTwoWeight (-(s : ℤ))) *
          (∏ s ∈ Finset.range (n + 1), constTwoWeight (s : ℤ))⁻¹)
        ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), constTwoWeight (s : ℤ))⁻¹) < ε := by
  intro ε hε
  refine (unrepaired_thm32_condition_constTwoWeight 0 ε hε).mono fun n hn ↦ ?_
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(0 : ℤ)) (0 : ℤ) := Finset.mem_Icc.mpr (by omega)
  simpa only [zero_sub, zero_add] using hn 0 h0 0 h0

/-- `constTwoWeight` satisfies the `Filter.liminf = 0` formulation of the literal unrepaired
condition (3.5) of Theorem 3.2. -/
theorem unrepaired_thm32_liminf_constTwoWeight (q : ℕ) :
    let I : Finset ℤ := Finset.Icc (-(q : ℤ)) (q : ℤ)
    let hI : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
    let f : ℕ → ℝ := fun n ↦
      I.sup' hI fun h ↦ I.sup' hI fun j ↦
        max ((n : ℝ)⁻¹ * (∏ s ∈ Finset.range (n + 1), constTwoWeight (h - (s : ℤ))) *
            (∏ s ∈ Finset.range (n + 1), constTwoWeight (j + (s : ℤ)))⁻¹)
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), constTwoWeight (j + (s : ℤ)))⁻¹)
    Filter.liminf f atTop = 0 ∧ Filter.IsCoboundedUnder (· ≥ ·) atTop f := by
  let I : Finset ℤ := Finset.Icc (-(q : ℤ)) (q : ℤ)
  have hI : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have h0_mem : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr (by omega)
  let term : ℕ → ℤ → ℤ → ℝ := fun n h j ↦
    max ((n : ℝ)⁻¹ * (∏ s ∈ Finset.range (n + 1), constTwoWeight (h - (s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), constTwoWeight (j + (s : ℤ)))⁻¹)
      ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), constTwoWeight (j + (s : ℤ)))⁻¹)
  have hf_nonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ I.sup' hI fun h ↦ I.sup' hI fun j ↦ term n h j := by
    refine Eventually.of_forall fun n ↦ ?_
    have h00 : 0 ≤ term n 0 0 := by
      dsimp only [term]
      simp only [constTwoWeight_apply]
      exact le_trans (by positivity) (le_max_left _ _)
    have h0 : 0 ≤ I.sup' hI fun j ↦ term n 0 j :=
      h00.trans (Finset.le_sup' (f := fun j ↦ term n 0 j) h0_mem)
    exact h0.trans (Finset.le_sup' (f := fun h ↦ I.sup' hI fun j ↦ term n h j) h0_mem)
  refine (liminf_eq_zero_and_isCoboundedUnder_iff_frequently_lt hf_nonneg).mpr fun ε hε ↦ ?_
  refine (unrepaired_thm32_condition_constTwoWeight q ε hε).mono fun n hn ↦ ?_
  rw [Finset.sup'_lt_iff]
  intro h hh
  rw [Finset.sup'_lt_iff]
  intro j hj
  exact hn h hh j hj

private local instance instFactOneLeOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma summable_norm_lp_one (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    Summable (fun m : ℤ ↦ ‖f m‖) := by
  have h := f.2.summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_one, Real.rpow_one] using h

private lemma summable_lp_one (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    Summable (fun m : ℤ ↦ f m) :=
  (summable_norm_lp_one f).of_norm

private def altSign (m : ℤ) : 𝕜 :=
  if Even m then 1 else -1

private lemma norm_altSign (m : ℤ) : ‖(altSign m : 𝕜)‖ = 1 := by
  dsimp only [altSign]
  split_ifs <;> simp

private lemma altSign_eq_neg_add_one (m : ℤ) :
    (altSign m : 𝕜) = -altSign (m + 1) := by
  by_cases hm : Even m
  · have hm1 : ¬ Even (m + 1) := by
      rw [Int.even_add_one]
      exact not_not.mpr hm
    simp [altSign, hm, hm1]
  · have hm1 : Even (m + 1) := by
      rw [Int.even_add_one]
      exact hm
    simp [altSign, hm, hm1]

private lemma summable_altSign_mul_lp_one (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    Summable (fun m : ℤ ↦ (altSign m : 𝕜) * f m) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_altSign, one_mul] using summable_norm_lp_one f

private lemma norm_lp_one_eq_tsum (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    ‖f‖ = ∑' m : ℤ, ‖f m‖ := by
  have h := lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal) f
  simpa only [ENNReal.toReal_one, Real.rpow_one, one_div_one] using h

private noncomputable def phiPos (f : lp (fun _ : ℤ ↦ 𝕜) 1) : 𝕜 :=
  ∑' m : ℤ, f m

private noncomputable def phiAlt (f : lp (fun _ : ℤ ↦ 𝕜) 1) : 𝕜 :=
  ∑' m : ℤ, (altSign m : 𝕜) * f m

private lemma phiPos_add (f g : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiPos (f + g) = phiPos f + phiPos g :=
  Summable.tsum_add (summable_lp_one f) (summable_lp_one g)

private lemma phiPos_sub (f g : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiPos (f - g) = phiPos f - phiPos g :=
  Summable.tsum_sub (summable_lp_one f) (summable_lp_one g)

private lemma phiPos_smul (c : 𝕜) (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiPos (c • f) = c * phiPos f :=
  tsum_mul_left

private lemma phiAlt_add (f g : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiAlt (f + g) = phiAlt f + phiAlt g := by
  dsimp only [phiAlt]
  have h : (fun m : ℤ ↦ (altSign m : 𝕜) * (f + g) m) =
      fun m : ℤ ↦ (altSign m : 𝕜) * f m + (altSign m : 𝕜) * g m := by
    ext m
    exact mul_add _ _ _
  rw [h]
  exact Summable.tsum_add (summable_altSign_mul_lp_one f) (summable_altSign_mul_lp_one g)

private lemma phiAlt_sub (f g : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiAlt (f - g) = phiAlt f - phiAlt g := by
  dsimp only [phiAlt]
  have h : (fun m : ℤ ↦ (altSign m : 𝕜) * (f - g) m) =
      fun m : ℤ ↦ (altSign m : 𝕜) * f m - (altSign m : 𝕜) * g m := by
    ext m
    exact mul_sub _ _ _
  rw [h]
  exact Summable.tsum_sub (summable_altSign_mul_lp_one f) (summable_altSign_mul_lp_one g)

private lemma phiAlt_smul (c : 𝕜) (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiAlt (c • f) = c * phiAlt f := by
  dsimp only [phiAlt]
  have h : (fun m : ℤ ↦ (altSign m : 𝕜) * (c • f) m) =
      fun m : ℤ ↦ c * ((altSign m : 𝕜) * f m) := by
    ext m
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, tsum_mul_left]

private lemma norm_phiPos_le (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    ‖phiPos f‖ ≤ ‖f‖ := by
  rw [phiPos, norm_lp_one_eq_tsum]
  exact norm_tsum_le_tsum_norm (summable_norm_lp_one f)

private lemma norm_phiAlt_le (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    ‖phiAlt f‖ ≤ ‖f‖ := by
  rw [phiAlt, norm_lp_one_eq_tsum]
  have hsum : Summable (fun m : ℤ ↦ ‖(altSign m : 𝕜) * f m‖) := by
    simpa only [norm_mul, norm_altSign, one_mul] using summable_norm_lp_one f
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
  refine tsum_congr fun m ↦ ?_
  rw [norm_mul, norm_altSign, one_mul]

private lemma continuous_phiPos :
    Continuous (phiPos : lp (fun _ : ℤ ↦ 𝕜) 1 → 𝕜) := by
  refine continuous_iff_continuousAt.mpr fun f ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦
      Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun g hgf ↦ ?_⟩
  rw [dist_eq_norm, ← phiPos_sub]
  exact (norm_phiPos_le (g - f)).trans_lt (by rwa [← dist_eq_norm])

private lemma continuous_phiAlt :
    Continuous (phiAlt : lp (fun _ : ℤ ↦ 𝕜) 1 → 𝕜) := by
  refine continuous_iff_continuousAt.mpr fun f ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦
      Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun g hgf ↦ ?_⟩
  rw [dist_eq_norm, ← phiAlt_sub]
  exact (norm_phiAlt_le (g - f)).trans_lt (by rwa [← dist_eq_norm])

private lemma phiPos_lpBasisVec (j : ℤ) :
    phiPos (lpBasisVec 1 j : lp (fun _ : ℤ ↦ 𝕜) 1) = 1 := by
  rw [phiPos, tsum_eq_single j]
  · simp
  · intro m hmj
    simp [hmj]

private lemma phiAlt_lpBasisVec (j : ℤ) :
    phiAlt (lpBasisVec 1 j : lp (fun _ : ℤ ↦ 𝕜) 1) = altSign j := by
  rw [phiAlt, tsum_eq_single j]
  · simp
  · intro m hmj
    simp [hmj]

private lemma phiPos_finset_sum {ι : Type*} (s : Finset ι) (g : ι → lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiPos (∑ i ∈ s, g i) = ∑ i ∈ s, phiPos (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiPos]
  | insert a s' has ih => rw [Finset.sum_insert has, phiPos_add, ih, Finset.sum_insert has]

private lemma phiAlt_finset_sum {ι : Type*} (s : Finset ι) (g : ι → lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiAlt (∑ i ∈ s, g i) = ∑ i ∈ s, phiAlt (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiAlt]
  | insert a s' has ih => rw [Finset.sum_insert has, phiAlt_add, ih, Finset.sum_insert has]

private lemma phiPos_constTwoShift (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(constTwoWeight m : 𝕜)‖ ≤ M)
    (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiPos (bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd f) =
      (2 : 𝕜) * phiPos f := by
  let g : ℤ → 𝕜 := fun m ↦ f m
  have h1 :
      phiPos (bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd f) =
        ∑' m : ℤ, (2 : 𝕜) * g (m + 1) := by
    refine tsum_congr fun m ↦ ?_
    rw [bilateralWeightedBackwardShift_apply, constTwoWeight_apply, RCLike.ofReal_ofNat]
  rw [h1, tsum_mul_left]
  exact congrArg ((2 : 𝕜) * ·) ((Equiv.addRight (1 : ℤ)).tsum_eq g)

private lemma phiAlt_constTwoShift (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(constTwoWeight m : 𝕜)‖ ≤ M)
    (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiAlt (bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd f) =
      (-2 : 𝕜) * phiAlt f := by
  let g : ℤ → 𝕜 := fun m ↦ (altSign m : 𝕜) * f m
  have h1 :
      phiAlt (bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd f) =
        ∑' m : ℤ, (-2 : 𝕜) * g (m + 1) := by
    refine tsum_congr fun m ↦ ?_
    dsimp only [g]
    rw [bilateralWeightedBackwardShift_apply, constTwoWeight_apply, RCLike.ofReal_ofNat,
      altSign_eq_neg_add_one m]
    ring
  rw [h1, tsum_mul_left]
  exact congrArg ((-2 : 𝕜) * ·) ((Equiv.addRight (1 : ℤ)).tsum_eq g)

private lemma phiPos_constTwoShift_pow (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(constTwoWeight m : 𝕜)‖ ≤ M)
    (i : ℕ) (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiPos ((bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd ^ i) f) =
      (2 : 𝕜) ^ i * phiPos f := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, phiPos_constTwoShift, ih, pow_succ']
    ring

private lemma phiAlt_constTwoShift_pow (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(constTwoWeight m : 𝕜)‖ ≤ M)
    (i : ℕ) (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiAlt ((bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd ^ i) f) =
      (-2 : 𝕜) ^ i * phiAlt f := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, phiAlt_constTwoShift, ih, pow_succ']
    ring

private lemma phiPos_evalRealPoly_constTwoShift
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(constTwoWeight m : 𝕜)‖ ≤ M) (P : ℝ[X])
    (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiPos (evalRealPoly P
      (bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd) f) =
      algebraMap ℝ 𝕜 (P.eval 2) * phiPos f := by
  rw [evalRealPoly_apply_eq_sum, phiPos_finset_sum]
  simp_rw [phiPos_smul, phiPos_constTwoShift_pow, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_ofNat]

private lemma phiAlt_evalRealPoly_constTwoShift
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(constTwoWeight m : 𝕜)‖ ≤ M) (P : ℝ[X])
    (f : lp (fun _ : ℤ ↦ 𝕜) 1) :
    phiAlt (evalRealPoly P
      (bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd) f) =
      algebraMap ℝ 𝕜 (P.eval (-2)) * phiAlt f := by
  rw [evalRealPoly_apply_eq_sum, phiAlt_finset_sum]
  simp_rw [phiAlt_smul, phiAlt_constTwoShift_pow, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_ofNat]

private lemma abs_eval_neg_two_le_eval_two {P : ℝ[X]} (hP : IsConvexPolynomial P) :
    |P.eval (-2)| ≤ P.eval 2 := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (hP.coeff_nonneg i), abs_pow, abs_neg, abs_of_pos two_pos]

/-- **Counterexample to the literal unrepaired Theorem 3.2**: on $\ell^1(\mathbb{Z}, \mathbb{K})$
($p = 1$), the bilateral weighted backward shift with constant positive weights
$w_m = 2$ ($m \in \mathbb{Z}$) is **not** super convex-cyclic, even though `constTwoWeight`
satisfies the literal unrepaired condition (3.5) with the extra $\frac{1}{n}$ factor
(`unrepaired_thm32_condition_constTwoWeight`). -/
theorem not_isSuperConvexCyclic_bilateralWeightedBackwardShift_constTwo
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(constTwoWeight m : 𝕜)‖ ≤ M) :
    ¬ IsSuperConvexCyclic
      (bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd) := by
  let B := bilateralWeightedBackwardShift 1 (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd
  intro hsuper
  obtain ⟨x, hx⟩ := isSuperConvexCyclic_iff.mp hsuper
  rw [isSuperConvexCyclicVector_iff] at hx
  let S₁ : Set (lp (fun _ : ℤ ↦ 𝕜) 1) :=
    {y : lp (fun _ : ℤ ↦ 𝕜) 1 | ‖phiAlt y‖ * ‖phiPos x‖ ≤ ‖phiPos y‖ * ‖phiAlt x‖}
  have horbit : scaledConvexOrbit B x ⊆ S₁ := by
    rintro y hy
    obtain ⟨c, P, hP, rfl⟩ := mem_scaledConvexOrbit_iff.mp hy
    change ‖phiAlt (c • evalRealPoly P B x)‖ * ‖phiPos x‖ ≤
      ‖phiPos (c • evalRealPoly P B x)‖ * ‖phiAlt x‖
    rw [phiAlt_smul, phiPos_smul, phiAlt_evalRealPoly_constTwoShift,
      phiPos_evalRealPoly_constTwoShift, norm_mul, norm_mul, norm_mul, norm_mul,
      RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal]
    have habs : |P.eval (-2)| ≤ |P.eval 2| :=
      (abs_eval_neg_two_le_eval_two hP).trans (le_abs_self _)
    calc
      ‖c‖ * (|P.eval (-2)| * ‖phiAlt x‖) * ‖phiPos x‖
        = |P.eval (-2)| * (‖c‖ * ‖phiPos x‖ * ‖phiAlt x‖) := by ring
      _ ≤ |P.eval 2| * (‖c‖ * ‖phiPos x‖ * ‖phiAlt x‖) :=
          mul_le_mul_of_nonneg_right habs (by positivity)
      _ = ‖c‖ * (|P.eval 2| * ‖phiPos x‖) * ‖phiAlt x‖ := by ring
  have hclosed : IsClosed S₁ :=
    isClosed_le (continuous_phiAlt.norm.mul continuous_const)
      (continuous_phiPos.norm.mul continuous_const)
  have hall (y : lp (fun _ : ℤ ↦ 𝕜) 1) :
      ‖phiAlt y‖ * ‖phiPos x‖ ≤ ‖phiPos y‖ * ‖phiAlt x‖ :=
    closure_minimal horbit hclosed (hx y)
  let y₁ : lp (fun _ : ℤ ↦ 𝕜) 1 := lpBasisVec 1 0 - lpBasisVec 1 1
  have hpos_y1 : phiPos y₁ = 0 := by
    dsimp only [y₁]
    rw [phiPos_sub, phiPos_lpBasisVec, phiPos_lpBasisVec, sub_self]
  have halt_y1 : phiAlt y₁ = ((2 : ℝ) : 𝕜) := by
    dsimp only [y₁]
    rw [phiAlt_sub, phiAlt_lpBasisVec, phiAlt_lpBasisVec]
    dsimp only [altSign]
    have h0 : Even (0 : ℤ) := Even.zero
    have h1 : ¬ Even (1 : ℤ) := Int.not_even_one
    simp only [h0, ↓reduceIte, h1, RCLike.ofReal_ofNat]
    ring
  have hy1 := hall y₁
  rw [hpos_y1, halt_y1, norm_zero, zero_mul, RCLike.norm_ofReal, abs_of_pos two_pos] at hy1
  have hpos_x_zero : phiPos x = 0 := by
    have hnorm0 : ‖phiPos x‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (phiPos x)]) (norm_nonneg _)
    exact norm_eq_zero.mp hnorm0
  let S₀ : Set (lp (fun _ : ℤ ↦ 𝕜) 1) := {y : lp (fun _ : ℤ ↦ 𝕜) 1 | phiPos y = 0}
  have horbit_zero : scaledConvexOrbit B x ⊆ S₀ := by
    rintro y hy
    obtain ⟨c, P, _, rfl⟩ := mem_scaledConvexOrbit_iff.mp hy
    change phiPos (c • evalRealPoly P B x) = 0
    rw [phiPos_smul, phiPos_evalRealPoly_constTwoShift, hpos_x_zero, mul_zero, mul_zero]
  have hall_zero (y : lp (fun _ : ℤ ↦ 𝕜) 1) : phiPos y = 0 :=
    closure_minimal horbit_zero (isClosed_eq continuous_phiPos continuous_const) (hx y)
  have hcontra := hall_zero (lpBasisVec 1 0)
  rw [phiPos_lpBasisVec] at hcontra
  exact one_ne_zero hcontra

private lemma prodMap_pow_fst {𝕜 X₁ X₂ : Type*} [Ring 𝕜] [AddCommGroup X₁] [Module 𝕜 X₁]
    [TopologicalSpace X₁] [AddCommGroup X₂] [Module 𝕜 X₂] [TopologicalSpace X₂]
    (T₁ : X₁ →L[𝕜] X₁) (T₂ : X₂ →L[𝕜] X₂) (n : ℕ) (x : X₁ × X₂) :
    (((T₁.prodMap T₂) ^ n) x).1 = (T₁ ^ n) x.1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change T₁ ((((T₁.prodMap T₂) ^ k) x).1) = T₁ ((T₁ ^ k) x.1)
    rw [ih]

/-- If a direct sum $T_1 \oplus T_2$ (`T₁.prodMap T₂`) is super convex-cyclic, then its first
summand $T_1$ is super convex-cyclic. -/
theorem isSuperConvexCyclic_fst_of_prodMap {𝕜 X₁ X₂ : Type*} [Ring 𝕜] [TopologicalSpace 𝕜]
    [Algebra ℝ 𝕜] [AddCommGroup X₁] [Module 𝕜 X₁] [TopologicalSpace X₁] [ContinuousAdd X₁]
    [ContinuousSMul 𝕜 X₁] [AddCommGroup X₂] [Module 𝕜 X₂] [TopologicalSpace X₂]
    [ContinuousAdd X₂] [ContinuousSMul 𝕜 X₂] {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂}
    (hT : IsSuperConvexCyclic (T₁.prodMap T₂)) :
    IsSuperConvexCyclic T₁ := by
  obtain ⟨x, hx⟩ := isSuperConvexCyclic_iff.mp hT
  refine isSuperConvexCyclic_iff.mpr ⟨x.1, ?_⟩
  rw [isSuperConvexCyclicVector_iff] at hx ⊢
  have himg : Prod.fst '' scaledConvexOrbit (T₁.prodMap T₂) x ⊆ scaledConvexOrbit T₁ x.1 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, P, hP, rfl⟩ := mem_scaledConvexOrbit_iff.mp hy
    refine mem_scaledConvexOrbit_iff.mpr ⟨c, P, hP, ?_⟩
    rw [Prod.smul_fst, evalRealPoly_apply_eq_sum, evalRealPoly_apply_eq_sum]
    congr 1
    have h1 := map_sum (AddMonoidHom.fst X₁ X₂)
      (fun i : ℕ ↦ algebraMap ℝ 𝕜 (P.coeff i) • ((T₁.prodMap T₂) ^ i) x) P.support
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    change (algebraMap ℝ 𝕜 (P.coeff i) • ((T₁.prodMap T₂) ^ i) x).1 = _
    rw [Prod.smul_fst, prodMap_pow_fst]
  have hsurj : DenseRange (Prod.fst : X₁ × X₂ → X₁) :=
    Function.Surjective.denseRange fun y ↦ ⟨(y, x.2), rfl⟩
  exact (hsurj.dense_image continuous_fst hx).mono himg

/-- **Direct-sum counterexample to literal unrepaired Theorem 4.5**: on
$\ell^1(\mathbb{Z}, \mathbb{K}) \times \ell^1(\mathbb{Z}, \mathbb{K})$, the invertible bilateral
weighted backward shift $B$ with constant weight $w_n = 2$ satisfies all four limits of the
literal unrepaired Theorem 4.5 (via `unrepaired_thm43_thm46_condition_constTwoWeight`), yet
$B \oplus B$ (`B.prodMap B`) is not super convex-cyclic. -/
theorem not_isSuperConvexCyclic_prodMap_bilateralWeightedBackwardShift_constTwo
    (hbdd : ∃ M : ℝ, ∀ m : ℤ, ‖(constTwoWeight m : 𝕜)‖ ≤ M) :
    let B := bilateralWeightedBackwardShift (1 : ℝ≥0∞) (fun m : ℤ ↦ (constTwoWeight m : 𝕜)) hbdd
    ¬ IsSuperConvexCyclic (B.prodMap B) :=
  fun h ↦ not_isSuperConvexCyclic_bilateralWeightedBackwardShift_constTwo hbdd
    (isSuperConvexCyclic_fst_of_prodMap h)

end CounterexampleUnrepairedTheorem32

section NonVacuityWitnesses

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Concrete positive bilateral weight sequence
$$w_m = \begin{cases} 2^{-1} & \text{if } m \le 0, \\ 2 & \text{if } m > 0, \end{cases}$$
which jointly satisfies all hypotheses of Theorem 3.1 and Theorem 3.2 on
$\ell^p(\mathbb{Z}, \mathbb{K})$ for every $1 \le p < \infty$. -/
noncomputable def exampleBilateralWeight (m : ℤ) : ℝ :=
  if m ≤ 0 then (2 : ℝ)⁻¹ else 2

/-- Definitional equality for `exampleBilateralWeight`. -/
lemma exampleBilateralWeight_def (m : ℤ) :
    exampleBilateralWeight m = if m ≤ 0 then (2 : ℝ)⁻¹ else 2 := by
  rfl

/-- `exampleBilateralWeight` is strictly positive everywhere. -/
theorem exampleBilateralWeight_pos (m : ℤ) : 0 < exampleBilateralWeight m := by
  rw [exampleBilateralWeight_def]
  split_ifs <;> norm_num

/-- `exampleBilateralWeight` is bounded above by $2$. -/
theorem exampleBilateralWeight_le_two (m : ℤ) : exampleBilateralWeight m ≤ 2 := by
  rw [exampleBilateralWeight_def]
  split_ifs <;> norm_num

/-- `exampleBilateralWeight` is bounded below by $2^{-1}$. -/
theorem two_inv_le_exampleBilateralWeight (m : ℤ) : (2 : ℝ)⁻¹ ≤ exampleBilateralWeight m := by
  rw [exampleBilateralWeight_def]
  split_ifs <;> norm_num

/-- `exampleBilateralWeight` is bounded in norm on $\mathbb{K}$ by $2$. -/
theorem bdd_exampleBilateralWeight :
    ∃ M : ℝ, ∀ m : ℤ, ‖(exampleBilateralWeight m : 𝕜)‖ ≤ M := by
  refine ⟨2, fun m ↦ ?_⟩
  rw [norm_ofReal_weight_of_pos exampleBilateralWeight_pos]
  exact exampleBilateralWeight_le_two m

private lemma prod_range_le_two_pow {u : ℕ → ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu2 : ∀ s, u s ≤ 2)
    (m : ℕ) :
    (∏ s ∈ Finset.range m, u s) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (hu2 k) (hu0 k) (by positivity)

/-- Upper bound on the backward product $\prod_{s=0}^n w_{h-s}$ for `exampleBilateralWeight` when
$h \le q \le n$:
$$\prod_{s=0}^n w_{h-s} \le 2^{2q} \cdot 2^{-(n+1)}.$$ -/
theorem prod_exampleBilateralWeight_sub_le {q n : ℕ} (hqn : q ≤ n) {h : ℤ} (hh : h ≤ (q : ℤ)) :
    (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (h - (s : ℤ))) ≤
      (2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hsplit : n + 1 = q + (n + 1 - q) := by omega
  conv_lhs => rw [hsplit, Finset.prod_range_add]
  have hleft :
      (∏ s ∈ Finset.range q, exampleBilateralWeight (h - (s : ℤ))) ≤ (2 : ℝ) ^ q :=
    prod_range_le_two_pow (fun _ ↦ (exampleBilateralWeight_pos _).le)
      (fun _ ↦ exampleBilateralWeight_le_two _) q
  have hright :
      (∏ k ∈ Finset.range (n + 1 - q), exampleBilateralWeight (h - ((q + k : ℕ) : ℤ))) =
        ((2 : ℝ) ^ (n + 1 - q))⁻¹ := by
    have hcongr :
        (∏ k ∈ Finset.range (n + 1 - q), exampleBilateralWeight (h - ((q + k : ℕ) : ℤ))) =
          ∏ _k ∈ Finset.range (n + 1 - q), (2 : ℝ)⁻¹ := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [exampleBilateralWeight_def]
      split_ifs with hle
      · rfl
      · omega
    rw [hcongr, Finset.prod_const, Finset.card_range, inv_pow]
  rw [hright]
  have hpow_eq :
      (2 : ℝ) ^ q * ((2 : ℝ) ^ (n + 1 - q))⁻¹ =
        (2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (n + 1))⁻¹ := by
    have hq_ne : ((2 : ℝ) ^ q) ≠ 0 := by positivity
    conv_rhs => rw [two_mul, pow_add (2 : ℝ) q q, hsplit, pow_add (2 : ℝ) q (n + 1 - q), mul_inv]
    calc
      (2 : ℝ) ^ q * ((2 : ℝ) ^ (n + 1 - q))⁻¹
        = (2 : ℝ) ^ q * ((2 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹) * ((2 : ℝ) ^ (n + 1 - q))⁻¹ := by
            rw [mul_inv_cancel₀ hq_ne, mul_one]
      _ = (2 : ℝ) ^ q * (2 : ℝ) ^ q * (((2 : ℝ) ^ q)⁻¹ * ((2 : ℝ) ^ (n + 1 - q))⁻¹) := by ring
  rw [← hpow_eq]
  exact mul_le_mul_of_nonneg_right hleft (by positivity)

/-- Upper bound on the inverse forward product $\left(\prod_{s=0}^n w_{j+s}\right)^{-1}$ for
`exampleBilateralWeight` when $-q \le j$ and $q \le n$:
$$\left(\prod_{s=0}^n w_{j+s}\right)^{-1} \le 2^{2q+2} \cdot 2^{-(n+1)}.$$ -/
theorem inv_prod_exampleBilateralWeight_add_le {q n : ℕ} (hqn : q ≤ n) {j : ℤ}
    (hj : -(q : ℤ) ≤ j) :
    (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹ ≤
      (2 : ℝ) ^ (2 * q + 2) * ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hsplit : n + 1 = (q + 1) + (n - q) := by omega
  conv_lhs => rw [hsplit, Finset.prod_range_add, mul_inv]
  have hleft :
      (∏ s ∈ Finset.range (q + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹ ≤
        (2 : ℝ) ^ (q + 1) := by
    rw [← Finset.prod_inv_distrib]
    refine prod_range_le_two_pow (fun _ ↦ inv_nonneg.mpr (exampleBilateralWeight_pos _).le)
      (fun s ↦ ?_) (q + 1)
    rw [exampleBilateralWeight_def]
    split_ifs <;> norm_num
  have hright :
      (∏ k ∈ Finset.range (n - q), exampleBilateralWeight (j + ((q + 1 + k : ℕ) : ℤ)))⁻¹ =
        ((2 : ℝ) ^ (n - q))⁻¹ := by
    congr 1
    have hcongr :
        (∏ k ∈ Finset.range (n - q), exampleBilateralWeight (j + ((q + 1 + k : ℕ) : ℤ))) =
          ∏ _k ∈ Finset.range (n - q), (2 : ℝ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [exampleBilateralWeight_def]
      split_ifs with hle
      · omega
      · rfl
    rw [hcongr, Finset.prod_const, Finset.card_range]
  rw [hright]
  have hpow_eq :
      (2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ (n - q))⁻¹ =
        (2 : ℝ) ^ (2 * q + 2) * ((2 : ℝ) ^ (n + 1))⁻¹ := by
    have hq1_ne : ((2 : ℝ) ^ (q + 1)) ≠ 0 := by positivity
    have h2q2 : 2 * q + 2 = (q + 1) + (q + 1) := by omega
    conv_rhs =>
      rw [h2q2, pow_add (2 : ℝ) (q + 1) (q + 1), hsplit, pow_add (2 : ℝ) (q + 1) (n - q), mul_inv]
    calc
      (2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ (n - q))⁻¹
        = (2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ (q + 1) * ((2 : ℝ) ^ (q + 1))⁻¹) *
            ((2 : ℝ) ^ (n - q))⁻¹ := by
            rw [mul_inv_cancel₀ hq1_ne, mul_one]
      _ = (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (q + 1) *
            (((2 : ℝ) ^ (q + 1))⁻¹ * ((2 : ℝ) ^ (n - q))⁻¹) := by ring
  rw [← hpow_eq]
  exact mul_le_mul_of_nonneg_right hleft (by positivity)

private lemma tendsto_inv_two_pow_succ :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (n + 1))⁻¹) atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) tendsto_inv_nat_add_one
  have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
    have h2 : n + 1 ≤ 2 ^ (n + 1) := (nat_add_one_le_two_pow n).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
    exact_mod_cast h2
  exact inv_anti₀ (by positivity) h1

/-- `exampleBilateralWeight` satisfies the hypothesis of Theorem 3.1. -/
theorem thm31_condition_exampleBilateralWeight :
    ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        max ((n : ℝ)⁻¹ * ∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j - (s : ℤ)))
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹) < ε := by
  intro q ε hε
  have hlim1 :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (n + 1))⁻¹) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_inv_two_pow_succ.const_mul ((2 : ℝ) ^ (2 * q))
  have hlim2 :
      Tendsto (fun n : ℕ ↦
        (2 : ℝ) ^ (2 * q + 2) * ((n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_nat_mul_inv_two_pow_succ.const_mul ((2 : ℝ) ^ (2 * q + 2))
  have hev : ∀ᶠ n : ℕ in atTop,
      max q 1 ≤ n ∧
        (2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (n + 1))⁻¹ < ε ∧
        (2 : ℝ) ^ (2 * q + 2) * ((n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹) < ε :=
    (eventually_ge_atTop (max q 1)).and
      ((hlim1.eventually (gt_mem_nhds hε)).and (hlim2.eventually (gt_mem_nhds hε)))
  refine hev.frequently.mono fun n ⟨hn_ge, hn1, hn2⟩ j hj ↦ ?_
  have hqn : q ≤ n := (le_max_left q 1).trans hn_ge
  have h1n : 1 ≤ n := (le_max_right q 1).trans hn_ge
  have hj_le : j ≤ (q : ℤ) := (Finset.mem_Icc.mp hj).2
  have hj_ge : -(q : ℤ) ≤ j := (Finset.mem_Icc.mp hj).1
  have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr h1n)
  have hbwd :
      (n : ℝ)⁻¹ * (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j - (s : ℤ))) < ε := by
    refine lt_of_le_of_lt ?_ hn1
    calc
      (n : ℝ)⁻¹ * (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j - (s : ℤ)))
        ≤ 1 * ((2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (n + 1))⁻¹) :=
          mul_le_mul hinv_le1 (prod_exampleBilateralWeight_sub_le hqn hj_le)
            (Finset.prod_nonneg fun s _ ↦ (exampleBilateralWeight_pos _).le) zero_le_one
      _ = (2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (n + 1))⁻¹ := one_mul _
  have hfwd :
      (n : ℝ) * (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹ < ε := by
    refine lt_of_le_of_lt ?_ hn2
    calc
      (n : ℝ) * (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹
        ≤ (n : ℝ) * ((2 : ℝ) ^ (2 * q + 2) * ((2 : ℝ) ^ (n + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_prod_exampleBilateralWeight_add_le hqn hj_ge)
            (Nat.cast_nonneg n)
      _ = (2 : ℝ) ^ (2 * q + 2) * ((n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹) := by ring
  exact max_lt hbwd hfwd

/-- `exampleBilateralWeight` satisfies the hypothesis of the repaired Theorem 3.2. -/
theorem thm32_condition_exampleBilateralWeight :
    ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      ∀ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), ∀ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        max ((∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (h - (s : ℤ))) *
            (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹)
          ((n : ℝ) * (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹) < ε := by
  intro q ε hε
  let C : ℝ := (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * q + 2)
  have hlim1 :
      Tendsto (fun n : ℕ ↦ C * (((2 : ℝ) ^ (n + 1))⁻¹ * ((2 : ℝ) ^ (n + 1))⁻¹))
        atTop (nhds 0) := by
    have hmul := tendsto_inv_two_pow_succ.mul tendsto_inv_two_pow_succ
    rw [zero_mul] at hmul
    simpa only [mul_zero] using hmul.const_mul C
  have hlim2 :
      Tendsto (fun n : ℕ ↦
        (2 : ℝ) ^ (2 * q + 2) * ((n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_nat_mul_inv_two_pow_succ.const_mul ((2 : ℝ) ^ (2 * q + 2))
  have hev : ∀ᶠ n : ℕ in atTop,
      q ≤ n ∧
        C * (((2 : ℝ) ^ (n + 1))⁻¹ * ((2 : ℝ) ^ (n + 1))⁻¹) < ε ∧
        (2 : ℝ) ^ (2 * q + 2) * ((n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹) < ε :=
    (eventually_ge_atTop q).and
      ((hlim1.eventually (gt_mem_nhds hε)).and (hlim2.eventually (gt_mem_nhds hε)))
  refine hev.frequently.mono fun n ⟨hqn, hn1, hn2⟩ h hh j hj ↦ ?_
  have hh_le : h ≤ (q : ℤ) := (Finset.mem_Icc.mp hh).2
  have hj_ge : -(q : ℤ) ≤ j := (Finset.mem_Icc.mp hj).1
  have hprod :
      (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (h - (s : ℤ))) *
        (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹ < ε := by
    refine lt_of_le_of_lt ?_ hn1
    calc
      (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (h - (s : ℤ))) *
          (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹
        ≤ ((2 : ℝ) ^ (2 * q) * ((2 : ℝ) ^ (n + 1))⁻¹) *
            ((2 : ℝ) ^ (2 * q + 2) * ((2 : ℝ) ^ (n + 1))⁻¹) :=
          mul_le_mul (prod_exampleBilateralWeight_sub_le hqn hh_le)
            (inv_prod_exampleBilateralWeight_add_le hqn hj_ge)
            (inv_nonneg.mpr (Finset.prod_nonneg fun s _ ↦ (exampleBilateralWeight_pos _).le))
            (by positivity)
      _ = C * (((2 : ℝ) ^ (n + 1))⁻¹ * ((2 : ℝ) ^ (n + 1))⁻¹) := by dsimp [C]; ring
  have hfwd :
      (n : ℝ) * (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹ < ε := by
    refine lt_of_le_of_lt ?_ hn2
    calc
      (n : ℝ) * (∏ s ∈ Finset.range (n + 1), exampleBilateralWeight (j + (s : ℤ)))⁻¹
        ≤ (n : ℝ) * ((2 : ℝ) ^ (2 * q + 2) * ((2 : ℝ) ^ (n + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_prod_exampleBilateralWeight_add_le hqn hj_ge)
            (Nat.cast_nonneg n)
      _ = (2 : ℝ) ^ (2 * q + 2) * ((n : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹) := by ring
  exact max_lt hprod hfwd

/-- **Non-vacuity of Theorem 3.1**: on $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$), the
bilateral weighted backward shift with weight sequence `exampleBilateralWeight` is convex-cyclic
by Theorem 3.1. -/
theorem isConvexCyclic_bilateralWeightedBackwardShift_exampleWeight (hp : p ≠ ⊤) :
    IsConvexCyclic
      (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (exampleBilateralWeight m : 𝕜))
        bdd_exampleBilateralWeight) :=
  isConvexCyclic_bilateralWeightedBackwardShift hp exampleBilateralWeight
    exampleBilateralWeight_pos bdd_exampleBilateralWeight thm31_condition_exampleBilateralWeight

/-- **Non-vacuity of Theorem 3.2**: on $\ell^p(\mathbb{Z}, \mathbb{K})$ ($1 \le p < \infty$), the
bilateral weighted backward shift with weight sequence `exampleBilateralWeight` is super
convex-cyclic by the repaired Theorem 3.2. -/
theorem isSuperConvexCyclic_bilateralWeightedBackwardShift_exampleWeight (hp : p ≠ ⊤) :
    IsSuperConvexCyclic
      (bilateralWeightedBackwardShift p (fun m : ℤ ↦ (exampleBilateralWeight m : 𝕜))
        bdd_exampleBilateralWeight) :=
  isSuperConvexCyclic_bilateralWeightedBackwardShift hp exampleBilateralWeight
    exampleBilateralWeight_pos bdd_exampleBilateralWeight thm32_condition_exampleBilateralWeight

end NonVacuityWitnesses

end Papers.arxiv_2610_26978
