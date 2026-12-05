module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert J. Kunsch, Marcin Wnuk, "Sharp
   bounds for non-adaptive randomized approximation of high-dimensional vectors",
   arXiv:2608.00148, https://arxiv.org/abs/2608.00148, DOI:
   https://doi.org/10.1016/j.jco.2026.102100. Original paper copyright (c) 2027 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Randomized Non-Adaptive Algorithms and Bakhvalov's Lower Bound Principle

This module formalizes under standard Lean axioms the foundational objects of information-based
complexity for approximating finite-dimensional sequence-space embeddings
$\ell_p^m \hookrightarrow \ell_q^m$ by non-adaptive algorithms, together with sharp norm estimates
and Bakhvalov's average-case lower bound principle.

## Main declarations

* `Papers.arxiv_2608_00148.LpSpace`: the finite-dimensional space $\ell_p^m$ modeled as
  `PiLp p (fun _ : Fin m ↦ ℝ)`.
* `Papers.arxiv_2608_00148.lpEmbed`: the canonical linear embedding
  $\ell_p^m \to \ell_q^m$, accompanied by `norm_lpEmbed_le_of_le`, `norm_lpEmbed_two_le_mul`,
  `norm_lpEmbed_two_le`, and `exists_norm_lpEmbed_two_eq`.
* `Papers.arxiv_2608_00148.DetNonadaAlg` and
  `Papers.arxiv_2608_00148.measurable_linearMap_lpSpace`: deterministic non-adaptive algorithms
  $A = \varphi \circ N$ of information cardinality $n$ with linear information map
  $N : \ell_p^m \to \mathbb{R}^n$, arbitrary reconstruction $\varphi : \mathbb{R}^n \to \ell_q^m$,
  and Borel-measurable composite map $x \mapsto \varphi(N(x))$.
* `Papers.arxiv_2608_00148.RanNonadaAlg`: randomized non-adaptive algorithms
  $A = (A^\omega)_{\omega \in \Omega}$ on a probability space $(\Omega, \Sigma, \mathbb{P})$ with
  worst-case cardinality `RanNonadaAlg.worstCard` in $\mathbb{N}_\infty$ and worst-case expected
  error `RanNonadaAlg.errorENNReal` and `RanNonadaAlg.error`.
* `Papers.arxiv_2608_00148.nthMinimalErrorENNReal` and
  `Papers.arxiv_2608_00148.nthMinimalError`: the $n$-th minimal randomized non-adaptive error
  $e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)$, including exact boundary
  evaluations at $n \ge m$ and $n = 0$.
* `Papers.arxiv_2608_00148.epsComplexityENat` and `Papers.arxiv_2608_00148.epsComplexity`:
  the randomized non-adaptive $\varepsilon$-complexity
  $n^{\mathrm{ran},\mathrm{nonada}}(\varepsilon, \ell_p^m \hookrightarrow \ell_q^m)$ and its
  duality with `nthMinimalError`.
* `Papers.arxiv_2608_00148.avgErrorENNReal` and `Papers.arxiv_2608_00148.avgError`: the
  $\mu$-average error $e^\mu(A, \ell_p^m \hookrightarrow \ell_q^m)$ of a deterministic algorithm.
* `Papers.arxiv_2608_00148.bakhvalov_lower_bound_ennreal`,
  `Papers.arxiv_2608_00148.bakhvalov_lower_bound`, and
  `Papers.arxiv_2608_00148.le_nthMinimalError_of_forall_avgErrorENNReal_ge`: Bakhvalov's
  principle relating worst-case randomized error to infimal average-case deterministic error under
  any sub-probability measure supported on the unit ball of $\ell_p^m$.

## Source correspondence

* `paper4.tex`, Section 1: definitions of $\ell_p^m$,
  deterministic and randomized non-adaptive algorithms, worst-case cardinality, error,
  $n$-th minimal error, $\varepsilon$-complexity, and the sharp noisy-vector estimate
  $\|\vec{x}\|_2 \le m^{1/2 - 1/p}$ for $\|\vec{x}\|_p \le 1$ ($2 \le p < \infty$).
* `paper4.tex`, Section 2: definition of $\mu$-average error and Bakhvalov's lower bound.
* `paper4.tex`, Remark 3.2: exact recovery at $n \ge m$
  (`nthMinimalError_eq_zero_of_le`) and initial error $e^{\mathrm{ran},\mathrm{nonada}}(0) = 1$
  (`nthMinimalError_zero_eq_one`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace Papers.arxiv_2608_00148

/-! ### Finite-dimensional $\ell_p^m$ spaces and canonical embeddings -/

/-- The finite-dimensional sequence space $\ell_p^m$, modeled as $\mathbb{R}^m$ equipped with the
$\ell_p$-norm via `PiLp`. -/
abbrev LpSpace (p : ℝ≥0∞) (m : ℕ) : Type := PiLp p (fun _ : Fin m ↦ ℝ)

private lemma norm_zero_lpSpace (p : ℝ≥0∞) (m : ℕ) : ‖(0 : LpSpace p m)‖ = 0 := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    exact norm_zero
  · have hinv : p.toReal⁻¹ ≠ 0 := inv_ne_zero hp.ne'
    simp [PiLp.norm_eq_sum hp, Real.zero_rpow hp.ne', Real.zero_rpow hinv]

private lemma norm_nonneg_lpSpace (p : ℝ≥0∞) (m : ℕ) (x : LpSpace p m) : 0 ≤ ‖x‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]
    exact Nat.cast_nonneg _
  · let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    exact norm_nonneg x
  · rw [PiLp.norm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _) _

private lemma norm_neg_lpSpace (p : ℝ≥0∞) (m : ℕ) (x : LpSpace p m) : ‖-x‖ = ‖x‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp only [PiLp.norm_eq_card]
    congr 2
    ext i
    simp
  · let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    exact norm_neg x
  · simp only [PiLp.norm_eq_sum hp]
    congr 2
    ext i
    simp

private lemma norm_sub_rev_lpSpace (p : ℝ≥0∞) (m : ℕ) (x y : LpSpace p m) :
    ‖x - y‖ = ‖y - x‖ := by
  rw [← norm_neg_lpSpace p m (x - y), neg_sub]

private lemma norm_apply_le_of_pos {p : ℝ≥0∞} {m : ℕ} (hp : 0 < p) (x : LpSpace p m)
    (i : Fin m) : ‖x i‖ ≤ ‖x‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [PiLp.norm_eq_ciSup]
    exact le_ciSup (Finite.bddAbove_range fun j : Fin m ↦ ‖x j‖) i
  · have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [PiLp.norm_eq_sum hp_real]
    have hsingle : ‖x i‖ ^ p.toReal ≤ ∑ j : Fin m, ‖x j‖ ^ p.toReal :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg (x j)) _) (Finset.mem_univ i)
    calc
      ‖x i‖ = (‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul (norm_nonneg (x i)), mul_one_div_cancel hp_real.ne', Real.rpow_one]
      _ ≤ (∑ j : Fin m, ‖x j‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (x i)) _) hsingle
          (one_div_nonneg.mpr hp_real.le)

private lemma measurable_norm_lpSpace (q : ℝ≥0∞) (m : ℕ) :
    Measurable (fun x : LpSpace q m ↦ ‖x‖) := by
  rcases q.trichotomy with rfl | rfl | hq
  · classical
    have h_eq : (fun x : LpSpace 0 m ↦ ‖x‖) =
        fun x ↦ ∑ i : Fin m, if x i = 0 then (0 : ℝ) else 1 := by
      ext x
      rw [PiLp.norm_eq_card]
      have hset : {i : Fin m | ‖x i‖ ≠ 0}.toFinite.toFinset =
          Finset.univ.filter (fun i : Fin m ↦ x i ≠ 0) := by
        ext i
        by_cases hx : x i = 0 <;> simp [hx]
      rw [hset, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hx : x i = 0 <;> simp [hx]
    rw [h_eq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Measurable.ite ((PiLp.continuous_apply 0 _ i).measurable (measurableSet_singleton 0))
      measurable_const measurable_const
  · let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    exact continuous_norm.measurable
  · have h_cont : Continuous (fun x : LpSpace q m ↦ ‖x‖) := by
      have h_eq : (fun x : LpSpace q m ↦ ‖x‖) =
          fun x ↦ (∑ i : Fin m, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal) := by
        ext x
        exact PiLp.norm_eq_sum hq x
      rw [h_eq]
      refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (one_div_nonneg.mpr hq.le)
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      exact (PiLp.continuous_apply q _ i).norm.rpow_const fun _ ↦ Or.inr hq.le
    exact h_cont.measurable

private lemma measurable_sub_lpSpace (q : ℝ≥0∞) (m : ℕ) :
    Measurable (fun xy : LpSpace q m × LpSpace q m ↦ xy.1 - xy.2) := by
  have h_cont : Continuous (fun xy : LpSpace q m × LpSpace q m ↦ xy.1 - xy.2) := by
    have h_eq : (fun xy : LpSpace q m × LpSpace q m ↦ xy.1 - xy.2) =
        fun xy ↦ WithLp.toLp q (fun i ↦ xy.1 i - xy.2 i) := rfl
    rw [h_eq]
    refine (PiLp.continuous_toLp q _).comp (continuous_pi fun i ↦ ?_)
    exact ((PiLp.continuous_apply q _ i).comp continuous_fst).sub
      ((PiLp.continuous_apply q _ i).comp continuous_snd)
  exact h_cont.measurable

/-- The canonical identity linear map $\ell_p^m \hookrightarrow \ell_q^m$. -/
def lpEmbed (p q : ℝ≥0∞) (m : ℕ) : LpSpace p m →ₗ[ℝ] LpSpace q m :=
  (WithLp.linearEquiv q ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
    (WithLp.linearEquiv p ℝ (Fin m → ℝ)).toLinearMap

/-- Unfolding lemma for `lpEmbed`. -/
theorem lpEmbed_def (p q : ℝ≥0∞) (m : ℕ) :
    lpEmbed p q m =
      (WithLp.linearEquiv q ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
        (WithLp.linearEquiv p ℝ (Fin m → ℝ)).toLinearMap := by
  rfl

@[simp]
theorem ofLp_lpEmbed (p q : ℝ≥0∞) (m : ℕ) (x : LpSpace p m) :
    WithLp.ofLp (lpEmbed p q m x) = WithLp.ofLp x := by
  rfl

@[simp, grind =]
theorem lpEmbed_apply (p q : ℝ≥0∞) (m : ℕ) (x : LpSpace p m) (j : Fin m) :
    lpEmbed p q m x j = x j := by
  rfl

@[simp]
theorem lpEmbed_self (p : ℝ≥0∞) (m : ℕ) : lpEmbed p p m = LinearMap.id := by
  ext x j
  rfl

@[simp]
theorem lpEmbed_comp_lpEmbed (p q r : ℝ≥0∞) (m : ℕ) :
    lpEmbed q r m ∘ₗ lpEmbed p q m = lpEmbed p r m := by
  ext x j
  rfl

@[simp]
theorem lpEmbed_lpEmbed (p q r : ℝ≥0∞) (m : ℕ) (x : LpSpace p m) :
    lpEmbed q r m (lpEmbed p q m x) = lpEmbed p r m x := by
  rfl

/-- Continuity of the canonical embedding $\ell_p^m \hookrightarrow \ell_q^m$. -/
@[fun_prop]
theorem continuous_lpEmbed (p q : ℝ≥0∞) (m : ℕ) : Continuous (lpEmbed p q m) :=
  (PiLp.continuous_toLp q _).comp (PiLp.continuous_ofLp p _)

/-- Borel measurability of the canonical embedding $\ell_p^m \hookrightarrow \ell_q^m$. -/
@[fun_prop]
theorem measurable_lpEmbed (p q : ℝ≥0∞) (m : ℕ) : Measurable (lpEmbed p q m) :=
  (continuous_lpEmbed p q m).measurable

/-- Monotonicity of finite-dimensional $\ell_p$-norms: for $0 < p \le q \le \infty$ and every
$x \in \ell_p^m$, $\|x\|_q \le \|x\|_p$. -/
theorem norm_lpEmbed_le_of_le {p q : ℝ≥0∞} {m : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (x : LpSpace p m) : ‖lpEmbed p q m x‖ ≤ ‖x‖ := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun i ↦ norm_apply_le_of_pos hp x i) (norm_nonneg_lpSpace p m x)
  · have hp_top : p ≠ ⊤ := (hpq.trans_lt hq_top.lt_top).ne
    have hq_pos : 0 < q := hp.trans_le hpq
    have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hq_real : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
    have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    rcases (norm_nonneg_lpSpace p m x).eq_or_lt with hnorm0 | hnorm_pos
    · have hx0 : x = 0 := by
        ext i
        have hi : ‖x i‖ ≤ 0 := (norm_apply_le_of_pos hp x i).trans hnorm0.symm.le
        exact norm_le_zero_iff.mp hi
      rw [hx0, map_zero, norm_zero_lpSpace, norm_zero_lpSpace]
    · have hsum_p : (∑ i : Fin m, ‖x i‖ ^ p.toReal) = ‖x‖ ^ p.toReal := by
        rw [PiLp.norm_eq_sum hp_real x, ← Real.rpow_mul
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
          one_div_mul_cancel hp_real.ne', Real.rpow_one]
      have hdiv_sum : ∑ i : Fin m, (‖x i‖ / ‖x‖) ^ q.toReal ≤ 1 := by
        calc
          ∑ i : Fin m, (‖x i‖ / ‖x‖) ^ q.toReal
            ≤ ∑ i : Fin m, (‖x i‖ / ‖x‖) ^ p.toReal := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact Real.rpow_le_rpow_of_exponent_ge'
                (div_nonneg (norm_nonneg (x i)) hnorm_pos.le)
                (div_le_one_of_le₀ (norm_apply_le_of_pos hp x i) hnorm_pos.le)
                hp_real.le hpq_real
          _ = (∑ i : Fin m, ‖x i‖ ^ p.toReal) / ‖x‖ ^ p.toReal := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact Real.div_rpow (norm_nonneg (x i)) hnorm_pos.le p.toReal
          _ = 1 := by
              rw [hsum_p, div_self (Real.rpow_pos_of_pos hnorm_pos p.toReal).ne']
      have hsum_q : ∑ i : Fin m, ‖x i‖ ^ q.toReal ≤ ‖x‖ ^ q.toReal := by
        have hq_norm_pos : 0 < ‖x‖ ^ q.toReal := Real.rpow_pos_of_pos hnorm_pos q.toReal
        have hdiv_eq : (∑ i : Fin m, ‖x i‖ ^ q.toReal) / ‖x‖ ^ q.toReal =
            ∑ i : Fin m, (‖x i‖ / ‖x‖) ^ q.toReal := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Real.div_rpow (norm_nonneg (x i)) hnorm_pos.le q.toReal).symm
        exact (div_le_one hq_norm_pos).mp (hdiv_eq.trans_le hdiv_sum)
      rw [PiLp.norm_eq_sum hq_real]
      calc
        (∑ i : Fin m, ‖lpEmbed p q m x i‖ ^ q.toReal) ^ (1 / q.toReal)
          = (∑ i : Fin m, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal) := rfl
        _ ≤ (‖x‖ ^ q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum_q (one_div_nonneg.mpr hq_real.le)
        _ = ‖x‖ := by
          rw [← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hq_real.ne', Real.rpow_one]

/-- Sharp $\ell_p^m \hookrightarrow \ell_2^m$ norm inequality in homogeneous form: for
$2 \le p < \infty$ and $x \in \ell_p^m$, $\|x\|_2 \le m^{1/2 - 1/p} \|x\|_p$. -/
theorem norm_lpEmbed_two_le_mul {p : ℝ≥0∞} {m : ℕ} (hp : 2 ≤ p) (hp_top : p ≠ ⊤)
    (x : LpSpace p m) :
    ‖lpEmbed p 2 m x‖ ≤ (m : ℝ) ^ ((1 : ℝ) / 2 - 1 / p.toReal) * ‖x‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, map_zero, norm_zero_lpSpace, norm_zero_lpSpace, mul_zero]
  · have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hp_real : 2 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    have hp_pos : 0 < p.toReal := by linarith
    have hr : 1 ≤ p.toReal / 2 := by linarith
    have hw_nn : ∀ _ ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ (m : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr hm_real.le
    have hw_sum : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by
      simp [mul_inv_cancel₀ hm_real.ne']
    have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ ‖x i‖ ^ (2 : ℝ) :=
      fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _
    have hjensen :=
      Real.arith_mean_le_rpow_mean Finset.univ (fun _ ↦ (m : ℝ)⁻¹) (fun i ↦ ‖x i‖ ^ (2 : ℝ))
        hw_nn hw_sum hz_nn hr
    have hmean_lhs : ∑ i : Fin m, (m : ℝ)⁻¹ * ‖x i‖ ^ (2 : ℝ) =
        (m : ℝ)⁻¹ * ∑ i : Fin m, ‖x i‖ ^ (2 : ℝ) :=
      (Finset.mul_sum Finset.univ _ _).symm
    have hmean_rhs : (∑ i : Fin m, (m : ℝ)⁻¹ * (‖x i‖ ^ (2 : ℝ)) ^ (p.toReal / 2)) ^
        (1 / (p.toReal / 2)) =
        ((m : ℝ)⁻¹) ^ (2 / p.toReal) * ‖x‖ ^ (2 : ℝ) := by
      have hinner : ∑ i : Fin m, (m : ℝ)⁻¹ * (‖x i‖ ^ (2 : ℝ)) ^ (p.toReal / 2) =
          (m : ℝ)⁻¹ * ∑ i : Fin m, ‖x i‖ ^ p.toReal := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (norm_nonneg (x i))]
        congr 1
        ring
      have hexp : 1 / (p.toReal / 2) = 2 / p.toReal := by ring
      rw [hinner, hexp, Real.mul_rpow (inv_nonneg.mpr hm_real.le)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
        PiLp.norm_eq_sum hp_pos x,
        ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _)]
      congr 2
      ring
    rw [hmean_lhs, hmean_rhs] at hjensen
    have hsq : ∑ i : Fin m, ‖x i‖ ^ (2 : ℝ) ≤
        (m : ℝ) ^ (1 - 2 / p.toReal) * ‖x‖ ^ (2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hjensen hm_real.le
      rw [← mul_assoc, mul_inv_cancel₀ hm_real.ne', one_mul, ← mul_assoc] at hmul
      refine hmul.trans_eq ?_
      congr 1
      rw [Real.inv_rpow hm_real.le, ← Real.rpow_neg hm_real.le, sub_eq_add_neg,
        Real.rpow_add hm_real, Real.rpow_one]
    have htwo_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    rw [PiLp.norm_eq_sum htwo_pos]
    simp only [ENNReal.toReal_ofNat, lpEmbed_apply]
    calc
      (∑ i : Fin m, ‖x i‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ ((m : ℝ) ^ (1 - 2 / p.toReal) * ‖x‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsq (by positivity)
      _ = (m : ℝ) ^ ((1 : ℝ) / 2 - 1 / p.toReal) * ‖x‖ := by
          rw [Real.mul_rpow (Real.rpow_nonneg hm_real.le _)
            (Real.rpow_nonneg (norm_nonneg_lpSpace p m x) _),
            ← Real.rpow_mul hm_real.le,
            ← Real.rpow_mul (norm_nonneg_lpSpace p m x)]
          have h1 : (1 - 2 / p.toReal) * ((1 : ℝ) / 2) = (1 : ℝ) / 2 - 1 / p.toReal := by ring
          have h2 : (2 : ℝ) * ((1 : ℝ) / 2) = 1 := by ring
          rw [h1, h2, Real.rpow_one]

/-- Noisy-vector norm bound on the unit ball of $\ell_p^m$: if $2 \le p < \infty$, $m \ge 1$, and
$\|x\|_p \le 1$, then $\|x\|_2 \le m^{1/2 - 1/p}$. -/
theorem norm_lpEmbed_two_le {p : ℝ≥0∞} {m : ℕ} (hp : 2 ≤ p) (hp_top : p ≠ ⊤) (hm : 1 ≤ m)
    {x : LpSpace p m} (hx : ‖x‖ ≤ 1) :
    ‖lpEmbed p 2 m x‖ ≤ (m : ℝ) ^ ((1 : ℝ) / 2 - 1 / p.toReal) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact (norm_lpEmbed_two_le_mul hp hp_top x).trans
    (mul_le_of_le_one_right (Real.rpow_pos_of_pos hm_pos _).le hx)

/-- Sharpness of the $\ell_p^m \hookrightarrow \ell_2^m$ unit-ball bound: for $2 \le p < \infty$
and $m \ge 1$, there exists $x \in \ell_p^m$ with $\|x\|_p = 1$ and
$\|x\|_2 = m^{1/2 - 1/p}$. -/
theorem exists_norm_lpEmbed_two_eq {p : ℝ≥0∞} {m : ℕ} (hp : 2 ≤ p) (hp_top : p ≠ ⊤)
    (hm : 1 ≤ m) :
    ∃ x : LpSpace p m,
      ‖x‖ = 1 ∧ ‖lpEmbed p 2 m x‖ = (m : ℝ) ^ ((1 : ℝ) / 2 - 1 / p.toReal) := by
  let _ : Fact (1 ≤ p) := ⟨le_trans one_le_two hp⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c : ℝ := (m : ℝ) ^ (-(1 / p.toReal))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hm_pos _
  refine ⟨WithLp.toLp p (Function.const (Fin m) c), ?_, ?_⟩
  · rw [PiLp.norm_toLp_const hp_top c]
    simp only [Fintype.card_fin, NNReal.coe_natCast, ENNReal.toReal_div,
      ENNReal.toReal_one, Real.norm_eq_abs, abs_of_pos hc_pos, c]
    rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
  · have h_embed : lpEmbed p 2 m (WithLp.toLp p (Function.const (Fin m) c)) =
        WithLp.toLp 2 (Function.const (Fin m) c) := rfl
    rw [h_embed, PiLp.norm_toLp_const (by simp : (2 : ℝ≥0∞) ≠ ⊤) c]
    simp only [Fintype.card_fin, NNReal.coe_natCast, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos hc_pos, c]
    rw [← Real.rpow_add hm_pos, sub_eq_add_neg]

/-! ### Deterministic non-adaptive algorithms -/

/-- A deterministic non-adaptive algorithm `A = φ ∘ N` of cardinality `n` for approximating
`ℓ_p^m ↪ ℓ_q^m`, consisting of a linear information map `info : ℓ_p^m →ₗ[ℝ] (Fin n → ℝ)` and an
arbitrary reconstruction map `recon : (Fin n → ℝ) → ℓ_q^m` such that the composite algorithm
`x ↦ recon (info x)` is Borel-measurable. -/
@[ext]
structure DetNonadaAlg (p q : ℝ≥0∞) (m n : ℕ) where
  /-- Linear information mapping `N : ℓ_p^m → ℝ^n`. -/
  info : LpSpace p m →ₗ[ℝ] (Fin n → ℝ)
  /-- Reconstruction mapping `φ : ℝ^n → ℓ_q^m`. -/
  recon : (Fin n → ℝ) → LpSpace q m
  /-- Borel measurability of the composite algorithm `x ↦ recon (info x)`. -/
  measurable_comp : Measurable (fun x ↦ recon (info x))

/-- Every linear information map `N : ℓ_p^m →ₗ[ℝ] (Fin n → ℝ)` on the finite-dimensional sequence
space `ℓ_p^m` is Borel-measurable. -/
theorem measurable_linearMap_lpSpace {p : ℝ≥0∞} {m n : ℕ}
    (N : LpSpace p m →ₗ[ℝ] (Fin n → ℝ)) : Measurable N := by
  have h_eq : (N : LpSpace p m → (Fin n → ℝ)) =
      fun x ↦ ∑ j : Fin m, x j • N (PiLp.single p j (1 : ℝ)) := by
    ext x k
    have hx : x = ∑ j : Fin m, x j • PiLp.single p j (1 : ℝ) := by
      refine WithLp.ofLp_injective p (funext fun i ↦ ?_)
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp
    conv_lhs => rw [hx, map_sum]
    simp [Finset.sum_apply]
  rw [h_eq]
  refine Continuous.measurable ?_
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (PiLp.continuous_apply p _ j).smul continuous_const

namespace DetNonadaAlg

/-- Evaluation of a deterministic non-adaptive algorithm $A = \varphi \circ N$ at
$x \in \ell_p^m$. -/
def eval {p q : ℝ≥0∞} {m n : ℕ} (A : DetNonadaAlg p q m n) (x : LpSpace p m) : LpSpace q m :=
  A.recon (A.info x)

/-- Unfolding lemma for `DetNonadaAlg.eval`. -/
theorem eval_def {p q : ℝ≥0∞} {m n : ℕ} (A : DetNonadaAlg p q m n) :
    A.eval = fun x ↦ A.recon (A.info x) := by
  rfl

@[simp, grind =]
theorem eval_apply {p q : ℝ≥0∞} {m n : ℕ} (A : DetNonadaAlg p q m n) (x : LpSpace p m) :
    A.eval x = A.recon (A.info x) := by
  rfl

/-- Borel measurability of `DetNonadaAlg.eval`. -/
@[fun_prop]
theorem measurable_eval {p q : ℝ≥0∞} {m n : ℕ} (A : DetNonadaAlg p q m n) :
    Measurable A.eval :=
  A.measurable_comp

/-- The identically zero deterministic non-adaptive algorithm of cardinality $n$. -/
def zeroAlg (p q : ℝ≥0∞) (m n : ℕ) : DetNonadaAlg p q m n where
  info := 0
  recon := 0
  measurable_comp := measurable_const

@[simp high]
theorem zeroAlg_eval (p q : ℝ≥0∞) (m n : ℕ) (x : LpSpace p m) :
    (zeroAlg p q m n).eval x = 0 := by
  rfl

/-- The constant deterministic non-adaptive algorithm outputting $c \in \ell_q^m$. -/
def constAlg (p q : ℝ≥0∞) (m n : ℕ) (c : LpSpace q m) : DetNonadaAlg p q m n where
  info := 0
  recon := fun _ ↦ c
  measurable_comp := measurable_const

@[simp high]
theorem constAlg_eval (p q : ℝ≥0∞) (m n : ℕ) (c : LpSpace q m) (x : LpSpace p m) :
    (constAlg p q m n c).eval x = c := by
  rfl

/-- The exact-recovery identity algorithm of cardinality $m$ reading all $m$ coordinates. -/
def idAlg (p q : ℝ≥0∞) (m : ℕ) : DetNonadaAlg p q m m where
  info := (WithLp.linearEquiv p ℝ (Fin m → ℝ)).toLinearMap
  recon := WithLp.toLp q
  measurable_comp :=
    (WithLp.measurable_toLp q (Fin m → ℝ)).comp (measurable_linearMap_lpSpace _)

@[simp high]
theorem idAlg_eval {p q : ℝ≥0∞} {m : ℕ} (x : LpSpace p m) :
    (idAlg p q m).eval x = lpEmbed p q m x := by
  rfl

/-- Pads a deterministic non-adaptive algorithm of cardinality $n_1$ with zero information
functionals to obtain an equivalent algorithm of cardinality $n_2 \ge n_1$. -/
def padCard {p q : ℝ≥0∞} {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (A : DetNonadaAlg p q m n₁) :
    DetNonadaAlg p q m n₂ where
  info :=
    { toFun := fun x i ↦ if hi : (i : ℕ) < n₁ then A.info x ⟨i, hi⟩ else 0
      map_add' := fun x y ↦ by
        ext i
        dsimp
        split_ifs with hi
        · simp
        · simp
      map_smul' := fun r x ↦ by
        ext i
        dsimp
        split_ifs with hi
        · simp
        · simp }
  recon := fun z ↦ A.recon (fun j : Fin n₁ ↦ z (Fin.castLE h j))
  measurable_comp := by
    convert A.measurable_comp using 1
    funext x
    dsimp
    congr 1
    ext j
    simp [j.isLt]

@[simp high]
theorem padCard_eval {p q : ℝ≥0∞} {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (A : DetNonadaAlg p q m n₁)
    (x : LpSpace p m) : (A.padCard h).eval x = A.eval x := by
  simp only [padCard, eval_apply, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  ext j
  simp [j.isLt]

end DetNonadaAlg

export DetNonadaAlg (zeroAlg_eval constAlg_eval idAlg_eval padCard_eval)

/-! ### Randomized non-adaptive algorithms, minimal error, and $\varepsilon$-complexity -/

/-- A randomized non-adaptive algorithm `A = (A^ω)_{ω ∈ Ω}` on a probability space `(Ω, Σ, ℙ)`
for approximating `ℓ_p^m ↪ ℓ_q^m`, with measurable cardinality `ω ↦ card ω` and jointly
Borel-measurable evaluation `(ω, x) ↦ (alg ω).eval x`. -/
structure RanNonadaAlg (p q : ℝ≥0∞) (m : ℕ) where
  /-- Underlying sample space `Ω`. -/
  Sample : Type
  /-- Measurable space on `Sample`. -/
  instMeasurableSpace : MeasurableSpace Sample
  /-- Probability measure `ℙ` on `Sample`. -/
  prob : @MeasureTheory.Measure Sample instMeasurableSpace
  /-- Witness that `prob` is a probability measure. -/
  instIsProbabilityMeasure : @MeasureTheory.IsProbabilityMeasure Sample instMeasurableSpace prob
  /-- Realization-wise information cardinality `ω ↦ card A^ω`. -/
  card : Sample → ℕ
  /-- Measurability of `card`. -/
  measurable_card : @Measurable Sample ℕ instMeasurableSpace ⊤ card
  /-- Realization-wise deterministic non-adaptive algorithm `A^ω`. -/
  alg : (ω : Sample) → DetNonadaAlg p q m (card ω)
  /-- Joint Borel measurability of `(ω, x) ↦ (alg ω).eval x` on `Ω × ℓ_p^m`. -/
  measurable_eval : @Measurable (Sample × LpSpace p m) (LpSpace q m)
    (@Prod.instMeasurableSpace Sample (LpSpace p m) instMeasurableSpace inferInstance)
    inferInstance (fun ωx ↦ (alg ωx.1).eval ωx.2)

attribute [instance] RanNonadaAlg.instMeasurableSpace RanNonadaAlg.instIsProbabilityMeasure

namespace RanNonadaAlg

/-- Evaluation of a randomized non-adaptive algorithm at realization $\omega \in \Omega$ and
input $x \in \ell_p^m$. -/
def eval {p q : ℝ≥0∞} {m : ℕ} (A : RanNonadaAlg p q m) (ω : A.Sample) (x : LpSpace p m) :
    LpSpace q m :=
  (A.alg ω).eval x

/-- Unfolding lemma for `RanNonadaAlg.eval`. -/
theorem eval_def {p q : ℝ≥0∞} {m : ℕ} (A : RanNonadaAlg p q m) :
    A.eval = fun ω x ↦ (A.alg ω).eval x := by
  rfl

@[simp, grind =]
theorem eval_apply {p q : ℝ≥0∞} {m : ℕ} (A : RanNonadaAlg p q m) (ω : A.Sample)
    (x : LpSpace p m) : A.eval ω x = (A.alg ω).eval x := by
  rfl

/-- Worst-case information cardinality $\sup_{\omega \in \Omega} \mathrm{card}\, A^\omega$ valued
in $\mathbb{N}_\infty$. -/
def worstCard {p q : ℝ≥0∞} {m : ℕ} (A : RanNonadaAlg p q m) : ℕ∞ :=
  ⨆ ω : A.Sample, (A.card ω : ℕ∞)

/-- Unfolding lemma for `RanNonadaAlg.worstCard`. -/
theorem worstCard_def {p q : ℝ≥0∞} {m : ℕ} (A : RanNonadaAlg p q m) :
    A.worstCard = ⨆ ω : A.Sample, (A.card ω : ℕ∞) := by
  rfl

@[simp, grind =]
theorem worstCard_le_nat_iff {p q : ℝ≥0∞} {m : ℕ} {A : RanNonadaAlg p q m} {n : ℕ} :
    A.worstCard ≤ (n : ℕ∞) ↔ ∀ ω, A.card ω ≤ n := by
  simp [worstCard]

/-- Worst-case expected approximation error
$\sup_{\|x\|_p \le 1} \mathbb{E}\|x - A(x)\|_q$ valued in $[0, \infty]$. -/
def errorENNReal {p q : ℝ≥0∞} {m : ℕ} (A : RanNonadaAlg p q m) : ℝ≥0∞ :=
  ⨆ (x : LpSpace p m) (_ : ‖x‖ ≤ 1),
    ∫⁻ ω, ENNReal.ofReal ‖lpEmbed p q m x - A.eval ω x‖ ∂A.prob

/-- Real-valued worst-case expected approximation error
$e(A, \ell_p^m \hookrightarrow \ell_q^m)$. -/
def error {p q : ℝ≥0∞} {m : ℕ} (A : RanNonadaAlg p q m) : ℝ :=
  A.errorENNReal.toReal

/-- Unfolding lemma for `RanNonadaAlg.errorENNReal`. -/
theorem errorENNReal_def {p q : ℝ≥0∞} {m : ℕ} (A : RanNonadaAlg p q m) :
    A.errorENNReal =
      ⨆ (x : LpSpace p m) (_ : ‖x‖ ≤ 1),
        ∫⁻ ω, ENNReal.ofReal ‖lpEmbed p q m x - A.eval ω x‖ ∂A.prob := by
  rfl

/-- Unfolding lemma for `RanNonadaAlg.error`. -/
theorem error_def {p q : ℝ≥0∞} {m : ℕ} (A : RanNonadaAlg p q m) :
    A.error = A.errorENNReal.toReal := by
  rfl

end RanNonadaAlg

export RanNonadaAlg (worstCard_def worstCard_le_nat_iff errorENNReal_def error_def)

/-- Views a deterministic non-adaptive algorithm of cardinality $n$ as a randomized non-adaptive
algorithm over the trivial one-point probability space. -/
def DetNonadaAlg.toRanNonadaAlg {p q : ℝ≥0∞} {m n : ℕ} (A : DetNonadaAlg p q m n) :
    RanNonadaAlg p q m where
  Sample := Unit
  instMeasurableSpace := inferInstance
  prob := MeasureTheory.Measure.dirac ()
  instIsProbabilityMeasure := inferInstance
  card := fun _ ↦ n
  measurable_card := measurable_const
  alg := fun _ ↦ A
  measurable_eval := A.measurable_eval.comp measurable_snd

@[simp]
theorem toRanNonadaAlg_worstCard {p q : ℝ≥0∞} {m n : ℕ} (A : DetNonadaAlg p q m n) :
    A.toRanNonadaAlg.worstCard = (n : ℕ∞) := by
  simp [RanNonadaAlg.worstCard, DetNonadaAlg.toRanNonadaAlg]

/-- Worst-case error of a deterministic algorithm viewed as a randomized algorithm. -/
theorem toRanNonadaAlg_errorENNReal {p q : ℝ≥0∞} {m n : ℕ} (A : DetNonadaAlg p q m n) :
    A.toRanNonadaAlg.errorENNReal =
      ⨆ (x : LpSpace p m) (_ : ‖x‖ ≤ 1), ENNReal.ofReal ‖lpEmbed p q m x - A.eval x‖ := by
  unfold RanNonadaAlg.errorENNReal
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
  change ∫⁻ _ : Unit, ENNReal.ofReal ‖lpEmbed p q m x - A.eval x‖ ∂MeasureTheory.Measure.dirac () =
    ENNReal.ofReal ‖lpEmbed p q m x - A.eval x‖
  rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

/-- On $\ell_p^m \hookrightarrow \ell_q^m$ with $1 \le p \le q$, the zero algorithm has error at
most $1$. -/
theorem zeroAlg_toRanNonadaAlg_errorENNReal_le_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (m n : ℕ) : (DetNonadaAlg.zeroAlg p q m n).toRanNonadaAlg.errorENNReal ≤ 1 := by
  rw [toRanNonadaAlg_errorENNReal]
  refine iSup₂_le fun x hx ↦ ?_
  rw [DetNonadaAlg.zeroAlg_eval, sub_zero]
  have hle : ‖lpEmbed p q m x‖ ≤ 1 :=
    (norm_lpEmbed_le_of_le (zero_lt_one.trans_le hp) hpq x).trans hx
  simpa using ENNReal.ofReal_le_ofReal hle

/-- The exact-recovery identity algorithm of cardinality $m$ has zero approximation error. -/
@[simp]
theorem idAlg_toRanNonadaAlg_errorENNReal (p q : ℝ≥0∞) (m : ℕ) :
    (DetNonadaAlg.idAlg p q m).toRanNonadaAlg.errorENNReal = 0 := by
  rw [toRanNonadaAlg_errorENNReal]
  simp [norm_zero_lpSpace]

/-- The $n$-th minimal randomized non-adaptive error
$e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)$ valued in $[0, \infty]$. -/
def nthMinimalErrorENNReal (p q : ℝ≥0∞) (m n : ℕ) : ℝ≥0∞ :=
  ⨅ (A : RanNonadaAlg p q m) (_ : A.worstCard ≤ (n : ℕ∞)), A.errorENNReal

/-- Real-valued $n$-th minimal randomized non-adaptive error
$e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)$. -/
def nthMinimalError (p q : ℝ≥0∞) (m n : ℕ) : ℝ :=
  (nthMinimalErrorENNReal p q m n).toReal

/-- Unfolding lemma for `nthMinimalErrorENNReal`. -/
theorem nthMinimalErrorENNReal_def (p q : ℝ≥0∞) (m n : ℕ) :
    nthMinimalErrorENNReal p q m n =
      ⨅ (A : RanNonadaAlg p q m) (_ : A.worstCard ≤ (n : ℕ∞)), A.errorENNReal := by
  rfl

/-- Unfolding lemma for `nthMinimalError`. -/
theorem nthMinimalError_def (p q : ℝ≥0∞) (m n : ℕ) :
    nthMinimalError p q m n = (nthMinimalErrorENNReal p q m n).toReal := by
  rfl

/-- For $1 \le p \le q$, the $n$-th minimal error in $[0, \infty]$ is bounded above by $1$. -/
theorem nthMinimalErrorENNReal_le_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (m n : ℕ) :
    nthMinimalErrorENNReal p q m n ≤ 1 := by
  refine iInf₂_le_of_le (DetNonadaAlg.zeroAlg p q m n).toRanNonadaAlg ?_ ?_
  · simp
  · exact zeroAlg_toRanNonadaAlg_errorENNReal_le_one hp hpq m n

/-- For $1 \le p \le q$, `nthMinimalErrorENNReal p q m n` is finite. -/
theorem nthMinimalErrorENNReal_ne_top {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (m n : ℕ) :
    nthMinimalErrorENNReal p q m n ≠ ⊤ :=
  ((nthMinimalErrorENNReal_le_one hp hpq m n).trans_lt ENNReal.one_lt_top).ne

/-- Round-trip identity `ENNReal.ofReal (nthMinimalError p q m n) = nthMinimalErrorENNReal p q m n`
for $1 \le p \le q$. -/
theorem ofReal_nthMinimalError {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (m n : ℕ) :
    ENNReal.ofReal (nthMinimalError p q m n) = nthMinimalErrorENNReal p q m n :=
  ENNReal.ofReal_toReal (nthMinimalErrorENNReal_ne_top hp hpq m n)

/-- Nonnegativity of `nthMinimalError`. -/
theorem nthMinimalError_nonneg (p q : ℝ≥0∞) (m n : ℕ) : 0 ≤ nthMinimalError p q m n :=
  ENNReal.toReal_nonneg

/-- For $1 \le p \le q$, the $n$-th minimal error is at most $1$. -/
theorem nthMinimalError_le_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (m n : ℕ) :
    nthMinimalError p q m n ≤ 1 := by
  simpa [nthMinimalError] using
    ENNReal.toReal_mono ENNReal.one_ne_top (nthMinimalErrorENNReal_le_one hp hpq m n)

/-- Upper bound criterion for `nthMinimalError` from an explicit randomized algorithm of
worst-case cardinality at most $n$. -/
theorem nthMinimalError_le_of_exists {p q : ℝ≥0∞} {m n : ℕ} {A : RanNonadaAlg p q m} {B : ℝ}
    (hcard : A.worstCard ≤ (n : ℕ∞)) (herr : A.errorENNReal ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    nthMinimalError p q m n ≤ B := by
  have hle : nthMinimalErrorENNReal p q m n ≤ ENNReal.ofReal B :=
    (iInf₂_le A hcard).trans herr
  simpa [nthMinimalError, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Monotonicity of `nthMinimalError`: increasing the information budget $n$ cannot increase the
minimal error. -/
theorem nthMinimalError_antitone {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (m : ℕ) :
    Antitone (nthMinimalError p q m) := by
  intro n₁ n₂ hn
  have hle : nthMinimalErrorENNReal p q m n₂ ≤ nthMinimalErrorENNReal p q m n₁ :=
    le_iInf₂ fun A hA ↦ iInf₂_le A (hA.trans (Nat.cast_le.mpr hn))
  exact ENNReal.toReal_mono (nthMinimalErrorENNReal_ne_top hp hpq m n₁) hle

/-- When the information budget $n$ is at least the ambient dimension $m$, exact recovery gives
zero minimal error. -/
theorem nthMinimalError_eq_zero_of_le {p q : ℝ≥0∞} {m n : ℕ} (hmn : m ≤ n) :
    nthMinimalError p q m n = 0 := by
  have h0 : nthMinimalErrorENNReal p q m n ≤ 0 := by
    refine iInf₂_le_of_le ((DetNonadaAlg.idAlg p q m).padCard hmn).toRanNonadaAlg ?_ ?_
    · simp
    · rw [toRanNonadaAlg_errorENNReal]
      simp [norm_zero_lpSpace]
  simp [nthMinimalError, nonpos_iff_eq_zero.mp h0]

@[simp]
theorem nthMinimalError_self (p q : ℝ≥0∞) (m : ℕ) : nthMinimalError p q m m = 0 :=
  nthMinimalError_eq_zero_of_le le_rfl

/-- Initial randomized non-adaptive error: for $1 \le p \le q$ and $m \ge 1$, algorithms using
zero linear functionals achieve minimal error equal to $1$. -/
theorem nthMinimalError_zero_eq_one {p q : ℝ≥0∞} {m : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hm : 1 ≤ m) : nthMinimalError p q m 0 = 1 := by
  refine le_antisymm (nthMinimalError_le_one hp hpq m 0) ?_
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : Fact (1 ≤ q) := ⟨hp.trans hpq⟩
  have h_one_le : (1 : ℝ≥0∞) ≤ nthMinimalErrorENNReal p q m 0 := by
    refine le_iInf₂ fun A hA ↦ ?_
    have hcard : ∀ ω : A.Sample, A.card ω = 0 := by
      intro ω
      exact Nat.eq_zero_of_le_zero (worstCard_le_nat_iff.mp hA ω)
    have heval_const : ∀ (ω : A.Sample) (x : LpSpace p m), A.eval ω x = A.eval ω 0 := by
      intro ω x
      simp only [RanNonadaAlg.eval_apply, DetNonadaAlg.eval_apply]
      congr 1
      ext i
      exact (Nat.not_lt_zero i.1 (hcard ω ▸ i.2)).elim
    let i₀ : Fin m := ⟨0, hm⟩
    let x₀ : LpSpace p m := PiLp.single p i₀ (1 : ℝ)
    have hx₀_norm : ‖x₀‖ ≤ 1 := by
      simp [x₀]
    have hnx₀_norm : ‖-x₀‖ ≤ 1 := by
      simp [x₀]
    have hembed_x₀ : lpEmbed p q m x₀ = PiLp.single q i₀ (1 : ℝ) := by
      ext j
      simp [x₀, PiLp.single_apply]
    have htwo_norm : ‖lpEmbed p q m x₀ - lpEmbed p q m (-x₀)‖ = 2 := by
      rw [map_neg, sub_neg_eq_add, hembed_x₀, ← PiLp.single_add, PiLp.norm_single]
      norm_num
    have hmeas_x : ∀ x : LpSpace p m,
        Measurable (fun ω : A.Sample ↦ ENNReal.ofReal ‖lpEmbed p q m x - A.eval ω x‖) := by
      intro x
      have h_eval_ω : Measurable (fun ω : A.Sample ↦ A.eval ω x) :=
        A.measurable_eval.comp (measurable_id.prodMk measurable_const)
      exact ENNReal.measurable_ofReal.comp
        (((continuous_const.sub continuous_id).norm).measurable.comp h_eval_ω)
    have hpt : ∀ ω : A.Sample,
        (2 : ℝ≥0∞) ≤
          ENNReal.ofReal ‖lpEmbed p q m x₀ - A.eval ω x₀‖ +
            ENNReal.ofReal ‖lpEmbed p q m (-x₀) - A.eval ω (-x₀)‖ := by
      intro ω
      have htri : (2 : ℝ) ≤
          ‖lpEmbed p q m x₀ - A.eval ω x₀‖ + ‖lpEmbed p q m (-x₀) - A.eval ω (-x₀)‖ := by
        rw [heval_const ω x₀, heval_const ω (-x₀),
          norm_sub_rev (lpEmbed p q m (-x₀)) (A.eval ω 0), ← htwo_norm]
        exact norm_sub_le_norm_sub_add_norm_sub (lpEmbed p q m x₀) (A.eval ω 0)
          (lpEmbed p q m (-x₀))
      calc
        (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        _ ≤ ENNReal.ofReal
            (‖lpEmbed p q m x₀ - A.eval ω x₀‖ + ‖lpEmbed p q m (-x₀) - A.eval ω (-x₀)‖) :=
          ENNReal.ofReal_le_ofReal htri
        _ = ENNReal.ofReal ‖lpEmbed p q m x₀ - A.eval ω x₀‖ +
            ENNReal.ofReal ‖lpEmbed p q m (-x₀) - A.eval ω (-x₀)‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    have hint : (2 : ℝ≥0∞) ≤ A.errorENNReal + A.errorENNReal := by
      calc
        (2 : ℝ≥0∞) = ∫⁻ _ : A.Sample, (2 : ℝ≥0∞) ∂A.prob := by simp
        _ ≤ ∫⁻ ω, (ENNReal.ofReal ‖lpEmbed p q m x₀ - A.eval ω x₀‖ +
              ENNReal.ofReal ‖lpEmbed p q m (-x₀) - A.eval ω (-x₀)‖) ∂A.prob :=
          MeasureTheory.lintegral_mono hpt
        _ = (∫⁻ ω, ENNReal.ofReal ‖lpEmbed p q m x₀ - A.eval ω x₀‖ ∂A.prob) +
              (∫⁻ ω, ENNReal.ofReal ‖lpEmbed p q m (-x₀) - A.eval ω (-x₀)‖ ∂A.prob) :=
          MeasureTheory.lintegral_add_left (hmeas_x x₀) _
        _ ≤ A.errorENNReal + A.errorENNReal :=
          add_le_add (le_iSup₂ (f := fun x (_ : ‖x‖ ≤ 1) ↦
              ∫⁻ ω, ENNReal.ofReal ‖lpEmbed p q m x - A.eval ω x‖ ∂A.prob) x₀ hx₀_norm)
            (le_iSup₂ (f := fun x (_ : ‖x‖ ≤ 1) ↦
              ∫⁻ ω, ENNReal.ofReal ‖lpEmbed p q m x - A.eval ω x‖ ∂A.prob) (-x₀) hnx₀_norm)
    by_contra! hlt
    lift A.errorENNReal to ℝ≥0 using (hlt.trans ENNReal.one_lt_top).ne with r
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hlt
    have hr2 : (2 : ℝ) ≤ (r : ℝ) + r := by exact_mod_cast hint
    linarith
  simpa [nthMinimalError] using
    ENNReal.toReal_mono (nthMinimalErrorENNReal_ne_top hp hpq m 0) h_one_le

/-- Randomized non-adaptive $\varepsilon$-complexity
$n^{\mathrm{ran},\mathrm{nonada}}(\varepsilon, \ell_p^m \hookrightarrow \ell_q^m)$ valued in
$\mathbb{N}_\infty$. -/
def epsComplexityENat (p q : ℝ≥0∞) (m : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (A : RanNonadaAlg p q m) (_ : A.errorENNReal ≤ ENNReal.ofReal ε), A.worstCard

/-- Natural-number-valued randomized non-adaptive $\varepsilon$-complexity
$n^{\mathrm{ran},\mathrm{nonada}}(\varepsilon, \ell_p^m \hookrightarrow \ell_q^m)$. -/
def epsComplexity (p q : ℝ≥0∞) (m : ℕ) (ε : ℝ) : ℕ :=
  (epsComplexityENat p q m ε).toNat

/-- Unfolding lemma for `epsComplexityENat`. -/
theorem epsComplexityENat_def (p q : ℝ≥0∞) (m : ℕ) (ε : ℝ) :
    epsComplexityENat p q m ε =
      ⨅ (A : RanNonadaAlg p q m) (_ : A.errorENNReal ≤ ENNReal.ofReal ε), A.worstCard := by
  rfl

/-- Unfolding lemma for `epsComplexity`. -/
theorem epsComplexity_def (p q : ℝ≥0∞) (m : ℕ) (ε : ℝ) :
    epsComplexity p q m ε = (epsComplexityENat p q m ε).toNat := by
  rfl

/-- The $\varepsilon$-complexity in $\mathbb{N}_\infty$ never exceeds the ambient dimension $m$. -/
theorem epsComplexityENat_le_dim (p q : ℝ≥0∞) (m : ℕ) (ε : ℝ) :
    epsComplexityENat p q m ε ≤ (m : ℕ∞) := by
  refine iInf₂_le_of_le (DetNonadaAlg.idAlg p q m).toRanNonadaAlg ?_ ?_
  · simp
  · simp

/-- `epsComplexityENat` is always finite. -/
theorem epsComplexityENat_ne_top (p q : ℝ≥0∞) (m : ℕ) (ε : ℝ) :
    epsComplexityENat p q m ε ≠ ⊤ :=
  ((epsComplexityENat_le_dim p q m ε).trans_lt (ENat.natCast_lt_top m)).ne

/-- Coercion round-trip `(epsComplexity p q m ε : ℕ∞) = epsComplexityENat p q m ε`. -/
theorem coe_epsComplexity (p q : ℝ≥0∞) (m : ℕ) (ε : ℝ) :
    (epsComplexity p q m ε : ℕ∞) = epsComplexityENat p q m ε :=
  ENat.natCast_toNat (epsComplexityENat_ne_top p q m ε)

/-- The $\varepsilon$-complexity never exceeds the ambient dimension $m$. -/
theorem epsComplexity_le_dim (p q : ℝ≥0∞) (m : ℕ) (ε : ℝ) :
    epsComplexity p q m ε ≤ m :=
  Nat.cast_le (α := ℕ∞).mp ((coe_epsComplexity p q m ε).trans_le (epsComplexityENat_le_dim p q m ε))

/-- Upper bound criterion for `epsComplexity` from an explicit randomized algorithm of worst-case
cardinality at most $n$ and error at most $\varepsilon$. -/
theorem epsComplexity_le_of_exists {p q : ℝ≥0∞} {m : ℕ} {A : RanNonadaAlg p q m} {n : ℕ} {ε : ℝ}
    (hcard : A.worstCard ≤ (n : ℕ∞)) (herr : A.errorENNReal ≤ ENNReal.ofReal ε) :
    epsComplexity p q m ε ≤ n := by
  have hle : epsComplexityENat p q m ε ≤ (n : ℕ∞) :=
    (iInf₂_le A herr).trans hcard
  exact Nat.cast_le (α := ℕ∞).mp ((coe_epsComplexity p q m ε).trans_le hle)

/-- Duality between minimal error and $\varepsilon$-complexity: if $0 \le \varepsilon$ is strictly
smaller than the $n$-th minimal error, then any algorithm achieving error at most $\varepsilon$ has
worst-case cardinality strictly larger than $n$. -/
theorem lt_epsComplexity_of_lt_nthMinimalError {p q : ℝ≥0∞} {m n : ℕ} {ε : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hε : 0 ≤ ε) (h : ε < nthMinimalError p q m n) :
    n < epsComplexity p q m ε := by
  have h_enn : ENNReal.ofReal ε < nthMinimalErrorENNReal p q m n := by
    rw [← ofReal_nthMinimalError hp hpq m n]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε).mpr h
  have h_enat : ((n + 1 : ℕ) : ℕ∞) ≤ epsComplexityENat p q m ε := by
    refine le_iInf₂ fun A herr ↦ ?_
    by_contra! hlt
    have hcard_le : A.worstCard ≤ (n : ℕ∞) := by
      have hne_top : A.worstCard ≠ ⊤ := (hlt.trans_le le_top).ne
      rw [← ENat.natCast_toNat hne_top] at hlt ⊢
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))
    have hcontr : nthMinimalErrorENNReal p q m n ≤ ENNReal.ofReal ε :=
      (iInf₂_le A hcard_le).trans herr
    exact (h_enn.trans_le hcontr).false
  rw [← coe_epsComplexity] at h_enat
  exact Nat.succ_le_iff.mp (Nat.cast_le.mp h_enat)

/-! ### $\mu$-average error and Bakhvalov's principle -/

/-- The $\mu$-average error $\int \|A(x) - x\|_q \, d\mu(x)$ of a deterministic non-adaptive
algorithm $A$, valued in $[0, \infty]$. -/
def avgErrorENNReal {p q : ℝ≥0∞} {m n : ℕ} (μ : MeasureTheory.Measure (LpSpace p m))
    (A : DetNonadaAlg p q m n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ‖A.eval x - lpEmbed p q m x‖ ∂μ

/-- Real-valued $\mu$-average error $e^\mu(A, \ell_p^m \hookrightarrow \ell_q^m)$ of a
deterministic non-adaptive algorithm $A$. -/
def avgError {p q : ℝ≥0∞} {m n : ℕ} (μ : MeasureTheory.Measure (LpSpace p m))
    (A : DetNonadaAlg p q m n) : ℝ :=
  (avgErrorENNReal μ A).toReal

/-- Unfolding lemma for `avgErrorENNReal`. -/
theorem avgErrorENNReal_def {p q : ℝ≥0∞} {m n : ℕ} (μ : MeasureTheory.Measure (LpSpace p m))
    (A : DetNonadaAlg p q m n) :
    avgErrorENNReal μ A = ∫⁻ x, ENNReal.ofReal ‖A.eval x - lpEmbed p q m x‖ ∂μ := by
  rfl

/-- Unfolding lemma for `avgError`. -/
theorem avgError_def {p q : ℝ≥0∞} {m n : ℕ} (μ : MeasureTheory.Measure (LpSpace p m))
    (A : DetNonadaAlg p q m n) : avgError μ A = (avgErrorENNReal μ A).toReal := by
  rfl

/-- When $x \mapsto \|A(x) - x\|_q$ is $\mu$-integrable, `avgError μ A` coincides with the Bochner
integral $\int \|A(x) - x\|_q \, d\mu(x)$. -/
theorem avgError_eq_integral {p q : ℝ≥0∞} {m n : ℕ} {μ : MeasureTheory.Measure (LpSpace p m)}
    {A : DetNonadaAlg p q m n}
    (hint : MeasureTheory.Integrable (fun x ↦ ‖A.eval x - lpEmbed p q m x‖) μ) :
    avgError μ A = ∫ x, ‖A.eval x - lpEmbed p q m x‖ ∂μ :=
  (MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ norm_nonneg_lpSpace q m (A.eval x - lpEmbed p q m x))
    hint.aestronglyMeasurable).symm

@[simp]
theorem avgErrorENNReal_padCard {p q : ℝ≥0∞} {m n₁ n₂ : ℕ}
    (μ : MeasureTheory.Measure (LpSpace p m)) (h : n₁ ≤ n₂) (A : DetNonadaAlg p q m n₁) :
    avgErrorENNReal μ (A.padCard h) = avgErrorENNReal μ A := by
  simp [avgErrorENNReal]

@[simp]
theorem avgError_padCard {p q : ℝ≥0∞} {m n₁ n₂ : ℕ}
    (μ : MeasureTheory.Measure (LpSpace p m)) (h : n₁ ≤ n₂) (A : DetNonadaAlg p q m n₁) :
    avgError μ (A.padCard h) = avgError μ A := by
  simp [avgError]

/-- Bakhvalov's principle in $[0, \infty]$: for any sub-probability measure $\mu$ on $\ell_p^m$
concentrated on the unit ball $\{x \in \ell_p^m \mid \|x\|_p \le 1\}$, the infimum of the
$\mu$-average error over deterministic non-adaptive algorithms of cardinality $n$ is at most the
$n$-th minimal randomized non-adaptive error. -/
theorem bakhvalov_lower_bound_ennreal {p q : ℝ≥0∞} {m n : ℕ}
    (μ : MeasureTheory.Measure (LpSpace p m)) (hμ_le : μ Set.univ ≤ 1)
    (hμ_supp : μ {x : LpSpace p m | 1 < ‖x‖} = 0) :
    (⨅ A : DetNonadaAlg p q m n, avgErrorENNReal μ A) ≤ nthMinimalErrorENNReal p q m n := by
  refine le_iInf₂ fun R hR ↦ ?_
  have hcard : ∀ ω : R.Sample, R.card ω ≤ n := worstCard_le_nat_iff.mp hR
  let _ : MeasureTheory.IsFiniteMeasure μ := ⟨hμ_le.trans_lt ENNReal.one_lt_top⟩
  let F : R.Sample → LpSpace p m → ℝ≥0∞ :=
    fun ω x ↦ ENNReal.ofReal ‖R.eval ω x - lpEmbed p q m x‖
  have hF_meas : Measurable (Function.uncurry F) := by
    refine ENNReal.measurable_ofReal.comp ((measurable_norm_lpSpace q m).comp ?_)
    exact (measurable_sub_lpSpace q m).comp
      (R.measurable_eval.prodMk ((measurable_lpEmbed p q m).comp measurable_snd))
  have h_lhs : (⨅ A : DetNonadaAlg p q m n, avgErrorENNReal μ A) ≤
      ∫⁻ ω, ∫⁻ x, F ω x ∂μ ∂R.prob := by
    calc
      (⨅ A : DetNonadaAlg p q m n, avgErrorENNReal μ A)
        = ∫⁻ _ : R.Sample, (⨅ A : DetNonadaAlg p q m n, avgErrorENNReal μ A) ∂R.prob := by simp
      _ ≤ ∫⁻ ω, avgErrorENNReal μ ((R.alg ω).padCard (hcard ω)) ∂R.prob :=
          MeasureTheory.lintegral_mono fun ω ↦ iInf_le _ ((R.alg ω).padCard (hcard ω))
      _ = ∫⁻ ω, ∫⁻ x, F ω x ∂μ ∂R.prob := by
          refine MeasureTheory.lintegral_congr fun ω ↦ ?_
          rw [avgErrorENNReal_padCard]
          rfl
  have h_ae : ∀ᵐ x ∂μ, (∫⁻ ω, F ω x ∂R.prob) ≤ R.errorENNReal := by
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hμ_supp
    by_contra hx_not
    have hx_le : ‖x‖ ≤ 1 := le_of_not_gt hx_not
    refine hx ?_
    have h_eq : (∫⁻ ω, F ω x ∂R.prob) =
        ∫⁻ ω, ENNReal.ofReal ‖lpEmbed p q m x - R.eval ω x‖ ∂R.prob := by
      refine MeasureTheory.lintegral_congr fun ω ↦ ?_
      simp [F, norm_sub_rev_lpSpace]
    rw [h_eq]
    exact le_iSup₂
      (f := fun y (_ : ‖y‖ ≤ 1) ↦ ∫⁻ ω, ENNReal.ofReal ‖lpEmbed p q m y - R.eval ω y‖ ∂R.prob)
      x hx_le
  calc
    (⨅ A : DetNonadaAlg p q m n, avgErrorENNReal μ A)
      ≤ ∫⁻ ω, ∫⁻ x, F ω x ∂μ ∂R.prob := h_lhs
    _ = ∫⁻ x, ∫⁻ ω, F ω x ∂R.prob ∂μ :=
        MeasureTheory.lintegral_lintegral_swap hF_meas.aemeasurable
    _ ≤ ∫⁻ _ : LpSpace p m, R.errorENNReal ∂μ := MeasureTheory.lintegral_mono_ae h_ae
    _ = R.errorENNReal * μ Set.univ := MeasureTheory.lintegral_const R.errorENNReal
    _ ≤ R.errorENNReal * 1 := mul_le_mul_right hμ_le R.errorENNReal
    _ = R.errorENNReal := mul_one R.errorENNReal

/-- Real-valued Bakhvalov lower bound: for $1 \le p \le q$ and any sub-probability measure $\mu$
on $\ell_p^m$ concentrated on the unit ball, the real-valued infimum of the $\mu$-average error
over deterministic non-adaptive algorithms of cardinality $n$ is at most
`nthMinimalError p q m n`. -/
theorem bakhvalov_lower_bound {p q : ℝ≥0∞} {m n : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (μ : MeasureTheory.Measure (LpSpace p m)) (hμ_le : μ Set.univ ≤ 1)
    (hμ_supp : μ {x : LpSpace p m | 1 < ‖x‖} = 0) :
    (⨅ A : DetNonadaAlg p q m n, avgErrorENNReal μ A).toReal ≤ nthMinimalError p q m n :=
  ENNReal.toReal_mono (nthMinimalErrorENNReal_ne_top hp hpq m n)
    (bakhvalov_lower_bound_ennreal μ hμ_le hμ_supp)

/-- Uniform average-error lower bound criterion for `nthMinimalError`: if $1 \le p \le q$, $\mu$
is a sub-probability measure supported on the unit ball of $\ell_p^m$, and every deterministic
non-adaptive algorithm of cardinality $n$ has $\mu$-average error at least $c$, then
$c \le \text{nthMinimalError } p\,q\,m\,n$. -/
theorem le_nthMinimalError_of_forall_avgErrorENNReal_ge {p q : ℝ≥0∞} {m n : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (μ : MeasureTheory.Measure (LpSpace p m))
    (hμ_le : μ Set.univ ≤ 1) (hμ_supp : μ {x : LpSpace p m | 1 < ‖x‖} = 0) {c : ℝ}
    (h : ∀ A : DetNonadaAlg p q m n, ENNReal.ofReal c ≤ avgErrorENNReal μ A) :
    c ≤ nthMinimalError p q m n := by
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (nthMinimalError_nonneg p q m n)
  · have h_le : ENNReal.ofReal c ≤ nthMinimalErrorENNReal p q m n :=
      (le_iInf h).trans (bakhvalov_lower_bound_ennreal μ hμ_le hμ_supp)
    simpa [nthMinimalError, ENNReal.toReal_ofReal hc.le] using
      ENNReal.toReal_mono (nthMinimalErrorENNReal_ne_top hp hpq m n) h_le

end Papers.arxiv_2608_00148
