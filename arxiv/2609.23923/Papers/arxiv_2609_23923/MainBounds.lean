module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.FiniteMeasure
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Geometry
public import Papers.arxiv_2609_23923.Bathtub
public import Papers.arxiv_2609_23923.Constants

import Papers.arxiv_2609_23923.Envelope
import Papers.arxiv_2609_23923.VariationalClosure

/-!
# Universal Improved Individual Berezin–Li–Yau Eigenvalue Bounds

This module assembles the main volume-only eigenvalue lower bounds for the Dirichlet Laplacian on
arbitrary open subsets $\Omega \subseteq \mathbb{R}^n$ of finite positive Lebesgue measure,
completing the spectral formalization of Yifan Wang and Hehu Xie, *"Improved leading coefficient in
the individual Berezin–Li–Yau bound via energy orthogonality"* (`arXiv:2609.23923`).

Combining the existence of a complete $L^2(\Omega)$-orthonormal basis of weak Dirichlet
eigenfunctions in $W^{1,2}_0(\Omega)$ realizing the Courant–Fischer variational eigenvalues
`TauCeti.PDE.dirichletVariationalEigenvalue`, the Plancherel mass and Dirichlet-energy moment
identities, the energy-orthogonality radial frequency cap from `Papers.arxiv_2609_23923.Envelope`,
and the radial-envelope bathtub closure from `Papers.arxiv_2609_23923.VariationalClosure`, we
prove:

1. **Spectral sum upper bound and classical Berezin–Li–Yau inequalities ($n \ge 1$)**:
   $\sum_{j=1}^k \lambda_j(\Omega) \le k \lambda_k(\Omega)$, the classical sum bound
   $\sum_{j=1}^k \lambda_j(\Omega) \ge \frac{n}{n+2} C_n |\Omega|^{-2/n} k^{1+2/n}$, and its direct
   individual consequence $\lambda_k(\Omega) \ge \frac{n}{n+2} C_n |\Omega|^{-2/n} k^{2/n}$.
2. **Higher-dimensional universal improvement ($n \ge 3$)**:
   $\lambda_k(\Omega) \ge c_n C_n |\Omega|^{-2/n} k^{2/n}$ for all $k \ge 1$, with
   $\frac{n}{n+2} < c_n < 1$.
3. **Critical two-dimensional universal improvement ($n = 2$)**:
   $\lambda_k(\Omega) \ge c_2 \frac{4\pi k}{|\Omega|}$ for all $k \ge 1$, with
   $c_2 = 0.5383068077\ldots \in (1/2, 1)$ and relative gain exceeding $7.66\%$.
4. **Unified estimate across all $n \ge 2$, strict improvement, and `Set` interface**:
   the unified bound $\lambda_k(\Omega) \ge c_n C_n |\Omega|^{-2/n} k^{2/n}$, the strict chain
   separating it from the classical individual Berezin–Li–Yau bound on every admissible domain, and
   convenience `IsOpen` set-level corollaries.
5. **Concrete intended-domain and unbounded finite-measure domain witnesses**:
   explicit non-vacuity and ground-state verification on the unit cube $(0, 1)^n$, together with
   unbounded finite-measure shrinking-balls witnesses demonstrating that neither boundedness nor
   boundary regularity is needed.

## Main declarations

* **Classical Berezin–Li–Yau sum and individual bounds ($n \ge 1$)**:
  * `Papers.arxiv_2609_23923.sum_dirichletVariationalEigenvalue_le_mul`
  * `Papers.arxiv_2609_23923.berezin_li_yau_eigenvalue_sum_bound`
  * `Papers.arxiv_2609_23923.berezin_li_yau_individual_bound`
* **Higher-dimensional main bound ($n \ge 3$)**:
  * `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ge_highDim`
  * `Papers.arxiv_2609_23923.universal_improvement_high_dimensions`
* **Two-dimensional main bound ($n = 2$)**:
  * `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ge_twoDim`
  * `Papers.arxiv_2609_23923.universal_improvement_two_dimensions`
* **Unified main bound ($n \ge 2$), strict comparison, and `Set` corollary**:
  * `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ge_improved_li_yau`
  * `Papers.arxiv_2609_23923.strict_lt_improved_li_yau_individual_bound`
  * `Papers.arxiv_2609_23923.universal_improvement_all_dimensions`
  * `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ofSet_ge_improved_li_yau`
* **Intended-domain and unbounded-domain witnesses**:
  * `Papers.arxiv_2609_23923.unitCube_improved_li_yau_witness`
  * `Papers.arxiv_2609_23923.unboundedDomain_improved_li_yau_witness`
  * `Papers.arxiv_2609_23923.unboundedDomain_twoDim_improved_li_yau_witness`

## Source correspondence

Corresponds to `arXiv:2609.23923v1`:
* Eq. (4.9): `Papers.arxiv_2609_23923.sum_dirichletVariationalEigenvalue_le_mul`.
* Eq. (1.3) and Remark 3.2:
  `Papers.arxiv_2609_23923.berezin_li_yau_eigenvalue_sum_bound`.
* Eq. (1.4): `Papers.arxiv_2609_23923.berezin_li_yau_individual_bound`.
* Theorem 4.1, Eq. (4.4), and Eq. (4.5):
  `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ge_highDim` and
  `Papers.arxiv_2609_23923.universal_improvement_high_dimensions`.
* Theorem 4.2 and Eq. (4.13):
  `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ge_twoDim` and
  `Papers.arxiv_2609_23923.universal_improvement_two_dimensions`.
* Eq. (1.5) and Section 5:
  `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ge_improved_li_yau`,
  `Papers.arxiv_2609_23923.strict_lt_improved_li_yau_individual_bound`,
  `Papers.arxiv_2609_23923.universal_improvement_all_dimensions`, and
  `Papers.arxiv_2609_23923.dirichletVariationalEigenvalue_ofSet_ge_improved_li_yau`.
-/

public section

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal

namespace Papers.arxiv_2609_23923

/-! ### Spectral Sum Upper Bound and Classical Berezin–Li–Yau Inequalities -/

section ClassicalBerezinLiYau

private lemma measureReal_pos_of_pos_of_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hpos : 0 < μ s) (hfin : μ s < ∞) : 0 < μ.real s := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

/-- Monotonicity upper bound for the partial sum of variational Dirichlet eigenvalues on any
nonempty open set $\Omega \subseteq \mathbb{R}^n$:
$$\sum_{j=1}^k \lambda_j(\Omega) \le k \lambda_k(\Omega).$$ -/
theorem sum_dirichletVariationalEigenvalue_le_mul {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Omega j) ≤
      (k : ℝ) * dirichletVariationalEigenvalue Omega k := by
  calc
    (∑ j ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Omega j)
      ≤ ∑ _j ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Omega k :=
        Finset.sum_le_sum fun j hj ↦
          dirichletVariationalEigenvalue_mono hne (Finset.mem_Icc.mp hj).2
    _ = (k : ℝ) * dirichletVariationalEigenvalue Omega k := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- **Classical Berezin–Li–Yau eigenvalue sum inequality**: for $n \ge 1$, any open set
$\Omega \subseteq \mathbb{R}^n$ of finite positive Lebesgue measure, and every $k \in \mathbb{N}$,
$$\frac{n}{n + 2} C_n |\Omega|^{-2/n} k^{1 + 2/n}
  \le \sum_{j=1}^k \lambda_j(\Omega).$$ -/
theorem berezin_li_yau_eigenvalue_sum_bound {n : ℕ} (hn : 1 ≤ n)
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) < ∞) (k : ℕ) :
    ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
          (-(2 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ (1 + (2 : ℝ) / (n : ℝ)) ≤
      ∑ j ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Omega j := by
  have hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    nonempty_of_measure_ne_zero hpos.ne'
  have hV_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _) :=
    measureReal_pos_of_pos_of_lt_top hpos hfin
  obtain ⟨φ, hφ⟩ := exists_isDirichletEigenbasis hn hne hfin.ne
  rw [← integral_norm_sq_mul_fourierSpectralDensity hfin.ne hφ k]
  exact berezin_li_yau_second_moment_bound hn hV_pos (Nat.cast_nonneg k)
    (integrable_fourierSpectralDensity hfin.ne φ k)
    (integrable_norm_sq_mul_fourierSpectralDensity hfin.ne φ k)
    (Filter.Eventually.of_forall fun ξ ↦
      ⟨fourierSpectralDensity_nonneg φ k ξ, fourierSpectralDensity_le_const hfin.ne hφ k ξ⟩)
    (integral_fourierSpectralDensity hfin.ne hφ k)

/-- **Classical individual Berezin–Li–Yau eigenvalue lower bound**: for $n \ge 1$, any open set
$\Omega \subseteq \mathbb{R}^n$ of finite positive Lebesgue measure, and every $k \ge 1$,
$$\frac{n}{n + 2} C_n |\Omega|^{-2/n} k^{2/n} \le \lambda_k(\Omega).$$ -/
theorem berezin_li_yau_individual_bound {n : ℕ} (hn : 1 ≤ n)
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) < ∞) {k : ℕ} (hk : 1 ≤ k) :
    ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
          (-(2 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
      dirichletVariationalEigenvalue Omega k := by
  have hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    nonempty_of_measure_ne_zero hpos.ne'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcomb := (berezin_li_yau_eigenvalue_sum_bound hn Omega hpos hfin k).trans
    (sum_dirichletVariationalEigenvalue_le_mul Omega hne k)
  rw [Real.rpow_one_add' hk_pos.le (by positivity)] at hcomb
  have hrew : ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
          (-(2 : ℝ) / (n : ℝ)) *
        ((k : ℝ) * (k : ℝ) ^ ((2 : ℝ) / (n : ℝ))) =
      (k : ℝ) * (((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
          (-(2 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ))) := by
    ring
  rw [hrew] at hcomb
  exact le_of_mul_le_mul_left hcomb hk_pos

end ClassicalBerezinLiYau

/-! ### Universal Improvement in Higher Dimensions (`n ≥ 3`) -/

section HigherDimensions

/-- **Improved individual Berezin–Li–Yau bound in higher dimensions**: for $n \ge 3$, any open set
$\Omega \subseteq \mathbb{R}^n$ of finite positive Lebesgue measure, and every $k \ge 1$,
$$c_n C_n |\Omega|^{-2/n} k^{2/n} \le \lambda_k(\Omega).$$ -/
theorem dirichletVariationalEigenvalue_ge_highDim {n : ℕ} (hn : 3 ≤ n)
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) < ∞)
    {k : ℕ} (hk : 1 ≤ k) :
    highDimCoeff n * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
          (-(2 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
      dirichletVariationalEigenvalue Omega k := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    nonempty_of_measure_ne_zero hpos.ne'
  have hV_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _) :=
    measureReal_pos_of_pos_of_lt_top hpos hfin
  have hL_pos : 0 < dirichletVariationalEigenvalue Omega k :=
    dirichletVariationalEigenvalue_pos_of_measure_ne_top hne hfin.ne hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨φ, hφ⟩ := exists_isDirichletEigenbasis hn1 hne hfin.ne
  exact highDim_variational_closure hn hV_pos hL_pos hk_pos
    (integrable_fourierSpectralDensity hfin.ne φ k)
    (integrable_norm_sq_mul_fourierSpectralDensity hfin.ne φ k)
    ((ae_fourierSpectralDensity_le_radialFrequencyEnvelope hn1 hne hfin.ne hφ hk).mono fun ξ hξ ↦
      ⟨fourierSpectralDensity_nonneg φ k ξ, hξ⟩)
    (integral_fourierSpectralDensity hfin.ne hφ k)
    ((integral_norm_sq_mul_fourierSpectralDensity hfin.ne hφ k).trans_le
      (sum_dirichletVariationalEigenvalue_le_mul Omega hne k))

/-- **Universal improvement in higher dimensions**: for $n \ge 3$ and any open set
$\Omega \subseteq \mathbb{R}^n$ of finite positive Lebesgue measure, every variational Dirichlet
eigenvalue $\lambda_k(\Omega)$ ($k \ge 1$) satisfies
$c_n C_n |\Omega|^{-2/n} k^{2/n} \le \lambda_k(\Omega)$, where the dimension-only constant $c_n$
satisfies $\frac{n}{n + 2} < c_n < 1$. -/
theorem universal_improvement_high_dimensions {n : ℕ} (hn : 3 ≤ n)
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) < ∞) :
    (∀ {k : ℕ}, 1 ≤ k →
      highDimCoeff n * weylConstant n *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
            (-(2 : ℝ) / (n : ℝ)) *
          (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
        dirichletVariationalEigenvalue Omega k) ∧
      ((n : ℝ) / ((n : ℝ) + 2) < highDimCoeff n ∧ highDimCoeff n < 1) :=
  ⟨fun hk ↦ dirichletVariationalEigenvalue_ge_highDim hn Omega hpos hfin hk,
    highDimCoeff_mem_Ioo hn⟩

end HigherDimensions

/-! ### Universal Improvement in Dimension Two (`n = 2`) -/

section DimensionTwo

/-- **Improved individual Berezin–Li–Yau bound in dimension two**: for any open set
$\Omega \subseteq \mathbb{R}^2$ of finite positive Lebesgue measure and every $k \ge 1$,
$$c_2 \frac{4\pi k}{|\Omega|} \le \lambda_k(\Omega).$$ -/
theorem dirichletVariationalEigenvalue_ge_twoDim
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin 2))) < ∞)
    {k : ℕ} (hk : 1 ≤ k) :
    twoDimCoeff *
        (4 * Real.pi * (k : ℝ) /
          (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Omega : Set _)) ≤
      dirichletVariationalEigenvalue Omega k := by
  have hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    nonempty_of_measure_ne_zero hpos.ne'
  have hV_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Omega : Set _) :=
    measureReal_pos_of_pos_of_lt_top hpos hfin
  have hL_pos : 0 < dirichletVariationalEigenvalue Omega k :=
    dirichletVariationalEigenvalue_pos_of_measure_ne_top hne hfin.ne hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨φ, hφ⟩ := exists_isDirichletEigenbasis (by omega : 1 ≤ 2) hne hfin.ne
  exact twoDim_variational_closure hV_pos hL_pos hk_pos
    (integrable_fourierSpectralDensity hfin.ne φ k)
    (integrable_norm_sq_mul_fourierSpectralDensity hfin.ne φ k)
    ((ae_fourierSpectralDensity_le_radialFrequencyEnvelope (by omega : 1 ≤ 2) hne hfin.ne hφ
      hk).mono fun ξ hξ ↦ ⟨fourierSpectralDensity_nonneg φ k ξ, hξ⟩)
    (integral_fourierSpectralDensity hfin.ne hφ k)
    ((integral_norm_sq_mul_fourierSpectralDensity hfin.ne hφ k).trans_le
      (sum_dirichletVariationalEigenvalue_le_mul Omega hne k))

/-- **Universal improvement in dimension two**: for any open set $\Omega \subseteq \mathbb{R}^2$ of
finite positive Lebesgue measure, every variational Dirichlet eigenvalue $\lambda_k(\Omega)$
($k \ge 1$) satisfies $c_2 \frac{4\pi k}{|\Omega|} \le \lambda_k(\Omega)$, where
$c_2 \in (1 / 2, 1)$ satisfies $|c_2 - 0.5383068077| < 5 \times 10^{-11}$ and yields a relative
gain over the classical individual Li–Yau bound in $(0.0766, 0.0767)$. -/
theorem universal_improvement_two_dimensions
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin 2))) < ∞) :
    (∀ {k : ℕ}, 1 ≤ k →
      twoDimCoeff *
          (4 * Real.pi * (k : ℝ) /
            (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Omega : Set _)) ≤
        dirichletVariationalEigenvalue Omega k) ∧
      (1 / 2 < twoDimCoeff ∧ twoDimCoeff < 1) ∧
      |twoDimCoeff - 5383068077 / 10 ^ 10| < 5 / 10 ^ 11 ∧
      (766 / 10000 < relativeLiYauGain 2 ∧ relativeLiYauGain 2 < 767 / 10000) :=
  ⟨fun hk ↦ dirichletVariationalEigenvalue_ge_twoDim Omega hpos hfin hk,
    twoDimCoeff_mem_Ioo, abs_twoDimCoeff_sub_approx_lt, relativeLiYauGain_two_bounds⟩

end DimensionTwo

/-! ### Unified Main Estimate Across All `n ≥ 2`, Strict Improvement, and `Set` Corollaries -/

section UnifiedBounds

/-- **Unified improved individual Berezin–Li–Yau bound**: for every dimension $n \ge 2$, any open
set $\Omega \subseteq \mathbb{R}^n$ of finite positive Lebesgue measure, and every $k \ge 1$,
$$c_n C_n |\Omega|^{-2/n} k^{2/n} \le \lambda_k(\Omega).$$ -/
theorem dirichletVariationalEigenvalue_ge_improved_li_yau {n : ℕ} (hn : 2 ≤ n)
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) < ∞)
    {k : ℕ} (hk : 1 ≤ k) :
    improvedLiYauCoeff n * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
          (-(2 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
      dirichletVariationalEigenvalue Omega k := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hlhs : improvedLiYauCoeff 2 * weylConstant 2 *
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Omega : Set _)) ^
          (-(2 : ℝ) / ((2 : ℕ) : ℝ)) *
        (k : ℝ) ^ ((2 : ℝ) / ((2 : ℕ) : ℝ)) =
      twoDimCoeff *
        (4 * Real.pi * (k : ℝ) /
          (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Omega : Set _)) := by
      rw [improvedLiYauCoeff_two, weylConstant_two,
        show -(2 : ℝ) / ((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num,
        show (2 : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) by norm_num,
        Real.rpow_neg_one, Real.rpow_one]
      ring
    rw [hlhs]
    exact dirichletVariationalEigenvalue_ge_twoDim Omega hpos hfin hk
  · rw [improvedLiYauCoeff_of_three_le hn3]
    exact dirichletVariationalEigenvalue_ge_highDim hn3 Omega hpos hfin hk

/-- **Strict universal improvement over the classical individual Berezin–Li–Yau bound**: for every
dimension $n \ge 2$, any open set $\Omega \subseteq \mathbb{R}^n$ of finite positive Lebesgue
measure, and every index $k \ge 1$, the improved Weyl-scale lower bound strictly exceeds the direct
individual Berezin–Li–Yau lower bound and bounds $\lambda_k(\Omega)$ from below:
$$\frac{n}{n + 2} C_n |\Omega|^{-2/n} k^{2/n}
  < c_n C_n |\Omega|^{-2/n} k^{2/n}
  \le \lambda_k(\Omega).$$ -/
theorem strict_lt_improved_li_yau_individual_bound {n : ℕ} (hn : 2 ≤ n)
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) < ∞)
    {k : ℕ} (hk : 1 ≤ k) :
    ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
          (-(2 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) <
      improvedLiYauCoeff n * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
          (-(2 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ∧
      improvedLiYauCoeff n * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
          (-(2 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
      dirichletVariationalEigenvalue Omega k := by
  refine ⟨?_, dirichletVariationalEigenvalue_ge_improved_li_yau hn Omega hpos hfin hk⟩
  have hC_pos : 0 < weylConstant n := weylConstant_pos (by omega)
  have hV_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _) :=
    measureReal_pos_of_pos_of_lt_top hpos hfin
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hW_pos : 0 < weylConstant n *
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
        (-(2 : ℝ) / (n : ℝ)) *
      (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) := by
    positivity
  have hlt := mul_lt_mul_of_pos_right (improvedLiYauCoeff_mem_Ioo hn).1 hW_pos
  linarith

/-- **Unified universal improvement across all dimensions $n \ge 2$**: on any open set
$\Omega \subseteq \mathbb{R}^n$ ($n \ge 2$) of finite positive Lebesgue measure, every variational
Dirichlet eigenvalue $\lambda_k(\Omega)$ ($k \ge 1$) satisfies
$c_n C_n |\Omega|^{-2/n} k^{2/n} \le \lambda_k(\Omega)$, with $\frac{n}{n + 2} < c_n < 1$ and
strictly positive relative Li–Yau gain. -/
theorem universal_improvement_all_dimensions {n : ℕ} (hn : 2 ≤ n)
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) < ∞) :
    (∀ {k : ℕ}, 1 ≤ k →
      improvedLiYauCoeff n * weylConstant n *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Omega : Set _)) ^
            (-(2 : ℝ) / (n : ℝ)) *
          (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
        dirichletVariationalEigenvalue Omega k) ∧
      ((n : ℝ) / ((n : ℝ) + 2) < improvedLiYauCoeff n ∧ improvedLiYauCoeff n < 1) ∧
      0 < relativeLiYauGain n :=
  ⟨fun hk ↦ dirichletVariationalEigenvalue_ge_improved_li_yau hn Omega hpos hfin hk,
    improvedLiYauCoeff_mem_Ioo hn, relativeLiYauGain_pos hn⟩

/-- Set-level convenience corollary of `dirichletVariationalEigenvalue_ge_improved_li_yau` for an
explicit open subset $\Omega \subseteq \mathbb{R}^n$ ($n \ge 2$) of finite positive Lebesgue
measure. -/
theorem dirichletVariationalEigenvalue_ofSet_ge_improved_li_yau {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ∞)
    {k : ℕ} (hk : 1 ≤ k) :
    improvedLiYauCoeff n * weylConstant n *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real Ω) ^
          (-(2 : ℝ) / (n : ℝ)) *
        (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
      dirichletVariationalEigenvalue ⟨Ω, hΩ⟩ k :=
  dirichletVariationalEigenvalue_ge_improved_li_yau hn ⟨Ω, hΩ⟩ hpos hfin hk

end UnifiedBounds

/-! ### Intended-Domain Non-Vacuity and Unbounded Finite-Measure Domain Witnesses -/

section ConcreteWitnesses

private lemma volume_unitCube_eq_one (n : ℕ) :
    volume ((boxDomain (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) :
      Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
  let Q : Opens (EuclideanSpace ℝ (Fin n)) :=
    boxDomain (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ))
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hpre : e ⁻¹' (Q : Set (EuclideanSpace ℝ (Fin n))) =
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := by
    ext y
    simp only [mem_preimage, MeasurableEquiv.toLp_apply, SetLike.mem_coe, mem_boxDomain, mem_Ioo,
      mem_pi, mem_univ, forall_const, e, Q]
  rw [← hmp.measure_preimage Q.isOpen.measurableSet.nullMeasurableSet, hpre, volume_pi_pi]
  simp only [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]

/-- **Concrete intended-domain witness on the open unit cube $(0, 1)^n$**: for every $n \ge 2$, the
unit cube $Q = (0, 1)^n$ has positive finite Lebesgue measure $|Q| = 1$, exact ground-state
Dirichlet eigenvalue $\lambda_1(Q) = n \pi^2$, and satisfies the improved individual
Berezin–Li–Yau bound $c_n C_n k^{2/n} \le \lambda_k(Q)$ for all $k \ge 1$. -/
theorem unitCube_improved_li_yau_witness {n : ℕ} (hn : 2 ≤ n) :
    let Q : Opens (EuclideanSpace ℝ (Fin n)) :=
      boxDomain (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ))
    0 < volume (Q : Set (EuclideanSpace ℝ (Fin n))) ∧
      volume (Q : Set (EuclideanSpace ℝ (Fin n))) < ∞ ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (Q : Set (EuclideanSpace ℝ (Fin n))) = 1 ∧
      dirichletVariationalEigenvalue Q 1 = (n : ℝ) * Real.pi ^ 2 ∧
      ∀ {k : ℕ}, 1 ≤ k →
        improvedLiYauCoeff n * weylConstant n * (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
          dirichletVariationalEigenvalue Q k := by
  intro Q
  have hvol : volume (Q : Set (EuclideanSpace ℝ (Fin n))) = 1 := volume_unitCube_eq_one n
  have hpos : 0 < volume (Q : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hvol]
    exact zero_lt_one
  have hfin : volume (Q : Set (EuclideanSpace ℝ (Fin n))) < ∞ := by
    rw [hvol]
    exact ENNReal.one_lt_top
  have hreal : (volume : Measure (EuclideanSpace ℝ (Fin n))).real
      (Q : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
    rw [measureReal_def, hvol, ENNReal.toReal_one]
  have hlam1 : dirichletVariationalEigenvalue Q 1 = (n : ℝ) * Real.pi ^ 2 := by
    rw [dirichletVariationalEigenvalue_box_one (fun _ : Fin n ↦ zero_lt_one)]
    simp only [sub_zero, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  refine ⟨hpos, hfin, hreal, hlam1, fun {k} hk ↦ ?_⟩
  have hbound := dirichletVariationalEigenvalue_ge_improved_li_yau hn Q hpos hfin hk
  rwa [hreal, Real.one_rpow, mul_one] at hbound

/-- **Unbounded finite-measure domain witness ($n \ge 2$)**: the shrinking-balls open set
`unboundedShrinkingBallsDomain n` in $\mathbb{R}^n$ is simultaneously unbounded, has positive finite
Lebesgue measure, and satisfies the improved individual Berezin–Li–Yau bound for every $k \ge 1$,
witnessing that boundedness and boundary regularity are not required. -/
theorem unboundedDomain_improved_li_yau_witness {n : ℕ} (hn : 2 ≤ n) :
    let Ω_unb : Opens (EuclideanSpace ℝ (Fin n)) := unboundedShrinkingBallsDomain n
    ¬ Bornology.IsBounded (Ω_unb : Set (EuclideanSpace ℝ (Fin n))) ∧
      0 < volume (Ω_unb : Set (EuclideanSpace ℝ (Fin n))) ∧
      volume (Ω_unb : Set (EuclideanSpace ℝ (Fin n))) < ∞ ∧
      ∀ {k : ℕ}, 1 ≤ k →
        improvedLiYauCoeff n * weylConstant n *
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
              (Ω_unb : Set (EuclideanSpace ℝ (Fin n)))) ^ (-(2 : ℝ) / (n : ℝ)) *
            (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
          dirichletVariationalEigenvalue Ω_unb k := by
  intro Ω_unb
  have : NeZero n := ⟨by omega⟩
  have hpos : 0 < volume (Ω_unb : Set (EuclideanSpace ℝ (Fin n))) :=
    volume_unboundedShrinkingBallsDomain_pos
  have hfin : volume (Ω_unb : Set (EuclideanSpace ℝ (Fin n))) < ∞ :=
    volume_unboundedShrinkingBallsDomain_lt_top
  exact ⟨not_isBounded_unboundedShrinkingBallsDomain, hpos, hfin,
    fun hk ↦ dirichletVariationalEigenvalue_ge_improved_li_yau hn Ω_unb hpos hfin hk⟩

/-- **Two-dimensional unbounded finite-measure domain witness**: `unboundedShrinkingBallsDomain 2`
in $\mathbb{R}^2$ is unbounded, has positive finite Lebesgue measure, and satisfies
$c_2 \frac{4\pi k}{|\Omega|} \le \lambda_k(\Omega)$ for every $k \ge 1$. -/
theorem unboundedDomain_twoDim_improved_li_yau_witness :
    let Ω_unb : Opens (EuclideanSpace ℝ (Fin 2)) := unboundedShrinkingBallsDomain 2
    ¬ Bornology.IsBounded (Ω_unb : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < volume (Ω_unb : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (Ω_unb : Set (EuclideanSpace ℝ (Fin 2))) < ∞ ∧
      ∀ {k : ℕ}, 1 ≤ k →
        twoDimCoeff *
            (4 * Real.pi * (k : ℝ) /
              (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
                (Ω_unb : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          dirichletVariationalEigenvalue Ω_unb k := by
  intro Ω_unb
  have hpos : 0 < volume (Ω_unb : Set (EuclideanSpace ℝ (Fin 2))) :=
    volume_unboundedShrinkingBallsDomain_pos
  have hfin : volume (Ω_unb : Set (EuclideanSpace ℝ (Fin 2))) < ∞ :=
    volume_unboundedShrinkingBallsDomain_lt_top
  exact ⟨not_isBounded_unboundedShrinkingBallsDomain, hpos, hfin,
    fun hk ↦ dirichletVariationalEigenvalue_ge_twoDim Ω_unb hpos hfin hk⟩

end ConcreteWitnesses

end Papers.arxiv_2609_23923
