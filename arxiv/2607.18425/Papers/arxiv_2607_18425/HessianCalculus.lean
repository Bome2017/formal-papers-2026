module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Marinescu, "Mutual Information
   second order expansion is the Pearson's chi-square statistic", arXiv:2607.18425,
   https://arxiv.org/abs/2607.18425. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18425.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Hessian Calculus, Appendix A Quadratic Decomposition, and Third-Order Taylor Remainder

This module establishes the analytical and algebraic identities for the mutual information
functional $\mathrm{MI}(\bm{p})$ on the reduced $(IJ - 1)$-dimensional probability simplex:

1. **First and second partial derivatives of $\mathrm{MI}$ (Section 2, Eq. (3))**: computation of
   the first partial derivatives $\partial \mathrm{MI} / \partial p_{ij}$, vanishing at
   independence, and exact equality of the second partial derivatives with `miHessian p`.
2. **Symmetry, quadratic form identity, and positive semidefiniteness**: Hermitian symmetry of
   `miHessian p`, the tangent-space quadratic form formula in terms of `tangentExtend`, and
   positive semidefiniteness at independence via exact orthogonal residual decomposition.
3. **Appendix A (`\label{ap:godCalculus}`) & test-statistic identities**: explicit quadratic
   expansions for $A$, $B$, $C$, and $B + C$ on $\hat{\bm{p}}_n - \hat{\bm{p}}_n^*$, proving
   $T_n^{2,\mathrm{plug}} = \chi_n^2$ and $G_n^2 = 2n\mathrm{MI}(\hat{\bm{p}}_n) = T_n^1$.
4. **Third-order Taylor remainder & exact $G_n^2 - \chi_n^2$ relation (Section 3.1, Eq. (11))**:
   exact identity $G_n^2 = \chi_n^2 + 2n R(\hat{\bm{p}}_n, \hat{\bm{p}}_n^*)$ and cubic remainder
   bound $|R(\bm{p}, \bm{p}^0)| \le C \|\bm{p} - \bm{p}^0\|_2^3$ via three-step Mean Value
   Theorem on $[0, 1]$.

## Source correspondence

* Section 2, Eq. (3) (`\label{eq:H}`): `deriv_reducedMI_update`,
  `deriv_reducedMI_update_eq_zero_of_indep`, `secondDeriv_reducedMI_update_eq_miHessian`.
* Section 3, Eqs. (5)–(10): `gSqStat_eq_two_mul_tableMI`, `gSqStat_eq_testStatOne`,
  `testStatTwoPlugIn_eq_pearsonChiSqStat`.
* Section 3.1, Eq. (11) (`\label{eq:explicit}`): `miTaylorRemainder`,
  `two_mul_tableMI_eq_pearsonChiSqStat_add_remainder`, `gSqStat_eq_pearsonChiSqStat_add_remainder`,
  `abs_miTaylorRemainder_le_cubic`.
* Appendix A (`\label{ap:godCalculus}`, Subsections A.1–A.5): `inner_hessianA_eq`,
  `inner_hessianB_eq`, `inner_hessianC_eq`, `inner_hessianB_add_hessianC_eq`,
  `quadForm_miHessian_indepTable_eq`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_18425

section PartialDerivatives

variable {I J : ℕ} [NeZero I] [NeZero J]

private theorem lastCell_eq : lastCell I J = (lastRow I, lastCol J) := rfl

private theorem simplexExtend_lastCell (u : ReducedCell I J → ℝ) :
    simplexExtend u (lastCell I J) = 1 - ∑ a : ReducedCell I J, u a := affineLift_lastCell 1 u

private theorem tangentExtend_lastCell (v : ReducedCell I J → ℝ) :
    tangentExtend v (lastCell I J) = 0 - ∑ a : ReducedCell I J, v a := affineLift_lastCell 0 v

private def dirCell (a : ReducedCell I J) (c : Fin I × Fin J) : ℝ :=
  (if c = a.1 then 1 else 0) - (if c = lastCell I J then 1 else 0)

@[simp]
private theorem dirCell_self (a : ReducedCell I J) : dirCell a a.1 = 1 := by
  simp [dirCell, a.2]

@[simp]
private theorem dirCell_lastCell (a : ReducedCell I J) : dirCell a (lastCell I J) = -1 := by
  simp [dirCell, a.2.symm]

private theorem dirCell_of_ne {a : ReducedCell I J} {c : Fin I × Fin J}
    (hca : c ≠ a.1) (hcl : c ≠ lastCell I J) : dirCell a c = 0 := by
  simp [dirCell, hca, hcl]

private theorem sum_dirCell (a : ReducedCell I J) :
    ∑ c : Fin I × Fin J, dirCell a c = 0 := by
  simp [dirCell, Finset.sum_sub_distrib]

private theorem rowMarginal_dirCell (a : ReducedCell I J) (i : Fin I) :
    rowMarginal (dirCell a) i =
      (if i = a.1.1 then 1 else 0) - (if i = lastRow I then 1 else 0) := by
  simp only [rowMarginal_def, dirCell, Finset.sum_sub_distrib, Prod.ext_iff, lastCell_eq]
  congr 1
  · by_cases hi : i = a.1.1
    · subst hi; simp
    · simp [hi]
  · by_cases hi : i = lastRow I
    · subst hi; simp
    · simp [hi]

private theorem colMarginal_dirCell (a : ReducedCell I J) (j : Fin J) :
    colMarginal (dirCell a) j =
      (if j = a.1.2 then 1 else 0) - (if j = lastCol J then 1 else 0) := by
  simp only [colMarginal_def, dirCell, Finset.sum_sub_distrib, Prod.ext_iff, lastCell_eq]
  congr 1
  · by_cases hj : j = a.1.2
    · subst hj; simp
    · simp [hj]
  · by_cases hj : j = lastCol J
    · subst hj; simp
    · simp [hj]

private theorem simplexExtend_update_add (u : ReducedCell I J → ℝ) (a : ReducedCell I J)
    (t : ℝ) (c : Fin I × Fin J) :
    simplexExtend (Function.update u a (u a + t)) c = simplexExtend u c + t * dirCell a c := by
  by_cases hcl : c = lastCell I J
  · subst hcl
    simp only [simplexExtend_lastCell, Function.update_apply, dirCell_lastCell]
    rw [← Finset.add_sum_erase Finset.univ (fun e ↦ if e = a then u a + t else u e)
      (Finset.mem_univ a), ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ a)]
    have herase : ∑ e ∈ Finset.univ.erase a, (if e = a then u a + t else u e) =
        ∑ e ∈ Finset.univ.erase a, u e :=
      Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_erase.mp he).1]
    simp only [↓reduceIte, herase]
    ring
  · set e : ReducedCell I J := ⟨c, hcl⟩
    have h1 : simplexExtend (Function.update u a (u a + t)) c =
        Function.update u a (u a + t) e :=
      affineLift_coe 1 (Function.update u a (u a + t)) e
    have h2 : simplexExtend u c = u e := affineLift_coe 1 u e
    rw [h1, h2]
    by_cases hea : e = a
    · subst hea; simp [e, dirCell, hcl]
    · have hca : c ≠ a.1 := fun h ↦ hea (Subtype.ext h)
      simp [Function.update_of_ne hea, dirCell_of_ne hca hcl]

/-- Entropy decomposition of `tableMI` for strictly positive tables:
$$\mathrm{MI}(p) = \sum_{i,j} p_{ij}\ln p_{ij} - \sum_i p_{i*}\ln p_{i*} -
\sum_j p_{*j}\ln p_{*j}.$$ -/
theorem tableMI_eq_sum_log_sub_marginals {p : Fin I × Fin J → ℝ} (hp : ∀ c, 0 < p c) :
    tableMI p =
      (∑ c : Fin I × Fin J, p c * Real.log (p c)) -
        (∑ i : Fin I, rowMarginal p i * Real.log (rowMarginal p i)) -
        (∑ j : Fin J, colMarginal p j * Real.log (colMarginal p j)) := by
  rw [tableMI_def]
  have hterm : ∀ c : Fin I × Fin J,
      p c * Real.log (p c / indepTable p c) =
        p c * Real.log (p c) - p c * Real.log (rowMarginal p c.1) -
          p c * Real.log (colMarginal p c.2) := by
    intro c
    have hr : 0 < rowMarginal p c.1 := rowMarginal_pos hp c.1
    have hc : 0 < colMarginal p c.2 := colMarginal_pos hp c.2
    rw [indepTable_def, Real.log_div (hp c).ne' (mul_pos hr hc).ne',
      Real.log_mul hr.ne' hc.ne']
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [rowMarginal_def, Finset.sum_mul]
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [colMarginal_def, Finset.sum_mul]

private theorem hasDerivAt_mul_log_affine {x₀ Δ t : ℝ} (hx : 0 < x₀ + t * Δ) :
    HasDerivAt (fun s ↦ (x₀ + s * Δ) * Real.log (x₀ + s * Δ))
      (Δ * Real.log (x₀ + t * Δ) + Δ) t := by
  have haff : HasDerivAt (fun s ↦ x₀ + s * Δ) Δ t := by
    simpa using ((hasDerivAt_id t).mul_const Δ).const_add x₀
  have hlog : HasDerivAt (fun s ↦ Real.log (x₀ + s * Δ)) (Δ / (x₀ + t * Δ)) t :=
    haff.log hx.ne'
  convert haff.mul hlog using 1
  have hx' : x₀ + Δ * t ≠ 0 := by linarith
  field_simp [hx']

private theorem hasDerivAt_tableMI_line {p δ : Fin I × Fin J → ℝ} (hδ : ∑ c, δ c = 0)
    {t : ℝ} (ht : ∀ c, 0 < p c + t * δ c) :
    HasDerivAt (fun s ↦ tableMI (fun c ↦ p c + s * δ c))
      ((∑ c, δ c * Real.log (p c + t * δ c)) -
        (∑ i, rowMarginal δ i * Real.log (rowMarginal p i + t * rowMarginal δ i)) -
        (∑ j, colMarginal δ j * Real.log (colMarginal p j + t * colMarginal δ j))) t := by
  have hrow_aff : ∀ (s : ℝ) (i : Fin I),
      rowMarginal (fun c ↦ p c + s * δ c) i = rowMarginal p i + s * rowMarginal δ i := fun s i ↦ by
    simp [rowMarginal_def, Finset.sum_add_distrib, Finset.mul_sum]
  have hcol_aff : ∀ (s : ℝ) (j : Fin J),
      colMarginal (fun c ↦ p c + s * δ c) j = colMarginal p j + s * colMarginal δ j := fun s j ↦ by
    simp [colMarginal_def, Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_row : ∑ i, rowMarginal δ i = 0 := by rw [sum_rowMarginal, hδ]
  have hsum_col : ∑ j, colMarginal δ j = 0 := by rw [sum_colMarginal, hδ]
  have hev : (fun s ↦ tableMI (fun c ↦ p c + s * δ c)) =ᶠ[nhds t]
      (fun s ↦
        (∑ c, (p c + s * δ c) * Real.log (p c + s * δ c)) -
          (∑ i, (rowMarginal p i + s * rowMarginal δ i) *
            Real.log (rowMarginal p i + s * rowMarginal δ i)) -
          (∑ j, (colMarginal p j + s * colMarginal δ j) *
            Real.log (colMarginal p j + s * colMarginal δ j))) := by
    have hopen : IsOpen {s : ℝ | ∀ c, 0 < p c + s * δ c} := by
      have : {s : ℝ | ∀ c, 0 < p c + s * δ c} =
          ⋂ c : Fin I × Fin J, {s : ℝ | 0 < p c + s * δ c} := by
        ext s; simp
      rw [this]
      exact isOpen_iInter_of_finite fun c ↦
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
    filter_upwards [hopen.mem_nhds ht] with s hs
    rw [tableMI_eq_sum_log_sub_marginals hs]
    simp_rw [hrow_aff s, hcol_aff s]
  have hd_cell : HasDerivAt (fun s ↦ ∑ c, (p c + s * δ c) * Real.log (p c + s * δ c))
      (∑ c, (δ c * Real.log (p c + t * δ c) + δ c)) t := by
    convert HasDerivAt.sum fun c _ ↦ hasDerivAt_mul_log_affine (ht c) using 1
    ext s; simp
  have hd_row : HasDerivAt
      (fun s ↦ ∑ i, (rowMarginal p i + s * rowMarginal δ i) *
        Real.log (rowMarginal p i + s * rowMarginal δ i))
      (∑ i, (rowMarginal δ i * Real.log (rowMarginal p i + t * rowMarginal δ i) +
        rowMarginal δ i)) t := by
    convert HasDerivAt.sum fun i _ ↦
      hasDerivAt_mul_log_affine (by rw [← hrow_aff]; exact rowMarginal_pos ht i) using 1
    ext s; simp
  have hd_col : HasDerivAt
      (fun s ↦ ∑ j, (colMarginal p j + s * colMarginal δ j) *
        Real.log (colMarginal p j + s * colMarginal δ j))
      (∑ j, (colMarginal δ j * Real.log (colMarginal p j + t * colMarginal δ j) +
        colMarginal δ j)) t := by
    convert HasDerivAt.sum fun j _ ↦
      hasDerivAt_mul_log_affine (by rw [← hcol_aff]; exact colMarginal_pos ht j) using 1
    ext s; simp
  convert ((hd_cell.sub hd_row).sub hd_col).congr_of_eventuallyEq hev using 1
  simp only [Finset.sum_add_distrib, hδ, hsum_row, hsum_col, add_zero]

/-- Mutual information viewed as a function of the $(IJ - 1)$ reduced simplex coordinates
`u : ReducedCell I J → ℝ` via `simplexExtend`. -/
def reducedMI (u : ReducedCell I J → ℝ) : ℝ :=
  tableMI (simplexExtend u)

/-- Definitional unfolding of `reducedMI`. -/
theorem reducedMI_def (u : ReducedCell I J → ℝ) :
    reducedMI u = tableMI (simplexExtend u) :=
  rfl

/-- Evaluation of `reducedMI`. -/
@[simp]
theorem reducedMI_apply (u : ReducedCell I J → ℝ) :
    reducedMI u = tableMI (simplexExtend u) :=
  rfl

/-- First partial derivative of `reducedMI` with respect to reduced coordinate `a` at a
strictly positive probability table `p` (Section 2):
$$\frac{\partial \mathrm{MI}}{\partial p_{ij}}(\bm{p}) =
\ln \frac{p_{ij}}{p_{i*} p_{*j}} - \ln \frac{p_{IJ}}{p_{I*} p_{*J}}.$$ -/
theorem deriv_reducedMI_update {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (a : ReducedCell I J) :
    let u₀ := restrictCell p
    deriv (fun t ↦ reducedMI (Function.update u₀ a (u₀ a + t))) 0 =
      Real.log (p a.1 / indepTable p a.1) -
        Real.log (p (lastCell I J) / indepTable p (lastCell I J)) := by
  intro u₀
  have hext : (fun t ↦ reducedMI (Function.update u₀ a (u₀ a + t))) =
      (fun t ↦ tableMI (fun c ↦ p c + t * dirCell a c)) := by
    ext t
    rw [reducedMI_apply]
    congr 1
    ext c
    rw [simplexExtend_update_add, simplexExtend_restrictCell hp.2]
  rw [hext]
  have hd := hasDerivAt_tableMI_line (sum_dirCell a) (t := 0) (by simpa using hp.1)
  rw [hd.deriv]
  simp only [zero_mul, add_zero]
  have h1 : ∑ c, dirCell a c * Real.log (p c) =
      Real.log (p a.1) - Real.log (p (lastCell I J)) := by
    simp only [dirCell, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∑ i, rowMarginal (dirCell a) i * Real.log (rowMarginal p i) =
      Real.log (rowMarginal p a.1.1) - Real.log (rowMarginal p (lastRow I)) := by
    simp only [rowMarginal_dirCell, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h3 : ∑ j, colMarginal (dirCell a) j * Real.log (colMarginal p j) =
      Real.log (colMarginal p a.1.2) - Real.log (colMarginal p (lastCol J)) := by
    simp only [colMarginal_dirCell, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2, h3]
  have hra : 0 < rowMarginal p a.1.1 := rowMarginal_pos hp.1 a.1.1
  have hca : 0 < colMarginal p a.1.2 := colMarginal_pos hp.1 a.1.2
  have hrl : 0 < rowMarginal p (lastRow I) := rowMarginal_pos hp.1 (lastRow I)
  have hcl : 0 < colMarginal p (lastCol J) := colMarginal_pos hp.1 (lastCol J)
  simp only [indepTable_def, lastCell_eq]
  rw [Real.log_div (hp.1 a.1).ne' (mul_pos hra hca).ne', Real.log_mul hra.ne' hca.ne',
    Real.log_div (hp.1 (lastRow I, lastCol J)).ne' (mul_pos hrl hcl).ne',
    Real.log_mul hrl.ne' hcl.ne']
  ring

/-- At independence (`∀ c, p c = indepTable p c`), every first partial derivative of `reducedMI`
vanishes. -/
theorem deriv_reducedMI_update_eq_zero_of_indep {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) (hind : ∀ c, p c = indepTable p c)
    (a : ReducedCell I J) :
    let u₀ := restrictCell p
    deriv (fun t ↦ reducedMI (Function.update u₀ a (u₀ a + t))) 0 = 0 := by
  intro u₀
  rw [deriv_reducedMI_update hp a, hind a.1, hind (lastCell I J),
    div_self (hp.indepTable.1 a.1).ne', div_self (hp.indepTable.1 (lastCell I J)).ne',
    Real.log_one, sub_self]

/-- Second partial derivative of `reducedMI` with respect to reduced coordinates `a` and `b` at a
strictly positive probability table `p` equals `miHessian p a b` (Section 2, Eq. (3),
`\label{eq:H}`). -/
theorem secondDeriv_reducedMI_update_eq_miHessian {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) (a b : ReducedCell I J) :
    let u₀ := restrictCell p
    deriv (fun s ↦
      let u₁ := Function.update u₀ b (u₀ b + s)
      deriv (fun t ↦ reducedMI (Function.update u₁ a (u₁ a + t))) 0) 0 =
      miHessian p a b := by
  intro u₀
  let q : ℝ → Fin I × Fin J → ℝ := fun s c ↦ p c + s * dirCell b c
  have hq_sum : ∀ s, ∑ c, q s c = 1 := fun s ↦ by
    simp [q, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dirCell, hp.2]
  have hq_open : IsOpen {s : ℝ | ∀ c, 0 < q s c} := by
    have : {s : ℝ | ∀ c, 0 < q s c} = ⋂ c : Fin I × Fin J, {s : ℝ | 0 < q s c} := by
      ext s; simp
    rw [this]
    exact isOpen_iInter_of_finite fun c ↦
      isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have hq_nhds : {s : ℝ | ∀ c, 0 < q s c} ∈ nhds (0 : ℝ) :=
    hq_open.mem_nhds (by simpa [q] using hp.1)
  have hev : (fun s ↦
      let u₁ := Function.update u₀ b (u₀ b + s)
      deriv (fun t ↦ reducedMI (Function.update u₁ a (u₁ a + t))) 0) =ᶠ[nhds 0]
      (fun s ↦
        Real.log (q s a.1) - Real.log (rowMarginal (q s) a.1.1) -
          Real.log (colMarginal (q s) a.1.2) - Real.log (q s (lastCell I J)) +
          Real.log (rowMarginal (q s) (lastRow I)) + Real.log (colMarginal (q s) (lastCol J))) := by
    filter_upwards [hq_nhds] with s hs
    have hqs : IsPosJointProbTable (q s) := ⟨hs, hq_sum s⟩
    have hupd : restrictCell (q s) = Function.update u₀ b (u₀ b + s) := by
      ext e
      simp only [restrictCell_apply, q, Function.update_apply, u₀]
      by_cases heb : e = b
      · subst heb; simp [dirCell_self]
      · have hne1 : e.1 ≠ b.1 := fun h ↦ heb (Subtype.ext h)
        simp [heb, dirCell_of_ne hne1 e.2]
    have hinner :
        (fun t ↦
          let u₁ := Function.update u₀ b (u₀ b + s)
          reducedMI (Function.update u₁ a (u₁ a + t))) =
        (fun t ↦ reducedMI (Function.update (restrictCell (q s)) a
          (restrictCell (q s) a + t))) := by
      ext t
      dsimp only
      rw [hupd]
    dsimp only
    rw [hinner, deriv_reducedMI_update hqs a]
    have hra : 0 < rowMarginal (q s) a.1.1 := rowMarginal_pos hs a.1.1
    have hca : 0 < colMarginal (q s) a.1.2 := colMarginal_pos hs a.1.2
    have hrl : 0 < rowMarginal (q s) (lastRow I) := rowMarginal_pos hs (lastRow I)
    have hcl : 0 < colMarginal (q s) (lastCol J) := colMarginal_pos hs (lastCol J)
    simp only [indepTable_def, lastCell_eq]
    rw [Real.log_div (hs a.1).ne' (mul_pos hra hca).ne', Real.log_mul hra.ne' hca.ne',
      Real.log_div (hs (lastRow I, lastCol J)).ne' (mul_pos hrl hcl).ne',
      Real.log_mul hrl.ne' hcl.ne']
    ring
  rw [hev.deriv_eq]
  have hd_cell : ∀ c, HasDerivAt (fun s ↦ q s c) (dirCell b c) 0 := fun c ↦ by
    simpa [q] using ((hasDerivAt_id (0 : ℝ)).mul_const (dirCell b c)).const_add (p c)
  have hd_row : ∀ i, HasDerivAt (fun s ↦ rowMarginal (q s) i) (rowMarginal (dirCell b) i) 0 :=
    fun i ↦ by
      have heq : (fun s ↦ rowMarginal (q s) i) =
          (fun s ↦ rowMarginal p i + s * rowMarginal (dirCell b) i) := by
        ext s; simp [q, rowMarginal_def, Finset.sum_add_distrib, Finset.mul_sum]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (rowMarginal (dirCell b) i)).const_add
        (rowMarginal p i)
  have hd_col : ∀ j, HasDerivAt (fun s ↦ colMarginal (q s) j) (colMarginal (dirCell b) j) 0 :=
    fun j ↦ by
      have heq : (fun s ↦ colMarginal (q s) j) =
          (fun s ↦ colMarginal p j + s * colMarginal (dirCell b) j) := by
        ext s; simp [q, colMarginal_def, Finset.sum_add_distrib, Finset.mul_sum]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (colMarginal (dirCell b) j)).const_add
        (colMarginal p j)
  have hq0 : ∀ c, q 0 c = p c := fun c ↦ by simp [q]
  have hd_total :=
    ((((((hd_cell a.1).log (by rw [hq0]; exact (hp.1 a.1).ne')).sub
      ((hd_row a.1.1).log (by
        have : rowMarginal (q 0) a.1.1 = rowMarginal p a.1.1 := by simp [rowMarginal_def, hq0]
        rw [this]; exact (rowMarginal_pos hp.1 a.1.1).ne'))).sub
      ((hd_col a.1.2).log (by
        have : colMarginal (q 0) a.1.2 = colMarginal p a.1.2 := by simp [colMarginal_def, hq0]
        rw [this]; exact (colMarginal_pos hp.1 a.1.2).ne'))).sub
      ((hd_cell (lastCell I J)).log (by rw [hq0]; exact (hp.1 (lastCell I J)).ne'))).add
      ((hd_row (lastRow I)).log (by
        have : rowMarginal (q 0) (lastRow I) = rowMarginal p (lastRow I) := by
          simp [rowMarginal_def, hq0]
        rw [this]; exact (rowMarginal_pos hp.1 (lastRow I)).ne'))).add
      ((hd_col (lastCol J)).log (by
        have : colMarginal (q 0) (lastCol J) = colMarginal p (lastCol J) := by
          simp [colMarginal_def, hq0]
        rw [this]; exact (colMarginal_pos hp.1 (lastCol J)).ne'))
  have hd0 : deriv
      (fun s ↦
        Real.log (q s a.1) - Real.log (rowMarginal (q s) a.1.1) -
          Real.log (colMarginal (q s) a.1.2) - Real.log (q s (lastCell I J)) +
          Real.log (rowMarginal (q s) (lastRow I)) + Real.log (colMarginal (q s) (lastCol J))) 0 =
      dirCell b a.1 / q 0 a.1 - rowMarginal (dirCell b) a.1.1 / rowMarginal (q 0) a.1.1 -
        colMarginal (dirCell b) a.1.2 / colMarginal (q 0) a.1.2 -
        dirCell b (lastCell I J) / q 0 (lastCell I J) +
        rowMarginal (dirCell b) (lastRow I) / rowMarginal (q 0) (lastRow I) +
        colMarginal (dirCell b) (lastCol J) / colMarginal (q 0) (lastCol J) := by
    convert hd_total.deriv using 1
  have hq0_row : ∀ i, rowMarginal (q 0) i = rowMarginal p i := fun i ↦ by
    simp [rowMarginal_def, hq0]
  have hq0_col : ∀ j, colMarginal (q 0) j = colMarginal p j := fun j ↦ by
    simp [colMarginal_def, hq0]
  rw [hd0]
  simp only [hq0, hq0_row, hq0_col, dirCell_lastCell, rowMarginal_dirCell, colMarginal_dirCell,
    miHessian_def, Matrix.add_apply, hessianA_apply, hessianB_apply, hessianC_apply]
  have ht1 : dirCell b a.1 / p a.1 = if a = b then (p a.1)⁻¹ else 0 := by
    simp only [dirCell, a.2, ↓reduceIte, sub_zero, Subtype.ext_iff, eq_comm]
    split_ifs <;> simp
  have ht2 :
      ((if a.1.1 = b.1.1 then (1 : ℝ) else 0) - (if a.1.1 = lastRow I then 1 else 0)) /
        rowMarginal p a.1.1 =
      (if a.1.1 = b.1.1 then (rowMarginal p a.1.1)⁻¹ else 0) -
        (if a.1.1 = lastRow I then (rowMarginal p (lastRow I))⁻¹ else 0) := by
    by_cases h1 : a.1.1 = b.1.1 <;> by_cases h2 : a.1.1 = lastRow I <;>
      by_cases h3 : b.1.1 = lastRow I <;> simp [h1, h2, h3, eq_comm, div_eq_mul_inv]
  have ht3 :
      ((if a.1.2 = b.1.2 then (1 : ℝ) else 0) - (if a.1.2 = lastCol J then 1 else 0)) /
        colMarginal p a.1.2 =
      (if a.1.2 = b.1.2 then (colMarginal p a.1.2)⁻¹ else 0) -
        (if a.1.2 = lastCol J then (colMarginal p (lastCol J))⁻¹ else 0) := by
    by_cases h1 : a.1.2 = b.1.2 <;> by_cases h2 : a.1.2 = lastCol J <;>
      by_cases h3 : b.1.2 = lastCol J <;> simp [h1, h2, h3, eq_comm, div_eq_mul_inv]
  have ht5 :
      ((if lastRow I = b.1.1 then (1 : ℝ) else 0) - if True then 1 else 0) /
        rowMarginal p (lastRow I) =
      (if b.1.1 = lastRow I then (rowMarginal p (lastRow I))⁻¹ else 0) -
        (rowMarginal p (lastRow I))⁻¹ := by
    by_cases h1 : b.1.1 = lastRow I <;> simp [h1, eq_comm, div_eq_mul_inv]
  have ht6 :
      ((if lastCol J = b.1.2 then (1 : ℝ) else 0) - if True then 1 else 0) /
        colMarginal p (lastCol J) =
      (if b.1.2 = lastCol J then (colMarginal p (lastCol J))⁻¹ else 0) -
        (colMarginal p (lastCol J))⁻¹ := by
    by_cases h1 : b.1.2 = lastCol J <;> simp [h1, eq_comm, div_eq_mul_inv]
  rw [ht1, ht2, ht3, ht5, ht6, neg_div, one_div]
  ring

end PartialDerivatives

section SymmetryAndQuadraticForm

variable {I J : ℕ} [NeZero I] [NeZero J]

/-- The reduced mutual information Hessian `miHessian p` is Hermitian (symmetric) for every
table `p`. -/
theorem isHermitian_miHessian (p : Fin I × Fin J → ℝ) :
    (miHessian p).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b ↦ ?_
  simp only [star_trivial, miHessian_def, Matrix.add_apply, hessianA_apply, hessianB_apply,
    hessianC_apply]
  have hA :
      (if b = a then (p b.1)⁻¹ else 0) -
          (if b.1.1 = a.1.1 then (rowMarginal p b.1.1)⁻¹ else 0) -
          (if b.1.2 = a.1.2 then (colMarginal p b.1.2)⁻¹ else 0) =
        (if a = b then (p a.1)⁻¹ else 0) -
          (if a.1.1 = b.1.1 then (rowMarginal p a.1.1)⁻¹ else 0) -
          (if a.1.2 = b.1.2 then (colMarginal p a.1.2)⁻¹ else 0) := by
    by_cases hab : a = b <;> by_cases hr : a.1.1 = b.1.1 <;> by_cases hc : a.1.2 = b.1.2 <;>
      simp [hab, eq_comm, hr, hc]
  linarith

private theorem inner_toEuclideanLin_eq_sum (M : Matrix (ReducedCell I J) (ReducedCell I J) ℝ)
    (v : ReducedCell I J → ℝ) :
    ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫ =
      ∑ a : ReducedCell I J, ∑ b : ReducedCell I J, v a * M a b * v b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private theorem sum_ite_sq_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (v : α → ℝ) (w : β → ℝ) :
    ∑ a : α, ∑ b : α, v a * (if g a = g b then w (g a) else 0) * v b =
      ∑ k : β, (∑ a : α, if g a = k then v a else 0) ^ 2 * w k := by
  have hswap : ∀ a b : α,
      v a * (if g a = g b then w (g a) else 0) * v b =
        ∑ k : β, (if g a = k then v a else 0) * w k * (if g b = k then v b else 0) := by
    intro a b
    rw [Finset.sum_eq_single (g a)]
    · by_cases h : g a = g b <;> simp [h, eq_comm]
    · intro k _ hka; simp [Ne.symm hka]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  simp_rw [hswap]
  calc (∑ a : α, ∑ b : α, ∑ k : β,
          (if g a = k then v a else 0) * w k * (if g b = k then v b else 0))
      = ∑ a : α, ∑ k : β, ∑ b : α,
          (if g a = k then v a else 0) * w k * (if g b = k then v b else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : β, ∑ a : α, ∑ b : α,
          (if g a = k then v a else 0) * w k * (if g b = k then v b else 0) :=
        Finset.sum_comm
    _ = ∑ k : β, (∑ a : α, if g a = k then v a else 0) ^ 2 * w k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        ring

private theorem quadForm_hessianA_eq (p : Fin I × Fin J → ℝ) (v : ReducedCell I J → ℝ) :
    ⟪WithLp.toLp 2 v, (hessianA p).toEuclideanLin (WithLp.toLp 2 v)⟫ =
      (∑ a : ReducedCell I J, (v a) ^ 2 * (p a.1)⁻¹) -
        (∑ i : Fin I, (∑ a : ReducedCell I J, (if a.1.1 = i then v a else 0)) ^ 2 *
          (rowMarginal p i)⁻¹) -
        (∑ j : Fin J, (∑ a : ReducedCell I J, (if a.1.2 = j then v a else 0)) ^ 2 *
          (colMarginal p j)⁻¹) := by
  rw [inner_toEuclideanLin_eq_sum]
  simp only [hessianA_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · exact sum_ite_sq_mul (fun a : ReducedCell I J ↦ a.1.1) v (fun i ↦ (rowMarginal p i)⁻¹)
  · exact sum_ite_sq_mul (fun a : ReducedCell I J ↦ a.1.2) v (fun j ↦ (colMarginal p j)⁻¹)

private theorem quadForm_hessianB_eq (p : Fin I × Fin J → ℝ) (v : ReducedCell I J → ℝ) :
    ⟪WithLp.toLp 2 v, (hessianB p).toEuclideanLin (WithLp.toLp 2 v)⟫ =
      (∑ a : ReducedCell I J, v a) *
        (((p (lastCell I J))⁻¹ - (rowMarginal p (lastRow I))⁻¹ -
          (colMarginal p (lastCol J))⁻¹) * (∑ a : ReducedCell I J, v a) +
          (rowMarginal p (lastRow I))⁻¹ *
            (∑ a : ReducedCell I J, if a.1.1 = lastRow I then v a else 0) +
          (colMarginal p (lastCol J))⁻¹ *
            (∑ a : ReducedCell I J, if a.1.2 = lastCol J then v a else 0)) := by
  rw [inner_toEuclideanLin_eq_sum]
  simp only [hessianB_apply, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ b : ReducedCell I J,
      (if b.1.1 = lastRow I then (rowMarginal p (lastRow I))⁻¹ else 0) * v b =
      (rowMarginal p (lastRow I))⁻¹ *
        ∑ b : ReducedCell I J, (if b.1.1 = lastRow I then v b else 0) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  have h2 : ∑ b : ReducedCell I J,
      (if b.1.2 = lastCol J then (colMarginal p (lastCol J))⁻¹ else 0) * v b =
      (colMarginal p (lastCol J))⁻¹ *
        ∑ b : ReducedCell I J, (if b.1.2 = lastCol J then v b else 0) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h2]

private theorem quadForm_hessianC_eq (p : Fin I × Fin J → ℝ) (v : ReducedCell I J → ℝ) :
    ⟪WithLp.toLp 2 v, (hessianC p).toEuclideanLin (WithLp.toLp 2 v)⟫ =
      ((rowMarginal p (lastRow I))⁻¹ *
          (∑ a : ReducedCell I J, if a.1.1 = lastRow I then v a else 0) +
        (colMarginal p (lastCol J))⁻¹ *
          (∑ a : ReducedCell I J, if a.1.2 = lastCol J then v a else 0)) *
        (∑ a : ReducedCell I J, v a) := by
  rw [inner_toEuclideanLin_eq_sum]
  simp only [hessianC_apply, ← Finset.sum_mul, ← Finset.mul_sum, mul_add, add_mul,
    Finset.sum_add_distrib]
  have h1 : ∑ a : ReducedCell I J,
      v a * (if a.1.1 = lastRow I then (rowMarginal p (lastRow I))⁻¹ else 0) =
      (rowMarginal p (lastRow I))⁻¹ *
        ∑ a : ReducedCell I J, (if a.1.1 = lastRow I then v a else 0) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  have h2 : ∑ a : ReducedCell I J,
      v a * (if a.1.2 = lastCol J then (colMarginal p (lastCol J))⁻¹ else 0) =
      (colMarginal p (lastCol J))⁻¹ *
        ∑ a : ReducedCell I J, (if a.1.2 = lastCol J then v a else 0) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h2]

private theorem sum_row_reducedCell (v : ReducedCell I J → ℝ) (i : Fin I) :
    ∑ a : ReducedCell I J, (if a.1.1 = i then v a else 0) =
      rowMarginal (tangentExtend v) i +
        (if i = lastRow I then ∑ a : ReducedCell I J, v a else 0) := by
  let w := tangentExtend v
  have hrow : rowMarginal w i = ∑ j : Fin J, w (i, j) := rfl
  by_cases hi : i = lastRow I
  · subst hi
    simp only [↓reduceIte]
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin J ↦ w (lastRow I, j))
      (Finset.mem_univ (lastCol J))
    have hlast : w (lastRow I, lastCol J) = -∑ a : ReducedCell I J, v a := by
      change tangentExtend v (lastCell I J) = _
      simp
    have herase : ∑ j ∈ Finset.univ.erase (lastCol J), w (lastRow I, j) =
        ∑ a : ReducedCell I J, (if a.1.1 = lastRow I then v a else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun j hj ↦ (⟨(lastRow I, j), by
          simp [lastCell_eq, (Finset.mem_erase.mp hj).1]⟩ : ReducedCell I J))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj (Subtype.mk.inj h)).2)
        (fun a ha ↦ by
          rcases Finset.mem_filter.mp ha with ⟨_, hai⟩
          refine ⟨a.1.2, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro hcol
            apply a.2
            ext <;> simp [lastCell_eq, hai, hcol]
          · ext <;> simp [hai])
        (fun j hj ↦ affineLift_coe 0 v ⟨(lastRow I, j), by
          simp [lastCell_eq, (Finset.mem_erase.mp hj).1]⟩)
    change _ = rowMarginal w (lastRow I) + ∑ a : ReducedCell I J, v a
    rw [hrow, ← hsplit, hlast, herase]
    ring
  · simp only [hi, ↓reduceIte, add_zero]
    change _ = rowMarginal w i
    rw [hrow, ← Finset.sum_filter]
    refine (Finset.sum_bij
      (s := Finset.univ)
      (t := Finset.univ.filter fun a : ReducedCell I J ↦ a.1.1 = i)
      (fun j _ ↦ (⟨(i, j), by simp [lastCell_eq, hi]⟩ : ReducedCell I J))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj (Subtype.mk.inj h)).2)
      (fun a ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨_, hai⟩
        exact ⟨a.1.2, Finset.mem_univ _, by ext <;> simp [hai]⟩)
      (fun j _ ↦ affineLift_coe 0 v ⟨(i, j), by simp [lastCell_eq, hi]⟩)).symm

private theorem sum_col_reducedCell (v : ReducedCell I J → ℝ) (j : Fin J) :
    ∑ a : ReducedCell I J, (if a.1.2 = j then v a else 0) =
      colMarginal (tangentExtend v) j +
        (if j = lastCol J then ∑ a : ReducedCell I J, v a else 0) := by
  let w := tangentExtend v
  have hcol : colMarginal w j = ∑ i : Fin I, w (i, j) := rfl
  by_cases hj : j = lastCol J
  · subst hj
    simp only [↓reduceIte]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin I ↦ w (i, lastCol J))
      (Finset.mem_univ (lastRow I))
    have hlast : w (lastRow I, lastCol J) = -∑ a : ReducedCell I J, v a := by
      change tangentExtend v (lastCell I J) = _
      simp
    have herase : ∑ i ∈ Finset.univ.erase (lastRow I), w (i, lastCol J) =
        ∑ a : ReducedCell I J, (if a.1.2 = lastCol J then v a else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun i hi ↦ (⟨(i, lastCol J), by
          simp [lastCell_eq, (Finset.mem_erase.mp hi).1]⟩ : ReducedCell I J))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj (Subtype.mk.inj h)).1)
        (fun a ha ↦ by
          rcases Finset.mem_filter.mp ha with ⟨_, haj⟩
          refine ⟨a.1.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro hrow
            apply a.2
            ext <;> simp [lastCell_eq, hrow, haj]
          · ext <;> simp [haj])
        (fun i hi ↦ affineLift_coe 0 v ⟨(i, lastCol J), by
          simp [lastCell_eq, (Finset.mem_erase.mp hi).1]⟩)
    change _ = colMarginal w (lastCol J) + ∑ a : ReducedCell I J, v a
    rw [hcol, ← hsplit, hlast, herase]
    ring
  · simp only [hj, ↓reduceIte, add_zero]
    change _ = colMarginal w j
    rw [hcol, ← Finset.sum_filter]
    refine (Finset.sum_bij
      (s := Finset.univ)
      (t := Finset.univ.filter fun a : ReducedCell I J ↦ a.1.2 = j)
      (fun i _ ↦ (⟨(i, j), by simp [lastCell_eq, hj]⟩ : ReducedCell I J))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj (Subtype.mk.inj h)).1)
      (fun a ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨_, haj⟩
        exact ⟨a.1.1, Finset.mem_univ _, by ext <;> simp [haj]⟩)
      (fun i _ ↦ affineLift_coe 0 v ⟨(i, j), by simp [lastCell_eq, hj]⟩)).symm

/-- Quadratic form identity for `miHessian p` on any reduced tangent vector
`v : ReducedCell I J → ℝ` with zero-sum extension `w = tangentExtend v`:
$$v^\top H\big|_p v = \sum_{i,j} \frac{w_{ij}^2}{p_{ij}} - \sum_i \frac{w_{i*}^2}{p_{i*}} -
\sum_j \frac{w_{*j}^2}{p_{*j}}.$$ -/
theorem inner_miHessian_eq {p : Fin I × Fin J → ℝ} (_hp : IsPosJointProbTable p)
    (v : ReducedCell I J → ℝ) :
    let w := tangentExtend v
    ⟪WithLp.toLp 2 v, (miHessian p).toEuclideanLin (WithLp.toLp 2 v)⟫ =
      (∑ c : Fin I × Fin J, (w c) ^ 2 / p c) -
        (∑ i : Fin I, (rowMarginal w i) ^ 2 / rowMarginal p i) -
        (∑ j : Fin J, (colMarginal w j) ^ 2 / colMarginal p j) := by
  intro w
  dsimp only [w]
  set S : ℝ := ∑ a : ReducedCell I J, v a
  set R_I : ℝ := ∑ a : ReducedCell I J, (if a.1.1 = lastRow I then v a else 0)
  set C_J : ℝ := ∑ a : ReducedCell I J, (if a.1.2 = lastCol J then v a else 0)
  have hRI : R_I = rowMarginal (tangentExtend v) (lastRow I) + S := by
    simpa [R_I, S] using sum_row_reducedCell v (lastRow I)
  have hCJ : C_J = colMarginal (tangentExtend v) (lastCol J) + S := by
    simpa [C_J, S] using sum_col_reducedCell v (lastCol J)
  have hH : ⟪WithLp.toLp 2 v, (miHessian p).toEuclideanLin (WithLp.toLp 2 v)⟫ =
      ⟪WithLp.toLp 2 v, (hessianA p).toEuclideanLin (WithLp.toLp 2 v)⟫ +
        ⟪WithLp.toLp 2 v, (hessianB p).toEuclideanLin (WithLp.toLp 2 v)⟫ +
        ⟪WithLp.toLp 2 v, (hessianC p).toEuclideanLin (WithLp.toLp 2 v)⟫ := by
    rw [miHessian_def, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      inner_add_right, inner_add_right]
  have hw_cell : ∑ c : Fin I × Fin J, (tangentExtend v c) ^ 2 / p c =
      (∑ a : ReducedCell I J, (v a) ^ 2 * (p a.1)⁻¹) + (-S) ^ 2 * (p (lastCell I J))⁻¹ := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun c : Fin I × Fin J ↦ (tangentExtend v c) ^ 2 / p c)
      (Finset.mem_univ (lastCell I J))
    rw [← hsplit, add_comm]
    congr 1
    · refine Finset.sum_bij (fun c hc ↦ ⟨c, (Finset.mem_erase.mp hc).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun a _ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, rfl⟩)
        (fun c hc ↦ ?_)
      have hwc : tangentExtend v c = v ⟨c, (Finset.mem_erase.mp hc).1⟩ :=
        affineLift_coe 0 v ⟨c, (Finset.mem_erase.mp hc).1⟩
      rw [hwc, div_eq_mul_inv]
    · have hwl : tangentExtend v (lastCell I J) = -S := by
        simp [S]
      rw [hwl, div_eq_mul_inv]
  have hrow_diff :
      (∑ i : Fin I, (∑ a : ReducedCell I J, (if a.1.1 = i then v a else 0)) ^ 2 *
        (rowMarginal p i)⁻¹) -
      (∑ i : Fin I, (rowMarginal (tangentExtend v) i) ^ 2 / rowMarginal p i) =
      (R_I ^ 2 - (rowMarginal (tangentExtend v) (lastRow I)) ^ 2) *
        (rowMarginal p (lastRow I))⁻¹ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (lastRow I)]
    · simp only [R_I, div_eq_mul_inv]; ring
    · intro i _ hi
      rw [sum_row_reducedCell v i]
      simp [hi, div_eq_mul_inv]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have hcol_diff :
      (∑ j : Fin J, (∑ a : ReducedCell I J, (if a.1.2 = j then v a else 0)) ^ 2 *
        (colMarginal p j)⁻¹) -
      (∑ j : Fin J, (colMarginal (tangentExtend v) j) ^ 2 / colMarginal p j) =
      (C_J ^ 2 - (colMarginal (tangentExtend v) (lastCol J)) ^ 2) *
        (colMarginal p (lastCol J))⁻¹ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (lastCol J)]
    · simp only [C_J, div_eq_mul_inv]; ring
    · intro j _ hj
      rw [sum_col_reducedCell v j]
      simp [hj, div_eq_mul_inv]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hB : ⟪WithLp.toLp 2 v, (hessianB p).toEuclideanLin (WithLp.toLp 2 v)⟫ =
      S * (((p (lastCell I J))⁻¹ - (rowMarginal p (lastRow I))⁻¹ -
        (colMarginal p (lastCol J))⁻¹) * S +
        (rowMarginal p (lastRow I))⁻¹ * R_I + (colMarginal p (lastCol J))⁻¹ * C_J) :=
    quadForm_hessianB_eq p v
  have hC : ⟪WithLp.toLp 2 v, (hessianC p).toEuclideanLin (WithLp.toLp 2 v)⟫ =
      ((rowMarginal p (lastRow I))⁻¹ * R_I + (colMarginal p (lastCol J))⁻¹ * C_J) * S :=
    quadForm_hessianC_eq p v
  have hRI_sq : R_I ^ 2 - (rowMarginal (tangentExtend v) (lastRow I)) ^ 2 = S * (2 * R_I - S) := by
    rw [hRI]; ring
  have hCJ_sq : C_J ^ 2 - (colMarginal (tangentExtend v) (lastCol J)) ^ 2 = S * (2 * C_J - S) := by
    rw [hCJ]; ring
  have hrow_elim :
      (∑ i : Fin I, (∑ a : ReducedCell I J, (if a.1.1 = i then v a else 0)) ^ 2 *
        (rowMarginal p i)⁻¹) =
      (∑ i : Fin I, (rowMarginal (tangentExtend v) i) ^ 2 / rowMarginal p i) +
        (S * (2 * R_I - S)) * (rowMarginal p (lastRow I))⁻¹ := by
    rw [hRI_sq] at hrow_diff
    linarith [hrow_diff]
  have hcol_elim :
      (∑ j : Fin J, (∑ a : ReducedCell I J, (if a.1.2 = j then v a else 0)) ^ 2 *
        (colMarginal p j)⁻¹) =
      (∑ j : Fin J, (colMarginal (tangentExtend v) j) ^ 2 / colMarginal p j) +
        (S * (2 * C_J - S)) * (colMarginal p (lastCol J))⁻¹ := by
    rw [hCJ_sq] at hcol_diff
    linarith [hcol_diff]
  rw [hH, quadForm_hessianA_eq, hB, hC, hw_cell, hrow_elim, hcol_elim]
  ring

/-- Orthogonal residual sum-of-squares identity at an independent positive table `p`:
$$\sum_{i,j}\frac{w_{ij}^2}{p_{ij}} - \sum_i\frac{w_{i*}^2}{p_{i*}} -
\sum_j\frac{w_{*j}^2}{p_{*j}} =
\sum_{i,j}\frac{1}{p_{ij}}\left(w_{ij} -
\left(\frac{w_{i*}}{p_{i*}} + \frac{w_{*j}}{p_{*j}}\right)p_{ij}\right)^2$$
whenever $\sum_{i,j} w_{ij} = 0$ and $p_{ij} = p_{i*}p_{*j}$. -/
theorem sum_sq_div_sub_marginals_eq_sum_residual_sq {p : Fin I × Fin J → ℝ}
    (hp : IsPosJointProbTable p) (hind : ∀ c, p c = indepTable p c)
    {w : Fin I × Fin J → ℝ} (hw : ∑ c, w c = 0) :
    (∑ c : Fin I × Fin J, (w c) ^ 2 / p c) -
        (∑ i : Fin I, (rowMarginal w i) ^ 2 / rowMarginal p i) -
        (∑ j : Fin J, (colMarginal w j) ^ 2 / colMarginal p j) =
      ∑ c : Fin I × Fin J,
        (w c - (rowMarginal w c.1 / rowMarginal p c.1 +
          colMarginal w c.2 / colMarginal p c.2) * p c) ^ 2 / p c := by
  have hterm : ∀ c : Fin I × Fin J,
      (w c - (rowMarginal w c.1 / rowMarginal p c.1 +
        colMarginal w c.2 / colMarginal p c.2) * p c) ^ 2 / p c =
      (w c) ^ 2 / p c +
        ((rowMarginal w c.1) ^ 2 / (rowMarginal p c.1) ^ 2) * p c +
        ((colMarginal w c.2) ^ 2 / (colMarginal p c.2) ^ 2) * p c -
        2 * (rowMarginal w c.1 / rowMarginal p c.1) * w c -
        2 * (colMarginal w c.2 / colMarginal p c.2) * w c +
        2 * (rowMarginal w c.1 * colMarginal w c.2 /
          (rowMarginal p c.1 * colMarginal p c.2)) * p c := by
    intro c
    have hpc : p c ≠ 0 := (hp.1 c).ne'
    have hri : rowMarginal p c.1 ≠ 0 := (rowMarginal_pos hp.1 c.1).ne'
    have hcj : colMarginal p c.2 ≠ 0 := (colMarginal_pos hp.1 c.2).ne'
    field_simp [hpc, hri, hcj]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ c : Fin I × Fin J,
      ((rowMarginal w c.1) ^ 2 / (rowMarginal p c.1) ^ 2) * p c =
      ∑ i : Fin I, (rowMarginal w i) ^ 2 / rowMarginal p i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_i : (∑ j : Fin J, ((rowMarginal w i) ^ 2 / (rowMarginal p i) ^ 2) * p (i, j)) =
        ((rowMarginal w i) ^ 2 / (rowMarginal p i) ^ 2) * rowMarginal p i := by
      rw [← Finset.mul_sum, ← rowMarginal_def]
    rw [hsum_i]
    have hri : rowMarginal p i ≠ 0 := (rowMarginal_pos hp.1 i).ne'
    field_simp [hri]
  have hs2 : ∑ c : Fin I × Fin J,
      ((colMarginal w c.2) ^ 2 / (colMarginal p c.2) ^ 2) * p c =
      ∑ j : Fin J, (colMarginal w j) ^ 2 / colMarginal p j := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum_j : (∑ i : Fin I, ((colMarginal w j) ^ 2 / (colMarginal p j) ^ 2) * p (i, j)) =
        ((colMarginal w j) ^ 2 / (colMarginal p j) ^ 2) * colMarginal p j := by
      rw [← Finset.mul_sum, ← colMarginal_def]
    rw [hsum_j]
    have hcj : colMarginal p j ≠ 0 := (colMarginal_pos hp.1 j).ne'
    field_simp [hcj]
  have hs3 : ∑ c : Fin I × Fin J, 2 * (rowMarginal w c.1 / rowMarginal p c.1) * w c =
      2 * ∑ i : Fin I, (rowMarginal w i) ^ 2 / rowMarginal p i := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum, ← rowMarginal_def]
    ring
  have hs4 : ∑ c : Fin I × Fin J, 2 * (colMarginal w c.2 / colMarginal p c.2) * w c =
      2 * ∑ j : Fin J, (colMarginal w j) ^ 2 / colMarginal p j := by
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum, ← colMarginal_def]
    ring
  have hs5 : ∑ c : Fin I × Fin J,
      2 * (rowMarginal w c.1 * colMarginal w c.2 /
        (rowMarginal p c.1 * colMarginal p c.2)) * p c = 0 := by
    have heq : ∀ c : Fin I × Fin J,
        2 * (rowMarginal w c.1 * colMarginal w c.2 /
          (rowMarginal p c.1 * colMarginal p c.2)) * p c =
        2 * (rowMarginal w c.1 * colMarginal w c.2) := by
      intro c
      rw [hind c, indepTable_def]
      have hri : rowMarginal p c.1 ≠ 0 := (rowMarginal_pos hp.1 c.1).ne'
      have hcj : colMarginal p c.2 ≠ 0 := (colMarginal_pos hp.1 c.2).ne'
      field_simp [hri, hcj]
    simp_rw [heq, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_rowMarginal, sum_colMarginal, hw]
    ring
  rw [hs1, hs2, hs3, hs4, hs5]
  ring

/-- At any strictly positive independent probability table `p`, the reduced mutual information
Hessian `miHessian p` is positive semidefinite. -/
theorem posSemidef_miHessian {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    (miHessian p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_miHessian p, fun v ↦ ?_⟩
  have hinner : star v ⬝ᵥ (miHessian p).mulVec v =
      ⟪WithLp.toLp 2 v, (miHessian p).toEuclideanLin (WithLp.toLp 2 v)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hinner, inner_miHessian_eq hp v,
    sum_sq_div_sub_marginals_eq_sum_residual_sq hp hind (sum_affineLift 0 v)]
  exact Finset.sum_nonneg fun c _ ↦ div_nonneg (sq_nonneg (_ : ℝ)) (hp.1 c).le

/-- The reduced mutual information Hessian evaluated at `indepTable p` is positive
semidefinite for any strictly positive probability table `p`. -/
theorem posSemidef_miHessian_indepTable {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p) :
    (miHessian (indepTable p)).PosSemidef :=
  posSemidef_miHessian hp.indepTable fun c ↦ by
    simp [indepTable_def, rowMarginal_indepTable hp.2, colMarginal_indepTable hp.2]

end SymmetryAndQuadraticForm

section AppendixAAndStatistics

variable {I J : ℕ} [NeZero I] [NeZero J]

omit [NeZero I] [NeZero J] in
private theorem sum_indepTable_eq_one {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1) :
    ∑ c, indepTable p c = 1 := by
  rw [← sum_rowMarginal]
  simp only [rowMarginal_indepTable hsum, sum_rowMarginal, hsum]

private theorem sum_diff_indep_all {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1) :
    ∑ a : ReducedCell I J, restrictCell (p - indepTable p) a =
      (indepTable p) (lastCell I J) - p (lastCell I J) := by
  have hd_sum : ∑ c : Fin I × Fin J, (p - indepTable p) c = 0 := by
    simp [Finset.sum_sub_distrib, hsum, sum_indepTable_eq_one hsum]
  have hte := congr_fun (tangentExtend_restrictCell hd_sum) (lastCell I J)
  simp only [tangentExtend_lastCell, Pi.sub_apply] at hte
  linarith

private theorem sum_diff_indep_row {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1) (i : Fin I) :
    ∑ a : ReducedCell I J,
      (if a.1.1 = i then restrictCell (p - indepTable p) a else 0) =
      if i = lastRow I then (indepTable p) (lastCell I J) - p (lastCell I J) else 0 := by
  have hd_sum : ∑ c : Fin I × Fin J, (p - indepTable p) c = 0 := by
    simp [Finset.sum_sub_distrib, hsum, sum_indepTable_eq_one hsum]
  have h := sum_row_reducedCell (restrictCell (p - indepTable p)) i
  rw [tangentExtend_restrictCell hd_sum] at h
  have hmarg : rowMarginal (p - indepTable p) i = 0 := by
    rw [rowMarginal_def]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, ← rowMarginal_def,
      rowMarginal_indepTable hsum, sub_self]
  rw [hmarg, zero_add, sum_diff_indep_all hsum] at h
  exact h

private theorem sum_diff_indep_col {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1) (j : Fin J) :
    ∑ a : ReducedCell I J,
      (if a.1.2 = j then restrictCell (p - indepTable p) a else 0) =
      if j = lastCol J then (indepTable p) (lastCell I J) - p (lastCell I J) else 0 := by
  have hd_sum : ∑ c : Fin I × Fin J, (p - indepTable p) c = 0 := by
    simp [Finset.sum_sub_distrib, hsum, sum_indepTable_eq_one hsum]
  have h := sum_col_reducedCell (restrictCell (p - indepTable p)) j
  rw [tangentExtend_restrictCell hd_sum] at h
  have hmarg : colMarginal (p - indepTable p) j = 0 := by
    rw [colMarginal_def]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, ← colMarginal_def,
      colMarginal_indepTable hsum, sub_self]
  rw [hmarg, zero_add, sum_diff_indep_all hsum] at h
  exact h

/-- Quadratic expansion of the $A$ block of `miHessian p0` on `d = restrictCell (p - p0)`
(Appendix A.1, `\label{ap:godCalculus}`). -/
theorem inner_hessianA_eq {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1)
    (_hrow : ∀ i, 0 < rowMarginal p i) (_hcol : ∀ j, 0 < colMarginal p j) :
    let p0 := indepTable p
    let d : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell (p - p0))
    ⟪d, (hessianA p0).toEuclideanLin d⟫ =
      (∑ a : ReducedCell I J, (p a.1 - p0 a.1) ^ 2 / p0 a.1) -
        (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / rowMarginal p (lastRow I) -
        (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / colMarginal p (lastCol J) := by
  intro p0 d
  dsimp only [d]
  rw [quadForm_hessianA_eq]
  have hrow_term : ∑ i : Fin I,
      (∑ a : ReducedCell I J, (if a.1.1 = i then restrictCell (p - p0) a else 0)) ^ 2 *
        (rowMarginal p0 i)⁻¹ =
      (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / rowMarginal p (lastRow I) := by
    rw [Finset.sum_eq_single (lastRow I)]
    · rw [sum_diff_indep_row hsum (lastRow I)]
      simp only [↓reduceIte, p0, rowMarginal_indepTable hsum, div_eq_mul_inv]
      ring
    · intro i _ hi
      rw [sum_diff_indep_row hsum i]
      simp [hi]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have hcol_term : ∑ j : Fin J,
      (∑ a : ReducedCell I J, (if a.1.2 = j then restrictCell (p - p0) a else 0)) ^ 2 *
        (colMarginal p0 j)⁻¹ =
      (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / colMarginal p (lastCol J) := by
    rw [Finset.sum_eq_single (lastCol J)]
    · rw [sum_diff_indep_col hsum (lastCol J)]
      simp only [↓reduceIte, p0, colMarginal_indepTable hsum, div_eq_mul_inv]
      ring
    · intro j _ hj
      rw [sum_diff_indep_col hsum j]
      simp [hj]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  rw [hrow_term, hcol_term]
  simp [restrictCell_apply, div_eq_mul_inv]

/-- Quadratic expansion of the row-constant $B$ block of `miHessian p0` on
`d = restrictCell (p - p0)` (Appendix A.2, `\label{ap:godCalculus}`). -/
theorem inner_hessianB_eq {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1)
    (_hrow : ∀ i, 0 < rowMarginal p i) (_hcol : ∀ j, 0 < colMarginal p j) :
    let p0 := indepTable p
    let d : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell (p - p0))
    ⟪d, (hessianB p0).toEuclideanLin d⟫ =
      (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / p0 (lastCell I J) := by
  intro p0 d
  dsimp only [d]
  rw [quadForm_hessianB_eq, sum_diff_indep_all hsum, sum_diff_indep_row hsum (lastRow I),
    sum_diff_indep_col hsum (lastCol J)]
  simp only [↓reduceIte, p0, div_eq_mul_inv]
  ring

/-- Quadratic expansion of the column-constant $C$ block of `miHessian p0` on
`d = restrictCell (p - p0)` (Appendix A.3, `\label{ap:godCalculus}`). -/
theorem inner_hessianC_eq {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1)
    (_hrow : ∀ i, 0 < rowMarginal p i) (_hcol : ∀ j, 0 < colMarginal p j) :
    let p0 := indepTable p
    let d : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell (p - p0))
    ⟪d, (hessianC p0).toEuclideanLin d⟫ =
      (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / rowMarginal p (lastRow I) +
        (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / colMarginal p (lastCol J) := by
  intro p0 d
  dsimp only [d]
  rw [quadForm_hessianC_eq, sum_diff_indep_all hsum, sum_diff_indep_row hsum (lastRow I),
    sum_diff_indep_col hsum (lastCol J)]
  simp only [↓reduceIte, p0, rowMarginal_indepTable hsum, colMarginal_indepTable hsum,
    div_eq_mul_inv]
  ring

/-- Combined quadratic expansion of $B + C$ on `d = restrictCell (p - p0)`
(Appendix A.4, `\label{ap:godCalculus}`). -/
theorem inner_hessianB_add_hessianC_eq {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1)
    (hrow : ∀ i, 0 < rowMarginal p i) (hcol : ∀ j, 0 < colMarginal p j) :
    let p0 := indepTable p
    let d : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell (p - p0))
    ⟪d, (hessianB p0 + hessianC p0).toEuclideanLin d⟫ =
      (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / p0 (lastCell I J) +
        (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / rowMarginal p (lastRow I) +
        (p (lastCell I J) - p0 (lastCell I J)) ^ 2 / colMarginal p (lastCol J) := by
  intro p0 d
  rw [map_add, LinearMap.add_apply, inner_add_right,
    inner_hessianB_eq hsum hrow hcol, inner_hessianC_eq hsum hrow hcol]
  ring

/-- Complete quadratic-form identity for `miHessian (indepTable p)` on `p - indepTable p`
(Appendix A.5, `\label{ap:godCalculus}`):
$$(\bm{p} - \bm{p}^*)^\top H\big|_{\bm{p}^*} (\bm{p} - \bm{p}^*) =
\sum_{i,j=1}^{I,J} \frac{(p_{ij} - p^*_{ij})^2}{p^*_{ij}}.$$ -/
theorem quadForm_miHessian_indepTable_eq {p : Fin I × Fin J → ℝ} (hsum : ∑ c, p c = 1)
    (hrow : ∀ i, 0 < rowMarginal p i) (hcol : ∀ j, 0 < colMarginal p j) :
    let p0 := indepTable p
    let d : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell (p - p0))
    ⟪d, (miHessian p0).toEuclideanLin d⟫ =
      ∑ c : Fin I × Fin J, (p c - p0 c) ^ 2 / p0 c := by
  intro p0 d
  have hsplit_h : miHessian p0 = hessianA p0 + (hessianB p0 + hessianC p0) := by
    rw [miHessian_def, add_assoc]
  rw [hsplit_h, map_add, LinearMap.add_apply, inner_add_right,
    inner_hessianA_eq hsum hrow hcol, inner_hessianB_add_hessianC_eq hsum hrow hcol]
  have hsum_split := Finset.add_sum_erase Finset.univ
    (fun c : Fin I × Fin J ↦ (p c - p0 c) ^ 2 / p0 c)
    (Finset.mem_univ (lastCell I J))
  have herase : ∑ c ∈ Finset.univ.erase (lastCell I J), (p c - p0 c) ^ 2 / p0 c =
      ∑ a : ReducedCell I J, (p a.1 - p0 a.1) ^ 2 / p0 a.1 :=
    Finset.sum_bij (fun c hc ↦ ⟨c, (Finset.mem_erase.mp hc).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun a _ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hsum_split, herase]
  ring

/-- Equality of the plug-in mutual-information quadratic statistic $T_n^{2,\mathrm{plug}}$ and
Pearson's chi-square independence statistic $\chi_n^2$ (Section 3.1, Eq. (10)). -/
theorem testStatTwoPlugIn_eq_pearsonChiSqStat {n : ℕ} (hn : 0 < n)
    {counts : Fin I × Fin J → ℕ} (hsum : ∑ c, counts c = n)
    (hrow : ∀ i, 0 < rowCount counts i) (hcol : ∀ j, 0 < colCount counts j) :
    testStatTwoPlugIn n counts = pearsonChiSqStat n counts := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_p : ∑ c, empiricalTable n counts c = 1 := sum_empiricalTable hn hsum
  have hrow_p : ∀ i, 0 < rowMarginal (empiricalTable n counts) i := fun i ↦ by
    rw [rowMarginal_empiricalTable]
    exact div_pos (Nat.cast_pos.mpr (hrow i)) hn_pos
  have hcol_p : ∀ j, 0 < colMarginal (empiricalTable n counts) j := fun j ↦ by
    rw [colMarginal_empiricalTable]
    exact div_pos (Nat.cast_pos.mpr (hcol j)) hn_pos
  change (n : ℝ) *
      ⟪WithLp.toLp 2
          (restrictCell (empiricalTable n counts - indepTable (empiricalTable n counts))),
        (miHessian (indepTable (empiricalTable n counts))).toEuclideanLin
          (WithLp.toLp 2
            (restrictCell (empiricalTable n counts - indepTable (empiricalTable n counts))))⟫ =
    ∑ c : Fin I × Fin J,
      ((n : ℝ) * empiricalTable n counts c -
        (n : ℝ) * indepTable (empiricalTable n counts) c) ^ 2 /
      ((n : ℝ) * indepTable (empiricalTable n counts) c)
  rw [quadForm_miHessian_indepTable_eq hsum_p hrow_p hcol_p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [hn_ne]

/-- Exact identity $G_n^2 = -2 \ln \Lambda = 2n\,\mathrm{MI}(\hat{\bm{p}}_n)$ between the
likelihood-ratio independence statistic and empirical mutual information
(Section 3.1, Eq. (9)). -/
theorem gSqStat_eq_two_mul_tableMI {n : ℕ} (hn : 0 < n)
    {counts : Fin I × Fin J → ℕ} (hsum : ∑ c, counts c = n)
    (hpos : ∀ c, 0 < counts c) :
    gSqStat n counts = 2 * (n : ℝ) * tableMI (empiricalTable n counts) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrow_pos : ∀ i, 0 < (rowCount counts i : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Finset.sum_pos (fun j _ ↦ hpos (i, j)) Finset.univ_nonempty)
  have hcol_pos : ∀ j, 0 < (colCount counts j : ℝ) := fun j ↦
    Nat.cast_pos.mpr (Finset.sum_pos (fun i _ ↦ hpos (i, j)) Finset.univ_nonempty)
  have hnum_ne :
      (∏ c : Fin I × Fin J, ((rowCount counts c.1 * colCount counts c.2 : ℝ) ^ counts c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦
      pow_ne_zero _ (mul_pos (hrow_pos c.1) (hcol_pos c.2)).ne'
  have hden2_ne : (∏ c : Fin I × Fin J, ((counts c : ℝ) ^ counts c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦
      pow_ne_zero _ (Nat.cast_pos.mpr (hpos c)).ne'
  have hden_ne : (n : ℝ) ^ n * (∏ c : Fin I × Fin J, ((counts c : ℝ) ^ counts c)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hn_pos.ne') hden2_ne
  change -2 * Real.log
      ((∏ c : Fin I × Fin J, ((rowCount counts c.1 * colCount counts c.2 : ℝ) ^ counts c)) /
        ((n : ℝ) ^ n * ∏ c : Fin I × Fin J, ((counts c : ℝ) ^ counts c))) =
    2 * (n : ℝ) * tableMI (empiricalTable n counts)
  rw [Real.log_div hnum_ne hden_ne, Real.log_mul (pow_ne_zero _ hn_pos.ne') hden2_ne,
    Real.log_pow,
    Real.log_prod fun c _ ↦ pow_ne_zero _ (mul_pos (hrow_pos c.1) (hcol_pos c.2)).ne',
    Real.log_prod fun c _ ↦ pow_ne_zero _ (Nat.cast_pos.mpr (hpos c)).ne']
  have hn_sum : (n : ℝ) = ∑ c : Fin I × Fin J, (counts c : ℝ) := by exact_mod_cast hsum.symm
  rw [hn_sum, Finset.sum_mul, tableMI_def, Finset.mul_sum]
  have hterm : ∀ c : Fin I × Fin J,
      2 * (∑ e : Fin I × Fin J, (counts e : ℝ)) *
        (empiricalTable n counts c *
          Real.log (empiricalTable n counts c / indepTable (empiricalTable n counts) c)) =
      2 * ((counts c : ℝ) * Real.log (counts c : ℝ) + (counts c : ℝ) * Real.log (n : ℝ) -
        (counts c : ℝ) * Real.log (rowCount counts c.1 * colCount counts c.2 : ℝ)) := by
    intro c
    rw [← hn_sum]
    have hcnt_pos : (0 : ℝ) < (counts c : ℝ) := Nat.cast_pos.mpr (hpos c)
    have hemp : empiricalTable n counts c = (counts c : ℝ) / (n : ℝ) := rfl
    have hind : indepTable (empiricalTable n counts) c =
        ((rowCount counts c.1 : ℝ) / (n : ℝ)) * ((colCount counts c.2 : ℝ) / (n : ℝ)) := by
      simp [indepTable_def]
    have hratio : empiricalTable n counts c / indepTable (empiricalTable n counts) c =
        ((counts c : ℝ) * (n : ℝ)) /
          ((rowCount counts c.1 : ℝ) * (colCount counts c.2 : ℝ)) := by
      rw [hemp, hind]
      field_simp [hn_pos.ne', (hrow_pos c.1).ne', (hcol_pos c.2).ne']
    rw [hratio, Real.log_div (mul_pos hcnt_pos hn_pos).ne'
        (mul_pos (hrow_pos c.1) (hcol_pos c.2)).ne',
      Real.log_mul hcnt_pos.ne' hn_pos.ne', hemp]
    field_simp [hn_pos.ne']
  simp_rw [hterm, Real.log_pow, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [← hn_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Equality $G_n^2 = T_n^1$ under any null table `p0` with `tableMI p0 = 0`
(Section 3.1, Eq. (9)). -/
theorem gSqStat_eq_testStatOne {n : ℕ} (hn : 0 < n)
    {counts : Fin I × Fin J → ℕ} (hsum : ∑ c, counts c = n)
    (hpos : ∀ c, 0 < counts c) {p0 : Fin I × Fin J → ℝ} (hp0 : tableMI p0 = 0) :
    gSqStat n counts = testStatOne n p0 counts := by
  change gSqStat n counts = 2 * (n : ℝ) * (tableMI (empiricalTable n counts) - tableMI p0)
  rw [gSqStat_eq_two_mul_tableMI hn hsum hpos, hp0, sub_zero]

end AppendixAAndStatistics

section TaylorRemainder

variable {I J : ℕ} [NeZero I] [NeZero J]

/-- Third-order remainder $R(\bm{p}, \bm{p}^0)$ in the second-order Taylor expansion of mutual
information around an independence table $\bm{p}^0$ (Section 3.1, Eq. (11), `\label{eq:explicit}`):
$$R(\bm{p}, \bm{p}^0) = \mathrm{MI}(\bm{p}) - \frac{1}{2}\sum_{i,j=1}^{I,J}
\frac{(p_{ij} - p^0_{ij})^2}{p^0_{ij}}.$$ -/
def miTaylorRemainder (p p0 : Fin I × Fin J → ℝ) : ℝ :=
  tableMI p - (1 / 2) * ∑ c : Fin I × Fin J, (p c - p0 c) ^ 2 / p0 c

omit [NeZero I] [NeZero J] in
/-- Definitional unfolding of `miTaylorRemainder`. -/
theorem miTaylorRemainder_def (p p0 : Fin I × Fin J → ℝ) :
    miTaylorRemainder p p0 =
      tableMI p - (1 / 2) * ∑ c : Fin I × Fin J, (p c - p0 c) ^ 2 / p0 c :=
  rfl

omit [NeZero I] [NeZero J] in
/-- Evaluation of `miTaylorRemainder`. -/
@[simp]
theorem miTaylorRemainder_apply (p p0 : Fin I × Fin J → ℝ) :
    miTaylorRemainder p p0 =
      tableMI p - (1 / 2) * ∑ c : Fin I × Fin J, (p c - p0 c) ^ 2 / p0 c :=
  rfl

/-- Exact decomposition relating $2n\,\mathrm{MI}(\hat{\bm{p}}_n)$ to Pearson's $\chi_n^2$ and
the third-order remainder (Section 3.1, Eq. (11), `\label{eq:explicit}`). -/
theorem two_mul_tableMI_eq_pearsonChiSqStat_add_remainder {n : ℕ} (hn : 0 < n)
    {counts : Fin I × Fin J → ℕ} (hsum : ∑ c, counts c = n)
    (hrow : ∀ i, 0 < rowCount counts i) (hcol : ∀ j, 0 < colCount counts j) :
    2 * (n : ℝ) * tableMI (empiricalTable n counts) =
      pearsonChiSqStat n counts +
        2 * (n : ℝ) *
          miTaylorRemainder (empiricalTable n counts)
            (indepTable (empiricalTable n counts)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_p : ∑ c, empiricalTable n counts c = 1 := sum_empiricalTable hn hsum
  have hrow_p : ∀ i, 0 < rowMarginal (empiricalTable n counts) i := fun i ↦ by
    rw [rowMarginal_empiricalTable]
    exact div_pos (Nat.cast_pos.mpr (hrow i)) hn_pos
  have hcol_p : ∀ j, 0 < colMarginal (empiricalTable n counts) j := fun j ↦ by
    rw [colMarginal_empiricalTable]
    exact div_pos (Nat.cast_pos.mpr (hcol j)) hn_pos
  rw [← testStatTwoPlugIn_eq_pearsonChiSqStat hn hsum hrow hcol]
  change 2 * (n : ℝ) * tableMI (empiricalTable n counts) =
    (n : ℝ) *
        ⟪WithLp.toLp 2
            (restrictCell (empiricalTable n counts - indepTable (empiricalTable n counts))),
          (miHessian (indepTable (empiricalTable n counts))).toEuclideanLin
            (WithLp.toLp 2
              (restrictCell (empiricalTable n counts - indepTable (empiricalTable n counts))))⟫ +
      2 * (n : ℝ) *
        miTaylorRemainder (empiricalTable n counts) (indepTable (empiricalTable n counts))
  rw [quadForm_miHessian_indepTable_eq hsum_p hrow_p hcol_p, miTaylorRemainder_apply]
  ring

/-- Exact relation $G_n^2 = \chi_n^2 + 2n R(\hat{\bm{p}}_n, \hat{\bm{p}}_n^*)$ between the
log-likelihood ratio statistic and Pearson's chi-square statistic (Section 3.1, Eq. (11),
`\label{eq:explicit}`). -/
theorem gSqStat_eq_pearsonChiSqStat_add_remainder {n : ℕ} (hn : 0 < n)
    {counts : Fin I × Fin J → ℕ} (hsum : ∑ c, counts c = n)
    (hpos : ∀ c, 0 < counts c) :
    gSqStat n counts =
      pearsonChiSqStat n counts +
        2 * (n : ℝ) *
          miTaylorRemainder (empiricalTable n counts)
            (indepTable (empiricalTable n counts)) := by
  have hrow : ∀ i, 0 < rowCount counts i := fun i ↦
    Finset.sum_pos (fun j _ ↦ hpos (i, j)) Finset.univ_nonempty
  have hcol : ∀ j, 0 < colCount counts j := fun j ↦
    Finset.sum_pos (fun i _ ↦ hpos (i, j)) Finset.univ_nonempty
  rw [gSqStat_eq_two_mul_tableMI hn hsum hpos,
    two_mul_tableMI_eq_pearsonChiSqStat_add_remainder hn hsum hrow hcol]

/-- Explicit cubic bound constant $C(\bm{p}^0) = 4(IJ)^3 \sum_{i,j} (p^0_{ij})^{-2}$ for the
third-order Taylor remainder around $\bm{p}^0$ (Section 3.1, line 362). -/
def thirdOrderBoundConst (p0 : Fin I × Fin J → ℝ) : ℝ :=
  4 * ((I * J : ℝ) ^ 3) * ∑ c : Fin I × Fin J, ((p0 c) ^ 2)⁻¹

omit [NeZero I] [NeZero J] in
/-- Definitional unfolding of `thirdOrderBoundConst`. -/
theorem thirdOrderBoundConst_def (p0 : Fin I × Fin J → ℝ) :
    thirdOrderBoundConst p0 =
      4 * ((I * J : ℝ) ^ 3) * ∑ c : Fin I × Fin J, ((p0 c) ^ 2)⁻¹ :=
  rfl

/-- Positivity of `thirdOrderBoundConst p0` for any strictly positive probability table `p0`. -/
theorem thirdOrderBoundConst_pos {p0 : Fin I × Fin J → ℝ} (hp0 : IsPosJointProbTable p0) :
    0 < thirdOrderBoundConst p0 := by
  rw [thirdOrderBoundConst_def]
  have hI : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (NeZero.pos I)
  have hJ : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hsum : 0 < ∑ c : Fin I × Fin J, ((p0 c) ^ 2)⁻¹ :=
    Finset.sum_pos (fun c _ ↦ inv_pos.mpr (sq_pos_of_pos (hp0.1 c))) Finset.univ_nonempty
  positivity

private theorem abs_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} (hf0 : f 0 = 0) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t ∧ |f' t| ≤ M) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa [hf0] using hM
  · have hcont : ContinuousOn f (Set.Icc 0 t) := fun x hx ↦
      (hf x ⟨hx.1, hx.2.trans ht.2⟩).1.continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo 0 t, HasDerivAt f (f' x) x := fun x hx ↦
      (hf x ⟨hx.1.le, hx.2.le.trans ht.2⟩).1
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht_pos hcont hdiff
    rw [hf0, sub_zero, sub_zero] at hslope
    have hft : f t = f' ξ * t := (div_eq_iff ht_pos.ne').mp hslope.symm
    have hξM : |f' ξ| ≤ M := (hf ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩).2
    calc |f t| = |f' ξ * t| := by rw [hft]
      _ = |f' ξ| * t := by rw [abs_mul, abs_of_pos ht_pos]
      _ ≤ M * 1 := mul_le_mul hξM ht.2 ht_pos.le hM
      _ = M := mul_one M

private theorem hasDerivAt_inv_affine {x₀ Δ t : ℝ} (hx : x₀ + t * Δ ≠ 0) :
    HasDerivAt (fun s ↦ (x₀ + s * Δ)⁻¹) (-Δ / (x₀ + t * Δ) ^ 2) t := by
  have haff : HasDerivAt (fun s ↦ x₀ + s * Δ) Δ t := by
    simpa using ((hasDerivAt_id t).mul_const Δ).const_add x₀
  convert haff.inv hx using 1

private theorem abs_cell_le_card_mul_norm {δ : Fin I × Fin J → ℝ} (hδ : ∑ c, δ c = 0)
    (c : Fin I × Fin J) :
    |δ c| ≤ (I * J : ℝ) * ‖WithLp.toLp 2 (restrictCell δ)‖ := by
  let u : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell δ)
  have hnorm_sq : ‖u‖ ^ 2 = ∑ a : ReducedCell I J, (δ a.1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [u, Real.norm_eq_abs, sq_abs]
  have ha_le : ∀ a : ReducedCell I J, |δ a.1| ≤ ‖u‖ := by
    intro a
    have hsq : |δ a.1| ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [sq_abs, hnorm_sq]
      exact Finset.single_le_sum (fun e _ ↦ sq_nonneg (δ e.1)) (Finset.mem_univ a)
    nlinarith [norm_nonneg u, abs_nonneg (δ a.1)]
  have hIJ : (1 : ℝ) ≤ (I * J : ℝ) := by
    have hI : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast (NeZero.pos I)
    have hJ : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (NeZero.pos J)
    nlinarith
  by_cases hcl : c = lastCell I J
  · subst hcl
    have hlast : δ (lastCell I J) = -∑ a : ReducedCell I J, δ a.1 := by
      have h := congr_fun (tangentExtend_restrictCell hδ) (lastCell I J)
      simp only [tangentExtend_lastCell, restrictCell_apply] at h
      linarith
    rw [hlast, abs_neg]
    calc |∑ a : ReducedCell I J, δ a.1|
        ≤ ∑ a : ReducedCell I J, |δ a.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : ReducedCell I J, ‖u‖ := Finset.sum_le_sum fun a _ ↦ ha_le a
      _ = (Fintype.card (ReducedCell I J) : ℝ) * ‖u‖ := by simp
      _ ≤ (I * J : ℝ) * ‖u‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
        rw [card_reducedCell]
        have hsub : ((I * J - 1 : ℕ) : ℝ) ≤ ((I * J : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le _ _)
        push_cast at hsub
        exact hsub
  · calc |δ c| = |δ (⟨c, hcl⟩ : ReducedCell I J).1| := rfl
      _ ≤ ‖u‖ := ha_le ⟨c, hcl⟩
      _ ≤ (I * J : ℝ) * ‖u‖ := by nlinarith [norm_nonneg u]

/-- Cubic upper bound on the third-order Taylor remainder `miTaylorRemainder p p0` in a
neighborhood of an independent strictly positive probability table `p0 = indepTable p`
(Section 3.1, Eq. (11) and line 362):
$$|R(\bm{p}, \bm{p}^0)| \le C(\bm{p}^0) \|\bm{p} - \bm{p}^0\|_2^3.$$ -/
theorem abs_miTaylorRemainder_le_cubic {p0 : Fin I × Fin J → ℝ}
    (hp0 : IsPosJointProbTable p0) {p : Fin I × Fin J → ℝ}
    (hsum : ∑ c, p c = 1) (hp_indep : p0 = indepTable p)
    (hlower : ∀ c, p0 c / 2 ≤ p c) :
    |miTaylorRemainder p p0| ≤
      thirdOrderBoundConst p0 * ‖WithLp.toLp 2 (restrictCell (p - p0))‖ ^ 3 := by
  let δ : Fin I × Fin J → ℝ := p - p0
  have hδ_sum : ∑ c, δ c = 0 := by simp [δ, Finset.sum_sub_distrib, hsum, hp0.2]
  have hrow_eq : ∀ i, rowMarginal p i = rowMarginal p0 i := fun i ↦ by
    rw [hp_indep, rowMarginal_indepTable hsum]
  have hcol_eq : ∀ j, colMarginal p j = colMarginal p0 j := fun j ↦ by
    rw [hp_indep, colMarginal_indepTable hsum]
  have hδ_row : ∀ i, rowMarginal δ i = 0 := fun i ↦ by
    dsimp only [δ]
    rw [rowMarginal_def]
    simp [Pi.sub_apply, Finset.sum_sub_distrib, ← rowMarginal_def, hrow_eq]
  have hδ_col : ∀ j, colMarginal δ j = 0 := fun j ↦ by
    dsimp only [δ]
    rw [colMarginal_def]
    simp [Pi.sub_apply, Finset.sum_sub_distrib, ← colMarginal_def, hcol_eq]
  have hpos_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c, p0 c / 2 ≤ p0 c + t * δ c := by
    intro t ht c
    have h1 : p0 c + t * δ c = (1 - t) * p0 c + t * p c := by simp [δ]; ring
    rw [h1]
    have h2 : (1 - t) * p0 c + t * (p0 c / 2) ≤ (1 - t) * p0 c + t * p c :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hlower c) ht.1) _
    nlinarith [ht.2, hp0.1 c]
  have hpos_strict : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c, 0 < p0 c + t * δ c := fun t ht c ↦
    lt_of_lt_of_le (half_pos (hp0.1 c)) (hpos_seg t ht c)
  let g₀ : ℝ → ℝ := fun t ↦ tableMI (fun c ↦ p0 c + t * δ c)
  let g₁ : ℝ → ℝ := fun t ↦
    (∑ c, δ c * Real.log (p0 c + t * δ c)) -
      (∑ i, rowMarginal δ i * Real.log (rowMarginal p0 i + t * rowMarginal δ i)) -
      (∑ j, colMarginal δ j * Real.log (colMarginal p0 j + t * colMarginal δ j))
  let g₂ : ℝ → ℝ := fun t ↦ ∑ c, (δ c) ^ 2 / (p0 c + t * δ c)
  let g₃ : ℝ → ℝ := fun t ↦ ∑ c, -((δ c) ^ 3) / (p0 c + t * δ c) ^ 2
  have hg₀_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g₀ (g₁ t) t := fun t ht ↦
    hasDerivAt_tableMI_line hδ_sum (hpos_strict t ht)
  have hg₁_simp : ∀ t, g₁ t = ∑ c, δ c * Real.log (p0 c + t * δ c) := fun t ↦ by
    simp [g₁, hδ_row, hδ_col]
  have hg₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    have heq : g₁ = fun s ↦ ∑ c, δ c * Real.log (p0 c + s * δ c) := funext hg₁_simp
    rw [heq]
    have hsum_d := HasDerivAt.sum (u := Finset.univ)
      (A := fun c s ↦ δ c * Real.log (p0 c + s * δ c))
      (A' := fun c ↦ δ c * (δ c / (p0 c + t * δ c))) fun c _ ↦ by
        have haff : HasDerivAt (fun s ↦ p0 c + s * δ c) (δ c) t := by
          simpa using ((hasDerivAt_id t).mul_const (δ c)).const_add (p0 c)
        exact (haff.log (hpos_strict t ht c).ne').const_mul (δ c)
    have hfn : (∑ c : Fin I × Fin J, fun s ↦ δ c * Real.log (p0 c + s * δ c)) =
        fun s ↦ ∑ c, δ c * Real.log (p0 c + s * δ c) := by
      ext s; simp
    have hderiv_eq : (∑ c : Fin I × Fin J, δ c * (δ c / (p0 c + t * δ c))) = g₂ t := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hfn] at hsum_d
    rwa [← hderiv_eq]
  have hg₂_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g₂ (g₃ t) t := by
    intro t ht
    have hsum_d := HasDerivAt.sum (u := Finset.univ)
      (A := fun c s ↦ (δ c) ^ 2 * (p0 c + s * δ c)⁻¹)
      (A' := fun c ↦ (δ c) ^ 2 * (-δ c / (p0 c + t * δ c) ^ 2)) fun c _ ↦
        (hasDerivAt_inv_affine (hpos_strict t ht c).ne').const_mul ((δ c) ^ 2)
    have hfn : (∑ c : Fin I × Fin J, fun s ↦ (δ c) ^ 2 * (p0 c + s * δ c)⁻¹) =
        fun s ↦ ∑ c, (δ c) ^ 2 * (p0 c + s * δ c)⁻¹ := by
      ext s; simp
    have hg₂_eq : g₂ = fun s ↦ ∑ c, (δ c) ^ 2 * (p0 c + s * δ c)⁻¹ := by
      ext s; simp [g₂, div_eq_mul_inv]
    have hderiv_eq : (∑ c : Fin I × Fin J, (δ c) ^ 2 * (-δ c / (p0 c + t * δ c) ^ 2)) = g₃ t := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hfn] at hsum_d
    rw [hg₂_eq, ← hderiv_eq]
    exact hsum_d
  let M : ℝ := thirdOrderBoundConst p0 * ‖WithLp.toLp 2 (restrictCell δ)‖ ^ 3
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (thirdOrderBoundConst_pos hp0).le (pow_nonneg (norm_nonneg _) 3)
  have hg₃_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₃ t| ≤ M := by
    intro t ht
    calc |g₃ t| ≤ ∑ c : Fin I × Fin J, |-((δ c) ^ 3) / (p0 c + t * δ c) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin I × Fin J,
            4 * ((I * J : ℝ) ^ 3 * ‖WithLp.toLp 2 (restrictCell δ)‖ ^ 3) *
              ((p0 c) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_div, abs_neg, abs_pow, abs_pow, abs_of_pos (hpos_strict t ht c)]
          have hden : (p0 c) ^ 2 / 4 ≤ (p0 c + t * δ c) ^ 2 := by
            have := hpos_seg t ht c
            nlinarith [hp0.1 c]
          have hden_pos : 0 < (p0 c) ^ 2 / 4 := by positivity [hp0.1 c]
          have hnum : |δ c| ^ 3 ≤ ((I * J : ℝ) * ‖WithLp.toLp 2 (restrictCell δ)‖) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_cell_le_card_mul_norm hδ_sum c) 3
          calc |δ c| ^ 3 / (p0 c + t * δ c) ^ 2
              ≤ |δ c| ^ 3 / ((p0 c) ^ 2 / 4) :=
                div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) 3) hden_pos hden
            _ = 4 * |δ c| ^ 3 * ((p0 c) ^ 2)⁻¹ := by field_simp [(hp0.1 c).ne']
            _ ≤ 4 * ((I * J : ℝ) * ‖WithLp.toLp 2 (restrictCell δ)‖) ^ 3 * ((p0 c) ^ 2)⁻¹ := by
                gcongr
            _ = 4 * ((I * J : ℝ) ^ 3 * ‖WithLp.toLp 2 (restrictCell δ)‖ ^ 3) *
                  ((p0 c) ^ 2)⁻¹ := by ring
      _ = M := by
          simp only [M, thirdOrderBoundConst_def, ← Finset.mul_sum]
          ring
  have hstep2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₂ t - g₂ 0| ≤ M :=
    @abs_le_of_hasDerivAt_bound (fun t ↦ g₂ t - g₂ 0) g₃ (sub_self _) M hM_nonneg fun t ht ↦
      ⟨(hg₂_deriv t ht).sub_const _, hg₃_bound t ht⟩
  have hg₁_zero : g₁ 0 = 0 := by
    rw [hg₁_simp 0]
    have hp0c : ∀ c : Fin I × Fin J, p0 c = indepTable p0 c := fun c ↦ by
      rw [hp_indep, indepTable_def, indepTable_def, rowMarginal_indepTable hsum,
        colMarginal_indepTable hsum]
    have hterm : ∀ c : Fin I × Fin J,
        δ c * Real.log (p0 c + 0 * δ c) =
          δ c * Real.log (rowMarginal p0 c.1) + δ c * Real.log (colMarginal p0 c.2) := by
      intro c
      rw [zero_mul, add_zero, hp0c c, indepTable_def,
        Real.log_mul (rowMarginal_pos hp0.1 c.1).ne' (colMarginal_pos hp0.1 c.2).ne', mul_add]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : ∑ c : Fin I × Fin J, δ c * Real.log (rowMarginal p0 c.1) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [← Finset.sum_mul, ← rowMarginal_def, hδ_row i, zero_mul]
    have hs2 : ∑ c : Fin I × Fin J, δ c * Real.log (colMarginal p0 c.2) = 0 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [← Finset.sum_mul, ← colMarginal_def, hδ_col j, zero_mul]
    rw [hs1, hs2, add_zero]
  have hstep1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₁ t - g₂ 0 * t| ≤ M :=
    @abs_le_of_hasDerivAt_bound (fun t ↦ g₁ t - g₂ 0 * t) (fun t ↦ g₂ t - g₂ 0)
      (by simp [hg₁_zero]) M hM_nonneg fun t ht ↦ by
      refine ⟨?_, hstep2 t ht⟩
      convert (hg₁_deriv t ht).sub ((hasDerivAt_id t).const_mul (g₂ 0)) using 1
      · ext s; simp
      · ring
  have hg₀_zero : g₀ 0 = 0 := by
    have hp0c : ∀ c : Fin I × Fin J, p0 c = indepTable p0 c := fun c ↦ by
      rw [hp_indep, indepTable_def, indepTable_def, rowMarginal_indepTable hsum,
        colMarginal_indepTable hsum]
    simpa [g₀] using (tableMI_eq_zero_iff hp0).mpr hp0c
  have hg₀_one : g₀ 1 = tableMI p := by
    have h1 : (fun c ↦ p0 c + 1 * δ c) = p := by ext c; simp [δ]
    dsimp only [g₀]
    rw [h1]
  have hg₂_zero : g₂ 0 = ∑ c : Fin I × Fin J, (p c - p0 c) ^ 2 / p0 c := by
    simp [g₂, δ]
  have hstep0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₀ t - (1 / 2) * g₂ 0 * t ^ 2| ≤ M :=
    @abs_le_of_hasDerivAt_bound (fun t ↦ g₀ t - (1 / 2) * g₂ 0 * t ^ 2) (fun t ↦ g₁ t - g₂ 0 * t)
      (by simp [hg₀_zero]) M hM_nonneg fun t ht ↦ by
      refine ⟨?_, hstep1 t ht⟩
      have hquad : HasDerivAt (fun s : ℝ ↦ (1 / 2) * g₂ 0 * s ^ 2) (g₂ 0 * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * g₂ 0)) using 1
        ring
      exact (hg₀_deriv t ht).sub hquad
  have hfinal := hstep0 1 ⟨zero_le_one, le_rfl⟩
  rw [hg₀_one, hg₂_zero, one_pow, mul_one] at hfinal
  simpa [miTaylorRemainder_apply, M, δ] using hfinal

end TaylorRemainder

end Papers.arxiv_2607_18425
