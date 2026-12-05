module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2610_16295.Defs
public import Papers.arxiv_2610_16295.QueryProg

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial and Piecewise-Polynomial Interpolation Subroutines

Deterministic Lagrange and piecewise-polynomial approximation subroutines for first-order and
zeroth-order optimization of $p$-th order Hölder smooth functions on $\mathbb{R}$, proved under
standard Lean axioms from Sections 5 and 7 (and Appendices D.2 and F.1) of Huanjian Zhou and
Taiji Suzuki, *On the Complexity of Finding Stationary Points of $p$-th Order Hölder Smooth
Functions in One Dimension* (`arXiv:2610.16295v1`, `arxiv.tex`).

## Main declarations

- **Equispaced Lagrange interpolation**:
  - `equiNode`, `equiNode_zero`, `equiNode_last`, `equiNode_mem_Icc`, `equiNode_injective`:
    equispaced nodes on `[c, d]` and pairwise separation bounds.
  - `abs_eval_lagrange_basis_le`, `abs_eval_derivative_lagrange_basis_le`: explicit closed-form
    supremum bounds on Lagrange basis polynomials and their derivatives over `[c, d]`.
  - `abs_sub_eval_lagrange_interpolate_le`, `abs_eval_derivative_sub_interpolate_le`: uniform
    value and derivative error estimates for equispaced Lagrange interpolation via polynomial
    reproduction.
- **Taylor polynomial remainder under Hölder smoothness**:
  - `taylorPoly`, `degree_taylorPoly_lt`, `derivative_taylorPoly_succ`: Taylor polynomial of
    order `n` at `c` and compatibility with `Polynomial.derivative`.
  - `abs_sub_eval_taylorPoly_le`, `abs_deriv_sub_eval_taylorPoly_le`: uniform remainder bounds
    on `[c, d]` when `iteratedDeriv r f` is `βr`-Hölder continuous with unit seminorm.
- **Piecewise-polynomial derivative approximation**:
  - `PiecewisePoly`, `PiecewisePoly.eval`, `PiecewisePoly.continuous_eval`: continuous
    piecewise-polynomial carrier on uniform meshes.
  - `derivInterpConst`, `approxDerivativeTree`, `approxDerivativeTree_spec`,
    `derivative_interpolation_approx`: deterministic derivative-query subroutine constructing a
    continuous piecewise polynomial approximating `deriv f` within `δ` on `[a, b]`.
- **Function-value polynomial approximation**:
  - `valueInterpConst`, `approxValueTree`, `approxValueTree_spec`,
    `value_interpolation_approx`: deterministic function-value query subroutine constructing an
    interpolating polynomial whose derivative approximates `deriv f` on `[a, b]`.

## Source correspondence

- `arxiv.tex`, Section 5 (`lmm:derivative-interpolation`,
  lines 1221–1232) and Appendix D.2 (`app:derivative-interpolation`, lines 2427–2508):
  `PiecewisePoly`, `derivInterpConst`, `approxDerivativeTree`, `approxDerivativeTree_spec`,
  `derivative_interpolation_approx`.
- `arxiv.tex`, Section 7 (`lmm:value-interpolation`,
  lines 1692–1704) and Appendix F.1 (`app:value-interpolation`, lines 2702–2748):
  `valueInterpConst`, `approxValueTree`, `approxValueTree_spec`, `value_interpolation_approx`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16295

/-! ### Equispaced Nodes and Lagrange Basis Bounds -/

section EquispacedLagrange

/-- The `i`-th equispaced node on `[c, d]` among `q` nodes (`i : Fin q`), placing index `0` at
`c` and index `q - 1` at `d` when `2 ≤ q`. -/
noncomputable def equiNode (q : ℕ) (c d : ℝ) (i : Fin q) : ℝ :=
  c + ((i.1 : ℝ) / ((q - 1 : ℕ) : ℝ)) * (d - c)

/-- Definitional unfolding of `equiNode`. -/
theorem equiNode_def (q : ℕ) (c d : ℝ) (i : Fin q) :
    equiNode q c d i = c + ((i.1 : ℝ) / ((q - 1 : ℕ) : ℝ)) * (d - c) := by rfl

@[simp, grind =]
theorem equiNode_apply (q : ℕ) (c d : ℝ) (i : Fin q) :
    equiNode q c d i = c + ((i.1 : ℝ) / ((q - 1 : ℕ) : ℝ)) * (d - c) := by rfl

/-- The initial equispaced node at index `0` coincides with the left endpoint `c`. -/
theorem equiNode_zero {q : ℕ} (hq : 2 ≤ q) (c d : ℝ) :
    equiNode q c d ⟨0, by omega⟩ = c := by simp [equiNode]

/-- The terminal equispaced node at index `q - 1` coincides with the right endpoint `d` when
`2 ≤ q`. -/
theorem equiNode_last {q : ℕ} (hq : 2 ≤ q) (c d : ℝ) :
    equiNode q c d ⟨q - 1, by omega⟩ = d := by
  have hq1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q - 1 ≠ 0 by omega)
  simp [equiNode, div_self hq1]

/-- Every equispaced node lies in `[c, d]` when `2 ≤ q` and `c ≤ d`. -/
theorem equiNode_mem_Icc {q : ℕ} (hq : 2 ≤ q) {c d : ℝ} (hcd : c ≤ d) (i : Fin q) :
    equiNode q c d i ∈ Set.Icc c d := by
  have hq_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
  have hi_le : (i.1 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 ≤ q - 1 by omega)
  have ht0 : 0 ≤ (i.1 : ℝ) / ((q - 1 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg i.1) hq_pos.le
  have ht1 : (i.1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hi_le
  have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
  refine ⟨by simp only [equiNode_apply]; linarith [mul_nonneg ht0 hdc], ?_⟩
  simp only [equiNode_apply]
  linarith [mul_le_mul_of_nonneg_right ht1 hdc]

/-- Distinct equispaced nodes on `[c, d]` (`c < d`, `2 ≤ q`) are separated by at least
`(d - c) / (q - 1)`. -/
theorem sub_div_le_abs_equiNode_sub {q : ℕ} (hq : 2 ≤ q) {c d : ℝ} (hcd : c < d)
    {i j : Fin q} (hij : i ≠ j) :
    (d - c) / ((q - 1 : ℕ) : ℝ) ≤ |equiNode q c d i - equiNode q c d j| := by
  have hq_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
  have hstep_pos : 0 < (d - c) / ((q - 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hcd) hq_pos
  have hdiff : equiNode q c d i - equiNode q c d j =
      ((i.1 : ℝ) - (j.1 : ℝ)) * ((d - c) / ((q - 1 : ℕ) : ℝ)) := by
    simp only [equiNode_apply]; ring
  have hone_le : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
    rcases lt_or_gt_of_ne (fun h : i.1 = j.1 ↦ hij (Fin.ext h)) with hlt | hgt
    · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  rw [hdiff, abs_mul, abs_of_pos hstep_pos]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hone_le hstep_pos.le

/-- When `2 ≤ q` and `c < d`, the equispaced node map `equiNode q c d` is injective. -/
theorem equiNode_injective {q : ℕ} (hq : 2 ≤ q) {c d : ℝ} (hcd : c < d) :
    Function.Injective (equiNode q c d) := by
  intro i j hij
  by_contra hne
  have hsep := sub_div_le_abs_equiNode_sub hq hcd hne
  have hpos : 0 < (d - c) / ((q - 1 : ℕ) : ℝ) :=
    div_pos (sub_pos.mpr hcd) (by exact_mod_cast (show 0 < q - 1 by omega))
  rw [hij, sub_self, abs_zero] at hsep
  linarith

private lemma abs_sub_le_of_mem_Icc {c d x y : ℝ} (hx : x ∈ Set.Icc c d)
    (hy : y ∈ Set.Icc c d) : |x - y| ≤ d - c :=
  abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩

private lemma abs_nodalWeight_equiNode_le {q : ℕ} (hq : 2 ≤ q) {c d : ℝ} (hcd : c < d)
    (i : Fin q) :
    |Lagrange.nodalWeight Finset.univ (equiNode q c d) i| ≤
      (((q - 1 : ℕ) : ℝ) / (d - c)) ^ (q - 1) := by
  have hq_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
  have hstep_pos : 0 < (d - c) / ((q - 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hcd) hq_pos
  rw [Lagrange.nodalWeight, Finset.abs_prod]
  calc
    ∏ j ∈ Finset.univ.erase i, |(equiNode q c d i - equiNode q c d j)⁻¹|
      ≤ ∏ _j ∈ Finset.univ.erase i, (((q - 1 : ℕ) : ℝ) / (d - c)) := by
        gcongr with j hj
        have hsep := sub_div_le_abs_equiNode_sub hq hcd (Finset.mem_erase.mp hj).1.symm
        rw [abs_inv]
        simpa only [inv_div] using inv_anti₀ hstep_pos hsep
    _ = (((q - 1 : ℕ) : ℝ) / (d - c)) ^ (q - 1) := by simp [Finset.prod_const, div_pow]

private lemma abs_eval_nodal_equiNode_le {q : ℕ} (hq : 2 ≤ q) {c d : ℝ} (hcd : c ≤ d)
    (t : Finset (Fin q)) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    |(Lagrange.nodal t (equiNode q c d)).eval x| ≤ (d - c) ^ t.card := by
  rw [Lagrange.eval_nodal, Finset.abs_prod]
  refine (?_ : _ ≤ ∏ _j ∈ t, (d - c)).trans_eq (Finset.prod_const (d - c))
  gcongr with j
  exact abs_sub_le_of_mem_Icc hx (equiNode_mem_Icc hq hcd j)

private lemma lagrange_basis_eq_C_nodalWeight_mul_nodal_erase {q : ℕ} (v : Fin q → ℝ)
    (i : Fin q) :
    Lagrange.basis Finset.univ v i =
      Polynomial.C (Lagrange.nodalWeight Finset.univ v i) *
        Lagrange.nodal (Finset.univ.erase i) v := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i)]

/-- Explicit uniform bound on the `i`-th equispaced Lagrange basis polynomial over `[c, d]`. -/
theorem abs_eval_lagrange_basis_le {q : ℕ} (hq : 2 ≤ q) {c d : ℝ} (hcd : c < d)
    (i : Fin q) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    |(Lagrange.basis Finset.univ (equiNode q c d) i).eval x| ≤
      ((q - 1 : ℕ) : ℝ) ^ (q - 1) := by
  rw [lagrange_basis_eq_C_nodalWeight_mul_nodal_erase, Polynomial.eval_mul, Polynomial.eval_C,
    abs_mul]
  have hw := abs_nodalWeight_equiNode_le hq hcd i
  have hn : |(Lagrange.nodal (Finset.univ.erase i) (equiNode q c d)).eval x| ≤
      (d - c) ^ (q - 1) := by
    simpa using abs_eval_nodal_equiNode_le hq hcd.le (Finset.univ.erase i) hx
  calc
    _ ≤ (((q - 1 : ℕ) : ℝ) / (d - c)) ^ (q - 1) * (d - c) ^ (q - 1) :=
        mul_le_mul hw hn (abs_nonneg _) (by positivity)
    _ = ((q - 1 : ℕ) : ℝ) ^ (q - 1) := by
        rw [← mul_pow, div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.ne')]

/-- Explicit uniform bound on the derivative of the `i`-th equispaced Lagrange basis polynomial
over `[c, d]`. -/
theorem abs_eval_derivative_lagrange_basis_le {q : ℕ} (hq : 2 ≤ q) {c d : ℝ} (hcd : c < d)
    (i : Fin q) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    |(Polynomial.derivative (Lagrange.basis Finset.univ (equiNode q c d) i)).eval x| ≤
      ((q - 1 : ℕ) : ℝ) ^ q / (d - c) := by
  rw [lagrange_basis_eq_C_nodalWeight_mul_nodal_erase, Polynomial.derivative_C_mul,
    Lagrange.derivative_nodal, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, abs_mul]
  have hw := abs_nodalWeight_equiNode_le hq hcd i
  have hcard_i : (Finset.univ.erase i).card = q - 1 := by simp
  have hsum : |∑ j ∈ Finset.univ.erase i,
      (Lagrange.nodal ((Finset.univ.erase i).erase j) (equiNode q c d)).eval x| ≤
      ((q - 1 : ℕ) : ℝ) * (d - c) ^ (q - 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ (d - c) ^ (q - 2)) fun j hj ↦ ?_).trans_eq ?_
    · have hcj : ((Finset.univ.erase i).erase j).card = q - 2 := by
        rw [Finset.card_erase_of_mem hj, hcard_i]; omega
      simpa only [hcj] using
        abs_eval_nodal_equiNode_le hq hcd.le ((Finset.univ.erase i).erase j) hx
    · rw [Finset.sum_const, hcard_i, nsmul_eq_mul]
  have hdc_pos : 0 < d - c := sub_pos.mpr hcd
  set m : ℕ := q - 2
  have hqm1 : q - 1 = m + 1 := by omega
  have hqm2 : q = m + 2 := by omega
  calc
    _ ≤ (((q - 1 : ℕ) : ℝ) / (d - c)) ^ (q - 1) * (((q - 1 : ℕ) : ℝ) * (d - c) ^ (q - 2)) :=
        mul_le_mul hw hsum (abs_nonneg _) (by positivity)
    _ = (((q - 1 : ℕ) : ℝ) / (d - c)) ^ (m + 1) * (((q - 1 : ℕ) : ℝ) * (d - c) ^ m) := by
        rw [hqm1]
    _ = ((q - 1 : ℕ) : ℝ) ^ (m + 2) / (d - c) := by
        rw [div_pow, pow_succ (d - c) m]
        field_simp [pow_ne_zero m hdc_pos.ne']; ring
    _ = ((q - 1 : ℕ) : ℝ) ^ q / (d - c) := by rw [← hqm2]

/-- Endpoint evaluation of the equispaced Lagrange interpolant at the left endpoint `c`. -/
theorem eval_lagrange_interpolate_left {q : ℕ} (hq : 2 ≤ q) {c d : ℝ} (hcd : c < d)
    (g : ℝ → ℝ) :
    (Lagrange.interpolate Finset.univ (equiNode q c d) (fun i ↦ g (equiNode q c d i))).eval c =
      g c := by
  have hinj : Set.InjOn (equiNode q c d) (Finset.univ : Finset (Fin q)) :=
    (equiNode_injective hq hcd).injOn
  simpa only [equiNode_zero hq c d] using
    Lagrange.eval_interpolate_at_node (fun i ↦ g (equiNode q c d i)) hinj
      (Finset.mem_univ ⟨0, by omega⟩)

/-- Endpoint evaluation of the equispaced Lagrange interpolant at the right endpoint `d`. -/
theorem eval_lagrange_interpolate_right {q : ℕ} (hq : 2 ≤ q) {c d : ℝ} (hcd : c < d)
    (g : ℝ → ℝ) :
    (Lagrange.interpolate Finset.univ (equiNode q c d) (fun i ↦ g (equiNode q c d i))).eval d =
      g d := by
  have hinj : Set.InjOn (equiNode q c d) (Finset.univ : Finset (Fin q)) :=
    (equiNode_injective hq hcd).injOn
  simpa only [equiNode_last hq c d] using
    Lagrange.eval_interpolate_at_node (fun i ↦ g (equiNode q c d i)) hinj
      (Finset.mem_univ ⟨q - 1, by omega⟩)

/-- Uniform function-value error bound for equispaced Lagrange interpolation when `g` is within
`E` of a polynomial `R` of degree strictly less than `q` on `[c, d]`. -/
theorem abs_sub_eval_lagrange_interpolate_le {q : ℕ} (hq : 2 ≤ q) {c d E : ℝ} (hcd : c < d)
    {g : ℝ → ℝ} {R : Polynomial ℝ} (hR : R.degree < (q : ℕ))
    (hE : ∀ y ∈ Set.Icc c d, |g y - R.eval y| ≤ E) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    |g x - (Lagrange.interpolate Finset.univ (equiNode q c d)
        (fun i ↦ g (equiNode q c d i))).eval x| ≤
      (1 + (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (q - 1)) * E := by
  set v := equiNode q c d
  set P := Lagrange.interpolate Finset.univ v (fun i ↦ g (v i))
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin q)) := (equiNode_injective hq hcd).injOn
  have hR_eq : R = Lagrange.interpolate Finset.univ v (fun i ↦ R.eval (v i)) :=
    Lagrange.eq_interpolate hinj (by simpa using hR)
  have hPR : P - R = ∑ i : Fin q,
      Polynomial.C (g (v i) - R.eval (v i)) * Lagrange.basis Finset.univ v i := by
    conv_lhs => rw [hR_eq]
    rw [← map_sub (Lagrange.interpolate Finset.univ v), Lagrange.interpolate_apply]; rfl
  have hE_nonneg : 0 ≤ E := (abs_nonneg _).trans (hE x hx)
  have hPR_bound : |(P - R).eval x| ≤ (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (q - 1) * E := by
    rw [hPR, Polynomial.eval_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ E * ((q - 1 : ℕ) : ℝ) ^ (q - 1))
      fun i _ ↦ ?_).trans_eq ?_
    · rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
      exact mul_le_mul (hE (v i) (equiNode_mem_Icc hq hcd.le i))
        (abs_eval_lagrange_basis_le hq hcd i hx) (abs_nonneg _) hE_nonneg
    · simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsplit : g x - P.eval x = (g x - R.eval x) - (P - R).eval x := by
    rw [Polynomial.eval_sub]; ring
  rw [hsplit]
  linarith [abs_sub (g x - R.eval x) ((P - R).eval x), hE x hx, hPR_bound]

/-- Uniform derivative error bound for equispaced Lagrange interpolation when `g` is within `E`
of a polynomial `R` of degree strictly less than `q` on `[c, d]`. -/
theorem abs_eval_derivative_sub_interpolate_le {q : ℕ} (hq : 2 ≤ q) {c d E : ℝ} (hcd : c < d)
    {g : ℝ → ℝ} {R : Polynomial ℝ} (hR : R.degree < (q : ℕ))
    (hE : ∀ y ∈ Set.Icc c d, |g y - R.eval y| ≤ E) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    |(Polynomial.derivative R).eval x -
        (Polynomial.derivative (Lagrange.interpolate Finset.univ (equiNode q c d)
          (fun i ↦ g (equiNode q c d i)))).eval x| ≤
      ((q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ q / (d - c)) * E := by
  set v := equiNode q c d
  set P := Lagrange.interpolate Finset.univ v (fun i ↦ g (v i))
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin q)) := (equiNode_injective hq hcd).injOn
  have hR_eq : R = Lagrange.interpolate Finset.univ v (fun i ↦ R.eval (v i)) :=
    Lagrange.eq_interpolate hinj (by simpa using hR)
  have hRP : R - P = ∑ i : Fin q,
      Polynomial.C (R.eval (v i) - g (v i)) * Lagrange.basis Finset.univ v i := by
    conv_lhs => rw [hR_eq]
    rw [← map_sub (Lagrange.interpolate Finset.univ v), Lagrange.interpolate_apply]; rfl
  have hE_nonneg : 0 ≤ E := (abs_nonneg _).trans (hE x hx)
  have hderiv : Polynomial.derivative R - Polynomial.derivative P =
      ∑ i : Fin q, Polynomial.C (R.eval (v i) - g (v i)) *
        Polynomial.derivative (Lagrange.basis Finset.univ v i) := by
    rw [← Polynomial.derivative_sub, hRP, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Polynomial.derivative_C_mul _ _
  rw [← Polynomial.eval_sub, hderiv, Polynomial.eval_finsetSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ E * (((q - 1 : ℕ) : ℝ) ^ q / (d - c)))
    fun i _ ↦ ?_).trans_eq ?_
  · rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_sub_comm]
    exact mul_le_mul (hE (v i) (equiNode_mem_Icc hq hcd.le i))
      (abs_eval_derivative_lagrange_basis_le hq hcd i hx) (abs_nonneg _) hE_nonneg
  · simp [Finset.sum_const, nsmul_eq_mul]; ring

end EquispacedLagrange

/-! ### Taylor Polynomial Remainder under Hölder Smoothness -/

section TaylorHolder

/-- The degree-`≤ n` Taylor polynomial of `f : ℝ → ℝ` centered at `c : ℝ`. -/
noncomputable def taylorPoly (f : ℝ → ℝ) (n : ℕ) (c : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (iteratedDeriv k f c / (Nat.factorial k : ℝ)) *
      (Polynomial.X - Polynomial.C c) ^ k

/-- Definitional unfolding of `taylorPoly`. -/
theorem taylorPoly_def (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    taylorPoly f n c =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (iteratedDeriv k f c / (Nat.factorial k : ℝ)) *
          (Polynomial.X - Polynomial.C c) ^ k := by rfl

/-- Explicit polynomial evaluation of `taylorPoly f n c` at `x`. -/
theorem eval_taylorPoly (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    (taylorPoly f n c).eval x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f c / (Nat.factorial k : ℝ) * (x - c) ^ k := by
  simp [taylorPoly, Polynomial.eval_finsetSum]

/-- At the expansion center `c`, `taylorPoly f n c` evaluates to `f c`. -/
@[simp, grind =]
theorem eval_taylorPoly_self (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    (taylorPoly f n c).eval c = f c := by
  rw [eval_taylorPoly, Finset.sum_range_succ']; simp

/-- The degree of `taylorPoly f n c` is strictly less than `n + 1`. -/
theorem degree_taylorPoly_lt (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    (taylorPoly f n c).degree < (n + 1 : ℕ) := by
  rw [taylorPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < (n + 1 : ℕ))]
  intro k hk
  rw [Finset.mem_range] at hk
  refine ((Polynomial.degree_mul_le _ _).trans ?_).trans_lt (Nat.cast_lt.mpr hk)
  have hX : ((Polynomial.X - Polynomial.C c) ^ k).degree ≤ (k : WithBot ℕ) := by
    rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_one]
  exact (add_le_add Polynomial.degree_C_le hX).trans (by simp)

/-- Differentiating `taylorPoly f (n + 1) c` yields `taylorPoly (deriv f) n c`. -/
theorem derivative_taylorPoly_succ (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    Polynomial.derivative (taylorPoly f (n + 1) c) = taylorPoly (deriv f) n c := by
  rw [taylorPoly_def, taylorPoly_def, Finset.sum_range_succ', map_add, map_sum]
  have h0 : Polynomial.derivative
      (Polynomial.C (iteratedDeriv 0 f c / (Nat.factorial 0 : ℝ)) *
        (Polynomial.X - Polynomial.C c) ^ 0) = 0 := by simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
    Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Uniform Taylor remainder bound on `[c, d]` when `f` is `C^r` and `iteratedDeriv r f` has
`βr`-Hölder seminorm at most `1`. -/
theorem abs_sub_eval_taylorPoly_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 ≤ βr)
    {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (hhold : ∀ x y : ℝ, |iteratedDeriv r f x - iteratedDeriv r f y| ≤ |x - y| ^ βr)
    {c d : ℝ} (hcd : c ≤ d) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    |f x - (taylorPoly f r c).eval x| ≤
      (d - c) ^ ((r : ℝ) + βr) / (Nat.factorial r : ℝ) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hcx
  · rw [eval_taylorPoly_self, sub_self, abs_zero]
    exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hcd) _) (Nat.cast_nonneg _)
  · have hdc_pos : 0 < d - c := lt_of_lt_of_le (sub_pos.mpr hcx) (sub_le_sub_right hx.2 c)
    set m : ℕ := r - 1
    have hmr : m + 1 = r := by omega
    have hf_on : ContDiffOn ℝ (m + 1 : ℕ) f (Set.uIcc c x) := by
      have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) := by exact_mod_cast hmr
      exact hcast ▸ hf.contDiffOn
    obtain ⟨ξ, hξ_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hcx.ne hf_on
    rw [Set.uIoo_of_lt hcx] at hξ_mem
    have huniq : UniqueDiffOn ℝ (Set.uIcc c x) :=
      Set.uIcc_of_le hcx.le ▸ uniqueDiffOn_Icc hcx
    have htaylor_eq : taylorWithinEval f m (Set.uIcc c x) c x = (taylorPoly f m c).eval x := by
      rw [taylor_within_apply, eval_taylorPoly]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by
        exact_mod_cast (show k ≤ r by rw [Finset.mem_range] at hk; omega)
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hf.of_le hk_le).contDiffAt
        Set.left_mem_uIcc, smul_eq_mul]
      ring
    have hpoly_succ : (taylorPoly f r c).eval x = (taylorPoly f m c).eval x +
        iteratedDeriv r f c / (Nat.factorial r : ℝ) * (x - c) ^ r := by
      rw [← hmr, eval_taylorPoly, Finset.sum_range_succ, ← eval_taylorPoly]
    have hdiff_eq : f x - (taylorPoly f r c).eval x =
        (iteratedDeriv r f ξ - iteratedDeriv r f c) * (x - c) ^ r / (Nat.factorial r : ℝ) := by
      have hrem' : f x - (taylorPoly f m c).eval x =
          iteratedDeriv r f ξ * (x - c) ^ r / (Nat.factorial r : ℝ) := by
        simpa only [htaylor_eq, hmr] using hrem
      rw [hpoly_succ]; linarith [hrem', show iteratedDeriv r f ξ * (x - c) ^ r /
          (Nat.factorial r : ℝ) - iteratedDeriv r f c / (Nat.factorial r : ℝ) * (x - c) ^ r =
          (iteratedDeriv r f ξ - iteratedDeriv r f c) * (x - c) ^ r / (Nat.factorial r : ℝ)
        by ring]
    have hξ_sub : |ξ - c| ≤ d - c := by
      rw [abs_of_pos (sub_pos.mpr hξ_mem.1)]; linarith [hξ_mem.2, hx.2]
    have hhold_ξ : |iteratedDeriv r f ξ - iteratedDeriv r f c| ≤ (d - c) ^ βr :=
      (hhold ξ c).trans (Real.rpow_le_rpow (abs_nonneg _) hξ_sub hβ)
    have hpow_le : (x - c) ^ r ≤ (d - c) ^ r :=
      pow_le_pow_left₀ (sub_nonneg.mpr hcx.le) (by linarith [hx.2]) r
    have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos (pow_pos (sub_pos.mpr hcx) r), abs_of_pos hfac_pos]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul hhold_ξ hpow_le (pow_nonneg (sub_nonneg.mpr hcx.le) r) (by positivity))
      hfac_pos.le).trans_eq ?_
    rw [← Real.rpow_natCast (d - c) r, mul_comm ((d - c) ^ βr), ← Real.rpow_add hdc_pos]

/-- Uniform Taylor remainder bound for `deriv f` against `taylorPoly (deriv f) (r - 1) c` on
`[c, d]` under `C^r` smoothness and unit `βr`-Hölder seminorm on `iteratedDeriv r f`. -/
theorem abs_deriv_sub_eval_taylorPoly_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 ≤ βr)
    {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (hhold : ∀ x y : ℝ, |iteratedDeriv r f x - iteratedDeriv r f y| ≤ |x - y| ^ βr)
    {c d : ℝ} (hcd : c ≤ d) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    |deriv f x - (taylorPoly (deriv f) (r - 1) c).eval x| ≤
      (d - c) ^ ((r : ℝ) + βr - 1) / (Nat.factorial (r - 1) : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have heval : (taylorPoly (deriv f) (1 - 1) c).eval x = deriv f c := by simp [eval_taylorPoly]
    have hrhs : (d - c) ^ ((1 : ℕ) + βr - 1) / (Nat.factorial (1 - 1) : ℝ) = (d - c) ^ βr := by
      simp
    rw [heval, hrhs, show |deriv f x - deriv f c| = |iteratedDeriv 1 f x - iteratedDeriv 1 f c|
      by simp [iteratedDeriv_one]]
    exact (hhold x c).trans (Real.rpow_le_rpow (abs_nonneg _)
      (abs_sub_le_of_mem_Icc hx ⟨le_rfl, hcd⟩) hβ)
  · set m : ℕ := r - 1
    have hmr : m + 1 = r := by omega
    have hf' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f := by
      have hcast : (m : WithTop ℕ∞) + 1 = (r : WithTop ℕ∞) := by exact_mod_cast hmr
      rwa [hcast]
    have hhold_deriv : ∀ u v : ℝ,
        |iteratedDeriv m (deriv f) u - iteratedDeriv m (deriv f) v| ≤ |u - v| ^ βr :=
      fun u v ↦ by simpa only [← iteratedDeriv_succ', hmr] using hhold u v
    have hbound := abs_sub_eval_taylorPoly_le (by omega : 1 ≤ m) hβ
      (contDiff_succ_iff_deriv.mp hf').2.2 hhold_deriv hcd hx
    have hexp : (m : ℝ) + βr = (r : ℝ) + βr - 1 := by
      have : (r : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hmr.symm
      linarith
    rwa [hexp] at hbound

/-- Uniform derivative remainder bound against `Polynomial.derivative (taylorPoly f r c)` on
`[c, d]`. -/
theorem abs_deriv_sub_eval_derivative_taylorPoly_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 ≤ βr) {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (hhold : ∀ x y : ℝ, |iteratedDeriv r f x - iteratedDeriv r f y| ≤ |x - y| ^ βr)
    {c d : ℝ} (hcd : c ≤ d) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    |deriv f x - (Polynomial.derivative (taylorPoly f r c)).eval x| ≤
      (d - c) ^ ((r : ℝ) + βr - 1) / (Nat.factorial (r - 1) : ℝ) := by
  have hr_eq : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hr_eq, derivative_taylorPoly_succ]
  exact abs_deriv_sub_eval_taylorPoly_le hr hβ hf hhold hcd hx

end TaylorHolder

/-! ### Continuous Piecewise Polynomials and Derivative Interpolation -/

section DerivativeInterpolation

/-- Continuous piecewise polynomial on a uniform partition of `[a, b]` into `n` subintervals
(`0 < n`), agreeing across every internal mesh knot. -/
structure PiecewisePoly where
  /-- Left endpoint of the interval. -/
  a : ℝ
  /-- Right endpoint of the interval. -/
  b : ℝ
  /-- Number of uniform mesh subintervals (`0 < n`). -/
  n : ℕ
  /-- Positivity of `n`. -/
  hn : 0 < n
  /-- Polynomial piece on each subinterval. -/
  pieces : Fin n → Polynomial ℝ
  /-- Continuity at internal mesh knots. -/
  knot_eq : ∀ (k : Fin n) (hk : k.1 + 1 < n),
    (pieces k).eval (a + ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a)) =
      (pieces ⟨k.1 + 1, hk⟩).eval (a + ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a))

/-- Evaluate a `PiecewisePoly` at `x : ℝ`: when `b ≤ a` it evaluates `pieces 0`, and when `a < b`
it clamps the uniform mesh index to `[0, n - 1]` and evaluates the corresponding piece. -/
noncomputable def PiecewisePoly.eval (P : PiecewisePoly) (x : ℝ) : ℝ :=
  if P.b ≤ P.a then
    (P.pieces ⟨0, P.hn⟩).eval x
  else
    let idx := min (P.n - 1) (Int.toNat ⌊(x - P.a) / (P.b - P.a) * (P.n : ℝ)⌋)
    (P.pieces ⟨idx, Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
      (Nat.sub_lt P.hn Nat.one_pos)⟩).eval x

/-- Definitional unfolding of `PiecewisePoly.eval`. -/
theorem PiecewisePoly.eval_def (P : PiecewisePoly) (x : ℝ) :
    P.eval x =
      if P.b ≤ P.a then
        (P.pieces ⟨0, P.hn⟩).eval x
      else
        let idx := min (P.n - 1) (Int.toNat ⌊(x - P.a) / (P.b - P.a) * (P.n : ℝ)⌋)
        (P.pieces ⟨idx, Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
          (Nat.sub_lt P.hn Nat.one_pos)⟩).eval x := by rfl

private lemma PiecewisePoly.eval_le_left {P : PiecewisePoly} (hab : P.a < P.b) {x : ℝ}
    (hx : x ≤ P.a) : P.eval x = (P.pieces ⟨0, P.hn⟩).eval x := by
  rw [PiecewisePoly.eval_def]
  split_ifs with hba
  · linarith
  · have ht : (x - P.a) / (P.b - P.a) * (P.n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le) (Nat.cast_nonneg P.n)
    simp [Int.toNat_of_nonpos (Int.floor_nonpos ht)]

private lemma PiecewisePoly.eval_ge_right {P : PiecewisePoly} (hab : P.a < P.b) {x : ℝ}
    (hx : P.b ≤ x) :
    P.eval x = (P.pieces ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩).eval x := by
  rw [PiecewisePoly.eval_def]
  split_ifs with hba
  · linarith
  · have hH : 0 < P.b - P.a := sub_pos.mpr hab
    have hN : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn
    have ht : ((P.n : ℤ) : ℝ) ≤ (x - P.a) / (P.b - P.a) * (P.n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right ((one_le_div hH).mpr (by linarith)) hN.le
    have hfl : (P.n : ℤ) ≤ ⌊(x - P.a) / (P.b - P.a) * (P.n : ℝ)⌋ := Int.le_floor.mpr ht
    have hmin : min (P.n - 1) (Int.toNat ⌊(x - P.a) / (P.b - P.a) * (P.n : ℝ)⌋) = P.n - 1 :=
      Nat.min_eq_left (by omega)
    simp only [hmin]

/-- On the `k`-th closed mesh subinterval `[a_k, a_{k+1}]` (`P.a < P.b`), `P.eval` agrees with
`(P.pieces k).eval`. -/
theorem PiecewisePoly.eval_eq_of_mem_Icc {P : PiecewisePoly} (hab : P.a < P.b) (k : Fin P.n)
    {x : ℝ}
    (hx : x ∈ Set.Icc (P.a + (k.1 : ℝ) / (P.n : ℝ) * (P.b - P.a))
      (P.a + ((k.1 + 1 : ℕ) : ℝ) / (P.n : ℝ) * (P.b - P.a))) :
    P.eval x = (P.pieces k).eval x := by
  rw [PiecewisePoly.eval_def]
  split_ifs with hba
  · linarith
  · have hH : 0 < P.b - P.a := sub_pos.mpr hab
    have hH_ne : P.b - P.a ≠ 0 := hH.ne'
    have hN : (0 : ℝ) < (P.n : ℝ) := Nat.cast_pos.mpr P.hn
    have hN_ne : (P.n : ℝ) ≠ 0 := hN.ne'
    set ak : ℝ := P.a + (k.1 : ℝ) / (P.n : ℝ) * (P.b - P.a)
    set ak1 : ℝ := P.a + ((k.1 + 1 : ℕ) : ℝ) / (P.n : ℝ) * (P.b - P.a)
    set t : ℝ := (x - P.a) / (P.b - P.a) * (P.n : ℝ)
    have ht_lo : (k.1 : ℝ) ≤ t := by
      have hid : t - (k.1 : ℝ) = (x - ak) / (P.b - P.a) * (P.n : ℝ) := by
        simp only [t, ak]; field_simp; ring
      linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hH.le) hN.le]
    rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
    · have ht_eq : t = ((k.1 + 1 : ℤ) : ℝ) := by
        simp only [t, hx_eq, ak1]; field_simp; push_cast; ring
      have htoNat : Int.toNat ⌊t⌋ = k.1 + 1 := by rw [ht_eq, Int.floor_intCast]; omega
      by_cases hk1 : k.1 + 1 < P.n
      · have hmin : min (P.n - 1) (Int.toNat ⌊t⌋) = k.1 + 1 := by rw [htoNat]; omega
        simp only [hmin]; rw [hx_eq]; exact (P.knot_eq k hk1).symm
      · have hmin : min (P.n - 1) (Int.toNat ⌊t⌋) = k.1 := by rw [htoNat]; omega
        have hfin : (⟨min (P.n - 1) (Int.toNat ⌊t⌋),
            Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt P.hn Nat.one_pos)⟩ : Fin P.n) =
            k := Fin.ext hmin
        dsimp only; rw [hfin]
    · have ht_hi : t < ((k.1 : ℤ) : ℝ) + 1 := by
        have hid : ((k.1 + 1 : ℕ) : ℝ) - t = (ak1 - x) / (P.b - P.a) * (P.n : ℝ) := by
          simp only [t, ak1]; field_simp; ring
        have hcast : ((k.1 + 1 : ℕ) : ℝ) = ((k.1 : ℤ) : ℝ) + 1 := by push_cast; ring
        linarith [mul_pos (div_pos (sub_pos.mpr hx_lt) hH) hN]
      have hfl : ⌊t⌋ = (k.1 : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht_lo, ht_hi⟩
      have hmin : min (P.n - 1) (Int.toNat ⌊t⌋) = k.1 := by rw [hfl]; omega
      have hfin : (⟨min (P.n - 1) (Int.toNat ⌊t⌋),
          Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt P.hn Nat.one_pos)⟩ : Fin P.n) =
          k := Fin.ext hmin
      dsimp only; rw [hfin]

/-- At the left endpoint `P.a`, `P.eval` evaluates the initial polynomial piece `P.pieces 0`. -/
@[simp, grind =]
theorem PiecewisePoly.eval_left (P : PiecewisePoly) :
    P.eval P.a = (P.pieces ⟨0, P.hn⟩).eval P.a := by
  rcases le_or_gt P.b P.a with hba | hab
  · simp [PiecewisePoly.eval_def, hba]
  · exact P.eval_le_left hab le_rfl

/-- At the right endpoint `P.b` (when `P.a ≤ P.b`), `P.eval` evaluates the terminal polynomial
piece `P.pieces (P.n - 1)`. -/
theorem PiecewisePoly.eval_right {P : PiecewisePoly} (hab : P.a ≤ P.b) :
    P.eval P.b = (P.pieces ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩).eval P.b := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · have hdeg : ∀ (m : ℕ) (hm : m < P.n),
        (P.pieces ⟨0, P.hn⟩).eval P.a = (P.pieces ⟨m, hm⟩).eval P.a := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hknot := P.knot_eq ⟨m, by omega⟩ hm
        rw [← heq, sub_self, mul_zero, add_zero] at hknot
        exact (ih (by omega)).trans hknot
    rw [← heq, P.eval_left]
    exact hdeg (P.n - 1) (Nat.sub_lt P.hn Nat.one_pos)
  · exact P.eval_ge_right hlt le_rfl

/-- Every `PiecewisePoly` defines a globally continuous function on `ℝ`. -/
theorem PiecewisePoly.continuous_eval (P : PiecewisePoly) : Continuous P.eval := by
  rcases le_or_gt P.b P.a with hba | hab
  · have heq : P.eval = fun x ↦ (P.pieces ⟨0, P.hn⟩).eval x := by
      ext x; simp [PiecewisePoly.eval_def, hba]
    exact heq ▸ (P.pieces ⟨0, P.hn⟩).continuous
  · set knot : ℕ → ℝ := fun m ↦ P.a + (m : ℝ) / (P.n : ℝ) * (P.b - P.a)
    have hknot_mono : ∀ m : ℕ, knot m ≤ knot (m + 1) := fun m ↦ by
      have hle : (m : ℝ) / (P.n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (P.n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (Nat.cast_nonneg P.n)
      simp only [knot]
      linarith [mul_le_mul_of_nonneg_right hle (sub_pos.mpr hab).le]
    have hIic : ∀ (m : ℕ), m ≤ P.n → ContinuousOn P.eval (Set.Iic (knot m)) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [show knot 0 = P.a by simp [knot]]
        exact (P.pieces ⟨0, P.hn⟩).continuous.continuousOn.congr
          fun x hx ↦ P.eval_le_left hab hx
      | succ m ih =>
        intro hm
        have hcov : Set.Iic (knot (m + 1)) =
            Set.Iic (knot m) ∪ Set.Icc (knot m) (knot (m + 1)) := by
          ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
          exact ⟨fun hx ↦ (le_or_gt x (knot m)).imp id fun h ↦ ⟨h.le, hx⟩,
            fun h ↦ h.elim (fun hxm ↦ hxm.trans (hknot_mono m)) And.right⟩
        rw [hcov]
        have hpiece : ContinuousOn P.eval (Set.Icc (knot m) (knot (m + 1))) :=
          (P.pieces ⟨m, hm⟩).continuous.continuousOn.congr
            fun x hx ↦ P.eval_eq_of_mem_Icc hab ⟨m, hm⟩ hx
        exact (ih (by omega)).union_of_isClosed hpiece isClosed_Iic isClosed_Icc
    have hkn : knot P.n = P.b := by
      simp [knot, div_self (Nat.cast_pos.mpr P.hn : (0 : ℝ) < P.n).ne']
    have hleft : ContinuousOn P.eval (Set.Iic P.b) := by simpa only [hkn] using hIic P.n le_rfl
    have hright : ContinuousOn P.eval (Set.Ici P.b) :=
      (P.pieces ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩).continuous.continuousOn.congr
        fun x hx ↦ P.eval_ge_right hab hx
    rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic P.b ∪ Set.Ici P.b by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
      exact le_total x P.b]
    exact hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici

private lemma exists_subinterval_mem_Icc {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ k : Fin n,
      x ∈ Set.Icc (a + (k.1 : ℝ) / (n : ℝ) * (b - a))
        (a + ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a)) := by
  have hH : 0 < b - a := sub_pos.mpr hab
  have hN : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
  · refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_, ?_⟩
    · simp only; rw [hxb_eq]
      have hle : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hN).mpr (by exact_mod_cast Nat.sub_le n 1)
      linarith [mul_le_mul_of_nonneg_right hle hH.le]
    · simp only; rw [hxb_eq, show n - 1 + 1 = n by omega, div_self hN.ne', one_mul, add_sub_cancel]
  · set t : ℝ := (x - a) / (b - a) * (n : ℝ)
    have ht_nonneg : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hH.le) hN.le
    have ht_lt : t < (n : ℝ) := by
      simpa using mul_lt_mul_of_pos_right ((div_lt_one hH).mpr (by linarith)) hN
    set k_nat : ℕ := Int.toNat ⌊t⌋
    have hfl_nonneg : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht_nonneg
    have hfl_lt : ⌊t⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht_lt)
    have hk_cast : (k_nat : ℝ) = (⌊t⌋ : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hfl_nonneg : (k_nat : ℤ) = ⌊t⌋)
    have htsimp : t / (n : ℝ) * (b - a) = x - a := by simp only [t]; field_simp [hH.ne']
    refine ⟨⟨k_nat, by omega⟩, ?_, ?_⟩
    · simp only
      have hle : (k_nat : ℝ) / (n : ℝ) ≤ t / (n : ℝ) :=
        div_le_div_of_nonneg_right (hk_cast ▸ Int.floor_le t) hN.le
      linarith [mul_le_mul_of_nonneg_right hle hH.le]
    · simp only
      have hle_t : t ≤ ((k_nat + 1 : ℕ) : ℝ) := by
        have h1 : ((k_nat + 1 : ℕ) : ℝ) = (⌊t⌋ : ℝ) + 1 := by push_cast; linarith [hk_cast]
        linarith [Int.lt_floor_add_one t]
      have hle : t / (n : ℝ) ≤ ((k_nat + 1 : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hle_t hN.le
      linarith [mul_le_mul_of_nonneg_right hle hH.le]

private lemma meshNodeIdx_lt {n q : ℕ} (k : Fin n) (i : Fin q) :
    k.1 * (q - 1) + i.1 < n * (q - 1) + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · exact i.elim0
  · calc
      k.1 * (q - 1) + i.1 ≤ k.1 * (q - 1) + (q - 1) := Nat.add_le_add_left (by omega) _
      _ = (k.1 + 1) * (q - 1) := (Nat.succ_mul k.1 (q - 1)).symm
      _ ≤ n * (q - 1) := Nat.mul_le_mul_right (q - 1) k.2
      _ < n * (q - 1) + 1 := Nat.lt_succ_self _

private noncomputable def meshPiecePoly (a b : ℝ) (n q : ℕ)
    (vals : Fin (n * (q - 1) + 1) → ℝ) (k : Fin n) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ
    (equiNode q (a + (k.1 : ℝ) / (n : ℝ) * (b - a))
      (a + ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a)))
    (fun i : Fin q ↦ vals ⟨k.1 * (q - 1) + i.1, meshNodeIdx_lt k i⟩)

private lemma meshKnot_lt_succ {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    a + (m : ℝ) / (n : ℝ) * (b - a) < a + ((m + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a) := by
  have hdiff : (a + ((m + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a)) -
      (a + (m : ℝ) / (n : ℝ) * (b - a)) = (b - a) / (n : ℝ) := by push_cast; ring
  linarith [div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)]

private lemma eval_meshPiecePoly_node {a b : ℝ} (hab : a < b) {n q : ℕ} (hn : 0 < n)
    (hq : 2 ≤ q) (vals : Fin (n * (q - 1) + 1) → ℝ) (k : Fin n) (i : Fin q) :
    (meshPiecePoly a b n q vals k).eval
        (equiNode q (a + (k.1 : ℝ) / (n : ℝ) * (b - a))
          (a + ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a)) i) =
      vals ⟨k.1 * (q - 1) + i.1, meshNodeIdx_lt k i⟩ := by
  have hinj : Set.InjOn
      (equiNode q (a + (k.1 : ℝ) / (n : ℝ) * (b - a))
        (a + ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a)))
      (Finset.univ : Finset (Fin q)) :=
    (equiNode_injective hq (meshKnot_lt_succ hab hn k.1)).injOn
  exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i)

private noncomputable def buildDerivPiecewisePoly (a b : ℝ) (hab : a < b) (n q : ℕ)
    (hn : 0 < n) (hq : 2 ≤ q) (vals : Fin (n * (q - 1) + 1) → ℝ) : PiecewisePoly where
  a := a
  b := b
  n := n
  hn := hn
  pieces := meshPiecePoly a b n q vals
  knot_eq k hk := by
    have hlhs := eval_meshPiecePoly_node hab hn hq vals k ⟨q - 1, by omega⟩
    have hrhs := eval_meshPiecePoly_node hab hn hq vals ⟨k.1 + 1, hk⟩ ⟨0, by omega⟩
    rw [equiNode_last hq] at hlhs
    rw [equiNode_zero hq] at hrhs
    refine hlhs.trans (Eq.trans ?_ hrhs.symm)
    exact congrArg vals (Fin.ext (by simp [Nat.succ_mul]))

/-- Explicit constant factor $C_{r,\beta_r} \ge 1$ depending only on `r` and `βr` that bounds the
query cost of `approxDerivativeTree`. -/
noncomputable def derivInterpConst (r : ℕ) (βr : ℝ) : ℝ :=
  let q : ℕ := max r 2
  let ar : ℝ := max 1 ((1 + (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (q - 1)) /
    (Nat.factorial (r - 1) : ℝ))
  max 1 ((q : ℝ) * ar ^ (1 / ((r : ℝ) + βr - 1)))

/-- Definitional unfolding of `derivInterpConst`. -/
theorem derivInterpConst_def (r : ℕ) (βr : ℝ) :
    derivInterpConst r βr =
      let q : ℕ := max r 2
      let ar : ℝ := max 1 ((1 + (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (q - 1)) /
        (Nat.factorial (r - 1) : ℝ))
      max 1 ((q : ℝ) * ar ^ (1 / ((r : ℝ) + βr - 1))) := by rfl

/-- `derivInterpConst r βr` is at least `1`. -/
theorem one_le_derivInterpConst (r : ℕ) (βr : ℝ) : 1 ≤ derivInterpConst r βr := by
  exact le_max_left 1 _

/-- `derivInterpConst r βr` is strictly positive. -/
theorem derivInterpConst_pos (r : ℕ) (βr : ℝ) : 0 < derivInterpConst r βr := by
  exact lt_of_lt_of_le zero_lt_one (one_le_derivInterpConst r βr)

/-- Deterministic non-adaptive query tree constructing a continuous `PiecewisePoly` on `[a, b]`
that approximates `deriv f` within accuracy `δ > 0` using `oracle1 f` queries at equispaced mesh
nodes. -/
noncomputable def approxDerivativeTree (r : ℕ) (βr a b δ : ℝ) : QueryTree ℝ PiecewisePoly :=
  if hba : b ≤ a then
    (QueryTree.query a).map fun y ↦
      { a := a, b := b, n := 1, hn := Nat.one_pos,
        pieces := fun _ ↦ Polynomial.C y, knot_eq := fun _ hk ↦ by omega }
  else
    let q : ℕ := max r 2
    let α : ℝ := (r : ℝ) + βr - 1
    let ar : ℝ := max 1 ((1 + (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (q - 1)) /
      (Nat.factorial (r - 1) : ℝ))
    let hδ : ℝ := (δ / ar) ^ (1 / α)
    let n : ℕ := max 1 ⌈(b - a) / hδ⌉₊
    let M : ℕ := n * (q - 1) + 1
    (QueryTree.askFin M (equiNode M a b)).map
      (buildDerivPiecewisePoly a b (lt_of_not_ge hba) n q (Nat.le_max_left 1 _)
        (Nat.le_max_right r 2))

/-- Definitional unfolding of `approxDerivativeTree` in the degenerate case `b ≤ a`. -/
theorem approxDerivativeTree_of_le (r : ℕ) (βr : ℝ) {a b : ℝ} (hba : b ≤ a) (δ : ℝ) :
    approxDerivativeTree r βr a b δ =
      (QueryTree.query a).map fun y ↦
        { a := a, b := b, n := 1, hn := Nat.one_pos,
          pieces := fun _ ↦ Polynomial.C y, knot_eq := fun _ hk ↦ by omega } := by
  simp [approxDerivativeTree, hba]

/-- For any parameters and any oracle `o`, the piecewise polynomial returned by
`approxDerivativeTree` defines a globally continuous function on `ℝ`. -/
theorem continuous_eval_approxDerivativeTree (r : ℕ) (βr a b δ : ℝ) (o : ℝ → ℝ) :
    Continuous ((approxDerivativeTree r βr a b δ).runOut o).eval := by
  exact PiecewisePoly.continuous_eval _

private lemma globalNode_eq_local_equiNode {a b : ℝ} {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (k : Fin n) (i : Fin q) (hidx : k.1 * (q - 1) + i.1 < n * (q - 1) + 1) :
    equiNode (n * (q - 1) + 1) a b ⟨k.1 * (q - 1) + i.1, hidx⟩ =
      equiNode q (a + (k.1 : ℝ) / (n : ℝ) * (b - a))
        (a + ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a)) i := by
  have hN_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hQ_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q - 1 ≠ 0 by omega)
  simp only [equiNode_apply, Nat.add_sub_cancel]; push_cast; field_simp; ring

/-- Complete specification of `approxDerivativeTree`: query-cost bound, global continuity, and
endpoint interpolation hold against any oracle `o : ℝ → ℝ`, and against `oracle1 f` the uniform
approximation error on `[a, b]` is at most `δ`. -/
theorem approxDerivativeTree_spec {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr ∧ βr ≤ 1)
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    (∀ o : ℝ → ℝ,
      (((approxDerivativeTree r βr a b δ).runCost o : ℝ) ≤
          derivInterpConst r βr * (1 + (b - a) * δ ^ (-(1 / ((r : ℝ) + βr - 1))))) ∧
        Continuous ((approxDerivativeTree r βr a b δ).runOut o).eval ∧
        ((approxDerivativeTree r βr a b δ).runOut o).eval a = o a ∧
        ((approxDerivativeTree r βr a b δ).runOut o).eval b = o b) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ r f →
      (∀ x y : ℝ, |iteratedDeriv r f x - iteratedDeriv r f y| ≤ |x - y| ^ βr) →
      ∀ x ∈ Set.Icc a b,
        |deriv f x - ((approxDerivativeTree r βr a b δ).runOut (oracle1 f)).eval x| ≤ δ) := by
  have hα_pos : 0 < (r : ℝ) + βr - 1 := by
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [hβ.1]
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hba : a ≤ a := le_rfl
    refine ⟨fun o ↦ ?_, fun f _ _ x hx ↦ ?_⟩
    · simp only [approxDerivativeTree_of_le r βr hba δ, QueryTree.runCost_map,
        QueryTree.runCost_query, Nat.cast_one, QueryTree.runOut_map, QueryTree.runOut_query,
        sub_self, zero_mul, add_zero, mul_one]
      refine ⟨one_le_derivInterpConst r βr, PiecewisePoly.continuous_eval _, ?_, ?_⟩ <;>
        · rw [PiecewisePoly.eval_def]; simp
    · have hxa : x = a := le_antisymm hx.2 hx.1
      subst hxa
      rw [approxDerivativeTree_of_le r βr hba δ, QueryTree.runOut_map, QueryTree.runOut_query,
        PiecewisePoly.eval_def]
      simp [hδ.le]
  · have hnot_ba : ¬ b ≤ a := not_le.mpr hab_lt
    set q : ℕ := max r 2
    have hq2 : 2 ≤ q := Nat.le_max_right r 2
    set α : ℝ := (r : ℝ) + βr - 1
    set ar : ℝ := max 1 ((1 + (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (q - 1)) /
      (Nat.factorial (r - 1) : ℝ))
    have har_ge : 1 ≤ ar := le_max_left 1 _
    have har_pos : 0 < ar := lt_of_lt_of_le zero_lt_one har_ge
    set hδ_step : ℝ := (δ / ar) ^ (1 / α)
    have hhδ_pos : 0 < hδ_step := Real.rpow_pos_of_pos (div_pos hδ har_pos) _
    set n : ℕ := max 1 ⌈(b - a) / hδ_step⌉₊
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left 1 _)
    set M : ℕ := n * (q - 1) + 1
    have hM2 : 2 ≤ M := by have := Nat.mul_pos hn_pos (show 0 < q - 1 by omega); omega
    have htree_cost : ∀ o : ℝ → ℝ, (approxDerivativeTree r βr a b δ).runCost o = M :=
      fun o ↦ by simp [approxDerivativeTree, hnot_ba, q, α, ar, hδ_step, n, M]
    have htree_out : ∀ o : ℝ → ℝ, (approxDerivativeTree r βr a b δ).runOut o =
        buildDerivPiecewisePoly a b hab_lt n q hn_pos hq2 (o ∘ equiNode M a b) :=
      fun o ↦ by simp [approxDerivativeTree, hnot_ba, q, α, ar, hδ_step, n, M]
    refine ⟨fun o ↦ ?_, fun f hf hhold x hx ↦ ?_⟩
    · rw [htree_cost o, htree_out o]
      set P := buildDerivPiecewisePoly a b hab_lt n q hn_pos hq2 (o ∘ equiNode M a b)
      refine ⟨?_, P.continuous_eval, ?_, ?_⟩
      · have hM_le : (M : ℝ) ≤ (q : ℝ) * (n : ℝ) := by
          exact_mod_cast (calc
            n * (q - 1) + 1 ≤ n * (q - 1) + n := Nat.add_le_add_left hn_pos _
            _ = n * (q - 1 + 1) := (Nat.mul_succ n (q - 1)).symm
            _ = q * n := by rw [show q - 1 + 1 = q by omega, Nat.mul_comm])
        have hy_pos : 0 < (b - a) / hδ_step := div_pos (sub_pos.mpr hab_lt) hhδ_pos
        have hn_le : (n : ℝ) ≤ 1 + (b - a) / hδ_step := by
          have hmax : ((max 1 ⌈(b - a) / hδ_step⌉₊ : ℕ) : ℝ) =
              max (1 : ℝ) (⌈(b - a) / hδ_step⌉₊ : ℝ) := by
            exact_mod_cast Nat.cast_max (α := ℝ) 1 ⌈(b - a) / hδ_step⌉₊
          rw [show (n : ℝ) = ((max 1 ⌈(b - a) / hδ_step⌉₊ : ℕ) : ℝ) from rfl, hmax]
          exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one hy_pos.le])
        have hdiv_eq : (b - a) / hδ_step = ar ^ (1 / α) * ((b - a) * δ ^ (-(1 / α))) := by
          rw [show hδ_step = δ ^ (1 / α) / ar ^ (1 / α) from
            Real.div_rpow hδ.le har_pos.le (1 / α),
            div_div_eq_mul_div, mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hδ.le]
          ring
        have har_pow_ge : 1 ≤ ar ^ (1 / α) := Real.one_le_rpow har_ge (one_div_pos.mpr hα_pos).le
        have hn_le' : (n : ℝ) ≤ ar ^ (1 / α) * (1 + (b - a) * δ ^ (-(1 / α))) := by
          rw [hdiv_eq] at hn_le
          nlinarith [sub_pos.mpr hab_lt, Real.rpow_pos_of_pos hδ (-(1 / α))]
        have hC_ge : (q : ℝ) * ar ^ (1 / α) ≤ derivInterpConst r βr := by
          rw [derivInterpConst_def]; exact le_max_right 1 _
        calc
          (M : ℝ) ≤ (q : ℝ) * (ar ^ (1 / α) * (1 + (b - a) * δ ^ (-(1 / α)))) :=
            hM_le.trans (mul_le_mul_of_nonneg_left hn_le' (Nat.cast_nonneg q))
          _ = ((q : ℝ) * ar ^ (1 / α)) * (1 + (b - a) * δ ^ (-(1 / α))) := by ring
          _ ≤ derivInterpConst r βr * (1 + (b - a) * δ ^ (-(1 / α))) :=
            mul_le_mul_of_nonneg_right hC_ge (add_nonneg zero_le_one
              (mul_nonneg (sub_pos.mpr hab_lt).le (Real.rpow_nonneg hδ.le _)))
      · change P.eval P.a = o a
        rw [P.eval_left]
        have hev := eval_meshPiecePoly_node hab_lt hn_pos hq2 (o ∘ equiNode M a b)
          ⟨0, hn_pos⟩ ⟨0, by omega⟩
        rw [equiNode_zero hq2, show a + ((0 : ℕ) : ℝ) / (n : ℝ) * (b - a) = a by simp] at hev
        simpa [P, buildDerivPiecewisePoly, equiNode_zero hM2 a b] using hev
      · change P.eval P.b = o b
        rw [P.eval_right hab_lt.le]
        have hev := eval_meshPiecePoly_node hab_lt hn_pos hq2 (o ∘ equiNode M a b)
          ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ ⟨q - 1, by omega⟩
        have hcr : a + ((n - 1 + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a) = b := by
          rw [show n - 1 + 1 = n by omega,
            div_self (Nat.cast_pos.mpr hn_pos : (0 : ℝ) < n).ne', one_mul, add_sub_cancel]
        rw [equiNode_last hq2] at hev
        dsimp only at hev
        rw [hcr] at hev
        have hidx : (n - 1) * (q - 1) + (q - 1) = M - 1 := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn_pos]; simp [M]
        have hfin : (⟨(n - 1) * (q - 1) + (q - 1),
            meshNodeIdx_lt ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ ⟨q - 1, by omega⟩⟩ : Fin M) =
            ⟨M - 1, by omega⟩ := Fin.ext hidx
        exact hev.trans (by rw [hfin, Function.comp_apply, equiNode_last hM2 a b])
    · rw [htree_out (oracle1 f)]
      set P := buildDerivPiecewisePoly a b hab_lt n q hn_pos hq2 (oracle1 f ∘ equiNode M a b)
      obtain ⟨k, hxk⟩ := exists_subinterval_mem_Icc hab_lt hn_pos hx
      rw [P.eval_eq_of_mem_Icc hab_lt k hxk]
      set ak := a + (k.1 : ℝ) / (n : ℝ) * (b - a)
      set ak1 := a + ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (b - a)
      have hN_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hsub_len : ak1 - ak = (b - a) / (n : ℝ) := by simp only [ak, ak1]; push_cast; ring
      have hak_lt : ak < ak1 := meshKnot_lt_succ hab_lt hn_pos k.1
      have hpiece_eq : P.pieces k = Lagrange.interpolate Finset.univ (equiNode q ak ak1)
          (fun i : Fin q ↦ deriv f (equiNode q ak ak1 i)) := by
        dsimp only [P, buildDerivPiecewisePoly, meshPiecePoly]
        refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun i _ ↦ ?_
        simp only [Function.comp_apply, oracle1_apply]
        exact congrArg (deriv f) (globalNode_eq_local_equiNode hn_pos hq2 k i _)
      rw [hpiece_eq]
      set Rk := taylorPoly (deriv f) (r - 1) ak
      have hRk_deg : Rk.degree < (q : ℕ) :=
        (degree_taylorPoly_lt (deriv f) (r - 1) ak).trans_le
          (Nat.cast_le.mpr (by have := Nat.le_max_left r 2; omega))
      have hinterp := abs_sub_eval_lagrange_interpolate_le hq2 hak_lt hRk_deg
        (fun y hy ↦ abs_deriv_sub_eval_taylorPoly_le hr hβ.1.le hf hhold hak_lt.le hy) hxk
      have hstep_le : ak1 - ak ≤ hδ_step := by
        rw [hsub_len, div_le_iff₀ hN_pos]
        have hceil_le : (b - a) / hδ_step ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_max_right 1 ⌈(b - a) / hδ_step⌉₊)
        exact ((div_le_iff₀ hhδ_pos).mp hceil_le).trans_eq (mul_comm _ _)
      have hpow_le : (ak1 - ak) ^ α ≤ hδ_step ^ α :=
        Real.rpow_le_rpow (sub_pos.mpr hak_lt).le hstep_le hα_pos.le
      have hhδ_pow : hδ_step ^ α = δ / ar := by
        simp only [hδ_step]
        rw [← Real.rpow_mul (div_pos hδ har_pos).le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
      calc
        _ ≤ ((1 + (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (q - 1)) /
              (Nat.factorial (r - 1) : ℝ)) * (ak1 - ak) ^ α := by
            linarith [hinterp, show (1 + (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (q - 1)) *
                ((ak1 - ak) ^ α / (Nat.factorial (r - 1) : ℝ)) =
                ((1 + (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (q - 1)) /
                  (Nat.factorial (r - 1) : ℝ)) * (ak1 - ak) ^ α by ring]
        _ ≤ ar * hδ_step ^ α :=
            mul_le_mul (le_max_right 1 _) hpow_le
              (Real.rpow_nonneg (sub_pos.mpr hak_lt).le _) har_pos.le
        _ = δ := by rw [hhδ_pow, mul_div_cancel₀ δ har_pos.ne']

/-- Standalone derivative-interpolation theorem: there exists a constant `C > 0` depending only
on `r` and `βr` such that `approxDerivativeTree` uses at most
`C * (1 + (b - a) * δ ^ (-(1 / (r + βr - 1))))` derivative queries and constructs a continuous
piecewise polynomial matching `deriv f` at `a` and `b` with uniform error at most `δ` on
`[a, b]`. -/
theorem derivative_interpolation_approx {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr ∧ βr ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b δ : ℝ}, a ≤ b → 0 < δ →
        (∀ o : ℝ → ℝ,
          (((approxDerivativeTree r βr a b δ).runCost o : ℝ) ≤
              C * (1 + (b - a) * δ ^ (-(1 / ((r : ℝ) + βr - 1))))) ∧
            Continuous ((approxDerivativeTree r βr a b δ).runOut o).eval ∧
            ((approxDerivativeTree r βr a b δ).runOut o).eval a = o a ∧
            ((approxDerivativeTree r βr a b δ).runOut o).eval b = o b) ∧
        (∀ f : ℝ → ℝ, ContDiff ℝ r f →
          (∀ x y : ℝ, |iteratedDeriv r f x - iteratedDeriv r f y| ≤ |x - y| ^ βr) →
          ∀ x ∈ Set.Icc a b,
            |deriv f x -
              ((approxDerivativeTree r βr a b δ).runOut (oracle1 f)).eval x| ≤ δ) := by
  exact ⟨derivInterpConst r βr, derivInterpConst_pos r βr,
    fun hab hδ ↦ approxDerivativeTree_spec hr hβ hab hδ⟩

end DerivativeInterpolation

/-! ### Function-Value Polynomial Interpolation -/

section ValueInterpolation

/-- Explicit constant $a_r \ge 1$ depending only on `r` governing the derivative approximation
error of equispaced function-value Lagrange interpolation. -/
noncomputable def valueInterpConst (r : ℕ) : ℝ :=
  let q : ℕ := max (r + 1) 3
  max 1 (1 / (Nat.factorial (r - 1) : ℝ) +
    ((q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ q) / (Nat.factorial r : ℝ))

/-- Definitional unfolding of `valueInterpConst`. -/
theorem valueInterpConst_def (r : ℕ) :
    valueInterpConst r =
      let q : ℕ := max (r + 1) 3
      max 1 (1 / (Nat.factorial (r - 1) : ℝ) +
        ((q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ q) / (Nat.factorial r : ℝ)) := by rfl

/-- `valueInterpConst r` is at least `1`. -/
theorem one_le_valueInterpConst (r : ℕ) : 1 ≤ valueInterpConst r := by exact le_max_left 1 _

/-- `valueInterpConst r` is strictly positive. -/
theorem valueInterpConst_pos (r : ℕ) : 0 < valueInterpConst r := by
  exact lt_of_lt_of_le zero_lt_one (one_le_valueInterpConst r)

/-- Deterministic non-adaptive query tree querying `max (r + 1) 3` equispaced points on `[a, b]`
and returning their Lagrange interpolating polynomial. -/
noncomputable def approxValueTree (r : ℕ) (a b : ℝ) : QueryTree ℝ (Polynomial ℝ) :=
  let q : ℕ := max (r + 1) 3
  (QueryTree.askFin q (equiNode q a b)).map
    (fun vals ↦ Lagrange.interpolate Finset.univ (equiNode q a b) vals)

/-- Definitional unfolding of `approxValueTree`. -/
theorem approxValueTree_def (r : ℕ) (a b : ℝ) :
    approxValueTree r a b =
      let q : ℕ := max (r + 1) 3
      (QueryTree.askFin q (equiNode q a b)).map
        (fun vals ↦ Lagrange.interpolate Finset.univ (equiNode q a b) vals) := by rfl

/-- `approxValueTree r a b` issues `max (r + 1) 3` queries against any oracle `o`. -/
@[simp, grind =]
theorem runCost_approxValueTree (r : ℕ) (a b : ℝ) (o : ℝ → ℝ) :
    (approxValueTree r a b).runCost o = max (r + 1) 3 := by simp [approxValueTree]

/-- Complete specification of `approxValueTree`: exact `O_r(1)` query cost and endpoint value
interpolation hold against any oracle `o : ℝ → ℝ`, and against `oracle0 f` the derivative of the
interpolant approximates `deriv f` within `valueInterpConst r * (b - a) ^ (r + βr - 1)` on
`[a, b]`. -/
theorem approxValueTree_spec {r : ℕ} (hr : 1 ≤ r) {a b : ℝ} (hab : a < b) :
    (∀ o : ℝ → ℝ,
      (approxValueTree r a b).runCost o = max (r + 1) 3 ∧
        ((approxValueTree r a b).runOut o).eval a = o a ∧
        ((approxValueTree r a b).runOut o).eval b = o b) ∧
    (∀ {βr : ℝ}, (0 < βr ∧ βr ≤ 1) →
      ∀ f : ℝ → ℝ, ContDiff ℝ r f →
        (∀ x y : ℝ, |iteratedDeriv r f x - iteratedDeriv r f y| ≤ |x - y| ^ βr) →
        ∀ x ∈ Set.Icc a b,
          |deriv f x -
            (Polynomial.derivative ((approxValueTree r a b).runOut (oracle0 f))).eval x| ≤
            valueInterpConst r * (b - a) ^ ((r : ℝ) + βr - 1)) := by
  set q : ℕ := max (r + 1) 3
  have hq2 : 2 ≤ q := by have := Nat.le_max_right (r + 1) 3; omega
  have hqr : r + 1 ≤ q := Nat.le_max_left (r + 1) 3
  refine ⟨fun o ↦ ⟨runCost_approxValueTree r a b o,
    by simpa [approxValueTree, q] using eval_lagrange_interpolate_left hq2 hab o,
    by simpa [approxValueTree, q] using eval_lagrange_interpolate_right hq2 hab o⟩,
    fun {βr} hβ f hf hhold x hx ↦ ?_⟩
  have hout : (approxValueTree r a b).runOut (oracle0 f) =
      Lagrange.interpolate Finset.univ (equiNode q a b) (fun i ↦ f (equiNode q a b i)) := by
    simp [approxValueTree, q]
  rw [hout]
  set R := taylorPoly f r a
  have hR_deg : R.degree < (q : ℕ) :=
    (degree_taylorPoly_lt f r a).trans_le (Nat.cast_le.mpr hqr)
  have hinterp_deriv := abs_eval_derivative_sub_interpolate_le hq2 hab hR_deg
    (fun y hy ↦ abs_sub_eval_taylorPoly_le hr hβ.1.le hf hhold hab.le hy) hx
  have htaylor_deriv :=
    abs_deriv_sub_eval_derivative_taylorPoly_le hr hβ.1.le hf hhold hab.le hx
  have hH_pos : 0 < b - a := sub_pos.mpr hab
  have hpow_split : (b - a) ^ ((r : ℝ) + βr) = (b - a) ^ ((r : ℝ) + βr - 1) * (b - a) := by
    conv_lhs => rw [show (r : ℝ) + βr = ((r : ℝ) + βr - 1) + 1 by ring,
      Real.rpow_add hH_pos, Real.rpow_one]
  have hinterp_simp :
      ((q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ q / (b - a)) *
        ((b - a) ^ ((r : ℝ) + βr) / (Nat.factorial r : ℝ)) =
      (((q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ q) / (Nat.factorial r : ℝ)) *
        (b - a) ^ ((r : ℝ) + βr - 1) := by
    rw [hpow_split]; field_simp [hH_pos.ne']
  have hconst_le : 1 / (Nat.factorial (r - 1) : ℝ) +
      ((q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ q) / (Nat.factorial r : ℝ) ≤ valueInterpConst r := by
    rw [valueInterpConst_def]; exact le_max_right 1 _
  set Q := Lagrange.interpolate Finset.univ (equiNode q a b) (fun i ↦ f (equiNode q a b i))
  rw [show deriv f x - (Polynomial.derivative Q).eval x =
    (deriv f x - (Polynomial.derivative R).eval x) +
      ((Polynomial.derivative R).eval x - (Polynomial.derivative Q).eval x) by ring]
  calc
    _ ≤ (b - a) ^ ((r : ℝ) + βr - 1) / (Nat.factorial (r - 1) : ℝ) +
          (((q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ q) / (Nat.factorial r : ℝ)) *
            (b - a) ^ ((r : ℝ) + βr - 1) := by
        rw [hinterp_simp] at hinterp_deriv
        exact (abs_add_le _ _).trans (add_le_add htaylor_deriv hinterp_deriv)
    _ = (1 / (Nat.factorial (r - 1) : ℝ) +
          ((q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ q) / (Nat.factorial r : ℝ)) *
          (b - a) ^ ((r : ℝ) + βr - 1) := by ring
    _ ≤ valueInterpConst r * (b - a) ^ ((r : ℝ) + βr - 1) :=
        mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hH_pos.le _)

/-- Standalone function-value interpolation theorem: there exists a constant `ar ≥ 1` depending
only on `r` such that on every nondegenerate interval `[a, b]` (`a < b`), `approxValueTree` uses
`max (r + 1) 3` function-value queries to construct an interpolating polynomial `Q` matching `f`
at `a` and `b` whose derivative approximates `deriv f` within `ar * (b - a) ^ (r + βr - 1)` on
`[a, b]`. -/
theorem value_interpolation_approx {r : ℕ} (hr : 1 ≤ r) :
    ∃ ar : ℝ, 1 ≤ ar ∧
      ∀ {a b : ℝ}, a < b →
        (∀ o : ℝ → ℝ,
          (approxValueTree r a b).runCost o = max (r + 1) 3 ∧
            ((approxValueTree r a b).runOut o).eval a = o a ∧
            ((approxValueTree r a b).runOut o).eval b = o b) ∧
        (∀ {βr : ℝ}, (0 < βr ∧ βr ≤ 1) →
          ∀ f : ℝ → ℝ, ContDiff ℝ r f →
            (∀ x y : ℝ, |iteratedDeriv r f x - iteratedDeriv r f y| ≤ |x - y| ^ βr) →
            ∀ x ∈ Set.Icc a b,
              |deriv f x -
                (Polynomial.derivative
                  ((approxValueTree r a b).runOut (oracle0 f))).eval x| ≤
                ar * (b - a) ^ ((r : ℝ) + βr - 1)) := by
  exact ⟨valueInterpConst r, one_le_valueInterpConst r, fun hab ↦ approxValueTree_spec hr hab⟩

end ValueInterpolation

end Papers.arxiv_2610_16295
