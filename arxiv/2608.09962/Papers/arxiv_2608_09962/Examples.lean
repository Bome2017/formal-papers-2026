module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Singh, "Fixed-Lowering
   $\mathfrak{sl}_2$-Triples for Laurent-Shift Operators: Exact Stencil Endpoints and Recurrence
   Locality", arXiv:2608.09962, https://arxiv.org/abs/2608.09962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09962.AsymptoticTail
public import Papers.arxiv_2608_09962.DOrthogonality
public import Papers.arxiv_2608_09962.CharlierLocus

/-!
# Section 7: Concrete Examples of Fixed-Lowering $\mathfrak{sl}_2$-Triples

This module formalizes all six examples in Section 7 of Kyle Singh, *Fixed-lowering
$\mathfrak{sl}_2$-triples for Laurent-shift operators: exact stencil endpoints and recurrence
locality* (`arXiv:2608.09962`).

## Main statements

* `Papers.«arxiv-2608.09962».example1_opY`, `example1_eigenPoly`, `example1_recurrence`,
  `example1_layer_bandwidth`, `example1_no_positive_orthogonality`: Example 1 (minimal layer
  $\mathcal{L}_0$, $g(S) = c S^{-1}$).
* `Papers.«arxiv-2608.09962».example2_cartan_operator`, `example2_charlier_summary`: Example 2
  (the Charlier locus $g(S) = -a + (a + \beta) S^{-1}$ with $a > 0$).
* `Papers.«arxiv-2608.09962».example3_normalH`, `example3_egf`,
  `example3_degreeRecurrenceCoeff`, `example3_stratum_and_dOrthogonal`: Example 3 (higher
  one-sided layers $g(S) = c S^m$, $m \ge 1$).
* `Papers.«arxiv-2608.09962».example4_normalH`, `example4_normalE`, `example4_egf`,
  `example4_recurrence`, `example4_scalar_equation`, `example4_stratum`: Example 4
  (`ex:quadratic-band`, $g(S) = c S$, complete 6-term raising operator $E$, $2$-orthogonality).
* `Papers.«arxiv-2608.09962».example5_degreeRecurrenceCoeff`, `example5_recurrence`,
  `example5_stencilEndpoints`, `example5_egf`: Example 5 (`ex:negative-power`,
  $g(S) = c S^{-r}$ with $r \ge 2$, finite lattice support vs. infinite recurrence tail).
* `Papers.«arxiv-2608.09962».example6_stencilEndpoints`, `example6_degreeRecurrenceSeries`,
  `example6_degreeRecurrence_tail`: Example 6 (`ex:mixed-shear`,
  $g(S) = \alpha S^{-2} + \beta + \gamma S^2$ with $\alpha \gamma \ne 0$).

## Source correspondence

* Section 7 (`ex:quadratic-band`, `ex:negative-power`, `eq:infinite-tail-example`,
  `ex:mixed-shear`) in `main-3.tex` (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial MeasureTheory
open scoped PowerSeries

section Helpers

private lemma coeff_laurentC_mul_T {K : Type*} [CommRing K] (c : K) (m j : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T m).coeff j = if m = j then c else 0 := by
  classical
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change (Finsupp.single m c) j = _
  rw [Finsupp.single_apply]

private lemma coeff_laurentC {K : Type*} [CommRing K] (c : K) (j : ℤ) :
    (LaurentPolynomial.C c).coeff j = if (0 : ℤ) = j then c else 0 := by
  rw [← mul_one (LaurentPolynomial.C c), ← LaurentPolynomial.T_zero, coeff_laurentC_mul_T]

private lemma laurentToSeriesD_C_mul_T {K : Type*} [CommRing K] (c : K) (j : ℤ) :
    laurentToSeriesD (LaurentPolynomial.C c * LaurentPolynomial.T j) =
      c • laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹]) := by
  rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, map_smul]

private lemma degreeRecurrenceSeries_C_mul_T_eq {K : Type*} [CommRing K] (c : K) (j : ℤ) :
    degreeRecurrenceSeries (LaurentPolynomial.C c * LaurentPolynomial.T j) =
      c • laurentToSeriesD (LaurentPolynomial.T (j + 1) : K[T;T⁻¹]) := by
  rw [degreeRecurrenceSeries_def, mul_left_comm, ← LaurentPolynomial.T_add, add_comm 1 j,
    laurentToSeriesD_C_mul_T]

private lemma laurentToSeriesD_T_natCast {K : Type*} [CommRing K] (n : ℕ) :
    laurentToSeriesD (LaurentPolynomial.T (n : ℤ) : K[T;T⁻¹]) = (1 + PowerSeries.X) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, LaurentPolynomial.T_add, map_mul, ih, laurentToSeriesD_T_one, pow_succ]

private lemma oneAddPow_zero_eq {K : Type*} [Field K] [CharZero K] :
    (oneAddPow (0 : K)) = 1 := by
  have hd_mul : d⁄dX (oneAddPow (0 : K)) * (1 + PowerSeries.X) = 0 := by
    rw [derivative_oneAddPow_mul_one_add_X, zero_smul]
  have hd : d⁄dX (oneAddPow (0 : K)) = d⁄dX (1 : PowerSeries K) := by
    have hinv := congrArg (· * laurentToSeriesD (LaurentPolynomial.T (-1) : K[T;T⁻¹])) hd_mul
    rw [zero_mul, mul_assoc, ← laurentToSeriesD_T_one, ← map_mul, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, map_one, mul_one] at hinv
    rw [hinv, PowerSeries.derivative_one]
  exact PowerSeries.derivative.ext hd (by rw [constantCoeff_oneAddPow, map_one])

private lemma logDeriv_shearSimilaritySeries {K : Type*} [Field K] [CharZero K]
    (g : K[T;T⁻¹]) :
    PowerSeries.logDeriv (shearSimilaritySeries g) = laurentToSeriesD g := by
  have hc : PowerSeries.constantCoeff (shearSimilaritySeries g) ≠ 0 := by
    rw [constantCoeff_shearSimilaritySeries]
    exact one_ne_zero
  rw [PowerSeries.logDeriv_eq_derivative_mul_inv _ (constantCoeff_shearSimilaritySeries g),
    derivative_shearSimilaritySeries, mul_assoc,
    PowerSeries.mul_inv_cancel (shearSimilaritySeries g) hc, mul_one]

end Helpers

section Example1

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Example 1 (`main-3.tex:1084-1096`): raising operator $Y = (x + c) S^{-1}$ for
$g(S) = c S^{-1}$. -/
theorem example1_opY (c : K) :
    (opX : LaurentShiftAlg K) +
      laurentEmbed (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) =
      polyC (Polynomial.X + Polynomial.C c) * shiftS (-1) :=
  opX_add_minimal_shear c

/-- Example 1 (`main-3.tex:1084-1096`): eigenpolynomials $p_n(x) = (x + c)^{\underline{n}}$
for $g(S) = c S^{-1}$. -/
theorem example1_eigenPoly (c : K) (n : ℕ) :
    eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) n =
      (descPochhammer K n).comp (Polynomial.X + Polynomial.C c) :=
  eigenPoly_minimalLayer c n

/-- Example 1 (`main-3.tex:1084-1096`): two-term degree recurrence
$x p_n = p_{n+1} + (n - c) p_n$ for $g(S) = c S^{-1}$. -/
theorem example1_recurrence (c : K) (n : ℕ) :
    Polynomial.X * eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) n =
      eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) (n + 1) +
        ((n : K) - c) • eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) n := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T (-1)
  have hmem : g ∈ minimalShearSubmodule K :=
    (mem_minimalShearSubmodule_iff_exists g).mpr ⟨c, rfl⟩
  have hc : g.coeff (-1) = c := by simp [g, coeff_laurentC_mul_T]
  have hrec := ((nested_loci_correspondence g (0 : K)).2.2.2.mp hmem).2.2.2 n
  rwa [hc] at hrec

/-- Example 1 (`main-3.tex:1084-1096`): membership in the minimal one-sided layer $\mathcal{L}_0$
and exact lower bandwidth $0$. -/
theorem example1_layer_bandwidth (c lam : K) :
    inStencilLayer 0
        (normalH (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) lam)
        (normalE (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) lam) ∧
      exactLowerBandwidth
        (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-1))) = 0 := by
  have hlayer : inStencilLayer 0
      (normalH (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) lam)
      (normalE (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) lam) :=
    (inStencilLayer_zero_iff _ _).mpr ⟨c, lam, rfl, rfl⟩
  exact ⟨hlayer, ((inStencilLayer_zero_bandwidth_iff _ lam).mp hlayer).2⟩

/-- Example 1 (`main-3.tex:1084-1096`): over $\mathbb{R}$, the two-term recurrence for
$g(S) = c S^{-1}$ admits no nondegenerate infinite-support positive orthogonality measure. -/
theorem example1_no_positive_orthogonality (c : ℝ) :
    ¬ ∃ μ : Measure ℝ,
      IsOrthogonalMeasure
        (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-1) : ℝ[T;T⁻¹])) μ := by
  intro h
  have h3 := ((positive_orthogonality_iff
    (LaurentPolynomial.C c * LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]) 0).out 1 3).mp h
  have hc0 : (LaurentPolynomial.C c * LaurentPolynomial.T (-1) : ℝ[T;T⁻¹]).coeff 0 = 0 := by
    simp [coeff_laurentC_mul_T]
  have hlt := h3.2
  rw [hc0] at hlt
  exact lt_irrefl (0 : ℝ) hlt

end Example1

section Example2

/-- Example 2 (`main-3.tex:1098-1105`): for $g(S) = -a + (a + \beta) S^{-1}$ with $a > 0$,
$H$ is an exact three-point difference operator with support $\{-1, 0, 1\}$, endpoints
$\nu_-(H) = -1$ and $\nu_+(H) = 1$, and normalized form $\frac{H + \lambda}{2}$. -/
theorem example2_cartan_operator {a : ℝ} (ha : 0 < a) (β lam : ℝ) :
    suppS (normalH (charlierShear a β) lam) = {-1, 0, 1} ∧
      nuMin (normalH_ne_zero (charlierShear a β) lam) = -1 ∧
      nuMax (normalH_ne_zero (charlierShear a β) lam) = 1 ∧
      (1 / 2 : ℝ) •
          (normalH (charlierShear a β) lam + algebraMap ℝ (LaurentShiftAlg ℝ) lam) =
        (-a) • shiftS 1 + polyC (Polynomial.X + Polynomial.C (2 * a + β)) -
          polyC (Polynomial.X + Polynomial.C (a + β)) * shiftS (-1) := by
  have hg_coeff : ∀ j : ℤ, (charlierShear a β).coeff j =
      (if (0 : ℤ) = j then -a else 0) + (if (-1 : ℤ) = j then a + β else 0) := by
    intro j
    rw [charlierShear_def, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_laurentC, coeff_laurentC_mul_T]
  have hsupp : suppS (normalH (charlierShear a β) lam) = {-1, 0, 1} := by
    ext j
    rw [mem_suppS_iff, shiftCoeff_normalH]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne j (-1) with rfl | hjm1
    · refine iff_of_true ?_ (Or.inl rfl)
      simp only [hg_coeff, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, zero_add]
      intro h0
      have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
      simp at hc1
    · rcases eq_or_ne j 0 with rfl | hj0
      · refine iff_of_true ?_ (Or.inr (Or.inl rfl))
        intro h0
        have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
        simp at hc1
      · rcases eq_or_ne j 1 with rfl | hj1
        · refine iff_of_true ?_ (Or.inr (Or.inr rfl))
          simp only [hg_coeff, show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ -1 by decide,
            ↓reduceIte, zero_add, add_zero]
          norm_num [Polynomial.C_eq_zero, ha.ne']
        · refine iff_of_false ?_ (by tauto)
          rw [not_not, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hjm1), zero_add, zero_add, hg_coeff, hg_coeff]
          have h1 : (0 : ℤ) ≠ j - 1 := by omega
          have h2 : (-1 : ℤ) ≠ j - 1 := by omega
          have h3 : (0 : ℤ) ≠ j := by omega
          have h4 : (-1 : ℤ) ≠ j := by omega
          simp [h1, h2, h3, h4]
  have hmin : nuMin (normalH_ne_zero (charlierShear a β) lam) = -1 := by
    rw [nuMin_eq_iff]
    refine ⟨mem_suppS_iff.mp (hsupp ▸ by simp), fun j hj ↦ ?_⟩
    have hj_mem : j ∈ ({-1, 0, 1} : Finset ℤ) := hsupp ▸ mem_suppS_iff.mpr hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
    omega
  have hmax : nuMax (normalH_ne_zero (charlierShear a β) lam) = 1 := by
    rw [nuMax_eq_iff]
    refine ⟨mem_suppS_iff.mp (hsupp ▸ by simp), fun j hj ↦ ?_⟩
    have hj_mem : j ∈ ({-1, 0, 1} : Finset ℤ) := hsupp ▸ mem_suppS_iff.mpr hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
    omega
  exact ⟨hsupp, hmin, hmax, charlier_normalH_half a β lam⟩

/-- Example 2 (`main-3.tex:1098-1105`): complete summary of the Charlier-locus example
$g(S) = -a + (a + \beta) S^{-1}$ ($a > 0$), combining the three-point Cartan operator,
three-term recurrence, translated monic Charlier identification, and positive orthogonality
against `translatedPoissonMeasure a β`. -/
theorem example2_charlier_summary {a : ℝ} (ha : 0 < a) (β lam : ℝ) :
    suppS (normalH (charlierShear a β) lam) ⊆ {-1, 0, 1} ∧
      nuMin (normalH_ne_zero (charlierShear a β) lam) = -1 ∧
      nuMax (normalH_ne_zero (charlierShear a β) lam) = 1 ∧
      (1 / 2 : ℝ) •
          (normalH (charlierShear a β) lam + algebraMap ℝ (LaurentShiftAlg ℝ) lam) =
        (-a) • shiftS 1 + polyC (Polynomial.X + Polynomial.C (2 * a + β)) -
          polyC (Polynomial.X + Polynomial.C (a + β)) * shiftS (-1) ∧
      (∀ n : ℕ, Polynomial.X * eigenPoly (charlierShear a β) n =
        eigenPoly (charlierShear a β) (n + 1) +
          ((n : ℝ) - β) • eigenPoly (charlierShear a β) n +
          (a * (n : ℝ)) • eigenPoly (charlierShear a β) (n - 1)) ∧
      (∀ n : ℕ, eigenPoly (charlierShear a β) n =
        (monicCharlierPoly a n).comp (Polynomial.X + Polynomial.C (a + β))) ∧
      IsOrthogonalMeasure (eigenPoly (charlierShear a β)) (translatedPoissonMeasure a β) := by
  obtain ⟨hsupp, hmin, hmax, hhalf⟩ := example2_cartan_operator ha β lam
  exact ⟨le_of_eq hsupp, hmin, hmax, hhalf, eigenPoly_charlierShear_recurrence a β,
    eigenPoly_charlierShear_eq_comp a β, isOrthogonalMeasure_eigenPoly_charlierShear ha β⟩

end Example2

section Example3

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Example 3 (`main-3.tex:1107-1118`): normal-form Cartan operator
$H = 2x - 2x S^{-1} + 2c(S^{m+1} - S^m) - \lambda$ for $g(S) = c S^m$. -/
theorem example3_normalH (m : ℕ) (c lam : K) :
    normalH (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) lam =
      2 * polyX - 2 * polyX * shiftS (-1) +
        (2 * c) • (shiftS (m + 1 : ℤ) - shiftS (m : ℤ)) -
        algebraMap K (LaurentShiftAlg K) lam := by
  have hbase : 2 * (opX : LaurentShiftAlg K) * opD = 2 * polyX - 2 * polyX * shiftS (-1) := by
    have hXD : (opX : LaurentShiftAlg K) * opD = polyX - polyX * shiftS (-1) := by
      calc (polyX * shiftS (-1)) * (shiftS 1 - 1)
          = polyX * (shiftS (-1) * shiftS 1) - polyX * shiftS (-1) := by noncomm_ring
        _ = polyX - polyX * shiftS (-1) := by simp
    calc 2 * (opX : LaurentShiftAlg K) * opD
        = 2 * ((opX : LaurentShiftAlg K) * opD) := mul_assoc _ _ _
      _ = 2 * (polyX - polyX * shiftS (-1)) := by rw [hXD]
      _ = 2 * polyX - 2 * polyX * shiftS (-1) := by noncomm_ring
  have hg_embed :
      laurentEmbed (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) =
        c • (shiftS (m : ℤ) : LaurentShiftAlg K) := by
    rw [map_mul, laurentEmbed_C, laurentEmbed_T, ← algebraMap_laurentShiftAlg, Algebra.smul_def]
  have h2gD :
      2 * (laurentEmbed (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) * opD) =
        (2 * c) • (shiftS (m + 1 : ℤ) - (shiftS (m : ℤ) : LaurentShiftAlg K)) := by
    have h2 : (2 : LaurentShiftAlg K) = algebraMap K (LaurentShiftAlg K) 2 := by rw [map_ofNat]
    have hd : (opD : LaurentShiftAlg K) = shiftS 1 - 1 := rfl
    rw [hg_embed, hd, mul_sub, mul_one, smul_mul_assoc, shiftS_mul_shiftS, ← smul_sub,
      h2, ← Algebra.smul_def, smul_smul]
  have hnH :
      normalH (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) lam =
        2 * (opX : LaurentShiftAlg K) * opD +
          2 * (laurentEmbed (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) * opD) -
          algebraMap K (LaurentShiftAlg K) lam := by
    change 2 * (opX + laurentEmbed _) * opD - _ = _
    noncomm_ring
  rw [hnH, hbase, h2gD]

/-- Example 3 (`main-3.tex:1107-1118`): exponential generating function
$\sum_{n \ge 0} p_n(x) \frac{z^n}{n!} = \exp\bigl(\frac{c}{m + 1}((1 + z)^{m + 1} - 1)\bigr)
(1 + z)^x$ for $g(S) = c S^m$. -/
theorem example3_egf (m : ℕ) (c : K) :
    egfOfSeq (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ))) =
      PowerSeries.map Polynomial.C
        ((PowerSeries.exp K).subst
          ((c / ((m : K) + 1)) • (oneAddPow ((m + 1 : ℤ) : K) - 1))) *
        descFactorialEGF K := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)
  have hsupp : g.coeff.support ⊆ Finset.Icc (m : ℤ) (m : ℤ) := by
    intro j hj
    have hj_ne := Finsupp.mem_support_iff.mp hj
    rw [coeff_laurentC_mul_T] at hj_ne
    split_ifs at hj_ne with hmj
    · subst hmj; simp
    · exact False.elim (hj_ne rfl)
  have hA := deltaAppell_explicit_formula (constantCoeff_shearSimilaritySeries g)
    hsupp (logDeriv_shearSimilaritySeries g)
  have hcm1 : g.coeff (-1) = 0 := by
    rw [coeff_laurentC_mul_T, ite_eq_right_iff]; intro h; omega
  have herase : (Finset.Icc (m : ℤ) (m : ℤ)).erase (-1) = {(m : ℤ)} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hdenom : c / (((m : ℤ) + 1 : ℤ) : K) = c / ((m : K) + 1) := by push_cast; rfl
  rw [hcm1, oneAddPow_zero_eq, one_mul, herase, Finset.sum_singleton] at hA
  have hgc : g.coeff (m : ℤ) = c := by simp [g, coeff_laurentC_mul_T]
  rw [hgc, hdenom] at hA
  change egfOfSeq (eigenPoly g) = _
  rw [eigenPoly_egf g, hA]

omit [CharZero K] in
/-- Explicit degree-recurrence coefficients $h_k = c \binom{m + 1}{k}$ for $g(S) = c S^m$. -/
theorem example3_degreeRecurrenceCoeff (m : ℕ) (c : K) (k : ℕ) :
    degreeRecurrenceCoeff (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) k =
      c * (((m + 1).choose k : ℕ) : K) := by
  rw [degreeRecurrenceCoeff_apply, degreeRecurrenceSeries_C_mul_T_eq,
    show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) from (Nat.cast_succ m).symm,
    laurentToSeriesD_T_natCast, PowerSeries.coeff_smul, smul_eq_mul]
  congr 1
  have hpoly : (1 + PowerSeries.X : PowerSeries K) ^ (m + 1) =
      (((1 + Polynomial.X : K[X]) ^ (m + 1) : K[X]) : PowerSeries K) := by
    rw [← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add, ← Polynomial.coe_pow]
  rw [hpoly, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Example 3 (`main-3.tex:1107-1118`): for every $m \in \mathbb{N}$ (and in particular
$m \ge 1$) and $g(S) = c S^m$ ($c \ne 0$), the triple lies in $\mathcal{L}_{m+1} \setminus
\mathcal{L}_m$, has exact lower bandwidth $m + 1$, is regular $(m + 1)$-orthogonal, has vanishing
recurrence coefficients for $k > m + 1$, and has nonzero deepest term
$-c \cdot n^{\underline{m+1}} \ne 0$ for all $n \ge m + 1$. -/
theorem example3_stratum_and_dOrthogonal (m : ℕ) {c : K} (hc : c ≠ 0) (lam : K) :
    inStencilLayer (m + 1)
        (normalH (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) lam)
        (normalE (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) lam) ∧
      ¬ inStencilLayer m
        (normalH (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) lam)
        (normalE (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) lam) ∧
      exactLowerBandwidth (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ))) =
        ((m + 1 : ℕ) : ℕ∞) ∧
      IsRegularDOrthogonal
        (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ))) (m + 1) ∧
      (∀ k : ℕ, m + 1 < k →
        degreeRecurrenceCoeff (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) k = 0) ∧
      (∀ n : ℕ, m + 1 ≤ n →
        Polynomial.X * eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) n =
          eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) (n + 1) +
            ((n : K) - c) •
              eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) n -
            ∑ k ∈ Finset.Icc 1 (m + 1),
              (c * (((m + 1).choose k : ℕ) : K) * (n.descFactorial k : K)) •
                eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) (n - k) ∧
        -(degreeRecurrenceCoeff (LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)) (m + 1) *
            (n.descFactorial (m + 1) : K)) =
          -c * (n.descFactorial (m + 1) : K) ∧
        -c * (n.descFactorial (m + 1) : K) ≠ 0) := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ)
  have hsupp : g.coeff.support ⊆ Finset.Icc (m : ℤ) (m : ℤ) := by
    intro j hj
    have hj_ne := Finsupp.mem_support_iff.mp hj
    rw [coeff_laurentC_mul_T] at hj_ne
    split_ifs at hj_ne with hmj
    · subst hmj; simp
    · exact False.elim (hj_ne rfl)
  have hgm : g.coeff (m : ℤ) = c := by simp [g, coeff_laurentC_mul_T]
  have hp : g.coeff (m : ℤ) ≠ 0 := by rw [hgm]; exact hc
  obtain ⟨hbw_eq, hcases⟩ :=
    (exactLowerBandwidth_eigenPoly_cases hsupp hp hp).2.2 ⟨by omega, by omega⟩
  have htoNat : ((m : ℤ) + 1).toNat = m + 1 := by
    rw [← Nat.cast_succ, Int.toNat_natCast]
  simp only [htoNat, hgm] at hbw_eq hcases
  have hm1 : 1 ≤ m + 1 := by omega
  have hstratum := (inStencilLayer_sdiff_iff_exactLowerBandwidth hm1 g lam).mpr hbw_eq
  rw [Nat.add_sub_cancel] at hstratum
  have hreg := (inStencilLayer_sdiff_iff_isRegularDOrthogonal hm1 g lam).mp
    (by rwa [Nat.add_sub_cancel])
  have hhk : ∀ k : ℕ, m + 1 < k → degreeRecurrenceCoeff g k = 0 := fun k hk ↦ by
    rw [example3_degreeRecurrenceCoeff, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]
  refine ⟨hstratum.1, hstratum.2, hbw_eq, hreg, hhk, fun n hn ↦ ?_⟩
  obtain ⟨hrec, hdeep, hdeep_ne⟩ := hcases n hn
  have h0 : degreeRecurrenceCoeff g 0 = c := by
    rw [example3_degreeRecurrenceCoeff, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [h0] at hrec
  refine ⟨?_, hdeep, hdeep_ne⟩
  rw [hrec]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [example3_degreeRecurrenceCoeff]

end Example3

section Example4

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Example 4 (`ex:quadratic-band`, `main-3.tex:1120-1150`): Cartan operator
$H = 2c S^2 - 2c S + (2x - \lambda) - 2x S^{-1}$ for $g(S) = c S$. -/
theorem example4_normalH (c lam : K) :
    normalH (LaurentPolynomial.C c * LaurentPolynomial.T 1) lam =
      (2 * c) • shiftS 2 - (2 * c) • shiftS 1 +
        (2 * polyX - algebraMap K (LaurentShiftAlg K) lam) - 2 * polyX * shiftS (-1) := by
  have h := example3_normalH 1 c lam
  rw [Nat.cast_one] at h
  norm_num at h
  rw [h, smul_sub]
  abel

omit [CharZero K] in
/-- Example 4 (`ex:quadratic-band`, `main-3.tex:1128-1132`): complete 6-term raising operator
$E = c^2 S^3 - c^2 S^2 + (2cx + c - \lambda c) S - (2cx + c) + x(x - 1 - \lambda) S^{-1} -
x(x - 1) S^{-2}$ for $g(S) = c S$. -/
theorem example4_normalE (c lam : K) :
    normalE (LaurentPolynomial.C c * LaurentPolynomial.T 1) lam =
      (c ^ 2) • shiftS 3 - (c ^ 2) • shiftS 2 +
        polyC ((2 * c) • Polynomial.X + Polynomial.C (c - lam * c)) * shiftS 1 -
        polyC ((2 * c) • Polynomial.X + Polynomial.C c) +
        polyC (Polynomial.X * (Polynomial.X - Polynomial.C (1 + lam))) * shiftS (-1) -
        polyC (Polynomial.X * (Polynomial.X - 1)) * shiftS (-2) := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T 1
  have hg_sq : g ^ 2 = LaurentPolynomial.C (c ^ 2) * LaurentPolynomial.T 2 := by
    dsimp only [g]
    rw [sq]
    calc LaurentPolynomial.C c * LaurentPolynomial.T 1 *
          (LaurentPolynomial.C c * LaurentPolynomial.T 1)
        = (LaurentPolynomial.C c * LaurentPolynomial.C c) *
            (LaurentPolynomial.T 1 * LaurentPolynomial.T 1) := by ring
      _ = LaurentPolynomial.C (c ^ 2) * LaurentPolynomial.T 2 := by
          rw [← map_mul, ← sq, ← LaurentPolynomial.T_add]
          norm_num
  have hcoeff_g : ∀ k : ℤ,
      (LaurentPolynomial.C c * LaurentPolynomial.T 1).coeff k =
        if (1 : ℤ) = k then c else 0 :=
    fun k ↦ coeff_laurentC_mul_T c 1 k
  have hcoeff_g2 : ∀ k : ℤ,
      ((LaurentPolynomial.C c * LaurentPolynomial.T 1) ^ 2).coeff k =
        if (2 : ℤ) = k then c ^ 2 else 0 := by
    intro k; change (g ^ 2).coeff k = _; rw [hg_sq, coeff_laurentC_mul_T]
  refine shiftCoeff_ext fun j ↦ ?_
  rw [shiftCoeff_normalE]
  have hsmul_shift : ∀ (r : K) (m : ℤ),
      shiftCoeff (r • (shiftS m : LaurentShiftAlg K)) j =
        if m = j then Polynomial.C r else 0 := by
    intro r m
    rw [shiftCoeff_smul]
    change r • shiftCoeff (shiftMonomial m 1) j = _
    rw [shiftCoeff_shiftMonomial]
    split_ifs
    · rw [Algebra.smul_def, mul_one, Polynomial.C_eq_algebraMap]
    · rw [smul_zero]
  have hpoly_shift : ∀ (p : K[X]) (m : ℤ),
      shiftCoeff (polyC p * (shiftS m : LaurentShiftAlg K)) j = if m = j then p else 0 := by
    intro p m
    rw [polyC_mul_shiftS, shiftCoeff_shiftMonomial]
  have hpoly_zero : ∀ p : K[X],
      shiftCoeff (polyC p : LaurentShiftAlg K) j = if (0 : ℤ) = j then p else 0 := by
    intro p
    rw [polyC_def, shiftCoeff_shiftMonomial]
  rw [shiftCoeff_sub, shiftCoeff_add, shiftCoeff_sub, shiftCoeff_add, shiftCoeff_sub,
    hsmul_shift (c ^ 2) 3, hsmul_shift (c ^ 2) 2, hpoly_shift _ 1, hpoly_zero _,
    hpoly_shift _ (-1), hpoly_shift _ (-2)]
  simp_rw [hcoeff_g, hcoeff_g2]
  by_cases hj3 : j = 3
  · subst hj3; simp
  · by_cases hj2 : j = 2
    · subst hj2; simp
    · by_cases hj1 : j = 1
      · subst hj1
        simp [Algebra.smul_def, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_ofNat]
        ring
      · by_cases hj0 : j = 0
        · subst hj0
          simp [Algebra.smul_def, Polynomial.C_ofNat]
          ring
        · by_cases hjm1 : j = -1
          · subst hjm1
            simp [Polynomial.C_add]
            ring
          · by_cases hjm2 : j = -2
            · subst hjm2; simp
            · have h1 : (1 : ℤ) ≠ j + 1 := by omega
              have h2 : (2 : ℤ) ≠ j - 1 := by omega
              simp [Ne.symm hj3, Ne.symm hj2, Ne.symm hj1, Ne.symm hj0, Ne.symm hjm1,
                Ne.symm hjm2, hjm1, hjm2, h1, h2]

/-- Example 4 (`ex:quadratic-band`, `main-3.tex:1134-1138`): exponential generating function
$\sum_{n \ge 0} p_n(x) \frac{z^n}{n!} = \exp\bigl(cz + \frac{c}{2} z^2\bigr) (1 + z)^x$ for
$g(S) = c S$. -/
theorem example4_egf (c : K) :
    egfOfSeq (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1)) =
      PowerSeries.map Polynomial.C
        ((PowerSeries.exp K).subst (c • PowerSeries.X + (c / 2) • PowerSeries.X ^ 2)) *
        descFactorialEGF K := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T 1
  have hsupp : g.coeff.support ⊆ Finset.Icc 1 1 := by
    intro j hj
    have hj_ne := Finsupp.mem_support_iff.mp hj
    rw [coeff_laurentC_mul_T] at hj_ne
    split_ifs at hj_ne with hj1
    · subst hj1; simp
    · exact False.elim (hj_ne rfl)
  have hA := deltaAppell_explicit_formula (constantCoeff_shearSimilaritySeries g)
    hsupp (logDeriv_shearSimilaritySeries g)
  have hcm1 : g.coeff (-1) = 0 := by simp [g, coeff_laurentC_mul_T]
  have herase : (Finset.Icc (1 : ℤ) 1).erase (-1) = {1} := by decide
  have hgc : g.coeff 1 = c := by simp [g, coeff_laurentC_mul_T]
  have hpow2 : oneAddPow ((1 + 1 : ℤ) : K) - 1 =
      2 • PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [show (1 + 1 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.cast_natCast,
      ← Int.cast_natCast 2, oneAddPow_intCast, laurentToSeriesD_T_natCast]
    have hexp : (1 + PowerSeries.X : PowerSeries K) ^ 2 =
        1 + 2 • PowerSeries.X + PowerSeries.X ^ 2 := by
      rw [two_nsmul]
      ring
    rw [hexp, add_assoc, add_sub_cancel_left]
  have harg : (c / ((1 + 1 : ℤ) : K)) • ((2 • PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries K)) =
      c • PowerSeries.X + (c / 2) • PowerSeries.X ^ 2 := by
    have hc2 : (c / 2) • (2 • (PowerSeries.X : PowerSeries K)) = c • PowerSeries.X := by
      rw [two_nsmul, smul_add, ← add_smul, add_halves]
    rw [show ((1 + 1 : ℤ) : K) = 2 by norm_num, smul_add, hc2]
  rw [hcm1, oneAddPow_zero_eq, one_mul, herase, Finset.sum_singleton, hgc, hpow2, harg] at hA
  change egfOfSeq (eigenPoly g) = _
  rw [eigenPoly_egf g, hA]

/-- Example 4 (`ex:quadratic-band`, `main-3.tex:1140-1143`): four-term recurrence
$x p_n = p_{n+1} + (n - c) p_n - 2 c n p_{n-1} - c n^{\underline{2}} p_{n-2}$ for $g(S) = c S$.
-/
theorem example4_recurrence (c : K) (n : ℕ) :
    Polynomial.X * eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) n =
      eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) (n + 1) +
        ((n : K) - c) • eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) n -
        (2 * c * (n : K)) • eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) (n - 1) -
        (c * (n.descFactorial 2 : K)) •
          eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) (n - 2) := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T 1
  have hcoeff : ∀ k : ℕ, degreeRecurrenceCoeff g k = c * ((Nat.choose 2 k : ℕ) : K) := by
    intro k
    simpa [g] using example3_degreeRecurrenceCoeff 1 c k
  have h0 : degreeRecurrenceCoeff g 0 = c := by rw [hcoeff]; norm_num
  have h1 : degreeRecurrenceCoeff g 1 = 2 * c := by rw [hcoeff]; norm_num; ring
  have h2 : degreeRecurrenceCoeff g 2 = c := by rw [hcoeff]; norm_num
  have hgt : ∀ k : ℕ, 2 < k → degreeRecurrenceCoeff g k = 0 := fun k hk ↦ by
    rw [hcoeff, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]
  change Polynomial.X * eigenPoly g n =
    eigenPoly g (n + 1) + ((n : K) - c) • eigenPoly g n -
      (2 * c * (n : K)) • eigenPoly g (n - 1) -
      (c * (n.descFactorial 2 : K)) • eigenPoly g (n - 2)
  rw [eigenPoly_mul_X g n, h0]
  rcases n with _ | _ | n
  · simp
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.descFactorial_self, h1]
    have hdf : (1 : ℕ).descFactorial 2 = 0 := Nat.descFactorial_of_lt (by omega)
    rw [hdf]
    simp
  · have hsub : Finset.Icc 1 2 ⊆ Finset.Icc 1 (n + 2) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk ⊢; exact ⟨hk.1, by omega⟩
    have hsum : ∑ k ∈ Finset.Icc 1 (n + 2),
          (degreeRecurrenceCoeff g k * ((n + 2).descFactorial k : K)) •
            eigenPoly g (n + 2 - k) =
        ∑ k ∈ Finset.Icc 1 2,
          (degreeRecurrenceCoeff g k * ((n + 2).descFactorial k : K)) •
            eigenPoly g (n + 2 - k) := by
      symm
      refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      have hkgt : 2 < k := by omega
      rw [hgt k hkgt, zero_mul, zero_smul]
    have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hsum, hIcc12, Finset.sum_pair (by decide), h1, h2]
    have hdf1 : (n + 2).descFactorial 1 = n + 2 := Nat.descFactorial_one (n + 2)
    rw [hdf1]
    simp only [Nat.add_sub_cancel, Nat.reduceSubDiff]
    rw [sub_add_eq_sub_sub]

/-- Example 4 (`ex:quadratic-band`, `main-3.tex:1145-1148`): scalar lattice difference equation
$x(p_n(x) - p_n(x - 1)) + c(p_n(x + 2) - p_n(x + 1)) = n p_n(x)$ for $g(S) = c S$. -/
theorem example4_scalar_equation (c : K) (n : ℕ) :
    Polynomial.X * (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) n -
        polyShift (-1) (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) n)) +
      c • (polyShift 2 (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) n) -
        polyShift 1 (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) n)) =
      (n : K) • eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1) n := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T 1
  have hsupp : g.coeff.support ⊆ Finset.Icc 1 1 := by
    intro j hj
    have hj_ne := Finsupp.mem_support_iff.mp hj
    rw [coeff_laurentC_mul_T] at hj_ne
    split_ifs at hj_ne with hj1
    · subst hj1; simp
    · exact False.elim (hj_ne rfl)
  have hdiff := eigenPoly_difference_eq_of_Icc hsupp n
  have hgc : g.coeff 1 = c := by simp [g, coeff_laurentC_mul_T]
  rw [Finset.Icc_self, Finset.sum_singleton, hgc] at hdiff
  simpa [g] using hdiff

/-- Example 4 (`ex:quadratic-band`, `main-3.tex:1149-1150`): for $c \ne 0$, $g(S) = c S$ lies
in the exact stratum $\mathcal{L}_2 \setminus \mathcal{L}_1$, has exact lower bandwidth $2$, and
is a regular $2$-orthogonal $\Delta$-Appell system. -/
theorem example4_stratum {c : K} (hc : c ≠ 0) (lam : K) :
    inStencilLayer 2
        (normalH (LaurentPolynomial.C c * LaurentPolynomial.T 1) lam)
        (normalE (LaurentPolynomial.C c * LaurentPolynomial.T 1) lam) ∧
      ¬ inStencilLayer 1
        (normalH (LaurentPolynomial.C c * LaurentPolynomial.T 1) lam)
        (normalE (LaurentPolynomial.C c * LaurentPolynomial.T 1) lam) ∧
      exactLowerBandwidth (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1)) = 2 ∧
      IsRegularDOrthogonal (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T 1)) 2 := by
  have h := example3_stratum_and_dOrthogonal 1 hc lam
  simp only [Nat.cast_one] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Example4

section Example5

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Example 5 (`ex:negative-power`, `main-3.tex:1152-1157`): negative-binomial power series
$h(D) = c (1 + D)^{1 - r}$ and Taylor coefficients
$h_k = c (-1)^k \binom{r + k - 2}{k}$ for $g(S) = c S^{-r}$ ($r \ge 2$). -/
theorem example5_degreeRecurrenceCoeff {r : ℕ} (hr : 2 ≤ r) (c : K) (k : ℕ) :
    degreeRecurrenceSeries (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) =
        c • PowerSeries.rescale (-1 : K) (PowerSeries.invOneSubPow K (r - 1)).val ∧
      degreeRecurrenceCoeff (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) k =
        c * (-1 : K) ^ k * (((r + k - 2).choose k : ℕ) : K) := by
  have hj : -(r : ℤ) ≤ -2 := by omega
  have hm : (-(-(r : ℤ)) - 2).toNat = r - 2 := by
    have h0 : ((-(-(r : ℤ)) - 2).toNat : ℤ) = -(-(r : ℤ)) - 2 := Int.toNat_of_nonneg (by omega)
    omega
  have ha : ((k : ℤ) - (-(r : ℤ)) - 2).toNat = r + k - 2 := by
    have h0 : (((k : ℤ) - (-(r : ℤ)) - 2).toNat : ℤ) = (k : ℤ) - (-(r : ℤ)) - 2 :=
      Int.toNat_of_nonneg (by omega)
    omega
  refine ⟨?_, ?_⟩
  · rw [degreeRecurrenceSeries_C_mul_T_eq, laurentToSeriesD_T_add_one_of_le_neg_two hj, hm,
      show r - 2 + 1 = r - 1 by omega]
  · rw [degreeRecurrenceCoeff_apply, degreeRecurrenceSeries_C_mul_T_eq,
      PowerSeries.coeff_smul, smul_eq_mul, coeff_laurentToSeriesD_T_add_one_of_le_neg_two hj k,
      ha, hm, ← Nat.choose_symm (by omega : k ≤ r + k - 2),
      show r + k - 2 - k = r - 2 by omega, mul_assoc]

/-- Example 5 (`ex:negative-power`, `eq:infinite-tail-example`, `main-3.tex:1158-1164`):
explicit infinite-tail recurrence
$x p_n = p_{n+1} + (n - c) p_n - c \sum_{k=1}^n (-1)^k \binom{r+k-2}{k} n^{\underline{k}} p_{n-k}$,
nonvanishing at every depth $1 \le k \le n$, and infinite lower bandwidth. -/
theorem example5_recurrence {r : ℕ} (hr : 2 ≤ r) {c : K} (hc : c ≠ 0) :
    (∀ n : ℕ,
      Polynomial.X * eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) n =
        eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) (n + 1) +
          ((n : K) - c) •
            eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) n -
          c • ∑ k ∈ Finset.Icc 1 n,
            ((-1 : K) ^ k * (((r + k - 2).choose k : ℕ) : K) * (n.descFactorial k : K)) •
              eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) (n - k)) ∧
    (∀ k n : ℕ, 1 ≤ k → k ≤ n →
      eigenPolyCoeff (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) (n - k)
        (Polynomial.X *
          eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) n) ≠ 0) ∧
    exactLowerBandwidth
      (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ)))) = ⊤ := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))
  have hsupp : g.coeff.support ⊆ Finset.Icc (-(r : ℤ)) (-(r : ℤ)) := by
    intro j hj
    have hj_ne := Finsupp.mem_support_iff.mp hj
    rw [coeff_laurentC_mul_T] at hj_ne
    split_ifs at hj_ne with hrj
    · subst hrj; simp
    · exact False.elim (hj_ne rfl)
  have hgr : g.coeff (-(r : ℤ)) = c := by simp [g, coeff_laurentC_mul_T]
  have hp : g.coeff (-(r : ℤ)) ≠ 0 := by rw [hgr]; exact hc
  refine ⟨fun n ↦ ?_, fun k n hk hkn ↦ ?_, ?_⟩
  · have h0 : degreeRecurrenceCoeff g 0 = c := by
      have h := (example5_degreeRecurrenceCoeff hr c 0).2
      simpa [g] using h
    rw [eigenPoly_mul_X g n, h0, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(example5_degreeRecurrenceCoeff hr c k).2, smul_smul]
    congr 1
    ring
  · rw [eigenPolyCoeff_mul_X_eigenPoly g hk hkn, (example5_degreeRecurrenceCoeff hr c k).2]
    have hch : (((r + k - 2).choose k : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hdf : (n.descFactorial k : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
    exact neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hc (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))) hch) hdf)
  · exact (exactLowerBandwidth_eigenPoly_cases hsupp hp hp).1 (by omega)

/-- Example 5 (`ex:negative-power`, `main-3.tex:1164-1171`): finite lattice stencil endpoints
$\nu_-(H) = -r$, $\nu_+(H) = 0$, $\nu_-(E) = -2r$, $\nu_+(E) = -1$ for $g(S) = c S^{-r}$
($r \ge 2$, $c \ne 0$). -/
theorem example5_stencilEndpoints {r : ℕ} (hr : 2 ≤ r) {c : K} (hc : c ≠ 0) (lam : K) :
    nuMin (normalH_ne_zero (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) lam) =
        -(r : ℤ) ∧
      nuMax (normalH_ne_zero (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) lam) =
        0 ∧
      nuMin (normalE_ne_zero (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) lam) =
        -2 * (r : ℤ) ∧
      nuMax (normalE_ne_zero (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))) lam) =
        -1 := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))
  have hsupp : ∀ j : ℤ, g.coeff j ≠ 0 → -(r : ℤ) ≤ j ∧ j ≤ -(r : ℤ) := by
    intro j hj
    rw [coeff_laurentC_mul_T] at hj
    split_ifs at hj with hrj
    · subst hrj; exact ⟨le_rfl, le_rfl⟩
    · exact False.elim (hj rfl)
  have hp : g.coeff (-(r : ℤ)) ≠ 0 := by simpa [g, coeff_laurentC_mul_T] using hc
  obtain ⟨hminH, hmaxH, hminE, hmaxE⟩ := stencilEndpoints_of_bounds hsupp hp hp lam
  rw [min_eq_right (by omega : -(r : ℤ) ≤ -1)] at hminH
  rw [max_eq_left (by omega : -(r : ℤ) + 1 ≤ 0)] at hmaxH
  rw [min_eq_right (by omega : 2 * -(r : ℤ) ≤ -2),
    show (2 : ℤ) * -(r : ℤ) = -2 * (r : ℤ) by ring] at hminE
  rw [max_eq_left (by omega : 2 * -(r : ℤ) + 1 ≤ -1)] at hmaxE
  exact ⟨hminH, hmaxH, hminE, hmaxE⟩

/-- Example 5 (`ex:negative-power`, `main-3.tex:1172-1177`): closed-form $\Delta$-Appell
exponential generating function
$\sum_{n \ge 0} p_n(x) \frac{z^n}{n!} = \exp\bigl(\frac{c}{1 - r}((1 + z)^{1 - r} - 1)\bigr)
(1 + z)^x$ for $g(S) = c S^{-r}$ ($r \ge 2$). -/
theorem example5_egf {r : ℕ} (hr : 2 ≤ r) (c : K) :
    egfOfSeq (eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ)))) =
      PowerSeries.map Polynomial.C
        ((PowerSeries.exp K).subst
          ((c / (1 - (r : K))) • (oneAddPow ((1 - (r : ℤ) : ℤ) : K) - 1))) *
        descFactorialEGF K := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C c * LaurentPolynomial.T (-(r : ℤ))
  have hsupp : g.coeff.support ⊆ Finset.Icc (-(r : ℤ)) (-(r : ℤ)) := by
    intro j hj
    have hj_ne := Finsupp.mem_support_iff.mp hj
    rw [coeff_laurentC_mul_T] at hj_ne
    split_ifs at hj_ne with hrj
    · subst hrj; simp
    · exact False.elim (hj_ne rfl)
  have hA := deltaAppell_explicit_formula (constantCoeff_shearSimilaritySeries g)
    hsupp (logDeriv_shearSimilaritySeries g)
  have hcm1 : g.coeff (-1) = 0 := by
    rw [coeff_laurentC_mul_T, ite_eq_right_iff]; intro h; omega
  have herase : (Finset.Icc (-(r : ℤ)) (-(r : ℤ))).erase (-1) = {-(r : ℤ)} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hj_int : -(r : ℤ) + 1 = 1 - (r : ℤ) := by ring
  have hdenom : c / ((1 - (r : ℤ) : ℤ) : K) = c / (1 - (r : K)) := by push_cast; ring
  rw [hcm1, oneAddPow_zero_eq, one_mul, herase, Finset.sum_singleton, hj_int] at hA
  have hgr : g.coeff (-(r : ℤ)) = c := by simp [g, coeff_laurentC_mul_T]
  rw [hgr, hdenom] at hA
  change egfOfSeq (eigenPoly g) = _
  rw [eigenPoly_egf g, hA]

end Example5

section Example6

variable {K : Type*} [Field K] [CharZero K]

/-- Example 6 (`ex:mixed-shear`, `main-3.tex:1180-1194`): for
$g(S) = \alpha S^{-2} + \beta + \gamma S^2$ with $\alpha \gamma \ne 0$, the stencil endpoints are
$\nu_-(H) = -2$, $\nu_+(H) = 3$, $\nu_-(E) = -4$, $\nu_+(E) = 5$. -/
theorem example6_stencilEndpoints {α : K} (hα : α ≠ 0) (β : K) {γ : K} (hγ : γ ≠ 0)
    (lam : K) :
    nuMin (normalH_ne_zero
        (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
          LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) lam) = -2 ∧
      nuMax (normalH_ne_zero
        (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
          LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) lam) = 3 ∧
      nuMin (normalE_ne_zero
        (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
          LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) lam) = -4 ∧
      nuMax (normalE_ne_zero
        (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
          LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) lam) = 5 := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
    LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2
  have hcoeff : ∀ j : ℤ, g.coeff j =
      (if (-2 : ℤ) = j then α else 0) + (if (0 : ℤ) = j then β else 0) +
        (if (2 : ℤ) = j then γ else 0) := fun j ↦ by
    dsimp only [g]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_laurentC_mul_T, coeff_laurentC, coeff_laurentC_mul_T]
  have hsupp : ∀ j : ℤ, g.coeff j ≠ 0 → (-2 : ℤ) ≤ j ∧ j ≤ 2 := fun j hj ↦ by
    rw [hcoeff] at hj
    split_ifs at hj <;> first | omega | exact False.elim (hj (by simp))
  have hp : g.coeff (-2) ≠ 0 := by rw [hcoeff]; simp [hα]
  have hq : g.coeff 2 ≠ 0 := by rw [hcoeff]; simp [hγ]
  obtain ⟨hminH, hmaxH, hminE, hmaxE⟩ := stencilEndpoints_of_bounds hsupp hp hq lam
  exact ⟨by simpa [g] using hminH, by simpa [g] using hmaxH,
    by simpa [g] using hminE, by simpa [g] using hmaxE⟩

omit [CharZero K] in
/-- Example 6 (`ex:mixed-shear`, `main-3.tex:1195-1197`): exact degree-side series
$h(D) = S g(S) = \alpha (1 + D)^{-1} + \beta (1 + D) + \gamma (1 + D)^3$. -/
theorem example6_degreeRecurrenceSeries (α β γ : K) :
    degreeRecurrenceSeries
        (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
          LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) =
      α • PowerSeries.rescale (-1 : K) (PowerSeries.invOneSubPow K 1).val +
        β • (1 + PowerSeries.X) +
        γ • (1 + PowerSeries.X) ^ 3 := by
  have hadd : ∀ u v : K[T;T⁻¹],
      degreeRecurrenceSeries (u + v) = degreeRecurrenceSeries u + degreeRecurrenceSeries v :=
    fun u v ↦ by simp [degreeRecurrenceSeries_def, mul_add, map_add]
  have hβ : degreeRecurrenceSeries (LaurentPolynomial.C β : K[T;T⁻¹]) =
      β • (1 + PowerSeries.X) := by
    rw [← mul_one (LaurentPolynomial.C β), ← LaurentPolynomial.T_zero,
      degreeRecurrenceSeries_C_mul_T_eq, zero_add, laurentToSeriesD_T_one]
  have hα : degreeRecurrenceSeries (LaurentPolynomial.C α * LaurentPolynomial.T (-2)) =
      α • PowerSeries.rescale (-1 : K) (PowerSeries.invOneSubPow K 1).val := by
    rw [degreeRecurrenceSeries_C_mul_T_eq, show (-2 : ℤ) + 1 = -1 by ring,
      laurentToSeriesD_T_neg_one]
  have hγ : degreeRecurrenceSeries (LaurentPolynomial.C γ * LaurentPolynomial.T 2) =
      γ • (1 + PowerSeries.X) ^ 3 := by
    rw [degreeRecurrenceSeries_C_mul_T_eq, show (2 : ℤ) + 1 = ((3 : ℕ) : ℤ) by norm_num,
      laurentToSeriesD_T_natCast 3]
  rw [hadd, hadd, hα, hβ, hγ]

/-- Example 6 (`ex:mixed-shear`, `main-3.tex:1198-1204`): tail profile polynomial
$P_g = \alpha$, asymptotic coefficients $h_k = \alpha (-1)^k$ for all $k \ge 4$, nonzero
recurrence terms $-\alpha (-1)^k n^{\underline{k}}$ for $4 \le k \le n$, and infinite lower
bandwidth. -/
theorem example6_degreeRecurrence_tail {α : K} (hα : α ≠ 0) (β γ : K) :
    tailPoly (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
        LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) =
        Polynomial.C α ∧
      (∀ k : ℕ, 4 ≤ k →
        degreeRecurrenceCoeff (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
            LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) k =
          α * (-1 : K) ^ k) ∧
      (∀ k n : ℕ, 4 ≤ k → k ≤ n →
        eigenPolyCoeff (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
            LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) (n - k)
          (Polynomial.X * eigenPoly (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
            LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) n) =
          -(α * (-1 : K) ^ k * (n.descFactorial k : K)) ∧
        eigenPolyCoeff (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
            LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) (n - k)
          (Polynomial.X * eigenPoly (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
            LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2) n) ≠ 0) ∧
      exactLowerBandwidth (eigenPoly (LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
        LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2)) = ⊤ := by
  let g : K[T;T⁻¹] := LaurentPolynomial.C α * LaurentPolynomial.T (-2) +
    LaurentPolynomial.C β + LaurentPolynomial.C γ * LaurentPolynomial.T 2
  have hcoeff : ∀ j : ℤ, g.coeff j =
      (if (-2 : ℤ) = j then α else 0) + (if (0 : ℤ) = j then β else 0) +
        (if (2 : ℤ) = j then γ else 0) := fun j ↦ by
    dsimp only [g]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_laurentC_mul_T, coeff_laurentC, coeff_laurentC_mul_T]
  have hsupp : g.coeff.support ⊆ Finset.Icc (-2 : ℤ) 2 := fun j hj ↦ by
    have hj_ne := Finsupp.mem_support_iff.mp hj
    rw [hcoeff] at hj_ne
    split_ifs at hj_ne <;> first | simp; omega | exact False.elim (hj_ne (by simp))
  have hgm2 : g.coeff (-2) = α := by rw [hcoeff]; simp
  have hp : g.coeff (-2) ≠ 0 := by rw [hgm2]; exact hα
  have htail : tailPoly g = Polynomial.C α := by
    rw [tailPoly_eq_sum_Icc hsupp, show min (2 : ℤ) (-2) = -2 by decide, Finset.Icc_self,
      Finset.sum_singleton, hgm2]
    simp [Algebra.smul_def, Polynomial.C_eq_algebraMap]
  obtain ⟨ht1, _, ht3, _, hbw, _⟩ := tail_recurrence_theorem hsupp hp (by decide : (-2 : ℤ) < -1)
  refine ⟨htail, fun k hk ↦ ?_, fun k n hk hkn ↦ ?_, hbw⟩
  · have hk3 : max ((2 : ℤ) + 1) 0 < (k : ℤ) := by omega
    rw [(ht1 k hk3).1, htail, Polynomial.eval_C, mul_comm]
  · have hk3 : max ((2 : ℤ) + 1) 0 < (k : ℤ) := by omega
    have hval := ht3 k hk3 n hkn
    rw [htail, Polynomial.eval_C, mul_comm ((-1 : K) ^ k) α] at hval
    refine ⟨hval, ?_⟩
    rw [hval]
    have hdf : (n.descFactorial k : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'
    exact neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero hα (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))) hdf)

end Example6

end Papers.arxiv_2608_09962
