module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2602_00967.DegreePreservingPMP
public import Papers.arxiv_2602_00967.InfinitelyDivisibleGenerators
public import Papers.arxiv_2602_00967.LevyKhintchineMoments

/-!
# Constant-Coefficient and Degree-Preserving Positivity-Preserving Semigroup Generators

This module completes the formalization of Section 6 (Theorems 6.6 and 6.7, lines 774–837) of
Philipp J. di Dio, *"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to
\mathbb{R}[x_1,\dots,x_n]$ and $K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`),
proved over `EuclideanSpace ℝ (Fin n)` and `MvPolynomial (Fin n) ℝ` under standard Lean axioms:

1. **Theorem 6.6 (, lines 774–796)**: characterization of
   constant-coefficient generators $A = \sum_{\alpha \neq 0} \frac{a_\alpha}{\alpha!}
   \partial^\alpha \in \mathfrak{d}_{c,+}$ (equivalently `IsPositivitySemigroupGenerator A`) in
   terms of a symmetric positive semidefinite matrix $\Sigma$, drift $b$, and moment Lévy measure
   $\nu$, proved via `existsUnique_levyTriplet_of_isInfinitelyDivisible`,
   `isInfinitelyDivisible_levyKhintchineSemigroup`, `InfinitelyDivisibleGenerators`, and
   `LevyKhintchineMoments`.
2. **Theorem 6.7 (, lines 806–833)**: characterization of
   degree-preserving generators $A = \sum_{\alpha \in \mathbb{N}_0^n} \frac{a_\alpha}{\alpha!}
   \partial^\alpha$ ($\deg a_\alpha \le \lvert \alpha \rvert$) of $\mathbb{R}^n$-positivity-
   preserving semigroups $(e^{tA})_{t \ge 0}$, keeping explicit the constant $a_0 \in \mathbb{R}$
   (`a 0 = MvPolynomial.C a₀`) alongside the pointwise Lévy triplet $(\Sigma(y), b(y), \nu_y)$
   obtained from `DegreePreservingPMP`.
3. **Non-vacuity and sharpness witnesses**:
   - The non-constant degree-preserving geometric Brownian motion generator
     $A_{\mathrm{GBM}} = \frac{1}{2} x_0^2 \partial_0^2 + x_0 \partial_0$ satisfies all hypotheses
     of Theorem 6.7 with $b(y) = y$, $\Sigma(y) = y^2 \ge 0$, $\nu_y = 0$, lies outside
     `constDiffLieAlgSet 1`, and generates an $\mathbb{R}$-positivity-preserving semigroup.
   - Constant-coefficient ($-\partial_0^2$) and variable-coefficient ($-(x_0^2 + 1)\partial_0^2$)
     negative-covariance operators violate positive semidefiniteness of $\Sigma$ and fail to
     generate positivity-preserving semigroups.
   - Zero-order scalar shifts $A \mapsto A + c \mathbf{1}$ ($c \in \mathbb{R}$, e.g. $c = -1$)
     preserve `IsPositivitySemigroupGenerator`, illustrating that $a_0 \in \mathbb{R}$ is
     unconstrained.

## Main declarations

* `Papers.arxiv_2602_00967.exists_eq_C_of_totalDegree_zero`,
  `Papers.arxiv_2602_00967.exists_eq_C_of_totalDegree_le_zero`.
* `Papers.arxiv_2602_00967.constDiffOp_div_multiFactorial_mem_constPosGeneratorSet_iff`,
  `Papers.arxiv_2602_00967.mem_constPosGeneratorSet_iff_levyMoments`,
  `Papers.arxiv_2602_00967.mem_constPosGeneratorSet_iff_levyMoments_sigmaFinite`,
  `Papers.arxiv_2602_00967.isPositivitySemigroupGenerator_constDiffOp_iff_levyMoments`,
  `Papers.arxiv_2602_00967.mem_constPosGeneratorSet_iff_levyMoments_of_zero`,
  `Papers.arxiv_2602_00967.mem_constPosGeneratorSet_iff_levyMoments_of_mem`.
* `Papers.arxiv_2602_00967.frozenZeroStripDiffOp_div_multiFactorial_eq`,
  `Papers.arxiv_2602_00967.forall_isPositivityPreserver_degreePreserving_iff_levyMoments`,
  `Papers.arxiv_2602_00967.isPositivitySemigroupGenerator_degreePreserving_iff_levyMoments`,
  `Papers.arxiv_2602_00967.isPositivitySemigroupGenerator_degreePreserving_iff_forall_exists`,
  `Papers.arxiv_2602_00967.forall_isPositivityPreserver_degreePreserving_iff_forall_exists`,
  `Papers.arxiv_2602_00967.isPositivitySemigroupGenerator_degreePreserving_iff_exists_functions`,
  `Papers.arxiv_2602_00967.isPositivitySemigroupGenerator_iff_of_mapsTo_restrictTotalDegree`.
* `Papers.arxiv_2602_00967.gbmCoeff`, `Papers.arxiv_2602_00967.gbmOp`,
  `Papers.arxiv_2602_00967.isPositivitySemigroupGenerator_gbmOp`,
  `Papers.arxiv_2602_00967.gbmOp_not_mem_constDiffLieAlgSet`,
  `Papers.arxiv_2602_00967.negLaplacianOp`,
  `Papers.arxiv_2602_00967.negLaplacianOp_not_mem_constPosGeneratorSet`,
  `Papers.arxiv_2602_00967.negVarOp`,
  `Papers.arxiv_2602_00967.not_isPositivitySemigroupGenerator_negVarOp`,
  `Papers.arxiv_2602_00967.isPositivitySemigroupGenerator_shift_const_iff`,
  `Papers.arxiv_2602_00967.polyExpSemigroup_smul_one`,
  `Papers.arxiv_2602_00967.isPositivitySemigroupGenerator_negOneOp`,
  `Papers.arxiv_2602_00967.isPositivitySemigroupGenerator_gbmShiftNegOne`,
  `Papers.arxiv_2602_00967.exists_nondegenerate_constPosGeneratorSet`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`),
Section 6 (, lines 774–837):

* Theorem 6.6 (, lines 774–796):
  `mem_constPosGeneratorSet_iff_levyMoments` and its variants.
* Theorem 6.7 (, lines 806–833):
  `forall_isPositivityPreserver_degreePreserving_iff_levyMoments` and its variants.

## Formalization notes

In Theorem 6.6(ii) (line 781 of `arXiv:2602.00967v1`), the target space of the symmetric matrix
$\Sigma = (\sigma_{i,j})_{i,j=1}^n$ is printed as $\mathbb{R}^n$ instead of $\mathbb{R}^{n \times
n}$; the index range $i,j = 1,\dots,n$ and positive semidefiniteness $\Sigma \succeq 0$ confirm
that $\Sigma$ is an $n \times n$ real symmetric matrix (`Matrix (Fin n) (Fin n) ℝ`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open MvPolynomial ProbabilityTheory Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. Constant extraction for degree-zero polynomials and Theorem 6.6 -/

section Theorem66

/-- Any multivariate polynomial of total degree `0` equals `MvPolynomial.C a₀` for some
`a₀ : ℝ`. -/
theorem exists_eq_C_of_totalDegree_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree = 0) : ∃ a₀ : ℝ, p = MvPolynomial.C a₀ :=
  ⟨p.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp⟩

/-- Any multivariate polynomial of total degree at most `0` equals `MvPolynomial.C a₀` for some
`a₀ : ℝ`. -/
theorem exists_eq_C_of_totalDegree_le_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ 0) : ∃ a₀ : ℝ, p = MvPolynomial.C a₀ :=
  exists_eq_C_of_totalDegree_zero (Nat.eq_zero_of_le_zero hp)

/-- Core Lévy-measure form of **Theorem 6.6**: for any sequence
`a : (Fin n →₀ ℕ) → ℝ`, the zero-stripped constant-coefficient operator
$\sum_{\alpha \neq 0} \frac{a_\alpha}{\alpha!} \partial^\alpha$ belongs to $\mathfrak{d}_{c,+}$
if and only if there exist a positive semidefinite matrix $Q$, a drift vector $b$, and a
moment Lévy measure $\nu$ satisfying the three moment equations. -/
theorem constDiffOp_div_multiFactorial_mem_constPosGeneratorSet_iff {n : ℕ}
    (a : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp (fun α ↦ if α = 0 then 0 else a α / (multiFactorial α : ℝ)) ∈
        constPosGeneratorSet n ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
        (ν : Measure (EuclideanSpace ℝ (Fin n))),
        Q.PosSemidef ∧ IsMomentLevyMeasure ν ∧
        (∀ i : Fin n, a (Finsupp.single i 1) =
          b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
        (∀ i j : Fin n, a (Finsupp.single i 1 + Finsupp.single j 1) =
          Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
        (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
          a α = ∫ x, euclidMonomialEval α x ∂ν) := by
  let d : (Fin n →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 0 else a α / (multiFactorial α : ℝ)
  have hd0 : d 0 = 0 := by simp [d]
  have hA_lie : constDiffOp d ∈ constDiffLieAlgSet n :=
    mem_constDiffLieAlgSet_iff.mpr ⟨d, hd0, rfl⟩
  let hA_gen : constDiffOp d ∈ polyExpGenSet n := constDiffLieAlgSet_subset_polyExpGenSet hA_lie
  change constDiffOp d ∈ constPosGeneratorSet n ↔ _
  rw [mem_constPosGeneratorSet_iff_hasInfDivRepresentingMeasure_exp hA_lie hA_gen]
  constructor
  · intro hinf
    rw [hasInfDivRepresentingMeasure_iff] at hinf
    rcases hinf with ⟨μ, hμ_inf, hμ_rep⟩
    obtain ⟨τ, hτ_eq, -⟩ := existsUnique_levyTriplet_of_isInfinitelyDivisible hμ_inf
    rw [polyExp_constDiffOp_of_zero hd0 hA_gen,
      isConstDiffRepresentingMeasure_constDiffOp_iff, hτ_eq] at hμ_rep
    obtain ⟨hν_mom, hd_eq⟩ := eq_levyGeneratorOpSeq_of_representing_levyKhintchineSemigroup
      τ hd0 hμ_rep
    refine ⟨τ.cov, cutoffDriftOfLevyTriplet τ, τ.levyMeasure, τ.cov_posSemidef, hν_mom, ?_⟩
    refine (div_multiFactorial_eq_levyGeneratorOpSeq_iff a (cutoffDriftOfLevyTriplet τ)
      τ.cov_posSemidef.isHermitian.isSymm τ.levyMeasure).mp fun α hα ↦ ?_
    have hda : d α = a α / (multiFactorial α : ℝ) := ite_eq_right_iff.mpr fun h ↦ (hα h).elim
    rw [← hda, hd_eq]
  · rintro ⟨Q, b, ν, hQ, hν_mom, h1, h2, h3⟩
    have hdiv := (div_multiFactorial_eq_levyGeneratorOpSeq_iff a b
      hQ.isHermitian.isSymm ν).mpr ⟨h1, h2, h3⟩
    have hd_eq : d = levyGeneratorOpSeq b Q ν := by
      ext α
      by_cases hα : α = 0
      · subst hα; rw [hd0, levyGeneratorOpSeq_zero_index]
      · simp only [d, ite_eq_right_iff.mpr fun h ↦ (hα h).elim]; exact hdiv α hα
    let τ : LevyTriplet n := levyTripletOfCutoff b Q hQ ν hν_mom.isLevyMeasure
    have hinf_lk : IsInfinitelyDivisible (levyKhintchineSemigroup τ 1) :=
      isInfinitelyDivisible_levyKhintchineSemigroup τ 1
    have hrep_lk := isConstDiffRepresentingMeasure_levyKhintchineSemigroup_of_cutoff b hQ hν_mom
    rw [polyExp_constDiffOp_of_zero (levyGeneratorOpSeq_zero_index b Q ν), ← hd_eq,
      ← polyExp_constDiffOp_of_zero hd0 hA_gen] at hrep_lk
    exact hasInfDivRepresentingMeasure_iff.mpr ⟨levyKhintchineSemigroup τ 1, hinf_lk, hrep_lk⟩

/-- **Theorem 6.6 (, lines 774–796)** of `arXiv:2602.00967v1`:
characterization of $A = \sum_{\alpha \in \mathbb{N}_0^n \setminus \{0\}}
\frac{a_\alpha}{\alpha!} \partial^\alpha \in \mathfrak{d}_{c,+}$ via a symmetric positive
semidefinite matrix $Q \in \mathbb{R}^{n \times n}$, drift $b \in \mathbb{R}^n$, and Borel
measure $\nu$ on $\mathbb{R}^n$ with $\nu(\{0\}) = 0$ and finite absolute moments of order
$\lvert \alpha \rvert \ge 2$. -/
theorem mem_constPosGeneratorSet_iff_levyMoments {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp (fun α ↦ if α = 0 then 0 else a α / (multiFactorial α : ℝ)) ∈
        constPosGeneratorSet n ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
        (ν : Measure (EuclideanSpace ℝ (Fin n))),
        Q.IsSymm ∧ Q.PosSemidef ∧ ν {0} = 0 ∧
        (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
          Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
        (∀ i : Fin n, a (Finsupp.single i 1) =
          b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
        (∀ i j : Fin n, a (Finsupp.single i 1 + Finsupp.single j 1) =
          Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
        (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
          a α = ∫ x, euclidMonomialEval α x ∂ν) := by
  rw [constDiffOp_div_multiFactorial_mem_constPosGeneratorSet_iff]
  constructor
  · rintro ⟨Q, b, ν, hQ, hν, h1, h2, h3⟩
    exact ⟨Q, b, ν, hQ.isHermitian.isSymm, hQ, hν.measure_singleton_zero,
      fun α hα ↦ hν.integrable_abs hα, h1, h2, h3⟩
  · rintro ⟨Q, b, ν, _, hQ, hν0, hν_int, h1, h2, h3⟩
    exact ⟨Q, b, ν, hQ, isMomentLevyMeasure_mk hν0 hν_int, h1, h2, h3⟩

/-- `SigmaFinite ν` variant of Theorem 6.6: any measure satisfying $\nu(\{0\}) = 0$ and finite
second moments is automatically a $\sigma$-finite Lévy measure
(`IsMomentLevyMeasure.sigmaFinite`). -/
theorem mem_constPosGeneratorSet_iff_levyMoments_sigmaFinite {n : ℕ} (a : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp (fun α ↦ if α = 0 then 0 else a α / (multiFactorial α : ℝ)) ∈
        constPosGeneratorSet n ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
        (ν : Measure (EuclideanSpace ℝ (Fin n))),
        Q.IsSymm ∧ Q.PosSemidef ∧ SigmaFinite ν ∧ ν {0} = 0 ∧
        (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
          Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
        (∀ i : Fin n, a (Finsupp.single i 1) =
          b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
        (∀ i j : Fin n, a (Finsupp.single i 1 + Finsupp.single j 1) =
          Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
        (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
          a α = ∫ x, euclidMonomialEval α x ∂ν) := by
  rw [constDiffOp_div_multiFactorial_mem_constPosGeneratorSet_iff]
  constructor
  · rintro ⟨Q, b, ν, hQ, hν, h1, h2, h3⟩
    exact ⟨Q, b, ν, hQ.isHermitian.isSymm, hQ, hν.sigmaFinite, hν.measure_singleton_zero,
      fun α hα ↦ hν.integrable_abs hα, h1, h2, h3⟩
  · rintro ⟨Q, b, ν, _, hQ, _, hν0, hν_int, h1, h2, h3⟩
    exact ⟨Q, b, ν, hQ, isMomentLevyMeasure_mk hν0 hν_int, h1, h2, h3⟩

/-- Equivalent `IsPositivitySemigroupGenerator` form of Theorem 6.6. -/
theorem isPositivitySemigroupGenerator_constDiffOp_iff_levyMoments {n : ℕ}
    (a : (Fin n →₀ ℕ) → ℝ) :
    IsPositivitySemigroupGenerator
        (constDiffOp (fun α ↦ if α = 0 then 0 else a α / (multiFactorial α : ℝ))) ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
        (ν : Measure (EuclideanSpace ℝ (Fin n))),
        Q.IsSymm ∧ Q.PosSemidef ∧ ν {0} = 0 ∧
        (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
          Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
        (∀ i : Fin n, a (Finsupp.single i 1) =
          b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
        (∀ i j : Fin n, a (Finsupp.single i 1 + Finsupp.single j 1) =
          Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
        (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
          a α = ∫ x, euclidMonomialEval α x ∂ν) := by
  have hlie : constDiffOp (fun α ↦ if α = 0 then 0 else a α / (multiFactorial α : ℝ)) ∈
      constDiffLieAlgSet n :=
    mem_constDiffLieAlgSet_iff.mpr ⟨_, by simp, rfl⟩
  rw [← mem_constPosGeneratorSet_iff_levyMoments,
    mem_constPosGeneratorSet_iff_isPositivitySemigroupGenerator]
  exact ⟨fun h ↦ ⟨hlie, h⟩, fun h ↦ h.2⟩

/-- Theorem 6.6 stated directly on `constDiffOp (fun α ↦ a α / (multiFactorial α : ℝ))` when
`a 0 = 0`. -/
theorem mem_constPosGeneratorSet_iff_levyMoments_of_zero {n : ℕ} {a : (Fin n →₀ ℕ) → ℝ}
    (ha0 : a 0 = 0) :
    constDiffOp (fun α ↦ a α / (multiFactorial α : ℝ)) ∈ constPosGeneratorSet n ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
        (ν : Measure (EuclideanSpace ℝ (Fin n))),
        Q.IsSymm ∧ Q.PosSemidef ∧ ν {0} = 0 ∧
        (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
          Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
        (∀ i : Fin n, a (Finsupp.single i 1) =
          b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
        (∀ i j : Fin n, a (Finsupp.single i 1 + Finsupp.single j 1) =
          Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
        (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
          a α = ∫ x, euclidMonomialEval α x ∂ν) := by
  have hseq : (fun α ↦ if α = 0 then 0 else a α / (multiFactorial α : ℝ)) =
      fun α ↦ a α / (multiFactorial α : ℝ) := by
    ext α
    by_cases hα : α = 0
    · subst hα; simp [ha0]
    · simp [hα]
  rw [← hseq]
  exact mem_constPosGeneratorSet_iff_levyMoments a

/-- Coordinate-free form of Theorem 6.6 for any operator `A ∈ constDiffLieAlgSet n`, using the
factorial-normalized constant-coefficient sequence extracted from `canonicalCoeff A`. -/
theorem mem_constPosGeneratorSet_iff_levyMoments_of_mem {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ constDiffLieAlgSet n) :
    A ∈ constPosGeneratorSet n ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
        (ν : Measure (EuclideanSpace ℝ (Fin n))),
        Q.IsSymm ∧ Q.PosSemidef ∧ ν {0} = 0 ∧
        (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
          Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
        (∀ i : Fin n,
          (multiFactorial (Finsupp.single i 1) : ℝ) *
              MvPolynomial.eval 0 (canonicalCoeff A (Finsupp.single i 1)) =
            b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
        (∀ i j : Fin n,
          (multiFactorial (Finsupp.single i 1 + Finsupp.single j 1) : ℝ) *
              MvPolynomial.eval 0 (canonicalCoeff A (Finsupp.single i 1 + Finsupp.single j 1)) =
            Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
        (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
          (multiFactorial α : ℝ) * MvPolynomial.eval 0 (canonicalCoeff A α) =
            ∫ x, euclidMonomialEval α x ∂ν) := by
  rw [mem_constDiffLieAlgSet_iff] at hA
  rcases hA with ⟨d, hd0, rfl⟩
  let a : (Fin n →₀ ℕ) → ℝ := fun α ↦ (multiFactorial α : ℝ) * d α
  have ha0 : a 0 = 0 := by simp [a, hd0]
  have hd_eq : d = fun α ↦ a α / (multiFactorial α : ℝ) := by
    ext α
    have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    simp [a, mul_div_cancel_left₀ _ hfac]
  have hcan : ∀ α : Fin n →₀ ℕ,
      (multiFactorial α : ℝ) * MvPolynomial.eval 0 (canonicalCoeff (constDiffOp d) α) = a α :=
    fun α ↦ by simp [a, canonicalCoeff_constDiffOp]
  simp_rw [hcan]
  rw [hd_eq]
  exact mem_constPosGeneratorSet_iff_levyMoments_of_zero ha0

end Theorem66

/-! ### 2. Theorem 6.7: Degree-preserving generators with polynomial coefficients -/

section Theorem67

private lemma eval_inv_multiFactorial_smul {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    MvPolynomial.eval y (((multiFactorial α : ℝ)⁻¹) • a α) =
      MvPolynomial.eval y (a α) / (multiFactorial α : ℝ) := by
  rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C, inv_mul_eq_div]

/-- At any freeze point $y \in \mathbb{R}^n$, the zero-stripped frozen operator of
$\sum_\alpha \frac{a_\alpha}{\alpha!} \partial^\alpha$ coincides with `constDiffOp` of
$\alpha \mapsto \mathbf{1}_{\alpha \neq 0}\, a_\alpha(y) / \alpha!$. -/
theorem frozenZeroStripDiffOp_div_multiFactorial_eq {n : ℕ}
    (a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    frozenZeroStripDiffOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) y =
      constDiffOp
        (fun α ↦ if α = 0 then 0 else MvPolynomial.eval y (a α) / (multiFactorial α : ℝ)) := by
  rw [frozenZeroStripDiffOp_eq_diffSeriesOp_C, constDiffOp_def]
  congr 1
  ext α
  by_cases hα : α = 0
  · subst hα; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hα h).elim, ite_eq_right_iff.mpr fun h ↦ (hα h).elim,
      eval_inv_multiFactorial_smul]

/-- **Theorem 6.7 (, lines 806–833)** of `arXiv:2602.00967v1`:
for a degree-preserving operator $A = \sum_{\alpha \in \mathbb{N}_0^n} \frac{a_\alpha}{\alpha!}
\partial^\alpha$ with $\deg a_\alpha \le \lvert \alpha \rvert$, $e^{tA}$ is an
$\mathbb{R}^n$-positivity preserver for all $t \ge 0$ if and only if $a_0$ is a real constant
`MvPolynomial.C a₀` and for every $y \in \mathbb{R}^n$ there exist a symmetric positive
semidefinite matrix $Q(y)$, a drift vector $b(y)$, and a $\sigma$-finite Borel measure $\nu_y$
satisfying $\nu_y(\{0\}) = 0$, finite absolute moments of order $\lvert \alpha \rvert \ge 2$,
and the three pointwise Lévy–Khintchine moment equations. -/
theorem forall_isPositivityPreserver_degreePreserving_iff_levyMoments {n : ℕ}
    {a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ (α.sum fun _ m ↦ m))
    (hA : diffSeriesOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) ∈ polyExpGenSet n :=
      mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
        ((mapsTo_restrictTotalDegree_diffSeriesOp_iff _).mpr fun α ↦
          (MvPolynomial.totalDegree_smul_le _ _).trans (ha α))) :
    (∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (polyExpSemigroup
      (diffSeriesOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α)) hA t)) ↔
      (∃ a₀ : ℝ, a 0 = MvPolynomial.C a₀) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin n))),
            Q.IsSymm ∧ Q.PosSemidef ∧ SigmaFinite ν ∧ ν {0} = 0 ∧
            (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
              Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
            (∀ i : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1)) =
              b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
            (∀ i j : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1 + Finsupp.single j 1)) =
              Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
            (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
              MvPolynomial.eval y (a α) = ∫ x, euclidMonomialEval α x ∂ν) := by
  have hconst_a0 : ∃ a₀ : ℝ, a 0 = MvPolynomial.C a₀ :=
    exists_eq_C_of_totalDegree_le_zero (by simpa using ha 0)
  rw [forall_isPositivityPreserver_polyExpSemigroup_div_multiFactorial_iff_forall_frozen ha]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      (∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (polyExpSemigroup
        (frozenZeroStripDiffOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) y)
        (frozenZeroStripDiffOp_mem_polyExpGenSet _ y) t)) ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
        (ν : Measure (EuclideanSpace ℝ (Fin n))),
        Q.IsSymm ∧ Q.PosSemidef ∧ SigmaFinite ν ∧ ν {0} = 0 ∧
        (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
          Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
        (∀ i : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1)) =
          b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
        (∀ i j : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1 + Finsupp.single j 1)) =
          Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
        (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
          MvPolynomial.eval y (a α) = ∫ x, euclidMonomialEval α x ∂ν) := by
    intro y
    have hfrozen := frozenZeroStripDiffOp_div_multiFactorial_eq a y
    have hlie : constDiffOp (fun α ↦
        if α = 0 then 0 else MvPolynomial.eval y (a α) / (multiFactorial α : ℝ)) ∈
        constDiffLieAlgSet n :=
      mem_constDiffLieAlgSet_iff.mpr ⟨_, by simp, rfl⟩
    rw [← mem_constPosGeneratorSet_iff_levyMoments_sigmaFinite
        (fun α ↦ MvPolynomial.eval y (a α)),
      mem_constPosGeneratorSet_iff_isPositivitySemigroupGenerator,
      and_iff_right hlie, ← hfrozen,
      isPositivitySemigroupGenerator_iff_of_mem (frozenZeroStripDiffOp_mem_polyExpGenSet _ y)]
  simp_rw [hpt]
  exact ⟨fun hy ↦ ⟨hconst_a0, hy⟩, fun h ↦ h.2⟩

/-- `IsPositivitySemigroupGenerator` form of Theorem 6.7. -/
theorem isPositivitySemigroupGenerator_degreePreserving_iff_levyMoments {n : ℕ}
    {a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ (α.sum fun _ m ↦ m)) :
    IsPositivitySemigroupGenerator
        (diffSeriesOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α)) ↔
      (∃ a₀ : ℝ, a 0 = MvPolynomial.C a₀) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin n))),
            Q.IsSymm ∧ Q.PosSemidef ∧ SigmaFinite ν ∧ ν {0} = 0 ∧
            (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
              Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
            (∀ i : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1)) =
              b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
            (∀ i j : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1 + Finsupp.single j 1)) =
              Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
            (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
              MvPolynomial.eval y (a α) = ∫ x, euclidMonomialEval α x ∂ν) := by
  have hA : diffSeriesOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) ∈ polyExpGenSet n :=
    mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
      ((mapsTo_restrictTotalDegree_diffSeriesOp_iff _).mpr fun α ↦
        (MvPolynomial.totalDegree_smul_le _ _).trans (ha α))
  rw [isPositivitySemigroupGenerator_iff_of_mem hA]
  exact forall_isPositivityPreserver_degreePreserving_iff_levyMoments ha hA

/-- Line-818 verbatim quantifier order for Theorem 6.7(ii), including `a₀ : ℝ` inside the `∀ y`
existential alongside `a 0 = MvPolynomial.C a₀`. -/
theorem isPositivitySemigroupGenerator_degreePreserving_iff_forall_exists {n : ℕ}
    {a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ (α.sum fun _ m ↦ m)) :
    IsPositivitySemigroupGenerator
        (diffSeriesOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α)) ↔
      ∀ y : EuclideanSpace ℝ (Fin n),
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (a₀ : ℝ)
          (ν : Measure (EuclideanSpace ℝ (Fin n))),
          a 0 = MvPolynomial.C a₀ ∧ Q.IsSymm ∧ Q.PosSemidef ∧ SigmaFinite ν ∧ ν {0} = 0 ∧
          (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
            Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
          (∀ i : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1)) =
            b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
          (∀ i j : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1 + Finsupp.single j 1)) =
            Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
          (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
            MvPolynomial.eval y (a α) = ∫ x, euclidMonomialEval α x ∂ν) := by
  rw [isPositivitySemigroupGenerator_degreePreserving_iff_levyMoments ha]
  constructor
  · rintro ⟨⟨a₀, ha₀⟩, hy⟩ y
    obtain ⟨Q, b, ν, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hy y
    exact ⟨Q, b, a₀, ν, ha₀, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro hy
    refine ⟨exists_eq_C_of_totalDegree_le_zero (by simpa using ha 0), fun y ↦ ?_⟩
    obtain ⟨Q, b, _, ν, _, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hy y
    exact ⟨Q, b, ν, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Direct semigroup-preserver equivalence for Theorem 6.7 (,
lines 806–833) in the verbatim line-818 quantifier order. -/
theorem forall_isPositivityPreserver_degreePreserving_iff_forall_exists {n : ℕ}
    {a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ (α.sum fun _ m ↦ m))
    (hA : diffSeriesOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) ∈ polyExpGenSet n :=
      mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
        ((mapsTo_restrictTotalDegree_diffSeriesOp_iff _).mpr fun α ↦
          (MvPolynomial.totalDegree_smul_le _ _).trans (ha α))) :
    (∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (polyExpSemigroup
      (diffSeriesOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α)) hA t)) ↔
      ∀ y : EuclideanSpace ℝ (Fin n),
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (a₀ : ℝ)
          (ν : Measure (EuclideanSpace ℝ (Fin n))),
          a 0 = MvPolynomial.C a₀ ∧ Q.IsSymm ∧ Q.PosSemidef ∧ SigmaFinite ν ∧ ν {0} = 0 ∧
          (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
            Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
          (∀ i : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1)) =
            b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
          (∀ i j : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1 + Finsupp.single j 1)) =
            Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
          (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
            MvPolynomial.eval y (a α) = ∫ x, euclidMonomialEval α x ∂ν) := by
  rw [← isPositivitySemigroupGenerator_iff_of_mem hA]
  exact isPositivitySemigroupGenerator_degreePreserving_iff_forall_exists ha

/-- Function-valued `(a₀, Q, b, ν)` form of Theorem 6.7, matching $\Sigma(y)$, $b(y)$,
$a_0 \in \mathbb{R}$, $\nu_y$ in line 818. -/
theorem isPositivitySemigroupGenerator_degreePreserving_iff_exists_functions {n : ℕ}
    {a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ (α.sum fun _ m ↦ m)) :
    IsPositivitySemigroupGenerator
        (diffSeriesOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α)) ↔
      ∃ (a₀ : ℝ) (Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (ν : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))),
        a 0 = MvPolynomial.C a₀ ∧ ∀ y : EuclideanSpace ℝ (Fin n),
          (Q y).IsSymm ∧ (Q y).PosSemidef ∧ SigmaFinite (ν y) ∧ (ν y) {0} = 0 ∧
          (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
            Integrable (fun x ↦ |euclidMonomialEval α x|) (ν y)) ∧
          (∀ i : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1)) =
            b y i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂(ν y)) ∧
          (∀ i j : Fin n, MvPolynomial.eval y (a (Finsupp.single i 1 + Finsupp.single j 1)) =
            Q y i j +
              ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂(ν y)) ∧
          (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
            MvPolynomial.eval y (a α) = ∫ x, euclidMonomialEval α x ∂(ν y)) := by
  rw [isPositivitySemigroupGenerator_degreePreserving_iff_levyMoments ha]
  constructor
  · rintro ⟨⟨a₀, ha₀⟩, hy⟩
    choose Q b ν hprop using hy
    exact ⟨a₀, Q, b, ν, ha₀, hprop⟩
  · rintro ⟨a₀, Q, b, ν, ha₀, hy⟩
    exact ⟨⟨a₀, ha₀⟩, fun y ↦ ⟨Q y, b y, ν y, hy y⟩⟩

/-- Operator-level form of Theorem 6.7 for any degree-preserving linear endomorphism `A` of
`MvPolynomial (Fin n) ℝ`. -/
theorem isPositivitySemigroupGenerator_iff_of_mapsTo_restrictTotalDegree {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d) :
    IsPositivitySemigroupGenerator A ↔
      (∃ a₀ : ℝ, canonicalCoeff A 0 = MvPolynomial.C a₀) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin n))),
            Q.IsSymm ∧ Q.PosSemidef ∧ SigmaFinite ν ∧ ν {0} = 0 ∧
            (∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
              Integrable (fun x ↦ |euclidMonomialEval α x|) ν) ∧
            (∀ i : Fin n,
              (multiFactorial (Finsupp.single i 1) : ℝ) *
                  MvPolynomial.eval y (canonicalCoeff A (Finsupp.single i 1)) =
                b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
            (∀ i j : Fin n,
              (multiFactorial (Finsupp.single i 1 + Finsupp.single j 1) : ℝ) *
                  MvPolynomial.eval y
                    (canonicalCoeff A (Finsupp.single i 1 + Finsupp.single j 1)) =
                Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
            (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) →
              (multiFactorial α : ℝ) * MvPolynomial.eval y (canonicalCoeff A α) =
                ∫ x, euclidMonomialEval α x ∂ν) := by
  let a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ :=
    fun α ↦ (multiFactorial α : ℝ) • canonicalCoeff A α
  have ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ (α.sum fun _ m ↦ m) := fun α ↦
    (MvPolynomial.totalDegree_smul_le _ _).trans
      ((mapsTo_restrictTotalDegree_iff_canonicalCoeff A).mp hdeg α)
  have hA_eq : A = diffSeriesOp (fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) := by
    conv_lhs => rw [← diffSeriesOp_canonicalCoeff A]
    congr 1; ext α
    have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    simp [a, smul_smul, inv_mul_cancel₀ hfac]
  have ha_eval : ∀ y α, MvPolynomial.eval y (a α) =
      (multiFactorial α : ℝ) * MvPolynomial.eval y (canonicalCoeff A α) := fun y α ↦ by
    simp only [a, ← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C]
  have ha0 : (∃ a₀ : ℝ, a 0 = MvPolynomial.C a₀) ↔
      (∃ a₀ : ℝ, canonicalCoeff A 0 = MvPolynomial.C a₀) := by simp [a]
  conv_lhs => rw [hA_eq]
  rw [isPositivitySemigroupGenerator_degreePreserving_iff_levyMoments ha, ha0]
  simp_rw [ha_eval]

end Theorem67

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma finOne_eq_single (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) :=
  Finsupp.ext fun i ↦ by rw [Fin.eq_zero i, Finsupp.single_eq_same]

private lemma finOne_sum_eq (α : Fin 1 →₀ ℕ) : (α.sum fun _ m ↦ m) = α 0 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]

/-- Coefficient sequence $(a_\alpha)$ for the 1D geometric Brownian motion generator
$A_{\mathrm{GBM}} = \frac{1}{2} x_0^2 \partial_0^2 + x_0 \partial_0$:
$a_0 = 0$, $a_{e_0} = x_0$, $a_{2 e_0} = x_0^2$, and $a_\alpha = 0$ for
$\lvert \alpha \rvert \ge 3$. -/
def gbmCoeff (α : Fin 1 →₀ ℕ) : MvPolynomial (Fin 1) ℝ :=
  if α 0 = 1 then MvPolynomial.X 0
  else if α 0 = 2 then MvPolynomial.X 0 ^ 2
  else 0

theorem gbmCoeff_def : gbmCoeff = fun α : Fin 1 →₀ ℕ ↦
    if α 0 = 1 then MvPolynomial.X 0
    else if α 0 = 2 then MvPolynomial.X 0 ^ 2
    else 0 := by rfl

@[simp]
theorem gbmCoeff_zero : gbmCoeff 0 = 0 := by simp [gbmCoeff_def]

@[simp]
theorem gbmCoeff_single_one : gbmCoeff (Finsupp.single 0 1) = MvPolynomial.X 0 := by
  simp [gbmCoeff_def]

@[simp]
theorem gbmCoeff_single_two : gbmCoeff (Finsupp.single 0 2) = MvPolynomial.X 0 ^ 2 := by
  simp [gbmCoeff_def]

theorem gbmCoeff_of_three_le {α : Fin 1 →₀ ℕ} (hα : 3 ≤ α 0) : gbmCoeff α = 0 := by
  rw [gbmCoeff_def]; dsimp only; split_ifs <;> first | rfl | omega

/-- `gbmCoeff` satisfies the degree-preservation bound $\deg a_\alpha \le \lvert \alpha \rvert$.
-/
theorem totalDegree_gbmCoeff_le (α : Fin 1 →₀ ℕ) :
    (gbmCoeff α).totalDegree ≤ (α.sum fun _ m ↦ m) := by
  rw [finOne_sum_eq, gbmCoeff_def]; dsimp only
  split_ifs with h1 h2
  · rw [h1, MvPolynomial.totalDegree_X]
  · rw [h2, MvPolynomial.totalDegree_X_pow]
  · simp

/-- The 1D geometric Brownian motion generator
$A_{\mathrm{GBM}} = \frac{1}{2} x_0^2 \partial_0^2 + x_0 \partial_0$ on
`MvPolynomial (Fin 1) ℝ`. -/
def gbmOp : Module.End ℝ (MvPolynomial (Fin 1) ℝ) :=
  diffSeriesOp fun α ↦ ((multiFactorial α : ℝ)⁻¹) • gbmCoeff α

theorem gbmOp_def :
    gbmOp = diffSeriesOp fun α ↦ ((multiFactorial α : ℝ)⁻¹) • gbmCoeff α := by rfl

/-- Explicit differential-operator formula
$A_{\mathrm{GBM}} f = \frac{1}{2} x_0^2 \partial_0^2 f + x_0 \partial_0 f$. -/
theorem gbmOp_apply (f : MvPolynomial (Fin 1) ℝ) :
    gbmOp f = (1 / 2 : ℝ) •
        (MvPolynomial.X 0 ^ 2 * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f)) +
      MvPolynomial.X 0 * MvPolynomial.pderiv 0 f := by
  have hseq : (fun α : Fin 1 →₀ ℕ ↦ ((multiFactorial α : ℝ)⁻¹) • gbmCoeff α) =
      Pi.single (Finsupp.single 0 2) ((1 / 2 : ℝ) • MvPolynomial.X 0 ^ 2) +
        Pi.single (Finsupp.single 0 1) (MvPolynomial.X 0) := by
    ext α : 1
    rw [Pi.add_apply]
    have hα_eq : α = Finsupp.single 0 (α 0) := finOne_eq_single α
    by_cases h1 : α 0 = 1
    · have ha1 : α = Finsupp.single 0 1 := hα_eq.trans (by rw [h1])
      have hne : α ≠ Finsupp.single 0 2 := fun hc ↦ by
        have := DFunLike.congr_fun hc 0; simp [h1] at this
      rw [ha1, gbmCoeff_single_one, multiFactorial_single, Nat.factorial_one, Nat.cast_one,
        inv_one, one_smul, Pi.single_eq_of_ne (ha1 ▸ hne), Pi.single_eq_same, zero_add]
    · by_cases h2 : α 0 = 2
      · have ha2 : α = Finsupp.single 0 2 := hα_eq.trans (by rw [h2])
        have hne : α ≠ Finsupp.single 0 1 := fun hc ↦ by
          have := DFunLike.congr_fun hc 0; simp [h2] at this
        rw [ha2, gbmCoeff_single_two, multiFactorial_single, Nat.factorial_two, Nat.cast_ofNat,
          one_div, Pi.single_eq_same, Pi.single_eq_of_ne (ha2 ▸ hne), add_zero]
      · have hne1 : α ≠ Finsupp.single 0 1 := fun hc ↦ h1 (by simpa using DFunLike.congr_fun hc 0)
        have hne2 : α ≠ Finsupp.single 0 2 := fun hc ↦ h2 (by simpa using DFunLike.congr_fun hc 0)
        have h0 : gbmCoeff α = 0 := by rw [gbmCoeff_def]; simp [h1, h2]
        rw [h0, smul_zero, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, add_zero]
  rw [gbmOp_def, hseq, diffSeriesOp_add, LinearMap.add_apply, diffSeriesOp_single_apply,
    diffSeriesOp_single_apply, MvPolynomial.multiPDeriv_single_one,
    show Finsupp.single (0 : Fin 1) 2 = Finsupp.single 0 1 + Finsupp.single 0 1 by
      rw [← Finsupp.single_add],
    MvPolynomial.multiPDeriv_add, MvPolynomial.multiPDeriv_single_one,
    MvPolynomial.multiPDeriv_single_one, smul_mul_assoc]

/-- `gbmOp` is genuinely non-constant-coefficient (outside `constDiffLieAlgSet 1`). -/
theorem gbmOp_not_mem_constDiffLieAlgSet : gbmOp ∉ constDiffLieAlgSet 1 := by
  intro hmem
  rw [mem_constDiffLieAlgSet_iff] at hmem
  rcases hmem with ⟨d, hd0, hd⟩
  have hX : gbmOp (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    rw [gbmOp_apply, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_one, mul_zero, smul_zero,
      zero_add, mul_one]
  have hdX : constDiffOp d (MvPolynomial.X 0) =
      MvPolynomial.C (d (Finsupp.single 0 1)) := by
    rw [constDiffOp_def, show (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) =
        MvPolynomial.monomial (Finsupp.single 0 1) 1 from rfl, diffSeriesOp_monomial]
    have hIic : Finset.Iic (Finsupp.single (0 : Fin 1) 1) = {0, Finsupp.single 0 1} := by
      ext α; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hα
        have hle : α 0 ≤ 1 := by simpa using hα 0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · exact Or.inl (by rw [finOne_eq_single α, h0, Finsupp.single_zero])
        · exact Or.inr (by rw [finOne_eq_single α, h1])
      · rintro (rfl | rfl)
        · exact bot_le
        · exact le_rfl
    have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    rw [hIic, Finset.sum_pair hne]
    simp [hd0]
  have hEq := congrArg (fun T : Module.End ℝ (MvPolynomial (Fin 1) ℝ) ↦
    (T (MvPolynomial.X 0)).coeff (Finsupp.single 0 1)) hd
  have hne1 : (Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  rw [hX, hdX, MvPolynomial.coeff_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ (hne1 h.symm).elim] at hEq
  exact one_ne_zero hEq

theorem gbmOp_mem_polyExpGenSet : gbmOp ∈ polyExpGenSet 1 :=
  mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
    ((mapsTo_restrictTotalDegree_diffSeriesOp_iff _).mpr fun α ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_gbmCoeff_le α))

/-- **Non-vacuity witness (Theorem 6.7)**: the geometric Brownian motion generator `gbmOp`
satisfies all Theorem 6.7(ii) conditions with $a_0 = 0$, $b(y) = y$,
$\Sigma(y) = (y_0^2) \succeq 0$, and $\nu_y = 0$, and therefore generates an
$\mathbb{R}$-positivity-preserving semigroup. -/
theorem isPositivitySemigroupGenerator_gbmOp : IsPositivitySemigroupGenerator gbmOp := by
  rw [gbmOp_def, isPositivitySemigroupGenerator_degreePreserving_iff_levyMoments
    totalDegree_gbmCoeff_le]
  refine ⟨⟨0, by simp⟩, fun y ↦ ?_⟩
  let Qy : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (y 0) ^ 2
  let by_ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ y 0)
  refine ⟨Qy, by_, 0, Matrix.isSymm_diagonal _,
    Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg (y 0), inferInstance, by simp,
    fun _ _ ↦ integrable_zero_measure, fun i ↦ ?_, fun i j ↦ ?_, fun α hα ↦ ?_⟩
  · rw [Fin.eq_zero i]; simp [by_]
  · rw [Fin.eq_zero i, Fin.eq_zero j]
    have hsum : Finsupp.single (0 : Fin 1) 1 + Finsupp.single 0 1 = Finsupp.single 0 2 := by
      rw [← Finsupp.single_add]
    simp [hsum, Qy]
  · rw [finOne_sum_eq] at hα
    simp [gbmCoeff_of_three_le hα]

/-- Every time step $t \ge 0$ of the geometric Brownian motion semigroup
`polyExpSemigroup gbmOp _ t` preserves $\mathrm{Pos}(\mathbb{R})$. -/
theorem forall_isPositivityPreserver_polyExpSemigroup_gbmOp :
    ∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (polyExpSemigroup gbmOp gbmOp_mem_polyExpGenSet t) :=
  (isPositivitySemigroupGenerator_iff_of_mem gbmOp_mem_polyExpGenSet).mp
    isPositivitySemigroupGenerator_gbmOp

/-- Constant-coefficient negative Laplacian coefficient sequence $a_{2 e_0} = -2$ on `Fin 1`. -/
def negLaplacianCoeff (α : Fin 1 →₀ ℕ) : ℝ := if α 0 = 2 then -2 else 0

/-- Negative second-derivative operator $-\partial_0^2$ on `MvPolynomial (Fin 1) ℝ`. -/
def negLaplacianOp : Module.End ℝ (MvPolynomial (Fin 1) ℝ) :=
  constDiffOp fun α ↦ if α = 0 then 0 else negLaplacianCoeff α / (multiFactorial α : ℝ)

/-- **Constant-coefficient sharpness witness (Theorem 6.6)**: $-\partial_0^2$ has
$\Sigma = (-2) < 0$ and therefore lies outside `constPosGeneratorSet 1` and fails to generate
a positivity-preserving semigroup. -/
theorem negLaplacianOp_not_mem_constPosGeneratorSet :
    negLaplacianOp ∉ constPosGeneratorSet 1 := by
  rw [negLaplacianOp, mem_constPosGeneratorSet_iff_levyMoments]
  rintro ⟨Q, b, ν, _, hQ_psd, _, _, _, h2, _⟩
  have hcov := h2 0 0
  have hsum : Finsupp.single (0 : Fin 1) 1 + Finsupp.single 0 1 = Finsupp.single 0 2 := by
    rw [← Finsupp.single_add]
  have hleft : negLaplacianCoeff (Finsupp.single 0 1 + Finsupp.single 0 1) = -2 := by
    simp [negLaplacianCoeff, hsum]
  have hmono_nn : ∀ x : EuclideanSpace ℝ (Fin 1),
      0 ≤ euclidMonomialEval (Finsupp.single 0 1 + Finsupp.single 0 1) x := fun x ↦ by
    rw [hsum, euclidMonomialEval_apply, Fin.prod_univ_one, Finsupp.single_eq_same]
    exact sq_nonneg (x 0)
  have hint_nn :
      0 ≤ ∫ x, euclidMonomialEval (Finsupp.single 0 1 + Finsupp.single 0 1) x ∂ν :=
    integral_nonneg hmono_nn
  have hQ_nn : 0 ≤ Q 0 0 := hQ_psd.diag_nonneg
  linarith

theorem not_isPositivitySemigroupGenerator_negLaplacianOp :
    ¬ IsPositivitySemigroupGenerator negLaplacianOp := by
  intro hgen
  have hlie : negLaplacianOp ∈ constDiffLieAlgSet 1 :=
    mem_constDiffLieAlgSet_iff.mpr ⟨_, by simp, rfl⟩
  exact negLaplacianOp_not_mem_constPosGeneratorSet
    (mem_constPosGeneratorSet_iff_isPositivitySemigroupGenerator.mpr ⟨hlie, hgen⟩)

/-- Variable-coefficient negative-covariance sequence $a_{2 e_0} = -2(x_0^2 + 1)$ on `Fin 1`. -/
def negVarCoeff (α : Fin 1 →₀ ℕ) : MvPolynomial (Fin 1) ℝ :=
  if α 0 = 2 then (-2 : ℝ) • (MvPolynomial.X 0 ^ 2 + 1) else 0

theorem totalDegree_negVarCoeff_le (α : Fin 1 →₀ ℕ) :
    (negVarCoeff α).totalDegree ≤ (α.sum fun _ m ↦ m) := by
  rw [finOne_sum_eq, negVarCoeff]
  split_ifs with h2
  · rw [h2]
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    simp [MvPolynomial.totalDegree_X_pow]
  · simp

/-- Degree-preserving operator $-(x_0^2 + 1)\partial_0^2$ on `MvPolynomial (Fin 1) ℝ`. -/
def negVarOp : Module.End ℝ (MvPolynomial (Fin 1) ℝ) :=
  diffSeriesOp fun α ↦ ((multiFactorial α : ℝ)⁻¹) • negVarCoeff α

theorem negVarOp_apply (f : MvPolynomial (Fin 1) ℝ) :
    negVarOp f =
      -(MvPolynomial.X 0 ^ 2 + 1) * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) := by
  have hseq : (fun α : Fin 1 →₀ ℕ ↦ ((multiFactorial α : ℝ)⁻¹) • negVarCoeff α) =
      Pi.single (Finsupp.single 0 2) (-(MvPolynomial.X 0 ^ 2 + 1)) := by
    ext α : 1
    by_cases h2 : α 0 = 2
    · have ha2 : α = Finsupp.single 0 2 := (finOne_eq_single α).trans (by rw [h2])
      rw [ha2, negVarCoeff]
      simp only [Finsupp.single_eq_same, ↓reduceIte, multiFactorial_single, Nat.factorial_two,
        Nat.cast_ofNat, Pi.single_eq_same, smul_smul]
      rw [show ((2 : ℝ)⁻¹ * (-2 : ℝ)) = -1 by norm_num, neg_one_smul]
    · have hne2 : α ≠ Finsupp.single 0 2 := fun hc ↦ h2 (by simpa using DFunLike.congr_fun hc 0)
      rw [negVarCoeff, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, smul_zero,
        Pi.single_eq_of_ne hne2]
  rw [negVarOp, hseq, diffSeriesOp_single_apply,
    show Finsupp.single (0 : Fin 1) 2 = Finsupp.single 0 1 + Finsupp.single 0 1 by
      rw [← Finsupp.single_add],
    MvPolynomial.multiPDeriv_add, MvPolynomial.multiPDeriv_single_one,
    MvPolynomial.multiPDeriv_single_one]

/-- **Variable-coefficient sharpness witness (Theorem 6.7)**: $-(x_0^2 + 1)\partial_0^2$ is
degree-preserving, yet $\Sigma(0) + \int x_0^2\,d\nu_0 = -2$ contradicts $\Sigma(0) \succeq 0$,
so it cannot generate an $\mathbb{R}$-positivity-preserving semigroup. -/
theorem not_isPositivitySemigroupGenerator_negVarOp :
    ¬ IsPositivitySemigroupGenerator negVarOp := by
  rw [negVarOp, isPositivitySemigroupGenerator_degreePreserving_iff_levyMoments
    totalDegree_negVarCoeff_le]
  rintro ⟨_, hy⟩
  obtain ⟨Q, b, ν, _, hQ_psd, _, _, _, _, h2, _⟩ := hy 0
  have hcov := h2 0 0
  have hsum : Finsupp.single (0 : Fin 1) 1 + Finsupp.single 0 1 = Finsupp.single 0 2 := by
    rw [← Finsupp.single_add]
  have heval0 : MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin 1))
      (negVarCoeff (Finsupp.single 0 1 + Finsupp.single 0 1)) = -2 := by
    simp [negVarCoeff, hsum, ← MvPolynomial.C_mul']
  have hmono_nn : ∀ x : EuclideanSpace ℝ (Fin 1),
      0 ≤ euclidMonomialEval (Finsupp.single 0 1 + Finsupp.single 0 1) x := fun x ↦ by
    rw [hsum, euclidMonomialEval_apply, Fin.prod_univ_one, Finsupp.single_eq_same]
    exact sq_nonneg (x 0)
  have hint_nn :
      0 ≤ ∫ x, euclidMonomialEval (Finsupp.single 0 1 + Finsupp.single 0 1) x ∂ν :=
    integral_nonneg hmono_nn
  have hQ_nn : 0 ≤ Q 0 0 := hQ_psd.diag_nonneg
  linarith

/-- **Zero-order constant freedom**: shifting a degree-preserving generator by replacing $a_0$
with any real constant $c \in \mathbb{R}$ leaves `IsPositivitySemigroupGenerator` unchanged. -/
theorem isPositivitySemigroupGenerator_shift_const_iff {n : ℕ}
    {a : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ}
    (ha : ∀ α : Fin n →₀ ℕ, (a α).totalDegree ≤ (α.sum fun _ m ↦ m)) (c : ℝ) :
    IsPositivitySemigroupGenerator (diffSeriesOp fun α ↦
        ((multiFactorial α : ℝ)⁻¹) • (if α = 0 then MvPolynomial.C c else a α)) ↔
      IsPositivitySemigroupGenerator
        (diffSeriesOp fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α) := by
  let A : Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
    diffSeriesOp fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a α
  let a' : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ :=
    fun α ↦ if α = 0 then MvPolynomial.C c else a α
  let A' : Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
    diffSeriesOp fun α ↦ ((multiFactorial α : ℝ)⁻¹) • a' α
  have hdeg : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d :=
    (mapsTo_restrictTotalDegree_diffSeriesOp_iff _).mpr fun α ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans (ha α)
  have ha0 : ∃ a₀ : ℝ, a 0 = MvPolynomial.C a₀ :=
    exists_eq_C_of_totalDegree_le_zero (by simpa using ha 0)
  obtain ⟨a₀, ha₀_eq⟩ := ha0
  have hA'_eq : A' = A - (a₀ - c) • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) := by
    have hone : (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) = diffSeriesOp (Pi.single 0 1) :=
      diffSeriesOp_single_zero_one.symm
    change diffSeriesOp _ =
      diffSeriesOp _ - (a₀ - c) • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    rw [hone, ← diffSeriesOp_smul, ← diffSeriesOp_sub]
    congr 1; funext α
    by_cases hα : α = 0
    · subst hα
      have ha'0 : a' 0 = MvPolynomial.C c := by
        dsimp only [a']; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, ha'0,
        multiFactorial_zero, Nat.cast_one, inv_one, one_smul, one_smul, ha₀_eq,
        MvPolynomial.smul_eq_C_mul, mul_one, ← map_sub MvPolynomial.C a₀ (a₀ - c)]
      congr 1; ring
    · have ha'α : a' α = a α := by
        dsimp only [a']; exact ite_eq_right_iff.mpr fun h ↦ (hα h).elim
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hα, smul_zero, sub_zero, ha'α]
  have hdeg' : ∀ d : ℕ, ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d,
      A' p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ d := by
    rw [hA'_eq]; exact mapsTo_restrictTotalDegree_sub_smul_one hdeg (a₀ - c)
  rw [isPositivitySemigroupGenerator_iff_of_mem
        (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg'),
    isPositivitySemigroupGenerator_iff_of_mem
        (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg)]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  have hcongr : polyExpSemigroup A' (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree hdeg') t =
      polyExpSemigroup (A - (a₀ - c) • 1)
        (mem_polyExpGenSet_of_mapsTo_restrictTotalDegree
          (mapsTo_restrictTotalDegree_sub_smul_one hdeg (a₀ - c))) t := by
    congr 1
  rw [hcongr]
  exact isPositivityPreserver_polyExpSemigroup_sub_smul_one_iff hdeg (a₀ - c) t

/-- Exponential semigroup of a scalar multiple of the identity `c • 1`:
`polyExpSemigroup (c • 1) _ t = Real.exp (t * c) • 1`. -/
theorem polyExpSemigroup_smul_one (n : ℕ) (c : ℝ)
    (hmem : (c • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ))) ∈ polyExpGenSet n :=
      mem_polyExpGenSet_of_mapsTo_restrictTotalDegree fun d p hp ↦ by
        simpa using (MvPolynomial.restrictTotalDegree (Fin n) ℝ d).smul_mem c hp)
    (t : ℝ) :
    polyExpSemigroup (c • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ))) hmem t =
      Real.exp (t * c) • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) := by
  refine LinearMap.ext fun p ↦ ?_
  have h1 := hasSum_polyExpSemigroup (c • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ))) hmem t p
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (t * c) ^ k) (Real.exp (t * c)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * c)
  have h2 : HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        ((t ^ k / (k.factorial : ℝ)) •
          ((c • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ))) ^ k) p))
      (MvPolynomialLF.ofMvPolynomial (Real.exp (t * c) • p)) := by
    have hsm := hexp.smul_const (MvPolynomialLF.ofMvPolynomial p)
    rw [← MvPolynomialLF.ofMvPolynomial_smul] at hsm
    refine hsm.congr_fun fun k ↦ ?_
    rw [← MvPolynomialLF.ofMvPolynomial_smul, smul_pow, one_pow, LinearMap.smul_apply,
      Module.End.one_eq_id, LinearMap.id_apply, smul_smul, mul_pow]
    congr 2; ring
  exact MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique h2)

/-- Negative scalar damping operator $-\mathbf{1}$ on `MvPolynomial (Fin n) ℝ` ($a_0 = -1$ and
$a_\alpha = 0$ for $\alpha \ne 0$) generates the positivity-preserving semigroup
$e^{-t} \mathbf{1}$, demonstrating that the zero-order constant $a_0$ may be negative. -/
theorem isPositivitySemigroupGenerator_negOneOp (n : ℕ) :
    IsPositivitySemigroupGenerator (-1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) := by
  have hmem : (-1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) ∈ polyExpGenSet n := by
    rw [← neg_one_smul ℝ (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ))]
    exact mem_polyExpGenSet_of_mapsTo_restrictTotalDegree fun d p hp ↦ by
      simpa using (MvPolynomial.restrictTotalDegree (Fin n) ℝ d).smul_mem (-1 : ℝ) hp
  have hmem' : ((-1 : ℝ) • (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ))) ∈ polyExpGenSet n := by
    rw [neg_one_smul]; exact hmem
  rw [isPositivitySemigroupGenerator_iff_of_mem hmem]
  intro t _
  have hcongr : ∀ (A B : Module.End ℝ (MvPolynomial (Fin n) ℝ))
      (hA : A ∈ polyExpGenSet n) (hB : B ∈ polyExpGenSet n),
      A = B → polyExpSemigroup A hA t = polyExpSemigroup B hB t := by
    rintro A _ hA hB rfl; rfl
  have hsem := polyExpSemigroup_smul_one n (-1 : ℝ) hmem' t
  rw [mul_neg_one] at hsem
  rw [hcongr _ _ hmem hmem' (neg_one_smul ℝ (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ))).symm,
    hsem]
  exact isPositivityPreserver_id.smul (Real.exp_nonneg _)

/-- Shifting `gbmOp` by `-1` ($a_0 = -1$) still yields a positivity-preserving semigroup
generator. -/
theorem isPositivitySemigroupGenerator_gbmShiftNegOne :
    IsPositivitySemigroupGenerator (diffSeriesOp fun α ↦
      ((multiFactorial α : ℝ)⁻¹) • (if α = 0 then MvPolynomial.C (-1 : ℝ) else gbmCoeff α)) :=
  (isPositivitySemigroupGenerator_shift_const_iff totalDegree_gbmCoeff_le (-1)).mpr
    isPositivitySemigroupGenerator_gbmOp

/-- **Non-vacuity witness (Theorems 6.5–6.6)**: on `MvPolynomial (Fin 1) ℝ`, the 1D heat/diffusion
operator $A = \frac{1}{2} \partial_0^2$ ($a_{2 e_0} = 1$, $a_\alpha = 0$ otherwise) is a nonzero,
non-identity constant-coefficient generator in `constPosGeneratorSet 1` with Lévy triplet
$(\Sigma, b, \nu) = ((1), 0, 0)$, generating a positivity-preserving semigroup $(e^{tA})_{t \ge 0}$
satisfying $e^A(x_0^2) = x_0^2 + 1 \ne x_0^2$. -/
theorem exists_nondegenerate_constPosGeneratorSet :
    ∃ (A : Module.End ℝ (MvPolynomial (Fin 1) ℝ))
      (hA : A ∈ polyExpGenSet 1)
      (Q : Matrix (Fin 1) (Fin 1) ℝ)
      (_b : EuclideanSpace ℝ (Fin 1))
      (ν : Measure (EuclideanSpace ℝ (Fin 1))),
      A ≠ 0 ∧
      A ≠ LinearMap.id ∧
      A ∈ constDiffLieAlgSet 1 ∧
      A ∈ constPosGeneratorSet 1 ∧
      IsPositivitySemigroupGenerator A ∧
      (∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (polyExpSemigroup A hA t)) ∧
      polyExpSemigroup A hA 1 ≠ LinearMap.id ∧
      Q.PosSemidef ∧
      IsMomentLevyMeasure ν := by
  let a : (Fin 1 →₀ ℕ) → ℝ := fun α ↦ if α = Finsupp.single 0 2 then 1 else 0
  let d : (Fin 1 →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 0 else a α / (multiFactorial α : ℝ)
  let A : Module.End ℝ (MvPolynomial (Fin 1) ℝ) := constDiffOp d
  let Q : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
  have hd0 : d 0 = 0 := by simp [d]
  have hA_lie : A ∈ constDiffLieAlgSet 1 := mem_constDiffLieAlgSet_iff.mpr ⟨d, hd0, rfl⟩
  have hA : A ∈ polyExpGenSet 1 := constDiffLieAlgSet_subset_polyExpGenSet hA_lie
  have hQ_eq : Q = Matrix.diagonal fun _ ↦ (1 : ℝ) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [Q]
  have hQ_psd : Q.PosSemidef := hQ_eq ▸ Matrix.PosSemidef.diagonal fun _ ↦ zero_le_one
  have hν_mom : IsMomentLevyMeasure (0 : Measure (EuclideanSpace ℝ (Fin 1))) :=
    isMomentLevyMeasure_mk (by simp) fun _ _ ↦ integrable_zero_measure
  have hA_pos : A ∈ constPosGeneratorSet 1 := by
    rw [show A = constDiffOp
        (fun α ↦ if α = 0 then 0 else a α / (multiFactorial α : ℝ)) from rfl,
      mem_constPosGeneratorSet_iff_levyMoments]
    refine ⟨Q, 0, 0, hQ_psd.isHermitian.isSymm, hQ_psd, by simp,
      fun _ _ ↦ integrable_zero_measure, fun i ↦ ?_, fun i j ↦ ?_, fun α hα ↦ ?_⟩
    · rw [Fin.eq_zero i]
      have hne : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single 0 2 := fun h ↦ by
        have := DFunLike.congr_fun h 0
        simp at this
      simp [a, hne]
    · rw [Fin.eq_zero i, Fin.eq_zero j]
      have hsum : Finsupp.single (0 : Fin 1) 1 + Finsupp.single 0 1 = Finsupp.single 0 2 := by
        rw [← Finsupp.single_add]
      simp [a, hsum, Q]
    · rw [finOne_sum_eq] at hα
      have hne : α ≠ Finsupp.single (0 : Fin 1) 2 := fun h ↦ by
        have := DFunLike.congr_fun h 0
        simp only [Finsupp.single_eq_same] at this
        omega
      simp [a, hne]
  have hgen : IsPositivitySemigroupGenerator A :=
    (mem_constPosGeneratorSet_iff_isPositivitySemigroupGenerator.mp hA_pos).2
  have hpres : ∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (polyExpSemigroup A hA t) :=
    (isPositivitySemigroupGenerator_iff_of_mem hA).mp hgen
  have hA_eq_single :
      A = diffSeriesOp
        (Pi.single (Finsupp.single (0 : Fin 1) 2) (MvPolynomial.C (1 / 2 : ℝ))) := by
    rw [show A = constDiffOp d from rfl, constDiffOp_def]
    congr 1
    ext α : 1
    by_cases hα : α = Finsupp.single (0 : Fin 1) 2
    · subst hα
      have hne0 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := Finsupp.single_ne_zero.mpr (by norm_num)
      rw [Pi.single_eq_same]
      dsimp only [d, a]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        multiFactorial_single, Nat.factorial_two, Nat.cast_ofNat, one_div]
    · rw [Pi.single_eq_of_ne hα]
      by_cases h0 : α = 0
      · subst h0; simp [d]
      · simp [d, a, h0, hα]
  have hA_one : A (1 : MvPolynomial (Fin 1) ℝ) = 0 := by
    rw [hA_eq_single, diffSeriesOp_single_apply, ← MvPolynomial.C_1,
      MvPolynomial.multiPDeriv_C (Finsupp.single_ne_zero.mpr (by norm_num)), mul_zero]
  have hA_sq : A (MvPolynomial.X 0 ^ 2) = 1 := by
    have hmon : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) =
        MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℝ) := by
      simp [MvPolynomial.X, MvPolynomial.monomial_pow, Finsupp.smul_single]
    rw [hA_eq_single, diffSeriesOp_single_apply, hmon, multiPDeriv_monomial_eq_multiChoose,
      tsub_self, Finsupp.multiChoose_self, one_mul, multiFactorial_single, Nat.factorial_two,
      Nat.cast_ofNat, mul_one, MvPolynomial.monomial_zero', ← map_mul]
    norm_num
  have hA_ne_zero : A ≠ 0 := fun h0 ↦ by
    have h1 := congrArg
      (fun T : Module.End ℝ (MvPolynomial (Fin 1) ℝ) ↦ T (MvPolynomial.X 0 ^ 2)) h0
    rw [hA_sq, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  have hA_ne_id : A ≠ LinearMap.id := fun hid ↦ by
    have h1 := congrArg (fun T : Module.End ℝ (MvPolynomial (Fin 1) ℝ) ↦
      MvPolynomial.eval (0 : Fin 1 → ℝ) (T (MvPolynomial.X 0 ^ 2))) hid
    rw [hA_sq, LinearMap.id_apply] at h1
    simp at h1
  have hexp_sq : polyExpSemigroup A hA 1 (MvPolynomial.X 0 ^ 2) = MvPolynomial.X 0 ^ 2 + 1 := by
    have h1 := hasSum_polyExpSemigroup A hA 1 (MvPolynomial.X 0 ^ 2)
    have hpow_ge : ∀ k : ℕ, 2 ≤ k → (A ^ k) (MvPolynomial.X 0 ^ 2) = 0 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
      rw [pow_succ, mul_apply_eq_comp, hA_sq, pow_succ, mul_apply_eq_comp, hA_one, map_zero]
    have h2 : HasSum
        (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
          ((((1 : ℝ) ^ k / (k.factorial : ℝ)) • (A ^ k) (MvPolynomial.X 0 ^ 2))))
        (MvPolynomialLF.ofMvPolynomial (MvPolynomial.X 0 ^ 2 + 1)) := by
      have hfin : HasSum
          (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
            ((((1 : ℝ) ^ k / (k.factorial : ℝ)) • (A ^ k) (MvPolynomial.X 0 ^ 2))))
          (∑ k ∈ Finset.range 2, MvPolynomialLF.ofMvPolynomial
            ((((1 : ℝ) ^ k / (k.factorial : ℝ)) • (A ^ k) (MvPolynomial.X 0 ^ 2)))) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          simp only [Finset.mem_range, not_lt] at hk
          rw [hpow_ge k hk, smul_zero, MvPolynomialLF.ofMvPolynomial_zero]
      have hsum_eq : (∑ k ∈ Finset.range 2, MvPolynomialLF.ofMvPolynomial
            ((((1 : ℝ) ^ k / (k.factorial : ℝ)) • (A ^ k) (MvPolynomial.X 0 ^ 2)))) =
          MvPolynomialLF.ofMvPolynomial (MvPolynomial.X 0 ^ 2 + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [pow_zero, pow_one, hA_sq, MvPolynomialLF.ofMvPolynomial_add]
      rwa [hsum_eq] at hfin
    exact MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique h2)
  have hexp_ne_id : polyExpSemigroup A hA 1 ≠ LinearMap.id := fun hid ↦ by
    have h1 := congrArg (fun T : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] MvPolynomial (Fin 1) ℝ ↦
      MvPolynomial.eval (0 : Fin 1 → ℝ) (T (MvPolynomial.X 0 ^ 2))) hid
    rw [hexp_sq, LinearMap.id_apply] at h1
    simp at h1
  exact ⟨A, hA, Q, 0, 0, hA_ne_zero, hA_ne_id, hA_lie, hA_pos, hgen, hpres, hexp_ne_id,
    hQ_psd, hν_mom⟩

end Witnesses

end Papers.arxiv_2602_00967

end
