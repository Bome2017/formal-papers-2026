module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.LinearAlgebra.Determinant.VandermondeDividedDiff
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import TauCeti.Analysis.Analytic.InfiniteSum
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Factorial Coefficient Bounds, Multi-Index Estimates, and Majorants (`arXiv:2609.29605v1`)

Foundational multi-index estimates, admissible parameter families, majorant generating functions,
and tail bounds from Puyu Zeng, *"A summation rule for the four-coupling beta function of
four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory under factorial coefficient bounds,
and a domain on which the summed beta function is well defined"* (`arXiv:2609.29605v1`), under
standard Lean axioms:

- **Factorial coefficient hypothesis and graded homogeneous parts**: `IsAdmissibleCoeff`,
  `multiIndexDegFinset`, `homogPartReal`, `homogPart`, and origin partial-derivative identities
  `partialDerivVec_homogPartReal_zero` and `partialDerivVec_homogPart_zero`.
- **Complete homogeneous polynomials, norms, parameters, and majorants**: bridges for
  `Finset.completeHomog` (`completeHomog_univ_eq_sum_multiIndexDegFinset`), `l1Norm`, `l2Norm`,
  `AdmissibleParams`, `AdmissibleParams.thetaStar`, `AdmissibleParams.thetaK`,
  `AdmissibleParams.default`, `exists_admissibleParams_thetaK_gt`, `lambdaMajorant`, `gMajorant`.
- **Combinatorics and tail estimates**: `card_multiIndexDegFinset`,
  `hasSum_completeHomog_mul_pow`, `hasSum_choose_add_three_mul_pow`, `norm_pow_le_completeHomog`,
  `completeHomog_le_min`, `norm_homogPart_le`, `abs_homogPartReal_le`, `extremalBeta`,
  `hasSum_lambdaMajorant`, `hasSum_gMajorant`, `choose_add_four_le`,
  `sum_choose_add_three_mul_pow_le`, `sum_choose_add_three_mul_pow_one_le`.
-/

@[expose] public section

open Filter Finset Metric Topology
open scoped NNReal

namespace Papers.arxiv_2609_29605

/-! ### Factorial Coefficient Hypothesis and Homogeneous Parts -/

section HypothesisAndHomog

/-- Factorial growth bound $|\beta(\mathbf{m})| \le (|\mathbf{m}| - 1)! \, C^{|\mathbf{m}| - 1}$
for all $4$-dimensional multi-indices $\mathbf{m}$ of total degree $|\mathbf{m}| \ge 2$. -/
def IsAdmissibleCoeff (C : ℝ) (β : MultiIndex 4 → ℝ) : Prop :=
  ∀ m : MultiIndex 4, 2 ≤ m.degree →
    |β m| ≤ ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1)

/-- Definitional unfolding of `IsAdmissibleCoeff`. -/
theorem isAdmissibleCoeff_def (C : ℝ) (β : MultiIndex 4 → ℝ) :
    IsAdmissibleCoeff C β ↔ ∀ m : MultiIndex 4, 2 ≤ m.degree →
      |β m| ≤ ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) := Iff.rfl

/-- Characterization of `IsAdmissibleCoeff` as a quantified inequality over multi-indices. -/
@[simp, grind =]
theorem isAdmissibleCoeff_iff (C : ℝ) (β : MultiIndex 4 → ℝ) :
    IsAdmissibleCoeff C β ↔ ∀ m : MultiIndex 4, 2 ≤ m.degree →
      |β m| ≤ ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) := Iff.rfl

/-- Monotonicity of `IsAdmissibleCoeff` in the growth constant $C \ge 0$. -/
theorem isAdmissibleCoeff_mono {C C' : ℝ} {β : MultiIndex 4 → ℝ}
    (_ : 0 ≤ C) (hCC' : C ≤ C') (hβ : IsAdmissibleCoeff C β) :
    IsAdmissibleCoeff C' β := fun m hm ↦ (hβ m hm).trans (by gcongr)

/-- The zero coefficient family satisfies `IsAdmissibleCoeff C 0` for any $C \ge 0$. -/
theorem isAdmissibleCoeff_zero {C : ℝ} (_ : 0 ≤ C) : IsAdmissibleCoeff C 0 := fun m _ ↦ by
  simp only [Pi.zero_apply, abs_zero]; positivity

/-- The finite set of $4$-dimensional multi-indices of total degree $p$. -/
def multiIndexDegFinset (p : ℕ) : Finset (MultiIndex 4) := Nat.antidiagonalTuple 4 p

/-- Definitional unfolding of `multiIndexDegFinset`. -/
theorem multiIndexDegFinset_def (p : ℕ) :
    multiIndexDegFinset p = Nat.antidiagonalTuple 4 p := rfl

/-- Membership in `multiIndexDegFinset p` is equivalent to having total degree $p$. -/
@[simp, grind =]
theorem mem_multiIndexDegFinset_iff {p : ℕ} {m : MultiIndex 4} :
    m ∈ multiIndexDegFinset p ↔ MultiIndex.degree m = p := Nat.mem_antidiagonalTuple

/-- At degree $0$, `multiIndexDegFinset 0` is the singleton `{0}`. -/
@[simp, grind =]
theorem multiIndexDegFinset_zero : multiIndexDegFinset 0 = {0} := by ext m; simp

/-- The degree-$p$ homogeneous polynomial part $b_p(\mathbf{c}) =
\sum_{|\mathbf{m}| = p} \beta(\mathbf{m}) \mathbf{c}^{\mathbf{m}}$ on $\mathbb{R}^4$. -/
def homogPartReal (β : MultiIndex 4 → ℝ) (p : ℕ) (c : Fin 4 → ℝ) : ℝ :=
  ∑ m ∈ multiIndexDegFinset p, β m * MultiIndex.monomial c m

/-- Definitional unfolding of `homogPartReal`. -/
theorem homogPartReal_def (β : MultiIndex 4 → ℝ) (p : ℕ) (c : Fin 4 → ℝ) :
    homogPartReal β p c = ∑ m ∈ multiIndexDegFinset p, β m * MultiIndex.monomial c m := rfl

/-- The degree-$p$ homogeneous polynomial part $b_p(\mathbf{z}) =
\sum_{|\mathbf{m}| = p} \beta(\mathbf{m}) \mathbf{z}^{\mathbf{m}}$ on $\mathbb{C}^4$. -/
def homogPart (β : MultiIndex 4 → ℝ) (p : ℕ) (z : Fin 4 → ℂ) : ℂ :=
  ∑ m ∈ multiIndexDegFinset p, (β m : ℂ) * MultiIndex.monomial z m

/-- Definitional unfolding of `homogPart`. -/
theorem homogPart_def (β : MultiIndex 4 → ℝ) (p : ℕ) (z : Fin 4 → ℂ) :
    homogPart β p z = ∑ m ∈ multiIndexDegFinset p, (β m : ℂ) * MultiIndex.monomial z m := rfl

/-- Conversion of a real monomial along `ofRealPi` to a complex monomial. -/
theorem monomial_ofRealPi {d : ℕ} (c : Fin d → ℝ) (m : MultiIndex d) :
    MultiIndex.monomial (ofRealPi c) m = ((MultiIndex.monomial c m : ℝ) : ℂ) := by
  simp [MultiIndex.monomial_def]

/-- Restriction of `homogPart` to the real slice `ofRealPi` equals `homogPartReal`. -/
@[simp, grind =]
theorem homogPart_ofRealPi (β : MultiIndex 4 → ℝ) (p : ℕ) (c : Fin 4 → ℝ) :
    homogPart β p (ofRealPi c) = (homogPartReal β p c : ℂ) := by
  simp [homogPart_def, homogPartReal_def, monomial_ofRealPi]

/-- Scalar homogeneity of `homogPartReal`: $b_p(s \mathbf{c}) = s^p b_p(\mathbf{c})$. -/
theorem homogPartReal_smul (β : MultiIndex 4 → ℝ) (p : ℕ) (s : ℝ) (c : Fin 4 → ℝ) :
    homogPartReal β p (s • c) = s ^ p * homogPartReal β p c := by
  simp only [homogPartReal_def, MultiIndex.monomial_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [mem_multiIndexDegFinset_iff.mp hm]; ring

/-- Complex scalar homogeneity of `homogPart`: $b_p(s \mathbf{z}) = s^p b_p(\mathbf{z})$. -/
theorem homogPart_smul (β : MultiIndex 4 → ℝ) (p : ℕ) (s : ℂ) (z : Fin 4 → ℂ) :
    homogPart β p (s • z) = s ^ p * homogPart β p z := by
  simp only [homogPart_def, MultiIndex.monomial_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [mem_multiIndexDegFinset_iff.mp hm]; ring

/-- Additivity of `homogPartReal` in the coefficient family $\beta$. -/
theorem homogPartReal_add (β₁ β₂ : MultiIndex 4 → ℝ) (p : ℕ) (c : Fin 4 → ℝ) :
    homogPartReal (β₁ + β₂) p c = homogPartReal β₁ p c + homogPartReal β₂ p c := by
  simp [homogPartReal_def, add_mul, Finset.sum_add_distrib]

/-- Additivity of `homogPart` in the coefficient family $\beta$. -/
theorem homogPart_add (β₁ β₂ : MultiIndex 4 → ℝ) (p : ℕ) (z : Fin 4 → ℂ) :
    homogPart (β₁ + β₂) p z = homogPart β₁ p z + homogPart β₂ p z := by
  simp [homogPart_def, add_mul, Finset.sum_add_distrib]

/-- Scalar linearity of `homogPartReal` in the coefficient family $\beta$. -/
theorem homogPartReal_const_smul (a : ℝ) (β : MultiIndex 4 → ℝ) (p : ℕ) (c : Fin 4 → ℝ) :
    homogPartReal (a • β) p c = a * homogPartReal β p c := by
  simp only [homogPartReal_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar linearity of `homogPart` in the coefficient family $\beta$. -/
theorem homogPart_const_smul (a : ℝ) (β : MultiIndex 4 → ℝ) (p : ℕ) (z : Fin 4 → ℂ) :
    homogPart (a • β) p z = (a : ℂ) * homogPart β p z := by
  simp only [homogPart_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation of `homogPartReal` at the origin $0 \in \mathbb{R}^4$. -/
@[simp, grind =]
theorem homogPartReal_zero (β : MultiIndex 4 → ℝ) (p : ℕ) :
    homogPartReal β p 0 = if p = 0 then β 0 else 0 := by
  by_cases hp : p = 0
  · subst hp; simp [homogPartReal_def]
  · simp only [hp, ↓reduceIte, homogPartReal_def]
    exact Finset.sum_eq_zero fun m hm ↦ by
      simp [MultiIndex.monomial_zero_left, show m ≠ 0 from
        fun h ↦ hp (by rw [← mem_multiIndexDegFinset_iff.mp hm, h, MultiIndex.degree_zero])]

/-- Evaluation of `homogPart` at the origin $0 \in \mathbb{C}^4$. -/
@[simp, grind =]
theorem homogPart_zero (β : MultiIndex 4 → ℝ) (p : ℕ) :
    homogPart β p 0 = if p = 0 then (β 0 : ℂ) else 0 := by
  by_cases hp : p = 0
  · subst hp; simp [homogPart_def]
  · simp only [hp, ↓reduceIte, homogPart_def]
    exact Finset.sum_eq_zero fun m hm ↦ by
      simp [MultiIndex.monomial_zero_left, show m ≠ 0 from
        fun h ↦ hp (by rw [← mem_multiIndexDegFinset_iff.mp hm, h, MultiIndex.degree_zero])]

/-- Vanishing of `homogPartReal β p 0` for positive degree $p > 0$. -/
theorem homogPartReal_zero_of_pos (β : MultiIndex 4 → ℝ) {p : ℕ} (hp : 0 < p) :
    homogPartReal β p 0 = 0 := by simp [hp.ne']

/-- Vanishing of `homogPart β p 0` for positive degree $p > 0$. -/
theorem homogPart_zero_of_pos (β : MultiIndex 4 → ℝ) {p : ℕ} (hp : 0 < p) :
    homogPart β p 0 = 0 := by simp [hp.ne']

/-- Vanishing of `homogPartReal` for the zero coefficient family. -/
@[simp, grind =]
theorem homogPartReal_zero_coeff (p : ℕ) (c : Fin 4 → ℝ) : homogPartReal 0 p c = 0 := by
  simp only [homogPartReal_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Vanishing of `homogPart` for the zero coefficient family. -/
@[simp, grind =]
theorem homogPart_zero_coeff (p : ℕ) (z : Fin 4 → ℂ) : homogPart 0 p z = 0 := by
  simp only [homogPart_def, Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

/-- Smoothness ($C^n$) of `homogPartReal β p` on $\mathbb{R}^4$. -/
@[fun_prop]
theorem contDiff_homogPartReal (β : MultiIndex 4 → ℝ) (p : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (homogPartReal β p) :=
  ContDiff.sum fun m _ ↦ contDiff_const.mul (MultiIndex.contDiff_monomial m)

/-- Smoothness ($C^n$) of `homogPart β p` on $\mathbb{C}^4$. -/
@[fun_prop]
theorem contDiff_homogPart (β : MultiIndex 4 → ℝ) (p : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℂ n (homogPart β p) :=
  ContDiff.sum fun m _ ↦ contDiff_const.mul (MultiIndex.contDiff_monomial m)

/-- Entire complex differentiability of `homogPart β p` on $\mathbb{C}^4$. -/
@[fun_prop]
theorem differentiable_homogPart (β : MultiIndex 4 → ℝ) (p : ℕ) :
    Differentiable ℂ (homogPart β p) :=
  (contDiff_homogPart β p (n := 1)).differentiable one_ne_zero

/-- Complex analyticity of `homogPart β p` at every point of $\mathbb{C}^4$. -/
theorem analyticAt_homogPart (β : MultiIndex 4 → ℝ) (p : ℕ) (z : Fin 4 → ℂ) :
    AnalyticAt ℂ (homogPart β p) z :=
  DifferentiableOn.analyticAt_of_finiteDimensional (differentiable_homogPart β p).differentiableOn
    (isOpen_univ.mem_nhds (Set.mem_univ z))

/-- Complex analyticity of `homogPart β p` on `Set.univ`. -/
theorem analyticOnNhd_homogPart (β : MultiIndex 4 → ℝ) (p : ℕ) :
    AnalyticOnNhd ℂ (homogPart β p) Set.univ := fun z _ ↦ analyticAt_homogPart β p z

private lemma fderiv_monomial_single {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : ℕ}
    (i : Fin d) (δ : MultiIndex d) (y : Fin d → 𝕜) :
    fderiv 𝕜 (fun x : Fin d → 𝕜 ↦ MultiIndex.monomial x δ) y (Pi.single i 1) =
      (δ i : 𝕜) * MultiIndex.monomial y (δ - Pi.single i 1) := by
  classical
  let f : (Fin d → 𝕜) → 𝕜 := fun x ↦ MultiIndex.monomial x δ
  let g : 𝕜 → (Fin d → 𝕜) := fun t ↦ y + t • Pi.single i 1
  have hf : DifferentiableAt 𝕜 f y := (MultiIndex.contDiff_monomial δ).differentiable one_ne_zero y
  have hg : HasDerivAt g (Pi.single i 1) 0 := by
    simpa [g] using ((hasDerivAt_id (0 : 𝕜)).smul_const (Pi.single i (1 : 𝕜))).const_add y
  have hcomp : HasDerivAt (f ∘ g) (fderiv 𝕜 f y (Pi.single i 1)) 0 :=
    (by simpa [g] using hf.hasFDerivAt : HasFDerivAt f (fderiv 𝕜 f y) (g 0)).comp_hasDerivAt 0 hg
  let c : 𝕜 := ∏ j ∈ Finset.univ.erase i, y j ^ δ j
  have hfg : (f ∘ g) = fun t : 𝕜 ↦ (y i + t) ^ δ i * c := by
    ext t; simp only [Function.comp_apply, f, g]
    rw [MultiIndex.monomial_eq_mul_prod_erase _ δ i]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)])
  have hpoly : HasDerivAt (fun t : 𝕜 ↦ (y i + t) ^ δ i * c)
      ((δ i : 𝕜) * y i ^ (δ i - 1) * c) 0 := by
    simpa using (((hasDerivAt_id (0 : 𝕜)).const_add (y i)).pow (δ i)).mul_const c
  rw [hfg] at hcomp; rw [hcomp.unique hpoly]
  by_cases hδi : δ i = 0
  · simp [hδi]
  · rw [MultiIndex.monomial_eq_mul_prod_erase y (δ - Pi.single i 1) i]
    simp only [Pi.sub_apply, Pi.single_eq_same]
    rw [Finset.prod_congr rfl fun j hj ↦ by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]]; ring

private lemma partialDerivVec_monomial {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {d : ℕ} :
    ∀ (n : ℕ) (α γ : MultiIndex d) (_ : MultiIndex.degree α = n) (x : Fin d → 𝕜),
      partialDerivVec 𝕜 α (fun y : Fin d → 𝕜 ↦ MultiIndex.monomial y γ) x =
        ((∏ j : Fin d, Nat.descFactorial (γ j) (α j) : ℕ) : 𝕜) *
          MultiIndex.monomial x (γ - α)
  | 0, α, γ, hdeg, x => by
    obtain rfl : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    rw [show γ - (0 : MultiIndex d) = γ from funext fun j ↦ Nat.sub_zero (γ j)]
    simp [partialDerivVec_zero]
  | n + 1, α, γ, hdeg, x => by
    classical
    obtain ⟨i, _⟩ : ∃ i : Fin d, α i ≠ 0 := by
      by_contra h; push Not at h; have h0 : α = 0 := funext h
      rw [h0, MultiIndex.degree_zero] at hdeg; omega
    let α' : MultiIndex d := α - Pi.single i 1
    let α'' : MultiIndex d := Pi.single i 1 + α'
    have hα_eq : α'' = α := by
      ext j; by_cases hji : j = i
      · subst hji; simp only [α'', α', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
      · simp [α'', α', hji]
    have hdeg' : MultiIndex.degree α' = n := by
      have h1 := congrArg MultiIndex.degree hα_eq
      dsimp [α''] at h1; rw [MultiIndex.degree_add, MultiIndex.degree_single] at h1; omega
    rw [← hα_eq]
    dsimp [α'']
    rw [partialDerivVec_single_add i α' (MultiIndex.contDiff_monomial γ).contDiffAt]
    have hfun : partialDerivVec 𝕜 α' (fun y : Fin d → 𝕜 ↦ MultiIndex.monomial y γ) =
        fun y ↦ ((∏ j : Fin d, Nat.descFactorial (γ j) (α' j) : ℕ) : 𝕜) *
          MultiIndex.monomial y (γ - α') := funext (partialDerivVec_monomial n α' γ hdeg')
    rw [hfun,
      fderiv_const_mul ((MultiIndex.contDiff_monomial (γ - α')).differentiable one_ne_zero x),
      smul_apply, smul_eq_mul, fderiv_monomial_single i (γ - α') x]
    change _ = ((∏ j : Fin d, Nat.descFactorial (γ j) (α'' j) : ℕ) : 𝕜) *
      MultiIndex.monomial x (γ - α'')
    by_cases hlt : α' i < γ i
    · have hsub : γ - α' - Pi.single i 1 = γ - α'' := by
        ext j; simp [α'', Pi.sub_apply]; omega
      rw [hsub, ← mul_assoc]; congr 1; norm_cast; congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hdesc : Nat.descFactorial (γ i) (α' i) * (γ - α') i =
          Nat.descFactorial (γ i) (α'' i) := by
        simp only [α'', Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
        rw [Nat.add_comm 1 (α' i), Nat.descFactorial_succ, mul_comm]
      have herase : (∏ j ∈ Finset.univ.erase i, Nat.descFactorial (γ j) (α' j)) =
          ∏ j ∈ Finset.univ.erase i, Nat.descFactorial (γ j) (α'' j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [α'', Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase, ← hdesc]; ring
    · have hdiff0 : (γ - α') i = 0 := by simp; omega
      have hprod0 : (∏ j : Fin d, Nat.descFactorial (γ j) (α'' j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (Nat.descFactorial_of_lt (by simp [α'']; omega))
      rw [hdiff0, hprod0]; simp

private lemma partialDerivVec_monomial_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {d : ℕ} (α γ : MultiIndex d) :
    partialDerivVec 𝕜 α (fun y : Fin d → 𝕜 ↦ MultiIndex.monomial y γ) 0 =
      if α = γ then (α.factorial : 𝕜) else 0 := by
  rw [partialDerivVec_monomial (MultiIndex.degree α) α γ rfl 0]
  by_cases heq : α = γ
  · subst heq; rw [show α - α = 0 from funext fun j ↦ Nat.sub_self (α j)]
    simp [MultiIndex.factorial_def, Nat.descFactorial_self]
  · simp only [heq, ↓reduceIte, MultiIndex.monomial_zero_left]
    by_cases hle : α ≤ γ
    · have hsub0 : γ - α ≠ 0 := fun h0 ↦ heq (funext fun j ↦ by
        have h1 : γ j - α j = 0 := congr_fun h0 j; have h2 : α j ≤ γ j := hle j; omega)
      simp [hsub0]
    · rw [MultiIndex.le_iff] at hle; push Not at hle; obtain ⟨j, hj⟩ := hle
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Nat.descFactorial_of_lt hj)]; simp

private lemma partialDerivVec_finset_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin d → 𝕜) → 𝕜)
    (x : Fin d → 𝕜) (α : MultiIndex d) (hf : ∀ i ∈ s, ContDiffAt 𝕜 α.degree (f i) x) :
    partialDerivVec 𝕜 α (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDerivVec 𝕜 α (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => have h0 : (fun _ : Fin d → 𝕜 ↦ (0 : 𝕜)) = 0 := rfl; simp [h0]
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hsum, partialDerivVec_add (hf a (Finset.mem_insert_self a s))
      (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Coordinate partial derivatives of `homogPartReal β p` at the origin $0 \in \mathbb{R}^4$:
$\partial^\alpha b_p(0) = \alpha! \, \beta(\alpha)$ when $|\alpha| = p$, and $0$ otherwise. -/
@[simp, grind =]
theorem partialDerivVec_homogPartReal_zero (β : MultiIndex 4 → ℝ) (p : ℕ) (α : MultiIndex 4) :
    partialDerivVec ℝ α (homogPartReal β p) 0 =
      if α.degree = p then (α.factorial : ℝ) * β α else 0 := by
  rw [show homogPartReal β p = fun y ↦ ∑ m ∈ multiIndexDegFinset p, β m * MultiIndex.monomial y m
      from funext fun y ↦ homogPartReal_def β p y,
    partialDerivVec_finset_sum _ _ _ _ fun m _ ↦
      (contDiff_const.mul (MultiIndex.contDiff_monomial m)).contDiffAt]
  have hterm (m : MultiIndex 4) :
      partialDerivVec ℝ α (fun y ↦ β m * MultiIndex.monomial y m) 0 =
        if α = m then (α.factorial : ℝ) * β α else 0 := by
    rw [show (fun y : Fin 4 → ℝ ↦ β m * MultiIndex.monomial y m) =
        β m • fun y : Fin 4 → ℝ ↦ MultiIndex.monomial y m from rfl,
      partialDerivVec_smul (β m) (MultiIndex.contDiff_monomial m).contDiffAt,
      partialDerivVec_monomial_zero]
    split_ifs with h <;> simp [h, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  by_cases hdeg : α.degree = p
  · simp only [hdeg, ↓reduceIte]
    rw [Finset.sum_eq_single α (fun _ _ hm ↦ by simp [hm.symm])
      (fun hmem ↦ absurd (mem_multiIndexDegFinset_iff.mpr hdeg) hmem)]; simp
  · simp only [hdeg, ↓reduceIte]
    exact Finset.sum_eq_zero fun m hm ↦ by
      simp [show α ≠ m from fun h ↦ hdeg (h ▸ mem_multiIndexDegFinset_iff.mp hm)]

/-- Coordinate partial derivatives of `homogPart β p` at the origin $0 \in \mathbb{C}^4$:
$\partial^\alpha b_p(0) = \alpha! \, \beta(\alpha)$ when $|\alpha| = p$, and $0$ otherwise. -/
@[simp, grind =]
theorem partialDerivVec_homogPart_zero (β : MultiIndex 4 → ℝ) (p : ℕ) (α : MultiIndex 4) :
    partialDerivVec ℂ α (homogPart β p) 0 =
      if α.degree = p then (α.factorial : ℂ) * (β α : ℂ) else 0 := by
  have hcplx (r : ℝ) : cplxEmbed ℝ r = (r : ℂ) := by simp [cplxEmbed_apply]
  have hre : ∀ᶠ y in 𝓝 (0 : Fin 4 → ℝ),
      homogPart β p (ofRealPi y) = cplxEmbed ℝ (homogPartReal β p y) :=
    Filter.Eventually.of_forall fun y ↦ by rw [homogPart_ofRealPi, hcplx]
  rw [(ofRealPi_zero (d := 4)).symm,
    partialDerivVec_eq_ofReal (analyticAt_homogPart β p (ofRealPi (0 : Fin 4 → ℝ))) hre α,
    partialDerivVec_homogPartReal_zero]
  split_ifs <;> simp [hcplx]

end HypothesisAndHomog

/-! ### Complete Homogeneous Polynomials, Norms, Parameters, and Majorants -/

section NormsParamsAndMajorants

/-- Bridge identifying `Finset.completeHomog (Finset.univ : Finset (Fin 4))` with the sum over
`multiIndexDegFinset p` of `MultiIndex.monomial`. -/
theorem completeHomog_univ_eq_sum_multiIndexDegFinset {R : Type*} [CommSemiring R]
    (y : Fin 4 → R) (p : ℕ) :
    Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p =
      ∑ m ∈ multiIndexDegFinset p, MultiIndex.monomial y m := by
  rw [Finset.completeHomog_def, multiIndexDegFinset_def,
    ← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple, ← Finset.map_sym_eq_piAntidiag,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MultiIndex.monomial_def, Finset.prod_multiset_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha), pow_zero]

/-- Nonnegativity of `Finset.completeHomog Finset.univ y p` when all coordinates of `y` are
nonnegative. -/
theorem completeHomog_univ_nonneg {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) (p : ℕ) :
    0 ≤ Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p := by
  rw [completeHomog_univ_eq_sum_multiIndexDegFinset]
  exact Finset.sum_nonneg fun m _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hy i) (m i)

/-- Scalar homogeneity of `Finset.completeHomog Finset.univ`: $h_p(s y) = s^p h_p(y)$. -/
theorem completeHomog_univ_smul (s : ℝ) (y : Fin 4 → ℝ) (p : ℕ) :
    Finset.completeHomog (Finset.univ : Finset (Fin 4)) (s • y) p =
      s ^ p * Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p := by
  simp only [completeHomog_univ_eq_sum_multiIndexDegFinset, MultiIndex.monomial_smul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [mem_multiIndexDegFinset_iff.mp hm]

/-- The $\ell^1$ norm $\|z\|_1 = \sum_{i=0}^{3} \|z_i\|$ on $\mathbb{K}^4$. -/
def l1Norm {𝕜 : Type*} [NormedField 𝕜] (z : Fin 4 → 𝕜) : ℝ := ∑ i : Fin 4, ‖z i‖

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {𝕜 : Type*} [NormedField 𝕜] (z : Fin 4 → 𝕜) :
    l1Norm z = ∑ i : Fin 4, ‖z i‖ := rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {𝕜 : Type*} [NormedField 𝕜] (z : Fin 4 → 𝕜) : 0 ≤ l1Norm z :=
  Finset.sum_nonneg fun i _ ↦ norm_nonneg (z i)

/-- At $0 \in \mathbb{K}^4$, `l1Norm 0 = 0`. -/
@[simp, grind =]
theorem l1Norm_zero {𝕜 : Type*} [NormedField 𝕜] : l1Norm (0 : Fin 4 → 𝕜) = 0 := by
  simp [l1Norm_def]

/-- Homogeneity of `l1Norm`: $\|s z\|_1 = \|s\| \|z\|_1$. -/
theorem l1Norm_smul {𝕜 : Type*} [NormedField 𝕜] (s : 𝕜) (z : Fin 4 → 𝕜) :
    l1Norm (s • z) = ‖s‖ * l1Norm z := by simp [l1Norm_def, Finset.mul_sum]

/-- Restriction of `l1Norm` along `ofRealPi` agrees with `l1Norm` on $\mathbb{R}^4$. -/
@[simp, grind =]
theorem l1Norm_ofRealPi (c : Fin 4 → ℝ) : l1Norm (ofRealPi c) = l1Norm c := by simp [l1Norm_def]

/-- Comparison $\|z\|_\infty \le \|z\|_1$ on $\mathbb{K}^4$. -/
theorem norm_le_l1Norm {𝕜 : Type*} [NormedField 𝕜] (z : Fin 4 → 𝕜) : ‖z‖ ≤ l1Norm z :=
  (pi_norm_le_iff_of_nonneg (l1Norm_nonneg z)).mpr fun i ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j)) (Finset.mem_univ i)

/-- Comparison $\|z\|_1 \le 4 \|z\|_\infty$ on $\mathbb{K}^4$. -/
theorem l1Norm_le_four_mul_norm {𝕜 : Type*} [NormedField 𝕜] (z : Fin 4 → 𝕜) :
    l1Norm z ≤ 4 * ‖z‖ :=
  (Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm z i).trans_eq (by simp)

/-- The Euclidean ($\ell^2$) norm $\|\mathbf{c}\|_2 = \sqrt{\sum_{i=0}^{3} c_i^2}$ on
$\mathbb{R}^4$. -/
noncomputable def l2Norm (c : Fin 4 → ℝ) : ℝ := Real.sqrt (∑ i : Fin 4, c i ^ 2)

/-- Definitional unfolding of `l2Norm`. -/
theorem l2Norm_def (c : Fin 4 → ℝ) : l2Norm c = Real.sqrt (∑ i : Fin 4, c i ^ 2) := rfl

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg (c : Fin 4 → ℝ) : 0 ≤ l2Norm c := Real.sqrt_nonneg _

/-- At $0 \in \mathbb{R}^4$, `l2Norm 0 = 0`. -/
@[simp, grind =]
theorem l2Norm_zero : l2Norm 0 = 0 := by simp [l2Norm_def]

/-- Homogeneity of `l2Norm`: $\|s \mathbf{c}\|_2 = |s| \|\mathbf{c}\|_2$. -/
theorem l2Norm_smul (s : ℝ) (c : Fin 4 → ℝ) : l2Norm (s • c) = |s| * l2Norm c := by
  rw [l2Norm_def, l2Norm_def, show (∑ i : Fin 4, (s • c) i ^ 2) = s ^ 2 * ∑ i : Fin 4, c i ^ 2
    by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum],
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]

/-- Comparison $\|\mathbf{c}\|_\infty \le \|\mathbf{c}\|_2$ on $\mathbb{R}^4$. -/
theorem norm_le_l2Norm (c : Fin 4 → ℝ) : ‖c‖ ≤ l2Norm c := by
  rw [pi_norm_le_iff_of_nonneg (l2Norm_nonneg c)]
  intro i; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ i))

/-- Comparison $\|\mathbf{c}\|_2 \le 2 \|\mathbf{c}\|_\infty$ on $\mathbb{R}^4$. -/
theorem l2Norm_le_two_mul_norm (c : Fin 4 → ℝ) : l2Norm c ≤ 2 * ‖c‖ := by
  rw [l2Norm_def]
  have hsum : (∑ i : Fin 4, c i ^ 2) ≤ (2 * ‖c‖) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg (c i))
        (norm_le_pi_norm c i) 2).trans_eq (by simp; ring)
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Comparison $\|\mathbf{c}\|_2 \le \|\mathbf{c}\|_1$ on $\mathbb{R}^4$. -/
theorem l2Norm_le_l1Norm (c : Fin 4 → ℝ) : l2Norm c ≤ l1Norm c := by
  rw [l2Norm_def, ← Real.sqrt_sq (l1Norm_nonneg c)]
  refine Real.sqrt_le_sqrt ?_
  simpa [l1Norm_def, Real.norm_eq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin 4 ↦ ‖c i‖)
      (fun i _ ↦ norm_nonneg (c i))

/-- Cauchy--Schwarz comparison $\|\mathbf{c}\|_1 \le 2 \|\mathbf{c}\|_2$ on $\mathbb{R}^4$. -/
theorem l1Norm_le_two_mul_l2Norm (c : Fin 4 → ℝ) : l1Norm c ≤ 2 * l2Norm c := by
  rw [← Real.sqrt_sq (l1Norm_nonneg c), l2Norm_def,
    show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
    ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  simp only [l1Norm_def, Fin.sum_univ_four, Real.norm_eq_abs]
  nlinarith [sq_abs (c 0), sq_abs (c 1), sq_abs (c 2), sq_abs (c 3),
    sq_nonneg (|c 0| - |c 1|), sq_nonneg (|c 0| - |c 2|), sq_nonneg (|c 0| - |c 3|),
    sq_nonneg (|c 1| - |c 2|), sq_nonneg (|c 1| - |c 3|), sq_nonneg (|c 2| - |c 3|)]

/-- Admissible parameter pairs $(k, \vartheta)$ with $k \ge 1$, $\vartheta \in (0, 1)$, and
$(1 + \frac{1}{32k}) 2^{1/(2k)} \vartheta < 1$. -/
@[ext]
structure AdmissibleParams where
  /-- Integer summation order $k \ge 1$. -/
  k : ℕ
  /-- Exponential rate parameter $\vartheta \in (0, 1)$. -/
  θ : ℝ
  hk : 1 ≤ k
  hθ₀ : 0 < θ
  hθ₁ : θ < 1
  hadm : (1 + 1 / (32 * (k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1

namespace AdmissibleParams

/-- The auxiliary parameter $\vartheta^* := (1 + \frac{1}{32k}) 2^{1/(2k)} \vartheta$. -/
noncomputable def thetaStar (p : AdmissibleParams) : ℝ :=
  (1 + 1 / (32 * (p.k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) * p.θ

/-- Definitional unfolding of `AdmissibleParams.thetaStar`. -/
theorem thetaStar_def (p : AdmissibleParams) :
    p.thetaStar = (1 + 1 / (32 * (p.k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) * p.θ := rfl

/-- Strict upper bound $\vartheta^* < 1$ for admissible parameters. -/
theorem thetaStar_lt_one (p : AdmissibleParams) : p.thetaStar < 1 := p.hadm

/-- The effective exponential rate $\vartheta_k := \vartheta \, 4^{-1/(2k)}$. -/
noncomputable def thetaK (p : AdmissibleParams) : ℝ :=
  p.θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (p.k : ℝ)))

/-- Definitional unfolding of `AdmissibleParams.thetaK`. -/
theorem thetaK_def (p : AdmissibleParams) :
    p.thetaK = p.θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (p.k : ℝ))) := rfl

/-- Positivity $\vartheta_k > 0$ for admissible parameters. -/
theorem thetaK_pos (p : AdmissibleParams) : 0 < p.thetaK := by
  rw [thetaK_def]; exact mul_pos p.hθ₀ (Real.rpow_pos_of_pos (by norm_num) _)

/-- Strict bound $\vartheta_k < \vartheta$ for admissible parameters. -/
theorem thetaK_lt_theta (p : AdmissibleParams) : p.thetaK < p.θ := by
  rw [thetaK_def]
  have hk_pos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.hk
  simpa using mul_lt_mul_of_pos_left (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))) p.hθ₀

/-- Strict bound $\vartheta_k < 1$ for admissible parameters. -/
theorem thetaK_lt_one (p : AdmissibleParams) : p.thetaK < 1 := p.thetaK_lt_theta.trans p.hθ₁

/-- Comparison $\vartheta \le \vartheta^*$ for admissible parameters. -/
theorem theta_le_thetaStar (p : AdmissibleParams) : p.θ ≤ p.thetaStar := by
  rw [thetaStar_def]
  have hk_nn : (0 : ℝ) ≤ p.k := Nat.cast_nonneg p.k
  have h1 : (1 : ℝ) ≤ 1 + 1 / (32 * (p.k : ℝ)) := by
    linarith [one_div_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hk_nn)]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) := Real.one_le_rpow (by norm_num)
    (one_div_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk_nn))
  have h12 : (1 : ℝ) ≤ (1 + 1 / (32 * (p.k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) := by
    nlinarith
  nlinarith [p.hθ₀]

/-- Concrete admissible parameter witness $(k, \vartheta) = (1, 1/2)$. -/
noncomputable def default : AdmissibleParams where
  k := 1
  θ := 1 / 2
  hk := le_rfl
  hθ₀ := by norm_num
  hθ₁ := by norm_num
  hadm := by
    rw [show (2 : ℝ) ^ (1 / (2 * ((1 : ℕ) : ℝ))) = Real.sqrt 2 by
      rw [Real.sqrt_eq_rpow]; norm_num]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

@[simp, grind =] theorem default_k : default.k = 1 := rfl
@[simp, grind =] theorem default_θ : default.θ = 1 / 2 := rfl

end AdmissibleParams

export AdmissibleParams
  (thetaStar thetaStar_def thetaStar_lt_one thetaK thetaK_def thetaK_pos thetaK_lt_theta
    thetaK_lt_one theta_le_thetaStar)

/-- For every $\eta < 1$, there exists an admissible parameter pair $p$ with
$\eta < \vartheta_k$. -/
theorem exists_admissibleParams_thetaK_gt {η : ℝ} (hη : η < 1) :
    ∃ p : AdmissibleParams, η < p.thetaK := by
  rcases le_or_gt η 0 with hη₀ | hη₀
  · exact ⟨AdmissibleParams.default, hη₀.trans_lt AdmissibleParams.default.thetaK_pos⟩
  · let M : ℕ → ℝ := fun k ↦ (1 + 1 / (32 * (k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (k : ℝ)))
    let F : ℕ → ℝ := fun k ↦ η * (4 : ℝ) ^ (1 / (2 * (k : ℝ))) * M k
    have hinv2 : Filter.Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have hinv32 : Filter.Tendsto (fun k : ℕ ↦ 1 / (32 * (k : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have hrpow2 : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (1 / (2 * (k : ℝ))))
        Filter.atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hinv2
    have hrpow4 : Filter.Tendsto (fun k : ℕ ↦ (4 : ℝ) ^ (1 / (2 * (k : ℝ))))
        Filter.atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (by norm_num : (4 : ℝ) ≠ 0)).tendsto.comp hinv2
    have hM_lim : Filter.Tendsto M Filter.atTop (nhds 1) := by
      simpa [M] using (tendsto_const_nhds.add hinv32).mul hrpow2
    have hF_lim : Filter.Tendsto F Filter.atTop (nhds η) := by
      simpa [F] using (tendsto_const_nhds.mul hrpow4).mul hM_lim
    obtain ⟨k, hk1, hFk⟩ :=
      ((Filter.eventually_ge_atTop 1).and (hF_lim.eventually_lt_const hη)).exists
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have ha1 : (1 : ℝ) < 1 + 1 / (32 * (k : ℝ)) :=
      lt_add_of_pos_right 1 (one_div_pos.mpr (mul_pos (by norm_num) hk_pos))
    have hb1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (2 * (k : ℝ))) :=
      Real.one_le_rpow (by norm_num) (one_div_nonneg.mpr (mul_nonneg (by norm_num) hk_pos.le))
    have hM1 : 1 < M k := by dsimp [M]; nlinarith
    have hM_pos : 0 < M k := zero_lt_one.trans hM1
    let a : ℝ := η * (4 : ℝ) ^ (1 / (2 * (k : ℝ)))
    have ha_pos : 0 < a := mul_pos hη₀ (Real.rpow_pos_of_pos (by norm_num) _)
    have ha_lt : a < 1 / M k := (lt_div_iff₀ hM_pos).mpr hFk
    let θ : ℝ := (a + 1 / M k) / 2
    have hθ_gt_a : a < θ := by dsimp [θ]; linarith
    have hθ_lt_inv : θ < 1 / M k := by dsimp [θ]; linarith
    refine ⟨⟨k, θ, hk1, ha_pos.trans hθ_gt_a, hθ_lt_inv.trans ((div_lt_one hM_pos).mpr hM1),
      by rw [mul_comm]; exact (lt_div_iff₀ hM_pos).mp hθ_lt_inv⟩, ?_⟩
    rw [AdmissibleParams.thetaK_def]
    have hprod4 : (4 : ℝ) ^ (1 / (2 * (k : ℝ))) * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) = 1 := by
      rw [← Real.rpow_add (by norm_num),
        show 1 / (2 * (k : ℝ)) + -(1 : ℝ) / (2 * (k : ℝ)) = 0 by ring, Real.rpow_zero]
    calc
      η = a * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) := by
        dsimp [a]; rw [mul_assoc, hprod4, mul_one]
      _ < θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) :=
        mul_lt_mul_of_pos_right hθ_gt_a (Real.rpow_pos_of_pos (by norm_num) _)

/-- The majorant function $\Lambda(t) = \frac{1 + 4t + t^2}{(1 - t)^4}$. -/
noncomputable def lambdaMajorant (t : ℝ) : ℝ := (1 + 4 * t + t ^ 2) / (1 - t) ^ 4

/-- Definitional unfolding of `lambdaMajorant`. -/
theorem lambdaMajorant_def (t : ℝ) :
    lambdaMajorant t = (1 + 4 * t + t ^ 2) / (1 - t) ^ 4 := rfl

/-- Evaluation `lambdaMajorant 0 = 1`. -/
@[simp, grind =]
theorem lambdaMajorant_zero : lambdaMajorant 0 = 1 := by norm_num [lambdaMajorant_def]

/-- Strict positivity of `lambdaMajorant t` on $[0, 1)$. -/
theorem lambdaMajorant_pos {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) : 0 < lambdaMajorant t := by
  rw [lambdaMajorant_def]; have h1t : 0 < 1 - t := sub_pos.mpr ht₁; positivity

/-- Nonnegativity of `lambdaMajorant t` on $[0, 1)$. -/
theorem lambdaMajorant_nonneg {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) : 0 ≤ lambdaMajorant t :=
  (lambdaMajorant_pos ht₀ ht₁).le

/-- Monotonicity of `lambdaMajorant` on $[0, 1)$. -/
theorem lambdaMajorant_mono {s t : ℝ} (hs₀ : 0 ≤ s) (hst : s ≤ t) (ht₁ : t < 1) :
    lambdaMajorant s ≤ lambdaMajorant t := by
  rw [lambdaMajorant_def, lambdaMajorant_def, div_eq_mul_inv, div_eq_mul_inv]
  have ht₀ : 0 ≤ t := hs₀.trans hst; have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  exact mul_le_mul (by nlinarith)
    (inv_anti₀ (pow_pos h1t 4) (pow_le_pow_left₀ h1t.le (sub_le_sub_left hst 1) 4))
    (by positivity) (by positivity)

/-- The majorant function $G(t) = 4 \big((1 - t)^{-5} - 1\big)$. -/
noncomputable def gMajorant (t : ℝ) : ℝ := 4 * ((1 - t)⁻¹ ^ 5 - 1)

/-- Definitional unfolding of `gMajorant`. -/
theorem gMajorant_def (t : ℝ) : gMajorant t = 4 * ((1 - t)⁻¹ ^ 5 - 1) := rfl

/-- Evaluation `gMajorant 0 = 0`. -/
@[simp, grind =]
theorem gMajorant_zero : gMajorant 0 = 0 := by norm_num [gMajorant_def]

/-- Nonnegativity of `gMajorant t` on $[0, 1)$. -/
theorem gMajorant_nonneg {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) : 0 ≤ gMajorant t := by
  rw [gMajorant_def]
  linarith [one_le_pow₀ ((one_le_inv₀ (sub_pos.mpr ht₁)).mpr (sub_le_self 1 ht₀)) (n := 5)]

/-- Strict positivity of `gMajorant t` on $(0, 1)$. -/
theorem gMajorant_pos {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) : 0 < gMajorant t := by
  rw [gMajorant_def]
  linarith [one_lt_pow₀ ((one_lt_inv₀ (sub_pos.mpr ht₁)).mpr (sub_lt_self 1 ht₀))
    (by decide : 5 ≠ 0)]

/-- Monotonicity of `gMajorant` on $[0, 1)$. -/
theorem gMajorant_mono {s t : ℝ} (_ : 0 ≤ s) (hst : s ≤ t) (ht₁ : t < 1) :
    gMajorant s ≤ gMajorant t := by
  rw [gMajorant_def, gMajorant_def]
  have h1s : 0 < 1 - s := sub_pos.mpr (hst.trans_lt ht₁)
  linarith [pow_le_pow_left₀ (inv_nonneg.mpr h1s.le)
    (inv_anti₀ (sub_pos.mpr ht₁) (sub_le_sub_left hst 1)) 5]

end NormsParamsAndMajorants

/-! ### Multi-Index Counting, Homogeneous Part Bounds, and Tail Lemma -/

section CombinatoricsAndBounds

/-- The number of $4$-dimensional multi-indices of total degree $p$ is $\binom{p+3}{3}$. -/
@[simp, grind =]
theorem card_multiIndexDegFinset (p : ℕ) :
    (multiIndexDegFinset p).card = Nat.choose (p + 3) 3 := by
  have huniv : (Finset.univ : Finset (Fin 4)).sym p = Finset.univ := by ext x; simp
  rw [multiIndexDegFinset_def, ← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple,
    ← Finset.map_sym_eq_piAntidiag, Finset.card_map, huniv, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin, show 4 + p - 1 = p + 3 by omega,
    Nat.choose_symm_add]

/-- Specialization of `Finset.completeHomog Finset.univ` at $1 \in \mathbb{R}^4$:
$h_p(1, 1, 1, 1) = \binom{p+3}{3}$. -/
theorem completeHomog_univ_one (p : ℕ) :
    Finset.completeHomog (Finset.univ : Finset (Fin 4)) (1 : Fin 4 → ℝ) p =
      (Nat.choose (p + 3) 3 : ℝ) := by
  simp [completeHomog_univ_eq_sum_multiIndexDegFinset]

/-- Generating function identity $\sum_{p \ge 0} h_p(y) s^p = \prod_{i=0}^{3} (1 - y_i s)^{-1}$
for $y \in [0, \infty)^4$, $s \ge 0$, and $\|y\|_\infty s < 1$. -/
theorem hasSum_completeHomog_mul_pow {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i)
    {s : ℝ} (hs₀ : 0 ≤ s) (hys : ‖y‖ * s < 1) :
    HasSum (fun p : ℕ ↦ Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p * s ^ p)
      (∏ i : Fin 4, (1 - y i * s)⁻¹) := by
  have hcoord (i : Fin 4) : ‖y i * s‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (hy i) hs₀)]
    exact (mul_le_mul_of_nonneg_right ((le_abs_self (y i)).trans (norm_le_pi_norm y i))
      hs₀).trans_lt hys
  let F₀ : (Fin 4 → ℕ) → ℝ := fun α ↦ ∏ i : Fin 4, (y i * s) ^ α i
  have hprod : HasSum F₀ (∏ i : Fin 4, (1 - y i * s)⁻¹) :=
    TauCeti.hasSum_prod_geometric_of_norm_lt_one hcoord
  let e : (Fin 4 → ℕ) ≃ (Σ p : ℕ, multiIndexDegFinset p) :=
    (Nat.sigmaAntidiagonalTupleEquivTuple 4).symm
  have hprod' : HasSum (fun x : Σ p : ℕ, multiIndexDegFinset p ↦
      ∏ i : Fin 4, (y i * s) ^ x.2.1 i) (∏ i : Fin 4, (1 - y i * s)⁻¹) :=
    ((e.symm.hasSum_iff (f := F₀)).mpr hprod).congr_fun fun _ ↦ rfl
  refine (hprod'.sigma fun p ↦ hasSum_fintype _).congr_fun fun p ↦ ?_
  rw [Finset.sum_coe_sort (multiIndexDegFinset p) (fun m : MultiIndex 4 ↦
    ∏ i : Fin 4, (y i * s) ^ m i), completeHomog_univ_eq_sum_multiIndexDegFinset, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MultiIndex.monomial_def, ← mem_multiIndexDegFinset_iff.mp hm, MultiIndex.degree_def,
    ← Finset.prod_pow_eq_pow_sum Finset.univ m s, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (mul_pow (y i) s (m i)).symm

/-- Generating function identity for $h_p(y)$ when $y \neq 0$ and $0 \le s < 1 / \|y\|_\infty$. -/
theorem hasSum_completeHomog_mul_pow_of_ne_zero {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hy0 : y ≠ 0) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1 / ‖y‖) :
    HasSum (fun p : ℕ ↦ Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p * s ^ p)
      (∏ i : Fin 4, (1 - y i * s)⁻¹) := by
  rw [lt_div_iff₀' (norm_pos_iff.mpr hy0)] at hs; exact hasSum_completeHomog_mul_pow hy hs₀ hs

/-- Generating function identity $\sum_{p \ge 0} \binom{p+3}{3} s^p = (1 - s)^{-4}$ for
$0 \le s < 1$. -/
theorem hasSum_choose_add_three_mul_pow {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1) :
    HasSum (fun p : ℕ ↦ (Nat.choose (p + 3) 3 : ℝ) * s ^ p) ((1 - s)⁻¹ ^ 4) := by
  simpa [completeHomog_univ_one] using
    hasSum_completeHomog_mul_pow (y := (1 : Fin 4 → ℝ)) (fun _ ↦ zero_le_one)
      hs₀ (by simpa using hs₁)

/-- Lower bound $\|y\|_\infty^p \le h_p(y)$ for $y \in [0, \infty)^4$. -/
theorem norm_pow_le_completeHomog {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) (p : ℕ) :
    ‖y‖ ^ p ≤ Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin 4 ↦ ‖y i‖₊)
  have hnorm : ‖y‖ = y i₀ := by
    rw [Pi.norm_def, congrArg NNReal.toReal hi₀, coe_nnNorm, Real.norm_of_nonneg (hy i₀)]
  rw [hnorm, completeHomog_univ_eq_sum_multiIndexDegFinset, ← MultiIndex.monomial_single y i₀ p]
  exact Finset.single_le_sum (f := fun m : MultiIndex 4 ↦ MultiIndex.monomial y m)
    (fun m _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hy i) _)
    (mem_multiIndexDegFinset_iff.mpr (MultiIndex.degree_single i₀ p))

/-- Upper bound $h_p(y) \le \binom{p+3}{3} \|y\|_\infty^p$ for $y \in [0, \infty)^4$. -/
theorem completeHomog_le_choose_mul_norm_pow {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) (p : ℕ) :
    Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p ≤
      (Nat.choose (p + 3) 3 : ℝ) * ‖y‖ ^ p := by
  rw [completeHomog_univ_eq_sum_multiIndexDegFinset]
  calc
    ∑ m ∈ multiIndexDegFinset p, MultiIndex.monomial y m
        ≤ ∑ _ ∈ multiIndexDegFinset p, ‖y‖ ^ p := by
          refine Finset.sum_le_sum fun m hm ↦ ?_; rw [MultiIndex.monomial_def]
          calc
            ∏ i : Fin 4, y i ^ m i ≤ ∏ i : Fin 4, ‖y‖ ^ m i :=
              Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hy i) _) fun i _ ↦
                pow_le_pow_left₀ (hy i) ((le_abs_self (y i)).trans (norm_le_pi_norm y i)) _
            _ = ‖y‖ ^ (∑ i : Fin 4, m i) := Finset.prod_pow_eq_pow_sum Finset.univ m ‖y‖
            _ = ‖y‖ ^ p := by rw [← MultiIndex.degree_def, mem_multiIndexDegFinset_iff.mp hm]
    _ = (Nat.choose (p + 3) 3 : ℝ) * ‖y‖ ^ p := by
          rw [Finset.sum_const, card_multiIndexDegFinset, nsmul_eq_mul]

/-- Upper bound $h_p(y) \le \|y\|_1^p$ for $y \in [0, \infty)^4$. -/
theorem completeHomog_le_l1Norm_pow {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) (p : ℕ) :
    Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p ≤ l1Norm y ^ p := by
  have hl1 : l1Norm y = ∑ i : Fin 4, y i := by simp [l1Norm_def, Real.norm_of_nonneg (hy _)]
  rw [hl1]
  induction p with
  | zero => simp
  | succ p ih =>
    let φ : Fin 4 × MultiIndex 4 → MultiIndex 4 := fun x ↦ Pi.single x.1 1 + x.2
    have hsub : multiIndexDegFinset (p + 1) ⊆
        (Finset.univ ×ˢ multiIndexDegFinset p).image φ := by
      intro m hm
      have hdeg : MultiIndex.degree m = p + 1 := mem_multiIndexDegFinset_iff.mp hm
      obtain ⟨i, _⟩ : ∃ i : Fin 4, m i ≠ 0 := Function.ne_iff.mp (fun h ↦ by
        have h0 : MultiIndex.degree m = 0 := by rw [h]; exact MultiIndex.degree_zero
        omega)
      let m' : MultiIndex 4 := m - Pi.single i 1
      have hm_eq : φ (i, m') = m := by
        ext j; by_cases hj : j = i
        · subst hj; simp only [φ, m', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
        · simp [φ, m', hj]
      have hdeg' : MultiIndex.degree m' = p := by
        have h1 := congrArg MultiIndex.degree hm_eq
        dsimp [φ] at h1; rw [MultiIndex.degree_add, MultiIndex.degree_single] at h1; omega
      exact Finset.mem_image.mpr
        ⟨(i, m'), Finset.mem_product.mpr ⟨Finset.mem_univ i, mem_multiIndexDegFinset_iff.mpr hdeg'⟩,
          hm_eq⟩
    have hnn : ∀ m : MultiIndex 4, 0 ≤ MultiIndex.monomial y m :=
      fun m ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hy i) _
    calc
      Finset.completeHomog (Finset.univ : Finset (Fin 4)) y (p + 1)
          = ∑ m ∈ multiIndexDegFinset (p + 1), MultiIndex.monomial y m :=
          completeHomog_univ_eq_sum_multiIndexDegFinset y (p + 1)
      _ ≤ ∑ m ∈ (Finset.univ ×ˢ multiIndexDegFinset p).image φ, MultiIndex.monomial y m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hnn m
      _ ≤ ∑ x ∈ Finset.univ ×ˢ multiIndexDegFinset p, MultiIndex.monomial y (φ x) :=
          Finset.sum_image_le_of_nonneg (f := fun m : MultiIndex 4 ↦ MultiIndex.monomial y m)
            (fun m _ ↦ hnn m)
      _ = (∑ i : Fin 4, y i) * Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p := by
          rw [Finset.sum_product, completeHomog_univ_eq_sum_multiIndexDegFinset, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by simp [φ, MultiIndex.monomial_add_right]
      _ ≤ (∑ i : Fin 4, y i) * (∑ i : Fin 4, y i) ^ p :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun i _ ↦ hy i)
      _ = (∑ i : Fin 4, y i) ^ (p + 1) := by ring

/-- Combined upper bound $h_p(y) \le \min\big\{\binom{p+3}{3}\|y\|_\infty^p, \|y\|_1^p\big\}$ for
$y \in [0, \infty)^4$. -/
theorem completeHomog_le_min {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) (p : ℕ) :
    Finset.completeHomog (Finset.univ : Finset (Fin 4)) y p ≤
      min ((Nat.choose (p + 3) 3 : ℝ) * ‖y‖ ^ p) (l1Norm y ^ p) :=
  le_min (completeHomog_le_choose_mul_norm_pow hy p) (completeHomog_le_l1Norm_pow hy p)

/-- Bound $\|b_p(\mathbf{z})\| \le (p-1)! \, C^{p-1} h_p(|\mathbf{z}|)$ under
`IsAdmissibleCoeff C β`. -/
theorem norm_homogPart_le_completeHomog {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) {p : ℕ} (hp : 2 ≤ p) (z : Fin 4 → ℂ) :
    ‖homogPart β p z‖ ≤
      ((p - 1).factorial : ℝ) * C ^ (p - 1) *
        Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ ‖z i‖) p := by
  rw [homogPart_def, completeHomog_univ_eq_sum_multiIndexDegFinset, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hm_deg : MultiIndex.degree m = p := mem_multiIndexDegFinset_iff.mp hm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, MultiIndex.monomial_def, norm_prod]
  simp only [norm_pow]; rw [← MultiIndex.monomial_def (fun i ↦ ‖z i‖) m]
  exact mul_le_mul_of_nonneg_right (by simpa [hm_deg] using hβ m (hm_deg ▸ hp))
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (norm_nonneg (z i)) _)

/-- Nonnegativity of $(p-1)! \, C^{p-1}$ for $p \ge 2$ whenever `IsAdmissibleCoeff C β` holds. -/
theorem adm_factor_nonneg {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) := by
  have hmem : MultiIndex.degree (Pi.single 0 p : MultiIndex 4) = p := MultiIndex.degree_single 0 p
  exact (abs_nonneg _).trans (by simpa [hmem] using hβ (Pi.single 0 p) (hmem ▸ hp))

/-- Bound $\|b_p(\mathbf{z})\| \le (p-1)! \, C^{p-1} \binom{p+3}{3} \|\mathbf{z}\|_\infty^p$. -/
theorem norm_homogPart_le {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) {p : ℕ} (hp : 2 ≤ p) (z : Fin 4 → ℂ) :
    ‖homogPart β p z‖ ≤
      ((p - 1).factorial : ℝ) * C ^ (p - 1) * (Nat.choose (p + 3) 3 : ℝ) * ‖z‖ ^ p := by
  have h1 := norm_homogPart_le_completeHomog hβ hp z
  have h2 := completeHomog_le_choose_mul_norm_pow (fun i ↦ norm_nonneg (z i)) p
  have hnorm : ‖fun i : Fin 4 ↦ ‖z i‖‖ = ‖z‖ := by simp [Pi.norm_def]
  rw [hnorm] at h2
  calc
    ‖homogPart β p z‖
        ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) *
            Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ ‖z i‖) p := h1
    _ ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) * ((Nat.choose (p + 3) 3 : ℝ) * ‖z‖ ^ p) :=
        mul_le_mul_of_nonneg_left h2 (adm_factor_nonneg hβ hp)
    _ = ((p - 1).factorial : ℝ) * C ^ (p - 1) * (Nat.choose (p + 3) 3 : ℝ) * ‖z‖ ^ p := by ring

/-- Bound $\|b_p(\mathbf{z})\| \le (p-1)! \, C^{p-1} \|\mathbf{z}\|_1^p$. -/
theorem norm_homogPart_le_l1Norm {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) {p : ℕ} (hp : 2 ≤ p) (z : Fin 4 → ℂ) :
    ‖homogPart β p z‖ ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) * l1Norm z ^ p := by
  have h1 := norm_homogPart_le_completeHomog hβ hp z
  have h2 := completeHomog_le_l1Norm_pow (fun i ↦ norm_nonneg (z i)) p
  have hl1 : l1Norm (fun i : Fin 4 ↦ ‖z i‖) = l1Norm z := by simp [l1Norm_def]
  rw [hl1] at h2; exact h1.trans (mul_le_mul_of_nonneg_left h2 (adm_factor_nonneg hβ hp))

/-- Real bound $|b_p(\mathbf{c})| \le (p-1)! \, C^{p-1} h_p(|\mathbf{c}|)$. -/
theorem abs_homogPartReal_le_completeHomog {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) {p : ℕ} (hp : 2 ≤ p) (c : Fin 4 → ℝ) :
    |homogPartReal β p c| ≤
      ((p - 1).factorial : ℝ) * C ^ (p - 1) *
        Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ |c i|) p := by
  simpa [homogPart_ofRealPi] using norm_homogPart_le_completeHomog hβ hp (ofRealPi c)

/-- Real bound $|b_p(\mathbf{c})| \le (p-1)! \, C^{p-1} \binom{p+3}{3} \|\mathbf{c}\|_\infty^p$. -/
theorem abs_homogPartReal_le {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) {p : ℕ} (hp : 2 ≤ p) (c : Fin 4 → ℝ) :
    |homogPartReal β p c| ≤
      ((p - 1).factorial : ℝ) * C ^ (p - 1) * (Nat.choose (p + 3) 3 : ℝ) * ‖c‖ ^ p := by
  simpa [homogPart_ofRealPi] using norm_homogPart_le hβ hp (ofRealPi c)

/-- Real bound $|b_p(\mathbf{c})| \le (p-1)! \, C^{p-1} \|\mathbf{c}\|_1^p$. -/
theorem abs_homogPartReal_le_l1Norm {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) {p : ℕ} (hp : 2 ≤ p) (c : Fin 4 → ℝ) :
    |homogPartReal β p c| ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) * l1Norm c ^ p := by
  simpa [homogPart_ofRealPi] using norm_homogPart_le_l1Norm hβ hp (ofRealPi c)

/-- The extremal coefficient family $\beta_{\mathrm{ext}}(\mathbf{m}) =
(|\mathbf{m}| - 1)! \, C^{|\mathbf{m}| - 1}$ attaining all three homogeneous-part bounds. -/
def extremalBeta (C : ℝ) (m : MultiIndex 4) : ℝ :=
  ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1)

/-- Definitional unfolding of `extremalBeta`. -/
theorem extremalBeta_def (C : ℝ) (m : MultiIndex 4) :
    extremalBeta C m = ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) := rfl

/-- `extremalBeta C` is admissible for any $C \ge 0$. -/
theorem isAdmissibleCoeff_extremalBeta {C : ℝ} (hC : 0 ≤ C) :
    IsAdmissibleCoeff C (extremalBeta C) := fun m _ ↦ by
  rw [extremalBeta_def, abs_of_nonneg (by positivity)]

/-- First attainment identity: for $\beta = \beta_{\mathrm{ext}}$ and $z_i = \|z_i\| \ge 0$,
$\|b_p(\mathbf{z})\| = (p-1)! \, C^{p-1} h_p(|\mathbf{z}|)$. -/
theorem norm_homogPart_extremalBeta_of_nonneg {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    {z : Fin 4 → ℂ} (hz : ∀ i, z i = (‖z i‖ : ℂ)) :
    ‖homogPart (extremalBeta C) p z‖ =
      ((p - 1).factorial : ℝ) * C ^ (p - 1) *
        Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ ‖z i‖) p := by
  have heq : homogPart (extremalBeta C) p z =
      ((((p - 1).factorial : ℝ) * C ^ (p - 1) *
        Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ ‖z i‖) p : ℝ) : ℂ) := by
    simp only [homogPart_def, extremalBeta_def, completeHomog_univ_eq_sum_multiIndexDegFinset,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [mem_multiIndexDegFinset_iff.mp hm]
    have hmon : MultiIndex.monomial z m = ((MultiIndex.monomial (fun i ↦ ‖z i‖) m : ℝ) : ℂ) := by
      conv_lhs => enter [1, i]; rw [hz i]
      exact monomial_ofRealPi (fun i ↦ ‖z i‖) m
    rw [hmon]
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity)
    (completeHomog_univ_nonneg (fun i ↦ norm_nonneg (z i)) p))]

/-- Second attainment identity: when in addition $\|z_i\| = \|\mathbf{z}\|_\infty$ for all $i$,
$\|b_p(\mathbf{z})\| = (p-1)! \, C^{p-1} \binom{p+3}{3} \|\mathbf{z}\|_\infty^p$. -/
theorem norm_homogPart_extremalBeta_eq_choose {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    {z : Fin 4 → ℂ} (hz : ∀ i, z i = (‖z i‖ : ℂ)) (heq : ∀ i, ‖z i‖ = ‖z‖) :
    ‖homogPart (extremalBeta C) p z‖ =
      ((p - 1).factorial : ℝ) * C ^ (p - 1) * (Nat.choose (p + 3) 3 : ℝ) * ‖z‖ ^ p := by
  rw [norm_homogPart_extremalBeta_of_nonneg hC p hz]
  have hch : Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ ‖z i‖) p =
      (Nat.choose (p + 3) 3 : ℝ) * ‖z‖ ^ p := by
    have hfun : (fun i : Fin 4 ↦ ‖z i‖) = ‖z‖ • (1 : Fin 4 → ℝ) := by ext i; simp [heq i]
    rw [hfun, completeHomog_univ_smul, completeHomog_univ_one, mul_comm]
  rw [hch]; ring

/-- Third attainment identity: when at most one $z_i$ is nonzero,
$\|b_p(\mathbf{z})\| = (p-1)! \, C^{p-1} \|\mathbf{z}\|_1^p$. -/
theorem norm_homogPart_extremalBeta_single {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    {z : Fin 4 → ℂ} (hsingle : ∃ i₀ : Fin 4, ∀ i ≠ i₀, z i = 0) :
    ‖homogPart (extremalBeta C) p z‖ =
      ((p - 1).factorial : ℝ) * C ^ (p - 1) * l1Norm z ^ p := by
  obtain ⟨i₀, hi₀⟩ := hsingle
  have hl1 : l1Norm z = ‖z i₀‖ := by
    rw [l1Norm_def, Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi₀ i hi])
      (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]
  have hhom : homogPart (extremalBeta C) p z =
      ((((p - 1).factorial : ℝ) * C ^ (p - 1) : ℝ) : ℂ) * z i₀ ^ p := by
    rw [homogPart_def, Finset.sum_eq_single (Pi.single i₀ p)]
    · rw [extremalBeta_def, MultiIndex.degree_single, MultiIndex.monomial_single]
    · intro m hm hne
      have hex : ∃ i : Fin 4, i ≠ i₀ ∧ m i ≠ 0 := by
        by_contra h; push Not at h; apply hne; ext i
        by_cases hi : i = i₀
        · subst hi; have hdeg : MultiIndex.degree m = p := mem_multiIndexDegFinset_iff.mp hm
          rw [MultiIndex.degree_def, Finset.sum_eq_single i] at hdeg
          · simp [hdeg]
          · intro j _ hj; exact h j hj
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        · simp [hi, h i hi]
      obtain ⟨i, hii₀, hmi⟩ := hex
      have hmon : MultiIndex.monomial z m = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi₀ i hii₀, zero_pow hmi])
      rw [hmon, mul_zero]
    · intro hmem
      exact absurd (mem_multiIndexDegFinset_iff.mpr (MultiIndex.degree_single i₀ p)) hmem
  rw [hhom, hl1, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1))]

end CombinatoricsAndBounds

end Papers.arxiv_2609_29605
