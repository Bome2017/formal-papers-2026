module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congpei An, Alvise Sommariva, Marco
   Vianello, "On the role of weak Marcinkiewicz-Zygmund constants in polynomial approximation by
   orthogonal bases", arXiv:2601.04708, https://arxiv.org/abs/2601.04708. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04708.Basic
public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Convergence
public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.GaussianBarrier

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Eigenvalue Characterization of Weak MZ Constants and Gaussian Quadrature Barrier

Formalizes Section 2 of Congpei An, Alvise Sommariva, and Marco Vianello, *On the role of weak
Marcinkiewicz-Zygmund constants in polynomial approximation by orthogonal bases*
(`arXiv:2601.04708v1`, `MZ-new.tex`, lines 216–370), under standard
Lean axioms:

1. **Eigenvalue and operator-norm characterization**: quadratic-form expansions of $I(p^2)$,
   $S(p^2)$, and $I(p^2) - S(p^2)$ in an $L^2(\Omega, \mu)$-orthonormal basis $\Phi$, equivalence
   of `HasWeakMZProperty` and `HasAccessoryMZBound` with spectral bounds on `cubatureGram`,
   equality $\eta(n) = \|I - G\|_2 = \max\{|1 - A(n)|, |1 - B(n)|\}$, unit-norm polynomial
   attainment, and positive-definiteness characterization of $A(n) > 0$.
2. **Exactness-free discrete measure, convergent cubature, and worst-case eigenvector remarks**:
   concrete finite Dirac-sum witness without algebraic exactness, asymptotic convergence
   $G_m \to I$, $A_m, B_m \to 1$, $\eta_m \to 0$ with threshold index $m^*$ for any
   $\eta \in (0, 1)$, and unit-eigenvector attainment of worst-case quadrature error on $E = I - G$.
3. **Negative result for univariate and tensor-product Gaussian rules**: vanishing $\eta = 0$ for
   $n < k$, exact discrepancy $I(p^2) - S_k(p^2) = c_k^2$ and $\eta = 1$ at $n = k$ with unique
   unit worst-case polynomials $\pm \psi_k$, persistence $\eta \ge 1$ and $A = 0$ for $n \ge k$ on
   bounded or unbounded open intervals and three-term orthogonal systems, and extension to
   multivariate product measures and tensor-product Gaussian cubature rules.

## Main declarations

* `domainL2NormSq_sum_mul_eq_dotProduct`, `cubatureEval_sq_sum_mul_eq_dotProduct`,
  `domainIntegral_sub_cubatureEval_sq_sum_mul_eq_dotProduct`: quadratic-form identities for
  orthonormal basis expansions.
* `proposition_2_1_eigenvalue_characterization`: spectral characterization of optimal weak
  Marcinkiewicz–Zygmund constants $A(n)$, $B(n)$, and $\eta(n)$.
* `remark_2_1_discrete_measure_witness`: finite discrete Dirac-sum witness without exactness.
* `remark_2_2_convergent_cubature_threshold`, `remark_2_2_halton_qmc_unitCube`: asymptotic Gram and
  eigenvalue convergence and threshold existence for moment-convergent and Halton QMC rules.
* `remark_2_3_worst_case_error_eigenvector`: worst-case relative error polynomial from a unit
  eigenvector of `gramErrorMatrix`.
* `theorem_2_1_gaussian_negative_result`, `theorem_2_1_threeTerm_gaussian_negative_result`:
  univariate Gaussian quadrature barrier $\eta = 0$ ($n < k$), $\eta = 1$ ($n = k$), and
  $\eta \ge 1$ ($n \ge k$).
* `remark_2_4_gaussian_worst_case_polys`, `remark_2_4_threeTerm_gaussian_worst_case_polys`:
  characterization of worst-case degree-$k$ polynomials $\pm \psi_k$.
* `remark_2_5_tensor_product_gaussian_barrier`, `remark_2_5_tensor_threeTerm_gaussian_barrier`:
  tensor-product Gaussian barrier $\eta \ge 1$ on product measures in dimension $d$.

## Source correspondence

`MZ-new.tex` (`arXiv:2601.04708v1`, lines 216–370):
* Proposition 2.1:
  `domainL2NormSq_sum_mul_eq_dotProduct`, `cubatureEval_sq_sum_mul_eq_dotProduct`,
  `domainIntegral_sub_cubatureEval_sq_sum_mul_eq_dotProduct`,
  `proposition_2_1_eigenvalue_characterization`.
* Remark 2.1 (`MZ-new.tex:306–308`): `remark_2_1_discrete_measure_witness`.
* Remark 2.2 (`MZ-new.tex:310–313`): `remark_2_2_convergent_cubature_threshold`,
  `remark_2_2_halton_qmc_unitCube`.
* Remark 2.3 (`MZ-new.tex:316–318`): `remark_2_3_worst_case_error_eigenvector`.
* Theorem 2.1 (, , , ,
  `MZ-new.tex:325–360`): `gaussian_monic_discrepancy_identity`,
  `theorem_2_1_gaussian_negative_result`, `theorem_2_1_threeTerm_gaussian_negative_result`.
* Remark 2.4 (`MZ-new.tex:362–364`): `remark_2_4_gaussian_worst_case_polys`,
  `remark_2_4_threeTerm_gaussian_worst_case_polys`.
* Remark 2.5 (`MZ-new.tex:366–369`): `remark_2_5_tensor_product_gaussian_barrier`,
  `remark_2_5_tensor_threeTerm_gaussian_barrier`, `remark_2_5_box2D_witness_poly`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ENNReal Polynomial

namespace Papers.arxiv_2601_04708

/-! ### 1. Eigenvalue Characterization of Weak MZ Constants (Proposition 2.1) -/

section EigenvalueCharacterization

variable {α κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Parseval identity in an $L^2(\Omega, \mu)$-orthonormal basis $\Phi$: for
$p = \sum_j c_j \phi_j$, the squared domain $L^2$ norm equals $\mathbf{c}^T \mathbf{c}$. -/
theorem domainL2NormSq_sum_mul_eq_dotProduct [MeasurableSpace α] {μ : Measure α} {Ω : Set α}
    {Φ : ι → α → ℝ} (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ) (c : ι → ℝ) :
    domainL2NormSq μ Ω (fun z ↦ ∑ j : ι, c j * Φ j z) = c ⬝ᵥ c := by
  rw [domainL2NormSq_def]
  exact Quadrature.integral_sq_sum_smul hΦ c

/-- Discrete Gram quadratic-form identity: for $p = \sum_j c_j \phi_j$, the cubature evaluation
$S(p^2)$ equals $\mathbf{c}^T G \mathbf{c}$ where $G = \mathrm{cubatureGram}(w, x, \Phi)$. -/
theorem cubatureEval_sq_sum_mul_eq_dotProduct (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ)
    (c : ι → ℝ) :
    cubatureEval w x (fun z ↦ (∑ j : ι, c j * Φ j z) ^ 2) =
      c ⬝ᵥ (cubatureGram w x Φ *ᵥ c) := by
  rw [cubatureEval_sq_eq_quadInner, cubatureGram_eq_massMatrix]
  exact Quadrature.quadInner_sum_smul_self w x Φ c

/-- Error-matrix quadratic-form identity: for an $L^2(\Omega, \mu)$-orthonormal basis $\Phi$ and
$p = \sum_j c_j \phi_j$, the discrepancy $I(p^2) - S(p^2)$ equals $\mathbf{c}^T (I - G) \mathbf{c}$.
-/
theorem domainIntegral_sub_cubatureEval_sq_sum_mul_eq_dotProduct [MeasurableSpace α]
    [DecidableEq ι] (w : κ → ℝ) (x : κ → α) {μ : Measure α} {Ω : Set α} {Φ : ι → α → ℝ}
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ) (c : ι → ℝ) :
    domainIntegral μ Ω (fun z ↦ (∑ j : ι, c j * Φ j z) ^ 2) -
        cubatureEval w x (fun z ↦ (∑ j : ι, c j * Φ j z) ^ 2) =
      c ⬝ᵥ (gramErrorMatrix w x Φ *ᵥ c) := by
  rw [domainIntegral_def, cubatureEval_sq_eq_quadInner, gramErrorMatrix_eq_mzErrorMatrix]
  exact Quadrature.integral_sq_sub_quadInner_sum_smul w x hΦ c

variable [DecidableEq ι] [Nonempty ι]

/-- Equivalence between `HasWeakMZProperty w x μ Ω V A B` and positivity together with spectral
bounds $A \le A(n)$ and $B(n) \le B$ on an $L^2(\Omega, \mu)$-orthonormal basis of $V$. -/
theorem hasWeakMZProperty_iff_optimal [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {μ : Measure α} {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {Φ : ι → α → ℝ}
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hspan : Submodule.span ℝ (Set.range Φ) = V) {A B : ℝ} :
    HasWeakMZProperty w x μ Ω V A B ↔
      0 < A ∧ 0 < B ∧ A ≤ optimalMZLower w x Φ ∧ optimalMZUpper w x Φ ≤ B := by
  subst hspan
  rw [optimalMZLower_def, optimalMZUpper_def, ← Quadrature.hasWeakMZBounds_span_iff hΦ]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.toHasWeakMZBounds⟩
  · rintro ⟨hA, hB, hMZ⟩
    refine ⟨hA, hB, fun p hp ↦ ?_⟩
    obtain ⟨hint, hlo, hhi⟩ := hMZ p hp
    rw [cubatureEval_sq_eq_quadInner, domainL2NormSq_def]
    exact ⟨hint, hlo, hhi⟩

/-- Equivalence between `HasAccessoryMZBound w x μ Ω V η` and the spectral bound
$\eta(n) \le \eta$ on an $L^2(\Omega, \mu)$-orthonormal basis of $V$. -/
theorem hasAccessoryMZBound_iff_optimal [MeasurableSpace α] {w : κ → ℝ} {x : κ → α}
    {μ : Measure α} {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {Φ : ι → α → ℝ}
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hspan : Submodule.span ℝ (Set.range Φ) = V) {η : ℝ} :
    HasAccessoryMZBound w x μ Ω V η ↔ optimalMZRelConst w x Φ ≤ η := by
  subst hspan
  rw [optimalMZRelConst_def, ← Quadrature.hasWeakMZRelError_span_iff hΦ]
  exact ⟨HasAccessoryMZBound.toHasWeakMZRelError, hasAccessoryMZBound_of_hasWeakMZRelError⟩

/-- Euclidean $\ell^2 \to \ell^2$ operator-norm identity
$\eta(n) = \|\mathrm{gramErrorMatrix}(w, x, \Phi)\|_2$. -/
theorem optimalMZRelConst_eq_opNorm_gramErrorMatrix (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    optimalMZRelConst w x Φ = ‖gramErrorMatrix w x Φ‖ := by
  rw [optimalMZRelConst_def, gramErrorMatrix_eq_mzErrorMatrix,
    Quadrature.mzRelConst_eq_l2_opNorm_mzErrorMatrix]

/-- Positive definiteness of `cubatureGram w x Φ` is equivalent to $0 < A(n)$. -/
theorem optimalMZLower_pos_iff_posDef_cubatureGram (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    0 < optimalMZLower w x Φ ↔ (cubatureGram w x Φ).PosDef := by
  rw [optimalMZLower_def, cubatureGram_eq_massMatrix,
    Quadrature.posDef_massMatrix_iff_mzLowerConst_pos]

/-- Spectral characterization of weak Marcinkiewicz–Zygmund constants on $V = \mathrm{span}(\Phi)$
for an $L^2(\Omega, \mu)$-orthonormal basis $\Phi$: characterizes `HasWeakMZProperty` and
`HasAccessoryMZBound`, establishes $\eta(n) = \|I - G\|_2 = \max\{|1 - A(n)|, |1 - B(n)|\}$,
constructs unit-norm polynomials $p_A, p_B \in V$ attaining $A(n)$ and $B(n)$, characterizes
$A(n) > 0$ (and existence of weak MZ constants) by positive definiteness of $G$, and shows
$A(n) \ge 0$ under nonnegative cubature weights. -/
theorem proposition_2_1_eigenvalue_characterization [MeasurableSpace α] (w : κ → ℝ) (x : κ → α)
    {μ : Measure α} {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {Φ : ι → α → ℝ}
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hspan : Submodule.span ℝ (Set.range Φ) = V) :
    (∀ A B : ℝ, HasWeakMZProperty w x μ Ω V A B ↔
      0 < A ∧ 0 < B ∧ A ≤ optimalMZLower w x Φ ∧ optimalMZUpper w x Φ ≤ B) ∧
    (∀ η : ℝ, HasAccessoryMZBound w x μ Ω V η ↔ optimalMZRelConst w x Φ ≤ η) ∧
    optimalMZRelConst w x Φ = max |1 - optimalMZLower w x Φ| |1 - optimalMZUpper w x Φ| ∧
    optimalMZRelConst w x Φ = ‖gramErrorMatrix w x Φ‖ ∧
    (∃ p_A ∈ V, domainL2NormSq μ Ω p_A = 1 ∧
      cubatureEval w x (fun z ↦ p_A z ^ 2) = optimalMZLower w x Φ) ∧
    (∃ p_B ∈ V, domainL2NormSq μ Ω p_B = 1 ∧
      cubatureEval w x (fun z ↦ p_B z ^ 2) = optimalMZUpper w x Φ) ∧
    ((0 < optimalMZLower w x Φ ↔ (cubatureGram w x Φ).PosDef) ∧
      ((∃ A B : ℝ, HasWeakMZProperty w x μ Ω V A B) ↔ (cubatureGram w x Φ).PosDef) ∧
      ((∀ l, 0 ≤ w l) → 0 ≤ optimalMZLower w x Φ)) := by
  refine ⟨fun _ _ ↦ hasWeakMZProperty_iff_optimal hΦ hspan,
    fun _ ↦ hasAccessoryMZBound_iff_optimal hΦ hspan, ?_,
    optimalMZRelConst_eq_opNorm_gramErrorMatrix w x Φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [optimalMZRelConst_def, optimalMZLower_def, optimalMZUpper_def, Quadrature.mzRelConst_def]
  · obtain ⟨c, _, _, hp_mem, hp_int, hquad⟩ :=
      Quadrature.exists_unit_quadInner_eq_mzLowerConst w x hΦ
    refine ⟨fun z ↦ ∑ j : ι, c j * Φ j z, hspan ▸ hp_mem, ?_, ?_⟩
    · rw [domainL2NormSq_def]; exact hp_int
    · rw [cubatureEval_sq_eq_quadInner, optimalMZLower_def]; exact hquad
  · obtain ⟨c, _, _, hp_mem, hp_int, hquad⟩ :=
      Quadrature.exists_unit_quadInner_eq_mzUpperConst w x hΦ
    refine ⟨fun z ↦ ∑ j : ι, c j * Φ j z, hspan ▸ hp_mem, ?_, ?_⟩
    · rw [domainL2NormSq_def]; exact hp_int
    · rw [cubatureEval_sq_eq_quadInner, optimalMZUpper_def]; exact hquad
  · exact optimalMZLower_pos_iff_posDef_cubatureGram w x Φ
  · rw [← optimalMZLower_pos_iff_posDef_cubatureGram]
    constructor
    · rintro ⟨A, B, hMZ⟩
      have h := (hasWeakMZProperty_iff_optimal hΦ hspan).mp hMZ
      exact h.1.trans_le h.2.2.1
    · intro hpos
      have hle : optimalMZLower w x Φ ≤ optimalMZUpper w x Φ := by
        rw [optimalMZLower_def, optimalMZUpper_def]
        exact Quadrature.mzLowerConst_le_mzUpperConst w x Φ
      exact ⟨optimalMZLower w x Φ, optimalMZUpper w x Φ,
        (hasWeakMZProperty_iff_optimal hΦ hspan).mpr ⟨hpos, hpos.trans_le hle, le_rfl, le_rfl⟩⟩
  · intro hw
    rw [optimalMZLower_def]
    exact Quadrature.mzLowerConst_nonneg hw x Φ

end EigenvalueCharacterization

/-! ### 2. Discrete Measures, Convergent Cubature, and Worst-Case Eigenvectors (Remarks 2.1–2.3) -/

section RemarksSpectral

private lemma integral_twoPoint_dirac {u y : Fin 2 → ℝ} (hu : ∀ i, 0 ≤ u i) (f : ℝ → ℝ) :
    ∫ t, f t ∂Measure.sum (fun i : Fin 2 ↦ ENNReal.ofReal (u i) • Measure.dirac (y i)) =
      u 0 * f (y 0) + u 1 * f (y 1) := by
  let m : Fin 2 → Measure ℝ := fun i ↦ ENNReal.ofReal (u i) • Measure.dirac (y i)
  have hint_m (i : Fin 2) : Integrable f (m i) :=
    (integrable_dirac (a := y i) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hsum : Measure.sum m = m 0 + m 1 := by
    ext s hs
    simp [Fin.sum_univ_two]
  rw [show Measure.sum (fun i : Fin 2 ↦ ENNReal.ofReal (u i) • Measure.dirac (y i)) =
      Measure.sum m from rfl, hsum, integral_add_measure (hint_m 0) (hint_m 1)]
  simp only [m, integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hu _)]

/-- Finite discrete Dirac-sum measure witness applying `proposition_2_1_eigenvalue_characterization`
on $\Omega = \mathbb{R}$ without any algebraic degree of exactness assumption: for
$\mu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$, orthonormal linear polynomial basis
$\Phi = \{1, t\}$, and non-exact weights $w = (1/4, 1/2)$ at nodes $y = (-1, 1)$
($S(1) = 3/4 \ne 1 = I(1)$), the optimal constants are $A = 1/2$, $B = 1$, and $\eta = 1/2$,
establishing both `HasWeakMZProperty` and `HasAccessoryMZBound`. -/
theorem remark_2_1_discrete_measure_witness :
    let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    let μ : Measure ℝ := Measure.sum (fun i : Fin 2 ↦ ENNReal.ofReal (u i) • Measure.dirac (y i))
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 1 / 2
    let Φ : Fin 2 → ℝ → ℝ := fun j t ↦ if j = 0 then 1 else t
    let V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range Φ)
    Quadrature.IsL2Orthonormal (μ.restrict Set.univ) Φ ∧
      cubatureEval w y (fun _ ↦ 1) ≠ domainIntegral μ Set.univ (fun _ ↦ 1) ∧
      optimalMZLower w y Φ = 1 / 2 ∧
      optimalMZUpper w y Φ = 1 ∧
      optimalMZRelConst w y Φ = 1 / 2 ∧
      (cubatureGram w y Φ).PosDef ∧
      HasWeakMZProperty w y μ Set.univ V (1 / 2) 1 ∧
      HasAccessoryMZBound w y μ Set.univ V (1 / 2) := by
  dsimp only
  let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let μ : Measure ℝ := Measure.sum (fun i : Fin 2 ↦ ENNReal.ofReal (u i) • Measure.dirac (y i))
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 1 / 2
  let Φ : Fin 2 → ℝ → ℝ := fun j t ↦ if j = 0 then 1 else t
  let V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range Φ)
  have hu : ∀ i : Fin 2, 0 ≤ u i := fun _ ↦ by norm_num [u]
  have hint_μ (f : ℝ → ℝ) : Integrable f μ := by
    let m : Fin 2 → Measure ℝ := fun i ↦ ENNReal.ofReal (u i) • Measure.dirac (y i)
    have hint_m (i : Fin 2) : Integrable f (m i) :=
      (integrable_dirac (a := y i) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hsum : μ = m 0 + m 1 := by
      ext s hs; simp [μ, m, Fin.sum_univ_two]
    rw [hsum]
    exact (hint_m 0).add_measure (hint_m 1)
  have hΦ : Quadrature.IsL2Orthonormal (μ.restrict Set.univ) Φ := by
    rw [Measure.restrict_univ]
    refine Quadrature.IsL2Orthonormal.of_ite (fun i j ↦ hint_μ _) fun i j ↦ ?_
    rw [integral_twoPoint_dirac hu]
    fin_cases i <;> fin_cases j <;> simp [u, y, Φ] <;> norm_num
  have hchar := proposition_2_1_eigenvalue_characterization w y hΦ (V := V) rfl
  have hno_exact : cubatureEval w y (fun _ ↦ 1) ≠ domainIntegral μ Set.univ (fun _ ↦ 1) := by
    rw [cubatureEval_one, domainIntegral_def, Measure.restrict_univ, integral_twoPoint_dirac hu]
    simp [Fin.sum_univ_two, w, u]
  have hMZ : HasWeakMZProperty w y μ Set.univ V (1 / 2) 1 := by
    refine ⟨by norm_num, by norm_num, fun p _ ↦ ?_⟩
    refine ⟨by simpa [IntegrableOn, Measure.restrict_univ] using hint_μ (fun a ↦ p a ^ 2), ?_, ?_⟩
    · rw [domainL2NormSq_def, Measure.restrict_univ, integral_twoPoint_dirac hu,
        cubatureEval_apply, Fin.sum_univ_two]
      simp only [u, y, w, Fin.isValue, ↓reduceIte, one_ne_zero]
      nlinarith [sq_nonneg (p (-1)), sq_nonneg (p 1)]
    · rw [domainL2NormSq_def, Measure.restrict_univ, integral_twoPoint_dirac hu,
        cubatureEval_apply, Fin.sum_univ_two]
      simp only [u, y, w, Fin.isValue, ↓reduceIte, one_ne_zero]
      nlinarith [sq_nonneg (p (-1)), sq_nonneg (p 1)]
  have hbds := (hchar.1 (1 / 2) 1).mp hMZ
  let s : ℝ := 1 / Real.sqrt 2
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let pA : ℝ → ℝ := fun t ↦ s * Φ 0 t - s * Φ 1 t
  have hpA_mem : pA ∈ V :=
    Submodule.sub_mem V (Submodule.smul_mem V s (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem V s (Submodule.subset_span ⟨1, rfl⟩))
  let pB : ℝ → ℝ := fun t ↦ s * Φ 0 t + s * Φ 1 t
  have hpB_mem : pB ∈ V :=
    Submodule.add_mem V (Submodule.smul_mem V s (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem V s (Submodule.subset_span ⟨1, rfl⟩))
  have hpos_low : 0 < optimalMZLower w y Φ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hbds.2.2.1
  have hpos_up : 0 < optimalMZUpper w y Φ :=
    hpos_low.trans_le (by
      rw [optimalMZLower_def, optimalMZUpper_def]
      exact Quadrature.mzLowerConst_le_mzUpperConst w y Φ)
  have hMZ_opt : HasWeakMZProperty w y μ Set.univ V (optimalMZLower w y Φ)
      (optimalMZUpper w y Φ) :=
    (hchar.1 _ _).mpr ⟨hpos_low, hpos_up, le_rfl, le_rfl⟩
  have hlow_eq : optimalMZLower w y Φ = 1 / 2 := by
    have hlo := (hMZ_opt.2.2 pA hpA_mem).2.1
    have hI : domainL2NormSq μ Set.univ pA = 1 := by
      rw [domainL2NormSq_def, Measure.restrict_univ, integral_twoPoint_dirac hu]
      simp only [u, y, pA, Φ, Fin.isValue, ↓reduceIte, one_ne_zero]
      nlinarith [hs2]
    have hS : cubatureEval w y (fun a ↦ pA a ^ 2) = 1 / 2 := by
      rw [cubatureEval_apply, Fin.sum_univ_two]
      simp only [w, y, pA, Φ, Fin.isValue, ↓reduceIte, one_ne_zero]
      nlinarith [hs2]
    rw [hI, hS, mul_one] at hlo
    exact le_antisymm hlo hbds.2.2.1
  have hup_eq : optimalMZUpper w y Φ = 1 := by
    have hhi := (hMZ_opt.2.2 pB hpB_mem).2.2
    have hI : domainL2NormSq μ Set.univ pB = 1 := by
      rw [domainL2NormSq_def, Measure.restrict_univ, integral_twoPoint_dirac hu]
      simp only [u, y, pB, Φ, Fin.isValue, ↓reduceIte, one_ne_zero]
      nlinarith [hs2]
    have hS : cubatureEval w y (fun a ↦ pB a ^ 2) = 1 := by
      rw [cubatureEval_apply, Fin.sum_univ_two]
      simp only [w, y, pB, Φ, Fin.isValue, ↓reduceIte, one_ne_zero]
      nlinarith [hs2]
    rw [hI, hS, mul_one] at hhi
    exact le_antisymm hbds.2.2.2 hhi
  have hrel_eq : optimalMZRelConst w y Φ = 1 / 2 := by
    rw [hchar.2.2.1, hlow_eq, hup_eq]; norm_num
  exact ⟨hΦ, hno_exact, hlow_eq, hup_eq, hrel_eq, hchar.2.2.2.2.2.2.1.mp hpos_low, hMZ,
    (hchar.2.1 (1 / 2)).mpr (by rw [hrel_eq])⟩

/-- Asymptotic convergence and threshold existence for moment-convergent cubature sequences: if a
sequence of cubature rules $(w_m, x_m)$ converges on all pairwise basis products $\phi_j \phi_k$
of an $L^2(\Omega, \mu)$-orthonormal basis $\Phi$ of $V$, then $G_m \to I$, $A_m(n) \to 1$,
$B_m(n) \to 1$, $\eta_m(n) \to 0$, and for every $\eta \in (0, 1)$ there exists $m^* \in \mathbb{N}$
such that all $m \ge m^*$ satisfy $\eta_m(n) < \eta$, `HasAccessoryMZBound` with $\eta$, and
`HasWeakMZProperty` with $(1 - \eta, 1 + \eta)$. -/
theorem remark_2_2_convergent_cubature_threshold {α ι : Type*} {κ : ℕ → Type*}
    [MeasurableSpace α] [∀ m, Fintype (κ m)] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (w : (m : ℕ) → κ m → ℝ) (x : (m : ℕ) → κ m → α) {μ : Measure α} {Ω : Set α}
    {V : Submodule ℝ (α → ℝ)} {Φ : ι → α → ℝ}
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hspan : Submodule.span ℝ (Set.range Φ) = V)
    (htend : ∀ j k : ι,
      Filter.Tendsto (fun m ↦ cubatureEval (w m) (x m) (fun z ↦ Φ j z * Φ k z))
        Filter.atTop (nhds (domainIntegral μ Ω (fun z ↦ Φ j z * Φ k z)))) :
    Filter.Tendsto (fun m ↦ cubatureGram (w m) (x m) Φ) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun m ↦ optimalMZLower (w m) (x m) Φ) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun m ↦ optimalMZUpper (w m) (x m) Φ) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun m ↦ optimalMZRelConst (w m) (x m) Φ) Filter.atTop (nhds 0) ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        ∃ m_star : ℕ, ∀ m ≥ m_star,
          optimalMZRelConst (w m) (x m) Φ < η ∧
          HasAccessoryMZBound (w m) (x m) μ Ω V η ∧
          HasWeakMZProperty (w m) (x m) μ Ω V (1 - η) (1 + η) := by
  have hquad : ∀ j k : ι,
      Filter.Tendsto (fun m ↦ Quadrature.quadInner (w m) (x m) (Φ k) (Φ j))
        Filter.atTop (nhds (if j = k then 1 else 0)) := fun j k ↦ by
    have hjk := htend j k
    rw [domainIntegral_def, hΦ.integral_mul_eq_ite j k] at hjk
    have heq : (fun m ↦ Quadrature.quadInner (w m) (x m) (Φ k) (Φ j)) =
        fun m ↦ cubatureEval (w m) (x m) (fun z ↦ Φ j z * Φ k z) := by
      ext m
      rw [cubatureEval_mul_eq_quadInner, Quadrature.quadInner_comm]
    rw [heq]
    exact hjk
  have hG : Filter.Tendsto (fun m ↦ cubatureGram (w m) (x m) Φ) Filter.atTop (nhds 1) := by
    simp_rw [cubatureGram_eq_massMatrix]
    exact Quadrature.tendsto_massMatrix_one_of_tendsto_quadInner w x Φ hquad
  have hlow : Filter.Tendsto (fun m ↦ optimalMZLower (w m) (x m) Φ) Filter.atTop (nhds 1) := by
    simp_rw [optimalMZLower_def]
    exact Quadrature.tendsto_mzLowerConst_one_of_tendsto_quadInner w x Φ hquad
  have hup : Filter.Tendsto (fun m ↦ optimalMZUpper (w m) (x m) Φ) Filter.atTop (nhds 1) := by
    simp_rw [optimalMZUpper_def]
    exact Quadrature.tendsto_mzUpperConst_one_of_tendsto_quadInner w x Φ hquad
  have hrel : Filter.Tendsto (fun m ↦ optimalMZRelConst (w m) (x m) Φ) Filter.atTop (nhds 0) := by
    simp_rw [optimalMZRelConst_def]
    exact Quadrature.tendsto_mzRelConst_zero_of_tendsto_quadInner w x Φ hquad
  refine ⟨hG, hlow, hup, hrel, fun η hη0 hη1 ↦ ?_⟩
  obtain ⟨m_star, hm_star⟩ := Metric.tendsto_atTop.mp hrel η hη0
  refine ⟨m_star, fun m hm ↦ ?_⟩
  have hlt : optimalMZRelConst (w m) (x m) Φ < η := by
    have hd := hm_star m hm
    rw [Real.dist_eq, sub_zero, optimalMZRelConst_def,
      abs_of_nonneg (Quadrature.mzRelConst_nonneg _ _ _)] at hd
    rw [optimalMZRelConst_def]
    exact hd
  have hacc : HasAccessoryMZBound (w m) (x m) μ Ω V η :=
    (hasAccessoryMZBound_iff_optimal hΦ hspan).mpr hlt.le
  exact ⟨hlt, hacc, hacc.hasWeakMZProperty hη0.le hη1⟩

/-- Concrete Quasi-Monte Carlo specialization of `remark_2_2_convergent_cubature_threshold` on the
$d$-dimensional unit cube $[0, 1)^d$ using the Halton low-discrepancy sequence: for any continuous
$L^2([0, 1)^d)$-orthonormal basis $\Phi$ of $V$ and any $\eta \in (0, 1)$, equal-weight Halton
cubature rules eventually satisfy `HasAccessoryMZBound` with $\eta$ and `HasWeakMZProperty` with
$(1 - \eta, 1 + \eta)$. -/
theorem remark_2_2_halton_qmc_unitCube {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {V : Submodule ℝ ((Fin d → ℝ) → ℝ)} {Φ : ι → (Fin d → ℝ) → ℝ}
    (hΦ_cont : ∀ i : ι, ContinuousOn (Φ i) (Set.Icc (0 : Fin d → ℝ) 1))
    (hΦ : Quadrature.IsL2Orthonormal (volume.restrict (PaperLib.MeasureTheory.unitCube d)) Φ)
    (hspan : Submodule.span ℝ (Set.range Φ) = V) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let w : (m : ℕ) → Fin m → ℝ := fun m _ ↦ (m : ℝ)⁻¹
    let x : (m : ℕ) → Fin m → (Fin d → ℝ) :=
      fun _ j ↦ NumberTheory.Discrepancy.haltonSeq d (j.val + 1)
    ∃ m_star : ℕ, ∀ m ≥ m_star,
      optimalMZRelConst (w m) (x m) Φ < η ∧
      HasAccessoryMZBound (w m) (x m) volume (PaperLib.MeasureTheory.unitCube d) V η ∧
      HasWeakMZProperty (w m) (x m) volume
        (PaperLib.MeasureTheory.unitCube d) V (1 - η) (1 + η) := by
  dsimp only
  let w : (m : ℕ) → Fin m → ℝ := fun m _ ↦ (m : ℝ)⁻¹
  let x : (m : ℕ) → Fin m → (Fin d → ℝ) :=
    fun _ j ↦ NumberTheory.Discrepancy.haltonSeq d (j.val + 1)
  have htend : ∀ j k : ι,
      Filter.Tendsto (fun m ↦ cubatureEval (w m) (x m) (fun z ↦ Φ j z * Φ k z))
        Filter.atTop
        (nhds (domainIntegral volume (PaperLib.MeasureTheory.unitCube d)
          (fun z ↦ Φ j z * Φ k z))) := by
    intro j k
    have havg := NumberTheory.Discrepancy.tendsto_unitCube_avg_haltonSeq (d := d)
      (g := fun z ↦ Φ j z * Φ k z) ((hΦ_cont j).mul (hΦ_cont k))
    have heq : (fun m : ℕ ↦ (m : ℝ)⁻¹ *
        ∑ i : Fin m, Φ j (NumberTheory.Discrepancy.haltonSeq d (i.val + 1)) *
          Φ k (NumberTheory.Discrepancy.haltonSeq d (i.val + 1))) =
        fun m : ℕ ↦ cubatureEval (w m) (x m) (fun z ↦ Φ j z * Φ k z) := by
      ext m
      rw [cubatureEval_apply, Finset.mul_sum]
    rw [heq, ← domainIntegral_def] at havg
    exact havg
  exact (remark_2_2_convergent_cubature_threshold w x hΦ hspan htend).2.2.2.2 η hη0 hη1

/-- Worst-case error attainment via a unit eigenvector of `gramErrorMatrix`: there exists a unit
vector $\hat{c} \in \mathbb{R}^\iota$ and an eigenvalue $\mu_{\mathrm{eig}}$ of $E = I - G$ of
largest magnitude ($|\mu_{\mathrm{eig}}| = \eta(n)$ and $|\nu| \le |\mu_{\mathrm{eig}}|$ for all
$\nu \in \mathrm{spectrum}_{\mathbb{R}}(E)$) such that $\hat{p} = \sum_j \hat{c}_j \phi_j \in V$ has
unit $L^2(\Omega, \mu)$ norm and achieves $|I(\hat{p}^2) - S(\hat{p}^2)| = \eta(n)$. -/
theorem remark_2_3_worst_case_error_eigenvector {α κ ι : Type*} [MeasurableSpace α]
    [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : κ → ℝ) (x : κ → α)
    {μ : Measure α} {Ω : Set α} {V : Submodule ℝ (α → ℝ)} {Φ : ι → α → ℝ}
    (hΦ : Quadrature.IsL2Orthonormal (μ.restrict Ω) Φ)
    (hspan : Submodule.span ℝ (Set.range Φ) = V) :
    ∃ (c_hat : EuclideanSpace ℝ ι) (μ_eig : ℝ),
      ‖c_hat‖ = 1 ∧
      |μ_eig| = optimalMZRelConst w x Φ ∧
      (∀ ν ∈ spectrum ℝ (gramErrorMatrix w x Φ), |ν| ≤ |μ_eig|) ∧
      (gramErrorMatrix w x Φ).toEuclideanLin c_hat = μ_eig • c_hat ∧
      let p_hat : α → ℝ := fun z ↦ ∑ j : ι, c_hat j * Φ j z
      p_hat ∈ V ∧
      domainL2NormSq μ Ω p_hat = 1 ∧
      |domainIntegral μ Ω (fun z ↦ p_hat z ^ 2) - cubatureEval w x (fun z ↦ p_hat z ^ 2)| =
        optimalMZRelConst w x Φ := by
  obtain ⟨c_hat, μ_eig, hc_norm, hμ_abs, hE_eig, hp_mem, hp_int, herr⟩ :=
    Quadrature.exists_unit_abs_integral_sub_quadInner_eq_mzRelConst w x hΦ
  have hspec_le : ∀ ν ∈ spectrum ℝ (gramErrorMatrix w x Φ), |ν| ≤ |μ_eig| := by
    intro ν hν
    rw [hμ_abs, Quadrature.mzRelConst_eq_l2_opNorm_mzErrorMatrix,
      ← gramErrorMatrix_eq_mzErrorMatrix]
    let hE := gramErrorMatrix_eq_mzErrorMatrix w x Φ ▸ Quadrature.mzErrorMatrix_isHermitian w x Φ
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hE
    obtain ⟨i, rfl⟩ := hE.spectrum_real_eq_range_eigenvalues ▸ hν
    let v := hT.eigenvectorBasis finrank_euclideanSpace
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i)
    have hv_norm : ‖v‖ = 1 :=
      (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 _
    have hv_eig : (gramErrorMatrix w x Φ).toEuclideanLin v = hE.eigenvalues i • v := by
      simp [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀, v]
    calc |hE.eigenvalues i|
        = ‖hE.eigenvalues i • v‖ := by rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      _ = ‖(gramErrorMatrix w x Φ).toEuclideanLin v‖ := by rw [← hv_eig]
      _ ≤ ‖gramErrorMatrix w x Φ‖ * ‖v‖ := Matrix.l2_opNorm_mulVec _ v
      _ = ‖gramErrorMatrix w x Φ‖ := by rw [hv_norm, mul_one]
  refine ⟨c_hat, μ_eig, hc_norm, ?_, hspec_le, ?_, hspan ▸ hp_mem, ?_, ?_⟩
  · rw [optimalMZRelConst_def]; exact hμ_abs
  · rw [gramErrorMatrix_eq_mzErrorMatrix]; exact hE_eig
  · rw [domainL2NormSq_def]; exact hp_int
  · rw [domainIntegral_def, cubatureEval_sq_eq_quadInner, optimalMZRelConst_def]
    exact herr

end RemarksSpectral

/-! ### 3. Negative Result for Gaussian Quadrature Rules (Theorem 2.1 and Remarks 2.4–2.5) -/

section GaussianNegativeResult

/-- Strong-induction orthogonality helper: in an $L^2(\nu)$-orthonormal degree-graded polynomial
family $\psi_0, \dots, \psi_k$, every polynomial of degree strictly less than $k$ is orthogonal to
$\psi_k$, and every polynomial of degree at most $k$ is a linear combination of
$\psi_0, \dots, \psi_k$. -/
private lemma mem_span_eval_of_degree_le {k : ℕ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j) (hne0 : ψ 0 ≠ 0) :
    ∀ d ≤ k, ∀ r : ℝ[X], r.degree ≤ (d : WithBot ℕ) →
      (fun x : ℝ ↦ r.eval x) ∈
        Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ fun x : ℝ ↦ (ψ j).eval x) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hdk r hr
    by_cases hr0 : r = 0
    · subst hr0
      have hz : (fun x : ℝ ↦ (0 : ℝ[X]).eval x) = 0 := by ext x; simp
      rw [hz]
      exact Submodule.zero_mem _
    · have hψd_ne : ψ d ≠ 0 := by
        rcases eq_or_ne d 0 with rfl | hd0
        · exact hne0
        · intro h0
          have := hdeg d hdk
          rw [h0, Polynomial.natDegree_zero] at this
          exact hd0 this.symm
      have hrd_nat : r.natDegree ≤ d := Polynomial.natDegree_le_of_degree_le hr
      by_cases hlt : r.natDegree < d
      · exact ih r.natDegree hlt (hlt.le.trans hdk) r Polynomial.degree_le_natDegree
      · have heq_deg : r.natDegree = d := le_antisymm hrd_nat (not_lt.mp hlt)
        let c : ℝ := r.leadingCoeff / (ψ d).leadingCoeff
        have hc_ne : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr0)
          (Polynomial.leadingCoeff_ne_zero.mpr hψd_ne)
        let r' : ℝ[X] := r - Polynomial.C c * ψ d
        have hψ_mem : (fun x : ℝ ↦ (Polynomial.C c * ψ d).eval x) ∈
            Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ fun x : ℝ ↦ (ψ j).eval x) := by
          have hfun : (fun x : ℝ ↦ (Polynomial.C c * ψ d).eval x) =
              c • fun x : ℝ ↦ (ψ (⟨d, Nat.lt_succ_of_le hdk⟩ : Fin (k + 1))).eval x := by
            ext x; simp [smul_eq_mul]
          rw [hfun]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨d, Nat.lt_succ_of_le hdk⟩, rfl⟩)
        rcases eq_or_ne d 0 with rfl | hd_pos
        · have hc_mul : c * (ψ 0).leadingCoeff = r.leadingCoeff :=
            div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hψd_ne)
          have hr_eq : r = Polynomial.C r.leadingCoeff := by
            rw [Polynomial.leadingCoeff, heq_deg]
            exact Polynomial.eq_C_of_natDegree_eq_zero heq_deg
          have hψ0_eq : ψ 0 = Polynomial.C (ψ 0).leadingCoeff := by
            have h0 := hdeg 0 (Nat.zero_le k)
            rw [Polynomial.leadingCoeff, h0]
            exact Polynomial.eq_C_of_natDegree_eq_zero h0
          have hr_re : r = Polynomial.C c * ψ 0 := by
            calc r = Polynomial.C r.leadingCoeff := hr_eq
              _ = Polynomial.C (c * (ψ 0).leadingCoeff) := by rw [hc_mul]
              _ = Polynomial.C c * Polynomial.C (ψ 0).leadingCoeff := Polynomial.C_mul
              _ = Polynomial.C c * ψ 0 := by rw [← hψ0_eq]
          simpa [hr_re] using hψ_mem
        · have hdeg_eq : (Polynomial.C c * ψ d).degree = r.degree := by
            rw [Polynomial.degree_C_mul hc_ne, Polynomial.degree_eq_natDegree hψd_ne,
              Polynomial.degree_eq_natDegree hr0, hdeg d hdk, heq_deg]
          have hlc_eq : (Polynomial.C c * ψ d).leadingCoeff = r.leadingCoeff := by
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hψd_ne)]
          have hr'_lt : r'.degree < (d : WithBot ℕ) := by
            calc r'.degree
                < r.degree := Polynomial.degree_sub_lt_left hdeg_eq.symm hr0 hlc_eq.symm
              _ = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hr0, heq_deg]
          have hr'_le : r'.degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
            by_cases hr'0 : r' = 0
            · simp [hr'0]
            · rw [Polynomial.degree_eq_natDegree hr'0] at hr'_lt ⊢
              exact_mod_cast Nat.le_sub_one_of_lt (WithBot.coe_lt_coe.mp hr'_lt)
          have hr'_mem := ih (d - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hd_pos) Nat.one_pos)
            (Nat.sub_le d 1 |>.trans hdk) r' hr'_le
          have hsum : (fun x : ℝ ↦ r.eval x) =
              (fun x : ℝ ↦ r'.eval x) + (fun x : ℝ ↦ (Polynomial.C c * ψ d).eval x) := by
            ext x; simp [r']
          rw [hsum]
          exact Submodule.add_mem _ hr'_mem hψ_mem

/-- Under algebraic degree of exactness $2k - 1$ on a positive-definite measure, the $k$ quadrature
nodes are pairwise distinct and admit a monic nodal polynomial $Q$ of degree $k$ vanishing at all
nodes. -/
private lemma exists_monic_nodal_poly_of_exact {ν : Measure ℝ} {k : ℕ}
    {u z : Fin k → ℝ} (hpos : ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ k → 0 < ∫ x, q.eval x ^ 2 ∂ν)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂ν = ∑ l : Fin k, u l * q.eval (z l)) :
    ∃ Q : ℝ[X], Q.Monic ∧ Q.natDegree = k ∧ ∀ l : Fin k, Q.eval (z l) = 0 := by
  classical
  let S : Finset ℝ := Finset.image z Finset.univ
  let Q : ℝ[X] := ∏ y ∈ S, (Polynomial.X - Polynomial.C y)
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun y _ ↦ Polynomial.monic_X_sub_C y
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_deg : Q.natDegree = S.card := by
    rw [show Q = ∏ y ∈ S, (Polynomial.X - Polynomial.C y) from rfl,
      Polynomial.natDegree_prod_of_monic S (fun y ↦ Polynomial.X - Polynomial.C y)
        (fun y _ ↦ Polynomial.monic_X_sub_C y)]
    simp
  have hQ_root (l : Fin k) : Q.eval (z l) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem z (Finset.mem_univ l)) (by simp)
  have hS_le : S.card ≤ k := by
    simpa using (Finset.card_image_le (f := z) (s := Finset.univ))
  have hS_eq : S.card = k := by
    by_contra hne
    have hlt : S.card < k := lt_of_le_of_ne hS_le hne
    have hQ2_mem : Q ^ 2 ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ) := by
      rw [Polynomial.mem_degreeLE]
      calc (Q ^ 2).degree
          ≤ Q.degree + Q.degree := by rw [sq]; exact Polynomial.degree_mul_le Q Q
        _ ≤ (S.card : WithBot ℕ) + (S.card : WithBot ℕ) := by
            rw [← hQ_deg]
            exact add_le_add Polynomial.degree_le_natDegree Polynomial.degree_le_natDegree
        _ = ((S.card + S.card : ℕ) : WithBot ℕ) := by norm_cast
        _ ≤ ((2 * k - 1 : ℕ) : WithBot ℕ) := by
            exact_mod_cast (by omega : S.card + S.card ≤ 2 * k - 1)
    have hint0 : ∫ x, Q.eval x ^ 2 ∂ν = 0 := by
      have hex := hexact (Q ^ 2) hQ2_mem
      simp_rw [Polynomial.eval_pow] at hex
      rw [hex]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hQ_root l]
    exact (hpos Q hQ_ne (hQ_deg.le.trans hS_le)).ne' hint0
  exact ⟨Q, hQ_monic, hQ_deg.trans hS_eq, hQ_root⟩

/-- Algebraic degree of exactness $2k - 1$ on a positive-definite measure automatically forces the
degree-$k$ orthogonal polynomial $\psi_k$ to vanish at every Gaussian quadrature node $z_l$. -/
private lemma eval_eq_zero_of_exact_degree_two_mul_sub_one {ν : Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]} (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : Quadrature.IsL2Orthonormal ν (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hpos : ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ k → 0 < ∫ x, q.eval x ^ 2 ∂ν)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂ν = ∑ l : Fin k, u l * q.eval (z l)) :
    ∀ l : Fin k, (ψ k).eval (z l) = 0 := by
  have hψ0_ne : ψ 0 ≠ 0 := by
    intro h0
    have h1 := hΦ.integral_self ⟨0, Nat.zero_lt_succ k⟩
    simp [h0] at h1
  obtain ⟨Q, hQ_monic, hQ_deg, hQ_root⟩ := exists_monic_nodal_poly_of_exact hpos hexact
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hψk_ne : ψ k ≠ 0 := by
    intro h0
    have := hdeg k le_rfl
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  let α_k : ℝ := (ψ k).leadingCoeff
  have hα_ne : α_k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hψk_ne
  let R : ℝ[X] := ψ k - Polynomial.C α_k * Q
  have hdeg_eq : (Polynomial.C α_k * Q).degree = (ψ k).degree := by
    rw [Polynomial.degree_C_mul hα_ne, Polynomial.degree_eq_natDegree hQ_ne,
      Polynomial.degree_eq_natDegree hψk_ne, hQ_deg, hdeg k le_rfl]
  have hlc_eq : (Polynomial.C α_k * Q).leadingCoeff = (ψ k).leadingCoeff := by
    rw [hQ_monic.leadingCoeff_C_mul]
  have hR_deg_lt : R.degree < (k : WithBot ℕ) := by
    calc R.degree
        < (ψ k).degree := Polynomial.degree_sub_lt_left hdeg_eq.symm hψk_ne hlc_eq.symm
      _ = (k : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hψk_ne, hdeg k le_rfl]
  have hR_deg_le : R.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [Polynomial.degree_eq_natDegree hR0] at hR_deg_lt ⊢
      exact_mod_cast Nat.le_sub_one_of_lt (WithBot.coe_lt_coe.mp hR_deg_lt)
  have hR_orth : Integrable (fun x ↦ R.eval x * (ψ k).eval x) ν ∧
      ∫ x, R.eval x * (ψ k).eval x ∂ν = 0 := by
    have hdeg_trunc : ∀ j ≤ k - 1, (ψ j).natDegree = j :=
      fun j hj ↦ hdeg j (hj.trans (Nat.sub_le k 1))
    have hmem := mem_span_eval_of_degree_le hdeg_trunc hψ0_ne (k - 1) le_rfl R hR_deg_le
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨d, hd⟩ := hmem
    have hfun (x : ℝ) : R.eval x = ∑ j : Fin (k - 1 + 1), d j * (ψ j).eval x := by
      have hx := congrFun hd x
      simpa [Finset.sum_apply, smul_eq_mul] using hx.symm
    have hprod (x : ℝ) : R.eval x * (ψ k).eval x =
        ∑ j : Fin (k - 1 + 1), d j * ((ψ j).eval x * (ψ k).eval x) := by
      rw [hfun x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm_int (j : Fin (k - 1 + 1)) :
        Integrable (fun x ↦ d j * ((ψ j).eval x * (ψ k).eval x)) ν := by
      have hj_lt : (j : ℕ) < k + 1 := by have := j.isLt; omega
      exact (hΦ.integrable_mul ⟨j, hj_lt⟩ ⟨k, Nat.lt_succ_self k⟩).const_mul (d j)
    simp_rw [hprod]
    refine ⟨integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j, ?_⟩
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul]
    have hj_ne : (⟨j, by have := j.isLt; omega⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
      intro heq
      have hval : (j : ℕ) = k := congrArg Fin.val heq
      have := j.isLt
      omega
    rw [hΦ.integral_ne hj_ne, mul_zero]
  have hRQ_mem : R * Q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ) := by
    rw [Polynomial.mem_degreeLE]
    calc (R * Q).degree
        ≤ R.degree + Q.degree := Polynomial.degree_mul_le R Q
      _ ≤ ((k - 1 : ℕ) : WithBot ℕ) + (k : WithBot ℕ) := by
          refine add_le_add hR_deg_le ?_
          rw [← hQ_deg]
          exact Polynomial.degree_le_natDegree
      _ = (((k - 1) + k : ℕ) : WithBot ℕ) := by norm_cast
      _ ≤ ((2 * k - 1 : ℕ) : WithBot ℕ) := by
          exact_mod_cast (by omega : (k - 1) + k ≤ 2 * k - 1)
  have hRQ_int0 : ∫ x, R.eval x * Q.eval x ∂ν = 0 := by
    have hex := hexact (R * Q) hRQ_mem
    simp_rw [Polynomial.eval_mul] at hex
    rw [hex]
    exact Finset.sum_eq_zero fun l _ ↦ by simp [hQ_root l]
  have hR_sq_int : Integrable (fun x ↦ R.eval x ^ 2) ν := by
    have hmem := mem_span_eval_of_degree_le hdeg hψ0_ne k le_rfl R
      (hR_deg_le.trans (Nat.cast_le.mpr (Nat.sub_le k 1)))
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨d, hd⟩ := hmem
    have hfun : (fun x ↦ R.eval x ^ 2) =
        fun x ↦ (∑ j : Fin (k + 1), d j * (ψ j).eval x) ^ 2 := by
      ext x
      have hx := congrFun hd x
      rw [← hx]
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hfun]
    exact Quadrature.integrable_sq_sum_smul hΦ d
  have hRQ_integrable : Integrable (fun x ↦ R.eval x * Q.eval x) ν := by
    have hrel : (fun x ↦ R.eval x * Q.eval x) =
        fun x ↦ α_k⁻¹ * (R.eval x * (ψ k).eval x - R.eval x ^ 2) := by
      ext x
      have hRx : R.eval x = (ψ k).eval x - α_k * Q.eval x := by simp [R]
      have hQx : α_k * Q.eval x = (ψ k).eval x - R.eval x := by linarith
      calc R.eval x * Q.eval x
          = (α_k⁻¹ * α_k) * (R.eval x * Q.eval x) := by rw [inv_mul_cancel₀ hα_ne, one_mul]
        _ = α_k⁻¹ * (R.eval x * (α_k * Q.eval x)) := by ring
        _ = α_k⁻¹ * (R.eval x * (ψ k).eval x - R.eval x ^ 2) := by rw [hQx]; ring
    rw [hrel]
    exact (hR_orth.1.sub hR_sq_int).const_mul α_k⁻¹
  have hR2_zero : ∫ x, R.eval x ^ 2 ∂ν = 0 := by
    have hrel : (fun x ↦ R.eval x ^ 2) =
        fun x ↦ R.eval x * (ψ k).eval x - α_k * (R.eval x * Q.eval x) := by
      ext x
      have hRx : R.eval x = (ψ k).eval x - α_k * Q.eval x := by simp [R]
      calc R.eval x ^ 2 = R.eval x * ((ψ k).eval x - α_k * Q.eval x) := by rw [sq, ← hRx]
        _ = R.eval x * (ψ k).eval x - α_k * (R.eval x * Q.eval x) := by ring
    rw [hrel, integral_sub hR_orth.1 (hRQ_integrable.const_mul α_k), integral_const_mul,
      hR_orth.2, hRQ_int0, mul_zero, sub_zero]
  have hR0 : R = 0 := by
    by_contra hR_ne
    have hR_nat : R.natDegree ≤ k :=
      Polynomial.natDegree_le_of_degree_le (hR_deg_le.trans (Nat.cast_le.mpr (Nat.sub_le k 1)))
    exact (hpos R hR_ne hR_nat).ne' hR2_zero
  have hψk_eq : ψ k = Polynomial.C α_k * Q := sub_eq_zero.mp hR0
  intro l
  rw [hψk_eq, Polynomial.eval_mul, Polynomial.eval_C, hQ_root l, mul_zero]

/-- Monic orthogonal polynomial normalization and exact degree-$k$ Gaussian discrepancy identity
on a nonempty open set $s \subseteq \mathbb{R}$ with positive weight $w$: the normalized polynomial
$\psi_k^* = \alpha_k^{-1} \psi_k$ is monic with squared $L^2_w(s)$ norm $1 / \alpha_k^2$, and for
every $p = \sum_{j=0}^k c_j \psi_j$ the quadrature discrepancy satisfies
$I(p^2) - S_k(p^2) = c_k^2$. -/
theorem gaussian_monic_discrepancy_identity {s : Set ℝ} (hs_open : IsOpen s) (hs_ne : s.Nonempty)
    {w : ℝ → ℝ} (hw_meas : AEMeasurable w (volume.restrict s)) (hw_pos : ∀ x ∈ s, 0 < w x)
    {k : ℕ} (hk : 1 ≤ k) {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : Quadrature.IsL2Orthonormal
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (w x))).restrict s)
      (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      domainIntegral (volume.withDensity (fun x ↦ ENNReal.ofReal (w x))) s (fun x ↦ q.eval x) =
        cubatureEval u z (fun x ↦ q.eval x))
    (c : Fin (k + 1) → ℝ) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
    let ψ_monic : ℝ[X] := Polynomial.C (ψ k).leadingCoeff⁻¹ * ψ k
    ψ_monic.Monic ∧
      domainL2NormSq μ s (fun x ↦ ψ_monic.eval x) = 1 / (ψ k).leadingCoeff ^ 2 ∧
      domainIntegral μ s (fun x ↦ (∑ j : Fin (k + 1), c j * (ψ j).eval x) ^ 2) -
          cubatureEval u z (fun x ↦ (∑ j : Fin (k + 1), c j * (ψ j).eval x) ^ 2) =
        c ⟨k, Nat.lt_succ_self k⟩ ^ 2 := by
  dsimp only
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hres : μ.restrict s = (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)) :=
    restrict_withDensity hs_open.measurableSet _
  have hψk_ne : ψ k ≠ 0 := by
    intro h0
    have := hdeg k le_rfl
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  have hlc_ne : (ψ k).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hψk_ne
  have hmonic : (Polynomial.C (ψ k).leadingCoeff⁻¹ * ψ k).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hnorm_monic :
      domainL2NormSq μ s (fun x ↦ (Polynomial.C (ψ k).leadingCoeff⁻¹ * ψ k).eval x) =
        1 / (ψ k).leadingCoeff ^ 2 := by
    rw [domainL2NormSq_def]
    have hfun : (fun x ↦ (Polynomial.C (ψ k).leadingCoeff⁻¹ * ψ k).eval x ^ 2) =
        fun x ↦ ((ψ k).leadingCoeff ^ 2)⁻¹ * (ψ k).eval x ^ 2 := by
      ext x
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [hfun, integral_const_mul,
      show ∫ x, (ψ k).eval x ^ 2 ∂(μ.restrict s) = 1 from
        hΦ.integral_sq_self ⟨k, Nat.lt_succ_self k⟩,
      mul_one, one_div]
  have hΦ' : Quadrature.IsL2Orthonormal
      ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x) := hres ▸ hΦ
  have hexact' : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) =
        ∑ l : Fin k, u l * q.eval (z l) := fun q hq ↦ by
    rw [← hres, ← domainIntegral_def, hexact q hq, cubatureEval_apply]
  have hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0 :=
    eval_eq_zero_of_exact_degree_two_mul_sub_one hk hdeg hΦ'
      (fun q hq hq_deg ↦
        Quadrature.integral_eval_sq_pos_withDensity_of_isL2Orthonormal hs_open hs_ne hw_meas
          hw_pos hdeg hΦ' hq hq_deg)
      hexact'
  refine ⟨hmonic, hnorm_monic, ?_⟩
  rw [domainIntegral_def, hres, cubatureEval_sq_eq_quadInner]
  exact Quadrature.integral_sq_sub_quadInner_gauss_eq hk hdeg hΦ' hroot hexact' c

/-- Negative result for $k$-point Gaussian quadrature rules with respect to a positive weight
$w : s \to \mathbb{R}^+$ on any nonempty open domain $s \subseteq \mathbb{R}$ (bounded interval
$(a, b)$, half-line $(a, \infty)$ or $(-\infty, b)$, or all of $\mathbb{R}$):
- for $n < k$, $\eta(n) = 0$;
- for $n = k$, $A(k) = 0$, $B(k) = 1$, and $\eta(k) = 1$;
- for $n \ge k$, $A(n) = 0$ and $\eta(n) \ge 1$, so `HasAccessoryMZBound` fails for every
  $\eta < 1$ and `HasWeakMZProperty` fails for all $A, B$. -/
theorem theorem_2_1_gaussian_negative_result {s : Set ℝ} (hs_open : IsOpen s) (hs_ne : s.Nonempty)
    {w : ℝ → ℝ} (hw_meas : AEMeasurable w (volume.restrict s)) (hw_pos : ∀ x ∈ s, 0 < w x)
    {k n : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ)
    {ψ : ℕ → ℝ[X]} (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : Quadrature.IsL2Orthonormal
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (w x))).restrict s)
      (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      domainIntegral (volume.withDensity (fun x ↦ ENNReal.ofReal (w x))) s (fun x ↦ q.eval x) =
        cubatureEval u z (fun x ↦ q.eval x)) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
    let Φ : Fin (n + 1) → ℝ → ℝ := fun j x ↦ (ψ j).eval x
    let V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range Φ)
    (n < k → optimalMZRelConst u z Φ = 0) ∧
      (n = k →
        optimalMZLower u z Φ = 0 ∧ optimalMZUpper u z Φ = 1 ∧ optimalMZRelConst u z Φ = 1) ∧
      (k ≤ n →
        optimalMZLower u z Φ = 0 ∧
        1 ≤ optimalMZRelConst u z Φ ∧
        (∀ η < 1, ¬ HasAccessoryMZBound u z μ s V η) ∧
        ∀ A B : ℝ, ¬ HasWeakMZProperty u z μ s V A B) := by
  dsimp only
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
  let Φ : Fin (n + 1) → ℝ → ℝ := fun j x ↦ (ψ j).eval x
  let V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range Φ)
  have hres : μ.restrict s = (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)) :=
    restrict_withDensity hs_open.measurableSet _
  have hΦ' : Quadrature.IsL2Orthonormal
      ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) Φ := hres ▸ hΦ
  have hexact' : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) =
        ∑ l : Fin k, u l * q.eval (z l) := fun q hq ↦ by
    rw [← hres, ← domainIntegral_def, hexact q hq, cubatureEval_apply]
  refine ⟨fun hnk ↦ ?_, fun hnk_eq ↦ ?_, fun hkn ↦ ?_⟩
  · rw [optimalMZRelConst_def]
    exact Quadrature.mzRelConst_gauss_withDensity_lt hk hnk hdeg hΦ' hexact'
  · subst hnk_eq
    have hroot : ∀ l : Fin n, (ψ n).eval (z l) = 0 :=
      eval_eq_zero_of_exact_degree_two_mul_sub_one hk hdeg hΦ'
        (fun q hq hq_deg ↦
          Quadrature.integral_eval_sq_pos_withDensity_of_isL2Orthonormal hs_open hs_ne hw_meas
            hw_pos hdeg hΦ' hq hq_deg)
        hexact'
    rw [optimalMZLower_def, optimalMZUpper_def, optimalMZRelConst_def]
    exact ⟨Quadrature.mzLowerConst_gauss_eq_zero hk hdeg hΦ' hroot hexact',
      Quadrature.mzUpperConst_gauss_eq_one hk hdeg hΦ' hroot hexact',
      Quadrature.mzRelConst_gauss_withDensity_eq hk hdeg hΦ' hroot hexact'⟩
  · have hΦ_k : Quadrature.IsL2Orthonormal
        ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)))
        (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x) :=
      hΦ'.comp_injective (Fin.castLE_injective (Nat.succ_le_succ hkn))
    have hdeg_k : ∀ j ≤ k, (ψ j).natDegree = j := fun j hj ↦ hdeg j (hj.trans hkn)
    have hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0 :=
      eval_eq_zero_of_exact_degree_two_mul_sub_one hk hdeg_k hΦ_k
        (fun q hq hq_deg ↦
          Quadrature.integral_eval_sq_pos_withDensity_of_isL2Orthonormal hs_open hs_ne hw_meas
            hw_pos hdeg_k hΦ_k hq hq_deg)
        hexact'
    obtain ⟨hlow0, hrel1⟩ :=
      Quadrature.one_le_mzRelConst_gauss_withDensity_of_le hk hkn hu z hdeg hΦ' hroot hexact'
    have hbar := Quadrature.poly_mz_barrier_withDensity_of_isOpen hs_open hs_ne hw_meas hw_pos
      hkn hu z hdeg hΦ'
    refine ⟨?_, ?_, fun η hη hacc ↦ ?_, fun A B hMZ ↦ ?_⟩
    · rw [optimalMZLower_def]; exact hlow0
    · rw [optimalMZRelConst_def]; exact hrel1
    · exact hbar.2.2 η hη (hres ▸ hacc.toHasWeakMZRelError)
    · have hb := (hasWeakMZProperty_iff_optimal hΦ (V := V) rfl).mp hMZ
      rw [optimalMZLower_def, hlow0] at hb
      exact lt_irrefl 0 (hb.1.trans_le hb.2.2.1)

/-- Negative result for $k$-point Gaussian quadrature of a three-term orthonormal polynomial system
`Polynomial.IsThreeTermOrthonormalSystem a b μ p α β` on $[a, b]$:
- for $n < k$, $\eta(n) = 0$;
- for $n = k$, $A(k) = 0$, $B(k) = 1$, and $\eta(k) = 1$;
- for $n \ge k$, $A(n) = 0$, $\eta(n) \ge 1$, `HasAccessoryMZBound` fails for every $\eta < 1$,
  and `HasWeakMZProperty` fails for all $A, B$. -/
theorem theorem_2_1_threeTerm_gaussian_negative_result {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k n : ℕ} (hk : 1 ≤ k) :
    let u := Polynomial.gaussWeight hs hk
    let z := Polynomial.gaussNode hs hk
    let Φ : Fin (n + 1) → ℝ → ℝ := fun j x ↦ (p j).eval x
    let V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range Φ)
    (n < k → optimalMZRelConst u z Φ = 0) ∧
      (n = k →
        optimalMZLower u z Φ = 0 ∧ optimalMZUpper u z Φ = 1 ∧ optimalMZRelConst u z Φ = 1) ∧
      (k ≤ n →
        optimalMZLower u z Φ = 0 ∧
        1 ≤ optimalMZRelConst u z Φ ∧
        (∀ η < 1, ¬ HasAccessoryMZBound u z μ (Set.Icc a b) V η) ∧
        ∀ A B : ℝ, ¬ HasWeakMZProperty u z μ (Set.Icc a b) V A B) := by
  dsimp only
  let u := Polynomial.gaussWeight hs hk
  let z := Polynomial.gaussNode hs hk
  let Φ : Fin (n + 1) → ℝ → ℝ := fun j x ↦ (p j).eval x
  let V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range Φ)
  have hΦ : Quadrature.IsL2Orthonormal (μ.restrict (Set.Icc a b)) Φ := by
    rw [hs.restrict_Icc_eq_self]
    exact Quadrature.isL2Orthonormal_threeTerm hs n
  refine ⟨fun hnk ↦ ?_, fun hnk_eq ↦ ?_, fun hkn ↦ ?_⟩
  · rw [optimalMZRelConst_def]
    exact Quadrature.mzRelConst_threeTerm_gauss_lt hs hk hnk
  · subst hnk_eq
    rw [optimalMZLower_def, optimalMZUpper_def, optimalMZRelConst_def]
    exact ⟨Quadrature.mzLowerConst_threeTerm_gauss_eq_zero hs hk,
      Quadrature.mzUpperConst_threeTerm_gauss_eq_one hs hk,
      Quadrature.mzRelConst_threeTerm_gauss_eq hs hk⟩
  · have hlow0 := Quadrature.mzLowerConst_threeTerm_gauss_eq_zero_of_le hs hk hkn
    have hrel1 := Quadrature.one_le_mzRelConst_threeTerm_gauss_of_le hs hk hkn
    refine ⟨?_, ?_, fun η hη hacc ↦ ?_, fun A B hMZ ↦ ?_⟩
    · rw [optimalMZLower_def]; exact hlow0
    · rw [optimalMZRelConst_def]; exact hrel1
    · have hrel := hacc.toHasWeakMZRelError
      rw [hs.restrict_Icc_eq_self] at hrel
      exact Quadrature.not_hasWeakMZRelError_threeTerm_gauss_of_le hs hk hkn hη hrel
    · have hb := (hasWeakMZProperty_iff_optimal hΦ (V := V) rfl).mp hMZ
      rw [optimalMZLower_def, hlow0] at hb
      exact lt_irrefl 0 (hb.1.trans_le hb.2.2.1)

/-- Characterization of worst-case degree-$k$ polynomials for a $k$-point Gaussian rule on $(s, w)$:
for a unit-$L^2_w(s)$ polynomial $p = \sum_{j=0}^k c_j \psi_j$ ($\sum_j c_j^2 = 1$), the worst-case
discrepancy $|I(p^2) - S_k(p^2)| = 1$ holds if and only if $c_k^2 = 1$ and $c_j = 0$ for all
$j < k$, equivalently $p = \pm \psi_k$. -/
theorem remark_2_4_gaussian_worst_case_polys {s : Set ℝ} (hs_open : IsOpen s) (hs_ne : s.Nonempty)
    {w : ℝ → ℝ} (hw_meas : AEMeasurable w (volume.restrict s)) (hw_pos : ∀ x ∈ s, 0 < w x)
    {k : ℕ} (hk : 1 ≤ k) {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : Quadrature.IsL2Orthonormal
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (w x))).restrict s)
      (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      domainIntegral (volume.withDensity (fun x ↦ ENNReal.ofReal (w x))) s (fun x ↦ q.eval x) =
        cubatureEval u z (fun x ↦ q.eval x))
    {c : Fin (k + 1) → ℝ} (hc : ∑ j : Fin (k + 1), c j ^ 2 = 1) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
    let p : ℝ → ℝ := fun x ↦ ∑ j : Fin (k + 1), c j * (ψ j).eval x
    (|domainIntegral μ s (fun x ↦ p x ^ 2) - cubatureEval u z (fun x ↦ p x ^ 2)| = 1 ↔
        c ⟨k, Nat.lt_succ_self k⟩ ^ 2 = 1 ∧ ∀ j : Fin (k + 1), j.val < k → c j = 0) ∧
      ((c ⟨k, Nat.lt_succ_self k⟩ ^ 2 = 1 ∧ ∀ j : Fin (k + 1), j.val < k → c j = 0) ↔
        p = (fun x ↦ (ψ k).eval x) ∨ p = fun x ↦ -(ψ k).eval x) := by
  dsimp only
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
  let p : ℝ → ℝ := fun x ↦ ∑ j : Fin (k + 1), c j * (ψ j).eval x
  have hres : μ.restrict s = (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)) :=
    restrict_withDensity hs_open.measurableSet _
  have hΦ' : Quadrature.IsL2Orthonormal
      ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x) := hres ▸ hΦ
  have hexact' : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) =
        ∑ l : Fin k, u l * q.eval (z l) := fun q hq ↦ by
    rw [← hres, ← domainIntegral_def, hexact q hq, cubatureEval_apply]
  have hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0 :=
    eval_eq_zero_of_exact_degree_two_mul_sub_one hk hdeg hΦ'
      (fun q hq hq_deg ↦
        Quadrature.integral_eval_sq_pos_withDensity_of_isL2Orthonormal hs_open hs_ne hw_meas
          hw_pos hdeg hΦ' hq hq_deg)
      hexact'
  have hiff1 :
      |domainIntegral μ s (fun x ↦ p x ^ 2) - cubatureEval u z (fun x ↦ p x ^ 2)| = 1 ↔
        c ⟨k, Nat.lt_succ_self k⟩ ^ 2 = 1 ∧ ∀ j : Fin (k + 1), j.val < k → c j = 0 := by
    rw [domainIntegral_def, hres, cubatureEval_sq_eq_quadInner,
      Quadrature.abs_integral_sq_sub_quadInner_gauss_eq_one_iff hk hdeg hΦ' hroot hexact' hc,
      and_comm, sq_eq_one_iff]
  refine ⟨hiff1, ?_⟩
  constructor
  · rintro ⟨hck, hzero⟩
    have hp_eq (x : ℝ) : p x = c ⟨k, Nat.lt_succ_self k⟩ * (ψ k).eval x := by
      dsimp [p]
      rw [Fin.sum_univ_castSucc]
      have hsum0 : ∑ i : Fin k, c i.castSucc * (ψ i.castSucc).eval x = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hzero i.castSucc i.isLt]
      rw [hsum0, zero_add]
      rfl
    rcases sq_eq_one_iff.mp hck with h1 | hm1
    · left; ext x; change p x = _; rw [hp_eq x, h1, one_mul]
    · right; ext x; change p x = _; rw [hp_eq x, hm1, neg_one_mul]
  · intro hpm
    refine hiff1.mp ?_
    have hp_sq : (fun x ↦ p x ^ 2) = fun x ↦ (ψ k).eval x ^ 2 := by
      rcases hpm with hp1 | hp2
      · ext x; dsimp [p]; rw [congrFun hp1 x]
      · ext x; dsimp [p]; rw [congrFun hp2 x, neg_sq]
    have hI : domainIntegral μ s (fun x ↦ p x ^ 2) = 1 := by
      rw [hp_sq, domainIntegral_def]
      exact hΦ.integral_sq_self ⟨k, Nat.lt_succ_self k⟩
    have hS : cubatureEval u z (fun x ↦ p x ^ 2) = 0 := by
      rw [hp_sq, cubatureEval_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hroot l]
    rw [hI, hS, sub_zero, abs_one]

/-- Three-term orthonormal system companion to `remark_2_4_gaussian_worst_case_polys` at $n = k$. -/
theorem remark_2_4_threeTerm_gaussian_worst_case_polys {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k : ℕ} (hk : 1 ≤ k)
    {c : Fin (k + 1) → ℝ} (hc : ∑ j : Fin (k + 1), c j ^ 2 = 1) :
    let u := Polynomial.gaussWeight hs hk
    let z := Polynomial.gaussNode hs hk
    let q : ℝ → ℝ := fun x ↦ ∑ j : Fin (k + 1), c j * (p j).eval x
    (|domainIntegral μ (Set.Icc a b) (fun x ↦ q x ^ 2) - cubatureEval u z (fun x ↦ q x ^ 2)| = 1 ↔
        c ⟨k, Nat.lt_succ_self k⟩ ^ 2 = 1 ∧ ∀ j : Fin (k + 1), j.val < k → c j = 0) ∧
      ((c ⟨k, Nat.lt_succ_self k⟩ ^ 2 = 1 ∧ ∀ j : Fin (k + 1), j.val < k → c j = 0) ↔
        q = (fun x ↦ (p k).eval x) ∨ q = fun x ↦ -(p k).eval x) := by
  dsimp only
  let u := Polynomial.gaussWeight hs hk
  let z := Polynomial.gaussNode hs hk
  let q : ℝ → ℝ := fun x ↦ ∑ j : Fin (k + 1), c j * (p j).eval x
  have hiff1 :
      |domainIntegral μ (Set.Icc a b) (fun x ↦ q x ^ 2) - cubatureEval u z (fun x ↦ q x ^ 2)| = 1 ↔
        c ⟨k, Nat.lt_succ_self k⟩ ^ 2 = 1 ∧ ∀ j : Fin (k + 1), j.val < k → c j = 0 := by
    rw [domainIntegral_def, hs.restrict_Icc_eq_self, cubatureEval_sq_eq_quadInner,
      Quadrature.abs_integral_sq_sub_quadInner_threeTerm_gauss_eq_one_iff hs hk hc,
      and_comm, sq_eq_one_iff]
  refine ⟨hiff1, ?_⟩
  constructor
  · rintro ⟨hck, hzero⟩
    have hq_eq (x : ℝ) : q x = c ⟨k, Nat.lt_succ_self k⟩ * (p k).eval x := by
      dsimp [q]
      rw [Fin.sum_univ_castSucc]
      have hsum0 : ∑ i : Fin k, c i.castSucc * (p i.castSucc).eval x = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hzero i.castSucc i.isLt]
      rw [hsum0, zero_add]
      rfl
    rcases sq_eq_one_iff.mp hck with h1 | hm1
    · left; ext x; change q x = _; rw [hq_eq x, h1, one_mul]
    · right; ext x; change q x = _; rw [hq_eq x, hm1, neg_one_mul]
  · intro hpm
    refine hiff1.mp ?_
    have hq_sq : (fun x ↦ q x ^ 2) = fun x ↦ (p k).eval x ^ 2 := by
      rcases hpm with hp1 | hp2
      · ext x; dsimp [q]; rw [congrFun hp1 x]
      · ext x; dsimp [q]; rw [congrFun hp2 x, neg_sq]
    have hI : domainIntegral μ (Set.Icc a b) (fun x ↦ q x ^ 2) = 1 := by
      rw [hq_sq, domainIntegral_def, hs.restrict_Icc_eq_self]
      simpa [sq] using hs.integral_eval_mul k k
    have hS : cubatureEval u z (fun x ↦ q x ^ 2) = 0 := by
      rw [hq_sq, cubatureEval_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by
        have hz := Polynomial.eval_gaussNode hs hk l
        simp [z, hz]
    rw [hI, hS, sub_zero, abs_one]

/-- Helper restricting `Measure.pi μ` to a product box `Set.univ.pi s` whenever each coordinate
measure vanishes outside `s r`. -/
private lemma restrict_pi_box_eq_self {d : ℕ} {μ : Fin d → Measure ℝ}
    [∀ r, IsFiniteMeasure (μ r)] {s : Fin d → Set ℝ} (hs : ∀ r : Fin d, μ r (s r)ᶜ = 0) :
    (Measure.pi μ).restrict (Set.univ.pi s) = Measure.pi μ := by
  classical
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  have hsub : {y : Fin d → ℝ | y ∉ Set.univ.pi s} ⊆
      ⋃ r : Fin d, Set.univ.pi (Function.update (fun _ : Fin d ↦ Set.univ) r (s r)ᶜ) := by
    intro y hy
    rw [Set.mem_ofPred_eq, Set.mem_univ_pi] at hy
    push Not at hy
    obtain ⟨r, hr⟩ := hy
    refine Set.mem_iUnion.mpr ⟨r, Set.mem_univ_pi.mpr fun i ↦ ?_⟩
    by_cases hir : i = r
    · subst hir; simpa [Function.update_self] using hr
    · simp [Function.update_of_ne hir]
  refine measure_mono_null hsub (measure_iUnion_null fun r ↦ ?_)
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hs r])

/-- Tensor-product Gaussian cubature barrier on product measures `Measure.pi μ` in arbitrary
dimension $d$ (including $d = 2$ boxes $(a, b) \times (c, d)$): whenever some coordinate $r$ has
$1 \le k_r \le n$, the tensor-product rule `(Quadrature.tensorWeights u, Quadrature.tensorNodes z)`
has $A(n) = 0$ and $\eta(n) \ge 1$ on `Quadrature.tensorPolyFamily ψ n`, so `HasAccessoryMZBound`
fails for every $\eta < 1$ on any product domain $\prod_r s_r$ of full coordinate measure. -/
theorem remark_2_5_tensor_product_gaussian_barrier {d n : ℕ} {μ : Fin d → Measure ℝ}
    [∀ r, IsFiniteMeasure (μ r)] {s : Fin d → Set ℝ} (hs : ∀ r : Fin d, μ r (s r)ᶜ = 0)
    {k : Fin d → ℕ} {u : (r : Fin d) → Fin (k r) → ℝ}
    (hu : ∀ (r : Fin d) (l : Fin (k r)), 0 ≤ u r l) (z : (r : Fin d) → Fin (k r) → ℝ)
    {ψ : Fin d → ℕ → ℝ[X]}
    (hψ : ∀ r : Fin d,
      Quadrature.IsL2Orthonormal (μ r) (fun j : Fin (n + 1) ↦ fun x ↦ (ψ r j).eval x))
    (hroot : ∀ (r : Fin d) (l : Fin (k r)), (ψ r (k r)).eval (z r l) = 0)
    (hr : ∃ r : Fin d, 1 ≤ k r ∧ k r ≤ n) :
    let uProd := Quadrature.tensorWeights u
    let zProd := Quadrature.tensorNodes z
    let Ψ := Quadrature.tensorPolyFamily ψ n
    let Ω : Set (Fin d → ℝ) := Set.univ.pi s
    let V := Submodule.span ℝ (Set.range Ψ)
    Quadrature.IsL2Orthonormal ((Measure.pi μ).restrict Ω) Ψ ∧
      optimalMZLower uProd zProd Ψ = 0 ∧
      1 ≤ optimalMZRelConst uProd zProd Ψ ∧
      (∀ η < 1, ¬ HasAccessoryMZBound uProd zProd (Measure.pi μ) Ω V η) ∧
      ∀ A B : ℝ, ¬ HasWeakMZProperty uProd zProd (Measure.pi μ) Ω V A B := by
  dsimp only
  obtain ⟨r₀, _, hkr₀⟩ := hr
  have hbar := Quadrature.tensor_gaussian_mz_barrier hu z hψ hroot ⟨r₀, hkr₀⟩
  have hres := restrict_pi_box_eq_self hs
  have hΨ : Quadrature.IsL2Orthonormal ((Measure.pi μ).restrict (Set.univ.pi s))
      (Quadrature.tensorPolyFamily ψ n) := hres.symm ▸ hbar.1
  refine ⟨hΨ, ?_, ?_, fun η hη hacc ↦ ?_, fun A B hMZ ↦ ?_⟩
  · rw [optimalMZLower_def]; exact hbar.2.1
  · rw [optimalMZRelConst_def]; exact hbar.2.2.1
  · exact hbar.2.2.2 η hη (hres ▸ hacc.toHasWeakMZRelError)
  · have hb := (hasWeakMZProperty_iff_optimal hΨ rfl).mp hMZ
    rw [optimalMZLower_def, hbar.2.1] at hb
    exact lt_irrefl 0 (hb.1.trans_le hb.2.2.1)

/-- Tensor-product Gaussian cubature barrier for coordinate three-term orthonormal polynomial
systems on the $d$-dimensional box $\prod_{r=1}^d [a_r, b_r]$: whenever some coordinate $r$
satisfies $1 \le k_r \le n$, the product Gaussian rule has $A(n) = 0$ and $\eta(n) \ge 1$. -/
theorem remark_2_5_tensor_threeTerm_gaussian_barrier {d n : ℕ} {a b : Fin d → ℝ}
    {μ : Fin d → Measure ℝ} [∀ r, IsFiniteMeasure (μ r)] {p : Fin d → ℕ → ℝ[X]}
    {α β : Fin d → ℕ → ℝ}
    (hs : ∀ r : Fin d, Polynomial.IsThreeTermOrthonormalSystem (a r) (b r) (μ r) (p r) (α r) (β r))
    {k : Fin d → ℕ} (hk : ∀ r : Fin d, 1 ≤ k r) (hr : ∃ r : Fin d, 1 ≤ k r ∧ k r ≤ n) :
    let uProd := Quadrature.tensorWeights (fun r ↦ Polynomial.gaussWeight (hs r) (hk r))
    let zProd := Quadrature.tensorNodes (fun r ↦ Polynomial.gaussNode (hs r) (hk r))
    let Ψ := Quadrature.tensorPolyFamily p n
    let Ω : Set (Fin d → ℝ) := Set.univ.pi fun r ↦ Set.Icc (a r) (b r)
    let V := Submodule.span ℝ (Set.range Ψ)
    Quadrature.IsL2Orthonormal ((Measure.pi μ).restrict Ω) Ψ ∧
      optimalMZLower uProd zProd Ψ = 0 ∧
      1 ≤ optimalMZRelConst uProd zProd Ψ ∧
      (∀ η < 1, ¬ HasAccessoryMZBound uProd zProd (Measure.pi μ) Ω V η) ∧
      ∀ A B : ℝ, ¬ HasWeakMZProperty uProd zProd (Measure.pi μ) Ω V A B := by
  dsimp only
  obtain ⟨r₀, _, hkr₀⟩ := hr
  have hbar := Quadrature.tensor_threeTerm_gaussian_mz_barrier hs hk ⟨r₀, hkr₀⟩
  have hres := restrict_pi_box_eq_self (s := fun r ↦ Set.Icc (a r) (b r))
    (fun r ↦ (hs r).measure_compl_Icc)
  have hΨ : Quadrature.IsL2Orthonormal
      ((Measure.pi μ).restrict (Set.univ.pi fun r ↦ Set.Icc (a r) (b r)))
      (Quadrature.tensorPolyFamily p n) := hres.symm ▸ hbar.1
  refine ⟨hΨ, ?_, ?_, fun η hη hacc ↦ ?_, fun A B hMZ ↦ ?_⟩
  · rw [optimalMZLower_def]; exact hbar.2.1
  · rw [optimalMZRelConst_def]; exact hbar.2.2.1
  · exact (hbar.2.2.2 η hη).1 (hres ▸ hacc.toHasWeakMZRelError)
  · have hb := (hasWeakMZProperty_iff_optimal hΨ rfl).mp hMZ
    rw [optimalMZLower_def, hbar.2.1] at hb
    exact lt_irrefl 0 (hb.1.trans_le hb.2.2.1)

/-- Explicit bivariate box calculation $p(x, y) = \psi_k(x) / \sqrt{\mu_2((c, d))}$ on
$\Omega = (a, b) \times (c, d)$ for a tensor-product $k$-point Gaussian rule $S_k^{(1)} \otimes
S_k^{(2)}$: verifies $\|p\|_{L^2(\Omega, \mu_1 \otimes \mu_2)}^2 = 1$, $S_k(p^2) = 0$, and
$|I(p^2) - S_k(p^2)| = 1$. -/
theorem remark_2_5_box2D_witness_poly {a b c d : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (hμ₁ : μ₁ (Set.Ioo a b)ᶜ = 0)
    (hμ₂ : μ₂ (Set.Ioo c d)ᶜ = 0) (hmass₂ : 0 < μ₂.real (Set.Ioo c d))
    {k : ℕ} {u₁ u₂ z₁ z₂ : Fin k → ℝ} {ψ₁ : ℝ[X]}
    (hψ₁_norm : ∫ x, ψ₁.eval x ^ 2 ∂μ₁ = 1) (hroot₁ : ∀ l : Fin k, ψ₁.eval (z₁ l) = 0) :
    let μ : Fin 2 → Measure ℝ := ![μ₁, μ₂]
    let Ω : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ioo a b, Set.Ioo c d]
    let uProd := Quadrature.tensorWeights (k := fun _ : Fin 2 ↦ k) ![u₁, u₂]
    let zProd := Quadrature.tensorNodes (k := fun _ : Fin 2 ↦ k) ![z₁, z₂]
    let p : (Fin 2 → ℝ) → ℝ := fun y ↦ ψ₁.eval (y 0) / Real.sqrt (μ₂.real (Set.Ioo c d))
    domainL2NormSq (Measure.pi μ) Ω p = 1 ∧
      cubatureEval uProd zProd (fun y ↦ p y ^ 2) = 0 ∧
      |domainIntegral (Measure.pi μ) Ω (fun y ↦ p y ^ 2) -
          cubatureEval uProd zProd (fun y ↦ p y ^ 2)| = 1 := by
  dsimp only
  let μ : Fin 2 → Measure ℝ := fun r ↦ if r = 0 then μ₁ else μ₂
  have hμ_eq : (![μ₁, μ₂] : Fin 2 → Measure ℝ) = μ := by
    ext r; fin_cases r <;> rfl
  have hfin : ∀ r : Fin 2, IsFiniteMeasure (μ r) := fun r ↦ by
    fin_cases r <;> dsimp [μ] <;> infer_instance
  let s : Fin 2 → Set ℝ := ![Set.Ioo a b, Set.Ioo c d]
  have hs_null : ∀ r : Fin 2, μ r (s r)ᶜ = 0 := fun r ↦ by
    fin_cases r
    · exact hμ₁
    · exact hμ₂
  have hres := restrict_pi_box_eq_self (μ := μ) (s := s) hs_null
  have hm₂_univ : μ₂.real Set.univ = μ₂.real (Set.Ioo c d) := by
    have hr := Measure.restrict_eq_self_of_ae_mem (μ := μ₂) (s := Set.Ioo c d) (by
      rw [ae_iff]; exact hμ₂)
    calc μ₂.real Set.univ = (μ₂.restrict (Set.Ioo c d)).real Set.univ := by rw [hr]
      _ = μ₂.real (Set.Ioo c d) := by simp
  let p : (Fin 2 → ℝ) → ℝ := fun y ↦ ψ₁.eval (y 0) / Real.sqrt (μ₂.real (Set.Ioo c d))
  have hI : domainL2NormSq (Measure.pi ![μ₁, μ₂]) (Set.univ.pi s) p = 1 := by
    rw [hμ_eq, domainL2NormSq_def, hres]
    let f : Fin 2 → ℝ → ℝ := fun r x ↦
      if r = 0 then ψ₁.eval x ^ 2 else (1 / Real.sqrt (μ₂.real (Set.Ioo c d))) ^ 2
    have hfun : (fun y : Fin 2 → ℝ ↦ p y ^ 2) = fun y ↦ ∏ r : Fin 2, f r (y r) := by
      ext y
      simp only [Fin.prod_univ_two, f, p, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    rw [hfun, MeasureTheory.integral_fin_nat_prod_eq_prod f (μ := μ), Fin.prod_univ_two]
    simp only [f, μ, Fin.isValue, ↓reduceIte, one_ne_zero, hψ₁_norm, one_mul, integral_const,
      smul_eq_mul]
    rw [hm₂_univ, div_pow, one_pow, Real.sq_sqrt hmass₂.le, mul_one_div_cancel hmass₂.ne']
  have hS : cubatureEval (Quadrature.tensorWeights (k := fun _ : Fin 2 ↦ k) ![u₁, u₂])
      (Quadrature.tensorNodes (k := fun _ : Fin 2 ↦ k) ![z₁, z₂]) (fun y ↦ p y ^ 2) = 0 := by
    rw [cubatureEval_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [p, Quadrature.tensorNodes_apply, hroot₁ (l 0)]
  refine ⟨hI, hS, ?_⟩
  change |domainL2NormSq (Measure.pi ![μ₁, μ₂]) (Set.univ.pi s) p -
      cubatureEval (Quadrature.tensorWeights (k := fun _ : Fin 2 ↦ k) ![u₁, u₂])
        (Quadrature.tensorNodes (k := fun _ : Fin 2 ↦ k) ![z₁, z₂]) (fun y ↦ p y ^ 2)| = 1
  rw [hI, hS, sub_zero, abs_one]

end GaussianNegativeResult

end Papers.arxiv_2601_04708

end
