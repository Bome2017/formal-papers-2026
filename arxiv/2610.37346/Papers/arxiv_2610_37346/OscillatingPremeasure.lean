module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. N. Berdinsky, "Algebraic Completeness
   of Feynman Premeasures: The Henstock-Kurzweil Path Integral and Operator Wick Calculus in
   Lean 4", arXiv:2610.37346 (v1), https://arxiv.org/abs/2610.37346v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37346.WickCalculus
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Complex Cylindrical Premeasures, Free-Field HK Value, and the Gaussian-to-Oscillating Limit

Formalization of Sections 9 and 11 of Yu. N. Berdinsky, *"Algebraic Completeness of Feynman
Premeasures: The Henstock–Kurzweil Path Integral and Operator Wick Calculus in Lean 4"*
(`arXiv:2610.37346v1`), together with concrete intended-domain instantiations on the
infinite-dimensional Hilbert space `ℓ²(ℕ, ℝ)` and a coupled non-diagonal positive-definite action.

## Main declarations

- `Papers.arxiv_2610_37346.ComplexCylindricalPremeasure`,
  `Papers.arxiv_2610_37346.ComplexCylindricalPremeasure.cylinder`,
  `Papers.arxiv_2610_37346.ComplexCylindricalPremeasure.IsProjectivelyConsistent`: complex-valued
  cylindrical premeasures carried by an orthonormal mode sequence on a real inner product space and
  improper Kolmogorov projective consistency.
- `Papers.arxiv_2610_37346.oscGaussianCylindricalPremeasure`,
  `Papers.arxiv_2610_37346.oscGaussianCylindricalPremeasureNormalized`,
  `Papers.arxiv_2610_37346.oscGaussian_isProjectivelyConsistent`: oscillating Gaussian complex
  cylindrical premeasures and projective consistency of the normalized premeasure.
- `Papers.arxiv_2610_37346.cubeBox`, `Papers.arxiv_2610_37346.coe_cubeBox`,
  `Papers.arxiv_2610_37346.fresnel_multi_Ioc`,
  `Papers.arxiv_2610_37346.fresnelValue_eq_HKIntegral`: exhausting half-open boxes and
  identification of the free-field Henstock–Kurzweil integral with the Fresnel determinant value.
- `Papers.arxiv_2610_37346.gaussianToOscillating_one_dim`,
  `Papers.arxiv_2610_37346.gaussianToOscillating_premeasure`: real-time limit from damped
  Gaussian premeasures to the oscillating premeasure as `ε → 0⁺`.
- `Papers.arxiv_2610_37346.lpOrthoMode`, `Papers.arxiv_2610_37346.harmonicModeMass`,
  `Papers.arxiv_2610_37346.witness_oscGaussian_isProjectivelyConsistent`,
  `Papers.arxiv_2610_37346.coupledTwoModeAction`,
  `Papers.arxiv_2610_37346.witness_nondiagonal_fresnel`,
  `Papers.arxiv_2610_37346.witness_nondiagonal_twopoint`,
  `Papers.arxiv_2610_37346.witness_nondiagonal_fourpoint`: intended-domain non-vacuity witnesses
  on `lp (fun _ : ℕ ↦ ℝ) 2` and a coupled `2 × 2` positive-definite matrix.

## Source correspondence

`InfiniteHK3F_en.tex` (`arXiv:2610.37346v1`, Sections 9 and 11):
- `\label{ssec:cylosc}`, `\label{def:cylconsist}`: `ComplexCylindricalPremeasure`,
  `ComplexCylindricalPremeasure.cylinder`,
  `ComplexCylindricalPremeasure.IsProjectivelyConsistent`,
  `oscGaussianCylindricalPremeasure`, `oscGaussianCylindricalPremeasureNormalized`.
- `\label{thm:cylconsist}`: `oscGaussian_isProjectivelyConsistent`.
- `\label{thm:hkfresnel}`: `fresnel_multi_Ioc`, `cubeBox`, `coe_cubeBox`,
  `fresnelValue_eq_HKIntegral`.
- `\label{thm:gauss2osc}`: `gaussianToOscillating_one_dim`.
- `\label{cor:gauss2osc}`: `gaussianToOscillating_premeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoxIntegral Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2610_37346

section ComplexPremeasureAndHKValue

/-- A complex cylindrical premeasure on a real inner product space `H`, carried by an orthonormal
sequence of modes `modes : ℕ → H` and assigning a complex value `valueOf n s` to the cylinder over
each finite product region `∏_{i < n} s i`. -/
structure ComplexCylindricalPremeasure (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  /-- Orthonormal sequence of Hilbert modes. -/
  modes : ℕ → H
  /-- Orthonormality of `modes`. -/
  orthonormal : Orthonormal ℝ modes
  /-- Complex value assigned to the cylinder over `∏_{i < n} s i` in the first `n` modes. -/
  valueOf : ∀ n : ℕ, (Fin n → Set ℝ) → ℂ

namespace ComplexCylindricalPremeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cylinder in `H` over a product region `s : Fin n → Set ℝ` in the first `n` modes of `μ`. -/
def cylinder (μ : ComplexCylindricalPremeasure H) (n : ℕ) (s : Fin n → Set ℝ) : Set H :=
  {φ : H | ∀ i, HilbertCylinder.coords (fun i : Fin n ↦ μ.modes i) φ i ∈ s i}

/-- Definitional unfolding of `ComplexCylindricalPremeasure.cylinder`. -/
theorem cylinder_def (μ : ComplexCylindricalPremeasure H) (n : ℕ) (s : Fin n → Set ℝ) :
    μ.cylinder n s =
      {φ : H | ∀ i, HilbertCylinder.coords (fun i : Fin n ↦ μ.modes i) φ i ∈ s i} :=
  by rfl

@[simp]
theorem mem_cylinder (μ : ComplexCylindricalPremeasure H) (n : ℕ) (s : Fin n → Set ℝ) (φ : H) :
    φ ∈ μ.cylinder n s ↔ ∀ i, HilbertCylinder.coords (fun i : Fin n ↦ μ.modes i) φ i ∈ s i :=
  Iff.rfl

/-- Improper projective consistency of a complex cylindrical premeasure: for every `n` and every
product family `s : Fin n → Set ℝ`, `lim_{R → ∞} μ(n + 1, s × [-R, R]) = μ(n, s)`. -/
def IsProjectivelyConsistent (μ : ComplexCylindricalPremeasure H) : Prop :=
  ∀ (n : ℕ) (s : Fin n → Set ℝ),
    Tendsto (fun R : ℝ ↦ μ.valueOf (n + 1) (Fin.snoc s (Set.Icc (-R) R))) atTop
      (𝓝 (μ.valueOf n s))

@[simp]
theorem isProjectivelyConsistent_iff (μ : ComplexCylindricalPremeasure H) :
    μ.IsProjectivelyConsistent ↔
      ∀ (n : ℕ) (s : Fin n → Set ℝ),
        Tendsto (fun R : ℝ ↦ μ.valueOf (n + 1) (Fin.snoc s (Set.Icc (-R) R))) atTop
          (𝓝 (μ.valueOf n s)) :=
  by rfl

end ComplexCylindricalPremeasure

/-- Unnormalized oscillating Gaussian complex cylindrical premeasure on `H` attached to an
orthonormal mode system `e` and mode eigenvalues `a`. -/
def oscGaussianCylindricalPremeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : ℕ → H) (he : Orthonormal ℝ e) (a : ℕ → ℝ) :
    ComplexCylindricalPremeasure H where
  modes := e
  orthonormal := he
  valueOf := fun n s ↦ oscGaussianPremeasure (fun i : Fin n ↦ a i) s

@[simp]
theorem oscGaussianCylindricalPremeasure_modes {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : ℕ → H) (he : Orthonormal ℝ e) (a : ℕ → ℝ) :
    (oscGaussianCylindricalPremeasure e he a).modes = e :=
  by rfl

/-- Evaluation of `oscGaussianCylindricalPremeasure` on `n` modes. -/
theorem oscGaussianCylindricalPremeasure_valueOf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : ℕ → H) (he : Orthonormal ℝ e) (a : ℕ → ℝ)
    (n : ℕ) (s : Fin n → Set ℝ) :
    (oscGaussianCylindricalPremeasure e he a).valueOf n s =
      oscGaussianPremeasure (fun i : Fin n ↦ a i) s :=
  by rfl

/-- Normalized oscillating Gaussian complex cylindrical premeasure on `H` attached to an
orthonormal mode system `e` and mode eigenvalues `a`. -/
def oscGaussianCylindricalPremeasureNormalized {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : ℕ → H) (he : Orthonormal ℝ e) (a : ℕ → ℝ) :
    ComplexCylindricalPremeasure H where
  modes := e
  orthonormal := he
  valueOf := fun n s ↦ oscGaussianPremeasureNormalized (fun i : Fin n ↦ a i) s

@[simp]
theorem oscGaussianCylindricalPremeasureNormalized_modes {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : ℕ → H) (he : Orthonormal ℝ e) (a : ℕ → ℝ) :
    (oscGaussianCylindricalPremeasureNormalized e he a).modes = e :=
  by rfl

/-- Evaluation of `oscGaussianCylindricalPremeasureNormalized` on `n` modes. -/
theorem oscGaussianCylindricalPremeasureNormalized_valueOf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : ℕ → H) (he : Orthonormal ℝ e) (a : ℕ → ℝ)
    (n : ℕ) (s : Fin n → Set ℝ) :
    (oscGaussianCylindricalPremeasureNormalized e he a).valueOf n s =
      oscGaussianPremeasureNormalized (fun i : Fin n ↦ a i) s :=
  by rfl

/-- Projective consistency of the normalized oscillating Gaussian complex cylindrical premeasure:
for any orthonormal mode sequence `e` and positive mode masses `a_i > 0`,
`lim_{R → ∞} μ̂^{osc}(n + 1, s × [-R, R]) = μ̂^{osc}(n, s)`. -/
theorem oscGaussian_isProjectivelyConsistent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : ℕ → H) (he : Orthonormal ℝ e) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) :
    (oscGaussianCylindricalPremeasureNormalized e he a).IsProjectivelyConsistent := by
  rw [ComplexCylindricalPremeasure.isProjectivelyConsistent_iff]
  intro n s
  simp only [oscGaussianCylindricalPremeasureNormalized_valueOf]
  set b : Fin (n + 1) → ℝ := fun i ↦ a i with hb
  have hinit : Fin.init b = fun i : Fin n ↦ a i := by
    funext i
    simp [Fin.init_def, hb]
  have hposlast : 0 < b (Fin.last n) := ha _
  have hv : fresnelValue1 (b (Fin.last n)) ≠ 0 := fresnelValue1_ne_zero hposlast
  have hV : fresnelValue b = fresnelValue (Fin.init b) * fresnelValue1 (b (Fin.last n)) := by
    rw [fresnelValue_def, fresnelValue_def, Fin.prod_univ_castSucc]
    rfl
  have hlim := (oscGaussian_projectivelyConsistent b hposlast s).div_const (fresnelValue b)
  have heq : oscGaussianPremeasure (Fin.init b) s * fresnelValue1 (b (Fin.last n))
      / fresnelValue b
      = oscGaussianPremeasure (Fin.init b) s / fresnelValue (Fin.init b) := by
    conv_lhs => rw [hV]
    exact mul_div_mul_right _ _ hv
  rw [heq] at hlim
  simp only [oscGaussianPremeasureNormalized_def]
  rw [← hinit]
  exact hlim

/-- Multi-dimensional Fresnel formula along the exhaustion by half-open cubes `(-R, R]^k`. -/
theorem fresnel_multi_Ioc {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (fun R : ℝ ↦ ∫ y in Set.univ.pi (fun _ : Fin k ↦ Set.Ioc (-R) R), oscKernel a y)
      atTop (𝓝 (fresnelValue a)) := by
  have hprod : ∀ R : ℝ,
      (∫ y in Set.univ.pi (fun _ : Fin k ↦ Set.Ioc (-R) R), oscKernel a y)
        = ∏ i, ∫ t in Set.Ioc (-R) R, fresnelKernel (a i) t := by
    intro R
    rw [funext (oscKernel_def a),
      show (volume : Measure (Fin k → ℝ)) = Measure.pi fun _ ↦ volume from volume_pi,
      Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (fun i ↦ fresnelKernel (a i))
  simp_rw [hprod]
  rw [fresnelValue_def]
  refine tendsto_finsetProd _ fun i _ ↦ ?_
  have heq : ∀ R : ℝ, 0 ≤ R → (∫ t in Set.Ioc (-R) R, fresnelKernel (a i) t)
      = ∫ t in (-R)..R, fresnelKernel (a i) t := by
    intro R hR
    rw [intervalIntegral.integral_of_le (by linarith : (-R : ℝ) ≤ R)]
  refine Tendsto.congr' ?_ (fresnel_one_dim (a i) (ha i))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using (heq R hR).symm

/-- Exhausting half-open cube `I_n = (-(n + 1), n + 1]^k` as a `BoxIntegral.Box (Fin k)`. -/
def cubeBox (k n : ℕ) : Box (Fin k) where
  lower := fun _ ↦ -((n : ℝ) + 1)
  upper := fun _ ↦ (n : ℝ) + 1
  lower_lt_upper := fun _ ↦ by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

@[simp]
theorem cubeBox_lower (k n : ℕ) (i : Fin k) :
    (cubeBox k n).lower i = -((n : ℝ) + 1) :=
  by rfl

@[simp]
theorem cubeBox_upper (k n : ℕ) (i : Fin k) :
    (cubeBox k n).upper i = (n : ℝ) + 1 :=
  by rfl

/-- Carrier set of `cubeBox k n` as the product of half-open intervals `(-(n + 1), n + 1]`. -/
theorem coe_cubeBox (k n : ℕ) :
    ((cubeBox k n : Box (Fin k)) : Set (Fin k → ℝ))
      = Set.univ.pi (fun _ : Fin k ↦ Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) :=
  Box.coe_eq_pi _

/-- Identification of the free-field Henstock–Kurzweil integral with the Fresnel determinant value:
on every exhausting box `cubeBox k n`, `oscKernel a` is HK-integrable for any integration
parameters `l`, and the box integrals converge to `fresnelValue a` as `n → ∞`. -/
theorem fresnelValue_eq_HKIntegral {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i)
    (l : IntegrationParams) :
    (∀ n : ℕ, HasIntegral (cubeBox k n) l (oscKernel a)
        (volume : Measure (Fin k → ℝ)).toBoxAdditive.toSMul
        (∫ y in ((cubeBox k n : Box (Fin k)) : Set (Fin k → ℝ)), oscKernel a y))
      ∧ Tendsto (fun n : ℕ ↦
          ∫ y in ((cubeBox k n : Box (Fin k)) : Set (Fin k → ℝ)), oscKernel a y)
          atTop (𝓝 (fresnelValue a)) := by
  refine ⟨fun n ↦ freeFieldHKIntegral a (cubeBox k n) l, ?_⟩
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h := (fresnel_multi_Ioc a ha).comp hcast
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [coe_cubeBox]

end ComplexPremeasureAndHKValue

section GaussianToOscillatingLimit

/-- Gaussian-to-oscillating limit in one dimension: for all `a, R ∈ ℝ`,
`lim_{ε → 0⁺} ∫_{-R}^R exp(-(ε - i a / 2) x²) dx = ∫_{-R}^R exp(i a x² / 2) dx`. -/
theorem gaussianToOscillating_one_dim (a : ℝ) (R : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x in (-R)..R, Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in (-R)..R, fresnelKernel a x)) := by
  have hre : ∀ (ε : ℝ) (x : ℝ), (-(dEps a ε) * (x : ℂ) ^ 2).re = -ε * x ^ 2 := by
    intro ε x
    simp [dEps_def, pow_two, Complex.mul_re, Complex.mul_im]
  have hcont : ContinuousWithinAt
      (fun ε : ℝ ↦ ∫ x in (-R)..R, Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2))
      (Set.Ioi (0 : ℝ)) 0 := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ ↦ 1) ?_ ?_ ?_ ?_
    · filter_upwards with ε
      simp only [dEps_def]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
      filter_upwards with x _
      rw [Complex.norm_exp, hre]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    · exact intervalIntegrable_const
    · filter_upwards with x _
      have hc : Continuous fun ε : ℝ ↦ Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2) := by
        simp only [dEps_def]
        fun_prop
      exact hc.continuousWithinAt
  have h0 : (fun ε : ℝ ↦ ∫ x in (-R)..R, Complex.exp (-(dEps a ε) * (x : ℂ) ^ 2)) 0
      = ∫ x in (-R)..R, fresnelKernel a x :=
    intervalIntegral.integral_congr fun x _ ↦ (fresnelKernel_def a x).symm
  rw [← h0]
  exact hcont

/-- Gaussian-to-oscillating limit for finite product cubes: for all `a : Fin k → ℝ` and `R ≥ 0`,
`lim_{ε → 0⁺} ∏_{i < k} ∫_{-R}^R exp(-(ε - i a_i / 2) x²) dx = μ^{osc}([-R, R]^k)`. -/
theorem gaussianToOscillating_premeasure {k : ℕ} (a : Fin k → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun ε : ℝ ↦ ∏ i, ∫ x in (-R)..R, Complex.exp (-(dEps (a i) ε) * (x : ℂ) ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (oscGaussianPremeasure a (fun _ : Fin k ↦ Set.Icc (-R) R))) := by
  rw [oscGaussianPremeasure_eq_prod]
  have hIcc : ∀ i : Fin k, (∫ t in Set.Icc (-R) R, fresnelKernel (a i) t)
      = ∫ t in (-R)..R, fresnelKernel (a i) t := by
    intro i
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith : (-R : ℝ) ≤ R)]
  simp_rw [hIcc]
  exact tendsto_finsetProd _ fun i _ ↦ gaussianToOscillating_one_dim (a i) R

end GaussianToOscillatingLimit

section IntendedDomainWitnesses

/-- Standard orthonormal basis modes on the infinite-dimensional real Hilbert space
`ℓ²(ℕ, ℝ) = lp (fun _ : ℕ ↦ ℝ) 2`. -/
def lpOrthoMode (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)

/-- Definitional unfolding of `lpOrthoMode`. -/
theorem lpOrthoMode_def (n : ℕ) :
    lpOrthoMode n = lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) :=
  by rfl

/-- Orthonormality of `lpOrthoMode` in `ℓ²(ℕ, ℝ)`. -/
theorem orthonormal_lpOrthoMode : Orthonormal ℝ lpOrthoMode := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lpOrthoMode_def, lpOrthoMode_def, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  simp

/-- Strictly positive harmonic mode masses `a_n = n + 1` on `ℓ²(ℕ, ℝ)`. -/
def harmonicModeMass (n : ℕ) : ℝ :=
  (n : ℝ) + 1

/-- Definitional unfolding of `harmonicModeMass`. -/
theorem harmonicModeMass_def (n : ℕ) :
    harmonicModeMass n = (n : ℝ) + 1 :=
  by rfl

/-- Strict positivity `0 < harmonicModeMass n` for every `n : ℕ`. -/
theorem harmonicModeMass_pos (n : ℕ) : 0 < harmonicModeMass n := by
  rw [harmonicModeMass_def]
  positivity

/-- Concrete intended-domain witness on the infinite-dimensional separable Hilbert space
`ℓ²(ℕ, ℝ)`: the normalized oscillating Gaussian cylindrical premeasure attached to
`(lpOrthoMode, harmonicModeMass)` is projectively consistent. -/
theorem witness_oscGaussian_isProjectivelyConsistent :
    (oscGaussianCylindricalPremeasureNormalized lpOrthoMode orthonormal_lpOrthoMode
      harmonicModeMass).IsProjectivelyConsistent :=
  oscGaussian_isProjectivelyConsistent lpOrthoMode orthonormal_lpOrthoMode harmonicModeMass
    harmonicModeMass_pos

/-- Concrete coupled non-diagonal `2 × 2` real symmetric positive-definite action matrix
`[[2, 1], [1, 2]]` with off-diagonal coupling `A 0 1 = 1 ≠ 0` and eigenvalues `1, 3`. -/
def coupledTwoModeAction : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 2]]

/-- Definitional unfolding of `coupledTwoModeAction`. -/
theorem coupledTwoModeAction_def :
    coupledTwoModeAction = Matrix.of ![![2, 1], ![1, 2]] :=
  by rfl

/-- Non-vanishing off-diagonal entry of `coupledTwoModeAction`. -/
theorem coupledTwoModeAction_nondiag : coupledTwoModeAction 0 1 ≠ 0 := by
  norm_num [coupledTwoModeAction_def]

/-- Positive-definiteness of `coupledTwoModeAction`. -/
theorem coupledTwoModeAction_posDef : coupledTwoModeAction.PosDef := by
  rw [Matrix.PosDef]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [coupledTwoModeAction_def]
  · have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * coupledTwoModeAction i j * xj) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [Finsupp.sum_fintype, coupledTwoModeAction_def, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · positivity
    · positivity

/-- Intended-domain witness for `freeField_fresnel_formula_general` on the coupled non-diagonal
positive-definite matrix `coupledTwoModeAction`. -/
theorem witness_nondiagonal_fresnel :
    Tendsto (fun R : ℝ ↦ ∫ y in adaptedCube coupledTwoModeAction 0 R,
        quadKernel coupledTwoModeAction y) atTop
      (𝓝 (fresnelValueGeneral coupledTwoModeAction)) :=
  freeField_fresnel_formula_general coupledTwoModeAction coupledTwoModeAction_posDef

/-- Intended-domain witness for `freeField_two_point_HK` on the off-diagonal pair `(0, 1)` of
`coupledTwoModeAction`. -/
theorem witness_nondiagonal_twopoint :
    freeFieldTwoPointHK coupledTwoModeAction 0 1 =
      Complex.I * (freeFieldTwoPoint coupledTwoModeAction 0 1 : ℂ) :=
  freeField_two_point_HK coupledTwoModeAction coupledTwoModeAction_posDef 0 1

/-- Intended-domain witness for `freeFieldNPoint_four` on `coupledTwoModeAction`. -/
theorem witness_nondiagonal_fourpoint :
    freeFieldNPoint coupledTwoModeAction [0, 1, 0, 1] =
      -(((coupledTwoModeAction⁻¹ 0 1 * coupledTwoModeAction⁻¹ 0 1 +
          coupledTwoModeAction⁻¹ 0 0 * coupledTwoModeAction⁻¹ 1 1 +
          coupledTwoModeAction⁻¹ 0 1 * coupledTwoModeAction⁻¹ 1 0 : ℝ)) : ℂ) :=
  freeFieldNPoint_four coupledTwoModeAction coupledTwoModeAction_posDef 0 1 0 1

end IntendedDomainWitnesses

end Papers.arxiv_2610_37346
