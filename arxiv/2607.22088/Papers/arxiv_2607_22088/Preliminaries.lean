module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Meng, Bin Cheng, Jianan Li, Man-Hong
   Yung, "Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson Sampling",
   arXiv:2607.22088, https://arxiv.org/abs/2607.22088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22088.Defs
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import TauCeti.Probability.McDiarmid.Independent
import TauCeti.Probability.Moments.Azuma

/-!
# Preliminaries: Moments, Complex Gaussians, and Concentration Tools (`arXiv:2607.22088`)

Formalizes the moments of Gaussian permanents (`eq:perm_exp`, `eq:perm_var`), the equivalence
between the two formulations of the Permanent Anti-Concentration Conjecture (`conj:PACC` and
`eq:PACC_original`), and every proposition and lemma in Appendix A (`main.tex:406-515`) of
`arXiv:2607.22088`.

## Main results

* `Papers.arxiv_2607_22088.integral_permanent_ginibreComplex`: `𝔼[Per(M)] = 0` for `n ≥ 1`
  (`eq:perm_exp`, `main.tex:195`).
* `Papers.arxiv_2607_22088.integral_norm_sq_permanent_ginibreComplex`: `𝔼[|Per(M)|²] = n!`
  (`eq:perm_var`, `main.tex:196`).
* `Papers.arxiv_2607_22088.permanentAntiConcentrationConjecture_iff`: equivalence of
  `conj:PACC` and `eq:PACC_original` (`main.tex:212-224`).
* `Papers.arxiv_2607_22088.complexGaussian_eq_withDensity`: complex Gaussian PDF
  (`main.tex:422-427`).
* `Papers.arxiv_2607_22088.measureReal_norm_sub_le_complexGaussian`: complex Gaussian radial
  CDF (`prop:prob_z_circle`, `main.tex:440-447`).
* `Papers.arxiv_2607_22088.measureReal_norm_add_ge_one_properComplexGaussianScalar`: disk-shift
  anti-concentration `Pr(|z + w| ≥ 1) ≥ e⁻¹` used in `lemma:large_parent_has_large_child`.
* `Papers.arxiv_2607_22088.gaussian_littlewood_offord`: Gaussian Littlewood–Offord lemma
  (`littlewoodinequality`, `main.tex:461-469`).
* `Papers.arxiv_2607_22088.first_moment_lemma`: first-moment lemma (`lemma:first_moment`,
  `main.tex:481-488`).
* `Papers.arxiv_2607_22088.mcdiarmid_inequality`: McDiarmid's inequality (`lemma:McDiarmid`,
  `main.tex:492-506`), via `TauCeti.Probability.McDiarmid.Independent`.
* `Papers.arxiv_2607_22088.supermartingale_concentration`: bounded-increment supermartingale
  concentration (`lemma:supermartingale`, `main.tex:509-515`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Equiv Set
open TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder

namespace Papers.arxiv_2607_22088

/-! ### Moments of the permanent of a Gaussian matrix (`eq:perm_exp`, `eq:perm_var`) -/

private theorem integrable_id_properComplexGaussianScalar :
    Integrable (fun z : ℂ ↦ z) properComplexGaussianScalar := by
  have hsq := integrable_norm_sq_properComplexGaussianScalar
  have h1 : Integrable (fun z : ℂ ↦ (1 : ℝ) + ‖z‖ ^ 2) properComplexGaussianScalar :=
    (integrable_const (1 : ℝ)).add hsq
  refine h1.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  nlinarith [sq_nonneg (‖z‖ - 1)]

private theorem integral_id_properComplexGaussianScalar :
    ∫ z : ℂ, z ∂properComplexGaussianScalar = 0 := by
  rw [properComplexGaussianScalar_def,
    integral_map (measurable_pi_apply ()).aemeasurable (by fun_prop)]
  have h := congrArg (fun f : Unit → ℂ ↦ f ())
    (integral_id_properComplexGaussianMeasure (0 : Unit → ℂ) 1)
  have hclm : ∫ z : Unit → ℂ, z () ∂properComplexGaussianMeasure (0 : Unit → ℂ) 1 =
      (∫ z : Unit → ℂ, z ∂properComplexGaussianMeasure (0 : Unit → ℂ) 1) () := by
    let ev : (Unit → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) ()
    have hint : Integrable (fun z : Unit → ℂ ↦ z)
        (properComplexGaussianMeasure (0 : Unit → ℂ) 1) := by
      have hsq : Integrable (fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2)
          (properComplexGaussianMeasure (0 : Unit → ℂ) 1) := by
        simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) 1 ()
      have h1 : Integrable (fun z : Unit → ℂ ↦ (1 : ℝ) + ‖z ()‖ ^ 2)
          (properComplexGaussianMeasure (0 : Unit → ℂ) 1) := (integrable_const (1 : ℝ)).add hsq
      refine h1.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
      have hnorm : ‖z‖ = ‖z ()‖ := by
        rw [Pi.norm_def]
        simp
      rw [hnorm]
      nlinarith [sq_nonneg (‖z ()‖ - 1)]
    exact ev.integral_comp_comm hint
  change ∫ z : Unit → ℂ, z () ∂properComplexGaussianMeasure (0 : Unit → ℂ) 1 = 0
  rw [hclm]
  simp [h]

private theorem integrable_conj_properComplexGaussianScalar :
    Integrable (fun z : ℂ ↦ star z) properComplexGaussianScalar := by
  refine integrable_id_properComplexGaussianScalar.norm.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  simp

private theorem integral_conj_properComplexGaussianScalar :
    ∫ z : ℂ, star z ∂properComplexGaussianScalar = 0 := by
  have h := integral_conj (μ := properComplexGaussianScalar) (f := fun z : ℂ ↦ z)
  simpa [Complex.star_def, integral_id_properComplexGaussianScalar] using h

/-- The expectation of the permanent of an `n × n` complex Gaussian matrix vanishes for `n ≥ 1`
(`eq:perm_exp`, `main.tex:195`). -/
theorem integral_permanent_ginibreComplex {n : ℕ} (hn : 1 ≤ n) :
    ∫ M, M.permanent ∂ginibreComplex n n = 0 := by
  have hmeas : Measurable (fun z : Fin n × Fin n → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) :=
    (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℂ).measurable.comp measurable_curry
  rw [ginibreComplex_def, integral_map hmeas.aemeasurable
    (continuous_permanent.aestronglyMeasurable)]
  simp only [Matrix.permanent, Matrix.of_apply]
  have hterm : ∀ σ : Perm (Fin n),
      Integrable (fun z : Fin n × Fin n → ℂ ↦ ∏ i : Fin n, z (σ i, i))
        (Measure.pi fun _ : Fin n × Fin n ↦ properComplexGaussianScalar) ∧
      ∫ z : Fin n × Fin n → ℂ, (∏ i : Fin n, z (σ i, i))
        ∂(Measure.pi fun _ : Fin n × Fin n ↦ properComplexGaussianScalar) = 0 := by
    intro σ
    let emb : Fin n ↪ Fin n × Fin n :=
      ⟨fun i ↦ (σ i, i), fun a b h ↦ by simpa using congrArg Prod.snd h⟩
    have hmp := TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin n × Fin n ↦ properComplexGaussianScalar) emb
    have hint_pi : Integrable (fun w : Fin n → ℂ ↦ ∏ i : Fin n, w i)
        (Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) :=
      Integrable.fintype_prod (fun _ ↦ integrable_id_properComplexGaussianScalar)
    have hval_pi : ∫ w : Fin n → ℂ, (∏ i : Fin n, w i)
        ∂(Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar) = 0 := by
      rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (z : ℂ) ↦ z)]
      simp_rw [integral_id_properComplexGaussianScalar]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) rfl
    have hcomp : (fun z : Fin n × Fin n → ℂ ↦ ∏ i : Fin n, z (σ i, i)) =
        (fun w : Fin n → ℂ ↦ ∏ i : Fin n, w i) ∘ (fun z i ↦ z (emb i)) := rfl
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact hmp.integrable_comp_of_integrable hint_pi
    · have hcont : Continuous (fun w : Fin n → ℂ ↦ ∏ i : Fin n, w i) := by fun_prop
      have heq := integral_map
        (μ := Measure.pi fun _ : Fin n × Fin n ↦ properComplexGaussianScalar)
        hmp.measurable.aemeasurable hcont.aestronglyMeasurable
      rw [hmp.map_eq, hval_pi] at heq
      exact heq.symm
  rw [integral_finsetSum _ fun σ _ ↦ (hterm σ).1]
  exact Finset.sum_eq_zero fun σ _ ↦ (hterm σ).2

private theorem measurePreserving_cols_ginibreComplex (n : ℕ) :
    MeasurePreserving (fun cols : Fin n → Fin n → ℂ ↦ Matrix.of fun r c ↦ cols c r)
      (Measure.pi fun _ : Fin n ↦ rowVector n) (ginibreComplex n n) := by
  have hmeas : Measurable (fun cols : Fin n → Fin n → ℂ ↦ Matrix.of fun r c ↦ cols c r) :=
    (continuous_matrix fun r c ↦
      (continuous_apply r).comp (continuous_apply c)).measurable
  refine ⟨hmeas, ?_⟩
  rw [ginibreComplex_def]
  have hswap := (TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin n × Fin n ↦ properComplexGaussianScalar)
    (Equiv.prodComm (Fin n) (Fin n)).toEmbedding).map_eq
  have hcurry := (TauCeti.measurePreserving_curry
    (fun (_ : Fin n) (_ : Fin n) ↦ properComplexGaussianScalar)).map_eq
  rw [← hcurry, Measure.map_map hmeas
    (MeasurableEquiv.curry (Fin n) (Fin n) ℂ).measurable]
  conv_rhs => rw [← hswap]
  have hres : Measurable (fun z : Fin n × Fin n → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) :=
    (continuous_matrix fun i j ↦ continuous_apply (i, j)).measurable
  rw [Measure.map_map hres (by fun_prop)]
  congr 1

private theorem integrable_and_integral_cols_perm_pair (n : ℕ) (σ τ : Perm (Fin n)) :
    Integrable (fun cols : Fin n → Fin n → ℂ ↦
        ∏ i : Fin n, (cols i (σ i) * star (cols i (τ i))))
      (Measure.pi fun _ : Fin n ↦ rowVector n) ∧
    ∫ cols : Fin n → Fin n → ℂ, (∏ i : Fin n, (cols i (σ i) * star (cols i (τ i))))
      ∂(Measure.pi fun _ : Fin n ↦ rowVector n) = if σ = τ then 1 else 0 := by
  have hfactor : ∀ (r₁ r₂ : Fin n),
      Integrable (fun col : Fin n → ℂ ↦ col r₁ * star (col r₂)) (rowVector n) ∧
      ∫ col : Fin n → ℂ, col r₁ * star (col r₂) ∂(rowVector n) =
        if r₁ = r₂ then 1 else 0 := by
    intro r₁ r₂
    by_cases h : r₁ = r₂
    · subst h
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ properComplexGaussianScalar) r₁
      have heq : (fun col : Fin n → ℂ ↦ col r₁ * star (col r₁)) =
          (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) ∘ (fun col : Fin n → ℂ ↦ col r₁) := by
        funext col
        simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact hmp.integrable_comp_of_integrable
          (integrable_norm_sq_properComplexGaussianScalar.ofReal)
      · have hcont_sq : Continuous (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
        have hi := integral_map
          (μ := Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar)
          hmp.measurable.aemeasurable hcont_sq.aestronglyMeasurable
        rw [hmp.map_eq, integral_complex_ofReal, integral_norm_sq_properComplexGaussianScalar] at hi
        simpa [rowVector_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq] using hi.symm
    · have hmp := TauCeti.measurePreserving_eval_pair
        (fun _ : Fin n ↦ properComplexGaussianScalar) h
      have heq : (fun col : Fin n → ℂ ↦ col r₁ * star (col r₂)) =
          (fun p : ℂ × ℂ ↦ p.1 * star p.2) ∘ (fun col : Fin n → ℂ ↦ (col r₁, col r₂)) := rfl
      have hint_prod : Integrable (fun p : ℂ × ℂ ↦ p.1 * star p.2)
          (properComplexGaussianScalar.prod properComplexGaussianScalar) :=
        integrable_id_properComplexGaussianScalar.mul_prod
          integrable_conj_properComplexGaussianScalar
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact hmp.integrable_comp_of_integrable hint_prod
      · have hcont_mul : Continuous (fun p : ℂ × ℂ ↦ p.1 * star p.2) := by fun_prop
        have hi := integral_map
          (μ := Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar)
          hmp.measurable.aemeasurable hcont_mul.aestronglyMeasurable
        rw [hmp.map_eq, integral_prod_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ star z),
          integral_id_properComplexGaussianScalar, zero_mul] at hi
        simpa [rowVector_eq, h] using hi.symm
  refine ⟨Integrable.fintype_prod fun i ↦ (hfactor (σ i) (τ i)).1, ?_⟩
  rw [integral_fintype_prod_eq_prod
    (f := fun (i : Fin n) (col : Fin n → ℂ) ↦ col (σ i) * star (col (τ i)))]
  simp_rw [(hfactor _ _).2]
  by_cases hστ : σ = τ
  · subst hστ
    simp
  · simp only [hστ, ↓reduceIte]
    have hex : ∃ i : Fin n, σ i ≠ τ i := by
      by_contra hall
      push Not at hall
      exact hστ (Equiv.ext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private theorem norm_sq_permanent_cols_eq (n : ℕ) (cols : Fin n → Fin n → ℂ) :
    ‖(Matrix.of fun r c ↦ cols c r).permanent‖ ^ 2 =
      (∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
        ∏ i : Fin n, (cols i (σ i) * star (cols i (τ i)))).re := by
  have hnorm : ((‖(Matrix.of fun r c ↦ cols c r).permanent‖ ^ 2 : ℝ) : ℂ) =
      (Matrix.of fun r c ↦ cols c r).permanent * star (Matrix.of fun r c ↦ cols c r).permanent := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : ‖(Matrix.of fun r c ↦ cols c r).permanent‖ ^ 2 =
      ((Matrix.of fun r c ↦ cols c r).permanent *
        star (Matrix.of fun r c ↦ cols c r).permanent).re := by
    rw [← hnorm, Complex.ofReal_re]
  rw [hre]
  congr 1
  simp only [Matrix.permanent, Matrix.of_apply, star_sum, star_prod]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

/-- The second moment (and variance, for `n ≥ 1`) of `Per(M)` for `M ~ 𝒢^{n × n}` equals `n!`
(`eq:perm_var`, `main.tex:196`). -/
theorem integral_norm_sq_permanent_ginibreComplex (n : ℕ) :
    ∫ M, ‖M.permanent‖ ^ 2 ∂ginibreComplex n n = (Nat.factorial n : ℝ) := by
  have hcol := measurePreserving_cols_ginibreComplex n
  have hcont_perm : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ ‖M.permanent‖ ^ 2) := by
    fun_prop
  rw [← hcol.map_eq, integral_map hcol.measurable.aemeasurable hcont_perm.aestronglyMeasurable]
  simp_rw [norm_sq_permanent_cols_eq]
  have hint_sum : Integrable
      (fun cols : Fin n → Fin n → ℂ ↦
        ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
          ∏ i : Fin n, (cols i (σ i) * star (cols i (τ i))))
      (Measure.pi fun _ : Fin n ↦ rowVector n) :=
    integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
      (integrable_and_integral_cols_perm_pair n σ τ).1
  change ∫ x, Complex.reCLM
      (∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
        ∏ i : Fin n, (x i (σ i) * star (x i (τ i))))
      ∂(Measure.pi fun _ : Fin n ↦ rowVector n) = (Nat.factorial n : ℝ)
  rw [Complex.reCLM.integral_comp_comm hint_sum]
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
    (integrable_and_integral_cols_perm_pair n σ τ).1]
  simp_rw [integral_finsetSum _ fun τ _ ↦ (integrable_and_integral_cols_perm_pair n _ τ).1,
    (integrable_and_integral_cols_perm_pair n _ _).2]
  simp [Fintype.card_perm]

/-- Integrability of `‖Per(M)‖²` under `ginibreComplex n n` (used for Chebyshev in Corollary 1). -/
theorem integrable_norm_sq_permanent_ginibreComplex (n : ℕ) :
    Integrable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ ‖M.permanent‖ ^ 2) (ginibreComplex n n) := by
  have hcol := measurePreserving_cols_ginibreComplex n
  have hcont_perm : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ ‖M.permanent‖ ^ 2) := by
    fun_prop
  rw [← hcol.map_eq, integrable_map_measure hcont_perm.aestronglyMeasurable
    hcol.measurable.aemeasurable]
  have hint_sum : Integrable
      (fun cols : Fin n → Fin n → ℂ ↦
        ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
          ∏ i : Fin n, (cols i (σ i) * star (cols i (τ i))))
      (Measure.pi fun _ : Fin n ↦ rowVector n) :=
    integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦
      (integrable_and_integral_cols_perm_pair n σ τ).1
  have hre_int := Complex.reCLM.integrable_comp hint_sum
  refine hre_int.congr (ae_of_all _ fun cols ↦ ?_)
  exact (norm_sq_permanent_cols_eq n cols).symm

/-! ### Equivalence of the two PACC formulations (`conj:PACC` ↔ `eq:PACC_original`) -/

/-- The polynomial formulation `conj:PACC` (`main.tex:212-218`) is equivalent to the power-law
formulation `eq:PACC_original` (`main.tex:220-224`). -/
theorem permanentAntiConcentrationConjecture_iff :
    PermanentAntiConcentrationConjecture ↔ PermanentAntiConcentrationConjectureAlt := by
  rw [permanentAntiConcentrationConjecture_iff_exists,
    permanentAntiConcentrationConjectureAlt_iff_exists]
  constructor
  · rintro ⟨p, hp_pos, hp_bound⟩
    let d : ℕ := p.totalDegree
    let K : ℝ := 1 + ∑ m ∈ p.support, |p.coeff m|
    have hK1 : 1 ≤ K := by
      have : 0 ≤ ∑ m ∈ p.support, |p.coeff m| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    -- Bound `eval ![x, y] p ≤ K * x ^ d * (1 + y) ^ d` for `1 ≤ x`, `0 < y`.
    have heval_le : ∀ x y : ℝ, 1 ≤ x → 0 < y →
        MvPolynomial.eval ![x, y] p ≤ K * x ^ d * (1 + y) ^ d := by
      intro x y hx hy
      have hx0 : 0 ≤ x := by linarith
      have h1y : 1 ≤ 1 + y := by linarith
      rw [MvPolynomial.eval_eq']
      calc ∑ m ∈ p.support, p.coeff m * ∏ i, (![x, y] i) ^ m i
          ≤ ∑ m ∈ p.support, |p.coeff m| * (x ^ d * (1 + y) ^ d) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hprod : ∏ i : Fin 2, (![x, y] i) ^ m i = x ^ m 0 * y ^ m 1 := by
              simp [Fin.prod_univ_two]
            rw [hprod]
            have hm0 : m 0 ≤ d := by
              have hdeg : m.sum (fun _ e ↦ e) ≤ d := MvPolynomial.le_totalDegree hm
              have hle : m 0 ≤ m.sum (fun _ e ↦ e) := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
                exact Nat.le_add_right _ _
              exact hle.trans hdeg
            have hm1 : m 1 ≤ d := by
              have hdeg : m.sum (fun _ e ↦ e) ≤ d := MvPolynomial.le_totalDegree hm
              have hle : m 1 ≤ m.sum (fun _ e ↦ e) := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
                exact Nat.le_add_left _ _
              exact hle.trans hdeg
            have hpx : x ^ m 0 ≤ x ^ d := pow_le_pow_right₀ hx hm0
            have hpy : y ^ m 1 ≤ (1 + y) ^ d :=
              (pow_le_pow_left₀ hy.le (by linarith : y ≤ 1 + y) _).trans
                (pow_le_pow_right₀ h1y hm1)
            have hprod_nn : 0 ≤ x ^ m 0 * y ^ m 1 := by positivity
            calc p.coeff m * (x ^ m 0 * y ^ m 1)
                ≤ |p.coeff m| * (x ^ m 0 * y ^ m 1) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) hprod_nn
              _ ≤ |p.coeff m| * (x ^ d * (1 + y) ^ d) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hpx hpy (pow_nonneg hy.le _) (pow_nonneg hx0 _)) (abs_nonneg _)
        _ = (∑ m ∈ p.support, |p.coeff m|) * (x ^ d * (1 + y) ^ d) := by
            rw [← Finset.sum_mul]
        _ ≤ K * (x ^ d * (1 + y) ^ d) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = K * x ^ d * (1 + y) ^ d := by ring
    let β : ℝ := 1 / ((d : ℝ) + 1)
    let C : ℝ := 2 * (K * (2 : ℝ) ^ d + 1)
    have hβpos : 0 < β := by positivity
    have hCgt2 : 2 < C := by
      have : 1 ≤ K * (2 : ℝ) ^ d := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    refine ⟨C, 1, β, by linarith, zero_lt_one, hβpos, fun n hn ε hε ↦ ?_⟩
    by_cases hbig : 1 < C * (n : ℝ) ^ (1 : ℝ) * ε ^ β
    · exact lt_of_le_of_lt (measureReal_le_one) hbig
    · push Not at hbig
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hε_lt_one : ε < 1 := by
        by_contra hge
        push Not at hge
        have hpow : (1 : ℝ) ≤ ε ^ β := Real.one_le_rpow hge hβpos.le
        have : 2 < C * (n : ℝ) ^ (1 : ℝ) * ε ^ β := by
          rw [Real.rpow_one]
          have h1 : C ≤ C * (n : ℝ) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hn1 (by linarith : 0 ≤ C)
          have h2 : C * (n : ℝ) ≤ C * (n : ℝ) * ε ^ β := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C * (n : ℝ))
          exact hCgt2.trans_le (h1.trans h2)
        linarith
      let δ : ℝ := (C / 2) * (n : ℝ) * ε ^ β
      have hδpos : 0 < δ := by positivity
      have hδ_lt : δ < C * (n : ℝ) ^ (1 : ℝ) * ε ^ β := by
        rw [Real.rpow_one]
        have hpos2 : 0 < (C / 2) * (n : ℝ) * ε ^ β := hδpos
        dsimp only [δ]
        linarith
      have hδ_le_half : δ ≤ 1 / 2 := by
        rw [Real.rpow_one] at hbig
        dsimp only [δ]
        linarith
      have hinv_ge : 2 ≤ δ⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hδpos]
        linarith
      have h1plus : 1 + δ⁻¹ ≤ 2 * δ⁻¹ := by linarith
      have hpval_pos : 0 < MvPolynomial.eval ![(n : ℝ), δ⁻¹] p := hp_pos n hn δ hδpos
      have hpval_le : MvPolynomial.eval ![(n : ℝ), δ⁻¹] p ≤ ε⁻¹ := by
        have hstep1 : MvPolynomial.eval ![(n : ℝ), δ⁻¹] p ≤ K * (n : ℝ) ^ d * (2 * δ⁻¹) ^ d :=
          (heval_le n δ⁻¹ hn1 (inv_pos.mpr hδpos)).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h1plus d) (by positivity))
        have hstep2 : K * (n : ℝ) ^ d * (2 * δ⁻¹) ^ d =
            K * (2 : ℝ) ^ d * (n : ℝ) ^ d * δ⁻¹ ^ d := by ring
        rw [hstep2] at hstep1
        refine hstep1.trans ?_
        -- Show `K * 2^d * n^d * δ⁻¹^d ≤ ε⁻¹`.
        rw [inv_pow, mul_inv_le_iff₀ (pow_pos hδpos d)]
        have hδ_pow : δ ^ d = (C / 2) ^ d * (n : ℝ) ^ d * (ε ^ β) ^ d := by
          dsimp only [δ]
          rw [mul_pow, mul_pow]
        rw [hδ_pow]
        have hε_rpow : (ε ^ β) ^ d = ε ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (ε ^ β) d, ← Real.rpow_mul hε.le]
          congr 1
          dsimp only [β]
          ring
        rw [hε_rpow]
        have hε_ge : ε ≤ ε ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
          have hexp : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          simpa using Real.rpow_le_rpow_of_exponent_ge hε hε_lt_one.le hexp
        have hε_inv_ge : 1 ≤ ε⁻¹ * ε ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
          calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
            _ ≤ ε⁻¹ * ε ^ ((d : ℝ) / ((d : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hε_ge (inv_nonneg.mpr hε.le)
        rcases Nat.eq_zero_or_pos d with hd | hd
        · rw [hd]
          simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, zero_div, Real.rpow_zero]
          have hC_le_invε : C ≤ ε⁻¹ := by
            have h1 : C * (n : ℝ) * ε ≤ 1 := by
              simpa [β, hd] using hbig
            have hCn : C ≤ C * (n : ℝ) := by
              simpa only [mul_one] using mul_le_mul_of_nonneg_left hn1 (by linarith : 0 ≤ C)
            have h2 : C * ε ≤ 1 := (mul_le_mul_of_nonneg_right hCn hε.le).trans h1
            rw [← one_div, le_div_iff₀ hε]
            exact h2
          have hK_le_C : K ≤ C := by dsimp only [C]; rw [hd]; simp; linarith
          exact hK_le_C.trans hC_le_invε
        · have hC2 : K * (2 : ℝ) ^ d ≤ (C / 2) ^ d := by
            have hbase : K * (2 : ℝ) ^ d ≤ C / 2 := by dsimp only [C]; linarith
            have hC2_ge1 : 1 ≤ C / 2 := by linarith
            exact hbase.trans (by simpa using pow_le_pow_right₀ hC2_ge1 hd)
          calc K * (2 : ℝ) ^ d * (n : ℝ) ^ d
              ≤ (C / 2) ^ d * (n : ℝ) ^ d * 1 := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right hC2 (by positivity)
            _ ≤ (C / 2) ^ d * (n : ℝ) ^ d * (ε⁻¹ * ε ^ ((d : ℝ) / ((d : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hε_inv_ge (by positivity)
            _ = ε⁻¹ * ((C / 2) ^ d * (n : ℝ) ^ d * ε ^ ((d : ℝ) / ((d : ℝ) + 1))) := by ring
      have hsub :
          {M : Matrix (Fin n) (Fin n) ℂ | ‖M.permanent‖ < ε * Real.sqrt (Nat.factorial n)} ⊆
          {M : Matrix (Fin n) (Fin n) ℂ |
            ‖M.permanent‖ < Real.sqrt (Nat.factorial n) / MvPolynomial.eval ![(n : ℝ), δ⁻¹] p} := by
        intro M hM
        simp only [Set.mem_ofPred_eq] at hM ⊢
        have hle : ε ≤ (MvPolynomial.eval ![(n : ℝ), δ⁻¹] p)⁻¹ :=
          (le_inv_comm₀ hε hpval_pos).mpr hpval_le
        calc ‖M.permanent‖ < ε * Real.sqrt (Nat.factorial n) := hM
          _ ≤ (MvPolynomial.eval ![(n : ℝ), δ⁻¹] p)⁻¹ * Real.sqrt (Nat.factorial n) :=
            mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
          _ = Real.sqrt (Nat.factorial n) / MvPolynomial.eval ![(n : ℝ), δ⁻¹] p := by
            rw [div_eq_inv_mul]
      calc (ginibreComplex n n).real
              {M | ‖M.permanent‖ < ε * Real.sqrt (Nat.factorial n)}
          ≤ (ginibreComplex n n).real
              {M | ‖M.permanent‖ <
                Real.sqrt (Nat.factorial n) / MvPolynomial.eval ![(n : ℝ), δ⁻¹] p} :=
            measureReal_mono hsub
        _ < δ := hp_bound n hn δ hδpos
        _ < C * (n : ℝ) ^ (1 : ℝ) * ε ^ β := hδ_lt
  · rintro ⟨C, D, β, hC, hD, hβ, hbound⟩
    let a : ℕ := Nat.ceil (D / β)
    let b : ℕ := Nat.ceil (1 / β)
    let M : ℝ := (C + 1) ^ (1 / β)
    have hMpos : 0 < M := Real.rpow_pos_of_pos (by linarith) _
    let p : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C M * (MvPolynomial.X 0) ^ a * (1 + MvPolynomial.X 1) ^ b
    have heval : ∀ x y : ℝ, MvPolynomial.eval ![x, y] p = M * x ^ a * (1 + y) ^ b := by
      intro x y
      simp [p]
    refine ⟨p, fun n hn δ hδ ↦ ?_, fun n hn δ hδ ↦ ?_⟩
    · rw [heval]
      have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    · by_cases hδ1 : 1 < δ
      · exact lt_of_le_of_lt measureReal_le_one hδ1
      · push Not at hδ1
        rw [heval]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hp_pos : 0 < M * (n : ℝ) ^ a * (1 + δ⁻¹) ^ b := by positivity
        let ε : ℝ := (M * (n : ℝ) ^ a * (1 + δ⁻¹) ^ b)⁻¹
        have hε : 0 < ε := inv_pos.mpr hp_pos
        have hset :
            {M' : Matrix (Fin n) (Fin n) ℂ |
              ‖M'.permanent‖ < Real.sqrt (Nat.factorial n) / (M * (n : ℝ) ^ a * (1 + δ⁻¹) ^ b)} =
            {M' : Matrix (Fin n) (Fin n) ℂ |
              ‖M'.permanent‖ < ε * Real.sqrt (Nat.factorial n)} := by
          ext M'
          simp [ε, div_eq_inv_mul]
        rw [hset]
        refine (hbound n hn ε hε).trans_le ?_
        have hMβ : M ^ β = C + 1 := by
          dsimp only [M]
          rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ C + 1), one_div_mul_cancel hβ.ne',
            Real.rpow_one]
        have ha : D ≤ (a : ℝ) * β := by
          have := Nat.le_ceil (D / β)
          exact (div_le_iff₀ hβ).mp this
        have hb : 1 ≤ (b : ℝ) * β := by
          have := Nat.le_ceil (1 / β)
          exact (div_le_iff₀ hβ).mp this
        have hεβ : ε ^ β = (M ^ β)⁻¹ * ((n : ℝ) ^ ((a : ℝ) * β))⁻¹ *
            ((1 + δ⁻¹) ^ ((b : ℝ) * β))⁻¹ := by
          dsimp only [ε]
          rw [Real.inv_rpow hp_pos.le,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hMpos.le (by positivity),
            _root_.mul_inv_rev, _root_.mul_inv_rev,
            ← Real.rpow_natCast (n : ℝ) a, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (1 + δ⁻¹) b, ← Real.rpow_mul (by positivity)]
          ring
        rw [hεβ, hMβ]
        have h1 : C * (C + 1)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
        have h2 : (n : ℝ) ^ D * ((n : ℝ) ^ ((a : ℝ) * β))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le hn1 ha
        have h3 : ((1 + δ⁻¹) ^ ((b : ℝ) * β))⁻¹ ≤ δ := by
          have h1d : δ⁻¹ ≤ 1 + δ⁻¹ := by linarith
          have hge1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
          have hpow1 : δ⁻¹ ≤ (1 + δ⁻¹) ^ ((b : ℝ) * β) := by
            calc δ⁻¹ = (δ⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (δ⁻¹) ^ ((b : ℝ) * β) := Real.rpow_le_rpow_of_exponent_le hge1 hb
              _ ≤ (1 + δ⁻¹) ^ ((b : ℝ) * β) := Real.rpow_le_rpow (by positivity) h1d (by positivity)
          have := inv_anti₀ (inv_pos.mpr hδ) hpow1
          simpa using this
        calc C * (n : ℝ) ^ D * ((C + 1)⁻¹ * ((n : ℝ) ^ ((a : ℝ) * β))⁻¹ *
              ((1 + δ⁻¹) ^ ((b : ℝ) * β))⁻¹)
            = (C * (C + 1)⁻¹) * ((n : ℝ) ^ D * ((n : ℝ) ^ ((a : ℝ) * β))⁻¹) *
                ((1 + δ⁻¹) ^ ((b : ℝ) * β))⁻¹ := by ring
          _ ≤ 1 * 1 * δ := by
                have hnn : 0 ≤ (n : ℝ) ^ D * ((n : ℝ) ^ ((a : ℝ) * β))⁻¹ := by positivity
                have h12 : (C * (C + 1)⁻¹) * ((n : ℝ) ^ D * ((n : ℝ) ^ ((a : ℝ) * β))⁻¹) ≤ 1 * 1 :=
                  mul_le_mul h1 h2 hnn zero_le_one
                exact mul_le_mul h12 h3 (by positivity) (by positivity)
          _ = δ := by ring

/-! ### Appendix A.1: Complex Gaussian PDF, radial CDF, and disk shift -/

private theorem posDef_unit_of_pos {σ : ℝ} (hσ : 0 < σ) :
    (Matrix.of fun _ _ : Unit ↦ ((σ ^ 2 : ℝ) : ℂ)).PosDef := by
  have heq : (Matrix.of fun _ _ : Unit ↦ ((σ ^ 2 : ℝ) : ℂ)) =
      (σ ^ 2 : ℝ) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [heq]
  exact Matrix.PosDef.one.smul (pow_pos hσ 2)

/-- Proposition (Appendix A.1, `main.tex:422-427`): the probability density function of
`z ~ ℂ𝒩(μ, σ²)` (for `σ > 0`) is `p(z) = (π σ²)⁻¹ exp(-|z - μ|² / σ²)`. -/
theorem complexGaussian_eq_withDensity (μ : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    complexGaussian μ σ =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (complexGaussianPDFReal μ σ z)) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ ((σ ^ 2 : ℝ) : ℂ)
  have hC : C.PosDef := posDef_unit_of_pos hσ
  have hCinv : C⁻¹ () () = (((σ ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hne : (((σ ^ 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (pow_pos hσ 2).ne'
    have hmul : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (by
      rw [Matrix.det_unique]
      exact isUnit_iff_ne_zero.mpr (by simpa [C] using hne))
    have h0 := congrArg (fun M : Matrix Unit Unit ℂ ↦ M () ()) hmul
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at h0
    have hC0 : C () () = ((σ ^ 2 : ℝ) : ℂ) := rfl
    rw [hC0] at h0
    have h1 := congrArg (fun w : ℂ ↦ (((σ ^ 2 : ℝ) : ℂ))⁻¹ * w) h0
    simp only [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_one] at h1
    rw [h1, Complex.ofReal_inv]
  have hpdf : ∀ z : Unit → ℂ,
      properComplexGaussianPDF (fun _ : Unit ↦ μ) C z =
        ENNReal.ofReal (complexGaussianPDFReal μ σ (z ())) := by
    intro z
    rw [properComplexGaussianPDF_eq_ofReal]
    dsimp only
    rw [properComplexGaussianPDFReal_of_posDef _ _ hC, complexGaussianPDFReal_eq]
    congr 1
    simp only [Fintype.card_unit, pow_one, Matrix.det_unique,
      dotProduct, Matrix.mulVec, Fintype.sum_unique, Pi.star_apply, Pi.sub_apply, hCinv]
    have hdef : (default : Unit) = () := rfl
    rw [hdef]
    have hdet : (C () ()).re = σ ^ 2 := by
      simp only [C, Matrix.of_apply, Complex.ofReal_re]
    have hquad :
        (star (z () - μ) * ((((σ ^ 2)⁻¹ : ℝ) : ℂ) * (z () - μ))).re =
          ‖z () - μ‖ ^ 2 / σ ^ 2 := by
      have h1 : star (z () - μ) * ((((σ ^ 2)⁻¹ : ℝ) : ℂ) * (z () - μ)) =
          ((((σ ^ 2)⁻¹ * ‖z () - μ‖ ^ 2 : ℝ)) : ℂ) := by
        rw [← mul_assoc, mul_comm (star (z () - μ)), mul_assoc, mul_comm (star (z () - μ)),
          Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [h1, Complex.ofReal_re, div_eq_inv_mul]
    rw [hdet, hquad, neg_div]
  rw [complexGaussian_eq_map, properComplexGaussianMeasure_eq_withDensity _ hC]
  rw [show properComplexGaussianPDF (fun _ : Unit ↦ μ) C =
      fun z : Unit → ℂ ↦ ENNReal.ofReal (complexGaussianPDFReal μ σ (z ())) from funext hpdf]
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_funUnique Unit ℂ
  have hmap : (volume.withDensity fun z : Unit → ℂ ↦
      ENNReal.ofReal (complexGaussianPDFReal μ σ (e z))).map e =
      volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (complexGaussianPDFReal μ σ z) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply e.measurable hs,
      withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
      ← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding _ s]
  exact hmap

/-- Proposition (`prop:prob_z_circle`, `main.tex:440-447`): for `z ~ ℂ𝒩(μ, σ²)` with `σ > 0`
and `R ≥ 0`, `Pr(|z - μ| ≤ R) = 1 - exp(-R² / σ²)`. -/
theorem measureReal_norm_sub_le_complexGaussian (μ : ℂ) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) :
    (complexGaussian μ σ).real {z | ‖z - μ‖ ≤ R} = 1 - Real.exp (-R ^ 2 / σ ^ 2) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ ((σ ^ 2 : ℝ) : ℂ)
  have hC : C.PosSemidef := (posDef_unit_of_pos hσ).posSemidef
  have hsq : (complexGaussian μ σ).map (fun z ↦ ‖z - μ‖ ^ 2) = expMeasure (1 / σ ^ 2) := by
    have hev : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
    rw [complexGaussian_eq_map, Measure.map_map (by fun_prop) hev]
    have h := map_norm_sq_sub_eval_properComplexGaussianMeasure (fun _ : Unit ↦ μ) hC ()
    have hCdiag : (C () ()).re = σ ^ 2 := by
      simp only [C, Matrix.of_apply, Complex.ofReal_re]
    rw [hCdiag, expMeasure_map_const_mul (pow_pos hσ 2)] at h
    exact h
  have hset : {z : ℂ | ‖z - μ‖ ≤ R} = (fun z : ℂ ↦ ‖z - μ‖ ^ 2) ⁻¹' Set.Iic (R ^ 2) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    exact (sq_le_sq₀ (norm_nonneg _) hR).symm
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, hsq]
  have hrate : 0 < 1 / σ ^ 2 := by positivity
  have _ : IsProbabilityMeasure (expMeasure (1 / σ ^ 2)) := isProbabilityMeasure_expMeasure hrate
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    measureReal_Ioi_expMeasure hrate (R ^ 2), ite_eq_left (sq_nonneg R)]
  congr 2
  ring

/-- Special case of `prop:prob_z_circle` (`main.tex:446`): for `z ~ 𝒢 = ℂ𝒩(0, 1)`,
`Pr(|z| ≤ 1) = 1 - e⁻¹`. -/
theorem measureReal_norm_le_one_properComplexGaussianScalar :
    properComplexGaussianScalar.real {z : ℂ | ‖z‖ ≤ 1} = 1 - Real.exp (-1) := by
  have h := measureReal_norm_sub_le_complexGaussian 0 zero_lt_one zero_le_one
  rw [complexGaussian_zero_one] at h
  simpa using h

/-- Complementary survival probability for `z ~ 𝒢`: `Pr(|z| ≥ 1) = e⁻¹`. -/
theorem measureReal_norm_ge_one_properComplexGaussianScalar :
    properComplexGaussianScalar.real {z : ℂ | 1 ≤ ‖z‖} = Real.exp (-1) := by
  have hlt : properComplexGaussianScalar.real {z : ℂ | ‖z‖ < 1} =
      properComplexGaussianScalar.real {z : ℂ | ‖z‖ ≤ 1} := by
    have hsq : properComplexGaussianScalar.map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure 1 :=
      map_norm_sq_properComplexGaussianScalar
    have hs1 : {z : ℂ | ‖z‖ < 1} = (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Set.Iio 1 := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
      constructor
      · intro h; nlinarith [norm_nonneg z]
      · intro h; nlinarith [norm_nonneg z]
    have hs2 : {z : ℂ | ‖z‖ ≤ 1} = (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Set.Iic 1 := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
      simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg z) zero_le_one).symm
    rw [hs1, hs2, ← map_measureReal_apply (by fun_prop) measurableSet_Iio,
      ← map_measureReal_apply (by fun_prop) measurableSet_Iic, hsq]
    have hdiff : Set.Iic (1 : ℝ) = Set.Iio 1 ∪ {1} := Set.Iio_union_right.symm
    have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [hdiff, measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton 1)]
    have hsing : (expMeasure 1).real {1} = 0 := by
      rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
    rw [hsing, add_zero]
  have hcompl : {z : ℂ | 1 ≤ ‖z‖} = {z : ℂ | ‖z‖ < 1}ᶜ := by
    ext z; simp
  rw [hcompl, measureReal_compl (measurableSet_lt continuous_norm.measurable measurable_const),
    probReal_univ, hlt, measureReal_norm_le_one_properComplexGaussianScalar]
  ring

/-- 1D Gaussian shift inequality: for `v > 0`, `L ≥ 0`, and `b ≥ 0`, shifting a centered Gaussian
interval `(-L, L)` by `b` can only decrease its probability mass. -/
private theorem measureReal_Ioo_gaussianReal_le_zero {v : ℝ≥0} (hv : v ≠ 0) {L b : ℝ}
    (hL : 0 ≤ L) (hb : 0 ≤ b) :
    (gaussianReal b v).real (Set.Ioo (-L) L) ≤ (gaussianReal 0 v).real (Set.Ioo (-L) L) := by
  let g : ℝ → ℝ := fun μ ↦ (gaussianReal μ v).real (Set.Ioo (-L) L)
  have hderiv : ∀ μ : ℝ, HasDerivAt g
      (gaussianPDFReal μ v (-L) - gaussianPDFReal μ v L) μ := by
    intro μ
    have h := hasDerivAt_measureReal_gaussianReal hv
      (l := ((-L : ℝ) : EReal)) (r := (L : EReal)) (s := Set.Ioo (-L) L)
      (by exact_mod_cast (by linarith : -L ≤ L))
      (fun x hx ↦ ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩)
      (fun x hx ↦ ⟨EReal.coe_le_coe_iff.mpr hx.1.le, EReal.coe_le_coe_iff.mpr hx.2.le⟩) μ
    rw [gaussianPDFRealEReal_coe, gaussianPDFRealEReal_coe] at h
    exact h
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun μ _ ↦ (hderiv μ).continuousAt.continuousWithinAt)
      (fun μ _ ↦ (hderiv μ).differentiableAt.differentiableWithinAt) ?_
    intro μ hμ
    rw [interior_Ici] at hμ
    rw [(hderiv μ).deriv]
    have hpdf : gaussianPDFReal μ v (-L) ≤ gaussianPDFReal μ v L := by
      unfold gaussianPDFReal
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.exp_le_exp.mpr ?_
      have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (v : ℝ))]
      nlinarith [hL, hμ.le]
    linarith
  exact hanti Set.self_mem_Ici hb hb

/-- Disk-shift anti-concentration for the standard complex Gaussian `z ~ 𝒢`: for every center
shift `w : ℂ`, `Pr(|z + w| ≥ 1) ≥ e⁻¹` (the core analytic estimate behind
`lemma:large_parent_has_large_child`, `main.tex:561-565`). -/
theorem measureReal_norm_add_ge_one_properComplexGaussianScalar (w : ℂ) :
    Real.exp (-1) ≤ properComplexGaussianScalar.real {z : ℂ | 1 ≤ ‖z + w‖} := by
  -- Step 1: reduce to `w = (‖w‖ : ℂ)` by rotational invariance of `properComplexGaussianScalar`.
  have hrot : properComplexGaussianScalar.real {z : ℂ | 1 ≤ ‖z + w‖} =
      properComplexGaussianScalar.real {z : ℂ | 1 ≤ ‖z + (‖w‖ : ℂ)‖} := by
    by_cases hw : w = 0
    · subst hw; simp
    · let u : ℂ := w / (‖w‖ : ℂ)
      have hu : ‖u‖ = 1 := by
        simp [u, div_self (norm_ne_zero_iff.mpr hw)]
      have hmp : MeasurePreserving (fun z : ℂ ↦ u * z)
          properComplexGaussianScalar properComplexGaussianScalar := by
        refine ⟨by fun_prop, ?_⟩
        have hev : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
        rw [properComplexGaussianScalar_def, Measure.map_map (by fun_prop) hev]
        have hcomp : ((fun z : ℂ ↦ u * z) ∘ fun z : Unit → ℂ ↦ z ()) =
            (fun z : Unit → ℂ ↦ z ()) ∘ (fun z : Unit → ℂ ↦ u • z) := rfl
        rw [hcomp, ← Measure.map_map hev (by fun_prop)]
        change ((properComplexGaussianMeasure (0 : Unit → ℂ) 1).map (fun z ↦ u • z)).map
            (fun z ↦ z ()) = (properComplexGaussianMeasure (0 : Unit → ℂ) 1).map (fun z ↦ z ())
        rw [properComplexGaussianMeasure_centered_rotation 1 hu]
      have hpre : (fun z : ℂ ↦ u * z) ⁻¹' {z : ℂ | 1 ≤ ‖z + w‖} =
          {z : ℂ | 1 ≤ ‖z + (‖w‖ : ℂ)‖} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hmul : u * z + w = u * (z + (‖w‖ : ℂ)) := by
          have hw_eq : u * (‖w‖ : ℂ) = w := by
            simp [u, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]
          rw [mul_add, hw_eq]
        rw [hmul, norm_mul, hu, one_mul]
      have hmeas : MeasurableSet {z : ℂ | 1 ≤ ‖z + w‖} :=
        measurableSet_le measurable_const (continuous_norm.measurable.comp (by fun_prop))
      rw [← hpre, measureReal_def, measureReal_def,
        hmp.measure_preimage hmeas.nullMeasurableSet]
  rw [hrot]
  -- Step 2: show `Pr(|z + b| < 1) ≤ Pr(|z| < 1)` for `b = ‖w‖ ≥ 0` via Fubini on `(Re z, Im z)`.
  let b : ℝ := ‖w‖
  have hb : 0 ≤ b := norm_nonneg w
  have hlt_le : properComplexGaussianScalar {z : ℂ | ‖z + (b : ℂ)‖ < 1} ≤
      properComplexGaussianScalar {z : ℂ | ‖z‖ < 1} := by
    let φ : ℂ → ℝ × ℝ := fun z ↦ (z.re, z.im)
    have hlaw : properComplexGaussianScalar.map φ =
        (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) :=
      map_re_im_properComplexGaussianScalar
    let S : ℝ → Set (ℝ × ℝ) := fun c ↦ {p : ℝ × ℝ | (p.1 + c) ^ 2 + p.2 ^ 2 < 1}
    have hpre : ∀ c : ℝ, {z : ℂ | ‖z + (c : ℂ)‖ < 1} = φ ⁻¹' S c := by
      intro c
      ext z
      simp only [S, φ, Set.mem_ofPred_eq, Set.mem_preimage]
      have hsq : ‖z + (c : ℂ)‖ ^ 2 = (z.re + c) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      constructor
      · intro h; rw [← hsq]; nlinarith [norm_nonneg (z + (c : ℂ))]
      · intro h; rw [← hsq] at h; nlinarith [norm_nonneg (z + (c : ℂ))]
    have hSmeas : ∀ c : ℝ, MeasurableSet (S c) := fun c ↦
      measurableSet_lt (by fun_prop) measurable_const
    rw [hpre b, show {z : ℂ | ‖z‖ < 1} = φ ⁻¹' S 0 by simpa using hpre 0,
      ← Measure.map_apply (by fun_prop) (hSmeas b),
      ← Measure.map_apply (by fun_prop) (hSmeas 0),
      hlaw, Measure.prod_apply_symm (hSmeas b), Measure.prod_apply_symm (hSmeas 0)]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ^ 2 < 1
    · let L : ℝ := Real.sqrt (1 - y ^ 2)
      have hL : 0 < L := Real.sqrt_pos.mpr (sub_pos.mpr hy)
      have hslice : ∀ c : ℝ, (fun x : ℝ ↦ (x, y)) ⁻¹' S c =
          (fun x ↦ x + c) ⁻¹' Set.Ioo (-L) L := by
        intro c
        ext x
        simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
        have hL2 : L ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (sub_pos.mpr hy).le
        constructor
        · intro h
          have hx2 : (x + c) ^ 2 < L ^ 2 := by linarith
          have habs : |x + c| < L := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hL.le]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) hx2
          exact abs_lt.mp habs
        · rintro ⟨h1, h2⟩
          have habs : |x + c| < L := abs_lt.mpr ⟨h1, h2⟩
          have hx2 : (x + c) ^ 2 < L ^ 2 := by
            rw [← sq_abs (x + c)]
            exact sq_lt_sq' (by linarith [abs_nonneg (x + c)]) habs
          linarith
      rw [hslice b, hslice 0]
      have hshift : gaussianReal 0 (1 / 2) ((fun x ↦ x + b) ⁻¹' Set.Ioo (-L) L) =
          gaussianReal b (1 / 2) (Set.Ioo (-L) L) := by
        rw [← Measure.map_apply (by fun_prop) measurableSet_Ioo,
          gaussianReal_map_add_const, zero_add]
      have hshift0 : gaussianReal 0 (1 / 2) ((fun x ↦ x + 0) ⁻¹' Set.Ioo (-L) L) =
          gaussianReal 0 (1 / 2) (Set.Ioo (-L) L) := by simp
      rw [hshift, hshift0]
      have hreal := measureReal_Ioo_gaussianReal_le_zero
        (v := (1 / 2 : ℝ≥0)) (by norm_num) hL.le hb
      rw [measureReal_def, measureReal_def] at hreal
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
    · have hempty : ∀ c : ℝ, (fun x : ℝ ↦ (x, y)) ⁻¹' S c = ∅ := by
        intro c
        ext x
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_lt]
        nlinarith [sq_nonneg (x + c)]
      rw [hempty b, hempty 0]
  have hcompl : ∀ c : ℝ, {z : ℂ | 1 ≤ ‖z + (c : ℂ)‖} = {z : ℂ | ‖z + (c : ℂ)‖ < 1}ᶜ := by
    intro c; ext z; simp
  rw [hcompl b, measureReal_compl (measurableSet_lt (by fun_prop) measurable_const), probReal_univ]
  have hreal_le : properComplexGaussianScalar.real {z : ℂ | ‖z + (b : ℂ)‖ < 1} ≤
      properComplexGaussianScalar.real {z : ℂ | ‖z‖ < 1} :=
    ENNReal.toReal_mono (measure_ne_top _ _) hlt_le
  have h0 : 1 - properComplexGaussianScalar.real {z : ℂ | ‖z‖ < 1} = Real.exp (-1) := by
    have hc : {z : ℂ | 1 ≤ ‖z‖} = {z : ℂ | ‖z‖ < 1}ᶜ := by ext z; simp
    rw [← measureReal_norm_ge_one_properComplexGaussianScalar, hc,
      measureReal_compl (measurableSet_lt (by fun_prop) measurable_const), probReal_univ]
  linarith

/-! ### Appendix A.2: Gaussian Littlewood–Offord, First Moment, McDiarmid, Supermartingale -/

/-- Exact Gaussian Littlewood–Offord bound (`littlewoodinequality`, `main.tex:461-477`):
if `v : Fin m → ℂ` has at least `k ≥ 1` entries with `|v_i| ≥ λ > 0` and `a ~ 𝒢^m`, then for all
`r > 0`, `Pr(|∑ a_i v_i| ≤ r λ) ≤ 1 - exp(-r² / k) ≤ r² / k`. -/
theorem gaussian_littlewood_offord_exp {m k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (v : Fin m → ℂ) (hv : k ≤ (Finset.univ.filter fun i ↦ lam ≤ ‖v i‖).card)
    {r : ℝ} (hr : 0 < r) :
    (rowVector m).real {a : Fin m → ℂ | ‖∑ i, a i * v i‖ ≤ r * lam} ≤
      1 - Real.exp (-r ^ 2 / k) := by
  let S : ℝ := ∑ i : Fin m, ‖v i‖ ^ 2
  have hS_ge : (k : ℝ) * lam ^ 2 ≤ S := by
    calc (k : ℝ) * lam ^ 2
        ≤ ((Finset.univ.filter fun i ↦ lam ≤ ‖v i‖).card : ℝ) * lam ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (sq_nonneg lam)
      _ = ∑ _ ∈ Finset.univ.filter fun i ↦ lam ≤ ‖v i‖, lam ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter fun i ↦ lam ≤ ‖v i‖, ‖v i‖ ^ 2 :=
          Finset.sum_le_sum fun i hi ↦
            pow_le_pow_left₀ hlam.le (Finset.mem_filter.mp hi).2 2
      _ ≤ S := Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge
  let σ : ℝ := Real.sqrt S
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hS_pos
  have hσ_sq : σ ^ 2 = S := Real.sq_sqrt hS_pos.le
  -- Compute the law of `a ↦ ∑ i, a i * v i` using `map_affine_properComplexGaussianMeasure`.
  let L : Matrix Unit (Fin m) ℂ := Matrix.of fun _ i ↦ v i
  have hlaw : (rowVector m).map (fun a : Fin m → ℂ ↦ ∑ i, a i * v i) = complexGaussian 0 σ := by
    rw [rowVector_eq, ← properComplexGaussianMeasure_zero_one_eq_pi]
    have hcomp : (fun a : Fin m → ℂ ↦ ∑ i, a i * v i) =
        (fun z : Unit → ℂ ↦ z ()) ∘ (fun a : Fin m → ℂ ↦ L *ᵥ a + 0) := by
      funext a
      simp [L, Matrix.mulVec, dotProduct, mul_comm]
    have hev : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
    rw [hcomp, ← Measure.map_map hev (by fun_prop),
      map_affine_properComplexGaussianMeasure (0 : Fin m → ℂ) Matrix.PosSemidef.one L 0,
      complexGaussian_eq_map]
    congr 2
    · ext; simp
    · ext _ _
      simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply]
      have hterm : ∀ i : Fin m, v i * star (v i) = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, hσ_sq]
      rfl
  have hpre : {a : Fin m → ℂ | ‖∑ i, a i * v i‖ ≤ r * lam} =
      (fun a : Fin m → ℂ ↦ ∑ i, a i * v i) ⁻¹' {z : ℂ | ‖z - 0‖ ≤ r * lam} := by
    ext a; simp
  rw [hpre, ← map_measureReal_apply (by fun_prop)
    (measurableSet_le (by fun_prop) measurable_const), hlaw,
    measureReal_norm_sub_le_complexGaussian 0 hσ_pos (by positivity), hσ_sq]
  have hexp : -r ^ 2 / (k : ℝ) ≤ -(r * lam) ^ 2 / S := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_div_iff₀ hS_pos hk_pos]
    calc (r * lam) ^ 2 * (k : ℝ) = r ^ 2 * ((k : ℝ) * lam ^ 2) := by ring
      _ ≤ r ^ 2 * S := mul_le_mul_of_nonneg_left hS_ge (sq_nonneg r)
  linarith [Real.exp_le_exp.mpr hexp]

/-- Lemma (`littlewoodinequality`, `main.tex:461-469`): Gaussian Littlewood–Offord inequality
with explicit constant `1`: `Pr(|∑ a_i v_i| ≤ r λ) ≤ r² / k`. -/
theorem gaussian_littlewood_offord {m k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (v : Fin m → ℂ) (hv : k ≤ (Finset.univ.filter fun i ↦ lam ≤ ‖v i‖).card)
    {r : ℝ} (hr : 0 < r) :
    (rowVector m).real {a : Fin m → ℂ | ‖∑ i, a i * v i‖ ≤ r * lam} ≤ r ^ 2 / k := by
  refine (gaussian_littlewood_offord_exp hk hlam v hv hr).trans ?_
  have h1 := Real.add_one_le_exp (-r ^ 2 / (k : ℝ))
  have h2 : -r ^ 2 / (k : ℝ) = -(r ^ 2 / (k : ℝ)) := neg_div (k : ℝ) (r ^ 2)
  linarith

/-- Lemma (`lemma:first_moment`, `main.tex:481-488`, Tao–Vu Lemma 2.1): if `E_1, ..., E_m` are
events with `Pr(E_i) ≥ 1 - δ`, then for any `c > 0`, at most `c m` of them fail with
probability at least `1 - δ / c`. -/
theorem first_moment_lemma {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) {E : Fin m → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) {δ c : ℝ} (hc : 0 < c)
    (hprob : ∀ i, 1 - δ ≤ μ.real (E i)) :
    1 - δ / c ≤
      μ.real {ω | (∑ i : Fin m, (E i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ c * m} := by
  let X : Ω → ℝ := fun ω ↦ ∑ i : Fin m, (E i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω
  have hX_meas : Measurable X :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hE i).compl
  have hX_int : Integrable X μ :=
    integrable_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hE i).compl
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦
    Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hEX : ∫ ω, X ω ∂μ ≤ m * δ := by
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hE i).compl]
    calc ∑ i : Fin m, ∫ ω, (E i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
        = ∑ i : Fin m, μ.real (E i)ᶜ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_indicator (hE i).compl, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∑ _ : Fin m, δ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [measureReal_compl (hE i), probReal_univ]
          linarith [hprob i]
      _ = m * δ := by simp
  have hmarkov : c * (m : ℝ) * μ.real {ω | c * (m : ℝ) < X ω} ≤ ∫ ω, X ω ∂μ := by
    have hgt_meas : MeasurableSet {ω | c * (m : ℝ) < X ω} :=
      measurableSet_lt measurable_const hX_meas
    calc c * (m : ℝ) * μ.real {ω | c * (m : ℝ) < X ω}
        = ∫ _ in {ω | c * (m : ℝ) < X ω}, c * (m : ℝ) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | c * (m : ℝ) < X ω}, X ω ∂μ :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hX_int.integrableOn
            hgt_meas fun ω hω ↦ le_of_lt hω
      _ ≤ ∫ ω, X ω ∂μ :=
          setIntegral_le_integral hX_int (ae_of_all _ hX_nn)
  have hfail : μ.real {ω | c * (m : ℝ) < X ω} ≤ δ / c := by
    have hle : c * (m : ℝ) * μ.real {ω | c * (m : ℝ) < X ω} ≤ m * δ := hmarkov.trans hEX
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [le_div_iff₀ hc]
    nlinarith
  have hcompl : {ω | X ω ≤ c * (m : ℝ)} = {ω | c * (m : ℝ) < X ω}ᶜ := by
    ext ω; simp
  rw [hcompl, measureReal_compl (measurableSet_lt measurable_const hX_meas), probReal_univ]
  linarith

/-- Cardinality form of `first_moment_lemma` when membership in `E i` is decidable. -/
theorem first_moment_lemma_card {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) {E : Fin m → Set Ω}
    [∀ i, DecidablePred (· ∈ E i)] (hE : ∀ i, MeasurableSet (E i)) {δ c : ℝ}
    (hc : 0 < c) (hprob : ∀ i, 1 - δ ≤ μ.real (E i)) :
    1 - δ / c ≤
      μ.real {ω | ((Finset.univ.filter fun i : Fin m ↦ ω ∉ E i).card : ℝ) ≤ c * m} := by
  have hset : {ω | ((Finset.univ.filter fun i : Fin m ↦ ω ∉ E i).card : ℝ) ≤ c * m} =
      {ω | (∑ i : Fin m, (E i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ c * m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.indicator_apply, Set.mem_compl_iff]
    rw [Finset.sum_boole]
  rw [hset]
  exact first_moment_lemma hm hE hc hprob

/-- Lemma (`lemma:McDiarmid`, `main.tex:492-506`): McDiarmid's bounded-differences inequality
for independent random variables, recalling
`ProbabilityTheory.iIndepFun.measureReal_abs_sub_integral_ge_le_of_bounded_differences` from
`TauCeti.Probability.McDiarmid.Independent`. -/
theorem mcdiarmid_inequality {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {X : ∀ i, Ω → β i}
    (h : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) (f : (∀ i, β i) → ℝ) (hf : Measurable f)
    (σ : ι → ℝ≥0)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ σ i)
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | α ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-2 * α ^ 2 / ∑ i, (σ i : ℝ) ^ 2) :=
  h.measureReal_abs_sub_integral_ge_le_of_bounded_differences hX f hf σ hbd hα

/-- Conditional exponential moment bound for a bounded supermartingale increment:
if `|X| ≤ c` a.s. and `μ[X | m] ≤ 0` a.s., then for `t ≥ 0`,
`μ[exp(t X) | m] ≤ exp(c² t² / 2)` a.s. -/
private theorem condExp_exp_mul_le_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X : Ω → ℝ} {c : ℝ} (hc : 0 < c) (hX : AEMeasurable X μ)
    (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ c) (hsuper : μ[X | m] ≤ᵐ[μ] 0) {t : ℝ} (ht : 0 ≤ t) :
    μ[fun ω ↦ Real.exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (c ^ 2 * t ^ 2 / 2) := by
  have hIcc : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-c) c := hbound.mono fun _ h ↦ abs_le.mp h
  have hX_int : Integrable X μ := Integrable.of_mem_Icc (-c) c hX hIcc
  have hint : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX hIcc
  have hab : -c < c := by linarith
  let A : ℝ := (c * Real.exp (t * (-c)) - (-c) * Real.exp (t * c)) / (c - (-c))
  let B : ℝ := (Real.exp (t * c) - Real.exp (t * (-c))) / (c - (-c))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    refine div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by linarith)
  have hint2 : Integrable (fun ω ↦ A + B * X ω) μ :=
    (integrable_const A).add (hX_int.const_mul B)
  have h1 := condExp_mono (m := m) hint hint2
    (hIcc.mono fun ω hω ↦ Real.exp_mul_le_add_mul hab hω t)
  have h2 := condExp_add (m := m) (integrable_const A) (hX_int.const_mul B)
  have h3 := condExp_smul (m := m) (μ := μ) B X
  rw [condExp_const hm] at h2
  have hA_le : A ≤ Real.exp (c ^ 2 * t ^ 2 / 2) := by
    have hch := TauCeti.Probability.chord_le_exp (a := -c) (b := c) (by linarith) hc.le hab t
    have hnn : (((‖c - -c‖₊ : ℝ) / 2) ^ 2) = c ^ 2 := by
      simp only [coe_nnNorm, Real.norm_eq_abs]
      have : c - -c = 2 * c := by ring
      rw [this, abs_of_pos (by positivity)]
      ring
    rw [hnn] at hch
    exact hch
  filter_upwards [h1, h2, h3, hsuper] with ω h1 h2 h3 h4
  have h3' : μ[fun x ↦ B * X x | m] ω = B * μ[X | m] ω := h3
  have h4' : μ[X | m] ω ≤ 0 := h4
  have hBX : B * μ[X | m] ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB_nn h4'
  have h2' : μ[fun ω ↦ A + B * X ω | m] ω = A + B * μ[X | m] ω := by
    change μ[(fun _ ↦ A) + fun x ↦ B * X x | m] ω = A + B * μ[X | m] ω
    rw [h2, Pi.add_apply, h3']
  calc μ[fun ω ↦ Real.exp (t * X ω) | m] ω
      ≤ μ[fun ω ↦ A + B * X ω | m] ω := h1
    _ = A + B * μ[X | m] ω := h2'
    _ ≤ A := by linarith
    _ ≤ Real.exp (c ^ 2 * t ^ 2 / 2) := hA_le

/-- Lemma (`lemma:supermartingale`, `main.tex:509-515`): bounded-increment supermartingale
concentration inequality. If `W_0, ..., W_m` is adapted to `ℱ`, integrable, satisfies
`𝔼[W_{i+1} | ℱ_i] ≤ W_i` and `|W_{i+1} - W_i| ≤ c` a.s. for all `i < m`, then for all `λ ≥ 0`,
`Pr(W_m - W_0 ≥ λ) ≤ exp(-λ² / (2 c² m))`. -/
theorem supermartingale_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h_adapted : StronglyAdapted ℱ W)
    (h_int : ∀ i ≤ m, Integrable (W i) μ)
    (h_super : ∀ i < m, μ[W (i + 1) | ℱ i] ≤ᵐ[μ] W i)
    (h_step : ∀ i < m, ∀ᵐ ω ∂μ, |W (i + 1) ω - W i ω| ≤ c)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam ≤ W m ω - W 0 ω} ≤ Real.exp (-lam ^ 2 / (2 * c ^ 2 * m)) := by
  -- Handle degenerate cases `m = 0` or `c = 0` first.
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [sub_self, Nat.cast_zero, mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [sq, zero_mul, mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  -- Non-degenerate case `m > 0`, `c > 0`: prove MGF bound `∫ exp(t (W_k - W_0)) ≤ exp(k c² t² / 2)`
  -- for all `t ≥ 0` and `k ≤ m` by induction on `k`.
  have hmgf : ∀ t : ℝ, 0 ≤ t → ∀ k ≤ m,
      Integrable (fun ω ↦ Real.exp (t * (W k ω - W 0 ω))) μ ∧
      ∫ ω, Real.exp (t * (W k ω - W 0 ω)) ∂μ ≤ Real.exp ((k : ℝ) * c ^ 2 * t ^ 2 / 2) := by
    intro t ht k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp, ?_⟩
      simp
    | succ k ih =>
      intro hkm
      have hk_lt : k < m := Nat.lt_of_succ_le hkm
      obtain ⟨hS_int, hS_le⟩ := ih (Nat.le_of_succ_le hkm)
      let S : Ω → ℝ := fun ω ↦ W k ω - W 0 ω
      let X : Ω → ℝ := fun ω ↦ W (k + 1) ω - W k ω
      have hSm : StronglyMeasurable[ℱ k] S :=
        (h_adapted k).sub ((h_adapted 0).mono (ℱ.mono (Nat.zero_le k)))
      have hXm : Measurable X :=
        ((h_adapted (k + 1)).mono (ℱ.le (k + 1))).measurable.sub
          ((h_adapted k).mono (ℱ.le k)).measurable
      have hX_Icc : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-c) c :=
        (h_step k hk_lt).mono fun _ h ↦ abs_le.mp h
      have hX_super : μ[X | ℱ k] ≤ᵐ[μ] 0 := by
        have hsub := condExp_sub (m := ℱ k) (h_int (k + 1) hkm) (h_int k (Nat.le_of_succ_le hkm))
        have hself : μ[W k | ℱ k] = W k := condExp_of_stronglyMeasurable (ℱ.le k) (h_adapted k)
          (h_int k (Nat.le_of_succ_le hkm))
        filter_upwards [hsub, h_super k hk_lt] with ω hsub_ω hsup_ω
        have h1 : μ[X | ℱ k] ω = μ[W (k + 1) | ℱ k] ω - W k ω := by
          change μ[W (k + 1) - W k | ℱ k] ω = μ[W (k + 1) | ℱ k] ω - W k ω
          rw [hsub_ω, Pi.sub_apply, hself]
        change μ[X | ℱ k] ω ≤ 0
        linarith
      have hcond := condExp_exp_mul_le_of_supermartingale (ℱ.le k) hc_pos hXm.aemeasurable
        (h_step k hk_lt) hX_super ht
      have hXexp_int : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
        integrable_exp_mul_of_mem_Icc hXm.aemeasurable hX_Icc
      have hZ_meas : AEStronglyMeasurable[ℱ k] (fun ω ↦ Real.exp (t * S ω)) μ :=
        Real.continuous_exp.comp_aestronglyMeasurable (hSm.aestronglyMeasurable.const_mul t)
      have hSX_int : Integrable (fun ω ↦ Real.exp (t * S ω) * Real.exp (t * X ω)) μ := by
        refine hS_int.mul_bdd (c := Real.exp (t * c))
          (hXm.aemeasurable.const_mul t).exp.aestronglyMeasurable ?_
        filter_upwards [h_step k hk_lt] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) ht
      have hsplit : (fun ω ↦ Real.exp (t * (W (k + 1) ω - W 0 ω))) =
          fun ω ↦ Real.exp (t * S ω) * Real.exp (t * X ω) := by
        funext ω
        rw [← Real.exp_add]
        congr 1
        dsimp only [S, X]
        ring
      refine ⟨hsplit ▸ hSX_int, ?_⟩
      rw [hsplit]
      calc ∫ ω, Real.exp (t * S ω) * Real.exp (t * X ω) ∂μ
          ≤ Real.exp (c ^ 2 * t ^ 2 / 2) * ∫ ω, Real.exp (t * S ω) ∂μ :=
            TauCeti.MeasureTheory.integral_mul_le_of_condExp_le (ℱ.le k) hZ_meas
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hS_int hXexp_int hSX_int hcond
        _ ≤ Real.exp (c ^ 2 * t ^ 2 / 2) * Real.exp ((k : ℝ) * c ^ 2 * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hS_le (Real.exp_pos _).le
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * c ^ 2 * t ^ 2 / 2) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
  -- Optimize `t = lam / (m * c²)` in the exponential Markov bound `measure_ge_le_exp_mul_mgf`.
  let t : ℝ := lam / ((m : ℝ) * c ^ 2)
  have ht : 0 ≤ t := div_nonneg hlam (by positivity)
  obtain ⟨hint_t, hle_t⟩ := hmgf t ht m le_rfl
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ W m ω - W 0 ω) lam ht hint_t
  calc μ.real {ω | lam ≤ W m ω - W 0 ω}
      ≤ Real.exp (-t * lam) * mgf (fun ω ↦ W m ω - W 0 ω) μ t := hmarkov
    _ ≤ Real.exp (-t * lam) * Real.exp ((m : ℝ) * c ^ 2 * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hle_t (Real.exp_pos _).le
    _ = Real.exp (-lam ^ 2 / (2 * c ^ 2 * (m : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [t]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp [hm_ne, hc_ne]
        ring

end Papers.arxiv_2607_22088
