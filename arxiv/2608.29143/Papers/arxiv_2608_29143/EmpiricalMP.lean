module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola, Oscar Peralta,
   "Least Variability in a Polynomial-Square Class of Rational Kernels", arXiv:2608.29143,
   https://arxiv.org/abs/2608.29143. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2608_29143.GaussLaguerre
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
public import TauCeti.Probability.Distributions.MarchenkoPastur.Moments

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Empirical Laguerre Zero Measure and Marchenko--Pastur Limit

This module formalizes under standard Lean axioms the empirical measure of normalized Laguerre
polynomial zeros, its moment convergence to the Catalan numbers via Jacobi matrix walk counting,
its weak convergence and interval probability convergence to the unit-ratio Marchenko--Pastur
law, the local Marchenko--Pastur mass lower bound around `2`, and the exact half-line cumulative
distribution value at `2`.

## Main declarations

* `Papers.arxiv_2608_29143.empiricalLaguerreMeasure`,
  `Papers.arxiv_2608_29143.isProbabilityMeasure_empiricalLaguerreMeasure`,
  `Papers.arxiv_2608_29143.integral_pow_empiricalLaguerreMeasure`,
  `Papers.arxiv_2608_29143.empiricalLaguerreProb`,
  `Papers.arxiv_2608_29143.marchenkoPasturOneProb`: empirical normalized Laguerre zero
  measures, their moments, and probability measure wrappers.
* `Papers.arxiv_2608_29143.sum_laguerreNode_pow_eq_trace_pow`,
  `Papers.arxiv_2608_29143.tendsto_trace_laguerreJacobiMatrix_pow_div`,
  `Papers.arxiv_2608_29143.tendsto_integral_pow_empiricalLaguerreMeasure`: spectral trace-power
  identity and Catalan moment limit via walk expansion of the Laguerre Jacobi matrix.
* `Papers.arxiv_2608_29143.tendsto_empiricalLaguerreProb`,
  `Papers.arxiv_2608_29143.tendsto_empiricalLaguerreMeasure_Icc`,
  `Papers.arxiv_2608_29143.tendsto_empiricalLaguerreMeasure_Iic`: weak convergence to the
  unit-ratio Marchenko--Pastur law and continuity-set interval probability convergence.
* `Papers.arxiv_2608_29143.marchenkoPastur_one_Icc_two_ge`,
  `Papers.arxiv_2608_29143.marchenkoPastur_one_Icc_two_pos`,
  `Papers.arxiv_2608_29143.marchenkoPastur_one_Iic_two_eq`: explicit interval mass bounds
  around `2` and the closed-form half-line distribution value `1 / 2 + 1 / π` at `2`.

## Source correspondence

* `main-square-class_CME.tex` (Section 8,
  ):
  - Empirical measure `\nu_n = n^{-1} \sum_{j=1}^n \delta_{x_{j,n}/n}`:
    `empiricalLaguerreMeasure`, `empiricalLaguerreProb`.
  - Weak convergence `\nu_n \Rightarrow \nu_{\mathrm{MP}}` and `\eqref{asy:eq:continuity}`:
    `tendsto_empiricalLaguerreProb`, `tendsto_empiricalLaguerreMeasure_Icc`,
    `tendsto_empiricalLaguerreMeasure_Iic`.
  - Proof of : positive local mass `\mu_\varepsilon > 0`
    (`marchenkoPastur_one_Icc_two_pos`, `marchenkoPastur_one_Icc_two_ge`) and limiting index
    proportion `F_{\mathrm{MP}}(2) = 1 / 2 + 1 / \pi` (`marchenkoPastur_one_Iic_two_eq`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2608_29143

/-! ### Section 1: Empirical Normalized Laguerre Zero Measure -/

/-- The empirical measure `ν_n = n⁻¹ ∑_{r} δ_{x_{r,n} / n}` of the normalized Laguerre zeros for
`1 ≤ n`, extended by `Measure.dirac 0` at `n = 0` so that every index yields a probability
measure. -/
noncomputable def empiricalLaguerreMeasure (n : ℕ) : Measure ℝ :=
  if n = 0 then Measure.dirac 0
  else ENNReal.ofReal (n : ℝ)⁻¹ • ∑ r : Fin n, Measure.dirac (laguerreNode n r / (n : ℝ))

/-- Definitional expansion of `empiricalLaguerreMeasure`. -/
theorem empiricalLaguerreMeasure_def (n : ℕ) :
    empiricalLaguerreMeasure n =
      if n = 0 then Measure.dirac 0
      else ENNReal.ofReal (n : ℝ)⁻¹ • ∑ r : Fin n, Measure.dirac (laguerreNode n r / (n : ℝ)) :=
  rfl

/-- At `n = 0`, `empiricalLaguerreMeasure 0` reduces to the Dirac mass at `0`. -/
@[simp]
theorem empiricalLaguerreMeasure_zero :
    empiricalLaguerreMeasure 0 = Measure.dirac 0 :=
  ite_eq_left rfl

/-- For `1 ≤ n`, `empiricalLaguerreMeasure n` is the normalized sum of Dirac masses at
`laguerreNode n r / n`. -/
theorem empiricalLaguerreMeasure_of_pos {n : ℕ} (hn : 1 ≤ n) :
    empiricalLaguerreMeasure n =
      ENNReal.ofReal (n : ℝ)⁻¹ • ∑ r : Fin n, Measure.dirac (laguerreNode n r / (n : ℝ)) :=
  ite_eq_right (by omega)

private lemma sum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma integrable_sum_measure' {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (f : ℝ → ℝ) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add_measure
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_measure' {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (f : ℝ → ℝ) (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure (hf i (Finset.mem_insert_self i s))
        (integrable_sum_measure' s μ f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Measurable-set evaluation of `empiricalLaguerreMeasure n` for `1 ≤ n`. -/
theorem empiricalLaguerreMeasure_apply {n : ℕ} (hn : 1 ≤ n) (s : Set ℝ) :
    empiricalLaguerreMeasure n s =
      ENNReal.ofReal (n : ℝ)⁻¹ * ∑ r : Fin n, s.indicator 1 (laguerreNode n r / (n : ℝ)) := by
  rw [empiricalLaguerreMeasure_of_pos hn, smul_apply, smul_eq_mul, sum_measure_apply]
  refine congrArg (ENNReal.ofReal (n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  exact Measure.dirac_apply (laguerreNode n r / (n : ℝ)) s

/-- `empiricalLaguerreMeasure n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_empiricalLaguerreMeasure (n : ℕ) :
    IsProbabilityMeasure (empiricalLaguerreMeasure n) where
  measure_univ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [empiricalLaguerreMeasure_apply hn Set.univ]
      simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ hn'.ne', ENNReal.ofReal_one]

/-- Every point in the support of `empiricalLaguerreMeasure n` lies in `[0, 4]`. -/
theorem ae_mem_Icc_empiricalLaguerreMeasure (n : ℕ) :
    ∀ᵐ x ∂empiricalLaguerreMeasure n, x ∈ Set.Icc (0 : ℝ) 4 := by
  rw [MeasureTheory.ae_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · change empiricalLaguerreMeasure n (Set.Icc (0 : ℝ) 4)ᶜ = 0
    rw [empiricalLaguerreMeasure_apply hn (Set.Icc (0 : ℝ) 4)ᶜ]
    have hzero : ∀ r : Fin n,
        (Set.Icc (0 : ℝ) 4)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (laguerreNode n r / (n : ℝ)) = 0 := by
      intro r
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpos : 0 < laguerreNode n r := laguerreNode_pos n r
      have hlt : laguerreNode n r < 4 * (n : ℝ) := laguerreNode_lt_four_mul hn r
      have hmem : laguerreNode n r / (n : ℝ) ∈ Set.Icc (0 : ℝ) 4 := by
        refine ⟨div_nonneg hpos.le hn'.le, ?_⟩
        rw [div_le_iff₀ hn']
        exact hlt.le
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) 1
    simp only [hzero, Finset.sum_const_zero, mul_zero]

/-- Every monomial `x ↦ x ^ k` is integrable against `empiricalLaguerreMeasure n`. -/
theorem integrable_pow_empiricalLaguerreMeasure (n k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (empiricalLaguerreMeasure n) := by
  refine memLp_one_iff_integrable.1 <|
    memLp_of_bounded (a := 0) (b := (4 : ℝ) ^ k) ?_ (by fun_prop) 1
  filter_upwards [ae_mem_Icc_empiricalLaguerreMeasure n] with x hx
  exact ⟨pow_nonneg hx.1 k, pow_le_pow_left₀ hx.1 hx.2 k⟩

/-- For `1 ≤ n`, the `k`-th moment of `empiricalLaguerreMeasure n` equals
`(∑ r : Fin n, laguerreNode n r ^ k) / n ^ (k + 1)`. -/
theorem integral_pow_empiricalLaguerreMeasure {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∫ x, x ^ k ∂empiricalLaguerreMeasure n =
      (∑ r : Fin n, laguerreNode n r ^ k) / (n : ℝ) ^ (k + 1) := by
  rw [empiricalLaguerreMeasure_of_pos hn, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : ℝ ↦ x ^ k) (Measure.dirac (laguerreNode n r / (n : ℝ))) :=
    fun r _ ↦ integrable_dirac (by norm_num)
  rw [integral_sum_measure' Finset.univ _ _ hint]
  simp_rw [integral_dirac, div_pow, ← Finset.sum_div]
  rw [smul_eq_mul]
  ring

/-- For `1 ≤ n` and any set `s : Set ℝ`, `(empiricalLaguerreMeasure n s).toReal` equals the
proportion of normalized Laguerre zeros lying in `s`. -/
theorem empiricalLaguerreMeasure_toReal_eq_card_div {n : ℕ} (hn : 1 ≤ n) (s : Set ℝ)
    [DecidablePred (fun r : Fin n ↦ laguerreNode n r / (n : ℝ) ∈ s)] :
    (empiricalLaguerreMeasure n s).toReal =
      ((Finset.univ.filter (fun r : Fin n ↦ laguerreNode n r / (n : ℝ) ∈ s)).card : ℝ) /
        (n : ℝ) := by
  rw [empiricalLaguerreMeasure_apply hn s, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have hind : ∀ r : Fin n, s.indicator (1 : ℝ → ℝ≥0∞) (laguerreNode n r / (n : ℝ)) =
      if laguerreNode n r / (n : ℝ) ∈ s then 1 else 0 := by
    intro r
    split_ifs with hr
    · exact Set.indicator_of_mem hr 1
    · exact Set.indicator_of_notMem hr 1
  have hsum : (∑ r : Fin n, s.indicator (1 : ℝ → ℝ≥0∞) (laguerreNode n r / (n : ℝ))) =
      ((Finset.univ.filter (fun r : Fin n ↦ laguerreNode n r / (n : ℝ) ∈ s)).card : ℝ≥0∞) := by
    simp_rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- For `1 ≤ n` and `a, b : ℝ`, `(empiricalLaguerreMeasure n (Set.Icc a b)).toReal` equals the
normalized count of Laguerre zeros in `[a * n, b * n]`. -/
theorem empiricalLaguerreMeasure_Icc_toReal {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    (empiricalLaguerreMeasure n (Set.Icc a b)).toReal =
      ((Finset.univ.filter (fun r : Fin n ↦
        a ≤ laguerreNode n r / (n : ℝ) ∧ laguerreNode n r / (n : ℝ) ≤ b)).card : ℝ) /
        (n : ℝ) :=
  empiricalLaguerreMeasure_toReal_eq_card_div hn (Set.Icc a b)

/-- For `1 ≤ n` and `b : ℝ`, `(empiricalLaguerreMeasure n (Set.Iic b)).toReal` equals the
normalized count of Laguerre zeros at most `b * n`. -/
theorem empiricalLaguerreMeasure_Iic_toReal {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    (empiricalLaguerreMeasure n (Set.Iic b)).toReal =
      ((Finset.univ.filter (fun r : Fin n ↦ laguerreNode n r / (n : ℝ) ≤ b)).card : ℝ) /
        (n : ℝ) :=
  empiricalLaguerreMeasure_toReal_eq_card_div hn (Set.Iic b)

/-- The empirical normalized Laguerre zero measure packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def empiricalLaguerreProb (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨empiricalLaguerreMeasure n, isProbabilityMeasure_empiricalLaguerreMeasure n⟩

/-- Definitional expansion of `empiricalLaguerreProb`. -/
theorem empiricalLaguerreProb_def (n : ℕ) :
    empiricalLaguerreProb n =
      ⟨empiricalLaguerreMeasure n,
        isProbabilityMeasure_empiricalLaguerreMeasure n⟩ :=
  rfl

/-- The unit-ratio Marchenko--Pastur law packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def marchenkoPasturOneProb : ProbabilityMeasure ℝ :=
  ⟨TauCeti.Probability.marchenkoPastur 1, inferInstance⟩

/-- Definitional expansion of `marchenkoPasturOneProb`. -/
theorem marchenkoPasturOneProb_def :
    marchenkoPasturOneProb = ⟨TauCeti.Probability.marchenkoPastur 1, inferInstance⟩ :=
  rfl

/-! ### Section 2: Trace--Eigenvalue Identity and Catalan Moment Limit -/

/-- The sum of `k`-th powers of the Laguerre zeros equals
`Matrix.trace (laguerreJacobiMatrix n ^ k)`. -/
theorem sum_laguerreNode_pow_eq_trace_pow (n k : ℕ) :
    ∑ r : Fin n, laguerreNode n r ^ k = Matrix.trace (laguerreJacobiMatrix n ^ k) := by
  classical
  have hJ := laguerreJacobiMatrix_isHermitian n
  have hspec : laguerreJacobiMatrix n =
      (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal hJ.eigenvalues *
        star (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hJ.spectral_theorem
  have hU_left : star (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hJ.eigenvectorUnitary.prop
  have hU_right : (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      star (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hJ.eigenvectorUnitary.prop
  have hpow : laguerreJacobiMatrix n ^ k =
      (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal hJ.eigenvalues ^ k *
        star (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    induction k with
    | zero =>
      simp [hU_right]
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs =>
        arg 2
        rw [hspec]
      calc
        ((hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
            Matrix.diagonal hJ.eigenvalues ^ k *
            star (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
          ((hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
            Matrix.diagonal hJ.eigenvalues *
            star (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))
          = (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
              Matrix.diagonal hJ.eigenvalues ^ k *
              (star (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
                (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
              Matrix.diagonal hJ.eigenvalues *
              star (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
            simp only [mul_assoc]
        _ = (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
              Matrix.diagonal hJ.eigenvalues ^ (k + 1) *
              star (hJ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hU_left, mul_one, pow_succ]
            simp only [mul_assoc]
  have htrace : Matrix.trace (laguerreJacobiMatrix n ^ k) =
      ∑ i : Fin n, hJ.eigenvalues i ^ k := by
    rw [hpow, Matrix.trace_mul_comm, ← mul_assoc, hU_left, one_mul, Matrix.diagonal_pow,
      Matrix.trace_diagonal]
    simp only [Pi.pow_apply]
  rw [htrace]
  choose σ hσ using laguerreNode_mem_range_eigenvalues n
  have hσ_inj : Function.Injective σ := by
    intro r₁ r₂ hr
    apply injective_laguerreNode n
    rw [← hσ r₁, ← hσ r₂, hr]
  have hσ_bij : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective σ hσ_bij
  have he : ∀ r : Fin n, hJ.eigenvalues (e r) = laguerreNode n r := hσ
  calc
    ∑ r : Fin n, laguerreNode n r ^ k
      = ∑ r : Fin n, hJ.eigenvalues (e r) ^ k :=
        Finset.sum_congr rfl fun r _ ↦ by rw [he r]
    _ = ∑ i : Fin n, hJ.eigenvalues i ^ k :=
        Fintype.sum_bijective e e.bijective _ _ fun _ ↦ rfl

private def jacobiStep (n : ℕ) (pos : Option (Fin n)) (uv : Bool × Bool) :
    Option (Fin n) × ℝ :=
  match pos with
  | none => (none, 0)
  | some i =>
    let c : ℕ := if uv.1 then (i : ℕ) - 1 else (i : ℕ)
    let w : ℝ := if uv.1 then (i : ℝ) else (i : ℝ) + 1
    let r' : ℕ := if uv.2 then c + 1 else c
    if hr' : r' < n then (some ⟨r', hr'⟩, w) else (none, 0)

private def jacobiWalk (n : ℕ) :
    ∀ k : ℕ, Fin n → (Fin k → Bool × Bool) → Option (Fin n) × ℝ
  | 0, r₀, _ => (some r₀, 1)
  | k + 1, r₀, s =>
    let step := jacobiStep n (some r₀) (s 0)
    match step.1 with
    | none => (none, 0)
    | some r₁ =>
      let rest := jacobiWalk n k r₁ (Fin.tail s)
      (rest.1, step.2 * rest.2)

private def walkDelta (uv : Bool × Bool) : ℤ :=
  (if uv.2 then 1 else 0) - (if uv.1 then 1 else 0)

private lemma jacobiMatrix_entry_decomp (n : ℕ) (r r' : Fin n) :
    laguerreJacobiMatrix n r r' =
      (if r' = r then 2 * (r : ℝ) + 1 else 0) +
      (if (r : ℕ) + 1 = r' then (r : ℝ) + 1 else 0) +
      (if (r' : ℕ) + 1 = r then (r : ℝ) else 0) := by
  rw [laguerreJacobiMatrix_apply]
  by_cases h0 : r = r'
  · subst h0
    simp
  · have h0' : r' ≠ r := fun h ↦ h0 h.symm
    by_cases h1 : (r : ℕ) + 1 = r'
    · have h2 : (r' : ℕ) + 1 ≠ (r : ℕ) := by omega
      simp [h0, h0', h1, h2]
    · by_cases h2 : (r' : ℕ) + 1 = r
      · rw [ite_eq_right h0', ite_eq_right h1, ite_eq_left h2, ite_eq_right h0,
          ite_eq_right h1, ite_eq_left h2]
        have hr : (r : ℝ) = (r' : ℝ) + 1 := by exact_mod_cast h2.symm
        rw [hr]
        ring
      · simp [h0, h0', h1, h2]

private lemma sum_laguerreJacobiMatrix_mul (n : ℕ) (r : Fin n) (f : Fin n → ℝ) :
    ∑ r' : Fin n, laguerreJacobiMatrix n r r' * f r' =
      ∑ uv : Bool × Bool,
        match (jacobiStep n (some r) uv).1 with
        | none => 0
        | some r' => (jacobiStep n (some r) uv).2 * f r' := by
  have hL1 : ∑ r' : Fin n, (if r' = r then 2 * (r : ℝ) + 1 else 0) * f r' =
      (2 * (r : ℝ) + 1) * f r := by
    simp_rw [ite_mul, zero_mul]
    simp
  have hL2 : ∑ r' : Fin n, (if (r : ℕ) + 1 = r' then (r : ℝ) + 1 else 0) * f r' =
      if h : (r : ℕ) + 1 < n then ((r : ℝ) + 1) * f ⟨(r : ℕ) + 1, h⟩ else 0 := by
    by_cases h : (r : ℕ) + 1 < n
    · rw [dite_eq_left h]
      set r₁ : Fin n := ⟨(r : ℕ) + 1, h⟩
      have heq : ∀ r' : Fin n, ((r : ℕ) + 1 = (r' : ℕ)) ↔ r' = r₁ := fun r' ↦ by
        simp [r₁, Fin.ext_iff, eq_comm]
      simp_rw [ite_mul, zero_mul, heq]
      simp
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      have hne : (r : ℕ) + 1 ≠ r' := fun heq ↦ h (heq ▸ r'.is_lt)
      simp [hne]
  have hL3 : ∑ r' : Fin n, (if (r' : ℕ) + 1 = r then (r : ℝ) else 0) * f r' =
      if h : 0 < (r : ℕ) then (r : ℝ) * f ⟨(r : ℕ) - 1, by omega⟩ else 0 := by
    by_cases h : 0 < (r : ℕ)
    · rw [dite_eq_left h]
      set r₀ : Fin n := ⟨(r : ℕ) - 1, by omega⟩
      have heq : ∀ r' : Fin n, ((r' : ℕ) + 1 = (r : ℕ)) ↔ r' = r₀ := fun r' ↦ by
        simp only [r₀, Fin.ext_iff]
        omega
      simp_rw [ite_mul, zero_mul, heq]
      simp
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      have hne : (r' : ℕ) + 1 ≠ r := by omega
      simp [hne]
  have hLHS : ∑ r' : Fin n, laguerreJacobiMatrix n r r' * f r' =
      (2 * (r : ℝ) + 1) * f r +
      (if h : (r : ℕ) + 1 < n then ((r : ℝ) + 1) * f ⟨(r : ℕ) + 1, h⟩ else 0) +
      (if h : 0 < (r : ℕ) then (r : ℝ) * f ⟨(r : ℕ) - 1, by omega⟩ else 0) := by
    have hcongr : ∀ r' : Fin n, laguerreJacobiMatrix n r r' * f r' =
        (if r' = r then 2 * (r : ℝ) + 1 else 0) * f r' +
        (if (r : ℕ) + 1 = r' then (r : ℝ) + 1 else 0) * f r' +
        (if (r' : ℕ) + 1 = r then (r : ℝ) else 0) * f r' := by
      intro r'
      rw [jacobiMatrix_entry_decomp]
      ring
    simp_rw [hcongr, Finset.sum_add_distrib, hL1, hL2, hL3]
  have hff : (match (jacobiStep n (some r) (false, false)).1 with
      | none => 0 | some r' => (jacobiStep n (some r) (false, false)).2 * f r') =
      ((r : ℝ) + 1) * f r := by
    simp [jacobiStep, r.is_lt]
  have hft : (match (jacobiStep n (some r) (false, true)).1 with
      | none => 0 | some r' => (jacobiStep n (some r) (false, true)).2 * f r') =
      if h : (r : ℕ) + 1 < n then ((r : ℝ) + 1) * f ⟨(r : ℕ) + 1, h⟩ else 0 := by
    by_cases h : (r : ℕ) + 1 < n
    · simp [jacobiStep, h]
    · simp [jacobiStep, h]
  have htf : (match (jacobiStep n (some r) (true, false)).1 with
      | none => 0 | some r' => (jacobiStep n (some r) (true, false)).2 * f r') =
      if h : 0 < (r : ℕ) then (r : ℝ) * f ⟨(r : ℕ) - 1, by omega⟩ else 0 := by
    have hlt : (r : ℕ) - 1 < n := by omega
    by_cases h : 0 < (r : ℕ)
    · simp [jacobiStep, hlt, h]
    · have hr0 : (r : ℕ) = 0 := by omega
      dsimp only [jacobiStep]
      by_cases hlt' : (0 : ℕ) < n <;> simp [hr0, hlt']
  have htt : (match (jacobiStep n (some r) (true, true)).1 with
      | none => 0 | some r' => (jacobiStep n (some r) (true, true)).2 * f r') =
      (r : ℝ) * f r := by
    by_cases h : 0 < (r : ℕ)
    · have h1 : (r : ℕ) - 1 + 1 = (r : ℕ) := by omega
      have hlt : (r : ℕ) - 1 + 1 < n := by omega
      have hidx : (⟨(r : ℕ) - 1 + 1, hlt⟩ : Fin n) = r := Fin.ext h1
      simp [jacobiStep, hlt, hidx]
    · have hr0 : (r : ℕ) = 0 := by omega
      dsimp only [jacobiStep]
      by_cases hlt : (1 : ℕ) < n <;> simp [hr0, hlt]
  rw [hLHS, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  rw [htt, htf, hft, hff]
  ring

private lemma sum_laguerreJacobiMatrix_pow_mul (n k : ℕ) (r₀ : Fin n) (f : Fin n → ℝ) :
    ∑ r' : Fin n, (laguerreJacobiMatrix n ^ k) r₀ r' * f r' =
      ∑ s : Fin k → Bool × Bool,
        match (jacobiWalk n k r₀ s).1 with
        | none => 0
        | some r' => (jacobiWalk n k r₀ s).2 * f r' := by
  induction k generalizing r₀ with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, jacobiWalk, Fintype.sum_unique, one_mul]
    simp_rw [ite_mul, one_mul, zero_mul, eq_comm (a := r₀)]
    simp
  | succ k ih =>
    rw [pow_succ']
    have hmul : ∑ r' : Fin n, (laguerreJacobiMatrix n * laguerreJacobiMatrix n ^ k) r₀ r' * f r' =
        ∑ r₁ : Fin n, laguerreJacobiMatrix n r₀ r₁ *
          ∑ r' : Fin n, (laguerreJacobiMatrix n ^ k) r₁ r' * f r' := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      ring
    rw [hmul, sum_laguerreJacobiMatrix_mul]
    have hstep : ∑ uv : Bool × Bool,
        (match (jacobiStep n (some r₀) uv).1 with
        | none => 0
        | some r₁ => (jacobiStep n (some r₀) uv).2 *
            ∑ r' : Fin n, (laguerreJacobiMatrix n ^ k) r₁ r' * f r') =
        ∑ uv : Bool × Bool, ∑ s : Fin k → Bool × Bool,
          match (jacobiWalk n (k + 1) r₀ (Fin.cons uv s)).1 with
          | none => 0
          | some r' => (jacobiWalk n (k + 1) r₀ (Fin.cons uv s)).2 * f r' := by
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      simp only [jacobiWalk, Fin.cons_zero, Fin.tail_cons]
      cases hst : (jacobiStep n (some r₀) uv).1 with
      | none => simp
      | some r₁ =>
        simp only
        rw [ih r₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        cases (jacobiWalk n k r₁ s).1 with
        | none => simp
        | some r' =>
          simp only
          ring
    rw [hstep, ← Fintype.sum_prod_type']
    let e := Fin.consEquiv (fun _ : Fin (k + 1) ↦ Bool × Bool)
    exact Fintype.sum_bijective e e.bijective _ _ fun _ ↦ rfl

private lemma jacobiWalk_weight_nonneg_and_le (n k : ℕ) (r₀ : Fin n)
    (s : Fin k → Bool × Bool) :
    0 ≤ (jacobiWalk n k r₀ s).2 ∧ (jacobiWalk n k r₀ s).2 ≤ (n : ℝ) ^ k := by
  induction k generalizing r₀ with
  | zero =>
    simp [jacobiWalk]
  | succ k ih =>
    simp only [jacobiWalk]
    have hstep : 0 ≤ (jacobiStep n (some r₀) (s 0)).2 ∧
        (jacobiStep n (some r₀) (s 0)).2 ≤ (n : ℝ) := by
      dsimp only [jacobiStep]
      split_ifs <;> dsimp only
      all_goals first
        | exact ⟨le_rfl, Nat.cast_nonneg _⟩
        | exact ⟨Nat.cast_nonneg _, by exact_mod_cast le_of_lt r₀.is_lt⟩
        | exact ⟨by positivity, by exact_mod_cast Nat.succ_le_of_lt r₀.is_lt⟩
    cases (jacobiStep n (some r₀) (s 0)).1 with
    | none =>
      simp only [pow_succ']
      exact ⟨le_rfl, by positivity⟩
    | some r₁ =>
      obtain ⟨h1, h2⟩ := ih r₁ (Fin.tail s)
      rw [pow_succ']
      exact ⟨mul_nonneg hstep.1 h1, mul_le_mul hstep.2 h2 h1 (Nat.cast_nonneg _)⟩

private lemma jacobiWalk_pos_invariant (n k : ℕ) (r₀ : Fin n) (s : Fin k → Bool × Bool) :
    (jacobiWalk n k r₀ s).2 = 0 ∨
      ∃ rₖ : Fin n, (jacobiWalk n k r₀ s).1 = some rₖ ∧
        (rₖ : ℤ) = (r₀ : ℤ) + ∑ j : Fin k, walkDelta (s j) := by
  induction k generalizing r₀ with
  | zero =>
    exact Or.inr ⟨r₀, rfl, by simp⟩
  | succ k ih =>
    simp only [jacobiWalk]
    by_cases hw0 : (jacobiStep n (some r₀) (s 0)).2 = 0
    · cases (jacobiStep n (some r₀) (s 0)).1 with
      | none => exact Or.inl rfl
      | some r₁ => exact Or.inl (by simp [hw0])
    · have hstep : ∃ r₁ : Fin n, (jacobiStep n (some r₀) (s 0)).1 = some r₁ ∧
          (r₁ : ℤ) = (r₀ : ℤ) + walkDelta (s 0) := by
        have hr0_lt : (r₀ : ℤ) < (n : ℤ) := by exact_mod_cast r₀.is_lt
        have hr0_ge : (0 : ℤ) ≤ (r₀ : ℤ) := Int.natCast_nonneg _
        have hr0_pos : (s 0).1 = true → (0 : ℤ) < (r₀ : ℤ) := by
          intro h1
          by_contra hle
          have hr0z : (r₀ : ℝ) = 0 := Nat.cast_eq_zero.mpr (by omega)
          exact hw0 (by dsimp only [jacobiStep]; split_ifs <;> simp [hr0z])
        by_cases h1 : (s 0).1 = true <;> by_cases h2 : (s 0).2 = true
        · have hpos : (0 : ℤ) < (r₀ : ℤ) := hr0_pos h1
          have hsub : (((r₀ : ℕ) - 1 : ℕ) : ℤ) = (r₀ : ℤ) - 1 := by omega
          dsimp only [jacobiStep] at hw0 ⊢
          simp only [h1, h2, ↓reduceIte] at hw0 ⊢
          split_ifs at hw0 ⊢
          · exact ⟨_, rfl, by simp only [walkDelta, h1, h2, ↓reduceIte]; push_cast; omega⟩
          · exact absurd rfl hw0
        · have hpos : (0 : ℤ) < (r₀ : ℤ) := hr0_pos h1
          have hsub : (((r₀ : ℕ) - 1 : ℕ) : ℤ) = (r₀ : ℤ) - 1 := by omega
          dsimp only [jacobiStep] at hw0 ⊢
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hw0 ⊢
          split_ifs at hw0 ⊢
          · exact ⟨_, rfl, by
              simp only [walkDelta, h1, h2, ↓reduceIte, Bool.false_eq_true]; omega⟩
          · exact absurd rfl hw0
        · dsimp only [jacobiStep] at hw0 ⊢
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hw0 ⊢
          split_ifs at hw0 ⊢
          · exact ⟨_, rfl, by
              simp only [walkDelta, h1, h2, ↓reduceIte, Bool.false_eq_true]; push_cast; omega⟩
          · exact absurd rfl hw0
        · dsimp only [jacobiStep] at hw0 ⊢
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hw0 ⊢
          split_ifs at hw0 ⊢
          · exact ⟨_, rfl, by
              simp only [walkDelta, h1, h2, ↓reduceIte, Bool.false_eq_true]; omega⟩
          · exact absurd rfl hw0
      rcases hstep with ⟨r₁, hr₁_eq, hr₁_val⟩
      rw [hr₁_eq]
      rcases ih r₁ (Fin.tail s) with hrest0 | ⟨rₖ, hrₖ_eq, hrₖ_val⟩
      · exact Or.inl (mul_eq_zero_of_right _ hrest0)
      · refine Or.inr ⟨rₖ, hrₖ_eq, ?_⟩
        rw [hrₖ_val, hr₁_val, Fin.sum_univ_succ]
        simp only [Fin.tail]
        ring

private def walkNatPos (r₀ : ℕ) (s : ℕ → Bool × Bool) (j : ℕ) : ℕ :=
  ((r₀ : ℤ) + ∑ i ∈ Finset.range j, walkDelta (s i)).toNat

private lemma walkNatPos_eq_of_ge {r₀ : ℕ} {s : ℕ → Bool × Bool} {j : ℕ} (hj : j ≤ r₀) :
    ((walkNatPos r₀ s j : ℕ) : ℤ) = (r₀ : ℤ) + ∑ i ∈ Finset.range j, walkDelta (s i) := by
  rw [walkNatPos, Int.toNat_of_nonneg]
  have hsum : -(j : ℤ) ≤ ∑ i ∈ Finset.range j, walkDelta (s i) := by
    calc
      -(j : ℤ) = ∑ _ ∈ Finset.range j, (-1 : ℤ) := by simp
      _ ≤ ∑ i ∈ Finset.range j, walkDelta (s i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [walkDelta]
        split_ifs <;> omega
  omega

private lemma walkNatPos_le_add {r₀ : ℕ} {s : ℕ → Bool × Bool} {j : ℕ} (hj : j ≤ r₀) :
    walkNatPos r₀ s j ≤ r₀ + j := by
  have h1 := walkNatPos_eq_of_ge (s := s) hj
  have hsum : ∑ i ∈ Finset.range j, walkDelta (s i) ≤ (j : ℤ) := by
    calc
      ∑ i ∈ Finset.range j, walkDelta (s i) ≤ ∑ _ ∈ Finset.range j, (1 : ℤ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [walkDelta]
        split_ifs <;> omega
      _ = (j : ℤ) := by simp
  omega

private lemma jacobiWalk_interior (n k : ℕ) (r₀ : Fin n) (s : Fin k → Bool × Bool)
    (hlo : k ≤ (r₀ : ℕ)) (hhi : (r₀ : ℕ) + k < n) :
    (∃ rₖ : Fin n, (jacobiWalk n k r₀ s).1 = some rₖ ∧
        (rₖ : ℤ) = (r₀ : ℤ) + ∑ j : Fin k, walkDelta (s j)) ∧
      ∀ sExt : ℕ → Bool × Bool, (∀ j : Fin k, sExt j = s j) →
        (jacobiWalk n k r₀ s).2 =
          ∏ j : Fin k,
            if (s j).1 then (walkNatPos r₀ sExt j : ℝ)
            else (walkNatPos r₀ sExt j : ℝ) + 1 := by
  induction k generalizing r₀ with
  | zero =>
    refine ⟨⟨r₀, rfl, by simp⟩, fun _ _ ↦ ?_⟩
    simp [jacobiWalk]
  | succ k ih =>
    have hstep_pos : ∃ r₁ : Fin n, (jacobiStep n (some r₀) (s 0)).1 = some r₁ ∧
        (r₁ : ℤ) = (r₀ : ℤ) + walkDelta (s 0) ∧
        (jacobiStep n (some r₀) (s 0)).2 =
          if (s 0).1 then (r₀ : ℝ) else (r₀ : ℝ) + 1 := by
      dsimp only [jacobiStep]
      have hr' : (if (s 0).2 then (if (s 0).1 then (r₀ : ℕ) - 1 else (r₀ : ℕ)) + 1
          else (if (s 0).1 then (r₀ : ℕ) - 1 else (r₀ : ℕ))) < n := by
        split_ifs <;> omega
      rw [dite_eq_left hr']
      refine ⟨_, rfl, ?_, rfl⟩
      simp only [walkDelta]
      split_ifs <;> omega
    rcases hstep_pos with ⟨r₁, hr₁_eq, hr₁_val, hw0⟩
    have hr₁_lo : k ≤ (r₁ : ℕ) := by
      simp only [walkDelta] at hr₁_val
      split_ifs at hr₁_val <;> omega
    have hr₁_hi : (r₁ : ℕ) + k < n := by
      simp only [walkDelta] at hr₁_val
      split_ifs at hr₁_val <;> omega
    obtain ⟨⟨rₖ, hrₖ_eq, hrₖ_val⟩, hprod⟩ := ih r₁ (Fin.tail s) hr₁_lo hr₁_hi
    refine ⟨⟨rₖ, ?_, ?_⟩, fun sExt hsExt ↦ ?_⟩
    · simp only [jacobiWalk, hr₁_eq, hrₖ_eq]
    · rw [hrₖ_val, hr₁_val, Fin.sum_univ_succ]
      simp only [Fin.tail]
      ring
    · simp only [jacobiWalk, hr₁_eq, hw0]
      let sExt' : ℕ → Bool × Bool := fun j ↦ sExt (j + 1)
      have hsExt' : ∀ j : Fin k, sExt' j = Fin.tail s j := by
        intro j
        simpa [sExt', Fin.tail] using hsExt j.succ
      rw [hprod sExt' hsExt', Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hpos_eq : walkNatPos r₁ sExt' j = walkNatPos r₀ sExt (j + 1) := by
        simp only [walkNatPos]
        congr 1
        simp_rw [sExt']
        have h0 : sExt 0 = s 0 := by simpa using hsExt 0
        rw [Finset.sum_range_succ', hr₁_val, h0]
        ring
      rw [hpos_eq, Fin.val_succ]
      rfl

private lemma abs_prod_sub_pow_le {k : ℕ} {f : Fin k → ℝ} {x M : ℝ}
    (hx0 : 0 ≤ x) (hxM : x ≤ M) (hf0 : ∀ j : Fin k, 0 ≤ f j) (hfM : ∀ j : Fin k, f j ≤ M)
    (hdiff : ∀ j : Fin k, |f j - x| ≤ (k : ℝ)) :
    |∏ j : Fin k, f j - x ^ k| ≤ (k : ℝ) ^ 2 * M ^ (k - 1) := by
  have hprod_bound : ∀ m : ℕ, ∀ h : Fin m → ℝ, (∀ j, 0 ≤ h j) → (∀ j, h j ≤ M) →
      ∏ j : Fin m, h j ≤ M ^ m := by
    intro m
    induction m with
    | zero =>
      intro _ _ _
      simp
    | succ m ihm =>
      intro h hh0 hhM
      rw [Fin.prod_univ_succ, pow_succ']
      exact mul_le_mul (hhM 0) (ihm (fun j ↦ h j.succ) (fun j ↦ hh0 j.succ) (fun j ↦ hhM j.succ))
        (Finset.prod_nonneg fun j _ ↦ hh0 j.succ) (hx0.trans hxM)
  have hgen : ∀ m : ℕ, ∀ g : Fin m → ℝ, (∀ j, 0 ≤ g j) → (∀ j, g j ≤ M) →
      (∀ j, |g j - x| ≤ (k : ℝ)) →
      |∏ j : Fin m, g j - x ^ m| ≤ (m : ℝ) * (k : ℝ) * M ^ (m - 1) := by
    intro m
    induction m with
    | zero =>
      intro g _ _ _
      simp
    | succ m ih =>
      intro g hg0 hgM hgdiff
      rw [Fin.prod_univ_succ, pow_succ']
      have hdecomp : g 0 * (∏ j : Fin m, g j.succ) - x * x ^ m =
          (g 0 - x) * (∏ j : Fin m, g j.succ) + x * (∏ j : Fin m, g j.succ - x ^ m) := by
        ring
      rw [hdecomp]
      have hprod_le : |∏ j : Fin m, g j.succ| ≤ M ^ m := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hg0 j.succ)]
        exact hprod_bound m (fun j ↦ g j.succ) (fun j ↦ hg0 j.succ) (fun j ↦ hgM j.succ)
      have h1 : |(g 0 - x) * ∏ j : Fin m, g j.succ| ≤ (k : ℝ) * M ^ m := by
        rw [abs_mul]
        exact mul_le_mul (hgdiff 0) hprod_le (abs_nonneg _) (Nat.cast_nonneg k)
      have h2 : |x * (∏ j : Fin m, g j.succ - x ^ m)| ≤
          M * ((m : ℝ) * (k : ℝ) * M ^ (m - 1)) := by
        rw [abs_mul, abs_of_nonneg hx0]
        exact mul_le_mul hxM
          (ih (fun j ↦ g j.succ) (fun j ↦ hg0 j.succ) (fun j ↦ hgM j.succ)
            (fun j ↦ hgdiff j.succ))
          (abs_nonneg _) (hx0.trans hxM)
      have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
      rcases m with _ | m
      · simpa using htri
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at htri ⊢
        have hpow_eq : M * (((m : ℝ) + 1) * (k : ℝ) * M ^ m) =
            ((m : ℝ) + 1) * (k : ℝ) * M ^ (m + 1) := by
          rw [pow_succ']
          ring
        rw [hpow_eq] at htri
        linarith
  have h := hgen k f hf0 hfM hdiff
  rwa [sq]

private def isBalancedWalk {m : ℕ} (s : Fin m → Bool × Bool) : Prop :=
  ∑ j : Fin m, walkDelta (s j) = 0

private instance instDecidablePredIsBalancedWalk (m : ℕ) :
    DecidablePred (isBalancedWalk (m := m)) :=
  fun s ↦ inferInstanceAs (Decidable (∑ j : Fin m, walkDelta (s j) = 0))

private lemma walkWeight_eq_zero_of_not_balanced (n m : ℕ) (r₀ : Fin n)
    {s : Fin m → Bool × Bool} (hs : ¬ isBalancedWalk s) :
    (if (jacobiWalk n m r₀ s).1 = some r₀ then (jacobiWalk n m r₀ s).2 else 0) = 0 := by
  split_ifs with hpos
  · rcases jacobiWalk_pos_invariant n m r₀ s with hw0 | ⟨rₖ, hrₖ_eq, hrₖ_val⟩
    · exact hw0
    · have heq : rₖ = r₀ := Option.some.inj (hrₖ_eq.symm.trans hpos)
      subst heq
      have hbal : isBalancedWalk s := by
        rw [isBalancedWalk]
        omega
      exact absurd hbal hs
  · rfl

private lemma abs_sum_walkWeight_sub_pow_le {n m : ℕ} (hm : 1 ≤ m)
    {s : Fin m → Bool × Bool} (hs : isBalancedWalk s) :
    |∑ r₀ : Fin n,
        (if (jacobiWalk n m r₀ s).1 = some r₀ then (jacobiWalk n m r₀ s).2 else 0) -
      ∑ r₀ : Fin n, (r₀ : ℝ) ^ m| ≤
      ((m : ℝ) ^ 2 + 2 * (m : ℝ)) * (n : ℝ) ^ m := by
  let w : Fin n → ℝ := fun r₀ ↦
    if (jacobiWalk n m r₀ s).1 = some r₀ then (jacobiWalk n m r₀ s).2 else 0
  let interior : Fin n → Prop := fun r₀ ↦ m ≤ (r₀ : ℕ) ∧ (r₀ : ℕ) + m < n
  have hsub : ∑ r₀ : Fin n, w r₀ - ∑ r₀ : Fin n, (r₀ : ℝ) ^ m =
      ∑ r₀ : Fin n, (w r₀ - (r₀ : ℝ) ^ m) :=
    (Finset.sum_sub_distrib w fun r₀ : Fin n ↦ (r₀ : ℝ) ^ m).symm
  rw [hsub]
  have htri : |∑ r₀ : Fin n, (w r₀ - (r₀ : ℝ) ^ m)| ≤
      ∑ r₀ : Fin n, |w r₀ - (r₀ : ℝ) ^ m| :=
    Finset.abs_sum_le_sum_abs _ _
  refine htri.trans ?_
  have hint_bound : ∀ r₀ : Fin n, interior r₀ →
      |w r₀ - (r₀ : ℝ) ^ m| ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ (m - 1) := by
    intro r₀ ⟨hlo, hhi⟩
    obtain ⟨⟨rₖ, hrₖ_eq, hrₖ_val⟩, hprod⟩ := jacobiWalk_interior n m r₀ s hlo hhi
    have hrₖ_eq' : rₖ = r₀ := by
      ext
      have hbal : ∑ j : Fin m, walkDelta (s j) = 0 := hs
      omega
    rw [hrₖ_eq'] at hrₖ_eq
    have hw_eq : w r₀ = (jacobiWalk n m r₀ s).2 := by
      dsimp only [w]
      exact ite_eq_left hrₖ_eq
    let sExt : ℕ → Bool × Bool := fun j ↦ if hj : j < m then s ⟨j, hj⟩ else (false, false)
    have hsExt : ∀ j : Fin m, sExt j = s j := fun j ↦ dite_eq_left j.is_lt
    rw [hw_eq, hprod sExt hsExt]
    let f : Fin m → ℝ := fun j ↦
      if (s j).1 then (walkNatPos r₀ sExt j : ℝ) else (walkNatPos r₀ sExt j : ℝ) + 1
    have hf0 : ∀ j : Fin m, 0 ≤ f j := by
      intro j
      dsimp only [f]
      split_ifs <;> positivity
    have hfM : ∀ j : Fin m, f j ≤ (n : ℝ) := by
      intro j
      have hj_le : (j : ℕ) ≤ (r₀ : ℕ) := (Nat.lt_of_lt_of_le j.is_lt hlo).le
      have hpos_le : walkNatPos r₀ sExt j ≤ (r₀ : ℕ) + (j : ℕ) := walkNatPos_le_add hj_le
      dsimp only [f]
      split_ifs
      · exact_mod_cast (hpos_le.trans (by omega) : walkNatPos r₀ sExt j ≤ n)
      · exact_mod_cast (Nat.succ_le_of_lt (by omega) : walkNatPos r₀ sExt j + 1 ≤ n)
    have hdiff : ∀ j : Fin m, |f j - (r₀ : ℝ)| ≤ (m : ℝ) := by
      intro j
      have hj_le : (j : ℕ) ≤ (r₀ : ℕ) := (Nat.lt_of_lt_of_le j.is_lt hlo).le
      have hpos_eq : ((walkNatPos r₀ sExt j : ℕ) : ℤ) =
          (r₀ : ℤ) + ∑ i ∈ Finset.range j, walkDelta (sExt i) :=
        walkNatPos_eq_of_ge hj_le
      have habs_sum : |∑ i ∈ Finset.range j, (walkDelta (sExt i) : ℝ)| ≤ (j : ℝ) := by
        calc
          |∑ i ∈ Finset.range j, (walkDelta (sExt i) : ℝ)|
            ≤ ∑ i ∈ Finset.range j, |(walkDelta (sExt i) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range j, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simp only [walkDelta]
              split_ifs <;> norm_num
          _ = (j : ℝ) := by simp
      have hpos_diff : |(walkNatPos r₀ sExt j : ℝ) - (r₀ : ℝ)| ≤ (j : ℝ) := by
        have hsub : (walkNatPos r₀ sExt j : ℝ) - (r₀ : ℝ) =
            ∑ i ∈ Finset.range j, (walkDelta (sExt i) : ℝ) := by
          have hpos_eq' : (walkNatPos r₀ sExt j : ℝ) =
              (r₀ : ℝ) + ∑ i ∈ Finset.range j, (walkDelta (sExt i) : ℝ) := by
            exact_mod_cast hpos_eq
          linarith
        rw [hsub]
        exact habs_sum
      dsimp only [f]
      split_ifs
      · exact hpos_diff.trans (by exact_mod_cast j.is_lt.le)
      · have htri' : |(walkNatPos r₀ sExt j : ℝ) + 1 - (r₀ : ℝ)| ≤
            |(walkNatPos r₀ sExt j : ℝ) - (r₀ : ℝ)| + 1 := by
          rw [show (walkNatPos r₀ sExt j : ℝ) + 1 - (r₀ : ℝ) =
            ((walkNatPos r₀ sExt j : ℝ) - (r₀ : ℝ)) + 1 by ring]
          exact (abs_add_le _ _).trans (by norm_num)
        exact (htri'.trans (add_le_add hpos_diff le_rfl)).trans
          (by exact_mod_cast Nat.succ_le_of_lt j.is_lt)
    exact abs_prod_sub_pow_le (Nat.cast_nonneg _) (by exact_mod_cast r₀.is_lt.le) hf0 hfM hdiff
  have hbdry_bound : ∀ r₀ : Fin n, |w r₀ - (r₀ : ℝ) ^ m| ≤ (n : ℝ) ^ m := by
    intro r₀
    obtain ⟨hw0, hwn⟩ := jacobiWalk_weight_nonneg_and_le n m r₀ s
    have hw_nonneg : 0 ≤ w r₀ := by dsimp only [w]; split_ifs <;> [exact hw0; exact le_rfl]
    have hw_le : w r₀ ≤ (n : ℝ) ^ m := by
      dsimp only [w]; split_ifs <;> [exact hwn; exact pow_nonneg (Nat.cast_nonneg _) m]
    have hr_nonneg : 0 ≤ (r₀ : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg _) m
    have hr_le : (r₀ : ℝ) ^ m ≤ (n : ℝ) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast r₀.is_lt.le) m
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ interior]
  have h1 : ∑ r₀ ∈ Finset.univ.filter interior, |w r₀ - (r₀ : ℝ) ^ m| ≤
      (m : ℝ) ^ 2 * (n : ℝ) ^ m := by
    calc
      ∑ r₀ ∈ Finset.univ.filter interior, |w r₀ - (r₀ : ℝ) ^ m|
        ≤ ∑ _ ∈ Finset.univ.filter interior, (m : ℝ) ^ 2 * (n : ℝ) ^ (m - 1) :=
          Finset.sum_le_sum fun r₀ hr₀ ↦ hint_bound r₀ (Finset.mem_filter.mp hr₀).2
      _ = ((Finset.univ.filter interior).card : ℝ) * ((m : ℝ) ^ 2 * (n : ℝ) ^ (m - 1)) := by
          simp
      _ ≤ (n : ℝ) * ((m : ℝ) ^ 2 * (n : ℝ) ^ (m - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_filter_le Finset.univ interior).trans_eq (Fintype.card_fin n)
      _ = (m : ℝ) ^ 2 * (n : ℝ) ^ m := by
          have hpow : (n : ℝ) * (n : ℝ) ^ (m - 1) = (n : ℝ) ^ m := by
            cases m with
            | zero => omega
            | succ k => simp [pow_succ']
          rw [mul_left_comm, hpow, mul_comm]
  have hbdry_card : (Finset.univ.filter (fun r₀ : Fin n ↦ ¬ interior r₀)).card ≤ 2 * m := by
    have hinj : Set.InjOn Fin.val
        (Finset.univ.filter (fun r₀ : Fin n ↦ ¬ interior r₀) : Set (Fin n)) :=
      fun _ _ _ _ h ↦ Fin.ext h
    have himg : Finset.image Fin.val (Finset.univ.filter (fun r₀ : Fin n ↦ ¬ interior r₀)) ⊆
        Finset.range m ∪ Finset.Ico (n - m) n := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨r₀, hr₀, rfl⟩
      have hnot : ¬ (m ≤ (r₀ : ℕ) ∧ (r₀ : ℕ) + m < n) := (Finset.mem_filter.mp hr₀).2
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      by_cases hlt : (r₀ : ℕ) < m
      · exact Or.inl hlt
      · exact Or.inr ⟨by omega, r₀.is_lt⟩
    calc
      (Finset.univ.filter (fun r₀ : Fin n ↦ ¬ interior r₀)).card
        = (Finset.image Fin.val (Finset.univ.filter (fun r₀ : Fin n ↦ ¬ interior r₀))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range m ∪ Finset.Ico (n - m) n).card := Finset.card_le_card himg
      _ ≤ (Finset.range m).card + (Finset.Ico (n - m) n).card := Finset.card_union_le _ _
      _ = m + (n - (n - m)) := by rw [Finset.card_range, Nat.card_Ico]
      _ ≤ 2 * m := by omega
  have h2 : ∑ r₀ ∈ Finset.univ.filter (fun r₀ : Fin n ↦ ¬ interior r₀),
      |w r₀ - (r₀ : ℝ) ^ m| ≤ 2 * (m : ℝ) * (n : ℝ) ^ m := by
    calc
      ∑ r₀ ∈ Finset.univ.filter (fun r₀ : Fin n ↦ ¬ interior r₀), |w r₀ - (r₀ : ℝ) ^ m|
        ≤ ∑ _ ∈ Finset.univ.filter (fun r₀ : Fin n ↦ ¬ interior r₀), (n : ℝ) ^ m :=
          Finset.sum_le_sum fun r₀ _ ↦ hbdry_bound r₀
      _ = ((Finset.univ.filter (fun r₀ : Fin n ↦ ¬ interior r₀)).card : ℝ) * (n : ℝ) ^ m := by
          simp
      _ ≤ (2 * (m : ℝ)) * (n : ℝ) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hbdry_card
  linarith

private lemma card_balancedWalk (m : ℕ) :
    (Finset.univ.filter (isBalancedWalk (m := m))).card = Nat.centralBinom m := by
  let e : (Fin m → Bool × Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
    { toFun := fun s ↦ (fun j ↦ (s j).1, fun j ↦ (s j).2)
      invFun := fun uv j ↦ (uv.1 j, uv.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let cnt : (Fin m → Bool) → ℕ := fun u ↦ (Finset.univ.filter (fun j : Fin m ↦ u j = true)).card
  have he_iff : ∀ s : Fin m → Bool × Bool, isBalancedWalk s ↔ cnt (e s).1 = cnt (e s).2 := by
    intro s
    have h1 : ∑ j : Fin m, (if (s j).1 then (1 : ℤ) else 0) = (cnt (e s).1 : ℤ) := by
      simp [cnt, e, Finset.sum_boole]
    have h2 : ∑ j : Fin m, (if (s j).2 then (1 : ℤ) else 0) = (cnt (e s).2 : ℤ) := by
      simp [cnt, e, Finset.sum_boole]
    have hsub : ∑ j : Fin m, walkDelta (s j) = (cnt (e s).2 : ℤ) - (cnt (e s).1 : ℤ) := by
      simp only [walkDelta, Finset.sum_sub_distrib, h1, h2]
    rw [isBalancedWalk, hsub, sub_eq_zero]
    omega
  have hcard1 : (Finset.univ.filter (isBalancedWalk (m := m))).card =
      (Finset.univ.filter
        (fun uv : (Fin m → Bool) × (Fin m → Bool) ↦ cnt uv.1 = cnt uv.2)).card := by
    refine Finset.card_bij (fun s _ ↦ e s) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun uv huv ↦ ⟨e.symm uv, ?_, e.apply_symm_apply uv⟩)
    · rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, (he_iff s).mp hs.2⟩
    · rw [Finset.mem_filter] at huv ⊢
      exact ⟨Finset.mem_univ _, (he_iff (e.symm uv)).mpr (by simpa using huv.2)⟩
  have hfib : (Finset.univ.filter
      (fun uv : (Fin m → Bool) × (Fin m → Bool) ↦ cnt uv.1 = cnt uv.2)).card =
      ∑ i ∈ Finset.range (m + 1),
        (Finset.univ.filter (fun u : Fin m → Bool ↦ cnt u = i)).card ^ 2 := by
    have hmaps : ∀ uv ∈ Finset.univ.filter
        (fun uv : (Fin m → Bool) × (Fin m → Bool) ↦ cnt uv.1 = cnt uv.2),
        cnt uv.1 ∈ Finset.range (m + 1) := fun uv _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin m)))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hset : (Finset.univ.filter
        (fun uv : (Fin m → Bool) × (Fin m → Bool) ↦ cnt uv.1 = cnt uv.2)).filter
        (fun uv ↦ cnt uv.1 = i) =
        (Finset.univ.filter (fun u : Fin m → Bool ↦ cnt u = i)) ×ˢ
        (Finset.univ.filter (fun u : Fin m → Bool ↦ cnt u = i)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      omega
    rw [hset, Finset.card_product, sq]
  have hfiber_card : ∀ i : ℕ,
      (Finset.univ.filter (fun u : Fin m → Bool ↦ cnt u = i)).card = m.choose i := by
    intro i
    have hpow : (Finset.univ.powersetCard i : Finset (Finset (Fin m))).card = m.choose i := by
      simp
    rw [← hpow]
    refine Finset.card_bij (fun u _ ↦ Finset.univ.filter (fun j ↦ u j = true))
      (fun u hu ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun u₁ _ u₂ _ h ↦ ?_)
      (fun A hA ↦ ⟨fun j ↦ decide (j ∈ A),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [cnt, (Finset.mem_powersetCard.mp hA).2]⟩,
        by ext j; simp⟩)
    ext j; exact Finset.ext_iff.mp h j |> fun hj ↦ by simpa using hj
  rw [hcard1, hfib]
  simp_rw [hfiber_card, Nat.sum_range_choose_sq, Nat.centralBinom_eq_two_mul_choose]

private lemma tendsto_sum_range_pow_succ_div (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ r : Fin n, (r : ℝ) ^ (k + 1)) / (n : ℝ) ^ (k + 2))
      Filter.atTop (𝓝 (1 / ((k : ℝ) + 2))) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(∑ r : Fin n, (r : ℝ) ^ (k + 1)) / (n : ℝ) ^ (k + 2) - 1 / ((k : ℝ) + 2)| ≤
        ((2 : ℝ) ^ (k + 2) / ((k : ℝ) + 2)) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_diff : ∀ r : ℕ,
        ((r : ℝ) + 1) ^ (k + 2) - (r : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * (r : ℝ) ^ (k + 1) =
          ∑ j ∈ Finset.range (k + 1), ((k + 2).choose j : ℝ) * (r : ℝ) ^ j := by
      intro r
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Finset.sum_range_succ,
        Nat.choose_succ_self_right]
      simp only [tsub_self, pow_zero, one_pow, mul_one, Nat.cast_add, Nat.cast_one]
      have hsum_simp : ∑ x ∈ Finset.range (k + 1),
          (r : ℝ) ^ x * ((k + 2).choose x : ℝ) =
          ∑ j ∈ Finset.range (k + 1), ((k + 2).choose j : ℝ) * (r : ℝ) ^ j :=
        Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [hsum_simp]
      ring
    have hterm : ∀ r : ℕ, r < n →
        ((r : ℝ) + 1) ^ (k + 2) - (r : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * (r : ℝ) ^ (k + 1) ≤
          (2 : ℝ) ^ (k + 2) * (n : ℝ) ^ k := by
      intro r hr
      rw [hpow_diff r]
      calc
        ∑ j ∈ Finset.range (k + 1), ((k + 2).choose j : ℝ) * (r : ℝ) ^ j
          ≤ ∑ j ∈ Finset.range (k + 1), ((k + 2).choose j : ℝ) * (n : ℝ) ^ k := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact (pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast hr.le) j).trans
              (pow_le_pow_right₀ (by exact_mod_cast hn) hj_le)
        _ = (∑ j ∈ Finset.range (k + 1), ((k + 2).choose j : ℝ)) * (n : ℝ) ^ k :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ j ∈ Finset.range (k + 3), ((k + 2).choose j : ℝ)) * (n : ℝ) ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) fun _ _ _ ↦ Nat.cast_nonneg _
        _ = (2 : ℝ) ^ (k + 2) * (n : ℝ) ^ k := by
            congr 1
            exact_mod_cast Nat.sum_range_choose (k + 2)
    have hterm_nonneg : ∀ r : ℕ,
        0 ≤ ((r : ℝ) + 1) ^ (k + 2) - (r : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * (r : ℝ) ^ (k + 1) := by
      intro r
      rw [hpow_diff r]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have htele : (n : ℝ) ^ (k + 2) =
        ∑ r ∈ Finset.range n, (((r : ℝ) + 1) ^ (k + 2) - (r : ℝ) ^ (k + 2)) := by
      have h := Finset.sum_range_sub (fun r : ℕ ↦ (r : ℝ) ^ (k + 2)) n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_pow (Nat.succ_ne_zero (k + 1)),
        sub_zero] at h
      exact h.symm
    have hsum_eq : ∑ r : Fin n, (r : ℝ) ^ (k + 1) =
        ∑ r ∈ Finset.range n, (r : ℝ) ^ (k + 1) :=
      Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ (r : ℝ) ^ (k + 1)) n
    have hdiff_eq : (n : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * ∑ r : Fin n, (r : ℝ) ^ (k + 1) =
        ∑ r ∈ Finset.range n,
          (((r : ℝ) + 1) ^ (k + 2) - (r : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * (r : ℝ) ^ (k + 1)) := by
      rw [htele, hsum_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hdiff_nonneg :
        0 ≤ (n : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * ∑ r : Fin n, (r : ℝ) ^ (k + 1) := by
      rw [hdiff_eq]
      exact Finset.sum_nonneg fun r _ ↦ hterm_nonneg r
    have hdiff_le :
        (n : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * ∑ r : Fin n, (r : ℝ) ^ (k + 1) ≤
          (2 : ℝ) ^ (k + 2) * (n : ℝ) ^ (k + 1) := by
      rw [hdiff_eq]
      calc
        ∑ r ∈ Finset.range n,
            (((r : ℝ) + 1) ^ (k + 2) - (r : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * (r : ℝ) ^ (k + 1))
          ≤ ∑ _ ∈ Finset.range n, (2 : ℝ) ^ (k + 2) * (n : ℝ) ^ k :=
            Finset.sum_le_sum fun r hr ↦ hterm r (Finset.mem_range.mp hr)
        _ = (n : ℝ) * ((2 : ℝ) ^ (k + 2) * (n : ℝ) ^ k) := by simp
        _ = (2 : ℝ) ^ (k + 2) * (n : ℝ) ^ (k + 1) := by
            rw [pow_succ']
            ring
    have hden_pos : 0 < ((k : ℝ) + 2) * (n : ℝ) ^ (k + 2) := by positivity
    have hsub_eq : 1 / ((k : ℝ) + 2) - (∑ r : Fin n, (r : ℝ) ^ (k + 1)) / (n : ℝ) ^ (k + 2) =
        ((n : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * ∑ r : Fin n, (r : ℝ) ^ (k + 1)) /
          (((k : ℝ) + 2) * (n : ℝ) ^ (k + 2)) := by
      field_simp
    have hdiv_nonneg : 0 ≤ 1 / ((k : ℝ) + 2) -
        (∑ r : Fin n, (r : ℝ) ^ (k + 1)) / (n : ℝ) ^ (k + 2) := by
      rw [hsub_eq]
      exact div_nonneg hdiff_nonneg hden_pos.le
    have hdiv_le : 1 / ((k : ℝ) + 2) -
        (∑ r : Fin n, (r : ℝ) ^ (k + 1)) / (n : ℝ) ^ (k + 2) ≤
        ((2 : ℝ) ^ (k + 2) / ((k : ℝ) + 2)) / (n : ℝ) := by
      rw [hsub_eq, div_le_div_iff₀ hden_pos (by positivity)]
      calc
        ((n : ℝ) ^ (k + 2) - ((k : ℝ) + 2) * ∑ r : Fin n, (r : ℝ) ^ (k + 1)) * (n : ℝ)
          ≤ ((2 : ℝ) ^ (k + 2) * (n : ℝ) ^ (k + 1)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hdiff_le hn_pos.le
        _ = ((2 : ℝ) ^ (k + 2) / ((k : ℝ) + 2)) * (((k : ℝ) + 2) * (n : ℝ) ^ (k + 2)) := by
            have hk0 : (k : ℝ) + 2 ≠ 0 := by positivity
            have hpow : (n : ℝ) ^ (k + 1) * (n : ℝ) = (n : ℝ) ^ (k + 2) :=
              (pow_succ (n : ℝ) (k + 1)).symm
            rw [mul_assoc, hpow]
            field_simp [hk0]
    rw [abs_sub_comm, abs_of_nonneg hdiv_nonneg]
    exact hdiv_le
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := (2 : ℝ) ^ (k + 2) / ((k : ℝ) + 2))).div_atTop
      tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs] using hbound n hn

/-- For every `k : ℕ`, the normalized trace
`Matrix.trace (laguerreJacobiMatrix n ^ k) / n ^ (k + 1)` converges to the `k`-th Catalan number
`catalan k` as `n → ∞`. -/
theorem tendsto_trace_laguerreJacobiMatrix_pow_div (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ Matrix.trace (laguerreJacobiMatrix n ^ k) / (n : ℝ) ^ (k + 1))
      Filter.atTop (𝓝 (catalan k : ℝ)) := by
  rcases k with _ | k
  · simp only [pow_zero, Matrix.trace_one, Fintype.card_fin, zero_add, pow_one, catalan_zero,
      Nat.cast_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
  · set m := k + 1
    let w : ∀ n : ℕ, Fin n → (Fin m → Bool × Bool) → ℝ := fun n r₀ s ↦
      if (jacobiWalk n m r₀ s).1 = some r₀ then (jacobiWalk n m r₀ s).2 else 0
    have htrace_eq : ∀ n : ℕ, Matrix.trace (laguerreJacobiMatrix n ^ m) =
        ∑ s ∈ Finset.univ.filter (isBalancedWalk (m := m)), ∑ r₀ : Fin n, w n r₀ s := by
      intro n
      rw [Matrix.trace]
      have hdiag : ∀ r₀ : Fin n, (laguerreJacobiMatrix n ^ m) r₀ r₀ =
          ∑ r' : Fin n, (laguerreJacobiMatrix n ^ m) r₀ r' * (if r' = r₀ then 1 else 0) := by
        intro r₀
        have hcongr : ∀ r' : Fin n,
            (laguerreJacobiMatrix n ^ m) r₀ r' * (if r' = r₀ then (1 : ℝ) else 0) =
              if r' = r₀ then (laguerreJacobiMatrix n ^ m) r₀ r' else 0 := fun r' ↦ by
          split_ifs <;> simp
        simp_rw [hcongr]
        rw [Finset.sum_ite_eq' Finset.univ r₀ fun r' ↦ (laguerreJacobiMatrix n ^ m) r₀ r',
          ite_eq_left (Finset.mem_univ r₀)]
      have hwalk : ∀ r₀ : Fin n, (laguerreJacobiMatrix n ^ m) r₀ r₀ =
          ∑ s : Fin m → Bool × Bool, w n r₀ s := by
        intro r₀
        rw [hdiag r₀, sum_laguerreJacobiMatrix_pow_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [w]
        cases (jacobiWalk n m r₀ s).1 with
        | none => simp
        | some r' =>
          dsimp only
          by_cases hr' : r' = r₀
          · subst hr'
            simp
          · rw [ite_eq_right hr', ite_eq_right (fun h ↦ hr' (Option.some.inj h)), mul_zero]
      dsimp only [Matrix.diag]
      simp_rw [hwalk]
      rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (isBalancedWalk (m := m))]
      have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin m → Bool × Bool ↦
          ¬ isBalancedWalk s), ∑ r₀ : Fin n, w n r₀ s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun r₀ _ ↦
          walkWeight_eq_zero_of_not_balanced n m r₀ (Finset.mem_filter.mp hs).2
      rw [hzero, add_zero]
    let C : ℝ := 4 ^ m * ((m : ℝ) ^ 2 + 2 * (m : ℝ))
    have hdiff_bound : ∀ n : ℕ, 1 ≤ n →
        |Matrix.trace (laguerreJacobiMatrix n ^ m) / (n : ℝ) ^ (m + 1) -
          (Nat.centralBinom m : ℝ) * ((∑ r₀ : Fin n, (r₀ : ℝ) ^ m) / (n : ℝ) ^ (m + 1))| ≤
          C / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hcb : (Nat.centralBinom m : ℝ) * ∑ r₀ : Fin n, (r₀ : ℝ) ^ m =
          ∑ _ ∈ Finset.univ.filter (isBalancedWalk (m := m)), ∑ r₀ : Fin n, (r₀ : ℝ) ^ m := by
        rw [Finset.sum_const, card_balancedWalk m, nsmul_eq_mul]
      have hnum : |Matrix.trace (laguerreJacobiMatrix n ^ m) -
          (Nat.centralBinom m : ℝ) * ∑ r₀ : Fin n, (r₀ : ℝ) ^ m| ≤ C * (n : ℝ) ^ m := by
        rw [htrace_eq n, hcb, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ s ∈ Finset.univ.filter (isBalancedWalk (m := m)),
              |∑ r₀ : Fin n, w n r₀ s - ∑ r₀ : Fin n, (r₀ : ℝ) ^ m|
            ≤ ∑ _ ∈ Finset.univ.filter (isBalancedWalk (m := m)),
                ((m : ℝ) ^ 2 + 2 * (m : ℝ)) * (n : ℝ) ^ m :=
              Finset.sum_le_sum fun s hs ↦
                abs_sum_walkWeight_sub_pow_le (by omega : 1 ≤ m) (Finset.mem_filter.mp hs).2
          _ = ((Finset.univ.filter (isBalancedWalk (m := m))).card : ℝ) *
                (((m : ℝ) ^ 2 + 2 * (m : ℝ)) * (n : ℝ) ^ m) := by simp
          _ ≤ (4 : ℝ) ^ m * (((m : ℝ) ^ 2 + 2 * (m : ℝ)) * (n : ℝ) ^ m) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (by simp) :
                (Finset.univ.filter (isBalancedWalk (m := m))).card ≤ 4 ^ m)
          _ = C * (n : ℝ) ^ m := by dsimp only [C]; ring
      have hsub_eq : Matrix.trace (laguerreJacobiMatrix n ^ m) / (n : ℝ) ^ (m + 1) -
          (Nat.centralBinom m : ℝ) * ((∑ r₀ : Fin n, (r₀ : ℝ) ^ m) / (n : ℝ) ^ (m + 1)) =
          (Matrix.trace (laguerreJacobiMatrix n ^ m) -
            (Nat.centralBinom m : ℝ) * ∑ r₀ : Fin n, (r₀ : ℝ) ^ m) / (n : ℝ) ^ (m + 1) := by ring
      rw [hsub_eq, abs_div, abs_of_pos (pow_pos hn_pos (m + 1))]
      have hpow_eq : (n : ℝ) ^ (m + 1) = (n : ℝ) ^ m * (n : ℝ) := pow_succ (n : ℝ) m
      calc
        |Matrix.trace (laguerreJacobiMatrix n ^ m) -
            (Nat.centralBinom m : ℝ) * ∑ r₀ : Fin n, (r₀ : ℝ) ^ m| / (n : ℝ) ^ (m + 1)
          ≤ (C * (n : ℝ) ^ m) / (n : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = C / (n : ℝ) := by
            rw [hpow_eq, div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_pos hn_pos m).ne']
    have hdiff_lim : Filter.Tendsto
        (fun n : ℕ ↦ Matrix.trace (laguerreJacobiMatrix n ^ m) / (n : ℝ) ^ (m + 1) -
          (Nat.centralBinom m : ℝ) * ((∑ r₀ : Fin n, (r₀ : ℝ) ^ m) / (n : ℝ) ^ (m + 1)))
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      simpa only [Real.norm_eq_abs] using hdiff_bound n hn
    have hmain_lim : Filter.Tendsto
        (fun n : ℕ ↦ (Nat.centralBinom m : ℝ) *
          ((∑ r₀ : Fin n, (r₀ : ℝ) ^ m) / (n : ℝ) ^ (m + 1)))
        Filter.atTop (𝓝 ((Nat.centralBinom m : ℝ) * (1 / ((m : ℝ) + 1)))) := by
      convert (tendsto_sum_range_pow_succ_div k).const_mul (Nat.centralBinom m : ℝ) using 2
      push_cast [m]; ring
    have hcat : (Nat.centralBinom m : ℝ) * (1 / ((m : ℝ) + 1)) = (catalan m : ℝ) := by
      have heq_real : ((m : ℝ) + 1) * (catalan m : ℝ) = (Nat.centralBinom m : ℝ) := by
        exact_mod_cast (by rw [catalan_eq_centralBinom_div m,
          Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom m)] : (m + 1) * catalan m = _)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [← heq_real]; field_simp [hm1]
    have hcomb := hdiff_lim.add hmain_lim
    rw [zero_add, hcat] at hcomb
    exact hcomb.congr fun n ↦ by ring

/-- Every `k`-th moment of `empiricalLaguerreMeasure n` converges to the `k`-th moment of
`TauCeti.Probability.marchenkoPastur 1`. -/
theorem tendsto_integral_pow_empiricalLaguerreMeasure (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ x, x ^ k ∂empiricalLaguerreMeasure n)
      Filter.atTop (𝓝 (∫ x, x ^ k ∂TauCeti.Probability.marchenkoPastur 1)) := by
  rw [TauCeti.Probability.integral_pow_marchenkoPastur_one]
  refine (tendsto_trace_laguerreJacobiMatrix_pow_div k).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [integral_pow_empiricalLaguerreMeasure hn k, sum_laguerreNode_pow_eq_trace_pow]

/-! ### Section 3: Weak Convergence and Interval Probability Convergence -/

/-- The empirical normalized Laguerre zero measure converges weakly to the unit-ratio
Marchenko--Pastur law as `n → ∞`. -/
theorem tendsto_empiricalLaguerreProb :
    Filter.Tendsto empiricalLaguerreProb Filter.atTop (𝓝 marchenkoPasturOneProb) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_pow
    (K := Set.Icc (0 : ℝ) 4) isCompact_Icc ?_ ?_ ?_
  · rw [marchenkoPasturOneProb_def, MeasureTheory.ProbabilityMeasure.coe_mk]
    change (TauCeti.Probability.marchenkoPastur 1) {x | ¬ x ∈ Set.Icc (0 : ℝ) 4} = 0
    rw [← MeasureTheory.ae_iff]
    filter_upwards [TauCeti.Probability.ae_mem_Icc_zero_marchenkoPastur 1] with x hx
    have h4 : (1 + Real.sqrt ((1 : ℝ≥0) : ℝ)) ^ 2 = (4 : ℝ) := by norm_num
    rw [h4] at hx; simpa using hx
  · exact fun k ↦ Filter.Eventually.of_forall fun n ↦ integrable_pow_empiricalLaguerreMeasure n k
  · exact fun k ↦ tendsto_integral_pow_empiricalLaguerreMeasure k

private lemma marchenkoPastur_one_singleton (x : ℝ) :
    TauCeti.Probability.marchenkoPastur 1 {x} = 0 := by
  rw [TauCeti.Probability.marchenkoPastur_eq_withDensity (by norm_num : (0 : ℝ≥0) < 1)]
  simp only [NNReal.coe_one, sub_self, zero_div, ENNReal.ofReal_zero, zero_smul, zero_add]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _ Real.volume_singleton

/-- For any Borel set `s : Set ℝ` whose topological frontier has zero `marchenkoPastur 1` measure,
`(empiricalLaguerreMeasure n s).toReal` converges to `(marchenkoPastur 1 s).toReal`. -/
theorem tendsto_empiricalLaguerreMeasure_of_frontier_eq_zero {s : Set ℝ}
    (hs : TauCeti.Probability.marchenkoPastur 1 (frontier s) = 0) :
    Filter.Tendsto (fun n ↦ (empiricalLaguerreMeasure n s).toReal) Filter.atTop
      (𝓝 ((TauCeti.Probability.marchenkoPastur 1 s).toReal)) := by
  have hs' : marchenkoPasturOneProb (frontier s) = 0 := by
    ext; simp [marchenkoPasturOneProb, hs]
  have hprob := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    tendsto_empiricalLaguerreProb hs'
  exact ((NNReal.continuous_coe.tendsto _).comp hprob).congr fun _ ↦ rfl

/-- Continuity-set convergence for closed intervals: for `a ≤ b`,
`(empiricalLaguerreMeasure n (Set.Icc a b)).toReal → (marchenkoPastur 1 (Set.Icc a b)).toReal`. -/
theorem tendsto_empiricalLaguerreMeasure_Icc (a b : ℝ) (hab : a ≤ b) :
    Filter.Tendsto
      (fun n ↦ (empiricalLaguerreMeasure n (Set.Icc a b)).toReal)
      Filter.atTop
      (𝓝 ((TauCeti.Probability.marchenkoPastur 1 (Set.Icc a b)).toReal)) :=
  tendsto_empiricalLaguerreMeasure_of_frontier_eq_zero <| by
    rw [frontier_Icc hab]
    exact MeasureTheory.measure_union_null
      (marchenkoPastur_one_singleton a) (marchenkoPastur_one_singleton b)

/-- Continuity-set convergence for half-infinite closed intervals:
`(empiricalLaguerreMeasure n (Set.Iic b)).toReal → (marchenkoPastur 1 (Set.Iic b)).toReal`. -/
theorem tendsto_empiricalLaguerreMeasure_Iic (b : ℝ) :
    Filter.Tendsto
      (fun n ↦ (empiricalLaguerreMeasure n (Set.Iic b)).toReal)
      Filter.atTop
      (𝓝 ((TauCeti.Probability.marchenkoPastur 1 (Set.Iic b)).toReal)) :=
  tendsto_empiricalLaguerreMeasure_of_frontier_eq_zero <| by
    rw [frontier_Iic]; exact marchenkoPastur_one_singleton b

/-- Normalized Laguerre root count convergence on closed intervals `[a, b]` (`a ≤ b`). -/
theorem tendsto_card_laguerreNode_Icc_div (a b : ℝ) (hab : a ≤ b) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((Finset.univ.filter (fun r : Fin n ↦
        a ≤ laguerreNode n r / (n : ℝ) ∧ laguerreNode n r / (n : ℝ) ≤ b)).card : ℝ) / (n : ℝ))
      Filter.atTop
      (𝓝 ((TauCeti.Probability.marchenkoPastur 1 (Set.Icc a b)).toReal)) :=
  (tendsto_empiricalLaguerreMeasure_Icc a b hab).congr'
    (Filter.eventually_ge_atTop 1 |>.mono fun _ hn ↦ empiricalLaguerreMeasure_Icc_toReal hn a b)

/-- Normalized Laguerre root count convergence on half-lines `(-∞, b]`. -/
theorem tendsto_card_laguerreNode_Iic_div (b : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((Finset.univ.filter (fun r : Fin n ↦
        laguerreNode n r / (n : ℝ) ≤ b)).card : ℝ) / (n : ℝ))
      Filter.atTop
      (𝓝 ((TauCeti.Probability.marchenkoPastur 1 (Set.Iic b)).toReal)) :=
  (tendsto_empiricalLaguerreMeasure_Iic b).congr'
    (Filter.eventually_ge_atTop 1 |>.mono fun _ hn ↦ empiricalLaguerreMeasure_Iic_toReal hn b)

/-! ### Section 4: Local Mass Bounds Around `2` and Half-Line CDF at `2` -/

private lemma marchenkoPastur_one_apply {s : Set ℝ} (hs : MeasurableSet s) :
    TauCeti.Probability.marchenkoPastur 1 s =
      ∫⁻ x in s, ENNReal.ofReal (Real.sqrt ((4 - x) * x) / (2 * Real.pi * x)) ∂volume := by
  rw [TauCeti.Probability.marchenkoPastur_eq_withDensity (by norm_num : (0 : ℝ≥0) < 1)]
  simp only [NNReal.coe_one, sub_self, zero_div, ENNReal.ofReal_zero, zero_smul, zero_add]
  rw [MeasureTheory.withDensity_apply _ hs]
  refine MeasureTheory.setLIntegral_congr_fun hs fun x _ ↦ ?_
  have h4 : (1 + Real.sqrt (1 : ℝ)) ^ 2 = (4 : ℝ) := by norm_num
  have h0 : (1 - Real.sqrt (1 : ℝ)) ^ 2 = (0 : ℝ) := by norm_num
  rw [h4, h0, sub_zero]; ring_nf

/-- Explicit positive lower bound on the unit-ratio Marchenko--Pastur mass of `[2 - ε, 2 + ε]`
for `0 < ε < 1`. -/
theorem marchenkoPastur_one_Icc_two_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (ε / Real.pi) * Real.sqrt ((2 - ε) / (2 + ε)) ≤
      (TauCeti.Probability.marchenkoPastur 1 (Set.Icc (2 - ε) (2 + ε))).toReal := by
  let c : ℝ := Real.sqrt ((2 - ε) / (2 + ε)) / (2 * Real.pi)
  have hpt : ∀ x ∈ Set.Icc (2 - ε) (2 + ε),
      c ≤ Real.sqrt ((4 - x) * x) / (2 * Real.pi * x) := by
    intro x hx
    have hx1 : 0 < x := by linarith [hx.1]
    have hx2 : 0 < 4 - x := by linarith [hx.2]
    have hfrac : (2 - ε) / (2 + ε) ≤ (4 - x) / x := by
      rw [div_le_div_iff₀ (by linarith) hx1]
      nlinarith [hx.2]
    have heq : Real.sqrt ((4 - x) * x) / (2 * Real.pi * x) =
        Real.sqrt ((4 - x) / x) / (2 * Real.pi) := by
      rw [Real.sqrt_mul hx2.le, Real.sqrt_div hx2.le]
      have hxne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx1).ne'
      calc
        Real.sqrt (4 - x) * Real.sqrt x / (2 * Real.pi * x)
          = Real.sqrt (4 - x) * Real.sqrt x / (2 * Real.pi * (Real.sqrt x * Real.sqrt x)) := by
              rw [Real.mul_self_sqrt hx1.le]
        _ = Real.sqrt (4 - x) / Real.sqrt x / (2 * Real.pi) := by field_simp [hxne]
    rw [heq]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hfrac) (by positivity)
  have hle : ENNReal.ofReal c * volume (Set.Icc (2 - ε) (2 + ε)) ≤
      TauCeti.Probability.marchenkoPastur 1 (Set.Icc (2 - ε) (2 + ε)) := by
    rw [marchenkoPastur_one_apply measurableSet_Icc, ← MeasureTheory.setLIntegral_const]
    refine MeasureTheory.lintegral_mono_ae ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt x hx)
  have hvol : volume (Set.Icc (2 - ε) (2 + ε)) = ENNReal.ofReal (2 * ε) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at hle
  have hmul : c * (2 * ε) = (ε / Real.pi) * Real.sqrt ((2 - ε) / (2 + ε)) := by
    dsimp only [c]
    field_simp [Real.pi_ne_zero]
  rw [hmul, ENNReal.ofReal_le_iff_le_toReal (MeasureTheory.measure_ne_top _ _)] at hle
  exact hle

/-- For every `0 < ε < 1`, the unit-ratio Marchenko--Pastur measure assigns strictly positive
mass to `[2 - ε, 2 + ε]`. -/
theorem marchenkoPastur_one_Icc_two_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < (TauCeti.Probability.marchenkoPastur 1 (Set.Icc (2 - ε) (2 + ε))).toReal :=
  (mul_pos (div_pos hε0 Real.pi_pos)
    (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))).trans_le
    (marchenkoPastur_one_Icc_two_ge hε0 hε1)

/-- Exact half-line Marchenko--Pastur probability at `2`:
`(TauCeti.Probability.marchenkoPastur 1 (Set.Iic 2)).toReal = 1 / 2 + 1 / Real.pi`. -/
theorem marchenkoPastur_one_Iic_two_eq :
    (TauCeti.Probability.marchenkoPastur 1 (Set.Iic 2)).toReal = 1 / 2 + 1 / Real.pi := by
  have hset1 : TauCeti.Probability.marchenkoPastur 1 (Set.Iic 2) =
      TauCeti.Probability.marchenkoPastur 1 (Set.Icc 0 2) := by
    refine MeasureTheory.measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [TauCeti.Probability.ae_mem_Icc_zero_marchenkoPastur 1] with x hx
    have h4 : (1 + Real.sqrt ((1 : ℝ≥0) : ℝ)) ^ 2 = (4 : ℝ) := by norm_num
    rw [h4] at hx
    simp only [Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨hx.1, h⟩, fun h ↦ h.2⟩
  have hset2 : TauCeti.Probability.marchenkoPastur 1 (Set.Icc 0 2) =
      TauCeti.Probability.marchenkoPastur 1 (Set.Ioc 0 2) := by
    have hsub : Set.Icc (0 : ℝ) 2 ⊆ ({0} : Set ℝ) ∪ Set.Ioc (0 : ℝ) 2 := fun x hx ↦
      (eq_or_lt_of_le hx.1).imp (fun e ↦ e.symm) (fun hlt ↦ ⟨hlt, hx.2⟩)
    refine le_antisymm ((MeasureTheory.measure_mono hsub).trans ?_)
      (MeasureTheory.measure_mono Set.Ioc_subset_Icc_self)
    refine (MeasureTheory.measure_union_le _ _).trans_eq ?_
    rw [marchenkoPastur_one_singleton, zero_add]
  let g : ℝ → ℝ := fun x ↦ Real.sqrt ((4 - x) * x) / (2 * Real.pi * x)
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : 0 < x
    · positivity
    · have hprod : (4 - x) * x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_gt hx)
      rw [Real.sqrt_eq_zero_of_nonpos hprod, zero_div]
  let φ : ℝ → ℝ := fun θ ↦ 4 * Real.sin θ ^ 2
  let φ' : ℝ → ℝ := fun θ ↦ 8 * Real.sin θ * Real.cos θ
  have hφ_cont : ContinuousOn φ [[(0 : ℝ), Real.pi / 4]] := by fun_prop
  have hφ_deriv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 4)) (max (0 : ℝ) (Real.pi / 4)),
      HasDerivAt φ (φ' θ) θ := fun θ _ ↦ by
    convert ((Real.hasDerivAt_sin θ).pow 2).const_mul 4 using 1
    dsimp only [φ']; ring
  have hφ_nonneg : ∀ θ ∈ Set.Ioo (min (0 : ℝ) (Real.pi / 4)) (max (0 : ℝ) (Real.pi / 4)),
      0 ≤ φ' θ := fun θ hθ ↦ by
    rw [min_eq_left (by positivity), max_eq_right (by positivity)] at hθ
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    dsimp only [φ']; positivity
  have hcomp_ae : (fun θ ↦ φ' θ • g (φ θ)) =ᵐ[volume.restrict (Set.Ioc 0 (Real.pi / 4))]
      (fun θ ↦ (4 / Real.pi) * Real.cos θ ^ 2) := by
    change ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 (Real.pi / 4)),
      φ' θ • g (φ θ) = (4 / Real.pi) * Real.cos θ ^ 2
    rw [← MeasureTheory.ae_restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have h4sub : (4 - φ θ) * φ θ = (4 * Real.cos θ * Real.sin θ) ^ 2 := by
      dsimp only [φ]
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination -16 * Real.sin θ ^ 2 * hsc
    have hsqrt : Real.sqrt ((4 - φ θ) * φ θ) = 4 * Real.cos θ * Real.sin θ := by
      rw [h4sub, Real.sqrt_sq (by positivity)]
    dsimp only [smul_eq_mul, g, φ', φ]
    rw [hsqrt]
    field_simp [hsin.ne', Real.pi_ne_zero]
    norm_num
  have hint_cos : IntervalIntegrable (fun θ ↦ (4 / Real.pi) * Real.cos θ ^ 2) volume
      0 (Real.pi / 4) :=
    (by fun_prop : Continuous fun θ ↦ (4 / Real.pi) * Real.cos θ ^ 2).intervalIntegrable _ _
  have hint_comp : IntervalIntegrable (fun θ ↦ φ' θ • g (φ θ)) volume 0 (Real.pi / 4) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hint_cos ⊢
    exact hint_cos.congr_fun_ae hcomp_ae.symm
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφpi : φ (Real.pi / 4) = 2 := by
    dsimp only [φ]
    rw [Real.sin_pi_div_four]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq2]
  have hint_g : IntervalIntegrable g volume 0 2 := by
    rw [← hφ0, ← hφpi]
    exact (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hφ_cont hφ_deriv
      hφ_nonneg).mp hint_comp
  have hint_eq : ∫ x in (0 : ℝ)..2, g x =
      ∫ θ in (0 : ℝ)..(Real.pi / 4), (4 / Real.pi) * Real.cos θ ^ 2 := by
    have hsub_var : ∫ x in φ 0..φ (Real.pi / 4), g x =
        ∫ θ in (0 : ℝ)..(Real.pi / 4), φ' θ • g (φ θ) :=
      (intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hφ_cont hφ_deriv hφ_nonneg).symm
    rw [hφ0, hφpi] at hsub_var
    rw [hsub_var, intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    exact MeasureTheory.integral_congr_ae hcomp_ae
  have hftc : ∫ θ in (0 : ℝ)..(Real.pi / 4), (4 / Real.pi) * Real.cos θ ^ 2 =
      1 / 2 + 1 / Real.pi := by
    let F : ℝ → ℝ := fun θ ↦ (2 / Real.pi) * (θ + Real.sin θ * Real.cos θ)
    have hF : ∀ θ ∈ [[(0 : ℝ), Real.pi / 4]],
        HasDerivAt F ((4 / Real.pi) * Real.cos θ ^ 2) θ := by
      intro θ _
      have hd := ((hasDerivAt_id θ).add
        ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ))).const_mul (2 / Real.pi)
      have hderiv_eq :
          (2 / Real.pi) * (1 + (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ))) =
            (4 / Real.pi) * Real.cos θ ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        calc
          (2 / Real.pi) * (1 + (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)))
            = (2 / Real.pi) * ((Real.sin θ ^ 2 + Real.cos θ ^ 2) +
                (Real.cos θ ^ 2 - Real.sin θ ^ 2)) := by rw [hsc]; ring
          _ = (4 / Real.pi) * Real.cos θ ^ 2 := by ring
      exact hderiv_eq ▸ hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_cos]
    dsimp only [F]
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_zero, Real.cos_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hpi]
    rw [hsq2]
    ring
  have hmeas_eq : TauCeti.Probability.marchenkoPastur 1 (Set.Ioc 0 2) =
      ENNReal.ofReal (1 / 2 + 1 / Real.pi) := by
    rw [marchenkoPastur_one_apply measurableSet_Ioc]
    have hint_on : IntegrableOn g (Set.Ioc 0 2) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_g
    have hint_eq' : ∫ x in Set.Ioc (0 : ℝ) 2, g x ∂volume = 1 / 2 + 1 / Real.pi := by
      rw [← intervalIntegral.integral_of_le (f := g) (by norm_num : (0 : ℝ) ≤ 2), hint_eq, hftc]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on
      (Filter.Eventually.of_forall hg_nonneg), hint_eq']
  rw [hset1, hset2, hmeas_eq, ENNReal.toReal_ofReal (by positivity)]

/-- Non-vacuity benchmark at `n = 1`: `empiricalLaguerreMeasure 1 = Measure.dirac 1` and
`(empiricalLaguerreMeasure 1 (Set.Iic 2)).toReal = 1`. -/
theorem empiricalMP_witness_one :
    empiricalLaguerreMeasure 1 = Measure.dirac 1 ∧
      (empiricalLaguerreMeasure 1 (Set.Iic 2)).toReal = 1 := by
  have hmeas : empiricalLaguerreMeasure 1 = Measure.dirac 1 := by
    rw [empiricalLaguerreMeasure_of_pos le_rfl, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, gaussLaguerre_witness_one.1]
    simp
  exact ⟨hmeas, by rw [hmeas]; simp⟩

end Papers.arxiv_2608_29143

end
