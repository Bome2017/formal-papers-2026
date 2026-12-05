module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.PIEDefs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Algebraic Closure of 4-PI Operators (Adjoint Closure)

Adjoint closure of 4-PI operators $\Pi_{q,n}^{p,m}$ corresponding to Section 4 of Braghini,
Tognetti, and Peet (`arXiv:2605.16631v1`). Composition closure and the closed-loop PIE operator
identity reside in `FourPIComposition.lean`, and DDE–PIE equivalence resides in
`DDEEquivalence.lean`.

## Main declarations

- `Papers.arxiv_2605_16631.swapPoly2`: transposition of variables $(s, \theta) \mapsto
  (\theta, s)$ in bivariate polynomials $\mathbb{R}[s][\theta]$.
- `Papers.arxiv_2605_16631.FourPIParams.adjointParams`,
  `Papers.arxiv_2605_16631.FourPIParams.adjointParams_toCLM`, and
  `Papers.arxiv_2605_16631.IsFourPI.adjoint`: adjoint closure of 4-PI operators.

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: Section 4.1, Definition 2.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial

private lemma evalPoly2_eq (r : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 r s θ = (r.eval (Polynomial.C s)).eval θ := rfl

private lemma mkRL2_eq {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (f : L2Vec n) :
    mkRL2 x f = WithLp.toLp 2 (x, f) := rfl

private lemma pieT_eq (K m : ℕ) : pieT K m = (pieTParams K m).toCLM := rfl

private lemma pieA_eq {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) :
    pieA A Aᵢ τ = (pieAParams A Aᵢ τ).toCLM := rfl

private lemma pieB_eq (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ) :
    pieB K B =
      (pieBParams K B).toCLM.comp (rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap := rfl

private lemma pieC_eq {K m n_y : ℕ} (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ) :
    pieC C Cᵢ =
      (rl2ZeroEquiv n_y).symm.toLinearIsometry.toContinuousLinearMap.comp (pieCParams C Cᵢ).toCLM :=
  rfl

private lemma pieTParams_eq (K m : ℕ) :
    pieTParams K m = ⟨1, 0, fun idx j => if (finProdFinEquiv.symm idx).1 = j then 1 else 0,
      0, 0, fun idx₁ idx₂ => if idx₁ = idx₂ then -1 else 0⟩ := rfl

private lemma pieAParams_eq {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) :
    pieAParams A Aᵢ τ = ⟨A + ∑ k : Fin K, Aᵢ k,
      fun i idx => let rk := finProdFinEquiv.symm idx; Polynomial.C (-Aᵢ rk.2 i rk.1),
      0, fun idx₁ idx₂ =>
        if idx₁ = idx₂ then Polynomial.C ((τ (finProdFinEquiv.symm idx₁).2)⁻¹) else 0,
      0, 0⟩ := rfl

private lemma pieBParams_eq (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ) :
    pieBParams K B = ⟨B, 0, 0, 0, 0, 0⟩ := rfl

private lemma pieCParams_eq {K m n_y : ℕ} (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ) :
    pieCParams C Cᵢ = ⟨C + ∑ k : Fin K, Cᵢ k,
      fun i idx => let rk := finProdFinEquiv.symm idx; Polynomial.C (-Cᵢ rk.2 i rk.1),
      0, 0, 0, 0⟩ := rfl

private lemma poly_eval_finset_sum {ι : Type*} {R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma evalPoly2_sum_expansion (r : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 r s θ = ∑ k ∈ r.support, ∑ l ∈ (r.coeff k).support,
      (r.coeff k).coeff l * s ^ k * θ ^ l := by
  rw [evalPoly2_eq, Polynomial.eval_eq_sum (p := r), Polynomial.sum_def]
  simp only [poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

public section

/-! ### Bivariate Polynomial Operations and Kernel Antiderivatives -/

/-- Swap the two indeterminates of a bivariate polynomial $r(s, \theta) \in \mathbb{R}[s][\theta]$,
producing $\tilde{r}(s, \theta) = r(\theta, s)$. -/
noncomputable def swapPoly2 (r : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  ∑ k ∈ r.support, ∑ l ∈ (r.coeff k).support,
    Polynomial.monomial l (Polynomial.monomial k ((r.coeff k).coeff l))

@[simp]
theorem evalPoly2_swapPoly2 (r : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 (swapPoly2 r) s θ = evalPoly2 r θ s := by
  rw [evalPoly2_sum_expansion r θ s, swapPoly2, evalPoly2_eq]
  simp only [poly_eval_finset_sum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C]

/-- Definite integral $\int_{-1}^0 p(\theta)\,d\theta$ of a univariate real polynomial. -/
noncomputable def polyIntegralNeg1To0 (p : Polynomial ℝ) : ℝ :=
  ∑ k ∈ p.support, p.coeff k * ((0 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (k + 1)

theorem polyIntegralNeg1To0_eq (p : Polynomial ℝ) :
    polyIntegralNeg1To0 p = ∫ θ in (-1 : ℝ)..0, p.eval θ := by
  rw [polyIntegralNeg1To0]
  have hfun : (fun θ : ℝ => p.eval θ) = fun θ => ∑ k ∈ p.support, p.coeff k * θ ^ k := by
    funext θ
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun, intervalIntegral_sum p.support (fun k θ => p.coeff k * θ ^ k) (-1) 0 fun k _ =>
    (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

theorem integral_unitMeasure_poly_eq (p : Polynomial ℝ) :
    ∫ θ, p.eval θ ∂unitMeasure = polyIntegralNeg1To0 p := by
  rw [polyIntegralNeg1To0_eq, intervalIntegral.integral_of_le (by norm_num),
    unitMeasure_def, unitIntervalNeg_def, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Embed a univariate polynomial $p(\theta)$ as a bivariate polynomial
$(s, \theta) \mapsto p(\theta)$ independent of $s$. -/
noncomputable def liftPolySnd (p : Polynomial ℝ) : Polynomial (Polynomial ℝ) :=
  Polynomial.C p

@[simp]
theorem evalPoly2_liftPolySnd (p : Polynomial ℝ) (s θ : ℝ) :
    evalPoly2 (liftPolySnd p) s θ = p.eval θ := by
  simp [liftPolySnd, evalPoly2_eq]

/-- Evaluate the first variable of $r(s, \theta) \in \mathbb{R}[s][\theta]$ at $s_0 \in \mathbb{R}$,
yielding a univariate polynomial in $\theta$. -/
@[expose] noncomputable def poly2EvalFst (r : Polynomial (Polynomial ℝ)) (s₀ : ℝ) : Polynomial ℝ :=
  r.eval (Polynomial.C s₀)

@[simp]
theorem eval_poly2EvalFst (r : Polynomial (Polynomial ℝ)) (s₀ θ : ℝ) :
    (poly2EvalFst r s₀).eval θ = evalPoly2 r s₀ θ := rfl

/-- Evaluate the second variable of $r(s, \theta) \in \mathbb{R}[s][\theta]$ at
$\theta_0 \in \mathbb{R}$, yielding a univariate polynomial in $s$. -/
@[expose] noncomputable def poly2EvalSnd (r : Polynomial (Polynomial ℝ)) (θ₀ : ℝ) : Polynomial ℝ :=
  r.map (Polynomial.evalRingHom θ₀)

@[simp]
theorem eval_poly2EvalSnd (r : Polynomial (Polynomial ℝ)) (θ₀ s : ℝ) :
    (poly2EvalSnd r θ₀).eval s = evalPoly2 r s θ₀ := by
  rw [poly2EvalSnd, evalPoly2_eq, Polynomial.eval_map, Polynomial.eval_eq_sum (p := r),
    Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  simp only [poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.coe_evalRingHom]

/-- Polynomial kernel representation of the Volterra product integral
$(s, \theta) \mapsto \int_{u(s, \theta)}^{v(s, \theta)} P(s, \xi) Q(\xi, \theta)\,d\xi$. -/
noncomputable def volterraKernelProd (P Q u v : Polynomial (Polynomial ℝ)) :
    Polynomial (Polynomial ℝ) :=
  ∑ a₂ ∈ P.support, ∑ a₁ ∈ (P.coeff a₂).support,
    ∑ b₂ ∈ Q.support, ∑ b₁ ∈ (Q.coeff b₂).support,
      Polynomial.monomial a₂
        (Polynomial.monomial b₁
          (((P.coeff a₂).coeff a₁ * (Q.coeff b₂).coeff b₁) / (a₁ + b₂ + 1))) *
        (v ^ (a₁ + b₂ + 1) - u ^ (a₁ + b₂ + 1))

theorem evalPoly2_volterraKernelProd (P Q u v : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 (volterraKernelProd P Q u v) s θ =
      ∫ ξ in (evalPoly2 u s θ)..(evalPoly2 v s θ), evalPoly2 P s ξ * evalPoly2 Q ξ θ := by
  have hint_expand : ∀ ξ : ℝ, evalPoly2 P s ξ * evalPoly2 Q ξ θ =
      ∑ a₂ ∈ P.support, ∑ a₁ ∈ (P.coeff a₂).support,
        ∑ b₂ ∈ Q.support, ∑ b₁ ∈ (Q.coeff b₂).support,
          ((P.coeff a₂).coeff a₁ * (Q.coeff b₂).coeff b₁ * s ^ a₂ * θ ^ b₁) *
            ξ ^ (a₁ + b₂) := by
    intro ξ
    rw [evalPoly2_sum_expansion P s ξ, evalPoly2_sum_expansion Q ξ θ]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ =>
      Finset.sum_congr rfl fun a₁ _ =>
      Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
    rw [pow_add]; ring
  simp_rw [hint_expand]
  set U := evalPoly2 u s θ
  set V := evalPoly2 v s θ
  have hint_step : ∀ (a₂ a₁ b₂ b₁ : ℕ),
      (∫ ξ in U..V,
        ((P.coeff a₂).coeff a₁ * (Q.coeff b₂).coeff b₁ * s ^ a₂ * θ ^ b₁) * ξ ^ (a₁ + b₂)) =
      (((P.coeff a₂).coeff a₁ * (Q.coeff b₂).coeff b₁) / (a₁ + b₂ + 1) * θ ^ b₁ * s ^ a₂) *
        (V ^ (a₁ + b₂ + 1) - U ^ (a₁ + b₂ + 1)) := by
    intro a₂ a₁ b₂ b₁
    rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; ring
  have hint_term : ∀ a₂ a₁ b₂ b₁, IntervalIntegrable
      (fun ξ => ((P.coeff a₂).coeff a₁ * (Q.coeff b₂).coeff b₁ * s ^ a₂ * θ ^ b₁) *
        ξ ^ (a₁ + b₂)) volume U V := fun a₂ a₁ b₂ b₁ =>
    (continuous_const.mul (continuous_pow (a₁ + b₂))).intervalIntegrable U V
  have hsum4 : (∫ ξ in U..V,
      ∑ a₂ ∈ P.support, ∑ a₁ ∈ (P.coeff a₂).support,
        ∑ b₂ ∈ Q.support, ∑ b₁ ∈ (Q.coeff b₂).support,
          ((P.coeff a₂).coeff a₁ * (Q.coeff b₂).coeff b₁ * s ^ a₂ * θ ^ b₁) *
            ξ ^ (a₁ + b₂)) =
      ∑ a₂ ∈ P.support, ∑ a₁ ∈ (P.coeff a₂).support,
        ∑ b₂ ∈ Q.support, ∑ b₁ ∈ (Q.coeff b₂).support,
          ∫ ξ in U..V,
            ((P.coeff a₂).coeff a₁ * (Q.coeff b₂).coeff b₁ * s ^ a₂ * θ ^ b₁) *
              ξ ^ (a₁ + b₂) := by
    rw [intervalIntegral_sum P.support _ U V fun a₂ _ =>
      intervalIntegrable_sum _ _ U V fun a₁ _ =>
        intervalIntegrable_sum _ _ U V fun b₂ _ =>
          intervalIntegrable_sum _ _ U V fun b₁ _ => hint_term a₂ a₁ b₂ b₁]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [intervalIntegral_sum (P.coeff a₂).support _ U V fun a₁ _ =>
      intervalIntegrable_sum _ _ U V fun b₂ _ =>
        intervalIntegrable_sum _ _ U V fun b₁ _ => hint_term a₂ a₁ b₂ b₁]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [intervalIntegral_sum Q.support _ U V fun b₂ _ =>
      intervalIntegrable_sum _ _ U V fun b₁ _ => hint_term a₂ a₁ b₂ b₁]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    exact intervalIntegral_sum (Q.coeff b₂).support _ U V fun b₁ _ => hint_term a₂ a₁ b₂ b₁
  rw [hsum4]
  simp_rw [hint_step, volterraKernelProd, evalPoly2_eq]
  simp only [poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_monomial, Polynomial.eval_C]
  rfl

end

/-! ### Measure-Theoretic Fubini and Integrability Helpers -/

private lemma continuous_euclid_coord {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp j) :=
  (continuous_apply j).comp
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.continuous

private lemma coord_abs_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |x.ofLp j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma poly1_bound_on_unit (q : Polynomial ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Set.Icc (-1 : ℝ) 0, |q.eval θ| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous.continuousOn
  exact ⟨max M 0, le_max_right M 0, fun θ hθ =>
    le_trans (by simpa [Real.norm_eq_abs] using hM θ hθ) (le_max_left M 0)⟩

private lemma poly2_continuous (r : Polynomial (Polynomial ℝ)) :
    Continuous (fun p : ℝ × ℝ => evalPoly2 r p.1 p.2) := by
  simp_rw [evalPoly2_sum_expansion]
  exact continuous_sum _ _ fun k _ => continuous_sum _ _ fun l _ =>
    (continuous_const.mul (continuous_fst.pow k)).mul (continuous_snd.pow l)

private lemma poly2_eval_fst_continuous (r : Polynomial (Polynomial ℝ)) (s : ℝ) :
    Continuous (fun θ => evalPoly2 r s θ) :=
  (poly2_continuous r).comp (continuous_const.prodMk continuous_id)

private lemma poly2_measurable (r : Polynomial (Polynomial ℝ)) :
    Measurable (fun p : ℝ × ℝ => evalPoly2 r p.1 p.2) :=
  (poly2_continuous r).measurable

private lemma poly2_bound_on_unit (r : Polynomial (Polynomial ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 0, ∀ θ ∈ Set.Icc (-1 : ℝ) 0,
      |evalPoly2 r s θ| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (poly2_continuous r).continuousOn
  exact ⟨max M 0, le_max_right M 0, fun s hs θ hθ =>
    le_trans (by simpa [Real.norm_eq_abs] using hM (s, θ) ⟨hs, hθ⟩) (le_max_left M 0)⟩

private lemma integrable_unit_poly1_coord {n : ℕ} (q : Polynomial ℝ) (f : L2Vec n) (j : Fin n) :
    Integrable (fun θ => q.eval θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := by
  obtain ⟨M, hM0, hM⟩ := poly1_bound_on_unit q
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  refine ((hf2.integrable one_le_two).norm.const_mul M).mono'
    (q.continuous.aestronglyMeasurable.mul
      ((continuous_euclid_coord j).comp_aestronglyMeasurable hf2.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM θ hθ) (coord_abs_le_norm _ j) (abs_nonneg _) hM0

private lemma integrable_unit_poly2_coord {n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (j : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    Integrable (fun θ => evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
      unitMeasure := by
  obtain ⟨M, hM0, hM⟩ := poly2_bound_on_unit r
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  refine ((hf2.integrable one_le_two).norm.const_mul M).mono'
    ((poly2_eval_fst_continuous r s).aestronglyMeasurable.mul
      ((continuous_euclid_coord j).comp_aestronglyMeasurable hf2.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM s hs θ hθ) (coord_abs_le_norm _ j) (abs_nonneg _) hM0

private lemma integrable_unit_poly1_coord_mul_coord {m n : ℕ} (q : Polynomial ℝ)
    (f : L2Vec m) (i : Fin m) (g : L2Vec n) (j : Fin n) :
    Integrable (fun s => q.eval s * (f : ℝ → EuclideanSpace ℝ (Fin m)) s i *
      (g : ℝ → EuclideanSpace ℝ (Fin n)) s j) unitMeasure := by
  obtain ⟨M, hM0, hM⟩ := poly1_bound_on_unit q
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin m)) 2 unitMeasure := Lp.memLp f
  have hg2 : MemLp (g : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp g
  refine ((hf2.norm.integrable_mul hg2.norm).const_mul M).mono'
    (((q.continuous.aestronglyMeasurable.mul
      ((continuous_euclid_coord i).comp_aestronglyMeasurable hf2.aestronglyMeasurable)).mul
      ((continuous_euclid_coord j).comp_aestronglyMeasurable hg2.aestronglyMeasurable))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |q.eval s| * |(f : ℝ → EuclideanSpace ℝ (Fin m)) s i| *
        |(g : ℝ → EuclideanSpace ℝ (Fin n)) s j|
      ≤ M * ‖(f : ℝ → EuclideanSpace ℝ (Fin m)) s‖ *
          ‖(g : ℝ → EuclideanSpace ℝ (Fin n)) s‖ := by
        gcongr
        · exact hM s hs
        · exact coord_abs_le_norm _ i
        · exact coord_abs_le_norm _ j
    _ = M * ((fun x => ‖(f : ℝ → EuclideanSpace ℝ (Fin m)) x‖) *
          (fun x => ‖(g : ℝ → EuclideanSpace ℝ (Fin n)) x‖)) s := by
        simp [Pi.mul_apply, mul_assoc]

private lemma vol_restrict_ioc_left {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) s) =
      unitMeasure.restrict (Set.Ioc (-1 : ℝ) s) := by
  rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact (Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
    (Set.Icc_subset_Icc_right hs.2))).symm

private lemma vol_restrict_ioc_right {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    MeasureTheory.volume.restrict (Set.Ioc s 0) =
      unitMeasure.restrict (Set.Ioc s 0) := by
  rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact (Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
    (Set.Icc_subset_Icc_left hs.1))).symm

private lemma unitMeasure_ne_pt (c : ℝ) : ∀ᵐ x ∂unitMeasure, x ≠ c := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬x ≠ c} = {c} := by ext x; simp
  rw [hsub, unitMeasure_def]
  exact le_antisymm (Measure.restrict_apply_le _ _ |>.trans_eq (measure_singleton c)) bot_le

private lemma measurableSet_volterra_left :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-1 : ℝ) p.1} := by
  simp only [Set.mem_Ioc]
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)

private lemma measurableSet_volterra_right :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 0} := by
  simp only [Set.mem_Ioc]
  exact (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)

private lemma ae_prod_mem_Icc :
    ∀ᵐ p : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
      p.1 ∈ Set.Icc (-1 : ℝ) 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 0 := by
  rw [MeasureTheory.ae_iff]
  have hsub : {p : ℝ × ℝ | ¬(p.1 ∈ Set.Icc (-1 : ℝ) 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 0)} ⊆
      ({x : ℝ | x ∉ Set.Icc (-1 : ℝ) 0} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {y : ℝ | y ∉ Set.Icc (-1 : ℝ) 0}) := by
    rintro ⟨x, y⟩ hxy
    simp only [not_and_or, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and,
      Set.mem_ofPred_eq] at hxy ⊢
    exact hxy
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · have h0 : unitMeasure {x : ℝ | x ∉ Set.Icc (-1 : ℝ) 0} = 0 :=
      ae_iff.mp (ae_restrict_mem measurableSet_Icc)
    rw [Measure.prod_prod, h0, zero_mul]
  · have h0 : unitMeasure {y : ℝ | y ∉ Set.Icc (-1 : ℝ) 0} = 0 :=
      ae_iff.mp (ae_restrict_mem measurableSet_Icc)
    rw [Measure.prod_prod, h0, mul_zero]

private lemma integrable_prod_kernel_coord {m n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec m) (i : Fin m) (g : L2Vec n) (j : Fin n) :
    Integrable
      (fun p : ℝ × ℝ => evalPoly2 r p.1 p.2 *
        (f : ℝ → EuclideanSpace ℝ (Fin m)) p.2 i *
        (g : ℝ → EuclideanSpace ℝ (Fin n)) p.1 j)
      (unitMeasure.prod unitMeasure) := by
  obtain ⟨M, hM0, hM⟩ := poly2_bound_on_unit r
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin m)) 2 unitMeasure := Lp.memLp f
  have hg2 : MemLp (g : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp g
  have hprod : Integrable
      (fun p : ℝ × ℝ => M * (‖(f : ℝ → EuclideanSpace ℝ (Fin m)) p.2‖ *
        ‖(g : ℝ → EuclideanSpace ℝ (Fin n)) p.1‖))
      (unitMeasure.prod unitMeasure) :=
    ((hg2.integrable one_le_two).norm.mul_prod (hf2.integrable one_le_two).norm).const_mul M
      |>.congr (ae_of_all _ fun _ => by ring)
  refine hprod.mono'
    (((poly2_measurable r).aestronglyMeasurable.mul
      ((continuous_euclid_coord i).comp_aestronglyMeasurable
        hf2.aestronglyMeasurable).comp_snd).mul
      ((continuous_euclid_coord j).comp_aestronglyMeasurable
        hg2.aestronglyMeasurable).comp_fst) ?_
  filter_upwards [ae_prod_mem_Icc] with p ⟨hp1, hp2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
  calc |evalPoly2 r p.1 p.2| * |(f : ℝ → EuclideanSpace ℝ (Fin m)) p.2 i| *
        |(g : ℝ → EuclideanSpace ℝ (Fin n)) p.1 j|
      ≤ M * ‖(f : ℝ → EuclideanSpace ℝ (Fin m)) p.2‖ *
          ‖(g : ℝ → EuclideanSpace ℝ (Fin n)) p.1‖ := by
        gcongr
        · exact hM p.1 hp1 p.2 hp2
        · exact coord_abs_le_norm _ i
        · exact coord_abs_le_norm _ j

private lemma integrable_volterra_left_outer {m n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec m) (i : Fin m) (g : L2Vec n) (j : Fin n) :
    Integrable (fun s =>
      (∫ θ in Set.Ioc (-1 : ℝ) s, evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i) *
      (g : ℝ → EuclideanSpace ℝ (Fin n)) s j) unitMeasure := by
  have hint_p : Integrable (fun p : ℝ × ℝ => Set.indicator (Set.Ioc (-1 : ℝ) p.1)
      (fun θ => evalPoly2 r p.1 θ * (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i *
        (g : ℝ → EuclideanSpace ℝ (Fin n)) p.1 j) p.2)
      (unitMeasure.prod unitMeasure) :=
    ((integrable_prod_kernel_coord r f i g j).indicator measurableSet_volterra_left).congr
      (ae_of_all _ fun p => by
        by_cases hp : p.2 ∈ Set.Ioc (-1 : ℝ) p.1
        · dsimp only
          rw [Set.indicator_of_mem hp,
            Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-1 : ℝ) p.1} from hp)]
        · dsimp only
          rw [Set.indicator_of_notMem hp,
            Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-1 : ℝ) p.1} from hp)])
  refine hint_p.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [vol_restrict_ioc_left hs, ← integral_mul_const, ← integral_indicator measurableSet_Ioc]

private lemma integrable_volterra_right_outer {m n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec m) (i : Fin m) (g : L2Vec n) (j : Fin n) :
    Integrable (fun s =>
      (∫ θ in Set.Ioc s 0, evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i) *
      (g : ℝ → EuclideanSpace ℝ (Fin n)) s j) unitMeasure := by
  have hint_p : Integrable (fun p : ℝ × ℝ => Set.indicator (Set.Ioc p.1 0)
      (fun θ => evalPoly2 r p.1 θ * (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i *
        (g : ℝ → EuclideanSpace ℝ (Fin n)) p.1 j) p.2)
      (unitMeasure.prod unitMeasure) :=
    ((integrable_prod_kernel_coord r f i g j).indicator measurableSet_volterra_right).congr
      (ae_of_all _ fun p => by
        by_cases hp : p.2 ∈ Set.Ioc p.1 0
        · dsimp only
          rw [Set.indicator_of_mem hp,
            Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 0} from hp)]
        · dsimp only
          rw [Set.indicator_of_notMem hp,
            Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 0} from hp)])
  refine hint_p.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [vol_restrict_ioc_right hs, ← integral_mul_const, ← integral_indicator measurableSet_Ioc]

private lemma volterra_fubini_swap {m n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec m) (i : Fin m) (g : L2Vec n) (j : Fin n) :
    (∫ s, (∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (swapPoly2 r) s θ * (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i) *
      (g : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) =
    (∫ θ, (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i *
      (∫ s in Set.Ioc θ 0, evalPoly2 r θ s * (g : ℝ → EuclideanSpace ℝ (Fin n)) s j)
      ∂unitMeasure) := by
  have hint_prod : Integrable
      (fun p : ℝ × ℝ => Set.indicator (Set.Ioc (-1 : ℝ) p.1)
        (fun θ => evalPoly2 r p.2 p.1 *
          (f : ℝ → EuclideanSpace ℝ (Fin m)) p.2 i *
          (g : ℝ → EuclideanSpace ℝ (Fin n)) p.1 j) p.2)
      (unitMeasure.prod unitMeasure) :=
    ((integrable_prod_kernel_coord (swapPoly2 r) f i g j).indicator
      measurableSet_volterra_left).congr
      (ae_of_all _ fun p => by
        by_cases hp : p.2 ∈ Set.Ioc (-1 : ℝ) p.1
        · dsimp only
          rw [Set.indicator_of_mem hp,
            Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-1 : ℝ) p.1} from hp),
            evalPoly2_swapPoly2]
        · dsimp only
          rw [Set.indicator_of_notMem hp,
            Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-1 : ℝ) p.1} from hp)])
  have h1 : (∫ s, (∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (swapPoly2 r) s θ * (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i) *
      (g : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) =
      ∫ s, ∫ θ, Set.indicator (Set.Ioc (-1 : ℝ) s)
        (fun θ => evalPoly2 r θ s *
          (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i *
          (g : ℝ → EuclideanSpace ℝ (Fin n)) s j) θ ∂unitMeasure ∂unitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [vol_restrict_ioc_left hs, ← integral_mul_const, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    by_cases hθ : θ ∈ Set.Ioc (-1 : ℝ) s
    · simp only [Set.indicator_of_mem hθ, evalPoly2_swapPoly2]
    · simp only [Set.indicator_of_notMem hθ]
  have h2 : (∫ θ, (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i *
      (∫ s in Set.Ioc θ 0, evalPoly2 r θ s * (g : ℝ → EuclideanSpace ℝ (Fin n)) s j)
      ∂unitMeasure) =
      ∫ θ, ∫ s, Set.indicator (Set.Ioc θ 0)
        (fun s => evalPoly2 r θ s *
          (f : ℝ → EuclideanSpace ℝ (Fin m)) θ i *
          (g : ℝ → EuclideanSpace ℝ (Fin n)) s j) s ∂unitMeasure ∂unitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [vol_restrict_ioc_right hθ, ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : s ∈ Set.Ioc θ 0
    · simp only [Set.indicator_of_mem hs]; ring
    · simp only [Set.indicator_of_notMem hs]
  rw [h1, h2, MeasureTheory.integral_integral_swap hint_prod]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, unitMeasure_ne_pt (-1)] with θ hθ hθm1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, unitMeasure_ne_pt θ] with s hs hsθ
  have hiff : θ ∈ Set.Ioc (-1 : ℝ) s ↔ s ∈ Set.Ioc θ 0 := by
    simp only [Set.mem_Ioc] at hθ hs ⊢
    exact ⟨fun ⟨_, hθs⟩ => ⟨lt_of_le_of_ne hθs hsθ.symm, hs.2⟩,
      fun ⟨hθs, _⟩ => ⟨lt_of_le_of_ne hθ.1 hθm1.symm, le_of_lt hθs⟩⟩
  by_cases hmem : θ ∈ Set.Ioc (-1 : ℝ) s
  · simp [hmem, hiff.mp hmem]
  · simp [hmem, mt hiff.mpr hmem]

private lemma integral_unit_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) unitMeasure) :
    (∫ x, ∑ i ∈ s, f i x ∂unitMeasure) = ∑ i ∈ s, ∫ x, f i x ∂unitMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum s f unitMeasure fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_unit_sum2_add4 {α β γ δ ε : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [Fintype ε]
    (f₁ : α → β → ℝ → ℝ) (f₂ : γ → δ → ℝ → ℝ) (f₃ : γ → δ → ℝ → ℝ) (f₄ : γ → ε → ℝ → ℝ)
    (h₁ : ∀ j i, Integrable (f₁ j i) unitMeasure)
    (h₂ : ∀ j i, Integrable (f₂ j i) unitMeasure)
    (h₃ : ∀ j i, Integrable (f₃ j i) unitMeasure)
    (h₄ : ∀ j i, Integrable (f₄ j i) unitMeasure) :
    (∫ s, ((∑ j, ∑ i, f₁ j i s) + (∑ j, ∑ i, f₂ j i s) +
      (∑ j, ∑ i, f₃ j i s) + (∑ j, ∑ i, f₄ j i s)) ∂unitMeasure) =
    (∑ j, ∑ i, ∫ s, f₁ j i s ∂unitMeasure) + (∑ j, ∑ i, ∫ s, f₂ j i s ∂unitMeasure) +
    (∑ j, ∑ i, ∫ s, f₃ j i s ∂unitMeasure) + (∑ j, ∑ i, ∫ s, f₄ j i s ∂unitMeasure) := by
  have H1 := integrable_sum Finset.univ _ unitMeasure fun j _ =>
    integrable_sum Finset.univ _ unitMeasure fun i _ => h₁ j i
  have H2 := integrable_sum Finset.univ _ unitMeasure fun j _ =>
    integrable_sum Finset.univ _ unitMeasure fun i _ => h₂ j i
  have H3 := integrable_sum Finset.univ _ unitMeasure fun j _ =>
    integrable_sum Finset.univ _ unitMeasure fun i _ => h₃ j i
  have H4 := integrable_sum Finset.univ _ unitMeasure fun j _ =>
    integrable_sum Finset.univ _ unitMeasure fun i _ => h₄ j i
  have H12 : Integrable (fun s => (∑ j, ∑ i, f₁ j i s) + (∑ j, ∑ i, f₂ j i s)) unitMeasure :=
    H1.add H2
  have H123 : Integrable (fun s => (∑ j, ∑ i, f₁ j i s) + (∑ j, ∑ i, f₂ j i s) +
      (∑ j, ∑ i, f₃ j i s)) unitMeasure :=
    H12.add H3
  rw [integral_add H123 H4, integral_add H12 H3, integral_add H1 H2,
    integral_unit_sum Finset.univ _ fun j _ =>
      integrable_sum Finset.univ _ unitMeasure fun i _ => h₁ j i,
    integral_unit_sum Finset.univ _ fun j _ =>
      integrable_sum Finset.univ _ unitMeasure fun i _ => h₂ j i,
    integral_unit_sum Finset.univ _ fun j _ =>
      integrable_sum Finset.univ _ unitMeasure fun i _ => h₃ j i,
    integral_unit_sum Finset.univ _ fun j _ =>
      integrable_sum Finset.univ _ unitMeasure fun i _ => h₄ j i]
  simp_rw [integral_unit_sum Finset.univ _ fun _ _ => h₁ _ _,
    integral_unit_sum Finset.univ _ fun _ _ => h₂ _ _,
    integral_unit_sum Finset.univ _ fun _ _ => h₃ _ _,
    integral_unit_sum Finset.univ _ fun _ _ => h₄ _ _]

public section

/-! ### 4-PI Adjoint Closure (Section 4.1) -/

namespace FourPIParams

/-- Adjoint 4-PI parameters $\mathcal{P}^* \in \Pi_{n,q}^{m,p}$ for
$\mathcal{P} \in \Pi_{q,n}^{p,m}$ (Section 4.1 of Braghini–Tognetti–Peet). -/
@[expose] noncomputable def adjointParams {p q m n : ℕ} (a : FourPIParams p q m n) :
    FourPIParams m n p q where
  P := a.P.transpose
  Q₁ := fun i j => a.Q₂ j i
  Q₂ := fun i j => a.Q₁ j i
  R₀ := fun i j => a.R₀ j i
  R₁ := fun i j => swapPoly2 (a.R₂ j i)
  R₂ := fun i j => swapPoly2 (a.R₁ j i)

@[simp] theorem adjointParams_P {p q m n : ℕ} (a : FourPIParams p q m n) :
    a.adjointParams.P = a.P.transpose := rfl
@[simp] theorem adjointParams_Q₁ {p q m n : ℕ} (a : FourPIParams p q m n) (i : Fin m) (j : Fin q) :
    a.adjointParams.Q₁ i j = a.Q₂ j i := rfl
@[simp] theorem adjointParams_Q₂ {p q m n : ℕ} (a : FourPIParams p q m n) (i : Fin n) (j : Fin p) :
    a.adjointParams.Q₂ i j = a.Q₁ j i := rfl
@[simp] theorem adjointParams_R₀ {p q m n : ℕ} (a : FourPIParams p q m n) (i : Fin n) (j : Fin q) :
    a.adjointParams.R₀ i j = a.R₀ j i := rfl
@[simp] theorem adjointParams_R₁ {p q m n : ℕ} (a : FourPIParams p q m n) (i : Fin n) (j : Fin q) :
    a.adjointParams.R₁ i j = swapPoly2 (a.R₂ j i) := rfl
@[simp] theorem adjointParams_R₂ {p q m n : ℕ} (a : FourPIParams p q m n) (i : Fin n) (j : Fin q) :
    a.adjointParams.R₂ i j = swapPoly2 (a.R₁ j i) := rfl

/-- The adjoint 4-PI parameters realize the Hilbert-space adjoint $\mathcal{P}^*$. -/
theorem adjointParams_toCLM {p q m n : ℕ} (a : FourPIParams p q m n) :
    a.adjointParams.toCLM = a.toCLM.adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [inner_rl2_eq, inner_rl2_eq]
  have heuc : ∀ {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)),
      ⟪x, y⟫_ℝ = ∑ i : Fin k, x.ofLp i * y.ofLp i := by
    intro k x y; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]
  have hlhs_top : ⟪(a.adjointParams.toCLM u).ofLp.1, v.ofLp.1⟫_ℝ =
      (∑ i : Fin m, ∑ j : Fin p, a.P j i * u.ofLp.1.ofLp j * v.ofLp.1.ofLp i) +
      (∑ i : Fin m, ∑ j : Fin q,
        (∫ θ, (a.Q₂ j i).eval θ * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ j ∂unitMeasure) *
          v.ofLp.1.ofLp i) := by
    rw [heuc, toCLM_apply_fst]
    simp only [adjointParams_P, adjointParams_Q₁, Matrix.transpose_apply,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have hrhs_top : ⟪u.ofLp.1, (a.toCLM v).ofLp.1⟫_ℝ =
      (∑ j : Fin p, ∑ i : Fin m, u.ofLp.1.ofLp j * (a.P j i * v.ofLp.1.ofLp i)) +
      (∑ j : Fin p, ∑ i : Fin n, u.ofLp.1.ofLp j *
        ∫ θ, (a.Q₁ j i).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ i ∂unitMeasure) := by
    rw [heuc, toCLM_apply_fst]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hlhs_bot : ⟪(a.adjointParams.toCLM u).ofLp.2, v.ofLp.2⟫_ℝ =
      (∑ j : Fin n, ∑ i : Fin p, u.ofLp.1.ofLp i *
        ∫ s, (a.Q₁ i j).eval s * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) +
      (∑ j : Fin n, ∑ i : Fin q,
        ∫ s, (a.R₀ i j).eval s * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s i *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) +
      (∑ j : Fin n, ∑ i : Fin q,
        ∫ s, (∫ θ in Set.Ioc (-1 : ℝ) s, evalPoly2 (swapPoly2 (a.R₂ i j)) s θ *
            (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) +
      (∑ j : Fin n, ∑ i : Fin q,
        ∫ s, (∫ θ in Set.Ioc s 0, evalPoly2 (swapPoly2 (a.R₁ i j)) s θ *
            (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) := by
    rw [L2.inner_def, integral_congr_ae (by
      filter_upwards [toCLM_apply_snd_ae a.adjointParams u] with s hs
      rw [hs, heuc])]
    simp only [adjointParams_Q₂, adjointParams_R₀, adjointParams_R₁,
      adjointParams_R₂, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [integral_unit_sum2_add4 _ _ _ _
      (fun j i => by simpa [mul_assoc, mul_left_comm] using
        (integrable_unit_poly1_coord (a.Q₁ i j) v.ofLp.2 j).const_mul (u.ofLp.1.ofLp i))
      (fun j i => integrable_unit_poly1_coord_mul_coord (a.R₀ i j) u.ofLp.2 i v.ofLp.2 j)
      (fun j i => integrable_volterra_left_outer (swapPoly2 (a.R₂ i j)) u.ofLp.2 i v.ofLp.2 j)
      (fun j i => integrable_volterra_right_outer (swapPoly2 (a.R₁ i j)) u.ofLp.2 i v.ofLp.2 j)]
    congr 3
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun s => (a.Q₁ i j).eval s * u.ofLp.1.ofLp i *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) =
      fun s => u.ofLp.1.ofLp i * ((a.Q₁ i j).eval s *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) by ext; ring, integral_const_mul]
  have hrhs_bot : ⟪u.ofLp.2, (a.toCLM v).ofLp.2⟫_ℝ =
      (∑ i : Fin m, ∑ j : Fin q,
        (∫ s, (a.Q₂ j i).eval s * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s j ∂unitMeasure) *
          v.ofLp.1.ofLp i) +
      (∑ j : Fin n, ∑ i : Fin q,
        ∫ s, (a.R₀ i j).eval s * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s i *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) +
      (∑ j : Fin n, ∑ i : Fin q,
        ∫ θ, (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i *
          (∫ s in Set.Ioc θ 0, evalPoly2 (a.R₂ i j) θ s *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) ∂unitMeasure) +
      (∑ j : Fin n, ∑ i : Fin q,
        ∫ θ, (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i *
          (∫ s in Set.Ioc (-1 : ℝ) θ, evalPoly2 (a.R₁ i j) θ s *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) ∂unitMeasure) := by
    rw [L2.inner_def, integral_congr_ae (by
      filter_upwards [toCLM_apply_snd_ae a v] with s hs
      rw [hs, heuc])]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [show (∫ s, ((∑ i : Fin q, ∑ j : Fin m,
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s i * ((a.Q₂ i j).eval s * v.ofLp.1.ofLp j)) +
      (∑ i : Fin q, ∑ j : Fin n,
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s i * ((a.R₀ i j).eval s *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j)) +
      (∑ i : Fin q, ∑ j : Fin n,
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s i *
          ∫ θ in Set.Ioc (-1 : ℝ) s, evalPoly2 (a.R₁ i j) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ i : Fin q, ∑ j : Fin n,
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s i *
          ∫ θ in Set.Ioc s 0, evalPoly2 (a.R₂ i j) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)) ∂unitMeasure) =
      ∫ s, ((∑ j : Fin q, ∑ i : Fin m,
        (a.Q₂ j i).eval s * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s j * v.ofLp.1.ofLp i) +
      (∑ j : Fin q, ∑ i : Fin n,
        (a.R₀ j i).eval s * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s j *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s i) +
      (∑ j : Fin q, ∑ i : Fin n,
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s j *
          ∫ θ in Set.Ioc (-1 : ℝ) s, evalPoly2 (a.R₁ j i) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ i) +
      (∑ j : Fin q, ∑ i : Fin n,
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s j *
          ∫ θ in Set.Ioc s 0, evalPoly2 (a.R₂ j i) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ i)) ∂unitMeasure from
      integral_congr_ae (ae_of_all _ fun _ => by
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)]
    rw [integral_unit_sum2_add4 _ _ _ _
      (fun j i => (integrable_unit_poly1_coord (a.Q₂ j i) u.ofLp.2 j).mul_const _)
      (fun j i => integrable_unit_poly1_coord_mul_coord (a.R₀ j i) u.ofLp.2 j v.ofLp.2 i)
      (fun j i => (integrable_volterra_left_outer (a.R₁ j i) v.ofLp.2 i u.ofLp.2 j).congr
        (ae_of_all _ fun _ => mul_comm _ _))
      (fun j i => (integrable_volterra_right_outer (a.R₂ j i) v.ofLp.2 i u.ofLp.2 j).congr
        (ae_of_all _ fun _ => mul_comm _ _))]
    simp_rw [integral_mul_const]
    rw [Finset.sum_comm,
      show (∑ j : Fin q, ∑ i : Fin n, ∫ s, (a.R₀ j i).eval s *
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s j *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s i ∂unitMeasure) =
      ∑ j : Fin n, ∑ i : Fin q, ∫ s, (a.R₀ i j).eval s *
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s i *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure by rw [Finset.sum_comm],
      show (∑ j : Fin q, ∑ i : Fin n, ∫ θ, (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ j *
        (∫ s in Set.Ioc (-1 : ℝ) θ, evalPoly2 (a.R₁ j i) θ s *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s i) ∂unitMeasure) =
      ∑ j : Fin n, ∑ i : Fin q, ∫ θ, (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i *
        (∫ s in Set.Ioc (-1 : ℝ) θ, evalPoly2 (a.R₁ i j) θ s *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) ∂unitMeasure by rw [Finset.sum_comm],
      show (∑ j : Fin q, ∑ i : Fin n, ∫ θ, (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ j *
        (∫ s in Set.Ioc θ 0, evalPoly2 (a.R₂ j i) θ s *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s i) ∂unitMeasure) =
      ∑ j : Fin n, ∑ i : Fin q, ∫ θ, (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i *
        (∫ s in Set.Ioc θ 0, evalPoly2 (a.R₂ i j) θ s *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) ∂unitMeasure by rw [Finset.sum_comm]]
    ring
  rw [hlhs_top, hlhs_bot, hrhs_top, hrhs_bot]
  have hp_eq : (∑ i : Fin m, ∑ j : Fin p, a.P j i * u.ofLp.1.ofLp j * v.ofLp.1.ofLp i) =
      ∑ j : Fin p, ∑ i : Fin m, u.ofLp.1.ofLp j * (a.P j i * v.ofLp.1.ofLp i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hq1_eq : (∑ j : Fin n, ∑ i : Fin p, u.ofLp.1.ofLp i *
        ∫ s, (a.Q₁ i j).eval s * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) =
      ∑ j : Fin p, ∑ i : Fin n, u.ofLp.1.ofLp j *
        ∫ θ, (a.Q₁ j i).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ i ∂unitMeasure :=
    Finset.sum_comm
  have hr1_eq : (∑ j : Fin n, ∑ i : Fin q,
        ∫ s, (∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (swapPoly2 (a.R₂ i j)) s θ *
            (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) =
      ∑ j : Fin n, ∑ i : Fin q,
        ∫ θ, (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i *
          (∫ s in Set.Ioc θ 0, evalPoly2 (a.R₂ i j) θ s *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) ∂unitMeasure :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      volterra_fubini_swap (a.R₂ i j) u.ofLp.2 i v.ofLp.2 j
  have hr2_eq : (∑ j : Fin n, ∑ i : Fin q,
        ∫ s, (∫ θ in Set.Ioc s 0,
          evalPoly2 (swapPoly2 (a.R₁ i j)) s θ *
            (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j ∂unitMeasure) =
      ∑ j : Fin n, ∑ i : Fin q,
        ∫ θ, (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) θ i *
          (∫ s in Set.Ioc (-1 : ℝ) θ, evalPoly2 (a.R₁ i j) θ s *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) ∂unitMeasure := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hsw := (volterra_fubini_swap (swapPoly2 (a.R₁ i j)) v.ofLp.2 j u.ofLp.2 i).symm
    refine Eq.trans ?_ (hsw.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [mul_comm]
    · refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [mul_comm]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => by
        simp only [evalPoly2_swapPoly2]
  rw [hp_eq, hq1_eq, hr1_eq, hr2_eq]
  ring

end FourPIParams

/-- The class of 4-PI operators is closed under Hilbert-space adjoint (Section 4.1). -/
theorem IsFourPI.adjoint {p q m n : ℕ} {T : RL2 m n →L[ℝ] RL2 p q}
    (hT : IsFourPI T) : IsFourPI T.adjoint := by
  rcases hT with ⟨a, rfl⟩
  exact ⟨a.adjointParams, a.adjointParams_toCLM⟩

end

end Papers.arxiv_2605_16631
