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

public import Papers.arxiv_2605_16631.FourPIVolterra

/-!
# Composition Closure of 4-PI Operators and Closed-Loop PIE Identity

Composition closure of 4-PI operators $\Pi_{q,n}^{p,m}$ (Section 4.1) and the closed-loop PIE
operator identity $\mathcal{A} + \mathcal{B} L \mathcal{C} = \mathcal{A}_{\mathrm{cl}}$
(Equation 7) of Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.FourPIParams.compParams`,
  `Papers.arxiv_2605_16631.FourPIParams.compParams_toCLM`, and
  `Papers.arxiv_2605_16631.IsFourPI.comp`: composition closure of 4-PI operators.
- `Papers.arxiv_2605_16631.pie_closed_loop_op_eq`: closed-loop PIE identity
  $\mathcal{A} + \mathcal{B} L \mathcal{C} = \mathcal{A}_{\mathrm{cl}}$ (Equation 7).

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: Section 4.1, `\label{PIE_CLo}` (Equation 7).
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial

private lemma evalPoly2_eq (r : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 r s θ = (r.eval (Polynomial.C s)).eval θ := rfl

private lemma evalPoly2_mul (a b : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 (a * b) s θ = evalPoly2 a s θ * evalPoly2 b s θ := by
  rw [evalPoly2_eq, Polynomial.eval_mul, Polynomial.eval_mul, ← evalPoly2_eq, ← evalPoly2_eq]

private lemma evalPoly2_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℝ)) (x θ : ℝ) :
    evalPoly2 (∑ i ∈ s, f i) x θ = ∑ i ∈ s, evalPoly2 (f i) x θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPoly2_eq]
  | insert i s hi ih => simp [Finset.sum_insert hi, evalPoly2_add, ih]

private lemma setIntegral_sum_evalPoly2 {n q : ℕ}
    (R : Fin q → Polynomial (Polynomial ℝ)) (f : L2Vec n) (l : Fin n)
    {S : Set ℝ} (hS : S ⊆ Set.Icc (-1 : ℝ) 0) (hS_meas : MeasurableSet S)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    (∫ θ in S, evalPoly2 (∑ k : Fin q, R k) t θ *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
    ∑ k : Fin q, ∫ θ in S, evalPoly2 (R k) t θ *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l := by
  simp_rw [evalPoly2_finset_sum]
  exact (setIntegral_sum_poly2_mul_coord R f l hS hS_meas ht).symm

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma integrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (μ : Measure ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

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

private lemma toEuclideanLin_ofLp_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) (i : Fin r) :
    ((Matrix.toEuclideanLin M) x).ofLp i = ∑ j : Fin c, M i j * x.ofLp j := by
  change Matrix.mulVec M x.ofLp i = _
  simp [Matrix.mulVec, dotProduct]

public section

/-- Embed a univariate polynomial $p(s)$ as a bivariate polynomial $(s, \theta) \mapsto p(s)$
independent of $\theta$. -/
noncomputable def liftPolyFst (p : Polynomial ℝ) : Polynomial (Polynomial ℝ) :=
  p.map Polynomial.C

@[simp]
theorem evalPoly2_liftPolyFst (p : Polynomial ℝ) (s θ : ℝ) :
    evalPoly2 (liftPolyFst p) s θ = p.eval s := by
  have hmap : (p.map Polynomial.C).eval (Polynomial.C s) = Polynomial.C (p.eval s) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.map_add, hp, hq]
    | monomial n a =>
      simp [Polynomial.map_monomial, Polynomial.eval_monomial, ← map_pow, ← map_mul]
  rw [liftPolyFst, evalPoly2_eq, hmap, Polynomial.eval_C]

/-! ### 4-PI Composition Closure (Section 4.1) -/

namespace FourPIParams

/-- Composition 4-PI parameters $\mathcal{A} \circ \mathcal{B} \in \Pi_{q,n}^{p,m}$
for $\mathcal{A} \in \Pi_{q,l}^{p,k}$ and $\mathcal{B} \in \Pi_{l,n}^{k,m}$
(Section 4.1 of Braghini–Tognetti–Peet). -/
@[expose] noncomputable def compParams {p q k l m n : ℕ}
    (a : FourPIParams p q k l) (b : FourPIParams k l m n) :
    FourPIParams p q m n where
  P := a.P * b.P + Matrix.of fun i j => ∑ r : Fin l, polyIntegralNeg1To0 (a.Q₁ i r * b.Q₂ r j)
  Q₁ := fun i j =>
    (∑ r : Fin k, Polynomial.C (a.P i r) * b.Q₁ r j) +
    (∑ r : Fin l, a.Q₁ i r * b.R₀ r j) +
    (∑ r : Fin l, poly2EvalFst
      (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j) (Polynomial.C Polynomial.X) 0) 0) +
    (∑ r : Fin l, poly2EvalFst
      (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
        (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0)
  Q₂ := fun i j =>
    (∑ r : Fin k, a.Q₂ i r * Polynomial.C (b.P r j)) +
    (∑ r : Fin l, a.R₀ i r * b.Q₂ r j) +
    (∑ r : Fin l,
      poly2EvalSnd (volterraKernelProd (a.R₁ i r) (swapPoly2 (liftPolySnd (b.Q₂ r j)))
        (Polynomial.C (Polynomial.C (-1))) Polynomial.X) 0) +
    (∑ r : Fin l,
      poly2EvalSnd (volterraKernelProd (a.R₂ i r) (swapPoly2 (liftPolySnd (b.Q₂ r j)))
        Polynomial.X 0) 0)
  R₀ := fun i j => ∑ r : Fin l, a.R₀ i r * b.R₀ r j
  R₁ := fun i j =>
    (∑ r : Fin k, liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) +
    (∑ r : Fin l, liftPolyFst (a.R₀ i r) * b.R₁ r j) +
    (∑ r : Fin l, a.R₁ i r * liftPolySnd (b.R₀ r j)) +
    (∑ r : Fin l, volterraKernelProd (a.R₁ i r) (b.R₁ r j)
      (Polynomial.C Polynomial.X) Polynomial.X) +
    (∑ r : Fin l, volterraKernelProd (a.R₁ i r) (b.R₂ r j)
      (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) +
    (∑ r : Fin l, volterraKernelProd (a.R₂ i r) (b.R₁ r j) Polynomial.X 0)
  R₂ := fun i j =>
    (∑ r : Fin k, liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) +
    (∑ r : Fin l, liftPolyFst (a.R₀ i r) * b.R₂ r j) +
    (∑ r : Fin l, a.R₂ i r * liftPolySnd (b.R₀ r j)) +
    (∑ r : Fin l, volterraKernelProd (a.R₁ i r) (b.R₂ r j)
      (Polynomial.C (Polynomial.C (-1))) Polynomial.X) +
    (∑ r : Fin l, volterraKernelProd (a.R₂ i r) (b.R₁ r j) (Polynomial.C Polynomial.X) 0) +
    (∑ r : Fin l, volterraKernelProd (a.R₂ i r) (b.R₂ r j) Polynomial.X (Polynomial.C Polynomial.X))

@[simp] theorem compParams_P {p q k l m n : ℕ}
    (a : FourPIParams p q k l) (b : FourPIParams k l m n) :
    (a.compParams b).P =
      a.P * b.P + Matrix.of fun i j => ∑ r : Fin l, polyIntegralNeg1To0 (a.Q₁ i r * b.Q₂ r j) :=
  rfl
@[simp] theorem compParams_Q₁ {p q k l m n : ℕ}
    (a : FourPIParams p q k l) (b : FourPIParams k l m n) :
    (a.compParams b).Q₁ = fun i j =>
      (∑ r : Fin k, Polynomial.C (a.P i r) * b.Q₁ r j) +
      (∑ r : Fin l, a.Q₁ i r * b.R₀ r j) +
      (∑ r : Fin l, poly2EvalFst
        (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j) (Polynomial.C Polynomial.X) 0) 0) +
      (∑ r : Fin l, poly2EvalFst
        (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
          (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0) :=
  rfl
@[simp] theorem compParams_Q₂ {p q k l m n : ℕ}
    (a : FourPIParams p q k l) (b : FourPIParams k l m n) :
    (a.compParams b).Q₂ = fun i j =>
      (∑ r : Fin k, a.Q₂ i r * Polynomial.C (b.P r j)) +
      (∑ r : Fin l, a.R₀ i r * b.Q₂ r j) +
      (∑ r : Fin l,
        poly2EvalSnd (volterraKernelProd (a.R₁ i r) (swapPoly2 (liftPolySnd (b.Q₂ r j)))
          (Polynomial.C (Polynomial.C (-1))) Polynomial.X) 0) +
      (∑ r : Fin l,
        poly2EvalSnd (volterraKernelProd (a.R₂ i r) (swapPoly2 (liftPolySnd (b.Q₂ r j)))
          Polynomial.X 0) 0) :=
  rfl
@[simp] theorem compParams_R₀ {p q k l m n : ℕ}
    (a : FourPIParams p q k l) (b : FourPIParams k l m n) :
    (a.compParams b).R₀ = fun i j => ∑ r : Fin l, a.R₀ i r * b.R₀ r j := rfl
@[simp] theorem compParams_R₁ {p q k l m n : ℕ}
    (a : FourPIParams p q k l) (b : FourPIParams k l m n) :
    (a.compParams b).R₁ = fun i j =>
      (∑ r : Fin k, liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) +
      (∑ r : Fin l, liftPolyFst (a.R₀ i r) * b.R₁ r j) +
      (∑ r : Fin l, a.R₁ i r * liftPolySnd (b.R₀ r j)) +
      (∑ r : Fin l, volterraKernelProd (a.R₁ i r) (b.R₁ r j)
        (Polynomial.C Polynomial.X) Polynomial.X) +
      (∑ r : Fin l, volterraKernelProd (a.R₁ i r) (b.R₂ r j)
        (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) +
      (∑ r : Fin l, volterraKernelProd (a.R₂ i r) (b.R₁ r j) Polynomial.X 0) :=
  rfl
@[simp] theorem compParams_R₂ {p q k l m n : ℕ}
    (a : FourPIParams p q k l) (b : FourPIParams k l m n) :
    (a.compParams b).R₂ = fun i j =>
      (∑ r : Fin k, liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) +
      (∑ r : Fin l, liftPolyFst (a.R₀ i r) * b.R₂ r j) +
      (∑ r : Fin l, a.R₂ i r * liftPolySnd (b.R₀ r j)) +
      (∑ r : Fin l, volterraKernelProd (a.R₁ i r) (b.R₂ r j)
        (Polynomial.C (Polynomial.C (-1))) Polynomial.X) +
      (∑ r : Fin l, volterraKernelProd (a.R₂ i r) (b.R₁ r j) (Polynomial.C Polynomial.X) 0) +
      (∑ r : Fin l, volterraKernelProd (a.R₂ i r) (b.R₂ r j)
        Polynomial.X (Polynomial.C Polynomial.X)) :=
  rfl

/-- The composition 4-PI parameters realize the operator composition
$\mathcal{A} \circ \mathcal{B}$. -/
theorem compParams_toCLM {p q k l m n : ℕ}
    (a : FourPIParams p q k l) (b : FourPIParams k l m n) :
    (a.compParams b).toCLM = a.toCLM.comp b.toCLM := by
  ext v
  refine rl2_ext ?_ ?_
  · ext i
    simp only [ContinuousLinearMap.comp_apply, toCLM_apply_fst, compParams_P, compParams_Q₁,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Polynomial.eval_add, eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, eval_poly2EvalFst]
    have hQ1_outer : ∀ r : Fin l,
        (∫ ξ, (a.Q₁ i r).eval ξ * ((b.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin l)) ξ r
          ∂unitMeasure) =
        (∑ j : Fin m, polyIntegralNeg1To0 (a.Q₁ i r * b.Q₂ r j) * v.ofLp.1.ofLp j) +
        (∑ j : Fin n, ∫ θ,
          ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ +
           evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
             (Polynomial.C Polynomial.X) 0) 0 θ +
           evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
             (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) := by
      intro r
      have hae := toCLM_apply_snd_ae b v
      have hcongr : (∫ ξ, (a.Q₁ i r).eval ξ *
          ((b.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin l)) ξ r ∂unitMeasure) =
          ∫ ξ, ((∑ j : Fin m, ((a.Q₁ i r * b.Q₂ r j).eval ξ) * v.ofLp.1.ofLp j) +
            (∑ j : Fin n, (a.Q₁ i r).eval ξ *
              ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)) +
            (∑ j : Fin n, (a.Q₁ i r).eval ξ *
              ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 (b.R₁ r j) ξ θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
            (∑ j : Fin n, (a.Q₁ i r).eval ξ *
              ∫ θ in Set.Ioc ξ 0, evalPoly2 (b.R₂ r j) ξ θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)) ∂unitMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [hξ]
        simp only [mul_add, Finset.mul_sum]
        congr 1; congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.eval_mul]; ring
      rw [hcongr]
      have hi1 : ∀ j : Fin m, Integrable
          (fun ξ => (a.Q₁ i r * b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j) unitMeasure := by
        intro j
        obtain ⟨M, hM0, hM⟩ := poly1_bound_on_unit (a.Q₁ i r * b.Q₂ r j)
        refine (MeasureTheory.integrable_const (M * |v.ofLp.1.ofLp j|)).mono'
          (((a.Q₁ i r * b.Q₂ r j).continuous.mul continuous_const).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM ξ hξ) (abs_nonneg _)
      have hi2 : ∀ j : Fin n, Integrable (fun ξ =>
          (a.Q₁ i r).eval ξ * ((b.R₀ r j).eval ξ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)) unitMeasure := by
        intro j
        refine (integrable_unit_poly1_coord (a.Q₁ i r * b.R₀ r j) v.ofLp.2 j).congr
          (ae_of_all _ fun ξ => by simp only [Polynomial.eval_mul]; ring)
      have hi3 : ∀ j : Fin n, Integrable (fun ξ =>
          (a.Q₁ i r).eval ξ * ∫ θ in Set.Ioc (-1 : ℝ) ξ,
            evalPoly2 (b.R₁ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
          unitMeasure := fun j =>
        (integrable_comp_volterra_left (liftPolySnd (a.Q₁ i r)) (b.R₁ r j) v.ofLp.2 j
          (s := 0) (by norm_num)).congr (ae_of_all _ fun _ => by simp)
      have hi4 : ∀ j : Fin n, Integrable (fun ξ =>
          (a.Q₁ i r).eval ξ * ∫ θ in Set.Ioc ξ 0,
            evalPoly2 (b.R₂ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
          unitMeasure := fun j =>
        (integrable_comp_volterra_right (liftPolySnd (a.Q₁ i r)) (b.R₂ r j) v.ofLp.2 j
          (s := 0) (by norm_num)).congr (ae_of_all _ fun _ => by simp)
      have H1 := integrable_sum Finset.univ _ unitMeasure fun j _ => hi1 j
      have H2 := integrable_sum Finset.univ _ unitMeasure fun j _ => hi2 j
      have H3 := integrable_sum Finset.univ _ unitMeasure fun j _ => hi3 j
      have H4 := integrable_sum Finset.univ _ unitMeasure fun j _ => hi4 j
      have H12 : Integrable (fun ξ =>
          (∑ j : Fin m, (a.Q₁ i r * b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j) +
          (∑ j : Fin n, (a.Q₁ i r).eval ξ *
            ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)))
          unitMeasure :=
        H1.add H2
      have H123 : Integrable (fun ξ =>
          (∑ j : Fin m, (a.Q₁ i r * b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j) +
          (∑ j : Fin n, (a.Q₁ i r).eval ξ *
            ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)) +
          (∑ j : Fin n, (a.Q₁ i r).eval ξ *
            ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 (b.R₁ r j) ξ θ *
              (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j))
          unitMeasure :=
        H12.add H3
      rw [integral_add H123 H4, integral_add H12 H3, integral_add H1 H2,
        integral_unit_sum _ _ fun j _ => hi1 j,
        integral_unit_sum _ _ fun j _ => hi2 j,
        integral_unit_sum _ _ fun j _ => hi3 j,
        integral_unit_sum _ _ fun j _ => hi4 j]
      have h1' : (∑ j : Fin m, ∫ ξ, (a.Q₁ i r * b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j ∂unitMeasure) =
          ∑ j : Fin m, polyIntegralNeg1To0 (a.Q₁ i r * b.Q₂ r j) * v.ofLp.1.ofLp j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_const, integral_unitMeasure_poly_eq]
      have h2' : (∑ j : Fin n, ∫ ξ, (a.Q₁ i r).eval ξ * ((b.R₀ r j).eval ξ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j) ∂unitMeasure) =
          ∑ j : Fin n, ∫ θ, ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure :=
        Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun _ => by ring)
      have h3' : (∑ j : Fin n, ∫ ξ, (a.Q₁ i r).eval ξ * (∫ θ in Set.Ioc (-1 : ℝ) ξ,
          evalPoly2 (b.R₁ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) ∂unitMeasure) =
          ∑ j : Fin n, ∫ θ, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
            (Polynomial.C Polynomial.X) 0) 0 θ *
              (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [comp_fubini_Q1_R1 (a.Q₁ i r) (b.R₁ r j) v.ofLp.2 j]
        refine integral_congr_ae (ae_of_all _ fun θ => ?_)
        dsimp only
        rw [evalPoly2_volterraKernelProd]
        simp_rw [evalPoly2_liftPolySnd]
        simp [evalPoly2_eq]
      have h4' : (∑ j : Fin n, ∫ ξ, (a.Q₁ i r).eval ξ * (∫ θ in Set.Ioc ξ 0,
          evalPoly2 (b.R₂ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) ∂unitMeasure) =
          ∑ j : Fin n, ∫ θ, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
            (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ *
              (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [comp_fubini_Q1_R2 (a.Q₁ i r) (b.R₂ r j) v.ofLp.2 j]
        refine integral_congr_ae (ae_of_all _ fun θ => ?_)
        dsimp only
        rw [evalPoly2_volterraKernelProd]
        simp_rw [evalPoly2_liftPolySnd]
        simp [evalPoly2_eq]
      rw [h1', h2', h3', h4', add_assoc (∑ j : Fin m, _), ← Finset.sum_add_distrib,
        add_assoc (∑ j : Fin m, _), ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj2 : Integrable (fun θ => ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure :=
        (integrable_unit_poly1_coord (a.Q₁ i r * b.R₀ r j) v.ofLp.2 j).congr
          (ae_of_all _ fun _ => by simp only [Polynomial.eval_mul])
      have hj3 := integrable_unit_poly2_coord
        (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j) (Polynomial.C Polynomial.X) 0)
        v.ofLp.2 j 0 (by norm_num)
      have hj4 := integrable_unit_poly2_coord
        (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
          (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X))
        v.ofLp.2 j 0 (by norm_num)
      have h23 : Integrable (fun θ =>
          (a.Q₁ i r).eval θ * (b.R₀ r j).eval θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j +
          evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
            (Polynomial.C Polynomial.X) 0) 0 θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := hj2.add hj3
      symm
      calc ∫ θ, ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ +
              evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
                (Polynomial.C Polynomial.X) 0) 0 θ +
              evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
                (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ) *
              (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure
          = ∫ θ, ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j +
              evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
                (Polynomial.C Polynomial.X) 0) 0 θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
              evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
                (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure :=
            integral_congr_ae (ae_of_all _ fun _ => by ring)
        _ = (∫ θ, (a.Q₁ i r).eval θ * (b.R₀ r j).eval θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j +
              evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
                (Polynomial.C Polynomial.X) 0) 0 θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) +
              ∫ θ, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
                (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure :=
            integral_add h23 hj4
        _ = _ := by rw [integral_add hj2 hj3]
    simp_rw [hQ1_outer]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hP_int : ∀ (r : Fin k) (j : Fin n),
        a.P i r * (∫ θ, (b.Q₁ r j).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j
          ∂unitMeasure) =
        ∫ θ, (a.P i r * (b.Q₁ r j).eval θ) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure := by
      intro r j
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun _ => by ring)
    have hP_sum_int : (∑ r : Fin k, ∑ j : Fin n,
        a.P i r * ∫ θ, (b.Q₁ r j).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j
          ∂unitMeasure) =
        ∑ r : Fin k, ∑ j : Fin n, ∫ θ, (a.P i r * (b.Q₁ r j).eval θ) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => hP_int r j
    rw [hP_sum_int]
    have hsum_int : ∀ (S : Finset (Fin l)) (g : Fin l → Fin n → ℝ → ℝ),
        (∀ r j, Integrable (g r j) unitMeasure) →
        (∑ r ∈ S, ∑ j : Fin n, ∫ θ, g r j θ ∂unitMeasure) =
        ∑ j : Fin n, ∫ θ, (∑ r ∈ S, g r j θ) ∂unitMeasure := by
      intro S g hg
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (integral_unit_sum S _ fun r _ => hg r j).symm
    have hsum_int_k : ∀ (S : Finset (Fin k)) (g : Fin k → Fin n → ℝ → ℝ),
        (∀ r j, Integrable (g r j) unitMeasure) →
        (∑ r ∈ S, ∑ j : Fin n, ∫ θ, g r j θ ∂unitMeasure) =
        ∑ j : Fin n, ∫ θ, (∑ r ∈ S, g r j θ) ∂unitMeasure := by
      intro S g hg
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (integral_unit_sum S _ fun r _ => hg r j).symm
    have hP_sum : (∑ r : Fin k, ∑ j : Fin n,
        ∫ θ, (a.P i r * (b.Q₁ r j).eval θ) * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j
          ∂unitMeasure) =
        ∑ j : Fin n, ∫ θ, (∑ r : Fin k, a.P i r * (b.Q₁ r j).eval θ) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure := by
      rw [hsum_int_k _ _ fun r j => (integrable_unit_poly1_coord (b.Q₁ r j) v.ofLp.2 j).const_mul _
        |>.congr (ae_of_all _ fun _ => by ring)]
      exact Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun _ => by
        simp only [Finset.sum_mul])
    have hR_sum : (∑ r : Fin l, ∑ j : Fin n, ∫ θ,
        ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ +
         evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
           (Polynomial.C Polynomial.X) 0) 0 θ +
         evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
           (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) =
        ∑ j : Fin n, ∫ θ,
          ((∑ r : Fin l, (a.Q₁ i r).eval θ * (b.R₀ r j).eval θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
             (Polynomial.C Polynomial.X) 0) 0 θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
             (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ)) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure := by
      have hR_int : ∀ (r : Fin l) (j : Fin n), Integrable (fun θ =>
          ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ +
           evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
             (Polynomial.C Polynomial.X) 0) 0 θ +
           evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
             (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := by
        intro r j
        have hj2 : Integrable (fun θ => ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure :=
          (integrable_unit_poly1_coord (a.Q₁ i r * b.R₀ r j) v.ofLp.2 j).congr
            (ae_of_all _ fun _ => by simp only [Polynomial.eval_mul])
        have hj3 := integrable_unit_poly2_coord
          (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j) (Polynomial.C Polynomial.X) 0)
          v.ofLp.2 j 0 (by norm_num)
        have hj4 := integrable_unit_poly2_coord
          (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
            (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X))
          v.ofLp.2 j 0 (by norm_num)
        exact ((hj2.add hj3).add hj4).congr (ae_of_all _ fun _ => by
          simp only [Pi.add_apply]; ring)
      rw [hsum_int _ _ hR_int]
      refine Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun _ => ?_)
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hP_sum, hR_sum]
    have hmat_part : (∑ j : Fin m, ((∑ r : Fin k, a.P i r * b.P r j) +
        ∑ r : Fin l, polyIntegralNeg1To0 (a.Q₁ i r * b.Q₂ r j)) * v.ofLp.1.ofLp j) =
        (∑ r : Fin k, ∑ j : Fin m, a.P i r * (b.P r j * v.ofLp.1.ofLp j)) +
        ∑ r : Fin l, ∑ j : Fin m, polyIntegralNeg1To0 (a.Q₁ i r * b.Q₂ r j) * v.ofLp.1.ofLp j := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]
    have hint_part : (∑ j : Fin n, ∫ θ,
        ((∑ r : Fin k, a.P i r * (b.Q₁ r j).eval θ) +
         (∑ r : Fin l, (a.Q₁ i r).eval θ * (b.R₀ r j).eval θ) +
         (∑ r : Fin l, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
           (Polynomial.C Polynomial.X) 0) 0 θ) +
         (∑ r : Fin l, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
           (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ)) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) =
        (∑ j : Fin n, ∫ θ, (∑ r : Fin k, a.P i r * (b.Q₁ r j).eval θ) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) +
        (∑ j : Fin n, ∫ θ,
          ((∑ r : Fin l, (a.Q₁ i r).eval θ * (b.R₀ r j).eval θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
             (Polynomial.C Polynomial.X) 0) 0 θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
             (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ)) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjP_coord : ∀ r : Fin k, Integrable (fun θ =>
          (a.P i r * (b.Q₁ r j).eval θ) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := fun r =>
        ((integrable_unit_poly1_coord (b.Q₁ r j) v.ofLp.2 j).const_mul (a.P i r)).congr
          (ae_of_all _ fun _ => by ring)
      have hjP := integrable_sum Finset.univ _ unitMeasure fun r _ => hjP_coord r
      have hjR_coord : ∀ r : Fin l, Integrable (fun θ =>
          ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ +
           evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
             (Polynomial.C Polynomial.X) 0) 0 θ +
           evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
             (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := by
        intro r
        have hj2 : Integrable (fun θ => ((a.Q₁ i r).eval θ * (b.R₀ r j).eval θ) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure :=
          (integrable_unit_poly1_coord (a.Q₁ i r * b.R₀ r j) v.ofLp.2 j).congr
            (ae_of_all _ fun _ => by simp only [Polynomial.eval_mul])
        have hj3 := integrable_unit_poly2_coord
          (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j) (Polynomial.C Polynomial.X) 0)
          v.ofLp.2 j 0 (by norm_num)
        have hj4 := integrable_unit_poly2_coord
          (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
            (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X))
          v.ofLp.2 j 0 (by norm_num)
        exact ((hj2.add hj3).add hj4).congr (ae_of_all _ fun _ => by
          simp only [Pi.add_apply]; ring)
      have hjR := integrable_sum Finset.univ _ unitMeasure fun r _ => hjR_coord r
      have hjP_s : Integrable (fun θ => (∑ r : Fin k, a.P i r * (b.Q₁ r j).eval θ) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure :=
        hjP.congr (ae_of_all _ fun _ => by simp only [Finset.sum_mul])
      have hjR_s : Integrable (fun θ =>
          ((∑ r : Fin l, (a.Q₁ i r).eval θ * (b.R₀ r j).eval θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₁ r j)
             (Polynomial.C Polynomial.X) 0) 0 θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (liftPolySnd (a.Q₁ i r)) (b.R₂ r j)
             (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) 0 θ)) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure :=
        hjR.congr (ae_of_all _ fun _ => by
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul])
      rw [← integral_add hjP_s hjR_s]
      refine integral_congr_ae (ae_of_all _ fun _ => by ring)
    rw [hmat_part, hint_part]
    ring
  · rw [Lp.ext_iff]
    filter_upwards [toCLM_apply_snd_ae (a.compParams b) v,
      toCLM_apply_snd_ae a (b.toCLM v),
      toCLM_apply_snd_ae b v,
      ae_restrict_mem measurableSet_Icc] with s hs_comp hs_a hs_b hsIcc
    simp only [ContinuousLinearMap.comp_apply] at hs_comp ⊢
    rw [hs_comp, hs_a]
    ext i
    conv_lhs =>
      simp only [compParams_Q₂, compParams_R₀, compParams_R₁, compParams_R₂,
        Polynomial.eval_add, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        evalPoly2_add, evalPoly2_finset_sum]
    conv_rhs => simp only [toCLM_apply_fst]
    rw [hs_b]
    simp only [mul_add, Finset.mul_sum]
    have hR1_outer : ∀ r : Fin l,
        (∫ ξ in Set.Ioc (-1 : ℝ) s, evalPoly2 (a.R₁ i r) s ξ *
          ((b.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin l)) ξ r) = _ := fun r =>
      bot_outer_R1_expand (a.R₁ i r) b r v hsIcc
    have hR2_outer : ∀ r : Fin l,
        (∫ ξ in Set.Ioc s 0, evalPoly2 (a.R₂ i r) s ξ *
          ((b.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin l)) ξ r) = _ := fun r =>
      bot_outer_R2_expand (a.R₂ i r) b r v hsIcc
    simp_rw [hR1_outer, hR2_outer]
    have hIocL : Set.Ioc (-1 : ℝ) s ⊆ Set.Icc (-1 : ℝ) 0 :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hsIcc.2)
    have hIocR : Set.Ioc s 0 ⊆ Set.Icc (-1 : ℝ) 0 :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hsIcc.1)
    have hQ2Q1 : ∀ (r : Fin k) (j : Fin n),
        (a.Q₂ i r).eval s * (∫ θ, (b.Q₁ r j).eval θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) =
        (∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∫ θ in Set.Ioc s 0,
          evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
      intro r j
      have hsplit_fn : ∀ (g : ℝ → ℝ), Integrable g unitMeasure →
          (∫ θ, g θ ∂unitMeasure) =
            (∫ θ in Set.Ioc (-1 : ℝ) s, g θ) + ∫ θ in Set.Ioc s 0, g θ := by
        intro g hg
        have hg' : IntegrableOn g (Set.Icc (-1 : ℝ) 0) := hg
        have hgL : IntegrableOn g (Set.Ioc (-1 : ℝ) s) := hg'.mono_set hIocL
        have hgR : IntegrableOn g (Set.Ioc s 0) := hg'.mono_set hIocR
        change (∫ θ in Set.Icc (-1 : ℝ) 0, g θ) = _
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← Set.Ioc_union_Ioc_eq_Ioc hsIcc.1 hsIcc.2,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hgL hgR]
      have hsplit := hsplit_fn _ (integrable_unit_poly1_coord (b.Q₁ r j) v.ofLp.2 j)
      rw [hsplit, mul_add, ← integral_const_mul, ← integral_const_mul]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        simp [evalPoly2_mul]; ring
      · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        simp [evalPoly2_mul]; ring
    simp_rw [hQ2Q1]
    have hR0R1 : ∀ (r : Fin l) (j : Fin n),
        (a.R₀ i r).eval s * (∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (b.R₁ r j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
        ∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₁ r j) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j := by
      intro r j
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      simp [evalPoly2_mul]; ring
    have hR0R2 : ∀ (r : Fin l) (j : Fin n),
        (a.R₀ i r).eval s * (∫ θ in Set.Ioc s 0,
          evalPoly2 (b.R₂ r j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
        ∫ θ in Set.Ioc s 0,
          evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₂ r j) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j := by
      intro r j
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      simp [evalPoly2_mul]; ring
    simp_rw [hR0R1, hR0R2]
    have hL_sum : ∀ (j : Fin n),
        (∫ θ in Set.Ioc (-1 : ℝ) s,
          ((∑ r : Fin k, evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ) +
           (∑ r : Fin l, evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₁ r j) s θ) +
           (∑ r : Fin l, evalPoly2 (a.R₁ i r * liftPolySnd (b.R₀ r j)) s θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₁ r j)
             (Polynomial.C Polynomial.X) Polynomial.X) s θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₂ r j)
             (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) s θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₁ r j)
             Polynomial.X 0) s θ)) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
        (∑ r : Fin k, ∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₁ r j) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (a.R₁ i r * liftPolySnd (b.R₀ r j)) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₁ r j)
            (Polynomial.C Polynomial.X) Polynomial.X) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₂ r j)
            (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc (-1 : ℝ) s,
          evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₁ r j) Polynomial.X 0) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
      intro j
      simp_rw [← evalPoly2_finset_sum]
      rw [setIntegral_sum6_mul_coord _ _ _ _ _ _ v.ofLp.2 j hIocL measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j))
          v.ofLp.2 j hIocL measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => liftPolyFst (a.R₀ i r) * b.R₁ r j)
          v.ofLp.2 j hIocL measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => a.R₁ i r * liftPolySnd (b.R₀ r j))
          v.ofLp.2 j hIocL measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => volterraKernelProd (a.R₁ i r) (b.R₁ r j)
            (Polynomial.C Polynomial.X) Polynomial.X)
          v.ofLp.2 j hIocL measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => volterraKernelProd (a.R₁ i r) (b.R₂ r j)
            (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X))
          v.ofLp.2 j hIocL measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => volterraKernelProd (a.R₂ i r) (b.R₁ r j) Polynomial.X 0)
          v.ofLp.2 j hIocL measurableSet_Ioc hsIcc]
    have hR_sum' : ∀ (j : Fin n),
        (∫ θ in Set.Ioc s 0,
          ((∑ r : Fin k, evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ) +
           (∑ r : Fin l, evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₂ r j) s θ) +
           (∑ r : Fin l, evalPoly2 (a.R₂ i r * liftPolySnd (b.R₀ r j)) s θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₂ r j)
             (Polynomial.C (Polynomial.C (-1))) Polynomial.X) s θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₁ r j)
             (Polynomial.C Polynomial.X) 0) s θ) +
           (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₂ r j)
             Polynomial.X (Polynomial.C Polynomial.X)) s θ)) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
        (∑ r : Fin k, ∫ θ in Set.Ioc s 0,
          evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc s 0,
          evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₂ r j) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc s 0,
          evalPoly2 (a.R₂ i r * liftPolySnd (b.R₀ r j)) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc s 0,
          evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₂ r j)
            (Polynomial.C (Polynomial.C (-1))) Polynomial.X) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc s 0,
          evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₁ r j)
            (Polynomial.C Polynomial.X) 0) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∑ r : Fin l, ∫ θ in Set.Ioc s 0,
          evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₂ r j)
            Polynomial.X (Polynomial.C Polynomial.X)) s θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
      intro j
      simp_rw [← evalPoly2_finset_sum]
      rw [setIntegral_sum6_mul_coord _ _ _ _ _ _ v.ofLp.2 j hIocR measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j))
          v.ofLp.2 j hIocR measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => liftPolyFst (a.R₀ i r) * b.R₂ r j)
          v.ofLp.2 j hIocR measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => a.R₂ i r * liftPolySnd (b.R₀ r j))
          v.ofLp.2 j hIocR measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => volterraKernelProd (a.R₁ i r) (b.R₂ r j)
            (Polynomial.C (Polynomial.C (-1))) Polynomial.X)
          v.ofLp.2 j hIocR measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => volterraKernelProd (a.R₂ i r) (b.R₁ r j)
            (Polynomial.C Polynomial.X) 0)
          v.ofLp.2 j hIocR measurableSet_Ioc hsIcc,
        setIntegral_sum_evalPoly2
          (fun r => volterraKernelProd (a.R₂ i r) (b.R₂ r j)
            Polynomial.X (Polynomial.C Polynomial.X))
          v.ofLp.2 j hIocR measurableSet_Ioc hsIcc]
    have hL_sum_lhs : (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        ((∑ r : Fin k, evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ) +
         (∑ r : Fin l, evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₁ r j) s θ) +
         (∑ r : Fin l, evalPoly2 (a.R₁ i r * liftPolySnd (b.R₀ r j)) s θ) +
         (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₁ r j)
           (Polynomial.C Polynomial.X) Polynomial.X) s θ) +
         (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₂ r j)
           (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) s θ) +
         (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₁ r j)
           Polynomial.X 0) s θ)) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) = _ :=
      Finset.sum_congr rfl fun j _ => hL_sum j
    have hR_sum_lhs : (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        ((∑ r : Fin k, evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ) +
         (∑ r : Fin l, evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₂ r j) s θ) +
         (∑ r : Fin l, evalPoly2 (a.R₂ i r * liftPolySnd (b.R₀ r j)) s θ) +
         (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₂ r j)
           (Polynomial.C (Polynomial.C (-1))) Polynomial.X) s θ) +
         (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₁ r j)
           (Polynomial.C Polynomial.X) 0) s θ) +
         (∑ r : Fin l, evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₂ r j)
           Polynomial.X (Polynomial.C Polynomial.X)) s θ)) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) = _ :=
      Finset.sum_congr rfl fun j _ => hR_sum' j
    rw [hL_sum_lhs, hR_sum_lhs]
    simp only [Finset.sum_add_distrib]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    have hsw1 : ∀ {α : Type} [Fintype α] (f : α → Fin m → ℝ),
        (∑ j : Fin m, ∑ r : α, f r j) = ∑ r : α, ∑ j : Fin m, f r j := fun _ => Finset.sum_comm
    have hsw2 : ∀ {α : Type} [Fintype α] (f : α → Fin n → ℝ),
        (∑ j : Fin n, ∑ r : α, f r j) = ∑ r : α, ∑ j : Fin n, f r j := fun _ => Finset.sum_comm
    rw [hsw1 (fun r j => (a.Q₂ i r).eval s * (b.P r j * v.ofLp.1.ofLp j)),
      hsw1 (fun r j => (a.R₀ i r).eval s * ((b.Q₂ r j).eval s * v.ofLp.1.ofLp j)),
      hsw1 (fun r j => (poly2EvalSnd (volterraKernelProd (a.R₁ i r)
        (swapPoly2 (liftPolySnd (b.Q₂ r j))) (Polynomial.C (Polynomial.C (-1))) Polynomial.X)
        0).eval s * v.ofLp.1.ofLp j),
      hsw1 (fun r j => (poly2EvalSnd (volterraKernelProd (a.R₂ i r)
        (swapPoly2 (liftPolySnd (b.Q₂ r j))) Polynomial.X 0) 0).eval s * v.ofLp.1.ofLp j),
      hsw2 (fun r j => (a.R₀ i r).eval s *
        ((b.R₀ r j).eval s * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j)),
      hsw2 (fun r j => ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₁ r j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (a.R₁ i r * liftPolySnd (b.R₀ r j)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₁ r j)
          (Polynomial.C Polynomial.X) Polynomial.X) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₂ r j)
          (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₁ r j) Polynomial.X 0) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc s 0,
        evalPoly2 (liftPolyFst (a.Q₂ i r) * liftPolySnd (b.Q₁ r j)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc s 0,
        evalPoly2 (liftPolyFst (a.R₀ i r) * b.R₂ r j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc s 0,
        evalPoly2 (a.R₂ i r * liftPolySnd (b.R₀ r j)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc s 0,
        evalPoly2 (volterraKernelProd (a.R₁ i r) (b.R₂ r j)
          (Polynomial.C (Polynomial.C (-1))) Polynomial.X) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc s 0,
        evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₁ r j)
          (Polynomial.C Polynomial.X) 0) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j),
      hsw2 (fun r j => ∫ θ in Set.Ioc s 0,
        evalPoly2 (volterraKernelProd (a.R₂ i r) (b.R₂ r j)
          Polynomial.X (Polynomial.C Polynomial.X)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)]
    ring

end FourPIParams

/-- The class of 4-PI operators is closed under operator composition (Section 4.1). -/
theorem IsFourPI.comp {p q k l m n : ℕ}
    {S : RL2 k l →L[ℝ] RL2 p q} {T : RL2 m n →L[ℝ] RL2 k l}
    (hS : IsFourPI S) (hT : IsFourPI T) : IsFourPI (S.comp T) := by
  rcases hS with ⟨a, rfl⟩
  rcases hT with ⟨b, rfl⟩
  exact ⟨a.compParams b, a.compParams_toCLM b⟩

/-! ### Closed-Loop PIE Operator Identity (Equation 7) -/

/-- Closed-loop PIE operator identity (Equation 7):
$\mathcal{A} + \mathcal{B} L \mathcal{C}$ coincides with the PIE system operator
$\mathcal{A}_{\mathrm{cl}}$ associated with the closed-loop matrices
$(A + B L C, A_i + B L C_i)$. -/
theorem pie_closed_loop_op_eq {K m n_u n_y : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (L : Matrix (Fin n_u) (Fin n_y) ℝ)
    (τ : Fin K → ℝ) :
    pieA A Aᵢ τ +
      (pieB K B).comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp (pieC C Cᵢ)) =
      pieA (A + B * L * C) (fun i => Aᵢ i + B * L * Cᵢ i) τ := by
  ext v
  refine rl2_ext ?_ ?_
  · ext i
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      WithLp.ofLp_add, Prod.fst_add, Pi.add_apply, pieA_def, pieB_def, pieC_def,
      FourPIParams.toCLM_apply_fst, rl2ZeroEquiv_apply, rl2ZeroEquiv_symm_apply, mkRL2_fst,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearMap.coe_toContinuousLinearMap', toEuclideanLin_ofLp_apply,
      pieAParams_def, pieBParams_def, pieCParams_def,
      Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Polynomial.eval_C,
      Pi.zero_apply, Polynomial.eval_zero, zero_mul,
      MeasureTheory.integral_zero, Finset.sum_const_zero, add_zero]
    simp only [add_mul, Finset.sum_add_distrib]
    have hBLC : (∑ j : Fin m, (∑ r : Fin n_y, (∑ u : Fin n_u, B i u * L u r) * C r j) *
        v.ofLp.1.ofLp j) =
        ∑ u : Fin n_u, B i u * ∑ r : Fin n_y, L u r *
          ∑ j : Fin m, C r j * v.ofLp.1.ofLp j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm) ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have hBLCi_vec : (∑ j : Fin m, (∑ k : Fin K, ∑ r : Fin n_y,
        (∑ u : Fin n_u, B i u * L u r) * Cᵢ k r j) * v.ofLp.1.ofLp j) =
        ∑ u : Fin n_u, B i u * ∑ r : Fin n_y, L u r *
          ∑ j : Fin m, (∑ k : Fin K, Cᵢ k r j) * v.ofLp.1.ofLp j := by
      have hswap : ∀ j : Fin m, (∑ k : Fin K, ∑ r : Fin n_y,
          (∑ u : Fin n_u, B i u * L u r) * Cᵢ k r j) =
          ∑ r : Fin n_y, (∑ u : Fin n_u, B i u * L u r) * ∑ k : Fin K, Cᵢ k r j := by
        intro j; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hswap, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm) ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hi_coord : ∀ (c : ℝ) (idx : Fin (m * K)), Integrable (fun θ =>
        c * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx) unitMeasure := by
      intro c idx
      exact (integrable_unit_poly1_coord (Polynomial.C c) v.ofLp.2 idx).congr
        (ae_of_all _ fun _ => by simp)
    have hBLCi_int : (∑ idx : Fin (m * K), ∫ θ,
        (-(∑ r : Fin n_y, (∑ u : Fin n_u, B i u * L u r) *
          Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1)) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) =
        ∑ u : Fin n_u, B i u * ∑ r : Fin n_y, L u r *
          ∑ idx : Fin (m * K), ∫ θ,
            (-Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1) *
              (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure := by
      have hterm : ∀ idx : Fin (m * K),
          (∫ θ, (-(∑ r : Fin n_y, (∑ u : Fin n_u, B i u * L u r) *
            Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1)) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) =
          ∑ r : Fin n_y, ∑ u : Fin n_u, B i u * (L u r * ∫ θ,
            (-Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) := by
        intro idx
        have heq : (fun θ => (-(∑ r : Fin n_y, (∑ u : Fin n_u, B i u * L u r) *
            Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1)) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx) =
            fun θ => ∑ r : Fin n_y, ∑ u : Fin n_u, (B i u * L u r) *
              ((-Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1) *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx) := by
          ext θ
          simp only [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hi_term : ∀ r u, Integrable (fun θ => (B i u * L u r) *
            ((-Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1) *
              (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx)) unitMeasure := by
          intro r u
          let c := (B i u * L u r) *
            (-Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1)
          exact (hi_coord c idx).congr (ae_of_all _ fun _ => by dsimp only [c]; ring)
        rw [heq, integral_unit_sum Finset.univ _ fun r _ =>
          integrable_sum Finset.univ _ unitMeasure fun u _ => hi_term r u]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_unit_sum Finset.univ _ fun u _ => hi_term r u]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ => by ring)
      simp_rw [hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm) ?_
      rw [Finset.sum_comm]
    have hR_int : (∑ idx : Fin (m * K), ∫ θ,
        -(Aᵢ (finProdFinEquiv.symm idx).2 i (finProdFinEquiv.symm idx).1 +
          ∑ r : Fin n_y, (∑ u : Fin n_u, B i u * L u r) *
            Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) =
        (∑ idx : Fin (m * K), ∫ θ,
          (-Aᵢ (finProdFinEquiv.symm idx).2 i (finProdFinEquiv.symm idx).1) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) +
        (∑ idx : Fin (m * K), ∫ θ,
          (-(∑ r : Fin n_y, (∑ u : Fin n_u, B i u * L u r) *
            Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1)) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx ∂unitMeasure) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← integral_add
        (hi_coord (-Aᵢ (finProdFinEquiv.symm idx).2 i (finProdFinEquiv.symm idx).1) idx)
        (hi_coord (-(∑ r : Fin n_y, (∑ u : Fin n_u, B i u * L u r) *
          Cᵢ (finProdFinEquiv.symm idx).2 r (finProdFinEquiv.symm idx).1)) idx)]
      refine integral_congr_ae (ae_of_all _ fun _ => by ring)
    rw [hR_int, hBLC, hBLCi_vec, hBLCi_int]
    conv_lhs => simp only [mul_add, Finset.sum_add_distrib]
    ring
  · rw [Lp.ext_iff]
    have hsum : ((pieA A Aᵢ τ +
        (pieB K B).comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp
          (pieC C Cᵢ))) v).ofLp.2 =
        (pieA A Aᵢ τ v).ofLp.2 +
        ((pieB K B).comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp
          (pieC C Cᵢ)) v).ofLp.2 := rfl
    rw [hsum]
    filter_upwards [Lp.coeFn_add (pieA A Aᵢ τ v).ofLp.2
        ((pieB K B).comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp
          (pieC C Cᵢ)) v).ofLp.2,
      FourPIParams.toCLM_apply_snd_ae (pieAParams A Aᵢ τ) v,
      FourPIParams.toCLM_apply_snd_ae (pieBParams K B) _,
      FourPIParams.toCLM_apply_snd_ae
        (pieAParams (A + B * L * C) (fun i => Aᵢ i + B * L * Cᵢ i) τ) v] with
      s hs_add hs_a hs_b hs_cl
    simp only [pieA_def, pieB_def, ContinuousLinearMap.comp_apply] at hs_add ⊢
    rw [hs_add, Pi.add_apply, hs_a, hs_b, hs_cl]
    ext i
    simp [pieAParams_def, pieBParams_def]

end

end Papers.arxiv_2605_16631
