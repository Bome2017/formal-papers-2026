module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Vybiral, "An explicit counterexample to
   the Hinrichs--Vybiral conjecture", arXiv:2609.21733, https://arxiv.org/abs/2609.21733.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21733.Defs
public import Papers.arxiv_2609_21733.MultiaffineCube
public import Papers.arxiv_2609_21733.SquaredBound

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Explicit Seven-Dimensional Counterexample to the Hinrichs--Vybíral Conjecture

Complete proof of Theorem 1 and its Section 3 corollaries from Jan
Vybíral's paper (`arXiv:2609.21733`).

## Main declarations

- `Papers.arxiv_2609_21733.prod_cos_eq_fourier_sum`: Fourier expansion (`\eqref{eq:fourier}`)
  of products of cosines $\prod_{j \in S} \cos x_j$.
- `Papers.arxiv_2609_21733.counterexampleFun_isRealPositiveDefinite`,
  `counterexampleFun_continuous`, `counterexampleFun_nonneg`, `counterexampleFun_bounded`, and
  `counterexampleFun_zero`: verification of all hypotheses of Conjecture 2 for $f$
  (`\eqref{eq:P}`).
- `Papers.arxiv_2609_21733.counterexample_violation_eq` and `counterexample_loewner_violation`:
  exact quadratic-form gap $-1/10$ (`\eqref{eq:violation}`) and failure of
  $K_f(X) \succeq \frac{1}{8} J_8$.
- `Papers.arxiv_2609_21733.main_counterexample_theorem` and `not_hinrichsVybiralConjecture`:
  Theorem 1 and explicit refutation of Conjecture 2 of Hinrichs and Vybíral.
- `Papers.arxiv_2609_21733.perturbedCounterexampleFun` and `perturbedCounterexampleFun_violation`:
  strict pointwise positivity perturbation $f_\delta = (1 - \delta) f + \delta$
  (`\eqref{eq:perturbation}`).
- `Papers.arxiv_2609_21733.counterexampleFun_ne_normSq` and
  `counterexampleFun_ne_convex_comb_normSq`: non-representability of $f$ as $|g|^2$ or as a
  convex combination of normalized squared positive definite functions.

## Source correspondence

- `HV_Conjecure.tex`, Section 2 and Section 3.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2609_21733

open Complex Real Matrix
open scoped BigOperators

section FourierAndPositiveDefiniteness

/-- Fourier expansion (`\eqref{eq:fourier}`) of a product of cosines over
$S \subseteq \{1,\dots,d\}$:
$$\prod_{j \in S} \cos x_j = 2^{-|S|} \sum_{\sigma \in \{-1, 1\}^S}
  \exp\!\left(i \sum_{j \in S} \sigma_j x_j\right).$$ -/
theorem prod_cos_eq_fourier_sum {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ℝ) :
    ((∏ j ∈ S, Real.cos (x j) : ℝ) : ℂ) =
      (((2 : ℝ) ^ S.card : ℂ))⁻¹ *
        ∑ σ : S → Bool,
          Complex.exp (Complex.I * ∑ j : S, (if σ j then (1 : ℂ) else -1) * (x j.1 : ℂ)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Complex.ofReal_mul, ih, Finset.card_insert_of_notMem ha]
    have hcos_a :
        ((Real.cos (x a) : ℝ) : ℂ) =
          (2 : ℂ)⁻¹ *
            (Complex.exp (Complex.I * (x a : ℂ)) +
              Complex.exp (Complex.I * ((-1 : ℂ) * (x a : ℂ)))) := by
      rw [Complex.ofReal_cos, Complex.cos, mul_comm (x a : ℂ) Complex.I]
      have hneg : -(x a : ℂ) * Complex.I = Complex.I * ((-1 : ℂ) * (x a : ℂ)) := by ring
      rw [hneg]
      ring
    let optEquiv : Option S ≃ ↥(insert a S) :=
      { toFun := fun o => match o with
          | none => ⟨a, Finset.mem_insert_self a S⟩
          | some j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩
        invFun := fun j =>
          if hja : j.1 = a then none
          else some ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hja⟩
        left_inv := by
          rintro (_ | j)
          · simp
          · have hja : j.1 ≠ a := fun h => ha (h ▸ j.2)
            simp [hja]
        right_inv := by
          intro j
          by_cases hja : j.1 = a
          · exact Subtype.ext (by simp [hja])
          · simp [hja] }
    let e : (Bool × (S → Bool)) ≃ (↥(insert a S) → Bool) :=
      { toFun := fun p j => match optEquiv.symm j with
          | none => p.1
          | some u => p.2 u
        invFun := fun σ =>
          (σ ⟨a, Finset.mem_insert_self a S⟩, fun j => σ ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        left_inv := by
          rintro ⟨b, τ⟩
          ext
          · simp [optEquiv]
          · rename_i j
            have hja : j.1 ≠ a := fun h => ha (h ▸ j.2)
            simp [optEquiv, hja]
        right_inv := by
          intro σ
          ext j
          by_cases hja : j.1 = a
          · have hj : j = ⟨a, Finset.mem_insert_self a S⟩ := Subtype.ext hja
            rw [hj]
            simp [optEquiv]
          · simp [optEquiv, hja] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsplit :
        (∑ b : Bool, ∑ τ : S → Bool,
            Complex.exp (Complex.I * ∑ j : ↥(insert a S),
              (if e (b, τ) j then (1 : ℂ) else -1) * (x j.1 : ℂ))) =
          (Complex.exp (Complex.I * (x a : ℂ)) +
              Complex.exp (Complex.I * ((-1 : ℂ) * (x a : ℂ)))) *
            ∑ τ : S → Bool,
              Complex.exp (Complex.I * ∑ j : S, (if τ j then (1 : ℂ) else -1) * (x j.1 : ℂ)) := by
      rw [Fintype.sum_bool]
      have hbranch : ∀ b : Bool,
          (∑ τ : S → Bool,
              Complex.exp (Complex.I * ∑ j : ↥(insert a S),
                (if e (b, τ) j then (1 : ℂ) else -1) * (x j.1 : ℂ))) =
            Complex.exp (Complex.I * ((if b then (1 : ℂ) else -1) * (x a : ℂ))) *
              ∑ τ : S → Bool,
                Complex.exp (Complex.I * ∑ j : S, (if τ j then (1 : ℂ) else -1) * (x j.1 : ℂ)) := by
        intro b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hsum_ins :
            (∑ j : ↥(insert a S), (if e (b, τ) j then (1 : ℂ) else -1) * (x j.1 : ℂ)) =
              (if b then (1 : ℂ) else -1) * (x a : ℂ) +
                ∑ j : S, (if τ j then (1 : ℂ) else -1) * (x j.1 : ℂ) := by
          rw [← Equiv.sum_comp optEquiv, Fintype.sum_option]
          simp only [optEquiv, e, Equiv.coe_fn_mk]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset S)) => ?_
            have hja : j.1 ≠ a := fun h => ha (h ▸ j.2)
            simp [hja]
        rw [hsum_ins, mul_add, Complex.exp_add]
      rw [hbranch true, hbranch false]
      simp only [↓reduceIte, Bool.false_eq_true, one_mul]
      ring
    have hpow :
        (((2 : ℝ) ^ (S.card + 1) : ℂ))⁻¹ = (2 : ℂ)⁻¹ * (((2 : ℝ) ^ S.card : ℂ))⁻¹ := by
      rw [pow_succ, mul_inv, mul_comm]
      simp
    rw [hsplit, hcos_a, hpow]
    ring

/-- Every cosine monomial $x \mapsto \prod_{j \in S} \cos x_j$ is real positive definite on
$\mathbb{R}^d$. -/
theorem isRealPositiveDefinite_prod_cos {d : ℕ} (S : Finset (Fin d)) :
    IsRealPositiveDefinite (fun x : Fin d → ℝ => ∏ j ∈ S, Real.cos (x j)) := by
  rw [isRealPositiveDefinite_def]
  have heq :
      (fun x : Fin d → ℝ => ((∏ j ∈ S, Real.cos (x j) : ℝ) : ℂ)) =
        fun x =>
          (((2 : ℝ) ^ S.card : ℂ))⁻¹ *
            ∑ σ : S → Bool,
              Complex.exp (Complex.I * ∑ j : S, (if σ j then (1 : ℂ) else -1) * (x j.1 : ℂ)) := by
    ext x
    exact prod_cos_eq_fourier_sum S x
  rw [heq]
  have hcoeff : (0 : ℂ) ≤ (((2 : ℝ) ^ S.card : ℂ))⁻¹ := by
    have hr : (0 : ℝ) ≤ ((2 : ℝ) ^ S.card)⁻¹ := by positivity
    have hc : (((((2 : ℝ) ^ S.card)⁻¹ : ℝ)) : ℂ) = (((2 : ℝ) ^ S.card : ℂ))⁻¹ := by
      simp
    rw [← hc]
    exact_mod_cast hr
  refine (TauCeti.IsPositiveDefiniteSub.sum fun σ _ => ?_).const_mul hcoeff
  let L : (Fin d → ℝ) →+ ℝ :=
    { toFun := fun x => ∑ j : S, (if σ j then (1 : ℝ) else -1) * x j.1
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  have hchar :
      (fun x : Fin d → ℝ =>
          Complex.exp (Complex.I * ∑ j : S, (if σ j then (1 : ℂ) else -1) * (x j.1 : ℂ))) =
        fun x => Complex.exp (Complex.I * (L x : ℂ)) := by
    ext x
    congr 2
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hchar]
  exact isPositiveDefiniteSub_exp_i_addMonoidHom L

/-- Every elementary symmetric polynomial $x \mapsto E_r(\cos x_1, \dots, \cos x_d)$ is real
positive definite on $\mathbb{R}^d$. -/
theorem isRealPositiveDefinite_elemSymm_cos {d : ℕ} (r : ℕ) :
    IsRealPositiveDefinite (fun x : Fin d → ℝ => elemSymm r (fun j => Real.cos (x j))) := by
  rw [isRealPositiveDefinite_def]
  have heq :
      (fun x : Fin d → ℝ => ((elemSymm r (fun j => Real.cos (x j)) : ℝ) : ℂ)) =
        fun x => ∑ S ∈ Finset.univ.powersetCard r, ((∏ j ∈ S, Real.cos (x j) : ℝ) : ℂ) := by
    ext x
    rw [elemSymm_eq_sum_powersetCard, Complex.ofReal_sum]
  rw [heq]
  exact TauCeti.IsPositiveDefiniteSub.sum fun S _ =>
    (isRealPositiveDefinite_def _).mp (isRealPositiveDefinite_prod_cos S)

/-- The counterexample function $f$ in `\eqref{eq:P}` is positive definite on $\mathbb{R}^7$
(Theorem 1). -/
theorem counterexampleFun_isRealPositiveDefinite :
    IsRealPositiveDefinite counterexampleFun := by
  rw [isRealPositiveDefinite_def]
  have heq :
      (fun x : Fin 7 → ℝ => ((counterexampleFun x : ℝ) : ℂ)) =
        fun x =>
          ((21 / 280 : ℝ) : ℂ) * (1 : ℂ) +
            ((4 / 280 : ℝ) : ℂ) * ((elemSymm 2 (fun j => Real.cos (x j)) : ℝ) : ℂ) +
            ((4 / 280 : ℝ) : ℂ) * ((elemSymm 3 (fun j => Real.cos (x j)) : ℝ) : ℂ) +
            ((1 / 280 : ℝ) : ℂ) * ((elemSymm 4 (fun j => Real.cos (x j)) : ℝ) : ℂ) := by
    ext x
    rw [counterexampleFun_def, counterexamplePoly_def]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    ring
  rw [heq]
  have hc0 : (0 : ℂ) ≤ ((21 / 280 : ℝ) : ℂ) := by
    exact_mod_cast (show (0 : ℝ) ≤ 21 / 280 by norm_num)
  have hc2 : (0 : ℂ) ≤ ((4 / 280 : ℝ) : ℂ) := by
    exact_mod_cast (show (0 : ℝ) ≤ 4 / 280 by norm_num)
  have hc4 : (0 : ℂ) ≤ ((1 / 280 : ℝ) : ℂ) := by
    exact_mod_cast (show (0 : ℝ) ≤ 1 / 280 by norm_num)
  have h2 := (isRealPositiveDefinite_def _).mp (isRealPositiveDefinite_elemSymm_cos (d := 7) 2)
  have h3 := (isRealPositiveDefinite_def _).mp (isRealPositiveDefinite_elemSymm_cos (d := 7) 3)
  have h4 := (isRealPositiveDefinite_def _).mp (isRealPositiveDefinite_elemSymm_cos (d := 7) 4)
  exact ((((TauCeti.isPositiveDefiniteSub_const (by norm_num : (0 : ℂ) ≤ 1)).const_mul hc0).add
    (h2.const_mul hc2)).add (h3.const_mul hc2)).add (h4.const_mul hc4)

end FourierAndPositiveDefiniteness

section AnalyticAndPointwiseProperties

/-- Continuity of $f$ on $\mathbb{R}^7$ (Theorem 1). -/
theorem counterexampleFun_continuous : Continuous counterexampleFun := by
  have he : ∀ r : ℕ, Continuous (fun x : Fin 7 → ℝ => elemSymm r (fun j => Real.cos (x j))) := by
    intro r
    have hsum :
        (fun x : Fin 7 → ℝ => elemSymm r (fun j => Real.cos (x j))) =
          fun x => ∑ s ∈ Finset.univ.powersetCard r, ∏ j ∈ s, Real.cos (x j) := by
      ext x
      exact elemSymm_eq_sum_powersetCard r _
    rw [hsum]
    fun_prop
  have hfun :
      counterexampleFun =
        fun x : Fin 7 → ℝ =>
          (21 + 4 * elemSymm 2 (fun j => Real.cos (x j)) +
            4 * elemSymm 3 (fun j => Real.cos (x j)) +
            elemSymm 4 (fun j => Real.cos (x j))) / 280 := by
    ext x
    rw [counterexampleFun_def, counterexamplePoly_def]
  rw [hfun]
  exact (((continuous_const.add (continuous_const.mul (he 2))).add
    (continuous_const.mul (he 3))).add (he 4)).div_const 280

/-- Pointwise nonnegativity $f(x) \ge 0$ for all $x \in \mathbb{R}^7$ (Theorem 1). -/
theorem counterexampleFun_nonneg (x : Fin 7 → ℝ) : 0 ≤ counterexampleFun x := by
  rw [counterexampleFun_def]
  exact counterexamplePoly_nonneg_of_mem_cube fun j =>
    ⟨Real.neg_one_le_cos (x j), Real.cos_le_one (x j)⟩

/-- Pointwise upper bound $f(x) \le 1$ for all $x \in \mathbb{R}^7$. -/
theorem counterexampleFun_le_one (x : Fin 7 → ℝ) : counterexampleFun x ≤ 1 := by
  rw [counterexampleFun_def]
  exact counterexamplePoly_le_one_of_mem_cube fun j =>
    ⟨Real.neg_one_le_cos (x j), Real.cos_le_one (x j)⟩

/-- Boundedness of $f$ on $\mathbb{R}^7$ (Theorem 1). -/
theorem counterexampleFun_bounded : Bornology.IsBounded (Set.range counterexampleFun) := by
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨counterexampleFun_nonneg x, counterexampleFun_le_one x⟩

/-- Normalization $f(0) = 1$ (`\eqref{eq:normalization}`). -/
theorem counterexampleFun_zero : counterexampleFun 0 = 1 := by
  have hcos : (fun j : Fin 7 => Real.cos ((0 : Fin 7 → ℝ) j)) = cubeVertex (fun _ => true) := by
    ext j
    simp [cubeVertex_true]
  rw [counterexampleFun_def, hcos]
  exact counterexamplePoly_cubeVertex_of_negCoordCount_eq_zero (by simp [negCoordCount_def])

/-- Even symmetry $f(-x) = f(x)$ on $\mathbb{R}^7$. -/
theorem counterexampleFun_neg (x : Fin 7 → ℝ) : counterexampleFun (-x) = counterexampleFun x := by
  simp only [counterexampleFun_def, Pi.neg_apply, Real.cos_neg]

end AnalyticAndPointwiseProperties

section KernelEvaluationAndViolation

/-- Evaluation at $x_{j+1} = \pi \mathbf{e}_j$ ($0 \le j \le 6$): $f(\pi \mathbf{e}_j) = 9/35$
(`\eqref{eq:values}`). -/
theorem counterexampleFun_point_succ (j : Fin 7) :
    counterexampleFun (counterexamplePoints j.succ) = 9 / 35 := by
  let ε : Fin 7 → Bool := fun i => decide (i ≠ j)
  have hcos :
      (fun i : Fin 7 => Real.cos (counterexamplePoints j.succ i)) = cubeVertex ε := by
    ext i
    simp only [counterexamplePoints_succ, ε]
    by_cases hij : i = j
    · subst hij
      simp [cubeVertex_false]
    · simp [hij, cubeVertex_true]
  have hcard : negCoordCount ε = 1 := by
    rw [negCoordCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 7 => !ε i) = {j} := by
      ext i
      simp [ε]
    rw [hfilt, Finset.card_singleton]
  rw [counterexampleFun_def, hcos]
  exact counterexamplePoly_cubeVertex_of_negCoordCount_eq_one hcard

/-- Evaluation at $x_{j+1} - x_{k+1} = \pi (\mathbf{e}_j - \mathbf{e}_k)$ ($j \ne k$):
$f(x_{j+1} - x_{k+1}) = 0$ (`\eqref{eq:values}`). -/
theorem counterexampleFun_point_succ_sub_succ {j k : Fin 7} (hjk : j ≠ k) :
    counterexampleFun (counterexamplePoints j.succ - counterexamplePoints k.succ) = 0 := by
  let ε : Fin 7 → Bool := fun i => decide (i ≠ j ∧ i ≠ k)
  have hcos :
      (fun i : Fin 7 =>
          Real.cos ((counterexamplePoints j.succ - counterexamplePoints k.succ) i)) =
        cubeVertex ε := by
    ext i
    simp only [Pi.sub_apply, counterexamplePoints_succ, ε]
    by_cases hij : i = j
    · subst hij
      simp [hjk, cubeVertex_false]
    · by_cases hik : i = k
      · subst hik
        simp [Ne.symm hjk, Real.cos_neg, cubeVertex_false]
      · simp [hij, hik, cubeVertex_true]
  have hcard : negCoordCount ε = 2 := by
    rw [negCoordCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 7 => !ε i) = {j, k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
        decide_eq_false_iff_not, not_and_or, not_not, Finset.mem_insert, Finset.mem_singleton, ε]
    rw [hfilt, Finset.card_pair hjk]
  rw [counterexampleFun_def, hcos]
  exact counterexamplePoly_cubeVertex_of_negCoordCount_eq_two hcard

/-- Explicit entries of the $8 \times 8$ kernel matrix $K_f(X)$ (`\eqref{eq:matrix}`). -/
theorem realKernelMatrix_counterexampleFun_entry (a b : Fin 8) :
    realKernelMatrix counterexampleFun counterexamplePoints a b =
      if a = b then 1
      else if a = 0 ∨ b = 0 then 9 / 35
      else 0 := by
  rw [realKernelMatrix_apply]
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => simp [counterexampleFun_zero]
    | succ k =>
      simp only [counterexamplePoints_zero, zero_sub, counterexampleFun_neg,
        counterexampleFun_point_succ, (Fin.succ_ne_zero k).symm, ↓reduceIte, true_or]
  | succ j =>
    cases b using Fin.cases with
    | zero =>
      simp only [counterexamplePoints_zero, sub_zero, counterexampleFun_point_succ,
        Fin.succ_ne_zero, ↓reduceIte, or_true]
    | succ k =>
      by_cases hjk : j = k
      · subst hjk
        simp [counterexampleFun_zero]
      · have hne : j.succ ≠ k.succ := fun h => hjk (Fin.succ_injective _ h)
        simp only [hne, Fin.succ_ne_zero, or_self, ↓reduceIte,
          counterexampleFun_point_succ_sub_succ hjk]

private lemma sum_counterexampleWeights_eq :
    (∑ j : Fin 8, counterexampleWeights j) = 6 := by
  have hw1 : counterexampleWeights 1 = 1 := counterexampleWeights_succ 0
  have hw2 : counterexampleWeights 2 = 1 := counterexampleWeights_succ 1
  have hw3 : counterexampleWeights 3 = 1 := counterexampleWeights_succ 2
  have hw4 : counterexampleWeights 4 = 1 := counterexampleWeights_succ 3
  have hw5 : counterexampleWeights 5 = 1 := counterexampleWeights_succ 4
  have hw6 : counterexampleWeights 6 = 1 := counterexampleWeights_succ 5
  have hw7 : counterexampleWeights 7 = 1 := counterexampleWeights_succ 6
  simp only [Fin.sum_univ_eight, counterexampleWeights_zero, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  norm_num

/-- Exact value $c^T K_f(X) c = 8 - 14 \cdot \frac{9}{35} = \frac{22}{5}$ (Section 2). -/
theorem counterexample_quadForm_eq :
    (∑ j : Fin 8, ∑ k : Fin 8,
        counterexampleWeights j * counterexampleWeights k *
          counterexampleFun (counterexamplePoints j - counterexamplePoints k)) = 22 / 5 := by
  have hterm : ∀ j k : Fin 8,
      counterexampleWeights j * counterexampleWeights k *
        counterexampleFun (counterexamplePoints j - counterexamplePoints k) =
      counterexampleWeights j * counterexampleWeights k *
        (if j = k then 1 else if j = 0 ∨ k = 0 then (9 : ℝ) / 35 else 0) := by
    intro j k
    have hent := realKernelMatrix_counterexampleFun_entry j k
    rw [realKernelMatrix_apply] at hent
    rw [hent]
  have hw1 : counterexampleWeights 1 = 1 := counterexampleWeights_succ 0
  have hw2 : counterexampleWeights 2 = 1 := counterexampleWeights_succ 1
  have hw3 : counterexampleWeights 3 = 1 := counterexampleWeights_succ 2
  have hw4 : counterexampleWeights 4 = 1 := counterexampleWeights_succ 3
  have hw5 : counterexampleWeights 5 = 1 := counterexampleWeights_succ 4
  have hw6 : counterexampleWeights 6 = 1 := counterexampleWeights_succ 5
  have hw7 : counterexampleWeights 7 = 1 := counterexampleWeights_succ 6
  simp_rw [hterm]
  simp only [Fin.sum_univ_eight, counterexampleWeights_zero, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  norm_num

/-- Exact value $\frac{1}{8} c^T J_8 c = \frac{1}{8} (7 - 1)^2 = \frac{9}{2}$ (Section 2). -/
theorem counterexample_allOnes_quadForm_eq :
    (8 : ℝ)⁻¹ * (∑ j : Fin 8, counterexampleWeights j) ^ 2 = 9 / 2 := by
  rw [sum_counterexampleWeights_eq]
  norm_num

/-- Exact quadratic-form violation $\sum_{j,k=0}^7 c_j c_k f(x_j - x_k) -
\frac{1}{8}(\sum_{j=0}^7 c_j)^2 = -\frac{1}{10}$ (`\eqref{eq:violation}`). -/
theorem counterexample_violation_eq :
    (∑ j : Fin 8, ∑ k : Fin 8,
        counterexampleWeights j * counterexampleWeights k *
          counterexampleFun (counterexamplePoints j - counterexamplePoints k)) -
      (8 : ℝ)⁻¹ * (∑ j : Fin 8, counterexampleWeights j) ^ 2 = -1 / 10 := by
  rw [counterexample_quadForm_eq, counterexample_allOnes_quadForm_eq]
  norm_num

/-- Failure of the Loewner inequality $K_f(X) \succeq \frac{1}{8} J_8$
(`\eqref{eq:conjecture}`). -/
theorem counterexample_loewner_violation :
    ¬ (((8 : ℝ)⁻¹ • allOnesMatrix 8 ℝ) ≤
        realKernelMatrix counterexampleFun counterexamplePoints) := by
  have hcast : (8 : ℝ)⁻¹ = ((8 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [hcast, realKernelMatrix_ge_inv_card_allOnes_iff (n := 8)
    counterexampleFun_neg counterexamplePoints]
  intro hall
  have h8 := hall counterexampleWeights
  have hv := counterexample_violation_eq
  rw [← hcast] at h8
  linarith

/-- Theorem 1: $f$ is bounded, continuous, nonnegative, and positive definite
on $\mathbb{R}^7$ with $f(0) = 1$, yet for the eight points $x_0, \dots, x_7$ and weights
$c_0 = -1, c_1 = \dots = c_7 = 1$, the quadratic-form gap equals $-1/10$ and
$K_f(X) \succeq \frac{1}{8} J_8$ fails. -/
theorem main_counterexample_theorem :
    Bornology.IsBounded (Set.range counterexampleFun) ∧
      Continuous counterexampleFun ∧
      (∀ x : Fin 7 → ℝ, 0 ≤ counterexampleFun x) ∧
      IsRealPositiveDefinite counterexampleFun ∧
      counterexampleFun 0 = 1 ∧
      ((∑ j : Fin 8, ∑ k : Fin 8,
          counterexampleWeights j * counterexampleWeights k *
            counterexampleFun (counterexamplePoints j - counterexamplePoints k)) -
        (8 : ℝ)⁻¹ * (∑ j : Fin 8, counterexampleWeights j) ^ 2 = -1 / 10) ∧
      ¬ (((8 : ℝ)⁻¹ • allOnesMatrix 8 ℝ) ≤
          realKernelMatrix counterexampleFun counterexamplePoints) :=
  ⟨counterexampleFun_bounded,
    counterexampleFun_continuous,
    counterexampleFun_nonneg,
    counterexampleFun_isRealPositiveDefinite,
    counterexampleFun_zero,
    counterexample_violation_eq,
    counterexample_loewner_violation⟩

/-- Refutation of Conjecture 2 of Hinrichs and Vybíral (`\label{thm:main}`,
`\eqref{eq:conjecture}`). -/
theorem not_hinrichsVybiralConjecture : ¬ HinrichsVybiralConjecture := by
  rw [hinrichsVybiralConjecture_def]
  intro hconj
  exact counterexample_loewner_violation
    (hconj 7 counterexampleFun
      counterexampleFun_bounded
      counterexampleFun_continuous
      counterexampleFun_nonneg
      counterexampleFun_isRealPositiveDefinite
      counterexampleFun_zero
      8 (by norm_num) counterexamplePoints)

end KernelEvaluationAndViolation

section SectionThreeConsequences

/-- Strictly positive perturbation $f_\delta(x) = (1 - \delta) f(x) + \delta$ (Section 3). -/
noncomputable def perturbedCounterexampleFun (δ : ℝ) (x : Fin 7 → ℝ) : ℝ :=
  (1 - δ) * counterexampleFun x + δ

/-- Unfolding lemma for `perturbedCounterexampleFun`. -/
theorem perturbedCounterexampleFun_def (δ : ℝ) (x : Fin 7 → ℝ) :
    perturbedCounterexampleFun δ x = (1 - δ) * counterexampleFun x + δ := by
  simp [perturbedCounterexampleFun]

/-- Continuity of $f_\delta$ on $\mathbb{R}^7$. -/
theorem perturbedCounterexampleFun_continuous (δ : ℝ) :
    Continuous (perturbedCounterexampleFun δ) := by
  have hfun : perturbedCounterexampleFun δ = fun x => (1 - δ) * counterexampleFun x + δ := by
    ext x
    exact perturbedCounterexampleFun_def δ x
  rw [hfun]
  exact (continuous_const.mul counterexampleFun_continuous).add continuous_const

/-- Positive definiteness of $f_\delta$ for $0 \le \delta \le 1$ (Section 3). -/
theorem perturbedCounterexampleFun_isRealPositiveDefinite {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsRealPositiveDefinite (perturbedCounterexampleFun δ) := by
  rw [isRealPositiveDefinite_def]
  have heq :
      (fun x : Fin 7 → ℝ => ((perturbedCounterexampleFun δ x : ℝ) : ℂ)) =
        fun x =>
          (((1 - δ : ℝ) : ℂ) * ((counterexampleFun x : ℝ) : ℂ)) +
            ((δ : ℝ) : ℂ) := by
    ext x
    rw [perturbedCounterexampleFun_def]
    simp
  rw [heq]
  have hc1 : (0 : ℂ) ≤ ((1 - δ : ℝ) : ℂ) := by
    exact_mod_cast (sub_nonneg.mpr hδ1)
  have hc2 : (0 : ℂ) ≤ ((δ : ℝ) : ℂ) := by
    exact_mod_cast hδ0
  have hf := (isRealPositiveDefinite_def _).mp counterexampleFun_isRealPositiveDefinite
  exact (hf.const_mul hc1).add (TauCeti.isPositiveDefiniteSub_const hc2)

/-- Normalization $f_\delta(0) = 1$ (Section 3). -/
theorem perturbedCounterexampleFun_zero (δ : ℝ) : perturbedCounterexampleFun δ 0 = 1 := by
  rw [perturbedCounterexampleFun_def, counterexampleFun_zero]
  ring

/-- Strict pointwise positivity $f_\delta(x) \ge \delta > 0$ for all $x \in \mathbb{R}^7$ when
$0 < \delta \le 1$ (Section 3). -/
theorem perturbedCounterexampleFun_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x : Fin 7 → ℝ) :
    δ ≤ perturbedCounterexampleFun δ x ∧ 0 < perturbedCounterexampleFun δ x := by
  rw [perturbedCounterexampleFun_def]
  have h1 : 0 ≤ (1 - δ) * counterexampleFun x :=
    mul_nonneg (sub_nonneg.mpr hδ1) (counterexampleFun_nonneg x)
  exact ⟨by linarith, by linarith⟩

/-- Boundedness of $f_\delta$ on $\mathbb{R}^7$ for $0 \le \delta \le 1$. -/
theorem perturbedCounterexampleFun_bounded {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Bornology.IsBounded (Set.range (perturbedCounterexampleFun δ)) := by
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
  rintro _ ⟨x, rfl⟩
  rw [perturbedCounterexampleFun_def]
  have hf0 := counterexampleFun_nonneg x
  have hf1 := counterexampleFun_le_one x
  constructor
  · nlinarith
  · nlinarith

/-- Exact quadratic-form gap (`\eqref{eq:perturbation}`):
$$c^T K_{f_\delta} c - \frac{1}{8} c^T J_8 c = -\frac{1}{10} + \frac{158}{5}\delta < 0
\qquad (0 < \delta < 1/316).$$ -/
theorem perturbedCounterexampleFun_violation (δ : ℝ) :
    (∑ j : Fin 8, ∑ k : Fin 8,
        counterexampleWeights j * counterexampleWeights k *
          perturbedCounterexampleFun δ (counterexamplePoints j - counterexamplePoints k)) -
      (8 : ℝ)⁻¹ * (∑ j : Fin 8, counterexampleWeights j) ^ 2 =
      -1 / 10 + 158 / 5 * δ := by
  have hsum :
      (∑ j : Fin 8, ∑ k : Fin 8,
          counterexampleWeights j * counterexampleWeights k *
            perturbedCounterexampleFun δ (counterexamplePoints j - counterexamplePoints k)) =
        (1 - δ) *
            (∑ j : Fin 8, ∑ k : Fin 8,
              counterexampleWeights j * counterexampleWeights k *
                counterexampleFun (counterexamplePoints j - counterexamplePoints k)) +
          δ * (∑ j : Fin 8, counterexampleWeights j) ^ 2 := by
    simp only [perturbedCounterexampleFun_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      sq, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
  rw [hsum, counterexample_quadForm_eq, counterexample_allOnes_quadForm_eq,
    sum_counterexampleWeights_eq]
  ring

/-- For $0 < \delta < 1/316$, $f_\delta$ is strictly positive everywhere yet still violates
`\eqref{eq:conjecture}` (Section 3). -/
theorem perturbedCounterexampleFun_loewner_violation {δ : ℝ} (hδ : δ < 1 / 316) :
    ¬ (((8 : ℝ)⁻¹ • allOnesMatrix 8 ℝ) ≤
        realKernelMatrix (perturbedCounterexampleFun δ) counterexamplePoints) := by
  have heven : ∀ x : Fin 7 → ℝ,
      perturbedCounterexampleFun δ (-x) = perturbedCounterexampleFun δ x := by
    intro x
    simp only [perturbedCounterexampleFun_def, counterexampleFun_neg]
  have hcast : (8 : ℝ)⁻¹ = ((8 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [hcast, realKernelMatrix_ge_inv_card_allOnes_iff (n := 8) heven counterexamplePoints]
  intro hall
  have h8 := hall counterexampleWeights
  have hv := perturbedCounterexampleFun_violation δ
  rw [← hcast] at h8
  linarith

/-- Corollary of Theorem 1 and Proposition 2 (Section 3): the counterexample function $f$ in
`\eqref{eq:P}` cannot equal $|g|^2$ for any positive definite function $g$ with $g(0) = 1$. -/
theorem counterexampleFun_ne_normSq (g : (Fin 7 → ℝ) → ℂ)
    (hg : TauCeti.IsPositiveDefiniteSub g) (hg0 : g 0 = 1) :
    ∃ x : Fin 7 → ℝ, counterexampleFun x ≠ Complex.normSq (g x) := by
  by_contra h
  push Not at h
  have hfun : counterexampleFun = fun x => Complex.normSq (g x) := funext h
  have hbound := (normSq_isPositiveDefiniteSub_hvBound hg hg0 (by norm_num : 0 < 8)
    counterexamplePoints).2.2
  rw [← hfun] at hbound
  exact counterexample_loewner_violation hbound

/-- Corollary of Theorem 1 and Proposition 2 (Section 3): the counterexample function $f$ in
`\eqref{eq:P}` cannot be expressed as a convex combination $\sum_{m \in s} w_m |g_m|^2$ of
squared normalized positive definite functions. -/
theorem counterexampleFun_ne_convex_comb_normSq {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (g : ι → (Fin 7 → ℝ) → ℂ) (hw_nonneg : ∀ m ∈ s, 0 ≤ w m) (hw_sum : ∑ m ∈ s, w m = 1)
    (hg : ∀ m ∈ s, TauCeti.IsPositiveDefiniteSub (g m) ∧ g m 0 = 1) :
    ∃ x : Fin 7 → ℝ, counterexampleFun x ≠ ∑ m ∈ s, w m * Complex.normSq (g m x) := by
  by_contra h
  push Not at h
  have hfun : counterexampleFun = fun x => ∑ m ∈ s, w m * Complex.normSq (g m x) := funext h
  have hbound := convex_comb_preserves_hvBound hw_nonneg hw_sum (n := 8)
    (x := counterexamplePoints) fun m hm =>
      (normSq_isPositiveDefiniteSub_hvBound (hg m hm).1 (hg m hm).2 (by norm_num : 0 < 8)
        counterexamplePoints).2.2
  rw [← hfun] at hbound
  exact counterexample_loewner_violation hbound

end SectionThreeConsequences

end Papers.arxiv_2609_21733
