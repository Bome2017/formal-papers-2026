module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2601_18232.AsymptoticsComplex
public import Papers.arxiv_2601_18232.DoubleCover
public import Papers.arxiv_2601_18232.SectorDistribution

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity
import Papers.arxiv_2601_18232.ComplexRandomPerm

/-!
# Zero-Mean Complex Random Matrix Double-Cover Theorems for arXiv:2601.18232

This module formalizes Assumption 1 (`ass:iid:matrices`), Theorem 3 (`thm:double:cover:complex`),
Corollary 4 (`cor:double:cover:complex`, including its standard complex Gaussian specialization),
and Appendix J (`appx:double:cover:complex:equal`, the constant-argument regime
$|\mu_{2,0}| = \mu_{1,1} > 0$) of Zhou and Vontobel (`arXiv:2601.18232v1`), together with
non-vacuity probability-space witnesses for both regimes.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_18232.IsIIDComplexMatrixBase`,
  `Papers.arxiv_2601_18232.IsIIDComplexMatrix`,
  `Papers.arxiv_2601_18232.IsIIDConstArgComplexMatrix`:
  i.i.d. zero-mean complex random matrix assumptions for Theorem 3 and Appendix J.
* `Papers.arxiv_2601_18232.thm_double_cover_complex_Z`,
  `Papers.arxiv_2601_18232.thm_double_cover_complex_ZB2`:
  exact second-moment formulas $\mathbb{E}[Z^2] = \psi_n(\mu_{2,2}, \mu_{1,1}^2, 2, |\mu_{2,0}|^2)$
  and $\mathbb{E}[Z_{\mathrm{B},2}^2] = \psi_n(\mu_{2,2}, \mu_{1,1}^2, 1, |\mu_{2,0}|^2)$.
* `Papers.arxiv_2601_18232.cor_double_cover_complex`,
  `Papers.arxiv_2601_18232.cor_double_cover_complex_stdGaussian`:
  square-root ratio asymptotics $\sqrt{\mathbb{E}[Z^2] / \mathbb{E}[Z_{\mathrm{B},2}^2]} \sim
  \sqrt{(n + 1 + C) / e}$ and its standard complex Gaussian specialization $\sqrt{(n + 1) / e}$.
* `Papers.arxiv_2601_18232.appxJ_double_cover_complex_equal_Z`,
  `Papers.arxiv_2601_18232.appxJ_double_cover_complex_equal_ZB2`,
  `Papers.arxiv_2601_18232.appxJ_double_cover_complex_equal_asymp`:
  exact moments $\Psi_n(\mu_{2,2}, \mu_{1,1}^2, 3)$, $\Psi_n(\mu_{2,2}, \mu_{1,1}^2, 2)$ and
  square-root ratio asymptotics in the constant-argument case.
* `Papers.arxiv_2601_18232.exists_iidComplexMatrix_witness`,
  `Papers.arxiv_2601_18232.exists_iidConstArgComplexMatrix_witness`:
  non-vacuity witnesses via standard complex Gaussian and complex Rademacher product measures.
-/

namespace Papers.arxiv_2601_18232

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate

/-! ### Assumptions for Zero-Mean i.i.d. Complex Random Matrices -/

/-- Shared i.i.d. zero-mean finite-fourth-moment hypotheses on an $n \times n$ complex random
matrix $\boldsymbol{\theta}$ with entry distribution $\mathcal{D}$ on $\mathbb{C}$. -/
def IsIIDComplexMatrixBase {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Measure ℂ)
    {n : ℕ} (θ : Ω → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsProbabilityMeasure P ∧
  IsProbabilityMeasure D ∧
  (∀ p : Fin n × Fin n, Measurable fun ω => θ ω p.1 p.2) ∧
  iIndepFun (fun (p : Fin n × Fin n) ω => θ ω p.1 p.2) P ∧
  (∀ i j : Fin n, Measure.map (fun ω => θ ω i j) P = D) ∧
  complexMoment D 1 0 = 0 ∧
  Integrable (fun z : ℂ => z ^ 2 * (star z) ^ 2) D

/-- Defining equivalence for `IsIIDComplexMatrixBase`. -/
lemma isIIDComplexMatrixBase_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Measure ℂ)
    {n : ℕ} (θ : Ω → Matrix (Fin n) (Fin n) ℂ) :
    IsIIDComplexMatrixBase P D θ ↔
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure D ∧
      (∀ p : Fin n × Fin n, Measurable fun ω => θ ω p.1 p.2) ∧
      iIndepFun (fun (p : Fin n × Fin n) ω => θ ω p.1 p.2) P ∧
      (∀ i j : Fin n, Measure.map (fun ω => θ ω i j) P = D) ∧
      complexMoment D 1 0 = 0 ∧
      Integrable (fun z : ℂ => z ^ 2 * (star z) ^ 2) D := by
  rfl

/-- I.i.d. zero-mean complex random matrix hypothesis with finite fourth moment and
$|\mu_{2,0}| < \mu_{1,1}$. -/
def IsIIDComplexMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Measure ℂ)
    {n : ℕ} (θ : Ω → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsIIDComplexMatrixBase P D θ ∧ ‖complexMoment D 2 0‖ < (complexMoment D 1 1).re

/-- Defining equivalence for `IsIIDComplexMatrix`. -/
lemma isIIDComplexMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Measure ℂ)
    {n : ℕ} (θ : Ω → Matrix (Fin n) (Fin n) ℂ) :
    IsIIDComplexMatrix P D θ ↔
      IsIIDComplexMatrixBase P D θ ∧ ‖complexMoment D 2 0‖ < (complexMoment D 1 1).re := by
  rfl

/-- Constant-argument i.i.d. zero-mean complex random matrix hypothesis replacing
$|\mu_{2,0}| < \mu_{1,1}$ by $|\mu_{2,0}| = \mu_{1,1} > 0$. -/
def IsIIDConstArgComplexMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Measure ℂ)
    {n : ℕ} (θ : Ω → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsIIDComplexMatrixBase P D θ ∧
  ‖complexMoment D 2 0‖ = (complexMoment D 1 1).re ∧
  0 < (complexMoment D 1 1).re

/-- Defining equivalence for `IsIIDConstArgComplexMatrix`. -/
lemma isIIDConstArgComplexMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Measure ℂ) {n : ℕ} (θ : Ω → Matrix (Fin n) (Fin n) ℂ) :
    IsIIDConstArgComplexMatrix P D θ ↔
      IsIIDComplexMatrixBase P D θ ∧
      ‖complexMoment D 2 0‖ = (complexMoment D 1 1).re ∧
      0 < (complexMoment D 1 1).re := by
  rfl

/-! ### Elementary Complex Moment Identities and Integrability -/

private lemma complex_integral_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ) (f := f)

private lemma complexMoment_zero_zero (D : Measure ℂ) [IsProbabilityMeasure D] :
    complexMoment D 0 0 = 1 := by
  rw [complexMoment_def]
  simp

private lemma complexMoment_swap (D : Measure ℂ) (p q : ℕ) :
    complexMoment D q p = star (complexMoment D p q) := by
  rw [complexMoment_def, complexMoment_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [mul_comm]

private lemma complexMoment_one_one_eq_ofReal (D : Measure ℂ) :
    complexMoment D 1 1 = ((∫ z, ‖z‖ ^ 2 ∂D : ℝ) : ℂ) := by
  rw [complexMoment_def, ← complex_integral_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [pow_one, pow_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complexMoment_one_one_re_coe (D : Measure ℂ) :
    ((complexMoment D 1 1).re : ℂ) = complexMoment D 1 1 := by
  rw [complexMoment_one_one_eq_ofReal, Complex.ofReal_re]

private lemma complexMoment_two_two_eq_ofReal (D : Measure ℂ) :
    complexMoment D 2 2 = ((∫ z, ‖z‖ ^ 4 ∂D : ℝ) : ℂ) := by
  rw [complexMoment_def, ← complex_integral_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have h1 : z ^ 2 * (star z) ^ 2 = (z * star z) ^ 2 := by ring
  rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

private lemma complexMoment_two_two_re_coe (D : Measure ℂ) :
    ((complexMoment D 2 2).re : ℂ) = complexMoment D 2 2 := by
  rw [complexMoment_two_two_eq_ofReal, Complex.ofReal_re]

private lemma complexMoment_two_zero_mul_zero_two (D : Measure ℂ) :
    complexMoment D 2 0 * complexMoment D 0 2 = ((‖complexMoment D 2 0‖ ^ 2 : ℝ) : ℂ) := by
  rw [complexMoment_swap D 2 0, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For any measure `D` on $\mathbb{C}$, the pseudo-variance satisfies
$|\mu_{2,0}| \le \mathrm{Re}(\mu_{1,1})$. -/
theorem norm_complexMoment_two_zero_le_re_one_one (D : Measure ℂ) :
    ‖complexMoment D 2 0‖ ≤ (complexMoment D 1 1).re := by
  rw [complexMoment_def, complexMoment_one_one_eq_ofReal, Complex.ofReal_re]
  calc ‖∫ z, z ^ 2 * (star z) ^ 0 ∂D‖
      = ‖∫ z, z ^ 2 ∂D‖ := by simp
    _ ≤ ∫ z, ‖z ^ 2‖ ∂D := norm_integral_le_integral_norm _
    _ = ∫ z, ‖z‖ ^ 2 ∂D := by simp only [norm_pow]

private lemma pow_le_one_add_pow_four {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≤ 4) :
    x ^ k ≤ 1 + x ^ 4 := by
  by_cases h1 : x ≤ 1
  · have hpow : x ^ k ≤ 1 := by
      calc x ^ k ≤ 1 ^ k := pow_le_pow_left₀ hx h1 k
        _ = 1 := one_pow k
    linarith [pow_nonneg hx 4]
  · push Not at h1
    have hpow : x ^ k ≤ x ^ 4 := pow_le_pow_right₀ h1.le hk
    linarith

private lemma integrable_pow_mul_star_pow_of_le_four {D : Measure ℂ} [IsProbabilityMeasure D]
    (h4 : Integrable (fun z : ℂ => z ^ 2 * (star z) ^ 2) D) {p q : ℕ} (hpq : p + q ≤ 4) :
    Integrable (fun z : ℂ => z ^ p * (star z) ^ q) D := by
  have hdom : Integrable (fun z : ℂ => (1 : ℝ) + ‖z ^ 2 * (star z) ^ 2‖) D :=
    (integrable_const (1 : ℝ)).add h4.norm
  have hmeas : AEStronglyMeasurable (fun z : ℂ => z ^ p * (star z) ^ q) D :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  have hnorm_pq : ‖z ^ p * (star z) ^ q‖ = ‖z‖ ^ (p + q) := by
    rw [norm_mul, norm_pow, norm_pow, norm_star, pow_add]
  have hnorm_22 : ‖z ^ 2 * (star z) ^ 2‖ = ‖z‖ ^ 4 := by
    rw [norm_mul, norm_pow, norm_pow, norm_star, ← pow_add]
  rw [hnorm_pq, hnorm_22]
  exact pow_le_one_add_pow_four (norm_nonneg z) hpq

/-! ### Row-Monomial Factorization and Expectation -/

private def entryExpLeft {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : ℕ :=
  (if p.2 = σ₁ p.1 then 1 else 0) + (if p.2 = σ₂ p.1 then 1 else 0)

private def entryExpRight {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : ℕ :=
  (if p.2 = τ₁ p.1 then 1 else 0) + (if p.2 = τ₂ p.1 then 1 else 0)

private lemma entryExp_sum_le_four {n : ℕ} (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n))
    (p : Fin n × Fin n) :
    entryExpLeft σ₁ σ₂ p + entryExpRight τ₁ τ₂ p ≤ 4 := by
  dsimp only [entryExpLeft, entryExpRight]
  split_ifs <;> omega

private lemma prod_pow_ite_eq_apply {n : ℕ} (v : Fin n → ℂ) (a : Fin n) :
    (∏ j : Fin n, v j ^ (if j = a then 1 else 0)) = v a := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro j _ hja
    simp [hja]
  · intro h
    exact absurd (Finset.mem_univ a) h

private lemma rowQuadProd_eq_prod_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)) :
    rowQuadProd M σ₁ σ₂ τ₁ τ₂ =
      ∏ p : Fin n × Fin n,
        M p.1 p.2 ^ entryExpLeft σ₁ σ₂ p * (star (M p.1 p.2)) ^ entryExpRight τ₁ τ₂ p := by
  rw [rowQuadProd_def, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only [entryExpLeft, entryExpRight]
  simp_rw [pow_add, Finset.prod_mul_distrib, prod_pow_ite_eq_apply]
  ring

private lemma row_moment_prod_eq_rowMomentWeight {n : ℕ} {D : Measure ℂ} [IsProbabilityMeasure D]
    (h10 : complexMoment D 1 0 = 0) (a b c d : Fin n) :
    (∏ j : Fin n,
      complexMoment D ((if j = a then 1 else 0) + (if j = b then 1 else 0))
        ((if j = c then 1 else 0) + (if j = d then 1 else 0))) =
      (rowMomentWeight (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2)
        (‖complexMoment D 2 0‖ ^ 2) a b c d : ℂ) := by
  have h00 : complexMoment D 0 0 = 1 := complexMoment_zero_zero D
  have h01 : complexMoment D 0 1 = 0 := by
    rw [complexMoment_swap D 1 0, h10, star_zero]
  rw [rowMomentWeight_def]
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hca : c = a
      · subst hca
        simp only [↓reduceIte]
        rw [Finset.prod_eq_single c]
        · simp [complexMoment_two_two_re_coe]
        · intro j _ hjc
          simp [hjc, h00]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [↓reduceIte, hca]
        have hsub : (∏ j : Fin n,
            complexMoment D ((if j = a then 1 else 0) + (if j = a then 1 else 0))
              ((if j = c then 1 else 0) + (if j = c then 1 else 0))) =
            ∏ j ∈ ({a, c} : Finset (Fin n)),
              complexMoment D ((if j = a then 1 else 0) + (if j = a then 1 else 0))
                ((if j = c then 1 else 0) + (if j = c then 1 else 0)) := by
          symm
          refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2, h00]
        rw [hsub, Finset.prod_pair (Ne.symm hca)]
        simp [hca, Ne.symm hca, complexMoment_two_zero_mul_zero_two]
    · simp only [↓reduceIte, hcd, Complex.ofReal_zero]
      by_cases hca : c = a
      · subst hca
        refine Finset.prod_eq_zero (Finset.mem_univ d) ?_
        simp [Ne.symm hcd, h01]
      · refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
        simp [hca, hcd, h01]
  · by_cases hpair : (c = a ∧ d = b) ∨ (c = b ∧ d = a)
    · simp only [hab, ↓reduceIte, hpair]
      have hsub : (∏ j : Fin n,
          complexMoment D ((if j = a then 1 else 0) + (if j = b then 1 else 0))
            ((if j = c then 1 else 0) + (if j = d then 1 else 0))) =
          ∏ j ∈ ({a, b} : Finset (Fin n)),
            complexMoment D ((if j = a then 1 else 0) + (if j = b then 1 else 0))
              ((if j = c then 1 else 0) + (if j = d then 1 else 0)) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hj.1, hj.2, h00]
      rw [hsub, Finset.prod_pair hab]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hab, Ne.symm hab, sq, complexMoment_one_one_re_coe]
      · simp [hab, Ne.symm hab, sq, complexMoment_one_one_re_coe]
    · simp only [hab, ↓reduceIte, hpair, Complex.ofReal_zero]
      by_cases ha : a = c ∨ a = d
      · by_cases hb : b = c ∨ b = d
        · exfalso
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hab rfl
          · exact hpair (Or.inl ⟨rfl, rfl⟩)
          · exact hpair (Or.inr ⟨rfl, rfl⟩)
          · exact hab rfl
        · push Not at hb
          refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
          simp [Ne.symm hab, hb.1, hb.2, h10]
      · push Not at ha
        refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        simp [hab, ha.1, ha.2, h10]

private lemma integrable_rowQuadProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Measure ℂ} {n : ℕ} {θ : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsIIDComplexMatrixBase P D θ) (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)) :
    Integrable (fun ω => rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂) P := by
  obtain ⟨_, hD, hmeas, hindep, hmap, _, h4⟩ := h
  let X : (Fin n × Fin n) → Ω → ℂ := fun p ω => θ ω p.1 p.2
  let f : (Fin n × Fin n) → ℂ → ℂ := fun p z =>
    z ^ entryExpLeft σ₁ σ₂ p * (star z) ^ entryExpRight τ₁ τ₂ p
  have hmX : ∀ p, AEMeasurable (X p) P := fun p => (hmeas p).aemeasurable
  have hpi : Measure.map (fun ω p => X p ω) P = Measure.pi (fun p => P.map (X p)) :=
    hindep.map_fun_eq_pi_map hmX
  have hmap' : ∀ p : Fin n × Fin n, P.map (X p) = D := fun p => hmap p.1 p.2
  have hf_int : ∀ p : Fin n × Fin n, Integrable (f p) (P.map (X p)) := fun p => by
    rw [hmap' p]
    exact integrable_pow_mul_star_pow_of_le_four h4 (entryExp_sum_le_four σ₁ σ₂ τ₁ τ₂ p)
  have : ∀ p : Fin n × Fin n, SigmaFinite (P.map (X p)) := fun p => by
    rw [hmap' p]; infer_instance
  have hprod_int : Integrable (fun x : (Fin n × Fin n → ℂ) => ∏ p, f p (x p))
      (Measure.pi (fun p => P.map (X p))) :=
    Integrable.fintype_prod hf_int
  have hprod_map : Integrable (fun x : (Fin n × Fin n → ℂ) => ∏ p, f p (x p))
      (Measure.map (fun ω p => X p ω) P) := by
    rwa [hpi]
  have hmeas_vec : AEMeasurable (fun ω p => X p ω) P :=
    (Measurable.of_eval hmeas).aemeasurable
  have hcomp : Integrable (fun ω => ∏ p, f p (X p ω)) P :=
    (integrable_map_measure hprod_map.aestronglyMeasurable hmeas_vec).mp hprod_map
  refine hcomp.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact (rowQuadProd_eq_prod_entry (θ ω) σ₁ σ₂ τ₁ τ₂).symm

private lemma integral_rowQuadProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Measure ℂ} {n : ℕ} {θ : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsIIDComplexMatrixBase P D θ) (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)) :
    ∫ ω, rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂ ∂P =
      ∏ i : Fin n,
        (rowMomentWeight (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2)
          (‖complexMoment D 2 0‖ ^ 2) (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i) : ℂ) := by
  obtain ⟨_, hD, hmeas, hindep, hmap, h10, _⟩ := h
  let X : (Fin n × Fin n) → Ω → ℂ := fun p ω => θ ω p.1 p.2
  let f : (Fin n × Fin n) → ℂ → ℂ := fun p z =>
    z ^ entryExpLeft σ₁ σ₂ p * (star z) ^ entryExpRight τ₁ τ₂ p
  have hmX : ∀ p, AEMeasurable (X p) P := fun p => (hmeas p).aemeasurable
  have hf_meas : ∀ p, AEStronglyMeasurable (f p) (P.map (X p)) := fun p =>
    Continuous.aestronglyMeasurable (by fun_prop)
  calc ∫ ω, rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂ ∂P
      = ∫ ω, ∏ p : Fin n × Fin n, f p (X p ω) ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        exact rowQuadProd_eq_prod_entry (θ ω) σ₁ σ₂ τ₁ τ₂
    _ = ∏ p : Fin n × Fin n, ∫ ω, f p (X p ω) ∂P :=
        hindep.integral_fun_prod_comp hmX hf_meas
    _ = ∏ p : Fin n × Fin n, complexMoment D (entryExpLeft σ₁ σ₂ p) (entryExpRight τ₁ τ₂ p) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← integral_map (hmX p) (hf_meas p), hmap p.1 p.2, complexMoment_def]
    _ = ∏ i : Fin n, ∏ j : Fin n,
          complexMoment D (entryExpLeft σ₁ σ₂ (i, j)) (entryExpRight τ₁ τ₂ (i, j)) :=
        Fintype.prod_prod_type _
    _ = ∏ i : Fin n,
          (rowMomentWeight (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2)
            (‖complexMoment D 2 0‖ ^ 2) (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i) : ℂ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        exact row_moment_prod_eq_rowMomentWeight h10 (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i)

/-! ### Exact Second Moments: Theorem 3 and Appendix J -/

private lemma denfgBethe2PartitionSumSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ denfgBethe2PartitionSumSq M := by
  rw [denfgBethe2PartitionSumSq_eq_avg_normSq]
  positivity

private lemma denfgBethe2PartitionSum_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (denfgBethe2PartitionSum M) ^ 2 = denfgBethe2PartitionSumSq M := by
  rw [denfgBethe2PartitionSum_def]
  exact Real.sq_sqrt (denfgBethe2PartitionSumSq_nonneg M)

/-- Exact second moment of $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$ under the shared
i.i.d. zero-mean finite-fourth-moment hypotheses. -/
theorem thm_double_cover_complex_base_Z {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Measure ℂ} {n : ℕ} {θ : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsIIDComplexMatrixBase P D θ) :
    ∫ ω, (denfgPartitionSumReal (θ ω)) ^ 2 ∂P =
      psiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 2
        (‖complexMoment D 2 0‖ ^ 2) := by
  apply Complex.ofReal_injective
  rw [← complex_integral_ofReal]
  have hcongr : (fun ω => (((denfgPartitionSumReal (θ ω)) ^ 2 : ℝ) : ℂ)) =
      fun ω => ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
          rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂ := by
    funext ω
    rw [Complex.ofReal_pow]
    exact denfgPartitionSumReal_sq_eq_sum_rowQuadProd (θ ω)
  rw [hcongr]
  have hint4 : ∀ σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n),
      Integrable (fun ω => rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂) P :=
    fun σ₁ σ₂ τ₁ τ₂ => integrable_rowQuadProd h σ₁ σ₂ τ₁ τ₂
  have hint3 : ∀ σ₁ σ₂ τ₁ : Equiv.Perm (Fin n),
      Integrable (fun ω => ∑ τ₂ : Equiv.Perm (Fin n), rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂) P :=
    fun σ₁ σ₂ τ₁ => integrable_finsetSum _ fun τ₂ _ => hint4 σ₁ σ₂ τ₁ τ₂
  have hint2 : ∀ σ₁ σ₂ : Equiv.Perm (Fin n),
      Integrable (fun ω => ∑ τ₁ : Equiv.Perm (Fin n),
        ∑ τ₂ : Equiv.Perm (Fin n), rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂) P :=
    fun σ₁ σ₂ => integrable_finsetSum _ fun τ₁ _ => hint3 σ₁ σ₂ τ₁
  have hint1 : ∀ σ₁ : Equiv.Perm (Fin n),
      Integrable (fun ω => ∑ σ₂ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n),
        ∑ τ₂ : Equiv.Perm (Fin n), rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂) P :=
    fun σ₁ => integrable_finsetSum _ fun σ₂ _ => hint2 σ₁ σ₂
  rw [integral_finsetSum _ fun σ₁ _ => hint1 σ₁]
  calc (∑ σ₁ : Equiv.Perm (Fin n),
          ∫ ω, ∑ σ₂ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n),
            ∑ τ₂ : Equiv.Perm (Fin n), rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂ ∂P)
      = ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            ∫ ω, rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂ ∂P := by
        refine Finset.sum_congr rfl fun σ₁ _ => ?_
        rw [integral_finsetSum _ fun σ₂ _ => hint2 σ₁ σ₂]
        refine Finset.sum_congr rfl fun σ₂ _ => ?_
        rw [integral_finsetSum _ fun τ₁ _ => hint3 σ₁ σ₂ τ₁]
        refine Finset.sum_congr rfl fun τ₁ _ => ?_
        exact integral_finsetSum _ fun τ₂ _ => hint4 σ₁ σ₂ τ₁ τ₂
    _ = ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            ∏ i : Fin n,
              (rowMomentWeight (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2)
                (‖complexMoment D 2 0‖ ^ 2) (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i) : ℂ) := by
        refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ =>
          Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
            integral_rowQuadProd h σ₁ σ₂ τ₁ τ₂
    _ = (psiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 2
          (‖complexMoment D 2 0‖ ^ 2) : ℂ) :=
        sum_perm_four_weight_eq_psiFun_two_complex n _ _ _

/-- Exact second moment of $Z_{\mathrm{B},2}(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$
under the shared i.i.d. zero-mean finite-fourth-moment hypotheses. -/
theorem thm_double_cover_complex_base_ZB2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Measure ℂ} {n : ℕ} {θ : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsIIDComplexMatrixBase P D θ) :
    ∫ ω, (denfgBethe2PartitionSum (θ ω)) ^ 2 ∂P =
      psiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 1
        (‖complexMoment D 2 0‖ ^ 2) := by
  classical
  apply Complex.ofReal_injective
  rw [← complex_integral_ofReal]
  let term : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) →
      Ω → ℂ := fun σ₁ σ₂ τ₁ τ₂ ω =>
    ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
      ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
      ∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
        ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
          if (∀ i j : Fin n,
              hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
              hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0))
          then rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂ else 0
  have hcongr : (fun ω => (((denfgBethe2PartitionSum (θ ω)) ^ 2 : ℝ) : ℂ)) =
      fun ω => ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
          term σ₁ σ₂ τ₁ τ₂ ω := by
    funext ω
    rw [denfgBethe2PartitionSum_sq]
    exact denfgBethe2PartitionSumSq_eq_sum_weighted_rowQuadProd (θ ω)
  rw [hcongr]
  have hint_if : ∀ (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n))
      (b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool)
      (b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool),
      Integrable (fun ω =>
        if (∀ i j : Fin n,
            hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
            hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0))
        then rowQuadProd (θ ω) σ₁ σ₂ τ₁ τ₂ else 0) P := by
    intro σ₁ σ₂ τ₁ τ₂ b₁ b₂
    split_ifs
    · exact integrable_rowQuadProd h σ₁ σ₂ τ₁ τ₂
    · exact integrable_zero _ _ _
  have hint4 : ∀ σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n), Integrable (term σ₁ σ₂ τ₁ τ₂) P := by
    intro σ₁ σ₂ τ₁ τ₂
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun b₁ _ => integrable_finsetSum _ fun b₂ _ => ?_
    exact hint_if σ₁ σ₂ τ₁ τ₂ b₁ b₂
  have hint3 : ∀ σ₁ σ₂ τ₁ : Equiv.Perm (Fin n),
      Integrable (fun ω => ∑ τ₂ : Equiv.Perm (Fin n), term σ₁ σ₂ τ₁ τ₂ ω) P :=
    fun σ₁ σ₂ τ₁ => integrable_finsetSum _ fun τ₂ _ => hint4 σ₁ σ₂ τ₁ τ₂
  have hint2 : ∀ σ₁ σ₂ : Equiv.Perm (Fin n),
      Integrable (fun ω => ∑ τ₁ : Equiv.Perm (Fin n),
        ∑ τ₂ : Equiv.Perm (Fin n), term σ₁ σ₂ τ₁ τ₂ ω) P :=
    fun σ₁ σ₂ => integrable_finsetSum _ fun τ₁ _ => hint3 σ₁ σ₂ τ₁
  have hint1 : ∀ σ₁ : Equiv.Perm (Fin n),
      Integrable (fun ω => ∑ σ₂ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n),
        ∑ τ₂ : Equiv.Perm (Fin n), term σ₁ σ₂ τ₁ τ₂ ω) P :=
    fun σ₁ => integrable_finsetSum _ fun σ₂ _ => hint2 σ₁ σ₂
  have hterm_int : ∀ σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n),
      ∫ ω, term σ₁ σ₂ τ₁ τ₂ ω ∂P =
        ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
          ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
          ∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
            ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
              if (∀ i j : Fin n,
                  hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
                  hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0))
              then ∏ i : Fin n,
                (rowMomentWeight (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2)
                  (‖complexMoment D 2 0‖ ^ 2) (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i) : ℂ)
              else 0 := by
    intro σ₁ σ₂ τ₁ τ₂
    dsimp only [term]
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun b₁ _ =>
      integrable_finsetSum _ fun b₂ _ => hint_if σ₁ σ₂ τ₁ τ₂ b₁ b₂]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [integral_finsetSum _ fun b₂ _ => hint_if σ₁ σ₂ τ₁ τ₂ b₁ b₂]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    split_ifs
    · exact integral_rowQuadProd h σ₁ σ₂ τ₁ τ₂
    · simp
  rw [integral_finsetSum _ fun σ₁ _ => hint1 σ₁]
  calc (∑ σ₁ : Equiv.Perm (Fin n),
          ∫ ω, ∑ σ₂ : Equiv.Perm (Fin n), ∑ τ₁ : Equiv.Perm (Fin n),
            ∑ τ₂ : Equiv.Perm (Fin n), term σ₁ σ₂ τ₁ τ₂ ω ∂P)
      = ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            ∫ ω, term σ₁ σ₂ τ₁ τ₂ ω ∂P := by
        refine Finset.sum_congr rfl fun σ₁ _ => ?_
        rw [integral_finsetSum _ fun σ₂ _ => hint2 σ₁ σ₂]
        refine Finset.sum_congr rfl fun σ₂ _ => ?_
        rw [integral_finsetSum _ fun τ₁ _ => hint3 σ₁ σ₂ τ₁]
        refine Finset.sum_congr rfl fun τ₁ _ => ?_
        exact integral_finsetSum _ fun τ₂ _ => hint4 σ₁ σ₂ τ₁ τ₂
    _ = ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          ∑ τ₁ : Equiv.Perm (Fin n), ∑ τ₂ : Equiv.Perm (Fin n),
            ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
              ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (τ₁ * τ₂⁻¹)) *
              ∑ b₁ : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
                ∑ b₂ : (τ₁ * τ₂⁻¹).cycleFactorsFinset → Bool,
                  if (∀ i j : Fin n,
                      hatConfigOfPermPair σ₁ σ₂ b₁ i j = (1, 0) ↔
                      hatConfigOfPermPair τ₁ τ₂ b₂ i j = (1, 0))
                  then ∏ i : Fin n,
                    (rowMomentWeight (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2)
                      (‖complexMoment D 2 0‖ ^ 2) (σ₁ i) (σ₂ i) (τ₁ i) (τ₂ i) : ℂ)
                  else 0 := by
        refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ =>
          Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ =>
            hterm_int σ₁ σ₂ τ₁ τ₂
    _ = (psiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 1
          (‖complexMoment D 2 0‖ ^ 2) : ℂ) :=
        sum_perm_four_zb2_weight_eq_psiFun_one_complex n _ _ _

/-- Exact second moment of $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$ for i.i.d.
zero-mean complex random matrices with $|\mu_{2,0}| < \mu_{1,1}$:
$\mathbb{E}[Z^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))] =
\psi_n(\mu_{2,2}, \mu_{1,1}^2, 2, |\mu_{2,0}|^2)$. -/
theorem thm_double_cover_complex_Z {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Measure ℂ} {n : ℕ} {θ : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsIIDComplexMatrix P D θ) :
    ∫ ω, (denfgPartitionSumReal (θ ω)) ^ 2 ∂P =
      psiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 2
        (‖complexMoment D 2 0‖ ^ 2) :=
  thm_double_cover_complex_base_Z h.1

/-- Exact second moment of $Z_{\mathrm{B},2}(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$
for i.i.d. zero-mean complex random matrices with $|\mu_{2,0}| < \mu_{1,1}$:
$\mathbb{E}[Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))] =
\psi_n(\mu_{2,2}, \mu_{1,1}^2, 1, |\mu_{2,0}|^2)$. -/
theorem thm_double_cover_complex_ZB2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Measure ℂ} {n : ℕ} {θ : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsIIDComplexMatrix P D θ) :
    ∫ ω, (denfgBethe2PartitionSum (θ ω)) ^ 2 ∂P =
      psiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 1
        (‖complexMoment D 2 0‖ ^ 2) :=
  thm_double_cover_complex_base_ZB2 h.1

/-- Exact second moment of $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$ in the
constant-argument regime $|\mu_{2,0}| = \mu_{1,1} > 0$:
$\mathbb{E}[Z^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))] =
\Psi_n(\mu_{2,2}, \mu_{1,1}^2, 3)$. -/
theorem appxJ_double_cover_complex_equal_Z {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Measure ℂ} {n : ℕ} {θ : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsIIDConstArgComplexMatrix P D θ) :
    ∫ ω, (denfgPartitionSumReal (θ ω)) ^ 2 ∂P =
      PsiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 3 := by
  rw [thm_double_cover_complex_base_Z h.1, h.2.1, psiFun_eq_PsiFun_add_one]
  norm_num

/-- Exact second moment of $Z_{\mathrm{B},2}(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$
in the constant-argument regime $|\mu_{2,0}| = \mu_{1,1} > 0$:
$\mathbb{E}[Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))] =
\Psi_n(\mu_{2,2}, \mu_{1,1}^2, 2)$. -/
theorem appxJ_double_cover_complex_equal_ZB2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Measure ℂ} {n : ℕ} {θ : Ω → Matrix (Fin n) (Fin n) ℂ}
    (h : IsIIDConstArgComplexMatrix P D θ) :
    ∫ ω, (denfgBethe2PartitionSum (θ ω)) ^ 2 ∂P =
      PsiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 2 := by
  rw [thm_double_cover_complex_base_ZB2 h.1, h.2.1, psiFun_eq_PsiFun_add_one]
  norm_num

/-! ### Asymptotics: Corollary 4 and Appendix J -/

/-- Asymptotic square-root second-moment ratio for i.i.d. zero-mean complex random matrices
with $|\mu_{2,0}| < \mu_{1,1}$:
$\sqrt{\mathbb{E}[Z^2] / \mathbb{E}[Z_{\mathrm{B},2}^2]} \sim \sqrt{(n + 1 + C) / e}$. -/
theorem cor_double_cover_complex {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (D : Measure ℂ)
    (θ : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ n, IsIIDComplexMatrix (P n) D (θ n)) :
    Asymptotics.IsEquivalent atTop
      (fun n => Real.sqrt
        ((∫ ω, (denfgPartitionSumReal (θ n ω)) ^ 2 ∂P n) /
          (∫ ω, (denfgBethe2PartitionSum (θ n ω)) ^ 2 ∂P n)))
      (fun n => Real.sqrt
        (((n : ℝ) + 1 + corComplexConst (complexMoment D 2 2).re
          ((complexMoment D 1 1).re ^ 2) (‖complexMoment D 2 0‖ ^ 2)) / Real.exp 1)) := by
  have hlt : ‖complexMoment D 2 0‖ < (complexMoment D 1 1).re := (h 0).2
  have hc : 0 ≤ ‖complexMoment D 2 0‖ ^ 2 := sq_nonneg _
  have hcb : ‖complexMoment D 2 0‖ ^ 2 < (complexMoment D 1 1).re ^ 2 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  have hfun : (fun n => Real.sqrt
        ((∫ ω, (denfgPartitionSumReal (θ n ω)) ^ 2 ∂P n) /
          (∫ ω, (denfgBethe2PartitionSum (θ n ω)) ^ 2 ∂P n))) =
      fun n => Real.sqrt
        (psiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 2
            (‖complexMoment D 2 0‖ ^ 2) /
          psiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 1
            (‖complexMoment D 2 0‖ ^ 2)) := by
    funext n
    rw [thm_double_cover_complex_Z (h n), thm_double_cover_complex_ZB2 (h n)]
  rw [hfun]
  exact psiFun_sqrt_ratio_isEquivalent hc hcb

/-- Asymptotic square-root second-moment ratio in the constant-argument regime
$|\mu_{2,0}| = \mu_{1,1} > 0$. -/
theorem appxJ_double_cover_complex_equal_asymp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (D : Measure ℂ)
    (θ : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ n, IsIIDConstArgComplexMatrix (P n) D (θ n)) :
    Asymptotics.IsEquivalent atTop
      (fun n => Real.sqrt
        ((∫ ω, (denfgPartitionSumReal (θ n ω)) ^ 2 ∂P n) /
          (∫ ω, (denfgBethe2PartitionSum (θ n ω)) ^ 2 ∂P n)))
      (fun n => Real.sqrt ((1 / Real.exp 1) *
        ((((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 -
            ((complexMoment D 2 2).re - 3 * (complexMoment D 1 1).re ^ 2) * ((n : ℝ) + 1) /
              ((complexMoment D 1 1).re ^ 2) +
            ((complexMoment D 2 2).re - 3 * (complexMoment D 1 1).re ^ 2) ^ 2 /
              (2 * ((complexMoment D 1 1).re ^ 2) ^ 2)) /
          (((n : ℝ) + 1) -
            ((complexMoment D 2 2).re - 2 * (complexMoment D 1 1).re ^ 2) /
              ((complexMoment D 1 1).re ^ 2))))) := by
  have hb : 0 < (complexMoment D 1 1).re ^ 2 := sq_pos_of_pos (h 0).2.2
  have hfun : (fun n => Real.sqrt
        ((∫ ω, (denfgPartitionSumReal (θ n ω)) ^ 2 ∂P n) /
          (∫ ω, (denfgBethe2PartitionSum (θ n ω)) ^ 2 ∂P n))) =
      fun n => Real.sqrt
        (PsiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 3 /
          PsiFun n (complexMoment D 2 2).re ((complexMoment D 1 1).re ^ 2) 2) := by
    funext n
    rw [appxJ_double_cover_complex_equal_Z (h n), appxJ_double_cover_complex_equal_ZB2 (h n)]
  rw [hfun]
  exact PsiFun_three_two_sqrt_ratio_isEquivalent hb

/-! ### Non-Vacuity Witnesses and Standard Complex Gaussian Specialization -/

private lemma isIIDComplexMatrixBase_pi {D : Measure ℂ} [IsProbabilityMeasure D]
    (h10 : complexMoment D 1 0 = 0)
    (h4 : Integrable (fun z : ℂ => z ^ 2 * (star z) ^ 2) D) (n : ℕ) :
    IsIIDComplexMatrixBase (Measure.pi (fun _ : Fin n × Fin n => D)) D
      (fun (ω : Fin n × Fin n → ℂ) => Matrix.of fun i j => ω (i, j)) := by
  rw [isIIDComplexMatrixBase_def]
  refine ⟨inferInstance, inferInstance, fun p => measurable_pi_apply p, ?_, ?_, h10, h4⟩
  · simpa using (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n × Fin n => D)
      (X := fun _ => id) (fun _ => aemeasurable_id))
  · intro i j
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n × Fin n => D) (i, j)).map_eq

/-- Product-measure standard complex Gaussian matrices satisfy `IsIIDComplexMatrix` for every
dimension `n`. -/
theorem isIIDComplexMatrix_stdComplexGaussian (n : ℕ) :
    IsIIDComplexMatrix (Measure.pi (fun _ : Fin n × Fin n => sectorDistribution Real.pi))
      (sectorDistribution Real.pi)
      (fun (ω : Fin n × Fin n → ℂ) => Matrix.of fun i j => ω (i, j)) := by
  have : IsProbabilityMeasure (sectorDistribution Real.pi) :=
    sectorDistribution_pi_isProbabilityMeasure
  refine ⟨isIIDComplexMatrixBase_pi sectorDistribution_pi_moment_1_0
      (sectorDistribution_pi_integrable_pow_mul_conj 2 2) n,
    sectorDistribution_pi_norm_moment_2_0_lt_moment_1_1⟩

/-- Non-vacuity witness for `IsIIDComplexMatrix` via i.i.d. standard complex Gaussian entries. -/
theorem exists_iidComplexMatrix_witness (n : ℕ) :
    ∃ (P : Measure (Fin n × Fin n → ℂ)) (D : Measure ℂ)
      (θ : (Fin n × Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ),
      IsIIDComplexMatrix P D θ :=
  ⟨Measure.pi (fun _ : Fin n × Fin n => sectorDistribution Real.pi),
    sectorDistribution Real.pi,
    fun ω => Matrix.of fun i j => ω (i, j),
    isIIDComplexMatrix_stdComplexGaussian n⟩

/-- Standard complex Gaussian specialization of the square-root ratio asymptotics for any sequence
of i.i.d. standard complex Gaussian random matrices:
$\sqrt{\mathbb{E}[Z^2] / \mathbb{E}[Z_{\mathrm{B},2}^2]} \sim \sqrt{(n + 1) / e}$. -/
theorem cor_double_cover_complex_of_stdGaussian {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n))
    (θ : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ n, IsIIDComplexMatrix (P n) (sectorDistribution Real.pi) (θ n)) :
    Asymptotics.IsEquivalent atTop
      (fun n => Real.sqrt
        ((∫ ω, (denfgPartitionSumReal (θ n ω)) ^ 2 ∂P n) /
          (∫ ω, (denfgBethe2PartitionSum (θ n ω)) ^ 2 ∂P n)))
      (fun n => Real.sqrt (((n : ℝ) + 1) / Real.exp 1)) := by
  have hcor := cor_double_cover_complex P (sectorDistribution Real.pi) θ h
  rw [sectorDistribution_pi_moment_2_2, sectorDistribution_pi_moment_1_1,
    sectorDistribution_pi_moment_2_0] at hcor
  simpa [corComplexConst_stdComplexGaussian] using hcor

/-- Unconditional standard complex Gaussian specialization on the canonical product probability
space: $\sqrt{\mathbb{E}[Z^2] / \mathbb{E}[Z_{\mathrm{B},2}^2]} \sim \sqrt{(n + 1) / e}$. -/
theorem cor_double_cover_complex_stdGaussian :
    Asymptotics.IsEquivalent atTop
      (fun n => Real.sqrt
        ((∫ ω, (denfgPartitionSumReal (Matrix.of fun i j => ω (i, j))) ^ 2
            ∂Measure.pi (fun _ : Fin n × Fin n => sectorDistribution Real.pi)) /
          (∫ ω, (denfgBethe2PartitionSum (Matrix.of fun i j => ω (i, j))) ^ 2
            ∂Measure.pi (fun _ : Fin n × Fin n => sectorDistribution Real.pi))))
      (fun n => Real.sqrt (((n : ℝ) + 1) / Real.exp 1)) :=
  cor_double_cover_complex_of_stdGaussian
    (fun n => Measure.pi (fun _ : Fin n × Fin n => sectorDistribution Real.pi))
    (fun _ ω => Matrix.of fun i j => ω (i, j))
    isIIDComplexMatrix_stdComplexGaussian

/-- Product-measure complex Rademacher matrices satisfy `IsIIDConstArgComplexMatrix` for every
dimension `n`. -/
theorem isIIDConstArgComplexMatrix_rademacher (n : ℕ) :
    IsIIDConstArgComplexMatrix (Measure.pi (fun _ : Fin n × Fin n => rademacherComplex))
      rademacherComplex
      (fun (ω : Fin n × Fin n → ℂ) => Matrix.of fun i j => ω (i, j)) := by
  have : IsProbabilityMeasure rademacherComplex := rademacherComplex_isProbabilityMeasure
  refine ⟨isIIDComplexMatrixBase_pi rademacherComplex_moment_1_0
      (rademacherComplex_integrable_pow_mul_conj 2 2) n,
    rademacherComplex_norm_moment_2_0_eq_moment_1_1⟩

/-- Non-vacuity witness for `IsIIDConstArgComplexMatrix` via i.i.d. complex Rademacher
entries. -/
theorem exists_iidConstArgComplexMatrix_witness (n : ℕ) :
    ∃ (P : Measure (Fin n × Fin n → ℂ)) (D : Measure ℂ)
      (θ : (Fin n × Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ),
      IsIIDConstArgComplexMatrix P D θ :=
  ⟨Measure.pi (fun _ : Fin n × Fin n => rademacherComplex),
    rademacherComplex,
    fun ω => Matrix.of fun i j => ω (i, j),
    isIIDConstArgComplexMatrix_rademacher n⟩

end

end Papers.arxiv_2601_18232
