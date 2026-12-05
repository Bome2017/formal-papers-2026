module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.BicomplexContCoherentStates
public import Papers.arxiv_2602_23764.BicomplexFoxWrightReductions

import Papers.arxiv_2602_23764.FoxHKernelDiscrepancies
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bicomplex Coherent-State Corollary 2, Discrepancy Counterexamples, and Non-Vacuity

Formalizes Corollary 2, discrepancy counterexamples, and joint non-vacuity from
Section 4 of Bera, Das, and Banerjee (`arXiv:2602.23764v1`, `main.tex` lines 573, 623–627,
660–666) on `Multicomplex ℝ 2` (`Bicomplex`) and `Multicomplex.multiperplex ℝ 2` (`Hyperbolic`)
under standard Lean axioms:

- Corollary 2 reduction of $\mathcal{N}_b^{(m,n)}$ to ${}_mF_n$ and of
  `bicomplexFoxWrightDiscreteWeight` to `bicomplexHypergeometric` times `Real.meijerG`.
- Counterexamples for `main.tex` lines 573/623 (`(0, 2π)` angular domain vs `ℝ`) and line 663
  (missing Gamma ratio in Corollary 2).
- Joint non-scalar non-vacuity (`bicomplex_coherent_states_joint_nonvacuity`).

## Source correspondence & discrepancies
- `main.tex`: lines 573, 623–627, 660–666.
- Lines 573 and 623 print $0 < \theta_1, \theta_2 < 2\pi$ (plus $\sum_{p=0}^2$ index typo at lines
  623/627) instead of $\theta_1, \theta_2 \in \mathbb{R}$
  (`bicomplex_cont_resolution_of_unity_printed_angular_ne_witness`).
- Line 663 omits $\frac{\prod \Gamma_b(\mu_i)}{\prod \Gamma_b(\nu_j)}$ in Corollary 2
  (`corollary2_printed_weight_vacuum_integral_ne_one`).
-/

public section
noncomputable section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators Nat ComplexOrder ENNReal

namespace Papers.arxiv_2602_23764

private lemma gamma_ne0'' {x : ℝ} (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
private abbrev hpM''' {m : ℕ} (p : Fin 2) (M : Fin m → Hyperbolic) : Fin m → ℝ :=
  fun i ↦ hyperbolicProj p (M i)
private lemma posProj''' {X : Hyperbolic} (hX : IsPosHyperbolic X) (p : Fin 2) :
    0 < hyperbolicProj p X := by
  fin_cases p <;> [exact ((isPosHyperbolic_iff X).mp hX).1;
    exact ((isPosHyperbolic_iff X).mp hX).2]
private lemma posP''' {k : ℕ} {v : Fin k → Hyperbolic} (hv : ∀ i, IsPosHyperbolic (v i))
    (p : Fin 2) : ∀ i, 0 < hyperbolicProj p (v i) := fun i ↦ posProj''' (hv i) p
private lemma upsilon_gt_neg_one_self''' {m : ℕ} (M : Fin m → Hyperbolic) :
    (-1 : Hyperbolic) <_h bicomplexUpsilon M M := by
  rw [hyperbolicStrictLt_iff]; simp only [map_neg, map_one, hyperbolicProj_bicomplexUpsilon]
  have h0 (A : Fin m → ℝ) : foxWrightUpsilon A A = 0 := by rw [foxWrightUpsilon_def, sub_self]
  rw [h0, h0]; norm_num

/-! ### 1. Corollary 2, Errata Counterexamples, and Joint Non-Vacuity -/

/-- **Corollary 2, Normalization Reduction**: setting $M_i = N_j = 1$ reduces
$\mathcal{N}_b^{(m,n)}(W)$ to ${}_mF_n(\mu; \nu; W)$. -/
theorem bicomplexFoxWrightNormFactor_eq_hypergeometric_of_one {m n : ℕ} {μ : Fin m → Bicomplex}
    {ν : Fin n → Bicomplex} (hμ : ∀ i, BicomplexGammaNonPole (μ i))
    (hν : ∀ j, BicomplexGammaNonPole (ν j)) (W : Bicomplex) :
    bicomplexFoxWrightNormFactor μ (fun _ ↦ 1) ν (fun _ ↦ 1) W =
      bicomplexHypergeometric μ ν W := by
  have hgp {k : ℕ} {v : Fin k → Bicomplex} (hv : ∀ i, BicomplexGammaNonPole (v i)) (p : Fin 2) :
      (∏ i : Fin k, Complex.Gamma (bicomplexProj p (v i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      rw [← bicomplexProj_gamma]
      exact (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 _).mp
        ((isUnit_bicomplexGamma_iff (v i)).1.mpr (hv i)) p
  have hcan : bicomplexDiv (∏ j : Fin n, bicomplexGamma (ν j)) (∏ i : Fin m, bicomplexGamma (μ i))
      * bicomplexDiv (∏ i : Fin m, bicomplexGamma (μ i)) (∏ j : Fin n, bicomplexGamma (ν j)) =
      1 := by
    apply bicomplex_ext <;>
      · simp only [map_mul, bicomplexProj_div, map_prod, bicomplexProj_gamma, map_one]
        field_simp [hgp hμ _, hgp hν _]
  rw [bicomplexFoxWrightNormFactor_def,
    (bicomplexFoxWright_eq_hypergeometric_of_one hμ hν W).1, ← mul_assoc, hcan, one_mul]
/-- **Corollary 2 (`\label{cr1}`, repaired `\label{eq:c4sf}` weight)**: setting $M_i = N_j = 1$
in `bicomplexFoxWrightDiscreteWeight` yields
$\frac{\prod_i \Gamma_b(\mu_i)}{\prod_j \Gamma_b(\nu_j)} {}_mF_n(\mu; \nu; |Z|_h^2)
\sum_{p=1}^2 G_{m, n+1}^{n+1, 0}(|z_p|^2 \mid \mu_p - 1; 0, \nu_p - 1) e_p$. -/
theorem bicomplexFoxWrightDiscreteWeight_eq_hypergeometric_meijerG {m n : ℕ}
    {μ : Fin m → Hyperbolic} {ν : Fin n → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon (fun _ : Fin m ↦ (1 : Hyperbolic))
      (fun _ : Fin n ↦ (1 : Hyperbolic))) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    bicomplexFoxWrightDiscreteWeight μB (fun _ ↦ 1) νB (fun _ ↦ 1) r₁ r₂ =
      bicomplexDiv (∏ i : Fin m, bicomplexGamma (μB i)) (∏ j : Fin n, bicomplexGamma (νB j)) *
        bicomplexHypergeometric μB νB (hyperbolicOfIdem r₁ r₂ : Bicomplex) *
        (hyperbolicOfIdem
          (Real.meijerG (n + 1) 0 (fun i ↦ hyperbolicProj 0 (μ i) - 1)
            (Fin.cons 0 fun j ↦ hyperbolicProj 0 (ν j) - 1) r₁)
          (Real.meijerG (n + 1) 0 (fun i ↦ hyperbolicProj 1 (μ i) - 1)
            (Fin.cons 0 fun j ↦ hyperbolicProj 1 (ν j) - 1) r₂) : Bicomplex) := by
  intro μB νB
  have hΔ (p : Fin 2) :
      0 < foxWrightDelta (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) := by
    have h := hΥ
    simp only [hyperbolicStrictLt_iff, map_neg, map_one, hyperbolicProj_bicomplexUpsilon] at h
    rw [foxWrightDelta_pos_iff]
    fin_cases p <;> [simpa using h.1; simpa using h.2]
  have hp (p : Fin 2) (r : ℝ) (hr : 0 < r) :
      (foxWrightDiscreteWeight (hpM''' p μ) (fun _ ↦ 1) (hpM''' p ν) (fun _ ↦ 1) r : ℂ) =
      ((∏ i : Fin m, Complex.Gamma (hyperbolicProj p (μ i) : ℂ)) /
        (∏ j : Fin n, Complex.Gamma (hyperbolicProj p (ν j) : ℂ))) *
        Hypergeometric.generalized (fun i ↦ (hyperbolicProj p (μ i) : ℂ))
          (fun j ↦ (hyperbolicProj p (ν j) : ℂ)) (r : ℂ) *
        (Real.meijerG (n + 1) 0 (fun i ↦ hyperbolicProj p (μ i) - 1)
          (Fin.cons 0 fun j ↦ hyperbolicProj p (ν j) - 1) r : ℂ) := by
    have hred := foxWrightDiscreteWeight_eq_hypergeometric_meijerG (posP''' hμ p) (posP''' hν p)
      (hΔ p) hr
    simpa [Hypergeometric.generalized_def, Hypergeometric.generalizedCoeff_def] using hred
  have hw0 :
      bicomplexProj 0 (bicomplexFoxWrightDiscreteWeight μB (fun _ ↦ 1) νB (fun _ ↦ 1) r₁ r₂) =
      bicomplexProj 0 (bicomplexDiv (∏ i : Fin m, bicomplexGamma (μB i))
        (∏ j : Fin n, bicomplexGamma (νB j)) *
        bicomplexHypergeometric μB νB (hyperbolicOfIdem r₁ r₂ : Bicomplex) *
        (hyperbolicOfIdem
          (Real.meijerG (n + 1) 0 (fun i ↦ hyperbolicProj 0 (μ i) - 1)
            (Fin.cons 0 fun j ↦ hyperbolicProj 0 (ν j) - 1) r₁)
          (Real.meijerG (n + 1) 0 (fun i ↦ hyperbolicProj 1 (μ i) - 1)
            (Fin.cons 0 fun j ↦ hyperbolicProj 1 (ν j) - 1) r₂) : Bicomplex)) := by
    simp only [bicomplexProj_discreteWeight, ↓reduceIte, map_mul, map_one, bicomplexProj_div,
      map_prod, bicomplexProj_gamma, bicomplexProj_hypergeometric, coe_hyperbolicOfIdem,
      bicomplexProj_zero_ofIdem, μB, νB,
      fun i ↦ (Multicomplex.projPerplex_real_coe 1 0 (μ i)).symm,
      fun j ↦ (Multicomplex.projPerplex_real_coe 1 0 (ν j)).symm, Complex.ofReal_re]
    exact hp 0 r₁ hr₁
  have hw1 :
      bicomplexProj 1 (bicomplexFoxWrightDiscreteWeight μB (fun _ ↦ 1) νB (fun _ ↦ 1) r₁ r₂) =
      bicomplexProj 1 (bicomplexDiv (∏ i : Fin m, bicomplexGamma (μB i))
        (∏ j : Fin n, bicomplexGamma (νB j)) *
        bicomplexHypergeometric μB νB (hyperbolicOfIdem r₁ r₂ : Bicomplex) *
        (hyperbolicOfIdem
          (Real.meijerG (n + 1) 0 (fun i ↦ hyperbolicProj 0 (μ i) - 1)
            (Fin.cons 0 fun j ↦ hyperbolicProj 0 (ν j) - 1) r₁)
          (Real.meijerG (n + 1) 0 (fun i ↦ hyperbolicProj 1 (μ i) - 1)
            (Fin.cons 0 fun j ↦ hyperbolicProj 1 (ν j) - 1) r₂) : Bicomplex)) := by
    simp only [bicomplexProj_discreteWeight, one_ne_zero, ↓reduceIte, map_mul, map_one,
      bicomplexProj_div, map_prod, bicomplexProj_gamma, bicomplexProj_hypergeometric,
      coe_hyperbolicOfIdem, bicomplexProj_one_ofIdem, μB, νB,
      fun i ↦ (Multicomplex.projPerplex_real_coe 1 1 (μ i)).symm,
      fun j ↦ (Multicomplex.projPerplex_real_coe 1 1 (ν j)).symm, Complex.ofReal_re]
    exact hp 1 r₂ hr₂
  exact bicomplex_ext hw0 hw1
private lemma vacuum_integral_scale_proj (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic)
    {f g : ℝ → ℝ → Bicomplex} (hf : ∀ r₁ r₂, 0 < r₁ → 0 < r₂ →
      bicomplexProj p (f r₁ r₂) = 2 * bicomplexProj p (g r₁ r₂))
    {r₁ r₂ : ℝ → ℝ} (hr₁ : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < r₁ s)
    (hr₂ : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < r₂ s) (z : ℝ → ℝ → Bicomplex) :
    (∫ s : ℝ in Set.Ioi 0, ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj p
      (bicomplexInner (bicomplexFockState 0) (bicomplexFoxWrightCoherentState μ M ν N (z s θ)) *
        bicomplexInner (bicomplexFoxWrightCoherentState μ M ν N (z s θ)) (bicomplexFockState 0) *
        ((1 / (2 * Real.pi : ℂ)) • f (r₁ s) (r₂ s)))) =
    (2 : ℂ) * ∫ s : ℝ in Set.Ioi 0, ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj p
      (bicomplexInner (bicomplexFockState 0) (bicomplexFoxWrightCoherentState μ M ν N (z s θ)) *
        bicomplexInner (bicomplexFoxWrightCoherentState μ M ν N (z s θ)) (bicomplexFockState 0) *
        ((1 / (2 * Real.pi : ℂ)) • g (r₁ s) (r₂ s))) := by
  have hc : ∀ s ∈ Set.Ioi (0 : ℝ),
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj p (bicomplexInner (bicomplexFockState 0)
          (bicomplexFoxWrightCoherentState μ M ν N (z s θ)) * bicomplexInner
          (bicomplexFoxWrightCoherentState μ M ν N (z s θ)) (bicomplexFockState 0) *
          ((1 / (2 * Real.pi : ℂ)) • f (r₁ s) (r₂ s)))) =
      (2 : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj p (bicomplexInner
          (bicomplexFockState 0) (bicomplexFoxWrightCoherentState μ M ν N (z s θ)) *
          bicomplexInner (bicomplexFoxWrightCoherentState μ M ν N (z s θ))
            (bicomplexFockState 0) * ((1 / (2 * Real.pi : ℂ)) • g (r₁ s) (r₂ s))) := by
    intro s hs; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [map_mul, map_smul, hf _ _ (hr₁ s hs) (hr₂ s hs), smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_const_mul]
/-- **Counterexample to Corollary 2 Printed Measure (`main.tex` line 663)**: at $m = n = 1$,
$\mu_1 = 2, \nu_1 = 3, M_1 = N_1 = 1$, all standing hypotheses hold ($\Upsilon = 0 >_h -1$), yet
the printed weight ${}_1F_1(2; 3; |Z|_h^2) \sum_{p=1}^2 G_{1,2}^{2,0}(|z_p|^2 \mid 1; 0, 2) e_p$
(omitting $\Gamma_b(2)/\Gamma_b(3) = 1/2$) gives vacuum integral `ofIdem 2 2 ≠ 1`, while the
repaired weight gives `1`. -/
theorem corollary2_printed_weight_vacuum_integral_ne_one :
    let μ : Fin 1 → Hyperbolic := ![hyperbolicOfIdem 2 2]
    let ν : Fin 1 → Hyperbolic := ![hyperbolicOfIdem 3 3]
    let M : Fin 1 → Hyperbolic := ![1]
    let N : Fin 1 → Hyperbolic := ![1]
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    let printedWeight : ℝ → ℝ → Bicomplex := fun r₁ r₂ ↦
      bicomplexHypergeometric μB νB (hyperbolicOfIdem r₁ r₂ : Bicomplex) *
        (hyperbolicOfIdem
          (Real.meijerG 2 0 (fun i ↦ hyperbolicProj 0 (μ i) - 1)
            (Fin.cons 0 fun j ↦ hyperbolicProj 0 (ν j) - 1) r₁)
          (Real.meijerG 2 0 (fun i ↦ hyperbolicProj 1 (μ i) - 1)
            (Fin.cons 0 fun j ↦ hyperbolicProj 1 (ν j) - 1) r₂) : Bicomplex)
    (∀ i, IsPosHyperbolic (μ i)) ∧ (∀ j, IsPosHyperbolic (ν j)) ∧
      (∀ i, IsPosHyperbolic (M i)) ∧ (∀ j, IsPosHyperbolic (N j)) ∧
      ((-1 : Hyperbolic) <_h bicomplexUpsilon M N) ∧
      ofIdem
        (∫ r₁ : ℝ in Set.Ioi 0, ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 0
          (bicomplexInner (bicomplexFockState 0)
            (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar r₁ 1 θ₁ 0)) *
            bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar r₁ 1 θ₁ 0))
              (bicomplexFockState 0) *
            ((1 / (2 * Real.pi : ℂ)) • bicomplexFoxWrightDiscreteWeight μB M νB N r₁ 1)))
        (∫ r₂ : ℝ in Set.Ioi 0, ∫ θ₂ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 1
          (bicomplexInner (bicomplexFockState 0)
            (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar 1 r₂ 0 θ₂)) *
            bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar 1 r₂ 0 θ₂))
              (bicomplexFockState 0) *
            ((1 / (2 * Real.pi : ℂ)) • bicomplexFoxWrightDiscreteWeight μB M νB N 1 r₂))) = 1 ∧
      ofIdem
        (∫ r₁ : ℝ in Set.Ioi 0, ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 0
          (bicomplexInner (bicomplexFockState 0)
            (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar r₁ 1 θ₁ 0)) *
            bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar r₁ 1 θ₁ 0))
              (bicomplexFockState 0) * ((1 / (2 * Real.pi : ℂ)) • printedWeight r₁ 1)))
        (∫ r₂ : ℝ in Set.Ioi 0, ∫ θ₂ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 1
          (bicomplexInner (bicomplexFockState 0)
            (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar 1 r₂ 0 θ₂)) *
            bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar 1 r₂ 0 θ₂))
              (bicomplexFockState 0) * ((1 / (2 * Real.pi : ℂ)) • printedWeight 1 r₂))) =
        ofIdem 2 2 ∧
      ofIdem (2 : ℂ) 2 ≠ 1 := by
  intro μ ν M N μB νB printedWeight
  have hμ : ∀ i : Fin 1, IsPosHyperbolic (μ i) := fun i ↦ by fin_cases i; simp [μ]
  have hν : ∀ j : Fin 1, IsPosHyperbolic (ν j) := fun j ↦ by fin_cases j; simp [ν]
  have h1 : ∀ i : Fin 1, IsPosHyperbolic (M i) := fun i ↦ by fin_cases i; simp [M]
  have hM1 : M = fun _ ↦ (1 : Hyperbolic) := funext fun i ↦ by fin_cases i; rfl
  have hN1 : N = fun _ ↦ (1 : Hyperbolic) := funext fun j ↦ by fin_cases j; rfl
  have hΥ1 := upsilon_gt_neg_one_self''' (fun _ : Fin 1 ↦ (1 : Hyperbolic))
  have hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N := by rw [hM1, hN1]; exact hΥ1
  have hres := (bicomplex_resolution_of_unity_fock_foxH hμ hν h1 h1 hΥ 0 0 0 0).2 rfl rfl
  simp only [↓reduceIte] at hres
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num
  have hG3 : Complex.Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num
  have hratio : bicomplexDiv (∏ i : Fin 1, bicomplexGamma (μB i))
      (∏ j : Fin 1, bicomplexGamma (νB j)) = ofIdem (1 / 2 : ℂ) (1 / 2) := by
    apply bicomplex_ext <;>
      · simp only [bicomplexProj_div, bicomplexProj_gamma, Fin.prod_univ_one, μB, νB, μ, ν,
          Matrix.cons_val_zero, coe_hyperbolicOfIdem, bicomplexProj_zero_ofIdem,
          bicomplexProj_one_ofIdem]; norm_num [hG2, hG3]
  have hscale (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
      printedWeight r₁ r₂ = ofIdem 2 2 * bicomplexFoxWrightDiscreteWeight μB M νB N r₁ r₂ := by
    have hred := bicomplexFoxWrightDiscreteWeight_eq_hypergeometric_meijerG hμ hν hΥ1 hr₁ hr₂
    have h2 : ofIdem (2 : ℂ) 2 * bicomplexDiv (∏ i : Fin 1, bicomplexGamma (μB i))
        (∏ j : Fin 1, bicomplexGamma (νB j)) = 1 := by
      rw [hratio]; apply bicomplex_ext <;> simp
    change printedWeight r₁ r₂ = _; rw [hM1, hN1]
    change printedWeight r₁ r₂ = ofIdem 2 2 *
      bicomplexFoxWrightDiscreteWeight μB (fun _ ↦ 1) νB (fun _ ↦ 1) r₁ r₂
    dsimp only at hred; rw [hred, ← mul_assoc, ← mul_assoc, h2, one_mul]
  refine ⟨hμ, hν, h1, h1, hΥ, hres, ?_, fun h ↦ by
      have := congrArg (bicomplexProj 0) h; simp at this⟩
  congr 1
  · rw [vacuum_integral_scale_proj (g := bicomplexFoxWrightDiscreteWeight μB M νB N) 0 μB M νB N
        (fun r₁ r₂ h₁ h₂ ↦ by rw [hscale r₁ r₂ h₁ h₂]; simp)
      (fun _ hs ↦ hs) (fun _ _ ↦ zero_lt_one) (fun s θ ↦ bicomplexPolar s 1 θ 0)]
    have h0 := congrArg (bicomplexProj 0) hres
    simp only [bicomplexProj_zero_ofIdem, map_one] at h0; rw [h0, mul_one]
  · rw [vacuum_integral_scale_proj (g := bicomplexFoxWrightDiscreteWeight μB M νB N) 1 μB M νB N
        (fun r₁ r₂ h₁ h₂ ↦ by rw [hscale r₁ r₂ h₁ h₂]; simp)
      (fun _ _ ↦ zero_lt_one) (fun _ hs ↦ hs) (fun s θ ↦ bicomplexPolar 1 s 0 θ)]
    have h1' := congrArg (bicomplexProj 1) hres
    simp only [bicomplexProj_one_ofIdem, map_one] at h1'; rw [h1', mul_one]
/-- **Counterexample to Printed `(0, 2π)` Angular Domain in Bicomplex Continuous Spectrum
(`main.tex` lines 573, 623)**: at $m = n = 1$, $\mu_1 = \nu_1 = M_1 = N_1 = 1$, taking orthogonal
bicomplex states $\Phi = (\phi, 0), \Psi = (\psi, 0) \in \mathcal{H}_b^c$ gives
$\langle \Phi | \Psi \rangle = 0$, whereas integrating $\theta_1, \theta_2$ over $(0, 2\pi)$
instead of $\mathbb{R}$ fails to recover $\langle \Phi | \Psi \rangle$. -/
theorem bicomplex_cont_resolution_of_unity_printed_angular_ne_witness :
    let μ : Fin 1 → Hyperbolic := ![1]
    let M : Fin 1 → Hyperbolic := ![1]
    let ν : Fin 1 → Hyperbolic := ![1]
    let N : Fin 1 → Hyperbolic := ![1]
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    ∃ Φ Ψ : BicomplexContFockSpace,
      (∀ i, IsPosHyperbolic (μ i)) ∧ (∀ j, IsPosHyperbolic (ν j)) ∧
        (∀ i, IsPosHyperbolic (M i)) ∧ (∀ j, IsPosHyperbolic (N j)) ∧
        ((-1 : Hyperbolic) <_h bicomplexUpsilon M N) ∧
        bicomplexContInner Φ Ψ = 0 ∧
        ofIdem
          (∫ r₁ : ℝ in Set.Ioi 0, (∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 0
              (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M νB N r₁ 1 θ₁ 0) *
                bicomplexContInner (bicomplexFoxWrightContLogState μB M νB N r₁ 1 θ₁ 0) Ψ) *
              (1 / (2 * Real.pi : ℂ))) *
            bicomplexProj 0 (bicomplexFoxWrightContWeight μB M νB N r₁ 1))
          (∫ r₂ : ℝ in Set.Ioi 0, (∫ θ₂ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 1
              (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M νB N 1 r₂ 0 θ₂) *
                bicomplexContInner (bicomplexFoxWrightContLogState μB M νB N 1 r₂ 0 θ₂) Ψ) *
              (1 / (2 * Real.pi : ℂ))) *
            bicomplexProj 1 (bicomplexFoxWrightContWeight μB M νB N 1 r₂)) ≠
          bicomplexContInner Φ Ψ := by
  intro μ M ν N μB νB
  obtain ⟨phi, psi, _, _, _, _, _, _, hinner0, hne⟩ :=
    continuous_resolution_of_unity_printed_angular_ne_witness
  have h1 : ∀ i : Fin 1, IsPosHyperbolic (![(1 : Hyperbolic)] i) := fun i ↦ by fin_cases i; simp
  refine ⟨(phi, 0), (psi, 0), h1, h1, h1, h1, upsilon_gt_neg_one_self''' M, ?_, ?_⟩
  · apply bicomplex_ext <;> simp [hinner0]
  · intro heq
    have h0 := congrArg (bicomplexProj 0) heq
    have hM0 : (fun i : Fin 1 ↦ hyperbolicProj 0 (M i)) = ![(1 : ℝ)] := by
      ext i; fin_cases i; simp [M]
    have hN0 : (fun j : Fin 1 ↦ hyperbolicProj 0 (N j)) = ![(1 : ℝ)] := by
      ext j; fin_cases j; simp [N]
    have hμre0 : (fun i : Fin 1 ↦ (bicomplexProj 0 (μB i)).re) = ![(1 : ℝ)] := by
      ext i; fin_cases i; simp [μB, μ]
    have hνre0 : (fun j : Fin 1 ↦ (bicomplexProj 0 (νB j)).re) = ![(1 : ℝ)] := by
      ext j; fin_cases j; simp [νB, ν]
    have hp1C : (fun i : Fin 1 ↦ bicomplexProj 0 (μB i)) = fun i ↦ ((![(1 : ℝ)] i : ℝ) : ℂ) := by
      ext i; fin_cases i; simp [μB, μ]
    have hq1C : (fun j : Fin 1 ↦ bicomplexProj 0 (νB j)) = fun j ↦ ((![(1 : ℝ)] j : ℝ) : ℂ) := by
      ext j; fin_cases j; simp [νB, ν]
    simp only [bicomplexProj_zero_ofIdem, map_mul, bicomplexProj_contInner,
      bicomplexContProj_contLogState, ↓reduceIte, bicomplexContProj_zero,
      bicomplexFoxWrightContWeight_def, hM0, hN0, hμre0, hνre0, hp1C, hq1C] at h0
    exact hne h0
/-- **Joint Intended-Domain Non-Vacuity Theorem**: on a concrete non-scalar genuinely bicomplex
parameter choice at $m = n = 1$ ($\mu_1 = \nu_1 = 2 e_1 + 3 e_2$,
$M_1 = N_1 = \frac{1}{2} e_1 + \frac{3}{4} e_2$, $Z = (1+i)e_1 + (2-i)e_2$), all discrete and
continuous coherent-state theorems hold jointly and unconditionally. -/
theorem bicomplex_coherent_states_joint_nonvacuity (Φ Ψ : BicomplexContFockSpace) :
    let μ : Fin 1 → Hyperbolic := ![hyperbolicOfIdem 2 3]
    let M : Fin 1 → Hyperbolic := ![hyperbolicOfIdem (1 / 2) (3 / 4)]
    let Z : Bicomplex := ofIdem (1 + Complex.I) (2 - Complex.I)
    let μB := fun i ↦ (μ i : Bicomplex)
    (hyperbolicProj 0 (μ 0) ≠ hyperbolicProj 1 (μ 0)) ∧
      (hyperbolicProj 0 (M 0) ≠ hyperbolicProj 1 (M 0)) ∧
      (bicomplexProj 0 Z ≠ bicomplexProj 1 Z) ∧
      (∀ i, IsPosHyperbolic (μ i)) ∧ (∀ i, IsPosHyperbolic (M i)) ∧
      ((-1 : Hyperbolic) <_h bicomplexUpsilon M M) ∧
      (bicomplexInner (bicomplexFoxWrightCoherentState μB M μB M Z)
        (bicomplexFoxWrightCoherentState μB M μB M Z) = 1) ∧
      (bicomplexAnnihilationApply μB M μB M (bicomplexFoxWrightCoherentState μB M μB M Z) =
        Z •_b bicomplexFoxWrightCoherentState μB M μB M Z) ∧
      Continuous (bicomplexFoxWrightCoherentState μB M μB M) ∧
      (bicomplexContInner (bicomplexFoxWrightContState μB M μB M Z)
        (bicomplexFoxWrightContState μB M μB M Z) = 1) ∧
      ContinuousOn (bicomplexFoxWrightContState μB M μB M)
        {W : Bicomplex | ∀ p : Fin 2, 0 < (bicomplexProj p W).re} ∧
      (ofIdem
        (∫ r₁ : ℝ in Set.Ioi 0, (∫ θ₁ : ℝ, bicomplexProj 0
            (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M μB M r₁ 1 θ₁ 0) *
              bicomplexContInner (bicomplexFoxWrightContLogState μB M μB M r₁ 1 θ₁ 0) Ψ) *
            (1 / (2 * Real.pi : ℂ))) *
          bicomplexProj 0 (bicomplexFoxWrightContWeight μB M μB M r₁ 1))
        (∫ r₂ : ℝ in Set.Ioi 0, (∫ θ₂ : ℝ, bicomplexProj 1
            (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M μB M 1 r₂ 0 θ₂) *
              bicomplexContInner (bicomplexFoxWrightContLogState μB M μB M 1 r₂ 0 θ₂) Ψ) *
            (1 / (2 * Real.pi : ℂ))) *
          bicomplexProj 1 (bicomplexFoxWrightContWeight μB M μB M 1 r₂))
        = bicomplexContInner Φ Ψ) := by
  intro μ M Z μB
  have hμ : ∀ i : Fin 1, IsPosHyperbolic (μ i) := fun i ↦ by fin_cases i; simp [μ]
  have hM : ∀ i : Fin 1, IsPosHyperbolic (M i) := fun i ↦ by fin_cases i; simp [M]
  have hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M M := upsilon_gt_neg_one_self''' M
  have hZ : IsUnit Z := by
    rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1]; intro p; fin_cases p <;>
      · intro h; have := congrArg Complex.re h; simp [Z] at this
  have hdisc := bicomplexFoxWrightCoherentState_overlap_norm_continuous hμ hμ hM hM hΥ Z Z
  have hcont := bicomplexContState_overlap_norm_continuous hμ hμ hM hM hΥ hZ hZ
    (fun _ ↦ by simpa using Real.pi_pos)
  refine ⟨by simp [μ], by simp [M]; norm_num, ?_, hμ, hM, hΥ, hdisc.2.2.1,
    bicomplexAnnihilation_coherentState hμ hμ hM hM hΥ Z, hdisc.2.2.2.2, hcont.2.1, hcont.2.2,
    bicomplex_resolution_of_unity_cont_foxH_balanced hμ hM Φ Ψ⟩
  intro h; have := congrArg Complex.re h; simp [Z] at this

end Papers.arxiv_2602_23764
