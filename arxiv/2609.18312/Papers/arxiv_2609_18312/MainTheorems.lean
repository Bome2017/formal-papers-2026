module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "RDT based upper bounds on
the largest average submatrix values", arXiv:2609.18312 (v1), https://arxiv.org/abs/2609.18312.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_18312.LiftedAsymptotics
public import Papers.arxiv_2609_18312.LiftedDualLimit
public import Papers.arxiv_2609_18312.PlainDualLimit

/-!
# End-to-End Random Duality Upper Bounds on Largest Average Submatrix Values

This module synthesizes the finite-dimensional Gaussian comparison inequalities, scalar convex
calculus, high-dimensional proportional-regime limit theorems, and small-submatrix asymptotics
into the end-to-end main theorems and corollaries of `arXiv:2609.18312v1`, together with a
joint non-vacuity witness on an explicit standard Gaussian random-matrix ensemble at
$\beta = 1 / 100$.

## Main declarations

- **Plain RDT proportional-regime synthesis (`Papers.arxiv_2609_18312`)**:
  `plain_rdt_proportional_chain` (Theorems 1 & 3 and Remark 1).
- **Lifted RDT proportional-regime synthesis (`Papers.arxiv_2609_18312`)**:
  `tendsto_sqrt_mul_liftedRandomDual`,
  `limsup_sqrt_mul_expectedMaxAvgSubmatrix_le_liftedRdtBound`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound`,
  `tendsto_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound`,
  `tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_liftedRdtBound_add`,
  `lifted_rdt_proportional_chain` (Theorems 4 & 6 and Remark 1).
- **Square-matrix regime & repaired stationary characterization (`Papers.arxiv_2609_18312`)**:
  `tendsto_sqrt_mul_integral_plainRandomDual_square`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtSquareBound`,
  `tendsto_sqrt_mul_liftedRandomDual_square`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtSquareBound`,
  `tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_liftedRdtSquareBound_add`,
  `isMinOn_liftedDualObjective_one_self_of_isMinOn`,
  `lifted_square_stationary_chain_of_lt_plain` (Corollaries 1 & 3).
- **Small-$\beta$ asymptotics & $\sqrt{2}$ lifting improvement (`Papers.arxiv_2609_18312`)**:
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_lt_two_mul_sqrt_plain`,
  `tendsto_plainRdtSquareBound_div_liftedRdtSquareBound_atZero`,
  `eventually_liftedRdtSquareBound_lt_plainRdtSquareBound_atZero`,
  `eventually_exists_pos_stationary_liftedSquare_atZero` (Corollaries 2 & 4, Section 3.4, and
  Section 4.1).
- **Joint intended-domain non-vacuity witness (`Papers.arxiv_2609_18312`)**:
  `strict_lifting_gaussian_ensemble_witness_one_div_100`.

## Source correspondence

`submatub.tex` (`arXiv:2609.18312v1`):
- `\label{thm:thm1}`, `\label{thm:thm2}`: `plain_rdt_proportional_chain`.
- `\label{cor:cor1}`, `\label{cor:cor1a0}`: `tendsto_sqrt_mul_integral_plainRandomDual_square`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtSquareBound`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_lt_two_mul_sqrt_plain`.
- `\label{sec:strrd}`, `\label{thm:thm6}`:
  `tendsto_sqrt_mul_liftedRandomDual`,
  `limsup_sqrt_mul_expectedMaxAvgSubmatrix_le_liftedRdtBound`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound`,
  `tendsto_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound`,
  `tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_liftedRdtBound_add`,
  `lifted_rdt_proportional_chain`.
- `\label{cor:cor2}`, and line 2125 ($\sqrt{2}$ lifting ratio):
  `tendsto_sqrt_mul_liftedRandomDual_square`,
  `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtSquareBound`,
  `tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_liftedRdtSquareBound_add`,
  `isMinOn_liftedDualObjective_one_self_of_isMinOn`,
  `lifted_square_stationary_chain_of_lt_plain`,
  `tendsto_plainRdtSquareBound_div_liftedRdtSquareBound_atZero`,
  `eventually_liftedRdtSquareBound_lt_plainRdtSquareBound_atZero`,
  `eventually_exists_pos_stationary_liftedSquare_atZero`,
  `strict_lifting_gaussian_ensemble_witness_one_div_100`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_18312

open Matrix ProbabilityTheory Real

/-! ### 1. End-to-End Plain Random Duality -/

/-- General probability-space boundedness and coboundedness under `(· ≤ ·)` of the scaled primal
expectation $\sqrt{n}\,\int \xi_n\,dP_n$ in the proportional regime, ensuring that `limsup` is a
genuine finite real value without filter-totalization artifacts. -/
theorem isBoundedAndCobounded_sqrt_mul_integral_maxAvgSubmatrix
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1) :
    IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) := by
  simp_rw [fun n ↦ integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix (k₁ n) (k₂ n)
    (hA_indep n) (hA_std n)]
  exact ⟨isBoundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂,
    isCoboundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix m k₁ k₂⟩

/-- **Plain Random Duality Proportional-Regime Chain**:
in the proportional regime $m(n)/n \to \alpha$, $k_1(n)/n \to \beta_1$, $k_2(n)/n \to \beta_2$
with $0 < \beta_1 < \alpha$ and $0 < \beta_2 < 1$, for any i.i.d. standard Gaussian matrix sequence
$A_n$ and independent standard Gaussian dual vector sequence $(h_n, g_n)$:
1. $\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le \mathrm{plainRdtBound}\,\alpha\,\beta_1\,
   \beta_2$;
2. $\lim_{n \to \infty} \sqrt{n}\,\mathbb{E}[L_n] = \mathrm{plainRdtBound}\,\alpha\,\beta_1\,
   \beta_2$;
3. the limit equals both $(\beta_1 \beta_2)^{-1/2} \inf_{\nu_1, \nu_2} \omega(\nu_1, \nu_2)$ and
   $(\beta_1 \beta_2)^{-1/2} \omega(\hat{\nu}_1, \hat{\nu}_2)$;
4. $\sqrt{n}\,L_n \to \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2$ in probability and
   $P_n(\sqrt{n}\,\xi_n \ge \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2 + \varepsilon) \to 0$
   for every $\varepsilon > 0$. -/
theorem plain_rdt_proportional_chain
    {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
    {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    {h : ∀ n, Ω' n → Fin (m n) → ℝ} {g : ∀ n, Ω' n → Fin n → ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1)
    (hhg_indep : ∀ n, iIndepFun (Sum.elim (fun i ω' ↦ h n ω' i) (fun j ω' ↦ g n ω' j)) (P' n))
    (hh_std : ∀ n (i : Fin (m n)), (P' n).map (fun ω' ↦ h n ω' i) = gaussianReal 0 1)
    (hg_std : ∀ n (j : Fin n), (P' n).map (fun ω' ↦ g n ω' j) = gaussianReal 0 1) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) atTop ≤
        plainRdtBound α β₁ β₂ ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * ∫ ω', plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') ∂(P' n))
        atTop (𝓝 (plainRdtBound α β₁ β₂)) ∧
      (1 / √(β₁ * β₂)) * sInf (Set.range fun p : ℝ × ℝ ↦ plainDualOmega α β₁ β₂ p.1 p.2) =
        plainRdtBound α β₁ β₂ ∧
      (1 / √(β₁ * β₂)) * plainDualOmega α β₁ β₂ (plainOptNu₁ α β₁) (plainOptNu₂ β₂) =
        plainRdtBound α β₁ β₂ ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ (P' n).real {ω' | ε ≤
          |√(n : ℝ) * plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') -
            plainRdtBound α β₁ β₂|}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | plainRdtBound α β₁ β₂ + ε ≤
          √(n : ℝ) * maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω)}) atTop (𝓝 0)) :=
  ⟨limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtBound hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
      hA_indep hA_std,
    tendsto_sqrt_mul_integral_plainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
      hhg_indep hh_std hg_std,
    mul_sInf_range_plainDualOmega hβ₁ hβ₁α hβ₂ hβ₂1,
    plainDualOmega_plainOptNu hβ₁ hβ₁α hβ₂ hβ₂1,
    fun _ hε ↦ tendsto_measureReal_abs_sqrt_mul_plainRandomDual_sub_plainRdtBound
      hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂ hhg_indep hh_std hg_std hε,
    fun _ hε ↦ tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_plainRdtBound_add
      hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂ hA_indep hA_std hε⟩

/-! ### 2. End-to-End Lifted Random Duality -/

/-- **Unconditional Proportional-Regime Limit of the Lifted Random Dual**:
for $0 < \beta_1 < \alpha$, $0 < \beta_2 < 1$, and $(m(n)/n, k_1(n)/n, k_2(n)/n) \to
(\alpha, \beta_1, \beta_2)$,
$\lim_{n \to \infty} \sqrt{n}\,L^{(2)}_n = \mathrm{liftedRdtBound}\,\alpha\,\beta_1\,\beta_2$. -/
theorem tendsto_sqrt_mul_liftedRandomDual {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * liftedRandomDual (m n) n (k₁ n) (k₂ n))
      atTop (𝓝 (liftedRdtBound α β₁ β₂)) :=
  tendsto_sqrt_mul_liftedRandomDual_of_plain hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
    (tendsto_sqrt_mul_expectedPlainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂)

/-- Asymptotic lifted RDT upper bound on the limit superior of the scaled expected largest average
submatrix: $\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le
\mathrm{liftedRdtBound}\,\alpha\,\beta_1\,\beta_2$. -/
theorem limsup_sqrt_mul_expectedMaxAvgSubmatrix_le_liftedRdtBound {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂)) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * expectedMaxAvgSubmatrix (m n) n (k₁ n) (k₂ n)) atTop ≤
      liftedRdtBound α β₁ β₂ := by
  have hlim := tendsto_sqrt_mul_liftedRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
    (isCoboundedUnder_le_sqrt_mul_expectedMaxAvgSubmatrix m k₁ k₂) hlim.isBoundedUnder_le
  filter_upwards [eventually_submatrix_bounds_of_tendsto hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂]
    with n ⟨_, hk₁_ge, hk₁m, hk₂_ge, hk₂n⟩
  exact mul_le_mul_of_nonneg_left
    (expectedMaxAvgSubmatrix_le_liftedRandomDual hk₁_ge hk₁m.le hk₂_ge hk₂n.le)
    (Real.sqrt_nonneg (n : ℝ))

/-- General probability-space lifted RDT `limsup` upper bound on $\sqrt{n}\,\int \xi_n\,dP_n$ for
sequences of standard Gaussian random matrices. -/
theorem limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) atTop ≤
      liftedRdtBound α β₁ β₂ := by
  simp_rw [fun n ↦ integral_maxAvgSubmatrix_eq_expectedMaxAvgSubmatrix (k₁ n) (k₂ n)
    (hA_indep n) (hA_std n)]
  exact limsup_sqrt_mul_expectedMaxAvgSubmatrix_le_liftedRdtBound hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂

/-- General probability-space lifted RDT limit upper bound whenever $\sqrt{n}\,\int \xi_n\,dP_n$
converges to $L$. -/
theorem tendsto_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ L : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1)
    (hL : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n))
      atTop (𝓝 L)) :
    L ≤ liftedRdtBound α β₁ β₂ := by
  rw [← hL.limsup_eq]
  exact limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
    hA_indep hA_std

/-- High-probability lifted RDT upper bound on $\sqrt{n}\,\xi_n$ in the proportional regime: for
every $\varepsilon > 0$,
$P_n(\sqrt{n}\,\xi_n \ge \mathrm{liftedRdtBound}\,\alpha\,\beta_1\,\beta_2 + \varepsilon) \to 0$. -/
theorem tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_liftedRdtBound_add
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | liftedRdtBound α β₁ β₂ + ε ≤ √(n : ℝ) * maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω)})
      atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-((β₁ * β₂ / 16) * ε ^ 2) * (n : ℝ))) atTop (𝓝 0) := by
    have hc : 0 < (β₁ * β₂ / 16) * ε ^ 2 := by positivity
    have hbot : Tendsto (fun n : ℕ ↦ -((β₁ * β₂ / 16) * ε ^ 2) * (n : ℝ)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).congr
        fun n ↦ by simp [neg_mul]
    exact Real.tendsto_exp_atBot.comp hbot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hlifted := tendsto_sqrt_mul_liftedRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
  filter_upwards [eventually_submatrix_bounds_of_tendsto hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂,
    hlifted.eventually (eventually_le_nhds (by linarith :
      liftedRdtBound α β₁ β₂ < liftedRdtBound α β₁ β₂ + ε / 2)),
    (hk₁.mul hk₂).eventually (eventually_ge_nhds (half_lt_self (mul_pos hβ₁ hβ₂)))]
    with n ⟨hn, hk₁_ge, hk₁m, hk₂_ge, hk₂n⟩ hlifted_le hk_prod_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hprimal_le : √(n : ℝ) * expectedMaxAvgSubmatrix (m n) n (k₁ n) (k₂ n) ≤
      liftedRdtBound α β₁ β₂ + ε / 2 :=
    (mul_le_mul_of_nonneg_left
      (expectedMaxAvgSubmatrix_le_liftedRandomDual hk₁_ge hk₁m.le hk₂_ge hk₂n.le)
      hsn_pos.le).trans hlifted_le
  have hset : {ω | liftedRdtBound α β₁ β₂ + ε ≤
      √(n : ℝ) * maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω)} ⊆
      {ω | ε / (2 * √(n : ℝ)) ≤ maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) -
        expectedMaxAvgSubmatrix (m n) n (k₁ n) (k₂ n)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [div_le_iff₀ (mul_pos two_pos hsn_pos)]; nlinarith
  have hP_ne : P n ≠ 0 := fun h0 ↦ by
    have hm0 := hA_std n ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [h0, Measure.map_zero] at hm0
    have hu := congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) hm0; simp at hu
  have hae : AEMeasurable (fun ω ↦ A n ω ⟨0, by omega⟩ ⟨0, by omega⟩) (P n) := by
    by_contra hnot
    have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot hP_ne
    rw [hA_std n ⟨0, by omega⟩ ⟨0, by omega⟩] at hdir
    let x₀ : ℝ := Classical.ofNonempty
    have hs := congr_arg (fun μ : Measure ℝ ↦ μ {x₀}) hdir
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [measure_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton x₀)] at hs
    exact one_ne_zero hs.symm
  have hprob : IsProbabilityMeasure (P n) := ⟨by
    have hu := congr_arg (fun μ : Measure ℝ ↦ μ Set.univ)
      (hA_std n ⟨0, by omega⟩ ⟨0, by omega⟩)
    rwa [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := gaussianReal 0 1)] at hu⟩
  refine (measureReal_mono hset).trans ((measureReal_sub_expectedMaxAvgSubmatrix_ge_le
    hk₁_ge hk₁m.le hk₂_ge hk₂n.le (hA_indep n) (hA_std n) (by positivity)).trans ?_)
  refine Real.exp_le_exp.mpr ?_
  rw [show -((k₁ n : ℝ) * (k₂ n : ℝ)) * (ε / (2 * √(n : ℝ))) ^ 2 / 2 =
      -((((k₁ n : ℝ) / (n : ℝ)) * ((k₂ n : ℝ) / (n : ℝ))) * (ε ^ 2 / 8) * (n : ℝ)) by
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']; ring]
  have h1 := mul_le_mul_of_nonneg_right hk_prod_ge
    (mul_nonneg (by positivity : 0 ≤ ε ^ 2 / 8) hn_pos.le)
  linarith

/-- **Lifted Random Duality Proportional-Regime Chain**:
in the proportional regime $m(n)/n \to \alpha$, $k_1(n)/n \to \beta_1$, $k_2(n)/n \to \beta_2$
with $0 < \beta_1 < \alpha$ and $0 < \beta_2 < 1$:
1. $\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le
   \mathrm{liftedRdtBound}\,\alpha\,\beta_1\,\beta_2$;
2. $\lim_{n \to \infty} \sqrt{n}\,L^{(2)}_n = \mathrm{liftedRdtBound}\,\alpha\,\beta_1\,\beta_2$;
3. $\mathrm{liftedRdtBound}\,\alpha\,\beta_1\,\beta_2 \le
   \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2$;
4. $\lim_{n \to \infty} \sqrt{n}\,\mathbb{E}[L_n] =
   \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2$;
5. $P_n(\sqrt{n}\,\xi_n \ge \mathrm{liftedRdtBound}\,\alpha\,\beta_1\,\beta_2 + \varepsilon) \to 0$
   for every $\varepsilon > 0$. -/
theorem lifted_rdt_proportional_chain
    {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
    {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)}
    {m k₁ k₂ : ℕ → ℕ} {α β₁ β₂ : ℝ}
    {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    {h : ∀ n, Ω' n → Fin (m n) → ℝ} {g : ∀ n, Ω' n → Fin n → ℝ}
    (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β₁))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β₂))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1)
    (hhg_indep : ∀ n, iIndepFun (Sum.elim (fun i ω' ↦ h n ω' i) (fun j ω' ↦ g n ω' j)) (P' n))
    (hh_std : ∀ n (i : Fin (m n)), (P' n).map (fun ω' ↦ h n ω' i) = gaussianReal 0 1)
    (hg_std : ∀ n (j : Fin n), (P' n).map (fun ω' ↦ g n ω' j) = gaussianReal 0 1) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) atTop ≤
        liftedRdtBound α β₁ β₂ ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * liftedRandomDual (m n) n (k₁ n) (k₂ n))
        atTop (𝓝 (liftedRdtBound α β₁ β₂)) ∧
      liftedRdtBound α β₁ β₂ ≤ plainRdtBound α β₁ β₂ ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * ∫ ω', plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') ∂(P' n))
        atTop (𝓝 (plainRdtBound α β₁ β₂)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | liftedRdtBound α β₁ β₂ + ε ≤
          √(n : ℝ) * maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω)}) atTop (𝓝 0)) :=
  ⟨limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
      hA_indep hA_std,
    tendsto_sqrt_mul_liftedRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂,
    liftedRdtBound_le_plainRdtBound hβ₁ hβ₁α hβ₂ hβ₂1,
    tendsto_sqrt_mul_integral_plainRandomDual hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂
      hhg_indep hh_std hg_std,
    fun _ hε ↦ tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_liftedRdtBound_add
      hβ₁ hβ₁α hβ₂ hβ₂1 hm hk₁ hk₂ hA_indep hA_std hε⟩

/-! ### 3. Square-Matrix Regime & Stationary System -/

/-- Proportional square-regime limit ($\alpha = 1$, $\beta_1 = \beta_2 = \beta \in (0, 1)$) of the
scaled expected plain random dual:
$\sqrt{n}\,\int L_n\,dP'_n \to \mathrm{plainRdtSquareBound}\,\beta$. -/
theorem tendsto_sqrt_mul_integral_plainRandomDual_square
    {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)] {P' : ∀ n, Measure (Ω' n)}
    {m k₁ k₂ : ℕ → ℕ} {β : ℝ}
    {h : ∀ n, Ω' n → Fin (m n) → ℝ} {g : ∀ n, Ω' n → Fin n → ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hhg_indep : ∀ n, iIndepFun (Sum.elim (fun i ω' ↦ h n ω' i) (fun j ω' ↦ g n ω' j)) (P' n))
    (hh_std : ∀ n (i : Fin (m n)), (P' n).map (fun ω' ↦ h n ω' i) = gaussianReal 0 1)
    (hg_std : ∀ n (j : Fin n), (P' n).map (fun ω' ↦ g n ω' j) = gaussianReal 0 1) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ∫ ω', plainRandomDual (k₁ n) (k₂ n) (h n ω') (g n ω') ∂(P' n))
      atTop (𝓝 (plainRdtSquareBound β)) := by
  rw [← plainRdtBound_one_self hβ]
  exact tendsto_sqrt_mul_integral_plainRandomDual hβ hβ1 hβ hβ1 hm hk₁ hk₂ hhg_indep hh_std hg_std

/-- **Proportional Square-Regime Plain RDT Upper Bound**: for $\alpha = 1$ and
$\beta_1 = \beta_2 = \beta \in (0, 1)$,
$\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le \mathrm{plainRdtSquareBound}\,\beta =
\sqrt{2 / (\pi \beta^3)}\,\exp(-(\mathrm{erfinv}(1 - 2\beta))^2)$. -/
theorem limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtSquareBound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {β : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) atTop ≤
      plainRdtSquareBound β := by
  rw [← plainRdtBound_one_self hβ]
  exact limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtBound hβ hβ1 hβ hβ1 hm hk₁ hk₂
    hA_indep hA_std

/-- Proportional square-regime limit ($\alpha = 1$, $\beta_1 = \beta_2 = \beta \in (0, 1)$) of the
scaled lifted random dual:
$\sqrt{n}\,L^{(2)}_n \to \mathrm{liftedRdtSquareBound}\,\beta$. -/
theorem tendsto_sqrt_mul_liftedRandomDual_square {m k₁ k₂ : ℕ → ℕ} {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * liftedRandomDual (m n) n (k₁ n) (k₂ n))
      atTop (𝓝 (liftedRdtSquareBound β)) := by
  rw [← liftedRdtBound_one_self hβ hβ1]
  exact tendsto_sqrt_mul_liftedRandomDual hβ hβ1 hβ hβ1 hm hk₁ hk₂

/-- Proportional square-regime lifted RDT `limsup` upper bound on $\sqrt{n}\,\mathbb{E}[\xi_n]$:
$\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le \mathrm{liftedRdtSquareBound}\,\beta \le
\mathrm{plainRdtSquareBound}\,\beta$. -/
theorem limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtSquareBound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {β : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) atTop ≤
        liftedRdtSquareBound β ∧
      liftedRdtSquareBound β ≤ plainRdtSquareBound β := by
  refine ⟨?_, by rw [plainRdtSquareBound_def]; exact liftedRdtSquareBound_le_plain hβ hβ1⟩
  rw [← liftedRdtBound_one_self hβ hβ1]
  exact limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound hβ hβ1 hβ hβ1 hm hk₁ hk₂
    hA_indep hA_std

/-- High-probability square-regime lifted RDT upper bound: for every $\varepsilon > 0$,
$P_n(\sqrt{n}\,\xi_n \ge \mathrm{liftedRdtSquareBound}\,\beta + \varepsilon) \to 0$. -/
theorem tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_liftedRdtSquareBound_add
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {β : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | liftedRdtSquareBound β + ε ≤ √(n : ℝ) * maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω)})
      atTop (𝓝 0) := by
  rw [← liftedRdtBound_one_self hβ hβ1]
  exact tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_liftedRdtBound_add hβ hβ1 hβ hβ1
    hm hk₁ hk₂ hA_indep hA_std hε

/-- Any global minimizer $(\hat{c}_3, \hat{\nu})$ of `liftedSquareObjective · · β` on
$(0, \infty) \times \mathbb{R}$ induces a global minimizer $(\hat{c}_3, \hat{\nu}, \hat{\nu})$ of
the three-parameter rectangular objective `liftedDualObjective 1 β β` on
$(0, \infty) \times \mathbb{R} \times \mathbb{R}$ with equal optimal row and column thresholds
$\hat{\nu}_1 = \hat{\nu}_2 = \hat{\nu}$. -/
theorem isMinOn_liftedDualObjective_one_self_of_isMinOn {β c₃ ν : ℝ}
    (hmin : IsMinOn (fun p : ℝ × ℝ ↦ liftedSquareObjective p.1 p.2 β)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (c₃, ν)) :
    IsMinOn (fun p : ℝ × ℝ × ℝ ↦ liftedDualObjective 1 β β p.1 p.2.1 p.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ ×ˢ Set.univ) (c₃, ν, ν) := by
  rintro ⟨c, ν₁, ν₂⟩ ⟨hc, -, -⟩
  change liftedDualObjective 1 β β c₃ ν ν ≤ liftedDualObjective 1 β β c ν₁ ν₂
  rw [liftedDualObjective_one_self, liftedDualObjective_one_self]
  have h1 : liftedSquareObjective c₃ ν β ≤ liftedSquareObjective c ν₁ β :=
    @hmin (c, ν₁) ⟨hc, trivial⟩
  have h2 : liftedSquareObjective c₃ ν β ≤ liftedSquareObjective c ν₂ β :=
    @hmin (c, ν₂) ⟨hc, trivial⟩
  linarith

/-- **End-to-End Square Lifted RDT Stationary Evaluation under Strict Lifting**:
in the square proportional regime ($\alpha = 1$, $\beta_1 = \beta_2 = \beta \in (0, 1)$), whenever
a feasible lifted pair $(c_0, \nu_0)$ with $c_0 > 0$ achieves a value strictly below
`plainRdtSquareBound β`, there exists an interior global minimizer $(\hat{c}_3, \hat{\nu})$ with
$\hat{c}_3 > 0$ such that:
1. $(\hat{c}_3, \hat{\nu}, \hat{\nu})$ globally minimizes `liftedDualObjective 1 β β` on
   $(0, \infty) \times \mathbb{R} \times \mathbb{R}$;
2. $(\hat{c}_3, \hat{\nu})$ satisfies the stationary system `IsLiftedStationaryPt β ν̂ ĉ₃` and
   `ĉ₃ = liftedSquareOptC₃ β ν̂`;
3. $\sqrt{n}\,L^{(2)}_n \to
   \frac{1}{\beta}(\hat{c}_3 + b(\beta, \hat{\nu}) + 2\hat{\nu}\sqrt{\beta}) =
   \mathrm{liftedRdtSquareBound}\,\beta$;
4. $\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le
   \frac{1}{\beta}(\hat{c}_3 + b(\beta, \hat{\nu}) + 2\hat{\nu}\sqrt{\beta}) <
   \mathrm{plainRdtSquareBound}\,\beta$. -/
theorem lifted_square_stationary_chain_of_lt_plain
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {β : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1)
    (hex : ∃ c₀ > 0, ∃ ν₀ : ℝ,
      (1 / β) * liftedSquareObjective c₀ ν₀ β < plainRdtSquareBound β) :
    ∃ c₃ > 0, ∃ ν : ℝ,
      IsMinOn (fun p : ℝ × ℝ × ℝ ↦ liftedDualObjective 1 β β p.1 p.2.1 p.2.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ ×ˢ Set.univ) (c₃, ν, ν) ∧
      IsLiftedStationaryPt β ν c₃ ∧
      c₃ = liftedSquareOptC₃ β ν ∧
      liftedRdtSquareBound β = (1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * liftedRandomDual (m n) n (k₁ n) (k₂ n))
        atTop (𝓝 ((1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β))) ∧
      limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) atTop ≤
        (1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β) ∧
      (1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β) < plainRdtSquareBound β := by
  rw [plainRdtSquareBound_def] at hex
  obtain ⟨c₃, hc₃, ν, hmin, hstat, hc₃_eq, hval, hlt⟩ :=
    exists_isMinOn_liftedSquareObjective_of_lt_plain hβ hβ1 hex
  rw [← plainRdtSquareBound_def] at hlt
  have hlim := tendsto_sqrt_mul_liftedRandomDual_square hβ hβ1 hm hk₁ hk₂
  have hls := (limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtSquareBound hβ hβ1
    hm hk₁ hk₂ hA_indep hA_std).1
  rw [hval] at hlim hls hlt
  exact ⟨c₃, hc₃, ν, isMinOn_liftedDualObjective_one_self_of_isMinOn hmin,
    hstat, hc₃_eq, hval, hlim, hls, hlt⟩

/-! ### 4. Small-$\beta$ Asymptotics & Exact $\sqrt{2}$ Lifting Improvement -/

/-- **Global Strict $2\sqrt{(2/\beta)\log(1/\beta)}$ Plain RDT Bound**: for every $\beta \in (0, 1)$
in the square proportional regime,
$\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le \mathrm{plainRdtSquareBound}\,\beta <
2\sqrt{(2 / \beta)\log(1 / \beta)}$, with exact asymptotic ratio $1$ as $\beta \to 0^+$
(`tendsto_plainRdtSquareBound_div_atZero`). -/
theorem limsup_sqrt_mul_integral_maxAvgSubmatrix_lt_two_mul_sqrt_plain
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {m k₁ k₂ : ℕ → ℕ} {β : ℝ} {A : ∀ n, Ω n → Matrix (Fin (m n)) (Fin n) ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (hk₁ : Tendsto (fun n : ℕ ↦ (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hk₂ : Tendsto (fun n : ℕ ↦ (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    (hA_indep : ∀ n, iIndepFun (fun p : Fin (m n) × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n))
    (hA_std : ∀ n (i : Fin (m n)) (j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1) :
    limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k₁ n) (k₂ n) (A n ω) ∂(P n)) atTop <
      2 * √((2 / β) * Real.log (1 / β)) :=
  (limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtSquareBound hβ hβ1 hm hk₁ hk₂
    hA_indep hA_std).trans_lt (plainRdtSquareBound_lt_two_mul_sqrt ⟨hβ, hβ1⟩)

/-- **Exact $\sqrt{2}$ Small-$\beta$ Lifting Improvement Ratio**:
combining `tendsto_plainRdtSquareBound_div_atZero` and `tendsto_liftedRdtSquareBound_div_atZero`,
the ratio of the plain RDT bound to the lifted RDT bound converges to $\sqrt{2}$ as
$\beta \to 0^+$:
$\lim_{\beta \to 0^+} \frac{\mathrm{plainRdtSquareBound}(\beta)}
{\mathrm{liftedRdtSquareBound}(\beta)} = \sqrt{2}$. -/
theorem tendsto_plainRdtSquareBound_div_liftedRdtSquareBound_atZero :
    Tendsto (fun β : ℝ ↦ plainRdtSquareBound β / liftedRdtSquareBound β)
      (𝓝[>] (0 : ℝ)) (𝓝 √2) := by
  have hp := tendsto_plainRdtSquareBound_div_atZero
  have hl := tendsto_liftedRdtSquareBound_div_atZero
  have hcomb : Tendsto (fun β : ℝ ↦
      √2 * (plainRdtSquareBound β / (2 * √((2 / β) * Real.log (1 / β)))) /
        (liftedRdtSquareBound β / (2 * √((1 / β) * Real.log (1 / β)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (√2 * 1 / 1)) :=
    (hp.const_mul √2).div hl one_ne_zero
  rw [mul_one, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    hl.eventually_ne one_ne_zero] with β hβ hl_ne
  have hβ0 : 0 < β := hβ.1
  have hL_pos : 0 < Real.log (1 / β) := Real.log_pos ((one_lt_div hβ0).mpr (by linarith [hβ.2]))
  have hs_pos : 0 < 2 * √((1 / β) * Real.log (1 / β)) := by positivity
  have hlifted_ne : liftedRdtSquareBound β ≠ 0 := fun h0 ↦ by simp [h0] at hl_ne
  have hscale : 2 * √((2 / β) * Real.log (1 / β)) =
      √2 * (2 * √((1 / β) * Real.log (1 / β))) := by
    rw [show (2 / β) * Real.log (1 / β) = 2 * ((1 / β) * Real.log (1 / β)) by ring,
      Real.sqrt_mul zero_le_two]
    ring
  rw [hscale]
  have hs2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hs2_ne, hs_pos.ne', hlifted_ne]

/-- **Strict Asymptotic Improvement of Lifted RDT over Plain RDT**:
for all sufficiently small $\beta > 0$, `liftedRdtSquareBound β < plainRdtSquareBound β`,
confirming the absence of strong random duality for plain RDT. -/
theorem eventually_liftedRdtSquareBound_lt_plainRdtSquareBound_atZero :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), liftedRdtSquareBound β < plainRdtSquareBound β := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    eventually_exists_liftedSquareObjective_lt_plain_atZero] with β hβ hex
  rw [plainRdtSquareBound_def]
  obtain ⟨_, _, _, _, _, _, _, hlt⟩ :=
    exists_isMinOn_liftedSquareObjective_of_lt_plain hβ.1 hβ.2 hex
  exact hlt

/-- For all sufficiently small $\beta > 0$, an interior global minimizer $(\hat{c}_3, \hat{\nu})$
with $\hat{c}_3 > 0$ exists, solves the lifted stationary system, and strictly improves upon
`plainRdtSquareBound β`. -/
theorem eventually_exists_pos_stationary_liftedSquare_atZero :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), ∃ c₃ > 0, ∃ ν : ℝ,
      IsMinOn (fun p : ℝ × ℝ × ℝ ↦ liftedDualObjective 1 β β p.1 p.2.1 p.2.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ ×ˢ Set.univ) (c₃, ν, ν) ∧
      IsLiftedStationaryPt β ν c₃ ∧
      c₃ = liftedSquareOptC₃ β ν ∧
      liftedRdtSquareBound β = (1 / β) * (c₃ + liftedSquareCoeffB β ν + 2 * ν * √β) ∧
      liftedRdtSquareBound β < plainRdtSquareBound β := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    eventually_exists_liftedSquareObjective_lt_plain_atZero] with β hβ hex
  obtain ⟨c₃, hc₃, ν, hmin, hstat, hc₃_eq, hval, hlt⟩ :=
    exists_isMinOn_liftedSquareObjective_of_lt_plain hβ.1 hβ.2 hex
  rw [← plainRdtSquareBound_def] at hlt
  exact ⟨c₃, hc₃, ν, isMinOn_liftedDualObjective_one_self_of_isMinOn hmin,
    hstat, hc₃_eq, hval, hlt⟩

/-! ### 5. Concrete Intended-Domain Joint Non-Vacuity Witness ($\beta = 1 / 100$) -/

private lemma tendsto_max_one_div_100_div_natCast :
    Tendsto (fun n : ℕ ↦ ((max 1 (n / 100) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 100 : ℝ)) := by
  have hlow : Tendsto (fun n : ℕ ↦ (1 / 100 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / 100 : ℝ)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 100] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmax : max 1 (n / 100) = n / 100 := max_eq_right (Nat.div_pos hn (by norm_num))
    rw [hmax, show (1 / 100 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) / 100 - 1) / (n : ℝ) by
      field_simp [hn_pos.ne']]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hmod : n < 100 * (n / 100 + 1) := by omega
    have hmod_r : (n : ℝ) < 100 * ((n / 100 : ℕ) + 1) := by exact_mod_cast hmod
    linarith
  · filter_upwards [eventually_ge_atTop 100] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmax : max 1 (n / 100) = n / 100 := max_eq_right (Nat.div_pos hn (by norm_num))
    rw [hmax, div_le_iff₀ hn_pos]
    have hle : 100 * (n / 100) ≤ n := Nat.mul_div_le n 100
    have hle_r : (100 : ℝ) * (n / 100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith

/-- **Joint Intended-Domain Non-Vacuity Witness at $\beta = 1 / 100$**:
on the concrete canonical product Gaussian probability spaces
$\Omega_n = \mathrm{Fin}\,n \times \mathrm{Fin}\,n \to \mathbb{R}$ and
$\Omega'_n = \mathrm{Fin}\,n \oplus \mathrm{Fin}\,n \to \mathbb{R}$ with submatrix sizes
$k(n) = \max(1, \lfloor n / 100 \rfloor)$, all proportional-regime and mutual-independence standard
normal hypotheses hold simultaneously, and there exists an interior global minimizer
$(\hat{c}_3, \hat{\nu})$ with $\hat{c}_3 > 0$ solving the lifted stationary system such that
$\limsup_{n \to \infty} \sqrt{n}\,\mathbb{E}[\xi_n] \le \lim_{n \to \infty} \sqrt{n}\,L^{(2)}_n =
\mathrm{liftedRdtSquareBound}(1 / 100) < \mathrm{plainRdtSquareBound}(1 / 100) =
\lim_{n \to \infty} \sqrt{n}\,\mathbb{E}[L_n]$, together with high-probability concentration. -/
theorem strict_lifting_gaussian_ensemble_witness_one_div_100 :
    let k : ℕ → ℕ := fun n ↦ max 1 (n / 100)
    let P : ∀ n : ℕ, Measure (Fin n × Fin n → ℝ) :=
      fun n ↦ Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1
    let P' : ∀ n : ℕ, Measure (Fin n ⊕ Fin n → ℝ) :=
      fun n ↦ Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1
    let A : ∀ n : ℕ, (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun _ ω ↦ Matrix.of fun i j ↦ ω (i, j)
    let h : ∀ n : ℕ, (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ := fun _ ω' i ↦ ω' (Sum.inl i)
    let g : ∀ n : ℕ, (Fin n ⊕ Fin n → ℝ) → Fin n → ℝ := fun _ ω' j ↦ ω' (Sum.inr j)
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 100 : ℝ)) ∧
      (∀ n, iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n)) ∧
      (∀ n (i j : Fin n), (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1) ∧
      (∃ c₃ > 0, ∃ ν : ℝ,
        IsLiftedStationaryPt (1 / 100) ν c₃ ∧
        c₃ = liftedSquareOptC₃ (1 / 100) ν ∧
        liftedRdtSquareBound (1 / 100) =
          100 * (c₃ + liftedSquareCoeffB (1 / 100) ν + 2 * ν * √(1 / 100 : ℝ)) ∧
        limsup (fun n : ℕ ↦ √(n : ℝ) * ∫ ω, maxAvgSubmatrix (k n) (k n) (A n ω) ∂(P n)) atTop ≤
          liftedRdtSquareBound (1 / 100) ∧
        Tendsto (fun n : ℕ ↦ √(n : ℝ) * liftedRandomDual n n (k n) (k n))
          atTop (𝓝 (liftedRdtSquareBound (1 / 100))) ∧
        liftedRdtSquareBound (1 / 100) < plainRdtSquareBound (1 / 100) ∧
        Tendsto (fun n : ℕ ↦ √(n : ℝ) * ∫ ω', plainRandomDual (k n) (k n) (h n ω') (g n ω') ∂(P' n))
          atTop (𝓝 (plainRdtSquareBound (1 / 100))) ∧
        (∀ ε > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | liftedRdtSquareBound (1 / 100) + ε ≤
          √(n : ℝ) * maxAvgSubmatrix (k n) (k n) (A n ω)}) atTop (𝓝 0))) := by
  intro k P P' A h g
  have hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 100 : ℝ)) :=
    tendsto_max_one_div_100_div_natCast
  have hm : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (div_self (Nat.cast_pos.mpr hn).ne').symm)
  have hA_indep (n : ℕ) : iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ A n ω p.1 p.2) (P n) :=
    iIndepFun_pi (μ := fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
      (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hA_std (n : ℕ) (i j : Fin n) : (P n).map (fun ω ↦ A n ω i j) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin n × Fin n ↦ gaussianReal 0 1) (i, j)).map_eq
  have hhg_indep (n : ℕ) :
      iIndepFun (Sum.elim (fun i ω' ↦ h n ω' i) (fun j ω' ↦ g n ω' j)) (P' n) := by
    refine (iIndepFun_pi (μ := fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1)
      (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)).congr ?_
    intro s; cases s <;> exact Eventually.of_forall fun _ ↦ rfl
  have hh_std (n : ℕ) (i : Fin n) : (P' n).map (fun ω' ↦ h n ω' i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1) (Sum.inl i)).map_eq
  have hg_std (n : ℕ) (j : Fin n) : (P' n).map (fun ω' ↦ g n ω' j) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1) (Sum.inr j)).map_eq
  have hβ0 : (0 : ℝ) < 1 / 100 := by norm_num
  have hβ1 : (1 / 100 : ℝ) < 1 := by norm_num
  obtain ⟨c₃, hc₃, ν, _, hstat, hc₃_eq, hval, hlim_lift, hls, hlt⟩ :=
    lifted_square_stationary_chain_of_lt_plain hβ0 hβ1 hm hk hk hA_indep hA_std
      (by simpa [plainRdtSquareBound_def] using exists_liftedSquareObjective_lt_plain_one_div_100)
  rw [← hval] at hlim_lift hls hlt
  have hval_100 : liftedRdtSquareBound (1 / 100) =
      100 * (c₃ + liftedSquareCoeffB (1 / 100) ν + 2 * ν * √(1 / 100 : ℝ)) := by
    rw [hval]; ring
  refine ⟨hk, hA_indep, hA_std, c₃, hc₃, ν, hstat, hc₃_eq, hval_100, hls, hlim_lift, hlt,
    tendsto_sqrt_mul_integral_plainRandomDual_square hβ0 hβ1 hm hk hk hhg_indep hh_std hg_std,
    fun _ hε ↦ tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_liftedRdtSquareBound_add
      hβ0 hβ1 hm hk hk hA_indep hA_std hε⟩

end Papers.arxiv_2609_18312

end
