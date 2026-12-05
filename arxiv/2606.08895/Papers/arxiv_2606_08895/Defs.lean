module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyun-Young Park, Si-Hyeon Lee, "Optimal
   Regret Exponents for Bayesian Statistical Decision Problems", arXiv:2606.08895 (v1),
   https://arxiv.org/abs/2606.08895, DOI: https://doi.org/10.1109/LSP.2026.3715442. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Problem Formulation, Bayes Regret, and Multivariate Chernoff Information

This module formalizes Section I (Notations), Section II (Problem Formulation), and the foundational
definitions of Section III (Multivariate Chernoff Information, Hypothesis Testing, and Hypothesis
Exclusion) of Hyun-Young Park and Si-Hyeon Lee, *"Optimal Regret Exponents for Bayesian Statistical
Decision Problems"* (`arXiv:2606.08895v1`).

## Main declarations

- `Papers.arxiv_2606_08895.simplexOn`, `Papers.arxiv_2606_08895.prodFn`,
  `Papers.arxiv_2606_08895.rnDensity`, `Papers.arxiv_2606_08895.domMeasure`:
  probability mass functions $\Delta_T$ supported on a finite subset $T \subseteq \mathcal{H}$,
  $n$-fold tensor product functions $g^{\otimes n}(x^n) = \prod_{i=1}^n g(x_i)$, Radon–Nikodym
  densities $p_h = dP_h / d\mu$, and the canonical dominating measure $\sum_{h \in T} P_h$.
- `Papers.arxiv_2606_08895.integral_prod_pi`,
  `Papers.arxiv_2606_08895.integral_prodFn_pi`,
  `Papers.arxiv_2606_08895.integral_pi_eq_integral_prodFn_rnDensity`:
  Fubini factorization and Radon–Nikodym density representation on $n$-fold product spaces
  $(\mathcal{X}^n, \mu^{\otimes n})$.
- `Papers.arxiv_2606_08895.IsDecisionRule`, `Papers.arxiv_2606_08895.jointDensity`,
  `Papers.arxiv_2606_08895.bayesRisk`, `Papers.arxiv_2606_08895.optBayesRisk`,
  `Papers.arxiv_2606_08895.minLoss`, `Papers.arxiv_2606_08895.regretLoss`:
  decision rules $f : \mathcal{X}^n \to \mathcal{A}$, joint densities
  $p(h, x^n) = \eta(h) p_h^{\otimes n}(x^n)$, Bayes risk $\mathbb{E}[\ell(H, f(X^n))]$, optimal
  Bayes risk $R_n(P, \eta, \ell)$, minimum attainable loss $\ell^*(h)$, and regret loss
  $\ell^{\mathrm{reg}}(h, a) = \ell(h, a) - \ell^*(h)$.
- `Papers.arxiv_2606_08895.regretLoss_nonneg`,
  `Papers.arxiv_2606_08895.minLoss_regretLoss`,
  `Papers.arxiv_2606_08895.bayesRisk_eq_sum_minLoss_add_regretLoss`,
  `Papers.arxiv_2606_08895.optBayesRisk_eq_sum_minLoss_add_regretLoss`,
  `Papers.arxiv_2606_08895.bayesRisk_eq_integral_sum_jointDensity`,
  `Papers.arxiv_2606_08895.optBayesRisk_eq_integral_sInf_sum_jointDensity`:
  nonnegativity and zero minimum of regret loss, risk and optimal-risk decompositions (Equations
  (3) and (4)), and the pointwise minimum integral formula for $R_n(P, \eta, \ell)$ (Equations
  (16)–(19)).
- `Papers.arxiv_2606_08895.chernoffPow`, `Papers.arxiv_2606_08895.chernoffIntegralWith`,
  `Papers.arxiv_2606_08895.chernoffIntegral`, `Papers.arxiv_2606_08895.chernoffAffinity`,
  `Papers.arxiv_2606_08895.multChernoffInfo`,
  `Papers.arxiv_2606_08895.chernoffIntegralWith_eq_chernoffIntegral`,
  `Papers.arxiv_2606_08895.multChernoffInfo_eq_of_dominating`:
  multivariate Chernoff information $C(\{P_h\}_{h \in T})$ with the $0^0 = 0$ integrand convention
  (Definition 1, ) and its invariance under the choice of dominating
  $\sigma$-finite measure $\mu$.
- `Papers.arxiv_2606_08895.htLoss`, `Papers.arxiv_2606_08895.minLoss_htLoss`,
  `Papers.arxiv_2606_08895.regretLoss_htLoss`, `Papers.arxiv_2606_08895.heLoss`,
  `Papers.arxiv_2606_08895.minLoss_heLoss`, `Papers.arxiv_2606_08895.regretLoss_heLoss`:
  zero-one loss functions for symmetric multiple hypothesis testing
  $\ell_{\mathrm{HT}(\mathcal{H})}$ and hypothesis exclusion $\ell_{\mathrm{HE}(\mathcal{H})}$, and
  coincidence of their losses with their regret losses.

## Source correspondence

- Section I (Notations, `main.tex`, lines 92–99):
  `simplexOn`, `prodFn`.
- Section II (Problem Formulation, `main.tex`, lines 101–132):
  - Eq. (1) (`main.tex:114`): `bayesRisk`, `optBayesRisk`.
  - Eq. (2) (`main.tex:119–122`): `minLoss`, `regretLoss`, `regretLoss_nonneg`,
    `minLoss_regretLoss`.
  - Eq. (3) (`main.tex:125`): `bayesRisk_eq_sum_minLoss_add_regretLoss`.
  - Eq. (4) (`main.tex:129`): `optBayesRisk_eq_sum_minLoss_add_regretLoss`.
- Section III-A (Definition 1, , `main.tex:136–145`):
  `chernoffPow`, `chernoffIntegralWith`, `chernoffIntegral`, `chernoffAffinity`,
  `multChernoffInfo`, `chernoffIntegralWith_eq_chernoffIntegral`,
  `multChernoffInfo_eq_of_dominating`.
- Section III-B (Hypothesis Testing, `main.tex:147–150`):
  `htLoss`, `minLoss_htLoss`, `regretLoss_htLoss`.
- Section III-C (Hypothesis Exclusion, `main.tex:158–162`):
  `heLoss`, `minLoss_heLoss`, `regretLoss_heLoss`.
- Section V (Proof of Theorem 2, Eqs. (16)–(19), `main.tex:273–288`):
  `jointDensity`, `bayesRisk_eq_integral_sum_jointDensity`,
  `optBayesRisk_eq_integral_sInf_sum_jointDensity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08895

open MeasureTheory Real Set
open scoped ENNReal NNReal BigOperators

/-! ### Section I: Notations, probability simplex on finite subsets, and product densities -/

section NotationsAndProductMeasures

variable {H A X : Type*}

/-- The probability simplex $\Delta_T$ supported on a finite subset $T \subseteq \mathcal{H}$:
functions $s : \mathcal{H} \to [0, \infty)$ vanishing outside $T$ with $\sum_{h \in T} s(h) = 1$. -/
def simplexOn (T : Finset H) : Set (H → ℝ) :=
  {s : H → ℝ | (∀ h ∈ T, 0 ≤ s h) ∧ (∀ h ∉ T, s h = 0) ∧ ∑ h ∈ T, s h = 1}

lemma simplexOn_def (T : Finset H) :
    simplexOn T = {s : H → ℝ | (∀ h ∈ T, 0 ≤ s h) ∧ (∀ h ∉ T, s h = 0) ∧ ∑ h ∈ T, s h = 1} := rfl

@[simp, grind =]
theorem mem_simplexOn_iff {T : Finset H} {s : H → ℝ} :
    s ∈ simplexOn T ↔ (∀ h ∈ T, 0 ≤ s h) ∧ (∀ h ∉ T, s h = 0) ∧ ∑ h ∈ T, s h = 1 := Iff.rfl

/-- On a finite type `H`, `simplexOn Finset.univ` is the full probability simplex
$\{s : H \to \mathbb{R} \mid (\forall h, 0 \le s(h)) \wedge \sum_h s(h) = 1\}$. -/
theorem mem_simplexOn_univ_iff [Fintype H] {s : H → ℝ} :
    s ∈ simplexOn (Finset.univ : Finset H) ↔ (∀ h : H, 0 ≤ s h) ∧ ∑ h : H, s h = 1 := by
  simp [simplexOn_def]

/-- For every nonempty finite subset `T`, `simplexOn T` is nonempty. -/
theorem simplexOn_nonempty {T : Finset H} (hT : T.Nonempty) :
    (simplexOn T).Nonempty := by
  classical
  obtain ⟨h₀, hh₀⟩ := hT
  refine ⟨fun h ↦ if h = h₀ then 1 else 0, ?_, ?_, ?_⟩
  · intro h _
    dsimp only
    split_ifs <;> norm_num
  · intro h hh
    have hne : h ≠ h₀ := fun heq ↦ hh (heq ▸ hh₀)
    simp [hne]
  · simp [hh₀]

/-- For every finite subset `T`, `simplexOn T` is convex. -/
theorem convex_simplexOn (T : Finset H) : Convex ℝ (simplexOn T) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  rw [mem_simplexOn_iff] at hs₁ hs₂ ⊢
  refine ⟨fun h hh ↦ add_nonneg (mul_nonneg ha (hs₁.1 h hh)) (mul_nonneg hb (hs₂.1 h hh)),
    fun h hh ↦ by simp [hs₁.2.1 h hh, hs₂.2.1 h hh], ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hs₁.2.2, hs₂.2.2, mul_one, hab]

/-- The $n$-fold tensor product $g^{\otimes n}(x^n) = \prod_{i=1}^n g(x_i)$ of a real-valued
function $g : \mathcal{X} \to \mathbb{R}$. -/
def prodFn (n : ℕ) (g : X → ℝ) (x : Fin n → X) : ℝ :=
  ∏ i : Fin n, g (x i)

lemma prodFn_def (n : ℕ) (g : X → ℝ) (x : Fin n → X) :
    prodFn n g x = ∏ i : Fin n, g (x i) := rfl

@[simp, grind =]
theorem prodFn_zero (g : X → ℝ) (x : Fin 0 → X) : prodFn 0 g x = 1 := rfl

theorem prodFn_nonneg {n : ℕ} {g : X → ℝ} (hg : ∀ y, 0 ≤ g y) (x : Fin n → X) :
    0 ≤ prodFn n g x :=
  Finset.prod_nonneg fun i _ ↦ hg (x i)

theorem measurable_prodFn [MeasurableSpace X] {n : ℕ} {g : X → ℝ} (hg : Measurable g) :
    Measurable (prodFn n g) :=
  Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_pi_apply i)

/-- The real-valued Radon–Nikodym density $p = \frac{d\nu}{d\mu}$ of a measure $\nu$ with respect
to $\mu$. -/
noncomputable def rnDensity [MeasurableSpace X] (ν μ : Measure X) (x : X) : ℝ :=
  (ν.rnDeriv μ x).toReal

lemma rnDensity_def [MeasurableSpace X] (ν μ : Measure X) (x : X) :
    rnDensity ν μ x = (ν.rnDeriv μ x).toReal := rfl

theorem rnDensity_nonneg [MeasurableSpace X] (ν μ : Measure X) (x : X) :
    0 ≤ rnDensity ν μ x :=
  ENNReal.toReal_nonneg

theorem measurable_rnDensity [MeasurableSpace X] (ν μ : Measure X) :
    Measurable (rnDensity ν μ) :=
  (Measure.measurable_rnDeriv ν μ).ennreal_toReal

theorem integrable_rnDensity [MeasurableSpace X] (ν μ : Measure X)
    [IsFiniteMeasure ν] :
    Integrable (rnDensity ν μ) μ :=
  Measure.integrable_toReal_rnDeriv

/-- When $\nu \ll \mu$ (for $\sigma$-finite measures $\nu, \mu$), the integral of any function
$g : \mathcal{X} \to \mathbb{R}$ against $\nu$ equals the integral of $p(x) g(x)$ against $\mu$. -/
theorem integral_rnDensity_mul [MeasurableSpace X] {ν μ : Measure X}
    [SigmaFinite ν] [SigmaFinite μ] (hνμ : ν ≪ μ) {g : X → ℝ} :
    ∫ x, g x ∂ν = ∫ x, rnDensity ν μ x * g x ∂μ :=
  (integral_toReal_rnDeriv_mul hνμ).symm

/-- For a probability measure $\nu \ll \mu$, the Radon–Nikodym density `rnDensity ν μ` integrates
to $1$ under $\mu$. -/
theorem integral_rnDensity_eq_one [MeasurableSpace X] {ν μ : Measure X}
    [IsProbabilityMeasure ν] [SigmaFinite μ] (hνμ : ν ≪ μ) :
    ∫ x, rnDensity ν μ x ∂μ = 1 := by
  have h := integral_rnDensity_mul hνμ (g := fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    smul_eq_mul] at h
  exact h.symm

/-- The canonical finite measure $\mu_T = \sum_{h \in T} P_h$ dominating a collection of measures
$\{P_h\}_{h \in T}$ indexed by a finite set $T \subseteq \mathcal{H}$. -/
noncomputable def domMeasure [MeasurableSpace X] (P : H → Measure X) (T : Finset H) : Measure X :=
  ∑ h ∈ T, P h

lemma domMeasure_def [MeasurableSpace X] (P : H → Measure X) (T : Finset H) :
    domMeasure P T = ∑ h ∈ T, P h := rfl

instance instIsFiniteMeasureDomMeasure [MeasurableSpace X] (P : H → Measure X)
    [∀ h, IsFiniteMeasure (P h)] (T : Finset H) :
    IsFiniteMeasure (domMeasure P T) := by
  classical
  rw [domMeasure_def]
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    infer_instance
  | @insert h₀ s hh₀ ih =>
    rw [Finset.sum_insert hh₀]
    exact MeasureTheory.isFiniteMeasureAdd

/-- Every measure $P_h$ ($h \in T$) is absolutely continuous with respect to `domMeasure P T`. -/
theorem absolutelyContinuous_domMeasure [MeasurableSpace X] (P : H → Measure X)
    {T : Finset H} {h : H} (hh : h ∈ T) :
    P h ≪ domMeasure P T := by
  classical
  rw [domMeasure_def, ← Finset.insert_erase hh, Finset.sum_insert (Finset.notMem_erase h T)]
  exact Measure.AbsolutelyContinuous.rfl.add_right _

/-- **Fubini factorization on $n$-fold product measures.** For a $\sigma$-finite measure $\mu$ on
$\mathcal{X}$ and $\mu$-integrable functions $f_i : \mathcal{X} \to \mathbb{R}$
($i \in \mathrm{Fin}\,n$), the product $x^n \mapsto \prod_{i=1}^n f_i(x_i)$ is integrable with
respect to $\mu^{\otimes n}$ and its integral equals $\prod_{i=1}^n \int f_i \, d\mu$. -/
theorem integral_prod_pi [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) (f : Fin n → X → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x : Fin n → X ↦ ∏ i : Fin n, f i (x i)) (Measure.pi fun _ : Fin n ↦ μ) ∧
      ∫ x : Fin n → X, (∏ i : Fin n, f i (x i)) ∂(Measure.pi fun _ : Fin n ↦ μ) =
        ∏ i : Fin n, ∫ y : X, f i y ∂μ := by
  induction n with
  | zero =>
    have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ μ) := ⟨by simp⟩
    refine ⟨integrable_const 1, ?_⟩
    simp
  | succ n ih =>
    have hf_tail : ∀ i : Fin n, Integrable (f i.succ) μ := fun i ↦ hf i.succ
    obtain ⟨hint_tail, heq_tail⟩ := ih (fun i ↦ f i.succ) hf_tail
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    let F : X × (Fin n → X) → ℝ := fun p ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
    have hint_F : Integrable F (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
      (hf 0).mul_prod hint_tail
    have hcomp (x : Fin (n + 1) → X) : (∏ i : Fin (n + 1), f i (x i)) = F (e x) := by
      rw [Fin.prod_univ_succ]
      rfl
    have hcomp_fun : (fun x : Fin (n + 1) → X ↦ ∏ i : Fin (n + 1), f i (x i)) = F ∘ e :=
      funext hcomp
    refine ⟨hcomp_fun ▸ (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_F, ?_⟩
    simp_rw [hcomp]
    rw [hmp.integral_comp' F,
      integral_prod_mul (f 0) (fun x : Fin n → X ↦ ∏ i : Fin n, f i.succ (x i)),
      heq_tail, Fin.prod_univ_succ]

/-- **Tensor-power integral factorization on $\mu^{\otimes n}$.** For any $\mu$-integrable function
$g : \mathcal{X} \to \mathbb{R}$, $g^{\otimes n}$ is $\mu^{\otimes n}$-integrable and
$\int g^{\otimes n} \, d\mu^{\otimes n} = (\int g \, d\mu)^n$. -/
theorem integral_prodFn_pi [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) {g : X → ℝ} (hg : Integrable g μ) :
    Integrable (prodFn n g) (Measure.pi fun _ : Fin n ↦ μ) ∧
      ∫ x : Fin n → X, prodFn n g x ∂(Measure.pi fun _ : Fin n ↦ μ) = (∫ y : X, g y ∂μ) ^ n := by
  obtain ⟨hint, heq⟩ := integral_prod_pi μ n (fun _ ↦ g) (fun _ ↦ hg)
  refine ⟨hint, ?_⟩
  simpa [prodFn_def] using heq

/-- **Product-measure Radon–Nikodym density representation.** If $\nu \ll \mu$ is a finite measure
and $\mu$ is $\sigma$-finite, then for every bounded measurable function
$g : \mathcal{X}^n \to \mathbb{R}$, the function $x^n \mapsto p^{\otimes n}(x^n) g(x^n)$ (where
$p = d\nu/d\mu$) is $\mu^{\otimes n}$-integrable and
$\int g(x^n) \, d\nu^{\otimes n}(x^n) = \int p^{\otimes n}(x^n) g(x^n) \, d\mu^{\otimes n}(x^n)$. -/
theorem integral_pi_eq_integral_prodFn_rnDensity [MeasurableSpace X] {ν μ : Measure X}
    [IsFiniteMeasure ν] [SigmaFinite μ] (hνμ : ν ≪ μ) (n : ℕ) {g : (Fin n → X) → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    Integrable (fun x : Fin n → X ↦ prodFn n (rnDensity ν μ) x * g x)
        (Measure.pi fun _ : Fin n ↦ μ) ∧
      ∫ x : Fin n → X, g x ∂(Measure.pi fun _ : Fin n ↦ ν) =
        ∫ x : Fin n → X, prodFn n (rnDensity ν μ) x * g x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hint_p : Integrable (prodFn n (rnDensity ν μ)) (Measure.pi fun _ : Fin n ↦ μ) :=
    (integral_prodFn_pi μ n (integrable_rnDensity ν μ)).1
  have hint_pg : Integrable (fun x : Fin n → X ↦ prodFn n (rnDensity ν μ) x * g x)
      (Measure.pi fun _ : Fin n ↦ μ) := by
    refine (hint_p.mul_const C).mono'
      (((measurable_prodFn (measurable_rnDensity ν μ)).mul hg_meas).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodFn_nonneg (rnDensity_nonneg ν μ) x)]
    exact mul_le_mul_of_nonneg_left (hC x) (prodFn_nonneg (rnDensity_nonneg ν μ) x)
  refine ⟨hint_pg, ?_⟩
  induction n with
  | zero =>
    have hprob_ν : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ ν) := ⟨by simp⟩
    have hprob_μ : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ μ) := ⟨by simp⟩
    have hconst : ∀ x : Fin 0 → X, g x = g Fin.elim0 :=
      fun x ↦ congrArg g (Subsingleton.elim x _)
    simp_rw [prodFn_zero, one_mul, hconst, integral_const, Measure.real, measure_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have hmp_ν : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ ν)
        (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    have hmp_μ : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    let G : X × (Fin n → X) → ℝ := g ∘ e.symm
    have hG_meas : Measurable G := hg_meas.comp e.symm.measurable
    have hG_int_ν : Integrable G (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) := by
      refine (integrable_const C).mono' hG_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hC (e.symm p)
    have hge (x : Fin (n + 1) → X) : g x = G (e x) := by simp [G]
    have h1 : ∫ x : Fin (n + 1) → X, g x ∂(Measure.pi fun _ : Fin (n + 1) ↦ ν) =
        ∫ y : X, (∫ x : Fin n → X, G (y, x) ∂(Measure.pi fun _ : Fin n ↦ ν)) ∂ν := by
      simp_rw [hge]
      rw [hmp_ν.integral_comp' G, integral_prod G hG_int_ν]
    have h_inner (y : X) :
        ∫ x : Fin n → X, G (y, x) ∂(Measure.pi fun _ : Fin n ↦ ν) =
          ∫ x : Fin n → X, prodFn n (rnDensity ν μ) x * G (y, x)
            ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      have hm_y : Measurable (fun x : Fin n → X ↦ G (y, x)) :=
        hG_meas.comp (Measurable.prodMk measurable_const measurable_id)
      have hbdd_y : ∀ x : Fin n → X, |G (y, x)| ≤ C := fun x ↦ hC (e.symm (y, x))
      have h_int_y : Integrable (fun x : Fin n → X ↦ prodFn n (rnDensity ν μ) x * G (y, x))
          (Measure.pi fun _ : Fin n ↦ μ) := by
        refine ((integral_prodFn_pi μ n (integrable_rnDensity ν μ)).1.mul_const C).mono'
          (((measurable_prodFn (measurable_rnDensity ν μ)).mul hm_y).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodFn_nonneg (rnDensity_nonneg ν μ) x)]
        exact mul_le_mul_of_nonneg_left (hC (e.symm (y, x)))
          (prodFn_nonneg (rnDensity_nonneg ν μ) x)
      exact ih hm_y hbdd_y (integral_prodFn_pi μ n (integrable_rnDensity ν μ)).1 h_int_y
    let PG : X × (Fin n → X) → ℝ := fun p ↦
      rnDensity ν μ p.1 * (prodFn n (rnDensity ν μ) p.2 * G p)
    have hPG_pt (x : Fin (n + 1) → X) :
        prodFn (n + 1) (rnDensity ν μ) x * g x = PG (e x) := by
      have hprod : prodFn (n + 1) (rnDensity ν μ) x =
          rnDensity ν μ (e x).1 * prodFn n (rnDensity ν μ) (e x).2 := by
        rw [prodFn_def, Fin.prod_univ_succ]
        rfl
      rw [hprod, hge x]
      dsimp only [PG]
      ring
    have hPG_eq : (fun x : Fin (n + 1) → X ↦ prodFn (n + 1) (rnDensity ν μ) x * g x) = PG ∘ e :=
      funext hPG_pt
    have hPG_int : Integrable PG (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
      (hmp_μ.integrable_comp_emb e.measurableEmbedding).mp (hPG_eq ▸ hint_pg)
    rw [h1]
    simp_rw [h_inner]
    rw [integral_rnDensity_mul hνμ]
    simp_rw [← integral_const_mul]
    rw [← integral_prod PG hPG_int, ← hmp_μ.integral_comp' PG]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hPG_pt x).symm)

end NotationsAndProductMeasures

/-! ### Section II: Bayesian Statistical Decision Problem, Bayes Risk, and Regret Loss -/

section ProblemFormulation

variable {H A X : Type*} [MeasurableSpace X]

/-- A function $f : \mathcal{X}^n \to \mathcal{A}$ is a measurable *decision rule* if every action
fiber $f^{-1}(\{a\})$ ($a \in \mathcal{A}$) is a measurable subset of $\mathcal{X}^n$. -/
def IsDecisionRule (n : ℕ) (f : (Fin n → X) → A) : Prop :=
  ∀ a : A, MeasurableSet (f ⁻¹' {a})

lemma isDecisionRule_def (n : ℕ) (f : (Fin n → X) → A) :
    IsDecisionRule n f ↔ ∀ a : A, MeasurableSet (f ⁻¹' {a}) := Iff.rfl

@[simp, grind =]
theorem isDecisionRule_iff {n : ℕ} {f : (Fin n → X) → A} :
    IsDecisionRule n f ↔ ∀ a : A, MeasurableSet (f ⁻¹' {a}) := Iff.rfl

/-- Every constant decision rule $f \equiv a_0$ is a valid measurable decision rule. -/
theorem isDecisionRule_const (n : ℕ) (a₀ : A) :
    IsDecisionRule n (fun _ : Fin n → X ↦ a₀) := by
  intro a
  by_cases h : a₀ = a
  · subst h
    have : (fun _ : Fin n → X ↦ a₀) ⁻¹' {a₀} = Set.univ := by ext; simp
    rw [this]
    exact MeasurableSet.univ
  · have : (fun _ : Fin n → X ↦ a₀) ⁻¹' {a} = ∅ := by ext; simp [h]
    rw [this]
    exact MeasurableSet.empty

/-- Composing a decision rule $f : \mathcal{X}^n \to \mathcal{A}$ on a finite action space
$\mathcal{A}$ with any function $\psi : \mathcal{A} \to \mathbb{R}$ yields a measurable function
$\mathcal{X}^n \to \mathbb{R}$. -/
theorem IsDecisionRule.measurable_comp [Finite A] {n : ℕ} {f : (Fin n → X) → A}
    (hf : IsDecisionRule n f) (ψ : A → ℝ) :
    Measurable (fun x : Fin n → X ↦ ψ (f x)) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have heq : (fun x : Fin n → X ↦ ψ (f x)) =
      fun x ↦ ∑ a : A, (f ⁻¹' {a}).indicator (fun _ ↦ ψ a) x := by
    ext x
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro a _ hne
      have : x ∉ f ⁻¹' {a} := by simp [Ne.symm hne]
      exact Set.indicator_of_notMem this _
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [heq]
  exact Finset.measurable_sum _ fun a _ ↦ measurable_const.indicator (hf a)

omit [MeasurableSpace X] in
/-- Composing a decision rule $f : \mathcal{X}^n \to \mathcal{A}$ on a finite action space
$\mathcal{A}$ with any function $\psi : \mathcal{A} \to \mathbb{R}$ is uniformly bounded. -/
theorem IsDecisionRule.bdd_comp [Finite A] {n : ℕ} (f : (Fin n → X) → A) (ψ : A → ℝ) :
    ∃ C : ℝ, ∀ x : Fin n → X, |ψ (f x)| ≤ C := by
  let _ : Fintype A := Fintype.ofFinite A
  exact ⟨∑ a : A, |ψ a|, fun x ↦
    Finset.single_le_sum (fun a _ ↦ abs_nonneg (ψ a)) (Finset.mem_univ (f x))⟩

/-- Composing a decision rule $f : \mathcal{X}^n \to \mathcal{A}$ on a finite action space
$\mathcal{A}$ with any function $\psi : \mathcal{A} \to \mathbb{R}$ is integrable under any finite
measure on $\mathcal{X}^n$. -/
theorem IsDecisionRule.integrable_comp [Finite A] {n : ℕ} {f : (Fin n → X) → A}
    (hf : IsDecisionRule n f) (ψ : A → ℝ) (ν : Measure (Fin n → X)) [IsFiniteMeasure ν] :
    Integrable (fun x : Fin n → X ↦ ψ (f x)) ν := by
  obtain ⟨C, hC⟩ := IsDecisionRule.bdd_comp f ψ
  refine (integrable_const C).mono' (hf.measurable_comp ψ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC x

/-- The joint density $p(h, x^n) = \eta(h) p_h^{\otimes n}(x^n)$ of hypothesis $h \in \mathcal{H}$
and observation vector $x^n \in \mathcal{X}^n$ with respect to $\mu^{\otimes n}$
(Equation (16), `main.tex:274`). -/
noncomputable def jointDensity (P : H → Measure X) (μ : Measure X) (η : H → ℝ)
    (n : ℕ) (h : H) (x : Fin n → X) : ℝ :=
  η h * prodFn n (rnDensity (P h) μ) x

lemma jointDensity_def (P : H → Measure X) (μ : Measure X) (η : H → ℝ)
    (n : ℕ) (h : H) (x : Fin n → X) :
    jointDensity P μ η n h x = η h * prodFn n (rnDensity (P h) μ) x := rfl

theorem jointDensity_nonneg (P : H → Measure X) (μ : Measure X) {η : H → ℝ} {h : H}
    (hη : 0 ≤ η h) (n : ℕ) (x : Fin n → X) :
    0 ≤ jointDensity P μ η n h x :=
  mul_nonneg hη (prodFn_nonneg (rnDensity_nonneg (P h) μ) x)

theorem measurable_jointDensity (P : H → Measure X) (μ : Measure X) (η : H → ℝ)
    (n : ℕ) (h : H) :
    Measurable (jointDensity P μ η n h) :=
  measurable_const.mul (measurable_prodFn (measurable_rnDensity (P h) μ))

theorem integrable_jointDensity (P : H → Measure X) [∀ h, IsFiniteMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (η : H → ℝ) (n : ℕ) (h : H) :
    Integrable (jointDensity P μ η n h) (Measure.pi fun _ : Fin n ↦ μ) :=
  ((integral_prodFn_pi μ n (integrable_rnDensity (P h) μ)).1).const_mul (η h)

/-- The *(Bayes) risk* $\mathbb{E}[\ell(H, f(X^n))]$ of a decision rule
$f : \mathcal{X}^n \to \mathcal{A}$ under prior $\eta$ and observation distributions
$P = (P_h)_{h \in \mathcal{H}}$ (`main.tex:112`). -/
noncomputable def bayesRisk [Fintype H] (P : H → Measure X) (η : H → ℝ)
    (ℓ : H → A → ℝ) (n : ℕ) (f : (Fin n → X) → A) : ℝ :=
  ∑ h : H, η h * ∫ x : Fin n → X, ℓ h (f x) ∂(Measure.pi fun _ : Fin n ↦ P h)

lemma bayesRisk_def [Fintype H] (P : H → Measure X) (η : H → ℝ)
    (ℓ : H → A → ℝ) (n : ℕ) (f : (Fin n → X) → A) :
    bayesRisk P η ℓ n f =
      ∑ h : H, η h * ∫ x : Fin n → X, ℓ h (f x) ∂(Measure.pi fun _ : Fin n ↦ P h) := rfl

/-- The *optimal (Bayes) risk* $R_n(P, \eta, \ell) = \inf_{f : \mathcal{X}^n \to \mathcal{A}}
\mathbb{E}[\ell(H, f(X^n))]$ over all decision rules (Equation (1), `main.tex:114`). -/
noncomputable def optBayesRisk [Fintype H] (P : H → Measure X) (η : H → ℝ)
    (ℓ : H → A → ℝ) (n : ℕ) : ℝ :=
  sInf (bayesRisk P η ℓ n '' {f : (Fin n → X) → A | IsDecisionRule n f})

lemma optBayesRisk_def [Fintype H] (P : H → Measure X) (η : H → ℝ)
    (ℓ : H → A → ℝ) (n : ℕ) :
    optBayesRisk P η ℓ n =
      sInf (bayesRisk P η ℓ n '' {f : (Fin n → X) → A | IsDecisionRule n f}) := rfl

/-- The *minimum attainable loss* $\ell^*(h) = \min_{a \in \mathcal{A}} \ell(h, a)$ under state
$h \in \mathcal{H}$ (`main.tex:121`). -/
noncomputable def minLoss (ℓ : H → A → ℝ) (h : H) : ℝ :=
  sInf (ℓ h '' Set.univ)

lemma minLoss_def (ℓ : H → A → ℝ) (h : H) :
    minLoss ℓ h = sInf (ℓ h '' Set.univ) := rfl

/-- On a finite action space $\mathcal{A}$, $\ell^*(h) \le \ell(h, a)$ for every
$(h, a) \in \mathcal{H} \times \mathcal{A}$. -/
theorem minLoss_le [Finite A] (ℓ : H → A → ℝ) (h : H) (a : A) :
    minLoss ℓ h ≤ ℓ h a :=
  csInf_le ((Set.toFinite (ℓ h '' Set.univ)).bddBelow)
    (Set.mem_image_of_mem (ℓ h) (Set.mem_univ a))

/-- On a nonempty finite action space $\mathcal{A}$, the minimum loss $\ell^*(h)$ is attained by
some action $a \in \mathcal{A}$. -/
theorem exists_eq_minLoss [Finite A] [Nonempty A] (ℓ : H → A → ℝ) (h : H) :
    ∃ a : A, ℓ h a = minLoss ℓ h := by
  have hne : (ℓ h '' Set.univ).Nonempty := Set.Nonempty.image (ℓ h) Set.univ_nonempty
  have hfin : (ℓ h '' Set.univ).Finite := Set.toFinite _
  have hmem : sInf (ℓ h '' Set.univ) ∈ ℓ h '' Set.univ := Set.Nonempty.csInf_mem hne hfin
  rcases hmem with ⟨a, -, ha⟩
  exact ⟨a, ha⟩

/-- The *regret loss function* $\ell^{\mathrm{reg}}(h, a) = \ell(h, a) - \ell^*(h)$
(Equation (2), `main.tex:119`). -/
noncomputable def regretLoss (ℓ : H → A → ℝ) (h : H) (a : A) : ℝ :=
  ℓ h a - minLoss ℓ h

lemma regretLoss_def (ℓ : H → A → ℝ) (h : H) (a : A) :
    regretLoss ℓ h a = ℓ h a - minLoss ℓ h := rfl

/-- By construction, $\ell^{\mathrm{reg}}(h, a) \ge 0$ for all
$(h, a) \in \mathcal{H} \times \mathcal{A}$ (`main.tex:121`). -/
theorem regretLoss_nonneg [Finite A] (ℓ : H → A → ℝ) (h : H) (a : A) :
    0 ≤ regretLoss ℓ h a :=
  sub_nonneg.mpr (minLoss_le ℓ h a)

/-- The regret loss vanishes at $(h, a)$ if and only if $\ell(h, a) = \ell^*(h)$
(`main.tex:196`). -/
@[simp, grind =]
theorem regretLoss_eq_zero_iff (ℓ : H → A → ℝ) (h : H) (a : A) :
    regretLoss ℓ h a = 0 ↔ ℓ h a = minLoss ℓ h :=
  sub_eq_zero

/-- On a finite action space, $\ell^{\mathrm{reg}}(h, a) > 0$ if and only if
$\ell(h, a) \neq \ell^*(h)$. -/
theorem regretLoss_pos_iff [Finite A] (ℓ : H → A → ℝ) (h : H) (a : A) :
    0 < regretLoss ℓ h a ↔ ℓ h a ≠ minLoss ℓ h := by
  rw [Ne, ← regretLoss_eq_zero_iff]
  constructor
  · exact fun hpos ↦ hpos.ne'
  · exact fun hne ↦ lt_of_le_of_ne (regretLoss_nonneg ℓ h a) (Ne.symm hne)

/-- For every state $h \in \mathcal{H}$, $\min_{a \in \mathcal{A}} \ell^{\mathrm{reg}}(h, a) = 0$
(`main.tex:121`). -/
@[simp]
theorem minLoss_regretLoss [Finite A] [Nonempty A] (ℓ : H → A → ℝ) (h : H) :
    minLoss (regretLoss ℓ) h = 0 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha⟩ := exists_eq_minLoss ℓ h
    calc
      minLoss (regretLoss ℓ) h ≤ regretLoss ℓ h a := minLoss_le (regretLoss ℓ) h a
      _ = 0 := by rw [regretLoss_def, ha, sub_self]
  · have hne : (regretLoss ℓ h '' Set.univ).Nonempty :=
      Set.Nonempty.image (regretLoss ℓ h) Set.univ_nonempty
    refine le_csInf hne ?_
    rintro _ ⟨a, -, rfl⟩
    exact regretLoss_nonneg ℓ h a

/-- The regret loss of a regret loss function equals itself (`(ℓ^reg)^reg = ℓ^reg`). -/
@[simp]
theorem regretLoss_regretLoss [Finite A] [Nonempty A] (ℓ : H → A → ℝ) :
    regretLoss (regretLoss ℓ) = regretLoss ℓ := by
  ext h a
  simp [regretLoss_def]

/-- **Bayes risk decomposition (Equation (3), `main.tex:125`).** For any decision rule $f$,
$\mathbb{E}[\ell(H, f(X^n))] = \sum_{h \in \mathcal{H}} \eta(h) \ell^*(h) +
\mathbb{E}[\ell^{\mathrm{reg}}(H, f(X^n))]$. -/
theorem bayesRisk_eq_sum_minLoss_add_regretLoss [Fintype H] [Finite A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)] (η : H → ℝ)
    (ℓ : H → A → ℝ) (n : ℕ) {f : (Fin n → X) → A} (hf : IsDecisionRule n f) :
    bayesRisk P η ℓ n f =
      (∑ h : H, η h * minLoss ℓ h) + bayesRisk P η (regretLoss ℓ) n f := by
  rw [bayesRisk_def, bayesRisk_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← mul_add]
  congr 1
  have hint_reg : Integrable (fun x : Fin n → X ↦ regretLoss ℓ h (f x))
      (Measure.pi fun _ : Fin n ↦ P h) :=
    hf.integrable_comp (regretLoss ℓ h) _
  have hint_const : Integrable (fun _ : Fin n → X ↦ minLoss ℓ h)
      (Measure.pi fun _ : Fin n ↦ P h) :=
    integrable_const _
  have hfun : (fun x : Fin n → X ↦ ℓ h (f x)) =
      fun x ↦ minLoss ℓ h + regretLoss ℓ h (f x) := by
    ext x
    simp [regretLoss_def]
  rw [hfun, integral_add hint_const hint_reg, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- **Integral representation of the Bayes risk (Equation (17), `main.tex:278–279`).** For any
$\sigma$-finite measure $\mu$ dominating all $P_h$ and any decision rule $f$,
$\mathbb{E}[\ell(H, f(X^n))] =
\int \sum_{h \in \mathcal{H}} p(h, x^n) \ell(h, f(x^n)) \, d\mu^{\otimes n}(x^n)$. -/
theorem bayesRisk_eq_integral_sum_jointDensity [Fintype H] [Finite A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h : H, P h ≪ μ)
    (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ) {f : (Fin n → X) → A} (hf : IsDecisionRule n f) :
    bayesRisk P η ℓ n f =
      ∫ x : Fin n → X, (∑ h : H, jointDensity P μ η n h x * ℓ h (f x))
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rw [bayesRisk_def]
  have hterm (h : H) :
      Integrable (fun x : Fin n → X ↦ jointDensity P μ η n h x * ℓ h (f x))
          (Measure.pi fun _ : Fin n ↦ μ) ∧
        η h * ∫ x : Fin n → X, ℓ h (f x) ∂(Measure.pi fun _ : Fin n ↦ P h) =
          ∫ x : Fin n → X, jointDensity P μ η n h x * ℓ h (f x)
            ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    obtain ⟨hint, heq⟩ := integral_pi_eq_integral_prodFn_rnDensity (hdom h) n
      (hf.measurable_comp (ℓ h)) (IsDecisionRule.bdd_comp f (ℓ h))
    refine ⟨(hint.const_mul (η h)).congr
        (ae_of_all _ fun x ↦ by simp [jointDensity_def, mul_assoc]), ?_⟩
    rw [heq, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [jointDensity_def, mul_assoc])
  rw [integral_finsetSum _ fun h _ ↦ (hterm h).1]
  exact Finset.sum_congr rfl fun h _ ↦ (hterm h).2

/-- The pointwise posterior loss $\sum_{h \in \mathcal{H}} p(h, x^n) \ell(h, a)$ of action
$a \in \mathcal{A}$ at observation $x^n \in \mathcal{X}^n$. -/
noncomputable def posteriorLoss [Fintype H] (P : H → Measure X) (μ : Measure X)
    (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ) (x : Fin n → X) (a : A) : ℝ :=
  ∑ h : H, jointDensity P μ η n h x * ℓ h a

/-- The minimum pointwise posterior loss
$\min_{a \in \mathcal{A}} \sum_{h \in \mathcal{H}} p(h, x^n) \ell(h, a)$ at observation
$x^n \in \mathcal{X}^n$. -/
noncomputable def minPosteriorLoss [Fintype H] (P : H → Measure X) (μ : Measure X)
    (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ) (x : Fin n → X) : ℝ :=
  sInf (posteriorLoss P μ η ℓ n x '' Set.univ)

/-- **Existence of a measurable Bayes-optimal decision rule (`main.tex:281–284`).** There exists a
measurable decision rule $f : \mathcal{X}^n \to \mathcal{A}$ attaining the pointwise minimum
posterior loss $f(x^n) \in \arg\min_{a \in \mathcal{A}} \sum_{h \in \mathcal{H}} p(h, x^n)
\ell(h, a)$ for every $x^n \in \mathcal{X}^n$. -/
theorem exists_optimal_decisionRule [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) (μ : Measure X) (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ) :
    ∃ f : (Fin n → X) → A, IsDecisionRule n f ∧
      ∀ x : Fin n → X, posteriorLoss P μ η ℓ n x (f x) = minPosteriorLoss P μ η ℓ n x := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  have hmeas_post (a : A) : Measurable (fun x : Fin n → X ↦ posteriorLoss P μ η ℓ n x a) :=
    Finset.measurable_sum _ fun h _ ↦ (measurable_jointDensity P μ η n h).mul measurable_const
  let IsOptAt (x : Fin n → X) (a : A) : Prop :=
    (∀ b : A, posteriorLoss P μ η ℓ n x a ≤ posteriorLoss P μ η ℓ n x b) ∧
      ∀ b : A, e b < e a → posteriorLoss P μ η ℓ n x a < posteriorLoss P μ η ℓ n x b
  have hex_unique (x : Fin n → X) : ∃! a : A, IsOptAt x a := by
    have hne : (posteriorLoss P μ η ℓ n x '' Set.univ).Nonempty :=
      Set.Nonempty.image _ Set.univ_nonempty
    have hfin : (posteriorLoss P μ η ℓ n x '' Set.univ).Finite := Set.toFinite _
    let S : Finset (Fin (Fintype.card A)) :=
      Finset.univ.filter fun i ↦
        ∀ b : A, posteriorLoss P μ η ℓ n x (e.symm i) ≤ posteriorLoss P μ η ℓ n x b
    have hSne : S.Nonempty := by
      have hmem : sInf (posteriorLoss P μ η ℓ n x '' Set.univ) ∈
          posteriorLoss P μ η ℓ n x '' Set.univ :=
        Set.Nonempty.csInf_mem hne hfin
      rcases hmem with ⟨a, -, hy⟩
      refine ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ ?_⟩⟩
      rw [Equiv.symm_apply_apply, hy]
      exact csInf_le hfin.bddBelow (Set.mem_image_of_mem _ (Set.mem_univ b))
    let i₀ := S.min' hSne
    have hi₀ : i₀ ∈ S := S.min'_mem hSne
    refine ⟨e.symm i₀, ⟨(Finset.mem_filter.mp hi₀).2, fun b hb ↦ ?_⟩, fun a' ha' ↦ ?_⟩
    · by_contra hnot_lt
      have hle : posteriorLoss P μ η ℓ n x b ≤ posteriorLoss P μ η ℓ n x (e.symm i₀) :=
        not_lt.mp hnot_lt
      have hbS : e b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c ↦ by
        rw [Equiv.symm_apply_apply]
        exact le_trans hle ((Finset.mem_filter.mp hi₀).2 c)⟩
      have hmin_le : i₀ ≤ e b := S.min'_le (e b) hbS
      rw [Equiv.apply_symm_apply] at hb
      exact not_lt_of_ge hmin_le hb
    · have ha'S : e a' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [Equiv.symm_apply_apply] using ha'.1⟩
      have h1 : i₀ ≤ e a' := S.min'_le (e a') ha'S
      have h2 : ¬ i₀ < e a' := by
        intro hlt
        have hlt' : e (e.symm i₀) < e a' := by simpa using hlt
        exact not_le_of_gt (ha'.2 (e.symm i₀) hlt') ((Finset.mem_filter.mp hi₀).2 a')
      have heq_i : e a' = i₀ := le_antisymm (not_lt.mp h2) h1
      exact (e.symm_apply_apply a').symm.trans (congrArg e.symm heq_i)
  let f : (Fin n → X) → A := fun x ↦ Classical.choose (hex_unique x)
  have hf_spec (x : Fin n → X) : IsOptAt x (f x) := (Classical.choose_spec (hex_unique x)).1
  have hf_eq (x : Fin n → X) (a : A) : f x = a ↔ IsOptAt x a :=
    ⟨fun h ↦ h ▸ hf_spec x, fun ha ↦ ((Classical.choose_spec (hex_unique x)).2 a ha).symm⟩
  refine ⟨f, ?_, fun x ↦ ?_⟩
  · intro a
    have hset : f ⁻¹' {a} =
        (⋂ b : A, {x | posteriorLoss P μ η ℓ n x a ≤ posteriorLoss P μ η ℓ n x b}) ∩
          (⋂ b ∈ {b : A | e b < e a},
            {x | posteriorLoss P μ η ℓ n x a < posteriorLoss P μ η ℓ n x b}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hf_eq, IsOptAt, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    refine (MeasurableSet.iInter fun b ↦ measurableSet_le (hmeas_post a) (hmeas_post b)).inter
      (MeasurableSet.biInter (Set.toFinite _).countable fun b _ ↦
        measurableSet_lt (hmeas_post a) (hmeas_post b))
  · refine le_antisymm ?_
      (csInf_le ((Set.toFinite _).bddBelow) (Set.mem_image_of_mem _ (Set.mem_univ (f x))))
    have hne : (posteriorLoss P μ η ℓ n x '' Set.univ).Nonempty :=
      Set.Nonempty.image _ Set.univ_nonempty
    refine le_csInf hne ?_
    rintro _ ⟨b, -, rfl⟩
    exact (hf_spec x).1 b

private lemma integrable_sum_jointDensity_comp [Fintype H] [Finite A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h : H, P h ≪ μ)
    (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ) {f : (Fin n → X) → A} (hf : IsDecisionRule n f) :
    Integrable (fun x : Fin n → X ↦ ∑ h : H, jointDensity P μ η n h x * ℓ h (f x))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  refine integrable_finsetSum _ fun h _ ↦ ?_
  obtain ⟨hint_h, -⟩ := integral_pi_eq_integral_prodFn_rnDensity (hdom h) n
    (hf.measurable_comp (ℓ h)) (IsDecisionRule.bdd_comp f (ℓ h))
  exact (hint_h.const_mul (η h)).congr
    (ae_of_all _ fun x ↦ by simp [jointDensity_def, mul_assoc])

/-- **Pointwise minimum integral formula for the optimal Bayes risk (Equations (18)–(19),
`main.tex:283–288`).** For any $\sigma$-finite measure $\mu$ dominating all $P_h$, the optimal Bayes
risk equals
$R_n(P, \eta, \ell) =
\int \left(\min_{a \in \mathcal{A}} \sum_{h \in \mathcal{H}} p(h, x^n) \ell(h, a)\right)
d\mu^{\otimes n}(x^n)$. -/
theorem optBayesRisk_eq_integral_sInf_sum_jointDensity [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h : H, P h ≪ μ)
    (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ) :
    optBayesRisk P η ℓ n =
      ∫ x : Fin n → X, sInf ((fun a : A ↦ ∑ h : H, jointDensity P μ η n h x * ℓ h a) '' Set.univ)
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨fStar, hfStar_rule, hfStar_opt⟩ := exists_optimal_decisionRule P μ η ℓ n
  have hfStar_risk : bayesRisk P η ℓ n fStar =
      ∫ x : Fin n → X, minPosteriorLoss P μ η ℓ n x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    rw [bayesRisk_eq_integral_sum_jointDensity P μ hdom η ℓ n hfStar_rule]
    exact integral_congr_ae (ae_of_all _ fun x ↦ hfStar_opt x)
  have hint_fStar : Integrable (fun x : Fin n → X ↦ minPosteriorLoss P μ η ℓ n x)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    (integrable_sum_jointDensity_comp P μ hdom η ℓ n hfStar_rule).congr
      (ae_of_all _ fun x ↦ hfStar_opt x)
  change optBayesRisk P η ℓ n =
    ∫ x : Fin n → X, minPosteriorLoss P μ η ℓ n x ∂(Measure.pi fun _ : Fin n ↦ μ)
  rw [← hfStar_risk, optBayesRisk_def]
  have hle_all : ∀ f, IsDecisionRule n f → bayesRisk P η ℓ n fStar ≤ bayesRisk P η ℓ n f := by
    intro f hf
    rw [hfStar_risk, bayesRisk_eq_integral_sum_jointDensity P μ hdom η ℓ n hf]
    refine integral_mono hint_fStar
      (integrable_sum_jointDensity_comp P μ hdom η ℓ n hf) fun x ↦ ?_
    exact csInf_le ((Set.toFinite _).bddBelow) (Set.mem_image_of_mem _ (Set.mem_univ (f x)))
  refine le_antisymm (csInf_le ⟨bayesRisk P η ℓ n fStar, ?_⟩ ⟨fStar, hfStar_rule, rfl⟩)
    (le_csInf ⟨bayesRisk P η ℓ n fStar, fStar, hfStar_rule, rfl⟩ ?_)
  · rintro _ ⟨f, hf, rfl⟩
    exact hle_all f hf
  · rintro _ ⟨f, hf, rfl⟩
    exact hle_all f hf

/-- **Optimal Bayes risk decomposition (Equation (4), `main.tex:129`).**
$R_n(P, \eta, \ell) =
\sum_{h \in \mathcal{H}} \eta(h) \ell^*(h) + R_n(P, \eta, \ell^{\mathrm{reg}})$. -/
theorem optBayesRisk_eq_sum_minLoss_add_regretLoss [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)] (η : H → ℝ)
    (ℓ : H → A → ℝ) (n : ℕ) :
    optBayesRisk P η ℓ n =
      (∑ h : H, η h * minLoss ℓ h) + optBayesRisk P η (regretLoss ℓ) n := by
  let μ := domMeasure P Finset.univ
  have hdom : ∀ h : H, P h ≪ μ := fun h ↦ absolutelyContinuous_domMeasure P (Finset.mem_univ h)
  obtain ⟨f₀, hf₀, hf₀_opt⟩ := exists_optimal_decisionRule P μ η (regretLoss ℓ) n
  have hf₀_min : ∀ f, IsDecisionRule n f →
      bayesRisk P η (regretLoss ℓ) n f₀ ≤ bayesRisk P η (regretLoss ℓ) n f := by
    intro f hf
    rw [bayesRisk_eq_integral_sum_jointDensity P μ hdom η (regretLoss ℓ) n hf₀,
      bayesRisk_eq_integral_sum_jointDensity P μ hdom η (regretLoss ℓ) n hf]
    refine integral_mono (integrable_sum_jointDensity_comp P μ hdom η (regretLoss ℓ) n hf₀)
      (integrable_sum_jointDensity_comp P μ hdom η (regretLoss ℓ) n hf) fun x ↦ ?_
    change posteriorLoss P μ η (regretLoss ℓ) n x (f₀ x) ≤
      posteriorLoss P μ η (regretLoss ℓ) n x (f x)
    rw [hf₀_opt x]
    exact csInf_le ((Set.toFinite _).bddBelow) (Set.mem_image_of_mem _ (Set.mem_univ (f x)))
  have hopt_reg : optBayesRisk P η (regretLoss ℓ) n = bayesRisk P η (regretLoss ℓ) n f₀ := by
    rw [optBayesRisk_def]
    refine le_antisymm (csInf_le ⟨bayesRisk P η (regretLoss ℓ) n f₀, ?_⟩ ⟨f₀, hf₀, rfl⟩)
      (le_csInf ⟨bayesRisk P η (regretLoss ℓ) n f₀, f₀, hf₀, rfl⟩ ?_)
    · rintro _ ⟨f, hf, rfl⟩
      exact hf₀_min f hf
    · rintro _ ⟨f, hf, rfl⟩
      exact hf₀_min f hf
  have hopt_ℓ : optBayesRisk P η ℓ n = bayesRisk P η ℓ n f₀ := by
    rw [optBayesRisk_def]
    refine le_antisymm (csInf_le ⟨bayesRisk P η ℓ n f₀, ?_⟩ ⟨f₀, hf₀, rfl⟩)
      (le_csInf ⟨bayesRisk P η ℓ n f₀, f₀, hf₀, rfl⟩ ?_)
    · rintro _ ⟨f, hf, rfl⟩
      rw [bayesRisk_eq_sum_minLoss_add_regretLoss P η ℓ n hf₀,
        bayesRisk_eq_sum_minLoss_add_regretLoss P η ℓ n hf]
      linarith [hf₀_min f hf]
    · rintro _ ⟨f, hf, rfl⟩
      rw [bayesRisk_eq_sum_minLoss_add_regretLoss P η ℓ n hf₀,
        bayesRisk_eq_sum_minLoss_add_regretLoss P η ℓ n hf]
      linarith [hf₀_min f hf]
  rw [hopt_ℓ, hopt_reg, bayesRisk_eq_sum_minLoss_add_regretLoss P η ℓ n hf₀]

/-- **Equivalence of optimal decision rules for $\ell$ and $\ell^{\mathrm{reg}}$
(`main.tex:131`).** A measurable decision rule $f$ achieves the optimal Bayes risk under $\ell$ if
and only if it achieves the optimal Bayes regret under $\ell^{\mathrm{reg}}$. -/
theorem bayesRisk_eq_optBayesRisk_iff_regretLoss [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)] (η : H → ℝ)
    (ℓ : H → A → ℝ) (n : ℕ) {f : (Fin n → X) → A} (hf : IsDecisionRule n f) :
    bayesRisk P η ℓ n f = optBayesRisk P η ℓ n ↔
      bayesRisk P η (regretLoss ℓ) n f = optBayesRisk P η (regretLoss ℓ) n := by
  rw [bayesRisk_eq_sum_minLoss_add_regretLoss P η ℓ n hf,
    optBayesRisk_eq_sum_minLoss_add_regretLoss P η ℓ n, add_right_inj]

/-- The optimal Bayes regret $R_n(P, \eta, \ell^{\mathrm{reg}})$ is nonnegative whenever
$\eta(h) \ge 0$ for all $h \in \mathcal{H}$. -/
theorem optBayesRisk_regretLoss_nonneg [Fintype H] [Finite A] [Nonempty A]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 ≤ η h) (ℓ : H → A → ℝ) (n : ℕ) :
    0 ≤ optBayesRisk P η (regretLoss ℓ) n := by
  let μ := domMeasure P Finset.univ
  have hdom : ∀ h : H, P h ≪ μ := fun h ↦ absolutelyContinuous_domMeasure P (Finset.mem_univ h)
  rw [optBayesRisk_eq_integral_sInf_sum_jointDensity P μ hdom η (regretLoss ℓ) n]
  refine integral_nonneg fun x ↦ ?_
  have hne : ((fun a : A ↦
      ∑ h : H, jointDensity P μ η n h x * regretLoss ℓ h a) '' Set.univ).Nonempty :=
    Set.Nonempty.image _ Set.univ_nonempty
  refine le_csInf hne ?_
  rintro _ ⟨a, -, rfl⟩
  exact Finset.sum_nonneg fun h _ ↦
    mul_nonneg (jointDensity_nonneg P μ (hη h) n x) (regretLoss_nonneg ℓ h a)

end ProblemFormulation

/-! ### Section III-A, III-B, III-C: Multivariate Chernoff Information, Hypothesis Testing,
and Hypothesis Exclusion -/

section ChernoffAndSpecialCases

variable {H X : Type*} [MeasurableSpace X]

/-- Real power $x^y$ with the paper's $0^0 = 0$ convention for the multivariate Chernoff integrand
(Definition 1, `main.tex:144`): equal to $0$ when $x \le 0$ and to $x^y$ when $x > 0$. -/
noncomputable def chernoffPow (x y : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x ^ y

lemma chernoffPow_def (x y : ℝ) :
    chernoffPow x y = if x ≤ 0 then 0 else x ^ y := rfl

@[simp, grind =]
theorem chernoffPow_of_nonpos {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    chernoffPow x y = 0 := by
  simp [chernoffPow_def, hx]

theorem chernoffPow_zero_left (y : ℝ) : chernoffPow 0 y = 0 := by
  simp

theorem chernoffPow_of_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    chernoffPow x y = x ^ y := by
  have hnot : ¬ x ≤ 0 := not_le.mpr hx
  simp [chernoffPow_def, hnot]

theorem chernoffPow_nonneg (x y : ℝ) : 0 ≤ chernoffPow x y := by
  rw [chernoffPow_def]
  split_ifs with hx
  · exact le_rfl
  · exact Real.rpow_nonneg (not_le.mp hx).le y

/-- For any finite subset $T \subseteq \mathcal{H}$, density family
$p : \mathcal{H} \to \mathbb{R}$, and weight vector $s : \mathcal{H} \to \mathbb{R}$, the product
$\prod_{h \in T} p(h)^{s(h)}$ under the $0^0 = 0$ convention equals
$\exp(\sum_{h \in T} s(h) \log p(h))$ if $p(h) > 0$ for all $h \in T$, and $0$ otherwise. -/
theorem prod_chernoffPow_eq (T : Finset H) (p s : H → ℝ) :
    (∏ h ∈ T, chernoffPow (p h) (s h)) =
      if ∀ h ∈ T, 0 < p h then Real.exp (∑ h ∈ T, s h * Real.log (p h)) else 0 := by
  split_ifs with hpos
  · have hterm : ∀ h ∈ T, chernoffPow (p h) (s h) = Real.exp (s h * Real.log (p h)) := by
      intro h hh
      rw [chernoffPow_of_pos (hpos h hh), Real.rpow_def_of_pos (hpos h hh), mul_comm]
    rw [Finset.prod_congr rfl hterm, ← Real.exp_sum]
  · push Not at hpos
    obtain ⟨h₀, hh₀, hp₀⟩ := hpos
    exact Finset.prod_eq_zero hh₀ (chernoffPow_of_nonpos hp₀ (s h₀))

/-- The multivariate Chernoff integral $\int \left(\prod_{h \in T} p_h(x)^{s(h)}\right) d\mu(x)$
with respect to a dominating measure $\mu$ on $\mathcal{X}$ (`main.tex:141`). -/
noncomputable def chernoffIntegralWith (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (s : H → ℝ) : ℝ :=
  ∫ x : X, (∏ h ∈ T, chernoffPow (rnDensity (P h) μ x) (s h)) ∂μ

lemma chernoffIntegralWith_def (P : H → Measure X) (μ : Measure X)
    (T : Finset H) (s : H → ℝ) :
    chernoffIntegralWith P μ T s =
      ∫ x : X, (∏ h ∈ T, chernoffPow (rnDensity (P h) μ x) (s h)) ∂μ := rfl

/-- The multivariate Chernoff integral $\int \left(\prod_{h \in T} p_h(x)^{s(h)}\right) d\mu_T(x)$
evaluated with respect to the canonical dominating measure $\mu_T = \sum_{h \in T} P_h$. -/
noncomputable def chernoffIntegral (P : H → Measure X) (T : Finset H) (s : H → ℝ) : ℝ :=
  chernoffIntegralWith P (domMeasure P T) T s

lemma chernoffIntegral_def (P : H → Measure X) (T : Finset H) (s : H → ℝ) :
    chernoffIntegral P T s = chernoffIntegralWith P (domMeasure P T) T s := rfl

/-- The *multivariate Chernoff affinity*
$\inf_{s \in \Delta_T} \int \left(\prod_{h \in T} p_h(x)^{s(h)}\right) d\mu(x)$ of a finite family
of probability measures $\{P_h\}_{h \in T}$. -/
noncomputable def chernoffAffinity (P : H → Measure X) (T : Finset H) : ℝ :=
  sInf (chernoffIntegral P T '' simplexOn T)

lemma chernoffAffinity_def (P : H → Measure X) (T : Finset H) :
    chernoffAffinity P T = sInf (chernoffIntegral P T '' simplexOn T) := rfl

/-- **Multivariate Chernoff information (Definition 1, ,
`main.tex:136–145`).**
$C(\{P_h\}_{h \in T}) :=
-\log \inf_{s \in \Delta_T} \int \left(\prod_{h \in T} p_h(x)^{s(h)}\right) d\mu(x) \in
\overline{\mathbb{R}}$, taking the extended value $+\infty$ (`⊤`) when the multivariate Chernoff
affinity vanishes (mutually disjoint common support). -/
noncomputable def multChernoffInfo (P : H → Measure X) (T : Finset H) : EReal :=
  -ENNReal.log (ENNReal.ofReal (chernoffAffinity P T))

lemma multChernoffInfo_def (P : H → Measure X) (T : Finset H) :
    multChernoffInfo P T = -ENNReal.log (ENNReal.ofReal (chernoffAffinity P T)) := rfl

/-- When the multivariate Chernoff affinity vanishes, $C(\{P_h\}_{h \in T}) = +\infty$. -/
theorem multChernoffInfo_eq_top_of_chernoffAffinity_eq_zero (P : H → Measure X) {T : Finset H}
    (h0 : chernoffAffinity P T = 0) :
    multChernoffInfo P T = ⊤ := by
  rw [multChernoffInfo_def, h0, ENNReal.ofReal_zero, ENNReal.log_zero]
  rfl

/-- When the multivariate Chernoff affinity is strictly positive, $C(\{P_h\}_{h \in T})$ equals the
finite real number $-\log \mathrm{chernoffAffinity}\, P\, T$. -/
theorem multChernoffInfo_eq_neg_log_of_pos (P : H → Measure X) {T : Finset H}
    (hpos : 0 < chernoffAffinity P T) :
    multChernoffInfo P T = ((-Real.log (chernoffAffinity P T) : ℝ) : EReal) := by
  rw [multChernoffInfo_def, ENNReal.log_ofReal_of_pos hpos, EReal.coe_neg]

/-- The multivariate Chernoff information equals $+\infty$ if and only if the multivariate Chernoff
affinity is nonpositive (equivalently, zero). -/
theorem multChernoffInfo_eq_top_iff (P : H → Measure X) (T : Finset H) :
    multChernoffInfo P T = ⊤ ↔ chernoffAffinity P T ≤ 0 := by
  rw [multChernoffInfo_def, EReal.neg_eq_top_iff, ENNReal.log_eq_bot_iff, ENNReal.ofReal_eq_zero]

/-- Pointwise homogeneity of `∏ h ∈ T, chernoffPow (a h * c) (s h)` for $c \ge 0$ and
$s \in \Delta_T$ on a nonempty finite set $T$. -/
theorem prod_chernoffPow_mul_const {T : Finset H} (hT : T.Nonempty) (a s : H → ℝ)
    (hs : s ∈ simplexOn T) {c : ℝ} (hc : 0 ≤ c) :
    (∏ h ∈ T, chernoffPow (a h * c) (s h)) = (∏ h ∈ T, chernoffPow (a h) (s h)) * c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨h₀, hh₀⟩ := hT
    rw [mul_zero, Finset.prod_eq_zero hh₀ (by simp)]
  · by_cases hpos : ∀ h ∈ T, 0 < a h
    · have hpos' : ∀ h ∈ T, 0 < a h * c := fun h hh ↦ mul_pos (hpos h hh) hc_pos
      have h1 : (∏ h ∈ T, chernoffPow (a h * c) (s h)) =
          Real.exp (∑ h ∈ T, s h * Real.log (a h * c)) := by
        rw [prod_chernoffPow_eq, ite_eq_left hpos']
      have h2 : (∏ h ∈ T, chernoffPow (a h) (s h)) =
          Real.exp (∑ h ∈ T, s h * Real.log (a h)) := by
        rw [prod_chernoffPow_eq, ite_eq_left hpos]
      rw [h1, h2]
      have hsum : (∑ h ∈ T, s h * Real.log (a h * c)) =
          (∑ h ∈ T, s h * Real.log (a h)) + Real.log c := by
        have hcongr : ∀ h ∈ T, s h * Real.log (a h * c) =
            s h * Real.log (a h) + s h * Real.log c := fun h hh ↦ by
          rw [Real.log_mul (hpos h hh).ne' hc_pos.ne', mul_add]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, hs.2.2, one_mul]
      rw [hsum, Real.exp_add, Real.exp_log hc_pos]
    · push Not at hpos
      obtain ⟨h₀, hh₀, ha₀⟩ := hpos
      have hac₀ : a h₀ * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha₀ hc_pos.le
      rw [Finset.prod_eq_zero hh₀ (chernoffPow_of_nonpos hac₀ _),
        Finset.prod_eq_zero hh₀ (chernoffPow_of_nonpos ha₀ _), zero_mul]

/-- **Dominating-measure invariance of the multivariate Chernoff integral.** For any $\sigma$-finite
measure $\mu$ dominating $P_h$ for all $h \in T$ ($T \neq \emptyset$) and any $s \in \Delta_T$,
`chernoffIntegralWith P μ T s = chernoffIntegral P T s`. -/
theorem chernoffIntegralWith_eq_chernoffIntegral (P : H → Measure X) [∀ h, IsFiniteMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {T : Finset H} (hT : T.Nonempty)
    (hdom : ∀ h ∈ T, P h ≪ μ) {s : H → ℝ} (hs : s ∈ simplexOn T) :
    chernoffIntegralWith P μ T s = chernoffIntegral P T s := by
  let μ₀ := domMeasure P T
  let ρ := μ + μ₀
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right μ₀
  have hμ₀ρ : μ₀ ≪ ρ := by
    change μ₀ ≪ μ + μ₀
    rw [add_comm μ μ₀]
    exact Measure.AbsolutelyContinuous.rfl.add_right μ
  have hstep : ∀ (ν : Measure X) [SigmaFinite ν], (∀ h ∈ T, P h ≪ ν) → ν ≪ ρ →
      chernoffIntegralWith P ν T s = chernoffIntegralWith P ρ T s := by
    intro ν _ hPν hνρ
    rw [chernoffIntegralWith_def, chernoffIntegralWith_def, integral_rnDensity_mul hνρ]
    have hae_all : ∀ᵐ x ∂ρ, ∀ h ∈ (T : Set H),
        rnDensity (P h) ρ x = rnDensity (P h) ν x * rnDensity ν ρ x := by
      rw [ae_ball_iff (Finset.finite_toSet T).countable]
      intro h hh
      filter_upwards [Measure.rnDeriv_mul_rnDeriv (hPν h hh)] with x hmul
      rw [rnDensity_def, ← hmul, Pi.mul_apply, ENNReal.toReal_mul, ← rnDensity_def, ← rnDensity_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_all] with x hx
    rw [mul_comm (rnDensity ν ρ x),
      ← prod_chernoffPow_mul_const hT (fun h ↦ rnDensity (P h) ν x) s hs (rnDensity_nonneg ν ρ x)]
    exact Finset.prod_congr rfl fun h hh ↦ by rw [hx h hh]
  have hdom₀ : ∀ h ∈ T, P h ≪ μ₀ := fun h hh ↦ absolutelyContinuous_domMeasure P hh
  rw [chernoffIntegral_def, hstep μ hdom hμρ, hstep μ₀ hdom₀ hμ₀ρ]

/-- **Dominating-measure invariance of the multivariate Chernoff information (Definition 1,
).** For any $\sigma$-finite measure $\mu$ dominating $P_h$ for all
$h \in T$ ($T \neq \emptyset$),
$C(\{P_h\}_{h \in T}) =
-\log \inf_{s \in \Delta_T} \int \left(\prod_{h \in T} (dP_h/d\mu)^{s(h)}\right) d\mu$ in
$\overline{\mathbb{R}} = [-\infty, +\infty]$. -/
theorem multChernoffInfo_eq_of_dominating (P : H → Measure X) [∀ h, IsFiniteMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {T : Finset H} (hT : T.Nonempty)
    (hdom : ∀ h ∈ T, P h ≪ μ) :
    multChernoffInfo P T =
      -ENNReal.log (ENNReal.ofReal (sInf (chernoffIntegralWith P μ T '' simplexOn T))) := by
  rw [multChernoffInfo_def, chernoffAffinity_def]
  congr 4
  exact Set.image_congr fun s hs ↦
    (chernoffIntegralWith_eq_chernoffIntegral P μ hT hdom hs).symm

/-- **Symmetric multiple hypothesis testing loss (`main.tex:148`).**
$\ell_{\mathrm{HT}(\mathcal{H})}(h, a) := \mathbbm{1}(h \neq a)$. -/
def htLoss [DecidableEq H] (h a : H) : ℝ :=
  if h ≠ a then 1 else 0

lemma htLoss_def [DecidableEq H] (h a : H) :
    htLoss h a = if h ≠ a then 1 else 0 := rfl

@[simp, grind =]
theorem htLoss_self [DecidableEq H] (h : H) : htLoss h h = 0 := by
  simp [htLoss_def]

theorem htLoss_of_ne [DecidableEq H] {h a : H} (hne : h ≠ a) : htLoss h a = 1 := by
  simp [htLoss_def, hne]

theorem htLoss_nonneg [DecidableEq H] (h a : H) : 0 ≤ htLoss h a := by
  rw [htLoss_def]
  split_ifs <;> norm_num

/-- For symmetric multiple hypothesis testing, $\ell_{\mathrm{HT}(\mathcal{H})}^*(h) = 0$ for all
$h \in \mathcal{H}$ (`main.tex:149`). -/
@[simp]
theorem minLoss_htLoss [Finite H] [DecidableEq H] (h : H) :
    minLoss (htLoss (H := H)) h = 0 := by
  refine le_antisymm ?_ ?_
  · calc
      minLoss (htLoss (H := H)) h ≤ htLoss h h := minLoss_le htLoss h h
      _ = 0 := htLoss_self h
  · refine le_csInf ⟨htLoss h h, h, Set.mem_univ h, rfl⟩ ?_
    rintro _ ⟨a, -, rfl⟩
    exact htLoss_nonneg h a

/-- For symmetric multiple hypothesis testing, $\ell_{\mathrm{HT}(\mathcal{H})}^{\mathrm{reg}} =
\ell_{\mathrm{HT}(\mathcal{H})}$ (`main.tex:149`). -/
@[simp]
theorem regretLoss_htLoss [Finite H] [DecidableEq H] :
    regretLoss (htLoss (H := H)) = htLoss := by
  ext h a
  simp [regretLoss_def]

/-- **Hypothesis exclusion loss (`main.tex:160`).**
$\ell_{\mathrm{HE}(\mathcal{H})}(h, a) := \mathbbm{1}(h = a)$. -/
def heLoss [DecidableEq H] (h a : H) : ℝ :=
  if h = a then 1 else 0

lemma heLoss_def [DecidableEq H] (h a : H) :
    heLoss h a = if h = a then 1 else 0 := rfl

@[simp, grind =]
theorem heLoss_self [DecidableEq H] (h : H) : heLoss h h = 1 := by
  simp [heLoss_def]

theorem heLoss_of_ne [DecidableEq H] {h a : H} (hne : h ≠ a) : heLoss h a = 0 := by
  simp [heLoss_def, hne]

theorem heLoss_nonneg [DecidableEq H] (h a : H) : 0 ≤ heLoss h a := by
  rw [heLoss_def]
  split_ifs <;> norm_num

/-- For hypothesis exclusion on a state space with at least two states (`[Nontrivial H]`),
$\ell_{\mathrm{HE}(\mathcal{H})}^*(h) = 0$ for all $h \in \mathcal{H}$ (`main.tex:161`). -/
@[simp]
theorem minLoss_heLoss [Finite H] [Nontrivial H] [DecidableEq H] (h : H) :
    minLoss (heLoss (H := H)) h = 0 := by
  obtain ⟨a, ha⟩ := exists_ne h
  refine le_antisymm ?_ ?_
  · calc
      minLoss (heLoss (H := H)) h ≤ heLoss h a := minLoss_le heLoss h a
      _ = 0 := heLoss_of_ne ha.symm
  · refine le_csInf ⟨heLoss h a, a, Set.mem_univ a, rfl⟩ ?_
    rintro _ ⟨b, -, rfl⟩
    exact heLoss_nonneg h b

/-- For hypothesis exclusion on a state space with at least two states (`[Nontrivial H]`),
$\ell_{\mathrm{HE}(\mathcal{H})}^{\mathrm{reg}} = \ell_{\mathrm{HE}(\mathcal{H})}$
(`main.tex:161`). -/
@[simp]
theorem regretLoss_heLoss [Finite H] [Nontrivial H] [DecidableEq H] :
    regretLoss (heLoss (H := H)) = heLoss := by
  ext h a
  simp [regretLoss_def]

end ChernoffAndSpecialCases

end Papers.arxiv_2606_08895
