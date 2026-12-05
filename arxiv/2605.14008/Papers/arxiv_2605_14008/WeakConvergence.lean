module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import Papers.arxiv_2605_14008.KdeWeakConvergence

import PaperLib.MeasureTheory.MeasurableSpace.PolishLimit

/-!
# Recursive Characteristic Function Martingales, Measurability, and Theorem 2

This module formalizes Section 3.5 of Torey Hilbert,
*Predictive Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`), establishes strict
measurability of the KDE and recursive predictive and limit random probability measures, and
proves Theorem 2. The shared characteristic-function martingale
and KDE weak-convergence machinery is re-exported from
`Papers.arxiv_2605_14008.KdeWeakConvergence`.

## Main declarations

- `Papers.arxiv_2605_14008.recursiveCharFun`,
  `Papers.arxiv_2605_14008.recursiveMartingale`,
  `Papers.arxiv_2605_14008.condExp_cexp_inner_recursiveProcess_succ`,
  `Papers.arxiv_2605_14008.condExp_recursiveCharFun_succ`,
  `Papers.arxiv_2605_14008.martingale_shifted_recursiveMartingale`,
  `Papers.arxiv_2605_14008.ae_tendsto_recursiveCharFun`: recursive characteristic-function
  martingale $\tilde{S}_n(t) = \tilde{c}_n(t) \tilde{\phi}_n(t)$ and its almost-sure convergence.
- `Papers.arxiv_2605_14008.recursiveLimitProbMeasure`,
  `Papers.arxiv_2605_14008.recursiveLimitMeasure`,
  `Papers.arxiv_2605_14008.ae_tendsto_recursivePredProbMeasure`: limiting random probability
  measure $\tilde{P}$ and almost-sure weak convergence $\tilde{P}_n \xrightarrow{\text{weak}}
  \tilde{P}$.
- `Papers.arxiv_2605_14008.measurable_kdeKernelComponent_apply`,
  `Papers.arxiv_2605_14008.measurable_kdePredProbMeasure_processSigma`,
  `Papers.arxiv_2605_14008.measurable_kdePredProbMeasure`,
  `Papers.arxiv_2605_14008.measurable_recursivePredProbMeasure_processSigma`,
  `Papers.arxiv_2605_14008.measurable_recursivePredProbMeasure`,
  `Papers.arxiv_2605_14008.measurable_kdeLimitProbMeasure_iSup_processSigma`,
  `Papers.arxiv_2605_14008.measurable_kdeLimitProbMeasure`,
  `Papers.arxiv_2605_14008.measurable_recursiveLimitProbMeasure_iSup_processSigma`,
  `Papers.arxiv_2605_14008.measurable_recursiveLimitProbMeasure`: strict measurability (both
  adapted to $\mathcal{F}_n$ / $\bigvee_n \mathcal{F}_n$ and ambient) of the predictive and
  limiting random probability measures.
- `Papers.arxiv_2605_14008.thm_recursive_conv`: existential measurable probability-one phrasing
  of Theorem 2.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 2, Theorem 1 & Theorem 2 (`\label{thm-kde-conv}`,
    lines 146–152): `measurable_kdeLimitProbMeasure`, `measurable_recursiveLimitProbMeasure`,
    `recursiveLimitProbMeasure`, `recursiveLimitMeasure`, `ae_tendsto_recursivePredProbMeasure`,
    `thm_recursive_conv`.
  - Section 3.5 (`\subsection{Convergence of recursive process characteristic functions}`,
    lines 243–265): `recursiveCharFun`, `recursiveCharFun_eq`,
    `condExp_cexp_inner_recursiveProcess_succ`, `condExp_recursiveCharFun_succ`,
    `recursiveMartingale`, `condExp_recursiveMartingale_succ`,
    `martingale_shifted_recursiveMartingale`, `ae_tendsto_recursiveCharFun`,
    `ae_tendsto_recursivePredProbMeasure`.

## Formalization Notes

None.
-/

public section

open Filter Finset Complex MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_14008

variable {Ω E : Type*}

/-! ## Section 3.5: Convergence of recursive process characteristic functions -/

section RecursiveCharFun

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The characteristic function process $\tilde{\phi}_n(t)(\omega) :=
\phi_{\tilde{P}_n(\omega)}(t)$ of the recursive kernel predictive measure $\tilde{P}_n$ at
frequency $t \in E$ (Section 3.5, lines 244–247). -/
noncomputable def recursiveCharFun (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) : ℂ :=
  charFun (recursivePredMeasure K h (recursiveProcess h Y M) n ω) t

omit mΩ [BorelSpace E] in
theorem recursiveCharFun_def (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) :
    recursiveCharFun K h Y M t n ω =
      charFun (recursivePredMeasure K h (recursiveProcess h Y M) n ω) t := by
  rfl

omit mΩ in
/-- Explicit sum representation of $\tilde{\phi}_n(t)$ for $n \ge 1$ (Section 3.5, line 246):
$\tilde{\phi}_n(t) = \frac{1}{n} \sum_{k=1}^n \exp(i \langle \tilde{X}_k, t \rangle)
\phi_K(h_k t)$. -/
theorem recursiveCharFun_eq (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    recursiveCharFun K h Y M t n ω =
      ((n : ℂ)⁻¹) *
        ∑ k ∈ Icc 1 n, cexp (⟪recursiveProcess h Y M k ω, t⟫ * I) * charFun K (h k • t) :=
  charFun_recursivePredMeasure K h (recursiveProcess h Y M) hn ω t

omit mΩ in
/-- Uniform bound $|\tilde{\phi}_n(t)(\omega)| \le 1$ for all $n \in \mathbb{N}$ and
$\omega \in \Omega$. -/
theorem norm_recursiveCharFun_le_one (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) :
    ‖recursiveCharFun K h Y M t n ω‖ ≤ 1 :=
  norm_charFun_le_one t

omit mΩ in
/-- Adaptedness of $\tilde{\phi}_k(t)$ to $\mathcal{F}_n$ for $k \le n$. -/
theorem stronglyMeasurable_recursiveCharFun_processSigma [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) {k n : ℕ} (hkn : k ≤ n) :
    StronglyMeasurable[processSigma Y M n] (recursiveCharFun K h Y M t k) := by
  rcases k with _ | k
  · have hzero : recursiveCharFun K h Y M t 0 =
        fun _ ↦ charFun (kdeKernelComponent K 0 (h 1)) t := by
      ext ω
      simp [recursiveCharFun, recursivePredMeasure_def]
    rw [hzero]
    exact stronglyMeasurable_const
  · have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have h_eq : recursiveCharFun K h Y M t (k + 1) =
        fun ω ↦ ((k + 1 : ℕ) : ℂ)⁻¹ *
          ∑ j ∈ Icc 1 (k + 1),
            cexp (⟪recursiveProcess h Y M j ω, t⟫ * I) * charFun K (h j • t) := by
      ext ω
      exact recursiveCharFun_eq K h Y M t hk1 ω
    rw [h_eq]
    refine stronglyMeasurable_const.mul
      (Finset.stronglyMeasurable_fun_sum (Icc 1 (k + 1)) fun j hj ↦ ?_)
    have h_cont : Continuous (fun x : E ↦ cexp (⟪x, t⟫ * I)) := by fun_prop
    exact (h_cont.comp_stronglyMeasurable
      (stronglyMeasurable_recursiveProcess_processSigma h Y M
        ((mem_Icc.mp hj).2.trans hkn))).mul stronglyMeasurable_const

/-- Integrability of $\tilde{\phi}_n(t)$ under $P$. -/
theorem integrable_recursiveCharFun [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (t : E) (n : ℕ) :
    Integrable (recursiveCharFun K h Y M t n) P :=
  Integrable.of_bound
    ((stronglyMeasurable_recursiveCharFun_processSigma K h Y M t le_rfl).mono
      (processSigma_le hY_meas hM_meas n)).aestronglyMeasurable
    1 (ae_of_all _ (norm_recursiveCharFun_le_one K h Y M t n))

omit mΩ [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise decomposition of $\exp(i \langle \tilde{X}_{n+1}(\omega), t \rangle)$ over the
parent selector $\mathrm{parentIdx}\ n\ (M_n(\omega)) \in \{1, \ldots, n\}$. -/
theorem cexp_inner_recursiveProcess_succ_eq_sum (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    cexp (⟪recursiveProcess h Y M (n + 1) ω, t⟫ * I) =
      ∑ j ∈ Icc 1 n,
        cexp (⟪recursiveProcess h Y M j ω, t⟫ * I) *
          (cexp (⟪h j • Y n ω, t⟫ * I) *
            {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℂ)) ω) := by
  have hj_mem : parentIdx n (M n ω) ∈ Icc 1 n := parentIdx_mem_Icc hn (M n ω)
  rw [Finset.sum_eq_single (parentIdx n (M n ω))]
  · have hmem : ω ∈ {ω' : Ω | parentIdx n (M n ω') = parentIdx n (M n ω)} := rfl
    rw [Set.indicator_of_mem hmem, mul_one, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, ← inner_add_left, ← recursiveProcess_succ h Y M hn ω]
  · intro j _ hj_ne
    have hnotmem : ω ∉ {ω' : Ω | parentIdx n (M n ω') = j} := fun h_eq ↦ hj_ne h_eq.symm
    rw [Set.indicator_of_notMem hnotmem, mul_zero, mul_zero]
  · intro hnot
    exact (hnot hj_mem).elim

/-- Conditional expectation of $\exp(i \langle \tilde{X}_{n+1}, t \rangle)$ given $\mathcal{F}_n$
(Section 3.5, lines 244 and 250):
$\mathbb{E}[\exp(i \langle \tilde{X}_{n+1}, t \rangle) \mid \mathcal{F}_n] = \tilde{\phi}_n(t)$
almost surely for $n \ge 1$. -/
theorem condExp_cexp_inner_recursiveProcess_succ [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ cexp (⟪recursiveProcess h Y M (n + 1) ω, t⟫ * I) | processSigma Y M n] =ᵐ[P]
      recursiveCharFun K h Y M t n := by
  set I_ind : ℕ → Ω → ℂ := fun j ↦
    {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℂ))
  set Z : ℕ → Ω → ℂ := fun j ω ↦ cexp (⟪recursiveProcess h Y M j ω, t⟫ * I)
  set W : ℕ → Ω → ℂ := fun j ω ↦ cexp (⟪h j • Y n ω, t⟫ * I)
  have hdecomp : (fun ω ↦ cexp (⟪recursiveProcess h Y M (n + 1) ω, t⟫ * I)) =
      ∑ j ∈ Icc 1 n, Z j * (W j * I_ind j) := by
    ext ω
    rw [Finset.sum_apply]
    exact cexp_inner_recursiveProcess_succ_eq_sum h Y M t hn ω
  have hZ_meas : ∀ j ∈ Icc 1 n, StronglyMeasurable[processSigma Y M n] (Z j) := fun j hj ↦ by
    have h_cont : Continuous (fun x : E ↦ cexp (⟪x, t⟫ * I)) := by fun_prop
    exact h_cont.comp_stronglyMeasurable
      (stronglyMeasurable_recursiveProcess_processSigma h Y M (mem_Icc.mp hj).2)
  have hZ_norm : ∀ j ω, ‖Z j ω‖ ≤ 1 := fun j ω ↦ (norm_exp_ofReal_mul_I _).le
  have hint_term : ∀ j ∈ Icc 1 n, Integrable (Z j * (W j * I_ind j)) P := by
    intro j hj
    have h1 : Measurable (fun y : E ↦ cexp (⟪h j • y, t⟫ * I)) := by fun_prop
    have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
      ((measurable_of_countable (parentIdx n)).comp (hM_meas n)) (measurableSet_singleton j)
    have h_meas : StronglyMeasurable (Z j * (W j * I_ind j)) :=
      ((hZ_meas j hj).mono (processSigma_le hY_meas hM_meas n)).mul
        ((h1.comp (hY_meas n)).stronglyMeasurable.mul (stronglyMeasurable_const.indicator hset))
    refine Integrable.of_bound h_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.mul_apply, norm_mul, W, norm_exp_ofReal_mul_I, one_mul]
    have hI_le : ‖I_ind j ω‖ ≤ 1 := by
      by_cases hω : parentIdx n (M n ω) = j <;> simp [I_ind, hω]
    calc ‖Z j ω‖ * ‖I_ind j ω‖ ≤ 1 * 1 :=
        mul_le_mul (hZ_norm j ω) hI_le (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  rw [hdecomp]
  refine (condExp_finsetSum hint_term (processSigma Y M n)).trans ?_
  have hterm_ae : ∀ j ∈ Icc 1 n,
      P[Z j * (W j * I_ind j) | processSigma Y M n] =ᵐ[P]
        fun ω ↦ ((n : ℝ) : ℂ)⁻¹ * (Z j ω * charFun K (h j • t)) := fun j hj ↦
    condExp_mul_cexp_inner_indicator_parentIdx (h j) t hY_meas hM_meas hY_indep hM_indep
      hYM_indep (hY_law n hn) hj (hM_law n hn) (hZ_meas j hj) (hZ_norm j)
  have hterm_all : ∀ᵐ ω ∂P, ∀ j ∈ Icc 1 n,
      P[Z j * (W j * I_ind j) | processSigma Y M n] ω =
        ((n : ℝ) : ℂ)⁻¹ * (Z j ω * charFun K (h j • t)) :=
    (ae_ball_iff (Finset.countable_toSet (Icc 1 n))).mpr hterm_ae
  filter_upwards [hterm_all] with ω hω
  rw [Finset.sum_apply]
  calc ∑ j ∈ Icc 1 n, P[Z j * (W j * I_ind j) | processSigma Y M n] ω
      = ∑ j ∈ Icc 1 n, ((n : ℝ) : ℂ)⁻¹ * (Z j ω * charFun K (h j • t)) :=
        sum_congr rfl fun j hj ↦ hω j hj
    _ = ((n : ℂ)⁻¹) * ∑ j ∈ Icc 1 n, Z j ω * charFun K (h j • t) := by
        rw [← mul_sum, Complex.ofReal_natCast]
    _ = recursiveCharFun K h Y M t n ω := (recursiveCharFun_eq K h Y M t hn ω).symm

/-- Conditional expectation of $\tilde{\phi}_{n+1}(t)$ given $\mathcal{F}_n$
(Section 3.5, lines 250–252 and 258):
$\mathbb{E}[\tilde{\phi}_{n+1}(t) \mid \mathcal{F}_n] = \tilde{a}_n(t) \tilde{\phi}_n(t)$
almost surely for all $n \ge 1$. -/
theorem condExp_recursiveCharFun_succ [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) {n : ℕ} (hn : 1 ≤ n) :
    P[recursiveCharFun K h Y M t (n + 1) | processSigma Y M n] =ᵐ[P]
      fun ω ↦ recursiveFactor K h t n * recursiveCharFun K h Y M t n ω := by
  set Z_next : Ω → ℂ := fun ω ↦ cexp (⟪recursiveProcess h Y M (n + 1) ω, t⟫ * I)
  set c_n : ℂ := (n : ℂ) / ((n : ℂ) + 1)
  set d_n : ℂ := (((n : ℂ) + 1)⁻¹) * charFun K (h (n + 1) • t)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
  have hsplit : recursiveCharFun K h Y M t (n + 1) =
      c_n • recursiveCharFun K h Y M t n + d_n • Z_next := by
    ext ω
    have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [recursiveCharFun_eq K h Y M t hn1 ω]
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : n + 1 ∉ Icc 1 n := by simp
    rw [hIcc, sum_insert hnotmem]
    simp only [Z_next, c_n, d_n, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      recursiveCharFun_eq K h Y M t hn ω, Nat.cast_add, Nat.cast_one]
    set S_sum : ℂ :=
      ∑ k ∈ Icc 1 n, cexp (⟪recursiveProcess h Y M k ω, t⟫ * I) * charFun K (h k • t)
    field_simp [hn_ne, hn1_ne]
    ring
  have hphi_int : Integrable (recursiveCharFun K h Y M t n) P :=
    integrable_recursiveCharFun K h hY_meas hM_meas t n
  have hZ_int : Integrable Z_next P := by
    have h_cont : Continuous (fun x : E ↦ cexp (⟪x, t⟫ * I)) := by fun_prop
    have hm : StronglyMeasurable Z_next :=
      (h_cont.comp_stronglyMeasurable
        (stronglyMeasurable_recursiveProcess_processSigma h Y M le_rfl)).mono
        (processSigma_le hY_meas hM_meas (n + 1))
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ (norm_exp_ofReal_mul_I _).le)
  have hphi_cond : P[recursiveCharFun K h Y M t n | processSigma Y M n] =
      recursiveCharFun K h Y M t n :=
    condExp_of_stronglyMeasurable (processSigma_le hY_meas hM_meas n)
      (stronglyMeasurable_recursiveCharFun_processSigma K h Y M t le_rfl) hphi_int
  rw [hsplit]
  refine (condExp_add (hphi_int.smul c_n) (hZ_int.smul d_n) (processSigma Y M n)).trans ?_
  filter_upwards [condExp_smul c_n (recursiveCharFun K h Y M t n) (processSigma Y M n),
    condExp_smul d_n Z_next (processSigma Y M n),
    condExp_cexp_inner_recursiveProcess_succ K h hY_meas hM_meas hY_indep hM_indep hYM_indep
      hY_law hM_law t hn] with ω hω1 hω2 hω3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω1 hω2 ⊢
  rw [hω1, hω2, hphi_cond, hω3]
  simp only [c_n, d_n, recursiveFactor_def]
  ring

/-- The rescaled characteristic function martingale
$\tilde{S}_n(t)(\omega) := \tilde{c}_n(t) \tilde{\phi}_n(t)(\omega)$ for the recursive kernel
process (Section 3.5, line 259). -/
noncomputable def recursiveMartingale (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) : ℂ :=
  recursiveMultiplier K h t n * recursiveCharFun K h Y M t n ω

omit mΩ [BorelSpace E] in
theorem recursiveMartingale_def (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) :
    recursiveMartingale K h Y M t n ω =
      recursiveMultiplier K h t n * recursiveCharFun K h Y M t n ω := by
  rfl

omit mΩ in
/-- Uniform bound $|\tilde{S}_n(t)(\omega)| \le 1$ for all $n \in \mathbb{N}$ and
$\omega \in \Omega$ (Section 3.5, line 263). -/
theorem norm_recursiveMartingale_le_one (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) :
    ‖recursiveMartingale K h Y M t n ω‖ ≤ 1 := by
  rw [recursiveMartingale, norm_mul]
  calc ‖recursiveMultiplier K h t n‖ * ‖recursiveCharFun K h Y M t n ω‖
      ≤ 1 * 1 := mul_le_mul (norm_recursiveMultiplier_le_one K h t n)
          (norm_recursiveCharFun_le_one K h Y M t n ω) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- One-step martingale relation $\mathbb{E}[\tilde{S}_{n+1}(t) \mid \mathcal{F}_n] =
\tilde{S}_n(t)$ almost surely for all $n \ge 1$ (Section 3.5, lines 260–262). -/
theorem condExp_recursiveMartingale_succ [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) {n : ℕ} (hn : 1 ≤ n) :
    P[recursiveMartingale K h Y M t (n + 1) | processSigma Y M n] =ᵐ[P]
      recursiveMartingale K h Y M t n := by
  have hh_abs := abs_bandwidth_le_of_nonneg_of_le hh_nonneg hh_le
  have hsmul : recursiveMartingale K h Y M t (n + 1) =
      recursiveMultiplier K h t (n + 1) • recursiveCharFun K h Y M t (n + 1) := rfl
  rw [hsmul]
  filter_upwards [condExp_smul (recursiveMultiplier K h t (n + 1))
      (recursiveCharFun K h Y M t (n + 1)) (processSigma Y M n),
    condExp_recursiveCharFun_succ K h hY_meas hM_meas hY_indep hM_indep hYM_indep
      hY_law hM_law t hn] with ω hω1 hω2
  simp only [Pi.smul_apply, smul_eq_mul] at hω1
  rw [hω1, hω2, ← mul_assoc, mul_comm (recursiveMultiplier K h t (n + 1)),
    ← recursiveMultiplier_eq_mul_succ K hK_int hδ hh_abs t n, recursiveMartingale]

/-- Starting at any step $N \ge 1$, the shifted sequence $m \mapsto \tilde{S}_{N+m}(t)$ is a
martingale with respect to $\mathcal{F}_{N+m}$ (Section 3.5, lines 259–262). -/
theorem martingale_shifted_recursiveMartingale [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) {N : ℕ} (hN : 1 ≤ N) :
    Martingale (fun m ↦ recursiveMartingale K h Y M t (N + m))
      (shiftedProcessFiltration hY_meas hM_meas N) P := by
  have hadp : StronglyAdapted (shiftedProcessFiltration hY_meas hM_meas N)
      (fun m ↦ recursiveMartingale K h Y M t (N + m)) := fun m ↦ by
    rw [shiftedProcessFiltration_apply]
    exact stronglyMeasurable_const.mul
      (stronglyMeasurable_recursiveCharFun_processSigma K h Y M t le_rfl)
  have hint : ∀ m, Integrable (recursiveMartingale K h Y M t (N + m)) P := fun m ↦
    (integrable_recursiveCharFun K h hY_meas hM_meas t (N + m)).const_mul _
  refine martingale_nat hadp hint fun m ↦ ?_
  have hNm : 1 ≤ N + m := le_trans hN (Nat.le_add_right N m)
  simpa only [Nat.add_assoc, shiftedProcessFiltration_apply] using
    (condExp_recursiveMartingale_succ K hδ hh_nonneg hh_le hK_int
      hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law t hNm).symm

/-- Almost-sure convergence of $\tilde{S}_n(t)$ and $\tilde{\phi}_n(t)$ to a common random limit
$\tilde{S}(t)(\omega)$ for each frequency $t \in E$ (Section 3.5, lines 263–264). -/
theorem ae_tendsto_recursiveCharFun [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) :
    ∀ᵐ ω ∂P, ∃ S : ℂ,
      Tendsto (fun n ↦ recursiveMartingale K h Y M t n ω) atTop (𝓝 S) ∧
      Tendsto (fun n ↦ recursiveCharFun K h Y M t n ω) atTop (𝓝 S) := by
  have hh_abs := abs_bandwidth_le_of_nonneg_of_le hh_nonneg hh_le
  have hmart := martingale_shifted_recursiveMartingale K hδ hh_nonneg hh_le hK_int
    hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law t (N := 2) (by norm_num)
  have hmart_le : ∀ m ω, ‖recursiveMartingale K h Y M t (2 + m) ω‖ ≤ 1 := fun m ω ↦
    norm_recursiveMartingale_le_one K h Y M t (2 + m) ω
  filter_upwards [Martingale.ae_tendsto_of_norm_le hmart hmart_le] with ω ⟨S, hS_shift⟩
  have hS : Tendsto (fun n ↦ recursiveMartingale K h Y M t n ω) atTop (𝓝 S) := by
    refine (tendsto_add_atTop_iff_nat 2).mp ?_
    simpa only [Nat.add_comm] using hS_shift
  refine ⟨S, hS, ?_⟩
  have hc_one : Tendsto (recursiveMultiplier K h t) atTop (𝓝 1) :=
    tendsto_recursiveMultiplier_one K hK_int hδ hh_abs t
  have hdiv : Tendsto (fun n ↦ recursiveMartingale K h Y M t n ω / recursiveMultiplier K h t n)
      atTop (𝓝 (S / 1)) := hS.div hc_one one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hmult_ne : recursiveMultiplier K h t n ≠ 0 :=
    recursiveMultiplier_ne_zero_of_two_le K hK_int hδ hh_abs t hn
  rw [recursiveMartingale, mul_div_cancel_left₀ _ hmult_ne]

/-- The limiting random probability measure $\tilde{P}(\omega)$ of the recursive kernel predictive
process $\tilde{P}_n(\omega)$, equal to the weak limit of
`recursivePredProbMeasure K h (recursiveProcess h Y M) n ω` whenever it converges and defaulting
to `recursivePredProbMeasure K h (recursiveProcess h Y M) 0 ω` otherwise
(Section 2 Theorem 2 `\label{thm-recursive-conv}` and Section 3.5, line 265). -/
noncomputable def recursiveLimitProbMeasure (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) : ProbabilityMeasure E := by
  classical
  exact if h_conv : ∃ μ₀ : ProbabilityMeasure E,
      Tendsto (fun n ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) n ω) atTop (𝓝 μ₀)
  then h_conv.choose
  else recursivePredProbMeasure K h (recursiveProcess h Y M) 0 ω

omit mΩ in
/-- Whenever `recursivePredProbMeasure K h (recursiveProcess h Y M) n ω` converges weakly to
`μ₀`, `recursiveLimitProbMeasure K h Y M ω = μ₀`. -/
theorem recursiveLimitProbMeasure_eq_of_tendsto (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {ω : Ω} {μ₀ : ProbabilityMeasure E}
    (hμ₀ : Tendsto (fun n ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) n ω)
      atTop (𝓝 μ₀)) :
    recursiveLimitProbMeasure K h Y M ω = μ₀ := by
  unfold recursiveLimitProbMeasure
  split_ifs with h_conv
  · exact tendsto_nhds_unique h_conv.choose_spec hμ₀
  · exact (h_conv ⟨μ₀, hμ₀⟩).elim

omit mΩ in
/-- Whenever `recursivePredProbMeasure K h (recursiveProcess h Y M) n ω` does not converge weakly,
`recursiveLimitProbMeasure K h Y M ω = recursivePredProbMeasure K h (recursiveProcess h Y M) 0 ω`.
-/
theorem recursiveLimitProbMeasure_eq_of_not_exists_tendsto (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {ω : Ω}
    (hnot : ¬ ∃ μ₀ : ProbabilityMeasure E,
      Tendsto (fun n ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) n ω)
        atTop (𝓝 μ₀)) :
    recursiveLimitProbMeasure K h Y M ω =
      recursivePredProbMeasure K h (recursiveProcess h Y M) 0 ω := by
  unfold recursiveLimitProbMeasure
  split_ifs with h_conv
  · exact (hnot h_conv).elim
  · rfl

/-- The underlying limiting random measure $\tilde{P}(\omega) : \mathrm{Measure}\ E$ of the
recursive kernel predictive process. -/
@[expose] noncomputable def recursiveLimitMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) : Measure E :=
  (recursiveLimitProbMeasure K h Y M ω : Measure E)

omit mΩ in
theorem recursiveLimitMeasure_def (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    recursiveLimitMeasure K h Y M ω = (recursiveLimitProbMeasure K h Y M ω : Measure E) := rfl

instance isProbabilityMeasure_recursiveLimitMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    IsProbabilityMeasure (recursiveLimitMeasure K h Y M ω) :=
  (recursiveLimitProbMeasure K h Y M ω).prop

variable [FiniteDimensional ℝ E]

/-- **Theorem 2: Weak convergence for recursive process** (`\label{thm-recursive-conv}`,
Section 2 lines 150–152 and Section 3.5 line 265):
Suppose $0 < h_n \le C n^{-\delta}$ for some $C, \delta > 0$, and suppose
$\mathbb{E}[\|Y_1\|] < \infty$. Then almost surely $\tilde{P}_n$ converges weakly to the random
probability measure $\tilde{P} =$ `recursiveLimitProbMeasure K h Y M`. -/
theorem ae_tendsto_recursivePredProbMeasure
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) n ω) atTop
      (𝓝 (recursiveLimitProbMeasure K h Y M ω)) := by
  have hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n := fun n hn ↦ (hh_pos n hn).le
  have hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ)) :=
    summable_div_nat_of_le_mul_rpow_neg hδ hh_nonneg hh_le
  have h_tight : ∀ᵐ ω ∂P, IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        (recursivePredProbMeasure K h (recursiveProcess h Y M) n ω : Measure E)) :=
    ae_isTightMeasureSet_recursivePredMeasure hh_nonneg hh_sum
      hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law hK_int
  have h_char : ∀ t : E, ∀ᵐ ω ∂P,
      ∃ z : ℂ, Tendsto (fun n : ℕ ↦
        charFun (recursivePredProbMeasure K h (recursiveProcess h Y M) n ω : Measure E) t)
        atTop (𝓝 z) := fun t ↦ by
    filter_upwards [ae_tendsto_recursiveCharFun K hδ hh_nonneg hh_le hK_int
      hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law t] with ω ⟨S, _, hS⟩
    exact ⟨S, hS⟩
  filter_upwards [ae_exists_tendsto_of_isTightMeasureSet_of_ae_tendsto_charFun h_tight h_char]
    with ω ⟨μ₀, hμ₀⟩
  rwa [recursiveLimitProbMeasure_eq_of_tendsto K h Y M hμ₀]

end RecursiveCharFun

/-! ## Measurability of predictive and limiting random probability measures -/

section PredictiveLimitMeasurability

/-- For any probability measure $K$, bandwidth $b \in \mathbb{R}$, and measurable set
$B \subseteq E$, the map $x \mapsto K((B - x) / b)$ is measurable. -/
theorem measurable_kdeKernelComponent_apply
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {K : Measure E} [IsProbabilityMeasure K] (b : ℝ) {B : Set E} (hB : MeasurableSet B) :
    Measurable (fun x : E ↦ kdeKernelComponent K x b B) := by
  have h_eq : (fun x : E ↦ kdeKernelComponent K x b B) =
      fun x : E ↦ ∫⁻ y, B.indicator (1 : E → ℝ≥0∞) (x + b • y) ∂K := by
    ext x
    rw [kdeKernelComponent_def, Measure.map_apply (by fun_prop) hB,
      ← lintegral_indicator_one ((by fun_prop : Measurable fun y : E ↦ x + b • y) hB)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : x + b • y ∈ B <;> simp [hy]
  rw [h_eq]
  have h_cont : Continuous (fun p : E × E ↦ p.1 + b • p.2) := by fun_prop
  exact ((measurable_one.indicator hB).comp h_cont.measurable).lintegral_prod_right'

/-- The KDE predictive probability measure $P_n$ is measurable with respect to $\mathcal{F}_n$. -/
theorem measurable_kdePredProbMeasure_processSigma
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    Measurable[processSigma Y M n]
      (kdePredProbMeasure K h (kdeProcess h Y M) n) := by
  let _ : MeasurableSpace Ω := processSigma Y M n
  rw [ProbabilityMeasure.measurable_iff_forall_measurableSet_apply]
  intro B hB
  rcases n with _ | n
  · have h0 : (fun ω ↦ (kdePredProbMeasure K h (kdeProcess h Y M) 0 ω : Measure E) B) =
        fun _ ↦ kdeKernelComponent K 0 (h 1) B := by
      ext ω
      simp [kdePredMeasure_def]
    rw [h0]
    exact measurable_const
  · have h_eq :
        (fun ω ↦ (kdePredProbMeasure K h (kdeProcess h Y M) (n + 1) ω : Measure E) B) =
        fun ω ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          ∑ i ∈ Icc 1 (n + 1), kdeKernelComponent K (kdeProcess h Y M i ω) (h (n + 1)) B := by
      ext ω
      rw [coe_kdePredProbMeasure,
        kdePredMeasure_of_one_le K h _ (Nat.succ_le_succ (Nat.zero_le n))]
      simp only [smul_apply, sum_apply, smul_eq_mul]
    rw [h_eq]
    refine (Finset.measurable_fun_sum (Icc 1 (n + 1)) fun i hi ↦ ?_).const_mul _
    exact (measurable_kdeKernelComponent_apply (K := K) (h (n + 1)) hB).comp
      (stronglyMeasurable_kdeProcess_processSigma h Y M (mem_Icc.mp hi).2).measurable

/-- The KDE predictive probability measure $P_n : \Omega \to \mathrm{ProbabilityMeasure}\ E$ is
measurable whenever the driving noise variables $(Y_k, M_k)$ are measurable. -/
theorem measurable_kdePredProbMeasure [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k)) (n : ℕ) :
    Measurable (kdePredProbMeasure K h (kdeProcess h Y M) n) :=
  (measurable_kdePredProbMeasure_processSigma K h Y M n).mono
    (processSigma_le hY_meas hM_meas n) le_rfl

/-- The recursive predictive probability measure $\tilde{P}_n$ is measurable with respect to
$\mathcal{F}_n$. -/
theorem measurable_recursivePredProbMeasure_processSigma
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    Measurable[processSigma Y M n]
      (recursivePredProbMeasure K h (recursiveProcess h Y M) n) := by
  let _ : MeasurableSpace Ω := processSigma Y M n
  rw [ProbabilityMeasure.measurable_iff_forall_measurableSet_apply]
  intro B hB
  rcases n with _ | n
  · have h0 :
        (fun ω ↦ (recursivePredProbMeasure K h (recursiveProcess h Y M) 0 ω : Measure E) B) =
        fun _ ↦ kdeKernelComponent K 0 (h 1) B := by
      ext ω
      simp [recursivePredMeasure_def]
    rw [h0]
    exact measurable_const
  · have h_eq :
        (fun ω ↦ (recursivePredProbMeasure K h (recursiveProcess h Y M) (n + 1) ω : Measure E) B) =
        fun ω ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          ∑ i ∈ Icc 1 (n + 1),
            kdeKernelComponent K (recursiveProcess h Y M i ω) (h i) B := by
      ext ω
      rw [coe_recursivePredProbMeasure,
        recursivePredMeasure_of_one_le K h _ (Nat.succ_le_succ (Nat.zero_le n))]
      simp only [smul_apply, sum_apply, smul_eq_mul]
    rw [h_eq]
    refine (Finset.measurable_fun_sum (Icc 1 (n + 1)) fun i hi ↦ ?_).const_mul _
    exact (measurable_kdeKernelComponent_apply (K := K) (h i) hB).comp
      (stronglyMeasurable_recursiveProcess_processSigma h Y M (mem_Icc.mp hi).2).measurable

/-- The recursive predictive probability measure
$\tilde{P}_n : \Omega \to \mathrm{ProbabilityMeasure}\ E$ is measurable whenever the driving noise
variables $(Y_k, M_k)$ are measurable. -/
theorem measurable_recursivePredProbMeasure [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k)) (n : ℕ) :
    Measurable (recursivePredProbMeasure K h (recursiveProcess h Y M) n) :=
  (measurable_recursivePredProbMeasure_processSigma K h Y M n).mono
    (processSigma_le hY_meas hM_meas n) le_rfl

/-- The limiting KDE random probability measure `kdeLimitProbMeasure K h Y M` is measurable with
respect to $\bigvee_{n \in \mathbb{N}} \mathcal{F}_n$. -/
theorem measurable_kdeLimitProbMeasure_iSup_processSigma
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) :
    Measurable[⨆ n, processSigma Y M n] (kdeLimitProbMeasure K h Y M) := by
  let _ : MeasurableSpace Ω := ⨆ n, processSigma Y M n
  have : BorelSpace (ProbabilityMeasure E) :=
    ⟨ProbabilityMeasure.measurableSpace_eq_borel E⟩
  refine measurable_of_tendsto_or_eq_of_polish
    (f := fun n ↦ kdePredProbMeasure K h (kdeProcess h Y M) n)
    (g := kdePredProbMeasure K h (kdeProcess h Y M) 0)
    (fun n ↦ (measurable_kdePredProbMeasure_processSigma K h Y M n).mono
      (le_iSup (processSigma Y M) n) le_rfl)
    ((measurable_kdePredProbMeasure_processSigma K h Y M 0).mono
      (le_iSup (processSigma Y M) 0) le_rfl)
    (fun _ _ hμ₀ ↦ kdeLimitProbMeasure_eq_of_tendsto K h Y M hμ₀)
    (fun _ hnot ↦ kdeLimitProbMeasure_eq_of_not_exists_tendsto K h Y M hnot)

/-- The limiting KDE random probability measure
`kdeLimitProbMeasure K h Y M : Ω → ProbabilityMeasure E` is measurable whenever the driving noise
variables $(Y_k, M_k)$ are measurable. -/
theorem measurable_kdeLimitProbMeasure [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k)) :
    Measurable (kdeLimitProbMeasure K h Y M) :=
  (measurable_kdeLimitProbMeasure_iSup_processSigma K h Y M).mono
    (iSup_le fun n ↦ processSigma_le hY_meas hM_meas n) le_rfl

/-- The limiting recursive random probability measure `recursiveLimitProbMeasure K h Y M` is
measurable with respect to $\bigvee_{n \in \mathbb{N}} \mathcal{F}_n$. -/
theorem measurable_recursiveLimitProbMeasure_iSup_processSigma
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) :
    Measurable[⨆ n, processSigma Y M n] (recursiveLimitProbMeasure K h Y M) := by
  let _ : MeasurableSpace Ω := ⨆ n, processSigma Y M n
  have : BorelSpace (ProbabilityMeasure E) :=
    ⟨ProbabilityMeasure.measurableSpace_eq_borel E⟩
  refine measurable_of_tendsto_or_eq_of_polish
    (f := fun n ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) n)
    (g := recursivePredProbMeasure K h (recursiveProcess h Y M) 0)
    (fun n ↦ (measurable_recursivePredProbMeasure_processSigma K h Y M n).mono
      (le_iSup (processSigma Y M) n) le_rfl)
    ((measurable_recursivePredProbMeasure_processSigma K h Y M 0).mono
      (le_iSup (processSigma Y M) 0) le_rfl)
    (fun _ _ hμ₀ ↦ recursiveLimitProbMeasure_eq_of_tendsto K h Y M hμ₀)
    (fun _ hnot ↦ recursiveLimitProbMeasure_eq_of_not_exists_tendsto K h Y M hnot)

/-- The limiting recursive random probability measure
`recursiveLimitProbMeasure K h Y M : Ω → ProbabilityMeasure E` is measurable whenever the driving
noise variables $(Y_k, M_k)$ are measurable. -/
theorem measurable_recursiveLimitProbMeasure [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k)) :
    Measurable (recursiveLimitProbMeasure K h Y M) :=
  (measurable_recursiveLimitProbMeasure_iSup_processSigma K h Y M).mono
    (iSup_le fun n ↦ processSigma_le hY_meas hM_meas n) le_rfl

/-- Existential measurable probability-one phrasing of **Theorem 2**
(`\label{thm-recursive-conv}`, Section 2 lines 150–152):
Suppose $0 < h_n \le C n^{-\delta}$ for some $C, \delta > 0$, and suppose
$\mathbb{E}[\|Y_1\|] < \infty$. Then there exists a measurable random probability measure
$\tilde{P} : \Omega \to \mathrm{ProbabilityMeasure}\ E$ such that
$\tilde{P}_n \xrightarrow{\text{weak}} \tilde{P}$ almost surely (equivalently with probability
$1$). -/
theorem thm_recursive_conv [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_tilde : Ω → ProbabilityMeasure E,
      Measurable P_tilde ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) n ω)
          atTop (𝓝 (P_tilde ω))) ∧
      P {ω | Tendsto (fun n ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) n ω)
        atTop (𝓝 (P_tilde ω))} = 1 := by
  have hae := ae_tendsto_recursivePredProbMeasure K hδ hh_pos hh_le hK_int
    hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law
  exact ⟨recursiveLimitProbMeasure K h Y M,
    measurable_recursiveLimitProbMeasure K h hY_meas hM_meas,
    hae, prob_eq_one_of_ae hae⟩

end PredictiveLimitMeasurability

end Papers.arxiv_2605_14008
