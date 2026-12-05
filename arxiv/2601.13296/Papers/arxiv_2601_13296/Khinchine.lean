module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Rusu, Gabriela Ileana Sebe, and Dan Lascu, "Limit Theorems for $\theta$-expansions and the
Failure of the Strong Law", arXiv:2601.13296 (arXiv:2601.13296v1),
https://arxiv.org/abs/2601.13296. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_13296.PsiMixing

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Khinchine's Weak Law of Large Numbers for $\theta$-Expansions

This module formalizes the truncation analysis and proof of Khinchine's Weak Law of Large Numbers
for the partial digit sums $S_{n,\theta}(x) = \sum_{k=1}^n \ell_k(x)$ under the $\theta$-Gauss
probability measure $\gamma_\theta$ (for $0 < \theta$, $m \ge 1$, $\theta^2 = 1/m$), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_13296.truncDigit`, `Papers.arxiv_2601_13296.truncDigitSum`,
  `Papers.arxiv_2601_13296.remainderDigitSum`, `Papers.arxiv_2601_13296.khinchineTruncLevel`:
  truncated digits $\ell_k(x)\mathbf{1}_{\{\ell_k(x) \le N\}}$, truncated partial sums
  $S_{n,\theta}^{(N)}(x)$, remainder sums $R_n^{(N)}(x)$, and truncation level
  $N(n) = \lfloor n \log n \rfloor$, with measurability, block-$\sigma$-algebra measurability,
  $L^p$ membership, stationarity, and decomposition identities.
- `Papers.arxiv_2601_13296.integral_truncDigit_one_eq_sum`,
  `Papers.arxiv_2601_13296.integral_truncDigit_one_le`,
  `Papers.arxiv_2601_13296.tendsto_integral_truncDigit_div_log`,
  `Papers.arxiv_2601_13296.integral_truncDigit_isEquivalent`,
  `Papers.arxiv_2601_13296.tendsto_integral_truncDigitSum_div`: exact sum formula, explicit
  logarithmic upper bound, and asymptotic expectation of truncated digits and sums (Lemma 3.1).
- `Papers.arxiv_2601_13296.tendsto_measureReal_remainderDigitSum_div_gt`: convergence in
  $\gamma_\theta$-probability of $R_n^{(N(n))} / (n \log n)$ to $0$ (Lemma 3.2).
- `Papers.arxiv_2601_13296.integral_truncDigit_one_sq_le`,
  `Papers.arxiv_2601_13296.variance_truncDigit_le`,
  `Papers.arxiv_2601_13296.variance_truncDigitSum_le`: second-moment and $\psi$-mixing variance
  bounds for truncated digits and truncated partial sums.
- `Papers.arxiv_2601_13296.tendsto_measureReal_truncDigitSum_div_sub_gt`: convergence in
  $\gamma_\theta$-probability of $S_{n,\theta}^{(N(n))} / (n \log n)$ to $1 / \log(1 + \theta^2)$
  (Lemma 3.4).
- `Papers.arxiv_2601_13296.khinchine_weak_law_real`,
  `Papers.arxiv_2601_13296.khinchine_weak_law`: Khinchine's Weak Law of Large Numbers for
  $\theta$-expansions (Theorem 1.3), in both real-valued and `ℝ≥0∞`-valued measure forms.

## Source correspondence

- Source paper: `RSL-2025.tex` (`arXiv:2601.13296v1`):
  - Section 3 (`RSL-2025.tex:389-452`): `truncDigit`, `truncDigitSum`, `remainderDigitSum`,
    `khinchineTruncLevel`, `truncDigitSum_add_remainderDigitSum`.
  - Lemma `\label{lem.3.1}` (`RSL-2025.tex:398-435`): `integral_truncDigit_one_eq_sum`,
    `tendsto_integral_truncDigit_div_log`, `integral_truncDigit_isEquivalent`,
    `tendsto_integral_truncDigitSum_div`.
  - Lemma `\label{lem:remainder-negligible}` (`RSL-2025.tex:466-490`):
    `tendsto_measureReal_remainderDigitSum_div_gt`.
  - Lemma `\label{lem:centered.truncated}` (`RSL-2025.tex:508-556`):
    `integral_truncDigit_one_sq_le`, `variance_truncDigit_le`, `variance_truncDigitSum_le`,
    `tendsto_measureReal_truncDigitSum_div_sub_gt`.
  - Theorem `\label{thm:khinchine}` (`RSL-2025.tex:131-145`, `RSL-2025.tex:558-563`):
    `khinchine_weak_law_real`, `khinchine_weak_law`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_13296

open GenContFract ProbabilityTheory Filter Function MeasureTheory Set Asymptotics
open scoped Asymptotics ENNReal ProbabilityTheory Topology

/-! ### 1. Truncated Digits, Truncated Sums, and Remainders -/

section TruncationDefs

/-- The truncated `k`-th partial-quotient digit $\ell_k(x) \cdot \mathbf{1}_{\{\ell_k(x) \le N\}}$
at cutoff `N`. For `k = 1`, this is $\ell^{(N)}(x) = \ell_1(x) \mathbf{1}_{\{\ell_1(x) \le N\}}$. -/
noncomputable def truncDigit (θ : ℝ) (N k : ℕ) (x : ℝ) : ℝ :=
  if thetaDigit θ k x ≤ N then (thetaDigit θ k x : ℝ) else 0

/-- Definitional unfolding of `Papers.arxiv_2601_13296.truncDigit`. -/
theorem truncDigit_def (θ : ℝ) (N k : ℕ) (x : ℝ) :
    truncDigit θ N k x = if thetaDigit θ k x ≤ N then (thetaDigit θ k x : ℝ) else 0 := by rfl

/-- Nonnegativity of the truncated digit `truncDigit θ N k x`. -/
theorem truncDigit_nonneg (θ : ℝ) (N k : ℕ) (x : ℝ) : 0 ≤ truncDigit θ N k x := by
  rw [truncDigit_def]; split_ifs <;> positivity

/-- Pointwise upper bound `truncDigit θ N k x ≤ N`. -/
theorem truncDigit_le (θ : ℝ) (N k : ℕ) (x : ℝ) : truncDigit θ N k x ≤ (N : ℝ) := by
  rw [truncDigit_def]; split_ifs with h
  · exact_mod_cast h
  · exact Nat.cast_nonneg N

/-- Pointwise comparison `truncDigit θ N k x ≤ thetaDigit θ k x`. -/
theorem truncDigit_le_thetaDigit (θ : ℝ) (N k : ℕ) (x : ℝ) :
    truncDigit θ N k x ≤ (thetaDigit θ k x : ℝ) := by
  rw [truncDigit_def]; split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

/-- Global Borel measurability of `truncDigit θ N k`. -/
theorem measurable_truncDigit (θ : ℝ) (N k : ℕ) : Measurable (truncDigit θ N k) := by
  rw [show truncDigit θ N k = (fun d : ℕ ↦ if d ≤ N then (d : ℝ) else 0) ∘ thetaDigit θ k from
    funext (truncDigit_def θ N k)]
  exact (measurable_of_countable _).comp (measurable_thetaDigit θ k)

/-- Single-coordinate block-$\sigma$-algebra measurability of `truncDigit θ N (j + 1)` with
respect to the shifted digit process `i x ↦ thetaDigit θ (i + 1) x`. -/
theorem measurable_truncDigit_blockSigma (θ : ℝ) (N j : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun i x ↦ thetaDigit θ (i + 1) x) {j}]
      (truncDigit θ N (j + 1)) := by
  rw [show truncDigit θ N (j + 1) =
      (fun d : ℕ ↦ if d ≤ N then (d : ℝ) else 0) ∘ (fun x ↦ thetaDigit θ (j + 1) x) from
    funext (truncDigit_def θ N (j + 1))]
  exact (measurable_of_countable _).comp
    (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i x ↦ thetaDigit θ (i + 1) x) (Set.mem_singleton j))

/-- Every truncated digit `truncDigit θ N k` lies in $L^p(\gamma_\theta)$ for all
$p \in [0, \infty]$ when `0 < θ`. -/
theorem memLp_truncDigit {θ : ℝ} (hθ : 0 < θ) (N k : ℕ) {p : ℝ≥0∞} :
    MemLp (truncDigit θ N k) p (thetaGaussMeasure θ) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  refine MemLp.of_bound (measurable_truncDigit θ N k).aestronglyMeasurable (N : ℝ)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (truncDigit_nonneg θ N k x)]; exact truncDigit_le θ N k x

/-- Stationarity of the truncated digits: for `1 ≤ k`, `truncDigit θ N k` and `truncDigit θ N 1`
are identically distributed under `thetaGaussMeasure θ`. -/
theorem identDistrib_truncDigit_first {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IdentDistrib (truncDigit θ N k) (truncDigit θ N 1)
      (thetaGaussMeasure θ) (thetaGaussMeasure θ) := by
  rw [show truncDigit θ N k = (fun d : ℕ ↦ if d ≤ N then (d : ℝ) else 0) ∘ thetaDigit θ k from
      funext (truncDigit_def θ N k),
    show truncDigit θ N 1 = (fun d : ℕ ↦ if d ≤ N then (d : ℝ) else 0) ∘ thetaDigit θ 1 from
      funext (truncDigit_def θ N 1)]
  exact (identDistrib_thetaDigit_thetaDigit_one hθ hm hθm hk).comp (measurable_of_countable _)

/-- Stationary expectation `∫ x, truncDigit θ N k x ∂γ_θ = ∫ x, truncDigit θ N 1 x ∂γ_θ` for
`1 ≤ k`. -/
theorem integral_truncDigit_eq_first {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, truncDigit θ N k x ∂(thetaGaussMeasure θ) =
      ∫ x, truncDigit θ N 1 x ∂(thetaGaussMeasure θ) :=
  (identDistrib_truncDigit_first hθ hm hθm N hk).integral_eq

/-- Stationary variance `Var[truncDigit θ N k; γ_θ] = Var[truncDigit θ N 1; γ_θ]` for `1 ≤ k`. -/
theorem variance_truncDigit_eq_first {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Var[truncDigit θ N k; thetaGaussMeasure θ] = Var[truncDigit θ N 1; thetaGaussMeasure θ] :=
  (identDistrib_truncDigit_first hθ hm hθm N hk).variance_eq

/-- The truncated partial digit sum
$S_{n,\theta}^{(N)}(x) = \sum_{k=1}^n \ell_k(x) \mathbf{1}_{\{\ell_k(x) \le N\}}$. -/
noncomputable def truncDigitSum (θ : ℝ) (N n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, truncDigit θ N k x

/-- Definitional unfolding of `Papers.arxiv_2601_13296.truncDigitSum`. -/
theorem truncDigitSum_def (θ : ℝ) (N n : ℕ) (x : ℝ) :
    truncDigitSum θ N n x = ∑ k ∈ Finset.Icc 1 n, truncDigit θ N k x := by rfl

/-- Global Borel measurability of `truncDigitSum θ N n`. -/
theorem measurable_truncDigitSum (θ : ℝ) (N n : ℕ) : Measurable (truncDigitSum θ N n) := by
  rw [show truncDigitSum θ N n = fun x ↦ ∑ k ∈ Finset.Icc 1 n, truncDigit θ N k x from
    funext (truncDigitSum_def θ N n)]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_truncDigit θ N k

/-- Every truncated partial sum `truncDigitSum θ N n` lies in $L^p(\gamma_\theta)$ for all
$p \in [0, \infty]$ when `0 < θ`. -/
theorem memLp_truncDigitSum {θ : ℝ} (hθ : 0 < θ) (N n : ℕ) {p : ℝ≥0∞} :
    MemLp (truncDigitSum θ N n) p (thetaGaussMeasure θ) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  refine MemLp.of_bound (measurable_truncDigitSum θ N n).aestronglyMeasurable
    ((n : ℝ) * (N : ℝ)) (Eventually.of_forall fun x ↦ ?_)
  rw [truncDigitSum_def,
    Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ truncDigit_nonneg θ N k x)]
  calc ∑ k ∈ Finset.Icc 1 n, truncDigit θ N k x
      ≤ ∑ _ ∈ Finset.Icc 1 n, (N : ℝ) := Finset.sum_le_sum fun k _ ↦ truncDigit_le θ N k x
    _ = (n : ℝ) * (N : ℝ) := by simp [Finset.sum_const, Nat.card_Icc]

/-- Expectation of the truncated partial sum:
$\mathbb{E}_{\gamma_\theta}[S_{n,\theta}^{(N)}] =
n \cdot \mathbb{E}_{\gamma_\theta}[\ell^{(N)}]$. -/
theorem integral_truncDigitSum {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N n : ℕ) :
    ∫ x, truncDigitSum θ N n x ∂(thetaGaussMeasure θ) =
      (n : ℝ) * ∫ x, truncDigit θ N 1 x ∂(thetaGaussMeasure θ) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  rw [show truncDigitSum θ N n = fun x ↦ ∑ k ∈ Finset.Icc 1 n, truncDigit θ N k x from
      funext (truncDigitSum_def θ N n),
    integral_finsetSum _ fun k _ ↦ (memLp_truncDigit hθ N k (p := 1)).integrable le_rfl,
    Finset.sum_congr rfl fun k hk ↦
      integral_truncDigit_eq_first hθ hm hθm N (Finset.mem_Icc.mp hk).1,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Pointwise comparison `truncDigitSum θ N n x ≤ thetaDigitSum θ n x`. -/
theorem truncDigitSum_le_thetaDigitSum (θ : ℝ) (N n : ℕ) (x : ℝ) :
    truncDigitSum θ N n x ≤ (thetaDigitSum θ n x : ℝ) := by
  rw [truncDigitSum_def, thetaDigitSum_def, Nat.cast_sum]
  exact Finset.sum_le_sum fun k _ ↦ truncDigit_le_thetaDigit θ N k x

/-- The remainder partial digit sum
$R_n^{(N)}(x) = \sum_{k=1}^n \ell_k(x) \mathbf{1}_{\{\ell_k(x) > N\}}$. -/
noncomputable def remainderDigitSum (θ : ℝ) (N n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, if N < thetaDigit θ k x then (thetaDigit θ k x : ℝ) else 0

/-- Definitional unfolding of `Papers.arxiv_2601_13296.remainderDigitSum`. -/
theorem remainderDigitSum_def (θ : ℝ) (N n : ℕ) (x : ℝ) :
    remainderDigitSum θ N n x =
      ∑ k ∈ Finset.Icc 1 n, if N < thetaDigit θ k x then (thetaDigit θ k x : ℝ) else 0 := by rfl

/-- Exact decomposition $S_{n,\theta}^{(N)}(x) + R_n^{(N)}(x) = S_{n,\theta}(x)$. -/
theorem truncDigitSum_add_remainderDigitSum (θ : ℝ) (N n : ℕ) (x : ℝ) :
    truncDigitSum θ N n x + remainderDigitSum θ N n x = (thetaDigitSum θ n x : ℝ) := by
  rw [truncDigitSum_def, remainderDigitSum_def, thetaDigitSum_def, Nat.cast_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [truncDigit_def]
  by_cases h : thetaDigit θ k x ≤ N
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- The Khinchine truncation level $N(n) = \lfloor n \log n \rfloor$. -/
noncomputable def khinchineTruncLevel (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) * Real.log (n : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2601_13296.khinchineTruncLevel`. -/
theorem khinchineTruncLevel_def (n : ℕ) :
    khinchineTruncLevel n = Nat.floor ((n : ℝ) * Real.log (n : ℝ)) := by rfl

end TruncationDefs

/-! ### 2. Exact Sum Formula, Expectation Bounds, and Lemma 3.1 -/

section TruncatedExpectation

private lemma thetaGaussMeasure_compl_Ioc (θ : ℝ) : thetaGaussMeasure θ (Set.Ioc 0 θ)ᶜ = 0 := by
  have hsub : (Set.Ioc (0 : ℝ) θ)ᶜ ⊆ (Set.Icc 0 θ)ᶜ ∪ {0} := fun x hx ↦ by
    by_cases h0 : x = 0
    · exact Or.inr h0
    · exact Or.inl fun h ↦ hx ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩
  exact measure_mono_null hsub
    (measure_union_null (thetaGaussMeasure_compl_Icc θ) (thetaGaussMeasure_singleton θ 0))

private lemma integral_trunc_comp_thetaDigit_one {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N : ℕ) (g : ℕ → ℝ) :
    ∫ x, (if thetaDigit θ 1 x ≤ N then g (thetaDigit θ 1 x) else 0) ∂(thetaGaussMeasure θ) =
      (1 / Real.log (1 + θ ^ 2)) *
        ∑ i ∈ Finset.Icc m N, g i * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  let F : ℝ → ℝ := fun x ↦ if thetaDigit θ 1 x ≤ N then g (thetaDigit θ 1 x) else 0
  let U : Set ℝ := ⋃ i ∈ Finset.Icc m N, thetaCylinder1 θ i
  have hF_meas : Measurable F :=
    (measurable_of_countable (fun d : ℕ ↦ if d ≤ N then g d else 0)).comp
      (measurable_thetaDigit θ 1)
  have hF_int : Integrable F (thetaGaussMeasure θ) := by
    refine (MemLp.of_bound hF_meas.aestronglyMeasurable (∑ d ∈ Finset.range (N + 1), |g d|)
      (Eventually.of_forall fun x ↦ ?_)).integrable le_rfl
    dsimp only [F]; split_ifs with h
    · rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun d ↦ |g d|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hae : F =ᵐ[thetaGaussMeasure θ] U.indicator F := by
    refine Filter.mem_of_superset
      (compl_mem_ae_iff.mpr (thetaGaussMeasure_compl_Ioc θ)) fun x hx ↦ ?_
    have hxIoc : x ∈ Set.Ioc 0 θ := compl_compl (Set.Ioc (0 : ℝ) θ) ▸ hx
    change F x = U.indicator F x
    by_cases hxU : x ∈ U
    · simp [Set.indicator_of_mem hxU]
    · rw [Set.indicator_of_notMem hxU]; dsimp only [F]
      have hgt : ¬ thetaDigit θ 1 x ≤ N := fun hle ↦ by
        have hge := le_thetaDigit_one_of_mem_Ioc hθ hm hθm hxIoc
        exact hxU (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hge, hle⟩)
          ((thetaDigit_one_eq_iff_mem_thetaCylinder1 hθ (hm.trans hge) x).mp rfl))
      simp [hgt]
  rw [integral_congr_ae hae,
    integral_indicator (Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_thetaCylinder1 θ i),
    integral_biUnion_finset (Finset.Icc m N) (fun i _ ↦ measurableSet_thetaCylinder1 θ i)
      (fun i _ j _ hij ↦ pairwise_disjoint_thetaCylinder1 hθ hij) (fun _ _ ↦ hF_int.integrableOn),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : m ≤ i := (Finset.mem_Icc.mp hi).1
  have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
  have hcongr : Set.EqOn F (fun _ ↦ g i) (thetaCylinder1 θ i) := fun x hx ↦ by
    simp only [F, (thetaDigit_one_eq_iff_mem_thetaCylinder1 hθ (hm.trans him) x).mpr hx, hiN,
      ↓reduceIte]
  rw [setIntegral_congr_fun (measurableSet_thetaCylinder1 θ i) hcongr, setIntegral_const,
    smul_eq_mul, thetaGaussMeasure_real_thetaCylinder1 hθ hm hθm him]
  ring

/-- Exact finite-sum formula for the expectation of the truncated first digit:
$\mathbb{E}_{\gamma_\theta}[\ell^{(N)}] = \frac{1}{\log(1 + \theta^2)}
\sum_{i=m}^N i \log\bigl(1 + \frac{1}{i(i+2)}\bigr)$. -/
theorem integral_truncDigit_one_eq_sum {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N : ℕ) :
    ∫ x, truncDigit θ N 1 x ∂(thetaGaussMeasure θ) =
      (1 / Real.log (1 + θ ^ 2)) *
        ∑ i ∈ Finset.Icc m N, (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) := by
  rw [show truncDigit θ N 1 = fun x ↦ if thetaDigit θ 1 x ≤ N then (thetaDigit θ 1 x : ℝ) else 0
    from funext (truncDigit_def θ N 1)]
  exact integral_trunc_comp_thetaDigit_one hθ hm hθm N (fun i : ℕ ↦ (i : ℝ))

private lemma sum_truncDigit_terms_le_one_add_log {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ∑ i ∈ Finset.Icc m N, (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ≤
      1 + Real.log (N : ℝ) := by
  have hterm : ∀ i ∈ Finset.Icc m N,
      (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ≤ (i : ℝ)⁻¹ := fun i hi ↦ by
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr (hm.trans (Finset.mem_Icc.mp hi).1)
    have hlog : Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ≤ 1 / ((i : ℝ) * ((i : ℝ) + 2)) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))]
    calc (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))
        ≤ (i : ℝ) * (1 / ((i : ℝ) * ((i : ℝ) + 2))) := mul_le_mul_of_nonneg_left hlog hipos.le
      _ = 1 / ((i : ℝ) + 2) := by field_simp [hipos.ne', show (i : ℝ) + 2 ≠ 0 by positivity]
      _ ≤ (i : ℝ)⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le hipos (by linarith)
  calc ∑ i ∈ Finset.Icc m N, (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))
      ≤ ∑ i ∈ Finset.Icc m N, (i : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ Finset.Icc 1 N, (i : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hm)
          (fun _ _ _ ↦ by positivity)
    _ = (harmonic N : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N

/-- Explicit non-asymptotic logarithmic upper bound on the truncated digit expectation:
$\mathbb{E}_{\gamma_\theta}[\ell^{(N)}] \le \frac{1}{\log(1 + \theta^2)} (1 + \log N)$ for all
`N : ℕ`. -/
theorem integral_truncDigit_one_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N : ℕ) :
    ∫ x, truncDigit θ N 1 x ∂(thetaGaussMeasure θ) ≤
      (1 / Real.log (1 + θ ^ 2)) * (1 + Real.log (N : ℝ)) := by
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  rw [integral_truncDigit_one_eq_sum hθ hm hθm N]
  exact mul_le_mul_of_nonneg_left (sum_truncDigit_terms_le_one_add_log hm N)
    (one_div_nonneg.mpr hlog_pos.le)

private lemma sum_inv_sub_succ_eq {m N : ℕ} (hN : m ≤ N) :
    ∑ i ∈ Finset.Icc m N, (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) =
      1 / (m : ℝ) - 1 / ((N : ℝ) + 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; push_cast; ring

private lemma log_sub_le_sum_truncDigit_terms {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) :
    Real.log (N : ℝ) - ((harmonic m : ℝ) + 1) ≤
      ∑ i ∈ Finset.Icc m N, (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) := by
  have hterm : ∀ i ∈ Finset.Icc m N,
      1 / ((i : ℝ) + 1) - (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) ≤
        (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) := fun i hi ↦ by
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr (hm.trans (Finset.mem_Icc.mp hi).1)
    have hi1pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hi2pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hlog_lb : 1 / ((i : ℝ) + 1) ^ 2 ≤ Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) := by
      have h1 := Real.one_sub_inv_le_log_of_pos
        (by positivity : 0 < 1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))
      rwa [show 1 - (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))⁻¹ = 1 / ((i : ℝ) + 1) ^ 2 by
        field_simp [hipos.ne', hi1pos.ne', hi2pos.ne']; ring] at h1
    have hsq_le : 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 / (i : ℝ) - 1 / ((i : ℝ) + 1) := by
      rw [show 1 / (i : ℝ) - 1 / ((i : ℝ) + 1) = 1 / ((i : ℝ) * ((i : ℝ) + 1)) by
        field_simp [hipos.ne', hi1pos.ne']; ring]
      exact one_div_le_one_div_of_le (mul_pos hipos hi1pos) (by nlinarith)
    have hsplit :
        (i : ℝ) * (1 / ((i : ℝ) + 1) ^ 2) = 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 1) ^ 2 := by
      field_simp [hi1pos.ne']; ring
    calc 1 / ((i : ℝ) + 1) - (1 / (i : ℝ) - 1 / ((i : ℝ) + 1))
        ≤ (i : ℝ) * (1 / ((i : ℝ) + 1) ^ 2) := by linarith
      _ ≤ (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hlog_lb hipos.le
  have hshift : ∑ i ∈ Finset.Icc m N, (1 / ((i : ℝ) + 1)) =
      (harmonic (N + 1) : ℝ) - (harmonic m : ℝ) := by
    have h1 : ∑ i ∈ Finset.Icc m N, (1 / ((i : ℝ) + 1)) =
        ∑ j ∈ Finset.Icc (m + 1) (N + 1), (j : ℝ)⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
        ← Finset.sum_Ico_add' (fun j : ℕ ↦ (j : ℝ)⁻¹) m (N + 1) 1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_add, Nat.cast_one, one_div]
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (N + 1)) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by simp only [Finset.mem_Icc] at hj1 hj2; omega
    have hsum := Finset.sum_union hdisj (f := fun j : ℕ ↦ (j : ℝ)⁻¹)
    rw [show Finset.Icc 1 m ∪ Finset.Icc (m + 1) (N + 1) = Finset.Icc 1 (N + 1) by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega] at hsum
    have hhar (k : ℕ) : (harmonic k : ℝ) = ∑ j ∈ Finset.Icc 1 k, (j : ℝ)⁻¹ := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [h1, hhar m, hhar (N + 1)]; linarith
  have htele : ∑ i ∈ Finset.Icc m N, (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) ≤ 1 := by
    rw [sum_inv_sub_succ_eq hN]
    have h1m : 1 / (m : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hm)
    linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
  have hlog_le : Real.log (N : ℝ) ≤ (harmonic (N + 1) : ℝ) :=
    (Real.log_le_log (Nat.cast_pos.mpr (hm.trans hN))
      (by exact_mod_cast (show N ≤ N + 2 by omega))).trans (log_add_one_le_harmonic (N + 1))
  calc Real.log (N : ℝ) - ((harmonic m : ℝ) + 1)
      ≤ (∑ i ∈ Finset.Icc m N, 1 / ((i : ℝ) + 1)) -
          ∑ i ∈ Finset.Icc m N, (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) := by linarith
    _ = ∑ i ∈ Finset.Icc m N, (1 / ((i : ℝ) + 1) - (1 / (i : ℝ) - 1 / ((i : ℝ) + 1))) :=
        (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ i ∈ Finset.Icc m N, (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) :=
        Finset.sum_le_sum hterm

private lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Ratio form of the truncated-digit expectation asymptotic:
$\mathbb{E}_{\gamma_\theta}[\ell^{(N)}] / \log N \to 1 / \log(1 + \theta^2)$ as $N \to \infty$. -/
theorem tendsto_integral_truncDigit_div_log {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    Tendsto (fun N : ℕ ↦ (∫ x, truncDigit θ N 1 x ∂(thetaGaussMeasure θ)) / Real.log (N : ℝ))
      atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
  have hsum_tendsto :
      Tendsto
        (fun N : ℕ ↦
          (∑ i ∈ Finset.Icc m N, (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))) /
            Real.log (N : ℝ))
        atTop (𝓝 1) := by
    have hlo : Tendsto (fun N : ℕ ↦ 1 - ((harmonic m : ℝ) + 1) / Real.log (N : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
    have hhi : Tendsto (fun N : ℕ ↦ 1 + 1 / Real.log (N : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · refine eventually_atTop.mpr ⟨max m 2, fun N hN ↦ ?_⟩
      have hlogN : 0 < Real.log (N : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < N by have := (le_max_right m 2).trans hN; omega))
      have hdiv := div_le_div_of_nonneg_right
        (log_sub_le_sum_truncDigit_terms hm ((le_max_left m 2).trans hN)) hlogN.le
      rwa [sub_div, div_self hlogN.ne'] at hdiv
    · refine eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hdiv := div_le_div_of_nonneg_right (sum_truncDigit_terms_le_one_add_log hm N) hlogN.le
      rwa [add_div, div_self hlogN.ne', add_comm] at hdiv
  have hrew : (fun N : ℕ ↦ (∫ x, truncDigit θ N 1 x ∂(thetaGaussMeasure θ)) / Real.log (N : ℝ)) =
      fun N : ℕ ↦ (1 / Real.log (1 + θ ^ 2)) *
        ((∑ i ∈ Finset.Icc m N, (i : ℝ) * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))) /
          Real.log (N : ℝ)) :=
    funext fun N ↦ by rw [integral_truncDigit_one_eq_sum hθ hm hθm N, mul_div_assoc]
  rw [hrew]
  simpa only [mul_one] using hsum_tendsto.const_mul (1 / Real.log (1 + θ ^ 2))

/-- Asymptotic equivalence for the truncated-digit expectation:
$\mathbb{E}_{\gamma_\theta}[\ell^{(N)}] \sim \frac{1}{\log(1 + \theta^2)} \log N$ as
$N \to \infty$. -/
theorem integral_truncDigit_isEquivalent {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    (fun N : ℕ ↦ ∫ x, truncDigit θ N 1 x ∂(thetaGaussMeasure θ)) ~[atTop]
      fun N : ℕ ↦ (1 / Real.log (1 + θ ^ 2)) * Real.log (N : ℝ) := by
  have hc_pos : 0 < 1 / Real.log (1 + θ ^ 2) := one_div_pos.mpr (Real.log_pos (by nlinarith))
  have hnz : ∀ᶠ N : ℕ in atTop, (1 / Real.log (1 + θ ^ 2)) * Real.log (N : ℝ) ≠ 0 :=
    eventually_atTop.mpr ⟨2, fun N hN ↦
      mul_ne_zero hc_pos.ne' (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne'⟩
  rw [Asymptotics.isEquivalent_iff_tendsto_one hnz]
  have h := (tendsto_integral_truncDigit_div_log hθ hm hθm).div_const (1 / Real.log (1 + θ ^ 2))
  rw [div_self hc_pos.ne'] at h
  refine h.congr fun N ↦ ?_
  change _ = (∫ x, truncDigit θ N 1 x ∂(thetaGaussMeasure θ)) /
    ((1 / Real.log (1 + θ ^ 2)) * Real.log (N : ℝ))
  rw [div_div, mul_comm (Real.log (N : ℝ))]

private lemma eventually_khinchineTruncLevel_bounds :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ (2 : ℝ) ≤ Real.log (n : ℝ) ∧ (n : ℝ) < (khinchineTruncLevel n : ℝ) ∧
        (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) ≤ (khinchineTruncLevel n : ℝ) := by
  have hlog2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop 2, hlog2] with n hn hlog
  have hfl := Nat.sub_one_lt_floor ((n : ℝ) * Real.log (n : ℝ))
  rw [khinchineTruncLevel_def]
  exact ⟨hn, hlog, by nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn],
    by nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]⟩

private lemma tendsto_khinchineTruncLevel_atTop : Tendsto khinchineTruncLevel atTop atTop :=
  tendsto_atTop_mono' atTop
    (eventually_khinchineTruncLevel_bounds.mono fun _ h ↦ by exact_mod_cast h.2.2.1.le)
    tendsto_id

private lemma tendsto_log_khinchineTruncLevel_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (khinchineTruncLevel n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨max b 0 ^ 2, fun x hx ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩).comp
      tendsto_log_nat_atTop
  have hhi : Tendsto (fun n : ℕ ↦ 1 + 2 / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_khinchineTruncLevel_bounds] with n ⟨hn, hlog, hgt, _⟩
    exact (one_le_div (by linarith)).mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hgt.le)
  · filter_upwards [eventually_khinchineTruncLevel_bounds] with n ⟨hn, hlog, hgt, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hfl_le : (khinchineTruncLevel n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      rw [khinchineTruncLevel_def]; exact Nat.floor_le (mul_nonneg hn_pos.le hlog_pos.le)
    have hlog_le : Real.log (khinchineTruncLevel n : ℝ) ≤
        Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) :=
      (Real.log_le_log (hn_pos.trans hgt) hfl_le).trans_eq (Real.log_mul hn_pos.ne' hlog_pos.ne')
    have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlog_pos)
      rw [Real.log_sqrt hlog_pos.le] at h1; linarith
    have hdiv_sqrt : 2 * Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) =
        2 / Real.sqrt (Real.log (n : ℝ)) := by
      have hsq_ne : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      have hsq_eq := Real.mul_self_sqrt hlog_pos.le
      field_simp [hlog_pos.ne', hsq_ne]; linarith
    calc Real.log (khinchineTruncLevel n : ℝ) / Real.log (n : ℝ)
        ≤ (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hlog_pos.le
      _ = 1 + Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
          rw [add_div, div_self hlog_pos.ne']
      _ ≤ 1 + 2 * Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) := by gcongr
      _ = 1 + 2 / Real.sqrt (Real.log (n : ℝ)) := by rw [hdiv_sqrt]

/-- Normalized expectation convergence for the truncated partial sum at
$N(n) = \lfloor n \log n \rfloor$:
$\mathbb{E}_{\gamma_\theta}[S_{n,\theta}^{(N(n))}] / (n \log n) \to 1 / \log(1 + \theta^2)$. -/
theorem tendsto_integral_truncDigitSum_div {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    Tendsto
      (fun n : ℕ ↦
        (∫ x, truncDigitSum θ (khinchineTruncLevel n) n x ∂(thetaGaussMeasure θ)) /
          ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
  have h1 := (tendsto_integral_truncDigit_div_log hθ hm hθm).comp tendsto_khinchineTruncLevel_atTop
  have hprod : Tendsto
      (fun n : ℕ ↦
        ((∫ x, truncDigit θ (khinchineTruncLevel n) 1 x ∂(thetaGaussMeasure θ)) /
            Real.log (khinchineTruncLevel n : ℝ)) *
          (Real.log (khinchineTruncLevel n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (1 / Real.log (1 + θ ^ 2))) := by
    simpa only [Function.comp_def, mul_one] using h1.mul tendsto_log_khinchineTruncLevel_div_log
  refine hprod.congr' ?_
  filter_upwards [eventually_khinchineTruncLevel_bounds] with n ⟨hn, hlog, hgt, _⟩
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hlogN_ne : Real.log (khinchineTruncLevel n : ℝ) ≠ 0 :=
    (Real.log_pos (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])).ne'
  have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (by linarith : 0 < Real.log (n : ℝ)).ne'
  rw [integral_truncDigitSum hθ hm hθm (khinchineTruncLevel n) n]
  field_simp [hn_ne, hlogN_ne, hlogn_ne]

end TruncatedExpectation

/-! ### 3. Lemma 3.2: Negligibility of the Remainder Sum -/

section RemainderNegligible

/-- Negligibility of the remainder sum: with $N(n) = \lfloor n \log n \rfloor$, the normalized
remainder sum $R_n^{(N(n))} / (n \log n)$ converges to $0$ in $\gamma_\theta$-probability. -/
theorem tendsto_measureReal_remainderDigitSum_div_gt {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        (thetaGaussMeasure θ).real
          {x ∈ Set.Icc 0 θ |
            ε < remainderDigitSum θ (khinchineTruncLevel n) n x /
              ((n : ℝ) * Real.log (n : ℝ))})
      atTop (𝓝 0) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have hdom : Tendsto (fun n : ℕ ↦ (1 / Real.log (1 + θ ^ 2)) * (2 / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop).const_mul (1 / Real.log (1 + θ ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
  have hNm : ∀ᶠ n : ℕ in atTop, m ≤ khinchineTruncLevel n :=
    tendsto_khinchineTruncLevel_atTop.eventually (eventually_ge_atTop m)
  filter_upwards [eventually_khinchineTruncLevel_bounds, hNm] with n ⟨hn, hlog, _, hhalf⟩ hNge
  let N : ℕ := khinchineTruncLevel n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have han_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn_pos
  have hN1 : 1 ≤ N := hm.trans hNge
  have hsub :
      {x ∈ Set.Icc 0 θ | ε < remainderDigitSum θ N n x / ((n : ℝ) * Real.log (n : ℝ))} ⊆
        ⋃ k ∈ Finset.Icc 1 n, {x : ℝ | N < thetaDigit θ k x} := by
    intro x hx
    have hrem_pos : 0 < remainderDigitSum θ N n x := by nlinarith [(lt_div_iff₀ han_pos).mp hx.2]
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hzero : remainderDigitSum θ N n x = 0 := by
      rw [remainderDigitSum_def]
      exact Finset.sum_eq_zero fun k hk ↦ by simp [not_lt.mpr (hnot k hk)]
    linarith
  have hstat :
      ∑ k ∈ Finset.Icc 1 n, (thetaGaussMeasure θ).real {x : ℝ | N < thetaDigit θ k x} =
        (n : ℝ) * (thetaGaussMeasure θ).real {x : ℝ | N < thetaDigit θ 1 x} := by
    have hcongr :
        ∑ k ∈ Finset.Icc 1 n, (thetaGaussMeasure θ).real {x : ℝ | N < thetaDigit θ k x} =
          ∑ _ ∈ Finset.Icc 1 n, (thetaGaussMeasure θ).real {x : ℝ | N < thetaDigit θ 1 x} :=
      Finset.sum_congr rfl fun k hk ↦
        thetaGaussMeasure_real_thetaDigit_eq_first hθ hm hθm (Finset.mem_Icc.mp hk).1 (Set.Ioi N)
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have htail := thetaGaussMeasure_real_thetaDigit_gt_le hθ hm hθm le_rfl hN1 (by omega : m ≤ N + 1)
  have hratio : (n : ℝ) * (1 / (N : ℝ)) ≤ 2 / Real.log (n : ℝ) := by
    rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hN1) hlogn_pos]; linarith
  calc (thetaGaussMeasure θ).real
          {x ∈ Set.Icc 0 θ | ε < remainderDigitSum θ N n x / ((n : ℝ) * Real.log (n : ℝ))}
      ≤ (n : ℝ) * (thetaGaussMeasure θ).real {x : ℝ | N < thetaDigit θ 1 x} := by
        refine ((measureReal_mono hsub (measure_ne_top _ _)).trans ?_).trans_eq hstat
        exact measureReal_biUnion_finset_le _ _
    _ ≤ (n : ℝ) * ((1 / Real.log (1 + θ ^ 2)) * (1 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left htail hn_pos.le
    _ = (1 / Real.log (1 + θ ^ 2)) * ((n : ℝ) * (1 / (N : ℝ))) := by ring
    _ ≤ (1 / Real.log (1 + θ ^ 2)) * (2 / Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (one_div_nonneg.mpr hlog_pos.le)

end RemainderNegligible

/-! ### 4. Second-Moment and $\psi$-Mixing Variance Bounds -/

section VarianceBounds

/-- Second-moment upper bound for the truncated first digit:
$\mathbb{E}_{\gamma_\theta}[(\ell^{(N)})^2] \le \frac{N}{\log(1 + \theta^2)}$. -/
theorem integral_truncDigit_one_sq_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N : ℕ) :
    ∫ x, (truncDigit θ N 1 x) ^ 2 ∂(thetaGaussMeasure θ) ≤
      (1 / Real.log (1 + θ ^ 2)) * (N : ℝ) := by
  have hlog_pos : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  rw [show (fun x ↦ (truncDigit θ N 1 x) ^ 2) =
      fun x ↦ if thetaDigit θ 1 x ≤ N then ((thetaDigit θ 1 x : ℝ) ^ 2) else 0 from
      funext fun x ↦ by rw [truncDigit_def]; split_ifs <;> simp,
    integral_trunc_comp_thetaDigit_one hθ hm hθm N (fun i : ℕ ↦ (i : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hlog_pos.le)
  have hterm : ∀ i ∈ Finset.Icc m N,
      (i : ℝ) ^ 2 * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ≤ 1 := fun i hi ↦ by
    have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr (hm.trans (Finset.mem_Icc.mp hi).1)
    have hlog : Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ≤ 1 / ((i : ℝ) * ((i : ℝ) + 2)) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))]
    have hinv : 1 / ((i : ℝ) * ((i : ℝ) + 2)) ≤ 1 / (i : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hipos) (by nlinarith)
    calc (i : ℝ) ^ 2 * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))
        ≤ (i : ℝ) ^ 2 * (1 / (i : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hlog.trans hinv) (sq_nonneg _)
      _ = 1 := mul_one_div_cancel (sq_pos_of_pos hipos).ne'
  calc ∑ i ∈ Finset.Icc m N, (i : ℝ) ^ 2 * Real.log (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)))
      ≤ ∑ _ ∈ Finset.Icc m N, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = ((N + 1 - m : ℕ) : ℝ) := by simp [Finset.sum_const, Nat.card_Icc]
    _ ≤ (N : ℝ) := by exact_mod_cast (show N + 1 - m ≤ N by omega)

/-- Single-digit variance upper bound: for `1 ≤ k`,
$\mathrm{Var}_{\gamma_\theta}(\ell_k \mathbf{1}_{\{\ell_k \le N\}}) \le
\frac{N}{\log(1 + \theta^2)}$. -/
theorem variance_truncDigit_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Var[truncDigit θ N k; thetaGaussMeasure θ] ≤ (1 / Real.log (1 + θ ^ 2)) * (N : ℝ) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  rw [variance_truncDigit_eq_first hθ hm hθm N hk]
  exact (variance_le_expectation_sq (measurable_truncDigit θ N 1).aestronglyMeasurable).trans
    (integral_truncDigit_one_sq_le hθ hm hθm N)

/-- **$\psi$-mixing variance bound for truncated partial sums**:
$\mathrm{Var}_{\gamma_\theta}(S_{n,\theta}^{(N)}) \le
\bigl(1 + 2 \sum_{r=0}^\infty \psi_m(r + 1)\bigr) \cdot \frac{n N}{\log(1 + \theta^2)}$. -/
theorem variance_truncDigitSum_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (N n : ℕ) :
    Var[truncDigitSum θ N n; thetaGaussMeasure θ] ≤
      (1 + 2 * ∑' r : ℕ, thetaPsiRate m (r + 1)) * (1 / Real.log (1 + θ ^ 2)) *
        (n : ℝ) * (N : ℝ) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  have hsum_eq : truncDigitSum θ N n = fun x ↦ ∑ j ∈ Finset.range n, truncDigit θ N (j + 1) x := by
    ext x
    rw [truncDigitSum_def, Finset.range_eq_Ico,
      Finset.sum_Ico_add' (fun k ↦ truncDigit θ N k x) 0 n 1]
    simp only [Nat.zero_add, Finset.Ico_add_one_right_eq_Icc]
  rw [hsum_eq]
  have hvar_le :=
    (isPsiMixing_thetaDigit hθ hm hθm).variance_sum_le
      (fun j ↦ measurable_thetaDigit θ (j + 1))
      ((summable_nat_add_iff 1).mpr (summable_thetaPsiRate hm))
      (fun j ↦ measurable_truncDigit_blockSigma θ N j)
      (Finset.range n) (fun j _ ↦ memLp_truncDigit hθ N (j + 1))
  have hfac_nn : 0 ≤ 1 + 2 * ∑' r : ℕ, thetaPsiRate m (r + 1) := by
    have htsum : 0 ≤ ∑' r : ℕ, thetaPsiRate m (r + 1) :=
      tsum_nonneg fun r ↦ (thetaPsiRate_pos m (r + 1)).le
    linarith
  have hinner :
      ∑ j ∈ Finset.range n, Var[truncDigit θ N (j + 1); thetaGaussMeasure θ] ≤
        (n : ℝ) * ((1 / Real.log (1 + θ ^ 2)) * (N : ℝ)) := by
    calc ∑ j ∈ Finset.range n, Var[truncDigit θ N (j + 1); thetaGaussMeasure θ]
        ≤ ∑ _ ∈ Finset.range n, (1 / Real.log (1 + θ ^ 2)) * (N : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ variance_truncDigit_le hθ hm hθm N (Nat.succ_pos j)
      _ = (n : ℝ) * ((1 / Real.log (1 + θ ^ 2)) * (N : ℝ)) := by simp [Finset.sum_const]
  calc Var[fun x ↦ ∑ j ∈ Finset.range n, truncDigit θ N (j + 1) x; thetaGaussMeasure θ]
      ≤ (1 + 2 * ∑' r : ℕ, thetaPsiRate m (r + 1)) *
          ((n : ℝ) * ((1 / Real.log (1 + θ ^ 2)) * (N : ℝ))) :=
        hvar_le.trans (mul_le_mul_of_nonneg_left hinner hfac_nn)
    _ = (1 + 2 * ∑' r : ℕ, thetaPsiRate m (r + 1)) * (1 / Real.log (1 + θ ^ 2)) *
          (n : ℝ) * (N : ℝ) := by ring

end VarianceBounds

/-! ### 5. Lemma 3.4 and Theorem 1.3 (Khinchine's Weak Law) -/

section KhinchineTheorem

/-- Convergence in probability of the truncated sum: with $N(n) = \lfloor n \log n \rfloor$, the
normalized truncated partial sum $S_{n,\theta}^{(N(n))} / (n \log n)$ converges in
$\gamma_\theta$-probability to $1 / \log(1 + \theta^2)$. -/
theorem tendsto_measureReal_truncDigitSum_div_sub_gt {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        (thetaGaussMeasure θ).real
          {x ∈ Set.Icc 0 θ |
            ε < |truncDigitSum θ (khinchineTruncLevel n) n x / ((n : ℝ) * Real.log (n : ℝ)) -
              1 / Real.log (1 + θ ^ 2)|})
      atTop (𝓝 0) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  let c : ℝ := 1 / Real.log (1 + θ ^ 2)
  let C : ℝ := (1 + 2 * ∑' r : ℕ, thetaPsiRate m (r + 1)) * c
  have hC_nn : 0 ≤ C := by
    have htsum : 0 ≤ ∑' r : ℕ, thetaPsiRate m (r + 1) :=
      tsum_nonneg fun r ↦ (thetaPsiRate_pos m (r + 1)).le
    exact mul_nonneg (by linarith) (one_div_nonneg.mpr (Real.log_pos (by nlinarith)).le)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop :
      Tendsto (fun n : ℕ ↦ (C / (ε / 2) ^ 2) / Real.log (n : ℝ)) atTop (𝓝 0))
  have hmean : ∀ᶠ n : ℕ in atTop,
      |(∫ x, truncDigitSum θ (khinchineTruncLevel n) n x ∂(thetaGaussMeasure θ)) /
          ((n : ℝ) * Real.log (n : ℝ)) - c| < ε / 2 := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_integral_truncDigitSum_div hθ hm hθm)
      (ε / 2) (half_pos hε)
    exact eventually_atTop.mpr ⟨N₀, fun n hn ↦ by simpa only [Real.dist_eq] using hN₀ n hn⟩
  filter_upwards [eventually_ge_atTop 2, hmean] with n hn hμ_close
  let N : ℕ := khinchineTruncLevel n
  let a : ℝ := (n : ℝ) * Real.log (n : ℝ)
  let μn : ℝ := ∫ x, truncDigitSum θ N n x ∂(thetaGaussMeasure θ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have ha_pos : 0 < a := mul_pos hn_pos hlogn_pos
  have hsub :
      {x ∈ Set.Icc 0 θ | ε < |truncDigitSum θ N n x / a - c|} ⊆
        {x : ℝ | (ε / 2) * a ≤ |truncDigitSum θ N n x - μn|} := fun x hx ↦ by
    have h1 : ε / 2 < |truncDigitSum θ N n x / a - μn / a| := by
      linarith [abs_sub_le (truncDigitSum θ N n x / a) (μn / a) c, hx.2, hμ_close]
    rw [← sub_div, abs_div, abs_of_pos ha_pos, lt_div_iff₀ ha_pos] at h1
    exact h1.le
  have hcheb :
      (thetaGaussMeasure θ).real {x : ℝ | (ε / 2) * a ≤ |truncDigitSum θ N n x - μn|} ≤
        Var[truncDigitSum θ N n; thetaGaussMeasure θ] / ((ε / 2) * a) ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (meas_ge_le_variance_div_sq (memLp_truncDigitSum hθ N n)
          (mul_pos (half_pos hε) ha_pos))).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
  have hfl_le : (N : ℝ) ≤ a := by
    rw [show N = Nat.floor a from rfl]; exact Nat.floor_le ha_pos.le
  have hvar : Var[truncDigitSum θ N n; thetaGaussMeasure θ] ≤ C * (n : ℝ) * a :=
    (variance_truncDigitSum_le hθ hm hθm N n).trans
      (mul_le_mul_of_nonneg_left hfl_le (mul_nonneg hC_nn hn_pos.le))
  have halg : C * (n : ℝ) * a / ((ε / 2) * a) ^ 2 = (C / (ε / 2) ^ 2) / Real.log (n : ℝ) := by
    dsimp only [a]; field_simp [hn_pos.ne', hlogn_pos.ne', (half_pos hε).ne']
  calc (thetaGaussMeasure θ).real {x ∈ Set.Icc 0 θ | ε < |truncDigitSum θ N n x / a - c|}
      ≤ Var[truncDigitSum θ N n; thetaGaussMeasure θ] / ((ε / 2) * a) ^ 2 :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans hcheb
    _ ≤ (C / (ε / 2) ^ 2) / Real.log (n : ℝ) :=
        (div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq halg

/-- **Khinchine's Weak Law for $\theta$-Expansions (real-measure form)**: for `0 < θ`, `1 ≤ m`,
`θ ^ 2 = 1 / m`, and every `ε > 0`,
$\gamma_\theta(\{x \in [0, \theta] :
|S_{n,\theta}(x) / (n \log n) - 1 / \log(1 + \theta^2)| > \varepsilon\}) \to 0$ as
$n \to \infty$. -/
theorem khinchine_weak_law_real {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        (thetaGaussMeasure θ).real
          {x ∈ Set.Icc 0 θ |
            ε < |(thetaDigitSum θ n x : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) -
              1 / Real.log (1 + θ ^ 2)|})
      atTop (𝓝 0) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  have hsum : Tendsto
      (fun n : ℕ ↦
        (thetaGaussMeasure θ).real
            {x ∈ Set.Icc 0 θ |
              ε / 2 < |truncDigitSum θ (khinchineTruncLevel n) n x / ((n : ℝ) * Real.log (n : ℝ)) -
                1 / Real.log (1 + θ ^ 2)|} +
          (thetaGaussMeasure θ).real
            {x ∈ Set.Icc 0 θ |
              ε / 2 < remainderDigitSum θ (khinchineTruncLevel n) n x /
                ((n : ℝ) * Real.log (n : ℝ))})
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_measureReal_truncDigitSum_div_sub_gt hθ hm hθm (half_pos hε)).add
        (tendsto_measureReal_remainderDigitSum_div_gt hθ hm hθm (half_pos hε))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_ge_atTop 2] with n hn
  let N : ℕ := khinchineTruncLevel n
  let a : ℝ := (n : ℝ) * Real.log (n : ℝ)
  have ha_pos : 0 < a :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hsub :
      {x ∈ Set.Icc 0 θ | ε < |(thetaDigitSum θ n x : ℝ) / a - 1 / Real.log (1 + θ ^ 2)|} ⊆
        {x ∈ Set.Icc 0 θ | ε / 2 < |truncDigitSum θ N n x / a - 1 / Real.log (1 + θ ^ 2)|} ∪
          {x ∈ Set.Icc 0 θ | ε / 2 < remainderDigitSum θ N n x / a} := fun x hx ↦ by
    have hrem_nn : 0 ≤ remainderDigitSum θ N n x := by
      rw [remainderDigitSum_def]; exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity
    have hrem_div_nn : 0 ≤ remainderDigitSum θ N n x / a := div_nonneg hrem_nn ha_pos.le
    have htri : |(thetaDigitSum θ n x : ℝ) / a - 1 / Real.log (1 + θ ^ 2)| ≤
        |truncDigitSum θ N n x / a - 1 / Real.log (1 + θ ^ 2)| +
          remainderDigitSum θ N n x / a := by
      rw [← truncDigitSum_add_remainderDigitSum θ N n x, add_div, add_sub_right_comm]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hrem_div_nn])
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_lt] at hnot
    linarith [hx.2, hnot.1 hx.1, hnot.2 hx.1]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- **Khinchine's Weak Law for $\theta$-Expansions**: for `0 < θ`, `1 ≤ m`, `θ ^ 2 = 1 / m`, and
every `ε > 0`,
$\lim_{n \to \infty} \gamma_\theta\bigl(\{x \in [0, \theta] :
|S_{n,\theta}(x) / (n \log n) - 1 / \log(1 + \theta^2)| > \varepsilon\}\bigr) = 0$. -/
theorem khinchine_weak_law {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        thetaGaussMeasure θ
          {x ∈ Set.Icc 0 θ |
            ε < |(thetaDigitSum θ n x : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) -
              1 / Real.log (1 + θ ^ 2)|})
      atTop (𝓝 0) := by
  have := isProbabilityMeasure_thetaGaussMeasure hθ
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp (khinchine_weak_law_real hθ hm hθm hε)
  rw [ENNReal.ofReal_zero] at h
  exact h.congr fun n ↦ ofReal_measureReal (h := measure_ne_top _ _)

end KhinchineTheorem

end Papers.arxiv_2601_13296
