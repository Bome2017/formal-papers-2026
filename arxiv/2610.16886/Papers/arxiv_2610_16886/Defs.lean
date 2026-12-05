module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezra Greenberg, Nicolas Loizou,
   "Extragradient and Past Extragradient Methods for $(L_0,L_1)$-Lipschitz Variational
   Inequalities", arXiv:2610.16886, https://arxiv.org/abs/2610.16886v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.GeneralizedLipschitz

/-!
# Core Definitions, Technical Inequalities, Merit Functions, and Step Pre-Descent

Foundational definitions, technical inner-product and projection inequalities, restricted and
primal variational inequality gap functions, stepsize-weighted ergodic averages, unified
single-step pre-descent inequalities, and Extragradient (EG) and Past Extragradient (PEG) stepsize
schedules, iterates, and lower-bound constants for $\alpha$-symmetric $(L_0, L_1)$-Lipschitz
variational inequalities under standard Lean axioms.

## Main declarations

- **Technical inequalities & projection properties**: `norm_add_sq_le_young`,
  `norm_add_sq_le_two_mul`, `neg_norm_sq_le_young`, `neg_norm_sub_sq_le_young`,
  `two_mul_le_add_sq`, `inner_le_norm_mul`, `norm_hilbertProjection_sub_le`,
  `inner_sub_hilbertProjection_le_zero`, `norm_sub_hilbertProjection_sq_le`,
  `hilbertProjection_univ_eq`, `hilbertProjection_univ`, `isVariationalInequalitySol_univ_iff`,
  `mu_le_of_stronglyMonotone_one`, `mu_le_of_stronglyMonotone_lt_one`.
- **Merit functions, restricted balls & ergodic averages**: `restrictedGap`, `primalGap`,
  `egRestrictedSet`, `pegRestrictedSet`, `convex_egRestrictedSet`, `convex_pegRestrictedSet`,
  `restrictedGap_nonneg_of_mem`, `bddAbove_restrictedGap_of_bounded`, `bddAbove_egRestrictedSet`,
  `bddAbove_pegRestrictedSet`, `restrictedGap_le_primalGap`, `ergodicAvg`,
  `ergodicAvg_mem_of_convex`, `gap_lemma`, `restrictedGap_ergodicAvg_le`.
- **Unified & single-step pre-descent**: `unified_predescent`, `eg_step_predescent_strong`,
  `eg_step_predescent_monotone`, `peg_step_predescent_strong`, `peg_step_predescent_monotone`,
  `eg_one_step_lip_bound`, `peg_one_step_lip_bound`.
- **EG & PEG stepsizes, sequences & lower-bound constants**: `cNu`, `egAuxA`, `egStepsize`,
  `egSeq`, `egGamma`, `egExtrap`, `pegAuxS`, `pegStepsize`, `pegPair`, `pegSeq`, `pegPrevExtrap`,
  `pegGamma`, `pegExtrap`, `pegLyapunov`, `egM1`, `egMAlpha`, `egLowerGamma`, `pegM1`,
  `pegQAlpha`, `pegMAlpha`, `pegDelta`, `pegLowerGamma`.

## Source correspondence

Formalizes `arXiv:2610.16886v1` (`main.tex`):
- Equations `\eqref{EG_update}` and `\eqref{PEG_update}` (`main.tex:152-177`): `egSeq`,
  `egGamma`, `egExtrap`, `pegPair`, `pegSeq`, `pegPrevExtrap`, `pegGamma`, `pegExtrap`.
- Equations `\eqref{EG Stepsizes}` and `\eqref{Popov stepsizes}` and Lemmas 2.2--2.5
  (`main.tex:360-481`): `cNu`, `egAuxA`, `egStepsize`, `pegAuxS`, `pegStepsize`, `pegLyapunov`,
  `egM1`, `egMAlpha`, `egLowerGamma`, `pegM1`, `pegQAlpha`, `pegMAlpha`, `pegDelta`,
  `pegLowerGamma`.
- Section 3.1 & Appendix E.1 (`main.tex:493-516, 1895-1904`): `restrictedGap`, `primalGap`,
  `egRestrictedSet`, `pegRestrictedSet`, `ergodicAvg`, `restrictedGap_le_primalGap`.
- Appendix C (`\label{app:technical lemmas}`, `main.tex:791-913`):
  - `\label{full young}`, `\label{Young-like}`: `norm_add_sq_le_young`,
    `norm_add_sq_le_two_mul`, `neg_norm_sq_le_young`, `neg_norm_sub_sq_le_young`.
  - `\label{trivial ineq}`, `\label{cauchy-schwarz}`: `two_mul_le_add_sq`, `inner_le_norm_mul`.
  - `\label{Nonexpansive}`, `\label{proj norm diff}`:
    `norm_hilbertProjection_sub_le`, `inner_sub_hilbertProjection_le_zero`,
    `norm_sub_hilbertProjection_sq_le`.
  - `\label{mu L0 L1}`: `mu_le_of_stronglyMonotone_one`, `mu_le_of_stronglyMonotone_lt_one`.
  - `\label{Gap lemma}`: `gap_lemma`, `restrictedGap_ergodicAvg_le`.
  - `\label{lem:unified predescent}`: `unified_predescent`.
- Appendix E general single-step descent (`\label{lem: eg descent}`,
  `main.tex:1177-1251, 1700-1704`): `eg_step_predescent_strong`, `eg_step_predescent_monotone`,
  `peg_step_predescent_strong`, `peg_step_predescent_monotone`, `eg_one_step_lip_bound`,
  `peg_one_step_lip_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16886

open GameTheory MonotoneOperator Finset Set
open scoped RealInnerProductSpace Topology

section TechnicalLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parameterized squared-norm Young inequality $\|a + b\|^2 \le (1 + \beta^{-1})\|a\|^2 +
(1 + \beta)\|b\|^2$ for $\beta > 0$. -/
theorem norm_add_sq_le_young (a b : E) {β : ℝ} (hβ : 0 < β) :
    ‖a + b‖ ^ 2 ≤ (1 + β⁻¹) * ‖a‖ ^ 2 + (1 + β) * ‖b‖ ^ 2 := by
  have hcs : ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : 0 ≤ (‖a‖ - β * ‖b‖) ^ 2 / β := div_nonneg (sq_nonneg _) hβ.le
  have hid : (1 + β⁻¹) * ‖a‖ ^ 2 + (1 + β) * ‖b‖ ^ 2 -
      (‖a‖ ^ 2 + 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2) = (‖a‖ - β * ‖b‖) ^ 2 / β := by
    field_simp [hβ.ne']; ring
  rw [norm_add_sq_real]
  linarith

/-- Symmetric squared-norm inequality $\|a + b\|^2 \le 2\|a\|^2 + 2\|b\|^2$. -/
theorem norm_add_sq_le_two_mul (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa [one_add_one_eq_two] using norm_add_sq_le_young a b zero_lt_one

/-- Negated squared-norm Young inequality $-\|a\|^2 \le -\frac{1}{1 + \beta}\|a + b\|^2 +
\frac{1}{\beta}\|b\|^2$ for $\beta > 0$. -/
theorem neg_norm_sq_le_young (a b : E) {β : ℝ} (hβ : 0 < β) :
    -‖a‖ ^ 2 ≤ -(1 / (1 + β)) * ‖a + b‖ ^ 2 + (1 / β) * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_le_young a b (inv_pos.mpr hβ)
  rw [inv_inv] at h1
  have h1β : 0 < 1 + β := by linarith
  have hdiv := div_le_div_of_nonneg_right h1 h1β.le
  have hrhs : ((1 + β) * ‖a‖ ^ 2 + (1 + β⁻¹) * ‖b‖ ^ 2) / (1 + β) =
      ‖a‖ ^ 2 + (1 / β) * ‖b‖ ^ 2 := by
    field_simp [hβ.ne', h1β.ne']; ring
  rw [hrhs] at hdiv
  linarith [show ‖a + b‖ ^ 2 / (1 + β) = (1 / (1 + β)) * ‖a + b‖ ^ 2 by ring]

/-- Difference-form negated Young inequality $-\|\hat{x} - y\|^2 \le
-\frac{1}{1 + \beta}\|x - y\|^2 + \frac{1}{\beta}\|x - \hat{x}\|^2$ for $\beta > 0$. -/
theorem neg_norm_sub_sq_le_young (x xHat y : E) {β : ℝ} (hβ : 0 < β) :
    -‖xHat - y‖ ^ 2 ≤ -(1 / (1 + β)) * ‖x - y‖ ^ 2 + (1 / β) * ‖x - xHat‖ ^ 2 := by
  have h := neg_norm_sq_le_young (xHat - y) (x - xHat) hβ
  have hadd : (xHat - y) + (x - xHat) = x - y := by abel
  rwa [hadd] at h

/-- Scalar inequality $2 a b \le a^2 + b^2$ for all $a, b \in \mathbb{R}$. -/
theorem two_mul_le_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  linarith [sq_nonneg (a - b)]

/-- Real Cauchy--Schwarz inequality $\langle a, b \rangle \le \|a\| \|b\|$. -/
theorem inner_le_norm_mul (a b : E) : ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ :=
  real_inner_le_norm a b

/-- Nonexpansiveness $\|P_U(x) - P_U(y)\| \le \|x - y\|$ of the Hilbert projection onto a nonempty
complete convex set $U$. -/
theorem norm_hilbertProjection_sub_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (x y : E) :
    ‖hilbertProjection U hne hcomp hconv x - hilbertProjection U hne hcomp hconv y‖ ≤
      ‖x - y‖ := by
  simpa [dist_eq_norm] using
    (lipschitzWith_one_hilbertProjection U hne hcomp hconv).dist_le_mul x y

/-- Variational characterization $\langle x - P_U(x), u - P_U(x) \rangle \le 0$ of the Hilbert
projection for $u \in U$. -/
theorem inner_sub_hilbertProjection_le_zero {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {u : E} (hu : u ∈ U) (x : E) :
    ⟪x - hilbertProjection U hne hcomp hconv x,
      u - hilbertProjection U hne hcomp hconv x⟫ ≤ 0 :=
  inner_hilbertProjection_le_zero hne hcomp hconv x hu

/-- Three-point squared-norm contraction $\|u - P_U(x)\|^2 \le \|u - x\|^2 - \|x - P_U(x)\|^2$ for
$u \in U$. -/
theorem norm_sub_hilbertProjection_sq_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {u : E} (hu : u ∈ U) (x : E) :
    ‖u - hilbertProjection U hne hcomp hconv x‖ ^ 2 ≤
      ‖u - x‖ ^ 2 - ‖x - hilbertProjection U hne hcomp hconv x‖ ^ 2 := by
  let p := hilbertProjection U hne hcomp hconv x
  have hin : ⟪u - p, x - p⟫ ≤ 0 := by
    rw [real_inner_comm]; exact inner_sub_hilbertProjection_le_zero hne hcomp hconv hu x
  have hux : u - x = (u - p) - (x - p) := by abel
  have hsq : ‖u - x‖ ^ 2 = ‖u - p‖ ^ 2 - 2 * ⟪u - p, x - p⟫ + ‖x - p‖ ^ 2 := by
    rw [hux, norm_sub_sq_real]
  linarith

/-- On the whole space `Set.univ`, the Hilbert projection with any proof witnesses is the
identity. -/
theorem hilbertProjection_univ (hne : (Set.univ : Set E).Nonempty)
    (hcomp : IsComplete (Set.univ : Set E)) (hconv : Convex ℝ (Set.univ : Set E)) (x : E) :
    hilbertProjection Set.univ hne hcomp hconv x = x :=
  hilbertProjection_eq_self hne hcomp hconv (Set.mem_univ x)

/-- On a complete inner product space, the Hilbert projection onto `Set.univ` equals the
identity. -/
theorem hilbertProjection_univ_eq [CompleteSpace E] (x : E) :
    hilbertProjection Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ x = x :=
  hilbertProjection_univ _ _ _ x

/-- Unconstrained variational inequality solutions on `Set.univ` coincide with roots $F(x^*) = 0$
of the operator. -/
theorem isVariationalInequalitySol_univ_iff {F : E → E} {xStar : E} :
    IsVariationalInequalitySol Set.univ F xStar ↔ F xStar = 0 := by
  rw [isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨-, h⟩
    have htest := h (xStar - F xStar) (Set.mem_univ _)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at htest
    have h0 : ‖F xStar‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  · intro hF0
    refine ⟨Set.mem_univ _, fun y _ ↦ ?_⟩
    rw [hF0, inner_zero_left]

/-- Pointwise upper bound $\mu \le L_0 + L_1 \|F(x)\|$ for a $\mu$-strongly monotone $1$-symmetric
$(L_0, L_1)$-Lipschitz operator on a nontrivial convex set $U$. -/
theorem mu_le_of_stronglyMonotone_one {U : Set E} {L₀ L₁ μ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hnt : U.Nontrivial) (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) {x : E} (hx : x ∈ U) :
    μ ≤ L₀ + L₁ * ‖F x‖ :=
  hF.le_of_isStronglyMonotoneOperatorOn_one hU hnt hsm hx

/-- Pointwise upper bound $\mu \le K_0(\alpha, L_0) + K_1(\alpha, L_1) \|F(x)\|^\alpha$ for a
$\mu$-strongly monotone $\alpha$-symmetric $(L_0, L_1)$-Lipschitz operator with
$\alpha \in (0, 1)$ on a nontrivial convex set $U$. -/
theorem mu_le_of_stronglyMonotone_lt_one {U : Set E} {α L₀ L₁ μ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hnt : U.Nontrivial) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hα : α < 1)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) {x : E} (hx : x ∈ U) :
    μ ≤ l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F x‖ ^ α :=
  hF.le_of_isStronglyMonotoneOperatorOn_lt_one hU hnt hα hsm hx

end TechnicalLemmas

/-! ### Merit Functions, Restricted Sets, and Ergodic Averages -/

section RestrictedSets

variable {E : Type*} [NormedAddCommGroup E]

/-- Restricted ball $B = \{y \in U : \|y - x^*\|^2 \le (1 + (1 - C_\nu^2)^{-1/2})^2
\|x_0 - x^*\|^2\}$ used in monotone Extragradient convergence. -/
def egRestrictedSet (U : Set E) (xStar x0 : E) (Cnu : ℝ) : Set E :=
  {y ∈ U | ‖y - xStar‖ ^ 2 ≤ (1 + 1 / Real.sqrt (1 - Cnu ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2}

theorem egRestrictedSet_def (U : Set E) (xStar x0 : E) (Cnu : ℝ) :
    egRestrictedSet U xStar x0 Cnu =
      {y ∈ U | ‖y - xStar‖ ^ 2 ≤ (1 + 1 / Real.sqrt (1 - Cnu ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2} := by
  rfl

@[simp]
theorem mem_egRestrictedSet_iff {U : Set E} {xStar x0 : E} {Cnu : ℝ} {y : E} :
    y ∈ egRestrictedSet U xStar x0 Cnu ↔
      y ∈ U ∧ ‖y - xStar‖ ^ 2 ≤ (1 + 1 / Real.sqrt (1 - Cnu ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2 := by
  rfl

/-- Restricted ball $B = \{y \in U : \|y - x^*\|^2 \le 2 \|x_0 - x^*\|^2\}$ used in monotone Past
Extragradient convergence. -/
def pegRestrictedSet (U : Set E) (xStar x0 : E) : Set E :=
  {y ∈ U | ‖y - xStar‖ ^ 2 ≤ 2 * ‖x0 - xStar‖ ^ 2}

theorem pegRestrictedSet_def (U : Set E) (xStar x0 : E) :
    pegRestrictedSet U xStar x0 = {y ∈ U | ‖y - xStar‖ ^ 2 ≤ 2 * ‖x0 - xStar‖ ^ 2} := by rfl

@[simp]
theorem mem_pegRestrictedSet_iff {U : Set E} {xStar x0 y : E} :
    y ∈ pegRestrictedSet U xStar x0 ↔ y ∈ U ∧ ‖y - xStar‖ ^ 2 ≤ 2 * ‖x0 - xStar‖ ^ 2 := by rfl

end RestrictedSets

section NormedSpaceMerit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convexity of `egRestrictedSet U xStar x0 Cnu` whenever $U$ is convex. -/
theorem convex_egRestrictedSet {U : Set E} (hU : Convex ℝ U) (xStar x0 : E) (Cnu : ℝ) :
    Convex ℝ (egRestrictedSet U xStar x0 Cnu) := by
  let R := (1 + 1 / Real.sqrt (1 - Cnu ^ 2)) * ‖x0 - xStar‖
  have hR : 0 ≤ R := by positivity
  have heq : egRestrictedSet U xStar x0 Cnu = U ∩ Metric.closedBall xStar R := by
    ext y
    simp only [mem_egRestrictedSet_iff, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
    refine and_congr_right' ?_
    rw [show (1 + 1 / Real.sqrt (1 - Cnu ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2 = R ^ 2 by ring]
    exact ⟨fun h ↦ nonneg_le_nonneg_of_sq_le_sq hR (by simpa [sq] using h),
      fun h ↦ by nlinarith [norm_nonneg (y - xStar)]⟩
  rw [heq]
  exact hU.inter (convex_closedBall xStar R)

/-- Convexity of `pegRestrictedSet U xStar x0` whenever $U$ is convex. -/
theorem convex_pegRestrictedSet {U : Set E} (hU : Convex ℝ U) (xStar x0 : E) :
    Convex ℝ (pegRestrictedSet U xStar x0) := by
  let R := Real.sqrt 2 * ‖x0 - xStar‖
  have hR : 0 ≤ R := by positivity
  have hRsq : R ^ 2 = 2 * ‖x0 - xStar‖ ^ 2 := by
    dsimp only [R]; rw [mul_pow, Real.sq_sqrt zero_le_two]
  have heq : pegRestrictedSet U xStar x0 = U ∩ Metric.closedBall xStar R := by
    ext y
    simp only [mem_pegRestrictedSet_iff, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
      ← hRsq]
    exact and_congr_right' ⟨fun h ↦ nonneg_le_nonneg_of_sq_le_sq hR (by simpa [sq] using h),
      fun h ↦ by nlinarith [norm_nonneg (y - xStar)]⟩
  rw [heq]
  exact hU.inter (convex_closedBall xStar R)

/-- Stepsize-weighted ergodic average $\bar{z}_K = (\sum_{k=0}^{K-1} \gamma_k)^{-1}
\sum_{k=0}^{K-1} \gamma_k z_k$. -/
noncomputable def ergodicAvg (γ : ℕ → ℝ) (z : ℕ → E) (K : ℕ) : E :=
  (∑ k ∈ Finset.range K, γ k)⁻¹ • ∑ k ∈ Finset.range K, γ k • z k

theorem ergodicAvg_def (γ : ℕ → ℝ) (z : ℕ → E) (K : ℕ) :
    ergodicAvg γ z K = (∑ k ∈ Finset.range K, γ k)⁻¹ • ∑ k ∈ Finset.range K, γ k • z k := by rfl

/-- A convex set $B$ contains the stepsize-weighted ergodic average whenever the weights are
nonnegative with strictly positive sum and every iterate lies in $B$. -/
theorem ergodicAvg_mem_of_convex {B : Set E} (hB : Convex ℝ B) {γ : ℕ → ℝ} {z : ℕ → E} {K : ℕ}
    (hγ_nn : ∀ k < K, 0 ≤ γ k) (hsum_pos : 0 < ∑ k ∈ Finset.range K, γ k)
    (hz : ∀ k < K, z k ∈ B) :
    ergodicAvg γ z K ∈ B := by
  rw [ergodicAvg_def, Finset.smul_sum]
  have hw_nn : ∀ k ∈ Finset.range K, 0 ≤ (∑ j ∈ Finset.range K, γ j)⁻¹ * γ k := fun k hk ↦
    mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hγ_nn k (Finset.mem_range.mp hk))
  have hw_sum : ∑ k ∈ Finset.range K, (∑ j ∈ Finset.range K, γ j)⁻¹ * γ k = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']
  simpa [mul_smul] using hB.sum_mem hw_nn hw_sum (fun k hk ↦ hz k (Finset.mem_range.mp hk))

end NormedSpaceMerit

section InnerMerit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dual (Minty) restricted gap function $\mathrm{Gap}_{F, B}(x) = \sup_{y \in B} \langle F(y),
x - y \rangle$. -/
noncomputable def restrictedGap (F : E → E) (B : Set E) (x : E) : ℝ :=
  sSup ((fun y ↦ ⟪F y, x - y⟫) '' B)

theorem restrictedGap_def (F : E → E) (B : Set E) (x : E) :
    restrictedGap F B x = sSup ((fun y ↦ ⟪F y, x - y⟫) '' B) := by rfl

/-- Primal (Stampacchia) gap function $\mathrm{Gap}_P(x) = \sup_{y \in U} \langle F(x),
x - y \rangle$. -/
noncomputable def primalGap (F : E → E) (U : Set E) (x : E) : ℝ :=
  sSup ((fun y ↦ ⟪F x, x - y⟫) '' U)

theorem primalGap_def (F : E → E) (U : Set E) (x : E) :
    primalGap F U x = sSup ((fun y ↦ ⟪F x, x - y⟫) '' U) := by rfl

/-- Whenever $x \in B$ and the gap values over $B$ are bounded above, $\mathrm{Gap}_{F, B}(x) \ge
0$. -/
theorem restrictedGap_nonneg_of_mem {F : E → E} {B : Set E} {x : E} (hx : x ∈ B)
    (hbdd : BddAbove ((fun y ↦ ⟪F y, x - y⟫) '' B)) :
    0 ≤ restrictedGap F B x := by
  rw [restrictedGap_def]
  exact le_csSup_of_le hbdd ⟨x, hx, rfl⟩ (by simp)

/-- On any subset $B \subseteq U$ bounded around $x^* \in U$, the inner products
$\langle F(y), x - y \rangle$ are bounded above for any $\alpha$-symmetric $(L_0, L_1)$-Lipschitz
operator $F$. -/
theorem bddAbove_restrictedGap_of_bounded {U B : Set E} {α L₀ L₁ R : ℝ} {F : E → E} {xStar : E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hBU : B ⊆ U) (hxStar : xStar ∈ U)
    (hR : 0 ≤ R) (hbddB : ∀ y ∈ B, ‖y - xStar‖ ≤ R) (x : E) :
    BddAbove ((fun y ↦ ⟪F y, x - y⟫) '' B) := by
  have hF1 := hF.to_one hU
  have hL₁ := hF.L1_nonneg
  have hL₀ := hF.L0_nonneg
  let MF := ‖F xStar‖ + (L₀ + L₁ + L₁ * ‖F xStar‖) * Real.exp (L₁ * R) * R
  refine ⟨MF * (‖x - xStar‖ + R), ?_⟩
  rintro _ ⟨y, hyB, rfl⟩
  have hyU : y ∈ U := hBU hyB
  have hyR : ‖y - xStar‖ ≤ R := hbddB y hyB
  have hFy : ‖F y‖ ≤ MF := by
    have h1 := hF1.norm_le_exp hU hyU hxStar
    have hexp : Real.exp (L₁ * ‖y - xStar‖) ≤ Real.exp (L₁ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyR hL₁)
    have hmul : (L₀ + L₁ + L₁ * ‖F xStar‖) * Real.exp (L₁ * ‖y - xStar‖) * ‖y - xStar‖ ≤
        (L₀ + L₁ + L₁ * ‖F xStar‖) * Real.exp (L₁ * R) * R :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hyR (norm_nonneg _)
        (by positivity)
    exact h1.trans (by dsimp only [MF]; linarith)
  have hxy : ‖x - y‖ ≤ ‖x - xStar‖ + R := by
    calc
      ‖x - y‖ = ‖(x - xStar) + (xStar - y)‖ := by abel_nf
      _ ≤ ‖x - xStar‖ + ‖xStar - y‖ := norm_add_le _ _
      _ = ‖x - xStar‖ + ‖y - xStar‖ := by rw [norm_sub_rev xStar y]
      _ ≤ ‖x - xStar‖ + R := by linarith
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul hFy hxy (norm_nonneg _) (by dsimp only [MF]; positivity))

/-- Boundedness above of the gap image over `egRestrictedSet U xStar x0 Cnu`. -/
theorem bddAbove_egRestrictedSet {U : Set E} {α L₀ L₁ : ℝ} {F : E → E} {xStar x0 : E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hxStar : xStar ∈ U)
    (Cnu : ℝ) (x : E) :
    BddAbove ((fun y ↦ ⟪F y, x - y⟫) '' egRestrictedSet U xStar x0 Cnu) := by
  let R := (1 + 1 / Real.sqrt (1 - Cnu ^ 2)) * ‖x0 - xStar‖
  have hR : 0 ≤ R := by positivity
  refine bddAbove_restrictedGap_of_bounded hU hF
    (fun _ hy ↦ (mem_egRestrictedSet_iff.mp hy).1) hxStar hR (fun y hy ↦ ?_) x
  have hy2 := (mem_egRestrictedSet_iff.mp hy).2
  have hsq : ‖y - xStar‖ ^ 2 ≤ R ^ 2 := by simpa [R, mul_pow] using hy2
  exact nonneg_le_nonneg_of_sq_le_sq hR (by simpa [sq] using hsq)

/-- Boundedness above of the gap image over `pegRestrictedSet U xStar x0`. -/
theorem bddAbove_pegRestrictedSet {U : Set E} {α L₀ L₁ : ℝ} {F : E → E} {xStar x0 : E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hxStar : xStar ∈ U) (x : E) :
    BddAbove ((fun y ↦ ⟪F y, x - y⟫) '' pegRestrictedSet U xStar x0) := by
  let R := Real.sqrt 2 * ‖x0 - xStar‖
  have hR : 0 ≤ R := by positivity
  refine bddAbove_restrictedGap_of_bounded hU hF
    (fun _ hy ↦ (mem_pegRestrictedSet_iff.mp hy).1) hxStar hR (fun y hy ↦ ?_) x
  have hy2 := (mem_pegRestrictedSet_iff.mp hy).2
  have hsq : ‖y - xStar‖ ^ 2 ≤ R ^ 2 := by
    have : R ^ 2 = 2 * ‖x0 - xStar‖ ^ 2 := by dsimp [R]; rw [mul_pow, Real.sq_sqrt zero_le_two]
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq hR (by simpa [sq] using hsq)

/-- For any monotone operator $F$ on $U$, the restricted gap over a nonempty subset
$B \subseteq U$ is bounded above by the primal gap over $U$ at any $x \in U$. -/
theorem restrictedGap_le_primalGap {U B : Set E} {F : E → E}
    (hmono : IsMonotoneOperatorOn U F) (hBU : B ⊆ U) (hneB : B.Nonempty) {x : E} (hx : x ∈ U)
    (hbddU : BddAbove ((fun y ↦ ⟪F x, x - y⟫) '' U)) :
    restrictedGap F B x ≤ primalGap F U x := by
  rw [restrictedGap_def, primalGap_def]
  refine csSup_le (hneB.image _) ?_
  rintro _ ⟨y, hyB, rfl⟩
  have hyU : y ∈ U := hBU hyB
  have hm := isMonotoneOperatorOn_iff.mp hmono x hx y hyU
  rw [inner_sub_left] at hm
  exact (sub_nonneg.mp hm).trans (le_csSup hbddU ⟨y, hyU, rfl⟩)

private lemma sum_gamma_inner_eq (F : E → E) (γ : ℕ → ℝ) (z : ℕ → E) {K : ℕ}
    (hΓ : ∑ k ∈ Finset.range K, γ k ≠ 0) (y : E) :
    ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫ =
      (∑ k ∈ Finset.range K, γ k) * ⟪F y, ergodicAvg γ z K - y⟫ := by
  let Γ := ∑ k ∈ Finset.range K, γ k
  have h1 : ∀ k, γ k * ⟪F y, z k - y⟫ = ⟪F y, γ k • z k - γ k • y⟫ := fun k ↦ by
    rw [← real_inner_smul_right, smul_sub]
  simp_rw [h1, ← inner_sum, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have h2 : (∑ k ∈ Finset.range K, γ k • z k) - Γ • y = Γ • (ergodicAvg γ z K - y) := by
    rw [ergodicAvg_def, smul_sub, smul_inv_smul₀ hΓ]
  rw [h2, real_inner_smul_right]

/-- Gap inequality $K \underline{\gamma} \, \mathrm{Gap}_{F, B}(\bar{z}_K) \le \sup_{y \in B}
\sum_{k=0}^{K-1} \gamma_k \langle F(y), z_k - y \rangle$ when
$\gamma_k \ge \underline{\gamma} > 0$ and $\bar{z}_K \in B$. -/
theorem gap_lemma {F : E → E} {B : Set E} {γ : ℕ → ℝ} {z : ℕ → E} {ugamma : ℝ} {K : ℕ}
    (hK : 0 < K) (hug : 0 < ugamma) (hγ : ∀ k < K, ugamma ≤ γ k)
    (hzBar : ergodicAvg γ z K ∈ B)
    (hbdd : BddAbove ((fun y ↦ ⟪F y, ergodicAvg γ z K - y⟫) '' B)) :
    (K : ℝ) * ugamma * restrictedGap F B (ergodicAvg γ z K) ≤
      sSup ((fun y ↦ ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫) '' B) := by
  let Γ := ∑ k ∈ Finset.range K, γ k
  have hKug_le : (K : ℝ) * ugamma ≤ Γ := by
    calc
      (K : ℝ) * ugamma = ∑ _k ∈ Finset.range K, ugamma := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K, γ k :=
        Finset.sum_le_sum fun k hk ↦ hγ k (Finset.mem_range.mp hk)
  have hΓ_pos : 0 < Γ := lt_of_lt_of_le (by positivity) hKug_le
  have hgap_nn : 0 ≤ restrictedGap F B (ergodicAvg γ z K) :=
    restrictedGap_nonneg_of_mem hzBar hbdd
  rcases hbdd with ⟨C, hC⟩
  have hbddS : BddAbove ((fun y ↦ ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫) '' B) := by
    refine ⟨Γ * C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [sum_gamma_inner_eq F γ z hΓ_pos.ne' y]
    exact mul_le_mul_of_nonneg_left (hC ⟨y, hy, rfl⟩) hΓ_pos.le
  have hΓ_gap : Γ * restrictedGap F B (ergodicAvg γ z K) ≤
      sSup ((fun y ↦ ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫) '' B) := by
    rw [mul_comm, ← le_div_iff₀ hΓ_pos, restrictedGap_def]
    refine csSup_le ⟨_, ergodicAvg γ z K, hzBar, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [le_div_iff₀ hΓ_pos, mul_comm, ← sum_gamma_inner_eq F γ z hΓ_pos.ne' y]
    exact le_csSup hbddS ⟨y, hy, rfl⟩
  exact (mul_le_mul_of_nonneg_right hKug_le hgap_nn).trans hΓ_gap

/-- Direct upper bound $\mathrm{Gap}_{F, B}(\bar{z}_K) \le M / (K \underline{\gamma})$ from a
uniform upper bound $\sum_{k=0}^{K-1} \gamma_k \langle F(y), z_k - y \rangle \le M$ on $B$. -/
theorem restrictedGap_ergodicAvg_le {F : E → E} {B : Set E} {γ : ℕ → ℝ} {z : ℕ → E}
    {ugamma M : ℝ} {K : ℕ} (hK : 0 < K) (hug : 0 < ugamma) (hγ : ∀ k < K, ugamma ≤ γ k)
    (hzBar : ergodicAvg γ z K ∈ B)
    (hM : ∀ y ∈ B, ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫ ≤ M) :
    restrictedGap F B (ergodicAvg γ z K) ≤ M / ((K : ℝ) * ugamma) := by
  let Γ := ∑ k ∈ Finset.range K, γ k
  have hKug_pos : 0 < (K : ℝ) * ugamma := by positivity
  have hKug_le : (K : ℝ) * ugamma ≤ Γ := by
    calc
      (K : ℝ) * ugamma = ∑ _k ∈ Finset.range K, ugamma := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K, γ k :=
        Finset.sum_le_sum fun k hk ↦ hγ k (Finset.mem_range.mp hk)
  have hΓ_pos : 0 < Γ := lt_of_lt_of_le hKug_pos hKug_le
  have hbdd : BddAbove ((fun y ↦ ⟪F y, ergodicAvg γ z K - y⟫) '' B) := by
    refine ⟨M / Γ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [le_div_iff₀ hΓ_pos, mul_comm]
    exact (sum_gamma_inner_eq F γ z hΓ_pos.ne' y).symm.trans_le (hM y hy)
  have hgap := gap_lemma hK hug hγ hzBar hbdd
  have hsup_le : sSup ((fun y ↦ ∑ k ∈ Finset.range K, γ k * ⟪F y, z k - y⟫) '' B) ≤ M := by
    refine csSup_le ⟨_, ergodicAvg γ z K, hzBar, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; exact hM y hy
  rw [le_div_iff₀ hKug_pos, mul_comm]
  exact hgap.trans hsup_le

end InnerMerit

/-! ### Unified Step Pre-Descent and General Single-Step Descent -/

section PreDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unified single-step pre-descent inequality for extragradient-type updates with arbitrary
extrapolation direction $F(\tilde{x})$. -/
theorem unified_predescent {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (F : E → E) (x xTilde : E) {y : E} (hy : y ∈ U) {γ : ℝ} (hγ : 0 ≤ γ) :
    let xHat := hilbertProjection U hne hcomp hconv (x - γ • F xTilde)
    let xNext := hilbertProjection U hne hcomp hconv (x - γ • F xHat)
    ‖xNext - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖xNext - xHat‖ ^ 2 - ‖xHat - x‖ ^ 2 +
      2 * γ * ‖F xHat - F xTilde‖ * ‖xNext - xHat‖ - 2 * γ * ⟪F xHat, xHat - y⟫ := by
  intro xHat xNext
  have hxNext_mem : xNext ∈ U := hilbertProjection_mem U hne hcomp hconv (x - γ • F xHat)
  have hproj1 : ‖xNext - y‖ ^ 2 ≤
      ‖y - (x - γ • F xHat)‖ ^ 2 - ‖(x - γ • F xHat) - xNext‖ ^ 2 := by
    rw [norm_sub_rev xNext y]
    exact norm_sub_hilbertProjection_sq_le hne hcomp hconv hy (x - γ • F xHat)
  have hexp1 : ‖y - (x - γ • F xHat)‖ ^ 2 - ‖(x - γ • F xHat) - xNext‖ ^ 2 =
      ‖x - y‖ ^ 2 - ‖xNext - x‖ ^ 2 - 2 * γ * ⟪F xHat, xNext - y⟫ := by
    have ha : y - (x - γ • F xHat) = (y - x) + γ • F xHat := by abel
    have hb : (x - γ • F xHat) - xNext = (x - xNext) - γ • F xHat := by abel
    rw [ha, hb, norm_add_sq_real (y - x), norm_sub_sq_real (x - xNext),
      norm_sub_rev y x, norm_sub_rev x xNext]
    have hin : ⟪y - x, γ • F xHat⟫ + ⟪x - xNext, γ • F xHat⟫ = -γ * ⟪F xHat, xNext - y⟫ := by
      rw [← inner_add_left, show (y - x) + (x - xNext) = -(xNext - y) by abel, inner_neg_left,
        real_inner_smul_right, real_inner_comm]
      ring
    linarith
  have hexp2 : ‖xNext - x‖ ^ 2 =
      ‖xNext - xHat‖ ^ 2 + 2 * ⟪xNext - xHat, xHat - x⟫ + ‖xHat - x‖ ^ 2 := by
    rw [show xNext - x = (xNext - xHat) + (xHat - x) by abel, norm_add_sq_real]
  have hproj2 : ⟪(x - γ • F xTilde) - xHat, xNext - xHat⟫ ≤ 0 :=
    inner_sub_hilbertProjection_le_zero hne hcomp hconv hxNext_mem (x - γ • F xTilde)
  have hin_split : -2 * ⟪xNext - xHat, xHat - x⟫ - 2 * γ * ⟪F xHat, xNext - y⟫ =
      2 * ⟪(x - γ • F xTilde) - xHat, xNext - xHat⟫ +
        2 * γ * ⟪F xTilde - F xHat, xNext - xHat⟫ - 2 * γ * ⟪F xHat, xHat - y⟫ := by
    have h1 : ⟪xNext - xHat, xHat - x⟫ =
        -⟪(x - γ • F xTilde) - xHat, xNext - xHat⟫ - γ * ⟪F xTilde, xNext - xHat⟫ := by
      rw [show xHat - x = -((x - γ • F xTilde) - xHat) - γ • F xTilde by abel,
        inner_sub_right, inner_neg_right, real_inner_smul_right,
        real_inner_comm (xNext - xHat) ((x - γ • F xTilde) - xHat),
        real_inner_comm (xNext - xHat) (F xTilde)]
    have h2 : ⟪F xHat, xNext - y⟫ = ⟪F xHat, xNext - xHat⟫ + ⟪F xHat, xHat - y⟫ := by
      rw [show xNext - y = (xNext - xHat) + (xHat - y) by abel, inner_add_right]
    have h3 : ⟪F xTilde - F xHat, xNext - xHat⟫ =
        ⟪F xTilde, xNext - xHat⟫ - ⟪F xHat, xNext - xHat⟫ := inner_sub_left _ _ _
    rw [h1, h2, h3]; ring
  have hcs : 2 * γ * ⟪F xTilde - F xHat, xNext - xHat⟫ ≤
      2 * γ * ‖F xHat - F xTilde‖ * ‖xNext - xHat‖ := by
    have h := real_inner_le_norm (F xTilde - F xHat) (xNext - xHat)
    rw [norm_sub_rev (F xTilde) (F xHat)] at h
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * γ by positivity)
  linarith

/-- General single-step Extragradient descent inequality for $\mu$-strongly monotone operators
under a step-Lipschitz condition $\gamma \|F(\hat{x}) - F(x)\| \le C \|x - \hat{x}\|$. -/
theorem eg_step_predescent_strong {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {F : E → E} {μ : ℝ} (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 ≤ μ) {x y : E} (hy : y ∈ U) {γ C β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hlip : γ * ‖F (hilbertProjection U hne hcomp hconv (x - γ • F x)) - F x‖ ≤
      C * ‖x - hilbertProjection U hne hcomp hconv (x - γ • F x)‖) :
    let xHat := hilbertProjection U hne hcomp hconv (x - γ • F x)
    let xNext := hilbertProjection U hne hcomp hconv (x - γ • F xHat)
    ‖xNext - y‖ ^ 2 ≤ (1 - 2 * γ * μ / (1 + β)) * ‖x - y‖ ^ 2 -
      (1 - C ^ 2 - 2 * γ * μ / β) * ‖x - xHat‖ ^ 2 - 2 * γ * ⟪F y, xHat - y⟫ := by
  intro xHat xNext
  have hxHat_mem : xHat ∈ U := hilbertProjection_mem U hne hcomp hconv (x - γ • F x)
  have huni : ‖xNext - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖xNext - xHat‖ ^ 2 - ‖xHat - x‖ ^ 2 +
      2 * γ * ‖F xHat - F x‖ * ‖xNext - xHat‖ - 2 * γ * ⟪F xHat, xHat - y⟫ :=
    unified_predescent hne hcomp hconv F x x hy hγ
  have hprod : 2 * γ * ‖F xHat - F x‖ * ‖xNext - xHat‖ ≤
      C ^ 2 * ‖x - xHat‖ ^ 2 + ‖xNext - xHat‖ ^ 2 := by
    have hy1 := two_mul_le_add_sq (γ * ‖F xHat - F x‖) ‖xNext - xHat‖
    have hsq : (γ * ‖F xHat - F x‖) ^ 2 ≤ C ^ 2 * ‖x - xHat‖ ^ 2 := by
      have h : (γ * ‖F xHat - F x‖) * (γ * ‖F xHat - F x‖) ≤
          (C * ‖x - xHat‖) * (C * ‖x - xHat‖) := mul_self_le_mul_self (by positivity) hlip
      linarith [show (γ * ‖F xHat - F x‖) * (γ * ‖F xHat - F x‖) =
          (γ * ‖F xHat - F x‖) ^ 2 by ring,
        show (C * ‖x - xHat‖) * (C * ‖x - xHat‖) = C ^ 2 * ‖x - xHat‖ ^ 2 by ring]
    linarith [show 2 * (γ * ‖F xHat - F x‖) * ‖xNext - xHat‖ =
      2 * γ * ‖F xHat - F x‖ * ‖xNext - xHat‖ by ring]
  have hsm_step : μ * ‖xHat - y‖ ^ 2 ≤ ⟪F xHat - F y, xHat - y⟫ :=
    isStronglyMonotoneOperatorOn_iff.mp hsm xHat hxHat_mem y hy
  have hin_le : -2 * γ * ⟪F xHat, xHat - y⟫ ≤
      -2 * γ * μ * ‖xHat - y‖ ^ 2 - 2 * γ * ⟪F y, xHat - y⟫ := by
    have hin_eq : ⟪F xHat, xHat - y⟫ = ⟪F xHat - F y, xHat - y⟫ + ⟪F y, xHat - y⟫ := by
      rw [inner_sub_left, sub_add_cancel]
    rw [hin_eq]
    have hmul := mul_le_mul_of_nonneg_left hsm_step (show 0 ≤ 2 * γ by positivity)
    linarith [show 2 * γ * (μ * ‖xHat - y‖ ^ 2) = 2 * γ * μ * ‖xHat - y‖ ^ 2 by ring,
      show -2 * γ * (⟪F xHat - F y, xHat - y⟫ + ⟪F y, xHat - y⟫) =
        -2 * γ * ⟪F xHat - F y, xHat - y⟫ - 2 * γ * ⟪F y, xHat - y⟫ by ring]
  have hyoung2 : -2 * γ * μ * ‖xHat - y‖ ^ 2 ≤
      -(2 * γ * μ / (1 + β)) * ‖x - y‖ ^ 2 + (2 * γ * μ / β) * ‖x - xHat‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (neg_norm_sub_sq_le_young x xHat y hβ)
      (show 0 ≤ 2 * γ * μ by positivity)
    linarith [show 2 * γ * μ * (-(1 / (1 + β)) * ‖x - y‖ ^ 2 + 1 / β * ‖x - xHat‖ ^ 2) =
      -(2 * γ * μ / (1 + β)) * ‖x - y‖ ^ 2 + (2 * γ * μ / β) * ‖x - xHat‖ ^ 2 by ring]
  have hnorm_symm : ‖xHat - x‖ ^ 2 = ‖x - xHat‖ ^ 2 := by rw [norm_sub_rev xHat x]
  have hring : ‖x - y‖ ^ 2 - (2 * γ * μ / (1 + β)) * ‖x - y‖ ^ 2 -
      ‖x - xHat‖ ^ 2 + C ^ 2 * ‖x - xHat‖ ^ 2 + (2 * γ * μ / β) * ‖x - xHat‖ ^ 2 =
      (1 - 2 * γ * μ / (1 + β)) * ‖x - y‖ ^ 2 -
        (1 - C ^ 2 - 2 * γ * μ / β) * ‖x - xHat‖ ^ 2 := by ring
  linarith

/-- General single-step Extragradient descent inequality for monotone operators under a
step-Lipschitz condition $\gamma \|F(\hat{x}) - F(x)\| \le C \|x - \hat{x}\|$. -/
theorem eg_step_predescent_monotone {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {F : E → E} (hmono : IsMonotoneOperatorOn U F)
    {x y : E} (hy : y ∈ U) {γ C : ℝ} (hγ : 0 ≤ γ)
    (hlip : γ * ‖F (hilbertProjection U hne hcomp hconv (x - γ • F x)) - F x‖ ≤
      C * ‖x - hilbertProjection U hne hcomp hconv (x - γ • F x)‖) :
    let xHat := hilbertProjection U hne hcomp hconv (x - γ • F x)
    let xNext := hilbertProjection U hne hcomp hconv (x - γ • F xHat)
    ‖xNext - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - (1 - C ^ 2) * ‖x - xHat‖ ^ 2 - 2 * γ * ⟪F y, xHat - y⟫ := by
  have hsm : IsStronglyMonotoneOperatorOn U 0 F := by
    rw [isStronglyMonotoneOperatorOn_iff]
    intro a ha b hb; simpa using isMonotoneOperatorOn_iff.mp hmono a ha b hb
  simpa using eg_step_predescent_strong hne hcomp hconv hsm le_rfl hy hγ zero_lt_one hlip

/-- General single-step Past Extragradient Lyapunov descent inequality for $\mu$-strongly monotone
operators under $\gamma \|F(\hat{x}) - F(\hat{x}_{\mathrm{prev}})\| \le
C \|\hat{x} - \hat{x}_{\mathrm{prev}}\|$. -/
theorem peg_step_predescent_strong {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {F : E → E} {μ : ℝ} (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 ≤ μ) {x xHatPrev y : E} (hy : y ∈ U) {γ C β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hlip : γ * ‖F (hilbertProjection U hne hcomp hconv (x - γ • F xHatPrev)) - F xHatPrev‖ ≤
      C * ‖hilbertProjection U hne hcomp hconv (x - γ • F xHatPrev) - xHatPrev‖) :
    let xHat := hilbertProjection U hne hcomp hconv (x - γ • F xHatPrev)
    let xNext := hilbertProjection U hne hcomp hconv (x - γ • F xHat)
    ‖xNext - y‖ ^ 2 + ‖xNext - xHat‖ ^ 2 ≤
      (1 - 2 * γ * μ / (1 + β)) * (‖x - y‖ ^ 2 + ‖x - xHatPrev‖ ^ 2) -
        (1 - 4 * C ^ 2 - 2 * γ * μ / β) * ‖x - xHat‖ ^ 2 +
        (4 * C ^ 2 - 1 + 2 * γ * μ / (1 + β)) * ‖x - xHatPrev‖ ^ 2 -
        2 * γ * ⟪F y, xHat - y⟫ := by
  intro xHat xNext
  have hxHat_mem : xHat ∈ U := hilbertProjection_mem U hne hcomp hconv (x - γ • F xHatPrev)
  have huni : ‖xNext - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖xNext - xHat‖ ^ 2 - ‖xHat - x‖ ^ 2 +
      2 * γ * ‖F xHat - F xHatPrev‖ * ‖xNext - xHat‖ - 2 * γ * ⟪F xHat, xHat - y⟫ :=
    unified_predescent hne hcomp hconv F x xHatPrev hy hγ
  have hproj_diff : ‖xNext - xHat‖ ≤ γ * ‖F xHat - F xHatPrev‖ := by
    have h := norm_hilbertProjection_sub_le hne hcomp hconv (x - γ • F xHat) (x - γ • F xHatPrev)
    have hsub : (x - γ • F xHat) - (x - γ • F xHatPrev) = -(γ • (F xHat - F xHatPrev)) := by
      rw [smul_sub]; abel
    rwa [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ] at h
  have hprod : 2 * γ * ‖F xHat - F xHatPrev‖ * ‖xNext - xHat‖ ≤
      2 * C ^ 2 * ‖xHat - xHatPrev‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hproj_diff
      (show 0 ≤ 2 * γ * ‖F xHat - F xHatPrev‖ by positivity)
    have h2 : (γ * ‖F xHat - F xHatPrev‖) ^ 2 ≤ C ^ 2 * ‖xHat - xHatPrev‖ ^ 2 := by
      have h : (γ * ‖F xHat - F xHatPrev‖) * (γ * ‖F xHat - F xHatPrev‖) ≤
          (C * ‖xHat - xHatPrev‖) * (C * ‖xHat - xHatPrev‖) :=
        mul_self_le_mul_self (by positivity) hlip
      linarith [show (γ * ‖F xHat - F xHatPrev‖) * (γ * ‖F xHat - F xHatPrev‖) =
          (γ * ‖F xHat - F xHatPrev‖) ^ 2 by ring,
        show (C * ‖xHat - xHatPrev‖) * (C * ‖xHat - xHatPrev‖) =
          C ^ 2 * ‖xHat - xHatPrev‖ ^ 2 by ring]
    linarith [show 2 * γ * ‖F xHat - F xHatPrev‖ * (γ * ‖F xHat - F xHatPrev‖) =
      2 * (γ * ‖F xHat - F xHatPrev‖) ^ 2 by ring]
  have hsplit_prev : 2 * C ^ 2 * ‖xHat - xHatPrev‖ ^ 2 ≤
      4 * C ^ 2 * ‖x - xHat‖ ^ 2 + 4 * C ^ 2 * ‖x - xHatPrev‖ ^ 2 := by
    have h := norm_add_sq_le_two_mul (xHat - x) (x - xHatPrev)
    rw [show (xHat - x) + (x - xHatPrev) = xHat - xHatPrev by abel, norm_sub_rev xHat x] at h
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * C ^ 2 by positivity)
    linarith [show 2 * C ^ 2 * (2 * ‖x - xHat‖ ^ 2 + 2 * ‖x - xHatPrev‖ ^ 2) =
      4 * C ^ 2 * ‖x - xHat‖ ^ 2 + 4 * C ^ 2 * ‖x - xHatPrev‖ ^ 2 by ring]
  have hsm_step : μ * ‖xHat - y‖ ^ 2 ≤ ⟪F xHat - F y, xHat - y⟫ :=
    isStronglyMonotoneOperatorOn_iff.mp hsm xHat hxHat_mem y hy
  have hin_le : -2 * γ * ⟪F xHat, xHat - y⟫ ≤
      -2 * γ * μ * ‖xHat - y‖ ^ 2 - 2 * γ * ⟪F y, xHat - y⟫ := by
    have hin_eq : ⟪F xHat, xHat - y⟫ = ⟪F xHat - F y, xHat - y⟫ + ⟪F y, xHat - y⟫ := by
      rw [inner_sub_left, sub_add_cancel]
    rw [hin_eq]
    have hmul := mul_le_mul_of_nonneg_left hsm_step (show 0 ≤ 2 * γ by positivity)
    linarith [show 2 * γ * (μ * ‖xHat - y‖ ^ 2) = 2 * γ * μ * ‖xHat - y‖ ^ 2 by ring,
      show -2 * γ * (⟪F xHat - F y, xHat - y⟫ + ⟪F y, xHat - y⟫) =
        -2 * γ * ⟪F xHat - F y, xHat - y⟫ - 2 * γ * ⟪F y, xHat - y⟫ by ring]
  have hyoung : -2 * γ * μ * ‖xHat - y‖ ^ 2 ≤
      -(2 * γ * μ / (1 + β)) * ‖x - y‖ ^ 2 + (2 * γ * μ / β) * ‖x - xHat‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (neg_norm_sub_sq_le_young x xHat y hβ)
      (show 0 ≤ 2 * γ * μ by positivity)
    linarith [show 2 * γ * μ * (-(1 / (1 + β)) * ‖x - y‖ ^ 2 + 1 / β * ‖x - xHat‖ ^ 2) =
      -(2 * γ * μ / (1 + β)) * ‖x - y‖ ^ 2 + (2 * γ * μ / β) * ‖x - xHat‖ ^ 2 by ring]
  have hnorm_symm : ‖xHat - x‖ ^ 2 = ‖x - xHat‖ ^ 2 := by rw [norm_sub_rev xHat x]
  have hring : ‖x - y‖ ^ 2 - (2 * γ * μ / (1 + β)) * ‖x - y‖ ^ 2 -
      ‖x - xHat‖ ^ 2 + 4 * C ^ 2 * ‖x - xHat‖ ^ 2 + (2 * γ * μ / β) * ‖x - xHat‖ ^ 2 +
      4 * C ^ 2 * ‖x - xHatPrev‖ ^ 2 =
      (1 - 2 * γ * μ / (1 + β)) * (‖x - y‖ ^ 2 + ‖x - xHatPrev‖ ^ 2) -
        (1 - 4 * C ^ 2 - 2 * γ * μ / β) * ‖x - xHat‖ ^ 2 +
        (4 * C ^ 2 - 1 + 2 * γ * μ / (1 + β)) * ‖x - xHatPrev‖ ^ 2 := by ring
  linarith

/-- General single-step Past Extragradient Lyapunov descent inequality for monotone operators
under $\gamma \|F(\hat{x}) - F(\hat{x}_{\mathrm{prev}})\| \le
C \|\hat{x} - \hat{x}_{\mathrm{prev}}\|$. -/
theorem peg_step_predescent_monotone {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {F : E → E} (hmono : IsMonotoneOperatorOn U F)
    {x xHatPrev y : E} (hy : y ∈ U) {γ C : ℝ} (hγ : 0 ≤ γ)
    (hlip : γ * ‖F (hilbertProjection U hne hcomp hconv (x - γ • F xHatPrev)) - F xHatPrev‖ ≤
      C * ‖hilbertProjection U hne hcomp hconv (x - γ • F xHatPrev) - xHatPrev‖) :
    let xHat := hilbertProjection U hne hcomp hconv (x - γ • F xHatPrev)
    let xNext := hilbertProjection U hne hcomp hconv (x - γ • F xHat)
    ‖xNext - y‖ ^ 2 + ‖xNext - xHat‖ ^ 2 ≤
      (‖x - y‖ ^ 2 + ‖x - xHatPrev‖ ^ 2) - (1 - 4 * C ^ 2) * ‖x - xHat‖ ^ 2 -
        (1 - 4 * C ^ 2) * ‖x - xHatPrev‖ ^ 2 - 2 * γ * ⟪F y, xHat - y⟫ := by
  intro xHat xNext
  have hsm : IsStronglyMonotoneOperatorOn U 0 F := by
    rw [isStronglyMonotoneOperatorOn_iff]
    intro a ha b hb; simpa using isMonotoneOperatorOn_iff.mp hmono a ha b hb
  have h : ‖xNext - y‖ ^ 2 + ‖xNext - xHat‖ ^ 2 ≤
      (1 - 2 * γ * 0 / (1 + 1)) * (‖x - y‖ ^ 2 + ‖x - xHatPrev‖ ^ 2) -
        (1 - 4 * C ^ 2 - 2 * γ * 0 / 1) * ‖x - xHat‖ ^ 2 +
        (4 * C ^ 2 - 1 + 2 * γ * 0 / (1 + 1)) * ‖x - xHatPrev‖ ^ 2 -
        2 * γ * ⟪F y, xHat - y⟫ :=
    peg_step_predescent_strong hne hcomp hconv hsm le_rfl hy hγ zero_lt_one hlip
  linarith [show (1 - 2 * γ * 0 / (1 + 1)) * (‖x - y‖ ^ 2 + ‖x - xHatPrev‖ ^ 2) -
      (1 - 4 * C ^ 2 - 2 * γ * 0 / 1) * ‖x - xHat‖ ^ 2 +
      (4 * C ^ 2 - 1 + 2 * γ * 0 / (1 + 1)) * ‖x - xHatPrev‖ ^ 2 =
      (‖x - y‖ ^ 2 + ‖x - xHatPrev‖ ^ 2) - (1 - 4 * C ^ 2) * ‖x - xHat‖ ^ 2 -
        (1 - 4 * C ^ 2) * ‖x - xHatPrev‖ ^ 2 by ring]

/-- Single-step $1$-symmetric $(L_0, L_1)$-Lipschitz bound for an Extragradient trial step with
any estimates $\lambda_0 \ge L_0$ and $\lambda_1 \ge L_1$. -/
theorem eg_one_step_lip_bound {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {L₀ L₁ lam0 lam1 ν : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x : E} (hx : x ∈ U)
    (hL₀ : L₀ ≤ lam0) (hL₁ : L₁ ≤ lam1) (hν : 0 ≤ ν) :
    let γ := ν / (lam0 + lam1 * ‖F x‖)
    let xHat := hilbertProjection U hne hcomp hconv (x - γ • F x)
    γ * ‖F xHat - F x‖ ≤ ν * Real.exp ν * ‖xHat - x‖ := by
  intro γ xHat
  have hlam0 : 0 ≤ lam0 := hF.L0_nonneg.trans hL₀
  have hlam1 : 0 ≤ lam1 := hF.L1_nonneg.trans hL₁
  have hL₁_nn := hF.L1_nonneg
  rcases eq_or_lt_of_le (show 0 ≤ lam0 + lam1 * ‖F x‖ by positivity) with h0 | hpos
  · have hγ0 : γ = 0 := by dsimp [γ]; rw [← h0, div_zero]
    rw [hγ0, zero_mul]; positivity
  · have hγ_nn : 0 ≤ γ := div_nonneg hν hpos.le
    have hxHat_mem : xHat ∈ U := hilbertProjection_mem U hne hcomp hconv (x - γ • F x)
    have hhalf : ‖xHat - x‖ ≤ γ * ‖F x‖ := by
      have hx_proj := hilbertProjection_eq_self hne hcomp hconv hx
      have h := norm_hilbertProjection_sub_le hne hcomp hconv (x - γ • F x) x
      rw [hx_proj, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ_nn] at h
      exact h
    have hexp_arg : L₁ * ‖xHat - x‖ ≤ ν := by
      have h1 : L₁ * ‖xHat - x‖ ≤ lam1 * (γ * ‖F x‖) :=
        (mul_le_mul_of_nonneg_left hhalf hL₁_nn).trans
          (mul_le_mul_of_nonneg_right hL₁ (by positivity))
      have h2 : lam1 * (γ * ‖F x‖) ≤ ν := by
        dsimp only [γ]
        rw [show lam1 * (ν / (lam0 + lam1 * ‖F x‖) * ‖F x‖) =
          ν * (lam1 * ‖F x‖) / (lam0 + lam1 * ‖F x‖) by ring, div_le_iff₀ hpos]
        nlinarith
      exact h1.trans h2
    have hcoef : γ * (L₀ + L₁ * ‖F x‖) ≤ ν := by
      dsimp only [γ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have : L₀ + L₁ * ‖F x‖ ≤ lam0 + lam1 * ‖F x‖ := by nlinarith [norm_nonneg (F x)]
      nlinarith
    have hlip := hF.norm_sub_le_exp hconv hxHat_mem hx
    calc
      γ * ‖F xHat - F x‖
        ≤ γ * ((L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * ‖xHat - x‖) * ‖xHat - x‖) :=
          mul_le_mul_of_nonneg_left hlip hγ_nn
      _ = (γ * (L₀ + L₁ * ‖F x‖)) * Real.exp (L₁ * ‖xHat - x‖) * ‖xHat - x‖ := by ring
      _ ≤ ν * Real.exp ν * ‖xHat - x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul hcoef (Real.exp_le_exp.mpr hexp_arg) (Real.exp_nonneg _) hν

/-- Single-step $1$-symmetric $(L_0, L_1)$-Lipschitz bound for a Past Extragradient trial step
with any estimates $\lambda_0 \ge L_0$ and $\lambda_1 \ge L_1$. -/
theorem peg_one_step_lip_bound {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {L₀ L₁ lam0 lam1 ν : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {xHatPrev : E} (hxHatPrev : xHatPrev ∈ U) (x : E)
    (hL₀ : L₀ ≤ lam0) (hL₁ : L₁ ≤ lam1) (hν : 0 ≤ ν) :
    let γ := ν / ((lam0 + lam1 * ‖F xHatPrev‖) * Real.exp (lam1 * ‖x - xHatPrev‖))
    let xHat := hilbertProjection U hne hcomp hconv (x - γ • F xHatPrev)
    γ * ‖F xHat - F xHatPrev‖ ≤ ν * Real.exp ν * ‖xHat - xHatPrev‖ := by
  intro γ xHat
  have hL₀_nn := hF.L0_nonneg
  have hL₁_nn := hF.L1_nonneg
  have hlam0 : 0 ≤ lam0 := hL₀_nn.trans hL₀
  have hlam1 : 0 ≤ lam1 := hL₁_nn.trans hL₁
  let d0 := lam0 + lam1 * ‖F xHatPrev‖
  rcases eq_or_lt_of_le (show 0 ≤ d0 by positivity) with hd0 | hd0_pos
  · have hγ0 : γ = 0 := by dsimp [γ, d0] at hd0 ⊢; rw [← hd0, zero_mul, div_zero]
    rw [hγ0, zero_mul]; positivity
  · have hdenom_pos : 0 < d0 * Real.exp (lam1 * ‖x - xHatPrev‖) :=
      mul_pos hd0_pos (Real.exp_pos _)
    have hγ_nn : 0 ≤ γ := div_nonneg hν hdenom_pos.le
    have hxHat_mem : xHat ∈ U := hilbertProjection_mem U hne hcomp hconv (x - γ • F xHatPrev)
    have hhalf : ‖xHat - xHatPrev‖ ≤ ‖x - xHatPrev‖ + γ * ‖F xHatPrev‖ := by
      have hp := hilbertProjection_eq_self hne hcomp hconv hxHatPrev
      have h1 := norm_hilbertProjection_sub_le hne hcomp hconv (x - γ • F xHatPrev) xHatPrev
      rw [hp, show x - γ • F xHatPrev - xHatPrev = (x - xHatPrev) - γ • F xHatPrev by abel] at h1
      exact h1.trans ((norm_sub_le _ _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg hγ_nn]))
    have hexp_arg : L₁ * ‖xHat - xHatPrev‖ ≤ lam1 * ‖x - xHatPrev‖ + ν := by
      have h1 : lam1 * (γ * ‖F xHatPrev‖) ≤ ν := by
        dsimp only [γ]
        rw [show lam1 * (ν / (d0 * Real.exp (lam1 * ‖x - xHatPrev‖)) * ‖F xHatPrev‖) =
          ν * (lam1 * ‖F xHatPrev‖) / (d0 * Real.exp (lam1 * ‖x - xHatPrev‖)) by ring,
          div_le_iff₀ hdenom_pos]
        have hexp1 : 1 ≤ Real.exp (lam1 * ‖x - xHatPrev‖) := Real.one_le_exp (by positivity)
        have hle_d0 : lam1 * ‖F xHatPrev‖ ≤ d0 := by dsimp [d0]; linarith
        calc
          ν * (lam1 * ‖F xHatPrev‖) ≤ ν * d0 := mul_le_mul_of_nonneg_left hle_d0 hν
          _ = ν * d0 * 1 := by ring
          _ ≤ ν * d0 * Real.exp (lam1 * ‖x - xHatPrev‖) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = ν * (d0 * Real.exp (lam1 * ‖x - xHatPrev‖)) := by ring
      calc
        L₁ * ‖xHat - xHatPrev‖ ≤ lam1 * ‖xHat - xHatPrev‖ :=
          mul_le_mul_of_nonneg_right hL₁ (norm_nonneg _)
        _ ≤ lam1 * (‖x - xHatPrev‖ + γ * ‖F xHatPrev‖) :=
          mul_le_mul_of_nonneg_left hhalf hlam1
        _ = lam1 * ‖x - xHatPrev‖ + lam1 * (γ * ‖F xHatPrev‖) := by ring
        _ ≤ lam1 * ‖x - xHatPrev‖ + ν := by linarith
    have hcoef : γ * (L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (lam1 * ‖x - xHatPrev‖) ≤ ν := by
      dsimp only [γ]
      have hle_d0 : L₀ + L₁ * ‖F xHatPrev‖ ≤ d0 := by
        dsimp [d0]; nlinarith [norm_nonneg (F xHatPrev)]
      calc
        ν / (d0 * Real.exp (lam1 * ‖x - xHatPrev‖)) * (L₀ + L₁ * ‖F xHatPrev‖) *
            Real.exp (lam1 * ‖x - xHatPrev‖)
          = ν * (L₀ + L₁ * ‖F xHatPrev‖) / d0 := by
            field_simp [hd0_pos.ne', (Real.exp_pos _).ne']
        _ ≤ ν := (div_le_iff₀ hd0_pos).mpr (by nlinarith)
    have hlip := hF.norm_sub_le_exp hconv hxHat_mem hxHatPrev
    calc
      γ * ‖F xHat - F xHatPrev‖
        ≤ γ * ((L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (L₁ * ‖xHat - xHatPrev‖) *
            ‖xHat - xHatPrev‖) := mul_le_mul_of_nonneg_left hlip hγ_nn
      _ ≤ γ * ((L₀ + L₁ * ‖F xHatPrev‖) *
            Real.exp (lam1 * ‖x - xHatPrev‖ + ν) * ‖xHat - xHatPrev‖) := by
          gcongr
      _ = (γ * (L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (lam1 * ‖x - xHatPrev‖)) *
            Real.exp ν * ‖xHat - xHatPrev‖ := by rw [Real.exp_add]; ring
      _ ≤ ν * Real.exp ν * ‖xHat - xHatPrev‖ := by gcongr

end PreDescent

/-! ### EG and PEG Stepsizes, Sequences, and Lower-Bound Constants -/

section ScalarConstants

/-- Effective step-contraction factor $C_\nu = \nu e^\nu$ when $\alpha = 1$ and $C_\nu = \nu$ when
$\alpha \neq 1$. -/
noncomputable def cNu (α ν : ℝ) : ℝ :=
  if α = 1 then ν * Real.exp ν else ν

theorem cNu_def (α ν : ℝ) : cNu α ν = if α = 1 then ν * Real.exp ν else ν := by rfl

theorem cNu_of_eq_one {α : ℝ} (hα : α = 1) (ν : ℝ) : cNu α ν = ν * Real.exp ν := by
  simp [cNu_def, hα]

theorem cNu_of_ne_one {α : ℝ} (hα : α ≠ 1) (ν : ℝ) : cNu α ν = ν := by
  simp [cNu_def, hα]

/-- Nonnegativity of $C_\nu$ when $\nu \ge 0$. -/
theorem cNu_nonneg {α ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ cNu α ν := by
  rw [cNu_def]; split_ifs <;> positivity

/-- Strict positivity of $C_\nu$ when $\nu > 0$. -/
theorem cNu_pos {α ν : ℝ} (hν : 0 < ν) : 0 < cNu α ν := by
  rw [cNu_def]; split_ifs <;> positivity

/-- Whenever $\nu > 0$ and $C_\nu < 1$, one has $\nu < 1$. -/
theorem nu_lt_one_of_cNu_lt_one {α ν : ℝ} (hν : 0 < ν) (hc : cNu α ν < 1) : ν < 1 := by
  rw [cNu_def] at hc
  split_ifs at hc with hα
  · have hexp : 1 ≤ Real.exp ν := Real.one_le_exp hν.le
    nlinarith
  · exact hc

/-- Auxiliary coefficient $A_\alpha = 2 K_1(\alpha, L_1) + 2^{1 - \alpha} K_2(\alpha, L_1)^{1 -
\alpha}$ in the sublinear Extragradient stepsize. -/
noncomputable def egAuxA (α L₁ : ℝ) : ℝ :=
  2 * l0l1K1 α L₁ + (2 : ℝ) ^ (1 - α) * (l0l1K2 α L₁) ^ (1 - α)

theorem egAuxA_def (α L₁ : ℝ) :
    egAuxA α L₁ = 2 * l0l1K1 α L₁ + (2 : ℝ) ^ (1 - α) * (l0l1K2 α L₁) ^ (1 - α) := by rfl

/-- Nonnegativity of `egAuxA α L₁` for $\alpha \le 1$ and $L_1 \ge 0$. -/
theorem egAuxA_nonneg {α L₁ : ℝ} (hα1 : α ≤ 1) (hL₁ : 0 ≤ L₁) : 0 ≤ egAuxA α L₁ := by
  rw [egAuxA_def]
  have := l0l1K1_nonneg α hL₁
  have := l0l1K2_nonneg hα1 hL₁
  positivity

/-- Auxiliary constant $q_\alpha = \frac{\nu^2}{(1 - \nu)(K_1 + K_2(\nu / K_1)^{p_\alpha})} +
\frac{\nu}{K_1}$ for Past Extragradient with $\alpha \in (0, 1)$. -/
noncomputable def pegQAlpha (α L₁ ν : ℝ) : ℝ :=
  ν ^ 2 / ((1 - ν) * (l0l1K1 α L₁ + l0l1K2 α L₁ * (ν / l0l1K1 α L₁) ^ l0l1Exp α)) +
    ν / l0l1K1 α L₁

theorem pegQAlpha_def (α L₁ ν : ℝ) :
    pegQAlpha α L₁ ν =
      ν ^ 2 / ((1 - ν) * (l0l1K1 α L₁ + l0l1K2 α L₁ * (ν / l0l1K1 α L₁) ^ l0l1Exp α)) +
        ν / l0l1K1 α L₁ := by rfl

end ScalarConstants

section NormStepsizes

variable {E : Type*} [NormedAddCommGroup E]

/-- Adaptive Extragradient stepsize rule for $\alpha$-symmetric $(L_0, L_1)$-Lipschitz
operators. -/
noncomputable def egStepsize (α L₀ L₁ ν : ℝ) (F : E → E) (x : E) : ℝ :=
  if α = 1 then ν / (L₀ + L₁ * ‖F x‖)
  else ν / (2 * l0l1K0 α L₀ + egAuxA α L₁ * ‖F x‖ ^ α)

theorem egStepsize_def (α L₀ L₁ ν : ℝ) (F : E → E) (x : E) :
    egStepsize α L₀ L₁ ν F x =
      if α = 1 then ν / (L₀ + L₁ * ‖F x‖)
      else ν / (2 * l0l1K0 α L₀ + egAuxA α L₁ * ‖F x‖ ^ α) := by rfl

theorem egStepsize_of_eq_one {α : ℝ} (hα : α = 1) (L₀ L₁ ν : ℝ) (F : E → E) (x : E) :
    egStepsize α L₀ L₁ ν F x = ν / (L₀ + L₁ * ‖F x‖) := by
  simp [egStepsize_def, hα]

theorem egStepsize_of_ne_one {α : ℝ} (hα : α ≠ 1) (L₀ L₁ ν : ℝ) (F : E → E) (x : E) :
    egStepsize α L₀ L₁ ν F x = ν / (2 * l0l1K0 α L₀ + egAuxA α L₁ * ‖F x‖ ^ α) := by
  simp [egStepsize_def, hα]

/-- Nonnegativity of `egStepsize` when $\alpha \le 1$ and $L_0, L_1, \nu \ge 0$. -/
theorem egStepsize_nonneg {α L₀ L₁ ν : ℝ} (hα1 : α ≤ 1) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hν : 0 ≤ ν) (F : E → E) (x : E) : 0 ≤ egStepsize α L₀ L₁ ν F x := by
  rw [egStepsize_def]
  split_ifs
  · positivity
  · have := l0l1K0_nonneg α hL₀
    have := egAuxA_nonneg hα1 hL₁
    positivity

/-- Auxiliary quantity $s_{k, \alpha} = \|x - \hat{x}_{\mathrm{prev}}\| + \frac{\nu}{K_1}
\|F(\hat{x}_{\mathrm{prev}})\|^{1 - \alpha}$ in the sublinear Past Extragradient stepsize. -/
noncomputable def pegAuxS (α L₁ ν : ℝ) (F : E → E) (x xHatPrev : E) : ℝ :=
  ‖x - xHatPrev‖ + (ν / l0l1K1 α L₁) * ‖F xHatPrev‖ ^ (1 - α)

theorem pegAuxS_def (α L₁ ν : ℝ) (F : E → E) (x xHatPrev : E) :
    pegAuxS α L₁ ν F x xHatPrev =
      ‖x - xHatPrev‖ + (ν / l0l1K1 α L₁) * ‖F xHatPrev‖ ^ (1 - α) := by rfl

/-- Adaptive Past Extragradient stepsize rule for $\alpha$-symmetric $(L_0, L_1)$-Lipschitz
operators. -/
noncomputable def pegStepsize (α L₀ L₁ ν : ℝ) (F : E → E) (x xHatPrev : E) : ℝ :=
  if α = 1 then
    ν / ((L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (L₁ * ‖x - xHatPrev‖))
  else
    ν / (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xHatPrev‖ ^ α +
      l0l1K2 α L₁ * (pegAuxS α L₁ ν F x xHatPrev) ^ l0l1Exp α)

theorem pegStepsize_def (α L₀ L₁ ν : ℝ) (F : E → E) (x xHatPrev : E) :
    pegStepsize α L₀ L₁ ν F x xHatPrev =
      if α = 1 then
        ν / ((L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (L₁ * ‖x - xHatPrev‖))
      else
        ν / (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xHatPrev‖ ^ α +
          l0l1K2 α L₁ * (pegAuxS α L₁ ν F x xHatPrev) ^ l0l1Exp α) := by rfl

theorem pegStepsize_of_eq_one {α : ℝ} (hα : α = 1) (L₀ L₁ ν : ℝ) (F : E → E) (x xHatPrev : E) :
    pegStepsize α L₀ L₁ ν F x xHatPrev =
      ν / ((L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (L₁ * ‖x - xHatPrev‖)) := by
  simp [pegStepsize_def, hα]

theorem pegStepsize_of_ne_one {α : ℝ} (hα : α ≠ 1) (L₀ L₁ ν : ℝ) (F : E → E) (x xHatPrev : E) :
    pegStepsize α L₀ L₁ ν F x xHatPrev =
      ν / (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xHatPrev‖ ^ α +
        l0l1K2 α L₁ * (pegAuxS α L₁ ν F x xHatPrev) ^ l0l1Exp α) := by
  simp [pegStepsize_def, hα]

/-- Nonnegativity of `pegStepsize` when $\alpha \le 1$ and $L_0, L_1, \nu \ge 0$. -/
theorem pegStepsize_nonneg {α L₀ L₁ ν : ℝ} (hα1 : α ≤ 1) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hν : 0 ≤ ν) (F : E → E) (x xHatPrev : E) : 0 ≤ pegStepsize α L₀ L₁ ν F x xHatPrev := by
  rw [pegStepsize_def]
  split_ifs
  · positivity
  · have := l0l1K0_nonneg α hL₀
    have hk1 := l0l1K1_nonneg α hL₁
    have := l0l1K2_nonneg hα1 hL₁
    have hs : 0 ≤ pegAuxS α L₁ ν F x xHatPrev := by rw [pegAuxS_def]; positivity
    positivity

/-- Operator-norm upper-bound constant $M_1 = \|F(x^*)\| + \|x_0 - x^*\|(L_0 + L_1\|F(x^*)\|)
\exp(L_1\|x_0 - x^*\|)$ for Extragradient at $\alpha = 1$. -/
noncomputable def egM1 (L₀ L₁ : ℝ) (F : E → E) (x0 xStar : E) : ℝ :=
  ‖F xStar‖ + ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * ‖x0 - xStar‖)

theorem egM1_def (L₀ L₁ : ℝ) (F : E → E) (x0 xStar : E) :
    egM1 L₀ L₁ F x0 xStar =
      ‖F xStar‖ + ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * ‖x0 - xStar‖) := by rfl

/-- Operator-norm upper-bound constant $M_\alpha = \|F(x^*)\| + \|x_0 - x^*\|
(K_0 + K_1\|F(x^*)\|^\alpha + K_2\|x_0 - x^*\|^{p_\alpha})$ for Extragradient with
$\alpha \in (0, 1)$. -/
noncomputable def egMAlpha (α L₀ L₁ : ℝ) (F : E → E) (x0 xStar : E) : ℝ :=
  ‖F xStar‖ + ‖x0 - xStar‖ *
    (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xStar‖ ^ α + l0l1K2 α L₁ * ‖x0 - xStar‖ ^ l0l1Exp α)

theorem egMAlpha_def (α L₀ L₁ : ℝ) (F : E → E) (x0 xStar : E) :
    egMAlpha α L₀ L₁ F x0 xStar =
      ‖F xStar‖ + ‖x0 - xStar‖ *
        (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xStar‖ ^ α +
          l0l1K2 α L₁ * ‖x0 - xStar‖ ^ l0l1Exp α) := by rfl

/-- Uniform Extragradient stepsize lower bound $\underline{\gamma}$ on bounded trajectories. -/
noncomputable def egLowerGamma (α L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) : ℝ :=
  if α = 1 then ν / (L₀ + L₁ * egM1 L₀ L₁ F x0 xStar)
  else ν / (2 * l0l1K0 α L₀ + egAuxA α L₁ * (egMAlpha α L₀ L₁ F x0 xStar) ^ α)

theorem egLowerGamma_def (α L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) :
    egLowerGamma α L₀ L₁ ν F x0 xStar =
      if α = 1 then ν / (L₀ + L₁ * egM1 L₀ L₁ F x0 xStar)
      else ν / (2 * l0l1K0 α L₀ + egAuxA α L₁ * (egMAlpha α L₀ L₁ F x0 xStar) ^ α) := by rfl

theorem egLowerGamma_of_eq_one {α : ℝ} (hα : α = 1) (L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) :
    egLowerGamma α L₀ L₁ ν F x0 xStar = ν / (L₀ + L₁ * egM1 L₀ L₁ F x0 xStar) := by
  simp [egLowerGamma_def, hα]

theorem egLowerGamma_of_ne_one {α : ℝ} (hα : α ≠ 1) (L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) :
    egLowerGamma α L₀ L₁ ν F x0 xStar =
      ν / (2 * l0l1K0 α L₀ + egAuxA α L₁ * (egMAlpha α L₀ L₁ F x0 xStar) ^ α) := by
  simp [egLowerGamma_def, hα]

/-- Operator-norm upper-bound constant $M_{1, \mathrm{PEG}} = \sqrt{2}\|x_0 - x^*\|(L_0 +
L_1\|F(x^*)\|)\exp(\sqrt{2} L_1 \|x_0 - x^*\|) + \|F(x^*)\|$ for Past Extragradient at
$\alpha = 1$. -/
noncomputable def pegM1 (L₀ L₁ : ℝ) (F : E → E) (x0 xStar : E) : ℝ :=
  Real.sqrt 2 * ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) *
    Real.exp (Real.sqrt 2 * L₁ * ‖x0 - xStar‖) + ‖F xStar‖

theorem pegM1_def (L₀ L₁ : ℝ) (F : E → E) (x0 xStar : E) :
    pegM1 L₀ L₁ F x0 xStar =
      Real.sqrt 2 * ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) *
        Real.exp (Real.sqrt 2 * L₁ * ‖x0 - xStar‖) + ‖F xStar‖ := by rfl

/-- Operator-norm upper-bound constant $M_{\alpha, \mathrm{PEG}}$ for Past Extragradient with
$\alpha \in (0, 1)$. -/
noncomputable def pegMAlpha (α L₀ L₁ : ℝ) (F : E → E) (x0 xStar : E) : ℝ :=
  Real.sqrt 2 * ‖x0 - xStar‖ *
    (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xStar‖ ^ α +
      l0l1K2 α L₁ * (Real.sqrt 2 * ‖x0 - xStar‖) ^ l0l1Exp α) + ‖F xStar‖

theorem pegMAlpha_def (α L₀ L₁ : ℝ) (F : E → E) (x0 xStar : E) :
    pegMAlpha α L₀ L₁ F x0 xStar =
      Real.sqrt 2 * ‖x0 - xStar‖ *
        (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xStar‖ ^ α +
          l0l1K2 α L₁ * (Real.sqrt 2 * ‖x0 - xStar‖) ^ l0l1Exp α) + ‖F xStar‖ := by rfl

/-- Denominator constant $\Delta$ in the uniform Past Extragradient stepsize lower bound. -/
noncomputable def pegDelta (α L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) : ℝ :=
  if α = 1 then
    (L₀ + L₁ * pegM1 L₀ L₁ F x0 xStar) * Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν))
  else
    l0l1K0 α L₀ + (l0l1K1 α L₁ + l0l1K2 α L₁ * (pegQAlpha α L₁ ν) ^ l0l1Exp α) *
      (pegMAlpha α L₀ L₁ F x0 xStar) ^ α

theorem pegDelta_def (α L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) :
    pegDelta α L₀ L₁ ν F x0 xStar =
      if α = 1 then
        (L₀ + L₁ * pegM1 L₀ L₁ F x0 xStar) * Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν))
      else
        l0l1K0 α L₀ + (l0l1K1 α L₁ + l0l1K2 α L₁ * (pegQAlpha α L₁ ν) ^ l0l1Exp α) *
          (pegMAlpha α L₀ L₁ F x0 xStar) ^ α := by rfl

theorem pegDelta_of_eq_one {α : ℝ} (hα : α = 1) (L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) :
    pegDelta α L₀ L₁ ν F x0 xStar =
      (L₀ + L₁ * pegM1 L₀ L₁ F x0 xStar) *
        Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) := by
  simp [pegDelta_def, hα]

theorem pegDelta_of_ne_one {α : ℝ} (hα : α ≠ 1) (L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) :
    pegDelta α L₀ L₁ ν F x0 xStar =
      l0l1K0 α L₀ + (l0l1K1 α L₁ + l0l1K2 α L₁ * (pegQAlpha α L₁ ν) ^ l0l1Exp α) *
        (pegMAlpha α L₀ L₁ F x0 xStar) ^ α := by
  simp [pegDelta_def, hα]

/-- Uniform Past Extragradient stepsize lower bound $\underline{\gamma} = \nu / \Delta$ on bounded
Lyapunov trajectories. -/
noncomputable def pegLowerGamma (α L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) : ℝ :=
  ν / pegDelta α L₀ L₁ ν F x0 xStar

theorem pegLowerGamma_def (α L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) :
    pegLowerGamma α L₀ L₁ ν F x0 xStar = ν / pegDelta α L₀ L₁ ν F x0 xStar := by rfl

theorem pegLowerGamma_of_eq_one {α : ℝ} (hα : α = 1) (L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) :
    pegLowerGamma α L₀ L₁ ν F x0 xStar =
      ν / ((L₀ + L₁ * pegM1 L₀ L₁ F x0 xStar) *
        Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν))) := by
  rw [pegLowerGamma_def, pegDelta_of_eq_one hα]

theorem pegLowerGamma_of_ne_one {α : ℝ} (hα : α ≠ 1) (L₀ L₁ ν : ℝ) (F : E → E) (x0 xStar : E) :
    pegLowerGamma α L₀ L₁ ν F x0 xStar =
      ν / (l0l1K0 α L₀ + (l0l1K1 α L₁ + l0l1K2 α L₁ * (pegQAlpha α L₁ ν) ^ l0l1Exp α) *
        (pegMAlpha α L₀ L₁ F x0 xStar) ^ α) := by
  rw [pegLowerGamma_def, pegDelta_of_ne_one hα]

end NormStepsizes

section InnerSequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extragradient primary iterate sequence $x_k$ with adaptive stepsizes `egStepsize`. -/
noncomputable def egSeq (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
    let xk := egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
    let γk := egStepsize α L₀ L₁ ν F xk
    let xHat := hilbertProjection U hne hcomp hconv (xk - γk • F xk)
    hilbertProjection U hne hcomp hconv (xk - γk • F xHat)

/-- Stepsize $\gamma_{k, \mathrm{EG}}$ at iteration $k$ of the Extragradient method. -/
noncomputable def egGamma (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) : ℝ :=
  egStepsize α L₀ L₁ ν F (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k)

theorem egGamma_def (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k =
      egStepsize α L₀ L₁ ν F (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k) := by rfl

/-- Extrapolated half-step $\hat{x}_k = P_U(x_k - \gamma_k F(x_k))$ at iteration $k$ of the
Extragradient method. -/
noncomputable def egExtrap (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) : E :=
  hilbertProjection U hne hcomp hconv
    (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
      egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k • F (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k))

theorem egExtrap_def (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k =
      hilbertProjection U hne hcomp hconv
        (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
            F (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k)) := by rfl

@[simp]
theorem egSeq_zero (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) :
    egSeq U hne hcomp hconv α L₀ L₁ ν F x0 0 = x0 := by rfl

theorem egSeq_succ (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    egSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) =
      hilbertProjection U hne hcomp hconv
        (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
            F (egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)) := by rfl

/-- Every Extragradient iterate belongs to $U$ when $x_0 \in U$. -/
theorem egSeq_mem {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    (α L₀ L₁ ν : ℝ) (F : E → E) {x0 : E} (hx0 : x0 ∈ U) (k : ℕ) :
    egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k ∈ U := by
  cases k with
  | zero => exact hx0
  | succ m => rw [egSeq_succ]; exact hilbertProjection_mem U hne hcomp hconv _

/-- Every extrapolated Extragradient half-step belongs to $U$. -/
theorem egExtrap_mem (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k ∈ U := by
  rw [egExtrap_def]; exact hilbertProjection_mem U hne hcomp hconv _

/-- Coupled Past Extragradient state $(x_k, \hat{x}_{k-1})$ initialized at $(x_0, x_0)$. -/
noncomputable def pegPair (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) : ℕ → E × E
  | 0 => (x0, x0)
  | k + 1 =>
    let p := pegPair U hne hcomp hconv α L₀ L₁ ν F x0 k
    let γk := pegStepsize α L₀ L₁ ν F p.1 p.2
    let xHat := hilbertProjection U hne hcomp hconv (p.1 - γk • F p.2)
    let xNext := hilbertProjection U hne hcomp hconv (p.1 - γk • F xHat)
    (xNext, xHat)

/-- Primary iterate $x_k$ of Past Extragradient at step $k$. -/
noncomputable def pegSeq (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) : E :=
  (pegPair U hne hcomp hconv α L₀ L₁ ν F x0 k).1

theorem pegSeq_def (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k =
      (pegPair U hne hcomp hconv α L₀ L₁ ν F x0 k).1 := by rfl

/-- Previous extrapolated iterate $\hat{x}_{k-1}$ stored at step $k$ of Past Extragradient
(with $\hat{x}_{-1} = x_0$). -/
noncomputable def pegPrevExtrap (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) : E :=
  (pegPair U hne hcomp hconv α L₀ L₁ ν F x0 k).2

theorem pegPrevExtrap_def (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k =
      (pegPair U hne hcomp hconv α L₀ L₁ ν F x0 k).2 := by rfl

/-- Stepsize $\gamma_{k, \mathrm{PEG}}$ at step $k$ of Past Extragradient. -/
noncomputable def pegGamma (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) : ℝ :=
  pegStepsize α L₀ L₁ ν F
    (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k)
    (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)

theorem pegGamma_def (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k =
      pegStepsize α L₀ L₁ ν F
        (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k)
        (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k) := by rfl

/-- Current extrapolated iterate $\hat{x}_k = P_U(x_k - \gamma_k F(\hat{x}_{k-1}))$ at step $k$ of
Past Extragradient. -/
noncomputable def pegExtrap (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) : E :=
  hilbertProjection U hne hcomp hconv
    (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
      pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
        F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k))

theorem pegExtrap_def (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k =
      hilbertProjection U hne hcomp hconv
        (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
            F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)) := by rfl

@[simp]
theorem pegSeq_zero (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) :
    pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 0 = x0 := by rfl

@[simp]
theorem pegPrevExtrap_zero (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) :
    pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 0 = x0 := by rfl

@[simp]
theorem pegPrevExtrap_succ (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) =
      pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k := by rfl

theorem pegSeq_succ (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) =
      hilbertProjection U hne hcomp hconv
        (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
            F (pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)) := by rfl

/-- Every primary Past Extragradient iterate belongs to $U$ when $x_0 \in U$. -/
theorem pegSeq_mem {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    (α L₀ L₁ ν : ℝ) (F : E → E) {x0 : E} (hx0 : x0 ∈ U) (k : ℕ) :
    pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k ∈ U := by
  cases k with
  | zero => exact hx0
  | succ m => rw [pegSeq_succ]; exact hilbertProjection_mem U hne hcomp hconv _

/-- Every extrapolated Past Extragradient iterate $\hat{x}_k$ belongs to $U$. -/
theorem pegExtrap_mem (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    (α L₀ L₁ ν : ℝ) (F : E → E) (x0 : E) (k : ℕ) :
    pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k ∈ U := by
  rw [pegExtrap_def]; exact hilbertProjection_mem U hne hcomp hconv _

/-- Every stored previous extrapolate $\hat{x}_{k-1}$ belongs to $U$ when $x_0 \in U$. -/
theorem pegPrevExtrap_mem {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) {x0 : E} (hx0 : x0 ∈ U) (k : ℕ) :
    pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k ∈ U := by
  cases k with
  | zero => exact hx0
  | succ m => rw [pegPrevExtrap_succ]; exact pegExtrap_mem U hne hcomp hconv α L₀ L₁ ν F x0 m

/-- Past Extragradient Lyapunov potential $R_k(y) = \|x_k - y\|^2 + \|x_k - \hat{x}_{k-1}\|^2$. -/
noncomputable def pegLyapunov (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 y : E) (k : ℕ) : ℝ :=
  ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - y‖ ^ 2 +
    ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
      pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2

theorem pegLyapunov_def (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 y : E) (k : ℕ) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 y k =
      ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - y‖ ^ 2 +
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 := by rfl

@[simp]
theorem pegLyapunov_zero (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 y : E) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 y 0 = ‖x0 - y‖ ^ 2 := by
  simp [pegLyapunov_def]

theorem pegLyapunov_succ (U : Set E) (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (α L₀ L₁ ν : ℝ) (F : E → E) (x0 y : E) (k : ℕ) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 y (k + 1) =
      ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) - y‖ ^ 2 +
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) -
          pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 := by
  simp [pegLyapunov_def]

end InnerSequences

end Papers.arxiv_2610_16886
