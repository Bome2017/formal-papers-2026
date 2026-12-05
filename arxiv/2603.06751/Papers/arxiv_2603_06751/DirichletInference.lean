module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruby E. Nixson, Helen M. Byrne, Joe M.
   Pitt-Francis, Philip K. Maini, "Parameter Identifiability Under Limited Experimental Data in
   Age-Structured Models of the Cell Cycle", arXiv:2603.06751 (v1),
   https://arxiv.org/abs/2603.06751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2603_06751.DelayedGamma
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Density

import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Dirichlet.StickBreaking.Finite

/-!
# Dirichlet Subcomposition, Bayesian Log-Likelihood, and Profile Likelihood Inference

Formalizes the statistical and inference components of `arXiv:2603.06751v1` (`article_text.tex`
Section 4.3 and `si.tex` Sections A.2–A.3): Dirichlet moments (`dirichlet_expectation_eq`,
`dirichlet_variance_eq`), `(G₁, Q)` subcomposition and conditional independence (`subcompG1Q`,
`hasLaw_subcompG1Q`, `indepFun_subcompG1Q_sg2`, `condDistrib_subcompG1Q_sg2`), inference
objectives (`sseObjective`, `dirichletErrorSD`, `dirichletSeedError`, `dirichletLogLikelihood`,
`profileLikelihood`, `ci95Set`), joint feasibility across Tables 1–4, and concrete errata
witnesses (`rkoTable1_div_sg2_ne_one`, `rkoFitAlphas_not_mem_si_prior_erratum`).

## Source correspondence

* `article_text.tex` (`arXiv:2603.06751v1`):
  Section 4 Tables 1–4; Section 4.3.1 eq. `\eqref{min_prob}`; Section 4.3.3 eq. `\eqref{CI_calc}`.
* `si.tex` (`arXiv:2603.06751v1`):
  Section A.1 eqs. `\eqref{eta_1_SI}`–`\eqref{eta_3_SI}` (eqs. (35)–(37)); Section A.2 eqs.
  `\eqref{def_dirich}` (49), (50), `\eqref{conditional}` (51), (52); Section A.3 eqs.
  `\eqref{log_pdf}` (53), `\eqref{PL}` (54).

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2603_06751

/-! ### Dirichlet coordinate moments -/

/-- Coordinate expectation of a Dirichlet distribution (`si.tex` eq. (49)):
`E[X i] = c i / c₀`. -/
theorem dirichlet_expectation_eq {M : ℕ} {c : Fin M → ℝ} (hc : ∀ i, 0 < c i)
    {c₀ : ℝ} (hc₀ : c₀ = ∑ j, c j) (i : Fin M) :
    ∫ x, x i ∂dirichletMeasure c = c i / c₀ := by
  rw [hc₀, integral_eval_dirichletMeasure hc i]

/-- Coordinate variance of a Dirichlet distribution (`si.tex` eq. (49)):
`Var(X i) = c i * (c₀ - c i) / (c₀ ^ 2 * (1 + c₀))`. -/
theorem dirichlet_variance_eq {M : ℕ} {c : Fin M → ℝ} (hc : ∀ i, 0 < c i)
    {c₀ : ℝ} (hc₀ : c₀ = ∑ j, c j) (i : Fin M) :
    Var[fun x ↦ x i; dirichletMeasure c] = c i * (c₀ - c i) / (c₀ ^ 2 * (1 + c₀)) := by
  have : Nonempty (Fin M) := ⟨i⟩
  rw [hc₀, variance_eval_dirichletMeasure hc i, add_comm 1 (∑ j, c j)]

/-- Coordinate variance under `c i = c₀ * p i` (`∑ i, p i = 1`, `si.tex` eqs. (49)–(50)):
`Var(X i) = p i * (1 - p i) / (1 + c₀)`. -/
theorem dirichlet_variance_smul_eq {M : ℕ} {p : Fin M → ℝ} (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) {c₀ : ℝ} (hc₀ : 0 < c₀) (i : Fin M) :
    Var[fun x ↦ x i; dirichletMeasure (fun j ↦ c₀ * p j)] = p i * (1 - p i) / (1 + c₀) := by
  have hc : ∀ j, 0 < c₀ * p j := fun j ↦ mul_pos hc₀ (hp j)
  have hc₀_sum : c₀ = ∑ j, c₀ * p j := by rw [← Finset.mul_sum, hsum, mul_one]
  rw [dirichlet_variance_eq hc hc₀_sum i]
  have h1 : 1 + c₀ ≠ 0 := by positivity
  field_simp [hc₀.ne', h1]

/-! ### `(G₁, Q)` subcomposition and conditional independence -/

/-- `(G₁, Q)` subcomposition of a 4-phase proportion vector `(G₁, S, G₂, Q)`. -/
def subcompG1Q (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  dirichletNormalize ![x 0, x 3]

/-- Definitional unfolding of `subcompG1Q`. -/
theorem subcompG1Q_def (x : EuclideanSpace ℝ (Fin 4)) :
    subcompG1Q x = dirichletNormalize ![x 0, x 3] := by
  unfold subcompG1Q; rfl

/-- First coordinate of `subcompG1Q` (`G₁ / (G₁ + Q)`). -/
@[simp]
theorem subcompG1Q_apply_zero (x : EuclideanSpace ℝ (Fin 4)) :
    subcompG1Q x 0 = x 0 / (x 0 + x 3) := by
  rw [subcompG1Q_def, dirichletNormalize_apply, Fin.sum_univ_two]; simp

/-- Second coordinate of `subcompG1Q` (`Q / (G₁ + Q)`). -/
@[simp]
theorem subcompG1Q_apply_one (x : EuclideanSpace ℝ (Fin 4)) :
    subcompG1Q x 1 = x 3 / (x 0 + x 3) := by
  rw [subcompG1Q_def, dirichletNormalize_apply, Fin.sum_univ_two]; simp

/-- Measurability of `subcompG1Q`. -/
@[fun_prop]
theorem measurable_subcompG1Q : Measurable subcompG1Q := by
  rw [show subcompG1Q = fun x : EuclideanSpace ℝ (Fin 4) ↦ dirichletNormalize ![x 0, x 3] from
    funext subcompG1Q_def]
  refine measurable_dirichletNormalize.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · change Measurable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0); fun_prop
  · change Measurable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3); fun_prop

private lemma sum_g1q_eq_one_sub {x : EuclideanSpace ℝ (Fin 4)} (hx : ∑ i, x i = 1) :
    x 0 + x 3 = 1 - x 1 - x 2 := by
  rw [Fin.sum_univ_four] at hx; linarith

/-- On the 3-simplex `∑ i, x i = 1`, `subcompG1Q x` divides `(x 0, x 3)` by `1 - x 1 - x 2`. -/
theorem subcompG1Q_eq_div_one_sub {x : EuclideanSpace ℝ (Fin 4)} (hx : ∑ i, x i = 1) :
    subcompG1Q x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0 / (1 - x 1 - x 2), x 3 / (1 - x 1 - x 2)] := by
  ext i; fin_cases i <;> simp [sum_g1q_eq_one_sub hx]

/-- Refutation of the `1 / (s + g₂)` normalizing factor printed in `si.tex` eq. (51) (line 121).
-/
theorem sum_div_sg2_ne_one_of_simplex {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ∑ i, x i = 1) (hsg : x 1 + x 2 ≠ 0) (hne : x 1 + x 2 ≠ 1 / 2) :
    (x 0 + x 3) / (x 1 + x 2) ≠ 1 := by
  rw [sum_g1q_eq_one_sub hx, ne_eq, div_eq_one_iff_eq hsg]
  intro heq; apply hne; linarith

private def permG1Q : Fin 4 ≃ Fin 4 where
  toFun := ![2, 0, 1, 3]
  invFun := ![1, 2, 0, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private noncomputable def stickPermG1Q (i : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  dirichletStickRatios (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ permG1Q x) i

private lemma stickPermG1Q_iIndepFun {c : Fin 4 → ℝ} (hc : ∀ i, 0 < c i) :
    iIndepFun stickPermG1Q (dirichletMeasure c) ∧
      HasLaw (stickPermG1Q 2) (betaMeasure (c 0) (c 3)) (dirichletMeasure c) := by
  have : IsProbabilityMeasure (dirichletMeasure c) := isProbabilityMeasure_dirichletMeasure hc
  let c' : Fin 4 → ℝ := c ∘ permG1Q.symm
  have hc' : ∀ i, 0 < c' i := fun i ↦ hc _
  have hbeta : ∀ i : Fin 3,
      IsProbabilityMeasure (betaMeasure (c' i.castSucc) (∑ j with i.castSucc < j, c' j)) :=
    fun i ↦ isProbabilityMeasureBeta (hc' _) (Finset.sum_pos (fun j _ ↦ hc' j) ⟨i.succ, by simp⟩)
  let Y := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ permG1Q
  have hY : HasLaw Y (dirichletMeasure c') (dirichletMeasure c) :=
    ⟨Y.continuous.measurable.aemeasurable, by apply map_reindex_dirichletMeasure⟩
  have h2 : HasLaw (stickPermG1Q 2)
      (betaMeasure (c' (2 : Fin 3).castSucc) (∑ j with (2 : Fin 3).castSucc < j, c' j))
      (dirichletMeasure c) :=
    (measurePreserving_eval _ 2).hasLaw.comp (hY.dirichletStickRatios hc')
  have hc2 : c' (2 : Fin 3).castSucc = c 0 := by simp [c', permG1Q]
  have hc3 : ∑ j with (2 : Fin 3).castSucc < j, c' j = c 3 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp [c', permG1Q, show ¬((2 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide]
  rw [hc2, hc3] at h2
  exact ⟨hY.iIndepFun_dirichletStickRatios hc', h2⟩

private lemma ae_stickPermG1Q {c : Fin 4 → ℝ} :
    ∀ᵐ x ∂dirichletMeasure c,
      dirichletStickBreaking (fun _ : Fin 1 ↦ stickPermG1Q 2 x) = subcompG1Q x ∧
      (stickPermG1Q 0 x, (1 - stickPermG1Q 0 x) * stickPermG1Q 1 x) = (x 1, x 2) := by
  filter_upwards [ae_pos_dirichletMeasure (a := c),
    ae_sum_eq_one_dirichletMeasure (a := c)] with x hxpos hxsum
  have hy0 : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ permG1Q x 0 = x 1 := by
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, permG1Q]
  have hy1 : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ permG1Q x 1 = x 2 := by
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, permG1Q]
  have hy2 : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ permG1Q x 2 = x 0 := by
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, permG1Q]
  have hy3 : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ permG1Q x 3 = x 3 := by
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, permG1Q]
  have hsum4 : x 0 + x 1 + x 2 + x 3 = 1 := by rw [Fin.sum_univ_four] at hxsum; exact hxsum
  have hr0 : stickPermG1Q 0 x = x 1 := by
    rw [stickPermG1Q, dirichletStickRatios_apply, Finset.sum_filter, Fin.sum_univ_four]
    simp only [Nat.reduceAdd, Fin.isValue, Fin.castSucc_zero, hy0, Std.le_refl, ↓reduceIte,
      zero_le, hy1, hy2, hy3]
    rw [show x 1 + x 2 + x 0 + x 3 = 1 by linarith, div_one]
  have h1s : 1 - x 1 = x 2 + x 0 + x 3 := by linarith
  have h1s_pos : 0 < x 2 + x 0 + x 3 := by linarith [hxpos 0, hxpos 2, hxpos 3]
  have hr1 : stickPermG1Q 1 x = x 2 / (x 2 + x 0 + x 3) := by
    rw [stickPermG1Q, dirichletStickRatios_apply, Finset.sum_filter, Fin.sum_univ_four]
    simp [hy1, hy2, hy3, show ¬((1 : Fin 4) ≤ 0) by decide, add_assoc]
  have h03_pos : 0 < x 0 + x 3 := add_pos (hxpos 0) (hxpos 3)
  have hr2 : stickPermG1Q 2 x = x 0 / (x 0 + x 3) := by
    rw [stickPermG1Q, dirichletStickRatios_apply, Finset.sum_filter, Fin.sum_univ_four]
    simp [hy2, hy3, show ¬((2 : Fin 4) ≤ 0) by decide, show ¬((2 : Fin 4) ≤ 1) by decide]
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    · change dirichletStickBreaking _ 0 = subcompG1Q x 0
      rw [dirichletStickBreaking_zero, hr2, subcompG1Q_apply_zero]
    · change dirichletStickBreaking _ (0 : Fin 1).succ = subcompG1Q x 1
      rw [dirichletStickBreaking_succ, dirichletStickBreaking_nil, mul_one, hr2,
        subcompG1Q_apply_one]
      field_simp [h03_pos.ne']; ring
  · ext <;> dsimp only
    · exact hr0
    · rw [hr0, hr1, h1s]; exact mul_div_cancel₀ _ h1s_pos.ne'

/-- Under `dirichletMeasure c`, `subcompG1Q` has law `dirichletMeasure ![c 0, c 3]` (`si.tex`
eq. (51)). -/
theorem hasLaw_subcompG1Q {c : Fin 4 → ℝ} (hc : ∀ i, 0 < c i) :
    HasLaw subcompG1Q (dirichletMeasure ![c 0, c 3]) (dirichletMeasure c) := by
  have : IsProbabilityMeasure (dirichletMeasure c) := isProbabilityMeasure_dirichletMeasure hc
  obtain ⟨hR_ind, h2_law⟩ := stickPermG1Q_iIndepFun hc
  have h1_ind : iIndepFun (fun (_ : Fin 1) ↦ stickPermG1Q 2) (dirichletMeasure c) :=
    hR_ind.precomp (g := fun _ : Fin 1 ↦ (2 : Fin 3)) fun a b _ ↦ Subsingleton.elim a b
  let a2 : Fin 2 → ℝ := ![c 0, c 3]
  have ha2 : ∀ i, 0 < a2 i := fun i ↦ by fin_cases i <;> exact hc _
  have hsb : HasLaw (fun x ↦ dirichletStickBreaking (fun _ : Fin 1 ↦ stickPermG1Q 2 x))
      (dirichletMeasure a2) (dirichletMeasure c) := by
    refine h1_ind.hasLaw_dirichletStickBreaking ha2 fun i ↦ ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have ha0 : a2 (0 : Fin 1).castSucc = c 0 := rfl
    have ha1 : ∑ j with (0 : Fin 1).castSucc < j, a2 j = c 3 := by
      rw [Finset.sum_filter, Fin.sum_univ_two]; simp [a2]
    rw [ha0, ha1]; exact h2_law
  exact hsb.congr (ae_stickPermG1Q.mono fun _ h ↦ h.1.symm)

/-- Under `dirichletMeasure c`, `subcompG1Q` is independent of `(x 1, x 2)` (`(S, G₂)`) (`si.tex`
eq. (51)). -/
theorem indepFun_subcompG1Q_sg2 {c : Fin 4 → ℝ} (hc : ∀ i, 0 < c i) :
    IndepFun subcompG1Q (fun x ↦ (x 1, x 2)) (dirichletMeasure c) := by
  have : IsProbabilityMeasure (dirichletMeasure c) := isProbabilityMeasure_dirichletMeasure hc
  have hR_ind := (stickPermG1Q_iIndepFun hc).1
  have hR_meas : ∀ i : Fin 3, Measurable (stickPermG1Q i) := fun i ↦
    (measurable_pi_apply i).comp
      ((measurable_dirichletStickRatios 3).comp
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ permG1Q).continuous.measurable)
  have hdisj : Disjoint ({2} : Set (Fin 3)) ({0, 1} : Set (Fin 3)) := by
    rw [Set.disjoint_left]; intro a _ _; fin_cases a <;> simp_all
  have hset := hR_ind.indepFun_set ({2} : Set (Fin 3)) ({0, 1} : Set (Fin 3)) hdisj hR_meas
  let φ₁ : (({2} : Set (Fin 3)) → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ dirichletStickBreaking (fun _ : Fin 1 ↦ u ⟨2, by simp⟩)
  let φ₂ : (({0, 1} : Set (Fin 3)) → ℝ) → ℝ × ℝ :=
    fun u ↦ (u ⟨0, by simp⟩, (1 - u ⟨0, by simp⟩) * u ⟨1, by simp⟩)
  have hφ₁ : Measurable φ₁ :=
    (measurable_dirichletStickBreaking 1).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hφ₂ : Measurable φ₂ :=
    (measurable_pi_apply _).prodMk
      ((measurable_const.sub (measurable_pi_apply _)).mul (measurable_pi_apply _))
  exact (hset.comp hφ₁ hφ₂).congr (ae_stickPermG1Q.mono fun _ h ↦ h.1)
    (ae_stickPermG1Q.mono fun _ h ↦ h.2)

/-- Regular conditional distribution form of `si.tex` eq. (51) (line 121): given `(x 1, x 2)`
(`(S, G₂)`), the conditional distribution of `subcompG1Q` is `dirichletMeasure ![c 0, c 3]`
a.e. -/
theorem condDistrib_subcompG1Q_sg2 {c : Fin 4 → ℝ} (hc : ∀ i, 0 < c i) :
    @condDistrib _ _ _ _ _ _ _ _ subcompG1Q (fun x ↦ (x 1, x 2)) (dirichletMeasure c)
        (have : IsProbabilityMeasure (dirichletMeasure c) :=
            isProbabilityMeasure_dirichletMeasure hc;
          inferInstance) =ᵐ[
      (dirichletMeasure c).map (fun x ↦ (x 1, x 2))]
      Kernel.const (ℝ × ℝ) (dirichletMeasure ![c 0, c 3]) := by
  have : IsProbabilityMeasure (dirichletMeasure c) := isProbabilityMeasure_dirichletMeasure hc
  let a2 : Fin 2 → ℝ := ![c 0, c 3]
  have ha2 : ∀ i, 0 < a2 i := fun i ↦ by fin_cases i <;> exact hc _
  have : IsProbabilityMeasure (dirichletMeasure a2) := isProbabilityMeasure_dirichletMeasure ha2
  have hX_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x 1, x 2)) := by fun_prop
  have hX_law : HasLaw (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x 1, x 2))
      ((dirichletMeasure c).map (fun x ↦ (x 1, x 2))) (dirichletMeasure c) :=
    ⟨hX_meas.aemeasurable, rfl⟩
  have hind : IndepFun (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x 1, x 2)) subcompG1Q
      (dirichletMeasure c) :=
    (indepFun_subcompG1Q_sg2 hc).symm
  have hprod : (dirichletMeasure c).map (fun x ↦ ((x 1, x 2), subcompG1Q x)) =
      ((dirichletMeasure c).map (fun x ↦ (x 1, x 2))).prod (dirichletMeasure a2) :=
    ((indepFun_iff_hasLaw_prodMk_prod hX_law (hasLaw_subcompG1Q hc)).1 hind).map_eq
  rw [← Measure.compProd_const] at hprod
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX_meas measurable_subcompG1Q hprod

/-! ### Least-squares, log-likelihood, profile likelihood, and `CL₉₅` -/

/-- Sum-of-squared-errors objective `n(x)` from `article_text.tex` eq. (27). -/
def sseObjective (g₁Bar sBar g₂Bar G₁val Sval G₂val : ℝ) : ℝ :=
  (G₁val - g₁Bar) ^ 2 + (Sval - sBar) ^ 2 + (G₂val - g₂Bar) ^ 2

/-- Definitional unfolding of `sseObjective`. -/
theorem sseObjective_def (g₁Bar sBar g₂Bar G₁val Sval G₂val : ℝ) :
    sseObjective g₁Bar sBar g₂Bar G₁val Sval G₂val =
      (G₁val - g₁Bar) ^ 2 + (Sval - sBar) ^ 2 + (G₂val - g₂Bar) ^ 2 := by
  unfold sseObjective; rfl

/-- Nonnegativity of `sseObjective`. -/
theorem sseObjective_nonneg (g₁Bar sBar g₂Bar G₁val Sval G₂val : ℝ) :
    0 ≤ sseObjective g₁Bar sBar g₂Bar G₁val Sval G₂val := by
  rw [sseObjective_def]; positivity

/-- Vanishing characterization of `sseObjective`. -/
theorem sseObjective_eq_zero_iff (g₁Bar sBar g₂Bar G₁val Sval G₂val : ℝ) :
    sseObjective g₁Bar sBar g₂Bar G₁val Sval G₂val = 0 ↔
      G₁val = g₁Bar ∧ Sval = sBar ∧ G₂val = g₂Bar := by
  rw [sseObjective_def]
  constructor
  · intro h
    have h1 : (G₁val - g₁Bar) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Sval - sBar), sq_nonneg (G₂val - g₂Bar)]
    have h2 : (Sval - sBar) ^ 2 = 0 := by
      nlinarith [sq_nonneg (G₁val - g₁Bar), sq_nonneg (G₂val - g₂Bar)]
    have h3 : (G₂val - g₂Bar) ^ 2 = 0 := by
      nlinarith [sq_nonneg (G₁val - g₁Bar), sq_nonneg (Sval - sBar)]
    exact ⟨sub_eq_zero.1 (sq_eq_zero_iff.1 h1), sub_eq_zero.1 (sq_eq_zero_iff.1 h2),
      sub_eq_zero.1 (sq_eq_zero_iff.1 h3)⟩
  · rintro ⟨rfl, rfl, rfl⟩; ring

/-- Any `sseObjective` value `≤ δ ^ 2` (`0 ≤ δ`) bounds all three coordinate discrepancies by
`δ` (`article_text.tex` Section 4.3.2). -/
theorem abs_sub_le_of_sseObjective_le {g₁Bar sBar g₂Bar G₁val Sval G₂val δ : ℝ} (hδ : 0 ≤ δ)
    (h : sseObjective g₁Bar sBar g₂Bar G₁val Sval G₂val ≤ δ ^ 2) :
    |G₁val - g₁Bar| ≤ δ ∧ |Sval - sBar| ≤ δ ∧ |G₂val - g₂Bar| ≤ δ := by
  rw [sseObjective_def] at h
  refine ⟨abs_le.2 (abs_le_of_sq_le_sq' ?_ hδ), abs_le.2 (abs_le_of_sq_le_sq' ?_ hδ),
    abs_le.2 (abs_le_of_sq_le_sq' ?_ hδ)⟩
  · nlinarith [sq_nonneg (Sval - sBar), sq_nonneg (G₂val - g₂Bar)]
  · nlinarith [sq_nonneg (G₁val - g₁Bar), sq_nonneg (G₂val - g₂Bar)]
  · nlinarith [sq_nonneg (G₁val - g₁Bar), sq_nonneg (Sval - sBar)]

/-- Least-squares objective `Error_{SD}^2(c₀)` (`si.tex` eq. (50)). -/
def dirichletErrorSD (sBar g₂Bar qBar σS σG₂ σQ c₀ : ℝ) : ℝ :=
  (σS - Real.sqrt (sBar * (1 - sBar) / (1 + c₀))) ^ 2 +
    (σG₂ - Real.sqrt (g₂Bar * (1 - g₂Bar) / (1 + c₀))) ^ 2 +
    (σQ - Real.sqrt (qBar * (1 - qBar) / (1 + c₀))) ^ 2

/-- Definitional unfolding of `dirichletErrorSD`. -/
theorem dirichletErrorSD_def (sBar g₂Bar qBar σS σG₂ σQ c₀ : ℝ) :
    dirichletErrorSD sBar g₂Bar qBar σS σG₂ σQ c₀ =
      (σS - Real.sqrt (sBar * (1 - sBar) / (1 + c₀))) ^ 2 +
        (σG₂ - Real.sqrt (g₂Bar * (1 - g₂Bar) / (1 + c₀))) ^ 2 +
        (σQ - Real.sqrt (qBar * (1 - qBar) / (1 + c₀))) ^ 2 := by
  unfold dirichletErrorSD; rfl

/-- Nonnegativity of `dirichletErrorSD`. -/
theorem dirichletErrorSD_nonneg (sBar g₂Bar qBar σS σG₂ σQ c₀ : ℝ) :
    0 ≤ dirichletErrorSD sBar g₂Bar qBar σS σG₂ σQ c₀ := by
  rw [dirichletErrorSD_def]; positivity

/-- Expresses `dirichletErrorSD` via exact Dirichlet coordinate standard deviations (`si.tex`
eq. (50)) when `c = fun i ↦ c₀ * p i` and `∑ i, p i = 1`. -/
theorem dirichletErrorSD_eq_stdDev {p : Fin 4 → ℝ} (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) {c₀ : ℝ} (hc₀ : 0 < c₀) (σS σG₂ σQ : ℝ) :
    dirichletErrorSD (p 1) (p 2) (p 3) σS σG₂ σQ c₀ =
      (σS - Real.sqrt Var[fun x ↦ x 1; dirichletMeasure (fun j ↦ c₀ * p j)]) ^ 2 +
        (σG₂ - Real.sqrt Var[fun x ↦ x 2; dirichletMeasure (fun j ↦ c₀ * p j)]) ^ 2 +
        (σQ - Real.sqrt Var[fun x ↦ x 3; dirichletMeasure (fun j ↦ c₀ * p j)]) ^ 2 := by
  rw [dirichletErrorSD_def, dirichlet_variance_smul_eq hp hsum hc₀ 1,
    dirichlet_variance_smul_eq hp hsum hc₀ 2, dirichlet_variance_smul_eq hp hsum hc₀ 3]

/-- Seed-selection error `Error_{mean}^2` (`si.tex` eq. (52)). -/
def dirichletSeedError (qBar σQ : ℝ) : ℝ :=
  (qBar - 61 / 1000) ^ 2 + (σQ - 18 / 1000) ^ 2

/-- Definitional unfolding of `dirichletSeedError`. -/
theorem dirichletSeedError_def (qBar σQ : ℝ) :
    dirichletSeedError qBar σQ = (qBar - 61 / 1000) ^ 2 + (σQ - 18 / 1000) ^ 2 := by
  unfold dirichletSeedError; rfl

/-- Nonnegativity of `dirichletSeedError`. -/
theorem dirichletSeedError_nonneg (qBar σQ : ℝ) :
    0 ≤ dirichletSeedError qBar σQ := by
  rw [dirichletSeedError_def]; positivity

/-- Dirichlet log-likelihood `ℓ(θ, c₀)` for `N` 4-phase observations (`si.tex` eq. (53)). -/
def dirichletLogLikelihood {N : ℕ} (F : Fin N → Fin 4 → ℝ) (c : Fin 4 → ℝ) : ℝ :=
  (N : ℝ) * Real.log (Real.Gamma (∑ j, c j)) -
    (N : ℝ) * ∑ j, Real.log (Real.Gamma (c j)) +
    ∑ i : Fin N, ∑ j : Fin 4, (c j - 1) * Real.log (F i j)

/-- Definitional unfolding of `dirichletLogLikelihood`. -/
theorem dirichletLogLikelihood_def {N : ℕ} (F : Fin N → Fin 4 → ℝ) (c : Fin 4 → ℝ) :
    dirichletLogLikelihood F c =
      (N : ℝ) * Real.log (Real.Gamma (∑ j, c j)) -
        (N : ℝ) * ∑ j, Real.log (Real.Gamma (c j)) +
        ∑ i : Fin N, ∑ j : Fin 4, (c j - 1) * Real.log (F i j) := by
  unfold dirichletLogLikelihood; rfl

/-- On positive simplex observations `F i`, `dirichletLogLikelihood F c` equals the sum of
logarithms of `TauCeti.Probability.dirichletChartPDFReal c 0`. -/
theorem dirichletLogLikelihood_eq_sum_log_dirichletChartPDFReal {N : ℕ}
    {F : Fin N → Fin 4 → ℝ} {c : Fin 4 → ℝ}
    (hF_pos : ∀ i j, 0 < F i j) (hF_sum : ∀ i, ∑ j, F i j = 1) (hc : ∀ j, 0 < c j) :
    dirichletLogLikelihood F c =
      ∑ i : Fin N,
        Real.log (dirichletChartPDFReal c 0 (fun j : {j : Fin 4 // j ≠ 0} ↦ F i j.1)) := by
  have hc_sum : 0 < ∑ j, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  have hGsum : 0 < Real.Gamma (∑ j, c j) := Real.Gamma_pos_of_pos hc_sum
  have hGj : ∀ j : Fin 4, 0 < Real.Gamma (c j) := fun j ↦ Real.Gamma_pos_of_pos (hc j)
  have hGprod : 0 < ∏ j : Fin 4, Real.Gamma (c j) := Finset.prod_pos fun j _ ↦ hGj j
  have hsingle : ∀ i : Fin N,
      Real.log (dirichletChartPDFReal c 0 (fun j : {j : Fin 4 // j ≠ 0} ↦ F i j.1)) =
        Real.log (Real.Gamma (∑ j, c j)) - ∑ j : Fin 4, Real.log (Real.Gamma (c j)) +
          ∑ j : Fin 4, (c j - 1) * Real.log (F i j) := by
    intro i
    have hsplit : ∑ j : Fin 4, F i j = F i 0 + ∑ j : {j : Fin 4 // j ≠ 0}, F i j.1 :=
      Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ F i j) 0
    have hsub1 : 1 - ∑ j : {j : Fin 4 // j ≠ 0}, F i j.1 = F i 0 := by linarith [hF_sum i]
    have hmem : (fun j : {j : Fin 4 // j ≠ 0} ↦ F i j.1) ∈ dirichletChartRegion (0 : Fin 4) := by
      rw [mem_dirichletChartRegion_iff]
      exact ⟨fun j ↦ hF_pos i j.1, by linarith [hF_pos i 0]⟩
    rw [dirichletChartPDFReal_of_mem c hmem, hsub1]
    have hp1 : 0 < ∏ j : {j : Fin 4 // j ≠ 0}, F i j.1 ^ (c j.1 - 1) :=
      Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hF_pos i j.1) _
    have hp2 : 0 < F i 0 ^ (c 0 - 1) := Real.rpow_pos_of_pos (hF_pos i 0) _
    rw [Real.log_mul (mul_pos (div_pos hGsum hGprod) hp1).ne' hp2.ne',
      Real.log_mul (div_pos hGsum hGprod).ne' hp1.ne', Real.log_div hGsum.ne' hGprod.ne',
      Real.log_prod fun j _ ↦ (hGj j).ne',
      Real.log_prod fun j _ ↦ (Real.rpow_pos_of_pos (hF_pos i j.1) _).ne',
      Real.log_rpow (hF_pos i 0)]
    have hlog_pow : ∑ j : {j : Fin 4 // j ≠ 0}, Real.log (F i j.1 ^ (c j.1 - 1)) =
        ∑ j : {j : Fin 4 // j ≠ 0}, (c j.1 - 1) * Real.log (F i j.1) :=
      Finset.sum_congr rfl fun j _ ↦ Real.log_rpow (hF_pos i j.1) (c j.1 - 1)
    have hsplit_log : ∑ j : Fin 4, (c j - 1) * Real.log (F i j) =
        (c 0 - 1) * Real.log (F i 0) +
          ∑ j : {j : Fin 4 // j ≠ 0}, (c j.1 - 1) * Real.log (F i j.1) :=
      Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ (c j - 1) * Real.log (F i j)) 0
    rw [hlog_pow]; linarith
  simp_rw [hsingle, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dirichletLogLikelihood_def]

/-- Profile likelihood `PL(αᵢ)` (`si.tex` eq. (54)). -/
def profileLikelihood (ℓ : (Fin 3 → ℝ) → ℝ → ℝ) (i : Fin 3) (c₀max : ℝ)
    (cv : Fin 3 → ℝ) (αᵢ : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ (θ : Fin 3 → ℝ) (c₀ : ℝ),
    θ i = αᵢ ∧ (∀ j, j ≠ i → 0 ≤ θ j ∧ θ j ≤ 1 / cv j ^ 2) ∧
    0 < c₀ ∧ c₀ ≤ c₀max ∧ ℓ θ c₀ = y}

/-- Definitional unfolding of `profileLikelihood`. -/
theorem profileLikelihood_def (ℓ : (Fin 3 → ℝ) → ℝ → ℝ) (i : Fin 3) (c₀max : ℝ)
    (cv : Fin 3 → ℝ) (αᵢ : ℝ) :
    profileLikelihood ℓ i c₀max cv αᵢ =
      sSup {y : ℝ | ∃ (θ : Fin 3 → ℝ) (c₀ : ℝ),
        θ i = αᵢ ∧ (∀ j, j ≠ i → 0 ≤ θ j ∧ θ j ≤ 1 / cv j ^ 2) ∧
        0 < c₀ ∧ c₀ ≤ c₀max ∧ ℓ θ c₀ = y} := by
  unfold profileLikelihood; rfl

/-- The 95% profile-likelihood confidence set `CL₉₅(αᵢ)` (`article_text.tex` eq. (34)). -/
def ci95Set (pl : ℝ → ℝ) (αHat χ2 : ℝ) : Set ℝ :=
  {α | |pl α - pl αHat| < χ2}

/-- Definitional unfolding of `ci95Set`. -/
theorem ci95Set_def (pl : ℝ → ℝ) (αHat χ2 : ℝ) :
    ci95Set pl αHat χ2 = {α | |pl α - pl αHat| < χ2} := by
  unfold ci95Set; rfl

/-- The MLE `αHat` belongs to `ci95Set pl αHat χ2` whenever `0 < χ2`. -/
theorem mem_ci95Set_self (pl : ℝ → ℝ) (αHat : ℝ) {χ2 : ℝ} (hχ : 0 < χ2) :
    αHat ∈ ci95Set pl αHat χ2 := by
  rw [ci95Set_def, mem_ofPred_eq, sub_self, abs_zero]; exact hχ

/-- Below the maximum `pl αHat`, membership in `ci95Set` reduces to `pl αHat - χ2 < pl α`. -/
theorem mem_ci95Set_iff_of_le {pl : ℝ → ℝ} {α αHat χ2 : ℝ} (hle : pl α ≤ pl αHat) :
    α ∈ ci95Set pl αHat χ2 ↔ pl αHat - χ2 < pl α := by
  rw [ci95Set_def, mem_ofPred_eq, abs_of_nonpos (sub_nonpos.2 hle)]
  constructor <;> intro h <;> linarith

/-- At a global feasible maximizer `(θHat, c₀Hat)` of `ℓ`, `profileLikelihood` at `θHat i` attains
`ℓ θHat c₀Hat = sSup {PL(α) | α ∈ [0, 1 / cv i ^ 2]}`. -/
theorem profileLikelihood_max_eq_sSup {ℓ : (Fin 3 → ℝ) → ℝ → ℝ} {i : Fin 3} {c₀max : ℝ}
    {cv : Fin 3 → ℝ} {θHat : Fin 3 → ℝ} {c₀Hat : ℝ}
    (hθ : ∀ j, 0 ≤ θHat j ∧ θHat j ≤ 1 / cv j ^ 2)
    (hc₀ : 0 < c₀Hat ∧ c₀Hat ≤ c₀max)
    (hmax : ∀ (θ : Fin 3 → ℝ) (c₀ : ℝ),
      (∀ j, 0 ≤ θ j ∧ θ j ≤ 1 / cv j ^ 2) → 0 < c₀ → c₀ ≤ c₀max → ℓ θ c₀ ≤ ℓ θHat c₀Hat) :
    profileLikelihood ℓ i c₀max cv (θHat i) = ℓ θHat c₀Hat ∧
      (∀ α ∈ Set.Icc 0 (1 / cv i ^ 2),
        profileLikelihood ℓ i c₀max cv α ≤ profileLikelihood ℓ i c₀max cv (θHat i)) ∧
      profileLikelihood ℓ i c₀max cv (θHat i) =
        sSup {y : ℝ | ∃ α ∈ Set.Icc 0 (1 / cv i ^ 2),
          profileLikelihood ℓ i c₀max cv α = y} := by
  have hbound : ∀ α ∈ Set.Icc 0 (1 / cv i ^ 2), ∀ y ∈ {y : ℝ | ∃ (θ : Fin 3 → ℝ) (c₀ : ℝ),
      θ i = α ∧ (∀ j, j ≠ i → 0 ≤ θ j ∧ θ j ≤ 1 / cv j ^ 2) ∧
      0 < c₀ ∧ c₀ ≤ c₀max ∧ ℓ θ c₀ = y}, y ≤ ℓ θHat c₀Hat := by
    rintro α hα y ⟨θ, c₀, hti, hθj, hc0p, hc0m, rfl⟩
    refine hmax θ c₀ (fun j ↦ ?_) hc0p hc0m
    by_cases hj : j = i
    · subst hj; rw [hti]; exact hα
    · exact hθj j hj
  have hpl_hat : profileLikelihood ℓ i c₀max cv (θHat i) = ℓ θHat c₀Hat := by
    rw [profileLikelihood_def]
    exact le_antisymm
      (csSup_le ⟨ℓ θHat c₀Hat, θHat, c₀Hat, rfl, fun j _ ↦ hθ j, hc₀.1, hc₀.2, rfl⟩
        (hbound (θHat i) (hθ i)))
      (le_csSup ⟨ℓ θHat c₀Hat, hbound (θHat i) (hθ i)⟩
        ⟨θHat, c₀Hat, rfl, fun j _ ↦ hθ j, hc₀.1, hc₀.2, rfl⟩)
  have hle : ∀ α ∈ Set.Icc 0 (1 / cv i ^ 2),
      profileLikelihood ℓ i c₀max cv α ≤ profileLikelihood ℓ i c₀max cv (θHat i) := by
    intro α hα
    rw [hpl_hat, profileLikelihood_def]
    let θ₀ : Fin 3 → ℝ := fun j ↦ if j = i then α else 0
    have hθ₀_ne : ∀ j, j ≠ i → 0 ≤ θ₀ j ∧ θ₀ j ≤ 1 / cv j ^ 2 := fun j hj ↦ by
      dsimp only [θ₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact ⟨le_rfl, div_nonneg zero_le_one (sq_nonneg _)⟩
    exact csSup_le
      ⟨ℓ θ₀ c₀Hat, θ₀, c₀Hat, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hθ₀_ne, hc₀.1, hc₀.2, rfl⟩
      (hbound α hα)
  refine ⟨hpl_hat, hle, le_antisymm ?_ ?_⟩
  · refine le_csSup ⟨profileLikelihood ℓ i c₀max cv (θHat i), ?_⟩ ⟨θHat i, hθ i, rfl⟩
    rintro y ⟨α, hα, rfl⟩; exact hle α hα
  · refine csSup_le ⟨profileLikelihood ℓ i c₀max cv (θHat i), θHat i, hθ i, rfl⟩ ?_
    rintro y ⟨α, hα, rfl⟩; exact hle α hα

/-! ### Joint RKO / U2OS parameter feasibility (Tables 1–4) -/

/-- Table 1 mean RKO BEG phase proportions `(ḡ₁, s̄, ḡ₂, q̄)`. -/
def rkoTable1Props : Fin 4 → ℝ := ![246 / 1000, 539 / 1000, 154 / 1000, 61 / 1000]

/-- Definitional unfolding of `rkoTable1Props`. -/
theorem rkoTable1Props_def :
    rkoTable1Props = ![246 / 1000, 539 / 1000, 154 / 1000, 61 / 1000] := by
  unfold rkoTable1Props; rfl

/-- Table 2 U2OS phase-length coefficients of variation `(CV₁, CV₂, CV₃)`. -/
def u2osCVs : Fin 3 → ℝ := ![42 / 100, 13 / 100, 33 / 100]

/-- Definitional unfolding of `u2osCVs`. -/
theorem u2osCVs_def : u2osCVs = ![42 / 100, 13 / 100, 33 / 100] := by
  unfold u2osCVs; rfl

/-- Table 3 U2OS minimum phase durations `(T₁, T₂, T₃)` in hours. -/
def u2osMinLengths : Fin 3 → ℝ := ![18 / 10, 77 / 10, 17 / 10]

/-- Definitional unfolding of `u2osMinLengths`. -/
theorem u2osMinLengths_def : u2osMinLengths = ![18 / 10, 77 / 10, 17 / 10] := by
  unfold u2osMinLengths; rfl

/-- Table 4 fitted delayed-gamma shape parameters `(α₁, α₂, α₃)`. -/
def rkoFitAlphas : Fin 3 → ℝ := ![192 / 100, 808 / 100, 363 / 100]

/-- Definitional unfolding of `rkoFitAlphas`. -/
theorem rkoFitAlphas_def : rkoFitAlphas = ![192 / 100, 808 / 100, 363 / 100] := by
  unfold rkoFitAlphas; rfl

/-- Identifiable BEG parameter groupings `(η₁, η₂, η₃)` (`si.tex` eqs. (35)–(37)). -/
def rkoEta : Fin 3 → ℝ :=
  ![1 - (61 / 1000 + 246 / 1000) / 2, (1 + 154 / 1000) / (2 - 61 / 1000 - 246 / 1000),
    1 / (1 + 154 / 1000)]

/-- Definitional unfolding of `rkoEta`. -/
theorem rkoEta_def :
    rkoEta = ![1 - (61 / 1000 + 246 / 1000) / 2,
      (1 + 154 / 1000) / (2 - 61 / 1000 - 246 / 1000), 1 / (1 + 154 / 1000)] := by
  unfold rkoEta; rfl

/-- Fitted RKO 4-phase Dirichlet concentration vector `c₀ * rkoTable1Props` (`c₀ = 141.3`). -/
def rkoConcentration : Fin 4 → ℝ := fun i ↦ (1413 / 10) * rkoTable1Props i

/-- Definitional unfolding of `rkoConcentration`. -/
theorem rkoConcentration_def : rkoConcentration = fun i ↦ (1413 / 10) * rkoTable1Props i := by
  unfold rkoConcentration; rfl

/-- Concrete joint feasibility across Tables 1–4 and `si.tex` eqs. (35)–(37), (49). -/
theorem rko_u2os_joint_feasibility :
    (∀ i, 0 < rkoTable1Props i) ∧ ∑ i, rkoTable1Props i = 1 ∧
      (∀ i, 1 / 2 < rkoEta i ∧ rkoEta i < 1) ∧ 2 * rkoEta 0 * rkoEta 1 * rkoEta 2 = 1 ∧
      (∀ i, 0 < u2osCVs i ∧ u2osCVs i < 1) ∧ (∀ i, 0 < u2osMinLengths i) ∧
      (∀ i, 1 < rkoFitAlphas i ∧ rkoFitAlphas i < 1 / u2osCVs i ^ 2) ∧
      (∀ i, 0 < delayedGammaRateOfCV (u2osCVs i) (rkoFitAlphas i) (u2osMinLengths i) ∧
        delayedGammaCV (rkoFitAlphas i)
          (delayedGammaRateOfCV (u2osCVs i) (rkoFitAlphas i) (u2osMinLengths i))
          (u2osMinLengths i) = u2osCVs i) ∧
      IsProbabilityMeasure (dirichletMeasure rkoConcentration) ∧
      (∀ i, ∫ x, x i ∂dirichletMeasure rkoConcentration = rkoTable1Props i) := by
  have hp : ∀ i, 0 < rkoTable1Props i := fun i ↦ by
    rw [rkoTable1Props_def]; fin_cases i <;> norm_num
  have hsum : ∑ i, rkoTable1Props i = 1 := by
    rw [rkoTable1Props_def, Fin.sum_univ_four]; norm_num
  have heta : ∀ i, 1 / 2 < rkoEta i ∧ rkoEta i < 1 := fun i ↦ by
    rw [rkoEta_def]; fin_cases i <;> norm_num
  have hchar : 2 * rkoEta 0 * rkoEta 1 * rkoEta 2 = 1 := by rw [rkoEta_def]; norm_num
  have hcv : ∀ i, 0 < u2osCVs i ∧ u2osCVs i < 1 := fun i ↦ by
    rw [u2osCVs_def]; fin_cases i <;> norm_num
  have hT : ∀ i, 0 < u2osMinLengths i := fun i ↦ by
    rw [u2osMinLengths_def]; fin_cases i <;> norm_num
  have hα : ∀ i, 1 < rkoFitAlphas i ∧ rkoFitAlphas i < 1 / u2osCVs i ^ 2 := fun i ↦ by
    rw [rkoFitAlphas_def, u2osCVs_def]; fin_cases i <;> norm_num
  have hrate : ∀ i, 0 < delayedGammaRateOfCV (u2osCVs i) (rkoFitAlphas i) (u2osMinLengths i) ∧
      delayedGammaCV (rkoFitAlphas i)
        (delayedGammaRateOfCV (u2osCVs i) (rkoFitAlphas i) (u2osMinLengths i))
        (u2osMinLengths i) = u2osCVs i := fun i ↦ by
    have hpos := (delayedGammaRateOfCV_pos_iff (hcv i).1 (zero_lt_one.trans (hα i).1) (hT i)).2
      (hα i).2
    exact ⟨hpos, (delayedGammaCV_eq_iff_rate (zero_lt_one.trans (hα i).1) hpos (hT i)
      (hcv i).1).2 rfl⟩
  have hc : ∀ i, 0 < rkoConcentration i := fun i ↦ by
    rw [rkoConcentration_def]; exact mul_pos (by norm_num) (hp i)
  have hc_sum : (1413 / 10 : ℝ) = ∑ i, rkoConcentration i := by
    simp_rw [rkoConcentration_def]; rw [← Finset.mul_sum, hsum, mul_one]
  refine ⟨hp, hsum, heta, hchar, hcv, hT, hα, hrate,
    isProbabilityMeasure_dirichletMeasure hc, fun i ↦ ?_⟩
  rw [dirichlet_expectation_eq hc hc_sum i, rkoConcentration_def]; field_simp

/-- Concrete simplex counterexample (`rkoTable1Props`, Table 1) refuting the `1 / (s + g₂)`
normalizing factor written in `si.tex` eq. (51) (line 121). -/
theorem rkoTable1_div_sg2_ne_one :
    let x : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm rkoTable1Props
    ∑ i, x i = 1 ∧ (x 0 + x 3) / (x 1 + x 2) ≠ 1 ∧
      subcompG1Q x 0 + subcompG1Q x 1 = 1 := by
  intro x
  have hx0 : x 0 = 246 / 1000 := rfl
  have hx1 : x 1 = 539 / 1000 := rfl
  have hx2 : x 2 = 154 / 1000 := rfl
  have hx3 : x 3 = 61 / 1000 := rfl
  have hsum : ∑ i, x i = 1 := by rw [Fin.sum_univ_four, hx0, hx1, hx2, hx3]; norm_num
  have hne := sum_div_sg2_ne_one_of_simplex hsum
    (by rw [hx1, hx2]; norm_num) (by rw [hx1, hx2]; norm_num)
  refine ⟨hsum, hne, ?_⟩
  rw [subcompG1Q_apply_zero, subcompG1Q_apply_one, hx0, hx3]
  norm_num

/-- Ordering of U2OS phase-length CVs (`article_text.tex` Section 4.2, Table 2): `S` phase has
the strictly smallest coefficient of variation (`CV₂ < CV₃ < CV₁`). -/
theorem u2osCVs_order : u2osCVs 1 < u2osCVs 2 ∧ u2osCVs 2 < u2osCVs 0 := by
  rw [u2osCVs_def]; norm_num

/-- Concrete erratum witness for `si.tex` line 137 (`[0.1, 1 / CVᵢ]` vs `[0.1, 1 / CVᵢ²]`):
the Table 4 fitted `S`-phase shape `α₂ = 8.08` satisfies `1 / CV₂ < α₂ < 1 / CV₂ ^ 2`, so it lies
outside the misprinted `[0.1, 1 / CV₂]` prior support while belonging to the actual `[1, 1 / CV₂²]`
support (`si.tex` line 150, `article_text.tex` eq. (27) context). -/
theorem rkoFitAlphas_not_mem_si_prior_erratum :
    rkoFitAlphas 1 ∉ Set.Icc (1 / 10 : ℝ) (1 / u2osCVs 1) ∧
      rkoFitAlphas 1 ∈ Set.Icc (1 / 10 : ℝ) (1 / u2osCVs 1 ^ 2) := by
  rw [rkoFitAlphas_def, u2osCVs_def, Set.mem_Icc, Set.mem_Icc]
  norm_num

end Papers.arxiv_2603_06751
