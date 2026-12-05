module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17934.Coverage
public import Papers.arxiv_2605_17934.LinearClass
public import Papers.arxiv_2605_17934.RKHSClass

import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Exchangeable Split Conformal Prediction via C-SymmPI (Section 4.1)

This module formalizes Section 4.1 of Shen and Yu,
*Conditional Predictive Inference for General Structured Data with Group Symmetries*
(`arXiv:2605.17934v1`), under standard Lean axioms, showing how `Projected C-SymmPI` recovers
the conditional conformal prediction guarantees of Gibbs, Cherian, and Candès (2025) under
exchangeability.

## Main declarations

* `iidProjEta`, `iidProj`, `projMap_splitConformalObs_eq_iidProj`, `iidProj_permAction`:
  the split conformal projection $\eta(z_{\mathrm{obs}}) = x_{n+1}$ and
  $\mathrm{proj}(z) = x_{n+1}$ extracting the test covariate from $z \in (\mathcal{X} \times
  \mathbb{R})^{n+1}$.
* `absResidualScore`, `iidCSymmpiObj`, `projCSymmpiObj_eq_iidCSymmpiObj`,
  `iidCSymmpiObj_perm_invariant`, `iidPredictionSet`,
  `mem_iidPredictionSet_iff_mem_projCSymmpiSet`: exact fiber reduction from the
  $(n + 1)!$-term $S_{n+1}$ orbit average to the $(n + 1)$-term empirical pinball objective
  `\eqref{eq:iid_hat_t}`, generalized to any non-conformity score `score : X × ℝ → ℝ` per Remark
  4.1 (with `absResidualScore μhat` as the split residual specialization), together with the
  prediction set `\eqref{eq:iid_prediction_set}`.
* `iid_supervised_near_conditional_coverage` and `iid_absResidual_near_conditional_coverage`:
  Corollary 4.1 (`\label{cor:supervised_learning_iid}`, Gibbs–Cherian–Candès Theorem 3), deduced
  directly from `projCSymmpi_near_conditional_coverage`.
* `swapWithLast`, `iid_linear_near_conditional_coverage`,
  `iid_linear_near_conditional_coverage_of_indep`, and
  `iid_linear_absResidual_near_conditional_coverage`: Corollary 4.2 (`\label{cor:linear_class_iid}`,
  Gibbs–Cherian–Candès Theorem 2) with rate $b_\varphi b_\theta d / (n + 1)$, deduced directly from
  `linearCSymmpi_near_conditional_coverage` using the $n + 1$ swap representatives `swapWithLast`.
* `iidRkhsLooEstimator`, `rkhsLooThreshold_swapWithLast_eq`, `rkhsLooThreshold_swapWithLast_isMin`,
  `iid_rkhs_near_conditional_coverage`, and `iid_rkhs_absResidual_near_conditional_coverage`:
  Corollary 4.3 with rate $(2 M^2 + b \kappa^3 M) / \sqrt{n + 1}$, deduced
  directly from `rkhsCSymmpi_near_conditional_coverage`, together with the simplification showing
  that the leave-`Fin.last n`-out RKHS threshold depends only on the $n$ calibration pairs.
* `isDistInvariant_permAction_pi` and `exists_iid_linear_nonvacuous_witness`: `S_m`-exchangeability
  of i.i.d. product measures and a continuous joint non-vacuity witness on
  $(\mathrm{Bool} \times \mathbb{R})^3$.

## Source correspondence

* Section 4.1 (`\label{sec:supervised_learning_iid}`, `examples.tex:8-96`):
  `iidProjEta`, `iidProj`, `projMap_splitConformalObs_eq_iidProj`, `iidProj_permAction`,
  `iidCSymmpiObj`, `projCSymmpiObj_eq_iidCSymmpiObj`,
  `iidPredictionSet`,
  `iid_supervised_near_conditional_coverage`,
  Remark 4.1 (`score : X × ℝ → ℝ` / `absResidualScore`),
  `iid_linear_near_conditional_coverage`,
  `iid_rkhs_near_conditional_coverage`, and Remark 4.2 (comparison with
  Gibbs–Cherian–Candès Proposition 1).
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped BigOperators RealInnerProductSpace ENNReal

/-! ### Section 4.1: Problem Setup, Score Functions, and Projection Map -/

/-- The split conformal non-conformity score `|(x, y).2 - μhat (x, y).1|` associated with a
fitted predictor `μhat : X → ℝ`. -/
def absResidualScore {X : Type*} (μhat : X → ℝ) (p : X × ℝ) : ℝ := |p.2 - μhat p.1|

theorem absResidualScore_def {X : Type*} (μhat : X → ℝ) :
    absResidualScore μhat = fun p : X × ℝ ↦ |p.2 - μhat p.1| := by
  unfold absResidualScore; rfl

@[simp, grind =]
theorem absResidualScore_apply {X : Type*} (μhat : X → ℝ) (p : X × ℝ) :
    absResidualScore μhat p = |p.2 - μhat p.1| := by
  unfold absResidualScore; rfl

theorem measurable_absResidualScore {X : Type*} [MeasurableSpace X] {μhat : X → ℝ}
    (hμ : Measurable μhat) : Measurable (absResidualScore μhat) := by
  rw [absResidualScore_def]
  exact continuous_abs.measurable.comp (measurable_snd.sub (hμ.comp measurable_fst))

theorem fun_absResidualScore_eq_absResidualTransform (n : ℕ) {X : Type*} (μhat : X → ℝ) :
    (fun (z : Fin n → X × ℝ) (i : Fin n) ↦ absResidualScore μhat (z i)) =
      absResidualTransform μhat := by
  ext z i
  simp [absResidualScore_apply, absResidualTransform_apply]

/-- For any pointwise score function `score : X × ℝ → ℝ` (Remark 4.1), the coordinatewise score
vector `z ↦ (i ↦ score (z i))` is `Equiv.Perm (Fin m)`-deterministically equivariant under
`permAction`. -/
theorem isDetEquivariant_permAction_score (m : ℕ) {X : Type*} (score : X × ℝ → ℝ) :
    IsDetEquivariant (permAction (n := m) (Z₀ := X × ℝ)) (permAction (n := m) (Z₀ := ℝ))
      (fun (z : Fin m → X × ℝ) (i : Fin m) ↦ score (z i)) := by
  rw [isDetEquivariant_def]
  intro g z
  ext i
  simp [permAction_apply]

/-- The split conformal projection embedding $\eta((x_1, y_1), \dots, (x_n, y_n), x_{n+1}) =
x_{n+1}$ extracting the test covariate from `splitConformalObs`. -/
def iidProjEta (n : ℕ) {X : Type*} (z_obs : (Fin n → X × ℝ) × X) : X := z_obs.2

theorem iidProjEta_def (n : ℕ) {X : Type*} :
    (iidProjEta n : ((Fin n → X × ℝ) × X) → X) = Prod.snd := by
  unfold iidProjEta; rfl

@[simp, grind =]
theorem iidProjEta_apply (n : ℕ) {X : Type*} (z_obs : (Fin n → X × ℝ) × X) :
    iidProjEta n z_obs = z_obs.2 := by
  unfold iidProjEta; rfl

/-- The split conformal test-covariate projection $\mathrm{proj}(z) = x_{n+1}$ on
$z : \mathrm{Fin}\,(n + 1) \to \mathcal{X} \times \mathbb{R}$. -/
def iidProj (n : ℕ) {X : Type*} (z : Fin (n + 1) → X × ℝ) : X := (z (Fin.last n)).1

theorem iidProj_def (n : ℕ) {X : Type*} :
    (iidProj n : (Fin (n + 1) → X × ℝ) → X) = fun z ↦ (z (Fin.last n)).1 := by
  unfold iidProj; rfl

@[simp, grind =]
theorem iidProj_apply (n : ℕ) {X : Type*} (z : Fin (n + 1) → X × ℝ) :
    iidProj n z = (z (Fin.last n)).1 := by
  unfold iidProj; rfl

theorem measurable_iidProj (n : ℕ) {X : Type*} [MeasurableSpace X] :
    Measurable (iidProj n : (Fin (n + 1) → X × ℝ) → X) := by
  rw [iidProj_def]
  exact measurable_fst.comp (measurable_pi_apply (Fin.last n))

/-- Composing `splitConformalObs n` with `iidProjEta n` equals `iidProj n`. -/
theorem projMap_splitConformalObs_eq_iidProj (n : ℕ) {X : Type*} :
    projMap (splitConformalObs n) (iidProjEta n) =
      (iidProj n : (Fin (n + 1) → X × ℝ) → X) := by
  ext z
  simp [projMap_apply, splitConformalObs_apply, iidProjEta_apply, iidProj_apply]

theorem projMap_splitConformalObs_apply (n : ℕ) {X : Type*} (z : Fin (n + 1) → X × ℝ) :
    projMap (splitConformalObs n) (iidProjEta n) z = (z (Fin.last n)).1 := by
  rw [projMap_splitConformalObs_eq_iidProj, iidProj_apply]

/-- Evaluating `iidProj n` after coordinate permutation `permAction g` selects the covariate at
`g⁻¹ (Fin.last n)`. -/
theorem iidProj_permAction (n : ℕ) {X : Type*} (g : Equiv.Perm (Fin (n + 1)))
    (z : Fin (n + 1) → X × ℝ) :
    iidProj n (permAction g z) = (z (g⁻¹ (Fin.last n))).1 := by
  simp [iidProj_apply, permAction_apply]

/-! ### Exact `(n + 1)! → (n + 1)` Fiber Reduction and Prediction Set (`eq:iid_hat_t`,
`eq:iid_prediction_set`) -/

/-- The reduced empirical pinball objective (`\eqref{eq:iid_hat_t}`, generalized to any
non-conformity score `score : X × ℝ → ℝ` per Remark 4.1):
$\frac{1}{n + 1} \sum_{i=1}^{n+1} \ell_\alpha(t(x_i), s_i) + \mathcal{R}(t)$. -/
noncomputable def iidCSymmpiObj (n : ℕ) {X : Type*} (score : X × ℝ → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (z : Fin (n + 1) → X × ℝ) (t : X → ℝ) : ℝ :=
  (1 / (n + 1 : ℝ)) *
    (∑ i : Fin (n + 1), pinballLoss α (t (z i).1) (score (z i))) + R t

theorem iidCSymmpiObj_def (n : ℕ) {X : Type*} (score : X × ℝ → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (z : Fin (n + 1) → X × ℝ) (t : X → ℝ) :
    iidCSymmpiObj n score α R z t =
      (1 / (n + 1 : ℝ)) *
        (∑ i : Fin (n + 1), pinballLoss α (t (z i).1) (score (z i))) + R t := by
  unfold iidCSymmpiObj; rfl

/-- Exact `(n + 1)! → (n + 1)` fiber reduction (`\eqref{eq:iid_hat_t}`): grouping permutations
`g : Equiv.Perm (Fin (n + 1))` by `g⁻¹ (Fin.last n) = i` gives `n!` identical terms per
index `i : Fin (n + 1)`, cancelling `n!` from `(n + 1)! = (n + 1) * n!`. -/
theorem projCSymmpiObj_eq_iidCSymmpiObj (n : ℕ) {X : Type*} (score : X × ℝ → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (z : Fin (n + 1) → X × ℝ) (t : X → ℝ) :
    projCSymmpiObj (permAction (n := n + 1) (Z₀ := X × ℝ))
        (permAction (n := n + 1) (Z₀ := ℝ)) (splitConformalObs n) (iidProjEta n)
        (fun z' i ↦ score (z' i)) (lastCoordProj n) α R z t =
      iidCSymmpiObj n score α R z t := by
  classical
  rw [projCSymmpiObj_def, cSymmpiObj_def, iidCSymmpiObj_def]
  congr 1
  have hterm :
      (∑ g : Equiv.Perm (Fin (n + 1)),
        pinballLoss α (t (projMap (splitConformalObs n) (iidProjEta n) (permAction g z)))
          (lastCoordProj n (permAction g (fun i ↦ score (z i))))) =
      ∑ g : Equiv.Perm (Fin (n + 1)),
        pinballLoss α (t (z (g⁻¹ (Fin.last n))).1) (score (z (g⁻¹ (Fin.last n)))) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [projMap_splitConformalObs_eq_iidProj, iidProj_permAction, lastCoordProj_apply,
      permAction_apply]
  have hfiber :
      (∑ g : Equiv.Perm (Fin (n + 1)),
        pinballLoss α (t (z (g⁻¹ (Fin.last n))).1) (score (z (g⁻¹ (Fin.last n))))) =
      ∑ i : Fin (n + 1),
        ∑ _g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ (Fin.last n) = i),
          pinballLoss α (t (z i).1) (score (z i)) := by
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))))
      (g := fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ (Fin.last n))
      (f := fun g : Equiv.Perm (Fin (n + 1)) ↦
        pinballLoss α (t (z (g⁻¹ (Fin.last n))).1) (score (z (g⁻¹ (Fin.last n)))))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun g hg ↦ ?_
    rw [(Finset.mem_filter.mp hg).2]
  have hcount :
      (∑ i : Fin (n + 1),
        ∑ _g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ (Fin.last n) = i),
          pinballLoss α (t (z i).1) (score (z i))) =
      (n.factorial : ℝ) * ∑ i : Fin (n + 1), pinballLoss α (t (z i).1) (score (z i)) := by
    simp only [Finset.sum_const, nsmul_eq_mul, card_perm_inv_apply_eq n (Fin.last n) _,
      Finset.mul_sum]
  rw [hterm, hfiber, hcount, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
  push_cast
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac_ne, hn1_ne]

/-- Specialization of `projCSymmpiObj_eq_iidCSymmpiObj` to the split conformal absolute
residual transformation `absResidualTransform μhat`. -/
theorem projCSymmpiObj_absResidual_eq_iidCSymmpiObj (n : ℕ) {X : Type*} (μhat : X → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (z : Fin (n + 1) → X × ℝ) (t : X → ℝ) :
    projCSymmpiObj (permAction (n := n + 1) (Z₀ := X × ℝ))
        (permAction (n := n + 1) (Z₀ := ℝ)) (splitConformalObs n) (iidProjEta n)
        (absResidualTransform μhat) (lastCoordProj n) α R z t =
      iidCSymmpiObj n (absResidualScore μhat) α R z t := by
  rw [← fun_absResidualScore_eq_absResidualTransform (n + 1) μhat]
  exact projCSymmpiObj_eq_iidCSymmpiObj n (absResidualScore μhat) α R z t

/-- Permutation invariance of the reduced objective `iidCSymmpiObj`. -/
theorem iidCSymmpiObj_perm_invariant (n : ℕ) {X : Type*} (score : X × ℝ → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ) (t : X → ℝ) :
    iidCSymmpiObj n score α R (permAction g z) t = iidCSymmpiObj n score α R z t := by
  rw [iidCSymmpiObj_def, iidCSymmpiObj_def]
  congr 2
  exact Fintype.sum_equiv g⁻¹ _ _ fun i ↦ by simp [permAction_apply]

theorem iidCSymmpiObj_perm_eq (n : ℕ) {X : Type*} (score : X × ℝ → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ) :
    iidCSymmpiObj n score α R (permAction g z) = iidCSymmpiObj n score α R z :=
  funext fun t ↦ iidCSymmpiObj_perm_invariant n score α R g z t

theorem chooseMin_iidCSymmpiObj_perm_invariant (n : ℕ) {X : Type*} (score : X × ℝ → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) (chooseMin : ((X → ℝ) → ℝ) → (X → ℝ))
    (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ) :
    chooseMin (iidCSymmpiObj n score α R (permAction g z)) =
      chooseMin (iidCSymmpiObj n score α R z) := by
  rw [iidCSymmpiObj_perm_eq]

/-- Any permutation-invariant minimizer of `iidCSymmpiObj` is an optimal `IsCSymmpiThreshold`
for the projected `Equiv.Perm (Fin (n + 1))` C-SymmPI problem. -/
theorem isCSymmpiThreshold_of_iid (n : ℕ) {X : Type*} (score : X × ℝ → ℝ) (α : ℝ)
    (R : (X → ℝ) → ℝ) {t_hat : (Fin (n + 1) → X × ℝ) → X → ℝ}
    (ht_inv : ∀ (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ),
      t_hat (permAction g z) = t_hat z)
    (hopt : ∀ (z : Fin (n + 1) → X × ℝ) (t : X → ℝ),
      iidCSymmpiObj n score α R z (t_hat z) ≤ iidCSymmpiObj n score α R z t) :
    IsCSymmpiThreshold (permAction (n := n + 1) (Z₀ := X × ℝ))
      (permAction (n := n + 1) (Z₀ := ℝ)) (projMap (splitConformalObs n) (iidProjEta n))
      (fun z' i ↦ score (z' i)) (lastCoordProj n) α R t_hat := by
  rw [isCSymmpiThreshold_def]
  refine ⟨ht_inv, fun z f ε ↦ ?_⟩
  rw [← projCSymmpiObj_def, ← projCSymmpiObj_def, projCSymmpiObj_eq_iidCSymmpiObj,
    projCSymmpiObj_eq_iidCSymmpiObj]
  exact hopt z (t_hat z + ε • f)

/-- The split conformal C-SymmPI prediction set (`\eqref{eq:iid_prediction_set}`, generalized to
any score `score : X × ℝ → ℝ`):
$T^{\mathrm{C\text{-}SymmPI}}(z_{\mathrm{obs}}) =
\{y \in \mathbb{R} : \mathrm{score}(x_{n+1}, y) \le \hat{t}_z(x_{n+1})\}$,
where $z = \mathrm{snoc}(z_{\mathrm{obs}}.1, (z_{\mathrm{obs}}.2, y))$. -/
def iidPredictionSet (n : ℕ) {X : Type*} (score : X × ℝ → ℝ)
    (t_hat : (Fin (n + 1) → X × ℝ) → X → ℝ) (z_obs : (Fin n → X × ℝ) × X) : Set ℝ :=
  {y : ℝ | score (z_obs.2, y) ≤ t_hat (Fin.snoc z_obs.1 (z_obs.2, y)) z_obs.2}

theorem iidPredictionSet_def (n : ℕ) {X : Type*} (score : X × ℝ → ℝ)
    (t_hat : (Fin (n + 1) → X × ℝ) → X → ℝ) (z_obs : (Fin n → X × ℝ) × X) :
    iidPredictionSet n score t_hat z_obs =
      {y : ℝ | score (z_obs.2, y) ≤ t_hat (Fin.snoc z_obs.1 (z_obs.2, y)) z_obs.2} := by
  unfold iidPredictionSet; rfl

@[simp, grind =]
theorem mem_iidPredictionSet_iff (n : ℕ) {X : Type*} (score : X × ℝ → ℝ)
    (t_hat : (Fin (n + 1) → X × ℝ) → X → ℝ) (z_obs : (Fin n → X × ℝ) × X) (y : ℝ) :
    y ∈ iidPredictionSet n score t_hat z_obs ↔
      score (z_obs.2, y) ≤ t_hat (Fin.snoc z_obs.1 (z_obs.2, y)) z_obs.2 := by
  unfold iidPredictionSet; rfl

/-- Membership of the true label $y_{n+1} = (z\ (\mathrm{Fin.last}\ n)).2$ in
`iidPredictionSet` coincides with membership of $z$ in `projCSymmpiSet`. -/
theorem mem_iidPredictionSet_iff_mem_projCSymmpiSet (n : ℕ) {X : Type*} (score : X × ℝ → ℝ)
    (t_hat : (Fin (n + 1) → X × ℝ) → X → ℝ) (z : Fin (n + 1) → X × ℝ) :
    (z (Fin.last n)).2 ∈ iidPredictionSet n score t_hat (splitConformalObs n z) ↔
      z ∈ projCSymmpiSet (splitConformalObs n) (iidProjEta n)
        (fun z' i ↦ score (z' i)) (lastCoordProj n) t_hat (splitConformalObs n z) := by
  have hsnoc : Fin.snoc (fun i : Fin n ↦ z i.castSucc) ((z (Fin.last n)).1, (z (Fin.last n)).2) =
      z :=
    Fin.snoc_init_self z
  rw [mem_iidPredictionSet_iff, mem_projCSymmpiSet_self_iff, splitConformalObs_apply, hsnoc,
    projMap_splitConformalObs_apply, lastCoordProj_apply]

theorem indicator_mem_iidPredictionSet_eq_covIndicator (n : ℕ) {X : Type*} (score : X × ℝ → ℝ)
    (t_hat : (Fin (n + 1) → X × ℝ) → X → ℝ) (z : Fin (n + 1) → X × ℝ) :
    ({z' : Fin (n + 1) → X × ℝ |
        (z' (Fin.last n)).2 ∈ iidPredictionSet n score t_hat (splitConformalObs n z')}.indicator
        (fun _ ↦ (1 : ℝ)) z) =
      covIndicator (splitConformalObs n)
        (projCSymmpiSet (splitConformalObs n) (iidProjEta n) (fun z' i ↦ score (z' i))
          (lastCoordProj n) t_hat) z := by
  have hset :
      {z' : Fin (n + 1) → X × ℝ |
        (z' (Fin.last n)).2 ∈ iidPredictionSet n score t_hat (splitConformalObs n z')} =
      covSet (splitConformalObs n)
        (projCSymmpiSet (splitConformalObs n) (iidProjEta n) (fun z' i ↦ score (z' i))
          (lastCoordProj n) t_hat) := by
    ext z'
    exact (mem_iidPredictionSet_iff_mem_projCSymmpiSet n score t_hat z').trans
      (mem_covSet_iff _ _ z').symm
  rw [hset, covIndicator_apply]

/-! ### Exchangeability of I.I.D. Product Measures and Corollary 4.1 -/

/-- Any i.i.d. product measure `Measure.pi (fun _ : Fin m ↦ ν)` is `Equiv.Perm (Fin m)`-
distributionally invariant under `permAction`. -/
theorem isDistInvariant_permAction_pi {m : ℕ} {Z₀ : Type*} [MeasurableSpace Z₀] (ν : Measure Z₀)
    [IsProbabilityMeasure ν] :
    IsDistInvariant (permAction (n := m) (Z₀ := Z₀)) (Measure.pi fun _ : Fin m ↦ ν) := by
  rw [isDistInvariant_def]
  intro g
  have hperm : (permAction g : (Fin m → Z₀) → Fin m → Z₀) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ Z₀) g := by
    ext z i
    rw [permAction_apply]
    change z (g⁻¹ i) = (Equiv.piCongrLeft (fun _ : Fin m ↦ Z₀) g) z i
    conv_rhs => rw [← g.apply_symm_apply i, Equiv.piCongrLeft_apply_apply]
    rfl
  rw [hperm]
  exact Measure.pi_map_piCongrLeft g (fun _ : Fin m ↦ ν)

/-- **Corollary 4.1** (`\label{cor:supervised_learning_iid}`, Gibbs–Cherian–Candès Theorem 3;
generalized to any non-conformity score `score : X × ℝ → ℝ` per Remark 4.1): under
`Equiv.Perm (Fin (n + 1))`-exchangeability and `IsConvexDirDiff R`, every test function
`f : X → ℝ` satisfies the near-conditional coverage guarantee for `iidPredictionSet`. -/
theorem iid_supervised_near_conditional_coverage (n : ℕ) {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin (n + 1) → X × ℝ)) (score : X × ℝ → ℝ) (α : ℝ)
    {R : (X → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hexch : IsDistInvariant (permAction (n := n + 1) (Z₀ := X × ℝ)) P)
    {t_hat : (Fin (n + 1) → X × ℝ) → X → ℝ}
    (ht_inv : ∀ (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ),
      t_hat (permAction g z) = t_hat z)
    (hopt : ∀ (z : Fin (n + 1) → X × ℝ) (t : X → ℝ),
      iidCSymmpiObj n score α R z (t_hat z) ≤ iidCSymmpiObj n score α R z t)
    (f : X → ℝ)
    (hres_int : Integrable (fun z : Fin (n + 1) → X × ℝ ↦ f (z (Fin.last n)).1 *
      (({z' : Fin (n + 1) → X × ℝ |
        (z' (Fin.last n)).2 ∈ iidPredictionSet n score t_hat (splitConformalObs n z')}.indicator
          (fun _ ↦ (1 : ℝ)) z) - (1 - α))) P)
    (hdir_int : Integrable (fun z : Fin (n + 1) → X × ℝ ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable (fun z : Fin (n + 1) → X × ℝ ↦
      if score (z (Fin.last n)) = t_hat z (z (Fin.last n)).1 then
        |f (z (Fin.last n)).1| else 0) P) :
    |∫ z, f (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n score t_hat (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α)) ∂P| ≤
      penaltyError P R t_hat f +
        interpError P (iidProj n) (fun z' i ↦ score (z' i)) (lastCoordProj n) t_hat f := by
  have hcov := projCSymmpi_near_conditional_coverage P
    (permAction (n := n + 1) (Z₀ := X × ℝ)) (permAction (n := n + 1) (Z₀ := ℝ))
    (splitConformalObs n) (iidProjEta n) (fun z' i ↦ score (z' i)) (lastCoordProj n) α hR
    hexch (isDetEquivariant_permAction_score (n + 1) score)
    (isCSymmpiThreshold_of_iid n score α R ht_inv hopt)
    (fun g ↦ (measurable_permAction g).aemeasurable) f
  simp only [projMap_splitConformalObs_eq_iidProj, iidProj_apply, lastCoordProj_apply,
    ← indicator_mem_iidPredictionSet_eq_covIndicator] at hcov
  exact hcov hres_int hdir_int hitp_int

/-- Specialization of `iid_supervised_near_conditional_coverage` to the split conformal absolute
residual transformation `absResidualTransform μhat`. -/
theorem iid_absResidual_near_conditional_coverage (n : ℕ) {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin (n + 1) → X × ℝ)) (μhat : X → ℝ) (α : ℝ)
    {R : (X → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hexch : IsDistInvariant (permAction (n := n + 1) (Z₀ := X × ℝ)) P)
    {t_hat : (Fin (n + 1) → X × ℝ) → X → ℝ}
    (ht_inv : ∀ (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ),
      t_hat (permAction g z) = t_hat z)
    (hopt : ∀ (z : Fin (n + 1) → X × ℝ) (t : X → ℝ),
      iidCSymmpiObj n (absResidualScore μhat) α R z (t_hat z) ≤
        iidCSymmpiObj n (absResidualScore μhat) α R z t)
    (f : X → ℝ)
    (hres_int : Integrable (fun z : Fin (n + 1) → X × ℝ ↦ f (z (Fin.last n)).1 *
      (({z' : Fin (n + 1) → X × ℝ |
        (z' (Fin.last n)).2 ∈
          iidPredictionSet n (absResidualScore μhat) t_hat (splitConformalObs n z')}.indicator
          (fun _ ↦ (1 : ℝ)) z) - (1 - α))) P)
    (hdir_int : Integrable (fun z : Fin (n + 1) → X × ℝ ↦ dirDeriv R (t_hat z) f) P)
    (hitp_int : Integrable (fun z : Fin (n + 1) → X × ℝ ↦
      if |(z (Fin.last n)).2 - μhat (z (Fin.last n)).1| = t_hat z (z (Fin.last n)).1 then
        |f (z (Fin.last n)).1| else 0) P) :
    |∫ z, f (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈
            iidPredictionSet n (absResidualScore μhat) t_hat (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α)) ∂P| ≤
      penaltyError P R t_hat f +
        interpError P (iidProj n) (absResidualTransform μhat) (lastCoordProj n) t_hat f := by
  have hcov := iid_supervised_near_conditional_coverage n P (absResidualScore μhat) α hR hexch
    ht_inv hopt f hres_int hdir_int (by simpa [absResidualScore_apply] using hitp_int)
  rwa [fun_absResidualScore_eq_absResidualTransform (n + 1) μhat] at hcov

/-! ### Coset Swap Representatives and Corollary 4.2 (Linear Function Class) -/

/-- Canonical coset representative `Equiv.swap i (Fin.last n)` moving coordinate `i` to the test
position `Fin.last n`. -/
def swapWithLast (n : ℕ) (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i (Fin.last n)

theorem swapWithLast_def (n : ℕ) (i : Fin (n + 1)) :
    swapWithLast n i = Equiv.swap i (Fin.last n) := by
  unfold swapWithLast; rfl

@[simp, grind =]
theorem swapWithLast_inv (n : ℕ) (i : Fin (n + 1)) :
    (swapWithLast n i)⁻¹ = swapWithLast n i := by
  rw [swapWithLast_def, Equiv.Perm.inv_def, Equiv.symm_swap]

@[simp, grind =]
theorem swapWithLast_apply_last (n : ℕ) (i : Fin (n + 1)) :
    swapWithLast n i (Fin.last n) = i := by
  rw [swapWithLast_def, Equiv.swap_apply_right]

@[grind =]
theorem swapWithLast_inv_apply_last (n : ℕ) (i : Fin (n + 1)) :
    (swapWithLast n i)⁻¹ (Fin.last n) = i := by
  rw [swapWithLast_inv, swapWithLast_apply_last]

@[simp, grind =]
theorem swapWithLast_last (n : ℕ) : swapWithLast n (Fin.last n) = 1 := by
  rw [swapWithLast_def, Equiv.swap_self]
  rfl

theorem iidProj_permAction_swapWithLast (n : ℕ) {X : Type*} (i : Fin (n + 1))
    (z : Fin (n + 1) → X × ℝ) :
    iidProj n (permAction (swapWithLast n i) z) = (z i).1 := by
  rw [iidProj_permAction, swapWithLast_inv_apply_last]

theorem lastCoordProj_permAction_swapWithLast (n : ℕ) {X : Type*} (score : X × ℝ → ℝ)
    (i : Fin (n + 1)) (z : Fin (n + 1) → X × ℝ) :
    lastCoordProj n (fun j ↦ score (permAction (swapWithLast n i) z j)) = score (z i) := by
  simp [lastCoordProj_apply, permAction_apply]

private theorem covIndicator_linearCSymmpiSet_iidProj_eq (n : ℕ) {X : Type*} {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (score : X × ℝ → ℝ)
    (θ_hat : (Fin (n + 1) → X × ℝ) → EuclideanSpace ℝ (Fin d)) (z : Fin (n + 1) → X × ℝ) :
    covIndicator (iidProj n)
        (linearCSymmpiSet (iidProj n) φ (fun z' i ↦ score (z' i)) (lastCoordProj n) θ_hat) z =
      ({z' : Fin (n + 1) → X × ℝ |
        (z' (Fin.last n)).2 ∈ iidPredictionSet n score
          (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')}.indicator
          (fun _ ↦ (1 : ℝ)) z) := by
  have hset :
      covSet (iidProj n)
        (linearCSymmpiSet (iidProj n) φ (fun z' i ↦ score (z' i)) (lastCoordProj n) θ_hat) =
      {z' : Fin (n + 1) → X × ℝ |
        (z' (Fin.last n)).2 ∈ iidPredictionSet n score
          (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')} := by
    ext z'
    have hsnoc : Fin.snoc (fun i : Fin n ↦ z' i.castSucc)
        ((z' (Fin.last n)).1, (z' (Fin.last n)).2) = z' :=
      Fin.snoc_init_self z'
    rw [mem_covSet_linearCSymmpiSet_iff, Set.mem_ofPred_eq, mem_iidPredictionSet_iff,
      splitConformalObs_apply, hsnoc]
    simp [lastCoordProj_apply, iidProj_apply, linearFunc_apply]
  rw [covIndicator_apply, hset]

/-- **Corollary 4.2** (`\label{cor:linear_class_iid}`, Gibbs–Cherian–Candès Theorem 2;
generalized to any non-conformity score `score : X × ℝ → ℝ` per Remark 4.1): for a bounded
$d$-dimensional linear class on $\mathcal{X}$, under `Equiv.Perm (Fin (n + 1))`-exchangeability,
unconstrained parameter optimality over the $n + 1$ points, and conditional Lebesgue absolute
continuity of the score vector given the feature matrix, every linear test function
$f = \langle \theta, \varphi(\cdot)\rangle$ with $\|\theta\|_2 \le b_\theta$ satisfies the
$\mathcal{O}(d / (n + 1))$ near-conditional coverage bound $b_\varphi b_\theta d / (n + 1)$. -/
theorem iid_linear_near_conditional_coverage (n : ℕ) {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin (n + 1) → X × ℝ)) [IsProbabilityMeasure P] {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (score : X × ℝ → ℝ) {b_φ b_θ α : ℝ}
    (hexch : IsDistInvariant (permAction (n := n + 1) (Z₀ := X × ℝ)) P)
    (hφ : IsBoundedFeatureMap φ b_φ b_θ)
    (θ_hat : (Fin (n + 1) → X × ℝ) → EuclideanSpace ℝ (Fin d))
    (hθ_inv : ∀ (i : Fin (n + 1)) (z : Fin (n + 1) → X × ℝ),
      θ_hat (permAction (swapWithLast n i) z) = θ_hat z)
    (hopt : ∀ (z : Fin (n + 1) → X × ℝ) (θ' : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin (n + 1), pinballLoss α ⟪θ_hat z, φ (z i).1⟫_ℝ (score (z i)) ≤
        ∑ i : Fin (n + 1), pinballLoss α ⟪θ', φ (z i).1⟫_ℝ (score (z i)))
    (hΦ : AEMeasurable (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1) P)
    (hΨ : AEMeasurable (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ score (z i)) P)
    (hcond : ∀ᵐ M ∂(P.map (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1)),
      ProbabilityTheory.condDistrib
        (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ score (z i))
        (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1) P M ≪
        MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ b_θ)
    (hint : Integrable (fun z : Fin (n + 1) → X × ℝ ↦
      linearFunc φ θ (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n score
            (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α))) P) :
    |∫ z, linearFunc φ θ (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n score
            (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α)) ∂P| ≤
      (b_φ * b_θ * (d : ℝ)) / (n + 1 : ℝ) := by
  let instMul : MulAction (Equiv.Perm (Fin (n + 1))) (Fin (n + 1) → X × ℝ) :=
    permMulAction (n + 1) (X × ℝ)
  have hΦ_eq : linearCosetFeatures (iidProj n) φ (swapWithLast n) =
      fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1 := by
    ext z i k
    simp [linearCosetFeatures_apply, permMulAction_smul]
  have hΨ_eq : linearCosetScores (fun z' i ↦ score (z' i)) (lastCoordProj n) (swapWithLast n) =
      fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ score (z i) := by
    ext z i
    simp [linearCosetScores_apply, permMulAction_smul]
  have hact : ∀ i : Fin (n + 1),
      AEMeasurable (fun z : Fin (n + 1) → X × ℝ ↦ swapWithLast n i • z) P := fun i ↦ by
    simpa [permMulAction_smul] using (measurable_permAction (swapWithLast n i)).aemeasurable
  have hdist : IsDistInvariant
      (fun (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ) ↦ g • z) P := by
    simpa [permMulAction_smul] using hexch
  have hθ_inv' : ∀ (i : Fin (n + 1)) (z : Fin (n + 1) → X × ℝ),
      θ_hat (swapWithLast n i • z) = θ_hat z := fun i z ↦ by
    simpa [permMulAction_smul] using hθ_inv i z
  have hopt' : ∀ (z : Fin (n + 1) → X × ℝ) (θ' : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin (n + 1), pinballLoss α ⟪θ_hat z, φ (iidProj n (swapWithLast n i • z))⟫_ℝ
          (lastCoordProj n (fun j ↦ score ((swapWithLast n i • z) j))) ≤
        ∑ i : Fin (n + 1), pinballLoss α ⟪θ', φ (iidProj n (swapWithLast n i • z))⟫_ℝ
          (lastCoordProj n (fun j ↦ score ((swapWithLast n i • z) j))) := fun z θ' ↦ by
    simpa [permMulAction_smul, iidProj_permAction_swapWithLast,
      lastCoordProj_permAction_swapWithLast] using hopt z θ'
  have hint' : Integrable (fun z : Fin (n + 1) → X × ℝ ↦
      linearFunc φ θ (iidProj n z) *
        (covIndicator (iidProj n) (linearCSymmpiSet (iidProj n) φ
          (fun z' i ↦ score (z' i)) (lastCoordProj n) θ_hat) z - (1 - α))) P := by
    simpa only [iidProj_apply, covIndicator_linearCSymmpiSet_iidProj_eq] using hint
  have hbound := linearCSymmpi_near_conditional_coverage P (Nat.succ_pos n) (iidProj n) φ
    (fun z' i ↦ score (z' i)) (lastCoordProj n) (swapWithLast n) hact hdist hφ θ_hat hθ_inv'
    hopt' (by rwa [hΦ_eq]) (by rwa [hΨ_eq]) (by rwa [hΦ_eq, hΨ_eq]) hθ hint'
  simp only [iidProj_apply, covIndicator_linearCSymmpiSet_iidProj_eq] at hbound
  simpa using hbound

/-- Specialization of `iid_linear_near_conditional_coverage` when the score vector
`z ↦ (i ↦ score (z i))` is independent of the feature matrix `z ↦ (i ↦ φ (z i).1)` and has
Lebesgue-absolutely-continuous law. -/
theorem iid_linear_near_conditional_coverage_of_indep (n : ℕ) {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin (n + 1) → X × ℝ)) [IsProbabilityMeasure P] {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (score : X × ℝ → ℝ) {b_φ b_θ α : ℝ}
    (hexch : IsDistInvariant (permAction (n := n + 1) (Z₀ := X × ℝ)) P)
    (hφ : IsBoundedFeatureMap φ b_φ b_θ)
    (θ_hat : (Fin (n + 1) → X × ℝ) → EuclideanSpace ℝ (Fin d))
    (hθ_inv : ∀ (i : Fin (n + 1)) (z : Fin (n + 1) → X × ℝ),
      θ_hat (permAction (swapWithLast n i) z) = θ_hat z)
    (hopt : ∀ (z : Fin (n + 1) → X × ℝ) (θ' : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin (n + 1), pinballLoss α ⟪θ_hat z, φ (z i).1⟫_ℝ (score (z i)) ≤
        ∑ i : Fin (n + 1), pinballLoss α ⟪θ', φ (z i).1⟫_ℝ (score (z i)))
    (hΦ : AEMeasurable (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1) P)
    (hΨ : AEMeasurable (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ score (z i)) P)
    (hindep : (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1) ⟂ᵢ[P]
      (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ score (z i)))
    (hac : Measure.map (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ score (z i)) P ≪
      MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ b_θ)
    (hint : Integrable (fun z : Fin (n + 1) → X × ℝ ↦
      linearFunc φ θ (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n score
            (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α))) P) :
    |∫ z, linearFunc φ θ (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n score
            (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α)) ∂P| ≤
      (b_φ * b_θ * (d : ℝ)) / (n + 1 : ℝ) := by
  let Φ : (Fin (n + 1) → X × ℝ) → Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
    fun z i ↦ φ (z i).1
  let Ψ : (Fin (n + 1) → X × ℝ) → Fin (n + 1) → ℝ := fun z i ↦ score (z i)
  have hmap_prod :
      P.map (fun z ↦ (Φ z, Ψ z)) =
        (P.map Φ) ⊗ₘ Kernel.const (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (P.map Ψ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hΦ hΨ).mp hindep, Measure.compProd_const]
  have hcond : ∀ᵐ M ∂(P.map Φ),
      ProbabilityTheory.condDistrib Ψ Φ P M ≪ MeasureTheory.volume := by
    have hcd := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hΦ hΨ hmap_prod
    filter_upwards [hcd] with M hM
    rw [hM, Kernel.const_apply]
    exact hac
  exact iid_linear_near_conditional_coverage n P φ score hexch hφ θ_hat hθ_inv hopt hΦ hΨ hcond
    hθ hint

/-- Specialization of `iid_linear_near_conditional_coverage` to the split conformal absolute
residual score `absResidualScore μhat`. -/
theorem iid_linear_absResidual_near_conditional_coverage (n : ℕ) {X : Type*} [MeasurableSpace X]
    (P : Measure (Fin (n + 1) → X × ℝ)) [IsProbabilityMeasure P] {d : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (μhat : X → ℝ) {b_φ b_θ α : ℝ}
    (hexch : IsDistInvariant (permAction (n := n + 1) (Z₀ := X × ℝ)) P)
    (hφ : IsBoundedFeatureMap φ b_φ b_θ)
    (θ_hat : (Fin (n + 1) → X × ℝ) → EuclideanSpace ℝ (Fin d))
    (hθ_inv : ∀ (i : Fin (n + 1)) (z : Fin (n + 1) → X × ℝ),
      θ_hat (permAction (swapWithLast n i) z) = θ_hat z)
    (hopt : ∀ (z : Fin (n + 1) → X × ℝ) (θ' : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin (n + 1), pinballLoss α ⟪θ_hat z, φ (z i).1⟫_ℝ (|(z i).2 - μhat (z i).1|) ≤
        ∑ i : Fin (n + 1), pinballLoss α ⟪θ', φ (z i).1⟫_ℝ (|(z i).2 - μhat (z i).1|))
    (hΦ : AEMeasurable (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1) P)
    (hΨ : AEMeasurable (absResidualTransform (n := n + 1) μhat) P)
    (hcond : ∀ᵐ M ∂(P.map (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1)),
      ProbabilityTheory.condDistrib (absResidualTransform (n := n + 1) μhat)
        (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1) P M ≪
        MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ b_θ)
    (hint : Integrable (fun z : Fin (n + 1) → X × ℝ ↦
      linearFunc φ θ (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n (absResidualScore μhat)
            (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α))) P) :
    |∫ z, linearFunc φ θ (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n (absResidualScore μhat)
            (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α)) ∂P| ≤
      (b_φ * b_θ * (d : ℝ)) / (n + 1 : ℝ) := by
  have hscore_eq : (fun (z : Fin (n + 1) → X × ℝ) (i : Fin (n + 1)) ↦
      absResidualScore μhat (z i)) = absResidualTransform (n := n + 1) μhat :=
    fun_absResidualScore_eq_absResidualTransform (n + 1) μhat
  exact iid_linear_near_conditional_coverage n P φ (absResidualScore μhat) hexch hφ θ_hat hθ_inv
    (by simpa [absResidualScore_apply] using hopt) hΦ (by rwa [hscore_eq])
    (by rwa [hscore_eq]) hθ hint

/-! ### Corollary 4.3: RKHS Function Class and Leave-One-Out Reduction -/

/-- Canonical leave-the-test-point-out RKHS estimator $\hat{t}^{-n}$ fitted on the $n$
calibration pairs `z_cal : Fin n → X × ℝ` with $1 / (n + 1)$ loss weights and penalty
`rkhsPenalty lam`. -/
noncomputable def iidRkhsLooEstimator {X : Type*} (H : Type*) {n : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (score : X × ℝ → ℝ) (α lam : ℝ) (z_cal : Fin n → X × ℝ) : H :=
  rkhsWeightedPinballMinimizer H α lam (fun _ : Fin n ↦ 1 / (n + 1 : ℝ))
    (fun i : Fin n ↦ (z_cal i).1) (fun i : Fin n ↦ score (z_cal i))

theorem iidRkhsLooEstimator_def {X : Type*} (H : Type*) {n : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (score : X × ℝ → ℝ) (α lam : ℝ) (z_cal : Fin n → X × ℝ) :
    iidRkhsLooEstimator H score α lam z_cal =
      rkhsWeightedPinballMinimizer H α lam (fun _ : Fin n ↦ 1 / (n + 1 : ℝ))
        (fun i : Fin n ↦ (z_cal i).1) (fun i : Fin n ↦ score (z_cal i)) := by
  unfold iidRkhsLooEstimator; rfl

theorem iidRkhsLooEstimator_isMin {X : Type*} (H : Type*) {n : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (score : X × ℝ → ℝ) {α lam : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hlam : 0 < lam)
    (z_cal : Fin n → X × ℝ) (t : H) :
    (1 / (n + 1 : ℝ)) * (∑ i : Fin n,
        pinballLoss α ((iidRkhsLooEstimator H score α lam z_cal) (z_cal i).1)
          (score (z_cal i))) +
        rkhsPenalty lam (iidRkhsLooEstimator H score α lam z_cal) ≤
      (1 / (n + 1 : ℝ)) * (∑ i : Fin n, pinballLoss α (t (z_cal i).1) (score (z_cal i))) +
        rkhsPenalty lam t := by
  have hw : ∀ _ : Fin n, 0 ≤ 1 / (n + 1 : ℝ) := fun _ ↦ by positivity
  have hmin := rkhsWeightedPinballMinimizer_isMin hα₀ hα₁ hw hlam
    (fun i : Fin n ↦ (z_cal i).1) (fun i : Fin n ↦ score (z_cal i)) t
  rw [iidRkhsLooEstimator_def]
  simpa only [Finset.mul_sum] using hmin

private theorem sum_erase_last_eq_sum_castSucc {n : ℕ} (g : Fin (n + 1) → ℝ) :
    (∑ i ∈ Finset.univ.erase (Fin.last n), g i) = ∑ i : Fin n, g i.castSucc := by
  have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (Fin.last n))
  have h2 := Fin.sum_univ_castSucc g
  linarith

/-- At `e = Fin.last n`, `rkhsLooThreshold` along `swapWithLast n` drops only the test point
`(X_{n+1}, Y_{n+1})` and coincides with `iidRkhsLooEstimator`, depending solely on the $n$
calibration pairs `(z_1, ..., z_n)`. -/
theorem rkhsLooThreshold_swapWithLast_eq {n : ℕ} {X : Type*} (H : Type*)
    [MulAction (Equiv.Perm (Fin (n + 1))) (Fin (n + 1) → X × ℝ)]
    (hsmul : ∀ (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ),
      g • z = permAction g z)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (score : X × ℝ → ℝ) {α lam : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hlam : 0 < lam)
    (z : Fin (n + 1) → X × ℝ) :
    rkhsLooThreshold H (iidProj n) (fun z' i ↦ score (z' i)) (lastCoordProj n)
      (swapWithLast n) α lam (Fin.last n) z =
      iidRkhsLooEstimator H score α lam (fun i ↦ z i.castSucc) := by
  rw [rkhsLooThreshold_apply]
  have ho : (fun i : Fin (n + 1) ↦ iidProj n (swapWithLast n i • z)) = fun i ↦ (z i).1 := by
    ext i
    rw [hsmul, iidProj_permAction_swapWithLast]
  have hs : (fun i : Fin (n + 1) ↦ lastCoordProj n (fun j ↦ score ((swapWithLast n i • z) j))) =
      fun i ↦ score (z i) := by
    ext i
    rw [hsmul, lastCoordProj_permAction_swapWithLast]
  rw [ho, hs]
  symm
  refine rkhsLooEstimator_eq_of_isMin hα₀ hα₁ hlam (fun i ↦ (z i).1) (fun i ↦ score (z i))
    (Fin.last n) fun t ↦ ?_
  have h1 : (∑ i ∈ Finset.univ.erase (Fin.last n),
      pinballLoss α ((iidRkhsLooEstimator H score α lam (fun i ↦ z i.castSucc)) (z i).1)
        (score (z i))) =
      ∑ i : Fin n,
        pinballLoss α
          ((iidRkhsLooEstimator H score α lam (fun i ↦ z i.castSucc)) (z i.castSucc).1)
          (score (z i.castSucc)) :=
    sum_erase_last_eq_sum_castSucc _
  have h2 : (∑ i ∈ Finset.univ.erase (Fin.last n), pinballLoss α (t (z i).1) (score (z i))) =
      ∑ i : Fin n, pinballLoss α (t (z i.castSucc).1) (score (z i.castSucc)) :=
    sum_erase_last_eq_sum_castSucc _
  have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  rw [h1, h2, hcast]
  exact iidRkhsLooEstimator_isMin H score hα₀ hα₁ hlam (fun i ↦ z i.castSucc) t

/-- Variational characterization of `rkhsLooThreshold` at `e = Fin.last n`: it minimizes the
$1 / (n + 1)$-weighted pinball loss summed solely over the $n$ calibration points `i : Fin n` plus
`rkhsPenalty lam`. -/
theorem rkhsLooThreshold_swapWithLast_isMin {n : ℕ} {X : Type*} (H : Type*)
    [MulAction (Equiv.Perm (Fin (n + 1))) (Fin (n + 1) → X × ℝ)]
    (hsmul : ∀ (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ),
      g • z = permAction g z)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (score : X × ℝ → ℝ) {α lam : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hlam : 0 < lam)
    (z : Fin (n + 1) → X × ℝ) (t : H) :
    (1 / (n + 1 : ℝ)) * (∑ i : Fin n,
        pinballLoss α
          ((rkhsLooThreshold H (iidProj n) (fun z' i ↦ score (z' i)) (lastCoordProj n)
            (swapWithLast n) α lam (Fin.last n) z) (z i.castSucc).1)
          (score (z i.castSucc))) +
        rkhsPenalty lam
          (rkhsLooThreshold H (iidProj n) (fun z' i ↦ score (z' i)) (lastCoordProj n)
            (swapWithLast n) α lam (Fin.last n) z) ≤
      (1 / (n + 1 : ℝ)) * (∑ i : Fin n,
          pinballLoss α (t (z i.castSucc).1) (score (z i.castSucc))) +
        rkhsPenalty lam t := by
  rw [rkhsLooThreshold_swapWithLast_eq H hsmul score hα₀ hα₁ hlam z]
  exact iidRkhsLooEstimator_isMin H score hα₀ hα₁ hlam (fun i ↦ z i.castSucc) t

private theorem covIndicator_rkhsCSymmpiSet_iidProj_eq (n : ℕ) {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (score : X × ℝ → ℝ) (t_hat : (Fin (n + 1) → X × ℝ) → H) (z : Fin (n + 1) → X × ℝ) :
    covIndicator (iidProj n)
        (rkhsCSymmpiSet (iidProj n) (fun z' i ↦ score (z' i)) (lastCoordProj n) t_hat) z =
      ({z' : Fin (n + 1) → X × ℝ |
        (z' (Fin.last n)).2 ∈ iidPredictionSet n score
          (fun z'' x ↦ (t_hat z'') x) (splitConformalObs n z')}.indicator
          (fun _ ↦ (1 : ℝ)) z) := by
  have hset :
      covSet (iidProj n)
        (rkhsCSymmpiSet (iidProj n) (fun z' i ↦ score (z' i)) (lastCoordProj n) t_hat) =
      {z' : Fin (n + 1) → X × ℝ |
        (z' (Fin.last n)).2 ∈ iidPredictionSet n score
          (fun z'' x ↦ (t_hat z'') x) (splitConformalObs n z')} := by
    ext z'
    have hsnoc : Fin.snoc (fun i : Fin n ↦ z' i.castSucc)
        ((z' (Fin.last n)).1, (z' (Fin.last n)).2) = z' :=
      Fin.snoc_init_self z'
    rw [mem_covSet_rkhsCSymmpiSet_iff, Set.mem_ofPred_eq, mem_iidPredictionSet_iff,
      splitConformalObs_apply, hsnoc]
    simp [lastCoordProj_apply, iidProj_apply]
  rw [covIndicator_apply, hset]

/-- **Corollary 4.3** (`\label{cor:RKHS_iid}`, generalized to any non-conformity score
`score : X × ℝ → ℝ` per Remark 4.1): for a bounded kernel RKHS $H$ (`IsBoundedKernel H κ`),
ball radius $M \ge 0$, regularization $\lambda = 1 / \sqrt{n + 1}$, `Equiv.Perm (Fin (n + 1))`-
exchangeability, unconstrained RKHS optimality over the $n + 1$ points, and a conditional density
bound $b \ge 0$ for the test score given the calibration-only leave-one-out threshold
$\hat{t}_Z^{-n}(X_{n+1})$, every $f \in B_M(H)$ satisfies the $\mathcal{O}(1 / \sqrt{n + 1})$
near-conditional coverage bound $(2 M^2 + b \kappa^3 M) / \sqrt{n + 1}$. -/
theorem iid_rkhs_near_conditional_coverage (n : ℕ) {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (P : Measure (Fin (n + 1) → X × ℝ)) [IsProbabilityMeasure P] (score : X × ℝ → ℝ)
    {κ M b α : ℝ} (hκ : IsBoundedKernel H κ) (hM : 0 ≤ M) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hb : 0 ≤ b) (hexch : IsDistInvariant (permAction (n := n + 1) (Z₀ := X × ℝ)) P)
    (t_hat : (Fin (n + 1) → X × ℝ) → H) (ht_ball : ∀ z, t_hat z ∈ rkhsBall H M)
    (ht_inv : ∀ (i : Fin (n + 1)) (z : Fin (n + 1) → X × ℝ),
      t_hat (permAction (swapWithLast n i) z) = t_hat z)
    (hopt : ∀ (z : Fin (n + 1) → X × ℝ) (t : H),
      (1 / (n + 1 : ℝ)) *
          (∑ i : Fin (n + 1), pinballLoss α ((t_hat z) (z i).1) (score (z i))) +
          rkhsPenalty (1 / Real.sqrt (n + 1 : ℝ)) (t_hat z) ≤
        (1 / (n + 1 : ℝ)) *
          (∑ i : Fin (n + 1), pinballLoss α (t (z i).1) (score (z i))) +
          rkhsPenalty (1 / Real.sqrt (n + 1 : ℝ)) t)
    (hX_meas : Measurable (fun z : Fin (n + 1) → X × ℝ ↦
      (iidRkhsLooEstimator H score α (1 / Real.sqrt (n + 1 : ℝ)) (fun i ↦ z i.castSucc))
        (z (Fin.last n)).1))
    (hS_meas : Measurable (fun z : Fin (n + 1) → X × ℝ ↦ score (z (Fin.last n))))
    (hcond : ∀ᵐ x ∂(P.map (fun z : Fin (n + 1) → X × ℝ ↦
        (iidRkhsLooEstimator H score α (1 / Real.sqrt (n + 1 : ℝ)) (fun i ↦ z i.castSucc))
          (z (Fin.last n)).1)),
      ∀ s : Set ℝ, MeasurableSet s →
        ProbabilityTheory.condDistrib
          (fun z : Fin (n + 1) → X × ℝ ↦ score (z (Fin.last n)))
          (fun z : Fin (n + 1) → X × ℝ ↦
            (iidRkhsLooEstimator H score α (1 / Real.sqrt (n + 1 : ℝ)) (fun i ↦ z i.castSucc))
              (z (Fin.last n)).1) P x s ≤
          ENNReal.ofReal b * volume s)
    {f : H} (hf : f ∈ rkhsBall H M)
    (hint : Integrable (fun z : Fin (n + 1) → X × ℝ ↦
      f (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n score
            (fun z'' x ↦ (t_hat z'') x) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α))) P) :
    |∫ z, f (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n score
            (fun z'' x ↦ (t_hat z'') x) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α)) ∂P| ≤
      (2 * M ^ 2 + b * κ ^ 3 * M) / Real.sqrt (n + 1 : ℝ) := by
  let instMul : MulAction (Equiv.Perm (Fin (n + 1))) (Fin (n + 1) → X × ℝ) :=
    permMulAction (n + 1) (X × ℝ)
  have hlam_pos : 0 < 1 / Real.sqrt (n + 1 : ℝ) := by
    refine div_pos one_pos (Real.sqrt_pos.mpr ?_)
    positivity
  have hact : ∀ i : Fin (n + 1),
      Measurable (fun z : Fin (n + 1) → X × ℝ ↦ swapWithLast n i • z) := fun i ↦ by
    simpa [permMulAction_smul] using measurable_permAction (swapWithLast n i)
  have hdist : IsDistInvariant
      (fun (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → X × ℝ) ↦ g • z) P := by
    simpa [permMulAction_smul] using hexch
  have ht_inv' : ∀ (i : Fin (n + 1)) (z : Fin (n + 1) → X × ℝ),
      t_hat (swapWithLast n i • z) = t_hat z := fun i z ↦ by
    simpa [permMulAction_smul] using ht_inv i z
  have hopt' : ∀ (z : Fin (n + 1) → X × ℝ) (t : H),
      (∑ i : Fin (n + 1), (1 / ((n + 1 : ℕ) : ℝ)) *
          pinballLoss α ((t_hat z) (iidProj n (swapWithLast n i • z)))
            (lastCoordProj n (fun j ↦ score ((swapWithLast n i • z) j)))) +
          rkhsPenalty (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) (t_hat z) ≤
        (∑ i : Fin (n + 1), (1 / ((n + 1 : ℕ) : ℝ)) *
          pinballLoss α (t (iidProj n (swapWithLast n i • z)))
            (lastCoordProj n (fun j ↦ score ((swapWithLast n i • z) j)))) +
          rkhsPenalty (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) t := fun z t ↦ by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
    simpa only [permMulAction_smul, iidProj_permAction_swapWithLast,
      lastCoordProj_permAction_swapWithLast, ← Finset.mul_sum, hcast] using hopt z t
  have hloo_eq :
      (fun z : Fin (n + 1) → X × ℝ ↦
        (rkhsLooThreshold H (iidProj n) (fun z' i ↦ score (z' i)) (lastCoordProj n)
          (swapWithLast n) α (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) (Fin.last n) z) (iidProj n z)) =
      fun z : Fin (n + 1) → X × ℝ ↦
        (iidRkhsLooEstimator H score α (1 / Real.sqrt (n + 1 : ℝ)) (fun i ↦ z i.castSucc))
          (z (Fin.last n)).1 := by
    ext z
    have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
    rw [hcast, rkhsLooThreshold_swapWithLast_eq H (fun g z' ↦ permMulAction_smul g z')
      score hα₀ hα₁ hlam_pos z, iidProj_apply]
  have hψV_eq :
      (fun z : Fin (n + 1) → X × ℝ ↦ lastCoordProj n (fun i ↦ score (z i))) =
      fun z : Fin (n + 1) → X × ℝ ↦ score (z (Fin.last n)) := by
    ext z; simp [lastCoordProj_apply]
  have hint' : Integrable (fun z : Fin (n + 1) → X × ℝ ↦
      f (iidProj n z) * (covIndicator (iidProj n)
        (rkhsCSymmpiSet (iidProj n) (fun z' i ↦ score (z' i)) (lastCoordProj n) t_hat) z -
        (1 - α))) P := by
    simpa only [iidProj_apply, covIndicator_rkhsCSymmpiSet_iidProj_eq] using hint
  have hbound := rkhsCSymmpi_near_conditional_coverage P (Nat.succ_pos n) (iidProj n)
    (fun z' i ↦ score (z' i)) (lastCoordProj n) (swapWithLast n) (Fin.last n) hκ hM hα₀ hα₁ hb
    hact hdist t_hat ht_ball ht_inv' hopt' (by rwa [hloo_eq]) (by rwa [hψV_eq])
    (by rwa [hloo_eq, hψV_eq]) hf hint'
  simp only [iidProj_apply, covIndicator_rkhsCSymmpiSet_iidProj_eq] at hbound
  simpa using hbound

/-- Specialization of `iid_rkhs_near_conditional_coverage` to the split conformal absolute
residual score `absResidualScore μhat`. -/
theorem iid_rkhs_absResidual_near_conditional_coverage (n : ℕ) {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (P : Measure (Fin (n + 1) → X × ℝ)) [IsProbabilityMeasure P] (μhat : X → ℝ)
    {κ M b α : ℝ} (hκ : IsBoundedKernel H κ) (hM : 0 ≤ M) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hb : 0 ≤ b) (hexch : IsDistInvariant (permAction (n := n + 1) (Z₀ := X × ℝ)) P)
    (t_hat : (Fin (n + 1) → X × ℝ) → H) (ht_ball : ∀ z, t_hat z ∈ rkhsBall H M)
    (ht_inv : ∀ (i : Fin (n + 1)) (z : Fin (n + 1) → X × ℝ),
      t_hat (permAction (swapWithLast n i) z) = t_hat z)
    (hopt : ∀ (z : Fin (n + 1) → X × ℝ) (t : H),
      (1 / (n + 1 : ℝ)) *
          (∑ i : Fin (n + 1), pinballLoss α ((t_hat z) (z i).1) (|(z i).2 - μhat (z i).1|)) +
          rkhsPenalty (1 / Real.sqrt (n + 1 : ℝ)) (t_hat z) ≤
        (1 / (n + 1 : ℝ)) *
          (∑ i : Fin (n + 1), pinballLoss α (t (z i).1) (|(z i).2 - μhat (z i).1|)) +
          rkhsPenalty (1 / Real.sqrt (n + 1 : ℝ)) t)
    (hX_meas : Measurable (fun z : Fin (n + 1) → X × ℝ ↦
      (iidRkhsLooEstimator H (absResidualScore μhat) α (1 / Real.sqrt (n + 1 : ℝ))
        (fun i ↦ z i.castSucc)) (z (Fin.last n)).1))
    (hS_meas : Measurable (fun z : Fin (n + 1) → X × ℝ ↦
      |(z (Fin.last n)).2 - μhat (z (Fin.last n)).1|))
    (hcond : ∀ᵐ x ∂(P.map (fun z : Fin (n + 1) → X × ℝ ↦
        (iidRkhsLooEstimator H (absResidualScore μhat) α (1 / Real.sqrt (n + 1 : ℝ))
          (fun i ↦ z i.castSucc)) (z (Fin.last n)).1)),
      ∀ s : Set ℝ, MeasurableSet s →
        ProbabilityTheory.condDistrib
          (fun z : Fin (n + 1) → X × ℝ ↦ |(z (Fin.last n)).2 - μhat (z (Fin.last n)).1|)
          (fun z : Fin (n + 1) → X × ℝ ↦
            (iidRkhsLooEstimator H (absResidualScore μhat) α (1 / Real.sqrt (n + 1 : ℝ))
              (fun i ↦ z i.castSucc)) (z (Fin.last n)).1) P x s ≤
          ENNReal.ofReal b * volume s)
    {f : H} (hf : f ∈ rkhsBall H M)
    (hint : Integrable (fun z : Fin (n + 1) → X × ℝ ↦
      f (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n (absResidualScore μhat)
            (fun z'' x ↦ (t_hat z'') x) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α))) P) :
    |∫ z, f (z (Fin.last n)).1 *
        (({z' : Fin (n + 1) → X × ℝ |
          (z' (Fin.last n)).2 ∈ iidPredictionSet n (absResidualScore μhat)
            (fun z'' x ↦ (t_hat z'') x) (splitConformalObs n z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - α)) ∂P| ≤
      (2 * M ^ 2 + b * κ ^ 3 * M) / Real.sqrt (n + 1 : ℝ) :=
  iid_rkhs_near_conditional_coverage n P (absResidualScore μhat) hκ hM hα₀ hα₁ hb hexch t_hat
    ht_ball ht_inv (by simpa [absResidualScore_apply] using hopt) hX_meas
    (by simpa [absResidualScore_apply] using hS_meas)
    (by simpa [absResidualScore_apply] using hcond) hf hint

/-! ### Joint Non-Vacuity Witness for Exchangeable Split Conformal Coverage -/

private theorem min3_isMin_pinball (s : Fin 3 → ℝ) (t' : ℝ) :
    ∑ i : Fin 3, pinballLoss (3 / 4) (min (s 0) (min (s 1) (s 2))) (s i) ≤
      ∑ i : Fin 3, pinballLoss (3 / 4) t' (s i) := by
  let t := min (s 0) (min (s 1) (s 2))
  have hle : ∀ i : Fin 3, t ≤ s i := fun i ↦ by fin_cases i <;> simp [t]
  have hlow : (∑ i : Fin 3, if s i < t then (1 : ℝ) else 0) ≤
      (1 - 3 / 4 : ℝ) * ∑ _ : Fin 3, (1 : ℝ) := by
    have h0 : ∀ i : Fin 3, (if s i < t then (1 : ℝ) else 0) = 0 := fun i ↦
      ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge (hle i) hlt).elim
    simp_rw [h0]
    norm_num
  have hhigh : (1 - 3 / 4 : ℝ) * (∑ _ : Fin 3, (1 : ℝ)) ≤
      ∑ i : Fin 3, if s i ≤ t then (1 : ℝ) else 0 := by
    have hge1 : (1 : ℝ) ≤ ∑ i : Fin 3, if s i ≤ t then (1 : ℝ) else 0 := by
      have h012 : t = s 0 ∨ t = s 1 ∨ t = s 2 := by
        rcases min_choice (s 0) (min (s 1) (s 2)) with h | h
        · exact Or.inl h
        · rcases min_choice (s 1) (s 2) with h1 | h2
          · exact Or.inr (Or.inl (h.trans h1))
          · exact Or.inr (Or.inr (h.trans h2))
      have hnn : ∀ i : Fin 3, 0 ≤ if s i ≤ t then (1 : ℝ) else 0 := fun i ↦ by
        split_ifs <;> norm_num
      rw [Fin.sum_univ_three]
      rcases h012 with h | h | h
      · have h0 : s 0 ≤ t := h.symm.le
        simp only [h0, ↓reduceIte]
        linarith [hnn 1, hnn 2]
      · have h1 : s 1 ≤ t := h.symm.le
        simp only [h1, ↓reduceIte]
        linarith [hnn 0, hnn 2]
      · have h2 : s 2 ≤ t := h.symm.le
        simp only [h2, ↓reduceIte]
        linarith [hnn 0, hnn 1]
    have hlhs : (1 - 3 / 4 : ℝ) * ∑ _ : Fin 3, (1 : ℝ) = 3 / 4 := by norm_num
    linarith
  have hm := (isMin_sum_pinballLoss_const_iff (3 / 4) (fun _ : Fin 3 ↦ zero_le_one) s t).mpr
    ⟨hlow, hhigh⟩ t'
  simpa only [one_mul] using hm

/-- Joint non-vacuity witness for Section 4.1 (`iid_linear_near_conditional_coverage`): on an
i.i.d. continuous product measure
$P = (\mathrm{Unif}(\mathrm{Bool}) \otimes \mathrm{Unif}[0, 1])^3$ over
$\mathrm{Fin}\,3 \to \mathrm{Bool} \times \mathbb{R}$ ($n = 2$, $d = 1$, $\alpha = 3 / 4$), every
hypothesis and conclusion holds simultaneously with non-constant $\hat{\theta}_z$ and non-trivial
`Bool` covariates. -/
theorem exists_iid_linear_nonvacuous_witness :
    ∃ (n d : ℕ) (P : Measure (Fin (n + 1) → Bool × ℝ)) (_ : IsProbabilityMeasure P)
      (φ : Bool → EuclideanSpace ℝ (Fin d)) (score : Bool × ℝ → ℝ) (b_φ b_θ α : ℝ)
      (θ_hat : (Fin (n + 1) → Bool × ℝ) → EuclideanSpace ℝ (Fin d))
      (θ_test : EuclideanSpace ℝ (Fin d)),
      n = 2 ∧ d = 1 ∧
      (∃ z₁ z₂ : Fin (n + 1) → Bool × ℝ, θ_hat z₁ ≠ θ_hat z₂) ∧
      IsDistInvariant (permAction (n := n + 1) (Z₀ := Bool × ℝ)) P ∧
      IsBoundedFeatureMap φ b_φ b_θ ∧
      (∀ (i : Fin (n + 1)) (z : Fin (n + 1) → Bool × ℝ),
        θ_hat (permAction (swapWithLast n i) z) = θ_hat z) ∧
      (∀ (z : Fin (n + 1) → Bool × ℝ) (θ' : EuclideanSpace ℝ (Fin d)),
        ∑ i : Fin (n + 1), pinballLoss α ⟪θ_hat z, φ (z i).1⟫_ℝ (score (z i)) ≤
          ∑ i : Fin (n + 1), pinballLoss α ⟪θ', φ (z i).1⟫_ℝ (score (z i))) ∧
      AEMeasurable (fun (z : Fin (n + 1) → Bool × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1) P ∧
      AEMeasurable (fun (z : Fin (n + 1) → Bool × ℝ) (i : Fin (n + 1)) ↦ score (z i)) P ∧
      (∀ᵐ M ∂(P.map (fun (z : Fin (n + 1) → Bool × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1)),
        ProbabilityTheory.condDistrib
          (fun (z : Fin (n + 1) → Bool × ℝ) (i : Fin (n + 1)) ↦ score (z i))
          (fun (z : Fin (n + 1) → Bool × ℝ) (i : Fin (n + 1)) ↦ φ (z i).1) P M ≪
          MeasureTheory.volume) ∧
      ‖θ_test‖ ≤ b_θ ∧
      Integrable (fun z : Fin (n + 1) → Bool × ℝ ↦
        linearFunc φ θ_test (z (Fin.last n)).1 *
          (({z' : Fin (n + 1) → Bool × ℝ |
            (z' (Fin.last n)).2 ∈ iidPredictionSet n score
              (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')}.indicator
              (fun _ ↦ (1 : ℝ)) z) - (1 - α))) P ∧
      |∫ z, linearFunc φ θ_test (z (Fin.last n)).1 *
          (({z' : Fin (n + 1) → Bool × ℝ |
            (z' (Fin.last n)).2 ∈ iidPredictionSet n score
              (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs n z')}.indicator
              (fun _ ↦ (1 : ℝ)) z) - (1 - α)) ∂P| ≤
        (b_φ * b_θ * (d : ℝ)) / (n + 1 : ℝ) := by
  let μB : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hμB : IsProbabilityMeasure μB := by
    refine ⟨?_⟩
    dsimp [μB]
    rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let νR : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hνR : IsProbabilityMeasure νR :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let ν : Measure (Bool × ℝ) := μB.prod νR
  let P : Measure (Fin 3 → Bool × ℝ) := Measure.pi fun _ : Fin 3 ↦ ν
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let φ : Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let score : Bool × ℝ → ℝ := Prod.snd
  let θ_hat : (Fin 3 → Bool × ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ min (z 0).2 (min (z 1).2 (z 2).2) • e₀
  have hθ_nontriv : ∃ z₁ z₂ : Fin 3 → Bool × ℝ, θ_hat z₁ ≠ θ_hat z₂ := by
    refine ⟨fun _ ↦ (true, 0), fun _ ↦ (false, 1), fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [θ_hat, e₀] at h0
  have hexch : IsDistInvariant (permAction (n := 3) (Z₀ := Bool × ℝ)) P :=
    isDistInvariant_permAction_pi ν
  have hφ : IsBoundedFeatureMap φ 1 1 :=
    (isBoundedFeatureMap_def φ 1 1).mpr ⟨one_pos, one_pos, fun _ ↦ by rw [he₀_norm]⟩
  have hθ_inv : ∀ (i : Fin 3) (z : Fin 3 → Bool × ℝ),
      θ_hat (permAction (swapWithLast 2 i) z) = θ_hat z := by
    intro i z
    dsimp [θ_hat]
    congr 1
    fin_cases i
    · have h0 : (permAction (swapWithLast 2 0) z 0).2 = (z 2).2 := by
        simp [permAction_apply, swapWithLast_def]
      have h1 : (permAction (swapWithLast 2 0) z 1).2 = (z 1).2 := by
        rw [permAction_apply, swapWithLast_inv, swapWithLast_def,
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      have h2 : (permAction (swapWithLast 2 0) z 2).2 = (z 0).2 := by
        simp [permAction_apply, swapWithLast_def]
      change min (permAction (swapWithLast 2 0) z 0).2
        (min (permAction (swapWithLast 2 0) z 1).2 (permAction (swapWithLast 2 0) z 2).2) = _
      rw [h0, h1, h2]
      ac_rfl
    · have h0 : (permAction (swapWithLast 2 1) z 0).2 = (z 0).2 := by
        rw [permAction_apply, swapWithLast_inv, swapWithLast_def,
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      have h1 : (permAction (swapWithLast 2 1) z 1).2 = (z 2).2 := by
        simp [permAction_apply, swapWithLast_def]
      have h2 : (permAction (swapWithLast 2 1) z 2).2 = (z 1).2 := by
        simp [permAction_apply, swapWithLast_def]
      change min (permAction (swapWithLast 2 1) z 0).2
        (min (permAction (swapWithLast 2 1) z 1).2 (permAction (swapWithLast 2 1) z 2).2) = _
      rw [h0, h1, h2]
      ac_rfl
    · change min (permAction (swapWithLast 2 (Fin.last 2)) z 0).2
        (min (permAction (swapWithLast 2 (Fin.last 2)) z 1).2
          (permAction (swapWithLast 2 (Fin.last 2)) z 2).2) = _
      rw [swapWithLast_last, permAction_one]
  have hopt : ∀ (z : Fin 3 → Bool × ℝ) (θ' : EuclideanSpace ℝ (Fin 1)),
      ∑ i : Fin 3, pinballLoss (3 / 4) ⟪θ_hat z, φ (z i).1⟫_ℝ (score (z i)) ≤
        ∑ i : Fin 3, pinballLoss (3 / 4) ⟪θ', φ (z i).1⟫_ℝ (score (z i)) := by
    intro z θ'
    have hin : ∀ i : Fin 3, ⟪θ_hat z, φ (z i).1⟫_ℝ = min (z 0).2 (min (z 1).2 (z 2).2) :=
      fun _ ↦ by dsimp [θ_hat, φ]; rw [real_inner_smul_left, he₀_inner, mul_one]
    have hin' : ∀ i : Fin 3, ⟪θ', φ (z i).1⟫_ℝ = ⟪θ', e₀⟫_ℝ := fun _ ↦ rfl
    simp_rw [hin, hin', score]
    exact min3_isMin_pinball (fun i ↦ (z i).2) ⟪θ', e₀⟫_ℝ
  have hΦ : AEMeasurable (fun (z : Fin 3 → Bool × ℝ) (_ : Fin 3) ↦ e₀) P :=
    measurable_const.aemeasurable
  have hΨ_meas : Measurable (fun (z : Fin 3 → Bool × ℝ) (i : Fin 3) ↦ (z i).2) :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hΨ : AEMeasurable (fun (z : Fin 3 → Bool × ℝ) (i : Fin 3) ↦ (z i).2) P :=
    hΨ_meas.aemeasurable
  have hindep : (fun (z : Fin 3 → Bool × ℝ) (_ : Fin 3) ↦ e₀) ⟂ᵢ[P]
      (fun (z : Fin 3 → Bool × ℝ) (i : Fin 3) ↦ (z i).2) :=
    indepFun_const_left _ _
  have hmap_pi : Measure.map (fun (z : Fin 3 → Bool × ℝ) (i : Fin 3) ↦ (z i).2) P =
      Measure.pi fun _ : Fin 3 ↦ νR := by
    have hmp := Measure.pi_map_pi (μ := fun _ : Fin 3 ↦ ν) (f := fun _ ↦ Prod.snd)
      fun _ ↦ measurable_snd.aemeasurable
    have hsnd : Measure.map Prod.snd ν = νR := by
      dsimp [ν]
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    simpa [P, hsnd] using hmp
  have hac : Measure.map (fun (z : Fin 3 → Bool × ℝ) (i : Fin 3) ↦ (z i).2) P ≪
      MeasureTheory.volume := by
    rw [hmap_pi, volume_pi]
    exact Measure.AbsolutelyContinuous.pi fun _ ↦ Measure.absolutelyContinuous_restrict
  have hmap_prod :
      P.map (fun z ↦ ((fun _ : Fin 3 ↦ e₀), fun i : Fin 3 ↦ (z i).2)) =
        (P.map (fun _ ↦ fun _ : Fin 3 ↦ e₀)) ⊗ₘ
          Kernel.const (Fin 3 → EuclideanSpace ℝ (Fin 1)) (P.map (fun z i ↦ (z i).2)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hΦ hΨ).mp hindep, Measure.compProd_const]
  have hcond : ∀ᵐ M ∂(P.map (fun (z : Fin 3 → Bool × ℝ) (_ : Fin 3) ↦ e₀)),
      ProbabilityTheory.condDistrib (fun z i ↦ (z i).2)
        (fun (z : Fin 3 → Bool × ℝ) (_ : Fin 3) ↦ e₀) P M ≪ MeasureTheory.volume := by
    have hcd := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hΦ hΨ hmap_prod
    filter_upwards [hcd] with M hM
    rw [hM, Kernel.const_apply]
    exact hac
  have hmin_meas : Measurable
      (fun z : Fin 3 → Bool × ℝ ↦ min (z 0).2 (min (z 1).2 (z 2).2)) := by
    have m0 : Measurable fun z : Fin 3 → Bool × ℝ ↦ (z 0).2 :=
      measurable_snd.comp (measurable_pi_apply 0)
    have m1 : Measurable fun z : Fin 3 → Bool × ℝ ↦ (z 1).2 :=
      measurable_snd.comp (measurable_pi_apply 1)
    have m2 : Measurable fun z : Fin 3 → Bool × ℝ ↦ (z 2).2 :=
      measurable_snd.comp (measurable_pi_apply 2)
    exact m0.min (m1.min m2)
  have hset_meas : MeasurableSet
      {z' : Fin 3 → Bool × ℝ |
        (z' (Fin.last 2)).2 ∈ iidPredictionSet 2 score
          (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs 2 z')} := by
    have heq :
        {z' : Fin 3 → Bool × ℝ |
          (z' (Fin.last 2)).2 ∈ iidPredictionSet 2 score
            (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs 2 z')} =
        {z' : Fin 3 → Bool × ℝ | (z' 2).2 ≤ min (z' 0).2 (min (z' 1).2 (z' 2).2)} := by
      ext z'
      have hsnoc : Fin.snoc (fun i : Fin 2 ↦ z' i.castSucc)
          ((z' (Fin.last 2)).1, (z' (Fin.last 2)).2) = z' :=
        Fin.snoc_init_self z'
      change (z' (Fin.last 2)).2 ∈ iidPredictionSet 2 score
          (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs 2 z') ↔
        (z' 2).2 ≤ min (z' 0).2 (min (z' 1).2 (z' 2).2)
      rw [mem_iidPredictionSet_iff, splitConformalObs_apply, hsnoc]
      simp [score, linearFunc_apply, θ_hat, real_inner_smul_left, φ, he₀_norm]
    rw [heq]
    exact measurableSet_le (measurable_snd.comp (measurable_pi_apply 2)) hmin_meas
  have hint : Integrable (fun z : Fin 3 → Bool × ℝ ↦
      linearFunc φ e₀ (z (Fin.last 2)).1 *
        (({z' : Fin 3 → Bool × ℝ |
          (z' (Fin.last 2)).2 ∈ iidPredictionSet 2 score
            (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs 2 z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - 3 / 4))) P := by
    have h1 : (fun z : Fin 3 → Bool × ℝ ↦ linearFunc φ e₀ (z (Fin.last 2)).1 *
        (({z' : Fin 3 → Bool × ℝ |
          (z' (Fin.last 2)).2 ∈ iidPredictionSet 2 score
            (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs 2 z')}.indicator
            (fun _ ↦ (1 : ℝ)) z) - (1 - 3 / 4))) =
        fun z : Fin 3 → Bool × ℝ ↦
          ({z' : Fin 3 → Bool × ℝ |
            (z' (Fin.last 2)).2 ∈ iidPredictionSet 2 score
              (fun z'' ↦ linearFunc φ (θ_hat z'')) (splitConformalObs 2 z')}.indicator
              (fun _ ↦ (1 : ℝ)) z) - (1 - 3 / 4) := by
      ext z; simp [linearFunc_apply, φ, he₀_norm]
    rw [h1]
    exact ((integrable_const (1 : ℝ)).indicator hset_meas).sub (integrable_const _)
  have hcov := iid_linear_near_conditional_coverage 2 P φ score hexch hφ θ_hat hθ_inv hopt
    hΦ hΨ hcond (by rw [he₀_norm]) hint
  exact ⟨2, 1, P, inferInstance, φ, score, 1, 1, 3 / 4, θ_hat, e₀, rfl, rfl,
    hθ_nontriv, hexch, hφ, hθ_inv, hopt, hΦ, hΨ, hcond, by rw [he₀_norm], hint, hcov⟩

end Papers.arxiv_2605_17934
