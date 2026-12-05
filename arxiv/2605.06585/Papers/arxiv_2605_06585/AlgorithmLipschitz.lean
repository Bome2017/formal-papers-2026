module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v2), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06585.CompositeModel

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability

/-!
# Smooth Gradient and Proximal Algorithm Lipschitz Specializations and Remark 2

Formalizes the pure `L`-smooth multi-step gradient and pure proximal specializations of Appendix
B.1 Lemma 4 (`\label{lem:algo-map-lipschitz}`) directly on `ProblemInstance d`, together with
Appendix B.1 Remark 2 (`Assumption in Lemma 4`, `main.tex:1924–1941`, including the compiling
counterexample to the literal minimizer typo at `main.tex:1926` and the repaired bounds) and an
intended-domain non-vacuity witness on `ℝ²` (`arXiv:2605.06585v2`):

- **Smooth gradient and pure proximal specializations on `ProblemInstance d`**: `objGrad`,
  `IsSmoothInstance`, `gradIter`, `gradDescentCoeff`, `gradIter_gradDescentCoeff_succ`,
  `gradLifted`, `gradIter_sub_mem_span_subdifferential`, `isFirstOrderAlgOn_gradIter`,
  `isFirstOrderAlgOn_gradDescent`, `algo_map_lipschitz_grad`,
  `exists_bound_gradLifted`, `algo_map_lipschitz_gradDescent`, `proxIter`,
  `isFirstOrderAlg_proxIter_succ`, `proxLifted`, `proxShiftedLifted`, `algo_map_lipschitz_prox`,
  `algo_map_lipschitz_prox_shifted`.
- **Remark 2 & witnesses**: `remark_grad_norm_le_of_hasGradientAt_zero`,
  `remark_grad_norm_le_of_isMinOn`, `remark_sub_proximalOp_norm_le_of_isMinOn`,
  `isBoundedComposite_of_isMinOn`, `counterexample_remark_prox_minimizer_typo`,
  `exists_nontrivial_algo_map_lipschitz_fin_two`.

## Source correspondence

- `arXiv:2605.06585v2`, Appendix B.1 Lemma 3 (`lem:algo-map-lipschitz`):
  `algo_map_lipschitz_grad`, `exists_bound_gradLifted`, `algo_map_lipschitz_gradDescent`,
  `algo_map_lipschitz_prox`, `algo_map_lipschitz_prox_shifted`.
- `arXiv:2605.06585v2`, Appendix A.3 / B.1 Remark 4 (`rem:instance-constants`):
  `remark_grad_norm_le_of_hasGradientAt_zero`, `remark_grad_norm_le_of_isMinOn`,
  `remark_sub_proximalOp_norm_le_of_isMinOn`, `isBoundedComposite_of_isMinOn`,
  `counterexample_remark_prox_minimizer_typo`.

## Formalization notes

In an earlier draft (`v1`), Appendix B.1 Remark 2 (rewritten in `arXiv:2605.06585v2` as Remark
4, `rem:instance-constants`) had a minor source typographic
slip, writing $x_g^\star \in \arg\min_x f(x)$ instead of $x_g^\star \in \arg\min_x g(x)$ when
justifying $\|x^\star - \mathrm{prox}_{\eta g}(x^\star)\| \le \|x^\star - x_g^\star\|$. The
theorem `counterexample_remark_prox_minimizer_typo` exhibits $f(x) = 2\|x\|^2$ ($4$-smooth
convex) and $g(x) = \|x - 3\|^2 / 2$ on $\mathbb{R}^1$ with genuine composite global minimizer
$x^\star = 3/5 \in \arg\min_x (f + g)$, $x_f^\star = x_g^\star = 0 \in \arg\min_x f$, and
$\eta = 1$, where $\|x^\star - \mathrm{prox}_{\eta g}(x^\star)\| = 6/5 > 3/5 =
\|x^\star - x_g^\star\|$; `remark_sub_proximalOp_norm_le_of_isMinOn` proves the sharp repaired
inequality under `IsMinOn g Set.univ x_g_star`.
-/

public section

namespace Papers.arxiv_2605_06585

open Bornology Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Gradient

/-! ### 4. Pure `L`-smooth gradient and pure proximal specializations on `ProblemInstance d` -/

section SmoothAndProxSpecializations

/-- Gradient of the real objective `x ↦ (z.obj x).toReal` of a `ProblemInstance d`. -/
noncomputable def objGrad {d : ℕ} (z : ProblemInstance d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ (z.obj y).toReal) x

theorem objGrad_def {d : ℕ} (z : ProblemInstance d) (x : EuclideanSpace ℝ (Fin d)) :
    objGrad z x = gradient (fun y ↦ (z.obj y).toReal) x := by rfl

/-- A `ProblemInstance d` is `L`-smooth if `z.obj` is everywhere finite, differentiable with
gradient `objGrad z`, and `objGrad z` is `L`-Lipschitz. -/
def IsSmoothInstance {d : ℕ} (L : ℝ≥0) (z : ProblemInstance d) : Prop :=
  (∀ x, z.obj x = ((z.obj x).toReal : EReal)) ∧
    (∀ x, HasGradientAt (fun y ↦ (z.obj y).toReal) (objGrad z x) x) ∧
    LipschitzWith L (objGrad z)

theorem isSmoothInstance_def {d : ℕ} (L : ℝ≥0) (z : ProblemInstance d) :
    IsSmoothInstance L z =
      ((∀ x, z.obj x = ((z.obj x).toReal : EReal)) ∧
        (∀ x, HasGradientAt (fun y ↦ (z.obj y).toReal) (objGrad z x) x) ∧
        LipschitzWith L (objGrad z)) := by rfl

@[simp, grind =]
theorem isSmoothInstance_iff {d : ℕ} {L : ℝ≥0} {z : ProblemInstance d} :
    IsSmoothInstance L z ↔
      (∀ x, z.obj x = ((z.obj x).toReal : EReal)) ∧
        (∀ x, HasGradientAt (fun y ↦ (z.obj y).toReal) (objGrad z x) x) ∧
        LipschitzWith L (objGrad z) := by rfl

private lemma convexOn_toReal_of_isSmoothInstance {d : ℕ} {L : ℝ≥0} {z : ProblemInstance d}
    (hz : IsSmoothInstance L z) : ConvexOn ℝ Set.univ (fun x ↦ (z.obj x).toReal) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hc := z.convexEpi (x := (x, (z.obj x).toReal)) (hz.1 x).le
    (y := (y, (z.obj y).toReal)) (hz.1 y).le ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hc
  rwa [hz.1 (a • x + b • y), EReal.coe_le_coe_iff] at hc

/-- Multi-step smooth gradient recursion
`x^{k+1} = x^k + ∑_{i=0}^k coeff θ k i • grad_f (x^i)`. -/
def gradIter {E_Θ : Type*} {d : ℕ} (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ)
    (θ : E_Θ) (x0 : EuclideanSpace ℝ (Fin d))
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | k + 1 =>
      gradIter coeff θ x0 grad_f k +
        ∑ i : Fin (k + 1), coeff θ k i • grad_f (gradIter coeff θ x0 grad_f i.1)
termination_by n => n
decreasing_by all_goals omega

theorem gradIter_def {E_Θ : Type*} {d : ℕ} (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ)
    (θ : E_Θ) (x0 : EuclideanSpace ℝ (Fin d))
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    gradIter coeff θ x0 grad_f k =
      match k with
      | 0 => x0
      | m + 1 =>
          gradIter coeff θ x0 grad_f m +
            ∑ i : Fin (m + 1), coeff θ m i • grad_f (gradIter coeff θ x0 grad_f i.1) := by
  cases k with
  | zero => rw [gradIter]
  | succ m => rw [gradIter]

@[simp, grind =]
theorem gradIter_zero {E_Θ : Type*} {d : ℕ} (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ)
    (θ : E_Θ) (x0 : EuclideanSpace ℝ (Fin d))
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    gradIter coeff θ x0 grad_f 0 = x0 := by rw [gradIter]

@[simp, grind =]
theorem gradIter_succ {E_Θ : Type*} {d : ℕ} (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ)
    (θ : E_Θ) (x0 : EuclideanSpace ℝ (Fin d))
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    gradIter coeff θ x0 grad_f (k + 1) =
      gradIter coeff θ x0 grad_f k +
        ∑ i : Fin (k + 1), coeff θ k i • grad_f (gradIter coeff θ x0 grad_f i.1) := by
  conv_lhs => rw [gradIter]

/-- Time-varying gradient-descent coefficient schedule `x^{k+1} = x^k - θ_k • ∇f(x^k)` for
`θ : EuclideanSpace ℝ (Fin K)` (extended by `0` for `k ≥ K`). -/
def gradDescentCoeff (K : ℕ) (θ : EuclideanSpace ℝ (Fin K)) (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  if h : k < K then if i.1 = k then -θ.ofLp ⟨k, h⟩ else 0 else 0

theorem gradDescentCoeff_def (K : ℕ) (θ : EuclideanSpace ℝ (Fin K)) (k : ℕ) (i : Fin (k + 1)) :
    gradDescentCoeff K θ k i =
      if h : k < K then if i.1 = k then -θ.ofLp ⟨k, h⟩ else 0 else 0 := by rfl

/-- Evaluating one step of `gradIter (gradDescentCoeff K)` for `k < K` recovers
`x^{k+1} = x^k - θ_k • grad_f (x^k)`. -/
theorem gradIter_gradDescentCoeff_succ {d K : ℕ} (θ : EuclideanSpace ℝ (Fin K))
    (x0 : EuclideanSpace ℝ (Fin d))
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < K) :
    gradIter (gradDescentCoeff K) θ x0 grad_f (k + 1) =
      gradIter (gradDescentCoeff K) θ x0 grad_f k -
        θ.ofLp ⟨k, hk⟩ • grad_f (gradIter (gradDescentCoeff K) θ x0 grad_f k) := by
  rw [gradIter_succ]
  have hsum : ∑ i : Fin (k + 1),
      gradDescentCoeff K θ k i • grad_f (gradIter (gradDescentCoeff K) θ x0 grad_f i.1) =
      (-θ.ofLp ⟨k, hk⟩) • grad_f (gradIter (gradDescentCoeff K) θ x0 grad_f k) := by
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp [gradDescentCoeff, hk]
    · intro i _ hne; simp [gradDescentCoeff, hk, show i.1 ≠ k from fun h ↦ hne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, neg_smul, sub_eq_add_neg]

/-- Lifted Gram–value output `liftedRep z x g` of `K` steps of `gradIter`. -/
noncomputable def gradLifted {E_Θ : Type*} {d : ℕ}
    (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ) (K : ℕ) (θ : E_Θ) (z : ProblemInstance d) :
    LiftedSpace K :=
  liftedRep z
    (fun k : Fin (K + 1) ↦ gradIter coeff θ z.x0 (objGrad z) k.1)
    (fun k : Fin (K + 1) ↦ objGrad z (gradIter coeff θ z.x0 (objGrad z) k.1))

theorem gradLifted_def {E_Θ : Type*} {d : ℕ}
    (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ) (K : ℕ) (θ : E_Θ) (z : ProblemInstance d) :
    gradLifted coeff K θ z =
      liftedRep z
        (fun k : Fin (K + 1) ↦ gradIter coeff θ z.x0 (objGrad z) k.1)
        (fun k : Fin (K + 1) ↦ objGrad z (gradIter coeff θ z.x0 (objGrad z) k.1)) := by rfl

/-- Every smooth convex instance run with `gradIter` satisfies the Assumption 1 first-order
subgradient span condition `x^k - z.x0 ∈ span {∇f(x^0), ..., ∇f(x^k)}`. -/
theorem gradIter_sub_mem_span_subdifferential {E_Θ : Type*} {d : ℕ} {L : ℝ≥0}
    (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ) (θ : E_Θ) {z : ProblemInstance d}
    (hz : IsSmoothInstance L z) :
    let x := gradIter coeff θ z.x0 (objGrad z)
    let g := fun i ↦ objGrad z (x i)
    (∀ i, g i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) z.obj (x i)) ∧
      (∀ k, x k - z.x0 ∈ Submodule.span ℝ (Set.image g {i | i ≤ k})) := by
  intro x g
  refine ⟨fun i ↦ TauCeti.gradient_toReal_mem_subdifferential z.convexEpi z.isProper.ne_bot
    (by rw [hz.1 (x i)]; exact EReal.coe_ne_top _) (hz.2.1 (x i)).differentiableAt, fun k ↦ ?_⟩
  induction k with
  | zero => simp only [x, gradIter_zero, sub_self]; exact Submodule.zero_mem _
  | succ k ih =>
    rw [show x (k + 1) - z.x0 = (x k - z.x0) + ∑ i : Fin (k + 1), coeff θ k i • g i.1 by
      dsimp only [x, g]; rw [gradIter_succ]; abel]
    exact Submodule.add_mem _ (Submodule.span_mono
      (Set.image_mono fun _ hi ↦ Nat.le_succ_of_le hi) ih)
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨i.1, Nat.le_succ_of_le (Nat.lt_succ_iff.mp i.2), rfl⟩))

/-- Multi-step smooth gradient iteration `gradIter coeff` satisfies `IsFirstOrderAlgOn` on the
class of `L`-smooth convex problem instances. -/
theorem isFirstOrderAlgOn_gradIter {E_Θ : Type*} {d : ℕ} (L : ℝ≥0)
    (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ) :
    IsFirstOrderAlgOn {z : ProblemInstance d | IsSmoothInstance L z}
      (fun θ z ↦ gradIter coeff θ z.x0 (objGrad z)) := by
  intro θ z hz
  exact ⟨fun i ↦ objGrad z (gradIter coeff θ z.x0 (objGrad z) i),
    gradIter_sub_mem_span_subdifferential coeff θ hz⟩

/-- Time-varying gradient descent `gradIter (gradDescentCoeff K)` satisfies `IsFirstOrderAlgOn` on
the class of `L`-smooth convex problem instances. -/
theorem isFirstOrderAlgOn_gradDescent {d : ℕ} (L : ℝ≥0) (K : ℕ) :
    IsFirstOrderAlgOn {z : ProblemInstance d | IsSmoothInstance L z}
      (fun θ z ↦ gradIter (gradDescentCoeff K) θ z.x0 (objGrad z)) :=
  isFirstOrderAlgOn_gradIter L (gradDescentCoeff K)

private noncomputable def smoothToComposite {d : ℕ} {L : ℝ≥0} (z : ProblemInstance d)
    (hz : IsSmoothInstance L z) : CompositeInstance d where
  f x := (z.obj x).toReal
  grad_f := objGrad z
  g _ := (0 : EReal)
  x0 := z.x0
  xStar := z.xStar
  hasGrad_f := hz.2.1
  convex_f := convexOn_toReal_of_isSmoothInstance hz
  isProper_g := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  convexEpi_g := by
    rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    nlinarith
  lsc_g := continuous_const.lowerSemicontinuous
  isMin := by
    have hfun : (fun x ↦ (((z.obj x).toReal : ℝ) : EReal) + (0 : EReal)) = z.obj :=
      funext fun x ↦ by rw [add_zero]; exact (hz.1 x).symm
    rw [hfun]; exact z.isMin

private lemma iterSeq_grad_eq_gradIter {E_Θ : Type*} {d : ℕ} {L : ℝ≥0}
    (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ) (θ : E_Θ)
    (z : ProblemInstance d) (hz : IsSmoothInstance L z) (n : ℕ) :
    iterSeq (fun k ↦ StepRule.grad (fun θ' ↦ coeff θ' k)) θ (smoothToComposite z hz) n =
      gradIter coeff θ z.x0 (objGrad z) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [iterSeq_zero, gradIter_zero]; rfl
    | succ m =>
      rw [iterSeq_succ, gradIter_succ]
      change iterSeq (fun k ↦ StepRule.grad (fun θ' ↦ coeff θ' k)) θ (smoothToComposite z hz) m +
        ∑ i : Fin (m + 1), coeff θ m i • objGrad z
          (iterSeq (fun k ↦ StepRule.grad (fun θ' ↦ coeff θ' k)) θ (smoothToComposite z hz) i.1) = _
      rw [ih m (Nat.lt_succ_self m)]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ih i.1 i.2]

private lemma algoLifted_grad_eq_gradLifted {E_Θ : Type*} {d : ℕ} {L : ℝ≥0}
    (coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ) (K : ℕ) (θ : E_Θ)
    (z : ProblemInstance d) (hz : IsSmoothInstance L z) :
    algoLifted (fun k ↦ StepRule.grad (fun θ' ↦ coeff θ' k)) K θ (smoothToComposite z hz) =
      gradLifted coeff K θ z := by
  apply liftedSpace_ext
  · rw [algoLifted_fst, gradLifted_def, liftedRep_fst]
    congr 2; funext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [subgradSeq_zero, Fin.val_zero, gradIter_zero]; rfl
    · rw [subgradSeq_succ, iterSeq_grad_eq_gradIter coeff θ z hz (j.1 + 1)]
      rfl
  · rw [algoLifted_snd, gradLifted_def, liftedRep_snd]
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [compValVec_apply_zero, funcValVec_apply, Fin.val_zero, gradIter_zero,
        ProblemInstance.fStar_def, smoothToComposite]
    · rw [compValVec_apply_succ, funcValVec_apply, Fin.val_succ,
        iterSeq_grad_eq_gradIter coeff θ z hz (j.1 + 1), ProblemInstance.fStar_def]
      rfl

/-- **Lemma 4 for `L`-smooth multi-step gradient methods on `ProblemInstance d`**: for compact
`Θ`, `L_θ`-Lipschitz coefficient maps `coeff`, and a class `Z` of `L`-smooth problem instances
with uniformly bounded `‖z.x0 - z.xStar‖ ≤ R₀` and `‖objGrad z z.xStar‖ ≤ M_f`, the lifted map
`θ ↦ gradLifted coeff K θ z ∈ LiftedSpace K` is uniformly Lipschitz over `Θ × Z`. -/
theorem algo_map_lipschitz_grad {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    {Θ : Set E_Θ} (hΘ : IsCompact Θ) {d K : ℕ} {L L_θ : ℝ≥0} {R₀ M_f : ℝ}
    {Z : Set (ProblemInstance d)}
    (hZ : ∀ z ∈ Z, IsSmoothInstance L z ∧ ‖z.x0 - z.xStar‖ ≤ R₀ ∧ ‖objGrad z z.xStar‖ ≤ M_f)
    {coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ}
    (hcoeff : ∀ k < K, ∀ i : Fin (k + 1), LipschitzOnWith L_θ (fun θ ↦ coeff θ k i) Θ) :
    ∃ L_bar > 0, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z ∈ Z,
      ‖gradLifted coeff K θ₁ z - gradLifted coeff K θ₂ z‖ ≤ L_bar * ‖θ₁ - θ₂‖ := by
  let Zc : Set (CompositeInstance d) :=
    {w | ∃ (z : ProblemInstance d) (hz : z ∈ Z), w = smoothToComposite z (hZ z hz).1}
  have hZc : ∀ w ∈ Zc, IsBoundedComposite L 1 R₀ M_f 0 w := by
    rintro w ⟨z, hz, rfl⟩
    rw [isBoundedComposite_iff]
    refine ⟨(hZ z hz).1.2.2, (hZ z hz).2.1, (hZ z hz).2.2, ?_⟩
    have h0 := VariationalAnalysis.proximalOp_inner (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
      z.xStar
    simpa [smoothToComposite] using congrArg (fun u ↦ ‖z.xStar - u‖) h0 |>.le
  obtain ⟨L_bar, hLbar, hLip⟩ := algo_map_lipschitz hΘ (K := K) (η := 1) zero_lt_one hZc
    (rules := fun k ↦ StepRule.grad (fun θ ↦ coeff θ k))
    (fun k hk ↦ StepRule.isRegularOn_grad_iff.mpr (hcoeff k hk))
  refine ⟨L_bar, hLbar, fun θ₁ hθ₁ θ₂ hθ₂ z hz ↦ ?_⟩
  rw [← algoLifted_grad_eq_gradLifted coeff K θ₁ z (hZ z hz).1,
    ← algoLifted_grad_eq_gradLifted coeff K θ₂ z (hZ z hz).1]
  exact hLip θ₁ hθ₁ θ₂ hθ₂ (smoothToComposite z (hZ z hz).1) ⟨z, hz, rfl⟩

/-- **Uniform lifted norm bound for `L`-smooth multi-step gradient methods on
`ProblemInstance d`**: under compact `Θ`, `L_θ`-Lipschitz coefficient maps `coeff`, and a class
`Z` of `L`-smooth problem instances with uniformly bounded `‖z.x0 - z.xStar‖ ≤ R₀` and
`‖objGrad z z.xStar‖ ≤ M_f`, there exists `R > 0` such that `‖gradLifted coeff K θ z‖ ≤ R` for all
`θ ∈ Θ` and `z ∈ Z`. -/
theorem exists_bound_gradLifted {E_Θ : Type*} [PseudoMetricSpace E_Θ]
    {Θ : Set E_Θ} (hΘ : IsCompact Θ) {d K : ℕ} {L L_θ : ℝ≥0} {R₀ M_f : ℝ}
    {Z : Set (ProblemInstance d)}
    (hZ : ∀ z ∈ Z, IsSmoothInstance L z ∧ ‖z.x0 - z.xStar‖ ≤ R₀ ∧ ‖objGrad z z.xStar‖ ≤ M_f)
    {coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ}
    (hcoeff : ∀ k < K, ∀ i : Fin (k + 1), LipschitzOnWith L_θ (fun θ ↦ coeff θ k i) Θ) :
    ∃ R > 0, ∀ θ ∈ Θ, ∀ z ∈ Z, ‖gradLifted coeff K θ z‖ ≤ R := by
  let Zc : Set (CompositeInstance d) :=
    {w | ∃ (z : ProblemInstance d) (hz : z ∈ Z), w = smoothToComposite z (hZ z hz).1}
  have hZc : ∀ w ∈ Zc, IsBoundedComposite L 1 R₀ M_f 0 w := by
    rintro w ⟨z, hz, rfl⟩
    rw [isBoundedComposite_iff]
    refine ⟨(hZ z hz).1.2.2, (hZ z hz).2.1, (hZ z hz).2.2, ?_⟩
    have h0 := VariationalAnalysis.proximalOp_inner (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
      z.xStar
    simpa [smoothToComposite] using congrArg (fun u ↦ ‖z.xStar - u‖) h0 |>.le
  obtain ⟨R, hR, hbd⟩ := exists_bound_algoLifted hΘ (K := K) (η := 1) zero_lt_one hZc
    (rules := fun k ↦ StepRule.grad (fun θ ↦ coeff θ k))
    (fun k hk ↦ StepRule.isRegularOn_grad_iff.mpr (hcoeff k hk))
  refine ⟨R, hR, fun θ hθ z hz ↦ ?_⟩
  rw [← algoLifted_grad_eq_gradLifted coeff K θ z (hZ z hz).1]
  exact (hbd θ hθ (smoothToComposite z (hZ z hz).1) ⟨z, hz, rfl⟩).2.2

/-- **Lemma 4 specialization to time-varying gradient descent** `x^{k+1} = x^k - θ_k • ∇f(x^k)`
with step-size vector `θ ∈ Θ ⊆ EuclideanSpace ℝ (Fin K)`. -/
theorem algo_map_lipschitz_gradDescent {d K : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin K))}
    (hΘ : IsCompact Θ) {L : ℝ≥0} {R₀ M_f : ℝ} {Z : Set (ProblemInstance d)}
    (hZ : ∀ z ∈ Z, IsSmoothInstance L z ∧ ‖z.x0 - z.xStar‖ ≤ R₀ ∧ ‖objGrad z z.xStar‖ ≤ M_f) :
    ∃ L_bar > 0, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z ∈ Z,
      ‖gradLifted (gradDescentCoeff K) K θ₁ z - gradLifted (gradDescentCoeff K) K θ₂ z‖ ≤
        L_bar * ‖θ₁ - θ₂‖ := by
  refine algo_map_lipschitz_grad hΘ (L_θ := 1) hZ fun k hk i ↦ ?_
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun θ₁ _ θ₂ _ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  by_cases hi : i.1 = k
  · simp only [gradDescentCoeff, hk, hi, ↓reduceDIte, ↓reduceIte]
    rw [show -θ₁.ofLp ⟨k, hk⟩ - -θ₂.ofLp ⟨k, hk⟩ = -(θ₁.ofLp ⟨k, hk⟩ - θ₂.ofLp ⟨k, hk⟩) by ring,
      abs_neg]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) ⟨k, hk⟩
  · simp [gradDescentCoeff, hk, hi]

/-- Pure proximal recursion `x^{k+1} = prox_{τ_k(θ) z.obj}(x^k)` for `K` steps on a
`ProblemInstance d`. -/
noncomputable def proxIter {E_Θ : Type*} {d K : ℕ} (τ : Fin K → E_Θ → ℝ≥0)
    (θ : E_Θ) (z : ProblemInstance d) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => z.x0
  | k + 1 =>
      if h : k < K then
        VariationalAnalysis.proximalOp z.obj (τ ⟨k, h⟩ θ) (proxIter τ θ z k)
      else
        proxIter τ θ z k

theorem proxIter_def {E_Θ : Type*} {d K : ℕ} (τ : Fin K → E_Θ → ℝ≥0)
    (θ : E_Θ) (z : ProblemInstance d) (k : ℕ) :
    proxIter τ θ z k =
      match k with
      | 0 => z.x0
      | m + 1 =>
          if h : m < K then
            VariationalAnalysis.proximalOp z.obj (τ ⟨m, h⟩ θ) (proxIter τ θ z m)
          else
            proxIter τ θ z m := by cases k <;> rfl

@[simp, grind =]
theorem proxIter_zero {E_Θ : Type*} {d K : ℕ} (τ : Fin K → E_Θ → ℝ≥0)
    (θ : E_Θ) (z : ProblemInstance d) : proxIter τ θ z 0 = z.x0 := by rfl

@[simp, grind =]
theorem proxIter_succ_of_lt {E_Θ : Type*} {d K : ℕ} (τ : Fin K → E_Θ → ℝ≥0)
    (θ : E_Θ) (z : ProblemInstance d) {k : ℕ} (hk : k < K) :
    proxIter τ θ z (k + 1) =
      VariationalAnalysis.proximalOp z.obj (τ ⟨k, hk⟩ θ) (proxIter τ θ z k) := by
  simp [proxIter, hk]

/-- Any positive proximal schedule `τ : ℕ → E_Θ → ℝ≥0` yields a first-order algorithm
(`IsFirstOrderAlg`) for the shifted iterate sequence `k ↦ x^{k+1}`. -/
theorem isFirstOrderAlg_proxIter_succ {E_Θ : Type*} {d : ℕ} (τ : ℕ → E_Θ → ℝ≥0)
    (hτ : ∀ k θ, 0 < τ k θ) :
    let u : E_Θ → ProblemInstance d → ℕ → EuclideanSpace ℝ (Fin d) :=
      fun θ z ↦ Nat.rec z.x0 fun k xPrev ↦ VariationalAnalysis.proximalOp z.obj (τ k θ) xPrev
    IsFirstOrderAlg (fun θ z k ↦ u θ z (k + 1)) := by
  intro u θ z
  let g : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ (τ k θ : ℝ)⁻¹ • (u θ z k - u θ z (k + 1))
  refine ⟨g, fun i ↦ VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    z.isProper z.convexEpi z.lsc (hτ i θ) (u θ z i), fun k ↦ ?_⟩
  induction k with
  | zero =>
    have h0 := proximalOp_sub_mem_span_subdifferential z (hτ 0 θ) (xPrev := u θ z 0) (S := ∅)
      (by simp [u])
    have himg : Set.image g {i | i ≤ 0} = insert (g 0) ∅ := by ext v; simp
    rw [himg]; exact h0.2
  | succ k ih =>
    have hstep := proximalOp_sub_mem_span_subdifferential z (hτ (k + 1) θ)
      (xPrev := u θ z (k + 1)) (S := Set.image g {i | i ≤ k}) ih
    have hs : ({i : ℕ | i ≤ k + 1} : Set ℕ) = insert (k + 1) {i | i ≤ k} := by
      ext i; simp [Nat.le_succ_iff, or_comm]
    rw [hs, Set.image_insert_eq]; exact hstep.2

/-- Lifted representation of `K` proximal steps starting from `(x^0, g^0)` with proximal
subgradients `g^{j+1} = (τ j θ)⁻¹ • (x^j - x^{j+1})`. -/
noncomputable def proxLifted {E_Θ : Type*} {d K : ℕ} (τ : Fin K → E_Θ → ℝ≥0)
    (g0 : ProblemInstance d → EuclideanSpace ℝ (Fin d)) (θ : E_Θ) (z : ProblemInstance d) :
    LiftedSpace K :=
  liftedRep z
    (fun k : Fin (K + 1) ↦ proxIter τ θ z k.1)
    (Fin.cases (g0 z) fun j : Fin K ↦
      (τ j θ : ℝ)⁻¹ • (proxIter τ θ z j.1 - proxIter τ θ z (j.1 + 1)))

theorem proxLifted_def {E_Θ : Type*} {d K : ℕ} (τ : Fin K → E_Θ → ℝ≥0)
    (g0 : ProblemInstance d → EuclideanSpace ℝ (Fin d)) (θ : E_Θ) (z : ProblemInstance d) :
    proxLifted τ g0 θ z =
      liftedRep z
        (fun k : Fin (K + 1) ↦ proxIter τ θ z k.1)
        (Fin.cases (g0 z) fun j : Fin K ↦
          (τ j θ : ℝ)⁻¹ • (proxIter τ θ z j.1 - proxIter τ θ z (j.1 + 1))) := by rfl

/-- Shifted lifted representation of `K + 1` proximal iterates `x^1, ..., x^{K+1}` and their
exact proximal subgradients `g^{k} = (τ k θ)⁻¹ • (x^k - x^{k+1}) ∈ ∂z.obj(x^{k+1})`. -/
noncomputable def proxShiftedLifted {E_Θ : Type*} {d K : ℕ} (τ : Fin (K + 1) → E_Θ → ℝ≥0)
    (θ : E_Θ) (z : ProblemInstance d) : LiftedSpace K :=
  liftedRep z
    (fun k : Fin (K + 1) ↦ proxIter τ θ z (k.1 + 1))
    (fun k : Fin (K + 1) ↦
      (τ k θ : ℝ)⁻¹ • (proxIter τ θ z k.1 - proxIter τ θ z (k.1 + 1)))

theorem proxShiftedLifted_def {E_Θ : Type*} {d K : ℕ} (τ : Fin (K + 1) → E_Θ → ℝ≥0)
    (θ : E_Θ) (z : ProblemInstance d) :
    proxShiftedLifted τ θ z =
      liftedRep z
        (fun k : Fin (K + 1) ↦ proxIter τ θ z (k.1 + 1))
        (fun k : Fin (K + 1) ↦
          (τ k θ : ℝ)⁻¹ • (proxIter τ θ z k.1 - proxIter τ θ z (k.1 + 1))) := by rfl

private noncomputable def proxToComposite {d : ℕ} (z : ProblemInstance d) :
    CompositeInstance d where
  f _ := 0
  grad_f _ := 0
  g := z.obj
  x0 := z.x0
  xStar := z.xStar
  hasGrad_f _ := hasGradientAt_const _ _
  convex_f := convexOn_const 0 convex_univ
  isProper_g := z.isProper
  convexEpi_g := z.convexEpi
  lsc_g := z.lsc
  isMin := by simpa using z.isMin

private lemma iterSeq_prox_eq_proxIter {E_Θ : Type*} {d K : ℕ}
    (τ : Fin K → E_Θ → ℝ≥0) (θ : E_Θ) (z : ProblemInstance d) :
    let rules : (k : ℕ) → StepRule E_Θ k := fun k ↦
      if h : k < K then StepRule.prox (τ ⟨k, h⟩) else StepRule.prox (fun _ ↦ 1)
    ∀ m ≤ K, iterSeq rules θ (proxToComposite z) m = proxIter τ θ z m := by
  intro rules m
  induction m with
  | zero => intro _; rw [iterSeq_zero, proxIter_zero]; rfl
  | succ m ih =>
    intro hm
    have hlt : m < K := Nat.lt_of_succ_le hm
    rw [iterSeq_succ, proxIter_succ_of_lt τ θ z hlt]
    have hrm : rules m = StepRule.prox (τ ⟨m, hlt⟩) := by simp [rules, hlt]
    rw [hrm, ih (Nat.le_of_lt hlt)]; rfl

/-- **Lemma 4 for pure proximal methods with initial subgradient `(x⁰, g⁰)`**: for compact `Θ`,
positive `L_θ`-Lipschitz step sizes `τ : Fin K → E_Θ → ℝ≥0`, reference step `η > 0`, and a class
`Z` of `ProblemInstance d` with uniformly bounded `‖z.x0 - z.xStar‖ ≤ R₀`, `‖g0 z‖ ≤ M_0`, and
`‖z.xStar - proximalOp z.obj η z.xStar‖ ≤ M_g`, `θ ↦ proxLifted τ g0 θ z` is uniformly Lipschitz
in `LiftedSpace K`. -/
theorem algo_map_lipschitz_prox {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    {Θ : Set E_Θ} (hΘ : IsCompact Θ) {d K : ℕ} {L_θ η : ℝ≥0} (hη : 0 < η) {R₀ M_0 M_g : ℝ}
    {Z : Set (ProblemInstance d)} {g0 : ProblemInstance d → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ z ∈ Z, ‖z.x0 - z.xStar‖ ≤ R₀ ∧ ‖g0 z‖ ≤ M_0 ∧
      ‖z.xStar - VariationalAnalysis.proximalOp z.obj η z.xStar‖ ≤ M_g)
    {τ : Fin K → E_Θ → ℝ≥0} (hτ_lip : ∀ k, LipschitzOnWith L_θ (τ k) Θ)
    (hτ_pos : ∀ k, ∀ θ ∈ Θ, 0 < τ k θ) :
    ∃ L_bar > 0, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z ∈ Z,
      ‖proxLifted τ g0 θ₁ z - proxLifted τ g0 θ₂ z‖ ≤ L_bar * ‖θ₁ - θ₂‖ := by
  let rules : (k : ℕ) → StepRule E_Θ k := fun k ↦
    if h : k < K then StepRule.prox (τ ⟨k, h⟩) else StepRule.prox (fun _ ↦ 1)
  have hS : ∀ z ∈ Z, IsBoundedComposite 0 η R₀ 0 M_g (proxToComposite z) := fun z hz ↦
    isBoundedComposite_iff.mpr ⟨LipschitzWith.const _, (hZ z hz).1, by simp [proxToComposite],
      (hZ z hz).2.2⟩
  have hreg : ∀ k < K, (rules k).IsRegularOn L_θ Θ := fun k hk ↦ by
    simp only [rules, hk, ↓reduceDIte, StepRule.isRegularOn_prox_iff]
    exact ⟨hτ_lip ⟨k, hk⟩, hτ_pos ⟨k, hk⟩⟩
  obtain ⟨L_bar, hLbar, hLip⟩ := exists_lip_lifted_of_composite hΘ hη (K := K) (M_0 := M_0)
    proxToComposite hS hreg g0 (fun z hz ↦ (hZ z hz).2.1) (fun z ↦ (z.obj z.x0).toReal - z.fStar)
  refine ⟨L_bar, hLbar, fun θ₁ hθ₁ θ₂ hθ₂ z hz ↦ ?_⟩
  have heq : ∀ θ, proxLifted τ g0 θ z =
      WithLp.toLp 2 (gramMatrix (stackCols ((proxToComposite z).x0 - (proxToComposite z).xStar)
          (Fin.cases (g0 z) fun j : Fin K ↦ subgradSeq rules K θ (proxToComposite z) j.succ)),
        WithLp.toLp 2 (Fin.cases ((z.obj z.x0).toReal - z.fStar) fun j : Fin K ↦
          (compValVec rules K θ (proxToComposite z)).ofLp j.succ)) := fun θ ↦ by
    apply liftedSpace_ext
    · rw [proxLifted_def, liftedRep_fst]
      congr 2; funext k
      refine Fin.cases rfl (fun j ↦ ?_) k
      simp only [Fin.cases_succ, subgradSeq_succ, rules, j.2, ↓reduceDIte]
      rw [iterSeq_prox_eq_proxIter τ θ z j.1 (Nat.le_of_lt j.2),
        iterSeq_prox_eq_proxIter τ θ z (j.1 + 1) j.2]
    · rw [proxLifted_def, liftedRep_snd]
      ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [funcValVec_apply, Fin.val_zero, proxIter_zero]; rfl
      · change (z.obj (proxIter τ θ z (j.1 + 1))).toReal - z.fStar =
          (compValVec rules K θ (proxToComposite z)).ofLp j.succ
        rw [compValVec_apply_succ]
        have hrj : rules j.1 = StepRule.prox (τ j) := by simp [rules, j.2]
        rw [hrj, ← iterSeq_prox_eq_proxIter τ θ z (j.1 + 1) j.2, ProblemInstance.fStar_def]
        rfl
  rw [heq θ₁, heq θ₂]
  exact hLip θ₁ hθ₁ θ₂ hθ₂ z hz

/-- **Lemma 4 for shifted proximal methods (`x¹,...,x^{K+1}` without initial subgradient `g⁰`)**:
for compact `Θ`, positive `L_θ`-Lipschitz step sizes `τ : Fin (K + 1) → E_Θ → ℝ≥0`, reference
step `η > 0`, and `Z` with uniformly bounded `‖z.x0 - z.xStar‖ ≤ R₀` and
`‖z.xStar - proximalOp z.obj η z.xStar‖ ≤ M_g`, `θ ↦ proxShiftedLifted τ θ z` is uniformly
Lipschitz in `LiftedSpace K`. -/
theorem algo_map_lipschitz_prox_shifted {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    {Θ : Set E_Θ} (hΘ : IsCompact Θ) {d K : ℕ} {L_θ η : ℝ≥0} (hη : 0 < η) {R₀ M_g : ℝ}
    {Z : Set (ProblemInstance d)}
    (hZ : ∀ z ∈ Z, ‖z.x0 - z.xStar‖ ≤ R₀ ∧
      ‖z.xStar - VariationalAnalysis.proximalOp z.obj η z.xStar‖ ≤ M_g)
    {τ : Fin (K + 1) → E_Θ → ℝ≥0} (hτ_lip : ∀ k, LipschitzOnWith L_θ (τ k) Θ)
    (hτ_pos : ∀ k, ∀ θ ∈ Θ, 0 < τ k θ) :
    ∃ L_bar > 0, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z ∈ Z,
      ‖proxShiftedLifted τ θ₁ z - proxShiftedLifted τ θ₂ z‖ ≤ L_bar * ‖θ₁ - θ₂‖ := by
  obtain ⟨L_bar, hLbar, hLip⟩ := algo_map_lipschitz_prox (K := K + 1) hΘ hη
    (M_0 := 0) (g0 := fun _ ↦ 0) (fun z hz ↦ ⟨(hZ z hz).1, by simp, (hZ z hz).2⟩) hτ_lip hτ_pos
  refine ⟨L_bar, hLbar, fun θ₁ hθ₁ θ₂ hθ₂ z hz ↦ ?_⟩
  let ξS := proxShiftedLifted τ θ₁ z - proxShiftedLifted τ θ₂ z
  let ξP := proxLifted τ (fun _ ↦ 0) θ₁ z - proxLifted τ (fun _ ↦ 0) θ₂ z
  have hle : ‖ξS‖ ≤ ‖ξP‖ := by
    have hsq : ‖ξS‖ ^ 2 ≤ ‖ξP‖ ^ 2 := by
      rw [liftedSpace_norm_sq_eq, liftedSpace_norm_sq_eq]
      refine add_le_add ?_ ?_
      · rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
        let emb : Fin (K + 2) ↪ Fin (K + 3) :=
          ⟨Fin.cases 0 fun k ↦ k.succ.succ, fun a b hab ↦ by
            cases a using Fin.cases with
            | zero => cases b using Fin.cases with
              | zero => rfl
              | succ b' =>
                simp only [Fin.cases_zero, Fin.cases_succ] at hab
                exact absurd hab.symm (Fin.succ_ne_zero _)
            | succ a' => cases b using Fin.cases with
              | zero =>
                simp only [Fin.cases_zero, Fin.cases_succ] at hab
                exact absurd hab (Fin.succ_ne_zero _)
              | succ b' =>
                simp only [Fin.cases_succ] at hab
                exact congrArg Fin.succ (Fin.succ_injective _ (Fin.succ_injective _ hab))⟩
        let M : Matrix (Fin (K + 3)) (Fin (K + 3)) ℝ := ξP.fst.toMatrix
        have hentry : ∀ i j : Fin (K + 2),
            (ξS.fst.toMatrix i j) ^ 2 = (M (emb i) (emb j)) ^ 2 := by
          intro i j
          let gS : E_Θ → Fin (K + 1) → EuclideanSpace ℝ (Fin d) := fun θ k ↦
            (τ k θ : ℝ)⁻¹ • (proxIter τ θ z k.1 - proxIter τ θ z (k.1 + 1))
          let gP : E_Θ → Fin (K + 2) → EuclideanSpace ℝ (Fin d) := fun θ ↦ Fin.cases 0 (gS θ)
          have hcol : ∀ θ (r : Fin (K + 2)),
              (Fin.cases (z.x0 - z.xStar) (gS θ) : Fin (K + 2) → _) r =
              (Fin.cases (z.x0 - z.xStar) (gP θ) : Fin (K + 3) → _) (emb r) := by
            intro θ r; cases r using Fin.cases <;> rfl
          change ((gramMatrix (stackCols (z.x0 - z.xStar) (gS θ₁)) -
              gramMatrix (stackCols (z.x0 - z.xStar) (gS θ₂))).toMatrix i j) ^ 2 =
            ((gramMatrix (stackCols (z.x0 - z.xStar) (gP θ₁)) -
              gramMatrix (stackCols (z.x0 - z.xStar) (gP θ₂))).toMatrix (emb i) (emb j)) ^ 2
          rw [map_sub, map_sub, Matrix.sub_apply, Matrix.sub_apply, stackCols_col_inner,
            stackCols_col_inner, stackCols_col_inner, stackCols_col_inner,
            hcol θ₁ i, hcol θ₁ j, hcol θ₂ i, hcol θ₂ j]
        calc ∑ i : Fin (K + 2), ∑ j : Fin (K + 2), (ξS.fst.toMatrix i j) ^ 2
            = ∑ i : Fin (K + 2), ∑ j : Fin (K + 2), (M (emb i) (emb j)) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hentry i j
          _ ≤ ∑ i : Fin (K + 2), ∑ j' : Fin (K + 3), (M (emb i) j') ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [← Finset.sum_map Finset.univ emb (fun j' ↦ (M (emb i) j') ^ 2)]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ ≤ ∑ i' : Fin (K + 3), ∑ j' : Fin (K + 3), (M i' j') ^ 2 := by
              rw [← Finset.sum_map Finset.univ emb (fun i' ↦ ∑ j' : Fin (K + 3), (M i' j') ^ 2)]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have htail : ∀ k : Fin (K + 1), ‖ξS.snd.ofLp k‖ ^ 2 = ‖ξP.snd.ofLp k.succ‖ ^ 2 :=
          fun _ ↦ rfl
        simp_rw [htail]
        rw [Fin.sum_univ_succ (n := K + 1)]
        linarith [sq_nonneg ‖ξP.snd.ofLp 0‖]
    nlinarith [norm_nonneg ξS, norm_nonneg ξP]
  exact hle.trans (hLip θ₁ hθ₁ θ₂ hθ₂ z hz)

end SmoothAndProxSpecializations

/-! ### 5. Remark 2 bounds, source typo counterexample, and intended-domain non-vacuity witness -/

section Remark2AndWitnesses

/-- **Remark 2 (gradient bound at a stationary point `x_f_star`)**: if `grad_f` is `L`-Lipschitz
and `grad_f x_f_star = 0`, then `‖grad_f xStar‖ ≤ L * ‖xStar - x_f_star‖`. -/
theorem remark_grad_norm_le_of_hasGradientAt_zero {H : Type*} [NormedAddCommGroup H]
    {grad_f : H → H} {L : ℝ≥0}
    (hLip : LipschitzWith L grad_f) {xStar x_f_star : H} (hzero : grad_f x_f_star = 0) :
    ‖grad_f xStar‖ ≤ (L : ℝ) * ‖xStar - x_f_star‖ := by
  have hd := hLip.dist_le_mul xStar x_f_star
  rwa [dist_eq_norm, dist_eq_norm, hzero, sub_zero] at hd

/-- **Remark 2 (gradient bound at a global minimizer `x_f_star` of smooth `f`)**: if `f` has
`L`-Lipschitz gradient `grad_f` and `IsMinOn f Set.univ x_f_star`, then
`‖grad_f xStar‖ ≤ L * ‖xStar - x_f_star‖`. -/
theorem remark_grad_norm_le_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {grad_f : H → H} {L : ℝ≥0}
    (hf : ∀ x, HasGradientAt f (grad_f x) x) (hLip : LipschitzWith L grad_f)
    {xStar x_f_star : H} (hmin : IsMinOn f Set.univ x_f_star) :
    ‖grad_f xStar‖ ≤ (L : ℝ) * ‖xStar - x_f_star‖ := by
  have hfd_zero : InnerProductSpace.toDual ℝ H (grad_f x_f_star) = 0 :=
    (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero (hf x_f_star).hasFDerivAt
  exact remark_grad_norm_le_of_hasGradientAt_zero hLip
    ((InnerProductSpace.toDual ℝ H).map_eq_zero_iff.mp hfd_zero)

/-- **Remark 2 (repaired proximal residual bound at a global minimizer `x_g_star` of `g`)**:
for proper, convex-epigraph, lower semicontinuous `g`, `0 < η`, and `IsMinOn g Set.univ x_g_star`,
`‖xStar - VariationalAnalysis.proximalOp g η xStar‖ ≤ ‖xStar - x_g_star‖`. -/
theorem remark_sub_proximalOp_norm_le_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2}) (hlsc : LowerSemicontinuous g)
    {η : ℝ≥0} (hη : 0 < η) {xStar x_g_star : H} (hmin : IsMinOn g Set.univ x_g_star) :
    ‖xStar - VariationalAnalysis.proximalOp g η xStar‖ ≤ ‖xStar - x_g_star‖ := by
  have hfix : VariationalAnalysis.proximalOp g η x_g_star = x_g_star :=
    (VariationalAnalysis.proximalOp_eq_self_iff_isMinOn hg hconv hlsc hη).mpr hmin
  have hlip := (VariationalAnalysis.isFirmlyNonexpansive_id_sub_proximalOp hg hconv hlsc
    hη).lipschitzWith_one.dist_le_mul xStar x_g_star
  rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, hfix, sub_self, sub_zero] at hlip

/-- **Remark 2 (composite boundedness from component minimizers)**: if `w : CompositeInstance d`
has `L`-Lipschitz gradient `w.grad_f`, `‖w.x0 - w.xStar‖ ≤ R₀`, global minimizer `x_f_star` of `w.f`
with `‖w.xStar - x_f_star‖ ≤ R_f`, and global minimizer `x_g_star` of `w.g` with
`‖w.xStar - x_g_star‖ ≤ R_g`, then `IsBoundedComposite L η R₀ ((L : ℝ) * R_f) R_g w` holds for any
`η > 0`. -/
theorem isBoundedComposite_of_isMinOn {d : ℕ} (w : CompositeInstance d) {L : ℝ≥0}
    (hLip : LipschitzWith L w.grad_f) {R₀ : ℝ} (hR0 : ‖w.x0 - w.xStar‖ ≤ R₀)
    {x_f_star : EuclideanSpace ℝ (Fin d)} (hf_min : IsMinOn w.f Set.univ x_f_star)
    {R_f : ℝ} (hRf : ‖w.xStar - x_f_star‖ ≤ R_f)
    {η : ℝ≥0} (hη : 0 < η)
    {x_g_star : EuclideanSpace ℝ (Fin d)} (hg_min : IsMinOn w.g Set.univ x_g_star)
    {R_g : ℝ} (hRg : ‖w.xStar - x_g_star‖ ≤ R_g) :
    IsBoundedComposite L η R₀ ((L : ℝ) * R_f) R_g w :=
  isBoundedComposite_iff.mpr
    ⟨hLip, hR0,
      (remark_grad_norm_le_of_isMinOn w.hasGrad_f hLip hf_min).trans
        (mul_le_mul_of_nonneg_left hRf L.coe_nonneg),
      (remark_sub_proximalOp_norm_le_of_isMinOn w.isProper_g w.convexEpi_g w.lsc_g hη
        hg_min).trans hRg⟩

private lemma proximalOp_shift_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : H) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    VariationalAnalysis.proximalOp (fun z : H ↦ ((‖z - a‖ ^ 2 / 2 : ℝ) : EReal)) τ x =
      (1 + (τ : ℝ))⁻¹ • (x + (τ : ℝ) • a) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hden : (0 : ℝ) < 1 + (τ : ℝ) := by positivity
  set p : H := (1 + (τ : ℝ))⁻¹ • (x + (τ : ℝ) • a)
  have hconv : Convex ℝ {q : H × ℝ | ((‖q.1 - a‖ ^ 2 / 2 : ℝ) : EReal) ≤ q.2} := by
    have hc : ConvexOn ℝ Set.univ (fun z : H ↦ ‖z - a‖ ^ 2 / 2) := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ s t hs ht hst ↦ ?_⟩
      have hsub : (s • z₁ + t • z₂) - a = s • (z₁ - a) + t • (z₂ - a) :=
        calc (s • z₁ + t • z₂) - a = (s • z₁ + t • z₂) - (s + t) • a := by rw [hst, one_smul]
          _ = s • (z₁ - a) + t • (z₂ - a) := by module
      have hnorm : ‖(s • z₁ + t • z₂) - a‖ ≤ s * ‖z₁ - a‖ + t * ‖z₂ - a‖ := by
        rw [hsub]
        exact (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
      have hsq : ‖(s • z₁ + t • z₂) - a‖ ^ 2 ≤ s * ‖z₁ - a‖ ^ 2 + t * ‖z₂ - a‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
          (by nlinarith [sq_nonneg (‖z₁ - a‖ - ‖z₂ - a‖), mul_nonneg hs ht])
      simp only [smul_eq_mul]; linarith
    convert hc.convex_epigraph using 1; ext ⟨z, r⟩; simp [EReal.coe_le_coe_iff]
  have hsub_pa : p - a ∈ TauCeti.subdifferential (innerₗ H)
      (fun z : H ↦ ((‖z - a‖ ^ 2 / 2 : ℝ) : EReal)) p := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun z : H ↦ ‖z - a‖ ^ 2 / 2)]
    intro y; rw [innerₗ_apply_apply]
    have hid : ‖y - a‖ ^ 2 = ‖p - a‖ ^ 2 + 2 * ⟪y - p, p - a⟫_ℝ + ‖y - p‖ ^ 2 := by
      rw [show y - a = (y - p) + (p - a) by abel, norm_add_sq_real]; ring
    linarith [sq_nonneg ‖y - p‖]
  have heq : (τ : ℝ)⁻¹ • (x - p) = p - a := by
    have h1 : x - p = (τ : ℝ) • (p - a) := by
      have hp_mul : (1 + (τ : ℝ)) • p = x + (τ : ℝ) • a := by
        dsimp only [p]; rw [smul_smul, mul_inv_cancel₀ hden.ne', one_smul]
      rw [add_smul, one_smul] at hp_mul
      rw [smul_sub]
      calc x - p = (x + (τ : ℝ) • a) - (τ : ℝ) • a - p := by abel
        _ = (p + (τ : ℝ) • p) - (τ : ℝ) • a - p := by rw [← hp_mul]
        _ = (τ : ℝ) • p - (τ : ℝ) • a := by abel
    rw [h1, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
  have hmem := VariationalAnalysis.mem_moreauYosidaResolvent_of_mem_subdifferential hτ
    (heq ▸ hsub_pa)
  have hsubsing := VariationalAnalysis.subsingleton_moreauYosidaResolvent
    (φ := fun z : H ↦ ((‖z - a‖ ^ 2 / 2 : ℝ) : EReal)) hτ
    (fun _ ↦ EReal.coe_ne_bot _) hconv ⟨0, EReal.coe_ne_top _⟩ x
  refine VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton ?_
  ext y; rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ hsubsing hy hmem, fun h ↦ h ▸ hmem⟩

/-- **Counterexample to the literal typographic slip in Remark 2 (`main.tex:1926`)**:
on `EuclideanSpace ℝ (Fin 1)` with `f(x) = 2 * ‖x‖²` (`4`-smooth convex),
`g(x) = ‖x - !₂[3]‖² / 2` (proper, convex-epigraph, lsc), genuine composite global minimizer
`xStar = !₂[3 / 5] ∈ argmin_x (f + g)`, `x_f_star = x_g_star = 0`, and `η = 1`, all standing
paper hypotheses hold and `IsMinOn fE Set.univ x_f_star` and `IsMinOn fE Set.univ x_g_star` hold
(matching the printed `x_g^\star ∈ argmin_x f(x)`), while
`‖xStar - proximalOp g 1 xStar‖ = 6 / 5 > 3 / 5 = ‖xStar - x_g_star‖`. -/
theorem counterexample_remark_prox_minimizer_typo :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * ‖x‖ ^ 2
    let fE : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (f x : EReal)
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((‖x - !₂[(3 : ℝ)]‖ ^ 2 / 2 : ℝ) : EReal)
    let xStar : EuclideanSpace ℝ (Fin 1) := !₂[(3 / 5 : ℝ)]
    let x_f_star : EuclideanSpace ℝ (Fin 1) := 0
    let x_g_star : EuclideanSpace ℝ (Fin 1) := 0
    (∀ x, HasGradientAt f ((4 : ℝ) • x) x) ∧
      LipschitzWith 4 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (4 : ℝ) • x) ∧
      ConvexOn ℝ Set.univ f ∧
      VariationalAnalysis.IsProperPotential fE ∧
      VariationalAnalysis.IsProperPotential g ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ | g q.1 ≤ q.2} ∧
      LowerSemicontinuous g ∧
      IsMinOn (fun x ↦ fE x + g x) Set.univ xStar ∧
      IsMinOn fE Set.univ x_f_star ∧
      IsMinOn fE Set.univ x_g_star ∧
      ‖xStar - x_g_star‖ = 3 / 5 ∧
      ‖xStar - VariationalAnalysis.proximalOp g 1 xStar‖ = 6 / 5 ∧
      ‖xStar - x_g_star‖ < ‖xStar - VariationalAnalysis.proximalOp g 1 xStar‖ := by
  intro f fE g xStar x_f_star x_g_star
  have hhasGrad : ∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt f ((4 : ℝ) • x) x := fun x ↦ by
    have h0 := TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 1)) x
    have hf : f = fun y ↦ 2 * ‖y - 0‖ ^ 2 := by ext y; simp [f]
    rw [hf, hasGradientAt_iff_hasFDerivAt]
    convert (h0.hasFDerivAt).const_mul (2 : ℝ) using 1
    ext v; simp; ring
  have hLip : LipschitzWith 4 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (4 : ℝ) • x) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have hconv_f : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
        (by nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb])
    simp only [f, smul_eq_mul]; linarith
  have hconv_epi_g : Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ | g q.1 ≤ q.2} := by
    have hc : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z -
      !₂[(3 : ℝ)]‖ ^ 2 / 2) := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ s t hs ht hst ↦ ?_⟩
      have hsub : (s • z₁ + t • z₂) - (!₂[(3 : ℝ)]) =
          s • (z₁ - !₂[(3 : ℝ)]) + t • (z₂ - !₂[(3 : ℝ)]) :=
        calc (s • z₁ + t • z₂) - (!₂[(3 : ℝ)])
            = (s • z₁ + t • z₂) - (s + t) • !₂[(3 : ℝ)] := by rw [hst, one_smul]
          _ = s • (z₁ - !₂[(3 : ℝ)]) + t • (z₂ - !₂[(3 : ℝ)]) := by module
      have hnorm : ‖(s • z₁ + t • z₂) - !₂[(3 : ℝ)]‖ ≤
          s * ‖z₁ - !₂[(3 : ℝ)]‖ + t * ‖z₂ - !₂[(3 : ℝ)]‖ := by
        rw [hsub]
        exact (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
      have hsq : ‖(s • z₁ + t • z₂) - !₂[(3 : ℝ)]‖ ^ 2 ≤
          s * ‖z₁ - !₂[(3 : ℝ)]‖ ^ 2 + t * ‖z₂ - !₂[(3 : ℝ)]‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
          (by nlinarith [sq_nonneg (‖z₁ - !₂[(3 : ℝ)]‖ - ‖z₂ - !₂[(3 : ℝ)]‖), mul_nonneg hs ht])
      simp only [smul_eq_mul]; linarith
    convert hc.convex_epigraph using 1; ext ⟨z, r⟩; simp [g, EReal.coe_le_coe_iff]
  have hlsc_g : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp (by fun_prop :
      Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - !₂[(3 : ℝ)]‖ ^ 2 / 2)).lowerSemicontinuous
  have hmin_comp : IsMinOn (fun x ↦ fE x + g x) Set.univ xStar := by
    rw [isMinOn_univ_iff]; intro x
    simp only [fE, f, g, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hnorm_x : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have hnorm_x3 : ‖x - !₂[(3 : ℝ)]‖ ^ 2 = (x.ofLp 0 - 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      simp
    have hnorm_xs : ‖xStar‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      simp [xStar]
    have hnorm_xs3 : ‖xStar - !₂[(3 : ℝ)]‖ ^ 2 = (3 / 5 - 3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      simp [xStar]
    rw [hnorm_x, hnorm_x3, hnorm_xs, hnorm_xs3]
    nlinarith [sq_nonneg (x.ofLp 0 - 3 / 5)]
  have hmin_f : IsMinOn fE Set.univ 0 := by
    rw [isMinOn_univ_iff]; intro x
    simp only [fE, f, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, EReal.coe_nonneg]
    positivity
  have hprox : VariationalAnalysis.proximalOp g 1 xStar = !₂[(9 / 5 : ℝ)] := by
    have hp := proximalOp_shift_half_norm_sq
      (!₂[(3 : ℝ)] : EuclideanSpace ℝ (Fin 1)) zero_lt_one xStar
    change VariationalAnalysis.proximalOp g 1 xStar = _ at hp
    rw [hp]; ext i; fin_cases i; simp [xStar]; norm_num
  have hnorm_prox :
      ‖xStar - VariationalAnalysis.proximalOp g 1 xStar‖ = 6 / 5 := by
    rw [hprox, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    simp [xStar]; norm_num
  have hnorm_xg : ‖xStar - x_g_star‖ = 3 / 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    simp [xStar, x_g_star]; norm_num
  refine ⟨hhasGrad, hLip, hconv_f, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, hconv_epi_g, hlsc_g,
    hmin_comp, hmin_f, hmin_f, hnorm_xg, hnorm_prox, ?_⟩
  rw [hnorm_xg, hnorm_prox]; norm_num

/-- **Intended-domain non-vacuity witness for Lemma 4 (`d = 2, K = 2`)**: concrete
`2`-dimensional composite convex problem `f(x) = g(x) = ‖x‖² / 2` with compact parameter interval
`Θ = Set.Icc (1 / 4 : ℝ) (3 / 4)` and a 2-step alternating gradient–proximal schedule satisfying
all hypotheses and conclusion of `algo_map_lipschitz` with nontrivial variation across `Θ`. -/
theorem exists_nontrivial_algo_map_lipschitz_fin_two :
    let Θ : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4)
    let rules : (k : ℕ) → StepRule ℝ k := fun k ↦
      if k = 0 then StepRule.grad (fun θ _ ↦ -θ)
      else StepRule.prox (fun θ ↦ Real.toNNReal θ)
    ∃ (Z : Set (CompositeInstance 2)) (L_bar : ℝ),
      Z.Nonempty ∧ 0 < L_bar ∧
      (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ w ∈ Z,
        ‖algoLifted rules 2 θ₁ w - algoLifted rules 2 θ₂ w‖ ≤ L_bar * ‖θ₁ - θ₂‖) ∧
      ∃ w ∈ Z, algoLifted rules 2 (1 / 4) w ≠ algoLifted rules 2 (3 / 4) w := by
  intro Θ rules
  have hΘ_compact : IsCompact Θ := isCompact_Icc
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hhasGrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) x x := fun x ↦ by
    have h0 := TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
    have hf : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) =
        fun y ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 := by ext y; simp [div_eq_inv_mul]
    rw [hf, hasGradientAt_iff_hasFDerivAt]
    convert (h0.hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
    ext v; simp
  have hconv_half : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
        (by nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb])
    simp only [smul_eq_mul]; linarith
  let w0 : CompositeInstance 2 :=
    { f := fun y ↦ ‖y‖ ^ 2 / 2
      grad_f := id
      g := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
      x0 := e1
      xStar := 0
      hasGrad_f := hhasGrad
      convex_f := hconv_half
      isProper_g := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      convexEpi_g := by
        convert hconv_half.convex_epigraph using 1; ext ⟨y, r⟩; simp [EReal.coe_le_coe_iff]
      lsc_g := (continuous_coe_real_ereal.comp (by fun_prop :
        Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2)).lowerSemicontinuous
      isMin := by
        rw [isMinOn_univ_iff]; intro y
        simp only [norm_zero, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero,
          ← EReal.coe_add, EReal.coe_nonneg]
        positivity }
  have hZ : ∀ w ∈ ({w0} : Set (CompositeInstance 2)), IsBoundedComposite 1 1 1 0 0 w := by
    rintro w rfl
    rw [isBoundedComposite_iff]
    refine ⟨LipschitzWith.id, ?_, by simp [w0], ?_⟩
    · simp only [w0, sub_zero, e1, EuclideanSpace.norm_eq]; norm_num [Fin.sum_univ_two]
    · have hp := proximalOp_shift_half_norm_sq (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one 0
      simp only [sub_zero, smul_zero, add_zero] at hp
      simp [w0, hp]
  have hreg : ∀ k < 2, (rules k).IsRegularOn 1 Θ := fun k _ ↦ by
    by_cases hk0 : k = 0
    · simp only [rules, hk0, ↓reduceIte, StepRule.isRegularOn_grad_iff]
      intro _; refine lipschitzOnWith_iff_dist_le_mul.mpr fun θ₁ _ θ₂ _ ↦ by simp [Real.dist_eq]
    · simp only [rules, hk0, ↓reduceIte, StepRule.isRegularOn_prox_iff]
      refine ⟨lipschitzOnWith_iff_dist_le_mul.mpr fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_,
        fun θ hθ ↦ Real.toNNReal_pos.2 (by linarith [hθ.1])⟩
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (by linarith [hθ₁.1]),
        Real.coe_toNNReal _ (by linarith [hθ₂.1]), NNReal.coe_one, one_mul, Real.dist_eq]
  obtain ⟨L_bar, hLbar, hLip⟩ := algo_map_lipschitz hΘ_compact (K := 2) (η := 1) zero_lt_one hZ hreg
  refine ⟨{w0}, L_bar, Set.singleton_nonempty w0, hLbar, hLip, w0, rfl, ?_⟩
  intro heq
  have h1 := congrArg (fun ξ : LiftedSpace 2 ↦ ξ.snd.ofLp (0 : Fin 2).succ) heq
  rw [algoLifted_snd, algoLifted_snd, compValVec_apply_succ, compValVec_apply_succ] at h1
  have hr0 : rules 0 = StepRule.grad (fun θ _ ↦ -θ) := by simp [rules]
  simp only [Fin.val_zero, hr0] at h1
  have hx1 : ∀ θ : ℝ, iterSeq rules θ w0 1 = (1 - θ) • e1 := fun θ ↦ by
    rw [iterSeq_succ, hr0]
    dsimp only
    rw [Fin.sum_univ_one, Fin.val_zero, iterSeq_zero]
    change e1 + (-θ) • e1 = (1 - θ) • e1
    module
  rw [hx1 (1 / 4), hx1 (3 / 4)] at h1
  simp only [w0, norm_smul, Real.norm_eq_abs, norm_zero, zero_pow two_ne_zero, zero_div,
    sub_zero] at h1
  have he1_norm : ‖e1‖ = 1 := by
    simp only [e1, EuclideanSpace.norm_eq]; norm_num [Fin.sum_univ_two]
  rw [he1_norm] at h1
  norm_num at h1

end Remark2AndWitnesses

end Papers.arxiv_2605_06585

end
