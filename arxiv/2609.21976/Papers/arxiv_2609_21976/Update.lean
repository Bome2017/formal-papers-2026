module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Soleymani, Georgios Piliouras,
   "Multiplicative Optimism for Constant Regret in Games", arXiv:2609.21976 (v1),
   https://arxiv.org/abs/2609.21976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21976.Defs
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Game Feedback, External Regret, Square-Root Embedding, and MORM Response

This module formalizes the finite-game feedback model, centered utilities, external regret,
canonical $\ell_2$ square-root strategy embedding, and normalized multiplicative update of
**Multiplicatively Optimistic Regret Matching** (`MORM`) under standard Lean axioms:

- **Square-root strategy embedding**: `Papers.arxiv_2609_21976.sqrtSimplex` mapping
  `Convexity.StdSimplex ℝ A` into `EuclideanSpace ℝ A` with unit $\ell_2$ norm and Hellinger
  squared distance identity.
- **Expected utilities and external regret**: `Papers.arxiv_2609_21976.actionPayoff`,
  `Papers.arxiv_2609_21976.centeredUtility`, and `Papers.arxiv_2609_21976.externalRegret`,
  including zero expectation under the played strategy and exact equality between pure-action and
  mixed-strategy external regret.
- **Normalized multiplicative response**: `Papers.arxiv_2609_21976.normalizePositiveWeights`
  and `Papers.arxiv_2609_21976.mormResponse`, equivalence between the gradient-based and explicit
  weight rules, optimistic correction bounds, full support, round-$1$ uniform play, and the
  log-sum-exp multiplicative-optimism specialization.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21976v1`):
- Section 2.1: equations `\eqref{eq:feedback}`, `\eqref{eq:centered}`,
  `\eqref{eq:cumulative}`, `\eqref{eq:two-identities}`, and mixed-comparator regret equivalence.
- Section 2.2: Algorithm 1, Remark `\label{remark:OMWU}`, equation
  `\eqref{eq:explicit-rule}`, and Remark 2.2 (correction bounds $[7/8, 9/8]$, full support, and
  uniform initialization).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21976

open Finset Real

/-! ### Square-Root Strategy Embedding in `EuclideanSpace ℝ A` -/

section SqrtSimplex

/-- Coordinatewise square-root embedding $\sqrt{\vec{x}} \in \ell_2(A)$ of a probability vector
$\vec{x} \in \Delta(A)$ into `EuclideanSpace ℝ A`. -/
noncomputable def sqrtSimplex {A : Type*}
    (x : Convexity.StdSimplex ℝ A) : EuclideanSpace ℝ A :=
  WithLp.toLp 2 fun a ↦ Real.sqrt (x.weights a)

/-- Definitional equation for `sqrtSimplex`. -/
theorem sqrtSimplex_def {A : Type*} (x : Convexity.StdSimplex ℝ A) :
    sqrtSimplex x = WithLp.toLp 2 fun a ↦ Real.sqrt (x.weights a) := by
  rfl

/-- Coordinate evaluation of `sqrtSimplex`. -/
@[simp]
theorem sqrtSimplex_apply {A : Type*} (x : Convexity.StdSimplex ℝ A) (a : A) :
    sqrtSimplex x a = Real.sqrt (x.weights a) := by
  rfl

/-- Squared Euclidean norm identity $\|\sqrt{\vec{x}}\|_2^2 = 1$ for $\vec{x} \in \Delta(A)$. -/
theorem norm_sqrtSimplex_sq {A : Type*} [Fintype A] (x : Convexity.StdSimplex ℝ A) :
    ‖sqrtSimplex x‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ a, ‖sqrtSimplex x a‖ ^ 2
      = ∑ a, x.weights a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [sqrtSimplex_apply, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (x.weights_nonneg a)]
    _ = 1 := x.total_of_fintype

/-- Unit Euclidean norm $\|\sqrt{\vec{x}}\|_2 = 1$ for $\vec{x} \in \Delta(A)$. -/
@[simp]
theorem norm_sqrtSimplex {A : Type*} [Fintype A] (x : Convexity.StdSimplex ℝ A) :
    ‖sqrtSimplex x‖ = 1 := by
  have hsq := norm_sqrtSimplex_sq x
  have hnn : 0 ≤ ‖sqrtSimplex x‖ := norm_nonneg _
  nlinarith

/-- Coordinate sum formula for $\|\sqrt{\vec{x}} - \sqrt{\vec{y}}\|_2^2$. -/
theorem norm_sqrtSimplex_sub_sq {A : Type*} [Fintype A]
    (x y : Convexity.StdSimplex ℝ A) :
    ‖sqrtSimplex x - sqrtSimplex y‖ ^ 2 =
      ∑ a, (Real.sqrt (x.weights a) - Real.sqrt (y.weights a)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PiLp.sub_apply, sqrtSimplex_apply, sqrtSimplex_apply, Real.norm_eq_abs, sq_abs]

end SqrtSimplex

/-! ### Finite Games, Centered Utilities, and External Regret -/

section GameFeedback

/-- Expected utility vector $\vec{\nu}_i[a] = \mathcal{U}_i(a, \vec{x}_{-i})$ of player $i$
under mixed strategy profile $\vec{x}$. -/
noncomputable def actionPayoff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (a : A i) : ℝ :=
  GameTheory.mixedPayoff u i (Function.update x i (.single a))

/-- Definitional equation for `actionPayoff`. -/
theorem actionPayoff_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (a : A i) :
    actionPayoff u i x a = GameTheory.mixedPayoff u i (Function.update x i (.single a)) := by
  rfl

/-- If pure-strategy payoffs lie in $[0, 1]$, every coordinate of `actionPayoff` lies in
$[0, 1]$. -/
theorem actionPayoff_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    (hu : ∀ j a, u j a ∈ Set.Icc (0 : ℝ) 1) (i : ι)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) (a : A i) :
    actionPayoff u i x a ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [actionPayoff_def, GameTheory.mixedPayoff_apply]
  let w : (∀ j, A j) → ℝ := fun s ↦ ∏ j, (Function.update x i (.single a) j).weights (s j)
  have hw_nonneg : ∀ s, 0 ≤ w s :=
    fun s ↦ Finset.prod_nonneg fun j _ ↦ (Function.update x i (.single a) j).weights_nonneg (s j)
  have hw_sum : ∑ s : (∀ j, A j), w s = 1 := by
    simp_rw [w, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun j _ ↦ (Function.update x i (.single a) j).total_of_fintype
  refine ⟨Finset.sum_nonneg fun s _ ↦ mul_nonneg (hw_nonneg s) (hu i s).1, ?_⟩
  calc
    ∑ s : (∀ j, A j), w s * u i s
      ≤ ∑ s : (∀ j, A j), w s * 1 :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hu i s).2 (hw_nonneg s)
    _ = 1 := by simp [hw_sum]

/-- Multilinear expected payoff equals $\langle \vec{x}_i, \vec{\nu}_i \rangle$. -/
theorem inner_weights_actionPayoff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (x : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    ∑ a, (x i).weights a * actionPayoff u i x a = GameTheory.mixedPayoff u i x := by
  simp_rw [actionPayoff_def]
  simpa only [Function.update_eq_self] using
    (GameTheory.mixedPayoff_update_eq_sum u i x (x i)).symm

/-- Centered utility vector $\vec{u}[a] = \vec{\nu}[a] - \langle \vec{x}, \vec{\nu} \rangle$. -/
noncomputable def centeredUtility {A : Type*} [Fintype A] (x : Convexity.StdSimplex ℝ A)
    (ν : A → ℝ) (a : A) : ℝ :=
  ν a - ∑ b, x.weights b * ν b

/-- Definitional equation for `centeredUtility`. -/
theorem centeredUtility_def {A : Type*} [Fintype A] (x : Convexity.StdSimplex ℝ A)
    (ν : A → ℝ) (a : A) :
    centeredUtility x ν a = ν a - ∑ b, x.weights b * ν b := by
  rfl

/-- Zero-expectation identity $\langle \vec{x}, \vec{u} \rangle = 0$. -/
@[simp]
theorem inner_weights_centeredUtility {A : Type*} [Fintype A] (x : Convexity.StdSimplex ℝ A)
    (ν : A → ℝ) :
    ∑ a, x.weights a * centeredUtility x ν a = 0 := by
  simp_rw [centeredUtility_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    x.total_of_fintype, one_mul, sub_self]

/-- Pointwise and sup-norm bound $\| \vec{u} \|_\infty \le 1$ when $\vec{\nu} \in [0, 1]^A$. -/
theorem norm_centeredUtility_le_one {A : Type*} [Fintype A] (x : Convexity.StdSimplex ℝ A)
    {ν : A → ℝ} (hν : ∀ a, ν a ∈ Set.Icc (0 : ℝ) 1) :
    ‖centeredUtility x ν‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [Real.norm_eq_abs, centeredUtility_def]
  have havg_nonneg : 0 ≤ ∑ b, x.weights b * ν b :=
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (x.weights_nonneg b) (hν b).1
  have havg_le_one : ∑ b, x.weights b * ν b ≤ 1 := by
    calc
      ∑ b, x.weights b * ν b ≤ ∑ b, x.weights b * 1 :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hν b).2 (x.weights_nonneg b)
      _ = 1 := by simp [x.total_of_fintype]
  exact abs_le.mpr ⟨by linarith [(hν a).1], by linarith [(hν a).2]⟩

/-- External regret $\mathrm{Reg}^{(T)} = \max_{a \in A} \vec{U}^{(T+1)}[a]$. -/
noncomputable def externalRegret {A : Type*} [Fintype A] [Nonempty A] (U : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty U

/-- Definitional equation for `externalRegret`. -/
theorem externalRegret_def {A : Type*} [Fintype A] [Nonempty A] (U : A → ℝ) :
    externalRegret U = Finset.univ.sup' Finset.univ_nonempty U := by
  rfl

/-- Every coordinate of `U` is at most `externalRegret U`. -/
theorem le_externalRegret {A : Type*} [Fintype A] [Nonempty A] (U : A → ℝ) (a : A) :
    U a ≤ externalRegret U :=
  Finset.le_sup' U (Finset.mem_univ a)

/-- Characterization `externalRegret U ≤ r ↔ ∀ a, U a ≤ r`. -/
theorem externalRegret_le_iff {A : Type*} [Fintype A] [Nonempty A] {U : A → ℝ} {r : ℝ} :
    externalRegret U ≤ r ↔ ∀ a, U a ≤ r := by
  simp [externalRegret_def]

/-- Scaling law `externalRegret (η • U) = η * externalRegret U` for $\eta \ge 0$. -/
theorem externalRegret_smul_of_nonneg {A : Type*} [Fintype A] [Nonempty A]
    {η : ℝ} (hη : 0 ≤ η) (U : A → ℝ) :
    externalRegret (η • U) = η * externalRegret U := by
  apply le_antisymm
  · rw [externalRegret_le_iff]
    intro a
    exact mul_le_mul_of_nonneg_left (le_externalRegret U a) hη
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty U
    rw [externalRegret_def U, ha]
    exact le_externalRegret (η • U) a

/-- Potential lower certificate $c + \max_a \vec{U}[a] \le \Psi(\vec{U})$ for $c > 1$. -/
theorem add_externalRegret_le_potential {c : ℝ} (hc : 1 < c) {A : Type*} [Fintype A] [Nonempty A]
    (U : A → ℝ) :
    c + externalRegret U ≤ potential c U := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty U
  rw [externalRegret_def, ha]
  exact add_le_potential hc U a

/-- Cumulative payoff gap against any mixed strategy comparator $\vec{y} \in \Delta(A)$ is at most
`externalRegret`. -/
theorem sum_inner_sub_le_externalRegret {A : Type*} [Fintype A] [Nonempty A]
    (x : ℕ → Convexity.StdSimplex ℝ A) (ν : ℕ → A → ℝ) (T : ℕ)
    (y : Convexity.StdSimplex ℝ A) :
    ∑ t ∈ Finset.Ico 1 (T + 1), (∑ a, y.weights a * ν t a - ∑ a, (x t).weights a * ν t a) ≤
      externalRegret (∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)) := by
  have hsum_eq :
      (∑ t ∈ Finset.Ico 1 (T + 1),
          (∑ a, y.weights a * ν t a - ∑ a, (x t).weights a * ν t a)) =
        ∑ a, y.weights a *
          (∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)) a := by
    calc
      (∑ t ∈ Finset.Ico 1 (T + 1),
          (∑ a, y.weights a * ν t a - ∑ a, (x t).weights a * ν t a))
        = ∑ t ∈ Finset.Ico 1 (T + 1),
            (∑ a, y.weights a * ν t a - (∑ a, y.weights a) * (∑ b, (x t).weights b * ν t b)) := by
          simp [y.total_of_fintype]
      _ = ∑ t ∈ Finset.Ico 1 (T + 1), ∑ a, y.weights a * centeredUtility (x t) (ν t) a := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp_rw [centeredUtility_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ∑ a, y.weights a * (∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)) a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Finset.mul_sum]
  rw [hsum_eq]
  calc
    ∑ a, y.weights a * (∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)) a
      ≤ ∑ a, y.weights a *
          externalRegret (∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (le_externalRegret _ a) (y.weights_nonneg a)
    _ = externalRegret (∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)) := by
        rw [← Finset.sum_mul, y.total_of_fintype, one_mul]

/-- Exact equality between pure-action external regret and the supremum of cumulative payoff gaps
over all mixed strategies $\vec{y} \in \Delta(A)$. -/
theorem externalRegret_eq_ciSup_mixed {A : Type*} [Fintype A] [Nonempty A]
    (x : ℕ → Convexity.StdSimplex ℝ A) (ν : ℕ → A → ℝ) (T : ℕ) :
    externalRegret (∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)) =
      ⨆ y : Convexity.StdSimplex ℝ A,
        ∑ t ∈ Finset.Ico 1 (T + 1),
          (∑ a, y.weights a * ν t a - ∑ a, (x t).weights a * ν t a) := by
  classical
  let U := ∑ t ∈ Finset.Ico 1 (T + 1), centeredUtility (x t) (ν t)
  have hbdd : BddAbove (Set.range fun y : Convexity.StdSimplex ℝ A ↦
      ∑ t ∈ Finset.Ico 1 (T + 1), (∑ a, y.weights a * ν t a - ∑ a, (x t).weights a * ν t a)) :=
    ⟨externalRegret U, by rintro _ ⟨y, rfl⟩; exact sum_inner_sub_le_externalRegret x ν T y⟩
  apply le_antisymm
  · obtain ⟨astar, _, hastar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty U
    rw [externalRegret_def, hastar]
    refine le_ciSup_of_le hbdd (Convexity.StdSimplex.single astar) ?_
    have heval :
        ∑ t ∈ Finset.Ico 1 (T + 1),
          (∑ a, (Convexity.StdSimplex.single (R := ℝ) astar).weights a * ν t a -
            ∑ a, (x t).weights a * ν t a) = U astar := by
      simp only [U, Finset.sum_apply, centeredUtility_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hsingle :
          ∑ a, (Convexity.StdSimplex.single (R := ℝ) astar).weights a * ν t a = ν t astar := by
        rw [Finset.sum_eq_single astar]
        · simp
        · intro a _ ha; simp [Finsupp.single_eq_of_ne' (Ne.symm ha)]
        · intro h; exact (h (Finset.mem_univ astar)).elim
      rw [hsingle]
    exact heval.symm.le
  · exact ciSup_le fun y ↦ sum_inner_sub_le_externalRegret x ν T y

end GameFeedback

/-! ### Normalized Positive Weights, Explicit MORM Rule, and Optimistic MWU Remark -/

section MormUpdate

/-- Normalize a strictly positive weight vector on a finite nonempty action set into
`Convexity.StdSimplex ℝ A` (defaulting to `Convexity.StdSimplex.barycenter` off the positive
orthant). -/
noncomputable def normalizePositiveWeights {A : Type*} [Fintype A] [Nonempty A] (w : A → ℝ) :
    Convexity.StdSimplex ℝ A := by
  classical
  exact if hw : ∀ a, 0 < w a then
    { weights := Finsupp.equivFunOnFinite.symm fun a ↦ w a / ∑ b, w b
      nonneg := fun a ↦ div_nonneg (hw a).le (Finset.sum_pos (fun b _ ↦ hw b)
        Finset.univ_nonempty).le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ (Finset.sum_pos (fun b _ ↦ hw b) Finset.univ_nonempty).ne' }
  else Convexity.StdSimplex.barycenter

/-- Pointwise weight formula for `normalizePositiveWeights` when all weights are positive. -/
theorem weights_normalizePositiveWeights_of_pos {A : Type*} [Fintype A] [Nonempty A]
    {w : A → ℝ} (hw : ∀ a, 0 < w a) (a : A) :
    (normalizePositiveWeights w).weights a = w a / ∑ b, w b := by
  unfold normalizePositiveWeights
  split_ifs
  rfl

/-- Strict positivity of every coordinate of `normalizePositiveWeights w` when `∀ a, 0 < w a`. -/
theorem weights_normalizePositiveWeights_pos {A : Type*} [Fintype A] [Nonempty A]
    {w : A → ℝ} (hw : ∀ a, 0 < w a) (a : A) :
    0 < (normalizePositiveWeights w).weights a := by
  rw [weights_normalizePositiveWeights_of_pos hw a]
  exact div_pos (hw a) (Finset.sum_pos (fun b _ ↦ hw b) Finset.univ_nonempty)

/-- Scale invariance of `normalizePositiveWeights` under positive scalar multiplication. -/
theorem normalizePositiveWeights_smul {A : Type*} [Fintype A] [Nonempty A]
    (w : A → ℝ) {α : ℝ} (hα : 0 < α) :
    normalizePositiveWeights (fun a ↦ α * w a) = normalizePositiveWeights w := by
  by_cases hw : ∀ a, 0 < w a
  · have hαw : ∀ a, 0 < α * w a := fun a ↦ mul_pos hα (hw a)
    ext a
    rw [weights_normalizePositiveWeights_of_pos hαw a, weights_normalizePositiveWeights_of_pos hw a,
      ← Finset.mul_sum, mul_div_mul_left _ _ hα.ne']
  · have hαw : ¬ ∀ a, 0 < α * w a := by
      intro h
      exact hw fun a ↦ (mul_pos_iff_of_pos_left hα).mp (h a)
    unfold normalizePositiveWeights
    split_ifs with h1
    · exact absurd h1 hαw
    · rfl

/-- Explicit MORM update rule:
$\vec{x}[a] \propto a_c(\eta \vec{U}[a]) (1 + 4 \eta \vec{u}_{\mathrm{prev}}[a])$. -/
noncomputable def mormResponse (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U uPrev : A → ℝ) : Convexity.StdSimplex ℝ A :=
  normalizePositiveWeights (fun a ↦ weightFn c (η * U a) * (1 + 4 * η * uPrev a))

/-- Definitional equation for `mormResponse`. -/
theorem mormResponse_def (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U uPrev : A → ℝ) :
    mormResponse c η U uPrev =
      normalizePositiveWeights (fun a ↦ weightFn c (η * U a) * (1 + 4 * η * uPrev a)) := by
  rfl

/-- Equivalence between explicit MORM weights and normalized gradient weights
$\partial_a \Psi(\eta \vec{U}) (1 + 4 \eta \vec{u}_{\mathrm{prev}}[a])$. -/
theorem mormResponse_eq_gradPotential {c : ℝ} (hc : 1 < c) (η : ℝ) {A : Type*}
    [Fintype A] [Nonempty A] (U uPrev : A → ℝ) :
    mormResponse c η U uPrev =
      normalizePositiveWeights (fun a ↦ gradPotential c (η • U) a * (1 + 4 * η * uPrev a)) := by
  have hc_pos : 0 < c := by linarith
  have hα : 0 < (potential c (η • U) / c) ^ (2 - c) :=
    Real.rpow_pos_of_pos (div_pos (potential_pos hc (η • U)) hc_pos) (2 - c)
  rw [mormResponse_def, ← normalizePositiveWeights_smul _ hα]
  congr 1 with a
  rw [gradPotential_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- When $\|\vec{u}_{\mathrm{prev}}\|_\infty \le 1$ and $0 \le \eta \le 1 / 32$, every optimistic
correction factor $1 + 4 \eta \vec{u}_{\mathrm{prev}}[a]$ lies in $[7 / 8, 9 / 8]$. -/
theorem optimisticCorrection_mem_Icc {A : Type*} [Fintype A] {η : ℝ} (hη0 : 0 ≤ η)
    (hη32 : η ≤ 1 / 32) {uPrev : A → ℝ} (hu : ‖uPrev‖ ≤ 1) (a : A) :
    1 + 4 * η * uPrev a ∈ Set.Icc (7 / 8 : ℝ) (9 / 8) := by
  have habs : |uPrev a| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm uPrev a).trans hu
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by nlinarith, by nlinarith⟩

/-- Pointwise probability formula for `mormResponse` under $c > 0$, $0 \le \eta \le 1/8$, and
$\| \vec{u}_{\mathrm{prev}} \|_\infty \le 1$. -/
theorem weights_mormResponse_eq {c η : ℝ} (hc : 0 < c) {A : Type*} [Fintype A] [Nonempty A]
    {U uPrev : A → ℝ} (hη0 : 0 ≤ η) (hη8 : η ≤ 1 / 8) (hu : ‖uPrev‖ ≤ 1) (a : A) :
    (mormResponse c η U uPrev).weights a =
      weightFn c (η * U a) * (1 + 4 * η * uPrev a) /
        ∑ b, weightFn c (η * U b) * (1 + 4 * η * uPrev b) := by
  have hw : ∀ b, 0 < weightFn c (η * U b) * (1 + 4 * η * uPrev b) := by
    intro b
    have hub : -1 ≤ uPrev b :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm uPrev b).trans hu)).1
    have hcorr : 0 < 1 + 4 * η * uPrev b := by nlinarith
    exact mul_pos (weightFn_pos hc (η * U b)) hcorr
  exact weights_normalizePositiveWeights_of_pos hw a

/-- Full support of `mormResponse` under $c > 0$, $0 \le \eta \le 1/8$, and
$\| \vec{u}_{\mathrm{prev}} \|_\infty \le 1$. -/
theorem weights_mormResponse_pos {c η : ℝ} (hc : 0 < c) {A : Type*} [Fintype A] [Nonempty A]
    {U uPrev : A → ℝ} (hη0 : 0 ≤ η) (hη8 : η ≤ 1 / 8) (hu : ‖uPrev‖ ≤ 1) (a : A) :
    0 < (mormResponse c η U uPrev).weights a := by
  rw [weights_mormResponse_eq hc hη0 hη8 hu a]
  have hw : ∀ b, 0 < weightFn c (η * U b) * (1 + 4 * η * uPrev b) := by
    intro b
    have hub : -1 ≤ uPrev b :=
      (abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm uPrev b).trans hu)).1
    exact mul_pos (weightFn_pos hc (η * U b)) (by nlinarith)
  exact div_pos (hw a) (Finset.sum_pos (fun b _ ↦ hw b) Finset.univ_nonempty)

/-- Uniform initialization on round $1$ ($\vec{U}^{(1)} = \vec{0}$, $\vec{u}^{(0)} = \vec{0}$). -/
@[simp]
theorem mormResponse_zero_zero (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A] :
    mormResponse c η (0 : A → ℝ) 0 = Convexity.StdSimplex.barycenter := by
  have hw : ∀ a : A, 0 < weightFn c (η * (0 : ℝ)) * (1 + 4 * η * 0) := by
    intro _; norm_num
  ext a
  rw [mormResponse_def]
  simp only [Pi.zero_apply]
  rw [weights_normalizePositiveWeights_of_pos hw a, Convexity.StdSimplex.weights_barycenter_apply]
  simp only [mul_zero, weightFn_zero, add_zero, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, one_div]

/-- Log-sum-exp potential $\Phi(\vec{U}) = \log \sum_{a \in A} \exp(\vec{U}[a])$ associated with
negative entropy, illustrating multiplicative optimism for Multiplicative Weights Update. -/
noncomputable def logSumExpPotential {A : Type*} [Fintype A] (U : A → ℝ) : ℝ :=
  Real.log (∑ a, Real.exp (U a))

/-- Applying multiplicative optimism to the gradient of `logSumExpPotential` at $\eta \vec{U}$
recovers the Multiplicative Weights Update with linear optimistic correction
$\vec{x}[a] \propto \exp(\eta \vec{U}[a]) (1 + 4 \eta \vec{u}_{\mathrm{prev}}[a])$. -/
theorem logSumExpPotential_multiplicative_optimism (η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (U uPrev : A → ℝ) :
    let gradLSE : A → ℝ := fun a ↦ Real.exp (η * U a) / ∑ b, Real.exp (η * U b)
    HasFDerivAt logSumExpPotential
      (∑ a, gradLSE a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a) (η • U) ∧
    normalizePositiveWeights (fun a ↦ gradLSE a * (1 + 4 * η * uPrev a)) =
      normalizePositiveWeights (fun a ↦ Real.exp (η * U a) * (1 + 4 * η * uPrev a)) := by
  intro gradLSE
  have hsum_pos : 0 < ∑ b, Real.exp (η * U b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine ⟨?_, ?_⟩
  · have hcoord : ∀ a : A,
        HasFDerivAt (fun V : A → ℝ ↦ Real.exp (V a))
          (Real.exp (η * U a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a)
          (η • U) := by
      intro a
      have hp : HasFDerivAt (fun V : A → ℝ ↦ V a)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a) (η • U) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a).hasFDerivAt
      have hexp := (Real.hasDerivAt_exp (η * U a)).comp_hasFDerivAt (η • U) hp
      convert hexp using 1
      ext v
      simp
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hcoord a
    have hlog : HasFDerivAt logSumExpPotential _ (η • U) :=
      hsum.log (by simpa [Pi.smul_apply, smul_eq_mul] using hsum_pos.ne')
    convert hlog using 1
    ext v
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, gradLSE,
      Pi.smul_apply, div_eq_mul_inv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  · have hα : 0 < (∑ b, Real.exp (η * U b))⁻¹ := inv_pos.mpr hsum_pos
    have hrewrite :
        (fun a ↦ gradLSE a * (1 + 4 * η * uPrev a)) =
          fun a ↦ (∑ b, Real.exp (η * U b))⁻¹ * (Real.exp (η * U a) * (1 + 4 * η * uPrev a)) := by
      ext a
      dsimp [gradLSE]
      ring
    rw [hrewrite, normalizePositiveWeights_smul _ hα]

end MormUpdate

end Papers.arxiv_2609_21976
