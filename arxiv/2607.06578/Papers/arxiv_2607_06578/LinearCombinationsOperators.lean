module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.Defs
public import Papers.arxiv_2607_06578.ZerosAndInterlacing
public import Papers.arxiv_2607_06578.EventuallyConstantParams
public import Papers.arxiv_2607_06578.LogConcaveAsymptotics
public import Papers.arxiv_2607_06578.ConstantParameters
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Combinations of Constant-Parameter GKP Polynomials and Zero Asymptotics

Formalizes Section 6.1 (`\label{sec6}`) of Durán, Pérez, and Varona on linear combinations
`q_n^{v, u}(x) = \sum_{j=0}^K \gamma_j s_{n-j}^{v, u}(2x + 1)` (`\eqref{polqn}`), the shifted step
operator `\tilde{\Lambda}_{v, u}` (`\eqref{tguv}`), root-parameter identities (Remark `\ref{rv0}`),
reflection symmetry (`\eqref{cosxc}`), positive and negative zero counts and asymptotic limits
(Theorem `\ref{onl3}`), and regional zero interlacing (Corollary `\ref{umv}`).

## Main declarations

* `gkpLinComb`, `shiftedGkpStepOp`, `charPoly`, `truncNegSeq`: linear combinations `q_n^{v, u}`,
  shifted step operator `\tilde{\Lambda}_{v, u}`, characteristic polynomial `P(x)`, and truncated
  root sequence (`\eqref{polqn}`, `\eqref{tguv}`, `\eqref{polp}`, `\eqref{phes}`).
* `posFlipPred`, `negFlipPred`, `posFlipCount`, `negFlipCount`, `posFlipEnum`, `posNonFlipEnum`:
  sign-change sets `\mathcal{H}^\pm`, cardinalities `N^\pm`, and monotone enumerations
  (`\eqref{h+}`).
* `card_realZeroSet_lt_shiftedGkpStepOp`, `gkpLinComb_succ`, `gkpLinComb_eq_iterate`,
  `sub_le_card_realZeroSet_gkpLinComb`, `allRealSimpleZeros_gkpLinComb_of_le`: Lemma 6.1
  (`\label{hqj2}`).
* `gkpLinComb_zero_eq_comp_gkpSeq`, `gkpLinComb_eq_comp_gkpSeq_add_const`,
  `remark_6_1_phexz_counterexample`, `gkpLinComb_reflection`: Remark 6.1 (`\label{rv0}`) and
  reflection symmetry (`\eqref{cosxc}`).
* `linCombF`, `linCombG`, `linCombTau`, `smul_gkpLinComb_eq_asympPoly`, `tendsto_linCombTau`,
  `exists_uniform_linCombTau_bound`: coefficient asymptotic weights and `\tau_j(n)` bounds
  (`\eqref{cotxa}`, `\eqref{cotxb}`).

## Source correspondence

* `GKP-pol-para-arxiv.tex`, Section 6.1 (`\label{sec6}`, lines
  998–1226).

## Formalization notes

* In `arXiv:2607.06578v1`, Remark 6.1 (`\label{rv0}`, `\eqref{phexz}`, lines 1071–1075) writes
  `q_n^{\phi+v, 0, u}(x) = s_n^{\phi+v, u}(2x+1)` with superscript `0` instead of `v` and identifies
  `q_n^{\phi, v, u}` with the `v = 0` case for `P(x + v)`. The valid identity
  `q_n^{\phi, v, u}(x) = s_n^{\phi+v, u}(2x+1)` is formalized in
  `gkpLinComb_eq_comp_gkpSeq_add_const`, and `remark_6_1_phexz_counterexample` refutes the `v = 0`
  reduction claim for `P(x + v)`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

namespace Papers.arxiv_2607_06578

section LinCombDefinitionsAndOperator

/-- Finite linear combination `q_n^{v, u}(x) = \sum_{j=0}^K \gamma_j s_{n-j}^{v, u}(2x + 1)`
(`\eqref{polqn}`). -/
def gkpLinComb (v u : ℝ) (γ : ℕ → ℝ) (K n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (K + 1), C (γ j) * shiftedGkpSeq v u (n - j)

/-- Definitional unfolding of `gkpLinComb`. -/
theorem gkpLinComb_def (v u : ℝ) (γ : ℕ → ℝ) (K n : ℕ) :
    gkpLinComb v u γ K n = ∑ j ∈ range (K + 1), C (γ j) * shiftedGkpSeq v u (n - j) := rfl

/-- Pointwise evaluation of `gkpLinComb v u γ K n` at `x : ℝ`. -/
theorem eval_gkpLinComb (v u : ℝ) (γ : ℕ → ℝ) (K n : ℕ) (x : ℝ) :
    (gkpLinComb v u γ K n).eval x =
      ∑ j ∈ range (K + 1), γ j * (shiftedGkpSeq v u (n - j)).eval x := by
  rw [gkpLinComb_def, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- Degree bound `(gkpLinComb v u γ K n).natDegree ≤ n`. -/
theorem natDegree_gkpLinComb_le (v u : ℝ) (γ : ℕ → ℝ) (K n : ℕ) :
    (gkpLinComb v u γ K n).natDegree ≤ n :=
  (natDegree_sum_le _ _).trans <| Finset.fold_max_le n |>.mpr ⟨Nat.zero_le n, fun j _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_shiftedGkpSeq_le v u (n - j)).trans (by omega))⟩

/-- Under `|v| + u < 0`, `γ 0 ≠ 0`, and `n ≥ K`, `gkpLinComb v u γ K n` has exact degree `n`. -/
theorem natDegree_gkpLinComb_of_abs_add_lt {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ}
    (hγ0 : γ 0 ≠ 0) {K n : ℕ} (hn : K ≤ n) :
    (gkpLinComb v u γ K n).natDegree = n := by
  have hlead : (gkpLinComb v u γ K n).coeff n = γ 0 * (shiftedGkpSeq v u n).coeff n := by
    rw [gkpLinComb_def, ← lcoeff_apply, map_sum, sum_range_succ']
    simp only [lcoeff_apply, Nat.sub_zero, coeff_C_mul, add_comm]
    rw [sum_eq_zero fun x hx ↦ by
      have := mem_range.mp hx
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_shiftedGkpSeq_le _ _ _).trans_lt (by omega)),
        mul_zero]]
    rw [add_zero]
  have hne : (gkpLinComb v u γ K n).coeff n ≠ 0 := by
    rw [hlead]
    have hdeg_s := natDegree_shiftedGkpSeq_of_abs_add_lt h n
    have hlc : (shiftedGkpSeq v u n).coeff n ≠ 0 := by
      have hne0 := leadingCoeff_ne_zero.mpr (shiftedGkpSeq_ne_zero_of_abs_add_lt h n)
      rwa [leadingCoeff, hdeg_s] at hne0
    exact mul_ne_zero hγ0 hlc
  exact le_antisymm (natDegree_gkpLinComb_le v u γ K n) (le_natDegree_of_ne_zero hne)

/-- Under `|v| + u < 0`, `γ 0 ≠ 0`, and `n ≥ K`, `gkpLinComb v u γ K n ≠ 0`. -/
theorem gkpLinComb_ne_zero_of_abs_add_lt {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ}
    (hγ0 : γ 0 ≠ 0) {K n : ℕ} (hn : K ≤ n) :
    gkpLinComb v u γ K n ≠ 0 := by
  intro hz; rcases eq_or_ne n 0 with rfl | hn0
  · have hK0 : K = 0 := by omega
    subst hK0; simp [gkpLinComb_def, hγ0] at hz
  · have hd := natDegree_gkpLinComb_of_abs_add_lt h hγ0 hn; rw [hz, natDegree_zero] at hd; omega

/-- The shifted differential-difference step operator `\tilde{\Lambda}_{v, u}` (`\eqref{tguv}`),
sending `p(x)` to `-2 x (1 + x) p'(x) + (u + v + 2 u x) p(x)`. -/
def shiftedGkpStepOp (v u : ℝ) (p : ℝ[X]) : ℝ[X] :=
  -2 * X * (1 + X) * p.derivative + (C (u + v) + C (2 * u) * X) * p

/-- Definitional unfolding of `shiftedGkpStepOp`. -/
theorem shiftedGkpStepOp_def (v u : ℝ) (p : ℝ[X]) :
    shiftedGkpStepOp v u p = -2 * X * (1 + X) * p.derivative + (C (u + v) + C (2 * u) * X) * p :=
  rfl

/-- Pointwise evaluation of `shiftedGkpStepOp v u p` at `x : ℝ`. -/
theorem eval_shiftedGkpStepOp (v u : ℝ) (p : ℝ[X]) (x : ℝ) :
    (shiftedGkpStepOp v u p).eval x =
      -2 * x * (1 + x) * p.derivative.eval x + (u + v + 2 * u * x) * p.eval x := by
  simp [shiftedGkpStepOp_def]

/-- Additivity of `shiftedGkpStepOp v u`. -/
theorem shiftedGkpStepOp_add (v u : ℝ) (p q : ℝ[X]) :
    shiftedGkpStepOp v u (p + q) = shiftedGkpStepOp v u p + shiftedGkpStepOp v u q := by
  simp only [shiftedGkpStepOp_def, derivative_add]; ring

/-- Scalar homogeneity of `shiftedGkpStepOp v u`. -/
theorem shiftedGkpStepOp_C_mul (v u c : ℝ) (p : ℝ[X]) :
    shiftedGkpStepOp v u (C c * p) = C c * shiftedGkpStepOp v u p := by
  simp only [shiftedGkpStepOp_def, derivative_C_mul]; ring

/-- Intertwining identity (`\eqref{cuy1}`):
`\tilde{\Lambda}_{v, u}(p(2x + 1)) = (\Lambda_{v, u} p)(2x + 1)`. -/
theorem shiftedGkpStepOp_comp (v u : ℝ) (p : ℝ[X]) :
    shiftedGkpStepOp v u (p.comp (C 2 * X + 1)) = (gkpStepOp v u p).comp (C 2 * X + 1) := by
  have hder : (p.comp (C 2 * X + 1)).derivative = p.derivative.comp (C 2 * X + 1) * C 2 := by
    rw [derivative_comp]
    simp only [derivative_add, derivative_C_mul, derivative_X, mul_one, derivative_one, add_zero]
    ring
  rw [shiftedGkpStepOp_def, gkpStepOp_def, hder, add_comp, mul_comp, mul_comp, sub_comp, one_comp,
    pow_comp, add_comp, C_comp, mul_comp, C_comp, X_comp]
  simp only [map_add, map_mul, map_ofNat]; ring

private lemma comp_affineShift_unshift (q : ℝ[X]) :
    (q.comp (C (1 / 2 : ℝ) * (X - 1))).comp (C 2 * X + 1) = q := by
  rw [comp_assoc]; convert comp_X using 2
  simp only [mul_comp, sub_comp, C_comp, X_comp, one_comp]
  rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, C_1,
    one_mul]

private lemma comp_affineUnshift_shift (p : ℝ[X]) :
    (p.comp (C 2 * X + 1)).comp (C (1 / 2 : ℝ) * (X - 1)) = p := by
  rw [comp_assoc]; convert comp_X using 2
  simp only [add_comp, mul_comp, C_comp, X_comp, one_comp]
  rw [← mul_assoc, ← C_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, C_1, one_mul, sub_add_cancel]

private lemma comp_affineShift_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : p.comp (C 2 * X + 1) ≠ 0 :=
  fun h ↦ hp (by have h0 := congrArg (fun r ↦ r.comp (C (1 / 2 : ℝ) * (X - 1))) h
                 rwa [comp_affineUnshift_shift, zero_comp] at h0)

private lemma realZeroSet_comp_affineShift {p : ℝ[X]} (hp : p ≠ 0) :
    realZeroSet (p.comp (C 2 * X + 1)) = (realZeroSet p).image (fun y ↦ (y - 1) / 2) := by
  ext x; rw [mem_realZeroSet_iff (comp_affineShift_ne_zero hp), eval_comp, mem_image]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
  refine ⟨fun hx ↦ ⟨2 * x + 1, (mem_realZeroSet_iff hp).mpr hx, by ring⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  rw [mem_realZeroSet_iff hp] at hy; rw [← hyx, show 2 * ((y - 1) / 2) + 1 = y by ring]; exact hy

private lemma allRealSimpleZeros_comp_affineShift_iff (p : ℝ[X]) :
    AllRealSimpleZeros (p.comp (C 2 * X + 1)) ↔ AllRealSimpleZeros p := by
  have hdeg : (p.comp (C 2 * X + 1)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X 2 (by norm_num),
      mul_one]
    rw [natDegree_one, natDegree_C_mul_X 2 (by norm_num)]; exact zero_lt_one
  rw [allRealSimpleZeros_iff_card_eq_natDegree, allRealSimpleZeros_iff_card_eq_natDegree]
  refine ⟨fun ⟨hne, hcard⟩ ↦ ?_, fun ⟨hp, hcard⟩ ↦ ?_⟩
  · have hp : p ≠ 0 := fun h ↦ hne (by simp [h])
    rw [realZeroSet_comp_affineShift hp, card_image_of_injective _ (fun a b hab ↦ by linarith),
      hdeg] at hcard
    exact ⟨hp, hcard⟩
  · rw [realZeroSet_comp_affineShift hp, card_image_of_injective _ (fun a b hab ↦ by linarith),
      hdeg]
    exact ⟨comp_affineShift_ne_zero hp, hcard⟩

private lemma interlaces_image_strictMono {U V : Finset ℝ} {f : ℝ → ℝ} (hf : StrictMono f)
    (h : Interlaces U V) : Interlaces (U.image f) (V.image f) := by
  obtain ⟨hcard, hUV, hVU⟩ := h
  have hU := card_image_of_injective U hf.injective
  have hV := card_image_of_injective V hf.injective
  have hemb : ∀ (W : Finset ℝ) (hW : (W.image f).card = W.card) (i : Fin W.card),
      (W.image f).orderEmbOfFin rfl ⟨i.1, by omega⟩ = f (W.orderEmbOfFin rfl i) := fun W hW i ↦
    (congrFun (Finset.orderEmbOfFin_unique (s := W.image f) (h := rfl)
      (f := fun k : Fin (W.image f).card ↦ f (W.orderEmbOfFin rfl ⟨k.1, by omega⟩))
      (fun k ↦ mem_image_of_mem f (orderEmbOfFin_mem _ _ _))
      (fun a b hab ↦ hf ((W.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab))))
      ⟨i.1, by omega⟩).symm
  refine ⟨by omega, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hemb U hU ⟨i.1, by omega⟩, hemb V hV ⟨i.1, by omega⟩]; exact hf (hUV ⟨i.1, by omega⟩)
  · rw [hemb V hV ⟨i.1, by omega⟩, hemb U hU ⟨i.1 + 1, by omega⟩]; exact hf (hVU ⟨i.1, by omega⟩)

/-- The characteristic polynomial `P(x) = \sum_{j=0}^K \gamma_j x^{K - j}` (`\eqref{polp}`). -/
def charPoly (γ : ℕ → ℝ) (K : ℕ) : ℝ[X] :=
  ∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j)

/-- Definitional unfolding of `charPoly`. -/
theorem charPoly_def (γ : ℕ → ℝ) (K : ℕ) :
    charPoly γ K = ∑ j ∈ range (K + 1), C (γ j) * X ^ (K - j) := rfl

/-- Pointwise evaluation of `charPoly γ K` at `x : ℝ`. -/
theorem eval_charPoly (γ : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    (charPoly γ K).eval x = ∑ j ∈ range (K + 1), γ j * x ^ (K - j) := by
  rw [charPoly_def, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- Degree bound `(charPoly γ K).natDegree ≤ K`. -/
theorem natDegree_charPoly_le (γ : ℕ → ℝ) (K : ℕ) : (charPoly γ K).natDegree ≤ K :=
  (natDegree_sum_le _ _).trans <| Finset.fold_max_le K |>.mpr ⟨Nat.zero_le K, fun j _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le (K - j)).trans (by omega))⟩

/-- When `γ 0 ≠ 0`, `charPoly γ K` has exact degree `K`. -/
theorem natDegree_charPoly_of_ne_zero {γ : ℕ → ℝ} (hγ0 : γ 0 ≠ 0) (K : ℕ) :
    (charPoly γ K).natDegree = K := by
  have hcoeff : (charPoly γ K).coeff K = γ 0 := by
    rw [charPoly_def, ← lcoeff_apply, map_sum, sum_range_succ']
    simp only [lcoeff_apply, Nat.sub_zero, coeff_C_mul_X_pow, ↓reduceIte, add_comm]
    rw [sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr (by have := mem_range.mp hx; omega)]
    rw [add_zero]
  exact le_antisymm (natDegree_charPoly_le γ K) (le_natDegree_of_ne_zero (hcoeff ▸ hγ0))

/-- When `γ 0 ≠ 0`, `charPoly γ K ≠ 0`. -/
theorem charPoly_ne_zero_of_ne_zero {γ : ℕ → ℝ} (hγ0 : γ 0 ≠ 0) (K : ℕ) :
    charPoly γ K ≠ 0 := by
  intro hz; rcases eq_or_ne K 0 with rfl | hK0
  · simp [charPoly_def, hγ0] at hz
  · have hd := natDegree_charPoly_of_ne_zero hγ0 K; rw [hz, natDegree_zero] at hd; omega

/-- Truncated negative root sequence `\phi_i = -\theta_i` for `1 \le i \le K` and `0` for
`i \ge K + 1` (`\eqref{phes}`). -/
def truncNegSeq (θ : ℕ → ℝ) (K : ℕ) : ℕ → ℝ :=
  fun i ↦ if 1 ≤ i ∧ i ≤ K then -θ i else 0

/-- Definitional unfolding of `truncNegSeq`. -/
theorem truncNegSeq_def (θ : ℕ → ℝ) (K i : ℕ) :
    truncNegSeq θ K i = if 1 ≤ i ∧ i ≤ K then -θ i else 0 := rfl

/-- Sign-change predicate defining `\mathcal{H}^+`: `P(u + v - 2l) P(u + v - 2l - 2) < 0`
(`\eqref{h+}`). -/
def posFlipPred (v u : ℝ) (P : ℝ[X]) (l : ℕ) : Prop :=
  P.eval (u + v - 2 * (l : ℝ)) * P.eval (u + v - 2 * (l : ℝ) - 2) < 0

/-- Definitional unfolding of `posFlipPred`. -/
theorem posFlipPred_def (v u : ℝ) (P : ℝ[X]) (l : ℕ) :
    posFlipPred v u P l ↔
      P.eval (u + v - 2 * (l : ℝ)) * P.eval (u + v - 2 * (l : ℝ) - 2) < 0 := Iff.rfl

/-- Sign-change predicate defining `\mathcal{H}^-`: `P(-u - v + 2l) P(-u - v + 2l + 2) < 0`. -/
def negFlipPred (v u : ℝ) (P : ℝ[X]) (l : ℕ) : Prop :=
  P.eval (-u - v + 2 * (l : ℝ)) * P.eval (-u - v + 2 * (l : ℝ) + 2) < 0

/-- Definitional unfolding of `negFlipPred`. -/
theorem negFlipPred_def (v u : ℝ) (P : ℝ[X]) (l : ℕ) :
    negFlipPred v u P l ↔
      P.eval (-u - v + 2 * (l : ℝ)) * P.eval (-u - v + 2 * (l : ℝ) + 2) < 0 := Iff.rfl

private lemma exists_root_Ioo_of_eval_mul_lt {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : P.eval a * P.eval b < 0) : ∃ r ∈ Set.Ioo a b, P.eval r = 0 := by
  have ha : P.eval a ≠ 0 := fun h ↦ by simp [h] at hsign
  have hb : P.eval b ≠ 0 := fun h ↦ by simp [h] at hsign
  obtain ⟨r, hr, hreq⟩ : ∃ r ∈ Set.Icc a b, P.eval r = 0 := by
    rcases mul_neg_iff.mp hsign with ⟨_, _⟩ | ⟨_, _⟩
    · exact intermediate_value_Icc' hab.le P.continuousOn ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc hab.le P.continuousOn ⟨by linarith, by linarith⟩
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; exact ha hreq),
    lt_of_le_of_ne hr.2 (by rintro rfl; exact hb hreq)⟩, hreq⟩

/-- The sign-change set `\mathcal{H}^+` is finite. -/
theorem finite_posFlipPred (v u : ℝ) (P : ℝ[X]) : Set.Finite {l : ℕ | posFlipPred v u P l} := by
  classical
  by_cases hP : P = 0
  · subst hP; simp [posFlipPred]
  have hex : ∀ l ∈ {l : ℕ | posFlipPred v u P l},
      ∃ r ∈ (realZeroSet P : Set ℝ),
        r ∈ Set.Ioo (u + v - 2 * (l : ℝ) - 2) (u + v - 2 * (l : ℝ)) := fun l hl ↦ by
    dsimp only [Set.mem_ofPred_eq, posFlipPred] at hl
    have hcomm : P.eval (u + v - 2 * (l : ℝ) - 2) * P.eval (u + v - 2 * (l : ℝ)) < 0 := by
      linarith [mul_comm (P.eval (u + v - 2 * (l : ℝ))) (P.eval (u + v - 2 * (l : ℝ) - 2))]
    obtain ⟨r, hr_mem, hr_eq⟩ := exists_root_Ioo_of_eval_mul_lt (by linarith) hcomm
    exact ⟨r, (mem_realZeroSet_iff hP).mpr hr_eq, hr_mem⟩
  choose f hf_mem hf_Ioo using fun l (hl : l ∈ {l : ℕ | posFlipPred v u P l}) ↦ hex l hl
  refine Set.Finite.of_injOn (f :=
    fun l ↦ if hl : l ∈ {l : ℕ | posFlipPred v u P l} then f l hl else 0)
    (fun l hl ↦ by simp only [hl, ↓reduceDIte]; exact hf_mem l hl)
    (fun l₁ hl₁ l₂ hl₂ heq ↦ ?_) (realZeroSet P).finite_toSet
  simp only [hl₁, hl₂, ↓reduceDIte] at heq
  have h1 := hf_Ioo l₁ hl₁; have h2 := hf_Ioo l₂ hl₂; rw [heq] at h1
  rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · have : (l₁ : ℝ) + 1 ≤ (l₂ : ℝ) := by exact_mod_cast hlt
    linarith [h1.1, h2.2]
  · rfl
  · have : (l₂ : ℝ) + 1 ≤ (l₁ : ℝ) := by exact_mod_cast hgt
    linarith [h1.2, h2.1]

/-- Equivalence between `negFlipPred v u P l` and `posFlipPred v u (P.comp (-X)) l`. -/
theorem negFlipPred_iff_posFlipPred_comp_neg (v u : ℝ) (P : ℝ[X]) (l : ℕ) :
    negFlipPred v u P l ↔ posFlipPred v u (P.comp (-X)) l := by
  simp only [negFlipPred, posFlipPred, eval_comp, eval_neg, eval_X]
  rw [show -(u + v - 2 * (l : ℝ)) = -u - v + 2 * (l : ℝ) by ring,
    show -(u + v - 2 * (l : ℝ) - 2) = -u - v + 2 * (l : ℝ) + 2 by ring]

/-- The sign-change set `\mathcal{H}^-` is finite. -/
theorem finite_negFlipPred (v u : ℝ) (P : ℝ[X]) : Set.Finite {l : ℕ | negFlipPred v u P l} := by
  convert finite_posFlipPred v u (P.comp (-X)) using 2; ext l
  exact negFlipPred_iff_posFlipPred_comp_neg v u P l

/-- Finite set `\mathcal{H}^+` of positive-zero sign-change indices. -/
def posFlipFinset (v u : ℝ) (P : ℝ[X]) : Finset ℕ := (finite_posFlipPred v u P).toFinset

/-- Finite set `\mathcal{H}^-` of `(-\infty, -1)`-zero sign-change indices. -/
def negFlipFinset (v u : ℝ) (P : ℝ[X]) : Finset ℕ := (finite_negFlipPred v u P).toFinset

/-- Membership in `posFlipFinset v u P`. -/
@[simp] theorem mem_posFlipFinset_iff {v u : ℝ} {P : ℝ[X]} {l : ℕ} :
    l ∈ posFlipFinset v u P ↔ posFlipPred v u P l := by simp [posFlipFinset]

/-- Membership in `negFlipFinset v u P`. -/
@[simp] theorem mem_negFlipFinset_iff {v u : ℝ} {P : ℝ[X]} {l : ℕ} :
    l ∈ negFlipFinset v u P ↔ negFlipPred v u P l := by simp [negFlipFinset]

/-- Cardinality `N^+ = |\mathcal{H}^+|`. -/
def posFlipCount (v u : ℝ) (P : ℝ[X]) : ℕ := (posFlipFinset v u P).card

/-- Definitional unfolding of `posFlipCount`. -/
theorem posFlipCount_def (v u : ℝ) (P : ℝ[X]) :
    posFlipCount v u P = (posFlipFinset v u P).card := rfl

/-- Cardinality `N^- = |\mathcal{H}^-|`. -/
def negFlipCount (v u : ℝ) (P : ℝ[X]) : ℕ := (negFlipFinset v u P).card

/-- Definitional unfolding of `negFlipCount`. -/
theorem negFlipCount_def (v u : ℝ) (P : ℝ[X]) :
    negFlipCount v u P = (negFlipFinset v u P).card := rfl

/-- `negFlipCount (-v) u (charPoly γ K)` equals
`posFlipCount (-v) u (charPoly (fun j ↦ (-1)^j * γ j) K)`. -/
theorem negFlipCount_charPoly_eq_posFlipCount_alt (v u : ℝ) (γ : ℕ → ℝ) (K : ℕ) :
    negFlipCount (-v) u (charPoly γ K) =
      posFlipCount (-v) u (charPoly (fun j ↦ (-1 : ℝ) ^ j * γ j) K) := by
  have hfin : negFlipFinset (-v) u (charPoly γ K) =
      posFlipFinset (-v) u (charPoly (fun j ↦ (-1 : ℝ) ^ j * γ j) K) := by
    ext l; simp only [mem_negFlipFinset_iff, mem_posFlipFinset_iff, negFlipPred, posFlipPred,
      eval_charPoly]
    have heval : ∀ t : ℝ, (∑ j ∈ range (K + 1), ((-1 : ℝ) ^ j * γ j) * (-t) ^ (K - j)) =
        (-1 : ℝ) ^ K * ∑ j ∈ range (K + 1), γ j * t ^ (K - j) := fun t ↦ by
      rw [Finset.mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
      have hjK := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (K - j) = (-1 : ℝ) ^ K := by
        rw [← pow_add, Nat.add_sub_of_le hjK]
      rw [neg_eq_neg_one_mul, mul_pow]; linear_combination γ j * t ^ (K - j) * hpow
    have hsq : ((-1 : ℝ) ^ K) * ((-1 : ℝ) ^ K) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hlhs : (∑ j ∈ range (K + 1), (-1 : ℝ) ^ j * γ j * (u + -v - 2 * (l : ℝ)) ^ (K - j)) *
        (∑ j ∈ range (K + 1), (-1 : ℝ) ^ j * γ j * (u + -v - 2 * (l : ℝ) - 2) ^ (K - j)) =
        (∑ j ∈ range (K + 1), γ j * (-u - -v + 2 * (l : ℝ)) ^ (K - j)) *
        (∑ j ∈ range (K + 1), γ j * (-u - -v + 2 * (l : ℝ) + 2) ^ (K - j)) := by
      have ha : (∑ j ∈ range (K + 1), (-1 : ℝ) ^ j * γ j * (u + -v - 2 * (l : ℝ)) ^ (K - j)) =
          (-1 : ℝ) ^ K * ∑ j ∈ range (K + 1), γ j * (-u - -v + 2 * (l : ℝ)) ^ (K - j) := by
        rw [show u + -v - 2 * (l : ℝ) = -(-u - -v + 2 * (l : ℝ)) by ring]
        exact heval (-u - -v + 2 * (l : ℝ))
      have hb : (∑ j ∈ range (K + 1), (-1 : ℝ) ^ j * γ j * (u + -v - 2 * (l : ℝ) - 2) ^ (K - j)) =
          (-1 : ℝ) ^ K * ∑ j ∈ range (K + 1), γ j * (-u - -v + 2 * (l : ℝ) + 2) ^ (K - j) := by
        rw [show u + -v - 2 * (l : ℝ) - 2 = -(-u - -v + 2 * (l : ℝ) + 2) by ring]
        exact heval (-u - -v + 2 * (l : ℝ) + 2)
      rw [ha, hb]; linear_combination
        (∑ j ∈ range (K + 1), γ j * (-u - -v + 2 * (l : ℝ)) ^ (K - j)) *
        (∑ j ∈ range (K + 1), γ j * (-u - -v + 2 * (l : ℝ) + 2) ^ (K - j)) * hsq
    rw [hlhs]
  simp [negFlipCount, posFlipCount, hfin]

/-- 1-indexed increasing enumeration `h_1 < \dots < h_{N^+}` of `\mathcal{H}^+`
(defaulting to `0` outside `1 ≤ j ≤ N^+`). -/
def posFlipEnum (v u : ℝ) (P : ℝ[X]) (j : ℕ) : ℕ :=
  if hj : 1 ≤ j ∧ j ≤ posFlipCount v u P then
    (posFlipFinset v u P).orderEmbOfFin rfl ⟨j - 1, by simp only [posFlipCount] at hj; omega⟩
  else 0

/-- Definitional unfolding of `posFlipEnum`. -/
theorem posFlipEnum_def (v u : ℝ) (P : ℝ[X]) (j : ℕ) :
    posFlipEnum v u P j =
      if hj : 1 ≤ j ∧ j ≤ posFlipCount v u P then
        (posFlipFinset v u P).orderEmbOfFin rfl ⟨j - 1, by simp only [posFlipCount] at hj; omega⟩
      else 0 := rfl

/-- Every `posFlipEnum v u P j` for `1 ≤ j ≤ posFlipCount v u P` lies in `posFlipFinset v u P`. -/
theorem posFlipEnum_mem {v u : ℝ} {P : ℝ[X]} {j : ℕ} (hj : 1 ≤ j ∧ j ≤ posFlipCount v u P) :
    posFlipEnum v u P j ∈ posFlipFinset v u P := by
  simp only [posFlipEnum_def, hj]; exact orderEmbOfFin_mem _ _ _

/-- `posFlipEnum v u P` is strictly increasing on `Icc 1 (posFlipCount v u P)`. -/
theorem strictMonoOn_posFlipEnum (v u : ℝ) (P : ℝ[X]) :
    StrictMonoOn (posFlipEnum v u P) (Icc 1 (posFlipCount v u P)) := fun i hi j hj hij ↦ by
  have hi' := mem_Icc.mp hi; have hj' := mem_Icc.mp hj
  simp only [posFlipEnum_def, hi', hj']
  exact ((posFlipFinset v u P).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

/-- The image of `Icc 1 (posFlipCount v u P)` under `posFlipEnum v u P` is `posFlipFinset v u P`. -/
theorem image_posFlipEnum (v u : ℝ) (P : ℝ[X]) :
    (Icc 1 (posFlipCount v u P)).image (posFlipEnum v u P) = posFlipFinset v u P := by
  refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact posFlipEnum_mem (mem_Icc.mp hj)
  · rw [card_image_of_injOn (strictMonoOn_posFlipEnum v u P).injOn, Nat.card_Icc]
    dsimp only [posFlipCount]; omega

/-- 1-indexed increasing enumeration `g_1 < g_2 < \dots` of `\mathcal{G}^+ = \mathbb{N} \setminus
\mathcal{H}^+` (defaulting to `0` at `j = 0`). -/
def posNonFlipEnum (v u : ℝ) (P : ℝ[X]) (j : ℕ) : ℕ :=
  if 1 ≤ j then Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l) (j - 1) else 0

/-- Definitional unfolding of `posNonFlipEnum`. -/
theorem posNonFlipEnum_def (v u : ℝ) (P : ℝ[X]) (j : ℕ) :
    posNonFlipEnum v u P j =
      if 1 ≤ j then Nat.nth (fun l : ℕ ↦ ¬ posFlipPred v u P l) (j - 1) else 0 := rfl

private lemma infinite_not_posFlipPred (v u : ℝ) (P : ℝ[X]) :
    (Set.ofPred (fun l : ℕ ↦ ¬ posFlipPred v u P l)).Infinite := by
  have huniv : Set.ofPred (fun l : ℕ ↦ ¬ posFlipPred v u P l) =
      Set.univ \ {l : ℕ | posFlipPred v u P l} := by ext l; simp
  rw [huniv]; exact Set.infinite_univ.sdiff (finite_posFlipPred v u P)

/-- Every `posNonFlipEnum v u P j` for `1 ≤ j` satisfies `¬ posFlipPred v u P`. -/
theorem not_posFlipPred_posNonFlipEnum {v u : ℝ} {P : ℝ[X]} {j : ℕ} (hj : 1 ≤ j) :
    ¬ posFlipPred v u P (posNonFlipEnum v u P j) := by
  simp only [posNonFlipEnum_def, hj, ↓reduceIte]
  exact Nat.nth_mem_of_infinite (infinite_not_posFlipPred v u P) (j - 1)

/-- `posNonFlipEnum v u P` is strictly increasing on `{j | 1 ≤ j}`. -/
theorem strictMonoOn_posNonFlipEnum (v u : ℝ) (P : ℝ[X]) :
    StrictMonoOn (posNonFlipEnum v u P) {j : ℕ | 1 ≤ j} := fun i hi j hj hij ↦ by
  have hi' : 1 ≤ i := hi; have hj' : 1 ≤ j := hj
  simp only [posNonFlipEnum_def, hi', hj', ↓reduceIte]
  exact (Nat.nth_strictMono (infinite_not_posFlipPred v u P)) (by omega)

/-- For every `l : ℕ` with `¬ posFlipPred v u P l`, there is `j ≥ 1` with
`posNonFlipEnum v u P j = l`. -/
theorem exists_posNonFlipEnum_eq {v u : ℝ} {P : ℝ[X]} {l : ℕ} (hl : ¬ posFlipPred v u P l) :
    ∃ j ≥ 1, posNonFlipEnum v u P j = l := by
  have hmem : l ∈ Set.range (Nat.nth (fun k : ℕ ↦ ¬ posFlipPred v u P k)) := by
    rw [Nat.range_nth_of_infinite (infinite_not_posFlipPred v u P)]; exact hl
  obtain ⟨k, rfl⟩ := hmem; exact ⟨k + 1, by omega, by simp [posNonFlipEnum_def]⟩

end LinCombDefinitionsAndOperator

section Lemma61AndSymmetries

private lemma card_realZeroSet_lt_gkpStepOp {v u : ℝ} (h : |v| + u < 0) {p : ℝ[X]} (hp : p ≠ 0) :
    (realZeroSet p).card < (realZeroSet (gkpStepOp v u p)).card := by
  set q := gkpStepOp v u p; have hq : q ≠ 0 := gkpStepOp_ne_zero h hp
  set S : Finset ℝ := realZeroSet p ∪ {-1, 1}
  have hm1_ne_p1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hM2 : 2 ≤ S.card := (card_pair hm1_ne_p1).symm.trans_le (card_le_card subset_union_right)
  set emb : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hex : ∀ i : Fin (S.card - 1),
      ∃ r ∈ Set.Ioo (emb ⟨i.1, by omega⟩) (emb ⟨i.1 + 1, by omega⟩), q.eval r = 0 := fun i ↦ by
    refine exists_root_gkpStepOp_Ioo_of_consecutive h hp
      (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
      (orderEmbOfFin_mem S rfl _) (orderEmbOfFin_mem S rfl _) fun x hx hxS ↦ ?_
    obtain ⟨k, rfl⟩ := (range_orderEmbOfFin S rfl ▸ hxS : x ∈ Set.range emb)
    have hk1 := Fin.lt_def.mp (emb.lt_iff_lt.mp hx.1)
    have hk2 := Fin.lt_def.mp (emb.lt_iff_lt.mp hx.2)
    dsimp only at hk1 hk2; omega
  choose r hr_mem hr_eval using hex
  have hr_sm : StrictMono r := fun i j hij ↦ by
    have := emb.monotone
      (show (⟨i.1 + 1, by omega⟩ : Fin S.card) ≤ ⟨j.1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    linarith [(hr_mem i).2, (hr_mem j).1]
  let R₀ : Finset ℝ := Finset.univ.image r
  have hR₀_card : R₀.card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ hr_sm.injective, Finset.card_univ, Fintype.card_fin]
  have hR₀_not_S : ∀ x ∈ R₀, x ∉ S := fun x hx hxS ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk⟩ := (range_orderEmbOfFin S rfl ▸ hxS : r i ∈ Set.range emb)
    have hk1 := Fin.lt_def.mp (emb.lt_iff_lt.mp (hk ▸ (hr_mem i).1))
    have hk2 := Fin.lt_def.mp (emb.lt_iff_lt.mp (hk ▸ (hr_mem i).2))
    dsimp only at hk1 hk2; omega
  let B : Finset ℝ := realZeroSet p ∩ {-1, 1}
  have hdisj : Disjoint R₀ B := Finset.disjoint_left.mpr fun x hxR hxB ↦
    hR₀_not_S x hxR ((Finset.inter_subset_right.trans subset_union_right) hxB)
  have hsub_q : R₀ ∪ B ⊆ realZeroSet q := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxR | hxB
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR; exact (mem_realZeroSet_iff hq).mpr (hr_eval i)
    · obtain ⟨hxp, hbpm⟩ := Finset.mem_inter.mp hxB
      have hxsq : 1 - x ^ 2 = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbpm;
        rcases hbpm with rfl | rfl <;> norm_num
      refine (mem_realZeroSet_iff hq).mpr ?_
      rw [eval_gkpStepOp, hxsq, (mem_realZeroSet_iff hp).mp hxp]; ring
  have hcard_id : S.card + B.card = (realZeroSet p).card + 2 := by
    simpa only [S, B, card_pair hm1_ne_p1] using
      Finset.card_union_add_card_inter (realZeroSet p) ({-1, 1} : Finset ℝ)
  have hunion_card : (R₀ ∪ B).card = (S.card - 1) + B.card := by
    rw [Finset.card_union_of_disjoint hdisj, hR₀_card]
  have hle : (S.card - 1) + B.card ≤ (realZeroSet q).card :=
    hunion_card ▸ Finset.card_le_card hsub_q
  omega

/-- **Lemma 6.1 (1)** (`\label{hqj2-1}`): if `|v| + u < 0` and `p ≠ 0`, then
`\tilde{\Lambda}_{v, u}(p)` has strictly more distinct real zeros than `p`. -/
theorem card_realZeroSet_lt_shiftedGkpStepOp {v u : ℝ} (h : |v| + u < 0) {p : ℝ[X]} (hp : p ≠ 0) :
    (realZeroSet p).card < (realZeroSet (shiftedGkpStepOp v u p)).card := by
  let q₀ : ℝ[X] := p.comp (C (1 / 2 : ℝ) * (X - 1))
  have hq₀_comp : q₀.comp (C 2 * X + 1) = p := comp_affineShift_unshift p
  have hq₀_ne : q₀ ≠ 0 := fun hz ↦ hp (by rw [← hq₀_comp, hz, zero_comp])
  have hstep : shiftedGkpStepOp v u p = (gkpStepOp v u q₀).comp (C 2 * X + 1) := by
    conv_lhs => rw [← hq₀_comp]; exact shiftedGkpStepOp_comp v u q₀
  conv_lhs => rw [← hq₀_comp]
  rw [realZeroSet_comp_affineShift hq₀_ne, hstep,
    realZeroSet_comp_affineShift (gkpStepOp_ne_zero h hq₀_ne),
    card_image_of_injective _ (fun a b hab ↦ by linarith),
    card_image_of_injective _ (fun a b hab ↦ by linarith)]
  exact card_realZeroSet_lt_gkpStepOp h hq₀_ne

/-- **Lemma 6.1 (2)** (`\label{hqj2-2}`, step form): for `n ≥ K`,
`q_{n+1}^{v, u} = \tilde{\Lambda}_{v, u}(q_n^{v, u})`. -/
theorem gkpLinComb_succ (v u : ℝ) (γ : ℕ → ℝ) {K n : ℕ} (hn : K ≤ n) :
    gkpLinComb v u γ K (n + 1) = shiftedGkpStepOp v u (gkpLinComb v u γ K n) := by
  have hsum_op : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
      shiftedGkpStepOp v u (∑ j ∈ s, f j) = ∑ j ∈ s, shiftedGkpStepOp v u (f j) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp [shiftedGkpStepOp_def]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, shiftedGkpStepOp_add, ih]
  rw [gkpLinComb_def, gkpLinComb_def, hsum_op]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [shiftedGkpStepOp_C_mul, show n + 1 - j = (n - j) + 1 by omega, shiftedGkpSeq_succ]; rfl

/-- **Lemma 6.1 (2)** (`\label{hqj2-2}`, iterate form): for `n ≥ K`,
`q_n^{v, u} = \tilde{\Lambda}_{v, u}^{n - K}(q_K^{v, u})`. -/
theorem gkpLinComb_eq_iterate (v u : ℝ) (γ : ℕ → ℝ) {K n : ℕ} (hn : K ≤ n) :
    gkpLinComb v u γ K n = (shiftedGkpStepOp v u)^[n - K] (gkpLinComb v u γ K K) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ← ih, ← add_assoc,
      gkpLinComb_succ v u γ (Nat.le_add_right K d)]

/-- **Lemma 6.1 (3)** (`\label{hqj2-3}`): if `|v| + u < 0`, `γ 0 ≠ 0`, and `n ≥ K`, then
`q_n^{v, u}` has at least `n - K` distinct real zeros. -/
theorem sub_le_card_realZeroSet_gkpLinComb {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ} (hγ0 : γ 0 ≠ 0)
    {K n : ℕ} (hn : K ≤ n) :
    n - K ≤ (realZeroSet (gkpLinComb v u γ K n)).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [← add_assoc, gkpLinComb_succ v u γ (Nat.le_add_right K d)]
    have := card_realZeroSet_lt_shiftedGkpStepOp h
      (gkpLinComb_ne_zero_of_abs_add_lt h hγ0 (Nat.le_add_right K d))
    omega

/-- Operator preservation of real simple zeros: if `|v| + u < 0` and `p` has only simple real
zeros, then so does `\tilde{\Lambda}_{v, u}(p)`. -/
theorem allRealSimpleZeros_shiftedGkpStepOp {v u : ℝ} (h : |v| + u < 0) {p : ℝ[X]}
    (hp : AllRealSimpleZeros p) :
    AllRealSimpleZeros (shiftedGkpStepOp v u p) := by
  let q₀ : ℝ[X] := p.comp (C (1 / 2 : ℝ) * (X - 1))
  have hq₀_comp : q₀.comp (C 2 * X + 1) = p := comp_affineShift_unshift p
  obtain ⟨hq₀_ne, hq₀_card⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp
    ((allRealSimpleZeros_comp_affineShift_iff q₀).mp (by rwa [hq₀_comp]))
  have hlt := card_realZeroSet_lt_gkpStepOp h hq₀_ne
  have hle1 : (realZeroSet (gkpStepOp v u q₀)).card ≤ (gkpStepOp v u q₀).natDegree := by
    rw [realZeroSet_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have hle2 := natDegree_gkpStepOp_le v u q₀
  have hstep : shiftedGkpStepOp v u p = (gkpStepOp v u q₀).comp (C 2 * X + 1) := by
    conv_lhs => rw [← hq₀_comp]; exact shiftedGkpStepOp_comp v u q₀
  rw [hstep, allRealSimpleZeros_comp_affineShift_iff]
  exact allRealSimpleZeros_iff_card_eq_natDegree.mpr ⟨gkpStepOp_ne_zero h hq₀_ne, by omega⟩

/-- **Lemma 6.1 (4)** (`\label{hqj2-4}`): if `|v| + u < 0`, `n₀ ≥ K`, and `q_{n₀}^{v, u}` has only
simple real zeros, then `q_n^{v, u}` has only simple real zeros for all `n ≥ n₀`. -/
theorem allRealSimpleZeros_gkpLinComb_of_le {v u : ℝ} (h : |v| + u < 0) (γ : ℕ → ℝ)
    {K n₀ n : ℕ} (hn₀ : K ≤ n₀) (hsimple : AllRealSimpleZeros (gkpLinComb v u γ K n₀))
    (hn : n₀ ≤ n) :
    AllRealSimpleZeros (gkpLinComb v u γ K n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction d with
  | zero => simpa using hsimple
  | succ d ih =>
    rw [← add_assoc, gkpLinComb_succ v u γ (le_trans hn₀ (Nat.le_add_right n₀ d))]
    exact allRealSimpleZeros_shiftedGkpStepOp h ih

/-- Regional interlacing under `\tilde{\Lambda}_{v, u}`: if `|v| + u < 0`, `p` has only simple
real zeros, and `p(-1) ≠ 0`, `p(0) ≠ 0`, then `\tilde{\Lambda}_{v, u}(p)` also does not vanish at
`-1` or `0`, its zeros in `(-1, 0)` interlace those of `p` in `(-1, 0)`, its zeros in `(0, +∞)`
interlace those of `p` in `(0, +∞)`, and the zeros of `p` in `(-∞, -1)` interlace those of
`\tilde{\Lambda}_{v, u}(p)` in `(-∞, -1)`. -/
theorem shiftedGkpStepOp_regional_interlaces {v u : ℝ} (h : |v| + u < 0) {p : ℝ[X]}
    (hp : AllRealSimpleZeros p) (hpm1 : p.eval (-1) ≠ 0) (hp0 : p.eval 0 ≠ 0) :
    let q := shiftedGkpStepOp v u p
    q.eval (-1) ≠ 0 ∧ q.eval 0 ≠ 0 ∧
      Interlaces {x ∈ realZeroSet q | -1 < x ∧ x < 0} {x ∈ realZeroSet p | -1 < x ∧ x < 0} ∧
      Interlaces {x ∈ realZeroSet q | 0 < x} {x ∈ realZeroSet p | 0 < x} ∧
      Interlaces {x ∈ realZeroSet p | x < -1} {x ∈ realZeroSet q | x < -1} := by
  dsimp only
  let p₀ : ℝ[X] := p.comp (C (1 / 2 : ℝ) * (X - 1))
  have hp₀_comp : p₀.comp (C 2 * X + 1) = p := comp_affineShift_unshift p
  obtain ⟨hp₀_ne, hp₀_card⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp
    ((allRealSimpleZeros_comp_affineShift_iff p₀).mp (by rwa [hp₀_comp]))
  let q₀ : ℝ[X] := gkpStepOp v u p₀
  have hstep : shiftedGkpStepOp v u p = q₀.comp (C 2 * X + 1) := by
    conv_lhs => rw [← hp₀_comp]; exact shiftedGkpStepOp_comp v u p₀
  obtain ⟨hq₀_ne, hq₀_card⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp
    ((allRealSimpleZeros_comp_affineShift_iff q₀).mp (hstep ▸ allRealSimpleZeros_shiftedGkpStepOp h
      hp))
  have hlt := card_realZeroSet_lt_gkpStepOp h hp₀_ne
  have hle2 := natDegree_gkpStepOp_le v u p₀
  have hq₀_deg : q₀.natDegree = p₀.natDegree + 1 := by dsimp only [q₀] at hq₀_card ⊢; omega
  have hp₀m1 : p₀.eval (-1) ≠ 0 := fun hz ↦ hpm1 (by
    rw [← hp₀_comp, eval_comp]; convert hz using 2; norm_num)
  have hp₀1 : p₀.eval 1 ≠ 0 := fun hz ↦ hp0 (by
    rw [← hp₀_comp, eval_comp]; convert hz using 2; norm_num)
  set S : Finset ℝ := realZeroSet p₀ ∪ {-1, 1}
  have hdisj_S : Disjoint (realZeroSet p₀) {-1, 1} := Finset.disjoint_left.mpr fun x hxp hxb ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxb
    rcases hxb with rfl | rfl
    · exact hp₀m1 ((mem_realZeroSet_iff hp₀_ne).mp hxp)
    · exact hp₀1 ((mem_realZeroSet_iff hp₀_ne).mp hxp)
  have hS_card : S.card = p₀.natDegree + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_S, hp₀_card, card_pair (by norm_num)]
  set emb : Fin (p₀.natDegree + 2) ↪o ℝ := S.orderEmbOfFin hS_card
  have hex : ∀ i : Fin (p₀.natDegree + 1),
      ∃ r ∈ Set.Ioo (emb ⟨i.1, by omega⟩) (emb ⟨i.1 + 1, by omega⟩), q₀.eval r = 0 := fun i ↦ by
    refine exists_root_gkpStepOp_Ioo_of_consecutive h hp₀_ne
      (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
      (orderEmbOfFin_mem S hS_card _) (orderEmbOfFin_mem S hS_card _) fun x hx hxS ↦ ?_
    obtain ⟨k, rfl⟩ := (range_orderEmbOfFin S hS_card ▸ hxS : x ∈ Set.range emb)
    have hk1 := Fin.lt_def.mp (emb.lt_iff_lt.mp hx.1)
    have hk2 := Fin.lt_def.mp (emb.lt_iff_lt.mp hx.2)
    dsimp only at hk1 hk2; omega
  choose r hr_mem hr_eval using hex
  have hr_sm : StrictMono r := fun i j hij ↦ by
    have := emb.monotone (show (⟨i.1 + 1, by omega⟩ : Fin (p₀.natDegree + 2)) ≤ ⟨j.1, by omega⟩
      from Fin.mk_le_mk.mpr (by omega))
    linarith [(hr_mem i).2, (hr_mem j).1]
  have hq₀_eq_img : realZeroSet q₀ = Finset.univ.image r := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_realZeroSet_iff hq₀_ne).mpr (hr_eval i)
    · rw [Finset.card_image_of_injective _ hr_sm.injective, Finset.card_univ, Fintype.card_fin,
        hq₀_card, hq₀_deg]
  obtain ⟨km1, hkm1⟩ := (range_orderEmbOfFin S hS_card ▸
    Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl rfl)) : (-1 : ℝ) ∈ Set.range emb)
  obtain ⟨kp1, hkp1⟩ := (range_orderEmbOfFin S hS_card ▸ Finset.mem_union_right _
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))) : (1 : ℝ) ∈ Set.range emb)
  have hkm1_lt_kp1 : km1.1 < kp1.1 := emb.lt_iff_lt.mp (by rw [hkm1, hkp1]; norm_num)
  have hkm1_lt_deg : km1.1 ≤ p₀.natDegree + 1 := Nat.lt_succ_iff.mp km1.2
  have hkp1_lt_deg : kp1.1 ≤ p₀.natDegree + 1 := Nat.lt_succ_iff.mp kp1.2
  have hzero_p : realZeroSet p = (realZeroSet p₀).image (fun y ↦ (y - 1) / 2) :=
    hp₀_comp ▸ realZeroSet_comp_affineShift hp₀_ne
  have hzero_q : realZeroSet (shiftedGkpStepOp v u p) =
      (realZeroSet q₀).image (fun y ↦ (y - 1) / 2) :=
    hstep ▸ realZeroSet_comp_affineShift hq₀_ne
  have hfilt_aff : ∀ (s : Finset ℝ) (P : ℝ → Prop) [DecidablePred P]
      (Q : ℝ → Prop) [DecidablePred Q], (∀ x : ℝ, P ((x - 1) / 2) ↔ Q x) →
      (s.image (fun y ↦ (y - 1) / 2)).filter P = (s.filter Q).image (fun y ↦ (y - 1) / 2) := by
    intro s P _ Q _ hPQ; ext y; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨by rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, (hPQ x).mp hy⟩, rfl⟩,
      by rintro ⟨x, ⟨hx, hxQ⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (hPQ x).mpr hxQ⟩⟩
  have hord_eq : ∀ {m : ℕ} (W : Finset ℝ) (f : Fin m → ℝ) (hf : StrictMono f)
      (hW : W = Finset.univ.image f) (hm : W.card = m) (i : Fin W.card),
      W.orderEmbOfFin rfl i = f ⟨i.1, by omega⟩ := fun {m} W f hf hW hm i ↦ by
    have hmem : ∀ k : Fin W.card, f ⟨k.1, by omega⟩ ∈ W := fun k ↦ by
      rw [Finset.ext_iff.mp hW]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    exact (congrFun (Finset.orderEmbOfFin_unique (s := W) (h := rfl)
      (f := fun k : Fin W.card ↦ f ⟨k.1, by omega⟩) hmem
      (fun a b hab ↦ hf (Fin.mk_lt_mk.mpr hab))) i).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep, eval_comp, eval_gkpStepOp]; norm_num
    have : v + -u ≠ 0 := by have := neg_le_abs v; linarith
    exact ⟨this, hp₀m1⟩
  · rw [hstep, eval_comp, eval_gkpStepOp]; norm_num
    have : v + u ≠ 0 := by have := le_abs_self v; linarith
    exact ⟨this, hp₀1⟩
  · have hP_mid : ∀ x : ℝ, (-1 < (x - 1) / 2 ∧ (x - 1) / 2 < 0) ↔ (-1 < x ∧ x < 1) :=
      fun x ↦ ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
    let Q := fun x : ℝ ↦ -1 < x ∧ x < 1
    let fp : Fin (kp1.1 - km1.1 - 1) → ℝ := fun k ↦ emb ⟨km1.1 + 1 + k.1, by omega⟩
    let fq : Fin (kp1.1 - km1.1) → ℝ := fun k ↦ r ⟨km1.1 + k.1, by omega⟩
    have hfp : StrictMono fp := fun a b hab ↦ emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hfq : StrictMono fq := fun a b hab ↦ hr_sm (Fin.mk_lt_mk.mpr (by omega))
    have hp_eq : (realZeroSet p₀).filter Q = Finset.univ.image fp := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hx, hx1, hx2⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨j, hj⟩ := (range_orderEmbOfFin S hS_card ▸ Finset.mem_union_left _ hx :
          x ∈ Set.range emb)
        have h1 : km1.1 < j.1 := emb.lt_iff_lt.mp (by rw [hkm1, hj]; exact hx1)
        have h2 : j.1 < kp1.1 := emb.lt_iff_lt.mp (by rw [hkp1, hj]; exact hx2)
        exact ⟨⟨j.1 - (km1.1 + 1), by omega⟩, (congrArg emb (Fin.ext (by dsimp; omega))).trans hj⟩
      · have h1 := emb.strictMono (show km1 < ⟨km1.1 + 1 + k.1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))
        have h2 := emb.strictMono (show ⟨km1.1 + 1 + k.1, by omega⟩ < kp1 from
          Fin.mk_lt_mk.mpr (by omega))
        rcases Finset.mem_union.mp (orderEmbOfFin_mem S hS_card ⟨km1.1 + 1 + k.1, by omega⟩) with
          hxp | hxb
        · exact ⟨hk ▸ hxp, by rw [← hk]; exact ⟨by rw [← hkm1]; exact h1, by rw [← hkp1]; exact h2⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxb
          exfalso; rcases hxb with hm1 | hp1 <;> linarith [hkm1, hkp1]
    have hq_eq : (realZeroSet q₀).filter Q = Finset.univ.image fq := by
      ext x; simp only [hq₀_eq_img, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨i, hi⟩, hx1, hx2⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · have hge : km1.1 ≤ i.1 := by
          by_contra hlti; push Not at hlti
          have := emb.monotone (show ⟨i.1 + 1, by omega⟩ ≤ km1 from Fin.mk_le_mk.mpr (by omega))
          linarith [(hr_mem i).2, hkm1, hi]
        have hlt2 : i.1 < kp1.1 := by
          by_contra hge2; push Not at hge2
          have := emb.monotone (show kp1 ≤ ⟨i.1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
          linarith [(hr_mem i).1, hkp1, hi]
        exact ⟨⟨i.1 - km1.1, by omega⟩, (congrArg r (Fin.ext (by dsimp; omega))).trans hi⟩
      · have h1 := emb.monotone (show km1 ≤ ⟨km1.1 + k.1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))
        have h2 := emb.monotone (show ⟨km1.1 + k.1 + 1, by omega⟩ ≤ kp1 from
          Fin.mk_le_mk.mpr (by omega))
        have hm := hr_mem ⟨km1.1 + k.1, by omega⟩; dsimp only at hm
        exact ⟨⟨⟨km1.1 + k.1, by omega⟩, hk⟩, by rw [← hk]; exact ⟨by linarith [hm.1, hkm1],
          by linarith [hm.2, hkp1]⟩⟩
    have hcp : ((realZeroSet p₀).filter Q).card = kp1.1 - km1.1 - 1 := by
      rw [hp_eq, Finset.card_image_of_injective _ hfp.injective, Finset.card_univ, Fintype.card_fin]
    have hcq : ((realZeroSet q₀).filter Q).card = kp1.1 - km1.1 := by
      rw [hq_eq, Finset.card_image_of_injective _ hfq.injective, Finset.card_univ, Fintype.card_fin]
    have hinter : Interlaces ((realZeroSet q₀).filter Q) ((realZeroSet p₀).filter Q) := by
      refine ⟨Or.inr (by omega), fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [hord_eq _ fq hfq hq_eq hcq ⟨i.1, by omega⟩, hord_eq _ fp hfp hp_eq hcp i]
        have hm := (hr_mem ⟨km1.1 + i.1, by omega⟩).2; dsimp only [fq, fp] at hm ⊢
        convert hm using 2; exact Fin.ext (by dsimp; omega)
      · rw [hord_eq _ fp hfp hp_eq hcp ⟨i.1, by omega⟩,
          hord_eq _ fq hfq hq_eq hcq ⟨i.1 + 1, by omega⟩]
        have hm := (hr_mem ⟨km1.1 + i.1 + 1, by omega⟩).1; dsimp only [fq, fp] at hm ⊢
        convert hm using 2; exact Fin.ext (by dsimp; omega)
    rw [hzero_q, hzero_p, hfilt_aff _ _ _ hP_mid, hfilt_aff _ _ _ hP_mid]
    exact interlaces_image_strictMono (fun a b hab ↦ by linarith) hinter
  · have hP_pos : ∀ x : ℝ, (0 < (x - 1) / 2) ↔ (1 < x) :=
      fun x ↦ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    let Q := fun x : ℝ ↦ 1 < x
    let fp : Fin (p₀.natDegree + 1 - kp1.1) → ℝ := fun k ↦ emb ⟨kp1.1 + 1 + k.1, by omega⟩
    let fq : Fin (p₀.natDegree + 1 - kp1.1) → ℝ := fun k ↦ r ⟨kp1.1 + k.1, by omega⟩
    have hfp : StrictMono fp := fun a b hab ↦ emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hfq : StrictMono fq := fun a b hab ↦ hr_sm (Fin.mk_lt_mk.mpr (by omega))
    have hp_eq : (realZeroSet p₀).filter Q = Finset.univ.image fp := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hx, hx1⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨j, hj⟩ := (range_orderEmbOfFin S hS_card ▸ Finset.mem_union_left _ hx :
          x ∈ Set.range emb)
        have h1 : kp1.1 < j.1 := emb.lt_iff_lt.mp (by rw [hkp1, hj]; exact hx1)
        have hj2 := Nat.lt_succ_iff.mp j.2
        exact ⟨⟨j.1 - (kp1.1 + 1), by omega⟩, (congrArg emb (Fin.ext (by dsimp; omega))).trans hj⟩
      · have h1 := emb.strictMono (show kp1 < ⟨kp1.1 + 1 + k.1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))
        rcases Finset.mem_union.mp (orderEmbOfFin_mem S hS_card ⟨kp1.1 + 1 + k.1, by omega⟩) with
          hxp | hxb
        · exact ⟨hk ▸ hxp, by change 1 < x; rw [← hk, ← hkp1]; exact h1⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxb
          exfalso; rcases hxb with hm1 | hp1 <;> linarith [hkp1]
    have hq_eq : (realZeroSet q₀).filter Q = Finset.univ.image fq := by
      ext x; simp only [hq₀_eq_img, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨i, hi⟩, hx1⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · have hge : kp1.1 ≤ i.1 := by
          by_contra hlti; push Not at hlti
          have := emb.monotone (show ⟨i.1 + 1, by omega⟩ ≤ kp1 from Fin.mk_le_mk.mpr (by omega))
          have hx1' : 1 < x := hx1; linarith [(hr_mem i).2, hkp1, hi, hx1']
        exact ⟨⟨i.1 - kp1.1, by omega⟩, (congrArg r (Fin.ext (by dsimp; omega))).trans hi⟩
      · have := emb.monotone (show kp1 ≤ ⟨kp1.1 + k.1, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))
        have hm := hr_mem ⟨kp1.1 + k.1, by omega⟩; dsimp only at hm
        exact ⟨⟨⟨kp1.1 + k.1, by omega⟩, hk⟩, by change 1 < x; rw [← hk]; linarith [hm.1, hkp1]⟩
    have hcp : ((realZeroSet p₀).filter Q).card = p₀.natDegree + 1 - kp1.1 := by
      rw [hp_eq, Finset.card_image_of_injective _ hfp.injective, Finset.card_univ, Fintype.card_fin]
    have hcq : ((realZeroSet q₀).filter Q).card = p₀.natDegree + 1 - kp1.1 := by
      rw [hq_eq, Finset.card_image_of_injective _ hfq.injective, Finset.card_univ, Fintype.card_fin]
    have hinter : Interlaces ((realZeroSet q₀).filter Q) ((realZeroSet p₀).filter Q) := by
      refine ⟨Or.inl (by omega), fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [hord_eq _ fq hfq hq_eq hcq ⟨i.1, by omega⟩, hord_eq _ fp hfp hp_eq hcp i]
        have hm := (hr_mem ⟨kp1.1 + i.1, by omega⟩).2; dsimp only [fq, fp] at hm ⊢
        convert hm using 2; exact Fin.ext (by dsimp; omega)
      · rw [hord_eq _ fp hfp hp_eq hcp ⟨i.1, by omega⟩,
          hord_eq _ fq hfq hq_eq hcq ⟨i.1 + 1, by omega⟩]
        have hm := (hr_mem ⟨kp1.1 + i.1 + 1, by omega⟩).1; dsimp only [fq, fp] at hm ⊢
        convert hm using 2; exact Fin.ext (by dsimp; omega)
    rw [hzero_q, hzero_p, hfilt_aff _ _ _ hP_pos, hfilt_aff _ _ _ hP_pos]
    exact interlaces_image_strictMono (fun a b hab ↦ by linarith) hinter
  · have hP_bot : ∀ x : ℝ, ((x - 1) / 2 < -1) ↔ (x < -1) :=
      fun x ↦ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    let Q := fun x : ℝ ↦ x < -1
    let fp : Fin km1.1 → ℝ := fun k ↦ emb ⟨k.1, by omega⟩
    let fq : Fin km1.1 → ℝ := fun k ↦ r ⟨k.1, by omega⟩
    have hfp : StrictMono fp := fun a b hab ↦ emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hfq : StrictMono fq := fun a b hab ↦ hr_sm (Fin.mk_lt_mk.mpr (by omega))
    have hp_eq : (realZeroSet p₀).filter Q = Finset.univ.image fp := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hx, hx1⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨j, hj⟩ := (range_orderEmbOfFin S hS_card ▸ Finset.mem_union_left _ hx :
          x ∈ Set.range emb)
        exact ⟨⟨j.1, emb.lt_iff_lt.mp (by rw [hkm1, hj]; exact hx1)⟩,
          (congrArg emb (Fin.ext rfl)).trans hj⟩
      · have h1 := emb.strictMono (Fin.mk_lt_mk.mpr k.2 : ⟨k.1, by omega⟩ < km1)
        rcases Finset.mem_union.mp (orderEmbOfFin_mem S hS_card ⟨k.1, by omega⟩) with hxp | hxb
        · exact ⟨hk ▸ hxp, by change x < -1; rw [← hk, ← hkm1]; exact h1⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxb
          exfalso; rcases hxb with hm1 | hp1 <;> linarith [hkm1]
    have hq_eq : (realZeroSet q₀).filter Q = Finset.univ.image fq := by
      ext x; simp only [hq₀_eq_img, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨i, hi⟩, hx1⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · have hlti : i.1 < km1.1 := by
          by_contra hge; push Not at hge
          have := emb.monotone (show km1 ≤ ⟨i.1, by omega⟩ from Fin.mk_le_mk.mpr hge)
          have hx1' : x < -1 := hx1; linarith [(hr_mem i).1, hkm1, hi, hx1']
        exact ⟨⟨i.1, hlti⟩, (congrArg r (Fin.ext rfl)).trans hi⟩
      · have := emb.monotone (show ⟨k.1 + 1, by omega⟩ ≤ km1 from Fin.mk_le_mk.mpr k.2)
        have hm := hr_mem ⟨k.1, by omega⟩; dsimp only at hm
        exact ⟨⟨⟨k.1, by omega⟩, hk⟩, by change x < -1; rw [← hk]; linarith [hm.2, hkm1]⟩
    have hcp : ((realZeroSet p₀).filter Q).card = km1.1 := by
      rw [hp_eq, Finset.card_image_of_injective _ hfp.injective, Finset.card_univ, Fintype.card_fin]
    have hcq : ((realZeroSet q₀).filter Q).card = km1.1 := by
      rw [hq_eq, Finset.card_image_of_injective _ hfq.injective, Finset.card_univ, Fintype.card_fin]
    have hinter : Interlaces ((realZeroSet p₀).filter Q) ((realZeroSet q₀).filter Q) := by
      refine ⟨Or.inl (by omega), fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [hord_eq _ fp hfp hp_eq hcp ⟨i.1, by omega⟩, hord_eq _ fq hfq hq_eq hcq i]
        exact (hr_mem ⟨i.1, by omega⟩).1
      · rw [hord_eq _ fq hfq hq_eq hcq ⟨i.1, by omega⟩,
          hord_eq _ fp hfp hp_eq hcp ⟨i.1 + 1, by omega⟩]
        exact (hr_mem ⟨i.1, by omega⟩).2
    rw [hzero_p, hzero_q, hfilt_aff _ _ _ hP_bot, hfilt_aff _ _ _ hP_bot]
    exact interlaces_image_strictMono (fun a b hab ↦ by linarith) hinter

/-- **Remark 6.1** (`\label{rv0}`, `\eqref{phexz}`): when `P(x) = \prod_{i=1}^K (x - \theta_i)` and
`\phi` is defined by `\eqref{phes}`, `q_n^{v, u}(x) = s_n^{\phi + v, u}(2x + 1)` for all `n ≥ K`. -/
theorem gkpLinComb_eq_comp_gkpSeq_add_const {γ θ : ℕ → ℝ} {K : ℕ}
    (hP : charPoly γ K = ∏ i ∈ Finset.Icc 1 K, (X - C (θ i))) (v u : ℝ) {n : ℕ} (hn : K ≤ n) :
    gkpLinComb v u γ K n =
      (gkpSeq (fun i ↦ truncNegSeq θ K i + v) (fun _ ↦ u) n).comp (C 2 * X + 1) := by
  let φ := fun i ↦ truncNegSeq θ K i + v
  have hφ : ∀ i ≥ K + 1, φ i = v := fun i hi ↦ by simp [φ, truncNegSeq_def]; omega
  obtain ⟨_, _, hlin, _⟩ :=
    gkpSeq_linear_comb_of_eventually_const (v := v) (u := u) (fun _ _ ↦ rfl) hφ
  have hprod_eq : ∏ i ∈ Finset.Icc 1 K, (X + C (φ i - v)) =
      ∑ j ∈ range (K + 1), C (elemSymmSeq (fun i ↦ φ i - v) K j) * X ^ (K - j) := by
    rw [prod_X_add_C_eq_sum_elemSymmSeq, ← Finset.sum_flip]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hP_eq : charPoly γ K = ∏ i ∈ Finset.Icc 1 K, (X + C (φ i - v)) := by
    rw [hP]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hiK⟩ := Finset.mem_Icc.mp hi; simp [φ, truncNegSeq_def, hi1, hiK, sub_eq_add_neg]
  have hγ_eq : ∀ j ∈ range (K + 1), γ j = elemSymmSeq (fun i ↦ φ i - v) K j := fun j hj ↦ by
    have hjK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (K - j)) (hP_eq.trans hprod_eq)
    have hcoeff_sum : ∀ f : ℕ → ℝ,
        (∑ r ∈ range (K + 1), C (f r) * X ^ (K - r)).coeff (K - j) = f j := fun f ↦ by
      rw [← lcoeff_apply, map_sum]; simp only [lcoeff_apply, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r hr hrj; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : r = j) hrj)
      · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjK)) hj_not
    rw [charPoly_def, hcoeff_sum γ, hcoeff_sum (elemSymmSeq (fun i ↦ φ i - v) K)] at hc
    exact hc
  rw [hlin n hn, gkpLinComb_def, Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [mul_comp, C_comp, hγ_eq j hj, shiftedGkpSeq_def]

/-- **Remark 6.1** (`\label{rv0}`, `\eqref{phex}`): when `P(x) = \prod_{i=1}^K (x - \theta_i)` and
`\phi` is defined by `\eqref{phes}`, `q_n^{0, u}(x) = s_n^{\phi, u}(2x + 1)` for all `n ≥ K`. -/
theorem gkpLinComb_zero_eq_comp_gkpSeq {γ θ : ℕ → ℝ} {K : ℕ}
    (hP : charPoly γ K = ∏ i ∈ Finset.Icc 1 K, (X - C (θ i))) (u : ℝ) {n : ℕ} (hn : K ≤ n) :
    gkpLinComb 0 u γ K n = (gkpSeq (truncNegSeq θ K) (fun _ ↦ u) n).comp (C 2 * X + 1) := by
  simpa using gkpLinComb_eq_comp_gkpSeq_add_const hP 0 u hn

/-- Counterexample to Remark 6.1 (`\label{rv0}`, `\eqref{phexz}`, `GKP-pol-para-arxiv.tex`,
lines 1071–1075) in `arXiv:2607.06578v1`: for `v = 1`, `u = -2` (`|v| + u < 0`), `K = 1`,
`P(x) = x` (`\gamma_0 = 1, \gamma_1 = 0`), and `n = 2`, the shifted polynomial `P(x + v) = x + 1`
has `\gamma'_0 = 1, \gamma'_1 = 1`, yet `q_2^{\phi, 1, -2} ≠ q_2^{\phi', 0, -2}` (at `x = 0`, the
left side evaluates to `1` while the right side evaluates to `2`). Thus `\phi + v` in
`\eqref{phexz}` shifts all indices `i ≥ 1` rather than reducing to the `v = 0` linear-combination
family of `P(x + v)`. -/
theorem remark_6_1_phexz_counterexample :
    let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
    let γ' : ℕ → ℝ := fun j ↦ if j ≤ 1 then 1 else 0
    |(1 : ℝ)| + (-2 : ℝ) < 0 ∧
      charPoly γ 1 = X ∧
      charPoly γ' 1 = (charPoly γ 1).comp (X + C 1) ∧
      gkpLinComb 1 (-2) γ 1 2 ≠ gkpLinComb 0 (-2) γ' 1 2 := by
  intro γ γ'
  have h1 : |(1 : ℝ)| + (-2 : ℝ) < 0 := by norm_num
  have hP : charPoly γ 1 = X := by
    rw [charPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [γ]
  have hP' : charPoly γ' 1 = (charPoly γ 1).comp (X + C 1) := by
    rw [hP, charPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [γ']
  have hneq : gkpLinComb 1 (-2) γ 1 2 ≠ gkpLinComb 0 (-2) γ' 1 2 := by
    intro heq
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) heq
    rw [eval_gkpLinComb, eval_gkpLinComb, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one] at hev
    have hs_one : ∀ v : ℝ, ∀ m : ℕ, (shiftedGkpSeq v (-2) m).eval 0 = (v - 2) ^ m := fun v m ↦ by
      rw [shiftedGkpSeq_def, eval_comp, show eval 0 (C 2 * X + 1) = (1 : ℝ) by simp,
        eval_one_gkpSeq]
      rw [Finset.prod_congr rfl (fun j _ ↦ show v + (-2 : ℝ) = v - 2 by ring),
        Finset.prod_const, Nat.card_Icc]
      simp
    simp only [Nat.sub_zero, Nat.reduceSub, γ, γ', ↓reduceIte, le_refl, zero_le_one,
      hs_one, one_mul] at hev
    norm_num at hev
  exact ⟨h1, hP, hP', hneq⟩

/-- Reflection symmetry (`\eqref{cosxc}`): for `n ≥ K`,
`q_n^{v, u}(x) = (-1)^n \tilde{q}_n^{-v, u}(-1 - x)`, where `\tilde{q}` has coefficients
`(-1)^j \gamma_j`. -/
theorem gkpLinComb_reflection (v u : ℝ) (γ : ℕ → ℝ) {K n : ℕ} (hn : K ≤ n) :
    gkpLinComb v u γ K n =
      (-1 : ℝ) ^ n •
        (gkpLinComb (-v) u (fun j ↦ (-1 : ℝ) ^ j * γ j) K n).comp (-1 - X) := by
  rw [gkpLinComb_def, gkpLinComb_def, Polynomial.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_comp, C_comp, shiftedGkpSeq_reflection v u (n - j), Algebra.smul_def, Algebra.smul_def,
    ← C_eq_algebraMap, ← C_eq_algebraMap, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (n - j) := by
    rw [← pow_add, show n + j = (n - j) + 2 * j by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  rw [← hpow]; ring

/-- Pointwise reflection symmetry (`\eqref{cosxc}`): for `n ≥ K`,
`q_n^{v, u}(x) = (-1)^n \tilde{q}_n^{-v, u}(-1 - x)`. -/
theorem eval_gkpLinComb_reflection (v u : ℝ) (γ : ℕ → ℝ) {K n : ℕ} (hn : K ≤ n) (x : ℝ) :
    (gkpLinComb v u γ K n).eval x =
      (-1 : ℝ) ^ n * (gkpLinComb (-v) u (fun j ↦ (-1 : ℝ) ^ j * γ j) K n).eval (-1 - x) := by
  rw [gkpLinComb_reflection v u γ hn]; simp [eval_comp, sub_eq_add_neg]

end Lemma61AndSymmetries

section LinCombAsymptoticWeights

/-- Leading asymptotic weight `F(j) = (-1)^K \binom{-u + j - 1}{j} P(u + v - 2j)` for
`q_n^{v, u}`. -/
def linCombF (v u : ℝ) (γ : ℕ → ℝ) (K j : ℕ) : ℝ :=
  (-1 : ℝ) ^ K * Ring.choose (-u + (j : ℝ) - 1) j * (charPoly γ K).eval (u + v - 2 * (j : ℝ))

/-- Geometric rate `G(j) = -u - v + 2j` for `q_n^{v, u}`. -/
def linCombG (v u : ℝ) (j : ℕ) : ℝ :=
  -u - v + 2 * (j : ℝ)

/-- Normalized coefficient ratio `\tau_j(n)` in `(-1)^n q_n^{v, u}(x) = \sum_{j=0}^n F(j) G(j)^{n-K}
\tau_j(n) x^j`. -/
def linCombTau (v u : ℝ) (γ : ℕ → ℝ) (K j n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (gkpLinComb v u γ K n).coeff j / (linCombF v u γ K j * linCombG v u j ^ (n - K))

theorem linCombF_def (v u : ℝ) (γ : ℕ → ℝ) (K j : ℕ) :
    linCombF v u γ K j =
      (-1 : ℝ) ^ K * Ring.choose (-u + (j : ℝ) - 1) j *
        (charPoly γ K).eval (u + v - 2 * (j : ℝ)) := rfl

theorem linCombG_def (v u : ℝ) (j : ℕ) : linCombG v u j = -u - v + 2 * (j : ℝ) := rfl

theorem linCombTau_def (v u : ℝ) (γ : ℕ → ℝ) (K j n : ℕ) :
    linCombTau v u γ K j n =
      (-1 : ℝ) ^ n * (gkpLinComb v u γ K n).coeff j /
        (linCombF v u γ K j * linCombG v u j ^ (n - K)) := rfl

lemma linCombG_pos {v u : ℝ} (h : |v| + u < 0) (j : ℕ) : 0 < linCombG v u j := by
  have := le_abs_self v; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; dsimp only [linCombG]; linarith

lemma linCombF_ne_zero {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ} {K : ℕ}
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0) (j : ℕ) :
    linCombF v u γ K j ≠ 0 := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero K (by norm_num))
    (ringChoose_neg_sub_one_pos hu j).ne') (hP j)

/-- For `n ≥ K`, `(-1)^n • q_n^{v, u}` equals `asympPoly (linCombF v u γ K) (linCombG v u) K
(linCombTau v u γ K) n`. -/
theorem smul_gkpLinComb_eq_asympPoly {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ} {K : ℕ}
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0) {n : ℕ} (hn : K ≤ n) :
    (-1 : ℝ) ^ n • gkpLinComb v u γ K n =
      asympPoly (linCombF v u γ K) (linCombG v u) (K : ℤ) (linCombTau v u γ K) n := by
  rw [asympPoly_def]; ext j
  rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Algebra.smul_def, ← C_eq_algebraMap, coeff_C_mul,
    coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  have hexp : ((n : ℝ) - ((K : ℤ) : ℝ)) = ((n - K : ℕ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sub hn]
  split_ifs with hjn
  · dsimp only [linCombTau]; rw [hexp, Real.rpow_natCast]
    exact (mul_div_cancel₀ ((-1 : ℝ) ^ n * (gkpLinComb v u γ K n).coeff j)
      (mul_ne_zero (linCombF_ne_zero h hP j) (pow_ne_zero (n - K) (linCombG_pos h j).ne'))).symm
  · rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_gkpLinComb_le v u γ K n) (Nat.not_le.mp hjn)), mul_zero]

lemma signed_coeff_gkpLinComb_eq_sum (v u : ℝ) (γ : ℕ → ℝ) {K n : ℕ} (hn : K ≤ n) (j : ℕ) :
    (-1 : ℝ) ^ n * (gkpLinComb v u γ K n).coeff j =
      ∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * γ r *
        ((-1 : ℝ) ^ (n - r) * (shiftedGkpSeq v u (n - r)).coeff j) := by
  rw [gkpLinComb_def, ← lcoeff_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow : (-1 : ℝ) ^ n = (-1 : ℝ) ^ r * (-1 : ℝ) ^ (n - r) := by
    rw [← pow_add, Nat.add_sub_of_le (le_trans hrK hn)]
  simp only [lcoeff_apply, coeff_C_mul]
  rw [hpow]; ring

private lemma linCombF_mul_G_pow_eq_sum (v u : ℝ) (γ : ℕ → ℝ) {K n : ℕ} (hn : K ≤ n) (j : ℕ) :
    linCombF v u γ K j * linCombG v u j ^ (n - K) =
      ∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * γ r *
        (Ring.choose (-u + (j : ℝ) - 1) j * linCombG v u j ^ (n - r)) := by
  dsimp only [linCombF]; rw [eval_charPoly, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow1 : (-1 : ℝ) ^ K * (-1 : ℝ) ^ (K - r) = (-1 : ℝ) ^ r := by
    rw [← pow_add, show K + (K - r) = r + 2 * (K - r) by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  have hpow2 : linCombG v u j ^ (K - r) * linCombG v u j ^ (n - K) = linCombG v u j ^ (n - r) := by
    rw [← pow_add, show K - r + (n - K) = n - r by omega]
  rw [show u + v - 2 * (j : ℝ) = -1 * linCombG v u j by dsimp only [linCombG]; ring, mul_pow]
  linear_combination Ring.choose (-u + (j : ℝ) - 1) j * γ r * linCombG v u j ^ (K - r) *
    linCombG v u j ^ (n - K) * hpow1 +
    (-1 : ℝ) ^ r * γ r * Ring.choose (-u + (j : ℝ) - 1) j * hpow2

/-- Pointwise limit `\lim_{n → ∞} \tau_j(n) = 1` (`\eqref{cotxa}`). -/
theorem tendsto_linCombTau {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ} {K : ℕ}
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0) (j : ℕ) :
    Filter.Tendsto (fun n ↦ linCombTau v u γ K j n) Filter.atTop (nhds 1) := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have hvu : v + u < 0 := by have := le_abs_self v; linarith
  let D := linCombF v u γ K j; have hD := linCombF_ne_zero h hP j; have hG := linCombG_pos h j
  have hterm : ∀ r ∈ range (K + 1), Filter.Tendsto
      (fun n : ℕ ↦ (-1 : ℝ) ^ r * γ r *
        ((-1 : ℝ) ^ (n - r) * (shiftedGkpSeq v u (n - r)).coeff j) /
        (D * linCombG v u j ^ (n - K))) Filter.atTop
      (nhds ((-1 : ℝ) ^ r * γ r *
        (Ring.choose (-u + (j : ℝ) - 1) j * linCombG v u j ^ (K - r)) / D)) := fun r hr ↦ by
    have hrK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hlim_r := ((tendsto_coeff_shiftedGkpSeq_div hu hvu j).comp (tendsto_sub_atTop_nat
      r)).const_mul
      ((-1 : ℝ) ^ r * γ r * (Ring.choose (-u + (j : ℝ) - 1) j * linCombG v u j ^ (K - r)) / D)
    rw [mul_one] at hlim_r; refine Filter.Tendsto.congr' ?_ hlim_r
    filter_upwards [Filter.eventually_ge_atTop K] with n hn
    dsimp only [Function.comp_apply]
    have hpow_sign : (u + v - 2 * (j : ℝ)) ^ (n - r) =
        (-1 : ℝ) ^ (n - r) * linCombG v u j ^ (n - r) := by
      rw [← mul_pow]; congr 1; dsimp only [linCombG]; ring
    have hpow : linCombG v u j ^ (n - r) = linCombG v u j ^ (K - r) * linCombG v u j ^ (n - K) := by
      rw [← pow_add, show K - r + (n - K) = n - r by omega]
    have hne1 := (ringChoose_neg_sub_one_pos hu j).ne'
    have hne2 := pow_ne_zero (K - r) hG.ne'; have hne3 := pow_ne_zero (n - K) hG.ne'
    have hne4 : (-1 : ℝ) ^ (n - r) ≠ 0 := pow_ne_zero (n - r) (by norm_num)
    have hne4_sq : ((-1 : ℝ) ^ (n - r)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hpow_sign, hpow]; field_simp [hD, hne1, hne2, hne3, hne4]
    linear_combination (γ r * (shiftedGkpSeq v u (n - r)).coeff j / D) * hne4_sq.symm
  have hsum_lim : Filter.Tendsto
      (fun n : ℕ ↦ ∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * γ r *
        ((-1 : ℝ) ^ (n - r) * (shiftedGkpSeq v u (n - r)).coeff j) /
        (D * linCombG v u j ^ (n - K))) Filter.atTop
      (nhds (∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * γ r *
        (Ring.choose (-u + (j : ℝ) - 1) j * linCombG v u j ^ (K - r)) / D)) := by
    have hsum_gen : ∀ (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (L : ℕ → ℝ),
        (∀ r ∈ S, Filter.Tendsto (f r) Filter.atTop (nhds (L r))) →
        Filter.Tendsto (fun n ↦ ∑ r ∈ S, f r n) Filter.atTop (nhds (∑ r ∈ S, L r)) := by
      intro S f L hS; induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hS a (mem_insert_self a s)).add (ih fun r hr ↦ hS r (mem_insert_of_mem hr))
    exact hsum_gen _ _ _ hterm
  have hsum_val : (∑ r ∈ range (K + 1), (-1 : ℝ) ^ r * γ r *
      (Ring.choose (-u + (j : ℝ) - 1) j * linCombG v u j ^ (K - r)) / D) = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hD]
    simpa [D] using (linCombF_mul_G_pow_eq_sum v u γ le_rfl j).symm
  rw [hsum_val] at hsum_lim; refine Filter.Tendsto.congr' ?_ hsum_lim
  filter_upwards [Filter.eventually_ge_atTop K] with n hn
  dsimp only [linCombTau, D]; rw [signed_coeff_gkpLinComb_eq_sum v u γ hn j, Finset.sum_div]

private lemma charPoly_eval_lower_of_ge {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    (K : ℕ) {c : ℝ} (hc1 : 1 ≤ c) :
    ∃ J₁ : ℕ, ∀ j ≥ J₁, c ≤ linCombG v u j ∧
      (1 / 2 : ℝ) * (linCombG v u j) ^ K ≤ |(charPoly γ K).eval (u + v - 2 * (j : ℝ))| := by
  let Mγ : ℝ := ∑ r ∈ range K, |γ (r + 1)|
  obtain ⟨J₁, hJ₁⟩ := exists_nat_ge (max c (2 * Mγ) + u + v)
  refine ⟨J₁, fun j hj ↦ ?_⟩
  have hj_le : max c (2 * Mγ) + u + v ≤ (j : ℝ) := le_trans hJ₁ (Nat.cast_le.mpr hj)
  have hGc : c ≤ linCombG v u j := by dsimp only [linCombG]; linarith [le_max_left c (2 * Mγ)]
  have hGM : 2 * Mγ ≤ linCombG v u j := by dsimp only [linCombG]; linarith [le_max_right c (2 * Mγ)]
  have hGj1 : 1 ≤ linCombG v u j := le_trans hc1 hGc
  refine ⟨hGc, ?_⟩
  have hP_split : (charPoly γ K).eval (u + v - 2 * (j : ℝ)) =
      (-linCombG v u j) ^ K + ∑ r ∈ range K, γ (r + 1) * (-linCombG v u j) ^ (K - (r + 1)) := by
    rw [eval_charPoly, Finset.sum_range_succ']; simp only [Nat.sub_zero, hγ0, one_mul]
    rw [add_comm]
    have h1 : (∑ r ∈ range K, γ (r + 1) * (u + v - 2 * (j : ℝ)) ^ (K - (r + 1))) =
        ∑ r ∈ range K, γ (r + 1) * (-linCombG v u j) ^ (K - (r + 1)) :=
      Finset.sum_congr rfl fun r _ ↦ by congr 2; dsimp only [linCombG]; ring
    rw [h1, show (u + v - 2 * (j : ℝ)) ^ K = (-linCombG v u j) ^ K by
      congr 1; dsimp only [linCombG]; ring]
  have htail : |∑ r ∈ range K, γ (r + 1) * (-linCombG v u j) ^ (K - (r + 1))| ≤
      Mγ * (linCombG v u j) ^ (K - 1) := by
    calc _ ≤ ∑ r ∈ range K, |γ (r + 1) * (-linCombG v u j) ^ (K - (r + 1))| :=
      Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ range K, |γ (r + 1)| * (linCombG v u j) ^ (K - 1) := Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos (linCombG_pos h j)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hGj1 (by omega : K - (r + 1) ≤ K - 1)) (abs_nonneg _)
      _ = Mγ * (linCombG v u j) ^ (K - 1) := by rw [← Finset.sum_mul]
  have hrev := abs_sub_abs_le_abs_sub ((-linCombG v u j) ^ K)
    (-(∑ r ∈ range K, γ (r + 1) * (-linCombG v u j) ^ (K - (r + 1))))
  rw [sub_neg_eq_add, ← hP_split, abs_neg, abs_pow, abs_neg, abs_of_pos (linCombG_pos h j)] at hrev
  rcases K with _ | K'
  · simp at hrev ⊢; linarith
  · simp only [pow_succ', Nat.add_sub_cancel] at hrev htail ⊢
    have hmul := mul_le_mul_of_nonneg_right hGM (pow_nonneg (linCombG_pos h j).le K')
    have h1 : Mγ * (linCombG v u j) ^ K' ≤ 2 * Mγ * (linCombG v u j) ^ K' := by
      have : 0 ≤ Mγ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have : 0 ≤ (linCombG v u j) ^ K' := pow_nonneg (linCombG_pos h j).le K'; nlinarith
    linarith [hrev, htail, h1, hmul]

/-- Uniform bound `|\tau_j(n)| ≤ C` for `n ≥ K` and `j ≤ n` (`\eqref{cotxb}`). -/
theorem exists_uniform_linCombTau_bound {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    {K : ℕ} (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0) :
    ∃ C > 0, ∀ n ≥ K, ∀ j ≤ n, |linCombTau v u γ K j n| ≤ C := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have hvu : v + u < 0 := by have := le_abs_self v; linarith
  let P := charPoly γ K
  obtain ⟨J₁, hP_low⟩ := charPoly_eval_lower_of_ge h hγ0 K (le_refl (1 : ℝ))
  let B₀ : ℝ := (range (J₁ + 1)).sup' (by simp) fun j ↦
    (max 1 (linCombG v u j)) ^ K / |P.eval (u + v - 2 * (j : ℝ))|
  let B : ℝ := max 2 B₀
  have hB_bound : ∀ j : ℕ, (max 1 (linCombG v u j)) ^ K ≤ B * |P.eval (u + v - 2 * (j : ℝ))| :=
    fun j ↦ by
    have hPpos : 0 < |P.eval (u + v - 2 * (j : ℝ))| := abs_pos.mpr (hP j)
    by_cases hj : J₁ ≤ j
    · obtain ⟨hGj1, hbig⟩ := hP_low j hj; rw [max_eq_right hGj1]
      exact (by linarith : (linCombG v u j) ^ K ≤ 2 * |P.eval (u + v - 2 * (j : ℝ))|).trans
        (mul_le_mul_of_nonneg_right (le_max_left 2 B₀) hPpos.le)
    · have hle := Finset.le_sup' (fun j ↦
        (max 1 (linCombG v u j)) ^ K / |P.eval (u + v - 2 * (j : ℝ))|)
          (Finset.mem_range.mpr (by omega : j < J₁ + 1))
      rw [div_le_iff₀ hPpos] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right 2 B₀) hPpos.le)
  let C : ℝ := max 1 (B * ∑ r ∈ range (K + 1), |γ r|)
  refine ⟨C, by positivity, fun n hn j hjn ↦ ?_⟩
  dsimp only [linCombTau, linCombF]
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (ringChoose_neg_sub_one_pos hu j),
    abs_of_pos (pow_pos (linCombG_pos h j) (n - K))]
  have hnum : |(gkpLinComb v u γ K n).coeff j| ≤
      (∑ r ∈ range (K + 1), |γ r|) * (Ring.choose (-u + (j : ℝ) - 1) j *
        (max 1 (linCombG v u j)) ^ K * (linCombG v u j) ^ (n - K)) := by
    rw [show |(gkpLinComb v u γ K n).coeff j| = |(-1 : ℝ) ^ n * (gkpLinComb v u γ K n).coeff j|
      by simp, signed_coeff_gkpLinComb_eq_sum v u γ hn j, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hrK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hjnr : j ≤ n - r
    · have hpos := coeff_shiftedGkpSeq_signed_pos (v := v) (u := u) hu hvu hjnr
      have hup := (div_le_one (mul_pos (ringChoose_neg_sub_one_pos hu j)
        (pow_pos (linCombG_pos h j) (n - r)))).mp
        (coeff_shiftedGkpSeq_ratio_bounds (v := v) (u := u) hu hvu hjnr).2
      rw [show (linCombG v u j) ^ (n - r) =
          (linCombG v u j) ^ (K - r) * (linCombG v u j) ^ (n - K) by
        rw [← pow_add, show K - r + (n - K) = n - r by omega]] at hup
      have hKr : (linCombG v u j) ^ (K - r) ≤ (max 1 (linCombG v u j)) ^ K :=
        (pow_le_pow_left₀ (linCombG_pos h j).le (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left 1 _) (by omega))
      calc |(-1 : ℝ) ^ (n - r) * (shiftedGkpSeq v u (n - r)).coeff j|
          = (-1 : ℝ) ^ (n - r) * (shiftedGkpSeq v u (n - r)).coeff j := abs_of_pos hpos
        _ ≤ Ring.choose (-u + (j : ℝ) - 1) j *
              ((linCombG v u j) ^ (K - r) * (linCombG v u j) ^ (n - K)) := hup
        _ = (Ring.choose (-u + (j : ℝ) - 1) j * (linCombG v u j) ^ (K - r)) *
              (linCombG v u j) ^ (n - K) := by ring
        _ ≤ (Ring.choose (-u + (j : ℝ) - 1) j * (max 1 (linCombG v u j)) ^ K) *
              (linCombG v u j) ^ (n - K) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hKr (ringChoose_neg_sub_one_pos hu j).le)
              (pow_nonneg (linCombG_pos h j).le _)
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_shiftedGkpSeq_le v u (n - r)) (Nat.not_le.mp hjnr)), mul_zero,
          abs_zero]
      exact mul_nonneg (mul_nonneg (ringChoose_neg_sub_one_pos hu j).le
        (pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) (linCombG v u j))) K))
        (pow_nonneg (linCombG_pos h j).le (n - K))
  have hden_pos : 0 < Ring.choose (-u + (j : ℝ) - 1) j *
      |(charPoly γ K).eval (u + v - 2 * (j : ℝ))| * (linCombG v u j) ^ (n - K) :=
    mul_pos (mul_pos (ringChoose_neg_sub_one_pos hu j) (abs_pos.mpr (hP j)))
      (pow_pos (linCombG_pos h j) _)
  rw [div_le_iff₀ hden_pos]
  calc _ ≤ (∑ r ∈ range (K + 1), |γ r|) * (Ring.choose (-u + (j : ℝ) - 1) j *
          (max 1 (linCombG v u j)) ^ K * (linCombG v u j) ^ (n - K)) := hnum
    _ ≤ (∑ r ∈ range (K + 1), |γ r|) * (Ring.choose (-u + (j : ℝ) - 1) j *
          (B * |(charPoly γ K).eval (u + v - 2 * (j : ℝ))|) * (linCombG v u j) ^ (n - K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB_bound j) (ringChoose_neg_sub_one_pos hu j).le)
          (pow_nonneg (linCombG_pos h j).le _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    _ = (B * ∑ r ∈ range (K + 1), |γ r|) * (Ring.choose (-u + (j : ℝ) - 1) j *
          |(charPoly γ K).eval (u + v - 2 * (j : ℝ))| * (linCombG v u j) ^ (n - K)) := by ring
    _ ≤ C * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hden_pos.le

end LinCombAsymptoticWeights

end Papers.arxiv_2607_06578
