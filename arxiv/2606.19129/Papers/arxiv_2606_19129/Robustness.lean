module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ousmane Touat, César Sabater, Mohamed
   Maouche, Sonia Ben Mokhtar, "Giskard : Byzantine Robust and Private Aggregation for
   Large-Scale Decentralized Learning", arXiv:2606.19129, https://arxiv.org/abs/2606.19129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Byzantine Robustness and Binary-Search Median Analysis for Giskard

This module formalizes the Byzantine-robustness framework and analysis from
`arXiv:2606.19129` (Sections 2.5 and 3.4, Appendix C.6):

## Main definitions

* `Papers.arxiv_2606_19129.honestMean`, `Papers.arxiv_2606_19129.honestVariance`: empirical
  mean and empirical variance over a subset `S ⊆ Fin n`.
* `IsByzantineRobust`: `(f, κ)`-Byzantine robustness (Definition 1, using the squared left-hand
  side of Allouah et al. 2023 and
  Appendix C.6).
* `Papers.arxiv_2606_19129.IsByzantineRobustUnsquared`: literal un-squared inequality of
  Eq. (2) (`main.tex:500`), proved unsatisfiable even for the exact median.
* `Papers.arxiv_2606_19129.IsSmooth`, `Papers.arxiv_2606_19129.dgdIter`: `L`-smooth
  objectives and distributed gradient descent iterates.
* `Papers.arxiv_2606_19129.giskardBinarySearch`, `Papers.arxiv_2606_19129.giskardMedian`,
  `Papers.arxiv_2606_19129.giskardCoordMedian`: Giskard's binary-search approximate median
  (Algorithm 1), supporting both strict (`<`, Protocol 1) and
  non-strict (`≤`, Section 3.4) pivot comparisons.
* `Papers.arxiv_2606_19129.honestOrderStat`: order statistics of honest inputs via
  `TauCeti.orderStatistic`.

## Main results

* `Papers.arxiv_2606_19129.not_isByzantineRobustUnsquared_median`: counterexample to the
  literal un-squared LHS of Definition 1 (`main.tex:500`).
* `Papers.arxiv_2606_19129.dgd_convergence_of_byzantineRobust`: convergence of `L`-smooth
  distributed gradient descent with an `(f, κ)`-robust aggregator (Theorem 1), together with
  `not_dgd_convergence_without_smoothness`
  showing that omitting the smoothness factor `L` fails for large `L`.
* `Papers.arxiv_2606_19129.giskard_output_boundedness`: output boundedness
  `h_(k₁) - q/2 ≤ M̂ ≤ h_(k₂) + q/2` under `f < n/4` (Lemma 4).
* `Papers.arxiv_2606_19129.giskard_scalar_robustness`: scalar `(f, κ)`-robustness with
  `κ = 2(n - f) / (⌈n/2⌉ - f) + 1/2` (Theorem 5).
* `Papers.arxiv_2606_19129.giskard_coord_robustness`: coordinate-wise lift to
  `EuclideanSpace ℝ (Fin D)`.
* `Papers.arxiv_2606_19129.robustness_nonvacuity_witness`: concrete non-degenerate witness
  (`n = 5, f = 1, D = 2`) jointly inhabiting all robustness hypotheses.
-/

public section

namespace Papers.arxiv_2606_19129

open Finset
open scoped NNReal

/-! ### Empirical Mean, Variance, and `(f, κ)`-Byzantine Robustness (Definition 1) -/

section RobustnessDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Empirical mean `x̄_S = (1 / |S|) ∑_{i ∈ S} x_i` over a finite index subset `S`. -/
noncomputable def honestMean (S : Finset (Fin n)) (x : Fin n → E) : E :=
  ((S.card : ℝ)⁻¹) • ∑ i ∈ S, x i

/-- Empirical variance `σ_S² = (1 / |S|) ∑_{i ∈ S} ‖x_i - x̄_S‖²` over a finite index subset `S`. -/
noncomputable def honestVariance (S : Finset (Fin n)) (x : Fin n → E) : ℝ :=
  (∑ i ∈ S, ‖x i - honestMean S x‖ ^ 2) / (S.card : ℝ)

theorem honestVariance_nonneg (S : Finset (Fin n)) (x : Fin n → E) :
    0 ≤ honestVariance S x := by
  unfold honestVariance
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- `(f, κ)`-Byzantine robustness of an aggregation rule `F : (Fin n → E) → E` (Definition 1,
Allouah et al. 2023 and Appendix C.6 `main.tex:1677`): for every input
tuple `x` and every honest subset `S ⊆ Fin n` of size `n - f`,
`‖F x - x̄_S‖² ≤ (κ / |S|) ∑_{i ∈ S} ‖x_i - x̄_S‖²`. -/
def IsByzantineRobust (f : ℕ) (κ : ℝ) (F : (Fin n → E) → E) : Prop :=
  2 * f ≤ n ∧ 0 ≤ κ ∧
    ∀ (x : Fin n → E) (S : Finset (Fin n)), S.card = n - f →
      ‖F x - honestMean S x‖ ^ 2 ≤ κ * honestVariance S x

/-- Literal un-squared inequality written in Eq. (2) (`main.tex:500`):
`‖F x - x̄_S‖ ≤ (κ / |S|) ∑_{i ∈ S} ‖x_i - x̄_S‖²`. -/
def IsByzantineRobustUnsquared (f : ℕ) (κ : ℝ) (F : (Fin n → E) → E) : Prop :=
  2 * f ≤ n ∧ 0 ≤ κ ∧
    ∀ (x : Fin n → E) (S : Finset (Fin n)), S.card = n - f →
      ‖F x - honestMean S x‖ ≤ κ * honestVariance S x

/-- Exact scalar lower-median aggregator on `Fin n → ℝ` (for `n ≥ 1`). -/
noncomputable def exactScalarMedian {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨n / 2, Nat.div_lt_self hn (by decide)⟩ x

/-- Counterexample to the literal un-squared inequality of Eq. (2) (`main.tex:500`): even for
`n = 5`, `f = 1`, and the exact scalar median (which is `(1, κ)`-robust in the squared sense),
no constant `κ ≥ 0` satisfies the un-squared inequality across all inputs, because scaling inputs
by `t > 0` scales the LHS as `t` and the RHS as `t²`. -/
theorem not_isByzantineRobustUnsquared_median (κ : ℝ) :
    ¬ IsByzantineRobustUnsquared (n := 5) 1 κ (exactScalarMedian (by decide)) := by
  intro ⟨_, hκ, hbound⟩
  let t : ℝ := (1 + κ)⁻¹ / 10
  have ht_pos : 0 < t := by
    have h1 : (0 : ℝ) < 1 + κ := by linarith
    positivity
  -- Honest set `S = {0, 1, 2, 3}` with values `0, 0, t, 2t` (mean `3t/4`), Byzantine `4` with `0`.
  -- Sorted all 5 values: `0, 0, 0, t, 2t`, so index `5 / 2 = 2` has exact median `0`.
  let x : Fin 5 → ℝ := ![0, 0, t, 2 * t, 0]
  let S : Finset (Fin 5) := {0, 1, 2, 3}
  have hS_card : S.card = 5 - 1 := by decide
  have hmed : exactScalarMedian (by decide) x = 0 := by
    unfold exactScalarMedian
    refine le_antisymm ?_ ?_
    · rw [TauCeti.orderStatistic_le_iff]
      have hsub : ({0, 1, 4} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun i ↦ x i ≤ 0) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [x]
      have hcard : 3 ≤ (Finset.univ.filter (fun i ↦ x i ≤ 0)).card :=
        (by decide : ({0, 1, 4} : Finset (Fin 5)).card = 3) ▸ Finset.card_le_card hsub
      simpa using (by omega : 5 / 2 < (Finset.univ.filter (fun i ↦ x i ≤ 0)).card)
    · by_contra hlt
      push Not at hlt
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      have hempty : Finset.univ.filter (fun i ↦ x i < 0) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        fin_cases i <;> simp [x] <;> linarith
      rw [hempty, Finset.card_empty] at hlt
      omega
  have hmean : honestMean S x = (3 / 4 : ℝ) * t := by
    have hsum : ∑ i ∈ S, x i = 3 * t := by
      simp [S, x]
      ring
    rw [honestMean, hsum]
    have hcardR : (S.card : ℝ) = 4 := by norm_num [S]
    rw [hcardR, smul_eq_mul]
    ring
  have hvar : honestVariance S x = (11 / 16 : ℝ) * t ^ 2 := by
    rw [honestVariance, hmean]
    have hcardR : (S.card : ℝ) = 4 := by norm_num [S]
    rw [hcardR]
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    ring
  have hspec := hbound x S hS_card
  rw [hmed, hmean, hvar, zero_sub, norm_neg, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (3 / 4 : ℝ) * t)] at hspec
  have hκt : κ * t ≤ 1 / 10 := by
    have h1 : (0 : ℝ) < 1 + κ := by linarith
    have h2 : κ * (1 + κ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ h1]
      linarith
    have : κ * t = (κ * (1 + κ)⁻¹) / 10 := by simp [t]; ring
    linarith
  nlinarith

end RobustnessDefs

/-! ### `L`-Smoothness and Distributed Gradient Descent Convergence (Theorem 1) -/

section SmoothDGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An objective `F : E → ℝ` is `L`-smooth with gradient map `g : E → E` if `0 < L` and for all
`x, y : E`, `F y ≤ F x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖²`. -/
def IsSmooth (L : ℝ) (F : E → ℝ) (g : E → E) : Prop :=
  0 < L ∧ ∀ x y : E, F y ≤ F x + @inner ℝ E _ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2

/-- Any differentiable objective `F : E → ℝ` whose gradient `g : E → E` is `L`-Lipschitz
(`L > 0`) satisfies the quadratic descent upper bound `IsSmooth L F g`. -/
theorem isSmooth_of_hasGradientAt_lipschitz [CompleteSpace E] {L : ℝ≥0} (hL : 0 < (L : ℝ))
    {F : E → ℝ} {g : E → E}
    (hgrad : ∀ x, HasGradientAt F (g x) x)
    (hlip : LipschitzWith L g) :
    IsSmooth (L : ℝ) F g := by
  refine ⟨hL, fun x y ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ F (x + t • (y - x)) - F x - t * @inner ℝ E _ (g x) (y - x)
    - (L : ℝ) / 2 * t ^ 2 * ‖y - x‖ ^ 2
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (@inner ℝ E _ (g (x + t • (y - x)) - g x) (y - x)
        - (L : ℝ) * t * ‖y - x‖ ^ 2) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hFcomp : HasDerivAt (fun s : ℝ ↦ F (x + s • (y - x)))
        (@inner ℝ E _ (g (x + t • (y - x))) (y - x)) t := by
      have hfd := ((hgrad (x + t • (y - x))).hasFDerivAt.comp t hline.hasFDerivAt).hasDerivAt
      have hval : ((InnerProductSpace.toDual ℝ E) (g (x + t • (y - x))) ∘L
          ContinuousLinearMap.toSpanSingleton ℝ (y - x)) 1 =
          @inner ℝ E _ (g (x + t • (y - x))) (y - x) := by
        simp [InnerProductSpace.toDual_apply_apply]
      rw [hval] at hfd
      exact hfd
    have hlin : HasDerivAt (fun s : ℝ ↦ s * @inner ℝ E _ (g x) (y - x))
        (@inner ℝ E _ (g x) (y - x)) t := by
      simpa using (hasDerivAt_id t).mul_const (@inner ℝ E _ (g x) (y - x))
    have hquad : HasDerivAt (fun s : ℝ ↦ (L : ℝ) / 2 * s ^ 2 * ‖y - x‖ ^ 2)
        ((L : ℝ) * t * ‖y - x‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        have hm : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
          (hasDerivAt_id t).mul (hasDerivAt_id t)
        have heq : (fun s : ℝ ↦ s ^ 2) = fun s ↦ s * s := funext fun s ↦ sq s
        rw [heq]
        convert hm using 1
        ring
      have h1 := (hsq.const_mul ((L : ℝ) / 2)).mul_const (‖y - x‖ ^ 2)
      convert h1 using 1
      ring
    have hcomb := ((hFcomp.sub_const (F x)).sub hlin).sub hquad
    convert hcomb using 1
    rw [inner_sub_left]
  have hnonpos : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      @inner ℝ E _ (g (x + t • (y - x)) - g x) (y - x) - (L : ℝ) * t * ‖y - x‖ ^ 2 ≤ 0 := by
    intro t ht
    have hcs : @inner ℝ E _ (g (x + t • (y - x)) - g x) (y - x) ≤
        ‖g (x + t • (y - x)) - g x‖ * ‖y - x‖ := real_inner_le_norm _ _
    have hdist : ‖g (x + t • (y - x)) - g x‖ ≤ (L : ℝ) * (t * ‖y - x‖) := by
      have hl := hlip.norm_sub_le (x + t • (y - x)) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hl
      exact hl
    nlinarith [norm_nonneg (y - x)]
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hIoo : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self hIoo)).deriv]
      exact hnonpos t ⟨hIoo.1.le, hIoo.2⟩
  have hle : φ 1 ≤ φ 0 := hanti (by simp) (by simp) (by norm_num)
  simp only [φ, one_smul, add_sub_cancel, one_mul, one_pow, mul_one, zero_smul, add_zero,
    zero_mul, sub_self, zero_pow (by norm_num : 2 ≠ 0)] at hle
  linarith

/-- Distributed gradient descent trajectory `θ_{t+1} = θ_t - η • R_t` driven by an aggregation
rule `F` applied to per-party gradients `grads t`. -/
noncomputable def dgdIter {n : ℕ} (η : ℝ) (F : (Fin n → E) → E)
    (grads : ℕ → E → Fin n → E) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
      let θ := dgdIter η F grads θ₀ t
      θ - η • F (grads t θ)

/-- **Theorem 1 (`\label{theorem:robustlearning}`, Allouah et al. 2023, repaired with explicit
smoothness factor `L`)**: For an `L`-smooth objective `ℒ` bounded below by `ℒ_*`, distributed
gradient descent with step size `η = 1 / L` and an `(f, κ)`-Byzantine robust aggregator `F`
satisfies, for every `T ≥ 1`,
`(1 / T) ∑_{t < T} ‖g(θ_t)‖² ≤ κ ζ + 2 L (ℒ(θ_0) - ℒ_*) / T ≤ 4 κ ζ + 4 L (ℒ(θ_0) - ℒ_*) / T`,
and in particular there exists an iterate `t < T` achieving the bound. -/
theorem dgd_convergence_of_byzantineRobust {n f : ℕ} {L κ ζ ℒstar : ℝ}
    {ℒ : E → ℝ} {g : E → E} {F : (Fin n → E) → E} {grads : ℕ → E → Fin n → E}
    {S : Finset (Fin n)} (hS : S.card = n - f)
    (hSmooth : IsSmooth L ℒ g) (hRobust : IsByzantineRobust f κ F)
    (hLower : ∀ x, ℒstar ≤ ℒ x)
    (hMean : ∀ t x, honestMean S (grads t x) = g x)
    (hVar : ∀ t x, honestVariance S (grads t x) ≤ ζ)
    (θ₀ : E) {T : ℕ} (hT : 0 < T) :
    let θ := dgdIter L⁻¹ F grads θ₀
    ((∑ t ∈ Finset.range T, ‖g (θ t)‖ ^ 2) / (T : ℝ) ≤
        κ * ζ + 2 * L * (ℒ θ₀ - ℒstar) / (T : ℝ)) ∧
      (∃ t < T, ‖g (θ t)‖ ^ 2 ≤ 4 * κ * ζ + 4 * L * (ℒ θ₀ - ℒstar) / (T : ℝ)) := by
  intro θ
  have hL : 0 < L := hSmooth.1
  have hκ : 0 ≤ κ := hRobust.2.1
  have hζ : 0 ≤ ζ := (honestVariance_nonneg S (grads 0 θ₀)).trans (hVar 0 θ₀)
  have hstep : ∀ t : ℕ,
      ‖g (θ t)‖ ^ 2 ≤ κ * ζ + 2 * L * (ℒ (θ t) - ℒ (θ (t + 1))) := by
    intro t
    set R := F (grads t (θ t))
    set gt := g (θ t)
    have hθnext : θ (t + 1) = θ t - L⁻¹ • R := rfl
    have hdesc := hSmooth.2 (θ t) (θ (t + 1))
    rw [hθnext, sub_sub_cancel_left, inner_neg_right, inner_smul_right, norm_neg,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hdesc
    have hnorm_id : ‖R - gt‖ ^ 2 = ‖R‖ ^ 2 - 2 * @inner ℝ E _ gt R + ‖gt‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hrob : ‖R - gt‖ ^ 2 ≤ κ * ζ := by
      have h1 := hRobust.2.2 (grads t (θ t)) S hS
      rw [hMean t (θ t)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hVar t (θ t)) hκ)
    have hmul : 2 * L * (ℒ (θ (t + 1)) - ℒ (θ t)) ≤ ‖R - gt‖ ^ 2 - ‖gt‖ ^ 2 := by
      have hcalc : 2 * L * (-(L⁻¹ * @inner ℝ E _ gt R) + L / 2 * (L⁻¹ * ‖R‖) ^ 2) =
          ‖R‖ ^ 2 - 2 * @inner ℝ E _ gt R := by
        field_simp [hL.ne']
        ring
      have hdesc' : ℒ (θ (t + 1)) - ℒ (θ t) ≤
          -(L⁻¹ * @inner ℝ E _ gt R) + L / 2 * (L⁻¹ * ‖R‖) ^ 2 := by
        rw [hθnext]
        linarith
      have hmul' := mul_le_mul_of_nonneg_left hdesc' (by positivity : 0 ≤ 2 * L)
      linarith
    linarith
  have hsum : ∑ t ∈ Finset.range T, ‖g (θ t)‖ ^ 2 ≤
      (T : ℝ) * (κ * ζ) + 2 * L * (ℒ θ₀ - ℒstar) := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    have htele : ∀ K : ℕ, ∑ t ∈ Finset.range K, (ℒ (θ t) - ℒ (θ (t + 1))) = ℒ (θ 0) - ℒ (θ K) := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htele T] at h1
    have hlow : ℒ (θ 0) - ℒ (θ T) ≤ ℒ θ₀ - ℒstar := by
      change ℒ θ₀ - ℒ (θ T) ≤ ℒ θ₀ - ℒstar
      linarith [hLower (θ T)]
    linarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * L)]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have havg : (∑ t ∈ Finset.range T, ‖g (θ t)‖ ^ 2) / (T : ℝ) ≤
      κ * ζ + 2 * L * (ℒ θ₀ - ℒstar) / (T : ℝ) := by
    rw [div_le_iff₀ hT_pos]
    have : (κ * ζ + 2 * L * (ℒ θ₀ - ℒstar) / (T : ℝ)) * (T : ℝ) =
        (T : ℝ) * (κ * ζ) + 2 * L * (ℒ θ₀ - ℒstar) := by
      field_simp [hT_pos.ne']
    linarith
  refine ⟨havg, ?_⟩
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (Finset.range T) (fun i ↦ ‖g (θ i)‖ ^ 2) hne
  have hmin_le : (T : ℝ) * ‖g (θ t)‖ ^ 2 ≤ ∑ i ∈ Finset.range T, ‖g (θ i)‖ ^ 2 := by
    calc (T : ℝ) * ‖g (θ t)‖ ^ 2
        = ∑ _i ∈ Finset.range T, ‖g (θ t)‖ ^ 2 := by simp
      _ ≤ ∑ i ∈ Finset.range T, ‖g (θ i)‖ ^ 2 := Finset.sum_le_sum fun i hi ↦ hmin i hi
  have ht_le : ‖g (θ t)‖ ^ 2 ≤ κ * ζ + 2 * L * (ℒ θ₀ - ℒstar) / (T : ℝ) := by
    have : ‖g (θ t)‖ ^ 2 ≤ (∑ i ∈ Finset.range T, ‖g (θ i)‖ ^ 2) / (T : ℝ) := by
      rw [le_div_iff₀ hT_pos]
      linarith
    exact this.trans havg
  have hL0 : 0 ≤ ℒ θ₀ - ℒstar := sub_nonneg.mpr (hLower θ₀)
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  have hterm1 : κ * ζ ≤ 4 * κ * ζ := by nlinarith
  have hterm2 : 2 * L * (ℒ θ₀ - ℒstar) / (T : ℝ) ≤ 4 * L * (ℒ θ₀ - ℒstar) / (T : ℝ) := by
    apply div_le_div_of_nonneg_right _ hT_pos.le
    nlinarith
  linarith

/-- Corollary recovering the literal constant form `4 κ ζ + 4 (ℒ(θ_0) - ℒ_*) / T` of Theorem 1
(`main.tex:512`) whenever `L ≤ 1`. -/
theorem dgd_convergence_of_byzantineRobust_le_one {n f : ℕ} {L κ ζ ℒstar : ℝ}
    {ℒ : E → ℝ} {g : E → E} {F : (Fin n → E) → E} {grads : ℕ → E → Fin n → E}
    {S : Finset (Fin n)} (hS : S.card = n - f)
    (hSmooth : IsSmooth L ℒ g) (hL1 : L ≤ 1) (hRobust : IsByzantineRobust f κ F)
    (hLower : ∀ x, ℒstar ≤ ℒ x)
    (hMean : ∀ t x, honestMean S (grads t x) = g x)
    (hVar : ∀ t x, honestVariance S (grads t x) ≤ ζ)
    (θ₀ : E) {T : ℕ} (hT : 0 < T) :
    ∃ t < T, ‖g (dgdIter L⁻¹ F grads θ₀ t)‖ ^ 2 ≤
      4 * κ * ζ + 4 * (ℒ θ₀ - ℒstar) / (T : ℝ) := by
  obtain ⟨_, t, ht, hbd⟩ :=
    dgd_convergence_of_byzantineRobust hS hSmooth hRobust hLower hMean hVar θ₀ hT
  have hL0 : 0 ≤ ℒ θ₀ - ℒstar := sub_nonneg.mpr (hLower θ₀)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨t, ht, hbd.trans ?_⟩
  have : 4 * L * (ℒ θ₀ - ℒstar) / (T : ℝ) ≤ 4 * (ℒ θ₀ - ℒstar) / (T : ℝ) := by
    apply div_le_div_of_nonneg_right _ hT_pos.le
    nlinarith
  linarith

/-- Counterexample showing that the smoothness factor `L` cannot be omitted in Theorem 1
(`main.tex:512`): for the `10`-smooth quadratic `ℒ(x) = 5 x²` on `ℝ` (`ℒ_* = 0`, `θ_0 = 1`,
`T = 1`, zero honest variance `ζ = 0`, `f = 0`, `κ = 0`), the single iterate `t = 0` has
`‖∇ℒ(θ_0)‖² = 100 > 20 = 4 · 0 · 0 + 4 (ℒ(θ_0) - ℒ_*) / 1`. -/
theorem not_dgd_convergence_without_smoothness :
    ∃ (L : ℝ) (ℒ g : ℝ → ℝ) (θ₀ ℒstar : ℝ),
      IsSmooth L ℒ g ∧ (∀ x, ℒstar ≤ ℒ x) ∧
      ‖g θ₀‖ ^ 2 > 4 * (0 : ℝ) * 0 + 4 * (ℒ θ₀ - ℒstar) / (1 : ℝ) := by
  refine ⟨10, fun x ↦ 5 * x ^ 2, fun x ↦ 10 * x, 1, 0, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun x y ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y - x)]
  · intro x
    positivity
  · norm_num

end SmoothDGD

/-! ### Giskard Binary-Search Median Protocol (Algorithm 1, Lemma 4, Theorem 5) -/

section GiskardMedian

/-- One binary-search step of Giskard (Algorithm 1, lines 13–15, `main.tex:815-816`):
given current interval `(left, right)`, midpoint `p = (left + right) / 2`, and total aggregated
count `totalCount`, update `right ← p` if `totalCount > ⌊n / 2⌋` (equivalently `totalCount > n/2`),
and `left ← p` otherwise. -/
@[expose] noncomputable def giskardStep (n : ℕ) (left right : ℝ) (totalCount : ℕ) : ℝ × ℝ :=
  let p := (left + right) / 2
  if n / 2 < totalCount then (left, p) else (p, right)

/-- Honest count at pivot `p` under either strict comparison `x_j < p` (`strict = true`,
Algorithm 1 / Protocol 1 `main.tex:757, 1455`) or non-strict comparison `x_j ≤ p`
(`strict = false`, Section 3.4 `main.tex:1015`). -/
noncomputable def honestCount {n : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → ℝ) (p : ℝ) : ℕ :=
  by
    classical
    exact if strict then (H.filter fun j ↦ x j < p).card else (H.filter fun j ↦ x j ≤ p).card

theorem honestCount_true {n : ℕ} (H : Finset (Fin n)) (x : Fin n → ℝ) (p : ℝ) :
    honestCount true H x p =
      (by classical exact (H.filter fun j ↦ x j < p).card) := by
  classical
  simp [honestCount]

theorem honestCount_false {n : ℕ} (H : Finset (Fin n)) (x : Fin n → ℝ) (p : ℝ) :
    honestCount false H x p =
      (by classical exact (H.filter fun j ↦ x j ≤ p).card) := by
  classical
  simp [honestCount]

/-- `N`-iteration binary search of Giskard starting from `(-u, u)`, where `byzCount t` is the
Byzantine contribution `C_B(t) ∈ {0, ..., f}` at iteration `t`. -/
noncomputable def giskardBinarySearch {n : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → ℝ) (u : ℝ) (byzCount : ℕ → ℕ) : ℕ → ℝ × ℝ
  | 0 => (-u, u)
  | t + 1 =>
      let lr := giskardBinarySearch strict H x u byzCount t
      let p := (lr.1 + lr.2) / 2
      giskardStep n lr.1 lr.2 (honestCount strict H x p + byzCount t)

theorem giskardBinarySearch_zero {n : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → ℝ) (u : ℝ) (byzCount : ℕ → ℕ) :
    giskardBinarySearch strict H x u byzCount 0 = (-u, u) := by rfl

theorem giskardBinarySearch_succ {n : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → ℝ) (u : ℝ) (byzCount : ℕ → ℕ) (t : ℕ) :
    let lr := giskardBinarySearch strict H x u byzCount t
    giskardBinarySearch strict H x u byzCount (t + 1) =
      giskardStep n lr.1 lr.2 (honestCount strict H x ((lr.1 + lr.2) / 2) + byzCount t) := by rfl

/-- Final scalar output `M̂ = (Left + Right) / 2` of Giskard after `N` iterations. -/
noncomputable def giskardMedian {n : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → ℝ) (u : ℝ) (byzCount : ℕ → ℕ) (N : ℕ) : ℝ :=
  let lr := giskardBinarySearch strict H x u byzCount N
  (lr.1 + lr.2) / 2

theorem giskardMedian_eq_midpoint {n : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → ℝ) (u : ℝ) (byzCount : ℕ → ℕ) (N : ℕ) :
    giskardMedian strict H x u byzCount N =
      ((giskardBinarySearch strict H x u byzCount N).1 +
        (giskardBinarySearch strict H x u byzCount N).2) / 2 := by rfl

/-- Coordinate-wise Giskard aggregator in `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def giskardCoordMedian {n D : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (u : ℝ) (byzCount : Fin D → ℕ → ℕ) (N : ℕ) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.equiv 2 (Fin D → ℝ) |>.symm fun d ↦
    giskardMedian strict H (fun j ↦ x j d) u (byzCount d) N

theorem giskardCoordMedian_apply {n D : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (u : ℝ) (byzCount : Fin D → ℕ → ℕ) (N : ℕ)
    (d : Fin D) :
    giskardCoordMedian strict H x u byzCount N d =
      giskardMedian strict H (fun j ↦ x j d) u (byzCount d) N := by rfl

/-- The `k`-th (0-indexed) order statistic of the honest subset `H` of `x : Fin n → ℝ`, built
directly on `TauCeti.orderStatistic`. -/
noncomputable def honestOrderStat {n : ℕ} (H : Finset (Fin n)) (x : Fin n → ℝ)
    (k : Fin H.card) : ℝ :=
  TauCeti.orderStatistic k (fun i : Fin H.card ↦ x (H.equivFin.symm i))

theorem honestOrderStat_le_iff {n : ℕ} (H : Finset (Fin n)) (x : Fin n → ℝ)
    (k : Fin H.card) (t : ℝ) :
    honestOrderStat H x k ≤ t ↔ (k : ℕ) < (H.filter fun j ↦ x j ≤ t).card := by
  classical
  unfold honestOrderStat
  rw [TauCeti.orderStatistic_le_iff]
  have hcard : (Finset.univ.filter fun i : Fin H.card ↦ x (H.equivFin.symm i) ≤ t).card =
      (H.filter fun j ↦ x j ≤ t).card := by
    refine Finset.card_bij (fun i _ ↦ (H.equivFin.symm i).1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨(H.equivFin.symm i).2, hi⟩
    · intro i₁ _ i₂ _ h
      exact H.equivFin.symm.injective (Subtype.ext h)
    · intro j hj
      obtain ⟨hjH, hxj⟩ := Finset.mem_filter.mp hj
      refine ⟨H.equivFin ⟨j, hjH⟩, ?_, by simp⟩
      simp [hxj]
  rw [hcard]

theorem honestOrderStat_lt_iff {n : ℕ} (H : Finset (Fin n)) (x : Fin n → ℝ)
    (k : Fin H.card) (t : ℝ) :
    honestOrderStat H x k < t ↔ (k : ℕ) < (H.filter fun j ↦ x j < t).card := by
  classical
  unfold honestOrderStat
  rw [TauCeti.orderStatistic_lt_iff]
  have hcard : (Finset.univ.filter fun i : Fin H.card ↦ x (H.equivFin.symm i) < t).card =
      (H.filter fun j ↦ x j < t).card := by
    refine Finset.card_bij (fun i _ ↦ (H.equivFin.symm i).1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨(H.equivFin.symm i).2, hi⟩
    · intro i₁ _ i₂ _ h
      exact H.equivFin.symm.injective (Subtype.ext h)
    · intro j hj
      obtain ⟨hjH, hxj⟩ := Finset.mem_filter.mp hj
      refine ⟨H.equivFin ⟨j, hjH⟩, ?_, by simp⟩
      simp [hxj]
  rw [hcard]

theorem honestOrderStat_mono {n : ℕ} (H : Finset (Fin n)) (x : Fin n → ℝ)
    {k₁ k₂ : Fin H.card} (hk : k₁ ≤ k₂) :
    honestOrderStat H x k₁ ≤ honestOrderStat H x k₂ := by
  rw [honestOrderStat_le_iff]
  have h2 := (honestOrderStat_le_iff H x k₂ (honestOrderStat H x k₂)).mp le_rfl
  exact lt_of_le_of_lt hk h2

theorem honestOrderStat_mem_Icc {n : ℕ} (H : Finset (Fin n)) (x : Fin n → ℝ)
    {u : ℝ} (hx : ∀ j ∈ H, x j ∈ Set.Icc (-u) u) (k : Fin H.card) :
    honestOrderStat H x k ∈ Set.Icc (-u) u := by
  unfold honestOrderStat
  rw [TauCeti.orderStatistic_def]
  exact hx _ (H.equivFin.symm _).2

/-- Exact interval width after `N` binary-search iterations: `Right_N - Left_N = 2 u / 2^N`. -/
theorem giskardBinarySearch_width {n : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → ℝ) (u : ℝ) (byzCount : ℕ → ℕ) (N : ℕ) :
    (giskardBinarySearch strict H x u byzCount N).2 -
      (giskardBinarySearch strict H x u byzCount N).1 = 2 * u / (2 : ℝ) ^ N := by
  induction N with
  | zero =>
    simp [giskardBinarySearch]
    ring
  | succ t ih =>
    simp only [giskardBinarySearch, giskardStep]
    split_ifs <;>
    · dsimp only
      rw [pow_succ, ← div_div]
      linarith

/-- If `N ≥ log₂(2 u / q)` (with `u > 0`, `q > 0`), then `Right_N - Left_N ≤ q`. -/
theorem giskardBinarySearch_width_le_of_log_le {n : ℕ} (strict : Bool) (H : Finset (Fin n))
    (x : Fin n → ℝ) {u q : ℝ} (hu : 0 < u) (hq : 0 < q) (byzCount : ℕ → ℕ) {N : ℕ}
    (hN : Real.logb 2 (2 * u / q) ≤ (N : ℝ)) :
    (giskardBinarySearch strict H x u byzCount N).2 -
      (giskardBinarySearch strict H x u byzCount N).1 ≤ q := by
  rw [giskardBinarySearch_width, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
  have h2u : 0 < 2 * u / q := by positivity
  have hrpow : 2 * u / q ≤ (2 : ℝ) ^ (N : ℝ) := by
    calc 2 * u / q = (2 : ℝ) ^ Real.logb 2 (2 * u / q) :=
          (Real.rpow_logb (by norm_num) (by norm_num) h2u).symm
      _ ≤ (2 : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hN
  rw [Real.rpow_natCast] at hrpow
  have := (div_le_iff₀ hq).mp hrpow
  linarith

/-- Helper arithmetic for the 0-indexed quantile indices `k₁ - 1 = ⌊n/2⌋ - f` and
`k₂ - 1 = ⌊n/2⌋` inside `Fin (n - f)` under `4 * f < n`. -/
private theorem quantile_indices_lt {n f : ℕ} (hf : 4 * f < n) :
    n / 2 - f < n - f ∧ n / 2 < n - f ∧ f ≤ n / 2 := by
  omega

/-- **Lemma 4 (Output Boundedness, `main.tex:1019-1033`)**:
Under `f < n / 4` (i.e. `4 * f < n`), honest inputs in `[-u, u]`, Byzantine per-iteration
counts `C_B(t) ≤ f`, and final interval width `Right - Left ≤ q`, Giskard's output `M̂`
satisfies `h_(k₁) - q / 2 ≤ M̂ ≤ h_(k₂) + q / 2`, where `k₁ = ⌊n/2⌋ + 1 - f` and
`k₂ = ⌊n/2⌋ + 1` (represented 0-indexed as `⌊n/2⌋ - f` and `⌊n/2⌋`). Holds identically for
both strict (`<`) and non-strict (`≤`) pivot comparisons. -/
theorem giskard_output_boundedness {n f : ℕ} (hf : 4 * f < n)
    (strict : Bool) {H : Finset (Fin n)} (hH : H.card = n - f)
    {x : Fin n → ℝ} {u q : ℝ} (hx : ∀ j ∈ H, x j ∈ Set.Icc (-u) u)
    {byzCount : ℕ → ℕ} (hByz : ∀ t, byzCount t ≤ f) {N : ℕ}
    (hWidth : (giskardBinarySearch strict H x u byzCount N).2 -
      (giskardBinarySearch strict H x u byzCount N).1 ≤ q) :
    let k₁ : Fin H.card := ⟨n / 2 - f, by omega⟩
    let k₂ : Fin H.card := ⟨n / 2, by omega⟩
    honestOrderStat H x k₁ - q / 2 ≤ giskardMedian strict H x u byzCount N ∧
      giskardMedian strict H x u byzCount N ≤ honestOrderStat H x k₂ + q / 2 := by
  classical
  intro k₁ k₂
  have hinv : ∀ t : ℕ,
      honestOrderStat H x k₁ ≤ (giskardBinarySearch strict H x u byzCount t).2 ∧
      (giskardBinarySearch strict H x u byzCount t).1 ≤ honestOrderStat H x k₂ := by
    intro t
    induction t with
    | zero =>
      simp only [giskardBinarySearch]
      exact ⟨(honestOrderStat_mem_Icc H x hx k₁).2, (honestOrderStat_mem_Icc H x hx k₂).1⟩
    | succ t ih =>
      simp only [giskardBinarySearch, giskardStep]
      set lr := giskardBinarySearch strict H x u byzCount t
      set p := (lr.1 + lr.2) / 2
      split_ifs with hgt
      · refine ⟨?_, ih.2⟩
        have hCH : n / 2 - f < honestCount strict H x p := by
          have := hByz t
          omega
        cases strict
        · simp only [honestCount, Bool.false_eq_true, ↓reduceIte] at hCH
          exact (honestOrderStat_le_iff H x k₁ p).mpr hCH
        · simp only [honestCount, ↓reduceIte] at hCH
          exact ((honestOrderStat_lt_iff H x k₁ p).mpr hCH).le
      · refine ⟨ih.1, ?_⟩
        have hCH : honestCount strict H x p ≤ n / 2 := by omega
        cases strict
        · simp only [honestCount, Bool.false_eq_true, ↓reduceIte] at hCH
          by_contra hlt
          push Not at hlt
          have := (honestOrderStat_le_iff H x k₂ p).mp hlt.le
          exact not_lt_of_ge hCH this
        · simp only [honestCount, ↓reduceIte] at hCH
          by_contra hlt
          push Not at hlt
          have := (honestOrderStat_lt_iff H x k₂ p).mp hlt
          exact not_lt_of_ge hCH this
  obtain ⟨hR, hL⟩ := hinv N
  unfold giskardMedian
  constructor <;> linarith

/-- **Variance bound on the quantile bracket (Eq. `\eqref{eq:chebyshev-bound}`,
Appendix C.6 `main.tex:1650-1668`)**: for any `v ∈ [h_(k₁), h_(k₂)]`,
`(v - x̄_H)² ≤ ((n - f) / (⌈n/2⌉ - f)) · σ_H²`. -/
theorem giskard_quantile_variance_bound {n f : ℕ} (hf : 4 * f < n)
    {H : Finset (Fin n)} (hH : H.card = n - f) (x : Fin n → ℝ)
    {v : ℝ}
    (hv₁ : honestOrderStat H x ⟨n / 2 - f, by omega⟩ ≤ v)
    (hv₂ : v ≤ honestOrderStat H x ⟨n / 2, by omega⟩) :
    (v - honestMean H x) ^ 2 ≤
      (((n - f : ℕ) : ℝ) / (((n + 1) / 2 - f : ℕ) : ℝ)) * honestVariance H x := by
  classical
  have hceil_pos : 0 < (n + 1) / 2 - f := by omega
  have hH_pos : 0 < H.card := by omega
  have hle_count : (n + 1) / 2 - f ≤ (H.filter fun j ↦ x j ≤ v).card := by
    have h1 := (honestOrderStat_le_iff H x ⟨n / 2 - f, by omega⟩ v).mp hv₁
    change n / 2 - f < (H.filter fun j ↦ x j ≤ v).card at h1
    omega
  have hge_count : (n + 1) / 2 - f ≤ (H.filter fun j ↦ v ≤ x j).card := by
    have hlt : (H.filter fun j ↦ x j < v).card ≤ n / 2 := by
      by_contra hgt
      push Not at hgt
      have := (honestOrderStat_lt_iff H x ⟨n / 2, by omega⟩ v).mpr hgt
      linarith
    have hpart : (H.filter fun j ↦ x j < v).card + (H.filter fun j ↦ v ≤ x j).card = H.card := by
      have hdisj : Disjoint (H.filter fun j ↦ x j < v) (H.filter fun j ↦ v ≤ x j) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        exact not_lt_of_ge h2 h1
      have hunion : (H.filter fun j ↦ x j < v) ∪ (H.filter fun j ↦ v ≤ x j) = H := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hj ↦ (lt_or_ge (x j) v).imp (⟨hj, ·⟩) (⟨hj, ·⟩)⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hcore : (((n + 1) / 2 - f : ℕ) : ℝ) * (v - honestMean H x) ^ 2 ≤
      ∑ j ∈ H, (x j - honestMean H x) ^ 2 := by
    rcases le_or_gt (honestMean H x) v with hmv | hvm
    · let Sge := H.filter fun j ↦ v ≤ x j
      have hcard : (((n + 1) / 2 - f : ℕ) : ℝ) ≤ (Sge.card : ℝ) := Nat.cast_le.mpr hge_count
      calc (((n + 1) / 2 - f : ℕ) : ℝ) * (v - honestMean H x) ^ 2
          ≤ (Sge.card : ℝ) * (v - honestMean H x) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        _ = ∑ _j ∈ Sge, (v - honestMean H x) ^ 2 := by simp
        _ ≤ ∑ j ∈ Sge, (x j - honestMean H x) ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hxv : v ≤ x j := (Finset.mem_filter.mp hj).2
            nlinarith
        _ ≤ ∑ j ∈ H, (x j - honestMean H x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _
    · let Sle := H.filter fun j ↦ x j ≤ v
      have hcard : (((n + 1) / 2 - f : ℕ) : ℝ) ≤ (Sle.card : ℝ) := Nat.cast_le.mpr hle_count
      calc (((n + 1) / 2 - f : ℕ) : ℝ) * (v - honestMean H x) ^ 2
          ≤ (Sle.card : ℝ) * (v - honestMean H x) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        _ = ∑ _j ∈ Sle, (v - honestMean H x) ^ 2 := by simp
        _ ≤ ∑ j ∈ Sle, (x j - honestMean H x) ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hxv : x j ≤ v := (Finset.mem_filter.mp hj).2
            nlinarith
        _ ≤ ∑ j ∈ H, (x j - honestMean H x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _
  have hvar_eq : ∑ j ∈ H, (x j - honestMean H x) ^ 2 = ((n - f : ℕ) : ℝ) * honestVariance H x := by
    rw [honestVariance, hH]
    have hnf_ne : (((n - f : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnorm : ∑ j ∈ H, ‖x j - honestMean H x‖ ^ 2 = ∑ j ∈ H, (x j - honestMean H x) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    field_simp [hnf_ne]
  have hc_pos : (0 : ℝ) < (((n + 1) / 2 - f : ℕ) : ℝ) := Nat.cast_pos.mpr hceil_pos
  rw [hvar_eq] at hcore
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
  linarith

/-- Scalar mean-squared-error bound before substituting `q² ≤ σ_H²`:
`(M̂ - x̄_H)² ≤ 2 κ₀ σ_H² + q² / 2` where `κ₀ = (n - f) / (⌈n/2⌉ - f)`. -/
theorem giskard_scalar_mse_bound {n f : ℕ} (hf : 4 * f < n)
    (strict : Bool) {H : Finset (Fin n)} (hH : H.card = n - f)
    {x : Fin n → ℝ} {u q : ℝ} (hq : 0 ≤ q) (hx : ∀ j ∈ H, x j ∈ Set.Icc (-u) u)
    {byzCount : ℕ → ℕ} (hByz : ∀ t, byzCount t ≤ f) {N : ℕ}
    (hWidth : (giskardBinarySearch strict H x u byzCount N).2 -
      (giskardBinarySearch strict H x u byzCount N).1 ≤ q) :
    (giskardMedian strict H x u byzCount N - honestMean H x) ^ 2 ≤
      (2 * (((n - f : ℕ) : ℝ) / (((n + 1) / 2 - f : ℕ) : ℝ))) * honestVariance H x + q ^ 2 / 2 := by
  obtain ⟨hb₁, hb₂⟩ := giskard_output_boundedness hf strict hH hx hByz hWidth
  set k₁ : Fin H.card := ⟨n / 2 - f, by omega⟩
  set k₂ : Fin H.card := ⟨n / 2, by omega⟩
  set M := giskardMedian strict H x u byzCount N
  have hk₁₂ : honestOrderStat H x k₁ ≤ honestOrderStat H x k₂ :=
    honestOrderStat_mono H x (by simp [k₁, k₂])
  let v := max (honestOrderStat H x k₁) (min M (honestOrderStat H x k₂))
  have hv₁ : honestOrderStat H x k₁ ≤ v := le_max_left _ _
  have hv₂ : v ≤ honestOrderStat H x k₂ := max_le hk₁₂ (min_le_right _ _)
  have hδ : |M - v| ≤ q / 2 := by
    rw [abs_le]
    rcases le_total M (honestOrderStat H x k₁) with h1 | h1
    · have hv_eq : v = honestOrderStat H x k₁ := by
        simp only [v, min_eq_left (h1.trans hk₁₂), max_eq_left h1]
      rw [hv_eq]
      constructor <;> linarith
    · rcases le_total M (honestOrderStat H x k₂) with h2 | h2
      · have hv_eq : v = M := by
          simp only [v, min_eq_left h2, max_eq_right h1]
        rw [hv_eq, sub_self]
        constructor <;> linarith
      · have hv_eq : v = honestOrderStat H x k₂ := by
          simp only [v, min_eq_right h2, max_eq_right hk₁₂]
        rw [hv_eq]
        constructor <;> linarith
  have hδ_sq : (M - v) ^ 2 ≤ q ^ 2 / 4 := by
    have h1 : (M - v) ^ 2 ≤ (q / 2) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (M - v)]) hδ
    linarith
  have hv_var := giskard_quantile_variance_bound hf hH x hv₁ hv₂
  have hsplit : (M - honestMean H x) ^ 2 ≤ 2 * (v - honestMean H x) ^ 2 + 2 * (M - v) ^ 2 := by
    nlinarith [sq_nonneg ((v - honestMean H x) - (M - v))]
  linarith

/-- **Theorem 5 (`(f, κ)`-robustness of Giskard,
`main.tex:1035-1047`, Appendix C.6 `main.tex:1644-1681`)**: under `f < n / 4`, honest inputs in
`[-u, u]`, Byzantine bit counts `C_B(t) ≤ f`, and termination precision `q² ≤ σ_H²`, Giskard's
scalar output satisfies `(M̂ - x̄_H)² ≤ κ σ_H²` with `κ = 2(n - f) / (⌈n/2⌉ - f) + 1/2`. -/
theorem giskard_scalar_robustness {n f : ℕ} (hf : 4 * f < n)
    (strict : Bool) {H : Finset (Fin n)} (hH : H.card = n - f)
    {x : Fin n → ℝ} {u q : ℝ} (hq : 0 ≤ q) (hx : ∀ j ∈ H, x j ∈ Set.Icc (-u) u)
    {byzCount : ℕ → ℕ} (hByz : ∀ t, byzCount t ≤ f) {N : ℕ}
    (hWidth : (giskardBinarySearch strict H x u byzCount N).2 -
      (giskardBinarySearch strict H x u byzCount N).1 ≤ q)
    (hPrec : q ^ 2 ≤ honestVariance H x) :
    ‖giskardMedian strict H x u byzCount N - honestMean H x‖ ^ 2 ≤
      (2 * (((n - f : ℕ) : ℝ) / (((n + 1) / 2 - f : ℕ) : ℝ)) + 1 / 2) *
        honestVariance H x := by
  have hmse := giskard_scalar_mse_bound hf strict hH hq hx hByz hWidth
  rw [Real.norm_eq_abs, sq_abs]
  linarith

/-- Coordinate-wise decomposition of Euclidean empirical mean on `EuclideanSpace ℝ (Fin D)`. -/
theorem honestMean_coord {n D : ℕ} (H : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    honestMean H x d = honestMean H (fun j ↦ x j d) := by
  simp [honestMean]

/-- Coordinate-wise decomposition of Euclidean empirical variance on `EuclideanSpace ℝ (Fin D)`. -/
theorem honestVariance_eq_sum_coords {n D : ℕ} (H : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    honestVariance H x = ∑ d : Fin D, honestVariance H (fun j ↦ x j d) := by
  unfold honestVariance
  rw [← Finset.sum_div]
  congr 1
  calc ∑ j ∈ H, ‖x j - honestMean H x‖ ^ 2
      = ∑ j ∈ H, ∑ d : Fin D, ‖x j d - honestMean H (fun i ↦ x i d)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          simp [honestMean_coord]
    _ = ∑ d : Fin D, ∑ j ∈ H, ‖x j d - honestMean H (fun i ↦ x i d)‖ ^ 2 := Finset.sum_comm

/-- Coordinate-wise MSE bound in `EuclideanSpace ℝ (Fin D)` (lifting scalar Lemma 4 + Theorem 5
to `ℝ^D` as in Section 3.4 `main.tex:1013`):
`‖M̂ - x̄_H‖₂² ≤ 2 κ₀ σ_H² + D q² / 2`. -/
theorem giskard_coord_mse_bound {n f D : ℕ} (hf : 4 * f < n)
    (strict : Bool) {H : Finset (Fin n)} (hH : H.card = n - f)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} {u q : ℝ} (hq : 0 ≤ q)
    (hx : ∀ j ∈ H, ∀ d : Fin D, x j d ∈ Set.Icc (-u) u)
    {byzCount : Fin D → ℕ → ℕ} (hByz : ∀ d t, byzCount d t ≤ f) {N : ℕ}
    (hWidth : ∀ d : Fin D,
      (giskardBinarySearch strict H (fun j ↦ x j d) u (byzCount d) N).2 -
      (giskardBinarySearch strict H (fun j ↦ x j d) u (byzCount d) N).1 ≤ q) :
    ‖giskardCoordMedian strict H x u byzCount N - honestMean H x‖ ^ 2 ≤
      (2 * (((n - f : ℕ) : ℝ) / (((n + 1) / 2 - f : ℕ) : ℝ))) * honestVariance H x +
        (D : ℝ) * q ^ 2 / 2 := by
  rw [EuclideanSpace.norm_sq_eq, honestVariance_eq_sum_coords, Finset.mul_sum]
  calc ∑ d : Fin D, ‖giskardCoordMedian strict H x u byzCount N d - honestMean H x d‖ ^ 2
      = ∑ d : Fin D, (giskardMedian strict H (fun j ↦ x j d) u (byzCount d) N -
          honestMean H (fun j ↦ x j d)) ^ 2 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          simp [giskardCoordMedian, honestMean_coord, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ d : Fin D, ((2 * (((n - f : ℕ) : ℝ) / (((n + 1) / 2 - f : ℕ) : ℝ))) *
          honestVariance H (fun j ↦ x j d) + q ^ 2 / 2) := by
          refine Finset.sum_le_sum fun d _ ↦
            giskard_scalar_mse_bound hf strict hH hq (fun j hj ↦ hx j hj d) (hByz d) (hWidth d)
    _ = (∑ d : Fin D, (2 * (((n - f : ℕ) : ℝ) / (((n + 1) / 2 - f : ℕ) : ℝ))) *
          honestVariance H (fun j ↦ x j d)) + (D : ℝ) * q ^ 2 / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring

/-- Coordinate-wise `(f, κ)`-robustness of Giskard in `EuclideanSpace ℝ (Fin D)` under
`D · q² ≤ σ_H²` (matching Section 3.4 `main.tex:1013` and Theorem 5). -/
theorem giskard_coord_robustness {n f D : ℕ} (hf : 4 * f < n)
    (strict : Bool) {H : Finset (Fin n)} (hH : H.card = n - f)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} {u q : ℝ} (hq : 0 ≤ q)
    (hx : ∀ j ∈ H, ∀ d : Fin D, x j d ∈ Set.Icc (-u) u)
    {byzCount : Fin D → ℕ → ℕ} (hByz : ∀ d t, byzCount d t ≤ f) {N : ℕ}
    (hWidth : ∀ d : Fin D,
      (giskardBinarySearch strict H (fun j ↦ x j d) u (byzCount d) N).2 -
      (giskardBinarySearch strict H (fun j ↦ x j d) u (byzCount d) N).1 ≤ q)
    (hPrec : (D : ℝ) * q ^ 2 ≤ honestVariance H x) :
    ‖giskardCoordMedian strict H x u byzCount N - honestMean H x‖ ^ 2 ≤
      (2 * (((n - f : ℕ) : ℝ) / (((n + 1) / 2 - f : ℕ) : ℝ)) + 1 / 2) *
        honestVariance H x := by
  have hmse := giskard_coord_mse_bound hf strict hH hq hx hByz hWidth
  linarith

/-- Non-degenerate intended-domain witness jointly inhabiting all hypotheses of Lemma 4 and
Theorem 5 (`n = 5`, `f = 1`, `D = 2`, `u = 4`, `q = 1`, `N = 3`, distinct non-trivial honest
vectors and an active Byzantine node contributing `C_B = 1`). -/
theorem robustness_nonvacuity_witness :
    ∃ (H : Finset (Fin 5)) (x : Fin 5 → EuclideanSpace ℝ (Fin 2)) (byzCount : Fin 2 → ℕ → ℕ),
      4 * 1 < 5 ∧ H.card = 5 - 1 ∧
      (∀ j ∈ H, ∀ d : Fin 2, x j d ∈ Set.Icc (-(4 : ℝ)) 4) ∧
      (∀ d t, byzCount d t ≤ 1) ∧
      (∀ d : Fin 2,
        (giskardBinarySearch true H (fun j ↦ x j d) 4 (byzCount d) 3).2 -
        (giskardBinarySearch true H (fun j ↦ x j d) 4 (byzCount d) 3).1 ≤ 1) ∧
      (2 : ℝ) * (1 : ℝ) ^ 2 ≤ honestVariance H x ∧
      ‖giskardCoordMedian true H x 4 byzCount 3 - honestMean H x‖ ^ 2 ≤
        (2 * (((5 - 1 : ℕ) : ℝ) / (((5 + 1) / 2 - 1 : ℕ) : ℝ)) + 1 / 2) *
          honestVariance H x := by
  let H : Finset (Fin 5) := {0, 1, 2, 3}
  let mkVec : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun a b ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]
  let x : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    ![mkVec (-4) (-4), mkVec (-2) (-2), mkVec 2 2, mkVec 4 4, mkVec 100 (-100)]
  let byzCount : Fin 2 → ℕ → ℕ := fun _ _ ↦ 1
  have hH : H.card = 5 - 1 := by decide
  have hx : ∀ j ∈ H, ∀ d : Fin 2, x j d ∈ Set.Icc (-(4 : ℝ)) 4 := by
    intro j hj d
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> fin_cases d <;>
      simp [x, mkVec] <;> norm_num
  have hByz : ∀ d t, byzCount d t ≤ 1 := fun _ _ ↦ le_rfl
  have hWidth : ∀ d : Fin 2,
      (giskardBinarySearch true H (fun j ↦ x j d) 4 (byzCount d) 3).2 -
      (giskardBinarySearch true H (fun j ↦ x j d) 4 (byzCount d) 3).1 ≤ 1 := by
    intro d
    rw [giskardBinarySearch_width]
    norm_num
  have hVar : (2 : ℝ) * (1 : ℝ) ^ 2 ≤ honestVariance H x := by
    rw [honestVariance_eq_sum_coords]
    have hcoord : ∀ d : Fin 2, honestVariance H (fun j ↦ x j d) = 10 := by
      intro d
      have hmean : honestMean H (fun j ↦ x j d) = 0 := by
        unfold honestMean
        fin_cases d <;> simp [H, x, mkVec]
      rw [honestVariance, hmean]
      have hcardR : (H.card : ℝ) = 4 := by norm_num [H]
      rw [hcardR]
      fin_cases d <;>
        simp [H, x, mkVec, Real.norm_eq_abs, sq_abs] <;> norm_num
    rw [Fin.sum_univ_two, hcoord 0, hcoord 1]
    norm_num
  refine ⟨H, x, byzCount, by decide, hH, hx, hByz, hWidth, hVar, ?_⟩
  exact giskard_coord_robustness (by decide) true hH (by norm_num) hx hByz hWidth hVar

end GiskardMedian

end Papers.arxiv_2606_19129
