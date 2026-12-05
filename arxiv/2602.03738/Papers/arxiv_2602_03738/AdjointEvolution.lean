module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.Model

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backward Adjoint Markov Evolution on Subsets

Constructs the backward-in-time linear adjoint Markov evolution on any nonempty subset
$K \subseteq \{1, \dots, N\}$ over a finite time interval $[a, b] \subseteq [0, \infty)$ for a
symmetric coupled opinion-network trajectory via Picard–Lindelöf gluing, and verifies mass
conservation, support on $K$, and nonnegativity via Dini–Gronwall estimates.

## Main declarations

- `adjointTime`, `adjointRate`, `adjointVF`: backward-time coordinate and adjoint vector field.
- `adjoint_global_exists`: global existence on $[0, b - a]$ of the nonnegative unit-sum adjoint
  solution starting from the uniform distribution on $K$.

## Source correspondence

- Supports Theorem 3.1 (`Thm: Exp, logistic weight dynamics`, `main.tex:255-302`) without extra
  integrability assumptions by constructing the backward adjoint flow used in
  `DiscreteHarnack.lean`.
-/

open Filter MeasureTheory Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2602_03738

section

/-- Continuity of finite sums of continuous functions into `ℝ`. -/
public theorem continuous_sum {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity on a set of finite sums of continuous-on functions into `ℝ`. -/
public theorem continuousOn_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (A : Set ℝ)
    (hf : ∀ a ∈ s, ContinuousOn (f a) A) :
    ContinuousOn (fun t ↦ ∑ a ∈ s, f a t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Within-set derivative of a finite sum of `ℝ`-valued functions. -/
public theorem hasDerivWithinAt_sum {α : Type*} (s : Finset α) (f f' : α → ℝ → ℝ)
    (A : Set ℝ) (t : ℝ) (hf : ∀ a ∈ s, HasDerivWithinAt (f a) (f' a t) A t) :
    HasDerivWithinAt (fun r ↦ ∑ a ∈ s, f a r) (∑ a ∈ s, f' a t) A t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t A (0 : ℝ)
  | insert a s ha ih =>
    have heq : (fun r ↦ ∑ b ∈ insert a s, f b r) = fun r ↦ f a r + ∑ b ∈ s, f b r := by
      ext r; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Clamped backward time map $\tau \mapsto b - \mathrm{clamp}_{[0, b-a]}(\tau)$. -/
@[expose] public noncomputable def adjointTime (a b τ : ℝ) : ℝ :=
  b - max 0 (min τ (b - a))

/-- Clamped backward time takes values in $[a, b]$. -/
public theorem adjointTime_mem_Icc {a b : ℝ} (hab : a ≤ b) (τ : ℝ) :
    adjointTime a b τ ∈ Set.Icc a b := by
  have h1 : 0 ≤ max 0 (min τ (b - a)) := le_max_left 0 _
  have h2 : max 0 (min τ (b - a)) ≤ b - a := max_le (sub_nonneg.mpr hab) (min_le_right _ _)
  exact ⟨by dsimp [adjointTime]; linarith, by dsimp [adjointTime]; linarith⟩

/-- On $[0, b - a]$, `adjointTime a b τ` simplifies to `b - τ`. -/
public theorem adjointTime_eq_sub {a b τ : ℝ} (hτ : τ ∈ Set.Icc 0 (b - a)) :
    adjointTime a b τ = b - τ := by
  rw [adjointTime, min_eq_left hτ.2, max_eq_right hτ.1]

private lemma continuous_adjointTime (a b : ℝ) : Continuous (adjointTime a b) :=
  continuous_const.sub (continuous_const.max (continuous_id.min continuous_const))

/-- Symmetrized interaction rate $w_{uv}(t) \phi(x_v(t) - x_u(t))$ at backward time. -/
@[expose] public noncomputable def adjointRate {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (a b τ : ℝ) (u v : Fin N) : ℝ :=
  let t := adjointTime a b τ
  w t u v * φ (x t v - x t u)

public theorem adjointRate_def {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (a b τ : ℝ) (u v : Fin N) :
    adjointRate φ x w a b τ u v =
      w (adjointTime a b τ) u v * φ (x (adjointTime a b τ) v - x (adjointTime a b τ) u) := rfl

/-- Symmetry of `adjointRate` for symmetric weight trajectories and even $\phi$. -/
public theorem adjointRate_symm {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hw_symm : ∀ t ≥ 0, ∀ u v, w t u v = w t v u)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (τ : ℝ) (u v : Fin N) :
    adjointRate φ x w a b τ u v = adjointRate φ x w a b τ v u := by
  have ht0 : 0 ≤ adjointTime a b τ := ha.trans (adjointTime_mem_Icc hab τ).1
  have hdiff : x (adjointTime a b τ) v - x (adjointTime a b τ) u ∈ Set.Icc (-2 : ℝ) 2 :=
    htraj.opinion_diff_mem_Icc ht0 u v
  rw [adjointRate, adjointRate, hw_symm _ ht0 u v, ← hstd.phi_symm _ hdiff, neg_sub]

/-- Bounds $0 \le \mathrm{adjointRate} \le 1$. -/
public theorem adjointRate_mem_Icc {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (τ : ℝ) (u v : Fin N) :
    adjointRate φ x w a b τ u v ∈ Set.Icc (0 : ℝ) 1 := by
  have ht0 : 0 ≤ adjointTime a b τ := ha.trans (adjointTime_mem_Icc hab τ).1
  have hw := htraj.weight_mem_box _ ht0 u v
  have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht0 u v)
  refine ⟨mul_nonneg hw.1 hφ.1, ?_⟩
  calc w (adjointTime a b τ) u v * φ (x (adjointTime a b τ) v - x (adjointTime a b τ) u)
      ≤ 1 * 1 := mul_le_mul hw.2 hφ.2 hφ.1 zero_le_one
    _ = 1 := one_mul 1

/-- Vector field of the backward-in-time adjoint evolution supported on $K$. -/
@[expose] public noncomputable def adjointVF {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (K : Finset (Fin N)) (a b τ : ℝ) (q : Fin N → ℝ) : Fin N → ℝ :=
  fun u ↦ if u ∈ K then
    ∑ v ∈ K, adjointRate φ x w a b τ u v *
      (q v / degree (w (adjointTime a b τ)) v - q u / degree (w (adjointTime a b τ)) u)
  else 0

public theorem adjointVF_def {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (K : Finset (Fin N)) (a b τ : ℝ) (q : Fin N → ℝ) (u : Fin N) :
    adjointVF φ x w K a b τ q u =
      if u ∈ K then
        ∑ v ∈ K, adjointRate φ x w a b τ u v *
          (q v / degree (w (adjointTime a b τ)) v - q u / degree (w (adjointTime a b τ)) u)
      else 0 := rfl

private lemma continuous_adjointVF_const {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (K : Finset (Fin N)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (q : Fin N → ℝ) :
    Continuous (fun τ ↦ adjointVF φ x w K a b τ q) := by
  obtain ⟨Lφ, hLφ⟩ := hstd.phi_lipschitz
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) := hLφ.continuousOn
  have ht_cont : Continuous (adjointTime a b) := continuous_adjointTime a b
  have ht_mem : ∀ τ : ℝ, adjointTime a b τ ∈ Set.Ici (0 : ℝ) :=
    fun τ ↦ ha.trans (adjointTime_mem_Icc hab τ).1
  have hx_cont : ∀ i : Fin N, Continuous (fun τ ↦ x (adjointTime a b τ) i) := fun i ↦
    (htraj.continuousOn_opinion i).comp_continuous ht_cont ht_mem
  have hw_cont : ∀ i j : Fin N, Continuous (fun τ ↦ w (adjointTime a b τ) i j) := fun i j ↦
    (htraj.continuousOn_weight i j).comp_continuous ht_cont ht_mem
  have hdeg_cont : ∀ i : Fin N, Continuous (fun τ ↦ degree (w (adjointTime a b τ)) i) := fun i ↦ by
    have heq : (fun τ ↦ degree (w (adjointTime a b τ)) i) =
        fun τ ↦ ∑ j : Fin N, w (adjointTime a b τ) i j := by
      ext τ; rw [degree_eq_sum]
    rw [heq]
    exact continuous_sum Finset.univ _ fun j _ ↦ hw_cont i j
  have hdeg_ne : ∀ i : Fin N, ∀ τ : ℝ, degree (w (adjointTime a b τ)) i ≠ 0 := fun i τ ↦
    ne_of_gt (degree_pos (htraj.weight_mem_box _ (ht_mem τ))
      (htraj.diag_eq_one _ (ht_mem τ)) i)
  refine continuous_pi fun u ↦ ?_
  by_cases hu : u ∈ K
  · simp only [adjointVF, hu, ↓reduceIte]
    refine continuous_sum K _ fun v _ ↦ ?_
    have hrate : Continuous (fun τ ↦ adjointRate φ x w a b τ u v) := by
      refine (hw_cont u v).mul ?_
      exact hφ_cont.comp_continuous ((hx_cont v).sub (hx_cont u))
        fun τ ↦ htraj.opinion_diff_mem_Icc (ht_mem τ) u v
    exact hrate.mul ((continuous_const.div (hdeg_cont v) (hdeg_ne v)).sub
      (continuous_const.div (hdeg_cont u) (hdeg_ne u)))
  · simp only [adjointVF, hu, ↓reduceIte, continuous_const]

private lemma lipschitzWith_adjointVF {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (K : Finset (Fin N)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (τ : ℝ) :
    LipschitzWith (2 * (N : ℝ≥0)) (adjointVF φ x w K a b τ) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro u
  by_cases hu : u ∈ K
  · simp only [adjointVF, hu, ↓reduceIte, Real.dist_eq]
    have ht0 : 0 ≤ adjointTime a b τ := ha.trans (adjointTime_mem_Icc hab τ).1
    rw [← Finset.sum_sub_distrib]
    calc |∑ v ∈ K, (adjointRate φ x w a b τ u v *
            (q₁ v / degree (w (adjointTime a b τ)) v -
             q₁ u / degree (w (adjointTime a b τ)) u) -
            adjointRate φ x w a b τ u v *
            (q₂ v / degree (w (adjointTime a b τ)) v -
             q₂ u / degree (w (adjointTime a b τ)) u))|
        ≤ ∑ v ∈ K, |adjointRate φ x w a b τ u v *
            ((q₁ v - q₂ v) / degree (w (adjointTime a b τ)) v -
             (q₁ u - q₂ u) / degree (w (adjointTime a b τ)) u)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
          have heq : (q₁ v / degree (w (adjointTime a b τ)) v -
              q₁ u / degree (w (adjointTime a b τ)) u) -
              (q₂ v / degree (w (adjointTime a b τ)) v -
              q₂ u / degree (w (adjointTime a b τ)) u) =
              (q₁ v - q₂ v) / degree (w (adjointTime a b τ)) v -
              (q₁ u - q₂ u) / degree (w (adjointTime a b τ)) u := by ring
          rw [← mul_sub, heq]
      _ ≤ ∑ _v ∈ K, (2 * dist q₁ q₂) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hr := adjointRate_mem_Icc hstd htraj ha hab τ u v
          have hdv : 1 ≤ degree (w (adjointTime a b τ)) v :=
            degree_ge_one (htraj.weight_mem_box _ ht0) (htraj.diag_eq_one _ ht0) v
          have hdu : 1 ≤ degree (w (adjointTime a b τ)) u :=
            degree_ge_one (htraj.weight_mem_box _ ht0) (htraj.diag_eq_one _ ht0) u
          have hqv : |q₁ v - q₂ v| ≤ dist q₁ q₂ := by
            simpa [Real.dist_eq] using dist_le_pi_dist q₁ q₂ v
          have hqu : |q₁ u - q₂ u| ≤ dist q₁ q₂ := by
            simpa [Real.dist_eq] using dist_le_pi_dist q₁ q₂ u
          have hterm1 : |(q₁ v - q₂ v) / degree (w (adjointTime a b τ)) v| ≤ dist q₁ q₂ := by
            rw [abs_div, abs_of_pos (by linarith : 0 < degree (w (adjointTime a b τ)) v)]
            exact (div_le_self (abs_nonneg _) hdv).trans hqv
          have hterm2 : |(q₁ u - q₂ u) / degree (w (adjointTime a b τ)) u| ≤ dist q₁ q₂ := by
            rw [abs_div, abs_of_pos (by linarith : 0 < degree (w (adjointTime a b τ)) u)]
            exact (div_le_self (abs_nonneg _) hdu).trans hqu
          rw [abs_mul, abs_of_nonneg hr.1]
          calc adjointRate φ x w a b τ u v *
                |(q₁ v - q₂ v) / degree (w (adjointTime a b τ)) v -
                 (q₁ u - q₂ u) / degree (w (adjointTime a b τ)) u|
              ≤ 1 * (2 * dist q₁ q₂) := by
                refine mul_le_mul hr.2 ?_ (abs_nonneg _) zero_le_one
                exact (abs_sub _ _).trans (by linarith)
            _ = 2 * dist q₁ q₂ := one_mul _
      _ = (K.card : ℝ) * (2 * dist q₁ q₂) := by simp
      _ ≤ (N : ℝ) * (2 * dist q₁ q₂) := by
          have hcard : (K.card : ℝ) ≤ N := by
            calc (K.card : ℝ) ≤ (Fintype.card (Fin N) : ℝ) :=
                  Nat.cast_le.mpr (Finset.card_le_univ K)
              _ = N := by simp
          gcongr
      _ = ((2 * (N : ℝ≥0) : ℝ≥0) : ℝ) * dist q₁ q₂ := by push_cast; ring
  · simp only [adjointVF, hu, ↓reduceIte, dist_self]
    positivity

private lemma norm_adjointVF_le {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (K : Finset (Fin N)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (τ : ℝ) {q : Fin N → ℝ} (hq : ‖q‖ ≤ 2) :
    ‖adjointVF φ x w K a b τ q‖ ≤ (4 * (N : ℝ≥0) : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro u
  by_cases hu : u ∈ K
  · simp only [adjointVF, hu, ↓reduceIte, Real.norm_eq_abs]
    have ht0 : 0 ≤ adjointTime a b τ := ha.trans (adjointTime_mem_Icc hab τ).1
    calc |∑ v ∈ K, adjointRate φ x w a b τ u v *
            (q v / degree (w (adjointTime a b τ)) v -
             q u / degree (w (adjointTime a b τ)) u)|
        ≤ ∑ v ∈ K, |adjointRate φ x w a b τ u v *
            (q v / degree (w (adjointTime a b τ)) v -
             q u / degree (w (adjointTime a b τ)) u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ K, (4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hr := adjointRate_mem_Icc hstd htraj ha hab τ u v
          have hdv : 1 ≤ degree (w (adjointTime a b τ)) v :=
            degree_ge_one (htraj.weight_mem_box _ ht0) (htraj.diag_eq_one _ ht0) v
          have hdu : 1 ≤ degree (w (adjointTime a b τ)) u :=
            degree_ge_one (htraj.weight_mem_box _ ht0) (htraj.diag_eq_one _ ht0) u
          have hqv : |q v| ≤ 2 := (norm_le_pi_norm q v).trans hq
          have hqu : |q u| ≤ 2 := (norm_le_pi_norm q u).trans hq
          have ht1 : |q v / degree (w (adjointTime a b τ)) v| ≤ 2 := by
            rw [abs_div, abs_of_pos (by linarith : 0 < degree (w (adjointTime a b τ)) v)]
            exact (div_le_self (abs_nonneg _) hdv).trans hqv
          have ht2 : |q u / degree (w (adjointTime a b τ)) u| ≤ 2 := by
            rw [abs_div, abs_of_pos (by linarith : 0 < degree (w (adjointTime a b τ)) u)]
            exact (div_le_self (abs_nonneg _) hdu).trans hqu
          rw [abs_mul, abs_of_nonneg hr.1]
          calc adjointRate φ x w a b τ u v *
                |q v / degree (w (adjointTime a b τ)) v -
                 q u / degree (w (adjointTime a b τ)) u|
              ≤ 1 * 4 := mul_le_mul hr.2 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
                zero_le_one
            _ = 4 := one_mul 4
      _ = (K.card : ℝ) * 4 := by simp
      _ ≤ (N : ℝ) * 4 := by
          have hcard : (K.card : ℝ) ≤ N := by
            calc (K.card : ℝ) ≤ (Fintype.card (Fin N) : ℝ) :=
                  Nat.cast_le.mpr (Finset.card_le_univ K)
              _ = N := by simp
          gcongr
      _ = ((4 * (N : ℝ≥0) : ℝ≥0) : ℝ) := by push_cast; ring
  · simp only [adjointVF, hu, ↓reduceIte, norm_zero]
    positivity

/-- Coordinate projection of a `HasDerivWithinAt` on `ℝ → Fin N → ℝ`. -/
public theorem hasDerivWithinAt_coord {N : ℕ} {α : ℝ → Fin N → ℝ} {v : Fin N → ℝ}
    {s : Set ℝ} {τ : ℝ} (hα : HasDerivWithinAt α v s τ) (u : Fin N) :
    HasDerivWithinAt (fun r ↦ α r u) (v u) s τ :=
  ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) u).hasFDerivAt
    |>.comp_hasDerivWithinAt τ hα)

/-- Neighborhood of `s` in `𝓝[Set.Ioi s] s` contained in `[tmin, tmax]` when `tmin ≤ s < tmax`. -/
public theorem mem_nhdsWithin_Ioi_of_Icc {tmin tmax s : ℝ} (hs1 : tmin ≤ s) (hs2 : s < tmax) :
    Set.Icc tmin tmax ∈ 𝓝[Set.Ioi s] s :=
  mem_nhdsWithin.mpr ⟨Set.Iio tmax, isOpen_Iio, hs2,
    fun _ ⟨hr1, hr2⟩ ↦ ⟨hs1.trans (le_of_lt hr2), le_of_lt hr1⟩⟩

/-- Right-hand sequential difference-quotient convergence from `HasDerivWithinAt` on `Set.Ioi s`. -/
public theorem tendsto_slope_of_hasDerivWithinAt_Ioi {f : ℝ → ℝ} {f' s : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ioi s) s)
    {z : ℕ → ℝ} (hz_gt : ∀ k, s < z k) (hz_tendsto : Tendsto z atTop (𝓝 s)) :
    Tendsto (fun k ↦ (z k - s)⁻¹ * (f (z k) - f s)) atTop (𝓝 f') := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hf
  have hcomp : Tendsto (fun k ↦ slope f s (z k)) atTop (𝓝 f') :=
    hs.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto
      (Eventually.of_forall fun k ↦ ⟨hz_gt k, (hz_gt k).ne'⟩))
  simpa [slope_def_field, inv_mul_eq_div] using hcomp

private lemma sum_adjointVF_eq_zero {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hw_symm : ∀ t ≥ 0, ∀ u v, w t u v = w t v u)
    (K : Finset (Fin N)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (τ : ℝ) (q : Fin N → ℝ) :
    ∑ u ∈ K, adjointVF φ x w K a b τ q u = 0 := by
  have heq : ∑ u ∈ K, adjointVF φ x w K a b τ q u =
      ∑ u ∈ K, ∑ v ∈ K, adjointRate φ x w a b τ u v *
        (q v / degree (w (adjointTime a b τ)) v - q u / degree (w (adjointTime a b τ)) u) :=
    Finset.sum_congr rfl fun u hu ↦ by simp [adjointVF, hu]
  rw [heq]
  set M : Fin N → Fin N → ℝ := fun u v ↦ adjointRate φ x w a b τ u v *
    (q v / degree (w (adjointTime a b τ)) v - q u / degree (w (adjointTime a b τ)) u)
  have hskew : ∀ u v : Fin N, M u v + M v u = 0 := fun u v ↦ by
    dsimp [M]
    rw [adjointRate_symm hstd htraj hw_symm ha hab τ u v]
    ring
  have h2 : (∑ u ∈ K, ∑ v ∈ K, M u v) + (∑ u ∈ K, ∑ v ∈ K, M u v) = 0 := by
    conv_rhs => rw [← Finset.sum_eq_zero (s := K) fun u _ ↦ Finset.sum_eq_zero (s := K)
      fun v _ ↦ hskew u v]
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib]
  linarith

private lemma adjoint_step_invariants {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hw_symm : ∀ t ≥ 0, ∀ u v, w t u v = w t v u)
    (K : Finset (Fin N)) (hK : K.Nonempty) {a b tmin tmax : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (_htmm : tmin ≤ tmax)
    {α : ℝ → Fin N → ℝ}
    (hderiv : ∀ τ ∈ Set.Icc tmin tmax,
      HasDerivWithinAt α (adjointVF φ x w K a b τ (α τ)) (Set.Icc tmin tmax) τ)
    (hK_nn0 : ∀ u ∈ K, 0 ≤ α tmin u)
    (hK_sum0 : ∑ u ∈ K, α tmin u = 1)
    (hKc0 : ∀ u ∉ K, α tmin u = 0) :
    (∀ τ ∈ Set.Icc tmin tmax, ∀ u ∈ K, 0 ≤ α τ u) ∧
      (∀ τ ∈ Set.Icc tmin tmax, ∑ u ∈ K, α τ u = 1) ∧
      (∀ τ ∈ Set.Icc tmin tmax, ∀ u ∉ K, α τ u = 0) := by
  have hcoord : ∀ τ ∈ Set.Icc tmin tmax, ∀ u : Fin N,
      HasDerivWithinAt (fun s ↦ α s u) (adjointVF φ x w K a b τ (α τ) u)
        (Set.Icc tmin tmax) τ :=
    fun τ hτ u ↦ hasDerivWithinAt_coord (hderiv τ hτ) u
  have hKc : ∀ τ ∈ Set.Icc tmin tmax, ∀ u ∉ K, α τ u = 0 := by
    intro τ hτ u hu
    have hcont_u : ContinuousOn (fun s ↦ α s u) (Set.Icc tmin τ) :=
      fun s hs ↦ ((hcoord s ⟨hs.1, hs.2.trans hτ.2⟩ u).continuousWithinAt).mono
        (Set.Icc_subset_Icc_right hτ.2)
    have hd_right : ∀ s ∈ Set.Ioo tmin τ,
        HasDerivWithinAt (fun r ↦ α r u) 0 (Set.Ioi s) s := by
      intro s hs
      have hs_mem : s ∈ Set.Icc tmin tmax := ⟨hs.1.le, hs.2.le.trans hτ.2⟩
      have hd0 := hcoord s hs_mem u
      simp only [adjointVF, hu, ↓reduceIte] at hd0
      exact hd0.mono_of_mem_nhdsWithin (mem_nhdsWithin_Ioi_of_Icc hs.1.le (hs.2.trans_le hτ.2))
    have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ.1 hcont_u hd_right
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint
    linarith [hKc0 u hu]
  have hK_sum : ∀ τ ∈ Set.Icc tmin tmax, ∑ u ∈ K, α τ u = 1 := by
    intro τ hτ
    have hcont_sum : ContinuousOn (fun s ↦ ∑ u ∈ K, α s u) (Set.Icc tmin τ) :=
      continuousOn_sum K _ _ fun u _ s hs ↦
        ((hcoord s ⟨hs.1, hs.2.trans hτ.2⟩ u).continuousWithinAt).mono
          (Set.Icc_subset_Icc_right hτ.2)
    have hd_right : ∀ s ∈ Set.Ioo tmin τ,
        HasDerivWithinAt (fun r ↦ ∑ u ∈ K, α r u) 0 (Set.Ioi s) s := by
      intro s hs
      have hs_mem : s ∈ Set.Icc tmin tmax := ⟨hs.1.le, hs.2.le.trans hτ.2⟩
      have hsum := hasDerivWithinAt_sum K (fun u r ↦ α r u)
        (fun u r ↦ adjointVF φ x w K a b r (α r) u) (Set.Icc tmin tmax) s
        fun u _ ↦ hcoord s hs_mem u
      rw [sum_adjointVF_eq_zero hstd htraj hw_symm K ha hab s (α s)] at hsum
      exact hsum.mono_of_mem_nhdsWithin (mem_nhdsWithin_Ioi_of_Icc hs.1.le (hs.2.trans_le hτ.2))
    have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ.1 hcont_sum hd_right
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint
    linarith [hK_sum0]
  have hK_nn : ∀ τ ∈ Set.Icc tmin tmax, ∀ u ∈ K, 0 ≤ α τ u := by
    let m : ℝ → ℝ := fun τ ↦ K.inf' hK (fun u ↦ α τ u)
    let h : ℝ → ℝ := fun τ ↦ max 0 (-m τ)
    have hcont_m : ContinuousOn m (Set.Icc tmin tmax) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Set.Icc tmin tmax).domRestrict m =
          fun τ : Set.Icc tmin tmax ↦ K.inf' hK (fun u ↦ α τ.1 u) := rfl
      rw [heq]
      refine Continuous.finset_inf'_apply hK fun u _ ↦ ?_
      exact continuousOn_iff_continuous_domRestrict.mp fun s hs ↦
        (hcoord s hs u).continuousWithinAt
    have hcont_h : ContinuousOn h (Set.Icc tmin tmax) := by
      change ContinuousOn (fun τ ↦ (0 : ℝ) ⊔ (-m τ)) (Set.Icc tmin tmax)
      exact continuousOn_const.sup hcont_m.neg
    have hm0 : 0 ≤ m tmin := Finset.le_inf' hK _ hK_nn0
    have hh0 : h tmin = 0 := max_eq_left (neg_nonpos.mpr hm0)
    have hliminf : ∀ s ∈ Set.Ico tmin tmax, ∀ r : ℝ, 0 < r →
        ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (h z - h s) < (N : ℝ) * h s + r := by
      intro s hs r hr
      have hs_mem : s ∈ Set.Icc tmin tmax := ⟨hs.1, hs.2.le⟩
      obtain ⟨z, _, hz_gt, hz_tendsto⟩ := exists_seq_strictAnti_tendsto s
      have hz_nhds : Tendsto z atTop (𝓝[>] s) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto
          (Eventually.of_forall hz_gt)
      have hz_mem : ∀ᶠ k in atTop, z k ∈ Set.Icc tmin tmax := by
        have hlt : ∀ᶠ k in atTop, z k < tmax := hz_tendsto.eventually (Iio_mem_nhds hs.2)
        filter_upwards [hlt] with k hk
        exact ⟨hs.1.trans (le_of_lt (hz_gt k)), le_of_lt hk⟩
      by_cases hfreq_nn : ∃ᶠ k in atTop, 0 ≤ m (z k)
      · have hs_nonneg : 0 ≤ m s := by
          have hm_tendsto : Tendsto (fun k ↦ m (z k)) atTop (𝓝 (m s)) :=
            (hcont_m.continuousWithinAt hs_mem).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto hz_mem)
          by_contra hlt
          have hev := hm_tendsto.eventually (Iio_mem_nhds (lt_of_not_ge hlt))
          exact (Filter.not_frequently.mpr (hev.mono fun _ hk ↦ not_le.mpr hk)) hfreq_nn
        have hhs0 : h s = 0 := max_eq_left (neg_nonpos.mpr hs_nonneg)
        have hfreq_lt : ∃ᶠ k in atTop, (z k - s)⁻¹ * (h (z k) - h s) < (N : ℝ) * h s + r := by
          refine hfreq_nn.mono fun k hk ↦ ?_
          have hzk0 : h (z k) = 0 := max_eq_left (neg_nonpos.mpr hk)
          simpa [hzk0, hhs0] using hr
        exact hz_nhds.frequently hfreq_lt
      · have hev_neg : ∀ᶠ k in atTop, m (z k) < 0 := by
          filter_upwards [not_frequently.mp hfreq_nn] with k hk
          exact lt_of_not_ge hk
        have hs_nonpos : m s ≤ 0 := by
          have hm_tendsto : Tendsto (fun k ↦ m (z k)) atTop (𝓝 (m s)) :=
            (hcont_m.continuousWithinAt hs_mem).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto hz_mem)
          by_contra hgt
          have hev := hm_tendsto.eventually (Ioi_mem_nhds (lt_of_not_ge hgt))
          obtain ⟨k, h1, h2⟩ := (hev_neg.and hev).exists
          linarith
        have hhs : h s = -m s := max_eq_right (neg_nonneg.mpr hs_nonpos)
        have h_all : ∀ k : ℕ, ∃ u ∈ K, m (z k) = α (z k) u := fun k ↦ by
          obtain ⟨u, huK, hu_eq⟩ := Finset.exists_mem_eq_inf' hK (fun u ↦ α (z k) u)
          exact ⟨u, huK, hu_eq⟩
        choose idx hidxK hidx using h_all
        obtain ⟨u₀, hu₀⟩ := Finite.exists_infinite_fiber idx
        have hfreq_idx : ∃ᶠ k in atTop, idx k = u₀ :=
          Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hu₀)
        have hu₀K : u₀ ∈ K := by
          obtain ⟨k, hk⟩ := hfreq_idx.exists
          rw [← hk]; exact hidxK k
        have hm_tendsto : Tendsto (fun k ↦ m (z k)) atTop (𝓝 (m s)) :=
          (hcont_m.continuousWithinAt hs_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto hz_mem)
        have hu₀_tendsto : Tendsto (fun k ↦ α (z k) u₀) atTop (𝓝 (α s u₀)) :=
          ((hcoord s hs_mem u₀).continuousWithinAt).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto hz_mem)
        have hu₀_min : α s u₀ = m s :=
          tendsto_nhds_unique_of_frequently_eq hu₀_tendsto hm_tendsto
            (hfreq_idx.mono fun k hk ↦ by rw [hidx k, hk])
        have hd_ge : (N : ℝ) * m s ≤ adjointVF φ x w K a b s (α s) u₀ := by
          simp only [adjointVF, hu₀K, ↓reduceIte]
          have hs0 : 0 ≤ adjointTime a b s := ha.trans (adjointTime_mem_Icc hab s).1
          have hdu₀ : 1 ≤ degree (w (adjointTime a b s)) u₀ :=
            degree_ge_one (htraj.weight_mem_box _ hs0) (htraj.diag_eq_one _ hs0) u₀
          have hterm : ∀ v ∈ K, adjointRate φ x w a b s u₀ v * m s ≤
              adjointRate φ x w a b s u₀ v *
                (α s v / degree (w (adjointTime a b s)) v -
                 α s u₀ / degree (w (adjointTime a b s)) u₀) := by
            intro v hv
            have hr_nn := (adjointRate_mem_Icc hstd htraj ha hab s u₀ v).1
            refine mul_le_mul_of_nonneg_left ?_ hr_nn
            have hdv : 1 ≤ degree (w (adjointTime a b s)) v :=
              degree_ge_one (htraj.weight_mem_box _ hs0) (htraj.diag_eq_one _ hs0) v
            have hmv : m s ≤ α s v := Finset.inf'_le _ hv
            have hfrac_v : m s ≤ α s v / degree (w (adjointTime a b s)) v := by
              calc m s ≤ m s / degree (w (adjointTime a b s)) v := by
                    rw [le_div_iff₀ (by linarith)]
                    nlinarith [hs_nonpos, hdv]
                _ ≤ α s v / degree (w (adjointTime a b s)) v :=
                    div_le_div_of_nonneg_right hmv (by linarith)
            have hfrac_u : 0 ≤ -(α s u₀ / degree (w (adjointTime a b s)) u₀) := by
              rw [hu₀_min]
              exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hs_nonpos (by linarith))
            linarith
          have hsum_bd : (N : ℝ) * m s ≤ (∑ v ∈ K, adjointRate φ x w a b s u₀ v) * m s := by
            have hle1 : ∑ v ∈ K, adjointRate φ x w a b s u₀ v ≤ (N : ℝ) := by
              calc ∑ v ∈ K, adjointRate φ x w a b s u₀ v ≤ ∑ _v ∈ K, (1 : ℝ) :=
                    Finset.sum_le_sum fun v _ ↦
                      (adjointRate_mem_Icc hstd htraj ha hab s u₀ v).2
                _ = (K.card : ℝ) := by simp
                _ ≤ (Fintype.card (Fin N) : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ K)
                _ = (N : ℝ) := by simp
            exact mul_le_mul_of_nonpos_right hle1 hs_nonpos
          calc (N : ℝ) * m s ≤ (∑ v ∈ K, adjointRate φ x w a b s u₀ v) * m s := hsum_bd
            _ = ∑ v ∈ K, adjointRate φ x w a b s u₀ v * m s := Finset.sum_mul _ _ _
            _ ≤ ∑ v ∈ K, adjointRate φ x w a b s u₀ v *
                  (α s v / degree (w (adjointTime a b s)) v -
                   α s u₀ / degree (w (adjointTime a b s)) u₀) :=
                Finset.sum_le_sum hterm
        have hderiv_right : HasDerivWithinAt (fun r ↦ -α r u₀)
            (-(adjointVF φ x w K a b s (α s) u₀)) (Set.Ioi s) s :=
          ((hcoord s hs_mem u₀).mono_of_mem_nhdsWithin
            (mem_nhdsWithin_Ioi_of_Icc hs.1 hs.2)).neg
        have hslopes : Tendsto (fun k ↦ (z k - s)⁻¹ * (-α (z k) u₀ - -α s u₀)) atTop
            (𝓝 (-(adjointVF φ x w K a b s (α s) u₀))) :=
          tendsto_slope_of_hasDerivWithinAt_Ioi hderiv_right hz_gt hz_tendsto
        have hev_lt : ∀ᶠ k in atTop,
            (z k - s)⁻¹ * (-α (z k) u₀ - -α s u₀) < (N : ℝ) * h s + r :=
          hslopes.eventually (Iio_mem_nhds (by rw [hhs]; linarith))
        have hfreq_u : ∃ᶠ k in atTop, (z k - s)⁻¹ * (h (z k) - h s) < (N : ℝ) * h s + r := by
          refine ((hfreq_idx.and_eventually hev_neg).and_eventually hev_lt).mono ?_
          rintro k ⟨⟨hk, hneg⟩, hlt⟩
          have hzk : h (z k) = -α (z k) u₀ := by
            dsimp [h]
            rw [max_eq_right (neg_nonneg.mpr hneg.le), hidx k, hk]
          rw [hzk]
          nth_rw 1 [hhs]
          rw [← hu₀_min]
          exact hlt
        exact hz_nhds.frequently hfreq_u
    intro τ hτ u hu
    have hgron := le_gronwallBound_of_liminf_deriv_right_le
      (f' := fun s ↦ (N : ℝ) * h s) (δ := h tmin) (K := (N : ℝ)) (ε := 0)
      (hcont_h.mono (Set.Icc_subset_Icc_right hτ.2))
      (fun s hs r hr ↦ by
        have hr' : 0 < r - (N : ℝ) * h s := sub_pos.mpr hr
        simpa using hliminf s ⟨hs.1, hs.2.trans_le hτ.2⟩ (r - (N : ℝ) * h s) hr')
      le_rfl (fun s _ ↦ by simp only [add_zero, le_rfl]) τ ⟨hτ.1, le_rfl⟩
    have hzero : gronwallBound (h tmin) (N : ℝ) 0 (τ - tmin) = 0 := by
      simp [hh0, gronwallBound]
    rw [hzero] at hgron
    have hm_nn : 0 ≤ m τ := by
      have h1 : -m τ ≤ h τ := le_max_right 0 (-m τ)
      linarith
    exact hm_nn.trans (Finset.inf'_le _ hu)
  exact ⟨hK_nn, hK_sum, hKc⟩

private lemma norm_le_one_of_nonneg_sum_one {N : ℕ} (K : Finset (Fin N)) (q : Fin N → ℝ)
    (hK_nn : ∀ u ∈ K, 0 ≤ q u) (hK_sum : ∑ u ∈ K, q u = 1) (hKc : ∀ u ∉ K, q u = 0) :
    ‖q‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro u
  rw [Real.norm_eq_abs]
  by_cases hu : u ∈ K
  · rw [abs_of_nonneg (hK_nn u hu)]
    calc q u ≤ ∑ v ∈ K, q v := Finset.single_le_sum hK_nn hu
      _ = 1 := hK_sum
  · rw [hKc u hu, abs_zero]
    exact zero_le_one

private lemma adjoint_step {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hw_symm : ∀ t ≥ 0, ∀ u v, w t u v = w t v u)
    (K : Finset (Fin N)) (hK : K.Nonempty) {a b tmin tmax : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (htmm : tmin ≤ tmax)
    (hlen : tmax - tmin ≤ 1 / (4 * (N : ℝ) + 1))
    (q₀ : Fin N → ℝ)
    (hK_nn0 : ∀ u ∈ K, 0 ≤ q₀ u)
    (hK_sum0 : ∑ u ∈ K, q₀ u = 1)
    (hKc0 : ∀ u ∉ K, q₀ u = 0) :
    ∃ α : ℝ → Fin N → ℝ, α tmin = q₀ ∧
      (∀ τ ∈ Set.Icc tmin tmax,
        HasDerivWithinAt α (adjointVF φ x w K a b τ (α τ)) (Set.Icc tmin tmax) τ) ∧
      (∀ τ ∈ Set.Icc tmin tmax, ∀ u ∈ K, 0 ≤ α τ u) ∧
      (∀ τ ∈ Set.Icc tmin tmax, ∑ u ∈ K, α τ u = 1) ∧
      (∀ τ ∈ Set.Icc tmin tmax, ∀ u ∉ K, α τ u = 0) := by
  have hq₀_norm : ‖q₀‖ ≤ 1 := norm_le_one_of_nonneg_sum_one K q₀ hK_nn0 hK_sum0 hKc0
  let L_vec : ℝ≥0 := 4 * (N : ℝ≥0)
  let K_lip : ℝ≥0 := 2 * (N : ℝ≥0)
  have hpl : IsPicardLindelof (fun τ q ↦ adjointVF φ x w K a b τ q)
      ⟨tmin, Set.left_mem_Icc.mpr htmm⟩ q₀ 1 0 L_vec K_lip := {
    lipschitzOnWith := fun τ _ ↦
      (lipschitzWith_adjointVF hstd htraj K ha hab τ).lipschitzOnWith
    continuousOn := fun q _ ↦
      (continuous_adjointVF_const hstd htraj K ha hab q).continuousOn
    norm_le := fun τ _ q hq ↦ by
      have hq2 : ‖q‖ ≤ 2 := by
        have hsub : ‖q - q₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
        calc ‖q‖ = ‖(q - q₀) + q₀‖ := by simp
          _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add hsub hq₀_norm
          _ = 2 := by norm_num
      exact norm_adjointVF_le hstd htraj K ha hab τ hq2
    mul_max_le := by
      have hreal : (L_vec : ℝ) * max (tmax - tmin) (tmin - tmin) ≤ 1 := by
        have hmax : max (tmax - tmin) (tmin - tmin) = tmax - tmin :=
          max_eq_left (by linarith)
        rw [hmax]
        dsimp [L_vec]
        push_cast
        have hpos : (0 : ℝ) < 4 * (N : ℝ) + 1 := by positivity
        calc 4 * (N : ℝ) * (tmax - tmin) ≤ 4 * (N : ℝ) * (1 / (4 * (N : ℝ) + 1)) := by gcongr
          _ ≤ 1 := by rw [mul_one_div, div_le_one hpos]; linarith
      simpa using hreal }
  obtain ⟨α, hα0, hderiv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hinv := adjoint_step_invariants hstd htraj hw_symm K hK ha hab htmm hderiv
    (by simpa [hα0] using hK_nn0) (by simpa [hα0] using hK_sum0) (by simpa [hα0] using hKc0)
  exact ⟨α, hα0, hderiv, hinv.1, hinv.2.1, hinv.2.2⟩

private lemma hasDerivWithinAt_Icc_glue {N : ℕ} {q₁ α : ℝ → Fin N → ℝ}
    {v : ℝ → (Fin N → ℝ) → (Fin N → ℝ)} {A B C : ℝ}
    (hAB : A ≤ B) (hBC : B ≤ C) (hjoin : α B = q₁ B)
    (hq₁ : ∀ τ ∈ Set.Icc A B, HasDerivWithinAt q₁ (v τ (q₁ τ)) (Set.Icc A B) τ)
    (hα : ∀ τ ∈ Set.Icc B C, HasDerivWithinAt α (v τ (α τ)) (Set.Icc B C) τ) :
    let q := fun τ ↦ if τ ≤ B then q₁ τ else α τ
    ∀ τ ∈ Set.Icc A C, HasDerivWithinAt q (v τ (q τ)) (Set.Icc A C) τ := by
  intro q τ hτ
  rcases lt_trichotomy τ B with hlt | rfl | hgt
  · have hq_eq : q τ = q₁ τ := ite_eq_left_iff.mpr fun hns ↦ absurd hlt.le hns
    have hτAB : τ ∈ Set.Icc A B := ⟨hτ.1, hlt.le⟩
    have h1 := hq₁ τ hτAB
    rw [hq_eq]
    have hnhds : Set.Iio B ∈ 𝓝 τ := Iio_mem_nhds hlt
    have hev : q =ᶠ[𝓝[Set.Icc A C] τ] q₁ := by
      filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
      exact ite_eq_left_iff.mpr fun hns ↦ absurd (le_of_lt hs) hns
    have hsub : Set.Icc A B ∈ 𝓝[Set.Icc A C] τ := by
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with s hs1 hs2
      exact ⟨hs2.1, le_of_lt hs1⟩
    exact (h1.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq hev hq_eq
  · have hq_eq : q τ = q₁ τ := ite_eq_left_iff.mpr fun hns ↦ absurd le_rfl hns
    rw [hq_eq]
    have hleft : HasDerivWithinAt q (v τ (q₁ τ)) (Set.Icc A τ) τ := by
      refine (hq₁ τ ⟨hτ.1, le_rfl⟩).congr ?_ hq_eq
      intro s hs
      exact ite_eq_left_iff.mpr fun hns ↦ absurd hs.2 hns
    have hright : HasDerivWithinAt q (v τ (q₁ τ)) (Set.Icc τ C) τ := by
      have hα' := hα τ ⟨le_rfl, hτ.2⟩
      rw [hjoin] at hα'
      refine hα'.congr (fun s hs ↦ ?_) (by rw [hq_eq, hjoin])
      rcases eq_or_lt_of_le hs.1 with rfl | hsgt
      · exact (ite_eq_left_iff.mpr fun hns ↦ absurd le_rfl hns).trans hjoin.symm
      · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hsgt)
    have hunion : Set.Icc A τ ∪ Set.Icc τ C = Set.Icc A C := Set.Icc_union_Icc_eq_Icc hAB hBC
    simpa [hunion] using hleft.union hright
  · have hq_eq : q τ = α τ := ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)
    have hτBC : τ ∈ Set.Icc B C := ⟨hgt.le, hτ.2⟩
    have h1 := hα τ hτBC
    rw [hq_eq]
    have hnhds : Set.Ioi B ∈ 𝓝 τ := Ioi_mem_nhds hgt
    have hev : q =ᶠ[𝓝[Set.Icc A C] τ] α := by
      filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs)
    have hsub : Set.Icc B C ∈ 𝓝[Set.Icc A C] τ := by
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with s hs1 hs2
      exact ⟨le_of_lt hs1, hs2.2⟩
    exact (h1.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq hev hq_eq

/-- Global existence of the backward-in-time adjoint Markov solution on $[0, b - a]$ starting from
the uniform distribution on $K$. -/
public theorem adjoint_global_exists {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hw_symm : ∀ t ≥ 0, ∀ u v, w t u v = w t v u)
    (K : Finset (Fin N)) (hK : K.Nonempty) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ q : ℝ → Fin N → ℝ,
      (∀ u, q 0 u = if u ∈ K then (1 : ℝ) / K.card else 0) ∧
      (∀ τ ∈ Set.Icc 0 (b - a),
        HasDerivWithinAt q (adjointVF φ x w K a b τ (q τ)) (Set.Icc 0 (b - a)) τ) ∧
      (∀ τ ∈ Set.Icc 0 (b - a), ∀ u ∈ K, 0 ≤ q τ u) ∧
      (∀ τ ∈ Set.Icc 0 (b - a), ∑ u ∈ K, q τ u = 1) ∧
      (∀ τ ∈ Set.Icc 0 (b - a), ∀ u ∉ K, q τ u = 0) := by
  let hStep : ℝ := 1 / (4 * (N : ℝ) + 1)
  let q₀ : Fin N → ℝ := fun u ↦ if u ∈ K then (1 : ℝ) / K.card else 0
  have hK_nn0 : ∀ u ∈ K, 0 ≤ q₀ u := fun u hu ↦ by simp [q₀, hu]
  have hK_sum0 : ∑ u ∈ K, q₀ u = 1 := by
    have hcard_pos : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hK)
    calc ∑ u ∈ K, q₀ u = ∑ _u ∈ K, ((1 : ℝ) / K.card) :=
          Finset.sum_congr rfl fun u hu ↦ by simp [q₀, hu]
      _ = (K.card : ℝ) * ((1 : ℝ) / K.card) := by simp
      _ = 1 := by field_simp [hcard_pos]
  have hKc0 : ∀ u ∉ K, q₀ u = 0 := fun u hu ↦ by simp [q₀, hu]
  have hInd : ∀ n : ℕ, ∀ T : ℝ, 0 ≤ T → T ≤ (n : ℝ) * hStep →
      ∃ q : ℝ → Fin N → ℝ, q 0 = q₀ ∧
        (∀ τ ∈ Set.Icc 0 T,
          HasDerivWithinAt q (adjointVF φ x w K a b τ (q τ)) (Set.Icc 0 T) τ) ∧
        (∀ τ ∈ Set.Icc 0 T, ∀ u ∈ K, 0 ≤ q τ u) ∧
        (∀ τ ∈ Set.Icc 0 T, ∑ u ∈ K, q τ u = 1) ∧
        (∀ τ ∈ Set.Icc 0 T, ∀ u ∉ K, q τ u = 0) := by
    intro n
    induction n with
    | zero =>
      intro T hT0 hTn
      have hT_eq : T = 0 := le_antisymm (by simpa using hTn) hT0
      subst hT_eq
      exact adjoint_step hstd htraj hw_symm K hK ha hab le_rfl
        (by rw [sub_self]; exact div_nonneg zero_le_one (by positivity))
        q₀ hK_nn0 hK_sum0 hKc0
    | succ n ih =>
      intro T hT0 hTn
      by_cases hle : T ≤ (n : ℝ) * hStep
      · exact ih T hT0 hle
      · have hgt : (n : ℝ) * hStep < T := lt_of_not_ge hle
        let T₀ : ℝ := (n : ℝ) * hStep
        have hT₀0 : 0 ≤ T₀ := mul_nonneg (Nat.cast_nonneg n) (by positivity)
        obtain ⟨q₁, hq₁0, hq₁d, hq₁nn, hq₁sum, hq₁c⟩ := ih T₀ hT₀0 le_rfl
        have hT₀_mem : T₀ ∈ Set.Icc 0 T₀ := ⟨hT₀0, le_rfl⟩
        have hlen : T - T₀ ≤ hStep := by
          dsimp [T₀]
          have hn1 : ((n + 1 : ℕ) : ℝ) * hStep = (n : ℝ) * hStep + hStep := by
            push_cast; ring
          linarith
        obtain ⟨α, hα0, hαd, hαnn, hαsum, hαc⟩ :=
          adjoint_step hstd htraj hw_symm K hK ha hab hgt.le hlen (q₁ T₀)
            (hq₁nn T₀ hT₀_mem) (hq₁sum T₀ hT₀_mem) (hq₁c T₀ hT₀_mem)
        let q : ℝ → Fin N → ℝ := fun τ ↦ if τ ≤ T₀ then q₁ τ else α τ
        refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [q]
          rw [ite_eq_left_iff.mpr fun hns ↦ absurd hT₀0 hns, hq₁0]
        · exact hasDerivWithinAt_Icc_glue hT₀0 hgt.le hα0 hq₁d hαd
        · intro τ hτ u hu
          by_cases hle' : τ ≤ T₀
          · simpa [q, hle'] using hq₁nn τ ⟨hτ.1, hle'⟩ u hu
          · simpa [q, hle'] using hαnn τ ⟨(lt_of_not_ge hle').le, hτ.2⟩ u hu
        · intro τ hτ
          by_cases hle' : τ ≤ T₀
          · simpa [q, hle'] using hq₁sum τ ⟨hτ.1, hle'⟩
          · simpa [q, hle'] using hαsum τ ⟨(lt_of_not_ge hle').le, hτ.2⟩
        · intro τ hτ u hu
          by_cases hle' : τ ≤ T₀
          · simpa [q, hle'] using hq₁c τ ⟨hτ.1, hle'⟩ u hu
          · simpa [q, hle'] using hαc τ ⟨(lt_of_not_ge hle').le, hτ.2⟩ u hu
  have hStep_pos : 0 < hStep := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / hStep)
  have hT_le : b - a ≤ (n : ℝ) * hStep := (div_le_iff₀ hStep_pos).mp hn
  obtain ⟨q, hq0, hqd, hqnn, hqsum, hqc⟩ := hInd n (b - a) (sub_nonneg.mpr hab) hT_le
  exact ⟨q, fun u ↦ by rw [hq0], hqd, hqnn, hqsum, hqc⟩

end

end Papers.arxiv_2602_03738
