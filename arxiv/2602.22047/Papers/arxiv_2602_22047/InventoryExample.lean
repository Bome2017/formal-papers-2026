module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2602_22047.ModelAndBellman

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stationary Inventory Control Example

Formalization of the Section 2 stationary inventory example from Johannes Milz, Alexander
Shapiro, and Enlu Zhou, *Stochastic Optimal Control
with Side Information and Bayesian Learning* (`arXiv:2602.22047v2`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_22047.invShortageHoldingCost`: piecewise-linear shortage and holding cost
  $\psi(x, d) = b[d - x]_+ + h[x - d]_+$.
* `Papers.arxiv_2602_22047.invBellmanActionCost`: one-step inventory Bellman objective in the
  order quantity $u \ge 0$.
* `Papers.arxiv_2602_22047.invTransformedObj`: transformed objective in the post-order stock
  level $y = x + u$.
* `Papers.arxiv_2602_22047.invBellman_eq_change_of_vars`: change-of-variables reformulation
  `\eqref{inv-3}`.
* `Papers.arxiv_2602_22047.convexOn_invTransformedObj`: convexity of `invTransformedObj` in $y$
  when $V(\cdot, \eta')$ is convex.
* `Papers.arxiv_2602_22047.isMinOn_Ici_max_of_convexOn`,
  `Papers.arxiv_2602_22047.invBellmanActionCost_baseStock_eq_iInf`: base-stock optimality
  $\bar{y}_\eta = \max\{y_\eta^*, x\}$ and $\pi^*(x, \eta) = [y_\eta^* - x]_+$ (`\eqref{inv-5}`).
* `Papers.arxiv_2602_22047.continuous_invTransformedObj`,
  `Papers.arxiv_2602_22047.exists_isMinOn_invTransformedObj`: continuity, coercivity, and
  existence of an unconstrained minimizer $y_\eta^*$.
* `Papers.arxiv_2602_22047.invTransformedObj_nonneg`,
  `Papers.arxiv_2602_22047.convexOn_invBellmanActionCost_iInf`: preservation of convexity and the
  lower bound $V(x, \eta) \ge -c x$ under the inventory Bellman operator.
* `Papers.arxiv_2602_22047.exists_invExample_nonvacuous_witness`: joint non-vacuity witness on
  a concrete stationary 2-regime inventory instance.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2602_22047

/-! ### 1. Inventory Cost and Bellman Objectives -/

section InventoryDefs

/-- Shortage and holding cost $\psi(x, d) = b[d - x]_+ + h[x - d]_+$ in the stationary
inventory model. -/
@[expose] def invShortageHoldingCost (b h x d : ℝ) : ℝ :=
  b * max (d - x) 0 + h * max (x - d) 0

/-- Definitional unfolding of `invShortageHoldingCost`. -/
lemma invShortageHoldingCost_def (b h x d : ℝ) :
    invShortageHoldingCost b h x d = b * max (d - x) 0 + h * max (x - d) 0 := rfl

/-- One-step Bellman action objective inside the infimum for the stationary inventory model
given current stock $x$, context $\eta$, and order quantity $u \ge 0$. -/
@[expose] def invBellmanActionCost {H : Type*} [Fintype H] (varpi : Matrix H H ℝ)
    (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (x : ℝ) (η : H) (u : ℝ) : ℝ :=
  ∫ d in Set.Ici (0 : ℝ),
    (c * u + invShortageHoldingCost b h (x + u) d +
      γ * ∑ η' : H, varpi η η' * V (x + u - d) η') * q η d

/-- Definitional unfolding of `invBellmanActionCost`. -/
lemma invBellmanActionCost_def {H : Type*} [Fintype H] (varpi : Matrix H H ℝ)
    (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (x : ℝ) (η : H) (u : ℝ) :
    invBellmanActionCost varpi q γ c b h V x η u =
      ∫ d in Set.Ici (0 : ℝ),
        (c * u + invShortageHoldingCost b h (x + u) d +
          γ * ∑ η' : H, varpi η η' * V (x + u - d) η') * q η d := rfl

/-- Transformed inventory Bellman objective under the change of variables $y = x + u$
(`\eqref{inv-3}`, `\eqref{inv-5}`). -/
@[expose] def invTransformedObj {H : Type*} [Fintype H] (varpi : Matrix H H ℝ)
    (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (η : H) (y : ℝ) : ℝ :=
  ∫ d in Set.Ici (0 : ℝ),
    (c * y + invShortageHoldingCost b h y d +
      γ * ∑ η' : H, varpi η η' * V (y - d) η') * q η d

/-- Definitional unfolding of `invTransformedObj`. -/
lemma invTransformedObj_def {H : Type*} [Fintype H] (varpi : Matrix H H ℝ)
    (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (η : H) (y : ℝ) :
    invTransformedObj varpi q γ c b h V η y =
      ∫ d in Set.Ici (0 : ℝ),
        (c * y + invShortageHoldingCost b h y d +
          γ * ∑ η' : H, varpi η η' * V (y - d) η') * q η d := rfl

end InventoryDefs

/-! ### 2. Change of Variables (`\eqref{inv-3}`) -/

section ChangeOfVariables

/-- Pointwise change-of-variables identity connecting `invBellmanActionCost` and
`invTransformedObj`. -/
lemma invBellmanActionCost_eq_add_invTransformedObj {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ)
    (x : ℝ) (η : H) (u : ℝ) (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hψ_int : IntegrableOn (fun d ↦ invShortageHoldingCost b h (x + u) d * q η d)
      (Set.Ici (0 : ℝ)))
    (hV_int : IntegrableOn (fun d ↦ (∑ η' : H, varpi η η' * V (x + u - d) η') * q η d)
      (Set.Ici (0 : ℝ))) :
    invBellmanActionCost varpi q γ c b h V x η u =
      -c * x + invTransformedObj varpi q γ c b h V η (x + u) := by
  have hq_ion : IntegrableOn (q η) (Set.Ici (0 : ℝ)) := integrable_of_integral_eq_one hq_int
  have h1 : IntegrableOn (fun d ↦ (-c * x) * q η d) (Set.Ici (0 : ℝ)) :=
    hq_ion.const_mul (-c * x)
  have h2 : IntegrableOn (fun d ↦ (c * (x + u) + invShortageHoldingCost b h (x + u) d +
      γ * ∑ η' : H, varpi η η' * V (x + u - d) η') * q η d) (Set.Ici (0 : ℝ)) := by
    refine ((hq_ion.const_mul (c * (x + u))).add (hψ_int.add (hV_int.const_mul γ))).congr
      (ae_of_all _ fun d ↦ ?_)
    simp only [Pi.add_apply]; ring
  have hsplit : (fun d ↦ (c * u + invShortageHoldingCost b h (x + u) d +
        γ * ∑ η' : H, varpi η η' * V (x + u - d) η') * q η d) =
      fun d ↦ (-c * x) * q η d + (c * (x + u) + invShortageHoldingCost b h (x + u) d +
        γ * ∑ η' : H, varpi η η' * V (x + u - d) η') * q η d := by ext d; ring
  rw [invBellmanActionCost_def, invTransformedObj_def, hsplit, integral_add h1 h2,
    integral_const_mul, hq_int, mul_one]

private lemma real_iInf_const_add {ι : Type*} [Nonempty ι] (a : ℝ) {f : ι → ℝ}
    (hf : BddBelow (Set.range f)) : (⨅ i, (a + f i)) = a + ⨅ i, f i := by
  have hbf : BddBelow (Set.range fun i ↦ a + f i) := by
    obtain ⟨m, hm⟩ := hf; exact ⟨a + m, by rintro _ ⟨i, rfl⟩; linarith [hm ⟨i, rfl⟩]⟩
  refine le_antisymm ?_ (le_ciInf fun i ↦ by linarith [ciInf_le hf i])
  rw [← sub_le_iff_le_add']
  exact le_ciInf fun i ↦ sub_le_iff_le_add'.mpr (ciInf_le hbf i)

/-- Change-of-variables reformulation of the inventory Bellman equation (`\eqref{inv-3}`). -/
theorem invBellman_eq_change_of_vars {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ)
    (x : ℝ) (η : H) (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hψ_int : ∀ y : ℝ, IntegrableOn (fun d ↦ invShortageHoldingCost b h y d * q η d)
      (Set.Ici (0 : ℝ)))
    (hV_int : ∀ y : ℝ, IntegrableOn (fun d ↦ (∑ η' : H, varpi η η' * V (y - d) η') * q η d)
      (Set.Ici (0 : ℝ)))
    (hbdd : BddBelow (Set.range fun y : Set.Ici x ↦ invTransformedObj varpi q γ c b h V η y.1)) :
    ⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1 =
      -c * x + ⨅ y : Set.Ici x, invTransformedObj varpi q γ c b h V η y.1 := by
  let e : Set.Ici (0 : ℝ) ≃o Set.Ici x :=
    { toFun := fun u ↦ ⟨x + u.1, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp u.2])⟩
      invFun := fun y ↦ ⟨y.1 - x, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp y.2])⟩
      left_inv := fun u ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp)
      map_rel_iff' := fun {u₁ u₂} ↦ by simp [Subtype.coe_le_coe] }
  have heq : (fun u : Set.Ici (0 : ℝ) ↦ invBellmanActionCost varpi q γ c b h V x η u.1) =
      fun u : Set.Ici (0 : ℝ) ↦ -c * x + invTransformedObj varpi q γ c b h V η (x + u.1) := by
    ext u; exact invBellmanActionCost_eq_add_invTransformedObj varpi q γ c b h V x η u.1
      hq_int (hψ_int (x + u.1)) (hV_int (x + u.1))
  have hbdd_u : BddBelow
      (Set.range fun u : Set.Ici (0 : ℝ) ↦ invTransformedObj varpi q γ c b h V η (x + u.1)) := by
    obtain ⟨m, hm⟩ := hbdd; exact ⟨m, by rintro _ ⟨u, rfl⟩; exact hm ⟨e u, rfl⟩⟩
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩⟩
  rw [heq, real_iInf_const_add (-c * x) hbdd_u]
  congr 1
  exact Equiv.iInf_congr e.toEquiv fun _ ↦ rfl

end ChangeOfVariables

/-! ### 3. Convexity and Base-Stock Optimality (`\eqref{inv-5}`) -/

section ConvexityAndBaseStock

private lemma convexOn_invShortageHoldingCost {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (d : ℝ) :
    ConvexOn ℝ Set.univ (fun y ↦ invShortageHoldingCost b h y d) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul, invShortageHoldingCost_def]
  have hd : d = (t₁ + t₂) * d := by rw [hsum, one_mul]
  have h1 : max (d - (t₁ * y₁ + t₂ * y₂)) 0 ≤ t₁ * max (d - y₁) 0 + t₂ * max (d - y₂) 0 := by
    rw [show d - (t₁ * y₁ + t₂ * y₂) = t₁ * (d - y₁) + t₂ * (d - y₂) by nth_rw 1 [hd]; ring]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂)) (by positivity)
  have h2 : max (t₁ * y₁ + t₂ * y₂ - d) 0 ≤ t₁ * max (y₁ - d) 0 + t₂ * max (y₂ - d) 0 := by
    rw [show t₁ * y₁ + t₂ * y₂ - d = t₁ * (y₁ - d) + t₂ * (y₂ - d) by nth_rw 1 [hd]; ring]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂)) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h1 hb, mul_le_mul_of_nonneg_left h2 hh]

/-- Convexity of the transformed Bellman objective `invTransformedObj` when $V(\cdot, \eta')$
is convex for every future context $\eta'$. -/
theorem convexOn_invTransformedObj {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (η : H)
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hγ : 0 ≤ γ)
    (hw : IsMarkovTransition varpi) (hq_nonneg : ∀ d, 0 ≤ q η d)
    (hV_conv : ∀ η', ConvexOn ℝ Set.univ (fun x ↦ V x η'))
    (hint : ∀ y : ℝ, IntegrableOn (fun d ↦ (c * y + invShortageHoldingCost b h y d +
      γ * ∑ η' : H, varpi η η' * V (y - d) η') * q η d) (Set.Ici (0 : ℝ))) :
    ConvexOn ℝ Set.univ (invTransformedObj varpi q γ c b h V η) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul, invTransformedObj_def]
  have hmono : ∀ d : ℝ,
      (c * (t₁ * y₁ + t₂ * y₂) + invShortageHoldingCost b h (t₁ * y₁ + t₂ * y₂) d +
        γ * ∑ η' : H, varpi η η' * V (t₁ * y₁ + t₂ * y₂ - d) η') * q η d ≤
      t₁ * ((c * y₁ + invShortageHoldingCost b h y₁ d +
        γ * ∑ η' : H, varpi η η' * V (y₁ - d) η') * q η d) +
      t₂ * ((c * y₂ + invShortageHoldingCost b h y₂ d +
        γ * ∑ η' : H, varpi η η' * V (y₂ - d) η') * q η d) := by
    intro d
    have hψ := (convexOn_invShortageHoldingCost hb hh d).2
      (Set.mem_univ y₁) (Set.mem_univ y₂) ht₁ ht₂ hsum
    simp only [smul_eq_mul] at hψ
    have hVsum : ∑ η' : H, varpi η η' * V (t₁ * y₁ + t₂ * y₂ - d) η' ≤
        t₁ * ∑ η' : H, varpi η η' * V (y₁ - d) η' +
          t₂ * ∑ η' : H, varpi η η' * V (y₂ - d) η' := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun η' _ ↦ ?_
      have hconvη' := (hV_conv η').2 (Set.mem_univ (y₁ - d)) (Set.mem_univ (y₂ - d)) ht₁ ht₂ hsum
      simp only [smul_eq_mul] at hconvη'
      have hd : d = (t₁ + t₂) * d := by rw [hsum, one_mul]
      rw [show t₁ * y₁ + t₂ * y₂ - d = t₁ * (y₁ - d) + t₂ * (y₂ - d) by nth_rw 1 [hd]; ring]
      nlinarith [hw.1 η η', hconvη']
    have hγV := mul_le_mul_of_nonneg_left hVsum hγ
    linarith [mul_le_mul_of_nonneg_right (show c * (t₁ * y₁ + t₂ * y₂) +
      invShortageHoldingCost b h (t₁ * y₁ + t₂ * y₂) d +
        γ * ∑ η' : H, varpi η η' * V (t₁ * y₁ + t₂ * y₂ - d) η' ≤
      t₁ * (c * y₁ + invShortageHoldingCost b h y₁ d +
        γ * ∑ η' : H, varpi η η' * V (y₁ - d) η') +
      t₂ * (c * y₂ + invShortageHoldingCost b h y₂ d +
        γ * ∑ η' : H, varpi η η' * V (y₂ - d) η') by linarith) (hq_nonneg d)]
  have h1 := (hint y₁).const_mul t₁
  have h2 := (hint y₂).const_mul t₂
  have hle := integral_mono (hint (t₁ * y₁ + t₂ * y₂)) (h1.add h2) hmono
  simp only [Pi.add_apply] at hle
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at hle
  exact hle

/-- For any convex function $\Phi : \mathbb{R} \to \mathbb{R}$ with unconstrained minimizer
$y^*$, the constrained minimizer on $[x, \infty)$ is $\max\{y^*, x\}$ (`\eqref{inv-5}`). -/
theorem isMinOn_Ici_max_of_convexOn {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    {yStar : ℝ} (hyStar : IsMinOn Φ Set.univ yStar) (x : ℝ) :
    IsMinOn Φ (Set.Ici x) (max yStar x) := by
  intro y hy
  rw [Set.mem_Ici] at hy
  rcases le_or_gt x yStar with hxyStar | hyStarx
  · rw [max_eq_left hxyStar]; exact hyStar (Set.mem_univ y)
  · rw [max_eq_right (le_of_lt hyStarx)]
    rcases eq_or_lt_of_le hy with rfl | hxy
    · exact le_rfl
    · have hden : 0 < y - yStar := by linarith
      let t₁ : ℝ := (y - x) / (y - yStar)
      let t₂ : ℝ := (x - yStar) / (y - yStar)
      have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) hden.le
      have ht₂ : 0 ≤ t₂ := div_nonneg (by linarith) hden.le
      have hsum : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; field_simp; ring
      have hcomb : t₁ * yStar + t₂ * y = x := by dsimp [t₁, t₂]; field_simp; ring
      have hconv := hΦ.2 (Set.mem_univ yStar) (Set.mem_univ y) ht₁ ht₂ hsum
      simp only [smul_eq_mul, hcomb] at hconv
      have hle := mul_le_mul_of_nonneg_left (hyStar (Set.mem_univ y)) ht₁
      have hcombΦ : t₁ * Φ y + t₂ * Φ y = Φ y := by
        calc t₁ * Φ y + t₂ * Φ y = (t₁ + t₂) * Φ y := by ring
          _ = Φ y := by rw [hsum, one_mul]
      calc Φ x ≤ t₁ * Φ yStar + t₂ * Φ y := hconv
        _ ≤ t₁ * Φ y + t₂ * Φ y := add_le_add hle le_rfl
        _ = Φ y := hcombΦ

/-- Base-stock optimality (`\eqref{inv-5}`): $\pi^*(x, \eta) = [y_\eta^* - x]_+$ minimizes
`invBellmanActionCost` over $u \ge 0$. -/
theorem isMinOn_invBellmanActionCost_baseStock {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ)
    (x : ℝ) (η : H) (yStar : H → ℝ) (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hψ_int : ∀ y : ℝ, IntegrableOn (fun d ↦ invShortageHoldingCost b h y d * q η d)
      (Set.Ici (0 : ℝ)))
    (hV_int : ∀ y : ℝ, IntegrableOn (fun d ↦ (∑ η' : H, varpi η η' * V (y - d) η') * q η d)
      (Set.Ici (0 : ℝ)))
    (hconv : ConvexOn ℝ Set.univ (invTransformedObj varpi q γ c b h V η))
    (hyStar : IsMinOn (invTransformedObj varpi q γ c b h V η) Set.univ (yStar η)) :
    IsMinOn (invBellmanActionCost varpi q γ c b h V x η) (Set.Ici (0 : ℝ))
      (max (yStar η - x) 0) := by
  intro u hu
  change invBellmanActionCost varpi q γ c b h V x η (max (yStar η - x) 0) ≤
    invBellmanActionCost varpi q γ c b h V x η u
  rw [Set.mem_Ici] at hu
  have h1 := invBellmanActionCost_eq_add_invTransformedObj varpi q γ c b h V x η
    (max (yStar η - x) 0) hq_int (hψ_int _) (hV_int _)
  have h2 := invBellmanActionCost_eq_add_invTransformedObj varpi q γ c b h V x η u
    hq_int (hψ_int _) (hV_int _)
  have hmax : x + max (yStar η - x) 0 = max (yStar η) x := by
    rcases le_total (yStar η) x with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_right hle, add_zero]
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_left hle]; ring
  have hmin : invTransformedObj varpi q γ c b h V η (max (yStar η) x) ≤
      invTransformedObj varpi q γ c b h V η (x + u) :=
    isMinOn_Ici_max_of_convexOn hconv hyStar x (Set.mem_Ici.mpr (by linarith))
  rw [h1, h2, hmax]
  linarith

/-- The base-stock order quantity $[y_\eta^* - x]_+$ attains the infimum in the Bellman equation. -/
theorem invBellmanActionCost_baseStock_eq_iInf {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ)
    (x : ℝ) (η : H) (yStar : ℝ) (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hψ_int : ∀ y : ℝ, IntegrableOn (fun d ↦ invShortageHoldingCost b h y d * q η d)
      (Set.Ici (0 : ℝ)))
    (hV_int : ∀ y : ℝ, IntegrableOn (fun d ↦ (∑ η' : H, varpi η η' * V (y - d) η') * q η d)
      (Set.Ici (0 : ℝ)))
    (hconv : ConvexOn ℝ Set.univ (invTransformedObj varpi q γ c b h V η))
    (hyStar : IsMinOn (invTransformedObj varpi q γ c b h V η) Set.univ yStar) :
    invBellmanActionCost varpi q γ c b h V x η (max (yStar - x) 0) =
      ⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1 := by
  have hmin := isMinOn_invBellmanActionCost_baseStock varpi q γ c b h V x η (fun _ ↦ yStar)
    hq_int hψ_int hV_int hconv hyStar
  have hbdd : BddBelow (Set.range fun u : Set.Ici (0 : ℝ) ↦
      invBellmanActionCost varpi q γ c b h V x η u.1) :=
    ⟨invBellmanActionCost varpi q γ c b h V x η (max (yStar - x) 0),
      by rintro _ ⟨u, rfl⟩; exact hmin u.2⟩
  exact le_antisymm (le_ciInf fun u ↦ hmin u.2) (ciInf_le hbdd ⟨max (yStar -
    x) 0, le_max_right _ _⟩)

end ConvexityAndBaseStock

/-! ### 4. Continuity, Coercivity, and Existence of an Unconstrained Minimizer -/

section ExistenceOfMinimizer

private lemma continuous_V_of_convex {H : Type*} (V : ℝ → H → ℝ)
    (hV_conv : ∀ η', ConvexOn ℝ Set.univ (fun x ↦ V x η')) (η' : H) :
    Continuous (fun x ↦ V x η') :=
  continuousOn_univ.mp ((hV_conv η').continuousOn isOpen_univ)

private lemma continuous_finset_sum_loc {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma abs_invShortageHoldingCost_le {b h y d R : ℝ} (hd : 0 ≤ d) (hy : |y| ≤ R) :
    |invShortageHoldingCost b h y d| ≤ (|b| + |h|) * R + (|b| + |h|) * d := by
  rw [invShortageHoldingCost_def]
  have hR : 0 ≤ R := (abs_nonneg y).trans hy
  have h1 : max (d - y) 0 ≤ d + R := max_le (by linarith [neg_abs_le y]) (by linarith)
  have h2 : max (y - d) 0 ≤ R + d := max_le (by linarith [le_abs_self y]) (by linarith)
  calc |b * max (d - y) 0 + h * max (y - d) 0|
      ≤ |b * max (d - y) 0| + |h * max (y - d) 0| := abs_add_le _ _
    _ = |b| * max (d - y) 0 + |h| * max (y - d) 0 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (le_max_right (d - y) 0),
          abs_of_nonneg (le_max_right (y - d) 0)]
    _ ≤ |b| * (d + R) + |h| * (R + d) := add_le_add
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (|b| + |h|) * R + (|b| + |h|) * d := by ring

private lemma abs_invContinuation_le {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (V : ℝ → H → ℝ) (η : H) {K₀ y d R : ℝ}
    (hK₀ : 0 ≤ K₀) (hK' : ∀ η' x, |V x η'| ≤ K₀ * (1 + |x|)) (hd : 0 ≤ d) (hy : |y| ≤ R) :
    |∑ η' : H, varpi η η' * V (y - d) η'| ≤
      (∑ η' : H, |varpi η η'|) * K₀ * (1 + R) + (∑ η' : H, |varpi η η'|) * K₀ * d := by
  let W : ℝ := ∑ η' : H, |varpi η η'|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |∑ η' : H, varpi η η' * V (y - d) η'|
      ≤ ∑ η' : H, |varpi η η' * V (y - d) η'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ η' : H, |varpi η η'| * |V (y - d) η'| := Finset.sum_congr rfl fun η' _ ↦ abs_mul _ _
    _ ≤ ∑ η' : H, |varpi η η'| * (K₀ * (1 + |y - d|)) :=
        Finset.sum_le_sum fun η' _ ↦ mul_le_mul_of_nonneg_left (hK' η' (y - d)) (abs_nonneg _)
    _ = W * K₀ * (1 + |y - d|) := by rw [← Finset.sum_mul]; ring
    _ ≤ W * K₀ * (1 + (R + d)) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_sub y d, abs_of_nonneg hd]) (mul_nonneg hW hK₀)
    _ = W * K₀ * (1 + R) + W * K₀ * d := by ring

/-- Integrability of `invShortageHoldingCost * q` on `[0, ∞)` under finite first moment. -/
lemma integrableOn_invShortageHoldingCost_mul {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_nonneg : ∀ d, 0 ≤ q d)
    (hq_int : ∫ d in Set.Ici (0 : ℝ), q d = 1)
    (hq_mom : IntegrableOn (fun d ↦ d * q d) (Set.Ici (0 : ℝ))) (b h y : ℝ) :
    IntegrableOn (fun d ↦ invShortageHoldingCost b h y d * q d) (Set.Ici (0 : ℝ)) := by
  have hcont : Continuous fun d ↦ invShortageHoldingCost b h y d := by
    unfold invShortageHoldingCost; fun_prop
  have hdom := ((integrable_of_integral_eq_one hq_int).const_mul ((|b| + |h|) * |y|)).add
    (hq_mom.const_mul (|b| + |h|))
  refine Integrable.mono' hdom (hcont.measurable.mul hq_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with d hd
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nonneg d)]
  calc |invShortageHoldingCost b h y d| * q d
      ≤ ((|b| + |h|) * |y| + (|b| + |h|) * d) * q d :=
        mul_le_mul_of_nonneg_right
          (abs_invShortageHoldingCost_le (b := b) (h := h) (y := y) (R := |y|)
            (Set.mem_Ici.mp hd) le_rfl) (hq_nonneg d)
    _ = ((fun x ↦ (|b| + |h|) * |y| * q x) + fun x ↦ (|b| + |h|) * (x * q x)) d := by
        simp only [Pi.add_apply]; ring

/-- Integrability of the Markov continuation term against `q` under convex linear-growth `V`. -/
lemma integrableOn_invContinuation_mul {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (V : ℝ → H → ℝ) (η : H)
    (hq_meas : Measurable (q η)) (hq_nonneg : ∀ d, 0 ≤ q η d)
    (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hq_mom : IntegrableOn (fun d ↦ d * q η d) (Set.Ici (0 : ℝ)))
    (hV_conv : ∀ η', ConvexOn ℝ Set.univ (fun x ↦ V x η'))
    (hV_growth : ∃ K : ℝ, ∀ η' x, |V x η'| ≤ K * (1 + |x|)) (y : ℝ) :
    IntegrableOn (fun d ↦ (∑ η' : H, varpi η η' * V (y - d) η') * q η d) (Set.Ici (0 : ℝ)) := by
  obtain ⟨K, hK⟩ := hV_growth
  let K₀ : ℝ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  have hK' : ∀ η' x, |V x η'| ≤ K₀ * (1 + |x|) := fun η' x ↦
    (hK η' x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let W : ℝ := ∑ η' : H, |varpi η η'|
  have hsum_meas : Measurable fun d ↦ ∑ η' : H, varpi η η' * V (y - d) η' :=
    Finset.measurable_sum _ fun η' _ ↦ Measurable.const_mul
      ((continuous_V_of_convex V hV_conv η').comp (continuous_const.sub continuous_id)).measurable _
  have hdom := ((integrable_of_integral_eq_one hq_int).const_mul (W * K₀ * (1 + |y|))).add
    (hq_mom.const_mul (W * K₀))
  refine Integrable.mono' hdom (hsum_meas.mul hq_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with d hd
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nonneg d)]
  have hbd := mul_le_mul_of_nonneg_right
    (abs_invContinuation_le varpi V η hK₀ hK' (y := y) (R := |y|)
      (Set.mem_Ici.mp hd) le_rfl) (hq_nonneg d)
  have hW_eq : (∑ η' : H, |varpi η η'|) = W := rfl
  rw [hW_eq] at hbd
  calc |∑ η' : H, varpi η η' * V (y - d) η'| * q η d
      ≤ (W * K₀ * (1 + |y|) + W * K₀ * d) * q η d := hbd
    _ = ((fun x ↦ W * K₀ * (1 + |y|) * q η x) + fun x ↦ W * K₀ * (x * q η x)) d := by
        simp only [Pi.add_apply]; ring

/-- Integrability of the full integrand of `invTransformedObj`. -/
lemma integrableOn_invTransformedObj_integrand {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (η : H)
    (hq_meas : Measurable (q η)) (hq_nonneg : ∀ d, 0 ≤ q η d)
    (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hq_mom : IntegrableOn (fun d ↦ d * q η d) (Set.Ici (0 : ℝ)))
    (hV_conv : ∀ η', ConvexOn ℝ Set.univ (fun x ↦ V x η'))
    (hV_growth : ∃ K : ℝ, ∀ η' x, |V x η'| ≤ K * (1 + |x|)) (y : ℝ) :
    IntegrableOn (fun d ↦ (c * y + invShortageHoldingCost b h y d +
      γ * ∑ η' : H, varpi η η' * V (y - d) η') * q η d) (Set.Ici (0 : ℝ)) := by
  have h1 := (integrable_of_integral_eq_one hq_int).const_mul (c * y)
  have h2 := integrableOn_invShortageHoldingCost_mul hq_meas hq_nonneg hq_int hq_mom b h y
  have h3 := (integrableOn_invContinuation_mul varpi q V η hq_meas hq_nonneg hq_int hq_mom
    hV_conv hV_growth y).const_mul γ
  refine (h1.add (h2.add h3)).congr (ae_of_all _ fun d ↦ ?_)
  simp only [Pi.add_apply]; ring

/-- Continuity of the transformed inventory objective `invTransformedObj`. -/
theorem continuous_invTransformedObj {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (η : H)
    (hq_meas : Measurable (q η)) (hq_nonneg : ∀ d, 0 ≤ q η d)
    (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hq_mom : IntegrableOn (fun d ↦ d * q η d) (Set.Ici (0 : ℝ)))
    (hV_conv : ∀ η', ConvexOn ℝ Set.univ (fun x ↦ V x η'))
    (hV_growth : ∃ K : ℝ, ∀ η' x, |V x η'| ≤ K * (1 + |x|)) :
    Continuous (invTransformedObj varpi q γ c b h V η) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨K, hK⟩ := hV_growth
  let K₀ : ℝ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  have hK' : ∀ η' x, |V x η'| ≤ K₀ * (1 + |x|) := fun η' x ↦
    (hK η' x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let W : ℝ := ∑ η' : H, |varpi η η'|
  let R : ℝ := |y₀| + 1
  let A : ℝ := |c| * R + (|b| + |h|) * R + |γ| * W * K₀ * (1 + R)
  let B : ℝ := |b| + |h| + |γ| * W * K₀
  have hbound_int : Integrable (fun d ↦ A * q η d + B * (d * q η d))
      (volume.restrict (Set.Ici (0 : ℝ))) :=
    ((integrable_of_integral_eq_one hq_int).const_mul A).add (hq_mom.const_mul B)
  let F : Set.Icc (y₀ - 1) (y₀ + 1) → ℝ → ℝ := fun y d ↦
    (c * y.1 + invShortageHoldingCost b h y.1 d +
      γ * ∑ η' : H, varpi η η' * V (y.1 - d) η') * q η d
  have hF_meas : ∀ y : Set.Icc (y₀ - 1) (y₀ + 1),
      AEStronglyMeasurable (F y) (volume.restrict (Set.Ici (0 : ℝ))) := fun y ↦
    (integrableOn_invTransformedObj_integrand varpi q γ c b h V η
      hq_meas hq_nonneg hq_int hq_mom hV_conv ⟨K, hK⟩ y.1).aestronglyMeasurable
  have hF_bound : ∀ y : Set.Icc (y₀ - 1) (y₀ + 1),
      ∀ᵐ d ∂(volume.restrict (Set.Ici (0 : ℝ))), ‖F y d‖ ≤ A * q η d + B * (d * q η d) := by
    intro y
    filter_upwards [ae_restrict_mem measurableSet_Ici] with d hd
    have hyR : |y.1| ≤ R := by
      have hy_mem := y.2; rw [Set.mem_Icc] at hy_mem
      exact abs_le.mpr ⟨by linarith [neg_abs_le y₀], by linarith [le_abs_self y₀]⟩
    rw [Real.norm_eq_abs]; dsimp [F]; rw [abs_mul, abs_of_nonneg (hq_nonneg d)]
    have hψ_bd := abs_invShortageHoldingCost_le (b := b) (h := h) (Set.mem_Ici.mp hd) hyR
    have hV_bd : |γ * ∑ η' : H, varpi η η' * V (y.1 - d) η'| ≤
        |γ| * W * K₀ * (1 + R) + |γ| * W * K₀ * d := by
      rw [abs_mul]
      have hmul := mul_le_mul_of_nonneg_left
        (abs_invContinuation_le varpi V η hK₀ hK' (Set.mem_Ici.mp hd) hyR) (abs_nonneg γ)
      have hW_eq : (∑ η' : H, |varpi η η'|) = W := rfl
      rw [hW_eq] at hmul; linarith
    have hcy_bd : |c * y.1| ≤ |c| * R := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyR (abs_nonneg _)
    have h12 := abs_add_le (c * y.1) (invShortageHoldingCost b h y.1 d)
    have h123 := abs_add_le (c * y.1 + invShortageHoldingCost b h y.1 d)
      (γ * ∑ η' : H, varpi η η' * V (y.1 - d) η')
    linarith [mul_le_mul_of_nonneg_right (show |c * y.1 + invShortageHoldingCost b h y.1 d +
      γ * ∑ η' : H, varpi η η' * V (y.1 - d) η'| ≤ A + B * d by dsimp [A, B]; linarith)
      (hq_nonneg d)]
  have hF_cont : ∀ᵐ d ∂(volume.restrict (Set.Ici (0 : ℝ))),
      Continuous fun y : Set.Icc (y₀ - 1) (y₀ + 1) ↦ F y d := by
    refine ae_of_all _ fun d ↦ ?_
    have hV_cont : Continuous fun y : Set.Icc (y₀ - 1) (y₀ + 1) ↦
        ∑ η' : H, varpi η η' * V (y.1 - d) η' :=
      continuous_finset_sum_loc Finset.univ _ fun η' _ ↦ Continuous.const_mul
        ((continuous_V_of_convex V hV_conv η').comp (continuous_subtype_val.sub continuous_const)) _
    dsimp [F]; unfold invShortageHoldingCost
    exact ((Continuous.const_mul continuous_subtype_val c |>.add
      ((Continuous.const_mul ((continuous_const.sub continuous_subtype_val).max continuous_const)
        b).add
      (Continuous.const_mul ((continuous_subtype_val.sub continuous_const).max continuous_const)
        h))).add (Continuous.const_mul hV_cont γ)).mul continuous_const
  have hcont_Icc : ContinuousOn (invTransformedObj varpi q γ c b h V η)
      (Set.Icc (y₀ - 1) (y₀ + 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact MeasureTheory.continuous_of_dominated hF_meas hF_bound hbound_int hF_cont
  exact hcont_Icc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Existence of an unconstrained global minimizer $y_\eta^*$ of `invTransformedObj`
(`\eqref{inv-5}`) via coercivity as $|y| \to \infty$ under $b > c \ge 0$, $h \ge 0$,
$c + h > 0$, $\gamma \in [0, 1)$, and $V(x, \eta') \ge -c x$. -/
theorem exists_isMinOn_invTransformedObj {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (η : H)
    (hc₀ : 0 ≤ c) (hcb : c < b) (hh₀ : 0 ≤ h) (hch : 0 < c + h)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hw : IsMarkovTransition varpi)
    (hq_meas : Measurable (q η)) (hq_nonneg : ∀ d, 0 ≤ q η d)
    (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hq_mom : IntegrableOn (fun d ↦ d * q η d) (Set.Ici (0 : ℝ)))
    (hV_conv : ∀ η', ConvexOn ℝ Set.univ (fun x ↦ V x η'))
    (hV_lb : ∀ η' x, 0 ≤ V x η' + c * x)
    (hV_growth : ∃ K : ℝ, ∀ η' x, |V x η'| ≤ K * (1 + |x|)) :
    ∃ yStar : ℝ, IsMinOn (invTransformedObj varpi q γ c b h V η) Set.univ yStar := by
  have hcont := continuous_invTransformedObj varpi q γ c b h V η
    hq_meas hq_nonneg hq_int hq_mom hV_conv hV_growth
  let α : ℝ := min ((1 - γ) * c + h) (b - (1 - γ) * c)
  have hα₁ : 0 < (1 - γ) * c + h := by
    have hsplit : (1 - γ) * c + h = (1 - γ) * (c + h) + γ * h := by ring
    rw [hsplit]; linarith [mul_pos (sub_pos.mpr hγ₁) hch, mul_nonneg hγ₀ hh₀]
  have hα₂ : 0 < b - (1 - γ) * c := by
    have hle : (1 - γ) * c ≤ c := by nlinarith
    linarith
  have hα : 0 < α := lt_min hα₁ hα₂
  let M₁ : ℝ := ∫ d in Set.Ici (0 : ℝ), d * q η d
  have hcoerc : ∀ y : ℝ, α * |y| - (b + h) * M₁ ≤ invTransformedObj varpi q γ c b h V η y := by
    intro y
    have hpt : ∀ᵐ d ∂(volume.restrict (Set.Ici (0 : ℝ))),
        (α * |y|) * q η d - (b + h) * (d * q η d) ≤
        (c * y + invShortageHoldingCost b h y d +
          γ * ∑ η' : H, varpi η η' * V (y - d) η') * q η d := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with d hd
      have hd₀ : 0 ≤ d := Set.mem_Ici.mp hd
      have hV_sum : -c * (y - d) ≤ ∑ η' : H, varpi η η' * V (y - d) η' := by
        calc -c * (y - d) = ∑ η' : H, varpi η η' * (-c * (y - d)) := by
              rw [← Finset.sum_mul, hw.2 η, one_mul]
          _ ≤ ∑ η' : H, varpi η η' * V (y - d) η' := Finset.sum_le_sum fun η' _ ↦
              mul_le_mul_of_nonneg_left (by linarith [hV_lb η' (y - d)]) (hw.1 η η')
      have h1 := mul_le_mul_of_nonneg_left hV_sum hγ₀
      have h2 : 0 ≤ γ * c * d := mul_nonneg (mul_nonneg hγ₀ hc₀) hd₀
      have hbase : α * |y| - (b + h) * d ≤ (1 - γ) * c * y + invShortageHoldingCost b h y d := by
        rw [invShortageHoldingCost_def]
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
          have hm1 : 0 ≤ b * max (d - y) 0 := mul_nonneg (by linarith) (le_max_right _ _)
          have hm2 := mul_le_mul_of_nonneg_left (le_max_left (y - d) 0) hh₀
          have hb1 := mul_le_mul_of_nonneg_right
            (min_le_left ((1 - γ) * c + h) (b - (1 - γ) * c)) hy
          have hb2 := mul_le_mul_of_nonneg_right (show h ≤ b + h by linarith) hd₀
          linarith
        · rw [abs_of_nonpos hy]
          have hm1 := mul_le_mul_of_nonneg_left
            (show -y ≤ max (d - y) 0 from le_trans (by linarith) (le_max_left (d - y) 0))
            (show 0 ≤ b by linarith)
          have hm2 : 0 ≤ h * max (y - d) 0 := mul_nonneg hh₀ (le_max_right _ _)
          have hb1 := mul_le_mul_of_nonneg_right
            (min_le_right ((1 - γ) * c + h) (b - (1 - γ) * c)) (show 0 ≤ -y by linarith)
          have hb2 : 0 ≤ (b + h) * d := mul_nonneg (by linarith) hd₀
          linarith
      linarith [mul_le_mul_of_nonneg_right (show α * |y| - (b + h) * d ≤ c * y +
        invShortageHoldingCost b h y d + γ * ∑ η' : H, varpi η η' * V (y - d) η' by linarith)
        (hq_nonneg d)]
    have hq_ion : IntegrableOn (q η) (Set.Ici (0 : ℝ)) := integrable_of_integral_eq_one hq_int
    have hint_le := integral_mono_ae ((hq_ion.const_mul (α * |y|)).sub (hq_mom.const_mul (b + h)))
      (integrableOn_invTransformedObj_integrand varpi q γ c b h V η
        hq_meas hq_nonneg hq_int hq_mom hV_conv hV_growth y) hpt
    simp only [Pi.sub_apply] at hint_le
    rw [integral_sub (hq_ion.const_mul (α * |y|)) (hq_mom.const_mul (b + h)),
      integral_const_mul, integral_const_mul, hq_int, mul_one] at hint_le
    exact hint_le
  have h0_ge : 0 ≤ invTransformedObj varpi q γ c b h V η 0 + (b + h) * M₁ := by
    have h0 := hcoerc 0; simp only [abs_zero, mul_zero, zero_sub] at h0; linarith
  let R : ℝ := (invTransformedObj varpi q γ c b h V η 0 + (b + h) * M₁) / α + 1
  have hR_pos : 0 < R := by have := div_nonneg h0_ge hα.le; dsimp [R]; linarith
  obtain ⟨yStar, _, hyStar_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by linarith, by linarith⟩ : (Set.Icc (-R) R).Nonempty) hcont.continuousOn
  refine ⟨yStar, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Set.Icc (-R) R
  · exact hyStar_min hy
  · have hR_lt : R < |y| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with hy | hy
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hαR : invTransformedObj varpi q γ c b h V η 0 + (b + h) * M₁ < α * |y| := by
      have h1 := mul_lt_mul_of_pos_left hR_lt hα
      have h2 : α * R = invTransformedObj varpi q γ c b h V η 0 + (b + h) * M₁ + α := by
        dsimp [R]; field_simp
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
    exact (hyStar_min h0_mem).trans (by linarith [hcoerc y])

end ExistenceOfMinimizer

/-! ### 5. Bellman Operator Preservation of Convexity and Lower Bound -/

section BellmanPreservation

/-- Nonnegativity of `invTransformedObj` under $b > c \ge 0$, $h \ge 0$, $\gamma \in [0, 1)$,
and $V(x, \eta') \ge -c x$. -/
theorem invTransformedObj_nonneg {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (η : H) (y : ℝ)
    (hc₀ : 0 ≤ c) (hcb : c < b) (hh₀ : 0 ≤ h) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hw : IsMarkovTransition varpi) (hq_nonneg : ∀ d, 0 ≤ q η d)
    (hV_lb : ∀ η' x, 0 ≤ V x η' + c * x) :
    0 ≤ invTransformedObj varpi q γ c b h V η y := by
  rw [invTransformedObj_def]
  refine setIntegral_nonneg measurableSet_Ici fun d hd ↦ ?_
  have hd₀ : 0 ≤ d := Set.mem_Ici.mp hd
  have hV_sum : -c * (y - d) ≤ ∑ η' : H, varpi η η' * V (y - d) η' := by
    calc -c * (y - d) = ∑ η' : H, varpi η η' * (-c * (y - d)) := by
          rw [← Finset.sum_mul, hw.2 η, one_mul]
      _ ≤ ∑ η' : H, varpi η η' * V (y - d) η' := Finset.sum_le_sum fun η' _ ↦
          mul_le_mul_of_nonneg_left (by linarith [hV_lb η' (y - d)]) (hw.1 η η')
  have h1 := mul_le_mul_of_nonneg_left hV_sum hγ₀
  have h2 : 0 ≤ γ * c * d := mul_nonneg (mul_nonneg hγ₀ hc₀) hd₀
  have hcore : 0 ≤ c * y + invShortageHoldingCost b h y d +
      γ * ∑ η' : H, varpi η η' * V (y - d) η' := by
    rw [invShortageHoldingCost_def]
    rcases le_total 0 y with hy | hy
    · have hm1 : 0 ≤ b * max (d - y) 0 := mul_nonneg (by linarith) (le_max_right _ _)
      have hm2 : 0 ≤ h * max (y - d) 0 := mul_nonneg hh₀ (le_max_right _ _)
      have hcy : 0 ≤ (1 - γ) * c * y := mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ₁.le) hc₀) hy
      linarith
    · have hm1 := mul_le_mul_of_nonneg_left
        (show -y ≤ max (d - y) 0 from le_trans (by linarith) (le_max_left (d - y) 0))
        (show 0 ≤ b by linarith)
      have hm2 : 0 ≤ h * max (y - d) 0 := mul_nonneg hh₀ (le_max_right _ _)
      have hdiff : (1 - γ) * c ≤ b := by nlinarith
      have hneg : 0 ≤ (b - (1 - γ) * c) * (-y) := mul_nonneg (sub_nonneg.mpr hdiff) (by linarith)
      linarith
  exact mul_nonneg hcore (hq_nonneg d)

/-- The inventory Bellman update preserves the lower bound $0 \le V(x, \eta) + c x$. -/
theorem invBellmanActionCost_iInf_add_mul_nonneg {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (x : ℝ) (η : H)
    (hc₀ : 0 ≤ c) (hcb : c < b) (hh₀ : 0 ≤ h) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hw : IsMarkovTransition varpi) (hq_nonneg : ∀ d, 0 ≤ q η d)
    (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hψ_int : ∀ y : ℝ, IntegrableOn (fun d ↦ invShortageHoldingCost b h y d * q η d)
      (Set.Ici (0 : ℝ)))
    (hV_int : ∀ y : ℝ, IntegrableOn (fun d ↦ (∑ η' : H, varpi η η' * V (y - d) η') * q η d)
      (Set.Ici (0 : ℝ)))
    (hV_lb : ∀ η' z, 0 ≤ V z η' + c * z) :
    0 ≤ (⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1) + c * x := by
  have hbdd : BddBelow (Set.range fun y : Set.Ici x ↦
      invTransformedObj varpi q γ c b h V η y.1) :=
    ⟨0, by
      rintro _ ⟨y, rfl⟩
      exact invTransformedObj_nonneg varpi q γ c b h V η y.1 hc₀ hcb hh₀ hγ₀ hγ₁
        hw hq_nonneg hV_lb⟩
  rw [invBellman_eq_change_of_vars varpi q γ c b h V x η hq_int hψ_int hV_int hbdd]
  have h_nonneg : 0 ≤ ⨅ y : Set.Ici x, invTransformedObj varpi q γ c b h V η y.1 := by
    have : Nonempty (Set.Ici x) := ⟨⟨x, Set.mem_Ici.mpr le_rfl⟩⟩
    exact le_ciInf fun y ↦
      invTransformedObj_nonneg varpi q γ c b h V η y.1 hc₀ hcb hh₀ hγ₀ hγ₁ hw hq_nonneg hV_lb
  linarith

/-- For any convex function $\Phi : \mathbb{R} \to \mathbb{R}$ attaining an unconstrained global
minimum $y^*$, the post-decision value $x \mapsto \inf_{y \ge x} \Phi(y)$ is convex on
$\mathbb{R}$. -/
theorem convexOn_iInf_Ici_of_convexOn {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    {yStar : ℝ} (hyStar : IsMinOn Φ Set.univ yStar) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ ⨅ y : Set.Ici x, Φ y.1) := by
  have hiInf_eq : ∀ z : ℝ, (⨅ y : Set.Ici z, Φ y.1) = Φ (max yStar z) := by
    intro z
    have hmin := isMinOn_Ici_max_of_convexOn hΦ hyStar z
    have hbdd : BddBelow (Set.range fun y : Set.Ici z ↦ Φ y.1) :=
      ⟨Φ (max yStar z), by rintro _ ⟨y, rfl⟩; exact hmin y.2⟩
    have : Nonempty (Set.Ici z) := ⟨⟨z, Set.mem_Ici.mpr le_rfl⟩⟩
    exact le_antisymm (ciInf_le hbdd ⟨max yStar z, le_max_right _ _⟩)
      (le_ciInf fun y ↦ hmin y.2)
  refine ⟨convex_univ, fun x₁ _ x₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul, hiInf_eq]
  have hm_ge : t₁ * x₁ + t₂ * x₂ ≤ t₁ * max yStar x₁ + t₂ * max yStar x₂ :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₂)
  have h1 := isMinOn_Ici_max_of_convexOn hΦ hyStar (t₁ * x₁ + t₂ * x₂) (Set.mem_Ici.mpr hm_ge)
  have h2 := hΦ.2 (Set.mem_univ (max yStar x₁)) (Set.mem_univ (max yStar x₂)) ht₁ ht₂ hsum
  simp only [smul_eq_mul] at h2
  exact h1.trans h2

/-- The inventory Bellman update preserves convexity in the stock level $x$. -/
theorem convexOn_invBellmanActionCost_iInf {H : Type*} [Fintype H]
    (varpi : Matrix H H ℝ) (q : H → ℝ → ℝ) (γ c b h : ℝ) (V : ℝ → H → ℝ) (η : H)
    (hc₀ : 0 ≤ c) (hcb : c < b) (hh₀ : 0 ≤ h) (hch : 0 < c + h)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hw : IsMarkovTransition varpi)
    (hq_meas : Measurable (q η)) (hq_nonneg : ∀ d, 0 ≤ q η d)
    (hq_int : ∫ d in Set.Ici (0 : ℝ), q η d = 1)
    (hq_mom : IntegrableOn (fun d ↦ d * q η d) (Set.Ici (0 : ℝ)))
    (hV_conv : ∀ η', ConvexOn ℝ Set.univ (fun x ↦ V x η'))
    (hV_lb : ∀ η' x, 0 ≤ V x η' + c * x)
    (hV_growth : ∃ K : ℝ, ∀ η' x, |V x η'| ≤ K * (1 + |x|)) :
    ConvexOn ℝ Set.univ
      (fun x ↦ ⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1) := by
  have hψ_int : ∀ y : ℝ, IntegrableOn (fun d ↦ invShortageHoldingCost b h y d * q η d)
      (Set.Ici (0 : ℝ)) := fun y ↦
    integrableOn_invShortageHoldingCost_mul hq_meas hq_nonneg hq_int hq_mom b h y
  have hV_int : ∀ y : ℝ, IntegrableOn (fun d ↦ (∑ η' : H, varpi η η' * V (y - d) η') * q η d)
      (Set.Ici (0 : ℝ)) := fun y ↦
    integrableOn_invContinuation_mul varpi q V η hq_meas hq_nonneg hq_int hq_mom
      hV_conv hV_growth y
  have hint : ∀ y : ℝ, IntegrableOn (fun d ↦ (c * y + invShortageHoldingCost b h y d +
      γ * ∑ η' : H, varpi η η' * V (y - d) η') * q η d) (Set.Ici (0 : ℝ)) := fun y ↦
    integrableOn_invTransformedObj_integrand varpi q γ c b h V η
      hq_meas hq_nonneg hq_int hq_mom hV_conv hV_growth y
  have hconvΦ := convexOn_invTransformedObj varpi q γ c b h V η (by linarith : 0 ≤ b) hh₀ hγ₀
    hw hq_nonneg hV_conv hint
  obtain ⟨yStar, hyStar⟩ := exists_isMinOn_invTransformedObj varpi q γ c b h V η
    hc₀ hcb hh₀ hch hγ₀ hγ₁ hw hq_meas hq_nonneg hq_int hq_mom hV_conv hV_lb hV_growth
  have hconv_inf := convexOn_iInf_Ici_of_convexOn hconvΦ hyStar
  refine ⟨convex_univ, fun x₁ _ x₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have heq : ∀ x : ℝ, (⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1) =
      -c * x + ⨅ y : Set.Ici x, invTransformedObj varpi q γ c b h V η y.1 := fun x ↦
    invBellman_eq_change_of_vars varpi q γ c b h V x η hq_int hψ_int hV_int
      ⟨invTransformedObj varpi q γ c b h V η yStar,
        by rintro _ ⟨y, rfl⟩; exact hyStar (Set.mem_univ y.1)⟩
  simp only [smul_eq_mul, heq]
  have h2 := hconv_inf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ht₁ ht₂ hsum
  simp only [smul_eq_mul] at h2
  linarith

end BellmanPreservation

/-! ### 6. Joint Non-Vacuity Witness -/

section NonVacuityWitness

private lemma setIntegral_Ici_indicator_Ioc_const {a c₀ : ℝ} (ha : 0 ≤ a) :
    ∫ d in Set.Ici (0 : ℝ), Set.indicator (Set.Ioc (0 : ℝ) a) (fun _ ↦ c₀) d = a * c₀ := by
  rw [setIntegral_indicator measurableSet_Ioc,
    show Set.Ici (0 : ℝ) ∩ Set.Ioc 0 a = Set.Ioc 0 a from
      Set.inter_eq_right.mpr (fun _ hd ↦ le_of_lt hd.1),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ha, sub_zero]

private lemma integrableOn_mul_indicator_Ioc {a c₀ : ℝ} :
    IntegrableOn (fun d ↦ d * Set.indicator (Set.Ioc (0 : ℝ) a) (fun _ ↦ c₀) d)
      (Set.Ici (0 : ℝ)) := by
  have h_eq : (fun d : ℝ ↦ d * Set.indicator (Set.Ioc (0 : ℝ) a) (fun _ ↦ c₀) d) =
      Set.indicator (Set.Ioc (0 : ℝ) a) (fun d ↦ d * c₀) := by
    ext d; by_cases hd : d ∈ Set.Ioc (0 : ℝ) a <;> simp [hd]
  rw [h_eq]
  exact (((continuous_id.mul continuous_const).integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc |>.integrableOn

/-- Joint non-vacuity witness: a concrete stationary 2-regime inventory instance (`H = Fin 2`,
`c = 1`, `b = 2`, `h = 1`, `γ = 1/2`, distinct uniform demand densities on `(0, 1]` and `(0, 2]`,
and convex continuation value $V(x, \eta) = [-x]_+ + \eta$) satisfies every hypothesis and
conclusion of the inventory change-of-variables formula (`\eqref{inv-3}`), convexity of
`invTransformedObj`, existence of an unconstrained minimizer (`\eqref{inv-5}`), base-stock
optimality, and Bellman convexity/lower-bound preservation. -/
theorem exists_invExample_nonvacuous_witness :
    ∃ (varpi : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ → ℝ) (γ c b h : ℝ)
      (V : ℝ → Fin 2 → ℝ),
      0 < c ∧ c < b ∧ 0 < h ∧ 0 < c + h ∧ 0 < γ ∧ γ < 1 ∧
      IsMarkovTransition varpi ∧
      q 0 ≠ q 1 ∧
      (∀ η, Measurable (q η) ∧ (∀ d, 0 ≤ q η d) ∧
        ∫ d in Set.Ici (0 : ℝ), q η d = 1 ∧
        IntegrableOn (fun d ↦ d * q η d) (Set.Ici (0 : ℝ))) ∧
      (∀ η', ConvexOn ℝ Set.univ (fun x ↦ V x η')) ∧
      (∀ η' x, 0 ≤ V x η' + c * x) ∧
      (∃ K : ℝ, ∀ η' x, |V x η'| ≤ K * (1 + |x|)) ∧
      (∀ η, ConvexOn ℝ Set.univ (invTransformedObj varpi q γ c b h V η)) ∧
      (∀ η, ConvexOn ℝ Set.univ
        (fun x ↦ ⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1)) ∧
      (∃ yStar : Fin 2 → ℝ, ∀ η x,
        IsMinOn (invTransformedObj varpi q γ c b h V η) Set.univ (yStar η) ∧
        (⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1 =
          -c * x + ⨅ y : Set.Ici x, invTransformedObj varpi q γ c b h V η y.1) ∧
        IsMinOn (invBellmanActionCost varpi q γ c b h V x η) (Set.Ici (0 : ℝ))
          (max (yStar η - x) 0) ∧
        invBellmanActionCost varpi q γ c b h V x η (max (yStar η - x) 0) =
          ⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1 ∧
        0 ≤ (⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1) + c * x) := by
  let varpi : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 1 / 4; 1 / 2, 1 / 2]
  let q : Fin 2 → ℝ → ℝ := fun η ↦
    if η = 0 then Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    else Set.indicator (Set.Ioc (0 : ℝ) 2) (fun _ ↦ (1 / 2 : ℝ))
  let γ : ℝ := 1 / 2
  let c : ℝ := 1
  let b : ℝ := 2
  let h : ℝ := 1
  let V : ℝ → Fin 2 → ℝ := fun x η ↦ max (-x) 0 + (η.val : ℝ)
  have hw : IsMarkovTransition varpi := by
    refine ⟨?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [varpi]
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_two, varpi] <;> norm_num
  have hq_neq : q 0 ≠ q 1 := by
    intro h_eq
    have hval := congrFun h_eq (3 / 2 : ℝ)
    have h1 : (3 / 2 : ℝ) ∉ Set.Ioc (0 : ℝ) 1 := by simp; norm_num
    have h2 : (3 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := by constructor <;> norm_num
    simp [q, h1, h2] at hval
  have hq : ∀ η, Measurable (q η) ∧ (∀ d, 0 ≤ q η d) ∧
      ∫ d in Set.Ici (0 : ℝ), q η d = 1 ∧
      IntegrableOn (fun d ↦ d * q η d) (Set.Ici (0 : ℝ)) := by
    intro η
    refine ⟨by dsimp [q]; split_ifs <;> exact measurable_const.indicator measurableSet_Ioc,
      fun d ↦ by dsimp [q]; split_ifs <;> exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) d,
      ?_, ?_⟩
    · fin_cases η
      · simp [q, setIntegral_Ici_indicator_Ioc_const zero_le_one]
      · simp [q, setIntegral_Ici_indicator_Ioc_const (by norm_num : (0 : ℝ) ≤ 2)]
    · fin_cases η
      · simpa [q] using integrableOn_mul_indicator_Ioc (a := 1) (c₀ := 1)
      · simpa [q] using integrableOn_mul_indicator_Ioc (a := 2) (c₀ := 1 / 2)
  have hV_conv : ∀ η', ConvexOn ℝ Set.univ (fun x ↦ V x η') := by
    intro η'
    refine ⟨convex_univ, fun x₁ _ x₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
    simp only [smul_eq_mul, V]
    have hη_eq : (η'.val : ℝ) = t₁ * (η'.val : ℝ) + t₂ * (η'.val : ℝ) := by
      calc (η'.val : ℝ) = (t₁ + t₂) * (η'.val : ℝ) := by rw [hsum, one_mul]
        _ = t₁ * (η'.val : ℝ) + t₂ * (η'.val : ℝ) := by ring
    have hm : max (-(t₁ * x₁ + t₂ * x₂)) 0 ≤ t₁ * max (-x₁) 0 + t₂ * max (-x₂) 0 := by
      rw [show -(t₁ * x₁ + t₂ * x₂) = t₁ * (-x₁) + t₂ * (-x₂) by ring]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂)) (by positivity)
    linarith
  have hV_lb : ∀ η' x, 0 ≤ V x η' + c * x := by
    intro η' x
    have hη : (0 : ℝ) ≤ (η'.val : ℝ) := Nat.cast_nonneg _
    dsimp [V, c]
    linarith [le_max_left (-x) (0 : ℝ)]
  have hV_growth : ∃ K : ℝ, ∀ η' x, |V x η'| ≤ K * (1 + |x|) := by
    refine ⟨2, fun η' x ↦ ?_⟩
    have hη0 : (0 : ℝ) ≤ (η'.val : ℝ) := Nat.cast_nonneg _
    have hη1 : (η'.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ η'.isLt
    have hm0 : 0 ≤ max (-x) 0 := le_max_right _ _
    have hm_le : max (-x) 0 ≤ |x| := max_le (neg_le_abs x) (abs_nonneg x)
    dsimp [V]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hconv_obj : ∀ η, ConvexOn ℝ Set.univ (invTransformedObj varpi q γ c b h V η) := by
    intro η
    obtain ⟨hq_meas, hq_nonneg, hq_int, hq_mom⟩ := hq η
    exact convexOn_invTransformedObj varpi q γ c b h V η (by norm_num [b]) (by norm_num [h])
      (by norm_num [γ]) hw hq_nonneg hV_conv fun y ↦
      integrableOn_invTransformedObj_integrand varpi q γ c b h V η
        hq_meas hq_nonneg hq_int hq_mom hV_conv hV_growth y
  have hconv_bell : ∀ η, ConvexOn ℝ Set.univ
      (fun x ↦ ⨅ u : Set.Ici (0 : ℝ), invBellmanActionCost varpi q γ c b h V x η u.1) := by
    intro η
    obtain ⟨hq_meas, hq_nonneg, hq_int, hq_mom⟩ := hq η
    exact convexOn_invBellmanActionCost_iInf varpi q γ c b h V η
      (by norm_num [c]) (by norm_num [c, b]) (by norm_num [h]) (by norm_num [c, h])
      (by norm_num [γ]) (by norm_num [γ]) hw hq_meas hq_nonneg hq_int hq_mom
      hV_conv hV_lb hV_growth
  have hex_min : ∀ η : Fin 2, ∃ yStar : ℝ,
      IsMinOn (invTransformedObj varpi q γ c b h V η) Set.univ yStar := by
    intro η
    obtain ⟨hq_meas, hq_nonneg, hq_int, hq_mom⟩ := hq η
    exact exists_isMinOn_invTransformedObj varpi q γ c b h V η
      (by norm_num [c]) (by norm_num [c, b]) (by norm_num [h]) (by norm_num [c, h])
      (by norm_num [γ]) (by norm_num [γ]) hw hq_meas hq_nonneg hq_int hq_mom
      hV_conv hV_lb hV_growth
  let yStar : Fin 2 → ℝ := fun η ↦ (hex_min η).choose
  have hyStar : ∀ η, IsMinOn (invTransformedObj varpi q γ c b h V η) Set.univ (yStar η) :=
    fun η ↦ (hex_min η).choose_spec
  refine ⟨varpi, q, γ, c, b, h, V, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hw, hq_neq, hq, hV_conv, hV_lb, hV_growth,
    hconv_obj, hconv_bell, yStar, fun η x ↦ ?_⟩
  obtain ⟨hq_meas, hq_nonneg, hq_int, hq_mom⟩ := hq η
  have hψ_int : ∀ y : ℝ, IntegrableOn (fun d ↦ invShortageHoldingCost b h y d * q η d)
      (Set.Ici (0 : ℝ)) := fun y ↦
    integrableOn_invShortageHoldingCost_mul hq_meas hq_nonneg hq_int hq_mom b h y
  have hV_int : ∀ y : ℝ, IntegrableOn (fun d ↦ (∑ η' : Fin 2, varpi η η' * V (y - d) η') * q η d)
      (Set.Ici (0 : ℝ)) := fun y ↦
    integrableOn_invContinuation_mul varpi q V η hq_meas hq_nonneg hq_int hq_mom
      hV_conv hV_growth y
  have hbdd : BddBelow (Set.range fun y : Set.Ici x ↦
      invTransformedObj varpi q γ c b h V η y.1) :=
    ⟨invTransformedObj varpi q γ c b h V η (yStar η),
      by rintro _ ⟨y, rfl⟩; exact hyStar η (Set.mem_univ y.1)⟩
  refine ⟨hyStar η,
    invBellman_eq_change_of_vars varpi q γ c b h V x η hq_int hψ_int hV_int hbdd,
    isMinOn_invBellmanActionCost_baseStock varpi q γ c b h V x η yStar
      hq_int hψ_int hV_int (hconv_obj η) (hyStar η),
    invBellmanActionCost_baseStock_eq_iInf varpi q γ c b h V x η (yStar η)
      hq_int hψ_int hV_int (hconv_obj η) (hyStar η),
    invBellmanActionCost_iInf_add_mul_nonneg varpi q γ c b h V x η
      (by norm_num [c]) (by norm_num [c, b]) (by norm_num [h]) (by norm_num [γ])
      (by norm_num [γ]) hw hq_nonneg hq_int hψ_int hV_int hV_lb⟩

end NonVacuityWitness

end Papers.arxiv_2602_22047
