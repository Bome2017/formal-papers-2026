module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faustin Adiceam, Volodymyr Pavlenkov,
   Evgeniy Zorin, "Rational Points near Monofractal Curves and the Strong Oscillation
   Principle", arXiv:2609.16377, https://arxiv.org/abs/2609.16377. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.WeierstrassOscillation
public import Papers.arxiv_2609_16377.StrongOscillationPrinciple
public import Papers.arxiv_2609_16377.UniformOscillation

/-!
# Applications of the Strong Oscillation Principle to Deterministic Fractal Curves

This module applies the Strong Oscillation Principle and the uniform-oscillation hierarchy of
Faustin Adiceam, Volodymyr Pavlenkov, and Evgeniy Zorin (`arXiv:2609.16377`) under standard Lean
axioms to the explicit deterministic family of inhomogeneous Weierstrass cosine curves
`Monofractal.weierstrassFunction a b φ` across the full supercritical parameter regime
`0 < 1 / b < a < 1` and arbitrary real phase sequences `φ : ℕ → ℝ`, together with concrete
intended-domain joint-satisfiability witnesses for the main theorem hypotheses.

## Main declarations

* `Papers.arxiv_2609_16377.rationalPointCount_weierstrassFunction_isTheta`,
  `Papers.arxiv_2609_16377.rationalPointCount_weierstrassFunction_Icc_isTheta`: the Strong
  Oscillation Principle `rationalPointCount (weierstrassFunction a b φ) I (δ Q) Q =
  Θ((δ Q / Q) ^ weierstrassExponent a b * Q ^ 3)` as `Q → ∞` for every inhomogeneous Weierstrass
  curve with `0 < 1 / b < a < 1` and every admissible proximity schedule `δ`.
* `Papers.arxiv_2609_16377.oscillationPrincipleFor_weierstrassFunction`,
  `Papers.arxiv_2609_16377.isUniformlyOscillatingOn_and_isMonofractalOn_weierstrassFunction`:
  unconditional verification of the Oscillation Principle, uniform oscillation, and monofractality
  at exponent `weierstrassExponent a b` for inhomogeneous Weierstrass functions.
* `Papers.arxiv_2609_16377.exists_strongOscillationPrinciple_witness`: concrete non-degenerate
  intended-domain witness (`a = 3 / 4`, `b = 2`, `φ = 0`, `I = [0, 1]`, `α = 1 / 2`,
  `δ Q = (1 / 4) * Q ^ (-1 / 2)`) simultaneously satisfying all hypotheses of the Strong
  Oscillation Principle and its quantitative asymptotic conclusion.

## Source correspondence

Corresponds to `oscprincip__2_.tex` (`arXiv:2609.16377`),
Introduction (item 2, lines 268–294):
* Deterministic application of `\label{mainthm}` and `\label{SUO=>UOandM}` to the inhomogeneous
  Weierstrass family `W_{(a,b)}^{\bm{\varphi}}` with critical exponent `\gamma(a, b)`:
  `rationalPointCount_weierstrassFunction_isTheta`,
  `rationalPointCount_weierstrassFunction_Icc_isTheta`,
  `oscillationPrincipleFor_weierstrassFunction`,
  `isUniformlyOscillatingOn_and_isMonofractalOn_weierstrassFunction`.
* Joint intended-domain witness for `\label{mainthm}`:
  `exists_strongOscillationPrinciple_witness`.

## Formalization Notes

None.
-/

public section

open Asymptotics Monofractal

namespace Papers.arxiv_2609_16377

/-! ### 1. Strong Oscillation Principle for inhomogeneous Weierstrass curves -/

/-- For any real parameters `a, b` satisfying `0 < 1 / b < a < 1`, any real phase sequence
`φ : ℕ → ℝ`, any compact order-connected interval `I ⊆ ℝ` with nonempty interior, any exponent
`α ∈ (0, (1 - γ(a, b)) / γ(a, b))`, and any proximity schedule `δ : ℕ → ℝ` satisfying
`δ Q ∈ (0, 1 / 4]` (`Q ≥ 1`) and `Q ^ (-α) = O(δ Q)` as `Q → ∞`, the rational point count near the
inhomogeneous Weierstrass curve `weierstrassFunction a b φ` satisfies the Area Heuristic
`rationalPointCount (weierstrassFunction a b φ) I (δ Q) Q = Θ((δ Q / Q) ^ γ(a, b) * Q ^ 3)`. -/
theorem rationalPointCount_weierstrassFunction_isTheta {a b : ℝ} (hb_inv : 0 < 1 / b)
    (hab : 1 / b < a) (ha1 : a < 1) (φ : ℕ → ℝ) {I : Set ℝ} (hK : IsCompact I)
    (hO : I.OrdConnected) (hI : (interior I).Nonempty) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 ((1 - weierstrassExponent a b) / weierstrassExponent a b))
    {δ : ℕ → ℝ} (hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4))
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    (fun Q : ℕ ↦ (rationalPointCount (weierstrassFunction a b φ) I (δ Q) Q : ℝ)) =Θ[Filter.atTop]
      (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ weierstrassExponent a b * (Q : ℝ) ^ 3) :=
  rationalPointCount_isTheta_of_isStronglyUniformlyOscillatingOn hK hO hI
    (isStronglyUniformlyOscillatingOn_weierstrassFunction hb_inv hab ha1 φ hK hO hI)
    hα hδ hδ_lo

/-- Closed-interval specialization of `rationalPointCount_weierstrassFunction_isTheta` on `[u, v]`
(`u < v`). -/
theorem rationalPointCount_weierstrassFunction_Icc_isTheta {a b : ℝ} (hb_inv : 0 < 1 / b)
    (hab : 1 / b < a) (ha1 : a < 1) (φ : ℕ → ℝ) {u v : ℝ} (huv : u < v) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 ((1 - weierstrassExponent a b) / weierstrassExponent a b))
    {δ : ℕ → ℝ} (hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4))
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    (fun Q : ℕ ↦
        (rationalPointCount (weierstrassFunction a b φ) (Set.Icc u v) (δ Q) Q : ℝ))
      =Θ[Filter.atTop]
      (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ weierstrassExponent a b * (Q : ℝ) ^ 3) :=
  rationalPointCount_weierstrassFunction_isTheta hb_inv hab ha1 φ isCompact_Icc
    Set.ordConnected_Icc (by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr huv) hα hδ hδ_lo

/-- Every inhomogeneous Weierstrass curve `weierstrassFunction a b φ` with `0 < 1 / b < a < 1`
unconditionally satisfies the Oscillation Principle `OscillationPrincipleFor` at exponent
`weierstrassExponent a b` on every compact order-connected interval `I ⊆ ℝ` with nonempty
interior. -/
theorem oscillationPrincipleFor_weierstrassFunction {a b : ℝ} (hb_inv : 0 < 1 / b)
    (hab : 1 / b < a) (ha1 : a < 1) (φ : ℕ → ℝ) {I : Set ℝ} (hK : IsCompact I)
    (hO : I.OrdConnected) (hI : (interior I).Nonempty) :
    OscillationPrincipleFor (weierstrassFunction a b φ) I (weierstrassExponent a b) :=
  oscillationPrincipleFor_of_isStronglyUniformlyOscillatingOn hK hO hI
    (isStronglyUniformlyOscillatingOn_weierstrassFunction hb_inv hab ha1 φ hK hO hI)

/-- Every inhomogeneous Weierstrass curve `weierstrassFunction a b φ` with `0 < 1 / b < a < 1` is
both uniformly oscillating and monofractal at exponent `weierstrassExponent a b` on every compact
order-connected interval `I ⊆ ℝ` with nonempty interior. -/
theorem isUniformlyOscillatingOn_and_isMonofractalOn_weierstrassFunction {a b : ℝ}
    (hb_inv : 0 < 1 / b) (hab : 1 / b < a) (ha1 : a < 1) (φ : ℕ → ℝ) {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) :
    IsUniformlyOscillatingOn (weierstrassFunction a b φ) I (weierstrassExponent a b) ∧
      IsMonofractalOn (weierstrassFunction a b φ) I (weierstrassExponent a b) :=
  isUniformlyOscillatingOn_and_isMonofractalOn hK hO hI
    (isStronglyUniformlyOscillatingOn_weierstrassFunction hb_inv hab ha1 φ hK hO hI)

/-! ### 2. Concrete intended-domain joint-satisfiability witness -/

/-- Non-degenerate intended-domain witness showing that all hypotheses of the Strong Oscillation
Principle, the exponent-coincidence theorem, and the strong-to-uniform oscillation implication are
jointly satisfiable on the classical Weierstrass curve `f = weierstrassFunction (3 / 4) 2 0` over
`I = [0, 1]` with `γ = weierstrassExponent (3 / 4) 2 ∈ (0, 1)`, `α = 1 / 2 ∈ (0, (1 - γ) / γ)`,
and `δ Q = (1 / 4) * Q ^ (-1 / 2)`. -/
theorem exists_strongOscillationPrinciple_witness :
    ∃ (f : ℝ → ℝ) (I : Set ℝ) (γ α : ℝ) (δ : ℕ → ℝ),
      IsCompact I ∧ I.OrdConnected ∧ (interior I).Nonempty ∧
      IsStronglyUniformlyOscillatingOn f I γ ∧
      IsUniformlyOscillatingOn f I γ ∧
      IsMonofractalOn f I γ ∧
      ContinuousOn f I ∧
      (∀ x ∈ I, ¬ DifferentiableWithinAt ℝ f I x) ∧
      α ∈ Set.Ioo 0 ((1 - γ) / γ) ∧
      (∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4)) ∧
      ((fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) ∧
      ((fun Q : ℕ ↦ (rationalPointCount f I (δ Q) Q : ℝ)) =Θ[Filter.atTop]
        (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3)) := by
  let a : ℝ := 3 / 4
  let b : ℝ := 2
  let f : ℝ → ℝ := weierstrassFunction a b (fun _ ↦ 0)
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let γ : ℝ := weierstrassExponent a b
  let α : ℝ := 1 / 2
  let δ : ℕ → ℝ := fun Q ↦ (1 / 4) * (Q : ℝ) ^ (-α)
  have hb_inv : 0 < 1 / b := by dsimp [b]; norm_num
  have hab : 1 / b < a := by dsimp [a, b]; norm_num
  have ha1 : a < 1 := by dsimp [a]; norm_num
  have hK : IsCompact I := isCompact_Icc
  have hO : I.OrdConnected := Set.ordConnected_Icc
  have hI : (interior I).Nonempty := by
    dsimp [I]
    rw [interior_Icc]
    exact Set.nonempty_Ioo.mpr zero_lt_one
  have hsuo : IsStronglyUniformlyOscillatingOn f I γ :=
    isStronglyUniformlyOscillatingOn_weierstrassFunction hb_inv hab ha1 (fun _ ↦ 0) hK hO hI
  have hγ : γ ∈ Set.Ioo 0 1 := weierstrassExponent_mem_Ioo hb_inv hab ha1
  have hγ_lt_two_thirds : γ < 2 / 3 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_neg : -Real.log (3 / 4) = Real.log (4 / 3) := by
      rw [← Real.log_inv]
      norm_num
    have hpow_lt : (4 / 3 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog_cmp := Real.log_lt_log (by positivity : (0 : ℝ) < (4 / 3 : ℝ) ^ (3 : ℕ)) hpow_lt
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog_cmp
    dsimp [γ, a, b]
    rw [weierstrassExponent_def, div_lt_iff₀ hlog2_pos]
    linarith
  have hα : α ∈ Set.Ioo 0 ((1 - γ) / γ) := by
    refine ⟨by dsimp [α]; norm_num, ?_⟩
    rw [lt_div_iff₀ hγ.1]
    dsimp [α]
    linarith
  have hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4) := by
    intro Q hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hQ_ge_one : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hrpow_pos : 0 < (Q : ℝ) ^ (-α) := Real.rpow_pos_of_pos hQ_pos (-α)
    have hrpow_le_one : (Q : ℝ) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hQ_ge_one (by dsimp [α]; norm_num)
    refine ⟨by dsimp [δ]; positivity, ?_⟩
    dsimp [δ]
    linarith
  have hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ := by
    refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hrpow_nonneg : 0 ≤ (Q : ℝ) ^ (-α) := Real.rpow_nonneg hQ_pos.le (-α)
    dsimp [δ]
    rw [abs_of_nonneg hrpow_nonneg, abs_of_nonneg (by positivity)]
    linarith
  obtain ⟨huo, hmono⟩ := isUniformlyOscillatingOn_and_isMonofractalOn hK hO hI hsuo
  obtain ⟨hcont, hndiff⟩ := continuousOn_and_not_differentiableWithinAt hK hO hI hsuo
  exact ⟨f, I, γ, α, δ, hK, hO, hI, hsuo, huo, hmono, hcont, hndiff, hα, hδ, hδ_lo,
    rationalPointCount_isTheta_of_isStronglyUniformlyOscillatingOn hK hO hI hsuo hα hδ hδ_lo⟩

end Papers.arxiv_2609_16377
