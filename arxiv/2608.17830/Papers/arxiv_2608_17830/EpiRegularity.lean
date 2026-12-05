module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.Meaningfulness
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Second-Order Growth, Directional Derivatives, and Epi-Regularity (Appendix A, Lemma A.1)

Formalization of the second-order growth condition, first- and
second-order directional derivatives, second-order epi-regularity (`MinMax.tex:2156-2177`), and
Lemma A.1 (`\label{Lem:SufficientCond}`, Bonnans–Shapiro) from Appendix A of Stefano Cipolla,
Oliver Stein, and Alain Zemkoho, *A single loop method for quadratic minmax optimization*
(`arXiv:2608.17830`):

- **Second-order growth**: `HasSecondOrderGrowthOn`, `HasRealSecondOrderGrowthOn`,
  `hasSecondOrderGrowthOn_coe_iff`, and
  `QuadraticMinMaxProblem.isStrictLocalOptimal_of_hasRealSecondOrderGrowthOn`.
- **Directional derivatives & second-order epi-regularity**: `HasDirectionalDerivAt`,
  `directionalDeriv`, `HasSecondOrderDirectionalDerivAt`, `secondOrderDirectionalDeriv`,
  `secondOrderDirectionalDeriv_of_contDiffAt`, `IsSecondOrderEpiRegularAt`,
  `IsSecondOrderEpiRegular`, `IsSecondOrderEpiRegularAt.congr_of_eventuallyEq`,
  `isSecondOrderEpiRegularAt_max`, `isSecondOrderEpiRegularAt_finset_sup'`, and
  `isSecondOrderEpiRegularAt_affine`.
- **Lemma A.1 (`Lem:SufficientCond`)**: `hasSecondOrderGrowthOn_of_epiRegular`.

## Formalization Notes

None (fixes the typographical scaling `t w(t) → 0`, missing `d`, and `o(t)` in
`MinMax.tex:2173-2175` to the standard Hadamard/epi-regularity scaling `t⁻¹ • path t → 0` and
`o(t²)` needed for Lemma A.1).
-/

@[expose] public section

open Matrix Set Filter
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2608_17830

/-! ### 1. Second-Order Growth Condition (`eq:SecondOrderGrowth`) -/

section SecondOrderGrowth

/-- Second-order growth condition (`eq:SecondOrderGrowth`) at `xBar ∈ C` for an `EReal`-valued
objective `ψ`: `ψ xBar = v₀` is finite and `v₀ + α * ‖x - xBar‖ ^ 2 ≤ ψ x` on `C` near `xBar`. -/
def HasSecondOrderGrowthOn {n : ℕ} (ψ : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (xBar : Fin n → ℝ) : Prop :=
  xBar ∈ C ∧ ∃ v₀ : ℝ, ψ xBar = (v₀ : EReal) ∧
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ x in 𝓝 xBar, x ∈ C → ((v₀ + α * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ ψ x

theorem hasSecondOrderGrowthOn_iff {n : ℕ} {ψ : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    {xBar : Fin n → ℝ} :
    HasSecondOrderGrowthOn ψ C xBar ↔ xBar ∈ C ∧ ∃ v₀ : ℝ, ψ xBar = (v₀ : EReal) ∧
      ∃ α : ℝ, 0 < α ∧ ∀ᶠ x in 𝓝 xBar, x ∈ C → ((v₀ + α * ‖x - xBar‖ ^ 2 : ℝ) : EReal) ≤ ψ x :=
  Iff.rfl

/-- Real-valued specialization of the second-order growth condition (`eq:SecondOrderGrowth`). -/
def HasRealSecondOrderGrowthOn {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (C : Set (Fin n → ℝ))
    (xBar : Fin n → ℝ) : Prop :=
  xBar ∈ C ∧ ∃ α : ℝ, 0 < α ∧ ∀ᶠ x in 𝓝 xBar, x ∈ C → φ xBar + α * ‖x - xBar‖ ^ 2 ≤ φ x

theorem hasRealSecondOrderGrowthOn_iff {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {C : Set (Fin n → ℝ)}
    {xBar : Fin n → ℝ} :
    HasRealSecondOrderGrowthOn φ C xBar ↔
      xBar ∈ C ∧ ∃ α : ℝ, 0 < α ∧ ∀ᶠ x in 𝓝 xBar, x ∈ C → φ xBar + α * ‖x - xBar‖ ^ 2 ≤ φ x :=
  Iff.rfl

@[simp]
theorem hasSecondOrderGrowthOn_coe_iff {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {C : Set (Fin n → ℝ)}
    {xBar : Fin n → ℝ} :
    HasSecondOrderGrowthOn (fun x ↦ (φ x : EReal)) C xBar ↔
      HasRealSecondOrderGrowthOn φ C xBar := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v₀, hv₀, α, hα, hg⟩
    obtain rfl := EReal.coe_eq_coe_iff.mp hv₀
    exact ⟨α, hα, hg.mono fun x hx hxC ↦ EReal.coe_le_coe_iff.mp (hx hxC)⟩
  · rintro ⟨α, hα, hg⟩
    exact ⟨φ xBar, rfl, α, hα, hg.mono fun x hx hxC ↦ EReal.coe_le_coe_iff.mpr (hx hxC)⟩

/-- Second-order growth of `P.optimalValue` on `P.outerSet` at `xBar` implies strict local
optimality (`MinMax.tex:2156-2159`). -/
theorem QuadraticMinMaxProblem.isStrictLocalOptimal_of_hasRealSecondOrderGrowthOn
    {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q) {xBar : Fin n → ℝ}
    (hgrow : HasRealSecondOrderGrowthOn P.optimalValue P.outerSet xBar) :
    P.IsStrictLocalOptimal xBar :=
  let ⟨hx, _, hα, hg⟩ := hgrow
  Optimization.isStrictLocalMinOn_of_quadratic_growth hx hα hg

end SecondOrderGrowth

/-! ### 2. Directional Derivatives and Second-Order Epi-Regularity -/

section DirectionalDerivatives

/-- First-order directional derivative relation `ψ'(xBar; d) = v₁` at `ψ xBar = v₀` along
`𝓝[>] (0 : ℝ)` (`MinMax.tex:2163-2166`). -/
def HasDirectionalDerivAt {n : ℕ} (ψ : (Fin n → ℝ) → EReal) (xBar d : Fin n → ℝ)
    (v₀ v₁ : ℝ) : Prop :=
  ψ xBar = (v₀ : EReal) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
    ((v₀ + t * (v₁ - ε) : ℝ) : EReal) ≤ ψ (xBar + t • d) ∧
      ψ (xBar + t • d) ≤ ((v₀ + t * (v₁ + ε) : ℝ) : EReal)

theorem HasDirectionalDerivAt.eq {n : ℕ} {ψ : (Fin n → ℝ) → EReal} {xBar d : Fin n → ℝ}
    {v₀ v₀' v₁ v₁' : ℝ} (h₁ : HasDirectionalDerivAt ψ xBar d v₀ v₁)
    (h₂ : HasDirectionalDerivAt ψ xBar d v₀' v₁') : v₀ = v₀' ∧ v₁ = v₁' := by
  obtain rfl : v₀ = v₀' := EReal.coe_eq_coe_iff.mp (h₁.1.symm.trans h₂.1)
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hpos : 0 < |v₁ - v₁'| / 4 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨t, h1t, h2t, ht0⟩ :=
    ((h₁.2 _ hpos).and ((h₂.2 _ hpos).and self_mem_nhdsWithin)).exists
  have hle1 := EReal.coe_le_coe_iff.mp (h1t.1.trans h2t.2)
  have hle2 := EReal.coe_le_coe_iff.mp (h2t.1.trans h1t.2)
  have htpos : (0 : ℝ) < t := ht0
  have hdiff1 : t * (|v₁ - v₁'| / 2 - (v₁ - v₁')) =
      (v₀ + t * (v₁' + |v₁ - v₁'| / 4)) - (v₀ + t * (v₁ - |v₁ - v₁'| / 4)) := by ring
  have hdiff2 : t * (|v₁ - v₁'| / 2 + (v₁ - v₁')) =
      (v₀ + t * (v₁ + |v₁ - v₁'| / 4)) - (v₀ + t * (v₁' - |v₁ - v₁'| / 4)) := by ring
  have ha1 : 0 ≤ |v₁ - v₁'| / 2 - (v₁ - v₁') :=
    (mul_nonneg_iff_of_pos_left htpos).mp (by linarith)
  have ha2 : 0 ≤ |v₁ - v₁'| / 2 + (v₁ - v₁') :=
    (mul_nonneg_iff_of_pos_left htpos).mp (by linarith)
  have hzero : |v₁ - v₁'| = 0 := by rcases abs_choice (v₁ - v₁') with h | h <;> linarith
  exact hne (sub_eq_zero.mp (abs_eq_zero.mp hzero))

/-- Equivalence between `HasDirectionalDerivAt` for a real-valued function and the standard
difference-quotient limit `lim_{t ↓ 0} (g(xBar + t • d) - g(xBar)) / t = v₁`. -/
theorem hasDirectionalDerivAt_coe_iff_tendsto {n : ℕ} {g : (Fin n → ℝ) → ℝ} {xBar d : Fin n → ℝ}
    {v₁ : ℝ} :
    HasDirectionalDerivAt (fun x ↦ (g x : EReal)) xBar d (g xBar) v₁ ↔
      Tendsto (fun t : ℝ ↦ (g (xBar + t • d) - g xBar) / t) (𝓝[>] (0 : ℝ)) (𝓝 v₁) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  refine ⟨fun ⟨_, h⟩ ε hε ↦ ?_, fun h ↦ ⟨rfl, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (h (ε / 2) (half_pos hε))
    refine ⟨δ, hδ, fun {t} ht hdist ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hball ⟨hdist, ht⟩
    rw [EReal.coe_le_coe_iff] at hlo hhi
    have htpos : (0 : ℝ) < t := ht
    have hsub : (g (xBar + t • d) - g xBar) / t - v₁ =
        (g (xBar + t • d) - g xBar - t * v₁) / t := by field_simp [htpos.ne']
    rw [Real.dist_eq, abs_lt, hsub, lt_div_iff₀ htpos, div_lt_iff₀ htpos]
    exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine Metric.nhdsWithin_basis_ball.eventually_iff.mpr ⟨δ, hδ, fun {t} ⟨hdist, ht⟩ ↦ ?_⟩
    have hlt := hball ht hdist; have htpos : (0 : ℝ) < t := ht
    have hsub : (g (xBar + t • d) - g xBar) / t - v₁ =
        (g (xBar + t • d) - g xBar - t * v₁) / t := by field_simp [htpos.ne']
    rw [Real.dist_eq, abs_lt, hsub, lt_div_iff₀ htpos, div_lt_iff₀ htpos] at hlt
    exact ⟨EReal.coe_le_coe_iff.mpr (by nlinarith), EReal.coe_le_coe_iff.mpr (by nlinarith)⟩

/-- First-order directional derivative `ψ'(xBar; d)` (`MinMax.tex:2165`). -/
noncomputable def directionalDeriv {n : ℕ} (ψ : (Fin n → ℝ) → EReal) (xBar d : Fin n → ℝ) : ℝ :=
  Classical.epsilon fun v₁ : ℝ ↦ ∃ v₀ : ℝ, HasDirectionalDerivAt ψ xBar d v₀ v₁

theorem HasDirectionalDerivAt.directionalDeriv_eq {n : ℕ} {ψ : (Fin n → ℝ) → EReal}
    {xBar d : Fin n → ℝ} {v₀ v₁ : ℝ} (h : HasDirectionalDerivAt ψ xBar d v₀ v₁) :
    directionalDeriv ψ xBar d = v₁ := by
  obtain ⟨_, h'⟩ := Classical.epsilon_spec (p := fun v₁' : ℝ ↦
    ∃ v₀' : ℝ, HasDirectionalDerivAt ψ xBar d v₀' v₁') ⟨v₁, v₀, h⟩
  exact (h'.eq h).2

/-- Second-order directional derivative relation `ψ''(xBar; d, w) = v₂` at `ψ xBar = v₀` with
`ψ'(xBar; d) = v₁` along `𝓝[>] (0 : ℝ)` (`MinMax.tex:2167-2170`). -/
def HasSecondOrderDirectionalDerivAt {n : ℕ} (ψ : (Fin n → ℝ) → EReal) (xBar d w : Fin n → ℝ)
    (v₀ v₁ v₂ : ℝ) : Prop :=
  HasDirectionalDerivAt ψ xBar d v₀ v₁ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
    ((v₀ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * (v₂ - ε) : ℝ) : EReal) ≤
      ψ (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w) ∧
    ψ (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w) ≤
      ((v₀ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * (v₂ + ε) : ℝ) : EReal)

theorem HasSecondOrderDirectionalDerivAt.eq {n : ℕ} {ψ : (Fin n → ℝ) → EReal}
    {xBar d w : Fin n → ℝ} {v₀ v₀' v₁ v₁' v₂ v₂' : ℝ}
    (h₁ : HasSecondOrderDirectionalDerivAt ψ xBar d w v₀ v₁ v₂)
    (h₂ : HasSecondOrderDirectionalDerivAt ψ xBar d w v₀' v₁' v₂') :
    v₀ = v₀' ∧ v₁ = v₁' ∧ v₂ = v₂' := by
  obtain ⟨rfl, rfl⟩ := h₁.1.eq h₂.1
  refine ⟨rfl, rfl, ?_⟩
  by_contra hne
  have hpos : 0 < |v₂ - v₂'| / 4 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨t, h1t, h2t, ht0⟩ :=
    ((h₁.2 _ hpos).and ((h₂.2 _ hpos).and self_mem_nhdsWithin)).exists
  have hle1 := EReal.coe_le_coe_iff.mp (h1t.1.trans h2t.2)
  have hle2 := EReal.coe_le_coe_iff.mp (h2t.1.trans h1t.2)
  have ht2 : (0 : ℝ) < (1 / 2 : ℝ) * t ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos ht0)
  have hdiff1 : (1 / 2 : ℝ) * t ^ 2 * (|v₂ - v₂'| / 2 - (v₂ - v₂')) =
      (v₀ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * (v₂' + |v₂ - v₂'| / 4)) -
        (v₀ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * (v₂ - |v₂ - v₂'| / 4)) := by ring
  have hdiff2 : (1 / 2 : ℝ) * t ^ 2 * (|v₂ - v₂'| / 2 + (v₂ - v₂')) =
      (v₀ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * (v₂ + |v₂ - v₂'| / 4)) -
        (v₀ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * (v₂' - |v₂ - v₂'| / 4)) := by ring
  have ha1 : 0 ≤ |v₂ - v₂'| / 2 - (v₂ - v₂') :=
    (mul_nonneg_iff_of_pos_left ht2).mp (by linarith)
  have ha2 : 0 ≤ |v₂ - v₂'| / 2 + (v₂ - v₂') :=
    (mul_nonneg_iff_of_pos_left ht2).mp (by linarith)
  have hzero : |v₂ - v₂'| = 0 := by rcases abs_choice (v₂ - v₂') with h | h <;> linarith
  exact hne (sub_eq_zero.mp (abs_eq_zero.mp hzero))

/-- Equivalence between `HasSecondOrderDirectionalDerivAt` for a real-valued function and the
limit `lim_{t ↓ 0} (g(xBar + t • d + (1/2) t^2 • w) - g(xBar) - t v₁) / ((1/2) t^2) = v₂`. -/
theorem hasSecondOrderDirectionalDerivAt_coe_iff_tendsto {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {xBar d w : Fin n → ℝ} {v₁ v₂ : ℝ} :
    HasSecondOrderDirectionalDerivAt (fun x ↦ (g x : EReal)) xBar d w (g xBar) v₁ v₂ ↔
      HasDirectionalDerivAt (fun x ↦ (g x : EReal)) xBar d (g xBar) v₁ ∧
      Tendsto (fun t : ℝ ↦ (g (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w) - g xBar - t * v₁) /
        ((1 / 2 : ℝ) * t ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 v₂) := by
  refine and_congr_right fun _ ↦ ?_
  rw [Metric.tendsto_nhdsWithin_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (h (ε / 2) (half_pos hε))
    refine ⟨δ, hδ, fun {t} ht hdist ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hball ⟨hdist, ht⟩
    rw [EReal.coe_le_coe_iff] at hlo hhi
    have ht2 : (0 : ℝ) < (1 / 2 : ℝ) * t ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos ht)
    set val := g (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w)
    have hsub : (val - g xBar - t * v₁) / ((1 / 2 : ℝ) * t ^ 2) - v₂ =
        (val - g xBar - t * v₁ - (1 / 2 : ℝ) * t ^ 2 * v₂) / ((1 / 2 : ℝ) * t ^ 2) := by
      field_simp [ht2.ne', ht.ne']
    rw [Real.dist_eq, abs_lt, hsub, lt_div_iff₀ ht2, div_lt_iff₀ ht2]
    exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine Metric.nhdsWithin_basis_ball.eventually_iff.mpr ⟨δ, hδ, fun {t} ⟨hdist, ht⟩ ↦ ?_⟩
    have hlt := hball ht hdist
    have ht2 : (0 : ℝ) < (1 / 2 : ℝ) * t ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos ht)
    set val := g (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w)
    have hsub : (val - g xBar - t * v₁) / ((1 / 2 : ℝ) * t ^ 2) - v₂ =
        (val - g xBar - t * v₁ - (1 / 2 : ℝ) * t ^ 2 * v₂) / ((1 / 2 : ℝ) * t ^ 2) := by
      field_simp [ht2.ne', ht.ne']
    rw [Real.dist_eq, abs_lt, hsub, lt_div_iff₀ ht2, div_lt_iff₀ ht2] at hlt
    exact ⟨EReal.coe_le_coe_iff.mpr (by nlinarith), EReal.coe_le_coe_iff.mpr (by nlinarith)⟩

/-- Second-order directional derivative `ψ''(xBar; d, w)` (`MinMax.tex:2169`). -/
noncomputable def secondOrderDirectionalDeriv {n : ℕ} (ψ : (Fin n → ℝ) → EReal)
    (xBar d w : Fin n → ℝ) : ℝ :=
  Classical.epsilon fun v₂ : ℝ ↦
    ∃ v₀ v₁ : ℝ, HasSecondOrderDirectionalDerivAt ψ xBar d w v₀ v₁ v₂

theorem HasSecondOrderDirectionalDerivAt.secondOrderDirectionalDeriv_eq {n : ℕ}
    {ψ : (Fin n → ℝ) → EReal} {xBar d w : Fin n → ℝ} {v₀ v₁ v₂ : ℝ}
    (h : HasSecondOrderDirectionalDerivAt ψ xBar d w v₀ v₁ v₂) :
    secondOrderDirectionalDeriv ψ xBar d w = v₂ := by
  obtain ⟨_, _, h'⟩ := Classical.epsilon_spec (p := fun v₂' : ℝ ↦
    ∃ v₀' v₁' : ℝ, HasSecondOrderDirectionalDerivAt ψ xBar d w v₀' v₁' v₂') ⟨v₂, v₀, v₁, h⟩
  exact (h'.eq h).2.2

private lemma second_order_taylor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x : E} (hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z)
    (hdiff2 : DifferentiableAt ℝ (fderiv ℝ h) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |h y - h x - fderiv ℝ h x (y - x) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hdiff2.hasFDerivAt.isLittleO hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  let v := y - x; let H := fderiv ℝ (fderiv ℝ h) x
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ h (x + t • v) - h x - t * fderiv ℝ h x v - (t ^ 2 / 2) * H v v
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ h (x + t • v) - fderiv ℝ h x - H (t • v)) v
  have hdt : ∀ {t r : ℝ}, 0 ≤ t → t ≤ 1 → min r₁ r₂ ≤ r → dist (x + t • v) x < r := by
    intro t r h0 h1 hr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ h x v) (fderiv ℝ h x v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ h x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2 using 1
      · ext s; ring
      · ring
    exact ((((hb₁ (hdt ht.1 ht.2 (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t hline).sub_const
      (h x)).fun_sub hlin).fun_sub (hsq.mul_const (H v v)) |>.congr_deriv (by simp [φ', map_smul])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 - φ 0 = h y - h x - fderiv ℝ h x v - (1 / 2 : ℝ) * H v v := by simp [φ, v]
  rw [sub_zero, div_one, hφ1] at hslope
  have hbd : ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ ≤ ε * ‖c • v‖ := by
    simpa only [add_sub_cancel_left] using hb₂ (hdt hc.1.le hc.2.le (min_le_right _ _))
  have hcv : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2.le
  rw [← hslope, ← Real.norm_eq_abs]
  calc ‖φ' c‖
      ≤ ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε * ‖c • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
    _ ≤ (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv hε.le) (norm_nonneg v)
    _ = ε * ‖v‖ ^ 2 := by ring

/-- Second-order directional derivative formula for a $C^2$ function (`MinMax.tex:2171`):
`ψ''(xBar; d, w) = (∇ψ(xBar))ᵀ w + dᵀ (∇²ψ(xBar)) d`. -/
theorem secondOrderDirectionalDeriv_of_contDiffAt {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xBar d w : Fin n → ℝ}
    (hg : ContDiffAt ℝ 2 g (WithLp.toLp 2 xBar)) :
    HasSecondOrderDirectionalDerivAt (fun x ↦ (g (WithLp.toLp 2 x) : EReal)) xBar d w
      (g (WithLp.toLp 2 xBar))
      ((∇ g (WithLp.toLp 2 xBar)).ofLp ⬝ᵥ d)
      ((∇ g (WithLp.toLp 2 xBar)).ofLp ⬝ᵥ w +
        d ⬝ᵥ (Optimization.hessianMatrix g (WithLp.toLp 2 xBar) *ᵥ d)) := by
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 xBar
  let dE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 d
  let wE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have hgrad_apply : ∀ v : Fin n → ℝ,
      fderiv ℝ g xE (WithLp.toLp 2 v) = (∇ g xE).ofLp ⬝ᵥ v := fun v ↦ by
    have hi : inner ℝ (∇ g xE) (WithLp.toLp 2 v) = fderiv ℝ g xE (WithLp.toLp 2 v) := by
      change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ g xE)
        (WithLp.toLp 2 v) = fderiv ℝ g xE (WithLp.toLp 2 v)
      simp [gradient]
    rw [← hi, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hdiff1 : DifferentiableAt ℝ g xE := hg.differentiableAt (by norm_num)
  have hdiff_ev : ∀ᶠ z in 𝓝 xE, DifferentiableAt ℝ g z :=
    (hg.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ g) xE :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1 : HasDirectionalDerivAt (fun x ↦ (g (WithLp.toLp 2 x) : EReal)) xBar d
      (g xE) ((∇ g xE).ofLp ⬝ᵥ d) := by
    refine ⟨rfl, fun ε hε ↦ ?_⟩
    have ho := Asymptotics.isLittleO_iff.mp hdiff1.hasFDerivAt.isLittleO
    by_cases hd0 : dE = 0
    · have hd0' : d = 0 := funext fun i ↦ congrFun (congrArg WithLp.ofLp hd0) i
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      simp only [hd0', smul_zero, add_zero, dotProduct_zero, EReal.coe_le_coe_iff]
      have htpos : (0 : ℝ) < t := ht; exact ⟨by nlinarith, by nlinarith⟩
    · have hdnorm : 0 < ‖dE‖ := norm_pos_iff.mpr hd0
      have htend : Tendsto (fun t : ℝ ↦ xE + t • dE) (𝓝[>] (0 : ℝ)) (𝓝 xE) := by
        have hc : Continuous fun t : ℝ ↦ xE + t • dE :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [htend.eventually (ho (div_pos hε hdnorm)),
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
      have hlp : WithLp.toLp 2 (xBar + t • d) = xE + t • dE := by ext i; rfl
      rw [← hlp] at ht
      rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      rw [hlp, add_sub_cancel_left, map_smul, hgrad_apply d, smul_eq_mul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_le] at ht
      have hmul : ε / ‖dE‖ * (t * ‖dE‖) = ε * t := by field_simp [hdnorm.ne']
      rw [hmul] at ht; rw [hlp]; exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨hd1, fun ε hε ↦ ?_⟩
  let C : ℝ := ‖dE‖ + ‖wE‖ + 1
  have hC : 0 < C := by positivity
  let H := fderiv ℝ (fderiv ℝ g) xE
  have hM : ∀ u v : EuclideanSpace ℝ (Fin n), |H u v| ≤ ‖H‖ * ‖u‖ * ‖v‖ := fun u v ↦ by
    calc |H u v| = ‖H u v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖H u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
  let R : ℝ := ‖H‖ * (‖dE‖ * ‖wE‖ + ‖wE‖ ^ 2) + 1
  have hR : 0 < R := by positivity
  have htend : Tendsto (fun t : ℝ ↦ xE + t • dE + ((1 / 2 : ℝ) * t ^ 2) • wE)
      (𝓝[>] (0 : ℝ)) (𝓝 xE) := by
    have hc : Continuous (fun t : ℝ ↦ xE + t • dE + ((1 / 2 : ℝ) * t ^ 2) • wE) :=
      (continuous_const.add (continuous_id.smul continuous_const)).add
        ((continuous_const.mul (continuous_id.pow 2)).smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually (second_order_taylor_bound hdiff_ev hdiff2
      (div_pos hε (by positivity : (0 : ℝ) < 4 * C ^ 2))),
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one (div_pos hε (by positivity : 0 < 4 * R)))),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hT htlt ht0
  have ht0' : 0 < t := ht0
  have ht1 : t < 1 := lt_of_lt_of_le htlt (min_le_left _ _)
  have htR : t < ε / (4 * R) := lt_of_lt_of_le htlt (min_le_right _ _)
  have hlp : WithLp.toLp 2 (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w) =
      xE + t • dE + ((1 / 2 : ℝ) * t ^ 2) • wE := by ext i; rfl
  rw [hlp, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  let v : EuclideanSpace ℝ (Fin n) := t • dE + ((1 / 2 : ℝ) * t ^ 2) • wE
  have hadd : xE + t • dE + ((1 / 2 : ℝ) * t ^ 2) • wE = xE + v := by simp only [v, add_assoc]
  rw [hadd, add_sub_cancel_left, abs_le] at hT
  have hv_norm : ‖v‖ ≤ C * t := by
    calc ‖v‖ ≤ ‖t • dE‖ + ‖((1 / 2 : ℝ) * t ^ 2) • wE‖ := norm_add_le _ _
      _ = t * ‖dE‖ + ((1 / 2 : ℝ) * t ^ 2) * ‖wE‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0',
          abs_of_pos (mul_pos (by norm_num) (sq_pos_of_pos ht0'))]
      _ ≤ t * ‖dE‖ + t * ‖wE‖ := by
        have : (1 / 2 : ℝ) * t ^ 2 ≤ t := by nlinarith only [ht0', ht1]
        nlinarith only [this, norm_nonneg wE]
      _ ≤ C * t := by dsimp only [C]; nlinarith only [norm_nonneg dE, norm_nonneg wE, ht0']
  have hrem1 : (ε / (4 * C ^ 2)) * ‖v‖ ^ 2 ≤ (ε / 4) * t ^ 2 := by
    have hvsq : ‖v‖ ^ 2 ≤ (C * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
    have h1 : (ε / (4 * C ^ 2)) * (C * t) ^ 2 = (ε / 4) * t ^ 2 := by field_simp [hC.ne']
    nlinarith only [hvsq, h1, div_nonneg hε.le (by positivity : (0 : ℝ) ≤ 4 * C ^ 2)]
  have hH_expand : H v v = t ^ 2 * H dE dE +
      t ^ 3 * ((1 / 2 : ℝ) * H dE wE + (1 / 2 : ℝ) * H wE dE) +
      t ^ 4 * ((1 / 4 : ℝ) * H wE wE) := by
    dsimp only [v]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  have hH_tail : |t ^ 3 * ((1 / 2 : ℝ) * H dE wE + (1 / 2 : ℝ) * H wE dE) +
      t ^ 4 * ((1 / 4 : ℝ) * H wE wE)| ≤ (ε / 2) * t ^ 2 := by
    have h1 := abs_le.mp (hM dE wE)
    have h2 := abs_le.mp (hM wE dE)
    have h3 := abs_le.mp (hM wE wE)
    have hcoeff : |(1 / 2 : ℝ) * H dE wE + (1 / 2 : ℝ) * H wE dE +
        t * ((1 / 4 : ℝ) * H wE wE)| ≤ R := by
      dsimp only [R]; rw [abs_le]
      constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
        norm_nonneg dE, norm_nonneg wE, ht0', ht1]
    have hfac : t ^ 3 * ((1 / 2 : ℝ) * H dE wE + (1 / 2 : ℝ) * H wE dE) +
        t ^ 4 * ((1 / 4 : ℝ) * H wE wE) =
        t ^ 2 * (t * ((1 / 2 : ℝ) * H dE wE + (1 / 2 : ℝ) * H wE dE +
          t * ((1 / 4 : ℝ) * H wE wE))) := by ring
    rw [hfac]
    have htR' : t * R < ε / 4 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)).mp htR; linarith only [this]
    have hlin : t * |(1 / 2 : ℝ) * H dE wE + (1 / 2 : ℝ) * H wE dE +
        t * ((1 / 4 : ℝ) * H wE wE)| ≤ t * R :=
      mul_le_mul_of_nonneg_left hcoeff ht0'.le
    calc |t ^ 2 * (t * ((1 / 2 : ℝ) * H dE wE + (1 / 2 : ℝ) * H wE dE +
            t * ((1 / 4 : ℝ) * H wE wE)))|
        = t ^ 2 * (t * |(1 / 2 : ℝ) * H dE wE + (1 / 2 : ℝ) * H wE dE +
            t * ((1 / 4 : ℝ) * H wE wE)|) := by
          rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos ht0'), abs_of_pos ht0']
      _ ≤ t ^ 2 * (t * R) := mul_le_mul_of_nonneg_left hlin (sq_nonneg t)
      _ ≤ t ^ 2 * (ε / 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
      _ = (ε / 2) * t ^ 2 := mul_comm _ _
  rw [abs_le] at hH_tail
  have hf1 : fderiv ℝ g xE v = t * ((∇ g xE).ofLp ⬝ᵥ d) +
      (1 / 2 : ℝ) * t ^ 2 * ((∇ g xE).ofLp ⬝ᵥ w) := by
    dsimp only [v]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hgrad_apply d, hgrad_apply w]
  have hH_dd : H dE dE = d ⬝ᵥ (Optimization.hessianMatrix g xE *ᵥ d) :=
    Optimization.fderiv_fderiv_eq_dotProduct_mulVec g xE dE dE
  have hH_v : (1 / 2 : ℝ) * H v v =
      (1 / 2 : ℝ) * t ^ 2 * (d ⬝ᵥ (Optimization.hessianMatrix g xE *ᵥ d)) +
      (1 / 2 : ℝ) * (t ^ 3 * ((1 / 2 : ℝ) * H dE wE + (1 / 2 : ℝ) * H wE dE) +
        t ^ 4 * ((1 / 4 : ℝ) * H wE wE)) := by
    rw [hH_expand, hH_dd]; ring
  have hrem_lo : -((ε / 4) * t ^ 2) ≤ -((ε / (4 * C ^ 2)) * ‖v‖ ^ 2) := neg_le_neg hrem1
  have hquarter : (ε / 4) * t ^ 2 + (1 / 2 : ℝ) * ((ε / 2) * t ^ 2) = (ε / 2) * t ^ 2 := by ring
  have hgx : g (xE + t • dE + ((1 / 2 : ℝ) * t ^ 2) • wE) = g (xE + v) := congrArg g hadd
  have hHv : fderiv ℝ (fderiv ℝ g) xE v v = H v v := rfl
  rw [hHv] at hT
  have hxE : xE = WithLp.toLp 2 xBar := rfl
  have hring1 : (1 / 2 : ℝ) * t ^ 2 * ((∇ g xE).ofLp ⬝ᵥ w +
      d ⬝ᵥ (Optimization.hessianMatrix g xE *ᵥ d) - ε) =
      (1 / 2 : ℝ) * t ^ 2 * ((∇ g xE).ofLp ⬝ᵥ w) +
      (1 / 2 : ℝ) * t ^ 2 * (d ⬝ᵥ (Optimization.hessianMatrix g xE *ᵥ d)) -
      (ε / 2) * t ^ 2 := by ring
  have hring2 : (1 / 2 : ℝ) * t ^ 2 * ((∇ g xE).ofLp ⬝ᵥ w +
      d ⬝ᵥ (Optimization.hessianMatrix g xE *ᵥ d) + ε) =
      (1 / 2 : ℝ) * t ^ 2 * ((∇ g xE).ofLp ⬝ᵥ w) +
      (1 / 2 : ℝ) * t ^ 2 * (d ⬝ᵥ (Optimization.hessianMatrix g xE *ᵥ d)) +
      (ε / 2) * t ^ 2 := by ring
  rw [hgx, ← hxE]
  constructor <;>
    linarith only [hT.1, hT.2, hf1, hH_v, hrem1, hrem_lo, hH_tail.1, hH_tail.2,
      hring1, hring2, hquarter]

/-- Second-order epi-regularity of `ψ : (Fin n → ℝ) → EReal` at `xBar` in direction `d`
(`MinMax.tex:2173-2177`, using the valid path scaling `t⁻¹ • w(t) → 0` as `t ↓ 0` for
`xBar + t • d + (1 / 2) • w(t)` with `o(t²)` remainder and first-order Hadamard lower bound). -/
def IsSecondOrderEpiRegularAt {n : ℕ} (ψ : (Fin n → ℝ) → EReal) (xBar d : Fin n → ℝ) : Prop :=
  ∃ v₀ v₁ : ℝ, HasDirectionalDerivAt ψ xBar d v₀ v₁ ∧
    (∀ w : Fin n → ℝ, ∃ v₂ : ℝ, HasSecondOrderDirectionalDerivAt ψ xBar d w v₀ v₁ v₂) ∧
    ∀ path : ℝ → Fin n → ℝ,
      Tendsto (fun t : ℝ ↦ t⁻¹ • path t) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ((v₀ + t * v₁ - ε * t : ℝ) : EReal) ≤ ψ (xBar + t • d + (1 / 2 : ℝ) • path t)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ((v₀ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 *
          secondOrderDirectionalDeriv ψ xBar d ((t ^ 2)⁻¹ • path t) - ε * t ^ 2 : ℝ) : EReal) ≤
          ψ (xBar + t • d + (1 / 2 : ℝ) • path t))

/-- Second-order epi-regularity of `ψ` at `xBar` in every direction `d ∈ ℝⁿ`. -/
theorem isSecondOrderEpiRegularAt_iff {n : ℕ} {ψ : (Fin n → ℝ) → EReal} {xBar d : Fin n → ℝ} :
    IsSecondOrderEpiRegularAt ψ xBar d ↔
      ∃ v₀ v₁ : ℝ, HasDirectionalDerivAt ψ xBar d v₀ v₁ ∧
        (∀ w : Fin n → ℝ, ∃ v₂ : ℝ, HasSecondOrderDirectionalDerivAt ψ xBar d w v₀ v₁ v₂) ∧
        ∀ path : ℝ → Fin n → ℝ,
          Tendsto (fun t : ℝ ↦ t⁻¹ • path t) (𝓝[>] (0 : ℝ)) (𝓝 0) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            ((v₀ + t * v₁ - ε * t : ℝ) : EReal) ≤ ψ (xBar + t • d + (1 / 2 : ℝ) • path t)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            ((v₀ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 *
              secondOrderDirectionalDeriv ψ xBar d ((t ^ 2)⁻¹ • path t) - ε * t ^ 2 : ℝ) : EReal) ≤
              ψ (xBar + t • d + (1 / 2 : ℝ) • path t)) := Iff.rfl

/-- Second-order epi-regularity of `ψ` at `xBar` in every direction `d ∈ ℝⁿ`. -/
def IsSecondOrderEpiRegular {n : ℕ} (ψ : (Fin n → ℝ) → EReal) (xBar : Fin n → ℝ) : Prop :=
  ∀ d : Fin n → ℝ, IsSecondOrderEpiRegularAt ψ xBar d

theorem isSecondOrderEpiRegular_iff {n : ℕ} {ψ : (Fin n → ℝ) → EReal} {xBar : Fin n → ℝ} :
    IsSecondOrderEpiRegular ψ xBar ↔ ∀ d : Fin n → ℝ, IsSecondOrderEpiRegularAt ψ xBar d :=
  Iff.rfl

private lemma tendsto_ray1 {n : ℕ} (xBar d : Fin n → ℝ) :
    Tendsto (fun t : ℝ ↦ xBar + t • d) (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
  have hc : Continuous fun t : ℝ ↦ xBar + t • d :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_ray2 {n : ℕ} (xBar d w : Fin n → ℝ) :
    Tendsto (fun t : ℝ ↦ xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w) (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
  have hc : Continuous fun t : ℝ ↦ xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_const.mul (continuous_id.pow 2)).smul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_of_inv_smul {n : ℕ} {path : ℝ → Fin n → ℝ}
    (hpath : Tendsto (fun t : ℝ ↦ t⁻¹ • path t) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : path =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t • (t⁻¹ • path t) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht0
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  exact Tendsto.congr' h0.symm (by simpa using hid.smul hpath)

theorem IsSecondOrderEpiRegularAt.congr_of_eventuallyEq {n : ℕ}
    {ψ₁ ψ₂ : (Fin n → ℝ) → EReal} {xBar d : Fin n → ℝ}
    (h : IsSecondOrderEpiRegularAt ψ₁ xBar d) (heq : ψ₁ =ᶠ[𝓝 xBar] ψ₂) :
    IsSecondOrderEpiRegularAt ψ₂ xBar d := by
  obtain ⟨v₀, v₁, hd1, hd2, hepi⟩ := h
  have hval0 : ψ₂ xBar = (v₀ : EReal) := (heq.eq_of_nhds).symm.trans hd1.1
  have hd1' : HasDirectionalDerivAt ψ₂ xBar d v₀ v₁ := by
    refine ⟨hval0, fun ε hε ↦ ?_⟩
    filter_upwards [hd1.2 ε hε, (tendsto_ray1 xBar d).eventually heq] with t ⟨hl, hu⟩ ht
    exact ⟨hl.trans (le_of_eq ht), (le_of_eq ht.symm).trans hu⟩
  have hd2' : ∀ w : Fin n → ℝ, HasSecondOrderDirectionalDerivAt ψ₂ xBar d w v₀ v₁
      (secondOrderDirectionalDeriv ψ₁ xBar d w) := fun w ↦ by
    obtain ⟨v₂, hv₂⟩ := hd2 w; rw [hv₂.secondOrderDirectionalDeriv_eq]
    refine ⟨hd1', fun ε hε ↦ ?_⟩
    filter_upwards [hv₂.2 ε hε, (tendsto_ray2 xBar d w).eventually heq] with t ⟨hl, hu⟩ ht
    exact ⟨hl.trans (le_of_eq ht), (le_of_eq ht.symm).trans hu⟩
  refine ⟨v₀, v₁, hd1', fun w ↦ ⟨_, hd2' w⟩, fun path hpath ↦ ?_⟩
  obtain ⟨hep1, hep2⟩ := hepi path hpath
  have hpt : Tendsto (fun t : ℝ ↦ xBar + t • d + (1 / 2 : ℝ) • path t) (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
    have hc : Continuous fun p : ℝ × (Fin n → ℝ) ↦ xBar + p.1 • d + (1 / 2 : ℝ) • p.2 :=
      (continuous_const.add (continuous_fst.smul continuous_const)).add
        ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_snd)
    simpa only [Function.comp_def, zero_smul, add_zero, smul_zero] using
      (hc.tendsto (0, 0)).comp (hid.prodMk_nhds (tendsto_of_inv_smul hpath))
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hep1 ε hε, hpt.eventually heq] with t hl ht; exact hl.trans (le_of_eq ht)
  · filter_upwards [hep2 ε hε, hpt.eventually heq] with t hl ht
    rw [(hd2' ((t ^ 2)⁻¹ • path t)).secondOrderDirectionalDeriv_eq]; exact hl.trans (le_of_eq ht)

private lemma max_secondOrder_of_lt {n : ℕ} {ψ₁ ψ₂ : (Fin n → ℝ) → EReal}
    {xBar d w : Fin n → ℝ} {v₀ v₁ v₁' v₂ v₂' ε : ℝ} (hlt : v₁ < v₁')
    (hv₂ : HasSecondOrderDirectionalDerivAt ψ₁ xBar d w v₀ v₁ v₂)
    (hv₂' : HasSecondOrderDirectionalDerivAt ψ₂ xBar d w v₀ v₁' v₂') (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((v₀ + t * v₁' + (1 / 2 : ℝ) * t ^ 2 * (v₂' - ε) : ℝ) : EReal) ≤
        max (ψ₁ (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w))
          (ψ₂ (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w)) ∧
      max (ψ₁ (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w))
        (ψ₂ (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w)) ≤
        ((v₀ + t * v₁' + (1 / 2 : ℝ) * t ^ 2 * (v₂' + ε) : ℝ) : EReal) := by
  filter_upwards [hv₂.2 ε hε, hv₂'.2 ε hε,
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one (div_pos (by linarith : 0 < 2 * (v₁' - v₁))
      (by positivity : 0 < |v₂ - v₂'| + 2)))),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ⟨_, h1u⟩ ⟨h2l, h2u⟩ htlt ht0
  have htpos : 0 < t := ht0
  have ht1 : t < 1 := lt_of_lt_of_le htlt (min_le_left _ _)
  have hmul : t * (|v₂ - v₂'| + 2) < 2 * (v₁' - v₁) :=
    (lt_div_iff₀ (by positivity : 0 < |v₂ - v₂'| + 2)).mp (lt_of_lt_of_le htlt (min_le_right _ _))
  have hq : t ^ 2 * (v₂ - v₂') ≤ t ^ 2 * |v₂ - v₂'| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
  have hmul_t : t ^ 2 * (|v₂ - v₂'| + 2) < 2 * t * (v₁' - v₁) := by
    nlinarith only [htpos, hmul]
  have hdiff_eq : (v₀ + t * v₁' + (1 / 2 : ℝ) * t ^ 2 * (v₂' + ε)) -
      (v₀ + t * v₁ + (1 / 2 : ℝ) * t ^ 2 * (v₂ + ε)) =
      t * (v₁' - v₁) - (1 / 2 : ℝ) * t ^ 2 * (v₂ - v₂') := by ring
  exact ⟨h2l.trans (le_max_right _ _),
    max_le (h1u.trans (EReal.coe_le_coe_iff.mpr (by
      linarith only [hq, hmul_t, sq_nonneg t, hdiff_eq]))) h2u⟩

private lemma hasDirectionalDerivAt_max {n : ℕ} {ψ₁ ψ₂ : (Fin n → ℝ) → EReal}
    {xBar d : Fin n → ℝ} {v₀ v₁ v₁' : ℝ}
    (hd₁ : HasDirectionalDerivAt ψ₁ xBar d v₀ v₁)
    (hd₂ : HasDirectionalDerivAt ψ₂ xBar d v₀ v₁') :
    HasDirectionalDerivAt (fun x ↦ max (ψ₁ x) (ψ₂ x)) xBar d v₀ (max v₁ v₁') := by
  refine ⟨by simp [hd₁.1, hd₂.1], fun ε hε ↦ ?_⟩
  filter_upwards [hd₁.2 ε hε, hd₂.2 ε hε, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with
    t ⟨h1l, h1u⟩ ⟨h2l, h2u⟩ ht0
  have htpos : (0 : ℝ) < t := ht0
  refine ⟨?_, max_le ?_ ?_⟩
  · rcases le_total v₁ v₁' with hle | hle
    · rw [max_eq_right hle]; exact h2l.trans (le_max_right _ _)
    · rw [max_eq_left hle]; exact h1l.trans (le_max_left _ _)
  · exact h1u.trans (EReal.coe_le_coe_iff.mpr (by nlinarith [le_max_left v₁ v₁']))
  · exact h2u.trans (EReal.coe_le_coe_iff.mpr (by nlinarith [le_max_right v₁ v₁']))

/-- Pointwise maximum of two second-order epi-regular functions with equal value at `xBar` is
second-order epi-regular (`MinMax.tex:2350-2418`). -/
theorem isSecondOrderEpiRegularAt_max {n : ℕ} {ψ₁ ψ₂ : (Fin n → ℝ) → EReal}
    {xBar d : Fin n → ℝ} (h₁ : IsSecondOrderEpiRegularAt ψ₁ xBar d)
    (h₂ : IsSecondOrderEpiRegularAt ψ₂ xBar d) (heq : ψ₁ xBar = ψ₂ xBar) :
    IsSecondOrderEpiRegularAt (fun x ↦ max (ψ₁ x) (ψ₂ x)) xBar d := by
  obtain ⟨v₀, v₁, hd₁, h2₁, hepi₁⟩ := h₁; obtain ⟨v₀', v₁', hd₂, h2₂, hepi₂⟩ := h₂
  obtain rfl : v₀ = v₀' := EReal.coe_eq_coe_iff.mp (hd₁.1.symm.trans (heq.trans hd₂.1))
  have hd_max := hasDirectionalDerivAt_max hd₁ hd₂
  have h2_val : ∀ w : Fin n → ℝ,
      HasSecondOrderDirectionalDerivAt (fun x ↦ max (ψ₁ x) (ψ₂ x)) xBar d w v₀ (max v₁ v₁')
        (if v₁ < v₁' then secondOrderDirectionalDeriv ψ₂ xBar d w
         else if v₁' < v₁ then secondOrderDirectionalDeriv ψ₁ xBar d w
         else max (secondOrderDirectionalDeriv ψ₁ xBar d w)
           (secondOrderDirectionalDeriv ψ₂ xBar d w)) := by
    intro w
    obtain ⟨v₂, hv₂⟩ := h2₁ w; obtain ⟨v₂', hv₂'⟩ := h2₂ w
    rw [hv₂.secondOrderDirectionalDeriv_eq, hv₂'.secondOrderDirectionalDeriv_eq]
    refine ⟨hd_max, fun ε hε ↦ ?_⟩
    by_cases hlt : v₁ < v₁'
    · simp only [hlt, ↓reduceIte, max_eq_right hlt.le]; exact max_secondOrder_of_lt hlt hv₂ hv₂' hε
    · simp only [hlt, ↓reduceIte]
      by_cases hgt : v₁' < v₁
      · simp only [hgt, ↓reduceIte, max_eq_left hgt.le]
        exact (max_secondOrder_of_lt hgt hv₂' hv₂ hε).mono fun t ⟨hl, hu⟩ ↦
          ⟨hl.trans_eq (max_comm _ _), (max_comm _ _).trans_le hu⟩
      · simp only [hgt, ↓reduceIte]
        obtain rfl : v₁ = v₁' := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [max_self]
        filter_upwards [hv₂.2 ε hε, hv₂'.2 ε hε] with t ⟨h1l, h1u⟩ ⟨h2l, h2u⟩
        have ht2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * t ^ 2 := mul_nonneg (by norm_num) (sq_nonneg t)
        refine ⟨?_, max_le ?_ ?_⟩
        · rcases le_total v₂ v₂' with hle | hle
          · rw [max_eq_right hle]; exact h2l.trans (le_max_right _ _)
          · rw [max_eq_left hle]; exact h1l.trans (le_max_left _ _)
        · exact h1u.trans (EReal.coe_le_coe_iff.mpr (by nlinarith [le_max_left v₂ v₂']))
        · exact h2u.trans (EReal.coe_le_coe_iff.mpr (by nlinarith [le_max_right v₂ v₂']))
  refine ⟨v₀, max v₁ v₁', hd_max, fun w ↦ ⟨_, h2_val w⟩, fun path hpath ↦ ?_⟩
  obtain ⟨hep1_1, hep1_2⟩ := hepi₁ path hpath; obtain ⟨hep2_1, hep2_2⟩ := hepi₂ path hpath
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hep1_1 ε hε, hep2_1 ε hε] with t h1t h2t
    rcases le_total v₁ v₁' with hle | hle
    · rw [max_eq_right hle]; exact h2t.trans (le_max_right _ _)
    · rw [max_eq_left hle]; exact h1t.trans (le_max_left _ _)
  · filter_upwards [hep1_2 ε hε, hep2_2 ε hε] with t h1t h2t
    rw [(h2_val ((t ^ 2)⁻¹ • path t)).secondOrderDirectionalDeriv_eq]
    by_cases hlt : v₁ < v₁'
    · simp only [hlt, ↓reduceIte, max_eq_right hlt.le]; exact h2t.trans (le_max_right _ _)
    · simp only [hlt, ↓reduceIte]
      by_cases hgt : v₁' < v₁
      · simp only [hgt, ↓reduceIte, max_eq_left hgt.le]; exact h1t.trans (le_max_left _ _)
      · simp only [hgt, ↓reduceIte]
        obtain rfl : v₁ = v₁' := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [max_self]
        rcases le_total (secondOrderDirectionalDeriv ψ₁ xBar d ((t ^ 2)⁻¹ • path t))
            (secondOrderDirectionalDeriv ψ₂ xBar d ((t ^ 2)⁻¹ • path t)) with hle | hle
        · rw [max_eq_right hle]; exact h2t.trans (le_max_right _ _)
        · rw [max_eq_left hle]; exact h1t.trans (le_max_left _ _)

private lemma secondOrderDirectionalDeriv_le_of_le_eventually {n : ℕ}
    {f g : (Fin n → ℝ) → EReal} {xBar d w : Fin n → ℝ} {v₀ v₁ v₂f v₂g : ℝ}
    (hf : HasSecondOrderDirectionalDerivAt f xBar d w v₀ v₁ v₂f)
    (hg : HasSecondOrderDirectionalDerivAt g xBar d w v₀ v₁ v₂g)
    (hle : ∀ r : ℝ, 0 < r → f (xBar + r • d + ((1 / 2 : ℝ) * r ^ 2) • w) ≤
      g (xBar + r • d + ((1 / 2 : ℝ) * r ^ 2) • w)) :
    v₂f ≤ v₂g := by
  by_contra hgt; push Not at hgt
  obtain ⟨r, hrf, hrg, hr0⟩ :=
    ((hf.2 _ (div_pos (sub_pos.mpr hgt) (by norm_num : (0 : ℝ) < 4))).and
      ((hg.2 _ (div_pos (sub_pos.mpr hgt) (by norm_num : (0 : ℝ) < 4))).and
        self_mem_nhdsWithin)).exists
  have hreal := EReal.coe_le_coe_iff.mp (hrf.1.trans ((hle r hr0).trans hrg.2))
  have hsimp : (v₀ + r * v₁ + (1 / 2 : ℝ) * r ^ 2 * (v₂g + (v₂f - v₂g) / 4)) -
      (v₀ + r * v₁ + (1 / 2 : ℝ) * r ^ 2 * (v₂f - (v₂f - v₂g) / 4)) =
      -(r ^ 2 * (v₂f - v₂g) / 4) := by ring
  have hpos : 0 < r ^ 2 * (v₂f - v₂g) := mul_pos (sq_pos_of_pos hr0) (sub_pos.mpr hgt)
  linarith only [hreal, hsimp, hpos]

/-- Finite nonempty supremum of second-order epi-regular functions with equal value at `xBar` is
second-order epi-regular, with directional derivative equal to the supremum of component
directional derivatives and second-order lower bound over all first-order active components. -/
theorem isSecondOrderEpiRegularAt_finset_sup' {n : ℕ} {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → (Fin n → ℝ) → EReal} {xBar d : Fin n → ℝ}
    {v₀ : ℝ} (hval : ∀ i ∈ s, f i xBar = (v₀ : EReal))
    (hepi : ∀ i ∈ s, IsSecondOrderEpiRegularAt (f i) xBar d) :
    IsSecondOrderEpiRegularAt (fun x ↦ s.sup' hs (fun i ↦ f i x)) xBar d ∧
      HasDirectionalDerivAt (fun x ↦ s.sup' hs (fun i ↦ f i x)) xBar d v₀
        (s.sup' hs (fun i ↦ directionalDeriv (f i) xBar d)) ∧
      ∀ (i : ι) (_hi : i ∈ s) (w : Fin n → ℝ),
        directionalDeriv (f i) xBar d = s.sup' hs (fun j ↦ directionalDeriv (f j) xBar d) →
        secondOrderDirectionalDeriv (f i) xBar d w ≤
          secondOrderDirectionalDeriv (fun x ↦ s.sup' hs (fun j ↦ f j x)) xBar d w := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · obtain ⟨w₀, v₁, hd, h2, hep⟩ := hepi a (Finset.mem_singleton_self a)
      have hw₀ : w₀ = v₀ := EReal.coe_eq_coe_iff.mp
        (hd.1.symm.trans (hval a (Finset.mem_singleton_self a)))
      rw [hw₀] at hd h2 hep
      have hd1 : HasDirectionalDerivAt (fun x ↦ ({a} : Finset ι).sup' hs (fun i ↦ f i x))
          xBar d v₀ (({a} : Finset ι).sup' hs (fun i ↦ directionalDeriv (f i) xBar d)) := by
        simpa [hd.directionalDeriv_eq] using hd
      refine ⟨?_, hd1, fun i hi _ _ ↦ by
        obtain rfl := Finset.mem_singleton.mp hi; simp⟩
      exact IsSecondOrderEpiRegularAt.congr_of_eventuallyEq ⟨v₀, v₁, hd, h2, hep⟩
        (Eventually.of_forall fun x ↦ by simp)
    · obtain ⟨hepi_t, hd_t, hle_t⟩ := ih ht
        (fun i hi ↦ hval i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hepi i (Finset.mem_cons_of_mem hi))
      have hepi_a := hepi a (Finset.mem_cons_self a t)
      have hepi_max := isSecondOrderEpiRegularAt_max hepi_a hepi_t
        ((hval a (Finset.mem_cons_self a t)).trans hd_t.1.symm)
      obtain ⟨w₀, v₁a, hd_a, h2a, _⟩ := hepi_a
      have hw₀ : w₀ = v₀ := EReal.coe_eq_coe_iff.mp
        (hd_a.1.symm.trans (hval a (Finset.mem_cons_self a t)))
      rw [hw₀] at hd_a h2a
      have hfn_eq : (fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x))) =ᶠ[𝓝 xBar]
          fun x ↦ (Finset.cons a t ha).sup' hs (fun i ↦ f i x) :=
        Eventually.of_forall fun x ↦ (Finset.sup'_cons (f := fun i ↦ f i x) ht).symm
      have hd_m := hasDirectionalDerivAt_max hd_a hd_t
      have hsup_eq : (Finset.cons a t ha).sup' hs (fun i ↦ directionalDeriv (f i) xBar d) =
          max (directionalDeriv (f a) xBar d)
            (t.sup' ht (fun i ↦ directionalDeriv (f i) xBar d)) :=
        Finset.sup'_cons (f := fun i ↦ directionalDeriv (f i) xBar d) ht
      rw [← hd_a.directionalDeriv_eq, ← hsup_eq] at hd_m
      have hd_cons : HasDirectionalDerivAt
          (fun x ↦ (Finset.cons a t ha).sup' hs (fun i ↦ f i x)) xBar d v₀
          ((Finset.cons a t ha).sup' hs (fun i ↦ directionalDeriv (f i) xBar d)) := by
        have hdt0 : t.sup' ht (fun i ↦ f i xBar) = ↑v₀ := hd_t.1
        refine ⟨by dsimp only; rw [Finset.sup'_cons (f := fun i ↦ f i xBar) ht, hd_a.1, hdt0,
          max_self], fun ε hε ↦ ?_⟩
        filter_upwards [hd_m.2 ε hε] with r hr
        rw [Finset.sup'_cons (f := fun i ↦ f i _) ht]; exact hr
      refine ⟨hepi_max.congr_of_eventuallyEq hfn_eq, hd_cons, fun i hi w hact ↦ ?_⟩
      obtain ⟨w₀m, v₁m, hd_m2, h2m, _⟩ := hepi_max
      obtain ⟨hw₀m, hv₁m⟩ := hd_m2.eq hd_m
      obtain ⟨v₂m, hv₂m⟩ := h2m w
      rw [hw₀m, hv₁m] at hv₂m
      have hv₂_cons : HasSecondOrderDirectionalDerivAt
          (fun x ↦ (Finset.cons a t ha).sup' hs (fun j ↦ f j x)) xBar d w v₀
          ((Finset.cons a t ha).sup' hs (fun j ↦ directionalDeriv (f j) xBar d)) v₂m := by
        refine ⟨hd_cons, fun ε hε ↦ ?_⟩
        filter_upwards [hv₂m.2 ε hε] with r hr
        rw [Finset.sup'_cons (f := fun j ↦ f j _) ht]; exact hr
      rw [hv₂_cons.secondOrderDirectionalDeriv_eq]
      rcases Finset.mem_cons.mp hi with hia | hit
      · subst hia
        obtain ⟨v₂a, hv₂a⟩ := h2a w; rw [hv₂a.secondOrderDirectionalDeriv_eq]
        have hact_a : v₁a =
            (Finset.cons i t ha).sup' hs (fun j ↦ directionalDeriv (f j) xBar d) :=
          hd_a.directionalDeriv_eq.symm.trans hact
        have hv₂_cons' : HasSecondOrderDirectionalDerivAt
            (fun x ↦ (Finset.cons i t ha).sup' hs (fun j ↦ f j x)) xBar d w v₀ v₁a v₂m := by
          rw [hact_a]; exact hv₂_cons
        exact secondOrderDirectionalDeriv_le_of_le_eventually hv₂a hv₂_cons' fun r _ ↦ by
          rw [Finset.sup'_cons (f := fun j ↦ f j (xBar + r • d + ((1 / 2 : ℝ) * r ^ 2) • w)) ht]
          exact le_max_left _ _
      · obtain ⟨w₀t, v₁t, hd_t', h2t_ex, _⟩ := hepi_t
        obtain ⟨hw₀t, hv₁t⟩ := hd_t'.eq hd_t
        obtain ⟨v₂t, hv₂t⟩ := h2t_ex w
        rw [hw₀t, hv₁t] at hv₂t
        have hact_t : directionalDeriv (f i) xBar d =
            t.sup' ht (fun j ↦ directionalDeriv (f j) xBar d) := by
          rw [Finset.sup'_cons (f := fun j ↦ directionalDeriv (f j) xBar d) ht] at hact
          have hle1 := Finset.le_sup' (fun j ↦ directionalDeriv (f j) xBar d) hit
          have hle2 := le_max_right (directionalDeriv (f a) xBar d)
            (t.sup' ht (fun j ↦ directionalDeriv (f j) xBar d))
          linarith
        have h2i_le := hle_t i hit w hact_t; rw [hv₂t.secondOrderDirectionalDeriv_eq] at h2i_le
        have hact_eq : t.sup' ht (fun j ↦ directionalDeriv (f j) xBar d) =
            (Finset.cons a t ha).sup' hs (fun j ↦ directionalDeriv (f j) xBar d) :=
          hact_t.symm.trans hact
        have hv₂_cons' : HasSecondOrderDirectionalDerivAt
            (fun x ↦ (Finset.cons a t ha).sup' hs (fun j ↦ f j x)) xBar d w v₀
            (t.sup' ht (fun j ↦ directionalDeriv (f j) xBar d)) v₂m := by
          rw [hact_eq]; exact hv₂_cons
        exact h2i_le.trans (secondOrderDirectionalDeriv_le_of_le_eventually hv₂t hv₂_cons'
          fun r _ ↦ by
            rw [Finset.sup'_cons (f := fun j ↦ f j (xBar + r • d + ((1 / 2 : ℝ) * r ^ 2) • w)) ht]
            exact le_max_right _ _)

/-- Every affine function `x ↦ a ⬝ᵥ x + b` is second-order epi-regular with first directional
derivative `a ⬝ᵥ d` and second directional derivative `a ⬝ᵥ w`. -/
theorem isSecondOrderEpiRegularAt_affine {n : ℕ} (a : Fin n → ℝ) (b : ℝ)
    (xBar d : Fin n → ℝ) :
    IsSecondOrderEpiRegularAt (fun x ↦ ((a ⬝ᵥ x + b : ℝ) : EReal)) xBar d ∧
      HasDirectionalDerivAt (fun x ↦ ((a ⬝ᵥ x + b : ℝ) : EReal)) xBar d
        (a ⬝ᵥ xBar + b) (a ⬝ᵥ d) ∧
      ∀ w : Fin n → ℝ, HasSecondOrderDirectionalDerivAt
        (fun x ↦ ((a ⬝ᵥ x + b : ℝ) : EReal)) xBar d w (a ⬝ᵥ xBar + b) (a ⬝ᵥ d) (a ⬝ᵥ w) := by
  have hd1 : HasDirectionalDerivAt (fun x ↦ ((a ⬝ᵥ x + b : ℝ) : EReal)) xBar d
      (a ⬝ᵥ xBar + b) (a ⬝ᵥ d) := by
    refine ⟨rfl, fun ε hε ↦ ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht0
    have htpos : (0 : ℝ) < t := ht0
    have hval : a ⬝ᵥ (xBar + t • d) + b = (a ⬝ᵥ xBar + b) + t * (a ⬝ᵥ d) := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, hval]; exact ⟨by nlinarith, by nlinarith⟩
  have hd2 : ∀ w : Fin n → ℝ, HasSecondOrderDirectionalDerivAt
      (fun x ↦ ((a ⬝ᵥ x + b : ℝ) : EReal)) xBar d w (a ⬝ᵥ xBar + b) (a ⬝ᵥ d) (a ⬝ᵥ w) := by
    intro w; refine ⟨hd1, fun ε hε ↦ ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht0
    have ht2 : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht0
    have hval : a ⬝ᵥ (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w) + b =
        (a ⬝ᵥ xBar + b) + t * (a ⬝ᵥ d) + (1 / 2 : ℝ) * t ^ 2 * (a ⬝ᵥ w) := by
      rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]; ring
    rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, hval]; exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨⟨a ⬝ᵥ xBar + b, a ⬝ᵥ d, hd1, fun w ↦ ⟨a ⬝ᵥ w, hd2 w⟩, fun path hpath ↦ ?_⟩, hd1, hd2⟩
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hlin_cont : Continuous fun v : Fin n → ℝ ↦ a ⬝ᵥ v :=
      continuous_const.dotProduct continuous_id
    have htend0 : Tendsto (fun t : ℝ ↦ a ⬝ᵥ (t⁻¹ • path t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [dotProduct_zero, Function.comp_def] using (hlin_cont.tendsto 0).comp hpath
    filter_upwards [htend0.eventually (Ioo_mem_nhds (by linarith : -(2 * ε) < 0)
      (by positivity : (0 : ℝ) < 2 * ε)), self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hlt ht0
    have htpos : (0 : ℝ) < t := ht0
    have hval : a ⬝ᵥ (xBar + t • d + (1 / 2 : ℝ) • path t) + b =
        (a ⬝ᵥ xBar + b) + t * (a ⬝ᵥ d) + (1 / 2 : ℝ) * t * (a ⬝ᵥ (t⁻¹ • path t)) := by
      rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]; field_simp [htpos.ne']; ring
    rw [EReal.coe_le_coe_iff, hval]; rcases hlt with ⟨hlo, _⟩; nlinarith
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht0
    rw [(hd2 ((t ^ 2)⁻¹ • path t)).secondOrderDirectionalDeriv_eq]
    have htpos : (0 : ℝ) < t := ht0
    have hval : a ⬝ᵥ (xBar + t • d + (1 / 2 : ℝ) • path t) + b =
        (a ⬝ᵥ xBar + b) + t * (a ⬝ᵥ d) +
          (1 / 2 : ℝ) * t ^ 2 * (a ⬝ᵥ ((t ^ 2)⁻¹ • path t)) := by
      rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]; field_simp [htpos.ne']; ring
    rw [EReal.coe_le_coe_iff, hval]; have ht2 : (0 : ℝ) < t ^ 2 := sq_pos_of_pos htpos; nlinarith

end DirectionalDerivatives

/-! ### 3. Lemma A.1 (`Lem:SufficientCond`, Bonnans–Shapiro) -/

section LemmaA1

private lemma strictly_decreasing_subseq {t : ℕ → ℝ} (hpos : ∀ k, 0 < t k)
    (htend : Tendsto t atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, t (φ (k + 1)) < t (φ k) := by
  have hstep : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ t k < t m := fun m ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (hpos m)))
    refine ⟨max N (m + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _),
      hN _ (le_max_left _ _)⟩
  choose nxt hnxt_gt hnxt_lt using hstep
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ nxt prev)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (φ k), fun k ↦ hnxt_lt (φ k)⟩

/-- **Lemma A.1 (`Lem:SufficientCond`, Bonnans–Shapiro)**: if `ψ : (Fin n → ℝ) → EReal` is
second-order directionally differentiable and second-order epi-regular at `xBar`,
`ψ'(xBar; d) ≥ 0` for all `d`, and `inf_{ω} ψ''(xBar; d, ω) > 0` whenever `ψ'(xBar; d) = 0`
(`d ≠ 0`), then `ψ` satisfies the second-order growth condition at `xBar` on `Set.univ`. -/
theorem hasSecondOrderGrowthOn_of_epiRegular {n : ℕ} {ψ : (Fin n → ℝ) → EReal}
    {xBar : Fin n → ℝ} (hepi : IsSecondOrderEpiRegular ψ xBar)
    (hfirst : ∀ d : Fin n → ℝ, 0 ≤ directionalDeriv ψ xBar d)
    (hsecond : ∀ d : Fin n → ℝ, d ≠ 0 → directionalDeriv ψ xBar d = 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ w : Fin n → ℝ, c ≤ secondOrderDirectionalDeriv ψ xBar d w) :
    HasSecondOrderGrowthOn ψ Set.univ xBar := by
  classical
  obtain ⟨v₀, _, hd0, _, _⟩ := hepi 0
  refine ⟨Set.mem_univ xBar, v₀, hd0.1, ?_⟩
  suffices hE : ∃ α : ℝ, 0 < α ∧ ∀ᶠ x : Fin n → ℝ in 𝓝 xBar,
      ((v₀ + α * ‖WithLp.toLp 2 (x - xBar)‖ ^ 2 : ℝ) : EReal) ≤ ψ x by
    obtain ⟨α, hα, hg⟩ := hE
    refine ⟨α, hα, hg.mono fun x hx _ ↦ ?_⟩
    have hnorm : ‖x - xBar‖ ≤ ‖WithLp.toLp 2 (x - xBar)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun i ↦ by simpa using PiLp.norm_apply_le (WithLp.toLp 2 (x - xBar)) i
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact (EReal.coe_le_coe_iff.mpr (by nlinarith)).trans hx
  by_contra hnot; push Not at hnot
  let eOut := EuclideanSpace.equiv (Fin n) ℝ
  have hseq : ∀ k : ℕ, ∃ x : Fin n → ℝ,
      ‖WithLp.toLp 2 (x - xBar)‖ < 1 / ((k : ℝ) + 1) ∧
      ψ x < ((v₀ + (1 / ((k : ℝ) + 1)) * ‖WithLp.toLp 2 (x - xBar)‖ ^ 2 : ℝ) : EReal) := by
    intro k
    have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos k)
    have hball : {x : Fin n → ℝ | ‖WithLp.toLp 2 (x - xBar)‖ < 1 / ((k : ℝ) + 1)} ∈ 𝓝 xBar := by
      filter_upwards [(eOut.symm.continuous.continuousAt (x := xBar)).preimage_mem_nhds
        (Metric.ball_mem_nhds (WithLp.toLp 2 xBar) hp)] with x hx
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hx
      have heq : eOut.symm x - WithLp.toLp 2 xBar = WithLp.toLp 2 (x - xBar) := by ext i; rfl
      rwa [heq] at hx
    obtain ⟨x, hlt, hb⟩ := ((hnot _ hp).and_eventually hball).exists; exact ⟨x, hb, hlt⟩
  choose xSeq hdist hlt using hseq
  let dxE : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (xSeq k - xBar)
  have hdx_ne : ∀ k, dxE k ≠ 0 := fun k h0 ↦ by
    have hx0 : xSeq k = xBar :=
      funext fun i ↦ sub_eq_zero.mp (congrFun (congrArg WithLp.ofLp h0) i)
    have hlt0 := hlt k
    have hlp0 : WithLp.toLp 2 (0 : Fin n → ℝ) = 0 := rfl
    rw [hx0, sub_self, hlp0, norm_zero, sq, mul_zero, mul_zero, add_zero, hd0.1] at hlt0
    exact lt_irrefl _ hlt0
  let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖dxE k‖⁻¹ • dxE k
  obtain ⟨dE, hdE_mem, φ₁, hφ₁_mono, hu_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq (x := uSeq) fun k ↦ by
      simp [uSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hdx_ne k))]
  have hdE_norm : ‖dE‖ = 1 := by simpa [Metric.mem_sphere] using hdE_mem
  let d : Fin n → ℝ := dE.ofLp
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have : dE = 0 := by ext i; exact congrFun h0 i
    rw [this, norm_zero] at hdE_norm; norm_num at hdE_norm
  have hdx_tend : Tendsto (fun k ↦ ‖dxE (φ₁ k)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hdist (φ₁ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ₁_mono.tendsto_atTop)
  have hinner_tend : Tendsto (fun k ↦ inner ℝ (uSeq (φ₁ k)) dE) atTop (𝓝 1) := by
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ inner ℝ v dE :=
      Continuous.inner continuous_id continuous_const
    have h1 := hcont.continuousAt.tendsto.comp hu_tend
    rwa [real_inner_self_eq_norm_sq, hdE_norm, one_pow] at h1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hinner_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let xSub : ℕ → Fin n → ℝ := fun k ↦ xSeq (φ₁ (k + K₀))
  let dxSub : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ dxE (φ₁ (k + K₀))
  let uSub : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ uSeq (φ₁ (k + K₀))
  let tRaw : ℕ → ℝ := fun k ↦ inner ℝ (dxSub k) dE
  have htRaw_eq : ∀ k, tRaw k = ‖dxSub k‖ * inner ℝ (uSub k) dE := fun k ↦ by
    dsimp only [tRaw, dxSub, uSub]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hdx_ne _)),
      one_mul]
  have htRaw_pos : ∀ k, 0 < tRaw k := fun k ↦ by
    rw [htRaw_eq]
    exact mul_pos (norm_pos_iff.mpr (hdx_ne _))
      (by linarith [hK₀ (k + K₀) (Nat.le_add_left K₀ k)])
  have htRaw_tend : Tendsto tRaw atTop (𝓝 0) := by
    simpa [tRaw, htRaw_eq] using (hdx_tend.comp (tendsto_add_atTop_nat K₀)).mul
      (hinner_tend.comp (tendsto_add_atTop_nat K₀))
  obtain ⟨φ₂, hφ₂_mono, hφ₂_anti⟩ := strictly_decreasing_subseq htRaw_pos htRaw_tend
  let tSeq : ℕ → ℝ := fun k ↦ tRaw (φ₂ k)
  let xFin : ℕ → Fin n → ℝ := fun k ↦ xSub (φ₂ k)
  let dxFin : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ dxSub (φ₂ k)
  let uFin : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ uSub (φ₂ k)
  have htSeq_strictAnti : StrictAnti tSeq := strictAnti_nat_of_succ_lt hφ₂_anti
  have htSeq_pos : ∀ k, 0 < tSeq k := fun k ↦ htRaw_pos (φ₂ k)
  have htSeq_tend : Tendsto tSeq atTop (𝓝 0) := htRaw_tend.comp hφ₂_mono.tendsto_atTop
  have hrem_tend : Tendsto (fun k ↦ (tSeq k)⁻¹ • (xFin k - xBar) - d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ((tSeq k)⁻¹ • dxFin k - dE).ofLp) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin n)).ofLp) := by
      change Tendsto (fun k ↦ eOut ((tSeq k)⁻¹ • dxFin k - dE)) atTop (𝓝 (eOut 0))
      refine (eOut.continuous.tendsto 0).comp ?_
      have heq : ∀ k, (tSeq k)⁻¹ • dxFin k = (inner ℝ (uFin k) dE)⁻¹ • uFin k := fun k ↦ by
        have htr : tSeq k = ‖dxFin k‖ * inner ℝ (uFin k) dE := htRaw_eq (φ₂ k)
        dsimp only [uFin, uSub, uSeq, dxFin, dxSub] at htr ⊢
        rw [htr, smul_smul]; congr 1; exact mul_inv_rev _ _
      simp_rw [heq]
      simpa using ((hinner_tend.comp (tendsto_add_atTop_nat K₀)).comp
        hφ₂_mono.tendsto_atTop |>.inv₀ one_ne_zero).smul
        ((hu_tend.comp (tendsto_add_atTop_nat K₀)).comp hφ₂_mono.tendsto_atTop) |>.sub_const dE
    simpa [dxFin, dxSub, xFin, xSub] using h1
  let path : ℝ → Fin n → ℝ := fun t ↦
    if h : ∃ k, tSeq k = t then (2 : ℝ) • (xFin (Classical.choose h) - xBar - t • d) else 0
  have hpath_at : ∀ k, path (tSeq k) = (2 : ℝ) • (xFin k - xBar - tSeq k • d) := fun k ↦ by
    have hex : ∃ m, tSeq m = tSeq k := ⟨k, rfl⟩
    simp only [path, hex, ↓reduceDIte, htSeq_strictAnti.injective (Classical.choose_spec hex)]
  have hpath_tend : Tendsto (fun t : ℝ ↦ t⁻¹ • path t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hrem2 : Tendsto (fun k ↦ (2 : ℝ) • ((tSeq k)⁻¹ • (xFin k - xBar) - d)) atTop (𝓝 0) := by
      simpa using hrem_tend.const_smul (2 : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_iff_dist_tendsto_zero.mp hrem2).eventually (Iio_mem_nhds hε))
    let δ : ℝ := if hN0 : N = 0 then 1 else
      min 1 ((Finset.range N).inf' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩ tSeq)
    have hδ : 0 < δ := by
      dsimp only [δ]; split_ifs with hN0
      · exact zero_lt_one
      · exact lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun k _ ↦ htSeq_pos k)
    refine ⟨δ, hδ, fun {t} ht hdist ↦ ?_⟩
    by_cases hex : ∃ k, tSeq k = t
    · obtain ⟨k, rfl⟩ := hex
      have hkN : N ≤ k := by
        by_contra hltN; push Not at hltN; have hN0 : N ≠ 0 := by omega
        simp only [δ, hN0, ↓reduceDIte] at hdist
        have hleδ : min 1 ((Finset.range N).inf'
            ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩ tSeq) ≤ tSeq k :=
          (min_le_right (1 : ℝ) _).trans (Finset.inf'_le tSeq (Finset.mem_range.mpr hltN))
        rw [Real.dist_eq, sub_zero, abs_of_pos (htSeq_pos k)] at hdist; linarith
      have hpeq : (tSeq k)⁻¹ • path (tSeq k) = (2 : ℝ) • ((tSeq k)⁻¹ • (xFin k - xBar) - d) := by
        ext i; simp only [hpath_at k, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [(htSeq_pos k).ne']
      rw [hpeq]; exact hN k hkN
    · simp only [path, hex, ↓reduceDIte, smul_zero, dist_self, hε]
  obtain ⟨w₀, v₁, hd_dir, _, hepi_d⟩ := hepi d
  have hw₀ : w₀ = v₀ := EReal.coe_eq_coe_iff.mp (hd_dir.1.symm.trans hd0.1)
  rw [hw₀] at hd_dir hepi_d
  have hv1_eq : directionalDeriv ψ xBar d = v₁ := hd_dir.directionalDeriv_eq
  have hv1_nn : 0 ≤ v₁ := hv1_eq ▸ hfirst d
  obtain ⟨hep1, hep2⟩ := hepi_d path hpath_tend
  have hnorm_ratio : Tendsto (fun k ↦ ‖dxFin k‖ / tSeq k) atTop (𝓝 1) := by
    have heq : (fun k ↦ ‖dxFin k‖ / tSeq k) = fun k ↦ (inner ℝ (uFin k) dE)⁻¹ := by
      ext k; have htr : tSeq k = ‖dxFin k‖ * inner ℝ (uFin k) dE := htRaw_eq (φ₂ k)
      have hdn : ‖dxFin k‖ ≠ 0 := norm_ne_zero_iff.mpr (hdx_ne _)
      rw [htr]; field_simp [hdn]
    rw [heq]
    simpa using ((hinner_tend.comp (tendsto_add_atTop_nat K₀)).comp
      hφ₂_mono.tendsto_atTop).inv₀ one_ne_zero
  have ht_nhds : Tendsto tSeq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htSeq_tend, Eventually.of_forall htSeq_pos⟩
  have hx_arg : ∀ m, xBar + tSeq m • d + (1 / 2 : ℝ) • path (tSeq m) = xFin m := fun m ↦ by
    rw [hpath_at m]; ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rcases hv1_nn.eq_or_lt with hv1_zero | hv1_pos
  · obtain ⟨c, hc, hsecond_c⟩ := hsecond d hd_ne (hv1_eq.trans hv1_zero.symm)
    obtain ⟨m, hm_epi, hm_rat, hm_idx⟩ :=
      ((ht_nhds.eventually (hep2 (c / 4) (by positivity))).and
        ((hnorm_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
          (eventually_atTop.mpr ⟨Nat.ceil (16 / c) + 1, fun j hj ↦ hj⟩))).exists
    rw [hx_arg m] at hm_epi
    have hlt_m := hlt (φ₁ (φ₂ m + K₀))
    change ψ (xFin m) <
      ((v₀ + (1 / ((φ₁ (φ₂ m + K₀) : ℝ) + 1)) * ‖dxFin m‖ ^ 2 : ℝ) : EReal) at hlt_m
    have hreal := EReal.coe_lt_coe_iff.mp (hm_epi.trans_lt hlt_m)
    have hsc := hsecond_c ((tSeq m ^ 2)⁻¹ • path (tSeq m))
    rw [← hv1_zero, mul_zero, add_zero] at hreal
    have ht2 : 0 < tSeq m ^ 2 := sq_pos_of_pos (htSeq_pos m)
    have hdx_bd : ‖dxFin m‖ ^ 2 ≤ 4 * tSeq m ^ 2 := by
      have h1 : ‖dxFin m‖ ≤ 2 * tSeq m := (div_lt_iff₀ (htSeq_pos m)).mp hm_rat |>.le
      nlinarith [norm_nonneg (dxFin m)]
    have hm_large : 16 / c < (φ₁ (φ₂ m + K₀) : ℝ) + 1 := by
      have hle1 : (m : ℝ) ≤ (φ₁ (φ₂ m + K₀) : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_add_of_nonneg_right (Nat.zero_le K₀))
          (le_trans (Nat.add_le_add_right (hφ₂_mono.id_le m) K₀) (hφ₁_mono.id_le _)))
      have hle2 : 16 / c ≤ (m : ℝ) := (Nat.ceil_le).mp (le_of_lt (Nat.lt_of_succ_le hm_idx))
      linarith
    have hinv_small : 1 / ((φ₁ (φ₂ m + K₀) : ℝ) + 1) < c / 16 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_lt_iff₀ hc).mp hm_large; linarith
    have hterm_bd : (1 / ((φ₁ (φ₂ m + K₀) : ℝ) + 1)) * ‖dxFin m‖ ^ 2 ≤ (c / 4) * tSeq m ^ 2 := by
      have h1 : (1 / ((φ₁ (φ₂ m + K₀) : ℝ) + 1)) * ‖dxFin m‖ ^ 2 ≤ (c / 16) * ‖dxFin m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_small.le (sq_nonneg _)
      have h2 : (c / 16) * ‖dxFin m‖ ^ 2 ≤ (c / 16) * (4 * tSeq m ^ 2) :=
        mul_le_mul_of_nonneg_left hdx_bd (by positivity)
      linarith
    have hquad_lo : (1 / 2 : ℝ) * tSeq m ^ 2 * c ≤
        (1 / 2 : ℝ) * tSeq m ^ 2 *
          secondOrderDirectionalDeriv ψ xBar d ((tSeq m ^ 2)⁻¹ • path (tSeq m)) :=
      mul_le_mul_of_nonneg_left hsc (by positivity)
    have hring : (1 / 2 : ℝ) * tSeq m ^ 2 * c - (c / 4) * tSeq m ^ 2 = (c / 4) * tSeq m ^ 2 := by
      ring
    linarith only [hreal, hterm_bd, hquad_lo, hring]
  · obtain ⟨m, hm_epi, hm_rat, hm_t⟩ :=
      ((ht_nhds.eventually (hep1 (v₁ / 2) (half_pos hv1_pos))).and
        ((hnorm_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
          (htSeq_tend.eventually
            (Iio_mem_nhds (div_pos hv1_pos (by norm_num : (0 : ℝ) < 16)))))).exists
    rw [hx_arg m] at hm_epi
    have hlt_m := hlt (φ₁ (φ₂ m + K₀))
    change ψ (xFin m) <
      ((v₀ + (1 / ((φ₁ (φ₂ m + K₀) : ℝ) + 1)) * ‖dxFin m‖ ^ 2 : ℝ) : EReal) at hlt_m
    have hreal := EReal.coe_lt_coe_iff.mp (hm_epi.trans_lt hlt_m)
    have htpos := htSeq_pos m
    have hdx_bd : ‖dxFin m‖ ^ 2 ≤ 4 * tSeq m ^ 2 := by
      have h1 : ‖dxFin m‖ ≤ 2 * tSeq m := (div_lt_iff₀ htpos).mp hm_rat |>.le
      nlinarith [norm_nonneg (dxFin m)]
    have hk_le1 : 1 / ((φ₁ (φ₂ m + K₀) : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (φ₁ (φ₂ m + K₀))]) (by positivity)
    have htm_bd : 4 * tSeq m < v₁ / 4 := by
      have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp hm_t; linarith
    have hterm_bd : (1 / ((φ₁ (φ₂ m + K₀) : ℝ) + 1)) * ‖dxFin m‖ ^ 2 ≤ 4 * tSeq m ^ 2 := by
      calc (1 / ((φ₁ (φ₂ m + K₀) : ℝ) + 1)) * ‖dxFin m‖ ^ 2
          ≤ 1 * ‖dxFin m‖ ^ 2 := mul_le_mul_of_nonneg_right hk_le1 (sq_nonneg _)
        _ ≤ 1 * (4 * tSeq m ^ 2) := mul_le_mul_of_nonneg_left hdx_bd zero_le_one
        _ = 4 * tSeq m ^ 2 := one_mul _
    have hquad_lt : 4 * tSeq m ^ 2 < tSeq m * (v₁ / 4) := by nlinarith only [htpos, htm_bd]
    have hring : tSeq m * v₁ - (v₁ / 2) * tSeq m = tSeq m * (v₁ / 4) + tSeq m * (v₁ / 4) := by ring
    linarith only [hreal, hterm_bd, hquad_lt, hring,
      mul_pos htpos (div_pos hv1_pos (by norm_num : (0 : ℝ) < 4))]

end LemmaA1

end Papers.arxiv_2608_17830
