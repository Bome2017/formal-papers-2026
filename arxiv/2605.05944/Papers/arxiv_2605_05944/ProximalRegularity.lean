module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang, Alp Yurtsever, "Universal
   Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation", arXiv:2605.05944 (v1),
   https://arxiv.org/abs/2605.05944v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Positivity

/-!
# Composite Objective Infimum, Subgradient Bridges, and Proximal Regularity

This module formalizes the composite optimization preliminaries, first-order convexity and
Lipschitz subgradient characterizations, proximal-model argmin equivalence, gradient-mapping
nonexpansiveness, joint continuity of the proximal map in `(τ, z)`, and strong measurability of
proximal steps and composite objective evaluations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.optVal`, `Papers.arxiv_2605_05944.optVal_le_compositeObj`,
  `Papers.arxiv_2605_05944.optVal_eq_of_isMinOn_erealCompositeObj`,
  `Papers.arxiv_2605_05944.compositeObj_avg_le`: optimal composite objective value `F*` over the
  effective domain of `h`, global minimizer bridges, and Jensen's inequality for uniform averages.
* `Papers.arxiv_2605_05944.strongConvexOn_univ_iff_forall_add_inner_add_half_le`,
  `Papers.arxiv_2605_05944.convexOn_univ_iff_forall_add_inner_le`,
  `Papers.arxiv_2605_05944.norm_subgradient_le_of_lipschitz`,
  `Papers.arxiv_2605_05944.lipschitz_convex_subgrad_upper`,
  `Papers.arxiv_2605_05944.subdifferential_mem_of_convexOn_hasFDerivAt`: first-order
  characterizations of strong convexity and convexity, together with Lipschitz subgradient bounds.
* `Papers.arxiv_2605_05944.proxGradStep_isMinOn_model`,
  `Papers.arxiv_2605_05944.isMinOn_model_iff_eq_proxGradStep`,
  `Papers.arxiv_2605_05944.norm_gradMapping_sub_gradMapping_le`,
  `Papers.arxiv_2605_05944.norm_proximalMap_sub_proximalMap_le`,
  `Papers.arxiv_2605_05944.continuousOn_proximalMap_prod`,
  `Papers.arxiv_2605_05944.stronglyMeasurable_proximalMap_comp`,
  `Papers.arxiv_2605_05944.stronglyMeasurable_compositeObj_comp`: proximal argmin uniqueness,
  gradient-mapping nonexpansiveness, joint continuity, and strong measurability without ambient
  Borel-space assumptions on `H`.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{main-prob}` and `F*` (`main.tex:92-95, 247-250`): `optVal`, `optVal_le_compositeObj`,
  `optVal_eq_of_isMinOn_erealCompositeObj`, `compositeObj_avg_le`.
* Section 2.1 Definition (`main.tex:206-227, 699-702`):
  `strongConvexOn_univ_iff_forall_add_inner_add_half_le`,
  `convexOn_univ_iff_forall_add_inner_le`, `norm_subgradient_le_of_lipschitz`,
  `lipschitz_convex_subgrad_upper`, `subdifferential_mem_of_convexOn_hasFDerivAt`.
* `\label{Alg:prox-grad}`, `\label{eq:stoch-G-tilde-G}` (`main.tex:98-102, 235-250, 654-656`):
  `proxGradStep_isMinOn_model`, `isMinOn_model_iff_eq_proxGradStep`,
  `norm_gradMapping_sub_gradMapping_le`, `continuousOn_proximalMap_prod`,
  `stronglyMeasurable_proximalMap_comp`, `stronglyMeasurable_compositeObj_comp`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

/-! ### Composite Objective Infimum and Convex Averaging -/

section CompositeOptimum

variable {H : Type*}

/-- Greatest lower bound `F* = inf_{x ∈ dom h} (f x + h x)` of the real-valued composite objective
`TauCeti.compositeObj f h` over the effective domain `{x : H | h x ≠ ⊤}`. -/
def optVal (f : H → ℝ) (h : H → EReal) : ℝ :=
  sInf (compositeObj f h '' {x : H | h x ≠ ⊤})

theorem optVal_def (f : H → ℝ) (h : H → EReal) :
    optVal f h = sInf (compositeObj f h '' {x : H | h x ≠ ⊤}) := by rfl

/-- For any point `x` in the effective domain of a proper regularizer `h`, the bounded-below
infimum `optVal f h` bounds `compositeObj f h x` from below. -/
theorem optVal_le_compositeObj {f : H → ℝ} {h : H → EReal}
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤})) {x : H} (hx : h x ≠ ⊤) :
    optVal f h ≤ compositeObj f h x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Nonnegativity of the objective gap `compositeObj f h x - optVal f h` on `dom h`. -/
theorem sub_optVal_nonneg {f : H → ℝ} {h : H → EReal}
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤})) {x : H} (hx : h x ≠ ⊤) :
    0 ≤ compositeObj f h x - optVal f h :=
  sub_nonneg.2 (optVal_le_compositeObj hbdd hx)

/-- Any global minimizer of `erealCompositeObj f h` for proper `h` lies in the effective domain
`{x : H | h x ≠ ⊤}`. -/
theorem ne_top_of_isMinOn_erealCompositeObj {f : H → ℝ} {h : H → EReal} (hh : IsProper h)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar) :
    h xStar ≠ ⊤ := by
  rcases hh.exists_ne_top with ⟨x₀, hx₀⟩
  intro htop
  have hle : erealCompositeObj f h xStar ≤ erealCompositeObj f h x₀ := hmin (mem_univ x₀)
  have htop_eq : erealCompositeObj f h xStar = ⊤ := erealCompositeObj_eq_top_iff.2 htop
  have hne_top : erealCompositeObj f h x₀ ≠ ⊤ := erealCompositeObj_eq_top_iff.not.2 hx₀
  rw [htop_eq, top_le_iff] at hle
  exact hne_top hle

/-- A global minimizer `xStar` of `erealCompositeObj f h` minimizes `compositeObj f h` over
`{x : H | h x ≠ ⊤}`. -/
theorem compositeObj_le_of_isMinOn_erealCompositeObj {f : H → ℝ} {h : H → EReal}
    (hh : IsProper h) {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {x : H} (hx : h x ≠ ⊤) :
    compositeObj f h xStar ≤ compositeObj f h x := by
  have hxStar : h xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hh hmin
  have hle : erealCompositeObj f h xStar ≤ erealCompositeObj f h x := hmin (mem_univ x)
  rw [erealCompositeObj_eq_coe_compositeObj (hh.ne_bot xStar) hxStar,
    erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x) hx, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Existence of a global minimizer `xStar` of `erealCompositeObj f h` implies boundedness from
below of `compositeObj f h` on `{x : H | h x ≠ ⊤}`. -/
theorem bddBelow_of_isMinOn_erealCompositeObj {f : H → ℝ} {h : H → EReal} (hh : IsProper h)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar) :
    BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤}) := by
  refine ⟨compositeObj f h xStar, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact compositeObj_le_of_isMinOn_erealCompositeObj hh hmin hx

/-- At any global minimizer `xStar` of `erealCompositeObj f h`, `optVal f h` equals
`compositeObj f h xStar`. -/
theorem optVal_eq_of_isMinOn_erealCompositeObj {f : H → ℝ} {h : H → EReal} (hh : IsProper h)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar) :
    optVal f h = compositeObj f h xStar := by
  have hxStar : h xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hh hmin
  apply le_antisymm
  · exact optVal_le_compositeObj (bddBelow_of_isMinOn_erealCompositeObj hh hmin) hxStar
  · exact le_csInf ⟨compositeObj f h xStar, xStar, hxStar, rfl⟩ fun _ ⟨x, hx, hEq⟩ ↦
      hEq ▸ compositeObj_le_of_isMinOn_erealCompositeObj hh hmin hx

/-- Finite-sum Jensen inequality for `compositeObj f h` on `{x : H | h x ≠ ⊤}` over a nonempty
prefix `Finset.range t`. -/
theorem compositeObj_avg_le [AddCommGroup H] [Module ℝ H] {f : H → ℝ} {h : H → EReal}
    (hh : IsProper h) (hf_conv : ConvexOn ℝ univ f)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {v : ℕ → H} {t : ℕ} (ht : 1 ≤ t) (hv : ∀ k < t, h (v k) ≠ ⊤) :
    h ((t : ℝ)⁻¹ • ∑ k ∈ range t, v k) ≠ ⊤ ∧
    compositeObj f h ((t : ℝ)⁻¹ • ∑ k ∈ range t, v k) ≤
      (t : ℝ)⁻¹ * ∑ k ∈ range t, compositeObj f h (v k) := by
  have hconv : ConvexOn ℝ {x : H | h x ≠ ⊤} (compositeObj f h) :=
    convexOn_compositeObj hf_conv hh_conv hh.ne_bot
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  have hw_nn : ∀ k ∈ range t, (0 : ℝ) ≤ (t : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.2 ht_pos.le
  have hw_sum : ∑ k ∈ range t, (t : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ ht_pos.ne']
  have hv_mem : ∀ k ∈ range t, v k ∈ {x : H | h x ≠ ⊤} := fun k hk ↦ hv k (mem_range.1 hk)
  have hmem : (∑ k ∈ range t, (t : ℝ)⁻¹ • v k) ∈ {x : H | h x ≠ ⊤} :=
    hconv.1.sum_mem hw_nn hw_sum hv_mem
  have hjensen : compositeObj f h (∑ k ∈ range t, (t : ℝ)⁻¹ • v k) ≤
      ∑ k ∈ range t, (t : ℝ)⁻¹ * compositeObj f h (v k) :=
    hconv.map_sum_le hw_nn hw_sum hv_mem
  rw [← smul_sum] at hmem hjensen
  rw [← mul_sum] at hjensen
  exact ⟨hmem, hjensen⟩

end CompositeOptimum

/-! ### First-Order Convexity and Subgradient Bridges -/

section SubgradientBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order characterization of `μ`-strong convexity for differentiable functions on a real
inner product space. -/
theorem strongConvexOn_univ_iff_forall_add_inner_add_half_le {f : H → ℝ} {g : H → H} {μ : ℝ}
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    StrongConvexOn univ μ f ↔
      ∀ x y : H, f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  constructor
  · intro hsc x y
    exact hsc.add_inner_add_half_le_of_hasFDerivAt (hd x) y
  · intro hfo
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    have hzx : x - z = b • (x - y) := by
      calc x - (a • x + b • y) = (1 - a) • x - b • y := by rw [sub_smul, one_smul]; abel
        _ = b • x - b • y := by rw [show 1 - a = b by linarith]
        _ = b • (x - y) := (smul_sub b x y).symm
    have hzy : y - z = -(a • (x - y)) := by
      calc y - (a • x + b • y) = (1 - b) • y - a • x := by rw [sub_smul, one_smul]; abel
        _ = a • y - a • x := by rw [show 1 - b = a by linarith]
        _ = -(a • (x - y)) := by rw [smul_sub]; abel
    have h1 := hfo z x
    have h2 := hfo z y
    rw [hzx, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at h1
    rw [hzy, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha] at h2
    have hmul1 := mul_le_mul_of_nonneg_left h1 ha
    have hmul2 := mul_le_mul_of_nonneg_left h2 hb
    have hid : a * b ^ 2 + b * a ^ 2 = a * b := by
      calc a * b ^ 2 + b * a ^ 2 = a * b * (a + b) := by ring
        _ = a * b := by rw [hab, mul_one]
    have hquad_eq :
        a * (μ / 2 * (b * ‖x - y‖) ^ 2) + b * (μ / 2 * (a * ‖x - y‖) ^ 2) =
          a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
      calc a * (μ / 2 * (b * ‖x - y‖) ^ 2) + b * (μ / 2 * (a * ‖x - y‖) ^ 2)
          = (a * b ^ 2 + b * a ^ 2) * (μ / 2 * ‖x - y‖ ^ 2) := by ring
        _ = a * b * (μ / 2 * ‖x - y‖ ^ 2) := by rw [hid]
    have hfz_eq : (a + b) * f z = f z := by rw [hab, one_mul]
    simp only [smul_eq_mul]
    linarith

/-- First-order characterization of convexity for differentiable functions on a real inner product
space. -/
theorem convexOn_univ_iff_forall_add_inner_le {f : H → ℝ} {g : H → H}
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    ConvexOn ℝ univ f ↔ ∀ x y : H, f x + ⟪g x, y - x⟫ ≤ f y := by
  constructor
  · intro hf x y
    exact hf.add_inner_le_of_hasFDerivAt (hd x) y
  · exact convexOn_univ_of_forall_add_inner_le

/-- Every subgradient of a `G`-Lipschitz function on a real inner product space has norm at most
`G`. -/
theorem norm_subgradient_le_of_lipschitz {f : H → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖) {x v : H}
    (hv : v ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) : ‖v‖ ≤ G := by
  by_cases hv0 : v = 0
  · simp [hv0, hG]
  · have hsub : ∀ y : H, f x + ⟪v, y - x⟫ ≤ f y := by
      intro y
      have h1 := (mem_subdifferential_coe_iff (innerₗ H) f).1 hv y
      rwa [innerₗ_apply_apply, real_inner_comm] at h1
    have h1 := hsub (x + v)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    have h2 : f (x + v) - f x ≤ G * ‖v‖ := by
      have h3 := hlip x (x + v)
      rw [add_sub_cancel_left] at h3
      exact (le_abs_self _).trans h3
    have hsq : ‖v‖ ^ 2 ≤ G * ‖v‖ := by linarith
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    nlinarith

/-- First-order Lipschitz upper bound `f y ≤ f x + ⟪v, y - x⟫ + 2 * G * ‖y - x‖` for a
`G`-Lipschitz function `f` and subgradient `v` of `f` at `x`. -/
theorem lipschitz_convex_subgrad_upper {f : H → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖) {x v : H}
    (hv : v ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) (y : H) :
    f y ≤ f x + ⟪v, y - x⟫ + 2 * G * ‖y - x‖ := by
  have h1 : f y - f x ≤ G * ‖y - x‖ := (le_abs_self _).trans (hlip x y)
  have hnorm : ‖v‖ ≤ G := norm_subgradient_le_of_lipschitz hG hlip hv
  have h2 : -⟪v, y - x⟫ ≤ G * ‖y - x‖ := by
    calc -⟪v, y - x⟫ ≤ |⟪v, y - x⟫| := neg_le_abs _
      _ ≤ ‖v‖ * ‖y - x‖ := abs_real_inner_le_norm v (y - x)
      _ ≤ G * ‖y - x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  linarith

/-- For a convex differentiable function on `H`, its gradient at `x` belongs to the subdifferential
of `fun y ↦ (f y : EReal)` at `x`. -/
theorem subdifferential_mem_of_convexOn_hasFDerivAt {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) (x : H) :
    g x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x := by
  rw [mem_subdifferential_coe_iff]
  intro y
  rw [innerₗ_apply_apply, real_inner_comm]
  exact hf.add_inner_le_of_hasFDerivAt (hd x) y

/-- Any function admitting a global subgradient selection is convex on `univ`. -/
theorem convexOn_univ_of_forall_mem_subdifferential {f : H → ℝ} {g : H → H}
    (hg : ∀ x : H, g x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    ConvexOn ℝ univ f := by
  apply convexOn_univ_of_forall_add_inner_le (g := g)
  intro x y
  have h1 := (mem_subdifferential_coe_iff (innerₗ H) f).1 (hg x) y
  rwa [innerₗ_apply_apply, real_inner_comm] at h1

private lemma prox_model_quad_identity {τ : ℝ≥0} (hτ : 0 < τ) (g x w : H) :
    ‖(x - (τ : ℝ) • g) - w‖ ^ 2 / (2 * (τ : ℝ)) =
      ⟪g, w⟫ + ‖w - x‖ ^ 2 / (2 * (τ : ℝ)) + ((τ : ℝ) / 2 * ‖g‖ ^ 2 - ⟪g, x⟫) := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hsub_eq : (x - (τ : ℝ) • g) - w = (x - w) - (τ : ℝ) • g := by abel
  rw [hsub_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hτpos,
    inner_smul_right, inner_sub_left, norm_sub_rev x w]
  have h2 : (2 * (τ : ℝ)) ≠ 0 := by positivity
  field_simp [h2]
  rw [real_inner_comm x g, real_inner_comm w g]
  ring

end SubgradientBridges

/-! ### Proximal Argmin Equivalence, Nonexpansiveness, Continuity, and Measurability -/

section ProximalProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong convexity bound for the proximal quadratic model: `proxGradStep (fun _ ↦ g) h τ x`
strictly dominates every `z ≠ p` by `‖z - p‖^2 / (2 * τ)`. -/
theorem proxGradStep_model_add_sq_le {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {τ : ℝ≥0} (hτ : 0 < τ) (g x z : H) :
    let p := proxGradStep (fun _ ↦ g) h τ x
    ((⟪g, p⟫ + ‖p - x‖ ^ 2 / (2 * (τ : ℝ)) + ‖z - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + h p ≤
      ((⟪g, z⟫ + ‖z - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + h z := by
  intro p
  have hsub := apply_proximalMap_add_add_le_apply_add hh hconv hlsc hτ (x - (τ : ℝ) • g) z
  have hp_top : h p ≠ ⊤ := apply_proxGradStep_ne_top (fun _ ↦ g) hh hlsc hconv hτ x
  have hp_bot : h p ≠ ⊥ := hh.ne_bot p
  by_cases hz_top : h z = ⊤
  · simp [hz_top]
  · have hz_bot : h z ≠ ⊥ := hh.ne_bot z
    change h p + ((‖(x - (τ : ℝ) • g) - p‖ ^ 2 / ((2 * τ : ℝ≥0) : ℝ) : ℝ) : EReal) +
        ((‖z - p‖ ^ 2 / ((2 * τ : ℝ≥0) : ℝ) : ℝ) : EReal) ≤
      h z + ((‖(x - (τ : ℝ) • g) - z‖ ^ 2 / ((2 * τ : ℝ≥0) : ℝ) : ℝ) : EReal) at hsub
    rw [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hz_top hz_bot] at hsub ⊢
    norm_cast at hsub ⊢
    simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hsub ⊢
    have hid_p := prox_model_quad_identity hτ g x p
    have hid_z := prox_model_quad_identity hτ g x z
    linarith

/-- The proximal-gradient step `proxGradStep (fun _ ↦ g) h τ x` minimizes the proximal quadratic
model `z ↦ ⟪g, z⟫ + ‖z - x‖^2 / (2 * τ) + h z` globally on `H`. -/
theorem proxGradStep_isMinOn_model {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {τ : ℝ≥0} (hτ : 0 < τ) (g x : H) :
    IsMinOn (fun z : H ↦ ((⟪g, z⟫ + ‖z - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + h z)
      univ (proxGradStep (fun _ ↦ g) h τ x) := by
  intro z _
  set p := proxGradStep (fun _ ↦ g) h τ x
  have hstrong := proxGradStep_model_add_sq_le hh hlsc hconv hτ g x z
  have hle_coe : ((⟪g, p⟫ + ‖p - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
      ((⟪g, p⟫ + ‖p - x‖ ^ 2 / (2 * (τ : ℝ)) + ‖z - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    exact_mod_cast le_add_of_nonneg_right
      (div_nonneg (sq_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * (τ : ℝ)))
  exact (add_le_add_left hle_coe (h p)).trans hstrong

/-- Uniqueness of the proximal quadratic model minimizer: `z` minimizes
`w ↦ ⟪g, w⟫ + ‖w - x‖^2 / (2 * τ) + h w` on `univ` if and only if
`z = proxGradStep (fun _ ↦ g) h τ x`. -/
theorem isMinOn_model_iff_eq_proxGradStep {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {τ : ℝ≥0} (hτ : 0 < τ) (g x z : H) :
    IsMinOn (fun w : H ↦ ((⟪g, w⟫ + ‖w - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + h w)
      univ z ↔ z = proxGradStep (fun _ ↦ g) h τ x := by
  constructor
  · intro hmin
    set p := proxGradStep (fun _ ↦ g) h τ x
    have hstrong : ((⟪g, p⟫ + ‖p - x‖ ^ 2 / (2 * (τ : ℝ)) +
        ‖z - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + h p ≤
        ((⟪g, z⟫ + ‖z - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + h z :=
      proxGradStep_model_add_sq_le hh hlsc hconv hτ g x z
    have hzp : ((⟪g, z⟫ + ‖z - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + h z ≤
        ((⟪g, p⟫ + ‖p - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + h p := hmin (mem_univ p)
    have hp_top : h p ≠ ⊤ := apply_proxGradStep_ne_top (fun _ ↦ g) hh hlsc hconv hτ x
    have hp_bot : h p ≠ ⊥ := hh.ne_bot p
    have hcomb := hstrong.trans hzp
    rw [← EReal.coe_toReal hp_top hp_bot] at hcomb
    norm_cast at hcomb
    simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hcomb
    have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    have hsq0 : ‖z - p‖ ^ 2 ≤ 0 := by
      have hdiv : ‖z - p‖ ^ 2 / (2 * (τ : ℝ)) ≤ 0 := by linarith
      exact (div_nonpos_iff.1 hdiv).resolve_left (fun ⟨_, h2τ⟩ ↦ by linarith) |>.1
    have hnorm0 : ‖z - p‖ = 0 := by nlinarith [sq_nonneg ‖z - p‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  · rintro rfl
    exact proxGradStep_isMinOn_model hh hlsc hconv hτ g x

/-- Nonexpansiveness of the gradient mapping with respect to the gradient vector:
`‖gradMapping (fun _ ↦ g₁) h τ x - gradMapping (fun _ ↦ g₂) h τ x‖ ≤ ‖g₁ - g₂‖`. -/
theorem norm_gradMapping_sub_gradMapping_le {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {τ : ℝ≥0} (hτ : 0 < τ) (g₁ g₂ x : H) :
    ‖gradMapping (fun _ ↦ g₁) h τ x - gradMapping (fun _ ↦ g₂) h τ x‖ ≤ ‖g₁ - g₂‖ := by
  have hτpos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  rw [gradMapping_of_pos _ h hτ x, gradMapping_of_pos _ h hτ x, ← smul_sub,
    sub_sub_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hτpos),
    proxGradStep_def, proxGradStep_def]
  have hlip := (lipschitzWith_proximalMap hh hconv hlsc hτ).norm_sub_le
    (x - (τ : ℝ) • g₂) (x - (τ : ℝ) • g₁)
  simp only [NNReal.coe_one, one_mul, sub_sub_sub_cancel_left, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hτpos] at hlip
  calc (τ : ℝ)⁻¹ * ‖proximalMap h τ (x - (τ : ℝ) • g₂) - proximalMap h τ (x - (τ : ℝ) • g₁)‖
      ≤ (τ : ℝ)⁻¹ * ((τ : ℝ) * ‖g₁ - g₂‖) := mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = ‖g₁ - g₂‖ := by field_simp [hτpos.ne']

/-- Joint Lipschitz-type continuity estimate for `TauCeti.proximalMap h τ z` in both the step size
`τ > 0` and the input `z : H`. -/
theorem norm_proximalMap_sub_proximalMap_le {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (z₁ z₂ : H) :
    ‖proximalMap h τ₁ z₁ - proximalMap h τ₂ z₂‖ ≤
      ‖z₁ - z₂‖ + |1 - (τ₁ : ℝ) / (τ₂ : ℝ)| * ‖z₂ - proximalMap h τ₂ z₂‖ := by
  set p₁ := proximalMap h τ₁ z₁
  set p₂ := proximalMap h τ₂ z₂
  have hu₁ := smul_sub_proximalMap_mem_subdifferential hh hconv hlsc hτ₁ z₁
  have hu₂ := smul_sub_proximalMap_mem_subdifferential hh hconv hlsc hτ₂ z₂
  have hmono := apply_le_apply_of_mem_subdifferential (B := innerₗ H) hu₂ hu₁
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hτ₁pos : (0 : ℝ) < τ₁ := NNReal.coe_pos.2 hτ₁
  have hinner_nn :
      0 ≤ ⟪(τ₁ : ℝ)⁻¹ • (z₁ - p₁) - (τ₂ : ℝ)⁻¹ • (z₂ - p₂), p₁ - p₂⟫ := by
    rw [inner_sub_left, sub_nonneg]
    simpa [real_inner_comm] using hmono
  have hmul :
      0 ≤ ⟪(τ₁ : ℝ) • ((τ₁ : ℝ)⁻¹ • (z₁ - p₁) - (τ₂ : ℝ)⁻¹ • (z₂ - p₂)), p₁ - p₂⟫ := by
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_nonneg hτ₁pos.le hinner_nn
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hτ₁pos.ne', one_smul, smul_smul] at hmul
  have hdecomp :
      (z₁ - p₁) - ((τ₁ : ℝ) * (τ₂ : ℝ)⁻¹) • (z₂ - p₂) =
        ((z₁ - z₂) + (1 - (τ₁ : ℝ) / (τ₂ : ℝ)) • (z₂ - p₂)) - (p₁ - p₂) := by
    rw [sub_smul, one_smul, div_eq_mul_inv]
    abel
  rw [hdecomp, inner_sub_left, real_inner_self_eq_norm_sq, sub_nonneg] at hmul
  have hcs :
      ⟪(z₁ - z₂) + (1 - (τ₁ : ℝ) / (τ₂ : ℝ)) • (z₂ - p₂), p₁ - p₂⟫ ≤
        (‖z₁ - z₂‖ + |1 - (τ₁ : ℝ) / (τ₂ : ℝ)| * ‖z₂ - p₂‖) * ‖p₁ - p₂‖ := by
    calc ⟪(z₁ - z₂) + (1 - (τ₁ : ℝ) / (τ₂ : ℝ)) • (z₂ - p₂), p₁ - p₂⟫
        ≤ ‖(z₁ - z₂) + (1 - (τ₁ : ℝ) / (τ₂ : ℝ)) • (z₂ - p₂)‖ * ‖p₁ - p₂‖ :=
          real_inner_le_norm _ _
      _ ≤ (‖z₁ - z₂‖ + ‖(1 - (τ₁ : ℝ) / (τ₂ : ℝ)) • (z₂ - p₂)‖) * ‖p₁ - p₂‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = (‖z₁ - z₂‖ + |1 - (τ₁ : ℝ) / (τ₂ : ℝ)| * ‖z₂ - p₂‖) * ‖p₁ - p₂‖ := by
          rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤
      (‖z₁ - z₂‖ + |1 - (τ₁ : ℝ) / (τ₂ : ℝ)| * ‖z₂ - p₂‖) * ‖p₁ - p₂‖ := hmul.trans hcs
  by_cases hp : ‖p₁ - p₂‖ = 0
  · rw [hp]; positivity
  · have hpos : 0 < ‖p₁ - p₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp)
    nlinarith

/-- Joint continuity of `(τ, z) ↦ TauCeti.proximalMap h τ z` on `{p : ℝ≥0 × H | 0 < p.1}`. -/
theorem continuousOn_proximalMap_prod {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) :
    ContinuousOn (fun p : ℝ≥0 × H ↦ proximalMap h p.1 p.2) {p : ℝ≥0 × H | 0 < p.1} := by
  intro ⟨τ₂, z₂⟩ hτ₂
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set M := ‖z₂ - proximalMap h τ₂ z₂‖
  have hτ₂pos : (0 : ℝ) < τ₂ := NNReal.coe_pos.2 hτ₂
  set δ := min (ε / 2) (min ((τ₂ : ℝ) / 2) ((ε * (τ₂ : ℝ)) / (2 * (M + 1))))
  have hδ : 0 < δ := by
    apply lt_min (by positivity)
    apply lt_min (by positivity)
    positivity
  refine ⟨δ, hδ, fun ⟨τ₁, z₁⟩ hτ₁ hdist ↦ ?_⟩
  have hdist₁ : dist τ₁ τ₂ < δ := (le_max_left _ _).trans_lt hdist
  have hdist₂ : dist z₁ z₂ < δ := (le_max_right _ _).trans_lt hdist
  rw [dist_eq_norm]
  have hbound := norm_proximalMap_sub_proximalMap_le hh hlsc hconv hτ₁ hτ₂ z₁ z₂
  have hterm1 : ‖z₁ - z₂‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hdist₂.trans_le (min_le_left _ _)
  have hdiff_τ : |(τ₁ : ℝ) - (τ₂ : ℝ)| < (ε * (τ₂ : ℝ)) / (2 * (M + 1)) := by
    have h1 : |(τ₁ : ℝ) - (τ₂ : ℝ)| = dist τ₁ τ₂ := rfl
    rw [h1]
    exact hdist₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hterm2 : |1 - (τ₁ : ℝ) / (τ₂ : ℝ)| * M < ε / 2 := by
    have hratio : |1 - (τ₁ : ℝ) / (τ₂ : ℝ)| = |(τ₁ : ℝ) - (τ₂ : ℝ)| / (τ₂ : ℝ) := by
      have : 1 - (τ₁ : ℝ) / (τ₂ : ℝ) = -(((τ₁ : ℝ) - (τ₂ : ℝ)) / (τ₂ : ℝ)) := by
        field_simp [hτ₂pos.ne']; ring
      rw [this, abs_neg, abs_div, abs_of_pos hτ₂pos]
    rw [hratio]
    calc |(τ₁ : ℝ) - (τ₂ : ℝ)| / (τ₂ : ℝ) * M
        ≤ |(τ₁ : ℝ) - (τ₂ : ℝ)| / (τ₂ : ℝ) * (M + 1) := by
          gcongr; linarith
      _ < ((ε * (τ₂ : ℝ)) / (2 * (M + 1))) / (τ₂ : ℝ) * (M + 1) := by
          gcongr
      _ = ε / 2 := by
          have hM1 : (M + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hτ₂pos.ne', hM1]
  linarith

/-- Strong measurability of `ω ↦ TauCeti.proximalMap h (τ ω) (z ω)` when `τ` is positive and
strongly measurable and `z` is strongly measurable. -/
theorem stronglyMeasurable_proximalMap_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {τ : Ω → ℝ≥0} (hτ_meas : StronglyMeasurable[m] τ) (hτ_pos : ∀ ω, 0 < τ ω)
    {z : Ω → H} (hz_meas : StronglyMeasurable[m] z) :
    StronglyMeasurable[m] (fun ω ↦ proximalMap h (τ ω) (z ω)) := by
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  let g : ℕ → ℝ≥0 × H → H := fun n p ↦ proximalMap h (max p.1 (c n)) p.2
  have hg_cont : ∀ n, Continuous (g n) := by
    intro n
    refine (continuousOn_proximalMap_prod hh hlsc hconv).comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd) fun p ↦ ?_
    have hc_pos : (0 : ℝ≥0) < c n :=
      NNReal.coe_pos.1 (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    exact lt_of_lt_of_le hc_pos (le_max_right _ _)
  have hg_sm : ∀ n, StronglyMeasurable[m] (fun ω ↦ g n (τ ω, z ω)) := fun n ↦
    (hg_cont n).comp_stronglyMeasurable (hτ_meas.prodMk hz_meas)
  refine stronglyMeasurable_of_tendsto atTop hg_sm (tendsto_pi_nhds.2 fun ω ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (τ ω : ℝ))
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : c n ≤ τ ω := by
    rw [← NNReal.coe_le_coe]
    have hτ_pos_r : (0 : ℝ) < τ ω := NNReal.coe_pos.2 (hτ_pos ω)
    have hN_lt : 1 / (τ ω : ℝ) < (n : ℝ) + 1 := by
      have hn_r : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      ((div_lt_iff₀ hτ_pos_r).1 hN_lt |>.le.trans_eq (mul_comm _ _))
  simp only [g, max_eq_left hle]

end ProximalProperties

section CompositeMeasurability

variable {H : Type*} [PseudoMetricSpace H]

/-- Strong measurability of `ω ↦ compositeObj f h (x ω)` for continuous `f`, lower semicontinuous
`h`, and strongly measurable `x` into any pseudometric space `H` (without requiring a Borel
measurable space instance on `H`). -/
theorem stronglyMeasurable_compositeObj_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {f : H → ℝ} (hf : Continuous f) {h : H → EReal} (hlsc : LowerSemicontinuous h)
    {x : Ω → H} (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ compositeObj f h (x ω)) := by
  have hf_sm : StronglyMeasurable[m] (fun ω ↦ f (x ω)) := hf.comp_stronglyMeasurable hx
  let mH : MeasurableSpace H := borel H
  have hBorel : @BorelSpace H _ mH := ⟨rfl⟩
  have hx_meas : @Measurable Ω H m mH x :=
    @StronglyMeasurable.measurable Ω H x m _ _ mH hBorel hx
  have hhx_meas : Measurable[m] (fun ω ↦ h (x ω)) := by
    refine measurable_of_Ioi fun c ↦ ?_
    have hopen : IsOpen {y : H | c < h y} := hlsc.isOpen_preimage c
    have hmSet : @MeasurableSet H mH {y : H | c < h y} :=
      MeasurableSpace.measurableSet_generateFrom hopen
    exact hx_meas hmSet
  have htr_sm : StronglyMeasurable[m] (fun ω ↦ (h (x ω)).toReal) :=
    (measurable_ereal_toReal.comp hhx_meas).stronglyMeasurable
  simp only [compositeObj_def]
  exact hf_sm.add htr_sm

end CompositeMeasurability

end Papers.arxiv_2605_05944
