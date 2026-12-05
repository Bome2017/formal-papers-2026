module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2605_16687.Defs.Optimization

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Subgradient Properties and Assumption 4.1 for Projected Subgradient Methods

Convexity, strong-convexity subgradient bounds, existence of convex subgradients via
Hahn–Banach separation, Lipschitz–subgradient equivalence, and Assumption 4.1 penalty bounds over
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

- `StrongConvexOn.convexOn`, `StrongConvexOn.subgrad_le`: convexity and subgradient lower bound
  `\eqref{strconvex}` for $\sigma$-strongly convex functions.
- `affine_convexOn_concaveOn`: convexity and concavity of affine functions on `EuclideanSpace`.
- `exists_mem_erealSubdifferential_of_convexOn`: nonemptiness of `erealSubdifferential` for convex
  real-valued functions on `EuclideanSpace ℝ (Fin n)`.
- `convexOn_exactPenaltyObj`, `isPenaltySubgrad_mem_erealSubdifferential`,
  `lipschitzWith_exactPenaltyObj`, `norm_le_of_isPenaltySubgrad`: convexity, subgradient
  inclusion, Lipschitz continuity, and subgradient norm bound for $F_\tau$ (Assumption 4.1).
- `norm_le_of_mem_erealSubdifferential_of_lipschitzWith`,
  `lipschitzWith_of_forall_mem_erealSubdifferential_norm_le`,
  `lipschitzWith_iff_forall_mem_erealSubdifferential_norm_le`: equivalence between
  $L$-Lipschitz continuity and uniform bound $\|d\| \le L$ on subgradients.

## Source correspondence

Corresponds to `arXiv:2605.16687`, Section 2 (`\eqref{strconvex}`) and Section 4.1
(`\label{ass3}`, `main.tex:813-820`).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### 1. Strong Convexity, Affine Functions, and Subgradient Existence -/

/-- A $\sigma$-strongly convex function with $\sigma \ge 0$ is convex. -/
theorem StrongConvexOn.convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Set E} {sigma : ℝ} {F : E → ℝ} (hF : StrongConvexOn t sigma F) (hsigma : 0 ≤ sigma) :
    ConvexOn ℝ t F :=
  UniformConvexOn.convexOn hF (fun r ↦ by positivity)

/-- Subgradient lower bound `\eqref{strconvex}` for a $\sigma$-strongly convex function on
$\mathbb{R}^n$: if $F$ is $\sigma$-strongly convex on `Set.univ` and $d \in \partial F(x)$, then
$F(x) + \langle d, y - x \rangle + \frac{\sigma}{2}\|y - x\|^2 \le F(y)$ for all $x, y$. -/
theorem StrongConvexOn.subgrad_le {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ} {sigma : ℝ}
    (hF : StrongConvexOn Set.univ sigma F) {x d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ Optimization.erealSubdifferential (fun y ↦ (F y : EReal)) x)
    (y : EuclideanSpace ℝ (Fin n)) :
    F x + ⟪d, y - x⟫_ℝ + (sigma / 2) * ‖y - x‖ ^ 2 ≤ F y := by
  have hsub := mem_erealSubdifferential_coe_iff.mp hd
  have hslope : ∀ k : ℕ, ⟪d, y - x⟫_ℝ ≤
      F y - F x - (sigma / 2) * (1 - 1 / ((k : ℝ) + 1)) * ‖y - x‖ ^ 2 := by
    intro k
    set t : ℝ := 1 / ((k : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
    set z : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • y
    have hzx : z - x = t • (y - x) := by
      dsimp [z]
      module
    have hconv := hF.2 (Set.mem_univ x) (Set.mem_univ y) h1t ht_pos.le (sub_add_cancel 1 t)
    dsimp only [smul_eq_mul] at hconv
    have hsub_z := hsub z
    rw [hzx, real_inner_smul_right] at hsub_z
    have hxy_norm : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    rw [hxy_norm] at hconv
    have hmul : t * ⟪d, y - x⟫_ℝ ≤
        t * (F y - F x - (sigma / 2) * (1 - t) * ‖y - x‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hmul ht_pos
  have hlim : Tendsto
      (fun k : ℕ ↦ F y - F x - (sigma / 2) * (1 - 1 / ((k : ℝ) + 1)) * ‖y - x‖ ^ 2)
      atTop (𝓝 (F y - F x - (sigma / 2) * ‖y - x‖ ^ 2)) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    have h2 : Tendsto
        (fun k : ℕ ↦ F y - F x - (sigma / 2) * (1 - 1 / ((k : ℝ) + 1)) * ‖y - x‖ ^ 2)
        atTop (𝓝 (F y - F x - (sigma / 2) * 1 * ‖y - x‖ ^ 2)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.mul h1).mul tendsto_const_nhds)
    simpa only [mul_one] using h2
  have hle : ⟪d, y - x⟫_ℝ ≤ F y - F x - (sigma / 2) * ‖y - x‖ ^ 2 :=
    ge_of_tendsto' hlim hslope
  linarith

/-- Any affine function $x \mapsto \langle a, x \rangle + b$ on $\mathbb{R}^n$ is both convex
and concave on `Set.univ`. -/
theorem affine_convexOn_concaveOn {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (haff : ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, φ x = ⟪a, x⟫_ℝ + b) :
    ConvexOn ℝ Set.univ φ ∧ ConcaveOn ℝ Set.univ φ := by
  obtain ⟨a, b, hφ⟩ := haff
  refine ⟨⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩,
      ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩⟩ <;>
    · rw [hφ, hφ, hφ, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      simp only [smul_eq_mul]
      rw [show u * (⟪a, x⟫_ℝ + b) + v * (⟪a, y⟫_ℝ + b) =
        u * ⟪a, x⟫_ℝ + v * ⟪a, y⟫_ℝ + (u + v) * b by ring, huv, one_mul]

/-- Every convex function $F : \mathbb{R}^n \to \mathbb{R}$ admits at least one subgradient
$d \in \partial F(x)$ at every point $x \in \mathbb{R}^n$. -/
theorem exists_mem_erealSubdifferential_of_convexOn {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ F)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ d : EuclideanSpace ℝ (Fin n),
      d ∈ Optimization.erealSubdifferential (fun y ↦ (F y : EReal)) x := by
  have hcont : Continuous F := hconv.locallyLipschitz.continuous
  let Epi : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | F p.1 < p.2}
  have hEpi_conv : Convex ℝ Epi := by
    intro p hp q hq a b ha hb hab
    change F p.1 < p.2 at hp
    change F q.1 < q.2 at hq
    change F (a • p.1 + b • q.1) < a * p.2 + b * q.2
    have hF : F (a • p.1 + b • q.1) ≤ a * F p.1 + b * F q.1 := by
      simpa [smul_eq_mul] using hconv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    have hstrict : a * F p.1 + b * F q.1 < a * p.2 + b * q.2 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hq
      · have h1 : a * F p.1 < a * p.2 := mul_lt_mul_of_pos_left hp ha_pos
        have h2 : b * F q.1 ≤ b * q.2 := mul_le_mul_of_nonneg_left (le_of_lt hq) hb
        linarith
    exact hF.trans_lt hstrict
  have hEpi_open : IsOpen Epi := isOpen_lt (hcont.comp continuous_fst) continuous_snd
  have hx_not_mem : (x, F x) ∉ Epi := by simp [Epi]
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hEpi_conv hEpi_open hx_not_mem
  let α : ℝ := φ (0, 1)
  have hα_pos : 0 < α := by
    have hmem : (x, F x + 1) ∈ Epi := by simp [Epi]
    have hlt := hφ (x, F x + 1) hmem
    have hsplit : (x, F x + 1) = (x, F x) + (0, 1) := Prod.ext (by simp) (by simp)
    rw [hsplit, map_add] at hlt
    linarith
  let d : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (-(α⁻¹) • φ.comp (.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  refine ⟨d, mem_erealSubdifferential_coe_iff.mpr fun y ↦ ?_⟩
  have hε_bound : ∀ ε : ℝ, 0 < ε → F x + ⟪d, y - x⟫_ℝ ≤ F y + ε := by
    intro ε hε
    have hmem : (y, F y + ε) ∈ Epi := by simp [Epi, hε]
    have hlt := hφ (y, F y + ε) hmem
    have hsplit : (y, F y + ε) = (x, F x) + ((y - x, 0) + (F y - F x + ε) • (0, 1)) :=
      Prod.ext (by simp) (by simp; ring)
    rw [hsplit, map_add, map_add, map_smul, smul_eq_mul] at hlt
    have hd_inner : ⟪d, y - x⟫_ℝ = -(α⁻¹) * φ (y - x, 0) := by
      dsimp [d]
      rw [InnerProductSpace.toDual_symm_apply]
      simp [ContinuousLinearMap.inl_apply]
    have hpos_rhs : 0 < φ (y - x, 0) + (F y - F x + ε) * α := by linarith
    have hdiv : -(α⁻¹) * φ (y - x, 0) < F y - F x + ε := by
      have hmul : 0 < α⁻¹ * (φ (y - x, 0) + (F y - F x + ε) * α) :=
        mul_pos (inv_pos.mpr hα_pos) hpos_rhs
      have hne : α ≠ 0 := hα_pos.ne'
      calc -(α⁻¹) * φ (y - x, 0)
          < -(α⁻¹) * φ (y - x, 0) + α⁻¹ * (φ (y - x, 0) + (F y - F x + ε) * α) :=
            lt_add_of_pos_right _ hmul
        _ = F y - F x + ε := by field_simp [hne]; ring
    linarith
  exact le_of_forall_pos_le_add fun ε hε ↦ hε_bound ε hε

/-! ### 2. Convexity, Subgradients, and Lipschitz Properties of $F_\tau$ (Assumption 4.1) -/

private theorem hasDerivAt_line_of_differentiableAt {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • (y - x))) ⟪∇ φ x, y - x⟫_ℝ 0 := by
  have h0 : x + (0 : ℝ) • (y - x) = x := by simp
  have hg : HasFDerivAt φ (innerSL ℝ (∇ φ x)) (x + (0 : ℝ) • (y - x)) :=
    h0.symm ▸ hφ.hasGradientAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  exact hg.comp_hasDerivAt (0 : ℝ) hline

private theorem grad_mem_erealSubdifferential_of_convexOn {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ φ x) :
    ∇ φ x ∈ Optimization.erealSubdifferential (fun y ↦ (φ y : EReal)) x := by
  rw [mem_erealSubdifferential_coe_iff]
  intro y
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • (y - x))) ⟪∇ φ x, y - x⟫_ℝ 0 :=
    hasDerivAt_line_of_differentiableAt hdiff
  have hsl : Tendsto (slope (fun t : ℝ ↦ φ (x + t • (y - x))) 0) (𝓝[≠] 0)
      (𝓝 ⟪∇ φ x, y - x⟫_ℝ) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hsl_pos : Tendsto (slope (fun t : ℝ ↦ φ (x + t • (y - x))) 0) (𝓝[>] 0)
      (𝓝 ⟪∇ φ x, y - x⟫_ℝ) :=
    hsl.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      slope (fun t : ℝ ↦ φ (x + t • (y - x))) 0 t ≤ φ y - φ x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hline : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hc := hconv.2 (Set.mem_univ x) (Set.mem_univ y) h1t ht.1.le (sub_add_cancel 1 t)
    rw [← hline, smul_eq_mul, smul_eq_mul] at hc
    rw [div_le_iff₀ ht.1]
    linarith
  have hle : ⟪∇ φ x, y - x⟫_ℝ ≤ φ y - φ x := le_of_tendsto hsl_pos hev
  linarith

private theorem posPart_subgrad_bound {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) {x y : EuclideanSpace ℝ (Fin n)}
    (hdiff : DifferentiableAt ℝ φ x) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hpos : 0 < φ x → lam = 1) (hneg : φ x < 0 → lam = 0) :
    max 0 (φ x) + lam * ⟪∇ φ x, y - x⟫_ℝ ≤ max 0 (φ y) := by
  have hsub := mem_erealSubdifferential_coe_iff.mp
    (grad_mem_erealSubdifferential_of_convexOn hconv hdiff) y
  rcases lt_trichotomy (φ x) 0 with hlt | heq | hgt
  · rw [hneg hlt, max_eq_left hlt.le, zero_mul, add_zero]
    exact le_max_left 0 _
  · rw [heq] at hsub ⊢
    simp only [max_self, zero_add] at hsub ⊢
    calc lam * ⟪∇ φ x, y - x⟫_ℝ ≤ lam * max 0 (φ y) :=
          mul_le_mul_of_nonneg_left (hsub.trans (le_max_right 0 _)) h0
      _ ≤ 1 * max 0 (φ y) := mul_le_mul_of_nonneg_right h1 (le_max_left 0 _)
      _ = max 0 (φ y) := one_mul _
  · rw [hpos hgt, max_eq_right hgt.le, one_mul]
    exact hsub.trans (le_max_right 0 _)

private theorem abs_subgrad_bound {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hconc : ConcaveOn ℝ Set.univ φ)
    {x y : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ φ x) {mu : ℝ}
    (hm1 : -1 ≤ mu) (hp1 : mu ≤ 1) (hpos : 0 < φ x → mu = 1) (hneg : φ x < 0 → mu = -1) :
    |φ x| + mu * ⟪∇ φ x, y - x⟫_ℝ ≤ |φ y| := by
  have hsub₁ := mem_erealSubdifferential_coe_iff.mp
    (grad_mem_erealSubdifferential_of_convexOn hconv hdiff) y
  have hconv_neg : ConvexOn ℝ Set.univ (-φ) := hconc.neg
  have hgrad_at_neg : HasGradientAt (-φ) (-∇ φ x) x := by
    rw [HasGradientAt, HasGradientAtFilter, map_neg]
    exact hdiff.hasGradientAt.neg
  have hgrad_neg : ∇ (-φ) x = -∇ φ x := hgrad_at_neg.gradient
  have hsub₂ := mem_erealSubdifferential_coe_iff.mp
    (grad_mem_erealSubdifferential_of_convexOn hconv_neg hdiff.neg) y
  rw [Pi.neg_apply, Pi.neg_apply, hgrad_neg, inner_neg_left] at hsub₂
  have heq_lin : φ y = φ x + ⟪∇ φ x, y - x⟫_ℝ := by linarith
  rcases lt_trichotomy (φ x) 0 with hlt | heq | hgt
  · rw [hneg hlt, abs_of_neg hlt]
    linarith [neg_le_abs (φ y)]
  · rw [heq] at heq_lin ⊢
    simp only [abs_zero, zero_add] at heq_lin ⊢
    rw [heq_lin]
    calc mu * ⟪∇ φ x, y - x⟫_ℝ ≤ |mu * ⟪∇ φ x, y - x⟫_ℝ| := le_abs_self _
      _ = |mu| * |⟪∇ φ x, y - x⟫_ℝ| := abs_mul _ _
      _ ≤ 1 * |⟪∇ φ x, y - x⟫_ℝ| :=
          mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hm1, hp1⟩) (abs_nonneg _)
      _ = |⟪∇ φ x, y - x⟫_ℝ| := one_mul _
  · rw [hpos hgt, abs_of_pos hgt]
    linarith [le_abs_self (φ y)]

private theorem convexOn_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, φ i x) = fun x ↦ φ a x + ∑ i ∈ s, φ i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

/-- Convexity of the exact $\ell_1$ penalty objective $F_\tau$ when $f, g_i$ are convex,
$h_j$ are affine (convex and concave), and $\tau \ge 0$ (Assumption 4.1). -/
theorem convexOn_exactPenaltyObj {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {tau : ℝ} (htau : 0 ≤ tau)
    (hf : ConvexOn ℝ Set.univ f)
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j))
    (hh_conc : ∀ j, ConcaveOn ℝ Set.univ (h j)) :
    ConvexOn ℝ Set.univ (exactPenaltyObj f g h tau) := by
  have hg_pos : ConvexOn ℝ Set.univ (fun x ↦ ∑ i : Fin m, max 0 (g i x)) :=
    convexOn_finset_sum Finset.univ fun i _ ↦ (convexOn_const 0 convex_univ).sup (hg i)
  have hh_abs : ConvexOn ℝ Set.univ (fun x ↦ ∑ j : Fin p, |h j x|) := by
    refine convexOn_finset_sum Finset.univ fun j _ ↦ ?_
    have habs : (fun x ↦ |h j x|) = fun x ↦ max (h j x) (-h j x) := by
      ext x; exact abs_eq_max_neg
    rw [habs]
    exact (hh_conv j).sup (hh_conc j).neg
  have hviol : ConvexOn ℝ Set.univ (constraintViolation g h) := by
    have hcv : constraintViolation g h =
        fun x ↦ (∑ i : Fin m, max 0 (g i x)) + ∑ j : Fin p, |h j x| :=
      funext fun x ↦ constraintViolation_def g h x
    rw [hcv]
    exact hg_pos.add hh_abs
  have heq : exactPenaltyObj f g h tau = fun x ↦ f x + tau * constraintViolation g h x := by
    ext x; exact exactPenaltyObj_def f g h tau x
  rw [heq]
  exact hf.add (hviol.smul htau)

/-- Every multiplier subgradient `IsPenaltySubgrad f g h tau x d` belongs to the Euclidean convex
subdifferential $\partial F_\tau(x)$ when $f, g_i$ are convex and differentiable, $h_j$ are affine
and differentiable, and $\tau \ge 0$. -/
theorem isPenaltySubgrad_mem_erealSubdifferential {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {tau : ℝ} (htau : 0 ≤ tau)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_diff : ∀ i, Differentiable ℝ (g i))
    (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j)) (hh_conc : ∀ j, ConcaveOn ℝ Set.univ (h j))
    (hh_diff : ∀ j, Differentiable ℝ (h j))
    {x d : EuclideanSpace ℝ (Fin n)} (hd : IsPenaltySubgrad f g h tau x d) :
    d ∈ Optimization.erealSubdifferential
      (fun y ↦ (exactPenaltyObj f g h tau y : EReal)) x := by
  rw [isPenaltySubgrad_def] at hd
  rcases hd with ⟨lam, mu, hlam, hmu, rfl⟩
  rw [mem_erealSubdifferential_coe_iff]
  intro y
  have hf_le := mem_erealSubdifferential_coe_iff.mp
    (grad_mem_erealSubdifferential_of_convexOn hf_conv (hf_diff x)) y
  have hg_le : (∑ i : Fin m, max 0 (g i x)) +
      ∑ i : Fin m, lam i * ⟪∇ (g i) x, y - x⟫_ℝ ≤ ∑ i : Fin m, max 0 (g i y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨h0, h1, hp, hn⟩ := hlam i
    exact posPart_subgrad_bound (hg_conv i) (hg_diff i x) h0 h1 hp hn
  have hh_le : (∑ j : Fin p, |h j x|) +
      ∑ j : Fin p, mu j * ⟪∇ (h j) x, y - x⟫_ℝ ≤ ∑ j : Fin p, |h j y| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hm1, hp1, hp, hn⟩ := hmu j
    exact abs_subgrad_bound (hh_conv j) (hh_conc j) (hh_diff j x) hm1 hp1 hp hn
  have hinner : ⟪∇ f x + tau • (∑ i : Fin m, lam i • ∇ (g i) x +
      ∑ j : Fin p, mu j • ∇ (h j) x), y - x⟫_ℝ =
      ⟪∇ f x, y - x⟫_ℝ + tau * ((∑ i : Fin m, lam i * ⟪∇ (g i) x, y - x⟫_ℝ) +
        (∑ j : Fin p, mu j * ⟪∇ (h j) x, y - x⟫_ℝ)) := by
    rw [inner_add_left, real_inner_smul_left, inner_add_left, sum_inner, sum_inner]
    simp only [real_inner_smul_left]
  rw [exactPenaltyObj_def, exactPenaltyObj_def, constraintViolation_def, constraintViolation_def,
    hinner]
  nlinarith

/-- Global Lipschitz continuity of $F_\tau$ under Lipschitz continuity of $f, g_i, h_j$
(Assumption 4.1, `main.tex:813-819`). -/
theorem lipschitzWith_exactPenaltyObj {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Lf : ℝ≥0} {Lg : Fin m → ℝ≥0} {Lh : Fin p → ℝ≥0} {tau : ℝ} (htau : 0 ≤ tau)
    (hf : LipschitzWith Lf f)
    (hg : ∀ i, LipschitzWith (Lg i) (g i))
    (hh : ∀ j, LipschitzWith (Lh j) (h j)) :
    LipschitzWith (Lf + Real.toNNReal tau * ((∑ i : Fin m, Lg i) + (∑ j : Fin p, Lh j)))
      (exactPenaltyObj f g h tau) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  let sg (z : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin m, max 0 (g i z)
  let sh (z : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ j : Fin p, |h j z|
  have hdf : |f x - f y| ≤ (Lf : ℝ) * dist x y := by
    rw [← Real.dist_eq]; exact hf.dist_le_mul x y
  have hdg : |sg x - sg y| ≤ ((∑ i : Fin m, Lg i : ℝ≥0) : ℝ) * dist x y := by
    dsimp [sg]; rw [← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hmax : |max (0 : ℝ) (g i x) - max 0 (g i y)| ≤ |g i x - g i y| := abs_le.mpr
      ⟨by linarith [max_le (a := (0 : ℝ)) (b := g i y) (c := max 0 (g i x) + |g i x - g i y|)
            (by positivity) (by linarith [le_max_right 0 (g i x), neg_le_abs (g i x - g i y)])],
       by linarith [max_le (a := (0 : ℝ)) (b := g i x) (c := max 0 (g i y) + |g i x - g i y|)
            (by positivity) (by linarith [le_max_right 0 (g i y), le_abs_self (g i x - g i y)])]⟩
    exact hmax.trans (by rw [← Real.dist_eq]; exact (hg i).dist_le_mul x y)
  have hdh : |sh x - sh y| ≤ ((∑ j : Fin p, Lh j : ℝ≥0) : ℝ) * dist x y := by
    dsimp [sh]; rw [← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (abs_abs_sub_abs_le _ _).trans (by rw [← Real.dist_eq]; exact (hh j).dist_le_mul x y)
  have htri : |f x + tau * (sg x + sh x) - (f y + tau * (sg y + sh y))| ≤
      |f x - f y| + tau * (|sg x - sg y| + |sh x - sh y|) := by
    rw [show f x + tau * (sg x + sh x) - (f y + tau * (sg y + sh y)) =
        (f x - f y) + tau * ((sg x - sg y) + (sh x - sh y)) by ring]
    calc |(f x - f y) + tau * ((sg x - sg y) + (sh x - sh y))|
        ≤ |f x - f y| + |tau * ((sg x - sg y) + (sh x - sh y))| := abs_add_le _ _
      _ = |f x - f y| + tau * |(sg x - sg y) + (sh x - sh y)| := by
          rw [abs_mul, abs_of_nonneg htau]
      _ ≤ |f x - f y| + tau * (|sg x - sg y| + |sh x - sh y|) := by gcongr; exact abs_add_le _ _
  have htau_dg := mul_le_mul_of_nonneg_left hdg htau
  have htau_dh := mul_le_mul_of_nonneg_left hdh htau
  rw [Real.dist_eq, exactPenaltyObj_def, exactPenaltyObj_def,
    constraintViolation_def, constraintViolation_def]
  change |f x + tau * (sg x + sh x) - (f y + tau * (sg y + sh y))| ≤ _
  push_cast at htau_dg htau_dh ⊢
  rw [Real.coe_toNNReal tau htau]
  linarith

/-- Subgradient norm bound (`main.tex:820`): if $F$ is $L$-Lipschitz and $d \in \partial F(x)$,
then $\|d\| \le L$. -/
theorem norm_le_of_mem_erealSubdifferential_of_lipschitzWith {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L F)
    {x d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ Optimization.erealSubdifferential (fun y ↦ (F y : EReal)) x) :
    ‖d‖ ≤ L := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hsub := mem_erealSubdifferential_coe_iff.mp hd (x + d)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
    have hdist : F (x + d) - F x ≤ (L : ℝ) * ‖d‖ := by
      calc F (x + d) - F x ≤ |F (x + d) - F x| := le_abs_self _
        _ = dist (F (x + d)) (F x) := (Real.dist_eq _ _).symm
        _ ≤ (L : ℝ) * dist (x + d) x := hL.dist_le_mul (x + d) x
        _ = (L : ℝ) * ‖d‖ := by simp [dist_eq_norm]
    have hsq : ‖d‖ * ‖d‖ ≤ (L : ℝ) * ‖d‖ := by linarith [sq ‖d‖]
    exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hd0)

/-- Converse subgradient norm bound (`main.tex:818-820`): a convex function on $\mathbb{R}^n$
whose subgradients all have norm at most $L$ is $L$-Lipschitz. -/
theorem lipschitzWith_of_forall_mem_erealSubdifferential_norm_le {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ F) {L : ℝ≥0}
    (hbound : ∀ x d : EuclideanSpace ℝ (Fin n),
      d ∈ Optimization.erealSubdifferential (fun y ↦ (F y : EReal)) x → ‖d‖ ≤ (L : ℝ)) :
    LipschitzWith L F := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff]
  have hone : ∀ u v : EuclideanSpace ℝ (Fin n), F u - F v ≤ (L : ℝ) * dist u v := by
    intro u v
    obtain ⟨d, hd⟩ := exists_mem_erealSubdifferential_of_convexOn hconv u
    have hsub := mem_erealSubdifferential_coe_iff.mp hd v
    have hnorm : ‖d‖ ≤ (L : ℝ) := hbound u d hd
    calc F u - F v ≤ -⟪d, v - u⟫_ℝ := by linarith
      _ = ⟪d, u - v⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      _ ≤ (L : ℝ) * ‖u - v‖ :=
          (real_inner_le_norm d (u - v)).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      _ = (L : ℝ) * dist u v := by rw [dist_eq_norm]
  exact ⟨hone x y, dist_comm x y ▸ hone y x⟩

/-- Equivalence between $L$-Lipschitz continuity of a convex function on $\mathbb{R}^n$ and the
uniform subgradient bound $\|d\| \le L$ (`main.tex:818-820`). -/
theorem lipschitzWith_iff_forall_mem_erealSubdifferential_norm_le {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ F) (L : ℝ≥0) :
    LipschitzWith L F ↔
      ∀ x d : EuclideanSpace ℝ (Fin n),
        d ∈ Optimization.erealSubdifferential (fun y ↦ (F y : EReal)) x → ‖d‖ ≤ (L : ℝ) :=
  ⟨fun hL _ _ hd ↦ norm_le_of_mem_erealSubdifferential_of_lipschitzWith hL hd,
   fun hbound ↦ lipschitzWith_of_forall_mem_erealSubdifferential_norm_le hconv hbound⟩

/-- Combined Assumption 4.1 norm bound: any multiplier subgradient `IsPenaltySubgrad f g h tau x d`
satisfies $\|d\| \le L_f + \tau(\sum_i L_{g_i} + \sum_j L_{h_j})$. -/
theorem norm_le_of_isPenaltySubgrad {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {Lf : ℝ≥0} {Lg : Fin m → ℝ≥0} {Lh : Fin p → ℝ≥0} {tau : ℝ} (htau : 0 ≤ tau)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith Lf f)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_diff : ∀ i, Differentiable ℝ (g i))
    (hg_lip : ∀ i, LipschitzWith (Lg i) (g i))
    (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j)) (hh_conc : ∀ j, ConcaveOn ℝ Set.univ (h j))
    (hh_diff : ∀ j, Differentiable ℝ (h j)) (hh_lip : ∀ j, LipschitzWith (Lh j) (h j))
    {x d : EuclideanSpace ℝ (Fin n)} (hd : IsPenaltySubgrad f g h tau x d) :
    ‖d‖ ≤ (Lf : ℝ) + tau * ((∑ i : Fin m, (Lg i : ℝ)) + (∑ j : Fin p, (Lh j : ℝ))) := by
  have hmem := isPenaltySubgrad_mem_erealSubdifferential htau hf_conv hf_diff hg_conv hg_diff
    hh_conv hh_conc hh_diff hd
  have hlip := lipschitzWith_exactPenaltyObj htau hf_lip hg_lip hh_lip
  have hle := norm_le_of_mem_erealSubdifferential_of_lipschitzWith hlip hmem
  push_cast at hle
  rwa [Real.coe_toNNReal tau htau] at hle

end Papers.arxiv_2605_16687
