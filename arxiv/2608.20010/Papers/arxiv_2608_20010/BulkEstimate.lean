module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Lepsveridze, Sam Zhang, "Graphs with
   connectivity $3/4 - \varepsilon$ are globally synchronizing", arXiv:2608.20010,
   https://arxiv.org/abs/2608.20010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20010.Defs
public import Papers.arxiv_2608_20010.Clustering

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt

/-!
# Bulk Test Function and Quadratic Form Upper Bound

Definition of the linearized bulk test function $F|_B(v) = i^j (1 + i t_v)$ for $v \in B_j$,
the root-mean-square bulk offset $\sigma$, cluster-pair summation operators, the first-order
adjacent-cluster cancellation identity, and the quadratic form upper bound
$\mathcal{Q}_{B \times B}(F)$.

## Main declarations

- `Papers.arxiv_2608_20010.bulkTestFunc`: the bulk test function $F|_B : V \to \mathbb{C}$.
- `Papers.arxiv_2608_20010.bulkSigma`: the root-mean-square bulk offset $\sigma \ge 0$.
- `Papers.arxiv_2608_20010.sameClusterSum`, `Papers.arxiv_2608_20010.adjClusterSum`,
  `Papers.arxiv_2608_20010.oppClusterSum`, `Papers.arxiv_2608_20010.offsetDiff`:
  same-, adjacent-, and opposite-cluster summation operators and offset differences $\Delta_{uv}$.
- `Papers.arxiv_2608_20010.first_order_condition_bulk`: first-order equilibrium cancellation
  between adjacent clusters.
- `Papers.arxiv_2608_20010.q_b_b_bound_step_1`, `Papers.arxiv_2608_20010.q_b_b_bound_step_2`:
  two-step upper bound on $\mathcal{Q}_{B \times B}(F)$.
- `Papers.arxiv_2608_20010.bulk_bound_main`: main bulk quadratic form bound in terms of
  $\sigma^2$ and $\alpha \beta$.

## Source correspondence

Corresponds to Section `\label{sec:bulk}` (lines 565--803) of
`main.tex` (`arXiv:2608.20010`):
- `\label{eq:test-function-bulk}`: `bulkTestFunc`.
- `\label{lem:first-order-condition}`: `first_order_condition_bulk`.
- `\label{eq:sigma-definition}`: `bulkSigma`.
- `\label{lem:q-b-b-bound-step-1}`: `q_b_b_bound_step_1`.
- `\label{lem:q-b-b-bound-step-2}`: `q_b_b_bound_step_2`.
- `\label{cor:bulk-bound-main}`: `bulk_bound_main`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_20010

/-! ### Bulk test function, root-mean-square offset, and cluster sums -/

section BulkDefs

variable {V : Type*} [Fintype V]

/-- Linearized bulk test function `F|_B(v) = i^j (1 + i t_v)` for `v ∈ B_j`, and `0` outside `B`. -/
noncomputable def bulkTestFunc (θ : V → Real.Angle) (h : ℝ) (v : V) : ℂ :=
  @dite ℂ (∃ j : ZMod 4, v ∈ clusterSet θ h j) (Classical.propDecidable _)
    (fun hv ↦ iPow hv.choose * (1 + Complex.I * (centeredOffset θ h v : ℂ)))
    (fun _ ↦ 0)

theorem bulkTestFunc_def (θ : V → Real.Angle) (h : ℝ) (v : V) :
    bulkTestFunc θ h v =
      @dite ℂ (∃ j : ZMod 4, v ∈ clusterSet θ h j) (Classical.propDecidable _)
        (fun hv ↦ iPow hv.choose * (1 + Complex.I * (centeredOffset θ h v : ℂ)))
        (fun _ ↦ 0) :=
  rfl

theorem bulkTestFunc_eq_of_mem_clusterSet {θ : V → Real.Angle} {h : ℝ} (hh : h < Real.pi / 4)
    {j : ZMod 4} {v : V} (hv : v ∈ clusterSet θ h j) :
    bulkTestFunc θ h v = iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ)) := by
  rw [bulkTestFunc_def]
  have hex : ∃ k : ZMod 4, v ∈ clusterSet θ h k := ⟨j, hv⟩
  rw [dite_eq_left hex]
  have huniq : hex.choose = j := by
    by_contra hne
    have hdisj := disjoint_clusterSet (θ := θ) hh hne
    exact Finset.disjoint_left.mp hdisj hex.choose_spec hv
  rw [huniq]

theorem bulkTestFunc_eq_zero_of_not_mem_bulkSet {θ : V → Real.Angle} {h : ℝ} {v : V}
    (hv : v ∉ bulkSet θ h) :
    bulkTestFunc θ h v = 0 := by
  rw [bulkTestFunc_def]
  have hnex : ¬ ∃ j : ZMod 4, v ∈ clusterSet θ h j := by
    rwa [← mem_bulkSet_iff_exists]
  exact dite_eq_right hnex

/-- Root-mean-square bulk offset `σ = √(|V|⁻¹ ∑_{v ∈ B} t_v^2)`. -/
noncomputable def bulkSigma (θ : V → Real.Angle) (h : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card V : ℝ)⁻¹ * ∑ v ∈ bulkSet θ h, centeredOffset θ h v ^ 2)

theorem bulkSigma_def (θ : V → Real.Angle) (h : ℝ) :
    bulkSigma θ h =
      Real.sqrt ((Fintype.card V : ℝ)⁻¹ * ∑ v ∈ bulkSet θ h, centeredOffset θ h v ^ 2) :=
  rfl

theorem bulkSigma_nonneg (θ : V → Real.Angle) (h : ℝ) : 0 ≤ bulkSigma θ h :=
  Real.sqrt_nonneg _

theorem card_mul_bulkSigma_sq (θ : V → Real.Angle) (h : ℝ) :
    (Fintype.card V : ℝ) * bulkSigma θ h ^ 2 = ∑ v ∈ bulkSet θ h, centeredOffset θ h v ^ 2 := by
  by_cases hcard : Fintype.card V = 0
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    simp [Finset.eq_empty_of_isEmpty (bulkSet θ h)]
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hnonneg :
        0 ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v ∈ bulkSet θ h, centeredOffset θ h v ^ 2 := by
      positivity
    rw [bulkSigma_def, Real.sq_sqrt hnonneg, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

theorem bulkSigma_eq_zero_iff [Nonempty V] (θ : V → Real.Angle) (h : ℝ) :
    bulkSigma θ h = 0 ↔ ∀ v ∈ bulkSet θ h, centeredOffset θ h v = 0 := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sq_eq_zero_iff, ← mul_eq_zero_iff_left hpos.ne', card_mul_bulkSigma_sq,
    Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ sq_nonneg _)]
  simp

/-- Same-cluster double sum `∑_{j=0}^3 ∑_{u ∈ B_j} ∑_{v ∈ B_j} f(u, v)`. -/
noncomputable def sameClusterSum (θ : V → Real.Angle) (h : ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j, f u v

/-- Adjacent-cluster double sum `∑_{j=0}^3 ∑_{u ∈ B_j} ∑_{v ∈ B_{j+1}} f(u, v)`. -/
noncomputable def adjClusterSum (θ : V → Real.Angle) (h : ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1), f u v

/-- Opposite-cluster double sum `∑_{j=0}^3 ∑_{u ∈ B_j} ∑_{v ∈ B_{j+2}} f(u, v)`. -/
noncomputable def oppClusterSum (θ : V → Real.Angle) (h : ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2), f u v

/-- Centered offset difference `Δ_{uv} = t_u - t_v`. -/
noncomputable def offsetDiff (θ : V → Real.Angle) (h : ℝ) (u v : V) : ℝ :=
  centeredOffset θ h u - centeredOffset θ h v

theorem sameClusterSum_def (θ : V → Real.Angle) (h : ℝ) (f : V → V → ℝ) :
    sameClusterSum θ h f =
      ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j, f u v :=
  rfl

theorem adjClusterSum_def (θ : V → Real.Angle) (h : ℝ) (f : V → V → ℝ) :
    adjClusterSum θ h f =
      ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1), f u v :=
  rfl

theorem oppClusterSum_def (θ : V → Real.Angle) (h : ℝ) (f : V → V → ℝ) :
    oppClusterSum θ h f =
      ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2), f u v :=
  rfl

theorem offsetDiff_def (θ : V → Real.Angle) (h : ℝ) (u v : V) :
    offsetDiff θ h u v = centeredOffset θ h u - centeredOffset θ h v :=
  rfl

end BulkDefs

/-! ### Private algebraic, trigonometric, and cluster-sum helpers -/

section Helpers

private lemma sum_zmod4_shift (f : ZMod 4 → ℝ) (a : ZMod 4) :
    ∑ j : ZMod 4, f (j + a) = ∑ j : ZMod 4, f j :=
  Equiv.sum_comp (Equiv.addRight a) f

private lemma sum_zmod4_sub_one (f : ZMod 4 → ℝ) :
    ∑ j : ZMod 4, f (j - 1) = ∑ j : ZMod 4, f j := by
  simp_rw [sub_eq_add_neg]
  exact sum_zmod4_shift f (-1)

private lemma sum_zmod4_eq_four (f : ZMod 4 → ℝ) :
    ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma zmod4_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private lemma sum_zmod4_four_terms (f : ZMod 4 → ℝ) (j : ZMod 4) :
    ∑ k : ZMod 4, f k = f j + f (j + 1) + f (j - 1) + f (j + 2) := by
  rw [sum_zmod4_eq_four]
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 4) + 1 = 1 from rfl, show (0 : ZMod 4) - 1 = 3 from rfl,
      show (0 : ZMod 4) + 2 = 2 from rfl]; ring
  · rw [show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4) - 1 = 0 from rfl,
      show (1 : ZMod 4) + 2 = 3 from rfl]; ring
  · rw [show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) - 1 = 1 from rfl,
      show (2 : ZMod 4) + 2 = 0 from rfl]; ring
  · rw [show (3 : ZMod 4) + 1 = 0 from rfl, show (3 : ZMod 4) - 1 = 2 from rfl,
      show (3 : ZMod 4) + 2 = 1 from rfl]; ring

private lemma zmod4_add_two_add_two (j : ZMod 4) : j + 2 + 2 = j := by
  fin_cases j <;> rfl

private lemma zmod4_sub_one_ne_add_one (j : ZMod 4) : j - 1 ≠ j + 1 := by
  fin_cases j <;> intro h <;> cases h

private lemma zmod4_sub_one_ne_add_two (j : ZMod 4) : j - 1 ≠ j + 2 := by
  fin_cases j <;> intro h <;> cases h

private lemma zmod4_add_one_ne_add_two (j : ZMod 4) : j + 1 ≠ j + 2 := by
  fin_cases j <;> intro h <;> cases h

private lemma zmod4_ne_sub_one (j : ZMod 4) : j ≠ j - 1 := by
  fin_cases j <;> intro h <;> cases h

private lemma zmod4_ne_add_one (j : ZMod 4) : j ≠ j + 1 := by
  fin_cases j <;> intro h <;> cases h

private lemma zmod4_ne_add_two (j : ZMod 4) : j ≠ j + 2 := by
  fin_cases j <;> intro h <;> cases h

private lemma sum_zmod4_mul_shift_one_nonpos {T : ZMod 4 → ℝ}
    (hsum : ∑ j : ZMod 4, T j = 0) :
    ∑ j : ZMod 4, T j * T (j + 1) ≤ 0 := by
  rw [sum_zmod4_eq_four] at hsum ⊢
  rw [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
    show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl]
  have h13 : T 1 + T 3 = -(T 0 + T 2) := by linarith
  have hid : T 0 * T 1 + T 1 * T 2 + T 2 * T 3 + T 3 * T 0 = -(T 0 + T 2) ^ 2 := by
    calc T 0 * T 1 + T 1 * T 2 + T 2 * T 3 + T 3 * T 0
        = (T 0 + T 2) * (T 1 + T 3) := by ring
      _ = (T 0 + T 2) * -(T 0 + T 2) := by rw [h13]
      _ = -(T 0 + T 2) ^ 2 := by ring
  rw [hid]
  nlinarith [sq_nonneg (T 0 + T 2)]

private lemma theta_sub_eq_quarterTurn_sub_add_offsetDiff {V : Type*} [Fintype V]
    {θ : V → Real.Angle} {h : ℝ} (hh : h < Real.pi / 4) {j k : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h k) :
    θ u - θ v = (quarterTurn j - quarterTurn k) + ((offsetDiff θ h u v : ℝ) : Real.Angle) := by
  rw [theta_eq_quarterTurn_add_centeredOffset hh hu,
    theta_eq_quarterTurn_add_centeredOffset hh hv, offsetDiff_def, Real.Angle.coe_sub]
  abel

private lemma sin_theta_sub_same {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h j) :
    Real.Angle.sin (θ u - θ v) = Real.sin (offsetDiff θ h u v) := by
  rw [theta_sub_eq_quarterTurn_sub_add_offsetDiff hh hu hv, sub_self, zero_add, Real.Angle.sin_coe]

private lemma sin_theta_sub_adj_plus {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h (j + 1)) :
    Real.Angle.sin (θ u - θ v) = -Real.cos (offsetDiff θ h u v) := by
  rw [theta_sub_eq_quarterTurn_sub_add_offsetDiff hh hu hv, map_add, sub_add_eq_sub_sub, sub_self,
    zero_sub, quarterTurn_one, ← Real.Angle.coe_neg, ← Real.Angle.coe_add, Real.Angle.sin_coe,
    show -(Real.pi / 2) + offsetDiff θ h u v = offsetDiff θ h u v - Real.pi / 2 by ring,
    Real.sin_sub_pi_div_two]

private lemma sin_theta_sub_adj_minus {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h (j - 1)) :
    Real.Angle.sin (θ u - θ v) = Real.cos (offsetDiff θ h u v) := by
  rw [theta_sub_eq_quarterTurn_sub_add_offsetDiff hh hu hv, map_sub, sub_sub_self,
    quarterTurn_one, ← Real.Angle.coe_add, Real.Angle.sin_coe,
    add_comm (Real.pi / 2), Real.sin_add_pi_div_two]

private lemma sin_theta_sub_opp {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h (j + 2)) :
    Real.Angle.sin (θ u - θ v) = -Real.sin (offsetDiff θ h u v) := by
  rw [theta_sub_eq_quarterTurn_sub_add_offsetDiff hh hu hv, map_add, sub_add_eq_sub_sub, sub_self,
    zero_sub, quarterTurn_two, Real.Angle.neg_coe_pi, add_comm, Real.Angle.sin_add_pi,
    Real.Angle.sin_coe]

private lemma cos_theta_sub_same {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h j) :
    Real.Angle.cos (θ u - θ v) = Real.cos (offsetDiff θ h u v) := by
  rw [theta_sub_eq_quarterTurn_sub_add_offsetDiff hh hu hv, sub_self, zero_add, Real.Angle.cos_coe]

private lemma cos_theta_sub_adj_plus {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h (j + 1)) :
    Real.Angle.cos (θ u - θ v) = Real.sin (offsetDiff θ h u v) := by
  rw [theta_sub_eq_quarterTurn_sub_add_offsetDiff hh hu hv, map_add, sub_add_eq_sub_sub, sub_self,
    zero_sub, quarterTurn_one, ← Real.Angle.coe_neg, ← Real.Angle.coe_add, Real.Angle.cos_coe,
    show -(Real.pi / 2) + offsetDiff θ h u v = offsetDiff θ h u v - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two]

private lemma cos_theta_sub_opp {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h (j + 2)) :
    Real.Angle.cos (θ u - θ v) = -Real.cos (offsetDiff θ h u v) := by
  rw [theta_sub_eq_quarterTurn_sub_add_offsetDiff hh hu hv, map_add, sub_add_eq_sub_sub, sub_self,
    zero_sub, quarterTurn_two, Real.Angle.neg_coe_pi, add_comm, Real.Angle.cos_add_pi,
    Real.Angle.cos_coe]

private lemma norm_bulkTestFunc_sub_sq_same {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h j) :
    ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2 = offsetDiff θ h u v ^ 2 := by
  rw [bulkTestFunc_eq_of_mem_clusterSet hh hu, bulkTestFunc_eq_of_mem_clusterSet hh hv]
  have hdiff : iPow j * (1 + Complex.I * (centeredOffset θ h u : ℂ)) -
      iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ)) =
      iPow j * (Complex.I * ((offsetDiff θ h u v : ℝ) : ℂ)) := by
    rw [offsetDiff_def, Complex.ofReal_sub]
    ring
  rw [hdiff, norm_mul, norm_iPow, one_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma norm_bulkTestFunc_sub_sq_adj {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h (j + 1)) :
    ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2 =
      2 - 2 * offsetDiff θ h u v + (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) := by
  rw [bulkTestFunc_eq_of_mem_clusterSet hh hu, bulkTestFunc_eq_of_mem_clusterSet hh hv, iPow_add,
    iPow_one]
  set z : ℂ := ((1 + centeredOffset θ h v : ℝ) : ℂ) +
    ((centeredOffset θ h u - 1 : ℝ) : ℂ) * Complex.I
  have hdiff : iPow j * (1 + Complex.I * (centeredOffset θ h u : ℂ)) -
      iPow j * Complex.I * (1 + Complex.I * (centeredOffset θ h v : ℂ)) =
      iPow j * z := by
    dsimp [z]
    push_cast
    linear_combination -iPow j * (centeredOffset θ h v : ℂ) * Complex.I_sq
  rw [hdiff, norm_mul, norm_iPow, one_mul, Complex.sq_norm, Complex.normSq_apply]
  have hre : z.re = 1 + centeredOffset θ h v := by simp [z]
  have him : z.im = centeredOffset θ h u - 1 := by simp [z]
  rw [hre, him, offsetDiff_def]
  ring

private lemma norm_bulkTestFunc_sub_sq_opp {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {j : ZMod 4} {u v : V}
    (hu : u ∈ clusterSet θ h j) (hv : v ∈ clusterSet θ h (j + 2)) :
    ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2 =
      4 + (centeredOffset θ h u + centeredOffset θ h v) ^ 2 := by
  rw [bulkTestFunc_eq_of_mem_clusterSet hh hu, bulkTestFunc_eq_of_mem_clusterSet hh hv, iPow_add,
    iPow_two]
  set z : ℂ := ((2 : ℝ) : ℂ) + ((centeredOffset θ h u + centeredOffset θ h v : ℝ) : ℂ) * Complex.I
  have hdiff : iPow j * (1 + Complex.I * (centeredOffset θ h u : ℂ)) -
      iPow j * (-1) * (1 + Complex.I * (centeredOffset θ h v : ℂ)) =
      iPow j * z := by
    dsimp [z]
    push_cast
    ring
  rw [hdiff, norm_mul, norm_iPow, one_mul, Complex.sq_norm, Complex.normSq_apply]
  have hre : z.re = 2 := by simp [z]
  have him : z.im = centeredOffset θ h u + centeredOffset θ h v := by simp [z]
  rw [hre, him]
  ring

private lemma one_sub_sq_half_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
    ring
  have h2 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := Real.sin_sq_le_sq
  linarith

private lemma mul_sin_nonneg_of_abs_le_pi {x : ℝ} (hx : |x| ≤ Real.pi) : 0 ≤ x * Real.sin x := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact mul_nonneg hx0 (Real.sin_nonneg_of_nonneg_of_le_pi hx0 (abs_le.mp hx).2)
  · have hy0 : 0 ≤ -x := by linarith
    have hypi : -x ≤ Real.pi := by linarith [(abs_le.mp hx).1]
    have hsin : Real.sin x ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi hy0 hypi
      rw [Real.sin_neg] at this
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos hx0.le hsin

private lemma mul_sin_le_sq (x : ℝ) : x * Real.sin x ≤ x ^ 2 := by
  calc x * Real.sin x ≤ |x * Real.sin x| := le_abs_self _
    _ = |x| * |Real.sin x| := abs_mul _ _
    _ ≤ |x| * |x| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg x)
    _ = x ^ 2 := by rw [← sq, sq_abs]

private lemma sin_le_mul_cos_add_abs_cube {x : ℝ} (hx : |x| ≤ Real.pi) :
    Real.sin x ≤ x * Real.cos x + |x| ^ 3 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · have hcos := one_sub_sq_half_le_cos x
    have hmul : x * (1 - x ^ 2 / 2) ≤ x * Real.cos x := mul_le_mul_of_nonneg_left hcos hx0
    have hsin : Real.sin x ≤ x := Real.sin_le hx0
    rw [abs_of_nonneg hx0]
    nlinarith [pow_nonneg hx0 3]
  · set y : ℝ := -x
    have hy0 : 0 < y := by dsimp [y]; linarith
    have hx_neg : x = -y := by dsimp [y]; ring
    have habs : |x| = y := by rw [hx_neg, abs_neg, abs_of_pos hy0]
    have hcos_le : x ≤ x * Real.cos x := by
      have hc : Real.cos x ≤ 1 := Real.cos_le_one x
      nlinarith
    rcases le_or_gt y 1 with hy1 | hy1
    · have hgt : y - y ^ 3 / 6 ≤ Real.sin y := (Real.sin_gt_sub_cube hy0).le
      have hsin : Real.sin x = -Real.sin y := by rw [hx_neg, Real.sin_neg]
      rw [habs, hsin]
      nlinarith [pow_pos hy0 3]
    · have hypi : y ≤ Real.pi := by linarith [(abs_le.mp hx).1]
      have hsin_nonpos : Real.sin x ≤ 0 := by
        rw [hx_neg, Real.sin_neg]
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi hy0.le hypi]
      have hy2 : 1 < y ^ 2 := by nlinarith
      have hy3 : y ≤ y ^ 3 := by nlinarith
      rw [habs]
      linarith

private lemma sq_sub_pow_four_le_mul_sin {x : ℝ} (hx : |x| ≤ Real.pi) :
    x ^ 2 - x ^ 4 ≤ x * Real.sin x := by
  rcases le_or_gt |x| 1 with hx1 | hx1
  · rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · set y : ℝ := -x
      have hy0 : 0 < y := by dsimp [y]; linarith
      have hy1 : y ≤ 1 := by simpa [y, abs_of_neg hx0] using hx1
      have hgt : y - y ^ 3 / 6 ≤ Real.sin y := (Real.sin_gt_sub_cube hy0).le
      have hmul : y * (y - y ^ 3 / 6) ≤ y * Real.sin y := mul_le_mul_of_nonneg_left hgt hy0.le
      have hid1 : x * Real.sin x = y * Real.sin y := by
        have : x = -y := by dsimp [y]; ring
        rw [this, Real.sin_neg]
        ring
      have hid2 : x ^ 2 = y ^ 2 ∧ x ^ 4 = y ^ 4 := by
        have : x = -y := by dsimp [y]; ring
        rw [this]
        exact ⟨by ring, by ring⟩
      rw [hid1, hid2.1, hid2.2]
      nlinarith [pow_pos hy0 4]
    · simp
    · have hx1' : x ≤ 1 := (abs_le.mp hx1).2
      have hgt : x - x ^ 3 / 6 ≤ Real.sin x := (Real.sin_gt_sub_cube hx0).le
      have hmul : x * (x - x ^ 3 / 6) ≤ x * Real.sin x := mul_le_mul_of_nonneg_left hgt hx0.le
      nlinarith [pow_pos hx0 4]
  · have h1 : 1 < x ^ 2 := by nlinarith [sq_abs x]
    have hnonpos : x ^ 2 - x ^ 4 ≤ 0 := by nlinarith [sq_nonneg x]
    exact hnonpos.trans (mul_sin_nonneg_of_abs_le_pi hx)

private lemma abs_offsetDiff_le_four_mul {V : Type*} [Fintype V] (θ : V → Real.Angle)
    {h : ℝ} (hh : 0 ≤ h) (u v : V) :
    |offsetDiff θ h u v| ≤ 4 * h := by
  rw [offsetDiff_def]
  calc |centeredOffset θ h u - centeredOffset θ h v|
      ≤ |centeredOffset θ h u| + |centeredOffset θ h v| := abs_sub _ _
    _ ≤ 2 * h + 2 * h :=
        add_le_add (abs_centeredOffset_le_two_mul θ hh u) (abs_centeredOffset_le_two_mul θ hh v)
    _ = 4 * h := by ring

private lemma abs_offsetDiff_le_pi {V : Type*} [Fintype V] (θ : V → Real.Angle)
    {h : ℝ} (hh0 : 0 ≤ h) (hhpi : h < Real.pi / 4) (u v : V) :
    |offsetDiff θ h u v| ≤ Real.pi :=
  (abs_offsetDiff_le_four_mul θ hh0 u v).trans (by linarith)

private lemma sum_bulkSet_sq_add_sq_le {V : Type*} [Fintype V] (θ : V → Real.Angle) (h : ℝ) :
    ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h,
      (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) ≤
      2 * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by
  have h1 : ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h,
      (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) =
      2 * ((bulkSet θ h).card : ℝ) * ∑ u ∈ bulkSet θ h, centeredOffset θ h u ^ 2 := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  rw [h1, ← card_mul_bulkSigma_sq]
  have hcard : ((bulkSet θ h).card : ℝ) ≤ Fintype.card V :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) * bulkSigma θ h ^ 2 := by positivity
  nlinarith

private lemma sum_bulkSet_offsetDiff_sq_le {V : Type*} [Fintype V] (θ : V → Real.Angle) (h : ℝ) :
    ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h, offsetDiff θ h u v ^ 2 ≤
      4 * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by
  have hpt : ∀ u v : V,
      offsetDiff θ h u v ^ 2 ≤ 2 * (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) := by
    intro u v
    rw [offsetDiff_def]
    nlinarith [sq_nonneg (centeredOffset θ h u + centeredOffset θ h v)]
  calc ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h, offsetDiff θ h u v ^ 2
      ≤ ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h,
          (2 * (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2)) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v
    _ = 2 * ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h,
          (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ 2 * (2 * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_bulkSet_sq_add_sq_le θ h) (by norm_num)
    _ = 4 * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by ring

private lemma sameClusterSum_le_bulkSet {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {f : V → V → ℝ} (hf : ∀ u v : V, 0 ≤ f u v) :
    sameClusterSum θ h f ≤ ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h, f u v := by
  rw [sameClusterSum_def]
  calc ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j, f u v
      ≤ ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ bulkSet θ h, f u v :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (clusterSet_subset_bulkSet θ h j)
            (fun v _ _ ↦ hf u v)
    _ = ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h, f u v :=
        (sum_over_bulkSet hh (fun u ↦ ∑ v ∈ bulkSet θ h, f u v)).symm

private lemma adjClusterSum_le_bulkSet {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {f : V → V → ℝ} (hf : ∀ u v : V, 0 ≤ f u v) :
    adjClusterSum θ h f ≤ ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h, f u v := by
  rw [adjClusterSum_def]
  calc ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1), f u v
      ≤ ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ bulkSet θ h, f u v :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (clusterSet_subset_bulkSet θ h (j + 1))
            (fun v _ _ ↦ hf u v)
    _ = ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h, f u v :=
        (sum_over_bulkSet hh (fun u ↦ ∑ v ∈ bulkSet θ h, f u v)).symm

private lemma oppClusterSum_le_bulkSet {V : Type*} [Fintype V] {θ : V → Real.Angle} {h : ℝ}
    (hh : h < Real.pi / 4) {f : V → V → ℝ} (hf : ∀ u v : V, 0 ≤ f u v) :
    oppClusterSum θ h f ≤ ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h, f u v := by
  rw [oppClusterSum_def]
  calc ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2), f u v
      ≤ ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ bulkSet θ h, f u v :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (clusterSet_subset_bulkSet θ h (j + 2))
            (fun v _ _ ↦ hf u v)
    _ = ∑ u ∈ bulkSet θ h, ∑ v ∈ bulkSet θ h, f u v :=
        (sum_over_bulkSet hh (fun u ↦ ∑ v ∈ bulkSet θ h, f u v)).symm

end Helpers

/-! ### First-order cancellation and quadratic form upper bounds on the bulk -/

/-- First-order equilibrium condition summed against centered offsets: the adjacent-cluster sum
`∑_{adj} w_{uv} Δ_{uv} cos Δ_{uv}` cancels up to quadratic sine sums and an `n^2 α β` error. -/
theorem first_order_condition_bulk {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hh : h < Real.pi / 4) (heq : IsEquilibrium G θ) (hclust : IsClustered θ h ρ α β) :
    ∃ R : ℝ, |R| ≤ (Fintype.card V : ℝ) ^ 2 * α * β ∧
      adjClusterSum θ h
          (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.cos (offsetDiff θ h u v)) =
        -(1 / 2 : ℝ) * oppClusterSum θ h
            (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v)) +
          (1 / 2 : ℝ) * sameClusterSum θ h
            (fun u v ↦ adjWeight G u v * offsetDiff θ h u v *
              Real.sin (offsetDiff θ h u v)) + R := by
  let R : ℝ := ∑ u ∈ bulkSet θ h, ∑ v ∈ exceptionalSet θ h,
    centeredOffset θ h u * (adjWeight G u v * Real.Angle.sin (θ u - θ v))
  refine ⟨R, ?_, ?_⟩
  · have hR_le : |R| ≤
        ((exceptionalSet θ h).card : ℝ) * ∑ u ∈ bulkSet θ h, |centeredOffset θ h u| := by
      calc |R|
          ≤ ∑ u ∈ bulkSet θ h, |∑ v ∈ exceptionalSet θ h,
              centeredOffset θ h u * (adjWeight G u v * Real.Angle.sin (θ u - θ v))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ bulkSet θ h, ∑ v ∈ exceptionalSet θ h,
              |centeredOffset θ h u * (adjWeight G u v * Real.Angle.sin (θ u - θ v))| :=
            Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ bulkSet θ h, ∑ _v ∈ exceptionalSet θ h, |centeredOffset θ h u| := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (adjWeight_nonneg G u v)]
            have hw1 : adjWeight G u v ≤ 1 := adjWeight_le_one G u v
            have hsin1 : |Real.Angle.sin (θ u - θ v)| ≤ 1 := by
              rw [← Real.Angle.sin_toReal]
              exact Real.abs_sin_le_one _
            have hprod : adjWeight G u v * |Real.Angle.sin (θ u - θ v)| ≤ 1 := by
              nlinarith [adjWeight_nonneg G u v, abs_nonneg (Real.Angle.sin (θ u - θ v))]
            simpa using mul_le_mul_of_nonneg_left hprod (abs_nonneg (centeredOffset θ h u))
        _ = ((exceptionalSet θ h).card : ℝ) * ∑ u ∈ bulkSet θ h, |centeredOffset θ h u| := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hE := isClustered_exceptionalSet_card_le hclust
    have ht := isClustered_sum_abs_centeredOffset_le hclust
    have hα := isClustered_alpha_nonneg hclust
    have hβ := isClustered_beta_nonneg hclust
    have hB : ((bulkSet θ h).card : ℝ) ≤ Fintype.card V :=
      Nat.cast_le.mpr (Finset.card_le_univ _)
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    calc |R|
        ≤ ((exceptionalSet θ h).card : ℝ) * ∑ u ∈ bulkSet θ h, |centeredOffset θ h u| := hR_le
      _ ≤ (β * (Fintype.card V : ℝ)) * (α * ((bulkSet θ h).card : ℝ)) :=
          mul_le_mul hE ht (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      _ ≤ (β * (Fintype.card V : ℝ)) * (α * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hα) (by positivity)
      _ = (Fintype.card V : ℝ) ^ 2 * α * β := by ring
  · have hzero : ∑ u ∈ bulkSet θ h, centeredOffset θ h u *
        ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) = 0 := by
      simp [(isEquilibrium_def G θ).mp heq]
    have hsplit_v : ∀ (j : ZMod 4) (u : V), u ∈ clusterSet θ h j →
        ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) =
          (∑ v ∈ clusterSet θ h j, adjWeight G u v * Real.sin (offsetDiff θ h u v)) -
          (∑ v ∈ clusterSet θ h (j + 1), adjWeight G u v * Real.cos (offsetDiff θ h u v)) +
          (∑ v ∈ clusterSet θ h (j - 1), adjWeight G u v * Real.cos (offsetDiff θ h u v)) -
          (∑ v ∈ clusterSet θ h (j + 2), adjWeight G u v * Real.sin (offsetDiff θ h u v)) +
          ∑ v ∈ exceptionalSet θ h, adjWeight G u v * Real.Angle.sin (θ u - θ v) := by
      intro j u hu
      rw [sum_univ_eq_bulkSet_add_exceptionalSet θ h, sum_over_bulkSet hh,
        sum_zmod4_four_terms _ j]
      congr 1
      have h0 : ∑ v ∈ clusterSet θ h j, adjWeight G u v * Real.Angle.sin (θ u - θ v) =
          ∑ v ∈ clusterSet θ h j, adjWeight G u v * Real.sin (offsetDiff θ h u v) :=
        Finset.sum_congr rfl fun v hv ↦ by rw [sin_theta_sub_same hh hu hv]
      have h1 : ∑ v ∈ clusterSet θ h (j + 1), adjWeight G u v * Real.Angle.sin (θ u - θ v) =
          -(∑ v ∈ clusterSet θ h (j + 1), adjWeight G u v * Real.cos (offsetDiff θ h u v)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun v hv ↦ by rw [sin_theta_sub_adj_plus hh hu hv]; ring
      have h3 : ∑ v ∈ clusterSet θ h (j - 1), adjWeight G u v * Real.Angle.sin (θ u - θ v) =
          ∑ v ∈ clusterSet θ h (j - 1), adjWeight G u v * Real.cos (offsetDiff θ h u v) :=
        Finset.sum_congr rfl fun v hv ↦ by rw [sin_theta_sub_adj_minus hh hu hv]
      have h2 : ∑ v ∈ clusterSet θ h (j + 2), adjWeight G u v * Real.Angle.sin (θ u - θ v) =
          -(∑ v ∈ clusterSet θ h (j + 2), adjWeight G u v * Real.sin (offsetDiff θ h u v)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun v hv ↦ by rw [sin_theta_sub_opp hh hu hv]; ring
      rw [h0, h1, h3, h2]
      ring
    have hexpand : ∑ u ∈ bulkSet θ h, centeredOffset θ h u *
          ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) =
        (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
          centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)) -
        (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1),
          centeredOffset θ h u * adjWeight G u v * Real.cos (offsetDiff θ h u v)) +
        (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j - 1),
          centeredOffset θ h u * adjWeight G u v * Real.cos (offsetDiff θ h u v)) -
        (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
          centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)) + R := by
      dsimp [R]
      rw [sum_over_bulkSet hh]
      have hterm : ∀ j : ZMod 4, ∑ u ∈ clusterSet θ h j, centeredOffset θ h u *
            ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) =
          (∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
            centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)) -
          (∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1),
            centeredOffset θ h u * adjWeight G u v * Real.cos (offsetDiff θ h u v)) +
          (∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j - 1),
            centeredOffset θ h u * adjWeight G u v * Real.cos (offsetDiff θ h u v)) -
          (∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
            centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)) +
          ∑ u ∈ clusterSet θ h j, ∑ v ∈ exceptionalSet θ h,
            centeredOffset θ h u * (adjWeight G u v * Real.Angle.sin (θ u - θ v)) := by
        intro j
        calc ∑ u ∈ clusterSet θ h j, centeredOffset θ h u *
              ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v)
            = ∑ u ∈ clusterSet θ h j, (
                (∑ v ∈ clusterSet θ h j,
                  centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)) -
                (∑ v ∈ clusterSet θ h (j + 1),
                  centeredOffset θ h u * adjWeight G u v * Real.cos (offsetDiff θ h u v)) +
                (∑ v ∈ clusterSet θ h (j - 1),
                  centeredOffset θ h u * adjWeight G u v * Real.cos (offsetDiff θ h u v)) -
                (∑ v ∈ clusterSet θ h (j + 2),
                  centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)) +
                ∑ v ∈ exceptionalSet θ h,
                  centeredOffset θ h u * (adjWeight G u v * Real.Angle.sin (θ u - θ v))) := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              rw [hsplit_v j u hu]
              simp only [mul_add, mul_sub, Finset.mul_sum, mul_assoc]
          _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_over_bulkSet hh]
    have hsame : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
          centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v) =
        (1 / 2 : ℝ) * sameClusterSum θ h
          (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v)) := by
      have hswap : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
            centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v) =
          -(∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
            centeredOffset θ h v * adjWeight G u v * Real.sin (offsetDiff θ h u v)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [adjWeight_symm G v u, offsetDiff_def, offsetDiff_def,
          show centeredOffset θ h v - centeredOffset θ h u =
            -(centeredOffset θ h u - centeredOffset θ h v) by ring, Real.sin_neg]
        ring
      rw [sameClusterSum_def]
      have hadd : 2 * ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
            centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v) =
          ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
            adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v) := by
        calc 2 * ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
              centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)
            = (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
                centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)) -
              (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
                centeredOffset θ h v * adjWeight G u v * Real.sin (offsetDiff θ h u v)) := by
              linarith
          _ = ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
                adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v) := by
              simp only [← Finset.sum_sub_distrib, offsetDiff_def]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
                Finset.sum_congr rfl fun v _ ↦ by ring
      linarith
    have hopp : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
          centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v) =
        (1 / 2 : ℝ) * oppClusterSum θ h
          (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v)) := by
      have hswap : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
            centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v) =
          -(∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
            centeredOffset θ h v * adjWeight G u v * Real.sin (offsetDiff θ h u v)) := by
        rw [← sum_zmod4_shift _ 2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zmod4_add_two_add_two, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [adjWeight_symm G v u, offsetDiff_def, offsetDiff_def,
          show centeredOffset θ h v - centeredOffset θ h u =
            -(centeredOffset θ h u - centeredOffset θ h v) by ring, Real.sin_neg]
        ring
      rw [oppClusterSum_def]
      have hadd : 2 * ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
            centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v) =
          ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
            adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v) := by
        calc 2 * ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
              centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)
            = (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
                centeredOffset θ h u * adjWeight G u v * Real.sin (offsetDiff θ h u v)) -
              (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
                centeredOffset θ h v * adjWeight G u v * Real.sin (offsetDiff θ h u v)) := by
              linarith
          _ = ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
                adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v) := by
              simp only [← Finset.sum_sub_distrib, offsetDiff_def]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
                Finset.sum_congr rfl fun v _ ↦ by ring
      linarith
    have hadj : (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j - 1),
            centeredOffset θ h u * adjWeight G u v * Real.cos (offsetDiff θ h u v)) -
          (∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1),
            centeredOffset θ h u * adjWeight G u v * Real.cos (offsetDiff θ h u v)) =
        -adjClusterSum θ h
          (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.cos (offsetDiff θ h u v)) := by
      have hswap : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j - 1),
            centeredOffset θ h u * adjWeight G u v * Real.cos (offsetDiff θ h u v) =
          ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1),
            centeredOffset θ h v * adjWeight G u v * Real.cos (offsetDiff θ h u v) := by
        rw [← sum_zmod4_shift _ 1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj1 : j + 1 - 1 = j := by ring
        rw [hj1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [adjWeight_symm G v u, offsetDiff_def, offsetDiff_def,
          show centeredOffset θ h v - centeredOffset θ h u =
            -(centeredOffset θ h u - centeredOffset θ h v) by ring, Real.cos_neg]
      rw [hswap, adjClusterSum_def, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [offsetDiff_def]
      ring
    linarith

private lemma quadForm_bulk_expansion {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : V → Real.Angle} {h : ℝ} (hh : h < Real.pi / 4) :
    quadForm G θ (bulkSet θ h) (bulkSet θ h) (bulkTestFunc θ h) =
      sameClusterSum θ h
          (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 2 * Real.cos (offsetDiff θ h u v)) +
        4 * adjClusterSum θ h (fun u v ↦ adjWeight G u v * Real.sin (offsetDiff θ h u v)) -
        4 * adjClusterSum θ h
          (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v)) +
        2 * adjClusterSum θ h (fun u v ↦ adjWeight G u v *
          (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) * Real.sin (offsetDiff θ h u v)) -
        oppClusterSum θ h (fun u v ↦ adjWeight G u v *
          (4 + (centeredOffset θ h u + centeredOffset θ h v) ^ 2) *
            Real.cos (offsetDiff θ h u v)) := by
  rw [quadForm_def, sum_over_bulkSet hh]
  simp_rw [sum_over_bulkSet hh]
  have hinner : ∀ j : ZMod 4,
      (∑ u ∈ clusterSet θ h j, ∑ k : ZMod 4, ∑ v ∈ clusterSet θ h k,
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2) =
      (∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2) +
      (∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1),
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2) +
      (∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j - 1),
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2) +
      (∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2) := by
    intro j
    simp_rw [sum_zmod4_four_terms _ j, Finset.sum_add_distrib]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hsame : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h j,
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2 =
      sameClusterSum θ h
        (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 2 * Real.cos (offsetDiff θ h u v)) := by
    rw [sameClusterSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u hu ↦
      Finset.sum_congr rfl fun v hv ↦ ?_
    rw [cos_theta_sub_same hh hu hv, norm_bulkTestFunc_sub_sq_same hh hu hv]
    ring
  have hadj_plus : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1),
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2 =
      2 * adjClusterSum θ h (fun u v ↦ adjWeight G u v * Real.sin (offsetDiff θ h u v)) -
      2 * adjClusterSum θ h
        (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v)) +
      adjClusterSum θ h (fun u v ↦ adjWeight G u v *
        (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) * Real.sin (offsetDiff θ h u v)) := by
    simp only [adjClusterSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u hu ↦
      Finset.sum_congr rfl fun v hv ↦ ?_
    rw [cos_theta_sub_adj_plus hh hu hv, norm_bulkTestFunc_sub_sq_adj hh hu hv]
    ring
  have hadj_minus : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j - 1),
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2 =
      ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 1),
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2 := by
    rw [← sum_zmod4_shift _ 1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : j + 1 - 1 = j := by ring
    rw [hj1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [adjWeight_symm G v u, show θ v - θ u = -(θ u - θ v) by abel, Real.Angle.cos_neg,
      norm_sub_rev]
  have hopp : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
        adjWeight G u v * Real.Angle.cos (θ u - θ v) *
          ‖bulkTestFunc θ h u - bulkTestFunc θ h v‖ ^ 2 =
      -oppClusterSum θ h (fun u v ↦ adjWeight G u v *
        (4 + (centeredOffset θ h u + centeredOffset θ h v) ^ 2) *
          Real.cos (offsetDiff θ h u v)) := by
    rw [oppClusterSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [cos_theta_sub_opp hh hu hv, norm_bulkTestFunc_sub_sq_opp hh hu hv]
    ring
  rw [hsame, hadj_minus, hadj_plus, hopp]
  ring

/-- Step 1 of the bulk quadratic form upper bound, using the
first-order adjacent-cluster cancellation to eliminate linear `Δ_{uv}` terms. -/
theorem q_b_b_bound_step_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : V → Real.Angle} {h ρ α β : ℝ}
    (hh : h < Real.pi / 4) (heq : IsEquilibrium G θ) (hclust : IsClustered θ h ρ α β) :
    quadForm G θ (bulkSet θ h) (bulkSet θ h) (bulkTestFunc θ h) ≤
      3 * sameClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) -
        4 * adjClusterSum θ h (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 2) -
        (4 - 336 * h ^ 2) * oppClusterSum θ h (fun u v ↦ adjWeight G u v) +
        336 * (Fintype.card V : ℝ) ^ 2 * (α * β + h * bulkSigma θ h ^ 2) := by
  have hh0 : 0 ≤ h := hclust.1.1
  have hα0 : 0 ≤ α := isClustered_alpha_nonneg hclust
  have hβ0 : 0 ≤ β := isClustered_beta_nonneg hclust
  obtain ⟨R, hR_abs, hR_eq⟩ := first_order_condition_bulk hh heq hclust
  have hR_le : R ≤ (Fintype.card V : ℝ) ^ 2 * α * β := (le_abs_self R).trans hR_abs
  have hdiff_sq_ub := sum_bulkSet_offsetDiff_sq_le θ h
  have hsq_sum_ub := sum_bulkSet_sq_add_sq_le θ h
  have ht1 : sameClusterSum θ h
        (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 2 * Real.cos (offsetDiff θ h u v)) ≤
      sameClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) := by
    rw [sameClusterSum_def, sameClusterSum_def]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    have hw : adjWeight G u v ≤ 1 := adjWeight_le_one G u v
    have hc : Real.cos (offsetDiff θ h u v) ≤ 1 := Real.cos_le_one _
    have hw0 : 0 ≤ adjWeight G u v := adjWeight_nonneg G u v
    have hstep1 : adjWeight G u v * offsetDiff θ h u v ^ 2 * Real.cos (offsetDiff θ h u v) ≤
        adjWeight G u v * offsetDiff θ h u v ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    nlinarith [sq_nonneg (offsetDiff θ h u v)]
  have ht2 : 4 * adjClusterSum θ h (fun u v ↦ adjWeight G u v * Real.sin (offsetDiff θ h u v)) ≤
      2 * sameClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) +
        4 * (Fintype.card V : ℝ) ^ 2 * α * β +
        64 * h * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by
    have hsin_step : adjClusterSum θ h (fun u v ↦ adjWeight G u v * Real.sin (offsetDiff θ h u v)) ≤
        adjClusterSum θ h
          (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.cos (offsetDiff θ h u v)) +
        adjClusterSum θ h (fun u v ↦ adjWeight G u v * |offsetDiff θ h u v| ^ 3) := by
      rw [adjClusterSum_def, adjClusterSum_def, adjClusterSum_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsin := sin_le_mul_cos_add_abs_cube (abs_offsetDiff_le_pi θ hh0 hh u v)
      have hw0 := adjWeight_nonneg G u v
      nlinarith
    have hopp_nonneg : 0 ≤ oppClusterSum θ h
        (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v)) := by
      rw [oppClusterSum_def]
      refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
      have hms := mul_sin_nonneg_of_abs_le_pi (abs_offsetDiff_le_pi θ hh0 hh u v)
      have hw0 := adjWeight_nonneg G u v
      nlinarith
    have hsame_ub : sameClusterSum θ h
          (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v)) ≤
        sameClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) := by
      rw [sameClusterSum_def, sameClusterSum_def]
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      have hms := mul_sin_le_sq (offsetDiff θ h u v)
      have hw0 := adjWeight_nonneg G u v
      have hw1 := adjWeight_le_one G u v
      nlinarith [sq_nonneg (offsetDiff θ h u v)]
    have hcube_ub : adjClusterSum θ h (fun u v ↦ adjWeight G u v * |offsetDiff θ h u v| ^ 3) ≤
        16 * h * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by
      have h1 : adjClusterSum θ h (fun u v ↦ adjWeight G u v * |offsetDiff θ h u v| ^ 3) ≤
          4 * h * adjClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) := by
        rw [adjClusterSum_def, adjClusterSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hd := abs_offsetDiff_le_four_mul θ hh0 u v
        have hw1 := adjWeight_le_one G u v
        have hsq : |offsetDiff θ h u v| ^ 2 = offsetDiff θ h u v ^ 2 := sq_abs _
        have hcube : |offsetDiff θ h u v| ^ 3 ≤ 4 * h * offsetDiff θ h u v ^ 2 := by
          rw [pow_succ', hsq]
          exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
        have hw_le : adjWeight G u v * |offsetDiff θ h u v| ^ 3 ≤ |offsetDiff θ h u v| ^ 3 := by
          simpa using mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ |offsetDiff θ h u v| ^ 3)
        linarith
      have h2 := adjClusterSum_le_bulkSet (θ := θ) hh (fun u v ↦ sq_nonneg (offsetDiff θ h u v))
      nlinarith
    linarith
  have ht3 : -4 * adjClusterSum θ h
        (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v)) ≤
      -4 * adjClusterSum θ h (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 2) +
        256 * h * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by
    have hlow : adjClusterSum θ h (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 2) -
          adjClusterSum θ h (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 4) ≤
        adjClusterSum θ h
          (fun u v ↦ adjWeight G u v * offsetDiff θ h u v * Real.sin (offsetDiff θ h u v)) := by
      rw [adjClusterSum_def, adjClusterSum_def, adjClusterSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsq4 := sq_sub_pow_four_le_mul_sin (abs_offsetDiff_le_pi θ hh0 hh u v)
      have hw0 := adjWeight_nonneg G u v
      nlinarith
    have h4_ub : adjClusterSum θ h (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 4) ≤
        64 * h * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by
      have h1 : adjClusterSum θ h (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 4) ≤
          16 * h * adjClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) := by
        rw [adjClusterSum_def, adjClusterSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hd := abs_offsetDiff_le_four_mul θ hh0 u v
        have hsq : offsetDiff θ h u v ^ 2 ≤ (4 * h) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        have hh1 : h ≤ 1 := by linarith [Real.pi_lt_four]
        have hw1 := adjWeight_le_one G u v
        have hsq16 : offsetDiff θ h u v ^ 2 ≤ 16 * h := by nlinarith
        have hpow4 : offsetDiff θ h u v ^ 4 ≤ 16 * h * offsetDiff θ h u v ^ 2 := by
          have h4 : offsetDiff θ h u v ^ 4 =
              offsetDiff θ h u v ^ 2 * offsetDiff θ h u v ^ 2 := by ring
          rw [h4]
          exact mul_le_mul_of_nonneg_right hsq16 (sq_nonneg _)
        have hw_le : adjWeight G u v * offsetDiff θ h u v ^ 4 ≤ offsetDiff θ h u v ^ 4 := by
          simpa using mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ offsetDiff θ h u v ^ 4)
        linarith
      have h2 := adjClusterSum_le_bulkSet (θ := θ) hh (fun u v ↦ sq_nonneg (offsetDiff θ h u v))
      nlinarith
    linarith
  have ht4 : 2 * adjClusterSum θ h (fun u v ↦ adjWeight G u v *
        (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) * Real.sin (offsetDiff θ h u v)) ≤
      16 * h * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by
    have h1 : adjClusterSum θ h (fun u v ↦ adjWeight G u v *
          (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) * Real.sin (offsetDiff θ h u v)) ≤
        4 * h * adjClusterSum θ h
          (fun u v ↦ centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) := by
      rw [adjClusterSum_def, adjClusterSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsin : Real.sin (offsetDiff θ h u v) ≤ 4 * h :=
        (le_abs_self _).trans (Real.abs_sin_le_abs.trans (abs_offsetDiff_le_four_mul θ hh0 u v))
      have hw1 := adjWeight_le_one G u v
      have hsq0 : 0 ≤ centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2 := by positivity
      have hstep1 : adjWeight G u v * (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) *
            Real.sin (offsetDiff θ h u v) ≤
          adjWeight G u v * (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) * (4 * h) :=
        mul_le_mul_of_nonneg_left hsin (mul_nonneg (adjWeight_nonneg G u v) hsq0)
      have hstep2 :
          adjWeight G u v * (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) * (4 * h) ≤
            1 * (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) * (4 * h) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hw1 hsq0) (by positivity)
      linarith
    have h2 := adjClusterSum_le_bulkSet (θ := θ) hh
      (fun u v ↦ by positivity : ∀ u v : V, 0 ≤ centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2)
    nlinarith
  have ht5 : -oppClusterSum θ h (fun u v ↦ adjWeight G u v *
        (4 + (centeredOffset θ h u + centeredOffset θ h v) ^ 2) *
          Real.cos (offsetDiff θ h u v)) ≤
      -(4 - 336 * h ^ 2) * oppClusterSum θ h (fun u v ↦ adjWeight G u v) := by
    rw [oppClusterSum_def, oppClusterSum_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hcos_lb : 1 - 8 * h ^ 2 ≤ Real.cos (offsetDiff θ h u v) := by
      have hd := abs_offsetDiff_le_four_mul θ hh0 u v
      have hsq : offsetDiff θ h u v ^ 2 ≤ (4 * h) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      linarith [one_sub_sq_half_le_cos (offsetDiff θ h u v)]
    have hsum_sq : (centeredOffset θ h u + centeredOffset θ h v) ^ 2 ≤ 16 * h ^ 2 := by
      have h1 := abs_centeredOffset_le_two_mul θ hh0 u
      have h2 := abs_centeredOffset_le_two_mul θ hh0 v
      have habs : |centeredOffset θ h u + centeredOffset θ h v| ≤ 4 * h :=
        (abs_add_le _ _).trans (by linarith)
      rw [← sq_abs]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) habs 2]
    have hh1 : h ^ 2 ≤ 1 := by nlinarith [Real.pi_lt_four]
    have hw0 := adjWeight_nonneg G u v
    have hprod : 4 - 336 * h ^ 2 ≤
        (4 + (centeredOffset θ h u + centeredOffset θ h v) ^ 2) *
          Real.cos (offsetDiff θ h u v) := by
      nlinarith [sq_nonneg (centeredOffset θ h u + centeredOffset θ h v), sq_nonneg h]
    nlinarith
  rw [quadForm_bulk_expansion G hh]
  have herr : 4 * (Fintype.card V : ℝ) ^ 2 * α * β +
        (64 + 256 + 16) * h * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 ≤
      336 * (Fintype.card V : ℝ) ^ 2 * (α * β + h * bulkSigma θ h ^ 2) := by
    have h1 : 0 ≤ (Fintype.card V : ℝ) ^ 2 * α * β := by positivity
    nlinarith
  linarith

/-- Step 2 of the bulk quadratic form upper bound:
combinatorial variance and degree-complement bound for `h` sufficiently small. -/
theorem q_b_b_bound_step_2 (C₁ : ℝ) :
    ∃ h_step2 C₂ : ℝ, 0 < h_step2 ∧ 0 < C₂ ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {θ : V → Real.Angle} {h ρ α β η : ℝ},
        0 ≤ h → h ≤ h_step2 → h < Real.pi / 4 →
          IsClustered θ h ρ α β → 0 ≤ η → 3 / 4 - η ≤ connectivity G →
          3 * sameClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) -
            4 * adjClusterSum θ h (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 2) -
            (4 - C₁ * h ^ 2) * oppClusterSum θ h (fun u v ↦ adjWeight G u v) ≤
            (-1 / 2 + C₂ * ρ + C₂ * η) * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by
  let M : ℝ := max C₁ 0 + 32
  have hM_pos : 0 < M := by dsimp [M]; positivity [le_max_right C₁ 0]
  refine ⟨1 / Real.sqrt M, 22, by positivity, by norm_num, ?_⟩
  intro V _ G _ θ h ρ α β η hh0 hh_step hhpi hclust hη hμ
  classical
  by_cases hemp : IsEmpty V
  · simp [Finset.eq_empty_of_isEmpty, sameClusterSum_def, adjClusterSum_def, oppClusterSum_def]
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    let n : ℝ := Fintype.card V
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    let T : ZMod 4 → ℝ := fun j ↦ ∑ u ∈ clusterSet θ h j, centeredOffset θ h u
    let S2 : ZMod 4 → ℝ := fun j ↦ ∑ u ∈ clusterSet θ h j, centeredOffset θ h u ^ 2
    have hT_sum : ∑ j : ZMod 4, T j = 0 := by
      dsimp [T]
      rw [← sum_over_bulkSet hhpi]
      exact sum_centeredOffset_eq_zero θ h
    have hS2_sum : ∑ j : ZMod 4, S2 j = n * bulkSigma θ h ^ 2 := by
      dsimp [S2, n]
      rw [← sum_over_bulkSet hhpi, card_mul_bulkSigma_sq]
    have hS2_nonneg : ∀ j : ZMod 4, 0 ≤ S2 j :=
      fun j ↦ Finset.sum_nonneg fun u _ ↦ sq_nonneg _
    have hpair_expand : ∀ j k : ZMod 4,
        ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h k, offsetDiff θ h u v ^ 2 =
          ((clusterSet θ h k).card : ℝ) * S2 j + ((clusterSet θ h j).card : ℝ) * S2 k -
            2 * T j * T k := by
      intro j k
      have hsq : ∀ u v : V, offsetDiff θ h u v ^ 2 =
          centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2 -
            2 * centeredOffset θ h u * centeredOffset θ h v := by
        intro u v
        rw [offsetDiff_def]
        ring
      simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcross : ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h k,
            2 * centeredOffset θ h u * centeredOffset θ h v =
          2 * T j * T k := by
        dsimp [T]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hcross]
      dsimp [S2]
      rw [← Finset.mul_sum]
    have hsame_ub : sameClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) ≤
        (1 / 2 + 2 * ρ) * n ^ 2 * bulkSigma θ h ^ 2 - 2 * ∑ j : ZMod 4, T j ^ 2 := by
      rw [sameClusterSum_def]
      simp_rw [hpair_expand, Finset.sum_sub_distrib]
      have h1 : ∑ j : ZMod 4, (((clusterSet θ h j).card : ℝ) * S2 j +
            ((clusterSet θ h j).card : ℝ) * S2 j) ≤
          (1 / 2 + 2 * ρ) * n ^ 2 * bulkSigma θ h ^ 2 := by
        calc ∑ j : ZMod 4, (((clusterSet θ h j).card : ℝ) * S2 j +
              ((clusterSet θ h j).card : ℝ) * S2 j)
            ≤ ∑ j : ZMod 4, (((1 / 4 + ρ) * n) * S2 j + ((1 / 4 + ρ) * n) * S2 j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hc := isClustered_clusterSet_card_le hclust j
              change ((clusterSet θ h j).card : ℝ) ≤ (1 / 4 + ρ) * n at hc
              nlinarith [hS2_nonneg j]
          _ = (1 / 2 + 2 * ρ) * n * ∑ j : ZMod 4, S2 j := by
              simp_rw [← add_mul, mul_comm _ (S2 _), ← Finset.sum_mul]
              ring
          _ = (1 / 2 + 2 * ρ) * n ^ 2 * bulkSigma θ h ^ 2 := by rw [hS2_sum]; ring
      have h2 : ∑ j : ZMod 4, 2 * T j * T j = 2 * ∑ j : ZMod 4, T j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hadj_lb : (1 / 2 - 2 * ρ) * n ^ 2 * bulkSigma θ h ^ 2 -
          2 * ∑ j : ZMod 4, T j * T (j + 1) ≤
        adjClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) := by
      rw [adjClusterSum_def]
      simp_rw [hpair_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hshift : ∑ j : ZMod 4, ((clusterSet θ h j).card : ℝ) * S2 (j + 1) =
          ∑ j : ZMod 4, ((clusterSet θ h (j - 1)).card : ℝ) * S2 j := by
        rw [← sum_zmod4_sub_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj1 : j - 1 + 1 = j := by ring
        rw [hj1]
      rw [hshift, ← Finset.sum_add_distrib]
      have h1 : (1 / 2 - 2 * ρ) * n ^ 2 * bulkSigma θ h ^ 2 ≤
          ∑ j : ZMod 4, (((clusterSet θ h (j + 1)).card : ℝ) * S2 j +
            ((clusterSet θ h (j - 1)).card : ℝ) * S2 j) := by
        calc (1 / 2 - 2 * ρ) * n ^ 2 * bulkSigma θ h ^ 2
            = (1 / 2 - 2 * ρ) * n * ∑ j : ZMod 4, S2 j := by rw [hS2_sum]; ring
          _ = ∑ j : ZMod 4, (((1 / 4 - ρ) * n) * S2 j + ((1 / 4 - ρ) * n) * S2 j) := by
              simp_rw [← add_mul, mul_comm _ (S2 _), ← Finset.sum_mul]
              ring
          _ ≤ ∑ j : ZMod 4, (((clusterSet θ h (j + 1)).card : ℝ) * S2 j +
                ((clusterSet θ h (j - 1)).card : ℝ) * S2 j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hc1 := isClustered_clusterSet_card_ge hclust (j + 1)
              have hc3 := isClustered_clusterSet_card_ge hclust (j - 1)
              change (1 / 4 - ρ) * n ≤ ((clusterSet θ h (j + 1)).card : ℝ) at hc1
              change (1 / 4 - ρ) * n ≤ ((clusterSet θ h (j - 1)).card : ℝ) at hc3
              nlinarith [hS2_nonneg j]
      have h2 : ∑ j : ZMod 4, 2 * T j * T (j + 1) = 2 * ∑ j : ZMod 4, T j * T (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hT_sq_nonneg : 0 ≤ ∑ j : ZMod 4, T j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hT_adj_nonpos := sum_zmod4_mul_shift_one_nonpos hT_sum
    have hmain_diff : 3 * sameClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) -
          4 * adjClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) ≤
        (-1 / 2 + 14 * ρ) * n ^ 2 * bulkSigma θ h ^ 2 := by
      linarith
    have hcomp_row : ∀ (j : ZMod 4) (u : V), u ∈ clusterSet θ h j →
        ∑ v ∈ clusterSet θ h (j - 1) ∪ clusterSet θ h (j + 1), (1 - adjWeight G u v) ≤
          (η + ρ) * n + ∑ v ∈ clusterSet θ h (j + 2), adjWeight G u v := by
      intro j u hu
      have hdisj_adj : Disjoint (clusterSet θ h (j - 1)) (clusterSet θ h (j + 1)) :=
        disjoint_clusterSet hhpi (zmod4_sub_one_ne_add_one j)
      have hdisj_opp : Disjoint (clusterSet θ h (j - 1) ∪ clusterSet θ h (j + 1))
          (clusterSet θ h (j + 2)) := by
        rw [Finset.disjoint_union_left]
        exact ⟨disjoint_clusterSet hhpi (zmod4_sub_one_ne_add_two j),
          disjoint_clusterSet hhpi (zmod4_add_one_ne_add_two j)⟩
      let S3 : Finset V := (clusterSet θ h (j - 1) ∪ clusterSet θ h (j + 1)) ∪
        clusterSet θ h (j + 2)
      have hu_not_S3 : u ∉ S3 := by
        intro huS3
        rcases Finset.mem_union.mp huS3 with hu13 | hu2
        · rcases Finset.mem_union.mp hu13 with hu3 | hu1
          · exact Finset.disjoint_left.mp
              (disjoint_clusterSet hhpi (zmod4_ne_sub_one j)) hu hu3
          · exact Finset.disjoint_left.mp
              (disjoint_clusterSet hhpi (zmod4_ne_add_one j)) hu hu1
        · exact Finset.disjoint_left.mp (disjoint_clusterSet hhpi (zmod4_ne_add_two j)) hu hu2
      have hS3_eq : ∑ v ∈ S3, (1 - adjWeight G u v) =
          ∑ v ∈ S3, (1 - loopAdjWeight G u v) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have huv : u ≠ v := fun h_eq ↦ hu_not_S3 (h_eq ▸ hv)
        rw [loopAdjWeight_eq_adjWeight_of_ne G huv]
      have hS3_le_univ : ∑ v ∈ S3, (1 - loopAdjWeight G u v) ≤
          ∑ v : V, (1 - loopAdjWeight G u v) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S3)
          (fun v _ _ ↦ one_sub_loopAdjWeight_nonneg G u v)
      have hdeg := sum_one_sub_loopAdjWeight_le G hμ u
      change ∑ v : V, (1 - loopAdjWeight G u v) ≤ (1 - (3 / 4 - η)) * n at hdeg
      have hS3_split : ∑ v ∈ S3, (1 - adjWeight G u v) =
          (∑ v ∈ clusterSet θ h (j - 1) ∪ clusterSet θ h (j + 1), (1 - adjWeight G u v)) +
          (((clusterSet θ h (j + 2)).card : ℝ) -
            ∑ v ∈ clusterSet θ h (j + 2), adjWeight G u v) := by
        dsimp [S3]
        rw [Finset.sum_union hdisj_opp]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc2 := isClustered_clusterSet_card_ge hclust (j + 2)
      change (1 / 4 - ρ) * n ≤ ((clusterSet θ h (j + 2)).card : ℝ) at hc2
      linarith
    have hcomp_ub : adjClusterSum θ h (fun u v ↦ (1 - adjWeight G u v) * offsetDiff θ h u v ^ 2) ≤
        2 * (η + ρ) * n ^ 2 * bulkSigma θ h ^ 2 +
          8 * h ^ 2 * oppClusterSum θ h (fun u v ↦ adjWeight G u v) := by
      have h1 : adjClusterSum θ h (fun u v ↦ (1 - adjWeight G u v) * offsetDiff θ h u v ^ 2) ≤
          2 * adjClusterSum θ h (fun u v ↦ (1 - adjWeight G u v) * centeredOffset θ h u ^ 2) +
          2 * adjClusterSum θ h (fun u v ↦ (1 - adjWeight G u v) * centeredOffset θ h v ^ 2) := by
        simp only [adjClusterSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum fun v _ ↦ ?_
        have hw1 := one_sub_adjWeight_nonneg G u v
        have hsq : offsetDiff θ h u v ^ 2 ≤
            2 * (centeredOffset θ h u ^ 2 + centeredOffset θ h v ^ 2) := by
          rw [offsetDiff_def]
          nlinarith [sq_nonneg (centeredOffset θ h u + centeredOffset θ h v)]
        nlinarith
      have h2 : adjClusterSum θ h (fun u v ↦ (1 - adjWeight G u v) * centeredOffset θ h v ^ 2) =
          ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j - 1),
            (1 - adjWeight G u v) * centeredOffset θ h u ^ 2 := by
        rw [adjClusterSum_def, ← sum_zmod4_sub_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj1 : j - 1 + 1 = j := by ring
        rw [hj1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [adjWeight_symm G v u]
      have h3 : adjClusterSum θ h (fun u v ↦ (1 - adjWeight G u v) * centeredOffset θ h u ^ 2) +
            adjClusterSum θ h (fun u v ↦ (1 - adjWeight G u v) * centeredOffset θ h v ^ 2) =
          ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, centeredOffset θ h u ^ 2 *
            ∑ v ∈ clusterSet θ h (j - 1) ∪ clusterSet θ h (j + 1), (1 - adjWeight G u v) := by
        rw [h2, adjClusterSum_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hdisj_adj : Disjoint (clusterSet θ h (j - 1)) (clusterSet θ h (j + 1)) :=
          disjoint_clusterSet hhpi (zmod4_sub_one_ne_add_one j)
        rw [Finset.sum_union hdisj_adj, add_comm, mul_add, Finset.mul_sum, Finset.mul_sum]
        refine congr_arg₂ (· + ·)
          (Finset.sum_congr rfl fun v _ ↦ mul_comm _ _)
          (Finset.sum_congr rfl fun v _ ↦ mul_comm _ _)
      have h4 : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, centeredOffset θ h u ^ 2 *
            ∑ v ∈ clusterSet θ h (j - 1) ∪ clusterSet θ h (j + 1), (1 - adjWeight G u v) ≤
          (η + ρ) * n ^ 2 * bulkSigma θ h ^ 2 +
            4 * h ^ 2 * oppClusterSum θ h (fun u v ↦ adjWeight G u v) := by
        calc ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, centeredOffset θ h u ^ 2 *
              ∑ v ∈ clusterSet θ h (j - 1) ∪ clusterSet θ h (j + 1), (1 - adjWeight G u v)
            ≤ ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, centeredOffset θ h u ^ 2 *
                ((η + ρ) * n + ∑ v ∈ clusterSet θ h (j + 2), adjWeight G u v) := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u hu ↦ ?_
              exact mul_le_mul_of_nonneg_left (hcomp_row j u hu) (sq_nonneg _)
          _ = (η + ρ) * n * ∑ j : ZMod 4, S2 j +
              ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
                centeredOffset θ h u ^ 2 * adjWeight G u v := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              simp_rw [mul_comm _ ((η + ρ) * n), ← Finset.mul_sum, S2]
          _ ≤ (η + ρ) * n ^ 2 * bulkSigma θ h ^ 2 +
              4 * h ^ 2 * oppClusterSum θ h (fun u v ↦ adjWeight G u v) := by
              rw [hS2_sum, oppClusterSum_def]
              have hopp_le : ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j, ∑ v ∈ clusterSet θ h (j + 2),
                    centeredOffset θ h u ^ 2 * adjWeight G u v ≤
                  4 * h ^ 2 * ∑ j : ZMod 4, ∑ u ∈ clusterSet θ h j,
                    ∑ v ∈ clusterSet θ h (j + 2), adjWeight G u v := by
                simp_rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
                  Finset.sum_le_sum fun v _ ↦ ?_
                have htu := abs_centeredOffset_le_two_mul θ hh0 u
                have htu_sq : centeredOffset θ h u ^ 2 ≤ 4 * h ^ 2 := by
                  rw [← sq_abs]
                  calc |centeredOffset θ h u| ^ 2 ≤ (2 * h) ^ 2 :=
                        pow_le_pow_left₀ (abs_nonneg _) htu 2
                    _ = 4 * h ^ 2 := by ring
                exact mul_le_mul_of_nonneg_right htu_sq (adjWeight_nonneg G u v)
              nlinarith
      linarith
    have hadj_rewrite : adjClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) -
          adjClusterSum θ h (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 2) =
        adjClusterSum θ h (fun u v ↦ (1 - adjWeight G u v) * offsetDiff θ h u v ^ 2) := by
      simp only [adjClusterSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun v _ ↦ by ring
    have hopp_nonneg : 0 ≤ oppClusterSum θ h (fun u v ↦ adjWeight G u v) := by
      rw [oppClusterSum_def]
      exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun u _ ↦
        Finset.sum_nonneg fun v _ ↦ adjWeight_nonneg G u v
    have hsmall : 0 ≤ 4 - C₁ * h ^ 2 - 32 * h ^ 2 := by
      have hh_sq : h ^ 2 ≤ 1 / M := by
        have h1 := pow_le_pow_left₀ hh0 hh_step 2
        rw [div_pow, one_pow, Real.sq_sqrt hM_pos.le] at h1
        exact h1
      have hM_mul : M * h ^ 2 ≤ 1 := by
        calc M * h ^ 2 ≤ M * (1 / M) := mul_le_mul_of_nonneg_left hh_sq hM_pos.le
          _ = 1 := mul_one_div_cancel hM_pos.ne'
      have hC1 : C₁ * h ^ 2 ≤ max C₁ 0 * h ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (sq_nonneg h)
      dsimp [M] at hM_mul
      linarith
    have hη_ub : 8 * η * n ^ 2 * bulkSigma θ h ^ 2 ≤ 22 * η * n ^ 2 * bulkSigma θ h ^ 2 := by
      have : 0 ≤ n ^ 2 * bulkSigma θ h ^ 2 := by positivity
      nlinarith
    have hopp_term : -(4 - C₁ * h ^ 2 - 32 * h ^ 2) *
        oppClusterSum θ h (fun u v ↦ adjWeight G u v) ≤ 0 := by
      nlinarith
    change 3 * sameClusterSum θ h (fun u v ↦ offsetDiff θ h u v ^ 2) -
        4 * adjClusterSum θ h (fun u v ↦ adjWeight G u v * offsetDiff θ h u v ^ 2) -
        (4 - C₁ * h ^ 2) * oppClusterSum θ h (fun u v ↦ adjWeight G u v) ≤
      (-1 / 2 + 22 * ρ + 22 * η) * n ^ 2 * bulkSigma θ h ^ 2
    linarith

/-- Main bulk quadratic form estimate: for sufficiently small
`h > 0`, `𝒬_{B × B}(F)` is bounded by `(-c + C ρ + C η) n^2 σ^2 + C n^2 α β`. -/
theorem bulk_bound_main.{u} :
    ∃ h₀ c C : ℝ, 0 < h₀ ∧ h₀ ≤ Real.pi / 4 ∧ 0 < c ∧ 0 < C ∧
      ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {θ : V → Real.Angle} {h ρ α β η : ℝ},
        h ∈ Set.Ioo 0 h₀ → IsEquilibrium G θ → IsClustered θ h ρ α β →
          0 ≤ η → 3 / 4 - η ≤ connectivity G →
          quadForm G θ (bulkSet θ h) (bulkSet θ h) (bulkTestFunc θ h) ≤
            (-c + C * ρ + C * η) * (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 +
              C * (Fintype.card V : ℝ) ^ 2 * α * β := by
  obtain ⟨h_step2, C₂, hh2_pos, hC2_pos, hstep2⟩ := q_b_b_bound_step_2 336
  let h₀ : ℝ := min (Real.pi / 4) (min h_step2 (1 / (4 * 336)))
  have hh0_pos : 0 < h₀ :=
    lt_min (by positivity) (lt_min hh2_pos (by norm_num))
  refine ⟨h₀, 1 / 4, max C₂ 336, hh0_pos, min_le_left _ _, by norm_num,
    lt_of_lt_of_le (by norm_num) (le_max_right C₂ 336), ?_⟩
  intro V _ G _ θ h ρ α β η hh heq hclust hη hμ
  have hh_pos : 0 < h := hh.1
  have hh_lt_h0 : h < h₀ := hh.2
  have hhpi : h < Real.pi / 4 := lt_of_lt_of_le hh_lt_h0 (min_le_left _ _)
  have hh_le_step2 : h ≤ h_step2 :=
    (hh_lt_h0.le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_le_small : h ≤ 1 / (4 * 336) :=
    (hh_lt_h0.le).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs1 := q_b_b_bound_step_1 hhpi heq hclust
  have hs2 := hstep2 hh_pos.le hh_le_step2 hhpi hclust hη hμ
  have hρ0 : 0 ≤ ρ := isClustered_rho_nonneg hclust
  have hα0 : 0 ≤ α := isClustered_alpha_nonneg hclust
  have hβ0 : 0 ≤ β := isClustered_beta_nonneg hclust
  have hC_ge_C2 : C₂ ≤ max C₂ 336 := le_max_left C₂ 336
  have hC_ge_336 : (336 : ℝ) ≤ max C₂ 336 := le_max_right C₂ 336
  have hnsig : 0 ≤ (Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2 := by positivity
  have hnab : 0 ≤ (Fintype.card V : ℝ) ^ 2 * α * β := by positivity
  have hcoef : -1 / 2 + C₂ * ρ + C₂ * η + 336 * h ≤
      -(1 / 4 : ℝ) + max C₂ 336 * ρ + max C₂ 336 * η := by
    have h1 : 336 * h ≤ 1 / 4 := by linarith
    have h2 : C₂ * ρ ≤ max C₂ 336 * ρ := mul_le_mul_of_nonneg_right hC_ge_C2 hρ0
    have h3 : C₂ * η ≤ max C₂ 336 * η := mul_le_mul_of_nonneg_right hC_ge_C2 hη
    linarith
  have hterm1 : (-1 / 2 + C₂ * ρ + C₂ * η + 336 * h) *
        ((Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2) ≤
      (-(1 / 4 : ℝ) + max C₂ 336 * ρ + max C₂ 336 * η) *
        ((Fintype.card V : ℝ) ^ 2 * bulkSigma θ h ^ 2) :=
    mul_le_mul_of_nonneg_right hcoef hnsig
  have hterm2 : 336 * ((Fintype.card V : ℝ) ^ 2 * α * β) ≤
      max C₂ 336 * ((Fintype.card V : ℝ) ^ 2 * α * β) :=
    mul_le_mul_of_nonneg_right hC_ge_336 hnab
  linarith

end Papers.arxiv_2608_20010
