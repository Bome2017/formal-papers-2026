module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Pseudo-Projection Operator, Optimality, and Lipschitz Regularity (`arXiv:2607.14272v1`)

Formalization of the closed-form pseudo-projection operator mapping a candidate feedback controller
onto the pointwise Lyapunov half-space on a real Hilbert space `E`, together with its pointwise
Lyapunov descent guarantee, Euclidean half-space projection optimality and uniqueness, uniform
supremum comparison against exact projections, and local and global Lipschitz continuity bounds in
Section IV-B and Appendix B-C1 of Jingdong Zhang, Xinze Li, Yize Jiang, Luan Yang, Minkai Xu, and
Junhong Liu, *Lyapunov Guidance: A Unified Framework for Stabilizing Generative Flows*
(`arXiv:2607.14272v1`).

## Main declarations

- **Pseudo-projection & admissible controller set**:
  - `pseudoProjection`, `pseudoProjection_def`, `pseudoProjection_apply`, `pseudoProjectionTime`,
    `pseudoProjectionTime_def`, `pseudoProjectionTime_apply`, `lyapunovControllerSet`,
    `lyapunovControllerSet_def`, `mem_lyapunovControllerSet_iff`,
    `pseudoProjection_of_gradient_eq_zero`, `pseudoProjection_eq_self_of_nonpos`,
    `pseudoProjection_eq_self_of_mem`, `pseudoProjection_idem`, `pseudoProjection_idem_fun`.
- **Pointwise Lyapunov guarantee**:
  - `inner_gradient_add_pseudoProjection`, `inner_gradient_add_pseudoProjection_eq_min`,
    `inner_gradient_add_pseudoProjection_le`, `inner_gradient_add_pseudoProjection_le_of_crit`,
    `pseudoProjection_mem_lyapunovControllerSet`,
    `pseudoProjection_mem_lyapunovControllerSet_of_ne_zero`,
    `pseudoProjectionTime_mem_lyapunovControllerSet`.
- **Pointwise Euclidean optimality & uniform projection comparison**:
  - `pseudoProjection_pythagorean`, `norm_sub_pseudoProjection_le`,
    `eq_pseudoProjection_of_norm_sub_le`, `isMinOn_norm_sub_pseudoProjection`,
    `sup_norm_sub_pseudoProjection_le`.
- **Lipschitz regularity**:
  - `locallyLipschitz_pseudoProjection`, `locallyLipschitzOn_pseudoProjection`,
    `lipschitzWith_pseudoProjection_of_global`, `lipschitzWith_guidedField_of_global`.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`):
  - Section IV-B, Theorem 3 (`\label{thm st guarantee}`, lines 383–393), and
    Appendix B-C1 (`\label{append proof pseudo}`, lines 1094–1136):
    `pseudoProjection`, `lyapunovControllerSet`, `inner_gradient_add_pseudoProjection`,
    `inner_gradient_add_pseudoProjection_le`, `pseudoProjection_mem_lyapunovControllerSet`,
    `locallyLipschitz_pseudoProjection`.
  - Section IV-B exact/QP projection comparison (lines 399–415) and Figure 2 (`figs/PP.pdf`):
    `pseudoProjection_pythagorean`, `norm_sub_pseudoProjection_le`,
    `eq_pseudoProjection_of_norm_sub_le`, `sup_norm_sub_pseudoProjection_le`.

## Formalization Notes

1. At a critical point `∇ V x = 0`, the denominator `‖∇ V x‖ ^ 2` vanishes and the Lyapunov
   inequality reduces to `δ * V x ≤ 0`; `pseudoProjection_mem_lyapunovControllerSet` makes explicit
   the critical-point compatibility condition `∀ x ∈ U, ∇ V x = 0 → δ * V x ≤ 0`.
2. Near a critical point `∇ V x₀ = 0`, `pseudoProjection u c V δ` can jump discontinuously even for
   smooth `u`, `c`, `V` (`erratum_thm3_discontinuous_at_critical_point` in
   `Papers.arxiv_2607_14272.Errata`), and `∇ V` itself must be locally Lipschitz;
   `locallyLipschitz_pseudoProjection` restricts to an open set `Ω` where `∇ V ≠ 0` and `u`, `c`,
   `∇ V`, `V` are locally Lipschitz.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter Metric Set Topology
open scoped Gradient InnerProductSpace NNReal

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### 1. Closed-Form Pseudo-Projection Operator and Admissible Controller Set -/

/-- Closed-form pseudo-projection operator mapping a candidate feedback controller `c` at state
`x` onto the affine Lyapunov half-space `{v | ⟪∇ V x, u x + v⟫_ℝ + δ * V x ≤ 0}`. At critical
points where `∇ V x = 0`, division by zero evaluates to `0`, leaving `c x` unchanged. -/
def pseudoProjection (u c : E → E) (V : E → ℝ) (δ : ℝ) (x : E) : E :=
  c x - (max 0 (⟪∇ V x, u x + c x⟫_ℝ + δ * V x) / ‖∇ V x‖ ^ 2) • ∇ V x

/-- Definitional equation for `pseudoProjection` as a function on `E`. -/
theorem pseudoProjection_def (u c : E → E) (V : E → ℝ) (δ : ℝ) :
    pseudoProjection u c V δ = fun x ↦
      c x - (max 0 (⟪∇ V x, u x + c x⟫_ℝ + δ * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  rfl

@[simp, grind =]
theorem pseudoProjection_apply (u c : E → E) (V : E → ℝ) (δ : ℝ) (x : E) :
    pseudoProjection u c V δ x =
      c x - (max 0 (⟪∇ V x, u x + c x⟫_ℝ + δ * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  rfl

/-- Time-dependent pseudo-projection operator applying `pseudoProjection` slicewise at time `t`. -/
def pseudoProjectionTime (u c : ℝ → E → E) (V : E → ℝ) (δ : ℝ) (t : ℝ) (x : E) : E :=
  pseudoProjection (u t) (c t) V δ x

/-- Definitional equation for `pseudoProjectionTime`. -/
theorem pseudoProjectionTime_def (u c : ℝ → E → E) (V : E → ℝ) (δ : ℝ) :
    pseudoProjectionTime u c V δ = fun t x ↦ pseudoProjection (u t) (c t) V δ x := by
  rfl

@[simp, grind =]
theorem pseudoProjectionTime_apply (u c : ℝ → E → E) (V : E → ℝ) (δ t : ℝ) (x : E) :
    pseudoProjectionTime u c V δ t x = pseudoProjection (u t) (c t) V δ x := by
  rfl

/-- Admissible Lyapunov controller set on a subset `U : Set E`: the set of feedback controllers
`c : E → E` satisfying `⟪∇ V x, u x + c x⟫_ℝ + δ * V x ≤ 0` for all `x ∈ U`. -/
@[expose]
def lyapunovControllerSet (u : E → E) (V : E → ℝ) (δ : ℝ) (U : Set E) : Set (E → E) :=
  {c | ∀ x ∈ U, ⟪∇ V x, u x + c x⟫_ℝ + δ * V x ≤ 0}

/-- Definitional equation for `lyapunovControllerSet`. -/
theorem lyapunovControllerSet_def (u : E → E) (V : E → ℝ) (δ : ℝ) (U : Set E) :
    lyapunovControllerSet u V δ U = {c | ∀ x ∈ U, ⟪∇ V x, u x + c x⟫_ℝ + δ * V x ≤ 0} := by
  rfl

@[simp, grind =]
theorem mem_lyapunovControllerSet_iff {u : E → E} {V : E → ℝ} {δ : ℝ} {U : Set E} {c : E → E} :
    c ∈ lyapunovControllerSet u V δ U ↔ ∀ x ∈ U, ⟪∇ V x, u x + c x⟫_ℝ + δ * V x ≤ 0 := by
  rfl

/-- At any critical point `∇ V x = 0`, `pseudoProjection u c V δ x` leaves `c x` unchanged. -/
theorem pseudoProjection_of_gradient_eq_zero {u c : E → E} {V : E → ℝ} {δ : ℝ} {x : E}
    (h : ∇ V x = 0) :
    pseudoProjection u c V δ x = c x := by
  simp [h]

/-- If `c` already satisfies the Lyapunov inequality at `x`, `pseudoProjection u c V δ x = c x`. -/
theorem pseudoProjection_eq_self_of_nonpos {u c : E → E} {V : E → ℝ} {δ : ℝ} {x : E}
    (h : ⟪∇ V x, u x + c x⟫_ℝ + δ * V x ≤ 0) :
    pseudoProjection u c V δ x = c x := by
  rw [pseudoProjection_apply, max_eq_left h, zero_div, zero_smul, sub_zero]

/-- If `c ∈ lyapunovControllerSet u V δ U`, then `pseudoProjection u c V δ` agrees with `c` on
`U`. -/
theorem pseudoProjection_eq_self_of_mem {u c : E → E} {V : E → ℝ} {δ : ℝ} {U : Set E}
    (hc : c ∈ lyapunovControllerSet u V δ U) {x : E} (hx : x ∈ U) :
    pseudoProjection u c V δ x = c x :=
  pseudoProjection_eq_self_of_nonpos (hc x hx)

/-! ### 2. Pointwise Lyapunov Guarantee -/

/-- Exact Lie derivative identity for the pseudo-projected controller at any non-critical point
`∇ V x ≠ 0`. -/
theorem inner_gradient_add_pseudoProjection {u c : E → E} {V : E → ℝ} {δ : ℝ} {x : E}
    (h : ∇ V x ≠ 0) :
    ⟪∇ V x, u x + pseudoProjection u c V δ x⟫_ℝ =
      ⟪∇ V x, u x + c x⟫_ℝ - max 0 (⟪∇ V x, u x + c x⟫_ℝ + δ * V x) := by
  rw [pseudoProjection_apply, ← add_sub_assoc, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))]

/-- Clamping form of the projected Lie derivative at a non-critical point:
`⟪∇ V x, u x + pseudoProjection u c V δ x⟫_ℝ = min ⟪∇ V x, u x + c x⟫_ℝ (-(δ * V x))`. -/
theorem inner_gradient_add_pseudoProjection_eq_min {u c : E → E} {V : E → ℝ} {δ : ℝ} {x : E}
    (h : ∇ V x ≠ 0) :
    ⟪∇ V x, u x + pseudoProjection u c V δ x⟫_ℝ =
      min ⟪∇ V x, u x + c x⟫_ℝ (-(δ * V x)) := by
  rw [inner_gradient_add_pseudoProjection h]
  rcases le_total (⟪∇ V x, u x + c x⟫_ℝ + δ * V x) 0 with hle | hge
  · rw [max_eq_left hle, sub_zero, min_eq_left (by linarith)]
  · rw [max_eq_right hge, min_eq_right (by linarith)]
    ring

/-- Pointwise Lyapunov descent inequality at any non-critical point `∇ V x ≠ 0`. -/
theorem inner_gradient_add_pseudoProjection_le {u c : E → E} {V : E → ℝ} {δ : ℝ} {x : E}
    (h : ∇ V x ≠ 0) :
    ⟪∇ V x, u x + pseudoProjection u c V δ x⟫_ℝ + δ * V x ≤ 0 := by
  rw [inner_gradient_add_pseudoProjection h]
  linarith [le_max_right (0 : ℝ) (⟪∇ V x, u x + c x⟫_ℝ + δ * V x)]

/-- Unconditional pointwise Lyapunov descent inequality at `x`, assuming critical-point
compatibility `∇ V x = 0 → δ * V x ≤ 0`. -/
theorem inner_gradient_add_pseudoProjection_le_of_crit {u c : E → E} {V : E → ℝ} {δ : ℝ} {x : E}
    (hcrit : ∇ V x = 0 → δ * V x ≤ 0) :
    ⟪∇ V x, u x + pseudoProjection u c V δ x⟫_ℝ + δ * V x ≤ 0 := by
  rcases eq_or_ne (∇ V x) 0 with h0 | hne
  · simpa [h0] using hcrit h0
  · exact inner_gradient_add_pseudoProjection_le hne

/-- Pointwise idempotence of `pseudoProjection`. -/
theorem pseudoProjection_idem (u c : E → E) (V : E → ℝ) (δ : ℝ) (x : E) :
    pseudoProjection u (pseudoProjection u c V δ) V δ x = pseudoProjection u c V δ x := by
  rcases eq_or_ne (∇ V x) 0 with h0 | hne
  · simp [h0]
  · exact pseudoProjection_eq_self_of_nonpos (inner_gradient_add_pseudoProjection_le hne)

/-- Functional idempotence of `pseudoProjection`. -/
theorem pseudoProjection_idem_fun (u c : E → E) (V : E → ℝ) (δ : ℝ) :
    pseudoProjection u (pseudoProjection u c V δ) V δ = pseudoProjection u c V δ :=
  funext (pseudoProjection_idem u c V δ)

/-- Membership of `pseudoProjection u c V δ` in `lyapunovControllerSet u V δ U` under critical-point
compatibility on `U`. -/
theorem pseudoProjection_mem_lyapunovControllerSet {u c : E → E} {V : E → ℝ} {δ : ℝ} {U : Set E}
    (hcrit : ∀ x ∈ U, ∇ V x = 0 → δ * V x ≤ 0) :
    pseudoProjection u c V δ ∈ lyapunovControllerSet u V δ U :=
  fun x hx ↦ inner_gradient_add_pseudoProjection_le_of_crit (hcrit x hx)

/-- Membership of `pseudoProjection u c V δ` in `lyapunovControllerSet u V δ U` whenever `∇ V`
does not vanish on `U`. -/
theorem pseudoProjection_mem_lyapunovControllerSet_of_ne_zero {u c : E → E} {V : E → ℝ} {δ : ℝ}
    {U : Set E} (hgrad : ∀ x ∈ U, ∇ V x ≠ 0) :
    pseudoProjection u c V δ ∈ lyapunovControllerSet u V δ U :=
  fun x hx ↦ inner_gradient_add_pseudoProjection_le (hgrad x hx)

/-- Slicewise membership of `pseudoProjectionTime u c V δ t` in `lyapunovControllerSet (u t) V δ U`
under critical-point compatibility on `U`. -/
theorem pseudoProjectionTime_mem_lyapunovControllerSet {u c : ℝ → E → E} {V : E → ℝ} {δ : ℝ}
    {U : Set E} (hcrit : ∀ x ∈ U, ∇ V x = 0 → δ * V x ≤ 0) (t : ℝ) :
    pseudoProjectionTime u c V δ t ∈ lyapunovControllerSet (u t) V δ U :=
  pseudoProjection_mem_lyapunovControllerSet hcrit

/-! ### 3. Pointwise Euclidean Half-Space Projection Optimality and Uniform Comparison -/

/-- Pythagorean inequality for projection onto the Lyapunov half-space: for `∇ V x ≠ 0` and any
`v : E` satisfying `⟪∇ V x, u x + v⟫_ℝ + δ * V x ≤ 0`, the projected vector
`p = pseudoProjection u c V δ x` satisfies `‖v - p‖ ^ 2 ≤ ‖v - c x‖ ^ 2 - ‖p - c x‖ ^ 2`. -/
theorem pseudoProjection_pythagorean {u c : E → E} {V : E → ℝ} {δ : ℝ} {x : E}
    (hg : ∇ V x ≠ 0) {v : E} (hv : ⟪∇ V x, u x + v⟫_ℝ + δ * V x ≤ 0) :
    ‖v - pseudoProjection u c V δ x‖ ^ 2 ≤
      ‖v - c x‖ ^ 2 - ‖pseudoProjection u c V δ x - c x‖ ^ 2 := by
  set p := pseudoProjection u c V δ x
  set a := ⟪∇ V x, u x + c x⟫_ℝ + δ * V x
  have hsq : ‖v - c x‖ ^ 2 = ‖v - p‖ ^ 2 + 2 * ⟪v - p, p - c x⟫_ℝ + ‖p - c x‖ ^ 2 := by
    have hsplit : v - c x = (v - p) + (p - c x) := by abel
    rw [hsplit, norm_add_sq_real]
  suffices hinner : 0 ≤ ⟪v - p, p - c x⟫_ℝ by linarith
  rcases le_total a 0 with ha | ha
  · have hp : p = c x := pseudoProjection_eq_self_of_nonpos ha
    simp [hp]
  · have hp_sub : p - c x = -(a / ‖∇ V x‖ ^ 2) • ∇ V x := by
      simp only [p, pseudoProjection_apply, max_eq_right ha, a, sub_sub_cancel_left, neg_smul]
    have hp_eq : ⟪∇ V x, u x + p⟫_ℝ + δ * V x = 0 := by
      have h1 := inner_gradient_add_pseudoProjection (u := u) (c := c) (V := V) (δ := δ) hg
      change ⟪∇ V x, u x + p⟫_ℝ = ⟪∇ V x, u x + c x⟫_ℝ - max 0 a at h1
      rw [max_eq_right ha] at h1
      linarith
    have hgpv : 0 ≤ ⟪∇ V x, p - v⟫_ℝ := by
      have hsub : (⟪∇ V x, u x + p⟫_ℝ + δ * V x) - (⟪∇ V x, u x + v⟫_ℝ + δ * V x) =
          ⟪∇ V x, p - v⟫_ℝ := by
        have hlin : (⟪∇ V x, u x + p⟫_ℝ + δ * V x) - (⟪∇ V x, u x + v⟫_ℝ + δ * V x) =
            ⟪∇ V x, u x + p⟫_ℝ - ⟪∇ V x, u x + v⟫_ℝ := by ring
        rw [hlin, ← inner_sub_right]
        congr 1
        abel
      linarith
    have hneg : ⟪v - p, ∇ V x⟫_ℝ = -⟪∇ V x, p - v⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [hp_sub, real_inner_smul_right, hneg, neg_mul_neg]
    exact mul_nonneg (div_nonneg ha (sq_nonneg _)) hgpv

/-- Pointwise Euclidean optimality: `pseudoProjection u c V δ x` minimizes `v ↦ ‖c x - v‖` among
all vectors `v` in the Lyapunov half-space `{v | ⟪∇ V x, u x + v⟫_ℝ + δ * V x ≤ 0}`. -/
theorem norm_sub_pseudoProjection_le {u c : E → E} {V : E → ℝ} {δ : ℝ} {x : E}
    {v : E} (hv : ⟪∇ V x, u x + v⟫_ℝ + δ * V x ≤ 0) :
    ‖c x - pseudoProjection u c V δ x‖ ≤ ‖c x - v‖ := by
  rcases eq_or_ne (∇ V x) 0 with h0 | hg
  · simp [h0]
  · have hpyth := pseudoProjection_pythagorean (u := u) (c := c) (V := V) (δ := δ) hg hv
    have hsq : ‖c x - pseudoProjection u c V δ x‖ ^ 2 ≤ ‖c x - v‖ ^ 2 := by
      rw [norm_sub_rev (c x) (pseudoProjection u c V δ x), norm_sub_rev (c x) v]
      linarith [sq_nonneg ‖v - pseudoProjection u c V δ x‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Uniqueness of the pointwise Euclidean projection onto the Lyapunov half-space: any `v` in the
half-space with `‖c x - v‖ ≤ ‖c x - pseudoProjection u c V δ x‖` equals
`pseudoProjection u c V δ x`. -/
theorem eq_pseudoProjection_of_norm_sub_le {u c : E → E} {V : E → ℝ} {δ : ℝ} {x : E}
    {v : E} (hv : ⟪∇ V x, u x + v⟫_ℝ + δ * V x ≤ 0)
    (hle : ‖c x - v‖ ≤ ‖c x - pseudoProjection u c V δ x‖) :
    v = pseudoProjection u c V δ x := by
  rcases eq_or_ne (∇ V x) 0 with h0 | hg
  · rw [pseudoProjection_of_gradient_eq_zero h0] at hle ⊢
    have hnorm0 : ‖c x - v‖ = 0 := le_antisymm (by simpa using hle) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  · have hpyth := pseudoProjection_pythagorean (u := u) (c := c) (V := V) (δ := δ) hg hv
    have hsq : ‖v - c x‖ ^ 2 ≤ ‖pseudoProjection u c V δ x - c x‖ ^ 2 := by
      rw [norm_sub_rev v (c x), norm_sub_rev (pseudoProjection u c V δ x) (c x)]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hvp0 : ‖v - pseudoProjection u c V δ x‖ ^ 2 ≤ 0 := by linarith
    have hvp : ‖v - pseudoProjection u c V δ x‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hvp0 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hvp)

/-- Variational characterization of `pseudoProjection u c V δ x` as a minimizer of
`v ↦ ‖c x - v‖` on the Lyapunov half-space. -/
theorem isMinOn_norm_sub_pseudoProjection (u c : E → E) (V : E → ℝ) (δ : ℝ) (x : E) :
    IsMinOn (fun v ↦ ‖c x - v‖) {v | ⟪∇ V x, u x + v⟫_ℝ + δ * V x ≤ 0}
      (pseudoProjection u c V δ x) :=
  fun _ hv ↦ norm_sub_pseudoProjection_le hv

/-- Comparison with the uniform exact projection: on any nonempty domain `U`, the supremum
deviation of `pseudoProjection u c V δ` from `c` is at most that of any admissible controller
`cTilde ∈ lyapunovControllerSet u V δ U` with bounded error on `U`. -/
theorem sup_norm_sub_pseudoProjection_le {u c cTilde : E → E} {V : E → ℝ} {δ : ℝ} {U : Set E}
    (hU : U.Nonempty) (hcTilde : cTilde ∈ lyapunovControllerSet u V δ U)
    (hbdd : BddAbove ((fun x ↦ ‖c x - cTilde x‖) '' U)) :
    sSup ((fun x ↦ ‖c x - pseudoProjection u c V δ x‖) '' U) ≤
      sSup ((fun x ↦ ‖c x - cTilde x‖) '' U) := by
  refine csSup_le (hU.image _) ?_
  rintro y ⟨x, hx, rfl⟩
  exact (norm_sub_pseudoProjection_le (hcTilde x hx)).trans
    (le_csSup hbdd (mem_image_of_mem _ hx))

/-! ### 4. Lipschitz Regularity of Pseudo-Projection -/

private lemma abs_max_zero_sub_max_zero (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_left ha, max_eq_left hb]
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos]
    · linarith
    · linarith
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg]
    · linarith
    · linarith
  · simp [max_eq_right ha, max_eq_right hb]

private lemma lipschitzOnWith_pseudoProjection {u c : E → E} {V : E → ℝ} {δ : ℝ} {S : Set E}
    {m Bu Bc Bg BV : ℝ} (hm : 0 < m)
    (hgrad_low : ∀ x ∈ S, m ≤ ‖∇ V x‖)
    (hu_bdd : ∀ x ∈ S, ‖u x‖ ≤ Bu) (hc_bdd : ∀ x ∈ S, ‖c x‖ ≤ Bc)
    (hg_bdd : ∀ x ∈ S, ‖∇ V x‖ ≤ Bg) (hV_bdd : ∀ x ∈ S, ‖V x‖ ≤ BV)
    {Ku Kc Kg KV : ℝ≥0}
    (hu_lip : LipschitzOnWith Ku u S) (hc_lip : LipschitzOnWith Kc c S)
    (hg_lip : LipschitzOnWith Kg (∇ V) S) (hV_lip : LipschitzOnWith KV V S) :
    ∃ L : ℝ≥0, LipschitzOnWith L (pseudoProjection u c V δ) S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, lipschitzOnWith_empty 0 _⟩
  have hBu : 0 ≤ Bu := (norm_nonneg (u x₀)).trans (hu_bdd x₀ hx₀)
  have hBc : 0 ≤ Bc := (norm_nonneg (c x₀)).trans (hc_bdd x₀ hx₀)
  have hBg : 0 ≤ Bg := (norm_nonneg (∇ V x₀)).trans (hg_bdd x₀ hx₀)
  have hBV : 0 ≤ BV := (norm_nonneg (V x₀)).trans (hV_bdd x₀ hx₀)
  set Mφ : ℝ := Bg * (Bu + Bc) + |δ| * BV
  set Lφ : ℝ := (Kg : ℝ) * (Bu + Bc) + Bg * ((Ku : ℝ) + Kc) + |δ| * KV
  set Lraw : ℝ :=
    (Kc : ℝ) + Bg * (Lφ / m ^ 2 + Mφ * (2 * Bg * Kg) / m ^ 4) + Mφ / m ^ 2 * Kg
  have hMφ_nn : 0 ≤ Mφ := by positivity
  have hLφ_nn : 0 ≤ Lφ := by positivity
  have hLraw_nn : 0 ≤ Lraw := by positivity
  refine ⟨Lraw.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal Lraw hLraw_nn, dist_eq_norm, dist_eq_norm]
  set gx := ∇ V x
  set gy := ∇ V y
  set wx := u x + c x
  set wy := u y + c y
  set φx := ⟪gx, wx⟫_ℝ + δ * V x
  set φy := ⟪gy, wy⟫_ℝ + δ * V y
  set αx := max 0 φx
  set αy := max 0 φy
  set ψx := αx / ‖gx‖ ^ 2
  set ψy := αy / ‖gy‖ ^ 2
  have hgx_low : m ≤ ‖gx‖ := hgrad_low x hx
  have hgy_low : m ≤ ‖gy‖ := hgrad_low y hy
  have hgx_pos : 0 < ‖gx‖ := hm.trans_le hgx_low
  have hgy_pos : 0 < ‖gy‖ := hm.trans_le hgy_low
  have hgx_sq_pos : 0 < ‖gx‖ ^ 2 := sq_pos_of_pos hgx_pos
  have hgy_sq_pos : 0 < ‖gy‖ ^ 2 := sq_pos_of_pos hgy_pos
  have hgx_bdd : ‖gx‖ ≤ Bg := hg_bdd x hx
  have hgy_bdd : ‖gy‖ ≤ Bg := hg_bdd y hy
  have hwx_bdd : ‖wx‖ ≤ Bu + Bc :=
    (norm_add_le (u x) (c x)).trans (add_le_add (hu_bdd x hx) (hc_bdd x hx))
  have hwy_bdd : ‖wy‖ ≤ Bu + Bc :=
    (norm_add_le (u y) (c y)).trans (add_le_add (hu_bdd y hy) (hc_bdd y hy))
  have hφy_bdd : |φy| ≤ Mφ := by
    calc |⟪gy, wy⟫_ℝ + δ * V y|
        ≤ |⟪gy, wy⟫_ℝ| + |δ * V y| := abs_add_le _ _
      _ ≤ ‖gy‖ * ‖wy‖ + |δ| * ‖V y‖ := by
        rw [abs_mul]
        exact add_le_add (abs_real_inner_le_norm gy wy) le_rfl
      _ ≤ Bg * (Bu + Bc) + |δ| * BV := by
        gcongr
        exact hV_bdd y hy
  have hαy_nn : 0 ≤ αy := le_max_left 0 φy
  have hαy_bdd : αy ≤ Mφ := by
    have h1 : αy ≤ |φy| := max_le (abs_nonneg φy) (le_abs_self φy)
    exact h1.trans hφy_bdd
  have hdg : ‖gx - gy‖ ≤ (Kg : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm, gx, gy] using hg_lip.dist_le_mul x hx y hy
  have hdc : ‖c x - c y‖ ≤ (Kc : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hc_lip.dist_le_mul x hx y hy
  have hdu : ‖u x - u y‖ ≤ (Ku : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hu_lip.dist_le_mul x hx y hy
  have hdV : ‖V x - V y‖ ≤ (KV : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hV_lip.dist_le_mul x hx y hy
  have hdw : ‖wx - wy‖ ≤ ((Ku : ℝ) + Kc) * ‖x - y‖ := by
    have hsub : wx - wy = (u x - u y) + (c x - c y) := by
      dsimp only [wx, wy]
      abel
    rw [hsub]
    calc ‖(u x - u y) + (c x - c y)‖
        ≤ ‖u x - u y‖ + ‖c x - c y‖ := norm_add_le _ _
      _ ≤ (Ku : ℝ) * ‖x - y‖ + (Kc : ℝ) * ‖x - y‖ := add_le_add hdu hdc
      _ = ((Ku : ℝ) + Kc) * ‖x - y‖ := by ring
  have hdφ : |φx - φy| ≤ Lφ * ‖x - y‖ := by
    have hsub : φx - φy = ⟪gx - gy, wx⟫_ℝ + ⟪gy, wx - wy⟫_ℝ + δ * (V x - V y) := by
      simp only [φx, φy, inner_sub_left, inner_sub_right]
      ring
    rw [hsub]
    calc |⟪gx - gy, wx⟫_ℝ + ⟪gy, wx - wy⟫_ℝ + δ * (V x - V y)|
        ≤ |⟪gx - gy, wx⟫_ℝ + ⟪gy, wx - wy⟫_ℝ| + |δ * (V x - V y)| := abs_add_le _ _
      _ ≤ (|⟪gx - gy, wx⟫_ℝ| + |⟪gy, wx - wy⟫_ℝ|) + |δ| * ‖V x - V y‖ := by
        rw [abs_mul]
        exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (‖gx - gy‖ * ‖wx‖ + ‖gy‖ * ‖wx - wy‖) + |δ| * ‖V x - V y‖ := by
        gcongr
        · exact abs_real_inner_le_norm (gx - gy) wx
        · exact abs_real_inner_le_norm gy (wx - wy)
      _ ≤ ((Kg : ℝ) * ‖x - y‖ * (Bu + Bc) + Bg * (((Ku : ℝ) + Kc) * ‖x - y‖)) +
            |δ| * ((KV : ℝ) * ‖x - y‖) := by
        gcongr
      _ = Lφ * ‖x - y‖ := by simp only [Lφ]; ring
  have hdα : |αx - αy| ≤ Lφ * ‖x - y‖ :=
    (abs_max_zero_sub_max_zero φx φy).trans hdφ
  have hdnorm_sq : |‖gy‖ ^ 2 - ‖gx‖ ^ 2| ≤ (2 * Bg * Kg) * ‖x - y‖ := by
    have hfac : ‖gy‖ ^ 2 - ‖gx‖ ^ 2 = (‖gy‖ - ‖gx‖) * (‖gy‖ + ‖gx‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg hgy_pos.le hgx_pos.le)]
    have hrev : |‖gy‖ - ‖gx‖| ≤ ‖gx - gy‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le gx gy
    calc |‖gy‖ - ‖gx‖| * (‖gy‖ + ‖gx‖)
        ≤ ‖gx - gy‖ * (Bg + Bg) := by gcongr
      _ ≤ ((Kg : ℝ) * ‖x - y‖) * (Bg + Bg) := by gcongr
      _ = (2 * Bg * Kg) * ‖x - y‖ := by ring
  have hdψ : |ψx - ψy| ≤ (Lφ / m ^ 2 + Mφ * (2 * Bg * Kg) / m ^ 4) * ‖x - y‖ := by
    have hfrac : ψx - ψy =
        (αx - αy) / ‖gx‖ ^ 2 + αy * (‖gy‖ ^ 2 - ‖gx‖ ^ 2) / (‖gx‖ ^ 2 * ‖gy‖ ^ 2) := by
      simp only [ψx, ψy]
      field_simp [hgx_sq_pos.ne', hgy_sq_pos.ne']
      ring
    rw [hfrac]
    have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm
    have hm4_pos : 0 < m ^ 4 := pow_pos hm 4
    have hgx2_ge : m ^ 2 ≤ ‖gx‖ ^ 2 := pow_le_pow_left₀ hm.le hgx_low 2
    have hgy2_ge : m ^ 2 ≤ ‖gy‖ ^ 2 := pow_le_pow_left₀ hm.le hgy_low 2
    have hgxy4_ge : m ^ 4 ≤ ‖gx‖ ^ 2 * ‖gy‖ ^ 2 := by
      calc m ^ 4 = m ^ 2 * m ^ 2 := by ring
        _ ≤ ‖gx‖ ^ 2 * ‖gy‖ ^ 2 := mul_le_mul hgx2_ge hgy2_ge hm2_pos.le hgx_sq_pos.le
    have hterm1 : |(αx - αy) / ‖gx‖ ^ 2| ≤ (Lφ / m ^ 2) * ‖x - y‖ := by
      rw [abs_div, abs_of_pos hgx_sq_pos]
      calc |αx - αy| / ‖gx‖ ^ 2
          ≤ (Lφ * ‖x - y‖) / m ^ 2 := by gcongr
        _ = (Lφ / m ^ 2) * ‖x - y‖ := by ring
    have hterm2 : |αy * (‖gy‖ ^ 2 - ‖gx‖ ^ 2) / (‖gx‖ ^ 2 * ‖gy‖ ^ 2)| ≤
        (Mφ * (2 * Bg * Kg) / m ^ 4) * ‖x - y‖ := by
      rw [abs_div, abs_mul, abs_of_nonneg hαy_nn, abs_of_pos (mul_pos hgx_sq_pos hgy_sq_pos)]
      calc αy * |‖gy‖ ^ 2 - ‖gx‖ ^ 2| / (‖gx‖ ^ 2 * ‖gy‖ ^ 2)
          ≤ (Mφ * ((2 * Bg * Kg) * ‖x - y‖)) / m ^ 4 := by gcongr
        _ = (Mφ * (2 * Bg * Kg) / m ^ 4) * ‖x - y‖ := by ring
    calc |(αx - αy) / ‖gx‖ ^ 2 + αy * (‖gy‖ ^ 2 - ‖gx‖ ^ 2) / (‖gx‖ ^ 2 * ‖gy‖ ^ 2)|
        ≤ |(αx - αy) / ‖gx‖ ^ 2| + |αy * (‖gy‖ ^ 2 - ‖gx‖ ^ 2) / (‖gx‖ ^ 2 * ‖gy‖ ^ 2)| :=
          abs_add_le _ _
      _ ≤ (Lφ / m ^ 2) * ‖x - y‖ + (Mφ * (2 * Bg * Kg) / m ^ 4) * ‖x - y‖ :=
          add_le_add hterm1 hterm2
      _ = (Lφ / m ^ 2 + Mφ * (2 * Bg * Kg) / m ^ 4) * ‖x - y‖ := by ring
  have hψy_bdd : |ψy| ≤ Mφ / m ^ 2 := by
    rw [abs_div, abs_of_nonneg hαy_nn, abs_of_pos hgy_sq_pos]
    have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm
    have hgy2_ge : m ^ 2 ≤ ‖gy‖ ^ 2 := pow_le_pow_left₀ hm.le hgy_low 2
    exact div_le_div₀ hMφ_nn hαy_bdd hm2_pos hgy2_ge
  have hmain : pseudoProjection u c V δ x - pseudoProjection u c V δ y =
      (c x - c y) - ((ψx - ψy) • gx + ψy • (gx - gy)) := by
    simp only [pseudoProjection_apply, ψx, ψy, αx, αy, φx, φy, gx, gy, wx, wy]
    rw [sub_smul, smul_sub]
    abel
  rw [hmain]
  calc ‖(c x - c y) - ((ψx - ψy) • gx + ψy • (gx - gy))‖
      ≤ ‖c x - c y‖ + ‖(ψx - ψy) • gx + ψy • (gx - gy)‖ := norm_sub_le _ _
    _ ≤ ‖c x - c y‖ + (‖(ψx - ψy) • gx‖ + ‖ψy • (gx - gy)‖) :=
        add_le_add le_rfl (norm_add_le _ _)
    _ = ‖c x - c y‖ + (|ψx - ψy| * ‖gx‖ + |ψy| * ‖gx - gy‖) := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ (Kc : ℝ) * ‖x - y‖ +
          (((Lφ / m ^ 2 + Mφ * (2 * Bg * Kg) / m ^ 4) * ‖x - y‖) * Bg +
            (Mφ / m ^ 2) * ((Kg : ℝ) * ‖x - y‖)) := by
        gcongr
    _ = Lraw * ‖x - y‖ := by simp only [Lraw]; ring

private lemma exists_ball_lipschitzOnWith_and_norm_le {α β : Type*} [PseudoMetricSpace α]
    [SeminormedAddCommGroup β] {f : α → β} {Ω : Set α} {x₀ : α} (hx₀ : x₀ ∈ Ω)
    (hf : LocallyLipschitzOn Ω f) (hnhds : Ω ∈ 𝓝 x₀) :
    ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.ball x₀ r) ∧
      ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ ‖f x₀‖ + (K : ℝ) * r := by
  obtain ⟨K, t, ht, hft⟩ := hf hx₀
  rw [nhdsWithin_eq_nhds.mpr hnhds] at ht
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
  have hball : LipschitzOnWith K f (Metric.ball x₀ r) := hft.mono hrt
  refine ⟨r, hr, K, hball, fun x hx ↦ ?_⟩
  have h1 : ‖f x‖ - ‖f x₀‖ ≤ ‖f x - f x₀‖ := norm_sub_norm_le (f x) (f x₀)
  have h2 : ‖f x - f x₀‖ ≤ (K : ℝ) * dist x x₀ := by
    simpa [dist_eq_norm] using hball.dist_le_mul x hx x₀ (Metric.mem_ball_self hr)
  have h3 : (K : ℝ) * dist x x₀ ≤ (K : ℝ) * r :=
    mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hx).le K.2
  linarith

/-- Local Lipschitz continuity of `pseudoProjection u c V δ` on any non-critical open set `Ω` on
which `u`, `c`, `∇ V`, and `V` are locally Lipschitz. -/
theorem locallyLipschitz_pseudoProjection {u c : E → E} {V : E → ℝ} {δ : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hgrad : ∀ x ∈ Ω, ∇ V x ≠ 0)
    (hu : LocallyLipschitzOn Ω u) (hc : LocallyLipschitzOn Ω c)
    (hg : LocallyLipschitzOn Ω (∇ V)) (hV : LocallyLipschitzOn Ω V) :
    ∀ x₀ ∈ Ω, ∃ r > 0, Metric.ball x₀ r ⊆ Ω ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (pseudoProjection u c V δ) (Metric.ball x₀ r) := by
  intro x₀ hx₀
  have hnhds : Ω ∈ 𝓝 x₀ := hΩ.mem_nhds hx₀
  obtain ⟨rΩ, hrΩ, hrΩ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨ru, hru, Ku, hbu, hbu_bdd⟩ := exists_ball_lipschitzOnWith_and_norm_le hx₀ hu hnhds
  obtain ⟨rc, hrc, Kc, hbc, hbc_bdd⟩ := exists_ball_lipschitzOnWith_and_norm_le hx₀ hc hnhds
  obtain ⟨rg, hrg, Kg, hbg, hbg_bdd⟩ := exists_ball_lipschitzOnWith_and_norm_le hx₀ hg hnhds
  obtain ⟨rV, hrV, KV, hbV, hbV_bdd⟩ := exists_ball_lipschitzOnWith_and_norm_le hx₀ hV hnhds
  set m : ℝ := ‖∇ V x₀‖ / 2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr (hgrad x₀ hx₀))
  set rgrad : ℝ := m / ((Kg : ℝ) + 1)
  have hrgrad : 0 < rgrad := div_pos hm (by positivity)
  set r : ℝ := min rΩ (min ru (min rc (min rg (min rV rgrad))))
  have hr : 0 < r := lt_min hrΩ (lt_min hru (lt_min hrc (lt_min hrg (lt_min hrV hrgrad))))
  have hr_rΩ : r ≤ rΩ := min_le_left _ _
  have hr_ru : r ≤ ru := (min_le_right _ _).trans (min_le_left _ _)
  have hr_rc : r ≤ rc := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_rg : r ≤ rg :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_rV : r ≤ rV :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hr_rgrad : r ≤ rgrad :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hsub_u : Metric.ball x₀ r ⊆ Metric.ball x₀ ru := Metric.ball_subset_ball hr_ru
  have hsub_c : Metric.ball x₀ r ⊆ Metric.ball x₀ rc := Metric.ball_subset_ball hr_rc
  have hsub_g : Metric.ball x₀ r ⊆ Metric.ball x₀ rg := Metric.ball_subset_ball hr_rg
  have hsub_V : Metric.ball x₀ r ⊆ Metric.ball x₀ rV := Metric.ball_subset_ball hr_rV
  have hgrad_low : ∀ x ∈ Metric.ball x₀ r, m ≤ ‖∇ V x‖ := by
    intro x hx
    have h1 : ‖∇ V x₀‖ - ‖∇ V x‖ ≤ ‖∇ V x₀ - ∇ V x‖ := norm_sub_norm_le (∇ V x₀) (∇ V x)
    have h2 : ‖∇ V x₀ - ∇ V x‖ ≤ (Kg : ℝ) * dist x₀ x := by
      simpa [dist_eq_norm] using hbg.dist_le_mul x₀ (Metric.mem_ball_self hrg) x (hsub_g hx)
    have h3 : dist x₀ x < r := by simpa [dist_comm] using Metric.mem_ball.mp hx
    have h4 : (Kg : ℝ) * dist x₀ x ≤ (Kg : ℝ) * rgrad :=
      mul_le_mul_of_nonneg_left (h3.le.trans hr_rgrad) Kg.2
    have h5 : (Kg : ℝ) * rgrad ≤ m := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Kg.2, hm]
    have hm_eq : ‖∇ V x₀‖ = 2 * m := by
      dsimp only [m]
      ring
    linarith
  obtain ⟨L, hL⟩ := lipschitzOnWith_pseudoProjection (u := u) (c := c) (V := V) (δ := δ)
    (S := Metric.ball x₀ r) hm hgrad_low
    (fun x hx ↦ hbu_bdd x (hsub_u hx))
    (fun x hx ↦ hbc_bdd x (hsub_c hx))
    (fun x hx ↦ hbg_bdd x (hsub_g hx))
    (fun x hx ↦ hbV_bdd x (hsub_V hx))
    (hbu.mono hsub_u) (hbc.mono hsub_c) (hbg.mono hsub_g) (hbV.mono hsub_V)
  exact ⟨r, hr, (Metric.ball_subset_ball hr_rΩ).trans hrΩ_sub, L, hL⟩

/-- `LocallyLipschitzOn` formulation of `locallyLipschitz_pseudoProjection`. -/
theorem locallyLipschitzOn_pseudoProjection {u c : E → E} {V : E → ℝ} {δ : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hgrad : ∀ x ∈ Ω, ∇ V x ≠ 0)
    (hu : LocallyLipschitzOn Ω u) (hc : LocallyLipschitzOn Ω c)
    (hg : LocallyLipschitzOn Ω (∇ V)) (hV : LocallyLipschitzOn Ω V) :
    LocallyLipschitzOn Ω (pseudoProjection u c V δ) := by
  intro x₀ hx₀
  obtain ⟨r, hr, _, L, hL⟩ := locallyLipschitz_pseudoProjection hΩ hgrad hu hc hg hV x₀ hx₀
  exact ⟨L, Metric.ball x₀ r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr), hL⟩

/-- Global Lipschitz bound for `pseudoProjection u c V δ` when `‖∇ V x‖ ≥ m > 0` and `u`, `c`,
`∇ V`, `V` are globally bounded and globally Lipschitz. -/
theorem lipschitzWith_pseudoProjection_of_global {u c : E → E} {V : E → ℝ} {δ m : ℝ}
    (hm : 0 < m) (hgrad_low : ∀ x, m ≤ ‖∇ V x‖)
    {Bu Bc Bg BV : ℝ}
    (hu_bdd : ∀ x, ‖u x‖ ≤ Bu) (hc_bdd : ∀ x, ‖c x‖ ≤ Bc)
    (hg_bdd : ∀ x, ‖∇ V x‖ ≤ Bg) (hV_bdd : ∀ x, ‖V x‖ ≤ BV)
    {Ku Kc Kg KV : ℝ≥0}
    (hu_lip : LipschitzWith Ku u) (hc_lip : LipschitzWith Kc c)
    (hg_lip : LipschitzWith Kg (∇ V)) (hV_lip : LipschitzWith KV V) :
    ∃ L : ℝ≥0, LipschitzWith L (pseudoProjection u c V δ) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_pseudoProjection (u := u) (c := c) (V := V) (δ := δ)
    (S := univ) hm (fun x _ ↦ hgrad_low x)
    (fun x _ ↦ hu_bdd x) (fun x _ ↦ hc_bdd x)
    (fun x _ ↦ hg_bdd x) (fun x _ ↦ hV_bdd x)
    hu_lip.lipschitzOnWith hc_lip.lipschitzOnWith hg_lip.lipschitzOnWith hV_lip.lipschitzOnWith
  exact ⟨L, lipschitzOnWith_univ.mp hL⟩

/-- Global Lipschitz bound for the guided vector field `x ↦ u x + pseudoProjection u c V δ x`
under uniform gradient lower bounds and global boundedness/Lipschitz bounds. -/
theorem lipschitzWith_guidedField_of_global {u c : E → E} {V : E → ℝ} {δ m : ℝ}
    (hm : 0 < m) (hgrad_low : ∀ x, m ≤ ‖∇ V x‖)
    {Bu Bc Bg BV : ℝ}
    (hu_bdd : ∀ x, ‖u x‖ ≤ Bu) (hc_bdd : ∀ x, ‖c x‖ ≤ Bc)
    (hg_bdd : ∀ x, ‖∇ V x‖ ≤ Bg) (hV_bdd : ∀ x, ‖V x‖ ≤ BV)
    {Ku Kc Kg KV : ℝ≥0}
    (hu_lip : LipschitzWith Ku u) (hc_lip : LipschitzWith Kc c)
    (hg_lip : LipschitzWith Kg (∇ V)) (hV_lip : LipschitzWith KV V) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ u x + pseudoProjection u c V δ x) := by
  obtain ⟨L, hL⟩ := lipschitzWith_pseudoProjection_of_global (δ := δ) hm hgrad_low
    hu_bdd hc_bdd hg_bdd hV_bdd hu_lip hc_lip hg_lip hV_lip
  exact ⟨Ku + L, hu_lip.add hL⟩

end Hilbert

end Papers.arxiv_2607_14272

end
