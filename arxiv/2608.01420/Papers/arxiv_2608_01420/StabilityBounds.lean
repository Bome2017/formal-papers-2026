module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2608_01420.DiameterAsymptotics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability and Rotation Diameter Bounds

Formalizes Sections 8.2–8.4 (`\label{sec:bounds}`, lines 643–692) and Appendices E.2–E.4
(lines 1529–1597) of Ratan Bahadur Thapa, "Local Second-Order Bounds for Aggregation-Order
Variation in Density Fusion" (`arXiv:2608.01420`). Section 8.1
lives in `DiameterAsymptotics.lean`, and Section 8.5 lives in
`ScalarCalibration.lean`.

## Main declarations

- `secondOrderContextOp`, `contextAncestorFactor`, `stepRotationCurvature`,
  `rotationContextModulus`: context propagation of second-order coefficients, cumulative ancestor
  mass attenuation factor `∏_ℓ G_{V_ℓ} / (G_{V_ℓ} + G_{S_ℓ}) ≤ 1`, and context Lipschitz modulus
  `L_ρ`.
- `thm_rotation_bound_path`, `thm_rotation_bound`: pathwise and infimal rotation bounds on
  `‖B_T - B_{T'}‖` and `Δ_2^𝒰`.
- `cor_global_bound_coeffDiam`, `cor_global_bound`: global diameter bound `L m_n c` when path
  lengths are at most `m_n`.
- `thm_lower`, `thm_lower_real`, `thm_lower_root`: `liminf` lower bound `‖K_ρ‖` from a nonzero
  elementary rotation edge and root identification `K_ρ = ±𝒞(A, B, C)`.

## Source correspondence

- `\label{thm:rotation-bound}` (lines 645–659, 1529–1560): `secondOrderContextOp`,
  `contextAncestorFactor`, `rotationContextModulus`, `thm_rotation_bound_path`,
  `thm_rotation_bound`.
- `\label{cor:global-bound}` (lines 663–672, 1562–1575): `cor_global_bound_coeffDiam`,
  `cor_global_bound`.
- `\label{thm:lower}` (lines 680–691, 1576–1596): `thm_lower`, `thm_lower_real`, `thm_lower_root`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics BinaryTree

public section

/-! ### Private Context and Supremum Helpers -/

private lemma outerInput_left_castAdd_apply {X : Type*} (ctx : TreeContext) (r T : BinaryTree Unit)
    (x : Fin ((TreeContext.left ctx r).plug T).numLeaves → X) (i : Fin ctx.outerLeaves) :
    (TreeContext.left ctx r).outerInput (T := T) x (Fin.castAdd r.numLeaves i) =
      ctx.outerInput (fun a ↦ x (Fin.castAdd r.numLeaves a)) i :=
  Fin.addCases_left (motive := fun _ ↦ X)
    (left := fun i ↦ ctx.outerInput (T := T) (fun a ↦ x (Fin.castAdd r.numLeaves a)) i)
    (right := fun j ↦ x (Fin.natAdd (ctx.plug T).numLeaves j)) i

private lemma outerInput_left_natAdd_apply {X : Type*} (ctx : TreeContext) (r T : BinaryTree Unit)
    (x : Fin ((TreeContext.left ctx r).plug T).numLeaves → X) (j : Fin r.numLeaves) :
    (TreeContext.left ctx r).outerInput (T := T) x (Fin.natAdd ctx.outerLeaves j) =
      x (Fin.natAdd (ctx.plug T).numLeaves j) :=
  Fin.addCases_right (motive := fun _ ↦ X)
    (left := fun i ↦ ctx.outerInput (T := T) (fun a ↦ x (Fin.castAdd r.numLeaves a)) i)
    (right := fun j ↦ x (Fin.natAdd (ctx.plug T).numLeaves j)) j

private lemma outerInput_right_castAdd_apply {X : Type*} (l : BinaryTree Unit) (ctx : TreeContext)
    (T : BinaryTree Unit) (x : Fin ((TreeContext.right l ctx).plug T).numLeaves → X)
    (i : Fin l.numLeaves) :
    (TreeContext.right l ctx).outerInput (T := T) x (Fin.castAdd ctx.outerLeaves i) =
      x (Fin.castAdd (ctx.plug T).numLeaves i) :=
  Fin.addCases_left (motive := fun _ ↦ X)
    (left := fun i ↦ x (Fin.castAdd (ctx.plug T).numLeaves i))
    (right := fun j ↦ ctx.outerInput (T := T) (fun a ↦ x (Fin.natAdd l.numLeaves a)) j) i

private lemma outerInput_right_natAdd_apply {X : Type*} (l : BinaryTree Unit) (ctx : TreeContext)
    (T : BinaryTree Unit) (x : Fin ((TreeContext.right l ctx).plug T).numLeaves → X)
    (j : Fin ctx.outerLeaves) :
    (TreeContext.right l ctx).outerInput (T := T) x (Fin.natAdd l.numLeaves j) =
      ctx.outerInput (fun a ↦ x (Fin.natAdd l.numLeaves a)) j :=
  Fin.addCases_right (motive := fun _ ↦ X)
    (left := fun i ↦ x (Fin.castAdd (ctx.plug T).numLeaves i))
    (right := fun j ↦ ctx.outerInput (T := T) (fun a ↦ x (Fin.natAdd l.numLeaves a)) j) j

private lemma holeInput_hole {X : Type*} {T : BinaryTree Unit}
    (x : Fin (TreeContext.hole.plug T).numLeaves → X) :
    TreeContext.hole.holeInput (T := T) x = x := rfl

private lemma holeInput_left {X : Type*} (ctx : TreeContext) (r : BinaryTree Unit)
    {T : BinaryTree Unit} (x : Fin ((TreeContext.left ctx r).plug T).numLeaves → X) :
    (TreeContext.left ctx r).holeInput (T := T) x =
      ctx.holeInput (T := T) (fun a ↦ x (Fin.castAdd r.numLeaves a)) := rfl

private lemma holeInput_right {X : Type*} (l : BinaryTree Unit) (ctx : TreeContext)
    {T : BinaryTree Unit} (x : Fin ((TreeContext.right l ctx).plug T).numLeaves → X) :
    (TreeContext.right l ctx).holeInput (T := T) x =
      ctx.holeInput (T := T) (fun a ↦ x (Fin.natAdd l.numLeaves a)) := rfl

private lemma holeInput_pos : ∀ (ctx : TreeContext) {T : BinaryTree Unit}
    {x : Fin (ctx.plug T).numLeaves → ℝ},
    (∀ i, 0 < x i) → ∀ j, 0 < ctx.holeInput (T := T) x j
  | .hole, _, _, hx, j => hx j
  | .left ctx _, _, _, hx, j => by
      rw [holeInput_left]; exact holeInput_pos ctx (fun _ ↦ hx _) j
  | .right _ ctx, _, _, hx, j => by
      rw [holeInput_right]; exact holeInput_pos ctx (fun _ ↦ hx _) j

private lemma outerInput_pos : ∀ (ctx : TreeContext) {T : BinaryTree Unit}
    {x : Fin (ctx.plug T).numLeaves → ℝ},
    (∀ i, 0 < x i) → ∀ k, 0 < ctx.outerInput (T := T) x k
  | .hole, _, _, _, k => Fin.elim0 k
  | .left ctx r, T, x, hx, k => by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (k : Fin (ctx.outerLeaves + r.numLeaves))
      · rw [outerInput_left_castAdd_apply]; exact outerInput_pos ctx (fun _ ↦ hx _) i
      · rw [outerInput_left_natAdd_apply]; exact hx _
  | .right l ctx, T, x, hx, k => by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (k : Fin (l.numLeaves + ctx.outerLeaves))
      · rw [outerInput_right_castAdd_apply]; exact hx _
      · rw [outerInput_right_natAdd_apply]; exact outerInput_pos ctx (fun _ ↦ hx _) j

private lemma sum_plug_eq_hole_add_outer : ∀ (ctx : TreeContext) (T : BinaryTree Unit)
    (x : Fin (ctx.plug T).numLeaves → ℝ),
    (∑ i, x i) = (∑ j, ctx.holeInput (T := T) x j) + ∑ k, ctx.outerInput (T := T) x k
  | .hole, _, x => by
      rw [holeInput_hole]
      have h0 : ∑ k : Fin TreeContext.hole.outerLeaves,
          TreeContext.hole.outerInput (T := _) x k = 0 :=
        Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k)
      rw [h0, add_zero]; rfl
  | .left ctx r, T, x => by
      have h1 : (∑ i, x i) = (∑ i, x (Fin.castAdd r.numLeaves i)) +
          ∑ j, x (Fin.natAdd (ctx.plug T).numLeaves j) :=
        Fin.sum_univ_add (x : Fin ((ctx.plug T).numLeaves + r.numLeaves) → ℝ)
      have h2 : (∑ k, (TreeContext.left ctx r).outerInput (T := T) x k) =
          (∑ i, (TreeContext.left ctx r).outerInput (T := T) x (Fin.castAdd r.numLeaves i)) +
            ∑ j, (TreeContext.left ctx r).outerInput (T := T) x (Fin.natAdd ctx.outerLeaves j) :=
        Fin.sum_univ_add ((TreeContext.left ctx r).outerInput (T := T) x :
          Fin (ctx.outerLeaves + r.numLeaves) → ℝ)
      simp_rw [outerInput_left_castAdd_apply, outerInput_left_natAdd_apply] at h2
      rw [h1, h2, holeInput_left,
        sum_plug_eq_hole_add_outer ctx T (fun a ↦ x (Fin.castAdd r.numLeaves a))]
      ring
  | .right l ctx, T, x => by
      have h1 : (∑ i, x i) = (∑ i, x (Fin.castAdd (ctx.plug T).numLeaves i)) +
          ∑ j, x (Fin.natAdd l.numLeaves j) :=
        Fin.sum_univ_add (x : Fin (l.numLeaves + (ctx.plug T).numLeaves) → ℝ)
      have h2 : (∑ k, (TreeContext.right l ctx).outerInput (T := T) x k) =
          (∑ i, (TreeContext.right l ctx).outerInput (T := T) x (Fin.castAdd ctx.outerLeaves i)) +
            ∑ j, (TreeContext.right l ctx).outerInput (T := T) x (Fin.natAdd l.numLeaves j) :=
        Fin.sum_univ_add ((TreeContext.right l ctx).outerInput (T := T) x :
          Fin (l.numLeaves + ctx.outerLeaves) → ℝ)
      simp_rw [outerInput_right_castAdd_apply, outerInput_right_natAdd_apply] at h2
      rw [h1, h2, holeInput_right,
        sum_plug_eq_hole_add_outer ctx T (fun a ↦ x (Fin.natAdd l.numLeaves a))]
      ring

private lemma holeInput_mul : ∀ (ctx : TreeContext) {T : BinaryTree Unit}
    (a b : Fin (ctx.plug T).numLeaves → ℝ) (j : Fin T.numLeaves),
    ctx.holeInput (T := T) (fun i ↦ a i * b i) j =
      ctx.holeInput (T := T) a j * ctx.holeInput (T := T) b j
  | .hole, _, _, _, j => by simp only [holeInput_hole]
  | .left ctx _, _, a, b, j => by simp only [holeInput_left, holeInput_mul ctx]
  | .right _ ctx, _, a, b, j => by simp only [holeInput_right, holeInput_mul ctx]

private lemma outerInput_mul : ∀ (ctx : TreeContext) {T : BinaryTree Unit}
    (a b : Fin (ctx.plug T).numLeaves → ℝ) (k : Fin ctx.outerLeaves),
    ctx.outerInput (T := T) (fun i ↦ a i * b i) k =
      ctx.outerInput (T := T) a k * ctx.outerInput (T := T) b k
  | .hole, _, _, _, k => Fin.elim0 k
  | .left ctx r, _, a, b, k => by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (k : Fin (ctx.outerLeaves + r.numLeaves))
      · simp only [outerInput_left_castAdd_apply, outerInput_mul ctx]
      · simp only [outerInput_left_natAdd_apply]
  | .right l ctx, _, a, b, k => by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (k : Fin (l.numLeaves + ctx.outerLeaves))
      · simp only [outerInput_right_castAdd_apply]
      · simp only [outerInput_right_natAdd_apply, outerInput_mul ctx]

private lemma holeInput_apply {Ω : Type*} : ∀ (ctx : TreeContext) {T : BinaryTree Unit}
    (h : Fin (ctx.plug T).numLeaves → Ω → ℝ) (ω : Ω) (j : Fin T.numLeaves),
    ctx.holeInput (T := T) (fun i ↦ h i ω) j = ctx.holeInput (T := T) h j ω
  | .hole, _, _, _, _ => rfl
  | .left ctx _, _, _, _, _ => by simp only [holeInput_left, holeInput_apply ctx]
  | .right _ ctx, _, _, _, _ => by simp only [holeInput_right, holeInput_apply ctx]

private lemma outerInput_apply {Ω : Type*} : ∀ (ctx : TreeContext) {T : BinaryTree Unit}
    (h : Fin (ctx.plug T).numLeaves → Ω → ℝ) (ω : Ω) (k : Fin ctx.outerLeaves),
    ctx.outerInput (T := T) (fun i ↦ h i ω) k = ctx.outerInput (T := T) h k ω
  | .hole, _, _, _, k => Fin.elim0 k
  | .left ctx r, _, h, ω, k => by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (k : Fin (ctx.outerLeaves + r.numLeaves))
      · simp only [outerInput_left_castAdd_apply, outerInput_apply ctx]
      · simp only [outerInput_left_natAdd_apply]
  | .right l ctx, _, h, ω, k => by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (k : Fin (l.numLeaves + ctx.outerLeaves))
      · simp only [outerInput_right_castAdd_apply]
      · simp only [outerInput_right_natAdd_apply, outerInput_apply ctx]

private lemma outerInput_congr_eq {X : Type*} (ctx : TreeContext)
    {T₁ T₂ : BinaryTree Unit} (hT : T₁.numLeaves = T₂.numLeaves)
    (x₁ : Fin (ctx.plug T₁).numLeaves → X) (x₂ : Fin (ctx.plug T₂).numLeaves → X)
    (hx : ∀ i, x₁ i = x₂ (Fin.cast (by simp [hT]) i)) :
    ctx.outerInput x₁ = ctx.outerInput x₂ := by
  induction ctx with
  | hole => ext k; exact Fin.elim0 k
  | left ctx r ih =>
    refine funext (Fin.addCases (m := ctx.outerLeaves) (n := r.numLeaves)
      (fun i ↦ ?_) (fun j ↦ ?_))
    · rw [outerInput_left_castAdd_apply, outerInput_left_castAdd_apply]
      have ih' := ih (fun a ↦ x₁ (Fin.castAdd r.numLeaves a))
        (fun a ↦ x₂ (Fin.castAdd r.numLeaves a))
        (fun a ↦ by rw [hx (Fin.castAdd r.numLeaves a)]; congr 1)
      exact congrFun ih' i
    · rw [outerInput_left_natAdd_apply, outerInput_left_natAdd_apply]
      erw [hx _]; congr 1; ext; dsimp only [Fin.cast]
      simp only [Fin.val_natAdd, TreeContext.plug_numLeaves, hT]
  | right l ctx ih =>
    refine funext (Fin.addCases (m := l.numLeaves) (n := ctx.outerLeaves)
      (fun i ↦ ?_) (fun j ↦ ?_))
    · rw [outerInput_right_castAdd_apply, outerInput_right_castAdd_apply]
      erw [hx _]; congr 1
    · rw [outerInput_right_natAdd_apply, outerInput_right_natAdd_apply]
      have ih' := ih (fun a ↦ x₁ (Fin.natAdd l.numLeaves a))
        (fun a ↦ x₂ (Fin.natAdd l.numLeaves a))
        (fun a ↦ by rw [hx (Fin.natAdd l.numLeaves a)]; congr 1)
      exact congrFun ih' j

private lemma holeInput_congr_eq {X : Type*} (ctx : TreeContext)
    {T₁ T₂ : BinaryTree Unit} (hT : T₁.numLeaves = T₂.numLeaves)
    (x₁ : Fin (ctx.plug T₁).numLeaves → X) (x₂ : Fin (ctx.plug T₂).numLeaves → X)
    (hx : ∀ i, x₁ i = x₂ (Fin.cast (by simp [hT]) i)) :
    ∀ j, ctx.holeInput x₁ j = ctx.holeInput x₂ (Fin.cast hT j) := by
  induction ctx with
  | hole => exact hx
  | left ctx r ih =>
    exact ih (fun a ↦ x₁ (Fin.castAdd r.numLeaves a))
      (fun a ↦ x₂ (Fin.castAdd r.numLeaves a))
      (fun a ↦ by rw [hx (Fin.castAdd r.numLeaves a)]; congr 1)
  | right l ctx ih =>
    exact ih (fun a ↦ x₁ (Fin.natAdd l.numLeaves a))
      (fun a ↦ x₂ (Fin.natAdd l.numLeaves a))
      (fun a ↦ by rw [hx (Fin.natAdd l.numLeaves a)]; congr 1)

private lemma sSup_range_const_mul {ι : Type*} [Nonempty ι]
    (c : ℝ) (hc : 0 ≤ c) (g : ι → ℝ) (hg : BddAbove (Set.range g)) :
    sSup (Set.range (fun i ↦ c * g i)) = c * sSup (Set.range g) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [zero_mul]
    exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨_, rfl⟩; exact le_rfl))
      (le_csSup ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ ⟨Classical.arbitrary ι, rfl⟩)
  · obtain ⟨B, hB⟩ := hg
    have hbdd' : BddAbove (Set.range (fun j ↦ c * g j)) := by
      refine ⟨c * B, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact mul_le_mul_of_nonneg_left (hB ⟨j, rfl⟩) hc
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ ⟨i, rfl⟩) hc
    · rw [← le_div_iff₀' hpos]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      rw [le_div_iff₀' hpos]
      exact le_csSup hbdd' ⟨i, rfl⟩

/-! ### Second-Order Context Propagation and Rotation Bounds -/

/-- Bottom-up propagation of a hole second-order coefficient `B_hole` through a one-hole
context `ctx` with fixed hole mass `m_hole` and hole first-order coefficient `H_hole`. -/
noncomputable def secondOrderContextOp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) :
    (ctx : TreeContext) → (Fin ctx.outerLeaves → ℝ) →
    (Fin ctx.outerLeaves → Ω → ℝ) → (Fin ctx.outerLeaves → Ω → ℝ) →
    ℝ → (Ω → ℝ) → (Ω → ℝ) → Ω → ℝ
  | .hole, _, _, _, _, _, B_hole => B_hole
  | .left ctx r, G_out, h_out, B_out, m_hole, H_hole, B_hole =>
      let gL : Fin ctx.outerLeaves → ℝ := fun i ↦ G_out (Fin.castAdd r.numLeaves i)
      let gR : Fin r.numLeaves → ℝ := fun j ↦ G_out (Fin.natAdd ctx.outerLeaves j)
      let hL : Fin ctx.outerLeaves → Ω → ℝ := fun i ↦ h_out (Fin.castAdd r.numLeaves i)
      let hR : Fin r.numLeaves → Ω → ℝ := fun j ↦ h_out (Fin.natAdd ctx.outerLeaves j)
      let bL : Fin ctx.outerLeaves → Ω → ℝ := fun i ↦ B_out (Fin.castAdd r.numLeaves i)
      let bR : Fin r.numLeaves → Ω → ℝ := fun j ↦ B_out (Fin.natAdd ctx.outerLeaves j)
      let mL := m_hole + ∑ i, gL i
      secondOrderMerge μ f p (mL ^ 2) ((subtreeMass r gR) ^ 2)
        (fun ω ↦ (m_hole * H_hole ω + ∑ i, gL i * hL i ω) / mL) (subtreeFirstCoeff r gR hR)
        (secondOrderContextOp μ f p ctx gL hL bL m_hole H_hole B_hole)
        (subtreeSecondCoeff μ f p r gR hR bR)
  | .right l ctx, G_out, h_out, B_out, m_hole, H_hole, B_hole =>
      let gL : Fin l.numLeaves → ℝ := fun i ↦ G_out (Fin.castAdd ctx.outerLeaves i)
      let gR : Fin ctx.outerLeaves → ℝ := fun j ↦ G_out (Fin.natAdd l.numLeaves j)
      let hL : Fin l.numLeaves → Ω → ℝ := fun i ↦ h_out (Fin.castAdd ctx.outerLeaves i)
      let hR : Fin ctx.outerLeaves → Ω → ℝ := fun j ↦ h_out (Fin.natAdd l.numLeaves j)
      let bL : Fin l.numLeaves → Ω → ℝ := fun i ↦ B_out (Fin.castAdd ctx.outerLeaves i)
      let bR : Fin ctx.outerLeaves → Ω → ℝ := fun j ↦ B_out (Fin.natAdd l.numLeaves j)
      let mR := m_hole + ∑ j, gR j
      secondOrderMerge μ f p ((subtreeMass l gL) ^ 2) (mR ^ 2)
        (subtreeFirstCoeff l gL hL) (fun ω ↦ (m_hole * H_hole ω + ∑ j, gR j * hR j ω) / mR)
        (subtreeSecondCoeff μ f p l gL hL bL)
        (secondOrderContextOp μ f p ctx gR hR bR m_hole H_hole B_hole)

@[simp] theorem secondOrderContextOp_hole {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    (G_out : Fin TreeContext.hole.outerLeaves → ℝ)
    (h_out B_out : Fin TreeContext.hole.outerLeaves → Ω → ℝ)
    (m_hole : ℝ) (H_hole B_hole : Ω → ℝ) :
    secondOrderContextOp μ f p .hole G_out h_out B_out m_hole H_hole B_hole = B_hole := by
  unfold secondOrderContextOp; rfl

@[simp] theorem secondOrderContextOp_left {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    (ctx : TreeContext) (r : BinaryTree Unit)
    (G_out : Fin (TreeContext.left ctx r).outerLeaves → ℝ)
    (h_out B_out : Fin (TreeContext.left ctx r).outerLeaves → Ω → ℝ)
    (m_hole : ℝ) (H_hole B_hole : Ω → ℝ) :
    secondOrderContextOp μ f p (.left ctx r) G_out h_out B_out m_hole H_hole B_hole =
      let gL : Fin ctx.outerLeaves → ℝ := fun i ↦ G_out (Fin.castAdd r.numLeaves i)
      let gR : Fin r.numLeaves → ℝ := fun j ↦ G_out (Fin.natAdd ctx.outerLeaves j)
      let hL : Fin ctx.outerLeaves → Ω → ℝ := fun i ↦ h_out (Fin.castAdd r.numLeaves i)
      let hR : Fin r.numLeaves → Ω → ℝ := fun j ↦ h_out (Fin.natAdd ctx.outerLeaves j)
      let bL : Fin ctx.outerLeaves → Ω → ℝ := fun i ↦ B_out (Fin.castAdd r.numLeaves i)
      let bR : Fin r.numLeaves → Ω → ℝ := fun j ↦ B_out (Fin.natAdd ctx.outerLeaves j)
      let mL := m_hole + ∑ i, gL i
      secondOrderMerge μ f p (mL ^ 2) ((subtreeMass r gR) ^ 2)
        (fun ω ↦ (m_hole * H_hole ω + ∑ i, gL i * hL i ω) / mL) (subtreeFirstCoeff r gR hR)
        (secondOrderContextOp μ f p ctx gL hL bL m_hole H_hole B_hole)
        (subtreeSecondCoeff μ f p r gR hR bR) := by
  rw [secondOrderContextOp.eq_2]

@[simp] theorem secondOrderContextOp_right {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    (l : BinaryTree Unit) (ctx : TreeContext)
    (G_out : Fin (TreeContext.right l ctx).outerLeaves → ℝ)
    (h_out B_out : Fin (TreeContext.right l ctx).outerLeaves → Ω → ℝ)
    (m_hole : ℝ) (H_hole B_hole : Ω → ℝ) :
    secondOrderContextOp μ f p (.right l ctx) G_out h_out B_out m_hole H_hole B_hole =
      let gL : Fin l.numLeaves → ℝ := fun i ↦ G_out (Fin.castAdd ctx.outerLeaves i)
      let gR : Fin ctx.outerLeaves → ℝ := fun j ↦ G_out (Fin.natAdd l.numLeaves j)
      let hL : Fin l.numLeaves → Ω → ℝ := fun i ↦ h_out (Fin.castAdd ctx.outerLeaves i)
      let hR : Fin ctx.outerLeaves → Ω → ℝ := fun j ↦ h_out (Fin.natAdd l.numLeaves j)
      let bL : Fin l.numLeaves → Ω → ℝ := fun i ↦ B_out (Fin.castAdd ctx.outerLeaves i)
      let bR : Fin ctx.outerLeaves → Ω → ℝ := fun j ↦ B_out (Fin.natAdd l.numLeaves j)
      let mR := m_hole + ∑ j, gR j
      secondOrderMerge μ f p ((subtreeMass l gL) ^ 2) (mR ^ 2)
        (subtreeFirstCoeff l gL hL) (fun ω ↦ (m_hole * H_hole ω + ∑ j, gR j * hR j ω) / mR)
        (subtreeSecondCoeff μ f p l gL hL bL)
        (secondOrderContextOp μ f p ctx gR hR bR m_hole H_hole B_hole) := by
  rw [secondOrderContextOp.eq_3]

/-- Cumulative ancestor mass attenuation factor `∏_ℓ (G_{V_ℓ} / (G_{V_ℓ} + G_{S_ℓ}))`
along a one-hole context `ctx` for hole mass `m_hole` (Appendix E.2, lines 1535–1546). -/
noncomputable def contextAncestorFactor :
    (ctx : TreeContext) → (Fin ctx.outerLeaves → ℝ) → ℝ → ℝ
  | .hole, _, _ => 1
  | .left ctx r, G_out, m_hole =>
      let gL : Fin ctx.outerLeaves → ℝ := fun i ↦ G_out (Fin.castAdd r.numLeaves i)
      let gR : Fin r.numLeaves → ℝ := fun j ↦ G_out (Fin.natAdd ctx.outerLeaves j)
      let mL := m_hole + ∑ i, gL i
      (mL / (mL + subtreeMass r gR)) * contextAncestorFactor ctx gL m_hole
  | .right l ctx, G_out, m_hole =>
      let gL : Fin l.numLeaves → ℝ := fun i ↦ G_out (Fin.castAdd ctx.outerLeaves i)
      let gR : Fin ctx.outerLeaves → ℝ := fun j ↦ G_out (Fin.natAdd l.numLeaves j)
      let mR := m_hole + ∑ j, gR j
      (mR / (subtreeMass l gL + mR)) * contextAncestorFactor ctx gR m_hole

@[simp] theorem contextAncestorFactor_hole
    (G_out : Fin TreeContext.hole.outerLeaves → ℝ) (m_hole : ℝ) :
    contextAncestorFactor .hole G_out m_hole = 1 := by
  rw [contextAncestorFactor.eq_1]

@[simp] theorem contextAncestorFactor_left (ctx : TreeContext) (r : BinaryTree Unit)
    (G_out : Fin (TreeContext.left ctx r).outerLeaves → ℝ) (m_hole : ℝ) :
    contextAncestorFactor (.left ctx r) G_out m_hole =
      let gL : Fin ctx.outerLeaves → ℝ := fun i ↦ G_out (Fin.castAdd r.numLeaves i)
      let gR : Fin r.numLeaves → ℝ := fun j ↦ G_out (Fin.natAdd ctx.outerLeaves j)
      let mL := m_hole + ∑ i, gL i
      (mL / (mL + subtreeMass r gR)) * contextAncestorFactor ctx gL m_hole := by
  rw [contextAncestorFactor.eq_2]

@[simp] theorem contextAncestorFactor_right (l : BinaryTree Unit) (ctx : TreeContext)
    (G_out : Fin (TreeContext.right l ctx).outerLeaves → ℝ) (m_hole : ℝ) :
    contextAncestorFactor (.right l ctx) G_out m_hole =
      let gL : Fin l.numLeaves → ℝ := fun i ↦ G_out (Fin.castAdd ctx.outerLeaves i)
      let gR : Fin ctx.outerLeaves → ℝ := fun j ↦ G_out (Fin.natAdd l.numLeaves j)
      let mR := m_hole + ∑ j, gR j
      (mR / (subtreeMass l gL + mR)) * contextAncestorFactor ctx gR m_hole := by
  rw [contextAncestorFactor.eq_3]

theorem contextAncestorFactor_pos :
    ∀ (ctx : TreeContext) {G_out : Fin ctx.outerLeaves → ℝ} {m_hole : ℝ},
      0 < m_hole → (∀ i, 0 < G_out i) → 0 < contextAncestorFactor ctx G_out m_hole
  | .hole, _, _, _, _ => by rw [contextAncestorFactor_hole]; exact zero_lt_one
  | .left ctx r, G_out, m_hole, hm, hG => by
      rw [contextAncestorFactor_left]; dsimp only
      have hmL : 0 < m_hole + ∑ i : Fin ctx.outerLeaves, G_out (Fin.castAdd r.numLeaves i) :=
        add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun i _ ↦ le_of_lt (hG _))
      exact mul_pos (div_pos hmL (add_pos hmL (subtreeMass_pos fun j ↦ hG _)))
        (contextAncestorFactor_pos ctx hm fun _ ↦ hG _)
  | .right l ctx, G_out, m_hole, hm, hG => by
      rw [contextAncestorFactor_right]; dsimp only
      have hmR : 0 < m_hole + ∑ j : Fin ctx.outerLeaves, G_out (Fin.natAdd l.numLeaves j) :=
        add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun j _ ↦ le_of_lt (hG _))
      exact mul_pos (div_pos hmR (add_pos (subtreeMass_pos fun _ ↦ hG _) hmR))
        (contextAncestorFactor_pos ctx hm fun _ ↦ hG _)

theorem contextAncestorFactor_le_one :
    ∀ (ctx : TreeContext) {G_out : Fin ctx.outerLeaves → ℝ} {m_hole : ℝ},
      0 < m_hole → (∀ i, 0 < G_out i) → contextAncestorFactor ctx G_out m_hole ≤ 1
  | .hole, _, _, _, _ => by rw [contextAncestorFactor_hole]
  | .left ctx r, G_out, m_hole, hm, hG => by
      rw [contextAncestorFactor_left]; dsimp only
      let gL : Fin ctx.outerLeaves → ℝ := fun i ↦ G_out (Fin.castAdd r.numLeaves i)
      let gR : Fin r.numLeaves → ℝ := fun j ↦ G_out (Fin.natAdd ctx.outerLeaves j)
      have hmL : 0 < m_hole + ∑ i, gL i :=
        add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun i _ ↦ le_of_lt (hG _))
      have hmR := subtreeMass_pos (T := r) (G := gR) fun _ ↦ hG _
      have hfac := contextAncestorFactor_pos ctx (G_out := gL) hm (fun _ ↦ hG _)
      calc _ ≤ 1 * contextAncestorFactor ctx gL m_hole :=
            mul_le_mul_of_nonneg_right ((div_le_one (add_pos hmL hmR)).mpr (by linarith))
              (le_of_lt hfac)
        _ ≤ 1 := by rw [one_mul]; exact contextAncestorFactor_le_one ctx hm fun _ ↦ hG _
  | .right l ctx, G_out, m_hole, hm, hG => by
      rw [contextAncestorFactor_right]; dsimp only
      let gL : Fin l.numLeaves → ℝ := fun i ↦ G_out (Fin.castAdd ctx.outerLeaves i)
      let gR : Fin ctx.outerLeaves → ℝ := fun j ↦ G_out (Fin.natAdd l.numLeaves j)
      have hmL := subtreeMass_pos (T := l) (G := gL) fun _ ↦ hG _
      have hmR : 0 < m_hole + ∑ j, gR j :=
        add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun j _ ↦ le_of_lt (hG _))
      have hfac := contextAncestorFactor_pos ctx (G_out := gR) hm (fun _ ↦ hG _)
      calc _ ≤ 1 * contextAncestorFactor ctx gR m_hole :=
            mul_le_mul_of_nonneg_right ((div_le_one (add_pos hmL hmR)).mpr (by linarith))
              (le_of_lt hfac)
        _ ≤ 1 := by rw [one_mul]; exact contextAncestorFactor_le_one ctx hm fun _ ↦ hG _

/-- Exact ancestor product formula for second-order context propagation
(Appendix E.2, lines 1535–1546):
`secondOrderContextOp ... B₁ - secondOrderContextOp ... B₂ = (∏_ℓ λ_ℓ) (B₁ - B₂)`. -/
theorem secondOrderContextOp_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) :
    ∀ (ctx : TreeContext) (G_out : Fin ctx.outerLeaves → ℝ)
      (h_out B_out : Fin ctx.outerLeaves → Ω → ℝ)
      {m_hole : ℝ} (_ : 0 < m_hole) (_ : ∀ i, 0 < G_out i)
      (H_hole B₁ B₂ : Ω → ℝ) (ω : Ω),
      secondOrderContextOp μ f p ctx G_out h_out B_out m_hole H_hole B₁ ω -
        secondOrderContextOp μ f p ctx G_out h_out B_out m_hole H_hole B₂ ω =
      contextAncestorFactor ctx G_out m_hole * (B₁ ω - B₂ ω)
  | .hole, _, _, _, _, _, _, _, _, _, _ => by
      rw [secondOrderContextOp_hole, secondOrderContextOp_hole, contextAncestorFactor_hole,
        one_mul]
  | .left ctx r, G_out, h_out, B_out, m_hole, hm, hG, H_hole, B₁, B₂, ω => by
      rw [secondOrderContextOp_left, secondOrderContextOp_left, contextAncestorFactor_left]
      dsimp only
      rw [secondOrderMerge_apply, secondOrderMerge_apply]
      let gL : Fin ctx.outerLeaves → ℝ := fun i ↦ G_out (Fin.castAdd r.numLeaves i)
      let gR : Fin r.numLeaves → ℝ := fun j ↦ G_out (Fin.natAdd ctx.outerLeaves j)
      let hL : Fin ctx.outerLeaves → Ω → ℝ := fun i ↦ h_out (Fin.castAdd r.numLeaves i)
      let bL : Fin ctx.outerLeaves → Ω → ℝ := fun i ↦ B_out (Fin.castAdd r.numLeaves i)
      have hmL : 0 < m_hole + ∑ i, gL i :=
        add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun i _ ↦ le_of_lt (hG _))
      have hmR := subtreeMass_pos (T := r) (G := gR) fun _ ↦ hG _
      have hroot : 1 - leadingRoot ((m_hole + ∑ i, gL i) ^ 2) ((subtreeMass r gR) ^ 2) =
          (m_hole + ∑ i, gL i) / (m_hole + ∑ i, gL i + subtreeMass r gR) := by
        rw [one_sub_leadingRoot (sq_pos_of_pos hmL) (sq_pos_of_pos hmR),
          Real.sqrt_sq (le_of_lt hmL), Real.sqrt_sq (le_of_lt hmR)]
      have ih := secondOrderContextOp_sub μ f p ctx gL hL bL hm (fun _ ↦ hG _) H_hole B₁ B₂ ω
      calc _ = (1 - leadingRoot ((m_hole + ∑ i, gL i) ^ 2) ((subtreeMass r gR) ^ 2)) *
            (secondOrderContextOp μ f p ctx gL hL bL m_hole H_hole B₁ ω -
            secondOrderContextOp μ f p ctx gL hL bL m_hole H_hole B₂ ω) := by ring
        _ = _ := by rw [hroot, ih]; ring
  | .right l ctx, G_out, h_out, B_out, m_hole, hm, hG, H_hole, B₁, B₂, ω => by
      rw [secondOrderContextOp_right, secondOrderContextOp_right, contextAncestorFactor_right]
      dsimp only
      rw [secondOrderMerge_apply, secondOrderMerge_apply]
      let gL : Fin l.numLeaves → ℝ := fun i ↦ G_out (Fin.castAdd ctx.outerLeaves i)
      let gR : Fin ctx.outerLeaves → ℝ := fun j ↦ G_out (Fin.natAdd l.numLeaves j)
      let hR : Fin ctx.outerLeaves → Ω → ℝ := fun j ↦ h_out (Fin.natAdd l.numLeaves j)
      let bR : Fin ctx.outerLeaves → Ω → ℝ := fun j ↦ B_out (Fin.natAdd l.numLeaves j)
      have hmL := subtreeMass_pos (T := l) (G := gL) fun _ ↦ hG _
      have hmR : 0 < m_hole + ∑ j, gR j :=
        add_pos_of_pos_of_nonneg hm (Finset.sum_nonneg fun j _ ↦ le_of_lt (hG _))
      have ih := secondOrderContextOp_sub μ f p ctx gR hR bR hm (fun _ ↦ hG _) H_hole B₁ B₂ ω
      calc _ = leadingRoot ((subtreeMass l gL) ^ 2) ((m_hole + ∑ j, gR j) ^ 2) *
            (secondOrderContextOp μ f p ctx gR hR bR m_hole H_hole B₁ ω -
            secondOrderContextOp μ f p ctx gR hR bR m_hole H_hole B₂ ω) := by ring
        _ = _ := by rw [leadingRoot_sq_weights hmL hmR, ih]; ring

private lemma subtreeSecondCoeff_plug {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) :
    ∀ (ctx : TreeContext) (T : BinaryTree Unit)
      (G : Fin (ctx.plug T).numLeaves → ℝ)
      (h B : Fin (ctx.plug T).numLeaves → Ω → ℝ),
      (∀ i, 0 < G i) →
      subtreeSecondCoeff μ f p (ctx.plug T) G h B =
        secondOrderContextOp μ f p ctx
          (ctx.outerInput G) (ctx.outerInput h) (ctx.outerInput B)
          (subtreeMass T (ctx.holeInput G))
          (subtreeFirstCoeff T (ctx.holeInput G) (ctx.holeInput h))
          (subtreeSecondCoeff μ f p T (ctx.holeInput G) (ctx.holeInput h) (ctx.holeInput B))
  | .hole, _, _, _, _, _ => by rw [secondOrderContextOp_hole]; rfl
  | .left ctx r, T, G, h, B, hG => by
      let gL : Fin (ctx.plug T).numLeaves → ℝ := fun i ↦ G (Fin.castAdd r.numLeaves i)
      let hL : Fin (ctx.plug T).numLeaves → Ω → ℝ := fun i ↦ h (Fin.castAdd r.numLeaves i)
      let bL : Fin (ctx.plug T).numLeaves → Ω → ℝ := fun i ↦ B (Fin.castAdd r.numLeaves i)
      have hgL : ∀ i, 0 < gL i := fun _ ↦ hG _
      have hmL : subtreeMass (ctx.plug T) gL =
          subtreeMass T (ctx.holeInput gL) + ∑ i, (ctx.outerInput gL) i := by
        rw [subtreeMass_eq_sum, subtreeMass_eq_sum, sum_plug_eq_hole_add_outer]
      have hHL : subtreeFirstCoeff (ctx.plug T) gL hL =
          fun ω ↦ (subtreeMass T (ctx.holeInput gL) *
              subtreeFirstCoeff T (ctx.holeInput gL) (ctx.holeInput hL) ω +
            ∑ i, (ctx.outerInput gL) i * (ctx.outerInput hL) i ω) /
              (subtreeMass T (ctx.holeInput gL) + ∑ i, (ctx.outerInput gL) i) := by
        ext ω
        rw [subtreeFirstCoeff_eq_weighted_avg (ctx.plug T) hgL hL ω,
          ← subtreeMass_eq_sum (ctx.plug T) gL, hmL]
        congr 1; have hhin := holeInput_pos ctx hgL
        rw [subtreeFirstCoeff_eq_weighted_avg T hhin _ ω, ← subtreeMass_eq_sum T (ctx.holeInput gL),
          mul_div_cancel₀ _ (ne_of_gt (subtreeMass_pos hhin))]
        simpa only [holeInput_mul, outerInput_mul, holeInput_apply, outerInput_apply] using
          sum_plug_eq_hole_add_outer ctx T (fun i ↦ gL i * hL i ω)
      rw [secondOrderContextOp_left]
      dsimp only
      simp_rw [outerInput_left_castAdd_apply, outerInput_left_natAdd_apply]
      change secondOrderMerge μ f p _ _ _ _
        (subtreeSecondCoeff μ f p (ctx.plug T) gL hL bL) _ = _
      rw [subtreeSecondCoeff_plug μ f p ctx T gL hL bL hgL, hmL, hHL]; rfl
  | .right l ctx, T, G, h, B, hG => by
      let gR : Fin (ctx.plug T).numLeaves → ℝ := fun j ↦ G (Fin.natAdd l.numLeaves j)
      let hR : Fin (ctx.plug T).numLeaves → Ω → ℝ := fun j ↦ h (Fin.natAdd l.numLeaves j)
      let bR : Fin (ctx.plug T).numLeaves → Ω → ℝ := fun j ↦ B (Fin.natAdd l.numLeaves j)
      have hgR : ∀ j, 0 < gR j := fun _ ↦ hG _
      have hmR : subtreeMass (ctx.plug T) gR =
          subtreeMass T (ctx.holeInput gR) + ∑ j, (ctx.outerInput gR) j := by
        rw [subtreeMass_eq_sum, subtreeMass_eq_sum, sum_plug_eq_hole_add_outer]
      have hHR : subtreeFirstCoeff (ctx.plug T) gR hR =
          fun ω ↦ (subtreeMass T (ctx.holeInput gR) *
              subtreeFirstCoeff T (ctx.holeInput gR) (ctx.holeInput hR) ω +
            ∑ j, (ctx.outerInput gR) j * (ctx.outerInput hR) j ω) /
              (subtreeMass T (ctx.holeInput gR) + ∑ j, (ctx.outerInput gR) j) := by
        ext ω
        rw [subtreeFirstCoeff_eq_weighted_avg (ctx.plug T) hgR hR ω,
          ← subtreeMass_eq_sum (ctx.plug T) gR, hmR]
        congr 1; have hhin := holeInput_pos ctx hgR
        rw [subtreeFirstCoeff_eq_weighted_avg T hhin _ ω, ← subtreeMass_eq_sum T (ctx.holeInput gR),
          mul_div_cancel₀ _ (ne_of_gt (subtreeMass_pos hhin))]
        simpa only [holeInput_mul, outerInput_mul, holeInput_apply, outerInput_apply] using
          sum_plug_eq_hole_add_outer ctx T (fun j ↦ gR j * hR j ω)
      rw [secondOrderContextOp_right]
      dsimp only
      simp_rw [outerInput_right_castAdd_apply, outerInput_right_natAdd_apply]
      change secondOrderMerge μ f p _ _ _ _ _
        (subtreeSecondCoeff μ f p (ctx.plug T) gR hR bR) = _
      rw [subtreeSecondCoeff_plug μ f p ctx T gR hR bR hgR, hmR, hHR]; rfl

private lemma subtreeSecondCoeff_cast_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {T₁ T₂ : BinaryTree Unit} (hT : T₁ = T₂)
    (G₂ : Fin T₂.numLeaves → ℝ) (h₂ B₂ : Fin T₂.numLeaves → Ω → ℝ) :
    subtreeSecondCoeff μ f p T₁
      (fun i ↦ G₂ (Fin.cast (congrArg BinaryTree.numLeaves hT) i))
      (fun i ↦ h₂ (Fin.cast (congrArg BinaryTree.numLeaves hT) i))
      (fun i ↦ B₂ (Fin.cast (congrArg BinaryTree.numLeaves hT) i)) =
    subtreeSecondCoeff μ f p T₂ G₂ h₂ B₂ := by subst hT; rfl

/-- Local rotation curvature `𝒞(A_ρ, B_ρ, C_ρ)` attached to an elementary rotation `ρ`. -/
noncomputable def stepRotationCurvature {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} {T₁ T₂ : TreeN n} (ρ : ElementaryRotation T₁.1 T₂.1)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) : Ω → ℝ :=
  let G₁_plug := fun i ↦
    G (Fin.cast (T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)).symm i)
  let h₁_plug := fun i ↦
    h (Fin.cast (T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)).symm i)
  let B₁_plug := fun i ↦
    B (Fin.cast (T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)).symm i)
  rotationCurvature μ f p ρ.A ρ.B ρ.C
    (by simp [Nat.add_assoc])
    (by simp [Nat.add_assoc])
    (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug) (ρ.ctx.holeInput B₁_plug)

private lemma stepRotationCurvature_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} {T₁ T₂ : TreeN n} (ρ : ElementaryRotation T₁.1 T₂.1)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (ω : Ω) :
    let hlen₁ := T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)
    let G₁_plug := fun i ↦ G (Fin.cast hlen₁.symm i)
    let h₁_plug := fun i ↦ h (Fin.cast hlen₁.symm i)
    let B₁_plug := fun i ↦ B (Fin.cast hlen₁.symm i)
    stepRotationCurvature μ f p ρ G h B ω =
      subtreeSecondCoeff μ f p ((ρ.A △ ρ.B) △ ρ.C)
        (fun i ↦ ρ.ctx.holeInput G₁_plug (Fin.cast (by simp [Nat.add_assoc]) i))
        (fun i ↦ ρ.ctx.holeInput h₁_plug (Fin.cast (by simp [Nat.add_assoc]) i))
        (fun i ↦ ρ.ctx.holeInput B₁_plug (Fin.cast (by simp [Nat.add_assoc]) i)) ω -
      subtreeSecondCoeff μ f p (ρ.A △ (ρ.B △ ρ.C))
        (fun i ↦ ρ.ctx.holeInput G₁_plug (Fin.cast (by simp [Nat.add_assoc]) i))
        (fun i ↦ ρ.ctx.holeInput h₁_plug (Fin.cast (by simp [Nat.add_assoc]) i))
        (fun i ↦ ρ.ctx.holeInput B₁_plug (Fin.cast (by simp [Nat.add_assoc]) i)) ω := by
  unfold stepRotationCurvature
  exact rotationCurvature_apply μ f p ρ.A ρ.B ρ.C _ _ _ _ _ ω

/-- Lipschitz modulus `L_ρ` of the surrounding first-order averaging context on second-order
coefficients in `normCoeff` (Section 8, line 643). -/
noncomputable def rotationContextModulus {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} {T₁ T₂ : TreeN n} (ρ : ElementaryRotation T₁.1 T₂.1)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) : ℝ :=
  let G₁_plug := fun i ↦
    G (Fin.cast (T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)).symm i)
  let h₁_plug := fun i ↦
    h (Fin.cast (T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)).symm i)
  let B₁_plug := fun i ↦
    B (Fin.cast (T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)).symm i)
  let ctxOp := secondOrderContextOp μ f p ρ.ctx (ρ.ctx.outerInput G₁_plug)
    (ρ.ctx.outerInput h₁_plug) (ρ.ctx.outerInput B₁_plug)
    (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug))
    (subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
      (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug))
  sSup { r : ℝ | ∃ U V : Ω → ℝ, 0 < normCoeff (fun ω ↦ U ω - V ω) ∧
    r = normCoeff (fun ω ↦ ctxOp U ω - ctxOp V ω) / normCoeff (fun ω ↦ U ω - V ω) }

theorem rotationContextModulus_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} {T₁ T₂ : TreeN n} (ρ : ElementaryRotation T₁.1 T₂.1)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (hnorm_nonneg : ∀ g, 0 ≤ normCoeff g) :
    0 ≤ rotationContextModulus normCoeff μ f p ρ G h B := by
  unfold rotationContextModulus
  exact Real.sSup_nonneg
    (by rintro r ⟨_, _, hd, rfl⟩; exact div_nonneg (hnorm_nonneg _) (le_of_lt hd))

private lemma step_plug_pos {n : ℕ} {T₁ T₂ : TreeN n} (ρ : ElementaryRotation T₁.1 T₂.1)
    {G : Fin n → ℝ} (hG : ∀ i, 0 < G i) :
    let G₁_plug := fun i ↦
      G (Fin.cast (T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)).symm i)
    0 < subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug) ∧
      ∀ k, 0 < ρ.ctx.outerInput G₁_plug k :=
  ⟨subtreeMass_pos (holeInput_pos ρ.ctx fun _ ↦ hG _), outerInput_pos ρ.ctx fun _ ↦ hG _⟩

/-- In the square-root chart, the context Lipschitz modulus `L_ρ` satisfies `L_ρ ≤ 1` for every
homogeneous seminorm `normCoeff` (Section 8, line 643). -/
theorem rotationContextModulus_le_one {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} {T₁ T₂ : TreeN n} (ρ : ElementaryRotation T₁.1 T₂.1)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (hG : ∀ i, 0 < G i)
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g) :
    rotationContextModulus normCoeff μ f p ρ G h B ≤ 1 := by
  obtain ⟨hm, hGout⟩ := step_plug_pos ρ hG
  unfold rotationContextModulus
  dsimp only
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨U, V, hd, rfl⟩
  let hlen₁ := T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)
  let G₁_plug := fun i ↦ G (Fin.cast hlen₁.symm i)
  let h₁_plug := fun i ↦ h (Fin.cast hlen₁.symm i)
  let B₁_plug := fun i ↦ B (Fin.cast hlen₁.symm i)
  have hsub : (fun ω ↦ secondOrderContextOp μ f p ρ.ctx (ρ.ctx.outerInput G₁_plug)
        (ρ.ctx.outerInput h₁_plug) (ρ.ctx.outerInput B₁_plug)
        (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug))
        (subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
          (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug)) U ω -
      secondOrderContextOp μ f p ρ.ctx (ρ.ctx.outerInput G₁_plug)
        (ρ.ctx.outerInput h₁_plug) (ρ.ctx.outerInput B₁_plug)
        (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug))
        (subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
          (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug)) V ω) =
      fun ω ↦ contextAncestorFactor ρ.ctx (ρ.ctx.outerInput G₁_plug)
        (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug)) *
        (U ω - V ω) := by
    ext ω; exact secondOrderContextOp_sub μ f p ρ.ctx _ _ _ hm hGout _ U V ω
  rw [hsub, hnorm_smul, abs_of_pos (contextAncestorFactor_pos ρ.ctx hm hGout),
    mul_div_cancel_right₀ _ (ne_of_gt hd)]
  exact contextAncestorFactor_le_one ρ.ctx hm hGout

/-- Specialization of `L_ρ ≤ 1` in the square-root chart to `tvNorm μ` (`L^1`), `tvDist μ`
(`(1/2) ‖·‖_1`), and the full `L^∞`-unit-ball dual seminorm (Section 8, line 643). -/
theorem rotationContextModulus_le_one_canonical {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} {T₁ T₂ : TreeN n} (ρ : ElementaryRotation T₁.1 T₂.1)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (hG : ∀ i, 0 < G i) :
    rotationContextModulus (tvNorm μ) μ f p ρ G h B ≤ 1 ∧
    rotationContextModulus (fun g ↦ (1 / 2 : ℝ) * tvNorm μ g) μ f p ρ G h B ≤ 1 ∧
    rotationContextModulus (qoiSeminorm μ { φ : Ω → ℝ | Measurable φ ∧ ∀ ω, |φ ω| ≤ 1 })
      μ f p ρ G h B ≤ 1 := by
  have htv_smul : ∀ (c : ℝ) (g : Ω → ℝ), tvNorm μ (fun ω ↦ c * g ω) = |c| * tvNorm μ g :=
    fun c g ↦ by
      simp only [tvNorm_def, abs_mul, integral_const_mul]
  exact ⟨rotationContextModulus_le_one _ μ f p ρ G h B hG htv_smul,
    rotationContextModulus_le_one _ μ f p ρ G h B hG (fun c g ↦ by
      rw [htv_smul]; ring),
    rotationContextModulus_le_one _ μ f p ρ G h B hG (qoiSeminorm_smul μ _)⟩

private lemma rotationDir_cases (d : RotationDir) :
    d = .leftToRight ∨ d = .rightToLeft := by
  cases d <;> simp

private lemma rootSecondCoeff_step_sign {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} {T₁ T₂ : TreeN n} (ρ : ElementaryRotation T₁.1 T₂.1)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (hG : ∀ i, 0 < G i) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      (fun ω ↦ rootSecondCoeff μ f p T₁ G h B ω - rootSecondCoeff μ f p T₂ G h B ω) =
        fun ω ↦ sgn * (contextAncestorFactor ρ.ctx
          (ρ.ctx.outerInput (fun i ↦ G (Fin.cast
            (T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)).symm i)))
          (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput (fun i ↦ G (Fin.cast
            (T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)).symm i)))) *
          stepRotationCurvature μ f p ρ G h B ω) := by
  let hlen₁ := T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)
  let hlen₂ := T₂.2.symm.trans (congrArg BinaryTree.numLeaves ρ.right_eq)
  let G₁_plug := fun i ↦ G (Fin.cast hlen₁.symm i)
  let h₁_plug := fun i ↦ h (Fin.cast hlen₁.symm i)
  let B₁_plug := fun i ↦ B (Fin.cast hlen₁.symm i)
  let G₂_plug := fun i ↦ G (Fin.cast hlen₂.symm i)
  let h₂_plug := fun i ↦ h (Fin.cast hlen₂.symm i)
  let B₂_plug := fun i ↦ B (Fin.cast hlen₂.symm i)
  have hG₁_cast : (fun i ↦ G (Fin.cast T₁.2
      (Fin.cast (congrArg BinaryTree.numLeaves ρ.left_eq.symm) i))) = G₁_plug :=
    funext fun i ↦ congrArg G (Fin.ext rfl)
  have hh₁_cast : (fun i ↦ h (Fin.cast T₁.2
      (Fin.cast (congrArg BinaryTree.numLeaves ρ.left_eq.symm) i))) = h₁_plug :=
    funext fun i ↦ congrArg h (Fin.ext rfl)
  have hB₁_cast : (fun i ↦ B (Fin.cast T₁.2
      (Fin.cast (congrArg BinaryTree.numLeaves ρ.left_eq.symm) i))) = B₁_plug :=
    funext fun i ↦ congrArg B (Fin.ext rfl)
  have hG₂_cast : (fun i ↦ G (Fin.cast T₂.2
      (Fin.cast (congrArg BinaryTree.numLeaves ρ.right_eq.symm) i))) = G₂_plug :=
    funext fun i ↦ congrArg G (Fin.ext rfl)
  have hh₂_cast : (fun i ↦ h (Fin.cast T₂.2
      (Fin.cast (congrArg BinaryTree.numLeaves ρ.right_eq.symm) i))) = h₂_plug :=
    funext fun i ↦ congrArg h (Fin.ext rfl)
  have hB₂_cast : (fun i ↦ B (Fin.cast T₂.2
      (Fin.cast (congrArg BinaryTree.numLeaves ρ.right_eq.symm) i))) = B₂_plug :=
    funext fun i ↦ congrArg B (Fin.ext rfl)
  have hnum_lr : (ρ.dir.leftTree ρ.A ρ.B ρ.C).numLeaves =
      (ρ.dir.rightTree ρ.A ρ.B ρ.C).numLeaves := by simp
  have hhole_G : ∀ i, ρ.ctx.holeInput G₂_plug (Fin.cast hnum_lr i) =
      ρ.ctx.holeInput G₁_plug i := fun i ↦
    (holeInput_congr_eq ρ.ctx hnum_lr _ _ (fun a ↦ congrArg G (Fin.ext rfl)) i).symm
  have hhole_h : ∀ i, ρ.ctx.holeInput h₂_plug (Fin.cast hnum_lr i) =
      ρ.ctx.holeInput h₁_plug i := fun i ↦
    (holeInput_congr_eq ρ.ctx hnum_lr _ _ (fun a ↦ congrArg h (Fin.ext rfl)) i).symm
  have hhole_B : ∀ i, ρ.ctx.holeInput B₂_plug (Fin.cast hnum_lr i) =
      ρ.ctx.holeInput B₁_plug i := fun i ↦
    (holeInput_congr_eq ρ.ctx hnum_lr _ _ (fun a ↦ congrArg B (Fin.ext rfl)) i).symm
  have hhole_G' : ∀ {k : ℕ} (hkL : k = (ρ.dir.leftTree ρ.A ρ.B ρ.C).numLeaves)
      (hkR : k = (ρ.dir.rightTree ρ.A ρ.B ρ.C).numLeaves) (i : Fin k),
      ρ.ctx.holeInput G₂_plug (Fin.cast hkR i) = ρ.ctx.holeInput G₁_plug (Fin.cast hkL i) :=
    fun hkL _ i ↦ (congrArg (ρ.ctx.holeInput G₂_plug) (Fin.ext rfl)).trans
      (hhole_G (Fin.cast hkL i))
  have hhole_h' : ∀ {k : ℕ} (hkL : k = (ρ.dir.leftTree ρ.A ρ.B ρ.C).numLeaves)
      (hkR : k = (ρ.dir.rightTree ρ.A ρ.B ρ.C).numLeaves) (i : Fin k),
      ρ.ctx.holeInput h₂_plug (Fin.cast hkR i) = ρ.ctx.holeInput h₁_plug (Fin.cast hkL i) :=
    fun hkL _ i ↦ (congrArg (ρ.ctx.holeInput h₂_plug) (Fin.ext rfl)).trans
      (hhole_h (Fin.cast hkL i))
  have hhole_B' : ∀ {k : ℕ} (hkL : k = (ρ.dir.leftTree ρ.A ρ.B ρ.C).numLeaves)
      (hkR : k = (ρ.dir.rightTree ρ.A ρ.B ρ.C).numLeaves) (i : Fin k),
      ρ.ctx.holeInput B₂_plug (Fin.cast hkR i) = ρ.ctx.holeInput B₁_plug (Fin.cast hkL i) :=
    fun hkL _ i ↦ (congrArg (ρ.ctx.holeInput B₂_plug) (Fin.ext rfl)).trans
      (hhole_B (Fin.cast hkL i))
  have hm_eq : subtreeMass (ρ.dir.rightTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₂_plug) =
      subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug) := by
    rw [subtreeMass_eq_sum, subtreeMass_eq_sum, ← Fin.sum_congr' _ hnum_lr]
    exact Finset.sum_congr rfl fun i _ ↦ hhole_G i
  have hH_eq : subtreeFirstCoeff (ρ.dir.rightTree ρ.A ρ.B ρ.C)
      (ρ.ctx.holeInput G₂_plug) (ρ.ctx.holeInput h₂_plug) =
      subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
        (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug) := by
    ext ω
    rw [subtreeFirstCoeff_eq_weighted_avg _ (holeInput_pos ρ.ctx fun _ ↦ hG _) _ ω,
      subtreeFirstCoeff_eq_weighted_avg _ (holeInput_pos ρ.ctx fun _ ↦ hG _) _ ω,
      ← Fin.sum_congr' _ hnum_lr, ← Fin.sum_congr' _ hnum_lr]
    exact congrArg₂ (· / ·)
      (Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) (hhole_G i) (congrFun (hhole_h i) ω))
      (Finset.sum_congr rfl fun i _ ↦ hhole_G i)
  obtain ⟨hm_pos, hGout_pos⟩ := step_plug_pos ρ hG
  have hplug_diff : ∀ ω, rootSecondCoeff μ f p T₁ G h B ω - rootSecondCoeff μ f p T₂ G h B ω =
      contextAncestorFactor ρ.ctx (ρ.ctx.outerInput G₁_plug)
        (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug)) *
      (subtreeSecondCoeff μ f p (ρ.dir.leftTree ρ.A ρ.B ρ.C)
        (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug) (ρ.ctx.holeInput B₁_plug) ω -
       subtreeSecondCoeff μ f p (ρ.dir.rightTree ρ.A ρ.B ρ.C)
        (ρ.ctx.holeInput G₂_plug) (ρ.ctx.holeInput h₂_plug) (ρ.ctx.holeInput B₂_plug) ω) := by
    intro ω
    rw [rootSecondCoeff_apply, rootSecondCoeff_apply,
        ← subtreeSecondCoeff_cast_eq μ f p ρ.left_eq.symm
          (fun i ↦ G (Fin.cast T₁.2 i)) (fun i ↦ h (Fin.cast T₁.2 i)) (fun i ↦ B (Fin.cast T₁.2 i)),
        ← subtreeSecondCoeff_cast_eq μ f p ρ.right_eq.symm
          (fun i ↦ G (Fin.cast T₂.2 i)) (fun i ↦ h (Fin.cast T₂.2 i)) (fun i ↦ B (Fin.cast T₂.2 i)),
        hG₁_cast, hh₁_cast, hB₁_cast, hG₂_cast, hh₂_cast, hB₂_cast,
        subtreeSecondCoeff_plug μ f p ρ.ctx _ _ _ _ (fun _ ↦ hG _),
        subtreeSecondCoeff_plug μ f p ρ.ctx _ _ _ _ (fun _ ↦ hG _),
        outerInput_congr_eq ρ.ctx hnum_lr.symm G₂_plug G₁_plug
          (fun i ↦ congrArg G (Fin.ext rfl)),
        outerInput_congr_eq ρ.ctx hnum_lr.symm h₂_plug h₁_plug
          (fun i ↦ congrArg h (Fin.ext rfl)),
        outerInput_congr_eq ρ.ctx hnum_lr.symm B₂_plug B₁_plug
          (fun i ↦ congrArg B (Fin.ext rfl)),
        hm_eq, hH_eq]
    exact secondOrderContextOp_sub μ f p ρ.ctx _ _ _ hm_pos hGout_pos _ _ _ ω
  rcases rotationDir_cases ρ.dir with hdir | hdir
  · have hLtree : ρ.dir.leftTree ρ.A ρ.B ρ.C = (ρ.A △ ρ.B) △ ρ.C := by rw [hdir]; rfl
    have hRtree : ρ.dir.rightTree ρ.A ρ.B ρ.C = ρ.A △ (ρ.B △ ρ.C) := by rw [hdir]; rfl
    refine ⟨1, Or.inl rfl, ?_⟩; ext ω; rw [hplug_diff ω, one_mul]; congr 1
    rw [← subtreeSecondCoeff_cast_eq μ f p hLtree.symm
        (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug) (ρ.ctx.holeInput B₁_plug),
      ← subtreeSecondCoeff_cast_eq μ f p hRtree.symm
        (ρ.ctx.holeInput G₂_plug) (ρ.ctx.holeInput h₂_plug) (ρ.ctx.holeInput B₂_plug),
      stepRotationCurvature_apply]
    congr 1; congr 1
    · funext i; exact hhole_G' _ _ i
    · funext i; exact hhole_h' _ _ i
    · funext i; exact hhole_B' _ _ i
  · have hLtree : ρ.dir.leftTree ρ.A ρ.B ρ.C = ρ.A △ (ρ.B △ ρ.C) := by rw [hdir]; rfl
    have hRtree : ρ.dir.rightTree ρ.A ρ.B ρ.C = (ρ.A △ ρ.B) △ ρ.C := by rw [hdir]; rfl
    refine ⟨-1, Or.inr rfl, ?_⟩; ext ω; rw [hplug_diff ω]
    have hcurv : subtreeSecondCoeff μ f p (ρ.dir.leftTree ρ.A ρ.B ρ.C)
        (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug) (ρ.ctx.holeInput B₁_plug) ω -
        subtreeSecondCoeff μ f p (ρ.dir.rightTree ρ.A ρ.B ρ.C)
        (ρ.ctx.holeInput G₂_plug) (ρ.ctx.holeInput h₂_plug) (ρ.ctx.holeInput B₂_plug) ω =
        -stepRotationCurvature μ f p ρ G h B ω := by
      rw [← subtreeSecondCoeff_cast_eq μ f p hLtree.symm
          (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug) (ρ.ctx.holeInput B₁_plug),
        ← subtreeSecondCoeff_cast_eq μ f p hRtree.symm
          (ρ.ctx.holeInput G₂_plug) (ρ.ctx.holeInput h₂_plug) (ρ.ctx.holeInput B₂_plug),
        stepRotationCurvature_apply]
      let cR := congrArg BinaryTree.numLeaves hRtree.symm
      have ht2 : subtreeSecondCoeff μ f p ((ρ.A △ ρ.B) △ ρ.C)
          (fun i ↦ ρ.ctx.holeInput G₂_plug (Fin.cast cR i))
          (fun i ↦ ρ.ctx.holeInput h₂_plug (Fin.cast cR i))
          (fun i ↦ ρ.ctx.holeInput B₂_plug (Fin.cast cR i)) ω =
          subtreeSecondCoeff μ f p ((ρ.A △ ρ.B) △ ρ.C)
          (fun i ↦ ρ.ctx.holeInput G₁_plug (Fin.cast (by simp [Nat.add_assoc]) i))
          (fun i ↦ ρ.ctx.holeInput h₁_plug (Fin.cast (by simp [Nat.add_assoc]) i))
          (fun i ↦ ρ.ctx.holeInput B₁_plug (Fin.cast (by simp [Nat.add_assoc]) i)) ω := by
        congr 1
        · funext i; exact hhole_G' _ _ i
        · funext i; exact hhole_h' _ _ i
        · funext i; exact hhole_B' _ _ i
      rw [ht2]; ring
    rw [hcurv]; ring

/-- One-step rotation bound `‖B_{T_j} - B_{T_{j-1}}‖ ≤ L_{ρ_j} ‖𝒞_{ρ_j}‖`
(Appendix E.2, lines 1547–1550). -/
theorem normCoeff_rootSecondCoeff_step_le {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} {T₁ T₂ : TreeN n} (ρ : ElementaryRotation T₁.1 T₂.1)
    (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (hG : ∀ i, 0 < G i)
    (hnorm_nonneg : ∀ g, 0 ≤ normCoeff g)
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g) :
    normCoeff (fun ω ↦ rootSecondCoeff μ f p T₁ G h B ω - rootSecondCoeff μ f p T₂ G h B ω) ≤
      rotationContextModulus normCoeff μ f p ρ G h B *
        normCoeff (stepRotationCurvature μ f p ρ G h B) := by
  obtain ⟨sgn, hsgn, hdiff⟩ := rootSecondCoeff_step_sign μ f p ρ G h B hG
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  set K := stepRotationCurvature μ f p ρ G h B
  rcases eq_or_lt_of_le (hnorm_nonneg K) with hK0 | hKpos
  · rw [hdiff, hnorm_smul, hsgn_abs, one_mul, hnorm_smul, ← hK0, mul_zero, mul_zero]
  · obtain ⟨hm, hGout⟩ := step_plug_pos ρ hG
    have hfac_pos := contextAncestorFactor_pos ρ.ctx hm hGout
    have hK_sub : (fun ω ↦ K ω - (fun _ : Ω ↦ (0 : ℝ)) ω) = K := by ext ω; simp
    let hlen₁ := T₁.2.symm.trans (congrArg BinaryTree.numLeaves ρ.left_eq)
    let G₁_plug := fun i ↦ G (Fin.cast hlen₁.symm i)
    let h₁_plug := fun i ↦ h (Fin.cast hlen₁.symm i)
    let B₁_plug := fun i ↦ B (Fin.cast hlen₁.symm i)
    have hbdd : BddAbove { r : ℝ | ∃ U V : Ω → ℝ, 0 < normCoeff (fun ω ↦ U ω - V ω) ∧
        r = normCoeff (fun ω ↦ secondOrderContextOp μ f p ρ.ctx (ρ.ctx.outerInput G₁_plug)
              (ρ.ctx.outerInput h₁_plug) (ρ.ctx.outerInput B₁_plug)
              (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug))
              (subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
                (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug)) U ω -
            secondOrderContextOp μ f p ρ.ctx (ρ.ctx.outerInput G₁_plug)
              (ρ.ctx.outerInput h₁_plug) (ρ.ctx.outerInput B₁_plug)
              (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug))
              (subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
                (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug)) V ω) /
          normCoeff (fun ω ↦ U ω - V ω) } := by
      refine ⟨contextAncestorFactor ρ.ctx (ρ.ctx.outerInput G₁_plug)
        (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug)), ?_⟩
      rintro r ⟨U, V, hd, rfl⟩
      have hsub : (fun ω ↦ secondOrderContextOp μ f p ρ.ctx (ρ.ctx.outerInput G₁_plug)
              (ρ.ctx.outerInput h₁_plug) (ρ.ctx.outerInput B₁_plug)
              (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug))
              (subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
                (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug)) U ω -
            secondOrderContextOp μ f p ρ.ctx (ρ.ctx.outerInput G₁_plug)
              (ρ.ctx.outerInput h₁_plug) (ρ.ctx.outerInput B₁_plug)
              (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug))
              (subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
                (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug)) V ω) =
          fun ω ↦ contextAncestorFactor ρ.ctx (ρ.ctx.outerInput G₁_plug)
            (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug)) *
            (U ω - V ω) := by
        ext ω; exact secondOrderContextOp_sub μ f p ρ.ctx _ _ _ hm hGout _ U V ω
      rw [hsub, hnorm_smul, abs_of_pos hfac_pos, mul_div_cancel_right₀ _ (ne_of_gt hd)]
    have hmem : normCoeff (fun ω ↦ contextAncestorFactor ρ.ctx (ρ.ctx.outerInput G₁_plug)
          (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug)) * K ω) /
          normCoeff K ≤
        rotationContextModulus normCoeff μ f p ρ G h B := by
      unfold rotationContextModulus; dsimp only
      refine le_csSup hbdd ⟨K, fun _ ↦ 0, by rwa [hK_sub], ?_⟩
      have hsub0 : (fun ω ↦ secondOrderContextOp μ f p ρ.ctx (ρ.ctx.outerInput G₁_plug)
              (ρ.ctx.outerInput h₁_plug) (ρ.ctx.outerInput B₁_plug)
              (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug))
              (subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
                (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug)) K ω -
            secondOrderContextOp μ f p ρ.ctx (ρ.ctx.outerInput G₁_plug)
              (ρ.ctx.outerInput h₁_plug) (ρ.ctx.outerInput B₁_plug)
              (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug))
              (subtreeFirstCoeff (ρ.dir.leftTree ρ.A ρ.B ρ.C)
                (ρ.ctx.holeInput G₁_plug) (ρ.ctx.holeInput h₁_plug)) (fun _ ↦ 0) ω) =
          fun ω ↦ contextAncestorFactor ρ.ctx (ρ.ctx.outerInput G₁_plug)
            (subtreeMass (ρ.dir.leftTree ρ.A ρ.B ρ.C) (ρ.ctx.holeInput G₁_plug)) * K ω := by
        ext ω; simpa using secondOrderContextOp_sub μ f p ρ.ctx _ _ _ hm hGout _ K (fun _ ↦ 0) ω
      rw [hsub0, hK_sub]
    rw [hdiff, hnorm_smul, hsgn_abs, one_mul]
    exact (div_le_iff₀ hKpos).mp hmem

/-- Every tree visited along the rotation path `γ` belongs to `U`
(Section 8, lines 646 & 654). -/
def RotationPath.InAdmissibleSet {n : ℕ} (U : Set (TreeN n)) :
    {T₁ T₂ : BinaryTree Unit} → (h₁ : T₁.numLeaves = n) → RotationPath T₁ T₂ → Prop
  | _, _, h₁, .nil _ => ⟨_, h₁⟩ ∈ U
  | _, _, h₁, .cons step rest =>
      ⟨_, h₁⟩ ∈ U ∧ rest.InAdmissibleSet U (step.numLeaves_eq.symm.trans h₁)

/-- Path sum `∑_{ρ ∈ γ} L_ρ ‖Curv_ρ‖` of context-weighted rotation curvatures along `γ`. -/
noncomputable def RotationPath.secondOrderCost {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) :
    {T₁ T₂ : BinaryTree Unit} → (h₁ : T₁.numLeaves = n) → RotationPath T₁ T₂ → ℝ
  | _, _, _, .nil _ => 0
  | _, _, h₁, .cons step rest =>
      let T₁' : TreeN n := ⟨_, h₁⟩
      let T₂' : TreeN n := ⟨_, step.numLeaves_eq.symm.trans h₁⟩
      let step' : ElementaryRotation T₁'.1 T₂'.1 := step
      rotationContextModulus normCoeff μ f p step' G h B *
        normCoeff (stepRotationCurvature μ f p step' G h B) +
        rest.secondOrderCost normCoeff μ f p G h B (step.numLeaves_eq.symm.trans h₁)

@[simp] theorem RotationPath.secondOrderCost_nil {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (T : BinaryTree Unit) (h₁ : T.numLeaves = n) :
    (RotationPath.nil T).secondOrderCost normCoeff μ f p G h B h₁ = 0 := by
  rw [RotationPath.secondOrderCost.eq_1]

@[simp] theorem RotationPath.secondOrderCost_cons {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    {T₁ T₂ T₃ : BinaryTree Unit} (h₁ : T₁.numLeaves = n)
    (step : ElementaryRotation T₁ T₂) (rest : RotationPath T₂ T₃) :
    (RotationPath.cons step rest).secondOrderCost normCoeff μ f p G h B h₁ =
      rotationContextModulus normCoeff μ f p
          (T₁ := ⟨T₁, h₁⟩) (T₂ := ⟨T₂, step.numLeaves_eq.symm.trans h₁⟩) step G h B *
        normCoeff (stepRotationCurvature μ f p
          (T₁ := ⟨T₁, h₁⟩) (T₂ := ⟨T₂, step.numLeaves_eq.symm.trans h₁⟩) step G h B) +
        rest.secondOrderCost normCoeff μ f p G h B (step.numLeaves_eq.symm.trans h₁) := by
  rw [RotationPath.secondOrderCost.eq_2]

theorem RotationPath.secondOrderCost_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (hnorm_nonneg : ∀ g, 0 ≤ normCoeff g) :
    ∀ {T₁ T₂ : BinaryTree Unit} (h₁ : T₁.numLeaves = n) (γ : RotationPath T₁ T₂),
      0 ≤ γ.secondOrderCost normCoeff μ f p G h B h₁
  | _, _, _, .nil _ => le_rfl
  | _, _, _, .cons _ rest =>
      add_nonneg
        (mul_nonneg (rotationContextModulus_nonneg _ _ _ _ _ _ _ _ hnorm_nonneg) (hnorm_nonneg _))
        (rest.secondOrderCost_nonneg normCoeff μ f p G h B hnorm_nonneg _)

/-- Theorem (`\label{thm:rotation-bound}`, part 1, lines 646–649 and 1531–1560):
for any two trees `T, T' ∈ 𝒰` and any rotation path `γ : T ⇝ T'` whose intermediate trees all
belong to `𝒰`, `‖B_T - B_{T'}‖ ≤ ∑_{ρ ∈ γ} L_ρ ‖𝒞_ρ‖`. -/
theorem thm_rotation_bound_path {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (U : Set (TreeN n))
    (hp : ProbDensity μ p) (hh_bdd : ∀ i, PInfBounded μ p (h i))
    (hB_bdd : ∀ i, PInfBounded μ p (B i)) (hG : ∀ i, 0 < G i)
    (hnorm_nonneg : ∀ g, 0 ≤ normCoeff g)
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g)
    (hnorm_add : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      normCoeff (fun ω ↦ g₁ ω + g₂ ω) ≤ normCoeff g₁ + normCoeff g₂)
    (T T' : TreeN n) (γ : RotationPath T.1 T'.1) (hγ : γ.InAdmissibleSet U T.2) :
    normCoeff (fun ω ↦ rootSecondCoeff μ f p T G h B ω - rootSecondCoeff μ f p T' G h B ω) ≤
      γ.secondOrderCost normCoeff μ f p G h B T.2 := by
  have hroot_bdd : ∀ S : TreeN n, PInfBounded μ p (rootSecondCoeff μ f p S G h B) := fun S ↦ by
    rw [rootSecondCoeff_def]
    exact (subtreeCoeff_pInfBounded (f := f) hp S.1
      (G := fun i ↦ G (Fin.cast S.2 i))
      (fun i ↦ hh_bdd (Fin.cast S.2 i)) (fun i ↦ hB_bdd (Fin.cast S.2 i))).2
  rcases T with ⟨t₁, h₁⟩; rcases T' with ⟨t₂, h₂⟩
  dsimp only at γ hγ
  revert hγ
  induction γ with
  | nil t =>
    intro _
    have heq : (fun ω ↦ rootSecondCoeff μ f p ⟨t, h₁⟩ G h B ω -
        rootSecondCoeff μ f p ⟨t, h₂⟩ G h B ω) = fun ω ↦ (0 : ℝ) * (0 : ℝ) := by ext ω; simp
    rw [heq, hnorm_smul, abs_zero, zero_mul]; rfl
  | cons step rest ih =>
    intro hγ
    let Tmid : TreeN n := ⟨_, step.numLeaves_eq.symm.trans h₁⟩
    have htele : (fun ω ↦ rootSecondCoeff μ f p ⟨_, h₁⟩ G h B ω -
        rootSecondCoeff μ f p ⟨_, h₂⟩ G h B ω) =
        fun ω ↦ (rootSecondCoeff μ f p ⟨_, h₁⟩ G h B ω - rootSecondCoeff μ f p Tmid G h B ω) +
          (rootSecondCoeff μ f p Tmid G h B ω - rootSecondCoeff μ f p ⟨_, h₂⟩ G h B ω) := by
      ext ω; ring
    rw [htele, RotationPath.secondOrderCost_cons]
    exact (hnorm_add _ _ ((hroot_bdd ⟨_, h₁⟩).sub hp (hroot_bdd Tmid))
      ((hroot_bdd Tmid).sub hp (hroot_bdd ⟨_, h₂⟩))).trans (add_le_add
      (normCoeff_rootSecondCoeff_step_le normCoeff μ f p
        (T₁ := ⟨_, h₁⟩) (T₂ := Tmid) step G h B hG hnorm_nonneg hnorm_smul)
      (ih (step.numLeaves_eq.symm.trans h₁) h₂ hγ.2))

/-- Theorem (`\label{thm:rotation-bound}`, part 2, lines 651–654 and 1560):
`Δ_2^𝒰 ≤ sup_{T, T' ∈ 𝒰} inf_{γ in 𝒰} ∑_{ρ ∈ γ} L_ρ ‖𝒞_ρ‖` in `ℝ≥0∞`, where the infimum over an
empty path set equals `⊤` (`+∞`). -/
theorem thm_rotation_bound {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (U : Set (TreeN n))
    (hp : ProbDensity μ p) (hh_bdd : ∀ i, PInfBounded μ p (h i))
    (hB_bdd : ∀ i, PInfBounded μ p (B i)) (hG : ∀ i, 0 < G i)
    (hnorm_nonneg : ∀ g, 0 ≤ normCoeff g)
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g)
    (hnorm_add : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      normCoeff (fun ω ↦ g₁ ω + g₂ ω) ≤ normCoeff g₁ + normCoeff g₂) :
    ENNReal.ofReal (secondOrderCoeffDiam normCoeff μ f p G h B U) ≤
      ⨆ (T : TreeN n) (_ : T ∈ U) (T' : TreeN n) (_ : T' ∈ U),
        ⨅ (γ : RotationPath T.1 T'.1) (_ : γ.InAdmissibleSet U T.2),
          ENNReal.ofReal (γ.secondOrderCost normCoeff μ f p G h B T.2) := by
  by_cases htop : (⨆ (T : TreeN n) (_ : T ∈ U) (T' : TreeN n) (_ : T' ∈ U),
      ⨅ (γ : RotationPath T.1 T'.1) (_ : γ.InAdmissibleSet U T.2),
        ENNReal.ofReal (γ.secondOrderCost normCoeff μ f p G h B T.2)) = ⊤
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop, secondOrderCoeffDiam_def]
  refine Real.sSup_le ?_ ENNReal.toReal_nonneg
  rintro r ⟨T, hT, T', hT', rfl⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal htop]
  exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le T' (le_iSup_of_le hT'
    (le_iInf fun γ ↦ le_iInf fun hγ ↦ ENNReal.ofReal_le_ofReal
      (thm_rotation_bound_path normCoeff μ f p G h B U hp hh_bdd hB_bdd hG
        hnorm_nonneg hnorm_smul hnorm_add T T' γ hγ)))))

/-! ### Global Path-Length Bound -/

/-- Number of elementary rotation steps along a `RotationPath`. -/
def RotationPath.length : {T₁ T₂ : BinaryTree Unit} → RotationPath T₁ T₂ → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.length + 1

@[simp] theorem RotationPath.length_nil (T : BinaryTree Unit) :
    (RotationPath.nil T).length = 0 := by
  rw [RotationPath.length.eq_1]

@[simp] theorem RotationPath.length_cons {T₁ T₂ T₃ : BinaryTree Unit}
    (step : ElementaryRotation T₁ T₂) (rest : RotationPath T₂ T₃) :
    (RotationPath.cons step rest).length = rest.length + 1 := by
  rw [RotationPath.length.eq_2]

private lemma RotationPath.inAdmissibleSet_start {n : ℕ} {U : Set (TreeN n)} :
    ∀ {T₁ T₂ : BinaryTree Unit} (h₁ : T₁.numLeaves = n) (γ : RotationPath T₁ T₂),
      γ.InAdmissibleSet U h₁ → ⟨T₁, h₁⟩ ∈ U
  | _, _, _, .nil _, hγ => hγ
  | _, _, _, .cons _ _, hγ => hγ.1

/-- Corollary (`\label{cor:global-bound}`, coefficient diameter bound, line 671):
when `L_ρ ≤ L`, `‖𝒞_ρ‖ ≤ c`, and every pair in `𝒰` is joined inside `𝒰` by a rotation path of
length at most `m_n`, `Δ_2^𝒰 ≤ L m_n c`. -/
theorem cor_global_bound_coeffDiam {Ω : Type*} [MeasurableSpace Ω]
    (normCoeff : (Ω → ℝ) → ℝ) (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ) (U : Set (TreeN n))
    (hp : ProbDensity μ p) (hh_bdd : ∀ i, PInfBounded μ p (h i))
    (hB_bdd : ∀ i, PInfBounded μ p (B i))
    (_ : U.Nonempty) (hG : ∀ i, 0 < G i)
    (hnorm_nonneg : ∀ g, 0 ≤ normCoeff g)
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g)
    (hnorm_add : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      normCoeff (fun ω ↦ g₁ ω + g₂ ω) ≤ normCoeff g₁ + normCoeff g₂)
    {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (m_n : ℕ)
    (hL_le : ∀ (T₁ T₂ : TreeN n) (ρ : ElementaryRotation T₁.1 T₂.1),
      T₁ ∈ U → T₂ ∈ U → rotationContextModulus normCoeff μ f p ρ G h B ≤ L)
    (hc_le : ∀ (T₁ T₂ : TreeN n) (ρ : ElementaryRotation T₁.1 T₂.1),
      T₁ ∈ U → T₂ ∈ U → normCoeff (stepRotationCurvature μ f p ρ G h B) ≤ c)
    (hconn : ∀ T ∈ U, ∀ T' ∈ U, ∃ γ : RotationPath T.1 T'.1,
      γ.InAdmissibleSet U T.2 ∧ γ.length ≤ m_n) :
    secondOrderCoeffDiam normCoeff μ f p G h B U ≤ L * (m_n : ℝ) * c := by
  have hcost_le : ∀ {T₁ T₂ : BinaryTree Unit} (h₁ : T₁.numLeaves = n) (γ : RotationPath T₁ T₂),
      γ.InAdmissibleSet U h₁ →
      γ.secondOrderCost normCoeff μ f p G h B h₁ ≤ (γ.length : ℝ) * (L * c) := by
    intro T₁ T₂ h₁ γ; induction γ with
    | nil _ => intro _; simp
    | cons step rest ih =>
      intro hγ
      have hstep := mul_le_mul (hL_le ⟨_, h₁⟩ ⟨_, step.numLeaves_eq.symm.trans h₁⟩ step hγ.1
        (rest.inAdmissibleSet_start _ hγ.2))
        (hc_le ⟨_, h₁⟩ ⟨_, step.numLeaves_eq.symm.trans h₁⟩ step hγ.1
          (rest.inAdmissibleSet_start _ hγ.2)) (hnorm_nonneg _) hL
      rw [RotationPath.secondOrderCost_cons, RotationPath.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [ih (step.numLeaves_eq.symm.trans h₁) hγ.2]
  rw [secondOrderCoeffDiam_def]
  refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg hL (Nat.cast_nonneg m_n)) hc)
  rintro r ⟨T, hT, T', hT', rfl⟩
  obtain ⟨γ, hγ, hlen⟩ := hconn T hT T' hT'
  calc normCoeff _ ≤ γ.secondOrderCost normCoeff μ f p G h B T.2 :=
        thm_rotation_bound_path normCoeff μ f p G h B U hp hh_bdd hB_bdd hG
          hnorm_nonneg hnorm_smul hnorm_add T T' γ hγ
    _ ≤ (γ.length : ℝ) * (L * c) := hcost_le T.2 γ hγ
    _ ≤ (m_n : ℝ) * (L * c) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (mul_nonneg hL hc)
    _ = L * (m_n : ℝ) * c := by ring

/-- Corollary (`\label{cor:global-bound}`, Section 8, lines 663–672):
`AOD_{f,w}^𝒰(p_1^ε, ..., p_n^ε) ≤ ε^2 L m_n c + o(ε^2)`. -/
theorem cor_global_bound {Ω : Type*} [MeasurableSpace Ω]
    (d : (Ω → ℝ) → (Ω → ℝ) → ℝ) (normCoeff : (Ω → ℝ) → ℝ)
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (fam : Fin n → ℝ → Ω → ℝ) (U : Set (TreeN n))
    (hp : ProbDensity μ p) (hh_bdd : ∀ i, PInfBounded μ p (h i))
    (hB_bdd : ∀ i, PInfBounded μ p (B i))
    (hU : U.Nonempty) (hG : ∀ i, 0 < G i)
    (hd_eq : ∀ q₁ q₂, d q₁ q₂ = normCoeff (fun ω ↦ q₁ ω - q₂ ω))
    (hnorm_nonneg : ∀ g, 0 ≤ normCoeff g)
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g)
    (hnorm_add : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      normCoeff (fun ω ↦ g₁ ω + g₂ ω) ≤ normCoeff g₁ + normCoeff g₂)
    (hrem_bdd : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U,
      PInfBounded μ p (fun ω ↦ protocolOutput μ f T G fam ε ω -
        (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
          ε ^ 2 * rootSecondCoeff μ f p T G h B ω)))
    (hrem_unif : ∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U,
      normCoeff (fun ω ↦ protocolOutput μ f T G fam ε ω -
        (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
          ε ^ 2 * rootSecondCoeff μ f p T G h B ω)) ≤ δ * ε ^ 2)
    {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (m_n : ℕ)
    (hL_le : ∀ (T₁ T₂ : TreeN n) (ρ : ElementaryRotation T₁.1 T₂.1),
      T₁ ∈ U → T₂ ∈ U → rotationContextModulus normCoeff μ f p ρ G h B ≤ L)
    (hc_le : ∀ (T₁ T₂ : TreeN n) (ρ : ElementaryRotation T₁.1 T₂.1),
      T₁ ∈ U → T₂ ∈ U → normCoeff (stepRotationCurvature μ f p ρ G h B) ≤ c)
    (hconn : ∀ T ∈ U, ∀ T' ∈ U, ∃ γ : RotationPath T.1 T'.1,
      γ.InAdmissibleSet U T.2 ∧ γ.length ≤ m_n) :
    ∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ),
      protocolAod d μ f G fam U ε ≤ ε ^ 2 * (L * (m_n : ℝ) * c) + δ * ε ^ 2 := by
  have hasymp := prop_diameter_asymptotic_density d normCoeff μ f p G h B fam U
    hp hh_bdd hB_bdd hU hd_eq hnorm_smul hnorm_add hrem_bdd hrem_unif
  have hdiam := cor_global_bound_coeffDiam normCoeff μ f p G h B U
    hp hh_bdd hB_bdd hU hG hnorm_nonneg hnorm_smul hnorm_add hL hc m_n hL_le hc_le hconn
  rw [Asymptotics.isLittleO_iff] at hasymp
  intro δ hδ
  filter_upwards [hasymp hδ] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq] at hε
  linarith [(abs_le.mp hε).2, mul_le_mul_of_nonneg_left hdiam (sq_nonneg ε)]

/-! ### Lower Bound from a Nonzero Rotation Edge -/

/-- Theorem (`\label{thm:lower}`, lower bound, lines 680–685 and 1576–1595):
for an elementary rotation edge `ρ : T → T'` with `T, T' ∈ 𝒰` and context-propagated coefficient
`K_ρ = B_{T'} - B_T`, `liminf ε^{-2} AOD_{f,w}^𝒰(p_1^ε, ..., p_n^ε) ≥ ‖K_ρ‖` in `EReal` (`[-∞, +∞]`)
along `𝓝[≠] 0` and `𝓝[>] 0`. -/
theorem thm_lower {Ω : Type*} [MeasurableSpace Ω]
    (d : (Ω → ℝ) → (Ω → ℝ) → ℝ) (normCoeff : (Ω → ℝ) → ℝ)
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (fam : Fin n → ℝ → Ω → ℝ) (U : Set (TreeN n))
    {T T' : TreeN n} (hT : T ∈ U) (hT' : T' ∈ U)
    (_ : ElementaryRotation T.1 T'.1)
    (hmetric : (fun ε ↦ d (protocolOutput μ f T G fam ε) (protocolOutput μ f T' G fam ε) -
      ε ^ 2 * normCoeff (fun ω ↦ rootSecondCoeff μ f p T' G h B ω -
        rootSecondCoeff μ f p T G h B ω)) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2)) :
    let K_ρ : Ω → ℝ := fun ω ↦
      rootSecondCoeff μ f p T' G h B ω - rootSecondCoeff μ f p T G h B ω
    ((normCoeff K_ρ : ℝ) : EReal) ≤
      Filter.liminf (fun ε ↦ ((ε ^ (-2 : ℤ) * protocolAod d μ f G fam U ε : ℝ) : EReal))
        (𝓝[≠] (0 : ℝ)) ∧
    ((normCoeff K_ρ : ℝ) : EReal) ≤
      Filter.liminf (fun ε ↦ ((ε ^ (-2 : ℤ) * protocolAod d μ f G fam U ε : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) := by
  intro K_ρ
  have _ : Finite (TreeN n) := finite_treeN n
  have hpow_nn : ∀ ε : ℝ, 0 ≤ ε ^ (-2 : ℤ) := fun ε ↦ by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_nonneg]
    exact sq_nonneg ε
  have hpoint : ∀ ε : ℝ, d (protocolOutput μ f T G fam ε) (protocolOutput μ f T' G fam ε) ≤
      protocolAod d μ f G fam U ε := fun ε ↦ by
    rw [protocolAod_def]
    let ι := { q : TreeN n × TreeN n // q.1 ∈ U ∧ q.2 ∈ U }
    have hrange : { r : ℝ | ∃ S ∈ U, ∃ S' ∈ U,
        r = d (protocolOutput μ f S G fam ε) (protocolOutput μ f S' G fam ε) } =
        Set.range (fun q : ι ↦
          d (protocolOutput μ f q.1.1 G fam ε) (protocolOutput μ f q.1.2 G fam ε)) := by
      ext r; exact ⟨by rintro ⟨S, hS, S', hS', rfl⟩; exact ⟨⟨(S, S'), hS, hS'⟩, rfl⟩,
        by rintro ⟨⟨⟨S, S'⟩, hS, hS'⟩, rfl⟩; exact ⟨S, hS, S', hS', rfl⟩⟩
    rw [hrange]; exact le_csSup (Set.finite_range _).bddAbove ⟨⟨(T, T'), hT, hT'⟩, rfl⟩
  have hlim_ne : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (-2 : ℤ) *
      d (protocolOutput μ f T G fam ε) (protocolOutput μ f T' G fam ε))
      (𝓝[≠] (0 : ℝ)) (𝓝 (normCoeff K_ρ)) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    rw [Asymptotics.isLittleO_iff] at hmetric
    filter_upwards [eventually_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ),
      nhdsWithin_le_nhds (hmetric (half_pos hδ))] with ε hε0 hεm
    rw [Real.dist_eq]; simp only [Real.norm_eq_abs, abs_sq] at hεm
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε0
    have hdiv : ε ^ (-2 : ℤ) * d (protocolOutput μ f T G fam ε) (protocolOutput μ f T' G fam ε) -
        normCoeff K_ρ = (d (protocolOutput μ f T G fam ε) (protocolOutput μ f T' G fam ε) -
          ε ^ 2 * normCoeff K_ρ) / ε ^ 2 := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_mul_eq_div,
        sub_div, mul_div_cancel_left₀ _ (ne_of_gt hε2_pos)]
    rw [hdiv, abs_div, abs_of_pos hε2_pos, div_lt_iff₀ hε2_pos]; nlinarith
  have hle_liminf : ∀ (l : Filter ℝ) [l.NeBot],
      Filter.Tendsto (fun ε : ℝ ↦ ε ^ (-2 : ℤ) *
        d (protocolOutput μ f T G fam ε) (protocolOutput μ f T' G fam ε)) l (𝓝 (normCoeff K_ρ)) →
      ((normCoeff K_ρ : ℝ) : EReal) ≤
        Filter.liminf (fun ε ↦ ((ε ^ (-2 : ℤ) * protocolAod d μ f G fam U ε : ℝ) : EReal)) l := by
    intro l _ hlim
    rw [← (EReal.tendsto_coe.mpr hlim).liminf_eq]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun ε ↦
      EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hpoint ε) (hpow_nn ε)))
  exact ⟨hle_liminf (𝓝[≠] (0 : ℝ)) hlim_ne,
    hle_liminf (𝓝[>] (0 : ℝ)) (hlim_ne.mono_left (nhdsGT_le_nhdsNE (a := (0 : ℝ))))⟩

/-- Real-valued `liminf` lower bound for Theorem `\label{thm:lower}` when `d` is induced by
`normCoeff` and the uniform `o(ε^2)` tree expansion holds across `U`. -/
theorem thm_lower_real {Ω : Type*} [MeasurableSpace Ω]
    (d : (Ω → ℝ) → (Ω → ℝ) → ℝ) (normCoeff : (Ω → ℝ) → ℝ)
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h B : Fin n → Ω → ℝ)
    (fam : Fin n → ℝ → Ω → ℝ) (U : Set (TreeN n))
    (hp : ProbDensity μ p) (hh_bdd : ∀ i, PInfBounded μ p (h i))
    (hB_bdd : ∀ i, PInfBounded μ p (B i))
    {T T' : TreeN n} (hT : T ∈ U) (hT' : T' ∈ U)
    (_ : ElementaryRotation T.1 T'.1)
    (hd_eq : ∀ q₁ q₂, d q₁ q₂ = normCoeff (fun ω ↦ q₁ ω - q₂ ω))
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g)
    (hnorm_add : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      normCoeff (fun ω ↦ g₁ ω + g₂ ω) ≤ normCoeff g₁ + normCoeff g₂)
    (hrem_bdd : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ S ∈ U,
      PInfBounded μ p (fun ω ↦ protocolOutput μ f S G fam ε ω -
        (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
          ε ^ 2 * rootSecondCoeff μ f p S G h B ω)))
    (hrem_unif : ∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ S ∈ U,
      normCoeff (fun ω ↦ protocolOutput μ f S G fam ε ω -
        (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
          ε ^ 2 * rootSecondCoeff μ f p S G h B ω)) ≤ δ * ε ^ 2) :
    let K_ρ : Ω → ℝ := fun ω ↦
      rootSecondCoeff μ f p T' G h B ω - rootSecondCoeff μ f p T G h B ω
    normCoeff K_ρ ≤
      Filter.liminf (fun ε ↦ ε ^ (-2 : ℤ) * protocolAod d μ f G fam U ε) (𝓝[≠] (0 : ℝ)) ∧
    normCoeff K_ρ ≤
      Filter.liminf (fun ε ↦ ε ^ (-2 : ℤ) * protocolAod d μ f G fam U ε) (𝓝[>] (0 : ℝ)) := by
  intro K_ρ
  have _ : Finite (TreeN n) := finite_treeN n
  have hasymp := prop_diameter_asymptotic_density d normCoeff μ f p G h B fam U
    hp hh_bdd hB_bdd ⟨T, hT⟩ hd_eq hnorm_smul hnorm_add hrem_bdd hrem_unif
  have hK_le : normCoeff K_ρ ≤ secondOrderCoeffDiam normCoeff μ f p G h B U := by
    rw [secondOrderCoeffDiam_def]
    let ι := { q : TreeN n × TreeN n // q.1 ∈ U ∧ q.2 ∈ U }
    have hrange : { r : ℝ | ∃ S ∈ U, ∃ S' ∈ U,
        r = normCoeff (fun ω ↦ rootSecondCoeff μ f p S G h B ω -
          rootSecondCoeff μ f p S' G h B ω) } =
        Set.range (fun q : ι ↦ normCoeff (fun ω ↦ rootSecondCoeff μ f p q.1.1 G h B ω -
          rootSecondCoeff μ f p q.1.2 G h B ω)) := by
      ext r; exact ⟨by rintro ⟨S, hS, S', hS', rfl⟩; exact ⟨⟨(S, S'), hS, hS'⟩, rfl⟩,
        by rintro ⟨⟨⟨S, S'⟩, hS, hS'⟩, rfl⟩; exact ⟨S, hS, S', hS', rfl⟩⟩
    rw [hrange]
    exact le_csSup (Set.finite_range _).bddAbove ⟨⟨(T', T), hT', hT⟩, rfl⟩
  set Δ := secondOrderCoeffDiam normCoeff μ f p G h B U
  have hlim_ne : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (-2 : ℤ) * protocolAod d μ f G fam U ε)
      (𝓝[≠] (0 : ℝ)) (𝓝 Δ) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    rw [Asymptotics.isLittleO_iff] at hasymp
    filter_upwards [eventually_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ),
      nhdsWithin_le_nhds (hasymp (half_pos hδ))] with ε hε0 hεm
    rw [Real.dist_eq]; simp only [Real.norm_eq_abs, abs_sq] at hεm
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε0
    have hdiv : ε ^ (-2 : ℤ) * protocolAod d μ f G fam U ε - Δ =
        (protocolAod d μ f G fam U ε - ε ^ 2 * Δ) / ε ^ 2 := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_mul_eq_div,
        sub_div, mul_div_cancel_left₀ _ (ne_of_gt hε2_pos)]
    rw [hdiv, abs_div, abs_of_pos hε2_pos, div_lt_iff₀ hε2_pos]; nlinarith
  have hlim_gt : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (-2 : ℤ) * protocolAod d μ f G fam U ε)
      (𝓝[>] (0 : ℝ)) (𝓝 Δ) :=
    hlim_ne.mono_left (nhdsGT_le_nhdsNE (a := (0 : ℝ)))
  rw [hlim_ne.liminf_eq, hlim_gt.liminf_eq]
  exact ⟨hK_le, hK_le⟩

/-- Root identification in Theorem `\label{thm:lower}` (lines 686 & 1596):
for a root rotation (`ctx = .hole`), `K_ρ = -𝒞(A, B, C)` when rotating `(AB)C → A(BC)` and
`K_ρ = 𝒞(A, B, C)` for the reverse orientation `A(BC) → (AB)C`. -/
theorem thm_lower_root {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    (A B C : BinaryTree Unit) {n : ℕ}
    (hnL : ((A △ B) △ C).numLeaves = n) (hnR : (A △ (B △ C)).numLeaves = n)
    (G : Fin n → ℝ) (h B_leaf : Fin n → Ω → ℝ) :
    let TL : TreeN n := ⟨(A △ B) △ C, hnL⟩
    let TR : TreeN n := ⟨A △ (B △ C), hnR⟩
    (fun ω ↦ rootSecondCoeff μ f p TR G h B_leaf ω - rootSecondCoeff μ f p TL G h B_leaf ω) =
      (fun ω ↦ -rotationCurvature μ f p A B C hnL hnR G h B_leaf ω) ∧
    (fun ω ↦ rootSecondCoeff μ f p TL G h B_leaf ω - rootSecondCoeff μ f p TR G h B_leaf ω) =
      rotationCurvature μ f p A B C hnL hnR G h B_leaf := by
  refine ⟨?_, ?_⟩
  · ext ω; rw [rotationCurvature_apply]; simp only [rootSecondCoeff_apply]; ring
  · ext ω; rw [rotationCurvature_apply]; simp only [rootSecondCoeff_apply]

end

end Papers.arxiv_2608_01420
