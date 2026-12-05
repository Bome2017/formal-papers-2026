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

public import Papers.arxiv_2608_01420.BinaryRootTheorem
public import Papers.arxiv_2608_01420.TreeAggregation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree Expansions and Elementary Rotation Curvature

Formalizes Section 5 (`\label{sec:trees}`, lines 347–449) and Appendix B (lines 1036–1158) of
Ratan Bahadur Thapa, "Local Second-Order Bounds for Aggregation-Order Variation in Density Fusion"
(`arXiv:2608.01420`).

## Main declarations

- `subtreeMass`, `subtreeFirstCoeff`, `subtreeSecondCoeff`: bottom-up subtree mass and first-
  and second-order coefficient recursions for square-root-transformed leaf weights `G_i = √w_i`.
- `subtreeCoeff_pInfBounded`, `subtreeCoeff_integral_zero`: bounded `p`-ratios and zero-mass
  preservation across all internal merges (Appendix B.1).
- `subtreeFirstCoeff_eq_weighted_avg`, `rootFirstCoeff_tree_indep`: tree-independence of the
  first-order root coefficient `H = (∑ G_i h_i) / (∑ G_i)`.
- `IsAdmissibleTree`, `IsAdmissibleTreeSet`: admissibility of an ordered tree set `𝒰 ⊆ 𝒯_n`
  requiring nondegeneracy `J(A, B) > 0` at every generated merge.
- `localBalancingWeight`, `protocolSubtreeDensity`, `protocolOutput`,
  `protocolSubtreeDensity_integral_one`: mass-carrying divergence-balancing protocol `F_{T,w}^ε`
  selecting the distinguished local root of `lem_root` and preserving unit mass.
- `thm_tree`: uniform `o(ε^2)` tree expansion `F_{T,w}^ε = p + ε H + ε^2 B_T + o(ε^2)` in
  `‖·‖_{p,∞}` over `T ∈ 𝒰`, plus vanishing when `f'''(1) = 0`.
- `rotationCurvature`, `prop_rotation_diff`, `prop_rotation_dist`, `tvNorm_add_pInfBounded`,
  `tvNorm_le_pInfNorm`, `prop_rotation_dist_of_seminorm`: local rotation curvature
  `𝒞(A, B, C) = B^{(AB)C} - B^{A(BC)}` and `ε^2` asymptotic jump.

## Source correspondence

- Section 5 setup & mass preservation (lines 351–385, 1040–1065): `subtreeMass`,
  `subtreeFirstCoeff`, `subtreeSecondCoeff`, `subtreeCoeff_integral_zero`, `IsAdmissibleTreeSet`,
  `protocolOutput`, `protocolSubtreeDensity_integral_one`.
- `\label{thm:tree}` & `f'''(1) = 0` corollary (lines 389–415, 1066–1158): `thm_tree`,
  `cor_thm_tree_thirdDeriv_zero`.
- `\label{prop:rotation}` (lines 417–446): `rotationCurvature`, `prop_rotation_diff`,
  `prop_rotation_dist`, `prop_rotation_dist_of_seminorm`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics BinaryTree

public section

/-! ### Subtree Masses and First- and Second-Order Coefficient Recursions -/

/-- Additive transformed mass `G_A = ∑_{i ∈ A} G_i` of a subtree `T`. -/
@[expose] noncomputable def subtreeMass :
    (T : BinaryTree Unit) → (Fin T.numLeaves → ℝ) → ℝ
  | .nil, G => G ⟨0, Nat.zero_lt_one⟩
  | .node () l r, G =>
      subtreeMass l (fun i ↦ G (Fin.castAdd r.numLeaves i)) +
        subtreeMass r (fun j ↦ G (Fin.natAdd l.numLeaves j))

@[simp] theorem subtreeMass_nil (G : Fin 1 → ℝ) :
    subtreeMass .nil G = G 0 := rfl

@[simp] theorem subtreeMass_node (l r : BinaryTree Unit)
    (G : Fin (l.numLeaves + r.numLeaves) → ℝ) :
    subtreeMass (.node () l r) G =
      subtreeMass l (fun i ↦ G (Fin.castAdd r.numLeaves i)) +
        subtreeMass r (fun j ↦ G (Fin.natAdd l.numLeaves j)) := rfl

/-- `subtreeMass T G` equals the sum of leaf transformed masses `∑ i, G i`. -/
theorem subtreeMass_eq_sum :
    ∀ (T : BinaryTree Unit) (G : Fin T.numLeaves → ℝ), subtreeMass T G = ∑ i, G i
  | .nil, G => by
      change G ⟨0, Nat.zero_lt_one⟩ = ∑ i : Fin 1, G i
      exact (Fin.sum_univ_one (G : Fin 1 → ℝ)).symm
  | .node () l r, G => by
      dsimp only [subtreeMass]
      rw [subtreeMass_eq_sum l _, subtreeMass_eq_sum r _,
        ← Fin.sum_univ_add (G : Fin (l.numLeaves + r.numLeaves) → ℝ)]
      rfl

/-- Positivity of `subtreeMass T G` when all leaf transformed masses are positive. -/
theorem subtreeMass_pos {T : BinaryTree Unit} {G : Fin T.numLeaves → ℝ}
    (hG : ∀ i, 0 < G i) : 0 < subtreeMass T G := by
  rw [subtreeMass_eq_sum]
  exact Finset.sum_pos (fun i _ ↦ hG i)
    ⟨⟨0, BinaryTree.numLeaves_pos T⟩, Finset.mem_univ _⟩

/-- First-order subtree density coefficient `H_A` under square-root balancing weights `G_A^2`. -/
@[expose] noncomputable def subtreeFirstCoeff {Ω : Type*} :
    (T : BinaryTree Unit) → (Fin T.numLeaves → ℝ) → (Fin T.numLeaves → Ω → ℝ) → Ω → ℝ
  | .nil, _, h => h ⟨0, Nat.zero_lt_one⟩
  | .node () l r, G, h =>
      let gL := fun i ↦ G (Fin.castAdd r.numLeaves i)
      let gR := fun j ↦ G (Fin.natAdd l.numLeaves j)
      let hL := fun i ↦ h (Fin.castAdd r.numLeaves i)
      let hR := fun j ↦ h (Fin.natAdd l.numLeaves j)
      firstOrderMerge ((subtreeMass l gL) ^ 2) ((subtreeMass r gR) ^ 2)
        (subtreeFirstCoeff l gL hL) (subtreeFirstCoeff r gR hR)

@[simp] theorem subtreeFirstCoeff_nil {Ω : Type*} (G : Fin 1 → ℝ) (h : Fin 1 → Ω → ℝ) :
    subtreeFirstCoeff .nil G h = h 0 := rfl

@[simp] theorem subtreeFirstCoeff_node {Ω : Type*} (l r : BinaryTree Unit)
    (G : Fin (l.numLeaves + r.numLeaves) → ℝ)
    (h : Fin (l.numLeaves + r.numLeaves) → Ω → ℝ) :
    subtreeFirstCoeff (.node () l r) G h =
      firstOrderMerge
        ((subtreeMass l (fun i ↦ G (Fin.castAdd r.numLeaves i))) ^ 2)
        ((subtreeMass r (fun j ↦ G (Fin.natAdd l.numLeaves j))) ^ 2)
        (subtreeFirstCoeff l (fun i ↦ G (Fin.castAdd r.numLeaves i))
          (fun i ↦ h (Fin.castAdd r.numLeaves i)))
        (subtreeFirstCoeff r (fun j ↦ G (Fin.natAdd l.numLeaves j))
          (fun j ↦ h (Fin.natAdd l.numLeaves j))) := rfl

private lemma weighted_avg_combine {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / (a + b)) * (c / a) + (b / (a + b)) * (d / b) = (c + d) / (a + b) := by
  rw [mul_comm (a / (a + b)) (c / a), div_mul_div_cancel₀ ha,
    mul_comm (b / (a + b)) (d / b), div_mul_div_cancel₀ hb, ← add_div]

private abbrev leftBranch {X : Type*} {l r : BinaryTree Unit}
    (x : Fin (l.numLeaves + r.numLeaves) → X) : Fin l.numLeaves → X :=
  fun i ↦ x (Fin.castAdd r.numLeaves i)

private abbrev rightBranch {X : Type*} {l r : BinaryTree Unit}
    (x : Fin (l.numLeaves + r.numLeaves) → X) : Fin r.numLeaves → X :=
  fun j ↦ x (Fin.natAdd l.numLeaves j)

private lemma firstOrderMerge_pInfBounded_and_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} (hp : ProbDensity μ p) {a b : ℝ} {HL HR : Ω → ℝ}
    (hHL_b : PInfBounded μ p HL) (hHR_b : PInfBounded μ p HR)
    (hHL_0 : ∫ ω, HL ω ∂μ = 0) (hHR_0 : ∫ ω, HR ω ∂μ = 0) :
    PInfBounded μ p (firstOrderMerge a b HL HR) ∧
      ∫ ω, firstOrderMerge a b HL HR ω ∂μ = 0 := by
  have heq : firstOrderMerge a b HL HR =
      fun ω ↦ (1 - leadingRoot a b) * HL ω + leadingRoot a b * HR ω :=
    funext (firstOrderMerge_apply a b HL HR)
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (hHL_b.smul hp (1 - leadingRoot a b)).add hp (hHR_b.smul hp (leadingRoot a b))
  · rw [heq, integral_add ((hHL_b.integrable hp).const_mul _)
      ((hHR_b.integrable hp).const_mul _),
      integral_const_mul, integral_const_mul, hHL_0, hHR_0]
    ring

private lemma secondOrderMerge_pInfBounded_and_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} {p : Ω → ℝ} (hp : ProbDensity μ p) {a b : ℝ}
    {HL HR BL BR : Ω → ℝ}
    (hHL_b : PInfBounded μ p HL) (hHR_b : PInfBounded μ p HR)
    (hBL_b : PInfBounded μ p BL) (hBR_b : PInfBounded μ p BR)
    (hHL_0 : ∫ ω, HL ω ∂μ = 0) (hHR_0 : ∫ ω, HR ω ∂μ = 0)
    (hBL_0 : ∫ ω, BL ω ∂μ = 0) (hBR_0 : ∫ ω, BR ω ∂μ = 0) :
    PInfBounded μ p (secondOrderMerge μ f p a b HL HR BL BR) ∧
      ∫ ω, secondOrderMerge μ f p a b HL HR BL BR ω ∂μ = 0 := by
  set t0 := leadingRoot a b
  set tau := tauCoeff μ f p a b HL HR
  have heq : secondOrderMerge μ f p a b HL HR BL BR =
      fun ω ↦ ((1 - t0) * BL ω + t0 * BR ω) + tau * (HR ω - HL ω) :=
    funext (secondOrderMerge_apply μ f p a b HL HR BL BR)
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact ((hBL_b.smul hp (1 - t0)).add hp (hBR_b.smul hp t0)).add hp
      ((hHR_b.sub hp hHL_b).smul hp tau)
  · have h1 : ∫ ω, (((1 - t0) * BL ω + t0 * BR ω) + tau * (HR ω - HL ω)) ∂μ =
        (∫ ω, ((1 - t0) * BL ω + t0 * BR ω) ∂μ) + ∫ ω, tau * (HR ω - HL ω) ∂μ :=
      integral_add (((hBL_b.integrable hp).const_mul _).add
        ((hBR_b.integrable hp).const_mul _))
        (((hHR_b.integrable hp).sub (hHL_b.integrable hp)).const_mul _)
    have h2 : ∫ ω, ((1 - t0) * BL ω + t0 * BR ω) ∂μ =
        (∫ ω, (1 - t0) * BL ω ∂μ) + ∫ ω, t0 * BR ω ∂μ :=
      integral_add ((hBL_b.integrable hp).const_mul _) ((hBR_b.integrable hp).const_mul _)
    rw [heq, h1, h2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (hHR_b.integrable hp) (hHL_b.integrable hp), hBL_0, hBR_0, hHR_0, hHL_0]
    ring

/-- Closed form `H_T = (∑_i G_i h_i) / (∑_i G_i)` for the root first-order coefficient. -/
theorem subtreeFirstCoeff_eq_weighted_avg {Ω : Type*} :
    ∀ (T : BinaryTree Unit) {G : Fin T.numLeaves → ℝ} (_ : ∀ i, 0 < G i)
      (h : Fin T.numLeaves → Ω → ℝ) (ω : Ω),
      subtreeFirstCoeff T G h ω = (∑ i, G i * h i ω) / (∑ i, G i)
  | .nil, G, hG, h, ω => by
      let z0 : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves := ⟨0, Nat.zero_lt_one⟩
      have hG0 : G z0 ≠ 0 := ne_of_gt (hG z0)
      change h z0 ω = (∑ i : Fin 1, G i * h i ω) / (∑ i : Fin 1, G i)
      rw [Fin.sum_univ_one (fun i : Fin 1 ↦ G i * h i ω), Fin.sum_univ_one (G : Fin 1 → ℝ)]
      change h z0 ω = (G z0 * h z0 ω) / G z0
      exact (mul_div_cancel_left₀ (h z0 ω) hG0).symm
  | .node () l r, G, hG, h, ω => by
      have hgL : ∀ i, 0 < leftBranch G i := fun i ↦ hG _
      have hgR : ∀ j, 0 < rightBranch G j := fun j ↦ hG _
      have hmL_pos : 0 < subtreeMass l (leftBranch G) := subtreeMass_pos hgL
      have hmR_pos : 0 < subtreeMass r (rightBranch G) := subtreeMass_pos hgR
      have hmL_eq : subtreeMass l (leftBranch G) = ∑ i, leftBranch G i :=
        subtreeMass_eq_sum l _
      have hmR_eq : subtreeMass r (rightBranch G) = ∑ j, rightBranch G j :=
        subtreeMass_eq_sum r _
      have hmL_ne : ∑ i, leftBranch G i ≠ 0 := by rw [← hmL_eq]; exact ne_of_gt hmL_pos
      have hmR_ne : ∑ j, rightBranch G j ≠ 0 := by rw [← hmR_eq]; exact ne_of_gt hmR_pos
      dsimp only [subtreeFirstCoeff]
      simp only [firstOrderMerge_apply]
      rw [one_sub_leadingRoot (sq_pos_of_pos hmL_pos) (sq_pos_of_pos hmR_pos),
        leadingRoot_sq_weights hmL_pos hmR_pos,
        Real.sqrt_sq (le_of_lt hmL_pos), Real.sqrt_sq (le_of_lt hmR_pos),
        subtreeFirstCoeff_eq_weighted_avg l hgL (leftBranch h) ω,
        subtreeFirstCoeff_eq_weighted_avg r hgR (rightBranch h) ω, hmL_eq, hmR_eq]
      have hsumG : ∑ i, G i = (∑ i, leftBranch G i) + ∑ j, rightBranch G j :=
        Fin.sum_univ_add (G : Fin (l.numLeaves + r.numLeaves) → ℝ)
      have hsumH : ∑ i, G i * h i ω =
          (∑ i, leftBranch G i * leftBranch h i ω) + ∑ j, rightBranch G j * rightBranch h j ω :=
        Fin.sum_univ_add (fun i : Fin (l.numLeaves + r.numLeaves) ↦ G i * h i ω)
      rw [hsumG, hsumH]
      exact weighted_avg_combine hmL_ne hmR_ne

/-- Tree-independence of the root first-order coefficient across trees with equal leaf count. -/
theorem rootFirstCoeff_tree_indep {Ω : Type*} {T₁ T₂ : BinaryTree Unit}
    (hT : T₁.numLeaves = T₂.numLeaves)
    {G₁ : Fin T₁.numLeaves → ℝ} {G₂ : Fin T₂.numLeaves → ℝ}
    (hG₂ : ∀ i, 0 < G₂ i) (hG_eq : ∀ i, G₁ i = G₂ (i.cast hT))
    {h₁ : Fin T₁.numLeaves → Ω → ℝ} {h₂ : Fin T₂.numLeaves → Ω → ℝ}
    (hh_eq : ∀ i, h₁ i = h₂ (i.cast hT)) :
    subtreeFirstCoeff T₁ G₁ h₁ = subtreeFirstCoeff T₂ G₂ h₂ := by
  have hG₁ : ∀ i, 0 < G₁ i := fun i ↦ hG_eq i ▸ hG₂ (i.cast hT)
  ext ω
  rw [subtreeFirstCoeff_eq_weighted_avg T₁ hG₁ h₁ ω,
    subtreeFirstCoeff_eq_weighted_avg T₂ hG₂ h₂ ω]
  have hsumG : ∑ i, G₁ i = ∑ i, G₂ i := by
    rw [← Fin.sum_congr' G₂ hT]
    exact Finset.sum_congr rfl fun i _ ↦ hG_eq i
  have hsumH : ∑ i, G₁ i * h₁ i ω = ∑ i, G₂ i * h₂ i ω := by
    rw [← Fin.sum_congr' (fun i ↦ G₂ i * h₂ i ω) hT]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hG_eq i, hh_eq i]
  rw [hsumG, hsumH]

/-- Second-order subtree density coefficient `B_A` under square-root balancing weights. -/
@[expose] noncomputable def subtreeSecondCoeff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) :
    (T : BinaryTree Unit) → (Fin T.numLeaves → ℝ) →
    (Fin T.numLeaves → Ω → ℝ) → (Fin T.numLeaves → Ω → ℝ) → Ω → ℝ
  | .nil, _, _, B => B ⟨0, Nat.zero_lt_one⟩
  | .node () l r, G, h, B =>
      let gL := fun i ↦ G (Fin.castAdd r.numLeaves i)
      let gR := fun j ↦ G (Fin.natAdd l.numLeaves j)
      let hL := fun i ↦ h (Fin.castAdd r.numLeaves i)
      let hR := fun j ↦ h (Fin.natAdd l.numLeaves j)
      let BL := fun i ↦ B (Fin.castAdd r.numLeaves i)
      let BR := fun j ↦ B (Fin.natAdd l.numLeaves j)
      secondOrderMerge μ f p ((subtreeMass l gL) ^ 2) ((subtreeMass r gR) ^ 2)
        (subtreeFirstCoeff l gL hL) (subtreeFirstCoeff r gR hR)
        (subtreeSecondCoeff μ f p l gL hL BL) (subtreeSecondCoeff μ f p r gR hR BR)

@[simp] theorem subtreeSecondCoeff_nil {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ)
    (G : Fin 1 → ℝ) (h B : Fin 1 → Ω → ℝ) :
    subtreeSecondCoeff μ f p .nil G h B = B 0 := rfl

@[simp] theorem subtreeSecondCoeff_node {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) (l r : BinaryTree Unit)
    (G : Fin (l.numLeaves + r.numLeaves) → ℝ)
    (h B : Fin (l.numLeaves + r.numLeaves) → Ω → ℝ) :
    subtreeSecondCoeff μ f p (.node () l r) G h B =
      secondOrderMerge μ f p
        ((subtreeMass l (fun i ↦ G (Fin.castAdd r.numLeaves i))) ^ 2)
        ((subtreeMass r (fun j ↦ G (Fin.natAdd l.numLeaves j))) ^ 2)
        (subtreeFirstCoeff l (fun i ↦ G (Fin.castAdd r.numLeaves i))
          (fun i ↦ h (Fin.castAdd r.numLeaves i)))
        (subtreeFirstCoeff r (fun j ↦ G (Fin.natAdd l.numLeaves j))
          (fun j ↦ h (Fin.natAdd l.numLeaves j)))
        (subtreeSecondCoeff μ f p l (fun i ↦ G (Fin.castAdd r.numLeaves i))
          (fun i ↦ h (Fin.castAdd r.numLeaves i)) (fun i ↦ B (Fin.castAdd r.numLeaves i)))
        (subtreeSecondCoeff μ f p r (fun j ↦ G (Fin.natAdd l.numLeaves j))
          (fun j ↦ h (Fin.natAdd l.numLeaves j)) (fun j ↦ B (Fin.natAdd l.numLeaves j))) := rfl

/-! ### Bounded `p`-Ratios and Mass Preservation (Appendix B.1) -/

/-- Bounded `p`-ratios propagate to all generated subtree first- and second-order coefficients. -/
theorem subtreeCoeff_pInfBounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} {p : Ω → ℝ} (hp : ProbDensity μ p) :
    ∀ (T : BinaryTree Unit) {G : Fin T.numLeaves → ℝ}
      {h B : Fin T.numLeaves → Ω → ℝ},
      (∀ i, PInfBounded μ p (h i)) → (∀ i, PInfBounded μ p (B i)) →
      PInfBounded μ p (subtreeFirstCoeff T G h) ∧
        PInfBounded μ p (subtreeSecondCoeff μ f p T G h B)
  | .nil, _, _, _, hh, hB =>
      ⟨hh ⟨0, Nat.zero_lt_one⟩, hB ⟨0, Nat.zero_lt_one⟩⟩
  | .node () l r, G, h, B, hh, hB => by
      obtain ⟨hhL, hBL⟩ := subtreeCoeff_pInfBounded hp l
        (fun i ↦ hh (Fin.castAdd r.numLeaves i)) (fun i ↦ hB (Fin.castAdd r.numLeaves i))
      obtain ⟨hhR, hBR⟩ := subtreeCoeff_pInfBounded hp r
        (fun j ↦ hh (Fin.natAdd l.numLeaves j)) (fun j ↦ hB (Fin.natAdd l.numLeaves j))
      set a := (subtreeMass l (leftBranch G)) ^ 2
      set b := (subtreeMass r (rightBranch G)) ^ 2
      set t0 := leadingRoot a b
      set HL := subtreeFirstCoeff l (leftBranch G) (leftBranch h)
      set HR := subtreeFirstCoeff r (rightBranch G) (rightBranch h)
      set BL := subtreeSecondCoeff μ f p l (leftBranch G) (leftBranch h) (leftBranch B)
      set BR := subtreeSecondCoeff μ f p r (rightBranch G) (rightBranch h) (rightBranch B)
      refine ⟨?_, ?_⟩
      · have heq : subtreeFirstCoeff (.node () l r) G h =
            fun ω ↦ (1 - t0) * HL ω + t0 * HR ω := by
          dsimp only [subtreeFirstCoeff]; ext ω; rw [firstOrderMerge_apply]
        rw [heq]
        exact (hhL.smul hp (1 - t0)).add hp (hhR.smul hp t0)
      · have heq : subtreeSecondCoeff μ f p (.node () l r) G h B =
            fun ω ↦ ((1 - t0) * BL ω + t0 * BR ω) +
              tauCoeff μ f p a b HL HR * (HR ω - HL ω) := by
          dsimp only [subtreeSecondCoeff]; ext ω; rw [secondOrderMerge_apply]
        rw [heq]
        exact ((hBL.smul hp (1 - t0)).add hp (hBR.smul hp t0)).add hp
          ((hhR.sub hp hhL).smul hp (tauCoeff μ f p a b HL HR))

/-- Zero-mass preservation across all generated merges (Appendix B.1, lines 1040–1065). -/
theorem subtreeCoeff_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} {p : Ω → ℝ} (hp : ProbDensity μ p) :
    ∀ (T : BinaryTree Unit) {G : Fin T.numLeaves → ℝ}
      {h B : Fin T.numLeaves → Ω → ℝ},
      (∀ i, PInfBounded μ p (h i)) → (∀ i, PInfBounded μ p (B i)) →
      (∀ i, ∫ ω, h i ω ∂μ = 0) → (∀ i, ∫ ω, B i ω ∂μ = 0) →
      (∫ ω, subtreeFirstCoeff T G h ω ∂μ = 0) ∧
        (∫ ω, subtreeSecondCoeff μ f p T G h B ω ∂μ = 0)
  | .nil, _, _, _, _, _, hh0, hB0 =>
      ⟨hh0 ⟨0, Nat.zero_lt_one⟩, hB0 ⟨0, Nat.zero_lt_one⟩⟩
  | .node () l r, G, h, B, hh, hB, hh0, hB0 => by
      obtain ⟨hhL_b, hBL_b⟩ := subtreeCoeff_pInfBounded (f := f) hp l
        (G := leftBranch G) (h := leftBranch h) (B := leftBranch B)
        (fun i ↦ hh _) (fun i ↦ hB _)
      obtain ⟨hhR_b, hBR_b⟩ := subtreeCoeff_pInfBounded (f := f) hp r
        (G := rightBranch G) (h := rightBranch h) (B := rightBranch B)
        (fun j ↦ hh _) (fun j ↦ hB _)
      obtain ⟨hhL_0, hBL_0⟩ := subtreeCoeff_integral_zero (f := f) hp l
        (G := leftBranch G) (h := leftBranch h) (B := leftBranch B)
        (fun i ↦ hh _) (fun i ↦ hB _) (fun i ↦ hh0 _) (fun i ↦ hB0 _)
      obtain ⟨hhR_0, hBR_0⟩ := subtreeCoeff_integral_zero (f := f) hp r
        (G := rightBranch G) (h := rightBranch h) (B := rightBranch B)
        (fun j ↦ hh _) (fun j ↦ hB _) (fun j ↦ hh0 _) (fun j ↦ hB0 _)
      exact ⟨(firstOrderMerge_pInfBounded_and_integral_zero hp hhL_b hhR_b hhL_0 hhR_0).2,
        (secondOrderMerge_pInfBounded_and_integral_zero hp
          hhL_b hhR_b hBL_b hBR_b hhL_0 hhR_0 hBL_0 hBR_0).2⟩

/-- When `f'''(1) = 0`, `tauCoeff = 0` and `subtreeSecondCoeff` reduces to the tree-independent
`G`-weighted average `(∑_i G_i B_i) / (∑_i G_i)` (Section 5, lines 411–415). -/
theorem subtreeSecondCoeff_eq_weighted_avg_of_thirdDeriv_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : ℝ → ℝ} (hf3 : thirdDerivAtOne f = 0) (p : Ω → ℝ) :
    ∀ (T : BinaryTree Unit) {G : Fin T.numLeaves → ℝ} (_ : ∀ i, 0 < G i)
      (h B : Fin T.numLeaves → Ω → ℝ) (ω : Ω),
      subtreeSecondCoeff μ f p T G h B ω = (∑ i, G i * B i ω) / (∑ i, G i)
  | .nil, G, hG, _, B, ω => by
      let z0 : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves := ⟨0, Nat.zero_lt_one⟩
      have hG0 : G z0 ≠ 0 := ne_of_gt (hG z0)
      change B z0 ω = (∑ i : Fin 1, G i * B i ω) / (∑ i : Fin 1, G i)
      rw [Fin.sum_univ_one (fun i : Fin 1 ↦ G i * B i ω), Fin.sum_univ_one (G : Fin 1 → ℝ)]
      change B z0 ω = (G z0 * B z0 ω) / G z0
      exact (mul_div_cancel_left₀ (B z0 ω) hG0).symm
  | .node () l r, G, hG, h, B, ω => by
      have hgL : ∀ i, 0 < leftBranch G i := fun i ↦ hG _
      have hgR : ∀ j, 0 < rightBranch G j := fun j ↦ hG _
      have hmL_pos : 0 < subtreeMass l (leftBranch G) := subtreeMass_pos hgL
      have hmR_pos : 0 < subtreeMass r (rightBranch G) := subtreeMass_pos hgR
      have hmL_eq : subtreeMass l (leftBranch G) = ∑ i, leftBranch G i :=
        subtreeMass_eq_sum l _
      have hmR_eq : subtreeMass r (rightBranch G) = ∑ j, rightBranch G j :=
        subtreeMass_eq_sum r _
      have hmL_ne : ∑ i, leftBranch G i ≠ 0 := by rw [← hmL_eq]; exact ne_of_gt hmL_pos
      have hmR_ne : ∑ j, rightBranch G j ≠ 0 := by rw [← hmR_eq]; exact ne_of_gt hmR_pos
      have htau0 : tauCoeff μ f p ((subtreeMass l (leftBranch G)) ^ 2)
          ((subtreeMass r (rightBranch G)) ^ 2)
          (subtreeFirstCoeff l (leftBranch G) (leftBranch h))
          (subtreeFirstCoeff r (rightBranch G) (rightBranch h)) = 0 := by
        rw [tauCoeff_def]
        dsimp only
        rw [coeffA3_def, hf3, zero_div, zero_mul, zero_mul, zero_div]
      dsimp only [subtreeSecondCoeff]
      simp only [secondOrderMerge_apply]
      rw [show (fun i ↦ G (Fin.castAdd r.numLeaves i)) = leftBranch G from rfl,
        show (fun j ↦ G (Fin.natAdd l.numLeaves j)) = rightBranch G from rfl,
        show (fun i ↦ h (Fin.castAdd r.numLeaves i)) = leftBranch h from rfl,
        show (fun j ↦ h (Fin.natAdd l.numLeaves j)) = rightBranch h from rfl,
        show (fun i ↦ B (Fin.castAdd r.numLeaves i)) = leftBranch B from rfl,
        show (fun j ↦ B (Fin.natAdd l.numLeaves j)) = rightBranch B from rfl,
        htau0, zero_mul, add_zero,
        one_sub_leadingRoot (sq_pos_of_pos hmL_pos) (sq_pos_of_pos hmR_pos),
        leadingRoot_sq_weights hmL_pos hmR_pos,
        Real.sqrt_sq (le_of_lt hmL_pos), Real.sqrt_sq (le_of_lt hmR_pos),
        subtreeSecondCoeff_eq_weighted_avg_of_thirdDeriv_zero μ hf3 p l hgL
          (leftBranch h) (leftBranch B) ω,
        subtreeSecondCoeff_eq_weighted_avg_of_thirdDeriv_zero μ hf3 p r hgR
          (rightBranch h) (rightBranch B) ω,
        hmL_eq, hmR_eq]
      have hsumG : ∑ i, G i = (∑ i, leftBranch G i) + ∑ j, rightBranch G j :=
        Fin.sum_univ_add (G : Fin (l.numLeaves + r.numLeaves) → ℝ)
      have hsumB : ∑ i, G i * B i ω =
          (∑ i, leftBranch G i * leftBranch B i ω) + ∑ j, rightBranch G j * rightBranch B j ω :=
        Fin.sum_univ_add (fun i : Fin (l.numLeaves + r.numLeaves) ↦ G i * B i ω)
      rw [hsumG, hsumB]
      exact weighted_avg_combine hmL_ne hmR_ne

/-! ### Admissible Tree Sets and Mass-Carrying Balancing Protocol -/

/-- Recursive nondegeneracy `J(A, B) > 0` at every internal merge of `T`. -/
@[expose] noncomputable def IsAdmissibleTree {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : Ω → ℝ) :
    (T : BinaryTree Unit) → (Fin T.numLeaves → ℝ) → (Fin T.numLeaves → Ω → ℝ) → Prop
  | .nil, _, _ => True
  | .node () l r, G, h =>
      let gL := fun i ↦ G (Fin.castAdd r.numLeaves i)
      let gR := fun j ↦ G (Fin.natAdd l.numLeaves j)
      let hL := fun i ↦ h (Fin.castAdd r.numLeaves i)
      let hR := fun j ↦ h (Fin.natAdd l.numLeaves j)
      IsAdmissibleTree μ p l gL hL ∧ IsAdmissibleTree μ p r gR hR ∧
        0 < quadraticMoment μ p (subtreeFirstCoeff l gL hL) (subtreeFirstCoeff r gR hR)

@[simp] theorem isAdmissibleTree_nil {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : Ω → ℝ) (G : Fin 1 → ℝ) (h : Fin 1 → Ω → ℝ) :
    IsAdmissibleTree μ p .nil G h := trivial

@[simp] theorem isAdmissibleTree_node {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : Ω → ℝ) (l r : BinaryTree Unit)
    (G : Fin (l.numLeaves + r.numLeaves) → ℝ)
    (h : Fin (l.numLeaves + r.numLeaves) → Ω → ℝ) :
    IsAdmissibleTree μ p (.node () l r) G h ↔
      IsAdmissibleTree μ p l (fun i ↦ G (Fin.castAdd r.numLeaves i))
          (fun i ↦ h (Fin.castAdd r.numLeaves i)) ∧
        IsAdmissibleTree μ p r (fun j ↦ G (Fin.natAdd l.numLeaves j))
          (fun j ↦ h (Fin.natAdd l.numLeaves j)) ∧
        0 < quadraticMoment μ p
          (subtreeFirstCoeff l (fun i ↦ G (Fin.castAdd r.numLeaves i))
            (fun i ↦ h (Fin.castAdd r.numLeaves i)))
          (subtreeFirstCoeff r (fun j ↦ G (Fin.natAdd l.numLeaves j))
            (fun j ↦ h (Fin.natAdd l.numLeaves j))) := Iff.rfl

/-- An admissible tree set `𝒰 ⊆ 𝒯_n` is nonempty and nondegenerate at every internal merge of
every tree `T ∈ 𝒰` (Section 5, lines 368–371). -/
def IsAdmissibleTreeSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ)
    {n : ℕ} (G : Fin n → ℝ) (h : Fin n → Ω → ℝ) (U : Set (TreeN n)) : Prop :=
  U.Nonempty ∧ ∀ T ∈ U, IsAdmissibleTree μ p T.1
    (fun i ↦ G (Fin.cast T.2 i)) (fun i ↦ h (Fin.cast T.2 i))

@[simp] theorem isAdmissibleTreeSet_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → ℝ) {n : ℕ} (G : Fin n → ℝ) (h : Fin n → Ω → ℝ) (U : Set (TreeN n)) :
    IsAdmissibleTreeSet μ p G h U ↔
      U.Nonempty ∧ ∀ T ∈ U, IsAdmissibleTree μ p T.1
        (fun i ↦ G (Fin.cast T.2 i)) (fun i ↦ h (Fin.cast T.2 i)) :=
  Iff.rfl

/-- A function `t_eps : ℝ → ℝ` is a distinguished local root of the balancing equation
`a D_f(q_A^ε ‖ p_t^ε) = b D_f(q_B^ε ‖ p_t^ε)` near `t_0 = leadingRoot a b` converging to `t_0`. -/
def IsDistinguishedLocalRoot {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (qA qB : ℝ → Ω → ℝ) (a b : ℝ) (t_eps : ℝ → ℝ) : Prop :=
  ∃ η > 0, η < min (leadingRoot a b) (1 - leadingRoot a b) ∧
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      t_eps ε ∈ Ioo (leadingRoot a b - η) (leadingRoot a b + η) ∧
        balancingResidual μ f qA qB a b ε (t_eps ε) = 0) ∧
    Tendsto t_eps (𝓝[≠] (0 : ℝ)) (𝓝 (leadingRoot a b))

/-- Distinguished local balancing weight `t_{AB}^ε` selected by `lem_root` near `t_0`
(defaulting to `t_0` when no distinguished local branch exists). -/
noncomputable def localBalancingWeight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (qA qB : ℝ → Ω → ℝ) (a b ε : ℝ) : ℝ :=
  by classical
     exact if h : ∃ t_eps : ℝ → ℝ, IsDistinguishedLocalRoot μ f qA qB a b t_eps then
       Classical.choose h ε
     else
       leadingRoot a b

private lemma localBalancingWeight_spec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} {p hA BA hB BB : Ω → ℝ} {qA qB : ℝ → Ω → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hqA : LocalChartPerturbation μ p hA BA qA)
    (hqB : LocalChartPerturbation μ p hB BB qB)
    (hJ : 0 < quadraticMoment μ p hA hB) :
    IsDistinguishedLocalRoot μ f qA qB a b (localBalancingWeight μ f qA qB a b) := by
  classical
  obtain ⟨η, hη, hη_lt, huniq, htend⟩ := lem_root ha hb hp hf hqA hqB hJ
  have hex : ∃ t_eps : ℝ → ℝ, IsDistinguishedLocalRoot μ f qA qB a b t_eps := by
    let t_cand : ℝ → ℝ := fun ε ↦
      if h : ∃ t ∈ Ioo (leadingRoot a b - η) (leadingRoot a b + η),
          balancingResidual μ f qA qB a b ε t = 0 then
        Classical.choose h
      else
        leadingRoot a b
    have hroot_cand : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        t_cand ε ∈ Ioo (leadingRoot a b - η) (leadingRoot a b + η) ∧
          balancingResidual μ f qA qB a b ε (t_cand ε) = 0 := by
      filter_upwards [huniq] with ε ⟨t, ⟨ht_in, ht_eq⟩, _⟩
      have hex_ε : ∃ t' ∈ Ioo (leadingRoot a b - η) (leadingRoot a b + η),
          balancingResidual μ f qA qB a b ε t' = 0 := ⟨t, ht_in, ht_eq⟩
      have hc : t_cand ε = Classical.choose hex_ε := by
        simp only [t_cand, hex_ε, ↓reduceDIte]
      rw [hc]
      exact Classical.choose_spec hex_ε
    exact ⟨t_cand, η, hη, hη_lt, hroot_cand, htend t_cand hroot_cand⟩
  have hfn : localBalancingWeight μ f qA qB a b = Classical.choose hex := by
    ext ε
    simp only [localBalancingWeight, hex, ↓reduceDIte]
  rw [hfn]
  exact Classical.choose_spec hex

/-- Bottom-up subtree density `q_A^ε` generated by the mass-carrying balancing protocol. -/
@[expose] noncomputable def protocolSubtreeDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) :
    (T : BinaryTree Unit) → (Fin T.numLeaves → ℝ) →
    (Fin T.numLeaves → ℝ → Ω → ℝ) → ℝ → Ω → ℝ
  | .nil, _, fam => fam ⟨0, Nat.zero_lt_one⟩
  | .node () l r, G, fam =>
      let gL := fun i ↦ G (Fin.castAdd r.numLeaves i)
      let gR := fun j ↦ G (Fin.natAdd l.numLeaves j)
      let famL := fun i ↦ fam (Fin.castAdd r.numLeaves i)
      let famR := fun j ↦ fam (Fin.natAdd l.numLeaves j)
      let qL := protocolSubtreeDensity μ f l gL famL
      let qR := protocolSubtreeDensity μ f r gR famR
      let a := (subtreeMass l gL) ^ 2
      let b := (subtreeMass r gR) ^ 2
      fun ε ↦ segmentDensity (qL ε) (qR ε) (localBalancingWeight μ f qL qR a b ε)

@[simp] theorem protocolSubtreeDensity_nil {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (G : Fin 1 → ℝ) (fam : Fin 1 → ℝ → Ω → ℝ) :
    protocolSubtreeDensity μ f .nil G fam = fam 0 := rfl

@[simp] theorem protocolSubtreeDensity_node {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (l r : BinaryTree Unit)
    (G : Fin (l.numLeaves + r.numLeaves) → ℝ)
    (fam : Fin (l.numLeaves + r.numLeaves) → ℝ → Ω → ℝ) :
    protocolSubtreeDensity μ f (.node () l r) G fam =
      let gL := fun i ↦ G (Fin.castAdd r.numLeaves i)
      let gR := fun j ↦ G (Fin.natAdd l.numLeaves j)
      let famL := fun i ↦ fam (Fin.castAdd r.numLeaves i)
      let famR := fun j ↦ fam (Fin.natAdd l.numLeaves j)
      let qL := protocolSubtreeDensity μ f l gL famL
      let qR := protocolSubtreeDensity μ f r gR famR
      let a := (subtreeMass l gL) ^ 2
      let b := (subtreeMass r gR) ^ 2
      fun ε ↦ segmentDensity (qL ε) (qR ε) (localBalancingWeight μ f qL qR a b ε) := rfl

/-- Root output density `F_{T, w}^ε` of the mass-carrying divergence-balancing protocol on
an `n`-leaf ordered tree `T : TreeN n` (Section 5, line 384). -/
@[expose] noncomputable def protocolOutput {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) {n : ℕ} (T : TreeN n)
    (G : Fin n → ℝ) (fam : Fin n → ℝ → Ω → ℝ) : ℝ → Ω → ℝ :=
  protocolSubtreeDensity μ f T.1 (fun i ↦ G (Fin.cast T.2 i)) (fun i ↦ fam (Fin.cast T.2 i))

/-! ### Structural Induction and Tree Expansion -/

/-- Structural induction proving `q_A^ε = p + ε H_A + ε^2 B_A + o(ε^2)` in `‖·‖_{p,∞}` at every
node `A` of an admissible tree `T` (Appendix B.2, lines 1066–1150). -/
theorem protocolSubtreeDensity_localChart {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} {p : Ω → ℝ}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f) :
    ∀ (T : BinaryTree Unit) {G : Fin T.numLeaves → ℝ}
      {h B : Fin T.numLeaves → Ω → ℝ} {fam : Fin T.numLeaves → ℝ → Ω → ℝ},
      (∀ i, 0 < G i) →
      (∀ i, LocalChartPerturbation μ p (h i) (B i) (fam i)) →
      IsAdmissibleTree μ p T G h →
      LocalChartPerturbation μ p (subtreeFirstCoeff T G h)
        (subtreeSecondCoeff μ f p T G h B) (protocolSubtreeDensity μ f T G fam)
  | .nil, _, _, _, _, _, hfam, _ => hfam ⟨0, Nat.zero_lt_one⟩
  | .node () l r, G, h, B, fam, hG, hfam, hadm => by
      have hgL : ∀ i, 0 < leftBranch G i := fun i ↦ hG _
      have hgR : ∀ j, 0 < rightBranch G j := fun j ↦ hG _
      have hqL := protocolSubtreeDensity_localChart hp hf l hgL
        (fun i ↦ hfam _) hadm.1
      have hqR := protocolSubtreeDensity_localChart hp hf r hgR
        (fun j ↦ hfam _) hadm.2.1
      set HL := subtreeFirstCoeff l (leftBranch G) (leftBranch h)
      set HR := subtreeFirstCoeff r (rightBranch G) (rightBranch h)
      set BL' := subtreeSecondCoeff μ f p l (leftBranch G) (leftBranch h) (leftBranch B)
      set BR' := subtreeSecondCoeff μ f p r (rightBranch G) (rightBranch h) (rightBranch B)
      set qL := protocolSubtreeDensity μ f l (leftBranch G) (leftBranch fam)
      set qR := protocolSubtreeDensity μ f r (rightBranch G) (rightBranch fam)
      set a := (subtreeMass l (leftBranch G)) ^ 2
      set b := (subtreeMass r (rightBranch G)) ^ 2
      have ha : 0 < a := sq_pos_of_pos (subtreeMass_pos hgL)
      have hb : 0 < b := sq_pos_of_pos (subtreeMass_pos hgR)
      obtain ⟨η, hη, hη_lt, hroot, htend⟩ :=
        localBalancingWeight_spec ha hb hp hf hqL hqR hadm.2.2
      obtain ⟨_, h_ne_b, h_ne_o⟩ := thm_binary ha hb hp hf hqL hqR hadm.2.2 hη hη_lt hroot htend
      set t_eps := localBalancingWeight μ f qL qR a b
      obtain ⟨hhL_b, hBL_b, hhL_0, hBL_0, hqL_meas, hqL_o⟩ :=
        (localChartPerturbation_iff μ p HL BL' qL).mp hqL
      obtain ⟨hhR_b, hBR_b, hhR_0, hBR_0, hqR_meas, hqR_o⟩ :=
        (localChartPerturbation_iff μ p HR BR' qR).mp hqR
      rw [pInfLittleO2_iff] at hqL_o hqR_o
      rw [localChartPerturbation_iff, pInfLittleO2_iff]
      obtain ⟨hH_b, hH_int0⟩ :=
        firstOrderMerge_pInfBounded_and_integral_zero (a := a) (b := b) hp hhL_b hhR_b hhL_0 hhR_0
      obtain ⟨hB_b, hB_int0⟩ :=
        secondOrderMerge_pInfBounded_and_integral_zero (f := f) (a := a) (b := b) hp
          hhL_b hhR_b hBL_b hBR_b hhL_0 hhR_0 hBL_0 hBR_0
      have hq_meas : ∀ ε, Measurable (protocolSubtreeDensity μ f (.node () l r) G fam ε) := by
        intro ε
        have heq : protocolSubtreeDensity μ f (.node () l r) G fam ε =
            fun ω ↦ (1 - t_eps ε) * qL ε ω + t_eps ε * qR ε ω := by
          dsimp only [protocolSubtreeDensity]; ext ω; rw [segmentDensity_apply]
        rw [heq]
        exact (measurable_const.mul (hqL_meas ε)).add (measurable_const.mul (hqR_meas ε))
      set rem : ℝ → Ω → ℝ := fun ε ω ↦
        protocolSubtreeDensity μ f (.node () l r) G fam ε ω -
          (p ω + ε * subtreeFirstCoeff (.node () l r) G h ω +
            ε ^ 2 * subtreeSecondCoeff μ f p (.node () l r) G h B ω)
      have hrem_eq : ∀ ε, rem ε = fun ω ↦
          segmentDensity (qL ε) (qR ε) (t_eps ε) ω -
            (p ω + ε * firstOrderMerge a b HL HR ω +
              ε ^ 2 * secondOrderMerge μ f p a b HL HR BL' BR' ω) := by
        intro ε
        ext ω
        dsimp only [rem, protocolSubtreeDensity, subtreeFirstCoeff, subtreeSecondCoeff]
      have hrem0_b : PInfBounded μ p (rem 0) := by
        have hL0 : PInfBounded μ p (fun ω ↦ qL 0 ω - p ω) := by
          simpa using hqL_o.1.self_of_nhds
        have hR0 : PInfBounded μ p (fun ω ↦ qR 0 ω - p ω) := by
          simpa using hqR_o.1.self_of_nhds
        have h0_eq : rem 0 =
            fun ω ↦ (1 - t_eps 0) * (qL 0 ω - p ω) + t_eps 0 * (qR 0 ω - p ω) := by
          rw [hrem_eq 0]
          ext ω
          simp only [segmentDensity_apply, zero_mul, add_zero]
          ring
        rw [h0_eq]
        exact (hL0.smul hp (1 - t_eps 0)).add hp (hR0.smul hp (t_eps 0))
      have hrem0_norm : pInfNorm μ p (rem 0) = 0 := by
        have hL0_b : PInfBounded μ p (fun ω ↦ qL 0 ω - p ω) := by
          simpa using hqL_o.1.self_of_nhds
        have hR0_b : PInfBounded μ p (fun ω ↦ qR 0 ω - p ω) := by
          simpa using hqR_o.1.self_of_nhds
        have hL0_n : pInfNorm μ p (fun ω ↦ qL 0 ω - p ω) = 0 := by
          refine le_antisymm ?_ (pInfNorm_nonneg μ p _)
          have hb1 := (hqL_o.2.bound zero_lt_one).self_of_nhds
          rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _)] at hb1
          simpa using hb1
        have hR0_n : pInfNorm μ p (fun ω ↦ qR 0 ω - p ω) = 0 := by
          refine le_antisymm ?_ (pInfNorm_nonneg μ p _)
          have hb1 := (hqR_o.2.bound zero_lt_one).self_of_nhds
          rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _)] at hb1
          simpa using hb1
        have h0_eq : rem 0 =
            fun ω ↦ (1 - t_eps 0) * (qL 0 ω - p ω) + t_eps 0 * (qR 0 ω - p ω) := by
          rw [hrem_eq 0]
          ext ω
          simp only [segmentDensity_apply, zero_mul, add_zero]
          ring
        refine le_antisymm ?_ (pInfNorm_nonneg μ p _)
        refine pInfNorm_le_of_ae_le hp (((pInfBounded_iff μ p (rem 0)).mp hrem0_b).1) le_rfl ?_
        filter_upwards [hL0_b.ae_le hp, hR0_b.ae_le hp] with ω hωL hωR
        rw [hL0_n, zero_mul] at hωL
        rw [hR0_n, zero_mul] at hωR
        rw [h0_eq]
        calc |(1 - t_eps 0) * (qL 0 ω - p ω) + t_eps 0 * (qR 0 ω - p ω)|
            ≤ |(1 - t_eps 0) * (qL 0 ω - p ω)| + |t_eps 0 * (qR 0 ω - p ω)| := abs_add_le _ _
          _ = |1 - t_eps 0| * |qL 0 ω - p ω| + |t_eps 0| * |qR 0 ω - p ω| := by
              rw [abs_mul, abs_mul]
          _ ≤ |1 - t_eps 0| * 0 + |t_eps 0| * 0 :=
              add_le_add (mul_le_mul_of_nonneg_left hωL (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hωR (abs_nonneg _))
          _ = 0 * p ω := by ring
      refine ⟨hH_b, hB_b, hH_int0, hB_int0, hq_meas, ?_, ?_⟩
      · rw [eventually_nhdsWithin_iff] at h_ne_b
        filter_upwards [h_ne_b] with ε hε
        by_cases h0 : ε = 0
        · subst h0; exact hrem0_b
        · change PInfBounded μ p (rem ε)
          rw [hrem_eq ε]
          exact hε h0
      · rw [Asymptotics.isLittleO_iff] at h_ne_o ⊢
        intro c hc
        have hb_ne := h_ne_o hc
        rw [eventually_nhdsWithin_iff] at hb_ne
        filter_upwards [hb_ne] with ε hε
        by_cases h0 : ε = 0
        · subst h0
          rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _), hrem0_norm]
          simp
        · change ‖pInfNorm μ p (rem ε)‖ ≤ c * ‖ε ^ 2‖
          rw [hrem_eq ε]
          exact hε h0

private lemma finite_treeN_set (n : ℕ) : (Set.univ : Set (TreeN n)).Finite := by
  have hsub : {T : BinaryTree Unit | T.numLeaves = n}.Finite := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hemp : {T : BinaryTree Unit | T.numLeaves = 0} = ∅ := by
          ext T; simp [Nat.ne_of_gt (BinaryTree.numLeaves_pos T)]
        rw [hemp]; exact Set.finite_empty
      · have hs : {T : BinaryTree Unit | T.numLeaves = n} ⊆
            ({BinaryTree.nil} : Set (BinaryTree Unit)) ∪
              ⋃ a ∈ Finset.Ico 1 n,
                (fun p : BinaryTree Unit × BinaryTree Unit ↦ BinaryTree.node () p.1 p.2) ''
                  ({l : BinaryTree Unit | l.numLeaves = a} ×ˢ
                    {r : BinaryTree Unit | r.numLeaves = n - a}) := by
          intro T hT; cases T with
          | nil => exact Or.inl rfl
          | node u l r =>
            cases u; right; change l.numLeaves + r.numLeaves = n at hT
            have hl : 0 < l.numLeaves := BinaryTree.numLeaves_pos l
            have hr : 0 < r.numLeaves := BinaryTree.numLeaves_pos r
            rw [Set.mem_iUnion₂]; refine ⟨l.numLeaves, ?_, (l, r), ?_, rfl⟩
            · simp only [Finset.mem_Ico]; exact ⟨hl, by omega⟩
            · simp only [Set.mem_prod]; exact ⟨rfl, show r.numLeaves = n - l.numLeaves by omega⟩
        refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton _) ?_) hs
        refine Set.Finite.biUnion (Finset.Ico 1 n).finite_toSet fun a ha ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha
        exact Set.Finite.image _ (Set.Finite.prod (ih a ha.2) (ih (n - a) (by omega)))
  have hcoe : Finite (TreeN n) := Set.finite_coe_iff.mpr hsub
  exact Set.finite_univ

/-- Theorem (`\label{thm:tree}`, Section 5, lines 389–400): on an admissible tree set `𝒰 ⊆ 𝒯_n`,
every `T ∈ 𝒰` satisfies `F_{T,w}^ε = p + ε H + ε^2 B_T + o(ε^2)` in `‖·‖_{p,∞}`, where
`H = (∑ G_i h_i) / (∑ G_i)` is independent of `T` and the `o(ε^2)` remainder is uniform
over `T ∈ 𝒰`. -/
theorem thm_tree {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℝ → ℝ}
    {p : Ω → ℝ} {n : ℕ} {G : Fin n → ℝ} {h B : Fin n → Ω → ℝ}
    {fam : Fin n → ℝ → Ω → ℝ} {U : Set (TreeN n)}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hG : ∀ i, 0 < G i) (hfam : ∀ i, LocalChartPerturbation μ p (h i) (B i) (fam i))
    (hU : IsAdmissibleTreeSet μ p G h U) :
    let H : Ω → ℝ := fun ω ↦ (∑ i, G i * h i ω) / (∑ i, G i)
    let BT : TreeN n → Ω → ℝ := fun T ↦
      subtreeSecondCoeff μ f p T.1 (fun i ↦ G (Fin.cast T.2 i))
        (fun i ↦ h (Fin.cast T.2 i)) (fun i ↦ B (Fin.cast T.2 i))
    let rem : TreeN n → ℝ → Ω → ℝ := fun T ε ω ↦
      protocolOutput μ f T G fam ε ω - (p ω + ε * H ω + ε ^ 2 * BT T ω)
    (∀ T ∈ U, LocalChartPerturbation μ p H (BT T) (protocolOutput μ f T G fam)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U, PInfBounded μ p (rem T ε)) ∧
      (∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U, pInfNorm μ p (rem T ε) ≤ δ * ε ^ 2) := by
  intro H BT rem
  have hU_fin : U.Finite := (finite_treeN_set n).subset (Set.subset_univ U)
  have hT_chart : ∀ T ∈ U, LocalChartPerturbation μ p H (BT T) (protocolOutput μ f T G fam) := by
    intro T hT
    have h1 := protocolSubtreeDensity_localChart hp hf T.1
      (fun i ↦ hG _) (fun i ↦ hfam _) (hU.2 T hT)
    have hH_eq : subtreeFirstCoeff T.1 (fun i ↦ G (Fin.cast T.2 i))
        (fun i ↦ h (Fin.cast T.2 i)) = H := by
      ext ω
      rw [subtreeFirstCoeff_eq_weighted_avg T.1 (fun i ↦ hG _) _ ω]
      have hsumG : ∑ i : Fin T.1.numLeaves, G (Fin.cast T.2 i) = ∑ i : Fin n, G i :=
        Fin.sum_congr' G T.2
      have hsumH : ∑ i : Fin T.1.numLeaves, G (Fin.cast T.2 i) * h (Fin.cast T.2 i) ω =
          ∑ i : Fin n, G i * h i ω :=
        Fin.sum_congr' (fun i ↦ G i * h i ω) T.2
      rw [hsumG, hsumH]
    rwa [hH_eq] at h1
  refine ⟨hT_chart, ?_, ?_⟩
  · refine hU_fin.eventually_all.mpr fun T hT ↦ ?_
    have hc := hT_chart T hT
    rw [localChartPerturbation_iff, pInfLittleO2_iff] at hc
    exact hc.2.2.2.2.2.1
  · intro δ hδ
    refine hU_fin.eventually_all.mpr fun T hT ↦ ?_
    have hc := hT_chart T hT
    rw [localChartPerturbation_iff, pInfLittleO2_iff] at hc
    filter_upwards [hc.2.2.2.2.2.2.bound hδ] with ε hε
    rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _), Real.norm_eq_abs, abs_sq] at hε
    exact hε

/-- Corollary (Section 5, lines 411–415): when `f'''(1) = 0`, `B_T` is independent of `T` and
`F_{T,w}^ε - F_{T',w}^ε = o(ε^2)` in `‖·‖_{p,∞}` uniformly over `T, T' ∈ 𝒰`. -/
theorem cor_thm_tree_thirdDeriv_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} {p : Ω → ℝ} {n : ℕ} {G : Fin n → ℝ} {h B : Fin n → Ω → ℝ}
    {fam : Fin n → ℝ → Ω → ℝ} {U : Set (TreeN n)}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f) (hf3 : thirdDerivAtOne f = 0)
    (hG : ∀ i, 0 < G i) (hfam : ∀ i, LocalChartPerturbation μ p (h i) (B i) (fam i))
    (hU : IsAdmissibleTreeSet μ p G h U) :
    (∀ T ∈ U, ∀ T' ∈ U, PInfLittleO2 μ p
      (fun ε ω ↦ protocolOutput μ f T G fam ε ω - protocolOutput μ f T' G fam ε ω)) ∧
    (∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U, ∀ T' ∈ U,
      pInfNorm μ p (fun ω ↦ protocolOutput μ f T G fam ε ω - protocolOutput μ f T' G fam ε ω) ≤
        δ * ε ^ 2) := by
  obtain ⟨_, hbdd, hunif⟩ := thm_tree hp hf hG hfam hU
  have hB_eq : ∀ T : TreeN n,
      subtreeSecondCoeff μ f p T.1 (fun i ↦ G (Fin.cast T.2 i))
        (fun i ↦ h (Fin.cast T.2 i)) (fun i ↦ B (Fin.cast T.2 i)) =
      fun ω ↦ (∑ i, G i * B i ω) / (∑ i, G i) := by
    intro T
    ext ω
    rw [subtreeSecondCoeff_eq_weighted_avg_of_thirdDeriv_zero μ hf3 p T.1 (fun i ↦ hG _) _ _ ω]
    have hsumG : ∑ i : Fin T.1.numLeaves, G (Fin.cast T.2 i) = ∑ i : Fin n, G i :=
      Fin.sum_congr' G T.2
    have hsumB : ∑ i : Fin T.1.numLeaves, G (Fin.cast T.2 i) * B (Fin.cast T.2 i) ω =
        ∑ i : Fin n, G i * B i ω :=
      Fin.sum_congr' (fun i ↦ G i * B i ω) T.2
    rw [hsumG, hsumB]
  have hunif_diff : ∀ δ > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ T ∈ U, ∀ T' ∈ U,
      PInfBounded μ p (fun ω ↦ protocolOutput μ f T G fam ε ω - protocolOutput μ f T' G fam ε ω) ∧
        pInfNorm μ p (fun ω ↦ protocolOutput μ f T G fam ε ω - protocolOutput μ f T' G fam ε ω) ≤
          δ * ε ^ 2 := by
    intro δ hδ
    filter_upwards [hbdd, hunif (δ / 2) (half_pos hδ)] with ε hε_b hε_n T hT T' hT'
    let rT : Ω → ℝ := fun ω ↦ protocolOutput μ f T G fam ε ω -
      (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
        ε ^ 2 * subtreeSecondCoeff μ f p T.1 (fun i ↦ G (Fin.cast T.2 i))
          (fun i ↦ h (Fin.cast T.2 i)) (fun i ↦ B (Fin.cast T.2 i)) ω)
    let rT' : Ω → ℝ := fun ω ↦ protocolOutput μ f T' G fam ε ω -
      (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
        ε ^ 2 * subtreeSecondCoeff μ f p T'.1 (fun i ↦ G (Fin.cast T'.2 i))
          (fun i ↦ h (Fin.cast T'.2 i)) (fun i ↦ B (Fin.cast T'.2 i)) ω)
    have hdiff_eq : (fun ω ↦ protocolOutput μ f T G fam ε ω - protocolOutput μ f T' G fam ε ω) =
        fun ω ↦ rT ω - rT' ω := by
      ext ω; simp only [rT, rT', hB_eq T, hB_eq T']; ring
    have hbT : PInfBounded μ p rT := hε_b T hT
    have hbT' : PInfBounded μ p rT' := hε_b T' hT'
    have hmT : Measurable rT := ((pInfBounded_iff μ p rT).mp hbT).1
    have hmT' : Measurable rT' := ((pInfBounded_iff μ p rT').mp hbT').1
    have hnT : pInfNorm μ p rT ≤ δ / 2 * ε ^ 2 := hε_n T hT
    have hnT' : pInfNorm μ p rT' ≤ δ / 2 * ε ^ 2 := hε_n T' hT'
    have hp_nn : ∀ ω, 0 ≤ p ω := fun ω ↦ le_of_lt (((probDensity_iff μ p).mp hp).2.1 ω)
    rw [hdiff_eq]
    refine ⟨hbT.sub hp hbT', ?_⟩
    refine pInfNorm_le_of_ae_le hp (hmT.sub hmT') (by positivity) ?_
    filter_upwards [hbT.ae_le hp, hbT'.ae_le hp] with ω hω1 hω2
    calc |rT ω - rT' ω| ≤ |rT ω| + |rT' ω| := abs_sub _ _
      _ ≤ pInfNorm μ p rT * p ω + pInfNorm μ p rT' * p ω := add_le_add hω1 hω2
      _ ≤ (δ / 2 * ε ^ 2) * p ω + (δ / 2 * ε ^ 2) * p ω :=
          add_le_add (mul_le_mul_of_nonneg_right hnT (hp_nn ω))
            (mul_le_mul_of_nonneg_right hnT' (hp_nn ω))
      _ = δ * ε ^ 2 * p ω := by ring
  refine ⟨fun T hT T' hT' ↦ ?_,
    fun δ hδ ↦ (hunif_diff δ hδ).mono fun ε hε T hT T' hT' ↦ (hε T hT T' hT').2⟩
  rw [pInfLittleO2_iff]
  refine ⟨(hunif_diff 1 zero_lt_one).mono fun ε hε ↦ (hε T hT T' hT').1, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  filter_upwards [hunif_diff δ hδ] with ε hε
  rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _), Real.norm_eq_abs, abs_sq]
  exact (hε T hT T' hT').2

/-! ### Elementary Rotation Curvature -/

/-- Local rotation curvature `𝒞(A, B, C) = B^{(AB)C} - B^{A(BC)}` for three adjacent blocks
`(A, B, C)` (Section 5, lines 417–420). -/
@[expose] noncomputable def rotationCurvature {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) (A B C : BinaryTree Unit)
    {n : ℕ} (hnL : ((A △ B) △ C).numLeaves = n) (hnR : (A △ (B △ C)).numLeaves = n)
    (G : Fin n → ℝ) (h B_leaf : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω ↦
    subtreeSecondCoeff μ f p ((A △ B) △ C)
      (fun i ↦ G (Fin.cast hnL i)) (fun i ↦ h (Fin.cast hnL i))
      (fun i ↦ B_leaf (Fin.cast hnL i)) ω -
    subtreeSecondCoeff μ f p (A △ (B △ C))
      (fun i ↦ G (Fin.cast hnR i)) (fun i ↦ h (Fin.cast hnR i))
      (fun i ↦ B_leaf (Fin.cast hnR i)) ω

theorem rotationCurvature_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) (A B C : BinaryTree Unit)
    {n : ℕ} (hnL : ((A △ B) △ C).numLeaves = n) (hnR : (A △ (B △ C)).numLeaves = n)
    (G : Fin n → ℝ) (h B_leaf : Fin n → Ω → ℝ) (ω : Ω) :
    rotationCurvature μ f p A B C hnL hnR G h B_leaf ω =
      subtreeSecondCoeff μ f p ((A △ B) △ C)
        (fun i ↦ G (Fin.cast hnL i)) (fun i ↦ h (Fin.cast hnL i))
        (fun i ↦ B_leaf (Fin.cast hnL i)) ω -
      subtreeSecondCoeff μ f p (A △ (B △ C))
        (fun i ↦ G (Fin.cast hnR i)) (fun i ↦ h (Fin.cast hnR i))
        (fun i ↦ B_leaf (Fin.cast hnR i)) ω := rfl

/-- Proposition (`\label{prop:rotation}`, part 1, lines 430–433): the density difference across an
elementary rotation satisfies `F_{(AB)C,w}^ε - F_{A(BC),w}^ε = ε^2 𝒞(A, B, C) + o(ε^2)` in
`‖·‖_{p,∞}`. -/
theorem prop_rotation_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℝ → ℝ}
    {p : Ω → ℝ} (A B C : BinaryTree Unit) {n : ℕ}
    (hnL : ((A △ B) △ C).numLeaves = n) (hnR : (A △ (B △ C)).numLeaves = n)
    {G : Fin n → ℝ} {h B_leaf : Fin n → Ω → ℝ} {fam : Fin n → ℝ → Ω → ℝ}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hG : ∀ i, 0 < G i) (hfam : ∀ i, LocalChartPerturbation μ p (h i) (B_leaf i) (fam i))
    (hadmL : IsAdmissibleTree μ p ((A △ B) △ C)
      (fun i ↦ G (Fin.cast hnL i)) (fun i ↦ h (Fin.cast hnL i)))
    (hadmR : IsAdmissibleTree μ p (A △ (B △ C))
      (fun i ↦ G (Fin.cast hnR i)) (fun i ↦ h (Fin.cast hnR i))) :
    let TL : TreeN n := ⟨(A △ B) △ C, hnL⟩
    let TR : TreeN n := ⟨A △ (B △ C), hnR⟩
    PInfLittleO2 μ p (fun ε ω ↦
      protocolOutput μ f TL G fam ε ω - protocolOutput μ f TR G fam ε ω -
        ε ^ 2 * rotationCurvature μ f p A B C hnL hnR G h B_leaf ω) := by
  intro TL TR
  let U : Set (TreeN n) := {TL, TR}
  have hU : IsAdmissibleTreeSet μ p G h U := by
    refine ⟨⟨TL, by simp [U]⟩, ?_⟩
    rintro T (rfl | rfl)
    · exact hadmL
    · exact hadmR
  obtain ⟨hchart, _⟩ := thm_tree hp hf hG hfam hU
  have hL := (localChartPerturbation_iff μ p _ _ _).mp (hchart TL (by simp [U]))
  have hR := (localChartPerturbation_iff μ p _ _ _).mp (hchart TR (by simp [U]))
  have hsub := hL.2.2.2.2.2.add hp (hR.2.2.2.2.2.smul_const hp (-1))
  have heq :
      (fun ε ω ↦
        (protocolOutput μ f TL G fam ε ω -
          (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
            ε ^ 2 * subtreeSecondCoeff μ f p TL.1 (fun i ↦ G (Fin.cast TL.2 i))
              (fun i ↦ h (Fin.cast TL.2 i)) (fun i ↦ B_leaf (Fin.cast TL.2 i)) ω)) +
        (-1 : ℝ) *
          (protocolOutput μ f TR G fam ε ω -
            (p ω + ε * ((∑ i, G i * h i ω) / (∑ i, G i)) +
              ε ^ 2 * subtreeSecondCoeff μ f p TR.1 (fun i ↦ G (Fin.cast TR.2 i))
                (fun i ↦ h (Fin.cast TR.2 i)) (fun i ↦ B_leaf (Fin.cast TR.2 i)) ω))) =
      fun ε ω ↦
        protocolOutput μ f TL G fam ε ω - protocolOutput μ f TR G fam ε ω -
          ε ^ 2 * rotationCurvature μ f p A B C hnL hnR G h B_leaf ω := by
    ext ε ω
    simp [rotationCurvature, TL, TR]
    ring
  rwa [heq] at hsub

private lemma localChartPerturbation_integrable_eventually {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p H B : Ω → ℝ} {q : ℝ → Ω → ℝ}
    (hp : ProbDensity μ p) (hq : LocalChartPerturbation μ p H B q) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), Integrable (q ε) μ := by
  obtain ⟨hH, hB, _, _, _, hr_o⟩ := (localChartPerturbation_iff μ p H B q).mp hq
  obtain ⟨hr_b, _⟩ := (pInfLittleO2_iff μ p _).mp hr_o
  have hp_int : Integrable p μ := ((probDensity_iff μ p).mp hp).2.2.1
  have hH_int : Integrable H μ := hH.integrable hp
  have hB_int : Integrable B μ := hB.integrable hp
  filter_upwards [hr_b] with ε hε_b
  have hε_int : Integrable (fun ω ↦ q ε ω - (p ω + ε * H ω + ε ^ 2 * B ω)) μ :=
    hε_b.integrable hp
  have hlin : Integrable (fun ω ↦ p ω + ε * H ω + ε ^ 2 * B ω) μ :=
    (hp_int.add (hH_int.const_mul ε)).add (hB_int.const_mul (ε ^ 2))
  have heq : q ε = fun ω ↦ (q ε ω - (p ω + ε * H ω + ε ^ 2 * B ω)) +
      (p ω + ε * H ω + ε ^ 2 * B ω) := by
    ext ω; ring
  rw [heq]; exact hε_int.add hlin

/-- The mass-carrying balancing protocol preserves unit total mass near `ε = 0` whenever
the leaf density families integrate to `1` near `ε = 0` (`main.tex` lines 153, 1042–1046). -/
theorem protocolSubtreeDensity_integral_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → ℝ} {p : Ω → ℝ}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f) :
    ∀ (T : BinaryTree Unit) {G : Fin T.numLeaves → ℝ}
      {h B : Fin T.numLeaves → Ω → ℝ} {fam : Fin T.numLeaves → ℝ → Ω → ℝ},
      (∀ i, 0 < G i) →
      (∀ i, LocalChartPerturbation μ p (h i) (B i) (fam i)) →
      (∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), ∫ ω, fam i ε ω ∂μ = 1) →
      IsAdmissibleTree μ p T G h →
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∫ ω, protocolSubtreeDensity μ f T G fam ε ω ∂μ = 1
  | .nil, _, _, _, fam, _, _, hfam_mass, _ => hfam_mass ⟨0, Nat.zero_lt_one⟩
  | .node () l r, G, h, B, fam, hG, hfam, hfam_mass, hadm => by
      have hgL : ∀ i, 0 < leftBranch G i := fun i ↦ hG _
      have hgR : ∀ j, 0 < rightBranch G j := fun j ↦ hG _
      have hqL := protocolSubtreeDensity_localChart hp hf l hgL
        (fun i ↦ hfam _) hadm.1
      have hqR := protocolSubtreeDensity_localChart hp hf r hgR
        (fun j ↦ hfam _) hadm.2.1
      have hmL := protocolSubtreeDensity_integral_one hp hf l hgL
        (fun i ↦ hfam _) (fun i ↦ hfam_mass _) hadm.1
      have hmR := protocolSubtreeDensity_integral_one hp hf r hgR
        (fun j ↦ hfam _) (fun j ↦ hfam_mass _) hadm.2.1
      have hiL := localChartPerturbation_integrable_eventually hp hqL
      have hiR := localChartPerturbation_integrable_eventually hp hqR
      filter_upwards [hmL, hmR, hiL, hiR] with ε h1L h1R hintL hintR
      have heq : protocolSubtreeDensity μ f (.node () l r) G fam ε =
          fun ω ↦ (1 - localBalancingWeight μ f
              (protocolSubtreeDensity μ f l (leftBranch G) (leftBranch fam))
              (protocolSubtreeDensity μ f r (rightBranch G) (rightBranch fam))
              ((subtreeMass l (leftBranch G)) ^ 2)
              ((subtreeMass r (rightBranch G)) ^ 2) ε) *
            protocolSubtreeDensity μ f l (leftBranch G) (leftBranch fam) ε ω +
            localBalancingWeight μ f
              (protocolSubtreeDensity μ f l (leftBranch G) (leftBranch fam))
              (protocolSubtreeDensity μ f r (rightBranch G) (rightBranch fam))
              ((subtreeMass l (leftBranch G)) ^ 2)
              ((subtreeMass r (rightBranch G)) ^ 2) ε *
            protocolSubtreeDensity μ f r (rightBranch G) (rightBranch fam) ε ω := by
        dsimp only [protocolSubtreeDensity]; ext ω; rw [segmentDensity_apply]
      rw [heq, integral_add (hintL.const_mul _) (hintR.const_mul _),
        integral_const_mul, integral_const_mul, h1L, h1R]
      ring

/-- Proposition (`\label{prop:rotation}`, part 2, lines 434–438): over the unit-mass local
density chart, under the local chart metric expansion
`d(p + ε H_0 + ε^2 U + o(ε^2), p + ε H_0 + ε^2 V + o(ε^2)) = ε^2 ‖U - V‖ + o(ε^2)`,
`d(F_{(AB)C,w}^ε, F_{A(BC),w}^ε) = ε^2 ‖𝒞(A, B, C)‖ + o(ε^2)`. -/
theorem prop_rotation_dist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℝ → ℝ}
    {p : Ω → ℝ} (A B C : BinaryTree Unit) {n : ℕ}
    (hnL : ((A △ B) △ C).numLeaves = n) (hnR : (A △ (B △ C)).numLeaves = n)
    {G : Fin n → ℝ} {h B_leaf : Fin n → Ω → ℝ} {fam : Fin n → ℝ → Ω → ℝ}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hG : ∀ i, 0 < G i) (hfam : ∀ i, LocalChartPerturbation μ p (h i) (B_leaf i) (fam i))
    (hfam_mass : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), ∫ ω, fam i ε ω ∂μ = 1)
    (hadmL : IsAdmissibleTree μ p ((A △ B) △ C)
      (fun i ↦ G (Fin.cast hnL i)) (fun i ↦ h (Fin.cast hnL i)))
    (hadmR : IsAdmissibleTree μ p (A △ (B △ C))
      (fun i ↦ G (Fin.cast hnR i)) (fun i ↦ h (Fin.cast hnR i)))
    (d : (Ω → ℝ) → (Ω → ℝ) → ℝ) (normCoeff : (Ω → ℝ) → ℝ)
    (hmetric : ∀ (U V : Ω → ℝ) (q₁ q₂ : ℝ → Ω → ℝ),
      LocalChartPerturbation μ p (fun ω ↦ (∑ i, G i * h i ω) / (∑ i, G i)) U q₁ →
      LocalChartPerturbation μ p (fun ω ↦ (∑ i, G i * h i ω) / (∑ i, G i)) V q₂ →
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∫ ω, q₁ ε ω ∂μ = 1) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∫ ω, q₂ ε ω ∂μ = 1) →
      (fun ε ↦ d (q₁ ε) (q₂ ε) - ε ^ 2 * normCoeff (fun ω ↦ U ω - V ω)) =o[𝓝 (0 : ℝ)]
        (fun ε ↦ ε ^ 2)) :
    let TL : TreeN n := ⟨(A △ B) △ C, hnL⟩
    let TR : TreeN n := ⟨A △ (B △ C), hnR⟩
    (fun ε ↦ d (protocolOutput μ f TL G fam ε) (protocolOutput μ f TR G fam ε) -
      ε ^ 2 * normCoeff (rotationCurvature μ f p A B C hnL hnR G h B_leaf)) =o[𝓝 (0 : ℝ)]
        (fun ε ↦ ε ^ 2) := by
  intro TL TR
  let U_set : Set (TreeN n) := {TL, TR}
  have hU : IsAdmissibleTreeSet μ p G h U_set := by
    refine ⟨⟨TL, by simp [U_set]⟩, ?_⟩
    rintro T (rfl | rfl)
    · exact hadmL
    · exact hadmR
  obtain ⟨hchart, _⟩ := thm_tree hp hf hG hfam hU
  have hmL : ∀ᶠ ε in 𝓝 (0 : ℝ), ∫ ω, protocolOutput μ f TL G fam ε ω ∂μ = 1 :=
    protocolSubtreeDensity_integral_one hp hf ((A △ B) △ C)
      (fun i ↦ hG _) (fun i ↦ hfam _) (fun i ↦ hfam_mass _) hadmL
  have hmR : ∀ᶠ ε in 𝓝 (0 : ℝ), ∫ ω, protocolOutput μ f TR G fam ε ω ∂μ = 1 :=
    protocolSubtreeDensity_integral_one hp hf (A △ (B △ C))
      (fun i ↦ hG _) (fun i ↦ hfam _) (fun i ↦ hfam_mass _) hadmR
  exact hmetric _ _ (protocolOutput μ f TL G fam) (protocolOutput μ f TR G fam)
    (hchart TL (by simp [U_set])) (hchart TR (by simp [U_set])) hmL hmR

/-- Triangle inequality for `tvNorm μ` on functions in the local chart `PInfBounded μ p`. -/
theorem tvNorm_add_pInfBounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p g₁ g₂ : Ω → ℝ} (hp : ProbDensity μ p)
    (hg₁ : PInfBounded μ p g₁) (hg₂ : PInfBounded μ p g₂) :
    tvNorm μ (fun ω ↦ g₁ ω + g₂ ω) ≤ tvNorm μ g₁ + tvNorm μ g₂ := by
  have h₁ := (hg₁.integrable hp).abs
  have h₂ := (hg₂.integrable hp).abs
  have h₁₂ := ((hg₁.add hp hg₂).integrable hp).abs
  rw [tvNorm_def, tvNorm_def, tvNorm_def, ← integral_add h₁ h₂]
  exact integral_mono h₁₂ (h₁.add h₂) fun ω ↦ abs_add_le _ _

/-- Domination `tvNorm μ g ≤ pInfNorm μ p g` on functions in the local chart `PInfBounded μ p`. -/
theorem tvNorm_le_pInfNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p g : Ω → ℝ} (hp : ProbDensity μ p) (hg : PInfBounded μ p g) :
    tvNorm μ g ≤ pInfNorm μ p g := by
  have hp' := (probDensity_iff μ p).mp hp
  rw [tvNorm_def]
  calc ∫ ω, |g ω| ∂μ ≤ ∫ ω, pInfNorm μ p g * p ω ∂μ :=
        integral_mono_ae (hg.integrable hp).abs (hp'.2.2.1.const_mul _) (hg.ae_le hp)
    _ = pInfNorm μ p g := by rw [integral_const_mul, hp'.2.2.2, mul_one]

/-- Proposition (`\label{prop:rotation}`, part 2, lines 428, 434–438) for any output distance
induced by a local-chart seminorm `normCoeff` bounded by `K * ‖·‖_{p,∞}` (such as `‖·‖_1`, `d_TV`,
or a bounded QoI seminorm), derived directly from `prop_rotation_diff`. -/
theorem prop_rotation_dist_of_seminorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} {p : Ω → ℝ} (A B C : BinaryTree Unit) {n : ℕ}
    (hnL : ((A △ B) △ C).numLeaves = n) (hnR : (A △ (B △ C)).numLeaves = n)
    {G : Fin n → ℝ} {h B_leaf : Fin n → Ω → ℝ} {fam : Fin n → ℝ → Ω → ℝ}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hG : ∀ i, 0 < G i) (hfam : ∀ i, LocalChartPerturbation μ p (h i) (B_leaf i) (fam i))
    (hadmL : IsAdmissibleTree μ p ((A △ B) △ C)
      (fun i ↦ G (Fin.cast hnL i)) (fun i ↦ h (Fin.cast hnL i)))
    (hadmR : IsAdmissibleTree μ p (A △ (B △ C))
      (fun i ↦ G (Fin.cast hnR i)) (fun i ↦ h (Fin.cast hnR i)))
    (d : (Ω → ℝ) → (Ω → ℝ) → ℝ) (normCoeff : (Ω → ℝ) → ℝ)
    (hd_eq : ∀ q₁ q₂, d q₁ q₂ = normCoeff (fun ω ↦ q₁ ω - q₂ ω))
    (hnorm_smul : ∀ (c : ℝ) (g : Ω → ℝ), normCoeff (fun ω ↦ c * g ω) = |c| * normCoeff g)
    (hnorm_add : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      normCoeff (fun ω ↦ g₁ ω + g₂ ω) ≤ normCoeff g₁ + normCoeff g₂)
    (hnorm_le : ∃ K ≥ 0, ∀ g, PInfBounded μ p g → normCoeff g ≤ K * pInfNorm μ p g) :
    let TL : TreeN n := ⟨(A △ B) △ C, hnL⟩
    let TR : TreeN n := ⟨A △ (B △ C), hnR⟩
    (fun ε ↦ d (protocolOutput μ f TL G fam ε) (protocolOutput μ f TR G fam ε) -
      ε ^ 2 * normCoeff (rotationCurvature μ f p A B C hnL hnR G h B_leaf)) =o[𝓝 (0 : ℝ)]
        (fun ε ↦ ε ^ 2) := by
  intro TL TR
  have hh_bdd : ∀ i, PInfBounded μ p (h i) := fun i ↦
    ((localChartPerturbation_iff _ _ _ _ _).mp (hfam i)).1
  have hB_bdd : ∀ i, PInfBounded μ p (B_leaf i) := fun i ↦
    ((localChartPerturbation_iff _ _ _ _ _).mp (hfam i)).2.1
  have hcurv_bdd : PInfBounded μ p (rotationCurvature μ f p A B C hnL hnR G h B_leaf) := by
    have hL := (subtreeCoeff_pInfBounded (f := f) hp ((A △ B) △ C)
      (G := fun i ↦ G (Fin.cast hnL i))
      (fun i ↦ hh_bdd (Fin.cast hnL i)) (fun i ↦ hB_bdd (Fin.cast hnL i))).2
    have hR := (subtreeCoeff_pInfBounded (f := f) hp (A △ (B △ C))
      (G := fun i ↦ G (Fin.cast hnR i))
      (fun i ↦ hh_bdd (Fin.cast hnR i)) (fun i ↦ hB_bdd (Fin.cast hnR i))).2
    unfold rotationCurvature
    exact hL.sub hp hR
  have hdiff := prop_rotation_diff A B C hnL hnR hp hf hG hfam hadmL hadmR
  rw [pInfLittleO2_iff] at hdiff
  obtain ⟨hdiff_b, hdiff_o⟩ := hdiff
  obtain ⟨K, hK, hK_le⟩ := hnorm_le
  have hnorm_neg : ∀ g, normCoeff (fun ω ↦ -g ω) = normCoeff g := fun g ↦ by
    have h1 : (fun ω ↦ -g ω) = (fun ω ↦ (-1 : ℝ) * g ω) := by ext ω; ring
    rw [h1, hnorm_smul, abs_neg, abs_one, one_mul]
  have hPInf_neg : ∀ {g}, PInfBounded μ p g → PInfBounded μ p (fun ω ↦ -g ω) := fun {g} hg ↦ by
    have h1 : (fun ω ↦ -g ω) = (fun ω ↦ (-1 : ℝ) * g ω) := by ext ω; ring
    rw [h1]; exact hg.smul hp (-1)
  have hnorm_rev : ∀ g₁ g₂, PInfBounded μ p g₁ → PInfBounded μ p g₂ →
      |normCoeff (fun ω ↦ g₁ ω + g₂ ω) - normCoeff g₁| ≤ normCoeff g₂ := by
    intro g₁ g₂ hg₁ hg₂
    have h2 : normCoeff g₁ ≤ normCoeff (fun ω ↦ g₁ ω + g₂ ω) + normCoeff g₂ := by
      have heq : g₁ = fun ω ↦ (g₁ ω + g₂ ω) + (-g₂ ω) := by ext ω; ring
      conv_lhs => rw [heq]
      exact (hnorm_add _ _ (hg₁.add hp hg₂) (hPInf_neg hg₂)).trans (by rw [hnorm_neg])
    exact abs_le.mpr ⟨by linarith, by linarith [hnorm_add g₁ g₂ hg₁ hg₂]⟩
  let rem : ℝ → Ω → ℝ := fun ε ω ↦
    protocolOutput μ f TL G fam ε ω - protocolOutput μ f TR G fam ε ω -
      ε ^ 2 * rotationCurvature μ f p A B C hnL hnR G h B_leaf ω
  have hrem_o : (fun ε ↦ normCoeff (rem ε)) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
    rw [Asymptotics.isLittleO_iff] at hdiff_o ⊢
    intro δ hδ
    have hδK : 0 < δ / (K + 1) := div_pos hδ (by linarith)
    filter_upwards [hdiff_b, hdiff_o hδK] with ε hε_b hε_o
    rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _), Real.norm_eq_abs, abs_sq] at hε_o
    have hnn_rem : 0 ≤ normCoeff (rem ε) := by
      have h0 : normCoeff (fun ω ↦ (0 : ℝ) * rem ε ω) = 0 := by
        rw [hnorm_smul, abs_zero, zero_mul]
      have heq0 : (fun ω ↦ (0 : ℝ) * rem ε ω) = fun ω ↦ rem ε ω + (-rem ε ω) := by ext ω; ring
      have htri := hnorm_add (rem ε) (fun ω ↦ -rem ε ω) hε_b (hPInf_neg hε_b)
      rw [← heq0, h0, hnorm_neg] at htri
      linarith
    rw [Real.norm_of_nonneg hnn_rem, Real.norm_eq_abs, abs_sq]
    calc normCoeff (rem ε) ≤ K * pInfNorm μ p (rem ε) := hK_le _ hε_b
      _ ≤ K * (δ / (K + 1) * ε ^ 2) := mul_le_mul_of_nonneg_left hε_o hK
      _ = (K / (K + 1)) * (δ * ε ^ 2) := by ring
      _ ≤ 1 * (δ * ε ^ 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) (mul_nonneg (le_of_lt hδ) (sq_nonneg ε))
      _ = δ * ε ^ 2 := one_mul _
  rw [Asymptotics.isLittleO_iff] at hrem_o ⊢
  intro δ hδ
  filter_upwards [hdiff_b, hrem_o hδ] with ε hε_b hε
  have hd_diff : (fun ω ↦ protocolOutput μ f TL G fam ε ω - protocolOutput μ f TR G fam ε ω) =
      fun ω ↦ ε ^ 2 * rotationCurvature μ f p A B C hnL hnR G h B_leaf ω + rem ε ω := by
    ext ω; simp only [rem]; ring
  have hscale : ε ^ 2 * normCoeff (rotationCurvature μ f p A B C hnL hnR G h B_leaf) =
      normCoeff (fun ω ↦ ε ^ 2 * rotationCurvature μ f p A B C hnL hnR G h B_leaf ω) := by
    rw [hnorm_smul, abs_sq]
  have hrev := hnorm_rev (fun ω ↦ ε ^ 2 * rotationCurvature μ f p A B C hnL hnR G h B_leaf ω)
    (rem ε) (hcurv_bdd.smul hp (ε ^ 2)) hε_b
  rw [← hd_diff, ← hd_eq, ← hscale] at hrev
  rw [Real.norm_eq_abs] at hε ⊢
  calc |d (protocolOutput μ f TL G fam ε) (protocolOutput μ f TR G fam ε) -
        ε ^ 2 * normCoeff (rotationCurvature μ f p A B C hnL hnR G h B_leaf)|
      ≤ normCoeff (rem ε) := hrev
    _ ≤ |normCoeff (rem ε)| := le_abs_self _
    _ ≤ δ * |ε ^ 2| := hε

end

end Papers.arxiv_2608_01420
