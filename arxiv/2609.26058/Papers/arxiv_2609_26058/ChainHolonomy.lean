module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.PolygonCriterion
public import Papers.arxiv_2609_26058.SideAssignment
public import Papers.arxiv_2609_26058.ProjectiveHolonomy
public import Papers.arxiv_2609_26058.ChainGeometry
public import Papers.arxiv_2609_26058.ChainStrictHolonomy
public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import PaperLib.Geometry.Polygon.Convex.FanDissection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local Chain Deformation and Holonomy Defect (`lem:chain-holonomy`)

Formalization of Lemma `lem:chain-holonomy` and the holonomy defect formula `eq:holonomy-defect`
from Section 3.2 of *A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* **Deformation trajectories & signed distance**: `chainTraj`, `chainTraj_zero_idx`,
  `chainTraj_last_idx`, `chainSignedDist`, `chainSignedDist_def`.
* **Local deformation (`lem:chain-holonomy`)**: `chain_holonomy`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

open scoped ComplexConjugate Pointwise RealInnerProductSpace
open Matrix Set

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Local Deformation, Trajectories, and Holonomy Defect (`lem:chain-holonomy`) -/

section LocalDeformation

private lemma chainTarget_mem_chainTargetLine {ℓ : ℕ} (C : Fin (ℓ + 2) → ℂ) (t : ℝ) :
    chainTarget C t ∈ chainTargetLine C := by
  rw [chainTarget_def, chainTargetLine_def]
  exact AffineMap.lineMap_mem t (right_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _)

private noncomputable def chainProjTraj {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (S : projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C))
    (i : Fin (ℓ + 2)) (t : ℝ) : Fin 3 → ℝ :=
  if hi : 1 ≤ i.1 ∧ i.1 ≤ ℓ then
    (chainProjTo hℓ hN hpoly k₀ hε hC hL i.1 hi.1 hi.2
      (S.symm ⟨homogLift (chainTarget C t),
        (mem_projLine_homogLift_iff (finrank_chainTargetLine hℓ hN hpoly k₀ hε hC) _).mp
          (chainTarget_mem_chainTargetLine C t)⟩)).1
  else homogLift (chainVertex poly k₀ ε i)

/-- The smooth projective deformation trajectory `X_i(t)` along the chain, fixing `X_0` and
`X_{ℓ+1}` and propagating `X_1(t) = S⁻¹(Y(t))` through `C_2, ..., C_ℓ` onto `L_2, ..., L_ℓ`. -/
noncomputable def chainTraj {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (S : projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C))
    (i : Fin (ℓ + 2)) (t : ℝ) : ℂ :=
  fromHomogProj (chainProjTraj hℓ hN hpoly k₀ hε hC hL S i t)

/-- Definitional unfolding of `chainTraj` at the fixed endpoint `i = 0`. -/
theorem chainTraj_zero_idx {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (S : projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C))
    (t : ℝ) :
    chainTraj hℓ hN hpoly k₀ hε hC hL S ⟨0, by omega⟩ t =
      chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2)) := by
  simp [chainTraj, chainProjTraj]

/-- Simp-normal form of `chainTraj` at index `0`. -/
@[simp]
theorem chainTraj_zero {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (S : projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C))
    (t : ℝ) :
    chainTraj hℓ hN hpoly k₀ hε hC hL S 0 t =
      chainVertex poly k₀ ε (0 : Fin (ℓ + 2)) := by
  simpa using chainTraj_zero_idx hℓ hN hpoly k₀ hε hC hL S t

/-- Definitional unfolding of `chainTraj` at the fixed endpoint `i = ℓ + 1`. -/
@[simp]
theorem chainTraj_last_idx {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (S : projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C))
    (t : ℝ) :
    chainTraj hℓ hN hpoly k₀ hε hC hL S ⟨ℓ + 1, by omega⟩ t =
      chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) := by
  simp [chainTraj, chainProjTraj]

/-- The signed Euclidean distance `𝒟(t)` of `Y(t)` from the moving final line
`aff(X_ℓ(t), X_{ℓ+1})`, positive on the inward side containing `X_0`. -/
noncomputable def chainSignedDist {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (S : projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C))
    (t : ℝ) : ℝ :=
  (ε : ℝ) * Complex.orientation.areaForm
    (chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) -
      chainTraj hℓ hN hpoly k₀ hε hC hL S ⟨ℓ, by omega⟩ t)
    (chainTarget C t - chainTraj hℓ hN hpoly k₀ hε hC hL S ⟨ℓ, by omega⟩ t) /
    ‖chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) -
      chainTraj hℓ hN hpoly k₀ hε hC hL S ⟨ℓ, by omega⟩ t‖

/-- Definitional unfolding of `chainSignedDist`. -/
theorem chainSignedDist_def {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (S : projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C))
    (t : ℝ) :
    chainSignedDist hℓ hN hpoly k₀ hε hC hL S t =
      (ε : ℝ) * Complex.orientation.areaForm
        (chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) -
          chainTraj hℓ hN hpoly k₀ hε hC hL S ⟨ℓ, by omega⟩ t)
        (chainTarget C t - chainTraj hℓ hN hpoly k₀ hε hC hL S ⟨ℓ, by omega⟩ t) /
        ‖chainVertex poly k₀ ε (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)) -
          chainTraj hℓ hN hpoly k₀ hε hC hL S ⟨ℓ, by omega⟩ t‖ := by
  simp only [chainSignedDist]

private lemma isFiniteProjPoint_symm {A B : AffineSubspace ℝ ℂ}
    (S : projLine A ≃ₗ[ℝ] projLine B) {x y : ℂ} (hx : homogLift x ∈ projLine A)
    (hy : homogLift y ∈ projLine B) (hS : IsFiniteProjPoint (S ⟨homogLift x, hx⟩) y) :
    IsFiniteProjPoint (S.symm ⟨homogLift y, hy⟩) x := by
  rcases hS with ⟨_, c, hc, heq⟩
  have hsub : S ⟨homogLift x, hx⟩ = c • (⟨homogLift y, hy⟩ : projLine B) :=
    Subtype.ext (by simp [heq])
  have hinv : S.symm ⟨homogLift y, hy⟩ = c⁻¹ • (⟨homogLift x, hx⟩ : projLine A) := by
    have := congrArg S.symm hsub
    rw [S.symm_apply_apply, map_smul] at this
    calc S.symm ⟨homogLift y, hy⟩ = c⁻¹ • (c • S.symm ⟨homogLift y, hy⟩) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • ⟨homogLift x, hx⟩ := by rw [← this]
  rw [hinv, isFiniteProjPoint_smul (inv_ne_zero hc)]
  exact isFiniteProjPoint_homogLift x hx

private lemma chainProjTraj_affine {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε ⟨i.1 - 1, by omega⟩) (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (S : projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C))
    (i : Fin (ℓ + 2)) (t : ℝ) :
    chainProjTraj hℓ hN hpoly k₀ hε hC hL S i t =
      (1 - t) • chainProjTraj hℓ hN hpoly k₀ hε hC hL S i 0 +
      t • chainProjTraj hℓ hN hpoly k₀ hε hC hL S i 1 := by
  dsimp [chainProjTraj]
  split_ifs with hi
  · let hK := finrank_chainTargetLine hℓ hN hpoly k₀ hε hC
    let y0 : projLine (chainTargetLine C) :=
      ⟨homogLift (chainTarget C 0), (mem_projLine_homogLift_iff hK _).mp
        (chainTarget_mem_chainTargetLine C 0)⟩
    let y1 : projLine (chainTargetLine C) :=
      ⟨homogLift (chainTarget C 1), (mem_projLine_homogLift_iff hK _).mp
        (chainTarget_mem_chainTargetLine C 1)⟩
    have hyt : (⟨homogLift (chainTarget C t),
        (mem_projLine_homogLift_iff hK _).mp (chainTarget_mem_chainTargetLine C t)⟩ :
        projLine (chainTargetLine C)) = (1 - t) • y0 + t • y1 := by
      apply Subtype.ext
      change homogLift (chainTarget C t) =
        (1 - t) • homogLift (chainTarget C 0) + t • homogLift (chainTarget C 1)
      simp only [chainTarget_def, homogLift_lineMap]; module
    rw [hyt, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    rfl
  · ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma contDiffAt_fromHomogProj_affine (A B : Fin 3 → ℝ) (hA2 : A 2 ≠ 0) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ fromHomogProj ((1 - t) • A + t • B)) 0 := by
  have hlin : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun t : ℝ ↦ ((1 - t) • A + t • B) k) 0 := fun k ↦ by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 - t) * A k + t * B k) 0 :=
      ((contDiffAt_const.sub contDiffAt_id).mul contDiffAt_const).add
        (contDiffAt_id.mul contDiffAt_const)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
  have hden0 : ((1 - (0 : ℝ)) • A + (0 : ℝ) • B) 2 ≠ 0 := by simpa using hA2
  have hre : ContDiffAt ℝ 2 (fun t : ℝ ↦ ((1 - t) • A + t • B) 0 / ((1 - t) • A + t • B) 2) 0 :=
    (hlin 0).div (hlin 2) hden0
  have him : ContDiffAt ℝ 2 (fun t : ℝ ↦ ((1 - t) • A + t • B) 1 / ((1 - t) • A + t • B) 2) 0 :=
    (hlin 1).div (hlin 2) hden0
  have hfun : (fun t : ℝ ↦ fromHomogProj ((1 - t) • A + t • B)) =
      fun t : ℝ ↦ ((((1 - t) • A + t • B) 0 / ((1 - t) • A + t • B) 2 : ℝ) : ℂ) +
        ((((1 - t) • A + t • B) 1 / ((1 - t) • A + t • B) 2 : ℝ) : ℂ) * Complex.I := by
    funext t
    rw [fromHomogProj_def]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [hfun]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hre).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp 0 him).mul contDiffAt_const)

private lemma eventually_mem_openSegment_of_continuous {A B : ℝ → ℂ} {c : ℂ}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0) (hAB0 : A 0 ≠ B 0)
    (hc0 : c ∈ openSegment ℝ (A 0) (B 0))
    (hcol : ∀ᶠ t in nhds (0 : ℝ), c ∈ affineSpan ℝ ({A t, B t} : Set ℂ)) :
    ∀ᶠ t in nhds (0 : ℝ), c ∈ openSegment ℝ (A t) (B t) := by
  let s : ℝ → ℝ := fun t ↦ ⟪c - A t, B t - A t⟫ / ‖B t - A t‖ ^ 2
  have hBA_ne : B 0 - A 0 ≠ 0 := sub_ne_zero.mpr hAB0.symm
  have hnorm_pos : 0 < ‖B 0 - A 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hBA_ne)
  have hs_cont : ContinuousAt s 0 :=
    ((continuousAt_const.sub hA).inner (hB.sub hA)).div
      (((hB.sub hA).norm).pow 2) hnorm_pos.ne'
  obtain ⟨u₀, v₀, hu₀, hv₀, huv₀, hc_eq⟩ := hc0
  have hs0 : s 0 = v₀ := by
    change ⟪c - A 0, B 0 - A 0⟫ / ‖B 0 - A 0‖ ^ 2 = v₀
    have hdiff : c - A 0 = v₀ • (B 0 - A 0) := by
      rw [← hc_eq]
      calc u₀ • A 0 + v₀ • B 0 - A 0 = u₀ • A 0 + v₀ • B 0 - (u₀ + v₀) • A 0 := by
            rw [huv₀, one_smul]
        _ = v₀ • (B 0 - A 0) := by module
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ hnorm_pos.ne']
  have hs_Ioo : ∀ᶠ t in nhds (0 : ℝ), s t ∈ Set.Ioo (0 : ℝ) 1 :=
    hs_cont.eventually (isOpen_Ioo.mem_nhds ⟨by rw [hs0]; exact hv₀, by rw [hs0]; linarith⟩)
  have hne_ev : ∀ᶠ t in nhds (0 : ℝ), B t - A t ≠ 0 :=
    (hB.sub hA).eventually_ne hBA_ne
  filter_upwards [hcol, hs_Ioo, hne_ev] with t ht_col ht_Ioo ht_ne
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ht_col
  have hr_eq : r = s t := by
    change r = ⟪c - A t, B t - A t⟫ / ‖B t - A t‖ ^ 2
    have hdiff : c - A t = r • (B t - A t) := by
      rw [← hr, AffineMap.lineMap_apply_module]; module
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr ht_ne)).ne']
  rw [← hr, hr_eq, AffineMap.lineMap_apply_module]
  exact ⟨1 - s t, s t, sub_pos.mpr ht_Ioo.2, ht_Ioo.1, by ring, rfl⟩

private lemma holonomy_defect_derivs {Γ : ℝ → ℝ} {a b : ℝ} (hΓ : ContDiffAt ℝ 2 Γ 0)
    (hΓ0 : 0 < Γ 0) (ha : a ≠ 0) (h1b : 1 + b ≠ 0) (hpos : 0 < a / (1 + b))
    (hlt1 : a / (1 + b) < 1) {𝒟 : ℝ → ℝ}
    (h𝒟 : 𝒟 =ᶠ[nhds (0 : ℝ)] fun t ↦ Γ t * (t - (a * t) / (1 + b * t))) :
    𝒟 0 = 0 ∧ ContDiffAt ℝ 2 𝒟 0 ∧
    (deriv 𝒟 0 ≠ 0 ∨ (deriv 𝒟 0 = 0 ∧ 0 < deriv^[2] 𝒟 0)) := by
  let g : ℝ → ℝ := fun t ↦ ((1 - a) * t + b * t ^ 2) / (1 + b * t)
  have hg_eq : (fun t : ℝ ↦ t - (a * t) / (1 + b * t)) =ᶠ[nhds (0 : ℝ)] g := by
    have hden : ∀ᶠ t in nhds (0 : ℝ), 1 + b * t ≠ 0 :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne
        (by norm_num)
    filter_upwards [hden] with t ht
    dsimp [g]; rw [eq_div_iff ht, sub_mul, div_mul_cancel₀ _ ht]; ring
  have h𝒟_eq : 𝒟 =ᶠ[nhds (0 : ℝ)] fun t ↦ Γ t * g t :=
    h𝒟.trans ((Filter.EventuallyEq.refl _ Γ).fun_mul hg_eq)
  have hg_cd : ContDiffAt ℝ 2 g 0 :=
    ((contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.mul (contDiffAt_id.pow 2))).div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (by norm_num)
  have h𝒟_cd : ContDiffAt ℝ 2 𝒟 0 := (hΓ.mul hg_cd).congr_of_eventuallyEq h𝒟_eq
  have h𝒟0 : 𝒟 0 = 0 := by
    rw [h𝒟_eq.eq_of_nhds]; simp [g]
  have hg0 : g 0 = 0 := by simp [g]
  have hdg0 : HasDerivAt g (1 - a) 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ (1 - a) * t + b * t ^ 2)
        ((1 - a) * 1 + b * (2 * 0 ^ 1)) 0 :=
      ((hasDerivAt_id 0).const_mul (1 - a)).fun_add ((hasDerivAt_pow 2 0).const_mul b)
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + b * t) (0 + b * 1) 0 :=
      (hasDerivAt_const 0 1).fun_add ((hasDerivAt_id 0).const_mul b)
    have hq := hnum.fun_div hden (by norm_num)
    simpa [g] using hq
  have hΓ_diff : DifferentiableAt ℝ Γ 0 := hΓ.differentiableAt (by norm_num)
  have hd𝒟0 : deriv 𝒟 0 = Γ 0 * (1 - a) := by
    rw [h𝒟_eq.deriv_eq]
    have hprod := (hΓ_diff.hasDerivAt).fun_mul hdg0
    rw [hprod.deriv, hg0, mul_zero, zero_add]
  refine ⟨h𝒟0, h𝒟_cd, ?_⟩
  by_cases ha1 : a = 1
  · right
    refine ⟨by rw [hd𝒟0, ha1, sub_self, mul_zero], ?_⟩
    subst ha1
    have h1b_pos : 0 < 1 + b := by
      rcases lt_or_gt_of_ne h1b with hlt | hgt
      · exfalso; have := div_neg_of_pos_of_neg zero_lt_one hlt; linarith
      · exact hgt
    have hb_pos : 0 < b := by
      have := (div_lt_one h1b_pos).mp hlt1; linarith
    have hden_ev : ∀ᶠ t in nhds (0 : ℝ), 1 + b * t ≠ 0 :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne
        (by norm_num)
    have hΓ_ev : ∀ᶠ t in nhds (0 : ℝ), ContDiffAt ℝ 2 Γ t :=
      hΓ.eventually (by decide)
    let dg : ℝ → ℝ := fun t ↦ (2 * b * t + b ^ 2 * t ^ 2) / (1 + b * t) ^ 2
    have hdg_ev : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt g (dg t) t := by
      filter_upwards [hden_ev] with t ht
      have hnum : HasDerivAt (fun x : ℝ ↦ (1 - 1) * x + b * x ^ 2) (b * (2 * t ^ 1)) t := by
        have h1 := (hasDerivAt_pow 2 t).const_mul b
        simpa using h1
      have hden : HasDerivAt (fun x : ℝ ↦ 1 + b * x) b t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul b)
      have hq := hnum.fun_div hden ht
      have hval : (b * (2 * t ^ 1) * (1 + b * t) - ((1 - 1) * t + b * t ^ 2) * b) /
          (1 + b * t) ^ 2 = dg t := by dsimp [dg]; ring
      rwa [hval] at hq
    have hd𝒟_ev : deriv 𝒟 =ᶠ[nhds (0 : ℝ)] fun t ↦ deriv Γ t * g t + Γ t * dg t := by
      have h1 : deriv 𝒟 =ᶠ[nhds (0 : ℝ)] deriv (fun t ↦ Γ t * g t) := h𝒟_eq.deriv
      filter_upwards [h1, hΓ_ev, hdg_ev] with t ht1 htΓ htg
      rw [ht1, ((htΓ.differentiableAt (by norm_num)).hasDerivAt.fun_mul htg).deriv]
    have hdΓ_diff : DifferentiableAt ℝ (deriv Γ) 0 := by
      have hcd1 : ContDiffAt ℝ 1 (deriv Γ) 0 := hΓ.derivWithin (by norm_num)
      exact hcd1.differentiableAt (by norm_num)
    have hdg_hasDeriv0 : HasDerivAt dg (2 * b) 0 := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * b * t + b ^ 2 * t ^ 2)
          (2 * b * 1 + b ^ 2 * (2 * 0 ^ 1)) 0 :=
        ((hasDerivAt_id 0).const_mul (2 * b)).fun_add ((hasDerivAt_pow 2 0).const_mul (b ^ 2))
      have hden : HasDerivAt (fun t : ℝ ↦ (1 + b * t) ^ 2)
          (2 * (1 + b * 0) ^ 1 * (0 + b * 1)) 0 := by
        have hbase : HasDerivAt (fun t : ℝ ↦ 1 + b * t) (0 + b * 1) 0 :=
          (hasDerivAt_const 0 (1 : ℝ)).fun_add ((hasDerivAt_id 0).const_mul b)
        exact hbase.pow 2
      have hq := hnum.fun_div hden (by norm_num)
      simpa [dg] using hq
    have hd2 : deriv^[2] 𝒟 0 = 2 * Γ 0 * b := by
      change deriv (deriv 𝒟) 0 = 2 * Γ 0 * b
      rw [hd𝒟_ev.deriv_eq]
      have ht1 := (hdΓ_diff.hasDerivAt).fun_mul hdg0
      have ht2 := (hΓ_diff.hasDerivAt).fun_mul hdg_hasDeriv0
      have hsum := ht1.fun_add ht2
      rw [hsum.deriv, hg0]
      simp [dg]; ring
    rw [hd2]; positivity
  · left
    rw [hd𝒟0]
    exact mul_ne_zero hΓ0.ne' (sub_ne_zero.mpr (Ne.symm ha1))

/-- **Lemma `lem:chain-holonomy`**: local projective deformation of a polygon chain of length
`ℓ ≥ 2` (`ℓ + 2 ≤ N`) driven by a projectivity `S : projLine Λ₁ ≃ₗ[ℝ] projLine K` mapping
`X₁ ↦ C_{ℓ+1}` and `X₀ ↦ C_ℓ`. Exposes the smooth trajectory `X_t := chainTraj`, fractional-linear
holonomy `u(t) = a t / (1 + b t)`, signed distance `𝒟 := chainSignedDist` satisfying
`𝒟'(0) ≠ 0 ∨ (𝒟'(0) = 0 ∧ 𝒟''(0) > 0)` (`eq:holonomy-defect`), and arbitrarily small nonzero `t`
moving `Y(t)` strictly inward of the moving final line while preserving all chain incidences. -/
theorem chain_holonomy {N ℓ : ℕ} [NeZero N] (hℓ : 2 ≤ ℓ) (hN : ℓ + 2 ≤ N)
    {poly : Polygon ℂ N} (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (k₀ : Fin N)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {C : Fin (ℓ + 2) → ℂ}
    (hC : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 →
      C i ∈ openSegment ℝ (chainVertex poly k₀ ε (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 2)))
        (chainVertex poly k₀ ε i))
    {L : Fin (ℓ + 2) → AffineSubspace ℝ ℂ}
    (hL : ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
      IsExposingLine (poly.hull ℝ) (L i) (chainVertex poly k₀ ε i))
    (S : projLine (chainLambda poly k₀ ε ℓ) ≃ₗ[ℝ] projLine (chainTargetLine C))
    (hX1 : homogLift (chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2))) ∈
      projLine (chainLambda poly k₀ ε ℓ))
    (hX0 : homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))) ∈
      projLine (chainLambda poly k₀ ε ℓ))
    (hS1 : IsFiniteProjPoint
      (S ⟨homogLift (chainVertex poly k₀ ε (⟨1, by omega⟩ : Fin (ℓ + 2))), hX1⟩)
      (C ⟨ℓ + 1, by omega⟩))
    (hS0 : IsFiniteProjPoint
      (S ⟨homogLift (chainVertex poly k₀ ε (⟨0, by omega⟩ : Fin (ℓ + 2))), hX0⟩)
      (C ⟨ℓ, by omega⟩)) :
    let X := chainVertex poly k₀ ε (ℓ := ℓ)
    let X_t := chainTraj hℓ hN hpoly k₀ hε hC hL S
    let 𝒟 := chainSignedDist hℓ hN hpoly k₀ hε hC hL S
    (∀ i : Fin (ℓ + 2), X_t i 0 = X i) ∧
    (∀ t : ℝ, X_t ⟨0, by omega⟩ t = X ⟨0, by omega⟩ ∧
      X_t ⟨ℓ + 1, by omega⟩ t = X ⟨ℓ + 1, by omega⟩) ∧
    (∀ i : Fin (ℓ + 2), ContinuousAt (X_t i) 0 ∧ ContDiffAt ℝ 2 (X_t i) 0) ∧
    (∃ a b : ℝ, a ≠ 0 ∧ 1 + b ≠ 0 ∧ 0 < a / (1 + b) ∧ a / (1 + b) < 1 ∧
      ∀ᶠ t in nhds (0 : ℝ),
        let u := (a * t) / (1 + b * t)
        X_t ⟨1, by omega⟩ t ∈ chainLambda poly k₀ ε ℓ ∧
        (∀ hK : homogLift (chainTarget C t) ∈ projLine (chainTargetLine C),
          IsFiniteProjPoint (S.symm ⟨homogLift (chainTarget C t), hK⟩)
            (X_t ⟨1, by omega⟩ t)) ∧
        (∀ h1 : homogLift (X_t ⟨1, by omega⟩ t) ∈ projLine (chainLambda poly k₀ ε ℓ),
          IsFiniteProjPoint (S ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩) (chainTarget C t) ∧
          IsFiniteProjPoint (chainProj hℓ hN hpoly k₀ hε hC hL
            ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩) (chainTarget C u)) ∧
        chainTarget C u ∈ affineSpan ℝ ({X_t ⟨ℓ, by omega⟩ t, X ⟨ℓ + 1, by omega⟩} : Set ℂ) ∧
        (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
          X_t i t ∈ L i ∧
          C i ∈ openSegment ℝ (X_t ⟨i.1 - 1, by omega⟩ t) (X_t i t))) ∧
    𝒟 0 = 0 ∧
    ContDiffAt ℝ 2 𝒟 0 ∧
    (deriv 𝒟 0 ≠ 0 ∨ (deriv 𝒟 0 = 0 ∧ 0 < deriv^[2] 𝒟 0)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ t ∈ Set.Ioo (-δ) δ, t ≠ 0 ∧ 0 < 𝒟 t ∧
      0 < (ε : ℝ) * Complex.orientation.areaForm
        (X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t)
        (chainTarget C t - X_t ⟨ℓ, by omega⟩ t) ∧
      X_t ⟨1, by omega⟩ t ∈ chainLambda poly k₀ ε ℓ ∧
      (∀ hK : homogLift (chainTarget C t) ∈ projLine (chainTargetLine C),
        IsFiniteProjPoint (S.symm ⟨homogLift (chainTarget C t), hK⟩)
          (X_t ⟨1, by omega⟩ t)) ∧
      (∀ h1 : homogLift (X_t ⟨1, by omega⟩ t) ∈ projLine (chainLambda poly k₀ ε ℓ),
        IsFiniteProjPoint (S ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩) (chainTarget C t)) ∧
      ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
        X_t i t ∈ L i ∧
        C i ∈ openSegment ℝ (X_t ⟨i.1 - 1, by omega⟩ t) (X_t i t)) := by
  classical
  let X := chainVertex poly k₀ ε (ℓ := ℓ)
  let Λ₁ := chainLambda poly k₀ ε ℓ
  let K := chainTargetLine C
  let hΛ₁ : Module.finrank ℝ Λ₁.direction = 1 := finrank_chainLambda hN hpoly k₀ hε
  let hK : Module.finrank ℝ K.direction = 1 := finrank_chainTargetLine hℓ hN hpoly k₀ hε hC
  let Pproj := chainProj hℓ hN hpoly k₀ hε hC hL
  let X_t := chainTraj hℓ hN hpoly k₀ hε hC hL S
  let V_t := chainProjTraj hℓ hN hpoly k₀ hε hC hL S
  let 𝒟 := chainSignedDist hℓ hN hpoly k₀ hε hC hL S
  let Y_proj : ℝ → projLine K := fun t ↦
    ⟨homogLift (chainTarget C t),
      (mem_projLine_homogLift_iff hK _).mp (chainTarget_mem_chainTargetLine C t)⟩
  -- 1. Finite-point evaluation at t = 0
  have hS1_inv : IsFiniteProjPoint (S.symm (Y_proj 0)) (X ⟨1, by omega⟩) := by
    have hY0 : Y_proj 0 = ⟨homogLift (C ⟨ℓ + 1, by omega⟩),
        (mem_projLine_homogLift_iff hK _).mp (right_mem_affineSpan_pair ℝ _ _)⟩ :=
      Subtype.ext (by simp [Y_proj])
    rw [hY0]
    exact isFiniteProjPoint_symm S hX1 _ hS1
  have hS0_inv : IsFiniteProjPoint (S.symm (Y_proj 1)) (X ⟨0, by omega⟩) := by
    have hY1 : Y_proj 1 = ⟨homogLift (C ⟨ℓ, by omega⟩),
        (mem_projLine_homogLift_iff hK _).mp (left_mem_affineSpan_pair ℝ _ _)⟩ :=
      Subtype.ext (by simp [Y_proj])
    rw [hY1]
    exact isFiniteProjPoint_symm S hX0 _ hS0
  have hV_at0 : ∀ i : Fin (ℓ + 2), V_t i 0 2 ≠ 0 ∧ X_t i 0 = X i := by
    intro i
    dsimp only [X_t, V_t, chainTraj, chainProjTraj]
    split_ifs with hi
    · rcases hS1_inv with ⟨_, c₁, hc₁, hS1_eq⟩
      have hsub : S.symm (Y_proj 0) =
          c₁ • (⟨homogLift (X ⟨1, by omega⟩), hX1⟩ : projLine Λ₁) :=
        Subtype.ext (by simp [hS1_eq])
      have hfp : IsFiniteProjPoint (chainProjTo hℓ hN hpoly k₀ hε hC hL i.1 hi.1 hi.2
          (S.symm (Y_proj 0))) (X i) := by
        rw [hsub, map_smul, isFiniteProjPoint_smul hc₁]
        exact chainProjTo_apply_X1 hℓ hN hpoly k₀ hε hC hL i.1 hi.1 hi.2 hX1
      exact (isFiniteProjPoint_iff_fromHomogProj _ _).mp hfp
    · exact ⟨by simp, by simp [X]⟩
  have hX_at0 : ∀ i : Fin (ℓ + 2), X_t i 0 = X i := fun i ↦ (hV_at0 i).2
  -- 2. Smoothness and continuity of X_t i at 0
  have hX_smooth : ∀ i : Fin (ℓ + 2), ContinuousAt (X_t i) 0 ∧ ContDiffAt ℝ 2 (X_t i) 0 := by
    intro i
    have hfun : X_t i = fun t ↦ fromHomogProj ((1 - t) • V_t i 0 + t • V_t i 1) := by
      ext t; dsimp [X_t, V_t, chainTraj]
      rw [chainProjTraj_affine hℓ hN hpoly k₀ hε hC hL S i t]
    have hcd : ContDiffAt ℝ 2 (X_t i) 0 := by
      rw [hfun]; exact contDiffAt_fromHomogProj_affine (V_t i 0) (V_t i 1) (hV_at0 i).1
    exact ⟨hcd.continuousAt, hcd⟩
  -- 3. Strict holonomy & fractional-linear form of Pproj ∘ S⁻¹
  obtain ⟨hPi1, W, hW_open, hPi0⟩ := chain_strict_holonomy hℓ hN hpoly k₀ hε hC hL hX1 hX0
  let b₀ : ℂ := C ⟨ℓ + 1, by omega⟩
  let b₁ : ℂ := C ⟨ℓ, by omega⟩
  let w : ℂ := b₁ - b₀
  have hb₀ : b₀ ∈ K := right_mem_affineSpan_pair ℝ _ _
  have hw_mem : w ∈ K.direction :=
    AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ _ _) hb₀
  have hw_ne : w ≠ 0 := by
    intro h0
    have hnz := areaForm_targetContacts_ne_zero hℓ hN hpoly k₀ hε hC
    rw [show (C ⟨ℓ, by omega⟩ : ℂ) = C ⟨ℓ + 1, by omega⟩ from sub_eq_zero.mp h0,
      Complex.orientation.areaForm_apply_self] at hnz
    exact hnz rfl
  have hYt_eq : ∀ t : ℝ, chainTarget C t = b₀ + t • w := fun t ↦ by
    have hct : chainTarget C t = (1 - t) • b₀ + t • b₁ := by
      rw [chainTarget_def, AffineMap.lineMap_apply_module]
    rw [hct]; dsimp [w]; push_cast; ring
  obtain ⟨a', b', d', e', hdet', hfl⟩ := projEquiv_fractional_linear hK hK (S.symm.trans Pproj)
    hb₀ hw_mem hw_ne hb₀ hw_mem hw_ne
  have hfl_Y : ∀ t : ℝ, ((S.symm.trans Pproj) (Y_proj t)).1 =
      (d' * t + e') • homogLift b₀ + (a' * t + b') • homogDir w := fun t ↦ by
    obtain ⟨hτ, hτ_eq⟩ := hfl t
    have hsub : Y_proj t = ⟨homogLift (b₀ + t • w), hτ⟩ := Subtype.ext (by simp [Y_proj, hYt_eq])
    rw [hsub, hτ_eq]
  -- Evaluate at t = 0: e' ≠ 0 and b' = 0
  have hT0_fp : IsFiniteProjPoint ((S.symm.trans Pproj) (Y_proj 0)) b₀ := by
    rcases hS1_inv with ⟨_, c₁, hc₁, hS1_eq⟩
    have hsub : S.symm (Y_proj 0) =
        c₁ • (⟨homogLift (X ⟨1, by omega⟩), hX1⟩ : projLine Λ₁) :=
      Subtype.ext (by simp [hS1_eq])
    change IsFiniteProjPoint (Pproj (S.symm (Y_proj 0))) b₀
    rw [hsub, map_smul, isFiniteProjPoint_smul hc₁]; exact hPi1
  have he'_ne : e' ≠ 0 := by
    have h2 := hT0_fp.1
    rw [hfl_Y 0] at h2; simpa using h2
  have hlift_dir : ∀ {r s : ℝ}, r ≠ 0 →
      fromHomogProj (r • homogLift b₀ + s • homogDir w) = b₀ + (s / r) • w := fun {r s} hr ↦ by
    rw [fromHomogProj_def]
    apply Complex.ext <;>
    · simp only [Pi.add_apply, Pi.smul_apply, homogLift_zero_coord, homogLift_one_coord,
        homogLift_two_coord, homogDir_zero_coord, homogDir_one_coord, homogDir_two_coord,
        smul_eq_mul, mul_one, mul_zero, add_zero, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      field_simp [hr]
  have hb'_eq : b' = 0 := by
    have hfrom := ((isFiniteProjPoint_iff_fromHomogProj _ _).mp hT0_fp).2
    rw [hfl_Y 0] at hfrom
    have hcomb : fromHomogProj ((d' * 0 + e') • homogLift b₀ + (a' * 0 + b') • homogDir w) =
        b₀ + (b' / e') • w := by
      simpa using hlift_dir (r := d' * 0 + e') (s := a' * 0 + b') (by simpa using he'_ne)
    rw [hcomb] at hfrom
    have h0 : (b' / e') • w = 0 := by linear_combination hfrom
    exact (div_eq_zero_iff.mp ((smul_eq_zero.mp h0).resolve_right hw_ne)).resolve_right he'_ne
  let a : ℝ := a' / e'
  let b : ℝ := d' / e'
  have ha_ne : a ≠ 0 := by
    rw [hb'_eq, zero_mul, sub_zero] at hdet'
    exact div_ne_zero (left_ne_zero_of_mul hdet') he'_ne
  have hT_vec : ∀ t : ℝ, ((S.symm.trans Pproj) (Y_proj t)).1 =
      e' • ((1 + b * t) • homogLift b₀ + (a * t) • homogDir w) := fun t ↦ by
    rw [hfl_Y t, hb'_eq]
    ext j; fin_cases j <;> simp [a, b] <;> field_simp [he'_ne] <;> ring
  -- Evaluate at t = 1: 1 + b ≠ 0 and 0 < a / (1 + b) < 1
  have hT1_fp : IsFiniteProjPoint ((S.symm.trans Pproj) (Y_proj 1)) W := by
    rcases hS0_inv with ⟨_, c₀, hc₀, hS0_eq⟩
    have hsub : S.symm (Y_proj 1) =
        c₀ • (⟨homogLift (X ⟨0, by omega⟩), hX0⟩ : projLine Λ₁) :=
      Subtype.ext (by simp [hS0_eq])
    change IsFiniteProjPoint (Pproj (S.symm (Y_proj 1))) W
    rw [hsub, map_smul, isFiniteProjPoint_smul hc₀]; exact hPi0
  have h1b_ne : 1 + b ≠ 0 := by
    have h2 := hT1_fp.1
    rw [hT_vec 1] at h2
    simp only [Pi.smul_apply, Pi.add_apply, homogLift_two_coord, homogDir_two_coord, smul_eq_mul,
      mul_one, mul_zero, add_zero] at h2
    exact right_ne_zero_of_mul h2
  obtain ⟨w₁, w₂, _, hw₂, hw12, hW_eq⟩ := hW_open
  have hW_param : W = b₀ + w₂ • w := by
    rw [← hW_eq]
    have hW' : w₁ • C ⟨ℓ + 1, by omega⟩ + w₂ • C ⟨ℓ, by omega⟩ = w₁ • b₀ + w₂ • b₁ := rfl
    rw [hW', show w₁ = 1 - w₂ by linarith]; dsimp [w]; push_cast; ring
  have hab_eq_w2 : a / (1 + b) = w₂ := by
    have hfrom := ((isFiniteProjPoint_iff_fromHomogProj _ _).mp hT1_fp).2
    rw [hT_vec 1, fromHomogProj_smul he'_ne] at hfrom
    have hcomb : fromHomogProj ((1 + b * 1) • homogLift b₀ + (a * 1) • homogDir w) =
        b₀ + (a / (1 + b)) • w := by
      simpa using hlift_dir (r := 1 + b * 1) (s := a * 1) (by simpa using h1b_ne)
    rw [hcomb, hW_param] at hfrom
    have h0 : (a / (1 + b) - w₂) • w = 0 := by
      rw [sub_smul]; linear_combination hfrom
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw_ne)
  have hab_pos : 0 < a / (1 + b) := hab_eq_w2.symm ▸ hw₂
  have hab_lt1 : a / (1 + b) < 1 := by rw [hab_eq_w2]; linarith
  -- 4. Neighborhood where all V_t i t 2 ≠ 0 and 1 + b * t ≠ 0
  have hV2_ev : ∀ i : Fin (ℓ + 2), ∀ᶠ t in nhds (0 : ℝ), V_t i t 2 ≠ 0 := fun i ↦ by
    have hcont : ContinuousAt (fun t ↦ V_t i t 2) 0 := by
      have hfun : (fun t ↦ V_t i t 2) = fun t ↦ (1 - t) * V_t i 0 2 + t * V_t i 1 2 := by
        ext t; dsimp [V_t]; rw [chainProjTraj_affine hℓ hN hpoly k₀ hε hC hL S i t]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfun]
      exact ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).add
        (continuousAt_id.mul continuousAt_const)
    exact hcont.eventually_ne (hV_at0 i).1
  have hV2_all : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin (ℓ + 2), V_t i t 2 ≠ 0 :=
    Filter.eventually_all.mpr hV2_ev
  have h1bt_ev : ∀ᶠ t in nhds (0 : ℝ), 1 + b * t ≠ 0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (by norm_num)
  have hne_all : ∀ᶠ t in nhds (0 : ℝ),
      ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → X_t ⟨i.1 - 1, by omega⟩ t ≠ X_t i t := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : 2 ≤ i.1
    · have hne0 : X_t ⟨i.1 - 1, by omega⟩ 0 ≠ X_t i 0 := by
        rw [hX_at0, hX_at0]
        intro heq; have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε heq)
        dsimp at this; omega
      have hev := ((hX_smooth ⟨i.1 - 1, by omega⟩).1.sub (hX_smooth i).1).eventually_ne
        (sub_ne_zero.mpr hne0)
      filter_upwards [hev] with t ht _
      exact sub_ne_zero.mp ht
    · exact Filter.Eventually.of_forall fun _ h ↦ (hi h).elim
  -- Local collinearities and open-segment preservation
  have hlocal_geom : ∀ᶠ t in nhds (0 : ℝ),
      let u := (a * t) / (1 + b * t)
      X_t ⟨1, by omega⟩ t ∈ Λ₁ ∧
      (∀ hK' : homogLift (chainTarget C t) ∈ projLine K,
        IsFiniteProjPoint (S.symm ⟨homogLift (chainTarget C t), hK'⟩)
          (X_t ⟨1, by omega⟩ t)) ∧
      (∀ h1 : homogLift (X_t ⟨1, by omega⟩ t) ∈ projLine Λ₁,
        IsFiniteProjPoint (S ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩) (chainTarget C t) ∧
        IsFiniteProjPoint (Pproj ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩) (chainTarget C u)) ∧
      chainTarget C u ∈ affineSpan ℝ ({X_t ⟨ℓ, by omega⟩ t, X ⟨ℓ + 1, by omega⟩} : Set ℂ) ∧
      (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
        X_t i t ∈ L i ∧
        C i ∈ affineSpan ℝ ({X_t ⟨i.1 - 1, by omega⟩ t, X_t i t} : Set ℂ)) := by
    filter_upwards [hV2_all, h1bt_ev, hne_all] with t htV ht1b htne
    have hfp_m : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ ℓ),
        IsFiniteProjPoint (chainProjTo hℓ hN hpoly k₀ hε hC hL m hm1 hm (S.symm (Y_proj t)))
          (X_t ⟨m, by omega⟩ t) := fun m hm1 hm ↦ by
      rw [isFiniteProjPoint_iff_fromHomogProj]
      have hVeq : (chainProjTo hℓ hN hpoly k₀ hε hC hL m hm1 hm (S.symm (Y_proj t))).1 =
          V_t ⟨m, by omega⟩ t := by
        dsimp only [V_t, chainProjTraj]
        split_ifs with h
        · rfl
        · exact (h ⟨hm1, hm⟩).elim
      rw [hVeq]; exact ⟨htV ⟨m, by omega⟩, rfl⟩
    have hfp1 : IsFiniteProjPoint (S.symm (Y_proj t)) (X_t ⟨1, by omega⟩ t) :=
      (isFiniteProjPoint_congr_coe
        (chainProjTo_one_coe hℓ hN hpoly k₀ hε hC hL (by omega) _)).mp
        (hfp_m 1 le_rfl (by omega))
    have hX1_mem : X_t ⟨1, by omega⟩ t ∈ Λ₁ := hfp1.mem_line hΛ₁
    have hTu_fp : IsFiniteProjPoint ((S.symm.trans Pproj) (Y_proj t))
        (chainTarget C ((a * t) / (1 + b * t))) := by
      have hvec : ((S.symm.trans Pproj) (Y_proj t)).1 =
          (e' * (1 + b * t)) • homogLift (chainTarget C ((a * t) / (1 + b * t))) := by
        rw [hT_vec t, hYt_eq, homogLift_add_smul]
        ext j; fin_cases j <;> simp <;> field_simp [ht1b]
      have hc_ne : e' * (1 + b * t) ≠ 0 := mul_ne_zero he'_ne ht1b
      exact ⟨by rw [hvec]; simp [hc_ne], e' * (1 + b * t), hc_ne, hvec⟩
    have hcol_end : chainTarget C ((a * t) / (1 + b * t)) ∈
        affineSpan ℝ ({X_t ⟨ℓ, by omega⟩ t, X ⟨ℓ + 1, by omega⟩} : Set ℂ) := by
      have hcol := projMap_collinear_of_isFiniteProjPoint
        (finrank_chainLineAt hN hpoly k₀ hε hL ℓ le_rfl) hK
        (by
          rw [chainLineAt_of_two_le _ _ _ _ hℓ]
          exact chainEnd_not_mem_exposingLine hℓ hN hpoly k₀ hε hL)
        (chainEnd_not_mem_chainTargetLine hℓ hN hpoly k₀ hε hC)
        (hfp_m ℓ (by omega) le_rfl) hTu_fp
      rwa [Set.pair_comm] at hcol
    refine ⟨hX1_mem, fun hK' ↦ hfp1, fun h1 ↦ ?_, hcol_end, fun i hi2 hiℓ ↦ ?_⟩
    · rcases hfp1 with ⟨_, c₁, hc₁, hS_eq⟩
      have hsub : S.symm (Y_proj t) =
          c₁ • (⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩ : projLine Λ₁) :=
        Subtype.ext (by simp [hS_eq])
      have hS_fwd : S ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩ = c₁⁻¹ • Y_proj t := by
        have := congrArg S hsub; rw [S.apply_symm_apply, map_smul] at this
        calc S ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩
            = c₁⁻¹ • (c₁ • S ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩) := by
              rw [smul_smul, inv_mul_cancel₀ hc₁, one_smul]
          _ = c₁⁻¹ • Y_proj t := by rw [← this]
      have hPi_fwd : Pproj ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩ =
          c₁⁻¹ • ((S.symm.trans Pproj) (Y_proj t)) := by
        change Pproj _ = c₁⁻¹ • Pproj (S.symm (Y_proj t))
        rw [hsub, map_smul, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
      exact ⟨by
          rw [hS_fwd, isFiniteProjPoint_smul (inv_ne_zero hc₁)]
          exact isFiniteProjPoint_homogLift _ _,
        by rw [hPi_fwd, isFiniteProjPoint_smul (inv_ne_zero hc₁)]; exact hTu_fp⟩
    · have hfpi := hfp_m i.1 (by omega) hiℓ
      have hXi_L : X_t i t ∈ L i := by
        have hm := hfpi.mem_line (finrank_chainLineAt hN hpoly k₀ hε hL i.1 hiℓ)
        rw [chainLineAt_of_two_le _ _ _ _ hi2] at hm
        exact hm
      have hCi_col : C i ∈ affineSpan ℝ ({X_t ⟨i.1 - 1, by omega⟩ t, X_t i t} : Set ℂ) := by
        obtain ⟨m', hm'⟩ : ∃ m', i.1 = m' + 2 := ⟨i.1 - 2, by omega⟩
        have hfpm1 := hfp_m (m' + 1) (by omega) (by omega)
        have hfpm2 : IsFiniteProjPoint
            (projMap (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 1) (by omega))
              (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 2) (by omega))
              (C ⟨m' + 2, by omega⟩)
              (contact_not_mem_chainLineAt_prev hℓ hN hpoly k₀ hε hC hL
                (m' + 1) (by omega) (by omega))
              (contact_not_mem_chainLineAt_curr hN hpoly k₀ hε hC hL
                (m' + 1) (by omega) (by omega))
              (chainProjTo hℓ hN hpoly k₀ hε hC hL (m' + 1) (by omega) (by omega)
                (S.symm (Y_proj t)))) (X_t ⟨m' + 2, by omega⟩ t) :=
          hfp_m (m' + 2) (by omega) (by omega)
        have hcol := projMap_collinear_of_isFiniteProjPoint
          (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 1) (by omega))
          (finrank_chainLineAt hN hpoly k₀ hε hL (m' + 2) (by omega))
          (contact_not_mem_chainLineAt_prev hℓ hN hpoly k₀ hε hC hL
            (m' + 1) (by omega) (by omega))
          (contact_not_mem_chainLineAt_curr hN hpoly k₀ hε hC hL
            (m' + 1) (by omega) (by omega))
          hfpm1 hfpm2
        have hXi_eq : (⟨m' + 2, by omega⟩ : Fin (ℓ + 2)) = i := Fin.ext hm'.symm
        have hXim1_eq : (⟨m' + 1, by omega⟩ : Fin (ℓ + 2)) = ⟨i.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hXi_eq, hXim1_eq] at hcol
        obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hcol
        have hs_ne1 : s ≠ 1 := by
          rintro rfl; simp only [AffineMap.lineMap_apply_one] at hs
          exact htne i hi2 hs
        have hC_eq : C i = AffineMap.lineMap (X_t ⟨i.1 - 1, by omega⟩ t) (X_t i t)
            (1 / (1 - s)) := by
          rw [AffineMap.lineMap_apply_module, ← hs, AffineMap.lineMap_apply_module]
          have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
          have h1 : 1 - 1 / (1 - s) = -s / (1 - s) := by field_simp [hne]; ring
          have h2 : (1 / (1 - s)) * (1 - s) = 1 := by field_simp [hne]
          have h3 : -s / (1 - s) + (1 / (1 - s)) * s = 0 := by field_simp [hne]; ring
          rw [h1, smul_add, smul_smul, smul_smul]
          symm
          calc (-s / (1 - s)) • X_t ⟨i.1 - 1, by omega⟩ t +
                  (((1 / (1 - s)) * (1 - s)) • C i +
                    ((1 / (1 - s)) * s) • X_t ⟨i.1 - 1, by omega⟩ t)
              = ((1 / (1 - s)) * (1 - s)) • C i +
                  (-s / (1 - s) + (1 / (1 - s)) * s) • X_t ⟨i.1 - 1, by omega⟩ t := by module
            _ = C i := by rw [h2, h3, one_smul, zero_smul, add_zero]
        exact hC_eq ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _
      exact ⟨hXi_L, hCi_col⟩
  -- Upgrade collinearity to openSegment membership near 0
  have hopen_all : ∀ᶠ t in nhds (0 : ℝ),
      ∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
        C i ∈ openSegment ℝ (X_t ⟨i.1 - 1, by omega⟩ t) (X_t i t) := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : 2 ≤ i.1 ∧ i.1 ≤ ℓ
    · have hcol_i : ∀ᶠ t in nhds (0 : ℝ),
          C i ∈ affineSpan ℝ ({X_t ⟨i.1 - 1, by omega⟩ t, X_t i t} : Set ℂ) := by
        filter_upwards [hlocal_geom] with t ht
        exact (ht.2.2.2.2 i hi.1 hi.2).2
      have hne0 : X_t ⟨i.1 - 1, by omega⟩ 0 ≠ X_t i 0 := by
        rw [hX_at0, hX_at0]
        intro heq; have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε heq)
        dsimp at this; omega
      have hseg_i := eventually_mem_openSegment_of_continuous
        (hX_smooth ⟨i.1 - 1, by omega⟩).1 (hX_smooth i).1 hne0
        (by rw [hX_at0, hX_at0]; exact hC i hi.1) hcol_i
      filter_upwards [hseg_i] with t ht _ _
      exact ht
    · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ (hi ⟨h1, h2⟩).elim
  have hlocal_open : ∀ᶠ t in nhds (0 : ℝ),
      let u := (a * t) / (1 + b * t)
      X_t ⟨1, by omega⟩ t ∈ Λ₁ ∧
      (∀ hK' : homogLift (chainTarget C t) ∈ projLine K,
        IsFiniteProjPoint (S.symm ⟨homogLift (chainTarget C t), hK'⟩)
          (X_t ⟨1, by omega⟩ t)) ∧
      (∀ h1 : homogLift (X_t ⟨1, by omega⟩ t) ∈ projLine Λ₁,
        IsFiniteProjPoint (S ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩) (chainTarget C t) ∧
        IsFiniteProjPoint (Pproj ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩) (chainTarget C u)) ∧
      chainTarget C u ∈ affineSpan ℝ ({X_t ⟨ℓ, by omega⟩ t, X ⟨ℓ + 1, by omega⟩} : Set ℂ) ∧
      (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
        X_t i t ∈ L i ∧
        C i ∈ openSegment ℝ (X_t ⟨i.1 - 1, by omega⟩ t) (X_t i t)) := by
    filter_upwards [hlocal_geom, hopen_all] with t ht ho
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
      fun i hi2 hiℓ ↦ ⟨(ht.2.2.2.2 i hi2 hiℓ).1, ho i hi2 hiℓ⟩⟩
  -- 5. Factorization 𝒟(t) = Γ(t) * (t - u(t)) and holonomy defect derivatives
  let Γ : ℝ → ℝ := fun t ↦
    (ε : ℝ) * Complex.orientation.areaForm (X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t)
      (C ⟨ℓ, by omega⟩ - C ⟨ℓ + 1, by omega⟩) /
      ‖X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t‖
  have hX_end_ne : X ⟨ℓ + 1, by omega⟩ - X ⟨ℓ, by omega⟩ ≠ 0 := by
    refine sub_ne_zero.mpr fun h ↦ ?_
    have := congrArg Fin.val (chainVertex_injective hN hpoly k₀ hε h); dsimp at this; omega
  have hΓ_cd : ContDiffAt ℝ 2 Γ 0 := by
    let v : ℝ → ℂ := fun t ↦ X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t
    have hv_cd : ContDiffAt ℝ 2 v 0 := contDiffAt_const.sub (hX_smooth ⟨ℓ, by omega⟩).2
    have hv0 : v 0 ≠ 0 := by simpa [v, hX_at0] using hX_end_ne
    have hre_cd : ContDiffAt ℝ 2 (fun t ↦ (v t).re) 0 :=
      Complex.reCLM.contDiff.contDiffAt.comp 0 hv_cd
    have him_cd : ContDiffAt ℝ 2 (fun t ↦ (v t).im) 0 :=
      Complex.imCLM.contDiff.contDiffAt.comp 0 hv_cd
    have hnum_cd : ContDiffAt ℝ 2
        (fun t ↦ (ε : ℝ) * ((v t).re * w.im - (v t).im * w.re)) 0 :=
      contDiffAt_const.mul ((hre_cd.mul contDiffAt_const).sub (him_cd.mul contDiffAt_const))
    have hnormSq_pos : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 := by
      have := Complex.normSq_pos.mpr hv0
      simpa [Complex.normSq_apply, sq] using this
    have hden_cd : ContDiffAt ℝ 2 (fun t ↦ Real.sqrt ((v t).re ^ 2 + (v t).im ^ 2)) 0 :=
      (Real.contDiffAt_sqrt hnormSq_pos.ne').comp 0 ((hre_cd.pow 2).add (him_cd.pow 2))
    have hΓ_eq : Γ = fun t ↦
        (ε : ℝ) * ((v t).re * w.im - (v t).im * w.re) /
          Real.sqrt ((v t).re ^ 2 + (v t).im ^ 2) := by
      ext t; dsimp [Γ, v, w, b₀, b₁]
      rw [complex_areaForm_explicit, Complex.norm_def, Complex.normSq_apply, sq, sq]
      simp only [Complex.sub_re, Complex.sub_im]
    rw [hΓ_eq]
    exact hnum_cd.div hden_cd (Real.sqrt_pos.mpr hnormSq_pos).ne'
  have hΓ0_pos : 0 < Γ 0 := by
    dsimp [Γ]; rw [hX_at0]
    refine div_pos ?_ (norm_pos_iff.mpr hX_end_ne)
    obtain ⟨a₁, b₁, ha₁, _, hab₁, hCℓ⟩ := hC ⟨ℓ, by omega⟩ (by dsimp; omega)
    obtain ⟨a₂, b₂, _, _, hab₂, hCℓ1⟩ := hC ⟨ℓ + 1, by omega⟩ (by dsimp; omega)
    have hidx_ℓ : (⟨(⟨ℓ, by omega⟩ : Fin (ℓ + 2)).1 - 1, by omega⟩ : Fin (ℓ + 2)) =
        ⟨ℓ - 1, by omega⟩ := Fin.ext rfl
    have hidx_ℓ1 : (⟨(⟨ℓ + 1, by omega⟩ : Fin (ℓ + 2)).1 - 1, by omega⟩ : Fin (ℓ + 2)) =
        ⟨ℓ, by omega⟩ := Fin.ext rfl
    rw [hidx_ℓ] at hCℓ; rw [hidx_ℓ1] at hCℓ1
    have hsub1 : C ⟨ℓ + 1, by omega⟩ - X ⟨ℓ, by omega⟩ =
        b₂ • (X ⟨ℓ + 1, by omega⟩ - X ⟨ℓ, by omega⟩) := by
      rw [← hCℓ1]
      calc a₂ • X ⟨ℓ, by omega⟩ + b₂ • X ⟨ℓ + 1, by omega⟩ - X ⟨ℓ, by omega⟩
          = a₂ • X ⟨ℓ, by omega⟩ + b₂ • X ⟨ℓ + 1, by omega⟩ -
              (a₂ + b₂) • X ⟨ℓ, by omega⟩ := by rw [hab₂, one_smul]
        _ = _ := by module
    have hsub2 : C ⟨ℓ, by omega⟩ - X ⟨ℓ, by omega⟩ =
        a₁ • (X ⟨ℓ - 1, by omega⟩ - X ⟨ℓ, by omega⟩) := by
      rw [← hCℓ]
      calc a₁ • X ⟨ℓ - 1, by omega⟩ + b₁ • X ⟨ℓ, by omega⟩ - X ⟨ℓ, by omega⟩
          = a₁ • X ⟨ℓ - 1, by omega⟩ + b₁ • X ⟨ℓ, by omega⟩ -
              (a₁ + b₁) • X ⟨ℓ, by omega⟩ := by rw [hab₁, one_smul]
        _ = _ := by module
    have hdiff : C ⟨ℓ, by omega⟩ - C ⟨ℓ + 1, by omega⟩ =
        (C ⟨ℓ, by omega⟩ - X ⟨ℓ, by omega⟩) - (C ⟨ℓ + 1, by omega⟩ - X ⟨ℓ, by omega⟩) := by abel
    rw [hdiff, map_sub, hsub1, hsub2, map_smul, map_smul, Complex.orientation.areaForm_apply_self,
      smul_zero, sub_zero, smul_eq_mul, ← areaForm_cyclic, ← mul_assoc, mul_comm (ε : ℝ) a₁,
      mul_assoc]
    exact mul_pos ha₁ (chainVertex_areaForm_pos hN hpoly k₀ hε
      (a := ⟨ℓ - 1, by omega⟩) (b := ⟨ℓ, by omega⟩) (c := ⟨ℓ + 1, by omega⟩)
      (by rw [Fin.lt_def]; dsimp; omega) (by rw [Fin.lt_def]; dsimp; omega))
  have h𝒟_factor : 𝒟 =ᶠ[nhds (0 : ℝ)] fun t ↦ Γ t * (t - (a * t) / (1 + b * t)) := by
    filter_upwards [hlocal_geom] with t ht
    have hcol := ht.2.2.2.1
    have h0 := areaForm_eq_zero_of_mem_affineSpan_pair hcol
    dsimp [𝒟, Γ, chainSignedDist]
    have hdecomp : chainTarget C t - X_t ⟨ℓ, by omega⟩ t =
        (t - (a * t) / (1 + b * t)) • (C ⟨ℓ, by omega⟩ - C ⟨ℓ + 1, by omega⟩) +
        (chainTarget C ((a * t) / (1 + b * t)) - X_t ⟨ℓ, by omega⟩ t) := by
      let u : ℝ := (a * t) / (1 + b * t)
      let x : ℂ := X_t ⟨ℓ, by omega⟩ t
      have hw_eq : C ⟨ℓ, by omega⟩ - C ⟨ℓ + 1, by omega⟩ = w := rfl
      change chainTarget C t - x = (t - u) • (C ⟨ℓ, by omega⟩ - C ⟨ℓ + 1, by omega⟩) +
        (chainTarget C u - x)
      rw [hw_eq, hYt_eq t, hYt_eq u]; module
    rw [hdecomp, map_add, map_smul, h0, add_zero, smul_eq_mul]; ring
  obtain ⟨h𝒟0, h𝒟_cd, h𝒟_deriv⟩ := holonomy_defect_derivs hΓ_cd hΓ0_pos ha_ne h1b_ne
    hab_pos hab_lt1 h𝒟_factor
  refine ⟨hX_at0, fun t ↦ ⟨chainTraj_zero_idx hℓ hN hpoly k₀ hε hC hL S t,
    chainTraj_last_idx hℓ hN hpoly k₀ hε hC hL S t⟩,
    hX_smooth, ⟨a, b, ha_ne, h1b_ne, hab_pos, hab_lt1, hlocal_open⟩,
    h𝒟0, h𝒟_cd, h𝒟_deriv, ?_⟩
  -- 6. Small-t inward witness for every δ > 0
  intro δ hδ
  have hΓ_pos_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < Γ t :=
    hΓ_cd.continuousAt.eventually (isOpen_Ioi.mem_nhds hΓ0_pos)
  have h1bt_pos_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + b * t :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually
      (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1 + b * 0))
  have hnorm_pos_ev : ∀ᶠ t in nhds (0 : ℝ),
      0 < ‖X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t‖ := by
    have hne_ev : ∀ᶠ t in nhds (0 : ℝ), X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t ≠ 0 :=
      (continuousAt_const.sub (hX_smooth ⟨ℓ, by omega⟩).1).eventually_ne
        (by simpa [hX_at0] using hX_end_ne)
    filter_upwards [hne_ev] with t ht; exact norm_pos_iff.mpr ht
  have hall_ev : ∀ᶠ t in nhds (0 : ℝ),
      t ∈ Set.Ioo (-δ) δ ∧
      𝒟 t = Γ t * (t - (a * t) / (1 + b * t)) ∧
      0 < Γ t ∧ 0 < 1 + b * t ∧
      0 < ‖X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t‖ ∧
      X_t ⟨1, by omega⟩ t ∈ Λ₁ ∧
      (∀ hK' : homogLift (chainTarget C t) ∈ projLine K,
        IsFiniteProjPoint (S.symm ⟨homogLift (chainTarget C t), hK'⟩)
          (X_t ⟨1, by omega⟩ t)) ∧
      (∀ h1 : homogLift (X_t ⟨1, by omega⟩ t) ∈ projLine Λ₁,
        IsFiniteProjPoint (S ⟨homogLift (X_t ⟨1, by omega⟩ t), h1⟩) (chainTarget C t)) ∧
      (∀ i : Fin (ℓ + 2), 2 ≤ i.1 → i.1 ≤ ℓ →
        X_t i t ∈ L i ∧
        C i ∈ openSegment ℝ (X_t ⟨i.1 - 1, by omega⟩ t) (X_t i t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.mpr hδ, hδ⟩ : (0 : ℝ) ∈ Set.Ioo (-δ) δ),
      h𝒟_factor, hΓ_pos_ev, h1bt_pos_ev, hnorm_pos_ev, hlocal_open]
      with t htI htF htΓ ht1b htn htl
    exact ⟨htI, htF, htΓ, ht1b, htn, htl.1, htl.2.1, fun h1 ↦ (htl.2.2.1 h1).1, htl.2.2.2.2⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hall_ev
  have hpick : ∃ t : ℝ, |t| < r₀ ∧ t ≠ 0 ∧ 0 < (1 - a) * t + b * t ^ 2 := by
    rcases lt_trichotomy a 1 with hlt | ha1 | hgt
    · let t₁ : ℝ := min (r₀ / 2) ((1 - a) / (2 * (|b| + 1)))
      have ht₁_pos : 0 < t₁ := lt_min (by positivity) (div_pos (sub_pos.mpr hlt) (by positivity))
      refine ⟨t₁,
        by rw [abs_of_pos ht₁_pos]; linarith [min_le_left (r₀ / 2) ((1 - a) / (2 * (|b| + 1)))],
        ht₁_pos.ne', ?_⟩
      have hle : t₁ ≤ (1 - a) / (2 * (|b| + 1)) := min_le_right _ _
      have hbt : |b * t₁| ≤ (1 - a) / 2 := by
        rw [abs_mul, abs_of_pos ht₁_pos]
        have h1 : |b| * t₁ ≤ (|b| + 1) * t₁ := by nlinarith [abs_nonneg b]
        have h2 : (|b| + 1) * t₁ ≤ (1 - a) / 2 := by
          have := mul_le_mul_of_nonneg_left hle (show 0 ≤ |b| + 1 by positivity)
          have hsimp : (|b| + 1) * ((1 - a) / (2 * (|b| + 1))) = (1 - a) / 2 := by
            field_simp [(by positivity : |b| + 1 ≠ 0)]
          linarith
        linarith
      have hlin : 0 < 1 - a + b * t₁ := by linarith [(abs_le.mp hbt).1]
      nlinarith
    · have h1b_pos : 0 < 1 + b := by
        rcases lt_or_gt_of_ne h1b_ne with hlt | hgt
        · exfalso; have := div_neg_of_pos_of_neg zero_lt_one hlt; linarith [ha1 ▸ hab_pos]
        · exact hgt
      have hb_pos : 0 < b := by
        have := (div_lt_one h1b_pos).mp (ha1 ▸ hab_lt1); linarith
      refine ⟨r₀ / 2, by rw [abs_of_pos (by positivity)]; linarith, by positivity, ?_⟩
      simp only [ha1, sub_self, zero_mul, zero_add]; positivity
    · let t₁ : ℝ := min (r₀ / 2) ((a - 1) / (2 * (|b| + 1)))
      have ht₁_pos : 0 < t₁ := lt_min (by positivity) (div_pos (sub_pos.mpr hgt) (by positivity))
      refine ⟨-t₁,
        by rw [abs_neg, abs_of_pos ht₁_pos]
           linarith [min_le_left (r₀ / 2) ((a - 1) / (2 * (|b| + 1)))],
        neg_ne_zero.mpr ht₁_pos.ne', ?_⟩
      have hle : t₁ ≤ (a - 1) / (2 * (|b| + 1)) := min_le_right _ _
      have hbt : |b * t₁| ≤ (a - 1) / 2 := by
        rw [abs_mul, abs_of_pos ht₁_pos]
        have h1 : |b| * t₁ ≤ (|b| + 1) * t₁ := by nlinarith [abs_nonneg b]
        have h2 : (|b| + 1) * t₁ ≤ (a - 1) / 2 := by
          have := mul_le_mul_of_nonneg_left hle (show 0 ≤ |b| + 1 by positivity)
          have hsimp : (|b| + 1) * ((a - 1) / (2 * (|b| + 1))) = (a - 1) / 2 := by
            field_simp [(by positivity : |b| + 1 ≠ 0)]
          linarith
        linarith
      have hlin : 0 < (a - 1) + b * t₁ := by linarith [(abs_le.mp hbt).1]
      have heq : (1 - a) * (-t₁) + b * (-t₁) ^ 2 = t₁ * ((a - 1) + b * t₁) := by ring
      rw [heq]; exact mul_pos ht₁_pos hlin
  obtain ⟨t, ht_abs, ht_ne, ht_quad⟩ := hpick
  have ht_mem : t ∈ Metric.ball (0 : ℝ) r₀ := by simpa [Metric.mem_ball, Real.dist_eq] using ht_abs
  obtain ⟨htI, htF, htΓ, ht1b, htn, htΛ, htSinv, htS, htL⟩ := hball ht_mem
  have h𝒟_pos : 0 < 𝒟 t := by
    rw [htF]
    have hdiff : t - (a * t) / (1 + b * t) = ((1 - a) * t + b * t ^ 2) / (1 + b * t) := by
      rw [eq_div_iff ht1b.ne', sub_mul, div_mul_cancel₀ _ ht1b.ne']; ring
    rw [hdiff]
    exact mul_pos htΓ (div_pos ht_quad ht1b)
  have harea_pos : 0 < (ε : ℝ) * Complex.orientation.areaForm
      (X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t)
      (chainTarget C t - X_t ⟨ℓ, by omega⟩ t) := by
    have hdef : 𝒟 t = (ε : ℝ) * Complex.orientation.areaForm
        (X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t)
        (chainTarget C t - X_t ⟨ℓ, by omega⟩ t) /
        ‖X ⟨ℓ + 1, by omega⟩ - X_t ⟨ℓ, by omega⟩ t‖ := rfl
    rw [hdef, div_pos_iff_of_pos_right htn] at h𝒟_pos
    exact h𝒟_pos
  exact ⟨t, htI, ht_ne, h𝒟_pos, harea_pos, htΛ, htSinv, htS, htL⟩

end LocalDeformation

end Papers.arxiv_2609_26058
