module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2607_03407.FastSweepingOperators
public import Papers.arxiv_2607_03407.FastSweepingBoundary

/-!
# Lax–Friedrichs Fast Sweeping Stability, Convergence, and Alternating Schemes

Formalization of monotonicity, $L^\infty$-nonexpansiveness, and affine fixed-point invariance for
Gauss–Seidel directional Lax–Friedrichs fast sweeping operators, together with the Frobenius
stopping criterion, the Sweep Until Convergence Alternating (`SUCA-LFFS`) and Single Sweep Set
Alternating (`SSSA-LFFS`) schemes, the free-space travel-time initial guess, and a
linear-advection CFL non-vacuity witness from Jonathan Valyou, Jeremy Brandman, and Sanghyun
Lee, *Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton–Jacobi
approach* (`arXiv:2607.03407v1`,
`SpringerJournal/revision_v1_nocolor_nocomments.tex`).
All declarations depend only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_03407.lfInteriorSweep_monotone`,
  `Papers.arxiv_2607_03407.lfInteriorSweep_nonexpansive`,
  `Papers.arxiv_2607_03407.lfInteriorSweep_affine_fixed`,
  `Papers.arxiv_2607_03407.lfSweep_affine_fixed`,
  `Papers.arxiv_2607_03407.lfSweepSet_affine_fixed`: monotonicity, $L^\infty$
  nonexpansiveness, and affine fixed-point invariance across directional sweeps and full sweep
  sets.
* `Papers.arxiv_2607_03407.lffsConverged`, `Papers.arxiv_2607_03407.lffsConverged_def`,
  `Papers.arxiv_2607_03407.lffsConverged_iff`,
  `Papers.arxiv_2607_03407.lffsConverged_self`,
  `Papers.arxiv_2607_03407.lffsConverged_zero_iff`,
  `Papers.arxiv_2607_03407.lffsConverged_iff_sqrt_sum_sq_le`,
  `Papers.arxiv_2607_03407.lffsConverged_iff_sum_sq_le`,
  `Papers.arxiv_2607_03407.lffsSystemConverged`,
  `Papers.arxiv_2607_03407.lffsSystemConverged_def`,
  `Papers.arxiv_2607_03407.lffsSystemConverged_iff`,
  `Papers.arxiv_2607_03407.lffsSystemConverged_self`: Frobenius-norm stopping predicates and
  exact squared-sum characterizations.
* `Papers.arxiv_2607_03407.lfSweepUntilConverged`,
  `Papers.arxiv_2607_03407.lfSweepUntilConverged_zero`,
  `Papers.arxiv_2607_03407.lfSweepUntilConverged_one`,
  `Papers.arxiv_2607_03407.lfSweepUntilConverged_eq_of_lfSweepSet_eq`,
  `Papers.arxiv_2607_03407.sucaStep`, `Papers.arxiv_2607_03407.sucaStep_def`,
  `Papers.arxiv_2607_03407.sssaStep`, `Papers.arxiv_2607_03407.sssaStep_def`,
  `Papers.arxiv_2607_03407.sucaStep_zero`,
  `Papers.arxiv_2607_03407.sucaStep_one_eq_sssaStep`,
  `Papers.arxiv_2607_03407.sssaStep_affine_fixed`,
  `Papers.arxiv_2607_03407.sucaStep_affine_fixed`: bounded inner convergence loop, `SUCA-LFFS`
  and `SSSA-LFFS` alternating scheme steps, and coupled affine fixed-point theorems.
* `Papers.arxiv_2607_03407.lffsInitGuess`, `Papers.arxiv_2607_03407.lffsInitGuess_def`,
  `Papers.arxiv_2607_03407.lffsInitGuess_apply`,
  `Papers.arxiv_2607_03407.lffsInitGuess_nonneg`,
  `Papers.arxiv_2607_03407.lffsInitGuess_eq_zero_of_gridNode_eq`,
  `Papers.arxiv_2607_03407.lffsInitGuess_eq_zero_iff`,
  `Papers.arxiv_2607_03407.norm_sub_div_le_lffsInitGuess`,
  `Papers.arxiv_2607_03407.linearAdvection_witness`: initial travel-time guess properties and
  linear-advection CFL non-vacuity witness.

## Source correspondence

Anchored to the Lax–Friedrichs convergence criteria and alternating schemes in
`SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`):

* Single sweep stability and Frobenius threshold:
  `Papers.arxiv_2607_03407.lfInteriorSweep_monotone`,
  `Papers.arxiv_2607_03407.lfInteriorSweep_nonexpansive`,
  `Papers.arxiv_2607_03407.lfSweepSet_affine_fixed`,
  `Papers.arxiv_2607_03407.lffsConverged`,
  `Papers.arxiv_2607_03407.lffsConverged_iff_sum_sq_le`.
* Sweep Until Convergence Alternating (`SUCA-LFFS`): `lfSweepUntilConverged`,
  `Papers.arxiv_2607_03407.sucaStep`, `Papers.arxiv_2607_03407.lffsSystemConverged`,
  `Papers.arxiv_2607_03407.sucaStep_affine_fixed`.
* Single Sweep Set Alternating (`SSSA-LFFS`):
  `Papers.arxiv_2607_03407.sssaStep`, `Papers.arxiv_2607_03407.sucaStep_one_eq_sssaStep`,
  `Papers.arxiv_2607_03407.sssaStep_affine_fixed`.
* Overall initialization and linear-advection witness:
  `Papers.arxiv_2607_03407.lffsInitGuess`, `Papers.arxiv_2607_03407.linearAdvection_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03407

open scoped Matrix.Norms.Frobenius

section SingleSweepProps

variable {m₁ m₂ : ℕ} {x₀ : EuclideanSpace ℝ (Fin 2)} {dx₁ dx₂ eta₁ eta₂ : ℝ}

/-- Entrywise monotonicity of the Gauss–Seidel interior sweep
`Papers.arxiv_2607_03407.lfInteriorSweep` under positive grid steps, positive viscosities, and
coordinatewise CFL Lipschitz bounds on `H` at every interior grid node. -/
theorem lfInteriorSweep_monotone
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (heta₁ : 0 < eta₁) (heta₂ : 0 < eta₂)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (hLip₁ : ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂, ∀ p₁ p₁' p₂,
      |H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) p₁' p₂ -
          H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) p₁ p₂| ≤
        eta₁ * |p₁' - p₁|)
    (hLip₂ : ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂, ∀ p₁ p₂ p₂',
      |H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) p₁ p₂' -
          H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) p₁ p₂| ≤
        eta₂ * |p₂' - p₂|)
    (dir : SweepDir) {u v : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    (huv : ∀ r c, u r c ≤ v r c) (r : Fin (m₁ + 2)) (c : Fin (m₂ + 2)) :
    lfInteriorSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u r c ≤
      lfInteriorSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir v r c := by
  rw [lfInteriorSweep_def, lfInteriorSweep_def]
  have hfold : ∀ (l : List (Fin m₁ × Fin m₂))
      (u₀ v₀ : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ),
      (∀ r c, u₀ r c ≤ v₀ r c) →
      ∀ r c,
        (l.foldl (fun acc p ↦
          updateGridNode acc (interiorIdx p.1) (interiorIdx p.2)
            (lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H acc p.1 p.2)) u₀) r c ≤
        (l.foldl (fun acc p ↦
          updateGridNode acc (interiorIdx p.1) (interiorIdx p.2)
            (lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H acc p.1 p.2)) v₀) r c := by
    intro l
    induction l with
    | nil => intro u₀ v₀ h r c; exact h r c
    | cons p ps ih =>
      intro u₀ v₀ h; rw [List.foldl_cons, List.foldl_cons]; apply ih
      intro r' c'; simp only [updateGridNode_apply]; split_ifs
      · rw [lfInteriorNodeUpdate_apply, lfInteriorNodeUpdate_apply]
        exact lfInteriorUpdate_monotone _ hdx₁ hdx₂ heta₁ heta₂
          (hLip₁ p.1 p.2) (hLip₂ p.1 p.2) (h _ _) (h _ _) (h _ _) (h _ _)
      · exact h r' c'
  exact hfold (sweepIndices m₁ m₂ dir) u v huv r c

/-- Entrywise $L^\infty$-nonexpansiveness of the Gauss–Seidel interior sweep
`Papers.arxiv_2607_03407.lfInteriorSweep` under positive grid steps, positive viscosities, and
coordinatewise CFL Lipschitz bounds on `H` at every interior grid node. -/
theorem lfInteriorSweep_nonexpansive
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (heta₁ : 0 < eta₁) (heta₂ : 0 < eta₂)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (hLip₁ : ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂, ∀ p₁ p₁' p₂,
      |H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) p₁' p₂ -
          H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) p₁ p₂| ≤
        eta₁ * |p₁' - p₁|)
    (hLip₂ : ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂, ∀ p₁ p₂ p₂',
      |H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) p₁ p₂' -
          H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) p₁ p₂| ≤
        eta₂ * |p₂' - p₂|)
    (dir : SweepDir) {u v : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ} {M : ℝ}
    (huv : ∀ r c, |u r c - v r c| ≤ M) (r : Fin (m₁ + 2)) (c : Fin (m₂ + 2)) :
    |lfInteriorSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u r c -
        lfInteriorSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir v r c| ≤ M := by
  rw [lfInteriorSweep_def, lfInteriorSweep_def]
  have hfold : ∀ (l : List (Fin m₁ × Fin m₂))
      (u₀ v₀ : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ),
      (∀ r c, |u₀ r c - v₀ r c| ≤ M) →
      ∀ r c,
        |(l.foldl (fun acc p ↦
          updateGridNode acc (interiorIdx p.1) (interiorIdx p.2)
            (lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H acc p.1 p.2)) u₀) r c -
        (l.foldl (fun acc p ↦
          updateGridNode acc (interiorIdx p.1) (interiorIdx p.2)
            (lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H acc p.1 p.2)) v₀) r c| ≤ M := by
    intro l
    induction l with
    | nil => intro u₀ v₀ h r c; exact h r c
    | cons p ps ih =>
      intro u₀ v₀ h; rw [List.foldl_cons, List.foldl_cons]; apply ih
      intro r' c'; simp only [updateGridNode_apply]; split_ifs
      · rw [lfInteriorNodeUpdate_apply, lfInteriorNodeUpdate_apply]
        have hne := lfInteriorUpdate_nonexpansive
          (R (gridNode x₀ dx₁ dx₂ (interiorIdx p.1) (interiorIdx p.2)))
          hdx₁ hdx₂ heta₁ heta₂ (hLip₁ p.1 p.2) (hLip₂ p.1 p.2)
          (u₀ ⟨p.1.1 + 2, by omega⟩ (interiorIdx p.2))
          (u₀ ⟨p.1.1, by omega⟩ (interiorIdx p.2))
          (u₀ (interiorIdx p.1) ⟨p.2.1 + 2, by omega⟩)
          (u₀ (interiorIdx p.1) ⟨p.2.1, by omega⟩)
          (v₀ ⟨p.1.1 + 2, by omega⟩ (interiorIdx p.2))
          (v₀ ⟨p.1.1, by omega⟩ (interiorIdx p.2))
          (v₀ (interiorIdx p.1) ⟨p.2.1 + 2, by omega⟩)
          (v₀ (interiorIdx p.1) ⟨p.2.1, by omega⟩)
        exact hne.trans (max_le (max_le (h _ _) (h _ _)) (max_le (h _ _) (h _ _)))
      · exact h r' c'
  exact hfold (sweepIndices m₁ m₂ dir) u v huv r c

/-- Fixed-point invariance of `Papers.arxiv_2607_03407.lfInteriorSweep` on any affine solution
`u(x) = a * x 0 + b * x 1 + d` satisfying `H x a b = R x` at all interior grid nodes. -/
theorem lfInteriorSweep_affine_fixed
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (dir : SweepDir) {a b d : ℝ} {u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    (hu : ∀ i₁ i₂,
      u i₁ i₂ = a * gridNode x₀ dx₁ dx₂ i₁ i₂ 0 + b * gridNode x₀ dx₁ dx₂ i₁ i₂ 1 + d)
    (hPDE : ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂,
      H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) a b =
        R (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂))) :
    lfInteriorSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u = u := by
  rw [lfInteriorSweep_def]
  have hfold : ∀ l : List (Fin m₁ × Fin m₂),
      l.foldl (fun acc p ↦
        updateGridNode acc (interiorIdx p.1) (interiorIdx p.2)
          (lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H acc p.1 p.2)) u = u := by
    intro l
    induction l with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons]
      have hstep :
          updateGridNode u (interiorIdx p.1) (interiorIdx p.2)
            (lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H u p.1 p.2) = u := by
        rw [lfInteriorNodeUpdate_affine_exact hdx₁ hdx₂ hsum R H hu p.1 p.2 (hPDE p.1 p.2)]
        ext r c; simp only [updateGridNode_apply]; split_ifs with h
        · rw [h.1, h.2]
        · rfl
      rw [hstep, ih]
  exact hfold (sweepIndices m₁ m₂ dir)

/-- Fixed-point invariance of `Papers.arxiv_2607_03407.lfSweep` on affine PDE solutions when
`1 ≤ m₁` and `1 ≤ m₂`. -/
theorem lfSweep_affine_fixed (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (dir : SweepDir) {a b d : ℝ} {u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    (hu : ∀ i₁ i₂,
      u i₁ i₂ = a * gridNode x₀ dx₁ dx₂ i₁ i₂ 0 + b * gridNode x₀ dx₁ dx₂ i₁ i₂ 1 + d)
    (hPDE : ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂,
      H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) a b =
        R (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂))) :
    lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u = u := by
  rw [lfSweep_def, lfInteriorSweep_affine_fixed hdx₁ hdx₂ hsum R H dir hu hPDE]
  exact lfApplyBoundary_affine hm₁ hm₂ x₀ dx₁ dx₂ a b d hu

/-- Fixed-point invariance of a complete four-direction sweep set
`Papers.arxiv_2607_03407.lfSweepSet` on affine PDE solutions when `1 ≤ m₁` and `1 ≤ m₂`. -/
theorem lfSweepSet_affine_fixed (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    {a b d : ℝ} {u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    (hu : ∀ i₁ i₂,
      u i₁ i₂ = a * gridNode x₀ dx₁ dx₂ i₁ i₂ 0 + b * gridNode x₀ dx₁ dx₂ i₁ i₂ 1 + d)
    (hPDE : ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂,
      H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) a b =
        R (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂))) :
    lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ R H u = u := by
  rw [lfSweepSet_def]
  simp only [List.foldl_cons, List.foldl_nil,
    lfSweep_affine_fixed hm₁ hm₂ hdx₁ hdx₂ hsum R H _ hu hPDE]

end SingleSweepProps

/-! ### Frobenius Stopping Criteria and Inner Convergence Loop -/

/-- Frobenius-norm stopping criterion `‖uNext - uPrev‖ ≤ eps` for LFFS iterates. -/
def lffsConverged {m₁ m₂ : ℕ}
    (uNext uPrev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (eps : ℝ) : Prop :=
  ‖uNext - uPrev‖ ≤ eps

/-- Definitional characterization of `Papers.arxiv_2607_03407.lffsConverged`. -/
lemma lffsConverged_def {m₁ m₂ : ℕ}
    (uNext uPrev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (eps : ℝ) :
    lffsConverged uNext uPrev eps ↔ ‖uNext - uPrev‖ ≤ eps := Iff.rfl

/-- Frobenius-norm expansion for `Papers.arxiv_2607_03407.lffsConverged`. -/
@[simp, grind =]
lemma lffsConverged_iff {m₁ m₂ : ℕ}
    (uNext uPrev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (eps : ℝ) :
    lffsConverged uNext uPrev eps ↔ ‖uNext - uPrev‖ ≤ eps := Iff.rfl

/-- Any matrix is trivially converged relative to itself for every `0 ≤ eps`. -/
theorem lffsConverged_self {m₁ m₂ : ℕ}
    (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    lffsConverged u u eps := by
  rw [lffsConverged_iff, sub_self, norm_zero]; exact heps

/-- Zero-threshold Frobenius convergence characterizes equality `uNext = uPrev`. -/
theorem lffsConverged_zero_iff {m₁ m₂ : ℕ}
    (uNext uPrev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    lffsConverged uNext uPrev 0 ↔ uNext = uPrev := by
  rw [lffsConverged_iff]
  constructor
  · intro h; exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  · rintro rfl; simp

/-- Unconditional square-root characterization of `Papers.arxiv_2607_03407.lffsConverged` via
`Matrix.frobenius_norm_def`. -/
theorem lffsConverged_iff_sqrt_sum_sq_le {m₁ m₂ : ℕ}
    (uNext uPrev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (eps : ℝ) :
    lffsConverged uNext uPrev eps ↔
      Real.sqrt (∑ i : Fin (m₁ + 2), ∑ j : Fin (m₂ + 2), (uNext i j - uPrev i j) ^ 2) ≤
        eps := by
  rw [lffsConverged_iff, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum :
      (∑ i : Fin (m₁ + 2), ∑ j : Fin (m₂ + 2), ‖(uNext - uPrev) i j‖ ^ (2 : ℝ)) =
        ∑ i : Fin (m₁ + 2), ∑ j : Fin (m₂ + 2), (uNext i j - uPrev i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hsum]

/-- Exact squared-sum characterization of `Papers.arxiv_2607_03407.lffsConverged` via
`Matrix.frobenius_norm_def` for nonnegative tolerance `0 ≤ eps`. -/
theorem lffsConverged_iff_sum_sq_le {m₁ m₂ : ℕ}
    (uNext uPrev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    lffsConverged uNext uPrev eps ↔
      (∑ i : Fin (m₁ + 2), ∑ j : Fin (m₂ + 2), (uNext i j - uPrev i j) ^ 2) ≤ eps ^ 2 := by
  rw [lffsConverged_iff_sqrt_sum_sq_le]
  have hnonneg :
      0 ≤ ∑ i : Fin (m₁ + 2), ∑ j : Fin (m₂ + 2), (uNext i j - uPrev i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact Real.sqrt_le_iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨heps, h⟩⟩

/-- Coupled system stopping predicate requiring Frobenius norm discrepancy `≤ eps` simultaneously
for `u` and every ensemble reachability field `T i`. -/
def lffsSystemConverged {m₁ m₂ n : ℕ}
    (uNext uPrev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (TNext TPrev : Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (eps : ℝ) : Prop :=
  lffsConverged uNext uPrev eps ∧ ∀ i : Fin n, lffsConverged (TNext i) (TPrev i) eps

/-- Definitional characterization of `Papers.arxiv_2607_03407.lffsSystemConverged`. -/
lemma lffsSystemConverged_def {m₁ m₂ n : ℕ}
    (uNext uPrev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (TNext TPrev : Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (eps : ℝ) :
    lffsSystemConverged uNext uPrev TNext TPrev eps ↔
      lffsConverged uNext uPrev eps ∧ ∀ i : Fin n, lffsConverged (TNext i) (TPrev i) eps :=
  Iff.rfl

/-- Componentwise Frobenius-norm expansion for `Papers.arxiv_2607_03407.lffsSystemConverged`. -/
@[simp, grind =]
lemma lffsSystemConverged_iff {m₁ m₂ n : ℕ}
    (uNext uPrev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (TNext TPrev : Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (eps : ℝ) :
    lffsSystemConverged uNext uPrev TNext TPrev eps ↔
      ‖uNext - uPrev‖ ≤ eps ∧ ∀ i : Fin n, ‖TNext i - TPrev i‖ ≤ eps :=
  Iff.rfl

/-- Reflexivity of `Papers.arxiv_2607_03407.lffsSystemConverged` for `0 ≤ eps`. -/
theorem lffsSystemConverged_self {m₁ m₂ n : ℕ}
    (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (T : Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    lffsSystemConverged u u T T eps :=
  ⟨lffsConverged_self u heps, fun i ↦ lffsConverged_self (T i) heps⟩

/-- Bounded inner LFFS loop iterating `Papers.arxiv_2607_03407.lfSweepSet` up to `maxInner`
sweep sets or until `Papers.arxiv_2607_03407.lffsConverged uNext u eps` holds. -/
noncomputable def lfSweepUntilConverged {m₁ m₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ eta₁ eta₂ : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (eps : ℝ) : ℕ → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ →
    Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ
  | 0, u => u
  | k + 1, u =>
    let uNext := lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ R H u
    @ite _ (lffsConverged uNext u eps) (Classical.propDecidable _) uNext
      (lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ R H eps k uNext)

/-- Zero-iteration base case of `Papers.arxiv_2607_03407.lfSweepUntilConverged`. -/
@[simp]
lemma lfSweepUntilConverged_zero {m₁ m₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ eta₁ eta₂ : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (eps : ℝ) (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ R H eps 0 u = u := by rfl

/-- Single-iteration specialization of `Papers.arxiv_2607_03407.lfSweepUntilConverged`. -/
@[simp]
lemma lfSweepUntilConverged_one {m₁ m₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ eta₁ eta₂ : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (eps : ℝ) (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ R H eps 1 u =
      lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ R H u := by
  simp only [lfSweepUntilConverged]; split_ifs <;> rfl

/-- Fixed-point preservation under `Papers.arxiv_2607_03407.lfSweepUntilConverged` whenever `u`
is a fixed point of `Papers.arxiv_2607_03407.lfSweepSet`. -/
theorem lfSweepUntilConverged_eq_of_lfSweepSet_eq {m₁ m₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ eta₁ eta₂ : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (eps : ℝ) (k : ℕ) {u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    (hfix : lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ R H u = u) :
    lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ R H eps k u = u := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [lfSweepUntilConverged, hfix]; split_ifs <;> [rfl; exact ih]

/-! ### Alternating Schemes (`SUCA-LFFS` and `SSSA-LFFS`) -/

section AlternatingSchemes

variable {m₁ m₂ n : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ eta₁ eta₂ : ℝ)
  (R_u : EuclideanSpace ℝ (Fin 2) → ℝ)
  (H_u : (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) →
    EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
  (R_T : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ)
  (H_T : Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ →
    (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) →
    EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)

/-- One outer iteration of the Sweep Until Convergence Alternating (`SUCA-LFFS`) scheme:
inner-converges `u` (given `T`) up to `maxInner` sweep sets, then sequentially inner-converges
each ensemble field `T i` up to `maxInner` sweep sets. -/
noncomputable def sucaStep (eps : ℝ) (maxInner : ℕ)
    (state : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ ×
      (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)) :
    Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ ×
      (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :=
  let uNext := lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ R_u (H_u state.2) eps maxInner state.1
  let TNext := (List.finRange n).foldl
    (fun TAcc i ↦
      Function.update TAcc i
        (lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ (R_T i) (H_T i uNext TAcc) eps maxInner
          (TAcc i)))
    state.2
  (uNext, TNext)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.sucaStep`. -/
lemma sucaStep_def (eps : ℝ) (maxInner : ℕ)
    (state : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ ×
      (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)) :
    sucaStep x₀ dx₁ dx₂ eta₁ eta₂ R_u H_u R_T H_T eps maxInner state =
      (let uNext :=
        lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ R_u (H_u state.2) eps maxInner state.1
      let TNext := (List.finRange n).foldl
        (fun TAcc i ↦
          Function.update TAcc i
            (lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ (R_T i) (H_T i uNext TAcc) eps
              maxInner (TAcc i)))
        state.2
      (uNext, TNext)) := by rfl

/-- One outer iteration of the Single Sweep Set Alternating (`SSSA-LFFS`) scheme: performs one
full four-direction sweep set on `u` (given `T`), then one full four-direction sweep set
sequentially on each ensemble field `T i`. -/
noncomputable def sssaStep
    (state : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ ×
      (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)) :
    Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ ×
      (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :=
  let uNext := lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ R_u (H_u state.2) state.1
  let TNext := (List.finRange n).foldl
    (fun TAcc i ↦
      Function.update TAcc i
        (lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ (R_T i) (H_T i uNext TAcc) (TAcc i)))
    state.2
  (uNext, TNext)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.sssaStep`. -/
lemma sssaStep_def
    (state : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ ×
      (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)) :
    sssaStep x₀ dx₁ dx₂ eta₁ eta₂ R_u H_u R_T H_T state =
      (let uNext := lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ R_u (H_u state.2) state.1
      let TNext := (List.finRange n).foldl
        (fun TAcc i ↦
          Function.update TAcc i
            (lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ (R_T i) (H_T i uNext TAcc) (TAcc i)))
        state.2
      (uNext, TNext)) := by rfl

private lemma foldl_update_self {α : Type*} {β : α → Type*} [DecidableEq α]
    (l : List α) (f : ∀ a, β a) :
    l.foldl (fun acc a ↦ Function.update acc a (acc a)) f = f := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [List.foldl_cons, Function.update_eq_self, ih]

/-- Zero inner-sweep budget leaves every state unchanged under
`Papers.arxiv_2607_03407.sucaStep`. -/
theorem sucaStep_zero (eps : ℝ)
    (state : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ ×
      (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)) :
    sucaStep x₀ dx₁ dx₂ eta₁ eta₂ R_u H_u R_T H_T eps 0 state = state := by
  rw [sucaStep_def]
  simp only [lfSweepUntilConverged_zero, foldl_update_self, Prod.mk.eta]

/-- Single-inner-sweep specialization (`maxInner = 1`) identifies
`Papers.arxiv_2607_03407.sucaStep` with `Papers.arxiv_2607_03407.sssaStep`. -/
theorem sucaStep_one_eq_sssaStep (eps : ℝ)
    (state : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ ×
      (Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)) :
    sucaStep x₀ dx₁ dx₂ eta₁ eta₂ R_u H_u R_T H_T eps 1 state =
      sssaStep x₀ dx₁ dx₂ eta₁ eta₂ R_u H_u R_T H_T state := by
  rw [sucaStep_def, sssaStep_def]
  simp only [lfSweepUntilConverged_one]

/-- Coupled affine fixed-point invariance for `Papers.arxiv_2607_03407.sssaStep` when `1 ≤ m₁`
and `1 ≤ m₂`. -/
theorem sssaStep_affine_fixed (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    {a b d : ℝ} {aT bT dT : Fin n → ℝ}
    {u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    {T : Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    (hu : ∀ i₁ i₂,
      u i₁ i₂ = a * gridNode x₀ dx₁ dx₂ i₁ i₂ 0 + b * gridNode x₀ dx₁ dx₂ i₁ i₂ 1 + d)
    (hT : ∀ k i₁ i₂,
      T k i₁ i₂ =
        aT k * gridNode x₀ dx₁ dx₂ i₁ i₂ 0 + bT k * gridNode x₀ dx₁ dx₂ i₁ i₂ 1 + dT k)
    (hPDE_u : ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂,
      H_u T (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) a b =
        R_u (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)))
    (hPDE_T : ∀ k : Fin n, ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂,
      H_T k u T (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) (aT k) (bT k) =
        R_T k (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂))) :
    sssaStep x₀ dx₁ dx₂ eta₁ eta₂ R_u H_u R_T H_T (u, T) = (u, T) := by
  rw [sssaStep_def]
  have huFix : lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ R_u (H_u T) u = u :=
    lfSweepSet_affine_fixed hm₁ hm₂ hdx₁ hdx₂ hsum R_u (H_u T) hu hPDE_u
  have hfold : ∀ l : List (Fin n),
      l.foldl (fun TAcc i ↦
        Function.update TAcc i
          (lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ (R_T i) (H_T i u TAcc) (TAcc i))) T = T := by
    intro l
    induction l with
    | nil => rfl
    | cons k ks ih =>
      rw [List.foldl_cons]
      have hfixk : lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ (R_T k) (H_T k u T) (T k) = T k :=
        lfSweepSet_affine_fixed hm₁ hm₂ hdx₁ hdx₂ hsum (R_T k) (H_T k u T) (hT k) (hPDE_T k)
      rw [hfixk, Function.update_eq_self, ih]
  dsimp only
  rw [huFix, hfold]

/-- Coupled affine fixed-point invariance for `Papers.arxiv_2607_03407.sucaStep` when `1 ≤ m₁`
and `1 ≤ m₂`. -/
theorem sucaStep_affine_fixed (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    (eps : ℝ) (maxInner : ℕ) {a b d : ℝ} {aT bT dT : Fin n → ℝ}
    {u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    {T : Fin n → Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    (hu : ∀ i₁ i₂,
      u i₁ i₂ = a * gridNode x₀ dx₁ dx₂ i₁ i₂ 0 + b * gridNode x₀ dx₁ dx₂ i₁ i₂ 1 + d)
    (hT : ∀ k i₁ i₂,
      T k i₁ i₂ =
        aT k * gridNode x₀ dx₁ dx₂ i₁ i₂ 0 + bT k * gridNode x₀ dx₁ dx₂ i₁ i₂ 1 + dT k)
    (hPDE_u : ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂,
      H_u T (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) a b =
        R_u (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)))
    (hPDE_T : ∀ k : Fin n, ∀ j₁ : Fin m₁, ∀ j₂ : Fin m₂,
      H_T k u T (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) (aT k) (bT k) =
        R_T k (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂))) :
    sucaStep x₀ dx₁ dx₂ eta₁ eta₂ R_u H_u R_T H_T eps maxInner (u, T) = (u, T) := by
  rw [sucaStep_def]
  have huFix :
      lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ R_u (H_u T) eps maxInner u = u :=
    lfSweepUntilConverged_eq_of_lfSweepSet_eq x₀ dx₁ dx₂ eta₁ eta₂ R_u (H_u T) eps maxInner
      (lfSweepSet_affine_fixed hm₁ hm₂ hdx₁ hdx₂ hsum R_u (H_u T) hu hPDE_u)
  have hfold : ∀ l : List (Fin n),
      l.foldl (fun TAcc i ↦
        Function.update TAcc i
          (lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ (R_T i) (H_T i u TAcc) eps maxInner
            (TAcc i))) T = T := by
    intro l
    induction l with
    | nil => rfl
    | cons k ks ih =>
      rw [List.foldl_cons]
      have hfixk :
          lfSweepUntilConverged x₀ dx₁ dx₂ eta₁ eta₂ (R_T k) (H_T k u T) eps maxInner (T k) =
            T k :=
        lfSweepUntilConverged_eq_of_lfSweepSet_eq x₀ dx₁ dx₂ eta₁ eta₂ (R_T k) (H_T k u T)
          eps maxInner
          (lfSweepSet_affine_fixed hm₁ hm₂ hdx₁ hdx₂ hsum (R_T k) (H_T k u T)
            (hT k) (hPDE_T k))
      rw [hfixk, Function.update_eq_self, ih]
  dsimp only
  rw [huFix, hfold]

end AlternatingSchemes

/-! ### Initial Guess and Linear-Advection Non-Vacuity Witness -/

/-- Initial guess matrix `(2 / sMax) * ‖gridNode x₀ dx₁ dx₂ j₁ j₂ - xS‖` for both `u^(0)` and
`T_i^(0)`. -/
noncomputable def lffsInitGuess {m₁ m₂ : ℕ}
    (x₀ xS : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ sMax : ℝ) :
    Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ :=
  Matrix.of fun j₁ j₂ ↦ (2 / sMax) * ‖gridNode x₀ dx₁ dx₂ j₁ j₂ - xS‖

/-- Definitional unfolding of `Papers.arxiv_2607_03407.lffsInitGuess`. -/
lemma lffsInitGuess_def {m₁ m₂ : ℕ}
    (x₀ xS : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ sMax : ℝ) :
    lffsInitGuess (m₁ := m₁) (m₂ := m₂) x₀ xS dx₁ dx₂ sMax =
      Matrix.of fun j₁ j₂ ↦ (2 / sMax) * ‖gridNode x₀ dx₁ dx₂ j₁ j₂ - xS‖ := by rfl

/-- Entrywise evaluation formula for `Papers.arxiv_2607_03407.lffsInitGuess`. -/
@[simp, grind =]
lemma lffsInitGuess_apply {m₁ m₂ : ℕ}
    (x₀ xS : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ sMax : ℝ)
    (j₁ : Fin (m₁ + 2)) (j₂ : Fin (m₂ + 2)) :
    lffsInitGuess x₀ xS dx₁ dx₂ sMax j₁ j₂ =
      (2 / sMax) * ‖gridNode x₀ dx₁ dx₂ j₁ j₂ - xS‖ := by rfl

/-- Nonnegativity of `Papers.arxiv_2607_03407.lffsInitGuess` when `0 ≤ sMax`. -/
theorem lffsInitGuess_nonneg {m₁ m₂ : ℕ}
    (x₀ xS : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ : ℝ) {sMax : ℝ} (hs : 0 ≤ sMax)
    (j₁ : Fin (m₁ + 2)) (j₂ : Fin (m₂ + 2)) :
    0 ≤ lffsInitGuess x₀ xS dx₁ dx₂ sMax j₁ j₂ := by
  rw [lffsInitGuess_apply]; positivity

/-- Vanishing of `Papers.arxiv_2607_03407.lffsInitGuess` at any grid node coinciding with
`xS`. -/
theorem lffsInitGuess_eq_zero_of_gridNode_eq {m₁ m₂ : ℕ}
    (x₀ xS : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ sMax : ℝ)
    {j₁ : Fin (m₁ + 2)} {j₂ : Fin (m₂ + 2)} (h : gridNode x₀ dx₁ dx₂ j₁ j₂ = xS) :
    lffsInitGuess x₀ xS dx₁ dx₂ sMax j₁ j₂ = 0 := by
  simp [lffsInitGuess_apply, h]

/-- Exact zero-set characterization of `Papers.arxiv_2607_03407.lffsInitGuess` when
`0 < sMax`. -/
theorem lffsInitGuess_eq_zero_iff {m₁ m₂ : ℕ}
    (x₀ xS : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ : ℝ) {sMax : ℝ} (hs : 0 < sMax)
    (j₁ : Fin (m₁ + 2)) (j₂ : Fin (m₂ + 2)) :
    lffsInitGuess x₀ xS dx₁ dx₂ sMax j₁ j₂ = 0 ↔ gridNode x₀ dx₁ dx₂ j₁ j₂ = xS := by
  rw [lffsInitGuess_apply, mul_eq_zero]
  have h2s : (2 / sMax) ≠ 0 := by positivity
  simp [h2s, sub_eq_zero]

/-- `Papers.arxiv_2607_03407.lffsInitGuess` bounds the straight-line free-space travel time
`‖gridNode x₀ dx₁ dx₂ j₁ j₂ - xS‖ / sMax` from above when `0 < sMax`. -/
theorem norm_sub_div_le_lffsInitGuess {m₁ m₂ : ℕ}
    (x₀ xS : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ : ℝ) {sMax : ℝ} (hs : 0 < sMax)
    (j₁ : Fin (m₁ + 2)) (j₂ : Fin (m₂ + 2)) :
    ‖gridNode x₀ dx₁ dx₂ j₁ j₂ - xS‖ / sMax ≤ lffsInitGuess x₀ xS dx₁ dx₂ sMax j₁ j₂ := by
  rw [lffsInitGuess_apply]
  have hn : 0 ≤ ‖gridNode x₀ dx₁ dx₂ j₁ j₂ - xS‖ := norm_nonneg _
  nlinarith [div_nonneg hn hs.le, show (2 / sMax) * ‖gridNode x₀ dx₁ dx₂ j₁ j₂ - xS‖ =
    2 * (‖gridNode x₀ dx₁ dx₂ j₁ j₂ - xS‖ / sMax) by ring]

/-- Non-vacuity witness on a linear-advection Hamilton–Jacobi problem
`H(x, p₁, p₂) = v₁ p₁ + v₂ p₂` satisfying both the coordinatewise Lax–Friedrichs CFL Lipschitz
condition (`|v₁| ≤ eta₁`, `|v₂| ≤ eta₂`) and exact fixed-point invariance of
`Papers.arxiv_2607_03407.sssaStep` on a `3 × 3` grid (`m₁ = m₂ = 1`) for an affine travel-time
solution. -/
theorem linearAdvection_witness (x₀ : EuclideanSpace ℝ (Fin 2))
    {v₁ v₂ eta₁ eta₂ : ℝ} (hv₁ : |v₁| ≤ eta₁) (hv₂ : |v₂| ≤ eta₂)
    (heta₁ : 0 < eta₁) (heta₂ : 0 < eta₂) :
    let H : ℝ → ℝ → ℝ := fun p₁ p₂ ↦ v₁ * p₁ + v₂ * p₂
    let u : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i₁ i₂ ↦ gridNode x₀ 1 1 i₁ i₂ 0 + gridNode x₀ 1 1 i₁ i₂ 1
    let T : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ u
    (∀ p₁ p₁' p₂, |H p₁' p₂ - H p₁ p₂| ≤ eta₁ * |p₁' - p₁|) ∧
    (∀ p₁ p₂ p₂', |H p₁ p₂' - H p₁ p₂| ≤ eta₂ * |p₂' - p₂|) ∧
    sssaStep x₀ 1 1 eta₁ eta₂ (fun _ ↦ v₁ + v₂) (fun _ _ ↦ H)
      (fun _ _ ↦ v₁ + v₂) (fun _ _ _ _ ↦ H) (u, T) = (u, T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₁' p₂
    have hdiff : v₁ * p₁' + v₂ * p₂ - (v₁ * p₁ + v₂ * p₂) = v₁ * (p₁' - p₁) := by ring
    rw [hdiff, abs_mul]; exact mul_le_mul_of_nonneg_right hv₁ (abs_nonneg _)
  · intro p₁ p₂ p₂'
    have hdiff : v₁ * p₁ + v₂ * p₂' - (v₁ * p₁ + v₂ * p₂) = v₂ * (p₂' - p₂) := by ring
    rw [hdiff, abs_mul]; exact mul_le_mul_of_nonneg_right hv₂ (abs_nonneg _)
  · have hsum : eta₁ / 1 + eta₂ / 1 ≠ 0 := by positivity
    refine sssaStep_affine_fixed x₀ 1 1 eta₁ eta₂ (fun _ ↦ v₁ + v₂)
      (fun _ _ ↦ fun p₁ p₂ ↦ v₁ * p₁ + v₂ * p₂) (fun _ _ ↦ v₁ + v₂)
      (fun _ _ _ _ ↦ fun p₁ p₂ ↦ v₁ * p₁ + v₂ * p₂) le_rfl le_rfl one_ne_zero one_ne_zero hsum
      (a := 1) (b := 1) (d := 0) (aT := fun _ ↦ 1) (bT := fun _ ↦ 1) (dT := fun _ ↦ 0)
      (fun i₁ i₂ ↦ by simp only [Matrix.of_apply, one_mul, add_zero])
      (fun _ i₁ i₂ ↦ by simp only [Matrix.of_apply, one_mul, add_zero])
      (fun _ _ ↦ by ring) (fun _ _ _ ↦ by ring)

end Papers.arxiv_2607_03407
