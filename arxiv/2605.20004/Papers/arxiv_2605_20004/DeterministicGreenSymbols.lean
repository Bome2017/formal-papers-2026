module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.EllipticClassicalSymbols
public import Papers.arxiv_2605_20004.GreenOperators
public import Papers.arxiv_2605_20004.InteriorLocalizedSymbols
public import Papers.arxiv_2605_20004.InteriorParametrixBridge

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Localized Interior Symbols for Deterministic Green's Operators

Rigorous bridge from the deterministic Dirichlet Green's operators $G_q = (-\Delta_D + q)^{-1}$,
$G_0 = (-\Delta_D)^{-1}$, and $R_\gamma = (-\nabla \cdot \gamma \nabla)_D^{-1}$ to the localized
interior classical symbol calculus `HasInteriorRightSymbol` / `interiorSymbolCoeff`, together with
explicit low-order homogeneous terms and vanishing subleading terms of $G_0$ in Lean with standard
axioms for Cătălin I. Cârstea, *"A note on several inverse problems with generally random
coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `hasInteriorRightSymbol_schrodingerGreen`, `interiorSymbolCoeff_schrodingerGreen_eq_rightInverse`,
  `interiorSymbolCoeff_schrodingerGreen_zero`, `interiorSymbolCoeff_schrodingerGreen_one`,
  `interiorSymbolCoeff_schrodingerGreen_two`: interior classical symbol of `q.greenOp hΩ` and
  explicit order `-2, -3, -4` terms.
* `hasInteriorRightSymbol_laplacianGreen`, `interiorSymbolCoeff_laplacianGreen_zero`,
  `interiorSymbolCoeff_laplacianGreen_succ`: interior classical symbol of `laplacianGreen hΩ`
  (`|ξ|⁻²` and vanishing subleading terms of all orders `j + 1`).
* `hasInteriorRightSymbol_conductivityGreen`,
  `interiorSymbolCoeff_conductivityGreen_eq_rightInverse`,
  `interiorSymbolCoeff_conductivityGreen_zero`, `interiorSymbolCoeff_conductivityGreen_one`,
  `interiorSymbolCoeff_conductivityGreen_two`: interior classical symbol of `γ.greenOp hΩ` and
  explicit order `-2, -3, -4` terms in terms of $a = \gamma^{-1}$.

## Source correspondence

* `\label{sec:Green-potential}`,
  `\label{lem:Green-symbol-triangular}`: deterministic localized interior symbols of $G_q$ and
  $G_0$.
* `\label{prop:conductivity-principal-symbol}`, `\label{prop:conductivity-first-invariant}`:
  deterministic localized interior symbols of $R_\gamma$ at orders $-2, -3, -4$.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory
open Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ContDiff Distributions InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

section DeterministicGreenSymbols

private lemma zero_greenOp_eq_laplacianGreen {n : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) :
    (0 : SmoothNonnegPotential Ω).greenOp hΩ = laplacianGreen hΩ := by
  rw [SmoothNonnegPotential.greenOp_def, laplacianGreen_def]
  have hcongr : ∀ (q₁ q₂ : CoordinateSpace n → ℝ) (hq : q₁ = q₂) (h1 h2 h3 h4),
      schrodingerGreen hΩ (q := q₁) h1 h2 = schrodingerGreen hΩ (q := q₂) h3 h4 := by
    rintro _ _ rfl _ _ _ _; rfl
  exact hcongr _ _ smoothNonnegPotential_zero_eval _ _ _ _

/-- Every deterministic Schrödinger Green's operator `q.greenOp hΩ` has a localized interior
classical symbol of order `-2`. -/
theorem hasInteriorRightSymbol_schrodingerGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (q : SmoothNonnegPotential Ω) :
    HasInteriorRightSymbol Ω (q.greenOp hΩ) (-2) (by norm_num) := by
  let G : ℕ → ℝ := fun N ↦ (1 : SmoothPosConductivity Ω).toSmooth.cNorm hΩ N
  let Q : ℕ → ℝ := fun N ↦ q.toSmooth.cNorm hΩ N
  have hCN : CNBoundsOn hΩ (1 : SmoothPosConductivity Ω) q 1 G Q :=
    CNBoundsOn.mk one_pos (fun x ↦ by simp) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  refine hasInteriorRightSymbol_det_of_cnBoundsOn hΩ 1 q one_pos
    (fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _) (fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _)
    hCN (q.greenOp hΩ) fun η_ext u hu huΩ hη ↦ ?_
  rw [divSchrodApplySchwartz_smoothExt_one_left η_ext _ _ hu huΩ hη]
  exact extendComplexOp_schrodingerGreen_divSchrodDiff hΩ q hu huΩ hη

/-- Exact identification of the `j`-th canonical interior symbol coefficient of `q.greenOp hΩ`
with the `j`-th right-inverse parametrix term of
`divSchrodClassical 1 (smoothExtPotential q η_ext)`. -/
theorem interiorSymbolCoeff_schrodingerGreen_eq_rightInverse {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (q : SmoothNonnegPotential Ω) {η_ext : 𝓓(Ω, ℝ)} {x₀ ξ : CoordinateSpace n}
    (hx₀ : x₀ ∈ Ω) (hξ : ξ ≠ 0) (hη : ∀ᶠ y in 𝓝 x₀, η_ext y = 1)
    (hp : (divSchrodClassical (fun _ ↦ 1) (smoothExtPotential q η_ext)
      contDiff_const (contDiff_smoothExtPotential q η_ext)).principal.IsElliptic)
    (j : ℕ) :
    interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ q) j x₀ ξ =
      ((divSchrodClassical (fun _ ↦ 1) (smoothExtPotential q η_ext)
        contDiff_const (contDiff_smoothExtPotential q η_ext)).rightInverseTerms
          hp j).coefficient (x₀, ξ) 1 := by
  let G : ℕ → ℝ := fun N ↦ (1 : SmoothPosConductivity Ω).toSmooth.cNorm hΩ N
  let Q : ℕ → ℝ := fun N ↦ q.toSmooth.cNorm hΩ N
  have hCN : CNBoundsOn hΩ (1 : SmoothPosConductivity Ω) q 1 G Q :=
    CNBoundsOn.mk one_pos (fun x ↦ by simp) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hdet := interiorSymbolCoeff_det_of_cnBoundsOn hΩ 1 q one_pos
    (fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _) (fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _)
    hCN (q.greenOp hΩ) (hasInteriorRightSymbol_schrodingerGreen hΩ q)
    (fun η' u hu huΩ hη' ↦ by
      rw [divSchrodApplySchwartz_smoothExt_one_left η' _ _ hu huΩ hη']
      exact extendComplexOp_schrodingerGreen_divSchrodDiff hΩ q hu huΩ hη')
    j hx₀ hξ
  have hγ_ev : (fun _ : CoordinateSpace n ↦ (1 : ℝ)) =ᶠ[𝓝 x₀]
      (1 : SmoothPosConductivity Ω).eval :=
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx₀) fun y hy ↦ by
      rw [SmoothPosConductivity.eval_of_mem _ hy, SmoothPosConductivity.one_apply]
  have hq_ev : smoothExtPotential q η_ext =ᶠ[𝓝 x₀] q.eval := smoothExtPotential_eventuallyEq q hη
  rw [hdet, rightInverseTerms_eq_sum_rightInvExpansion contDiff_const (fun _ ↦ one_ne_zero)
    (contDiff_smoothExtPotential q η_ext) hp j x₀ ξ]
  have hsum := list_map_smul_coefficient_sum_apply_one
    (fun pr : CoeffExpr n × PureFreqHomog n (-2 - (j : ℝ)) ↦
      ((pr.1.evalExt (fun _ ↦ 1) (smoothExtPotential q η_ext) x₀ : ℝ) : ℂ))
    (fun pr ↦ pr.2) x₀ ξ (rightInvExpansion n j)
  rw [hsum]
  congr 1
  refine List.map_congr_left fun pr _ ↦ ?_
  rw [pr.1.evalSOC_eval_eq hx₀ hγ_ev hq_ev]

/-- Principal interior symbol (`j = 0`) of `q.greenOp hΩ`: `|ξ|⁻²`. -/
theorem interiorSymbolCoeff_schrodingerGreen_zero {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (q : SmoothNonnegPotential Ω) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ q) 0 x ξ =
      ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨η, hη, -⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  have hp := isElliptic_principal_divSchrodClassical (fun _ : CoordinateSpace n ↦ 1)
    (smoothExtPotential q η) contDiff_const (contDiff_smoothExtPotential q η)
    (fun _ ↦ one_ne_zero)
  rw [interiorSymbolCoeff_schrodingerGreen_eq_rightInverse hΩ q hx hξ (hη x rfl) hp 0]
  exact schrod_rightInverseTerms_zero (contDiff_smoothExtPotential q η) hp x hξ

/-- Order-`-3` interior symbol (`j = 1`) of `q.greenOp hΩ`: identically `0`. -/
theorem interiorSymbolCoeff_schrodingerGreen_one {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (q : SmoothNonnegPotential Ω) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ q) 1 x ξ = 0 := by
  by_cases h : x ∈ Ω ∧ ξ ≠ 0
  · obtain ⟨η, hη, -⟩ :=
      exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr h.1)
    have hp := isElliptic_principal_divSchrodClassical (fun _ : CoordinateSpace n ↦ 1)
      (smoothExtPotential q η) contDiff_const (contDiff_smoothExtPotential q η)
      (fun _ ↦ one_ne_zero)
    rw [interiorSymbolCoeff_schrodingerGreen_eq_rightInverse hΩ q h.1 h.2 (hη x rfl) hp 1]
    exact schrod_rightInverseTerms_one (contDiff_smoothExtPotential q η) hp x h.2
  · exact interiorSymbolCoeff_eq_zero_of_notMem_or_zero _ 1
      ((not_and_or.mp h).imp_right not_ne_iff.mp)

/-- Order-`-4` interior symbol (`j = 2`) of `q.greenOp hΩ`: `-q(x) |ξ|⁻⁴`. -/
theorem interiorSymbolCoeff_schrodingerGreen_two {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (q : SmoothNonnegPotential Ω) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ q) 2 x ξ =
      ((-q.eval x * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨η, hη, -⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  have hp := isElliptic_principal_divSchrodClassical (fun _ : CoordinateSpace n ↦ 1)
    (smoothExtPotential q η) contDiff_const (contDiff_smoothExtPotential q η)
    (fun _ ↦ one_ne_zero)
  rw [interiorSymbolCoeff_schrodingerGreen_eq_rightInverse hΩ q hx hξ (hη x rfl) hp 2,
    schrod_rightInverseTerms_two (contDiff_smoothExtPotential q η) hp x hξ,
    (smoothExtPotential_eventuallyEq q (hη x rfl)).self_of_nhds]

/-- The free Dirichlet Laplacian Green's operator `laplacianGreen hΩ` has a localized interior
classical symbol of order `-2`. -/
theorem hasInteriorRightSymbol_laplacianGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) :
    HasInteriorRightSymbol Ω (laplacianGreen hΩ) (-2) (by norm_num) :=
  zero_greenOp_eq_laplacianGreen hΩ ▸ hasInteriorRightSymbol_schrodingerGreen hΩ 0

/-- Principal interior symbol (`j = 0`) of `laplacianGreen hΩ`: `|ξ|⁻²`. -/
theorem interiorSymbolCoeff_laplacianGreen_zero {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_laplacianGreen hΩ) 0 x ξ =
      ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
  rw [interiorSymbolCoeff_cast (zero_greenOp_eq_laplacianGreen hΩ).symm _
    (hasInteriorRightSymbol_schrodingerGreen hΩ 0) 0 x ξ]
  exact interiorSymbolCoeff_schrodingerGreen_zero hΩ 0 hx hξ

private lemma evalExt_freeLaplacian_eventuallyZero_eq {n : ℕ} {q_ext : CoordinateSpace n → ℝ}
    {x : CoordinateSpace n} (hx : q_ext =ᶠ[𝓝 x] (0 : CoordinateSpace n → ℝ))
    (e : CoeffExpr n) :
    e.evalExt (fun _ ↦ 1) q_ext x = e.evalExt (fun _ ↦ 1) (fun _ ↦ 0) x := by
  induction e with
  | const c => simp
  | gammaDeriv w => simp
  | gammaInv => simp
  | potDeriv w =>
    simp only [CoeffExpr.evalExt_potDeriv]
    rw [(hx.coordinateDeriv w).self_of_nhds]
    change TauCeti.coordinateDeriv w (0 : CoordinateSpace n → ℝ) x =
      TauCeti.coordinateDeriv w (0 : CoordinateSpace n → ℝ) x
    rfl
  | add e₁ e₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul c e ih => simp [ih]
  | mul e₁ e₂ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma freeLaplacian_rightInverseTerms_succ {n : ℕ}
    (hp : (divSchrodClassical (fun _ : CoordinateSpace n ↦ 1) (fun _ ↦ 0)
      contDiff_const contDiff_const).principal.IsElliptic) :
    ∀ k : ℕ, ∀ x ξ : CoordinateSpace n,
      ((divSchrodClassical (fun _ ↦ 1) (fun _ ↦ 0)
        contDiff_const contDiff_const).rightInverseTerms hp (k + 1)).coefficient (x, ξ) = 0 := by
  let P := divSchrodClassical (fun _ : CoordinateSpace n ↦ 1) (fun _ ↦ 0)
    contDiff_const contDiff_const
  have hterm1 : P.term 1 = 0 := by
    refine HomogeneousSymbol.ext (funext fun ⟨x, ξ⟩ ↦ ContinuousLinearMap.ext_ring ?_)
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · simp only [P, term_divSchrodClassical_one, HomogeneousSymbol.coefficient_castDegree,
        coefficient_divSchrodOrder1_of_ne_zero _ _ _ hξ, HomogeneousSymbol.coefficient_zero,
        Pi.zero_apply, zero_apply]
      have hld : ∀ j : Fin n, lineDeriv ℝ (fun _ : CoordinateSpace n ↦ (1 : ℝ)) x (eVec j) = 0 :=
        fun j ↦ by simp [(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
      simp [hld]
  have hterm2 : P.term 2 = 0 := by
    refine HomogeneousSymbol.ext (funext fun ⟨x, ξ⟩ ↦ ContinuousLinearMap.ext_ring ?_)
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · simp [P, term_divSchrodClassical_two, hξ]
  have hterm_ge : ∀ i ≥ 1, P.term i = 0 := fun i hi ↦ by
    rcases eq_or_ne i 1 with rfl | hi1
    · exact hterm1
    · rcases eq_or_ne i 2 with rfl | hi2
      · exact hterm2
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ i)
        exact term_divSchrodClassical_add_three _ _ _ _ r
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · rw [ClassicalSymbol.coefficient_rightInverseTerms_succ]
      have hsum : ∑ r ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 2),
          (if i + r ≤ k + 1 then
            (HomogeneousSymbol.sharpTerm (k + 1 - (i + r)) (P.term i)
              (P.rightInverseTerms hp r)).coefficient (x, ξ)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hir
        · by_cases hi0 : i = 0
          · subst hi0
            by_cases hr0 : r = 0
            · subst hr0
              rw [Nat.zero_add, Nat.sub_zero,
                HomogeneousSymbol.coefficient_sharpTerm _ _ (k + 1) hξ]
              refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
              have hconst : (fun y ↦ (P.rightInverseTerms hp 0).coefficient (y, ξ)) =
                  fun _ ↦ ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
                funext y
                apply ContinuousLinearMap.ext_ring
                have hz := schrod_rightInverseTerms_zero (n := n) contDiff_const hp y hξ
                simpa [P] using hz
              have hne : (List.ofFn w) ≠ [] := by simp
              rw [hconst, TauCeti.coordinateDeriv_const _ hne, Pi.zero_apply,
                ContinuousLinearMap.comp_zero]
            · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
              have hr_lt : r' < k := by
                have := Finset.mem_range.1 hr
                omega
              have hzero : (fun y ↦ (P.rightInverseTerms hp (r' + 1)).coefficient (y, ξ)) = 0 := by
                funext y
                exact ih r' hr_lt y ξ
              rw [HomogeneousSymbol.coefficient_sharpTerm _ _ (k + 1 - (0 + (r' + 1))) hξ]
              refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
              rw [hzero, TauCeti.coordinateDeriv_zero, Pi.zero_apply, ContinuousLinearMap.comp_zero]
          · have hPi : P.term i = 0 := hterm_ge i (Nat.pos_of_ne_zero hi0)
            rw [hPi, HomogeneousSymbol.coefficient_sharpTerm _ _ (k + 1 - (i + r)) hξ]
            refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
            have hzero : (fun η ↦ (0 : HomogeneousSymbol (CoordinateSpace n)
                (CoordinateSpace n) ℂ ℂ (2 - (i : ℝ))).coefficient (x, η)) = 0 := by
              ext η; simp
            rw [hzero, TauCeti.coordinateDeriv_zero, Pi.zero_apply, ContinuousLinearMap.zero_comp]
        · rfl
      rw [hsum, ContinuousLinearMap.comp_zero, neg_zero]

/-- Every subleading interior symbol coefficient (`j + 1`) of `laplacianGreen hΩ` vanishes
identically. -/
@[simp]
theorem interiorSymbolCoeff_laplacianGreen_succ {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff (hasInteriorRightSymbol_laplacianGreen hΩ) (j + 1) x ξ = 0 := by
  by_cases h : x ∈ Ω ∧ ξ ≠ 0
  · obtain ⟨η, hη, -⟩ :=
      exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr h.1)
    have hp := isElliptic_principal_divSchrodClassical (fun _ : CoordinateSpace n ↦ 1)
      (smoothExtPotential (0 : SmoothNonnegPotential Ω) η) contDiff_const
      (contDiff_smoothExtPotential 0 η) (fun _ ↦ one_ne_zero)
    have hp0 := isElliptic_principal_divSchrodClassical (fun _ : CoordinateSpace n ↦ 1)
      (fun _ : CoordinateSpace n ↦ 0) contDiff_const contDiff_const (fun _ ↦ one_ne_zero)
    rw [interiorSymbolCoeff_cast (zero_greenOp_eq_laplacianGreen hΩ).symm _
        (hasInteriorRightSymbol_schrodingerGreen hΩ 0) (j + 1) x ξ,
      interiorSymbolCoeff_schrodingerGreen_eq_rightInverse hΩ 0 h.1 h.2 (hη x rfl) hp (j + 1),
      rightInverseTerms_eq_sum_rightInvExpansion contDiff_const (fun _ ↦ one_ne_zero)
        (contDiff_smoothExtPotential 0 η) hp (j + 1) x ξ]
    have hq_ev : smoothExtPotential (0 : SmoothNonnegPotential Ω) η =ᶠ[𝓝 x] 0 := by
      filter_upwards [smoothExtPotential_eventuallyEq (0 : SmoothNonnegPotential Ω) (hη x rfl)]
        with y hy
      rw [hy, smoothNonnegPotential_zero_eval, Pi.zero_apply]
    have hcongr :
        ((rightInvExpansion n (j + 1)).map fun pr ↦
          ((pr.1.evalExt (fun _ ↦ 1) (smoothExtPotential (0 : SmoothNonnegPotential Ω) η) x : ℂ) •
            pr.2.sym.coefficient (x, ξ))).sum =
          ((rightInvExpansion n (j + 1)).map fun pr ↦
            ((pr.1.evalExt (fun _ ↦ 1) (fun _ ↦ 0) x : ℂ) •
              pr.2.sym.coefficient (x, ξ))).sum := by
      congr 1
      refine List.map_congr_left fun pr _ ↦ ?_
      rw [evalExt_freeLaplacian_eventuallyZero_eq hq_ev pr.1]
    rw [hcongr, ← rightInverseTerms_eq_sum_rightInvExpansion contDiff_const (fun _ ↦ one_ne_zero)
        contDiff_const hp0 (j + 1) x ξ,
      freeLaplacian_rightInverseTerms_succ hp0 j x ξ, zero_apply]
  · exact interiorSymbolCoeff_eq_zero_of_notMem_or_zero _ (j + 1)
      ((not_and_or.mp h).imp_right not_ne_iff.mp)

/-- Every deterministic conductivity Green's operator `γ.greenOp hΩ` has a localized interior
classical symbol of order `-2`. -/
theorem hasInteriorRightSymbol_conductivityGreen {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) :
    HasInteriorRightSymbol Ω (γ.greenOp hΩ) (-2) (by norm_num) := by
  let c₀ := γ.exists_pos_lower.choose
  have hc₀ : 0 < c₀ := γ.exists_pos_lower.choose_spec.1
  let G : ℕ → ℝ := fun N ↦ γ.toSmooth.cNorm hΩ N
  have hCN : CNBoundsOn hΩ γ (0 : SmoothNonnegPotential Ω) c₀ G (fun _ ↦ 0) :=
    CNBoundsOn.mk hc₀ γ.exists_pos_lower.choose_spec.2 (fun _ ↦ le_rfl) fun N ↦ by
      rw [SmoothNonnegPotential.zero_toSmooth]
      simpa using (SmoothOnClosure.cNorm_smul hΩ N 0 0).le
  refine hasInteriorRightSymbol_det_of_cnBoundsOn hΩ γ 0 hc₀
    (fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _) (fun _ ↦ le_rfl) hCN (γ.greenOp hΩ)
    fun η_ext u hu huΩ hη ↦ ?_
  rw [divSchrodApplySchwartz_smoothExt_zero_right _ _ η_ext hu hη]
  exact extendComplexOp_conductivityGreen_divSchrodDiff hΩ γ hu huΩ hη

/-- Exact identification of the `j`-th canonical interior symbol coefficient of `γ.greenOp hΩ`
with the `j`-th right-inverse parametrix term of `divSchrodClassical (smoothExtConductivity γ
η_ext) 0`. -/
theorem interiorSymbolCoeff_conductivityGreen_eq_rightInverse {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) {η_ext : 𝓓(Ω, ℝ)} {x₀ ξ : CoordinateSpace n}
    (hx₀ : x₀ ∈ Ω) (hξ : ξ ≠ 0) (hη : ∀ᶠ y in 𝓝 x₀, η_ext y = 1)
    (hγ_ne : ∀ z, smoothExtConductivity γ η_ext z ≠ 0)
    (hp : (divSchrodClassical (smoothExtConductivity γ η_ext) (fun _ ↦ 0)
      (contDiff_smoothExtConductivity γ η_ext) contDiff_const).principal.IsElliptic)
    (j : ℕ) :
    interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ γ) j x₀ ξ =
      ((divSchrodClassical (smoothExtConductivity γ η_ext) (fun _ ↦ 0)
        (contDiff_smoothExtConductivity γ η_ext) contDiff_const).rightInverseTerms
          hp j).coefficient (x₀, ξ) 1 := by
  let c₀ := γ.exists_pos_lower.choose
  have hc₀ : 0 < c₀ := γ.exists_pos_lower.choose_spec.1
  let G : ℕ → ℝ := fun N ↦ γ.toSmooth.cNorm hΩ N
  have hCN : CNBoundsOn hΩ γ (0 : SmoothNonnegPotential Ω) c₀ G (fun _ ↦ 0) :=
    CNBoundsOn.mk hc₀ γ.exists_pos_lower.choose_spec.2 (fun _ ↦ le_rfl) fun N ↦ by
      rw [SmoothNonnegPotential.zero_toSmooth]
      simpa using (SmoothOnClosure.cNorm_smul hΩ N 0 0).le
  have hdet := interiorSymbolCoeff_det_of_cnBoundsOn hΩ γ 0 hc₀
    (fun _ ↦ SmoothOnClosure.cNorm_nonneg _ _ _) (fun _ ↦ le_rfl) hCN (γ.greenOp hΩ)
    (hasInteriorRightSymbol_conductivityGreen hΩ γ)
    (fun η' u hu huΩ hη' ↦ by
      rw [divSchrodApplySchwartz_smoothExt_zero_right _ _ η' hu hη']
      exact extendComplexOp_conductivityGreen_divSchrodDiff hΩ γ hu huΩ hη')
    j hx₀ hξ
  have hγ_ev := smoothExtConductivity_eventuallyEq γ hη
  have hq_ev : (fun _ : CoordinateSpace n ↦ (0 : ℝ)) =ᶠ[𝓝 x₀]
      (0 : SmoothNonnegPotential Ω).eval := by
    rw [smoothNonnegPotential_zero_eval]
    exact .rfl
  rw [hdet, rightInverseTerms_eq_sum_rightInvExpansion (contDiff_smoothExtConductivity γ η_ext)
      hγ_ne contDiff_const hp j x₀ ξ]
  have hsum := list_map_smul_coefficient_sum_apply_one
    (fun pr : CoeffExpr n × PureFreqHomog n (-2 - (j : ℝ)) ↦
      ((pr.1.evalExt (smoothExtConductivity γ η_ext) (fun _ ↦ 0) x₀ : ℝ) : ℂ))
    (fun pr ↦ pr.2) x₀ ξ (rightInvExpansion n j)
  rw [hsum]
  congr 1
  refine List.map_congr_left fun pr _ ↦ ?_
  rw [pr.1.evalSOC_eval_eq hx₀ hγ_ev hq_ev]

private lemma inv_smoothExtConductivity_eventuallyEq {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) {η_ext : 𝓓(Ω, ℝ)} {x : CoordinateSpace n}
    (hx : x ∈ Ω) (hη : ∀ᶠ y in 𝓝 x, η_ext y = 1) :
    (fun y ↦ (smoothExtConductivity γ η_ext y)⁻¹) =ᶠ[𝓝 x]
      (γ.invOfIsBounded hΩ).eval := by
  filter_upwards [Ω.isOpen.mem_nhds hx, smoothExtConductivity_eventuallyEq γ hη] with y hyΩ hyγ
  rw [hyγ, SmoothPosConductivity.eval_of_mem _ hyΩ, SmoothPosConductivity.eval_of_mem _ hyΩ,
    SmoothPosConductivity.invOfIsBounded_apply]

private lemma exists_cond_cutoff_elliptic {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (γ : SmoothPosConductivity Ω) {x : CoordinateSpace n}
    (hx : x ∈ Ω) :
    ∃ (η : 𝓓(Ω, ℝ)), (∀ y ∈ ({x} : Set (CoordinateSpace n)), ∀ᶠ z in 𝓝 y, η z = 1) ∧
      (∀ z, smoothExtConductivity γ η z ≠ 0) ∧
      (divSchrodClassical (smoothExtConductivity γ η) (fun _ ↦ 0)
        (contDiff_smoothExtConductivity γ η) contDiff_const).principal.IsElliptic := by
  obtain ⟨η, hη_one, hη_rng⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨c₀, hc₀, hlo⟩ := γ.exists_pos_lower
  have hγ_ne : ∀ z, smoothExtConductivity γ η z ≠ 0 := fun z ↦
    (lt_of_lt_of_le (lt_min one_pos hc₀)
      (smoothExtConductivity_lower γ η hη_rng hc₀ hlo z)).ne'
  have hp := isElliptic_principal_divSchrodClassical (smoothExtConductivity γ η)
    (fun _ : CoordinateSpace n ↦ 0) (contDiff_smoothExtConductivity γ η) contDiff_const hγ_ne
  exact ⟨η, hη_one, hγ_ne, hp⟩

/-- Principal interior symbol (`j = 0`) of `γ.greenOp hΩ`: `a(x) |ξ|⁻²` where `a = γ⁻¹`. -/
theorem interiorSymbolCoeff_conductivityGreen_zero {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ γ) 0 x ξ =
      (((γ.invOfIsBounded hΩ).eval x * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨η, hη_one, hγ_ne, hp⟩ := exists_cond_cutoff_elliptic γ hx
  have hev_x : (smoothExtConductivity γ η x)⁻¹ = (γ.invOfIsBounded hΩ).eval x :=
    (inv_smoothExtConductivity_eventuallyEq hΩ γ hx (hη_one x rfl)).self_of_nhds
  rw [interiorSymbolCoeff_conductivityGreen_eq_rightInverse hΩ γ hx hξ (hη_one x rfl) hγ_ne hp 0,
    divSchrod_rightInverseTerms_zero (contDiff_smoothExtConductivity γ η) contDiff_const hp x hξ,
    hev_x]

/-- Order-`-3` interior symbol (`j = 1`) of `γ.greenOp hΩ`: `i (∇a(x) · ξ) |ξ|⁻⁴` where
`a = γ⁻¹`. -/
theorem interiorSymbolCoeff_conductivityGreen_one {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ γ) 1 x ξ =
      Complex.I *
        ∑ j : Fin n,
          ((lineDeriv ℝ (γ.invOfIsBounded hΩ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) *
            ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨η, hη_one, hγ_ne, hp⟩ := exists_cond_cutoff_elliptic γ hx
  rw [interiorSymbolCoeff_conductivityGreen_eq_rightInverse hΩ γ hx hξ (hη_one x rfl) hγ_ne hp 1,
    divSchrod_rightInverseTerms_one (contDiff_smoothExtConductivity γ η) contDiff_const hγ_ne hp x
      hξ]
  have hev := inv_smoothExtConductivity_eventuallyEq hΩ γ hx (hη_one x rfl)
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hld : lineDeriv ℝ (fun y ↦ (smoothExtConductivity γ η y)⁻¹) x (eVec j) =
      lineDeriv ℝ (γ.invOfIsBounded hΩ).eval x (eVec j) := by
    have hd1 : DifferentiableAt ℝ (fun y ↦ (smoothExtConductivity γ η y)⁻¹) x :=
      ((contDiff_smoothExtConductivity γ η).inv hγ_ne).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ (γ.invOfIsBounded hΩ).eval x :=
      ((γ.invOfIsBounded hΩ).contDiffOn_eval.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
        (by simp)
    rw [hd1.lineDeriv_eq_fderiv, hd2.lineDeriv_eq_fderiv, hev.fderiv_eq]
  rw [hld]

/-- Order-`-4` interior symbol (`j = 2`) of `γ.greenOp hΩ` in terms of `a = γ⁻¹`. -/
theorem interiorSymbolCoeff_conductivityGreen_two {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    let a := γ.invOfIsBounded hΩ
    interiorSymbolCoeff (hasInteriorRightSymbol_conductivityGreen hΩ γ) 2 x ξ =
      ((((Δ a.eval x - (a.eval x)⁻¹ * ∑ j : Fin n,
          lineDeriv ℝ a.eval x (eVec j) ^ 2) * ‖ξ‖ ^ (-4 : ℝ) +
        (-2 * iteratedFDeriv ℝ 2 a.eval x ![ξ, ξ] + (a.eval x)⁻¹ * (∑ j : Fin n,
          lineDeriv ℝ a.eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2) * ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) := by
  intro a
  obtain ⟨η, hη_one, hγ_ne, hp⟩ := exists_cond_cutoff_elliptic γ hx
  rw [interiorSymbolCoeff_conductivityGreen_eq_rightInverse hΩ γ hx hξ (hη_one x rfl) hγ_ne hp 2,
    conductivity_rightInverseTerms_two (contDiff_smoothExtConductivity γ η) hγ_ne hp x hξ]
  have hev := inv_smoothExtConductivity_eventuallyEq hΩ γ hx (hη_one x rfl)
  have hγ_eq : smoothExtConductivity γ η x = (a.eval x)⁻¹ := by
    rw [(smoothExtConductivity_eventuallyEq γ (hη_one x rfl)).self_of_nhds,
      SmoothPosConductivity.eval_of_mem _ hx, SmoothPosConductivity.eval_of_mem _ hx,
      SmoothPosConductivity.invOfIsBounded_apply, inv_inv]
  have hlap : Δ (fun y ↦ (smoothExtConductivity γ η y)⁻¹) x = Δ a.eval x := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
    have hfd_ev : (fun y ↦ fderiv ℝ (fun z ↦ (smoothExtConductivity γ η z)⁻¹) y) =ᶠ[𝓝 x]
        fderiv ℝ a.eval := hev.fderiv
    rw [Filter.EventuallyEq.fderiv_eq hfd_ev]
  have hderiv : ∀ j : Fin n,
      lineDeriv ℝ (fun y ↦ (smoothExtConductivity γ η y)⁻¹) x (eVec j) =
        lineDeriv ℝ a.eval x (eVec j) := fun j ↦ by
    have hd1 : DifferentiableAt ℝ (fun y ↦ (smoothExtConductivity γ η y)⁻¹) x :=
      ((contDiff_smoothExtConductivity γ η).inv hγ_ne).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ a.eval x :=
      (a.contDiffOn_eval.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [hd1.lineDeriv_eq_fderiv, hd2.lineDeriv_eq_fderiv, hev.fderiv_eq]
  have hf2 : iteratedFDeriv ℝ 2 (fun y ↦ (smoothExtConductivity γ η y)⁻¹) x ![ξ, ξ] =
      iteratedFDeriv ℝ 2 a.eval x ![ξ, ξ] := by
    rw [(hev.iteratedFDeriv ℝ 2).self_of_nhds]
  simp_rw [hγ_eq, hlap, hderiv, hf2]

end DeterministicGreenSymbols

end Papers.arxiv_2605_20004
