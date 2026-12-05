module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Goncalo Oliveira, "Critical points of point charge potentials along lines", arXiv:2609.00336,
https://arxiv.org/abs/2609.00336. Original paper copyright (c) 2026 Goncalo Oliveira, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2609_00336/README.md. -/

public import PaperLib.Analysis.EllipticPDE.SemilinearPoisson
public import Papers.arxiv_2609_00336.Defs

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2609_00336.Evaluation
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Main Theorem and Sharpness for Point-Charge Potentials Restricted to Lines

Proof of the main theorem and sharpness remark from
Goncalo Oliveira, *"Critical points of point charge potentials along lines"*, `arXiv:2609.00336`:

1. Differentiability of `pointChargePotential A ζ p` on `pointChargeDomain A` in `ℝ^d` and
   equivalence between vanishing tangential Fréchet derivative along a line `L` and vanishing
   ordinary derivative of any isometric affine parametrization `γ : ℝ ≃ᵃⁱ[ℝ] L`.
2. Coordinate-free reduced profile set `lineReducedCharges L A ζ` and count
   `lineReducedCount L A ζ`, proving `lineReducedCount L A ζ ≤ n` and parametrization invariance
   `lineReducedCount_eq_reducedCount`.
3. Main Theorem (`main_theorem_intrinsic`, `main_theorem_line_le`, `main_theorem_line_zero`,
   `main_theorem_three`, and `main_theorem_three_coulomb` via `TauCeti.PDE.pointChargePotential`):
   if `N = lineReducedCount L A ζ ≥ 1`, then the restriction of `V_p` to `L` has finitely many
   critical points in its domain, at most `2 * N - 1 ≤ 2 * n - 1`; if `N = 0`, then `V_p`
   vanishes identically on `L`.
4. Sharpness (`sharpness_equal_positive_charges`, `sharpness_equal_positive_charges_three`,
   `sharpness_standard_nodes`): for every `d ≥ 2`, `N ≥ 1`, `p > 0`, and strictly increasing nodes
   `a : Fin N → ℝ`, there exists `ε > 0` such that `N` unit positive charges at `a j • e₀ + ε • e₁`
   (disjoint from the `x`-axis `L`) achieve exactly `2 * N - 1` distinct critical points on `L`,
   together with concrete intended-domain non-vacuity checks for both `N ≥ 1` and `N = 0`.

## Main declarations

- `Papers.arxiv_2609_00336.hasFDerivAt_pointChargePotential`,
  `Papers.arxiv_2609_00336.differentiableAt_pointChargePotential`: Fréchet differentiability on
  `pointChargeDomain A`.
- `Papers.arxiv_2609_00336.lineCombineProfiles`,
  `Papers.arxiv_2609_00336.lineReducedCharges`,
  `Papers.arxiv_2609_00336.lineReducedCount`,
  `Papers.arxiv_2609_00336.lineReducedCount_eq_reducedCount`,
  `Papers.arxiv_2609_00336.reducedCount_eq_of_affineIsometryEquiv`: intrinsic canonical profile
  reduction and invariance under affine isometric reparametrization.
- `Papers.arxiv_2609_00336.fderiv_comp_subtypeL_eq_zero_iff_deriv_line_eq_zero`: equivalence
  between tangential critical points along `L` and critical points of `V_p ∘ γ`.
- `Papers.arxiv_2609_00336.main_theorem_line_le`,
  `Papers.arxiv_2609_00336.main_theorem_line_zero`,
  `Papers.arxiv_2609_00336.main_theorem_intrinsic`,
  `Papers.arxiv_2609_00336.main_theorem_three`,
  `Papers.arxiv_2609_00336.main_theorem_three_coulomb`: main bound.
- `Papers.arxiv_2609_00336.sharpness_equal_positive_charges`,
  `Papers.arxiv_2609_00336.sharpness_equal_positive_charges_three`,
  `Papers.arxiv_2609_00336.sharpness_standard_nodes`: sharpness.

## Source correspondence

Corresponds to `line_restriction.tex`, Section 1:
- `\label{eq:potential-intro}`,
  `\label{eq:restricted-derivative-intro}`: `hasFDerivAt_pointChargePotential`,
  `fderiv_comp_subtypeL_eq_zero_iff_deriv_line_eq_zero`.
- `\label{thm:main}`: `main_theorem_line_le`, `main_theorem_line_zero`, `main_theorem_intrinsic`,
  `main_theorem_three`, `main_theorem_three_coulomb`.
- `\label{rem:sharp}`: `sharpness_equal_positive_charges`,
  `sharpness_equal_positive_charges_three`, `sharpness_standard_nodes`.

## Formalization Notes

None. -/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00336

open Filter InnerProductSpace Metric Set Topology

/-! ### 1. Differentiability of `pointChargePotential` and line critical points -/

section PotentialAndLineCrit

/-- Explicit Fréchet derivative of `pointChargePotential A ζ p` on `pointChargeDomain A`. -/
theorem hasFDerivAt_pointChargePotential {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d))
    (ζ : Fin n → ℝ) (p : ℝ) {X : EuclideanSpace ℝ (Fin d)} (hX : X ∈ pointChargeDomain A) :
    HasFDerivAt (pointChargePotential A ζ p)
      (∑ j : Fin n, (ζ j * (-p) * ‖X - A j‖ ^ (-p - 2)) • innerSL ℝ (X - A j)) X := by
  rw [show pointChargePotential A ζ p = fun Y ↦ ∑ j : Fin n, ζ j * ‖Y - A j‖ ^ (-p) from
    funext (pointChargePotential_def A ζ p)]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hnorm : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin d) ↦ ‖Y - A j‖ ^ (-p))
      ((-p * ‖X - A j‖ ^ (-p - 2)) • innerSL ℝ (X - A j)) X := by
    rw [hasFDerivAt_comp_sub (f := fun Z : EuclideanSpace ℝ (Fin d) ↦ ‖Z‖ ^ (-p))]
    exact TauCeti.hasFDerivAt_norm_rpow_of_ne (-p) (sub_ne_zero.mpr (hX j))
  simpa [smul_smul, mul_assoc] using hnorm.const_mul (ζ j)

/-- Evaluation formula for `fderiv ℝ (pointChargePotential A ζ p) X v` on `pointChargeDomain A`. -/
theorem fderiv_pointChargePotential_apply {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d))
    (ζ : Fin n → ℝ) (p : ℝ) {X : EuclideanSpace ℝ (Fin d)} (hX : X ∈ pointChargeDomain A)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (pointChargePotential A ζ p) X v =
      ∑ j : Fin n, ζ j * (-p) * ‖X - A j‖ ^ (-p - 2) * ⟪X - A j, v⟫_ℝ := by
  rw [(hasFDerivAt_pointChargePotential A ζ p hX).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]

/-- `pointChargePotential A ζ p` is Fréchet differentiable at every point of
`pointChargeDomain A`. -/
theorem differentiableAt_pointChargePotential {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d))
    (ζ : Fin n → ℝ) (p : ℝ) {X : EuclideanSpace ℝ (Fin d)} (hX : X ∈ pointChargeDomain A) :
    DifferentiableAt ℝ (pointChargePotential A ζ p) X :=
  (hasFDerivAt_pointChargePotential A ζ p hX).differentiableAt

private lemma hasDerivAt_affineIsometryEquiv_line {d : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L] (γ : ℝ ≃ᵃⁱ[ℝ] L) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (γ t : EuclideanSpace ℝ (Fin d)))
      ((γ.linearIsometryEquiv 1 : L.direction) : EuclideanSpace ℝ (Fin d)) x := by
  let u : EuclideanSpace ℝ (Fin d) :=
    ((γ.linearIsometryEquiv 1 : L.direction) : EuclideanSpace ℝ (Fin d))
  have heq : (fun t : ℝ ↦ (γ t : EuclideanSpace ℝ (Fin d))) =
      fun t : ℝ ↦ (γ 0 : EuclideanSpace ℝ (Fin d)) + t • u := by
    ext t
    have h1 : γ t = (t • γ.linearIsometryEquiv (1 : ℝ)) +ᵥ γ 0 := by
      conv_lhs => rw [show t = t • (1 : ℝ) +ᵥ (0 : ℝ) by simp, γ.map_vadd]
      congr 1; exact map_smul γ.linearIsometryEquiv t 1
    rw [h1, AffineSubspace.coe_vadd, vadd_eq_add, add_comm]; rfl
  rw [heq]
  simpa using ((hasDerivAt_id x).smul_const u).const_add (γ 0 : EuclideanSpace ℝ (Fin d))

/-- Equivalence between vanishing of the tangential derivative of `pointChargePotential A ζ p`
along `L` at `γ x` and vanishing of the 1D derivative of the parametrized restriction `t ↦ V (γ t)`
at `x`. -/
theorem fderiv_comp_subtypeL_eq_zero_iff_deriv_line_eq_zero {d n : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L] (γ : ℝ ≃ᵃⁱ[ℝ] L)
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) (p : ℝ) {x : ℝ}
    (hx : (γ x : EuclideanSpace ℝ (Fin d)) ∈ pointChargeDomain A) :
    (fderiv ℝ (pointChargePotential A ζ p) (γ x)).comp L.direction.subtypeL = 0 ↔
      deriv (fun t ↦ pointChargePotential A ζ p (γ t : EuclideanSpace ℝ (Fin d))) x = 0 := by
  let u : L.direction := γ.linearIsometryEquiv (1 : ℝ)
  have hf : HasFDerivAt (pointChargePotential A ζ p)
      (fderiv ℝ (pointChargePotential A ζ p) (γ x)) (γ x) :=
    (differentiableAt_pointChargePotential A ζ p hx).hasFDerivAt
  have hcomp : HasDerivAt
      (pointChargePotential A ζ p ∘ fun t : ℝ ↦ (γ t : EuclideanSpace ℝ (Fin d)))
      (fderiv ℝ (pointChargePotential A ζ p) (γ x) (u : EuclideanSpace ℝ (Fin d))) x :=
    HasFDerivAt.comp_hasDerivAt x hf (hasDerivAt_affineIsometryEquiv_line γ x)
  have hderiv : deriv (fun t ↦ pointChargePotential A ζ p (γ t : EuclideanSpace ℝ (Fin d))) x =
      fderiv ℝ (pointChargePotential A ζ p) (γ x) (u : EuclideanSpace ℝ (Fin d)) := hcomp.deriv
  rw [hderiv]
  constructor
  · intro h0
    have hw := DFunLike.congr_fun h0 u
    simpa [Submodule.subtypeL_apply] using hw
  · intro hu
    ext w
    let c : ℝ := γ.linearIsometryEquiv.symm w
    have hcw : w = c • u := by
      dsimp only [c, u]
      rw [← map_smul, smul_eq_mul, mul_one, γ.linearIsometryEquiv.apply_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, zero_apply]
    rw [hcw, Submodule.coe_smul, map_smul, hu, smul_zero]

end PotentialAndLineCrit

/-! ### 2. Intrinsic canonical profile reduction and parametrization invariance -/

section IntrinsicProfiles

/-- Coordinate-free combined charge coefficient for
`(L.direction.starProjection (A j), lineProfileDist L (A j))`. -/
def lineCombineProfiles {d n : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ := by
  classical
  exact ∑ j : Fin n,
    if (L.direction.starProjection (A j), lineProfileDist L (A j)) = w
    then ζ j else 0

/-- Definitional unfolding of `lineCombineProfiles`. -/
theorem lineCombineProfiles_def {d n : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    [Nonempty L] (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d) × ℝ) :
    lineCombineProfiles L A ζ w = by
      classical
      exact ∑ j : Fin n,
        if (L.direction.starProjection (A j), lineProfileDist L (A j)) = w
        then ζ j else 0 := rfl

/-- Coordinate-free finite set of distinct reduced profiles
`(L.direction.starProjection (A j), dist_j)` with nonzero combined charge strength. -/
def lineReducedCharges {d n : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) :
    Finset (EuclideanSpace ℝ (Fin d) × ℝ) := by
  classical
  exact (Finset.univ.image fun j : Fin n ↦
    (L.direction.starProjection (A j), lineProfileDist L (A j))).filter
    fun w ↦ lineCombineProfiles L A ζ w ≠ 0

/-- Definitional unfolding of `lineReducedCharges`. -/
theorem lineReducedCharges_def {d n : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    [Nonempty L] (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) :
    lineReducedCharges L A ζ = by
      classical
      exact (Finset.univ.image fun j : Fin n ↦
        (L.direction.starProjection (A j), lineProfileDist L (A j))).filter
        fun w ↦ lineCombineProfiles L A ζ w ≠ 0 := rfl

/-- Intrinsic number `N` of distinct nonzero reduced profiles along `L`. -/
def lineReducedCount {d n : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) : ℕ :=
  (lineReducedCharges L A ζ).card

/-- Definitional unfolding of `lineReducedCount`. -/
theorem lineReducedCount_def {d n : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    [Nonempty L] (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) :
    lineReducedCount L A ζ = (lineReducedCharges L A ζ).card := rfl

/-- The intrinsic reduced profile count satisfies `lineReducedCount L A ζ ≤ n`. -/
theorem lineReducedCount_le {d n : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) :
    lineReducedCount L A ζ ≤ n := by
  classical
  rw [lineReducedCount_def, lineReducedCharges_def]
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq (Fintype.card_fin n))

/-- Compatibility of `lineReducedCount` with the coordinate reduced count under every affine
isometric parametrization `γ : ℝ ≃ᵃⁱ[ℝ] L`. -/
theorem lineReducedCount_eq_reducedCount {d n : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L] (γ : ℝ ≃ᵃⁱ[ℝ] L)
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) :
    lineReducedCount L A ζ =
      reducedCount (fun j ↦ lineProfileCoord γ (A j)) (fun j ↦ lineProfileDist L (A j)) ζ := by
  classical
  let a : Fin n → ℝ := fun j ↦ lineProfileCoord γ (A j)
  let b : Fin n → ℝ := fun j ↦ lineProfileDist L (A j)
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun w ↦ (L.direction.starProjection (γ w.1 : EuclideanSpace ℝ (Fin d)), w.2)
  have hφ_inj : Function.Injective φ := fun w₁ w₂ hw ↦ by
    have h1 := congrArg (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _) hw
    have hmem : (γ w₁.1 : EuclideanSpace ℝ (Fin d)) - (γ w₂.1 : EuclideanSpace ℝ (Fin d)) ∈
        L.direction := L.vsub_mem_direction (γ w₁.1).2 (γ w₂.1).2
    have hsub : (γ w₁.1 : EuclideanSpace ℝ (Fin d)) - (γ w₂.1 : EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [← Submodule.starProjection_eq_self_iff.mpr hmem, map_sub]
      exact sub_eq_zero.mpr h1
    exact Prod.ext (γ.injective (Subtype.ext (sub_eq_zero.mp hsub)))
      (congrArg (Prod.snd : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) hw)
  have hφ_pair (j : Fin n) :
      φ (a j, |b j|) = (L.direction.starProjection (A j), b j) := by
    apply Prod.ext
    · dsimp only [φ, a]
      rw [coe_apply_lineProfileCoord γ (A j), map_add,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _),
        ← map_add, add_sub_cancel]
    · exact abs_of_nonneg (lineProfileDist_nonneg L (A j))
  have hcomb (w : ℝ × ℝ) : lineCombineProfiles L A ζ (φ w) = combineProfiles a b ζ w := by
    rw [lineCombineProfiles_def, combineProfiles_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpair :
        (L.direction.starProjection (A j), lineProfileDist L (A j)) =
          φ (a j, |b j|) := (hφ_pair j).symm
    simp only [hpair, hφ_inj.eq_iff]
  have hset : lineReducedCharges L A ζ = (reducedCharges a b ζ).image φ := by
    ext y
    simp only [lineReducedCharges_def, reducedCharges_def, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, hy⟩
      refine ⟨(a j, |b j|), ⟨⟨j, rfl⟩, ?_⟩, ?_⟩
      · rw [← hcomb, hφ_pair j, hj]; exact hy
      · exact hφ_pair j |>.trans hj
    · rintro ⟨w, ⟨⟨j, rfl⟩, hw⟩, rfl⟩
      refine ⟨⟨j, (hφ_pair j).symm⟩, ?_⟩
      rw [hcomb]; exact hw
  rw [lineReducedCount_def, reducedCount_def, hset, Finset.card_image_of_injective _ hφ_inj]

/-- Parametrization invariance of `reducedCount` across affine isometric coordinates on `L`. -/
theorem reducedCount_eq_of_affineIsometryEquiv {d n : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L] (γ₁ γ₂ : ℝ ≃ᵃⁱ[ℝ] L)
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) :
    reducedCount (fun j ↦ lineProfileCoord γ₁ (A j)) (fun j ↦ lineProfileDist L (A j)) ζ =
      reducedCount (fun j ↦ lineProfileCoord γ₂ (A j)) (fun j ↦ lineProfileDist L (A j)) ζ :=
  (lineReducedCount_eq_reducedCount γ₁ A ζ).symm.trans (lineReducedCount_eq_reducedCount γ₂ A ζ)

end IntrinsicProfiles

/-! ### 3. Main theorem in `ℝ^d`, `ℝ^3`, and Coulomb form -/

section MainTheorem

/-- The regular domain `{x | γ x ∈ pointChargeDomain A}` along `γ` is contained in the regular
Haar domain `haarDomain` of the non-cancelling reduced profiles. -/
theorem lineChargeDomain_subset_haarDomain {d n : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L] (γ : ℝ ≃ᵃⁱ[ℝ] L)
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) :
    let a : Fin n → ℝ := fun j ↦ lineProfileCoord γ (A j)
    let b : Fin n → ℝ := fun j ↦ lineProfileDist L (A j)
    {x : ℝ | (γ x : EuclideanSpace ℝ (Fin d)) ∈ pointChargeDomain A} ⊆
      haarDomain (reducedA a b ζ) (reducedB a b ζ) := by
  intro a b x hx
  rw [mem_haarDomain_iff]
  intro k hbk hxeq
  obtain ⟨j, haj, hbj⟩ := exists_index_eq_reduced a b ζ k
  rw [hbk, abs_eq_zero] at hbj
  have hnorm0 :
      ‖(A j - (γ 0 : EuclideanSpace ℝ (Fin d))) -
        L.direction.starProjection (A j - (γ 0 : EuclideanSpace ℝ (Fin d)))‖ = 0 := by
    rw [← lineProfileDist_eq_norm_sub_starProjection L (A j) (γ 0)]
    exact hbj
  have hres0 := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hgx : (γ x : EuclideanSpace ℝ (Fin d)) = A j := by
    rw [hxeq, ← haj]
    change (γ (lineProfileCoord γ (A j)) : EuclideanSpace ℝ (Fin d)) = A j
    rw [coe_apply_lineProfileCoord γ (A j), ← hres0, add_sub_cancel]
  exact hx j hgx

/-- **Main Theorem (parametrized form in `ℝ^d`, `1 ≤ N`)**: when `1 ≤ N = lineReducedCount L A ζ`,
the parametrized restriction `t ↦ V_p(γ t)` has finitely many critical points in its domain, at most
`2 * N - 1 ≤ 2 * n - 1`. -/
theorem main_theorem_line_le {d n : ℕ} {p : ℝ} (hp : 0 < p)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L] (γ : ℝ ≃ᵃⁱ[ℝ] L)
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ)
    (hN : 1 ≤ lineReducedCount L A ζ) :
    let C : Set ℝ := {x : ℝ | (γ x : EuclideanSpace ℝ (Fin d)) ∈ pointChargeDomain A ∧
      deriv (fun t ↦ pointChargePotential A ζ p (γ t : EuclideanSpace ℝ (Fin d))) x = 0}
    C.Finite ∧ C.ncard ≤ 2 * lineReducedCount L A ζ - 1 ∧
      2 * lineReducedCount L A ζ - 1 ≤ 2 * n - 1 := by
  intro C
  let a : Fin n → ℝ := fun j ↦ lineProfileCoord γ (A j)
  let b : Fin n → ℝ := fun j ↦ lineProfileDist L (A j)
  let N := reducedCount a b ζ
  have hNeq : lineReducedCount L A ζ = N := lineReducedCount_eq_reducedCount γ A ζ
  have hNpos : 0 < N := by omega
  let Z : Set ℝ := {x ∈ haarDomain (reducedA a b ζ) (reducedB a b ζ) |
    (∑ k : Fin N, (0 * haarEvenBasis p (reducedA a b ζ k) (reducedB a b ζ k) x +
      reducedZeta a b ζ k * haarOddBasis p (reducedA a b ζ k) (reducedB a b ζ k) x)) = 0}
  have hab : Pairwise fun j k : Fin N ↦
      (reducedA a b ζ j, |reducedB a b ζ j|) ≠ (reducedA a b ζ k, |reducedB a b ζ k|) := by
    intro j k hjk heq
    apply reducedPair_pairwise_ne a b ζ hjk
    rw [abs_of_nonneg (reducedB_nonneg a b ζ j), abs_of_nonneg (reducedB_nonneg a b ζ k)] at heq
    exact heq
  have hbeta : reducedZeta a b ζ ≠ 0 := fun h0 ↦
    reducedZeta_ne_zero a b ζ ⟨0, hNpos⟩ (congrFun h0 ⟨0, hNpos⟩)
  obtain ⟨hZ_fin, hZ_card⟩ :=
    card_zeros_haarFamily_le (α := 0) (β := reducedZeta a b ζ) hp hab (Or.inr hbeta)
  have hsub : C ⊆ Z := by
    intro x ⟨hx_dom, hx_deriv⟩
    refine ⟨lineChargeDomain_subset_haarDomain γ A ζ hx_dom, ?_⟩
    have hder := (hasDerivAt_pointChargePotential_line γ A ζ p hx_dom).deriv
    rw [hder] at hx_deriv
    have hsum0 : (∑ k : Fin N, reducedZeta a b ζ k * (x - reducedA a b ζ k) *
        ((x - reducedA a b ζ k) ^ 2 + (reducedB a b ζ k) ^ 2) ^ (-(p + 2) / 2)) = 0 :=
      (mul_eq_zero.mp hx_deriv).resolve_left (neg_ne_zero.mpr hp.ne')
    simp only [zero_mul, zero_add, haarOddBasis_def, ← mul_assoc]
    exact hsum0
  have hC_fin : C.Finite := hZ_fin.subset hsub
  have hC_card : C.ncard ≤ 2 * lineReducedCount L A ζ - 1 := by
    rw [hNeq]
    exact (Set.ncard_le_ncard hsub hZ_fin).trans hZ_card
  have hle_n := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (lineReducedCount_le L A ζ)) 1
  exact ⟨hC_fin, hC_card, hle_n⟩

/-- **Main Theorem (parametrized form in `ℝ^d`, `N = 0`)**: when `lineReducedCount L A ζ = 0`, the
restricted potential `t ↦ V_p(γ t)` vanishes identically on `ℝ`. -/
theorem main_theorem_line_zero {d n : ℕ} {p : ℝ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L] (γ : ℝ ≃ᵃⁱ[ℝ] L)
    (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ)
    (hN : lineReducedCount L A ζ = 0) (x : ℝ) :
    pointChargePotential A ζ p (γ x : EuclideanSpace ℝ (Fin d)) = 0 := by
  have hNeq : reducedCount (fun j ↦ lineProfileCoord γ (A j)) (fun j ↦ lineProfileDist L (A j)) ζ =
      0 := (lineReducedCount_eq_reducedCount γ A ζ).symm.trans hN
  rw [pointChargePotential_line_eq γ A ζ p x]
  exact Finset.sum_eq_zero fun k _ ↦ False.elim (by have := k.isLt; omega)

/-- **Main Theorem (intrinsic coordinate-free form in `ℝ^d`)**:
for every `p > 0` and nonempty affine line `L ⊆ ℝ^d` (`Module.finrank ℝ L.direction = 1`), let
`N = lineReducedCount L A ζ` be the number of distinct nonzero combined profiles
`(proj_L(A_j), d_j)`. If `N ≥ 1`, then the set of critical points of `V_p|_L` in
`L ∩ pointChargeDomain A` is finite with cardinality at most `2 * N - 1 ≤ 2 * n - 1`. If `N = 0`,
then `V_p` vanishes identically on `L`. -/
theorem main_theorem_intrinsic {d n : ℕ} {p : ℝ} (hp : 0 < p)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (hL : Module.finrank ℝ L.direction = 1) (A : Fin n → EuclideanSpace ℝ (Fin d))
    (ζ : Fin n → ℝ) :
    (1 ≤ lineReducedCount L A ζ →
      let C : Set (EuclideanSpace ℝ (Fin d)) :=
        {X ∈ (L : Set (EuclideanSpace ℝ (Fin d))) |
          X ∈ pointChargeDomain A ∧
            (fderiv ℝ (pointChargePotential A ζ p) X).comp L.direction.subtypeL = 0}
      C.Finite ∧ C.ncard ≤ 2 * lineReducedCount L A ζ - 1 ∧
        2 * lineReducedCount L A ζ - 1 ≤ 2 * n - 1) ∧
    (lineReducedCount L A ζ = 0 →
      ∀ X ∈ (L : Set (EuclideanSpace ℝ (Fin d))), pointChargePotential A ζ p X = 0) := by
  obtain ⟨γ⟩ := exists_affineIsometryEquiv_of_finrank_eq_one L hL
  let emb : ℝ → EuclideanSpace ℝ (Fin d) := fun x ↦ (γ x : EuclideanSpace ℝ (Fin d))
  have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦ γ.injective (Subtype.ext h)
  constructor
  · intro hN C
    let C₁ : Set ℝ := {x : ℝ | emb x ∈ pointChargeDomain A ∧
      deriv (fun t ↦ pointChargePotential A ζ p (emb t)) x = 0}
    obtain ⟨hC₁_fin, hC₁_card, hN_le⟩ := main_theorem_line_le hp γ A ζ hN
    have himg : emb '' C₁ = C := by
      ext X
      simp only [Set.mem_image, Set.mem_ofPred_eq, C₁, C]
      constructor
      · rintro ⟨x, ⟨hx_dom, hx_deriv⟩, rfl⟩
        refine ⟨(γ x).2, hx_dom, ?_⟩
        exact (fderiv_comp_subtypeL_eq_zero_iff_deriv_line_eq_zero γ A ζ p hx_dom).mpr hx_deriv
      · rintro ⟨hXL, hX_dom, hX_fderiv⟩
        let x := γ.symm ⟨X, hXL⟩
        have hgx : (γ x : EuclideanSpace ℝ (Fin d)) = X := by
          change (γ (γ.symm ⟨X, hXL⟩) : EuclideanSpace ℝ (Fin d)) = X
          rw [γ.apply_symm_apply]
        have hx_dom : (γ x : EuclideanSpace ℝ (Fin d)) ∈ pointChargeDomain A := hgx.symm ▸ hX_dom
        have hx_fderiv :
            (fderiv ℝ (pointChargePotential A ζ p) (γ x)).comp L.direction.subtypeL = 0 :=
          hgx.symm ▸ hX_fderiv
        refine ⟨x, ⟨hx_dom, ?_⟩, hgx⟩
        exact (fderiv_comp_subtypeL_eq_zero_iff_deriv_line_eq_zero γ A ζ p hx_dom).mp hx_fderiv
    have hC_fin : C.Finite := himg ▸ hC₁_fin.image emb
    have hC_card : C.ncard ≤ 2 * lineReducedCount L A ζ - 1 := by
      rw [← himg, Set.ncard_image_of_injective C₁ hemb_inj]
      exact hC₁_card
    exact ⟨hC_fin, hC_card, hN_le⟩
  · intro hN X hXL
    have hgx : emb (γ.symm ⟨X, hXL⟩) = X := by
      change (γ (γ.symm ⟨X, hXL⟩) : EuclideanSpace ℝ (Fin d)) = X
      rw [γ.apply_symm_apply]
    rw [← hgx]
    exact main_theorem_line_zero γ A ζ hN (γ.symm ⟨X, hXL⟩)

/-- **Main Theorem in `ℝ^3`**: specialization of `main_theorem_intrinsic` to three-dimensional
ambient space `EuclideanSpace ℝ (Fin 3)`. -/
theorem main_theorem_three {n : ℕ} {p : ℝ} (hp : 0 < p)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} [Nonempty L]
    (hL : Module.finrank ℝ L.direction = 1) (A : Fin n → EuclideanSpace ℝ (Fin 3))
    (ζ : Fin n → ℝ) :
    (1 ≤ lineReducedCount L A ζ →
      let C : Set (EuclideanSpace ℝ (Fin 3)) :=
        {X ∈ (L : Set (EuclideanSpace ℝ (Fin 3))) |
          X ∈ pointChargeDomain A ∧
            (fderiv ℝ (pointChargePotential A ζ p) X).comp L.direction.subtypeL = 0}
      C.Finite ∧ C.ncard ≤ 2 * lineReducedCount L A ζ - 1 ∧
        2 * lineReducedCount L A ζ - 1 ≤ 2 * n - 1) ∧
    (lineReducedCount L A ζ = 0 →
      ∀ X ∈ (L : Set (EuclideanSpace ℝ (Fin 3))), pointChargePotential A ζ p X = 0) :=
  main_theorem_intrinsic hp hL A ζ

/-- Identification of the canonical `TauCeti.PDE.pointChargePotential` in `ℝ^3` with
`(c / (4 * π)) * pointChargePotential A ζ 1`. -/
theorem tauCeti_pointChargePotential_eq {n : ℕ} (c : ℝ)
    (A : Fin n → EuclideanSpace ℝ (Fin 3)) (ζ : Fin n → ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    PaperLib.Analysis.EllipticPDE.pointChargePotential c A ζ X =
      (c / (4 * Real.pi)) * pointChargePotential A ζ 1 X := by
  rw [PaperLib.Analysis.EllipticPDE.pointChargePotential_eq_sum_div_norm, pointChargePotential_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_neg_one, div_eq_mul_inv]

/-- **Coulomb critical-point bound via `TauCeti.PDE.pointChargePotential`**: for `c ≠ 0` and any
affine line `L ⊆ ℝ^3`, the `p = 1` Coulomb potential `TauCeti.PDE.pointChargePotential c A ζ`
restricted to `L` has at most `2 * N - 1 ≤ 2 * n - 1` critical points when `1 ≤ N`, and vanishes
identically on `L` when `N = 0`. -/
theorem main_theorem_three_coulomb {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} [Nonempty L]
    (hL : Module.finrank ℝ L.direction = 1) (A : Fin n → EuclideanSpace ℝ (Fin 3))
    (ζ : Fin n → ℝ) :
    (1 ≤ lineReducedCount L A ζ →
      let C : Set (EuclideanSpace ℝ (Fin 3)) :=
        {X ∈ (L : Set (EuclideanSpace ℝ (Fin 3))) |
          X ∈ pointChargeDomain A ∧
            (fderiv ℝ
              (PaperLib.Analysis.EllipticPDE.pointChargePotential c A ζ) X).comp
              L.direction.subtypeL = 0}
      C.Finite ∧ C.ncard ≤ 2 * lineReducedCount L A ζ - 1 ∧
        2 * lineReducedCount L A ζ - 1 ≤ 2 * n - 1) ∧
    (lineReducedCount L A ζ = 0 →
      ∀ X ∈ (L : Set (EuclideanSpace ℝ (Fin 3))),
        PaperLib.Analysis.EllipticPDE.pointChargePotential c A ζ X = 0) := by
  have hc' : c / (4 * Real.pi) ≠ 0 := div_ne_zero hc (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hfun : PaperLib.Analysis.EllipticPDE.pointChargePotential c A ζ =
      fun X ↦ (c / (4 * Real.pi)) * pointChargePotential A ζ 1 X :=
    funext (tauCeti_pointChargePotential_eq c A ζ)
  obtain ⟨hpos, hzero⟩ := main_theorem_three (n := n) (p := 1) zero_lt_one hL A ζ
  constructor
  · intro hN C
    obtain ⟨hC1_fin, hC1_card, hN_le⟩ := hpos hN
    have hC_eq : C = {X ∈ (L : Set (EuclideanSpace ℝ (Fin 3))) |
        X ∈ pointChargeDomain A ∧
          (fderiv ℝ (pointChargePotential A ζ 1) X).comp L.direction.subtypeL = 0} := by
      ext X
      simp only [C, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ and_congr_right fun hX_dom ↦ ?_
      have hfd : fderiv ℝ (PaperLib.Analysis.EllipticPDE.pointChargePotential c A ζ) X =
          (c / (4 * Real.pi)) • fderiv ℝ (pointChargePotential A ζ 1) X := by
        rw [hfun]
        exact ((differentiableAt_pointChargePotential A ζ 1 hX_dom).hasFDerivAt.const_mul
          (c / (4 * Real.pi))).fderiv
      rw [hfd, ContinuousLinearMap.smul_comp, smul_eq_zero, or_iff_right hc']
    rw [hC_eq]
    exact ⟨hC1_fin, hC1_card, hN_le⟩
  · intro hN X hXL
    rw [tauCeti_pointChargePotential_eq, hzero hN X hXL, mul_zero]

end MainTheorem

/-! ### 4. Sharpness and intended-domain non-vacuity -/

section SharpnessAndNonVacuity

private lemma inner_single_single_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.single, hij]

private lemma sharp_line_setup {d N : ℕ} (hd : 2 ≤ d) (a : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' 0 (ℝ ∙ e₀)
    let A : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ a j • e₀ + ε • e₁
    ∃ (_ : Nonempty L) (γ : ℝ ≃ᵃⁱ[ℝ] L),
      Module.finrank ℝ L.direction = 1 ∧
      (∀ t : ℝ, (γ t : EuclideanSpace ℝ (Fin d)) = t • e₀) ∧
      Disjoint (Set.range A) (L : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ j, lineProfileCoord γ (A j) = a j ∧ lineProfileDist L (A j) = ε) := by
  intro i₀ i₁ e₀ e₁ L A
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hL_ne : Nonempty L := ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩⟩
  have : Nonempty L := hL_ne
  have hdir : L.direction = ℝ ∙ e₀ := AffineSubspace.direction_mk' 0 (ℝ ∙ e₀)
  have hfinrank : Module.finrank ℝ L.direction = 1 := by
    rw [hdir]; exact finrank_span_singleton he₀_ne
  let p₀ : L := ⟨0, AffineSubspace.self_mem_mk' _ _⟩
  let u : L.direction := ⟨e₀, hdir ▸ Submodule.mem_span_singleton_self e₀⟩
  have hu_span : ∀ w : L.direction, ∃ c : ℝ, c • u = w := fun w ↦ by
    have hw : (w : EuclideanSpace ℝ (Fin d)) ∈ ℝ ∙ e₀ := hdir ▸ w.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨c, Subtype.ext hc⟩
  let γ : ℝ ≃ᵃⁱ[ℝ] L := lineIsometryEquiv L p₀ u he₀_norm hu_span
  have hγ_coe : ∀ t : ℝ, (γ t : EuclideanSpace ℝ (Fin d)) = t • e₀ := fun t ↦ by
    change (t • e₀) + 0 = t • e₀
    rw [add_zero]
  have hdisj : Disjoint (Set.range A) (L : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Set.disjoint_left]
    rintro X ⟨j, rfl⟩ hXL
    have hmem : A j ∈ L.direction := by
      have h0mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ L := AffineSubspace.self_mem_mk' _ _
      simpa using L.vsub_mem_direction hXL h0mem
    rw [hdir, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hi1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₁) hc
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, A, e₀, e₁, EuclideanSpace.single,
      PiLp.single_apply, hi_ne.symm, ↓reduceIte, mul_zero, zero_add, mul_one] at hi1
    linarith
  have hprof : ∀ j, lineProfileCoord γ (A j) = a j ∧ lineProfileDist L (A j) = ε := fun j ↦ by
    have ha_dir : a j • e₀ ∈ L.direction := hdir ▸ Submodule.mem_span_singleton.mpr ⟨a j, rfl⟩
    have horth : ε • e₁ ∈ L.directionᗮ := by
      rw [hdir, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
        inner_single_single_zero hi_ne, mul_zero]
    have hzero : L.direction.starProjection (ε • e₁) = 0 :=
      LinearMap.mem_ker.mp ((Submodule.ker_starProjection L.direction).symm ▸ horth)
    have hproj_eq : L.direction.starProjection (A j) = a j • e₀ := by
      dsimp only [A]
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr ha_dir, hzero, add_zero]
    refine ⟨?_, ?_⟩
    · apply γ.injective
      apply Subtype.ext
      rw [coe_apply_lineProfileCoord γ (A j), hγ_coe 0, zero_smul, zero_add, sub_zero, hproj_eq,
        hγ_coe (a j)]
    · rw [lineProfileDist_eq_norm_sub_starProjection L (A j) p₀]
      change ‖(A j - 0) - L.direction.starProjection (A j - 0)‖ = ε
      rw [sub_zero, hproj_eq]
      have hdiff : A j - a j • e₀ = ε • e₁ := by simp [A]
      rw [hdiff, norm_smul, Real.norm_of_nonneg hε.le, he₁_norm, mul_one]
  exact ⟨hL_ne, γ, hfinrank, hγ_coe, hdisj, hprof⟩

private lemma sharp_lineReducedCount {d N : ℕ} (hd : 2 ≤ d) {a : Fin N → ℝ}
    (ha : Function.Injective a) {ε : ℝ} (hε : 0 < ε) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      AffineSubspace.mk' 0 (ℝ ∙ EuclideanSpace.single i₀ 1)
    let A : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ a j • EuclideanSpace.single i₀ 1 + ε • EuclideanSpace.single i₁ 1
    have : Nonempty L := ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩⟩
    lineReducedCount L A (fun _ ↦ 1) = N := by
  intro i₀ i₁ L A _
  obtain ⟨_, γ, _, _, _, hprof⟩ := sharp_line_setup hd a hε
  rw [lineReducedCount_eq_reducedCount γ A (fun _ ↦ 1)]
  have ha_eq : (fun j ↦ lineProfileCoord γ (A j)) = a := funext fun j ↦ (hprof j).1
  have hb_eq : (fun j ↦ lineProfileDist L (A j)) = fun _ ↦ ε := funext fun j ↦ (hprof j).2
  rw [ha_eq, hb_eq, reducedCount_def, reducedCharges_def]
  have hcomb : ∀ j : Fin N, combineProfiles a (fun _ ↦ ε) (fun _ ↦ 1) (a j, |ε|) ≠ 0 := fun j ↦ by
    rw [combineProfiles_def]
    have hterm : (∑ k : Fin N, if (a k, |ε|) = (a j, |ε|) then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro k _ hkj
        simp [ha.ne hkj]
    rw [hterm]
    exact one_ne_zero
  have hfilt : (Finset.univ.image fun j : Fin N ↦ (a j, |ε|)).filter
      (fun w ↦ combineProfiles a (fun _ ↦ ε) (fun _ ↦ 1) w ≠ 0) =
      Finset.univ.image fun j : Fin N ↦ (a j, |ε|) := by
    rw [Finset.filter_eq_self]
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact hcomb j
  rw [hfilt, Finset.card_image_of_injective _ fun j k hjk ↦ ha (congrArg Prod.fst hjk),
    Finset.card_fin]

private lemma sharp_deriv_formula {d N : ℕ} (hd : 2 ≤ d) (a : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : ℝ) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      AffineSubspace.mk' 0 (ℝ ∙ EuclideanSpace.single i₀ 1)
    let A : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ a j • EuclideanSpace.single i₀ 1 + ε • EuclideanSpace.single i₁ 1
    have : Nonempty L := ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩⟩
    ∀ (γ : ℝ ≃ᵃⁱ[ℝ] L), (∀ j, lineProfileCoord γ (A j) = a j ∧ lineProfileDist L (A j) = ε) →
      ∀ x : ℝ,
        (γ x : EuclideanSpace ℝ (Fin d)) ∈ pointChargeDomain A ∧
        deriv (fun t ↦ pointChargePotential A (fun _ ↦ 1) p (γ t : EuclideanSpace ℝ (Fin d))) x =
          -p * ∑ j : Fin N, (x - a j) * ((x - a j) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) := by
  intro i₀ i₁ L A _ γ hprof x
  have hdom : (γ x : EuclideanSpace ℝ (Fin d)) ∈ pointChargeDomain A := fun j hgx ↦ by
    have hsq := norm_sub_line_sq γ (A j) x
    rw [hgx, sub_self, norm_zero, zero_pow two_ne_zero, (hprof j).2] at hsq
    nlinarith [sq_nonneg (x - lineProfileCoord γ (A j)), sq_pos_of_pos hε]
  refine ⟨hdom, ?_⟩
  have hsum_eq : (fun t ↦ pointChargePotential A (fun _ ↦ 1) p (γ t : EuclideanSpace ℝ (Fin d))) =
      fun t ↦ ∑ j : Fin N, ((t - a j) ^ 2 + ε ^ 2) ^ (-p / 2) := by
    ext t
    rw [pointChargePotential_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : ‖(γ t : EuclideanSpace ℝ (Fin d)) - A j‖ ^ 2 = (t - a j) ^ 2 + ε ^ 2 := by
      rw [norm_sub_line_sq γ (A j) t, (hprof j).1, (hprof j).2]
    rw [one_mul, ← hsq, ← Real.rpow_natCast ‖(γ t : EuclideanSpace ℝ (Fin d)) - A j‖ 2,
      ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  rw [hsum_eq]
  have hterm : ∀ j : Fin N, HasDerivAt (fun t ↦ ((t - a j) ^ 2 + ε ^ 2) ^ (-p / 2))
      (-p * ((x - a j) * ((x - a j) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2))) x := fun j ↦ by
    have hpos : 0 < (x - a j) ^ 2 + ε ^ 2 := by linarith [sq_nonneg (x - a j), sq_pos_of_pos hε]
    have hquad : HasDerivAt (fun t ↦ (t - a j) ^ 2 + ε ^ 2) (2 * (x - a j)) x := by
      simpa using (((hasDerivAt_id x).sub_const (a j)).pow 2).add_const (ε ^ 2)
    have hpow := (Real.hasDerivAt_rpow_const (p := -p / 2) (Or.inl hpos.ne')).comp x hquad
    refine hpow.congr_deriv ?_
    rw [show -p / 2 - 1 = -(p + 2) / 2 by ring]; ring
  simpa [Finset.mul_sum] using (HasDerivAt.fun_sum fun j _ ↦ hterm j).deriv

private lemma sharp_offTerm_bound {p δ ε x aj : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hε : 0 < ε)
    (hx : δ / 2 ≤ |x - aj|) :
    |(x - aj) * ((x - aj) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2)| ≤ (δ / 2) ^ (-p - 1) := by
  have hrad2_pos : 0 < (x - aj) ^ 2 + ε ^ 2 := by positivity
  have habs : |x - aj| ≤ ((x - aj) ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (abs_nonneg (x - aj)), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hprod : ((x - aj) ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) *
      ((x - aj) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) =
      ((x - aj) ^ 2 + ε ^ 2) ^ (-(p + 1) / 2) := by
    rw [← Real.rpow_add hrad2_pos]
    congr 1; ring
  have hrpow_pos : 0 < ((x - aj) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) :=
    Real.rpow_pos_of_pos hrad2_pos _
  have hcmp : ((δ / 2) ^ 2) ≤ (x - aj) ^ 2 + ε ^ 2 := by
    have hsq : (δ / 2) ^ 2 ≤ (x - aj) ^ 2 := by
      rw [← sq_abs (x - aj)]
      exact sq_le_sq' (by linarith) hx
    linarith [sq_nonneg ε]
  have hrpow_le : ((x - aj) ^ 2 + ε ^ 2) ^ (-(p + 1) / 2) ≤ ((δ / 2) ^ 2) ^ (-(p + 1) / 2) :=
    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (half_pos hδ)) hcmp (by linarith)
  have hrpow_eq : ((δ / 2) ^ 2) ^ (-(p + 1) / 2) = (δ / 2) ^ (-p - 1) := by
    rw [← Real.rpow_natCast (δ / 2) 2, ← Real.rpow_mul (half_pos hδ).le, Nat.cast_ofNat]
    congr 1; ring
  rw [abs_mul, abs_of_pos hrpow_pos]
  exact (mul_le_mul_of_nonneg_right habs hrpow_pos.le).trans
    (hprod ▸ (hrpow_le.trans_eq hrpow_eq))

private lemma sharp_self_term {p ε s : ℝ} (hε : 0 < ε) (hs : s = 1 ∨ s = -1) :
    (s * ε) * ((s * ε) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) =
      s * (2 : ℝ) ^ (-(p + 2) / 2) * ε ^ (-p - 1) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : (s * ε) ^ 2 + ε ^ 2 = 2 * ε ^ 2 := by rw [mul_pow, hs2, one_mul]; ring
  have hmul : (2 * ε ^ 2) ^ (-(p + 2) / 2) = (2 : ℝ) ^ (-(p + 2) / 2) * (ε ^ 2) ^ (-(p + 2) / 2) :=
    Real.mul_rpow (by norm_num) (sq_nonneg ε)
  have heps : (ε ^ 2) ^ (-(p + 2) / 2) = ε ^ (-p - 2) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, Nat.cast_ofNat]
    congr 1; ring
  have hpow : ε * ε ^ (-p - 2) = ε ^ (-p - 1) := by
    conv_rhs => rw [show -p - 1 = 1 + (-p - 2) by ring, Real.rpow_add hε, Real.rpow_one]
  rw [hsq, hmul, heps]
  calc (s * ε) * ((2 : ℝ) ^ (-(p + 2) / 2) * ε ^ (-p - 2))
      = s * (2 : ℝ) ^ (-(p + 2) / 2) * (ε * ε ^ (-p - 2)) := by ring
    _ = s * (2 : ℝ) ^ (-(p + 2) / 2) * ε ^ (-p - 1) := by rw [hpow]

private lemma sharp_deriv_sign_at_pm {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 0 < p)
    {a : Fin N → ℝ} (ha : StrictMono a) :
    let δ : ℝ := Finset.univ.inf' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin (N - 1))).Nonempty)
      (fun j ↦ a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩)
    let M : ℝ := (N : ℝ) * (δ / 2) ^ (-p - 1)
    let ε : ℝ := min (δ / 3) ((M / (2 : ℝ) ^ (-(p + 2) / 2) + 1) ^ (-1 / (p + 1)))
    0 < δ ∧ 0 < ε ∧ 2 * ε < δ ∧
    (∀ j : Fin (N - 1), δ ≤ a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩) ∧
    (∀ j k : Fin N, k ≠ j → δ ≤ |a k - a j|) ∧
    (∀ j : Fin N,
      0 < -p * ∑ k : Fin N, ((a j - ε) - a k) *
        (((a j - ε) - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) ∧
      -p * ∑ k : Fin N, ((a j + ε) - a k) *
        (((a j + ε) - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) < 0) := by
  intro δ M ε
  have hne : (Finset.univ : Finset (Fin (N - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun j _ ↦
    sub_pos.mpr (ha (Fin.mk_lt_mk.mpr (by omega)))
  have hM : 0 ≤ M := by positivity
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (-(p + 2) / 2) := by positivity
  have hbase : 0 < M / (2 : ℝ) ^ (-(p + 2) / 2) + 1 := by positivity
  have hε : 0 < ε := lt_min (div_pos hδ (by norm_num)) (Real.rpow_pos_of_pos hbase _)
  have h2ε : 2 * ε < δ := by
    have hε_le : ε ≤ δ / 3 := min_le_left _ _
    linarith
  have hδ_le : ∀ j : Fin (N - 1), δ ≤ a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩ := fun j ↦
    Finset.inf'_le (fun i : Fin (N - 1) ↦ a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩)
      (Finset.mem_univ j)
  have hgap : ∀ j k : Fin N, k ≠ j → δ ≤ |a k - a j| := fun j k hkj ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hlt
    · have hadj : a ⟨k.1 + 1, by omega⟩ ≤ a j := ha.monotone (Fin.mk_le_mk.mpr hlt)
      have hstep := hδ_le ⟨k.1, by omega⟩
      have hk_neg : a k - a j < 0 := sub_neg.mpr (ha (Fin.mk_lt_mk.mpr hlt))
      rw [abs_of_neg hk_neg]
      linarith
    · have hadj : a j ≤ a ⟨k.1 - 1, by omega⟩ := ha.monotone (Fin.mk_le_mk.mpr (by omega))
      have hstep := hδ_le ⟨k.1 - 1, by omega⟩
      have hk_eq : (⟨(⟨k.1 - 1, by omega⟩ : Fin (N - 1)).1 + 1, by omega⟩ : Fin N) = k :=
        Fin.ext (by dsimp; omega)
      have hstep' : δ ≤ a k - a ⟨k.1 - 1, by omega⟩ := by simpa only [hk_eq] using hstep
      have hk_pos : 0 < a k - a j := sub_pos.mpr (ha (Fin.mk_lt_mk.mpr hlt))
      rw [abs_of_pos hk_pos]
      linarith
  have hdom_eps : (2 : ℝ) ^ (-(p + 2) / 2) * ε ^ (-p - 1) > M := by
    have hε_le2 : ε ≤ (M / (2 : ℝ) ^ (-(p + 2) / 2) + 1) ^ (-1 / (p + 1)) := min_le_right _ _
    have hpow_ge : ((M / (2 : ℝ) ^ (-(p + 2) / 2) + 1) ^ (-1 / (p + 1))) ^ (-p - 1) ≤
        ε ^ (-p - 1) :=
      Real.rpow_le_rpow_of_nonpos hε hε_le2 (by linarith)
    have hbase_pow : ((M / (2 : ℝ) ^ (-(p + 2) / 2) + 1) ^ (-1 / (p + 1))) ^ (-p - 1) =
        M / (2 : ℝ) ^ (-(p + 2) / 2) + 1 := by
      have hp1 : p + 1 ≠ 0 := by linarith
      rw [← Real.rpow_mul hbase.le,
        show (-1 / (p + 1)) * (-p - 1) = 1 by field_simp [hp1]; ring,
        Real.rpow_one]
    have heps_gt : M / (2 : ℝ) ^ (-(p + 2) / 2) < ε ^ (-p - 1) := by linarith [hbase_pow ▸ hpow_ge]
    calc M = (2 : ℝ) ^ (-(p + 2) / 2) * (M / (2 : ℝ) ^ (-(p + 2) / 2)) :=
          (mul_div_cancel₀ _ hpow2.ne').symm
      _ < (2 : ℝ) ^ (-(p + 2) / 2) * ε ^ (-p - 1) := mul_lt_mul_of_pos_left heps_gt hpow2
  refine ⟨hδ, hε, h2ε, hδ_le, hgap, fun j ↦ ⟨?_, ?_⟩⟩
  · have hrest : |∑ k ∈ Finset.univ.erase j,
        ((a j - ε - a k) * ((a j - ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2))| ≤ M := by
      calc |∑ k ∈ Finset.univ.erase j,
            ((a j - ε - a k) * ((a j - ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2))|
          ≤ ∑ k ∈ Finset.univ.erase j,
              |(a j - ε - a k) * ((a j - ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.univ.erase j, (δ / 2) ^ (-p - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ sharp_offTerm_bound hp hδ hε ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have htri := abs_sub_abs_le_abs_sub (a k - a j) (-ε)
            rw [sub_neg_eq_add, abs_neg, abs_of_pos hε] at htri
            have hsw : |a j - ε - a k| = |a k - a j + ε| := by
              rw [← abs_neg (a j - ε - a k)]; congr 1; ring
            rw [hsw]
            linarith [hgap j k hkj]
        _ ≤ M := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_erase_le.trans_eq (Finset.card_fin N)))
              (by positivity)
    have hsplit : ∑ k : Fin N, (a j - ε - a k) * ((a j - ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) =
        -(2 : ℝ) ^ (-(p + 2) / 2) * ε ^ (-p - 1) +
        ∑ k ∈ Finset.univ.erase j,
          (a j - ε - a k) * ((a j - ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [show a j - ε - a j = (-1 : ℝ) * ε by ring, sharp_self_term (p := p) hε (Or.inr rfl)]
      ring
    have hsum_neg : ∑ k : Fin N,
        (a j - ε - a k) * ((a j - ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) < 0 := by
      linarith [hsplit, (abs_le.mp hrest).2]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hp) hsum_neg
  · have hrest : |∑ k ∈ Finset.univ.erase j,
        ((a j + ε - a k) * ((a j + ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2))| ≤ M := by
      calc |∑ k ∈ Finset.univ.erase j,
            ((a j + ε - a k) * ((a j + ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2))|
          ≤ ∑ k ∈ Finset.univ.erase j,
              |(a j + ε - a k) * ((a j + ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.univ.erase j, (δ / 2) ^ (-p - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ sharp_offTerm_bound hp hδ hε ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have htri := abs_sub_abs_le_abs_sub (a k - a j) ε
            rw [abs_of_pos hε] at htri
            have hsw : |a j + ε - a k| = |a k - a j - ε| := by
              rw [← abs_neg (a j + ε - a k)]; congr 1; ring
            rw [hsw]
            linarith [hgap j k hkj]
        _ ≤ M := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_erase_le.trans_eq (Finset.card_fin N)))
              (by positivity)
    have hsplit : ∑ k : Fin N, (a j + ε - a k) * ((a j + ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) =
        (2 : ℝ) ^ (-(p + 2) / 2) * ε ^ (-p - 1) +
        ∑ k ∈ Finset.univ.erase j,
          (a j + ε - a k) * ((a j + ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [show a j + ε - a j = (1 : ℝ) * ε by ring, sharp_self_term (p := p) hε (Or.inl rfl)]
      ring
    have hsum_pos : 0 < ∑ k : Fin N,
        (a j + ε - a k) * ((a j + ε - a k) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) := by
      linarith [hsplit, (abs_le.mp hrest).1]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hsum_pos

/-- **Sharpness in `ℝ^d` (`d ≥ 2`, general `N ≥ 1`, arbitrary nodes)**:
for every `2 ≤ d`, `1 ≤ N`, `0 < p`, and strictly increasing `a : Fin N → ℝ`, there exists `ε > 0`
such that placing `N` equal positive charges of strength `1` at `a j • e₀ + ε • e₁` (strictly
disjoint from the `x`-axis `L = ℝ ∙ e₀`) yields `lineReducedCount L A ζ = N` and **exact**
critical-point cardinality `2 * N - 1` along `L`. -/
theorem sharpness_equal_positive_charges {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) {p : ℝ}
    (hp : 0 < p) {a : Fin N → ℝ} (ha : StrictMono a) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' 0 (ℝ ∙ e₀)
    have : Nonempty L := ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩⟩
    ∃ ε : ℝ, 0 < ε ∧
      let A : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ a j • e₀ + ε • e₁
      let ζ : Fin N → ℝ := fun _ ↦ 1
      let C : Set (EuclideanSpace ℝ (Fin d)) :=
        {X ∈ (L : Set (EuclideanSpace ℝ (Fin d))) |
          X ∈ pointChargeDomain A ∧
            (fderiv ℝ (pointChargePotential A ζ p) X).comp L.direction.subtypeL = 0}
      Disjoint (Set.range A) (L : Set (EuclideanSpace ℝ (Fin d))) ∧
      (∀ j, 0 < ζ j) ∧
      lineReducedCount L A ζ = N ∧
      C.Finite ∧ C.ncard = 2 * N - 1 := by
  intro i₀ i₁ e₀ e₁ L _
  by_cases hN1 : N = 1
  · subst hN1
    obtain ⟨_, γ, hfinrank, hγ_coe, hdisj, hprof⟩ := sharp_line_setup hd a zero_lt_one
    refine ⟨1, zero_lt_one, ?_⟩
    intro A ζ C
    refine ⟨hdisj, fun _ ↦ zero_lt_one,
      sharp_lineReducedCount hd ha.injective zero_lt_one, ?_⟩
    have hfinrankL : Module.finrank ℝ L.direction = 1 := hfinrank
    have hNcount : lineReducedCount L A ζ = 1 :=
      sharp_lineReducedCount hd ha.injective zero_lt_one
    obtain ⟨hC_fin, hC_le, _⟩ := (main_theorem_intrinsic hp hfinrankL A ζ).1 hNcount.ge
    change C.Finite at hC_fin
    change C.ncard ≤ 2 * lineReducedCount L A ζ - 1 at hC_le
    have hmem : (γ (a 0) : EuclideanSpace ℝ (Fin d)) ∈ C := by
      have ⟨hdom, hder⟩ := sharp_deriv_formula hd a zero_lt_one p γ hprof (a 0)
      have hder0 : deriv (fun t ↦ pointChargePotential A ζ p (γ t : EuclideanSpace ℝ (Fin d)))
          (a 0) = 0 := by
        rw [hder]
        simp
      exact ⟨(γ (a 0)).2, hdom,
        (fderiv_comp_subtypeL_eq_zero_iff_deriv_line_eq_zero γ A ζ p hdom).mpr hder0⟩
    have h1_le : 1 ≤ C.ncard := (Set.ncard_pos hC_fin).mpr ⟨_, hmem⟩
    rw [hNcount] at hC_le
    exact ⟨hC_fin, by omega⟩
  · have hN2 : 2 ≤ N := by omega
    let δ : ℝ := Finset.univ.inf' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin (N - 1))).Nonempty)
      (fun j ↦ a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩)
    let M : ℝ := (N : ℝ) * (δ / 2) ^ (-p - 1)
    let ε : ℝ := min (δ / 3) ((M / (2 : ℝ) ^ (-(p + 2) / 2) + 1) ^ (-1 / (p + 1)))
    obtain ⟨hδ, hε, h2ε, _, _, hsign⟩ := sharp_deriv_sign_at_pm hN2 hp ha
    obtain ⟨_, γ, hfinrank, _, hdisj, hprof⟩ := sharp_line_setup hd a hε
    refine ⟨ε, hε, ?_⟩
    intro A ζ C
    refine ⟨hdisj, fun _ ↦ zero_lt_one, sharp_lineReducedCount hd ha.injective hε, ?_⟩
    have hfinrankL : Module.finrank ℝ L.direction = 1 := hfinrank
    have hNcount : lineReducedCount L A ζ = N := sharp_lineReducedCount hd ha.injective hε
    obtain ⟨hC_fin, hC_le, _⟩ :=
      (main_theorem_intrinsic hp hfinrankL A ζ).1 (by rw [hNcount]; omega)
    change C.Finite at hC_fin
    change C.ncard ≤ 2 * lineReducedCount L A ζ - 1 at hC_le
    let f : ℝ → ℝ :=
      fun x ↦ deriv (fun t ↦ pointChargePotential A ζ p (γ t : EuclideanSpace ℝ (Fin d))) x
    have hf_eq : f = fun x ↦
        -p * ∑ j : Fin N, (x - a j) * ((x - a j) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2) :=
      funext fun x ↦ (sharp_deriv_formula hd a hε p γ hprof x).2
    have hsum_cont : ∀ s : Finset (Fin N),
        Continuous (fun x : ℝ ↦ ∑ j ∈ s, (x - a j) * ((x - a j) ^ 2 + ε ^ 2) ^ (-(p + 2) / 2)) :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact Continuous.add (Continuous.mul (by fun_prop)
            (Continuous.rpow_const (by fun_prop) fun x ↦
              Or.inl (by linarith [sq_nonneg (x - a j), sq_pos_of_pos hε]))) ih
    have hf_cont : Continuous f := by
      rw [hf_eq]
      exact continuous_const.mul (hsum_cont Finset.univ)
    have hroot1 : ∀ j : Fin N, ∃ x ∈ Set.Ioo (a j - ε) (a j + ε), f x = 0 := fun j ↦ by
      have h0 : (0 : ℝ) ∈ Set.Ioo (f (a j + ε)) (f (a j - ε)) := by
        rw [hf_eq]
        exact ⟨(hsign j).2, (hsign j).1⟩
      exact intermediate_value_Ioo' (by linarith) hf_cont.continuousOn h0
    have hroot2 : ∀ j : Fin (N - 1),
        ∃ x ∈ Set.Ioo (a ⟨j.1, by omega⟩ + ε) (a ⟨j.1 + 1, by omega⟩ - ε), f x = 0 := fun j ↦ by
      have hgap_j : δ ≤ a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩ :=
        Finset.inf'_le (fun i : Fin (N - 1) ↦ a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩)
          (Finset.mem_univ j)
      have hle : a ⟨j.1, by omega⟩ + ε ≤ a ⟨j.1 + 1, by omega⟩ - ε := by linarith
      have h0 : (0 : ℝ) ∈ Set.Ioo (f (a ⟨j.1, by omega⟩ + ε)) (f (a ⟨j.1 + 1, by omega⟩ - ε)) := by
        rw [hf_eq]
        exact ⟨(hsign ⟨j.1, by omega⟩).2, (hsign ⟨j.1 + 1, by omega⟩).1⟩
      exact intermediate_value_Ioo hle hf_cont.continuousOn h0
    choose r₁ hr₁_mem hr₁_eq using hroot1
    choose r₂ hr₂_mem hr₂_eq using hroot2
    let r : Fin N ⊕ Fin (N - 1) → ℝ := Sum.elim r₁ r₂
    have hr_inj : Function.Injective r := by
      have hmono₁ (j₁ j₂ : Fin N) (hj : j₁ < j₂) : r₁ j₁ < r₁ j₂ := by
        have haj : a j₁ + ε ≤ a j₂ - ε := by
          have ha_le : a ⟨j₁.1 + 1, by omega⟩ ≤ a j₂ := ha.monotone (Fin.mk_le_mk.mpr hj)
          have hgap_j : δ ≤ a ⟨j₁.1 + 1, by omega⟩ - a j₁ :=
            Finset.inf'_le (fun i : Fin (N - 1) ↦ a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩)
              (Finset.mem_univ ⟨j₁.1, by omega⟩)
          linarith
        exact (hr₁_mem j₁).2.trans (haj.trans_lt (hr₁_mem j₂).1)
      have hmono₂ (j₁ j₂ : Fin (N - 1)) (hj : j₁ < j₂) : r₂ j₁ < r₂ j₂ := by
        have haj : a ⟨j₁.1 + 1, by omega⟩ - ε < a ⟨j₂.1, by omega⟩ + ε := by
          have ha_le : a ⟨j₁.1 + 1, by omega⟩ ≤ a ⟨j₂.1, by omega⟩ :=
            ha.monotone (Fin.mk_le_mk.mpr hj)
          linarith
        exact (hr₂_mem j₁).2.trans (haj.trans (hr₂_mem j₂).1)
      have hcross (j₁ : Fin N) (j₂ : Fin (N - 1)) : r₁ j₁ ≠ r₂ j₂ := fun heq ↦ by
        rcases le_or_gt j₁.1 j₂.1 with hle | hlt
        · have haj : a j₁ ≤ a ⟨j₂.1, by omega⟩ := ha.monotone (Fin.mk_le_mk.mpr hle)
          linarith [(hr₁_mem j₁).2, (hr₂_mem j₂).1]
        · have haj : a ⟨j₂.1 + 1, by omega⟩ ≤ a j₁ := ha.monotone (Fin.mk_le_mk.mpr hlt)
          linarith [(hr₂_mem j₂).2, (hr₁_mem j₁).1]
      intro u₁ u₂ hu
      rcases u₁ with j₁ | j₁ <;> rcases u₂ with j₂ | j₂
      · congr 1
        rcases lt_trichotomy j₁ j₂ with h | rfl | h
        · exact absurd hu (hmono₁ j₁ j₂ h).ne
        · rfl
        · exact absurd hu.symm (hmono₁ j₂ j₁ h).ne
      · exact absurd hu (hcross j₁ j₂)
      · exact absurd hu.symm (hcross j₂ j₁)
      · congr 1
        rcases lt_trichotomy j₁ j₂ with h | rfl | h
        · exact absurd hu (hmono₂ j₁ j₂ h).ne
        · rfl
        · exact absurd hu.symm (hmono₂ j₂ j₁ h).ne
    let emb : Fin N ⊕ Fin (N - 1) → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ (γ (r s) : EuclideanSpace ℝ (Fin d))
    have hemb_inj : Function.Injective emb := fun s₁ s₂ h ↦
      hr_inj (γ.injective (Subtype.ext h))
    have hemb_mem : ∀ s : Fin N ⊕ Fin (N - 1), emb s ∈ C := fun s ↦ by
      have hdom := (sharp_deriv_formula hd a hε p γ hprof (r s)).1
      have hder0 : f (r s) = 0 := by rcases s with j | j <;> simp [r, hr₁_eq, hr₂_eq]
      exact ⟨(γ (r s)).2, hdom,
        (fderiv_comp_subtypeL_eq_zero_iff_deriv_line_eq_zero γ A ζ p hdom).mpr hder0⟩
    have himg_sub : (Set.range emb) ⊆ C := by
      rintro X ⟨s, rfl⟩
      exact hemb_mem s
    have hcard_ge : 2 * N - 1 ≤ C.ncard := by
      have hrange_card : (Set.range emb).ncard = 2 * N - 1 := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hemb_inj, Set.ncard_univ,
          Nat.card_sum, Nat.card_fin, Nat.card_fin]
        omega
      rw [← hrange_card]
      exact Set.ncard_le_ncard himg_sub hC_fin
    rw [hNcount] at hC_le
    exact ⟨hC_fin, by omega⟩

/-- **Sharpness in `ℝ^3`**: specialization of `sharpness_equal_positive_charges` to charges at
`!₂[a j, ε, 0]` and the `x`-axis `L ⊆ ℝ^3`. -/
theorem sharpness_equal_positive_charges_three {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p)
    {a : Fin N → ℝ} (ha : StrictMono a) :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := AffineSubspace.mk' 0 (ℝ ∙ e₀)
    have : Nonempty L := ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩⟩
    ∃ ε : ℝ, 0 < ε ∧
      let A : Fin N → EuclideanSpace ℝ (Fin 3) := fun j ↦ !₂[a j, ε, 0]
      let ζ : Fin N → ℝ := fun _ ↦ 1
      let C : Set (EuclideanSpace ℝ (Fin 3)) :=
        {X ∈ (L : Set (EuclideanSpace ℝ (Fin 3))) |
          X ∈ pointChargeDomain A ∧
            (fderiv ℝ (pointChargePotential A ζ p) X).comp L.direction.subtypeL = 0}
      Disjoint (Set.range A) (L : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ j, 0 < ζ j) ∧
      lineReducedCount L A ζ = N ∧
      C.Finite ∧ C.ncard = 2 * N - 1 := by
  intro e₀ L _
  obtain ⟨ε, hε, hdisj, hpos, hcount, hfin, hcard⟩ :=
    sharpness_equal_positive_charges (by norm_num : 2 ≤ 3) hN hp ha
  have hA : (fun j : Fin N ↦ !₂[a j, ε, 0]) =
      fun j : Fin N ↦ a j • EuclideanSpace.single (0 : Fin 3) 1 +
        ε • EuclideanSpace.single (1 : Fin 3) 1 := by
    ext j i
    fin_cases i <;> simp
  refine ⟨ε, hε, ?_⟩
  dsimp only
  rw [hA]
  exact ⟨hdisj, hpos, hcount, hfin, hcard⟩

/-- **Sharpness at integer nodes `a j = j`**: for every `d ≥ 2`, `N ≥ 1`, and `p > 0`, unit
positive charges at `(j, ε, 0, ...)` realize the exact upper bound `2 * N - 1`. -/
theorem sharpness_standard_nodes {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' 0 (ℝ ∙ e₀)
    have : Nonempty L := ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩⟩
    ∃ ε : ℝ, 0 < ε ∧
      let A : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ (j : ℝ) • e₀ + ε • e₁
      let ζ : Fin N → ℝ := fun _ ↦ 1
      let C : Set (EuclideanSpace ℝ (Fin d)) :=
        {X ∈ (L : Set (EuclideanSpace ℝ (Fin d))) |
          X ∈ pointChargeDomain A ∧
            (fderiv ℝ (pointChargePotential A ζ p) X).comp L.direction.subtypeL = 0}
      Disjoint (Set.range A) (L : Set (EuclideanSpace ℝ (Fin d))) ∧
      lineReducedCount L A ζ = N ∧ C.Finite ∧ C.ncard = 2 * N - 1 := by
  have ha : StrictMono (fun j : Fin N ↦ (j : ℝ)) := fun j k hjk ↦ Nat.cast_lt.mpr hjk
  obtain ⟨ε, hε, hdisj, _, hcount, hfin, hcard⟩ := sharpness_equal_positive_charges hd hN hp ha
  exact ⟨ε, hε, hdisj, hcount, hfin, hcard⟩

/-- Intended-domain non-vacuity witness for `main_theorem_intrinsic` (`N = 2`, `d = 3`, `p = 1`,
showing a concrete non-degenerate configuration achieving `2 * N - 1 = 3` critical points). -/
theorem nonvacuity_main_theorem_pos :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := AffineSubspace.mk' 0 (ℝ ∙ e₀)
    have : Nonempty L := ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩⟩
    ∃ (A : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ζ : Fin 2 → ℝ),
      lineReducedCount L A ζ = 2 ∧
      {X ∈ (L : Set (EuclideanSpace ℝ (Fin 3))) |
        X ∈ pointChargeDomain A ∧
          (fderiv ℝ (pointChargePotential A ζ 1) X).comp L.direction.subtypeL = 0}.ncard = 3 := by
  obtain ⟨ε, _, _, hcount, _, hcard⟩ :=
    sharpness_standard_nodes (d := 3) (N := 2) (by norm_num) (by norm_num) (p := 1) zero_lt_one
  exact ⟨_, _, hcount, hcard⟩

/-- Intended-domain non-vacuity witness for the cancelling `N = 0` branch of
`main_theorem_intrinsic` (`n = 2` nonzero charges at distinct points off `L` having the same
`(a, |b|)` profile and cancelling strengths `1, -1`). -/
theorem nonvacuity_main_theorem_zero :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := AffineSubspace.mk' 0 (ℝ ∙ e₀)
    have : Nonempty L := ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩⟩
    ∃ (A' : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ζ : Fin 2 → ℝ),
      Pairwise (fun i j ↦ A' i ≠ A' j) ∧ (∀ j, ζ j ≠ 0) ∧
      lineReducedCount L A' ζ = 0 ∧
      ∀ X ∈ (L : Set (EuclideanSpace ℝ (Fin 3))), pointChargePotential A' ζ 1 X = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := AffineSubspace.mk' 0 (ℝ ∙ e₀)
  have : Nonempty L := ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩⟩
  let A' : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun j ↦ if j = 0 then e₁ else -e₁
  let ζ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else -1
  have hL : Module.finrank ℝ L.direction = 1 := by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp [e₀] at h0)
  have hpw : Pairwise (fun i j ↦ A' i ≠ A' j) := fun i j hij heq ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
      simp [A', e₁] at h1; linarith
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
      simp [A', e₁] at h1; linarith
  have hζ : ∀ j, ζ j ≠ 0 := fun j ↦ by fin_cases j <;> simp [ζ]
  have hdir : L.direction = ℝ ∙ e₀ := AffineSubspace.direction_mk' 0 (ℝ ∙ e₀)
  have horth : e₁ ∈ L.directionᗮ := by
    rw [hdir, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_single_single_zero (by decide : (0 : Fin 3) ≠ 1)
  have hproj (j : Fin 2) : L.direction.starProjection (A' j) = 0 := by
    have hmem : A' j ∈ L.directionᗮ := by
      fin_cases j
      · simpa [A'] using horth
      · simpa [A'] using L.directionᗮ.neg_mem horth
    exact LinearMap.mem_ker.mp ((Submodule.ker_starProjection L.direction).symm ▸ hmem)
  have hdist (j : Fin 2) : lineProfileDist L (A' j) = 1 := by
    rw [lineProfileDist_eq_norm_sub_starProjection L (A' j)
      ⟨0, AffineSubspace.self_mem_mk' _ _⟩]
    change ‖(A' j - 0) - L.direction.starProjection (A' j - 0)‖ = 1
    rw [sub_zero, hproj j, sub_zero]
    fin_cases j <;> simp [A', e₁, PiLp.norm_single]
  have hcount : lineReducedCount L A' ζ = 0 := by
    classical
    rw [lineReducedCount_def, lineReducedCharges_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    have hw_eq (k : Fin 2) :
        (L.direction.starProjection (A' k), lineProfileDist L (A' k)) =
          (L.direction.starProjection (A' j), lineProfileDist L (A' j)) := by
      rw [hproj k, hproj j, hdist k, hdist j]
    rw [not_not, lineCombineProfiles_def, Fin.sum_univ_two]
    simp [hw_eq, ζ]
  exact ⟨A', ζ, hpw, hζ, hcount, (main_theorem_intrinsic zero_lt_one hL A' ζ).2 hcount⟩

end SharpnessAndNonVacuity

end Papers.arxiv_2609_00336

end
