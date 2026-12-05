module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Nie, "(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces",
arXiv:2610.12165, https://arxiv.org/abs/2610.12165. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2610_12165.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2610_12165.Barriers
import Papers.arxiv_2610_12165.Preliminaries
import TauCeti.Analysis.Convex.MongeAmpere.Affine

/-!
# Finite Slopes at Boundary Points of Exterior Cones (Section 5.2, Theorem B(1))

Formalization of Section 5.2, Theorem B part (1), and the codimension-one frontier-distance
consequence in
Section 1.3 of Xin Nie, *(In)finiteness of slopes for Monge-Ampère
equations at flat boundary pieces* (arXiv:2610.12165):

1. **Subspace-distance regime**: for `0 ≤ d < n` (in particular
   `n ≥ 2`), an affine convex cone `Γ ⊆ ℝⁿ` with `d`-dimensional ridge `L`, a bounded convex domain
   `Ω ⊆ Γ`, a boundary point `x₀ ∈ ∂Ω ∩ L`, `α > 2d - n`, and `M > 0`, any convex function
   `u ∈ C(closure Ω)` vanishing on `∂Ω` and satisfying `det D²u ≤ M dist(·, L)^α` in `Ω` admits
   a supporting plane at `x₀` (`HasFiniteSlope Ω u x₀`). The proof splits `ℝⁿ = ℝᵈ × ℝⁿ⁻ᵈ` along
   `L`, perturbs the Pogorelov-type barrier `f(y, z) = (‖y‖² + Λ) ‖z‖^β` by a linear term
   `-C ⟪ξ, z⟫` directed along a strictly separating unit functional `ξ` of the proper transverse
   cone `Γ₀`, and applies the Monge–Ampère comparison principle.
2. **Negative-potential regime**: under the same geometric
   assumptions, any convex `u ∈ C(closure Ω)` vanishing on `∂Ω` with `u < 0` in `Ω` and
   `det D²u ≤ M (-u)^α` in `Ω` (`α > 2d - n`) has finite slope at `x₀`. The exponent `α` is
   first reduced to `α₀ < n`, a two-sided comparability `-C ‖z‖ ≤ v(y, z) ≤ -C₂ ‖z‖` is
   established for `v(y, z) = f(y, z) - (2 C₂ / C₁) ⟪ξ, z⟫`, and a positive multiple `λ v` is
   compared against `u` via the subcritical comparison principle
   (`subcritical_comparison_principle`).
3. **Codimension-one frontier-distance corollary (`d = n - 1`)**: when `n ≥ 2`, `d = n - 1`, and
   `α > n - 2 ≥ 0`, every boundary point `x₀ ∈ ∂Ω` admits a supporting half-space with
   `(n - 1)`-dimensional ridge `L` and `dist(·, ∂Ω)^α ≤ dist(·, L)^α`, so
   `det D²u ≤ M dist(·, ∂Ω)^α` implies finite slope everywhere on `∂Ω`.

## Main declarations

* `Papers.arxiv_2610_12165.theorem_B_part1_dist_subspace`:
  Theorem B(1) for `det D²u ≤ M dist(·, L)^α`.
* `Papers.arxiv_2610_12165.theorem_B_part1_neg_u`:
  Theorem B(1) for `u < 0` and `det D²u ≤ M (-u)^α`.
* `Papers.arxiv_2610_12165.theorem_B_part1`:
  Combined statement of Theorem B part (1).
* `Papers.arxiv_2610_12165.theorem_B_part1_frontier_dist_codim_one`:
  Codimension-one (`d = n - 1`) consequence for `det D²u ≤ M dist(·, ∂Ω)^α` (Section 1.3).

## Source correspondence

* `Infiniteness_of_slopes.tex` (`arXiv:2610.12165`),
  Section 1.2 (`\label{thm_B}` part `\label{item_thmB1}`, lines 372–385), Section 1.3
  (`\label{subsec_related}`, lines 434–439), and Section 5.2 (`\label{subsec_finiteslopeA}`,
  lines 1301–1393).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12165

open MeasureTheory Measure Set Filter Metric Module Bornology TauCeti
open scoped Topology ENNReal InnerProductSpace Pointwise

/-! ### 1. Auxiliary Helpers for Barrier Comparison on Split Domains -/

section Helpers

private abbrev ProdEuclid (d m : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))

private lemma prodEuclid_fst_snd_norm_lt {d m : ℕ} {R : ℝ} (hR : 0 < R)
    {p : ProdEuclid d m} (hp : p ∈ Metric.ball (0 : ProdEuclid d m) R) :
    ‖p.fst‖ < R ∧ ‖p.snd‖ < R := by
  rw [Metric.mem_ball, dist_zero_right] at hp
  have hsq : ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 < R ^ 2 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2]
    exact (sq_lt_sq₀ (norm_nonneg p) hR.le).2 hp
  refine ⟨?_, ?_⟩
  · have h1 : ‖p.fst‖ ^ 2 < R ^ 2 := by linarith [sq_nonneg ‖p.snd‖]
    exact (sq_lt_sq₀ (norm_nonneg p.fst) hR.le).1 h1
  · have h2 : ‖p.snd‖ ^ 2 < R ^ 2 := by linarith [sq_nonneg ‖p.fst‖]
    exact (sq_lt_sq₀ (norm_nonneg p.snd) hR.le).1 h2

private lemma barrierOne_nonneg_and_le_mul_norm {d m : ℕ} {Λ β R : ℝ}
    (hΛ : 0 < Λ) (hβ : 1 < β) (hR : 0 < R)
    {p : ProdEuclid d m} (hp1 : ‖p.fst‖ < R) (hp2 : ‖p.snd‖ < R) :
    0 ≤ barrierOne d m Λ β p ∧
      barrierOne d m Λ β p ≤ ((R ^ 2 + Λ) * R ^ (β - 1)) * ‖p.snd‖ := by
  rw [barrierOne_apply]
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne p.snd 0 with hz | hz
  · rw [hz, norm_zero, Real.zero_rpow (by linarith), mul_zero, mul_zero]
  · have hr_pos : 0 < ‖p.snd‖ := norm_pos_iff.2 hz
    have hfst_sq : ‖p.fst‖ ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (norm_nonneg p.fst) hR.le).2 hp1.le
    have hrpow_le : ‖p.snd‖ ^ (β - 1) ≤ R ^ (β - 1) :=
      Real.rpow_le_rpow hr_pos.le hp2.le (by linarith)
    have hrpow_split : ‖p.snd‖ ^ β = ‖p.snd‖ ^ (β - 1) * ‖p.snd‖ := by
      have h := Real.rpow_add_one hr_pos.ne' (β - 1)
      rwa [sub_add_cancel] at h
    rw [hrpow_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hrpow_le (Real.rpow_nonneg hr_pos.le _) (by positivity))
      hr_pos.le

private lemma barrierOne_sub_inner_props {d m : ℕ} {Λ β c : ℝ}
    (hβ : 1 < β) (ξ : EuclideanSpace ℝ (Fin m))
    {Ω' : Set (ProdEuclid d m)} [DecidablePred (· ∈ Ω')] (hΩ' : IsBoundedConvexDomain Ω')
    (hf_conv : ConvexOn ℝ (closure Ω') (barrierOne d m Λ β)) :
    ConvexOn ℝ Ω' (fun p ↦ barrierOne d m Λ β p - c * ⟪ξ, p.snd⟫_ℝ) ∧
      ContinuousOn (fun p ↦ barrierOne d m Λ β p - c * ⟪ξ, p.snd⟫_ℝ) (closure Ω') ∧
      TauCeti.mongeAmpereMeasure volume
          (fun p ↦ if p ∈ Ω' then ((barrierOne d m Λ β p - c * ⟪ξ, p.snd⟫_ℝ : ℝ) : EReal) else ⊤) =
        TauCeti.mongeAmpereMeasure volume
          (fun p ↦ if p ∈ Ω' then (barrierOne d m Λ β p : EReal) else ⊤) := by
  obtain ⟨hΩ'd, _⟩ := isBoundedConvexDomain_iff.1 hΩ'
  obtain ⟨hΩ'o, hΩ'c, _⟩ := isConvexDomain_iff.1 hΩ'd
  let sndM : ProdEuclid d m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
  let fstM : ProdEuclid d m →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
  let ℓ : ProdEuclid d m →ₗ[ℝ] ℝ :=
    (-c) • ((innerSL ℝ ξ).toLinearMap.comp sndM.toLinearMap)
  have hℓ_apply (p : ProdEuclid d m) : ℓ p = -c * ⟪ξ, p.snd⟫_ℝ := by
    simp [ℓ, sndM]
  have hf_cont : Continuous (barrierOne d m Λ β) := by
    have hfun : barrierOne d m Λ β = fun p : ProdEuclid d m ↦ (‖p.fst‖ ^ 2 + Λ) * ‖p.snd‖ ^ β :=
      funext (barrierOne_apply d m Λ β)
    rw [hfun]
    exact ((fstM.continuous.norm.pow 2).add continuous_const).mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ β)).comp sndM.continuous.norm)
  refine ⟨?_, ?_, ?_⟩
  · exact ((hf_conv.subset subset_closure hΩ'c).add (ℓ.convexOn hΩ'c)).congr fun p _ ↦ by
      dsimp only [Pi.add_apply]; rw [hℓ_apply]; ring
  · exact (hf_cont.sub (continuous_const.mul (continuous_const.inner sndM.continuous))).continuousOn
  · have hshift := TauCeti.mongeAmpereMeasure_ite_add_linearMap (volume : Measure _)
      (U := Ω') (barrierOne d m Λ β) ℓ 0
    simp only [add_zero] at hshift
    convert hshift using 2
    funext p
    split_ifs with hp
    · congr 1; rw [hℓ_apply]; ring
    · rfl

private lemma hasFiniteSlope_of_barrierOne_sub_inner_le {n d : ℕ} (hd : d ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hLdim : Module.finrank ℝ L.direction = d)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀Ω : x₀ ∈ frontier Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (huc : ContinuousOn u (closure Ω))
    (hu0 : Set.EqOn u 0 (frontier Ω))
    {Λ β c b : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) (ξ : EuclideanSpace ℝ (Fin (n - d)))
    (hle : ∀ p ∈ splitAffineIsometryEquiv hd L hLdim x₀ '' Ω,
      c * barrierOne d (n - d) Λ β p - b * ⟪ξ, p.snd⟫_ℝ ≤
        u ((splitAffineIsometryEquiv hd L hLdim x₀).symm p)) :
    HasFiniteSlope Ω u x₀ := by
  let e := splitAffineIsometryEquiv hd L hLdim x₀
  set Ω' : Set (ProdEuclid d (n - d)) := e '' Ω
  let u' : ProdEuclid d (n - d) → ℝ := u ∘ e.symm
  have hcl' : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  have hfr' : frontier Ω' = e '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
  have h0_fr' : (0 : ProdEuclid d (n - d)) ∈ frontier Ω' := by
    rw [hfr']
    exact ⟨x₀, hx₀Ω, splitAffineIsometryEquiv_apply_base hd L hLdim x₀⟩
  have huc' : ContinuousOn u' (closure Ω') :=
    huc.comp e.symm.continuous.continuousOn fun p hp ↦ by
      rw [hcl'] at hp; obtain ⟨x, hx, rfl⟩ := hp; simpa using hx
  have hu'0 : u' 0 = 0 := by
    have hsym0 : e.symm 0 = x₀ := by
      rw [← splitAffineIsometryEquiv_apply_base hd L hLdim x₀, e.symm_apply_apply]
    simp [u', hsym0, hu0 hx₀Ω]
  rw [← hasFiniteSlope_comp_affineIsometryEquiv e Ω u x₀,
    splitAffineIsometryEquiv_apply_base hd L hLdim x₀,
    hasFiniteSlope_iff_forall_mem huc' (frontier_subset_closure h0_fr')]
  refine ⟨WithLp.toLp 2 (0, (-b) • ξ), fun p hp ↦ ?_⟩
  have hf_nn : 0 ≤ barrierOne d (n - d) Λ β p := by
    rw [barrierOne_apply]; positivity
  have hinner : ⟪WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (-b) • ξ), p - 0⟫_ℝ =
      -b * ⟪ξ, p.snd⟫_ℝ := by
    rw [sub_zero, WithLp.prod_inner_apply]
    simp [real_inner_smul_left]
  rw [hu'0, hinner]
  have hlow : -b * ⟪ξ, p.snd⟫_ℝ ≤ c * barrierOne d (n - d) Λ β p - b * ⟪ξ, p.snd⟫_ℝ := by
    nlinarith
  exact (zero_add (-b * ⟪ξ, p.snd⟫_ℝ)).trans_le (hlow.trans (hle p hp))

end Helpers

/-! ### 2. Theorem B Part (1): Subspace-Distance and Negative-Potential Regimes (Section 5.2) -/

section TheoremBPart1

/-- **Theorem B(1), subspace-distance case.** Let `Γ ⊆ ℝⁿ` be an affine convex cone whose ridge
`L` has
dimension `d < n` (in particular `n ≥ 2`), let `Ω ⊆ Γ` be a bounded convex domain, let
`x₀ ∈ ∂Ω ∩ L`, and let `α > 2d - n` and `M > 0`. If `u ∈ C(closure Ω)` is convex on `Ω`, vanishes
on `∂Ω`, and satisfies `det D²u ≤ M dist(·, L)^α` in `Ω`, then `u` has finite slope at `x₀`. -/
theorem theorem_B_part1_dist_subspace {n d : ℕ} (hd : d < n)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀Ω : x₀ ∈ frontier Ω) (hx₀L : x₀ ∈ L)
    {α M : ℝ} (hα : 2 * (d : ℝ) - (n : ℝ) < α) (hM : 0 < M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ Ω u)
    (huc : ContinuousOn u (closure Ω)) (hu0 : Set.EqOn u 0 (frontier Ω))
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (volume.restrict Ω).withDensity
        (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α))) :
    HasFiniteSlope Ω u x₀ := by
  classical
  have hm : 0 < n - d := Nat.sub_pos_of_lt hd
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩) h; simp at this⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin (n - d))) :=
    ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, 0, fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin (n - d)) ↦ z ⟨0, hm⟩) h; simp at this⟩⟩
  obtain ⟨hΩd, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, hΩne⟩ := isConvexDomain_iff.1 hΩd
  have hLdim : Module.finrank ℝ L.direction = d := (isAffineConvexCone_iff.1 hΓ).2.1
  let e := splitAffineIsometryEquiv hd.le L hLdim x₀
  set Ω' : Set (ProdEuclid d (n - d)) := e '' Ω
  let _ : DecidablePred (· ∈ Ω') := Classical.decPred _
  set u' : ProdEuclid d (n - d) → ℝ := fun p ↦ u (e.symm p)
  have hΩ'o : IsOpen Ω' := e.toHomeomorph.isOpen_image.2 hΩo
  have hΩ'c : Convex ℝ Ω' := hΩc.affine_image e.toAffineMap
  have hΩ'b : Bornology.IsBounded Ω' := e.lipschitzWith.isBounded_image hΩb
  have hΩ' : IsBoundedConvexDomain Ω' :=
    isBoundedConvexDomain_iff.2 ⟨isConvexDomain_iff.2 ⟨hΩ'o, hΩ'c, hΩne.image e⟩, hΩ'b⟩
  have hcl' : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  have hfr' : frontier Ω' = e '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
  have hpre : Ω' = e.symm ⁻¹' Ω := by
    ext p; exact ⟨fun ⟨x, hx, hxp⟩ ↦ hxp ▸ by simpa using hx,
      fun hp ↦ ⟨e.symm p, hp, e.apply_symm_apply p⟩⟩
  have hu' : ConvexOn ℝ Ω' u' := hpre ▸ hu.comp_affineMap e.symm.toAffineMap
  have huc' : ContinuousOn u' (closure Ω') :=
    huc.comp e.symm.continuous.continuousOn fun p hp ↦ by
      rw [hcl'] at hp; obtain ⟨x, hx, rfl⟩ := hp; simpa using hx
  have hu'fr : ∀ p ∈ frontier Ω', u' p = 0 := fun p hp ↦ by
    rw [hfr'] at hp; obtain ⟨x, hx, rfl⟩ := hp; simp [u', hu0 hx]
  obtain ⟨Γ₀, hΓ₀, hΓ_prod⟩ := hΓ.split_eq_prod hd.le hx₀L
  have hΓ₀_closed : IsClosed Γ₀ := (isConvexCone_iff.1 (isProperConvexCone_iff.1 hΓ₀).1).1
  have hprod_closed : IsClosed {p : ProdEuclid d (n - d) | p.snd ∈ Γ₀} :=
    hΓ₀_closed.preimage
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin (n - d)))).continuous
  have hcl'_Γ₀ : closure Ω' ⊆ {p | p.snd ∈ Γ₀} :=
    closure_minimal ((Set.image_mono hΩΓ).trans hΓ_prod.subset) hprod_closed
  have hL_disj : Disjoint (L : Set (EuclideanSpace ℝ (Fin n))) (interior Γ) :=
    hΓ.disjoint_interior_of_lt_finrank (by rwa [finrank_euclideanSpace_fin])
  have hΩ'_snd_ne : ∀ p ∈ Ω', p.snd ≠ 0 := by
    rintro _ ⟨x, hxΩ, rfl⟩ hp0
    have hxL : x ∈ L := (splitAffineIsometryEquiv_mem_subspace_iff hd.le L hLdim hx₀L x).2 hp0
    exact Set.disjoint_left.1 hL_disj hxL (interior_maximal hΩΓ hΩo hxΩ)
  obtain ⟨R₀, hR₀⟩ := hΩ'b.closure.subset_ball (0 : ProdEuclid d (n - d))
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hcl'_norm : ∀ p ∈ closure Ω', ‖p.fst‖ < R ∧ ‖p.snd‖ < R := fun p hp ↦
    prodEuclid_fst_snd_norm_lt hR (Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ hp))
  have hΩ'_sub : Ω' ⊆ {p : ProdEuclid d (n - d) | ‖p.fst‖ < R ∧ p.snd ≠ 0} :=
    fun p hp ↦ ⟨(hcl'_norm p (subset_closure hp)).1, hΩ'_snd_ne p hp⟩
  have hα' : (2 : ℝ) * (d : ℝ) - ((d : ℝ) + ((n - d : ℕ) : ℝ)) < α := by
    rw [Nat.cast_sub hd.le]; linarith
  obtain ⟨Λ, hΛ, _, hbar⟩ := exists_barrierOne (d := d) (m := n - d) hm hα' hM hR
  set β : ℝ := (α + 2 * ((n - d : ℕ) : ℝ)) / ((d : ℝ) + ((n - d : ℕ) : ℝ))
  have hβ : 1 < β := by
    have hdm : (0 : ℝ) < (d : ℝ) + ((n - d : ℕ) : ℝ) := by positivity
    dsimp only [β]; rw [one_lt_div hdm]; linarith
  obtain ⟨hf_conv, hf_MA⟩ := hbar Ω' hΩ'o hΩ'c hΩ'_sub
  obtain ⟨ξ, hξ_norm, hξ_pos⟩ := hΓ₀.exists_unit_inner_pos
  obtain ⟨C₁, hC₁, hC₁_bound⟩ := hΓ₀.exists_mul_norm_le_inner hξ_norm hξ_pos
  set C₂ : ℝ := (R ^ 2 + Λ) * R ^ (β - 1)
  have hC₂ : 0 < C₂ := by positivity
  set C : ℝ := C₂ / C₁
  have hC : 0 < C := div_pos hC₂ hC₁.1
  set v : ProdEuclid d (n - d) → ℝ := fun p ↦ barrierOne d (n - d) Λ β p - C * ⟪ξ, p.snd⟫_ℝ
  obtain ⟨hv_conv, hvc, hv_MA_eq⟩ := barrierOne_sub_inner_props hβ ξ hΩ' hf_conv
  have hv_nonpos_cl : ∀ p ∈ closure Ω', v p ≤ 0 := fun p hp ↦ by
    have hf_le := (barrierOne_nonneg_and_le_mul_norm hΛ hβ hR
      (hcl'_norm p hp).1 (hcl'_norm p hp).2).2
    have hξ_le := (hC₁_bound p.snd (hcl'_Γ₀ hp)).1
    have hCC₁ : C * C₁ = C₂ := div_mul_cancel₀ C₂ hC₁.1.ne'
    dsimp only [v]
    nlinarith [norm_nonneg p.snd]
  have hMAu' : TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ Ω' then (u' p : EReal) else ⊤) ≤
      (volume.restrict Ω').withDensity (fun p ↦ ENNReal.ofReal (M * ‖p.snd‖ ^ α)) := by
    have htr := (mongeAmpereMeasure_le_withDensity_iff_affineIsometryEquiv e Ω u
      (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α))).2 hMA
    convert htr using 2
    funext p
    have hdist : Metric.infDist (e.symm p) (L : Set _) = ‖p.snd‖ := by
      rw [infDist_subspace_eq_norm_snd hd.le L hLdim hx₀L (e.symm p)]
      simp [e]
    rw [hdist]
  have hv_le_u' : ∀ p ∈ Ω', v p ≤ u' p :=
    mongeAmpere_comparison_principle hΩ' hu' hv_conv huc' hvc
      (fun p hp ↦ (hv_nonpos_cl p (frontier_subset_closure hp)).trans_eq (hu'fr p hp).symm)
      (hMAu'.trans (hf_MA.trans_eq hv_MA_eq.symm))
  exact hasFiniteSlope_of_barrierOne_sub_inner_le hd.le hLdim hx₀Ω huc hu0 hΛ zero_lt_one ξ
    fun p hp ↦ by simpa only [one_mul] using hv_le_u' p hp

/-- **Theorem B(1), negative-potential case.** Let `Γ ⊆ ℝⁿ` be an affine convex cone whose ridge
`L` has
dimension `d < n` (in particular `n ≥ 2`), let `Ω ⊆ Γ` be a bounded convex domain, let
`x₀ ∈ ∂Ω ∩ L`, and let `α > 2d - n` and `M > 0`. If `u ∈ C(closure Ω)` is convex on `Ω`, vanishes
on `∂Ω`, satisfies `u < 0` in `Ω`, and obeys `det D²u ≤ M (-u)^α` in `Ω`, then `u` has finite
slope at `x₀`. -/
theorem theorem_B_part1_neg_u {n d : ℕ} (hd : d < n)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀Ω : x₀ ∈ frontier Ω) (hx₀L : x₀ ∈ L)
    {α M : ℝ} (hα : 2 * (d : ℝ) - (n : ℝ) < α) (hM : 0 < M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ Ω u)
    (huc : ContinuousOn u (closure Ω)) (hu0 : Set.EqOn u 0 (frontier Ω))
    (hu_neg : ∀ x ∈ Ω, u x < 0)
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α))) :
    HasFiniteSlope Ω u x₀ := by
  classical
  have hm : 0 < n - d := Nat.sub_pos_of_lt hd
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩) h; simp at this⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin (n - d))) :=
    ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, 0, fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin (n - d)) ↦ z ⟨0, hm⟩) h; simp at this⟩⟩
  obtain ⟨hΩd, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, hΩne⟩ := isConvexDomain_iff.1 hΩd
  -- Step 1: Reduce `α > 2d - n` to a subcritical exponent `α₀` with `2d - n < α₀ < n`.
  set α₀ : ℝ := min α (2 * (d : ℝ) - (n : ℝ) + 1)
  have hα₀_gt : 2 * (d : ℝ) - (n : ℝ) < α₀ := lt_min hα (by linarith)
  have hα₀_le : α₀ ≤ α := min_le_left _ _
  have hα₀_lt_n : α₀ < (n : ℝ) := by
    have hdn : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hd
    exact (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨x_max, _, hx_max⟩ := hΩb.isCompact_closure.exists_isMaxOn hΩne.closure huc.neg
  set U_sup : ℝ := max (-u x_max) 1
  have hU_sup_ge_one : 1 ≤ U_sup := le_max_right _ _
  have hU_sup_pos : 0 < U_sup := zero_lt_one.trans_le hU_sup_ge_one
  set M' : ℝ := M * U_sup ^ (α - α₀)
  have hM' : 0 < M' := mul_pos hM (Real.rpow_pos_of_pos hU_sup_pos _)
  have hMA_subcrit : TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M' * (-u x) ^ α₀)) := by
    refine hMA.trans (withDensity_mono (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx ↦ ?_))
    refine ENNReal.ofReal_le_ofReal ?_
    have hux_pos : 0 < -u x := neg_pos.2 (hu_neg x hx)
    have hux_le : -u x ≤ U_sup :=
      (isMaxOn_iff.1 hx_max x (subset_closure hx)).trans (le_max_left _ _)
    have hpow_le : (-u x) ^ (α - α₀) ≤ U_sup ^ (α - α₀) :=
      Real.rpow_le_rpow hux_pos.le hux_le (sub_nonneg.2 hα₀_le)
    have hsplit : (-u x) ^ α = (-u x) ^ (α - α₀) * (-u x) ^ α₀ := by
      rw [← Real.rpow_add hux_pos, sub_add_cancel]
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le hM.le) (Real.rpow_nonneg hux_pos.le _)
  -- Step 2: Split along `L` and build the barrier `f` with `M = 1` and exponent `α₀`.
  have hLdim : Module.finrank ℝ L.direction = d := (isAffineConvexCone_iff.1 hΓ).2.1
  let e := splitAffineIsometryEquiv hd.le L hLdim x₀
  set Ω' : Set (ProdEuclid d (n - d)) := e '' Ω
  let _ : DecidablePred (· ∈ Ω') := Classical.decPred _
  set u' : ProdEuclid d (n - d) → ℝ := fun p ↦ u (e.symm p)
  have hΩ'o : IsOpen Ω' := e.toHomeomorph.isOpen_image.2 hΩo
  have hΩ'c : Convex ℝ Ω' := hΩc.affine_image e.toAffineMap
  have hΩ'b : Bornology.IsBounded Ω' := e.lipschitzWith.isBounded_image hΩb
  have hΩ' : IsBoundedConvexDomain Ω' :=
    isBoundedConvexDomain_iff.2 ⟨isConvexDomain_iff.2 ⟨hΩ'o, hΩ'c, hΩne.image e⟩, hΩ'b⟩
  have hcl' : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
  have hfr' : frontier Ω' = e '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
  have hpre : Ω' = e.symm ⁻¹' Ω := by
    ext p; exact ⟨fun ⟨x, hx, hxp⟩ ↦ hxp ▸ by simpa using hx,
      fun hp ↦ ⟨e.symm p, hp, e.apply_symm_apply p⟩⟩
  have hu' : ConvexOn ℝ Ω' u' := hpre ▸ hu.comp_affineMap e.symm.toAffineMap
  have huc' : ContinuousOn u' (closure Ω') :=
    huc.comp e.symm.continuous.continuousOn fun p hp ↦ by
      rw [hcl'] at hp; obtain ⟨x, hx, rfl⟩ := hp; simpa using hx
  have hu'fr : ∀ p ∈ frontier Ω', u' p = 0 := fun p hp ↦ by
    rw [hfr'] at hp; obtain ⟨x, hx, rfl⟩ := hp; simp [u', hu0 hx]
  obtain ⟨Γ₀, hΓ₀, hΓ_prod⟩ := hΓ.split_eq_prod hd.le hx₀L
  have hΓ₀_closed : IsClosed Γ₀ := (isConvexCone_iff.1 (isProperConvexCone_iff.1 hΓ₀).1).1
  have hprod_closed : IsClosed {p : ProdEuclid d (n - d) | p.snd ∈ Γ₀} :=
    hΓ₀_closed.preimage
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin (n - d)))).continuous
  have hcl'_Γ₀ : closure Ω' ⊆ {p | p.snd ∈ Γ₀} :=
    closure_minimal ((Set.image_mono hΩΓ).trans hΓ_prod.subset) hprod_closed
  have hL_disj : Disjoint (L : Set (EuclideanSpace ℝ (Fin n))) (interior Γ) :=
    hΓ.disjoint_interior_of_lt_finrank (by rwa [finrank_euclideanSpace_fin])
  have hΩ'_snd_ne : ∀ p ∈ Ω', p.snd ≠ 0 := by
    rintro _ ⟨x, hxΩ, rfl⟩ hp0
    have hxL : x ∈ L := (splitAffineIsometryEquiv_mem_subspace_iff hd.le L hLdim hx₀L x).2 hp0
    exact Set.disjoint_left.1 hL_disj hxL (interior_maximal hΩΓ hΩo hxΩ)
  obtain ⟨R₀, hR₀⟩ := hΩ'b.closure.subset_ball (0 : ProdEuclid d (n - d))
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hcl'_norm : ∀ p ∈ closure Ω', ‖p.fst‖ < R ∧ ‖p.snd‖ < R := fun p hp ↦
    prodEuclid_fst_snd_norm_lt hR (Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ hp))
  have hΩ'_sub : Ω' ⊆ {p : ProdEuclid d (n - d) | ‖p.fst‖ < R ∧ p.snd ≠ 0} :=
    fun p hp ↦ ⟨(hcl'_norm p (subset_closure hp)).1, hΩ'_snd_ne p hp⟩
  have hα₀' : (2 : ℝ) * (d : ℝ) - ((d : ℝ) + ((n - d : ℕ) : ℝ)) < α₀ := by
    rw [Nat.cast_sub hd.le]; linarith
  obtain ⟨Λ, hΛ, _, hbar⟩ := exists_barrierOne (d := d) (m := n - d) hm hα₀' zero_lt_one hR
  set β : ℝ := (α₀ + 2 * ((n - d : ℕ) : ℝ)) / ((d : ℝ) + ((n - d : ℕ) : ℝ))
  have hβ : 1 < β := by
    have hdm : (0 : ℝ) < (d : ℝ) + ((n - d : ℕ) : ℝ) := by positivity
    dsimp only [β]; rw [one_lt_div hdm]; linarith
  obtain ⟨hf_conv, hf_MA⟩ := hbar Ω' hΩ'o hΩ'c hΩ'_sub
  -- Step 3: Form `v(y, z) = f(y, z) - (2 C₂ / C₁) ⟪ξ, z⟫` with two-sided comparability to `‖z‖`.
  obtain ⟨ξ, hξ_norm, hξ_pos⟩ := hΓ₀.exists_unit_inner_pos
  obtain ⟨C₁, hC₁, hC₁_bound⟩ := hΓ₀.exists_mul_norm_le_inner hξ_norm hξ_pos
  set C₂ : ℝ := (R ^ 2 + Λ) * R ^ (β - 1)
  have hC₂ : 0 < C₂ := by positivity
  set C : ℝ := 2 * C₂ / C₁
  have hC : 0 < C := div_pos (by positivity) hC₁.1
  set v : ProdEuclid d (n - d) → ℝ := fun p ↦ barrierOne d (n - d) Λ β p - C * ⟪ξ, p.snd⟫_ℝ
  obtain ⟨hv_conv, hvc, hv_MA_eq⟩ := barrierOne_sub_inner_props hβ ξ hΩ' hf_conv
  have hv_bounds : ∀ p ∈ closure Ω', -C * ‖p.snd‖ ≤ v p ∧ v p ≤ -C₂ * ‖p.snd‖ := fun p hp ↦ by
    obtain ⟨hf_nn, hf_le⟩ := barrierOne_nonneg_and_le_mul_norm hΛ hβ hR
      (hcl'_norm p hp).1 (hcl'_norm p hp).2
    obtain ⟨hξ_lo, hξ_hi⟩ := hC₁_bound p.snd (hcl'_Γ₀ hp)
    have hCC₁ : C * C₁ = 2 * C₂ := div_mul_cancel₀ (2 * C₂) hC₁.1.ne'
    dsimp only [v]
    refine ⟨?_, ?_⟩
    · nlinarith [norm_nonneg p.snd]
    · nlinarith [norm_nonneg p.snd]
  have hv_neg : ∀ p ∈ Ω', v p < 0 := fun p hp ↦ by
    have hle := (hv_bounds p (subset_closure hp)).2
    have hpos : 0 < ‖p.snd‖ := norm_pos_iff.2 (hΩ'_snd_ne p hp)
    nlinarith
  set C₃ : ℝ := min (C ^ (-α₀)) (C₂ ^ (-α₀))
  have hC₃ : 0 < C₃ :=
    lt_min (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos hC₂ _)
  have hC₃_le : ∀ p ∈ Ω', C₃ * (-v p) ^ α₀ ≤ 1 * ‖p.snd‖ ^ α₀ := fun p hp ↦ by
    obtain ⟨hlo, hhi⟩ := hv_bounds p (subset_closure hp)
    have hzp : 0 < ‖p.snd‖ := norm_pos_iff.2 (hΩ'_snd_ne p hp)
    have hvp : 0 < -v p := neg_pos.2 (hv_neg p hp)
    rw [one_mul]
    rcases le_or_gt 0 α₀ with hα₀_nn | hα₀_neg
    · have hpow1 : (-v p) ^ α₀ ≤ (C * ‖p.snd‖) ^ α₀ :=
        Real.rpow_le_rpow hvp.le (by linarith) hα₀_nn
      rw [Real.mul_rpow hC.le hzp.le] at hpow1
      have hcancel : C ^ (-α₀) * C ^ α₀ = 1 := by
        rw [← Real.rpow_add hC, neg_add_cancel, Real.rpow_zero]
      calc C₃ * (-v p) ^ α₀
          ≤ C ^ (-α₀) * (-v p) ^ α₀ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hvp.le _)
        _ ≤ C ^ (-α₀) * (C ^ α₀ * ‖p.snd‖ ^ α₀) :=
            mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg hC.le _)
        _ = (C ^ (-α₀) * C ^ α₀) * ‖p.snd‖ ^ α₀ := by ring
        _ = ‖p.snd‖ ^ α₀ := by rw [hcancel, one_mul]
    · have hpow1 : (-v p) ^ α₀ ≤ (C₂ * ‖p.snd‖) ^ α₀ :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hC₂ hzp) (by linarith) hα₀_neg.le
      rw [Real.mul_rpow hC₂.le hzp.le] at hpow1
      have hcancel : C₂ ^ (-α₀) * C₂ ^ α₀ = 1 := by
        rw [← Real.rpow_add hC₂, neg_add_cancel, Real.rpow_zero]
      calc C₃ * (-v p) ^ α₀
          ≤ C₂ ^ (-α₀) * (-v p) ^ α₀ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hvp.le _)
        _ ≤ C₂ ^ (-α₀) * (C₂ ^ α₀ * ‖p.snd‖ ^ α₀) :=
            mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg hC₂.le _)
        _ = (C₂ ^ (-α₀) * C₂ ^ α₀) * ‖p.snd‖ ^ α₀ := by ring
        _ = ‖p.snd‖ ^ α₀ := by rw [hcancel, one_mul]
  -- Step 4: Scale `w = lam * v` to absorb `M'` and apply `subcritical_comparison_principle`.
  have hfinrank : Module.finrank ℝ (ProdEuclid d (n - d)) = n :=
    e.linearIsometryEquiv.toLinearEquiv.finrank_eq.symm.trans (finrank_euclideanSpace_fin)
  have hn_sub_pos : 0 < (n : ℝ) - α₀ := sub_pos.2 hα₀_lt_n
  set lam : ℝ := (M' / C₃) ^ (((n : ℝ) - α₀)⁻¹)
  have hlam : 0 < lam := Real.rpow_pos_of_pos (div_pos hM' hC₃) _
  set w : ProdEuclid d (n - d) → ℝ := fun p ↦ lam * v p
  have hw_conv : ConvexOn ℝ Ω' w := by
    simpa only [Pi.smul_apply, smul_eq_mul] using hv_conv.smul hlam.le
  have hwc : ContinuousOn w (closure Ω') := continuousOn_const.mul hvc
  have hw_neg : ∀ p ∈ Ω', w p < 0 := fun p hp ↦ mul_neg_of_pos_of_neg hlam (hv_neg p hp)
  have hw_fr : ∀ p ∈ frontier Ω', w p ≤ u' p ∧ u' p ≤ 0 := fun p hp ↦ by
    have hv0 : v p ≤ 0 := by
      have hle := (hv_bounds p (frontier_subset_closure hp)).2
      nlinarith [norm_nonneg p.snd]
    rw [hu'fr p hp]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hlam.le hv0, le_rfl⟩
  have hMAu' : TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ Ω' then (u' p : EReal) else ⊤) ≤
      (volume.restrict Ω').withDensity (fun p ↦ ENNReal.ofReal (M' * (-u' p) ^ α₀)) := by
    have htr := (mongeAmpereMeasure_le_withDensity_iff_affineIsometryEquiv e Ω u
      (fun x ↦ ENNReal.ofReal (M' * (-u x) ^ α₀))).2 hMA_subcrit
    convert htr using 2
  have hMAw : (volume.restrict Ω').withDensity (fun p ↦ ENNReal.ofReal (M' * (-w p) ^ α₀)) ≤
      TauCeti.mongeAmpereMeasure volume (fun p ↦ if p ∈ Ω' then (w p : EReal) else ⊤) := by
    have hscale := TauCeti.mongeAmpereMeasure_ite_mul_of_pos (volume : Measure _)
      (Ω := Ω') (u := v) hlam
    dsimp only [v] at hscale
    rw [hscale, hfinrank, hv_MA_eq]
    refine le_trans ?_ (smul_le_smul_left (ENNReal.ofReal (lam ^ n)) hf_MA)
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_mono (ae_restrict_of_forall_mem hΩ'o.measurableSet fun p hp ↦ ?_)
    have hvp : 0 < -v p := neg_pos.2 (hv_neg p hp)
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (pow_nonneg hlam.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw_rpow : (-w p) ^ α₀ = lam ^ α₀ * (-v p) ^ α₀ := by
      rw [show -w p = lam * (-v p) by dsimp only [w]; ring, Real.mul_rpow hlam.le hvp.le]
    have hlam_rel : lam ^ n * C₃ = M' * lam ^ α₀ := by
      have hexp : ((n : ℝ) - α₀)⁻¹ * (n : ℝ) = 1 + ((n : ℝ) - α₀)⁻¹ * α₀ := by
        field_simp [hn_sub_pos.ne']; ring
      have hpow_n : lam ^ n = (M' / C₃) * lam ^ α₀ := by
        calc lam ^ n = lam ^ (n : ℝ) := (Real.rpow_natCast lam n).symm
          _ = (M' / C₃) ^ (((n : ℝ) - α₀)⁻¹ * (n : ℝ)) := by
              rw [← Real.rpow_mul (div_pos hM' hC₃).le]
          _ = (M' / C₃) ^ (1 : ℝ) * (M' / C₃) ^ (((n : ℝ) - α₀)⁻¹ * α₀) := by
              rw [hexp, Real.rpow_add (div_pos hM' hC₃)]
          _ = (M' / C₃) * lam ^ α₀ := by
              rw [Real.rpow_one, Real.rpow_mul (div_pos hM' hC₃).le]
      rw [hpow_n]
      field_simp [hC₃.ne']
    calc M' * (-w p) ^ α₀
        = (M' * lam ^ α₀) * (-v p) ^ α₀ := by rw [hw_rpow]; ring
      _ = lam ^ n * (C₃ * (-v p) ^ α₀) := by rw [← hlam_rel]; ring
      _ ≤ lam ^ n * (1 * ‖p.snd‖ ^ α₀) :=
          mul_le_mul_of_nonneg_left (hC₃_le p hp) (pow_nonneg hlam.le _)
  have hα₀_lt_dim : α₀ < (Module.finrank ℝ (ProdEuclid d (n - d)) : ℝ) := by
    rwa [hfinrank]
  have hw_le_u' : ∀ p ∈ Ω', w p ≤ u' p :=
    subcritical_comparison_principle hΩ' hu' hw_conv huc' hwc hw_fr hw_neg hα₀_lt_dim hM'
      hMAu' hMAw
  exact hasFiniteSlope_of_barrierOne_sub_inner_le hd.le hLdim hx₀Ω huc hu0 hΛ hlam
    (β := β) (b := lam * C) ξ
    fun p hp ↦ by
      have h := hw_le_u' p hp
      dsimp only [w, v, u'] at h
      linarith

/-- **Theorem B(1).** Let `Γ ⊆ ℝⁿ` be an affine convex cone
whose ridge `L` has dimension `d < n` (in particular `n ≥ 2`), let `Ω ⊆ Γ` be a bounded convex
domain, let `x₀ ∈ ∂Ω ∩ L`, and let `α > 2d - n` and `M > 0`. If `u ∈ C(closure Ω)` is convex on
`Ω`, vanishes on `∂Ω`, and satisfies either `det D²u ≤ M dist(·, L)^α` or (`u < 0` and
`det D²u ≤ M (-u)^α`) in `Ω`, then `u` has finite slope at `x₀`. -/
theorem theorem_B_part1 {n d : ℕ} (hd : d < n)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀Ω : x₀ ∈ frontier Ω) (hx₀L : x₀ ∈ L)
    {α M : ℝ} (hα : 2 * (d : ℝ) - (n : ℝ) < α) (hM : 0 < M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ Ω u)
    (huc : ContinuousOn u (closure Ω)) (hu0 : Set.EqOn u 0 (frontier Ω))
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
        (volume.restrict Ω).withDensity
          (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α)) ∨
      ((∀ x ∈ Ω, u x < 0) ∧
        TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
          (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α)))) :
    HasFiniteSlope Ω u x₀ := by
  rcases hMA with hMA1 | ⟨hu_neg, hMA2⟩
  · exact theorem_B_part1_dist_subspace hd hΩ hΓ hΩΓ hx₀Ω hx₀L hα hM hu huc hu0 hMA1
  · exact theorem_B_part1_neg_u hd hΩ hΓ hΩΓ hx₀Ω hx₀L hα hM hu huc hu0 hu_neg hMA2

/-- **Codimension-one frontier-distance corollary (`d = n - 1`, Section 1.3).** On any bounded
convex domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), if `α > n - 2 ≥ 0`, `M > 0`, and `u ∈ C(closure Ω)` is convex on
`Ω`, vanishes on `∂Ω`, and satisfies `det D²u ≤ M dist(·, ∂Ω)^α` in `Ω`, then `u` has finite
slope at every boundary point `x₀ ∈ ∂Ω`. -/
theorem theorem_B_part1_frontier_dist_codim_one {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩ : IsBoundedConvexDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀Ω : x₀ ∈ frontier Ω)
    {α M : ℝ} (hα : (n : ℝ) - 2 < α) (hM : 0 < M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ Ω u)
    (huc : ContinuousOn u (closure Ω)) (hu0 : Set.EqOn u 0 (frontier Ω))
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (volume.restrict Ω).withDensity
        (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (frontier Ω) ^ α))) :
    HasFiniteSlope Ω u x₀ := by
  obtain ⟨hΩd, _⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, hΩne⟩ := isConvexDomain_iff.1 hΩd
  obtain ⟨f, hf_ne, hf_le⟩ := geometric_hahn_banach_of_nonempty_interior_point (x := x₀) hΩc
    (by rw [hΩo.interior_eq]; exact (hΩo.frontier_eq ▸ hx₀Ω).2) (by rwa [hΩo.interior_eq])
  let v₀ : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (-f)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hf_ne <| by
    have hneg : (-f : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) = 0 := by
      simpa [v₀] using congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) h0
    exact neg_eq_zero.1 hneg
  have hv₀_nonneg : ∀ x ∈ Ω, 0 ≤ ⟪v₀, x - x₀⟫_ℝ := fun x hx ↦ by
    have h1 : ⟪v₀, x - x₀⟫_ℝ = (-f) (x - x₀) := by simp [v₀]
    rw [h1, _root_.neg_apply, map_sub]
    linarith [hf_le x hx]
  have hv₀_pos : ∀ x ∈ Ω, 0 < ⟪v₀, x - x₀⟫_ℝ := fun x hx ↦ by
    refine (hv₀_nonneg x hx).lt_of_ne' fun heq0 ↦ hv₀_ne ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hΩo.mem_nhds hx)
    have h_all_nonpos : ∀ w : EuclideanSpace ℝ (Fin n), ⟪v₀, w⟫_ℝ ≤ 0 := fun w ↦ by
      let t : ℝ := r / (2 * (‖w‖ + 1))
      have ht : 0 < t := by positivity
      have hmem : x - t • w ∈ Ω := hball <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg ht.le]
        calc t * ‖w‖ = (r / 2) * (‖w‖ / (‖w‖ + 1)) := by dsimp only [t]; field_simp
          _ ≤ (r / 2) * 1 :=
              mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
          _ < r := by linarith
      have h1 := hv₀_nonneg (x - t • w) hmem
      rw [show x - t • w - x₀ = (x - x₀) - t • w by abel, inner_sub_right, heq0, zero_sub,
        real_inner_smul_right] at h1
      have h2 : 0 ≤ t * (-⟪v₀, w⟫_ℝ) := by linarith
      have h3 : 0 ≤ -⟪v₀, w⟫_ℝ := nonneg_of_mul_nonneg_right h2 ht
      linarith
    have hnorm_le := h_all_nonpos v₀
    rw [real_inner_self_eq_norm_sq] at hnorm_le
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v₀])
  have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀_ne
  let ξ : EuclideanSpace ℝ (Fin n) := ‖v₀‖⁻¹ • v₀
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv₀_norm_pos.le),
      inv_mul_cancel₀ hv₀_norm_pos.ne']
  have hξ_pos : ∀ x ∈ Ω, 0 < ⟪ξ, x - x₀⟫_ℝ := fun x hx ↦ by
    rw [real_inner_smul_left]; exact mul_pos (inv_pos.2 hv₀_norm_pos) (hv₀_pos x hx)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ ({ξ} : Set _))ᗮ
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := AffineSubspace.mk' x₀ W
  let Γ : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ ⟪ξ, x - x₀⟫_ℝ}
  have hx₀L : x₀ ∈ L := AffineSubspace.self_mem_mk' x₀ W
  have hLdim : Module.finrank ℝ L.direction = n - 1 := by
    have hspan : Module.finrank ℝ (Submodule.span ℝ ({ξ} : Set _)) = 1 :=
      finrank_span_singleton fun h0 ↦ by simp [h0] at hξ_norm
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({ξ} : Set _))
    rw [finrank_euclideanSpace_fin, hspan] at hsum
    have hLeq : L.direction = W := AffineSubspace.direction_mk' x₀ W
    rw [hLeq]; dsimp only [W]; omega
  have hshift : (-x₀) +ᵥ Γ = {v | 0 ≤ ⟪ξ, v⟫_ℝ} := by
    ext v; simp [Γ, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hΓ : IsAffineConvexCone Γ L (n - 1) := by
    rw [isAffineConvexCone_iff]
    refine ⟨⟨x₀, hx₀L⟩, hLdim, x₀, hx₀L, ?_, ?_⟩
    · rw [hshift, isConvexCone_iff]
      have hH_open : {v : EuclideanSpace ℝ (Fin n) | 0 < ⟪ξ, v⟫_ℝ} ⊆
          interior {v : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪ξ, v⟫_ℝ} :=
        interior_maximal (fun _ hz ↦ show 0 ≤ ⟪ξ, _⟫_ℝ from le_of_lt hz)
          (isOpen_lt continuous_const (continuous_const.inner continuous_id))
      refine ⟨isClosed_le continuous_const (continuous_const.inner continuous_id),
        fun a ha b hb s t hs ht _ ↦ ?_,
        ⟨ξ, hH_open (by change 0 < ⟪ξ, ξ⟫_ℝ; rw [real_inner_self_eq_norm_sq, hξ_norm]; norm_num)⟩,
        fun a ha t ht ↦ ?_⟩
      · change 0 ≤ ⟪ξ, s • a + t • b⟫_ℝ
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
      · change 0 ≤ ⟪ξ, t • a⟫_ℝ
        rw [real_inner_smul_right]; exact mul_nonneg ht.le ha
    · rw [hshift]
      change coneRidge {v : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪ξ, v⟫_ℝ} =
        ((AffineSubspace.mk' x₀ W).direction : Set _)
      rw [AffineSubspace.direction_mk']
      ext v
      simp only [mem_coneRidge_iff, Set.mem_ofPred_eq, SetLike.mem_coe, W,
        Submodule.mem_orthogonal_singleton_iff_inner_right, inner_neg_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (by linarith) h1, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hΩΓ : Ω ⊆ Γ := fun x hx ↦ (hξ_pos x hx).le
  have hL_disj : Disjoint (L : Set (EuclideanSpace ℝ (Fin n))) Ω := by
    rw [Set.disjoint_left]
    intro y hyL hyΩ
    have hyW : y - x₀ ∈ W := by
      have hLeq : L.direction = W := AffineSubspace.direction_mk' x₀ W
      rw [← hLeq]
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hyL hx₀L
    have horth : ⟪ξ, y - x₀⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).1 hyW
    linarith [hξ_pos y hyΩ]
  have hdist_le : ∀ x ∈ Ω, Metric.infDist x (frontier Ω) ≤ Metric.infDist x (L : Set _) := by
    intro x hx
    rw [Metric.le_infDist ⟨x₀, hx₀L⟩]
    intro y hyL
    have hy_not_Ω : y ∉ Ω := Set.disjoint_left.1 hL_disj hyL
    have hseg : ∃ z ∈ segment ℝ x y, z ∈ frontier Ω := by
      by_contra hno
      push Not at hno
      have hsub : segment ℝ x y ⊆ Ω ∪ (closure Ω)ᶜ := fun z hz ↦ by
        by_cases hzcl : z ∈ closure Ω
        · left; exact interior_subset (by_contra fun hznot ↦ hno z hz ⟨hzcl, hznot⟩)
        · right; exact hzcl
      have hdisj : segment ℝ x y ∩ (Ω ∩ (closure Ω)ᶜ) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, hzΩ, hzc⟩ ↦ hzc (subset_closure hzΩ)
      rcases isPreconnected_iff_subset_of_disjoint.1
        ((convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩).isPreconnected
        Ω (closure Ω)ᶜ hΩo isClosed_closure.isOpen_compl hsub hdisj with hΩsub | hcsub
      · exact hy_not_Ω (hΩsub (right_mem_segment ℝ x y))
      · exact hcsub (left_mem_segment ℝ x y) (subset_closure hx)
    obtain ⟨z, ⟨a, b, ha, hb, hab, hzeq⟩, hz_fr⟩ := hseg
    calc Metric.infDist x (frontier Ω)
        ≤ dist x z := Metric.infDist_le_dist_of_mem hz_fr
      _ = ‖b • (x - y)‖ := by
          rw [dist_eq_norm, ← hzeq, show a = 1 - b by linarith]; congr 1; module
      _ = b * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = dist x y := by rw [one_mul, dist_eq_norm]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hα' : 2 * ((n - 1 : ℕ) : ℝ) - (n : ℝ) < α := by rw [hcast]; linarith
  have hα_pos : 0 < α := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hMA' : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (volume.restrict Ω).withDensity
        (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α)) := by
    refine hMA.trans (withDensity_mono (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx ↦ ?_))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM.le)
    exact Real.rpow_le_rpow infDist_nonneg (hdist_le x hx) hα_pos.le
  exact theorem_B_part1_dist_subspace (Nat.sub_lt (by omega) zero_lt_one)
    hΩ hΓ hΩΓ hx₀Ω hx₀L hα' hM hu huc hu0 hMA'

end TheoremBPart1

end Papers.arxiv_2610_12165
end
