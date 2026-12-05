module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "Singularities of the
   Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane",
   arXiv:2609.14653, https://arxiv.org/abs/2609.14653. Original paper copyright (c) 2026
   Michał Zwierzyński, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.BorelLemma
public import Papers.arxiv_2609_14653.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Constructions

/-!
# Projective Completion of the Centre Symmetry Set

Projective completion `S̃(u) = [ρ_-(u) γ_+(u) + ρ_+(u) γ_-(u) : Σ_ρ(u)]` of the centre symmetry
set in `ℙ ℝ (Fin 3 → ℝ)`, resolution of the `[0 : 0]` indeterminacy at common zeros of finite
positive vanishing order, projective radius-ratio `[ρ_+ : ρ_-]` characterizations, and concrete
planar frontal parallel-pair witnesses under standard Lean axioms.

## Main declarations
- `projCSSVec_ne_zero_of_radiusSum_ne_zero`, `projCSS_eq_affineToRP2_cssCurve`: homogenization
  agreement between `projCSS` and `affineToRP2 ∘ cssCurve` whenever `Σ_ρ(u) ≠ 0`.
- `projCSSVec_ne_zero_of_radiusSum_zero`, `projCSS_eq_infToRP2_of_radiusSum_zero`: point at
  infinity `[Δ_γ(0) : 0]` when `Σ_ρ(0) = 0` and `ρ_+(0) ρ_-(0) ≠ 0`.
- `projCSS_limit_of_lt`, `projCSS_limit_of_gt`, `projCSS_limit_of_eq_add_ne_zero`,
  `projCSS_limit_of_eq_add_eq_zero`, `projCSS_extension_of_vanishingOrder`,
  `projCSS_limit_of_taylor_add_ne_zero`, `projCSS_limit_of_taylor_add_eq_zero`: smooth
  projective extension and punctured-neighborhood topological limits in `ℙ ℝ (Fin 3 → ℝ)`
  after cancelling `u ^ min p q`.
- `projRatio_eq_one_one_iff`, `HasCommonAnglePairAt.projRatio_eq_one_one_iff_deriv_wignerCaustic`,
  `projRatio_eq_one_neg_one_iff`, `projRatio_eq_one_neg_one_iff_at_infinity`,
  `projRatio_eq_zero_one_iff`, `projRatio_eq_one_zero_iff`, `deriv_div_radii_eq_zero_iff`,
  `HasCommonAnglePairAt.deriv_cssCurve_zero_eq_zero_iff`: all behaviours of `[ρ_+ : ρ_-]`.
- `exists_cusp32_cusp43_projectiveCSS_witness`, `exists_cusp32_equalOrder_projectiveCSS_witnesses`:
  concrete planar frontal parallel-pair witnesses realizing finite and infinite projective limits.

## Source correspondence
- `Z_WC_CSS_for_frontals.tex` (`arXiv:2609.14653`):
  `\label{sec:projective-CSS}`,
  and `\label{rem:ratio-map}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_14653

open Filter Topology
open scoped ContDiff LinearAlgebra.Projectivization Nat

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Homogenization Agreement and Finite-Radius Points at Infinity -/

/-- Whenever `Σ_ρ(u) ≠ 0`, the homogeneous coordinate vector of `S̃(u)` is nonzero. -/
theorem projCSSVec_ne_zero_of_radiusSum_ne_zero (γp γm : ℝ → ℝ²) {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hsum : radiusSum ρp ρm u ≠ 0) : projCSSVec γp γm ρp ρm u ≠ 0 := by
  rw [projCSSVec_apply]
  exact projPoint_ne_zero_of_ne_zero _ hsum

/-- Whenever `Σ_ρ(u) ≠ 0`, the projective centre symmetry set `S̃(u)` agrees with the affine
embedding `[S(u) : 1]` of the finite centre symmetry set `cssCurve`. -/
theorem projCSS_eq_affineToRP2_cssCurve {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hsum : radiusSum ρp ρm u ≠ 0) (h : projCSSVec γp γm ρp ρm u ≠ 0) :
    projCSS γp γm ρp ρm u h = affineToRP2 (cssCurve γp γm ρp ρm u) := by
  rw [projCSS_def]
  simp_rw [projCSSVec_apply]
  rw [mk_projPoint_eq_affineToRP2 hsum, affineToRP2_inj]
  have hsum' : ρp u + ρm u ≠ 0 := by simpa [radiusSum_apply] using hsum
  ext i
  simp only [cssCurve_apply, chordVec_apply, radiusSum_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [hsum']
  ring

/-- When `Δ_γ(u) ≠ 0`, `Σ_ρ(u) = 0`, and `ρ_+(u) ρ_-(u) ≠ 0`, the homogeneous coordinate lift
`projCSSVec` is nonzero. -/
theorem projCSSVec_ne_zero_of_radiusSum_eq_zero {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hchord : chordVec γp γm u ≠ 0) (hsum : radiusSum ρp ρm u = 0)
    (hprod : ρp u * ρm u ≠ 0) : projCSSVec γp γm ρp ρm u ≠ 0 := by
  have hρm : ρm u ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  have hρp_eq : ρp u = -ρm u := by rw [radiusSum_apply] at hsum; linarith
  have hvec : ρm u • γp u + ρp u • γm u = ρm u • chordVec γp γm u := by
    rw [hρp_eq, chordVec_apply, neg_smul, smul_sub]; abel
  rw [projCSSVec_apply, hvec]
  exact projPoint_ne_zero_of_vec_ne_zero (smul_ne_zero hρm hchord) _

/-- Specialization of `projCSSVec_ne_zero_of_radiusSum_eq_zero` at `u = 0`. -/
theorem projCSSVec_ne_zero_of_radiusSum_zero {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ}
    (hchord : chordVec γp γm 0 ≠ 0) (hsum : radiusSum ρp ρm 0 = 0)
    (hprod : ρp 0 * ρm 0 ≠ 0) : projCSSVec γp γm ρp ρm 0 ≠ 0 :=
  projCSSVec_ne_zero_of_radiusSum_eq_zero hchord hsum hprod

/-- General parameter version of Proposition 5.1(i): if `Δ_γ(u) ≠ 0`, `Σ_ρ(u) = 0`, and
`ρ_+(u) ρ_-(u) ≠ 0`, then `S̃(u) = [Δ_γ(u) : 0]` in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem projCSS_eq_infToRP2_of_radiusSum_eq_zero {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hchord : chordVec γp γm u ≠ 0) (hsum : radiusSum ρp ρm u = 0)
    (hprod : ρp u * ρm u ≠ 0) (hu : projCSSVec γp γm ρp ρm u ≠ 0) :
    projCSS γp γm ρp ρm u hu = infToRP2 (chordVec γp γm u) hchord := by
  have hρm : ρm u ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  have hρp_eq : ρp u = -ρm u := by rw [radiusSum_apply] at hsum; linarith
  have hvec : ρm u • γp u + ρp u • γm u = ρm u • chordVec γp γm u := by
    rw [hρp_eq, chordVec_apply, neg_smul, smul_sub]; abel
  have hsc := smul_ne_zero hρm hchord
  rw [projCSS_def]
  have hmk : Projectivization.mk ℝ (projCSSVec γp γm ρp ρm u) hu =
      infToRP2 (ρm u • chordVec γp γm u) hsc := by
    rw [infToRP2_def, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, projCSSVec_apply, hvec, hsum]⟩
  rw [hmk, infToRP2_eq_iff]
  exact ⟨ρm u, hρm, rfl⟩

/-- If `Δ_γ(0) ≠ 0`, `Σ_ρ(0) = 0`, and `ρ_+(0) ρ_-(0) ≠ 0`, then `S̃(0) = [Δ_γ(0) : 0]` is the
point at infinity in the direction of the chord. -/
theorem projCSS_eq_infToRP2_of_radiusSum_zero {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ}
    (hchord : chordVec γp γm 0 ≠ 0) (hsum : radiusSum ρp ρm 0 = 0)
    (hprod : ρp 0 * ρm 0 ≠ 0) (h0 : projCSSVec γp γm ρp ρm 0 ≠ 0) :
    projCSS γp γm ρp ρm 0 h0 = infToRP2 (chordVec γp γm 0) hchord :=
  projCSS_eq_infToRP2_of_radiusSum_eq_zero hchord hsum hprod h0

/-! ### Common-Order Cancellation and Smooth Projective Extension -/

private lemma contDiffAt_projPoint {x : ℝ → ℝ²} {w : ℝ → ℝ} {u₀ : ℝ}
    (hx : ContDiffAt ℝ ∞ x u₀) (hw : ContDiffAt ℝ ∞ w u₀) :
    ContDiffAt ℝ ∞ (fun u ↦ projPoint (x u) (w u)) u₀ := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · simpa only [Fin.isValue, Fin.zero_eta, projPoint_zero] using (contDiffAt_piLp 2).mp hx 0
  · simpa only [Fin.isValue, Fin.mk_one, projPoint_one] using (contDiffAt_piLp 2).mp hx 1
  · simpa only [Fin.isValue, Fin.reduceFinMk, projPoint_two] using hw

private lemma exists_reducedProjCSSLift {γp γm : ℝ → ℝ²} {ρp ρm gp gm : ℝ → ℝ} {p q : ℕ}
    (hγp : ContDiffAt ℝ ∞ γp 0) (hγm : ContDiffAt ℝ ∞ γm 0)
    (hgp : ContDiffAt ℝ ∞ gp 0) (hgm : ContDiffAt ℝ ∞ gm 0)
    (hfac_p : ∀ᶠ u in 𝓝 (0 : ℝ), ρp u = u ^ p * gp u)
    (hfac_m : ∀ᶠ u in 𝓝 (0 : ℝ), ρm u = u ^ q * gm u)
    (hred0_ne :
      projPoint (((0 : ℝ) ^ (q - min p q) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p q) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p q) * gp 0 + (0 : ℝ) ^ (q - min p q) * gm 0) ≠ 0) :
    ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
      ContDiffAt ℝ ∞ Ŝ 0 ∧
      Ŝ 0 = projPoint (((0 : ℝ) ^ (q - min p q) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p q) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p q) * gp 0 + (0 : ℝ) ^ (q - min p q) * gm 0) ∧
      ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
      Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
        (𝓝 (Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0))) ∧
      (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
        projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) := by
  classical
  let m : ℕ := min p q
  let rp : ℝ → ℝ := fun u ↦ u ^ (p - m) * gp u
  let rm : ℝ → ℝ := fun u ↦ u ^ (q - m) * gm u
  let Φ : ℝ → Fin 3 → ℝ := fun u ↦ projPoint (rm u • γp u + rp u • γm u) (rp u + rm u)
  have hrp : ContDiffAt ℝ ∞ rp 0 := (contDiffAt_id.pow (p - m)).mul hgp
  have hrm : ContDiffAt ℝ ∞ rm 0 := (contDiffAt_id.pow (q - m)).mul hgm
  have hΦ_cd : ContDiffAt ℝ ∞ Φ 0 :=
    contDiffAt_projPoint ((hrm.smul hγp).add (hrp.smul hγm)) (hrp.add hrm)
  have hΦ0_ne : Φ 0 ≠ 0 := hred0_ne
  let Ŝ : ℝ → Fin 3 → ℝ := fun u ↦ if Φ u = 0 then Φ 0 else Φ u
  have hŜ_ne : ∀ u, Ŝ u ≠ 0 := fun u ↦ by
    dsimp only [Ŝ]
    split_ifs with h0
    · exact hΦ0_ne
    · exact h0
  have hΦ_ev_ne : ∀ᶠ u in 𝓝 (0 : ℝ), Φ u ≠ 0 := hΦ_cd.continuousAt.eventually_ne hΦ0_ne
  have hŜ_eq : Ŝ =ᶠ[𝓝 (0 : ℝ)] Φ := by
    filter_upwards [hΦ_ev_ne] with u hu
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
  have hŜ_cd : ContDiffAt ℝ ∞ Ŝ 0 := hΦ_cd.congr_of_eventuallyEq hŜ_eq
  have hŜ0 : Ŝ 0 = Φ 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hΦ0_ne
  have hsub_cont :
      ContinuousAt (fun u : ℝ ↦ (⟨Ŝ u, hŜ_ne u⟩ : {v : Fin 3 → ℝ // v ≠ 0})) 0 := by
    rw [(Topology.IsInducing.subtypeVal (t := {v : Fin 3 → ℝ | v ≠ 0})).continuousAt_iff]
    exact hŜ_cd.continuousAt
  have hproj_cont : ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 := by
    have hcomp :=
      (Projectivization.continuous_mk' (K := ℝ) (V := Fin 3 → ℝ)).continuousAt.comp hsub_cont
    have hfun :
        (Projectivization.mk' ℝ ∘ fun u : ℝ ↦ (⟨Ŝ u, hŜ_ne u⟩ : {v : Fin 3 → ℝ // v ≠ 0})) =
          fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u) :=
      funext fun u ↦ Projectivization.mk'_eq_mk (K := ℝ) ⟨Ŝ u, hŜ_ne u⟩
    rwa [hfun] at hcomp
  have htend : Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
      (𝓝 (Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0))) :=
    hproj_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hp_add : m + (p - m) = p := Nat.add_sub_of_le (Nat.min_le_left p q)
  have hq_add : m + (q - m) = q := Nat.add_sub_of_le (Nat.min_le_right p q)
  have hpunc : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
      projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hfac_p, nhdsWithin_le_nhds hfac_m,
      nhdsWithin_le_nhds hΦ_ev_ne] with u hu hpu hmu hΦu
    have hum : u ^ m ≠ 0 := pow_ne_zero m hu
    have hum_rp : u ^ m * rp u = ρp u := by
      dsimp only [rp]
      rw [← mul_assoc, ← pow_add, hp_add, ← hpu]
    have hum_rm : u ^ m * rm u = ρm u := by
      dsimp only [rm]
      rw [← mul_assoc, ← pow_add, hq_add, ← hmu]
    have hscale : u ^ m • Φ u = projCSSVec γp γm ρp ρm u := by
      dsimp only [Φ]
      rw [projPoint_smul, smul_add, smul_smul, smul_smul, hum_rm, hum_rp, mul_add, hum_rp, hum_rm,
        projCSSVec_apply, radiusSum_apply]
    have hvec_ne : projCSSVec γp γm ρp ρm u ≠ 0 := by
      rw [← hscale]
      exact smul_ne_zero hum hΦu
    refine ⟨hvec_ne, ?_⟩
    rw [projCSS_def, Projectivization.mk_eq_mk_iff']
    refine ⟨u ^ m, ?_⟩
    have hŜu : Ŝ u = Φ u := ite_eq_right_iff.mpr fun h ↦ absurd h hΦu
    rw [hŜu, hscale]
  exact ⟨Ŝ, hŜ_ne, hŜ_cd, hŜ0, hproj_cont, htend, hpunc⟩

/-- When `ρ_+` and `ρ_-` have finite positive orders `p < q` at `0`, the unreduced homogeneous
lift `projCSSVec` vanishes at `0`, while cancelling `u ^ p` yields a smooth nonvanishing lift `Ŝ`
whose projective curve extends `projCSS` across `0` with limit `[γ_-(0) : 1]`. -/
theorem projCSS_limit_of_lt {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} {p q : ℕ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hp : 1 ≤ p) (hpq : p < q)
    (hord_p : ContDiff.HasVanishingOrderAt ρp 0 p)
    (hord_m : ContDiff.HasVanishingOrderAt ρm 0 q) :
    projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
          (𝓝 (affineToRP2 (γm 0))) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = affineToRP2 (γm 0) := by
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, hρp, hρm, _, _⟩
  have h0p : ρp 0 = 0 := by simpa [iteratedDeriv_zero] using hord_p.iteratedDeriv_eq_zero hp
  have h0m : ρm 0 = 0 := by
    simpa [iteratedDeriv_zero] using hord_m.iteratedDeriv_eq_zero (lt_trans hp hpq)
  have hvec0 : projCSSVec γp γm ρp ρm 0 = 0 := by
    rw [projCSSVec_apply, projPoint_eq_zero_iff]
    simp [radiusSum_apply, h0p, h0m]
  obtain ⟨gp, hgp, hfac_p, hgp0, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real hρp (fun _ hk ↦ hord_p.iteratedDeriv_eq_zero hk)
  obtain ⟨gm, hgm, hfac_m, _, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real hρm (fun _ hk ↦ hord_m.iteratedDeriv_eq_zero hk)
  have hap_ne : gp 0 ≠ 0 := by
    rw [hgp0]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)))
      hord_p.iteratedDeriv_ne_zero
  have hmin : min p q = p := Nat.min_eq_left (le_of_lt hpq)
  have hq_sub : q - min p q ≠ 0 := by rw [hmin]; omega
  have hp_sub : p - min p q = 0 := by rw [hmin, Nat.sub_self]
  have hred0_eq :
      projPoint (((0 : ℝ) ^ (q - min p q) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p q) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p q) * gp 0 + (0 : ℝ) ^ (q - min p q) * gm 0) =
        projPoint (gp 0 • γm 0) (gp 0) := by
    simp [hp_sub, zero_pow hq_sub]
  have hred0_ne :
      projPoint (((0 : ℝ) ^ (q - min p q) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p q) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p q) * gp 0 + (0 : ℝ) ^ (q - min p q) * gm 0) ≠ 0 := by
    rw [hred0_eq]
    exact projPoint_ne_zero_of_ne_zero _ hap_ne
  obtain ⟨Ŝ, hŜ_ne, hŜ_cd, hŜ0, hcont, htend, hpunc⟩ :=
    exists_reducedProjCSSLift hγp hγm hgp hgm hfac_p hfac_m hred0_ne
  have hval0 : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = affineToRP2 (γm 0) := by
    have hmk : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
        Projectivization.mk ℝ (projPoint (gp 0 • γm 0) (gp 0))
          (projPoint_ne_zero_of_ne_zero _ hap_ne) := by
      congr 1
      exact hŜ0.trans hred0_eq
    rw [hmk, mk_projPoint_eq_affineToRP2 hap_ne, inv_smul_smul₀ hap_ne]
  rw [hval0] at htend
  exact ⟨hvec0, Ŝ, hŜ_ne, hŜ_cd, hcont, hpunc, htend, hval0⟩

/-- When `ρ_+` and `ρ_-` have finite positive orders `q < p` at `0`, cancelling `u ^ q` yields a
smooth nonvanishing lift `Ŝ` whose projective curve extends `projCSS` across `0` with limit
`[γ_+(0) : 1]`. -/
theorem projCSS_limit_of_gt {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} {p q : ℕ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hq : 1 ≤ q) (hqp : q < p)
    (hord_p : ContDiff.HasVanishingOrderAt ρp 0 p)
    (hord_m : ContDiff.HasVanishingOrderAt ρm 0 q) :
    projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
          (𝓝 (affineToRP2 (γp 0))) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = affineToRP2 (γp 0) := by
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, hρp, hρm, _, _⟩
  have h0p : ρp 0 = 0 := by
    simpa [iteratedDeriv_zero] using hord_p.iteratedDeriv_eq_zero (lt_trans hq hqp)
  have h0m : ρm 0 = 0 := by simpa [iteratedDeriv_zero] using hord_m.iteratedDeriv_eq_zero hq
  have hvec0 : projCSSVec γp γm ρp ρm 0 = 0 := by
    rw [projCSSVec_apply, projPoint_eq_zero_iff]
    simp [radiusSum_apply, h0p, h0m]
  obtain ⟨gp, hgp, hfac_p, _, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real hρp (fun _ hk ↦ hord_p.iteratedDeriv_eq_zero hk)
  obtain ⟨gm, hgm, hfac_m, hgm0, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real hρm (fun _ hk ↦ hord_m.iteratedDeriv_eq_zero hk)
  have ham_ne : gm 0 ≠ 0 := by
    rw [hgm0]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)))
      hord_m.iteratedDeriv_ne_zero
  have hmin : min p q = q := Nat.min_eq_right (le_of_lt hqp)
  have hp_sub : p - min p q ≠ 0 := by rw [hmin]; omega
  have hq_sub : q - min p q = 0 := by rw [hmin, Nat.sub_self]
  have hred0_eq :
      projPoint (((0 : ℝ) ^ (q - min p q) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p q) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p q) * gp 0 + (0 : ℝ) ^ (q - min p q) * gm 0) =
        projPoint (gm 0 • γp 0) (gm 0) := by
    simp [hq_sub, zero_pow hp_sub]
  have hred0_ne :
      projPoint (((0 : ℝ) ^ (q - min p q) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p q) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p q) * gp 0 + (0 : ℝ) ^ (q - min p q) * gm 0) ≠ 0 := by
    rw [hred0_eq]
    exact projPoint_ne_zero_of_ne_zero _ ham_ne
  obtain ⟨Ŝ, hŜ_ne, hŜ_cd, hŜ0, hcont, htend, hpunc⟩ :=
    exists_reducedProjCSSLift hγp hγm hgp hgm hfac_p hfac_m hred0_ne
  have hval0 : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = affineToRP2 (γp 0) := by
    have hmk : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
        Projectivization.mk ℝ (projPoint (gm 0 • γp 0) (gm 0))
          (projPoint_ne_zero_of_ne_zero _ ham_ne) := by
      congr 1
      exact hŜ0.trans hred0_eq
    rw [hmk, mk_projPoint_eq_affineToRP2 ham_ne, inv_smul_smul₀ ham_ne]
  rw [hval0] at htend
  exact ⟨hvec0, Ŝ, hŜ_ne, hŜ_cd, hcont, hpunc, htend, hval0⟩

/-- Explicit Taylor-expansion form of Proposition 5.1(iii) when `a_+ + a_- ≠ 0`: if
`ρ_+(u) = a_+ u ^ p + u ^ (p + 1) r_+(u)` and `ρ_-(u) = a_- u ^ p + u ^ (p + 1) r_-(u)` near `0`
with `p ≥ 1`, `a_+ a_- ≠ 0`, and `a_+ + a_- ≠ 0`, then `projCSS` extends smoothly across `0` with
limit `[(a_- γ_+(0) + a_+ γ_-(0)) / (a_+ + a_-) : 1]`. -/
theorem projCSS_limit_of_taylor_add_ne_zero {γp γm : ℝ → ℝ²} {ρp ρm rp rm : ℝ → ℝ}
    {θ₀ ap am : ℝ} {p : ℕ} (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hp : 1 ≤ p)
    (hrp : ContDiffAt ℝ ∞ rp 0) (hrm : ContDiffAt ℝ ∞ rm 0)
    (hexp_p : ∀ᶠ u in 𝓝 (0 : ℝ), ρp u = ap * u ^ p + u ^ (p + 1) * rp u)
    (hexp_m : ∀ᶠ u in 𝓝 (0 : ℝ), ρm u = am * u ^ p + u ^ (p + 1) * rm u)
    (hprod : ap * am ≠ 0) (hsum : ap + am ≠ 0) :
    ContDiff.HasVanishingOrderAt ρp 0 p ∧
      ContDiff.HasVanishingOrderAt ρm 0 p ∧
      projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
          (𝓝 (affineToRP2 ((ap + am)⁻¹ • (am • γp 0 + ap • γm 0)))) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
          affineToRP2 ((ap + am)⁻¹ • (am • γp 0 + ap • γm 0)) := by
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, _, _, _, _⟩
  have hp0 : p ≠ 0 := by omega
  have h0p : ρp 0 = 0 := by
    simpa only [zero_pow hp0, mul_zero, zero_pow (Nat.succ_ne_zero p), zero_mul, add_zero] using
      hexp_p.self_of_nhds
  have h0m : ρm 0 = 0 := by
    simpa only [zero_pow hp0, mul_zero, zero_pow (Nat.succ_ne_zero p), zero_mul, add_zero] using
      hexp_m.self_of_nhds
  have hvec0 : projCSSVec γp γm ρp ρm 0 = 0 := by
    rw [projCSSVec_apply, projPoint_eq_zero_iff]
    simp [radiusSum_apply, h0p, h0m]
  let gp : ℝ → ℝ := fun u ↦ ap + u * rp u
  let gm : ℝ → ℝ := fun u ↦ am + u * rm u
  have hgp : ContDiffAt ℝ ∞ gp 0 := contDiffAt_const.add (contDiffAt_id.mul hrp)
  have hgm : ContDiffAt ℝ ∞ gm 0 := contDiffAt_const.add (contDiffAt_id.mul hrm)
  have hfac_p : ∀ᶠ u in 𝓝 (0 : ℝ), ρp u = u ^ p * gp u := by
    filter_upwards [hexp_p] with u hu
    dsimp only [gp]; rw [hu]; ring
  have hfac_m : ∀ᶠ u in 𝓝 (0 : ℝ), ρm u = u ^ p * gm u := by
    filter_upwards [hexp_m] with u hu
    dsimp only [gm]; rw [hu]; ring
  have hap_ne : gp 0 ≠ 0 := by simpa [gp] using (mul_ne_zero_iff.mp hprod).1
  have ham_ne : gm 0 ≠ 0 := by simpa [gm] using (mul_ne_zero_iff.mp hprod).2
  have hord_p : ContDiff.HasVanishingOrderAt ρp 0 p :=
    ((ContDiff.HasVanishingOrderAt.smul_left hgp (contDiffAt_id.pow p) hap_ne).mpr
      (ContDiff.hasVanishingOrderAt_pow_zero p)).congr_eventuallyEq
      (hfac_p.mono fun u hu ↦ by simp [smul_eq_mul, mul_comm, hu])
  have hord_m : ContDiff.HasVanishingOrderAt ρm 0 p :=
    ((ContDiff.HasVanishingOrderAt.smul_left hgm (contDiffAt_id.pow p) ham_ne).mpr
      (ContDiff.hasVanishingOrderAt_pow_zero p)).congr_eventuallyEq
      (hfac_m.mono fun u hu ↦ by simp [smul_eq_mul, mul_comm, hu])
  have hred0_eq :
      projPoint (((0 : ℝ) ^ (p - min p p) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p p) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p p) * gp 0 + (0 : ℝ) ^ (p - min p p) * gm 0) =
        projPoint (am • γp 0 + ap • γm 0) (ap + am) := by
    simp [gp, gm]
  have hred0_ne :
      projPoint (((0 : ℝ) ^ (p - min p p) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p p) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p p) * gp 0 + (0 : ℝ) ^ (p - min p p) * gm 0) ≠ 0 := by
    rw [hred0_eq]
    exact projPoint_ne_zero_of_ne_zero _ hsum
  obtain ⟨Ŝ, hŜ_ne, hŜ_cd, hŜ0, hcont, htend, hpunc⟩ :=
    exists_reducedProjCSSLift hγp hγm hgp hgm hfac_p hfac_m hred0_ne
  have hval0 : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
      affineToRP2 ((ap + am)⁻¹ • (am • γp 0 + ap • γm 0)) := by
    have hmk : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
        Projectivization.mk ℝ (projPoint (am • γp 0 + ap • γm 0) (ap + am))
          (projPoint_ne_zero_of_ne_zero _ hsum) := by
      congr 1
      exact hŜ0.trans hred0_eq
    rw [hmk, mk_projPoint_eq_affineToRP2 hsum]
  rw [hval0] at htend
  exact ⟨hord_p, hord_m, hvec0, Ŝ, hŜ_ne, hŜ_cd, hcont, hpunc, htend, hval0⟩

/-- Explicit Taylor-expansion form of Proposition 5.1(iii) when `a_+ + a_- = 0`: if
`ρ_+(u) = a_+ u ^ p + u ^ (p + 1) r_+(u)` and `ρ_-(u) = a_- u ^ p + u ^ (p + 1) r_-(u)` near `0`
with `p ≥ 1`, `Δ_γ(0) ≠ 0`, `a_+ a_- ≠ 0`, and `a_+ + a_- = 0`, then `projCSS` extends smoothly
across `0` with limit `[Δ_γ(0) : 0]`. -/
theorem projCSS_limit_of_taylor_add_eq_zero {γp γm : ℝ → ℝ²} {ρp ρm rp rm : ℝ → ℝ}
    {θ₀ ap am : ℝ} {p : ℕ} (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hp : 1 ≤ p)
    (hchord : chordVec γp γm 0 ≠ 0)
    (hrp : ContDiffAt ℝ ∞ rp 0) (hrm : ContDiffAt ℝ ∞ rm 0)
    (hexp_p : ∀ᶠ u in 𝓝 (0 : ℝ), ρp u = ap * u ^ p + u ^ (p + 1) * rp u)
    (hexp_m : ∀ᶠ u in 𝓝 (0 : ℝ), ρm u = am * u ^ p + u ^ (p + 1) * rm u)
    (hprod : ap * am ≠ 0) (hsum : ap + am = 0) :
    projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
          (𝓝 (infToRP2 (chordVec γp γm 0) hchord)) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = infToRP2 (chordVec γp γm 0) hchord := by
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, _, _, _, _⟩
  have hp0 : p ≠ 0 := by omega
  have h0p : ρp 0 = 0 := by
    simpa only [zero_pow hp0, mul_zero, zero_pow (Nat.succ_ne_zero p), zero_mul, add_zero] using
      hexp_p.self_of_nhds
  have h0m : ρm 0 = 0 := by
    simpa only [zero_pow hp0, mul_zero, zero_pow (Nat.succ_ne_zero p), zero_mul, add_zero] using
      hexp_m.self_of_nhds
  have hvec0 : projCSSVec γp γm ρp ρm 0 = 0 := by
    rw [projCSSVec_apply, projPoint_eq_zero_iff]
    simp [radiusSum_apply, h0p, h0m]
  have ham_ne : am ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  have hap_eq : ap = -am := by linarith
  have hvec_dir : am • γp 0 + ap • γm 0 = am • chordVec γp γm 0 := by
    rw [hap_eq, chordVec_apply, neg_smul, smul_sub]; abel
  let gp : ℝ → ℝ := fun u ↦ ap + u * rp u
  let gm : ℝ → ℝ := fun u ↦ am + u * rm u
  have hgp : ContDiffAt ℝ ∞ gp 0 := contDiffAt_const.add (contDiffAt_id.mul hrp)
  have hgm : ContDiffAt ℝ ∞ gm 0 := contDiffAt_const.add (contDiffAt_id.mul hrm)
  have hfac_p : ∀ᶠ u in 𝓝 (0 : ℝ), ρp u = u ^ p * gp u := by
    filter_upwards [hexp_p] with u hu
    dsimp only [gp]; rw [hu]; ring
  have hfac_m : ∀ᶠ u in 𝓝 (0 : ℝ), ρm u = u ^ p * gm u := by
    filter_upwards [hexp_m] with u hu
    dsimp only [gm]; rw [hu]; ring
  have hred0_eq :
      projPoint (((0 : ℝ) ^ (p - min p p) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p p) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p p) * gp 0 + (0 : ℝ) ^ (p - min p p) * gm 0) =
        projPoint (am • chordVec γp γm 0) 0 := by
    simp [gp, gm, hvec_dir, hsum]
  have hred0_ne :
      projPoint (((0 : ℝ) ^ (p - min p p) * gm 0) • γp 0 +
          ((0 : ℝ) ^ (p - min p p) * gp 0) • γm 0)
        ((0 : ℝ) ^ (p - min p p) * gp 0 + (0 : ℝ) ^ (p - min p p) * gm 0) ≠ 0 := by
    rw [hred0_eq]
    exact projPoint_ne_zero_of_vec_ne_zero (smul_ne_zero ham_ne hchord) 0
  obtain ⟨Ŝ, hŜ_ne, hŜ_cd, hŜ0, hcont, htend, hpunc⟩ :=
    exists_reducedProjCSSLift hγp hγm hgp hgm hfac_p hfac_m hred0_ne
  have hval0 : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = infToRP2 (chordVec γp γm 0) hchord := by
    have hmk : Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
        infToRP2 (am • chordVec γp γm 0) (smul_ne_zero ham_ne hchord) := by
      rw [infToRP2_def, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul, hŜ0, hred0_eq]⟩
    rw [hmk, infToRP2_eq_iff]
    exact ⟨am, ham_ne, rfl⟩
  rw [hval0] at htend
  exact ⟨hvec0, Ŝ, hŜ_ne, hŜ_cd, hcont, hpunc, htend, hval0⟩

private lemma exists_taylor_step_of_vanishingOrder {f : ℝ → ℝ} {p : ℕ}
    (hf : ContDiffAt ℝ ∞ f 0) (hord : ContDiff.HasVanishingOrderAt f 0 p) :
    ((p ! : ℝ)⁻¹ * iteratedDeriv p f 0 ≠ 0) ∧
      ∃ r : ℝ → ℝ, ContDiffAt ℝ ∞ r 0 ∧
        ∀ᶠ u in 𝓝 (0 : ℝ),
          f u = ((p ! : ℝ)⁻¹ * iteratedDeriv p f 0) * u ^ p + u ^ (p + 1) * r u := by
  obtain ⟨g, hg, hfac, hg0, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real hf (fun _ hk ↦ hord.iteratedDeriv_eq_zero hk)
  have hsub : ∀ k < 1, iteratedDeriv k (fun u ↦ g u - g 0) 0 = 0 := fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0; simp [iteratedDeriv_zero]
  obtain ⟨r, hr, hr_fac, _, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real (hg.sub contDiffAt_const) hsub
  have hne : (p ! : ℝ)⁻¹ * iteratedDeriv p f 0 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)))
      hord.iteratedDeriv_ne_zero
  refine ⟨hne, r, hr, ?_⟩
  filter_upwards [hfac, hr_fac] with u hu hru
  have hgu : g u = g 0 + u * r u := by simp only [pow_one] at hru; linarith
  rw [hu, hgu, hg0]; ring

/-- Vanishing-order form of Proposition 5.1(iii) when `a_+ + a_- ≠ 0`: if `ρ_+` and `ρ_-` both
have exact positive vanishing order `p` at `0` with leading Taylor coefficients
`a_± = (p!)⁻¹ ρ_±^(p)(0)` satisfying `a_+ + a_- ≠ 0`, then `projCSS` extends across `0` with limit
`[(a_- γ_+(0) + a_+ γ_-(0)) / (a_+ + a_-) : 1]`. -/
theorem projCSS_limit_of_eq_add_ne_zero {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} {p : ℕ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hp : 1 ≤ p)
    (hord_p : ContDiff.HasVanishingOrderAt ρp 0 p)
    (hord_m : ContDiff.HasVanishingOrderAt ρm 0 p)
    (hsum : (p ! : ℝ)⁻¹ * iteratedDeriv p ρp 0 + (p ! : ℝ)⁻¹ * iteratedDeriv p ρm 0 ≠ 0) :
    let ap := (p ! : ℝ)⁻¹ * iteratedDeriv p ρp 0
    let am := (p ! : ℝ)⁻¹ * iteratedDeriv p ρm 0
    projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
          (𝓝 (affineToRP2 ((ap + am)⁻¹ • (am • γp 0 + ap • γm 0)))) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
          affineToRP2 ((ap + am)⁻¹ • (am • γp 0 + ap • γm 0)) := by
  have hpair' := hpair
  rw [hasCommonAnglePairAt_iff] at hpair'
  rcases hpair' with ⟨_, _, hρp, hρm, _, _⟩
  obtain ⟨hap, rp, hrp, hexp_p⟩ := exists_taylor_step_of_vanishingOrder hρp hord_p
  obtain ⟨ham, rm, hrm, hexp_m⟩ := exists_taylor_step_of_vanishingOrder hρm hord_m
  exact (projCSS_limit_of_taylor_add_ne_zero hpair hp hrp hrm hexp_p hexp_m
    (mul_ne_zero hap ham) hsum).2.2

/-- Vanishing-order form of Proposition 5.1(iii) when `a_+ + a_- = 0`: if `ρ_+` and `ρ_-` both
have exact positive vanishing order `p` at `0` with `Δ_γ(0) ≠ 0` and `a_+ + a_- = 0`, then
`projCSS` extends across `0` with limit `[Δ_γ(0) : 0]`. -/
theorem projCSS_limit_of_eq_add_eq_zero {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} {p : ℕ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hp : 1 ≤ p)
    (hchord : chordVec γp γm 0 ≠ 0)
    (hord_p : ContDiff.HasVanishingOrderAt ρp 0 p)
    (hord_m : ContDiff.HasVanishingOrderAt ρm 0 p)
    (hsum : (p ! : ℝ)⁻¹ * iteratedDeriv p ρp 0 + (p ! : ℝ)⁻¹ * iteratedDeriv p ρm 0 = 0) :
    projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
          (𝓝 (infToRP2 (chordVec γp γm 0) hchord)) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = infToRP2 (chordVec γp γm 0) hchord := by
  have hpair' := hpair
  rw [hasCommonAnglePairAt_iff] at hpair'
  rcases hpair' with ⟨_, _, hρp, hρm, _, _⟩
  obtain ⟨hap, rp, hrp, hexp_p⟩ := exists_taylor_step_of_vanishingOrder hρp hord_p
  obtain ⟨ham, rm, hrm, hexp_m⟩ := exists_taylor_step_of_vanishingOrder hρm hord_m
  exact projCSS_limit_of_taylor_add_eq_zero hpair hp hchord hrp hrm hexp_p hexp_m
    (mul_ne_zero hap ham) hsum

/-- Complete resolution of `[0 : 0]` for finite positive vanishing orders `p, q ≥ 1` when
`Δ_γ(0) ≠ 0`, unifying all four cases of Proposition 5.1(ii)–(iii). -/
theorem projCSS_extension_of_vanishingOrder {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} {p q : ℕ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hchord : chordVec γp γm 0 ≠ 0)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hord_p : ContDiff.HasVanishingOrderAt ρp 0 p)
    (hord_m : ContDiff.HasVanishingOrderAt ρm 0 q) :
    let ap := (p ! : ℝ)⁻¹ * iteratedDeriv p ρp 0
    let am := (q ! : ℝ)⁻¹ * iteratedDeriv q ρm 0
    projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0) (L : ℙ ℝ (Fin 3 → ℝ)),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0) (𝓝 L) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = L ∧
        ((p < q ∧ L = affineToRP2 (γm 0)) ∨
          (q < p ∧ L = affineToRP2 (γp 0)) ∨
          (p = q ∧ ap + am ≠ 0 ∧ L = affineToRP2 ((ap + am)⁻¹ • (am • γp 0 + ap • γm 0))) ∨
          (p = q ∧ ap + am = 0 ∧ L = infToRP2 (chordVec γp γm 0) hchord)) := by
  dsimp only
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · obtain ⟨hv0, Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩ :=
      projCSS_limit_of_lt hpair hp hpq hord_p hord_m
    exact ⟨hv0, Ŝ, hŜ_ne, affineToRP2 (γm 0), hcd, hcont, hpunc, htend, hval,
      Or.inl ⟨hpq, rfl⟩⟩
  · by_cases hsum : (p ! : ℝ)⁻¹ * iteratedDeriv p ρp 0 + (p ! : ℝ)⁻¹ * iteratedDeriv p ρm 0 = 0
    · obtain ⟨hv0, Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩ :=
        projCSS_limit_of_eq_add_eq_zero hpair hp hchord hord_p hord_m hsum
      exact ⟨hv0, Ŝ, hŜ_ne, infToRP2 (chordVec γp γm 0) hchord, hcd, hcont, hpunc, htend, hval,
        Or.inr (Or.inr (Or.inr ⟨rfl, hsum, rfl⟩))⟩
    · obtain ⟨hv0, Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩ :=
        projCSS_limit_of_eq_add_ne_zero hpair hp hord_p hord_m hsum
      exact ⟨hv0, Ŝ, hŜ_ne, _, hcd, hcont, hpunc, htend, hval,
        Or.inr (Or.inr (Or.inl ⟨rfl, hsum, rfl⟩))⟩
  · obtain ⟨hv0, Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩ :=
      projCSS_limit_of_gt hpair hq hqp hord_p hord_m
    exact ⟨hv0, Ŝ, hŜ_ne, affineToRP2 (γp 0), hcd, hcont, hpunc, htend, hval,
      Or.inr (Or.inl ⟨hqp, rfl⟩)⟩

/-! ### Projective Radius Ratio `[ρ_+ : ρ_-]` -/

/-- `[ρ_+(u) : ρ_-(u)] = [1 : 1]` iff `Δ_ρ(u) = 0`. -/
theorem projRatio_eq_one_one_iff {ρp ρm : ℝ → ℝ} {u : ℝ} (h : ![ρp u, ρm u] ≠ 0) :
    projRatio ρp ρm u h = Projectivization.mk ℝ ![1, 1] (by simp) ↔ radiusDiff ρp ρm u = 0 := by
  rw [projRatio_def, Projectivization.mk_eq_mk_iff', radiusDiff_apply]
  constructor
  · rintro ⟨c, hc⟩
    have h0 : c = ρp u := by simpa using congrFun hc 0
    have h1 : c = ρm u := by simpa using congrFun hc 1
    linarith
  · intro hdiff
    refine ⟨ρp u, ?_⟩
    ext i; fin_cases i
    · simp
    · simp; linarith

/-- Derivative of the Wigner caustic `E_{1/2}'(u) = (Δ_ρ(u) / 2) • unitTangent (u + θ₀)` near `0`
for a common-angle parallel pair. -/
theorem HasCommonAnglePairAt.eventually_deriv_wignerCaustic {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ}
    {θ₀ : ℝ} (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    ∀ᶠ u in 𝓝 (0 : ℝ), deriv (wignerCaustic γp γm) u =
      ((1 / 2 : ℝ) * radiusDiff ρp ρm u) • unitTangent (u + θ₀) := by
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, _, _, hdp, hdm⟩
  have hγp_diff : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ γp u :=
    ((hγp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun u hu ↦ hu.differentiableAt (by simp)
  have hγm_diff : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ γm u :=
    ((hγm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun u hu ↦ hu.differentiableAt (by simp)
  filter_upwards [hγp_diff, hγm_diff, hdp, hdm] with u hup hum hp hm
  have hw : HasDerivAt (wignerCaustic γp γm) (((1 : ℝ) / 2) • (deriv γp u + deriv γm u)) u := by
    rw [wignerCaustic_def]
    exact (hup.hasDerivAt.fun_add hum.hasDerivAt).const_smul ((1 : ℝ) / 2)
  rw [hw.deriv, hp, hm, neg_smul, ← sub_eq_add_neg, ← sub_smul, smul_smul, radiusDiff_apply]

/-- For a common-angle parallel pair, `[ρ_+(0) : ρ_-(0)] = [1 : 1]` iff `E_{1/2}'(0) = 0`. -/
theorem HasCommonAnglePairAt.projRatio_eq_one_one_iff_deriv_wignerCaustic {γp γm : ℝ → ℝ²}
    {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (h : ![ρp 0, ρm 0] ≠ 0) :
    projRatio ρp ρm 0 h = Projectivization.mk ℝ ![1, 1] (by simp) ↔
      deriv (wignerCaustic γp γm) 0 = 0 := by
  rw [projRatio_eq_one_one_iff, hpair.eventually_deriv_wignerCaustic.self_of_nhds, smul_eq_zero]
  simp

/-- `[ρ_+(u) : ρ_-(u)] = [1 : -1]` iff `Σ_ρ(u) = 0`. -/
theorem projRatio_eq_one_neg_one_iff {ρp ρm : ℝ → ℝ} {u : ℝ} (h : ![ρp u, ρm u] ≠ 0) :
    projRatio ρp ρm u h = Projectivization.mk ℝ ![1, -1] (by simp) ↔ radiusSum ρp ρm u = 0 := by
  rw [projRatio_def, Projectivization.mk_eq_mk_iff', radiusSum_apply]
  constructor
  · rintro ⟨c, hc⟩
    have h0 : c = ρp u := by simpa using congrFun hc 0
    have h1 : -c = ρm u := by simpa using congrFun hc 1
    linarith
  · intro hsum
    refine ⟨ρp u, ?_⟩
    ext i; fin_cases i
    · simp
    · simp; linarith

/-- Whenever `(ρ_+(u), ρ_-(u)) ≠ (0, 0)` and `Δ_γ(u) ≠ 0`, `projCSSVec` is nonzero. -/
theorem projCSSVec_ne_zero_of_ratio_ne_zero {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hratio : ![ρp u, ρm u] ≠ 0) (hchord : chordVec γp γm u ≠ 0) :
    projCSSVec γp γm ρp ρm u ≠ 0 := by
  by_cases hsum : radiusSum ρp ρm u = 0
  · have hρp_eq : ρp u = -ρm u := by rw [radiusSum_apply] at hsum; linarith
    have hρm : ρm u ≠ 0 := by
      intro hm0
      apply hratio
      ext i; fin_cases i <;> simp [hρp_eq, hm0]
    exact projCSSVec_ne_zero_of_radiusSum_eq_zero hchord hsum
      (mul_ne_zero (by rw [hρp_eq]; exact neg_ne_zero.mpr hρm) hρm)
  · exact projCSSVec_ne_zero_of_radiusSum_ne_zero γp γm hsum

/-- When `(ρ_+(u), ρ_-(u)) ≠ (0, 0)` and `Δ_γ(u) ≠ 0`, `[ρ_+(u) : ρ_-(u)] = [1 : -1]` iff the
projective CSS point `S̃(u)` lies on the line at infinity. -/
theorem projRatio_eq_one_neg_one_iff_at_infinity {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hratio : ![ρp u, ρm u] ≠ 0) (hchord : chordVec γp γm u ≠ 0)
    (hc : projCSSVec γp γm ρp ρm u ≠ 0) :
    projRatio ρp ρm u hratio = Projectivization.mk ℝ ![1, -1] (by simp) ↔
      ∃ (v : ℝ²) (hv : v ≠ 0), projCSS γp γm ρp ρm u hc = infToRP2 v hv := by
  rw [projRatio_eq_one_neg_one_iff]
  constructor
  · intro hsum
    have hρp_eq : ρp u = -ρm u := by rw [radiusSum_apply] at hsum; linarith
    have hρm : ρm u ≠ 0 := by
      intro hm0
      apply hratio
      ext i; fin_cases i <;> simp [hρp_eq, hm0]
    have hprod : ρp u * ρm u ≠ 0 :=
      mul_ne_zero (by rw [hρp_eq]; exact neg_ne_zero.mpr hρm) hρm
    exact ⟨chordVec γp γm u, hchord, projCSS_eq_infToRP2_of_radiusSum_eq_zero hchord hsum hprod hc⟩
  · rintro ⟨v, hv, hinf⟩
    by_contra hsum
    have haff := projCSS_eq_affineToRP2_cssCurve hsum hc
    exact affineToRP2_ne_infToRP2 (cssCurve γp γm ρp ρm u) v hv (haff.symm.trans hinf)

/-- `[ρ_+(u) : ρ_-(u)] = [0 : 1]` iff `ρ_+(u) = 0`. -/
theorem projRatio_eq_zero_one_iff {ρp ρm : ℝ → ℝ} {u : ℝ} (h : ![ρp u, ρm u] ≠ 0) :
    projRatio ρp ρm u h = Projectivization.mk ℝ ![0, 1] (by simp) ↔ ρp u = 0 := by
  rw [projRatio_def, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    simpa using (congrFun hc 0).symm
  · intro hp0
    refine ⟨ρm u, ?_⟩
    ext i; fin_cases i <;> simp [hp0]

/-- When `[ρ_+(u) : ρ_-(u)] = [0 : 1]`, the affine CSS point lies at the chord endpoint `γ_+(u)`. -/
theorem cssCurve_eq_left_of_projRatio_eq_zero_one (γp γm : ℝ → ℝ²) {ρp ρm : ℝ → ℝ} {u : ℝ}
    (h : ![ρp u, ρm u] ≠ 0)
    (hr : projRatio ρp ρm u h = Projectivization.mk ℝ ![0, 1] (by simp)) :
    cssCurve γp γm ρp ρm u = γp u := by
  have hp0 : ρp u = 0 := (projRatio_eq_zero_one_iff h).mp hr
  have hm0 : ρm u ≠ 0 := by
    intro hm0
    apply h
    ext i; fin_cases i <;> simp [hp0, hm0]
  rw [cssCurve_apply, radiusSum_apply, hp0, zero_add, div_self hm0, one_smul, chordVec_apply,
    add_sub_cancel]

/-- `[ρ_+(u) : ρ_-(u)] = [1 : 0]` iff `ρ_-(u) = 0`. -/
theorem projRatio_eq_one_zero_iff {ρp ρm : ℝ → ℝ} {u : ℝ} (h : ![ρp u, ρm u] ≠ 0) :
    projRatio ρp ρm u h = Projectivization.mk ℝ ![1, 0] (by simp) ↔ ρm u = 0 := by
  rw [projRatio_def, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    simpa using (congrFun hc 1).symm
  · intro hm0
    refine ⟨ρp u, ?_⟩
    ext i; fin_cases i <;> simp [hm0]

/-- When `[ρ_+(u) : ρ_-(u)] = [1 : 0]`, the affine CSS point lies at the chord endpoint `γ_-(u)`. -/
theorem cssCurve_eq_right_of_projRatio_eq_one_zero (γp γm : ℝ → ℝ²) {ρp ρm : ℝ → ℝ} {u : ℝ}
    (h : ![ρp u, ρm u] ≠ 0)
    (hr : projRatio ρp ρm u h = Projectivization.mk ℝ ![1, 0] (by simp)) :
    cssCurve γp γm ρp ρm u = γm u := by
  have hm0 : ρm u = 0 := (projRatio_eq_one_zero_iff h).mp hr
  simp [cssCurve_apply, hm0]

/-- Derivative of the first affine chart `ρ_+ / ρ_-` of `[ρ_+ : ρ_-]` in terms of the radius
Wronskian `J_ρ`. -/
theorem deriv_div_radii_eq {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hp : DifferentiableAt ℝ ρp u) (hm : DifferentiableAt ℝ ρm u) (hm0 : ρm u ≠ 0) :
    deriv (fun s ↦ ρp s / ρm s) u = -radiusWronskian ρp ρm u / (ρm u) ^ 2 := by
  change deriv (ρp / ρm) u = _
  rw [deriv_div hp hm hm0, radiusWronskian_apply]
  ring

/-- Critical-point criterion for the affine chart `ρ_+ / ρ_-`:
`(ρ_+ / ρ_-)'(u) = 0 ↔ J_ρ(u) = 0`. -/
theorem deriv_div_radii_eq_zero_iff {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hp : DifferentiableAt ℝ ρp u) (hm : DifferentiableAt ℝ ρm u) (hm0 : ρm u ≠ 0) :
    deriv (fun s ↦ ρp s / ρm s) u = 0 ↔ radiusWronskian ρp ρm u = 0 := by
  rw [deriv_div_radii_eq hp hm hm0, div_eq_zero_iff, neg_eq_zero]
  exact or_iff_left (pow_ne_zero 2 hm0)

/-- Derivative of the second affine chart `ρ_- / ρ_+` of `[ρ_+ : ρ_-]` in terms of `J_ρ`. -/
theorem deriv_inv_div_radii_eq {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hp : DifferentiableAt ℝ ρp u) (hm : DifferentiableAt ℝ ρm u) (hp0 : ρp u ≠ 0) :
    deriv (fun s ↦ ρm s / ρp s) u = radiusWronskian ρp ρm u / (ρp u) ^ 2 := by
  change deriv (ρm / ρp) u = _
  rw [deriv_div hm hp hp0, radiusWronskian_apply]
  ring

/-- Critical-point criterion for the affine chart `ρ_- / ρ_+`:
`(ρ_- / ρ_+)'(u) = 0 ↔ J_ρ(u) = 0`. -/
theorem deriv_inv_div_radii_eq_zero_iff {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hp : DifferentiableAt ℝ ρp u) (hm : DifferentiableAt ℝ ρm u) (hp0 : ρp u ≠ 0) :
    deriv (fun s ↦ ρm s / ρp s) u = 0 ↔ radiusWronskian ρp ρm u = 0 := by
  rw [deriv_inv_div_radii_eq hp hm hp0, div_eq_zero_iff]
  exact or_iff_left (pow_ne_zero 2 hp0)

/-- Derivative `S'(0) = (J_ρ(0) / Σ_ρ(0)^2) • Δ_γ(0)` of a finite CSS branch at `0`. -/
theorem HasCommonAnglePairAt.deriv_cssCurve_zero {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    deriv (cssCurve γp γm ρp ρm) 0 =
      (radiusWronskian ρp ρm 0 / (radiusSum ρp ρm 0) ^ 2) • chordVec γp γm 0 := by
  rw [hasCommonAnglePairAt_iff] at hpair
  rcases hpair with ⟨hγp, hγm, hρp, hρm, hdp, hdm⟩
  have hdγp : HasDerivAt γp (ρp 0 • unitTangent θ₀) 0 := by
    have hd := (hγp.differentiableAt (by simp)).hasDerivAt
    have heq := hdp.self_of_nhds
    rwa [heq, zero_add] at hd
  have hdγm : HasDerivAt γm (-ρm 0 • unitTangent θ₀) 0 := by
    have hd := (hγm.differentiableAt (by simp)).hasDerivAt
    have heq := hdm.self_of_nhds
    rwa [heq, zero_add] at hd
  have hdρp : HasDerivAt ρp (deriv ρp 0) 0 := (hρp.differentiableAt (by simp)).hasDerivAt
  have hdρm : HasDerivAt ρm (deriv ρm 0) 0 := (hρm.differentiableAt (by simp)).hasDerivAt
  have hdsum : HasDerivAt (radiusSum ρp ρm) (deriv ρp 0 + deriv ρm 0) 0 := by
    rw [radiusSum_def]; exact hdρp.fun_add hdρm
  have hdlam : HasDerivAt (fun u ↦ ρm u / radiusSum ρp ρm u)
      ((deriv ρm 0 * radiusSum ρp ρm 0 - ρm 0 * (deriv ρp 0 + deriv ρm 0)) /
        (radiusSum ρp ρm 0) ^ 2) 0 :=
    hdρm.div hdsum hsum
  have hdchord : HasDerivAt (chordVec γp γm) (radiusSum ρp ρm 0 • unitTangent θ₀) 0 := by
    rw [chordVec_def]
    convert hdγp.fun_sub hdγm using 1
    rw [radiusSum_apply, add_smul, neg_smul, sub_neg_eq_add]
  have hdS : HasDerivAt (cssCurve γp γm ρp ρm)
      (-ρm 0 • unitTangent θ₀ +
        ((ρm 0 / radiusSum ρp ρm 0) • (radiusSum ρp ρm 0 • unitTangent θ₀) +
          ((deriv ρm 0 * radiusSum ρp ρm 0 - ρm 0 * (deriv ρp 0 + deriv ρm 0)) /
            (radiusSum ρp ρm 0) ^ 2) • chordVec γp γm 0)) 0 := by
    rw [cssCurve_def]
    exact hdγm.fun_add (hdlam.fun_smul hdchord)
  rw [hdS.deriv, smul_smul, div_mul_cancel₀ _ hsum]
  have hwron : deriv ρm 0 * radiusSum ρp ρm 0 - ρm 0 * (deriv ρp 0 + deriv ρm 0) =
      radiusWronskian ρp ρm 0 := by
    rw [radiusSum_apply, radiusWronskian_apply]; ring
  rw [hwron]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Singular points `S'(0) = 0` of a finite CSS branch with `Δ_γ(0) ≠ 0` coincide with zeros of
the radius Wronskian `J_ρ(0) = 0` (the critical points of `[ρ_+ : ρ_-]`). -/
theorem HasCommonAnglePairAt.deriv_cssCurve_zero_eq_zero_iff {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ}
    {θ₀ : ℝ} (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (hchord : chordVec γp γm 0 ≠ 0) :
    deriv (cssCurve γp γm ρp ρm) 0 = 0 ↔ radiusWronskian ρp ρm 0 = 0 := by
  rw [hpair.deriv_cssCurve_zero hsum, smul_eq_zero, or_iff_left hchord, div_eq_zero_iff]
  exact or_iff_left (pow_ne_zero 2 hsum)

/-! ### Concrete Planar Frontal Parallel-Pair Witnesses -/

/-- Explicit smooth planar `3/2`-cusp frontal curve with extended signed radius `ρ(u) = u`. -/
private noncomputable def cusp32Model (u : ℝ) : ℝ² :=
  WithLp.toLp 2 ![u * Real.sin u + Real.cos u, -u * Real.cos u + Real.sin u]

private lemma contDiff_cusp32Model : ContDiff ℝ ∞ cusp32Model := by
  have h : cusp32Model = fun u ↦
      (u * Real.sin u + Real.cos u) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (-u * Real.cos u + Real.sin u) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext u i; fin_cases i <;> simp [cusp32Model]
  rw [h]
  exact (((contDiff_id.mul Real.contDiff_sin).add Real.contDiff_cos).smul contDiff_const).add
    ((((contDiff_id.neg.mul Real.contDiff_cos).add Real.contDiff_sin).smul contDiff_const))

private lemma deriv_cusp32Model (u : ℝ) : deriv cusp32Model u = u • unitTangent u := by
  have h : cusp32Model = fun t ↦
      (t * Real.sin t + Real.cos t) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (-t * Real.cos t + Real.sin t) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext t i; fin_cases i <;> simp [cusp32Model]
  have hd0 : HasDerivAt (fun t ↦ t * Real.sin t + Real.cos t) (u * Real.cos u) u := by
    convert ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_sin u)).fun_add
      (Real.hasDerivAt_cos u) using 1
    ring
  have hd1 : HasDerivAt (fun t ↦ -t * Real.cos t + Real.sin t) (u * Real.sin u) u := by
    convert (((hasDerivAt_id' u).fun_neg).fun_mul (Real.hasDerivAt_cos u)).fun_add
      (Real.hasDerivAt_sin u) using 1
    ring
  have hd : HasDerivAt cusp32Model
      ((u * Real.cos u) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (u * Real.sin u) • WithLp.toLp 2 ![(0 : ℝ), 1]) u := by
    rw [h]
    exact (hd0.smul_const _).fun_add (hd1.smul_const _)
  rw [hd.deriv]
  ext i; fin_cases i <;> simp

/-- Explicit smooth planar `4/3`-cusp frontal curve with extended signed radius `ρ(u) = u ^ 2`. -/
private noncomputable def cusp43Model (u : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(u ^ 2 - 2) * Real.sin u + 2 * u * Real.cos u,
    -(u ^ 2 - 2) * Real.cos u + 2 * u * Real.sin u]

private lemma contDiff_cusp43Model : ContDiff ℝ ∞ cusp43Model := by
  have h : cusp43Model = fun u ↦
      ((u ^ 2 - 2) * Real.sin u + 2 * u * Real.cos u) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (-(u ^ 2 - 2) * Real.cos u + 2 * u * Real.sin u) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext u i; fin_cases i <;> simp [cusp43Model]
  rw [h]
  have hp1 : ContDiff ℝ ∞ (fun u : ℝ ↦ (u ^ 2 - 2) * Real.sin u + 2 * u * Real.cos u) :=
    (((contDiff_id.pow 2).sub contDiff_const).mul Real.contDiff_sin).add
      ((contDiff_const.mul contDiff_id).mul Real.contDiff_cos)
  have hp2 : ContDiff ℝ ∞ (fun u : ℝ ↦ -(u ^ 2 - 2) * Real.cos u + 2 * u * Real.sin u) :=
    ((((contDiff_id.pow 2).sub contDiff_const).neg).mul Real.contDiff_cos).add
      ((contDiff_const.mul contDiff_id).mul Real.contDiff_sin)
  exact (hp1.smul contDiff_const).add (hp2.smul contDiff_const)

private lemma deriv_cusp43Model (u : ℝ) : deriv cusp43Model u = (u ^ 2) • unitTangent u := by
  have h : cusp43Model = fun t ↦
      ((t ^ 2 - 2) * Real.sin t + 2 * t * Real.cos t) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (-(t ^ 2 - 2) * Real.cos t + 2 * t * Real.sin t) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext t i; fin_cases i <;> simp [cusp43Model]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2) (2 * u) u := by
    convert ((hasDerivAt_id' u).fun_pow 2).sub_const 2 using 1; ring
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
    convert (hasDerivAt_id' u).const_mul 2 using 1; ring
  have hd0 : HasDerivAt (fun t ↦ (t ^ 2 - 2) * Real.sin t + 2 * t * Real.cos t)
      (u ^ 2 * Real.cos u) u := by
    convert (hsq.fun_mul (Real.hasDerivAt_sin u)).fun_add
      (hlin.fun_mul (Real.hasDerivAt_cos u)) using 1
    ring
  have hd1 : HasDerivAt (fun t ↦ -(t ^ 2 - 2) * Real.cos t + 2 * t * Real.sin t)
      (u ^ 2 * Real.sin u) u := by
    convert ((hsq.fun_neg).fun_mul (Real.hasDerivAt_cos u)).fun_add
      (hlin.fun_mul (Real.hasDerivAt_sin u)) using 1
    ring
  have hd : HasDerivAt cusp43Model
      ((u ^ 2 * Real.cos u) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (u ^ 2 * Real.sin u) • WithLp.toLp 2 ![(0 : ℝ), 1]) u := by
    rw [h]
    exact (hd0.smul_const _).fun_add (hd1.smul_const _)
  rw [hd.deriv]
  ext i; fin_cases i <;> simp

/-- Concrete planar frontal parallel-pair witness instantiating Proposition 5.1(ii)
(`p = 1 < q = 2`): a `3/2`-cusp frontal paired with an opposite `4/3`-cusp frontal has transverse
chord at `0` and projective CSS limit `[γ_-(0) : 1]`. -/
theorem exists_cusp32_cusp43_projectiveCSS_witness :
    ∃ (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ),
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧
      IsTransverseChordAt γp γm 0 0 ∧
      ContDiff.HasVanishingOrderAt ρp 0 1 ∧
      ContDiff.HasVanishingOrderAt ρm 0 2 ∧
      projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
          (𝓝 (affineToRP2 (γm 0))) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) = affineToRP2 (γm 0) := by
  let γp : ℝ → ℝ² := cusp32Model
  let γm : ℝ → ℝ² := fun u ↦ -cusp43Model u
  let ρp : ℝ → ℝ := fun u ↦ u
  let ρm : ℝ → ℝ := fun u ↦ u ^ 2
  have hpair : HasCommonAnglePairAt γp γm ρp ρm 0 := by
    rw [hasCommonAnglePairAt_iff]
    refine ⟨contDiff_cusp32Model.contDiffAt, contDiff_cusp43Model.neg.contDiffAt,
      contDiffAt_id, contDiffAt_id.pow 2, Filter.Eventually.of_forall fun u ↦ ?_,
      Filter.Eventually.of_forall fun u ↦ ?_⟩
    · simp [γp, ρp, deriv_cusp32Model]
    · have hd : deriv γm u = -deriv cusp43Model u := deriv.neg
      rw [hd, deriv_cusp43Model, add_zero, neg_smul]
  have htrans : IsTransverseChordAt γp γm 0 0 := by
    rw [isTransverseChordAt_iff, det2_apply]
    simp [chordVec_apply, γp, γm, cusp32Model, cusp43Model]
  have hord_p : ContDiff.HasVanishingOrderAt ρp 0 1 := by simp [ρp]
  have hord_m : ContDiff.HasVanishingOrderAt ρm 0 2 :=
    ContDiff.hasVanishingOrderAt_pow_zero 2
  obtain ⟨hv0, Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩ :=
    projCSS_limit_of_lt hpair le_rfl (by omega : 1 < 2) hord_p hord_m
  exact ⟨γp, γm, ρp, ρm, hpair, htrans, hord_p, hord_m, hv0,
    Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩

/-- Concrete planar `3/2`-cusp parallel-pair witnesses instantiating both subcases (`a_+ + a_- ≠ 0`
and `a_+ + a_- = 0`) of Proposition 5.1(iii) with transverse chords at `0`. -/
theorem exists_cusp32_equalOrder_projectiveCSS_witnesses :
    (∃ (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ),
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧
      IsTransverseChordAt γp γm 0 0 ∧
      ContDiff.HasVanishingOrderAt ρp 0 1 ∧
      ContDiff.HasVanishingOrderAt ρm 0 1 ∧
      deriv ρp 0 + deriv ρm 0 ≠ 0 ∧
      deriv ρp 0 = deriv ρm 0 ∧
      projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
          (𝓝 (affineToRP2 (((2 : ℝ)⁻¹) • (γp 0 + γm 0)))) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
          affineToRP2 (((2 : ℝ)⁻¹) • (γp 0 + γm 0))) ∧
    (∃ (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (hchord : chordVec γp γm 0 ≠ 0),
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧
      IsTransverseChordAt γp γm 0 0 ∧
      ContDiff.HasVanishingOrderAt ρp 0 1 ∧
      ContDiff.HasVanishingOrderAt ρm 0 1 ∧
      deriv ρp 0 + deriv ρm 0 = 0 ∧
      projCSSVec γp γm ρp ρm 0 = 0 ∧
      ∃ (Ŝ : ℝ → Fin 3 → ℝ) (hŜ_ne : ∀ u, Ŝ u ≠ 0),
        ContDiffAt ℝ ∞ Ŝ 0 ∧
        ContinuousAt (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) 0 ∧
        (∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ h : projCSSVec γp γm ρp ρm u ≠ 0,
          projCSS γp γm ρp ρm u h = Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) ∧
        Tendsto (fun u ↦ Projectivization.mk ℝ (Ŝ u) (hŜ_ne u)) (𝓝[≠] 0)
          (𝓝 (infToRP2 (chordVec γp γm 0) hchord)) ∧
        Projectivization.mk ℝ (Ŝ 0) (hŜ_ne 0) =
          infToRP2 (chordVec γp γm 0) hchord) := by
  let shift : ℝ² := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hord_id : ContDiff.HasVanishingOrderAt (fun u : ℝ ↦ u) 0 1 := by simp
  constructor
  · let γp : ℝ → ℝ² := cusp32Model
    let γm : ℝ → ℝ² := fun u ↦ -cusp32Model u - shift
    let ρp : ℝ → ℝ := fun u ↦ u
    let ρm : ℝ → ℝ := fun u ↦ u
    have hpair : HasCommonAnglePairAt γp γm ρp ρm 0 := by
      rw [hasCommonAnglePairAt_iff]
      refine ⟨contDiff_cusp32Model.contDiffAt,
        (contDiff_cusp32Model.neg.sub contDiff_const).contDiffAt,
        contDiffAt_id, contDiffAt_id, Filter.Eventually.of_forall fun u ↦ ?_,
        Filter.Eventually.of_forall fun u ↦ ?_⟩
      · simp [γp, ρp, deriv_cusp32Model]
      · have hd32 :=
          ((contDiff_cusp32Model.contDiffAt (x := u)).differentiableAt (by simp)).hasDerivAt
        have hd : HasDerivAt γm (-deriv cusp32Model u) u := hd32.neg.sub_const shift
        rw [hd.deriv, deriv_cusp32Model, add_zero, neg_smul]
    have htrans : IsTransverseChordAt γp γm 0 0 := by
      rw [isTransverseChordAt_iff, det2_apply]
      simp [chordVec_apply, γp, γm, cusp32Model, shift]
    have hdsum : deriv ρp 0 + deriv ρm 0 ≠ 0 := by simp [ρp, ρm]
    have hdeq : deriv ρp 0 = deriv ρm 0 := rfl
    have hd1 : iteratedDeriv 1 ρp 0 = 1 := by simp [ρp, iteratedDeriv_one]
    have hsum : (1! : ℝ)⁻¹ * iteratedDeriv 1 ρp 0 + (1! : ℝ)⁻¹ * iteratedDeriv 1 ρm 0 ≠ 0 := by
      simp [ρp, ρm, hd1]
    obtain ⟨hv0, Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩ :=
      projCSS_limit_of_eq_add_ne_zero hpair le_rfl hord_id hord_id hsum
    have hpt : (((1! : ℝ)⁻¹ * iteratedDeriv 1 ρp 0 + (1! : ℝ)⁻¹ * iteratedDeriv 1 ρm 0)⁻¹) •
        (((1! : ℝ)⁻¹ * iteratedDeriv 1 ρm 0) • γp 0 +
          ((1! : ℝ)⁻¹ * iteratedDeriv 1 ρp 0) • γm 0) =
        ((2 : ℝ)⁻¹) • (γp 0 + γm 0) := by
      simp [ρp, ρm, hd1, one_add_one_eq_two]
    rw [hpt] at htend hval
    exact ⟨γp, γm, ρp, ρm, hpair, htrans, hord_id, hord_id, hdsum, hdeq, hv0,
      Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩
  · let γp : ℝ → ℝ² := cusp32Model
    let γm : ℝ → ℝ² := fun u ↦ cusp32Model u - shift
    let ρp : ℝ → ℝ := fun u ↦ u
    let ρm : ℝ → ℝ := fun u ↦ -u
    have hpair : HasCommonAnglePairAt γp γm ρp ρm 0 := by
      rw [hasCommonAnglePairAt_iff]
      refine ⟨contDiff_cusp32Model.contDiffAt,
        (contDiff_cusp32Model.sub contDiff_const).contDiffAt,
        contDiffAt_id, contDiffAt_id.neg, Filter.Eventually.of_forall fun u ↦ ?_,
        Filter.Eventually.of_forall fun u ↦ ?_⟩
      · simp [γp, ρp, deriv_cusp32Model]
      · have hd : HasDerivAt γm (deriv cusp32Model u) u :=
          (contDiff_cusp32Model.differentiable (by simp)).differentiableAt.hasDerivAt.sub_const
            shift
        rw [hd.deriv, deriv_cusp32Model, add_zero]
        simp [ρm]
    have htrans : IsTransverseChordAt γp γm 0 0 := by
      rw [isTransverseChordAt_iff, det2_apply]
      simp [chordVec_apply, γp, γm, cusp32Model, shift]
    have hchord : chordVec γp γm 0 ≠ 0 := by
      intro hc0
      have hdet := htrans
      rw [isTransverseChordAt_iff, hc0, det2_zero_left] at hdet
      exact hdet rfl
    have hord_neg : ContDiff.HasVanishingOrderAt ρm 0 1 := hord_id.neg
    have hdsum : deriv ρp 0 + deriv ρm 0 = 0 := by simp [ρp, ρm]
    have hsum : (1! : ℝ)⁻¹ * iteratedDeriv 1 ρp 0 + (1! : ℝ)⁻¹ * iteratedDeriv 1 ρm 0 = 0 := by
      simp [ρp, ρm, iteratedDeriv_one]
    obtain ⟨hv0, Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩ :=
      projCSS_limit_of_eq_add_eq_zero hpair le_rfl hchord hord_id hord_neg hsum
    exact ⟨γp, γm, ρp, ρm, hchord, hpair, htrans, hord_id, hord_neg, hdsum, hv0,
      Ŝ, hŜ_ne, hcd, hcont, hpunc, htend, hval⟩

end Papers.arxiv_2609_14653
