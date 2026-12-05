module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Filippov
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import Papers.arxiv_2603_00779.BiochemicalModel

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonsmooth Biochemical Ca²⁺–NO Dynamics: Filippov Regions, Equilibria, and Stability

This module formalizes the Filippov switching-region decomposition, regular/boundary/virtual
equilibria, Jacobian Hurwitz stability, sliding pseudo-equilibrium, and oscillatory parameter regime
for the dimensionless $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ kinetic subsystem of Jaszczak-Dyka and
Płociniczak (`arXiv:2603.00779v1`), extending `Papers.«arxiv-2603.00779».BiochemicalModel`.

## Main declarations

1. **Filippov switching regions on `sigmaBoundary`**:
   - `filippovAttractingRegion_eq_empty`, `filippovSlidingRegion_eq_escaping`,
     `mem_filippovEscapingRegion_iff`, `mem_filippovTangentSet_iff`, and
     `mem_filippovCrossingRegion_iff`.
2. **Equilibria, Jacobians, Hurwitz stability, node classification, and pseudo-equilibrium**:
   - `eqMinus`, `eqPlus`, `fieldMinus_eq_zero_iff`, `fieldPlus_eq_zero_iff`,
     and exact equivalences with `ODE.IsRegularEquilibrium`, `ODE.IsBoundaryEquilibrium`,
     and `ODE.IsVirtualEquilibrium`.
   - `jacobianMinus`, `jacobianPlus`, `fieldMinus_hasFDerivAt`, `fieldPlus_hasFDerivAt`,
     exact characteristic polynomial roots (`-1`, `-α`, and `-α * (ζ + 1)`), Routh–Hurwitz
     conditions, stable-node vs. degenerate-stable-node classification via
     `ODE.charpoly_finTwo_{stableNode,degenerateStableNode,hurwitz_trichotomy}`,
     `isLocallyAsymptoticallyStable_fieldMinus_eqMinus`, and
     `isLocallyAsymptoticallyStable_fieldPlus_eqPlus`.
   - `pseudoEqWeight`, `pseudoEq`, affine equilibrium identities, `ODE.filippovWeight` and
     `ODE.filippovSlidingVec` identifications, and `ODE.IsFilippovPseudoEquilibrium` in both
     the oscillatory and bistable parameter regimes.
3. **Oscillatory parameter regime and physiological instantiations**:
   - `OscillationRegime`, `oscillationRegime_iff`, `oscillationRegime_iff_algebraic`,
     threshold chain `0 < β / α - 1 < (β + γ) / α - 1 < ζ`,
     `physiologicalParams_oscillationRegime`, `physiologicalDimensionalParams_oscillationRegime`,
     and `physiologicalParams_dynamics_summary`.

## Source correspondence

- Specification source: `main.tex`, Section 3.1 (Table 1) and
  Section 3.2 (with `OscillationRegime` introduced in Section 3.3).
-/

@[expose] public section

open Filter Matrix Polynomial Set
open scoped Topology

namespace Papers.arxiv_2603_00779

/-! ### 1. Filippov Switching-Region Characterizations on `sigmaBoundary` -/

section FilippovRegions

/-- On `sigmaBoundary`, the attracting sliding region is empty for every `p : BiochemicalParams`. -/
theorem filippovAttractingRegion_eq_empty (p : BiochemicalParams) :
    ODE.filippovAttractingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) = ∅ := by
  ext x
  simp only [ODE.mem_filippovAttractingRegion_iff, ODE.isFilippovAttracting_iff,
    switchingNormal_apply, fieldPlus_apply, fieldMinus_apply, mem_empty_iff_false, iff_false,
    not_and]
  intro _ h1 h2
  linarith [p.γ_pos]

/-- On `sigmaBoundary`, the Filippov sliding region coincides with the escaping region. -/
theorem filippovSlidingRegion_eq_escaping (p : BiochemicalParams) :
    ODE.filippovSlidingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) =
    ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) := by
  ext x
  simp only [ODE.mem_filippovSlidingRegion_iff, ODE.mem_filippovEscapingRegion_iff,
    ODE.isFilippovSliding_iff_attracting_or_escaping, ODE.isFilippovAttracting_iff,
    switchingNormal_apply, fieldPlus_apply, fieldMinus_apply]
  constructor
  · rintro ⟨hx, ⟨h1, h2⟩ | he⟩
    · exfalso; linarith [p.γ_pos]
    · exact ⟨hx, he⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, Or.inr he⟩

private lemma normal_fieldMinus_neg_iff {p : BiochemicalParams} {x : ℝ × ℝ} (hx : x.2 = 1) :
    switchingNormal (fieldMinus p x) < 0 ↔ p.β / p.α - 1 < x.1 := by
  rw [switchingNormal_apply, fieldMinus_apply, hx, mul_one]
  dsimp only
  rw [show p.β / p.α - 1 < x.1 ↔ p.β / p.α < x.1 + 1 from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, div_lt_iff₀ p.α_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma normal_fieldMinus_pos_iff {p : BiochemicalParams} {x : ℝ × ℝ} (hx : x.2 = 1) :
    0 < switchingNormal (fieldMinus p x) ↔ x.1 < p.β / p.α - 1 := by
  rw [switchingNormal_apply, fieldMinus_apply, hx, mul_one]
  dsimp only
  rw [show x.1 < p.β / p.α - 1 ↔ x.1 + 1 < p.β / p.α from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, lt_div_iff₀ p.α_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma normal_fieldPlus_pos_iff {p : BiochemicalParams} {x : ℝ × ℝ} (hx : x.2 = 1) :
    0 < switchingNormal (fieldPlus p x) ↔ x.1 < (p.β + p.γ) / p.α - 1 := by
  rw [switchingNormal_apply, fieldPlus_apply, hx, mul_one]
  dsimp only
  rw [show x.1 < (p.β + p.γ) / p.α - 1 ↔ x.1 + 1 < (p.β + p.γ) / p.α from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, lt_div_iff₀ p.α_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma normal_fieldPlus_neg_iff {p : BiochemicalParams} {x : ℝ × ℝ} (hx : x.2 = 1) :
    switchingNormal (fieldPlus p x) < 0 ↔ (p.β + p.γ) / p.α - 1 < x.1 := by
  rw [switchingNormal_apply, fieldPlus_apply, hx, mul_one]
  dsimp only
  rw [show (p.β + p.γ) / p.α - 1 < x.1 ↔ (p.β + p.γ) / p.α < x.1 + 1 from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, div_lt_iff₀ p.α_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Membership characterization of the escaping sliding region on `sigmaBoundary`:
`N ∈ (β / α - 1, (β + γ) / α - 1)`. -/
theorem mem_filippovEscapingRegion_iff {p : BiochemicalParams} {x : ℝ × ℝ} :
    x ∈ ODE.filippovEscapingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ↔
    x ∈ sigmaBoundary ∧ p.β / p.α - 1 < x.1 ∧ x.1 < (p.β + p.γ) / p.α - 1 := by
  rw [ODE.mem_filippovEscapingRegion_iff, ODE.isFilippovEscaping_iff]
  constructor
  · rintro ⟨hx, h1, h2⟩
    have hx2 : x.2 = 1 := sub_eq_zero.mp hx.2
    exact ⟨hx, (normal_fieldMinus_neg_iff hx2).mp h2, (normal_fieldPlus_pos_iff hx2).mp h1⟩
  · rintro ⟨hx, h1, h2⟩
    have hx2 : x.2 = 1 := sub_eq_zero.mp hx.2
    exact ⟨hx, (normal_fieldPlus_pos_iff hx2).mpr h2, (normal_fieldMinus_neg_iff hx2).mpr h1⟩

/-- Membership characterization of the tangency set on `sigmaBoundary`:
`N = β / α - 1` or `N = (β + γ) / α - 1`. -/
theorem mem_filippovTangentSet_iff {p : BiochemicalParams} {x : ℝ × ℝ} :
    x ∈ ODE.filippovTangentSet sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ↔
    x ∈ sigmaBoundary ∧ (x.1 = p.β / p.α - 1 ∨ x.1 = (p.β + p.γ) / p.α - 1) := by
  rw [ODE.mem_filippovTangentSet_iff, ODE.isFilippovTangent_iff_eq_zero]
  refine and_congr_right fun hx ↦ ?_
  have hx2 : x.2 = 1 := sub_eq_zero.mp hx.2
  have hα : p.α ≠ 0 := p.α_ne_zero
  simp only [switchingNormal_apply, fieldPlus_apply, fieldMinus_apply, hx2, mul_one]
  rw [or_comm]
  refine or_congr ?_ ?_ <;> constructor <;> intro h
  · have hmul : (x.1 + 1) * p.α = p.β := by linarith
    have hdiv : x.1 + 1 = p.β / p.α := (eq_div_iff hα).mpr hmul
    linarith
  · have hmul : (x.1 + 1) * p.α = p.β := (eq_div_iff hα).mp (by linarith)
    linarith
  · have hmul : (x.1 + 1) * p.α = p.β + p.γ := by linarith
    have hdiv : x.1 + 1 = (p.β + p.γ) / p.α := (eq_div_iff hα).mpr hmul
    linarith
  · have hmul : (x.1 + 1) * p.α = p.β + p.γ := (eq_div_iff hα).mp (by linarith)
    linarith

/-- Membership characterization of the crossing region on `sigmaBoundary`:
`N < β / α - 1` or `(β + γ) / α - 1 < N`. -/
theorem mem_filippovCrossingRegion_iff {p : BiochemicalParams} {x : ℝ × ℝ} :
    x ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) ↔
    x ∈ sigmaBoundary ∧ (x.1 < p.β / p.α - 1 ∨ (p.β + p.γ) / p.α - 1 < x.1) := by
  rw [ODE.mem_filippovCrossingRegion_iff, ODE.isFilippovCrossing_iff_same_sign]
  refine and_congr_right fun hx ↦ ?_
  have hx2 : x.2 = 1 := sub_eq_zero.mp hx.2
  have hgap : p.β / p.α - 1 < (p.β + p.γ) / p.α - 1 := by
    have : p.β / p.α < (p.β + p.γ) / p.α :=
      div_lt_div_of_pos_right (lt_add_of_pos_right p.β p.γ_pos) p.α_pos
    linarith
  rw [normal_fieldPlus_pos_iff hx2, normal_fieldMinus_pos_iff hx2,
    normal_fieldPlus_neg_iff hx2, normal_fieldMinus_neg_iff hx2]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h.trans hgap, h⟩
    · exact Or.inr ⟨h, hgap.trans h⟩

end FilippovRegions

/-! ### 2. Equilibria, Jacobians, Stability, and Pseudo-Equilibrium -/

section EquilibriaAndStability

/-- Equilibrium point `P_st⁻ = (0, β / α)` of the sub-threshold field `fieldMinus`. -/
noncomputable def eqMinus (p : BiochemicalParams) : ℝ × ℝ := (0, p.β / p.α)

theorem eqMinus_def (p : BiochemicalParams) : eqMinus p = (0, p.β / p.α) := rfl
@[simp, grind =] theorem eqMinus_fst (p : BiochemicalParams) : (eqMinus p).1 = 0 := rfl
@[simp, grind =] theorem eqMinus_snd (p : BiochemicalParams) : (eqMinus p).2 = p.β / p.α := rfl

theorem eqMinus_mem_positiveQuadrant (p : BiochemicalParams) : eqMinus p ∈ positiveQuadrant :=
  ⟨le_rfl, (div_pos p.β_pos p.α_pos).le⟩

/-- Equilibrium point `P_st⁺ = (ζ, (β + γ) / (α * (ζ + 1)))` of `fieldPlus`. -/
noncomputable def eqPlus (p : BiochemicalParams) : ℝ × ℝ :=
  (p.ζ, (p.β + p.γ) / (p.α * (p.ζ + 1)))

theorem eqPlus_def (p : BiochemicalParams) :
    eqPlus p = (p.ζ, (p.β + p.γ) / (p.α * (p.ζ + 1))) := rfl
@[simp, grind =] theorem eqPlus_fst (p : BiochemicalParams) : (eqPlus p).1 = p.ζ := rfl
@[simp, grind =] theorem eqPlus_snd (p : BiochemicalParams) :
    (eqPlus p).2 = (p.β + p.γ) / (p.α * (p.ζ + 1)) := rfl

theorem eqPlus_mem_positiveQuadrant (p : BiochemicalParams) : eqPlus p ∈ positiveQuadrant :=
  ⟨p.ζ_pos.le, (div_pos (add_pos p.β_pos p.γ_pos) p.α_mul_ζ_add_one_pos).le⟩

/-- Exact characterization of zeros of `fieldMinus p`. -/
theorem fieldMinus_eq_zero_iff (p : BiochemicalParams) (x : ℝ × ℝ) :
    fieldMinus p x = 0 ↔ x = eqMinus p := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  simp only [Prod.ext_iff, fieldMinus_apply, Prod.fst_zero, Prod.snd_zero, eqMinus_fst, eqMinus_snd]
  constructor
  · rintro ⟨hx1, hx2⟩
    have h1 : x.1 = 0 := by linarith
    refine ⟨h1, ?_⟩
    rw [h1, zero_add, mul_one] at hx2
    rw [eq_div_iff hα]; linarith
  · rintro ⟨hx1, hx2⟩
    refine ⟨by linarith, ?_⟩
    rw [hx1, hx2, zero_add, mul_one]; field_simp [hα]; ring

theorem fieldMinus_eqMinus (p : BiochemicalParams) : fieldMinus p (eqMinus p) = 0 :=
  (fieldMinus_eq_zero_iff p (eqMinus p)).mpr rfl

theorem fieldPlus_eqMinus (p : BiochemicalParams) : fieldPlus p (eqMinus p) = (p.ζ, p.γ) := by
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [fieldPlus_apply, eqMinus_fst, eqMinus_snd, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩; field_simp [hα]; ring

theorem fieldPlus_eqMinus_ne_zero (p : BiochemicalParams) : fieldPlus p (eqMinus p) ≠ 0 := by
  intro h; have h1 : (fieldPlus p (eqMinus p)).1 = 0 := congrArg Prod.fst h
  rw [fieldPlus_eqMinus] at h1; exact p.ζ_ne_zero h1

/-- Exact characterization of zeros of `fieldPlus p`. -/
theorem fieldPlus_eq_zero_iff (p : BiochemicalParams) (x : ℝ × ℝ) :
    fieldPlus p x = 0 ↔ x = eqPlus p := by
  have hden : p.α * (p.ζ + 1) ≠ 0 := p.α_mul_ζ_add_one_pos.ne'
  simp only [Prod.ext_iff, fieldPlus_apply, Prod.fst_zero, Prod.snd_zero, eqPlus_fst, eqPlus_snd]
  constructor
  · rintro ⟨hx1, hx2⟩
    have h1 : x.1 = p.ζ := by linarith
    refine ⟨h1, ?_⟩
    rw [h1] at hx2; rw [eq_div_iff hden]; linarith
  · rintro ⟨hx1, hx2⟩
    refine ⟨by linarith, ?_⟩
    rw [hx1, hx2, show -p.α * (p.ζ + 1) * ((p.β + p.γ) / (p.α * (p.ζ + 1))) =
      -(p.α * (p.ζ + 1) * ((p.β + p.γ) / (p.α * (p.ζ + 1)))) by ring,
      mul_div_cancel₀ (p.β + p.γ) hden]
    ring

theorem fieldPlus_eqPlus (p : BiochemicalParams) : fieldPlus p (eqPlus p) = 0 :=
  (fieldPlus_eq_zero_iff p (eqPlus p)).mpr rfl

theorem fieldMinus_eqPlus (p : BiochemicalParams) : fieldMinus p (eqPlus p) = (-p.ζ, -p.γ) := by
  have hden : p.α * (p.ζ + 1) ≠ 0 := p.α_mul_ζ_add_one_pos.ne'
  rw [fieldMinus_apply, eqPlus_fst, eqPlus_snd, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩
  rw [show -p.α * (p.ζ + 1) * ((p.β + p.γ) / (p.α * (p.ζ + 1))) =
    -(p.α * (p.ζ + 1) * ((p.β + p.γ) / (p.α * (p.ζ + 1)))) by ring,
    mul_div_cancel₀ (p.β + p.γ) hden]
  ring

theorem fieldMinus_eqPlus_ne_zero (p : BiochemicalParams) : fieldMinus p (eqPlus p) ≠ 0 := by
  intro h; have h1 : (fieldMinus p (eqPlus p)).1 = 0 := congrArg Prod.fst h
  rw [fieldMinus_eqPlus] at h1; exact p.ζ_ne_zero (neg_eq_zero.mp h1)

/-- At most one subsystem field in `fieldPair p` vanishes at any point `x : ℝ × ℝ`. -/
theorem fieldPair_eq_zero_unique (p : BiochemicalParams) (x : ℝ × ℝ) :
    ∀ b₁ b₂ : Bool, fieldPair p b₁ x = 0 → fieldPair p b₂ x = 0 → b₁ = b₂ := by
  intro b₁ b₂ h₁ h₂
  cases b₁ <;> cases b₂
  · rfl
  · rw [fieldPair_false, fieldMinus_eq_zero_iff] at h₁
    rw [fieldPair_true, h₁] at h₂; exact absurd h₂ (fieldPlus_eqMinus_ne_zero p)
  · rw [fieldPair_true, fieldPlus_eq_zero_iff] at h₁
    rw [fieldPair_false, h₁] at h₂; exact absurd h₂ (fieldMinus_eqPlus_ne_zero p)
  · rfl

/-- `eqMinus p` is a regular equilibrium of `(regionPartition, fieldPair p)` iff `p.β < p.α`. -/
theorem isRegularEquilibrium_eqMinus_iff (p : BiochemicalParams) :
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqMinus p) ↔ p.β < p.α := by
  rw [ODE.isRegularEquilibrium_iff]
  constructor
  · rintro ⟨b, hb, hfb⟩
    cases b
    · simp only [regionPartition_false, mem_sigmaMinus_iff, switchingFn_apply, eqMinus_snd] at hb
      exact (div_lt_one p.α_pos).mp (sub_neg.mp hb.2)
    · rw [fieldPair_true] at hfb; exact absurd hfb (fieldPlus_eqMinus_ne_zero p)
  · intro hlt
    refine ⟨false, ?_, fieldMinus_eqMinus p⟩
    simp only [regionPartition_false, mem_sigmaMinus_iff, switchingFn_apply, eqMinus_snd, sub_neg]
    exact ⟨eqMinus_mem_positiveQuadrant p, (div_lt_one p.α_pos).mpr hlt⟩

/-- `eqMinus p` is a boundary equilibrium of `(sigmaBoundary, fieldPair p)` iff `p.β = p.α`. -/
theorem isBoundaryEquilibrium_eqMinus_iff (p : BiochemicalParams) :
    ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqMinus p) ↔ p.β = p.α := by
  rw [ODE.isBoundaryEquilibrium_iff]
  constructor
  · rintro ⟨hb, _⟩
    simp only [mem_sigmaBoundary_iff, switchingFn_apply, eqMinus_snd, sub_eq_zero] at hb
    exact (div_eq_one_iff_eq p.α_ne_zero).mp hb.2
  · intro heq
    refine ⟨?_, ⟨false, fieldMinus_eqMinus p⟩⟩
    simp only [mem_sigmaBoundary_iff, switchingFn_apply, eqMinus_snd, sub_eq_zero]
    exact ⟨eqMinus_mem_positiveQuadrant p, (div_eq_one_iff_eq p.α_ne_zero).mpr heq⟩

/-- `eqMinus p` is a virtual equilibrium of `(regionPartition, fieldPair p)` iff `p.α < p.β`. -/
theorem isVirtualEquilibrium_eqMinus_iff (p : BiochemicalParams) :
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) ↔ p.α < p.β := by
  rw [ODE.isVirtualEquilibrium_iff]
  constructor
  · rintro ⟨i, j, hij, hxj, hfi⟩
    cases i <;> cases j
    · exact absurd rfl hij
    · simp only [regionPartition_true, mem_sigmaPlus_iff, switchingFn_apply, eqMinus_snd,
        sub_pos] at hxj
      exact (one_lt_div p.α_pos).mp hxj.2
    · rw [fieldPair_true] at hfi; exact absurd hfi (fieldPlus_eqMinus_ne_zero p)
    · exact absurd rfl hij
  · intro hgt
    refine ⟨false, true, by decide, ?_, fieldMinus_eqMinus p⟩
    simp only [regionPartition_true, mem_sigmaPlus_iff, switchingFn_apply, eqMinus_snd, sub_pos]
    exact ⟨eqMinus_mem_positiveQuadrant p, (one_lt_div p.α_pos).mpr hgt⟩

/-- `eqPlus p` is a regular equilibrium of `(regionPartition, fieldPair p)` iff
`p.α * (p.ζ + 1) - p.γ < p.β`. -/
theorem isRegularEquilibrium_eqPlus_iff (p : BiochemicalParams) :
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) (eqPlus p) ↔
      p.α * (p.ζ + 1) - p.γ < p.β := by
  have hden : 0 < p.α * (p.ζ + 1) := p.α_mul_ζ_add_one_pos
  rw [ODE.isRegularEquilibrium_iff]
  constructor
  · rintro ⟨b, hb, hfb⟩
    cases b
    · rw [fieldPair_false] at hfb; exact absurd hfb (fieldMinus_eqPlus_ne_zero p)
    · simp only [regionPartition_true, mem_sigmaPlus_iff, switchingFn_apply, eqPlus_snd,
        sub_pos] at hb
      linarith [(one_lt_div hden).mp hb.2]
  · intro hlt
    refine ⟨true, ?_, fieldPlus_eqPlus p⟩
    simp only [regionPartition_true, mem_sigmaPlus_iff, switchingFn_apply, eqPlus_snd, sub_pos]
    exact ⟨eqPlus_mem_positiveQuadrant p, (one_lt_div hden).mpr (by linarith)⟩

/-- `eqPlus p` is a boundary equilibrium of `(sigmaBoundary, fieldPair p)` iff
`p.β = p.α * (p.ζ + 1) - p.γ`. -/
theorem isBoundaryEquilibrium_eqPlus_iff (p : BiochemicalParams) :
    ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) (eqPlus p) ↔
      p.β = p.α * (p.ζ + 1) - p.γ := by
  have hden : 0 < p.α * (p.ζ + 1) := p.α_mul_ζ_add_one_pos
  rw [ODE.isBoundaryEquilibrium_iff]
  constructor
  · rintro ⟨hb, _⟩
    simp only [mem_sigmaBoundary_iff, switchingFn_apply, eqPlus_snd, sub_eq_zero] at hb
    linarith [(div_eq_one_iff_eq hden.ne').mp hb.2]
  · intro heq
    refine ⟨?_, ⟨true, fieldPlus_eqPlus p⟩⟩
    simp only [mem_sigmaBoundary_iff, switchingFn_apply, eqPlus_snd, sub_eq_zero]
    exact ⟨eqPlus_mem_positiveQuadrant p, (div_eq_one_iff_eq hden.ne').mpr (by linarith)⟩

/-- `eqPlus p` is a virtual equilibrium of `(regionPartition, fieldPair p)` iff
`p.β < p.α * (p.ζ + 1) - p.γ`. -/
theorem isVirtualEquilibrium_eqPlus_iff (p : BiochemicalParams) :
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) ↔
      p.β < p.α * (p.ζ + 1) - p.γ := by
  have hden : 0 < p.α * (p.ζ + 1) := p.α_mul_ζ_add_one_pos
  rw [ODE.isVirtualEquilibrium_iff]
  constructor
  · rintro ⟨i, j, hij, hxj, hfi⟩
    cases i <;> cases j
    · exact absurd rfl hij
    · rw [fieldPair_false] at hfi; exact absurd hfi (fieldMinus_eqPlus_ne_zero p)
    · simp only [regionPartition_false, mem_sigmaMinus_iff, switchingFn_apply, eqPlus_snd,
        sub_neg] at hxj
      linarith [(div_lt_one hden).mp hxj.2]
    · exact absurd rfl hij
  · intro hlt
    refine ⟨true, false, by decide, ?_, fieldPlus_eqPlus p⟩
    simp only [regionPartition_false, mem_sigmaMinus_iff, switchingFn_apply, eqPlus_snd, sub_neg]
    exact ⟨eqPlus_mem_positiveQuadrant p, (div_lt_one hden).mpr (by linarith)⟩

/-- Complete classification of regular equilibria of `(regionPartition, fieldPair p)` in `ℝ × ℝ`. -/
theorem isRegularEquilibrium_iff_eq (p : BiochemicalParams) (x : ℝ × ℝ) :
    ODE.IsRegularEquilibrium regionPartition (fieldPair p) x ↔
      (x = eqMinus p ∧ p.β < p.α) ∨ (x = eqPlus p ∧ p.α * (p.ζ + 1) - p.γ < p.β) := by
  constructor
  · rintro ⟨b, hb, hfb⟩
    cases b
    · rw [fieldPair_false, fieldMinus_eq_zero_iff] at hfb; rw [hfb] at hb ⊢
      exact Or.inl ⟨rfl, (isRegularEquilibrium_eqMinus_iff p).mp ⟨false, hb, fieldMinus_eqMinus p⟩⟩
    · rw [fieldPair_true, fieldPlus_eq_zero_iff] at hfb; rw [hfb] at hb ⊢
      exact Or.inr ⟨rfl, (isRegularEquilibrium_eqPlus_iff p).mp ⟨true, hb, fieldPlus_eqPlus p⟩⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (isRegularEquilibrium_eqMinus_iff p).mpr h
    · exact (isRegularEquilibrium_eqPlus_iff p).mpr h

/-- Complete classification of boundary equilibria of `(sigmaBoundary, fieldPair p)` in `ℝ × ℝ`. -/
theorem isBoundaryEquilibrium_iff_eq (p : BiochemicalParams) (x : ℝ × ℝ) :
    ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) x ↔
      (x = eqMinus p ∧ p.β = p.α) ∨ (x = eqPlus p ∧ p.β = p.α * (p.ζ + 1) - p.γ) := by
  constructor
  · rintro ⟨hb, b, hfb⟩
    cases b
    · rw [fieldPair_false, fieldMinus_eq_zero_iff] at hfb; rw [hfb] at hb ⊢
      exact Or.inl ⟨rfl, (isBoundaryEquilibrium_eqMinus_iff p).mp
        ⟨hb, ⟨false, fieldMinus_eqMinus p⟩⟩⟩
    · rw [fieldPair_true, fieldPlus_eq_zero_iff] at hfb; rw [hfb] at hb ⊢
      exact Or.inr ⟨rfl, (isBoundaryEquilibrium_eqPlus_iff p).mp
        ⟨hb, ⟨true, fieldPlus_eqPlus p⟩⟩⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (isBoundaryEquilibrium_eqMinus_iff p).mpr h
    · exact (isBoundaryEquilibrium_eqPlus_iff p).mpr h

/-- Complete classification of virtual equilibria of `(regionPartition, fieldPair p)` in `ℝ × ℝ`. -/
theorem isVirtualEquilibrium_iff_eq (p : BiochemicalParams) (x : ℝ × ℝ) :
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) x ↔
      (x = eqMinus p ∧ p.α < p.β) ∨ (x = eqPlus p ∧ p.β < p.α * (p.ζ + 1) - p.γ) := by
  constructor
  · rintro ⟨i, j, hij, hxj, hfi⟩
    cases i
    · rw [fieldPair_false, fieldMinus_eq_zero_iff] at hfi; rw [hfi] at hxj ⊢
      exact Or.inl ⟨rfl, (isVirtualEquilibrium_eqMinus_iff p).mp
        ⟨false, j, hij, hxj, fieldMinus_eqMinus p⟩⟩
    · rw [fieldPair_true, fieldPlus_eq_zero_iff] at hfi; rw [hfi] at hxj ⊢
      exact Or.inr ⟨rfl, (isVirtualEquilibrium_eqPlus_iff p).mp
        ⟨true, j, hij, hxj, fieldPlus_eqPlus p⟩⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (isVirtualEquilibrium_eqMinus_iff p).mpr h
    · exact (isVirtualEquilibrium_eqPlus_iff p).mpr h

/-- Mutual exclusivity of regular, boundary, and virtual equilibria for `(regionPartition,
sigmaBoundary, fieldPair p)`. -/
theorem equilibrium_taxonomy_disjoint (p : BiochemicalParams) (x : ℝ × ℝ) :
    (ODE.IsBoundaryEquilibrium sigmaBoundary (fieldPair p) x →
      ¬ ODE.IsRegularEquilibrium regionPartition (fieldPair p) x ∧
      ¬ ODE.IsVirtualEquilibrium regionPartition (fieldPair p) x) ∧
    (ODE.IsRegularEquilibrium regionPartition (fieldPair p) x →
      ¬ ODE.IsVirtualEquilibrium regionPartition (fieldPair p) x) :=
  ⟨fun hb ↦
    ⟨ODE.not_isRegularEquilibrium_of_isBoundaryEquilibrium
      disjoint_sigmaBoundary_regionPartition hb,
     ODE.not_isVirtualEquilibrium_of_isBoundaryEquilibrium
      disjoint_sigmaBoundary_regionPartition hb⟩,
   ODE.not_isVirtualEquilibrium_of_isRegularEquilibrium pairwise_disjoint_regionPartition
     (fieldPair_eq_zero_unique p x)⟩

/-- Jacobian matrix `[[-1, 0], [-α * C, -α * (N + 1)]]` of `fieldMinus p` at `x = (N, C)`. -/
def jacobianMinus (p : BiochemicalParams) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else 0)
    else (if j = 0 then -p.α * x.2 else -p.α * (x.1 + 1))

/-- Jacobian matrix `[[-1, 0], [-α * C, -α * (N + 1)]]` of `fieldPlus p` at `x = (N, C)`. -/
def jacobianPlus (p : BiochemicalParams) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMinus p x

theorem jacobianMinus_def (p : BiochemicalParams) (x : ℝ × ℝ) :
    jacobianMinus p x = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -1 else 0)
      else (if j = 0 then -p.α * x.2 else -p.α * (x.1 + 1)) := rfl

theorem jacobianPlus_def (p : BiochemicalParams) (x : ℝ × ℝ) :
    jacobianPlus p x = jacobianMinus p x := rfl

@[simp, grind =] theorem jacobianMinus_00 (p : BiochemicalParams) (x : ℝ × ℝ) :
    jacobianMinus p x 0 0 = -1 := rfl
@[simp, grind =] theorem jacobianMinus_01 (p : BiochemicalParams) (x : ℝ × ℝ) :
    jacobianMinus p x 0 1 = 0 := rfl
@[simp, grind =] theorem jacobianMinus_10 (p : BiochemicalParams) (x : ℝ × ℝ) :
    jacobianMinus p x 1 0 = -p.α * x.2 := rfl
@[simp, grind =] theorem jacobianMinus_11 (p : BiochemicalParams) (x : ℝ × ℝ) :
    jacobianMinus p x 1 1 = -p.α * (x.1 + 1) := rfl
@[simp, grind =] theorem jacobianPlus_eq_jacobianMinus (p : BiochemicalParams) (x : ℝ × ℝ) :
    jacobianPlus p x = jacobianMinus p x := rfl

/-- Total Fréchet derivative of `fieldMinus p` at `x` is `ODE.prodMatrixCLM (jacobianMinus p x)`. -/
theorem fieldMinus_hasFDerivAt (p : BiochemicalParams) (x : ℝ × ℝ) :
    HasFDerivAt (fieldMinus p) (ODE.prodMatrixCLM (jacobianMinus p x)) x := by
  let π₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.1) (-π₁) x := π₁.hasFDerivAt.fun_neg
  have h2a : HasFDerivAt (fun q : ℝ × ℝ ↦ -p.α * (q.1 + 1)) ((-p.α) • π₁) x :=
    (π₁.hasFDerivAt.add_const (1 : ℝ)).const_mul (-p.α)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ -p.α * (q.1 + 1) * q.2 + p.β)
      ((-p.α * (x.1 + 1)) • π₂ + x.2 • ((-p.α) • π₁)) x :=
    (h2a.mul π₂.hasFDerivAt).add_const p.β
  have hclm : (-π₁).prod ((-p.α * (x.1 + 1)) • π₂ + x.2 • ((-p.α) • π₁)) =
      ODE.prodMatrixCLM (jacobianMinus p x) := by
    refine ContinuousLinearMap.ext fun q ↦ Prod.ext ?_ ?_
    · simp [π₁, π₂]
    · simp [π₁, π₂]; ring
  rw [← hclm]; exact h1.prodMk h2

/-- Total Fréchet derivative of `fieldPlus p` at `x` is `ODE.prodMatrixCLM (jacobianPlus p x)`. -/
theorem fieldPlus_hasFDerivAt (p : BiochemicalParams) (x : ℝ × ℝ) :
    HasFDerivAt (fieldPlus p) (ODE.prodMatrixCLM (jacobianPlus p x)) x := by
  have hplus : fieldPlus p = fun q ↦ fieldMinus p q + (p.ζ, p.γ) := by ext q <;> simp
  rw [hplus, jacobianPlus_eq_jacobianMinus]
  exact (fieldMinus_hasFDerivAt p x).add_const (p.ζ, p.γ)

@[simp] theorem jacobianMinus_eqMinus_trace (p : BiochemicalParams) :
    (jacobianMinus p (eqMinus p)).trace = -1 - p.α := by
  rw [Matrix.trace_fin_two, jacobianMinus_00, jacobianMinus_11, eqMinus_fst]; ring

@[simp] theorem jacobianMinus_eqMinus_det (p : BiochemicalParams) :
    (jacobianMinus p (eqMinus p)).det = p.α := by
  rw [Matrix.det_fin_two, jacobianMinus_00, jacobianMinus_01, jacobianMinus_10, jacobianMinus_11,
    eqMinus_fst]; ring

theorem jacobianMinus_eqMinus_trace_neg (p : BiochemicalParams) :
    (jacobianMinus p (eqMinus p)).trace < 0 := by
  rw [jacobianMinus_eqMinus_trace]; linarith [p.α_pos]

theorem jacobianMinus_eqMinus_det_pos (p : BiochemicalParams) :
    0 < (jacobianMinus p (eqMinus p)).det := by
  rw [jacobianMinus_eqMinus_det]; exact p.α_pos

/-- Exact characteristic polynomial roots of `jacobianMinus p (eqMinus p)` are `-1` and `-p.α`. -/
theorem jacobianMinus_eqMinus_charpoly_eval_eq_zero_iff (p : BiochemicalParams) (μ : ℂ) :
    ((jacobianMinus p (eqMinus p)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (-1 : ℂ) ∨ μ = (-p.α : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two,
    jacobianMinus_eqMinus_trace, jacobianMinus_eqMinus_det,
    show μ ^ 2 - ((-1 - p.α : ℝ) : ℂ) * μ + ((p.α : ℝ) : ℂ) =
        (μ - (-1 : ℂ)) * (μ - (-p.α : ℂ)) by push_cast; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem jacobianMinus_eqMinus_eigenvalues_re_neg (p : BiochemicalParams) :
    ∀ μ : ℂ, ((jacobianMinus p (eqMinus p)).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0 := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff]
  exact ⟨jacobianMinus_eqMinus_trace_neg p, jacobianMinus_eqMinus_det_pos p⟩

/-- Local asymptotic stability of `eqMinus p` for `fieldMinus p`. -/
theorem isLocallyAsymptoticallyStable_fieldMinus_eqMinus (p : BiochemicalParams) :
    ODE.IsLocallyAsymptoticallyStable (fieldMinus p) (eqMinus p) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (fieldMinus_eqMinus p)
    (fieldMinus_hasFDerivAt p (eqMinus p)) (jacobianMinus_eqMinus_trace_neg p)
    (jacobianMinus_eqMinus_det_pos p)

theorem jacobianMinus_eqMinus_discriminant (p : BiochemicalParams) :
    (jacobianMinus p (eqMinus p)).trace ^ 2 - 4 * (jacobianMinus p (eqMinus p)).det =
      (p.α - 1) ^ 2 := by
  rw [jacobianMinus_eqMinus_trace, jacobianMinus_eqMinus_det]; ring

/-- When `p.α ≠ 1`, `eqMinus p` is a planar stable node with two distinct negative real
eigenvalues `r₂ < r₁ < 0` equal to `min (-1) (-p.α)` and `max (-1) (-p.α)`. -/
theorem jacobianMinus_eqMinus_stableNode {p : BiochemicalParams} (hα : p.α ≠ 1) :
    let M := jacobianMinus p (eqMinus p);
    let s := Real.sqrt (M.trace ^ 2 - 4 * M.det);
    let r₁ := (M.trace + s) / 2;
    let r₂ := (M.trace - s) / 2;
    4 * M.det < M.trace ^ 2 ∧ r₂ < r₁ ∧ r₁ < 0 ∧ r₂ < 0 ∧
      r₁ = max (-1) (-p.α) ∧ r₂ = min (-1) (-p.α) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) := by
  intro M s r₁ r₂
  have hdisc_eq : M.trace ^ 2 - 4 * M.det = (p.α - 1) ^ 2 := jacobianMinus_eqMinus_discriminant p
  have hdisc : 4 * M.det < M.trace ^ 2 := by
    have hsq : 0 < (p.α - 1) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hα)
    linarith
  have hnode := ODE.charpoly_finTwo_stableNode (jacobianMinus_eqMinus_trace_neg p)
    (jacobianMinus_eqMinus_det_pos p) hdisc
  have hs : s = |p.α - 1| := by
    dsimp [s]; rw [hdisc_eq, Real.sqrt_sq_eq_abs]
  have htr : M.trace = -1 - p.α := jacobianMinus_eqMinus_trace p
  have hr₁ : r₁ = max (-1) (-p.α) := by
    dsimp [r₁]; rw [hs, htr]
    rcases le_or_gt 1 p.α with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (by linarith)]; ring
    · rw [abs_of_neg (sub_neg.mpr h), max_eq_right (by linarith)]; ring
  have hr₂ : r₂ = min (-1) (-p.α) := by
    dsimp [r₂]; rw [hs, htr]
    rcases le_or_gt 1 p.α with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]; ring
    · rw [abs_of_neg (sub_neg.mpr h), min_eq_left (by linarith)]; ring
  exact ⟨hdisc, hnode.1, hnode.2.1, hnode.2.2.1, hr₁, hr₂, hnode.2.2.2⟩

/-- When `p.α = 1`, `eqMinus p` is a planar degenerate stable node with unique repeated
eigenvalue `-1 < 0`. -/
theorem jacobianMinus_eqMinus_degenerateStableNode {p : BiochemicalParams} (hα : p.α = 1) :
    let M := jacobianMinus p (eqMinus p);
    M.trace ^ 2 = 4 * M.det ∧ M.trace / 2 = -1 ∧ M.trace / 2 < 0 ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (-1 : ℂ) := by
  intro M
  have hdisc : M.trace ^ 2 = 4 * M.det := by
    have := jacobianMinus_eqMinus_discriminant p; rw [hα, sub_self] at this; nlinarith
  have htr2 : M.trace / 2 = -1 := by dsimp [M]; rw [jacobianMinus_eqMinus_trace, hα]; norm_num
  have hdeg := ODE.charpoly_finTwo_degenerateStableNode (jacobianMinus_eqMinus_trace_neg p) hdisc
  refine ⟨hdisc, htr2, hdeg.1, fun μ ↦ ?_⟩
  rw [hdeg.2 μ, htr2]; norm_num

/-- The Hurwitz trichotomy for `jacobianMinus p (eqMinus p)` excludes foci: it is a stable node
when `p.α ≠ 1` and a degenerate stable node when `p.α = 1`. -/
theorem jacobianMinus_eqMinus_node_classification (p : BiochemicalParams) :
    ¬ (jacobianMinus p (eqMinus p)).trace ^ 2 < 4 * (jacobianMinus p (eqMinus p)).det ∧
    ((jacobianMinus p (eqMinus p)).trace ^ 2 = 4 * (jacobianMinus p (eqMinus p)).det ↔
      p.α = 1) := by
  have hdisc := jacobianMinus_eqMinus_discriminant p
  constructor
  · have hsq : 0 ≤ (p.α - 1) ^ 2 := sq_nonneg _
    linarith
  · constructor
    · intro h
      have hsq : (p.α - 1) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro h
      rw [h, sub_self] at hdisc; nlinarith

theorem jacobianPlus_eqPlus_trace (p : BiochemicalParams) :
    (jacobianPlus p (eqPlus p)).trace = -1 - p.α * (p.ζ + 1) := by
  rw [jacobianPlus_eq_jacobianMinus, Matrix.trace_fin_two, jacobianMinus_00, jacobianMinus_11,
    eqPlus_fst]; ring

theorem jacobianPlus_eqPlus_det (p : BiochemicalParams) :
    (jacobianPlus p (eqPlus p)).det = p.α * (p.ζ + 1) := by
  rw [jacobianPlus_eq_jacobianMinus, Matrix.det_fin_two, jacobianMinus_00, jacobianMinus_01,
    jacobianMinus_10, jacobianMinus_11, eqPlus_fst]; ring

theorem jacobianPlus_eqPlus_trace_neg (p : BiochemicalParams) :
    (jacobianPlus p (eqPlus p)).trace < 0 := by
  rw [jacobianPlus_eqPlus_trace]; linarith [p.α_mul_ζ_add_one_pos]

theorem jacobianPlus_eqPlus_det_pos (p : BiochemicalParams) :
    0 < (jacobianPlus p (eqPlus p)).det := by
  rw [jacobianPlus_eqPlus_det]; exact p.α_mul_ζ_add_one_pos

/-- Exact characteristic polynomial roots of `jacobianPlus p (eqPlus p)` are `-1` and
`-p.α * (p.ζ + 1)`. -/
theorem jacobianPlus_eqPlus_charpoly_eval_eq_zero_iff (p : BiochemicalParams) (μ : ℂ) :
    ((jacobianPlus p (eqPlus p)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (-1 : ℂ) ∨ μ = (-(p.α * (p.ζ + 1)) : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two,
    jacobianPlus_eqPlus_trace, jacobianPlus_eqPlus_det,
    show μ ^ 2 - ((-1 - p.α * (p.ζ + 1) : ℝ) : ℂ) * μ + ((p.α * (p.ζ + 1) : ℝ) : ℂ) =
        (μ - (-1 : ℂ)) * (μ - (-(p.α * (p.ζ + 1)) : ℂ)) by push_cast; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem jacobianPlus_eqPlus_eigenvalues_re_neg (p : BiochemicalParams) :
    ∀ μ : ℂ, ((jacobianPlus p (eqPlus p)).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0 := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff]
  exact ⟨jacobianPlus_eqPlus_trace_neg p, jacobianPlus_eqPlus_det_pos p⟩

/-- Local asymptotic stability of `eqPlus p` for `fieldPlus p`. -/
theorem isLocallyAsymptoticallyStable_fieldPlus_eqPlus (p : BiochemicalParams) :
    ODE.IsLocallyAsymptoticallyStable (fieldPlus p) (eqPlus p) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (fieldPlus_eqPlus p)
    (fieldPlus_hasFDerivAt p (eqPlus p)) (jacobianPlus_eqPlus_trace_neg p)
    (jacobianPlus_eqPlus_det_pos p)

theorem jacobianPlus_eqPlus_discriminant (p : BiochemicalParams) :
    (jacobianPlus p (eqPlus p)).trace ^ 2 - 4 * (jacobianPlus p (eqPlus p)).det =
      (p.α * (p.ζ + 1) - 1) ^ 2 := by
  rw [jacobianPlus_eqPlus_trace, jacobianPlus_eqPlus_det]; ring

/-- When `p.α ≠ 1 / (p.ζ + 1)`, `eqPlus p` is a planar stable node with two distinct negative
real eigenvalues `r₂ < r₁ < 0` equal to `min (-1) (-p.α * (p.ζ + 1))` and
`max (-1) (-p.α * (p.ζ + 1))`. -/
theorem jacobianPlus_eqPlus_stableNode {p : BiochemicalParams} (hα : p.α ≠ 1 / (p.ζ + 1)) :
    let M := jacobianPlus p (eqPlus p);
    let s := Real.sqrt (M.trace ^ 2 - 4 * M.det);
    let r₁ := (M.trace + s) / 2;
    let r₂ := (M.trace - s) / 2;
    4 * M.det < M.trace ^ 2 ∧ r₂ < r₁ ∧ r₁ < 0 ∧ r₂ < 0 ∧
      r₁ = max (-1) (-(p.α * (p.ζ + 1))) ∧ r₂ = min (-1) (-(p.α * (p.ζ + 1))) ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) := by
  intro M s r₁ r₂
  have hζ1 : p.ζ + 1 ≠ 0 := p.ζ_add_one_pos.ne'
  have hne : p.α * (p.ζ + 1) ≠ 1 := fun heq ↦ hα (eq_div_of_mul_eq hζ1 heq)
  have hdisc_eq : M.trace ^ 2 - 4 * M.det = (p.α * (p.ζ + 1) - 1) ^ 2 :=
    jacobianPlus_eqPlus_discriminant p
  have hdisc : 4 * M.det < M.trace ^ 2 := by
    have hsq : 0 < (p.α * (p.ζ + 1) - 1) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith
  have hnode := ODE.charpoly_finTwo_stableNode (jacobianPlus_eqPlus_trace_neg p)
    (jacobianPlus_eqPlus_det_pos p) hdisc
  have hs : s = |p.α * (p.ζ + 1) - 1| := by
    dsimp [s]; rw [hdisc_eq, Real.sqrt_sq_eq_abs]
  have htr : M.trace = -1 - p.α * (p.ζ + 1) := jacobianPlus_eqPlus_trace p
  have hr₁ : r₁ = max (-1) (-(p.α * (p.ζ + 1))) := by
    dsimp [r₁]; rw [hs, htr]
    rcases le_or_gt 1 (p.α * (p.ζ + 1)) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (by linarith)]; ring
    · rw [abs_of_neg (sub_neg.mpr h), max_eq_right (by linarith)]; ring
  have hr₂ : r₂ = min (-1) (-(p.α * (p.ζ + 1))) := by
    dsimp [r₂]; rw [hs, htr]
    rcases le_or_gt 1 (p.α * (p.ζ + 1)) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]; ring
    · rw [abs_of_neg (sub_neg.mpr h), min_eq_left (by linarith)]; ring
  exact ⟨hdisc, hnode.1, hnode.2.1, hnode.2.2.1, hr₁, hr₂, hnode.2.2.2⟩

/-- When `p.α = 1 / (p.ζ + 1)`, `eqPlus p` is a planar degenerate stable node with unique repeated
eigenvalue `-1 < 0` (correcting the printed `α = ζ + 1` in `main.tex:773`). -/
theorem jacobianPlus_eqPlus_degenerateStableNode {p : BiochemicalParams}
    (hα : p.α = 1 / (p.ζ + 1)) :
    let M := jacobianPlus p (eqPlus p);
    M.trace ^ 2 = 4 * M.det ∧ M.trace / 2 = -1 ∧ M.trace / 2 < 0 ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (-1 : ℂ) := by
  intro M
  have hmul : p.α * (p.ζ + 1) = 1 := by rw [hα, one_div, inv_mul_cancel₀ p.ζ_add_one_pos.ne']
  have hdisc : M.trace ^ 2 = 4 * M.det := by
    have := jacobianPlus_eqPlus_discriminant p; rw [hmul, sub_self] at this; nlinarith
  have htr2 : M.trace / 2 = -1 := by
    change (jacobianPlus p (eqPlus p)).trace / 2 = -1
    rw [jacobianPlus_eqPlus_trace, hmul]; norm_num
  have hdeg := ODE.charpoly_finTwo_degenerateStableNode (jacobianPlus_eqPlus_trace_neg p) hdisc
  refine ⟨hdisc, htr2, hdeg.1, fun μ ↦ ?_⟩
  rw [hdeg.2 μ, htr2]; norm_num

/-- The Hurwitz trichotomy for `jacobianPlus p (eqPlus p)` excludes foci: it is a stable node
when `p.α ≠ 1 / (p.ζ + 1)` and a degenerate stable node iff `p.α = 1 / (p.ζ + 1)`. -/
theorem jacobianPlus_eqPlus_node_classification (p : BiochemicalParams) :
    ¬ (jacobianPlus p (eqPlus p)).trace ^ 2 < 4 * (jacobianPlus p (eqPlus p)).det ∧
    ((jacobianPlus p (eqPlus p)).trace ^ 2 = 4 * (jacobianPlus p (eqPlus p)).det ↔
      p.α = 1 / (p.ζ + 1)) := by
  have hdisc := jacobianPlus_eqPlus_discriminant p
  constructor
  · have hsq : 0 ≤ (p.α * (p.ζ + 1) - 1) ^ 2 := sq_nonneg _
    linarith
  · constructor
    · intro h
      have hsq : (p.α * (p.ζ + 1) - 1) ^ 2 = 0 := by linarith
      have hmul : p.α * (p.ζ + 1) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      exact eq_div_of_mul_eq p.ζ_add_one_pos.ne' hmul
    · intro h
      have hmul : p.α * (p.ζ + 1) = 1 := by rw [h, one_div, inv_mul_cancel₀ p.ζ_add_one_pos.ne']
      rw [hmul, sub_self] at hdisc; nlinarith

/-- Filippov sliding weight `α_P = (α - β) / (γ - α * ζ)` of the pseudo-equilibrium. -/
noncomputable def pseudoEqWeight (p : BiochemicalParams) : ℝ :=
  (p.α - p.β) / (p.γ - p.α * p.ζ)

theorem pseudoEqWeight_def (p : BiochemicalParams) :
    pseudoEqWeight p = (p.α - p.β) / (p.γ - p.α * p.ζ) := rfl

@[simp, grind =] theorem pseudoEqWeight_apply (p : BiochemicalParams) :
    pseudoEqWeight p = (p.α - p.β) / (p.γ - p.α * p.ζ) := rfl

/-- Filippov pseudo-equilibrium `P_ps = (ζ * α_P, 1)` on the switching boundary `C = 1`. -/
noncomputable def pseudoEq (p : BiochemicalParams) : ℝ × ℝ :=
  (p.ζ * pseudoEqWeight p, 1)

theorem pseudoEq_def (p : BiochemicalParams) : pseudoEq p = (p.ζ * pseudoEqWeight p, 1) := rfl
@[simp, grind =] theorem pseudoEq_fst (p : BiochemicalParams) :
    (pseudoEq p).1 = p.ζ * pseudoEqWeight p := rfl
@[simp, grind =] theorem pseudoEq_snd (p : BiochemicalParams) : (pseudoEq p).2 = 1 := rfl

theorem fieldMinus_pseudoEq {p : BiochemicalParams} (h : p.γ ≠ p.α * p.ζ) :
    fieldMinus p (pseudoEq p) = (-p.ζ * pseudoEqWeight p, -p.γ * pseudoEqWeight p) := by
  have hden : p.γ - p.α * p.ζ ≠ 0 := sub_ne_zero.mpr h
  rw [fieldMinus_apply, pseudoEq_fst, pseudoEq_snd, pseudoEqWeight_apply, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩; field_simp [hden]; ring

theorem fieldPlus_pseudoEq {p : BiochemicalParams} (h : p.γ ≠ p.α * p.ζ) :
    fieldPlus p (pseudoEq p) = (p.ζ * (1 - pseudoEqWeight p), p.γ * (1 - pseudoEqWeight p)) := by
  have hden : p.γ - p.α * p.ζ ≠ 0 := sub_ne_zero.mpr h
  rw [fieldPlus_apply, pseudoEq_fst, pseudoEq_snd, pseudoEqWeight_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> (field_simp [hden]; ring)

/-- Exact affine/convex combination equilibrium identity for `pseudoEq p` when `p.γ ≠ p.α * p.ζ`:
`F₁(P_ps) + α_P • (F₂(P_ps) - F₁(P_ps)) = 0`. -/
theorem fieldMinus_add_pseudoEqWeight_smul_sub_eq_zero {p : BiochemicalParams}
    (h : p.γ ≠ p.α * p.ζ) :
    fieldMinus p (pseudoEq p) +
      pseudoEqWeight p • (fieldPlus p (pseudoEq p) - fieldMinus p (pseudoEq p)) = 0 := by
  rw [fieldMinus_pseudoEq h, fieldPlus_pseudoEq h]; ext <;> simp <;> ring

/-- Convex combination form `(1 - α_P) • F₁(P_ps) + α_P • F₂(P_ps) = 0`. -/
theorem one_sub_pseudoEqWeight_smul_add_eq_zero {p : BiochemicalParams}
    (h : p.γ ≠ p.α * p.ζ) :
    (1 - pseudoEqWeight p) • fieldMinus p (pseudoEq p) +
      pseudoEqWeight p • fieldPlus p (pseudoEq p) = 0 := by
  rw [← fieldMinus_add_pseudoEqWeight_smul_sub_eq_zero h]; ext <;> simp <;> ring

/-- Identification of `pseudoEqWeight p` with `ODE.filippovWeight` at `pseudoEq p`. -/
theorem filippovWeight_pseudoEq {p : BiochemicalParams} (h : p.γ ≠ p.α * p.ζ) :
    ODE.filippovWeight switchingNormal (fieldPlus p (pseudoEq p)) (fieldMinus p (pseudoEq p)) =
      pseudoEqWeight p := by
  rw [ODE.filippovWeight_def, switchingNormal_apply, switchingNormal_apply,
    fieldPlus_pseudoEq h, fieldMinus_pseudoEq h]
  have hγ : p.γ ≠ 0 := p.γ_ne_zero
  field_simp [hγ]; ring

/-- Vanishing of `ODE.filippovSlidingVec` at `pseudoEq p` when `p.γ ≠ p.α * p.ζ`. -/
theorem filippovSlidingVec_pseudoEq_eq_zero {p : BiochemicalParams} (h : p.γ ≠ p.α * p.ζ) :
    ODE.filippovSlidingVec switchingNormal (fieldPlus p (pseudoEq p)) (fieldMinus p (pseudoEq p)) =
      0 := by
  rw [ODE.filippovSlidingVec_def, filippovWeight_pseudoEq h, add_comm]
  exact one_sub_pseudoEqWeight_smul_add_eq_zero h

private theorem pseudoEq_mem_sigmaBoundary_of_nonneg {p : BiochemicalParams}
    (hw : 0 ≤ pseudoEqWeight p) : pseudoEq p ∈ sigmaBoundary := by
  refine ⟨⟨mul_nonneg p.ζ_pos.le hw, zero_le_one⟩, ?_⟩
  simp only [switchingFn_apply, pseudoEq_snd, sub_self]

private theorem isFilippovEscaping_pseudoEq_of_mem_Ioo {p : BiochemicalParams}
    (h : p.γ ≠ p.α * p.ζ) (hw0 : 0 < pseudoEqWeight p) (hw1 : pseudoEqWeight p < 1) :
    ODE.IsFilippovEscaping switchingNormal
      (fieldPlus p (pseudoEq p)) (fieldMinus p (pseudoEq p)) := by
  rw [ODE.isFilippovEscaping_iff, switchingNormal_apply, switchingNormal_apply,
    fieldPlus_pseudoEq h, fieldMinus_pseudoEq h]
  exact ⟨mul_pos p.γ_pos (sub_pos.mpr hw1), mul_neg_of_neg_of_pos (neg_neg_of_pos p.γ_pos) hw0⟩

private theorem isFilippovPseudoEquilibrium_of_mem_Ioo {p : BiochemicalParams}
    (h : p.γ ≠ p.α * p.ζ) (hw0 : 0 < pseudoEqWeight p) (hw1 : pseudoEqWeight p < 1) :
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) (pseudoEq p) :=
  ⟨⟨pseudoEq_mem_sigmaBoundary_of_nonneg hw0.le,
    (isFilippovEscaping_pseudoEq_of_mem_Ioo h hw0 hw1).isFilippovSliding⟩,
   filippovSlidingVec_pseudoEq_eq_zero h⟩

private theorem isFilippovPseudoEquilibrium_swap_of_mem_Ioo {p : BiochemicalParams}
    (h : p.γ ≠ p.α * p.ζ) (hw0 : 0 < pseudoEqWeight p) (hw1 : pseudoEqWeight p < 1) :
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldMinus p) (fieldPlus p) (pseudoEq p) := by
  have hesc := isFilippovEscaping_pseudoEq_of_mem_Ioo h hw0 hw1
  refine ⟨⟨pseudoEq_mem_sigmaBoundary_of_nonneg hw0.le,
    ODE.isFilippovSliding_swap.mpr hesc.isFilippovSliding⟩, ?_⟩
  dsimp only
  rw [ODE.filippovSlidingVec_swap hesc.isFilippovSliding.map_ne]
  exact filippovSlidingVec_pseudoEq_eq_zero h

/-- Admissibility `0 < pseudoEqWeight p < 1` in the oscillatory parameter regime
`p.α < p.β ∧ p.β < p.α * (p.ζ + 1) - p.γ`. -/
theorem pseudoEqWeight_mem_Ioo_of_oscillatory {p : BiochemicalParams}
    (h₁ : p.α < p.β) (h₂ : p.β < p.α * (p.ζ + 1) - p.γ) :
    0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 := by
  have hden : p.γ - p.α * p.ζ < 0 := by linarith
  have hnum : p.α - p.β < 0 := by linarith
  rw [pseudoEqWeight_apply]
  refine ⟨div_pos_of_neg_of_neg hnum hden, ?_⟩
  rw [div_lt_iff_of_neg hden]; linarith

/-- `pseudoEq p` is an admissible Filippov pseudo-equilibrium in the oscillatory regime. -/
theorem isFilippovPseudoEquilibrium_pseudoEq_of_oscillatory {p : BiochemicalParams}
    (h₁ : p.α < p.β) (h₂ : p.β < p.α * (p.ζ + 1) - p.γ) :
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) (pseudoEq p) := by
  obtain ⟨hw0, hw1⟩ := pseudoEqWeight_mem_Ioo_of_oscillatory h₁ h₂
  exact isFilippovPseudoEquilibrium_of_mem_Ioo (by linarith) hw0 hw1

/-- Swapped-order `ODE.IsFilippovPseudoEquilibrium` in the oscillatory regime. -/
theorem isFilippovPseudoEquilibrium_pseudoEq_swap_of_oscillatory {p : BiochemicalParams}
    (h₁ : p.α < p.β) (h₂ : p.β < p.α * (p.ζ + 1) - p.γ) :
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldMinus p) (fieldPlus p) (pseudoEq p) := by
  obtain ⟨hw0, hw1⟩ := pseudoEqWeight_mem_Ioo_of_oscillatory h₁ h₂
  exact isFilippovPseudoEquilibrium_swap_of_mem_Ioo (by linarith) hw0 hw1

/-- Admissibility `0 < pseudoEqWeight p < 1` in the bistable parameter regime
`p.α * (p.ζ + 1) - p.γ < p.β ∧ p.β < p.α`. -/
theorem pseudoEqWeight_mem_Ioo_of_bistable {p : BiochemicalParams}
    (h₁ : p.α * (p.ζ + 1) - p.γ < p.β) (h₂ : p.β < p.α) :
    0 < pseudoEqWeight p ∧ pseudoEqWeight p < 1 := by
  have hden : 0 < p.γ - p.α * p.ζ := by linarith
  have hnum : 0 < p.α - p.β := by linarith
  rw [pseudoEqWeight_apply]
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

/-- `pseudoEq p` is an admissible Filippov pseudo-equilibrium in the bistable regime. -/
theorem isFilippovPseudoEquilibrium_pseudoEq_of_bistable {p : BiochemicalParams}
    (h₁ : p.α * (p.ζ + 1) - p.γ < p.β) (h₂ : p.β < p.α) :
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) (pseudoEq p) := by
  obtain ⟨hw0, hw1⟩ := pseudoEqWeight_mem_Ioo_of_bistable h₁ h₂
  exact isFilippovPseudoEquilibrium_of_mem_Ioo (by linarith) hw0 hw1

/-- Swapped-order `ODE.IsFilippovPseudoEquilibrium` in the bistable regime. -/
theorem isFilippovPseudoEquilibrium_pseudoEq_swap_of_bistable {p : BiochemicalParams}
    (h₁ : p.α * (p.ζ + 1) - p.γ < p.β) (h₂ : p.β < p.α) :
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldMinus p) (fieldPlus p) (pseudoEq p) := by
  obtain ⟨hw0, hw1⟩ := pseudoEqWeight_mem_Ioo_of_bistable h₁ h₂
  exact isFilippovPseudoEquilibrium_swap_of_mem_Ioo (by linarith) hw0 hw1

end EquilibriaAndStability

/-! ### 3. Oscillatory Parameter Regime and Physiological Verification -/

section OscillationRegimeSection

/-- Oscillatory parameter regime `1 < β / α ∧ (β + γ) / (α * (ζ + 1)) < 1`, ensuring both
`eqMinus p` and `eqPlus p` are virtual equilibria and a stable relaxation-oscillation cycle
exists. -/
def OscillationRegime (p : BiochemicalParams) : Prop :=
  1 < p.β / p.α ∧ (p.β + p.γ) / (p.α * (p.ζ + 1)) < 1

theorem oscillationRegime_def (p : BiochemicalParams) :
    OscillationRegime p = (1 < p.β / p.α ∧ (p.β + p.γ) / (p.α * (p.ζ + 1)) < 1) := rfl

@[simp, grind =] theorem oscillationRegime_iff {p : BiochemicalParams} :
    OscillationRegime p ↔ 1 < p.β / p.α ∧ (p.β + p.γ) / (p.α * (p.ζ + 1)) < 1 := Iff.rfl

theorem oscillationRegime_iff_algebraic {p : BiochemicalParams} :
    OscillationRegime p ↔ p.α < p.β ∧ p.β < p.α * (p.ζ + 1) - p.γ := by
  rw [oscillationRegime_iff, one_lt_div p.α_pos, div_lt_one p.α_mul_ζ_add_one_pos]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem OscillationRegime.zero_lt_beta_div_alpha_sub_one {p : BiochemicalParams}
    (hp : OscillationRegime p) : 0 < p.β / p.α - 1 := sub_pos.mpr hp.1

theorem beta_div_alpha_sub_one_lt_add_gamma (p : BiochemicalParams) :
    p.β / p.α - 1 < (p.β + p.γ) / p.α - 1 := by
  have hlt : p.β / p.α < (p.β + p.γ) / p.α :=
    div_lt_div_of_pos_right (lt_add_of_pos_right p.β p.γ_pos) p.α_pos
  linarith

theorem OscillationRegime.beta_add_gamma_div_alpha_sub_one_lt_zeta {p : BiochemicalParams}
    (hp : OscillationRegime p) : (p.β + p.γ) / p.α - 1 < p.ζ := by
  have hmul : p.β + p.γ < p.α * (p.ζ + 1) := (div_lt_one p.α_mul_ζ_add_one_pos).mp hp.2
  have hdiv : (p.β + p.γ) / p.α < p.ζ + 1 := (div_lt_iff₀ p.α_pos).mpr (by linarith)
  linarith

/-- Full threshold chain `0 < β / α - 1 < (β + γ) / α - 1 < ζ` on the switching boundary
`C = 1` in the oscillatory regime. -/
theorem OscillationRegime.threshold_chain {p : BiochemicalParams} (hp : OscillationRegime p) :
    0 < p.β / p.α - 1 ∧
      p.β / p.α - 1 < (p.β + p.γ) / p.α - 1 ∧
      (p.β + p.γ) / p.α - 1 < p.ζ :=
  ⟨hp.zero_lt_beta_div_alpha_sub_one, beta_div_alpha_sub_one_lt_add_gamma p,
   hp.beta_add_gamma_div_alpha_sub_one_lt_zeta⟩

theorem OscillationRegime.isVirtualEquilibrium_eqMinus {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqMinus p) :=
  (isVirtualEquilibrium_eqMinus_iff p).mpr (oscillationRegime_iff_algebraic.mp hp).1

theorem OscillationRegime.isVirtualEquilibrium_eqPlus {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    ODE.IsVirtualEquilibrium regionPartition (fieldPair p) (eqPlus p) :=
  (isVirtualEquilibrium_eqPlus_iff p).mpr (oscillationRegime_iff_algebraic.mp hp).2

theorem OscillationRegime.isFilippovPseudoEquilibrium_pseudoEq {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus p) (fieldMinus p) (pseudoEq p) := by
  obtain ⟨h1, h2⟩ := oscillationRegime_iff_algebraic.mp hp
  exact isFilippovPseudoEquilibrium_pseudoEq_of_oscillatory h1 h2

/-- The physiological parameters `physiologicalParams` from Table 2 lie strictly in
`OscillationRegime`. -/
theorem physiologicalParams_oscillationRegime : OscillationRegime physiologicalParams := by
  rw [oscillationRegime_iff]
  simp only [physiologicalParams_α, physiologicalParams_β, physiologicalParams_γ,
    physiologicalParams_ζ]
  norm_num

/-- Exact bounds and `OscillationRegime` membership for the nondimensionalization of the Table 1
dimensional parameter set `physiologicalDimensionalParams`:
`(1 / 0.77)^11 ∈ (17, 18)`, placing `nondimensionalize physiologicalDimensionalParams` strictly
inside `OscillationRegime` (`α < β` and `β + γ < α * (ζ + 1)`). -/
theorem physiologicalDimensionalParams_oscillationRegime :
    OscillationRegime (nondimensionalize physiologicalDimensionalParams) := by
  have hpow_lo : (17 : ℝ) < (1 / 0.77 : ℝ) ^ 11 := by norm_num
  have hpow_hi : (1 / 0.77 : ℝ) ^ 11 < 18 := by norm_num
  have hα : (nondimensionalize physiologicalDimensionalParams).α = 375.9 / 75.1 := by
    simp only [nondimensionalize_α, physiologicalDimensionalParams_kCaMinus,
      physiologicalDimensionalParams_kNOMinus]
  have hβ : (nondimensionalize physiologicalDimensionalParams).β =
      2.5 * (1 + (1 / 0.77 : ℝ) ^ 11) / (75.1 * 0.1) := by
    simp only [nondimensionalize_β, physiologicalDimensionalParams_kCaPlus,
      physiologicalDimensionalParams_S, physiologicalDimensionalParams_R,
      physiologicalDimensionalParams_Rcrit, physiologicalDimensionalParams_kNOMinus,
      physiologicalDimensionalParams_Cshear]
  have hγ : (nondimensionalize physiologicalDimensionalParams).γ = 10 * 2.5 / (75.1 * 0.1) := by
    simp only [nondimensionalize_γ, physiologicalDimensionalParams_kCaPlus,
      physiologicalDimensionalParams_kNOMinus, physiologicalDimensionalParams_Cshear]
  have hζ : (nondimensionalize physiologicalDimensionalParams).ζ =
      20 * 0.5 * (1 / 0.1) / 75.1 := by
    simp only [nondimensionalize_ζ, physiologicalDimensionalParams_kNOPlus,
      physiologicalDimensionalParams_m, physiologicalDimensionalParams_τxx,
      physiologicalDimensionalParams_τref, physiologicalDimensionalParams_kNOMinus]
  rw [oscillationRegime_iff_algebraic, hα, hβ, hγ, hζ]
  constructor
  · linarith
  · linarith

/-- At `physiologicalParams`, both `eqMinus` and `eqPlus` are virtual equilibria, `pseudoEq` is an
admissible Filippov pseudo-equilibrium, and `eqMinus` and `eqPlus` are locally asymptotically
stable for their respective smooth subsystems. -/
theorem physiologicalParams_dynamics_summary :
    ODE.IsVirtualEquilibrium regionPartition (fieldPair physiologicalParams)
      (eqMinus physiologicalParams) ∧
    ODE.IsVirtualEquilibrium regionPartition (fieldPair physiologicalParams)
      (eqPlus physiologicalParams) ∧
    ODE.IsFilippovPseudoEquilibrium sigmaBoundary (fun _ ↦ switchingNormal)
      (fieldPlus physiologicalParams) (fieldMinus physiologicalParams)
      (pseudoEq physiologicalParams) ∧
    ODE.IsLocallyAsymptoticallyStable (fieldMinus physiologicalParams)
      (eqMinus physiologicalParams) ∧
    ODE.IsLocallyAsymptoticallyStable (fieldPlus physiologicalParams)
      (eqPlus physiologicalParams) :=
  ⟨physiologicalParams_oscillationRegime.isVirtualEquilibrium_eqMinus,
   physiologicalParams_oscillationRegime.isVirtualEquilibrium_eqPlus,
   physiologicalParams_oscillationRegime.isFilippovPseudoEquilibrium_pseudoEq,
   isLocallyAsymptoticallyStable_fieldMinus_eqMinus physiologicalParams,
   isLocallyAsymptoticallyStable_fieldPlus_eqPlus physiologicalParams⟩

end OscillationRegimeSection

end Papers.arxiv_2603_00779

end
