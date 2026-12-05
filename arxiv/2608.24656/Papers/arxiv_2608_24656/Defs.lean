module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lenchner, Rik Sengupta, "In Search
   of Melchior's Ordinary Points", arXiv:2608.24656v1, https://arxiv.org/abs/2608.24656v1, DOI:
   https://doi.org/10.1080/00029890.2026.2686073. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Projective Line Arrangements, Ordinary Points, and Triangular Regions in `ℝℙ²`

Formalizes the foundational definitions and Section 3 preliminaries of *In Search of Melchior's
Ordinary Points* by Jonathan Lenchner and Rik Sengupta (`arXiv:2608.24656v1`):

* Finite line arrangements in the real projective plane `ℙ ℝ (Fin 3 → ℝ)` on the canonical carrier
  `Projectivization.IsProjectiveLineArrangement`, non-pencil (non-concurrent) arrangements
  `IsNonPencil`, and ordinary points `IsOrdinaryPoint` / `ordinaryPoints` (points where exactly two
  lines of the arrangement intersect).
* Linear-functional representation `projLineOfDual` of projective lines in `ℙ ℝ (Fin 3 → ℝ)`,
  unique pairwise line intersection, and existence of three non-concurrent lines in any non-pencil
  arrangement.
* Triangular regions `TriangularRegion` in `ℙ ℝ (Fin 3 → ℝ)` bounded by three non-concurrent lines
  `line₁, line₂, line₃`, their closed region `region`, open interior `interior`, three defining
  vertices `vertex₁, vertex₂, vertex₃` (`definingVertices`), opposite edges, the four-region
  partition of `ℙ ℝ (Fin 3 → ℝ)` determined by three non-concurrent lines (Figure 1), and the
  bisection predicate `BisectsFromApex` / `Bisects` for a fourth line passing through a defining
  vertex into the interior of a triangular region and meeting the opposite edge.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_24656

open Projectivization
open scoped LinearAlgebra.Projectivization Finset

/-! ### Part 1: Projective line arrangements, non-pencil arrangements, and ordinary points -/

/-- A projective line arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)` is *non-pencil* (not all lines passing
through a common point) if no point `p : ℙ ℝ (Fin 3 → ℝ)` belongs to every line of `𝒜`. -/
def IsNonPencil (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) : Prop :=
  ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L

theorem isNonPencil_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    IsNonPencil 𝒜 ↔ ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L := Iff.rfl

@[simp] theorem isNonPencil_iff (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    IsNonPencil 𝒜 ↔ ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), ∀ L ∈ 𝒜, p ∈ L := Iff.rfl

/-- A point `p : ℙ ℝ (Fin 3 → ℝ)` is an *ordinary point* of a line arrangement `𝒜` if exactly two
lines of `𝒜` pass through `p` (`pointMultiplicity 𝒜 p = 2`). -/
def IsOrdinaryPoint (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (p : ℙ ℝ (Fin 3 → ℝ)) : Prop :=
  pointMultiplicity 𝒜 p = 2

theorem isOrdinaryPoint_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (p : ℙ ℝ (Fin 3 → ℝ)) :
    IsOrdinaryPoint 𝒜 p ↔ pointMultiplicity 𝒜 p = 2 := Iff.rfl

@[simp] theorem isOrdinaryPoint_iff (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)))
    (p : ℙ ℝ (Fin 3 → ℝ)) :
    IsOrdinaryPoint 𝒜 p ↔ pointMultiplicity 𝒜 p = 2 := Iff.rfl

/-- The finite set of ordinary points of a projective line arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)`. -/
def ordinaryPoints (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    Finset (ℙ ℝ (Fin 3 → ℝ)) :=
  (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = 2

theorem ordinaryPoints_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    ordinaryPoints 𝒜 = (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = 2 := by rfl

@[simp] theorem card_ordinaryPoints (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    (ordinaryPoints 𝒜).card = concurrencyCount 𝒜 2 := by
  rw [ordinaryPoints_def, concurrencyCount_def]

theorem mem_ordinaryPoints_iff {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ ordinaryPoints 𝒜 ↔ IsOrdinaryPoint 𝒜 p := by
  rw [ordinaryPoints_def, Finset.mem_filter, mem_singularPoints_iff h𝒜, isOrdinaryPoint_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- If `p` lies on two distinct lines `L₁, L₂ ∈ 𝒜`, then `2 ≤ pointMultiplicity 𝒜 p`. -/
theorem two_le_pointMultiplicity_of_mem_pair
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {L₁ L₂ : Projectivization.Subspace ℝ (Fin 3 → ℝ)} {p : ℙ ℝ (Fin 3 → ℝ)}
    (h₁ : L₁ ∈ 𝒜) (h₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) (hp₁ : p ∈ L₁) (hp₂ : p ∈ L₂) :
    2 ≤ pointMultiplicity 𝒜 p :=
  (two_le_pointMultiplicity_iff 𝒜 p).mpr ⟨L₁, h₁, L₂, h₂, hne, hp₁, hp₂⟩

/-! ### Part 2: Linear functional representation and pairwise intersection of projective lines -/

/-- The projective subspace `(ker α).projectivization ⊆ ℙ ℝ (Fin 3 → ℝ)` cut out by a linear
functional `α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ`. -/
def projLineOfDual (α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) : Projectivization.Subspace ℝ (Fin 3 → ℝ) :=
  (LinearMap.ker α).projectivization

theorem projLineOfDual_def (α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    projLineOfDual α = (LinearMap.ker α).projectivization := by rfl

@[simp] theorem submodule_projLineOfDual (α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    (projLineOfDual α).submodule = LinearMap.ker α :=
  Projectivization.Subspace.submodule.apply_symm_apply (LinearMap.ker α)

@[simp] theorem mem_projLineOfDual_iff {α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ projLineOfDual α ↔ α p.rep = 0 := by
  conv_lhs => rw [← p.mk_rep]
  rw [← Projectivization.Subspace.mem_submodule_iff _ p.rep_ne_zero, submodule_projLineOfDual,
    LinearMap.mem_ker]

theorem mk_mem_projLineOfDual_iff {α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ projLineOfDual α ↔ α v = 0 := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hv, submodule_projLineOfDual,
    LinearMap.mem_ker]

/-- For any nonzero linear functional `α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ`, `projLineOfDual α` is a projective
line (`finrank = 2`). -/
theorem finrank_projLineOfDual {α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} (hα : α ≠ 0) :
    Module.finrank ℝ (projLineOfDual α).submodule = 2 := by
  rw [submodule_projLineOfDual]
  obtain ⟨v, hv⟩ : ∃ v, α v ≠ 0 := by
    by_contra h; push Not at h; exact hα (LinearMap.ext fun x ↦ by simpa using h x)
  have hsurj : LinearMap.range α = ⊤ := by
    rw [Submodule.eq_top_iff']; intro c
    refine ⟨(c / α v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have hrn := LinearMap.finrank_range_add_finrank_ker α
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn; omega

/-- Every projective line `L` in `ℙ ℝ (Fin 3 → ℝ)` (`finrank = 2`) is cut out by a nonzero linear
functional `α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ`. -/
theorem exists_dual_of_finrank_two {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hL : Module.finrank ℝ L.submodule = 2) :
    ∃ α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, α ≠ 0 ∧ L = projLineOfDual α := by
  obtain ⟨a, ha⟩ := exists_dualLine_eq_of_finrank_two hL
  let α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v ⬝ᵥ a.rep
      map_add' := fun u v ↦ add_dotProduct u v a.rep
      map_smul' := fun c u ↦ by simp [smul_dotProduct] }
  have hker : (dualLine a).submodule = LinearMap.ker α := by
    ext v; by_cases hv : v = 0
    · subst hv; simp
    · rw [Projectivization.Subspace.mem_submodule_iff _ hv, mem_dualLine_iff, LinearMap.mem_ker]
      conv_lhs => rw [← a.mk_rep]
      exact orthogonal_mk hv a.rep_ne_zero
  have hα : α ≠ 0 := by
    intro h0
    have h2 := finrank_submodule_dualLine a
    rw [hker, h0, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun] at h2; omega
  exact ⟨α, hα, ha.trans (Projectivization.Subspace.submodule.injective
    (hker.trans (submodule_projLineOfDual α).symm))⟩

/-- Two nonzero linear functionals `α, β` define the same projective line iff one is a nonzero
scalar multiple of the other. -/
theorem projLineOfDual_eq_iff {α β : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    projLineOfDual α = projLineOfDual β ↔ ∃ c : ℝ, c ≠ 0 ∧ α = c • β := by
  constructor
  · intro h
    have hker : LinearMap.ker α = LinearMap.ker β := by
      simpa using congrArg Projectivization.Subspace.submodule h
    obtain ⟨v, hv⟩ : ∃ v, β v ≠ 0 := by
      by_contra hall; push Not at hall; exact hβ (LinearMap.ext hall)
    have hαv : α v ≠ 0 := fun h0 ↦ hv (LinearMap.mem_ker.mp (hker ▸ LinearMap.mem_ker.mpr h0))
    refine ⟨α v / β v, div_ne_zero hαv hv, LinearMap.ext fun x ↦ ?_⟩
    have hx : x - (β x / β v) • v ∈ LinearMap.ker β := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
    have hxα : α (x - (β x / β v) • v) = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hx)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hxα
    rw [LinearMap.smul_apply, smul_eq_mul, hxα]; ring
  · rintro ⟨c, hc, rfl⟩
    apply Projectivization.Subspace.submodule.injective
    rw [submodule_projLineOfDual, submodule_projLineOfDual]
    ext v; simp [LinearMap.mem_ker, smul_eq_mul, hc]

/-- Every two distinct projective lines `L₁, L₂` in `ℙ ℝ (Fin 3 → ℝ)` meet in a unique point. -/
theorem existsUnique_inter_of_ne {L₁ L₂ : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (h₁ : Module.finrank ℝ L₁.submodule = 2) (h₂ : Module.finrank ℝ L₂.submodule = 2)
    (hne : L₁ ≠ L₂) : ∃! p : ℙ ℝ (Fin 3 → ℝ), p ∈ L₁ ∧ p ∈ L₂ := by
  have hlt : L₁.submodule < (L₁ ⊔ L₂).submodule :=
    lt_of_le_of_ne (Projectivization.Subspace.submodule.monotone le_sup_left) fun heq ↦ hne <|
      Projectivization.Subspace.submodule.injective <| (Submodule.eq_of_le_of_finrank_eq
        (heq ▸ Projectivization.Subspace.submodule.monotone le_sup_right)
        (h₂.trans h₁.symm)).symm
  have hgt : 2 < Module.finrank ℝ (L₁ ⊔ L₂).submodule :=
    h₁ ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank ℝ (L₁ ⊔ L₂).submodule ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (L₁ ⊔ L₂).submodule
  have hinf : Module.finrank ℝ (L₁ ⊓ L₂).submodule = 1 := by
    have := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq L₁ L₂; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (L₁ ⊓ L₂).submodule)
    (fun hb ↦ by rw [hb, finrank_bot] at hinf; omega)
  refine ⟨Projectivization.mk ℝ v hv0,
    (Projectivization.Subspace.mem_submodule_iff (L₁ ⊓ L₂) hv0).mp hv, fun q hq ↦ ?_⟩
  induction q using Projectivization.ind with | h w hw =>
  have hspan : ℝ ∙ v = (L₁ ⊓ L₂).submodule := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) (by rw [finrank_span_singleton hv0, hinf])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ (Projectivization.Subspace.mem_submodule_iff (L₁ ⊓ L₂) hw).mpr hq)
  exact (Projectivization.mk_eq_mk_iff' ℝ w v hw hv0).mpr ⟨c, hc⟩

/-- Every projective line `L` (`finrank = 2`) in `ℙ ℝ (Fin 3 → ℝ)` contains at least one point. -/
theorem exists_mem_of_finrank_two {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hL : Module.finrank ℝ L.submodule = 2) : ∃ p : ℙ ℝ (Fin 3 → ℝ), p ∈ L := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L.submodule)
    (fun hb ↦ by rw [hb, finrank_bot] at hL; omega)
  exact ⟨Projectivization.mk ℝ v hv0, (Projectivization.Subspace.mem_submodule_iff L hv0).mp hv⟩

/-- In any non-pencil projective line arrangement `𝒜`, there exist three pairwise distinct lines
`L₁, L₂, L₃ ∈ 𝒜` that do not pass through a common point. -/
theorem exists_three_nonconcurrent_lines
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜) :
    ∃ L₁ ∈ 𝒜, ∃ L₂ ∈ 𝒜, ∃ L₃ ∈ 𝒜,
      L₁ ≠ L₂ ∧ L₁ ≠ L₃ ∧ L₂ ≠ L₃ ∧ ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), p ∈ L₁ ∧ p ∈ L₂ ∧ p ∈ L₃ := by
  classical
  have h𝒜' := (isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  rw [isNonPencil_iff] at hnp
  obtain ⟨L₁, hL₁⟩ : 𝒜.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    exact hnp ⟨Projectivization.mk ℝ ![1, 0, 0] (by intro h; simpa using congrFun h 0), by simp⟩
  obtain ⟨p₁, hp₁⟩ := exists_mem_of_finrank_two (h𝒜' L₁ hL₁)
  obtain ⟨L₂, hL₂, hp₁_not_L₂⟩ : ∃ L₂ ∈ 𝒜, p₁ ∉ L₂ := by
    by_contra hall; push Not at hall; exact hnp ⟨p₁, hall⟩
  have hne12 : L₁ ≠ L₂ := fun h ↦ hp₁_not_L₂ (h ▸ hp₁)
  obtain ⟨p₁₂, ⟨hp₁₂_1, hp₁₂_2⟩, hu⟩ :=
    existsUnique_inter_of_ne (h𝒜' L₁ hL₁) (h𝒜' L₂ hL₂) hne12
  obtain ⟨L₃, hL₃, hp₁₂_not_L₃⟩ : ∃ L₃ ∈ 𝒜, p₁₂ ∉ L₃ := by
    by_contra hall; push Not at hall; exact hnp ⟨p₁₂, hall⟩
  have hne13 : L₁ ≠ L₃ := fun h ↦ hp₁₂_not_L₃ (h ▸ hp₁₂_1)
  have hne23 : L₂ ≠ L₃ := fun h ↦ hp₁₂_not_L₃ (h ▸ hp₁₂_2)
  refine ⟨L₁, hL₁, L₂, hL₂, L₃, hL₃, hne12, hne13, hne23, ?_⟩
  rintro ⟨q, hq₁, hq₂, hq₃⟩
  have hq : q = p₁₂ := hu q ⟨hq₁, hq₂⟩
  exact hp₁₂_not_L₃ (hq ▸ hq₃)

/-- Every non-pencil projective line arrangement `𝒜` has at least `3` lines. -/
theorem three_le_card_of_isNonPencil {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜) : 3 ≤ 𝒜.card := by
  classical
  obtain ⟨L₁, hL₁, L₂, hL₂, L₃, hL₃, h12, h13, h23, -⟩ := exists_three_nonconcurrent_lines h𝒜 hnp
  have hsub : ({L₁, L₂, L₃} : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) ⊆ 𝒜 := by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl <;> assumption
  have hcard : ({L₁, L₂, L₃} : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hle := Finset.card_le_card hsub
  omega

/-- If `p` lies on two distinct lines `L₁, L₂ ∈ 𝒜` and is not an ordinary point of `𝒜`, then there
exists a third line `M ∈ 𝒜` through `p` distinct from `L₁` and `L₂`. -/
theorem exists_third_line_of_not_isOrdinaryPoint
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    {L₁ L₂ : Projectivization.Subspace ℝ (Fin 3 → ℝ)} {p : ℙ ℝ (Fin 3 → ℝ)}
    (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂)
    (hp₁ : p ∈ L₁) (hp₂ : p ∈ L₂) (hnot : ¬ IsOrdinaryPoint 𝒜 p) :
    ∃ M ∈ 𝒜, p ∈ M ∧ M ≠ L₁ ∧ M ≠ L₂ := by
  classical
  by_contra! hall
  apply hnot
  rw [isOrdinaryPoint_iff, pointMultiplicity_def]
  have heq : 𝒜.filter (fun L ↦ p ∈ L) = {L₁, L₂} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hM, hpM⟩
      by_contra! hneM
      exact hneM.2 (hall M hM hpM hneM.1)
    · rintro (rfl | rfl)
      · exact ⟨hL₁, hp₁⟩
      · exact ⟨hL₂, hp₂⟩
  rw [heq, Finset.card_pair hne]

/-! ### Part 3: Triangular regions in `ℝℙ²` and coordinate equivalence -/

/-- A *triangular region* `T` in the real projective plane `ℙ ℝ (Fin 3 → ℝ)` is determined by three
linear functionals `α₁, α₂, α₃ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ` whose kernels have trivial common
intersection (`ker α₁ ⊓ ker α₂ ⊓ ker α₃ = ⊥`, so their projective lines `line₁, line₂, line₃` do
not pass through a common point). The closed triangular region consists of all points
`[v] ∈ ℙ ℝ (Fin 3 → ℝ)` where `α₁ v, α₂ v, α₃ v` all have the same weak sign (`≥ 0` or `≤ 0`), and
its open interior consists of all points `[v]` where `α₁ v, α₂ v, α₃ v` all have the same strict
sign (`> 0` or `< 0`). -/
structure TriangularRegion where
  /-- First bounding linear functional (defining `line₁`, opposite `vertex₁`). -/
  α₁ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ
  /-- Second bounding linear functional (defining `line₂`, opposite `vertex₂`). -/
  α₂ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ
  /-- Third bounding linear functional (defining `line₃`, opposite `vertex₃`). -/
  α₃ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ
  /-- The three bounding lines have no common intersection point in `ℙ ℝ (Fin 3 → ℝ)`. -/
  ker_inf_eq_bot : LinearMap.ker α₁ ⊓ LinearMap.ker α₂ ⊓ LinearMap.ker α₃ = ⊥

/-- Any three non-concurrent projective lines `L₁, L₂, L₃` determine a `TriangularRegion` `T` with
`T.line₁ = L₁`, `T.line₂ = L₂`, and `T.line₃ = L₃`. -/
theorem exists_triangularRegion_of_three_nonconcurrent
    {L₁ L₂ L₃ : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (h₁ : Module.finrank ℝ L₁.submodule = 2)
    (h₂ : Module.finrank ℝ L₂.submodule = 2)
    (h₃ : Module.finrank ℝ L₃.submodule = 2)
    (hnc : ¬ ∃ p : ℙ ℝ (Fin 3 → ℝ), p ∈ L₁ ∧ p ∈ L₂ ∧ p ∈ L₃) :
    ∃ T : TriangularRegion,
      projLineOfDual T.α₁ = L₁ ∧ projLineOfDual T.α₂ = L₂ ∧ projLineOfDual T.α₃ = L₃ := by
  obtain ⟨α₁, -, rfl⟩ := exists_dual_of_finrank_two h₁
  obtain ⟨α₂, -, rfl⟩ := exists_dual_of_finrank_two h₂
  obtain ⟨α₃, -, rfl⟩ := exists_dual_of_finrank_two h₃
  have hbot : LinearMap.ker α₁ ⊓ LinearMap.ker α₂ ⊓ LinearMap.ker α₃ = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    rw [Submodule.mem_bot]; by_contra hv0
    exact hnc ⟨Projectivization.mk ℝ v hv0,
      (mk_mem_projLineOfDual_iff hv0).mpr hv.1.1,
      (mk_mem_projLineOfDual_iff hv0).mpr hv.1.2,
      (mk_mem_projLineOfDual_iff hv0).mpr hv.2⟩
  exact ⟨⟨α₁, α₂, α₃, hbot⟩, rfl, rfl, rfl⟩

namespace TriangularRegion

variable (T : TriangularRegion)

/-- The coordinate linear map `v ↦ ![T.α₁ v, T.α₂ v, T.α₃ v]` of a triangular region `T`. -/
def toCoords : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![T.α₁ v, T.α₂ v, T.α₃ v]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

@[simp] theorem toCoords_apply_zero (v : Fin 3 → ℝ) : T.toCoords v 0 = T.α₁ v := by rfl
@[simp] theorem toCoords_apply_one (v : Fin 3 → ℝ) : T.toCoords v 1 = T.α₂ v := by rfl
@[simp] theorem toCoords_apply_two (v : Fin 3 → ℝ) : T.toCoords v 2 = T.α₃ v := by rfl

theorem toCoords_injective : Function.Injective T.toCoords := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have h1 : T.α₁ v = 0 := by simpa using congrFun hv 0
  have h2 : T.α₂ v = 0 := by simpa using congrFun hv 1
  have h3 : T.α₃ v = 0 := by simpa using congrFun hv 2
  rw [← T.ker_inf_eq_bot]
  exact ⟨⟨LinearMap.mem_ker.mpr h1, LinearMap.mem_ker.mpr h2⟩, LinearMap.mem_ker.mpr h3⟩

/-- For a triangular region `T`, `T.toCoords` is a linear equivalence
`(Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def coordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.ofBijective T.toCoords
    ⟨T.toCoords_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp T.toCoords_injective⟩

/-- Inverse coordinate map constructing the unique vector `v : Fin 3 → ℝ` with
`T.α₁ v = y₁`, `T.α₂ v = y₂`, `T.α₃ v = y₃`. -/
def fromCoords (y₁ y₂ y₃ : ℝ) : Fin 3 → ℝ :=
  T.coordEquiv.symm ![y₁, y₂, y₃]

@[simp] theorem toCoords_fromCoords (y₁ y₂ y₃ : ℝ) :
    T.toCoords (T.fromCoords y₁ y₂ y₃) = ![y₁, y₂, y₃] :=
  T.coordEquiv.apply_symm_apply ![y₁, y₂, y₃]

@[simp] theorem α₁_fromCoords (y₁ y₂ y₃ : ℝ) : T.α₁ (T.fromCoords y₁ y₂ y₃) = y₁ := by
  simpa using congrFun (T.toCoords_fromCoords y₁ y₂ y₃) 0

@[simp] theorem α₂_fromCoords (y₁ y₂ y₃ : ℝ) : T.α₂ (T.fromCoords y₁ y₂ y₃) = y₂ := by
  simpa using congrFun (T.toCoords_fromCoords y₁ y₂ y₃) 1

@[simp] theorem α₃_fromCoords (y₁ y₂ y₃ : ℝ) : T.α₃ (T.fromCoords y₁ y₂ y₃) = y₃ := by
  simpa using congrFun (T.toCoords_fromCoords y₁ y₂ y₃) 2

@[simp] theorem fromCoords_coords (v : Fin 3 → ℝ) :
    T.fromCoords (T.α₁ v) (T.α₂ v) (T.α₃ v) = v := by
  apply T.coordEquiv.injective
  change T.toCoords (T.fromCoords (T.α₁ v) (T.α₂ v) (T.α₃ v)) = T.toCoords v
  rw [T.toCoords_fromCoords]
  ext i; fin_cases i <;> simp

@[simp] theorem fromCoords_eq_zero_iff (y₁ y₂ y₃ : ℝ) :
    T.fromCoords y₁ y₂ y₃ = 0 ↔ y₁ = 0 ∧ y₂ = 0 ∧ y₃ = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg T.α₁ h
    · simpa using congrArg T.α₂ h
    · simpa using congrArg T.α₃ h
  · rintro ⟨rfl, rfl, rfl⟩
    have : (![ (0 : ℝ), 0, 0 ] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    simp [fromCoords, this]

theorem fromCoords_add (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    T.fromCoords (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) =
      T.fromCoords a₁ a₂ a₃ + T.fromCoords b₁ b₂ b₃ := by
  apply T.coordEquiv.injective
  change T.toCoords _ = T.toCoords _
  rw [map_add, T.toCoords_fromCoords, T.toCoords_fromCoords, T.toCoords_fromCoords]
  ext i; fin_cases i <;> simp

theorem fromCoords_smul (c y₁ y₂ y₃ : ℝ) :
    T.fromCoords (c * y₁) (c * y₂) (c * y₃) = c • T.fromCoords y₁ y₂ y₃ := by
  apply T.coordEquiv.injective
  change T.toCoords _ = T.toCoords _
  rw [map_smul, T.toCoords_fromCoords, T.toCoords_fromCoords]
  ext i; fin_cases i <;> simp

/-- Every vector `v : Fin 3 → ℝ` decomposes in the coordinate basis of `T` as
`T.α₁ v • T.fromCoords 1 0 0 + T.α₂ v • T.fromCoords 0 1 0 + T.α₃ v • T.fromCoords 0 0 1`. -/
theorem eq_sum_fromCoords (v : Fin 3 → ℝ) :
    v = T.α₁ v • T.fromCoords 1 0 0 + T.α₂ v • T.fromCoords 0 1 0 +
      T.α₃ v • T.fromCoords 0 0 1 := by
  conv_lhs => rw [← T.fromCoords_coords v]
  rw [← T.fromCoords_smul (T.α₁ v) 1 0 0, ← T.fromCoords_smul (T.α₂ v) 0 1 0,
    ← T.fromCoords_smul (T.α₃ v) 0 0 1, ← T.fromCoords_add, ← T.fromCoords_add]
  simp

/-- Every linear functional `β : (Fin 3 → ℝ) →ₗ[ℝ] ℝ` expands in the basis `T.α₁, T.α₂, T.α₃` with
coefficients `β (T.fromCoords 1 0 0)`, `β (T.fromCoords 0 1 0)`, and `β (T.fromCoords 0 0 1)`. -/
theorem dual_eq_comb (β : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    β = β (T.fromCoords 1 0 0) • T.α₁ + β (T.fromCoords 0 1 0) • T.α₂ +
      β (T.fromCoords 0 0 1) • T.α₃ := by
  apply LinearMap.ext; intro v
  have hv := congrArg β (T.eq_sum_fromCoords v)
  simpa [mul_comm] using hv

theorem α₁_ne_zero : T.α₁ ≠ 0 := fun h ↦ by
  have := T.α₁_fromCoords 1 0 0; rw [h] at this; norm_num at this

theorem α₂_ne_zero : T.α₂ ≠ 0 := fun h ↦ by
  have := T.α₂_fromCoords 0 1 0; rw [h] at this; norm_num at this

theorem α₃_ne_zero : T.α₃ ≠ 0 := fun h ↦ by
  have := T.α₃_fromCoords 0 0 1; rw [h] at this; norm_num at this

/-! ### Part 4: Closed region, interior, bounding lines, defining vertices, and edges -/

/-- The closed triangular region `T.region ⊆ ℙ ℝ (Fin 3 → ℝ)`. -/
def region : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | (0 ≤ T.α₁ p.rep ∧ 0 ≤ T.α₂ p.rep ∧ 0 ≤ T.α₃ p.rep) ∨
       (T.α₁ p.rep ≤ 0 ∧ T.α₂ p.rep ≤ 0 ∧ T.α₃ p.rep ≤ 0)}

/-- The open interior `T.interior ⊆ ℙ ℝ (Fin 3 → ℝ)` of the triangular region `T`. -/
def interior : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | (0 < T.α₁ p.rep ∧ 0 < T.α₂ p.rep ∧ 0 < T.α₃ p.rep) ∨
       (T.α₁ p.rep < 0 ∧ T.α₂ p.rep < 0 ∧ T.α₃ p.rep < 0)}

theorem mem_region_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ T.region ↔
      (0 ≤ T.α₁ p.rep ∧ 0 ≤ T.α₂ p.rep ∧ 0 ≤ T.α₃ p.rep) ∨
      (T.α₁ p.rep ≤ 0 ∧ T.α₂ p.rep ≤ 0 ∧ T.α₃ p.rep ≤ 0) := Iff.rfl

theorem mem_interior_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ T.interior ↔
      (0 < T.α₁ p.rep ∧ 0 < T.α₂ p.rep ∧ 0 < T.α₃ p.rep) ∨
      (T.α₁ p.rep < 0 ∧ T.α₂ p.rep < 0 ∧ T.α₃ p.rep < 0) := Iff.rfl

theorem mk_mem_region_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ T.region ↔
      (0 ≤ T.α₁ v ∧ 0 ≤ T.α₂ v ∧ 0 ≤ T.α₃ v) ∨
      (T.α₁ v ≤ 0 ∧ T.α₂ v ≤ 0 ∧ T.α₃ v ≤ 0) := by
  rw [mem_region_iff]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ (Projectivization.mk ℝ v hv).rep v
    (Projectivization.mk ℝ v hv).rep_ne_zero hv).mp (Projectivization.mk ℝ v hv).mk_rep
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hc; exact (Projectivization.mk ℝ v hv).rep_ne_zero hc.symm
  rw [← hc, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rcases lt_or_gt_of_ne hc0 with hlt | hgt
  · constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · right; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · right; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · right; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · right; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem mk_mem_interior_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ T.interior ↔
      (0 < T.α₁ v ∧ 0 < T.α₂ v ∧ 0 < T.α₃ v) ∨
      (T.α₁ v < 0 ∧ T.α₂ v < 0 ∧ T.α₃ v < 0) := by
  rw [mem_interior_iff]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ (Projectivization.mk ℝ v hv).rep v
    (Projectivization.mk ℝ v hv).rep_ne_zero hv).mp (Projectivization.mk ℝ v hv).mk_rep
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hc; exact (Projectivization.mk ℝ v hv).rep_ne_zero hc.symm
  rw [← hc, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rcases lt_or_gt_of_ne hc0 with hlt | hgt
  · constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · right; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · right; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · right; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · right; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem interior_subset_region : T.interior ⊆ T.region := by
  intro p hp
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1.le, h2.le, h3.le⟩
  · exact Or.inr ⟨h1.le, h2.le, h3.le⟩

theorem interior_nonempty : T.interior.Nonempty := by
  have hv : T.fromCoords 1 1 1 ≠ 0 := by simp
  refine ⟨Projectivization.mk ℝ (T.fromCoords 1 1 1) hv, ?_⟩
  rw [T.mk_mem_interior_iff]
  left; simp

/-- First bounding projective line `line₁ = ℙ(ker α₁)` of `T` (opposite `vertex₁`). -/
def line₁ : Projectivization.Subspace ℝ (Fin 3 → ℝ) := projLineOfDual T.α₁

/-- Second bounding projective line `line₂ = ℙ(ker α₂)` of `T` (opposite `vertex₂`). -/
def line₂ : Projectivization.Subspace ℝ (Fin 3 → ℝ) := projLineOfDual T.α₂

/-- Third bounding projective line `line₃ = ℙ(ker α₃)` of `T` (opposite `vertex₃`). -/
def line₃ : Projectivization.Subspace ℝ (Fin 3 → ℝ) := projLineOfDual T.α₃

theorem finrank_line₁ : Module.finrank ℝ T.line₁.submodule = 2 :=
  finrank_projLineOfDual T.α₁_ne_zero

theorem finrank_line₂ : Module.finrank ℝ T.line₂.submodule = 2 :=
  finrank_projLineOfDual T.α₂_ne_zero

theorem finrank_line₃ : Module.finrank ℝ T.line₃.submodule = 2 :=
  finrank_projLineOfDual T.α₃_ne_zero

/-- Predicate that all three bounding lines of `T` belong to the arrangement `𝒜`. -/
def InArrangement (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) : Prop :=
  T.line₁ ∈ 𝒜 ∧ T.line₂ ∈ 𝒜 ∧ T.line₃ ∈ 𝒜

@[simp] theorem inArrangement_iff (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    T.InArrangement 𝒜 ↔ T.line₁ ∈ 𝒜 ∧ T.line₂ ∈ 𝒜 ∧ T.line₃ ∈ 𝒜 := Iff.rfl

/-- First defining vertex `vertex₁ = line₂ ∩ line₃` of `T` (with coordinates `(1, 0, 0)`). -/
def vertex₁ : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (T.fromCoords 1 0 0) (by simp)

/-- Second defining vertex `vertex₂ = line₁ ∩ line₃` of `T` (with coordinates `(0, 1, 0)`). -/
def vertex₂ : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (T.fromCoords 0 1 0) (by simp)

/-- Third defining vertex `vertex₃ = line₁ ∩ line₂` of `T` (with coordinates `(0, 0, 1)`). -/
def vertex₃ : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (T.fromCoords 0 0 1) (by simp)

/-- The finite set `{vertex₁, vertex₂, vertex₃}` of the three defining vertices of `T`. -/
def definingVertices : Finset (ℙ ℝ (Fin 3 → ℝ)) := by
  classical exact {T.vertex₁, T.vertex₂, T.vertex₃}

@[simp] theorem mem_definingVertices_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ T.definingVertices ↔ p = T.vertex₁ ∨ p = T.vertex₂ ∨ p = T.vertex₃ := by
  classical simp [definingVertices]

theorem vertex₁_mem_line₂ : T.vertex₁ ∈ T.line₂ := by
  rw [vertex₁, line₂, mk_mem_projLineOfDual_iff]; simp

theorem vertex₁_mem_line₃ : T.vertex₁ ∈ T.line₃ := by
  rw [vertex₁, line₃, mk_mem_projLineOfDual_iff]; simp

theorem vertex₁_notMem_line₁ : T.vertex₁ ∉ T.line₁ := by
  rw [vertex₁, line₁, mk_mem_projLineOfDual_iff]; simp

theorem vertex₂_mem_line₁ : T.vertex₂ ∈ T.line₁ := by
  rw [vertex₂, line₁, mk_mem_projLineOfDual_iff]; simp

theorem vertex₂_mem_line₃ : T.vertex₂ ∈ T.line₃ := by
  rw [vertex₂, line₃, mk_mem_projLineOfDual_iff]; simp

theorem vertex₂_notMem_line₂ : T.vertex₂ ∉ T.line₂ := by
  rw [vertex₂, line₂, mk_mem_projLineOfDual_iff]; simp

theorem vertex₃_mem_line₁ : T.vertex₃ ∈ T.line₁ := by
  rw [vertex₃, line₁, mk_mem_projLineOfDual_iff]; simp

theorem vertex₃_mem_line₂ : T.vertex₃ ∈ T.line₂ := by
  rw [vertex₃, line₂, mk_mem_projLineOfDual_iff]; simp

theorem vertex₃_notMem_line₃ : T.vertex₃ ∉ T.line₃ := by
  rw [vertex₃, line₃, mk_mem_projLineOfDual_iff]; simp

theorem vertex₁_ne_vertex₂ : T.vertex₁ ≠ T.vertex₂ := fun h ↦
  T.vertex₁_notMem_line₁ (h ▸ T.vertex₂_mem_line₁)

theorem vertex₁_ne_vertex₃ : T.vertex₁ ≠ T.vertex₃ := fun h ↦
  T.vertex₁_notMem_line₁ (h ▸ T.vertex₃_mem_line₁)

theorem vertex₂_ne_vertex₃ : T.vertex₂ ≠ T.vertex₃ := fun h ↦
  T.vertex₂_notMem_line₂ (h ▸ T.vertex₃_mem_line₂)

theorem line₁_ne_line₂ : T.line₁ ≠ T.line₂ := fun h ↦
  T.vertex₁_notMem_line₁ (h ▸ T.vertex₁_mem_line₂)

theorem line₁_ne_line₃ : T.line₁ ≠ T.line₃ := fun h ↦
  T.vertex₁_notMem_line₁ (h ▸ T.vertex₁_mem_line₃)

theorem line₂_ne_line₃ : T.line₂ ≠ T.line₃ := fun h ↦
  T.vertex₂_notMem_line₂ (h ▸ T.vertex₂_mem_line₃)

/-- A point `p` lies in `T.line₂ ∩ T.line₃` iff `p = T.vertex₁`. -/
theorem mem_line₂_and_line₃_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    (p ∈ T.line₂ ∧ p ∈ T.line₃) ↔ p = T.vertex₁ := by
  constructor
  · rintro ⟨h2, h3⟩
    rw [line₂, mem_projLineOfDual_iff] at h2
    rw [line₃, mem_projLineOfDual_iff] at h3
    rw [← p.mk_rep, vertex₁, Projectivization.mk_eq_mk_iff' ℝ]
    refine ⟨T.α₁ p.rep, ?_⟩
    conv_rhs => rw [T.eq_sum_fromCoords p.rep]
    simp [h2, h3]
  · rintro rfl; exact ⟨T.vertex₁_mem_line₂, T.vertex₁_mem_line₃⟩

/-- A point `p` lies in `T.line₁ ∩ T.line₃` iff `p = T.vertex₂`. -/
theorem mem_line₁_and_line₃_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    (p ∈ T.line₁ ∧ p ∈ T.line₃) ↔ p = T.vertex₂ := by
  constructor
  · rintro ⟨h1, h3⟩
    rw [line₁, mem_projLineOfDual_iff] at h1
    rw [line₃, mem_projLineOfDual_iff] at h3
    rw [← p.mk_rep, vertex₂, Projectivization.mk_eq_mk_iff' ℝ]
    refine ⟨T.α₂ p.rep, ?_⟩
    conv_rhs => rw [T.eq_sum_fromCoords p.rep]
    simp [h1, h3]
  · rintro rfl; exact ⟨T.vertex₂_mem_line₁, T.vertex₂_mem_line₃⟩

/-- A point `p` lies in `T.line₁ ∩ T.line₂` iff `p = T.vertex₃`. -/
theorem mem_line₁_and_line₂_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    (p ∈ T.line₁ ∧ p ∈ T.line₂) ↔ p = T.vertex₃ := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [line₁, mem_projLineOfDual_iff] at h1
    rw [line₂, mem_projLineOfDual_iff] at h2
    rw [← p.mk_rep, vertex₃, Projectivization.mk_eq_mk_iff' ℝ]
    refine ⟨T.α₃ p.rep, ?_⟩
    conv_rhs => rw [T.eq_sum_fromCoords p.rep]
    simp [h1, h2]
  · rintro rfl; exact ⟨T.vertex₃_mem_line₁, T.vertex₃_mem_line₂⟩

theorem vertex₁_mem_region : T.vertex₁ ∈ T.region := by
  rw [vertex₁, T.mk_mem_region_iff]; left; simp

theorem vertex₂_mem_region : T.vertex₂ ∈ T.region := by
  rw [vertex₂, T.mk_mem_region_iff]; left; simp

theorem vertex₃_mem_region : T.vertex₃ ∈ T.region := by
  rw [vertex₃, T.mk_mem_region_iff]; left; simp

theorem definingVertices_subset_region :
    (T.definingVertices : Set (ℙ ℝ (Fin 3 → ℝ))) ⊆ T.region := by
  intro p hp
  rw [Finset.mem_coe, T.mem_definingVertices_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact T.vertex₁_mem_region
  · exact T.vertex₂_mem_region
  · exact T.vertex₃_mem_region

theorem notMem_interior_of_mem_line₁ {p : ℙ ℝ (Fin 3 → ℝ)} (hp : p ∈ T.line₁) :
    p ∉ T.interior := by
  rw [line₁, mem_projLineOfDual_iff] at hp
  rw [mem_interior_iff]; rintro (⟨h1, -, -⟩ | ⟨h1, -, -⟩) <;> linarith

theorem notMem_interior_of_mem_line₂ {p : ℙ ℝ (Fin 3 → ℝ)} (hp : p ∈ T.line₂) :
    p ∉ T.interior := by
  rw [line₂, mem_projLineOfDual_iff] at hp
  rw [mem_interior_iff]; rintro (⟨-, h2, -⟩ | ⟨-, h2, -⟩) <;> linarith

theorem notMem_interior_of_mem_line₃ {p : ℙ ℝ (Fin 3 → ℝ)} (hp : p ∈ T.line₃) :
    p ∉ T.interior := by
  rw [line₃, mem_projLineOfDual_iff] at hp
  rw [mem_interior_iff]; rintro (⟨-, -, h3⟩ | ⟨-, -, h3⟩) <;> linarith

/-- The edge of `T` opposite `vertex₁` (`T.region ∩ T.line₁`). -/
def oppositeEdge : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  T.region ∩ (T.line₁ : Set (ℙ ℝ (Fin 3 → ℝ)))

theorem mem_oppositeEdge_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ T.oppositeEdge ↔ p ∈ T.region ∧ p ∈ T.line₁ := Iff.rfl

/-- A projective line `L` *bisects `T` from its apex `vertex₁` at `v`* if `L` is a projective line
passing through `T.vertex₁`, entering `T.interior`, and meeting `T.oppositeEdge` at `v`. -/
def BisectsFromApex (L : Projectivization.Subspace ℝ (Fin 3 → ℝ))
    (v : ℙ ℝ (Fin 3 → ℝ)) : Prop :=
  Module.finrank ℝ L.submodule = 2 ∧
    T.vertex₁ ∈ L ∧
    (T.interior ∩ (L : Set (ℙ ℝ (Fin 3 → ℝ)))).Nonempty ∧
    v ∈ T.oppositeEdge ∧
    v ∈ L

/-- Cyclic rotation of the three bounding linear functionals `(α₁, α₂, α₃) ↦ (α₂, α₃, α₁)`,
which preserves `region`, `interior`, `InArrangement`, and `definingVertices` while cycling
`vertex₁ ↦ vertex₂ ↦ vertex₃`. -/
def rotate : TriangularRegion where
  α₁ := T.α₂
  α₂ := T.α₃
  α₃ := T.α₁
  ker_inf_eq_bot := by
    rw [eq_bot_iff]; intro v hv
    rw [← T.ker_inf_eq_bot]
    exact ⟨⟨hv.2, hv.1.1⟩, hv.1.2⟩

@[simp] theorem region_rotate : T.rotate.region = T.region := by
  ext p; simp only [region, rotate, Set.mem_ofPred_eq]; tauto

@[simp] theorem interior_rotate : T.rotate.interior = T.interior := by
  ext p; simp only [interior, rotate, Set.mem_ofPred_eq]; tauto

theorem inArrangement_rotate_iff {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))} :
    T.rotate.InArrangement 𝒜 ↔ T.InArrangement 𝒜 := by
  simp only [InArrangement, rotate, line₁, line₂, line₃]; tauto

@[simp] theorem vertex₁_rotate : T.rotate.vertex₁ = T.vertex₂ := by
  symm; rw [← T.rotate.mem_line₂_and_line₃_iff]
  exact ⟨T.vertex₂_mem_line₃, T.vertex₂_mem_line₁⟩

@[simp] theorem vertex₂_rotate : T.rotate.vertex₂ = T.vertex₃ := by
  symm; rw [← T.rotate.mem_line₁_and_line₃_iff]
  exact ⟨T.vertex₃_mem_line₂, T.vertex₃_mem_line₁⟩

@[simp] theorem vertex₃_rotate : T.rotate.vertex₃ = T.vertex₁ := by
  symm; rw [← T.rotate.mem_line₁_and_line₂_iff]
  exact ⟨T.vertex₁_mem_line₂, T.vertex₁_mem_line₃⟩

@[simp] theorem definingVertices_rotate : T.rotate.definingVertices = T.definingVertices := by
  ext p; simp only [mem_definingVertices_iff, vertex₁_rotate, vertex₂_rotate, vertex₃_rotate]; tauto

/-- A projective line `L` *bisects `T` at `v`* if `L` passes through one of the three defining
vertices of `T`, enters `T.interior`, and intersects the opposite edge of `T` at `v`. -/
def Bisects (L : Projectivization.Subspace ℝ (Fin 3 → ℝ)) (v : ℙ ℝ (Fin 3 → ℝ)) : Prop :=
  T.BisectsFromApex L v ∨ T.rotate.BisectsFromApex L v ∨ T.rotate.rotate.BisectsFromApex L v

/-! ### Part 5: Four-triangle partition of `ℝℙ²` by three non-concurrent lines (Figure 1) -/

/-- Flipping the sign of `α₁` produces the adjacent triangular region `(-α₁, α₂, α₃)`. -/
def flip₁ : TriangularRegion where
  α₁ := -T.α₁
  α₂ := T.α₂
  α₃ := T.α₃
  ker_inf_eq_bot := by rw [LinearMap.ker_neg, T.ker_inf_eq_bot]

/-- Flipping the sign of `α₂` produces the adjacent triangular region `(α₁, -α₂, α₃)`. -/
def flip₂ : TriangularRegion where
  α₁ := T.α₁
  α₂ := -T.α₂
  α₃ := T.α₃
  ker_inf_eq_bot := by rw [LinearMap.ker_neg, T.ker_inf_eq_bot]

/-- Flipping the sign of `α₃` produces the adjacent triangular region `(α₁, α₂, -α₃)`. -/
def flip₃ : TriangularRegion where
  α₁ := T.α₁
  α₂ := T.α₂
  α₃ := -T.α₃
  ker_inf_eq_bot := by rw [LinearMap.ker_neg, T.ker_inf_eq_bot]

@[simp] theorem projLineOfDual_neg (α : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    projLineOfDual (-α) = projLineOfDual α := by
  apply Projectivization.Subspace.submodule.injective
  rw [submodule_projLineOfDual, submodule_projLineOfDual, LinearMap.ker_neg]

theorem inArrangement_flip₁ {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (hT : T.InArrangement 𝒜) : T.flip₁.InArrangement 𝒜 := by
  simpa [InArrangement, flip₁, line₁, line₂, line₃] using hT

theorem inArrangement_flip₂ {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (hT : T.InArrangement 𝒜) : T.flip₂.InArrangement 𝒜 := by
  simpa [InArrangement, flip₂, line₁, line₂, line₃] using hT

theorem inArrangement_flip₃ {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (hT : T.InArrangement 𝒜) : T.flip₃.InArrangement 𝒜 := by
  simpa [InArrangement, flip₃, line₁, line₂, line₃] using hT

/-- **Figure 1 four-triangle partition of `ℝℙ²`**: the four triangular regions
`T, T.flip₁, T.flip₂, T.flip₃` determined by three non-concurrent lines cover `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem union_four_regions_eq_univ :
    T.region ∪ T.flip₁.region ∪ T.flip₂.region ∪ T.flip₃.region = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_region_iff, flip₁, flip₂, flip₃,
    LinearMap.neg_apply, neg_nonneg, neg_nonpos]
  rcases le_total 0 (T.α₁ p.rep) with h1 | h1 <;>
    rcases le_total 0 (T.α₂ p.rep) with h2 | h2 <;>
    rcases le_total 0 (T.α₃ p.rep) with h3 | h3 <;> tauto

/-! ### Part 6: Algebraic characterization of apex-bisecting lines -/

theorem comb_ne_zero_of_ne_zero {c₁ c₂ c₃ : ℝ} (h : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) :
    c₁ • T.α₁ + c₂ • T.α₂ + c₃ • T.α₃ ≠ 0 := by
  intro h0
  rcases h with hc | hc | hc
  · apply hc; simpa using LinearMap.congr_fun h0 (T.fromCoords 1 0 0)
  · apply hc; simpa using LinearMap.congr_fun h0 (T.fromCoords 0 1 0)
  · apply hc; simpa using LinearMap.congr_fun h0 (T.fromCoords 0 0 1)

theorem sub_comb_ne_zero {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) :
    c₂ • T.α₂ - c₃ • T.α₃ ≠ 0 := by
  intro h0
  have := LinearMap.congr_fun h0 (T.fromCoords 0 1 0)
  simp at this; linarith

/-- Explicit construction of `T.BisectsFromApex L v` from positive coefficients `c₂, c₃ > 0`. -/
theorem bisectsFromApex_of_pos_comb {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    T.BisectsFromApex (projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃))
      (Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne'])) := by
  refine ⟨finrank_projLineOfDual (T.sub_comb_ne_zero hc₂), ?_, ?_, ?_, ?_⟩
  · rw [vertex₁, mk_mem_projLineOfDual_iff]; simp
  · refine ⟨Projectivization.mk ℝ (T.fromCoords 1 c₃ c₂) (by simp), ?_, ?_⟩
    · rw [T.mk_mem_interior_iff]; left; simp [hc₂, hc₃]
    · rw [SetLike.mem_coe, mk_mem_projLineOfDual_iff]; simp; ring
  · rw [mem_oppositeEdge_iff]
    refine ⟨?_, ?_⟩
    · rw [T.mk_mem_region_iff]; left; simp [hc₂.le, hc₃.le]
    · rw [line₁, mk_mem_projLineOfDual_iff]; simp
  · rw [mk_mem_projLineOfDual_iff]; simp; ring

/-- Algebraic characterization of `T.BisectsFromApex L v`: `L` bisects `T` from `vertex₁` at `v`
iff `L = projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃)` and `v = [T.fromCoords 0 c₃ c₂]` for some
`c₂ > 0` and `c₃ > 0`. -/
theorem bisectsFromApex_iff {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} :
    T.BisectsFromApex L v ↔
      ∃ (c₂ c₃ : ℝ), 0 < c₂ ∧ ∃ (hc₃ : 0 < c₃),
        L = projLineOfDual (c₂ • T.α₂ - c₃ • T.α₃) ∧
          v = Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) := by
  constructor
  · rintro ⟨hL2, hv1L, ⟨q, hq_int, hqL⟩, ⟨hv_reg, hv_l1⟩, hvL⟩
    obtain ⟨β, hβ0, rfl⟩ := exists_dual_of_finrank_two hL2
    have hβ1 : β (T.fromCoords 1 0 0) = 0 := by
      rwa [vertex₁, mk_mem_projLineOfDual_iff] at hv1L
    have hβ_eq : β = β (T.fromCoords 0 1 0) • T.α₂ + β (T.fromCoords 0 0 1) • T.α₃ := by
      have h := T.dual_eq_comb β; rw [hβ1, zero_smul, zero_add] at h; exact h
    have hqβ : β q.rep = 0 := (mem_projLineOfDual_iff.mp hqL)
    rw [hβ_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul] at hqβ
    have hmul_neg : β (T.fromCoords 0 1 0) * β (T.fromCoords 0 0 1) < 0 := by
      have h20 : β (T.fromCoords 0 1 0) ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_add] at hqβ
        have h30 : β (T.fromCoords 0 0 1) ≠ 0 := fun h3 ↦ hβ0 (by rw [hβ_eq, h0, h3]; simp)
        have hq3 : T.α₃ q.rep = 0 := (mul_eq_zero.mp hqβ).resolve_left h30
        rcases hq_int with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ <;> linarith
      rcases hq_int with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
      · have : β (T.fromCoords 0 0 1) = -β (T.fromCoords 0 1 0) * (T.α₂ q.rep / T.α₃ q.rep) := by
          apply mul_right_cancel₀ h3.ne'
          calc β (T.fromCoords 0 0 1) * T.α₃ q.rep = - (β (T.fromCoords 0 1 0) * T.α₂ q.rep) := by
                linarith
            _ = -β (T.fromCoords 0 1 0) * (T.α₂ q.rep / T.α₃ q.rep) * T.α₃ q.rep := by
                rw [mul_assoc, div_mul_cancel₀ _ h3.ne']; ring
        rw [this]
        have hdiv : 0 < T.α₂ q.rep / T.α₃ q.rep := div_pos h2 h3
        have hsq : 0 < β (T.fromCoords 0 1 0) * β (T.fromCoords 0 1 0) := mul_self_pos.mpr h20
        nlinarith
      · have : β (T.fromCoords 0 0 1) = -β (T.fromCoords 0 1 0) * (T.α₂ q.rep / T.α₃ q.rep) := by
          apply mul_right_cancel₀ h3.ne
          calc β (T.fromCoords 0 0 1) * T.α₃ q.rep = - (β (T.fromCoords 0 1 0) * T.α₂ q.rep) := by
                linarith
            _ = -β (T.fromCoords 0 1 0) * (T.α₂ q.rep / T.α₃ q.rep) * T.α₃ q.rep := by
                rw [mul_assoc, div_mul_cancel₀ _ h3.ne]; ring
        rw [this]
        have hdiv : 0 < T.α₂ q.rep / T.α₃ q.rep := div_pos_of_neg_of_neg h2 h3
        have hsq : 0 < β (T.fromCoords 0 1 0) * β (T.fromCoords 0 1 0) := mul_self_pos.mpr h20
        nlinarith
    have hb2_ne : β (T.fromCoords 0 1 0) ≠ 0 := fun h ↦ by rw [h, zero_mul] at hmul_neg; linarith
    rcases lt_or_gt_of_ne hb2_ne with hb2_neg | hb2_pos
    · have hb3_pos : 0 < β (T.fromCoords 0 0 1) := by nlinarith
      refine ⟨-β (T.fromCoords 0 1 0), β (T.fromCoords 0 0 1), neg_pos.mpr hb2_neg, hb3_pos,
        ?_, ?_⟩
      · rw [← projLineOfDual_neg β]; congr 1
        rw [hβ_eq]; ext x; simp; ring
      · have hv1 : T.α₁ v.rep = 0 := by simpa [line₁, mem_projLineOfDual_iff] using hv_l1
        have hvβ : β v.rep = 0 := mem_projLineOfDual_iff.mp hvL
        rw [hβ_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul] at hvβ
        rw [← v.mk_rep, Projectivization.mk_eq_mk_iff' ℝ]
        refine ⟨T.α₂ v.rep / β (T.fromCoords 0 0 1), ?_⟩
        conv_rhs => rw [T.eq_sum_fromCoords v.rep]
        rw [← T.fromCoords_smul, hv1, zero_smul, zero_add]
        have h3 : (T.α₂ v.rep / β (T.fromCoords 0 0 1)) * (-β (T.fromCoords 0 1 0)) =
            T.α₃ v.rep := by
          apply mul_right_cancel₀ hb3_pos.ne'
          rw [mul_assoc, mul_comm (-β (T.fromCoords 0 1 0)), ← mul_assoc,
            div_mul_cancel₀ _ hb3_pos.ne']
          linarith
        rw [div_mul_cancel₀ _ hb3_pos.ne', h3, ← T.fromCoords_smul, ← T.fromCoords_smul,
          ← T.fromCoords_add]
        simp
    · have hb3_neg : β (T.fromCoords 0 0 1) < 0 := by nlinarith
      refine ⟨β (T.fromCoords 0 1 0), -β (T.fromCoords 0 0 1), hb2_pos, neg_pos.mpr hb3_neg,
        ?_, ?_⟩
      · congr 1; rw [hβ_eq]; ext x; simp [sub_eq_add_neg]
      · have hv1 : T.α₁ v.rep = 0 := by simpa [line₁, mem_projLineOfDual_iff] using hv_l1
        have hvβ : β v.rep = 0 := mem_projLineOfDual_iff.mp hvL
        rw [hβ_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul] at hvβ
        rw [← v.mk_rep, Projectivization.mk_eq_mk_iff' ℝ]
        refine ⟨T.α₂ v.rep / (-β (T.fromCoords 0 0 1)), ?_⟩
        conv_rhs => rw [T.eq_sum_fromCoords v.rep]
        rw [← T.fromCoords_smul, hv1, zero_smul, zero_add]
        have hne : -β (T.fromCoords 0 0 1) ≠ 0 := (neg_pos.mpr hb3_neg).ne'
        have h3 : (T.α₂ v.rep / (-β (T.fromCoords 0 0 1))) * β (T.fromCoords 0 1 0) =
            T.α₃ v.rep := by
          apply mul_right_cancel₀ hne
          rw [mul_assoc, mul_comm (β (T.fromCoords 0 1 0)), ← mul_assoc, div_mul_cancel₀ _ hne]
          linarith
        rw [div_mul_cancel₀ _ hne, h3, ← T.fromCoords_smul, ← T.fromCoords_smul,
          ← T.fromCoords_add]
        simp
  · rintro ⟨c₂, c₃, hc₂, hc₃, rfl, rfl⟩
    exact T.bisectsFromApex_of_pos_comb hc₂ hc₃

theorem BisectsFromApex.notMem_definingVertices
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} {v : ℙ ℝ (Fin 3 → ℝ)}
    (h : T.BisectsFromApex L v) : v ∉ T.definingVertices := by
  obtain ⟨c₂, c₃, hc₂, hc₃, -, rfl⟩ := T.bisectsFromApex_iff.mp h
  rw [T.mem_definingVertices_iff]
  rintro (h1 | h2 | h3)
  · exact T.vertex₁_notMem_line₁ (h1 ▸ (by rw [line₁, mk_mem_projLineOfDual_iff]; simp))
  · have : Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) ∈ T.line₃ :=
      h2.symm ▸ T.vertex₂_mem_line₃
    rw [line₃, mk_mem_projLineOfDual_iff] at this; simp at this; linarith
  · have : Projectivization.mk ℝ (T.fromCoords 0 c₃ c₂) (by simp [hc₃.ne']) ∈ T.line₂ :=
      h3.symm ▸ T.vertex₃_mem_line₂
    rw [line₂, mk_mem_projLineOfDual_iff] at this; simp at this; linarith

theorem Bisects.notMem_definingVertices
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} {v : ℙ ℝ (Fin 3 → ℝ)}
    (h : T.Bisects L v) : v ∉ T.definingVertices := by
  rcases h with h1 | h2 | h3
  · exact h1.notMem_definingVertices
  · simpa using h2.notMem_definingVertices
  · simpa using h3.notMem_definingVertices

theorem Bisects.mem_region
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} {v : ℙ ℝ (Fin 3 → ℝ)}
    (h : T.Bisects L v) : v ∈ T.region := by
  rcases h with h1 | h2 | h3
  · exact h1.2.2.2.1.1
  · simpa using h2.2.2.2.1.1
  · simpa using h3.2.2.2.1.1

/-- Any projective line `L` through `T.vertex₁` distinct from `T.line₂` and `T.line₃` bisects
either `T` or `T.flip₂` from its apex `vertex₁`. -/
theorem exists_bisectsFromApex_or_flip₂_of_mem_vertex₁
    {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hL : Module.finrank ℝ L.submodule = 2) (hv1 : T.vertex₁ ∈ L)
    (hne2 : L ≠ T.line₂) (hne3 : L ≠ T.line₃) :
    (∃ v, T.BisectsFromApex L v) ∨ (∃ v, T.flip₂.BisectsFromApex L v) := by
  obtain ⟨β, hβ0, rfl⟩ := exists_dual_of_finrank_two hL
  have hβ1 : β (T.fromCoords 1 0 0) = 0 := by
    rwa [vertex₁, mk_mem_projLineOfDual_iff] at hv1
  have hβ_eq : β = β (T.fromCoords 0 1 0) • T.α₂ + β (T.fromCoords 0 0 1) • T.α₃ := by
    have h := T.dual_eq_comb β; rw [hβ1, zero_smul, zero_add] at h; exact h
  have hb2 : β (T.fromCoords 0 1 0) ≠ 0 := fun h0 ↦ by
    have hb3 : β (T.fromCoords 0 0 1) ≠ 0 := fun h3 ↦ hβ0 (by rw [hβ_eq, h0, h3]; simp)
    have hβ_eq' := hβ_eq
    rw [h0, zero_smul, zero_add] at hβ_eq'
    exact hne3 ((projLineOfDual_eq_iff hβ0 T.α₃_ne_zero).mpr ⟨β (T.fromCoords 0 0 1), hb3, hβ_eq'⟩)
  have hb3 : β (T.fromCoords 0 0 1) ≠ 0 := fun h0 ↦ by
    have hβ_eq' := hβ_eq
    rw [h0, zero_smul, add_zero] at hβ_eq'
    exact hne2 ((projLineOfDual_eq_iff hβ0 T.α₂_ne_zero).mpr ⟨β (T.fromCoords 0 1 0), hb2, hβ_eq'⟩)
  rcases lt_or_gt_of_ne hb2 with hb2_neg | hb2_pos <;>
    rcases lt_or_gt_of_ne hb3 with hb3_neg | hb3_pos
  · right
    have heq : projLineOfDual β =
        projLineOfDual ((-β (T.fromCoords 0 1 0)) • T.flip₂.α₂ -
          (-β (T.fromCoords 0 0 1)) • T.flip₂.α₃) := by
      congr 1; rw [hβ_eq]; ext x; simp [flip₂]
    rw [heq]
    exact ⟨_, T.flip₂.bisectsFromApex_of_pos_comb (neg_pos.mpr hb2_neg) (neg_pos.mpr hb3_neg)⟩
  · left
    have heq : projLineOfDual β =
        projLineOfDual ((-β (T.fromCoords 0 1 0)) • T.α₂ -
          (β (T.fromCoords 0 0 1)) • T.α₃) := by
      rw [← projLineOfDual_neg β]; congr 1; rw [hβ_eq]; ext x; simp; ring
    rw [heq]
    exact ⟨_, T.bisectsFromApex_of_pos_comb (neg_pos.mpr hb2_neg) hb3_pos⟩
  · left
    have heq : projLineOfDual β =
        projLineOfDual (β (T.fromCoords 0 1 0) • T.α₂ -
          (-β (T.fromCoords 0 0 1)) • T.α₃) := by
      congr 1; rw [hβ_eq]; ext x; simp [sub_eq_add_neg]
    rw [heq]
    exact ⟨_, T.bisectsFromApex_of_pos_comb hb2_pos (neg_pos.mpr hb3_neg)⟩
  · right
    have heq : projLineOfDual β =
        projLineOfDual (β (T.fromCoords 0 1 0) • T.flip₂.α₂ -
          β (T.fromCoords 0 0 1) • T.flip₂.α₃) := by
      rw [← projLineOfDual_neg β]; congr 1; rw [hβ_eq]; ext x; simp [flip₂]; ring
    rw [heq]
    exact ⟨_, T.flip₂.bisectsFromApex_of_pos_comb hb2_pos hb3_pos⟩

theorem line₁_def : T.line₁ = projLineOfDual T.α₁ := by rfl
theorem line₂_def : T.line₂ = projLineOfDual T.α₂ := by rfl
theorem line₃_def : T.line₃ = projLineOfDual T.α₃ := by rfl

theorem vertex₁_def : T.vertex₁ = Projectivization.mk ℝ (T.fromCoords 1 0 0) (by simp) := by rfl
theorem vertex₂_def : T.vertex₂ = Projectivization.mk ℝ (T.fromCoords 0 1 0) (by simp) := by rfl
theorem vertex₃_def : T.vertex₃ = Projectivization.mk ℝ (T.fromCoords 0 0 1) (by simp) := by rfl

theorem bisectsFromApex_def {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} :
    T.BisectsFromApex L v ↔
      Module.finrank ℝ L.submodule = 2 ∧
        T.vertex₁ ∈ L ∧
        (T.interior ∩ (L : Set (ℙ ℝ (Fin 3 → ℝ)))).Nonempty ∧
        v ∈ T.oppositeEdge ∧
        v ∈ L := Iff.rfl

@[simp] theorem rotate_α₁ : T.rotate.α₁ = T.α₂ := by rfl
@[simp] theorem rotate_α₂ : T.rotate.α₂ = T.α₃ := by rfl
@[simp] theorem rotate_α₃ : T.rotate.α₃ = T.α₁ := by rfl

theorem bisects_def {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    {v : ℙ ℝ (Fin 3 → ℝ)} :
    T.Bisects L v ↔
      T.BisectsFromApex L v ∨ T.rotate.BisectsFromApex L v ∨
        T.rotate.rotate.BisectsFromApex L v := Iff.rfl

@[simp] theorem flip₁_α₁ : T.flip₁.α₁ = -T.α₁ := by rfl
@[simp] theorem flip₁_α₂ : T.flip₁.α₂ = T.α₂ := by rfl
@[simp] theorem flip₁_α₃ : T.flip₁.α₃ = T.α₃ := by rfl

@[simp] theorem flip₂_α₁ : T.flip₂.α₁ = T.α₁ := by rfl
@[simp] theorem flip₂_α₂ : T.flip₂.α₂ = -T.α₂ := by rfl
@[simp] theorem flip₂_α₃ : T.flip₂.α₃ = T.α₃ := by rfl

@[simp] theorem flip₃_α₁ : T.flip₃.α₁ = T.α₁ := by rfl
@[simp] theorem flip₃_α₂ : T.flip₃.α₂ = T.α₂ := by rfl
@[simp] theorem flip₃_α₃ : T.flip₃.α₃ = -T.α₃ := by rfl

end TriangularRegion

end Papers.arxiv_2608_24656
