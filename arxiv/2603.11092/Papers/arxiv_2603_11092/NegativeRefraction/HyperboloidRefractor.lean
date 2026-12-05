module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2603_11092.NegativeRefraction.Fresnel
public import Papers.arxiv_2603_11092.NegativeRefraction.SnellLaw
public import Papers.arxiv_2603_11092.NegativeRefraction.SphereMeasure

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hyperboloid Refractors, Singular Sets, and Uniform Bounds for `κ < -1`

Formalizes hyperboloid refractors, supporting semi-hyperboloids, refractor and trace mappings,
primal and dual singular sets, Fresnel reflection and transmission coefficients on refractors,
global Lipschitz regularity, Rademacher nullity of primal and dual singular sets, and uniform
upper bounds in the negative-refraction regime `κ < -1` from Section 3.1 of Haokun Sui and
Feida Jiang (`arXiv:2603.11092v1`).

## Main declarations

* **Carriers & mappings**: `Papers.arxiv_2603_11092.hyperboloidRadius`,
  `Papers.arxiv_2603_11092.IsSupportingHyperboloid`,
  `Papers.arxiv_2603_11092.IsHyperboloidRefractor`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMap`,
  `Papers.arxiv_2603_11092.hyperboloidTraceMap`,
  `Papers.arxiv_2603_11092.hyperboloidSingularSet`,
  `Papers.arxiv_2603_11092.hyperboloidDualSingularSet`,
  `Papers.arxiv_2603_11092.semiHyperboloid`,
  `Papers.arxiv_2603_11092.mem_semiHyperboloid_iff`,
  `Papers.arxiv_2603_11092.mem_semiHyperboloid_iff_eq`,
  `Papers.arxiv_2603_11092.hyperboloidNormal`,
  `Papers.arxiv_2603_11092.hyperboloidUnitNormal`,
  `Papers.arxiv_2603_11092.hyperboloidDirAt`,
  `Papers.arxiv_2603_11092.hyperboloidFresnelReflect`,
  `Papers.arxiv_2603_11092.hyperboloidFresnelTransmit`.
* **Lipschitz regularity, Rademacher nullity & bounds**:
  `Papers.arxiv_2603_11092.lipschitzOnWith_of_isHyperboloidRefractor_bound`,
  `Papers.arxiv_2603_11092.lipschitzOnWith_of_isHyperboloidRefractor`,
  `Papers.arxiv_2603_11092.ae_differentiableAt_radialHomog_of_isHyperboloidRefractor`,
  `Papers.arxiv_2603_11092.not_differentiableAt_radialHomog_of_mem_hyperboloidSingularSet`,
  `Papers.arxiv_2603_11092.measure_diff_interior_closure_eq_zero_of_frontier_eq_zero`,
  `Papers.arxiv_2603_11092.sphereMeasure_hyperboloidSingularSet_eq_zero`,
  `Papers.arxiv_2603_11092.sphereMeasure_hyperboloidDualSingularSet_eq_zero`,
  `Papers.arxiv_2603_11092.supporting_b_bounds`,
  `Papers.arxiv_2603_11092.sup_le_of_isHyperboloidRefractor`,
  `Papers.arxiv_2603_11092.sSup_le_of_isHyperboloidRefractor`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Section 3.1
(`\label{def3.1}`,
`\label{3.1}`–`\label{3.3}`), together with Rademacher nullity of the dual singular set used
in Section 5.

## Source notes

In `\label{lem3.1}`, the informal proof writes `b ≤ M` instead of `b ≤ M * (1 - κ)`; the
statement itself holds as stated and is proved here with the sharp bound.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Hyperboloid Refractors, Mappings, Normals, and Fresnel Coefficients -/

/-- Polar radius `b / (1 - κ * ⟪m, x⟫_ℝ)` of a semi-hyperboloid with direction `m` and
focal parameter `b`. -/
def hyperboloidRadius {n : ℕ} (κ : ℝ) (m : UnitSphere n) (b : ℝ) (x : UnitSphere n) : ℝ :=
  b / (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ)

theorem hyperboloidRadius_def {n : ℕ} (κ : ℝ) (m : UnitSphere n) (b : ℝ) (x : UnitSphere n) :
    hyperboloidRadius κ m b x =
      b / (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) := rfl

@[simp]
theorem hyperboloidRadius_smul {n : ℕ} (κ : ℝ) (m : UnitSphere n) (c b : ℝ) (x : UnitSphere n) :
    hyperboloidRadius κ m (c * b) x = c * hyperboloidRadius κ m b x := by
  simp [hyperboloidRadius_def, mul_div_assoc]

/-- Strict positivity of `hyperboloidRadius` under `1 / κ + ε ≤ ⟪x, m⟫_ℝ` and `0 < b`. -/
theorem hyperboloidRadius_pos {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε) {m x : UnitSphere n}
    {b : ℝ} (hb : 0 < b)
    (hsep : 1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    0 < hyperboloidRadius κ m b x := by
  rw [hyperboloidRadius_def]; rw [real_inner_comm] at hsep
  exact div_pos hb (one_sub_mul_inner_pos_of_inv_add_le hκ hε hsep)

/-- Predicate stating that the semi-hyperboloid `(m, b)` (`b > 0`) supports `ρ` on `S` at `x₀`. -/
def IsSupportingHyperboloid {n : ℕ} (κ : ℝ) (S : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ)
    (x₀ m : UnitSphere n) (b : ℝ) : Prop :=
  0 < b ∧ ρ x₀ = hyperboloidRadius κ m b x₀ ∧ ∀ x ∈ S, hyperboloidRadius κ m b x ≤ ρ x

@[simp]
theorem isSupportingHyperboloid_iff {n : ℕ} (κ : ℝ) (S : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x₀ m : UnitSphere n) (b : ℝ) : IsSupportingHyperboloid κ S ρ x₀ m b ↔
      0 < b ∧ ρ x₀ = hyperboloidRadius κ m b x₀ ∧ ∀ x ∈ S, hyperboloidRadius κ m b x ≤ ρ x :=
  Iff.rfl

/-- Positive scaling equivalence for `IsSupportingHyperboloid`. -/
theorem isSupportingHyperboloid_smul {n : ℕ} (κ : ℝ) (S : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x₀ m : UnitSphere n) {c b : ℝ} (hc : 0 < c) :
    IsSupportingHyperboloid κ S (fun x ↦ c * ρ x) x₀ m (c * b) ↔
      IsSupportingHyperboloid κ S ρ x₀ m b := by
  simp only [isSupportingHyperboloid_iff, hyperboloidRadius_smul, mul_pos_iff_of_pos_left hc,
    mul_eq_mul_left_iff, hc.ne', or_false, mul_le_mul_iff_right₀ hc]

/-- Uniqueness of the focal parameter `b` of a supporting semi-hyperboloid for fixed `m`. -/
theorem supporting_b_eq {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} {x₀ m : UnitSphere n} {b₁ b₂ : ℝ}
    (hsep : 1 / κ + ε ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (h₁ : IsSupportingHyperboloid κ S ρ x₀ m b₁) (h₂ : IsSupportingHyperboloid κ S ρ x₀ m b₂) :
    b₁ = b₂ := by
  rw [real_inner_comm] at hsep
  have hden := one_sub_mul_inner_pos_of_inv_add_le hκ hε hsep
  have heq : hyperboloidRadius κ m b₁ x₀ = hyperboloidRadius κ m b₂ x₀ := h₁.2.1.symm.trans h₂.2.1
  rw [hyperboloidRadius_def, hyperboloidRadius_def] at heq; exact (div_left_inj₀ hden.ne').mp heq

/-- A continuous radial function `ρ` on `S` is a hyperboloid refractor from `S` to `Sstar`
when every `x₀ ∈ S` admits a supporting semi-hyperboloid with direction `m ∈ Sstar`. -/
def IsHyperboloidRefractor {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) : Prop :=
  ContinuousOn ρ S ∧ ∀ x₀ ∈ S, ∃ m ∈ Sstar, ∃ b, IsSupportingHyperboloid κ S ρ x₀ m b

theorem isHyperboloidRefractor_iff {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) : IsHyperboloidRefractor κ S Sstar ρ ↔
      ContinuousOn ρ S ∧ ∀ x₀ ∈ S, ∃ m ∈ Sstar, ∃ b, IsSupportingHyperboloid κ S ρ x₀ m b :=
  Iff.rfl

/-- Any hyperboloid refractor satisfying the separation condition is strictly positive on `S`. -/
theorem IsHyperboloidRefractor.pos {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx : x ∈ S) : 0 < ρ x := by
  obtain ⟨m, hm, b, hb, hxeq, _⟩ := hρ.2 x hx
  exact hxeq ▸ hyperboloidRadius_pos hκ hε hb (hsep x hx m hm)

/-- Positive scaling invariance of `IsHyperboloidRefractor`. -/
theorem isHyperboloidRefractor_smul {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) :
    IsHyperboloidRefractor κ S Sstar (fun x ↦ c * ρ x) ↔ IsHyperboloidRefractor κ S Sstar ρ := by
  constructor
  · rintro ⟨hcont, hsupp⟩; refine ⟨?_, fun x₀ hx₀ ↦ ?_⟩
    · have hinv : ρ = fun x ↦ c⁻¹ * (c * ρ x) := by ext x; simp [hc.ne']
      exact hinv ▸ continuousOn_const.mul hcont
    · obtain ⟨m, hm, b, hb⟩ := hsupp x₀ hx₀
      have hb' :=
        (isSupportingHyperboloid_smul κ S (fun x ↦ c * ρ x) x₀ m (inv_pos.mpr hc)).mpr hb
      exact ⟨m, hm, c⁻¹ * b, by simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using hb'⟩
  · rintro ⟨hcont, hsupp⟩; refine ⟨continuousOn_const.mul hcont, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨m, hm, b, hb⟩ := hsupp x₀ hx₀
    exact ⟨m, hm, c * b, (isSupportingHyperboloid_smul κ S ρ x₀ m hc).mpr hb⟩

/-- Multi-valued refractor mapping `N_Γ(x₀)` of supporting directions in `Sstar` at `x₀`. -/
def hyperboloidRefractorMap {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x₀ : UnitSphere n) : Set (UnitSphere n) :=
  {m ∈ Sstar | ∃ b, IsSupportingHyperboloid κ S ρ x₀ m b}

/-- Trace mapping `T_Γ(F)` sending `F ⊆ UnitSphere n` to incident directions in `S` whose
refractor mapping meets `F`. -/
def hyperboloidTraceMap {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (F : Set (UnitSphere n)) : Set (UnitSphere n) :=
  {x ∈ S | ∃ m ∈ F, m ∈ hyperboloidRefractorMap κ S Sstar ρ x}

/-- Singular set of `ρ` on `S`: points admitting at least two distinct supporting
semi-hyperboloid directions in `Sstar`. -/
def hyperboloidSingularSet {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) : Set (UnitSphere n) :=
  {x ∈ S | ∃ m₁ ∈ hyperboloidRefractorMap κ S Sstar ρ x,
    ∃ m₂ ∈ hyperboloidRefractorMap κ S Sstar ρ x, m₁ ≠ m₂}

/-- Dual singular set of `ρ` on `Sstar`: refracted directions `m ∈ Sstar` supported at two
distinct incident directions `x₁ ≠ x₂` in `S`. -/
def hyperboloidDualSingularSet {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) : Set (UnitSphere n) :=
  {m ∈ Sstar | ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧
    m ∈ hyperboloidRefractorMap κ S Sstar ρ x₁ ∧ m ∈ hyperboloidRefractorMap κ S Sstar ρ x₂}

/-- Nonemptiness of the refractor mapping at every point of `S`. -/
theorem hyperboloidRefractorMap_nonempty {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx : x ∈ S) : (hyperboloidRefractorMap κ S Sstar ρ x).Nonempty := hρ.2 x hx

/-- Surjectivity of `hyperboloidTraceMap` onto `S` evaluated at `Sstar`. -/
theorem hyperboloidTraceMap_sstar {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    hyperboloidTraceMap κ S Sstar ρ Sstar = S := by
  refine Subset.antisymm (fun _ hx ↦ hx.1) fun x hx ↦ ?_
  obtain ⟨m, hm, b, hb⟩ := hρ.2 x hx; exact ⟨hx, m, hm, hm, b, hb⟩

/-- Surjectivity of `hyperboloidTraceMap` onto `S` evaluated at `Set.univ`. -/
theorem hyperboloidTraceMap_univ {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    hyperboloidTraceMap κ S Sstar ρ Set.univ = S := by
  refine Subset.antisymm (fun _ hx ↦ hx.1) fun x hx ↦ ?_
  obtain ⟨m, hm, b, hb⟩ := hρ.2 x hx; exact ⟨hx, m, trivial, hm, b, hb⟩

section MapLemmas

variable {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ)

theorem hyperboloidRefractorMap_def (x₀ : UnitSphere n) : hyperboloidRefractorMap κ S Sstar ρ x₀ =
    {m ∈ Sstar | ∃ b, IsSupportingHyperboloid κ S ρ x₀ m b} := rfl

@[simp] theorem mem_hyperboloidRefractorMap_iff (x₀ m : UnitSphere n) :
    m ∈ hyperboloidRefractorMap κ S Sstar ρ x₀ ↔
      m ∈ Sstar ∧ ∃ b, IsSupportingHyperboloid κ S ρ x₀ m b := Iff.rfl

theorem hyperboloidRefractorMap_subset (x₀ : UnitSphere n) :
    hyperboloidRefractorMap κ S Sstar ρ x₀ ⊆ Sstar := fun _ hm ↦ hm.1

theorem hyperboloidRefractorMap_smul {c : ℝ} (hc : 0 < c) (x₀ : UnitSphere n) :
    hyperboloidRefractorMap κ S Sstar (fun x ↦ c * ρ x) x₀ =
      hyperboloidRefractorMap κ S Sstar ρ x₀ := by
  ext m; simp only [mem_hyperboloidRefractorMap_iff, and_congr_right_iff]
  refine fun _ ↦ ⟨fun ⟨b, hb⟩ ↦ ⟨c⁻¹ * b, ?_⟩, fun ⟨b, hb⟩ ↦
    ⟨c * b, (isSupportingHyperboloid_smul κ S ρ x₀ m hc).mpr hb⟩⟩
  have hb' := (isSupportingHyperboloid_smul κ S (fun x ↦ c * ρ x) x₀ m (inv_pos.mpr hc)).mpr hb
  simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using hb'

theorem hyperboloidTraceMap_def (F : Set (UnitSphere n)) : hyperboloidTraceMap κ S Sstar ρ F =
    {x ∈ S | ∃ m ∈ F, m ∈ hyperboloidRefractorMap κ S Sstar ρ x} := rfl

@[simp] theorem mem_hyperboloidTraceMap_iff (F : Set (UnitSphere n)) (x : UnitSphere n) :
    x ∈ hyperboloidTraceMap κ S Sstar ρ F ↔
      x ∈ S ∧ ∃ m ∈ F, m ∈ hyperboloidRefractorMap κ S Sstar ρ x := Iff.rfl

theorem hyperboloidTraceMap_subset (F : Set (UnitSphere n)) :
    hyperboloidTraceMap κ S Sstar ρ F ⊆ S := fun _ hx ↦ hx.1

@[simp] theorem hyperboloidTraceMap_empty : hyperboloidTraceMap κ S Sstar ρ ∅ = ∅ := by ext x; simp

theorem hyperboloidTraceMap_mono {F₁ F₂ : Set (UnitSphere n)} (hF : F₁ ⊆ F₂) :
    hyperboloidTraceMap κ S Sstar ρ F₁ ⊆ hyperboloidTraceMap κ S Sstar ρ F₂ :=
  fun _ ⟨hx, m, hmF, hm⟩ ↦ ⟨hx, m, hF hmF, hm⟩

@[simp] theorem hyperboloidTraceMap_inter_sstar (F : Set (UnitSphere n)) :
    hyperboloidTraceMap κ S Sstar ρ (F ∩ Sstar) = hyperboloidTraceMap κ S Sstar ρ F := by
  ext x; simp only [mem_hyperboloidTraceMap_iff, mem_inter_iff]
  exact ⟨fun ⟨hx, m, ⟨hmF, _⟩, hm⟩ ↦ ⟨hx, m, hmF, hm⟩,
    fun ⟨hx, m, hmF, hm⟩ ↦ ⟨hx, m, ⟨hmF, hm.1⟩, hm⟩⟩

theorem hyperboloidTraceMap_union (F₁ F₂ : Set (UnitSphere n)) :
    hyperboloidTraceMap κ S Sstar ρ (F₁ ∪ F₂) =
      hyperboloidTraceMap κ S Sstar ρ F₁ ∪ hyperboloidTraceMap κ S Sstar ρ F₂ := by
  ext x; simp only [mem_hyperboloidTraceMap_iff, mem_union]
  exact ⟨fun ⟨hx, m, hmF, hm⟩ ↦ hmF.elim (fun h ↦ Or.inl ⟨hx, m, h, hm⟩)
      (fun h ↦ Or.inr ⟨hx, m, h, hm⟩), fun h ↦ h.elim (fun ⟨hx, m, h, hm⟩ ↦ ⟨hx, m, Or.inl h, hm⟩)
      (fun ⟨hx, m, h, hm⟩ ↦ ⟨hx, m, Or.inr h, hm⟩)⟩

theorem hyperboloidTraceMap_iUnion {ι : Type*} (F : ι → Set (UnitSphere n)) :
    hyperboloidTraceMap κ S Sstar ρ (⋃ i, F i) = ⋃ i, hyperboloidTraceMap κ S Sstar ρ (F i) := by
  ext x; simp only [mem_hyperboloidTraceMap_iff, mem_iUnion]
  exact ⟨fun ⟨hx, m, ⟨i, hmF⟩, hm⟩ ↦ ⟨i, hx, m, hmF, hm⟩,
    fun ⟨i, hx, m, hmF, hm⟩ ↦ ⟨hx, m, ⟨i, hmF⟩, hm⟩⟩

theorem hyperboloidTraceMap_singleton_iff (m x : UnitSphere n) :
    x ∈ hyperboloidTraceMap κ S Sstar ρ {m} ↔
      x ∈ S ∧ m ∈ hyperboloidRefractorMap κ S Sstar ρ x := by simp

theorem hyperboloidTraceMap_smul {c : ℝ} (hc : 0 < c) (F : Set (UnitSphere n)) :
    hyperboloidTraceMap κ S Sstar (fun x ↦ c * ρ x) F = hyperboloidTraceMap κ S Sstar ρ F := by
  ext x; simp [hyperboloidRefractorMap_smul κ S Sstar ρ hc x]

theorem hyperboloidSingularSet_def : hyperboloidSingularSet κ S Sstar ρ =
    {x ∈ S | ∃ m₁ ∈ hyperboloidRefractorMap κ S Sstar ρ x,
      ∃ m₂ ∈ hyperboloidRefractorMap κ S Sstar ρ x, m₁ ≠ m₂} := rfl

@[simp] theorem mem_hyperboloidSingularSet_iff (x : UnitSphere n) :
    x ∈ hyperboloidSingularSet κ S Sstar ρ ↔ x ∈ S ∧ ∃ m₁ ∈ hyperboloidRefractorMap κ S Sstar ρ x,
      ∃ m₂ ∈ hyperboloidRefractorMap κ S Sstar ρ x, m₁ ≠ m₂ := Iff.rfl

theorem hyperboloidSingularSet_subset : hyperboloidSingularSet κ S Sstar ρ ⊆ S := fun _ hx ↦ hx.1

/-- Intersection of trace preimages of disjoint target sets lies in the singular set. -/
theorem hyperboloidTraceMap_inter_subset_singular {F₁ F₂ : Set (UnitSphere n)}
    (hdisj : Disjoint F₁ F₂) : hyperboloidTraceMap κ S Sstar ρ F₁ ∩
      hyperboloidTraceMap κ S Sstar ρ F₂ ⊆ hyperboloidSingularSet κ S Sstar ρ := by
  rintro x ⟨⟨hx, m₁, hm₁F, hm₁⟩, ⟨_, m₂, hm₂F, hm₂⟩⟩
  exact ⟨hx, m₁, hm₁, m₂, hm₂, fun hEq ↦ hdisj.le_bot ⟨hm₁F, hEq ▸ hm₂F⟩⟩

theorem hyperboloidSingularSet_smul {c : ℝ} (hc : 0 < c) :
    hyperboloidSingularSet κ S Sstar (fun x ↦ c * ρ x) = hyperboloidSingularSet κ S Sstar ρ := by
  ext x; simp [hyperboloidRefractorMap_smul κ S Sstar ρ hc x]

theorem hyperboloidDualSingularSet_def : hyperboloidDualSingularSet κ S Sstar ρ =
    {m ∈ Sstar | ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧
      m ∈ hyperboloidRefractorMap κ S Sstar ρ x₁ ∧ m ∈ hyperboloidRefractorMap κ S Sstar ρ x₂} :=
  rfl

@[simp] theorem mem_hyperboloidDualSingularSet_iff (m : UnitSphere n) :
    m ∈ hyperboloidDualSingularSet κ S Sstar ρ ↔ m ∈ Sstar ∧ ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧
      m ∈ hyperboloidRefractorMap κ S Sstar ρ x₁ ∧ m ∈ hyperboloidRefractorMap κ S Sstar ρ x₂ :=
  Iff.rfl

theorem hyperboloidDualSingularSet_subset : hyperboloidDualSingularSet κ S Sstar ρ ⊆ Sstar :=
  fun _ hm ↦ hm.1

theorem hyperboloidDualSingularSet_smul {c : ℝ} (hc : 0 < c) :
    hyperboloidDualSingularSet κ S Sstar (fun x ↦ c * ρ x) =
      hyperboloidDualSingularSet κ S Sstar ρ := by
  ext m; simp [hyperboloidRefractorMap_smul κ S Sstar ρ hc]

end MapLemmas

/-- Semi-hyperboloid `H(m, b)` in `EuclideanSpace ℝ (Fin n)`. -/
def semiHyperboloid {n : ℕ} (κ : ℝ) (m : UnitSphere n) (b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | z ≠ 0 ∧ ‖z‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = b ∧
    1 / κ ≤ ⟪‖z‖⁻¹ • z, (m : EuclideanSpace ℝ (Fin n))⟫_ℝ}

theorem semiHyperboloid_def {n : ℕ} (κ : ℝ) (m : UnitSphere n) (b : ℝ) :
    semiHyperboloid κ m b = {z | z ≠ 0 ∧ ‖z‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = b ∧
      1 / κ ≤ ⟪‖z‖⁻¹ • z, (m : EuclideanSpace ℝ (Fin n))⟫_ℝ} := rfl

@[simp] theorem mem_semiHyperboloid_iff {n : ℕ} {κ : ℝ} {m : UnitSphere n} {b : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ semiHyperboloid κ m b ↔ z ≠ 0 ∧ ‖z‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = b ∧
      1 / κ ≤ ⟪‖z‖⁻¹ • z, (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := Iff.rfl

/-- Polar-to-Cartesian equivalence characterizing nonzero points `y ∈ semiHyperboloid κ m b`
(`0 < b`) via `‖y‖ = hyperboloidRadius κ m b ⟨‖y‖⁻¹ • y, ...⟩` and the cone condition. -/
theorem mem_semiHyperboloid_iff_eq {n : ℕ} {κ : ℝ} {m : UnitSphere n} {b : ℝ} (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    y ∈ semiHyperboloid κ m b ↔
      ‖y‖ = hyperboloidRadius κ m b ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩ ∧
      1 / κ ≤ ⟪‖y‖⁻¹ • y, (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  let x : UnitSphere n := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hy_eq : ‖y‖ • (x : EuclideanSpace ℝ (Fin n)) = y := by
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hy_norm_pos.ne', one_smul]
  have hprod : ‖y‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), y⟫_ℝ =
      ‖y‖ * (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
    calc
      ‖y‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), y⟫_ℝ
          = ‖y‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
              ‖y‖ • (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by rw [hy_eq]
      _ = ‖y‖ * (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
              (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
            rw [real_inner_smul_right]
            ring
  rw [mem_semiHyperboloid_iff]
  refine ⟨fun ⟨_, heq, hcone⟩ ↦ ⟨?_, hcone⟩, fun ⟨hr, hcone⟩ ↦ ⟨hy, ?_, hcone⟩⟩
  · rw [hprod] at heq
    have hden : 1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ≠ 0 :=
      right_ne_zero_of_mul (heq ▸ hb.ne')
    rw [hyperboloidRadius_def, eq_div_iff hden]
    exact heq
  · rw [hyperboloidRadius_def] at hr
    have hden :
        1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ≠ 0 := by
      intro hd
      rw [hd, div_zero] at hr
      exact hy_norm_pos.ne' hr
    rw [hprod]
    exact (eq_div_iff hden).mp hr

/-- Unnormalized outward normal vector `z / ‖z‖ - κ • m` to `H(m, b)` at `z`. -/
def hyperboloidNormal {n : ℕ} (κ : ℝ) (m : UnitSphere n)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖z‖⁻¹ • z - κ • (m : EuclideanSpace ℝ (Fin n))

theorem hyperboloidNormal_def {n : ℕ} (κ : ℝ) (m : UnitSphere n) (z : EuclideanSpace ℝ (Fin n)) :
    hyperboloidNormal κ m z = ‖z‖⁻¹ • z - κ • (m : EuclideanSpace ℝ (Fin n)) := rfl

/-- Unit normal vector `‖ν(z)‖⁻¹ • ν(z)` to `H(m, b)` at `z`. -/
def hyperboloidUnitNormal {n : ℕ} (κ : ℝ) (m : UnitSphere n)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖hyperboloidNormal κ m z‖⁻¹ • hyperboloidNormal κ m z

theorem hyperboloidUnitNormal_def {n : ℕ} (κ : ℝ) (m : UnitSphere n)
    (z : EuclideanSpace ℝ (Fin n)) :
    hyperboloidUnitNormal κ m z = ‖hyperboloidNormal κ m z‖⁻¹ • hyperboloidNormal κ m z := rfl

/-- Evaluation of `hyperboloidNormal` on a positive radial multiple `r • x` (`r > 0`). -/
theorem hyperboloidNormal_smul_sphere {n : ℕ} (κ : ℝ) (m x : UnitSphere n) {r : ℝ} (hr : 0 < r) :
    hyperboloidNormal κ m (r • (x : EuclideanSpace ℝ (Fin n))) =
      (x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n)) := by
  rw [hyperboloidNormal_def, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    norm_eq_of_mem_sphere, mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- For `κ < -1` and `1 / κ ≤ ⟪x, m⟫_ℝ`, the unit normal `hyperboloidUnitNormal κ m (r • x)`
(`r > 0`) witnesses `SnellRefracts κ x m`. -/
theorem snellRefracts_hyperboloidUnitNormal {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {m x : UnitSphere n} {r : ℝ} (hr : 0 < r)
    (hinner : 1 / κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    let ν' : EuclideanSpace ℝ (Fin n) :=
      hyperboloidUnitNormal κ m (r • (x : EuclideanSpace ℝ (Fin n)))
    ∃ hmem : ν' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      SnellRefracts κ x m ⟨ν', hmem⟩ := by
  intro ν'; have hnorm_eq := hyperboloidNormal_smul_sphere κ m x hr
  have hne : (x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h0; have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_eq_of_mem_sphere, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one,
      abs_of_neg (by linarith)] at hn; linarith
  have hpos : 0 < ‖hyperboloidNormal κ m (r • (x : EuclideanSpace ℝ (Fin n)))‖ :=
    hnorm_eq ▸ norm_pos_iff.mpr hne
  have hν_norm : ‖ν'‖ = 1 := by
    dsimp [ν']; rw [hyperboloidUnitNormal_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  refine ⟨mem_sphere_zero_iff_norm.mpr hν_norm, ?_⟩
  obtain ⟨ν, hsnell⟩ := (snellRefracts_iff_inner_ge_inv hκ x m).mpr hinner
  have hν_eq : (ν : EuclideanSpace ℝ (Fin n)) = ν' := by
    rw [snellRefracts_normal_eq (by linarith) (by linarith) hsnell]
    simp [ν', hyperboloidUnitNormal_def, hnorm_eq]
  have hsub : ν = ⟨ν', mem_sphere_zero_iff_norm.mpr hν_norm⟩ := Subtype.ext hν_eq
  rwa [← hsub]

/-- Canonical choice of supporting direction in `hyperboloidRefractorMap κ S Sstar ρ x`,
defaulting to `x` outside the domain of existence; uniquely determined on `S \ E`. -/
def hyperboloidDirAt {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x : UnitSphere n) : UnitSphere n :=
  @dite _ ((hyperboloidRefractorMap κ S Sstar ρ x).Nonempty) (Classical.propDecidable _)
    (fun h ↦ h.some) (fun _ ↦ x)

theorem hyperboloidDirAt_mem {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx : x ∈ S) : hyperboloidDirAt κ S Sstar ρ x ∈ hyperboloidRefractorMap κ S Sstar ρ x := by
  have hne : (hyperboloidRefractorMap κ S Sstar ρ x).Nonempty := hρ.2 x hx
  simp [hyperboloidDirAt, hne, hne.some_mem]

theorem hyperboloidDirAt_mem_sstar {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx : x ∈ S) : hyperboloidDirAt κ S Sstar ρ x ∈ Sstar := (hyperboloidDirAt_mem hρ hx).1

/-- Uniqueness of `hyperboloidDirAt` at every nonsingular point `x ∈ S \ hyperboloidSingularSet`. -/
theorem hyperboloidDirAt_eq_of_mem {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {x m : UnitSphere n}
    (hx : x ∈ S \ hyperboloidSingularSet κ S Sstar ρ)
    (hm : m ∈ hyperboloidRefractorMap κ S Sstar ρ x) : hyperboloidDirAt κ S Sstar ρ x = m := by
  have hne : (hyperboloidRefractorMap κ S Sstar ρ x).Nonempty := ⟨m, hm⟩
  simp only [hyperboloidDirAt, hne, dite_true]
  by_contra hneq; exact hx.2 ⟨hx.1, hne.some, hne.some_mem, m, hm, hneq⟩

theorem hyperboloidDirAt_smul {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) (x : UnitSphere n) :
    hyperboloidDirAt κ S Sstar (fun y ↦ c * ρ y) x = hyperboloidDirAt κ S Sstar ρ x :=
  congrArg (fun s : Set (UnitSphere n) ↦
    @dite _ s.Nonempty (Classical.propDecidable _) (fun h ↦ h.some) (fun _ ↦ x))
    (hyperboloidRefractorMap_smul κ S Sstar ρ hc x)

/-- Fresnel reflection coefficient `r_Γ(x)` along the supporting direction at `x`. -/
def hyperboloidFresnelReflect {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x : UnitSphere n) : ℝ :=
  fresnelReflect κ σ α β ⟪(x : EuclideanSpace ℝ (Fin n)),
    (hyperboloidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ

section FresnelMap

variable {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ)

theorem hyperboloidFresnelReflect_def (x : UnitSphere n) :
    hyperboloidFresnelReflect κ σ α β S Sstar ρ x = fresnelReflect κ σ α β
      ⟪(x : EuclideanSpace ℝ (Fin n)),
        (hyperboloidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ := rfl

theorem hyperboloidFresnelReflect_smul {c : ℝ} (hc : 0 < c) (x : UnitSphere n) :
    hyperboloidFresnelReflect κ σ α β S Sstar (fun y ↦ c * ρ y) x =
      hyperboloidFresnelReflect κ σ α β S Sstar ρ x := by
  simp [hyperboloidFresnelReflect_def, hyperboloidDirAt_smul κ S Sstar ρ hc x]

/-- Fresnel transmission coefficient `t_Γ(x) = 1 - r_Γ(x)` along the supporting direction
at `x`. -/
def hyperboloidFresnelTransmit (x : UnitSphere n) : ℝ :=
  fresnelTransmit κ σ α β ⟪(x : EuclideanSpace ℝ (Fin n)),
    (hyperboloidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ

theorem hyperboloidFresnelTransmit_def (x : UnitSphere n) :
    hyperboloidFresnelTransmit κ σ α β S Sstar ρ x = fresnelTransmit κ σ α β
      ⟪(x : EuclideanSpace ℝ (Fin n)),
        (hyperboloidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ := rfl

/-- Energy conservation relation `hyperboloidFresnelTransmit = 1 - hyperboloidFresnelReflect`. -/
theorem hyperboloidFresnelTransmit_eq_one_sub (x : UnitSphere n) :
    hyperboloidFresnelTransmit κ σ α β S Sstar ρ x =
      1 - hyperboloidFresnelReflect κ σ α β S Sstar ρ x := fresnelTransmit_def _ _ _ _ _

/-- Evaluation of `hyperboloidFresnelTransmit` at a nonsingular point `x` in terms of any
supporting direction `m`. -/
theorem hyperboloidFresnelTransmit_eq_of_mem {x m : UnitSphere n}
    (hx : x ∈ S \ hyperboloidSingularSet κ S Sstar ρ)
    (hm : m ∈ hyperboloidRefractorMap κ S Sstar ρ x) :
    hyperboloidFresnelTransmit κ σ α β S Sstar ρ x = fresnelTransmit κ σ α β
      ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  rw [hyperboloidFresnelTransmit_def, hyperboloidDirAt_eq_of_mem hx hm]

theorem hyperboloidFresnelTransmit_smul {c : ℝ} (hc : 0 < c) (x : UnitSphere n) :
    hyperboloidFresnelTransmit κ σ α β S Sstar (fun y ↦ c * ρ y) x =
      hyperboloidFresnelTransmit κ σ α β S Sstar ρ x := by
  simp [hyperboloidFresnelTransmit_def, hyperboloidDirAt_smul κ S Sstar ρ hc x]

end FresnelMap

/-! ### Lipschitz Regularity, Singular Set Nullity, and Uniform Bounds -/

/-- Bounds on the focal parameter `b` of a supporting semi-hyperboloid from two-sided bounds on
`ρ` at the supporting point. -/
theorem supporting_b_bounds {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} {x₀ m : UnitSphere n} {b a₁ a₂ : ℝ} (hx₀ : x₀ ∈ S)
    (hm : m ∈ Sstar) (ha₁ : 0 < a₁) (hlo : a₁ ≤ ρ x₀) (hhi : ρ x₀ ≤ a₂)
    (hsupp : IsSupportingHyperboloid κ S ρ x₀ m b) : -a₁ * ε * κ ≤ b ∧ b ≤ a₂ * (1 - κ) := by
  rcases hsupp with ⟨_, hxeq, _⟩
  have hinner := hsep x₀ hx₀ m hm; rw [real_inner_comm] at hinner
  have hden := one_sub_mul_inner_pos_of_inv_add_le hκ hε hinner
  have hb_eq : b = ρ x₀ * (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
    rw [hxeq, hyperboloidRadius_def, div_mul_cancel₀ _ hden.ne']
  have hεk : 0 ≤ -ε * κ := by
    rw [show -ε * κ = ε * (-κ) by ring]; exact mul_nonneg hε.le (neg_nonneg.mpr hκ.le)
  have hρ_nn := le_trans ha₁.le hlo
  refine ⟨?_, hb_eq ▸ mul_le_mul hhi (one_sub_mul_inner_le hκ m x₀) hden.le (le_trans hρ_nn hhi)⟩
  calc -a₁ * ε * κ = a₁ * (-ε * κ) := by ring
    _ ≤ ρ x₀ * (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
        (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
        mul_le_mul hlo (one_sub_mul_inner_ge_neg_mul hκ hinner) hεk hρ_nn
    _ = b := hb_eq.symm

private lemma hyperboloidRefractor_sub_le {n : ℕ} {κ ε M : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ S, ρ x ≤ M) {x y : UnitSphere n} (hx : x ∈ S) (hy : y ∈ S) :
    ρ x - ρ y ≤ (M * (1 - κ) / (-ε ^ 2 * κ)) * dist x y := by
  obtain ⟨m, hm, b, hb, hxeq, hle⟩ := hρ.2 x hx
  have hix := hsep x hx m hm; have hiy := hsep y hy m hm; rw [real_inner_comm] at hix hiy
  have hdx := one_sub_mul_inner_pos_of_inv_add_le hκ hε hix
  have hdy := one_sub_mul_inner_pos_of_inv_add_le hκ hε hiy
  have hb_le : b ≤ M * (1 - κ) := by
    have hb_eq : b = ρ x * (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
        (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
      rw [hxeq, hyperboloidRadius_def, div_mul_cancel₀ _ hdx.ne']
    exact hb_eq ▸ mul_le_mul (hM x hx) (one_sub_mul_inner_le hκ m x) hdx.le hM0
  have hident : hyperboloidRadius κ m b x - hyperboloidRadius κ m b y =
      b * κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
        (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))⟫_ℝ /
        ((1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) *
          (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫_ℝ)) := by
    rw [hyperboloidRadius_def, hyperboloidRadius_def, div_sub_div _ _ hdx.ne' hdy.ne',
      inner_sub_right]
    congr 1; ring
  have hεk : 0 < -ε * κ := by
    rw [show -ε * κ = ε * (-κ) by ring]; exact mul_pos hε (neg_pos.mpr hκ)
  have hcs : |⟪(m : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))⟫_ℝ| ≤ dist x y := by
    have h := abs_real_inner_le_norm (m : EuclideanSpace ℝ (Fin n))
      ((x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n)))
    rwa [norm_eq_of_mem_sphere, one_mul, ← dist_eq_norm, ← Subtype.dist_eq] at h
  have hnum : b * κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤
      M * (1 - κ) * (-κ) * dist x y := by
    calc b * κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
          (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))⟫_ℝ
        ≤ |b * κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
            (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))⟫_ℝ| := le_abs_self _
      _ = b * (-κ) * |⟪(m : EuclideanSpace ℝ (Fin n)),
            (x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_neg hκ]
      _ ≤ M * (1 - κ) * (-κ) * dist x y :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb_le (neg_nonneg.mpr hκ.le)) hcs
            (abs_nonneg _) (mul_nonneg (mul_nonneg hM0 (by linarith)) (neg_nonneg.mpr hκ.le))
  have hquot : hyperboloidRadius κ m b x - hyperboloidRadius κ m b y ≤
      (M * (1 - κ) / (-ε ^ 2 * κ)) * dist x y := by
    rw [show (M * (1 - κ) / (-ε ^ 2 * κ)) * dist x y =
      (M * (1 - κ) * (-κ) * dist x y) / ((-ε * κ) * (-ε * κ)) by field_simp [hε.ne', hκ.ne]]
    rw [hident, div_le_div_iff₀ (mul_pos hdx hdy) (mul_pos hεk hεk)]
    exact (mul_le_mul_of_nonneg_right hnum (mul_pos hεk hεk).le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (one_sub_mul_inner_ge_neg_mul hκ hix)
        (one_sub_mul_inner_ge_neg_mul hκ hiy) hεk.le hdx.le)
        (mul_nonneg (mul_nonneg (mul_nonneg hM0 (by linarith)) (by linarith)) dist_nonneg))
  exact (show ρ x - ρ y ≤ hyperboloidRadius κ m b x - hyperboloidRadius κ m b y by
    rw [hxeq]; exact sub_le_sub_left (hle y hy) _).trans hquot

/-- Explicit global Lipschitz bound on `S` for a bounded hyperboloid refractor. -/
theorem lipschitzOnWith_of_isHyperboloidRefractor_bound {n : ℕ} {κ ε M : ℝ}
    (hκ : κ < 0) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ S, ρ x ≤ M) :
    LipschitzOnWith (Real.toNNReal (M * (1 - κ) / (-ε ^ 2 * κ))) ρ S := by
  refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
  have h1 := hyperboloidRefractor_sub_le hκ hε hsep hρ hM0 hM hx hy
  have h2 := hyperboloidRefractor_sub_le hκ hε hsep hρ hM0 hM hy hx
  rw [dist_comm] at h2; rw [Real.dist_eq, abs_le]; exact ⟨by linarith, h1⟩

/-- Any hyperboloid refractor on a compact domain `S` satisfying the separation condition is
globally Lipschitz continuous on `S`. -/
theorem lipschitzOnWith_of_isHyperboloidRefractor {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    ∃ L : ℝ≥0, LipschitzOnWith L ρ S := by
  by_cases hSne : S.Nonempty
  · obtain ⟨x₀, hx₀, hx₀_max⟩ := hS.exists_isMaxOn hSne hρ.1
    exact ⟨_, lipschitzOnWith_of_isHyperboloidRefractor_bound hκ hε hsep hρ
      (hρ.pos hκ hε hsep hx₀).le fun x hx ↦ hx₀_max hx⟩
  · rw [not_nonempty_iff_eq_empty] at hSne; subst hSne
    exact ⟨_, LipschitzOnWith.of_dist_le' (K := 0) fun _ hx ↦ False.elim hx⟩

/-- Rademacher a.e. differentiability (Lemma `\label{lem3.1}`): the 1-homogeneous radial
extension `radialHomog ρ` of a hyperboloid refractor on compact `S` is Fréchet differentiable
Lebesgue-almost everywhere on the open cone over `interior S`. -/
theorem ae_differentiableAt_radialHomog_of_isHyperboloidRefractor {n : ℕ} {κ ε : ℝ}
    (hκ : κ < 0) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z ∈ {z : EuclideanSpace ℝ (Fin n) | ∃ hz : z ≠ 0,
        (⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩ : UnitSphere n) ∈ interior S} →
      DifferentiableAt ℝ (radialHomog ρ) z := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨L, hLip⟩ := lipschitzOnWith_of_isHyperboloidRefractor hκ hε hS hsep hρ
  have hLip_int : LipschitzOnWith L ρ (interior S) := hLip.mono interior_subset
  let V : ℕ → Set E :=
    fun k ↦ Set.Ioo (1 / ((k : ℝ) + 1)) ((k : ℝ) + 2) • (Subtype.val '' interior S)
  have hV_open : ∀ k : ℕ, IsOpen (V k) := fun k ↦
    isOpen_Ioo.smul_sphere one_ne_zero
      (by simp only [Set.mem_Ioo, not_and_or, not_lt]; left; positivity) isOpen_interior
  have hae_shell : ∀ k : ℕ, ∀ᵐ z ∂(volume : Measure E), z ∈ V k →
      DifferentiableAt ℝ (radialHomog ρ) z := by
    intro k
    obtain ⟨K', hK'⟩ := lipschitzOnWith_radialHomog_shell hLip_int
      (a := 1 / ((k : ℝ) + 1)) (b := (k : ℝ) + 2) (by positivity)
    filter_upwards [hK'.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hzV
    exact (hz hzV).differentiableAt ((hV_open k).mem_nhds hzV)
  filter_upwards [ae_all_iff.mpr hae_shell] with z hz ⟨hz0, hx_int⟩
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ‖z‖⁻¹
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt ‖z‖
  let k : ℕ := max k₁ k₂
  have hk_lo : 1 / ((k : ℝ) + 1) < ‖z‖ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hgt : ‖z‖⁻¹ < (k : ℝ) + 1 :=
      lt_of_lt_of_le hk₁ (by exact_mod_cast le_trans (le_max_left k₁ k₂) (Nat.le_succ k))
    rw [div_lt_iff₀ hk_pos]
    calc
      1 = ‖z‖ * ‖z‖⁻¹ := (mul_inv_cancel₀ hnorm_pos.ne').symm
      _ < ‖z‖ * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hgt hnorm_pos
  have hk_hi : ‖z‖ < (k : ℝ) + 2 := by
    have hle : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
    linarith
  let x : UnitSphere n := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne'])⟩
  have hx_eq : ‖z‖ • (x : E) = z := by
    change ‖z‖ • (‖z‖⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  exact hz k ⟨‖z‖, ⟨hk_lo, hk_hi⟩, (x : E), ⟨x, hx_int, rfl⟩, hx_eq⟩

/-- If `Ω` is open in `UnitSphere n` and its frontier has spherical measure zero, then
`closure Ω \ interior (closure Ω)` has spherical measure zero. -/
theorem measure_diff_interior_closure_eq_zero_of_frontier_eq_zero {n : ℕ}
    {Ω : Set (UnitSphere n)} (hΩ : IsOpen Ω) (hfr : sphereMeasure n (frontier Ω) = 0) :
    sphereMeasure n (closure Ω \ interior (closure Ω)) = 0 := by
  have hsub : closure Ω \ interior (closure Ω) ⊆ frontier Ω := fun x hx ↦ ⟨hx.1, by
    rw [hΩ.interior_eq]; exact fun hxΩ ↦ hx.2 (interior_maximal subset_closure hΩ hxΩ)⟩
  exact measure_mono_null hsub hfr

/-- At any interior singular point `x ∈ interior S ∩ hyperboloidSingularSet κ S Sstar ρ`
(admitting two distinct supporting semi-hyperboloids), the 1-homogeneous radial extension
`radialHomog ρ` is not Fréchet differentiable at `x`. -/
theorem not_differentiableAt_radialHomog_of_mem_hyperboloidSingularSet {n : ℕ} {κ ε : ℝ}
    (hκ : κ < -1) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hsep : ∀ y ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(y : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} {x : UnitSphere n} (hx_int : x ∈ interior S)
    (hx : x ∈ hyperboloidSingularSet κ S Sstar ρ) :
    ¬ DifferentiableAt ℝ (radialHomog ρ) (x : EuclideanSpace ℝ (Fin n)) := by
  intro hdiff
  obtain ⟨hxS, m₁, hm₁, m₂, hm₂, hm_ne⟩ := hx
  obtain ⟨b₁, hb₁, h₁eq, h₁le⟩ := hm₁.2
  obtain ⟨b₂, hb₂, h₂eq, h₂le⟩ := hm₂.2
  have hρx_pos : 0 < ρ x :=
    h₁eq ▸ hyperboloidRadius_pos (by linarith) hε hb₁ (hsep x hxS m₁ hm₁.1)
  have hdiff_inv : DifferentiableAt ℝ (radialHomog (fun y ↦ (ρ y)⁻¹))
      (x : EuclideanSpace ℝ (Fin n)) := by
    have hval : radialHomog ρ (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
      rw [radialHomog_coe]; exact hρx_pos.ne'
    have hq_diff : DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 * (radialHomog ρ z)⁻¹)
        (x : EuclideanSpace ℝ (Fin n)) :=
      (hasStrictFDerivAt_norm_sq (x : EuclideanSpace ℝ (Fin n))).differentiableAt.mul
        ((differentiableAt_inv hval).comp (x : EuclideanSpace ℝ (Fin n)) hdiff)
    refine hq_diff.congr_of_eventuallyEq ?_
    have hne0 : ∀ᶠ z in 𝓝 (x : EuclideanSpace ℝ (Fin n)), z ≠ 0 :=
      isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere x)
    have hne_val : ∀ᶠ z in 𝓝 (x : EuclideanSpace ℝ (Fin n)), radialHomog ρ z ≠ 0 :=
      hdiff.continuousAt.eventually_ne hval
    filter_upwards [hne0, hne_val] with z hz hfz
    rw [radialHomog_of_ne_zero ρ hz] at hfz
    rw [radialHomog_of_ne_zero (fun y ↦ (ρ y)⁻¹) hz, radialHomog_of_ne_zero ρ hz]
    have hρz : ρ ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩ ≠ 0 := right_ne_zero_of_mul hfz
    have hnormz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp [hρz, hnormz]
  have hden : ∀ m ∈ Sstar, ∀ y ∈ interior S, 0 < 1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
      (y : EuclideanSpace ℝ (Fin n))⟫_ℝ := fun m hm y hy ↦ by
    have hsep' := hsep y (interior_subset hy) m hm; rw [real_inner_comm] at hsep'
    exact one_sub_mul_inner_pos_of_inv_add_le (by linarith) hε hsep'
  exact hm_ne (unique_supporting_hyperboloid_of_differentiableAt hκ isOpen_interior hx_int
    hdiff_inv hb₁ hb₂ (hden m₁ hm₁.1) (hden m₂ hm₂.1) h₁eq h₂eq
    (fun y hy ↦ h₁le y (interior_subset hy)) (fun y hy ↦ h₂le y (interior_subset hy))).1

/-- Rademacher nullity of the singular set of a hyperboloid refractor on a compact domain `S`
whose boundary layer `S \ interior S` is `sphereMeasure n`-null. -/
theorem sphereMeasure_hyperboloidSingularSet_eq_zero {n : ℕ} {κ ε : ℝ} (hκ : κ < -1) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hS_null : sphereMeasure n (S \ interior S) = 0) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    sphereMeasure n (hyperboloidSingularSet κ S Sstar ρ) = 0 := by
  by_cases hSne : S.Nonempty
  · obtain ⟨L, hLip⟩ := lipschitzOnWith_of_isHyperboloidRefractor (by linarith) hε hS hsep hρ
    obtain ⟨x_min, hx_min, hmin⟩ := hS.exists_isMinOn hSne hρ.1
    have ha₁_pos : 0 < ρ x_min := hρ.pos (by linarith) hε hsep hx_min
    have hLip_inv : LipschitzOnWith (Real.toNNReal ((L : ℝ) / (ρ x_min) ^ 2))
        (fun x ↦ (ρ x)⁻¹) (interior S) := by
      refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
      have hxS : x ∈ S := interior_subset hx; have hyS : y ∈ S := interior_subset hy
      have hρx := lt_of_lt_of_le ha₁_pos (hmin hxS); have hρy := lt_of_lt_of_le ha₁_pos (hmin hyS)
      rw [Real.dist_eq, show (ρ x)⁻¹ - (ρ y)⁻¹ = (ρ y - ρ x) / (ρ x * ρ y) by
        field_simp [hρx.ne', hρy.ne'], abs_div, abs_of_pos (mul_pos hρx hρy)]
      have hnum : |ρ y - ρ x| ≤ (L : ℝ) * dist x y := by
        simpa [Real.dist_eq, abs_sub_comm] using hLip.dist_le_mul x hxS y hyS
      have hden : (ρ x_min) ^ 2 ≤ ρ x * ρ y :=
        sq (ρ x_min) ▸ mul_le_mul (hmin hxS) (hmin hyS) ha₁_pos.le hρx.le
      exact (div_le_div₀ (mul_nonneg L.2 dist_nonneg) hnum (pow_pos ha₁_pos 2) hden).trans_eq
        (div_mul_eq_mul_div (L : ℝ) (ρ x_min ^ 2) (dist x y)).symm
    have hae := ae_differentiableAt_radialHomog (isOpen_interior : IsOpen (interior S)) hLip_inv
    let N : Set (UnitSphere n) := {x ∈ interior S | ¬ DifferentiableAt ℝ
      (radialHomog (fun y ↦ (ρ y)⁻¹)) (x : EuclideanSpace ℝ (Fin n))}
    have hN_null : sphereMeasure n N = 0 := by
      rw [ae_iff] at hae; convert hae using 2; ext x; simp [N, not_imp]
    have hsub : hyperboloidSingularSet κ S Sstar ρ ⊆ (S \ interior S) ∪ N := by
      intro x hx; by_cases hx_int : x ∈ interior S
      · right; refine ⟨hx_int, fun hdiff ↦ ?_⟩
        obtain ⟨_, m₁, hm₁, m₂, hm₂, hm_ne⟩ := hx
        obtain ⟨b₁, hb₁, h₁eq, h₁le⟩ := hm₁.2; obtain ⟨b₂, hb₂, h₂eq, h₂le⟩ := hm₂.2
        have hden : ∀ m ∈ Sstar, ∀ y ∈ interior S, 0 < 1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
            (y : EuclideanSpace ℝ (Fin n))⟫_ℝ := fun m hm y hy ↦ by
          have hsep' := hsep y (interior_subset hy) m hm; rw [real_inner_comm] at hsep'
          exact one_sub_mul_inner_pos_of_inv_add_le (by linarith) hε hsep'
        exact hm_ne (unique_supporting_hyperboloid_of_differentiableAt hκ isOpen_interior hx_int
          hdiff hb₁ hb₂ (hden m₁ hm₁.1) (hden m₂ hm₂.1) h₁eq h₂eq
          (fun y hy ↦ h₁le y (interior_subset hy)) (fun y hy ↦ h₂le y (interior_subset hy))).1
      · exact Or.inl ⟨hx.1, hx_int⟩
    exact measure_mono_null hsub (measure_union_null hS_null hN_null)
  · rw [not_nonempty_iff_eq_empty] at hSne; subst hSne
    exact measure_mono_null (hyperboloidSingularSet_subset κ ∅ Sstar ρ) (by simp)

/-- Rademacher nullity of the dual singular set of a hyperboloid refractor on a compact domain `S`
and closed target `Sstar` whose boundary layer `Sstar \ interior Sstar` is `sphereMeasure n`-null.
-/
theorem sphereMeasure_hyperboloidDualSingularSet_eq_zero {n : ℕ} {κ ε : ℝ} (hκ : κ < -1)
    (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hSstar_null : sphereMeasure n (Sstar \ interior Sstar) = 0)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    sphereMeasure n (hyperboloidDualSingularSet κ S Sstar ρ) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  by_cases hSne : S.Nonempty
  · obtain ⟨x_max, hx_max, hmax⟩ := hS.exists_isMaxOn hSne hρ.1
    let M : ℝ := ρ x_max
    have hM_pos : 0 < M := hρ.pos (by linarith) hε hsep hx_max
    let bStar : UnitSphere n → ℝ :=
      fun m ↦ sInf ((fun x ↦ ρ x * (1 - κ * ⟪(m : E), (x : E)⟫_ℝ)) '' S)
    have hden_pos : ∀ x ∈ S, ∀ m ∈ Sstar, 0 < 1 - κ * ⟪(m : E), (x : E)⟫_ℝ := fun x hx m hm ↦ by
      have h := hsep x hx m hm; rw [real_inner_comm] at h
      exact one_sub_mul_inner_pos_of_inv_add_le (by linarith) hε h
    have hbdd : ∀ m ∈ Sstar, BddBelow ((fun x ↦ ρ x * (1 - κ * ⟪(m : E), (x : E)⟫_ℝ)) '' S) := by
      intro m hm; refine ⟨0, ?_⟩; rintro _ ⟨x, hx, rfl⟩
      exact mul_nonneg (hρ.pos (by linarith) hε hsep hx).le (hden_pos x hx m hm).le
    have hbStar_le : ∀ x ∈ S, ∀ m' ∈ Sstar,
        bStar m' ≤ (1 - κ * ⟪(x : E), (m' : E)⟫_ℝ) / (ρ x)⁻¹ := fun x hx m' hm' ↦ by
      rw [div_inv_eq_mul, mul_comm, real_inner_comm]; exact csInf_le (hbdd m' hm') ⟨x, hx, rfl⟩
    have hbStar_eq : ∀ x ∈ S, ∀ m ∈ hyperboloidRefractorMap κ S Sstar ρ x,
        bStar m = (1 - κ * ⟪(x : E), (m : E)⟫_ℝ) / (ρ x)⁻¹ := fun x hx m hm ↦ by
      obtain ⟨hmS, b, _, hxeq, hle⟩ := hm
      have hb_eq : b = ρ x * (1 - κ * ⟪(m : E), (x : E)⟫_ℝ) := by
        rw [hxeq, hyperboloidRadius_def, div_mul_cancel₀ _ (hden_pos x hx m hmS).ne']
      have hglb : b = bStar m := le_antisymm (le_csInf (hSne.image _) (by
          rintro _ ⟨y, hy, rfl⟩; have hby := hle y hy
          rw [hyperboloidRadius_def, div_le_iff₀ (hden_pos y hy m hmS)] at hby; exact hby))
        (hb_eq ▸ csInf_le (hbdd m hmS) ⟨x, hx, rfl⟩)
      rw [← hglb, hb_eq, div_inv_eq_mul, mul_comm, real_inner_comm]
    have hLip_bStar : LipschitzOnWith (Real.toNNReal (M * |κ|)) bStar (interior Sstar) := by
      refine LipschitzOnWith.of_dist_le' fun m₁ hm₁ m₂ hm₂ ↦ ?_
      have hsub_le : ∀ u ∈ interior Sstar, ∀ v ∈ interior Sstar,
          bStar u - bStar v ≤ (M * |κ|) * dist u v := fun u hu v hv ↦ by
        have hle_bStar : bStar u - (M * |κ|) * dist u v ≤ bStar v := by
          refine le_csInf (hSne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          have hid : ρ x * (1 - κ * ⟪(u : E), (x : E)⟫_ℝ) -
              ρ x * (1 - κ * ⟪(v : E), (x : E)⟫_ℝ) =
              ρ x * (-κ) * ⟪(u : E) - (v : E), (x : E)⟫_ℝ := by rw [inner_sub_left]; ring
          have hcs : |⟪(u : E) - (v : E), (x : E)⟫_ℝ| ≤ dist u v := by
            have h := abs_real_inner_le_norm ((u : E) - (v : E)) (x : E)
            rwa [norm_eq_of_mem_sphere x, mul_one, ← dist_eq_norm, ← Subtype.dist_eq] at h
          have hdiff : ρ x * (1 - κ * ⟪(u : E), (x : E)⟫_ℝ) -
              ρ x * (1 - κ * ⟪(v : E), (x : E)⟫_ℝ) ≤ (M * |κ|) * dist u v := calc
            _ = ρ x * (-κ) * ⟪(u : E) - (v : E), (x : E)⟫_ℝ := hid
            _ ≤ |ρ x * (-κ) * ⟪(u : E) - (v : E), (x : E)⟫_ℝ| := le_abs_self _
            _ = ρ x * |κ| * |⟪(u : E) - (v : E), (x : E)⟫_ℝ| := by
                rw [abs_mul, abs_mul, abs_of_pos (hρ.pos (by linarith) hε hsep hx), abs_neg]
            _ ≤ M * |κ| * dist u v := mul_le_mul (mul_le_mul_of_nonneg_right (hmax hx)
                (abs_nonneg κ)) hcs (abs_nonneg _) (mul_nonneg hM_pos.le (abs_nonneg κ))
          have hle_u := csInf_le (hbdd u (interior_subset hu)) ⟨x, hx, rfl⟩
          linarith
        linarith
      have h1 := hsub_le m₁ hm₁ m₂ hm₂; have h2 := hsub_le m₂ hm₂ m₁ hm₁
      rw [dist_comm] at h2; rw [Real.dist_eq, abs_le]; exact ⟨by linarith, h1⟩
    have hae := ae_differentiableAt_radialHomog (isOpen_interior : IsOpen (interior Sstar))
      hLip_bStar
    let N : Set (UnitSphere n) :=
      {m ∈ interior Sstar | ¬ DifferentiableAt ℝ (radialHomog bStar) (m : E)}
    have hN_null : sphereMeasure n N = 0 := by
      rw [ae_iff] at hae; convert hae using 2; ext m; simp [N, not_imp]
    have hfr_null : sphereMeasure n (frontier Sstar) = 0 := by rwa [hSstar.frontier_eq]
    have hsub : hyperboloidDualSingularSet κ S Sstar ρ ⊆ frontier Sstar ∪ N := by
      intro m hm; by_cases hm_int : m ∈ interior Sstar
      · right; refine ⟨hm_int, fun hdiff ↦ ?_⟩
        obtain ⟨hmS, x₁, hx₁, x₂, hx₂, hx_ne, hm₁, hm₂⟩ := hm
        have hκ_lt_inv : κ < 1 / κ := by
          have hsq : 1 < κ ^ 2 := by nlinarith
          have hdiv : 0 < (1 - κ ^ 2) / κ := div_pos_of_neg_of_neg (by linarith) (by linarith)
          have hid : 1 / κ - κ = (1 - κ ^ 2) / κ := by field_simp [(by linarith : κ ≠ 0)]
          linarith
        have hge : ∀ x ∈ S, κ ≤ ⟪(m : E), (x : E)⟫_ℝ := fun x hx ↦ by
          rw [real_inner_comm]; linarith [hsep x hx m hmS]
        exact hx_ne (unique_supporting_of_differentiableAt_radialHomog (by linarith) (by linarith)
          isOpen_interior hm_int hdiff (inv_pos.mpr (hρ.pos (by linarith) hε hsep hx₁))
          (inv_pos.mpr (hρ.pos (by linarith) hε hsep hx₂)) (hge x₁ hx₁) (hge x₂ hx₂)
          (hbStar_eq x₁ hx₁ m hm₁) (hbStar_eq x₂ hx₂ m hm₂)
          (Or.inl fun m' hm' ↦ ⟨hbStar_le x₁ hx₁ m' (interior_subset hm'),
            hbStar_le x₂ hx₂ m' (interior_subset hm')⟩)).1
      · exact Or.inl ((mem_frontier_iff_notMem_interior hm.1).mpr hm_int)
    exact measure_mono_null hsub (measure_union_null hfr_null hN_null)
  · rw [not_nonempty_iff_eq_empty] at hSne; subst hSne
    simp [hyperboloidDualSingularSet]

/-- Uniform upper bound `(1 - κ) / (-ε * κ)` on a hyperboloid refractor normalized by
`sInf (ρ '' S) = 1`. -/
theorem sup_le_of_isHyperboloidRefractor {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSne : S.Nonempty)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) (hinf : sInf (ρ '' S) = 1) :
    ∀ x ∈ S, ρ x ≤ (1 - κ) / (-ε * κ) := by
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hS.exists_isMaxOn hSne hρ.1
  obtain ⟨m₀, hm₀, b₀, hb₀, hxeq, hle⟩ := hρ.2 x₀ hx₀
  have h1κ_pos : 0 < 1 - κ := by linarith
  have hle_csInf : b₀ / (1 - κ) ≤ 1 := by
    conv_rhs => rw [← hinf]
    refine le_csInf (hSne.image ρ) ?_; rintro _ ⟨x, hx, rfl⟩
    have hix := hsep x hx m₀ hm₀; rw [real_inner_comm] at hix
    exact (div_le_div_of_nonneg_left hb₀.le (one_sub_mul_inner_pos_of_inv_add_le hκ hε hix)
      (one_sub_mul_inner_le hκ m₀ x)).trans (hle x hx)
  have hix₀ := hsep x₀ hx₀ m₀ hm₀; rw [real_inner_comm] at hix₀
  have hεk_pos : 0 < -ε * κ := by
    rw [show -ε * κ = ε * (-κ) by ring]; exact mul_pos hε (neg_pos.mpr hκ)
  have hx₀_le : ρ x₀ ≤ (1 - κ) / (-ε * κ) := by
    rw [hxeq, hyperboloidRadius_def]
    exact div_le_div₀ h1κ_pos.le ((div_le_one h1κ_pos).mp hle_csInf) hεk_pos
      (one_sub_mul_inner_ge_neg_mul hκ hix₀)
  exact fun x hx ↦ (hx₀_max hx).trans hx₀_le

/-- Supremum upper bound `sSup (ρ '' S) ≤ (1 - κ) / (-ε * κ)` for a normalized hyperboloid
refractor. -/
theorem sSup_le_of_isHyperboloidRefractor {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSne : S.Nonempty)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) (hinf : sInf (ρ '' S) = 1) :
    sSup (ρ '' S) ≤ (1 - κ) / (-ε * κ) := by
  refine csSup_le (hSne.image ρ) ?_; rintro _ ⟨x, hx, rfl⟩
  exact sup_le_of_isHyperboloidRefractor hκ hε hS hSne hsep hρ hinf x hx

end Papers.arxiv_2603_11092
