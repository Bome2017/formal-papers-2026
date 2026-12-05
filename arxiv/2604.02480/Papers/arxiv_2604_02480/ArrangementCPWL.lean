module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Geometry.Convex.PolyhedralFan.Basic
public import PaperLib.Topology.PL.Algebra
public import Papers.arxiv_2604_02480.IndepSupportSpace

import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Arrangement-Compatible CPWL Spaces, Simplicial Uniqueness, and Indicator Spanning

Formalization of Section 3.2 (`lines 229–270`)
of Pragnya Das, *Piecewise Linear Functions and Neural Network Expressivity via Discriminantal
Arrangements* (`arXiv:2604.02480`), defining arrangement-compatible and fan-compatible continuous
piecewise linear (CPWL) function spaces $\mathcal{V}_A$ via `TauCeti.IsPiecewiseAffineOn`,
proving uniqueness of affine extensions on simplicial cones, and proving that `n + 1` affinely
independent indicator vectors in a cone affinely span $\mathbb{R}^n$.

## Main declarations

- **Arrangement- and fan-compatible CPWL spaces ($\mathcal{V}_A$)**:
  - `Papers.arxiv_2604_02480.IsArrangementCompatible`,
    `Papers.arxiv_2604_02480.isArrangementCompatible_def`,
    `Papers.arxiv_2604_02480.isArrangementCompatible_iff`,
    `Papers.arxiv_2604_02480.IsArrangementCompatible.continuous`,
    `Papers.arxiv_2604_02480.IsArrangementCompatible.eqOn_closure`,
    `Papers.arxiv_2604_02480.IsArrangementCompatible.continuousAffineMap`,
    `Papers.arxiv_2604_02480.IsArrangementCompatible.const`,
    `Papers.arxiv_2604_02480.IsArrangementCompatible.add`,
    `Papers.arxiv_2604_02480.IsArrangementCompatible.smul`,
    `Papers.arxiv_2604_02480.arrangementCPWLSubmodule`,
    `Papers.arxiv_2604_02480.mem_arrangementCPWLSubmodule_iff`.
  - `Papers.arxiv_2604_02480.IsFanCompatible`,
    `Papers.arxiv_2604_02480.isFanCompatible_def`,
    `Papers.arxiv_2604_02480.isFanCompatible_iff`,
    `Papers.arxiv_2604_02480.fanCPWLSubmodule`,
    `Papers.arxiv_2604_02480.mem_fanCPWLSubmodule_iff`.
- **Simplicial uniqueness and indicator spanning**:
  - `Papers.arxiv_2604_02480.eqOn_affineSpan_of_continuousAffineMap_eqOn`,
    `Papers.arxiv_2604_02480.eq_of_affine_eqOn_affineSpan_eq_top`,
    `Papers.arxiv_2604_02480.simplicialCone_affineSpan_eq_top`,
    `Papers.arxiv_2604_02480.eqOn_of_affine_eqOn_simplicialCone`.
  - `Papers.arxiv_2604_02480.coneIndicatorSet`,
    `Papers.arxiv_2604_02480.coneIndicatorSet_def`,
    `Papers.arxiv_2604_02480.mem_coneIndicatorSet_iff`,
    `Papers.arxiv_2604_02480.affineSpan_eq_top_of_affineIndependent_fin`,
    `Papers.arxiv_2604_02480.affineSpan_coneIndicatorSet_eq_top`.

## Source correspondence

In `main.tex`:

- Section 3.2 (`lines 230–244`): `IsArrangementCompatible`, `arrangementCPWLSubmodule`,
  `IsFanCompatible`, `fanCPWLSubmodule`.
- Section 3.2 (`lines 245–255`):
  `eq_of_affine_eqOn_affineSpan_eq_top`, `simplicialCone_affineSpan_eq_top`,
  `eqOn_of_affine_eqOn_simplicialCone`.
- Section 3.2 (`lines 259–269`): `coneIndicatorSet`,
  `affineSpan_eq_top_of_affineIndependent_fin`, `affineSpan_coneIndicatorSet_eq_top`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Arrangement- and Fan-Compatible CPWL Function Spaces -/

section CompatibleCPWL

/-- A function `f : (Fin n → ℝ) → ℝ` is compatible with a hyperplane arrangement `A` if it is
globally piecewise affine (`TauCeti.IsPiecewiseAffineOn f Set.univ`, hence continuous piecewise
linear) and agrees with a continuous affine map on every full-dimensional face of `A`. -/
def IsArrangementCompatible {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsPiecewiseAffineOn f Set.univ ∧
    ∀ F : HyperplaneArrangement.FaceOfDim A n,
      ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ, Set.EqOn f g F.1.1

lemma isArrangementCompatible_def {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsArrangementCompatible A f ↔
      TauCeti.IsPiecewiseAffineOn f Set.univ ∧
        ∀ F : HyperplaneArrangement.FaceOfDim A n,
          ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ, Set.EqOn f g F.1.1 :=
  Iff.rfl

@[simp, grind =]
lemma isArrangementCompatible_iff {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsArrangementCompatible A f ↔
      TauCeti.IsPiecewiseAffineOn f Set.univ ∧
        ∀ F : HyperplaneArrangement.FaceOfDim A n,
          ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ, Set.EqOn f g F.1.1 :=
  Iff.rfl

/-- Every arrangement-compatible function is continuous on `Fin n → ℝ`. -/
theorem IsArrangementCompatible.continuous {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsArrangementCompatible A f) : Continuous f :=
  continuousOn_univ.mp hf.1.continuousOn

/-- An arrangement-compatible function agrees with the same continuous affine map on the closure
of each full-dimensional face. -/
theorem IsArrangementCompatible.eqOn_closure {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsArrangementCompatible A f) (F : HyperplaneArrangement.FaceOfDim A n) :
    ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ, Set.EqOn f g (closure F.1.1) := by
  obtain ⟨g, hg⟩ := hf.2 F
  exact ⟨g, hg.closure hf.continuous g.continuous⟩

/-- Every continuous affine map is compatible with any hyperplane arrangement. -/
theorem IsArrangementCompatible.continuousAffineMap {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (g : (Fin n → ℝ) →ᴬ[ℝ] ℝ) :
    IsArrangementCompatible A g :=
  ⟨TauCeti.isPiecewiseAffineOn_continuousAffineMap g Set.univ, fun _ ↦ ⟨g, fun _ _ ↦ rfl⟩⟩

/-- Constant functions are compatible with any hyperplane arrangement. -/
theorem IsArrangementCompatible.const {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (c : ℝ) :
    IsArrangementCompatible A (fun _ ↦ c) :=
  IsArrangementCompatible.continuousAffineMap A (ContinuousAffineMap.const ℝ (Fin n → ℝ) c)

/-- Pointwise sum preserves arrangement compatibility. -/
theorem IsArrangementCompatible.add {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (hf₁ : IsArrangementCompatible A f₁) (hf₂ : IsArrangementCompatible A f₂) :
    IsArrangementCompatible A (f₁ + f₂) := by
  refine ⟨hf₁.1.add hf₂.1, fun F ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := hf₁.2 F
  obtain ⟨g₂, hg₂⟩ := hf₂.2 F
  refine ⟨g₁ + g₂, fun x hx ↦ ?_⟩
  simp only [Pi.add_apply, ContinuousAffineMap.add_apply, hg₁ hx, hg₂ hx]

/-- Pointwise scalar multiplication preserves arrangement compatibility. -/
theorem IsArrangementCompatible.smul {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : IsArrangementCompatible A f) :
    IsArrangementCompatible A (c • f) := by
  refine ⟨hf.1.const_smul c, fun F ↦ ?_⟩
  obtain ⟨g, hg⟩ := hf.2 F
  refine ⟨c • g, fun x hx ↦ ?_⟩
  simp only [Pi.smul_apply, ContinuousAffineMap.coe_smul, hg hx]

/-- The `ℝ`-submodule `\mathcal{V}_A` of all CPWL functions compatible with the hyperplane
arrangement `A`. -/
def arrangementCPWLSubmodule {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Submodule ℝ ((Fin n → ℝ) → ℝ) where
  carrier := {f | IsArrangementCompatible A f}
  zero_mem' := IsArrangementCompatible.const A 0
  add_mem' hf₁ hf₂ := hf₁.add hf₂
  smul_mem' c _ hf := hf.smul c

@[simp, grind =]
lemma mem_arrangementCPWLSubmodule_iff {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (f : (Fin n → ℝ) → ℝ) :
    f ∈ arrangementCPWLSubmodule A ↔ IsArrangementCompatible A f :=
  Iff.rfl

/-- A function `f : (Fin n → ℝ) → ℝ` is compatible with a polyhedral fan `Δ` if it is globally
piecewise affine and agrees with a continuous affine map on every full-dimensional cone of `Δ`. -/
def IsFanCompatible {n : ℕ} (Δ : Convex.PolyhedralFan (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsPiecewiseAffineOn f Set.univ ∧
    ∀ σ ∈ Δ.cones, HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n →
      ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ, Set.EqOn f g (σ : Set (Fin n → ℝ))

lemma isFanCompatible_def {n : ℕ} (Δ : Convex.PolyhedralFan (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    IsFanCompatible Δ f ↔
      TauCeti.IsPiecewiseAffineOn f Set.univ ∧
        ∀ σ ∈ Δ.cones, HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n →
          ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ, Set.EqOn f g (σ : Set (Fin n → ℝ)) :=
  Iff.rfl

@[simp, grind =]
lemma isFanCompatible_iff {n : ℕ} (Δ : Convex.PolyhedralFan (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    IsFanCompatible Δ f ↔
      TauCeti.IsPiecewiseAffineOn f Set.univ ∧
        ∀ σ ∈ Δ.cones, HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n →
          ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ, Set.EqOn f g (σ : Set (Fin n → ℝ)) :=
  Iff.rfl

/-- The `ℝ`-submodule of CPWL functions compatible with a polyhedral fan `Δ`. -/
def fanCPWLSubmodule {n : ℕ} (Δ : Convex.PolyhedralFan (Fin n → ℝ)) :
    Submodule ℝ ((Fin n → ℝ) → ℝ) where
  carrier := {f | IsFanCompatible Δ f}
  zero_mem' := ⟨TauCeti.isPiecewiseAffineOn_zero Set.univ, fun _ _ _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine ⟨hf₁.1.add hf₂.1, fun σ hσ hdim ↦ ?_⟩
    obtain ⟨g₁, hg₁⟩ := hf₁.2 σ hσ hdim
    obtain ⟨g₂, hg₂⟩ := hf₂.2 σ hσ hdim
    exact ⟨g₁ + g₂, fun x hx ↦ by
      simp only [Pi.add_apply, ContinuousAffineMap.add_apply, hg₁ hx, hg₂ hx]⟩
  smul_mem' c {f} hf := by
    refine ⟨hf.1.const_smul c, fun σ hσ hdim ↦ ?_⟩
    obtain ⟨g, hg⟩ := hf.2 σ hσ hdim
    exact ⟨c • g, fun x hx ↦ by simp only [Pi.smul_apply, ContinuousAffineMap.coe_smul, hg hx]⟩

@[simp, grind =]
lemma mem_fanCPWLSubmodule_iff {n : ℕ} (Δ : Convex.PolyhedralFan (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    f ∈ fanCPWLSubmodule Δ ↔ IsFanCompatible Δ f :=
  Iff.rfl

end CompatibleCPWL

/-! ### 2. Simplicial Uniqueness and Indicator Spanning -/

section SimplicialAndIndicator

/-- Two continuous affine maps agreeing on a subset `G` agree on `affineSpan ℝ G`. -/
theorem eqOn_affineSpan_of_continuousAffineMap_eqOn {n : ℕ} {G : Set (Fin n → ℝ)}
    {g₁ g₂ : (Fin n → ℝ) →ᴬ[ℝ] ℝ} (heq : Set.EqOn g₁ g₂ G) :
    Set.EqOn g₁ g₂ (affineSpan ℝ G : Set (Fin n → ℝ)) := by
  let S : AffineSubspace ℝ (Fin n → ℝ) :=
    { carrier := {x | g₁ x = g₂ x}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
        have hmap (g : (Fin n → ℝ) →ᴬ[ℝ] ℝ) (x y z : Fin n → ℝ) :
            g (c • (x - y) + z) = c * (g x - g y) + g z := by
          have hv : g (c • (x - y) + z) = g.contLinear (c • (x - y)) + g z := by
            simpa [vadd_eq_add] using g.map_vadd z (c • (x - y))
          have hsub : g x - g y = g.contLinear (x - y) := by
            simpa [vsub_eq_sub] using (g.contLinear_apply_vsub x y).symm
          rw [hv, map_smul, smul_eq_mul, ← hsub]
        rw [hmap g₁, hmap g₂, hp₁, hp₂, hp₃] }
  have hle : G ⊆ (S : Set (Fin n → ℝ)) := fun _ hx ↦ heq hx
  exact fun _ hx ↦ (affineSpan_le.mpr hle) hx

/-- Two continuous affine maps on `Fin n → ℝ` agreeing on a subset `G` whose affine span is
`⊤` are equal everywhere. -/
theorem eq_of_affine_eqOn_affineSpan_eq_top {n : ℕ} {G : Set (Fin n → ℝ)}
    (hG : affineSpan ℝ G = ⊤) {g₁ g₂ : (Fin n → ℝ) →ᴬ[ℝ] ℝ} (heq : Set.EqOn g₁ g₂ G) :
    g₁ = g₂ := by
  ext x
  refine eqOn_affineSpan_of_continuousAffineMap_eqOn heq ?_
  rw [hG]
  exact AffineSubspace.mem_top ℝ (Fin n → ℝ) x

/-- A simplicial cone generated by `n` linearly independent vectors in `Fin n → ℝ` has full
affine span `⊤`. -/
theorem simplicialCone_affineSpan_eq_top {n : ℕ} {v : Fin n → (Fin n → ℝ)}
    (hv : LinearIndependent ℝ v) :
    affineSpan ℝ (Submodule.span (Nonneg ℝ) (Set.range v) : Set (Fin n → ℝ)) = ⊤ := by
  let C : PointedCone ℝ (Fin n → ℝ) := Submodule.span (Nonneg ℝ) (Set.range v)
  have h0 : (0 : Fin n → ℝ) ∈ (C : Set (Fin n → ℝ)) := C.zero_mem
  have hvmem : ∀ i, v i ∈ (C : Set (Fin n → ℝ)) :=
    fun i ↦ Submodule.subset_span (Set.mem_range_self i)
  have hdir_top : (affineSpan ℝ (C : Set (Fin n → ℝ))).direction = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hle : Submodule.span ℝ (Set.range v) ≤ vectorSpan ℝ (C : Set (Fin n → ℝ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (hvmem i) h0
    have hsp : Submodule.span ℝ (Set.range v) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hv, Fintype.card_fin, Module.finrank_fin_fun]
    have htop : vectorSpan ℝ (C : Set (Fin n → ℝ)) = ⊤ := top_le_iff.mp (hsp ▸ hle)
    rw [direction_affineSpan, htop, finrank_top]
  rw [eq_top_iff]
  intro x _
  have hv_mem : x -ᵥ (0 : Fin n → ℝ) ∈ (affineSpan ℝ (C : Set (Fin n → ℝ))).direction := by
    rw [hdir_top]; trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv_mem (subset_affineSpan ℝ _ h0)

/-- Uniqueness of affine extensions on a simplicial cone: if `G ⊆ σ`
spans `affineSpan ℝ (σ : Set _)`, where `σ` is generated by `n` linearly independent rays in
`Fin n → ℝ`, then any two continuous affine maps agreeing on `G` coincide on `σ`. -/
theorem eqOn_of_affine_eqOn_simplicialCone {n : ℕ} {v : Fin n → (Fin n → ℝ)}
    (hv : LinearIndependent ℝ v) {G : Set (Fin n → ℝ)}
    (hG : affineSpan ℝ G =
      affineSpan ℝ (Submodule.span (Nonneg ℝ) (Set.range v) : Set (Fin n → ℝ)))
    {g₁ g₂ : (Fin n → ℝ) →ᴬ[ℝ] ℝ} (heq : Set.EqOn g₁ g₂ G) :
    Set.EqOn g₁ g₂ (Submodule.span (Nonneg ℝ) (Set.range v) : Set (Fin n → ℝ)) := by
  have htop : affineSpan ℝ G = ⊤ := hG.trans (simplicialCone_affineSpan_eq_top hv)
  have hg := eq_of_affine_eqOn_affineSpan_eq_top htop heq
  intro x _
  rw [hg]

/-- The set `V_σ = {1_S ∈ σ | S ⊆ [n]}` of indicator vectors lying in `σ : Set (Fin n → ℝ)`. -/
def coneIndicatorSet {n : ℕ} (σ : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {v ∈ σ | ∃ S : Finset (Fin n), indicatorVec S = v}

lemma coneIndicatorSet_def {n : ℕ} (σ : Set (Fin n → ℝ)) :
    coneIndicatorSet σ = {v ∈ σ | ∃ S : Finset (Fin n), indicatorVec S = v} :=
  rfl

@[simp, grind =]
lemma mem_coneIndicatorSet_iff {n : ℕ} (σ : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    v ∈ coneIndicatorSet σ ↔ v ∈ σ ∧ ∃ S : Finset (Fin n), indicatorVec S = v :=
  Iff.rfl

/-- Any subset `G ⊆ Fin n → ℝ` containing `n + 1` affinely independent points has
`affineSpan ℝ G = ⊤`. -/
theorem affineSpan_eq_top_of_affineIndependent_fin {n : ℕ} {G : Set (Fin n → ℝ)}
    {p : Fin (n + 1) → (Fin n → ℝ)} (hp : AffineIndependent ℝ p) (hpG : Set.range p ⊆ G) :
    affineSpan ℝ G = ⊤ := by
  have htop : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hp,
      Fintype.card_fin, Module.finrank_fin_fun]
  exact top_le_iff.mp (htop ▸ affineSpan_mono ℝ hpG)

/-- If `coneIndicatorSet σ` contains `n + 1` affinely independent indicator vectors, then its
affine span is `ℝ^n`. -/
theorem affineSpan_coneIndicatorSet_eq_top {n : ℕ} {σ : Set (Fin n → ℝ)}
    {S : Fin (n + 1) → Finset (Fin n)} (hmem : ∀ i, indicatorVec (S i) ∈ σ)
    (hind : AffineIndependent ℝ (fun i ↦ indicatorVec (S i))) :
    affineSpan ℝ (coneIndicatorSet σ) = ⊤ := by
  refine affineSpan_eq_top_of_affineIndependent_fin hind ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨hmem i, S i, rfl⟩

end SimplicialAndIndicator

end Papers.arxiv_2604_02480

end
