module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, Zander Karaganis,
   "Impacted Buildings for GL(2)", arXiv:2601.08365v1, https://arxiv.org/abs/2601.08365. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08365.RamifiedLocations
public import Papers.arxiv_2601_08365.UnramifiedSplitLocations

import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Unified Theorem A, Translation Vectors, Vertex Type Sets, Source Types, and Coordinates

Formalizes Sections 5.5 and 6.1 of Malors Espinosa and Zander Karaganis, *Impacted Buildings for
$\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), under standard Lean axioms:

* `QuadType.nsmul` and `ideals_in_the_building_trichotomy` (Theorem A / Theorem 15);
* `nonsplitTranslationVector`, `nonsplitInertiaVector`, `splitTranslationVector`,
  `splitInertiaVector` (Definition 15);
* `scalePrincipalIdeal` and invariance of `idealVertex` under $p^k$-scaling;
* Nonsplit and split vertex type sets (`nonsplitVertexTypeSet`, `splitVertexTypeSet`), Lemmas 4–5,
  Proposition 20 (`*IdealTypeLE`, `*existsUnique_min_on_fiber`), source types
  (`nonsplitSourceType`, `splitSourceType`), Theorem 16 (`*_vertexTypeSet_eq`), and coordinates
  (`nonsplitVertexTypeCoords`, `splitVertexTypeCoords`);
* Unified `QuadType` bridge (`quadTranslationVector`, `quadInertiaVector`, `quadIdealType`,
  `quadVertexTypeSet`, `quadSourceType`, `quadVertexTypeCoords`, `quad_vertexTypeSet_eq`,
  `quadVertexTypeCoords_injective`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_08365

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open IsDiscreteValuationRing (addVal addVal_def addVal_eq_top_iff eq_unit_mul_pow_irreducible)

universe u v

/-! ### 1. Scalar multiplication on `QuadType` -/

section QuadTypeArithmetic

/-- Scalar multiplication `k • ω` on `QuadType` by `k : ℕ`, preserving the nonsplit/split branch
without registering a global `HSMul` instance. -/
def QuadType.nsmul (k : ℕ) : QuadType → QuadType
  | .nonsplit w => .nonsplit (k * w)
  | .split w₁ w₂ => .split (k * w₁) (k * w₂)

theorem QuadType.nsmul_def (k : ℕ) (ω : QuadType) :
    QuadType.nsmul k ω = match ω with
      | .nonsplit w => .nonsplit (k * w)
      | .split w₁ w₂ => .split (k * w₁) (k * w₂) := by cases ω <;> rfl

@[simp] theorem QuadType.nsmul_nonsplit (k w : ℕ) :
    QuadType.nsmul k (.nonsplit w) = .nonsplit (k * w) := by rfl
@[simp] theorem QuadType.nsmul_split (k w₁ w₂ : ℕ) :
    QuadType.nsmul k (.split w₁ w₂) = .split (k * w₁) (k * w₂) := by rfl
@[simp] theorem QuadType.nsmul_one (ω : QuadType) : QuadType.nsmul 1 ω = ω := by cases ω <;> simp
@[simp] theorem QuadType.add_nsmul_zero (ω : QuadType) : ω + QuadType.nsmul 0 ω = ω := by
  cases ω <;> simp
@[simp] theorem QuadType.nsmul_zero_add (ω : QuadType) : QuadType.nsmul 0 ω + ω = ω := by
  cases ω <;> simp
theorem QuadType.nsmul_zero_nonsplit (w : ℕ) : QuadType.nsmul 0 (.nonsplit w) = .nonsplit 0 := by
  simp
theorem QuadType.nsmul_zero_split (w₁ w₂ : ℕ) :
    QuadType.nsmul 0 (.split w₁ w₂) = .split 0 0 := by simp
theorem QuadType.nsmul_add (a b : ℕ) (ω : QuadType) :
    QuadType.nsmul (a + b) ω = QuadType.nsmul a ω + QuadType.nsmul b ω := by
  cases ω <;> simp [Nat.add_mul]
theorem QuadType.mul_nsmul (a b : ℕ) (ω : QuadType) :
    QuadType.nsmul (a * b) ω = QuadType.nsmul a (QuadType.nsmul b ω) := by
  cases ω <;> simp [Nat.mul_assoc]
@[simp] theorem QuadType.contrib_nsmul (f k : ℕ) (ω : QuadType) :
    (QuadType.nsmul k ω).contrib f = k * ω.contrib f := by
  cases ω with
  | nonsplit w => simp [Nat.mul_left_comm]
  | split w₁ w₂ => simp [Nat.mul_add]
@[simp] theorem QuadType.eta_nsmul (k : ℕ) (ω : QuadType) :
    (QuadType.nsmul k ω).eta = k * ω.eta := by
  cases ω with
  | nonsplit w => simp
  | split w₁ w₂ =>
    simp only [QuadType.nsmul_split, QuadType.eta_split]
    rcases le_total w₁ w₂ with h | h
    · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left k h)]
    · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left k h)]

/-- Compatibility predicate stating that two `QuadType` values lie in the same branch. -/
def QuadType.SameBranch : QuadType → QuadType → Prop
  | .nonsplit _, .nonsplit _ => True | .split _ _, .split _ _ => True | _, _ => False
theorem QuadType.sameBranch_def (ω₁ ω₂ : QuadType) :
    QuadType.SameBranch ω₁ ω₂ = match ω₁, ω₂ with
      | .nonsplit _, .nonsplit _ => True | .split _ _, .split _ _ => True | _, _ => False := by
  cases ω₁ <;> cases ω₂ <;> rfl
@[simp] theorem QuadType.sameBranch_refl (ω : QuadType) : ω.SameBranch ω := by
  cases ω <;> trivial
@[simp] theorem QuadType.sameBranch_nonsplit_iff (a b : ℕ) :
    (QuadType.nonsplit a).SameBranch (.nonsplit b) ↔ True := Iff.rfl
@[simp] theorem QuadType.sameBranch_split_iff (a₁ a₂ b₁ b₂ : ℕ) :
    (QuadType.split a₁ a₂).SameBranch (.split b₁ b₂) ↔ True := Iff.rfl
@[simp] theorem QuadType.not_sameBranch_nonsplit_split (a b₁ b₂ : ℕ) :
    ¬ (QuadType.nonsplit a).SameBranch (.split b₁ b₂) := fun h ↦ h
@[simp] theorem QuadType.not_sameBranch_split_nonsplit (a₁ a₂ b : ℕ) :
    ¬ (QuadType.split a₁ a₂).SameBranch (.nonsplit b) := fun h ↦ h
@[simp] theorem QuadType.sameBranch_nsmul_right (k : ℕ) (ω₁ ω₂ : QuadType) :
    ω₁.SameBranch (QuadType.nsmul k ω₂) ↔ ω₁.SameBranch ω₂ := by cases ω₁ <;> cases ω₂ <;> simp
@[simp] theorem QuadType.sameBranch_nsmul_left (k : ℕ) (ω₁ ω₂ : QuadType) :
    (QuadType.nsmul k ω₁).SameBranch ω₂ ↔ ω₁.SameBranch ω₂ := by cases ω₁ <;> cases ω₂ <;> simp
theorem QuadType.contrib_add_of_sameBranch (f : ℕ) {ω₁ ω₂ : QuadType} (h : ω₁.SameBranch ω₂) :
    (ω₁ + ω₂).contrib f = ω₁.contrib f + ω₂.contrib f := by
  cases ω₁ <;> cases ω₂ <;> simp_all [Nat.mul_add]; omega
theorem QuadType.le_add_of_sameBranch {ω₁ ω₂ : QuadType} (h : ω₁.SameBranch ω₂) :
    ω₁ ≤ ω₁ + ω₂ := by cases ω₁ <;> cases ω₂ <;> simp_all
theorem QuadType.le_add_nsmul_self (k : ℕ) (ω : QuadType) : ω ≤ ω + QuadType.nsmul k ω :=
  QuadType.le_add_of_sameBranch ((QuadType.sameBranch_nsmul_right k ω ω).mpr ω.sameBranch_refl)

end QuadTypeArithmetic

/-! ### 2. Unified Theorem A (Section 5.5) -/

section TheoremA

/-- **Theorem A (`\label{thm: ideals in the building}`, unramified case)**. -/
theorem unramified_ideals_in_the_building {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) [TauCeti.IsUnramified K L]
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (v : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    v ∈ (unramifiedBuildingBT hp).layer n ↔
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = v :=
  unramified_idealVertex_mem_layer_iff hdim hΔ hp n v

/-- **Theorem A (`\label{thm: ideals in the building}`, ramified case)**. -/
theorem ramified_ideals_in_the_building {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L)
    {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) (n : ℕ) (v : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    v ∈ (ramifiedBuildingBT hp).layer n ↔
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = v :=
  ramified_idealVertex_mem_layer_iff hdim hram hp hπ hΔ hΔ_coe n v

/-- **Theorem A (`\label{thm: ideals in the building}`, split case)**. -/
theorem split_ideals_in_the_building {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (v : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    v ∈ (splitBuildingBT e hp).layer n ↔
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr = v :=
  split_idealVertex_mem_layer_iff hdim e hp n v

/-- **Theorem A (`\label{thm: ideals in the building}`, unified trichotomy)**. -/
theorem ideals_in_the_building_trichotomy {K : Type u} {L : Type v} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) :
    (∃ hL : IsField L,
        let _ := hL.toField
        let _ := TauCeti.algebraicExtensionValuativeRel K L
        let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
        have _ := TauCeti.algebraicExtension_valuativeExtension K L
        have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
        (TauCeti.IsUnramified K L ∧
          (∃ Δ : integralClosure 𝒪[K] L, Algebra.adjoin 𝒪[K] {Δ} = ⊤) ∧
          ∀ {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
            (v : BruhatTits.LatticeVertex 𝒪[K] K 2),
            v ∈ (unramifiedBuildingBT hp).layer n ↔
              ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
                idealVertex hdim hΔ hp I hpr = v) ∨
        (TauCeti.IsTotallyRamified K L ∧
          (∃ (π : 𝒪[L]) (Δ : integralClosure 𝒪[K] L),
            Irreducible π ∧ Algebra.adjoin 𝒪[K] {Δ} = ⊤ ∧ (Δ : L) = (π : L)) ∧
          ∀ {π : 𝒪[L]} (_ : Irreducible π) {Δ : integralClosure 𝒪[K] L}
            (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤), (Δ : L) = (π : L) →
            ∀ (v : BruhatTits.LatticeVertex 𝒪[K] K 2),
              v ∈ (ramifiedBuildingBT hp).layer n ↔
                ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
                  idealVertex hdim hΔ hp I hpr = v)) ∨
      ∃ e : L ≃ₐ[K] K × K, ∀ (v : BruhatTits.LatticeVertex 𝒪[K] K 2),
        v ∈ (splitBuildingBT e hp).layer n ↔
          ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
            idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr = v := by
  rcases quadraticAlgebra_trichotomy (K := K) (L := L) hdim with ⟨hL, hfield⟩ | he
  · left; refine ⟨hL, ?_⟩
    let _ := hL.toField
    let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    rcases hfield with hunr | hram
    · have _ := hunr.1
      exact .inl ⟨hunr.1, exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim,
        fun hΔ v ↦ unramified_idealVertex_mem_layer_iff hdim hΔ hp n v⟩
    · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
      let Δ := TauCeti.integerRingEquivIntegralClosure K L π
      exact .inr ⟨hram.1, ⟨π, Δ, hπ, ramified_adjoin_integerRingEquiv_eq_top hdim hram.1 hπ,
        TauCeti.coe_integerRingEquivIntegralClosure_apply (K := K) (M := L) π⟩,
        fun {_} hπ' {_} hΔ' hcoe' v ↦
          ramified_idealVertex_mem_layer_iff hdim hram.1 hp hπ' hΔ' hcoe' n v⟩
  · obtain ⟨e⟩ := he
    exact .inr ⟨e, fun v ↦ split_idealVertex_mem_layer_iff hdim e hp n v⟩

end TheoremA

/-! ### 3. Translation and inertia vectors (Definition 15) -/

section TranslationInertiaVectors

/-- **Translation vector** `\vec{e}(L/K)`: nonsplit case. -/
def nonsplitTranslationVector (K L : Type*) [Field K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] : QuadType :=
  .nonsplit (TauCeti.ramificationIndex K L)

/-- **Inertia vector** `\vec{f}(L/K)`: nonsplit case. -/
def nonsplitInertiaVector (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] : QuadType :=
  .nonsplit (TauCeti.inertiaDegree K L)

/-- **Translation vector** `\vec{e} = (1, 1)` in the split case `L ≃ₐ[K] K × K`. -/
def splitTranslationVector : QuadType := .split 1 1

/-- **Inertia vector** `\vec{f} = (1, 1)` in the split case `L ≃ₐ[K] K × K`. -/
def splitInertiaVector : QuadType := .split 1 1

theorem splitTranslationVector_def : splitTranslationVector = .split 1 1 := by rfl
theorem splitInertiaVector_def : splitInertiaVector = .split 1 1 := by rfl

section
variable (K L : Type*) [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

theorem nonsplitTranslationVector_def :
    nonsplitTranslationVector K L = .nonsplit (TauCeti.ramificationIndex K L) := by rfl

theorem nonsplitTranslationVector_of_isUnramified [TauCeti.IsUnramified K L] :
    nonsplitTranslationVector K L = .nonsplit 1 := by
  rw [nonsplitTranslationVector_def, TauCeti.IsUnramified.ramificationIndex_eq_one]

theorem nonsplitTranslationVector_of_isTotallyRamified (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) : nonsplitTranslationVector K L = .nonsplit 2 := by
  rw [nonsplitTranslationVector_def,
    ((TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp hram).trans hdim]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension K L]

theorem nonsplitInertiaVector_def :
    nonsplitInertiaVector K L = .nonsplit (TauCeti.inertiaDegree K L) := by rfl

theorem nonsplitInertiaVector_of_isUnramified (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] : nonsplitInertiaVector K L = .nonsplit 2 := by
  rw [nonsplitInertiaVector_def]
  rcases localField_quadratic_dichotomy (K := K) (L := L) hdim with ⟨_, _, hf⟩ | ⟨hr, _, _⟩
  · rw [hf]
  · exact absurd ⟨inferInstance, hr⟩ (not_isUnramified_and_isTotallyRamified hdim)

theorem nonsplitInertiaVector_of_isTotallyRamified (hram : TauCeti.IsTotallyRamified K L) :
    nonsplitInertiaVector K L = .nonsplit 1 := by
  rw [nonsplitInertiaVector_def, hram.inertiaDegree_eq_one]
end

@[simp] theorem nonsplit_contrib_translationVector {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdim : Module.finrank K L = 2) :
    (nonsplitTranslationVector K L).contrib (TauCeti.inertiaDegree K L) = 2 := by
  rw [nonsplitTranslationVector_def, QuadType.contrib_nonsplit, mul_comm]
  exact (TauCeti.ramificationIndex_mul_inertiaDegree K L).trans hdim

theorem nonsplit_contrib_inertiaVector {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdim : Module.finrank K L = 2) :
    (nonsplitInertiaVector K L).contrib (TauCeti.ramificationIndex K L) = 2 := by
  rw [nonsplitInertiaVector_def, QuadType.contrib_nonsplit]
  exact (TauCeti.ramificationIndex_mul_inertiaDegree K L).trans hdim

@[simp] theorem split_contrib_translationVector : splitTranslationVector.contrib 1 = 2 := by
  rw [splitTranslationVector_def, QuadType.contrib_split]

@[simp] theorem split_contrib_inertiaVector : splitInertiaVector.contrib 1 = 2 := by
  rw [splitInertiaVector_def, QuadType.contrib_split]

end TranslationInertiaVectors

/-! ### 4. Scaling principal ideals by `p^k` and vertex-equality helpers -/

section ScalingAndHelpers

private lemma coe_ne_zero {K : Type*} [Field K] [ValuativeRel K] {r : 𝒪[K]} (hr : r ≠ 0) :
    (r : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hr

private lemma algMap_int_eq {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (r : 𝒪[K]) : algebraMap 𝒪[K] L r = algebraMap K L (r : K) := rfl

private lemma scalar_smul_latticeVertex {K : Type*} [Field K] [ValuativeRel K] (c : Kˣ)
    (v : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) c • v = v := by
  obtain ⟨L₀, rfl⟩ := BruhatTits.LatticeVertex.mk_surjective v
  rw [BruhatTits.LatticeVertex.smul_mk, BruhatTits.LatticeVertex.mk_scalar_smul]

private abbrev icCoe {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    {p : 𝒪[K]} {n : ℕ} (x : mainOrder K L p n) : integralClosure 𝒪[K] L :=
  ⟨(x : L), mainOrder_le_integralClosure p n x.2⟩

private lemma untop_addVal_pow {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {p : R} (hp : Irreducible p) (d : ℕ) :
    WithTop.untop (addVal R (p ^ d)) (mt addVal_eq_top_iff.mp (pow_ne_zero d hp.ne_zero)) = d :=
  Nat.cast_injective (R := ℕ∞)
    ((WithTop.coe_untop _ _).trans (addVal_def (p ^ d) 1 hp d (by simp)))

private lemma mem_or_inv_mem_integerRing {K : Type*} [Field K] [ValuativeRel K] (c : Kˣ) :
    (c : K) ∈ 𝒪[K] ∨ ((c⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff]
  rcases le_total (ValuativeRel.valuation K (c : K)) 1 with h | h
  · exact .inl h
  · right; rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_le_one_of_one_le₀ h

private lemma ideal_span_unit_mul {R : Type*} [CommRing R] (w : Rˣ) (a : R) :
    Ideal.span {(w : R) * a} = Ideal.span {a} := by
  ext x
  simp only [Ideal.span, Submodule.mem_span_singleton, smul_eq_mul]
  have hinv : ((w⁻¹ : Rˣ) : R) * (w : R) = 1 := w.inv_mul
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c * w, by rw [← hc]; ring⟩, fun ⟨c, hc⟩ ↦ ⟨c * (w⁻¹ : Rˣ), ?_⟩⟩
  calc (c * ((w⁻¹ : Rˣ) : R)) * ((w : R) * a) = c * ((((w⁻¹ : Rˣ) : R) * (w : R)) * a) := by ring
    _ = c * a := by rw [hinv, one_mul]
    _ = x := hc

section ReducedScaling
variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

private lemma isUnit_of_ideal_eq_span (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I : RankTwoIdeal K L p n) {α : mainOrder K L p n}
    (hα : I.ideal = Ideal.span {α}) : IsUnit (α : L) := by
  obtain ⟨a, haI, ha⟩ := (finite_quotient_iff_exists_isUnit hdim hp.ne_zero I.ideal).mp
    I.finite_quotient
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hα ▸ haI)
  rw [hc, Subalgebra.coe_mul] at ha; exact isUnit_of_mul_isUnit_left ha

/-- Scaling a principal rank-2 ideal `I = (α)` of `mainOrder K L p n` by `p^k`. -/
def scalePrincipalIdeal (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n k : ℕ) (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) : RankTwoIdeal K L p n where
  ideal := Ideal.span
    {algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k) * Classical.choose hpr.principal}
  finite_quotient := by
    refine (finite_quotient_iff_exists_isUnit hdim hp.ne_zero _).mpr ?_
    refine ⟨algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k) * Classical.choose hpr.principal,
      Ideal.subset_span rfl, ?_⟩
    have hαu := isUnit_of_ideal_eq_span hdim hp I (Classical.choose_spec hpr.principal)
    have hpk_u : IsUnit (algebraMap 𝒪[K] L (p ^ k)) := by
      rw [algMap_int_eq, Subring.coe_pow]
      exact ((isUnit_coe_of_irreducible hp).pow k).map (algebraMap K L)
    rw [Subalgebra.coe_mul]; exact hpk_u.mul hαu

theorem scalePrincipalIdeal_isPrincipal (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n k : ℕ) (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    (scalePrincipalIdeal hdim hp n k I hpr).ideal.IsPrincipal := ⟨⟨_, rfl⟩⟩

theorem scalePrincipalIdeal_ideal (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n k : ℕ) (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    (scalePrincipalIdeal hdim hp n k I hpr).ideal =
      Ideal.span {algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k)} * I.ideal := by
  have hsp : I.ideal = Ideal.span {Classical.choose hpr.principal} :=
    Classical.choose_spec hpr.principal
  change Ideal.span
    {algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k) * Classical.choose hpr.principal} = _
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact congrArg (Ideal.span {algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k)} * ·) hsp.symm

theorem scalePrincipalIdeal_ideal_eq_span (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n k : ℕ) (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal)
    {α : mainOrder K L p n} (hα : I.ideal = Ideal.span {α}) :
    (scalePrincipalIdeal hdim hp n k I hpr).ideal =
      Ideal.span {algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k) * α} := by
  rw [scalePrincipalIdeal_ideal, hα, Ideal.span_singleton_mul_span_singleton]

@[simp] theorem scalePrincipalIdeal_zero (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    scalePrincipalIdeal hdim hp n 0 I hpr = I := by
  apply RankTwoIdeal.ext
  rw [scalePrincipalIdeal_ideal, pow_zero, map_one, Ideal.span_singleton_one, Ideal.top_mul]

/-- Scaling a principal rank-2 ideal by `p^k` leaves its Bruhat–Tits vertex unchanged. -/
@[simp] theorem idealVertex_scalePrincipalIdeal (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (k : ℕ) (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    idealVertex hdim hΔ hp (scalePrincipalIdeal hdim hp n k I hpr)
        (scalePrincipalIdeal_isPrincipal hdim hp n k I hpr) =
      idealVertex hdim hΔ hp I hpr := by
  let α := Classical.choose hpr.principal
  have hα : I.ideal = Ideal.span {α} := Classical.choose_spec hpr.principal
  have hαu := isUnit_of_ideal_eq_span hdim hp I hα
  let J := scalePrincipalIdeal hdim hp n k I hpr
  have hJ : J.ideal = Ideal.span {algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k) * α} := rfl
  let c : Kˣ := (isUnit_coe_of_irreducible hp).unit ^ k
  have hc : (c : K) = (p : K) ^ k :=
    (Units.val_pow_eq_pow_val _ k).trans (congrArg (· ^ k) (IsUnit.unit_spec _))
  let g : Lˣ := Units.map (algebraMap K L : K →* L) c * hαu.unit
  have hg : (g : L) =
      ((algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k) * α : mainOrder K L p n) : L) := by
    rw [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, hc, IsUnit.unit_spec,
      Subalgebra.coe_mul]
    change algebraMap K L ((p : K) ^ k) * (α : L) = algebraMap 𝒪[K] L (p ^ k) * (α : L)
    rw [algMap_int_eq, Subring.coe_pow]
  rw [idealVertex_eq_smul_unit hdim hΔ hp J (scalePrincipalIdeal_isPrincipal hdim hp n k I hpr) hJ
      hg, map_mul, mul_smul, mulLeftGL_algebraMap, ← idealVertex_eq_smul hdim hΔ hp I hpr hα hαu,
    scalar_smul_latticeVertex]

omit [IsReduced L] [Module.Finite K L] in
private lemma splitElemType_mul_algMap_pow (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    {n k : ℕ} (w : (mainOrder K L p n)ˣ) (α : mainOrder K L p n) (hα : IsUnit (α : L)) :
    let β : mainOrder K L p n := (w : mainOrder K L p n) * (algebraMap 𝒪[K] _ (p ^ k) * α)
    ∃ hβu : IsUnit (β : L),
      splitElemType e (icCoe β) hβu =
        ((splitElemType e (icCoe α) hα).1 + k, (splitElemType e (icCoe α) hα).2 + k) := by
  intro β
  have hpk_ic : IsUnit ((algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ k) :
      integralClosure 𝒪[K] L) : L) := by
    change IsUnit (algebraMap 𝒪[K] L (p ^ k))
    rw [algMap_int_eq, Subring.coe_pow]
    exact ((isUnit_coe_of_irreducible hp).pow k).map (algebraMap K L)
  let wIC : (integralClosure 𝒪[K] L)ˣ :=
    Units.map (Subalgebra.inclusion (mainOrder_le_integralClosure p n)).toRingHom.toMonoidHom w
  have hwL : IsUnit ((wIC : integralClosure 𝒪[K] L) : L) :=
    wIC.isUnit.map (integralClosure 𝒪[K] L).subtype
  have hβ_eq : icCoe β =
      (wIC : integralClosure 𝒪[K] L) * (algebraMap 𝒪[K] _ (p ^ k) * icCoe α) :=
    Subtype.ext (by simp [β, wIC, Subalgebra.coe_mul])
  have hprod_u : IsUnit ((algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ k) * icCoe α :
      integralClosure 𝒪[K] L) : L) := by rw [Subalgebra.coe_mul]; exact hpk_ic.mul hα
  have hβu : IsUnit (β : L) := by
    change IsUnit ((icCoe β : integralClosure 𝒪[K] L) : L)
    rw [hβ_eq, Subalgebra.coe_mul]; exact hwL.mul hprod_u
  refine ⟨hβu, ?_⟩
  rw [splitElemType_congr e hβ_eq hβu (by rw [Subalgebra.coe_mul]; exact hwL.mul hprod_u),
    splitElemType_unit_mul e wIC hprod_u _, splitElemType_mul e hpk_ic hα hprod_u,
    splitElemType_algebraMap e (pow_ne_zero k hp.ne_zero) hpk_ic, untop_addVal_pow hp k]
  ext <;> dsimp <;> omega

/-- Scaling a principal rank-2 ideal by `p^k` adds `(k, k)` to its split type. -/
@[simp] theorem splitIdealType_scalePrincipalIdeal (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n k : ℕ) (I : RankTwoIdeal K L p n)
    (hpr : I.ideal.IsPrincipal) :
    splitIdealType e (scalePrincipalIdeal hdim hp n k I hpr)
        (scalePrincipalIdeal_isPrincipal hdim hp n k I hpr) =
      ((splitIdealType e I hpr).1 + k, (splitIdealType e I hpr).2 + k) := by
  let α := Classical.choose hpr.principal
  have hα : I.ideal = Ideal.span {α} := Classical.choose_spec hpr.principal
  have hαu := isUnit_of_ideal_eq_span hdim hp I hα
  let J := scalePrincipalIdeal hdim hp n k I hpr
  let β : mainOrder K L p n := (1 : (mainOrder K L p n)ˣ) * (algebraMap 𝒪[K] _ (p ^ k) * α)
  have hJ : J.ideal = Ideal.span {β} := by simp [J, scalePrincipalIdeal, β, α]
  obtain ⟨hβu, htypeJ⟩ := splitIdealType_eq_splitElemType e J
    (scalePrincipalIdeal_isPrincipal hdim hp n k I hpr) hJ
  obtain ⟨hαu', htypeI⟩ := splitIdealType_eq_splitElemType e I hpr hα
  obtain ⟨hβu', hmul⟩ := splitElemType_mul_algMap_pow e hp (1 : (mainOrder K L p n)ˣ) α hαu
  rw [htypeJ, splitElemType_congr e rfl hβu hβu', hmul, splitElemType_congr e rfl hαu hαu',
    ← htypeI]

omit [IsReduced L] [Module.Finite K L] in
private lemma generator_eq_unit_mul_pow_of_smul {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    {α β : mainOrder K L p n} {c : Kˣ} {u : orderUnits K L p n} (hc : (c : K) ∈ 𝒪[K])
    (hbu : (β : L) = (c : K) • ((u.1.1 : L) * (α : L))) :
    ∃ (k : ℕ) (w : (mainOrder K L p n)ˣ),
      β = (w : mainOrder K L p n) * (algebraMap 𝒪[K] _ (p ^ k) * α) := by
  let c₀ : 𝒪[K] := ⟨(c : K), hc⟩
  have hc₀ : c₀ ≠ 0 := fun h ↦ c.ne_zero (congrArg Subtype.val h)
  obtain ⟨k, v₀, hv₀⟩ := eq_unit_mul_pow_irreducible hc₀ hp
  let v_mo : (mainOrder K L p n)ˣ :=
    Units.map (algebraMap 𝒪[K] (mainOrder K L p n)).toMonoidHom v₀
  let u_mo : (mainOrder K L p n)ˣ := orderUnitsEquiv K L p n u
  have hv_coe : ((v_mo : mainOrder K L p n) : L) = algebraMap 𝒪[K] L (v₀ : 𝒪[K]) := rfl
  have hu_coe : ((u_mo : mainOrder K L p n) : L) = (u.1.1 : L) := coe_orderUnitsEquiv_apply p n u
  have hpk_coe : ((algebraMap 𝒪[K] (mainOrder K L p n) (p ^ k) : mainOrder K L p n) : L) =
      algebraMap 𝒪[K] L (p ^ k) := rfl
  refine ⟨k, v_mo * u_mo, Subtype.ext ?_⟩
  rw [hbu, Subalgebra.coe_mul, Subalgebra.coe_mul, Units.val_mul, Subalgebra.coe_mul, hv_coe,
    hu_coe, hpk_coe, Algebra.smul_def,
    show algebraMap K L (c : K) = algebraMap 𝒪[K] L c₀ from rfl, hv₀, map_mul]
  ring

private lemma generator_eq_unit_mul_pow_of_idealVertex_eq (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I J : RankTwoIdeal K L p n) (hpr₁ : I.ideal.IsPrincipal)
    (hpr₂ : J.ideal.IsPrincipal) {α β : mainOrder K L p n} (hα : I.ideal = Ideal.span {α})
    (hβ : J.ideal = Ideal.span {β})
    (hvert : idealVertex hdim hΔ hp I hpr₁ = idealVertex hdim hΔ hp J hpr₂) :
    (∃ (k : ℕ) (w : (mainOrder K L p n)ˣ),
        β = (w : mainOrder K L p n) * (algebraMap 𝒪[K] _ (p ^ k) * α)) ∨
      (∃ (k : ℕ) (w : (mainOrder K L p n)ˣ),
        α = (w : mainOrder K L p n) * (algebraMap 𝒪[K] _ (p ^ k) * β)) := by
  obtain ⟨c, u, hbu⟩ := (idealVertex_eq_iff_exists_orderUnits hdim hΔ hp I J hpr₁ hpr₂ hα hβ).mp
    hvert
  rcases mem_or_inv_mem_integerRing c with hc | hcinv
  · exact .inl (generator_eq_unit_mul_pow_of_smul hp hc hbu)
  · refine .inr (generator_eq_unit_mul_pow_of_smul (u := u⁻¹) hp hcinv ?_)
    rw [hbu, Algebra.smul_def, Algebra.smul_def]
    have hc1 : algebraMap K L ((c⁻¹ : Kˣ) : K) * algebraMap K L (c : K) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hu1 : ((u⁻¹ : orderUnits K L p n).1.1 : L) * (u.1.1 : L) = 1 := by
      rw [← Subalgebra.coe_mul]; exact congrArg Subtype.val u.1.inv_mul
    calc (α : L) = 1 * (1 * (α : L)) := by ring
      _ = (algebraMap K L ((c⁻¹ : Kˣ) : K) * algebraMap K L (c : K)) *
            ((((u⁻¹ : orderUnits K L p n).1.1 : L) * (u.1.1 : L)) * (α : L)) := by rw [hc1, hu1]
      _ = _ := by ring

end ReducedScaling

section FieldScaling
variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

private lemma nonsplitElemType_mul_algMap_pow {p : 𝒪[K]} (hp : Irreducible p) {n k : ℕ}
    (w : (mainOrder K L p n)ˣ) (α : mainOrder K L p n) (hα : IsUnit (α : L)) :
    let β : mainOrder K L p n := (w : mainOrder K L p n) * (algebraMap 𝒪[K] _ (p ^ k) * α)
    ∃ hβ0 : icCoe β ≠ 0, ∃ hα0 : icCoe α ≠ 0,
      nonsplitElemType (icCoe β) hβ0 =
        nonsplitElemType (icCoe α) hα0 + k * TauCeti.ramificationIndex K L := by
  intro β
  have hα0 : icCoe α ≠ 0 := fun h ↦ hα.ne_zero (congrArg Subtype.val h)
  have hpk0 : algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ k) ≠ 0 := fun h ↦
    coe_ne_zero (pow_ne_zero k hp.ne_zero)
      ((algebraMap K L).injective (by simpa [algMap_int_eq] using congrArg Subtype.val h))
  let wIC : (integralClosure 𝒪[K] L)ˣ :=
    Units.map (Subalgebra.inclusion (mainOrder_le_integralClosure p n)).toRingHom.toMonoidHom w
  have hβ_eq : icCoe β =
      (wIC : integralClosure 𝒪[K] L) * (algebraMap 𝒪[K] _ (p ^ k) * icCoe α) :=
    Subtype.ext (by simp [β, wIC, Subalgebra.coe_mul])
  have hprod0 : algebraMap 𝒪[K] (integralClosure 𝒪[K] L) (p ^ k) * icCoe α ≠ 0 :=
    mul_ne_zero hpk0 hα0
  have hβ0 : icCoe β ≠ 0 := hβ_eq ▸ mul_ne_zero wIC.isUnit.ne_zero hprod0
  refine ⟨hβ0, hα0, ?_⟩
  rw [nonsplitElemType_congr hβ_eq hβ0 (mul_ne_zero wIC.isUnit.ne_zero hprod0),
    nonsplitElemType_unit_mul wIC hprod0 _, nonsplitElemType_mul hpk0 hα0 hprod0,
    nonsplitElemType_algebraMap (pow_ne_zero k hp.ne_zero) hpk0, untop_addVal_pow hp k,
    add_comm, mul_comm]

/-- Scaling a principal rank-2 ideal by `p^k` adds `k * ramificationIndex K L` to its nonsplit
type. -/
@[simp] theorem nonsplitIdealType_scalePrincipalIdeal (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n k : ℕ) (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    nonsplitIdealType (scalePrincipalIdeal hdim hp n k I hpr)
        (scalePrincipalIdeal_isPrincipal hdim hp n k I hpr) =
      nonsplitIdealType I hpr + k * TauCeti.ramificationIndex K L := by
  let α := Classical.choose hpr.principal
  have hα : I.ideal = Ideal.span {α} := Classical.choose_spec hpr.principal
  have hαu := isUnit_of_ideal_eq_span hdim hp I hα
  let J := scalePrincipalIdeal hdim hp n k I hpr
  let β : mainOrder K L p n := (1 : (mainOrder K L p n)ˣ) * (algebraMap 𝒪[K] _ (p ^ k) * α)
  have hJ : J.ideal = Ideal.span {β} := by simp [J, scalePrincipalIdeal, β, α]
  obtain ⟨hβ0, htypeJ⟩ := nonsplitIdealType_eq_nonsplitElemType J
    (scalePrincipalIdeal_isPrincipal hdim hp n k I hpr) hJ
  obtain ⟨hα0, htypeI⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr hα
  obtain ⟨hβ0', hα0', hmul⟩ := nonsplitElemType_mul_algMap_pow hp (1 : (mainOrder K L p n)ˣ) α hαu
  rw [htypeJ, nonsplitElemType_congr rfl hβ0 hβ0', hmul,
    nonsplitElemType_congr rfl hα0' hα0, htypeI]

end FieldScaling

end ScalingAndHelpers

/-! ### 5. Nonsplit vertex types, Lemmas 4–5, Proposition 18, and Theorem 14 -/

section NonsplitVertexTypes

variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- The set `ε(x)` of nonsplit types of principal rank-2 ideals of `𝒪_n` representing `x`. -/
def nonsplitVertexTypeSet (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) : Set ℕ :=
  {ω : ℕ | ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
    idealVertex hdim hΔ hp I hpr = x ∧ nonsplitIdealType I hpr = ω}

@[simp] theorem mem_nonsplitVertexTypeSet_iff (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) (ω : ℕ) :
    ω ∈ nonsplitVertexTypeSet hdim hΔ hp n x ↔
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = x ∧ nonsplitIdealType I hpr = ω := Iff.rfl

theorem nonsplitVertexTypeSet_nonempty_iff_mem_layer_of_isUnramified
    (hdim : Module.finrank K L = 2) [TauCeti.IsUnramified K L] {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    (nonsplitVertexTypeSet hdim hΔ hp n x).Nonempty ↔ x ∈ (unramifiedBuildingBT hp).layer n := by
  rw [unramified_idealVertex_mem_layer_iff hdim hΔ hp n x]
  exact ⟨fun ⟨_, I, hpr, hI, _⟩ ↦ ⟨I, hpr, hI⟩,
    fun ⟨I, hpr, hI⟩ ↦ ⟨nonsplitIdealType I hpr, I, hpr, hI, rfl⟩⟩

theorem nonsplitVertexTypeSet_nonempty_iff_mem_layer_of_isTotallyRamified
    (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]}
    (hp : Irreducible p) {π : 𝒪[L]} (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (hΔ_coe : (Δ : L) = (π : L)) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    (nonsplitVertexTypeSet hdim hΔ hp n x).Nonempty ↔ x ∈ (ramifiedBuildingBT hp).layer n := by
  rw [ramified_idealVertex_mem_layer_iff hdim hram hp hπ hΔ hΔ_coe n x]
  exact ⟨fun ⟨_, I, hpr, hI, _⟩ ↦ ⟨I, hpr, hI⟩,
    fun ⟨I, hpr, hI⟩ ↦ ⟨nonsplitIdealType I hpr, I, hpr, hI, rfl⟩⟩

/-- **Lemma 4 (`\label{lem: congruence of types}`, nonsplit case)**. -/
theorem nonsplit_type_congr_of_idealVertex_eq (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I J : RankTwoIdeal K L p n) (hpr₁ : I.ideal.IsPrincipal)
    (hpr₂ : J.ideal.IsPrincipal)
    (hvert : idealVertex hdim hΔ hp I hpr₁ = idealVertex hdim hΔ hp J hpr₂) :
    ∃ k : ℕ,
      nonsplitIdealType I hpr₁ = nonsplitIdealType J hpr₂ + k * TauCeti.ramificationIndex K L ∨
        nonsplitIdealType J hpr₂ =
          nonsplitIdealType I hpr₁ + k * TauCeti.ramificationIndex K L := by
  obtain ⟨α, hα⟩ := hpr₁.principal; obtain ⟨β, hβ⟩ := hpr₂.principal
  have hαu := isUnit_of_ideal_eq_span hdim hp I hα
  have hβu := isUnit_of_ideal_eq_span hdim hp J hβ
  obtain ⟨hα0, htypeI⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr₁ hα
  obtain ⟨hβ0, htypeJ⟩ := nonsplitIdealType_eq_nonsplitElemType J hpr₂ hβ
  rcases generator_eq_unit_mul_pow_of_idealVertex_eq hdim hΔ hp I J hpr₁ hpr₂ hα hβ hvert with
    ⟨k, w, hw⟩ | ⟨k, w, hw⟩
  · obtain ⟨hβ0', hα0', hmul⟩ := nonsplitElemType_mul_algMap_pow hp w α hαu
    refine ⟨k, .inr ?_⟩
    rw [htypeJ, nonsplitElemType_congr (congrArg icCoe hw) hβ0 hβ0', hmul,
      nonsplitElemType_congr rfl hα0' hα0, htypeI]
  · obtain ⟨hα0', hβ0', hmul⟩ := nonsplitElemType_mul_algMap_pow hp w β hβu
    refine ⟨k, .inl ?_⟩
    rw [htypeI, nonsplitElemType_congr (congrArg icCoe hw) hα0 hα0', hmul,
      nonsplitElemType_congr rfl hβ0' hβ0, htypeJ]

/-- **Lemma 5 (`\label{lem: equal type an vertex implies equal}`, nonsplit case)**. -/
theorem nonsplit_eq_of_idealVertex_eq_of_type_eq (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I J : RankTwoIdeal K L p n) (hpr₁ : I.ideal.IsPrincipal)
    (hpr₂ : J.ideal.IsPrincipal)
    (hvert : idealVertex hdim hΔ hp I hpr₁ = idealVertex hdim hΔ hp J hpr₂) :
    I = J ↔ nonsplitIdealType I hpr₁ = nonsplitIdealType J hpr₂ := by
  refine ⟨fun h ↦ by subst h; rfl, fun htype ↦ ?_⟩
  obtain ⟨α, hα⟩ := hpr₁.principal; obtain ⟨β, hβ⟩ := hpr₂.principal
  have hαu := isUnit_of_ideal_eq_span hdim hp I hα
  have hβu := isUnit_of_ideal_eq_span hdim hp J hβ
  obtain ⟨hα0, htypeI⟩ := nonsplitIdealType_eq_nonsplitElemType I hpr₁ hα
  obtain ⟨hβ0, htypeJ⟩ := nonsplitIdealType_eq_nonsplitElemType J hpr₂ hβ
  have hepos : 0 < TauCeti.ramificationIndex K L := TauCeti.ramificationIndex_pos
  rcases generator_eq_unit_mul_pow_of_idealVertex_eq hdim hΔ hp I J hpr₁ hpr₂ hα hβ hvert with
    ⟨k, w, hw⟩ | ⟨k, w, hw⟩
  · obtain ⟨hβ0', hα0', hmul⟩ := nonsplitElemType_mul_algMap_pow hp w α hαu
    have hk : k * TauCeti.ramificationIndex K L = 0 := by
      have h := (nonsplitElemType_congr (congrArg icCoe hw) hβ0 hβ0').symm.trans
        (htypeJ.symm.trans (htype.symm.trans htypeI))
      rw [hmul, nonsplitElemType_congr rfl hα0' hα0] at h; omega
    have hk0 : k = 0 := (Nat.mul_eq_zero.mp hk).resolve_right hepos.ne'
    subst hk0; have hw' : β = (w : mainOrder K L p n) * α := by simpa using hw
    exact RankTwoIdeal.ext (by rw [hα, hβ, hw']; exact (ideal_span_unit_mul w α).symm)
  · obtain ⟨hα0', hβ0', hmul⟩ := nonsplitElemType_mul_algMap_pow hp w β hβu
    have hk : k * TauCeti.ramificationIndex K L = 0 := by
      have h := (nonsplitElemType_congr (congrArg icCoe hw) hα0 hα0').symm.trans
        (htypeI.symm.trans (htype.trans htypeJ))
      rw [hmul, nonsplitElemType_congr rfl hβ0' hβ0] at h; omega
    have hk0 : k = 0 := (Nat.mul_eq_zero.mp hk).resolve_right hepos.ne'
    subst hk0; have hw' : α = (w : mainOrder K L p n) * β := by simpa using hw
    exact RankTwoIdeal.ext (by rw [hα, hβ, hw']; exact ideal_span_unit_mul w β)

/-- Definition 17 (nonsplit case): `I₁ ≤ I₂` iff `idealVertex I₁ = idealVertex I₂` and
`nonsplitIdealType I₁ ≤ nonsplitIdealType I₂`. -/
def nonsplitIdealTypeLE (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (I₁ : RankTwoIdeal K L p n) (hpr₁ : I₁.ideal.IsPrincipal)
    (I₂ : RankTwoIdeal K L p n) (hpr₂ : I₂.ideal.IsPrincipal) : Prop :=
  idealVertex hdim hΔ hp I₁ hpr₁ = idealVertex hdim hΔ hp I₂ hpr₂ ∧
    nonsplitIdealType I₁ hpr₁ ≤ nonsplitIdealType I₂ hpr₂

@[simp] theorem nonsplitIdealTypeLE_iff (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I₁ : RankTwoIdeal K L p n) (hpr₁ : I₁.ideal.IsPrincipal)
    (I₂ : RankTwoIdeal K L p n) (hpr₂ : I₂.ideal.IsPrincipal) :
    nonsplitIdealTypeLE hdim hΔ hp I₁ hpr₁ I₂ hpr₂ ↔
      idealVertex hdim hΔ hp I₁ hpr₁ = idealVertex hdim hΔ hp I₂ hpr₂ ∧
        nonsplitIdealType I₁ hpr₁ ≤ nonsplitIdealType I₂ hpr₂ := Iff.rfl

/-- **Proposition 20(a) (`\label{prop: source type}`, nonsplit case)**: `nonsplitIdealTypeLE`
is reflexive, transitive, and antisymmetric. -/
theorem nonsplit_idealTypeLE_partialOrder (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) :
    (∀ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        nonsplitIdealTypeLE hdim hΔ hp I hpr I hpr) ∧
      (∀ (I₁ : RankTwoIdeal K L p n) (hpr₁ : I₁.ideal.IsPrincipal)
        (I₂ : RankTwoIdeal K L p n) (hpr₂ : I₂.ideal.IsPrincipal)
        (I₃ : RankTwoIdeal K L p n) (hpr₃ : I₃.ideal.IsPrincipal),
        nonsplitIdealTypeLE hdim hΔ hp I₁ hpr₁ I₂ hpr₂ →
        nonsplitIdealTypeLE hdim hΔ hp I₂ hpr₂ I₃ hpr₃ →
        nonsplitIdealTypeLE hdim hΔ hp I₁ hpr₁ I₃ hpr₃) ∧
      (∀ (I₁ : RankTwoIdeal K L p n) (hpr₁ : I₁.ideal.IsPrincipal)
        (I₂ : RankTwoIdeal K L p n) (hpr₂ : I₂.ideal.IsPrincipal),
        nonsplitIdealTypeLE hdim hΔ hp I₁ hpr₁ I₂ hpr₂ →
        nonsplitIdealTypeLE hdim hΔ hp I₂ hpr₂ I₁ hpr₁ → I₁ = I₂) :=
  ⟨fun _ _ ↦ ⟨rfl, le_rfl⟩, fun _ _ _ _ _ _ h₁₂ h₂₃ ↦ ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩,
    fun I₁ hpr₁ I₂ hpr₂ h₁₂ h₂₁ ↦ (nonsplit_eq_of_idealVertex_eq_of_type_eq hdim hΔ hp I₁ I₂ hpr₁
      hpr₂ h₁₂.1).mpr (le_antisymm h₁₂.2 h₂₁.2)⟩

/-- **Proposition 20(b) (`\label{prop: source type}`, nonsplit case)**. -/
theorem nonsplit_idealTypeLE_total_on_fiber (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} {x : BruhatTits.LatticeVertex 𝒪[K] K 2}
    {I₁ I₂ : RankTwoIdeal K L p n} {hpr₁ : I₁.ideal.IsPrincipal} {hpr₂ : I₂.ideal.IsPrincipal}
    (h₁ : idealVertex hdim hΔ hp I₁ hpr₁ = x) (h₂ : idealVertex hdim hΔ hp I₂ hpr₂ = x) :
    nonsplitIdealTypeLE hdim hΔ hp I₁ hpr₁ I₂ hpr₂ ∨
      nonsplitIdealTypeLE hdim hΔ hp I₂ hpr₂ I₁ hpr₁ := by
  rcases le_total (nonsplitIdealType I₁ hpr₁) (nonsplitIdealType I₂ hpr₂) with h | h
  · exact .inl ⟨h₁.trans h₂.symm, h⟩
  · exact .inr ⟨h₂.trans h₁.symm, h⟩

/-- **Proposition 20(c) (`\label{prop: source type}`, nonsplit case)**. -/
theorem nonsplit_existsUnique_min_on_fiber (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (nonsplitVertexTypeSet hdim hΔ hp n x).Nonempty) :
    ∃! I₀ : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal},
      idealVertex hdim hΔ hp I₀.1 I₀.2 = x ∧
        ∀ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
          idealVertex hdim hΔ hp I hpr = x →
            nonsplitIdealTypeLE hdim hΔ hp I₀.1 I₀.2 I hpr := by
  obtain ⟨I₀, hpr₀, hx₀, hmin₀⟩ := Nat.sInf_mem hx
  refine ⟨⟨I₀, hpr₀⟩, ⟨hx₀, fun I hpr hxI ↦ ⟨hx₀.trans hxI.symm, ?_⟩⟩, ?_⟩
  · rw [hmin₀]; exact Nat.sInf_le ⟨I, hpr, hxI, rfl⟩
  · rintro ⟨I₁, hpr₁⟩ ⟨hx₁, hmin₁⟩
    exact Subtype.ext ((nonsplit_idealTypeLE_partialOrder hdim hΔ hp n).2.2 I₁ hpr₁ I₀ hpr₀
      ⟨hx₁.trans hx₀.symm, (hmin₁ I₀ hpr₀ hx₀).2⟩
      ⟨hx₀.trans hx₁.symm, by rw [hmin₀]; exact Nat.sInf_le ⟨I₁, hpr₁, hx₁, rfl⟩⟩)

/-- **Definition 18 (`\label{def: source}`, nonsplit case)**: minimum type in `ε(x)`. -/
def nonsplitSourceType (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) : ℕ :=
  sInf (nonsplitVertexTypeSet hdim hΔ hp n x)

theorem nonsplitSourceType_def (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    nonsplitSourceType hdim hΔ hp n x = sInf (nonsplitVertexTypeSet hdim hΔ hp n x) := by rfl

theorem nonsplitSourceType_mem (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (nonsplitVertexTypeSet hdim hΔ hp n x).Nonempty) :
    nonsplitSourceType hdim hΔ hp n x ∈ nonsplitVertexTypeSet hdim hΔ hp n x := Nat.sInf_mem hx

theorem nonsplitSourceType_le (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) {ω : ℕ}
    (hω : ω ∈ nonsplitVertexTypeSet hdim hΔ hp n x) :
    nonsplitSourceType hdim hΔ hp n x ≤ ω := Nat.sInf_le hω

theorem nonsplitSourceType_eq_iff (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (nonsplitVertexTypeSet hdim hΔ hp n x).Nonempty) (ω₀ : ℕ) :
    nonsplitSourceType hdim hΔ hp n x = ω₀ ↔
      ω₀ ∈ nonsplitVertexTypeSet hdim hΔ hp n x ∧
        ∀ ω ∈ nonsplitVertexTypeSet hdim hΔ hp n x, ω₀ ≤ ω :=
  ⟨fun h ↦ h ▸ ⟨nonsplitSourceType_mem hdim hΔ hp n x hx,
      fun _ hω ↦ nonsplitSourceType_le hdim hΔ hp n x hω⟩,
    fun ⟨hmem, hmin⟩ ↦ le_antisymm (nonsplitSourceType_le hdim hΔ hp n x hmem)
      (hmin _ (nonsplitSourceType_mem hdim hΔ hp n x hx))⟩

/-- **Theorem 16 (`\label{thm:structure of types at x}`, nonsplit case)**. -/
theorem nonsplit_vertexTypeSet_eq (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (nonsplitVertexTypeSet hdim hΔ hp n x).Nonempty) :
    nonsplitVertexTypeSet hdim hΔ hp n x =
      {ω : ℕ | ∃ k : ℕ, ω = nonsplitSourceType hdim hΔ hp n x +
        k * TauCeti.ramificationIndex K L} := by
  ext ω; constructor
  · rintro ⟨I, hpr, hIx, rfl⟩
    obtain ⟨I₀, hpr₀, hI₀x, hI₀t⟩ := nonsplitSourceType_mem hdim hΔ hp n x hx
    have hle := nonsplitSourceType_le hdim hΔ hp n x ⟨I, hpr, hIx, rfl⟩
    rcases nonsplit_type_congr_of_idealVertex_eq hdim hΔ hp I I₀ hpr hpr₀ (hIx.trans hI₀x.symm)
      with ⟨k, hk | hk⟩
    · exact ⟨k, by rw [hk, hI₀t]⟩
    · refine ⟨0, ?_⟩; rw [hI₀t] at hk; omega
  · rintro ⟨k, rfl⟩
    obtain ⟨I₀, hpr₀, hI₀x, hI₀t⟩ := nonsplitSourceType_mem hdim hΔ hp n x hx
    refine ⟨scalePrincipalIdeal hdim hp n k I₀ hpr₀,
      scalePrincipalIdeal_isPrincipal hdim hp n k I₀ hpr₀, ?_, ?_⟩
    · rw [idealVertex_scalePrincipalIdeal, hI₀x]
    · rw [nonsplitIdealType_scalePrincipalIdeal, hI₀t]

theorem nonsplit_vertexTypeSet_eq_of_mem_unramifiedLayer (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {x : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hx : x ∈ (unramifiedBuildingBT hp).layer n) :
    nonsplitVertexTypeSet hdim hΔ hp n x =
      {ω : ℕ | ∃ k : ℕ, ω = nonsplitSourceType hdim hΔ hp n x +
        k * TauCeti.ramificationIndex K L} :=
  nonsplit_vertexTypeSet_eq hdim hΔ hp n x
    ((nonsplitVertexTypeSet_nonempty_iff_mem_layer_of_isUnramified hdim hΔ hp n x).mpr hx)

theorem nonsplit_vertexTypeSet_eq_of_mem_ramifiedLayer (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {π : 𝒪[L]}
    (hπ : Irreducible π) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤)
    (hΔ_coe : (Δ : L) = (π : L)) (n : ℕ) {x : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hx : x ∈ (ramifiedBuildingBT hp).layer n) :
    nonsplitVertexTypeSet hdim hΔ hp n x =
      {ω : ℕ | ∃ k : ℕ, ω = nonsplitSourceType hdim hΔ hp n x +
        k * TauCeti.ramificationIndex K L} :=
  nonsplit_vertexTypeSet_eq hdim hΔ hp n x
    ((nonsplitVertexTypeSet_nonempty_iff_mem_layer_of_isTotallyRamified hdim hram hp hπ hΔ hΔ_coe
      n x).mpr hx)

/-- **Definition 19 (`\label{def: coordinates}`, nonsplit case)**. -/
def nonsplitVertexTypeCoords (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    BruhatTits.LatticeVertex 𝒪[K] K 2 × ℕ :=
  (idealVertex hdim hΔ hp I.1 I.2, nonsplitIdealType I.1 I.2)

theorem nonsplitVertexTypeCoords_def (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    nonsplitVertexTypeCoords hdim hΔ hp n I =
      (idealVertex hdim hΔ hp I.1 I.2, nonsplitIdealType I.1 I.2) := by rfl

@[simp] theorem nonsplitVertexTypeCoords_fst (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    (nonsplitVertexTypeCoords hdim hΔ hp n I).1 = idealVertex hdim hΔ hp I.1 I.2 := by rfl

@[simp] theorem nonsplitVertexTypeCoords_snd (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    (nonsplitVertexTypeCoords hdim hΔ hp n I).2 = nonsplitIdealType I.1 I.2 := by rfl

/-- **Injectivity of nonsplit vertex-type coordinates (Lemma 5)**. -/
theorem nonsplitVertexTypeCoords_injective (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) :
    Function.Injective (nonsplitVertexTypeCoords hdim hΔ hp n) := fun I₁ I₂ h ↦
  Subtype.ext ((nonsplit_eq_of_idealVertex_eq_of_type_eq hdim hΔ hp I₁.1 I₂.1 I₁.2 I₂.2
    (congrArg Prod.fst h)).mpr (congrArg Prod.snd h))

end NonsplitVertexTypes

/-! ### 6. Split vertex types, Lemmas 4–5, Proposition 20, and Theorem 16 -/

section SplitVertexTypes

variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

private def splitVertexTypeSetAux (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) : Set (ℕ × ℕ) :=
  {ω : ℕ × ℕ | ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
    idealVertex hdim hΔ hp I hpr = x ∧ splitIdealType e I hpr = ω}

private lemma split_type_congr_aux (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (I J : RankTwoIdeal K L p n) (hpr₁ : I.ideal.IsPrincipal) (hpr₂ : J.ideal.IsPrincipal)
    (hvert : idealVertex hdim hΔ hp I hpr₁ = idealVertex hdim hΔ hp J hpr₂) :
    ∃ k : ℕ,
      splitIdealType e I hpr₁ =
          ((splitIdealType e J hpr₂).1 + k, (splitIdealType e J hpr₂).2 + k) ∨
        splitIdealType e J hpr₂ =
          ((splitIdealType e I hpr₁).1 + k, (splitIdealType e I hpr₁).2 + k) := by
  obtain ⟨α, hα⟩ := hpr₁.principal; obtain ⟨β, hβ⟩ := hpr₂.principal
  have hαu := isUnit_of_ideal_eq_span hdim hp I hα
  have hβu := isUnit_of_ideal_eq_span hdim hp J hβ
  obtain ⟨hαu', htypeI⟩ := splitIdealType_eq_splitElemType e I hpr₁ hα
  obtain ⟨hβu', htypeJ⟩ := splitIdealType_eq_splitElemType e J hpr₂ hβ
  rcases generator_eq_unit_mul_pow_of_idealVertex_eq hdim hΔ hp I J hpr₁ hpr₂ hα hβ hvert with
    ⟨k, w, hw⟩ | ⟨k, w, hw⟩
  · obtain ⟨hβu'', hmul⟩ := splitElemType_mul_algMap_pow e hp w α hαu
    refine ⟨k, .inr ?_⟩
    rw [htypeJ, splitElemType_congr e (congrArg icCoe hw) hβu' hβu'', hmul,
      splitElemType_congr e rfl hαu hαu', ← htypeI]
  · obtain ⟨hαu'', hmul⟩ := splitElemType_mul_algMap_pow e hp w β hβu
    refine ⟨k, .inl ?_⟩
    rw [htypeI, splitElemType_congr e (congrArg icCoe hw) hαu' hαu'', hmul,
      splitElemType_congr e rfl hβu hβu', ← htypeJ]

private lemma split_eq_aux (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (I J : RankTwoIdeal K L p n) (hpr₁ : I.ideal.IsPrincipal) (hpr₂ : J.ideal.IsPrincipal)
    (hvert : idealVertex hdim hΔ hp I hpr₁ = idealVertex hdim hΔ hp J hpr₂) :
    I = J ↔ splitIdealType e I hpr₁ = splitIdealType e J hpr₂ := by
  refine ⟨fun h ↦ by subst h; rfl, fun htype ↦ ?_⟩
  obtain ⟨α, hα⟩ := hpr₁.principal; obtain ⟨β, hβ⟩ := hpr₂.principal
  have hαu := isUnit_of_ideal_eq_span hdim hp I hα
  have hβu := isUnit_of_ideal_eq_span hdim hp J hβ
  obtain ⟨hαu', htypeI⟩ := splitIdealType_eq_splitElemType e I hpr₁ hα
  obtain ⟨hβu', htypeJ⟩ := splitIdealType_eq_splitElemType e J hpr₂ hβ
  rcases generator_eq_unit_mul_pow_of_idealVertex_eq hdim hΔ hp I J hpr₁ hpr₂ hα hβ hvert with
    ⟨k, w, hw⟩ | ⟨k, w, hw⟩
  · obtain ⟨hβu'', hmul⟩ := splitElemType_mul_algMap_pow e hp w α hαu
    have hEq := (splitElemType_congr e (congrArg icCoe hw) hβu' hβu'').symm.trans
      (htypeJ.symm.trans (htype.symm.trans htypeI))
    rw [hmul, splitElemType_congr e rfl hαu hαu'] at hEq
    have hk0 : k = 0 := by have h1 := congrArg Prod.fst hEq; omega
    subst hk0; have hw' : β = (w : mainOrder K L p n) * α := by simpa using hw
    exact RankTwoIdeal.ext (by rw [hα, hβ, hw']; exact (ideal_span_unit_mul w α).symm)
  · obtain ⟨hαu'', hmul⟩ := splitElemType_mul_algMap_pow e hp w β hβu
    have hEq := (splitElemType_congr e (congrArg icCoe hw) hαu' hαu'').symm.trans
      (htypeI.symm.trans (htype.trans htypeJ))
    rw [hmul, splitElemType_congr e rfl hβu hβu'] at hEq
    have hk0 : k = 0 := by have h1 := congrArg Prod.fst hEq; omega
    subst hk0; have hw' : α = (w : mainOrder K L p n) * β := by simpa using hw
    exact RankTwoIdeal.ext (by rw [hα, hβ, hw']; exact ideal_span_unit_mul w β)

private lemma split_exists_min_type_aux (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (splitVertexTypeSetAux hdim hΔ e hp n x).Nonempty) :
    ∃ ω₀ ∈ splitVertexTypeSetAux hdim hΔ e hp n x,
      ∀ ω ∈ splitVertexTypeSetAux hdim hΔ e hp n x, ω₀.1 ≤ ω.1 ∧ ω₀.2 ≤ ω.2 := by
  obtain ⟨ω₀, hω₀, hω₀_fst⟩ := Nat.sInf_mem (hx.image Prod.fst)
  refine ⟨ω₀, hω₀, fun ω hω ↦ ?_⟩
  have hle₁ : ω₀.1 ≤ ω.1 := by rw [hω₀_fst]; exact Nat.sInf_le ⟨ω, hω, rfl⟩
  obtain ⟨I₀, hpr₀, hI₀x, hI₀t⟩ := hω₀; obtain ⟨I, hpr, hIx, hIt⟩ := hω
  rcases split_type_congr_aux hdim hΔ e hp I₀ I hpr₀ hpr (hI₀x.trans hIx.symm) with
    ⟨k, hk | hk⟩
  · rw [hI₀t, hIt] at hk
    have hk0 : k = 0 := by have h1 := congrArg Prod.fst hk; omega
    simp [hk, hk0]
  · rw [hI₀t, hIt] at hk; rw [hk]; exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private def splitSourceTypeAux (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) : ℕ × ℕ :=
  let S := splitVertexTypeSetAux hdim hΔ e hp n x
  (sInf (Prod.fst '' S), sInf (Prod.snd '' S))

private lemma splitSourceTypeAux_eq_of_mem_le (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    {ω₀ : ℕ × ℕ} (hmem : ω₀ ∈ splitVertexTypeSetAux hdim hΔ e hp n x)
    (hmin : ∀ ω ∈ splitVertexTypeSetAux hdim hΔ e hp n x, ω₀.1 ≤ ω.1 ∧ ω₀.2 ≤ ω.2) :
    splitSourceTypeAux hdim hΔ e hp n x = ω₀ := by
  have hne₁ : (Prod.fst '' splitVertexTypeSetAux hdim hΔ e hp n x).Nonempty :=
    ⟨ω₀.1, ω₀, hmem, rfl⟩
  have hne₂ : (Prod.snd '' splitVertexTypeSetAux hdim hΔ e hp n x).Nonempty :=
    ⟨ω₀.2, ω₀, hmem, rfl⟩
  refine Prod.ext (le_antisymm (Nat.sInf_le ⟨ω₀, hmem, rfl⟩) ?_)
      (le_antisymm (Nat.sInf_le ⟨ω₀, hmem, rfl⟩) ?_)
  · obtain ⟨ω, hω, hω1⟩ := Nat.sInf_mem hne₁
    change ω₀.1 ≤ sInf (Prod.fst '' splitVertexTypeSetAux hdim hΔ e hp n x)
    rw [← hω1]; exact (hmin ω hω).1
  · obtain ⟨ω, hω, hω2⟩ := Nat.sInf_mem hne₂
    change ω₀.2 ≤ sInf (Prod.snd '' splitVertexTypeSetAux hdim hΔ e hp n x)
    rw [← hω2]; exact (hmin ω hω).2

private lemma splitSourceTypeAux_mem (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (splitVertexTypeSetAux hdim hΔ e hp n x).Nonempty) :
    splitSourceTypeAux hdim hΔ e hp n x ∈ splitVertexTypeSetAux hdim hΔ e hp n x := by
  obtain ⟨ω₀, hmem, hmin⟩ := split_exists_min_type_aux hdim hΔ e hp n x hx
  rwa [splitSourceTypeAux_eq_of_mem_le hdim hΔ e hp n x hmem hmin]

private lemma splitSourceTypeAux_le (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) {ω : ℕ × ℕ}
    (hω : ω ∈ splitVertexTypeSetAux hdim hΔ e hp n x) :
    (splitSourceTypeAux hdim hΔ e hp n x).1 ≤ ω.1 ∧
      (splitSourceTypeAux hdim hΔ e hp n x).2 ≤ ω.2 :=
  ⟨Nat.sInf_le ⟨ω, hω, rfl⟩, Nat.sInf_le ⟨ω, hω, rfl⟩⟩

private lemma split_vertexTypeSet_eq_aux (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (splitVertexTypeSetAux hdim hΔ e hp n x).Nonempty) :
    splitVertexTypeSetAux hdim hΔ e hp n x =
      {ω : ℕ × ℕ | ∃ k : ℕ, ω = ((splitSourceTypeAux hdim hΔ e hp n x).1 + k,
        (splitSourceTypeAux hdim hΔ e hp n x).2 + k)} := by
  ext ω; constructor
  · rintro ⟨I, hpr, hIx, rfl⟩
    obtain ⟨I₀, hpr₀, hI₀x, hI₀t⟩ := splitSourceTypeAux_mem hdim hΔ e hp n x hx
    have hle := splitSourceTypeAux_le hdim hΔ e hp n x ⟨I, hpr, hIx, rfl⟩
    rcases split_type_congr_aux hdim hΔ e hp I I₀ hpr hpr₀ (hIx.trans hI₀x.symm) with
      ⟨k, hk | hk⟩
    · exact ⟨k, by rw [hk, hI₀t]⟩
    · refine ⟨0, ?_⟩; rw [hI₀t] at hk
      have hk0 : k = 0 := by have h1 := congrArg Prod.fst hk; omega
      subst hk0; simpa using hk.symm
  · rintro ⟨k, rfl⟩
    obtain ⟨I₀, hpr₀, hI₀x, hI₀t⟩ := splitSourceTypeAux_mem hdim hΔ e hp n x hx
    refine ⟨scalePrincipalIdeal hdim hp n k I₀ hpr₀,
      scalePrincipalIdeal_isPrincipal hdim hp n k I₀ hpr₀, ?_, ?_⟩
    · rw [idealVertex_scalePrincipalIdeal, hI₀x]
    · rw [splitIdealType_scalePrincipalIdeal, hI₀t]

/-- The set `ε(x)` of split types of principal rank-2 ideals of `𝒪_n` representing `x`. -/
def splitVertexTypeSet (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) : Set (ℕ × ℕ) :=
  splitVertexTypeSetAux hdim (splitDelta_adjoin_eq_top e hp) e hp n x

@[simp] theorem mem_splitVertexTypeSet_iff (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (ω : ℕ × ℕ) :
    ω ∈ splitVertexTypeSet hdim e hp n x ↔
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr = x ∧
          splitIdealType e I hpr = ω := Iff.rfl

theorem splitVertexTypeSet_nonempty_iff_mem_layer (hdim : Module.finrank K L = 2)
    (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    (splitVertexTypeSet hdim e hp n x).Nonempty ↔ x ∈ (splitBuildingBT e hp).layer n := by
  rw [split_idealVertex_mem_layer_iff hdim e hp n x]
  exact ⟨fun ⟨_, I, hpr, hI, _⟩ ↦ ⟨I, hpr, hI⟩,
    fun ⟨I, hpr, hI⟩ ↦ ⟨splitIdealType e I hpr, I, hpr, hI, rfl⟩⟩

/-- **Lemma 4 (`\label{lem: congruence of types}`, split case)**. -/
theorem split_type_congr_of_idealVertex_eq (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (I J : RankTwoIdeal K L p n)
    (hpr₁ : I.ideal.IsPrincipal) (hpr₂ : J.ideal.IsPrincipal)
    (hvert : idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr₁ =
      idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp J hpr₂) :
    ∃ k : ℕ,
      splitIdealType e I hpr₁ =
          ((splitIdealType e J hpr₂).1 + k, (splitIdealType e J hpr₂).2 + k) ∨
        splitIdealType e J hpr₂ =
          ((splitIdealType e I hpr₁).1 + k, (splitIdealType e I hpr₁).2 + k) :=
  split_type_congr_aux hdim (splitDelta_adjoin_eq_top e hp) e hp I J hpr₁ hpr₂ hvert

/-- **Lemma 5 (`\label{lem: equal type an vertex implies equal}`, split case)**. -/
theorem split_eq_of_idealVertex_eq_of_type_eq (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (I J : RankTwoIdeal K L p n)
    (hpr₁ : I.ideal.IsPrincipal) (hpr₂ : J.ideal.IsPrincipal)
    (hvert : idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr₁ =
      idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp J hpr₂) :
    I = J ↔ splitIdealType e I hpr₁ = splitIdealType e J hpr₂ :=
  split_eq_aux hdim (splitDelta_adjoin_eq_top e hp) e hp I J hpr₁ hpr₂ hvert

/-- Definition 17 (split case): `I₁ ≤ I₂` iff `idealVertex I₁ = idealVertex I₂` and
`splitIdealType e I₁ ≤ splitIdealType e I₂` coordinatewise. -/
def splitIdealTypeLE (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (I₁ : RankTwoIdeal K L p n) (hpr₁ : I₁.ideal.IsPrincipal)
    (I₂ : RankTwoIdeal K L p n) (hpr₂ : I₂.ideal.IsPrincipal) : Prop :=
  idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₁ hpr₁ =
      idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₂ hpr₂ ∧
    (splitIdealType e I₁ hpr₁).1 ≤ (splitIdealType e I₂ hpr₂).1 ∧
    (splitIdealType e I₁ hpr₁).2 ≤ (splitIdealType e I₂ hpr₂).2

@[simp] theorem splitIdealTypeLE_iff (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (I₁ : RankTwoIdeal K L p n)
    (hpr₁ : I₁.ideal.IsPrincipal) (I₂ : RankTwoIdeal K L p n) (hpr₂ : I₂.ideal.IsPrincipal) :
    splitIdealTypeLE hdim e hp I₁ hpr₁ I₂ hpr₂ ↔
      idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₁ hpr₁ =
          idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₂ hpr₂ ∧
        (splitIdealType e I₁ hpr₁).1 ≤ (splitIdealType e I₂ hpr₂).1 ∧
        (splitIdealType e I₁ hpr₁).2 ≤ (splitIdealType e I₂ hpr₂).2 := Iff.rfl

/-- **Proposition 20(a) (`\label{prop: source type}`, split case)**. -/
theorem split_idealTypeLE_partialOrder (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (∀ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        splitIdealTypeLE hdim e hp I hpr I hpr) ∧
      (∀ (I₁ : RankTwoIdeal K L p n) (hpr₁ : I₁.ideal.IsPrincipal)
        (I₂ : RankTwoIdeal K L p n) (hpr₂ : I₂.ideal.IsPrincipal)
        (I₃ : RankTwoIdeal K L p n) (hpr₃ : I₃.ideal.IsPrincipal),
        splitIdealTypeLE hdim e hp I₁ hpr₁ I₂ hpr₂ →
        splitIdealTypeLE hdim e hp I₂ hpr₂ I₃ hpr₃ →
        splitIdealTypeLE hdim e hp I₁ hpr₁ I₃ hpr₃) ∧
      (∀ (I₁ : RankTwoIdeal K L p n) (hpr₁ : I₁.ideal.IsPrincipal)
        (I₂ : RankTwoIdeal K L p n) (hpr₂ : I₂.ideal.IsPrincipal),
        splitIdealTypeLE hdim e hp I₁ hpr₁ I₂ hpr₂ →
        splitIdealTypeLE hdim e hp I₂ hpr₂ I₁ hpr₁ → I₁ = I₂) :=
  ⟨fun _ _ ↦ ⟨rfl, le_rfl, le_rfl⟩,
    fun _ _ _ _ _ _ h₁₂ h₂₃ ↦ ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩,
    fun I₁ hpr₁ I₂ hpr₂ h₁₂ h₂₁ ↦ (split_eq_of_idealVertex_eq_of_type_eq hdim e hp I₁ I₂ hpr₁ hpr₂
      h₁₂.1).mpr (Prod.ext (le_antisymm h₁₂.2.1 h₂₁.2.1) (le_antisymm h₁₂.2.2 h₂₁.2.2))⟩

/-- **Proposition 20(b) (`\label{prop: source type}`, split case)**. -/
theorem split_idealTypeLE_total_on_fiber (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} {x : BruhatTits.LatticeVertex 𝒪[K] K 2}
    {I₁ I₂ : RankTwoIdeal K L p n} {hpr₁ : I₁.ideal.IsPrincipal} {hpr₂ : I₂.ideal.IsPrincipal}
    (h₁ : idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₁ hpr₁ = x)
    (h₂ : idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₂ hpr₂ = x) :
    splitIdealTypeLE hdim e hp I₁ hpr₁ I₂ hpr₂ ∨
      splitIdealTypeLE hdim e hp I₂ hpr₂ I₁ hpr₁ := by
  rcases split_type_congr_of_idealVertex_eq hdim e hp I₁ I₂ hpr₁ hpr₂ (h₁.trans h₂.symm) with
    ⟨k, hk | hk⟩
  · right; refine ⟨h₂.trans h₁.symm, ?_, ?_⟩ <;> rw [hk] <;> exact Nat.le_add_right _ k
  · left; refine ⟨h₁.trans h₂.symm, ?_, ?_⟩ <;> rw [hk] <;> exact Nat.le_add_right _ k

/-- **Proposition 20(c) (`\label{prop: source type}`, split case)**. -/
theorem split_existsUnique_min_on_fiber (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (splitVertexTypeSet hdim e hp n x).Nonempty) :
    ∃! I₀ : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal},
      idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I₀.1 I₀.2 = x ∧
        ∀ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
          idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I hpr = x →
            splitIdealTypeLE hdim e hp I₀.1 I₀.2 I hpr := by
  obtain ⟨ω₀, ⟨I₀, hpr₀, hx₀, ht₀⟩, hmin⟩ :=
    split_exists_min_type_aux hdim (splitDelta_adjoin_eq_top e hp) e hp n x hx
  refine ⟨⟨I₀, hpr₀⟩, ⟨hx₀, fun I hpr hxI ↦ ⟨hx₀.trans hxI.symm, ?_⟩⟩, ?_⟩
  · rw [ht₀]; exact hmin _ ⟨I, hpr, hxI, rfl⟩
  · rintro ⟨I₁, hpr₁⟩ ⟨hx₁, hmin₁⟩
    exact Subtype.ext ((split_idealTypeLE_partialOrder hdim e hp n).2.2 I₁ hpr₁ I₀ hpr₀
      (hmin₁ I₀ hpr₀ hx₀) ⟨hx₀.trans hx₁.symm, by rw [ht₀]; exact hmin _ ⟨I₁, hpr₁, hx₁, rfl⟩⟩)

/-- **Definition 18 (`\label{def: source}`, split case)**: coordinatewise `sInf` on `ε(x)`. -/
def splitSourceType (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) : ℕ × ℕ :=
  splitSourceTypeAux hdim (splitDelta_adjoin_eq_top e hp) e hp n x

theorem splitSourceType_def (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    splitSourceType hdim e hp n x =
      (sInf (Prod.fst '' splitVertexTypeSet hdim e hp n x),
        sInf (Prod.snd '' splitVertexTypeSet hdim e hp n x)) := by rfl

theorem splitSourceType_mem (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (splitVertexTypeSet hdim e hp n x).Nonempty) :
    splitSourceType hdim e hp n x ∈ splitVertexTypeSet hdim e hp n x :=
  splitSourceTypeAux_mem hdim (splitDelta_adjoin_eq_top e hp) e hp n x hx

theorem splitSourceType_le (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) {ω : ℕ × ℕ}
    (hω : ω ∈ splitVertexTypeSet hdim e hp n x) :
    (splitSourceType hdim e hp n x).1 ≤ ω.1 ∧ (splitSourceType hdim e hp n x).2 ≤ ω.2 :=
  splitSourceTypeAux_le hdim (splitDelta_adjoin_eq_top e hp) e hp n x hω

theorem splitSourceType_eq_iff (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (splitVertexTypeSet hdim e hp n x).Nonempty) (ω₀ : ℕ × ℕ) :
    splitSourceType hdim e hp n x = ω₀ ↔
      ω₀ ∈ splitVertexTypeSet hdim e hp n x ∧
        ∀ ω ∈ splitVertexTypeSet hdim e hp n x, ω₀.1 ≤ ω.1 ∧ ω₀.2 ≤ ω.2 :=
  ⟨fun h ↦ h ▸ ⟨splitSourceType_mem hdim e hp n x hx,
      fun _ hω ↦ splitSourceType_le hdim e hp n x hω⟩,
    fun ⟨hmem, hmin⟩ ↦ splitSourceTypeAux_eq_of_mem_le hdim (splitDelta_adjoin_eq_top e hp) e hp
      n x hmem hmin⟩

/-- **Theorem 16 (`\label{thm:structure of types at x}`, split case)**. -/
theorem split_vertexTypeSet_eq (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2)
    (hx : (splitVertexTypeSet hdim e hp n x).Nonempty) :
    splitVertexTypeSet hdim e hp n x =
      {ω : ℕ × ℕ | ∃ k : ℕ, ω = ((splitSourceType hdim e hp n x).1 + k,
        (splitSourceType hdim e hp n x).2 + k)} :=
  split_vertexTypeSet_eq_aux hdim (splitDelta_adjoin_eq_top e hp) e hp n x hx

theorem split_vertexTypeSet_eq_of_mem_layer (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {x : BruhatTits.LatticeVertex 𝒪[K] K 2}
    (hx : x ∈ (splitBuildingBT e hp).layer n) :
    splitVertexTypeSet hdim e hp n x =
      {ω : ℕ × ℕ | ∃ k : ℕ, ω = ((splitSourceType hdim e hp n x).1 + k,
        (splitSourceType hdim e hp n x).2 + k)} :=
  split_vertexTypeSet_eq hdim e hp n x
    ((splitVertexTypeSet_nonempty_iff_mem_layer hdim e hp n x).mpr hx)

/-- **Definition 19 (`\label{def: coordinates}`, split case)**. -/
def splitVertexTypeCoords (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    BruhatTits.LatticeVertex 𝒪[K] K 2 × (ℕ × ℕ) :=
  (idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2, splitIdealType e I.1 I.2)

theorem splitVertexTypeCoords_def (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    splitVertexTypeCoords hdim e hp n I =
      (idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2,
        splitIdealType e I.1 I.2) := by rfl

@[simp] theorem splitVertexTypeCoords_fst (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    (splitVertexTypeCoords hdim e hp n I).1 =
      idealVertex hdim (splitDelta_adjoin_eq_top e hp) hp I.1 I.2 := by rfl

@[simp] theorem splitVertexTypeCoords_snd (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    (splitVertexTypeCoords hdim e hp n I).2 = splitIdealType e I.1 I.2 := by rfl

/-- **Injectivity of split vertex-type coordinates (Lemma 5)**. -/
theorem splitVertexTypeCoords_injective (hdim : Module.finrank K L = 2) (e : L ≃ₐ[K] K × K)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    Function.Injective (splitVertexTypeCoords hdim e hp n) := fun I₁ I₂ h ↦
  Subtype.ext ((split_eq_of_idealVertex_eq_of_type_eq hdim e hp I₁.1 I₂.1 I₁.2 I₂.2
    (congrArg Prod.fst h)).mpr (congrArg Prod.snd h))

end SplitVertexTypes

/-! ### 7. Unified `QuadType` bridge and Theorem 16 -/

section UnifiedBridge

/-- Unified translation vector `\vec{e}(L/K) : QuadType`. -/
def quadTranslationVector (K : Type u) (L : Type v) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L]
    [Module.Finite K L] (_ : Module.finrank K L = 2) : QuadType := by
  classical
  exact if hL : IsField L then
    let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    nonsplitTranslationVector K L
  else splitTranslationVector

/-- Unified inertia vector `\vec{f}(L/K) : QuadType`. -/
def quadInertiaVector (K : Type u) (L : Type v) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] [Module.Finite K L]
    (_ : Module.finrank K L = 2) : QuadType := by
  classical
  exact if hL : IsField L then
    let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    nonsplitInertiaVector K L
  else splitInertiaVector

variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] [Module.Finite K L]

theorem quadTranslationVector_of_isField (hdim : Module.finrank K L = 2) (hL : IsField L) :
    quadTranslationVector K L hdim =
      let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.algebraicExtension_valuativeExtension K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      nonsplitTranslationVector K L := by dsimp only [quadTranslationVector]; split_ifs; rfl

theorem quadTranslationVector_of_not_isField (hdim : Module.finrank K L = 2) (hL : ¬ IsField L) :
    quadTranslationVector K L hdim = splitTranslationVector := by
  dsimp only [quadTranslationVector]; split_ifs; rfl

theorem quadInertiaVector_of_isField (hdim : Module.finrank K L = 2) (hL : IsField L) :
    quadInertiaVector K L hdim =
      let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.algebraicExtension_valuativeExtension K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      nonsplitInertiaVector K L := by dsimp only [quadInertiaVector]; split_ifs; rfl

theorem quadInertiaVector_of_not_isField (hdim : Module.finrank K L = 2) (hL : ¬ IsField L) :
    quadInertiaVector K L hdim = splitInertiaVector := by
  dsimp only [quadInertiaVector]; split_ifs; rfl

variable [IsReduced L]

/-- Unified `QuadType` ideal type `ε(I)` for a principal rank-2 ideal `I` of `𝒪_n`. -/
def quadIdealType (hdim : Module.finrank K L = 2) {p : 𝒪[K]} {n : ℕ}
    (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) : QuadType := by
  classical
  exact if hL : IsField L then
    let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    QuadType.nonsplit (nonsplitIdealType I hpr)
  else
    let e := (algEquiv_prod_of_not_isField hdim hL).some
    let ω := splitIdealType e I hpr
    QuadType.split ω.1 ω.2

/-- Unified `QuadType` vertex type set `ε(x)` (Definition 16). -/
def quadVertexTypeSet (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) : Set QuadType :=
  {ω : QuadType | ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
    idealVertex hdim hΔ hp I hpr = x ∧ quadIdealType hdim I hpr = ω}

/-- Unified `QuadType` source type `ω(x)` at a vertex `x` (Definition 18). -/
def quadSourceType (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) : QuadType := by
  classical
  exact if hL : IsField L then
    let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    QuadType.nonsplit (nonsplitSourceType hdim hΔ hp n x)
  else
    let e := (algEquiv_prod_of_not_isField hdim hL).some
    let ω := splitSourceTypeAux hdim hΔ e hp n x
    QuadType.split ω.1 ω.2

/-- Unified `QuadType` vertex-type coordinates `(idealVertex I, quadIdealType I)`. -/
def quadVertexTypeCoords (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    BruhatTits.LatticeVertex 𝒪[K] K 2 × QuadType :=
  (idealVertex hdim hΔ hp I.1 I.2, quadIdealType hdim I.1 I.2)

@[simp] theorem mem_quadVertexTypeSet_iff (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) (ω : QuadType) :
    ω ∈ quadVertexTypeSet hdim hΔ hp n x ↔
      ∃ (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal),
        idealVertex hdim hΔ hp I hpr = x ∧ quadIdealType hdim I hpr = ω := Iff.rfl

@[simp] theorem quadVertexTypeCoords_fst (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    (quadVertexTypeCoords hdim hΔ hp n I).1 = idealVertex hdim hΔ hp I.1 I.2 := by rfl

@[simp] theorem quadVertexTypeCoords_snd (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (I : {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal}) :
    (quadVertexTypeCoords hdim hΔ hp n I).2 = quadIdealType hdim I.1 I.2 := by rfl

theorem quadIdealType_of_isField (hdim : Module.finrank K L = 2) (hL : IsField L) {p : 𝒪[K]}
    {n : ℕ} (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    quadIdealType hdim I hpr =
      let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.algebraicExtension_valuativeExtension K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      .nonsplit (nonsplitIdealType I hpr) := by dsimp only [quadIdealType]; split_ifs; rfl

theorem quadIdealType_of_not_isField (hdim : Module.finrank K L = 2) (hL : ¬ IsField L)
    {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n) (hpr : I.ideal.IsPrincipal) :
    let ω := splitIdealType (algEquiv_prod_of_not_isField hdim hL).some I hpr
    quadIdealType hdim I hpr = .split ω.1 ω.2 := by dsimp only [quadIdealType]; split_ifs; rfl

theorem quadSourceType_of_isField (hdim : Module.finrank K L = 2) (hL : IsField L)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (x : BruhatTits.LatticeVertex 𝒪[K] K 2) :
    quadSourceType hdim hΔ hp n x =
      let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.algebraicExtension_valuativeExtension K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      .nonsplit (nonsplitSourceType hdim hΔ hp n x) := by
    dsimp only [quadSourceType]; split_ifs; rfl

private lemma quad_isField_summary (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (hL : IsField L) :
    Function.Injective (quadVertexTypeCoords hdim hΔ hp n) ∧
      (∀ x, (quadVertexTypeSet hdim hΔ hp n x).Nonempty →
        quadSourceType hdim hΔ hp n x ∈ quadVertexTypeSet hdim hΔ hp n x) ∧
      (∀ x ω, ω ∈ quadVertexTypeSet hdim hΔ hp n x → quadSourceType hdim hΔ hp n x ≤ ω) ∧
      (∀ x, (quadVertexTypeSet hdim hΔ hp n x).Nonempty →
        quadVertexTypeSet hdim hΔ hp n x =
          {ω : QuadType | ∃ k : ℕ, ω = quadSourceType hdim hΔ hp n x +
            (quadTranslationVector K L hdim).nsmul k}) := by
  let _ := hL.toField
  let _ := TauCeti.algebraicExtensionValuativeRel K L
  let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
  have _ := TauCeti.algebraicExtension_valuativeExtension K L
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
  refine ⟨fun I₁ I₂ h ↦ ?_, fun x hx ↦ ?_, fun x ω hω ↦ ?_, fun x hx ↦ ?_⟩
  · have hv : idealVertex hdim hΔ hp I₁.1 I₁.2 = idealVertex hdim hΔ hp I₂.1 I₂.2 :=
      congrArg Prod.fst h
    have ht : quadIdealType hdim I₁.1 I₁.2 = quadIdealType hdim I₂.1 I₂.2 := congrArg Prod.snd h
    rw [quadIdealType_of_isField hdim hL, quadIdealType_of_isField hdim hL] at ht
    exact Subtype.ext ((nonsplit_eq_of_idealVertex_eq_of_type_eq hdim hΔ hp I₁.1 I₂.1 I₁.2 I₂.2
      hv).mpr (QuadType.nonsplit.inj ht))
  · obtain ⟨_, I, hpr, hIx, _⟩ := hx
    obtain ⟨I₀, hpr₀, hI₀x, hI₀t⟩ := nonsplitSourceType_mem hdim hΔ hp n x ⟨_, I, hpr, hIx, rfl⟩
    exact ⟨I₀, hpr₀, hI₀x, (quadIdealType_of_isField hdim hL I₀ hpr₀).trans
      ((congrArg QuadType.nonsplit hI₀t).trans
        (quadSourceType_of_isField hdim hL hΔ hp n x).symm)⟩
  · obtain ⟨I, hpr, hIx, rfl⟩ := hω
    rw [quadSourceType_of_isField hdim hL, quadIdealType_of_isField hdim hL,
      QuadType.nonsplit_le_nonsplit]
    exact nonsplitSourceType_le hdim hΔ hp n x ⟨I, hpr, hIx, rfl⟩
  · have hx' : (nonsplitVertexTypeSet hdim hΔ hp n x).Nonempty := by
      obtain ⟨_, I, hpr, hIx, _⟩ := hx; exact ⟨_, I, hpr, hIx, rfl⟩
    have hset : quadVertexTypeSet hdim hΔ hp n x =
        QuadType.nonsplit '' nonsplitVertexTypeSet hdim hΔ hp n x := by
      ext ω
      simp only [mem_quadVertexTypeSet_iff, Set.mem_image, mem_nonsplitVertexTypeSet_iff,
        quadIdealType_of_isField hdim hL]
      exact ⟨fun ⟨I, hpr, hIx, hIt⟩ ↦ ⟨_, ⟨I, hpr, hIx, rfl⟩, hIt⟩,
        fun ⟨_, ⟨I, hpr, hIx, rfl⟩, hIt⟩ ↦ ⟨I, hpr, hIx, hIt⟩⟩
    rw [hset, nonsplit_vertexTypeSet_eq hdim hΔ hp n x hx']
    ext ω
    simp only [Set.mem_image, Set.mem_ofPred_eq, quadSourceType_of_isField hdim hL,
      quadTranslationVector_of_isField hdim hL, nonsplitTranslationVector_def,
      QuadType.nsmul_nonsplit, QuadType.nonsplit_add_nonsplit]
    exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k, h.symm⟩, fun ⟨k, h⟩ ↦ ⟨_, ⟨k, rfl⟩, h.symm⟩⟩

private lemma quad_not_isField_summary (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (hL : ¬ IsField L) :
    Function.Injective (quadVertexTypeCoords hdim hΔ hp n) ∧
      (∀ x, (quadVertexTypeSet hdim hΔ hp n x).Nonempty →
        quadSourceType hdim hΔ hp n x ∈ quadVertexTypeSet hdim hΔ hp n x) ∧
      (∀ x ω, ω ∈ quadVertexTypeSet hdim hΔ hp n x → quadSourceType hdim hΔ hp n x ≤ ω) ∧
      (∀ x, (quadVertexTypeSet hdim hΔ hp n x).Nonempty →
        quadVertexTypeSet hdim hΔ hp n x =
          {ω : QuadType | ∃ k : ℕ, ω = quadSourceType hdim hΔ hp n x +
            (quadTranslationVector K L hdim).nsmul k}) := by
  let e := (algEquiv_prod_of_not_isField hdim hL).some
  have hsrc : ∀ x, quadSourceType hdim hΔ hp n x =
      .split (splitSourceTypeAux hdim hΔ e hp n x).1
        (splitSourceTypeAux hdim hΔ e hp n x).2 := by
    intro x; dsimp only [quadSourceType]; split_ifs; rfl
  refine ⟨fun I₁ I₂ h ↦ ?_, fun x hx ↦ ?_, fun x ω hω ↦ ?_, fun x hx ↦ ?_⟩
  · have hv : idealVertex hdim hΔ hp I₁.1 I₁.2 = idealVertex hdim hΔ hp I₂.1 I₂.2 :=
      congrArg Prod.fst h
    have ht : quadIdealType hdim I₁.1 I₁.2 = quadIdealType hdim I₂.1 I₂.2 := congrArg Prod.snd h
    rw [quadIdealType_of_not_isField hdim hL, quadIdealType_of_not_isField hdim hL] at ht
    have hs := QuadType.split.inj ht
    exact Subtype.ext
      ((split_eq_aux hdim hΔ e hp I₁.1 I₂.1 I₁.2 I₂.2 hv).mpr (Prod.ext hs.1 hs.2))
  · obtain ⟨_, I, hpr, hIx, _⟩ := hx
    obtain ⟨I₀, hpr₀, hI₀x, hI₀t⟩ := splitSourceTypeAux_mem hdim hΔ e hp n x ⟨_, I, hpr, hIx, rfl⟩
    rw [hsrc]
    exact ⟨I₀, hpr₀, hI₀x, by rw [quadIdealType_of_not_isField hdim hL, hI₀t]⟩
  · obtain ⟨I, hpr, hIx, rfl⟩ := hω
    rw [hsrc, quadIdealType_of_not_isField hdim hL, QuadType.split_le_split]
    exact splitSourceTypeAux_le hdim hΔ e hp n x ⟨I, hpr, hIx, rfl⟩
  · have hx' : (splitVertexTypeSetAux hdim hΔ e hp n x).Nonempty := by
      obtain ⟨_, I, hpr, hIx, _⟩ := hx; exact ⟨_, I, hpr, hIx, rfl⟩
    have hset : quadVertexTypeSet hdim hΔ hp n x =
        (fun ω : ℕ × ℕ ↦ QuadType.split ω.1 ω.2) ''
          splitVertexTypeSetAux hdim hΔ e hp n x := by
      ext ω
      simp only [mem_quadVertexTypeSet_iff, Set.mem_image, quadIdealType_of_not_isField hdim hL]
      exact ⟨fun ⟨I, hpr, hIx, hIt⟩ ↦ ⟨splitIdealType e I hpr, ⟨I, hpr, hIx, rfl⟩, hIt⟩,
        fun ⟨_, ⟨I, hpr, hIx, rfl⟩, hIt⟩ ↦ ⟨I, hpr, hIx, hIt⟩⟩
    rw [hset, split_vertexTypeSet_eq_aux hdim hΔ e hp n x hx']
    ext ω
    simp only [Set.mem_image, Set.mem_ofPred_eq, hsrc,
      quadTranslationVector_of_not_isField hdim hL,
      splitTranslationVector_def, QuadType.nsmul_split, QuadType.split_add_split, mul_one]
    exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k, h.symm⟩, fun ⟨k, h⟩ ↦ ⟨_, ⟨k, rfl⟩, h.symm⟩⟩

/-- **Injectivity of unified `QuadType` vertex-type coordinates (Lemma 5)**. -/
theorem quadVertexTypeCoords_injective (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) :
    Function.Injective (quadVertexTypeCoords hdim hΔ hp n) :=
  (em (IsField L)).elim (fun hL ↦ (quad_isField_summary hdim hΔ hp n hL).1)
    (fun hL ↦ (quad_not_isField_summary hdim hΔ hp n hL).1)

theorem quadSourceType_mem (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) (hx : (quadVertexTypeSet hdim hΔ hp n x).Nonempty) :
    quadSourceType hdim hΔ hp n x ∈ quadVertexTypeSet hdim hΔ hp n x :=
  (em (IsField L)).elim (fun hL ↦ (quad_isField_summary hdim hΔ hp n hL).2.1 x hx)
    (fun hL ↦ (quad_not_isField_summary hdim hΔ hp n hL).2.1 x hx)

theorem quadSourceType_le (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) {ω : QuadType}
    (hω : ω ∈ quadVertexTypeSet hdim hΔ hp n x) :
    quadSourceType hdim hΔ hp n x ≤ ω :=
  (em (IsField L)).elim (fun hL ↦ (quad_isField_summary hdim hΔ hp n hL).2.2.1 x ω hω)
    (fun hL ↦ (quad_not_isField_summary hdim hΔ hp n hL).2.2.1 x ω hω)

/-- **Unified `QuadType` Theorem 16**:
`ε(x) = {ω(x) + k • vec(e) | k : ℕ}`. -/
theorem quad_vertexTypeSet_eq (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (x : BruhatTits.LatticeVertex 𝒪[K] K 2) (hx : (quadVertexTypeSet hdim hΔ hp n x).Nonempty) :
    quadVertexTypeSet hdim hΔ hp n x =
      {ω : QuadType | ∃ k : ℕ, ω = quadSourceType hdim hΔ hp n x +
        (quadTranslationVector K L hdim).nsmul k} :=
  (em (IsField L)).elim (fun hL ↦ (quad_isField_summary hdim hΔ hp n hL).2.2.2 x hx)
    (fun hL ↦ (quad_not_isField_summary hdim hΔ hp n hL).2.2.2 x hx)

end UnifiedBridge

end Papers.arxiv_2601_08365
