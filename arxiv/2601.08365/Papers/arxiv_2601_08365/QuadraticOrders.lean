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

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Norm.Quadratic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.Unramified.Quadratic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.NormTrace.Prod

/-!
# Quadratic Orders, Generators, and the Traveling Map

Formalizes Sections 4.1–4.2 and generator characterizations (Propositions 10, 14 repaired with
counterexample, and 16) of Malors Espinosa and Zander Karaganis, *Impacted Buildings for
$\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), over a nonarchimedean local field $K$ (and $K =
\mathbb{Q}_2$ in the dyadic counterexample), under standard Lean axioms.

* **Trichotomy** (`localField_quadratic_dichotomy`, `algEquiv_prod_of_not_isField`,
  `quadraticAlgebra_trichotomy`): 2-dim reduced $K$-algebras are unramified, totally ramified, or
  $K \times K$.
* **Integral closure & monogenicity** (`integralClosureProdEquiv`,
  `exists_integralClosure_adjoin_eq_top`, `integralClosureBasis`, `ambientBasis`).
* **Special generators** (`ramified_uniformizer_generator`, `unramified_nonsquare_unit_generator`,
  `not_exists_sq_mem_integerRing_adjoin_eq_top_unramifiedQuadratic`,
  `split_uniformizer_generator`).
* **Main sequence & lattices** (`mainOrder`, `mainOrder_eq_of_irreducible`, `mainOrderBasis`,
  `isLocalRing_mainOrder`, `relIndex_mainOrder_succ`, `latticeOrder`, `latticeOrderBasis`).
* **Rank-2 ideals & Theorem 3** (`RankTwoIdeal`, `finite_quotient_iff_exists_isUnit`,
  `finite_quotient_iff_finrank_eq_two`, `travelingMap`, `travelingMap_injective`,
  `mem_range_travelingMap_iff_not_isPrincipal`, `travelingMap_bijOn_nonPrincipal`).
-/

public section
noncomputable section

open Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace Papers.arxiv_2601_08365

private lemma coe_ne_zero {K : Type*} [Field K] [ValuativeRel K] {r : 𝒪[K]} (hr : r ≠ 0) :
    (r : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hr

private lemma algMap_int_eq {K L : Type*} [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (r : 𝒪[K]) : algebraMap 𝒪[K] L r = algebraMap K L (r : K) := rfl

private lemma isUnit_one_add_mem_max {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {m : 𝒪[K]} (hm : m ∈ 𝓂[K]) : IsUnit (1 + m) :=
  notMem_maximalIdeal.mp fun h ↦ Ideal.IsPrime.ne_top inferInstance
    (Ideal.eq_top_of_isUnit_mem _ (by simpa using 𝓂[K].sub_mem h hm : (1 : 𝒪[K]) ∈ 𝓂[K])
      isUnit_one)

/-! ### 1. Trichotomy of 2-dimensional reduced `K`-algebras -/

section FieldExtension

/-- A quadratic local field extension cannot be both unramified and totally ramified. -/
theorem not_isUnramified_and_isTotallyRamified {K L : Type*} [Field K] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    (hdim : Module.finrank K L = 2) :
    ¬ (TauCeti.IsUnramified K L ∧ TauCeti.IsTotallyRamified K L) := by
  rintro ⟨hu, hr⟩; have h1 := hu.ramificationIndex_eq_one
  have h2 := ((TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp hr).trans hdim
  omega

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- A quadratic field extension of nonarchimedean local fields is either unramified with
`(e, f) = (1, 2)` or totally ramified with `(e, f) = (2, 1)`. -/
theorem localField_quadratic_dichotomy (hdim : Module.finrank K L = 2) :
    (TauCeti.IsUnramified K L ∧ TauCeti.ramificationIndex K L = 1 ∧
        TauCeti.inertiaDegree K L = 2) ∨
      (TauCeti.IsTotallyRamified K L ∧ TauCeti.ramificationIndex K L = 2 ∧
        TauCeti.inertiaDegree K L = 1) := by
  have hef : TauCeti.ramificationIndex K L * TauCeti.inertiaDegree K L = 2 := by
    rw [TauCeti.ramificationIndex_mul_inertiaDegree, hdim]
  have hpos := TauCeti.ramificationIndex_pos (K := K) (L := L)
  have hle := Nat.le_of_dvd (by decide) ⟨TauCeti.inertiaDegree K L, hef.symm⟩
  rcases (by omega : TauCeti.ramificationIndex K L = 1 ∨
      TauCeti.ramificationIndex K L = 2) with h | h
  · exact Or.inl ⟨(TauCeti.isUnramified_iff_ramificationIndex_eq_one K L).mpr h, h, by nlinarith⟩
  · exact Or.inr ⟨(TauCeti.isTotallyRamified_iff_inertiaDegree_eq_one K L).mpr (by nlinarith),
      h, by nlinarith⟩

/-- In a quadratic local field extension, being unramified is equivalent to not being totally
ramified. -/
theorem isUnramified_iff_not_isTotallyRamified (hdim : Module.finrank K L = 2) :
    TauCeti.IsUnramified K L ↔ ¬ TauCeti.IsTotallyRamified K L :=
  ⟨fun hu hr ↦ not_isUnramified_and_isTotallyRamified hdim ⟨hu, hr⟩, fun hnr ↦
    (localField_quadratic_dichotomy (K := K) (L := L) hdim).elim And.left
      (fun ⟨hr, _⟩ ↦ absurd hr hnr)⟩

/-- In a quadratic local field extension, being totally ramified is equivalent to not being
unramified. -/
theorem isTotallyRamified_iff_not_isUnramified (hdim : Module.finrank K L = 2) :
    TauCeti.IsTotallyRamified K L ↔ ¬ TauCeti.IsUnramified K L := by
  rw [isUnramified_iff_not_isTotallyRamified hdim, not_not]

end FieldExtension

section ReducedAlgebra

private lemma nontrivial_of_finrank_eq_two {K L : Type*} [Field K] [Ring L] [Algebra K L]
    (hdim : Module.finrank K L = 2) : Nontrivial L := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  have : Module.finrank K L = 0 := Module.finrank_zero_of_subsingleton; omega

/-- A 2-dimensional reduced `K`-algebra that is not a field is `K`-algebra isomorphic to
`K × K`. -/
theorem algEquiv_prod_of_not_isField {K L : Type*} [Field K] [CommRing L] [IsReduced L]
    [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2) (hnf : ¬ IsField L) :
    Nonempty (L ≃ₐ[K] K × K) := by
  have : Nontrivial L := nontrivial_of_finrank_eq_two hdim
  obtain ⟨a, ha0, ha_nu⟩ : ∃ a : L, a ≠ 0 ∧ ¬ IsUnit a := by_contra fun h ↦ hnf (by
    push Not at h
    exact ⟨exists_pair_ne L, mul_comm, fun {a} ha ↦
      let ⟨u, hu⟩ := h a ha; ⟨(u⁻¹ : Lˣ), hu ▸ u.mul_inv⟩⟩)
  obtain ⟨b, hb0, hab⟩ : ∃ b : L, b ≠ 0 ∧ a * b = 0 := by_contra fun h ↦ ha_nu (by
    push Not at h
    obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).mpr
      fun x hx ↦ by_contra fun hx0 ↦ h x hx0 hx : Function.Injective (LinearMap.mulLeft K a)) 1
    exact isUnit_iff_exists_inv.mpr ⟨c, hc⟩)
  have ha2 : a ^ 2 ≠ 0 := fun h ↦ ha0 (eq_zero_of_pow_eq_zero h)
  have hli : LinearIndependent K ![a, b] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hc' : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
    have hm := congrArg (a * ·) hc'
    simp only [mul_add, mul_smul_comm, hab, smul_zero, add_zero, mul_zero, ← pow_two] at hm
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hm).resolve_right ha2
    rw [hc0, zero_smul, zero_add] at hc'
    fin_cases i <;> [exact hc0; exact (smul_eq_zero.mp hc').resolve_right hb0]
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  let e₁ : L := B.repr 1 0 • a; let e₂ : L := B.repr 1 1 • b
  have he_sum : e₁ + e₂ = 1 := by simpa [e₁, e₂, B, Fin.sum_univ_two] using B.sum_repr 1
  have he₁₂ : e₁ * e₂ = 0 := by simp only [e₁, e₂, smul_mul_smul_comm, hab, smul_zero]
  have he₁_sq : e₁ * e₁ = e₁ := by simpa [mul_add, he₁₂] using congrArg (e₁ * ·) he_sum
  have he₂_sq : e₂ * e₂ = e₂ := by simpa [add_mul, he₁₂] using congrArg (· * e₂) he_sum
  have he₁0 : e₁ ≠ 0 := fun h ↦ ha0 <| by
    simpa [h, e₂, mul_smul_comm, hab] using (congrArg (a * ·) he_sum).symm
  have he₂0 : e₂ ≠ 0 := fun h ↦ hb0 <| by
    simpa [h, e₁, smul_mul_assoc, hab] using (congrArg (· * b) he_sum).symm
  let φ : K × K →ₐ[K] L :=
    { toFun := fun p ↦ p.1 • e₁ + p.2 • e₂, map_one' := by simp [he_sum], map_zero' := by simp
      map_mul' := fun _ _ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm,
          he₁_sq, he₂_sq, he₁₂, mul_comm e₂ e₁, smul_zero, add_zero, zero_add]
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      commutes' := fun k ↦ by
        change k • e₁ + k • e₂ = _; rw [Algebra.algebraMap_eq_smul_one, ← he_sum, smul_add] }
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun p hp ↦ by
    have h1 := congrArg (e₁ * ·) hp; have h2 := congrArg (e₂ * ·) hp
    simp only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_add,
      mul_smul_comm, he₁_sq, he₁₂, mul_comm e₂ e₁, he₂_sq, smul_zero, add_zero, zero_add,
      mul_zero] at h1 h2
    ext <;> [exact (smul_eq_zero.mp h1).resolve_right he₁0;
      exact (smul_eq_zero.mp h2).resolve_right he₂0]
  exact ⟨(AlgEquiv.ofBijective φ ⟨hφ_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdim, Module.finrank_prod, Module.finrank_self]) (f := φ.toLinearMap)).mp
      hφ_inj⟩).symm⟩

/-- **Trichotomy of 2-dimensional reduced `K`-algebras**: `L` is either a field (unramified with
`(e, f) = (1, 2)` or totally ramified with `(e, f) = (2, 1)`) or isomorphic as a `K`-algebra
to `K × K`. -/
theorem quadraticAlgebra_trichotomy {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) :
    (∃ hL : IsField L,
        let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
        let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
        have _ := TauCeti.algebraicExtension_valuativeExtension K L
        have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
        (TauCeti.IsUnramified K L ∧ TauCeti.ramificationIndex K L = 1 ∧
            TauCeti.inertiaDegree K L = 2) ∨
          (TauCeti.IsTotallyRamified K L ∧ TauCeti.ramificationIndex K L = 2 ∧
            TauCeti.inertiaDegree K L = 1)) ∨
      Nonempty (L ≃ₐ[K] K × K) := by
  by_cases hL : IsField L
  · left; refine ⟨hL, ?_⟩
    let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    exact localField_quadratic_dichotomy (K := K) (L := L) hdim
  · exact Or.inr (algEquiv_prod_of_not_isField hdim hL)

/-- Every 2-dimensional reduced `K`-algebra is either a field or `K`-isomorphic to `K × K`. -/
theorem isField_or_nonempty_algEquiv_prod {K L : Type*} [Field K] [CommRing L] [IsReduced L]
    [Algebra K L] [Module.Finite K L] (hdim : Module.finrank K L = 2) :
    IsField L ∨ Nonempty (L ≃ₐ[K] K × K) :=
  (em (IsField L)).imp_right (algEquiv_prod_of_not_isField hdim)

end ReducedAlgebra

/-! ### 2. Integral closure `𝒪_L`, monogenicity, and split generator (Proposition 16) -/

section Monogenicity

section
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- An element of `K × K` lies in `integralClosure 𝒪[K] (K × K)` iff both coordinates lie in
`𝒪[K]`. -/
@[simp] theorem mem_integralClosure_prod_iff {x : K × K} :
    x ∈ integralClosure 𝒪[K] (K × K) ↔ x.1 ∈ 𝒪[K] ∧ x.2 ∈ 𝒪[K] := by
  have hi (z : K) : IsIntegral 𝒪[K] z ↔ z ∈ 𝒪[K] :=
    Valuation.Integers.isIntegral_iff_valuation_le_one (Valuation.integer.integers _) z
  refine ⟨fun hx ↦ ⟨(hi x.1).mp (hx.map (AlgHom.fst K K K |>.restrictScalars 𝒪[K])),
    (hi x.2).mp (hx.map (AlgHom.snd K K K |>.restrictScalars 𝒪[K]))⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [mem_integralClosure_iff, show x = algebraMap 𝒪[K] (K × K) ⟨x.1, h1⟩ * (1, 0) +
      algebraMap 𝒪[K] (K × K) ⟨x.2, h2⟩ * (0, 1) from Prod.ext (by simp [algMap_int_eq])
    (by simp [algMap_int_eq])]
  exact (isIntegral_algebraMap.mul ⟨X ^ 2 - X, by monicity!, by simp⟩).add
    (isIntegral_algebraMap.mul ⟨X ^ 2 - X, by monicity!, by simp⟩)

end

/-- The integral closure of `𝒪[K]` in `K × K` is `𝒪[K]`-algebra isomorphic to `𝒪[K] × 𝒪[K]`. -/
def integralClosureProdEquiv (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    integralClosure 𝒪[K] (K × K) ≃ₐ[𝒪[K]] 𝒪[K] × 𝒪[K] :=
  { toFun := fun x ↦ (⟨x.1.1, (mem_integralClosure_prod_iff.mp x.2).1⟩,
      ⟨x.1.2, (mem_integralClosure_prod_iff.mp x.2).2⟩)
    invFun := fun p ↦ ⟨((p.1 : K), (p.2 : K)), mem_integralClosure_prod_iff.mpr ⟨p.1.2, p.2.2⟩⟩
    left_inv := fun _ ↦ by ext <;> rfl, right_inv := fun _ ↦ by ext <;> rfl
    map_mul' := fun _ _ ↦ by ext <;> rfl, map_add' := fun _ _ ↦ by ext <;> rfl
    commutes' := fun _ ↦ by ext <;> rfl }

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

@[simp] theorem coe_integralClosureProdEquiv_apply (x : integralClosure 𝒪[K] (K × K)) :
    (((integralClosureProdEquiv K x).1 : 𝒪[K]) : K) = (x : K × K).1 ∧
      (((integralClosureProdEquiv K x).2 : 𝒪[K]) : K) = (x : K × K).2 := by exact ⟨rfl, rfl⟩

@[simp] theorem coe_integralClosureProdEquiv_symm_apply (p : 𝒪[K] × 𝒪[K]) :
    (((integralClosureProdEquiv K).symm p : integralClosure 𝒪[K] (K × K)) : K × K) =
      ((p.1 : K), (p.2 : K)) := by rfl

/-- **Proposition 16 (`prop: splitvalues of delta`)**: in the split algebra `K × K`, for any
uniformizer `p : 𝒪[K]`, the element `Δ = (1, p)` generates `integralClosure 𝒪[K] (K × K)` over
`𝒪[K]` and satisfies `Δ^2 - (p + 1) Δ + p = 0`. -/
theorem split_uniformizer_generator {p : 𝒪[K]} (hp : Irreducible p) :
    let Δ : integralClosure 𝒪[K] (K × K) := (integralClosureProdEquiv K).symm (1, p)
    Algebra.adjoin 𝒪[K] {Δ} = ⊤ ∧
      Δ ^ 2 - algebraMap 𝒪[K] _ (p + 1) * Δ + algebraMap 𝒪[K] _ p = 0 := by
  intro Δ
  have h1mp : IsUnit (1 - p) := by
    simpa [sub_eq_add_neg] using isUnit_one_add_mem_max
      (𝓂[K].neg_mem (hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self p))
  refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, Subtype.ext (by ext <;> simp [Δ, algMap_int_eq]; ring)⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (integralClosureProdEquiv K).symm.surjective x
  obtain ⟨u, hu⟩ := h1mp; let y : 𝒪[K] := (a - b) * (u⁻¹ : 𝒪[K]ˣ)
  have hy1p : y * (1 - p) = a - b := by dsimp [y]; rw [mul_assoc, ← hu, Units.inv_mul, mul_one]
  rw [show (integralClosureProdEquiv K).symm (a, b) =
      algebraMap 𝒪[K] _ (a - y) + algebraMap 𝒪[K] _ y * Δ from
    (integralClosureProdEquiv K).injective
      (Prod.ext (by simp [Δ]) (by simp [Δ]; linear_combination hy1p))]
  exact add_mem (algebraMap_mem _ _) (mul_mem (algebraMap_mem _ _) (Algebra.subset_adjoin rfl))

private lemma exists_integralClosure_adjoin_eq_top_of_isField {L : Type*} [CommRing L]
    [Algebra K L] (hL : IsField L) (hfin : Module.Finite K L) :
    ∃ Δ : integralClosure 𝒪[K] L, Algebra.adjoin 𝒪[K] {Δ} = ⊤ := by
  let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
  let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
  have _ := TauCeti.algebraicExtension_valuativeExtension K L
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
  obtain ⟨x, hx⟩ := TauCeti.exists_integerRing_adjoin_eq_top K L
  let e := TauCeti.integerRingEquivIntegralClosure K L
  refine ⟨e x, eq_top_iff.mpr fun y _ ↦ ?_⟩; obtain ⟨z, rfl⟩ := e.surjective y
  rw [← Set.image_singleton]
  exact (AlgHom.map_adjoin (e.toAlgHom : 𝒪[L] →ₐ[𝒪[K]] integralClosure 𝒪[K] L) {x}).symm ▸
    Subalgebra.mem_map.mpr ⟨z, hx.symm ▸ trivial, rfl⟩

/-- **Monogenicity of `𝒪_L`**: for every 2-dimensional reduced `K`-algebra `L`, the integral
closure `integralClosure 𝒪[K] L` is monogenic as an `𝒪[K]`-algebra. -/
theorem exists_integralClosure_adjoin_eq_top {L : Type*} [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) :
    ∃ Δ : integralClosure 𝒪[K] L, Algebra.adjoin 𝒪[K] {Δ} = ⊤ := by
  rcases isField_or_nonempty_algEquiv_prod (K := K) (L := L) hdim with hL | ⟨⟨e⟩⟩
  · exact exists_integralClosure_adjoin_eq_top_of_isField hL inferInstance
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    obtain ⟨hgen, -⟩ := split_uniformizer_generator (K := K) hϖ
    let Δ₀ : integralClosure 𝒪[K] (K × K) := (integralClosureProdEquiv K).symm (1, ϖ)
    let eInt := (e.restrictScalars 𝒪[K]).mapIntegralClosure
    refine ⟨eInt.symm Δ₀, eq_top_iff.mpr fun y _ ↦ ?_⟩
    rw [show Algebra.adjoin 𝒪[K] {eInt.symm Δ₀} =
      (Algebra.adjoin 𝒪[K] {Δ₀}).map eInt.symm.toAlgHom by simp [AlgHom.map_adjoin]]
    exact Subalgebra.mem_map.mpr ⟨eInt y, hgen.symm ▸ trivial, eInt.symm_apply_apply y⟩

section IntegralClosureAPI

variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

private lemma exists_nonzero_smul_mem_integralClosure (hdim : Module.finrank K L = 2) (x : L) :
    ∃ r : 𝒪[K], r ≠ 0 ∧ algebraMap K L (r : K) * x ∈ integralClosure 𝒪[K] L := by
  rcases isField_or_nonempty_algEquiv_prod (K := K) (L := L) hdim with hL | ⟨⟨e⟩⟩
  · let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    obtain ⟨r, hr0, hrx⟩ := TauCeti.exists_algebraMap_mul_mem_integerRing (K := K) (L := L) x
    refine ⟨r, hr0, ?_⟩; change _ ∈ (integralClosure 𝒪[K] L).toSubring
    rwa [← TauCeti.integerRing_eq_integralClosure K L]
  · have : IsFractionRing 𝒪[K] K :=
      Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
    obtain ⟨a₁, a₂, ha₂0, haeq⟩ := IsFractionRing.div_surjective (A := 𝒪[K]) (e x).1
    obtain ⟨b₁, b₂, hb₂0, hbeq⟩ := IsFractionRing.div_surjective (A := 𝒪[K]) (e x).2
    refine ⟨a₂ * b₂, mul_ne_zero (nonZeroDivisors.ne_zero ha₂0)
      (nonZeroDivisors.ne_zero hb₂0), ?_⟩
    have h1 : (algebraMap K (K × K) ((a₂ * b₂ : 𝒪[K]) : K) * e x).1 = ((b₂ * a₁ : 𝒪[K]) : K) := by
      have := coe_ne_zero (nonZeroDivisors.ne_zero ha₂0)
      change ((a₂ : K) * (b₂ : K)) * (e x).1 = (b₂ : K) * (a₁ : K)
      rw [← haeq]; simp only [Algebra.algebraMap_ofSubsemiring_apply]; field_simp
    have h2 : (algebraMap K (K × K) ((a₂ * b₂ : 𝒪[K]) : K) * e x).2 = ((a₂ * b₁ : 𝒪[K]) : K) := by
      have := coe_ne_zero (nonZeroDivisors.ne_zero hb₂0)
      change ((a₂ : K) * (b₂ : K)) * (e x).2 = (a₂ : K) * (b₁ : K)
      rw [← hbeq]; simp only [Algebra.algebraMap_ofSubsemiring_apply]; field_simp
    have hmem : e (algebraMap K L ((a₂ * b₂ : 𝒪[K]) : K) * x) ∈ integralClosure 𝒪[K] (K × K) := by
      rw [map_mul, AlgEquiv.commutes, mem_integralClosure_prod_iff, h1, h2]
      exact ⟨(b₂ * a₁).2, (a₂ * b₁).2⟩
    exact (AlgEquiv.coe_mapIntegralClosure (e.symm.restrictScalars 𝒪[K]) ⟨_, hmem⟩).trans
      (e.symm_apply_apply _) ▸ ((e.symm.restrictScalars 𝒪[K]).mapIntegralClosure ⟨_, hmem⟩).2

/-- The trace of any element in `integralClosure 𝒪[K] L` lies in `𝒪[K]`. -/
theorem trace_mem_integerRing_of_mem_integralClosure (hdim : Module.finrank K L = 2)
    {y : L} (hy : y ∈ integralClosure 𝒪[K] L) : Algebra.trace K L y ∈ 𝒪[K] := by
  rcases isField_or_nonempty_algEquiv_prod (K := K) (L := L) hdim with hL | ⟨⟨e⟩⟩
  · let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    have hyL : y ∈ 𝒪[L] := by rwa [TauCeti.integerRing_eq_integralClosure K L]
    rw [← TauCeti.coe_trace_integerRing (K := K) (L := L) ⟨y, hyL⟩]; exact SetLike.coe_mem _
  · let yp := (e.restrictScalars 𝒪[K]).mapIntegralClosure ⟨y, hy⟩
    have hmem : (e y).1 ∈ 𝒪[K] ∧ (e y).2 ∈ 𝒪[K] := mem_integralClosure_prod_iff.mp
      (AlgEquiv.coe_mapIntegralClosure (e.restrictScalars 𝒪[K]) ⟨y, hy⟩ ▸ yp.2)
    rw [← Algebra.trace_eq_of_algEquiv e y, Algebra.trace_prod_apply]
    simpa only [Algebra.trace_self, LinearMap.id_apply] using add_mem hmem.1 hmem.2

/-- The norm of any element in `integralClosure 𝒪[K] L` lies in `𝒪[K]`. -/
theorem norm_mem_integerRing_of_mem_integralClosure (hdim : Module.finrank K L = 2)
    {y : L} (hy : y ∈ integralClosure 𝒪[K] L) : Algebra.norm K y ∈ 𝒪[K] := by
  rcases isField_or_nonempty_algEquiv_prod (K := K) (L := L) hdim with hL | ⟨⟨e⟩⟩
  · let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.algebraicExtension_valuativeExtension K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    have hyL : y ∈ 𝒪[L] := by rwa [TauCeti.integerRing_eq_integralClosure K L]
    rw [← TauCeti.coe_norm_integerRing (K := K) (L := L) ⟨y, hyL⟩]; exact SetLike.coe_mem _
  · let yp := (e.restrictScalars 𝒪[K]).mapIntegralClosure ⟨y, hy⟩
    have hmem : (e y).1 ∈ 𝒪[K] ∧ (e y).2 ∈ 𝒪[K] := mem_integralClosure_prod_iff.mp
      (AlgEquiv.coe_mapIntegralClosure (e.restrictScalars 𝒪[K]) ⟨y, hy⟩ ▸ yp.2)
    rw [← Algebra.norm_eq_of_algEquiv e y, TauCeti.Algebra.norm_prod, Algebra.norm_self]
    exact mul_mem hmem.1 hmem.2

/-- The `𝒪[K]`-valued trace of an element of `integralClosure 𝒪[K] L`. -/
def integralTrace (hdim : Module.finrank K L = 2) (y : integralClosure 𝒪[K] L) : 𝒪[K] :=
  ⟨Algebra.trace K L (y : L), trace_mem_integerRing_of_mem_integralClosure hdim y.2⟩

/-- The `𝒪[K]`-valued norm of an element of `integralClosure 𝒪[K] L`. -/
def integralNorm (hdim : Module.finrank K L = 2) (y : integralClosure 𝒪[K] L) : 𝒪[K] :=
  ⟨Algebra.norm K (y : L), norm_mem_integerRing_of_mem_integralClosure hdim y.2⟩

@[simp] theorem coe_integralTrace (hdim : Module.finrank K L = 2) (y : integralClosure 𝒪[K] L) :
    (integralTrace hdim y : K) = Algebra.trace K L (y : L) := by rfl

@[simp] theorem coe_integralNorm (hdim : Module.finrank K L = 2) (y : integralClosure 𝒪[K] L) :
    (integralNorm hdim y : K) = Algebra.norm K (y : L) := by rfl

/-- Every element of `integralClosure 𝒪[K] L` satisfies `X^2 - τ X + δ = 0` over `𝒪[K]`. -/
theorem sq_sub_integralTrace_mul_add_integralNorm_eq_zero (hdim : Module.finrank K L = 2)
    (y : integralClosure 𝒪[K] L) :
    y ^ 2 - algebraMap 𝒪[K] _ (integralTrace hdim y) * y +
        algebraMap 𝒪[K] _ (integralNorm hdim y) = 0 := by
  have : Algebra.IsQuadraticExtension K L := ⟨hdim⟩
  apply Subtype.ext; push_cast
  simpa only [algMap_int_eq, coe_integralTrace, coe_integralNorm, ← Algebra.smul_def] using
    Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero (R := K) (y : L)

/-- Any `𝒪[K]`-algebra generator `Δ` of `integralClosure 𝒪[K] L` lies outside `K` in `L`. -/
theorem coe_notMem_range_of_adjoin_eq_top (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    (Δ : L) ∉ Set.range (algebraMap K L) := by
  rintro ⟨k, hk⟩; have : Nontrivial L := nontrivial_of_finrank_eq_two hdim
  have hk_int : k ∈ 𝒪[K] := let ⟨q, hq_mon, hq_eval⟩ := Δ.2
    (Valuation.Integers.isIntegral_iff_valuation_le_one (Valuation.integer.integers _) k).mp
      ⟨q, hq_mon, (algebraMap K L).injective
        (by rw [map_zero, ← hq_eval, ← hk, Polynomial.hom_eval₂]; rfl)⟩
  have htop_bot : (⊤ : Subalgebra 𝒪[K] (integralClosure 𝒪[K] L)) = ⊥ := by
    rw [← hΔ, show Δ = algebraMap 𝒪[K] _ ⟨k, hk_int⟩ from Subtype.ext (hk.symm ▸ rfl),
      eq_bot_iff, Algebra.adjoin_le_iff]
    exact fun _ hx ↦ Set.mem_singleton_iff.mp hx ▸ Subalgebra.algebraMap_mem _ _
  have : Algebra.IsQuadraticExtension K L := ⟨hdim⟩
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K L
  obtain ⟨r, hr0, hrθ⟩ := exists_nonzero_smul_mem_integralClosure hdim θ
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (by rw [← htop_bot]; trivial :
    (⟨algebraMap K L (r : K) * θ, hrθ⟩ : integralClosure 𝒪[K] L) ∈ _)
  have ha' : algebraMap K L (r : K) * θ = algebraMap K L (a : K) := (congrArg Subtype.val ha).symm
  exact hθ ⟨(r : K)⁻¹ * (a : K), by
    rw [map_mul, ← ha', ← mul_assoc, ← map_mul, inv_mul_cancel₀ (coe_ne_zero hr0), map_one,
      one_mul]⟩

/-- The `K`-basis `{1, (Δ : L)}` of `L` for an `𝒪[K]`-algebra generator `Δ` of `𝒪_L`. -/
def ambientBasis (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) : Module.Basis (Fin 2) K L :=
  TauCeti.quadraticExtensionBasis K L (coe_notMem_range_of_adjoin_eq_top hdim hΔ) hdim

@[simp] theorem ambientBasis_zero (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) : ambientBasis hdim hΔ 0 = 1 :=
  TauCeti.quadraticExtensionBasis_zero K L _ hdim

@[simp] theorem ambientBasis_one (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) : ambientBasis hdim hΔ 1 = (Δ : L) :=
  TauCeti.quadraticExtensionBasis_one K L _ hdim

private lemma adjoin_eq_span_one_of_sq (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    {Δ : A} {τ δ : R} (hsq : Δ ^ 2 - algebraMap R A τ * Δ + algebraMap R A δ = 0) :
    (Algebra.adjoin R {Δ}).toSubmodule = Submodule.span R {(1 : A), Δ} := by
  have hΔ2 : Δ ^ 2 = algebraMap R A τ * Δ - algebraMap R A δ := by linear_combination hsq
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.pair_subset_iff.mpr
    ⟨Subalgebra.one_mem _, Algebra.subset_adjoin rfl⟩))
  let M : Subalgebra R A :=
    { carrier := Submodule.span R {(1 : A), Δ}
      mul_mem' := fun hx hy ↦ by
        rw [SetLike.mem_coe, Submodule.mem_span_pair] at hx hy ⊢
        rcases hx with ⟨a₁, b₁, rfl⟩; rcases hy with ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂ * δ, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * τ, ?_⟩
        simp only [Algebra.smul_def, map_sub, map_mul, map_add]
        linear_combination -(algebraMap R A b₁ * algebraMap R A b₂) * hΔ2
      one_mem' := Submodule.subset_span (Set.mem_insert _ _), add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _, algebraMap_mem' := fun r ↦ by
        rw [SetLike.mem_coe, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_insert _ _)) }
  exact Algebra.adjoin_le (S := M) fun _ hx ↦
    Set.mem_singleton_iff.mp hx ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- The `𝒪[K]`-basis `{1, Δ}` of `integralClosure 𝒪[K] L` for any monogenic generator `Δ`. -/
def integralClosureBasis (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    Module.Basis (Fin 2) 𝒪[K] (integralClosure 𝒪[K] L) := by
  have hli : LinearIndependent 𝒪[K] ![1, Δ] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hcL : (c 0 : K) • (1 : L) + (c 1 : K) • (Δ : L) = 0 := by
      simpa [Fin.sum_univ_two, Subring.smul_def, Algebra.smul_def, algMap_int_eq] using
        congrArg Subtype.val hc
    exact Subtype.ext (Fintype.linearIndependent_iff.mp (ambientBasis hdim hΔ).linearIndependent
      (fun j ↦ (c j : K)) (by simpa [Fin.sum_univ_two] using hcL) i)
  refine Module.Basis.mk hli ?_
  rw [show Set.range ![(1 : integralClosure 𝒪[K] L), Δ] = {1, Δ} by ext x; simp [or_comm],
    ← adjoin_eq_span_one_of_sq 𝒪[K] (integralClosure 𝒪[K] L)
      (sq_sub_integralTrace_mul_add_integralNorm_eq_zero hdim Δ), hΔ]; rfl

@[simp] theorem integralClosureBasis_zero (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    integralClosureBasis hdim hΔ 0 = 1 := by simp [integralClosureBasis]

@[simp] theorem integralClosureBasis_one (hdim : Module.finrank K L = 2)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    integralClosureBasis hdim hΔ 1 = Δ := by simp [integralClosureBasis]

theorem integralClosure_moduleFree (hdim : Module.finrank K L = 2) :
    Module.Free 𝒪[K] (integralClosure 𝒪[K] L) :=
  .of_basis (integralClosureBasis hdim (exists_integralClosure_adjoin_eq_top hdim).choose_spec)

theorem integralClosure_moduleFinite (hdim : Module.finrank K L = 2) :
    Module.Finite 𝒪[K] (integralClosure 𝒪[K] L) :=
  .of_basis (integralClosureBasis hdim (exists_integralClosure_adjoin_eq_top hdim).choose_spec)

theorem integralClosure_finrank (hdim : Module.finrank K L = 2) :
    Module.finrank 𝒪[K] (integralClosure 𝒪[K] L) = 2 := by
  simpa using Module.finrank_eq_card_basis
    (integralClosureBasis hdim (exists_integralClosure_adjoin_eq_top hdim).choose_spec)

end IntegralClosureAPI

end Monogenicity

/-! ### 3. Ramified and unramified generators (Props 10, 14 repaired, counterexample) -/

section RamifiedUnramified

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- **Proposition 10 (`prop: ramvalues of delta`)**: in a totally ramified quadratic extension
`L/K`, any uniformizer `π : 𝒪[L]` generates `𝒪[L]` over `𝒪[K]`, has Eisenstein minimal
polynomial over `𝒪[K]`, and satisfies `π^2 - τ π + δ = 0` with `τ, δ ∈ 𝓂[K]` and
`Irreducible δ` (`addVal 𝒪[K] τ ≥ 1` and `addVal 𝒪[K] δ = 1`). -/
theorem ramified_uniformizer_generator (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {π : 𝒪[L]} (hπ : Irreducible π) :
    Algebra.adjoin 𝒪[K] {π} = ⊤ ∧
      (minpoly 𝒪[K] π).IsEisensteinAt 𝓂[K] ∧
      let τ : 𝒪[K] := Algebra.trace 𝒪[K] 𝒪[L] π
      let δ : 𝒪[K] := Algebra.norm 𝒪[K] π
      π ^ 2 - algebraMap 𝒪[K] 𝒪[L] τ * π + algebraMap 𝒪[K] 𝒪[L] δ = 0 ∧
        τ ∈ 𝓂[K] ∧ Irreducible δ ∧
        1 ≤ IsDiscreteValuationRing.addVal 𝒪[K] τ ∧
        IsDiscreteValuationRing.addVal 𝒪[K] δ = 1 := by
  have heis := hram.isEisensteinAt_minpoly hπ
  have : Algebra.IsQuadraticExtension K L := ⟨hdim⟩
  have hsq : π ^ 2 - algebraMap 𝒪[K] 𝒪[L] (Algebra.trace 𝒪[K] 𝒪[L] π) * π +
      algebraMap 𝒪[K] 𝒪[L] (Algebra.norm 𝒪[K] π) = 0 := by
    simpa [Algebra.smul_def] using
      Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero 𝒪[K] π
  let q : 𝒪[K][X] := X ^ 2 - C (Algebra.trace 𝒪[K] 𝒪[L] π) * X + C (Algebra.norm 𝒪[K] π)
  have hdeg : (minpoly 𝒪[K] π).natDegree = 2 := by
    have hd := (hram.integralPowerBasis hπ).natDegree_minpoly
    rwa [TauCeti.IsTotallyRamified.integralPowerBasis_gen, hram.integralPowerBasis_dim hπ,
      (TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp hram, hdim] at hd
  have hmin_eq : minpoly 𝒪[K] π = q := (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegral.of_finite 𝒪[K] π)) (by dsimp [q]; monicity!)
    (minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite 𝒪[K] π) (by simpa [q] using hsq))
    (by have : q.natDegree = 2 := by dsimp [q]; compute_degree!
        omega)).symm
  have hτ_mem : Algebra.trace 𝒪[K] 𝒪[L] π ∈ 𝓂[K] := by
    have h1 := heis.mem (n := 1) (by omega); rw [hmin_eq] at h1; simpa [q] using h1
  have hδ_irr : Irreducible (Algebra.norm 𝒪[K] π) := hram.irreducible_norm hπ
  exact ⟨hram.adjoin_eq_top_of_irreducible hπ, heis, hsq, hτ_mem, hδ_irr,
    by simpa using (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal
      (n := 1)).mp (by simpa using hτ_mem),
    TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr hδ_irr⟩

/-- **Repaired Proposition 14 (`prop: unramvalues of delta`)**: in odd residue characteristic
(`IsUnit (2 : 𝒪[K])`), an unramified quadratic extension `L/K` admits an `𝒪[K]`-algebra generator
`Δ ∈ 𝒪[L]` whose square is a nonsquare unit `ε ∈ 𝒪[K]ˣ`. -/
theorem unramified_nonsquare_unit_generator (hdim : Module.finrank K L = 2)
    (hunr : TauCeti.IsUnramified K L) (h2 : IsUnit (2 : 𝒪[K])) :
    ∃ (ε : 𝒪[K]ˣ) (Δ : 𝒪[L]), ¬ IsSquare (ε : K) ∧ Algebra.adjoin 𝒪[K] {Δ} = ⊤ ∧
      Δ ^ 2 = algebraMap 𝒪[K] 𝒪[L] (ε : 𝒪[K]) := by
  obtain ⟨x, hx⟩ := TauCeti.exists_integerRing_adjoin_eq_top K L
  have : Algebra.IsQuadraticExtension K L := ⟨hdim⟩
  set t := Algebra.trace 𝒪[K] 𝒪[L] x; set d := Algebra.norm 𝒪[K] x
  have hxsq : x ^ 2 - algebraMap 𝒪[K] 𝒪[L] t * x + algebraMap 𝒪[K] 𝒪[L] d = 0 := by
    simpa [Algebra.smul_def] using
      Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero 𝒪[K] x
  obtain ⟨u₂, hu₂⟩ := h2; let half : 𝒪[K] := (u₂⁻¹ : 𝒪[K]ˣ)
  have hhalf : (2 : 𝒪[K]) * half = 1 := by dsimp [half]; rw [← hu₂, Units.mul_inv]
  let Δ : 𝒪[L] := x - algebraMap 𝒪[K] 𝒪[L] (half * t); let ε₀ := half ^ 2 * (t ^ 2 - 4 * d)
  have hΔsq : Δ ^ 2 = algebraMap 𝒪[K] 𝒪[L] ε₀ := by
    have h2h : (2 : 𝒪[L]) * algebraMap 𝒪[K] 𝒪[L] half = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap 𝒪[K] 𝒪[L]) hhalf
    have h4 : (2 * x - algebraMap 𝒪[K] 𝒪[L] t) ^ 2 = algebraMap 𝒪[K] 𝒪[L] (t ^ 2 - 4 * d) := by
      have h := congrArg (4 * ·) hxsq
      simp only [mul_zero, map_sub, map_mul, map_pow, map_ofNat] at h ⊢; linear_combination h
    rw [show Δ = algebraMap 𝒪[K] 𝒪[L] half * (2 * x - algebraMap 𝒪[K] 𝒪[L] t) by
      simp only [Δ, map_mul]; linear_combination -x * h2h, mul_pow, h4, ← map_pow, ← map_mul]
  have hΔgen : Algebra.adjoin 𝒪[K] {Δ} = ⊤ := eq_top_iff.mpr fun y _ ↦
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr <|
      (sub_add_cancel x (algebraMap 𝒪[K] 𝒪[L] (half * t))).symm ▸
        add_mem (Algebra.subset_adjoin rfl) (algebraMap_mem _ _)) (hx.symm ▸ trivial)
  have hres_nmem : residue 𝒪[L] Δ ∉ Set.range (algebraMap 𝓀[K] 𝓀[L]) := fun ⟨r, hr⟩ ↦ by
    have htop : (⊤ : Subalgebra 𝓀[K] 𝓀[L]) = ⊥ := eq_bot_iff.mpr fun z _ ↦ by
      obtain ⟨w, rfl⟩ := residue_surjective z
      refine Algebra.adjoin_induction
        (fun _ ha ↦ Set.mem_singleton_iff.mp ha ▸ hr ▸ Subalgebra.algebraMap_mem _ _)
        (fun s ↦ by rw [← ResidueField.algebraMap_residue]; exact Subalgebra.algebraMap_mem _ _)
        (fun _ _ _ _ a b ↦ map_add (residue 𝒪[L]) _ _ ▸ Subalgebra.add_mem _ a b)
        (fun _ _ _ _ a b ↦ map_mul (residue 𝒪[L]) _ _ ▸ Subalgebra.mul_mem _ a b)
        (hΔgen.symm ▸ trivial : w ∈ Algebra.adjoin 𝒪[K] {Δ})
    have : 2 = 1 := by
      rw [← hdim, ← hunr.inertiaDegree_eq_finrank, TauCeti.inertiaDegree_def,
        ← (Subalgebra.topEquiv (R := 𝓀[K]) (A := 𝓀[L])).toLinearEquiv.finrank_eq, htop,
        Subalgebra.finrank_bot]
    omega
  obtain ⟨ε, hε⟩ : IsUnit ε₀ := notMem_maximalIdeal.mp fun hmem ↦ by
    have hsq0 : (residue 𝒪[L] Δ) ^ 2 = 0 := by
      rw [← map_pow, hΔsq, ← ResidueField.algebraMap_residue, (residue_eq_zero_iff _).mpr hmem,
        map_zero]
    exact hres_nmem ⟨0, by rw [map_zero, eq_zero_of_pow_eq_zero hsq0]⟩
  have hε_ns : ¬ IsSquare (ε : K) := fun ⟨y, hy⟩ ↦ by
    have hy_mem : y ∈ 𝒪[K] := (Valuation.mem_integer_iff _ _).mpr <| by_contra fun hgt ↦
      (one_lt_pow₀ (lt_of_not_ge hgt) two_ne_zero).ne' <| by
        rw [← map_pow, pow_two, ← hy]
        exact (Valuation.Integers.isUnit_iff_valuation_eq_one
          (Valuation.integer.integers (valuation K))).mp ε.isUnit
    have hres_sq :
        (residue 𝒪[L] Δ) ^ 2 = (algebraMap 𝓀[K] 𝓀[L] (residue 𝒪[K] ⟨y, hy_mem⟩)) ^ 2 := by
      rw [← map_pow, hΔsq, ← hε, ← ResidueField.algebraMap_residue, ← map_pow]
      exact congrArg (algebraMap 𝓀[K] 𝓀[L] ∘ residue 𝒪[K])
        (Subtype.ext (by simpa [pow_two] using hy))
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hres_sq).elim
      (fun h ↦ hres_nmem ⟨_, h.symm⟩) (fun h ↦ hres_nmem ⟨-_, by rw [map_neg, h]⟩)
  exact ⟨ε, Δ, hε_ns, hΔgen, hε ▸ hΔsq⟩

end RamifiedUnramified

/-- **Discrepancy 4 counterexample**: over `ℚ_[2]`, in `TauCeti.UnramifiedQuadratic` (`ℚ₂(ζ₃)`),
no element `Δ ∈ 𝒪[UnramifiedQuadratic]` with `Δ^2 ∈ 𝒪[ℚ_[2]]` generates `𝒪[UnramifiedQuadratic]`
over `𝒪[ℚ_[2]]`. Thus `IsUnit (2 : 𝒪[K])` in Proposition 14 is essential. -/
theorem not_exists_sq_mem_integerRing_adjoin_eq_top_unramifiedQuadratic :
    ¬ ∃ Δ : 𝒪[TauCeti.UnramifiedQuadratic],
      (∃ ε : 𝒪[ℚ_[2]],
        Δ ^ 2 = algebraMap 𝒪[ℚ_[2]] 𝒪[TauCeti.UnramifiedQuadratic] ε) ∧
      Algebra.adjoin 𝒪[ℚ_[2]] {Δ} = ⊤ := by
  open TauCeti in
  rintro ⟨Δ, ⟨ε, hΔsq⟩, hΔgen⟩
  have hcoe_sq :
      (Δ : UnramifiedQuadratic) ^ 2 = algebraMap ℚ_[2] UnramifiedQuadratic (ε : ℚ_[2]) := by
    simpa [algMap_int_eq] using congrArg Subtype.val hΔsq
  have hΔ_nmem :
      (Δ : UnramifiedQuadratic) ∉ Set.range (algebraMap ℚ_[2] UnramifiedQuadratic) := by
    let e := integerRingEquivIntegralClosure ℚ_[2] UnramifiedQuadratic
    have hadj : Algebra.adjoin 𝒪[ℚ_[2]] {e Δ} = ⊤ := by
      rw [show Algebra.adjoin 𝒪[ℚ_[2]] {e Δ} = (Algebra.adjoin 𝒪[ℚ_[2]] {Δ}).map e.toAlgHom
          by simp [AlgHom.map_adjoin], hΔgen, eq_top_iff]
      exact fun y _ ↦ Subalgebra.mem_map.mpr ⟨e.symm y, trivial, e.apply_symm_apply y⟩
    simpa [e] using coe_notMem_range_of_adjoin_eq_top UnramifiedQuadratic.finrank_eq_two hadj
  have hΔ_tr := Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hΔ_nmem hcoe_sq
  let ζ : 𝒪[UnramifiedQuadratic] := ⟨UnramifiedQuadratic.zetaThree, by
    rw [TauCeti.integerRing_eq_integralClosure ℚ_[2] UnramifiedQuadratic]
    exact ⟨X ^ 2 + X + 1, by monicity!,
      by simp [UnramifiedQuadratic.zetaThree_sq_add_zetaThree_add_one]⟩⟩
  have hζ_mem : ζ ∈ (Algebra.adjoin 𝒪[ℚ_[2]] {Δ}).toSubmodule := hΔgen.symm ▸ trivial
  rw [adjoin_eq_span_one_of_sq 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic] (τ := 0) (δ := -ε)
    (by rw [hΔsq, map_zero, zero_mul, sub_zero, map_neg, add_neg_cancel]),
    Submodule.mem_span_pair] at hζ_mem
  obtain ⟨x, y, hxy⟩ := hζ_mem
  have hxyL : UnramifiedQuadratic.zetaThree = algebraMap ℚ_[2] UnramifiedQuadratic (x : ℚ_[2]) +
      algebraMap ℚ_[2] UnramifiedQuadratic (y : ℚ_[2]) * (Δ : UnramifiedQuadratic) := by
    simpa [ζ, Algebra.smul_def, algMap_int_eq] using (congrArg Subtype.val hxy).symm
  have hζ_nmem : UnramifiedQuadratic.zetaThree ∉
      Set.range (algebraMap ℚ_[2] UnramifiedQuadratic) := fun ⟨k, hk⟩ ↦ by
    have h1 := IntermediateField.finrank_top' (F := ℚ_[2]) (E := UnramifiedQuadratic)
    rw [← UnramifiedQuadratic.adjoin_zetaThree_eq_top, show IntermediateField.adjoin ℚ_[2]
      {UnramifiedQuadratic.zetaThree} = ⊥ from eq_bot_iff.mpr <|
        IntermediateField.adjoin_le_iff.mpr fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hk ▸
          IntermediateField.algebraMap_mem ⊥ k,
      IntermediateField.finrank_bot, UnramifiedQuadratic.finrank_eq_two] at h1; omega
  have hζ_tr := Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hζ_nmem
    (t := 1) (c := 1) (by simpa using UnramifiedQuadratic.zetaThree_sq_add_zetaThree_add_one)
  have h2x : (2 : 𝒪[ℚ_[2]]) * x = -1 := Subtype.ext (by
    have htr := congrArg (Algebra.trace ℚ_[2] UnramifiedQuadratic) hxyL
    rw [hζ_tr, Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul,
      hΔ_tr, mul_zero, zero_add] at htr; simpa using htr.symm)
  exact (Padic.irreducible_natCast_self (p := 2)).not_isUnit
    (isUnit_iff_exists_inv.mpr ⟨-x, by linear_combination -h2x⟩)

/-! ### 4. Main sequence of orders `𝒪_n` and `𝒪[K]`-lattices `𝒪_m` -/

section MainSequence

/-- The `n`-th order in the main sequence `𝒪_n = 𝒪_K + p^n 𝒪_L ⊆ 𝒪_L`, which equals
`𝒪_K[p^n Δ]` for any generator `Δ` of `𝒪_L` over `𝒪_K`. -/
def mainOrder (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L] (p : 𝒪[K])
    (n : ℕ) : Subalgebra 𝒪[K] L where
  carrier := {x : L | ∃ a : 𝒪[K], ∃ y ∈ integralClosure 𝒪[K] L,
    x = algebraMap 𝒪[K] L a + algebraMap 𝒪[K] L p ^ n * y}
  mul_mem' := fun ⟨a₁, y₁, hy₁, h₁⟩ ⟨a₂, y₂, hy₂, h₂⟩ ↦
    ⟨a₁ * a₂, algebraMap 𝒪[K] L a₁ * y₂ + algebraMap 𝒪[K] L a₂ * y₁ +
      algebraMap 𝒪[K] L p ^ n * (y₁ * y₂), add_mem (add_mem (mul_mem (algebraMap_mem _ a₁) hy₂)
        (mul_mem (algebraMap_mem _ a₂) hy₁)) (mul_mem (pow_mem (algebraMap_mem _ p) n)
        (mul_mem hy₁ hy₂)), by rw [h₁, h₂]; simp only [map_mul]; ring⟩
  one_mem' := ⟨1, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨a₁, y₁, hy₁, h₁⟩ ⟨a₂, y₂, hy₂, h₂⟩ ↦
    ⟨a₁ + a₂, y₁ + y₂, add_mem hy₁ hy₂, by rw [h₁, h₂]; simp only [map_add, mul_add]; ring⟩
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  algebraMap_mem' a := ⟨a, 0, zero_mem _, by simp⟩

/-- The `m`-th `𝒪[K]`-lattice `𝒪_m = {x + y p^m Δ | x, y ∈ 𝒪[K]}` for `m : ℤ`, extending the
main sequence of orders (`m ≥ 0`) to all integer indices along the chosen generator `Δ`. -/
def latticeOrder (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L] (p : 𝒪[K])
    (Δ : L) (m : ℤ) : Submodule 𝒪[K] L :=
  Submodule.span 𝒪[K] {(1 : L), algebraMap K L ((p : K) ^ m) * Δ}

variable {K : Type*} [Field K] [ValuativeRel K]

section OrderBasic

variable {L : Type*} [CommRing L] [Algebra K L]

@[simp] theorem mem_mainOrder_iff {p : 𝒪[K]} {n : ℕ} {x : L} :
    x ∈ mainOrder K L p n ↔ ∃ a : 𝒪[K], ∃ y ∈ integralClosure 𝒪[K] L,
      x = algebraMap 𝒪[K] L a + algebraMap 𝒪[K] L p ^ n * y := Iff.rfl

@[simp] theorem mainOrder_zero (p : 𝒪[K]) : mainOrder K L p 0 = integralClosure 𝒪[K] L := by
  ext x; simp only [mem_mainOrder_iff, pow_zero, one_mul]
  exact ⟨fun ⟨a, _, hy, h⟩ ↦ h ▸ add_mem (algebraMap_mem _ a) hy, fun hx ↦ ⟨0, x, hx, by simp⟩⟩

theorem mainOrder_le_integralClosure (p : 𝒪[K]) (n : ℕ) :
    mainOrder K L p n ≤ integralClosure 𝒪[K] L := fun _ ⟨a, _, hy, h⟩ ↦
  h ▸ add_mem (algebraMap_mem _ a) (mul_mem (pow_mem (algebraMap_mem _ p) n) hy)

theorem mainOrder_succ_le (p : 𝒪[K]) (n : ℕ) :
    mainOrder K L p (n + 1) ≤ mainOrder K L p n := fun _ ⟨a, y, hy, h⟩ ↦
  ⟨a, algebraMap 𝒪[K] L p * y, mul_mem (algebraMap_mem _ p) hy, by rw [h, pow_succ, mul_assoc]⟩

theorem mainOrder_antitone (p : 𝒪[K]) : Antitone (mainOrder K L p) :=
  antitone_nat_of_succ_le (mainOrder_succ_le p)

theorem mainOrder_le_of_le (p : 𝒪[K]) {m n : ℕ} (hmn : m ≤ n) :
    mainOrder K L p n ≤ mainOrder K L p m := mainOrder_antitone p hmn

theorem mainOrder_le_of_dvd {p q : 𝒪[K]} (hqp : q ∣ p) (n : ℕ) :
    mainOrder K L p n ≤ mainOrder K L q n :=
  let ⟨c, hc⟩ := hqp; fun _ ⟨a, y, hy, h⟩ ↦ ⟨a, algebraMap 𝒪[K] L c ^ n * y,
    mul_mem (pow_mem (algebraMap_mem _ c) n) hy,
    by rw [h, hc, map_mul, mul_pow, mul_assoc]⟩

theorem mainOrder_eq_of_associated {p q : 𝒪[K]} (hpq : Associated p q) (n : ℕ) :
    mainOrder K L p n = mainOrder K L q n :=
  le_antisymm (mainOrder_le_of_dvd hpq.symm.dvd n) (mainOrder_le_of_dvd hpq.dvd n)

theorem mainOrder_eq_of_irreducible [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p q : 𝒪[K]} (hp : Irreducible p) (hq : Irreducible q) (n : ℕ) :
    mainOrder K L p n = mainOrder K L q n :=
  mainOrder_eq_of_associated (IsDiscreteValuationRing.associated_of_irreducible 𝒪[K] hp hq) n

theorem mul_mem_mainOrder_succ_of_mem_mainOrder {p : 𝒪[K]} {n : ℕ} {x : L}
    (hx : x ∈ mainOrder K L p n) : algebraMap 𝒪[K] L p * x ∈ mainOrder K L p (n + 1) :=
  let ⟨a, y, hy, h⟩ := mem_mainOrder_iff.mp hx
  ⟨p * a, y, hy, by rw [h]; simp only [map_mul, pow_succ']; ring⟩

theorem latticeOrder_def (p : 𝒪[K]) (Δ : L) (m : ℤ) : latticeOrder K L p Δ m =
    Submodule.span 𝒪[K] {(1 : L), algebraMap K L ((p : K) ^ m) * Δ} := by rfl

@[simp] theorem mem_latticeOrder_iff {p : 𝒪[K]} {Δ : L} {m : ℤ} {x : L} :
    x ∈ latticeOrder K L p Δ m ↔
      ∃ a b : 𝒪[K], a • (1 : L) + b • (algebraMap K L ((p : K) ^ m) * Δ) = x :=
  Submodule.mem_span_pair

theorem latticeOrder_le_of_le {p : 𝒪[K]} (hp0 : p ≠ 0) (Δ : L) {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) :
    latticeOrder K L p Δ m₂ ≤ latticeOrder K L p Δ m₁ := by
  rw [latticeOrder_def, Submodule.span_le, Set.pair_subset_iff]
  let k : ℕ := (m₂ - m₁).toNat
  refine ⟨Submodule.subset_span (Set.mem_insert _ _), ?_⟩
  rw [show algebraMap K L ((p : K) ^ m₂) * Δ = p ^ k • (algebraMap K L ((p : K) ^ m₁) * Δ) by
    rw [← show (k : ℤ) + m₁ = m₂ by omega, zpow_add₀ (coe_ne_zero hp0), zpow_natCast, map_mul,
      mul_assoc, Subring.smul_def, Algebra.smul_def, Subring.coe_pow]]
  exact Submodule.smul_mem _ (p ^ k) (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

theorem latticeOrder_antitone {p : 𝒪[K]} (hp0 : p ≠ 0) (Δ : L) :
    Antitone (latticeOrder K L p Δ) := fun _ _ hm ↦ latticeOrder_le_of_le hp0 Δ hm

end OrderBasic

section OrderRankTwo

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

private lemma coe_algebraMap_subalg {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) (r : R) : ((algebraMap R S r : S) : A) = algebraMap R A r := rfl

theorem mem_mainOrder_iff_of_adjoin_eq_top (hdim : Module.finrank K L = 2) {p : 𝒪[K]} {n : ℕ}
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {x : L} :
    x ∈ mainOrder K L p n ↔
      ∃ a b : 𝒪[K], x = algebraMap 𝒪[K] L a +
        algebraMap 𝒪[K] L b * (algebraMap 𝒪[K] L p ^ n * (Δ : L)) := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, b, h⟩ ↦ h ▸ mem_mainOrder_iff.mpr
    ⟨a, algebraMap 𝒪[K] L b * (Δ : L), mul_mem (algebraMap_mem _ b) Δ.2, by ring⟩⟩
  rcases mem_mainOrder_iff.mp hx with ⟨a, y, hy, rfl⟩
  let B := integralClosureBasis hdim hΔ
  have hsum := congrArg Subtype.val (B.sum_repr ⟨y, hy⟩)
  rw [Fin.sum_univ_two, integralClosureBasis_zero, integralClosureBasis_one] at hsum
  have hy_eq : y = algebraMap 𝒪[K] L (B.repr ⟨y, hy⟩ 0) +
      algebraMap 𝒪[K] L (B.repr ⟨y, hy⟩ 1) * (Δ : L) := by
    simpa [Algebra.smul_def, Subring.smul_def, algMap_int_eq] using hsum.symm
  refine ⟨a + p ^ n * B.repr ⟨y, hy⟩ 0, B.repr ⟨y, hy⟩ 1, ?_⟩
  simp only [map_add, map_mul, map_pow]; linear_combination algebraMap 𝒪[K] L p ^ n * hy_eq

theorem mainOrder_toSubmodule_eq_span (hdim : Module.finrank K L = 2) (p : 𝒪[K]) (n : ℕ)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    (mainOrder K L p n).toSubmodule =
      Submodule.span 𝒪[K] {(1 : L), algebraMap 𝒪[K] L p ^ n * (Δ : L)} := by
  ext x; simp only [Subalgebra.mem_toSubmodule, mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ,
    Submodule.mem_span_pair, Algebra.smul_def, mul_one, eq_comm]

private lemma coe_sq_sub_integralTrace_mul_add_integralNorm (hdim : Module.finrank K L = 2)
    (y : integralClosure 𝒪[K] L) :
    (y : L) ^ 2 - algebraMap 𝒪[K] L (integralTrace hdim y) * (y : L) +
        algebraMap 𝒪[K] L (integralNorm hdim y) = 0 :=
  congrArg Subtype.val (sq_sub_integralTrace_mul_add_integralNorm_eq_zero hdim y)

theorem mainOrder_eq_adjoin (hdim : Module.finrank K L = 2) (p : 𝒪[K]) (n : ℕ)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    mainOrder K L p n = Algebra.adjoin 𝒪[K] {algebraMap 𝒪[K] L p ^ n * (Δ : L)} := by
  have hsq : (algebraMap 𝒪[K] L p ^ n * (Δ : L)) ^ 2 -
      algebraMap 𝒪[K] L (p ^ n * integralTrace hdim Δ) * (algebraMap 𝒪[K] L p ^ n * (Δ : L)) +
      algebraMap 𝒪[K] L (p ^ (2 * n) * integralNorm hdim Δ) = 0 := by
    have hmul := congrArg (algebraMap 𝒪[K] L p ^ (2 * n) * ·)
      (coe_sq_sub_integralTrace_mul_add_integralNorm hdim Δ)
    rw [mul_zero] at hmul; simp only [map_mul, map_pow]
    rw [show 2 * n = n * 2 from mul_comm 2 n, pow_mul] at hmul ⊢; linear_combination hmul
  apply Subalgebra.toSubmodule_injective
  rw [adjoin_eq_span_one_of_sq 𝒪[K] L hsq, mainOrder_toSubmodule_eq_span hdim p n hΔ]

private def pairBasis {M : Type*} [AddCommGroup M] [Module 𝒪[K] M]
    (hdim : Module.finrank K L = 2) {Δ : integralClosure 𝒪[K] L}
    (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) {c : K} (hc0 : c ≠ 0) (val : M →+ L)
    (hinj : Function.Injective val)
    (hsmul : ∀ (r : 𝒪[K]) (x : M), val (r • x) = algebraMap 𝒪[K] L r * val x)
    (e₀ e₁ : M) (he₀ : val e₀ = 1) (he₁ : val e₁ = algebraMap K L c * (Δ : L))
    (hspan : ∀ x : M, ∃ a b : 𝒪[K], val x = algebraMap 𝒪[K] L a +
      algebraMap 𝒪[K] L b * (algebraMap K L c * (Δ : L))) : Module.Basis (Fin 2) 𝒪[K] M := by
  have hli : LinearIndependent 𝒪[K] ![e₀, e₁] := by
    erw [Fintype.linearIndependent_iff]; intro a ha i
    have hL : (a 0 : K) • (1 : L) + ((a 1 : K) * c) • (Δ : L) = 0 := by
      have h0 := congrArg val ha
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, hsmul,
        he₀, he₁, map_zero] at h0
      simpa [Algebra.smul_def, algMap_int_eq, mul_assoc] using h0
    have hi := Fintype.linearIndependent_iff.mp (ambientBasis hdim hΔ).linearIndependent
      (fun j ↦ if j = 0 then (a 0 : K) else (a 1 : K) * c) (by simpa [Fin.sum_univ_two] using hL)
    fin_cases i <;> [exact Subtype.ext (by simpa using hi 0);
      exact Subtype.ext (mul_right_cancel₀ hc0 (by simpa using hi 1))]
  refine Module.Basis.mk hli fun x _ ↦ ?_
  obtain ⟨a, b, hab⟩ := hspan x
  have hx : x = a • e₀ + b • e₁ := hinj (by rw [map_add, hsmul, hsmul, he₀, he₁, mul_one, hab])
  rw [hx]; exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))

/-- The `𝒪[K]`-basis `{1, p^n Δ}` of `mainOrder K L p n` for `p ≠ 0` and generator `Δ`. -/
def mainOrderBasis (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0) (n : ℕ)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    Module.Basis (Fin 2) 𝒪[K] (mainOrder K L p n) :=
  pairBasis hdim hΔ (pow_ne_zero n (coe_ne_zero hp0))
    (mainOrder K L p n).val.toAddMonoidHom Subtype.val_injective
    (fun r x ↦ Algebra.smul_def r (x : L)) 1 ⟨algebraMap 𝒪[K] L p ^ n * (Δ : L),
      (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mpr ⟨0, 1, by simp⟩⟩
    rfl (by simp [algMap_int_eq]) fun x ↦ by
      simpa [algMap_int_eq] using (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mp x.2

@[simp] theorem mainOrderBasis_zero (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0)
    (n : ℕ) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    mainOrderBasis hdim hp0 n hΔ 0 = 1 := by simp [mainOrderBasis, pairBasis]

theorem coe_mainOrderBasis_zero (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0) (n : ℕ)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    (mainOrderBasis hdim hp0 n hΔ 0 : L) = 1 := by simp

@[simp] theorem coe_mainOrderBasis_one (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0)
    (n : ℕ) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) :
    (mainOrderBasis hdim hp0 n hΔ 1 : L) = algebraMap 𝒪[K] L p ^ n * (Δ : L) := by
  simp [mainOrderBasis, pairBasis]

theorem mainOrder_moduleFree (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0) (n : ℕ) :
    Module.Free 𝒪[K] (mainOrder K L p n) :=
  .of_basis (mainOrderBasis hdim hp0 n (exists_integralClosure_adjoin_eq_top hdim).choose_spec)

theorem mainOrder_moduleFinite (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0)
    (n : ℕ) : Module.Finite 𝒪[K] (mainOrder K L p n) :=
  .of_basis (mainOrderBasis hdim hp0 n (exists_integralClosure_adjoin_eq_top hdim).choose_spec)

theorem mainOrder_finrank (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0) (n : ℕ) :
    Module.finrank 𝒪[K] (mainOrder K L p n) = 2 := by
  simpa using Module.finrank_eq_card_basis
    (mainOrderBasis hdim hp0 n (exists_integralClosure_adjoin_eq_top hdim).choose_spec)

theorem latticeOrder_natCast_eq_mainOrder (hdim : Module.finrank K L = 2) (p : 𝒪[K])
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (n : ℕ) :
    latticeOrder K L p (Δ : L) (n : ℤ) = (mainOrder K L p n).toSubmodule := by
  rw [latticeOrder, mainOrder_toSubmodule_eq_span hdim p n hΔ, zpow_natCast,
    show algebraMap K L ((p : K) ^ n) = algebraMap 𝒪[K] L p ^ n by
      rw [← Subring.coe_pow, ← map_pow]; rfl]

/-- The `𝒪[K]`-basis `{1, p^m Δ}` of `latticeOrder K L p (Δ : L) m` for `p ≠ 0` and `m : ℤ`. -/
def latticeOrderBasis (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (m : ℤ) :
    Module.Basis (Fin 2) 𝒪[K] (latticeOrder K L p (Δ : L) m) :=
  pairBasis hdim hΔ (zpow_ne_zero m (coe_ne_zero hp0))
    (latticeOrder K L p (Δ : L) m).subtype.toAddMonoidHom Subtype.val_injective
    (fun r x ↦ Algebra.smul_def r (x : L)) ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
    ⟨algebraMap K L ((p : K) ^ m) * (Δ : L),
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    rfl rfl fun x ↦ by
      obtain ⟨a, b, hab⟩ := mem_latticeOrder_iff.mp x.2
      exact ⟨a, b, by simpa [Algebra.smul_def, Subring.smul_def, algMap_int_eq] using hab.symm⟩

@[simp] theorem coe_latticeOrderBasis_zero (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp0 : p ≠ 0) {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (m : ℤ) :
    (latticeOrderBasis hdim hp0 hΔ m 0 : L) = 1 := by simp [latticeOrderBasis, pairBasis]

@[simp] theorem coe_latticeOrderBasis_one (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0)
    {Δ : integralClosure 𝒪[K] L} (hΔ : Algebra.adjoin 𝒪[K] {Δ} = ⊤) (m : ℤ) :
    (latticeOrderBasis hdim hp0 hΔ m 1 : L) = algebraMap K L ((p : K) ^ m) * (Δ : L) := by
  simp [latticeOrderBasis, pairBasis]

/-- For `n ≥ 1`, an element `a + p^n y ∈ 𝒪_n` is a unit in `𝒪_n` iff `a` is a unit in `𝒪[K]`. -/
theorem isUnit_mainOrder_iff (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) {a : 𝒪[K]} {y : L} (hy : y ∈ integralClosure 𝒪[K] L)
    {x : mainOrder K L p n} (hx : (x : L) = algebraMap 𝒪[K] L a + algebraMap 𝒪[K] L p ^ n * y) :
    IsUnit x ↔ IsUnit a := by
  have hp_mem : p ∈ 𝓂[K] := hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self p
  have hpn_mem : p ^ n ∈ 𝓂[K] := Ideal.pow_mem_of_mem 𝓂[K] hp_mem n (by omega)
  let ι := algebraMap 𝒪[K] L
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨a', y', hy', hx'⟩ := mem_mainOrder_iff.mp (u⁻¹ : (mainOrder K L p n)ˣ).1.2
    let z : integralClosure 𝒪[K] L := ⟨ι a * y' + ι a' * y + ι p ^ n * (y * y'),
      add_mem (add_mem (mul_mem (algebraMap_mem _ a) hy') (mul_mem (algebraMap_mem _ a') hy))
        (mul_mem (pow_mem (algebraMap_mem _ p) n) (mul_mem hy hy'))⟩
    have h1 := congrArg (fun t : mainOrder K L p n ↦ (t : L)) u.mul_inv
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, hu, hx, hx'] at h1
    have : Module.Free K L := inferInstance
    have hpow : (1 - a * a') ^ 2 = p ^ (2 * n) * integralNorm hdim z := Subtype.ext (by
      have hn := congrArg (Algebra.norm K) (show algebraMap K L ((1 - a * a' : 𝒪[K]) : K) =
          algebraMap K L ((p ^ n : 𝒪[K]) : K) * (z : L) by
        simp only [z, ← algMap_int_eq, map_sub, map_one, map_mul, map_pow]
        linear_combination -h1)
      rw [Algebra.norm_algebraMap, map_mul, Algebra.norm_algebraMap, hdim] at hn
      push_cast at hn ⊢; rw [hn, coe_integralNorm, mul_comm 2 n, pow_mul])
    have h1' : (1 : 𝒪[K]) + -(1 - a * a') = a * a' := by ring
    exact isUnit_of_mul_isUnit_left (h1' ▸ isUnit_one_add_mem_max (𝓂[K].neg_mem
      (Ideal.IsPrime.mem_of_pow_mem inferInstance 2 (hpow ▸ 𝓂[K].mul_mem_right _
        (Ideal.pow_mem_of_mem 𝓂[K] hp_mem (2 * n) (by omega))))))
  · let z : integralClosure 𝒪[K] L := ⟨ι (u⁻¹ : 𝒪[K]ˣ) * y, mul_mem (algebraMap_mem _ _) hy⟩
    let τ := integralTrace hdim z; let d := integralNorm hdim z
    let z' := algebraMap 𝒪[K] _ τ - z; let w₀ := 1 + p ^ n * τ + p ^ (2 * n) * d
    obtain ⟨w, hw⟩ : IsUnit w₀ := by
      simpa [w₀, add_assoc] using isUnit_one_add_mem_max (𝓂[K].add_mem
        (𝓂[K].mul_mem_right τ hpn_mem)
        (𝓂[K].mul_mem_right d (Ideal.pow_mem_of_mem 𝓂[K] hp_mem (2 * n) (by omega))))
    let c : 𝒪[K] := (u⁻¹ * w⁻¹ : 𝒪[K]ˣ)
    let x' : mainOrder K L p n := ⟨ι c + ι p ^ n * (ι c * (z' : L)),
      mem_mainOrder_iff.mpr ⟨c, ι c * (z' : L), mul_mem (algebraMap_mem _ c) z'.2, rfl⟩⟩
    refine isUnit_iff_exists_inv.mpr ⟨x', Subtype.ext ?_⟩
    have hzz' : (1 + ι p ^ n * (z : L)) * (1 + ι p ^ n * (z' : L)) = ι w₀ := by
      simp only [z', w₀, ι, Subalgebra.coe_sub, coe_algebraMap_subalg, map_add, map_one, map_mul,
        map_pow]; rw [← show (ι p ^ n) ^ 2 = ι p ^ (2 * n) by rw [← pow_mul, mul_comm n 2]]
      linear_combination -(ι p ^ n) ^ 2 * coe_sq_sub_integralTrace_mul_add_integralNorm hdim z
    have hfact : (x : L) * (x' : L) = ι ((u : 𝒪[K]) * c) *
        ((1 + ι p ^ n * (z : L)) * (1 + ι p ^ n * (z' : L))) := by
      rw [hx, ← hu]; dsimp [x', z]; simp only [ι, map_mul]
      linear_combination -(ι p ^ n * y * (x' : L)) *
        (by rw [← map_mul, Units.mul_inv, map_one] : ι (u : 𝒪[K]) * ι (u⁻¹ : 𝒪[K]ˣ) = 1)
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, hfact, hzz', ← map_mul, ← hw,
      show (u : 𝒪[K]) * c * (w : 𝒪[K]) = 1 by dsimp [c]; simp [← Units.val_mul], map_one]

theorem isUnit_mk_mainOrder_iff (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) {a : 𝒪[K]} {y : L} (hy : y ∈ integralClosure 𝒪[K] L) :
    IsUnit (⟨algebraMap 𝒪[K] L a + algebraMap 𝒪[K] L p ^ n * y,
      mem_mainOrder_iff.mpr ⟨a, y, hy, rfl⟩⟩ : mainOrder K L p n) ↔ IsUnit a :=
  isUnit_mainOrder_iff hdim hp hn hy rfl

/-- For `n ≥ 1`, `𝒪_n = mainOrder K L p n` is a local ring. -/
theorem isLocalRing_mainOrder (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) : IsLocalRing (mainOrder K L p n) := by
  have : Nontrivial L := nontrivial_of_finrank_eq_two hdim
  have : Nontrivial (mainOrder K L p n) := ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_nonunits_add fun x₁ x₂ hx₁ hx₂ ↦ ?_
  obtain ⟨a₁, y₁, hy₁, hx₁'⟩ := mem_mainOrder_iff.mp x₁.2
  obtain ⟨a₂, y₂, hy₂, hx₂'⟩ := mem_mainOrder_iff.mp x₂.2
  simp only [mem_nonunits_iff, isUnit_mainOrder_iff hdim hp hn hy₁ hx₁',
    isUnit_mainOrder_iff hdim hp hn hy₂ hx₂', ← notMem_maximalIdeal, not_not] at hx₁ hx₂
  rw [mem_nonunits_iff, isUnit_mainOrder_iff hdim hp hn (add_mem hy₁ hy₂) (x := x₁ + x₂)
    (a := a₁ + a₂) (by rw [Subalgebra.coe_add, hx₁', hx₂', map_add, mul_add]; ring),
    ← notMem_maximalIdeal, not_not]; exact 𝓂[K].add_mem hx₁ hx₂

theorem mem_nonunits_mainOrder_iff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) (x : mainOrder K L p n) :
    x ∈ nonunits (mainOrder K L p n) ↔
      ∃ y : mainOrder K L p (n - 1), (x : L) = algebraMap 𝒪[K] L p * (y : L) := by
  have hn1 : n = (n - 1) + 1 := by omega
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨a, y, hy, hxeq⟩ := mem_mainOrder_iff.mp x.2
    rw [mem_nonunits_iff, isUnit_mainOrder_iff hdim hp hn hy hxeq, ← notMem_maximalIdeal, not_not,
      hp.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨a₀, rfl⟩
    exact ⟨⟨algebraMap 𝒪[K] L a₀ + algebraMap 𝒪[K] L p ^ (n - 1) * y, mem_mainOrder_iff.mpr
      ⟨a₀, y, hy, rfl⟩⟩, by rw [hxeq, map_mul, mul_add, ← mul_assoc, ← pow_succ', ← hn1]⟩
  · obtain ⟨a₀, z, hz, hy'⟩ := mem_mainOrder_iff.mp y.2
    rw [mem_nonunits_iff, isUnit_mainOrder_iff hdim hp hn hz (a := p * a₀)
      (by rw [hy, hy', map_mul, mul_add, ← mul_assoc, ← pow_succ', ← hn1])]
    exact fun h ↦ hp.not_isUnit (isUnit_of_mul_isUnit_left h)

theorem mem_maximalIdeal_mainOrder_iff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) [IsLocalRing (mainOrder K L p n)]
    (x : mainOrder K L p n) :
    x ∈ IsLocalRing.maximalIdeal (mainOrder K L p n) ↔
      ∃ y : mainOrder K L p (n - 1), (x : L) = algebraMap 𝒪[K] L p * (y : L) :=
  (IsLocalRing.mem_maximalIdeal x).trans (mem_nonunits_mainOrder_iff hdim hp hn x)

/-- The additive index `[𝒪_n : 𝒪_{n+1}]` equals the residue field cardinality `|𝓀[K]|`. -/
theorem relIndex_mainOrder_succ (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) :
    (mainOrder K L p (n + 1)).toSubring.toAddSubgroup.relIndex
        (mainOrder K L p n).toSubring.toAddSubgroup =
      Nat.card 𝓀[K] := by
  obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  let B := mainOrderBasis hdim hp.ne_zero n hΔ
  let φ : mainOrder K L p n →+ 𝓀[K] :=
    { toFun := fun x ↦ residue 𝒪[K] (B.repr x 1)
      map_zero' := by rw [B.repr.map_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero]
      map_add' := fun x y ↦ by rw [B.repr.map_add, Finsupp.coe_add, Pi.add_apply, map_add] }
  have hker : φ.ker = (mainOrder K L p (n + 1)).toSubring.toAddSubgroup.addSubgroupOf
      (mainOrder K L p n).toSubring.toAddSubgroup := by
    ext x; rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    change residue 𝒪[K] (B.repr x 1) = 0 ↔ (x : L) ∈ mainOrder K L p (n + 1)
    rw [residue_eq_zero_iff, hp.maximalIdeal_eq, Ideal.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hsum := congrArg Subtype.val (B.sum_repr x)
      rw [Fin.sum_univ_two, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
        coe_mainOrderBasis_zero, coe_mainOrderBasis_one] at hsum
      exact (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mpr ⟨B.repr x 0, c, by
        rw [← hsum, hc, pow_succ']; simp only [Algebra.smul_def, map_mul]; ring⟩
    · obtain ⟨a, b, hab⟩ := (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mp hx
      have hx' : x = a • B 0 + (p * b) • B 1 := Subtype.ext (by
        rw [Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul, coe_mainOrderBasis_zero,
          coe_mainOrderBasis_one, hab, pow_succ']; simp only [Algebra.smul_def, map_mul]; ring)
      exact ⟨b, by rw [hx', LinearEquiv.map_add, LinearEquiv.map_smul, LinearEquiv.map_smul,
        Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply,
        Pi.smul_apply, B.repr_self, B.repr_self, Finsupp.single_eq_of_ne (by decide),
        Finsupp.single_eq_same]; simp⟩
  have hsurj : Function.Surjective φ := fun z ↦ let ⟨r, hr⟩ := residue_surjective z; ⟨r • B 1, by
    dsimp [φ]; rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, B.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, hr]⟩
  rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective φ hsurj, Nat.card_congr AddSubgroup.topEquiv.toEquiv]

end OrderRankTwo

end MainSequence

/-! ### 5. Finite-index / rank-2 ideals and the traveling map (Theorem 3) -/

section TravelingMap

/-- An ideal of `mainOrder K L p n` of finite index (equivalently, of `𝒪[K]`-rank `2`). -/
@[ext]
structure RankTwoIdeal (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [Algebra K L]
    (p : 𝒪[K]) (n : ℕ) where
  /-- The underlying ideal of `mainOrder K L p n`. -/
  ideal : Ideal (mainOrder K L p n)
  /-- The quotient `mainOrder K L p n ⧸ ideal` is finite. -/
  finite_quotient : Finite (mainOrder K L p n ⧸ ideal)

instance RankTwoIdeal.instFiniteQuotient {K L : Type*} [Field K] [ValuativeRel K] [CommRing L]
    [Algebra K L] {p : 𝒪[K]} {n : ℕ} (I : RankTwoIdeal K L p n) :
    Finite (mainOrder K L p n ⧸ I.ideal) := I.finite_quotient

variable {K : Type*} [Field K] [ValuativeRel K]
variable {L : Type*} [CommRing L] [Algebra K L]

private lemma isUnit_algMap_of_ne_zero {r : 𝒪[K]} (hr : r ≠ 0) :
    IsUnit (algebraMap 𝒪[K] L r) := (Ne.isUnit (coe_ne_zero hr)).map (algebraMap K L)

/-- The ideal `p • J` in `mainOrder K L p (n + 1)` associated to an ideal `J` of
`mainOrder K L p n`. -/
def travelingIdeal {p : 𝒪[K]} {n : ℕ} (J : Ideal (mainOrder K L p n)) :
    Ideal (mainOrder K L p (n + 1)) where
  carrier := {z : mainOrder K L p (n + 1) | ∃ x ∈ J, (z : L) = algebraMap 𝒪[K] L p * (x : L)}
  zero_mem' := ⟨0, J.zero_mem, by simp⟩
  add_mem' := fun ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦
    ⟨x₁ + x₂, J.add_mem hx₁ hx₂, by simp only [Subalgebra.coe_add, h₁, h₂, mul_add]⟩
  smul_mem' c _ := fun ⟨x, hx, hz⟩ ↦ ⟨⟨c.1, mainOrder_succ_le p n c.2⟩ * x,
    J.mul_mem_left _ hx, by change (c : L) * _ = _; rw [hz]; change _ = _ * ((c : L) * _); ring⟩

@[simp] theorem mem_travelingIdeal_iff {p : 𝒪[K]} {n : ℕ} {J : Ideal (mainOrder K L p n)}
    {z : mainOrder K L p (n + 1)} :
    z ∈ travelingIdeal J ↔ ∃ x ∈ J, (z : L) = algebraMap 𝒪[K] L p * (x : L) := Iff.rfl

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsReduced L] [Module.Finite K L]

/-- An ideal `I ⊆ 𝒪_n` has finite index iff it contains a nonzero scalar `r ∈ 𝒪[K]`. -/
theorem finite_quotient_iff_exists_nonzero_int_mem (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp0 : p ≠ 0) {n : ℕ} (I : Ideal (mainOrder K L p n)) :
    Finite (mainOrder K L p n ⧸ I) ↔
      ∃ r : 𝒪[K], r ≠ 0 ∧ algebraMap 𝒪[K] (mainOrder K L p n) r ∈ I := by
  refine ⟨fun _ ↦ ?_, fun ⟨r, hr0, hr_mem⟩ ↦ ?_⟩
  · have : Infinite 𝒪[K] := TauCeti.IsDiscreteValuationRing.infinite
    have hnot := not_injective_infinite_finite
      (fun r : 𝒪[K] ↦ Ideal.Quotient.mk I (algebraMap 𝒪[K] (mainOrder K L p n) r))
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨r₁, r₂, hq, hne⟩ := hnot
    exact ⟨r₁ - r₂, sub_ne_zero.mpr hne, by rw [map_sub, ← Ideal.Quotient.eq]; exact hq⟩
  · obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
    let B := mainOrderBasis hdim hp0 n hΔ; let J : Ideal 𝒪[K] := Ideal.span {r}
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (Ideal.span_singleton_eq_bot.not.mpr hr0) hϖ
    have : Finite (𝒪[K] ⧸ J) := Nat.finite_of_card_ne_zero (by
      rw [show J = 𝓂[K] ^ k by dsimp [J]; rw [hk, ← Ideal.span_singleton_pow, hϖ.maximalIdeal_eq],
        TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
      exact (pow_pos Nat.card_pos k).ne')
    let mk (b : mainOrder K L p n) : (𝒪[K] ⧸ J) →+ (mainOrder K L p n ⧸ I) :=
      QuotientAddGroup.lift J.toAddSubgroup
        { toFun := fun c ↦ Ideal.Quotient.mk I (c • b), map_zero' := by rw [zero_smul, map_zero]
          map_add' := fun _ _ ↦ by rw [add_smul, RingHom.map_add] } fun c hc ↦ by
        obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hc; change Ideal.Quotient.mk I _ = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, show (r * s) • b = (s • b) * algebraMap 𝒪[K] _ r by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]; ring]; exact I.mul_mem_left _ hr_mem
    refine Finite.of_surjective (fun q : (𝒪[K] ⧸ J) × (𝒪[K] ⧸ J) ↦ mk (B 0) q.1 + mk (B 1) q.2)
      fun q ↦ let ⟨x, hx⟩ := Ideal.Quotient.mk_surjective q
      ⟨(Ideal.Quotient.mk J (B.repr x 0), Ideal.Quotient.mk J (B.repr x 1)), hx ▸ by
        have hsum := B.sum_repr x; rw [Fin.sum_univ_two] at hsum
        change Ideal.Quotient.mk I (B.repr x 0 • B 0) +
          Ideal.Quotient.mk I (B.repr x 1 • B 1) = Ideal.Quotient.mk I x
        rw [← RingHom.map_add, hsum]⟩

/-- An ideal `I ⊆ 𝒪_n` has finite index iff it contains an element that is a unit in `L`. -/
theorem finite_quotient_iff_exists_isUnit (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp0 : p ≠ 0) {n : ℕ} (I : Ideal (mainOrder K L p n)) :
    Finite (mainOrder K L p n ⧸ I) ↔ ∃ a ∈ I, IsUnit (a : L) := by
  rw [finite_quotient_iff_exists_nonzero_int_mem hdim hp0]
  refine ⟨fun ⟨r, hr0, hr_mem⟩ ↦ ⟨algebraMap 𝒪[K] _ r, hr_mem, isUnit_algMap_of_ne_zero hr0⟩,
    fun ⟨a, haI, ⟨u, hu⟩⟩ ↦ ?_⟩
  obtain ⟨r₀, hr₀0, hr₀⟩ := exists_nonzero_smul_mem_integralClosure hdim ((u⁻¹ : Lˣ) : L)
  let b : mainOrder K L p n := ⟨algebraMap K L ((p ^ n * r₀ : 𝒪[K]) : K) * ((u⁻¹ : Lˣ) : L),
    mem_mainOrder_iff.mpr ⟨0, algebraMap K L (r₀ : K) * ((u⁻¹ : Lˣ) : L), hr₀, by
      push_cast; simp only [algMap_int_eq, zero_add]; ring⟩⟩
  have hba : algebraMap 𝒪[K] (mainOrder K L p n) (p ^ n * r₀) = b * a := Subtype.ext (by
    change algebraMap K L ((p ^ n * r₀ : 𝒪[K]) : K) = (b : L) * (a : L)
    dsimp [b]; rw [← hu, mul_assoc, Units.inv_mul, mul_one])
  exact ⟨p ^ n * r₀, mul_ne_zero (pow_ne_zero n hp0) hr₀0, hba ▸ I.mul_mem_left b haI⟩

/-- An ideal `I ⊆ 𝒪_n` has finite index iff its image spans `L` over `K`. -/
theorem finite_quotient_iff_span_eq_top (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp0 : p ≠ 0) {n : ℕ} (I : Ideal (mainOrder K L p n)) :
    Finite (mainOrder K L p n ⧸ I) ↔
      Submodule.span K ((↑) '' (I : Set (mainOrder K L p n)) : Set L) = ⊤ := by
  classical
  rw [finite_quotient_iff_exists_nonzero_int_mem hdim hp0]; constructor
  · rintro ⟨r, hr0, hr_mem⟩; rw [eq_top_iff]; rintro v -
    obtain ⟨s, hs0, hsv⟩ := exists_nonzero_smul_mem_integralClosure hdim v
    let w : mainOrder K L p n := ⟨algebraMap K L ((p ^ n * s : 𝒪[K]) : K) * v,
      mem_mainOrder_iff.mpr ⟨0, algebraMap K L (s : K) * v, hsv,
        by push_cast; simp only [algMap_int_eq, zero_add]; ring⟩⟩
    have hrs : (r : K) * ((p : K) ^ n * (s : K)) ≠ 0 := mul_ne_zero (coe_ne_zero hr0)
      (mul_ne_zero (pow_ne_zero n (coe_ne_zero hp0)) (coe_ne_zero hs0))
    refine (show v = ((r : K) * ((p : K) ^ n * (s : K)))⁻¹ •
        ((algebraMap 𝒪[K] (mainOrder K L p n) r * w : mainOrder K L p n) : L) by
      change v = _ • (algebraMap K L (r : K) * (algebraMap K L ((p ^ n * s : 𝒪[K]) : K) * v))
      rw [Subring.coe_mul, Subring.coe_pow, Algebra.smul_def, ← mul_assoc (algebraMap K L _),
        ← map_mul, ← mul_assoc, ← map_mul, mul_assoc _ (r : K), inv_mul_cancel₀ hrs, map_one,
        one_mul]) ▸
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, I.mul_mem_right w hr_mem, rfl⟩)
  · intro htop
    obtain ⟨f, t, ht, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp
      (htop.symm ▸ trivial : (1 : L) ∈ Submodule.span K ((↑) '' (I : Set (mainOrder K L p n))))
    have : IsFractionRing 𝒪[K] K :=
      Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
    choose num den hden hfrac using fun x : t ↦ IsFractionRing.div_surjective (A := 𝒪[K]) (f x.1)
    let D : 𝒪[K] := ∏ x ∈ t.attach, den x
    let c (x : t) : 𝒪[K] := num x * ∏ y ∈ t.attach.erase x, den y
    refine ⟨D, Finset.prod_ne_zero_iff.mpr fun x _ ↦ nonZeroDivisors.ne_zero (hden x), ?_⟩
    rw [show algebraMap 𝒪[K] (mainOrder K L p n) D =
        ∑ x ∈ t.attach, algebraMap 𝒪[K] _ (c x) * Classical.choose (ht x.2) from Subtype.ext (by
      push_cast; simp only [algMap_int_eq]
      conv_lhs => rw [← mul_one (algebraMap K L (D : K)), ← hsum, Finset.mul_sum,
        ← Finset.sum_attach t (fun a ↦ algebraMap K L (D : K) * (f a • a))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hden0 := coe_ne_zero (nonZeroDivisors.ne_zero (hden x))
      have hc : (D : K) * f x.1 = (c x : K) := by
        dsimp [D, c]; rw [(Finset.mul_prod_erase t.attach den (Finset.mem_attach t x)).symm,
          Subring.coe_mul, ← hfrac x]
        simp only [Algebra.algebraMap_ofSubsemiring_apply]; field_simp
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hc, (Classical.choose_spec (ht x.2)).2])]
    exact I.sum_mem fun x _ ↦ I.mul_mem_left _ (Classical.choose_spec (ht x.2)).1

/-- An ideal `I ⊆ 𝒪_n` has finite index iff it has `𝒪[K]`-rank `2`. -/
theorem finite_quotient_iff_finrank_eq_two (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp0 : p ≠ 0) {n : ℕ} (I : Ideal (mainOrder K L p n)) :
    Finite (mainOrder K L p n ⧸ I) ↔ Module.finrank 𝒪[K] (I.restrictScalars 𝒪[K]) = 2 := by
  have := mainOrder_moduleFree hdim hp0 n; have := mainOrder_moduleFinite hdim hp0 n
  have hfin2 : Module.finrank 𝒪[K] (mainOrder K L p n) = 2 := mainOrder_finrank hdim hp0 n
  constructor
  · intro hfin
    obtain ⟨r, hr0, hr_mem⟩ := (finite_quotient_iff_exists_nonzero_int_mem hdim hp0 I).mp hfin
    let f : mainOrder K L p n →ₗ[𝒪[K]] I.restrictScalars 𝒪[K] :=
      { toFun := fun x ↦ ⟨x * algebraMap 𝒪[K] _ r, I.mul_mem_left x hr_mem⟩
        map_add' := fun x y ↦ Subtype.ext (add_mul x y _)
        map_smul' := fun c x ↦ Subtype.ext (by simp [Algebra.smul_def]; ring) }
    have hinj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
      simpa [f, algMap_int_eq, mul_left_comm, ← map_mul, inv_mul_cancel₀ (coe_ne_zero hr0)]
        using congrArg (algebraMap K L (r : K)⁻¹ * ·)
          (congrArg (fun z : I.restrictScalars 𝒪[K] ↦ ((z : mainOrder K L p n) : L)) hxy)
    have h1 := hfin2 ▸ LinearMap.finrank_le_finrank_of_injective hinj
    have h2 := hfin2 ▸ Submodule.finrank_le (I.restrictScalars 𝒪[K]); omega
  · intro hrank; rw [finite_quotient_iff_span_eq_top hdim hp0]
    let M : Submodule 𝒪[K] L := (I.restrictScalars 𝒪[K]).map (mainOrder K L p n).val.toLinearMap
    have hMrank : Module.finrank 𝒪[K] M = 2 := (Submodule.equivMapOfInjective
      (mainOrder K L p n).val.toLinearMap Subtype.val_injective _).finrank_eq.symm.trans hrank
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := 𝒪[K]) (M := M) hMrank.symm.le
    let v : Fin 2 → L := fun i ↦ (f i : L)
    have hv_li : LinearIndependent K v := by
      have : IsFractionRing 𝒪[K] K :=
        Valuation.Integers.isFractionRing (Valuation.integer.integers (valuation K))
      rw [Fintype.linearIndependent_iff]; intro c hc i
      choose a d hd hq using fun j : Fin 2 ↦ IsFractionRing.div_surjective (A := 𝒪[K]) (c j)
      have hk (j : Fin 2) : (d j : K) * c j = (a j : K) := by
        rw [← hq j, Algebra.algebraMap_ofSubsemiring_apply]
        exact mul_div_cancel₀ _ (coe_ne_zero (nonZeroDivisors.ne_zero (hd j)))
      have hM0 : (d 1 * a 0) • f 0 + (d 0 * a 1) • f 1 = 0 := Subtype.ext (by
        have hmul := congrArg (algebraMap K L ((d 0 * d 1 : 𝒪[K]) : K) * ·)
          (by simpa [Fin.sum_univ_two] using hc : c 0 • v 0 + c 1 • v 1 = 0)
        simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, Algebra.smul_def,
          algMap_int_eq]; rw [mul_zero, mul_add] at hmul
        simpa [v, Algebra.smul_def, ← mul_assoc, ← map_mul,
          show (d 0 : K) * (d 1 : K) * c 0 = ((d 1 * a 0 : 𝒪[K]) : K) by
            rw [mul_right_comm, hk 0, Subring.coe_mul, mul_comm],
          show (d 0 : K) * (d 1 : K) * c 1 = ((d 0 * a 1 : 𝒪[K]) : K) by
            rw [mul_assoc, hk 1, Subring.coe_mul]] using hmul)
      have hcoeff := Fintype.linearIndependent_iff.mp hf
        (fun j ↦ if j = 0 then d 1 * a 0 else d 0 * a 1) (by simpa [Fin.sum_univ_two] using hM0)
      have hz0 : a 0 = 0 := by simpa [nonZeroDivisors.ne_zero (hd 1)] using hcoeff 0
      have hz1 : a 1 = 0 := by simpa [nonZeroDivisors.ne_zero (hd 0)] using hcoeff 1
      fin_cases i <;> simp [← hq 0, ← hq 1, hz0, hz1]
    have hv_top : Submodule.span K (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hv_li).trans (by simp [hdim]))
    exact eq_top_iff.mpr (hv_top ▸ Submodule.span_mono fun _ ⟨i, hi⟩ ↦
      let ⟨x, hxI, hxi⟩ := (f i).2; ⟨x, hxI, hxi.trans hi⟩)

/-- The **traveling map** `T_n : ℐ_n → ℐ_{n+1}`, `J ↦ p J`. -/
def travelingMap (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0) (n : ℕ)
    (J : RankTwoIdeal K L p n) : RankTwoIdeal K L p (n + 1) where
  ideal := travelingIdeal J.ideal
  finite_quotient := by
    rw [finite_quotient_iff_exists_isUnit hdim hp0]
    obtain ⟨a, haJ, ha_unit⟩ :=
      (finite_quotient_iff_exists_isUnit hdim hp0 J.ideal).mp J.finite_quotient
    exact ⟨⟨algebraMap 𝒪[K] L p * (a : L), mul_mem_mainOrder_succ_of_mem_mainOrder a.2⟩,
      mem_travelingIdeal_iff.mpr ⟨a, haJ, rfl⟩, (isUnit_algMap_of_ne_zero hp0).mul ha_unit⟩

@[simp] theorem travelingMap_ideal (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0)
    (n : ℕ) (J : RankTwoIdeal K L p n) :
    (travelingMap hdim hp0 n J).ideal = travelingIdeal J.ideal := by rfl

/-- **Theorem 3 (`thm: travelingmap`, part 1)**: the traveling map `T_n` is injective. -/
theorem travelingMap_injective (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp0 : p ≠ 0) (n : ℕ) :
    Function.Injective (travelingMap hdim hp0 n) := fun J₁ J₂ hJ ↦ by
  have hin : ∀ {A B : RankTwoIdeal K L p n}, travelingIdeal A.ideal = travelingIdeal B.ideal →
      ∀ x ∈ A.ideal, x ∈ B.ideal := fun hAB x hx ↦ by
    obtain ⟨y, hy, hyz⟩ := mem_travelingIdeal_iff (z := ⟨algebraMap 𝒪[K] L p * (x : L),
      mul_mem_mainOrder_succ_of_mem_mainOrder x.2⟩).mp
      (hAB ▸ mem_travelingIdeal_iff.mpr ⟨x, hx, rfl⟩)
    exact (Subtype.ext ((isUnit_algMap_of_ne_zero hp0).mul_left_cancel hyz) : x = y) ▸ hy
  have hI : travelingIdeal J₁.ideal = travelingIdeal J₂.ideal := congrArg RankTwoIdeal.ideal hJ
  ext x; exact ⟨hin hI x, hin hI.symm x⟩

/-- **Theorem 3 (`thm: travelingmap`, part 2a)**: every ideal in the image of `T_n` is
non-principal. -/
theorem not_isPrincipal_of_mem_range_travelingMap (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (J : RankTwoIdeal K L p n) :
    ¬ (travelingMap hdim hp.ne_zero n J).ideal.IsPrincipal := by
  rintro ⟨⟨g, hg⟩⟩
  have hg_mem : g ∈ travelingIdeal J.ideal :=
    (travelingMap_ideal hdim hp.ne_zero n J ▸ hg) ▸ Ideal.mem_span_singleton_self g
  obtain ⟨w, hwJ, hgw⟩ := mem_travelingIdeal_iff.mp hg_mem
  obtain ⟨z, hz_mem, hz_unit⟩ := (finite_quotient_iff_exists_isUnit hdim hp.ne_zero _).mp
    (travelingMap hdim hp.ne_zero n J).finite_quotient
  rw [hg, Ideal.mem_span_singleton] at hz_mem; obtain ⟨q, rfl⟩ := hz_mem
  rw [Subalgebra.coe_mul, hgw] at hz_unit
  have hw_unit : IsUnit (w : L) := (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hz_unit).1).2
  obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  let B₀ := mainOrderBasis hdim hp.ne_zero n hΔ
  let pz : mainOrder K L p (n + 1) := ⟨algebraMap 𝒪[K] L p * ((B₀ 1 * w : mainOrder K L p n) : L),
    mul_mem_mainOrder_succ_of_mem_mainOrder (B₀ 1 * w).2⟩
  have hpz_mem : pz ∈ (travelingMap hdim hp.ne_zero n J).ideal :=
    mem_travelingIdeal_iff.mpr ⟨_, J.ideal.mul_mem_left _ hwJ, rfl⟩
  rw [hg] at hpz_mem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hpz_mem : pz ∈ Ideal.span {g})
  have hB1 : (B₀ 1 : L) = (c : L) :=
    ((isUnit_algMap_of_ne_zero hp.ne_zero).mul hw_unit).mul_right_cancel
      (by have h := congrArg Subtype.val hc; simp only [pz, Subalgebra.coe_mul, hgw] at h
          linear_combination h)
  obtain ⟨a, b, hab⟩ := (mem_mainOrder_iff_of_adjoin_eq_top hdim hΔ).mp (show
    algebraMap 𝒪[K] L p ^ n * (Δ : L) ∈ mainOrder K L p (n + 1) by
      rw [← coe_mainOrderBasis_one hdim hp.ne_zero n hΔ, hB1]; exact c.2)
  have hcoeff := (Fintype.linearIndependent_iff.mp (ambientBasis hdim hΔ).linearIndependent)
    (fun j ↦ if j = 0 then -(a : K) else (p : K) ^ n - (b : K) * (p : K) ^ (n + 1)) (by
      simpa [Fin.sum_univ_two, Algebra.smul_def, algMap_int_eq] using (by
        simp only [map_sub, map_mul, map_pow]; linear_combination hab :
        -algebraMap 𝒪[K] L a + algebraMap 𝒪[K] L (p ^ n - b * p ^ (n + 1)) * (Δ : L) = 0)) 1
  have h1 : 1 = b * p := mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) (by
    have hpn : p ^ n = b * p ^ (n + 1) := Subtype.ext (sub_eq_zero.mp (by simpa using hcoeff))
    rw [mul_one]; nth_rw 1 [hpn]; rw [pow_succ']; ring)
  exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨b, by rw [mul_comm, ← h1]⟩)

private lemma le_of_pow_dvd_pow {R : Type*} [CommRing R] [IsDomain R] {p : R}
    (hp : Irreducible p) {a b : ℕ} (h : p ^ a ∣ p ^ b) : a ≤ b := by_contra fun hlt ↦ by
  obtain ⟨s, hs⟩ := h
  have h1 : 1 = p ^ (a - b) * s := mul_left_cancel₀ (pow_ne_zero b hp.ne_zero)
    (by rw [mul_one]; nth_rw 1 [hs]; rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)])
  exact hp.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self p (by omega)) ⟨s, h1⟩))

private lemma exists_unit_mul_pow_of_dvd_mul_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {p a : R} (hp : Irreducible p) {m : ℕ}
    (hd2 : p ^ m ∣ p * a) (hnd : ¬ p ^ m ∣ a) : ∃ u : Rˣ, p * a = (u : R) * p ^ m := by
  obtain ⟨t, u, ht⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (x := a) (fun h ↦ hnd (h ▸ dvd_zero _)) hp
  have htm : t < m :=
    not_le.mp fun hge ↦ hnd (dvd_trans (pow_dvd_pow p hge) ⟨u, by rw [ht, mul_comm]⟩)
  have hmt1 : m ≤ t + 1 := not_lt.mp fun hgt ↦ by
    obtain ⟨w, hw⟩ := hd2
    have hdiv : (u : R) = p ^ (m - (t + 1)) * w := mul_left_cancel₀ (pow_ne_zero (t + 1)
      hp.ne_zero) (by rw [show p ^ (t + 1) * (u : R) = p * a by rw [ht, pow_succ']; ring, hw,
        ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)])
    exact hp.not_isUnit
      (isUnit_of_dvd_unit (dvd_trans (dvd_pow_self p (by omega)) ⟨w, hdiv⟩) u.isUnit)
  exact ⟨u, by rw [ht, ← show t + 1 = m by omega, pow_succ']; ring⟩

/-- **Theorem 3 (`thm: travelingmap`, part 2)**: `I ∈ Set.range (T_n)` iff `I` is
non-principal. -/
theorem mem_range_travelingMap_iff_not_isPrincipal (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) (I : RankTwoIdeal K L p (n + 1)) :
    I ∈ Set.range (travelingMap hdim hp.ne_zero n) ↔ ¬ I.ideal.IsPrincipal := by
  refine ⟨fun ⟨J, hJ⟩ ↦ hJ ▸ not_isPrincipal_of_mem_range_travelingMap hdim hp n J, fun hnp ↦ ?_⟩
  let ι := algebraMap 𝒪[K] (mainOrder K L p (n + 1))
  let ι₀ := algebraMap 𝒪[K] (mainOrder K L p n); let ιL := algebraMap 𝒪[K] L
  have hcoe (r : 𝒪[K]) : (ι r : L) = ιL r := rfl; have hcoe₀ r : (ι₀ r : L) = ιL r := rfl
  obtain ⟨Δ, hΔ⟩ := exists_integralClosure_adjoin_eq_top (K := K) (L := L) hdim
  let B := mainOrderBasis hdim hp.ne_zero (n + 1) hΔ
  let B₀ := mainOrderBasis hdim hp.ne_zero n hΔ
  have hB1 : (B 1 : L) = ιL p ^ (n + 1) * (Δ : L) := coe_mainOrderBasis_one hdim hp.ne_zero _ hΔ
  have hB₀1 : (B₀ 1 : L) = ιL p ^ n * (Δ : L) := coe_mainOrderBasis_one hdim hp.ne_zero n hΔ
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (s := Ideal.comap ι I.ideal) (fun h ↦ let ⟨r, hr0, hrm⟩ :=
      (finite_quotient_iff_exists_nonzero_int_mem hdim hp.ne_zero I.ideal).mp I.finite_quotient
      hr0 (Ideal.mem_bot.mp (h ▸ Ideal.mem_comap.mpr hrm))) hp
  have hpm_mem : ι (p ^ m) ∈ I.ideal := Ideal.mem_comap.mp (hm ▸ Ideal.subset_span rfl)
  let I₁ : Ideal 𝒪[K] := (I.ideal.restrictScalars 𝒪[K]).map (B.coord 1)
  have hpm_I₁ : p ^ m ∈ I₁ :=
    ⟨ι (p ^ m) * B 1, I.ideal.mul_mem_right _ hpm_mem, by rw [← Algebra.smul_def]; simp⟩
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (fun h ↦ pow_ne_zero m hp.ne_zero (Ideal.mem_bot.mp (h ▸ hpm_I₁))) hp
  have hkm_le : k ≤ m := le_of_pow_dvd_pow hp (Ideal.mem_span_singleton.mp (hk ▸ hpm_I₁))
  obtain ⟨y₀, hy₀_mem, hy₀_coord⟩ : p ^ k ∈ I₁ := hk ▸ Ideal.subset_span rfl
  set a₀ : 𝒪[K] := B.repr y₀ 0
  have hy₀_eq : y₀ = ι a₀ + ι (p ^ k) * B 1 := by
    have h := B.sum_repr y₀; rw [Fin.sum_univ_two, mainOrderBasis_zero, Algebra.smul_def,
      mul_one, Algebra.smul_def, show B.repr y₀ 1 = p ^ k from hy₀_coord] at h; exact h.symm
  have hhnf : ∀ y ∈ I.ideal, ∃ c d : 𝒪[K], y = ι c * y₀ + ι (d * p ^ m) := fun y hy ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (hk ▸ Submodule.mem_map_of_mem hy : B.coord 1 y ∈ Ideal.span {p ^ k})
    have h1 : B.repr (y - ι c * y₀) 1 = 0 := by
      rw [← Algebra.smul_def]; change B.coord 1 (y - c • y₀) = 0
      rw [map_sub, map_smul, smul_eq_mul, hy₀_coord, hc, mul_comm, sub_self]
    have hsub : y - ι c * y₀ = ι (B.repr (y - ι c * y₀) 0) := by
      have h := B.sum_repr (y - ι c * y₀); rw [Fin.sum_univ_two, h1, zero_smul, add_zero,
        mainOrderBasis_zero, Algebra.smul_def, mul_one] at h; exact h.symm
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hm ▸ Ideal.mem_comap.mpr
      (hsub ▸ I.ideal.sub_mem hy (I.ideal.mul_mem_left _ hy₀_mem)))
    exact ⟨c, d, by rw [hd, mul_comm (p ^ m) d] at hsub; linear_combination hsub⟩
  have hnot_sp : ∀ g ∈ I.ideal, y₀ ∈ Ideal.span {g} → ι (p ^ m) ∈ Ideal.span {g} → False :=
    fun g hg hy₀_sp hpm_sp ↦ hnp ⟨⟨g, Ideal.ext fun y ↦ ⟨fun hy ↦ let ⟨c, d', h⟩ := hhnf y hy
      h ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy₀_sp) (map_mul ι d' (p ^ m) ▸
        Ideal.mul_mem_left _ _ hpm_sp), fun hy ↦ let ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hy
      hw ▸ I.ideal.mul_mem_right w hg⟩⟩⟩
  have hkm : k < m := lt_of_le_of_ne hkm_le fun hkeq ↦ by
    obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.mp (hm ▸ show a₀ ∈ Ideal.comap ι I.ideal from by
      have h := I.ideal.sub_mem hy₀_mem (I.ideal.mul_mem_right (B 1) (hkeq ▸ hpm_mem))
      change ι a₀ ∈ I.ideal; rwa [hy₀_eq, add_sub_cancel_right] at h)
    exact hnot_sp (ι (p ^ m)) hpm_mem (Ideal.mem_span_singleton.mpr ⟨ι q₀ + B 1, by
      rw [hy₀_eq, hq₀, mul_comm (p ^ m) q₀, ← hkeq]; simp only [map_mul]; ring⟩)
      (Ideal.subset_span rfl)
  have hpk1_dvd : p ^ (k + 1) ∣ a₀ := by_contra fun hnd ↦ by
    obtain ⟨r, u, ha₀_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := a₀) (fun h ↦ hnd (h ▸ dvd_zero _)) hp
    have hrk : r ≤ k := not_lt.mp fun hgt ↦ hnd ⟨u * p ^ (r - (k + 1)), by
      rw [ha₀_eq, mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
    let z : mainOrder K L p (n + 1) := ι (u : 𝒪[K]) + ι (p ^ (k - r)) * B 1
    obtain ⟨zu, hzu⟩ := (isUnit_mainOrder_iff hdim hp (by omega)
      (mul_mem (algebraMap_mem _ _) Δ.2) (by
        simp only [z, Subalgebra.coe_add, Subalgebra.coe_mul, hcoe, hB1]; ring :
        (z : L) = ιL (u : 𝒪[K]) + ιL p ^ (n + 1) * (ιL (p ^ (k - r)) * (Δ : L)))).mpr u.isUnit
    have hyz : y₀ = ι (p ^ r) * z := by
      dsimp [z]; rw [hy₀_eq, ha₀_eq, mul_add, ← map_mul, mul_comm (p ^ r) (u : 𝒪[K]),
        ← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hrk]
    have hpr : p ^ r ∈ Ideal.comap ι I.ideal := Ideal.mem_comap.mpr
      ((show ι (p ^ r) = (zu⁻¹ : _ˣ) * y₀ by
        rw [hyz, ← hzu, mul_left_comm, Units.inv_mul, mul_one]) ▸ I.ideal.mul_mem_left _ hy₀_mem)
    rw [hm, Ideal.mem_span_singleton] at hpr; have := le_of_pow_dvd_pow hp hpr; omega
  rcases hpk1_dvd with ⟨q, hq⟩
  let τ := integralTrace hdim Δ; let d := integralNorm hdim Δ
  let Q := q ^ 2 + p ^ n * τ * q + p ^ (2 * n) * d
  let c₀ : mainOrder K L p (n + 1) := ι (p * (q + p ^ n * τ)) - B 1
  have hy₀L : (y₀ : L) = ιL p ^ (k + 1) * (ιL q + (B₀ 1 : L)) := by
    rw [hy₀_eq, hq]; simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
      hcoe, map_mul, map_pow, hB1, hB₀1, pow_succ']; ring
  have hy₀_c₀ : y₀ * c₀ = ι (p ^ (k + 2) * Q) := Subtype.ext (by
    have hsqΔ : (Δ : L) ^ 2 = ιL τ * (Δ : L) - ιL d := by
      linear_combination coe_sq_sub_integralTrace_mul_add_integralNorm hdim Δ
    rw [Subalgebra.coe_mul, hcoe, map_mul, map_pow, hy₀L]
    simp only [Q, c₀, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_add,
      Subalgebra.coe_pow, hcoe, hB1, hB₀1, map_add, map_mul, map_pow, pow_succ, mul_comm 2 n,
      pow_mul]
    linear_combination -(ιL p ^ (k + 1) * ιL p * (ιL p ^ n) ^ 2) * hsqΔ)
  have hQ_dvd1 : p ^ m ∣ p ^ (k + 1) * Q := by_contra fun hnd ↦ by
    have hmul : p * (p ^ (k + 1) * Q) = p ^ (k + 2) * Q := by rw [← mul_assoc, ← pow_succ']
    obtain ⟨u, hpm_eq⟩ := exists_unit_mul_pow_of_dvd_mul_not_dvd hp (Ideal.mem_span_singleton.mp
      (hm ▸ show ι (p * (p ^ (k + 1) * Q)) ∈ I.ideal from
        hmul.symm ▸ hy₀_c₀ ▸ I.ideal.mul_mem_right c₀ hy₀_mem)) hnd
    exact hnot_sp y₀ hy₀_mem (Ideal.subset_span rfl) (Ideal.mem_span_singleton.mpr
      ⟨ι (u⁻¹ : 𝒪[K]ˣ) * c₀, by
        rw [show p ^ m = (u⁻¹ : 𝒪[K]ˣ) * ((u : 𝒪[K]) * p ^ m) by
          rw [← mul_assoc, Units.inv_mul, one_mul], ← hpm_eq, hmul, map_mul, ← hy₀_c₀]; ring⟩)
  have hQ_mem : ι (p ^ (k + 1) * Q) ∈ I.ideal :=
    Ideal.mem_comap.mp (hm ▸ Ideal.mem_span_singleton.mpr hQ_dvd1)
  have hy_div : ∀ y ∈ I.ideal, ∃ x : mainOrder K L p n, (y : L) = ιL p * (x : L) := fun y hy ↦ by
    obtain ⟨c, d', hy_eq⟩ := hhnf y hy
    have hm1 : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    refine ⟨ι₀ c * (ι₀ (p ^ k * q) + ι₀ (p ^ k) * B₀ 1) + ι₀ (d' * p ^ (m - 1)), by
      rw [hy_eq]; simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hcoe,
        hcoe₀, map_mul, map_pow, hm1, hy₀L, pow_succ']; ring⟩
  have hB1y0 : ιL (q + p ^ n * τ) * (y₀ : L) - ιL (p ^ (k + 1) * Q) = (B₀ 1 : L) * (y₀ : L) :=
    (isUnit_algMap_of_ne_zero hp.ne_zero).mul_left_cancel (by
      have hmul := congrArg (fun t : mainOrder K L p (n + 1) ↦ (t : L)) hy₀_c₀
      have hBp : (B 1 : L) = ιL p * (B₀ 1 : L) := by rw [hB1, hB₀1, pow_succ']; ring
      simp only [Subalgebra.coe_mul, hcoe, c₀, Subalgebra.coe_sub] at hmul
      rw [mul_sub, ← map_mul, ← mul_assoc p (p ^ (k + 1)) Q, ← pow_succ', ← hmul, hBp]
      simp only [map_mul]; ring)
  have h_rem : ιL (p ^ (m - 1 - k)) * (y₀ : L) - ιL (q * p ^ m) = (B₀ 1 : L) * ιL (p ^ m) := by
    rw [hy₀L, ← mul_assoc, ← map_pow, ← map_mul, show p ^ (m - 1 - k) * p ^ (k + 1) = p ^ m by
      rw [← pow_add]; congr 1; omega, map_mul]; ring
  have hB1_mul : ∀ y ∈ I.ideal, ∃ z ∈ I.ideal, (z : L) = (B₀ 1 : L) * (y : L) := fun y hy ↦ by
    obtain ⟨c, d', hy_eq⟩ := hhnf y hy
    refine ⟨ι c * (ι (q + p ^ n * τ) * y₀ - ι (p ^ (k + 1) * Q)) +
        ι d' * (ι (p ^ (m - 1 - k)) * y₀ - ι (q * p ^ m)),
      I.ideal.add_mem (I.ideal.mul_mem_left _ (I.ideal.sub_mem
        (I.ideal.mul_mem_left _ hy₀_mem) hQ_mem)) (I.ideal.mul_mem_left _ (I.ideal.sub_mem
          (I.ideal.mul_mem_left _ hy₀_mem)
          (map_mul ι q (p ^ m) ▸ I.ideal.mul_mem_left _ hpm_mem))),
      by simp only [map_mul] at hB1y0 h_rem; rw [hy_eq]
         simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, hcoe, map_mul]
         linear_combination ιL c * hB1y0 + ιL d' * h_rem⟩
  let J₀ : Ideal (mainOrder K L p n) :=
    { carrier := {x : mainOrder K L p n | ∃ y ∈ I.ideal, (y : L) = ιL p * (x : L)}
      zero_mem' := ⟨0, I.ideal.zero_mem, by simp⟩
      add_mem' := fun ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
        ⟨y₁ + y₂, I.ideal.add_mem hy₁ hy₂, by simp [h₁, h₂, mul_add]⟩
      smul_mem' := fun r x ⟨y, hy, hyx⟩ ↦ by
        obtain ⟨z, hz, hzy⟩ := hB1_mul y hy
        have hrL := congrArg Subtype.val (B₀.sum_repr r)
        rw [Fin.sum_univ_two, mainOrderBasis_zero, Algebra.smul_def, mul_one,
          Algebra.smul_def] at hrL
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, coe_algebraMap_subalg] at hrL
        refine ⟨ι (B₀.repr r 0) * y + ι (B₀.repr r 1) * z,
          I.ideal.add_mem (I.ideal.mul_mem_left _ hy) (I.ideal.mul_mem_left _ hz), by
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul, hcoe, smul_eq_mul]
          rw [← hrL, hzy, hyx]; ring⟩ }
  refine ⟨⟨J₀, (finite_quotient_iff_exists_isUnit hdim hp.ne_zero _).mpr ?_⟩, ?_⟩
  · obtain ⟨z, hz_mem, hz_unit⟩ :=
      (finite_quotient_iff_exists_isUnit hdim hp.ne_zero I.ideal).mp I.finite_quotient
    obtain ⟨w, hpw⟩ := hy_div z hz_mem
    exact ⟨w, ⟨z, hz_mem, hpw⟩, by rw [hpw] at hz_unit; exact isUnit_of_mul_isUnit_right hz_unit⟩
  · ext z; rw [travelingMap_ideal, mem_travelingIdeal_iff]
    exact ⟨fun ⟨x, ⟨y, hy, hyx⟩, hzx⟩ ↦ (Subtype.ext (hzx.trans hyx.symm) : z = y) ▸ hy,
      fun hz ↦ let ⟨x, hzx⟩ := hy_div z hz; ⟨x, ⟨z, hz, hzx⟩, hzx⟩⟩

/-- **Theorem 3 (`thm: travelingmap`, `BijOn` form)**: `travelingMap` is a bijection from
`RankTwoIdeal K L p n` onto the non-principal rank-2 ideals of `mainOrder K L p (n + 1)`. -/
theorem travelingMap_bijOn_nonPrincipal (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) :
    Set.BijOn (travelingMap hdim hp.ne_zero n) Set.univ
      {I : RankTwoIdeal K L p (n + 1) | ¬ I.ideal.IsPrincipal} :=
  ⟨fun J _ ↦ not_isPrincipal_of_mem_range_travelingMap hdim hp n J,
    fun _ _ _ _ h ↦ travelingMap_injective hdim hp.ne_zero n h,
    fun I hnp ↦ let ⟨J, hJ⟩ := (mem_range_travelingMap_iff_not_isPrincipal hdim hp n I).mpr hnp
      ⟨J, Set.mem_univ J, hJ⟩⟩

end TravelingMap

end Papers.arxiv_2601_08365
