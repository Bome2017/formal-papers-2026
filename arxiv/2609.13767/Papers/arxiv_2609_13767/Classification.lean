module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Plakosh, O. O. Pypka, "Dedekind
   Poisson Algebras over Arbitrary Fields", arXiv:2609.13767, https://arxiv.org/abs/2609.13767.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13767.CanonicalModels

/-!
# Classification of Dedekind Poisson Algebras (Section 6)

Formalization of Section 6 of *Dedekind Poisson Algebras over
Arbitrary Fields* (`arXiv:2609.13767`) by A. I. Plakosh and O. O. Pypka.

## Main declarations

- `Papers.arxiv_2609_13767.isDedekindPoisson_of_isCanonicalTypeI`,
  `Papers.arxiv_2609_13767.isDedekindPoisson_of_isCanonicalTypeII`: converse of the
  classification theorem for abstract Type (I) and Type (II) decompositions.
- `Papers.arxiv_2609_13767.isCanonicalTypeI_or_isCanonicalTypeII_of_isDedekind`: forward
  classification.
- `Papers.arxiv_2609_13767.thm_main`, `Papers.arxiv_2609_13767.thm_main_converse`: the main
  classification theorem over arbitrary fields and without finite-dimensionality assumptions.
- `Papers.arxiv_2609_13767.TypeIPoisson.isDedekindPoisson`,
  `Papers.arxiv_2609_13767.TypeIISpace.isCanonicalTypeII`,
  `Papers.arxiv_2609_13767.TypeIISpace.isDedekindPoisson`: concrete Type (I) and Type (II)
  realizations.
- `Papers.arxiv_2609_13767.nilSquare_eq_bot_of_isCanonicalTypeI`,
  `Papers.arxiv_2609_13767.nilSquare_ne_bot_of_isCanonicalTypeII`,
  `Papers.arxiv_2609_13767.not_nonUnitalAlgEquiv_of_typeI_typeII`: disjointness of Type (I) and
  Type (II) up to isomorphism.
- `Papers.arxiv_2609_13767.cor_derived_small`: $\dim_F [P, P] \le 1$,
  $[P, P] \subseteq P^2 \cap \mathrm{Ann}(P(+,\cdot)) \cap \zeta(P(+,[\,,\,]))$, and
  $[[P, P], P] = 0$.
- `Papers.arxiv_2609_13767.cor_unital`: every nonzero unital Dedekind Poisson algebra is
  isomorphic to $F$ with zero Lie bracket.

## Source correspondence

From `dedekind_poisson_algebras.tex`:
- Theorem `\label{thm:main}`: `Papers.arxiv_2609_13767.isDedekindPoisson_of_isCanonicalTypeI`,
  `Papers.arxiv_2609_13767.isDedekindPoisson_of_isCanonicalTypeII`,
  `Papers.arxiv_2609_13767.isCanonicalTypeI_or_isCanonicalTypeII_of_isDedekind`,
  `Papers.arxiv_2609_13767.thm_main`, `Papers.arxiv_2609_13767.thm_main_converse`.
- Remark (type disjointness): `Papers.arxiv_2609_13767.not_nonUnitalAlgEquiv_of_typeI_typeII`.
- Corollary `\label{cor:derived-small}`: `Papers.arxiv_2609_13767.cor_derived_small`.
- Corollary `\label{cor:unital}`: `Papers.arxiv_2609_13767.cor_unital`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2609_13767

section AbstractMainTheorem

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]

/-- Every algebra satisfying `IsCanonicalTypeI F P B` is a non-unital Dedekind Poisson algebra
(with zero bracket). -/
theorem isDedekindPoisson_of_isCanonicalTypeI [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hI : IsCanonicalTypeI F P B) :
    B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson := by
  rcases hI with ⟨E, Z, hcomp, hE, hZmul, hB0⟩
  have hB : B.IsNonUnitalPoissonBracket :=
    ⟨fun x ↦ hB0 x x, fun x y z ↦ by simp [hB0], fun x y z ↦ by simp [hB0]⟩
  refine ⟨hB, (lemma_cyclic_criterion B).mpr fun x ↦ ?_⟩
  have hsup := hcomp.codisjoint.eq_top
  have hx' : x ∈ E ⊔ Z := hsup ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hx' with ⟨ePart, hePart, z, hz, rfl⟩
  have hid_zero : ∀ u : P, (∀ p : P, p * u = 0) →
      B.IsNonUnitalPoissonIdeal (B.poissonAdjoin {u}) := by
    intro u hu
    have hle : B.poissonAdjoin {u} ≤ Submodule.span F ({u} : Set P) := by
      refine LinearMap.poissonAdjoin_le (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (Set.mem_singleton u))) ?_
      refine ⟨fun a ha b _ ↦ ?_, fun a _ b _ ↦ ?_⟩
      · rcases Submodule.mem_span_singleton.mp ha with ⟨α, rfl⟩
        rw [smul_mul_assoc, mul_comm u b, hu b, smul_zero]
        exact zero_mem _
      · rw [hB0]; exact zero_mem _
    have heq : B.poissonAdjoin {u} = Submodule.span F ({u} : Set P) :=
      le_antisymm hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (LinearMap.mem_poissonAdjoin_singleton_self B u)))
    rw [heq]
    refine ⟨fun p y hy ↦ ?_, fun p y _ ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hy with ⟨α, rfl⟩
      rw [mul_smul_comm, hu p, smul_zero]; exact zero_mem _
    · rw [hB0]; exact zero_mem _
  have hp_decomp : ∀ p : P, ∃ ep ∈ E, ∃ zp ∈ Z, p = ep + zp := fun p ↦ by
    have hp' : p ∈ E ⊔ Z := hsup ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hp' with ⟨ep, hep, zp, hzp, hpeq⟩
    exact ⟨ep, hep, zp, hzp, hpeq.symm⟩
  rcases hE with rfl | ⟨e, he0, hee, rfl, heZ⟩
  · rw [(Submodule.mem_bot F).mp hePart, zero_add]
    refine hid_zero z fun p ↦ ?_
    rcases hp_decomp p with ⟨ep, hep, zp, hzp, rfl⟩
    rw [(Submodule.mem_bot F).mp hep, zero_add, hZmul zp hzp z hz]
  · rcases Submodule.mem_span_singleton.mp hePart with ⟨α, rfl⟩
    by_cases hα : α = 0
    · rw [hα, zero_smul, zero_add]
      refine hid_zero z fun p ↦ ?_
      rcases hp_decomp p with ⟨ep, hep, zp, hzp, rfl⟩
      rcases Submodule.mem_span_singleton.mp hep with ⟨β, rfl⟩
      rw [add_mul, smul_mul_assoc, heZ z hz, smul_zero, zero_add, hZmul zp hzp z hz]
    · have hx2 : (α • e + z) * (α • e + z) = (α * α) • e := by
        calc
          (α • e + z) * (α • e + z) =
              (α • e) * (α • e) + (α • e) * z + (z * (α • e) + z * z) := by
                rw [add_mul, mul_add, mul_add, add_assoc]
          _ = (α * α) • e + 0 + (0 + 0) := by
              rw [smul_mul_assoc, mul_smul_comm, hee, smul_smul, smul_mul_assoc, heZ z hz,
                smul_zero, mul_smul_comm, mul_comm z e, heZ z hz, smul_zero, hZmul z hz z hz]
          _ = (α * α) • e := by simp only [add_zero]
      have he_mem : e ∈ B.poissonAdjoin {α • e + z} := by
        have h2 : (α • e + z) * (α • e + z) ∈ B.poissonAdjoin {α • e + z} :=
          (LinearMap.isNonUnitalPoissonSubalgebra_poissonAdjoin B _).1 _
            (LinearMap.mem_poissonAdjoin_singleton_self B _) _
            (LinearMap.mem_poissonAdjoin_singleton_self B _)
        rw [hx2] at h2
        have h := (B.poissonAdjoin {α • e + z}).smul_mem (α * α)⁻¹ h2
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hα hα), one_smul] at h
      refine ⟨fun p y hy ↦ ?_, fun p y _ ↦ ?_⟩
      · have hle : B.poissonAdjoin {α • e + z} ≤ Submodule.span F ({e, z} : Set P) := by
          refine LinearMap.poissonAdjoin_le (Set.singleton_subset_iff.mpr ?_) ?_
          · exact Submodule.add_mem _ (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
              (Submodule.subset_span (by simp))
          · refine ⟨fun u hu v hv ↦ ?_, fun _ _ _ _ ↦ ?_⟩
            · rw [Submodule.mem_span_pair] at hu hv
              rcases hu with ⟨a₁, b₁, rfl⟩
              rcases hv with ⟨a₂, b₂, rfl⟩
              have huv : (a₁ • e + b₁ • z) * (a₂ • e + b₂ • z) = (a₁ * a₂) • e := by
                calc
                  (a₁ • e + b₁ • z) * (a₂ • e + b₂ • z) =
                      (a₁ • e) * (a₂ • e) + (a₁ • e) * (b₂ • z) +
                        ((b₁ • z) * (a₂ • e) + (b₁ • z) * (b₂ • z)) := by
                        rw [add_mul, mul_add, mul_add, add_assoc]
                  _ = (a₁ * a₂) • e + 0 + (0 + 0) := by
                      rw [smul_mul_assoc, mul_smul_comm, hee, smul_smul,
                        smul_mul_assoc, mul_smul_comm, heZ z hz, smul_zero, smul_zero,
                        smul_mul_assoc, mul_smul_comm, mul_comm z e, heZ z hz, smul_zero, smul_zero,
                        smul_mul_assoc, mul_smul_comm, hZmul z hz z hz, smul_zero, smul_zero]
                  _ = (a₁ * a₂) • e := by simp only [add_zero]
              rw [huv]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
            · rw [hB0]; exact zero_mem _
        have hy' := hle hy
        rw [Submodule.mem_span_pair] at hy'
        rcases hy' with ⟨a, b, rfl⟩
        rcases hp_decomp p with ⟨ep, hep, zp, hzp, rfl⟩
        rcases Submodule.mem_span_singleton.mp hep with ⟨β, rfl⟩
        have hpe : (β • e + zp) * e = β • e := by
          rw [add_mul, smul_mul_assoc, hee, mul_comm zp e, heZ zp hzp, add_zero]
        have hpz : (β • e + zp) * z = 0 := by
          rw [add_mul, smul_mul_assoc, heZ z hz, smul_zero, hZmul zp hzp z hz, zero_add]
        rw [mul_add, mul_smul_comm, mul_smul_comm, hpe, hpz, smul_zero, add_zero, smul_smul]
        exact (B.poissonAdjoin _).smul_mem _ he_mem
      · rw [hB0]; exact zero_mem _

end AbstractMainTheorem

section TypeIIHelpers

private lemma typeII_E_orth {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P]
    {B : P →ₗ[F] P →ₗ[F] P} {E N₀ : Submodule F P}
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ N₀, e * x = 0) ∧ (∀ p : P, B e p = 0 ∧ B p e = 0))
    {ep : P} (hep : ep ∈ E) {np : P} (hnp : np ∈ N₀) :
    ep * np = 0 ∧ B ep np = 0 ∧ B np ep = 0 := by
  rcases hE with rfl | ⟨e, _, _, rfl, heN, heB⟩
  · simp [(Submodule.mem_bot F).mp hep]
  · rcases Submodule.mem_span_singleton.mp hep with ⟨α, rfl⟩
    refine ⟨by rw [smul_mul_assoc, heN np hnp, smul_zero],
      by rw [map_smul, LinearMap.smul_apply, (heB np).1, smul_zero],
      by rw [map_smul, (heB np).2, smul_zero]⟩

private lemma typeII_E_br {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    {B : P →ₗ[F] P →ₗ[F] P} {E N₀ : Submodule F P}
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ N₀, e * x = 0) ∧ (∀ p : P, B e p = 0 ∧ B p e = 0))
    {ep₁ : P} (hep₁ : ep₁ ∈ E) (ep₂ : P) : B ep₁ ep₂ = 0 := by
  rcases hE with rfl | ⟨e, _, _, rfl, _, heB⟩
  · simp [(Submodule.mem_bot F).mp hep₁]
  · rcases Submodule.mem_span_singleton.mp hep₁ with ⟨α, rfl⟩
    rw [map_smul, LinearMap.smul_apply, (heB ep₂).1, smul_zero]

private lemma typeII_E_mul_mem {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} {E N₀ : Submodule F P}
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ N₀, e * x = 0) ∧ (∀ p : P, B e p = 0 ∧ B p e = 0))
    {ep₁ ep₂ : P} (hep₁ : ep₁ ∈ E) (hep₂ : ep₂ ∈ E) : ep₁ * ep₂ ∈ E := by
  rcases hE with rfl | ⟨e, _, hee, rfl, _, _⟩
  · rw [(Submodule.mem_bot F).mp hep₁, zero_mul]
    exact zero_mem _
  · rcases Submodule.mem_span_singleton.mp hep₁ with ⟨α, rfl⟩
    rcases Submodule.mem_span_singleton.mp hep₂ with ⟨γ, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, hee, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))

private lemma typeII_N_ops {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} {Z V : Submodule F P} {c : P} {β ω : LinearMap.BilinForm F V}
    (hVops : ∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c)
    (hZops : ∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0)
    (hcops : ∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0)
    (v₁ v₂ : V) (z₁ z₂ : P) (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (γ₁ γ₂ : F) :
    ((v₁ : P) + z₁ + γ₁ • c) * ((v₂ : P) + z₂ + γ₂ • c) = β v₁ v₂ • c ∧
      B ((v₁ : P) + z₁ + γ₁ • c) ((v₂ : P) + z₂ + γ₂ • c) = ω v₁ v₂ • c := by
  have hZ_r : ∀ (p : P) (z : P), z ∈ Z → p * z = 0 := fun p z hz ↦
    mul_comm z p ▸ (hZops z hz p).1
  have hc_r : ∀ p : P, p * c = 0 := fun p ↦ mul_comm c p ▸ (hcops p).1
  refine ⟨?_, ?_⟩
  · simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, (hZops z₁ hz₁ _).1,
      (hcops _).1, hZ_r _ z₂ hz₂, hc_r, smul_zero, add_zero]
    exact (hVops v₁ v₂).1
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      (hZops z₁ hz₁ _).2.1, (hZops z₂ hz₂ _).2.2, (hcops _).2.1, (hcops _).2.2,
      smul_zero, add_zero]
    exact (hVops v₁ v₂).2

private lemma typeII_decomp {F P : Type*} [Field F] [AddCommGroup P] [Module F P]
    {E Z V : Submodule F P} {c : P} (hcomp : IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})))
    (p : P) :
    ∃ ep ∈ E, ∃ v : V, ∃ z ∈ Z, ∃ γ : F, p = ep + ((v : P) + z + γ • c) := by
  have hp : p ∈ E ⊔ (V ⊔ (Z ⊔ Submodule.span F {c})) := hcomp.codisjoint.eq_top ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hp with ⟨ep, hep, np, hnp, rfl⟩
  rcases Submodule.mem_sup.mp hnp with ⟨vp, hvp, ap, hap, rfl⟩
  rcases Submodule.mem_sup.mp hap with ⟨zp, hzp, cp, hcp, rfl⟩
  rcases Submodule.mem_span_singleton.mp hcp with ⟨γ, rfl⟩
  exact ⟨ep, hep, ⟨vp, hvp⟩, zp, hzp, γ, by simp only [add_assoc]⟩

end TypeIIHelpers

section AbstractMainTheorem

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]

private lemma typeII_isNonUnitalPoissonBracket [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} {E Z V : Submodule F P} {c : P} {β ω : LinearMap.BilinForm F V}
    (hcomp : IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})))
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧
      (∀ p : P, B e p = 0 ∧ B p e = 0))
    (hω_alt : ω.IsAlt)
    (hVops : ∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c)
    (hZops : ∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0)
    (hcops : ∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0) :
    B.IsNonUnitalPoissonBracket := by
  let N₀ : Submodule F P := V ⊔ (Z ⊔ Submodule.span F {c})
  have hmemN₀ : ∀ (v : V) (z : P), z ∈ Z → ∀ γ : F, (v : P) + z + γ • c ∈ N₀ :=
    fun v z hz γ ↦ Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left v.2)
      (Submodule.mem_sup_right (Submodule.mem_sup_left hz)))
      (Submodule.mem_sup_right (Submodule.mem_sup_right
        (Submodule.smul_mem _ γ (Submodule.subset_span (Set.mem_singleton c)))))
  have hB_xy : ∀ (ep₁ : P), ep₁ ∈ E → ∀ (v₁ : V) (z₁ : P), z₁ ∈ Z → ∀ (γ₁ : F)
      (ep₂ : P), ep₂ ∈ E → ∀ (v₂ : V) (z₂ : P), z₂ ∈ Z → ∀ (γ₂ : F),
      B (ep₁ + ((v₁ : P) + z₁ + γ₁ • c)) (ep₂ + ((v₂ : P) + z₂ + γ₂ • c)) = ω v₁ v₂ • c := by
    intro ep₁ hep₁ v₁ z₁ hz₁ γ₁ ep₂ hep₂ v₂ z₂ hz₂ γ₂
    let np₁ := (v₁ : P) + z₁ + γ₁ • c
    let np₂ := (v₂ : P) + z₂ + γ₂ • c
    rw [map_add B ep₁ np₁, LinearMap.add_apply, map_add (B ep₁) ep₂ np₂,
      map_add (B np₁) ep₂ np₂, typeII_E_br hE hep₁ ep₂,
      (typeII_E_orth hE hep₁ (hmemN₀ v₂ z₂ hz₂ γ₂)).2.1,
      (typeII_E_orth hE hep₂ (hmemN₀ v₁ z₁ hz₁ γ₁)).2.2, zero_add, zero_add, zero_add]
    exact (typeII_N_ops hVops hZops hcops v₁ v₂ z₁ z₂ hz₁ hz₂ γ₁ γ₂).2
  have hB_range : ∀ x y : P, ∃ δ : F, B x y = δ • c := fun x y ↦ by
    rcases typeII_decomp hcomp x with ⟨ep₁, hep₁, v₁, z₁, hz₁, γ₁, rfl⟩
    rcases typeII_decomp hcomp y with ⟨ep₂, hep₂, v₂, z₂, hz₂, γ₂, rfl⟩
    exact ⟨ω v₁ v₂, hB_xy ep₁ hep₁ v₁ z₁ hz₁ γ₁ ep₂ hep₂ v₂ z₂ hz₂ γ₂⟩
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rcases typeII_decomp hcomp x with ⟨ep, hep, v, z, hz, γ, rfl⟩
    rw [hB_xy ep hep v z hz γ ep hep v z hz γ, hω_alt.self_eq_zero, zero_smul]
  · have htriple : ∀ p q r : P, B p (B q r) = 0 := fun p q r ↦ by
      rcases hB_range q r with ⟨δ, hδ⟩
      rw [hδ, map_smul, (hcops p).2.2, smul_zero]
    rw [htriple x y z, htriple y z x, htriple z x y, add_zero, add_zero]
  · rcases typeII_decomp hcomp y with ⟨ep₂, hep₂, v₂, z₂, hz₂, γ₂, rfl⟩
    rcases typeII_decomp hcomp z with ⟨ep₃, hep₃, v₃, z₃, hz₃, γ₃, rfl⟩
    let np₂ := (v₂ : P) + z₂ + γ₂ • c
    let np₃ := (v₃ : P) + z₃ + γ₃ • c
    have hmul : (ep₂ + np₂) * (ep₃ + np₃) = ep₂ * ep₃ + β v₂ v₃ • c := by
      calc
        (ep₂ + np₂) * (ep₃ + np₃) =
            ep₂ * ep₃ + ep₂ * np₃ + (np₂ * ep₃ + np₂ * np₃) := by
              rw [add_mul ep₂ np₂ (ep₃ + np₃), mul_add ep₂ ep₃ np₃, mul_add np₂ ep₃ np₃, add_assoc]
        _ = ep₂ * ep₃ + 0 + (0 + β v₂ v₃ • c) := by
            rw [(typeII_E_orth hE hep₂ (hmemN₀ v₃ z₃ hz₃ γ₃)).1, mul_comm np₂ ep₃,
              (typeII_E_orth hE hep₃ (hmemN₀ v₂ z₂ hz₂ γ₂)).1,
              (typeII_N_ops hVops hZops hcops v₂ v₃ z₂ z₃ hz₂ hz₃ γ₂ γ₃).1]
        _ = ep₂ * ep₃ + β v₂ v₃ • c := by simp only [add_zero, zero_add]
    have hBep : B x (ep₂ * ep₃) = 0 := by
      rcases typeII_decomp hcomp x with ⟨ep₁, hep₁, v₁, z₁, hz₁, γ₁, rfl⟩
      rw [map_add B ep₁ _, LinearMap.add_apply,
        typeII_E_br hE hep₁ (ep₂ * ep₃),
        (typeII_E_orth hE (typeII_E_mul_mem hE hep₂ hep₃) (hmemN₀ v₁ z₁ hz₁ γ₁)).2.2, add_zero]
    have hlhs : B x ((ep₂ + np₂) * (ep₃ + np₃)) = 0 := by
      rw [hmul, map_add, hBep, map_smul, (hcops x).2.2, smul_zero, add_zero]
    rcases hB_range x (ep₂ + np₂) with ⟨δ₁, hδ₁⟩
    rcases hB_range x (ep₃ + np₃) with ⟨δ₂, hδ₂⟩
    rw [hlhs, hδ₁, hδ₂, smul_mul_assoc, (hcops _).1, smul_zero, mul_smul_comm,
      mul_comm _ c, (hcops _).1, smul_zero, add_zero]

private lemma typeII_poissonIdeal_of_ep_zero [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} {E Z V : Submodule F P} {c : P} {β ω : LinearMap.BilinForm F V}
    (hcomp : IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})))
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧
      (∀ p : P, B e p = 0 ∧ B p e = 0))
    (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0)
    (hVops : ∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c)
    (hZops : ∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0)
    (hcops : ∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0)
    (v : V) {z : P} (hz : z ∈ Z) (γ : F) :
    B.IsNonUnitalPoissonIdeal (B.poissonAdjoin {(v : P) + z + γ • c}) := by
  let N₀ : Submodule F P := V ⊔ (Z ⊔ Submodule.span F {c})
  let n : P := (v : P) + z + γ • c
  have hn_mem : n ∈ N₀ := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left v.2)
    (Submodule.mem_sup_right (Submodule.mem_sup_left hz)))
    (Submodule.mem_sup_right (Submodule.mem_sup_right
      (Submodule.smul_mem _ γ (Submodule.subset_span (Set.mem_singleton c)))))
  have hn_mul : ∀ p : P, p * n ∈ Submodule.span F ({c} : Set P) := fun p ↦ by
    rcases typeII_decomp hcomp p with ⟨ep', hep', v', z', hz', γ', rfl⟩
    rw [add_mul, (typeII_E_orth hE hep' hn_mem).1, zero_add,
      (typeII_N_ops hVops hZops hcops v' v z' z hz' hz γ' γ).1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c))
  have hn_br : ∀ p : P, B p n ∈ Submodule.span F ({c} : Set P) := fun p ↦ by
    rcases typeII_decomp hcomp p with ⟨ep', hep', v', z', hz', γ', rfl⟩
    rw [map_add B ep' _, LinearMap.add_apply, (typeII_E_orth hE hep' hn_mem).2.1, zero_add,
      (typeII_N_ops hVops hZops hcops v' v z' z hz' hz γ' γ).2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c))
  by_cases hv0 : v = 0
  · have hx_ann : ∀ p : P, p * n = 0 ∧ B p n = 0 := fun p ↦ by
      rcases typeII_decomp hcomp p with ⟨ep', hep', v', z', hz', γ', rfl⟩
      let np' := (v' : P) + z' + γ' • c
      refine ⟨?_, ?_⟩
      · change (ep' + np') * n = 0
        rw [add_mul, (typeII_E_orth hE hep' hn_mem).1, zero_add,
          (typeII_N_ops hVops hZops hcops v' v z' z hz' hz γ' γ).1, hv0, map_zero, zero_smul]
      · change B (ep' + np') n = 0
        rw [map_add B ep' np', LinearMap.add_apply, (typeII_E_orth hE hep' hn_mem).2.1, zero_add,
          (typeII_N_ops hVops hZops hcops v' v z' z hz' hz γ' γ).2, hv0, map_zero, zero_smul]
    have hle : B.poissonAdjoin {n} ≤ Submodule.span F ({n} : Set P) := by
      refine LinearMap.poissonAdjoin_le (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (Set.mem_singleton n))) ⟨fun a ha b _ ↦ ?_, fun a _ b hb ↦ ?_⟩
      · rcases Submodule.mem_span_singleton.mp ha with ⟨α, rfl⟩
        have hnb := (hx_ann b).1
        rw [mul_comm] at hnb
        rw [smul_mul_assoc, hnb, smul_zero]; exact zero_mem _
      · rcases Submodule.mem_span_singleton.mp hb with ⟨δ, rfl⟩
        rw [map_smul, (hx_ann a).2, smul_zero]; exact zero_mem _
    have heq : B.poissonAdjoin {n} = Submodule.span F ({n} : Set P) :=
      le_antisymm hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (LinearMap.mem_poissonAdjoin_singleton_self B n)))
    rw [heq]
    refine ⟨fun p y hy ↦ ?_, fun p y hy ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hy with ⟨α, rfl⟩
      rw [mul_smul_comm, (hx_ann p).1, smul_zero]; exact zero_mem _
    · rcases Submodule.mem_span_singleton.mp hy with ⟨α, rfl⟩
      rw [map_smul, (hx_ann p).2, smul_zero]; exact zero_mem _
  · have hnn : n * n = β v v • c := (typeII_N_ops hVops hZops hcops v v z z hz hz γ γ).1
    have hβvv : β v v ≠ 0 := hβ_aniso v hv0
    have hc_mem : c ∈ B.poissonAdjoin {n} := by
      have h2 : n * n ∈ B.poissonAdjoin {n} :=
        (LinearMap.isNonUnitalPoissonSubalgebra_poissonAdjoin B _).1 n
          (LinearMap.mem_poissonAdjoin_singleton_self B n) n
          (LinearMap.mem_poissonAdjoin_singleton_self B n)
      rw [hnn] at h2
      have h := (B.poissonAdjoin {n}).smul_mem (β v v)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ hβvv, one_smul] at h
    have hspan_c_le : Submodule.span F ({c} : Set P) ≤ B.poissonAdjoin {n} := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hc_mem
    have hle : B.poissonAdjoin {n} ≤ Submodule.span F {n} ⊔ Submodule.span F {c} := by
      refine LinearMap.poissonAdjoin_le (Set.singleton_subset_iff.mpr
        (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton n)))) ?_
      refine ⟨fun a ha b _ ↦ ?_, fun a _ b hb ↦ ?_⟩
      · rcases Submodule.mem_sup.mp ha with ⟨an, han, ac, hac, rfl⟩
        rcases Submodule.mem_span_singleton.mp han with ⟨α, rfl⟩
        rcases Submodule.mem_span_singleton.mp hac with ⟨δ, rfl⟩
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, (hcops b).1, smul_zero, add_zero, mul_comm n b]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ α (hn_mul b))
      · rcases Submodule.mem_sup.mp hb with ⟨bn, hbn, bc, hbc, rfl⟩
        rcases Submodule.mem_span_singleton.mp hbn with ⟨α, rfl⟩
        rcases Submodule.mem_span_singleton.mp hbc with ⟨δ, rfl⟩
        rw [map_add, map_smul, map_smul, (hcops a).2.2, smul_zero, add_zero]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ α (hn_br a))
    refine ⟨fun p y hy ↦ ?_, fun p y hy ↦ ?_⟩
    · rcases Submodule.mem_sup.mp (hle hy) with ⟨yn, hyn, yc, hyc, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyn with ⟨α, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyc with ⟨δ, rfl⟩
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_comm p c, (hcops p).1, smul_zero, add_zero]
      exact hspan_c_le (Submodule.smul_mem _ α (hn_mul p))
    · rcases Submodule.mem_sup.mp (hle hy) with ⟨yn, hyn, yc, hyc, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyn with ⟨α, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyc with ⟨δ, rfl⟩
      rw [map_add, map_smul, map_smul, (hcops p).2.2, smul_zero, add_zero]
      exact hspan_c_le (Submodule.smul_mem _ α (hn_br p))

private lemma typeII_poissonIdeal_of_ep_ne_zero [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} {E Z V : Submodule F P} {c : P} {β ω : LinearMap.BilinForm F V}
    (hcomp : IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})))
    (hE : E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
      (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧
      (∀ p : P, B e p = 0 ∧ B p e = 0))
    (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0)
    (hVops : ∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c)
    (hZops : ∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0)
    (hcops : ∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0)
    (hB : B.IsNonUnitalPoissonBracket)
    {e : P} (hee : e * e = e) (heN : ∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0)
    (heB : ∀ p : P, B e p = 0 ∧ B p e = 0) (hEeq : E = Submodule.span F {e})
    {α : F} (hα : α ≠ 0) (v : V) {z : P} (hz : z ∈ Z) (γ : F) :
    B.IsNonUnitalPoissonIdeal (B.poissonAdjoin {α • e + ((v : P) + z + γ • c)}) := by
  let N₀ : Submodule F P := V ⊔ (Z ⊔ Submodule.span F {c})
  let n : P := (v : P) + z + γ • c
  have hn_mem : n ∈ N₀ := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left v.2)
    (Submodule.mem_sup_right (Submodule.mem_sup_left hz)))
    (Submodule.mem_sup_right (Submodule.mem_sup_right
      (Submodule.smul_mem _ γ (Submodule.subset_span (Set.mem_singleton c)))))
  have hen : e * n = 0 := heN n hn_mem
  have hne : n * e = 0 := mul_comm n e ▸ hen
  have hnn : n * n = β v v • c := (typeII_N_ops hVops hZops hcops v v z z hz hz γ γ).1
  have hE' : E = ⊥ ∨ ∃ e' : P, e' ≠ 0 ∧ e' * e' = e' ∧ E = Submodule.span F {e'} ∧
      (∀ x ∈ N₀, e' * x = 0) ∧ (∀ p : P, B e' p = 0 ∧ B p e' = 0) :=
    hEeq ▸ hE
  have hn_mul : ∀ p : P, p * n ∈ Submodule.span F ({c} : Set P) := fun p ↦ by
    rcases typeII_decomp hcomp p with ⟨ep', hep', v', z', hz', γ', rfl⟩
    rw [add_mul, (typeII_E_orth hE hep' hn_mem).1, zero_add,
      (typeII_N_ops hVops hZops hcops v' v z' z hz' hz γ' γ).1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c))
  have hn_br : ∀ p : P, B p n ∈ Submodule.span F ({c} : Set P) := fun p ↦ by
    rcases typeII_decomp hcomp p with ⟨ep', hep', v', z', hz', γ', rfl⟩
    rw [map_add B ep' _, LinearMap.add_apply, (typeII_E_orth hE hep' hn_mem).2.1, zero_add,
      (typeII_N_ops hVops hZops hcops v' v z' z hz' hz γ' γ).2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c))
  have hx2 : (α • e + n) * (α • e + n) = (α * α) • e + β v v • c := by
    calc
      (α • e + n) * (α • e + n) =
          (α • e) * (α • e) + (α • e) * n + (n * (α • e) + n * n) := by
            rw [add_mul (α • e) n (α • e + n), mul_add (α • e) (α • e) n,
              mul_add n (α • e) n, add_assoc]
      _ = (α * α) • e + 0 + (0 + β v v • c) := by
          rw [smul_mul_assoc, mul_smul_comm, hee, smul_smul, smul_mul_assoc, hen, smul_zero,
            mul_smul_comm, hne, smul_zero, hnn]
      _ = (α * α) • e + β v v • c := by simp only [add_zero, zero_add]
  have hx3 : NonAssocAlgebra.principalPow (α • e + n) 3 = (α * α * α) • e := by
    change ((α • e + n) * (α • e + n)) * (α • e + n) = (α * α * α) • e
    rw [hx2, add_mul, mul_add, add_assoc, smul_mul_assoc, mul_smul_comm, hee, smul_smul,
      smul_mul_assoc, hen, smul_zero, smul_mul_assoc, (hcops _).1, smul_zero, add_zero, add_zero]
  have he_mem : e ∈ B.poissonAdjoin {α • e + n} := by
    have h3 : NonAssocAlgebra.principalPow (α • e + n) 3 ∈ B.poissonAdjoin {α • e + n} := by
      rw [hB.poissonAdjoin_singleton_eq_span_principalPow]
      exact Submodule.subset_span ⟨3, by omega, rfl⟩
    rw [hx3] at h3
    have h := (B.poissonAdjoin {α • e + n}).smul_mem (α * α * α)⁻¹ h3
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hα hα) hα), one_smul] at h
  have hn_adj : n ∈ B.poissonAdjoin {α • e + n} := by
    have hmem : (α • e + n) - α • e ∈ B.poissonAdjoin {α • e + n} :=
      (B.poissonAdjoin _).sub_mem (LinearMap.mem_poissonAdjoin_singleton_self B _)
        ((B.poissonAdjoin _).smul_mem α he_mem)
    rwa [add_sub_cancel_left] at hmem
  have hspan_e_le : Submodule.span F ({e} : Set P) ≤ B.poissonAdjoin {α • e + n} := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact he_mem
  have hpe_mem : ∀ p : P, p * e ∈ Submodule.span F ({e} : Set P) := fun p ↦ by
    rcases typeII_decomp hcomp p with ⟨ep', hep', v', z', hz', γ', rfl⟩
    rw [hEeq] at hep'
    rcases Submodule.mem_span_singleton.mp hep' with ⟨β', rfl⟩
    have hmem' : (v' : P) + z' + γ' • c ∈ N₀ :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left v'.2)
        (Submodule.mem_sup_right (Submodule.mem_sup_left hz')))
        (Submodule.mem_sup_right (Submodule.mem_sup_right
          (Submodule.smul_mem _ γ' (Submodule.subset_span (Set.mem_singleton c)))))
    rw [add_mul, smul_mul_assoc, hee, mul_comm _ e, heN _ hmem', add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))
  by_cases hv0 : v = 0
  · have hn_ann : ∀ p : P, p * n = 0 ∧ B p n = 0 := fun p ↦ by
      rcases typeII_decomp hcomp p with ⟨ep', hep', v', z', hz', γ', rfl⟩
      refine ⟨?_, ?_⟩
      · rw [add_mul, (typeII_E_orth hE' hep' hn_mem).1, zero_add,
          (typeII_N_ops hVops hZops hcops v' v z' z hz' hz γ' γ).1, hv0, map_zero, zero_smul]
      · rw [map_add B ep' _, LinearMap.add_apply, (typeII_E_orth hE' hep' hn_mem).2.1,
          zero_add, (typeII_N_ops hVops hZops hcops v' v z' z hz' hz γ' γ).2, hv0, map_zero,
          zero_smul]
    have hnn0 : n * n = 0 := by rw [hnn, hv0, map_zero, zero_smul]
    have hle : B.poissonAdjoin {α • e + n} ≤ Submodule.span F {e} ⊔ Submodule.span F {n} := by
      refine LinearMap.poissonAdjoin_le (Set.singleton_subset_iff.mpr ?_) ?_
      · exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ α (Submodule.subset_span (by simp))))
          (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
      · refine ⟨fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
        · rcases Submodule.mem_sup.mp ha with ⟨ae, hae, an, han, rfl⟩
          rcases Submodule.mem_sup.mp hb with ⟨be, hbe, bn, hbn, rfl⟩
          rcases Submodule.mem_span_singleton.mp hae with ⟨a₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbe with ⟨a₂, rfl⟩
          rcases Submodule.mem_span_singleton.mp han with ⟨b₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbn with ⟨b₂, rfl⟩
          have hprod : (a₁ • e + b₁ • n) * (a₂ • e + b₂ • n) = (a₁ * a₂) • e := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hee, hen, hne, hnn0,
              smul_zero, smul_smul, add_zero, mul_comm a₂ a₁]
          rw [hprod]
          exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · rcases Submodule.mem_sup.mp ha with ⟨ae, hae, an, han, rfl⟩
          rcases Submodule.mem_sup.mp hb with ⟨be, hbe, bn, hbn, rfl⟩
          rcases Submodule.mem_span_singleton.mp hae with ⟨a₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbe with ⟨a₂, rfl⟩
          rcases Submodule.mem_span_singleton.mp han with ⟨b₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbn with ⟨b₂, rfl⟩
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            (heB _).1, (heB _).2, (hn_ann _).2, smul_zero, add_zero]
          exact zero_mem _
    refine ⟨fun p y hy ↦ ?_, fun p y hy ↦ ?_⟩
    · rcases Submodule.mem_sup.mp (hle hy) with ⟨ye, hye, yn, hyn, rfl⟩
      rcases Submodule.mem_span_singleton.mp hye with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyn with ⟨b, rfl⟩
      rw [mul_add, mul_smul_comm, mul_smul_comm, (hn_ann p).1, smul_zero, add_zero]
      exact hspan_e_le (Submodule.smul_mem _ a (hpe_mem p))
    · rcases Submodule.mem_sup.mp (hle hy) with ⟨ye, hye, yn, hyn, rfl⟩
      rcases Submodule.mem_span_singleton.mp hye with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyn with ⟨b, rfl⟩
      simp only [map_add, map_smul, (heB p).2, (hn_ann p).2, smul_zero, add_zero]
      exact zero_mem _
  · have hβvv : β v v ≠ 0 := hβ_aniso v hv0
    have hc_adj : c ∈ B.poissonAdjoin {α • e + n} := by
      have h2 : n * n ∈ B.poissonAdjoin {α • e + n} :=
        (LinearMap.isNonUnitalPoissonSubalgebra_poissonAdjoin B _).1 n hn_adj n hn_adj
      rw [hnn] at h2
      have h := (B.poissonAdjoin {α • e + n}).smul_mem (β v v)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ hβvv, one_smul] at h
    have hspan_c_le : Submodule.span F ({c} : Set P) ≤ B.poissonAdjoin {α • e + n} := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hc_adj
    have hle : B.poissonAdjoin {α • e + n} ≤
        Submodule.span F {e} ⊔ (Submodule.span F {n} ⊔ Submodule.span F {c}) := by
      refine LinearMap.poissonAdjoin_le (Set.singleton_subset_iff.mpr ?_) ?_
      · exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ α (Submodule.subset_span (by simp))))
          (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span (by simp))))
      · refine ⟨fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
        · rcases Submodule.mem_sup.mp ha with ⟨ae, hae, an_c, han_c, rfl⟩
          rcases Submodule.mem_sup.mp hb with ⟨be, hbe, bn_c, hbn_c, rfl⟩
          rcases Submodule.mem_sup.mp han_c with ⟨an, han, ac, hac, rfl⟩
          rcases Submodule.mem_sup.mp hbn_c with ⟨bn, hbn, bc, hbc, rfl⟩
          rcases Submodule.mem_span_singleton.mp hae with ⟨a₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbe with ⟨a₂, rfl⟩
          rcases Submodule.mem_span_singleton.mp han with ⟨b₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbn with ⟨b₂, rfl⟩
          rcases Submodule.mem_span_singleton.mp hac with ⟨d₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbc with ⟨d₂, rfl⟩
          have hprod : (a₁ • e + (b₁ • n + d₁ • c)) * (a₂ • e + (b₂ • n + d₂ • c)) =
              (a₁ * a₂) • e + (b₁ * b₂ * β v v) • c := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hee, hen, hne, hnn,
              (hcops _).1, mul_comm _ c, smul_zero, add_zero, zero_add, smul_smul]
            congr 2
            · exact mul_comm a₂ a₁
            · ring
          rw [hprod]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
            (Submodule.mem_sup_right (Submodule.mem_sup_right
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
        · rcases Submodule.mem_sup.mp ha with ⟨ae, hae, an_c, han_c, rfl⟩
          rcases Submodule.mem_sup.mp hb with ⟨be, hbe, bn_c, hbn_c, rfl⟩
          rcases Submodule.mem_sup.mp han_c with ⟨an, han, ac, hac, rfl⟩
          rcases Submodule.mem_sup.mp hbn_c with ⟨bn, hbn, bc, hbc, rfl⟩
          rcases Submodule.mem_span_singleton.mp hae with ⟨a₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbe with ⟨a₂, rfl⟩
          rcases Submodule.mem_span_singleton.mp han with ⟨b₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbn with ⟨b₂, rfl⟩
          rcases Submodule.mem_span_singleton.mp hac with ⟨d₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hbc with ⟨d₂, rfl⟩
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            (heB _).1, (heB _).2, (hcops _).2.1, (hcops _).2.2, hB.apply_self,
            smul_zero, add_zero]
          exact zero_mem _
    refine ⟨fun p y hy ↦ ?_, fun p y hy ↦ ?_⟩
    · rcases Submodule.mem_sup.mp (hle hy) with ⟨ye, hye, yn_c, hyn_c, rfl⟩
      rcases Submodule.mem_sup.mp hyn_c with ⟨yn, hyn, yc, hyc, rfl⟩
      rcases Submodule.mem_span_singleton.mp hye with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyn with ⟨b, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyc with ⟨d, rfl⟩
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        mul_comm p c, (hcops p).1, smul_zero, add_zero]
      exact (B.poissonAdjoin _).add_mem (hspan_e_le (Submodule.smul_mem _ a (hpe_mem p)))
        (hspan_c_le (Submodule.smul_mem _ b (hn_mul p)))
    · rcases Submodule.mem_sup.mp (hle hy) with ⟨ye, hye, yn_c, hyn_c, rfl⟩
      rcases Submodule.mem_sup.mp hyn_c with ⟨yn, hyn, yc, hyc, rfl⟩
      rcases Submodule.mem_span_singleton.mp hye with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyn with ⟨b, rfl⟩
      rcases Submodule.mem_span_singleton.mp hyc with ⟨d, rfl⟩
      simp only [map_add, map_smul, (heB p).2, (hcops p).2.2, smul_zero, zero_add, add_zero]
      exact hspan_c_le (Submodule.smul_mem _ b (hn_br p))

/-- Every algebra satisfying `IsCanonicalTypeII F P B` is a non-unital Dedekind Poisson algebra
(converse classification direction for Type (II)). -/
theorem isDedekindPoisson_of_isCanonicalTypeII [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hII : IsCanonicalTypeII F P B) :
    B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson := by
  rcases hII with ⟨E, Z, V, c, β, ω, _, _, _, hcomp, _, hE, _, hβ_aniso, hω_alt,
    hVops, hZops, hcops⟩
  have hB : B.IsNonUnitalPoissonBracket :=
    typeII_isNonUnitalPoissonBracket hcomp hE hω_alt hVops hZops hcops
  refine ⟨hB, (lemma_cyclic_criterion B).mpr fun x ↦ ?_⟩
  rcases typeII_decomp hcomp x with ⟨ep, hep, v, z, hz, γ, rfl⟩
  by_cases hep0 : ep = 0
  · rw [hep0, zero_add]
    exact typeII_poissonIdeal_of_ep_zero hcomp hE hβ_aniso hVops hZops hcops v hz γ
  · rcases hE with hEbot | ⟨e, he0, hee, hEeq, heN, heB⟩
    · exact absurd ((Submodule.mem_bot F).mp (hEbot ▸ hep)) hep0
    · have hE' : E = ⊥ ∨ ∃ e' : P, e' ≠ 0 ∧ e' * e' = e' ∧ E = Submodule.span F {e'} ∧
          (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e' * x = 0) ∧
          (∀ p : P, B e' p = 0 ∧ B p e' = 0) :=
        Or.inr ⟨e, he0, hee, hEeq, heN, heB⟩
      have hep' : ep ∈ Submodule.span F ({e} : Set P) := hEeq ▸ hep
      rcases Submodule.mem_span_singleton.mp hep' with ⟨α, rfl⟩
      have hα : α ≠ 0 := fun h ↦ hep0 (by rw [h, zero_smul])
      exact typeII_poissonIdeal_of_ep_ne_zero hcomp hE' hβ_aniso hVops hZops hcops hB
        hee heN heB hEeq hα v hz γ

/-- Any Dedekind Poisson algebra `(P, B)` over an arbitrary field `F` satisfies either
`IsCanonicalTypeI F P B` or `IsCanonicalTypeII F P B`. -/
theorem isCanonicalTypeI_or_isCanonicalTypeII_of_isDedekind
    [IsScalarTower F P P] [SMulCommClass F P P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    IsCanonicalTypeI F P B ∨ IsCanonicalTypeII F P B := by
  rcases (prop_N2 hB hD).1 with hN2_bot | ⟨hdim, _⟩
  · left
    rcases prop_idempotent_nil hB hD with ⟨E, hcomp, hE⟩
    have hB0 : ∀ x y : P, B x y = 0 := (cor_N2_zero_lie_zero hB hD hN2_bot).2
    have hZmul : ∀ z₁ ∈ nilIdealSubmodule F P, ∀ z₂ ∈ nilIdealSubmodule F P, z₁ * z₂ = 0 := by
      intro z₁ hz₁ z₂ hz₂
      have hsq := NonAssocAlgebra.mul_mem_squareSubmodule (R := F) (⟨z₁, hz₁⟩ : nilSubalgebra F P)
        ⟨z₂, hz₂⟩
      rw [hN2_bot, Submodule.mem_bot] at hsq
      exact congrArg Subtype.val hsq
    exact ⟨E, nilIdealSubmodule F P, hcomp, hE, hZmul, hB0⟩
  · right
    have hex : ∃ a : nilSubalgebra F P, a * a ≠ 0 := by
      by_contra hnot
      push Not at hnot
      have hbot : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = ⊥ := by
        rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
        intro x _ y _
        rw [Submodule.mem_bot]
        exact Subtype.ext
          (lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD (congrArg Subtype.val (hnot x)) y.2)
      rw [hbot, finrank_bot] at hdim
      omega
    rcases hex with ⟨a, ha2⟩
    let c : nilSubalgebra F P := a * a
    have hc0 : c ≠ 0 := ha2
    have hcN2 : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = Submodule.span F {c} :=
      (lemma_square_nilSubalgebra_eq_span_of_mul_self_ne_zero hB hD ha2).1
    rcases prop_canonical_form hB hD hc0 hcN2 with
      ⟨V, Z, β, ω, _, _, hZ_inf, hZ_sup, hV_inf, hV_sup, hVnontriv,
        hβ_symm, hβ_aniso, hω_alt, hVops, hZops, hcops⟩
    rcases prop_idempotent_nil hB hD with ⟨E, hcomp, hE⟩
    have hN0_eq : V ⊔ (Z ⊔ Submodule.span F {(c : P)}) = nilIdealSubmodule F P := hV_sup
    have hcP0 : (c : P) ≠ 0 := Subtype.coe_ne_coe.mpr hc0
    refine ⟨E, Z, V, (c : P), β, ω, hcP0, hZ_inf, hV_inf, hN0_eq ▸ hcomp, hVnontriv, ?_,
      hβ_symm, hβ_aniso, hω_alt, hVops, ?_, ?_⟩
    · rcases hE with rfl | ⟨e, he0, hee, rfl, heN⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨e, he0, hee, rfl, fun x hx ↦ heN x (hN0_eq ▸ hx), fun p ↦ ?_⟩
        have hep : B e p = 0 := lemma_idempotent_central hB hee p
        exact ⟨hep, by rw [hB.skew p e, hep, neg_zero]⟩
    · intro z hz p
      exact ⟨(hZops z hz p).1, (hZops z hz p).2,
        by rw [hB.skew p z, (hZops z hz p).2, neg_zero]⟩
    · intro p
      exact ⟨(hcops p).1, (hcops p).2, by rw [hB.skew p (c : P), (hcops p).2, neg_zero]⟩

/-- **Main classification theorem**: a non-unital Poisson algebra `(P, B)` over an arbitrary
field `F` (without finite-dimensionality assumptions) is Dedekind if and only if it is of
canonical Type (I) or canonical Type (II). -/
theorem thm_main [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) :
    B.IsDedekindPoisson ↔ IsCanonicalTypeI F P B ∨ IsCanonicalTypeII F P B :=
  ⟨fun hD ↦ isCanonicalTypeI_or_isCanonicalTypeII_of_isDedekind hB hD,
   fun h ↦ h.elim (fun hI ↦ (isDedekindPoisson_of_isCanonicalTypeI hI).2)
     (fun hII ↦ (isDedekindPoisson_of_isCanonicalTypeII hII).2)⟩

/-- Converse direction of the main classification theorem: any algebra equipped with canonical
Type (I) or Type (II) multiplication and bracket data is automatically a non-unital Dedekind
Poisson algebra. -/
theorem thm_main_converse [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (h : IsCanonicalTypeI F P B ∨ IsCanonicalTypeII F P B) :
    B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson :=
  h.elim isDedekindPoisson_of_isCanonicalTypeI isDedekindPoisson_of_isCanonicalTypeII

end AbstractMainTheorem

section ConcreteCarrierTheorems

variable (F : Type*) [Field F] (hasIdem : Bool) (Z V : Type*)
  [AddCommGroup Z] [Module F Z] [AddCommGroup V] [Module F V]

/-- Every concrete `TypeIPoisson F hasIdem Z` with zero bracket is a Dedekind Poisson algebra. -/
theorem TypeIPoisson.isDedekindPoisson :
    (0 : TypeIPoisson F hasIdem Z →ₗ[F]
      TypeIPoisson F hasIdem Z →ₗ[F] TypeIPoisson F hasIdem Z).IsDedekindPoisson :=
  (isDedekindPoisson_of_isCanonicalTypeI (TypeIPoisson.isCanonicalTypeI F hasIdem Z)).2

private noncomputable def typeIISubE : Submodule F (TypeIISpace F hasIdem Z V) where
  carrier := {x | x.zeroPart = 0 ∧ x.activePart = 0 ∧ x.squareCoeff = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.add_zeroPart, TypeIISpace.add_activePart,
      TypeIISpace.add_squareCoeff] at *; simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.smul_zeroPart, TypeIISpace.smul_activePart,
      TypeIISpace.smul_squareCoeff] at *; simp [hx.1, hx.2.1, hx.2.2]

private noncomputable def typeIISubZ : Submodule F (TypeIISpace F hasIdem Z V) where
  carrier := {x | x.idem = 0 ∧ x.activePart = 0 ∧ x.squareCoeff = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.add_idem, TypeIISpace.add_activePart,
      TypeIISpace.add_squareCoeff] at *; simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.smul_idem, TypeIISpace.smul_activePart,
      TypeIISpace.smul_squareCoeff] at *; simp [hx.1, hx.2.1, hx.2.2]

private noncomputable def typeIISubV : Submodule F (TypeIISpace F hasIdem Z V) where
  carrier := {x | x.idem = 0 ∧ x.zeroPart = 0 ∧ x.squareCoeff = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.add_idem, TypeIISpace.add_zeroPart,
      TypeIISpace.add_squareCoeff] at *; simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq, TypeIISpace.smul_idem, TypeIISpace.smul_zeroPart,
      TypeIISpace.smul_squareCoeff] at *; simp [hx.1, hx.2.1, hx.2.2]

private noncomputable def typeIIEmbV : V ≃ₗ[F] typeIISubV F hasIdem Z V where
  toFun v := ⟨⟨0, 0, v, 0⟩, rfl, rfl, rfl⟩
  invFun x := x.1.activePart
  left_inv _ := rfl
  right_inv x := Subtype.ext (TypeIISpace.ext x.2.1.symm x.2.2.1.symm rfl x.2.2.2.symm)
  map_add' _ _ := Subtype.ext (TypeIISpace.ext (add_zero 0).symm (add_zero 0).symm rfl
    (add_zero 0).symm)
  map_smul' r _ := Subtype.ext (TypeIISpace.ext (smul_zero r).symm (smul_zero r).symm rfl
    (smul_zero r).symm)

private lemma typeIISpace_isCompl :
    IsCompl (typeIISubE F hasIdem Z V)
      (typeIISubV F hasIdem Z V ⊔
        (typeIISubZ F hasIdem Z V ⊔ Submodule.span F {⟨0, 0, 0, 1⟩})) := by
  let c : TypeIISpace F hasIdem Z V := ⟨0, 0, 0, 1⟩
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxE, hxN⟩
    rcases Submodule.mem_sup.mp hxN with ⟨vx, hvx, zc, hzc, hsum1⟩
    rcases Submodule.mem_sup.mp hzc with ⟨zx, hzx, cx, hcx, hsum2⟩
    rcases Submodule.mem_span_singleton.mp hcx with ⟨γ, rfl⟩
    rw [Submodule.mem_bot]
    have h1 : x.idem = 0 := by
      have hsum1' := congrArg TypeIISpace.idem hsum1
      have hsum2' := congrArg TypeIISpace.idem hsum2
      rw [TypeIISpace.add_idem, hvx.1, zero_add] at hsum1'
      rw [TypeIISpace.add_idem, hzx.1, zero_add] at hsum2'
      simp only [TypeIISpace.smul_idem, smul_zero] at hsum2'
      rw [← hsum2'] at hsum1'
      exact hsum1'.symm
    exact TypeIISpace.ext h1 hxE.1 hxE.2.1 hxE.2.2
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx_eq : x = ⟨x.idem, 0, 0, 0⟩ + (⟨0, 0, x.activePart, 0⟩ +
        (⟨0, x.zeroPart, 0, 0⟩ + x.squareCoeff • c)) :=
      TypeIISpace.ext (by simp [c]) (by simp [c]) (by simp [c]) (by simp [c])
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨rfl, rfl, rfl⟩)
      (Submodule.mem_sup_right (Submodule.add_mem _ (Submodule.mem_sup_left ⟨rfl, rfl, rfl⟩)
        (Submodule.mem_sup_right (Submodule.add_mem _ (Submodule.mem_sup_left ⟨rfl, rfl, rfl⟩)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_singleton c))))))))

private lemma typeIISpace_E_spec (β : LinearMap.BilinForm F V) (hβ : β.IsSymm)
    (ω : LinearMap.BilinForm F V) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    let c : TypeIISpace F hasIdem Z V := ⟨0, 0, 0, 1⟩
    typeIISubE F hasIdem Z V = ⊥ ∨
      ∃ e : TypeIISpace F hasIdem Z V, e ≠ 0 ∧ e * e = e ∧
        typeIISubE F hasIdem Z V = Submodule.span F {e} ∧
        (∀ x ∈ typeIISubV F hasIdem Z V ⊔ (typeIISubZ F hasIdem Z V ⊔ Submodule.span F {c}),
          e * x = 0) ∧
        (∀ p : TypeIISpace F hasIdem Z V,
          typeIIBracket F hasIdem Z V ω e p = 0 ∧ typeIIBracket F hasIdem Z V ω p e = 0) := by
  let : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
  let c : TypeIISpace F hasIdem Z V := ⟨0, 0, 0, 1⟩
  cases hasIdem
  · left
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact TypeIISpace.ext (funext fun i ↦ Fin.elim0 i) hx.1 hx.2.1 hx.2.2
  · right
    let e : TypeIISpace F true Z V := ⟨fun _ ↦ 1, 0, 0, 0⟩
    refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun (congrArg TypeIISpace.idem h) ⟨0, by simp⟩)
    · change (⟨e.idem * e.idem, 0, 0, β e.activePart e.activePart⟩ :
          TypeIISpace F true Z V) = e
      exact TypeIISpace.ext (funext fun _ ↦ mul_one 1) rfl rfl (by simp [e])
    · refine le_antisymm ?_ ?_
      · intro x hx
        refine Submodule.mem_span_singleton.mpr ⟨x.idem ⟨0, by simp⟩, ?_⟩
        refine TypeIISpace.ext (funext fun i ↦ ?_) ?_ ?_ ?_
        · obtain ⟨j, hj⟩ := i
          simp only [↓reduceIte] at hj
          have hj0 : j = 0 := by omega
          subst hj0
          simp [e]
        · simpa [e] using hx.1.symm
        · simpa [e] using hx.2.1.symm
        · simpa [e] using hx.2.2.symm
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨rfl, rfl, rfl⟩
    · intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨vx, hvx, zc, hzc, rfl⟩
      rcases Submodule.mem_sup.mp hzc with ⟨zx, hzx, cx, hcx, rfl⟩
      rcases Submodule.mem_span_singleton.mp hcx with ⟨γ, rfl⟩
      change (⟨e.idem * (vx.idem + (zx.idem + (γ • c).idem)), 0, 0,
          β e.activePart (vx.activePart + (zx.activePart + (γ • c).activePart))⟩ :
          TypeIISpace F true Z V) = 0
      exact TypeIISpace.ext (funext fun i ↦ by simp [hvx.1, hzx.1, c]) rfl rfl (by simp [e])
    · intro p
      exact ⟨TypeIISpace.ext rfl rfl rfl (by simp [e]),
        TypeIISpace.ext rfl rfl rfl (by simp [e])⟩

/-- When `[Nontrivial V]`, `β.IsSymm`, `β` is anisotropic, and `ω.IsAlt`,
`(TypeIISpace F hasIdem Z V, typeIIMul β hβ, typeIIBracket ω)` satisfies `IsCanonicalTypeII`. -/
theorem TypeIISpace.isCanonicalTypeII [Nontrivial V]
    (β ω : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0)
    (hω : ω.IsAlt) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    IsCanonicalTypeII F (TypeIISpace F hasIdem Z V) (typeIIBracket F hasIdem Z V ω) := by
  let : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
  let E := typeIISubE F hasIdem Z V
  let Zsub := typeIISubZ F hasIdem Z V
  let Vsub := typeIISubV F hasIdem Z V
  let c : TypeIISpace F hasIdem Z V := ⟨0, 0, 0, 1⟩
  have hc0 : c ≠ 0 := fun h ↦ one_ne_zero (congrArg TypeIISpace.squareCoeff h)
  let embV := typeIIEmbV F hasIdem Z V
  let β' : LinearMap.BilinForm F Vsub := β.comp embV.symm.toLinearMap embV.symm.toLinearMap
  let ω' : LinearMap.BilinForm F Vsub := ω.comp embV.symm.toLinearMap embV.symm.toLinearMap
  refine ⟨E, Zsub, Vsub, c, β', ω', hc0, ?_, ?_, typeIISpace_isCompl F hasIdem Z V, ?_,
    typeIISpace_E_spec F hasIdem Z V β hβ ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxZ, hxC⟩
    rcases Submodule.mem_span_singleton.mp hxC with ⟨γ, rfl⟩
    rw [Submodule.mem_bot]
    have hγ : γ = 0 := by simpa [c] using hxZ.2.2
    simp [hγ]
  · rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxV, hxZC⟩
    rcases Submodule.mem_sup.mp hxZC with ⟨z, hz, cp, hcp, hsum⟩
    rcases Submodule.mem_span_singleton.mp hcp with ⟨γ, rfl⟩
    rw [Submodule.mem_bot]
    have h3 : x.activePart = 0 := by
      have := congrArg TypeIISpace.activePart hsum
      simpa [hz.2.1, c] using this.symm
    exact TypeIISpace.ext hxV.1 hxV.2.1 h3 hxV.2.2
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨⟨embV v, 0, fun h ↦ hv (embV.injective (by simpa using h))⟩⟩
  · exact ⟨fun u v ↦ hβ.eq u.1.activePart v.1.activePart⟩
  · intro u hu0
    apply hβ_aniso u.1.activePart
    intro hact
    apply hu0
    exact Subtype.ext (TypeIISpace.ext u.2.1 u.2.2.1 hact u.2.2.2)
  · intro u
    exact hω.self_eq_zero u.1.activePart
  · intro u v
    refine ⟨?_, ?_⟩
    · change (⟨u.1.idem * v.1.idem, 0, 0, β u.1.activePart v.1.activePart⟩ :
          TypeIISpace F hasIdem Z V) = β u.1.activePart v.1.activePart • c
      refine TypeIISpace.ext ?_ ?_ ?_ ?_ <;> simp [u.2.1, c]
    · refine TypeIISpace.ext ?_ ?_ ?_ ?_ <;> simp [c, ω', embV]
      rfl
  · intro z hz p
    refine ⟨?_, TypeIISpace.ext rfl rfl rfl (by simp [hz.2.1]),
      TypeIISpace.ext rfl rfl rfl (by simp [hz.2.1])⟩
    change (⟨z.idem * p.idem, 0, 0, β z.activePart p.activePart⟩ :
        TypeIISpace F hasIdem Z V) = 0
    exact TypeIISpace.ext (funext fun i ↦ by simp [hz.1]) rfl rfl (by simp [hz.2.1])
  · intro p
    refine ⟨?_, TypeIISpace.ext rfl rfl rfl (by simp [c]),
      TypeIISpace.ext rfl rfl rfl (by simp [c])⟩
    change (⟨c.idem * p.idem, 0, 0, β c.activePart p.activePart⟩ :
        TypeIISpace F hasIdem Z V) = 0
    exact TypeIISpace.ext (funext fun i ↦ by simp [c]) rfl rfl (by simp [c])

/-- When `[Nontrivial V]`, `β.IsSymm`, `β` is anisotropic, and `ω.IsAlt`,
`(TypeIISpace F hasIdem Z V, typeIIMul β hβ, typeIIBracket ω)` is a Dedekind Poisson algebra. -/
theorem TypeIISpace.isDedekindPoisson [Nontrivial V]
    (β ω : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0)
    (hω : ω.IsAlt) :
    let _ : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
    (typeIIBracket F hasIdem Z V ω).IsDedekindPoisson := by
  let : NonUnitalCommRing (TypeIISpace F hasIdem Z V) := typeIIMul F hasIdem Z V β hβ
  have : IsScalarTower F (TypeIISpace F hasIdem Z V) (TypeIISpace F hasIdem Z V) :=
    typeIIMul_isScalarTower F hasIdem Z V β hβ
  have : SMulCommClass F (TypeIISpace F hasIdem Z V) (TypeIISpace F hasIdem Z V) :=
    typeIIMul_smulCommClass F hasIdem Z V β hβ
  exact (isDedekindPoisson_of_isCanonicalTypeII
    (TypeIISpace.isCanonicalTypeII F hasIdem Z V β ω hβ hβ_aniso hω)).2

end ConcreteCarrierTheorems

section DisjointnessAndCorollaries

variable {F P P₁ P₂ : Type*} [Field F]
  [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P] [SMulCommClass F P P]
  [NonUnitalCommRing P₁] [Module F P₁] [IsScalarTower F P₁ P₁] [SMulCommClass F P₁ P₁]
  [NonUnitalCommRing P₂] [Module F P₂] [IsScalarTower F P₂ P₂] [SMulCommClass F P₂ P₂]

private theorem mul_principalPow_idempotent {A : Type*} [NonUnitalCommRing A] [Module F A]
    [IsScalarTower F A A] {e u : A} {α : F} (heu : e * u = α • e) {k : ℕ} (hk : 1 ≤ k) :
    e * NonAssocAlgebra.principalPow u k = (α ^ k) • e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simpa using heu
  | succ m ih =>
    rw [NonAssocAlgebra.principalPow_succ u (by omega), ← mul_assoc, ih,
      smul_mul_assoc, heu, smul_smul, ← pow_succ]

/-- In any canonical Type (I) algebra `(P, B)`, the nil ideal `N` satisfies `N^2 = ⊥`. -/
theorem nilSquare_eq_bot_of_isCanonicalTypeI {B : P →ₗ[F] P →ₗ[F] P}
    (hI : IsCanonicalTypeI F P B) :
    NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = ⊥ := by
  rcases hI with ⟨E, Z, hcomp, hE, hZmul, _⟩
  have hN_le_Z : nilIdealSubmodule F P ≤ Z := by
    intro u hu
    have hu_sup : u ∈ E ⊔ Z := hcomp.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hu_sup with ⟨ep, hep, z, hz, rfl⟩
    rcases hE with rfl | ⟨e, he0, hee, rfl, heZ⟩
    · rwa [(Submodule.mem_bot F).mp hep, zero_add]
    · rcases Submodule.mem_span_singleton.mp hep with ⟨α, rfl⟩
      have heu : e * (α • e + z) = α • e := by
        rw [mul_add, mul_smul_comm, hee, heZ z hz, add_zero]
      rcases (mem_nilIdealSubmodule_iff.mp hu) with ⟨k, hk, huk⟩
      have hpow := mul_principalPow_idempotent (F := F) heu hk
      rw [huk, mul_zero] at hpow
      have hα : α = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hpow.symm).resolve_right he0)
      rw [hα, zero_smul, zero_add]
      exact hz
  rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro u _ v _
  rw [Submodule.mem_bot]
  exact Subtype.ext (hZmul u.1 (hN_le_Z u.2) v.1 (hN_le_Z v.2))

/-- In any canonical Type (II) algebra `(P, B)`, the nil ideal `N` satisfies `N^2 ≠ ⊥`. -/
theorem nilSquare_ne_bot_of_isCanonicalTypeII {B : P →ₗ[F] P →ₗ[F] P}
    (hII : IsCanonicalTypeII F P B) :
    NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) ≠ ⊥ := by
  rcases hII with ⟨_, _, V, c, β, _, hc0, _, _, _, _, _, _, hβ_aniso, _, hVops, _, hcops⟩
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  have hv2 : (v : P) * (v : P) = β v v • c := (hVops v v).1
  have hv3 : NonAssocAlgebra.principalPow (v : P) 3 = 0 := by
    change ((v : P) * (v : P)) * (v : P) = 0
    rw [hv2, smul_mul_assoc, (hcops (v : P)).1, smul_zero]
  have hvN : (v : P) ∈ nilIdealSubmodule F P := ⟨3, by omega, hv3⟩
  have hmem : (⟨(v : P), hvN⟩ : nilSubalgebra F P) * ⟨(v : P), hvN⟩ ∈
      NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) :=
    NonAssocAlgebra.mul_mem_squareSubmodule _ _
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  have hv20 : β v v • c = 0 := by
    rw [← hv2]
    exact congrArg Subtype.val hmem
  exact hc0 ((smul_eq_zero.mp hv20).resolve_left (hβ_aniso v hv0))

private theorem map_principalPow_of_nonUnitalAlgEquiv {A B : Type*}
    [NonUnitalCommRing A] [Module F A] [NonUnitalCommRing B] [Module F B]
    (e : A ≃ₙₐ[F] B) (x : A) {k : ℕ} (hk : 1 ≤ k) :
    e (NonAssocAlgebra.principalPow x k) = NonAssocAlgebra.principalPow (e x) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [NonAssocAlgebra.principalPow_succ x (by omega),
      NonAssocAlgebra.principalPow_succ (e x) (by omega), map_mul, ih]

/-- **Type (I) and Type (II) are disjoint up to isomorphism**: no algebra satisfying
`IsCanonicalTypeI` is isomorphic as a non-unital `F`-algebra (hence also not Poisson isomorphic)
to an algebra satisfying `IsCanonicalTypeII`. -/
theorem not_nonUnitalAlgEquiv_of_typeI_typeII
    {B₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁} {B₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂}
    (hI : IsCanonicalTypeI F P₁ B₁) (hII : IsCanonicalTypeII F P₂ B₂) :
    IsEmpty (P₁ ≃ₙₐ[F] P₂) := by
  refine ⟨fun e ↦ ?_⟩
  have hnil_iff : ∀ x : P₁, x ∈ nilIdealSubmodule F P₁ ↔ e x ∈ nilIdealSubmodule F P₂ := by
    intro x
    simp only [mem_nilIdealSubmodule_iff, NonAssocAlgebra.isNilpotentElem_iff]
    refine ⟨fun ⟨k, hk, h0⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, h0⟩ ↦ ⟨k, hk, ?_⟩⟩
    · rw [← map_principalPow_of_nonUnitalAlgEquiv e x hk, h0, map_zero]
    · have h' := map_principalPow_of_nonUnitalAlgEquiv e x hk
      rw [h0] at h'
      exact e.injective (h'.trans (map_zero e).symm)
  have hbot₁ := nilSquare_eq_bot_of_isCanonicalTypeI hI
  apply nilSquare_ne_bot_of_isCanonicalTypeII hII
  rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro u _ v _
  rw [Submodule.mem_bot]
  have hu₁ : e.symm (u : P₂) ∈ nilIdealSubmodule F P₁ := by
    rw [hnil_iff, e.apply_symm_apply]
    exact u.2
  have hv₁ : e.symm (v : P₂) ∈ nilIdealSubmodule F P₁ := by
    rw [hnil_iff, e.apply_symm_apply]
    exact v.2
  have hprod₁ : (⟨e.symm (u : P₂), hu₁⟩ : nilSubalgebra F P₁) * ⟨e.symm (v : P₂), hv₁⟩ ∈
      NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P₁) :=
    NonAssocAlgebra.mul_mem_squareSubmodule _ _
  rw [hbot₁, Submodule.mem_bot] at hprod₁
  have h0 : e.symm (u : P₂) * e.symm (v : P₂) = 0 := congrArg Subtype.val hprod₁
  refine Subtype.ext ?_
  change (u : P₂) * (v : P₂) = 0
  calc
    (u : P₂) * (v : P₂) = e (e.symm (u : P₂)) * e (e.symm (v : P₂)) := by
      simp only [NonUnitalAlgEquiv.apply_symm_apply]
    _ = e (e.symm (u : P₂) * e.symm (v : P₂)) := (map_mul e _ _).symm
    _ = 0 := by rw [h0, map_zero]

/-- **Small derived algebra**: for every Dedekind Poisson algebra `(P, B)` over `F`,
`dim_F [P, P] ≤ 1`, `[P, P] ≤ P^2 ⊓ Ann(P(+,\cdot)) ⊓ ζ(P(+,[,]))`, and `[[P, P], P] = 0`. -/
theorem cor_derived_small {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) :
    (Module.Finite F B.derivedSubmodule ∧
        Module.rank F B.derivedSubmodule ≤ 1 ∧
        Module.finrank F B.derivedSubmodule ≤ 1) ∧
      B.derivedSubmodule ≤
        NonAssocAlgebra.squareSubmodule F P ⊓ NonAssocAlgebra.annihilator F P ⊓ B.lieCenter ∧
      ∀ x y z : P, B (B x y) z = 0 := by
  by_cases hbot : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = ⊥
  · have ⟨hder, h0⟩ := cor_N2_zero_lie_zero hB hD hbot
    have hlt : Module.rank F B.derivedSubmodule < Cardinal.aleph0 := by
      rw [hder, rank_bot]
      exact Cardinal.aleph0_pos
    refine ⟨⟨Module.rank_lt_aleph0_iff.mp hlt,
        by rw [hder, rank_bot]; exact zero_le_one,
        by rw [hder, finrank_bot]; exact Nat.zero_le 1⟩,
      by rw [hder]; exact bot_le,
      fun x y z ↦ by rw [h0 x y, map_zero, LinearMap.zero_apply]⟩
  · have hex : ∃ a : nilSubalgebra F P, a * a ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hbot
      rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x _ y _
      rw [Submodule.mem_bot]
      exact Subtype.ext
        (lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD (congrArg Subtype.val (hnot x)) y.2)
    rcases hex with ⟨a, ha2⟩
    let c : nilSubalgebra F P := a * a
    have ⟨hcN2, hc_ann⟩ := lemma_square_nilSubalgebra_eq_span_of_mul_self_ne_zero hB hD ha2
    have hder_le_c : B.derivedSubmodule ≤ Submodule.span F ({(c : P)} : Set P) := by
      have h := derivedSubmodule_le_nilSquare_map hB hD
      rwa [hcN2, Submodule.map_span, Set.image_singleton] at h
    have hc_ann_P : (c : P) ∈ nilAnnihilatorSubmodule F P :=
      mem_nilAnnihilatorSubmodule_iff.mpr ⟨c.2, fun y hy ↦
        congrArg Subtype.val (NonAssocAlgebra.mem_annihilator_iff.mp hc_ann ⟨y, hy⟩).1⟩
    have hc_cent : (c : P) ∈ B.lieCenter := (lemma_c_central hB hD ha2 hcN2).2
    have hrank : Module.rank F B.derivedSubmodule ≤ 1 := by
      calc
        Module.rank F B.derivedSubmodule ≤
            Module.rank F (Submodule.span F ({(c : P)} : Set P)) :=
          Submodule.rank_mono hder_le_c
        _ ≤ Cardinal.mk ({(c : P)} : Set P) := rank_span_le _
        _ = 1 := Cardinal.mk_singleton _
    have hfinite : Module.Finite F B.derivedSubmodule :=
      Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.one_lt_aleph0)
    have hfin : Module.finrank F B.derivedSubmodule ≤ 1 := by
      calc
        Module.finrank F B.derivedSubmodule ≤
            Module.finrank F (Submodule.span F ({(c : P)} : Set P)) :=
          Submodule.finrank_mono hder_le_c
        _ ≤ 1 := finrank_span_singleton (Subtype.coe_ne_coe.mpr ha2) |>.le
    have hle_ann : B.derivedSubmodule ≤ NonAssocAlgebra.annihilator F P := by
      refine hder_le_c.trans ?_
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        NonAssocAlgebra.mem_annihilator_iff]
      intro y
      have hcy := lemma_mul_eq_zero_of_mem_nilAnnihilator hB hD hc_ann_P y
      exact ⟨hcy, mul_comm y (c : P) ▸ hcy⟩
    have hle_cent : B.derivedSubmodule ≤ B.lieCenter := by
      refine hder_le_c.trans ?_
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hc_cent
    refine ⟨⟨hfinite, hrank, hfin⟩,
      le_inf (le_inf (prop_derived_in_square hB hD) hle_ann) hle_cent, fun x y z ↦ ?_⟩
    exact hle_cent (B.apply_mem_derivedSubmodule x y) z

end DisjointnessAndCorollaries

section UnitalCase

/-- **Unital case**: every nonzero unital Dedekind Poisson algebra over a field `F` is isomorphic
to `F` with its standard multiplication and zero Lie bracket. -/
theorem cor_unital {F P : Type*} [Field F] [CommRing P] [Algebra F P] [Nontrivial P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    (∀ x y : P, B x y = 0) ∧
      ∃ e : P ≃ₐ[F] F, LinearMap.IsNonUnitalPoissonAlgHom B (0 : F →ₗ[F] F →ₗ[F] F)
        { toFun := e
          map_add' := map_add e
          map_zero' := map_zero e
          map_mul' := map_mul e
          map_smul' := fun r x ↦ map_smul e r x } := by
  let S : Submodule F P := Submodule.span F ({(1 : P)} : Set P)
  have hS : B.IsNonUnitalPoissonSubalgebra S := by
    refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      rw [map_smul B a 1, LinearMap.smul_apply, map_smul, hB.apply_self, smul_zero, smul_zero]
      exact zero_mem _
  have hSid := hD S hS
  have hsurj : Function.Surjective (Algebra.ofId F P) := fun p ↦ by
    have hp : p ∈ S := by
      have hmul := hSid.1 p 1 (Submodule.subset_span (Set.mem_singleton (1 : P)))
      rwa [mul_one] at hmul
    rcases Submodule.mem_span_singleton.mp hp with ⟨r, rfl⟩
    exact ⟨r, (Algebra.smul_def r (1 : P)).symm ▸ by rw [mul_one]; rfl⟩
  have hbij : Function.Bijective (Algebra.ofId F P) :=
    ⟨RingHom.injective (algebraMap F P), hsurj⟩
  let e : P ≃ₐ[F] F := (AlgEquiv.ofBijective (Algebra.ofId F P) hbij).symm
  have hB0 : ∀ x y : P, B x y = 0 := fun x y ↦ by
    obtain ⟨a, ha⟩ := hsurj x
    obtain ⟨b, hb⟩ := hsurj y
    rw [← ha, ← hb]
    change B (algebraMap F P a) (algebraMap F P b) = 0
    rw [← mul_one (algebraMap F P a), ← mul_one (algebraMap F P b),
      ← Algebra.smul_def a (1 : P), ← Algebra.smul_def b (1 : P),
      map_smul B a 1, LinearMap.smul_apply, map_smul, hB.apply_self, smul_zero, smul_zero]
  exact ⟨hB0, e, fun x y ↦ by rw [hB0 x y, map_zero]; rfl⟩

end UnitalCase

end Papers.arxiv_2609_13767

end
