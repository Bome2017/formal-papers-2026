module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Lin, Xiaodong Wang, "Reconstruction
   of Torsion-Free Abelian Groups from Rational Group Fields", arXiv:2608.10381v1,
   https://arxiv.org/abs/2608.10381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Papers.arxiv_2608_10381.Defs
public import Papers.arxiv_2608_10381.RickardGroup

import Mathlib.Data.Finsupp.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Papers.arxiv_2608_10381.FreeAbelian
import Papers.arxiv_2608_10381.MonomialDefect
import Papers.arxiv_2608_10381.TranscendenceDegree

/-!
# Two-Frame Reconstruction, Stabilization, and Rickard's Example (Sections 1, 5, 6)

This module formalizes the main results and applications of Jinyu Lin and Xiaodong Wang,
*Reconstruction of Torsion-Free Abelian Groups from Rational Group Fields* (`arXiv:2608.10381`),
using only standard Lean axioms:

* `two_frame_reconstruction` (Theorem 5.1, `thm:reconstruction`): every field isomorphism
  `φ : K_ℚ(G) ≃+* K_ℚ(H)` between rational group fields of torsion-free abelian groups implies
  `G ≃+ H`.
* `reconstruction_iff` (Theorem 1.1, `thm:intro-main`): `K_ℚ(G) ≃+* K_ℚ(H) ↔ G ≃+ H` for all
  torsion-free abelian groups `G` and `H`.
* `stabilization_profile_iff` (Corollary 6.1, `cor:stabilization`): for algebraically independent
  families `(t_i)_{i ∈ I}` over `K_ℚ(G)` and `(u_j)_{j ∈ J}` over `K_ℚ(H)`,
  `K_ℚ(G)(t_i : i ∈ I) ≃+* K_ℚ(H)(u_j : j ∈ J) ↔ G ⊕ ℤ^{(I)} ≃+ H ⊕ ℤ^{(J)}`.
* `dimension_two_field_stabilization` and `dimension_two_field_stabilization_ratFunc`
  (Corollary 6.2, `cor:field-example`): for `F = K_ℚ(A)` where `A` is Rickard's bounded-sequence
  group over `ℤ[√2]`, `F ≃+* F(x, y)` while `F ≇ F(x)`.
-/

public section

namespace Papers.arxiv_2608_10381

universe u v u₁ u₂ v₁ v₂ w₁ w₂

open Function

/-! ### Section 5: Reconstruction from Two Monomial Frames -/

section TwoFrameReconstruction

variable {G : Type u} {H : Type v} [AddCommGroup G] [IsAddTorsionFree G]
  [AddCommGroup H] [IsAddTorsionFree H]

private theorem algebraMap_rat_eq_ratCast' {R : Type*} [DivisionRing R] (f : ℚ →+* R) (q : ℚ) :
    f q = (q : R) := by
  simp

private theorem ratCast_mul_monomial_eq_iff {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    {c c' : ℚˣ} {g g' : A} :
    algebraMap ℚ (RationalGroupField ℚ A) (c : ℚ) * monomial ℚ g =
      algebraMap ℚ (RationalGroupField ℚ A) (c' : ℚ) * monomial ℚ g' ↔
      c = c' ∧ g = g' := by
  have hiff :=
    scalar_mul_monomial_eq_iff (k := ℚ) (G := A) (c := c) (c' := c') (g := g) (g' := g')
  rwa [algebraMap_rat_eq_ratCast' _ (c : ℚ), algebraMap_rat_eq_ratCast' _ (c' : ℚ),
    ← algebraMap_rat_eq_ratCast' (algebraMap ℚ (RationalGroupField ℚ A)) (c : ℚ),
    ← algebraMap_rat_eq_ratCast' (algebraMap ℚ (RationalGroupField ℚ A)) (c' : ℚ)] at hiff

/-- Every ring homomorphism between rational group fields over `ℚ` fixes the prime field `ℚ`. -/
private theorem ringEquiv_fixes_rat (φ : RationalGroupField ℚ G ≃+* RationalGroupField ℚ H)
    (q : ℚ) :
    φ (algebraMap ℚ (RationalGroupField ℚ G) q) = algebraMap ℚ (RationalGroupField ℚ H) q := by
  rw [algebraMap_rat_eq_ratCast', algebraMap_rat_eq_ratCast', map_ratCast]

/-- The additive defect homomorphism `δ_φ : G →+ Additive (Δ_ℚ(H))` sending `g ↦ [φ(X^g)]`. -/
private noncomputable def defectHom (φ : RationalGroupField ℚ G ≃+* RationalGroupField ℚ H) :
    G →+ Additive (MonomialDefect ℚ H) where
  toFun g := Additive.ofMul <|
    monomialDefectMk ℚ H (Units.map φ.toMonoidHom (monomialUnit ℚ (Multiplicative.ofAdd g)))
  map_zero' := by
    change Additive.ofMul _ = Additive.ofMul (1 : MonomialDefect ℚ H)
    congr 1
    rw [ofAdd_zero, map_one, map_one, map_one]
  map_add' g₁ g₂ := by
    change Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    rw [ofAdd_add, map_mul, map_mul, map_mul]
    rfl

/-- The subgroup `M = {g ∈ G : φ(X^g) ∈ ℚ^× X^H} = ker(δ_φ)`. -/
private noncomputable def monomialFrameSubgroup
    (φ : RationalGroupField ℚ G ≃+* RationalGroupField ℚ H) : AddSubgroup G :=
  (defectHom φ).ker

omit [IsAddTorsionFree G] in
private theorem mem_monomialFrameSubgroup_iff
    (φ : RationalGroupField ℚ G ≃+* RationalGroupField ℚ H) {g : G} :
    g ∈ monomialFrameSubgroup φ ↔
      ∃ (c : ℚˣ) (h : H),
        φ (monomial ℚ g) = algebraMap ℚ (RationalGroupField ℚ H) (c : ℚ) * monomial ℚ h := by
  rw [monomialFrameSubgroup, AddMonoidHom.mem_ker]
  change Additive.ofMul (monomialDefectMk ℚ H
      (Units.map φ.toMonoidHom (monomialUnit ℚ (Multiplicative.ofAdd g)))) =
    Additive.ofMul (1 : MonomialDefect ℚ H) ↔ _
  rw [Additive.ofMul.injective.eq_iff, monomialDefectMk_eq_one_iff, mem_monomialSubgroup_iff]
  constructor
  · rintro ⟨c, h, hch⟩
    refine ⟨c, h, ?_⟩
    simpa [Units.ext_iff, val_monomialUnit_ofAdd, val_scalarUnit] using congrArg Units.val hch
  · rintro ⟨c, h, hch⟩
    refine ⟨c, h, ?_⟩
    apply Units.ext
    simpa [val_monomialUnit_ofAdd, val_scalarUnit] using hch

private theorem addMonoidAlgebra_eq_sum_single {R A : Type*} [CommSemiring R]
    (a : AddMonoidAlgebra R A) :
    a = ∑ g ∈ a.coeff.support, AddMonoidAlgebra.single g (a.coeff g) := by
  classical
  apply AddMonoidAlgebra.ext
  ext g
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hg : g ∈ a.coeff.support
  · rw [Finset.sum_eq_single g]
    · simp
    · intro x _ hxg
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hxg.symm]
    · intro hnot
      exact absurd hg hnot
  · rw [Finsupp.notMem_support_iff.mp hg]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by rintro rfl; exact hg hx)]

/-- Splitting of a short exact sequence `0 → M → G → G/M → 0` when `G/M` has a `ℤ`-basis `b`. -/
private noncomputable def splitOfQuotientBasis {A : Type u} {I : Type w₁} [AddCommGroup A]
    (M : AddSubgroup A) (b : Module.Basis I ℤ (A ⧸ M)) :
    A ≃+ M × (I →₀ ℤ) := by
  have hlift : ∀ i : I, ∃ a : A, QuotientAddGroup.mk a = b i :=
    fun i ↦ QuotientAddGroup.mk_surjective (b i)
  choose lift hlift_eq using hlift
  let σ : (A ⧸ M) →+ A := (b.constr ℤ lift).toAddMonoidHom
  have hsec : ∀ q : A ⧸ M, QuotientAddGroup.mk (σ q) = q := by
    let f : (A ⧸ M) →ₗ[ℤ] (A ⧸ M) := (QuotientAddGroup.mk' M).toIntLinearMap.comp (b.constr ℤ lift)
    have hfeq : f = LinearMap.id := b.ext fun i ↦ by
      simp only [f, LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply]
      exact hlift_eq i
    intro q
    exact LinearMap.congr_fun hfeq q
  have hsub_mem : ∀ a : A, a - σ (QuotientAddGroup.mk a) ∈ M := fun a ↦ by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hsec, sub_self]
  let e₁ : A ≃+ M × (A ⧸ M) :=
    { toFun := fun a ↦ (⟨a - σ (QuotientAddGroup.mk a), hsub_mem a⟩, QuotientAddGroup.mk a)
      invFun := fun p ↦ p.1.1 + σ p.2
      left_inv := fun a ↦ sub_add_cancel a _
      right_inv := fun ⟨⟨m, hm⟩, q⟩ ↦ by
        have hq : QuotientAddGroup.mk (m + σ q) = q := by
          rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff m).mpr hm, zero_add, hsec]
        apply Prod.ext
        · apply Subtype.ext
          change (m + σ q) - σ (QuotientAddGroup.mk (m + σ q)) = m
          rw [hq, add_sub_cancel_right]
        · exact hq
      map_add' := fun a₁ a₂ ↦ by
        apply Prod.ext
        · apply Subtype.ext
          change (a₁ + a₂) - σ (QuotientAddGroup.mk (a₁ + a₂)) =
            (a₁ - σ (QuotientAddGroup.mk a₁)) + (a₂ - σ (QuotientAddGroup.mk a₂))
          rw [QuotientAddGroup.mk_add, map_add]
          abel
        · exact QuotientAddGroup.mk_add M a₁ a₂ }
  exact e₁.trans (AddEquiv.prodCongr (AddEquiv.refl M) b.repr.toAddEquiv)

/-- **Theorem 5.1 (`thm:reconstruction`, Two-frame reconstruction)**:
Let `G` and `H` be torsion-free abelian groups. Every field isomorphism
`φ : K_ℚ(G) ≃+* K_ℚ(H)` implies an isomorphism `G ≃+ H`. -/
theorem two_frame_reconstruction (φ : RationalGroupField ℚ G ≃+* RationalGroupField ℚ H) :
    Nonempty (G ≃+ H) := by
  classical
  let M : AddSubgroup G := monomialFrameSubgroup φ
  let N : AddSubgroup H := monomialFrameSubgroup φ.symm
  -- Step 1: Unique scalar `c_g ∈ ℚˣ` and exponent `θ(g) ∈ H` for `g ∈ M`.
  have hM_spec : ∀ g : M, ∃ (c : ℚˣ) (h : H),
      φ (monomial ℚ g.1) = algebraMap ℚ (RationalGroupField ℚ H) (c : ℚ) * monomial ℚ h :=
    fun g ↦ (mem_monomialFrameSubgroup_iff φ).mp g.2
  choose cM θVal hM_eq using hM_spec
  have hθ_mem : ∀ g : M, θVal g ∈ N := fun g ↦ by
    rw [mem_monomialFrameSubgroup_iff φ.symm]
    refine ⟨(cM g)⁻¹, g.1, ?_⟩
    apply φ.injective
    rw [φ.apply_symm_apply, map_mul, ringEquiv_fixes_rat φ, hM_eq g]
    have hc : algebraMap ℚ (RationalGroupField ℚ H) ((cM g)⁻¹ : ℚˣ) *
        algebraMap ℚ (RationalGroupField ℚ H) (cM g : ℚ) = 1 := by
      rw [← map_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (cM g).ne_zero, map_one]
    rw [← mul_assoc, hc, one_mul]
  let θFun : M → N := fun g ↦ ⟨θVal g, hθ_mem g⟩
  have hθ_add : ∀ g₁ g₂ : M, θVal (g₁ + g₂) = θVal g₁ + θVal g₂ := fun g₁ g₂ ↦ by
    have hmul : algebraMap ℚ (RationalGroupField ℚ H) (cM (g₁ + g₂) : ℚ) *
        monomial ℚ (θVal (g₁ + g₂)) =
        algebraMap ℚ (RationalGroupField ℚ H) ((cM g₁ * cM g₂ : ℚˣ) : ℚ) *
          monomial ℚ (θVal g₁ + θVal g₂) := by
      rw [← hM_eq (g₁ + g₂)]
      change φ (monomial ℚ (g₁.1 + g₂.1)) = _
      rw [monomial_add, map_mul, hM_eq g₁, hM_eq g₂, Units.val_mul, map_mul, monomial_add]
      ring
    exact (ratCast_mul_monomial_eq_iff.mp hmul).2
  have hθ_zero : θVal 0 = 0 := by
    have h0 : algebraMap ℚ (RationalGroupField ℚ H) (cM 0 : ℚ) * monomial ℚ (θVal 0) =
        algebraMap ℚ (RationalGroupField ℚ H) ((1 : ℚˣ) : ℚ) * monomial ℚ (0 : H) := by
      rw [← hM_eq 0]
      change φ (monomial ℚ (0 : G)) = _
      rw [monomial_zero, map_one, Units.val_one, map_one, monomial_zero, mul_one]
    exact (ratCast_mul_monomial_eq_iff.mp h0).2
  have hθ_inj : Injective θFun := by
    intro g₁ g₂ h12
    have hθeq : θVal g₁ = θVal g₂ := congrArg Subtype.val h12
    have hsub : θVal (g₁ - g₂) = 0 := by
      have h := hθ_add (g₁ - g₂) g₂
      rw [sub_add_cancel] at h
      have h' : θVal (g₁ - g₂) + θVal g₂ = 0 + θVal g₂ := by rw [← h, hθeq, zero_add]
      exact add_right_cancel h'
    have hφ : φ (monomial ℚ (g₁ - g₂).1) =
        algebraMap ℚ (RationalGroupField ℚ H) (cM (g₁ - g₂) : ℚ) := by
      rw [hM_eq (g₁ - g₂), hsub, monomial_zero, mul_one]
    have hmon : monomial ℚ (g₁ - g₂).1 =
        algebraMap ℚ (RationalGroupField ℚ G) (cM (g₁ - g₂) : ℚ) := by
      apply φ.injective
      rw [hφ, ringEquiv_fixes_rat φ]
    have h1 : algebraMap ℚ (RationalGroupField ℚ G) ((1 : ℚˣ) : ℚ) * monomial ℚ (g₁ - g₂).1 =
        algebraMap ℚ (RationalGroupField ℚ G) (cM (g₁ - g₂) : ℚ) * monomial ℚ (0 : G) := by
      rw [Units.val_one, map_one, one_mul, monomial_zero, mul_one, hmon]
    have hdiff : (g₁ - g₂).1 = 0 := (ratCast_mul_monomial_eq_iff.mp h1).2
    exact sub_eq_zero.mp (Subtype.ext hdiff)
  have hθ_surj : Surjective θFun := by
    intro ⟨h, hh⟩
    obtain ⟨d, g, hdg⟩ := (mem_monomialFrameSubgroup_iff φ.symm).mp hh
    have hgM : g ∈ M := by
      rw [mem_monomialFrameSubgroup_iff φ]
      refine ⟨d⁻¹, h, ?_⟩
      have h1 := congrArg φ hdg
      rw [φ.apply_symm_apply, map_mul, ringEquiv_fixes_rat φ] at h1
      have hd : algebraMap ℚ (RationalGroupField ℚ H) ((d⁻¹ : ℚˣ) : ℚ) *
          algebraMap ℚ (RationalGroupField ℚ H) (d : ℚ) = 1 := by
        rw [← map_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ d.ne_zero, map_one]
      calc φ (monomial ℚ g)
          = (algebraMap ℚ (RationalGroupField ℚ H) ((d⁻¹ : ℚˣ) : ℚ) *
              algebraMap ℚ (RationalGroupField ℚ H) (d : ℚ)) * φ (monomial ℚ g) := by
            rw [hd, one_mul]
        _ = algebraMap ℚ (RationalGroupField ℚ H) ((d⁻¹ : ℚˣ) : ℚ) *
              (algebraMap ℚ (RationalGroupField ℚ H) (d : ℚ) * φ (monomial ℚ g)) := mul_assoc _ _ _
        _ = algebraMap ℚ (RationalGroupField ℚ H) ((d⁻¹ : ℚˣ) : ℚ) * monomial ℚ h := by rw [← h1]
    refine ⟨⟨g, hgM⟩, Subtype.ext ?_⟩
    have h1 := congrArg φ hdg
    rw [φ.apply_symm_apply, map_mul, ringEquiv_fixes_rat φ, hM_eq ⟨g, hgM⟩] at h1
    have h2 : algebraMap ℚ (RationalGroupField ℚ H) ((1 : ℚˣ) : ℚ) * monomial ℚ h =
        algebraMap ℚ (RationalGroupField ℚ H) ((d * cM ⟨g, hgM⟩ : ℚˣ) : ℚ) *
          monomial ℚ (θVal ⟨g, hgM⟩) := by
      rw [Units.val_one, map_one, one_mul, Units.val_mul, map_mul, mul_assoc, h1]
    exact ((ratCast_mul_monomial_eq_iff.mp h2).2).symm
  let θ : M ≃+ N :=
    AddEquiv.ofBijective
      ({ toFun := θFun
         map_zero' := Subtype.ext hθ_zero
         map_add' := fun g₁ g₂ ↦ Subtype.ext (hθ_add g₁ g₂) } : M →+ N)
      ⟨hθ_inj, hθ_surj⟩
  -- Step 2: `G / M` and `H / N` are free abelian by Theorem 4.5 and Lemma 4.2.
  have hfreeH : Module.Free ℤ (Additive (MonomialDefect ℚ H)) := monomialDefect_free ℚ H
  have hfreeG : Module.Free ℤ (Additive (MonomialDefect ℚ G)) := monomialDefect_free ℚ G
  have hfreeGM : Module.Free ℤ (G ⧸ M) :=
    Module.Free.of_equiv' (moduleFree_of_addSubgroup (defectHom φ).range)
      (QuotientAddGroup.quotientKerEquivRange (defectHom φ)).symm.toIntLinearEquiv
  have hfreeHN : Module.Free ℤ (H ⧸ N) :=
    Module.Free.of_equiv' (moduleFree_of_addSubgroup (defectHom φ.symm).range)
      (QuotientAddGroup.quotientKerEquivRange (defectHom φ.symm)).symm.toIntLinearEquiv
  -- Step 3: Choose bases and split `G ≃+ M × ℤ^{(I)}` and `H ≃+ N × ℤ^{(J)}`.
  let I := Module.Free.ChooseBasisIndex ℤ (G ⧸ M)
  let J := Module.Free.ChooseBasisIndex ℤ (H ⧸ N)
  let bI : Module.Basis I ℤ (G ⧸ M) := Module.Free.chooseBasis ℤ (G ⧸ M)
  let bJ : Module.Basis J ℤ (H ⧸ N) := Module.Free.chooseBasis ℤ (H ⧸ N)
  let eG : G ≃+ M × (I →₀ ℤ) := splitOfQuotientBasis M bI
  let eH : H ≃+ N × (J →₀ ℤ) := splitOfQuotientBasis N bJ
  -- Step 4: `φ` restricts to an isomorphism `φ₀ : K_ℚ(M) ≃+* K_ℚ(N)`.
  have hφ_maps_M : ∀ x : RationalGroupField ℚ M, ∃ y : RationalGroupField ℚ N,
      φ (rationalGroupFieldMap ℚ M.subtype_injective x) =
        rationalGroupFieldMap ℚ N.subtype_injective y := by
    intro x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra ℚ M) x
    have hring : ∀ r : AddMonoidAlgebra ℚ M, ∃ y : RationalGroupField ℚ N,
        φ (rationalGroupFieldMap ℚ M.subtype_injective
            (algebraMap (AddMonoidAlgebra ℚ M) (RationalGroupField ℚ M) r)) =
          rationalGroupFieldMap ℚ N.subtype_injective y := fun r ↦ by
      refine ⟨∑ m ∈ r.coeff.support,
        ((r.coeff m * (cM m : ℚ) : ℚ) : RationalGroupField ℚ N) * monomial ℚ (θ m), ?_⟩
      conv_lhs => rw [addMonoidAlgebra_eq_sum_single r]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [algebraMap_single_eq_scalar_mul_monomial, map_mul, rationalGroupFieldMap_scalar,
        rationalGroupFieldMap_monomial, map_mul, algebraMap_rat_eq_ratCast' _ (r.coeff m),
        map_ratCast, AddSubgroup.coe_subtype, hM_eq m, algebraMap_rat_eq_ratCast' _ (cM m : ℚ),
        map_mul, map_ratCast, rationalGroupFieldMap_monomial, Rat.cast_mul, mul_assoc]
      rfl
    obtain ⟨ya, hya⟩ := hring a
    obtain ⟨yb, hyb⟩ := hring b
    exact ⟨ya / yb, by rw [map_div₀, map_div₀, hya, hyb, map_div₀]⟩
  have hφ_symm_maps_N : ∀ y : RationalGroupField ℚ N, ∃ x : RationalGroupField ℚ M,
      φ.symm (rationalGroupFieldMap ℚ N.subtype_injective y) =
        rationalGroupFieldMap ℚ M.subtype_injective x := by
    intro y
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra ℚ N) y
    have hring : ∀ r : AddMonoidAlgebra ℚ N, ∃ x : RationalGroupField ℚ M,
        φ.symm (rationalGroupFieldMap ℚ N.subtype_injective
            (algebraMap (AddMonoidAlgebra ℚ N) (RationalGroupField ℚ N) r)) =
          rationalGroupFieldMap ℚ M.subtype_injective x := fun r ↦ by
      refine ⟨∑ n ∈ r.coeff.support,
        ((r.coeff n * ((cM (θ.symm n))⁻¹ : ℚˣ) : ℚ) : RationalGroupField ℚ M) *
          monomial ℚ (θ.symm n), ?_⟩
      conv_lhs => rw [addMonoidAlgebra_eq_sum_single r]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [algebraMap_single_eq_scalar_mul_monomial, map_mul, rationalGroupFieldMap_scalar,
        rationalGroupFieldMap_monomial, map_mul, algebraMap_rat_eq_ratCast' _ (r.coeff n),
        map_ratCast, map_mul, map_ratCast, rationalGroupFieldMap_monomial, Rat.cast_mul,
        mul_assoc]
      congr 1
      apply φ.injective
      rw [φ.apply_symm_apply, map_mul, map_ratCast, AddSubgroup.coe_subtype,
        AddSubgroup.coe_subtype, hM_eq (θ.symm n),
        algebraMap_rat_eq_ratCast' _ (cM (θ.symm n) : ℚ)]
      have hθs : θVal (θ.symm n) = n.1 := congrArg Subtype.val (θ.apply_symm_apply n)
      have hc : (((cM (θ.symm n))⁻¹ : ℚˣ) : RationalGroupField ℚ H) *
          ((cM (θ.symm n) : ℚ) : RationalGroupField ℚ H) = 1 := by
        rw [← Rat.cast_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (cM (θ.symm n)).ne_zero,
          Rat.cast_one]
      rw [hθs, ← mul_assoc, hc, one_mul]
    obtain ⟨xa, hxa⟩ := hring a
    obtain ⟨xb, hxb⟩ := hring b
    exact ⟨xa / xb, by rw [map_div₀, map_div₀, hxa, hxb, map_div₀]⟩
  choose φ₀Fun hφ₀_spec using hφ_maps_M
  let ιM := rationalGroupFieldMap ℚ M.subtype_injective
  let ιN := rationalGroupFieldMap ℚ N.subtype_injective
  let hφ₀_hom : RationalGroupField ℚ M →+* RationalGroupField ℚ N :=
    { toFun := φ₀Fun
      map_one' := ιN.injective (by rw [← hφ₀_spec 1, map_one, map_one, map_one])
      map_mul' := fun x y ↦ ιN.injective (by
        rw [← hφ₀_spec (x * y), map_mul, map_mul, map_mul, hφ₀_spec x, hφ₀_spec y])
      map_zero' := ιN.injective (by rw [← hφ₀_spec 0, map_zero, map_zero, map_zero])
      map_add' := fun x y ↦ ιN.injective (by
        rw [← hφ₀_spec (x + y), map_add, map_add, map_add, hφ₀_spec x, hφ₀_spec y]) }
  have hφ₀_surj : Surjective hφ₀_hom := fun y ↦ by
    obtain ⟨x, hx⟩ := hφ_symm_maps_N y
    refine ⟨x, ιN.injective ?_⟩
    change ιN (φ₀Fun x) = ιN y
    rw [← hφ₀_spec x, ← hx, φ.apply_symm_apply]
  let φ₀ : RationalGroupField ℚ M ≃+* RationalGroupField ℚ N :=
    RingEquiv.ofBijective hφ₀_hom ⟨hφ₀_hom.injective, hφ₀_surj⟩
  -- Step 5: Compare relative transcendence degrees to deduce `|I| = |J|`.
  have htrdeg :
      Cardinal.lift.{v} (Algebra.trdeg (RationalGroupField ℚ M) (RationalGroupField ℚ G)) =
        Cardinal.lift.{u} (Algebra.trdeg (RationalGroupField ℚ N) (RationalGroupField ℚ H)) :=
    trdeg_eq_of_ringEquiv_of_map_eq φ φ₀ fun x ↦ by
      have hcoe : φ₀ x = φ₀Fun x := rfl
      rw [hcoe, algebraMap_rationalGroupFieldSubgroup, algebraMap_rationalGroupFieldSubgroup]
      exact hφ₀_spec x
  rw [trdeg_rationalGroupField_rat_eq_quotientRatRank M,
    trdeg_rationalGroupField_rat_eq_quotientRatRank N,
    quotientRatRank_eq_cardinalMk_of_basis M bI,
    quotientRatRank_eq_cardinalMk_of_basis N bJ] at htrdeg
  obtain ⟨eIJ⟩ := Cardinal.lift_mk_eq.{u, v, 0}.mp htrdeg
  -- Step 6: Assemble `G ≃+ M × ℤ^{(I)} ≃+ N × ℤ^{(J)} ≃+ H`.
  let eFinsupp : (I →₀ ℤ) ≃+ (J →₀ ℤ) := Finsupp.domCongr eIJ
  exact ⟨eG.trans ((AddEquiv.prodCongr θ eFinsupp).trans eH.symm)⟩

end TwoFrameReconstruction

/-- **Theorem 1.1 (`thm:intro-main`, Reconstruction theorem)**:
For all torsion-free abelian groups `G` and `H`,
`K_ℚ(G) ≃+* K_ℚ(H) ↔ G ≃+ H`.
The field isomorphism is not assumed to preserve either group algebra or its standard monomials. -/
theorem reconstruction_iff (G : Type u) (H : Type v) [AddCommGroup G] [IsAddTorsionFree G]
    [AddCommGroup H] [IsAddTorsionFree H] :
    Nonempty (RationalGroupField ℚ G ≃+* RationalGroupField ℚ H) ↔ Nonempty (G ≃+ H) :=
  ⟨fun ⟨φ⟩ ↦ two_frame_reconstruction φ, fun ⟨e⟩ ↦ ⟨rationalGroupFieldEquiv ℚ e⟩⟩

/-! ### Section 6: Stabilization and Rickard's Example -/

section Applications

/-- Fraction-field formulation of Corollary 6.1:
`Frac(K_ℚ(G)[X_i : i ∈ I]) ≃+* Frac(K_ℚ(H)[Y_j : j ∈ J]) ↔ G × ℤ^{(I)} ≃+ H × ℤ^{(J)}`. -/
theorem stabilization_profile_fractionRing_iff
    (G : Type u₁) (H : Type u₂) (I : Type v₁) (J : Type v₂)
    [AddCommGroup G] [IsAddTorsionFree G] [AddCommGroup H] [IsAddTorsionFree H] :
    Nonempty (FractionRing (MvPolynomial I (RationalGroupField ℚ G)) ≃+*
      FractionRing (MvPolynomial J (RationalGroupField ℚ H))) ↔
      Nonempty (G × (I →₀ ℤ) ≃+ H × (J →₀ ℤ)) := by
  let e₁ := rationalGroupFieldProdFinsuppEquiv ℚ G I
  let e₂ := rationalGroupFieldProdFinsuppEquiv ℚ H J
  rw [← reconstruction_iff (G × (I →₀ ℤ)) (H × (J →₀ ℤ))]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨(e₁.trans ψ).trans e₂.symm⟩, fun ⟨φ⟩ ↦ ⟨(e₁.symm.trans φ).trans e₂⟩⟩

/-- **Corollary 6.1 (`cor:stabilization`, Exact stabilization profile)**:
Let `G, H` be torsion-free abelian groups and let `I, J` be arbitrary index sets. For algebraically
independent families `(t_i)_{i ∈ I}` over `K_ℚ(G)` and `(u_j)_{j ∈ J}` over `K_ℚ(H)`,
`K_ℚ(G)(t_i : i ∈ I) ≃+* K_ℚ(H)(u_j : j ∈ J) ↔ G × ℤ^{(I)} ≃+ H × ℤ^{(J)}`. -/
theorem stabilization_profile_iff
    {G : Type u₁} {H : Type u₂} {I : Type v₁} {J : Type v₂} {E₁ : Type w₁} {E₂ : Type w₂}
    [AddCommGroup G] [IsAddTorsionFree G] [AddCommGroup H] [IsAddTorsionFree H]
    [Field E₁] [Algebra (RationalGroupField ℚ G) E₁]
    [Field E₂] [Algebra (RationalGroupField ℚ H) E₂]
    {t : I → E₁} (ht : AlgebraicIndependent (RationalGroupField ℚ G) t)
    {u : J → E₂} (hu : AlgebraicIndependent (RationalGroupField ℚ H) u) :
    Nonempty (IntermediateField.adjoin (RationalGroupField ℚ G) (Set.range t) ≃+*
      IntermediateField.adjoin (RationalGroupField ℚ H) (Set.range u)) ↔
      Nonempty (G × (I →₀ ℤ) ≃+ H × (J →₀ ℤ)) := by
  let e₁ := (intermediateFieldAdjoinEquivFractionRingMvPolynomial ht).toRingEquiv
  let e₂ := (intermediateFieldAdjoinEquivFractionRingMvPolynomial hu).toRingEquiv
  rw [← stabilization_profile_fractionRing_iff G H I J]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨(e₁.symm.trans ψ).trans e₂⟩, fun ⟨φ⟩ ↦ ⟨(e₁.trans φ).trans e₂.symm⟩⟩

/-- **Corollary 6.2 (`cor:field-example`, Dimension-two field stabilization, abstract version)**:
For `F = K_ℚ(A)` (where `A = RickardGroup`) and any algebraically independent pair `x, y` over `F`
in a field extension `E`, `F ≃+* F(x, y)` while `F ≇ F(x)`. -/
theorem dimension_two_field_stabilization
    {E : Type u} [Field E] [Algebra (RationalGroupField ℚ RickardGroup) E]
    {x y : E} (hxy : AlgebraicIndependent (RationalGroupField ℚ RickardGroup) ![x, y]) :
    Nonempty (RationalGroupField ℚ RickardGroup ≃+*
      IntermediateField.adjoin (RationalGroupField ℚ RickardGroup) ({x, y} : Set E)) ∧
    ¬ Nonempty (RationalGroupField ℚ RickardGroup ≃+*
      IntermediateField.adjoin (RationalGroupField ℚ RickardGroup) ({x} : Set E)) := by
  let F := RationalGroupField ℚ RickardGroup
  have hrange2 : Set.range (![x, y] : Fin 2 → E) = ({x, y} : Set E) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hx : AlgebraicIndependent F (![x] : Fin 1 → E) := by
    have hinj : Injective (fun _ : Fin 1 ↦ (0 : Fin 2)) := fun a b _ ↦ Subsingleton.elim a b
    have hcomp := hxy.comp (fun _ : Fin 1 ↦ (0 : Fin 2)) hinj
    have heq : (![x, y] ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = (![x] : Fin 1 → E) := by
      funext i
      fin_cases i
      rfl
    rwa [heq] at hcomp
  have hrange1 : Set.range (![x] : Fin 1 → E) = ({x} : Set E) := by
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  have hEmpty : AlgebraicIndependent F (Empty.elim : Empty → E) :=
    algebraicIndependent_empty_type
  have hF_equiv_empty : F ≃+* IntermediateField.adjoin F (Set.range (Empty.elim : Empty → E)) := by
    have hbot : IntermediateField.adjoin F (Set.range (Empty.elim : Empty → E)) = ⊥ := by
      rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
    exact (IntermediateField.botEquiv F E).symm.toRingEquiv.trans
      (IntermediateField.equivOfEq hbot.symm).toRingEquiv
  have hEmptyProd : RickardGroup ≃+ RickardGroup × (Empty →₀ ℤ) :=
    { toFun := fun a ↦ (a, 0)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 f)
      map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm }
  constructor
  · rw [← hrange2]
    have hstab : Nonempty (IntermediateField.adjoin F (Set.range (Empty.elim : Empty → E)) ≃+*
        IntermediateField.adjoin F (Set.range (![x, y] : Fin 2 → E))) :=
      (stabilization_profile_iff hEmpty hxy).mpr
        ⟨hEmptyProd.symm.trans rickardGroupEquivProdFinsuppFinTwo⟩
    obtain ⟨ψ⟩ := hstab
    exact ⟨hF_equiv_empty.trans ψ⟩
  · rw [← hrange1]
    rintro ⟨ψ⟩
    have hstab : Nonempty (IntermediateField.adjoin F (Set.range (Empty.elim : Empty → E)) ≃+*
        IntermediateField.adjoin F (Set.range (![x] : Fin 1 → E))) :=
      ⟨hF_equiv_empty.symm.trans ψ⟩
    obtain ⟨e⟩ := (stabilization_profile_iff hEmpty hx).mp hstab
    exact not_nonempty_rickardGroup_addEquiv_prod_finsupp_fin_one ⟨hEmptyProd.trans e⟩

/-- **Corollary 6.2 (`cor:field-example`, Dimension-two field stabilization, `RatFunc` version)**:
For `F = K_ℚ(A)` where `A` is Rickard's bounded-sequence group,
`F ≃+* (F(X))(Y)` while `F ≇ F(X)`. -/
theorem dimension_two_field_stabilization_ratFunc :
    Nonempty (RationalGroupField ℚ RickardGroup ≃+*
      RatFunc (RatFunc (RationalGroupField ℚ RickardGroup))) ∧
    ¬ Nonempty (RationalGroupField ℚ RickardGroup ≃+*
      RatFunc (RationalGroupField ℚ RickardGroup)) := by
  let F := RationalGroupField ℚ RickardGroup
  let e₂ : RationalGroupField ℚ (RickardGroup × (Fin 2 →₀ ℤ)) ≃+* RatFunc (RatFunc F) :=
    (rationalGroupFieldProdFinsuppEquiv ℚ RickardGroup (Fin 2)).trans
      (fractionRingMvPolynomialFinTwoEquivRatFunc F)
  let e₁ : RationalGroupField ℚ (RickardGroup × (Fin 1 →₀ ℤ)) ≃+* RatFunc F :=
    (rationalGroupFieldProdFinsuppEquiv ℚ RickardGroup (Fin 1)).trans
      (fractionRingMvPolynomialFinOneEquivRatFunc F)
  constructor
  · exact ⟨(rationalGroupFieldEquiv ℚ rickardGroupEquivProdFinsuppFinTwo).trans e₂⟩
  · rintro ⟨φ⟩
    have hfield : Nonempty (F ≃+* RationalGroupField ℚ (RickardGroup × (Fin 1 →₀ ℤ))) :=
      ⟨φ.trans e₁.symm⟩
    exact not_nonempty_rickardGroup_addEquiv_prod_finsupp_fin_one
      ((reconstruction_iff RickardGroup (RickardGroup × (Fin 1 →₀ ℤ))).mp hfield)

/-- Explicit existential witness for Corollary 6.2: there exists a field `F` satisfying
`F ≃+* (F(X))(Y)` and `F ≇ F(X)`. -/
theorem exists_field_equiv_ratFunc_two_not_one :
    ∃ (F : Type) (_ : Field F),
      Nonempty (F ≃+* RatFunc (RatFunc F)) ∧ ¬ Nonempty (F ≃+* RatFunc F) :=
  ⟨RationalGroupField ℚ RickardGroup, inferInstance, dimension_two_field_stabilization_ratFunc⟩

end Applications

end Papers.arxiv_2608_10381
