module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.GlobalAutomorphism
public import Papers.arxiv_2608_03254.GroupObstruction

/-!
# Main Theorem, Failure of `(ZC2)` and `(ZC3)`, and Pointwise Rational Conjugacy

This module formalizes Sections 7, 8, and 1 of Brecht F. Verbeken's paper (`arXiv:2608.03254v1`)
under standard Lean axioms:
1. Quotient descent for central ring automorphisms (`central_descends_quotient`), characteristic
   invariance of `M = O₅(G_r)` and `N = O₃(G_r)`, and the absence of a Zassenhaus factorization
   for `alphaAut r` (`alphaAut_not_hasZassenhausFactorization`).
2. The normalized group basis `Y_r = alphaAut r (G_r)` (`groupBasisY`), its rational
   nonconjugacy into `G_r` (`groupBasisY_not_ratConj_subgroup`), and the resulting refutations of
   `(ZC2)` and `(ZC3)` on `VerbekenGroup r` (`not_satisfiesZC2_verbekenGroup`,
   `not_satisfiesZC3_verbekenGroup`).
3. The main theorem (`verbeken_main_properties`, `verbeken_main_theorem`), class-level refutations
   for finite cyclic-by-abelian groups (`exists_finite_cyclicByAbelian_not_satisfiesZC2`,
   `exists_finite_cyclicByAbelian_not_satisfiesZC3`), the smallest admissible parameter `r = 7`
   (`min_admissible_parameter`, `verbeken_smallest_member`), and an unconditional elementary proof
   of pointwise rational conjugacy (`groupBasisY_pointwise_ratConj`,
   `cor_pointwise_rational_conjugacy`) via the three-corner central-idempotent decomposition of
   `ℚ[G_r]`.

## Main declarations

- `Papers.«arxiv-2608.03254».isCentral_of_intertwines_quotient`,
  `Papers.«arxiv-2608.03254».central_descends_quotient`,
  `Papers.«arxiv-2608.03254».mSubgroup_characteristic`,
  `Papers.«arxiv-2608.03254».nSubgroup_characteristic`,
  `Papers.«arxiv-2608.03254».inducedAutG3`, `Papers.«arxiv-2608.03254».inducedAutG5`,
  `Papers.«arxiv-2608.03254».inducedAutH`,
  `Papers.«arxiv-2608.03254».alphaAut_not_hasZassenhausFactorization`.
- `Papers.«arxiv-2608.03254».groupBasisY`, `Papers.«arxiv-2608.03254».isGroupBasis_groupBasisY`,
  `Papers.«arxiv-2608.03254».groupBasisYMulEquiv`, `Papers.«arxiv-2608.03254».natCard_groupBasisY`,
  `Papers.«arxiv-2608.03254».groupBasisY_not_ratConj_subgroup`,
  `Papers.«arxiv-2608.03254».groupBasisY_not_ratConj_to_ratGroupSubgroup`,
  `Papers.«arxiv-2608.03254».not_satisfiesZC2_verbekenGroup`,
  `Papers.«arxiv-2608.03254».not_satisfiesZC3_verbekenGroup`.
- `Papers.«arxiv-2608.03254».verbeken_main_properties`,
  `Papers.«arxiv-2608.03254».verbeken_main_theorem`,
  `Papers.«arxiv-2608.03254».exists_finite_cyclicByAbelian_not_satisfiesZC2`,
  `Papers.«arxiv-2608.03254».exists_finite_cyclicByAbelian_not_satisfiesZC3`,
  `Papers.«arxiv-2608.03254».min_admissible_parameter`,
  `Papers.«arxiv-2608.03254».verbeken_smallest_member`,
  `Papers.«arxiv-2608.03254».groupBasisY_pointwise_ratConj`,
  `Papers.«arxiv-2608.03254».cor_pointwise_rational_conjugacy`.

## Source correspondence (`arXiv:2608.03254v1`)

- Section 7, `\label{lem:centraldescends}`: `isCentral_of_intertwines_quotient`,
  `central_descends_quotient`.
- Section 7, `\label{prop:nofactorization}`: `mSubgroup_characteristic`,
  `nSubgroup_characteristic`, `inducedAutG3`, `inducedAutG5`, `inducedAutH`,
  `alphaAut_not_hasZassenhausFactorization`.
- Section 8, `\eqref{eq:Y}`: `groupBasisY`, `isGroupBasis_groupBasisY`, `groupBasisYMulEquiv`,
  `natCard_groupBasisY`.
- Section 8, `\label{prop:notconjugate}`: `groupBasisY_not_ratConj_subgroup`,
  `groupBasisY_not_ratConj_to_ratGroupSubgroup`, `not_satisfiesZC2_verbekenGroup`,
  `not_satisfiesZC3_verbekenGroup`.
- Section 1, `\label{thm:main}`: `verbeken_main_properties`, `verbeken_main_theorem`,
  `exists_finite_cyclicByAbelian_not_satisfiesZC2`,
  `exists_finite_cyclicByAbelian_not_satisfiesZC3`.
- Section 8, `\label{rem:minimalfamily}`: `min_admissible_parameter`, `verbeken_smallest_member`.
- Section 1, `\label{cor:pointwise}`: `groupBasisY_pointwise_ratConj`,
  `cor_pointwise_rational_conjugacy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03254

open MonoidAlgebra
open scoped TensorProduct

/-! ### 1. Section 7 — Absence of a Zassenhaus Factorization -/

private noncomputable def liftRingEquivOfKerPreserving {A B : Type*} [Ring A] [Ring B]
    (π : A →+* B) (hπ : Function.Surjective π) (χ : A ≃+* A)
    (hker : ∀ a : A, π a = 0 ↔ π (χ a) = 0) :
    { χBar : B ≃+* B // ∀ a : A, π (χ a) = χBar (π a) } := by
  have hker_symm (a : A) : π a = 0 ↔ π (χ.symm a) = 0 := by
    simpa [χ.apply_symm_apply] using (hker (χ.symm a)).symm
  have hwd (a₁ a₂ : A) (h : π a₁ = π a₂) : π (χ a₁) = π (χ a₂) := by
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    rw [← map_sub]; exact (hker (a₁ - a₂)).mp h
  have hwd_symm (a₁ a₂ : A) (h : π a₁ = π a₂) : π (χ.symm a₁) = π (χ.symm a₂) := by
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    rw [← map_sub]; exact (hker_symm (a₁ - a₂)).mp h
  let f : B → B := fun b ↦ π (χ (Classical.choose (hπ b)))
  let g : B → B := fun b ↦ π (χ.symm (Classical.choose (hπ b)))
  have hf (a : A) : f (π a) = π (χ a) := hwd _ _ (Classical.choose_spec (hπ (π a)))
  have hg (a : A) : g (π a) = π (χ.symm a) := hwd_symm _ _ (Classical.choose_spec (hπ (π a)))
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun b ↦ by
      obtain ⟨a, rfl⟩ := hπ b; rw [hf, hg, χ.symm_apply_apply]
    right_inv := fun b ↦ by
      obtain ⟨a, rfl⟩ := hπ b; rw [hg, hf, χ.apply_symm_apply]
    map_mul' := fun b₁ b₂ ↦ by
      obtain ⟨a₁, rfl⟩ := hπ b₁; obtain ⟨a₂, rfl⟩ := hπ b₂
      rw [← map_mul, hf, hf, hf, map_mul, map_mul]
    map_add' := fun b₁ b₂ ↦ by
      obtain ⟨a₁, rfl⟩ := hπ b₁; obtain ⟨a₂, rfl⟩ := hπ b₂
      rw [← map_add, hf, hf, hf, map_add, map_add] }, fun a ↦ (hf a).symm⟩

/-- Direct quotient descent of centrality along `QuotientGroup.mk' K`
(`\label{lem:centraldescends}`). -/
theorem isCentral_of_intertwines_quotient {X : Type*} [Group X] [Finite X]
    (K : Subgroup X) [K.Normal] {χ : MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ X}
    {χBar : MonoidAlgebra ℤ (X ⧸ K) ≃+* MonoidAlgebra ℤ (X ⧸ K)} (hχ : χ.IsCentral)
    (hintertwine : ∀ a : MonoidAlgebra ℤ X,
      mapDomainRingHom ℤ (QuotientGroup.mk' K) (χ a) =
        χBar (mapDomainRingHom ℤ (QuotientGroup.mk' K) a)) :
    χBar.IsCentral :=
  MonoidAlgebra.isCentral_quotientAut K hχ hintertwine

/-- Kernel-preserving quotient descent (`\label{lem:centraldescends}`): if `χ ∈ Aut(ℤ[X])` is
central and preserves the kernel of `ℤ[X] → ℤ[X/K]`, then there is a unique induced automorphism
`χBar ∈ Aut(ℤ[X/K])` intertwining with `χ`, and `χBar` is central. -/
theorem central_descends_quotient {X : Type*} [Group X] [Finite X] (K : Subgroup X) [K.Normal]
    {χ : MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ X} (hχ : χ.IsCentral)
    (hker : ∀ a : MonoidAlgebra ℤ X,
      mapDomainRingHom ℤ (QuotientGroup.mk' K) a = 0 ↔
        mapDomainRingHom ℤ (QuotientGroup.mk' K) (χ a) = 0) :
    ∃! χBar : MonoidAlgebra ℤ (X ⧸ K) ≃+* MonoidAlgebra ℤ (X ⧸ K),
      (∀ a : MonoidAlgebra ℤ X,
        mapDomainRingHom ℤ (QuotientGroup.mk' K) (χ a) =
          χBar (mapDomainRingHom ℤ (QuotientGroup.mk' K) a)) ∧
      χBar.IsCentral := by
  have hsurj : Function.Surjective (mapDomainRingHom ℤ (QuotientGroup.mk' K)) :=
    mapDomainRingHom_surjective_of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  obtain ⟨χBar, hχBar⟩ := liftRingEquivOfKerPreserving
    (mapDomainRingHom ℤ (QuotientGroup.mk' K)) hsurj χ hker
  refine ⟨χBar, ⟨hχBar, isCentral_of_intertwines_quotient K hχ hχBar⟩, ?_⟩
  rintro χ' ⟨hχ', -⟩
  refine RingEquiv.ext fun y ↦ ?_
  obtain ⟨a, rfl⟩ := hsurj y
  rw [← hχ', hχBar]

private lemma isCentral_of_intertwines_surjHom {X Y : Type*} [Group X] [Finite X] [Group Y]
    (p : X →* Y) (hp : Function.Surjective p)
    {χ : MonoidAlgebra ℤ X ≃+* MonoidAlgebra ℤ X}
    {χY : MonoidAlgebra ℤ Y ≃+* MonoidAlgebra ℤ Y} (hχ : χ.IsCentral)
    (hintertwine : ∀ a : MonoidAlgebra ℤ X,
      mapDomainRingHom ℤ p (χ a) = χY (mapDomainRingHom ℤ p a)) :
    χY.IsCentral := by
  let e : (X ⧸ p.ker) ≃* Y := QuotientGroup.quotientKerEquivOfSurjective p hp
  let E : MonoidAlgebra ℤ (X ⧸ p.ker) ≃+* MonoidAlgebra ℤ Y := mapDomainRingEquiv ℤ e
  let χQ : MonoidAlgebra ℤ (X ⧸ p.ker) ≃+* MonoidAlgebra ℤ (X ⧸ p.ker) :=
    E.trans (χY.trans E.symm)
  have hcomp (a : MonoidAlgebra ℤ X) :
      E (mapDomainRingHom ℤ (QuotientGroup.mk' p.ker) a) = mapDomainRingHom ℤ p a := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single g c =>
      simp only [E, mapDomainRingHom_apply, mapDomain_single, mapDomainRingEquiv_single]
      change single (e (QuotientGroup.mk g)) c = single (p g) c
      rfl
  have hχQ_int (a : MonoidAlgebra ℤ X) :
      mapDomainRingHom ℤ (QuotientGroup.mk' p.ker) (χ a) =
        χQ (mapDomainRingHom ℤ (QuotientGroup.mk' p.ker) a) := by
    apply E.injective
    change E (mapDomainRingHom ℤ (QuotientGroup.mk' p.ker) (χ a)) =
      E (E.symm (χY (E (mapDomainRingHom ℤ (QuotientGroup.mk' p.ker) a))))
    rw [E.apply_symm_apply, hcomp, hcomp, hintertwine]
  have hχQ : χQ.IsCentral := isCentral_of_intertwines_quotient p.ker hχ hχQ_int
  rw [RingEquiv.isCentral_iff]; intro z hz
  have hEz : E.symm z ∈ Set.center (MonoidAlgebra ℤ (X ⧸ p.ker)) :=
    (MulEquivClass.apply_mem_center_iff E.symm).mpr hz
  have hfix := RingEquiv.isCentral_iff.mp hχQ (E.symm z) hEz
  have hfix' := congrArg E hfix
  simpa [χQ] using hfix'

/-- For `Nat.Coprime r 30`, `M = O₅(G_r)` is characteristic in `VerbekenGroup r`. -/
theorem mSubgroup_characteristic {r : ℕ} (hcop : Nat.Coprime r 30) :
    (mSubgroup r).Characteristic :=
  characteristic_mSubgroup hcop

/-- For `Nat.Coprime r 30`, `N = O₃(G_r)` is characteristic in `VerbekenGroup r`. -/
theorem nSubgroup_characteristic {r : ℕ} (hcop : Nat.Coprime r 30) :
    (nSubgroup r).Characteristic :=
  characteristic_nSubgroup hcop

private lemma map_eq_of_characteristic {G : Type*} [Group G] {K : Subgroup G}
    (hK : K.Characteristic) (τ : MulAut G) : K.map τ.toMonoidHom = K := by
  ext x
  rw [Subgroup.mem_map_equiv]
  have h := hK.fixed τ.symm
  exact show τ.symm x ∈ K ↔ x ∈ K from by
    simpa [Subgroup.mem_comap] using congrArg (x ∈ ·) h

/-- For `Nat.Coprime r 30`, `M N` is characteristic in `VerbekenGroup r`. -/
theorem mnSubgroup_characteristic {r : ℕ} (hcop : Nat.Coprime r 30) :
    (mnSubgroup r).Characteristic := by
  rw [mnSubgroup_def]
  exact Subgroup.characteristic_iff_comap_eq.mpr fun φ ↦ by
    have hmap : (mSubgroup r ⊔ nSubgroup r).map φ.toMonoidHom = mSubgroup r ⊔ nSubgroup r := by
      rw [Subgroup.map_sup, map_eq_of_characteristic (mSubgroup_characteristic hcop) φ,
        map_eq_of_characteristic (nSubgroup_characteristic hcop) φ]
    ext x
    have hx := congrArg (φ x ∈ ·) hmap
    simpa [Subgroup.mem_map_equiv, Subgroup.mem_comap] using hx.symm

/-- Automorphism of `G₃ = G_r / M` induced by `τ : MulAut (VerbekenGroup r)` when `(r, 30) = 1`. -/
noncomputable def inducedAutG3 {r : ℕ} (hcop : Nat.Coprime r 30)
    (τ : MulAut (VerbekenGroup r)) : MulAut (G3Group r) :=
  (quotientMSubgroupEquivG3 r).symm.trans <|
    (QuotientGroup.congr (mSubgroup r) (mSubgroup r) τ
      (map_eq_of_characteristic (mSubgroup_characteristic hcop) τ)).trans
      (quotientMSubgroupEquivG3 r)

@[simp] theorem toG3Hom_inducedAutG3 {r : ℕ} (hcop : Nat.Coprime r 30)
    (τ : MulAut (VerbekenGroup r)) (g : VerbekenGroup r) :
    inducedAutG3 hcop τ (toG3Hom r g) = toG3Hom r (τ g) := by
  rw [← quotientMSubgroupEquivG3_mk, inducedAutG3, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]
  exact quotientMSubgroupEquivG3_mk r (τ g)

/-- Automorphism of `G₅ = G_r / N` induced by `τ : MulAut (VerbekenGroup r)` when `(r, 30) = 1`. -/
noncomputable def inducedAutG5 {r : ℕ} (hcop : Nat.Coprime r 30)
    (τ : MulAut (VerbekenGroup r)) : MulAut (G5Group r) :=
  (quotientNSubgroupEquivG5 r).symm.trans <|
    (QuotientGroup.congr (nSubgroup r) (nSubgroup r) τ
      (map_eq_of_characteristic (nSubgroup_characteristic hcop) τ)).trans
      (quotientNSubgroupEquivG5 r)

@[simp] theorem toG5Hom_inducedAutG5 {r : ℕ} (hcop : Nat.Coprime r 30)
    (τ : MulAut (VerbekenGroup r)) (g : VerbekenGroup r) :
    inducedAutG5 hcop τ (toG5Hom r g) = toG5Hom r (τ g) := by
  rw [← quotientNSubgroupEquivG5_mk, inducedAutG5, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]
  exact quotientNSubgroupEquivG5_mk r (τ g)

/-- Automorphism of `H = G_r / MN` induced by `τ : MulAut (VerbekenGroup r)` when `(r, 30) = 1`. -/
noncomputable def inducedAutH {r : ℕ} (hcop : Nat.Coprime r 30)
    (τ : MulAut (VerbekenGroup r)) : MulAut (HGroup r) :=
  (quotientMNSubgroupEquivH r).symm.trans <|
    (QuotientGroup.congr (mnSubgroup r) (mnSubgroup r) τ
      (map_eq_of_characteristic (mnSubgroup_characteristic hcop) τ)).trans
      (quotientMNSubgroupEquivH r)

@[simp] theorem toHHom_inducedAutH {r : ℕ} (hcop : Nat.Coprime r 30)
    (τ : MulAut (VerbekenGroup r)) (g : VerbekenGroup r) :
    inducedAutH hcop τ (toHHom r g) = toHHom r (τ g) := by
  rw [← quotientMNSubgroupEquivH_mk, inducedAutH, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]
  exact quotientMNSubgroupEquivH_mk r (τ g)

theorem g3ToHHom_inducedAutG3 {r : ℕ} (hcop : Nat.Coprime r 30)
    (τ : MulAut (VerbekenGroup r)) (g3 : G3Group r) :
    g3ToHHom r (inducedAutG3 hcop τ g3) = inducedAutH hcop τ (g3ToHHom r g3) := by
  obtain ⟨g, rfl⟩ := toG3Hom_surjective r g3
  rw [toG3Hom_inducedAutG3, g3ToHHom_toG3Hom, g3ToHHom_toG3Hom, toHHom_inducedAutH]

theorem g5ToHHom_inducedAutG5 {r : ℕ} (hcop : Nat.Coprime r 30)
    (τ : MulAut (VerbekenGroup r)) (g5 : G5Group r) :
    g5ToHHom r (inducedAutG5 hcop τ g5) = inducedAutH hcop τ (g5ToHHom r g5) := by
  obtain ⟨g, rfl⟩ := toG5Hom_surjective r g5
  rw [toG5Hom_inducedAutG5, g5ToHHom_toG5Hom, g5ToHHom_toG5Hom, toHHom_inducedAutH]

private lemma mapDomainRingHom_mapDomainRingEquiv {R X Y : Type*} [Semiring R]
    [Group X] [Group Y] (p : X →* Y) (τX : MulAut X) (τY : MulAut Y)
    (h : ∀ x : X, p (τX x) = τY (p x)) (a : MonoidAlgebra R X) :
    mapDomainRingHom R p (mapDomainRingEquiv R τX a) =
      mapDomainRingEquiv R τY (mapDomainRingHom R p a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single x c => simp [mapDomainRingHom_apply, h]

private lemma mem_innerAut_of_surj_intertwine {X Y : Type*} [Group X] [Group Y]
    (p : X →* Y) (hp : Function.Surjective p) {φX : MulAut X} {φY : MulAut Y}
    (hφX : φX ∈ MulAut.innerAut X) (h : ∀ x : X, p (φX x) = φY (p x)) :
    φY ∈ MulAut.innerAut Y := by
  obtain ⟨x₀, hx₀⟩ := MulAut.mem_innerAut_iff.mp hφX
  rw [MulAut.mem_innerAut_iff]
  refine ⟨p x₀, MulEquiv.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hp y
  rw [← h x, ← hx₀, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- Absence of a Zassenhaus factorization (`\label{prop:nofactorization}`): for `r > 1` with
`Nat.Coprime r 30`, `alphaAut r` admits no Zassenhaus factorization. -/
theorem alphaAut_not_hasZassenhausFactorization {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    ¬ MonoidAlgebra.HasZassenhausFactorization (alphaAut r) := by
  have _ : NeZero r := ⟨by omega⟩
  intro hZ
  rcases MonoidAlgebra.hasZassenhausFactorization_iff.mp hZ with ⟨χ, τ, hχ, hα⟩
  let τ₃ : MulAut (G3Group r) := inducedAutG3 hcop τ
  let τ₅ : MulAut (G5Group r) := inducedAutG5 hcop τ
  let τH : MulAut (HGroup r) := inducedAutH hcop τ
  have hτ₃_map : ∀ a : IntG r,
      mapDomainRingHom ℤ (toG3Hom r) (mapDomainRingEquiv ℤ τ a) =
        mapDomainRingEquiv ℤ τ₃ (mapDomainRingHom ℤ (toG3Hom r) a) :=
    mapDomainRingHom_mapDomainRingEquiv (toG3Hom r) τ τ₃
      fun g ↦ (toG3Hom_inducedAutG3 hcop τ g).symm
  have hτ₅_map : ∀ a : IntG r,
      mapDomainRingHom ℤ (toG5Hom r) (mapDomainRingEquiv ℤ τ a) =
        mapDomainRingEquiv ℤ τ₅ (mapDomainRingHom ℤ (toG5Hom r) a) :=
    mapDomainRingHom_mapDomainRingEquiv (toG5Hom r) τ τ₅
      fun g ↦ (toG5Hom_inducedAutG5 hcop τ g).symm
  let χ₃ : MonoidAlgebra ℤ (G3Group r) ≃+* MonoidAlgebra ℤ (G3Group r) :=
    (mapDomainRingEquiv ℤ τ₃).symm.trans (betaAut r)
  let χ₅ : MonoidAlgebra ℤ (G5Group r) ≃+* MonoidAlgebra ℤ (G5Group r) :=
    (mapDomainRingEquiv ℤ τ₅).symm.trans (mapDomainRingEquiv ℤ (sigmaG5 r))
  have hχ_eq (b : IntG r) : χ (mapDomainRingEquiv ℤ τ b) = alphaAut r b := by
    rw [hα]; rfl
  have hχ₃_central : χ₃.IsCentral := by
    refine isCentral_of_intertwines_surjHom (toG3Hom r) (toG3Hom_surjective r) hχ fun a ↦ ?_
    obtain ⟨b, rfl⟩ := (mapDomainRingEquiv ℤ τ).surjective a
    rw [hχ_eq, mapDomainRingHom_toG3_alphaAut, hτ₃_map]
    change betaAut r _ = betaAut r ((mapDomainRingEquiv ℤ τ₃).symm (mapDomainRingEquiv ℤ τ₃ _))
    rw [RingEquiv.symm_apply_apply]
  have hχ₅_central : χ₅.IsCentral := by
    refine isCentral_of_intertwines_surjHom (toG5Hom r) (toG5Hom_surjective r) hχ fun a ↦ ?_
    obtain ⟨b, rfl⟩ := (mapDomainRingEquiv ℤ τ).surjective a
    rw [hχ_eq, mapDomainRingHom_toG5_alphaAut, hτ₅_map]
    change mapDomainRingEquiv ℤ (sigmaG5 r) _ =
      mapDomainRingEquiv ℤ (sigmaG5 r) ((mapDomainRingEquiv ℤ τ₅).symm (mapDomainRingEquiv ℤ τ₅ _))
    rw [RingEquiv.symm_apply_apply]
  have hE₃_eq : mapDomainRingEquiv ℤ τ₃ = (betaAut r).trans χ₃.symm := by
    refine RingEquiv.ext fun x ↦ ?_
    change mapDomainRingEquiv ℤ τ₃ x = χ₃.symm (betaAut r x)
    apply χ₃.injective; rw [χ₃.apply_symm_apply]
    change betaAut r ((mapDomainRingEquiv ℤ τ₃).symm (mapDomainRingEquiv ℤ τ₃ x)) = betaAut r x
    rw [RingEquiv.symm_apply_apply]
  have hτ₃_cls : τ₃ ∈ MulAut.classPreservingSubgroup (G3Group r) := by
    rw [← MonoidAlgebra.isCentral_mapDomainRingEquiv_iff, hE₃_eq]
    exact (isCentral_betaAut r).trans hχ₃_central.symm
  have hτ₃_inn : τ₃ ∈ MulAut.innerAut (G3Group r) :=
    (MulAut.OutAut.classPreservingSubgroup_eq_bot_iff.mp (outc_g3_eq_bot hr hcop)) τ₃ hτ₃_cls
  have hτH_inn : τH ∈ MulAut.innerAut (HGroup r) :=
    mem_innerAut_of_surj_intertwine (g3ToHHom r) (g3ToHHom_surjective r) hτ₃_inn
      (g3ToHHom_inducedAutG3 hcop τ)
  have hχ₅_eq : χ₅ = mapDomainRingEquiv ℤ (sigmaG5 r * τ₅⁻¹) := by
    refine RingEquiv.ext fun a ↦ ?_
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
    | single g c =>
      have hsymm : (mapDomainRingEquiv ℤ τ₅).symm (single g c) = single (τ₅.symm g) c :=
        (mapDomainRingEquiv ℤ τ₅).injective (by simp)
      change mapDomainRingEquiv ℤ (sigmaG5 r) ((mapDomainRingEquiv ℤ τ₅).symm (single g c)) = _
      rw [hsymm]; simp [MulAut.mul_apply]
  have hσ5_cls : sigmaG5 r * τ₅⁻¹ ∈ MulAut.classPreservingSubgroup (G5Group r) := by
    rw [← MonoidAlgebra.isCentral_mapDomainRingEquiv_iff, ← hχ₅_eq]; exact hχ₅_central
  have hσ5_inn : sigmaG5 r * τ₅⁻¹ ∈ MulAut.innerAut (G5Group r) :=
    (MulAut.OutAut.classPreservingSubgroup_eq_bot_iff.mp (outc_g5_eq_bot hr hcop)) _ hσ5_cls
  have hσH_intertwine (g5 : G5Group r) :
      g5ToHHom r ((sigmaG5 r * τ₅⁻¹) g5) = (sigmaH r * τH⁻¹) (g5ToHHom r g5) := by
    have hinv : g5ToHHom r (τ₅.symm g5) = τH.symm (g5ToHHom r g5) := by
      apply τH.injective
      rw [τH.apply_symm_apply, ← g5ToHHom_inducedAutG5 hcop τ (τ₅.symm g5), τ₅.apply_symm_apply]
    change g5ToHHom r (sigmaG5 r (τ₅.symm g5)) = sigmaH r (τH.symm (g5ToHHom r g5))
    rw [g5ToHHom_sigmaG5, hinv]
  have hσH_mul_inn : sigmaH r * τH⁻¹ ∈ MulAut.innerAut (HGroup r) :=
    mem_innerAut_of_surj_intertwine (g5ToHHom r) (g5ToHHom_surjective r) hσ5_inn hσH_intertwine
  have hσH_inn : sigmaH r ∈ MulAut.innerAut (HGroup r) := by
    have h := (MulAut.innerAut (HGroup r)).mul_mem hσH_mul_inn hτH_inn
    simpa [mul_assoc] using h
  exact sigmaH_not_mem_innerAut r hσH_inn

/-! ### 2. Section 8 — Group Basis `Y_r` and Failure of `(ZC2)` and `(ZC3)` -/

/-- Normalized group basis `Y_r = α_r(G_r) ≤ (ℤ[G_r])ˣ` (`\eqref{eq:Y}`). -/
noncomputable def groupBasisY (r : ℕ) : Subgroup (IntG r)ˣ :=
  MonoidAlgebra.imageGroupBasis (alphaAut r)

theorem groupBasisY_def (r : ℕ) :
    groupBasisY r = MonoidAlgebra.imageGroupBasis (alphaAut r) := by rfl

/-- `groupBasisY r` is a normalized group basis of `ℤ[G_r]` for `r ≠ 0`. -/
theorem isGroupBasis_groupBasisY (r : ℕ) [NeZero r] :
    MonoidAlgebra.IsGroupBasis (VerbekenGroup r) (groupBasisY r) :=
  MonoidAlgebra.isGroupBasis_imageGroupBasis (isAugmentationPreserving_alphaAut r)

/-- Canonical isomorphism `G_r ≃* Y_r`. -/
noncomputable def groupBasisYMulEquiv (r : ℕ) : VerbekenGroup r ≃* groupBasisY r :=
  MonoidAlgebra.imageGroupBasisMulEquiv (alphaAut r)

/-- Cardinality `|Y_r| = 480 * r` for `r ≠ 0`. -/
theorem natCard_groupBasisY (r : ℕ) [NeZero r] : Nat.card (groupBasisY r) = 480 * r := by
  rw [(Nat.card_congr (groupBasisYMulEquiv r).toEquiv).symm, natCard_verbekenGroup r]

/-- Rational nonconjugacy of `Y_r` (`\label{prop:notconjugate}`): no unit `x ∈ (ℚ[G_r])ˣ`
conjugates every element of `Y_r` into `G_r`. -/
theorem groupBasisY_not_ratConj_subgroup {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    ∀ x : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ,
      ¬ ∀ y ∈ groupBasisY r, ∃ g : VerbekenGroup r,
        x⁻¹ * MonoidAlgebra.intToRatUnitsHom (VerbekenGroup r) y * x =
          (MonoidAlgebra.of ℚ (VerbekenGroup r)).toHomUnits g := by
  have _ : NeZero r := ⟨by omega⟩
  intro x hx
  exact alphaAut_not_hasZassenhausFactorization hr hcop
    (MonoidAlgebra.hasZassenhausFactorization_of_imageGroupBasis_conj_le hx)

/-- Subgroup-conjugacy formulation of `\label{prop:notconjugate}`: `Y_r` is rationally conjugate
neither into nor onto `ratGroupSubgroup (VerbekenGroup r)`. -/
theorem groupBasisY_not_ratConj_to_ratGroupSubgroup {r : ℕ} (hr : 1 < r)
    (hcop : Nat.Coprime r 30) :
    (¬ ∃ x : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ,
      ((groupBasisY r).map (MonoidAlgebra.intToRatUnitsHom (VerbekenGroup r))).map
        (MulAut.conj x⁻¹).toMonoidHom ≤ MonoidAlgebra.ratGroupSubgroup (VerbekenGroup r)) ∧
    (¬ ∃ x : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ,
      ((groupBasisY r).map (MonoidAlgebra.intToRatUnitsHom (VerbekenGroup r))).map
        (MulAut.conj x⁻¹).toMonoidHom = MonoidAlgebra.ratGroupSubgroup (VerbekenGroup r)) := by
  have hle : ¬ ∃ x : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ,
      ((groupBasisY r).map (MonoidAlgebra.intToRatUnitsHom (VerbekenGroup r))).map
        (MulAut.conj x⁻¹).toMonoidHom ≤ MonoidAlgebra.ratGroupSubgroup (VerbekenGroup r) := by
    rintro ⟨x, hx⟩
    exact groupBasisY_not_ratConj_subgroup hr hcop x
      ((MonoidAlgebra.forall_exists_conj_eq_toHomUnits_iff_map_le (groupBasisY r) x).mpr hx)
  exact ⟨hle, fun ⟨x, hx⟩ ↦ hle ⟨x, hx.le⟩⟩

/-- `(ZC2)` fails for `VerbekenGroup r` whenever `r > 1` and `Nat.Coprime r 30`. -/
theorem not_satisfiesZC2_verbekenGroup {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    ¬ MonoidAlgebra.SatisfiesZC2 (VerbekenGroup r) := by
  have _ : NeZero r := ⟨by omega⟩
  exact MonoidAlgebra.not_satisfiesZC2_of_not_hasZassenhausFactorization
    (isAugmentationPreserving_alphaAut r) (alphaAut_not_hasZassenhausFactorization hr hcop)

/-- `(ZC3)` fails for `VerbekenGroup r` whenever `r > 1` and `Nat.Coprime r 30`. -/
theorem not_satisfiesZC3_verbekenGroup {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    ¬ MonoidAlgebra.SatisfiesZC3 (VerbekenGroup r) := by
  have _ : NeZero r := ⟨by omega⟩
  exact MonoidAlgebra.not_satisfiesZC3_of_not_hasZassenhausFactorization
    (isAugmentationPreserving_alphaAut r) (alphaAut_not_hasZassenhausFactorization hr hcop)

/-! ### 3. Section 1 — Main Theorem, Smallest Member, and Unconditional Pointwise Conjugacy -/

/-- Concrete properties of `VerbekenGroup r` and `alphaAut r` (`\label{thm:main}`). -/
theorem verbeken_main_properties {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    MonoidAlgebra.IsAugmentationPreserving (alphaAut r) ∧
      Nat.card (VerbekenGroup r) = 480 * r ∧
      Nonempty (_root_.commutator (VerbekenGroup r) ≃* Multiplicative (ZMod (60 * r))) ∧
      Nonempty ((VerbekenGroup r ⧸ _root_.commutator (VerbekenGroup r)) ≃*
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
      Group.IsCyclicByAbelian (VerbekenGroup r) ∧
      ¬ MonoidAlgebra.HasZassenhausFactorization (alphaAut r) ∧
      MonoidAlgebra.IsGroupBasis (VerbekenGroup r) (groupBasisY r) ∧
      ¬ MonoidAlgebra.SatisfiesZC2 (VerbekenGroup r) ∧
      ¬ MonoidAlgebra.SatisfiesZC3 (VerbekenGroup r) := by
  have _ : NeZero r := ⟨by omega⟩
  exact ⟨isAugmentationPreserving_alphaAut r, natCard_verbekenGroup r,
    ⟨commutatorEquivCyclic hcop⟩, ⟨abelianizationQuotientEquiv hcop⟩,
    isCyclicByAbelian_verbekenGroup hcop, alphaAut_not_hasZassenhausFactorization hr hcop,
    isGroupBasis_groupBasisY r, not_satisfiesZC2_verbekenGroup hr hcop,
    not_satisfiesZC3_verbekenGroup hr hcop⟩

/-- **Main Theorem** (`\label{thm:main}`): for every `r > 1` with `Nat.Coprime r 30`, there exists
a finite cyclic-by-abelian group `G` of order `480r` with `G' ≃* C_{60r}`, `G/G' ≃* C₂³`, and an
augmentation-preserving automorphism `α ∈ Aut(ℤ[G])` without a Zassenhaus factorization whose
group basis `α(G)` refutes `(ZC2)` and `(ZC3)`. -/
theorem verbeken_main_theorem {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (α : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G),
      MonoidAlgebra.IsAugmentationPreserving α ∧
      Nat.card G = 480 * r ∧
      Nonempty (_root_.commutator G ≃* Multiplicative (ZMod (60 * r))) ∧
      Nonempty ((G ⧸ _root_.commutator G) ≃*
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
      Group.IsCyclicByAbelian G ∧
      ¬ MonoidAlgebra.HasZassenhausFactorization α ∧
      MonoidAlgebra.IsGroupBasis G (MonoidAlgebra.imageGroupBasis α) ∧
      ¬ MonoidAlgebra.SatisfiesZC2 G ∧
      ¬ MonoidAlgebra.SatisfiesZC3 G := by
  have _ : NeZero r := ⟨by omega⟩
  exact ⟨VerbekenGroup r, inferInstance, inferInstance, alphaAut r,
    verbeken_main_properties hr hcop⟩

/-- `(ZC2)` fails for the class of finite cyclic-by-abelian groups. -/
theorem exists_finite_cyclicByAbelian_not_satisfiesZC2 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Group.IsCyclicByAbelian G ∧ ¬ MonoidAlgebra.SatisfiesZC2 G :=
  ⟨VerbekenGroup 7, inferInstance, inferInstance,
    isCyclicByAbelian_verbekenGroup (by decide),
    not_satisfiesZC2_verbekenGroup (by decide) (by decide)⟩

/-- `(ZC3)` fails for the class of finite cyclic-by-abelian groups. -/
theorem exists_finite_cyclicByAbelian_not_satisfiesZC3 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Group.IsCyclicByAbelian G ∧ ¬ MonoidAlgebra.SatisfiesZC3 G :=
  ⟨VerbekenGroup 7, inferInstance, inferInstance,
    isCyclicByAbelian_verbekenGroup (by decide),
    not_satisfiesZC3_verbekenGroup (by decide) (by decide)⟩

/-- Smallest admissible parameter (`\label{rem:minimalfamily}`): `7` is the least integer `r > 1`
coprime to `30`. -/
theorem min_admissible_parameter :
    (∀ r : ℕ, 1 < r → Nat.Coprime r 30 → 7 ≤ r) ∧ 1 < 7 ∧ Nat.Coprime 7 30 := by
  refine ⟨fun r hr hcop ↦ ?_, by decide, by decide⟩
  by_contra hlt
  have hle : r ≤ 6 := by omega
  interval_cases r <;> simp_all [Nat.Coprime]

/-- Smallest member of the family (`\label{rem:minimalfamily}`): `G₇` has order `3360`, derived
subgroup `C₄₂₀`, is cyclic-by-abelian, and refutes `(ZC2)` and `(ZC3)`. -/
theorem verbeken_smallest_member :
    Nat.card (VerbekenGroup 7) = 3360 ∧
      Nonempty (_root_.commutator (VerbekenGroup 7) ≃* Multiplicative (ZMod 420)) ∧
      Group.IsCyclicByAbelian (VerbekenGroup 7) ∧
      ¬ MonoidAlgebra.SatisfiesZC2 (VerbekenGroup 7) ∧
      ¬ MonoidAlgebra.SatisfiesZC3 (VerbekenGroup 7) :=
  ⟨natCard_verbekenGroup 7, ⟨commutatorEquivCyclic (r := 7) (by decide)⟩,
    isCyclicByAbelian_verbekenGroup (by decide),
    not_satisfiesZC2_verbekenGroup (by decide) (by decide),
    not_satisfiesZC3_verbekenGroup (by decide) (by decide)⟩

/-! #### Three-corner central-idempotent decomposition and unconditional `\label{cor:pointwise}` -/

private noncomputable def ratE2 (r : ℕ) : MonoidAlgebra ℚ (VerbekenGroup r) :=
  (1 - ratEM r) * ratEN r

private lemma ratE2_mem_center (r : ℕ) :
    ratE2 r ∈ Set.center (MonoidAlgebra ℚ (VerbekenGroup r)) :=
  Set.mul_mem_center (sub_mem_center Set.one_mem_center (ratEM_mem_center r)) (ratEN_mem_center r)

private lemma ratE2_mul_self (r : ℕ) : ratE2 r * ratE2 r = ratE2 r := by
  have h1m : (1 - ratEM r) * (1 - ratEM r) = 1 - ratEM r := by simp [sub_mul, mul_sub]
  have hcm := _root_.Semigroup.mem_center_iff.mp
    (sub_mem_center Set.one_mem_center (ratEM_mem_center r)) (ratEN r)
  calc ratE2 r * ratE2 r
    _ = ((1 - ratEM r) * (1 - ratEM r)) * (ratEN r * ratEN r) := by
        simp only [ratE2, mul_assoc]; rw [← mul_assoc (ratEN r), hcm]; simp only [mul_assoc]
    _ = ratE2 r := by rw [h1m, ratEN_mul_self]; rfl

private lemma ratEM_mul_ratE2 (r : ℕ) : ratEM r * ratE2 r = 0 := by
  rw [ratE2, ← mul_assoc, mul_sub, mul_one, ratEM_mul_self, sub_self, zero_mul]

private lemma ratE2_mul_ratEM (r : ℕ) : ratE2 r * ratEM r = 0 := by
  rw [_root_.Semigroup.mem_center_iff.mp (ratEM_mem_center r) (ratE2 r), ratEM_mul_ratE2]

private lemma ratE2_mul_ratF (r : ℕ) : ratE2 r * ratF r = 0 := by
  rw [ratE2, mul_assoc, ratEN_mul_ratF, mul_zero]

private lemma ratF_mul_ratE2 (r : ℕ) : ratF r * ratE2 r = 0 := by
  rw [_root_.Semigroup.mem_center_iff.mp (ratE2_mem_center r) (ratF r), ratE2_mul_ratF]

private lemma ratEM_add_ratE2_add_ratF (r : ℕ) : ratEM r + ratE2 r + ratF r = 1 := by
  rw [ratE2, ratF_def, add_assoc, ← mul_add, add_sub_cancel, mul_one, add_sub_cancel]

private def sectionG3Hom (r : ℕ) : G3Group r →* VerbekenGroup r :=
  SemidirectProduct.map (MonoidHom.inr MGroup (NGroup × QGroup r)) (MonoidHom.id W)
    (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))

@[simp] private lemma toG3Hom_sectionG3Hom (r : ℕ) (g3 : G3Group r) :
    toG3Hom r (sectionG3Hom r g3) = g3 := by ext <;> simp [sectionG3Hom]

private def sectionG5Hom (r : ℕ) : G5Group r →* VerbekenGroup r :=
  SemidirectProduct.map
    { toFun := fun p ↦ (p.1, 1, p.2), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    (MonoidHom.id W) (w_hom_eq_of_gens _ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))

@[simp] private lemma toG5Hom_sectionG5Hom (r : ℕ) (g5 : G5Group r) :
    toG5Hom r (sectionG5Hom r g5) = g5 := by ext <;> simp [sectionG5Hom]

private lemma central_idem_mul_pair {R : Type*} [Ring R] {e : R} (hc : e ∈ Set.center R)
    (he : e * e = e) (a b : R) : e * (a * b) = (e * a) * (e * b) := by
  have hcm := _root_.Semigroup.mem_center_iff.mp hc
  calc e * (a * b) = (e * e) * (a * b) := by rw [he]
    _ = e * (e * a) * b := by simp only [mul_assoc]
    _ = e * (a * e) * b := by rw [hcm a]
    _ = (e * a) * (e * b) := by simp only [mul_assoc]

private noncomputable def g3ToRatCorner (r : ℕ) (a : MonoidAlgebra ℚ (G3Group r)) :
    MonoidAlgebra ℚ (VerbekenGroup r) :=
  ratEM r * mapDomainRingHom ℚ (sectionG3Hom r) a

private lemma g3ToRatCorner_mul (r : ℕ) (a b : MonoidAlgebra ℚ (G3Group r)) :
    g3ToRatCorner r (a * b) = g3ToRatCorner r a * g3ToRatCorner r b := by
  simp only [g3ToRatCorner, map_mul]
  exact central_idem_mul_pair (ratEM_mem_center r) (ratEM_mul_self r) _ _

private lemma g3ToRatCorner_mapDomain_toG3Hom (r : ℕ) (a : MonoidAlgebra ℚ (VerbekenGroup r)) :
    g3ToRatCorner r (mapDomainRingHom ℚ (toG3Hom r) a) = ratEM r * a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [g3ToRatCorner]
  | add _ _ ha hb => simp only [g3ToRatCorner, map_add, mul_add] at ha hb ⊢; rw [ha, hb]
  | single g q =>
    let s := sectionG3Hom r (toG3Hom r g)
    have hms : g * s⁻¹ ∈ mSubgroup r := by
      rw [← ker_toG3Hom, MonoidHom.mem_ker, map_mul, map_inv, toG3Hom_sectionG3Hom, mul_inv_cancel]
    have h1 : ratEM r * single (g * s⁻¹) (1 : ℚ) = ratEM r := by
      rw [ratEM_def, smul_mul_assoc,
        (_root_.Semigroup.mem_center_iff.mp
          (MonoidAlgebra.subgroupNorm_mem_center ℚ (mSubgroup r)) _).symm,
        MonoidAlgebra.single_mul_subgroupNorm hms]
    have hgs : single g q = single (g * s⁻¹) (1 : ℚ) * single s q := by
      rw [single_mul_single, one_mul, inv_mul_cancel_right]
    simp only [g3ToRatCorner, mapDomainRingHom_apply, mapDomain_single]
    rw [hgs, ← mul_assoc, h1]

private lemma ratEN_mul_eq_of_mapDomain_toG5Hom {r : ℕ}
    {a b : MonoidAlgebra ℚ (VerbekenGroup r)}
    (h : mapDomainRingHom ℚ (toG5Hom r) a = mapDomainRingHom ℚ (toG5Hom r) b) :
    ratEN r * a = ratEN r * b := by
  have hsec (x : MonoidAlgebra ℚ (VerbekenGroup r)) :
      ratEN r * mapDomainRingHom ℚ (sectionG5Hom r) (mapDomainRingHom ℚ (toG5Hom r) x) =
        ratEN r * x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, mul_add, ha, hb]
    | single g q =>
      let s := sectionG5Hom r (toG5Hom r g)
      have hns : g * s⁻¹ ∈ nSubgroup r := by
        rw [← ker_toG5Hom, MonoidHom.mem_ker, map_mul, map_inv, toG5Hom_sectionG5Hom,
          mul_inv_cancel]
      have h1 : ratEN r * single (g * s⁻¹) (1 : ℚ) = ratEN r := by
        rw [ratEN_def, smul_mul_assoc,
          (_root_.Semigroup.mem_center_iff.mp
            (MonoidAlgebra.subgroupNorm_mem_center ℚ (nSubgroup r)) _).symm,
          MonoidAlgebra.single_mul_subgroupNorm hns]
      have hgs : single g q = single (g * s⁻¹) (1 : ℚ) * single s q := by
        rw [single_mul_single, one_mul, inv_mul_cancel_right]
      simp only [mapDomainRingHom_apply, mapDomain_single]
      rw [hgs, ← mul_assoc, h1]
  rw [← hsec a, h, hsec b]

private noncomputable def lambdaToRatCornerAdd (r : ℕ) :
    LambdaRing r →+ MonoidAlgebra ℚ (VerbekenGroup r) :=
  QuotientAddGroup.lift (idealJ r).toAddSubgroup
    ((AddMonoidHom.mulLeft (ratF r)).comp (intToRatRingHom (VerbekenGroup r)).toAddMonoidHom)
    (fun a ha ↦ by
      change ratF r * intToRatRingHom (VerbekenGroup r) a = 0
      rw [(_root_.Semigroup.mem_center_iff.mp (ratF_mem_center r) _).symm,
        intToRatRingHom_mul_ratF_eq_zero ha])

private noncomputable def lambdaToRatCorner (r : ℕ) :
    LambdaRing r →ₗ[ℤ] MonoidAlgebra ℚ (VerbekenGroup r) :=
  (lambdaToRatCornerAdd r).toIntLinearMap

@[simp] private lemma lambdaToRatCorner_mk (r : ℕ) (a : IntG r) :
    lambdaToRatCorner r (Ideal.Quotient.mk (idealJ r) a) =
      ratF r * intToRatRingHom (VerbekenGroup r) a := by rfl

private lemma lambdaToRatCorner_mul (r : ℕ) (x y : LambdaRing r) :
    lambdaToRatCorner r (x * y) = lambdaToRatCorner r x * lambdaToRatCorner r y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, lambdaToRatCorner_mk, lambdaToRatCorner_mk, lambdaToRatCorner_mk, map_mul]
  exact central_idem_mul_pair (ratF_mem_center r) (ratF_mul_self r) _ _

private noncomputable def qLambdaToRatCorner (r : ℕ) :
    (ℚ ⊗[ℤ] LambdaRing r) →ₗ[ℤ] MonoidAlgebra ℚ (VerbekenGroup r) :=
  TensorProduct.lift
    { toFun := fun q ↦
        { toFun := fun x ↦ q • lambdaToRatCorner r x
          map_add' := fun x y ↦ by rw [map_add, smul_add]
          map_smul' := fun n x ↦ by rw [RingHom.id_apply, map_zsmul, smul_comm] }
      map_add' := fun q₁ q₂ ↦ by ext x; simp [add_smul]
      map_smul' := fun n q ↦ LinearMap.ext fun x ↦ by
        change (n • q) • lambdaToRatCorner r x = n • (q • lambdaToRatCorner r x)
        rw [zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul] }

@[simp] private lemma qLambdaToRatCorner_tmul (r : ℕ) (q : ℚ) (x : LambdaRing r) :
    qLambdaToRatCorner r (q ⊗ₜ[ℤ] x) = q • lambdaToRatCorner r x := by rfl

private lemma qLambdaToRatCorner_one (r : ℕ) : qLambdaToRatCorner r 1 = ratF r := by
  change qLambdaToRatCorner r (1 ⊗ₜ[ℤ] Ideal.Quotient.mk (idealJ r) 1) = ratF r
  rw [qLambdaToRatCorner_tmul, one_smul, lambdaToRatCorner_mk, map_one, mul_one]

private lemma qLambdaToRatCorner_mul (r : ℕ) (u v : ℚ ⊗[ℤ] LambdaRing r) :
    qLambdaToRatCorner r (u * v) = qLambdaToRatCorner r u * qLambdaToRatCorner r v := by
  refine TensorProduct.inductionOn u (fun q₁ x₁ ↦ ?_)
    (fun _ _ ha hb ↦ by rw [add_mul, map_add, map_add, add_mul, ha, hb])
  refine TensorProduct.inductionOn v (fun q₂ x₂ ↦ ?_)
    (fun _ _ ha hb ↦ by rw [mul_add, map_add, map_add, mul_add, ha, hb])
  rw [Algebra.TensorProduct.tmul_mul_tmul, qLambdaToRatCorner_tmul, qLambdaToRatCorner_tmul,
    qLambdaToRatCorner_tmul, lambdaToRatCorner_mul, smul_mul_smul_comm]

private lemma ratF_mul_qLambdaToRatCorner (r : ℕ) (u : ℚ ⊗[ℤ] LambdaRing r) :
    ratF r * qLambdaToRatCorner r u = qLambdaToRatCorner r u := by
  refine TensorProduct.inductionOn u (fun q x ↦ ?_)
    (fun _ _ ha hb ↦ by rw [map_add, mul_add, ha, hb])
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [qLambdaToRatCorner_tmul, lambdaToRatCorner_mk, mul_smul_comm, ← mul_assoc, ratF_mul_self]

private lemma corner_parts (r : ℕ) (a₁ : MonoidAlgebra ℚ (G3Group r))
    (a₂ : MonoidAlgebra ℚ (VerbekenGroup r)) (a₃ : ℚ ⊗[ℤ] LambdaRing r) :
    let w := g3ToRatCorner r a₁ + ratE2 r * a₂ + qLambdaToRatCorner r a₃
    ratEM r * w = g3ToRatCorner r a₁ ∧ ratE2 r * w = ratE2 r * a₂ ∧
      ratF r * w = qLambdaToRatCorner r a₃ := by
  intro w
  have hm3 : ratEM r * qLambdaToRatCorner r a₃ = 0 := by
    rw [← ratF_mul_qLambdaToRatCorner r a₃, ← mul_assoc, ratEM_mul_ratF, zero_mul]
  have h23 : ratE2 r * qLambdaToRatCorner r a₃ = 0 := by
    rw [← ratF_mul_qLambdaToRatCorner r a₃, ← mul_assoc, ratE2_mul_ratF, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp [w, mul_add, g3ToRatCorner, ← mul_assoc, ratEM_mul_self, ratEM_mul_ratE2, hm3]
  · simp [w, mul_add, g3ToRatCorner, ← mul_assoc, ratE2_mul_ratEM, ratE2_mul_self, h23]
  · simp [w, mul_add, g3ToRatCorner, ← mul_assoc, ratF_mul_ratEM, ratF_mul_ratE2,
      ratF_mul_qLambdaToRatCorner]

private lemma corner_mul_eq_one (r : ℕ)
    {a₁ b₁ : MonoidAlgebra ℚ (G3Group r)} (h₁ : a₁ * b₁ = 1)
    {a₂ b₂ : MonoidAlgebra ℚ (VerbekenGroup r)} (h₂ : a₂ * b₂ = 1)
    {a₃ b₃ : ℚ ⊗[ℤ] LambdaRing r} (h₃ : a₃ * b₃ = 1) :
    (g3ToRatCorner r a₁ + ratE2 r * a₂ + qLambdaToRatCorner r a₃) *
      (g3ToRatCorner r b₁ + ratE2 r * b₂ + qLambdaToRatCorner r b₃) = 1 := by
  let A := g3ToRatCorner r a₁ + ratE2 r * a₂ + qLambdaToRatCorner r a₃
  let B := g3ToRatCorner r b₁ + ratE2 r * b₂ + qLambdaToRatCorner r b₃
  obtain ⟨ha1, ha2, ha3⟩ := corner_parts r a₁ a₂ a₃
  obtain ⟨hb1, hb2, hb3⟩ := corner_parts r b₁ b₂ b₃
  have h1 : ratEM r * (A * B) = ratEM r := by
    rw [central_idem_mul_pair (ratEM_mem_center r) (ratEM_mul_self r), ha1, hb1,
      ← g3ToRatCorner_mul, h₁, g3ToRatCorner, map_one, mul_one]
  have h2' : ratE2 r * (A * B) = ratE2 r := by
    rw [central_idem_mul_pair (ratE2_mem_center r) (ratE2_mul_self r), ha2, hb2,
      ← central_idem_mul_pair (ratE2_mem_center r) (ratE2_mul_self r), h₂, mul_one]
  have h3' : ratF r * (A * B) = ratF r := by
    rw [central_idem_mul_pair (ratF_mem_center r) (ratF_mul_self r), ha3, hb3,
      ← qLambdaToRatCorner_mul, h₃, qLambdaToRatCorner_one]
  calc A * B = (ratEM r + ratE2 r + ratF r) * (A * B) := by
        rw [ratEM_add_ratE2_add_ratF, one_mul]
    _ = ratEM r + ratE2 r + ratF r := by simp only [add_mul, h1, h2', h3']
    _ = 1 := ratEM_add_ratE2_add_ratF r

private noncomputable def combineThreeCornerUnit (r : ℕ)
    (u₁ : (MonoidAlgebra ℚ (G3Group r))ˣ) (u₂ : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ)
    (u₃ : (ℚ ⊗[ℤ] LambdaRing r)ˣ) : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ where
  val := g3ToRatCorner r u₁.val + ratE2 r * u₂.val + qLambdaToRatCorner r u₃.val
  inv := g3ToRatCorner r u₁.inv + ratE2 r * u₂.inv + qLambdaToRatCorner r u₃.inv
  val_inv := corner_mul_eq_one r u₁.val_inv u₂.val_inv u₃.val_inv
  inv_val := corner_mul_eq_one r u₁.inv_val u₂.inv_val u₃.inv_val

private lemma conj_combineThreeCornerUnit_eq (r : ℕ)
    (u₁ : (MonoidAlgebra ℚ (G3Group r))ˣ) (u₂ : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ)
    (u₃ : (ℚ ⊗[ℤ] LambdaRing r)ˣ) (a b : IntG r)
    (h1 : (↑u₁⁻¹ : _) * mapDomainRingHom ℚ (toG3Hom r) (intToRatRingHom (VerbekenGroup r) a) *
        (u₁ : _) = mapDomainRingHom ℚ (toG3Hom r) (intToRatRingHom (VerbekenGroup r) b))
    (h2 : mapDomainRingHom ℚ (toG5Hom r) ((↑u₂⁻¹ : _) * intToRatRingHom (VerbekenGroup r) a *
        (u₂ : _)) = mapDomainRingHom ℚ (toG5Hom r) (intToRatRingHom (VerbekenGroup r) b))
    (h3 : (↑u₃⁻¹ : _) * Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) a) *
        (u₃ : _) = Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) b)) :
    let x := combineThreeCornerUnit r u₁ u₂ u₃
    (↑x⁻¹ : MonoidAlgebra ℚ (VerbekenGroup r)) * intToRatRingHom (VerbekenGroup r) a *
      (x : MonoidAlgebra ℚ (VerbekenGroup r)) = intToRatRingHom (VerbekenGroup r) b := by
  intro x
  let A := intToRatRingHom (VerbekenGroup r) a
  let B := intToRatRingHom (VerbekenGroup r) b
  obtain ⟨hx1, hx2, hx3⟩ := corner_parts r u₁.val u₂.val u₃.val
  obtain ⟨hxi1, hxi2, hxi3⟩ := corner_parts r u₁.inv u₂.inv u₃.inv
  have hx1' : ratEM r * (x : MonoidAlgebra ℚ (VerbekenGroup r)) = g3ToRatCorner r u₁.val := hx1
  have hxi1' : ratEM r * (↑x⁻¹ : MonoidAlgebra ℚ (VerbekenGroup r)) = g3ToRatCorner r u₁.inv := hxi1
  have hx2' : ratE2 r * (x : MonoidAlgebra ℚ (VerbekenGroup r)) = ratE2 r * u₂.val := hx2
  have hxi2' : ratE2 r * (↑x⁻¹ : MonoidAlgebra ℚ (VerbekenGroup r)) = ratE2 r * u₂.inv := hxi2
  have hx3' : ratF r * (x : MonoidAlgebra ℚ (VerbekenGroup r)) = qLambdaToRatCorner r u₃.val := hx3
  have hxi3' : ratF r * (↑x⁻¹ : MonoidAlgebra ℚ (VerbekenGroup r)) =
      qLambdaToRatCorner r u₃.inv := hxi3
  have hsplit {e : MonoidAlgebra ℚ (VerbekenGroup r)} (hc : e ∈ Set.center _) (he : e * e = e)
      (p q s : MonoidAlgebra ℚ (VerbekenGroup r)) :
      e * (p * q * s) = (e * p) * (e * q) * (e * s) := by
    rw [central_idem_mul_pair hc he, central_idem_mul_pair hc he]
  have he1 : ratEM r * ((↑x⁻¹ : _) * A * (x : _)) = ratEM r * B := by
    rw [hsplit (ratEM_mem_center r) (ratEM_mul_self r), hxi1', hx1',
      ← g3ToRatCorner_mapDomain_toG3Hom r A, ← g3ToRatCorner_mul, ← g3ToRatCorner_mul]
    exact (congrArg (g3ToRatCorner r) h1).trans (g3ToRatCorner_mapDomain_toG3Hom r B)
  have he2 : ratE2 r * ((↑x⁻¹ : _) * A * (x : _)) = ratE2 r * B := by
    rw [hsplit (ratE2_mem_center r) (ratE2_mul_self r), hxi2', hx2',
      ← hsplit (ratE2_mem_center r) (ratE2_mul_self r), ratE2, mul_assoc (1 - ratEM r),
      mul_assoc (1 - ratEM r)]
    exact congrArg ((1 - ratEM r) * ·) (ratEN_mul_eq_of_mapDomain_toG5Hom h2)
  have he3 : ratF r * ((↑x⁻¹ : _) * A * (x : _)) = ratF r * B := by
    have hAB (c : IntG r) : ratF r * intToRatRingHom (VerbekenGroup r) c =
        qLambdaToRatCorner r (Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) c)) := by
      rw [Ring.ratInclude_apply, qLambdaToRatCorner_tmul, one_smul, lambdaToRatCorner_mk]
    rw [hsplit (ratF_mem_center r) (ratF_mul_self r), hxi3', hx3', hAB a, ← qLambdaToRatCorner_mul,
      ← qLambdaToRatCorner_mul]
    exact (congrArg (qLambdaToRatCorner r) h3).trans (hAB b).symm
  calc (↑x⁻¹ : _) * A * (x : _)
    _ = (ratEM r + ratE2 r + ratF r) * ((↑x⁻¹ : _) * A * (x : _)) := by
        rw [ratEM_add_ratE2_add_ratF, one_mul]
    _ = (ratEM r + ratE2 r + ratF r) * B := by simp only [add_mul, he1, he2, he3]
    _ = B := by rw [ratEM_add_ratE2_add_ratF, one_mul]

private lemma mapDomain_intToRat {X Y : Type*} [Group X] [Group Y] (p : X →* Y)
    (a : MonoidAlgebra ℤ X) :
    mapDomainRingHom ℚ p (intToRatRingHom X a) = intToRatRingHom Y (mapDomainRingHom ℤ p a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single g c => simp [mapDomainRingHom_apply, intToRatRingHom_single]

private lemma wGen_inv_mul_cGen_mul_wGen : wGen⁻¹ * cGen * wGen = zGen * cGen := by
  have hcw : cGen * wGen = wGen ^ 5 * cGen := by
    calc cGen * wGen = (cGen * wGen * cGen) * cGen := by rw [mul_assoc, cGen_mul_cGen, mul_one]
      _ = wGen ^ 5 * cGen := by rw [cGen_mul_wGen_mul_cGen]
  rw [mul_assoc, hcw, ← mul_assoc, show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one, ← mul_assoc,
    inv_mul_cancel, one_mul, wGen_pow_four]

private lemma w_case4_conj (i : ℕ) :
    wGen⁻¹ * (wGen ^ i * cGen) * wGen = delta (wGen ^ i * cGen) := by
  have hcomm : wGen⁻¹ * wGen ^ i = wGen ^ i * wGen⁻¹ :=
    (Commute.pow_right (Commute.refl wGen) i).inv_left.eq
  calc wGen⁻¹ * (wGen ^ i * cGen) * wGen
    _ = wGen ^ i * (wGen⁻¹ * cGen * wGen) := by rw [← mul_assoc, hcomm]; simp only [mul_assoc]
    _ = wGen ^ i * (zGen * cGen) := by rw [wGen_inv_mul_cGen_mul_wGen]
    _ = delta (wGen ^ i * cGen) := by simp [delta_wGen, delta_cGen]

private lemma w_case3_conj (i : ℕ) :
    wGen⁻¹ * delta (wGen ^ i * cGen) * wGen = wGen ^ i * cGen := by
  have hz : zGen * zGen = 1 := by rw [← wGen_pow_four, ← pow_add, wGen_pow_eight]
  have hzc := Subgroup.mem_center_iff.mp zGen_mem_center
  have hdel : delta (wGen ^ i * cGen) = zGen * (wGen ^ i * cGen) := by
    simp only [map_mul, map_pow, delta_wGen, delta_cGen, ← mul_assoc, hzc (wGen ^ i)]
  rw [hdel, ← mul_assoc, hzc wGen⁻¹, mul_assoc, mul_assoc, ← mul_assoc wGen⁻¹, w_case4_conj,
    hdel, ← mul_assoc, hz, one_mul]

private lemma w_case2_conj (i : ℕ) :
    (wGen ^ 2) * delta (wGen ^ i * bGen * cGen) * (wGen ^ 2)⁻¹ = wGen ^ i * bGen * cGen := by
  have hz : zGen * zGen = 1 := by rw [← wGen_pow_four, ← pow_add, wGen_pow_eight]
  have hzc := Subgroup.mem_center_iff.mp zGen_mem_center
  have hcw2 : Commute (wGen ^ 2) cGen := by
    have hc2 : cGen * wGen ^ 2 * cGen = wGen ^ 2 := by
      calc cGen * wGen ^ 2 * cGen
        _ = (cGen * wGen * cGen) * (cGen * wGen * cGen) := by
            simp only [sq, mul_assoc]; rw [← mul_assoc cGen cGen, cGen_mul_cGen, one_mul]
        _ = wGen ^ 8 * wGen ^ 2 := by rw [cGen_mul_wGen_mul_cGen, ← pow_add, ← pow_add]
        _ = wGen ^ 2 := by rw [wGen_pow_eight, one_mul]
    exact show wGen ^ 2 * cGen = cGen * wGen ^ 2 from by
      calc wGen ^ 2 * cGen = (cGen * wGen ^ 2 * cGen) * cGen := by rw [hc2]
        _ = cGen * wGen ^ 2 := by rw [mul_assoc, cGen_mul_cGen, mul_one]
  have hbw2 : wGen ^ 2 * bGen * (wGen ^ 2)⁻¹ = zGen * bGen := by
    have h2b := wGen_pow_mul_bGen 2
    rw [inv_pow] at h2b
    rw [mul_assoc, ← h2b, ← mul_assoc, ← pow_add, wGen_pow_four]
  have hw2i : wGen ^ 2 * wGen ^ i = wGen ^ i * wGen ^ 2 :=
    (Commute.pow_right (Commute.pow_left (Commute.refl wGen) 2) i).eq
  have hdel : delta (wGen ^ i * bGen * cGen) = zGen * (wGen ^ i * bGen * cGen) := by
    simp only [map_mul, map_pow, delta_wGen, delta_bGen, delta_cGen]
    rw [← mul_assoc, hzc (wGen ^ i * bGen), mul_assoc]
  calc wGen ^ 2 * delta (wGen ^ i * bGen * cGen) * (wGen ^ 2)⁻¹
    _ = zGen * ((wGen ^ 2 * wGen ^ i) * bGen * (cGen * (wGen ^ 2)⁻¹)) := by
        rw [hdel, ← mul_assoc, hzc (wGen ^ 2)]; simp only [mul_assoc]
    _ = zGen * (wGen ^ i * ((wGen ^ 2 * bGen * (wGen ^ 2)⁻¹) * cGen)) := by
        rw [hw2i, (hcw2.symm.inv_right).eq]; simp only [mul_assoc]
    _ = zGen * (zGen * (wGen ^ i * bGen * cGen)) := by
        rw [hbw2, ← mul_assoc (wGen ^ i), ← mul_assoc (wGen ^ i) zGen, hzc (wGen ^ i)]
        simp only [mul_assoc]
    _ = wGen ^ i * bGen * cGen := by rw [← mul_assoc, hz, one_mul]

private lemma g5Action_w_case3 (r : ℕ) (i : ℕ) (hi : Even i) (m : MGroup) :
    g5Action r (wGen⁻¹ * delta (wGen ^ i * cGen)) (m, (1 : QGroup r)) = (m, 1) := by
  have hev : g5Action r (wGen ^ i) = 1 := by
    obtain ⟨k, rfl⟩ := hi
    rw [← two_mul, pow_mul, map_pow, map_pow,
      show g5Action r wGen ^ 2 = 1 by ext x <;> simp [sq, MulAut.mul_apply], one_pow]
  rw [map_mul, g5Action_delta, map_mul, hev, one_mul, g5Action_inv]
  simp [MulAut.mul_apply]

private lemma g3Action_w_case4 (r : ℕ) (i : ℕ) (hi : Odd i) (n : NGroup) :
    g3Action r (wGen⁻¹ * (wGen ^ i * cGen)) (n, (1 : QGroup r)) = (n, 1) := by
  have hodd : g3Action r (wGen ^ i) = g3Action r wGen := by
    obtain ⟨k, rfl⟩ := hi
    rw [pow_succ, pow_mul, map_mul, map_pow, map_pow,
      show g3Action r wGen ^ 2 = 1 by ext x <;> simp [sq, MulAut.mul_apply], one_pow, one_mul]
  rw [map_mul, map_mul, hodd, g3Action_inv]
  simp [MulAut.mul_apply]

private lemma case2_g5_conj (r : ℕ) (g : VerbekenGroup r) (i : ℕ)
    (hy : g.right = wGen ^ i * bGen * cGen) :
    (toG5Hom r (wElem r ^ 2)⁻¹)⁻¹ * sigmaG5 r (toG5Hom r g) * toG5Hom r (wElem r ^ 2)⁻¹ =
      toG5Hom r g := by
  have hsq : g5Action r (wGen ^ 2) = 1 := by
    rw [map_pow]; ext x <;> simp [sq, MulAut.mul_apply]
  have hw : toG5Hom r (wElem r) = SemidirectProduct.inr wGen :=
    SemidirectProduct.ext (by simp [wElem_def]) (by simp [wElem_def])
  have hw2 : toG5Hom r (wElem r ^ 2) = SemidirectProduct.inr (wGen ^ 2) := by
    rw [map_pow, hw, ← map_pow]
  have hw2i : toG5Hom r (wElem r ^ 2)⁻¹ = SemidirectProduct.inr (wGen ^ 2)⁻¹ := by
    rw [map_inv, hw2, map_inv]
  rw [hw2i, ← map_inv, inv_inv]
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      sigmaG5_left, toG5Hom_left, hsq, MulAut.one_apply, map_one, one_mul, mul_one]
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inr,
      sigmaG5_right, toG5Hom_right, hy, w_case2_conj i]

private lemma case3_g5_conj (r : ℕ) (g : VerbekenGroup r) (i : ℕ)
    (hi : Even i) (hy : g.right = wGen ^ i * cGen) :
    let h₅ : VerbekenGroup r := wElem r * (SemidirectProduct.inl (g.left.1, 1, 1))⁻¹
    (toG5Hom r h₅)⁻¹ * sigmaG5 r (toG5Hom r g) * toG5Hom r h₅ = toG5Hom r g := by
  intro h₅
  have hh₅ : toG5Hom r h₅ = ⟨(g.left.1, 1), wGen⟩ :=
    SemidirectProduct.ext (by simp [h₅, wElem_def]) (by simp [h₅, wElem_def])
  have hh₅i : (toG5Hom r h₅)⁻¹ = ⟨(g.left.1, 1), wGen⁻¹⟩ := by
    rw [hh₅]; exact SemidirectProduct.ext (by simp) (by simp)
  rw [hh₅i, hh₅]
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, sigmaG5_left,
      sigmaG5_right, toG5Hom_left, toG5Hom_right, hy, g5Action_inv, g5Action_wGen_apply,
      Prod.mk_mul_mk, mul_inv_cancel, one_mul, mul_one, g5Action_w_case3 r i hi]
  · simp only [SemidirectProduct.mul_right, sigmaG5_right, toG5Hom_right, hy, w_case3_conj i]

private lemma case4_g3_conj (r : ℕ) (g : VerbekenGroup r) (i : ℕ)
    (hi : Odd i) (hy : g.right = wGen ^ i * cGen) :
    let h₃ : G3Group r :=
      SemidirectProduct.inr wGen * (SemidirectProduct.inl (g.left.2.1, 1) : G3Group r)⁻¹
    h₃⁻¹ * toG3Hom r g * h₃ = sigmaG3 r (toG3Hom r g) := by
  intro h₃
  have hh₃ : h₃ = ⟨(g.left.2.1, 1), wGen⟩ :=
    SemidirectProduct.ext (by simp [h₃]) (by simp [h₃])
  have hh₃i : h₃⁻¹ = ⟨(g.left.2.1, 1), wGen⁻¹⟩ := by
    rw [hh₃]; exact SemidirectProduct.ext (by simp) (by simp)
  rw [hh₃i, hh₃]
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, sigmaG3_left,
      toG3Hom_left, toG3Hom_right, hy, g3Action_inv, g3Action_wGen_apply,
      Prod.mk_mul_mk, mul_inv_cancel, one_mul, mul_one, g3Action_w_case4 r i hi, Prod.mk.eta]
  · simp only [SemidirectProduct.mul_right, sigmaG3_right, toG3Hom_right, hy, w_case4_conj i]

private lemma conj_mul_units {R : Type*} [Ring R] (u v : Rˣ) (x : R) :
    (↑(u * v)⁻¹ : R) * x * (↑(u * v) : R) = (↑v⁻¹ : R) * ((↑u⁻¹ : R) * x * (u : R)) * (v : R) := by
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]; simp only [mul_assoc]

/-- Unconditional pointwise rational conjugacy of `groupBasisY r`: every `y ∈ Y_r` is conjugate in
`(ℚ[G_r])ˣ` to an element of `G_r`, proved directly via the three-corner central-idempotent
decomposition of `ℚ[G_r]` under standard Lean axioms. -/
theorem groupBasisY_pointwise_ratConj (r : ℕ) :
    ∀ y ∈ groupBasisY r,
      ∃ (x : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ) (g : VerbekenGroup r),
        x⁻¹ * MonoidAlgebra.intToRatUnitsHom (VerbekenGroup r) y * x =
          (MonoidAlgebra.of ℚ (VerbekenGroup r)).toHomUnits g := by
  intro y hy
  obtain ⟨g, rfl⟩ := MonoidAlgebra.mem_imageGroupBasis_iff.mp hy
  have hval_a : ((Units.mapEquiv (alphaAut r).toMulEquiv ((of ℤ (VerbekenGroup r)).toHomUnits g) :
      (IntG r)ˣ) : IntG r) = alphaAut r (single g 1) := by simp [of_apply]
  have h3_base :
      ((↑((aBetaUnit r)⁻¹)⁻¹ : _) *
        mapDomainRingHom ℚ (toG3Hom r)
          (intToRatRingHom (VerbekenGroup r) (alphaAut r (single g 1))) *
        ((aBetaUnit r)⁻¹ : _)) =
      mapDomainRingHom ℚ (toG3Hom r) (intToRatRingHom (VerbekenGroup r) (single g 1)) := by
    rw [inv_inv, mapDomain_intToRat, mapDomainRingHom_toG3_alphaAut,
      betaAut_rat_eq_conj_aBeta, RingEquiv.conj_symm_apply, mapDomain_intToRat, ← mul_assoc,
      ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]
  have h5_alpha :
      mapDomainRingHom ℚ (toG5Hom r)
          (intToRatRingHom (VerbekenGroup r) (alphaAut r (single g 1))) =
        single (sigmaG5 r (toG5Hom r g)) (1 : ℚ) := by
    rw [mapDomain_intToRat, mapDomainRingHom_toG5_alphaAut]
    simp [mapDomainRingHom_apply, intToRatRingHom_single]
  have hL_base :
      ((↑((aLambdaUnit r)⁻¹)⁻¹ : _) *
        Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) (alphaAut r (single g 1))) *
        ((aLambdaUnit r)⁻¹ : _)) =
      Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) (single g 1)) := by
    rw [inv_inv, mk_lambda_alphaAut, ← qLambdaAut_ratInclude, qLambdaAut_lambdaAut_eq_conj_aLambda,
      RingEquiv.conj_symm_apply, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc,
      Units.mul_inv, mul_one]
  have mk_conj_eq (u₁ : (MonoidAlgebra ℚ (G3Group r))ˣ)
      (u₂ : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ) (u₃ : (ℚ ⊗[ℤ] LambdaRing r)ˣ)
      (g_y : VerbekenGroup r)
      (h1 : (↑u₁⁻¹ : _) * mapDomainRingHom ℚ (toG3Hom r)
          (intToRatRingHom (VerbekenGroup r) (alphaAut r (single g 1))) * (u₁ : _) =
          mapDomainRingHom ℚ (toG3Hom r) (intToRatRingHom (VerbekenGroup r) (single g_y 1)))
      (h2 : mapDomainRingHom ℚ (toG5Hom r) ((↑u₂⁻¹ : _) *
          intToRatRingHom (VerbekenGroup r) (alphaAut r (single g 1)) * (u₂ : _)) =
          mapDomainRingHom ℚ (toG5Hom r) (intToRatRingHom (VerbekenGroup r) (single g_y 1)))
      (h3 : (↑u₃⁻¹ : _) * Ring.ratInclude (LambdaRing r)
          (Ideal.Quotient.mk (idealJ r) (alphaAut r (single g 1))) * (u₃ : _) =
          Ring.ratInclude (LambdaRing r) (Ideal.Quotient.mk (idealJ r) (single g_y 1))) :
      ∃ (x : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ) (g' : VerbekenGroup r),
        x⁻¹ * MonoidAlgebra.intToRatUnitsHom (VerbekenGroup r)
          (Units.mapEquiv (alphaAut r).toMulEquiv ((of ℤ (VerbekenGroup r)).toHomUnits g)) * x =
          (of ℚ (VerbekenGroup r)).toHomUnits g' := by
    refine ⟨combineThreeCornerUnit r u₁ u₂ u₃, g_y, Units.ext ?_⟩
    simp only [Units.val_mul, coe_intToRatUnitsHom, hval_a, MonoidHom.coe_toHomUnits, of_apply]
    exact (conj_combineThreeCornerUnit_eq r u₁ u₂ u₃ (alphaAut r (single g 1)) (single g_y 1)
      h1 h2 h3).trans (by rw [intToRatRingHom_single, Int.cast_one])
  have h5_conj (h : VerbekenGroup r) :
      mapDomainRingHom ℚ (toG5Hom r) ((↑((of ℚ (VerbekenGroup r)).toHomUnits h)⁻¹ : _) *
        intToRatRingHom (VerbekenGroup r) (alphaAut r (single g 1)) *
        ((of ℚ (VerbekenGroup r)).toHomUnits h : _)) =
      single ((toG5Hom r h)⁻¹ * sigmaG5 r (toG5Hom r g) * toG5Hom r h) (1 : ℚ) := by
    rw [map_mul, map_mul, h5_alpha]
    simp [← map_inv, mapDomainRingHom_apply, of_apply, single_mul_single]
  obtain ⟨i, j, k, hy⟩ := exists_wNormalForm g.right
  fin_cases k
  · -- Case 1 (`k = 0`): `sigma r g = g`.
    have hsig : sigmaG5 r (toG5Hom r g) = toG5Hom r g := by
      ext <;> simp [hy, delta_wGen, delta_bGen]
    exact mk_conj_eq (aBetaUnit r)⁻¹ 1 (aLambdaUnit r)⁻¹ g h3_base
      (by simp [h5_alpha, hsig, mapDomainRingHom_apply, intToRatRingHom_single]) hL_base
  · fin_cases j
    · rcases Nat.even_or_odd (i : ℕ) with hi | hi
      · -- Case 3 (`k = 1, j = 0, Even i`)
        have hy' : g.right = wGen ^ (i : ℕ) * cGen := by simpa using hy
        let h₅ : VerbekenGroup r := wElem r * (SemidirectProduct.inl (g.left.1, 1, 1))⁻¹
        refine mk_conj_eq (aBetaUnit r)⁻¹ ((of ℚ (VerbekenGroup r)).toHomUnits h₅)
          (aLambdaUnit r)⁻¹ g h3_base ?_ hL_base
        rw [h5_conj h₅, case3_g5_conj r g i hi hy']
        simp [mapDomainRingHom_apply, intToRatRingHom_single]
      · -- Case 4 (`k = 1, j = 0, Odd i`)
        have hy' : g.right = wGen ^ (i : ℕ) * cGen := by simpa using hy
        let h₃ : G3Group r :=
          SemidirectProduct.inr wGen * (SemidirectProduct.inl (g.left.2.1, 1) : G3Group r)⁻¹
        refine mk_conj_eq ((aBetaUnit r)⁻¹ * (of ℚ (G3Group r)).toHomUnits h₃) 1
          ((aLambdaUnit r)⁻¹ * aSigmaUnit r) (sigma r g) ?_ ?_ ?_
        · rw [conj_mul_units, h3_base, mapDomain_intToRat, mapDomain_intToRat]
          simp only [← map_inv, MonoidHom.coe_toHomUnits, of_apply, mapDomainRingHom_apply,
            mapDomain_single, intToRatRingHom_single, Int.cast_one, single_mul_single, mul_one,
            toG3Hom_sigma]
          rw [case4_g3_conj r g i hi hy']
        · simp [h5_alpha, mapDomainRingHom_apply, intToRatRingHom_single, toG5Hom_sigma]
        · rw [conj_mul_units, hL_base, ← RingEquiv.conj_symm_apply,
            ← qLambdaAut_sigmaLambda_eq_conj_aSigma, qLambdaAut_ratInclude, sigmaLambda_mk,
            mapDomainRingEquiv_single]
    · -- Case 2 (`k = 1, j = 1`)
      have hy' : g.right = wGen ^ (i : ℕ) * bGen * cGen := by simpa [mul_assoc] using hy
      refine mk_conj_eq (aBetaUnit r)⁻¹ ((of ℚ (VerbekenGroup r)).toHomUnits (wElem r ^ 2)⁻¹)
        (aLambdaUnit r)⁻¹ g h3_base ?_ hL_base
      rw [h5_conj (wElem r ^ 2)⁻¹, case2_g5_conj r g i hy']
      simp [mapDomainRingHom_apply, intToRatRingHom_single]

/-- **Corollary 1.2** (`\label{cor:pointwise}`): every element of `Y_r` is individually rationally
conjugate to an element of `G_r`, yet no single unit `x ∈ (ℚ[G_r])ˣ` conjugates all of `Y_r` into
`G_r`. -/
theorem cor_pointwise_rational_conjugacy {r : ℕ} (hr : 1 < r) (hcop : Nat.Coprime r 30) :
    (∀ y ∈ groupBasisY r,
      ∃ (x : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ) (g : VerbekenGroup r),
        x⁻¹ * MonoidAlgebra.intToRatUnitsHom (VerbekenGroup r) y * x =
          (MonoidAlgebra.of ℚ (VerbekenGroup r)).toHomUnits g) ∧
    ¬ ∃ x : (MonoidAlgebra ℚ (VerbekenGroup r))ˣ,
      ∀ y ∈ groupBasisY r, ∃ g : VerbekenGroup r,
        x⁻¹ * MonoidAlgebra.intToRatUnitsHom (VerbekenGroup r) y * x =
          (MonoidAlgebra.of ℚ (VerbekenGroup r)).toHomUnits g :=
  ⟨groupBasisY_pointwise_ratConj r, fun ⟨x, hx⟩ ↦ groupBasisY_not_ratConj_subgroup hr hcop x hx⟩

end Papers.arxiv_2608_03254
