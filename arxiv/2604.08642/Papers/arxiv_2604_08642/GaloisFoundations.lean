module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Askold Khovanskii, "A necessary condition
   for solvability by radicals", arXiv:2604.08642, https://arxiv.org/abs/2604.08642. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Galois Theory Foundations for Solvability by Radicals

Formalization of the foundational Galois theory results from Askold Khovanskii's
"A necessary condition for solvability by radicals" (`arXiv:2604.08642`).

## Main declarations
- `Papers.arxiv_2604_08642.IsNormalExt`: finite normal extension defined as the splitting
  field of a separable polynomial.
- `Papers.arxiv_2604_08642.galoisGroup_card_eq_finrank`: the order of the Galois group equals
  the degree of the extension.
- `Papers.arxiv_2604_08642.exists_ringEquiv_lift_of_map_eq` and
  `Papers.arxiv_2604_08642.exists_algEquiv_lift_of_isNormalExt`: lifting automorphisms
  fixing the coefficients of a separable splitting polynomial or acting on an intermediate field.
- `Papers.arxiv_2604_08642.isNormalExt_intermediateField`: normality of the top extension
  over any intermediate field.
- `Papers.arxiv_2604_08642.fixedPoints_galoisGroup_eq_bot`: the fixed field of the Galois
  group of a normal extension is the base field.
- `Papers.arxiv_2604_08642.fixingSubgroupMulEquiv`: natural isomorphism between the fixing
  subgroup of an intermediate field and the relative Galois group over that intermediate field.
- `Papers.arxiv_2604_08642.fixingSubgroup_normal_of_isNormalExt` and
  `Papers.arxiv_2604_08642.quotientFixingSubgroupMulEquiv`: normality of the fixing subgroup
  and quotient isomorphism for a normal intermediate field.
- `Papers.arxiv_2604_08642.galoisOrbit`, `Papers.arxiv_2604_08642.galoisOrbitPoly`,
  `Papers.arxiv_2604_08642.galoisOrbitMinpoly`, and
  `Papers.arxiv_2604_08642.galoisOrbitMinpoly_eq_minpoly`: explicit Galois-orbit formula
  for the minimal polynomial, its separability, and its splitting.
- `Papers.arxiv_2604_08642.fixedField_fixingSubgroup_eq_of_isNormalExt` and
  `Papers.arxiv_2604_08642.fixingSubgroup_injective_of_isNormalExt`: intermediate fields
  are recovered as the fixed fields of their fixing subgroups.

## Source correspondence
Formalizes the opening Galois theory sections of `Some_results_of_Galois_theory.tex`
(`arXiv:2604.08642`), covering:
- Finite normal extensions as splitting fields of separable polynomials, Galois groups, and
  equality of group order with extension degree;
- Lifting of base-field automorphisms preserving a separable splitting polynomial and lifting of
  intermediate-field automorphisms;
- Normality over intermediate fields, fixed field of the Galois group, fixing subgroups, and
  quotient Galois groups for normal intermediate fields;
- Explicit Galois-orbit polynomial formula for the minimal polynomial, its separability, and
  its splitting;
- Recovery of intermediate fields from their fixing subgroups and injectivity of the
  fixing-subgroup correspondence.

## Formalization Notes
None.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_08642

/-! ### Normal extensions, Galois groups, and automorphism lifting -/

/-- A finite field extension `E / K` is normal (in the sense of Khovanskii's finite Galois
setting) if it is finite-dimensional and `E` is a splitting field over `K` of a separable
polynomial over `K`. -/
@[expose]
def IsNormalExt (K E : Type*) [Field K] [Field E] [Algebra K E] : Prop :=
  FiniteDimensional K E ∧ ∃ P : K[X], P.Separable ∧ IsSplittingField K E P

/-- Characterization of `IsNormalExt K E` unfolding its definition. -/
theorem isNormalExt_def (K E : Type*) [Field K] [Field E] [Algebra K E] :
    IsNormalExt K E ↔
      FiniteDimensional K E ∧ ∃ P : K[X], P.Separable ∧ IsSplittingField K E P :=
  Iff.rfl

/-- A finite normal extension `E / K` in the sense of `IsNormalExt` is a Galois extension. -/
theorem IsNormalExt.to_isGalois {K E : Type*} [Field K] [Field E] [Algebra K E]
    (h : IsNormalExt K E) : IsGalois K E := by
  obtain ⟨_, P, hP, hE⟩ := h
  let _ : IsSplittingField K E P := hE
  exact IsGalois.of_separable_splitting_field hP

/-- A finite normal extension `E / K` is finite-dimensional over `K`. -/
theorem IsNormalExt.finiteDimensional {K E : Type*} [Field K] [Field E] [Algebra K E]
    (h : IsNormalExt K E) : FiniteDimensional K E :=
  h.1

/-- For a finite-dimensional field extension `E / K`, `IsNormalExt K E` is equivalent to
`IsGalois K E`. -/
theorem isNormalExt_iff_isGalois (K E : Type*) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] : IsNormalExt K E ↔ IsGalois K E := by
  refine ⟨IsNormalExt.to_isGalois, fun h ↦ ?_⟩
  exact ⟨‹FiniteDimensional K E›, IsGalois.is_separable_splitting_field K E⟩

/-- General characterization of `IsNormalExt K E` without assuming `[FiniteDimensional K E]`:
it holds if and only if `E / K` is both finite-dimensional and Galois. -/
theorem isNormalExt_iff_finiteDimensional_and_isGalois (K E : Type*) [Field K] [Field E]
    [Algebra K E] : IsNormalExt K E ↔ FiniteDimensional K E ∧ IsGalois K E := by
  refine ⟨fun h ↦ ⟨IsNormalExt.finiteDimensional h, IsNormalExt.to_isGalois h⟩,
    fun ⟨_, hgal⟩ ↦ (isNormalExt_iff_isGalois K E).mpr hgal⟩

/-- The order of the Galois group of a finite normal extension `E / K` equals the degree
`Module.finrank K E`. -/
theorem galoisGroup_card_eq_finrank (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) : Nat.card (E ≃ₐ[K] E) = Module.finrank K E := by
  have : FiniteDimensional K E := IsNormalExt.finiteDimensional hKE
  have : IsGalois K E := IsNormalExt.to_isGalois hKE
  exact IsGalois.card_aut_eq_finrank K E

/-- If `E` is the splitting field over `K` of a separable polynomial `P : K[X]` and `σ : K ≃+* K`
fixes all coefficients of `P`, then `σ` lifts to a ring automorphism `σHat : E ≃+* E`. -/
theorem exists_ringEquiv_lift_of_map_eq (K E : Type*) [Field K] [Field E] [Algebra K E]
    (P : K[X]) (hP : P.Separable) (hE : IsSplittingField K E P) (σ : K ≃+* K)
    (hσ : P.map σ.toRingHom = P) :
    ∃ σHat : E ≃+* E, ∀ x : K, σHat (algebraMap K E x) = algebraMap K E (σ x) := by
  have hP0 : P ≠ 0 := hP.ne_zero
  let instA : Algebra K E := ‹Algebra K E›
  let f : K →+* E := (algebraMap K E).comp σ.toRingHom
  have hsplits : Polynomial.Splits (P.map f) := by
    rw [← Polynomial.map_map, hσ]
    exact hE.splits
  let φ := @IsSplittingField.lift E K E _ _ _ instA (RingHom.toAlgebra f) P hE hsplits
  let φRing : E →+* E := @AlgHom.toRingHom K E E _ _ _ instA (RingHom.toAlgebra f) φ
  have hcomm : ∀ x : K, φRing (algebraMap K E x) = algebraMap K E (σ x) :=
    fun x ↦ @AlgHom.commutes K E E _ _ _ instA (RingHom.toAlgebra f) φ x
  have hcomp : φRing.comp (algebraMap K E) = f := RingHom.ext hcomm
  have hmap_root : ∀ r ∈ P.rootSet E, φRing r ∈ P.rootSet E := by
    intro r hr
    rw [mem_rootSet_of_ne hP0] at hr ⊢
    have hev : Polynomial.aeval (φRing r) P = φRing (Polynomial.aeval r P) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      conv_lhs => rw [← hσ, Polynomial.eval₂_map]
      change Polynomial.eval₂ f (φRing r) P = _
      rw [← hcomp, ← Polynomial.hom_eval₂]
    rw [hev, hr, map_zero]
  let g : P.rootSet E → P.rootSet E := fun r ↦ ⟨φRing r.1, hmap_root r.1 r.2⟩
  have hginj : Function.Injective g := by
    intro r₁ r₂ h
    exact Subtype.ext (φRing.injective (Subtype.ext_iff.mp h))
  have hfin : Finite (P.rootSet E) := (P.rootSet E).toFinite
  have hgsurj : Function.Surjective g := Finite.surjective_of_injective hginj
  let S : Subalgebra K E :=
    { carrier := φRing.range
      mul_mem' := fun hx hy ↦ φRing.range.mul_mem hx hy
      one_mem' := φRing.range.one_mem
      add_mem' := fun hx hy ↦ φRing.range.add_mem hx hy
      zero_mem' := φRing.range.zero_mem
      algebraMap_mem' := fun k ↦ ⟨algebraMap K E (σ.symm k), by
        rw [hcomm, σ.apply_symm_apply]⟩ }
  have htop : (⊤ : Subalgebra K E) ≤ S := by
    rw [← hE.adjoin_rootSet, Algebra.adjoin_le_iff]
    intro y hy
    obtain ⟨⟨r, hr⟩, hrfl⟩ := hgsurj ⟨y, hy⟩
    exact ⟨r, Subtype.ext_iff.mp hrfl⟩
  have hsurj : Function.Surjective φRing :=
    fun y ↦ htop (Algebra.mem_top : y ∈ (⊤ : Subalgebra K E))
  exact ⟨RingEquiv.ofBijective φRing ⟨φRing.injective, hsurj⟩, hcomm⟩

/-! ### Intermediate fields, fixed fields, and quotient Galois groups -/

/-- If `E / K` is a finite normal extension and `B` is an intermediate field of `E / K`, then
`E / B` is also a finite normal extension. -/
theorem isNormalExt_intermediateField (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (B : IntermediateField K E) : IsNormalExt B E := by
  obtain ⟨hfin, P, hP, hE⟩ := hKE
  exact ⟨FiniteDimensional.right K B E, P.map (algebraMap K B), hP.map, inferInstance⟩

/-- If `E / K` is a finite normal extension and `B` is an intermediate field, any
`K`-automorphism `σ : B ≃ₐ[K] B` lifts to a `K`-automorphism `σHat : E ≃ₐ[K] E`. -/
theorem exists_algEquiv_lift_of_isNormalExt (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (B : IntermediateField K E) (σ : B ≃ₐ[K] B) :
    ∃ σHat : E ≃ₐ[K] E, ∀ b : B, σHat b = σ b := by
  obtain ⟨_, P, hP, hE⟩ := hKE
  have hPB : (P.map (algebraMap K B)).Separable := hP.map
  have hEB : IsSplittingField B E (P.map (algebraMap K B)) := inferInstance
  have hσP : (P.map (algebraMap K B)).map σ.toRingEquiv.toRingHom = P.map (algebraMap K B) := by
    rw [Polynomial.map_map]
    congr 1
    ext k
    exact Subtype.ext_iff.mp (σ.commutes k)
  obtain ⟨σHat, hlift⟩ :=
    exists_ringEquiv_lift_of_map_eq B E (P.map (algebraMap K B)) hPB hEB σ.toRingEquiv hσP
  have hcomm : ∀ k : K, σHat (algebraMap K E k) = algebraMap K E k := by
    intro k
    rw [IsScalarTower.algebraMap_apply K B E k, hlift]
    change algebraMap B E (σ (algebraMap K B k)) = algebraMap B E (algebraMap K B k)
    rw [σ.commutes k]
  refine ⟨{ σHat with commutes' := hcomm }, fun b ↦ ?_⟩
  exact hlift b

/-- The fixed field of the Galois group `E ≃ₐ[K] E` of a finite normal extension `E / K` is the
bottom intermediate field `⊥`. -/
theorem fixedPoints_galoisGroup_eq_bot (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) :
    FixedPoints.intermediateField (F := K) (E := E) (E ≃ₐ[K] E) = ⊥ := by
  let B : IntermediateField K E :=
    @FixedPoints.intermediateField K _ E _ _ (E ≃ₐ[K] E) _ _ _
  have hBE : IsNormalExt B E := isNormalExt_intermediateField K E hKE B
  let e : (E ≃ₐ[B] E) ≃ (E ≃ₐ[K] E) :=
    { toFun := fun g ↦ g.restrictScalars K
      invFun := fun g ↦ { g.toRingEquiv with commutes' := fun b ↦ b.2 g }
      left_inv := fun g ↦ by ext x; rfl
      right_inv := fun g ↦ by ext x; rfl }
  have hcard : Module.finrank B E = Module.finrank K E := by
    rw [← galoisGroup_card_eq_finrank B E hBE, ← galoisGroup_card_eq_finrank K E hKE]
    exact Nat.card_congr e
  have hdeg : Module.finrank K B * Module.finrank K E = 1 * Module.finrank K E := by
    rw [one_mul]
    calc
      Module.finrank K B * Module.finrank K E
        = Module.finrank K B * Module.finrank B E := by rw [hcard]
      _ = Module.finrank K E := Module.finrank_mul_finrank K B E
  have : FiniteDimensional K E := IsNormalExt.finiteDimensional hKE
  have hpos : Module.finrank K E ≠ 0 := Module.finrank_pos.ne'
  exact IntermediateField.finrank_eq_one_iff.mp
    (Nat.mul_right_cancel (Nat.pos_of_ne_zero hpos) hdeg)

/-- An element `x : E` of a finite normal extension `E / K` is fixed by every automorphism in
`E ≃ₐ[K] E` if and only if `x` lies in the image of `K`. -/
theorem forall_algEquiv_apply_eq_iff_mem_bot (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (x : E) :
    (∀ g : E ≃ₐ[K] E, g x = x) ↔ ∃ k : K, algebraMap K E k = x := by
  have h1 : (∀ g : E ≃ₐ[K] E, g x = x) ↔
      x ∈ (@FixedPoints.intermediateField K _ E _ _ (E ≃ₐ[K] E) _ _ _) := by
    simp only [FixedPoints.mem_intermediateField_iff, AlgEquiv.smul_def]
  rw [h1, fixedPoints_galoisGroup_eq_bot K E hKE, IntermediateField.mem_bot]
  rfl

/-- Natural group isomorphism between the fixing subgroup `B.fixingSubgroup` of an intermediate
field `B` and the relative Galois group `E ≃ₐ[B] E`. -/
@[expose]
def fixingSubgroupMulEquiv (K E : Type*) [Field K] [Field E] [Algebra K E]
    (B : IntermediateField K E) : B.fixingSubgroup ≃* (E ≃ₐ[B] E) :=
  B.fixingSubgroupEquiv

/-- Application of `fixingSubgroupMulEquiv` agrees with the underlying automorphism. -/
@[simp]
theorem coe_fixingSubgroupMulEquiv_apply (K E : Type*) [Field K] [Field E] [Algebra K E]
    (B : IntermediateField K E) (σ : B.fixingSubgroup) :
    ⇑(fixingSubgroupMulEquiv K E B σ) = ⇑σ.1 :=
  rfl

/-- Application of `(fixingSubgroupMulEquiv).symm` agrees with the underlying automorphism. -/
@[simp]
theorem coe_fixingSubgroupMulEquiv_symm_apply (K E : Type*) [Field K] [Field E] [Algebra K E]
    (B : IntermediateField K E) (σ : E ≃ₐ[B] E) :
    ⇑((fixingSubgroupMulEquiv K E B).symm σ).1 = ⇑σ :=
  rfl

/-- If `E / K` is a finite normal extension and `B` is an intermediate field that is also finite
normal over `K`, then `B.fixingSubgroup` is a normal subgroup of `E ≃ₐ[K] E`. -/
theorem fixingSubgroup_normal_of_isNormalExt (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (B : IntermediateField K E) (hKB : IsNormalExt K B) :
    B.fixingSubgroup.Normal := by
  have : IsGalois K E := IsNormalExt.to_isGalois hKE
  have : IsGalois K B := IsNormalExt.to_isGalois hKB
  exact IsGalois.fixingSubgroup_normal_of_isGalois B

/-- For a finite normal extension `E / K` and an intermediate field `B` that is also finite normal
over `K`, restriction induces a group isomorphism
`(E ≃ₐ[K] E) ⧸ B.fixingSubgroup ≃* (B ≃ₐ[K] B)`. -/
noncomputable def quotientFixingSubgroupMulEquiv (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (B : IntermediateField K E) (hKB : IsNormalExt K B) :
    let _ : B.fixingSubgroup.Normal := fixingSubgroup_normal_of_isNormalExt K E hKE B hKB
    (E ≃ₐ[K] E) ⧸ B.fixingSubgroup ≃* (B ≃ₐ[K] B) :=
  let _ : B.fixingSubgroup.Normal := fixingSubgroup_normal_of_isNormalExt K E hKE B hKB
  have : IsGalois K E := IsNormalExt.to_isGalois hKE
  have : IsGalois K B := IsNormalExt.to_isGalois hKB
  QuotientGroup.liftEquiv B.fixingSubgroup (φ := AlgEquiv.restrictNormalHom B)
    (AlgEquiv.restrictNormalHom_surjective E) B.restrictNormalHom_ker.symm

/-- The quotient isomorphism `quotientFixingSubgroupMulEquiv` sends the coset of `g` to the
automorphism acting on `b : B` as `g b`. -/
@[simp]
theorem quotientFixingSubgroupMulEquiv_mk (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (B : IntermediateField K E) (hKB : IsNormalExt K B)
    (g : E ≃ₐ[K] E) (b : B) :
    let _ : B.fixingSubgroup.Normal := fixingSubgroup_normal_of_isNormalExt K E hKE B hKB
    (quotientFixingSubgroupMulEquiv K E hKE B hKB (QuotientGroup.mk g) b : E) = g b := by
  let _ : B.fixingSubgroup.Normal := fixingSubgroup_normal_of_isNormalExt K E hKE B hKB
  have : IsGalois K E := IsNormalExt.to_isGalois hKE
  have : IsGalois K B := IsNormalExt.to_isGalois hKB
  change ((AlgEquiv.restrictNormalHom B g) b : E) = g b
  exact AlgEquiv.restrictNormalHom_apply B g b

/-! ### Minimal polynomial via Galois orbit -/

/-- The finite set of Galois conjugates `{g a | g ∈ E ≃ₐ[K] E}` of an element `a : E` in a
finite normal extension `E / K`. -/
@[expose]
noncomputable def galoisOrbit (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) : Finset E :=
  let _ : DecidableEq E := Classical.decEq E
  let _ : FiniteDimensional K E := IsNormalExt.finiteDimensional hKE
  let _ : Fintype (E ≃ₐ[K] E) := Fintype.ofFinite _
  Finset.univ.image (fun g : E ≃ₐ[K] E ↦ g a)

/-- Characterization of `galoisOrbit` as the image of `Finset.univ` under evaluation at `a`. -/
theorem galoisOrbit_def (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) [Fintype (E ≃ₐ[K] E)] [DecidableEq E] :
    galoisOrbit K E hKE a = Finset.univ.image (fun g : E ≃ₐ[K] E ↦ g a) := by
  classical
  have : FiniteDimensional K E := IsNormalExt.finiteDimensional hKE
  ext ω
  simp only [galoisOrbit, Finset.mem_image, Finset.mem_univ, true_and]

/-- Membership in the Galois orbit `galoisOrbit K E hKE a`. -/
@[simp]
theorem mem_galoisOrbit_iff (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a ω : E) :
    ω ∈ galoisOrbit K E hKE a ↔ ∃ g : E ≃ₐ[K] E, g a = ω := by
  classical
  have : FiniteDimensional K E := IsNormalExt.finiteDimensional hKE
  simp only [galoisOrbit, Finset.mem_image, Finset.mem_univ, true_and]

/-- The monic polynomial over `E` whose roots are the elements of `galoisOrbit K E hKE a`,
each with multiplicity one. -/
@[expose]
noncomputable def galoisOrbitPoly (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) : E[X] :=
  ∏ ω ∈ galoisOrbit K E hKE a, (X - C ω)

/-- Defining formula for `galoisOrbitPoly`. -/
theorem galoisOrbitPoly_def (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) :
    galoisOrbitPoly K E hKE a = ∏ ω ∈ galoisOrbit K E hKE a, (X - C ω) :=
  rfl

private theorem map_galoisOrbitPoly_algEquiv (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) (g : E ≃ₐ[K] E) :
    (galoisOrbitPoly K E hKE a).map g.toRingHom = galoisOrbitPoly K E hKE a := by
  rw [galoisOrbitPoly_def, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine Finset.prod_bij (fun ω _ ↦ g ω) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ω hω
    obtain ⟨h, rfl⟩ := (mem_galoisOrbit_iff K E hKE a ω).mp hω
    exact (mem_galoisOrbit_iff K E hKE a (g (h a))).mpr ⟨g * h, rfl⟩
  · intro ω₁ _ ω₂ _ h
    exact g.injective h
  · intro ω hω
    obtain ⟨h, rfl⟩ := (mem_galoisOrbit_iff K E hKE a ω).mp hω
    refine ⟨g⁻¹ (h a), (mem_galoisOrbit_iff K E hKE a (g⁻¹ (h a))).mpr ⟨g⁻¹ * h, rfl⟩, ?_⟩
    exact g.apply_symm_apply (h a)

private theorem exists_galoisOrbitMinpoly (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) :
    ∃ Q : K[X], Q.Monic ∧ Q.map (algebraMap K E) = galoisOrbitPoly K E hKE a := by
  classical
  let P := galoisOrbitPoly K E hKE a
  have hcoeff : ∀ n : ℕ, ∃ c : K, algebraMap K E c = P.coeff n := by
    intro n
    rw [← forall_algEquiv_apply_eq_iff_mem_bot K E hKE (P.coeff n)]
    intro g
    change g.toRingHom (P.coeff n) = P.coeff n
    rw [← Polynomial.coeff_map, map_galoisOrbitPoly_algEquiv]
  let f : ℕ → K := fun n ↦ if P.coeff n = 0 then 0 else Classical.choose (hcoeff n)
  have hf_spec : ∀ n : ℕ, algebraMap K E (f n) = P.coeff n := by
    intro n
    dsimp only [f]
    split_ifs with h0
    · rw [map_zero, h0]
    · exact Classical.choose_spec (hcoeff n)
  let Q : K[X] := ∑ n ∈ P.support, C (f n) * X ^ n
  have hQmap : Q.map (algebraMap K E) = P := by
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hf_spec]
    exact (Polynomial.as_sum_support_C_mul_X_pow P).symm
  have hPmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun ω _ ↦ Polynomial.monic_X_sub_C ω
  have hQmonic : Q.Monic := by
    rw [← Polynomial.monic_map_iff (f := algebraMap K E), hQmap]
    exact hPmonic
  exact ⟨Q, hQmonic, hQmap⟩

/-- The unique monic polynomial over `K` whose image in `E[X]` is `galoisOrbitPoly K E hKE a`. -/
noncomputable def galoisOrbitMinpoly (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) : K[X] :=
  Classical.choose (exists_galoisOrbitMinpoly K E hKE a)

/-- The image of `galoisOrbitMinpoly K E hKE a` in `E[X]` equals `galoisOrbitPoly K E hKE a`. -/
theorem map_galoisOrbitMinpoly (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) :
    (galoisOrbitMinpoly K E hKE a).map (algebraMap K E) = galoisOrbitPoly K E hKE a :=
  (Classical.choose_spec (exists_galoisOrbitMinpoly K E hKE a)).2

/-- `galoisOrbitMinpoly K E hKE a` is a monic polynomial over `K`. -/
theorem monic_galoisOrbitMinpoly (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) : (galoisOrbitMinpoly K E hKE a).Monic :=
  (Classical.choose_spec (exists_galoisOrbitMinpoly K E hKE a)).1

private theorem prod_X_sub_C_dvd_of_forall_isRoot {F : Type*} [Field F] (s : Finset F) (f : F[X])
    (hf : ∀ ω ∈ s, f.IsRoot ω) : (∏ ω ∈ s, (X - C ω)) ∣ f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert ω s hω ih =>
    rw [Finset.prod_insert hω]
    have h1 : (∏ x ∈ s, (X - C x)) ∣ f :=
      ih f fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    obtain ⟨q, rfl⟩ := h1
    have hroot : ((∏ x ∈ s, (X - C x)) * q).eval ω = 0 :=
      hf ω (Finset.mem_insert_self ω s)
    rw [Polynomial.eval_mul, Polynomial.eval_prod] at hroot
    have hprod_ne : (∏ x ∈ s, (X - C x).eval ω) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro x hx hzx
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzx
      exact hω (hzx ▸ hx)
    have hq_root : q.IsRoot ω := (mul_eq_zero.mp hroot).resolve_left hprod_ne
    obtain ⟨q', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
    exact ⟨q', by ring⟩

/-- The Galois-orbit polynomial `galoisOrbitMinpoly K E hKE a` equals `minpoly K a`. -/
theorem galoisOrbitMinpoly_eq_minpoly (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) : galoisOrbitMinpoly K E hKE a = minpoly K a := by
  have ha_mem : a ∈ galoisOrbit K E hKE a :=
    (mem_galoisOrbit_iff K E hKE a a).mpr ⟨1, rfl⟩
  have ha_eval : Polynomial.aeval a (galoisOrbitMinpoly K E hKE a) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_galoisOrbitMinpoly,
      galoisOrbitPoly_def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero ha_mem (by simp)
  have hdvd₁ : minpoly K a ∣ galoisOrbitMinpoly K E hKE a :=
    minpoly.dvd K a ha_eval
  have : FiniteDimensional K E := IsNormalExt.finiteDimensional hKE
  have ha_int : IsIntegral K a := IsIntegral.of_finite K a
  have hroots : ∀ ω ∈ galoisOrbit K E hKE a,
      ((minpoly K a).map (algebraMap K E)).IsRoot ω := by
    intro ω hω
    obtain ⟨g, rfl⟩ := (mem_galoisOrbit_iff K E hKE a ω).mp hω
    rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def,
      ← minpoly.algEquiv_eq g a]
    exact minpoly.aeval K (g a)
  have hdvd_map : galoisOrbitPoly K E hKE a ∣ (minpoly K a).map (algebraMap K E) :=
    prod_X_sub_C_dvd_of_forall_isRoot (galoisOrbit K E hKE a) _ hroots
  rw [← map_galoisOrbitMinpoly K E hKE a] at hdvd_map
  have hdvd₂ : galoisOrbitMinpoly K E hKE a ∣ minpoly K a :=
    (Polynomial.map_dvd_map' (algebraMap K E)).mp hdvd_map
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic ha_int) (monic_galoisOrbitMinpoly K E hKE a) hdvd₁
    (Polynomial.natDegree_le_of_dvd hdvd₂ (minpoly.monic ha_int).ne_zero)

private theorem isCoprime_X_sub_C_of_ne {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  refine ⟨-C (a - b)⁻¹, C (a - b)⁻¹, ?_⟩
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  calc
    -C (a - b)⁻¹ * (X - C a) + C (a - b)⁻¹ * (X - C b)
      = C (a - b)⁻¹ * (C a - C b) := by ring
    _ = C ((a - b)⁻¹ * (a - b)) := by rw [← map_sub, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private theorem separable_prod_X_sub_C {F : Type*} [Field F] (s : Finset F) :
    (∏ ω ∈ s, (X - C ω)).Separable := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert ω s hω ih =>
    rw [Finset.prod_insert hω]
    refine (Polynomial.separable_X_sub_C).mul ih ?_
    refine IsCoprime.prod_right fun x hx ↦ ?_
    exact isCoprime_X_sub_C_of_ne fun h ↦ hω (h ▸ hx)

/-- The minimal polynomial `minpoly K a` of any element `a : E` in a finite normal extension
`E / K` is separable. -/
theorem separable_minpoly_of_isNormalExt (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) : (minpoly K a).Separable := by
  rw [← galoisOrbitMinpoly_eq_minpoly K E hKE a,
    ← Polynomial.separable_map (algebraMap K E), map_galoisOrbitMinpoly, galoisOrbitPoly_def]
  exact separable_prod_X_sub_C (galoisOrbit K E hKE a)

/-- The minimal polynomial `minpoly K a` of any element `a : E` in a finite normal extension
`E / K` splits over `E`. -/
theorem splits_minpoly_of_isNormalExt (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (a : E) : ((minpoly K a).map (algebraMap K E)).Splits := by
  rw [← galoisOrbitMinpoly_eq_minpoly K E hKE a, map_galoisOrbitMinpoly, galoisOrbitPoly_def]
  exact Polynomial.Splits.prod fun ω _ ↦ Polynomial.Splits.X_sub_C ω

/-! ### Recovery of intermediate fields from fixing subgroups -/

/-- For a finite normal extension `E / K`, every intermediate field `B` equals the fixed field
of its fixing subgroup `B.fixingSubgroup`. -/
theorem fixedField_fixingSubgroup_eq_of_isNormalExt (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) (B : IntermediateField K E) :
    IntermediateField.fixedField B.fixingSubgroup = B := by
  ext x
  rw [IntermediateField.mem_fixedField_iff]
  have h1 : (∀ f ∈ B.fixingSubgroup, f x = x) ↔ ∀ g : E ≃ₐ[B] E, g x = x := by
    refine ⟨fun h g ↦ ?_, fun h f hf ↦ ?_⟩
    · exact h ((fixingSubgroupMulEquiv K E B).symm g).1 ((fixingSubgroupMulEquiv K E B).symm g).2
    · exact h (fixingSubgroupMulEquiv K E B ⟨f, hf⟩)
  rw [h1, forall_algEquiv_apply_eq_iff_mem_bot B E (isNormalExt_intermediateField K E hKE B) x]
  exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- For a finite normal extension `E / K`, the map sending an intermediate field `B` to its
fixing subgroup `B.fixingSubgroup` is injective. -/
theorem fixingSubgroup_injective_of_isNormalExt (K E : Type*) [Field K] [Field E] [Algebra K E]
    (hKE : IsNormalExt K E) :
    Function.Injective (IntermediateField.fixingSubgroup :
      IntermediateField K E → Subgroup (E ≃ₐ[K] E)) := by
  intro B₁ B₂ h
  have hfix := congrArg IntermediateField.fixedField h
  rwa [fixedField_fixingSubgroup_eq_of_isNormalExt K E hKE B₁,
    fixedField_fixingSubgroup_eq_of_isNormalExt K E hKE B₂] at hfix

end Papers.arxiv_2604_08642
