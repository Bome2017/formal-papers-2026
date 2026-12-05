module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassie Grace and José Felipe Voloch,
   "Algebraic capsets", arXiv:2602.05254 (2026-03-09), https://arxiv.org/abs/2602.05254.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affine Caps, Complete Capsets, Scalar Restriction, and Cardinality Lower Bound

This module formalizes the foundational definitions, equivalences, scalar-restriction transport,
planar examples, and lower bound on complete capsets in `Fin n → ZMod 3`.

1. **Affine caps and complete affine caps (`Set.IsAffineCap`, `Set.IsCompleteAffineCap`)**: Over any
   field `K` and `K`-vector space `V`, a subset `C : Set V` is an affine cap over `K` if no three
   distinct points of `C` are `K`-collinear (equivalently, no affine line meets `C` in three
   distinct points, and any point of `C` in the affine span of two distinct points of `C` coincides
   with one of them). An affine cap `C` is complete if it is not contained in any strictly larger
   affine cap (equivalently, every point outside `C` is `K`-collinear with two distinct points of
   `C`). Both properties are invariant under `K`-linear and `K`-affine equivalences.
2. **Capsets and complete capsets over `ZMod 3` (`Set.IsCapset`, `Set.IsCompleteCapset`,
   `Finset.IsCompleteCapSet`)**: Specializing `K = ZMod 3`, three distinct points `x, y, z` are
   `ZMod 3`-collinear if and only if `x + y + z = 0`. Consequently, `Set.IsCapset` is equivalent to
   having no nontrivial zero-sum triple and to `ThreeAPFree`, and `Set.IsCompleteCapset` means that
   every point outside `C` sums with two points of `C` to `0`. Every capset in a finite
   `ZMod 3`-module extends to a complete capset, and coercion bridges `Finset.IsCapSet` and
   `Finset.IsCompleteCapSet` on `Fin n → ZMod 3` with `Set.IsCapset` and `Set.IsCompleteCapset`.
3. **Scalar restriction and basis coordinates (`Set.IsAffineCap.isCapset`,
   `GaloisField.exists_isCapset_not_isAffineCap`, `Basis.piFinEquiv`,
   `GaloisField.zmodThreeBasis`)**: Restricting scalars from a `ZMod 3`-field extension `K` sends
   every `K`-affine cap to a capset, whereas over `GaloisField 3 2` an explicit `4`-point subset on
   an `𝔽_9`-line is a capset that is not an `𝔽_9`-cap. Choosing a `ZMod 3`-basis of `K` yields
   explicit `ZMod 3`-linear equivalences `(Fin d → K) ≃ₗ[ZMod 3] (Fin (d * m) → ZMod 3)`,
   `(K × K) ≃ₗ[ZMod 3] (Fin (2 * m) → ZMod 3)`, and
   `(K × K × K) ≃ₗ[ZMod 3] (Fin (3 * m) → ZMod 3)`, together with finite-set transport for
   `GaloisField 3 m`.
4. **Cardinality lower bound for complete capsets and the planar parabola**: Every complete capset
   `A` in `Fin n → ZMod 3` satisfies `3 ^ n ≤ A.card * (A.card + 1) / 2`. As a consequence, for
   `2 ≤ m`, the affine parabola `{(x, x ^ 2) | x : GaloisField 3 m}` in `GaloisField 3 m ×
   GaloisField 3 m` is a complete affine cap over `GaloisField 3 m` that is not a complete capset.

## Main declarations

* `Set.IsAffineCap`, `Set.isAffineCap_def`, `Set.isAffineCap_iff`,
  `Set.isAffineCap_iff_notMem_affineSpan`, `Set.isAffineCap_iff_no_affineLine`,
  `Set.IsAffineCap.mono`, `Set.isAffineCap_empty`, `Set.isAffineCap_singleton`,
  `Set.isAffineCap_pair`, `Set.IsAffineCap.image_linearEquiv`,
  `Set.isAffineCap_image_linearEquiv_iff`, `Set.IsAffineCap.image_affineEquiv`,
  `Set.isAffineCap_image_affineEquiv_iff`: affine caps over a field `K`.
* `Set.IsCompleteAffineCap`, `Set.isCompleteAffineCap_def`, `Set.isCompleteAffineCap_iff_insert`,
  `Set.isCompleteAffineCap_iff_exists_collinear_pair`, `Set.IsCompleteAffineCap.image_linearEquiv`,
  `Set.isCompleteAffineCap_image_linearEquiv_iff`, `Set.IsCompleteAffineCap.image_affineEquiv`,
  `Set.isCompleteAffineCap_image_affineEquiv_iff`: complete affine caps over `K`.
* `Set.IsCapset`, `Set.IsCompleteCapset`, `Set.collinear_zmod_three_triple_iff`,
  `Set.isCapset_iff_add_eq_zero`, `Set.isCapset_iff_threeAPFree`,
  `Set.isCompleteCapset_iff_exists_ne_add_eq_zero`, `Set.isCompleteCapset_iff_exists_add_eq_zero`,
  `Set.IsCapset.exists_superset_isCompleteCapset`: capsets and complete capsets over `ZMod 3`.
* `Finset.IsCompleteCapSet`, `Finset.isCapset_coe_iff`, `Finset.isCompleteCapSet_coe_iff`,
  `Finset.isCompleteCapSet_iff_exists_add_eq_zero`,
  `Finset.IsCapSet.exists_superset_isCompleteCapSet`: finset complete capsets in `Fin n → ZMod 3`.
* `Set.IsAffineCap.restrictScalars`, `Set.IsAffineCap.isCapset`,
  `GaloisField.exists_isCapset_not_isAffineCap`, `Basis.piFinEquiv`,
  `Basis.prodFinEquiv`, `Basis.prodThreeFinEquiv`, `GaloisField.zmodThreeBasis`,
  `GaloisField.piToFinset`, `GaloisField.prodToFinset`, `GaloisField.prodThreeToFinset`:
  scalar restriction, converse counterexample, and coordinate transport to `Fin (d * m) → ZMod 3`.
* `Finset.IsCompleteCapSet.two_mul_three_pow_le_card_mul_succ`,
  `Finset.IsCompleteCapSet.three_pow_le_card_mul_succ_div_two`,
  `Set.IsCompleteCapset.two_mul_three_pow_le_ncard_mul_succ`,
  `Set.IsCompleteCapset.three_pow_le_ncard_mul_succ_div_two`: complete-capset size lower bound.
* `Set.isAffineCap_scaledParabola`, `Set.isAffineCap_parabola`,
  `GaloisField.isCompleteAffineCap_parabola`, `GaloisField.not_isCompleteCapset_parabola`,
  `GaloisField.isCompleteAffineCap_and_not_isCompleteCapset_parabola`: planar parabola witness.

## Source correspondence

Corresponds to Section 1 (Introduction) of Grace and Voloch, *Algebraic capsets*,
`arXiv:2602.05254` (`merged.tex`, lines 368–442):

* Definition 1.1 and 3-AP equivalence (lines 383–385, 434): `Set.IsCapset`,
  `Set.IsCompleteCapset`, `Finset.IsCompleteCapSet`, `Set.isCapset_iff_add_eq_zero`,
  `Set.isCapset_iff_threeAPFree`, `Set.isCompleteCapset_iff_exists_add_eq_zero`.
* Basis identification and affine caps over `𝔽_q` (lines 403–416): `Set.IsAffineCap`,
  `Set.IsCompleteAffineCap`, `Set.isCompleteAffineCap_iff_exists_collinear_pair`,
  `Set.IsAffineCap.isCapset`, `GaloisField.exists_isCapset_not_isAffineCap`,
  `Basis.piFinEquiv`, `Basis.prodFinEquiv`, `Basis.prodThreeFinEquiv`,
  `GaloisField.zmodThreeBasis`.
*  (lines 421–432):
  `Finset.IsCompleteCapSet.three_pow_le_card_mul_succ_div_two`,
  `Finset.IsCompleteCapSet.two_mul_three_pow_le_card_mul_succ`,
  `Set.IsCompleteCapset.three_pow_le_ncard_mul_succ_div_two`.
* Planar conic remark (lines 416–417):
  `GaloisField.isCompleteAffineCap_parabola`, `GaloisField.not_isCompleteCapset_parabola`,
  `GaloisField.isCompleteAffineCap_and_not_isCompleteCapset_parabola`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_05254

/-! ### 1. Affine Caps and Complete Affine Caps over an Arbitrary Field -/

namespace Set
open _root_.Set

section AffineCap

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A subset `C` of a `K`-vector space `V` is an *affine cap* over `K` if no three distinct points
of `C` are `K`-collinear. -/
def IsAffineCap (C : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C →
    x ≠ y → y ≠ z → x ≠ z → ¬ Collinear K ({x, y, z} : Set V)

theorem isAffineCap_def (C : Set V) :
    Set.IsAffineCap K C =
      (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C →
        x ≠ y → y ≠ z → x ≠ z → ¬ Collinear K ({x, y, z} : Set V)) := rfl

@[grind =]
theorem isAffineCap_iff (C : Set V) :
    Set.IsAffineCap K C ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C →
        x ≠ y → y ≠ z → x ≠ z → ¬ Collinear K ({x, y, z} : Set V) := Iff.rfl

/-- A subset `C` of `V` is an affine cap over `K` if and only if every point of `C` lying on the
`K`-affine line spanned by two distinct points `x, y ∈ C` equals either `x` or `y`. -/
theorem isAffineCap_iff_notMem_affineSpan (C : Set V) :
    Set.IsAffineCap K C ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C →
        x ≠ y → z ∈ affineSpan K ({x, y} : Set V) → z = x ∨ z = y := by
  constructor
  · intro hC x hx y hy z hz hxy hz_mem
    by_contra hne
    push Not at hne
    have hcol : Collinear K ({z, x, y} : Set V) :=
      collinear_insert_of_mem_affineSpan_pair hz_mem
    have hset : ({z, x, y} : Set V) = {x, y, z} := by
      ext u
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    rw [hset] at hcol
    exact hC hx hy hz hxy hne.2.symm hne.1.symm hcol
  · intro h x hx y hy z hz hxy hyz hxz hcol
    have hz_mem : z ∈ affineSpan K ({x, y} : Set V) :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
    rcases h hx hy hz hxy hz_mem with rfl | rfl
    · exact hxz rfl
    · exact hyz rfl

/-- A subset `C` of `V` is an affine cap over `K` if and only if no `1`-dimensional `K`-affine
subspace of `V` contains three pairwise distinct points of `C`. -/
theorem isAffineCap_iff_no_affineLine (C : Set V) :
    Set.IsAffineCap K C ↔
      ¬ ∃ L : AffineSubspace K V, Module.rank K L.direction = 1 ∧
        ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C,
          x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x ∈ L ∧ y ∈ L ∧ z ∈ L := by
  constructor
  · rintro hC ⟨L, hrank, x, hx, y, hy, z, hz, hxy, hyz, hxz, hxL, hyL, hzL⟩
    have hsub : ({x, y, z} : Set V) ⊆ (L : Set V) := by
      rintro u (rfl | rfl | rfl) <;> assumption
    have hspan_le : affineSpan K ({x, y, z} : Set V) ≤ L := affineSpan_le.mpr hsub
    have hdir_le : vectorSpan K ({x, y, z} : Set V) ≤ L.direction := by
      rw [← direction_affineSpan]
      exact AffineSubspace.direction_le hspan_le
    have hcol : Collinear K ({x, y, z} : Set V) := by
      rw [collinear_iff_rank_le_one]
      exact (Submodule.rank_mono hdir_le).trans_eq hrank
    exact hC hx hy hz hxy hyz hxz hcol
  · intro hno x hx y hy z hz hxy hyz hxz hcol
    apply hno
    refine ⟨affineSpan K ({x, y, z} : Set V), ?_, x, hx, y, hy, z, hz, hxy, hyz, hxz,
      subset_affineSpan K _ (by simp), subset_affineSpan K _ (by simp),
      subset_affineSpan K _ (by simp)⟩
    rw [direction_affineSpan]
    refine le_antisymm hcol ?_
    have hv_ne : y -ᵥ x ≠ 0 := vsub_ne_zero.mpr hxy.symm
    have hv_mem : y -ᵥ x ∈ vectorSpan K ({x, y, z} : Set V) :=
      vsub_mem_vectorSpan K (by simp) (by simp)
    have hspan_le : K ∙ (y -ᵥ x) ≤ vectorSpan K ({x, y, z} : Set V) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem
    have hrank1 : Module.rank K (K ∙ (y -ᵥ x)) = 1 := by
      rw [← Module.finrank_eq_rank, finrank_span_singleton hv_ne, Nat.cast_one]
    calc (1 : Cardinal)
        = Module.rank K (K ∙ (y -ᵥ x)) := hrank1.symm
      _ ≤ Module.rank K (vectorSpan K ({x, y, z} : Set V)) := Submodule.rank_mono hspan_le

variable {K}

/-- Every subset of an affine cap over `K` is an affine cap over `K`. -/
theorem IsAffineCap.mono {C₁ C₂ : Set V} (hC₂ : Set.IsAffineCap K C₂) (hsub : C₁ ⊆ C₂) :
    Set.IsAffineCap K C₁ :=
  fun _ hx _ hy _ hz ↦ hC₂ (hsub hx) (hsub hy) (hsub hz)

variable (K)

/-- The empty set is an affine cap over `K`. -/
@[simp]
theorem isAffineCap_empty : Set.IsAffineCap K (∅ : Set V) :=
  fun _ hx ↦ False.elim hx

/-- Every singleton in `V` is an affine cap over `K`. -/
@[simp]
theorem isAffineCap_singleton (a : V) : Set.IsAffineCap K ({a} : Set V) := by
  rintro x rfl y rfl _ _ hxy
  exact False.elim (hxy rfl)

/-- Every pair of points in `V` is an affine cap over `K`. -/
theorem isAffineCap_pair (a b : V) : Set.IsAffineCap K ({a, b} : Set V) := by
  rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl) hxy hyz hxz
  · exact False.elim (hxy rfl)
  · exact False.elim (hxy rfl)
  · exact False.elim (hxz rfl)
  · exact False.elim (hyz rfl)
  · exact False.elim (hyz rfl)
  · exact False.elim (hxz rfl)
  · exact False.elim (hxy rfl)
  · exact False.elim (hxy rfl)

variable {K}

private lemma collinear_image_affineMap {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ᵃ[K] W) {s : Set V} (hs : Collinear K s) : Collinear K (f '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  rcases hs with ⟨p₀, v, hv⟩
  refine ⟨f p₀, f.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rcases hv p hp with ⟨r, rfl⟩
  exact ⟨r, by rw [AffineMap.map_vadd, f.linear.map_smul]⟩

/-- The image of an affine cap under a `K`-affine equivalence is an affine cap. -/
theorem IsAffineCap.image_affineEquiv {W : Type*} [AddCommGroup W] [Module K W]
    {C : Set V} (hC : Set.IsAffineCap K C) (e : V ≃ᵃ[K] W) : Set.IsAffineCap K (e '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz hcol
  have hxy' : x ≠ y := fun h ↦ hxy (congrArg e h)
  have hyz' : y ≠ z := fun h ↦ hyz (congrArg e h)
  have hxz' : x ≠ z := fun h ↦ hxz (congrArg e h)
  have himg : (e.symm.toAffineMap '' ({e x, e y, e z} : Set W)) = {x, y, z} := by
    simp [image_insert_eq]
  have hcol' : Collinear K ({x, y, z} : Set V) :=
    himg ▸ collinear_image_affineMap e.symm.toAffineMap hcol
  exact hC hx hy hz hxy' hyz' hxz' hcol'

@[simp]
theorem isAffineCap_image_affineEquiv_iff {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ᵃ[K] W) (C : Set V) : Set.IsAffineCap K (e '' C) ↔ Set.IsAffineCap K C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have himg : e.symm '' (e '' C) = C := by
    ext x
    simp
  exact himg ▸ h.image_affineEquiv e.symm

/-- The image of an affine cap under a `K`-linear equivalence is an affine cap. -/
theorem IsAffineCap.image_linearEquiv {W : Type*} [AddCommGroup W] [Module K W]
    {C : Set V} (hC : Set.IsAffineCap K C) (e : V ≃ₗ[K] W) : Set.IsAffineCap K (e '' C) :=
  hC.image_affineEquiv e.toAffineEquiv

@[simp]
theorem isAffineCap_image_linearEquiv_iff {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (C : Set V) : Set.IsAffineCap K (e '' C) ↔ Set.IsAffineCap K C :=
  isAffineCap_image_affineEquiv_iff e.toAffineEquiv C

variable (K)

/-- A subset `C` of a `K`-vector space `V` is a *complete affine cap* over `K` if `C` is an affine
cap over `K` that is not contained in any strictly larger affine cap over `K`. -/
def IsCompleteAffineCap (C : Set V) : Prop :=
  Set.IsAffineCap K C ∧ ∀ C' : Set V, Set.IsAffineCap K C' → C ⊆ C' → C' = C

theorem isCompleteAffineCap_def (C : Set V) :
    Set.IsCompleteAffineCap K C =
      (Set.IsAffineCap K C ∧ ∀ C' : Set V, Set.IsAffineCap K C' → C ⊆ C' → C' = C) := rfl

variable {K}

/-- Every complete affine cap over `K` is an affine cap over `K`. -/
theorem IsCompleteAffineCap.isAffineCap {C : Set V} (hC : Set.IsCompleteAffineCap K C) :
    Set.IsAffineCap K C := hC.1

variable (K)

/-- An affine cap `C` is complete over `K` if and only if adjoining any point outside `C` destroys
the affine-cap property. -/
theorem isCompleteAffineCap_iff_insert (C : Set V) :
    IsCompleteAffineCap K C ↔ IsAffineCap K C ∧ ∀ p ∉ C, ¬ IsAffineCap K (insert p C) := by
  refine ⟨fun ⟨hC, hmax⟩ ↦ ⟨hC, fun p hp hins ↦ ?_⟩, fun ⟨hC, hins⟩ ↦ ⟨hC, fun C' hC' hsub ↦ ?_⟩⟩
  · have heq : insert p C = C := hmax (insert p C) hins (subset_insert p C)
    have hpC : p ∈ C := heq ▸ mem_insert p C
    exact hp hpC
  · refine Subset.antisymm (fun p hp' ↦ ?_) hsub
    by_contra hp
    exact hins p hp (hC'.mono (insert_subset hp' hsub))

/-- A subset `C` is a complete affine cap over `K` if and only if `C` is an affine cap over `K` and
every point `p ∉ C` is `K`-collinear with two distinct points of `C`. -/
theorem isCompleteAffineCap_iff_exists_collinear_pair (C : Set V) :
    Set.IsCompleteAffineCap K C ↔
      Set.IsAffineCap K C ∧ ∀ p ∉ C, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ Collinear K ({p, x, y} : Set V) := by
  rw [isCompleteAffineCap_iff_insert]
  refine and_congr_right fun hC ↦ forall₂_congr fun p hp ↦ ?_
  constructor
  · intro hnot
    rw [isAffineCap_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hcol⟩
    rcases mem_insert_iff.mp ha with rfl | haC
    · have hbC : b ∈ C := (mem_insert_iff.mp hb).resolve_left hab.symm
      have hcC : c ∈ C := (mem_insert_iff.mp hc).resolve_left hac.symm
      exact ⟨b, hbC, c, hcC, hbc, hcol⟩
    · rcases mem_insert_iff.mp hb with rfl | hbC
      · have hcC : c ∈ C := (mem_insert_iff.mp hc).resolve_left hbc.symm
        have hset : ({a, b, c} : Set V) = {b, a, c} := by
          ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
        exact ⟨a, haC, c, hcC, hac, hset ▸ hcol⟩
      · rcases mem_insert_iff.mp hc with rfl | hcC
        · have hset : ({a, b, c} : Set V) = {c, a, b} := by
            ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
          exact ⟨a, haC, b, hbC, hab, hset ▸ hcol⟩
        · exact False.elim (hC haC hbC hcC hab hbc hac hcol)
  · rintro ⟨x, hx, y, hy, hxy, hcol⟩ hins
    have hpx : p ≠ x := fun h ↦ hp (h ▸ hx)
    have hpy : p ≠ y := fun h ↦ hp (h ▸ hy)
    exact hins (mem_insert p C) (mem_insert_of_mem p hx) (mem_insert_of_mem p hy)
      hpx hxy hpy hcol

variable {K}

/-- The image of a complete affine cap under a `K`-affine equivalence is a complete affine cap. -/
theorem IsCompleteAffineCap.image_affineEquiv {W : Type*} [AddCommGroup W] [Module K W]
    {C : Set V} (hC : Set.IsCompleteAffineCap K C) (e : V ≃ᵃ[K] W) :
    Set.IsCompleteAffineCap K (e '' C) := by
  refine ⟨hC.1.image_affineEquiv e, fun C' hC' hsub ↦ ?_⟩
  have hsub' : C ⊆ e.symm '' C' := by
    intro x hx
    exact ⟨e x, hsub (mem_image_of_mem e hx), e.symm_apply_apply x⟩
  have heq : e.symm '' C' = C := hC.2 (e.symm '' C') (hC'.image_affineEquiv e.symm) hsub'
  have himg : C' = e '' (e.symm '' C') := by
    ext w
    constructor
    · intro hw
      exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
    · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
      simpa using hu
  exact himg.trans (congrArg (e '' ·) heq)

@[simp]
theorem isCompleteAffineCap_image_affineEquiv_iff {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ᵃ[K] W) (C : Set V) :
    Set.IsCompleteAffineCap K (e '' C) ↔ Set.IsCompleteAffineCap K C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have himg : e.symm '' (e '' C) = C := by ext x; simp
  exact himg ▸ h.image_affineEquiv e.symm

/-- The image of a complete affine cap under a `K`-linear equivalence is a complete affine cap. -/
theorem IsCompleteAffineCap.image_linearEquiv {W : Type*} [AddCommGroup W] [Module K W]
    {C : Set V} (hC : Set.IsCompleteAffineCap K C) (e : V ≃ₗ[K] W) :
    Set.IsCompleteAffineCap K (e '' C) :=
  hC.image_affineEquiv e.toAffineEquiv

@[simp]
theorem isCompleteAffineCap_image_linearEquiv_iff {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (C : Set V) :
    Set.IsCompleteAffineCap K (e '' C) ↔ Set.IsCompleteAffineCap K C :=
  isCompleteAffineCap_image_affineEquiv_iff e.toAffineEquiv C

end AffineCap

/-! ### 2. Capsets and Complete Capsets over `ZMod 3` -/

section Capset

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

/-- A subset `C` of a `ZMod 3`-module `V` is a *capset* if no three distinct points of `C` are
`ZMod 3`-collinear. -/
def IsCapset (C : Set V) : Prop :=
  Set.IsAffineCap (ZMod 3) C

theorem isCapset_def (C : Set V) : Set.IsCapset C = Set.IsAffineCap (ZMod 3) C := rfl

/-- A subset `C` of a `ZMod 3`-module `V` is a *complete capset* if it is a capset not contained in
any strictly larger capset. -/
def IsCompleteCapset (C : Set V) : Prop :=
  Set.IsCompleteAffineCap (ZMod 3) C

theorem isCompleteCapset_def (C : Set V) :
    IsCompleteCapset C = IsCompleteAffineCap (ZMod 3) C := rfl

/-- Every subset of a capset is a capset. -/
theorem IsCapset.mono {C₁ C₂ : Set V} (hC₂ : Set.IsCapset C₂) (hsub : C₁ ⊆ C₂) : Set.IsCapset C₁ :=
  IsAffineCap.mono hC₂ hsub

/-- The empty subset of `V` is a capset. -/
@[simp]
theorem isCapset_empty : Set.IsCapset (∅ : Set V) :=
  isAffineCap_empty (ZMod 3)

/-- Every singleton subset of `V` is a capset. -/
@[simp]
theorem isCapset_singleton (a : V) : Set.IsCapset ({a} : Set V) :=
  isAffineCap_singleton (ZMod 3) a

/-- Every two-element subset of `V` is a capset. -/
theorem isCapset_pair (a b : V) : Set.IsCapset ({a, b} : Set V) :=
  isAffineCap_pair (ZMod 3) a b

/-- Every complete capset is a capset. -/
theorem IsCompleteCapset.isCapset {C : Set V} (hC : Set.IsCompleteCapset C) : Set.IsCapset C := hC.1

/-- `ZMod 3`-affine equivalences preserve capsets. -/
theorem IsCapset.image_affineEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
    {C : Set V} (hC : Set.IsCapset C) (e : V ≃ᵃ[ZMod 3] W) : Set.IsCapset (e '' C) :=
  IsAffineCap.image_affineEquiv hC e

@[simp]
theorem isCapset_image_affineEquiv_iff {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
    (e : V ≃ᵃ[ZMod 3] W) (C : Set V) : Set.IsCapset (e '' C) ↔ Set.IsCapset C :=
  isAffineCap_image_affineEquiv_iff e C

/-- `ZMod 3`-linear equivalences preserve capsets. -/
theorem IsCapset.image_linearEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
    {C : Set V} (hC : Set.IsCapset C) (e : V ≃ₗ[ZMod 3] W) : Set.IsCapset (e '' C) :=
  IsAffineCap.image_linearEquiv hC e

@[simp]
theorem isCapset_image_linearEquiv_iff {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
    (e : V ≃ₗ[ZMod 3] W) (C : Set V) : Set.IsCapset (e '' C) ↔ Set.IsCapset C :=
  isAffineCap_image_linearEquiv_iff e C

/-- `ZMod 3`-affine equivalences preserve complete capsets. -/
theorem IsCompleteCapset.image_affineEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
    {C : Set V} (hC : IsCompleteCapset C) (e : V ≃ᵃ[ZMod 3] W) : IsCompleteCapset (e '' C) :=
  IsCompleteAffineCap.image_affineEquiv hC e

@[simp]
theorem isCompleteCapset_image_affineEquiv_iff {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
    (e : V ≃ᵃ[ZMod 3] W) (C : Set V) : Set.IsCompleteCapset (e '' C) ↔ Set.IsCompleteCapset C :=
  isCompleteAffineCap_image_affineEquiv_iff e C

/-- `ZMod 3`-linear equivalences preserve complete capsets. -/
theorem IsCompleteCapset.image_linearEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
    {C : Set V} (hC : IsCompleteCapset C) (e : V ≃ₗ[ZMod 3] W) : IsCompleteCapset (e '' C) :=
  IsCompleteAffineCap.image_linearEquiv hC e

@[simp]
theorem isCompleteCapset_image_linearEquiv_iff {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
    (e : V ≃ₗ[ZMod 3] W) (C : Set V) : Set.IsCompleteCapset (e '' C) ↔ Set.IsCompleteCapset C :=
  isCompleteAffineCap_image_linearEquiv_iff e C

private lemma add_self_add_self_eq_zero_of_module_zmod3 (v : V) : v + v + v = 0 := by
  have h1 : ((1 : ZMod 3) + 1 + 1) • v = (0 : ZMod 3) • v := rfl
  simpa only [add_smul, one_smul, zero_smul] using h1

private lemma two_smul_eq_neg_of_module_zmod3 (v : V) : (2 : ZMod 3) • v = -v := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2, neg_one_smul]

/-- In any `ZMod 3`-module `V`, three pairwise distinct points `x, y, z` are `ZMod 3`-collinear if
and only if `x + y + z = 0`. -/
theorem collinear_zmod_three_triple_iff {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Collinear (ZMod 3) ({x, y, z} : Set V) ↔ x + y + z = 0 := by
  constructor
  · intro hcol
    have hz_mem : z ∈ line[ZMod 3, x, y] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz_mem
    rcases hz_mem with ⟨r, hr⟩
    rw [AffineMap.lineMap_apply_module'] at hr
    fin_cases r
    · change (0 : ZMod 3) • (y - x) + x = z at hr
      rw [zero_smul, zero_add] at hr
      exact False.elim (hxz hr)
    · change (1 : ZMod 3) • (y - x) + x = z at hr
      rw [one_smul, sub_add_cancel] at hr
      exact False.elim (hyz hr)
    · change (2 : ZMod 3) • (y - x) + x = z at hr
      rw [two_smul_eq_neg_of_module_zmod3] at hr
      rw [← hr]
      calc x + y + (-(y - x) + x) = x + x + x := by abel
        _ = 0 := add_self_add_self_eq_zero_of_module_zmod3 x
  · intro hsum
    have hz_eq : AffineMap.lineMap x y (2 : ZMod 3) = z := by
      rw [AffineMap.lineMap_apply_module', two_smul_eq_neg_of_module_zmod3]
      have h3 := add_self_add_self_eq_zero_of_module_zmod3 x
      calc -(y - x) + x = (x + x + x) - (x + y) := by abel
        _ = (x + y + z) - (x + y) := by rw [h3, hsum]
        _ = z := by abel
    have hz_mem : z ∈ line[ZMod 3, x, y] :=
      hz_eq ▸ AffineMap.lineMap_mem_affineSpan_pair (2 : ZMod 3) x y
    have hcol : Collinear (ZMod 3) ({z, x, y} : Set V) :=
      collinear_insert_of_mem_affineSpan_pair hz_mem
    have hset : ({z, x, y} : Set V) = {x, y, z} := by
      ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    exact hset ▸ hcol

private lemma eq_and_eq_of_add_eq_zero_of_not_pairwise_ne {x y z : V}
    (hsum : x + y + z = 0) (hnot : ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z)) : x = y ∧ y = z := by
  by_cases hxy : x = y
  · subst hxy
    have h3 := add_self_add_self_eq_zero_of_module_zmod3 x
    have hzx : z = x := by
      calc z = (x + x + z) - (x + x) := by abel
        _ = (x + x + x) - (x + x) := by rw [hsum, h3]
        _ = x := by abel
    exact ⟨rfl, hzx.symm⟩
  · by_cases hyz : y = z
    · subst hyz
      have h3 := add_self_add_self_eq_zero_of_module_zmod3 y
      have hxy' : x = y := by
        calc x = (x + y + y) - (y + y) := by abel
          _ = (y + y + y) - (y + y) := by rw [hsum, h3]
          _ = y := by abel
      exact ⟨hxy', rfl⟩
    · have hxz : x = z := by tauto
      subst hxz
      have h3 := add_self_add_self_eq_zero_of_module_zmod3 x
      have hyx : y = x := by
        calc y = (x + y + x) - (x + x) := by abel
          _ = (x + x + x) - (x + x) := by rw [hsum, h3]
          _ = x := by abel
      exact ⟨hyx.symm, hyx⟩

/-- A subset `C` of a `ZMod 3`-module `V` is a capset if and only if `x + y + z = 0` for
`x, y, z ∈ C` forces `x = y` and `y = z`. -/
theorem isCapset_iff_add_eq_zero (C : Set V) :
    IsCapset C ↔ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C → x + y + z = 0 → x = y ∧ y = z := by
  rw [isCapset_def, isAffineCap_iff]
  constructor
  · intro hC x hx y hy z hz hsum
    by_cases hdist : x ≠ y ∧ y ≠ z ∧ x ≠ z
    · exact False.elim (hC hx hy hz hdist.1 hdist.2.1 hdist.2.2
        ((collinear_zmod_three_triple_iff hdist.1 hdist.2.1 hdist.2.2).mpr hsum))
    · exact eq_and_eq_of_add_eq_zero_of_not_pairwise_ne hsum hdist
  · intro h x hx y hy z hz hxy hyz hxz hcol
    have hsum : x + y + z = 0 := (collinear_zmod_three_triple_iff hxy hyz hxz).mp hcol
    exact hxy (h hx hy hz hsum).1

/-- Over `ZMod 3`, being a capset is equivalent to containing no nontrivial three-term arithmetic
progression (`ThreeAPFree`). -/
theorem isCapset_iff_threeAPFree (C : Set V) : Set.IsCapset C ↔ ThreeAPFree C := by
  rw [isCapset_iff_add_eq_zero]
  have hsum_iff : ∀ a b c : V, a + b + c = 0 ↔ a + c = b + b := fun a b c ↦ by
    have h3 := add_self_add_self_eq_zero_of_module_zmod3 b
    constructor
    · intro h
      calc a + c = (a + b + c) - b := by abel
        _ = (b + b + b) - b := by rw [h, h3]
        _ = b + b := by abel
    · intro h
      calc a + b + c = (a + c) + b := by abel
        _ = b + b + b := by rw [h]
        _ = 0 := h3
  constructor
  · intro hC a ha b hb c hc habc
    exact (hC ha hb hc ((hsum_iff a b c).mpr habc)).1
  · intro hAP a ha b hb c hc hsum
    have habc : a + c = b + b := (hsum_iff a b c).mp hsum
    have hab : a = b := hAP ha hb hc habc
    exact eq_and_eq_of_add_eq_zero_of_not_pairwise_ne hsum (fun h ↦ h.1 hab)

/-- A subset `C` of a `ZMod 3`-module `V` is a complete capset if and only if `C` is a capset and
for every `p ∉ C` there exist two distinct points `x, y ∈ C` with `p + x + y = 0`. -/
theorem isCompleteCapset_iff_exists_ne_add_eq_zero (C : Set V) :
    Set.IsCompleteCapset C ↔
      Set.IsCapset C ∧ ∀ p ∉ C, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ p + x + y = 0 := by
  rw [isCompleteCapset_def, isCompleteAffineCap_iff_exists_collinear_pair, ← isCapset_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  refine exists_congr fun x ↦ and_congr_right fun hx ↦
    exists_congr fun y ↦ and_congr_right fun hy ↦ and_congr_right fun hxy ↦ ?_
  have hpx : p ≠ x := fun h ↦ hp (h ▸ hx)
  have hpy : p ≠ y := fun h ↦ hp (h ▸ hy)
  exact collinear_zmod_three_triple_iff hpx hxy hpy

/-- A subset `C` of a `ZMod 3`-module `V` is a complete capset if and only if `C` is a capset and
for every `p ∉ C` there exist `x, y ∈ C` with `p + x + y = 0` (distinctness of `x` and `y` holds
automatically whenever `p ∉ C`). -/
theorem isCompleteCapset_iff_exists_add_eq_zero (C : Set V) :
    Set.IsCompleteCapset C ↔
      Set.IsCapset C ∧ ∀ p ∉ C, ∃ x ∈ C, ∃ y ∈ C, p + x + y = 0 := by
  rw [isCompleteCapset_iff_exists_ne_add_eq_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  constructor
  · rintro ⟨x, hx, y, hy, _, hsum⟩
    exact ⟨x, hx, y, hy, hsum⟩
  · rintro ⟨x, hx, y, hy, hsum⟩
    refine ⟨x, hx, y, hy, ?_, hsum⟩
    rintro rfl
    have h3 := add_self_add_self_eq_zero_of_module_zmod3 x
    have hpx : p = x := by
      calc p = (p + x + x) - (x + x) := by abel
        _ = (x + x + x) - (x + x) := by rw [hsum, h3]
        _ = x := by abel
    exact hp (hpx ▸ hx)

/-- Every capset in a finite `ZMod 3`-module is contained in a complete capset. -/
theorem IsCapset.exists_superset_isCompleteCapset [Finite V] {C : Set V} (hC : Set.IsCapset C) :
    ∃ C' : Set V, C ⊆ C' ∧ Set.IsCompleteCapset C' := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ S : Set V, C ⊆ S ∧ Set.IsCapset S ∧ S.ncard = k
  have hC_le : C.ncard ≤ Nat.card V :=
    (ncard_le_ncard (subset_univ C) (toFinite univ)).trans_eq (ncard_univ V)
  have hPC : P C.ncard := ⟨C, Subset.rfl, hC, rfl⟩
  let k₀ : ℕ := Nat.findGreatest P (Nat.card V)
  rcases Nat.findGreatest_spec hC_le hPC with ⟨C', hCC', hC'cap, hC'card⟩
  refine ⟨C', hCC', hC'cap, fun C'' hC''cap hsub ↦ ?_⟩
  have hC''_le : C''.ncard ≤ Nat.card V :=
    (ncard_le_ncard (subset_univ C'') (toFinite univ)).trans_eq (ncard_univ V)
  have hk : C''.ncard ≤ C'.ncard :=
    hC'card.symm ▸ Nat.le_findGreatest hC''_le ⟨C'', hCC'.trans hsub, hC''cap, rfl⟩
  exact (eq_of_subset_of_ncard_le hsub hk (toFinite C'')).symm

end Capset

end Set

namespace Finset
open _root_.Finset

/-- A finite subset `A ⊆ Fin n → ZMod 3` is a *complete cap set* if `A` is a cap set and no
strictly larger subset of `Fin n → ZMod 3` is a cap set. -/
def IsCompleteCapSet {n : ℕ} (A : Finset (Fin n → ZMod 3)) : Prop :=
  A.IsCapSet ∧ ∀ B : Finset (Fin n → ZMod 3), B.IsCapSet → A ⊆ B → B = A

theorem isCompleteCapSet_def {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    Finset.IsCompleteCapSet A =
      (A.IsCapSet ∧ ∀ B : Finset (Fin n → ZMod 3), B.IsCapSet → A ⊆ B → B = A) := rfl

/-- Every complete cap set in `Fin n → ZMod 3` is a cap set. -/
theorem IsCompleteCapSet.isCapSet {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : Finset.IsCompleteCapSet A) : A.IsCapSet := hA.1

@[simp, grind =]
theorem isCapset_coe_iff {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    Set.IsCapset (A : Set (Fin n → ZMod 3)) ↔ A.IsCapSet := by
  rw [Set.isCapset_iff_add_eq_zero, Finset.isCapSet_iff]
  simp only [mem_coe]

@[simp, grind =]
theorem isCompleteCapSet_coe_iff {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    Set.IsCompleteCapset (A : Set (Fin n → ZMod 3)) ↔ Finset.IsCompleteCapSet A := by
  classical
  rw [Set.isCompleteCapset_def, Set.isCompleteAffineCap_def, ← Set.isCapset_def,
    isCompleteCapSet_def, isCapset_coe_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmax B hB hAB
    have hB' : Set.IsCapset (B : Set (Fin n → ZMod 3)) := (isCapset_coe_iff B).mpr hB
    exact coe_inj.mp (hmax B hB' (coe_subset.mpr hAB))
  · intro hmax C' hC' hAC'
    let B : Finset (Fin n → ZMod 3) := (Set.toFinite C').toFinset
    have hBcoe : (B : Set (Fin n → ZMod 3)) = C' := Set.Finite.coe_toFinset _
    have hBcap : B.IsCapSet := (isCapset_coe_iff B).mp (hBcoe.symm ▸ hC')
    have hAB : A ⊆ B := coe_subset.mp (hBcoe.symm ▸ hAC')
    rw [← hBcoe, hmax B hBcap hAB]

/-- A finset `A ⊆ Fin n → ZMod 3` is a complete cap set if and only if `A` is a cap set and every
`p ∉ A` satisfies `p + x + y = 0` for two distinct elements `x, y ∈ A`. -/
theorem isCompleteCapSet_iff_exists_ne_add_eq_zero {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    Finset.IsCompleteCapSet A ↔
      A.IsCapSet ∧ ∀ p ∉ A, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ p + x + y = 0 := by
  rw [← isCompleteCapSet_coe_iff, Set.isCompleteCapset_iff_exists_ne_add_eq_zero,
    isCapset_coe_iff]
  simp only [mem_coe]

/-- A finset `A ⊆ Fin n → ZMod 3` is a complete cap set if and only if `A` is a cap set and every
`p ∉ A` satisfies `p + x + y = 0` for some `x, y ∈ A`. -/
theorem isCompleteCapSet_iff_exists_add_eq_zero {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    Finset.IsCompleteCapSet A ↔
      A.IsCapSet ∧ ∀ p ∉ A, ∃ x ∈ A, ∃ y ∈ A, p + x + y = 0 := by
  rw [← isCompleteCapSet_coe_iff, Set.isCompleteCapset_iff_exists_add_eq_zero, isCapset_coe_iff]
  simp only [mem_coe]

/-- Every cap set in `Fin n → ZMod 3` extends to a complete cap set in `Fin n → ZMod 3`. -/
theorem IsCapSet.exists_superset_isCompleteCapSet {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) :
    ∃ B : Finset (Fin n → ZMod 3), A ⊆ B ∧ Finset.IsCompleteCapSet B := by
  classical
  have hA' : Set.IsCapset (A : Set (Fin n → ZMod 3)) := (isCapset_coe_iff A).mpr hA
  rcases hA'.exists_superset_isCompleteCapset with ⟨C', hsub, hC'⟩
  let B : Finset (Fin n → ZMod 3) := (Set.toFinite C').toFinset
  have hBcoe : (B : Set (Fin n → ZMod 3)) = C' := Set.Finite.coe_toFinset _
  exact ⟨B, coe_subset.mp (hBcoe.symm ▸ hsub), (isCompleteCapSet_coe_iff B).mp (hBcoe.symm ▸ hC')⟩

end Finset

/-! ### 3. Scalar Restriction and Coordinate Transport `𝔽_q^d ≃ₗ[𝔽_3] 𝔽_3^{dm}` -/

namespace Set
open _root_.Set

/-- Restricting scalars along any field extension `K / F` sends every `K`-affine cap to an
`F`-affine cap. -/
theorem IsAffineCap.restrictScalars (F : Type*) {K V : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V] {C : Set V}
    (hC : Set.IsAffineCap K C) : Set.IsAffineCap F C := by
  intro x hx y hy z hz hxy hyz hxz hcolF
  apply hC hx hy hz hxy hyz hxz
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcolF ⊢
  rcases hcolF with ⟨p₀, v, hv⟩
  refine ⟨p₀, v, fun p hp ↦ ?_⟩
  rcases hv p hp with ⟨r, rfl⟩
  exact ⟨algebraMap F K r, by rw [algebraMap_smul]⟩

/-- Every affine cap over a field extension `K` of `ZMod 3` is a capset over `ZMod 3`. -/
theorem IsAffineCap.isCapset {K V : Type*} [Field K] [Algebra (ZMod 3) K]
    [AddCommGroup V] [Module (ZMod 3) V] [Module K V] [IsScalarTower (ZMod 3) K V]
    {C : Set V} (hC : Set.IsAffineCap K C) : Set.IsCapset C :=
  hC.restrictScalars (ZMod 3)

end Set

namespace GaloisField
open _root_.GaloisField

private lemma zero_one_add_eq_zero_zmod3 {a b c : ZMod 3}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hsum : a + b + c = 0) : a = b ∧ b = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    revert hsum <;> decide

private lemma eq_zero_of_zmod3_comb_eq_zero {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {α : K} (hα : α ∉ Set.range (algebraMap (ZMod 3) K)) {a b : ZMod 3}
    (hcomb : a • (1 : K) + b • α = 0) : a = 0 ∧ b = 0 := by
  have hb0 : b = 0 := by
    by_contra hb
    have hα_eq : α = algebraMap (ZMod 3) K (-(b⁻¹ * a)) := by
      have h1 : b • α = -(a • (1 : K)) := eq_neg_of_add_eq_zero_right hcomb
      have h2 : b⁻¹ • (b • α) = b⁻¹ • (-(a • (1 : K))) := congrArg (b⁻¹ • ·) h1
      rw [inv_smul_smul₀ hb, smul_neg, smul_smul, Algebra.smul_def, mul_one, ← map_neg] at h2
      exact h2
    exact hα ⟨-(b⁻¹ * a), hα_eq.symm⟩
  subst hb0
  rw [zero_smul, add_zero, Algebra.smul_def, mul_one] at hcomb
  exact ⟨(algebraMap (ZMod 3) K).injective (hcomb.trans (map_zero _).symm), rfl⟩

/-- Converse counterexample to `Set.IsAffineCap.isCapset`: over `GaloisField 3 2`, for an element
`α` outside the prime subfield `ZMod 3`, the `4`-point set `{(0, 0), (1, 0), (α, 0), (1 + α, 0)}`
lies on the `GaloisField 3 2`-axis `y = 0` and hence is not an affine cap over `GaloisField 3 2`,
yet is a capset over `ZMod 3`. -/
theorem exists_isCapset_not_isAffineCap :
    ∃ α : GaloisField 3 2,
      α ∉ Set.range (algebraMap (ZMod 3) (GaloisField 3 2)) ∧
      Set.IsCapset ({(0, 0), (1, 0), (α, 0), (1 + α, 0)} :
        Set (GaloisField 3 2 × GaloisField 3 2)) ∧
      ¬ Set.IsAffineCap (GaloisField 3 2) ({(0, 0), (1, 0), (α, 0), (1 + α, 0)} :
        Set (GaloisField 3 2 × GaloisField 3 2)) := by
  let K := GaloisField 3 2
  obtain ⟨α, hα⟩ : ∃ α : K, α ∉ Set.range (algebraMap (ZMod 3) K) := by
    by_contra hall
    push Not at hall
    have huniv : Set.range (algebraMap (ZMod 3) K) = Set.univ :=
      Set.eq_univ_iff_forall.mpr hall
    have hcard_univ : (Set.univ : Set K).ncard = 3 ^ 2 := by
      rw [Set.ncard_univ, GaloisField.card 3 2 (by decide)]
    have hcard_range : (Set.range (algebraMap (ZMod 3) K)).ncard ≤ 3 := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans_eq
        ((Set.ncard_univ (ZMod 3)).trans (Nat.card_eq_fintype_card.trans (ZMod.card 3)))
    rw [huniv, hcard_univ] at hcard_range
    omega
  refine ⟨α, hα, ?_, ?_⟩
  · rw [Set.isCapset_iff_add_eq_zero]
    intro p hp q hq r hr hsum
    have hcoord : ∀ u ∈ ({(0, 0), (1, 0), (α, 0), (1 + α, 0)} : Set (K × K)),
        u.2 = 0 ∧ ∃ a b : ZMod 3, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
          u.1 = a • (1 : K) + b • α := by
      rintro u (rfl | rfl | rfl | rfl)
      · exact ⟨rfl, 0, 0, Or.inl rfl, Or.inl rfl, by simp⟩
      · exact ⟨rfl, 1, 0, Or.inr rfl, Or.inl rfl, by simp⟩
      · exact ⟨rfl, 0, 1, Or.inl rfl, Or.inr rfl, by simp⟩
      · exact ⟨rfl, 1, 1, Or.inr rfl, Or.inr rfl, by simp⟩
    rcases hcoord p hp with ⟨hp2, a₁, b₁, ha₁, hb₁, hp1⟩
    rcases hcoord q hq with ⟨hq2, a₂, b₂, ha₂, hb₂, hq1⟩
    rcases hcoord r hr with ⟨hr2, a₃, b₃, ha₃, hb₃, hr1⟩
    have hsum1 : p.1 + q.1 + r.1 = 0 := congrArg Prod.fst hsum
    rw [hp1, hq1, hr1] at hsum1
    have hcomb : (a₁ + a₂ + a₃) • (1 : K) + (b₁ + b₂ + b₃) • α = 0 := by
      simpa [add_smul, add_assoc, add_comm, add_left_comm] using hsum1
    rcases eq_zero_of_zmod3_comb_eq_zero hα hcomb with ⟨ha_sum, hb_sum⟩
    rcases zero_one_add_eq_zero_zmod3 ha₁ ha₂ ha₃ ha_sum with ⟨ha12, ha23⟩
    rcases zero_one_add_eq_zero_zmod3 hb₁ hb₂ hb₃ hb_sum with ⟨hb12, hb23⟩
    refine ⟨Prod.ext ?_ (hp2.trans hq2.symm), Prod.ext ?_ (hq2.trans hr2.symm)⟩
    · rw [hp1, hq1, ha12, hb12]
    · rw [hq1, hr1, ha23, hb23]
  · rw [Set.isAffineCap_iff]
    push Not
    have h01 : ((0 : K), (0 : K)) ≠ (1, 0) := fun h ↦ zero_ne_one (congrArg Prod.fst h)
    have h1α : ((1 : K), (0 : K)) ≠ (α, 0) := fun h ↦
      hα ⟨1, (map_one (algebraMap (ZMod 3) K)).trans (congrArg Prod.fst h)⟩
    have h0α : ((0 : K), (0 : K)) ≠ (α, 0) := fun h ↦
      hα ⟨0, (map_zero (algebraMap (ZMod 3) K)).trans (congrArg Prod.fst h)⟩
    refine ⟨(0, 0), by simp, (1, 0), by simp, (α, 0), by simp, h01, h1α, h0α, ?_⟩
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(0, 0), (1, 0), ?_⟩
    rintro u (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨α, by simp⟩

end GaloisField

namespace Basis

section CoordEquiv

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {m : ℕ}

/-- Coordinate `R`-linear equivalence `(Fin d → M) ≃ₗ[R] (Fin (d * m) → R)` induced by a basis
`b : Module.Basis (Fin m) R M` and `finProdFinEquiv : Fin d × Fin m ≃ Fin (d * m)`. -/
noncomputable def piFinEquiv (b : Module.Basis (Fin m) R M) (d : ℕ) :
    (Fin d → M) ≃ₗ[R] (Fin (d * m) → R) where
  toFun v k := b.equivFun (v (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
  invFun w i := b.equivFun.symm (fun j ↦ w (finProdFinEquiv (i, j)))
  map_add' u v := by
    ext k
    simp only [Pi.add_apply, map_add]
  map_smul' r v := by
    ext k
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
  left_inv v := by
    ext i
    dsimp only
    have hfun : (fun j ↦ b.equivFun (v (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = b.equivFun (v i) := by
      ext j
      rw [finProdFinEquiv.symm_apply_apply]
    rw [hfun, b.equivFun.symm_apply_apply]
  right_inv w := by
    ext k
    dsimp only
    rw [b.equivFun.apply_symm_apply]
    exact congrArg w (finProdFinEquiv.apply_symm_apply k)

theorem piFinEquiv_def (b : Module.Basis (Fin m) R M) (d : ℕ) (v : Fin d → M)
    (k : Fin (d * m)) :
    Basis.piFinEquiv b d v k =
      b.equivFun (v (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 := rfl

@[simp, grind =]
theorem piFinEquiv_apply (b : Module.Basis (Fin m) R M) (d : ℕ) (v : Fin d → M)
    (i : Fin d) (j : Fin m) :
    Basis.piFinEquiv b d v (finProdFinEquiv (i, j)) = b.equivFun (v i) j := by
  rw [piFinEquiv_def, finProdFinEquiv.symm_apply_apply]

@[simp, grind =]
theorem piFinEquiv_symm_apply (b : Module.Basis (Fin m) R M) (d : ℕ)
    (w : Fin (d * m) → R) (i : Fin d) :
    (Basis.piFinEquiv b d).symm w i = b.equivFun.symm (fun j ↦ w (finProdFinEquiv (i, j))) := rfl

/-- Binary coordinate `R`-linear equivalence `(M × M) ≃ₗ[R] (Fin (2 * m) → R)` induced by a basis
`b : Module.Basis (Fin m) R M`. -/
noncomputable def prodFinEquiv (b : Module.Basis (Fin m) R M) :
    (M × M) ≃ₗ[R] (Fin (2 * m) → R) where
  toFun p := Basis.piFinEquiv b 2 ![p.1, p.2]
  invFun w :=
    (b.equivFun.symm (fun j ↦ w (finProdFinEquiv (0, j))),
     b.equivFun.symm (fun j ↦ w (finProdFinEquiv (1, j))))
  map_add' p q := by
    ext k
    have hvec : (![(p + q).1, (p + q).2] : Fin 2 → M) = ![p.1, p.2] + ![q.1, q.2] := by
      ext i
      fin_cases i <;> rfl
    rw [hvec, map_add, Pi.add_apply]
  map_smul' r p := by
    ext k
    have hvec : (![(r • p).1, (r • p).2] : Fin 2 → M) = r • ![p.1, p.2] := by
      ext i
      fin_cases i <;> rfl
    rw [hvec, map_smul, RingHom.id_apply, Pi.smul_apply]
  left_inv p := by
    ext <;> dsimp only
    · have h0 := congrFun ((Basis.piFinEquiv b 2).symm_apply_apply ![p.1, p.2]) 0
      rw [piFinEquiv_symm_apply] at h0
      exact h0
    · have h1 := congrFun ((Basis.piFinEquiv b 2).symm_apply_apply ![p.1, p.2]) 1
      rw [piFinEquiv_symm_apply] at h1
      exact h1
  right_inv w := by
    have hvec : (![b.equivFun.symm (fun j ↦ w (finProdFinEquiv (0, j))),
        b.equivFun.symm (fun j ↦ w (finProdFinEquiv (1, j)))] : Fin 2 → M) =
        (Basis.piFinEquiv b 2).symm w := by
      ext i
      fin_cases i <;> rfl
    dsimp only
    rw [hvec, (Basis.piFinEquiv b 2).apply_symm_apply]

theorem prodFinEquiv_def (b : Module.Basis (Fin m) R M) (p : M × M) :
    Basis.prodFinEquiv b p = Basis.piFinEquiv b 2 ![p.1, p.2] := rfl

@[simp, grind =]
theorem prodFinEquiv_apply_zero (b : Module.Basis (Fin m) R M) (p : M × M) (j : Fin m) :
    Basis.prodFinEquiv b p (finProdFinEquiv (0, j)) = b.equivFun p.1 j := by
  rw [prodFinEquiv_def, piFinEquiv_apply]
  rfl

@[simp, grind =]
theorem prodFinEquiv_apply_one (b : Module.Basis (Fin m) R M) (p : M × M) (j : Fin m) :
    Basis.prodFinEquiv b p (finProdFinEquiv (1, j)) = b.equivFun p.2 j := by
  rw [prodFinEquiv_def, piFinEquiv_apply]
  rfl

@[simp, grind =]
theorem prodFinEquiv_symm_apply (b : Module.Basis (Fin m) R M) (w : Fin (2 * m) → R) :
    (Basis.prodFinEquiv b).symm w =
      (b.equivFun.symm (fun j ↦ w (finProdFinEquiv (0, j))),
       b.equivFun.symm (fun j ↦ w (finProdFinEquiv (1, j)))) := rfl

/-- Ternary coordinate `R`-linear equivalence `(M × M × M) ≃ₗ[R] (Fin (3 * m) → R)` induced by a
basis `b : Module.Basis (Fin m) R M`. -/
noncomputable def prodThreeFinEquiv (b : Module.Basis (Fin m) R M) :
    (M × M × M) ≃ₗ[R] (Fin (3 * m) → R) where
  toFun p := Basis.piFinEquiv b 3 ![p.1, p.2.1, p.2.2]
  invFun w :=
    (b.equivFun.symm (fun j ↦ w (finProdFinEquiv (0, j))),
     b.equivFun.symm (fun j ↦ w (finProdFinEquiv (1, j))),
     b.equivFun.symm (fun j ↦ w (finProdFinEquiv (2, j))))
  map_add' p q := by
    ext k
    have hvec : (![(p + q).1, (p + q).2.1, (p + q).2.2] : Fin 3 → M) =
        ![p.1, p.2.1, p.2.2] + ![q.1, q.2.1, q.2.2] := by
      ext i
      fin_cases i <;> rfl
    rw [hvec, map_add, Pi.add_apply]
  map_smul' r p := by
    ext k
    have hvec : (![(r • p).1, (r • p).2.1, (r • p).2.2] : Fin 3 → M) =
        r • ![p.1, p.2.1, p.2.2] := by
      ext i
      fin_cases i <;> rfl
    rw [hvec, map_smul, RingHom.id_apply, Pi.smul_apply]
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · have h0 := congrFun ((Basis.piFinEquiv b 3).symm_apply_apply ![p.1, p.2.1, p.2.2]) 0
      rw [piFinEquiv_symm_apply] at h0
      exact h0
    · have h1 := congrFun ((Basis.piFinEquiv b 3).symm_apply_apply ![p.1, p.2.1, p.2.2]) 1
      rw [piFinEquiv_symm_apply] at h1
      exact h1
    · have h2 := congrFun ((Basis.piFinEquiv b 3).symm_apply_apply ![p.1, p.2.1, p.2.2]) 2
      rw [piFinEquiv_symm_apply] at h2
      exact h2
  right_inv w := by
    have hvec : (![b.equivFun.symm (fun j ↦ w (finProdFinEquiv (0, j))),
        b.equivFun.symm (fun j ↦ w (finProdFinEquiv (1, j))),
        b.equivFun.symm (fun j ↦ w (finProdFinEquiv (2, j)))] : Fin 3 → M) =
        (Basis.piFinEquiv b 3).symm w := by
      ext i
      fin_cases i <;> rfl
    dsimp only
    rw [hvec, (Basis.piFinEquiv b 3).apply_symm_apply]

theorem prodThreeFinEquiv_def (b : Module.Basis (Fin m) R M) (p : M × M × M) :
    Basis.prodThreeFinEquiv b p = Basis.piFinEquiv b 3 ![p.1, p.2.1, p.2.2] := rfl

@[simp, grind =]
theorem prodThreeFinEquiv_apply_zero (b : Module.Basis (Fin m) R M) (p : M × M × M)
    (j : Fin m) :
    Basis.prodThreeFinEquiv b p (finProdFinEquiv (0, j)) = b.equivFun p.1 j := by
  rw [prodThreeFinEquiv_def, piFinEquiv_apply]
  rfl

@[simp, grind =]
theorem prodThreeFinEquiv_apply_one (b : Module.Basis (Fin m) R M) (p : M × M × M)
    (j : Fin m) :
    Basis.prodThreeFinEquiv b p (finProdFinEquiv (1, j)) = b.equivFun p.2.1 j := by
  rw [prodThreeFinEquiv_def, piFinEquiv_apply]
  rfl

@[simp, grind =]
theorem prodThreeFinEquiv_apply_two (b : Module.Basis (Fin m) R M) (p : M × M × M)
    (j : Fin m) :
    Basis.prodThreeFinEquiv b p (finProdFinEquiv (2, j)) = b.equivFun p.2.2 j := by
  rw [prodThreeFinEquiv_def, piFinEquiv_apply]
  rfl

@[simp, grind =]
theorem prodThreeFinEquiv_symm_apply (b : Module.Basis (Fin m) R M) (w : Fin (3 * m) → R) :
    (Basis.prodThreeFinEquiv b).symm w =
      (b.equivFun.symm (fun j ↦ w (finProdFinEquiv (0, j))),
       b.equivFun.symm (fun j ↦ w (finProdFinEquiv (1, j))),
       b.equivFun.symm (fun j ↦ w (finProdFinEquiv (2, j)))) := rfl

end CoordEquiv

section ZModThreeTransport

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] {m : ℕ}

/-- Transports a subset `C : Set (Fin d → V)` along `b : Module.Basis (Fin m) (ZMod 3) V` to a
`Finset (Fin (d * m) → ZMod 3)`. -/
noncomputable def piToFinset (b : Module.Basis (Fin m) (ZMod 3) V) (d : ℕ)
    (C : Set (Fin d → V)) : Finset (Fin (d * m) → ZMod 3) :=
  (Set.toFinite (Basis.piFinEquiv b d '' C)).toFinset

theorem piToFinset_def (b : Module.Basis (Fin m) (ZMod 3) V) (d : ℕ)
    (C : Set (Fin d → V)) :
    Basis.piToFinset b d C = (Set.toFinite (Basis.piFinEquiv b d '' C)).toFinset := rfl

@[simp]
theorem coe_piToFinset (b : Module.Basis (Fin m) (ZMod 3) V) (d : ℕ)
    (C : Set (Fin d → V)) :
    (Basis.piToFinset b d C : Set (Fin (d * m) → ZMod 3)) = Basis.piFinEquiv b d '' C :=
  Set.Finite.coe_toFinset _

@[grind =]
theorem isCapSet_piToFinset_iff (b : Module.Basis (Fin m) (ZMod 3) V) (d : ℕ)
    (C : Set (Fin d → V)) :
    (Basis.piToFinset b d C).IsCapSet ↔ Set.IsCapset C := by
  rw [← Finset.isCapset_coe_iff, coe_piToFinset, Set.isCapset_image_linearEquiv_iff]

@[simp, grind =]
theorem isCompleteCapSet_piToFinset_iff (b : Module.Basis (Fin m) (ZMod 3) V) (d : ℕ)
    (C : Set (Fin d → V)) :
    Finset.IsCompleteCapSet (Basis.piToFinset b d C) ↔ Set.IsCompleteCapset C := by
  rw [← Finset.isCompleteCapSet_coe_iff, coe_piToFinset,
    Set.isCompleteCapset_image_linearEquiv_iff]

@[simp]
theorem card_piToFinset (b : Module.Basis (Fin m) (ZMod 3) V) (d : ℕ)
    (C : Set (Fin d → V)) :
    (Basis.piToFinset b d C).card = C.ncard := by
  rw [← Set.ncard_coe_finset, coe_piToFinset,
    Set.ncard_image_of_injective C (Basis.piFinEquiv b d).injective]

/-- Transports a subset `C : Set (V × V)` along `b : Module.Basis (Fin m) (ZMod 3) V` to a
`Finset (Fin (2 * m) → ZMod 3)`. -/
noncomputable def prodToFinset (b : Module.Basis (Fin m) (ZMod 3) V)
    (C : Set (V × V)) : Finset (Fin (2 * m) → ZMod 3) :=
  (Set.toFinite (Basis.prodFinEquiv b '' C)).toFinset

theorem prodToFinset_def (b : Module.Basis (Fin m) (ZMod 3) V) (C : Set (V × V)) :
    Basis.prodToFinset b C = (Set.toFinite (Basis.prodFinEquiv b '' C)).toFinset := rfl

@[simp]
theorem coe_prodToFinset (b : Module.Basis (Fin m) (ZMod 3) V) (C : Set (V × V)) :
    (Basis.prodToFinset b C : Set (Fin (2 * m) → ZMod 3)) = Basis.prodFinEquiv b '' C :=
  Set.Finite.coe_toFinset _

@[grind =]
theorem isCapSet_prodToFinset_iff (b : Module.Basis (Fin m) (ZMod 3) V) (C : Set (V × V)) :
    (Basis.prodToFinset b C).IsCapSet ↔ Set.IsCapset C := by
  rw [← Finset.isCapset_coe_iff, coe_prodToFinset, Set.isCapset_image_linearEquiv_iff]

@[simp, grind =]
theorem isCompleteCapSet_prodToFinset_iff (b : Module.Basis (Fin m) (ZMod 3) V)
    (C : Set (V × V)) :
    Finset.IsCompleteCapSet (Basis.prodToFinset b C) ↔ Set.IsCompleteCapset C := by
  rw [← Finset.isCompleteCapSet_coe_iff, coe_prodToFinset,
    Set.isCompleteCapset_image_linearEquiv_iff]

@[simp]
theorem card_prodToFinset (b : Module.Basis (Fin m) (ZMod 3) V) (C : Set (V × V)) :
    (Basis.prodToFinset b C).card = C.ncard := by
  rw [← Set.ncard_coe_finset, coe_prodToFinset,
    Set.ncard_image_of_injective C (Basis.prodFinEquiv b).injective]

/-- Transports a subset `C : Set (V × V × V)` along `b : Module.Basis (Fin m) (ZMod 3) V` to a
`Finset (Fin (3 * m) → ZMod 3)`. -/
noncomputable def prodThreeToFinset (b : Module.Basis (Fin m) (ZMod 3) V)
    (C : Set (V × V × V)) : Finset (Fin (3 * m) → ZMod 3) :=
  (Set.toFinite (Basis.prodThreeFinEquiv b '' C)).toFinset

theorem prodThreeToFinset_def (b : Module.Basis (Fin m) (ZMod 3) V) (C : Set (V × V × V)) :
    Basis.prodThreeToFinset b C = (Set.toFinite (Basis.prodThreeFinEquiv b '' C)).toFinset := rfl

@[simp]
theorem coe_prodThreeToFinset (b : Module.Basis (Fin m) (ZMod 3) V) (C : Set (V × V × V)) :
    (Basis.prodThreeToFinset b C : Set (Fin (3 * m) → ZMod 3)) = Basis.prodThreeFinEquiv b '' C :=
  Set.Finite.coe_toFinset _

@[grind =]
theorem isCapSet_prodThreeToFinset_iff (b : Module.Basis (Fin m) (ZMod 3) V)
    (C : Set (V × V × V)) :
    (Basis.prodThreeToFinset b C).IsCapSet ↔ Set.IsCapset C := by
  rw [← Finset.isCapset_coe_iff, coe_prodThreeToFinset, Set.isCapset_image_linearEquiv_iff]

@[simp, grind =]
theorem isCompleteCapSet_prodThreeToFinset_iff (b : Module.Basis (Fin m) (ZMod 3) V)
    (C : Set (V × V × V)) :
    Finset.IsCompleteCapSet (Basis.prodThreeToFinset b C) ↔ Set.IsCompleteCapset C := by
  rw [← Finset.isCompleteCapSet_coe_iff, coe_prodThreeToFinset,
    Set.isCompleteCapset_image_linearEquiv_iff]

@[simp]
theorem card_prodThreeToFinset (b : Module.Basis (Fin m) (ZMod 3) V)
    (C : Set (V × V × V)) :
    (Basis.prodThreeToFinset b C).card = C.ncard := by
  rw [← Set.ncard_coe_finset, coe_prodThreeToFinset,
    Set.ncard_image_of_injective C (Basis.prodThreeFinEquiv b).injective]

end ZModThreeTransport

end Basis

namespace GaloisField
open _root_.GaloisField

/-- A `ZMod 3`-vector space basis of `GaloisField 3 m` indexed by `Fin m` for `m ≠ 0`. -/
noncomputable def zmodThreeBasis {m : ℕ} (hm : m ≠ 0) :
    Module.Basis (Fin m) (ZMod 3) (GaloisField 3 m) :=
  Module.finBasisOfFinrankEq (ZMod 3) (GaloisField 3 m) (GaloisField.finrank 3 hm)

/-- Transports `C : Set (Fin d → GaloisField 3 m)` to `Finset (Fin (d * m) → ZMod 3)` via
`GaloisField.zmodThreeBasis hm`. -/
noncomputable def piToFinset {m : ℕ} (hm : m ≠ 0) (d : ℕ)
    (C : Set (Fin d → GaloisField 3 m)) : Finset (Fin (d * m) → ZMod 3) :=
  Basis.piToFinset (zmodThreeBasis hm) d C

theorem piToFinset_def {m : ℕ} (hm : m ≠ 0) (d : ℕ)
    (C : Set (Fin d → GaloisField 3 m)) :
    piToFinset hm d C = Basis.piToFinset (zmodThreeBasis hm) d C := rfl

@[simp]
theorem coe_piToFinset {m : ℕ} (hm : m ≠ 0) (d : ℕ)
    (C : Set (Fin d → GaloisField 3 m)) :
    (piToFinset hm d C : Set (Fin (d * m) → ZMod 3)) =
      Basis.piFinEquiv (zmodThreeBasis hm) d '' C :=
  Basis.coe_piToFinset (zmodThreeBasis hm) d C

@[grind =]
theorem isCapSet_piToFinset_iff {m : ℕ} (hm : m ≠ 0) (d : ℕ)
    (C : Set (Fin d → GaloisField 3 m)) :
    (piToFinset hm d C).IsCapSet ↔ Set.IsCapset C :=
  Basis.isCapSet_piToFinset_iff (zmodThreeBasis hm) d C

@[simp, grind =]
theorem isCompleteCapSet_piToFinset_iff {m : ℕ} (hm : m ≠ 0) (d : ℕ)
    (C : Set (Fin d → GaloisField 3 m)) :
    Finset.IsCompleteCapSet (piToFinset hm d C) ↔ Set.IsCompleteCapset C :=
  Basis.isCompleteCapSet_piToFinset_iff (zmodThreeBasis hm) d C

@[simp]
theorem card_piToFinset {m : ℕ} (hm : m ≠ 0) (d : ℕ)
    (C : Set (Fin d → GaloisField 3 m)) :
    (piToFinset hm d C).card = C.ncard :=
  Basis.card_piToFinset (zmodThreeBasis hm) d C

/-- Transports `C : Set (GaloisField 3 m × GaloisField 3 m)` to `Finset (Fin (2 * m) → ZMod 3)` via
`GaloisField.zmodThreeBasis hm`. -/
noncomputable def prodToFinset {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m)) : Finset (Fin (2 * m) → ZMod 3) :=
  Basis.prodToFinset (zmodThreeBasis hm) C

theorem prodToFinset_def {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m)) :
    prodToFinset hm C = Basis.prodToFinset (zmodThreeBasis hm) C := rfl

@[simp]
theorem coe_prodToFinset {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m)) :
    (prodToFinset hm C : Set (Fin (2 * m) → ZMod 3)) =
      Basis.prodFinEquiv (zmodThreeBasis hm) '' C :=
  Basis.coe_prodToFinset (zmodThreeBasis hm) C

@[grind =]
theorem isCapSet_prodToFinset_iff {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m)) :
    (prodToFinset hm C).IsCapSet ↔ Set.IsCapset C :=
  Basis.isCapSet_prodToFinset_iff (zmodThreeBasis hm) C

@[simp, grind =]
theorem isCompleteCapSet_prodToFinset_iff {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m)) :
    Finset.IsCompleteCapSet (prodToFinset hm C) ↔ Set.IsCompleteCapset C :=
  Basis.isCompleteCapSet_prodToFinset_iff (zmodThreeBasis hm) C

@[simp]
theorem card_prodToFinset {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m)) :
    (prodToFinset hm C).card = C.ncard :=
  Basis.card_prodToFinset (zmodThreeBasis hm) C

/-- Transports `C : Set (GaloisField 3 m × GaloisField 3 m × GaloisField 3 m)` to
`Finset (Fin (3 * m) → ZMod 3)` via `GaloisField.zmodThreeBasis hm`. -/
noncomputable def prodThreeToFinset {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m × GaloisField 3 m)) :
    Finset (Fin (3 * m) → ZMod 3) :=
  Basis.prodThreeToFinset (zmodThreeBasis hm) C

theorem prodThreeToFinset_def {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m × GaloisField 3 m)) :
    prodThreeToFinset hm C = Basis.prodThreeToFinset (zmodThreeBasis hm) C := rfl

@[simp]
theorem coe_prodThreeToFinset {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m × GaloisField 3 m)) :
    (prodThreeToFinset hm C : Set (Fin (3 * m) → ZMod 3)) =
      Basis.prodThreeFinEquiv (zmodThreeBasis hm) '' C :=
  Basis.coe_prodThreeToFinset (zmodThreeBasis hm) C

@[grind =]
theorem isCapSet_prodThreeToFinset_iff {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m × GaloisField 3 m)) :
    (prodThreeToFinset hm C).IsCapSet ↔ Set.IsCapset C :=
  Basis.isCapSet_prodThreeToFinset_iff (zmodThreeBasis hm) C

@[simp, grind =]
theorem isCompleteCapSet_prodThreeToFinset_iff {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m × GaloisField 3 m)) :
    Finset.IsCompleteCapSet (prodThreeToFinset hm C) ↔ Set.IsCompleteCapset C :=
  Basis.isCompleteCapSet_prodThreeToFinset_iff (zmodThreeBasis hm) C

@[simp]
theorem card_prodThreeToFinset {m : ℕ} (hm : m ≠ 0)
    (C : Set (GaloisField 3 m × GaloisField 3 m × GaloisField 3 m)) :
    (prodThreeToFinset hm C).card = C.ncard :=
  Basis.card_prodThreeToFinset (zmodThreeBasis hm) C

end GaloisField

/-! ### 4. Cardinality Lower Bound for Complete Capsets and Planar Parabola -/

namespace Finset
open _root_.Finset

/-- Every complete cap set `A` in `Fin n → ZMod 3` satisfies `2 * 3 ^ n ≤ A.card * (A.card + 1)`. -/
theorem IsCompleteCapSet.two_mul_three_pow_le_card_mul_succ {n : ℕ}
    {A : Finset (Fin n → ZMod 3)} (hA : Finset.IsCompleteCapSet A) :
    2 * 3 ^ n ≤ A.card * (A.card + 1) := by
  classical
  let φ : Finset (Fin n → ZMod 3) → (Fin n → ZMod 3) := fun s ↦ - ∑ v ∈ s, v
  let B : Finset (Fin n → ZMod 3) := (A.powersetCard 2).image φ
  have hcov : (Finset.univ : Finset (Fin n → ZMod 3)) ⊆ A ∪ B := by
    intro p _
    by_cases hp : p ∈ A
    · exact mem_union_left B hp
    · rcases (isCompleteCapSet_iff_exists_ne_add_eq_zero A).mp hA |>.2 p hp with
        ⟨x, hx, y, hy, hxy, hsum⟩
      refine mem_union_right A ?_
      refine mem_image.mpr ⟨{x, y}, ?_, ?_⟩
      · rw [mem_powersetCard]
        exact ⟨insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩, card_pair hxy⟩
      · simp only [φ, sum_pair hxy]
        have hp' : p + (x + y) = 0 := by rwa [add_assoc] at hsum
        exact (eq_neg_of_add_eq_zero_left hp').symm
  have huniv_card : (Finset.univ : Finset (Fin n → ZMod 3)).card = 3 ^ n := by
    simp
  have hle_choose : 3 ^ n ≤ A.card + A.card.choose 2 := by
    calc 3 ^ n
        = (Finset.univ : Finset (Fin n → ZMod 3)).card := huniv_card.symm
      _ ≤ (A ∪ B).card := card_le_card hcov
      _ ≤ A.card + B.card := card_union_le A B
      _ ≤ A.card + (A.powersetCard 2).card := Nat.add_le_add_left card_image_le _
      _ = A.card + A.card.choose 2 := by rw [card_powersetCard]
  have hident : ∀ k : ℕ, 2 * (k + k.choose 2) = k * (k + 1) := by
    intro k
    rcases k with _ | m
    · rfl
    · rw [Nat.choose_two_right]
      simp only [Nat.add_sub_cancel]
      have hdvd : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(r + r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      have hmul : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' hdvd
      calc 2 * (m + 1 + (m + 1) * m / 2)
          = 2 * (m + 1) + 2 * ((m + 1) * m / 2) := by ring
        _ = 2 * (m + 1) + (m + 1) * m := by rw [hmul]
        _ = (m + 1) * (m + 1 + 1) := by ring
  calc 2 * 3 ^ n
      ≤ 2 * (A.card + A.card.choose 2) := Nat.mul_le_mul_left 2 hle_choose
    _ = A.card * (A.card + 1) := hident A.card

/-- Every complete cap set `A` in `Fin n → ZMod 3` satisfies
`3 ^ n ≤ A.card * (A.card + 1) / 2`. -/
theorem IsCompleteCapSet.three_pow_le_card_mul_succ_div_two {n : ℕ}
    {A : Finset (Fin n → ZMod 3)} (hA : Finset.IsCompleteCapSet A) :
    3 ^ n ≤ A.card * (A.card + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), mul_comm]
  exact hA.two_mul_three_pow_le_card_mul_succ

end Finset

namespace Set
open _root_.Set

/-- Every complete capset `C` in `Fin n → ZMod 3` satisfies
`2 * 3 ^ n ≤ C.ncard * (C.ncard + 1)`. -/
theorem IsCompleteCapset.two_mul_three_pow_le_ncard_mul_succ {n : ℕ}
    {C : Set (Fin n → ZMod 3)} (hC : Set.IsCompleteCapset C) :
    2 * 3 ^ n ≤ C.ncard * (C.ncard + 1) := by
  classical
  let A : Finset (Fin n → ZMod 3) := (Set.toFinite C).toFinset
  have hAcoe : (A : Set (Fin n → ZMod 3)) = C := Set.Finite.coe_toFinset _
  have hA : Finset.IsCompleteCapSet A := (Finset.isCompleteCapSet_coe_iff A).mp (hAcoe.symm ▸ hC)
  have hcard : A.card = C.ncard := by rw [← ncard_coe_finset, hAcoe]
  simpa only [hcard] using hA.two_mul_three_pow_le_card_mul_succ

/-- Every complete capset `C` in `Fin n → ZMod 3` satisfies
`3 ^ n ≤ C.ncard * (C.ncard + 1) / 2`. -/
theorem IsCompleteCapset.three_pow_le_ncard_mul_succ_div_two {n : ℕ}
    {C : Set (Fin n → ZMod 3)} (hC : Set.IsCompleteCapset C) :
    3 ^ n ≤ C.ncard * (C.ncard + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), mul_comm]
  exact hC.two_mul_three_pow_le_ncard_mul_succ

/-- Over any field `K` and nonzero coefficient `c ≠ 0`, the scaled affine parabola
`{(x, c * x ^ 2) | x : K}` in `K × K` is an affine cap over `K`. -/
theorem isAffineCap_scaledParabola {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    Set.IsAffineCap K ({(x, c * x ^ 2) | x : K} : Set (K × K)) := by
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ _ ⟨x₃, rfl⟩ h12 h23 h13 hcol
  have hx12 : x₁ ≠ x₂ := fun h ↦ h12 (by rw [h])
  have hx23 : x₂ ≠ x₃ := fun h ↦ h23 (by rw [h])
  have hx13 : x₁ ≠ x₃ := fun h ↦ h13 (by rw [h])
  have hmem : (x₃, c * x₃ ^ 2) ∈ line[K, (x₁, c * x₁ ^ 2), (x₂, c * x₂ ^ 2)] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h12
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  rcases hmem with ⟨r, hr⟩
  rw [AffineMap.lineMap_apply_module'] at hr
  have hr1 : r * (x₂ - x₁) + x₁ = x₃ := congrArg Prod.fst hr
  have hr2 : r * (c * x₂ ^ 2 - c * x₁ ^ 2) + c * x₁ ^ 2 = c * x₃ ^ 2 := congrArg Prod.snd hr
  rw [← hr1] at hr2
  have hfac : c * (r * (r - 1) * (x₂ - x₁) ^ 2) = 0 := by
    calc c * (r * (r - 1) * (x₂ - x₁) ^ 2)
        = c * (r * (x₂ - x₁) + x₁) ^ 2 -
            (r * (c * x₂ ^ 2 - c * x₁ ^ 2) + c * x₁ ^ 2) := by ring
      _ = 0 := sub_eq_zero.mpr hr2.symm
  have hprod : r * (r - 1) * (x₂ - x₁) ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left hc
  have hdx : (x₂ - x₁) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx12.symm)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hdx) with rfl | hr_one
  · simp only [zero_mul, zero_add] at hr1
    exact hx13 hr1
  · have hr_eq : r = 1 := sub_eq_zero.mp hr_one
    subst hr_eq
    exact hx23 ((by ring : x₂ = 1 * (x₂ - x₁) + x₁).trans hr1)

/-- Over any field `K`, the affine parabola `{(x, x ^ 2) | x : K}` in `K × K` is an affine cap
over `K`. -/
theorem isAffineCap_parabola (K : Type*) [Field K] :
    Set.IsAffineCap K ({(x, x ^ 2) | x : K} : Set (K × K)) := by
  simpa only [one_mul] using isAffineCap_scaledParabola (one_ne_zero (α := K))

end Set

namespace GaloisField
open _root_.GaloisField

/-- For `2 ≤ m` (`q = 3 ^ m > 3`), the affine parabola `{(x, x ^ 2) | x : GaloisField 3 m}` in
`GaloisField 3 m × GaloisField 3 m` is a complete affine cap over `GaloisField 3 m`. -/
theorem isCompleteAffineCap_parabola {m : ℕ} (hm : 2 ≤ m) :
    Set.IsCompleteAffineCap (GaloisField 3 m) ({(x, x ^ 2) | x : GaloisField 3 m} :
      Set (GaloisField 3 m × GaloisField 3 m)) := by
  let K := GaloisField 3 m
  rw [Set.isCompleteAffineCap_iff_exists_collinear_pair]
  refine ⟨Set.isAffineCap_parabola K, ?_⟩
  rintro ⟨a, b⟩ hab
  have hd : b - a ^ 2 ≠ 0 := by
    intro h0
    apply hab
    exact ⟨a, Prod.ext rfl (sub_eq_zero.mp h0).symm⟩
  have hchar3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have htwo_ne : (2 : K) ≠ 0 := by
    intro h2
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = (3 : K) - 2 := by ring
        _ = 0 := by rw [hchar3, h2, sub_zero]
    exact one_ne_zero h1
  obtain ⟨c, hc0, hcd⟩ : ∃ c : K, c ≠ 0 ∧ c ^ 2 + (b - a ^ 2) ≠ 0 := by
    by_cases hd1 : (1 : K) ^ 2 + (b - a ^ 2) ≠ 0
    · exact ⟨1, one_ne_zero, hd1⟩
    · push Not at hd1
      have hbad_lt : ({(0 : K), 1, -1} : Set K).ncard < (Set.univ : Set K).ncard := by
        have hle3 : ({(0 : K), 1, -1} : Set K).ncard ≤ 3 := by
          calc ({(0 : K), 1, -1} : Set K).ncard
              ≤ ({(1 : K), -1} : Set K).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ ({(-1 : K)} : Set K).ncard + 1 + 1 :=
                Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
            _ = 3 := by simp
        have huniv : (Set.univ : Set K).ncard = 3 ^ m := by
          rw [Set.ncard_univ, GaloisField.card 3 m (by omega)]
        have h9 : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide : 0 < 3) hm
        omega
      have hne_univ : ({(0 : K), 1, -1} : Set K) ≠ Set.univ := fun heq ↦ by
        rw [heq] at hbad_lt
        exact lt_irrefl _ hbad_lt
      obtain ⟨c, hc_not⟩ : ∃ c : K, c ∉ ({(0 : K), 1, -1} : Set K) := by
        by_contra hall
        push Not at hall
        exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc_not
      refine ⟨c, hc_not.1, ?_⟩
      have hbd : b - a ^ 2 = -1 := by
        calc b - a ^ 2 = ((1 : K) ^ 2 + (b - a ^ 2)) - 1 := by ring
          _ = -1 := by rw [hd1, zero_sub]
      rw [hbd]
      have hfac : c ^ 2 + (-1 : K) = (c - 1) * (c + 1) := by ring
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr hc_not.2.1)
        (fun hsum ↦ hc_not.2.2 (eq_neg_of_add_eq_zero_left hsum))
  let d : K := b - a ^ 2
  let t : K := (c + d / c) / 2
  let w : K := (d / c - c) / 2
  have ht_ne : t ≠ 0 := by
    simp only [t]
    have hnum : c + d / c = (c ^ 2 + d) / c := by
      field_simp
    rw [hnum]
    exact div_ne_zero (div_ne_zero hcd hc0) htwo_ne
  let x₁ : K := a + w + t
  let x₂ : K := a + w - t
  have hx12 : (x₁, x₁ ^ 2) ≠ (x₂, x₂ ^ 2) := by
    intro heq
    have hx : x₁ - x₂ = 0 := sub_eq_zero.mpr (congrArg Prod.fst heq)
    have h2t : x₁ - x₂ = 2 * t := by ring
    exact mul_ne_zero htwo_ne ht_ne (h2t ▸ hx)
  refine ⟨(x₁, x₁ ^ 2), ⟨x₁, rfl⟩, (x₂, x₂ ^ 2), ⟨x₂, rfl⟩, hx12, ?_⟩
  have hmem : (a, b) ∈ line[K, (x₁, x₁ ^ 2), (x₂, x₂ ^ 2)] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(w + t) / (2 * t), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    have htw : t ^ 2 - w ^ 2 = d := by
      simp only [t, w]
      field_simp
      ring
    have hb_eq : b = a ^ 2 + (t ^ 2 - w ^ 2) := by
      rw [htw]
      simp only [d]
      ring
    ext
    · simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, x₁, x₂]
      field_simp [htwo_ne, ht_ne]
      ring
    · simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, x₁, x₂, hb_eq]
      field_simp [htwo_ne, ht_ne]
      ring
  exact collinear_insert_of_mem_affineSpan_pair hmem

/-- For `2 ≤ m` (`q = 3 ^ m > 3`), the affine parabola `{(x, x ^ 2) | x : GaloisField 3 m}` in
`GaloisField 3 m × GaloisField 3 m` is not a complete capset over `ZMod 3`. -/
theorem not_isCompleteCapset_parabola {m : ℕ} (hm : 2 ≤ m) :
    ¬ Set.IsCompleteCapset ({(x, x ^ 2) | x : GaloisField 3 m} :
      Set (GaloisField 3 m × GaloisField 3 m)) := by
  intro hcomp
  have hm0 : m ≠ 0 := by omega
  let P : Set (GaloisField 3 m × GaloisField 3 m) := {(x, x ^ 2) | x : GaloisField 3 m}
  let A : Finset (Fin (2 * m) → ZMod 3) := prodToFinset hm0 P
  have hA : Finset.IsCompleteCapSet A := (isCompleteCapSet_prodToFinset_iff hm0 P).mpr hcomp
  have hP_card : P.ncard = 3 ^ m := by
    have hinj : Function.Injective (fun x : GaloisField 3 m ↦ (x, x ^ 2)) :=
      fun x y h ↦ congrArg Prod.fst h
    have hrange : P = (fun x : GaloisField 3 m ↦ (x, x ^ 2)) '' Set.univ := by
      ext p
      simp [P]
    rw [hrange, Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ,
      GaloisField.card 3 m hm0]
  have hA_card : A.card = 3 ^ m := (card_prodToFinset hm0 P).trans hP_card
  have hbound := hA.three_pow_le_card_mul_succ_div_two
  rw [hA_card] at hbound
  have hbound2 : 2 * 3 ^ (2 * m) ≤ 3 ^ m * (3 ^ m + 1) := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hbound
    omega
  have hpow : 3 ^ (2 * m) = 3 ^ m * 3 ^ m := by
    rw [Nat.mul_comm 2 m, Nat.pow_mul, sq]
  rw [hpow] at hbound2
  have h9 : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide : 0 < 3) hm
  have hmul : 3 ^ m * (2 * 3 ^ m) ≤ 3 ^ m * (3 ^ m + 1) := by
    calc 3 ^ m * (2 * 3 ^ m) = 2 * (3 ^ m * 3 ^ m) := by ring
      _ ≤ 3 ^ m * (3 ^ m + 1) := hbound2
  have hpos : 0 < 3 ^ m := Nat.pow_pos (by decide : 0 < 3)
  have hle : 2 * 3 ^ m ≤ 3 ^ m + 1 := Nat.le_of_mul_le_mul_left hmul hpos
  omega

/-- For `2 ≤ m` (`q = 3 ^ m > 3`), the affine parabola `{(x, x ^ 2) | x : GaloisField 3 m}` is
complete as an affine cap over `GaloisField 3 m` and yet not complete as a capset over `ZMod 3`. -/
theorem isCompleteAffineCap_and_not_isCompleteCapset_parabola {m : ℕ} (hm : 2 ≤ m) :
    Set.IsCompleteAffineCap (GaloisField 3 m) ({(x, x ^ 2) | x : GaloisField 3 m} :
      Set (GaloisField 3 m × GaloisField 3 m)) ∧
    ¬ Set.IsCompleteCapset ({(x, x ^ 2) | x : GaloisField 3 m} :
      Set (GaloisField 3 m × GaloisField 3 m)) :=
  ⟨isCompleteAffineCap_parabola hm, not_isCompleteCapset_parabola hm⟩

end GaloisField

end Papers.arxiv_2602_05254
