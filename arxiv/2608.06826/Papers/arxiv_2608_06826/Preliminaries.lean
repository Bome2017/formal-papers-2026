module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeonhak Kim, Suhri Kim, "POKEx:
   Performance analysis of POKE-key exchange and SIDH-variants", arXiv:2608.06826,
   https://arxiv.org/abs/2608.06826, DOI: https://doi.org/10.1109/ACCESS.2026.3660893. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Section 2 Preliminaries and Elliptic Curve Isogeny Toolkit

Formalizes the elliptic-curve and isogeny background from Section 2 (`main.tex:161-238`) and the
starting-curve / prime parameters from Sections 3 and 4.1 (`main.tex:247`, `573-578`) of
*POKEx: Performance analysis of POKE-key exchange and SIDH-variants* (`arXiv:2608.06826`), on
canonical `Mathlib` and `TauCeti` elliptic curves, isogenies, Vélu quotients, and Weil pairings.

## Main definitions

* `Papers.arxiv_2608_06826.kaniMap` and `Papers.arxiv_2608_06826.kaniDual`: Kani's
  2-dimensional isogeny `ρ : E₀ × E₃ → E₁ × E₂` and its dual (`main.tex:178-198`).
* `Papers.arxiv_2608_06826.msidhMaskGroup`: the M-SIDH masking group `μ₂(N)` (`main.tex:212`).
* `Papers.arxiv_2608_06826.ArtificialOrientation`: artificial `A`-orientation `(G₁, G₂)` for
  bin/terSIDH (`main.tex:226`).
* `Papers.arxiv_2608_06826.pokeStartingCurve`: the starting curve `E₀ : y² = x³ + x`
  (`main.tex:247`, `578`).
* `Papers.arxiv_2608_06826.pokexPrime`: the 431-bit POKEx prime `2^129 * 3^164 * 5^18 - 1`
  (`main.tex:576`).

## Main results

* `Papers.arxiv_2608_06826.mem_ker_iff_pointMap_eq_zero`: kernel membership of a rational point
  agrees with vanishing under `Hom.pointMap` over an arbitrary field.
* `Papers.arxiv_2608_06826.isogeny_eq_of_degree_mul_four_lt_sq`: an isogeny of degree `d` with
  `4d < N²` is uniquely determined by its action on a full rational `N`-torsion subgroup.
* `Papers.arxiv_2608_06826.sidh_shared_secret_j_eq`: equality of shared `j`-invariants
  `j(E_AB) = j(E_BA)` in SIDH (`main.tex:171`).
* `Papers.arxiv_2608_06826.kaniDual_comp_kaniMap`,
  `Papers.arxiv_2608_06826.kaniMap_comp_kaniDual`,
  `Papers.arxiv_2608_06826.kaniMap_kernel_point`: Kani's `(N, N)`-isogeny identities and kernel
  elements (with `kani_neg_d1_counterexample` for the sign in `main.tex:198`).
* `Papers.arxiv_2608_06826.msidh_weilPairing_masked`: M-SIDH masked Weil pairing verification
  (with `msidh_bob_exponent_counterexample` for the exponent typo in `main.tex:220`).
* `Papers.arxiv_2608_06826.pokeStartingCurve_j` and
  `Papers.arxiv_2608_06826.pokeStartingCurve_isSupersingular`: `j(E₀) = 1728` and
  supersingularity of `y² = x³ + x` in every field of prime characteristic `p ≡ 3 (mod 4)`.
-/

public section

namespace Papers.arxiv_2608_06826

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

/-! ### Core Isogeny Toolkit over Arbitrary Fields -/

section IsogenyToolkit

variable {F : Type*} [Field F] [DecidableEq F]

/-- Cardinality of the join of two disjoint additive subgroups equals the product of their
cardinalities. -/
private theorem card_sup_of_disjoint {G : Type*} [AddCommGroup G]
    {H₁ H₂ : AddSubgroup G} (hdisj : H₁ ⊓ H₂ = ⊥) :
    Nat.card (H₁ ⊔ H₂ : AddSubgroup G) = Nat.card H₁ * Nat.card H₂ := by
  let f : H₁ × H₂ → (H₁ ⊔ H₂ : AddSubgroup G) := fun p =>
    ⟨p.1.1 + p.2.1, AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left p.1.2)
      (AddSubgroup.mem_sup_right p.2.2)⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ h
      have heq : x₁ + y₁ = x₂ + y₂ := congrArg Subtype.val h
      have hdiff : x₁ - x₂ = y₂ - y₁ := by
        rw [sub_eq_sub_iff_add_eq_add]
        simpa [add_comm] using heq
      have hmem : x₁ - x₂ ∈ (H₁ ⊓ H₂ : AddSubgroup G) :=
        ⟨H₁.sub_mem hx₁ hx₂, hdiff ▸ H₂.sub_mem hy₂ hy₁⟩
      rw [hdisj, AddSubgroup.mem_bot] at hmem
      have hx : x₁ = x₂ := sub_eq_zero.mp hmem
      have hy : y₁ = y₂ := (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
      subst hx; subst hy; rfl
    · rintro ⟨z, hz⟩
      rcases AddSubgroup.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij).symm).trans (Nat.card_prod H₁ H₂)

/-- If `H ≤ K` are additive subgroups with `K` finite and `Nat.card K ≤ Nat.card H`,
then `H = K`. -/
private theorem addSubgroup_eq_of_le_of_card_le {G : Type*} [AddCommGroup G]
    {H K : AddSubgroup G} [Finite K] (hle : H ≤ K) (hcard : Nat.card K ≤ Nat.card H) :
    H = K := by
  classical
  have : Finite H := Finite.of_injective _ (AddSubgroup.inclusion_injective hle)
  let : Fintype K := Fintype.ofFinite K
  let : Fintype H := Fintype.ofFinite H
  have hbij : Function.Bijective (AddSubgroup.inclusion hle) :=
    (Fintype.bijective_iff_injective_and_card (AddSubgroup.inclusion hle)).mpr
      ⟨AddSubgroup.inclusion_injective hle,
        le_antisymm (Fintype.card_le_of_injective _ (AddSubgroup.inclusion_injective hle))
          (by simpa [Nat.card_eq_fintype_card] using hcard)⟩
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
  have hyx' : y = x := congrArg Subtype.val hyx
  exact hyx' ▸ hy

/-- Base-changing `Point.equivBaseChangeSelf W P` to an `F`-algebra `L` agrees with `Point.mapAlong`
along `algebraMap F L`. -/
private theorem baseChange_equivBaseChangeSelf_eq_mapAlong
    {W : WeierstrassCurve.Affine F} {L : Type*} [Field L] [Algebra F L] [DecidableEq L]
    (P : W.Point) :
    Point.baseChange (W' := W) F L (Point.equivBaseChangeSelf W P) =
      P.mapAlong (algebraMap F L) (algebraMap F L).injective := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, map_zero, Point.mapAlong_zero]; rfl
  · simp only [Point.equivBaseChangeSelf_some, Point.baseChange, Point.map_some,
      Point.mapAlong_some]; rfl

/-- Over an arbitrary field `F`, a rational point `P : W₁.Point` lies in `φ.ker` (via
`Point.equivBaseChangeSelf`) if and only if `(Hom.ofIsogeny φ).pointMap P = 0`. -/
theorem mem_ker_iff_pointMap_eq_zero {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂) (P : W₁.Point) :
    Point.equivBaseChangeSelf W₁ P ∈ φ.ker ↔ (Hom.ofIsogeny φ).pointMap P = 0 := by
  classical
  let P' : (W₁⁄F).toAffine.Point := Point.equivBaseChangeSelf W₁ P
  rw [Isogeny.mem_ker_iff_map_tautologicalPoint_eq]
  have hL :
      Point.map (translation W₁ P').toAlgHom (CoordinatePullback.tautologicalPoint φ.pullback) =
        CoordinatePullback.tautologicalPoint φ.pullback +
          Point.baseChange (W' := W₂) F W₁.FunctionField
            (Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P)) := by
    have h1 := Hom.pointMap_map_algebraMap_map_genericPoint (Hom.ofIsogeny φ)
      (translation W₁ P').toAlgHom
    rw [Hom.tautologicalPoint_ofIsogeny] at h1
    erw [← h1, map_translation_genericPoint, translatedGenericPoint_def, Hom.pointMap_add]
    congr 1
    · erw [Hom.pointMap_map_algebraMap_genericPoint, Hom.tautologicalPoint_ofIsogeny]
    · erw [baseChange_equivBaseChangeSelf_eq_mapAlong P, Hom.pointMap_map,
        ← baseChange_equivBaseChangeSelf_eq_mapAlong]
  rw [hL, add_eq_left]
  constructor
  · intro h
    have hinj := Point.map_injective (W' := W₂) (f := Algebra.ofId F W₁.FunctionField)
    have h0 :
        Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P) = 0 :=
      hinj (by simpa only [Point.baseChange, map_zero] using h)
    exact (Point.equivBaseChangeSelf W₂).map_eq_zero_iff.mp h0
  · intro h
    simp [h]

/-- The kernel subgroup `φ.ker` is the transport of `(Hom.ofIsogeny φ).pointMapHom.ker` along
`Point.equivBaseChangeSelf`. -/
theorem ker_eq_map_ker_pointMapHom {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂) :
    φ.ker = (Hom.ofIsogeny φ).pointMapHom.ker.map
      (Point.equivBaseChangeSelf W₁).toAddMonoidHom := by
  ext Q
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker, Hom.pointMapHom_apply,
    AddEquiv.coe_toAddMonoidHom]
  constructor
  · intro hQ
    refine ⟨(Point.equivBaseChangeSelf W₁).symm Q, ?_,
      (Point.equivBaseChangeSelf W₁).apply_symm_apply Q⟩
    exact (mem_ker_iff_pointMap_eq_zero φ _).mp
      (by simpa [(Point.equivBaseChangeSelf W₁).apply_symm_apply] using hQ)
  · rintro ⟨P, hP, rfl⟩
    exact (mem_ker_iff_pointMap_eq_zero φ P).mpr hP

/-- Pushforward kernel composition: for separable-with-rational-kernel isogenies `φ : W₁ → W₂` and
`ψ : W₂ → W₃` where `ψ.ker = φ(H)` and `gcd(deg φ, #H) = 1`, the composite `ψ ∘ φ` has rational
kernel `φ.ker ⊔ H` of cardinality `deg (ψ ∘ φ)`. -/
theorem ker_comp_eq_sup_of_coprime {W₁ W₂ W₃ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (φ : Isogeny W₁ W₂) (ψ : Isogeny W₂ W₃)
    (hφ : Nat.card φ.ker = φ.degree) (hψ : Nat.card ψ.ker = ψ.degree)
    (H : AddSubgroup W₁.Point) [Finite H]
    (hH : ψ.ker = (H.map (Hom.ofIsogeny φ).pointMapHom).map
      (Point.equivBaseChangeSelf W₂).toAddMonoidHom)
    (hcop : Nat.Coprime φ.degree (Nat.card H)) :
    (ψ.comp φ).ker = φ.ker ⊔ H.map (Point.equivBaseChangeSelf W₁).toAddMonoidHom ∧
      Nat.card (ψ.comp φ).ker = (ψ.comp φ).degree := by
  let H' : AddSubgroup (W₁⁄F).toAffine.Point :=
    H.map (Point.equivBaseChangeSelf W₁).toAddMonoidHom
  have hH'_fin : Finite H' := by
    have : Set.Finite (H' : Set (W₁⁄F).toAffine.Point) :=
      (Set.toFinite (H : Set W₁.Point)).image _
    exact this.to_subtype
  have hφ_le : φ.ker ≤ (ψ.comp φ).ker := Isogeny.ker_le_ker_comp ψ φ
  have hH'_le : H' ≤ (ψ.comp φ).ker := by
    rintro _ ⟨P, hP, rfl⟩
    simp only [AddEquiv.coe_toAddMonoidHom]
    rw [mem_ker_iff_pointMap_eq_zero, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]
    rw [← mem_ker_iff_pointMap_eq_zero, hH]
    exact ⟨(Hom.ofIsogeny φ).pointMap P, ⟨P, hP, Hom.pointMapHom_apply _ _⟩, rfl⟩
  have hsup_le : φ.ker ⊔ H' ≤ (ψ.comp φ).ker := sup_le hφ_le hH'_le
  have hcard_H' : Nat.card H' = Nat.card H :=
    Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ _ (Point.equivBaseChangeSelf W₁).injective).symm.toEquiv
  have hdisj : φ.ker ⊓ H' = ⊥ := by
    have hd1 : Nat.card (φ.ker ⊓ H' : AddSubgroup _) ∣ Nat.card φ.ker :=
      AddSubgroup.card_dvd_of_le inf_le_left
    have hd2 : Nat.card (φ.ker ⊓ H' : AddSubgroup _) ∣ Nat.card H' :=
      AddSubgroup.card_dvd_of_le inf_le_right
    rw [hφ] at hd1
    rw [hcard_H'] at hd2
    have hle1 : Nat.card (φ.ker ⊓ H' : AddSubgroup _) ≤ 1 :=
      Nat.le_of_dvd Nat.one_pos (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    have : Finite (φ.ker ⊓ H' : AddSubgroup _) :=
      Finite.of_injective _ (AddSubgroup.inclusion_injective (inf_le_left : φ.ker ⊓ H' ≤ φ.ker))
    exact (addSubgroup_eq_of_le_of_card_le (bot_le : (⊥ : AddSubgroup _) ≤ φ.ker ⊓ H')
      (by rw [AddSubgroup.card_bot]; exact hle1)).symm
  have hcard_img : Nat.card (H.map (Hom.ofIsogeny φ).pointMapHom) = Nat.card H := by
    have hinj : Set.InjOn (Hom.ofIsogeny φ).pointMapHom (H : Set W₁.Point) := by
      intro x hx y hy hxy
      have hsub : x - y ∈ H := H.sub_mem hx hy
      have hker : Point.equivBaseChangeSelf W₁ (x - y) ∈ φ.ker := by
        rw [mem_ker_iff_pointMap_eq_zero, Hom.pointMap_sub, sub_eq_zero]
        simpa [Hom.pointMapHom_apply] using hxy
      have hmem : Point.equivBaseChangeSelf W₁ (x - y) ∈ (φ.ker ⊓ H' : AddSubgroup _) :=
        ⟨hker, ⟨x - y, hsub, rfl⟩⟩
      rw [hdisj, AddSubgroup.mem_bot] at hmem
      exact sub_eq_zero.mp ((Point.equivBaseChangeSelf W₁).map_eq_zero_iff.mp hmem)
    let e : H → H.map (Hom.ofIsogeny φ).pointMapHom := fun x =>
      ⟨(Hom.ofIsogeny φ).pointMapHom x.1, ⟨x.1, x.2, rfl⟩⟩
    have he : Function.Bijective e :=
      ⟨fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)),
       fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    exact Nat.card_congr (Equiv.ofBijective e he).symm
  have hdeg_ψ : ψ.degree = Nat.card H := by
    rw [← hψ, hH]
    exact (Nat.card_congr (AddSubgroup.equivMapOfInjective _ _
      (Point.equivBaseChangeSelf W₂).injective).symm.toEquiv).trans hcard_img
  have hcard_sup : Nat.card (φ.ker ⊔ H' : AddSubgroup _) = (ψ.comp φ).degree := by
    rw [card_sup_of_disjoint hdisj, hφ, hcard_H', Isogeny.degree_comp, hdeg_ψ, mul_comm]
  have hcard_le : Nat.card (ψ.comp φ).ker ≤ (ψ.comp φ).degree := (ψ.comp φ).card_ker_le_degree
  have hcard_ge : (ψ.comp φ).degree ≤ Nat.card (ψ.comp φ).ker :=
    hcard_sup ▸ AddSubgroup.card_le_of_le hsup_le
  have hcard_eq : Nat.card (ψ.comp φ).ker = (ψ.comp φ).degree := le_antisymm hcard_le hcard_ge
  have heq : φ.ker ⊔ H' = (ψ.comp φ).ker :=
    addSubgroup_eq_of_le_of_card_le hsup_le (by rw [hcard_sup, hcard_eq])
  exact ⟨heq.symm, hcard_eq⟩

/-- **2D-representation uniqueness of isogenies**: if `E₁` has full rational `N`-torsion of order
`N²`, then two isogenies `ψ₁, ψ₂ : E₁ → E₂` of equal degree `d` with `4d < N²` that agree on all
of `E₁[N]` must be equal. -/
theorem isogeny_eq_of_degree_mul_four_lt_sq {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic] {N : ℕ} (hN : 0 < N)
    (htors : Nat.card (AddSubgroup.torsionBy W₁.Point (N : ℤ)) = N ^ 2)
    {ψ₁ ψ₂ : Isogeny W₁ W₂} (hdeg : ψ₁.degree = ψ₂.degree)
    (hlt : 4 * ψ₁.degree < N ^ 2)
    (hagree : ∀ P : AddSubgroup.torsionBy W₁.Point (N : ℤ),
      (Hom.ofIsogeny ψ₁).pointMap P = (Hom.ofIsogeny ψ₂).pointMap P) :
    ψ₁ = ψ₂ := by
  by_contra hne
  let h : Hom W₁ W₂ := Hom.ofIsogeny ψ₁ - Hom.ofIsogeny ψ₂
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr fun heq ↦ hne (Hom.ofIsogeny_injective heq)
  let χ : Isogeny W₁ W₂ := Hom.toIsogeny hh_ne
  have hχ_of : Hom.ofIsogeny χ = h := Hom.ofIsogeny_toIsogeny hh_ne
  have hN_ne : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let mulN : Isogeny W₁ W₁ := mulByIntIsogenyOfNeZero W₁ hN_ne
  have hker_le : mulN.ker ≤ χ.ker := by
    intro Q hQ
    rw [ker_mulByIntIsogeny_eq_torsionBy] at hQ
    let P : W₁.Point := (Point.equivBaseChangeSelf W₁).symm Q
    have hP_eq : Point.equivBaseChangeSelf W₁ P = Q :=
      (Point.equivBaseChangeSelf W₁).apply_symm_apply Q
    have hP_tors : P ∈ AddSubgroup.torsionBy W₁.Point (N : ℤ) := by
      rw [AddSubgroup.torsionBy.nsmul_iff] at hQ ⊢
      have hmap := map_nsmul (Point.equivBaseChangeSelf W₁) N P
      rw [hP_eq] at hmap
      exact (Point.equivBaseChangeSelf W₁).map_eq_zero_iff.mp (hmap.trans hQ)
    rw [← hP_eq, mem_ker_iff_pointMap_eq_zero, hχ_of]
    simp only [h, Hom.sub_pointMap, sub_eq_zero]
    exact hagree ⟨P, hP_tors⟩
  have hcard_mulN : Nat.card mulN.ker = mulN.degree := by
    rw [ker_mulByIntIsogeny_eq_torsionBy, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast]
    have heq_sub :
        (AddSubgroup.torsionBy W₁.Point (N : ℤ)).map
            (Point.equivBaseChangeSelf W₁).toAddMonoidHom =
          AddSubgroup.torsionBy (W₁⁄F).toAffine.Point (N : ℤ) := by
      ext Q
      simp only [AddSubgroup.mem_map, AddSubgroup.torsionBy.nsmul_iff,
        AddEquiv.coe_toAddMonoidHom]
      constructor
      · rintro ⟨P, hP, rfl⟩
        rw [← map_nsmul, hP, map_zero]
      · intro hQ
        refine ⟨(Point.equivBaseChangeSelf W₁).symm Q, ?_,
          (Point.equivBaseChangeSelf W₁).apply_symm_apply Q⟩
        have h1 := map_nsmul (Point.equivBaseChangeSelf W₁)
          N ((Point.equivBaseChangeSelf W₁).symm Q)
        rw [(Point.equivBaseChangeSelf W₁).apply_symm_apply] at h1
        exact (Point.equivBaseChangeSelf W₁).map_eq_zero_iff.mp (h1.trans hQ)
    rw [← heq_sub]
    exact (Nat.card_congr ((AddSubgroup.torsionBy W₁.Point (N : ℤ)).equivMapOfInjective
      (Point.equivBaseChangeSelf W₁).toAddMonoidHom
      (Point.equivBaseChangeSelf W₁).injective).symm.toEquiv).trans htors
  obtain ⟨f, hf, -⟩ := (Isogeny.existsUnique_comp_eq_iff_ker_le hcard_mulN χ).mpr hker_le
  have hdeg_lb : N ^ 2 ≤ χ.degree := by
    have hcomp_deg := congrArg Isogeny.degree hf
    rw [Isogeny.degree_comp, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast] at hcomp_deg
    have hf_pos : 1 ≤ f.degree := Nat.succ_le_of_lt f.degree_pos
    calc N ^ 2 = 1 * N ^ 2 := (one_mul _).symm
      _ ≤ f.degree * N ^ 2 := Nat.mul_le_mul_right _ hf_pos
      _ = χ.degree := hcomp_deg
  have hpara :
      Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁ + Hom.ofIsogeny ψ₂) +
          Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁ - Hom.ofIsogeny ψ₂) =
        2 * Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁) +
          2 * Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₂) := by
    have h1 :
        (Hom.degreeForm W₁ W₂).polarBilin (Hom.ofIsogeny ψ₁) (Hom.ofIsogeny ψ₂) =
          Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁ + Hom.ofIsogeny ψ₂) -
            Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁) -
            Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₂) := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    have h2 :
        (Hom.degreeForm W₁ W₂).polarBilin (Hom.ofIsogeny ψ₁) (-(Hom.ofIsogeny ψ₂)) =
          Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁ - Hom.ofIsogeny ψ₂) -
            Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁) -
            Hom.degreeForm W₁ W₂ (-(Hom.ofIsogeny ψ₂)) := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← sub_eq_add_neg]
    rw [map_neg, QuadraticMap.map_neg] at h2
    linarith
  have hnonneg : 0 ≤ Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁ + Hom.ofIsogeny ψ₂) := by
    rw [Hom.degreeForm_apply]
    exact Nat.cast_nonneg _
  have hdeg_ub : χ.degree ≤ 4 * ψ₁.degree := by
    have hχ_deg : (χ.degree : ℤ) =
        Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁ - Hom.ofIsogeny ψ₂) := by
      dsimp only [h] at hχ_of
      rw [Hom.degreeForm_apply, ← hχ_of, Hom.degree_ofIsogeny]
    have h1 : Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₁) = ψ₁.degree := by
      rw [Hom.degreeForm_apply, Hom.degree_ofIsogeny]
    have h2 : Hom.degreeForm W₁ W₂ (Hom.ofIsogeny ψ₂) = ψ₁.degree := by
      rw [Hom.degreeForm_apply, Hom.degree_ofIsogeny, hdeg]
    omega
  omega

end IsogenyToolkit

/-! ### Section 2.1: SIDH Shared Secret Equality (`main.tex:168-171`) -/

section SIDH

variable {F : Type*} [Field F] [DecidableEq F]

/-- Two separable-with-rational-kernel isogenies out of `W₁` having the same kernel have codomains
with equal `j`-invariant. -/
private theorem j_eq_of_ker_eq {W₁ W₂ W₃ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    {ψ₁ : Isogeny W₁.toAffine W₂.toAffine} {ψ₂ : Isogeny W₁.toAffine W₃.toAffine}
    (h₁ : Nat.card ψ₁.ker = ψ₁.degree) (h₂ : Nat.card ψ₂.ker = ψ₂.degree)
    (hker : ψ₁.ker = ψ₂.ker) : W₂.j = W₃.j := by
  obtain ⟨C, ⟨hC, -⟩, -⟩ :=
    Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq h₁ h₂ hker
  have h : C • W₂ = W₃ := hC
  subst h
  exact (WeierstrassCurve.variableChange_j W₂ C).symm

/-- **SIDH shared-secret equality** (`main.tex:171`): for coprime finite subgroups `H_A, H_B` of
an elliptic curve `E`, any separable-with-rational-kernel isogenies `φ_A : E → E_A` (kernel `H_A`),
`φ_B : E → E_B` (kernel `H_B`), `φ_B' : E_A → E_AB` (kernel `φ_A(H_B)`), and `φ_A' : E_B → E_BA`
(kernel `φ_B(H_A)`) yield isomorphic codomain curves `E_BA ≅ E_AB` with equal `j`-invariant
`j(E_BA) = j(E_AB)`. -/
theorem sidh_shared_secret_j_eq {E E_A E_B E_AB E_BA : WeierstrassCurve F}
    [E.IsElliptic] [E_A.IsElliptic] [E_B.IsElliptic] [E_AB.IsElliptic] [E_BA.IsElliptic]
    (H_A H_B : AddSubgroup E.toAffine.Point) [Finite H_A] [Finite H_B]
    (hcop : Nat.Coprime (Nat.card H_A) (Nat.card H_B))
    (φ_A : Isogeny E.toAffine E_A.toAffine) (φ_B : Isogeny E.toAffine E_B.toAffine)
    (φ_B' : Isogeny E_A.toAffine E_AB.toAffine) (φ_A' : Isogeny E_B.toAffine E_BA.toAffine)
    (hφA_deg : Nat.card φ_A.ker = φ_A.degree) (hφB_deg : Nat.card φ_B.ker = φ_B.degree)
    (hφB'_deg : Nat.card φ_B'.ker = φ_B'.degree) (hφA'_deg : Nat.card φ_A'.ker = φ_A'.degree)
    (hφA_ker : φ_A.ker = H_A.map (Point.equivBaseChangeSelf E.toAffine).toAddMonoidHom)
    (hφB_ker : φ_B.ker = H_B.map (Point.equivBaseChangeSelf E.toAffine).toAddMonoidHom)
    (hφB'_ker : φ_B'.ker = (H_B.map (Hom.ofIsogeny φ_A).pointMapHom).map
      (Point.equivBaseChangeSelf E_A.toAffine).toAddMonoidHom)
    (hφA'_ker : φ_A'.ker = (H_A.map (Hom.ofIsogeny φ_B).pointMapHom).map
      (Point.equivBaseChangeSelf E_B.toAffine).toAddMonoidHom) :
    E_BA.j = E_AB.j := by
  have hdegA : φ_A.degree = Nat.card H_A := by
    rw [← hφA_deg, hφA_ker]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ _
        (Point.equivBaseChangeSelf E.toAffine).injective).symm.toEquiv
  have hdegB : φ_B.degree = Nat.card H_B := by
    rw [← hφB_deg, hφB_ker]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ _
        (Point.equivBaseChangeSelf E.toAffine).injective).symm.toEquiv
  have hBA := ker_comp_eq_sup_of_coprime φ_A φ_B' hφA_deg hφB'_deg H_B hφB'_ker
    (hdegA ▸ hcop)
  have hAB := ker_comp_eq_sup_of_coprime φ_B φ_A' hφB_deg hφA'_deg H_A hφA'_ker
    (hdegB ▸ hcop.symm)
  have hker_eq : (φ_A'.comp φ_B).ker = (φ_B'.comp φ_A).ker := by
    rw [hAB.1, hBA.1, hφB_ker, hφA_ker, sup_comm]
  exact j_eq_of_ker_eq hAB.2 hBA.2 hker_eq

end SIDH

/-! ### Section 2.1: Kani's 2D Isogeny (`main.tex:178-198`) -/

section Kani

variable {F : Type*} [Field F] [DecidableEq F]
  {E₀ E₁ E₂ E₃ : WeierstrassCurve.Affine F}
  [E₀.IsElliptic] [E₁.IsElliptic] [E₂.IsElliptic] [E₃.IsElliptic]

/-- Kani's 2-dimensional isogeny map `ρ = [[φ, γ'̂], [-γ, φ'̂]] : E₀ × E₃ →+ E₁ × E₂`
(`main.tex:193-196`) induced on rational points by a commutative square of isogenies. -/
noncomputable def kaniMap (φ : Isogeny E₀ E₁) (γ : Isogeny E₀ E₂)
    (φ' : Isogeny E₂ E₃) (γ' : Isogeny E₁ E₃) :
    E₀.Point × E₃.Point →+ E₁.Point × E₂.Point where
  toFun p :=
    ((Hom.ofIsogeny φ).pointMap p.1 + (Hom.ofIsogeny γ'.dual).pointMap p.2,
     -((Hom.ofIsogeny γ).pointMap p.1) + (Hom.ofIsogeny φ'.dual).pointMap p.2)
  map_zero' := by simp
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, ← Hom.pointMapHom_apply, map_add] <;> abel

/-- The dual 2-dimensional isogeny map `ρ̃ = [[φ̂, -γ̂], [γ', φ']] : E₁ × E₂ →+ E₀ × E₃`
associated to `kaniMap`. -/
noncomputable def kaniDual (φ : Isogeny E₀ E₁) (γ : Isogeny E₀ E₂)
    (φ' : Isogeny E₂ E₃) (γ' : Isogeny E₁ E₃) :
    E₁.Point × E₂.Point →+ E₀.Point × E₃.Point where
  toFun q :=
    ((Hom.ofIsogeny φ.dual).pointMap q.1 - (Hom.ofIsogeny γ.dual).pointMap q.2,
     (Hom.ofIsogeny γ').pointMap q.1 + (Hom.ofIsogeny φ').pointMap q.2)
  map_zero' := by simp
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, ← Hom.pointMapHom_apply, map_add] <;> abel

/-- Kani's 2-dimensional isogeny satisfies `ρ̃ ∘ ρ = [d₁ + d₂]` on `E₀ × E₃`, where `d₁ = deg φ =
deg φ'` and `d₂ = deg γ = deg γ'`. -/
theorem kaniDual_comp_kaniMap (φ : Isogeny E₀ E₁) (γ : Isogeny E₀ E₂)
    (φ' : Isogeny E₂ E₃) (γ' : Isogeny E₁ E₃)
    (hcomm : γ'.comp φ = φ'.comp γ)
    (hd₁ : φ'.degree = φ.degree) (hd₂ : γ'.degree = γ.degree)
    (p : E₀.Point × E₃.Point) :
    kaniDual φ γ φ' γ' (kaniMap φ γ φ' γ' p) = (φ.degree + γ.degree) • p := by
  have hdual_comm : φ.dual.comp γ'.dual = γ.dual.comp φ'.dual := by
    rw [Isogeny.dual_comp_dual, Isogeny.dual_comp_dual, hcomm]
  rcases p with ⟨P, Q⟩
  ext
  · simp only [kaniDual, kaniMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_smul, Prod.fst_add,
      Prod.smul_fst, Hom.pointMap_add, Hom.pointMap_neg, Isogeny.pointMap_dual_pointMap]
    have hcancel :
        (Hom.ofIsogeny φ.dual).pointMap ((Hom.ofIsogeny γ'.dual).pointMap Q) =
          (Hom.ofIsogeny γ.dual).pointMap ((Hom.ofIsogeny φ'.dual).pointMap Q) := by
      rw [← Hom.comp_pointMap, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny,
        Hom.ofIsogeny_comp_ofIsogeny, hdual_comm]
    rw [hcancel]
    abel
  · simp only [kaniDual, kaniMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_smul, Prod.snd_add,
      Prod.smul_snd, Hom.pointMap_add, Hom.pointMap_neg, Isogeny.pointMap_pointMap_dual, hd₁, hd₂]
    have hcancel :
        (Hom.ofIsogeny γ').pointMap ((Hom.ofIsogeny φ).pointMap P) =
          (Hom.ofIsogeny φ').pointMap ((Hom.ofIsogeny γ).pointMap P) := by
      rw [← Hom.comp_pointMap, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny,
        Hom.ofIsogeny_comp_ofIsogeny, hcomm]
    rw [hcancel]
    abel

omit [DecidableEq F] in
/-- Cancellation of a positive integer multiple in `Hom W₁ W₂`. -/
private theorem hom_eq_of_nsmul_eq {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₂.IsElliptic] {n : ℕ} (hn : n ≠ 0) {f g : Hom W₁ W₂}
    (h : n • f = n • g) : f = g := by
  have hsub : n • (f - g) = 0 := by rw [smul_sub, h, sub_self]
  have hdeg : n ^ 2 * (f - g).degree = 0 := by
    rw [← Hom.degree_nsmul, hsub, Hom.degree_zero]
  have hfg : (f - g).degree = 0 :=
    (mul_eq_zero.mp hdeg).resolve_left (pow_ne_zero 2 hn)
  exact sub_eq_zero.mp ((Hom.degree_eq_zero_iff (f - g)).mp hfg)

/-- Kani's 2-dimensional isogeny satisfies `ρ ∘ ρ̃ = [d₁ + d₂]` on `E₁ × E₂`. -/
theorem kaniMap_comp_kaniDual (φ : Isogeny E₀ E₁) (γ : Isogeny E₀ E₂)
    (φ' : Isogeny E₂ E₃) (γ' : Isogeny E₁ E₃)
    (hcomm : γ'.comp φ = φ'.comp γ)
    (hd₁ : φ'.degree = φ.degree) (hd₂ : γ'.degree = γ.degree)
    (q : E₁.Point × E₂.Point) :
    kaniMap φ γ φ' γ' (kaniDual φ γ φ' γ' q) = (φ.degree + γ.degree) • q := by
  have h1 : (Hom.ofIsogeny φ).comp (Hom.ofIsogeny γ.dual) =
      (Hom.ofIsogeny γ'.dual).comp (Hom.ofIsogeny φ') := by
    refine hom_eq_of_nsmul_eq γ.degree_ne_zero ?_
    have hmul :
        ((Hom.ofIsogeny φ).comp (Hom.ofIsogeny γ.dual)).comp (Hom.ofIsogeny γ) =
          ((Hom.ofIsogeny γ'.dual).comp (Hom.ofIsogeny φ')).comp (Hom.ofIsogeny γ) := by
      rw [Hom.comp_assoc, Isogeny.ofIsogeny_dual_comp_ofIsogeny,
        Hom.comp_assoc, Hom.ofIsogeny_comp_ofIsogeny, ← hcomm,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc,
        Isogeny.ofIsogeny_dual_comp_ofIsogeny, hd₂]
      simp only [Hom.comp_nsmul, Hom.nsmul_comp, Hom.comp_id, Hom.id_comp]
    have hmul' := congrArg (fun f ↦ f.comp (Hom.ofIsogeny γ.dual)) hmul
    simpa only [Hom.comp_assoc, Isogeny.ofIsogeny_comp_ofIsogeny_dual, Hom.comp_nsmul,
      Hom.nsmul_comp, Hom.comp_id, Hom.id_comp] using hmul'
  have h2 : (Hom.ofIsogeny γ).comp (Hom.ofIsogeny φ.dual) =
      (Hom.ofIsogeny φ'.dual).comp (Hom.ofIsogeny γ') := by
    refine hom_eq_of_nsmul_eq φ.degree_ne_zero ?_
    have hmul :
        ((Hom.ofIsogeny γ).comp (Hom.ofIsogeny φ.dual)).comp (Hom.ofIsogeny φ) =
          ((Hom.ofIsogeny φ'.dual).comp (Hom.ofIsogeny γ')).comp (Hom.ofIsogeny φ) := by
      rw [Hom.comp_assoc, Isogeny.ofIsogeny_dual_comp_ofIsogeny,
        Hom.comp_assoc, Hom.ofIsogeny_comp_ofIsogeny, hcomm,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc,
        Isogeny.ofIsogeny_dual_comp_ofIsogeny, hd₁]
      simp only [Hom.comp_nsmul, Hom.nsmul_comp, Hom.comp_id, Hom.id_comp]
    have hmul' := congrArg (fun f ↦ f.comp (Hom.ofIsogeny φ.dual)) hmul
    simpa only [Hom.comp_assoc, Isogeny.ofIsogeny_comp_ofIsogeny_dual, Hom.comp_nsmul,
      Hom.nsmul_comp, Hom.comp_id, Hom.id_comp] using hmul'
  rcases q with ⟨P, Q⟩
  ext
  · simp only [kaniMap, kaniDual, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_smul, Prod.fst_add,
      Prod.smul_fst, Hom.pointMap_add, Hom.pointMap_sub, Isogeny.pointMap_pointMap_dual,
      Isogeny.pointMap_dual_pointMap, hd₂]
    have hc :
        (Hom.ofIsogeny φ).pointMap ((Hom.ofIsogeny γ.dual).pointMap Q) =
          (Hom.ofIsogeny γ'.dual).pointMap ((Hom.ofIsogeny φ').pointMap Q) := by
      rw [← Hom.comp_pointMap, ← Hom.comp_pointMap, h1]
    rw [hc]
    abel
  · simp only [kaniMap, kaniDual, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_smul, Prod.snd_add,
      Prod.smul_snd, Hom.pointMap_add, Hom.pointMap_sub, Isogeny.pointMap_pointMap_dual,
      Isogeny.pointMap_dual_pointMap, hd₁]
    have hc :
        (Hom.ofIsogeny γ).pointMap ((Hom.ofIsogeny φ.dual).pointMap P) =
          (Hom.ofIsogeny φ'.dual).pointMap ((Hom.ofIsogeny γ').pointMap P) := by
      rw [← Hom.comp_pointMap, ← Hom.comp_pointMap, h2]
    rw [hc]
    abel

/-- For `T ∈ E₀[d₁ + d₂]`, the point `([d₁] T, (γ' ∘ φ)(T))` (equivalently `([-d₂] T, (γ' ∘ φ)(T))`)
lies in `ker (kaniMap φ γ φ' γ')` (`main.tex:198`, with the corrected sign `[d₁] = [-d₂] mod N`). -/
theorem kaniMap_kernel_point (φ : Isogeny E₀ E₁) (γ : Isogeny E₀ E₂)
    (φ' : Isogeny E₂ E₃) (γ' : Isogeny E₁ E₃)
    (hcomm : γ'.comp φ = φ'.comp γ)
    (hd₁ : φ'.degree = φ.degree) (hd₂ : γ'.degree = γ.degree)
    {T : E₀.Point} (hT : (φ.degree + γ.degree) • T = 0) :
    kaniMap φ γ φ' γ' (φ.degree • T, (Hom.ofIsogeny (γ'.comp φ)).pointMap T) = 0 := by
  ext
  · simp only [kaniMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_zero,
      Hom.pointMap_nsmul, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      Isogeny.pointMap_dual_pointMap, hd₂, ← add_smul]
    rw [← Hom.pointMap_nsmul, hT, Hom.pointMap_zero]
  · simp only [kaniMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_zero,
      Hom.pointMap_nsmul, hcomm, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      Isogeny.pointMap_dual_pointMap, hd₁]
    abel

/-- Counterexample witness for the sign typo `[-d₁]` in `main.tex:198`: when `d₁ = deg φ = 1`,
`d₂ = deg γ = 2`, and `T : W₁.Point` is any nonzero point (in particular any nonzero `T ∈ E₀[3]`)
with `φ = id`, the vector `([-d₁] T, (γ' ∘ φ)(T))` has first coordinate `T ≠ 0` under `kaniMap`. -/
theorem kani_neg_d1_counterexample {W₁ W₂ : WeierstrassCurve.Affine F}
    [W₁.IsElliptic] [W₂.IsElliptic]
    (γ : Isogeny W₁ W₂) (hγ : γ.degree = 2)
    {T : W₁.Point} (hTne : T ≠ 0) :
    kaniMap (Isogeny.id W₁) γ (Isogeny.id W₂) γ (-((1 : ℕ) • T),
      (Hom.ofIsogeny (γ.comp (Isogeny.id W₁))).pointMap T) ≠ 0 := by
  intro hzero
  have hfst := congrArg Prod.fst hzero
  simp only [kaniMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_zero, one_smul,
    Hom.pointMap_neg, ← Hom.id_def, Hom.id_pointMap, Isogeny.comp_id,
    Isogeny.pointMap_dual_pointMap, hγ] at hfst
  have hT : T = 0 := by
    have : -T + (2 : ℕ) • T = T := by
      rw [two_nsmul, neg_add_cancel_left]
    rwa [this] at hfst
  exact hTne hT

end Kani

/-! ### Section 2.2: M-SIDH Masking Group and Weil Pairing Verification (`main.tex:201-220`) -/

section MSIDH

/-- The M-SIDH masking group `μ₂(N) = { x ∈ ℤ/Nℤ | x² ≡ 1 (mod N) }` (`main.tex:212`). -/
def msidhMaskGroup (N : ℕ) : Subgroup (ZMod N)ˣ where
  carrier := { x | x ^ 2 = 1 }
  mul_mem' {a b} ha hb := by
    change (a * b) ^ 2 = 1
    rw [mul_pow, ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change a⁻¹ ^ 2 = 1
    rw [inv_pow, ha, inv_one]

/-- Membership characterization for `msidhMaskGroup`. -/
theorem mem_msidhMaskGroup_iff {N : ℕ} (x : (ZMod N)ˣ) :
    x ∈ msidhMaskGroup N ↔ x ^ 2 = 1 :=
  Iff.rfl

/-- **M-SIDH masked Weil pairing verification** (`main.tex:205, 220`): over a separably closed
field in which `B` is invertible, masking the image of a `B`-torsion pair `(P, Q)` under an
isogeny `φ : E → E_A` by `α ∈ μ₂(B)` leaves the Weil pairing equal to `e_B(P, Q)^{deg φ}`
(written additively in `Additive (rootsOfUnity B F)`). -/
theorem msidh_weilPairing_masked {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
    {E E_A : WeierstrassCurve F} [E.IsElliptic] [E_A.IsElliptic]
    (φ : Isogeny E.toAffine E_A.toAffine) (B : ℕ) [NeZero B] (hB : (B : F) ≠ 0)
    (α : msidhMaskGroup B)
    (P Q : AddSubgroup.torsionBy E.toAffine.Point (B : ℤ)) :
    let P' : AddSubgroup.torsionBy E_A.toAffine.Point (B : ℤ) :=
      ⟨(Hom.ofIsogeny φ).pointMap P.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← Hom.pointMap_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp P.2, Hom.pointMap_zero]⟩
    let Q' : AddSubgroup.torsionBy E_A.toAffine.Point (B : ℤ) :=
      ⟨(Hom.ofIsogeny φ).pointMap Q.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← Hom.pointMap_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp Q.2, Hom.pointMap_zero]⟩
    weilPairing E_A B hB ((α.1 : ZMod B) • P') ((α.1 : ZMod B) • Q') =
      φ.degree • weilPairing E B hB P Q := by
  intro P' Q'
  rw [weilPairing_zmod_smul_left, weilPairing_zmod_smul_right, smul_smul, ← sq]
  have hsq : ((α.1 : ZMod B) ^ 2) = 1 := by
    have h := congrArg Units.val α.2
    simpa [Units.val_pow_eq_pow_val] using h
  rw [hsq, one_smul]
  exact weilPairing_eq_degree_nsmul_weilPairing B hB φ (S := P) (T := Q) (S' := P') (T' := Q')
    rfl rfl

/-- Counterexample witness for the exponent typo in `main.tex:220`: Bob's check there is written
`e_B(R_B, S_B) = e_B(P_B, Q_B)^B`, whereas `e_B(P_B, Q_B)^B = 1` identically in `μ_B` (written `0`
additively), so whenever `A = deg φ_A` is coprime to `B > 1` and `(P_B, Q_B)` has nontrivial
`B`-Weil pairing, `e_B(R_B, S_B) = e_B(P_B, Q_B)^A ≠ e_B(P_B, Q_B)^B`. -/
theorem msidh_bob_exponent_counterexample {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
    {E E_A : WeierstrassCurve F} [E.IsElliptic] [E_A.IsElliptic]
    (φ : Isogeny E.toAffine E_A.toAffine) (B : ℕ) [NeZero B] (hB : (B : F) ≠ 0)
    (α : msidhMaskGroup B)
    (P Q : AddSubgroup.torsionBy E.toAffine.Point (B : ℤ))
    (hcop : Nat.Coprime φ.degree B) (hne : weilPairing E B hB P Q ≠ 0) :
    let P' : AddSubgroup.torsionBy E_A.toAffine.Point (B : ℤ) :=
      ⟨(Hom.ofIsogeny φ).pointMap P.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← Hom.pointMap_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp P.2, Hom.pointMap_zero]⟩
    let Q' : AddSubgroup.torsionBy E_A.toAffine.Point (B : ℤ) :=
      ⟨(Hom.ofIsogeny φ).pointMap Q.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← Hom.pointMap_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp Q.2, Hom.pointMap_zero]⟩
    weilPairing E_A B hB ((α.1 : ZMod B) • P') ((α.1 : ZMod B) • Q') ≠
      B • weilPairing E B hB P Q := by
  intro P' Q' heq
  rw [msidh_weilPairing_masked φ B hB α P Q] at heq
  have hBzero : B • weilPairing E B hB P Q = 0 := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change ((Additive.toMul (weilPairing E B hB P Q)) ^ B : Fˣ) = 1
    exact (Additive.toMul (weilPairing E B hB P Q)).2
  rw [hBzero] at heq
  have hBez : (1 : ℤ) = (φ.degree : ℤ) * Nat.gcdA φ.degree B + (B : ℤ) * Nat.gcdB φ.degree B := by
    have h := Nat.gcd_eq_gcd_ab φ.degree B
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have h1 : (1 : ℤ) • weilPairing E B hB P Q = 0 := by
    rw [hBez, add_smul, mul_comm (φ.degree : ℤ), mul_smul,
      mul_comm (B : ℤ), mul_smul, natCast_zsmul, heq, natCast_zsmul, hBzero,
      smul_zero, smul_zero, add_zero]
  exact hne (by simpa using h1)

end MSIDH

/-! ### Section 2.3: Artificial Orientations (`main.tex:222-238`) -/

section ArtificialOrientation

/-- An **artificial `A`-orientation** on an elliptic curve `E` (`main.tex:226`): a pair of cyclic
subgroups `(G₁, G₂)` of `E[A]` each of order `A` with trivial intersection `G₁ ∩ G₂ = {0}`. -/
@[ext]
structure ArtificialOrientation {F : Type*} [Field F] [DecidableEq F]
    (E : WeierstrassCurve F) (A : ℕ) where
  /-- First cyclic subgroup `G₁ ≤ E[A]`. -/
  G₁ : AddSubgroup E.toAffine.Point
  /-- Second cyclic subgroup `G₂ ≤ E[A]`. -/
  G₂ : AddSubgroup E.toAffine.Point
  /-- `G₁` is contained in `E[A]`. -/
  G₁_le_torsion : G₁ ≤ AddSubgroup.torsionBy E.toAffine.Point (A : ℤ)
  /-- `G₂` is contained in `E[A]`. -/
  G₂_le_torsion : G₂ ≤ AddSubgroup.torsionBy E.toAffine.Point (A : ℤ)
  /-- `G₁` is cyclic. -/
  G₁_cyclic : IsAddCyclic G₁
  /-- `G₂` is cyclic. -/
  G₂_cyclic : IsAddCyclic G₂
  /-- `G₁` has order `A`. -/
  card_G₁ : Nat.card G₁ = A
  /-- `G₂` has order `A`. -/
  card_G₂ : Nat.card G₂ = A
  /-- `G₁` and `G₂` intersect trivially. -/
  disjoint : G₁ ⊓ G₂ = ⊥

/-- For any subgroups `H₁ ≤ G₁` and `H₂ ≤ G₂` of an artificial `A`-orientation, their
direct-sum kernel `H₁ ⊔ H₂` has cardinality `#H₁ * #H₂` (`main.tex:226`). -/
theorem ArtificialOrientation.card_sup_eq_mul {F : Type*} [Field F] [DecidableEq F]
    {E : WeierstrassCurve F} {A : ℕ} (O : ArtificialOrientation E A)
    {H₁ H₂ : AddSubgroup E.toAffine.Point}
    (h₁ : H₁ ≤ O.G₁) (h₂ : H₂ ≤ O.G₂) :
    Nat.card (H₁ ⊔ H₂ : AddSubgroup E.toAffine.Point) = Nat.card H₁ * Nat.card H₂ := by
  have hdisj : H₁ ⊓ H₂ = ⊥ :=
    le_bot_iff.mp ((inf_le_inf h₁ h₂).trans O.disjoint.le)
  exact card_sup_of_disjoint hdisj

end ArtificialOrientation

/-! ### Sections 3 & 4.1: Starting Curve `E₀ : y² = x³ + x` and POKEx Prime (`main.tex:247, 576`) -/

section StartingCurve

/-- The POKÉ / POKEx starting elliptic curve `E₀ : y² = x³ + x` (`main.tex:247`, `578`). -/
def pokeStartingCurve (F : Type*) [Field F] : WeierstrassCurve F :=
  ⟨0, 0, 0, 1, 0⟩

/-- Base-changing `E₀ : y² = x³ + x` along any field extension yields `E₀` over the extension. -/
@[simp]
theorem pokeStartingCurve_baseChange (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (pokeStartingCurve K).baseChange L = pokeStartingCurve L := by
  ext <;> simp [pokeStartingCurve]

/-- `E₀ : y² = x³ + x` has discriminant `-64`. -/
@[simp]
theorem pokeStartingCurve_Δ (F : Type*) [Field F] :
    (pokeStartingCurve F).Δ = -64 := by
  simp [pokeStartingCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `E₀ : y² = x³ + x` is an elliptic curve over every field of characteristic `≠ 2`. -/
theorem pokeStartingCurve_isElliptic (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    (pokeStartingCurve F).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, pokeStartingCurve_Δ]
  have h64 : (-64 : F) = -(2 : F) ^ 6 := by norm_num
  rw [h64]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero 6 h2))

/-- `E₀ : y² = x³ + x` has `j`-invariant `1728` (`main.tex:247`, `578`). -/
theorem pokeStartingCurve_j (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    let _ : (pokeStartingCurve F).IsElliptic := pokeStartingCurve_isElliptic F h2
    (pokeStartingCurve F).j = 1728 := by
  let : (pokeStartingCurve F).IsElliptic := pokeStartingCurve_isElliptic F h2
  rw [WeierstrassCurve.j_eq_1728_iff]
  simp [pokeStartingCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]

/-- **Supersingularity of `E₀ : y² = x³ + x`** (`main.tex:247`, `578`): in every field `F` of
prime characteristic `p ≡ 3 (mod 4)`, the starting curve `E₀ : y² = x³ + x` is supersingular.
We prove `#E₀(𝔽_p) = p + 1 ≡ 1 (mod p)` by pairing `x` with `-x` (since `-1` is a non-square mod
`p`, `c(x) + c(-x) = 2` for every `x ∈ 𝔽_p`), apply the trace criterion
`WeierstrassCurve.isSupersingular_iff_card_point_modEq_one`, and base-change to `F`. -/
theorem pokeStartingCurve_isSupersingular (F : Type*) [Field F] {p : ℕ}
    [CharP F p] (hp_prime : p.Prime) (hp4 : p % 4 = 3) :
    let _ : (pokeStartingCurve F).IsElliptic :=
      pokeStartingCurve_isElliptic F (by
        intro h2
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        omega)
    (pokeStartingCurve F).IsSupersingular p := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have : ExpChar (ZMod p) p := ExpChar.prime hp_prime
  have h2_zmod : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h2_F : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let : (pokeStartingCurve F).IsElliptic := pokeStartingCurve_isElliptic F h2_F
  let : (pokeStartingCurve (ZMod p)).IsElliptic := pokeStartingCurve_isElliptic (ZMod p) h2_zmod
  have hnsq_neg1 : ¬IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hleg_neg1 : legendreSym p (-1 : ℤ) = -1 := by
    rw [legendreSym.at_neg_one (by omega : p ≠ 2), ZMod.χ₄_nat_three_mod_four hp4]
  -- Count affine solutions of `y² = x³ + x` over `ZMod p` by fiber `c x = #{y | y² = x³ + x}`.
  let c : ZMod p → ℕ := fun x =>
    (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + x).card
  have hpair (x : ZMod p) : c x + c (-x) = 2 := by
    by_cases hx : x = 0
    · subst hx
      have h0 : Finset.univ.filter (fun y : ZMod p => y ^ 2 = (0 : ZMod p) ^ 3 + 0) = {0} := by
        ext y
        simp
      simp only [c, neg_zero, h0, Finset.card_singleton]
    · set a : ZMod p := x ^ 3 + x
      have ha : a ≠ 0 := by
        intro ha0
        apply hnsq_neg1
        refine ⟨x, ?_⟩
        have hmul : x * (x ^ 2 + 1) = 0 := by
          calc x * (x ^ 2 + 1) = x ^ 3 + x := by ring
            _ = 0 := ha0
        rcases mul_eq_zero.mp hmul with hx0 | hx1
        · exact absurd hx0 hx
        · linear_combination -hx1
      have hneg : (-x) ^ 3 + (-x) = -a := by simp only [a]; ring
      have hcard_of_sq {b : ZMod p} (hb : b ≠ 0) (hsq : IsSquare b) :
          (Finset.univ.filter fun y : ZMod p => y ^ 2 = b).card = 2 := by
        rcases hsq with ⟨r, hr⟩
        have hr_ne : r ≠ 0 := by
          intro hr0; rw [hr0, mul_zero] at hr; exact hb hr
        have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = b) = {r, -r} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hfilt, Finset.card_pair]
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
        exact mul_ne_zero h2_zmod hr_ne h2r
      have hcard_of_not_sq {b : ZMod p} (hnsq : ¬IsSquare b) :
          (Finset.univ.filter fun y : ZMod p => y ^ 2 = b).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hnsq ⟨y, by rw [← sq, hy]⟩
      by_cases hsq : IsSquare a
      · have hnsq_neg : ¬IsSquare (-a) := by
          rintro ⟨v, hv⟩
          rcases hsq with ⟨u, hu⟩
          have hu_ne : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact ha hu
          apply hnsq_neg1
          refine ⟨v / u, ?_⟩
          field_simp [hu_ne]
          rw [sq, sq, ← hv, ← hu]
        have hc1 : c x = 2 := hcard_of_sq ha hsq
        have hc2 : c (-x) = 0 := by simpa [c, hneg] using hcard_of_not_sq hnsq_neg
        omega
      · have hsq_neg : IsSquare (-a) := by
          have ha_int : ((a.val : ℤ) : ZMod p) = a := by simp
          have hleg_a : legendreSym p (a.val : ℤ) = -1 := by
            rw [legendreSym.eq_neg_one_iff]
            simpa [ha_int] using hsq
          have hleg_neg : legendreSym p (-(a.val : ℤ)) = 1 := by
            rw [show -(a.val : ℤ) = (-1 : ℤ) * (a.val : ℤ) by ring,
              legendreSym.mul, hleg_neg1, hleg_a]
            norm_num
          have hsq_z := (legendreSym.eq_one_iff p (by
            intro h0
            have : ((-a : ZMod p)) = 0 := by simpa [ha_int] using h0
            exact ha (neg_eq_zero.mp this))).mp hleg_neg
          simpa [ha_int] using hsq_z
        have hc1 : c x = 0 := hcard_of_not_sq hsq
        have hc2 : c (-x) = 2 := by simpa [c, hneg] using hcard_of_sq (neg_ne_zero.mpr ha) hsq_neg
        omega
  have hsum_c : ∑ x : ZMod p, c x = p := by
    have hneg_sum : ∑ x : ZMod p, c (-x) = ∑ x : ZMod p, c x :=
      Equiv.sum_comp (Equiv.neg (ZMod p)) c
    have h2sum : 2 * ∑ x : ZMod p, c x = 2 * p := by
      calc 2 * ∑ x : ZMod p, c x
          = (∑ x : ZMod p, c x) + (∑ x : ZMod p, c (-x)) := by rw [two_mul, hneg_sum]
        _ = ∑ x : ZMod p, (c x + c (-x)) := (Finset.sum_add_distrib).symm
        _ = ∑ _x : ZMod p, 2 := Finset.sum_congr rfl fun x _ => hpair x
        _ = 2 * p := by simp [mul_comm]
    omega
  have haff_card :
      Nat.card { q : ZMod p × ZMod p // (pokeStartingCurve (ZMod p)).toAffine.Equation q.1 q.2 } =
        p := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt_eq :
        Finset.univ.filter (fun q : ZMod p × ZMod p =>
            (pokeStartingCurve (ZMod p)).toAffine.Equation q.1 q.2) =
          (Finset.univ.sigma (fun x : ZMod p =>
            Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + x)).map
            ⟨fun s => (s.1, s.2), fun a b h => by
              cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
        pokeStartingCurve, WeierstrassCurve.Affine.equation_iff]
      constructor
      · intro h
        refine ⟨⟨x, y⟩, ?_, rfl⟩
        simpa using h
      · rintro ⟨⟨a, b⟩, h, hab⟩
        cases hab
        simpa using h
    rw [hfilt_eq, Finset.card_map, Finset.card_sigma]
    exact hsum_c
  have hpt_card : Nat.card (pokeStartingCurve (ZMod p)).toAffine.Point = p + 1 := by
    rw [← WeierstrassCurve.pointCount_eq_card_point, WeierstrassCurve.pointCount_def, haff_card]
  have hss_zmod : (pokeStartingCurve (ZMod p)).IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_card_point_modEq_one, hpt_card]
    simp [Nat.ModEq]
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have hW_base_F : (pokeStartingCurve (ZMod p)).baseChange F = pokeStartingCurve F := by
    ext <;> simp [pokeStartingCurve]
  dsimp only
  rwa [← hW_base_F, WeierstrassCurve.isSupersingular_baseChange_iff]

/-- The 431-bit POKEx prime `p = 2¹²⁹ · 3¹⁶⁴ · 5¹⁸ - 1` (`main.tex:576`). -/
def pokexPrime : ℕ :=
  2 ^ 129 * 3 ^ 164 * 5 ^ 18 - 1

/-- `pokexPrime` is a 431-bit integer: `2⁴³⁰ ≤ pokexPrime < 2⁴³¹` (`main.tex:574-576`). -/
theorem pokexPrime_bitLength : 2 ^ 430 ≤ pokexPrime ∧ pokexPrime < 2 ^ 431 := by
  unfold pokexPrime
  have hlo1 : 2 ^ 198 < 3 ^ 125 := by norm_num
  have hlo2 : 2 ^ 103 < 3 ^ 39 * 5 ^ 18 := by norm_num
  have hlo : 2 ^ 301 < 3 ^ 164 * 5 ^ 18 := by
    calc 2 ^ 301 = 2 ^ 198 * 2 ^ 103 := by rw [← pow_add]
      _ < 3 ^ 125 * (3 ^ 39 * 5 ^ 18) := Nat.mul_lt_mul'' hlo1 hlo2
      _ = 3 ^ 164 * 5 ^ 18 := by rw [← mul_assoc, ← pow_add]
  have hhi1 : 3 ^ 82 < 2 ^ 130 := by norm_num
  have hhi2 : 5 ^ 18 < 2 ^ 42 := by norm_num
  have hhi : 3 ^ 164 * 5 ^ 18 < 2 ^ 302 := by
    have hhi1sq : 3 ^ 164 < 2 ^ 260 := by
      calc 3 ^ 164 = (3 ^ 82) ^ 2 := by rw [← pow_mul]
        _ < (2 ^ 130) ^ 2 := Nat.pow_lt_pow_left hhi1 (by norm_num)
        _ = 2 ^ 260 := by rw [← pow_mul]
    calc 3 ^ 164 * 5 ^ 18 < 2 ^ 260 * 2 ^ 42 := Nat.mul_lt_mul'' hhi1sq hhi2
      _ = 2 ^ 302 := by rw [← pow_add]
  constructor
  · have : 2 ^ 430 < 2 ^ 129 * (3 ^ 164 * 5 ^ 18) := by
      calc 2 ^ 430 = 2 ^ 129 * 2 ^ 301 := by rw [← pow_add]
        _ < 2 ^ 129 * (3 ^ 164 * 5 ^ 18) := Nat.mul_lt_mul_of_pos_left hlo (by positivity)
    rw [mul_assoc]
    omega
  · have : 2 ^ 129 * (3 ^ 164 * 5 ^ 18) < 2 ^ 431 := by
      calc 2 ^ 129 * (3 ^ 164 * 5 ^ 18) < 2 ^ 129 * 2 ^ 302 :=
            Nat.mul_lt_mul_of_pos_left hhi (by positivity)
        _ = 2 ^ 431 := by rw [← pow_add]
    rw [mul_assoc]
    omega

/-- `pokexPrime ≡ 3 (mod 4)`, so `E₀ : y² = x³ + x` is supersingular over `𝔽_{p²}` whenever
`pokexPrime` is prime (`main.tex:576-578`). -/
theorem pokexPrime_mod_four : pokexPrime % 4 = 3 := by
  unfold pokexPrime
  have h4 : 4 ∣ 2 ^ 129 * 3 ^ 164 * 5 ^ 18 := by
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
    exact ⟨2 ^ 127, by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]⟩
  have hpos : 4 ≤ 2 ^ 129 * 3 ^ 164 * 5 ^ 18 :=
    Nat.le_of_dvd (by positivity) h4
  obtain ⟨k, hk⟩ := h4
  rw [hk]
  omega

end StartingCurve

end Papers.arxiv_2608_06826
