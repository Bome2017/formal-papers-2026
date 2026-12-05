module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarik Anowar, Ripan Saha, Sayan Thokdar,
   "Nilpotency and Engel-Type Theorems for Lie Affgebras", arXiv:2608.15190,
   https://arxiv.org/abs/2608.15190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Engel
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_15190.AffineNilpotency
public import Papers.arxiv_2608_15190.IdeafsAndCenter

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Affine Engel-Type Theorems, Quotient Obstructions, and Counterexamples

Formalization of Section 7 and Problem 7.1 of T. Anowar, R. Saha, and S. Thokdar,
*Affine Nilpotency and Engel's Theorem for Lie Affgebras* (`arXiv:2608.15190`):
- **Forward implication & Heisenberg example**: affine nilpotency implies every element is affinely
  ad-nilpotent (`isAffinelyAdNilpotent_of_isAffinelyNilpotent`), verified explicitly on
  `TauCeti.heisenberg K`.
- **Dimension invariance**: tangent fibre rank equals `affDim K V` independently of basepoint, and
  `Affgebra.tangentLieEquiv` identifies tangent Lie algebras at distinct basepoints.
- **Quotient absorbing set & Erratum 3**: `quotMk_mem_absorbingSet` and
  `absorbingSet_subset_lowerAffineSeries`, plus a Heisenberg counterexample disproving the converse
  `quotMk x ∈ absorbingSet (P / Z) → x ∈ absorbingSet P`
  (`erratum_quotMk_absorbingSet_iff_counterexample`).
- **Quotient reduction & Erratum 4**: surjective projection of the lower affine series
  (`map_lowerAffineSeries_hom`), counterexamples showing `a / Z(a)` affinely nilpotent does not
  imply `a` affinely nilpotent under `κ = 2 • lam`, `[x, lam y] = 0`, `ad s = 0`, the rigidity
  result `model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero` forcing `lam = 0`, and
  the sharp repaired quotient lemma `model_zero_zero_isAffinelyNilpotent_of_center_quotient`.
- **Common fixed-direction vector & Erratum 5**: counterexample to arbitrary subsets of affinely
  nilpotent maps (`erratum_subset_affNilpotent_common_vector_counterexample`) and sharp Engel repair
  when linear parts lie in a nilpotent-element Lie subalgebra
  (`exists_ne_zero_fixed_of_lieSubalgebra_nilpotent`).
- **Affine Engel theorems, Problem 7.1 counterexample & Erratum 6**: negative answer to Problem
  7.1 and the compiled Theorem 7.7 (`erratum_engel_kappa_two_lam_counterexample`),
  sharp repaired affine Engel equivalences (`model_engel_iff_of_kappa_eq_two_lam`,
  `model_zero_zero_engel_iff`, `affgebra_engel_of_reconstruct`), and a joint non-vacuity witness on
  `TauCeti.heisenberg ℝ` (`heisenberg_joint_engel_witness`).

All declarations rely only on standard Lean axioms.

## Source correspondence

`Affine_version_of_Engel_theorem_14-08-26.tex`:
- Section 7 (Def. 7.1, Prop. 7.1, Example 7.2):
  `isAffinelyMapNilpotentAt_affAd_of_isAffinelyNilpotentAt`,
  `isAffinelyAdNilpotent_of_isAffinelyNilpotent`, `heisenberg_zero_zero_isAffinelyAdNilpotent`.
- Section 7 (Def. 7.2 and Remark 7.1 on `affDim`): `tangentLieEquiv_finrank_eq`.
- Section 7 (Prop. 7.3 `\label{1}` & Prop. 7.4 `\label{2}`): `quotMk_mem_absorbingSet`,
  `quotMk_mem_absorbingSet_iff_of_direction_eq_bot`, `absorbingSet_subset_lowerAffineSeries`.
- Section 7 (Lemma 7.5 `\label{lemma 9.2}`): `map_lowerAffineSeries_hom`,
  `model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero`,
  `model_zero_zero_isAffinelyNilpotent_of_center_quotient`.
- Section 7 (Lemma 7.6 `\label{lemma 9.3}`): `exists_ne_zero_fixed_of_lieSubalgebra_nilpotent`.
- Section 7 (Theorem 7.7 & Problem 7.1): `model_engel_iff_of_kappa_eq_two_lam`,
  `model_zero_zero_engel_iff`, `affgebra_engel_of_reconstruct`,
  `heisenberg_joint_engel_witness`.

## Formalization Notes

Four compiled-source discrepancies in Section 7 and Problem 7.1 are formalized with genuine
counterexamples and sharp repairs (see `README.md#formalization-notes`):
- Erratum 3 (`erratum_quotMk_absorbingSet_iff_counterexample`),
- Erratum 4 (`erratum_center_quotient_nilpotent_counterexample`,
  `erratum_proper_center_quotient_nilpotent_counterexample`),
- Erratum 5 (`erratum_subset_affNilpotent_common_vector_counterexample`),
- Erratum 6 (`erratum_engel_kappa_two_lam_counterexample`).
-/

public section

namespace Papers.arxiv_2608_15190

open LieAlgebra
open scoped Affine

/-! ### Section 1: Affine Nilpotency Implies Affine Ad-Nilpotency -/

section NilpotentToAdNilpotent

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

private theorem affAd_iterate_mem_lowerAffineSeries (a x : P) (m : ℕ) :
    (affAd K P a)^[m] x ∈ lowerAffineSeries K P m := by
  induction m with
  | zero => simp [lowerAffineSeries_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', affAd_apply_apply]
    exact ibracket_mem_lowerAffineSeries_succ K a ih

/-- If a Lie affgebra `P` is affinely nilpotent of index `n`, then for every `a : P`,
`affAd K P a` is affinely nilpotent of index `n`. -/
theorem isAffinelyMapNilpotentAt_affAd_of_isAffinelyNilpotentAt {n : ℕ}
    (h : IsAffinelyNilpotentAt K P n) (a : P) :
    IsAffinelyMapNilpotentAt (affAd K P a) n := by
  obtain ⟨e, he⟩ := lowerAffineSeries_nonempty K (P := P) n
  have he_abs : e ∈ absorbingSet K (P := P) := by
    rw [← (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet K).mp h]
    exact he
  refine (isAffinelyMapNilpotentAt_def (affAd K P a) n).mpr ⟨e, fun k x ↦ ?_⟩
  have hmem : (affAd K P a)^[n + k] x ∈ lowerAffineSeries K P (n + k) :=
    affAd_iterate_mem_lowerAffineSeries K a x (n + k)
  have hmem_abs : (affAd K P a)^[n + k] x ∈ absorbingSet K (P := P) := by
    rw [← (isAffinelyNilpotentAt_def K n).mp h k]
    exact hmem
  exact absorbingSet_subsingleton K hmem_abs he_abs

/-- If a Lie affgebra `P` is affinely nilpotent, then every element of `P` is affinely
ad-nilpotent. -/
theorem isAffinelyAdNilpotent_of_isAffinelyNilpotent (h : IsAffinelyNilpotent K P) (a : P) :
    isAffinelyAdNilpotent (K := K) a := by
  obtain ⟨n, hn⟩ := (isAffinelyNilpotent_def K).mp h
  exact (isAffinelyAdNilpotent_def a).mpr
    ((isAffinelyMapNilpotent_def _).mpr
      ⟨n, isAffinelyMapNilpotentAt_affAd_of_isAffinelyNilpotentAt K hn a⟩)

/-- Basepoint-change tangent Lie isomorphism preserves `Module.finrank` and matches
`affDim K V`. -/
theorem tangentLieEquiv_finrank_eq (o₁ o₂ : P) :
    Module.finrank K (Affgebra.TangentFibre K P o₁) =
      Module.finrank K (Affgebra.TangentFibre K P o₂) ∧
      Module.finrank K (Affgebra.TangentFibre K P o₁) = affDim K V :=
  ⟨(Affgebra.tangentLieEquiv (K := K) o₁ o₂).toLinearEquiv.finrank_eq,
    finrank_tangentFibre_eq K o₁⟩

end NilpotentToAdNilpotent

section HeisenbergAdNilpotent

variable (K : Type*) [CommRing K]

/-- In `Model K (TauCeti.heisenberg K) 0 0 _ s` with `ad s = 0`, every element is affinely
ad-nilpotent of index `2`. -/
theorem heisenberg_zero_zero_isAffinelyAdNilpotent {s : TauCeti.heisenberg K}
    (hs : ∀ x : TauCeti.heisenberg K, ⁅x, s⁆ = 0)
    (a : Affgebra.Model K (TauCeti.heisenberg K) 0 0 (zero_zero_isGenDerivPair K) s) :
    IsAffinelyMapNilpotentAt
        (affAd K (Affgebra.Model K (TauCeti.heisenberg K) 0 0 (zero_zero_isGenDerivPair K) s) a)
        2 ∧
      isAffinelyAdNilpotent (K := K) a := by
  have hn2 := isAffinelyMapNilpotentAt_affAd_of_isAffinelyNilpotentAt K
    (heisenberg_zero_zero_isAffinelyNilpotentAt_two K hs) a
  exact ⟨hn2, (isAffinelyAdNilpotent_def a).mpr ((isAffinelyMapNilpotent_def _).mpr ⟨2, hn2⟩)⟩

end HeisenbergAdNilpotent

/-! ### Section 2: Absorbing Set in Quotients and Lower Affine Series (Erratum 3) -/

section AbsorbingAndQuotients

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- The absorbing set `absorbingSet K` is contained in `lowerAffineSeries K P n` for every
`n : ℕ`. -/
theorem absorbingSet_subset_lowerAffineSeries (n : ℕ) :
    absorbingSet K (P := P) ⊆ (lowerAffineSeries K P n : Set P) := by
  intro x hx
  induction n with
  | zero =>
    rw [lowerAffineSeries_zero]
    trivial
  | succ n ih =>
    have hxx : Affgebra.ibracket (K := K) x x = x := ((mem_absorbingSet_iff K).mp hx x).1
    rw [← hxx]
    exact ibracket_mem_lowerAffineSeries_succ K x ih

/-- If `x ∈ absorbingSet K`, then its quotient image `quotMk K B hB x` lies in the absorbing
set of `quotientAffgebra K hB hi`. -/
theorem quotMk_mem_absorbingSet {B : AffineSubspace K P} (hB : (B : Set P).Nonempty)
    (hi : IsIdeaf K B) {x : P} (hx : x ∈ absorbingSet K (P := P)) :
    @Membership.mem (IdeafQuotient K B hB) (Set (IdeafQuotient K B hB)) _
      (@absorbingSet K (V ⧸ B.direction) (IdeafQuotient K B hB) _ _ _ _
        (quotientAffgebra K hB hi))
      (quotMk K B hB x) := by
  let _ := quotientAffgebra K hB hi
  rw [mem_absorbingSet_iff]
  intro q
  obtain ⟨y, rfl⟩ := quotMk_surjective K B hB q
  have hxy := (mem_absorbingSet_iff K).mp hx y
  rw [quotMk_ibracket, quotMk_ibracket, hxy.1, hxy.2]
  exact ⟨rfl, rfl⟩

/-- Equivalence characterizing membership of `quotMk K B hB x` in the quotient absorbing set when
`B.direction = ⊥` (so `quotMk` is injective). -/
theorem quotMk_mem_absorbingSet_iff_of_direction_eq_bot {B : AffineSubspace K P}
    (hB : (B : Set P).Nonempty) (hi : IsIdeaf K B) (hdir : B.direction = ⊥) (x : P) :
    @Membership.mem (IdeafQuotient K B hB) (Set (IdeafQuotient K B hB)) _
      (@absorbingSet K (V ⧸ B.direction) (IdeafQuotient K B hB) _ _ _ _
        (quotientAffgebra K hB hi))
      (quotMk K B hB x) ↔ x ∈ absorbingSet K (P := P) := by
  constructor
  · intro hq
    let _ := quotientAffgebra K hB hi
    rw [mem_absorbingSet_iff] at hq ⊢
    intro y
    obtain ⟨h1, h2⟩ := hq (quotMk K B hB y)
    rw [quotMk_ibracket, quotMk_eq_iff_vsub_mem, hdir, Submodule.mem_bot, vsub_eq_zero_iff_eq]
      at h1
    rw [quotMk_ibracket, quotMk_eq_iff_vsub_mem, hdir, Submodule.mem_bot, vsub_eq_zero_iff_eq]
      at h2
    exact ⟨h1, h2⟩
  · exact quotMk_mem_absorbingSet K hB hi

/-- A surjective homomorphism of Lie affgebras maps `lowerAffineSeries K P m` onto
`lowerAffineSeries K P' m`. -/
theorem map_lowerAffineSeries_hom {V' P' : Type*} [AddCommGroup V'] [Module K V']
    [AffineSpace V' P'] [Affgebra K P'] (φ : Affgebra.Hom K P P')
    (hsurj : Function.Surjective φ) (m : ℕ) :
    (lowerAffineSeries K P m).map φ.toAffineMap = lowerAffineSeries K P' m := by
  induction m with
  | zero =>
    rw [lowerAffineSeries_zero, lowerAffineSeries_zero]
    exact AffineSubspace.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, trivial, rfl⟩⟩
  | succ m ih =>
    rw [lowerAffineSeries_succ, lowerAffineSeries_succ, AffineSubspace.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨a, b, hb, rfl⟩, rfl⟩
      refine ⟨φ a, φ b, ?_, (φ.map_ibracket a b).symm ▸ rfl⟩
      rw [← ih]
      exact AffineSubspace.mem_map.mpr ⟨b, hb, rfl⟩
    · rintro ⟨a', b', hb', rfl⟩
      obtain ⟨a, rfl⟩ := hsurj a'
      rw [← ih] at hb'
      obtain ⟨b, hb, rfl⟩ := AffineSubspace.mem_map.mp hb'
      refine ⟨Affgebra.ibracket (K := K) a b, ⟨a, b, hb, rfl⟩, ?_⟩
      change φ (Affgebra.ibracket (K := K) a b) = Affgebra.ibracket (K := K) (φ a) (φ b)
      exact φ.map_ibracket a b

end AbsorbingAndQuotients

section Erratum3AndModelCenter

private theorem two_smul_cancel_zero {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (h2 : IsUnit (2 : K)) {v : M} (hv : (2 : K) • v = 0) : v = 0 := by
  obtain ⟨u, hu⟩ := h2
  have hu' : (u : K) • v = 0 := by rwa [hu]
  have h := congrArg (fun x : M ↦ ((u⁻¹ : Kˣ) : K) • x) hu'
  simpa [← mul_smul] using h

/-- For `Model K g 0 0 hpair s` with `IsUnit (2 : K)`, membership in `centerSubspace K` coincides
with membership in `LieAlgebra.center K g`. -/
theorem mem_model_zero_zero_centerSubspace_iff_mem_center
    {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] (h2 : IsUnit (2 : K))
    {hpair : Affgebra.IsGenDerivPair K (0 : g →ₗ[K] g) 0} {s b : g} :
    (Affgebra.Model.ofVal b : Affgebra.Model K g 0 0 hpair s) ∈ centerSubspace K ↔
      b ∈ LieAlgebra.center K g := by
  rw [mem_centerSubspace_iff, LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h a
    have ha := congrArg Affgebra.Model.val (h (Affgebra.Model.ofVal a))
    rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply] at ha
    simp only [LinearMap.zero_apply, add_zero] at ha
    have h2ab : (2 : K) • ⁅a, b⁆ = 0 := by
      rw [two_smul]
      calc ⁅a, b⁆ + ⁅a, b⁆ = (⁅a, b⁆ + s) - (⁅b, a⁆ + s) := by
            rw [← lie_skew b a]; abel
        _ = 0 := sub_eq_zero.mpr ha
    exact two_smul_cancel_zero h2 h2ab
  · intro h p
    apply Affgebra.Model.ext
    rw [← Affgebra.Model.ofVal_val p, Affgebra.Model.ibracket_apply,
      Affgebra.Model.ibracket_apply]
    have hpb : ⁅Affgebra.Model.val p, b⁆ = 0 := h _
    have hbp : ⁅b, Affgebra.Model.val p⁆ = 0 := by
      rw [← lie_skew b (Affgebra.Model.val p), hpb, neg_zero]
    simp only [hpb, hbp, LinearMap.zero_apply, zero_add]

/-- For `Model K g 0 0 hpair s` with `IsUnit (2 : K)`, `centerSubspace K` equals the subspace
`0 + LieAlgebra.center K g`. -/
theorem model_zero_zero_centerSubspace_eq_center
    {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] (h2 : IsUnit (2 : K))
    {hpair : Affgebra.IsGenDerivPair K (0 : g →ₗ[K] g) 0} {s : g} :
    centerSubspace K (P := Affgebra.Model K g 0 0 hpair s) =
      AffineSubspace.mk' (Affgebra.Model.ofVal (0 : g))
        (LieAlgebra.center K g).toSubmodule := by
  ext p
  rw [← Affgebra.Model.ofVal_val p, mem_model_zero_zero_centerSubspace_iff_mem_center h2,
    AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
    Affgebra.Model.val_ofVal, sub_zero]
  rfl

/-- For `Model K g 0 0 hpair s`, `centerSubspace K` is nonempty (contains `ofVal 0`). -/
theorem model_zero_zero_centerSubspace_nonempty
    {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]
    {hpair : Affgebra.IsGenDerivPair K (0 : g →ₗ[K] g) 0} {s : g} :
    (centerSubspace K (P := Affgebra.Model K g 0 0 hpair s) :
      Set (Affgebra.Model K g 0 0 hpair s)).Nonempty := by
  refine ⟨Affgebra.Model.ofVal 0, ?_⟩
  rw [SetLike.mem_coe, mem_centerSubspace_iff]
  intro p
  apply Affgebra.Model.ext
  rw [← Affgebra.Model.ofVal_val p, Affgebra.Model.ibracket_apply,
    Affgebra.Model.ibracket_apply]
  simp only [LinearMap.zero_apply, lie_zero, zero_lie, add_zero]

/-- For `Model K g 0 0 hpair s` with `IsUnit (2 : K)` and `ad s = 0`, `centerSubspace K` is a
two-sided ideaf. -/
theorem model_zero_zero_centerSubspace_isIdeaf
    {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] (h2 : IsUnit (2 : K))
    {hpair : Affgebra.IsGenDerivPair K (0 : g →ₗ[K] g) 0} {s : g}
    (hs : ∀ x : g, ⁅x, s⁆ = 0) :
    IsIdeaf K (centerSubspace K (P := Affgebra.Model K g 0 0 hpair s)) := by
  have hL : IsLeftIdeaf K (centerSubspace K (P := Affgebra.Model K g 0 0 hpair s)) := by
    rw [isLeftIdeaf_iff]
    intro c b hb
    rw [← Affgebra.Model.ofVal_val b, mem_model_zero_zero_centerSubspace_iff_mem_center h2] at hb
    rw [← Affgebra.Model.ofVal_val (Affgebra.ibracket (K := K) c b),
      mem_model_zero_zero_centerSubspace_iff_mem_center h2, LieModule.mem_maxTrivSubmodule]
    intro a
    rw [← Affgebra.Model.ofVal_val c, ← Affgebra.Model.ofVal_val b,
      Affgebra.Model.ibracket_apply]
    have hcb : ⁅Affgebra.Model.val c, Affgebra.Model.val b⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hb _
    simp only [hcb, LinearMap.zero_apply, zero_add, add_zero]
    exact hs a
  rw [isIdeaf_iff_left_right]
  refine ⟨hL, (isRightIdeaf_iff K).mpr fun c b hb ↦ ?_⟩
  rw [← (mem_centerSubspace_iff K).mp hb c]
  exact (isLeftIdeaf_iff K).mp hL c b hb

/-- Counterexample on `Model ℝ (TauCeti.heisenberg ℝ) 0 0 _ 0`: `Z := centerSubspace ℝ` is a
nonempty two-sided ideaf, and for `x = ofVal (heisenbergZ ℝ)` the quotient class `quotMk x` lies
in the absorbing set of the quotient affgebra while `x ∉ absorbingSet ℝ`. -/
theorem erratum_quotMk_absorbingSet_iff_counterexample :
    let hpair := isGenDerivPair_zero ℝ (TauCeti.heisenberg ℝ)
    let M := Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 0 hpair 0
    let Z : AffineSubspace ℝ M := centerSubspace ℝ (P := M)
    let hZ : (Z : Set M).Nonempty := model_zero_zero_centerSubspace_nonempty
    let hi : IsIdeaf ℝ Z := model_zero_zero_centerSubspace_isIdeaf
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) (fun _ ↦ lie_zero _)
    let x : M := Affgebra.Model.ofVal (TauCeti.heisenbergZ ℝ)
    @Membership.mem (IdeafQuotient ℝ Z hZ) (Set (IdeafQuotient ℝ Z hZ)) _
        (@absorbingSet ℝ (TauCeti.heisenberg ℝ ⧸ Z.direction) (IdeafQuotient ℝ Z hZ) _ _ _ _
          (quotientAffgebra ℝ hZ hi))
        (quotMk ℝ Z hZ x) ∧
      x ∉ absorbingSet ℝ (P := M) := by
  intro hpair M Z hZ hi x
  have h2 : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h0_abs : (Affgebra.Model.ofVal (0 : TauCeti.heisenberg ℝ) : M) ∈
      absorbingSet ℝ (P := M) := by
    rw [model_zero_zero_absorbingSet ℝ (fun _ ↦ lie_zero _)]
    exact Set.mem_singleton _
  have hq0 : @Membership.mem (IdeafQuotient ℝ Z hZ) (Set (IdeafQuotient ℝ Z hZ)) _
      (@absorbingSet ℝ (TauCeti.heisenberg ℝ ⧸ Z.direction) (IdeafQuotient ℝ Z hZ) _ _ _ _
        (quotientAffgebra ℝ hZ hi))
      (quotMk ℝ Z hZ (Affgebra.Model.ofVal 0)) :=
    quotMk_mem_absorbingSet ℝ hZ hi h0_abs
  have hx_eq : quotMk ℝ Z hZ x = quotMk ℝ Z hZ (Affgebra.Model.ofVal 0) := by
    rw [quotMk_eq_iff_vsub_mem]
    have hZx : x ∈ Z := by
      dsimp only [Z]
      rw [mem_model_zero_zero_centerSubspace_iff_mem_center h2, LieModule.mem_maxTrivSubmodule]
      intro A
      exact TauCeti.lie_heisenbergZ A
    have hZ0 : (Affgebra.Model.ofVal (0 : TauCeti.heisenberg ℝ) : M) ∈ Z := by
      dsimp only [Z]
      rw [mem_model_zero_zero_centerSubspace_iff_mem_center h2]
      exact LieSubmodule.zero_mem _
    exact Z.vsub_mem_direction hZx hZ0
  have hx_not : x ∉ absorbingSet ℝ (P := M) := by
    rw [model_zero_zero_absorbingSet ℝ (fun _ ↦ lie_zero _), Set.mem_singleton_iff]
    intro heq
    have hval := congrArg Affgebra.Model.val heq
    rw [Affgebra.Model.val_ofVal, Affgebra.Model.val_ofVal] at hval
    exact TauCeti.heisenbergZ_ne_zero hval
  exact ⟨hx_eq ▸ hq0, hx_not⟩

end Erratum3AndModelCenter

/-! ### Section 3: Quotient Reduction, Rigidity, and Erratum 4 -/

section QuotientReduction

/-- Structural rigidity for `κ = 2 • lam`: over any commutative ring `K` with `IsUnit (2 : K)`,
if `Model K g (2 • lam) lam hpair s` is affinely nilpotent, then necessarily `lam = 0` and
`ad s = 0` (so `κ = 0` as well). -/
theorem model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero
    {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] (h2 : IsUnit (2 : K))
    {lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K ((2 : K) • lam) lam} {s : g}
    (h : IsAffinelyNilpotent K (Affgebra.Model K g ((2 : K) • lam) lam hpair s)) :
    lam = 0 ∧ ∀ x : g, ⁅x, s⁆ = 0 := by
  obtain ⟨e_pt, he_pt⟩ := absorbingSet_nonempty_of_isAffinelyNilpotent K h
  let e : g := Affgebra.Model.val e_pt
  have he : (Affgebra.Model.ofVal e : Affgebra.Model K g ((2 : K) • lam) lam hpair s) ∈
      absorbingSet K := by simpa [e] using he_pt
  have heZ : e ∈ LieAlgebra.center K g := by
    rw [← mem_model_centerSubspace_iff_mem_center h2 (hpair := hpair) (s := s)]
    exact absorbingSet_subset_centerSubspace K he
  have he_eq : ∀ a : g, lam a + lam e + s = e := fun a ↦ by
    have hae := ((mem_absorbingSet_iff K).mp he (Affgebra.Model.ofVal a)).2
    have hval := congrArg Affgebra.Model.val hae
    rw [Affgebra.Model.ibracket_apply, Affgebra.Model.val_ofVal] at hval
    have hae0 : ⁅a, e⁆ = 0 := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp heZ a
    rw [hae0, zero_add] at hval
    simp only [two_smul, LinearMap.add_apply, map_sub] at hval
    calc lam a + lam e + s = (lam a + lam a) + (lam e - lam a) + s := by abel
      _ = e := hval
  have he0 : lam e + s = e := by simpa only [map_zero, zero_add] using he_eq 0
  have hlam : lam = 0 := by
    ext a
    have ha := he_eq a
    rw [← sub_eq_zero]
    calc lam a - 0 = (lam a + lam e + s) - (lam e + s) := by abel
      _ = e - e := by rw [ha, he0]
      _ = 0 := sub_self e
  refine ⟨hlam, fun x ↦ ?_⟩
  have hs_eq : s = e := by simpa [hlam] using he0
  rw [hs_eq]
  exact (LieModule.mem_maxTrivSubmodule _ _ _ _).mp heZ x

/-- In `Model K g 0 0 _ s` with `IsUnit (2 : K)` and `ad s = 0`, if the center quotient
`IdeafQuotient K Z hZ` is affinely nilpotent, then `Model K g 0 0 _ s` itself is affinely
nilpotent. -/
theorem model_zero_zero_isAffinelyNilpotent_of_center_quotient
    {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] (h2 : IsUnit (2 : K))
    {s : g} (hs : ∀ x : g, ⁅x, s⁆ = 0)
    (hi : IsIdeaf K
      (centerSubspace K
        (P := Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s)))
    (hne : (centerSubspace K
      (P := Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) :
      Set (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s)).Nonempty)
    (hq : @IsAffinelyNilpotent K (g ⧸ (centerSubspace K
        (P := Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s)).direction)
      (IdeafQuotient K (centerSubspace K
        (P := Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s)) hne) _ _ _ _
      (quotientAffgebra K hne hi)) :
    IsAffinelyNilpotent K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) := by
  let _ := quotientAffgebra K hne hi
  let M := Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s
  let Z := centerSubspace K (P := M)
  obtain ⟨n, hn⟩ := (isAffinelyNilpotent_def K).mp hq
  have hsub_q : (lowerAffineSeries K (IdeafQuotient K Z hne) n :
      Set (IdeafQuotient K Z hne)).Subsingleton := by
    rw [(isAffinelyNilpotentAt_iff_coe_eq_absorbingSet K).mp hn]
    exact absorbingSet_subsingleton K
  have hsurj : Function.Surjective (quotMkHom K hne hi) := fun q ↦ by
    obtain ⟨x, hx⟩ := quotMk_surjective K Z hne q
    exact ⟨x, (quotMkHom_apply K hne hi x).trans hx⟩
  have hmap : (lowerAffineSeries K M n).map (quotMkHom K hne hi).toAffineMap =
      lowerAffineSeries K (IdeafQuotient K Z hne) n :=
    map_lowerAffineSeries_hom K (quotMkHom K hne hi) hsurj n
  have hdir_Z : Z.direction = (LieAlgebra.center K g).toSubmodule := by
    have hZeq : Z =
        AffineSubspace.mk' (Affgebra.Model.ofVal (0 : g)) (LieAlgebra.center K g).toSubmodule :=
      model_zero_zero_centerSubspace_eq_center h2
    rw [hZeq, AffineSubspace.direction_mk']
  have hlcs_le : LieModule.lowerCentralSeries K g g n ≤ LieAlgebra.center K g := by
    intro v hv
    have hvs : (Affgebra.Model.ofVal (v + s) : M) ∈ lowerAffineSeries K M n := by
      rw [model_zero_zero_lowerAffineSeries_eq K hs n, AffineSubspace.mem_mk',
        Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal, Affgebra.Model.val_ofVal,
        add_sub_cancel_right]
      exact hv
    have hs_mem : (Affgebra.Model.ofVal s : M) ∈ lowerAffineSeries K M n := by
      rw [model_zero_zero_lowerAffineSeries_eq K hs n, AffineSubspace.mem_mk',
        Affgebra.Model.vsub_eq, sub_self]
      exact LieSubmodule.zero_mem _
    have hq_vs : quotMk K Z hne (Affgebra.Model.ofVal (v + s)) ∈
        lowerAffineSeries K (IdeafQuotient K Z hne) n := by
      rw [← hmap]
      exact AffineSubspace.mem_map.mpr
        ⟨Affgebra.Model.ofVal (v + s), hvs, quotMkHom_apply K hne hi _⟩
    have hq_s : quotMk K Z hne (Affgebra.Model.ofVal s) ∈
        lowerAffineSeries K (IdeafQuotient K Z hne) n := by
      rw [← hmap]
      exact AffineSubspace.mem_map.mpr
        ⟨Affgebra.Model.ofVal s, hs_mem, quotMkHom_apply K hne hi _⟩
    have heq : quotMk K Z hne (Affgebra.Model.ofVal (v + s)) =
        quotMk K Z hne (Affgebra.Model.ofVal s) := hsub_q hq_vs hq_s
    rw [quotMk_eq_iff_vsub_mem, Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
      Affgebra.Model.val_ofVal, add_sub_cancel_right, hdir_Z] at heq
    exact heq
  have hlcs_succ : LieModule.lowerCentralSeries K g g (n + 1) = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span', LieSubmodule.bot_toSubmodule, eq_bot_iff,
      Submodule.span_le]
    rintro _ ⟨a, _, b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    exact (LieModule.mem_maxTrivSubmodule _ _ _ _).mp (hlcs_le hb) a
  rw [model_zero_zero_isAffinelyNilpotent_iff K hs]
  change LieModule.IsNilpotent g g
  rw [LieModule.isNilpotent_iff (R := K)]
  exact ⟨n + 1, hlcs_succ⟩

end QuotientReduction

section Erratum4Counterexamples

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem fin2_lie_eq_zero (x y : Fin 2 → ℝ) : ⁅x, y⁆ = 0 := by
  ext i; change x i * y i - y i * x i = 0; ring

/-- Nilpotent linear map `![x 1, 0]` on `Fin 2 → ℝ`. -/
@[expose] def upper2Lam : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 1, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

@[simp] theorem upper2Lam_apply (x : Fin 2 → ℝ) : upper2Lam x = ![x 1, 0] := rfl

/-- Nilpotent linear map `![0, x 0]` on `Fin 2 → ℝ`. -/
@[expose] def lower2Lam : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![0, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

@[simp] theorem lower2Lam_apply (x : Fin 2 → ℝ) : lower2Lam x = ![0, x 0] := rfl

theorem upper2Lam_isGenDerivPair :
    Affgebra.IsGenDerivPair ℝ ((2 : ℝ) • upper2Lam) upper2Lam := by
  rw [Affgebra.isGenDerivPair_iff]; intro a b
  simp only [fin2_lie_eq_zero, map_zero, add_zero, sub_zero]

/-- Projection onto the `X`-coordinate mapped into the center `heisenbergZ ℝ`. -/
@[expose] def heisenbergXToZ : TauCeti.heisenberg ℝ →ₗ[ℝ] TauCeti.heisenberg ℝ where
  toFun A := (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 • TauCeti.heisenbergZ ℝ
  map_add' A B := by
    have hcoe : (↑(A + B) : Matrix (Fin 3) (Fin 3) ℝ) =
        (A : Matrix (Fin 3) (Fin 3) ℝ) + (B : Matrix (Fin 3) (Fin 3) ℝ) := rfl
    rw [hcoe]
    simp only [Matrix.add_apply, add_smul]
  map_smul' c A := by
    have hcoe : (↑(c • A) : Matrix (Fin 3) (Fin 3) ℝ) =
        c • (A : Matrix (Fin 3) (Fin 3) ℝ) := rfl
    rw [hcoe]
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]

@[simp] theorem heisenbergXToZ_apply (A : TauCeti.heisenberg ℝ) :
    heisenbergXToZ A = (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 • TauCeti.heisenbergZ ℝ := rfl

theorem heisenbergXToZ_isGenDerivPair :
    Affgebra.IsGenDerivPair ℝ ((2 : ℝ) • heisenbergXToZ) heisenbergXToZ := by
  rw [Affgebra.isGenDerivPair_iff]
  intro a b
  rw [TauCeti.lie_eq_smul_heisenbergZ]
  have hcoe : ∀ c : ℝ,
      ((c • TauCeti.heisenbergZ ℝ : TauCeti.heisenberg ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        c • (TauCeti.heisenbergZ ℝ : Matrix (Fin 3) (Fin 3) ℝ) := fun _ ↦ rfl
  have h01 : ((((a : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (b : Matrix (Fin 3) (Fin 3) ℝ) 1 2 -
      (b : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (a : Matrix (Fin 3) (Fin 3) ℝ) 1 2) •
      TauCeti.heisenbergZ ℝ : TauCeti.heisenberg ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0 := by
    rw [hcoe, Matrix.smul_apply, TauCeti.coe_heisenbergZ, Matrix.single_apply]
    simp
  have hleft : ∀ x y : TauCeti.heisenberg ℝ, ⁅heisenbergXToZ x, y⁆ = 0 := fun x y ↦ by
    rw [heisenbergXToZ_apply, smul_lie, TauCeti.heisenbergZ_lie, smul_zero]
  have hright : ∀ x y : TauCeti.heisenberg ℝ, ⁅x, heisenbergXToZ y⁆ = 0 := fun x y ↦ by
    rw [heisenbergXToZ_apply, lie_smul, TauCeti.lie_heisenbergZ, smul_zero]
  rw [heisenbergXToZ_apply, h01, zero_smul, LinearMap.smul_apply, two_smul, lie_add, hleft,
    hright, add_zero, sub_self]

/-- Counterexample on `Fin 2 → ℝ` with `κ = 2 • upper2Lam` and `s = 0`: `[x, lam y] = 0` and
`ad s = 0` hold, `Z := centerSubspace ℝ` is a nonempty ideaf, and the quotient by `Z` is affinely
nilpotent (at index `0` and `1`), yet the model Lie affgebra is not affinely nilpotent. -/
theorem erratum_center_quotient_nilpotent_counterexample :
    let M := Affgebra.Model ℝ (Fin 2 → ℝ) ((2 : ℝ) • upper2Lam) upper2Lam
      upper2Lam_isGenDerivPair 0
    let Z : AffineSubspace ℝ M := centerSubspace ℝ (P := M)
    let hZ : (Z : Set M).Nonempty := model_centerSubspace_nonempty
    let hi : IsIdeaf ℝ Z := model_centerSubspace_isIdeaf
      (isUnit_iff_ne_zero.mpr (by norm_num))
      (fun x y ↦ by ext i; change x i * upper2Lam y i - upper2Lam y i * x i = 0; ring)
      (fun x ↦ by ext i; change x i * 0 - 0 * x i = 0; ring)
    (∀ x y : Fin 2 → ℝ, ⁅x, upper2Lam y⁆ = 0) ∧
      (∀ x : Fin 2 → ℝ, ⁅x, (0 : Fin 2 → ℝ)⁆ = 0) ∧
      @IsAffinelyNilpotent ℝ ((Fin 2 → ℝ) ⧸ Z.direction) (IdeafQuotient ℝ Z hZ) _ _ _ _
        (quotientAffgebra ℝ hZ hi) ∧
      ¬ IsAffinelyNilpotent ℝ M := by
  intro M Z hZ hi
  let _ := quotientAffgebra ℝ hZ hi
  have hZtop : Z = ⊤ := by
    have hZeq := model_centerSubspace_eq_center (isUnit_iff_ne_zero.mpr (by norm_num))
      (lam := upper2Lam) (hpair := upper2Lam_isGenDerivPair) (s := 0)
    change centerSubspace ℝ (P := M) = ⊤
    rw [hZeq]
    exact AffineSubspace.ext fun p ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      rw [AffineSubspace.mem_mk', LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
      intro a; exact fin2_lie_eq_zero a _⟩
  have hsub : Subsingleton (IdeafQuotient ℝ Z hZ) := by
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    obtain ⟨a₁, rfl⟩ := quotMk_surjective ℝ Z hZ q₁
    obtain ⟨a₂, rfl⟩ := quotMk_surjective ℝ Z hZ q₂
    rw [quotMk_eq_iff_vsub_mem, hZtop, AffineSubspace.direction_top]
    trivial
  have hq_nil : IsAffinelyNilpotent ℝ (IdeafQuotient ℝ Z hZ) := by
    refine (isAffinelyNilpotent_def ℝ).mpr
      ⟨0, (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet ℝ).mpr ?_⟩
    ext q
    simp only [lowerAffineSeries_zero, AffineSubspace.top_coe, Set.mem_univ,
      mem_absorbingSet_iff, true_iff]
    intro y
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine ⟨fun x y ↦ fin2_lie_eq_zero x _, fun x ↦ fin2_lie_eq_zero x 0, hq_nil, fun hnil ↦ ?_⟩
  have hlam0 := (model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero
    (isUnit_iff_ne_zero.mpr (by norm_num)) hnil).1
  have hval := LinearMap.congr_fun hlam0 ![0, 1]
  have h0 := congrFun hval 0
  simp only [upper2Lam_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LinearMap.zero_apply, Pi.zero_apply] at h0
  norm_num at h0

/-- Proper 1-dimensional-center counterexample on `TauCeti.heisenberg ℝ` with
`lam = heisenbergXToZ`, `κ = 2 • lam`, and `s = 0`: `[x, lam y] = 0` and `ad s = 0` hold,
`Z := centerSubspace ℝ` is a proper nonempty two-sided ideaf (`Z ≠ ⊤`), and the quotient by `Z`
is affinely nilpotent, yet the model Lie affgebra is not affinely nilpotent. -/
theorem erratum_proper_center_quotient_nilpotent_counterexample :
    let M := Affgebra.Model ℝ (TauCeti.heisenberg ℝ) ((2 : ℝ) • heisenbergXToZ) heisenbergXToZ
      heisenbergXToZ_isGenDerivPair 0
    let Z : AffineSubspace ℝ M := centerSubspace ℝ (P := M)
    let hZ : (Z : Set M).Nonempty := model_centerSubspace_nonempty
    let hi : IsIdeaf ℝ Z := model_centerSubspace_isIdeaf
      (isUnit_iff_ne_zero.mpr (by norm_num))
      (fun a b ↦ by rw [heisenbergXToZ_apply, lie_smul, TauCeti.lie_heisenbergZ, smul_zero])
      (fun _ ↦ lie_zero _)
    (∀ x y : TauCeti.heisenberg ℝ, ⁅x, heisenbergXToZ y⁆ = 0) ∧
      (∀ x : TauCeti.heisenberg ℝ, ⁅x, (0 : TauCeti.heisenberg ℝ)⁆ = 0) ∧
      Z ≠ ⊤ ∧
      @IsAffinelyNilpotent ℝ (TauCeti.heisenberg ℝ ⧸ Z.direction) (IdeafQuotient ℝ Z hZ) _ _ _ _
        (quotientAffgebra ℝ hZ hi) ∧
      ¬ IsAffinelyNilpotent ℝ M := by
  intro M Z hZ hi
  let _ := quotientAffgebra ℝ hZ hi
  have h2 : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hZeq := model_centerSubspace_eq_center h2
    (lam := heisenbergXToZ) (hpair := heisenbergXToZ_isGenDerivPair) (s := 0)
  have hne_top : Z ≠ ⊤ := by
    intro htop
    have hX : (Affgebra.Model.ofVal (TauCeti.heisenbergX ℝ) : M) ∈ Z := by
      rw [htop]; trivial
    dsimp only [Z] at hX
    rw [mem_model_centerSubspace_iff_mem_center h2] at hX
    have hxy := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hX (TauCeti.heisenbergY ℝ)
    rw [TauCeti.lie_heisenbergY_heisenbergX, neg_eq_zero] at hxy
    exact TauCeti.heisenbergZ_ne_zero hxy
  have hbr_zero : ∀ a b : M, quotMk ℝ Z hZ (Affgebra.ibracket (K := ℝ) a b) =
      quotMk ℝ Z hZ (Affgebra.Model.ofVal 0) := fun a b ↦ by
    have hdirZ : Z.direction = (LieAlgebra.center ℝ (TauCeti.heisenberg ℝ)).toSubmodule := by
      change (centerSubspace ℝ (P := M)).direction = _
      rw [hZeq, AffineSubspace.direction_mk']
    rw [quotMk_eq_iff_vsub_mem, hdirZ, ← Affgebra.Model.ofVal_val a,
      ← Affgebra.Model.ofVal_val b, Affgebra.Model.vsub_eq, Affgebra.Model.ibracket_apply,
      Affgebra.Model.val_ofVal, sub_zero, add_zero, LieSubmodule.mem_toSubmodule,
      TauCeti.lie_eq_smul_heisenbergZ]
    simp only [two_smul, LinearMap.add_apply, heisenbergXToZ_apply, map_sub]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)))
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)) <;>
      exact (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr TauCeti.lie_heisenbergZ
  have hq0_abs : quotMk ℝ Z hZ (Affgebra.Model.ofVal 0) ∈
      absorbingSet ℝ (P := IdeafQuotient ℝ Z hZ) := by
    rw [mem_absorbingSet_iff]
    intro q
    obtain ⟨a, rfl⟩ := quotMk_surjective ℝ Z hZ q
    rw [quotMk_ibracket, quotMk_ibracket, hbr_zero, hbr_zero]
    exact ⟨rfl, rfl⟩
  have hq_nil : IsAffinelyNilpotent ℝ (IdeafQuotient ℝ Z hZ) := by
    refine (isAffinelyNilpotent_def ℝ).mpr
      ⟨1, (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet ℝ).mpr ?_⟩
    ext q
    constructor
    · intro hq
      have hle : lowerAffineSeries ℝ (IdeafQuotient ℝ Z hZ) 1 ≤
          AffineSubspace.mk' (quotMk ℝ Z hZ (Affgebra.Model.ofVal 0)) ⊥ := by
        rw [lowerAffineSeries_succ, affineSpan_le]
        rintro y ⟨q₁, q₂, _, rfl⟩
        obtain ⟨a, rfl⟩ := quotMk_surjective ℝ Z hZ q₁
        obtain ⟨b, rfl⟩ := quotMk_surjective ℝ Z hZ q₂
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq,
          quotMk_ibracket, hbr_zero]
      have hbot := hle hq
      rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq] at hbot
      rwa [hbot]
    · intro hq
      exact absorbingSet_subset_lowerAffineSeries ℝ 1 hq
  refine ⟨fun a b ↦ by rw [heisenbergXToZ_apply, lie_smul, TauCeti.lie_heisenbergZ, smul_zero],
    fun _ ↦ lie_zero _, hne_top, hq_nil, fun hnil ↦ ?_⟩
  have hlam0 := (model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero h2 hnil).1
  have hX := LinearMap.congr_fun hlam0 (TauCeti.heisenbergX ℝ)
  rw [heisenbergXToZ_apply, TauCeti.coe_heisenbergX] at hX
  simp only [Matrix.single_apply, Fin.isValue, and_self, ↓reduceIte, one_smul,
    LinearMap.zero_apply] at hX
  exact TauCeti.heisenbergZ_ne_zero hX

end Erratum4Counterexamples

/-! ### Section 4: Common Fixed-Direction Vector and Erratum 5 -/

section CommonFixedVector

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If a nontrivial affine space `P` has Noetherian direction module `V` over a commutative ring
`K` and carries a subset `B ⊆ (P →ᵃ[K] P)` whose linear parts lie inside a Lie subalgebra
`L ≤ Module.End K V` consisting of nilpotent endomorphisms, then there exists `v ≠ 0` in `V`
such that `f (v +ᵥ o) = f o` for all `f ∈ B` and all `o : P`. -/
theorem exists_ne_zero_fixed_of_lieSubalgebra_nilpotent
    {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
    [IsNoetherian K V] [Nontrivial V]
    (L : LieSubalgebra K (Module.End K V)) (hL : ∀ T ∈ L, IsNilpotent T)
    (B : Set (P →ᵃ[K] P)) (hBL : ∀ f ∈ B, f.linear ∈ L) :
    ∃ v : V, v ≠ 0 ∧ ∀ (o : P), ∀ f ∈ B, f (v +ᵥ o) = f o := by
  have hnil : LieModule.IsNilpotent L V := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    intro x
    have hto : LieModule.toEnd K L V x = x.1 := by
      rw [LieSubalgebra.toEnd_eq, LieModule.toEnd_module_end]
      rfl
    rw [hto]
    exact hL x.1 x.2
  have htriv : Nontrivial (LieModule.maxTrivSubmodule K L V) :=
    LieModule.nontrivial_max_triv_of_isNilpotent K L V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K L V)
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  refine ⟨v, hv_ne, fun o f hfB ↦ ?_⟩
  have hf_zero : f.linear v = 0 := by
    have hbr := (LieModule.mem_maxTrivSubmodule K L V v).mp hv ⟨f.linear, hBL f hfB⟩
    simpa [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply] using hbr
  rw [f.map_vadd, hf_zero, zero_vadd]

/-- Counterexample showing that an arbitrary subset `B ⊆ (P →ᵃ[ℝ] P)` of affinely nilpotent maps
need not admit a common nonzero fixed direction `v` when the linear parts do not generate a
nilpotent-element Lie subalgebra (`B = {upper2Lam, lower2Lam}` on `Fin 2 → ℝ`). -/
theorem erratum_subset_affNilpotent_common_vector_counterexample :
    let f₁ : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) := upper2Lam.toAffineMap
    let f₂ : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) := lower2Lam.toAffineMap
    let B : Set ((Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ)) := {f₁, f₂}
    (∀ f ∈ B, IsAffinelyMapNilpotent f) ∧
      ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∀ f ∈ B, f (v +ᵥ (0 : Fin 2 → ℝ)) = f 0 := by
  intro f₁ f₂ B
  have hf1_nil : IsAffinelyMapNilpotent f₁ := by
    rw [isAffinelyMapNilpotent_iff_isNilpotent_linear]
    refine ⟨2, ?_⟩
    ext v i
    change upper2Lam (upper2Lam v) i = 0
    fin_cases i <;> simp [upper2Lam_apply]
  have hf2_nil : IsAffinelyMapNilpotent f₂ := by
    rw [isAffinelyMapNilpotent_iff_isNilpotent_linear]
    refine ⟨2, ?_⟩
    ext v i
    change lower2Lam (lower2Lam v) i = 0
    fin_cases i <;> simp [lower2Lam_apply]
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · rcases hf with rfl | rfl
    · exact hf1_nil
    · exact hf2_nil
  · rintro ⟨v, hv0, hvfix⟩
    have hv1 := hvfix f₁ (Set.mem_insert _ _)
    have hv2 := hvfix f₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp only [f₁, f₂, vadd_eq_add, add_zero, LinearMap.coe_toAffineMap, map_zero] at hv1 hv2
    have h0 : v 0 = 0 := by
      have h := congrFun hv2 1
      simpa [lower2Lam_apply] using h
    have h1 : v 1 = 0 := by
      have h := congrFun hv1 0
      simpa [upper2Lam_apply] using h
    apply hv0
    ext i
    fin_cases i <;> simp [h0, h1]

end CommonFixedVector

/-! ### Section 5: Affine Engel Theorems, Problem 7.1 Counterexample, and Non-Vacuity Witness -/

section SharpEngel

section EngelCounterexample

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Counterexample on the finite-dimensional abelian Lie algebra `Fin 2 → ℝ` with
`lam = upper2Lam`, `κ = 2 • lam`, and `s = 0`: the compatibility `[x, lam y] = 0` and
`ad s = 0` hold, and every `affAd ℝ a` has linear part `lam` satisfying `lam ^ 2 = 0` (so
`(affAd ℝ a)^[2 + k]` is constant equal to `lam a` and every element is affinely ad-nilpotent
of index `2`), yet the model Lie affgebra is not affinely nilpotent. -/
theorem erratum_engel_kappa_two_lam_counterexample :
    let M := Affgebra.Model ℝ (Fin 2 → ℝ) ((2 : ℝ) • upper2Lam) upper2Lam
      upper2Lam_isGenDerivPair 0
    (∀ x y : Fin 2 → ℝ, ⁅x, upper2Lam y⁆ = 0) ∧
      (∀ x : Fin 2 → ℝ, ⁅x, (0 : Fin 2 → ℝ)⁆ = 0) ∧
      (∀ a : M, isAffinelyAdNilpotent (K := ℝ) a) ∧
      ¬ IsAffinelyNilpotent ℝ M := by
  intro M
  refine ⟨fun x y ↦ fin2_lie_eq_zero x (upper2Lam y), fun x ↦ fin2_lie_eq_zero x 0, fun a ↦ ?_,
    fun hnil ↦ ?_⟩
  · rw [isAffinelyAdNilpotent_def, isAffinelyMapNilpotent_iff_isNilpotent_linear]
    rw [← Affgebra.Model.ofVal_val a, model_affAd_apply_linear]
    have had : (LieAlgebra.ad ℝ (Fin 2 → ℝ) (Affgebra.Model.val a) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 0 :=
      LinearMap.ext fun v ↦ fin2_lie_eq_zero (Affgebra.Model.val a) v
    rw [had, zero_add]
    refine ⟨2, ?_⟩
    ext v i
    change upper2Lam (upper2Lam v) i = 0
    fin_cases i <;> simp [upper2Lam_apply]
  · have hlam0 := (model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero
      (isUnit_iff_ne_zero.mpr (by norm_num)) hnil).1
    have hval := LinearMap.congr_fun hlam0 ![0, 1]
    have h0 := congrFun hval 0
    simp only [upper2Lam_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LinearMap.zero_apply, Pi.zero_apply] at h0
    norm_num at h0

end EngelCounterexample

/-- Sharp repaired Engel theorem for `Model K g 0 0 _ s` with `ad_s = 0` under `[IsNoetherian K g]`:
all elements are affinely ad-nilpotent iff the Lie affgebra is affinely nilpotent. -/
theorem model_zero_zero_engel_iff {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]
    [IsNoetherian K g] {s : g} (hs : ∀ x : g, ⁅x, s⁆ = 0) :
    (∀ a : Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s,
        isAffinelyAdNilpotent (K := K) a) ↔
      IsAffinelyNilpotent K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) := by
  constructor
  · intro had
    have hnil_g : LieRing.IsNilpotent g := by
      rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
      intro a
      have ha := had (Affgebra.Model.ofVal a)
      rw [isAffinelyAdNilpotent_def, isAffinelyMapNilpotent_iff_isNilpotent_linear,
        model_affAd_apply_linear, add_zero] at ha
      exact ha
    exact (model_zero_zero_isAffinelyNilpotent_iff K hs).mpr hnil_g
  · intro hnil a
    exact isAffinelyAdNilpotent_of_isAffinelyNilpotent K hnil a

/-- Sharp repaired Engel theorem for `Model K g (2 • lam) lam hpair s` over `[IsNoetherian K g]`
with `IsUnit (2 : K)`: `a(g; 2 • lam, lam, s)` is affinely nilpotent iff `lam = 0`, `ad s = 0`,
and every element is affinely ad-nilpotent. -/
theorem model_engel_iff_of_kappa_eq_two_lam
    {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] [IsNoetherian K g]
    (h2 : IsUnit (2 : K))
    {lam : g →ₗ[K] g} {hpair : Affgebra.IsGenDerivPair K ((2 : K) • lam) lam} {s : g} :
    IsAffinelyNilpotent K (Affgebra.Model K g ((2 : K) • lam) lam hpair s) ↔
      lam = 0 ∧ (∀ x : g, ⁅x, s⁆ = 0) ∧
        ∀ a : Affgebra.Model K g ((2 : K) • lam) lam hpair s,
          isAffinelyAdNilpotent (K := K) a := by
  constructor
  · intro hnil
    obtain ⟨hlam0, hs⟩ := model_kappa_eq_two_lam_isAffinelyNilpotent_implies_lam_eq_zero h2 hnil
    exact ⟨hlam0, hs, fun a ↦ isAffinelyAdNilpotent_of_isAffinelyNilpotent K hnil a⟩
  · rintro ⟨rfl, hs, had⟩
    have hnil_g : LieRing.IsNilpotent g := by
      rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
      intro a
      have ha := had (Affgebra.Model.ofVal a)
      rw [isAffinelyAdNilpotent_def, isAffinelyMapNilpotent_iff_isNilpotent_linear,
        model_affAd_apply_linear, add_zero] at ha
      exact ha
    have h00 : IsAffinelyNilpotent K
        (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) :=
      (model_zero_zero_isAffinelyNilpotent_iff K hs).mpr hnil_g
    let e : Affgebra.Equiv K
        (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s)
        (Affgebra.Model K g ((2 : K) • (0 : g →ₗ[K] g)) 0 hpair s) :=
      { toFun := fun x ↦ Affgebra.Model.ofVal (Affgebra.Model.val x)
        invFun := fun x ↦ Affgebra.Model.ofVal (Affgebra.Model.val x)
        left_inv := fun x ↦ by
          dsimp only
          rw [Affgebra.Model.val_ofVal, Affgebra.Model.ofVal_val]
        right_inv := fun x ↦ by
          dsimp only
          rw [Affgebra.Model.val_ofVal, Affgebra.Model.ofVal_val]
        linear := LinearEquiv.refl K g
        map_vadd' := fun x v ↦ by
          apply Affgebra.Model.ext
          simp only [Equiv.coe_fn_mk, Affgebra.Model.val_ofVal, Affgebra.Model.val_vadd,
            LinearEquiv.refl_apply]
        map_ibracket' := fun x y ↦ by
          apply Affgebra.Model.ext
          rw [← Affgebra.Model.ofVal_val x, ← Affgebra.Model.ofVal_val y,
            Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply]
          simp }
    exact (equiv_isAffinelyNilpotent_iff K e).mp h00

/-- Coordinate-free sharp affine Engel theorem for an arbitrary `[Affgebra K P]` with basepoint
`o : P` and `[IsNoetherian K V]` when `κ_o = 2 • lam_o` and `IsUnit (2 : K)`. -/
theorem affgebra_engel_of_reconstruct
    {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P] [Affgebra K P]
    (o : P) [IsNoetherian K V] (h2 : IsUnit (2 : K))
    (hκ : Affgebra.reconstructKappa (K := K) o = (2 : K) • Affgebra.reconstructLam (K := K) o) :
    IsAffinelyNilpotent K P ↔
      Affgebra.reconstructLam (K := K) o = 0 ∧
        (∀ x : Affgebra.TangentFibre K P o, ⁅x, Affgebra.reconstructS (K := K) o⁆ = 0) ∧
        ∀ a : P, isAffinelyAdNilpotent (K := K) a := by
  have _instNoeth : IsNoetherian K (Affgebra.TangentFibre K P o) :=
    isNoetherian_of_surjective _
      (LinearMap.range_eq_top.mpr
        (Affgebra.TangentFibre.toVectorLinearEquiv (K := K) o).symm.surjective)
  let hpair' : Affgebra.IsGenDerivPair K
      ((2 : K) • Affgebra.reconstructLam (K := K) o) (Affgebra.reconstructLam (K := K) o) := by
    rw [← hκ]; exact Affgebra.reconstruct_isGenDerivPair (K := K) o
  let e : Affgebra.Equiv K P
      (Affgebra.Model K (Affgebra.TangentFibre K P o)
        ((2 : K) • Affgebra.reconstructLam (K := K) o)
        (Affgebra.reconstructLam (K := K) o) hpair' (Affgebra.reconstructS (K := K) o)) :=
    { toFun := fun p ↦ Affgebra.Model.ofVal (Affgebra.toTangent o p)
      invFun := fun x ↦ Affgebra.ofTangent o (Affgebra.Model.val x)
      left_inv := fun p ↦ by simp
      right_inv := fun x ↦ by simp
      linear := (Affgebra.TangentFibre.toVectorLinearEquiv o).symm
      map_vadd' := fun p v ↦ by
        apply Affgebra.Model.ext
        simp only [Affgebra.Model.val_vadd]
        apply (Affgebra.TangentFibre.toVectorLinearEquiv (K := K) o).injective
        simp [vadd_vsub_assoc]
      map_ibracket' := fun a b ↦ by
        apply Affgebra.Model.ext
        have h :=
          congrArg Affgebra.Model.val ((Affgebra.reconstructEquiv (K := K) o).map_ibracket a b)
        simpa only [Affgebra.reconstructEquiv_apply, Affgebra.Model.ibracket_apply,
          Affgebra.Model.val_ofVal, hκ] using h }
  have had_iff : (∀ a : P, isAffinelyAdNilpotent (K := K) a) ↔
      ∀ b : Affgebra.Model K (Affgebra.TangentFibre K P o)
        ((2 : K) • Affgebra.reconstructLam (K := K) o)
        (Affgebra.reconstructLam (K := K) o) hpair' (Affgebra.reconstructS (K := K) o),
        isAffinelyAdNilpotent (K := K) b := by
    have hconj : ∀ a : P, ∀ n k : ℕ, ∀ y,
        (affAd K _ (e a))^[n + k] (e y) = e ((affAd K P a)^[n + k] y) := by
      intro a n k y
      induction (n + k) with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', affAd_apply_apply,
          affAd_apply_apply, ih, ← e.map_ibracket]
    constructor
    · intro h b
      obtain ⟨n, hn⟩ :=
        (isAffinelyMapNilpotent_def _).mp ((isAffinelyAdNilpotent_def _).mp (h (e.symm b)))
      obtain ⟨c, hc⟩ := (isAffinelyMapNilpotentAt_def _ _).mp hn
      refine (isAffinelyAdNilpotent_def b).mpr ((isAffinelyMapNilpotent_def _).mpr
        ⟨n, (isAffinelyMapNilpotentAt_def _ _).mpr ⟨e c, fun k z ↦ ?_⟩⟩)
      have hz := hconj (e.symm b) n k (e.symm z)
      rw [e.apply_symm_apply, e.apply_symm_apply] at hz
      rw [hz, hc k (e.symm z)]
    · intro h a
      obtain ⟨n, hn⟩ :=
        (isAffinelyMapNilpotent_def _).mp ((isAffinelyAdNilpotent_def _).mp (h (e a)))
      obtain ⟨c, hc⟩ := (isAffinelyMapNilpotentAt_def _ _).mp hn
      refine (isAffinelyAdNilpotent_def a).mpr ((isAffinelyMapNilpotent_def _).mpr
        ⟨n, (isAffinelyMapNilpotentAt_def _ _).mpr ⟨e.symm c, fun k y ↦ ?_⟩⟩)
      apply e.toAffineEquiv.injective
      rw [Affgebra.Equiv.coe_toAffineEquiv, e.apply_symm_apply, ← hconj a n k y, hc k (e y)]
  rw [equiv_isAffinelyNilpotent_iff K e, model_engel_iff_of_kappa_eq_two_lam h2, had_iff]

end SharpEngel

section JointNonVacuity

/-- Joint non-vacuity witness on `TauCeti.heisenberg ℝ` with central shift
`s = TauCeti.heisenbergZ ℝ`:
1. `M` satisfies all hypotheses of the sharp affine Engel theorem (`IsUnit (2 : ℝ)`,
   `IsNoetherian ℝ (TauCeti.heisenberg ℝ)`, `lam = 0`, `ad s = 0`, every element is affinely
   ad-nilpotent),
2. `M` is genuinely non-abelian (`¬ IsAbelian ℝ M`) of affine dimension `3`,
3. `Z := centerSubspace ℝ (P := M)` is a nonempty proper two-sided ideaf (`Z ≠ ⊥`, `Z ≠ ⊤`),
4. `IdeafQuotient ℝ Z hZ` is affinely nilpotent, and `M` is affinely nilpotent of exact index `2`
   (not `1`). -/
theorem heisenberg_joint_engel_witness :
    let hpair := zero_zero_isGenDerivPair ℝ (g := TauCeti.heisenberg ℝ)
    let M := Affgebra.Model ℝ (TauCeti.heisenberg ℝ) 0 0 hpair (TauCeti.heisenbergZ ℝ)
    let Z : AffineSubspace ℝ M := centerSubspace ℝ (P := M)
    let hZ : (Z : Set M).Nonempty := model_zero_zero_centerSubspace_nonempty
    let hi : IsIdeaf ℝ Z := model_zero_zero_centerSubspace_isIdeaf
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) TauCeti.lie_heisenbergZ
    affDim ℝ (TauCeti.heisenberg ℝ) = 3 ∧
      ¬ IsAbelian ℝ M ∧
      Z ≠ ⊥ ∧
      Z ≠ ⊤ ∧
      (∀ a : M, isAffinelyAdNilpotent (K := ℝ) a) ∧
      @IsAffinelyNilpotent ℝ (TauCeti.heisenberg ℝ ⧸ Z.direction) (IdeafQuotient ℝ Z hZ) _ _ _ _
        (quotientAffgebra ℝ hZ hi) ∧
      IsAffinelyNilpotentAt ℝ M 2 ∧
      ¬ IsAffinelyNilpotentAt ℝ M 1 := by
  intro hpair M Z hZ hi
  have hs : ∀ x : TauCeti.heisenberg ℝ, ⁅x, TauCeti.heisenbergZ ℝ⁆ = 0 :=
    fun x ↦ TauCeti.lie_heisenbergZ x
  have hdim : affDim ℝ (TauCeti.heisenberg ℝ) = 3 := by
    rw [affDim_def, TauCeti.finrank_heisenberg ℝ]
  have hnot_ab : ¬ IsAbelian ℝ M := by
    intro hab
    have hxy := congrArg Affgebra.Model.val
      ((isAbelian_iff ℝ).mp hab (Affgebra.Model.ofVal (TauCeti.heisenbergX ℝ))
        (Affgebra.Model.ofVal (TauCeti.heisenbergY ℝ)))
    rw [Affgebra.Model.ibracket_apply, Affgebra.Model.ibracket_apply] at hxy
    simp only [LinearMap.zero_apply, add_zero, TauCeti.lie_heisenbergX_heisenbergY,
      TauCeti.lie_heisenbergY_heisenbergX] at hxy
    have h2z : (2 : ℝ) • TauCeti.heisenbergZ ℝ = 0 := by
      rw [two_smul]
      calc TauCeti.heisenbergZ ℝ + TauCeti.heisenbergZ ℝ
        _ = (TauCeti.heisenbergZ ℝ + TauCeti.heisenbergZ ℝ) -
            (-TauCeti.heisenbergZ ℝ + TauCeti.heisenbergZ ℝ) := by abel
        _ = 0 := by rw [← hxy]; abel
    have h2zero : (2 : ℝ) = 0 := TauCeti.smul_heisenbergZ_eq_zero_iff.mp h2z
    norm_num at h2zero
  have hne_bot : Z ≠ ⊥ := by
    intro hbot
    obtain ⟨p, hp⟩ := hZ
    rw [hbot] at hp
    exact hp
  have hne_top : Z ≠ ⊤ := fun htop ↦
    hnot_ab ((isAbelian_iff_centerSubspace_eq_top ℝ).mpr htop)
  have had : ∀ a : M, isAffinelyAdNilpotent (K := ℝ) a :=
    fun a ↦ (heisenberg_zero_zero_isAffinelyAdNilpotent ℝ hs a).2
  have hnil2 : IsAffinelyNilpotentAt ℝ M 2 :=
    heisenberg_zero_zero_isAffinelyNilpotentAt_two ℝ hs
  have hnot_nil1 : ¬ IsAffinelyNilpotentAt ℝ M 1 :=
    heisenberg_zero_zero_not_isAffinelyNilpotentAt_one ℝ hs
  have hq_nil : @IsAffinelyNilpotent ℝ (TauCeti.heisenberg ℝ ⧸ Z.direction)
      (IdeafQuotient ℝ Z hZ) _ _ _ _ (quotientAffgebra ℝ hZ hi) := by
    let _ := quotientAffgebra ℝ hZ hi
    refine (isAffinelyNilpotent_def ℝ).mpr
      ⟨2, (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet ℝ).mpr ?_⟩
    have hsurj : Function.Surjective (quotMkHom ℝ hZ hi) := fun q ↦ by
      obtain ⟨x, hx⟩ := quotMk_surjective ℝ Z hZ q
      exact ⟨x, (quotMkHom_apply ℝ hZ hi x).trans hx⟩
    have hmap := map_lowerAffineSeries_hom ℝ (quotMkHom ℝ hZ hi) hsurj 2
    have hm2 : lowerAffineSeries ℝ M 2 =
        AffineSubspace.mk' (Affgebra.Model.ofVal (TauCeti.heisenbergZ ℝ)) ⊥ :=
      heisenberg_zero_zero_lowerAffineSeries_two ℝ hs
    have hsub_q : (lowerAffineSeries ℝ (IdeafQuotient ℝ Z hZ) 2 :
        Set (IdeafQuotient ℝ Z hZ)).Subsingleton := by
      rw [← hmap, hm2]
      rintro q₁ ⟨p₁, hp₁, rfl⟩ q₂ ⟨p₂, hp₂, rfl⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq]
        at hp₁ hp₂
      rw [hp₁, hp₂]
    have heq_abs : (lowerAffineSeries ℝ (IdeafQuotient ℝ Z hZ) 2 :
        Set (IdeafQuotient ℝ Z hZ)) = absorbingSet ℝ := by
      have hz_abs : (Affgebra.Model.ofVal (TauCeti.heisenbergZ ℝ) : M) ∈
          absorbingSet ℝ (P := M) := by
        rw [model_zero_zero_absorbingSet ℝ hs]
        exact Set.mem_singleton _
      have hq_abs := quotMk_mem_absorbingSet ℝ hZ hi hz_abs
      have hq_mem : quotMk ℝ Z hZ (Affgebra.Model.ofVal (TauCeti.heisenbergZ ℝ)) ∈
          lowerAffineSeries ℝ (IdeafQuotient ℝ Z hZ) 2 :=
        absorbingSet_subset_lowerAffineSeries ℝ 2 hq_abs
      ext q
      exact ⟨fun hq' ↦ by rw [hsub_q hq' hq_mem]; exact hq_abs,
        fun hq' ↦ absorbingSet_subset_lowerAffineSeries ℝ 2 hq'⟩
    exact heq_abs
  exact ⟨hdim, hnot_ab, hne_bot, hne_top, had, hq_nil, hnil2, hnot_nil1⟩

end JointNonVacuity

end Papers.arxiv_2608_15190
