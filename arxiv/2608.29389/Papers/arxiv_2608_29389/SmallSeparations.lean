module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, "On systematicity of linear
   function-correcting codes", arXiv:2608.29389 (v1), https://arxiv.org/abs/2608.29389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29389.SystematicityGap
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Linear Separation Problem at Small Separations (`d = 1, 2, 3`)

Determines the optimal free and systematic linear redundancies for prescribed separations
`d = 1, 2, 3`, introduces the projective coordinate-type invariant `ν_E(f)`, proves the row
characterization for systematic linear encodings of separation `≥ 3`, establishes the exact
characterization `r_{f,E}^{sys,lin}(3) = min { r ≥ 1 : ν_E(f) ≤ Λ_q(r) }`, and characterizes
when the systematicity gap vanishes at separation `d = 3`.

## Main declarations

* `Papers.arxiv_2608_29389.optFreeLinRedundancy_one_eq_zero` and
  `optSysLinRedundancy_one_eq_zero`: zero redundancy at separation `d = 1`.
* `Papers.arxiv_2608_29389.optSysLinRedundancy_two_eq_one_and_optFreeLinRedundancy_two_eq_one`:
  unit redundancy at separation `d = 2` (`prop:small-separations`).
* `Papers.arxiv_2608_29389.isCoordPoint`, `numNonCoordPoints`, `funSupp`, `projImageSet`, and
  `projCoordNum`: projective non-coordinate count `Λ_q(r)` and `ν_E(f)`.
* `Papers.arxiv_2608_29389.optFreeLinRedundancy_three_eq`: free linear redundancy at `d = 3`
  (`prop:free-distance-three`).
* `Papers.arxiv_2608_29389.row_parity_conditions_of_three_le_funcSepDist`: row non-coordinate
  and projective distinctness conditions (`lem:distance-three-rows`).
* `Papers.arxiv_2608_29389.optSysLinRedundancy_three_eq`: systematic linear redundancy at
  `d = 3` (`thm:systematic-distance-three`).
* `Papers.arxiv_2608_29389.optSysLinRedundancy_three_eq_optFreeLinRedundancy_iff`: vanishing
  systematicity gap criterion at `d = 3` (`cor:systematic-equality-distance-three`).

## Source correspondence

* `prop:small-separations` (`systematicity.tex:1094-1118`):
  `optSysLinRedundancy_two_eq_one_and_optFreeLinRedundancy_two_eq_one`
* `def:projective-coordinate-number` (`systematicity.tex:1144-1155`):
  `funSupp`, `projImageSet`, `projCoordNum`
* `rem:projective-coordinate-invariance` (`systematicity.tex:1157-1196`):
  `projCoordNum_eq_of_ker_eq`, `projCoordNum_eq_of_isMonomialEquivFun`
* `prop:free-distance-three` (`systematicity.tex:1200-1222`):
  `exists_linearEncoding_three_iff_le_numNonCoordPoints`, `optFreeLinRedundancy_three_eq`
* `lem:distance-three-rows` (`systematicity.tex:1225-1264`):
  `row_parity_conditions_of_three_le_funcSepDist`
* `thm:systematic-distance-three` (`systematicity.tex:1266-1353`):
  `exists_sysLinearEncoding_three_iff_projCoordNum_le`, `optSysLinRedundancy_three_eq`
* `cor:systematic-equality-distance-three` (`systematicity.tex:1388-1408`):
  `optSysLinRedundancy_three_eq_optFreeLinRedundancy_iff`
-/

namespace Papers.arxiv_2608_29389

open scoped Matrix

@[expose] public section

section SeparationsOneAndTwo

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

private lemma zero_red_sys_sep_one [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) :
    ∃ Enc : V →ₗ[F] (Fin (k + 0) → F),
      IsEncoding Enc ∧ IsSystematic E Enc ∧ (1 : ℕ∞) ≤ funcSepDist Enc f := by
  let Enc : V →ₗ[F] (Fin (k + 0) → F) :=
    { toFun := fun v ↦ Fin.append (E.equivFun v) (fun i ↦ Fin.elim0 i)
      map_add' := fun u v ↦ by
        ext idx
        refine Fin.addCases ?_ (fun j ↦ Fin.elim0 j) idx
        intro i; simp
      map_smul' := fun c v ↦ by
        ext idx
        refine Fin.addCases ?_ (fun j ↦ Fin.elim0 j) idx
        intro i; simp }
  have hSys : IsSystematic E Enc := ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ rfl⟩
  refine ⟨Enc, hSys.isEncoding, hSys, ?_⟩
  have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := Nat.cast_one.symm
  rw [h1, le_funcSepDist_iff _ _ 1]
  intro u v huv
  have huv_ne : u ≠ v := fun h ↦ huv (congrArg f h)
  exact hammingDist_pos.mpr (fun h ↦ huv_ne (hSys.isEncoding h))

/-- For prescribed separation `d = 1`, `r_f^{free,lin}(1) = 0`. -/
theorem optFreeLinRedundancy_one_eq_zero [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) :
    optFreeLinRedundancy (k := k) f 1 = 0 := by
  obtain ⟨Enc, hEnc, _, hsep⟩ := zero_red_sys_sep_one E f
  exact Nat.eq_zero_of_le_zero (optFreeLinRedundancy_le_of_exists hEnc hsep)

/-- For prescribed separation `d = 1`, `r_{f,E}^{sys,lin}(1) = 0`. -/
theorem optSysLinRedundancy_one_eq_zero [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) :
    optSysLinRedundancy E f 1 = 0 := by
  obtain ⟨Enc, hEnc, hSys, hsep⟩ := zero_red_sys_sep_one E f
  exact Nat.eq_zero_of_le_zero (optSysLinRedundancy_le_of_exists hEnc hSys hsep)

/-- Proposition `prop:small-separations`: for a surjective linear function
`f : V →ₗ[F] (Fin l → F)` with `1 ≤ l`, `r_{f,E}^{sys,lin}(2) = r_f^{free,lin}(2) = 1`. -/
theorem optSysLinRedundancy_two_eq_one_and_optFreeLinRedundancy_two_eq_one [DecidableEq F]
    {k l : ℕ} [Module.Finite F V] (hk : Module.finrank F V = k) (E : Module.Basis (Fin k) F V)
    {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f) (hl : 1 ≤ l) :
    optSysLinRedundancy E f 2 = 1 ∧ optFreeLinRedundancy (k := k) f 2 = 1 := by
  have hup : optSysLinRedundancy E f 2 ≤ 1 := by
    let p : V →ₗ[F] F :=
      { toFun := fun v ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ f (E i) ≠ 0), E.equivFun v i
        map_add' := fun u v ↦ by
          simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp [map_smul, Finset.mul_sum] }
    let Enc : V →ₗ[F] (Fin (k + 1) → F) :=
      { toFun := fun v ↦ Fin.append (E.equivFun v) (fun _ : Fin 1 ↦ p v)
        map_add' := fun u v ↦ by
          ext idx
          refine Fin.addCases ?_ ?_ idx
          · intro i; simp [Fin.append_left]
          · intro j; simp [Fin.append_right]
        map_smul' := fun c v ↦ by
          ext idx
          refine Fin.addCases ?_ ?_ idx
          · intro i; simp [Fin.append_left]
          · intro j; simp [Fin.append_right] }
    have hSys : IsSystematic E Enc := ⟨fun v _ ↦ p v, fun _ ↦ rfl⟩
    refine optSysLinRedundancy_le_of_exists hSys.isEncoding hSys ?_
    rw [le_funcSepDist_iff _ _ 2]
    intro u v huv
    let w : V := u - v
    have hfw : f w ≠ 0 := by
      rw [map_sub, sub_ne_zero]
      exact huv
    have hw_ne : w ≠ 0 := fun h ↦ hfw (by simp [h])
    have hcoord_ne : E.equivFun w ≠ 0 :=
      fun h ↦ hw_ne (E.equivFun.injective (h.trans (map_zero _).symm))
    have hnorm_pos : 1 ≤ hammingNorm (E.equivFun w) := hammingNorm_pos_iff.mpr hcoord_ne
    have hdist_eq : hammingDist (Enc u) (Enc v) =
        hammingNorm (E.equivFun w) + hammingNorm (fun _ : Fin 1 ↦ p w) := by
      rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add, ← map_sub]
      change hammingNorm (Fin.append (E.equivFun w) (fun _ : Fin 1 ↦ p w)) = _
      rw [hammingNorm_append]
    by_cases hge2 : 2 ≤ hammingNorm (E.equivFun w)
    · omega
    · have hnorm1 : hammingNorm (E.equivFun w) = 1 := by omega
      rw [hammingNorm, Finset.card_eq_one] at hnorm1
      rcases hnorm1 with ⟨i₀, hi₀⟩
      have hw_span : w = E.equivFun w i₀ • E i₀ := by
        have hv : w = ∑ i : Fin k, E.equivFun w i • E i := by
          simp only [Module.Basis.equivFun_apply]
          exact (E.sum_repr w).symm
        rw [hv, ← Finset.sum_subset (Finset.subset_univ {i₀})]
        · simp
        · intro i _ hi_not
          have hmem : i ∉ Finset.univ.filter (fun x : Fin k ↦ E.equivFun w x ≠ 0) := by
            rwa [hi₀]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
          simp [hmem]
      have hci₀ : E.equivFun w i₀ ≠ 0 := by
        have hmem : i₀ ∈ Finset.univ.filter (fun x : Fin k ↦ E.equivFun w x ≠ 0) := by
          rw [hi₀]; exact Finset.mem_singleton_self i₀
        exact (Finset.mem_filter.mp hmem).2
      have hfi₀ : f (E i₀) ≠ 0 := by
        intro hzero
        apply hfw
        rw [hw_span, map_smul, hzero, smul_zero]
      have hpw : p w = E.equivFun w i₀ := by
        have hsub_i₀ : ({i₀} : Finset (Fin k)) ⊆
            Finset.univ.filter (fun i : Fin k ↦ f (E i) ≠ 0) := by
          simp [hfi₀]
        change ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ f (E i) ≠ 0), E.equivFun w i =
          E.equivFun w i₀
        rw [eq_comm, ← Finset.sum_subset hsub_i₀]
        · simp
        · intro i _ hi_not
          have hmem : i ∉ Finset.univ.filter (fun x : Fin k ↦ E.equivFun w x ≠ 0) := by
            rwa [hi₀]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
          exact hmem
      have hnorm_p : hammingNorm (fun _ : Fin 1 ↦ p w) = 1 := by
        rw [hpw]
        have hrepr : (E.repr w) i₀ ≠ 0 := hci₀
        simp [hammingNorm, hrepr]
      omega
  have hlow : 1 ≤ optFreeLinRedundancy (k := k) f 2 := by
    rw [optFreeLinRedundancy_eq hk hf (by omega)]
    have hmem : TauCeti.HasLinearCodeParams F (TauCeti.minLinearCodeLength F l 2) l 2 :=
      TauCeti.exists_of_minLinearCodeLength_eq rfl
    rcases TauCeti.hasLinearCodeParams_iff.mp hmem with ⟨C, hdim, hdist⟩
    have hC : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    obtain ⟨c₀, hc₀C, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    have hd_min : 2 ≤ (C : Set (Fin (TauCeti.minLinearCodeLength F l 2) → F)).hammingMinDist := by
      rw [Set.hammingMinDist_def]
      refine le_csInf
        ⟨hammingNorm c₀, c₀, hc₀C, 0, C.zero_mem, hc₀0, by simp [hammingDist_zero_right]⟩ ?_
      rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
      rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add]
      exact hdist (x - y) (C.sub_mem hx hy) (sub_ne_zero.mpr hxy)
    have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
    rw [hdim, Fintype.card_fin] at hsing
    omega
  have hmid := optFreeLinRedundancy_le_optSysLinRedundancy E f 2
  exact ⟨by omega, by omega⟩

end SeparationsOneAndTwo

section ProjectiveInvariant

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- A point of `PG(r - 1, F)` is a coordinate point if it is spanned by a standard basis
vector `Pi.single i 1`. -/
def isCoordPoint {r : ℕ} (P : Projectivization F (Fin r → F)) : Prop :=
  ∃ (i : Fin r) (h : (Pi.single i (1 : F) : Fin r → F) ≠ 0),
    P = Projectivization.mk F (Pi.single i (1 : F)) h

/-- Unfolding lemma for `isCoordPoint`. -/
theorem isCoordPoint_def {r : ℕ} (P : Projectivization F (Fin r → F)) :
    isCoordPoint P =
      ∃ (i : Fin r) (h : (Pi.single i (1 : F) : Fin r → F) ≠ 0),
        P = Projectivization.mk F (Pi.single i (1 : F)) h := rfl

/-- Standard basis projective points are coordinate points. -/
theorem isCoordPoint_mk_single {r : ℕ} (i : Fin r)
    (h : (Pi.single i (1 : F) : Fin r → F) ≠ 0) :
    isCoordPoint (Projectivization.mk F (Pi.single i (1 : F)) h) :=
  ⟨i, h, rfl⟩

/-- A point `P` of `PG(r - 1, F)` is a coordinate point iff its representative has Hamming
weight `1`. -/
theorem isCoordPoint_iff_hammingNorm_rep_eq_one [DecidableEq F] {r : ℕ}
    (P : Projectivization F (Fin r → F)) :
    isCoordPoint P ↔ hammingNorm P.rep = 1 := by
  constructor
  · rintro ⟨i, h, rfl⟩
    have hmk := Projectivization.mk_rep
      (Projectivization.mk F (Pi.single i (1 : F) : Fin r → F) h)
    rcases (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hmk with ⟨a, ha⟩
    rw [← ha]
    have hsupp : Finset.univ.filter
        (fun x : Fin r ↦ (a • (Pi.single i (1 : F) : Fin r → F)) x ≠ 0) = {i} := by
      ext x
      simp [Units.smul_def, Pi.single_apply, Units.ne_zero, eq_comm]
    rw [hammingNorm, hsupp, Finset.card_singleton]
  · intro h1
    rw [hammingNorm, Finset.card_eq_one] at h1
    rcases h1 with ⟨i, hi⟩
    have hne : P.rep i ≠ 0 := by
      have hmem : i ∈ Finset.univ.filter (fun x : Fin r ↦ P.rep x ≠ 0) := by
        rw [hi]; exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp hmem).2
    have hrep : P.rep = P.rep i • (Pi.single i (1 : F) : Fin r → F) := by
      ext x
      by_cases hxi : x = i
      · subst hxi; simp
      · have hmem : x ∉ Finset.univ.filter (fun y : Fin r ↦ P.rep y ≠ 0) := by
          rw [hi]; exact Finset.notMem_singleton.mpr hxi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
        simp [hxi, hmem]
    have hsne : (Pi.single i (1 : F) : Fin r → F) ≠ 0 := by
      intro h0
      exact P.rep_ne_zero (by rw [hrep, h0, smul_zero])
    refine ⟨i, hsne, ?_⟩
    rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (P.rep i) hne, hrep.symm⟩

/-- A nonzero vector `x : Fin r → F` spans a non-coordinate point iff `2 ≤ hammingNorm x`. -/
theorem not_isCoordPoint_mk_iff_two_le_hammingNorm [DecidableEq F] {r : ℕ} {x : Fin r → F}
    (hx : x ≠ 0) :
    ¬ isCoordPoint (Projectivization.mk F x hx) ↔ 2 ≤ hammingNorm x := by
  have hmk := Projectivization.mk_rep (Projectivization.mk F x hx)
  rcases (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hmk with ⟨a, ha⟩
  have hnorm_eq : hammingNorm (Projectivization.mk F x hx).rep = hammingNorm x := by
    rw [← ha]
    simp only [hammingNorm]
    congr 1
    ext i
    simp [Units.smul_def, Units.ne_zero]
  have hpos : 1 ≤ hammingNorm x := hammingNorm_pos_iff.mpr hx
  rw [isCoordPoint_iff_hammingNorm_rep_eq_one, hnorm_eq]
  omega

/-- Number of non-coordinate points in `PG(r - 1, q)`: `Λ_q(r) = (∑_{i < r} q^i) - r`. -/
def numNonCoordPoints (q r : ℕ) : ℕ :=
  (∑ i ∈ Finset.range r, q ^ i) - r

/-- Unfolding lemma for `numNonCoordPoints`. -/
theorem numNonCoordPoints_def (q r : ℕ) :
    numNonCoordPoints q r = (∑ i ∈ Finset.range r, q ^ i) - r := rfl

/-- `Λ_q(2) = q - 1`. -/
theorem numNonCoordPoints_two_eq (q : ℕ) : numNonCoordPoints q 2 = q - 1 := by
  simp [numNonCoordPoints, Finset.sum_range_succ]
  omega

/-- `Λ_q(3) = q^2 + q - 2`. -/
theorem numNonCoordPoints_three_eq (q : ℕ) : numNonCoordPoints q 3 = q ^ 2 + q - 2 := by
  simp [numNonCoordPoints, Finset.sum_range_succ]
  omega

/-- Over a finite field `F` of size `q`, the subtype of non-coordinate points of `PG(r - 1, F)`
has cardinality `Λ_q(r)`. -/
theorem card_nonCoordPoints [Fintype F] (r : ℕ) :
    Nat.card { P : Projectivization F (Fin r → F) // ¬ isCoordPoint P } =
      numNonCoordPoints (Fintype.card F) r := by
  classical
  let : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  have htot : Fintype.card (Projectivization F (Fin r → F)) =
      ∑ i ∈ Finset.range r, Fintype.card F ^ i := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := F)]
    exact Projectivization.card_of_finrank (k := F) (V := Fin r → F)
      (by rw [Module.finrank_pi, Fintype.card_fin])
  let singleVec : Fin r → (Fin r → F) := fun i ↦ Pi.single i (1 : F)
  have hsingle_ne : ∀ i : Fin r, singleVec i ≠ 0 := by
    intro i h0
    have h1 : singleVec i i = (0 : Fin r → F) i := congr_fun h0 i
    simp [singleVec] at h1
  let coordSet : Finset (Projectivization F (Fin r → F)) :=
    Finset.univ.image fun i : Fin r ↦ Projectivization.mk F (singleVec i) (hsingle_ne i)
  have hcoord_card : coordSet.card = r := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      rcases (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h with ⟨a, ha⟩
      have h1 := congr_fun ha i₁
      by_contra hne
      simp [singleVec, hne] at h1
  have hmem_coord : ∀ P : Projectivization F (Fin r → F), P ∈ coordSet ↔ isCoordPoint P := by
    intro P
    simp only [coordSet, singleVec, Finset.mem_image, Finset.mem_univ, true_and, isCoordPoint]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, hsingle_ne i, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨i, rfl⟩
  rw [Nat.card_eq_fintype_card]
  have heq : Fintype.card { P : Projectivization F (Fin r → F) // ¬ isCoordPoint P } =
      (Finset.univ \ coordSet).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext P
    simp [hmem_coord P]
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
    htot, hcoord_card, numNonCoordPoints_def]

/-- Support `supp(f) = { i : Fin k | f (E i) ≠ 0 }` of `f` relative to basis `E`. -/
noncomputable def funSupp [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) :
    Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦ f (E i) ≠ 0

/-- Unfolding lemma for `funSupp`. -/
theorem funSupp_def [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) :
    funSupp E f = Finset.univ.filter fun i : Fin k ↦ f (E i) ≠ 0 := rfl

/-- Membership characterization for `funSupp`. -/
@[simp]
theorem mem_funSupp_iff [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) (i : Fin k) :
    i ∈ funSupp E f ↔ f (E i) ≠ 0 := by
  simp [funSupp_def]

/-- Projective image `Φ_E(f) = { ⟨f(E i)⟩ : i ∈ supp(f) } ⊆ PG(l - 1, F)`. -/
noncomputable def projImageSet [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) :
    Finset (Projectivization F (Fin l → F)) :=
  let : DecidableEq (Projectivization F (Fin l → F)) := Classical.decEq _
  (funSupp E f).attach.image fun i : { x : Fin k // x ∈ funSupp E f } ↦
    have hi : f (E i.1) ≠ 0 := (mem_funSupp_iff E f i.1).mp i.2
    Projectivization.mk F (f (E i.1)) hi

/-- Unfolding lemma for `projImageSet`. -/
theorem projImageSet_def [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) :
    projImageSet E f =
      let : DecidableEq (Projectivization F (Fin l → F)) := Classical.decEq _
      (funSupp E f).attach.image fun i : { x : Fin k // x ∈ funSupp E f } ↦
        have hi : f (E i.1) ≠ 0 := (mem_funSupp_iff E f i.1).mp i.2
        Projectivization.mk F (f (E i.1)) hi := rfl

/-- Membership characterization for `projImageSet`. -/
@[simp]
theorem mem_projImageSet_iff [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) (P : Projectivization F (Fin l → F)) :
    P ∈ projImageSet E f ↔
      ∃ (i : Fin k) (hi : f (E i) ≠ 0), Projectivization.mk F (f (E i)) hi = P := by
  classical
  simp only [projImageSet_def, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, (mem_funSupp_iff E f i).mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, (mem_funSupp_iff E f i).mpr hi⟩, rfl⟩

/-- Projective coordinate number `ν_E(f) = |Φ_E(f)|`. -/
noncomputable def projCoordNum [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) : ℕ :=
  (projImageSet E f).card

/-- Unfolding lemma for `projCoordNum`. -/
theorem projCoordNum_def [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) :
    projCoordNum E f = (projImageSet E f).card := rfl

/-- Remark `rem:projective-coordinate-invariance` (1): `ν_E(f)` depends only on `ker f`. -/
theorem projCoordNum_eq_of_ker_eq [DecidableEq F] {k l : ℕ} (E : Module.Basis (Fin k) F V)
    {f g : V →ₗ[F] (Fin l → F)} (hker : LinearMap.ker f = LinearMap.ker g) :
    projCoordNum E f = projCoordNum E g := by
  classical
  have hsupp : funSupp E f = funSupp E g := by
    ext i
    simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      ← LinearMap.mem_ker, hker]
  have hsame : ∀ (i j : Fin k) (hfi : f (E i) ≠ 0) (hfj : f (E j) ≠ 0)
      (hgi : g (E i) ≠ 0) (hgj : g (E j) ≠ 0),
      Projectivization.mk F (f (E i)) hfi = Projectivization.mk F (f (E j)) hfj ↔
      Projectivization.mk F (g (E i)) hgi = Projectivization.mk F (g (E j)) hgj := by
    intro i j hfi hfj hgi hgj
    rw [Projectivization.mk_eq_mk_iff, Projectivization.mk_eq_mk_iff]
    constructor
    · rintro ⟨a, ha⟩
      rw [Units.smul_def] at ha
      refine ⟨a, ?_⟩
      rw [Units.smul_def]
      have hmem : E i - (a : F) • E j ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, map_smul, ha, sub_self]
      rw [hker, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hmem
      exact hmem.symm
    · rintro ⟨a, ha⟩
      rw [Units.smul_def] at ha
      refine ⟨a, ?_⟩
      rw [Units.smul_def]
      have hmem : E i - (a : F) • E j ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, map_smul, ha, sub_self]
      rw [← hker, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hmem
      exact hmem.symm
  simp only [projCoordNum_def, projImageSet]
  refine Finset.card_bij
    (fun P hP ↦
      let i := (Finset.mem_image.mp hP).choose
      have hgi : g (E i.1) ≠ 0 := by
        set idx : Fin k := i.1
        have h : idx ∈ funSupp E f := i.2
        rw [hsupp] at h
        simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      Projectivization.mk F (g (E i.1)) hgi) ?_ ?_ ?_
  · intro P hP
    set i := (Finset.mem_image.mp hP).choose
    have hmem : i.1 ∈ funSupp E g := by
      set idx : Fin k := i.1
      have h : idx ∈ funSupp E f := i.2
      rwa [hsupp] at h
    exact Finset.mem_image.mpr ⟨⟨i.1, hmem⟩, Finset.mem_attach _ _, rfl⟩
  · intro P₁ hP₁ P₂ hP₂ heq
    have hi₁ := (Finset.mem_image.mp hP₁).choose_spec.2
    have hi₂ := (Finset.mem_image.mp hP₂).choose_spec.2
    rw [← hi₁, ← hi₂]
    exact (hsame _ _ _ _ _ _).mpr heq
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨j, _, rfl⟩
    have hfj : f (E j.1) ≠ 0 := by
      set idx : Fin k := j.1
      have hj : idx ∈ funSupp E g := j.2
      rw [← hsupp] at hj
      simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj
    have hmem_f : j.1 ∈ funSupp E f := by
      set idx : Fin k := j.1
      have hj : idx ∈ funSupp E g := j.2
      rwa [← hsupp] at hj
    have hP_mem : Projectivization.mk F (f (E j.1)) hfj ∈
        (funSupp E f).attach.image fun i : { x : Fin k // x ∈ funSupp E f } ↦
          have hi : f (E i.1) ≠ 0 := by
            have h := i.2
            simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact h
          Projectivization.mk F (f (E i.1)) hi :=
      Finset.mem_image.mpr ⟨⟨j.1, hmem_f⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨Projectivization.mk F (f (E j.1)) hfj, hP_mem, ?_⟩
    have hchoose := (Finset.mem_image.mp hP_mem).choose_spec.2
    exact (hsame _ _ _ _ _ _).mp hchoose

/-- Remark `rem:projective-coordinate-invariance` (2): monomially equivalent functions have
the same `ν_E(f)`. -/
theorem projCoordNum_eq_of_isMonomialEquivFun [DecidableEq F] {k l : ℕ}
    (E : Module.Basis (Fin k) F V) {f g : V →ₗ[F] (Fin l → F)}
    (hfg : IsMonomialEquivFun E f g) :
    projCoordNum E f = projCoordNum E g := by
  classical
  rcases hfg with ⟨u, σ, h⟩
  have hgi_eq : ∀ i : Fin k, g (E i) = (u i : F) • f (E (σ i)) := by
    intro i
    rw [h (E i)]
    have hvec : E.equivFun.symm (TauCeti.monomialEquiv u σ (E.equivFun (E i))) =
        (u i : F) • E (σ i) := by
      apply E.equivFun.injective
      rw [E.equivFun.apply_symm_apply]
      ext j
      simp only [TauCeti.monomialEquiv_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self,
        Finsupp.single_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = σ i
      · subst hji; simp
      · have hij : σ.symm j ≠ i := fun hσ ↦ hji (by rw [← hσ, Equiv.apply_symm_apply])
        simp [hij.symm, Ne.symm hji]
    rw [hvec, map_smul]
  simp only [projCoordNum_def, projImageSet]
  refine Finset.card_bij
    (fun P hP ↦
      let i := (Finset.mem_image.mp hP).choose
      have hgi : g (E (σ.symm i.1)) ≠ 0 := by
        set idx : Fin k := i.1
        have hi : idx ∈ funSupp E f := i.2
        simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hgi_eq (σ.symm idx), Equiv.apply_symm_apply]
        exact smul_ne_zero (Units.ne_zero _) hi
      Projectivization.mk F (g (E (σ.symm i.1))) hgi) ?_ ?_ ?_
  · intro P hP
    set i := (Finset.mem_image.mp hP).choose
    have hmem : σ.symm i.1 ∈ funSupp E g := by
      set idx : Fin k := i.1
      have hi : idx ∈ funSupp E f := i.2
      simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hgi_eq (σ.symm idx), Equiv.apply_symm_apply]
      exact smul_ne_zero (Units.ne_zero _) hi
    exact Finset.mem_image.mpr ⟨⟨σ.symm i.1, hmem⟩, Finset.mem_attach _ _, rfl⟩
  · intro P₁ hP₁ P₂ hP₂ heq
    have hi₁ := (Finset.mem_image.mp hP₁).choose_spec.2
    have hi₂ := (Finset.mem_image.mp hP₂).choose_spec.2
    rw [← hi₁, ← hi₂]
    rw [Projectivization.mk_eq_mk_iff] at heq ⊢
    rcases heq with ⟨a, ha⟩
    set i₁ := (Finset.mem_image.mp hP₁).choose
    set i₂ := (Finset.mem_image.mp hP₂).choose
    rw [Units.smul_def, hgi_eq (σ.symm i₁.1), hgi_eq (σ.symm i₂.1), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, smul_smul] at ha
    refine ⟨(u (σ.symm i₁.1))⁻¹ * a * u (σ.symm i₂.1), ?_⟩
    rw [Units.smul_def]
    have hmul := congrArg (fun x ↦ ((u (σ.symm i₁.1))⁻¹ : F) • x) ha
    simpa [smul_smul, mul_assoc] using hmul
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨j, _, rfl⟩
    have hfi : f (E (σ j.1)) ≠ 0 := by
      set idx : Fin k := j.1
      have hgj : idx ∈ funSupp E g := j.2
      simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hgj
      rw [hgi_eq idx] at hgj
      exact right_ne_zero_of_smul hgj
    have hmem : σ j.1 ∈ funSupp E f := by
      simp [funSupp, hfi]
    have hP_mem : Projectivization.mk F (f (E (σ j.1))) hfi ∈
        (funSupp E f).attach.image fun i : { x : Fin k // x ∈ funSupp E f } ↦
          have hi : f (E i.1) ≠ 0 := by
            have h := i.2
            simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact h
          Projectivization.mk F (f (E i.1)) hi :=
      Finset.mem_image.mpr ⟨⟨σ j.1, hmem⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨Projectivization.mk F (f (E (σ j.1))) hfi, hP_mem, ?_⟩
    have hchoose := (Finset.mem_image.mp hP_mem).choose_spec.2
    set i := (Finset.mem_image.mp hP_mem).choose
    rw [Projectivization.mk_eq_mk_iff] at hchoose ⊢
    rcases hchoose with ⟨a, ha⟩
    rw [Units.smul_def] at ha
    rw [hgi_eq (σ.symm i.1), Equiv.apply_symm_apply]
    refine ⟨u (σ.symm i.1) * a * (u j.1)⁻¹, ?_⟩
    rw [Units.smul_def, ← ha, hgi_eq j.1]
    simp [smul_smul, mul_assoc]

end ProjectiveInvariant

section DistanceThree

variable {F : Type*} [Field F] [Fintype F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- Proposition `prop:free-distance-three` (existence equivalence): for a surjective linear map
`f : V →ₗ[F] (Fin l → F)` (`1 ≤ l`) and `1 ≤ r`, there exists a linear encoding of redundancy `r`
with separation `≥ 3` iff `l ≤ Λ_q(r)`. -/
theorem exists_linearEncoding_three_iff_le_numNonCoordPoints [DecidableEq F] {k l : ℕ}
    (hk : Module.finrank F V = k) {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f)
    (hl : 1 ≤ l) {r : ℕ} (hr : 1 ≤ r) :
    (∃ Enc : V →ₗ[F] (Fin (k + r) → F), IsEncoding Enc ∧ (3 : ℕ∞) ≤ funcSepDist Enc f) ↔
      l ≤ numNonCoordPoints (Fintype.card F) r := by
  classical
  let : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  have h3 : (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) := by norm_num
  rw [h3, exists_linearEncoding_sep_iff_hasLinearCodeParams hk hf (by omega) r,
    TauCeti.hasLinearCodeParams_iff]
  constructor
  · rintro ⟨C, hdim, hdist⟩
    obtain ⟨H₀, hH₀, _⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
    have hsub : Fintype.card (Fin (r + l)) - Module.finrank F C = r := by
      rw [Fintype.card_fin, hdim]
      omega
    let H : Matrix (Fin r) (Fin (r + l)) F := H₀.submatrix (finCongr hsub.symm) id
    have hH : C.IsParityCheckMatrix H := by
      rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem] at hH₀ ⊢
      intro x
      rw [hH₀ x]
      constructor
      · intro hx0
        ext i
        simpa [H, Matrix.mulVec, dotProduct] using congr_fun hx0 (finCongr hsub.symm i)
      · intro hx0
        ext i
        have hi := congr_fun hx0 (finCongr hsub i)
        simpa [H, Matrix.mulVec, dotProduct] using hi
    have hC : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    obtain ⟨c₀, hc₀C, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    have hd_min : 3 ≤ (C : Set (Fin (r + l) → F)).hammingMinDist := by
      rw [Set.hammingMinDist_def]
      refine le_csInf
        ⟨hammingNorm c₀, c₀, hc₀C, 0, C.zero_mem, hc₀0, by simp [hammingDist_zero_right]⟩ ?_
      rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
      rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add]
      exact hdist (x - y) (C.sub_mem hx hy) (sub_ne_zero.mpr hxy)
    obtain ⟨hcol, hinj⟩ :=
      (TauCeti.LinearCode.three_le_hammingMinDist_iff_projectivization_injective hC hH).mp hd_min
    have hcard_le : r + l ≤ Fintype.card (Projectivization F (Fin r → F)) := by
      simpa using Fintype.card_le_of_injective _ hinj
    have hcard_pg : Fintype.card (Projectivization F (Fin r → F)) =
        ∑ i ∈ Finset.range r, Fintype.card F ^ i := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := F)]
      exact Projectivization.card_of_finrank (k := F) (V := Fin r → F)
        (by rw [Module.finrank_pi, Fintype.card_fin])
    rw [numNonCoordPoints_def]
    omega
  · intro hle
    have hcard_noncoord : l ≤ Fintype.card
        { P : Projectivization F (Fin r → F) // ¬ isCoordPoint P } := by
      rw [← Nat.card_eq_fintype_card, card_nonCoordPoints]
      exact hle
    let ι_nc : Fin l → { P : Projectivization F (Fin r → F) // ¬ isCoordPoint P } :=
      fun j ↦ (Fintype.equivFin { P : Projectivization F (Fin r → F) // ¬ isCoordPoint P }).symm
        (Fin.castLE hcard_noncoord j)
    have hι_inj : Function.Injective ι_nc :=
      (Fintype.equivFin _).symm.injective.comp (Fin.castLE_injective hcard_noncoord)
    let H : Matrix (Fin r) (Fin (r + l)) F :=
      Matrix.of fun row col ↦
        Fin.addCases (fun i ↦ (Pi.single i (1 : F) : Fin r → F) row)
          (fun j ↦ (ι_nc j).1.rep row) col
    let C : TauCeti.LinearCode F (Fin (r + l)) := H.checkedBy
    have hsurj : Function.Surjective H.mulVecLin := by
      intro y
      refine ⟨Fin.append y 0, ?_⟩
      ext row
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
        Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero, H, Matrix.of_apply, Fin.addCases_left, Pi.single_apply]
      simp
    have hC_eq : (C : Submodule F (Fin (r + l) → F)) = LinearMap.ker H.mulVecLin := by
      ext x
      have hH_mem := TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp
        (Matrix.isParityCheckMatrix_checkedBy H) x
      rw [hH_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hdim : Module.finrank F C = l := by
      have hrk := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_fin, Fintype.card_fin, ← hC_eq] at hrk
      omega
    have hC : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    have hH : C.IsParityCheckMatrix H := Matrix.isParityCheckMatrix_checkedBy H
    have hcol : ∀ col : Fin (r + l), H.col col ≠ 0 := by
      intro col
      refine Fin.addCases ?_ ?_ col
      · intro i h0
        have h1 := congr_fun h0 i
        simp [H, Matrix.col_apply, Pi.single_apply] at h1
      · intro j h0
        have heq : H.col (Fin.natAdd r j) = (ι_nc j).1.rep := by
          ext row; simp [H, Matrix.col_apply]
        rw [heq] at h0
        exact (ι_nc j).1.rep_ne_zero h0
    have hinj : Function.Injective fun col : Fin (r + l) ↦
        Projectivization.mk F (H.col col) (hcol col) := by
      intro c₁ c₂ heq
      revert c₁ c₂
      refine Fin.addCases ?_ ?_
      · intro i₁
        refine Fin.addCases ?_ ?_
        · intro i₂ heq
          dsimp only at heq
          rcases (Projectivization.mk_eq_mk_iff F _ _ _ _).mp heq with ⟨a, ha⟩
          have h1 := congr_fun ha i₁
          by_contra hne
          have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
          have hcol1 : H.col (Fin.castAdd l i₁) i₁ = 1 := by
            change H i₁ (Fin.castAdd l i₁) = 1
            simp [H]
          have hcol2 : H.col (Fin.castAdd l i₂) i₁ = 0 := by
            change H i₁ (Fin.castAdd l i₂) = 0
            simp [H, Pi.single_apply, hi]
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hcol1, hcol2, mul_zero] at h1
          exact zero_ne_one h1
        · intro j₂ heq
          dsimp only at heq
          exfalso
          have hcoord : isCoordPoint (Projectivization.mk F (H.col (Fin.castAdd l i₁))
              (hcol (Fin.castAdd l i₁))) := by
            have heq_col : H.col (Fin.castAdd l i₁) = (Pi.single i₁ (1 : F) : Fin r → F) := by
              ext row; simp [H, Matrix.col_apply]
            have hsne : (Pi.single i₁ (1 : F) : Fin r → F) ≠ 0 := heq_col ▸ hcol (Fin.castAdd l i₁)
            have hmk_eq : Projectivization.mk F (H.col (Fin.castAdd l i₁))
                (hcol (Fin.castAdd l i₁)) =
                Projectivization.mk F (Pi.single i₁ (1 : F)) hsne := by
              simp [heq_col]
            rw [hmk_eq]
            exact isCoordPoint_mk_single i₁ hsne
          rw [heq] at hcoord
          have hnc : Projectivization.mk F (H.col (Fin.natAdd r j₂))
              (hcol (Fin.natAdd r j₂)) = (ι_nc j₂).1 := by
            have heq_col : H.col (Fin.natAdd r j₂) = (ι_nc j₂).1.rep := by
              ext row; simp [H, Matrix.col_apply]
            simp [heq_col, Projectivization.mk_rep]
          rw [hnc] at hcoord
          exact (ι_nc j₂).2 hcoord
      · intro j₁
        refine Fin.addCases ?_ ?_
        · intro i₂ heq
          dsimp only at heq
          exfalso
          have hcoord : isCoordPoint (Projectivization.mk F (H.col (Fin.castAdd l i₂))
              (hcol (Fin.castAdd l i₂))) := by
            have heq_col : H.col (Fin.castAdd l i₂) = (Pi.single i₂ (1 : F) : Fin r → F) := by
              ext row; simp [H, Matrix.col_apply]
            have hsne : (Pi.single i₂ (1 : F) : Fin r → F) ≠ 0 := heq_col ▸ hcol (Fin.castAdd l i₂)
            have hmk_eq : Projectivization.mk F (H.col (Fin.castAdd l i₂))
                (hcol (Fin.castAdd l i₂)) =
                Projectivization.mk F (Pi.single i₂ (1 : F)) hsne := by
              simp [heq_col]
            rw [hmk_eq]
            exact isCoordPoint_mk_single i₂ hsne
          rw [← heq] at hcoord
          have hnc : Projectivization.mk F (H.col (Fin.natAdd r j₁))
              (hcol (Fin.natAdd r j₁)) = (ι_nc j₁).1 := by
            have heq_col : H.col (Fin.natAdd r j₁) = (ι_nc j₁).1.rep := by
              ext row; simp [H, Matrix.col_apply]
            simp [heq_col, Projectivization.mk_rep]
          rw [hnc] at hcoord
          exact (ι_nc j₁).2 hcoord
        · intro j₂ heq
          dsimp only at heq
          have hnc₁ : Projectivization.mk F (H.col (Fin.natAdd r j₁))
              (hcol (Fin.natAdd r j₁)) = (ι_nc j₁).1 := by
            have heq_col : H.col (Fin.natAdd r j₁) = (ι_nc j₁).1.rep := by
              ext row; simp [H, Matrix.col_apply]
            simp [heq_col, Projectivization.mk_rep]
          have hnc₂ : Projectivization.mk F (H.col (Fin.natAdd r j₂))
              (hcol (Fin.natAdd r j₂)) = (ι_nc j₂).1 := by
            have heq_col : H.col (Fin.natAdd r j₂) = (ι_nc j₂).1.rep := by
              ext row; simp [H, Matrix.col_apply]
            simp [heq_col, Projectivization.mk_rep]
          rw [hnc₁, hnc₂] at heq
          have hj : j₁ = j₂ := hι_inj (Subtype.ext heq)
          rw [hj]
    have hd_min : 3 ≤ (C : Set (Fin (r + l) → F)).hammingMinDist :=
      (TauCeti.LinearCode.three_le_hammingMinDist_iff_projectivization_injective hC hH).mpr
        ⟨hcol, hinj⟩
    refine ⟨C, hdim, fun c hc hc0 ↦ ?_⟩
    have hle_dist := Set.hammingMinDist_le hc C.zero_mem hc0
    rw [hammingDist_zero_right] at hle_dist
    omega

/-- Proposition `prop:free-distance-three`:
`r_f^{free,lin}(3) = min { r ≥ 1 : l ≤ Λ_q(r) }`. -/
theorem optFreeLinRedundancy_three_eq [DecidableEq F] {k l : ℕ}
    (hk : Module.finrank F V = k) {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f)
    (hl : 1 ≤ l) :
    optFreeLinRedundancy (k := k) f 3 =
      sInf { r : ℕ | 1 ≤ r ∧ l ≤ numNonCoordPoints (Fintype.card F) r } := by
  have h3 : (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) := by norm_num
  have heq_set : { r : ℕ | ∃ Enc : V →ₗ[F] (Fin (k + r) → F),
      IsEncoding Enc ∧ ((3 : ℕ) : ℕ∞) ≤ funcSepDist Enc f } =
      { r : ℕ | 1 ≤ r ∧ l ≤ numNonCoordPoints (Fintype.card F) r } := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Enc, hEnc, hsep⟩
      have hr : 1 ≤ r := by
        have hsing := (redundancy_ge_sub_one_and_griesmerBound_le hk hf hl (by omega) hEnc hsep).1
        omega
      rw [← h3] at hsep
      exact ⟨hr, (exists_linearEncoding_three_iff_le_numNonCoordPoints hk hf hl hr).mp
        ⟨Enc, hEnc, hsep⟩⟩
    · rintro ⟨hr, hle⟩
      rw [← h3]
      exact (exists_linearEncoding_three_iff_le_numNonCoordPoints hk hf hl hr).mpr hle
  simp only [optFreeLinRedundancy_def, heq_set]

omit [Fintype F] [Module.Finite F V] in
/-- Lemma `lem:distance-three-rows`: if a systematic linear encoding `Enc(v) = ([v]_E, [v]_E P)`
has `δ_Enc(f) ≥ 3`, then for all `i, j ∈ supp(f)`: (1) `wt(p_i) ≥ 2` (so `⟨p_i⟩` is a
non-coordinate point), and (2) `⟨f_i⟩ ≠ ⟨f_j⟩ → ⟨p_i⟩ ≠ ⟨p_j⟩`. -/
theorem row_parity_conditions_of_three_le_funcSepDist [DecidableEq F] {k l r : ℕ}
    (E : Module.Basis (Fin k) F V) (f : V →ₗ[F] (Fin l → F)) (P : Matrix (Fin k) (Fin r) F)
    {Enc : V →ₗ[F] (Fin (k + r) → F)}
    (hEnc : ∀ v : V, Enc v = Fin.append (E.equivFun v) (E.equivFun v ᵥ* P))
    (hsep : (3 : ℕ∞) ≤ funcSepDist Enc f) :
    (∀ i ∈ funSupp E f,
      2 ≤ hammingNorm (P.row i) ∧
        ∃ hp : P.row i ≠ 0, ¬ isCoordPoint (Projectivization.mk F (P.row i) hp)) ∧
    (∀ i ∈ funSupp E f, ∀ j ∈ funSupp E f,
      ∀ (hfi : f (E i) ≠ 0) (hfj : f (E j) ≠ 0)
        (hpi : P.row i ≠ 0) (hpj : P.row j ≠ 0),
        Projectivization.mk F (f (E i)) hfi ≠ Projectivization.mk F (f (E j)) hfj →
        Projectivization.mk F (P.row i) hpi ≠ Projectivization.mk F (P.row j) hpj) := by
  classical
  have h3 : (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) := by norm_num
  rw [h3, le_funcSepDist_iff _ _ 3] at hsep
  have hrow_wt : ∀ i ∈ funSupp E f, 2 ≤ hammingNorm (P.row i) := by
    intro i hi
    have hfi : f (E i) ≠ 0 := by
      simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    have hne0 : f (E i) ≠ f 0 := by simpa using hfi
    have hdist := hsep (E i) 0 hne0
    rw [hEnc (E i), hEnc 0, map_zero, Matrix.zero_vecMul, hammingDist_append,
      hammingDist_zero_right, hammingDist_zero_right] at hdist
    have h1 : hammingNorm (E.equivFun (E i)) = 1 := by
      have heq_single : E.equivFun (E i) = (Pi.single i (1 : F) : Fin k → F) := by
        ext x; simp [Pi.single_apply, eq_comm]
      rw [heq_single]
      have hsupp : Finset.univ.filter
          (fun x : Fin k ↦ (Pi.single i (1 : F) : Fin k → F) x ≠ 0) = {i} := by
        ext x; simp [Pi.single_apply, eq_comm]
      rw [hammingNorm, hsupp, Finset.card_singleton]
    have hP_row : E.equivFun (E i) ᵥ* P = P.row i := by
      ext col
      simp [Matrix.vecMul, dotProduct]
    rw [h1, hP_row] at hdist
    omega
  refine ⟨?_, ?_⟩
  · intro i hi
    have hw2 := hrow_wt i hi
    have hp0 : P.row i ≠ 0 := hammingNorm_pos_iff.mp (by omega)
    exact ⟨hw2, hp0, (not_isCoordPoint_mk_iff_two_le_hammingNorm hp0).mpr hw2⟩
  · intro i hi j hj hfi hfj hpi hpj hproj_f hproj_p
    have hij : i ≠ j := fun h ↦ hproj_f (by subst h; rfl)
    rcases (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hproj_p with ⟨a, ha⟩
    rw [Units.smul_def] at ha
    let w : V := E i - (a : F) • E j
    have hfw : f w ≠ 0 := by
      intro h0
      apply hproj_f
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨a, ?_⟩
      rw [Units.smul_def]
      have hsub : f (E i) - (a : F) • f (E j) = 0 := by
        simpa [w] using h0
      exact (sub_eq_zero.mp hsub).symm
    have hne0 : f w ≠ f 0 := by simpa using hfw
    have hdist := hsep w 0 hne0
    rw [hEnc w, hEnc 0, map_zero, Matrix.zero_vecMul, hammingDist_append,
      hammingDist_zero_right, hammingDist_zero_right] at hdist
    have hEw : E.equivFun w =
        (Pi.single i (1 : F) : Fin k → F) - (a : F) • (Pi.single j (1 : F) : Fin k → F) := by
      ext x
      simp [w, Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hnorm_Ew : hammingNorm (E.equivFun w) ≤ 2 := by
      rw [hEw]
      simp only [hammingNorm]
      have hsub : Finset.univ.filter
          (fun x : Fin k ↦ ((Pi.single i (1 : F) : Fin k → F) -
            (a : F) • (Pi.single j (1 : F) : Fin k → F)) x ≠ 0) ⊆ ({i, j} : Finset (Fin k)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul, ne_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        apply hx
        simp [hnot.1, hnot.2]
      calc
        _ ≤ ({i, j} : Finset (Fin k)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hPw : E.equivFun w ᵥ* P = 0 := by
      ext col
      have hcol := congr_fun ha col
      simp only [Pi.smul_apply, Matrix.row_apply, smul_eq_mul] at hcol
      simp only [hEw, Matrix.vecMul, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, Pi.zero_apply]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
          ((if x = i then (1 : F) else 0) - (a : F) * if x = j then 1 else 0) * P x col = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_erase] at hx
        simp [hx.2.1, hx.1]
      rw [hrest]
      simp [hij, hij.symm, hcol]
    rw [hPw, hammingNorm_zero, add_zero] at hdist
    omega

omit [Module.Finite F V] in
/-- Theorem `thm:systematic-distance-three` (existence equivalence): for a linear map
`f : V →ₗ[F] (Fin l → F)` and redundancy `r`, there exists a systematic linear encoding of
redundancy `r` with separation `≥ 3` iff `ν_E(f) ≤ Λ_q(r)`. -/
theorem exists_sysLinearEncoding_three_iff_projCoordNum_le [DecidableEq F] {k l r : ℕ}
    (E : Module.Basis (Fin k) F V) (f : V →ₗ[F] (Fin l → F)) :
    (∃ Enc : V →ₗ[F] (Fin (k + r) → F),
      IsEncoding Enc ∧ IsSystematic E Enc ∧ (3 : ℕ∞) ≤ funcSepDist Enc f) ↔
      projCoordNum E f ≤ numNonCoordPoints (Fintype.card F) r := by
  classical
  let : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  have hmem_image_iff : ∀ L : projImageSet E f,
      ∃ i : { i : Fin k // i ∈ funSupp E f },
        have hi : f (E i.1) ≠ 0 := by
          have h := i.2
          simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        Projectivization.mk F (f (E i.1)) hi = L.1 := by
    intro L
    have hL := L.2
    dsimp only [projImageSet] at hL
    simp only [Finset.mem_image, Finset.mem_attach, true_and] at hL
    exact hL
  let repIdx : projImageSet E f → { i : Fin k // i ∈ funSupp E f } :=
    fun L ↦ (hmem_image_iff L).choose
  have hrep_ne : ∀ L : projImageSet E f, f (E (repIdx L).1) ≠ 0 := by
    intro L
    have h := (repIdx L).2
    simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  have hrepIdx : ∀ L : projImageSet E f,
      Projectivization.mk F (f (E (repIdx L).1)) (hrep_ne L) = L.1 :=
    fun L ↦ (hmem_image_iff L).choose_spec
  constructor
  · rintro ⟨Enc, _, hSys, hsep⟩
    obtain ⟨P, hP⟩ := (isSystematic_linear_iff_exists_parityMatrix E Enc).mp hSys
    have hEnc_eq : ∀ v : V, Enc v = Fin.append (E.equivFun v) (E.equivFun v ᵥ* P) := by
      intro v
      rw [← equivFun_vecMul_genMatrix E Enc v, hP]
      ext idx
      refine Fin.addCases ?_ ?_ idx
      · intro j
        simp [Fin.append_left, Matrix.vecMul, dotProduct, Matrix.one_apply]
      · intro j
        simp [Fin.append_right, Matrix.vecMul, dotProduct]
    have hcond := row_parity_conditions_of_three_le_funcSepDist E f P hEnc_eq hsep
    let psi : projImageSet E f → { Q : Projectivization F (Fin r → F) // ¬ isCoordPoint Q } :=
      fun L ↦
        let hrow := (hcond.1 (repIdx L).1 (repIdx L).2).2
        ⟨Projectivization.mk F (P.row (repIdx L).1) hrow.choose, hrow.choose_spec⟩
    have hpsi_inj : Function.Injective psi := by
      intro L₁ L₂ heq
      have heq_val : (psi L₁).1 = (psi L₂).1 := congrArg Subtype.val heq
      by_contra hne
      have hproj_f : Projectivization.mk F (f (E (repIdx L₁).1)) (hrep_ne L₁) ≠
          Projectivization.mk F (f (E (repIdx L₂).1)) (hrep_ne L₂) := by
        rw [hrepIdx L₁, hrepIdx L₂]
        exact Subtype.coe_ne_coe.mpr hne
      exact hcond.2 (repIdx L₁).1 (repIdx L₁).2 (repIdx L₂).1 (repIdx L₂).2 _ _ _ _
        hproj_f heq_val
    have hcard_le : (projImageSet E f).card ≤
        Fintype.card { Q : Projectivization F (Fin r → F) // ¬ isCoordPoint Q } := by
      simpa using Fintype.card_le_of_injective psi hpsi_inj
    rw [← Nat.card_eq_fintype_card, card_nonCoordPoints] at hcard_le
    exact hcard_le
  · intro hle
    have hcard_nc : Fintype.card (projImageSet E f) ≤
        Fintype.card { Q : Projectivization F (Fin r → F) // ¬ isCoordPoint Q } := by
      rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, card_nonCoordPoints]
      exact hle
    let gamma : projImageSet E f → { Q : Projectivization F (Fin r → F) // ¬ isCoordPoint Q } :=
      fun L ↦ (Fintype.equivFin { Q : Projectivization F (Fin r → F) // ¬ isCoordPoint Q }).symm
        (Fin.castLE hcard_nc (Fintype.equivFin (projImageSet E f) L))
    have hgamma_inj : Function.Injective gamma :=
      (Fintype.equivFin _).symm.injective.comp
        ((Fin.castLE_injective hcard_nc).comp (Fintype.equivFin _).injective)
    have hsupp_ne : ∀ {i : Fin k} (hi : i ∈ funSupp E f), f (E i) ≠ 0 := by
      intro i hi
      simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    have hsupp_mem : ∀ {i : Fin k} (hi : i ∈ funSupp E f),
        Projectivization.mk F (f (E i)) (hsupp_ne hi) ∈ projImageSet E f := by
      intro i hi
      dsimp only [projImageSet]
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
      exact ⟨⟨i, hi⟩, rfl⟩
    have hscale : ∀ (i : Fin k) (hi : i ∈ funSupp E f),
        ∃ c : Fˣ,
          let L : projImageSet E f := ⟨Projectivization.mk F (f (E i)) (hsupp_ne hi),
            hsupp_mem hi⟩
          f (E i) = (c : F) • f (E (repIdx L).1) := by
      intro i hi
      let L : projImageSet E f := ⟨Projectivization.mk F (f (E i)) (hsupp_ne hi),
        hsupp_mem hi⟩
      have heqL : Projectivization.mk F (f (E i)) (hsupp_ne hi) =
          Projectivization.mk F (f (E (repIdx L).1)) (hrep_ne L) := by
        rw [hrepIdx L]
      rcases (Projectivization.mk_eq_mk_iff F _ _ _ _).mp heqL with ⟨a, ha⟩
      rw [Units.smul_def] at ha
      exact ⟨a, ha.symm⟩
    let P : Matrix (Fin k) (Fin r) F :=
      Matrix.of fun i col ↦
        if hi : i ∈ funSupp E f then
          let L : projImageSet E f := ⟨Projectivization.mk F (f (E i)) (hsupp_ne hi),
            hsupp_mem hi⟩
          ((hscale i hi).choose : F) * (gamma L).1.rep col
        else 0
    have hP_row_supp : ∀ (i : Fin k) (hi : i ∈ funSupp E f),
        let L : projImageSet E f := ⟨Projectivization.mk F (f (E i)) (hsupp_ne hi),
          hsupp_mem hi⟩
        P.row i = ((hscale i hi).choose : F) • (gamma L).1.rep := by
      intro i hi
      ext col
      simp only [P, Matrix.row_apply, Matrix.of_apply, dite_eq_left hi, Pi.smul_apply,
        smul_eq_mul]
    have hP_row_not_supp : ∀ (i : Fin k), i ∉ funSupp E f → P.row i = 0 := by
      intro i hi
      ext col
      simp only [P, Matrix.row_apply, Matrix.of_apply, dite_eq_right hi, Pi.zero_apply]
    let Enc : V →ₗ[F] (Fin (k + r) → F) :=
      { toFun := fun v ↦ Fin.append (E.equivFun v) (E.equivFun v ᵥ* P)
        map_add' := fun u v ↦ by
          rw [map_add, Matrix.add_vecMul]
          ext idx
          refine Fin.addCases ?_ ?_ idx
          · intro i; simp [Fin.append_left]
          · intro j; simp [Fin.append_right]
        map_smul' := fun c v ↦ by
          rw [map_smul, RingHom.id_apply, Matrix.smul_vecMul]
          ext idx
          refine Fin.addCases ?_ ?_ idx
          · intro i; simp [Fin.append_left]
          · intro j; simp [Fin.append_right] }
    have hSys : IsSystematic E Enc := ⟨fun v ↦ E.equivFun v ᵥ* P, fun _ ↦ rfl⟩
    refine ⟨Enc, hSys.isEncoding, hSys, ?_⟩
    have h3 : (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) := by norm_num
    rw [h3, le_funcSepDist_iff _ _ 3]
    intro u v huv
    let w : V := u - v
    have hfw : f w ≠ 0 := by
      rw [map_sub, sub_ne_zero]; exact huv
    have hw_ne : w ≠ 0 := fun h ↦ hfw (by simp [h])
    have hcoord_ne : E.equivFun w ≠ 0 :=
      fun h ↦ hw_ne (E.equivFun.injective (h.trans (map_zero _).symm))
    have hnorm_pos : 1 ≤ hammingNorm (E.equivFun w) := hammingNorm_pos_iff.mpr hcoord_ne
    have hdist_eq : hammingDist (Enc u) (Enc v) =
        hammingNorm (E.equivFun w) + hammingNorm (E.equivFun w ᵥ* P) := by
      rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add, ← map_sub]
      change hammingNorm (Fin.append (E.equivFun w) (E.equivFun w ᵥ* P)) = _
      rw [hammingNorm_append]
    by_cases hge3 : 3 ≤ hammingNorm (E.equivFun w)
    · omega
    · by_cases hnorm1 : hammingNorm (E.equivFun w) = 1
      · rw [hammingNorm, Finset.card_eq_one] at hnorm1
        rcases hnorm1 with ⟨i₀, hi₀⟩
        have hw_span : w = E.equivFun w i₀ • E i₀ := by
          have hv : w = ∑ i : Fin k, E.equivFun w i • E i := by
            simp only [Module.Basis.equivFun_apply]
            exact (E.sum_repr w).symm
          rw [hv, ← Finset.sum_subset (Finset.subset_univ {i₀})]
          · simp
          · intro i _ hi_not
            have hmem : i ∉ Finset.univ.filter (fun x : Fin k ↦ E.equivFun w x ≠ 0) := by
              rwa [hi₀]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
            simp [hmem]
        have hci₀ : E.equivFun w i₀ ≠ 0 := by
          have hmem : i₀ ∈ Finset.univ.filter (fun x : Fin k ↦ E.equivFun w x ≠ 0) := by
            rw [hi₀]; exact Finset.mem_singleton_self i₀
          exact (Finset.mem_filter.mp hmem).2
        have hi₀_supp : i₀ ∈ funSupp E f := by
          simp only [funSupp, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h0
          apply hfw
          rw [hw_span, map_smul, h0, smul_zero]
        let L₀ : projImageSet E f :=
          ⟨Projectivization.mk F (f (E i₀)) (hsupp_ne hi₀_supp), hsupp_mem hi₀_supp⟩
        have hPw : E.equivFun w ᵥ* P =
            (E.equivFun w i₀ * ((hscale i₀ hi₀_supp).choose : F)) • (gamma L₀).1.rep := by
          ext col
          have hrow := congr_fun (hP_row_supp i₀ hi₀_supp) col
          simp only [Matrix.row_apply, Pi.smul_apply, smul_eq_mul] at hrow
          simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.sum_subset (Finset.subset_univ {i₀})]
          · simp only [Finset.sum_singleton, hrow]
            ring
          · intro i _ hi_not
            have hmem : i ∉ Finset.univ.filter (fun x : Fin k ↦ E.equivFun w x ≠ 0) := by
              rwa [hi₀]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
            simp [hmem]
        have hscal_ne : E.equivFun w i₀ * ((hscale i₀ hi₀_supp).choose : F) ≠ 0 :=
          mul_ne_zero hci₀ (Units.ne_zero _)
        have hnorm_rep : 2 ≤ hammingNorm (gamma L₀).1.rep := by
          have hnc := (gamma L₀).2
          rw [← Projectivization.mk_rep (gamma L₀).1,
            not_isCoordPoint_mk_iff_two_le_hammingNorm] at hnc
          exact hnc
        have hnorm_Pw : 2 ≤ hammingNorm (E.equivFun w ᵥ* P) := by
          rw [hPw]
          have heq_n : hammingNorm
              ((E.equivFun w i₀ * ((hscale i₀ hi₀_supp).choose : F)) • (gamma L₀).1.rep) =
              hammingNorm (gamma L₀).1.rep := by
            simp only [hammingNorm]
            congr 1
            ext col
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul,
              ne_eq, mul_eq_zero, hscal_ne, false_or]
          rwa [heq_n]
        omega
      · have hnorm2 : hammingNorm (E.equivFun w) = 2 := by omega
        rw [hammingNorm, Finset.card_eq_two] at hnorm2
        rcases hnorm2 with ⟨i, j, hij, hij_set⟩
        have hw_span : w = E.equivFun w i • E i + E.equivFun w j • E j := by
          have hv : w = ∑ x : Fin k, E.equivFun w x • E x := by
            simp only [Module.Basis.equivFun_apply]
            exact (E.sum_repr w).symm
          conv_lhs => rw [hv]
          rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
          · rw [Finset.sum_pair hij]
          · intro x _ hx_not
            have hmem : x ∉ Finset.univ.filter (fun y : Fin k ↦ E.equivFun w y ≠ 0) := by
              rwa [hij_set]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
            simp [hmem]
        have hPw_sum : E.equivFun w ᵥ* P =
            E.equivFun w i • P.row i + E.equivFun w j • P.row j := by
          ext col
          simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, Matrix.row_apply,
            smul_eq_mul]
          rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
          · rw [Finset.sum_pair hij]
          · intro x _ hx_not
            have hmem : x ∉ Finset.univ.filter (fun y : Fin k ↦ E.equivFun w y ≠ 0) := by
              rwa [hij_set]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
            simp [hmem]
        have hPw_ne : E.equivFun w ᵥ* P ≠ 0 := by
          by_cases hi_supp : i ∈ funSupp E f
          · by_cases hj_supp : j ∈ funSupp E f
            · let Li : projImageSet E f :=
                ⟨Projectivization.mk F (f (E i)) (hsupp_ne hi_supp), hsupp_mem hi_supp⟩
              let Lj : projImageSet E f :=
                ⟨Projectivization.mk F (f (E j)) (hsupp_ne hj_supp), hsupp_mem hj_supp⟩
              by_cases hL_eq : Li = Lj
              · have hrep_val : (repIdx Li).1 = (repIdx Lj).1 :=
                  congrArg (fun L : projImageSet E f ↦ (repIdx L).1) hL_eq
                have hfi_s : f (E i) =
                    ((hscale i hi_supp).choose : F) • f (E (repIdx Li).1) :=
                  (hscale i hi_supp).choose_spec
                have hfj_s : f (E j) =
                    ((hscale j hj_supp).choose : F) • f (E (repIdx Lj).1) :=
                  (hscale j hj_supp).choose_spec
                have hcomb_ne : E.equivFun w i * ((hscale i hi_supp).choose : F) +
                    E.equivFun w j * ((hscale j hj_supp).choose : F) ≠ 0 := by
                  intro h0
                  apply hfw
                  rw [hw_span, map_add, map_smul, map_smul, hfi_s, hfj_s, hrep_val,
                    smul_smul, smul_smul, ← add_smul, h0, zero_smul]
                have hgam_eq : (gamma Li).1.rep = (gamma Lj).1.rep := by
                  rw [hL_eq]
                rw [hPw_sum, hP_row_supp i hi_supp, hP_row_supp j hj_supp]
                dsimp [Li, Lj] at hgam_eq ⊢
                rw [hgam_eq, smul_smul, smul_smul, ← add_smul]
                exact smul_ne_zero hcomb_ne (gamma Lj).1.rep_ne_zero
              · have hci : E.equivFun w i ≠ 0 := by
                  have hmem : i ∈ Finset.univ.filter (fun y : Fin k ↦ E.equivFun w y ≠ 0) := by
                    rw [hij_set]; simp
                  exact (Finset.mem_filter.mp hmem).2
                have hcj : E.equivFun w j ≠ 0 := by
                  have hmem : j ∈ Finset.univ.filter (fun y : Fin k ↦ E.equivFun w y ≠ 0) := by
                    rw [hij_set]; simp
                  exact (Finset.mem_filter.mp hmem).2
                rw [hPw_sum, hP_row_supp i hi_supp, hP_row_supp j hj_supp, smul_smul, smul_smul]
                intro h0
                apply hL_eq
                apply hgamma_inj
                apply Subtype.ext
                rw [← Projectivization.mk_rep (gamma Li).1,
                  ← Projectivization.mk_rep (gamma Lj).1, Projectivization.mk_eq_mk_iff]
                set s₁ : F := E.equivFun w i * ((hscale i hi_supp).choose : F)
                set s₂ : F := E.equivFun w j * ((hscale j hj_supp).choose : F)
                set v₁ : Fin r → F := (gamma Li).1.rep
                set v₂ : Fin r → F := (gamma Lj).1.rep
                have hscal_i : s₁ ≠ 0 := mul_ne_zero hci (Units.ne_zero _)
                have hscal_j : s₂ ≠ 0 := mul_ne_zero hcj (Units.ne_zero _)
                have heq_vec : s₁ • v₁ = (-s₂) • v₂ := by
                  rw [neg_smul]
                  exact eq_neg_of_add_eq_zero_left h0
                refine ⟨Units.mk0 ((-s₂) * s₁⁻¹)
                  (mul_ne_zero (neg_ne_zero.mpr hscal_j) (inv_ne_zero hscal_i)), ?_⟩
                rw [Units.smul_def]
                calc
                  ((-s₂) * s₁⁻¹) • v₂ = s₁⁻¹ • ((-s₂) • v₂) := by rw [smul_smul, mul_comm]
                  _ = s₁⁻¹ • (s₁ • v₁) := by rw [← heq_vec]
                  _ = (s₁⁻¹ * s₁) • v₁ := by rw [smul_smul]
                  _ = v₁ := by rw [inv_mul_cancel₀ hscal_i, one_smul]
            · have hci : E.equivFun w i ≠ 0 := by
                have hmem : i ∈ Finset.univ.filter (fun y : Fin k ↦ E.equivFun w y ≠ 0) := by
                  rw [hij_set]; simp
                exact (Finset.mem_filter.mp hmem).2
              rw [hPw_sum, hP_row_not_supp j hj_supp, smul_zero, add_zero, hP_row_supp i hi_supp,
                smul_smul]
              exact smul_ne_zero (mul_ne_zero hci (Units.ne_zero _)) (gamma _).1.rep_ne_zero
          · have hj_supp : j ∈ funSupp E f := by
              by_contra hj_not
              apply hfw
              have hfi0 : f (E i) = 0 := by
                simpa [funSupp] using hi_supp
              have hfj0 : f (E j) = 0 := by
                simpa [funSupp] using hj_not
              rw [hw_span, map_add, map_smul, map_smul, hfi0, hfj0, smul_zero, smul_zero,
                add_zero]
            have hcj : E.equivFun w j ≠ 0 := by
              have hmem : j ∈ Finset.univ.filter (fun y : Fin k ↦ E.equivFun w y ≠ 0) := by
                rw [hij_set]; simp
              exact (Finset.mem_filter.mp hmem).2
            rw [hPw_sum, hP_row_not_supp i hi_supp, smul_zero, zero_add, hP_row_supp j hj_supp,
              smul_smul]
            exact smul_ne_zero (mul_ne_zero hcj (Units.ne_zero _)) (gamma _).1.rep_ne_zero
        have hpos_Pw : 1 ≤ hammingNorm (E.equivFun w ᵥ* P) := hammingNorm_pos_iff.mpr hPw_ne
        omega

/-- Theorem `thm:systematic-distance-three`:
`r_{f,E}^{sys,lin}(3) = min { r ≥ 1 : ν_E(f) ≤ Λ_q(r) }`. -/
theorem optSysLinRedundancy_three_eq [DecidableEq F] {k l : ℕ}
    (hk : Module.finrank F V = k) (E : Module.Basis (Fin k) F V)
    {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f) (hl : 1 ≤ l) :
    optSysLinRedundancy E f 3 =
      sInf { r : ℕ | 1 ≤ r ∧ projCoordNum E f ≤ numNonCoordPoints (Fintype.card F) r } := by
  have h3 : (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) := by norm_num
  have heq_set : { r : ℕ | ∃ Enc : V →ₗ[F] (Fin (k + r) → F),
      IsEncoding Enc ∧ IsSystematic E Enc ∧ ((3 : ℕ) : ℕ∞) ≤ funcSepDist Enc f } =
      { r : ℕ | 1 ≤ r ∧ projCoordNum E f ≤ numNonCoordPoints (Fintype.card F) r } := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Enc, hEnc, hSys, hsep⟩
      have hr : 1 ≤ r := by
        have hsing := (redundancy_ge_sub_one_and_griesmerBound_le hk hf hl (by omega) hEnc hsep).1
        omega
      rw [← h3] at hsep
      exact ⟨hr, (exists_sysLinearEncoding_three_iff_projCoordNum_le E f).mp
        ⟨Enc, hEnc, hSys, hsep⟩⟩
    · rintro ⟨_, hle⟩
      rw [← h3]
      exact (exists_sysLinearEncoding_three_iff_projCoordNum_le E f).mpr hle
  simp only [optSysLinRedundancy_def, heq_set]

/-- Corollary `cor:systematic-equality-distance-three`: for a surjective linear map
`f : V →ₗ[F] (Fin l → F)` (`1 ≤ l`), `r_{f,E}^{sys,lin}(3) = r_f^{free,lin}(3)` iff
`ν_E(f) ≤ Λ_q(r_f^{free,lin}(3))`. -/
theorem optSysLinRedundancy_three_eq_optFreeLinRedundancy_iff [DecidableEq F] {k l : ℕ}
    (hk : Module.finrank F V = k) (E : Module.Basis (Fin k) F V)
    {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f) (hl : 1 ≤ l) :
    optSysLinRedundancy E f 3 = optFreeLinRedundancy (k := k) f 3 ↔
      projCoordNum E f ≤
        numNonCoordPoints (Fintype.card F) (optFreeLinRedundancy (k := k) f 3) := by
  have hfree_eq := optFreeLinRedundancy_three_eq hk hf hl
  have hsys_eq := optSysLinRedundancy_three_eq hk E hf hl
  have h3 : (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) := by norm_num
  have hnonempty_free :
      { r : ℕ | 1 ≤ r ∧ l ≤ numNonCoordPoints (Fintype.card F) r }.Nonempty := by
    obtain ⟨r₀, Enc₀, hEnc₀, _, hsep₀⟩ := exists_sysLinearEncoding_sep E f 3
    have hr₀ : 1 ≤ r₀ := by
      have hsing := (redundancy_ge_sub_one_and_griesmerBound_le hk hf hl (by omega) hEnc₀ hsep₀).1
      omega
    rw [← h3] at hsep₀
    exact ⟨r₀, hr₀, (exists_linearEncoding_three_iff_le_numNonCoordPoints hk hf hl hr₀).mp
      ⟨Enc₀, hEnc₀, hsep₀⟩⟩
  have hnonempty_sys :
      { r : ℕ | 1 ≤ r ∧ projCoordNum E f ≤ numNonCoordPoints (Fintype.card F) r }.Nonempty := by
    obtain ⟨r₀, Enc₀, hEnc₀, hSys₀, hsep₀⟩ := exists_sysLinearEncoding_sep E f 3
    have hr₀ : 1 ≤ r₀ := by
      have hsing := (redundancy_ge_sub_one_and_griesmerBound_le hk hf hl (by omega) hEnc₀ hsep₀).1
      omega
    rw [← h3] at hsep₀
    exact ⟨r₀, hr₀, (exists_sysLinearEncoding_three_iff_projCoordNum_le E f).mp
      ⟨Enc₀, hEnc₀, hSys₀, hsep₀⟩⟩
  have hfree_mem := Nat.sInf_mem hnonempty_free
  rw [← hfree_eq] at hfree_mem
  have hsys_mem := Nat.sInf_mem hnonempty_sys
  rw [← hsys_eq] at hsys_mem
  have hfree_le_sys : optFreeLinRedundancy (k := k) f 3 ≤ optSysLinRedundancy E f 3 :=
    optFreeLinRedundancy_le_optSysLinRedundancy E f 3
  constructor
  · intro heq
    rw [heq] at hsys_mem
    exact hsys_mem.2
  · intro hle
    have hsys_le : optSysLinRedundancy E f 3 ≤ optFreeLinRedundancy (k := k) f 3 := by
      rw [hsys_eq]
      exact Nat.sInf_le ⟨hfree_mem.1, hle⟩
    omega

end DistanceThree

end

end Papers.arxiv_2608_29389
