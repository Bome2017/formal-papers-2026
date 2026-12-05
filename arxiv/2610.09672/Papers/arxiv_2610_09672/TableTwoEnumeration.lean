module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.GeneralModelCurve
public import Papers.arxiv_2610_09672.MirrorIntersection
public import Papers.arxiv_2610_09672.PointCountCongruence

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Mirror-Intersection Proof in Case V and Complete Curve-Type Enumeration for `C_c`

Non-Hermitianness of the one-parameter model curves `C_c` (`c ∈ Fˣ`), the Bézout and
mirror-intersection proof that `C_c` has local mirror intersection multiplicity `1` at every
`𝔽_q`-rational point and hence zero rational inflexions when `f_c` has three distinct roots in
`μ_{√q + 1}`, pairwise distinctness of the five `(N_q(C_c), I_q(C_c))` curve types, bidirectional
equivalences between curve types and the five characteristic-cubic cases, and the complete
parameter and polynomial enumeration across `√q mod 3` in `arXiv:2610.09672v1` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2610.09672».not_isHermitianCurve_ccMatrix`,
  `Papers.«arxiv-2610.09672».ratMirrorIntersectionMult_eq_one_of_ratPointCount_eq_sq`,
  `Papers.«arxiv-2610.09672».ratMirrorIntersectionMult_ccMatrix_eq_one_of_caseV`,
  `Papers.«arxiv-2610.09672».ratInflexionPoints_ccMatrix_eq_empty_of_caseV_via_mirrorIntersection`,
  `Papers.«arxiv-2610.09672».ratInflexionCount_ccMatrix_eq_zero_of_caseV_via_mirrorIntersection`
* `Papers.«arxiv-2610.09672».ccTableTypes_pairwise_ne`,
  `Papers.«arxiv-2610.09672».curveType_ccMatrix_mem`,
  `Papers.«arxiv-2610.09672».curveType_ccMatrix_eq_caseI_iff`,
  `Papers.«arxiv-2610.09672».curveType_ccMatrix_eq_caseII_iff`,
  `Papers.«arxiv-2610.09672».curveType_ccMatrix_eq_caseIII_iff`,
  `Papers.«arxiv-2610.09672».curveType_ccMatrix_eq_caseIV_iff`,
  `Papers.«arxiv-2610.09672».curveType_ccMatrix_eq_caseV_iff`
* `Papers.«arxiv-2610.09672».ccParamSetOfType`,
  `Papers.«arxiv-2610.09672».ccCharPolySetOfType`,
  `Papers.«arxiv-2610.09672».ccCharPolySetOfCase`,
  `Papers.«arxiv-2610.09672».ncard_ccCharPolySetOfType`
* `Papers.«arxiv-2610.09672».ncard_ccParamSetOfType_caseI`,
  `Papers.«arxiv-2610.09672».ncard_ccParamSetOfType_caseII`,
  `Papers.«arxiv-2610.09672».ncard_ccParamSetOfType_caseIII`,
  `Papers.«arxiv-2610.09672».ncard_ccParamSetOfType_caseIV`,
  `Papers.«arxiv-2610.09672».ncard_ccParamSetOfType_caseV`
* `Papers.«arxiv-2610.09672».ncard_ccCharPolySetOfType_caseI`,
  `Papers.«arxiv-2610.09672».ncard_ccCharPolySetOfType_caseII`,
  `Papers.«arxiv-2610.09672».ncard_ccCharPolySetOfType_caseIII`,
  `Papers.«arxiv-2610.09672».ncard_ccCharPolySetOfType_caseIV`,
  `Papers.«arxiv-2610.09672».ncard_ccCharPolySetOfType_caseV`,
  `Papers.«arxiv-2610.09672».ccTable_complete_enumeration`,
  `Papers.«arxiv-2610.09672».sum_ncard_ccParamSetOfType_eq`,
  `Papers.«arxiv-2610.09672».sum_ncard_ccCharPolySetOfType_eq`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`):
  * Lines 752--759: mirror-intersection proof that `C_c` has local mirror intersection
    multiplicity `1` at every `𝔽_q`-rational point and no inflexions when `P_{U_c}` has three
    distinct roots in `μ_{√q + 1}`.
  * Theorem (`\label{Cctable}`, lines 1291--1319): complete enumeration of types `(n, i)` and
    characteristic polynomials `f_c` across Cases (I)--(V) and residue classes of `√q mod 3`.
-/

public section

open scoped Polynomial Matrix LinearAlgebra.Projectivization
open Matrix (GeneralLinearGroup)

namespace Papers.arxiv_2610_09672

/-! ### 1. Non-Hermitianness of `C_c` and Mirror-Intersection Proof in Case V -/

section CaseVMirrorIntersection

variable {F : Type*} [Field F] [Fintype F]

private lemma sqrtCard_add_one_le_card (hq : IsSquare (Fintype.card F)) :
    sqrtCard F + 1 ≤ Fintype.card F := by
  rw [← sqrtCard_sq hq]; nlinarith [two_le_sqrtCard hq]

private lemma one_le_ratMirrorIntersectionMult_of_mem_curveRatPoints
    (hq : IsSquare (Fintype.card F)) {A : GeneralLinearGroup (Fin 3) F}
    (hA : ¬ IsHermitianCurve hq A) {P : ℙ F (Fin 3 → F)} (hP : P ∈ curveRatPoints A) :
    1 ≤ ratMirrorIntersectionMult hq A P := by
  let K := AlgebraicClosure F
  let F₁ := (curvePoly A.1).map (algebraMap F K)
  let F₂ := (curvePoly (mirrorMatrix hq A).1).map (algebraMap F K)
  have hF₁ : F₁.IsHomogeneous (sqrtCard F + 1) :=
    (isHomogeneous_curvePoly A.1).map (algebraMap F K)
  have hF₂ : F₂.IsHomogeneous (sqrtCard F + 1) :=
    (isHomogeneous_curvePoly (mirrorMatrix hq A).1).map (algebraMap F K)
  have hirr₁ : Irreducible F₁ :=
    MvPolynomial.isAbsolutelyIrreducible_iff.mp (isAbsolutelyIrreducible_curvePoly hq A)
  have hirr₂ : Irreducible F₂ :=
    MvPolynomial.isAbsolutelyIrreducible_iff.mp
      (isAbsolutelyIrreducible_curvePoly hq (mirrorMatrix hq A))
  have hZ (B : GeneralLinearGroup (Fin 3) F) :
      ((curvePoly B.1).map (algebraMap F K)).projectiveZeroSet K = curveGeomPoints B := by
    ext Q; induction Q using Projectivization.ind with | h v hv =>
    rw [((isHomogeneous_curvePoly B.1).map (algebraMap F K)).mem_projectiveZeroSet_mk_iff hv,
      mem_curveGeomPoints_mk_iff B hv, MvPolynomial.aeval_map_algebraMap]
  have hndvd : ¬ F₁ ∣ F₂ := by
    rintro ⟨G, hG⟩
    change F₂ = F₁ * G at hG
    have hne₁ : F₁ ≠ 0 := hirr₁.ne_zero
    have hne₂ : F₂ ≠ 0 := hirr₂.ne_zero
    have hG_ne : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hne₂)
    have hdegG : G.totalDegree = 0 := by
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hne₁ hG_ne
      rw [← hG, hF₂.totalDegree hne₂, hF₁.totalDegree hne₁] at hmul; omega
    have hGC : G = MvPolynomial.C (G.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegG
    have hc0 : G.coeff 0 ≠ 0 := fun h0 ↦ hG_ne (by rw [hGC, h0, map_zero])
    apply hA
    rw [isHermitianCurve_iff_curveGeomPoints_eq_mirror hq A, ← hZ A, ← hZ (mirrorMatrix hq A)]
    change F₁.projectiveZeroSet K = F₂.projectiveZeroSet K
    rw [hG, hGC]; ext Q; induction Q using Projectivization.ind with | h v hv =>
    rw [hF₁.mem_projectiveZeroSet_mk_iff hv,
      (hF₁.mul (MvPolynomial.isHomogeneous_C _ _)).mem_projectiveZeroSet_mk_iff hv,
      map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      mul_eq_zero_iff_right hc0]
  have hPm : P ∈ curveRatPoints (mirrorMatrix hq A) := by rwa [curveRatPoints_mirrorMatrix]
  have hPK_mem : RingHom.mapProjective (algebraMap F K) P ∈
      F₁.projectiveZeroSet K ∩ F₂.projectiveZeroSet K := by
    rw [hZ A, hZ (mirrorMatrix hq A), curveGeomPoints_def, curveGeomPoints_def]
    exact ⟨(mapProjective_mem_curvePoints_iff K A P).mpr hP,
      (mapProjective_mem_curvePoints_iff K (mirrorMatrix hq A) P).mpr hPm⟩
  rw [ratMirrorIntersectionMult_def, mirrorIntersectionMult_def]
  exact one_le_localIntersectionMult_of_mem hF₁ hirr₁ hF₂ hndvd hPK_mem

/-- For every `c ≠ 0`, the general model curve `C_c` is not a Hermitian curve over `F`. -/
theorem not_isHermitianCurve_ccMatrix (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    ¬ IsHermitianCurve hq (ccMatrix hc) := fun hH ↦
  not_isRatInflexion_mk_coord0_ccMatrix hq hc <|
    mem_ratInflexionPoints_iff.mp <|
      ratInflexionPoints_eq_curveRatPoints_of_isHermitianCurve hq hH ▸
        mk_coord0_mem_curveRatPoints_ccMatrix hq hc

/-- On any non-Hermitian curve `C_A` attaining the maximal point count `N_q(C_A) = (√q + 1)²`,
every `𝔽_q`-rational point `P ∈ C_A(𝔽_q)` has mirror intersection multiplicity `1` and hence is
not a rational inflexion. -/
theorem ratMirrorIntersectionMult_eq_one_of_ratPointCount_eq_sq
    (hq : IsSquare (Fintype.card F)) {A : GeneralLinearGroup (Fin 3) F}
    (hA : ¬ IsHermitianCurve hq A) (hN : ratPointCount A = (sqrtCard F + 1) ^ 2)
    {P : ℙ F (Fin 3 → F)} (hP : P ∈ curveRatPoints A) :
    ratMirrorIntersectionMult hq A P = 1 ∧ ¬ IsRatInflexion A P := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  obtain ⟨hle_geom, hgeom_eq⟩ :=
    sum_ratMirrorIntersectionMult_le_and_sum_mirrorIntersectionMult_eq hq hA
  let hFin : (curveRatPoints A).Finite := Set.toFinite (curveRatPoints A)
  let S : Finset (ℙ F (Fin 3 → F)) := hFin.toFinset
  have hS_card : S.card = (sqrtCard F + 1) ^ 2 := by
    rw [← hN, ratPointCount_def, Set.ncard_eq_toFinset_card (curveRatPoints A) hFin]
  have hsum_le : ∑ Q ∈ S, ratMirrorIntersectionMult hq A Q ≤ (sqrtCard F + 1) ^ 2 := by
    have hset : (S : Set (ℙ F (Fin 3 → F))) = curveRatPoints A := hFin.coe_toFinset
    rw [← finsum_mem_coe_finset, hset]
    exact hle_geom.trans_eq hgeom_eq
  have hPS : P ∈ S := hFin.mem_toFinset.mpr hP
  have h1_le : ∀ Q ∈ S, 1 ≤ ratMirrorIntersectionMult hq A Q := fun Q hQ ↦
    one_le_ratMirrorIntersectionMult_of_mem_curveRatPoints hq hA (hFin.mem_toFinset.mp hQ)
  have hmult1 : ratMirrorIntersectionMult hq A P = 1 := by
    have herase_le : S.card - 1 ≤ ∑ Q ∈ S.erase P, ratMirrorIntersectionMult hq A Q := by
      calc S.card - 1 = (S.erase P).card := (Finset.card_erase_of_mem hPS).symm
        _ = ∑ _Q ∈ S.erase P, 1 := by simp
        _ ≤ ∑ Q ∈ S.erase P, ratMirrorIntersectionMult hq A Q :=
            Finset.sum_le_sum fun Q hQ ↦ h1_le Q (Finset.mem_of_mem_erase hQ)
    have hsplit := Finset.add_sum_erase S (ratMirrorIntersectionMult hq A) hPS
    have hP_ge1 := h1_le P hPS
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨P, hPS⟩
    omega
  refine ⟨hmult1, fun hinf ↦ ?_⟩
  have hge := sqrtCard_add_one_le_ratMirrorIntersectionMult_of_isRatInflexion hq hA hinf
  have h2 := two_le_sqrtCard hq
  omega

private lemma ratPointCount_ccMatrix_eq_sq_of_caseV (hq : IsSquare (Fintype.card F))
    {c : F} (hc : c ≠ 0) (hV : IsCharCubicCaseV hq c) :
    ratPointCount (ccMatrix hc) = Fintype.card F + 2 * sqrtCard F + 1 ∧
      ratPointCount (ccMatrix hc) = (sqrtCard F + 1) ^ 2 := by
  obtain ⟨_, α, β, γ, hαβ, hβγ, hαγ, hα1, hβ1, hγ1, htr⟩ := (isCharCubicCaseV_iff hq).mp hV
  have hroot_iff (x : F) : (charCubic hq c).IsRoot x ↔ x = α ∨ x = β ∨ x = γ := by
    rw [(isCharCubicRootTriple_def hq c α β γ).mp htr]
    simp [Polynomial.IsRoot.def, sub_eq_zero, or_assoc]
  have hset : {lam : F | (charCubic hq c).IsRoot lam ∧ lam ^ (sqrtCard F + 1) = 1} =
      {α, β, γ} := by
    ext x; simp only [Set.mem_ofPred_eq, hroot_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, by rintro (rfl | rfl | rfl); exacts [⟨Or.inl rfl, hα1⟩,
      ⟨Or.inr (Or.inl rfl), hβ1⟩, ⟨Or.inr (Or.inr rfl), hγ1⟩]⟩
  have hs3 : (ccSqrtLineSet hq c).ncard = 3 := by
    rw [ncard_ccSqrtLineSet_eq hq hc, hset,
      Set.ncard_insert_of_notMem (by simp [hαβ, hαγ]), Set.ncard_pair hβγ]
  have hN : ratPointCount (ccMatrix hc) = Fintype.card F + 2 * sqrtCard F + 1 := by
    rw [ratPointCount_ccMatrix_eq hq hc, hs3]; have := sqrtCard_add_one_le_card hq; omega
  exact ⟨hN, by rw [hN, ← sqrtCard_sq hq]; ring⟩

/-- When `IsCharCubicCaseV hq c` holds (`c ≠ 0`), Bézout's theorem for `C_c` and its mirror curve
implies `i(C_c · C_{c^*}; P) = 1` and `¬ IsRatInflexion (ccMatrix hc) P` at every rational point
`P ∈ C_c(𝔽_q)`. -/
theorem ratMirrorIntersectionMult_ccMatrix_eq_one_of_caseV
    (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) (hV : IsCharCubicCaseV hq c)
    {P : ℙ F (Fin 3 → F)} (hP : P ∈ curveRatPoints (ccMatrix hc)) :
    ratMirrorIntersectionMult hq (ccMatrix hc) P = 1 ∧
      ¬ IsRatInflexion (ccMatrix hc) P :=
  ratMirrorIntersectionMult_eq_one_of_ratPointCount_eq_sq hq
    (not_isHermitianCurve_ccMatrix hq hc) (ratPointCount_ccMatrix_eq_sq_of_caseV hq hc hV).2 hP

/-- Mirror-intersection proof that `ratInflexionCount (ccMatrix hc) = 0` when
`IsCharCubicCaseV hq c` holds, deduced from `N_q(C_c) + √q * I_q(C_c) ≤ (√q + 1)²` and
`N_q(C_c) = q + 2√q + 1 = (√q + 1)²`. -/
theorem ratInflexionCount_ccMatrix_eq_zero_of_caseV_via_mirrorIntersection
    (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) (hV : IsCharCubicCaseV hq c) :
    ratInflexionCount (ccMatrix hc) = 0 := by
  have hle := ratPointCount_add_sqrtCard_mul_ratInflexionCount_le hq
    (not_isHermitianCurve_ccMatrix hq hc)
  rw [(ratPointCount_ccMatrix_eq_sq_of_caseV hq hc hV).2] at hle
  have h2 := two_le_sqrtCard hq
  nlinarith

/-- Mirror-intersection proof that `ratInflexionPoints (ccMatrix hc) = ∅` when
`IsCharCubicCaseV hq c` holds. -/
theorem ratInflexionPoints_ccMatrix_eq_empty_of_caseV_via_mirrorIntersection
    (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) (hV : IsCharCubicCaseV hq c) :
    ratInflexionPoints (ccMatrix hc) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hP ↦
    (ratMirrorIntersectionMult_ccMatrix_eq_one_of_caseV hq hc hV
      (ratInflexionPoints_subset_curveRatPoints (ccMatrix hc) hP)).2
      (mem_ratInflexionPoints_iff.mp hP)

end CaseVMirrorIntersection

/-! ### 2. Pairwise Distinctness of Curve Types and Case ↔ Type Equivalences -/

section CaseTypeEquivalence

variable {F : Type*} [Field F] [Fintype F]

/-- The five `(N_q(C_c), I_q(C_c))` curve types `(q - √q + 1, 0)`, `(q + 1, 1)`, `(q + 1, 2)`,
`(q + √q + 1, 1)`, and `(q + 2√q + 1, 0)` are pairwise distinct for every finite field `F` of
square cardinality `q`. -/
theorem ccTableTypes_pairwise_ne (hq : IsSquare (Fintype.card F)) :
    (Fintype.card F - sqrtCard F + 1, (0 : ℕ)) ≠ (Fintype.card F + 1, 1) ∧
    (Fintype.card F - sqrtCard F + 1, (0 : ℕ)) ≠ (Fintype.card F + 1, 2) ∧
    (Fintype.card F - sqrtCard F + 1, (0 : ℕ)) ≠ (Fintype.card F + sqrtCard F + 1, 1) ∧
    (Fintype.card F - sqrtCard F + 1, (0 : ℕ)) ≠ (Fintype.card F + 2 * sqrtCard F + 1, 0) ∧
    (Fintype.card F + 1, (1 : ℕ)) ≠ (Fintype.card F + 1, 2) ∧
    (Fintype.card F + 1, (1 : ℕ)) ≠ (Fintype.card F + sqrtCard F + 1, 1) ∧
    (Fintype.card F + 1, (1 : ℕ)) ≠ (Fintype.card F + 2 * sqrtCard F + 1, 0) ∧
    (Fintype.card F + 1, (2 : ℕ)) ≠ (Fintype.card F + sqrtCard F + 1, 1) ∧
    (Fintype.card F + 1, (2 : ℕ)) ≠ (Fintype.card F + 2 * sqrtCard F + 1, 0) ∧
    (Fintype.card F + sqrtCard F + 1, (1 : ℕ)) ≠ (Fintype.card F + 2 * sqrtCard F + 1, 0) := by
  have h2 := two_le_sqrtCard hq
  have hle := sqrtCard_add_one_le_card hq
  refine ⟨by simp, by simp, by simp,
    fun h ↦ by injection h with h1 _; omega,
    by simp,
    fun h ↦ by injection h with h1 _; omega,
    by simp, by simp, by simp, by simp⟩

/-- For every `c ≠ 0`, `curveType (ccMatrix hc)` belongs to the five-element set
`{(q - √q + 1, 0), (q + 1, 1), (q + 1, 2), (q + √q + 1, 1), (q + 2√q + 1, 0)}`. -/
theorem curveType_ccMatrix_mem (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    curveType (ccMatrix hc) ∈
      ({(Fintype.card F - sqrtCard F + 1, 0),
        (Fintype.card F + 1, 1),
        (Fintype.card F + 1, 2),
        (Fintype.card F + sqrtCard F + 1, 1),
        (Fintype.card F + 2 * sqrtCard F + 1, 0)} : Set (ℕ × ℕ)) := by
  rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
  · simp [curveType_ccMatrix_of_caseI hq hc hI]
  · simp [curveType_ccMatrix_of_caseII hq hc hII]
  · simp [curveType_ccMatrix_of_caseIII hq hc hIII]
  · simp [curveType_ccMatrix_of_caseIV hq hc hIV]
  · simp [curveType_ccMatrix_of_caseV hq hc hV]

/-- For `c ≠ 0`, `curveType (ccMatrix hc) = (q - √q + 1, 0)` if and only if
`IsCharCubicCaseI hq c` holds. -/
theorem curveType_ccMatrix_eq_caseI_iff (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    curveType (ccMatrix hc) = (Fintype.card F - sqrtCard F + 1, 0) ↔ IsCharCubicCaseI hq c := by
  have hne := ccTableTypes_pairwise_ne hq
  refine ⟨fun ht ↦ ?_, curveType_ccMatrix_of_caseI hq hc⟩
  rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
  · exact hI
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseII hq hc hII)) hne.1
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseIII hq hc hIII)) hne.2.1
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseIV hq hc hIV)) hne.2.2.1
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseV hq hc hV)) hne.2.2.2.1

/-- For `c ≠ 0`, `curveType (ccMatrix hc) = (q + 1, 1)` if and only if `IsCharCubicCaseII hq c`
holds. -/
theorem curveType_ccMatrix_eq_caseII_iff (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    curveType (ccMatrix hc) = (Fintype.card F + 1, 1) ↔ IsCharCubicCaseII hq c := by
  have hne := ccTableTypes_pairwise_ne hq
  refine ⟨fun ht ↦ ?_, curveType_ccMatrix_of_caseII hq hc⟩
  rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
  · exact absurd ((curveType_ccMatrix_of_caseI hq hc hI).symm.trans ht) hne.1
  · exact hII
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseIII hq hc hIII)) hne.2.2.2.2.1
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseIV hq hc hIV)) hne.2.2.2.2.2.1
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseV hq hc hV)) hne.2.2.2.2.2.2.1

/-- For `c ≠ 0`, `curveType (ccMatrix hc) = (q + 1, 2)` if and only if `IsCharCubicCaseIII hq c`
holds. -/
theorem curveType_ccMatrix_eq_caseIII_iff (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    curveType (ccMatrix hc) = (Fintype.card F + 1, 2) ↔ IsCharCubicCaseIII hq c := by
  have hne := ccTableTypes_pairwise_ne hq
  refine ⟨fun ht ↦ ?_, curveType_ccMatrix_of_caseIII hq hc⟩
  rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
  · exact absurd ((curveType_ccMatrix_of_caseI hq hc hI).symm.trans ht) hne.2.1
  · exact absurd ((curveType_ccMatrix_of_caseII hq hc hII).symm.trans ht) hne.2.2.2.2.1
  · exact hIII
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseIV hq hc hIV)) hne.2.2.2.2.2.2.2.1
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseV hq hc hV)) hne.2.2.2.2.2.2.2.2.1

/-- For `c ≠ 0`, `curveType (ccMatrix hc) = (q + √q + 1, 1)` if and only if
`IsCharCubicCaseIV hq c` holds. -/
theorem curveType_ccMatrix_eq_caseIV_iff (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    curveType (ccMatrix hc) = (Fintype.card F + sqrtCard F + 1, 1) ↔ IsCharCubicCaseIV hq c := by
  have hne := ccTableTypes_pairwise_ne hq
  refine ⟨fun ht ↦ ?_, curveType_ccMatrix_of_caseIV hq hc⟩
  rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
  · exact absurd ((curveType_ccMatrix_of_caseI hq hc hI).symm.trans ht) hne.2.2.1
  · exact absurd ((curveType_ccMatrix_of_caseII hq hc hII).symm.trans ht) hne.2.2.2.2.2.1
  · exact absurd ((curveType_ccMatrix_of_caseIII hq hc hIII).symm.trans ht) hne.2.2.2.2.2.2.2.1
  · exact hIV
  · exact absurd (ht.symm.trans (curveType_ccMatrix_of_caseV hq hc hV)) hne.2.2.2.2.2.2.2.2.2

/-- For `c ≠ 0`, `curveType (ccMatrix hc) = (q + 2√q + 1, 0)` if and only if
`IsCharCubicCaseV hq c` holds. -/
theorem curveType_ccMatrix_eq_caseV_iff (hq : IsSquare (Fintype.card F)) {c : F} (hc : c ≠ 0) :
    curveType (ccMatrix hc) = (Fintype.card F + 2 * sqrtCard F + 1, 0) ↔ IsCharCubicCaseV hq c := by
  have hne := ccTableTypes_pairwise_ne hq
  refine ⟨fun ht ↦ ?_, curveType_ccMatrix_of_caseV hq hc⟩
  rcases charCubic_five_cases hq hc with hI | hII | hIII | hIV | hV
  · exact absurd ((curveType_ccMatrix_of_caseI hq hc hI).symm.trans ht) hne.2.2.2.1
  · exact absurd ((curveType_ccMatrix_of_caseII hq hc hII).symm.trans ht) hne.2.2.2.2.2.2.1
  · exact absurd ((curveType_ccMatrix_of_caseIII hq hc hIII).symm.trans ht) hne.2.2.2.2.2.2.2.2.1
  · exact absurd ((curveType_ccMatrix_of_caseIV hq hc hIV).symm.trans ht) hne.2.2.2.2.2.2.2.2.2
  · exact hV

end CaseTypeEquivalence

/-! ### 3. Parameter Sets, Characteristic-Polynomial Sets, and Complete Enumeration -/

section CompleteEnumeration

/-- Set `{c : F | ∃ hc : c ≠ 0, curveType (ccMatrix hc) = t}` of nonzero parameters `c ∈ F` whose
curve `C_c` has type `t = (N_q(C_c), I_q(C_c))`. -/
def ccParamSetOfType (F : Type*) [Field F] [Fintype F] (t : ℕ × ℕ) : Set F :=
  {c : F | ∃ hc : c ≠ 0, curveType (ccMatrix hc) = t}

/-- Definitional unfolding of `ccParamSetOfType`. -/
theorem ccParamSetOfType_def (F : Type*) [Field F] [Fintype F] (t : ℕ × ℕ) :
    ccParamSetOfType F t = {c : F | ∃ hc : c ≠ 0, curveType (ccMatrix hc) = t} := by rfl

/-- Membership characterization for `ccParamSetOfType`. -/
@[simp, grind =]
theorem mem_ccParamSetOfType_iff {F : Type*} [Field F] [Fintype F] {t : ℕ × ℕ} {c : F} :
    c ∈ ccParamSetOfType F t ↔ ∃ hc : c ≠ 0, curveType (ccMatrix hc) = t := by rfl

variable {F : Type*} [Field F] [Fintype F]

/-- Set `charCubic hq '' ccParamSetOfType F t` of characteristic cubics `f_c` associated with
nonzero parameters `c ∈ F` whose curve `C_c` has type `t`. -/
noncomputable def ccCharPolySetOfType (hq : IsSquare (Fintype.card F)) (t : ℕ × ℕ) : Set F[X] :=
  charCubic hq '' ccParamSetOfType F t

/-- Definitional unfolding of `ccCharPolySetOfType`. -/
theorem ccCharPolySetOfType_def (hq : IsSquare (Fintype.card F)) (t : ℕ × ℕ) :
    ccCharPolySetOfType hq t = charCubic hq '' ccParamSetOfType F t := by rfl

/-- Membership characterization for `ccCharPolySetOfType`. -/
@[simp, grind =]
theorem mem_ccCharPolySetOfType_iff (hq : IsSquare (Fintype.card F)) {t : ℕ × ℕ} {f : F[X]} :
    f ∈ ccCharPolySetOfType hq t ↔ f ∈ charCubic hq '' ccParamSetOfType F t := by rfl

/-- Set `charCubic hq '' {c : F | P c}` of characteristic cubics `f_c` cut out by a parameter
predicate `P : F → Prop`. -/
noncomputable def ccCharPolySetOfCase (hq : IsSquare (Fintype.card F)) (P : F → Prop) : Set F[X] :=
  charCubic hq '' {c : F | P c}

/-- Definitional unfolding of `ccCharPolySetOfCase`. -/
theorem ccCharPolySetOfCase_def (hq : IsSquare (Fintype.card F)) (P : F → Prop) :
    ccCharPolySetOfCase hq P = charCubic hq '' {c : F | P c} := by rfl

/-- Membership characterization for `ccCharPolySetOfCase`. -/
@[simp, grind =]
theorem mem_ccCharPolySetOfCase_iff (hq : IsSquare (Fintype.card F)) {P : F → Prop} {f : F[X]} :
    f ∈ ccCharPolySetOfCase hq P ↔ f ∈ charCubic hq '' {c : F | P c} := by rfl

/-- Injectivity of `charCubic hq` identifies the cardinality of `ccCharPolySetOfType hq t` with
that of `ccParamSetOfType F t`. -/
@[simp]
theorem ncard_ccCharPolySetOfType (hq : IsSquare (Fintype.card F)) (t : ℕ × ℕ) :
    (ccCharPolySetOfType hq t).ncard = (ccParamSetOfType F t).ncard :=
  ncard_image_charCubic_eq hq (ccParamSetOfType F t)

/-- Injectivity of `charCubic hq` identifies the cardinality of `ccCharPolySetOfCase hq P` with
that of `{c : F | P c}`. -/
@[simp]
theorem ncard_ccCharPolySetOfCase (hq : IsSquare (Fintype.card F)) (P : F → Prop) :
    (ccCharPolySetOfCase hq P).ncard = {c : F | P c}.ncard :=
  ncard_image_charCubic_eq hq {c : F | P c}

/-- `ccCharPolySetOfType hq t` coincides with the set of tangent-matrix characteristic polynomials
`P_{U_c}` of curves `C_c` (`c ≠ 0`) having curve type `t`. -/
theorem ccCharPolySetOfType_eq_charpoly_set (hq : IsSquare (Fintype.card F)) (t : ℕ × ℕ) :
    ccCharPolySetOfType hq t =
      {f : F[X] | ∃ (c : F) (hc : c ≠ 0),
        curveType (ccMatrix hc) = t ∧ (tangentMatrix hq (ccMatrix hc)).1.charpoly = f} := by
  ext f
  simp only [mem_ccCharPolySetOfType_iff, Set.mem_image, mem_ccParamSetOfType_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨c, ⟨hc, ht⟩, hf⟩ ↦ ⟨c, hc, ht, (charpoly_tangentMatrix_ccMatrix hq hc).trans hf⟩,
    fun ⟨c, hc, ht, hf⟩ ↦ ⟨c, ⟨hc, ht⟩, (charpoly_tangentMatrix_ccMatrix hq hc).symm.trans hf⟩⟩

/-- Exact identification of `ccParamSetOfType F (q - √q + 1, 0)` with `{c | IsCharCubicCaseI hq c}`.
-/
theorem ccParamSetOfType_caseI (hq : IsSquare (Fintype.card F)) :
    ccParamSetOfType F (Fintype.card F - sqrtCard F + 1, 0) = {c : F | IsCharCubicCaseI hq c} := by
  ext c; rw [mem_ccParamSetOfType_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hc, ht⟩ ↦ (curveType_ccMatrix_eq_caseI_iff hq hc).mp ht,
    fun hI ↦ let hc := ((isCharCubicCaseI_iff hq).mp hI).1
      ⟨hc, (curveType_ccMatrix_eq_caseI_iff hq hc).mpr hI⟩⟩

/-- Exact identification of `ccParamSetOfType F (q + 1, 1)` with `{c | IsCharCubicCaseII hq c}`. -/
theorem ccParamSetOfType_caseII (hq : IsSquare (Fintype.card F)) :
    ccParamSetOfType F (Fintype.card F + 1, 1) = {c : F | IsCharCubicCaseII hq c} := by
  ext c; rw [mem_ccParamSetOfType_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hc, ht⟩ ↦ (curveType_ccMatrix_eq_caseII_iff hq hc).mp ht,
    fun hII ↦ let hc := ((isCharCubicCaseII_iff hq).mp hII).1
      ⟨hc, (curveType_ccMatrix_eq_caseII_iff hq hc).mpr hII⟩⟩

/-- Exact identification of `ccParamSetOfType F (q + 1, 2)` with `{c | IsCharCubicCaseIII hq c}`. -/
theorem ccParamSetOfType_caseIII (hq : IsSquare (Fintype.card F)) :
    ccParamSetOfType F (Fintype.card F + 1, 2) = {c : F | IsCharCubicCaseIII hq c} := by
  ext c; rw [mem_ccParamSetOfType_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hc, ht⟩ ↦ (curveType_ccMatrix_eq_caseIII_iff hq hc).mp ht,
    fun hIII ↦ let hc := ((isCharCubicCaseIII_iff hq).mp hIII).1
      ⟨hc, (curveType_ccMatrix_eq_caseIII_iff hq hc).mpr hIII⟩⟩

/-- Exact identification of `ccParamSetOfType F (q + √q + 1, 1)` with
`{c | IsCharCubicCaseIV hq c}`. -/
theorem ccParamSetOfType_caseIV (hq : IsSquare (Fintype.card F)) :
    ccParamSetOfType F (Fintype.card F + sqrtCard F + 1, 1) = {c : F | IsCharCubicCaseIV hq c} := by
  ext c; rw [mem_ccParamSetOfType_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hc, ht⟩ ↦ (curveType_ccMatrix_eq_caseIV_iff hq hc).mp ht,
    fun hIV ↦ let hc := ((isCharCubicCaseIV_iff hq).mp hIV).1
      ⟨hc, (curveType_ccMatrix_eq_caseIV_iff hq hc).mpr hIV⟩⟩

/-- Exact identification of `ccParamSetOfType F (q + 2√q + 1, 0)` with
`{c | IsCharCubicCaseV hq c}`. -/
theorem ccParamSetOfType_caseV (hq : IsSquare (Fintype.card F)) :
    ccParamSetOfType F (Fintype.card F + 2 * sqrtCard F + 1, 0) =
      {c : F | IsCharCubicCaseV hq c} := by
  ext c; rw [mem_ccParamSetOfType_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hc, ht⟩ ↦ (curveType_ccMatrix_eq_caseV_iff hq hc).mp ht,
    fun hV ↦ let hc := ((isCharCubicCaseV_iff hq).mp hV).1
      ⟨hc, (curveType_ccMatrix_eq_caseV_iff hq hc).mpr hV⟩⟩

/-- Outside the five realizable curve types of `C_c`, `ccParamSetOfType F t` is empty. -/
theorem ccParamSetOfType_eq_empty_of_notMem (hq : IsSquare (Fintype.card F)) {t : ℕ × ℕ}
    (ht : t ∉ ({(Fintype.card F - sqrtCard F + 1, 0),
        (Fintype.card F + 1, 1),
        (Fintype.card F + 1, 2),
        (Fintype.card F + sqrtCard F + 1, 1),
        (Fintype.card F + 2 * sqrtCard F + 1, 0)} : Set (ℕ × ℕ))) :
    ccParamSetOfType F t = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hc, htype⟩ ↦ ht (htype ▸ curveType_ccMatrix_mem hq hc)

/-- Identification of `ccCharPolySetOfType hq (q - √q + 1, 0)` with
`ccCharPolySetOfCase hq (IsCharCubicCaseI hq)`. -/
theorem ccCharPolySetOfType_caseI (hq : IsSquare (Fintype.card F)) :
    ccCharPolySetOfType hq (Fintype.card F - sqrtCard F + 1, 0) =
      ccCharPolySetOfCase hq (IsCharCubicCaseI hq) := by
  rw [ccCharPolySetOfType_def, ccCharPolySetOfCase_def, ccParamSetOfType_caseI hq]

/-- Identification of `ccCharPolySetOfType hq (q + 1, 1)` with
`ccCharPolySetOfCase hq (IsCharCubicCaseII hq)`. -/
theorem ccCharPolySetOfType_caseII (hq : IsSquare (Fintype.card F)) :
    ccCharPolySetOfType hq (Fintype.card F + 1, 1) =
      ccCharPolySetOfCase hq (IsCharCubicCaseII hq) := by
  rw [ccCharPolySetOfType_def, ccCharPolySetOfCase_def, ccParamSetOfType_caseII hq]

/-- Identification of `ccCharPolySetOfType hq (q + 1, 2)` with
`ccCharPolySetOfCase hq (IsCharCubicCaseIII hq)`. -/
theorem ccCharPolySetOfType_caseIII (hq : IsSquare (Fintype.card F)) :
    ccCharPolySetOfType hq (Fintype.card F + 1, 2) =
      ccCharPolySetOfCase hq (IsCharCubicCaseIII hq) := by
  rw [ccCharPolySetOfType_def, ccCharPolySetOfCase_def, ccParamSetOfType_caseIII hq]

/-- Identification of `ccCharPolySetOfType hq (q + √q + 1, 1)` with
`ccCharPolySetOfCase hq (IsCharCubicCaseIV hq)`. -/
theorem ccCharPolySetOfType_caseIV (hq : IsSquare (Fintype.card F)) :
    ccCharPolySetOfType hq (Fintype.card F + sqrtCard F + 1, 1) =
      ccCharPolySetOfCase hq (IsCharCubicCaseIV hq) := by
  rw [ccCharPolySetOfType_def, ccCharPolySetOfCase_def, ccParamSetOfType_caseIV hq]

/-- Identification of `ccCharPolySetOfType hq (q + 2√q + 1, 0)` with
`ccCharPolySetOfCase hq (IsCharCubicCaseV hq)`. -/
theorem ccCharPolySetOfType_caseV (hq : IsSquare (Fintype.card F)) :
    ccCharPolySetOfType hq (Fintype.card F + 2 * sqrtCard F + 1, 0) =
      ccCharPolySetOfCase hq (IsCharCubicCaseV hq) := by
  rw [ccCharPolySetOfType_def, ccCharPolySetOfCase_def, ccParamSetOfType_caseV hq]

/-- Divisibility and exact parameter counts for curve type `(q - √q + 1, 0)` across the residue
classes of `sqrtCard F` modulo `3`. -/
theorem ncard_ccParamSetOfType_caseI (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      3 ∣ Fintype.card F - sqrtCard F ∧
      (ccParamSetOfType F (Fintype.card F - sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 3) ∧
    (sqrtCard F % 3 = 1 →
      3 ∣ Fintype.card F - sqrtCard F ∧
      (ccParamSetOfType F (Fintype.card F - sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 3) ∧
    (sqrtCard F % 3 = 2 →
      3 ∣ Fintype.card F - sqrtCard F - 2 ∧
      (ccParamSetOfType F (Fintype.card F - sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 3) := by
  rw [ccParamSetOfType_caseI hq]
  exact ncard_isCharCubicCaseI hq

/-- Exact parameter counts (`0` when `√q ≡ 0 (mod 3)`, `1` otherwise) for curve type `(q + 1, 1)`
across the residue classes of `sqrtCard F` modulo `3`. -/
theorem ncard_ccParamSetOfType_caseII (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 → (ccParamSetOfType F (Fintype.card F + 1, 1)).ncard = 0) ∧
    (sqrtCard F % 3 = 1 → (ccParamSetOfType F (Fintype.card F + 1, 1)).ncard = 1) ∧
    (sqrtCard F % 3 = 2 → (ccParamSetOfType F (Fintype.card F + 1, 1)).ncard = 1) := by
  rw [ccParamSetOfType_caseII hq]
  exact ⟨fun hm0 ↦ (charCubic_enum_mod_three_eq_zero hq hm0).2.1,
    fun hm1 ↦ (charCubic_enum_mod_three_eq_one hq hm1).2.2.1,
    fun hm2 ↦ (charCubic_enum_mod_three_eq_two hq hm2).2.2.1⟩

/-- Divisibility and exact parameter counts for curve type `(q + 1, 2)` across the residue classes
of `sqrtCard F` modulo `3`. -/
theorem ncard_ccParamSetOfType_caseIII (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      2 ∣ Fintype.card F - sqrtCard F - 2 ∧
      (ccParamSetOfType F (Fintype.card F + 1, 2)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 2) ∧
    (sqrtCard F % 3 = 1 →
      2 ∣ Fintype.card F - sqrtCard F - 4 ∧
      (ccParamSetOfType F (Fintype.card F + 1, 2)).ncard =
        (Fintype.card F - sqrtCard F - 4) / 2) ∧
    (sqrtCard F % 3 = 2 →
      2 ∣ Fintype.card F - sqrtCard F - 2 ∧
      (ccParamSetOfType F (Fintype.card F + 1, 2)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 2) := by
  rw [ccParamSetOfType_caseIII hq]
  exact ncard_isCharCubicCaseIII hq

/-- Exact parameter count `√q` for curve type `(q + √q + 1, 1)` in every characteristic. -/
theorem ncard_ccParamSetOfType_caseIV (hq : IsSquare (Fintype.card F)) :
    (ccParamSetOfType F (Fintype.card F + sqrtCard F + 1, 1)).ncard = sqrtCard F := by
  rw [ccParamSetOfType_caseIV hq]
  exact ncard_isCharCubicCaseIV hq

/-- Divisibility and exact parameter counts for curve type `(q + 2√q + 1, 0)` across the residue
classes of `sqrtCard F` modulo `3`. -/
theorem ncard_ccParamSetOfType_caseV (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      6 ∣ Fintype.card F - sqrtCard F ∧
      (ccParamSetOfType F (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 6) ∧
    (sqrtCard F % 3 = 1 →
      6 ∣ Fintype.card F - sqrtCard F ∧
      (ccParamSetOfType F (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 6) ∧
    (sqrtCard F % 3 = 2 →
      6 ∣ Fintype.card F - sqrtCard F - 2 ∧
      (ccParamSetOfType F (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 6) := by
  rw [ccParamSetOfType_caseV hq]
  exact ⟨fun hm0 ↦ (charCubic_enum_mod_three_eq_zero hq hm0).2.2.2,
    fun hm1 ↦ (charCubic_enum_mod_three_eq_one hq hm1).2.2.2.2,
    fun hm2 ↦ (charCubic_enum_mod_three_eq_two hq hm2).2.2.2.2⟩

/-- Divisibility and exact polynomial counts for curve type `(q - √q + 1, 0)` across the residue
classes of `sqrtCard F` modulo `3`. -/
theorem ncard_ccCharPolySetOfType_caseI (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      3 ∣ Fintype.card F - sqrtCard F ∧
      (ccCharPolySetOfType hq (Fintype.card F - sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 3) ∧
    (sqrtCard F % 3 = 1 →
      3 ∣ Fintype.card F - sqrtCard F ∧
      (ccCharPolySetOfType hq (Fintype.card F - sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 3) ∧
    (sqrtCard F % 3 = 2 →
      3 ∣ Fintype.card F - sqrtCard F - 2 ∧
      (ccCharPolySetOfType hq (Fintype.card F - sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 3) := by
  simp only [ncard_ccCharPolySetOfType]
  exact ncard_ccParamSetOfType_caseI hq

/-- Exact polynomial counts (`0` when `√q ≡ 0 (mod 3)`, `1` otherwise) for curve type `(q + 1, 1)`
across the residue classes of `sqrtCard F` modulo `3`. -/
theorem ncard_ccCharPolySetOfType_caseII (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 → (ccCharPolySetOfType hq (Fintype.card F + 1, 1)).ncard = 0) ∧
    (sqrtCard F % 3 = 1 → (ccCharPolySetOfType hq (Fintype.card F + 1, 1)).ncard = 1) ∧
    (sqrtCard F % 3 = 2 → (ccCharPolySetOfType hq (Fintype.card F + 1, 1)).ncard = 1) := by
  simp only [ncard_ccCharPolySetOfType]
  exact ncard_ccParamSetOfType_caseII hq

/-- Divisibility and exact polynomial counts for curve type `(q + 1, 2)` across the residue classes
of `sqrtCard F` modulo `3`. -/
theorem ncard_ccCharPolySetOfType_caseIII (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      2 ∣ Fintype.card F - sqrtCard F - 2 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 1, 2)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 2) ∧
    (sqrtCard F % 3 = 1 →
      2 ∣ Fintype.card F - sqrtCard F - 4 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 1, 2)).ncard =
        (Fintype.card F - sqrtCard F - 4) / 2) ∧
    (sqrtCard F % 3 = 2 →
      2 ∣ Fintype.card F - sqrtCard F - 2 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 1, 2)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 2) := by
  simp only [ncard_ccCharPolySetOfType]
  exact ncard_ccParamSetOfType_caseIII hq

/-- Exact polynomial count `√q` for curve type `(q + √q + 1, 1)` in every characteristic. -/
theorem ncard_ccCharPolySetOfType_caseIV (hq : IsSquare (Fintype.card F)) :
    (ccCharPolySetOfType hq (Fintype.card F + sqrtCard F + 1, 1)).ncard = sqrtCard F := by
  rw [ncard_ccCharPolySetOfType]
  exact ncard_ccParamSetOfType_caseIV hq

/-- Divisibility and exact polynomial counts for curve type `(q + 2√q + 1, 0)` across the residue
classes of `sqrtCard F` modulo `3`. -/
theorem ncard_ccCharPolySetOfType_caseV (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      6 ∣ Fintype.card F - sqrtCard F ∧
      (ccCharPolySetOfType hq (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 6) ∧
    (sqrtCard F % 3 = 1 →
      6 ∣ Fintype.card F - sqrtCard F ∧
      (ccCharPolySetOfType hq (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 6) ∧
    (sqrtCard F % 3 = 2 →
      6 ∣ Fintype.card F - sqrtCard F - 2 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 6) := by
  simp only [ncard_ccCharPolySetOfType]
  exact ncard_ccParamSetOfType_caseV hq

/-- Complete fifteen-cell polynomial enumeration across all five curve types of `C_c` and all three
residue classes of `sqrtCard F` modulo `3`. -/
theorem ccTable_complete_enumeration (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      (ccCharPolySetOfType hq (Fintype.card F - sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 3 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 1, 1)).ncard = 0 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 1, 2)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 2 ∧
      (ccCharPolySetOfType hq (Fintype.card F + sqrtCard F + 1, 1)).ncard = sqrtCard F ∧
      (ccCharPolySetOfType hq (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 6) ∧
    (sqrtCard F % 3 = 1 →
      (ccCharPolySetOfType hq (Fintype.card F - sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 3 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 1, 1)).ncard = 1 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 1, 2)).ncard =
        (Fintype.card F - sqrtCard F - 4) / 2 ∧
      (ccCharPolySetOfType hq (Fintype.card F + sqrtCard F + 1, 1)).ncard = sqrtCard F ∧
      (ccCharPolySetOfType hq (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F) / 6) ∧
    (sqrtCard F % 3 = 2 →
      (ccCharPolySetOfType hq (Fintype.card F - sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 3 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 1, 1)).ncard = 1 ∧
      (ccCharPolySetOfType hq (Fintype.card F + 1, 2)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 2 ∧
      (ccCharPolySetOfType hq (Fintype.card F + sqrtCard F + 1, 1)).ncard = sqrtCard F ∧
      (ccCharPolySetOfType hq (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
        (Fintype.card F - sqrtCard F - 2) / 6) := by
  obtain ⟨hI0, hI1, hI2⟩ := ncard_ccCharPolySetOfType_caseI hq
  obtain ⟨hII0, hII1, hII2⟩ := ncard_ccCharPolySetOfType_caseII hq
  obtain ⟨hIII0, hIII1, hIII2⟩ := ncard_ccCharPolySetOfType_caseIII hq
  have hIV := ncard_ccCharPolySetOfType_caseIV hq
  obtain ⟨hV0, hV1, hV2⟩ := ncard_ccCharPolySetOfType_caseV hq
  exact ⟨fun hm0 ↦ ⟨(hI0 hm0).2, hII0 hm0, (hIII0 hm0).2, hIV, (hV0 hm0).2⟩,
    fun hm1 ↦ ⟨(hI1 hm1).2, hII1 hm1, (hIII1 hm1).2, hIV, (hV1 hm1).2⟩,
    fun hm2 ↦ ⟨(hI2 hm2).2, hII2 hm2, (hIII2 hm2).2, hIV, (hV2 hm2).2⟩⟩

/-- The parameter counts across the five curve types of `C_c` partition `F \ {0}` and sum to
`Fintype.card F - 1`. -/
theorem sum_ncard_ccParamSetOfType_eq (hq : IsSquare (Fintype.card F)) :
    (ccParamSetOfType F (Fintype.card F - sqrtCard F + 1, 0)).ncard +
      (ccParamSetOfType F (Fintype.card F + 1, 1)).ncard +
      (ccParamSetOfType F (Fintype.card F + 1, 2)).ncard +
      (ccParamSetOfType F (Fintype.card F + sqrtCard F + 1, 1)).ncard +
      (ccParamSetOfType F (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
      Fintype.card F - 1 := by
  obtain ⟨hI0, hI1, hI2⟩ := ncard_ccParamSetOfType_caseI hq
  obtain ⟨hII0, hII1, hII2⟩ := ncard_ccParamSetOfType_caseII hq
  obtain ⟨hIII0, hIII1, hIII2⟩ := ncard_ccParamSetOfType_caseIII hq
  have hIV := ncard_ccParamSetOfType_caseIV hq
  obtain ⟨hV0, hV1, hV2⟩ := ncard_ccParamSetOfType_caseV hq
  have hsq := sqrtCard_sq hq
  have h2 := two_le_sqrtCard hq
  rcases (by omega : sqrtCard F % 3 = 0 ∨ sqrtCard F % 3 = 1 ∨ sqrtCard F % 3 = 2) with
    hm0 | hm1 | hm2
  · obtain ⟨⟨kI, hkI⟩, eI⟩ := hI0 hm0
    obtain ⟨⟨kIII, hkIII⟩, eIII⟩ := hIII0 hm0
    obtain ⟨⟨kV, hkV⟩, eV⟩ := hV0 hm0
    have hq_ge : sqrtCard F + 2 ≤ Fintype.card F := by nlinarith
    rw [eI, hII0 hm0, eIII, hIV, eV]; omega
  · obtain ⟨⟨kI, hkI⟩, eI⟩ := hI1 hm1
    obtain ⟨⟨kIII, hkIII⟩, eIII⟩ := hIII1 hm1
    obtain ⟨⟨kV, hkV⟩, eV⟩ := hV1 hm1
    have hr4 : 4 ≤ sqrtCard F := by omega
    have hq_ge : sqrtCard F + 4 ≤ Fintype.card F := by nlinarith
    rw [eI, hII1 hm1, eIII, hIV, eV]; omega
  · obtain ⟨⟨kI, hkI⟩, eI⟩ := hI2 hm2
    obtain ⟨⟨kIII, hkIII⟩, eIII⟩ := hIII2 hm2
    obtain ⟨⟨kV, hkV⟩, eV⟩ := hV2 hm2
    have hq_ge : sqrtCard F + 2 ≤ Fintype.card F := by nlinarith
    rw [eI, hII2 hm2, eIII, hIV, eV]; omega

/-- The characteristic-polynomial counts across the five curve types of `C_c` sum to
`Fintype.card F - 1`. -/
theorem sum_ncard_ccCharPolySetOfType_eq (hq : IsSquare (Fintype.card F)) :
    (ccCharPolySetOfType hq (Fintype.card F - sqrtCard F + 1, 0)).ncard +
      (ccCharPolySetOfType hq (Fintype.card F + 1, 1)).ncard +
      (ccCharPolySetOfType hq (Fintype.card F + 1, 2)).ncard +
      (ccCharPolySetOfType hq (Fintype.card F + sqrtCard F + 1, 1)).ncard +
      (ccCharPolySetOfType hq (Fintype.card F + 2 * sqrtCard F + 1, 0)).ncard =
      Fintype.card F - 1 := by
  simp only [ncard_ccCharPolySetOfType]
  exact sum_ncard_ccParamSetOfType_eq hq

/-- Curve type `(q + √q + 1, 1)` is realized by a curve `C_c` (`c ≠ 0`) over every finite field `F`
of square cardinality `q`. -/
theorem ccParamSetOfType_caseIV_nonempty (hq : IsSquare (Fintype.card F)) :
    (ccParamSetOfType F (Fintype.card F + sqrtCard F + 1, 1)).Nonempty := by
  refine Set.nonempty_of_ncard_ne_zero ?_
  rw [ncard_ccParamSetOfType_caseIV hq]
  have := two_le_sqrtCard hq
  omega

/-- Curve type `(q + 1, 1)` is realized by a curve `C_c` (`c ≠ 0`) if and only if
`sqrtCard F % 3 ≠ 0`. -/
theorem ccParamSetOfType_caseII_nonempty_iff (hq : IsSquare (Fintype.card F)) :
    (ccParamSetOfType F (Fintype.card F + 1, 1)).Nonempty ↔ sqrtCard F % 3 ≠ 0 := by
  obtain ⟨hII0, hII1, hII2⟩ := ncard_ccParamSetOfType_caseII hq
  refine ⟨fun hne hm0 ↦ ?_, fun hm ↦ Set.nonempty_of_ncard_ne_zero ?_⟩
  · have h0 := hII0 hm0
    exact (Set.ncard_pos (Set.toFinite _)).mpr hne |>.ne' h0
  · rcases (by omega : sqrtCard F % 3 = 1 ∨ sqrtCard F % 3 = 2) with hm1 | hm2
    · rw [hII1 hm1]; decide
    · rw [hII2 hm2]; decide

/-- Whenever `3 ≤ sqrtCard F` (i.e., `q ≥ 9`), each of the curve types `(q - √q + 1, 0)`,
`(q + 1, 2)`, and `(q + 2√q + 1, 0)` is realized by at least one curve `C_c` (`c ≠ 0`). -/
theorem ccParamSetOfType_nonempty_of_three_le_sqrtCard (hq : IsSquare (Fintype.card F))
    (hr : 3 ≤ sqrtCard F) :
    (ccParamSetOfType F (Fintype.card F - sqrtCard F + 1, 0)).Nonempty ∧
      (ccParamSetOfType F (Fintype.card F + 1, 2)).Nonempty ∧
      (ccParamSetOfType F (Fintype.card F + 2 * sqrtCard F + 1, 0)).Nonempty := by
  obtain ⟨hI0, hI1, hI2⟩ := ncard_ccParamSetOfType_caseI hq
  obtain ⟨hIII0, hIII1, hIII2⟩ := ncard_ccParamSetOfType_caseIII hq
  obtain ⟨hV0, hV1, hV2⟩ := ncard_ccParamSetOfType_caseV hq
  have hsq := sqrtCard_sq hq
  refine ⟨Set.nonempty_of_ncard_ne_zero ?_, Set.nonempty_of_ncard_ne_zero ?_,
    Set.nonempty_of_ncard_ne_zero ?_⟩
  · rcases (by omega : sqrtCard F % 3 = 0 ∨ sqrtCard F % 3 = 1 ∨ sqrtCard F % 3 = 2) with
      hm0 | hm1 | hm2
    · rw [(hI0 hm0).2]; have : sqrtCard F + 6 ≤ Fintype.card F := by nlinarith
      omega
    · rw [(hI1 hm1).2]; have : sqrtCard F + 6 ≤ Fintype.card F := by nlinarith
      omega
    · rw [(hI2 hm2).2]; have hr5 : 5 ≤ sqrtCard F := by omega
      have : sqrtCard F + 20 ≤ Fintype.card F := by nlinarith
      omega
  · rcases (by omega : sqrtCard F % 3 = 0 ∨ sqrtCard F % 3 = 1 ∨ sqrtCard F % 3 = 2) with
      hm0 | hm1 | hm2
    · rw [(hIII0 hm0).2]; have : sqrtCard F + 6 ≤ Fintype.card F := by nlinarith
      omega
    · rw [(hIII1 hm1).2]; have hr4 : 4 ≤ sqrtCard F := by omega
      have : sqrtCard F + 12 ≤ Fintype.card F := by nlinarith
      omega
    · rw [(hIII2 hm2).2]; have hr5 : 5 ≤ sqrtCard F := by omega
      have : sqrtCard F + 20 ≤ Fintype.card F := by nlinarith
      omega
  · rcases (by omega : sqrtCard F % 3 = 0 ∨ sqrtCard F % 3 = 1 ∨ sqrtCard F % 3 = 2) with
      hm0 | hm1 | hm2
    · rw [(hV0 hm0).2]; have : sqrtCard F + 6 ≤ Fintype.card F := by nlinarith
      omega
    · rw [(hV1 hm1).2]; have hr4 : 4 ≤ sqrtCard F := by omega
      have : sqrtCard F + 12 ≤ Fintype.card F := by nlinarith
      omega
    · rw [(hV2 hm2).2]; have hr5 : 5 ≤ sqrtCard F := by omega
      have : sqrtCard F + 20 ≤ Fintype.card F := by nlinarith
      omega

end CompleteEnumeration

end Papers.arxiv_2610_09672
