module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.PlaneIntersectionMult

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AdjoinRoot

/-!
# Mirror Curve Intersection Multiplicities and Non-Hermitian Bounds

Mirror-curve intersection multiplicities, Bézout bounds, rational-inflexion multiplicity bounds,
and point-count bounds for non-Hermitian curves `C_A` in `arXiv:2610.09672v1` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2610.09672».mirrorIntersectionMult`,
  `Papers.«arxiv-2610.09672».ratMirrorIntersectionMult`
* `Papers.«arxiv-2610.09672».sum_ratMirrorIntersectionMult_le_and_sum_mirrorIntersectionMult_eq`
* `Papers.«arxiv-2610.09672».sqrtCard_add_one_le_ratMirrorIntersectionMult_of_isRatInflexion`,
  `Papers.«arxiv-2610.09672».sqrtCard_add_one_le_mirrorIntersectionMult_of_isRatInflexion`,
  `Papers.«arxiv-2610.09672».exists_counterexample_mirrorInter_geom_inflexion`,
  `Papers.«arxiv-2610.09672».not_forall_sqrtCard_add_one_le_mirrorIntersectionMult`
* `Papers.«arxiv-2610.09672».ratPointCount_add_sqrtCard_mul_ratInflexionCount_le`,
  `Papers.«arxiv-2610.09672».ratInflexionCount_le_sqrtCard_add_one_of_not_isHermitianCurve`,
  `Papers.«arxiv-2610.09672».ratPointCount_le_sq_of_not_isHermitianCurve`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`):
  * Lemma (`\label{mirror-inter}`, lines 128--137): mirror intersection Bézout identity,
    rational-inflexion multiplicity lower bound `i(C_A · C_{A^*}; P) ≥ √q + 1`, and point-count
    bound `N_q(C_A) ≤ (√q + 1)²` for non-Hermitian `C_A`.

## Formalization Notes

* **Lemma 3(ii) (`\label{mirror-inter}`, `Hom-Kim-arXiv.tex:132`, `arXiv:2610.09672v1`)**:
  The statement *"If `P` is an inflexion of `C_A`, then `i(C_A · C_{A^*}; P) ≥ √q + 1`"* omits
  the `𝔽_q`-rationality hypothesis `P ∈ C_A(𝔽_q)` required by its proof's appeal to Proposition
  `\label{mirror}(ii)`. Without `𝔽_q`-rationality, the geometric statement fails over
  `F = GaloisField 2 2` (`q = 4`): for `η ∈ 𝔽_4 \ 𝔽_2`, `A = !![1, 0, 0; 0, η, 1; 0, 1, 0]`
  defines a non-Hermitian curve `C_A` possessing a geometric inflexion
  `P = [1 : 1 : z₀] ∈ ℙ²(\overline{𝔽}_4)` (with `z₀² + z₀ + η² = 0`) that does not lie on the
  mirror curve `C_{A^*}`, giving `i(C_A · C_{A^*}; P) = 0 < 3 = √q + 1`
  (`exists_counterexample_mirrorInter_geom_inflexion`,
  `not_forall_sqrtCard_add_one_le_mirrorIntersectionMult`). Restoring the intended hypothesis
  `IsRatInflexion A P` recovers `sqrtCard_add_one_le_ratMirrorIntersectionMult_of_isRatInflexion`
  and `sqrtCard_add_one_le_mirrorIntersectionMult_of_isRatInflexion`.
-/

public section

open scoped Polynomial Matrix LinearAlgebra.Projectivization
open Matrix (GeneralLinearGroup)

namespace Papers.arxiv_2610_09672

/-! ### 1. Mirror Intersection Multiplicities and Bounds for Non-Hermitian Curves -/

section MirrorIntersection

variable {F : Type*} [Field F] [Fintype F]

private lemma sqrtCard_ne_zero (hq : IsSquare (Fintype.card F)) : sqrtCard F ≠ 0 := by
  have := two_le_sqrtCard hq; omega

private lemma finiteDimensional_localQuot_of_mem {K : Type*} [Field K]
    {d₁ d₂ : ℕ} {F₁ F₂ : MvPolynomial (Fin 3) K}
    (hF₁ : F₁.IsHomogeneous d₁) (hirr : Irreducible F₁)
    (hF₂ : F₂.IsHomogeneous d₂) (hndvd : ¬ F₁ ∣ F₂)
    {P : ℙ K (Fin 3 → K)} (hP : P ∈ F₁.projectiveZeroSet K ∩ F₂.projectiveZeroSet K)
    {i : Fin 3} (hPopen : P ∈ Projectivization.affineOpen i) :
    FiniteDimensional K (Localization.AtPrime
        (MvPolynomial.vanishingIdeal K {Projectivization.affineChart i P}) ⧸
      (Ideal.span {TauCeti.dehomogenize i F₁, TauCeti.dehomogenize i F₂}).map
        (algebraMap (MvPolynomial (Fin 2) K)
          (Localization.AtPrime
            (MvPolynomial.vanishingIdeal K {Projectivization.affineChart i P})))) := by
  have hpos : 1 ≤ localIntersectionMult F₁ F₂ P :=
    one_le_localIntersectionMult_of_mem hF₁ hirr hF₂ hndvd hP
  rw [localIntersectionMult_eq_of_mem_affineOpen hF₁ hF₂ hPopen] at hpos
  exact FiniteDimensional.of_finrank_pos (by omega)

/-- Geometric local intersection multiplicity `i(C_A · C_{A^*}; P)` of a Hermitian-relative curve
`C_A` and its mirror `C_{A^*}` at `P ∈ ℙ²(\overline{𝔽}_q)`. -/
noncomputable def mirrorIntersectionMult (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F)
    (P : ℙ (AlgebraicClosure F) (Fin 3 → AlgebraicClosure F)) : ℕ :=
  localIntersectionMult ((curvePoly A.1).map (algebraMap F (AlgebraicClosure F)))
    ((curvePoly (mirrorMatrix hq A).1).map (algebraMap F (AlgebraicClosure F))) P

/-- Definitional unfolding of `mirrorIntersectionMult`. -/
theorem mirrorIntersectionMult_def (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F)
    (P : ℙ (AlgebraicClosure F) (Fin 3 → AlgebraicClosure F)) :
    mirrorIntersectionMult hq A P =
      localIntersectionMult ((curvePoly A.1).map (algebraMap F (AlgebraicClosure F)))
        ((curvePoly (mirrorMatrix hq A).1).map (algebraMap F (AlgebraicClosure F))) P := by rfl

/-- Local intersection multiplicity `i(C_A · C_{A^*}; P)` at an `𝔽_q`-rational point
`P ∈ ℙ²(𝔽_q)`. -/
noncomputable def ratMirrorIntersectionMult (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) : ℕ :=
  mirrorIntersectionMult hq A (RingHom.mapProjective (algebraMap F (AlgebraicClosure F)) P)

/-- Definitional unfolding of `ratMirrorIntersectionMult`. -/
theorem ratMirrorIntersectionMult_def (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    ratMirrorIntersectionMult hq A P =
      mirrorIntersectionMult hq A
        (RingHom.mapProjective (algebraMap F (AlgebraicClosure F)) P) := by rfl

/-- `@[simp]` bridge from `ratMirrorIntersectionMult` to `mirrorIntersectionMult`. -/
@[simp, grind =]
theorem ratMirrorIntersectionMult_eq (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) (P : ℙ F (Fin 3 → F)) :
    ratMirrorIntersectionMult hq A P =
      mirrorIntersectionMult hq A
        (RingHom.mapProjective (algebraMap F (AlgebraicClosure F)) P) := by rfl

private lemma curvePoly_map_data (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F} (hA : ¬ IsHermitianCurve hq A) :
    let K := AlgebraicClosure F
    let F₁ := (curvePoly A.1).map (algebraMap F K)
    let F₂ := (curvePoly (mirrorMatrix hq A).1).map (algebraMap F K)
    F₁.IsHomogeneous (sqrtCard F + 1) ∧ Irreducible F₁ ∧
      F₂.IsHomogeneous (sqrtCard F + 1) ∧ ¬ F₁ ∣ F₂ ∧
      F₁.projectiveZeroSet K = curveGeomPoints A ∧
      F₂.projectiveZeroSet K = curveGeomPoints (mirrorMatrix hq A) := by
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
    ext P
    induction P using Projectivization.ind with | h v hv =>
    rw [((isHomogeneous_curvePoly B.1).map (algebraMap F K)).mem_projectiveZeroSet_mk_iff hv,
      mem_curveGeomPoints_mk_iff B hv, MvPolynomial.aeval_map_algebraMap]
  refine ⟨hF₁, hirr₁, hF₂, ?_, hZ A, hZ (mirrorMatrix hq A)⟩
  rintro ⟨Q, hQ⟩
  change F₂ = F₁ * Q at hQ
  have hne₁ : F₁ ≠ 0 := hirr₁.ne_zero
  have hne₂ : F₂ ≠ 0 := hirr₂.ne_zero
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hne₂)
  have hdegQ : Q.totalDegree = 0 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hne₁ hQ_ne
    rw [← hQ, hF₂.totalDegree hne₂, hF₁.totalDegree hne₁] at hmul
    omega
  have hQC : Q = MvPolynomial.C (Q.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegQ
  have hc0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQC, h0, map_zero])
  apply hA
  rw [isHermitianCurve_iff_curveGeomPoints_eq_mirror hq A, ← hZ A, ← hZ (mirrorMatrix hq A)]
  change F₁.projectiveZeroSet K = F₂.projectiveZeroSet K
  rw [hQ, hQC]
  ext P
  induction P using Projectivization.ind with | h v hv =>
  rw [hF₁.mem_projectiveZeroSet_mk_iff hv,
    (hF₁.mul (MvPolynomial.isHomogeneous_C _ _)).mem_projectiveZeroSet_mk_iff hv,
    map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    mul_eq_zero_iff_right hc0]

/-- **Lemma 3(i)** (`\label{mirror-inter}`): if `C_A` is not a Hermitian curve, the sum of mirror
intersection multiplicities over `C_A(𝔽_q)` is at most the geometric sum over `C_A(\overline{𝔽}_q)`,
which equals `(√q + 1)²` by Bézout's theorem. -/
theorem sum_ratMirrorIntersectionMult_le_and_sum_mirrorIntersectionMult_eq
    (hq : IsSquare (Fintype.card F)) {A : GeneralLinearGroup (Fin 3) F}
    (hA : ¬ IsHermitianCurve hq A) :
    (∑ᶠ P ∈ curveRatPoints A, ratMirrorIntersectionMult hq A P ≤
        ∑ᶠ Q ∈ curveGeomPoints A, mirrorIntersectionMult hq A Q) ∧
      ∑ᶠ Q ∈ curveGeomPoints A, mirrorIntersectionMult hq A Q = (sqrtCard F + 1) ^ 2 := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  obtain ⟨hF₁, hirr₁, hF₂, hndvd, hZ₁, hZ₂⟩ := curvePoly_map_data hq hA
  let K := AlgebraicClosure F
  let F₁ := (curvePoly A.1).map (algebraMap F K)
  let F₂ := (curvePoly (mirrorMatrix hq A).1).map (algebraMap F K)
  have hbez : ∑ᶠ Q : ℙ K (Fin 3 → K), mirrorIntersectionMult hq A Q = (sqrtCard F + 1) ^ 2 := by
    simpa only [mirrorIntersectionMult_def, sq] using
      finsum_localIntersectionMult_eq_mul hF₁ hirr₁ hF₂ hndvd
  have hsupp_sub : Function.support (mirrorIntersectionMult hq A) ⊆
      curveGeomPoints A ∩ curveGeomPoints (mirrorMatrix hq A) := by
    intro Q hQ
    rw [← hZ₁, ← hZ₂]
    by_contra hnot
    exact Function.mem_support.mp hQ (localIntersectionMult_eq_zero_of_notMem hF₁ hF₂ hnot)
  have hfin_supp : (Function.support (mirrorIntersectionMult hq A)).Finite := by
    have hrel : IsRelPrime F₁ F₂ := (hirr₁.dvd_or_isRelPrime (n := F₂)).resolve_left hndvd
    have hfin_inter := hF₁.finite_inter_projectiveZeroSet K hF₂ hrel
    rw [hZ₁, hZ₂] at hfin_inter
    exact hfin_inter.subset hsupp_sub
  have hgeom_eq : ∑ᶠ Q ∈ curveGeomPoints A, mirrorIntersectionMult hq A Q =
      (sqrtCard F + 1) ^ 2 := by
    rw [← hbez, ← finsum_mem_univ (mirrorIntersectionMult hq A)]
    exact finsum_mem_inter_support_eq' (mirrorIntersectionMult hq A) (curveGeomPoints A) Set.univ
      fun Q hQ ↦ ⟨fun _ ↦ trivial, fun _ ↦ (hsupp_sub hQ).1⟩
  refine ⟨?_, hgeom_eq⟩
  let emb : ℙ F (Fin 3 → F) → ℙ K (Fin 3 → K) := RingHom.mapProjective (algebraMap F K)
  have hemb_inj : Function.Injective emb := RingHom.mapProjective_injective (algebraMap F K)
  let hFinR : (curveRatPoints A).Finite := Set.toFinite (curveRatPoints A)
  let S_rat : Finset (ℙ F (Fin 3 → F)) := hFinR.toFinset
  let T_geom : Finset (ℙ K (Fin 3 → K)) := hfin_supp.toFinset
  have hrat_sum : ∑ᶠ P ∈ curveRatPoints A, ratMirrorIntersectionMult hq A P =
      ∑ Q ∈ S_rat.image emb, mirrorIntersectionMult hq A Q := by
    have hset : (S_rat : Set (ℙ F (Fin 3 → F))) = curveRatPoints A := hFinR.coe_toFinset
    rw [← hset, finsum_mem_coe_finset, Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
    rfl
  have hgeom_sum : ∑ᶠ Q ∈ curveGeomPoints A, mirrorIntersectionMult hq A Q =
      ∑ Q ∈ T_geom, mirrorIntersectionMult hq A Q := by
    have hset : (T_geom : Set (ℙ K (Fin 3 → K))) =
        Function.support (mirrorIntersectionMult hq A) := hfin_supp.coe_toFinset
    rw [← finsum_mem_coe_finset, hset]
    exact finsum_mem_inter_support_eq' (mirrorIntersectionMult hq A) (curveGeomPoints A)
      (Function.support (mirrorIntersectionMult hq A))
      fun _ hQ ↦ ⟨fun _ ↦ hQ, fun _ ↦ (hsupp_sub hQ).1⟩
  rw [hrat_sum, hgeom_sum]
  refine Finset.sum_le_sum_of_ne_zero fun Q _ hQ_ne ↦ ?_
  exact hfin_supp.mem_toFinset.mpr (Function.mem_support.mpr hQ_ne)

private noncomputable def projXZero {K : Type*} [Field K] : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else (0 : K[X]))
private lemma projXZero_X0 {K : Type*} [Field K] :
    projXZero (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = Polynomial.X := by
  rw [projXZero, MvPolynomial.aeval_X]; rfl
private lemma projXZero_X1 {K : Type*} [Field K] :
    projXZero (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = 0 := by
  rw [projXZero, MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
private lemma fin2_eq_zero_or_one (k : Fin 2) : k = 0 ∨ k = 1 := by omega

private lemma eval_zero_projXZero {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    Polynomial.eval 0 (projXZero f) = MvPolynomial.eval 0 f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [projXZero, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C,
      MvPolynomial.eval_C]
  | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
  | mul_X f₁ k h₁ =>
    rw [map_mul, Polynomial.eval_mul, map_mul, h₁]
    rcases fin2_eq_zero_or_one k with rfl | rfl
    · rw [projXZero_X0, Polynomial.eval_X, MvPolynomial.eval_X, Pi.zero_apply]
    · rw [projXZero_X1, Polynomial.eval_zero, MvPolynomial.eval_X, Pi.zero_apply]

private lemma sub_aeval_X0_projXZero_mem {K : Type*} [Field K] (d : ℕ)
    (f : MvPolynomial (Fin 2) K) :
    f - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (projXZero f) ∈
      Ideal.span {MvPolynomial.X (0 : Fin 2) ^ d, MvPolynomial.X (1 : Fin 2)} := by
  let J0 : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2) ^ d, MvPolynomial.X (1 : Fin 2)}
  let qHom : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K ⧸ J0 :=
    Ideal.Quotient.mkₐ K J0
  suffices hq : qHom (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (projXZero f)) = qHom f from
    Ideal.Quotient.eq.mp hq.symm
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [projXZero, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X f₁ k h₁ =>
    rw [map_mul, map_mul, map_mul, map_mul, h₁]
    rcases fin2_eq_zero_or_one k with rfl | rfl
    · rw [projXZero_X0, Polynomial.aeval_X]
    · have hx1 : qHom (MvPolynomial.X 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      rw [projXZero_X1, map_zero, map_zero, hx1]

private lemma projXZero_aeval_X0 {K : Type*} [Field K] (p : K[X]) :
    projXZero (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p) = p := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, projXZero, MvPolynomial.aeval_C,
      Polynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.aeval_X,
      map_mul, map_pow, projXZero_X0, projXZero, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]

private lemma ker_mkQ_comp_projXZero {K : Type*} [Field K] (r : ℕ) :
    RingHom.ker ((Ideal.Quotient.mkₐ K (Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)})).comp
      projXZero).toRingHom =
      Ideal.span {MvPolynomial.X (0 : Fin 2) ^ (r + 1), MvPolynomial.X 1} := by
  let I : Ideal K[X] := Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)}
  let J0 : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2) ^ (r + 1), MvPolynomial.X 1}
  apply le_antisymm
  · intro p hp
    have hp_diff : p - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (projXZero p) ∈ J0 :=
      sub_aeval_X0_projXZero_mem (r + 1) p
    have hp0 : Ideal.Quotient.mk I (projXZero p) = 0 := hp
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hp0
    obtain ⟨q, hq⟩ := hp0
    have himg_mem : Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (projXZero p) ∈ J0 := by
      have hgen : MvPolynomial.X (0 : Fin 2) ^ (r + 1) ∈ J0 :=
        Ideal.subset_span (Set.mem_insert _ _)
      rw [hq, map_mul, map_pow, Polynomial.aeval_X]
      exact Ideal.mul_mem_right _ J0 hgen
    have hsum := J0.add_mem hp_diff himg_mem
    rwa [sub_add_cancel] at hsum
  · rw [Ideal.span_le]
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp1
    · change Ideal.Quotient.mk I (projXZero (MvPolynomial.X 0 ^ (r + 1))) = 0
      rw [map_pow, projXZero_X0, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    · rw [Set.mem_singleton_iff.mp hp1]
      change Ideal.Quotient.mk I (projXZero (MvPolynomial.X 1)) = 0
      rw [projXZero_X1, map_zero]

private lemma isUnit_mkQ_projXZero_of_mem_primeCompl {K : Type*} [Field K] (r : ℕ)
    {s : MvPolynomial (Fin 2) K}
    (hs : s ∈ (MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}).primeCompl) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)}) (projXZero s)) := by
  let I : Ideal K[X] := Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)}
  have hs0 : MvPolynomial.eval 0 s ≠ 0 := by
    rwa [Ideal.mem_primeCompl_iff, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      MvPolynomial.aeval_eq_eval] at hs
  have hroot : Polynomial.IsRoot (projXZero s - Polynomial.C (MvPolynomial.eval 0 s)) 0 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, eval_zero_projXZero, Polynomial.eval_C,
      sub_self]
  obtain ⟨w0, hw0⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rw [map_zero, sub_zero] at hw0
  have hs_split : projXZero s = Polynomial.C (MvPolynomial.eval 0 s) + Polynomial.X * w0 := by
    rw [← hw0, add_sub_cancel]
  have hx_nil : IsNilpotent (Ideal.Quotient.mk I (Polynomial.X * w0)) := by
    refine ⟨r + 1, ?_⟩
    rw [← map_pow, mul_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
  have hc_unit : IsUnit (Ideal.Quotient.mk I (Polynomial.C (MvPolynomial.eval 0 s))) := by
    rw [← Polynomial.algebraMap_eq]
    exact (isUnit_iff_ne_zero.mpr hs0).map (algebraMap K (K[X] ⧸ I))
  rw [hs_split, map_add]
  exact hx_nil.isUnit_add_left_of_commute hc_unit (Commute.all _ _)

private lemma finrank_quot_X_pow {K : Type*} [Field K] (r : ℕ) :
    Module.finrank K (K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)}) = r + 1 := by
  let gPol : K[X] := Polynomial.X ^ (r + 1)
  have hmonic : gPol.Monic := Polynomial.monic_X_pow (r + 1)
  change Module.finrank K (AdjoinRoot gPol) = r + 1
  rw [(AdjoinRoot.powerBasis hmonic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    Polynomial.natDegree_X_pow]

private noncomputable def localQuotEvHom {K : Type*} [Field K] (r : ℕ) :
    Localization.AtPrime (MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}) →ₐ[K]
      K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)} :=
  IsLocalization.liftAlgHom
    (M := (MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}).primeCompl)
    (f := (Ideal.Quotient.mkₐ K (Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)})).comp projXZero)
    fun y ↦ by
      change IsUnit (Ideal.Quotient.mk _ (projXZero y.1))
      exact isUnit_mkQ_projXZero_of_mem_primeCompl r y.2

private lemma localQuotEvHom_algebraMap {K : Type*} [Field K] (r : ℕ)
    (p : MvPolynomial (Fin 2) K) :
    localQuotEvHom r
      (algebraMap (MvPolynomial (Fin 2) K)
        (Localization.AtPrime (MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)})) p) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)}) (projXZero p) := by
  unfold localQuotEvHom
  change IsLocalization.lift _ (algebraMap _ _ p) = _
  rw [IsLocalization.lift_eq]
  rfl

private lemma ker_localQuotEvHom {K : Type*} [Field K] (r : ℕ) :
    RingHom.ker (localQuotEvHom (K := K) r).toRingHom =
      (Ideal.span {MvPolynomial.X 0 ^ (r + 1), MvPolynomial.X 1}).map
        (algebraMap (MvPolynomial (Fin 2) K)
          (Localization.AtPrime (MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}))) := by
  let m0 : Ideal (MvPolynomial (Fin 2) K) := MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}
  let S := Localization.AtPrime m0
  have hker_eq := ker_mkQ_comp_projXZero (K := K) r
  apply le_antisymm
  · intro z hz
    obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq m0.primeCompl z
    have hmul : localQuotEvHom r (IsLocalization.mk' S p s) *
        localQuotEvHom r (algebraMap (MvPolynomial (Fin 2) K) S s.1) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)}) (projXZero p) := by
      rw [← map_mul, IsLocalization.mk'_spec, localQuotEvHom_algebraMap]
    change localQuotEvHom r (IsLocalization.mk' S p s) = 0 at hz
    rw [hz, zero_mul] at hmul
    have hp_ker : p ∈ RingHom.ker
        ((Ideal.Quotient.mkₐ K (Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)})).comp
          projXZero).toRingHom := hmul.symm
    have hp_J0 : p ∈ Ideal.span {MvPolynomial.X 0 ^ (r + 1), MvPolynomial.X 1} := by
      rwa [← hker_eq]
    obtain ⟨us, hus⟩ := IsLocalization.map_units S s
    have hmk' : IsLocalization.mk' S p s =
        algebraMap (MvPolynomial (Fin 2) K) S p * (↑us⁻¹ : S) := by
      have h1 : IsLocalization.mk' S p s * (us : S) = algebraMap (MvPolynomial (Fin 2) K) S p :=
        by rw [hus, IsLocalization.mk'_spec]
      simpa [mul_assoc] using congrArg (· * (↑us⁻¹ : S)) h1
    rw [hmk']
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hp_J0)
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have hp_ker : p ∈ RingHom.ker
        ((Ideal.Quotient.mkₐ K (Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)})).comp
          projXZero).toRingHom := by
      rwa [hker_eq]
    change localQuotEvHom r (algebraMap (MvPolynomial (Fin 2) K) S p) = 0
    rw [localQuotEvHom_algebraMap]
    exact hp_ker

private lemma localQuot_power_bound {K : Type*} [Field K] (r : ℕ) :
    Module.finrank K
      (Localization.AtPrime (MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}) ⧸
        (Ideal.span {MvPolynomial.X 0 ^ (r + 1), MvPolynomial.X 1}).map
          (algebraMap (MvPolynomial (Fin 2) K)
            (Localization.AtPrime (MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)})))) =
      r + 1 := by
  let m0 : Ideal (MvPolynomial (Fin 2) K) := MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}
  let S := Localization.AtPrime m0
  let J0L : Ideal S := (Ideal.span {MvPolynomial.X 0 ^ (r + 1), MvPolynomial.X 1}).map
    (algebraMap (MvPolynomial (Fin 2) K) S)
  let I : Ideal K[X] := Ideal.span {(Polynomial.X : K[X]) ^ (r + 1)}
  have hloc_ker : RingHom.ker (localQuotEvHom (K := K) r).toRingHom = J0L :=
    ker_localQuotEvHom r
  let qMap : (S ⧸ J0L) →ₗ[K] K[X] ⧸ I :=
    Submodule.liftQ (J0L.restrictScalars K) (localQuotEvHom (K := K) r).toLinearMap fun z hz ↦ by
      change localQuotEvHom r z = 0
      change z ∈ RingHom.ker (localQuotEvHom (K := K) r).toRingHom
      rwa [hloc_ker]
  have hqMap_bij : Function.Bijective qMap := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨z₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      change localQuotEvHom r z₁ = localQuotEvHom r z₂ at h
      refine Ideal.Quotient.eq.mpr ?_
      rw [← hloc_ker]
      change localQuotEvHom r (z₁ - z₂) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr h
    · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨Ideal.Quotient.mk J0L
        (algebraMap (MvPolynomial (Fin 2) K) S (Polynomial.aeval (MvPolynomial.X 0) p)), ?_⟩
      change localQuotEvHom r
        (algebraMap (MvPolynomial (Fin 2) K) S (Polynomial.aeval (MvPolynomial.X 0) p)) = _
      rw [localQuotEvHom_algebraMap, projXZero_aeval_X0]
  rw [(LinearEquiv.ofBijective qMap hqMap_bij).finrank_eq, finrank_quot_X_pow]

private lemma finrank_quot_le_of_le {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    {I₁ I₂ : Ideal L} (h : I₁ ≤ I₂) [FiniteDimensional K (L ⧸ I₁)] :
    Module.finrank K (L ⧸ I₂) ≤ Module.finrank K (L ⧸ I₁) := by
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := Submodule.mapQ I₁ I₂ LinearMap.id h) fun y ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I₁ z, rfl⟩

private lemma vec3_001_ne_zero {K : Type*} [Zero K] [One K] [NeZero (1 : K)] :
    (![0, 0, (1 : K)] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
private lemma vec3_100_ne_zero {K : Type*} [Zero K] [One K] [NeZero (1 : K)] :
    (![1, 0, (0 : K)] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private lemma dehomogenize_two_curvePoly_mod_X_one {K : Type*} [Field K] [Algebra F K]
    (hq : IsSquare (Fintype.card F)) (B : GeneralLinearGroup (Fin 3) F)
    (hinf : IsInflexion K B (Projectivization.mk K ![0, 0, 1] vec3_001_ne_zero))
    (htan : Projectivization.mk K ![1, 0, 0] vec3_100_ne_zero ∈
      tangentLine K B (Projectivization.mk K ![0, 0, 1] vec3_001_ne_zero)) :
    TauCeti.dehomogenize 2 ((curvePoly B.1).map (algebraMap F K)) ∈
      Ideal.span {MvPolynomial.X 0 ^ (sqrtCard F + 1), MvPolynomial.X (1 : Fin 2)} := by
  let R := MvPolynomial (Fin 2) K
  let J0 : Ideal R := Ideal.span {MvPolynomial.X 0 ^ (sqrtCard F + 1), MvPolynomial.X (1 : Fin 2)}
  let g : R := TauCeti.dehomogenize 2 ((curvePoly B.1).map (algebraMap F K))
  let g0 : K[X] := projXZero g
  have hinf' := (isInflexion_iff K).mp hinf
  have hu0 : MvPolynomial.aeval (![0, 0, (1 : K)] : Fin 3 → K) (curvePoly B.1) = 0 :=
    (mem_curvePoints_mk_iff K B vec3_001_ne_zero).mp hinf'.1
  have htan0 : tangentCovec K B ![0, 0, 1] ⬝ᵥ ![1, 0, 0] = 0 :=
    (mem_tangentLine_mk_iff K B vec3_001_ne_zero vec3_100_ne_zero).mp htan
  have hwu0 : tangentCovec K B ![1, 0, 0] ⬝ᵥ ![0, 0, 1] = 0 :=
    ((isInflexion_iff_forall_tangentCovec_dotProduct_eq_zero K hq B vec3_001_ne_zero).mp hinf).2
      ![1, 0, 0] htan0
  have hg0_eq : g0 = lineRestrictionPoly K B ![0, 0, 1] ![1, 0, 0] := by
    rw [lineRestrictionPoly_def]
    let evalLine : MvPolynomial (Fin 3) K →ₐ[K] K[X] :=
      MvPolynomial.aeval (fun i : Fin 3 ↦
        Polynomial.C ((![0, 0, (1 : K)] : Fin 3 → K) i) +
          Polynomial.C ((![1, 0, (0 : K)] : Fin 3 → K) i) * Polynomial.X)
    change projXZero (TauCeti.dehomogenize 2 ((curvePoly B.1).map (algebraMap F K))) =
      evalLine ((curvePoly B.1).map (algebraMap F K))
    have h_eq (p : MvPolynomial (Fin 3) K) :
        projXZero (TauCeti.dehomogenize 2 p) = evalLine p := by
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hdehC : TauCeti.dehomogenize (R := K) (2 : Fin 3) (MvPolynomial.C c) =
            MvPolynomial.C c := by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
        change projXZero (TauCeti.dehomogenize 2 (MvPolynomial.C c)) = evalLine (MvPolynomial.C c)
        rw [hdehC, projXZero, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | mul_X p₁ i h₁ =>
        rw [map_mul, map_mul, map_mul, h₁, TauCeti.dehomogenize_X, MvPolynomial.aeval_X]
        rcases fin3_cases i with rfl | rfl | rfl
        · have hins0 : Fin.insertNth (α := fun _ ↦ R) 2 1 MvPolynomial.X 0 =
              MvPolynomial.X 0 := rfl
          rw [hins0, projXZero_X0]; simp
        · have hins1 : Fin.insertNth (α := fun _ ↦ R) 2 1 MvPolynomial.X 1 =
              MvPolynomial.X 1 := rfl
          rw [hins1, projXZero_X1]; simp
        · have hins2 : Fin.insertNth (α := fun _ ↦ R) 2 1 MvPolynomial.X 2 = 1 := rfl
          rw [hins2, map_one]; simp
    exact h_eq ((curvePoly B.1).map (algebraMap F K))
  have hg0_val : g0 =
      Polynomial.C (MvPolynomial.aeval (![1, 0, (0 : K)] : Fin 3 → K) (curvePoly B.1)) *
        Polynomial.X ^ (sqrtCard F + 1) := by
    rw [hg0_eq, lineRestrictionPoly_eq_of_mem_tangentLine K hq B hu0 htan0, hwu0, map_zero,
      zero_add, pow_succ]
    ring
  have hdiff : g - Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : R) g0 ∈ J0 :=
    sub_aeval_X0_projXZero_mem (sqrtCard F + 1) g
  have hval_mem : Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : R) g0 ∈ J0 := by
    rw [hg0_val, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact Ideal.mul_mem_left J0 _ (Ideal.subset_span (Set.mem_insert _ _))
  have hsum := J0.add_mem hdiff hval_mem
  rwa [sub_add_cancel] at hsum

private lemma exists_gl_std_tangent_frame (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {P : ℙ F (Fin 3 → F)} (hP : P ∈ curveRatPoints A) :
    ∃ T : GeneralLinearGroup (Fin 3) F,
      MvPolynomial.generalLinearProjectivizationEquiv F T
        (Projectivization.mk F ![0, 0, 1] vec3_001_ne_zero) = P ∧
      Projectivization.mk F ![1, 0, 0] vec3_100_ne_zero ∈
        tangentLine F (mirrorMatrix hq T * A * T)
          (Projectivization.mk F ![0, 0, 1] vec3_001_ne_zero) := by
  let u : Fin 3 → F := P.rep
  have hu : u ≠ 0 := P.rep_ne_zero
  have hu0 : MvPolynomial.eval u (curvePoly A.1) = 0 := by
    have hmk : Projectivization.mk F u hu ∈ curveRatPoints A := by
      rwa [Projectivization.mk_rep]
    exact (mem_curveRatPoints_mk_iff A hu).mp hmk
  let a : Fin 3 → F := tangentCovec F A u
  have ha : a ≠ 0 := tangentCovec_ne_zero F hq A hu
  have hau : a ⬝ᵥ u = 0 := by
    simpa [a, MvPolynomial.aeval_eq_eval] using
      (tangentCovec_dotProduct_self F A u).trans hu0
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, a k₀ ≠ 0 := Function.ne_iff.mp ha
  let w₁ : Fin 3 → F := Pi.single k₀ (a k₀)⁻¹
  have haw₁ : a ⬝ᵥ w₁ = 1 := by
    rw [dotProduct_single, mul_inv_cancel₀ hk₀]
  let φ : (Fin 3 → F) →ₗ[F] F :=
    { toFun := fun v ↦ a ⬝ᵥ v
      map_add' := fun x y ↦ dotProduct_add a x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hex_w₀ : ∃ w₀ : Fin 3 → F, a ⬝ᵥ w₀ = 0 ∧ ¬ ∃ c : F, w₀ = c • u := by
    have hker_dim : Module.finrank F (LinearMap.ker φ) = 2 := by
      have hsurj : Function.Surjective φ := fun y ↦
        ⟨y • w₁, by simp [φ, haw₁]⟩
      have hfr := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_fin_fun] at hfr
      omega
    let uKer : LinearMap.ker φ := ⟨u, hau⟩
    have huKer_ne : uKer ≠ 0 := fun h0 ↦ hu (congrArg Subtype.val h0)
    let spanU : Submodule F (LinearMap.ker φ) := Submodule.span F {uKer}
    have hne_top : spanU ≠ ⊤ := fun htop ↦ by
      have hle : Module.finrank F spanU = 1 := finrank_span_singleton huKer_ne
      rw [htop, finrank_top, hker_dim] at hle
      omega
    obtain ⟨⟨w₀, hw₀a⟩, hw₀_not⟩ : ∃ x : LinearMap.ker φ, x ∉ spanU := by
      by_contra! hall
      exact hne_top (top_unique fun x _ ↦ hall x)
    refine ⟨w₀, hw₀a, ?_⟩
    rintro ⟨c, rfl⟩
    exact hw₀_not (by
      change (c • uKer) ∈ spanU
      exact Submodule.smul_mem spanU c (Submodule.subset_span rfl))
  obtain ⟨w₀, haw₀, hw₀_not_smul⟩ := hex_w₀
  let cols : Fin 3 → Fin 3 → F := ![w₀, w₁, u]
  let Tmat : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j ↦ cols j i
  have hcol0 : Tmat *ᵥ ![1, 0, 0] = w₀ := by
    ext i; simp [Tmat, cols, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcol2 : Tmat *ᵥ ![0, 0, 1] = u := by
    ext i; simp [Tmat, cols, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hTcol : Tmat.col = cols := rfl
  have hli : LinearIndependent F Tmat.col := by
    rw [hTcol, Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    have hvec : c 0 • w₀ + c 1 • w₁ + c 2 • u = 0 := by simpa [cols] using hc
    have hdot_a : a ⬝ᵥ (c 0 • w₀ + c 1 • w₁ + c 2 • u) = 0 := by rw [hvec, dotProduct_zero]
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      haw₀, haw₁, hau, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, mul_zero,
      zero_add, add_zero] at hdot_a
    have hc0 : c 0 = 0 := by
      by_contra hc0
      apply hw₀_not_smul
      refine ⟨-(c 2 / c 0), funext fun i ↦ ?_⟩
      have hi := congrFun hvec i
      simp only [hdot_a, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul, div_mul_eq_mul_div,
        eq_neg_iff_add_eq_zero]
      rw [add_div_eq_mul_add_div _ _ hc0, div_eq_zero_iff]
      left
      linear_combination hi
    have hc2 : c 2 = 0 := by
      have hcu : c 2 • u = 0 := by simpa [hc0, hdot_a] using hvec
      exact (smul_eq_zero.mp hcu).resolve_right hu
    intro j
    fin_cases j
    · exact hc0
    · exact hdot_a
    · exact hc2
  have hunit : IsUnit Tmat := Matrix.linearIndependent_col_iff_isUnit.mp hli
  let T : GeneralLinearGroup (Fin 3) F := Matrix.GeneralLinearGroup.mk'' Tmat
    ((Matrix.isUnit_iff_isUnit_det Tmat).mp hunit)
  have hT_val : T.1 = Tmat := rfl
  have hP0_eq : MvPolynomial.generalLinearProjectivizationEquiv F T
      (Projectivization.mk F ![0, 0, 1] vec3_001_ne_zero) = P := by
    rw [MvPolynomial.generalLinearProjectivizationEquiv_mk]
    have hmap_id : T.1.map (algebraMap F F) *ᵥ ![0, 0, 1] = u := by
      simpa [Matrix.map_id, hT_val] using hcol2
    conv_rhs => rw [← Projectivization.mk_rep P]
    exact (Projectivization.mk_eq_mk_iff' F _ u _ hu).mpr ⟨1, by rw [one_smul, hmap_id]⟩
  have hEqv : InducesCurveEquiv T (mirrorMatrix hq T * A * T) A := by
    rw [inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq T (mirrorMatrix hq T * A * T) A]
    exact ⟨1, by simp [Units.val_mul, Matrix.sigmaCongruence_def]⟩
  refine ⟨T, hP0_eq, ?_⟩
  rw [← hEqv.mem_tangentLine_iff F hq (Projectivization.mk F ![0, 0, 1] vec3_001_ne_zero)
    (Projectivization.mk F ![1, 0, 0] vec3_100_ne_zero),
    MvPolynomial.generalLinearProjectivizationEquiv_mk,
    MvPolynomial.generalLinearProjectivizationEquiv_mk, mem_tangentLine_mk_iff]
  simpa [Matrix.map_id, hT_val, hcol2, hcol0] using haw₀

private lemma ratMirrorIntersectionMult_sigmaCongruence (hq : IsSquare (Fintype.card F))
    (T A : GeneralLinearGroup (Fin 3) F) (Q : ℙ F (Fin 3 → F)) :
    ratMirrorIntersectionMult hq A (MvPolynomial.generalLinearProjectivizationEquiv F T Q) =
      ratMirrorIntersectionMult hq (mirrorMatrix hq T * A * T) Q := by
  let K := AlgebraicClosure F
  let QK : ℙ K (Fin 3 → K) := RingHom.mapProjective (algebraMap F K) Q
  let TK : GeneralLinearGroup (Fin 3) K := GeneralLinearGroup.map (algebraMap F K) T
  have hTK_val : TK.1 = T.1.map (algebraMap F K) := rfl
  have hmap_equiv : RingHom.mapProjective (algebraMap F K)
      (MvPolynomial.generalLinearProjectivizationEquiv F T Q) =
      MvPolynomial.generalLinearProjectivizationEquiv K TK QK := by
    induction Q using Projectivization.ind with | h v hv =>
    change RingHom.mapProjective (algebraMap F K)
        (MvPolynomial.generalLinearProjectivizationEquiv F T (Projectivization.mk F v hv)) =
      MvPolynomial.generalLinearProjectivizationEquiv K TK
        (RingHom.mapProjective (algebraMap F K) (Projectivization.mk F v hv))
    rw [MvPolynomial.generalLinearProjectivizationEquiv_mk, RingHom.mapProjective_mk,
      RingHom.mapProjective_mk, MvPolynomial.generalLinearProjectivizationEquiv_mk]
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, funext fun i ↦ ?_⟩
    simp [hTK_val, Matrix.map_id, Matrix.mulVec, dotProduct, Function.comp_apply, map_sum]
  have hsubPoly (M : GeneralLinearGroup (Fin 3) F) :
      MvPolynomial.linearSubst TK.1 ((curvePoly M.1).map (algebraMap F K)) =
        (curvePoly (mirrorMatrix hq T * M * T).1).map (algebraMap F K) := by
    have hval : (mirrorMatrix hq T * M * T).1 =
        Matrix.sigmaCongruence (halfFrobenius hq) T.1 M.1 := by
      simp [Units.val_mul, Matrix.sigmaCongruence_def]
    rw [hval, ← linearSubst_curvePoly hq T.1 M.1]
    have h_eq (p : MvPolynomial (Fin 3) F) :
        MvPolynomial.linearSubst TK.1 (p.map (algebraMap F K)) =
          (MvPolynomial.linearSubst T.1 p).map (algebraMap F K) := by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
      | mul_X p₁ i h₁ =>
        rw [map_mul, map_mul, map_mul, map_mul, h₁, MvPolynomial.map_X,
          MvPolynomial.linearSubst_X, MvPolynomial.linearSubst_X, map_sum]
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        simp [hTK_val]
    exact h_eq (curvePoly M.1)
  have hBm : mirrorMatrix hq (mirrorMatrix hq T * A * T) =
      mirrorMatrix hq T * mirrorMatrix hq A * T := by
    simp [mirrorMatrix_mul, mirrorMatrix_mirrorMatrix, mul_assoc]
  rw [ratMirrorIntersectionMult_def, ratMirrorIntersectionMult_def, mirrorIntersectionMult_def,
    mirrorIntersectionMult_def, hmap_equiv,
    ← localIntersectionMult_linearSubst
      ((isHomogeneous_curvePoly A.1).map (algebraMap F K))
      ((isHomogeneous_curvePoly (mirrorMatrix hq A).1).map (algebraMap F K)) TK QK,
    hsubPoly A, hsubPoly (mirrorMatrix hq A), ← hBm]

private lemma sqrtCard_add_one_le_ratMirrorIntersectionMult_std
    (hq : IsSquare (Fintype.card F)) {B : GeneralLinearGroup (Fin 3) F}
    (hB_not : ¬ IsHermitianCurve hq B)
    (hP0B_inf : IsRatInflexion B (Projectivization.mk F ![0, 0, 1] vec3_001_ne_zero))
    (htanB : Projectivization.mk F ![1, 0, 0] vec3_100_ne_zero ∈
      tangentLine F B (Projectivization.mk F ![0, 0, 1] vec3_001_ne_zero)) :
    sqrtCard F + 1 ≤
      ratMirrorIntersectionMult hq B (Projectivization.mk F ![0, 0, 1] vec3_001_ne_zero) := by
  let K := AlgebraicClosure F
  let P0F : ℙ F (Fin 3 → F) := Projectivization.mk F ![0, 0, 1] vec3_001_ne_zero
  let P0K : ℙ K (Fin 3 → K) := Projectivization.mk K ![0, 0, 1] vec3_001_ne_zero
  let P1K : ℙ K (Fin 3 → K) := Projectivization.mk K ![1, 0, 0] vec3_100_ne_zero
  have hP0K_map : RingHom.mapProjective (algebraMap F K) P0F = P0K := by
    rw [RingHom.mapProjective_mk]
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, funext fun i ↦ ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;> simp
  have hP0Bm_inf : IsRatInflexion (mirrorMatrix hq B) P0F :=
    (isRatInflexion_mirrorMatrix_iff hq B P0F).mpr hP0B_inf
  have hP0BK_inf : IsInflexion K B P0K := by
    rw [← hP0K_map, isInflexion_mapProjective_iff K hq B P0F]
    exact hP0B_inf
  have hP0BmK_inf : IsInflexion K (mirrorMatrix hq B) P0K := by
    rw [← hP0K_map, isInflexion_mapProjective_iff K hq (mirrorMatrix hq B) P0F]
    exact hP0Bm_inf
  have htanBK : P1K ∈ tangentLine K B P0K := by
    have htanF : tangentCovec F B ![0, 0, 1] ⬝ᵥ ![1, 0, 0] = 0 :=
      (mem_tangentLine_mk_iff F B vec3_001_ne_zero vec3_100_ne_zero).mp htanB
    rw [mem_tangentLine_mk_iff]
    have hcov : tangentCovec K B ![0, 0, 1] ⬝ᵥ ![1, 0, 0] =
        algebraMap F K (tangentCovec F B ![0, 0, 1] ⬝ᵥ ![1, 0, 0]) := by
      simp [tangentCovec_apply, dotProduct, Fin.sum_univ_three, zero_pow (sqrtCard_ne_zero hq)]
    rw [hcov, htanF, map_zero]
  have htanBmK : P1K ∈ tangentLine K (mirrorMatrix hq B) P0K := by
    rwa [← hP0K_map, tangentLine_mirrorMatrix_eq_of_isRatInflexion K hq B hP0B_inf, hP0K_map]
  rw [ratMirrorIntersectionMult_def, mirrorIntersectionMult_def, hP0K_map]
  obtain ⟨hFB₁, hirrB₁, hFB₂, hndvdB, hZB₁, hZB₂⟩ := curvePoly_map_data hq hB_not
  have hP0_open : P0K ∈ Projectivization.affineOpen (2 : Fin 3) := by
    rw [Projectivization.mk_mem_affineOpen_iff]; simp
  have hchart0 : Projectivization.affineChart 2 P0K = (0 : Fin 2 → K) := by
    rw [Projectivization.affineChart_mk]
    ext k
    rcases fin2_eq_zero_or_one k with rfl | rfl
    · change (![0, 0, (1 : K)] : Fin 3 → K) 0 / (![0, 0, (1 : K)] : Fin 3 → K) 2 = 0
      simp
    · change (![0, 0, (1 : K)] : Fin 3 → K) 1 / (![0, 0, (1 : K)] : Fin 3 → K) 2 = 0
      simp
  have hP0_mem : P0K ∈ ((curvePoly B.1).map (algebraMap F K)).projectiveZeroSet K ∩
      ((curvePoly (mirrorMatrix hq B).1).map (algebraMap F K)).projectiveZeroSet K := by
    rw [hZB₁, hZB₂, curveGeomPoints_def, curveGeomPoints_def]
    exact ⟨((isInflexion_iff K).mp hP0BK_inf).1, ((isInflexion_iff K).mp hP0BmK_inf).1⟩
  have hFD_B := finiteDimensional_localQuot_of_mem hFB₁ hirrB₁ hFB₂ hndvdB hP0_mem hP0_open
  rw [localIntersectionMult_eq_of_mem_affineOpen hFB₁ hFB₂ hP0_open]
  rw [hchart0] at hFD_B ⊢
  let m0 := MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}
  let JB : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {TauCeti.dehomogenize 2 ((curvePoly B.1).map (algebraMap F K)),
      TauCeti.dehomogenize 2 ((curvePoly (mirrorMatrix hq B).1).map (algebraMap F K))}
  let J0 : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {MvPolynomial.X 0 ^ (sqrtCard F + 1), MvPolynomial.X (1 : Fin 2)}
  have hJB_le_J0 : JB ≤ J0 := by
    rw [Ideal.span_le]
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp2
    · exact dehomogenize_two_curvePoly_mod_X_one hq B hP0BK_inf htanBK
    · rw [Set.mem_singleton_iff.mp hp2]
      exact dehomogenize_two_curvePoly_mod_X_one hq (mirrorMatrix hq B) hP0BmK_inf htanBmK
  have hle := finrank_quot_le_of_le (K := K) (L := Localization.AtPrime m0)
    (Ideal.map_mono (f := algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime m0)) hJB_le_J0)
  rwa [localQuot_power_bound (K := K) (sqrtCard F)] at hle

/-- **Lemma 3(ii)** (`\label{mirror-inter}`): for a non-Hermitian curve `C_A` and any
`𝔽_q`-rational inflexion `P ∈ C_A(𝔽_q)`, the mirror intersection multiplicity satisfies
`√q + 1 ≤ i(C_A · C_{A^*}; P)`. -/
theorem sqrtCard_add_one_le_ratMirrorIntersectionMult_of_isRatInflexion
    (hq : IsSquare (Fintype.card F)) {A : GeneralLinearGroup (Fin 3) F}
    (hA : ¬ IsHermitianCurve hq A) {P : ℙ F (Fin 3 → F)} (hP : IsRatInflexion A P) :
    sqrtCard F + 1 ≤ ratMirrorIntersectionMult hq A P := by
  have hP_curve : P ∈ curveRatPoints A := by
    rw [curveRatPoints_def]
    exact ((isInflexion_iff F).mp (isRatInflexion_iff.mp hP)).1
  obtain ⟨T, hTP, htanB⟩ := exists_gl_std_tangent_frame hq A hP_curve
  let B : GeneralLinearGroup (Fin 3) F := mirrorMatrix hq T * A * T
  have hEqvA : InducesCurveEquiv T B A := by
    rw [inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq T B A]
    exact ⟨1, by simp [B, Units.val_mul, Matrix.sigmaCongruence_def]⟩
  have hEqvAB : AreProjectivelyEquivalentCurve A B := areProjectivelyEquivalentCurve_iff.mpr
    ⟨T, hEqvA⟩
  have hB_not : ¬ IsHermitianCurve hq B := mt (hEqvAB.isHermitianCurve_iff hq).mpr hA
  let P0F : ℙ F (Fin 3 → F) := Projectivization.mk F ![0, 0, 1] vec3_001_ne_zero
  have hP0B_inf : IsRatInflexion B P0F := by
    rw [isRatInflexion_iff, ← hEqvA.isInflexion_iff F hq P0F, hTP]
    exact isRatInflexion_iff.mp hP
  rw [← hTP, ratMirrorIntersectionMult_sigmaCongruence hq T A P0F]
  exact sqrtCard_add_one_le_ratMirrorIntersectionMult_std hq hB_not hP0B_inf htanB

/-- Geometric form of Lemma 3(ii): for a non-Hermitian curve `C_A` and an `𝔽_q`-rational inflexion
`P ∈ C_A(𝔽_q)`, `√q + 1 ≤ mirrorIntersectionMult hq A (mapProjective P)`. -/
theorem sqrtCard_add_one_le_mirrorIntersectionMult_of_isRatInflexion
    (hq : IsSquare (Fintype.card F)) {A : GeneralLinearGroup (Fin 3) F}
    (hA : ¬ IsHermitianCurve hq A) {P : ℙ F (Fin 3 → F)} (hP : IsRatInflexion A P) :
    sqrtCard F + 1 ≤
      mirrorIntersectionMult hq A (RingHom.mapProjective (algebraMap F (AlgebraicClosure F)) P) :=
  sqrtCard_add_one_le_ratMirrorIntersectionMult_of_isRatInflexion hq hA hP

/-- Sharp mirror-intersection inequality for non-Hermitian curves:
`N_q(C_A) + √q * I_q(C_A) ≤ (√q + 1)²`. -/
theorem ratPointCount_add_sqrtCard_mul_ratInflexionCount_le
    (hq : IsSquare (Fintype.card F)) {A : GeneralLinearGroup (Fin 3) F}
    (hA : ¬ IsHermitianCurve hq A) :
    ratPointCount A + sqrtCard F * ratInflexionCount A ≤ (sqrtCard F + 1) ^ 2 := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  obtain ⟨hle_geom, hgeom_eq⟩ := sum_ratMirrorIntersectionMult_le_and_sum_mirrorIntersectionMult_eq
    hq hA
  obtain ⟨hF₁, hirr₁, hF₂, hndvd, hZ₁, hZ₂⟩ := curvePoly_map_data hq hA
  let S : Finset (ℙ F (Fin 3 → F)) := (Set.toFinite (curveRatPoints A)).toFinset
  let Iset : Finset (ℙ F (Fin 3 → F)) := (Set.toFinite (ratInflexionPoints A)).toFinset
  have hI_sub : Iset ⊆ S := fun P hP ↦
    (Set.toFinite _).mem_toFinset.mpr
      (ratInflexionPoints_subset_curveRatPoints A ((Set.toFinite _).mem_toFinset.mp hP))
  have hcardS : S.card = ratPointCount A := by
    rw [ratPointCount_def, Set.ncard_eq_toFinset_card (curveRatPoints A) (Set.toFinite _)]
  have hcardI : Iset.card = ratInflexionCount A := by
    rw [ratInflexionCount_def, Set.ncard_eq_toFinset_card (ratInflexionPoints A) (Set.toFinite _)]
  have hfinsum : ∑ᶠ P ∈ curveRatPoints A, ratMirrorIntersectionMult hq A P =
      ∑ P ∈ S, ratMirrorIntersectionMult hq A P := by
    have hset : (S : Set (ℙ F (Fin 3 → F))) = curveRatPoints A := (Set.toFinite _).coe_toFinset
    rw [← hset, finsum_mem_coe_finset]
  have h1_le (P : ℙ F (Fin 3 → F)) (hP : P ∈ S) : 1 ≤ ratMirrorIntersectionMult hq A P := by
    have hPrat : P ∈ curveRatPoints A := (Set.toFinite _).mem_toFinset.mp hP
    have hPrm : P ∈ curveRatPoints (mirrorMatrix hq A) := by rwa [curveRatPoints_mirrorMatrix]
    let PK := RingHom.mapProjective (algebraMap F (AlgebraicClosure F)) P
    have hPK_mem : PK ∈ ((curvePoly A.1).map (algebraMap F (AlgebraicClosure F))).projectiveZeroSet
        (AlgebraicClosure F) ∩
        ((curvePoly (mirrorMatrix hq A).1).map
          (algebraMap F (AlgebraicClosure F))).projectiveZeroSet (AlgebraicClosure F) := by
      rw [hZ₁, hZ₂, curveGeomPoints_def, curveGeomPoints_def]
      exact ⟨(mapProjective_mem_curvePoints_iff (AlgebraicClosure F) A P).mpr hPrat,
        (mapProjective_mem_curvePoints_iff (AlgebraicClosure F) (mirrorMatrix hq A) P).mpr hPrm⟩
    exact one_le_localIntersectionMult_of_mem hF₁ hirr₁ hF₂ hndvd hPK_mem
  have hlow : ∑ P ∈ S, (1 + if P ∈ Iset then sqrtCard F else 0) ≤
      ∑ P ∈ S, ratMirrorIntersectionMult hq A P := by
    refine Finset.sum_le_sum fun P hP ↦ ?_
    split_ifs with hPI
    · have hinf : IsRatInflexion A P :=
        mem_ratInflexionPoints_iff.mp ((Set.toFinite _).mem_toFinset.mp hPI)
      have h := sqrtCard_add_one_le_ratMirrorIntersectionMult_of_isRatInflexion hq hA hinf
      omega
    · simpa using h1_le P hP
  have hlhs : ∑ P ∈ S, (1 + if P ∈ Iset then sqrtCard F else 0) =
      ratPointCount A + sqrtCard F * ratInflexionCount A := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcardS,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hI_sub, Finset.sum_const, smul_eq_mul,
      mul_comm, hcardI]
  calc ratPointCount A + sqrtCard F * ratInflexionCount A
      = ∑ P ∈ S, (1 + if P ∈ Iset then sqrtCard F else 0) := hlhs.symm
    _ ≤ ∑ P ∈ S, ratMirrorIntersectionMult hq A P := hlow
    _ = ∑ᶠ P ∈ curveRatPoints A, ratMirrorIntersectionMult hq A P := hfinsum.symm
    _ ≤ ∑ᶠ Q ∈ curveGeomPoints A, mirrorIntersectionMult hq A Q := hle_geom
    _ = (sqrtCard F + 1) ^ 2 := hgeom_eq

/-- If `C_A` is not a Hermitian curve, then `I_q(C_A) ≤ √q + 1`. -/
theorem ratInflexionCount_le_sqrtCard_add_one_of_not_isHermitianCurve
    (hq : IsSquare (Fintype.card F)) {A : GeneralLinearGroup (Fin 3) F}
    (hA : ¬ IsHermitianCurve hq A) :
    ratInflexionCount A ≤ sqrtCard F + 1 := by
  have h1 := ratPointCount_add_sqrtCard_mul_ratInflexionCount_le hq hA
  have h2 := ratInflexionCount_le_ratPointCount A
  have hmul : (sqrtCard F + 1) * ratInflexionCount A ≤ (sqrtCard F + 1) * (sqrtCard F + 1) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos _)

/-- **Lemma 3(iii)** (`\label{mirror-inter}`): if `C_A` is not a Hermitian curve, then
`N_q(C_A) ≤ (√q + 1)²`. -/
theorem ratPointCount_le_sq_of_not_isHermitianCurve
    (hq : IsSquare (Fintype.card F)) {A : GeneralLinearGroup (Fin 3) F}
    (hA : ¬ IsHermitianCurve hq A) :
    ratPointCount A ≤ (sqrtCard F + 1) ^ 2 := by
  have h := ratPointCount_add_sqrtCard_mul_ratInflexionCount_le hq hA
  omega

end MirrorIntersection

section MirrorIntersectionCounterexample

/-- Concrete counterexample over `F = GaloisField 2 2` (`q = 4`) showing that the geometric
mirror-intersection lower bound fails when the inflexion `P` is not assumed `𝔽_q`-rational: there
exist a non-Hermitian matrix `A ∈ GL(3, 𝔽_4)` and a geometric inflexion `P ∈ ℙ²(\overline{𝔽}_4)`
of `C_A` with `mirrorIntersectionMult hq A P = 0` (hence
`¬ sqrtCard F + 1 ≤ mirrorIntersectionMult hq A P`). -/
theorem exists_counterexample_mirrorInter_geom_inflexion :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    ∃ (hq : IsSquare (Fintype.card (GaloisField 2 2)))
      (A : GeneralLinearGroup (Fin 3) (GaloisField 2 2))
      (P : ℙ (AlgebraicClosure (GaloisField 2 2)) (Fin 3 → AlgebraicClosure (GaloisField 2 2))),
      ¬ IsHermitianCurve hq A ∧ IsInflexion (AlgebraicClosure (GaloisField 2 2)) A P ∧
        mirrorIntersectionMult hq A P = 0 ∧
        ¬ sqrtCard (GaloisField 2 2) + 1 ≤ mirrorIntersectionMult hq A P := by
  let F := GaloisField 2 2; let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  let hq : IsSquare (Fintype.card F) := ⟨2, by rw [hcard]⟩
  have hsqrt : sqrtCard F = 2 := by rw [sqrtCard_def, hcard]; exact Nat.sqrt_eq 2
  obtain ⟨m, hm, hp, hsqrt_p, _⟩ := exists_prime_pow_sqrtCard hq
  have hrc : ringChar F = 2 := by
    have hle : ringChar F ≤ ringChar F ^ m := by simpa using Nat.pow_le_pow_right hp.pos hm
    have := hp.two_le; omega
  have h2F : (2 : F) = 0 := by
    have h := ringChar.Nat.cast_ringChar (R := F); rwa [hrc, Nat.cast_ofNat] at h
  obtain ⟨η, hη⟩ := exists_notMem_halfSubfield hq
  have hη_ne : η ^ 2 ≠ η := by simpa [hsqrt] using hη
  have hη0 : η ≠ 0 := fun h ↦ hη_ne (by rw [h, zero_pow two_ne_zero])
  have hη1 : η ≠ 1 := fun h ↦ hη_ne (by rw [h, one_pow])
  have hη4 : η ^ 4 = η := by rw [← hcard]; exact FiniteField.pow_card η
  have hη3 : η ^ 3 = 1 := mul_right_cancel₀ hη0 (by linear_combination hη4)
  have hη_sq : η ^ 2 + η + 1 = 0 := (mul_eq_zero.mp
    (by linear_combination hη3 : (η - 1) * (η ^ 2 + η + 1) = 0)).resolve_left (sub_ne_zero.mpr hη1)
  let A : GeneralLinearGroup (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, 0, 0; 0, η, 1; 0, 1, 0] (by simp [Matrix.det_fin_three])
  have hA1 : A.1 = !![1, 0, 0; 0, η, 1; 0, 1, 0] := rfl
  have hA_not : ¬ IsHermitianCurve hq A := by
    rw [isHermitianCurve_iff hq]; rintro ⟨c, hc⟩
    have hmat := (Matrix.isSigmaHermitian_iff _ _).mp hc
    have h00 : (c : F) ^ 2 = (c : F) := by simpa [hsqrt, hA1] using congrFun (congrFun hmat 0) 0
    have h11 : ((c : F) * η) ^ 2 = (c : F) * η := by
      simpa [hsqrt, hA1] using congrFun (congrFun hmat 1) 1
    have hc1 : (c : F) = 1 := mul_right_cancel₀ c.ne_zero (by linear_combination h00)
    rw [hc1, one_mul] at h11; exact hη_ne h11
  let K := AlgebraicClosure F; let ι := algebraMap F K
  have h2K : (2 : K) = 0 := by rw [← map_ofNat ι 2, h2F, map_zero]
  have he_sq : ι η ^ 2 + ι η + 1 = 0 := by simpa using congrArg ι hη_sq
  let p : K[X] := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (ι (η ^ 2))
  have hp_deg : p.degree ≠ 0 := by
    have hlt : (Polynomial.X + Polynomial.C (ι (η ^ 2)) : K[X]).degree <
        (Polynomial.X ^ 2 : K[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
        (by rw [Polynomial.degree_X]; decide) (Polynomial.degree_C_le.trans_lt (by decide)))
    have hdeg : p.degree = (2 : ℕ) := by
      dsimp only [p]; rw [add_assoc, Polynomial.degree_add_eq_left_of_degree_lt hlt,
        Polynomial.degree_X_pow]
    rw [hdeg]; decide
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root p hp_deg
  have hz₀_eq : z₀ ^ 2 + z₀ + ι η ^ 2 = 0 := by simpa [p, Polynomial.IsRoot.def] using hz₀
  let u : Fin 3 → K := ![1, 1, z₀]; have hu : u ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let P : ℙ K (Fin 3 → K) := Projectivization.mk K u hu
  have hu_curve : MvPolynomial.aeval u (curvePoly A.1) = 0 := by
    simp [hsqrt, Fin.sum_univ_three, u, hA1]
    linear_combination hz₀_eq - he_sq + h2K * (ι η + 1)
  have hP_inf : IsInflexion K A P := by
    rw [isInflexion_iff_forall_tangentCovec_dotProduct_eq_zero K hq A hu]
    refine ⟨(mem_curvePoints_mk_iff K A hu).mpr hu_curve, fun w htan ↦ ?_⟩
    have htan0 : w 0 + (ι η * w 1 + w 2) + z₀ ^ 2 * w 1 = 0 := by
      rw [tangentCovec_dotProduct] at htan; simpa [hsqrt, Fin.sum_univ_three, u, hA1] using htan
    have htan' : w 0 + (1 + z₀) * w 1 + w 2 = 0 := by
      linear_combination htan0 - w 1 * hz₀_eq + w 1 * he_sq + h2K * (z₀ * w 1 - ι η * w 1)
    rw [tangentCovec_dotProduct]
    suffices w 0 ^ 2 + (ι η * w 1 ^ 2 + w 1 ^ 2 * z₀) + w 2 ^ 2 = 0 by
      simpa [hsqrt, Fin.sum_univ_three, u, hA1] using this
    linear_combination (w 0 + (1 + z₀) * w 1 + w 2) * htan' - w 1 ^ 2 * hz₀_eq + w 1 ^ 2 * he_sq -
      h2K * (w 1 ^ 2 + w 0 * w 2 + (1 + z₀) * w 1 * (w 0 + w 2))
  have hP_mult : mirrorIntersectionMult hq A P = 0 := by
    rw [mirrorIntersectionMult_def]
    have hF₂ := (isHomogeneous_curvePoly (mirrorMatrix hq A).1).map ι
    refine localIntersectionMult_eq_zero_of_notMem ((isHomogeneous_curvePoly A.1).map ι) hF₂
      fun hmem ↦ ?_
    have h2mem' : 1 + (ι η ^ 2 + z₀) + z₀ ^ 2 = 0 := by
      have h2mem := (hF₂.mem_projectiveZeroSet_mk_iff hu).mp hmem.2
      rw [MvPolynomial.aeval_map_algebraMap] at h2mem
      simpa [hsqrt, Fin.sum_univ_three, u, hA1] using h2mem
    exact one_ne_zero (α := K) (by linear_combination h2mem' - hz₀_eq)
  exact ⟨hq, A, P, hA_not, hP_inf, hP_mult, by omega⟩

/-- Universal negation of the unguarded geometric mirror-intersection bound: omitting the
`𝔽_q`-rationality hypothesis on the inflexion `P` makes `√q + 1 ≤ i(C_A · C_{A^*}; P)` false over
`GaloisField 2 2`. -/
theorem not_forall_sqrtCard_add_one_le_mirrorIntersectionMult :
    ¬ ∀ (F : Type) [Field F] [Fintype F] (hq : IsSquare (Fintype.card F))
      (A : GeneralLinearGroup (Fin 3) F)
      (P : ℙ (AlgebraicClosure F) (Fin 3 → AlgebraicClosure F)),
      ¬ IsHermitianCurve hq A →
      IsInflexion (AlgebraicClosure F) A P →
      sqrtCard F + 1 ≤ mirrorIntersectionMult hq A P := by
  intro hall
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  obtain ⟨hq, A, P, hA, hP, -, hnot⟩ := exists_counterexample_mirrorInter_geom_inflexion
  exact hnot (hall (GaloisField 2 2) hq A P hA hP)

end MirrorIntersectionCounterexample

end Papers.arxiv_2610_09672
