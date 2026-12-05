module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.MirrorIntersection
public import Papers.arxiv_2610_09672.OnePointClassification
public import Papers.arxiv_2610_09672.PointCountCongruence

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Mirror Intersection Divisors and Classification of Multi-Inflexion and `N_q = I_q` Curves

Formalization of `arXiv:2610.09672v1` (L124, L141--186, L328--338) over a finite field `F` of
square cardinality `q` under standard Lean axioms: Proposition `\label{mirror}` (iii),
Theorem `\label{IqCge2}` and Table 1 `\label{Iqcge2}`, Theorem `\label{same}` (`N_q = I_q`),
and Proposition `\label{ext_varphi}` (geometric tangent intersection divisor `√q · P + φ_A(P)`).

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`), lines 124,
  141--186, and 328--338: Proposition `\label{mirror}`(iii), Theorem `\label{IqCge2}`, Table 1
  `\label{Iqcge2}`, Theorem `\label{same}`, and Proposition `\label{ext_varphi}`.

## Formalization Notes

* Across this formalization package, three source statements in `arXiv:2610.09672v1` are paired
  with sharp hypotheses and explicit boundary counterexamples: `q > 4` in the Final Theorem,
  `c ≠ 0` in Lemma `\label{betgamconj}`, and `P ∈ C_A(𝔽_q)` in Lemma `\label{mirror-inter}`(ii)
  (formalized in `TypeEnumeration`, `CharacteristicCubicRoots`, and `MirrorIntersection`,
  respectively). The results in this module hold without additional hypotheses.
-/

public section
open scoped Polynomial Matrix LinearAlgebra.Projectivization
open Matrix (GeneralLinearGroup)
open Projectivization (mk)
open Matrix.GeneralLinearGroup (mkOfDetNeZero det_ne_zero)
namespace Papers.arxiv_2610_09672

section Helpers
private lemma mk_100_ne_010 {F : Type*} [Field F] :
    mk F (![1, 0, 0] : Fin 3 → F) (by simp) ≠
      mk F (![0, 1, 0] : Fin 3 → F) (by simp) := fun h ↦ by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
  exact (zero_ne_one : (0 : F) ≠ 1)
    (by simpa [show c = 0 by simpa using congrFun hc 1] using congrFun hc 0)
private lemma mk_eq_coord0 {F : Type*} [Field F] {v : Fin 3 → F} (hv : v ≠ 0) (h1 : v 1 = 0)
    (h2 : v 2 = 0) : mk F v hv = mk F ![1, 0, 0] (by simp) :=
  (Projectivization.mk_eq_mk_iff' F v ![1, 0, 0] hv (by simp)).mpr
    ⟨v 0, funext fun i ↦ by fin_cases i <;> simp [h1, h2]⟩
private lemma mk_eq_coord1 {F : Type*} [Field F] {v : Fin 3 → F} (hv : v ≠ 0) (h0 : v 0 = 0)
    (h2 : v 2 = 0) : mk F v hv = mk F ![0, 1, 0] (by simp) :=
  (Projectivization.mk_eq_mk_iff' F v ![0, 1, 0] hv (by simp)).mpr
    ⟨v 1, funext fun i ↦ by fin_cases i <;> simp [h0, h2]⟩
private lemma single_one_ne_zero {K : Type*} [Field K] (j : Fin 3) :
    (Pi.single j (1 : K) : Fin 3 → K) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h j)
private noncomputable def glOfCols {K : Type*} [Field K] (cols : Fin 3 → Fin 3 → K)
    (hli : LinearIndependent K cols) : GeneralLinearGroup (Fin 3) K :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.of fun i j ↦ cols j i)
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hli))
private lemma glOfCols_mulVec_single {K : Type*} [Field K] (cols : Fin 3 → Fin 3 → K)
    (hli : LinearIndependent K cols) (j : Fin 3) :
    (glOfCols cols hli).1 *ᵥ Pi.single j 1 = cols j := by
  ext i; simp [glOfCols, Matrix.mulVec_single]
private lemma glOfCols_proj_mk {K : Type*} [Field K] (cols : Fin 3 → Fin 3 → K)
    (hli : LinearIndependent K cols) (j : Fin 3) {v : Fin 3 → K} (hv0 : v ≠ 0) (hv : v = cols j) :
    MvPolynomial.generalLinearProjectivizationEquiv K (glOfCols cols hli)
      (mk K (Pi.single j (1 : K) : Fin 3 → K) (single_one_ne_zero j)) = mk K v hv0 := by
  subst hv; rw [MvPolynomial.generalLinearProjectivizationEquiv_mk]
  congr 1; exact glOfCols_mulVec_single cols hli j
private lemma sqrtCard_ne_zero {F : Type*} [Field F] [Fintype F]
    (hq : IsSquare (Fintype.card F)) : sqrtCard F ≠ 0 := by have := two_le_sqrtCard hq; omega
private lemma exists_pow_sqrtCard_add_one_eq_one_ne_one {F : Type*} [Field F] [Fintype F]
    (hq : IsSquare (Fintype.card F)) : ∃ η : F, η ^ (sqrtCard F + 1) = 1 ∧ η ≠ 1 := by
  classical
  have := two_le_sqrtCard hq
  obtain ⟨η, hη⟩ : ({η : F | η ^ (sqrtCard F + 1) = 1} \ {1} : Set F).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem
      (show (1 : F) ∈ {η : F | η ^ (sqrtCard F + 1) = 1} from one_pow _),
      ncard_pow_sqrtCard_add_one_eq_one hq]; omega
  exact ⟨η, hη.1, hη.2⟩
end Helpers

/-! ### 1. Mirror Non-Inflexion Intersection Divisors (Proposition `\label{mirror}` (iii)) -/
section MirrorIntersectionDivisor
private noncomputable def projXZero' {K : Type*} [Field K] : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0
private lemma projXZero'_X0 {K : Type*} [Field K] :
    projXZero' (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = Polynomial.X := by
  rw [projXZero', MvPolynomial.aeval_X]; rfl
private lemma projXZero'_X1 {K : Type*} [Field K] :
    projXZero' (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = 0 := by
  rw [projXZero', MvPolynomial.aeval_X]; simp
private lemma eval_zero_projXZero' {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    Polynomial.eval 0 (projXZero' f) = MvPolynomial.eval 0 f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp [projXZero', Polynomial.algebraMap_eq]
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul_X _ k h₁ => fin_cases k <;> simp [h₁, projXZero'_X0, projXZero'_X1]
private lemma sub_aeval_X0_projXZero'_mem {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    f - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (projXZero' f) ∈
      Ideal.span {(MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)} := by
  let qH := Ideal.Quotient.mkₐ K
    (Ideal.span {(MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)})
  have hx1 : qH (MvPolynomial.X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  exact Ideal.Quotient.eq.mp <| (AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by
    fin_cases i <;> simp [projXZero'_X0, projXZero'_X1, hx1] :
      (qH.comp (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)))).comp projXZero' = qH) f).symm
private lemma projXZero'_aeval_X0 {K : Type*} [Field K] (p : K[X]) :
    projXZero' (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p) = p := by
  induction p using Polynomial.induction_on with
  | C _ => simp [projXZero', Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  | add _ _ hp hq => simp [hp, hq]
  | monomial _ _ _ => simp [projXZero', Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]

private lemma localQuot_projXZero'_eq {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K)
    {r : ℕ} (hp0 : projXZero' f ≠ 0) (hm : (projXZero' f).rootMultiplicity 0 = r + 1) :
    Module.finrank K (Localization.AtPrime (MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}) ⧸
      (Ideal.span {f, MvPolynomial.X 1}).map (algebraMap (MvPolynomial (Fin 2) K)
        (Localization.AtPrime (MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)})))) = r + 1 := by
  let m0 := MvPolynomial.vanishingIdeal K {(0 : Fin 2 → K)}; let S := Localization.AtPrime m0
  let ι := algebraMap (MvPolynomial (Fin 2) K) S; let p := projXZero' f
  let ax : K[X] →ₐ[K] MvPolynomial (Fin 2) K := Polynomial.aeval (MvPolynomial.X 0)
  let I : Ideal K[X] := Ideal.span {Polynomial.X ^ (r + 1)}
  let J : Ideal S := (Ideal.span {f, MvPolynomial.X 1}).map ι
  obtain ⟨g, hg⟩ : Polynomial.X ^ (r + 1) ∣ p := by
    simpa [p, hm] using Polynomial.pow_rootMultiplicity_dvd p 0
  have hg0 : g.eval 0 ≠ 0 := fun hev ↦ by
    obtain ⟨g', hg'⟩ := Polynomial.dvd_iff_isRoot.mpr hev
    have hdvd : (Polynomial.X - Polynomial.C 0) ^ (r + 2) ∣ p :=
      ⟨g', by simp only [map_zero, sub_zero] at hg' ⊢; rw [hg, hg', pow_succ]; ring⟩
    have hle := (Polynomial.le_rootMultiplicity_iff hp0).mpr hdvd; omega
  obtain ⟨ug, hug⟩ : IsUnit (ι (ax g)) := (IsLocalization.AtPrime.isUnit_to_map_iff S m0 _).mpr
    (by rw [Ideal.mem_primeCompl_iff, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      MvPolynomial.aeval_eq_eval, ← eval_zero_projXZero', projXZero'_aeval_X0]; exact hg0)
  let locHom : S →ₐ[K] K[X] ⧸ I := IsLocalization.liftAlgHom (M := m0.primeCompl)
      (f := (Ideal.Quotient.mkₐ K I).comp projXZero') fun y ↦ by
    have hy' := y.2; rw [Ideal.mem_primeCompl_iff,
      MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval] at hy'
    obtain ⟨w0, hw0⟩ := Polynomial.dvd_iff_isRoot.mpr (show Polynomial.IsRoot (projXZero' y.1 -
      Polynomial.C (MvPolynomial.eval 0 y.1)) 0 by simp [eval_zero_projXZero'])
    have hnil : IsNilpotent (Ideal.Quotient.mk I (Polynomial.X * w0)) := ⟨r + 1, by
      rw [← map_pow, mul_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)⟩
    change IsUnit (Ideal.Quotient.mk I (projXZero' y.1))
    rw [show projXZero' y.1 = Polynomial.C (MvPolynomial.eval 0 y.1) + Polynomial.X * w0 by
      simp only [map_zero, sub_zero] at hw0; rw [← hw0, add_sub_cancel], map_add]
    exact hnil.isUnit_add_left_of_commute
      (((isUnit_iff_ne_zero.mpr hy').map Polynomial.C).map (Ideal.Quotient.mk I))
      (Commute.all _ _)
  have hloc (u) : locHom (ι u) = Ideal.Quotient.mk I (projXZero' u) := by
    change IsLocalization.lift _ (algebraMap _ _ u) = _; rw [IsLocalization.lift_eq]; rfl
  have hX1 (u) : ι (u - ax (projXZero' u)) ∈ J := Ideal.mem_map_of_mem ι (Ideal.span_mono
    (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) (sub_aeval_X0_projXZero'_mem u))
  have hX0 : ι (MvPolynomial.X 0 ^ (r + 1)) ∈ J := by
    have hpJ : ι (ax p) ∈ J := by
      simpa using J.sub_mem
        (Ideal.mem_map_of_mem ι (Ideal.subset_span (Set.mem_insert _ _))) (hX1 f)
    have hιp : ι (ax p) = ι (MvPolynomial.X 0 ^ (r + 1)) * ug := by
      rw [hg, map_mul, map_pow, map_mul, show ax Polynomial.X = MvPolynomial.X 0 by simp [ax], hug]
    simpa [hιp, mul_assoc, ug.mul_inv] using J.mul_mem_right (↑ug⁻¹ : S) hpJ
  have hker : RingHom.ker locHom.toRingHom = J := by
    refine le_antisymm (fun z hz ↦ ?_) (Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr ?_)
    · obtain ⟨u, s, rfl⟩ := IsLocalization.exists_mk'_eq m0.primeCompl z
      have hmul : locHom (IsLocalization.mk' S u s) * locHom (ι s.1) =
          Ideal.Quotient.mk I (projXZero' u) := by rw [← map_mul, IsLocalization.mk'_spec, hloc]
      change locHom (IsLocalization.mk' S u s) = 0 at hz; rw [hz, zero_mul] at hmul
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmul.symm)
      obtain ⟨us, hus⟩ := IsLocalization.map_units S s
      have himg : ι (ax (projXZero' u)) ∈ J := by
        rw [hq, map_mul, map_pow, map_mul, show ax Polynomial.X = MvPolynomial.X 0 by simp [ax]]
        exact J.mul_mem_right _ hX0
      have hmk : IsLocalization.mk' S u s = ι u * (us⁻¹ : Sˣ) := by
        rw [← mul_one (IsLocalization.mk' S u s), ← us.mul_inv, ← mul_assoc, hus,
          IsLocalization.mk'_spec]
      rw [hmk]; exact J.mul_mem_right _ (by simpa using J.add_mem (hX1 u) himg)
    · rintro u (hu0 | hu1)
      · rw [hu0]; change locHom (ι f) = 0; rw [hloc]; change Ideal.Quotient.mk I p = 0
        rw [hg, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
      · rw [Set.mem_singleton_iff.mp hu1]; change locHom (ι (MvPolynomial.X 1)) = 0
        rw [hloc, projXZero'_X1, map_zero]
  let qMap : (S ⧸ J) →ₗ[K] K[X] ⧸ I := Submodule.liftQ (J.restrictScalars K)
    locHom.toLinearMap fun z (hz : z ∈ J) ↦ by
      rw [← hker] at hz
      exact hz
  have hbij : Function.Bijective qMap := ⟨fun x₁ x₂ h ↦ by
      obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨z₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      refine Ideal.Quotient.eq.mpr ?_
      rw [← hker]
      change locHom (z₁ - z₂) = 0
      have h' : locHom z₁ = locHom z₂ := h
      rw [map_sub, h', sub_self],
    fun y ↦ let ⟨q, hq⟩ := Ideal.Quotient.mk_surjective y; ⟨Ideal.Quotient.mk J (ι (ax q)), by
      rw [← hq]; change locHom (ι (ax q)) = _; rw [hloc, projXZero'_aeval_X0]⟩⟩
  rw [(LinearEquiv.ofBijective qMap hbij).finrank_eq]
  change Module.finrank K (AdjoinRoot ((Polynomial.X : K[X]) ^ (r + 1))) = r + 1
  rw [(AdjoinRoot.powerBasis (Polynomial.monic_X_pow (r + 1)).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]

section GeometricDivisor
variable {F : Type*} [Field F] [Fintype F]
private lemma linearSubst_sum_C_mul_X {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → K) :
    MvPolynomial.linearSubst M (∑ j : Fin 3, MvPolynomial.C (a j) * MvPolynomial.X j) =
      ∑ k : Fin 3, MvPolynomial.C (a ⬝ᵥ (M *ᵥ Pi.single k 1)) * MvPolynomial.X k := by
  simp only [map_sum, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.linearSubst_X, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.mem_univ, ← mul_assoc, ← Finset.sum_mul]

private lemma localIntersectionMult_curvePoly_tangentLinePoly_geom_not_isInflexion
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {u : Fin 3 → AlgebraicClosure F} (hu : u ≠ 0)
    (hP : Projectivization.mk (AlgebraicClosure F) u hu ∈ curveGeomPoints A)
    (hnot : ¬ IsInflexion (AlgebraicClosure F) A
      (Projectivization.mk (AlgebraicClosure F) u hu)) :
    let K := AlgebraicClosure F
    let ι := algebraMap F K
    let PK := Projectivization.mk K u hu
    let PK' := tangentResidualMap K hq A PK
    localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A u) PK = sqrtCard F ∧
      localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A u) PK' = 1 ∧
      ∀ Q, Q ≠ PK → Q ≠ PK' →
        localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A u) Q = 0 := by
  let K := AlgebraicClosure F; let ι := algebraMap F K
  let PK := mk K u hu; let w := tangentResidualVec K hq A u
  have hP_K : PK ∈ curvePoints K A := curveGeomPoints_def A ▸ hP
  have hw := tangentResidualVec_ne_zero K hq A hu; let PK' := tangentResidualMap K hq A PK
  have hPK'_mk : PK' = mk K w hw := tangentResidualMap_mk K hq A hu
  have hne_pts : PK' ≠ PK :=
    fun heq ↦ hnot ((isInflexion_iff_tangentResidualMap_eq_self K hq A hP_K).mpr heq)
  let a := tangentCovec K A u
  have hu0 : MvPolynomial.aeval u (curvePoly A.1) = 0 := (mem_curvePoints_mk_iff K A hu).mp hP_K
  have hau : a ⬝ᵥ u = 0 := by rw [← tangentCovec_dotProduct_self K A u] at hu0; exact hu0
  have haw : a ⬝ᵥ w = 0 := by
    simpa [hu0, zero_pow (sqrtCard_ne_zero hq)] using
      tangentCovec_self_dotProduct_tangentResidualVec K hq A u
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp (tangentCovec_ne_zero K hq A hu)
  let v₁ : Fin 3 → K := Pi.single k₀ (a k₀)⁻¹
  have hav₁ : a ⬝ᵥ v₁ = 1 := by rw [dotProduct_single, mul_inv_cancel₀ hk₀]
  let cols : Fin 3 → Fin 3 → K := ![w, v₁, u]
  have hli : LinearIndependent K cols := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hvec : c 0 • w + c 1 • v₁ + c 2 • u = 0 := by simpa [cols, Fin.sum_univ_three] using hc
    have hc1 : c 1 = 0 := by
      simpa [dotProduct_add, dotProduct_smul, haw, hav₁, hau] using congrArg (a ⬝ᵥ ·) hvec
    have hc0 : c 0 = 0 := by_contra fun hc0 ↦ hne_pts <| by
      rw [hPK'_mk, Projectivization.mk_eq_mk_iff' K w u hw hu]
      refine ⟨-c 2 / c 0, funext fun i ↦ ?_⟩
      have hi : c 0 * w i + c 2 * u i = 0 := by simpa [hc1] using congrFun hvec i
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc0]; linear_combination -hi
    have hc2 : c 2 = 0 := (smul_eq_zero.mp (by simpa [hc0, hc1] using hvec)).resolve_right hu
    intro j; fin_cases j <;> assumption
  let M := glOfCols cols hli; let F₁ := (curvePoly A.1).map ι; let L := tangentLinePoly K A u
  have hF₁ : F₁.IsHomogeneous (sqrtCard F + 1) := (isHomogeneous_curvePoly A.1).map ι
  have hirr : Irreducible F₁ :=
    MvPolynomial.isAbsolutelyIrreducible_iff.mp (isAbsolutelyIrreducible_curvePoly hq A)
  have hL : L.IsHomogeneous 1 := isHomogeneous_tangentLinePoly K A u
  have hdehL : TauCeti.dehomogenize 2 (MvPolynomial.linearSubst M.1 L) = MvPolynomial.X 1 := by
    have hML : MvPolynomial.linearSubst M.1 L = MvPolynomial.X 1 := by
      dsimp only [L]
      rw [tangentLinePoly_def, linearSubst_sum_C_mul_X, Fin.sum_univ_three,
        glOfCols_mulVec_single, glOfCols_mulVec_single, glOfCols_mulVec_single]
      have h0 : cols 0 = w := rfl
      have h1 : cols 1 = v₁ := rfl
      have h2 : cols 2 = u := rfl
      rw [h0, h1, h2]
      change MvPolynomial.C (a ⬝ᵥ w) * MvPolynomial.X 0 +
        MvPolynomial.C (a ⬝ᵥ v₁) * MvPolynomial.X 1 +
        MvPolynomial.C (a ⬝ᵥ u) * MvPolynomial.X 2 = MvPolynomial.X 1
      rw [haw, hav₁, hau]
      simp
    rw [hML, TauCeti.dehomogenize_X]; rfl
  have hprojF₁ : projXZero' (TauCeti.dehomogenize 2 (MvPolynomial.linearSubst M.1 F₁)) =
      lineRestrictionPoly K A u w := by
    rw [lineRestrictionPoly_def]
    let lhsHom : MvPolynomial (Fin 3) K →ₐ[K] K[X] :=
      (projXZero'.comp (TauCeti.dehomogenize 2)).comp (MvPolynomial.linearSubst M.1)
    let rhsHom : MvPolynomial (Fin 3) K →ₐ[K] K[X] :=
      MvPolynomial.aeval fun i : Fin 3 ↦ Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X
    have h0 : TauCeti.dehomogenize (n := 2) (R := K) 2 (MvPolynomial.X 0) =
        MvPolynomial.X 0 := by
      rw [TauCeti.dehomogenize_X]; simp
    have h1 : TauCeti.dehomogenize (n := 2) (R := K) 2 (MvPolynomial.X 1) =
        MvPolynomial.X 1 := by
      rw [TauCeti.dehomogenize_X, show (1 : Fin 3) = Fin.succAbove 2 1 from rfl]
      exact Fin.insertNth_apply_succAbove (n := 2) (α := fun _ ↦ MvPolynomial (Fin 2) K)
        2 1 MvPolynomial.X 1
    have h2 : TauCeti.dehomogenize (n := 2) (R := K) 2 (MvPolynomial.X 2) = 1 := by
      rw [TauCeti.dehomogenize_X]
      exact Fin.insertNth_apply_same (n := 2) (α := fun _ ↦ MvPolynomial (Fin 2) K)
        2 1 MvPolynomial.X
    have hm0 : ∀ k : Fin 3, M.1 k 0 = w k := fun _ ↦ rfl
    have hm2 : ∀ k : Fin 3, M.1 k 2 = u k := fun _ ↦ rfl
    have heq : lhsHom = rhsHom := MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;>
        simp [lhsHom, rhsHom, AlgHom.comp_apply, MvPolynomial.linearSubst_X, Fin.sum_univ_three,
          h0, h1, h2, projXZero'_X0, projXZero'_X1, Polynomial.algebraMap_eq, hm0, hm2] <;>
        ring
    exact AlgHom.congr_fun heq F₁
  have hPK_mult : localIntersectionMult F₁ L PK = sqrtCard F := by
    dsimp only [PK]; rw [← glOfCols_proj_mk cols hli 2 hu rfl,
      ← localIntersectionMult_linearSubst hF₁ hL M,
      localIntersectionMult_eq_of_mem_affineOpen (i := 2) (hF₁.linearSubst M.1)
        (hL.linearSubst M.1) (by rw [Projectivization.mk_mem_affineOpen_iff]; simp),
      show Projectivization.affineChart 2 (mk K (Pi.single 2 (1 : K) : Fin 3 → K)
        (single_one_ne_zero 2)) = (0 : Fin 2 → K) from by
        rw [Projectivization.affineChart_mk]; ext k; fin_cases k <;> simp [Fin.succAbove], hdehL]
    have hQtan := (mem_tangentLine_mk_iff K A hu hw).mpr haw
    have hs_pos : 1 ≤ sqrtCard F := by have := two_le_sqrtCard hq; omega
    have hres := localQuot_projXZero'_eq (TauCeti.dehomogenize 2 (MvPolynomial.linearSubst M.1 F₁))
      (r := sqrtCard F - 1)
      (hprojF₁ ▸ lineRestrictionPoly_ne_zero K hq A hu hw hP_K hQtan (hPK'_mk ▸ hne_pts))
      (by rw [hprojF₁, rootMultiplicity_lineRestrictionPoly_eq_sqrtCard_of_not_isInflexion
        K hq A hu hw hP_K hQtan (hPK'_mk ▸ hne_pts) hnot, Nat.sub_add_cancel hs_pos])
    rwa [Nat.sub_add_cancel hs_pos] at hres
  have hZ₁ : F₁.projectiveZeroSet K = curvePoints K A := by
    ext Q; induction Q using Projectivization.ind with | h v hv =>
    rw [hF₁.mem_projectiveZeroSet_mk_iff hv, mem_curvePoints_mk_iff K A hv,
      MvPolynomial.aeval_map_algebraMap]
  have hLne : L ≠ 0 := fun hL0 ↦ (one_ne_zero : (1 : K) ≠ 0) <| by
    simpa [L, eval_tangentLinePoly, a, hav₁] using congrArg (MvPolynomial.eval v₁) hL0
  have hndvd : ¬ F₁ ∣ L := fun ⟨Q, hQ⟩ ↦ by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hirr.ne_zero
      (right_ne_zero_of_mul (hQ ▸ hLne))
    rw [← hQ, hF₁.totalDegree hirr.ne_zero, hL.totalDegree hLne] at hmul
    have := two_le_sqrtCard hq; omega
  have hzero : ∀ Q, Q ≠ PK → Q ≠ PK' → localIntersectionMult F₁ L Q = 0 := fun Q _ _ ↦
    localIntersectionMult_eq_zero_of_notMem hF₁ hL <| by
      rw [hZ₁, projectiveZeroSet_tangentLinePoly K A hu,
        curvePoints_inter_tangentLine_eq K hq A hP_K]; rintro (rfl | rfl) <;> contradiction
  have hsum_eq : ∑ᶠ Q : ℙ K (Fin 3 → K), localIntersectionMult F₁ L Q =
      localIntersectionMult F₁ L PK + localIntersectionMult F₁ L PK' := by
    classical
    have hsupp : Function.support (localIntersectionMult F₁ L) ⊆ {PK, PK'} := fun Q hQ ↦ by
      by_contra hm; exact Function.mem_support.mp hQ (hzero Q (by simp_all) (by simp_all))
    rw [← finsum_mem_univ (localIntersectionMult F₁ L), ← finsum_mem_inter_support_eq' _
      ({PK, PK'} : Finset _) Set.univ fun Q hQ ↦ ⟨fun _ ↦ trivial,
        fun _ ↦ by simpa using hsupp hQ⟩, finsum_mem_coe_finset, Finset.sum_pair hne_pts.symm]
  have hbez : ∑ᶠ Q : ℙ K (Fin 3 → K), localIntersectionMult F₁ L Q = sqrtCard F + 1 := by
    simpa only [mul_one] using finsum_localIntersectionMult_eq_mul hF₁ hirr hL hndvd
  exact ⟨hPK_mult, Nat.add_left_cancel (hPK_mult ▸ hsum_eq.symm.trans hbez), hzero⟩

/-- **Proposition (`\label{ext_varphi}`)**: for any `A ∈ GL(3, F)` and any geometric point
`P ∈ C_A(\overline{𝔽}_q)` represented by `u : Fin 3 → \overline{𝔽}_q`, the tangent line
`𝓛_P(C_A)` intersects `C_A` with divisor `√q · P + φ_A(P)`, where
`φ_A(P) = tangentResidualMap (\overline{𝔽}_q) hq A P`:
* when `P` is not an inflexion (`φ_A(P) ≠ P`), `i(C_A · 𝓛_P(C_A); P) = √q`,
  `i(C_A · 𝓛_P(C_A); φ_A(P)) = 1`, and all other multiplicities vanish;
* when `P` is an inflexion (`φ_A(P) = P`), `i(C_A · 𝓛_P(C_A); P) = √q + 1` and all other
  multiplicities vanish. -/
theorem localIntersectionMult_curvePoly_tangentLinePoly_geom
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F)
    {u : Fin 3 → AlgebraicClosure F} (hu : u ≠ 0)
    (hP : Projectivization.mk (AlgebraicClosure F) u hu ∈ curveGeomPoints A) :
    let K := AlgebraicClosure F
    let ι := algebraMap F K
    let PK := Projectivization.mk K u hu
    let PK' := tangentResidualMap K hq A PK
    PK' ∈ curveGeomPoints A ∧
      (¬ IsInflexion K A PK →
        localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A u) PK = sqrtCard F ∧
        localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A u) PK' = 1 ∧
        ∀ Q, Q ≠ PK → Q ≠ PK' →
          localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A u) Q = 0) ∧
      (IsInflexion K A PK →
        PK' = PK ∧
        localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A u) PK =
          sqrtCard F + 1 ∧
        ∀ Q, Q ≠ PK →
          localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A u) Q = 0) := by
  let K := AlgebraicClosure F; let ι := algebraMap F K
  let PK := mk K u hu; let PK' := tangentResidualMap K hq A PK
  have hP_K : PK ∈ curvePoints K A := curveGeomPoints_def A ▸ hP
  refine ⟨curveGeomPoints_def A ▸ tangentResidualMap_mem_curvePoints K hq A hP_K,
    fun hnot ↦ localIntersectionMult_curvePoly_tangentLinePoly_geom_not_isInflexion hq A hu hP hnot,
    fun hinf ↦ ?_⟩
  have hfix : PK' = PK := (isInflexion_iff_tangentResidualMap_eq_self K hq A hP_K).mp hinf
  let F₁ := (curvePoly A.1).map ι; let L := tangentLinePoly K A u
  have hF₁ : F₁.IsHomogeneous (sqrtCard F + 1) := (isHomogeneous_curvePoly A.1).map ι
  have hirr : Irreducible F₁ :=
    MvPolynomial.isAbsolutelyIrreducible_iff.mp (isAbsolutelyIrreducible_curvePoly hq A)
  have hL : L.IsHomogeneous 1 := isHomogeneous_tangentLinePoly K A u
  have hLne : L ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp (tangentCovec_ne_zero K hq A hu)
    intro hL0
    have hev := congrArg (MvPolynomial.eval (Pi.single k₀ (1 : K))) hL0
    simp only [L, eval_tangentLinePoly, dotProduct_single, mul_one] at hev
    exact hk₀ hev
  have hndvd : ¬ F₁ ∣ L := fun ⟨Q, hQ⟩ ↦ by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hirr.ne_zero
      (right_ne_zero_of_mul (hQ ▸ hLne))
    rw [← hQ, hF₁.totalDegree hirr.ne_zero, hL.totalDegree hLne] at hmul
    have := two_le_sqrtCard hq; omega
  have hZ₁ : F₁.projectiveZeroSet K = curvePoints K A := by
    ext Q; induction Q using Projectivization.ind with | h v hv =>
    rw [hF₁.mem_projectiveZeroSet_mk_iff hv, mem_curvePoints_mk_iff K A hv,
      MvPolynomial.aeval_map_algebraMap]
  have hzero : ∀ Q, Q ≠ PK → localIntersectionMult F₁ L Q = 0 := fun Q hne ↦
    localIntersectionMult_eq_zero_of_notMem hF₁ hL <| by
      rw [hZ₁, projectiveZeroSet_tangentLinePoly K A hu,
        curvePoints_inter_tangentLine_eq K hq A hP_K,
        show tangentResidualMap K hq A PK = PK from hfix, Set.pair_eq_singleton]
      exact hne
  have hbez : ∑ᶠ Q : ℙ K (Fin 3 → K), localIntersectionMult F₁ L Q = sqrtCard F + 1 := by
    simpa only [mul_one] using finsum_localIntersectionMult_eq_mul hF₁ hirr hL hndvd
  have hsum_eq : ∑ᶠ Q : ℙ K (Fin 3 → K), localIntersectionMult F₁ L Q =
      localIntersectionMult F₁ L PK := by
    classical
    have hsupp : Function.support (localIntersectionMult F₁ L) ⊆ {PK} := fun Q hQ ↦ by
      by_contra hne; exact Function.mem_support.mp hQ (hzero Q hne)
    rw [← finsum_mem_univ (localIntersectionMult F₁ L), ← finsum_mem_inter_support_eq' _
      ({PK} : Finset _) Set.univ fun Q hQ ↦ ⟨fun _ ↦ trivial,
        fun _ ↦ by simpa using hsupp hQ⟩, finsum_mem_coe_finset, Finset.sum_singleton]
  exact ⟨hfix, hsum_eq.symm.trans hbez, hzero⟩

/-- For an `𝔽_q`-rational non-inflexion `P ∈ C_A(𝔽_q)` represented by `v : Fin 3 → F` with
residual point `P' = tangentResidualMap F hq A P`, `C_A · 𝓛_P(C_A) = √q · P + P'`. -/
theorem localIntersectionMult_curvePoly_tangentLinePoly (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {P : ℙ F (Fin 3 → F)} (hP : P ∈ curveRatPoints A)
    (hnot : ¬ IsRatInflexion A P) {v : Fin 3 → F} (hv : v ≠ 0)
    (hmk : Projectivization.mk F v hv = P) :
    let K := AlgebraicClosure F; let ι := algebraMap F K; let P' := tangentResidualMap F hq A P
    localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A (ι ∘ v))
        (RingHom.mapProjective ι P) = sqrtCard F ∧
      localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A (ι ∘ v))
        (RingHom.mapProjective ι P') = 1 ∧
      ∀ Q, Q ≠ RingHom.mapProjective ι P → Q ≠ RingHom.mapProjective ι P' →
        localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A (ι ∘ v)) Q = 0 := by
  let K := AlgebraicClosure F; let ι := algebraMap F K; let u : Fin 3 → K := ι ∘ v
  have hu : u ≠ 0 :=
    fun h0 ↦ hv <| funext fun i ↦ (map_eq_zero_iff ι ι.injective).mp (congrFun h0 i)
  have hPK_eq : RingHom.mapProjective ι P = mk K u hu := by rw [← hmk, RingHom.mapProjective_mk]
  have hP_K : mk K u hu ∈ curveGeomPoints A :=
    hPK_eq ▸ curveGeomPoints_def A ▸ (mapProjective_mem_curvePoints_iff K A P).mpr hP
  have hnot_K : ¬ IsInflexion K A (mk K u hu) :=
    hPK_eq ▸ (isInflexion_mapProjective_iff K hq A P).not.mpr hnot
  dsimp only
  rw [← tangentResidualMap_mapProjective K hq A P, hPK_eq]
  exact localIntersectionMult_curvePoly_tangentLinePoly_geom_not_isInflexion hq A hu hP_K hnot_K

/-- **Proposition (`\label{mirror}` (iii))**: for any non-inflexion `P ∈ C_A(𝔽_q)`, there exists
a unique `P' ∈ C_A(𝔽_q) \ {P}` (`P' = tangentResidualMap F hq A P`) with
`C_A · 𝓛_P(C_A) = √q · P + P'`, `¬ IsRatInflexion (mirrorMatrix hq A) P'`,
`tangentResidualMap F hq (mirrorMatrix hq A) P' = P`, and
`C_{A^*} · 𝓛_{P'}(C_{A^*}) = √q · P' + P`. -/
theorem proposition_mirror_nonInflexion (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) {P : ℙ F (Fin 3 → F)} (hP : P ∈ curveRatPoints A)
    (hnot : ¬ IsRatInflexion A P) :
    let K := AlgebraicClosure F; let ι := algebraMap F K; let P' := tangentResidualMap F hq A P
    (P' ∈ curveRatPoints A \ {P}) ∧
      (∀ Q ∈ curveRatPoints A \ {P}, Q ∈ tangentLine F A P → Q = P') ∧
      (¬ IsRatInflexion (mirrorMatrix hq A) P') ∧
      (tangentResidualMap F hq (mirrorMatrix hq A) P' = P) ∧
      (∀ {v : Fin 3 → F} (hv : v ≠ 0), Projectivization.mk F v hv = P →
        localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A (ι ∘ v))
            (RingHom.mapProjective ι P) = sqrtCard F ∧
          localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A (ι ∘ v))
            (RingHom.mapProjective ι P') = 1 ∧
          ∀ Q, Q ≠ RingHom.mapProjective ι P → Q ≠ RingHom.mapProjective ι P' →
            localIntersectionMult ((curvePoly A.1).map ι) (tangentLinePoly K A (ι ∘ v)) Q = 0) ∧
      (∀ {v' : Fin 3 → F} (hv' : v' ≠ 0), Projectivization.mk F v' hv' = P' →
        localIntersectionMult ((curvePoly (mirrorMatrix hq A).1).map ι)
            (tangentLinePoly K (mirrorMatrix hq A) (ι ∘ v')) (RingHom.mapProjective ι P') =
            sqrtCard F ∧
          localIntersectionMult ((curvePoly (mirrorMatrix hq A).1).map ι)
            (tangentLinePoly K (mirrorMatrix hq A) (ι ∘ v')) (RingHom.mapProjective ι P) = 1 ∧
          ∀ Q, Q ≠ RingHom.mapProjective ι P' → Q ≠ RingHom.mapProjective ι P →
            localIntersectionMult ((curvePoly (mirrorMatrix hq A).1).map ι)
              (tangentLinePoly K (mirrorMatrix hq A) (ι ∘ v')) Q = 0) := by
  let P' := tangentResidualMap F hq A P; have hP_pts := curveRatPoints_def A ▸ hP
  have hP'_not_m := not_isRatInflexion_mirrorMatrix_tangentResidualMap hq A hP hnot
  have hP'_res_m := tangentResidualMap_mirrorMatrix_tangentResidualMap hq A P
  have hP'_mem : P' ∈ curveRatPoints A :=
    curveRatPoints_def A ▸ tangentResidualMap_mem_curvePoints F hq A hP_pts
  refine ⟨⟨hP'_mem, fun heq ↦ hnot (isRatInflexion_iff.mpr
      ((isInflexion_iff_tangentResidualMap_eq_self F hq A hP_pts).mpr heq))⟩,
    fun Q ⟨hQ_mem, hQ_ne⟩ hQtan ↦ ?_, hP'_not_m, hP'_res_m,
    fun hv hmk ↦ localIntersectionMult_curvePoly_tangentLinePoly hq A hP hnot hv hmk,
    fun hv' hmk' ↦ ?_⟩
  · have hmem : Q ∈ curvePoints F A ∩ tangentLine F A P := ⟨curveRatPoints_def A ▸ hQ_mem, hQtan⟩
    rw [curvePoints_inter_tangentLine_eq F hq A hP_pts] at hmem
    rcases hmem with rfl | hQP' <;> [exact absurd rfl hQ_ne; exact hQP']
  · have hm := localIntersectionMult_curvePoly_tangentLinePoly hq (mirrorMatrix hq A)
      ((curveRatPoints_mirrorMatrix hq A).symm ▸ hP'_mem) hP'_not_m hv' hmk'
    dsimp only at hm ⊢; rwa [hP'_res_m] at hm

/-- If `P ∈ C_A(𝔽_q)` is not an inflexion, there exists a unique second rational point `P' ≠ P`
on `C_A(𝔽_q) ∩ 𝓛_P(C_A)`, namely `P' = tangentResidualMap F hq A P`. -/
theorem existsUnique_second_point_on_tangentLine_of_not_isRatInflexion
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) {P : ℙ F (Fin 3 → F)}
    (hP : P ∈ curveRatPoints A) (hnot : ¬ IsRatInflexion A P) :
    ∃! P' : ℙ F (Fin 3 → F), P' ∈ curveRatPoints A ∧ P' ≠ P ∧ P' ∈ tangentLine F A P :=
  have hmir := proposition_mirror_nonInflexion hq A hP hnot
  ⟨tangentResidualMap F hq A P,
    ⟨hmir.1.1, hmir.1.2, tangentResidualMap_mem_tangentLine F hq A (curveRatPoints_def A ▸ hP)⟩,
    fun _ ⟨hQ1, hQ2, hQ3⟩ ↦ hmir.2.1 _ ⟨hQ1, hQ2⟩ hQ3⟩

/-- A Hermitian-relative curve with a rational non-inflexion satisfies `2 ≤ ratPointCount A`. -/
theorem two_le_ratPointCount_of_exists_not_isRatInflexion (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F} (hex : ∃ P ∈ curveRatPoints A, ¬ IsRatInflexion A P) :
    2 ≤ ratPointCount A := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _; rcases hex with ⟨P, hP, hnot⟩
  obtain ⟨P', ⟨hP', hne, _⟩, -⟩ :=
    existsUnique_second_point_on_tangentLine_of_not_isRatInflexion hq A hP hnot
  have hle := Set.ncard_le_ncard (show ({P, P'} : Set (ℙ F (Fin 3 → F))) ⊆ curveRatPoints A by
    rintro Q (rfl | rfl) <;> assumption) (Set.toFinite _)
  rwa [Set.ncard_pair hne.symm, ← ratPointCount_def] at hle

/-- A Hermitian-relative curve satisfies `N_q(C_A) = I_q(C_A)` iff every rational point is an
inflexion. -/
theorem ratPointCount_eq_ratInflexionCount_iff_forall_isRatInflexion
    (A : GeneralLinearGroup (Fin 3) F) :
    ratPointCount A = ratInflexionCount A ↔ ∀ P ∈ curveRatPoints A, IsRatInflexion A P := by
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  rw [ratPointCount_def, ratInflexionCount_def]; refine ⟨fun hcard P hP ↦ ?_, fun hall ↦ ?_⟩
  · have heq := Set.eq_of_subset_of_ncard_le
      (ratInflexionPoints_subset_curveRatPoints A) hcard.le (Set.toFinite _)
    rwa [← mem_ratInflexionPoints_iff, heq]
  · rw [show ratInflexionPoints A = curveRatPoints A from Set.Subset.antisymm
      (ratInflexionPoints_subset_curveRatPoints A)
      fun P hP ↦ mem_ratInflexionPoints_iff.mpr (hall P hP)]
end GeometricDivisor
end MirrorIntersectionDivisor

/-! ### 2. Classification of Curves with `I_q(C) ≥ 2` (Theorem `\label{IqCge2}` & Table 1) -/
section TwoInflexions
variable {F : Type*} [Field F]

/-- Matrix `!![0, 1, 0; η, 0, 0; 0, 0, 1]` defining `x^√q y + η x y^√q + z^(√q + 1) = 0`. -/
def twoInflexionRawMatrix (η : F) : Matrix (Fin 3) (Fin 3) F := !![0, 1, 0; η, 0, 0; 0, 0, 1]
theorem twoInflexionRawMatrix_def (η : F) :
    twoInflexionRawMatrix η = !![0, 1, 0; η, 0, 0; 0, 0, 1] := by rfl
@[simp, grind =] theorem det_twoInflexionRawMatrix (η : F) : (twoInflexionRawMatrix η).det = -η :=
  by rw [twoInflexionRawMatrix_def, Matrix.det_fin_three]; simp
/-- The invertible matrix in `GL(3, F)` with underlying matrix `twoInflexionRawMatrix η`. -/
noncomputable def twoInflexionMatrix {η : F} (hη : η ≠ 0) : GeneralLinearGroup (Fin 3) F :=
  mkOfDetNeZero (twoInflexionRawMatrix η)
    (by rw [det_twoInflexionRawMatrix]; exact neg_ne_zero.mpr hη)
theorem twoInflexionMatrix_def {η : F} (hη : η ≠ 0) :
    twoInflexionMatrix hη = mkOfDetNeZero (twoInflexionRawMatrix η)
      (by rw [det_twoInflexionRawMatrix]; exact neg_ne_zero.mpr hη) := by rfl
@[simp, grind =] theorem val_twoInflexionMatrix {η : F} (hη : η ≠ 0) :
    (twoInflexionMatrix hη).1 = twoInflexionRawMatrix η := by rfl
theorem val_inv_twoInflexionMatrix {η : F} (hη : η ≠ 0) :
    ((twoInflexionMatrix hη)⁻¹).1 = !![0, η⁻¹, 0; 1, 0, 0; 0, 0, 1] := by
  have hmul : (twoInflexionMatrix hη).1 * !![0, η⁻¹, 0; 1, 0, 0; 0, 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [twoInflexionRawMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, hη]
  have h := congrArg (((twoInflexionMatrix hη)⁻¹).1 * ·) hmul
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
    Matrix.mul_one] at h
  exact h.symm

variable [Fintype F]
theorem aeval_curvePoly_twoInflexionMatrix {R : Type*} [CommSemiring R] [Algebra F R]
    {η : F} (hη : η ≠ 0) (v : Fin 3 → R) :
    MvPolynomial.aeval v (curvePoly (twoInflexionMatrix hη).1) =
      v 0 ^ sqrtCard F * v 1 + algebraMap F R η * v 0 * v 1 ^ sqrtCard F +
        v 2 ^ (sqrtCard F + 1) := by
  rw [aeval_curvePoly, val_twoInflexionMatrix, twoInflexionRawMatrix_def, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; simp [pow_succ]; ring
theorem eval_curvePoly_twoInflexionMatrix {η : F} (hη : η ≠ 0) (v : Fin 3 → F) :
    MvPolynomial.eval v (curvePoly (twoInflexionMatrix hη).1) =
      v 0 ^ sqrtCard F * v 1 + η * v 0 * v 1 ^ sqrtCard F + v 2 ^ (sqrtCard F + 1) := by
  simpa using aeval_curvePoly_twoInflexionMatrix (R := F) hη v
theorem val_tangentMatrix_twoInflexionMatrix (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ≠ 0) :
    (tangentMatrix hq (twoInflexionMatrix hη)).1 = Matrix.diagonal ![η⁻¹, η ^ sqrtCard F, 1] := by
  rw [val_tangentMatrix, val_inv_twoInflexionMatrix hη, val_twoInflexionMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoInflexionRawMatrix_def,
    Matrix.sigmaConjTranspose_apply, halfFrobenius_apply, Matrix.mul_apply, Fin.sum_univ_three,
    zero_pow (sqrtCard_ne_zero hq)]
private lemma isRatInflexion_twoInflexionMatrix_of (hq : IsSquare (Fintype.card F)) {η : F}
    (hη : η ≠ 0) (v : Fin 3 → F) (hv : v ≠ 0)
    (hev : v 0 ^ sqrtCard F * v 1 + η * v 0 * v 1 ^ sqrtCard F + v 2 ^ (sqrtCard F + 1) = 0)
    (μ : Fˣ) (hμ : Matrix.diagonal ![η⁻¹, η ^ sqrtCard F, 1] *ᵥ v = (μ : F) • v) :
    IsRatInflexion (twoInflexionMatrix hη) (mk F v hv) := by
  have hm : mk F v hv ∈ curveRatPoints (twoInflexionMatrix hη) := by
    rw [mem_curveRatPoints_mk_iff, eval_curvePoly_twoInflexionMatrix]; exact hev
  rw [isRatInflexion_iff_exists_smul_tangentMatrix hq _ hv hm,
    val_tangentMatrix_twoInflexionMatrix hq hη]; exact ⟨μ, hμ⟩
theorem mk_coord0_isRatInflexion_twoInflexionMatrix (hq : IsSquare (Fintype.card F))
    {η : F} (hη : η ≠ 0) :
    IsRatInflexion (twoInflexionMatrix hη) (Projectivization.mk F ![1, 0, 0] (by simp)) :=
  isRatInflexion_twoInflexionMatrix_of hq hη ![1, 0, 0] (by simp)
    (by simp [zero_pow (sqrtCard_ne_zero hq)]) (Units.mk0 η hη)⁻¹
    (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])
theorem mk_coord1_isRatInflexion_twoInflexionMatrix (hq : IsSquare (Fintype.card F))
    {η : F} (hη : η ≠ 0) :
    IsRatInflexion (twoInflexionMatrix hη) (Projectivization.mk F ![0, 1, 0] (by simp)) :=
  isRatInflexion_twoInflexionMatrix_of hq hη ![0, 1, 0] (by simp)
    (by simp [zero_pow (sqrtCard_ne_zero hq)]) (Units.mk0 (η ^ sqrtCard F) (pow_ne_zero _ hη))
    (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])

/-- Every curve `C_{twoInflexionMatrix hη}` has at least two `𝔽_q`-rational inflexions. -/
theorem two_le_ratInflexionCount_twoInflexionMatrix (hq : IsSquare (Fintype.card F))
    {η : F} (hη : η ≠ 0) : 2 ≤ ratInflexionCount (twoInflexionMatrix hη) := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  have hle := Set.ncard_le_ncard
    (show ({mk F (![1, 0, 0] : Fin 3 → F) (by simp), mk F (![0, 1, 0] : Fin 3 → F) (by simp)} :
        Set (ℙ F (Fin 3 → F))) ⊆ ratInflexionPoints (twoInflexionMatrix hη) by
      rintro Q (rfl | rfl) <;> rw [mem_ratInflexionPoints_iff]
      · exact mk_coord0_isRatInflexion_twoInflexionMatrix hq hη
      · exact mk_coord1_isRatInflexion_twoInflexionMatrix hq hη) (Set.toFinite _)
  rwa [Set.ncard_pair mk_100_ne_010, ← ratInflexionCount_def] at hle

private lemma sigmaCongruence_apply (hq : IsSquare (Fintype.card F))
    (T A : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    Matrix.sigmaCongruence (halfFrobenius hq) T A i j =
      ∑ k : Fin 3, ∑ l : Fin 3, T k i ^ sqrtCard F * A k l * T l j := by
  simp only [Matrix.sigmaCongruence_def, Matrix.mul_apply, Matrix.sigmaConjTranspose_apply,
    halfFrobenius_apply, Finset.sum_mul]; rw [Finset.sum_comm]
private lemma sigmaCongruence_diagonal_apply (hq : IsSquare (Fintype.card F))
    (d : Fin 3 → F) (A : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    Matrix.sigmaCongruence (halfFrobenius hq) (Matrix.diagonal d) A i j =
      d i ^ sqrtCard F * A i j * d j := by
  simp [sigmaCongruence_apply, Matrix.diagonal_apply, zero_pow (sqrtCard_ne_zero hq)]

/-- **Normal form for `I_q(C_A) ≥ 2` (Theorem `\label{IqCge2}`)**: `2 ≤ ratInflexionCount A` holds
iff `C_A` is `𝔽_q`-projectively equivalent to `twoInflexionMatrix hη` for some `η ≠ 0`. -/
theorem two_le_ratInflexionCount_iff_areProjectivelyEquivalentCurve_twoInflexionMatrix
    (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    2 ≤ ratInflexionCount A ↔
      ∃ (η : F) (hη : η ≠ 0), AreProjectivelyEquivalentCurve A (twoInflexionMatrix hη) := by
  refine ⟨fun h2 ↦ ?_, fun ⟨η, hη, hEq⟩ ↦
    (hEq.ratInflexionCount_eq hq).symm ▸ two_le_ratInflexionCount_twoInflexionMatrix hq hη⟩
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  let S : Finset (ℙ F (Fin 3 → F)) := (Set.toFinite (ratInflexionPoints A)).toFinset
  have hSc : S.card = ratInflexionCount A := by
    rw [ratInflexionCount_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  obtain ⟨P₁, hP₁S, P₂, hP₂S, hP₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hP₁ := mem_ratInflexionPoints_iff.mp ((Set.toFinite _).mem_toFinset.mp hP₁S)
  have hP₂ := mem_ratInflexionPoints_iff.mp ((Set.toFinite _).mem_toFinset.mp hP₂S)
  induction P₁ using Projectivization.ind with | h v₁ hv₁ =>
  induction P₂ using Projectivization.ind with | h v₂ hv₂ =>
  obtain ⟨hP₁_mem, hP₁_uniq⟩ := (isInflexion_iff F).mp (isRatInflexion_iff.mp hP₁)
  obtain ⟨hP₂_mem, hP₂_uniq⟩ := (isInflexion_iff F).mp (isRatInflexion_iff.mp hP₂)
  let ℓ₁ := tangentCovec F A v₁; let ℓ₂ := tangentCovec F A v₂
  have h11 : ℓ₁ ⬝ᵥ v₁ = 0 := by
    simpa [ℓ₁] using (tangentCovec_dotProduct_self F A v₁).trans
      ((mem_curvePoints_mk_iff F A hv₁).mp hP₁_mem)
  have h22 : ℓ₂ ⬝ᵥ v₂ = 0 := by
    simpa [ℓ₂] using (tangentCovec_dotProduct_self F A v₂).trans
      ((mem_curvePoints_mk_iff F A hv₂).mp hP₂_mem)
  have h12 : ℓ₁ ⬝ᵥ v₂ ≠ 0 := fun h0 ↦ hP₁₂
    (hP₁_uniq _ ((mem_tangentLine_mk_iff F A hv₁ hv₂).mpr h0) hP₂_mem).symm
  have h21 : ℓ₂ ⬝ᵥ v₁ ≠ 0 := fun h0 ↦ hP₁₂
    (hP₂_uniq _ ((mem_tangentLine_mk_iff F A hv₂ hv₁).mpr h0) hP₁_mem)
  let v₃ : Fin 3 → F :=
    ![ℓ₁ 1 * ℓ₂ 2 - ℓ₁ 2 * ℓ₂ 1, ℓ₁ 2 * ℓ₂ 0 - ℓ₁ 0 * ℓ₂ 2, ℓ₁ 0 * ℓ₂ 1 - ℓ₁ 1 * ℓ₂ 0]
  have hv₃_ne : v₃ ≠ 0 := fun hv₃0 ↦ tangentCovec_ne_zero F hq A hv₁ <| funext fun k ↦ by
    change ℓ₁ k = 0; apply mul_left_cancel₀ h21
    have h0 : ℓ₁ 1 * ℓ₂ 2 - ℓ₁ 2 * ℓ₂ 1 = 0 := congrFun hv₃0 0
    have h1 : ℓ₁ 2 * ℓ₂ 0 - ℓ₁ 0 * ℓ₂ 2 = 0 := congrFun hv₃0 1
    have h2 : ℓ₁ 0 * ℓ₂ 1 - ℓ₁ 1 * ℓ₂ 0 = 0 := congrFun hv₃0 2
    have hdot : ℓ₁ 0 * v₁ 0 + ℓ₁ 1 * v₁ 1 + ℓ₁ 2 * v₁ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using h11
    simp only [dotProduct, Fin.sum_univ_three, mul_zero]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · linear_combination v₁ 1 * h2 - v₁ 2 * h1 + ℓ₂ 0 * hdot
    · linear_combination v₁ 2 * h0 - v₁ 0 * h2 + ℓ₂ 1 * hdot
    · linear_combination v₁ 0 * h1 - v₁ 1 * h0 + ℓ₂ 2 * hdot
  have h13 : ℓ₁ ⬝ᵥ v₃ = 0 := by simp [v₃, dotProduct, Fin.sum_univ_three]; ring
  have h23 : ℓ₂ ⬝ᵥ v₃ = 0 := by simp [v₃, dotProduct, Fin.sum_univ_three]; ring
  let cols : Fin 3 → Fin 3 → F := ![v₁, v₂, v₃]
  have hli : LinearIndependent F cols := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hvec : c 0 • v₁ + c 1 • v₂ + c 2 • v₃ = 0 := by simpa [cols, Fin.sum_univ_three] using hc
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (by
      simpa [dotProduct_add, dotProduct_smul, h11, h13] using
        congrArg (ℓ₁ ⬝ᵥ ·) hvec)).resolve_right h12
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (by
      simpa [dotProduct_add, dotProduct_smul, h22, h23] using
        congrArg (ℓ₂ ⬝ᵥ ·) hvec)).resolve_right h21
    have hc2 : c 2 = 0 := (smul_eq_zero.mp (by simpa [hc0, hc1] using hvec)).resolve_right hv₃_ne
    intro j; fin_cases j <;> assumption
  let T₀ := glOfCols cols hli; let B := mirrorMatrix hq T₀ * A * T₀
  have hInd₀ : InducesCurveEquiv T₀ B A := (inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq
    T₀ B A).mpr ⟨1, by simp [B, Units.val_mul, Matrix.sigmaCongruence_def]⟩
  have hs0 := sqrtCard_ne_zero hq
  have hB_zero (j : Fin 3) {vj : Fin 3 → F} (hvj : vj ≠ 0) (hj : vj = cols j)
      (hinf : IsRatInflexion A (mk F vj hvj)) (hdot : tangentCovec F A vj ⬝ᵥ v₃ = 0) :
      B.1 j j = 0 ∧ B.1 j 2 = 0 ∧ B.1 2 j = 0 := by
    have hinfB : IsRatInflexion B (mk F (Pi.single j (1 : F) : Fin 3 → F)
        (single_one_ne_zero j)) := by
      rw [isRatInflexion_iff, ← hInd₀.isInflexion_iff F hq _, glOfCols_proj_mk cols hli j hvj hj]
      exact isRatInflexion_iff.mp hinf
    have hp := (mem_curveRatPoints_mk_iff B _).mp
      (ratInflexionPoints_subset_curveRatPoints B (mem_ratInflexionPoints_iff.mpr hinfB))
    have ht : tangentCovec F B (Pi.single j 1) ⬝ᵥ Pi.single 2 1 = 0 := by
      rw [← mem_tangentLine_mk_iff F B (single_one_ne_zero j) (single_one_ne_zero 2),
        ← hInd₀.mem_tangentLine_iff F hq _ _, glOfCols_proj_mk cols hli j hvj hj,
        glOfCols_proj_mk cols hli 2 hv₃_ne rfl, mem_tangentLine_mk_iff]; exact hdot
    have ht2 := ((isInflexion_iff_forall_tangentCovec_dotProduct_eq_zero F hq B _).mp
      (isRatInflexion_iff.mp hinfB)).2 (Pi.single 2 1) ht
    fin_cases j <;> refine
      ⟨by simpa [eval_curvePoly, Fin.sum_univ_three, zero_pow hs0] using hp,
       by simpa [tangentCovec_apply, dotProduct, Fin.sum_univ_three, zero_pow hs0] using ht,
       by simpa [tangentCovec_apply, dotProduct, Fin.sum_univ_three, zero_pow hs0] using ht2⟩
  obtain ⟨hb00, hb02, hb20⟩ := hB_zero 0 hv₁ rfl hP₁ h13
  obtain ⟨hb11, hb12, hb21⟩ := hB_zero 1 hv₂ rfl hP₂ h23
  have hprod_ne : B.1 0 1 * B.1 1 0 * B.1 2 2 ≠ 0 := fun h0 ↦ det_ne_zero B (by
    rw [Matrix.det_fin_three, hb00, hb11, hb02, hb12, hb20, hb21]; linear_combination -h0)
  have hb01 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
  have hb10 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
  have hb22 := right_ne_zero_of_mul hprod_ne
  let T₁ := mkOfDetNeZero (Matrix.diagonal ![1, B.1 2 2 / B.1 0 1, 1])
    (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [div_ne_zero hb22 hb01])
  let η : F := (B.1 2 2)⁻¹ * ((B.1 2 2 / B.1 0 1) ^ sqrtCard F * B.1 1 0)
  refine ⟨η, mul_ne_zero (inv_ne_zero hb22) (mul_ne_zero (pow_ne_zero _
      (div_ne_zero hb22 hb01)) hb10),
    (areProjectivelyEquivalentCurve_iff.mpr ⟨T₀, hInd₀⟩).trans
      (areProjectivelyEquivalentCurve_iff.mpr ⟨T₁,
        (inducesCurveEquiv_iff_eq_smul_sigmaCongruence hq T₁ _ B).mpr
          ⟨Units.mk0 (B.1 2 2)⁻¹ (inv_ne_zero hb22), ?_⟩⟩)⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [val_twoInflexionMatrix,
    twoInflexionRawMatrix_def, T₁, η, sigmaCongruence_diagonal_apply, hb00, hb11, hb02, hb12,
    hb20, hb21, hb01, hb22, one_pow, mul_div_cancel₀]

/-- **Theorem (`\label{IqCge2}` (i))**: `twoInflexionMatrix hη` is a Hermitian curve iff
`η = 1`. -/
theorem isHermitianCurve_twoInflexionMatrix_iff (hq : IsSquare (Fintype.card F))
    {η : F} (hη : η ≠ 0) : IsHermitianCurve hq (twoInflexionMatrix hη) ↔ η = 1 := by
  rw [isHermitianCurve_iff]; refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · rw [Matrix.isSigmaHermitian_iff] at hc
    have h22 : ((c : F) * 1) ^ sqrtCard F = (c : F) * 1 := by
      simpa [Matrix.sigmaConjTranspose_apply, twoInflexionRawMatrix_def] using
        congrFun (congrFun hc 2) 2
    have h10 : ((c : F) * 1) ^ sqrtCard F = (c : F) * η := by
      simpa [Matrix.sigmaConjTranspose_apply, twoInflexionRawMatrix_def] using
        congrFun (congrFun hc 1) 0
    exact (mul_left_cancel₀ c.ne_zero (h22.symm.trans h10)).symm
  · subst h1; refine ⟨1, ?_⟩; rw [Matrix.isSigmaHermitian_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.sigmaConjTranspose_apply, twoInflexionRawMatrix_def,
        zero_pow (sqrtCard_ne_zero hq)]

theorem curveType_twoInflexionMatrix_of_eq_one (hq : IsSquare (Fintype.card F)) :
    curveType (twoInflexionMatrix (one_ne_zero : (1 : F) ≠ 0)) =
      (sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1) :=
  curveType_of_isHermitianCurve hq
    ((isHermitianCurve_twoInflexionMatrix_iff hq one_ne_zero).mpr rfl)

/-- **Theorem (`\label{IqCge2}` (ii))**: if `η ^ (√q + 1) = 1` and `η ≠ 1`, then
`twoInflexionMatrix hη` has `√q + 1` rational points, all of which are inflexions. -/
theorem curveType_twoInflexionMatrix_of_pow_eq_one_ne_one (hq : IsSquare (Fintype.card F))
    {η : F} (hη : η ≠ 0) (hpow : η ^ (sqrtCard F + 1) = 1) (hne1 : η ≠ 1) :
    curveType (twoInflexionMatrix hη) = (sqrtCard F + 1, sqrtCard F + 1) := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  let A := twoInflexionMatrix hη
  have hz_zero : ∀ v : Fin 3 → F, MvPolynomial.eval v (curvePoly A.1) = 0 → v 2 = 0 := by
    intro v hv; rw [eval_curvePoly_twoInflexionMatrix hη] at hv
    have hmap := congrArg (halfFrobenius hq) hv
    simp only [map_add, map_mul, map_pow, map_zero, halfFrobenius_apply,
      pow_sqrtCard_pow_sqrtCard hq] at hmap
    have hpow2 : (v 2 ^ sqrtCard F) ^ (sqrtCard F + 1) = v 2 ^ (sqrtCard F + 1) := by
      rw [pow_succ, pow_succ, pow_sqrtCard_pow_sqrtCard hq, mul_comm]
    have hcomb : (η - 1) * v 2 ^ (sqrtCard F + 1) = 0 := by
      have hm := congrArg (η * ·) hmap
      rw [pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hpow, hpow2] at hm
      field_simp [hη] at hm; linear_combination hm - hv
    exact (pow_eq_zero_iff (Nat.succ_ne_zero _)).mp
      ((mul_eq_zero.mp hcomb).resolve_left (sub_ne_zero.mpr hne1))
  have hall_inf : ratInflexionPoints A = curveRatPoints A := by
    refine Set.Subset.antisymm (ratInflexionPoints_subset_curveRatPoints A) fun P hP ↦ ?_
    induction P using Projectivization.ind with | h v hv =>
    have hv2 := hz_zero v ((mem_curveRatPoints_mk_iff A hv).mp hP)
    rw [mem_ratInflexionPoints_iff, isRatInflexion_iff_exists_smul_tangentMatrix hq A hv hP]
    refine ⟨(Units.mk0 η hη)⁻¹, ?_⟩; rw [val_tangentMatrix_twoInflexionMatrix hq hη,
      pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hpow]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv2]
  let S₀ : Set F := {t : F | t ^ sqrtCard F + η * t = 0}
  have hS₀_card : S₀.ncard = sqrtCard F := by
    simpa [S₀] using ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard hq hη
      ((norm_halfSubfield_eq_one_iff hq).mpr hpow) (Or.inl rfl)
  let emb : S₀ → ℙ F (Fin 3 → F) := fun t ↦ mk F ![t.1, 1, 0] (by simp)
  have hemb_inj : Function.Injective emb := fun t₁ t₂ heq ↦ Subtype.ext <| by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
    simpa [show c = 1 by simpa using congrFun hc 1] using (congrFun hc 0).symm
  let P₀ := mk F (![1, 0, 0] : Fin 3 → F) (by simp)
  have hP₀_not : P₀ ∉ Set.range emb := fun ⟨t, ht⟩ ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp ht
    exact zero_ne_one (by simpa using congrFun hc 1 : (0 : F) = 1)
  have hrat_eq : curveRatPoints A = insert P₀ (Set.range emb) := by
    ext P; refine ⟨fun hP ↦ ?_, ?_⟩
    · induction P using Projectivization.ind with | h v hv =>
      have hv_eval := (mem_curveRatPoints_mk_iff A hv).mp hP; have hv2 := hz_zero v hv_eval
      by_cases hv1 : v 1 = 0
      · exact Or.inl (mk_eq_coord0 hv hv1 hv2)
      · right; refine ⟨⟨v 0 / v 1, ?_⟩, (Projectivization.mk_eq_mk_iff' F _ v _ hv).mpr
          ⟨(v 1)⁻¹, funext fun i ↦ by fin_cases i <;> simp [div_eq_mul_inv, hv1, hv2, mul_comm]⟩⟩
        change (v 0 / v 1) ^ sqrtCard F + η * (v 0 / v 1) = 0
        rw [eval_curvePoly_twoInflexionMatrix hη, hv2, zero_pow (Nat.succ_ne_zero _), add_zero]
          at hv_eval
        apply mul_right_cancel₀ (pow_ne_zero (sqrtCard F + 1) hv1)
        rw [zero_mul, add_mul, div_pow, pow_succ]; field_simp [hv1]; linear_combination hv_eval
    · rintro (rfl | ⟨t, rfl⟩)
      · exact ratInflexionPoints_subset_curveRatPoints A (mem_ratInflexionPoints_iff.mpr
          (mk_coord0_isRatInflexion_twoInflexionMatrix hq hη))
      · rw [mem_curveRatPoints_mk_iff, eval_curvePoly_twoInflexionMatrix]
        have ht : t.1 ^ sqrtCard F + η * t.1 = 0 := t.2
        simp [zero_pow (Nat.succ_ne_zero _), ht]
  have hN : ratPointCount A = sqrtCard F + 1 := by
    rw [ratPointCount_def, hrat_eq, Set.ncard_insert_of_notMem hP₀_not (Set.toFinite _),
      Set.ncard_range_of_injective hemb_inj, Nat.card_coe_set_eq, hS₀_card]
  rw [curveType_def, hN, ratInflexionCount_def, hall_inf, ← ratPointCount_def, hN]

/-- **Diagonal normal form `\eqref{diagonaloftype1}`**: when `η ^ (√q + 1) = 1` and `η ≠ 1`,
`twoInflexionMatrix hη` is projectively equivalent to `diagonal ![1, 1, η']` for some
`η' ≠ 0`, `η' ∉ halfSubfield hq`. -/
theorem exists_diagonal_equiv_of_twoInflexionMatrix (hq : IsSquare (Fintype.card F))
    {η : F} (hη : η ≠ 0) (hpow : η ^ (sqrtCard F + 1) = 1) (hne1 : η ≠ 1) :
    ∃ (η' : F) (hη'0 : η' ≠ 0), η' ∉ halfSubfield hq ∧
      AreProjectivelyEquivalentCurve (twoInflexionMatrix hη)
        (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1, 1, η'])
          (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [hη'0])) := by
  classical
  have pow_eq_neg_inv {u : F} (hu : u ^ (sqrtCard F + 1) = -1) : u ≠ 0 ∧ u ^ sqrtCard F = -u⁻¹ :=
    have hu0 : u ≠ 0 := fun h0 ↦ neg_ne_zero.mpr one_ne_zero
      (by rw [h0, zero_pow (Nat.succ_ne_zero _)] at hu; exact hu.symm)
    ⟨hu0, mul_right_cancel₀ hu0 (by rw [← pow_succ, hu, neg_mul, inv_mul_cancel₀ hu0])⟩
  obtain ⟨c, hc⟩ := exists_pow_sqrtCard_add_one_eq_of_mem_halfSubfield hq
    ((halfSubfield hq).neg_mem (halfSubfield hq).one_mem)
  obtain ⟨w₀, hw₀, hw₀_ne1⟩ := exists_pow_sqrtCard_add_one_eq_one_ne_one hq
  let w := c * w₀; have hw : w ^ (sqrtCard F + 1) = -1 := by rw [mul_pow, hc, hw₀, mul_one]
  obtain ⟨hc0, hc_pow⟩ := pow_eq_neg_inv hc; obtain ⟨hw0, hw_pow⟩ := pow_eq_neg_inv hw
  have hwc : w ≠ c := fun h ↦ hw₀_ne1 (mul_left_cancel₀ hc0 (by simpa [w] using h))
  have hmem : η * (-w / c) ∈ {x : F | Algebra.norm (halfSubfield hq) x = 1} := by
    change Algebra.norm (halfSubfield hq) (η * (-w / c)) = 1
    rw [norm_halfSubfield_eq_one_iff hq, mul_pow, div_pow, neg_eq_neg_one_mul w, mul_pow,
      neg_one_pow_sqrtCard_add_one hq, one_mul, hw, hc, div_self (neg_ne_zero.mpr one_ne_zero),
      hpow, one_mul]
  rw [setOf_norm_halfSubfield_eq_one hq] at hmem; obtain ⟨α, hα0, hα_eq⟩ := hmem
  let b := α⁻¹; have hb0 : b ≠ 0 := inv_ne_zero hα0
  have hb_rel : b ^ sqrtCard F = η * (-w / c) * b := by
    rw [← show b ^ sqrtCard F / b = η * (-w / c) from by
      dsimp [b]; rw [inv_pow, div_inv_eq_mul, mul_comm, ← div_eq_mul_inv, ← hα_eq],
      div_mul_cancel₀ _ hb0]
  let η' := b * (1 + c ^ sqrtCard F * w)
  have hη'0 : η' ≠ 0 := mul_ne_zero hb0 fun h0 ↦ hwc <| by
    rw [hc_pow] at h0; have hm : c * (1 + -c⁻¹ * w) = 0 := by rw [h0, mul_zero]
    field_simp [hc0] at hm; linear_combination -hm
  have hη'_pow : η' ^ sqrtCard F = η * η' := by
    dsimp [η']; rw [mul_pow, add_pow_sqrtCard hq, one_pow, mul_pow, pow_sqrtCard_pow_sqrtCard hq,
      hw_pow, hb_rel, hc_pow]; field_simp [hc0, hw0]; ring
  have hη'_not : η' ∉ halfSubfield hq := fun hm ↦ hne1 <| by
    have hfix := (mem_halfSubfield_iff hq).mp hm; rw [hη'_pow] at hfix
    exact mul_right_cancel₀ hη'0 (by linear_combination hfix)
  let D := mkOfDetNeZero (Matrix.diagonal (![1, 1, η'] : Fin 3 → F))
    (by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [hη'0])
  let Traw : Matrix (Fin 3) (Fin 3) F := !![1, b, 0; c, b * w, 0; 0, 0, 1]
  let T := mkOfDetNeZero Traw (by
    rw [show Traw.det = b * (w - c) by simp [Traw, Matrix.det_fin_three]; ring]
    exact mul_ne_zero hb0 (sub_ne_zero.mpr hwc))
  have hcong : AreProjectivelyCongruent hq D (twoInflexionMatrix hη) := by
    rw [areProjectivelyCongruent_iff]; refine ⟨T, (Units.mk0 η' hη'0)⁻¹, ?_⟩
    have h00 : 1 + c ^ sqrtCard F * c = 0 := by rw [← pow_succ, hc]; ring
    have h11 : b ^ sqrtCard F * b + (b * w) ^ sqrtCard F * (b * w) = 0 := by
      rw [show b ^ sqrtCard F * b + (b * w) ^ sqrtCard F * (b * w) =
          b ^ sqrtCard F * b * (1 + w ^ sqrtCard F * w) from by rw [mul_pow]; ring,
        show w ^ sqrtCard F * w = w ^ (sqrtCard F + 1) from (pow_succ w _).symm, hw]; ring
    have h01' : b + c ^ sqrtCard F * (b * w) = η' := by dsimp [η']; ring
    have h10' : η'⁻¹ * (b ^ sqrtCard F + (b * w) ^ sqrtCard F * c) = η := by
      have h10 : b ^ sqrtCard F + (b * w) ^ sqrtCard F * c = η * η' := by
        rw [← hη'_pow]; conv_rhs => dsimp only [η']; rw [mul_pow, add_pow_sqrtCard hq, one_pow,
          mul_pow, pow_sqrtCard_pow_sqrtCard hq, mul_pow]
        ring
      rw [h10, mul_left_comm, inv_mul_cancel₀ hη'0, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [val_twoInflexionMatrix,
      twoInflexionRawMatrix_def, D, T, Traw, sigmaCongruence_apply, Fin.sum_univ_three,
      zero_pow (sqrtCard_ne_zero hq), h00, h11, h01', h10', inv_mul_cancel₀ hη'0]
  exact ⟨η', hη'0, hη'_not,
    ((areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq D _).mp hcong).symm⟩

/-- **Theorem (`\label{IqCge2}` (iii))**: if `η ^ (√q + 1) ≠ 1`, then `twoInflexionMatrix hη` has
`q + 1` rational points and `2` rational inflexions, i.e., `curveType = (q + 1, 2)`. -/
theorem curveType_twoInflexionMatrix_of_pow_ne_one (hq : IsSquare (Fintype.card F))
    {η : F} (hη : η ≠ 0) (hpow : η ^ (sqrtCard F + 1) ≠ 1) :
    curveType (twoInflexionMatrix hη) = (Fintype.card F + 1, 2) := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  let A := twoInflexionMatrix hη; have hη1 : η ≠ 1 := fun h1 ↦ hpow (by rw [h1, one_pow])
  have hηs1 : η ^ sqrtCard F ≠ 1 := fun hs ↦ hη1 <| by
    have h := congrArg (· ^ sqrtCard F) hs; rwa [pow_sqrtCard_pow_sqrtCard hq, one_pow] at h
  have hz0_cases : ∀ v : Fin 3 → F, v 2 = 0 →
      MvPolynomial.eval v (curvePoly A.1) = 0 → v 0 = 0 ∨ v 1 = 0 := fun v hv2 hxy ↦ by
    rw [eval_curvePoly_twoInflexionMatrix hη, hv2, zero_pow (Nat.succ_ne_zero _), add_zero] at hxy
    by_cases hx : v 0 = 0; · exact Or.inl hx
    · by_cases hy : v 1 = 0; · exact Or.inr hy
      · exfalso; let t := v 0 / v 1
        have ht_eq : t ^ sqrtCard F = -η * t := by
          dsimp [t]; rw [div_pow]; field_simp [hy]; linear_combination hxy
        have hmap := congrArg (· ^ sqrtCard F) ht_eq
        rw [pow_sqrtCard_pow_sqrtCard hq, mul_pow, neg_pow_sqrtCard hq, ht_eq,
          show -(η ^ sqrtCard F) * (-η * t) = η ^ (sqrtCard F + 1) * t by
            rw [pow_succ]; ring] at hmap
        exact hpow (mul_right_cancel₀ (div_ne_zero hx hy) (by linear_combination -hmap))
  have hnm_ne (y : Fˣ) : Algebra.norm (halfSubfield hq) (η * (y : F) ^ (sqrtCard F - 1)) ≠ 1 :=
    mt (norm_halfSubfield_eq_one_iff hq).mp <| by
      rw [mul_pow, ← pow_mul, ← card_sub_one_eq hq,
        FiniteField.pow_card_sub_one_eq_one (y : F) y.ne_zero, mul_one]; exact hpow
  choose xFun hxFun_eq hxFun_uniq using fun y : Fˣ ↦
    existsUnique_root_pow_sqrtCard_add_mul hq (mul_ne_zero hη (pow_ne_zero _ y.ne_zero))
      (hnm_ne y) (y : F)⁻¹
  let P₀ := mk F (![1, 0, 0] : Fin 3 → F) (by simp)
  let P₁ := mk F (![0, 1, 0] : Fin 3 → F) (by simp)
  let emb : Fˣ → ℙ F (Fin 3 → F) := fun y ↦ mk F ![xFun y, (y : F), 1] (by simp)
  have hemb_inj : Function.Injective emb := fun y₁ y₂ heq ↦ Units.ext <| by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
    simpa [show c = 1 by simpa using congrFun hc 2] using (congrFun hc 1).symm
  have hnot_emb {v : Fin 3 → F} (hv : v ≠ 0) (hv2 : v 2 = 0) :
      mk F v hv ∉ Set.range emb := fun ⟨y, hy⟩ ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hy
    exact zero_ne_one (by simpa [hv2] using congrFun hc 2 : (0 : F) = 1)
  have h1_le : 1 ≤ sqrtCard F := by have := two_le_sqrtCard hq; omega
  have hrat_eq : curveRatPoints A = insert P₀ (insert P₁ (Set.range emb)) := by
    ext P; refine ⟨fun hP ↦ ?_, ?_⟩
    · induction P using Projectivization.ind with | h v hv =>
      have hv_eval := (mem_curveRatPoints_mk_iff A hv).mp hP
      by_cases hv2 : v 2 = 0
      · rcases hz0_cases v hv2 hv_eval with hv0 | hv1
        · exact Or.inr (Or.inl (mk_eq_coord1 hv hv0 hv2))
        · exact Or.inl (mk_eq_coord0 hv hv1 hv2)
      · right; right; let x₀ := v 0 / v 2; let y₀ := v 1 / v 2
        have hxy_eval : x₀ ^ sqrtCard F * y₀ + η * x₀ * y₀ ^ sqrtCard F + 1 = 0 := by
          rw [eval_curvePoly_twoInflexionMatrix hη] at hv_eval
          have hdiv := congrArg (· / v 2 ^ (sqrtCard F + 1)) hv_eval; rw [zero_div] at hdiv
          dsimp only [x₀, y₀]; rw [div_pow, div_pow]; have := pow_succ (v 2) (sqrtCard F)
          field_simp [hv2] at hdiv ⊢; linear_combination hdiv
        have hy₀ : y₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) <| by
          simp [h0, zero_pow (sqrtCard_ne_zero hq)] at hxy_eval
        let yu := Units.mk0 y₀ hy₀
        have hx₀_sol :
            x₀ ^ sqrtCard F + (η * (yu : F) ^ (sqrtCard F - 1)) * x₀ + (yu : F)⁻¹ = 0 := by
          have hy_pow : y₀ * y₀ ^ (sqrtCard F - 1) = y₀ ^ sqrtCard F := by
            conv_rhs => rw [← Nat.sub_add_cancel h1_le, pow_succ']
          refine (mul_eq_zero.mp ?_).resolve_left hy₀
          calc y₀ * (x₀ ^ sqrtCard F + (η * y₀ ^ (sqrtCard F - 1)) * x₀ + y₀⁻¹)
              = x₀ ^ sqrtCard F * y₀ + η * x₀ * (y₀ * y₀ ^ (sqrtCard F - 1)) + y₀ * y₀⁻¹ := by
                  ring
            _ = 0 := by rw [hy_pow, mul_inv_cancel₀ hy₀, hxy_eval]
        refine ⟨yu, (Projectivization.mk_eq_mk_iff' F _ v _ hv).mpr ⟨(v 2)⁻¹, funext fun i ↦ ?_⟩⟩
        rw [← hxFun_uniq yu x₀ hx₀_sol]
        fin_cases i <;> simp [x₀, y₀, yu, div_eq_mul_inv, hv2, mul_comm]
    · rintro (rfl | rfl | ⟨y, rfl⟩)
      · exact ratInflexionPoints_subset_curveRatPoints A (mem_ratInflexionPoints_iff.mpr
          (mk_coord0_isRatInflexion_twoInflexionMatrix hq hη))
      · exact ratInflexionPoints_subset_curveRatPoints A (mem_ratInflexionPoints_iff.mpr
          (mk_coord1_isRatInflexion_twoInflexionMatrix hq hη))
      · rw [mem_curveRatPoints_mk_iff, eval_curvePoly_twoInflexionMatrix hη]
        have hy_pow : (y : F) * (y : F) ^ (sqrtCard F - 1) = (y : F) ^ sqrtCard F := by
          conv_rhs => rw [← Nat.sub_add_cancel h1_le, pow_succ']
        have hm := congrArg ((y : F) * ·) (hxFun_eq y); rw [mul_zero] at hm
        calc xFun y ^ sqrtCard F * (y : F) + η * xFun y * (y : F) ^ sqrtCard F +
              1 ^ (sqrtCard F + 1)
            = (y : F) * (xFun y ^ sqrtCard F + (η * (y : F) ^ (sqrtCard F - 1)) * xFun y +
                (y : F)⁻¹) := by rw [one_pow, ← mul_inv_cancel₀ y.ne_zero, ← hy_pow]; ring
          _ = 0 := hm
  have hrat_inf : ratInflexionPoints A = {P₀, P₁} := by
    refine Set.Subset.antisymm (fun P hP ↦ ?_) ?_
    · induction P using Projectivization.ind with | h v hv =>
      have hP_rat := ratInflexionPoints_subset_curveRatPoints A hP
      obtain ⟨μ, hμ⟩ := (isRatInflexion_iff_exists_smul_tangentMatrix hq A hv hP_rat).mp
        (mem_ratInflexionPoints_iff.mp hP)
      rw [val_tangentMatrix_twoInflexionMatrix hq hη] at hμ
      have he (i : Fin 3) : (![η⁻¹, η ^ sqrtCard F, 1] : Fin 3 → F) i * v i = (μ : F) * v i := by
        have hi := congrFun hμ i
        fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
      have hv2 : v 2 = 0 := by_contra fun hv2_ne ↦ by
        have hμ1 : (μ : F) = 1 := mul_right_cancel₀ hv2_ne (by simpa using (he 2).symm)
        have hv0 : v 0 = 0 := by_contra fun h0 ↦
          (inv_ne_one.mpr hη1) (mul_right_cancel₀ h0 (by simpa [hμ1] using he 0))
        have hv1 : v 1 = 0 := by_contra fun h1 ↦
          hηs1 (mul_right_cancel₀ h1 (by simpa [hμ1] using he 1))
        have hev := (mem_curveRatPoints_mk_iff A hv).mp hP_rat
        rw [eval_curvePoly_twoInflexionMatrix hη, hv0, hv1] at hev
        simp only [zero_pow (sqrtCard_ne_zero hq), mul_zero, add_zero, zero_add] at hev
        exact hv2_ne ((pow_eq_zero_iff (Nat.succ_ne_zero _)).mp hev)
      rcases hz0_cases v hv2 ((mem_curveRatPoints_mk_iff A hv).mp hP_rat) with hv0 | hv1
      · exact Or.inr (mk_eq_coord1 hv hv0 hv2)
      · exact Or.inl (mk_eq_coord0 hv hv1 hv2)
    · rintro P (rfl | rfl) <;> rw [mem_ratInflexionPoints_iff]
      · exact mk_coord0_isRatInflexion_twoInflexionMatrix hq hη
      · exact mk_coord1_isRatInflexion_twoInflexionMatrix hq hη
  have hN : ratPointCount A = Fintype.card F + 1 := by
    have h4 := four_le_card hq
    have hP₀_not2 : P₀ ∉ insert P₁ (Set.range emb) := by
      simp [mk_100_ne_010, hnot_emb (by simp) (rfl : (![1, 0, 0] : Fin 3 → F) 2 = 0), P₀, P₁]
    rw [ratPointCount_def, hrat_eq, Set.ncard_insert_of_notMem hP₀_not2 (Set.toFinite _),
      Set.ncard_insert_of_notMem (hnot_emb (by simp) rfl) (Set.toFinite _),
      Set.ncard_range_of_injective hemb_inj, Nat.card_eq_fintype_card, Fintype.card_units]
    omega
  rw [curveType_def, hN, ratInflexionCount_def, hrat_inf, Set.ncard_pair mk_100_ne_010]

section TableOne

variable (F) in
/-- Projective equivalence setoid on `GL(3, F)` via `AreProjectivelyEquivalentCurve`. -/
def curveProjEquivSetoid : Setoid (GeneralLinearGroup (Fin 3) F) where
  r := AreProjectivelyEquivalentCurve
  iseqv := ⟨AreProjectivelyEquivalentCurve.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
theorem curveProjEquivSetoid_def : curveProjEquivSetoid F =
    ⟨AreProjectivelyEquivalentCurve, ⟨AreProjectivelyEquivalentCurve.refl,
      fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩ := by rfl
@[simp] theorem curveProjEquivSetoid_r (A B : GeneralLinearGroup (Fin 3) F) :
    (curveProjEquivSetoid F).r A B ↔ AreProjectivelyEquivalentCurve A B := by rfl

private lemma tangentMatrix_sigmaCongruence_rel (hq : IsSquare (Fintype.card F))
    {A₁ A₂ T : GeneralLinearGroup (Fin 3) F} {c : Fˣ}
    (h : A₂.1 = (c : F) • Matrix.sigmaCongruence (halfFrobenius hq) T.1 A₁.1) :
    T.1 * (tangentMatrix hq A₂).1 =
      ((c : F) ^ sqrtCard F * (c⁻¹ : F)) • ((tangentMatrix hq A₁).1 * T.1) := by
  let B := mirrorMatrix hq T * A₁ * T
  have hA₂_eq : A₂.1 = (c : F) • B.1 := by
    simpa [B, Units.val_mul, Matrix.sigmaCongruence_def] using h
  have hA₂_inv : (A₂⁻¹).1 = (c⁻¹ : F) • (B⁻¹).1 := by
    have hm : A₂.1 * ((c⁻¹ : F) • (B⁻¹).1) = 1 := by
      rw [hA₂_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ c.ne_zero,
        one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 := congrArg ((A₂⁻¹).1 * ·) hm
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
      Matrix.mul_one] at h2
    exact h2.symm
  have hA₂_mir : (mirrorMatrix hq A₂).1 = ((c : F) ^ sqrtCard F) • (mirrorMatrix hq B).1 := by
    rw [val_mirrorMatrix, val_mirrorMatrix, hA₂_eq]; ext i j
    simp [Matrix.sigmaConjTranspose_apply, halfFrobenius_apply, mul_pow]
  have hB_mir : (mirrorMatrix hq B).1 = (mirrorMatrix hq T).1 * (mirrorMatrix hq A₁).1 * T.1 := by
    simp [B, mirrorMatrix_mul, mul_assoc]
  rw [val_tangentMatrix, ← val_mirrorMatrix hq A₂, hA₂_inv, hA₂_mir, hB_mir]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; simp only [B, mul_inv_rev, Units.val_mul, val_tangentMatrix, ← val_mirrorMatrix,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T.1, ← Units.val_mul T _, mul_inv_cancel, Units.val_one, Matrix.one_mul,
    ← Matrix.mul_assoc (mirrorMatrix hq T)⁻¹.1, ← Units.val_mul (mirrorMatrix hq T)⁻¹ _,
    inv_mul_cancel, Units.val_one, Matrix.one_mul]

private lemma twoInflexion_equiv_rel (hq : IsSquare (Fintype.card F)) {η₁ η₂ : F}
    (hη₁ : η₁ ≠ 0) (hη₂ : η₂ ≠ 0)
    (hEq : AreProjectivelyEquivalentCurve (twoInflexionMatrix hη₁) (twoInflexionMatrix hη₂)) :
    ∃ (T : GeneralLinearGroup (Fin 3) F) (c : Fˣ),
      (twoInflexionMatrix hη₂).1 =
        (c : F) • Matrix.sigmaCongruence (halfFrobenius hq) T.1 (twoInflexionMatrix hη₁).1 ∧
      ∀ {i j : Fin 3}, T.1 i j ≠ 0 → (![η₂⁻¹, η₂ ^ sqrtCard F, 1] : Fin 3 → F) j =
        ((c : F) ^ sqrtCard F * (c⁻¹ : F)) * (![η₁⁻¹, η₁ ^ sqrtCard F, 1] : Fin 3 → F) i := by
  obtain ⟨T, c, hc⟩ := (areProjectivelyCongruent_iff hq).mp
    ((areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq _ _).mpr hEq)
  have hrel := tangentMatrix_sigmaCongruence_rel hq hc
  rw [val_tangentMatrix_twoInflexionMatrix hq hη₁, val_tangentMatrix_twoInflexionMatrix hq hη₂]
    at hrel
  refine ⟨T, c, hc, fun {i j} hij ↦ mul_left_cancel₀ hij ?_⟩
  have h := congrFun (congrFun hrel i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h
  linear_combination h

private lemma areProjectivelyEquivalentCurve_twoInflexionMatrix_eq_of_pow_eq_one_ne_one
    (hq : IsSquare (Fintype.card F)) {η₁ η₂ : F} (hη₁ : η₁ ≠ 0) (hη₂ : η₂ ≠ 0)
    (hpow₁ : η₁ ^ (sqrtCard F + 1) = 1) (hne₁ : η₁ ≠ 1)
    (hpow₂ : η₂ ^ (sqrtCard F + 1) = 1) (hne₂ : η₂ ≠ 1)
    (hEq : AreProjectivelyEquivalentCurve (twoInflexionMatrix hη₁) (twoInflexionMatrix hη₂)) :
    η₁ = η₂ := by
  obtain ⟨T, c, _, hentry'⟩ := twoInflexion_equiv_rel hq hη₁ hη₂ hEq
  have hentry {i j : Fin 3} (hij : T.1 i j ≠ 0) : (![η₂⁻¹, η₂⁻¹, 1] : Fin 3 → F) j =
      ((c : F) ^ sqrtCard F * (c⁻¹ : F)) * (![η₁⁻¹, η₁⁻¹, 1] : Fin 3 → F) i := by
    simpa [pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hpow₁,
      pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hpow₂] using hentry' hij
  have hT22 : T.1 2 2 ≠ 0 := fun h22 ↦ by
    have h02 : T.1 0 2 ≠ 0 ∨ T.1 1 2 ≠ 0 := by
      by_contra! h0; exact det_ne_zero T (by rw [Matrix.det_fin_three, h0.1, h0.2, h22]; ring)
    have hlam1 : (c : F) ^ sqrtCard F * (c⁻¹ : F) = η₁ := by
      rcases h02 with h02 | h12 <;> [have h := (hentry h02).symm; have h := (hentry h12).symm] <;>
        exact inv_injective <| by simp at h; field_simp [hη₁] at h ⊢; exact h.symm
    have h2_or : T.1 2 0 ≠ 0 ∨ T.1 2 1 ≠ 0 := by
      by_contra! h0; exact det_ne_zero T (by rw [Matrix.det_fin_three, h0.1, h0.2, h22]; ring)
    have hlam2 : (c : F) ^ sqrtCard F * (c⁻¹ : F) = η₂⁻¹ := by
      rcases h2_or with h20 | h21 <;>
        [have h := (hentry h20).symm; have h := (hentry h21).symm] <;> simpa using h
    have hne_00 : η₂⁻¹ ≠ ((c : F) ^ sqrtCard F * (c⁻¹ : F)) * η₁⁻¹ := by
      rw [← hlam2, hlam1, mul_inv_cancel₀ hη₁]
      exact fun h ↦ hne₂ (inv_eq_one.mp (by rw [← h, ← hlam2, hlam1]))
    have hb {i j : Fin 3} (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) : T.1 i j = 0 :=
      by_contra fun h ↦ hne_00 (by
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simpa using hentry h)
    exact det_ne_zero T (by
      rw [Matrix.det_fin_three, hb (Or.inl rfl) (Or.inl rfl), hb (Or.inl rfl) (Or.inr rfl),
        hb (Or.inr rfl) (Or.inl rfl), hb (Or.inr rfl) (Or.inr rfl), h22]; ring)
  have hlam1 : (c : F) ^ sqrtCard F * (c⁻¹ : F) = 1 := by simpa using (hentry hT22).symm
  have hcol2 {i : Fin 3} (hi : i = 0 ∨ i = 1) : T.1 i 2 = 0 := by_contra fun h ↦ hne₁
    (inv_eq_one.mp (by rcases hi with rfl | rfl <;> simpa [hlam1] using (hentry h).symm))
  have hnz : T.1 0 0 ≠ 0 ∨ T.1 0 1 ≠ 0 ∨ T.1 1 0 ≠ 0 ∨ T.1 1 1 ≠ 0 := by
    by_contra! h0; exact det_ne_zero T (by
      rw [Matrix.det_fin_three, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2,
        hcol2 (Or.inl rfl), hcol2 (Or.inr rfl)]; ring)
  exact inv_injective (by rcases hnz with h | h | h | h <;> simpa [hlam1] using (hentry h).symm)

private lemma areProjectivelyEquivalentCurve_twoInflexionMatrix_iff_of_pow_ne_one
    (hq : IsSquare (Fintype.card F)) {η₁ η₂ : F} (hη₁ : η₁ ≠ 0) (hη₂ : η₂ ≠ 0)
    (hpow₁ : η₁ ^ (sqrtCard F + 1) ≠ 1) (hpow₂ : η₂ ^ (sqrtCard F + 1) ≠ 1) :
    AreProjectivelyEquivalentCurve (twoInflexionMatrix hη₁) (twoInflexionMatrix hη₂) ↔
      η₂ = η₁ ∨ η₂ = (η₁ ^ sqrtCard F)⁻¹ := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · obtain ⟨T, c, hc, hentry⟩ := twoInflexion_equiv_rel hq hη₁ hη₂ hEq
    let lam := (c : F) ^ sqrtCard F * (c⁻¹ : F)
    have hη₁_pair : η₁⁻¹ ≠ η₁ ^ sqrtCard F :=
      fun heq ↦ hpow₁ <| by rw [pow_succ', ← heq, mul_inv_cancel₀ hη₁]
    have hη₂_inv1 : η₂⁻¹ ≠ 1 := fun heq ↦ hpow₂ (by rw [inv_eq_one.mp heq, one_pow])
    have h02_12 : ¬ (T.1 0 2 ≠ 0 ∧ T.1 1 2 ≠ 0) := fun ⟨h02, h12⟩ ↦ by
      have hl0 := (hentry h02).symm; have hl1 := (hentry h12).symm
      have hl_ne : lam ≠ 0 := fun hl0' ↦ by simp [lam, hl0'] at hl0
      exact hη₁_pair (mul_left_cancel₀ hl_ne (by simpa [lam] using hl0.trans hl1.symm))
    have hT22 : T.1 2 2 ≠ 0 := fun h22 ↦ by
      have hA22 := congrFun (congrFun hc 2) 2
      simp only [val_twoInflexionMatrix, twoInflexionRawMatrix_def, Matrix.smul_apply,
        smul_eq_mul, sigmaCongruence_apply, Fin.sum_univ_three] at hA22
      have hprod0 : T.1 0 2 * T.1 1 2 = 0 :=
        by_contra fun hp ↦ h02_12 ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩
      rcases mul_eq_zero.mp hprod0 with h0 | h1
      · simp [h0, h22, zero_pow (sqrtCard_ne_zero hq)] at hA22
      · simp [h1, h22, zero_pow (sqrtCard_ne_zero hq)] at hA22
    have hlam1 : lam = 1 := by simpa [lam] using (hentry hT22).symm
    have h20 : T.1 2 0 = 0 := by_contra fun h ↦ hη₂_inv1 (by simpa [lam, hlam1] using hentry h)
    have hcol0 : T.1 0 0 ≠ 0 ∨ T.1 1 0 ≠ 0 := by
      by_contra! h0; exact det_ne_zero T (by rw [Matrix.det_fin_three, h0.1, h0.2, h20]; ring)
    rcases hcol0 with h00 | h10
    · exact Or.inl (inv_injective (by simpa [lam, hlam1] using hentry h00))
    · exact Or.inr (inv_injective (by simpa [lam, hlam1] using hentry h10))
  · rintro (rfl | rfl); · exact AreProjectivelyEquivalentCurve.refl _
    let Traw : Matrix (Fin 3) (Fin 3) F := !![0, 1, 0; (η₁ ^ sqrtCard F)⁻¹, 0, 0; 0, 0, 1]
    let T := mkOfDetNeZero Traw (by
      rw [show Traw.det = -(η₁ ^ sqrtCard F)⁻¹ by simp [Traw, Matrix.det_fin_three]]
      exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hη₁)))
    rw [← areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq,
      areProjectivelyCongruent_iff]
    refine ⟨T, 1, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [val_twoInflexionMatrix,
      twoInflexionRawMatrix_def, T, Traw, sigmaCongruence_apply, Fin.sum_univ_three, inv_pow,
      pow_sqrtCard_pow_sqrtCard hq, inv_mul_cancel₀ hη₁, zero_pow (sqrtCard_ne_zero hq)]

/-- Every Hermitian-relative curve with `2 ≤ ratInflexionCount A` has type
`(√q³ + 1, √q³ + 1)`, `(√q + 1, √q + 1)`, or `(q + 1, 2)` (**Theorem `\label{IqCge2}`**). -/
theorem curveType_mem_of_two_le_ratInflexionCount (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F} (h2 : 2 ≤ ratInflexionCount A) :
    curveType A ∈ ({(sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1),
      (sqrtCard F + 1, sqrtCard F + 1), (Fintype.card F + 1, 2)} : Set (ℕ × ℕ)) := by
  obtain ⟨η, hη, hEq⟩ :=
    (two_le_ratInflexionCount_iff_areProjectivelyEquivalentCurve_twoInflexionMatrix hq A).mp h2
  rw [hEq.curveType_eq hq]; by_cases hη1 : η = 1
  · subst hη1; left; exact curveType_twoInflexionMatrix_of_eq_one hq
  · by_cases hpow : η ^ (sqrtCard F + 1) = 1
    · right; left; exact curveType_twoInflexionMatrix_of_pow_eq_one_ne_one hq hη hpow hη1
    · right; right; exact curveType_twoInflexionMatrix_of_pow_ne_one hq hη hpow

private lemma sqrtCard_add_one_lt_cube_add_one (hq : IsSquare (Fintype.card F)) :
    sqrtCard F + 1 < sqrtCard F ^ 3 + 1 := by
  have := two_le_sqrtCard hq; rw [pow_succ, pow_two]; nlinarith
private lemma twoInflexionMatrix_of_curveType_eq_nonHermitian (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F} {N I : ℕ} (ht : curveType A = (N, I)) (hI2 : 2 ≤ I)
    (hN_ne : N ≠ sqrtCard F ^ 3 + 1) :
    ∃ (η : F) (hη : η ≠ 0), AreProjectivelyEquivalentCurve A (twoInflexionMatrix hη) ∧
      curveType (twoInflexionMatrix hη) = (N, I) ∧ η ≠ 1 := by
  obtain ⟨η, hη, hEq⟩ :=
    (two_le_ratInflexionCount_iff_areProjectivelyEquivalentCurve_twoInflexionMatrix hq A).mp
      (by rw [curveType_def, Prod.mk.injEq] at ht; omega)
  have htype' := (hEq.curveType_eq hq).symm.trans ht
  refine ⟨η, hη, hEq, htype', fun h1 ↦ hN_ne ?_⟩
  subst h1; rw [curveType_twoInflexionMatrix_of_eq_one hq, Prod.mk.injEq] at htype'
  exact htype'.1.symm

/-- **Table 1 `\label{Iqcge2}` row (a)**: there is exactly `1` projective equivalence class of
Hermitian-relative curves of type `(√q³ + 1, √q³ + 1)`. -/
theorem ncard_quotient_curveType_hermitian (hq : IsSquare (Fintype.card F)) :
    {C : Quotient (curveProjEquivSetoid F) |
      ∃ A, C = Quotient.mk (curveProjEquivSetoid F) A ∧
        curveType A = (sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1)}.ncard = 1 := by
  have hS : {C : Quotient (curveProjEquivSetoid F) |
      ∃ A, C = Quotient.mk (curveProjEquivSetoid F) A ∧
        curveType A = (sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1)} =
      {Quotient.mk (curveProjEquivSetoid F) 1} := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨1, rfl, curveType_of_isHermitianCurve hq (isHermitianCurve_one hq)⟩⟩
    rintro ⟨A, rfl, htype⟩
    have hA_herm : IsHermitianCurve hq A := by_contra fun hnot ↦ by
      have hI := ratInflexionCount_le_sqrtCard_add_one_of_not_isHermitianCurve hq hnot
      rw [curveType_def, Prod.mk.injEq] at htype
      have := sqrtCard_add_one_lt_cube_add_one hq; omega
    exact Quotient.sound
      ((isHermitianCurve_iff_areProjectivelyEquivalentCurve_one hq A).mp hA_herm)
  rw [hS, Set.ncard_singleton]

/-- **Table 1 `\label{Iqcge2}` row (b)**: there are exactly `√q` projective equivalence classes of
Hermitian-relative curves of type `(√q + 1, √q + 1)`. -/
theorem ncard_quotient_curveType_sqrtCard_add_one (hq : IsSquare (Fintype.card F)) :
    {C : Quotient (curveProjEquivSetoid F) |
      ∃ A, C = Quotient.mk (curveProjEquivSetoid F) A ∧
        curveType A = (sqrtCard F + 1, sqrtCard F + 1)}.ncard = sqrtCard F := by
  classical
  let T : Set F := {η : F | η ^ (sqrtCard F + 1) = 1 ∧ η ≠ 1}
  let g : T → Quotient (curveProjEquivSetoid F) :=
    fun η ↦ Quotient.mk (curveProjEquivSetoid F)
      (twoInflexionMatrix (ne_zero_of_pow_sqrtCard_add_one_eq_one η.2.1))
  have hg_inj : Function.Injective g := fun η₁ η₂ heq ↦ Subtype.ext <|
    areProjectivelyEquivalentCurve_twoInflexionMatrix_eq_of_pow_eq_one_ne_one hq
      _ _ η₁.2.1 η₁.2.2 η₂.2.1 η₂.2.2 (Quotient.exact heq)
  have hrange : Set.range g = {C : Quotient (curveProjEquivSetoid F) |
      ∃ A, C = Quotient.mk (curveProjEquivSetoid F) A ∧
        curveType A = (sqrtCard F + 1, sqrtCard F + 1)} := by
    ext C; refine ⟨fun ⟨η, hη⟩ ↦ hη ▸ ⟨twoInflexionMatrix _, rfl,
      curveType_twoInflexionMatrix_of_pow_eq_one_ne_one hq _ η.2.1 η.2.2⟩,
      fun ⟨A, hA, htype⟩ ↦ ?_⟩
    subst hA; have := two_le_sqrtCard hq; have := sqrtCard_add_one_lt_cube_add_one hq
    obtain ⟨η, hη, hEq, htype', hη1⟩ :=
      twoInflexionMatrix_of_curveType_eq_nonHermitian hq htype (by omega) (by omega)
    have hpow : η ^ (sqrtCard F + 1) = 1 := by_contra fun hpow ↦ by
      rw [curveType_twoInflexionMatrix_of_pow_ne_one hq hη hpow, Prod.mk.injEq] at htype'; omega
    exact ⟨⟨η, hpow, hη1⟩, (Quotient.sound hEq).symm⟩
  have hT_card : T.ncard = sqrtCard F := by
    rw [← show {x : F | x ^ (sqrtCard F + 1) = 1} \ {1} = T by ext x; simp [T],
      Set.ncard_sdiff_singleton_of_mem (show (1 : F) ∈ {x : F | x ^ (sqrtCard F + 1) = 1} from
        one_pow _), ncard_pow_sqrtCard_add_one_eq_one hq, Nat.add_sub_cancel]
  rw [← hrange, Set.ncard_range_of_injective hg_inj, Nat.card_coe_set_eq, hT_card]

/-- **Table 1 `\label{Iqcge2}` divisibility**: `2 ∣ (√q + 1) * (√q - 2)` for every square
prime power `q`. -/
theorem two_dvd_sqrtCard_add_one_mul_sqrtCard_sub_two (hq : IsSquare (Fintype.card F)) :
    2 ∣ (sqrtCard F + 1) * (sqrtCard F - 2) := by
  have hr2 := two_le_sqrtCard hq
  rcases Nat.even_or_odd (sqrtCard F) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨(sqrtCard F + 1) * (k - 1), by rw [show sqrtCard F - 2 = 2 * (k - 1) by omega]; ring⟩
  · exact ⟨(k + 1) * (sqrtCard F - 2), by rw [show sqrtCard F + 1 = 2 * (k + 1) by omega]; ring⟩

/-- **Table 1 `\label{Iqcge2}` row (c)**: there are exactly `(√q + 1)(√q - 2) / 2` projective
equivalence classes of Hermitian-relative curves of type `(q + 1, 2)`. -/
theorem ncard_quotient_curveType_card_add_one_two (hq : IsSquare (Fintype.card F)) :
    {C : Quotient (curveProjEquivSetoid F) |
      ∃ A, C = Quotient.mk (curveProjEquivSetoid F) A ∧
        curveType A = (Fintype.card F + 1, 2)}.ncard =
      (sqrtCard F + 1) * (sqrtCard F - 2) / 2 := by
  classical
  let T : Set F := {η : F | η ≠ 0 ∧ η ^ (sqrtCard F + 1) ≠ 1}
  let g : T → Quotient (curveProjEquivSetoid F) :=
    fun η ↦ Quotient.mk (curveProjEquivSetoid F) (twoInflexionMatrix η.2.1)
  have hrange : Set.range g = {C : Quotient (curveProjEquivSetoid F) |
      ∃ A, C = Quotient.mk (curveProjEquivSetoid F) A ∧
        curveType A = (Fintype.card F + 1, 2)} := by
    ext C; refine ⟨fun ⟨η, hη⟩ ↦ hη ▸ ⟨twoInflexionMatrix η.2.1, rfl,
      curveType_twoInflexionMatrix_of_pow_ne_one hq η.2.1 η.2.2⟩, fun ⟨A, hA, htype⟩ ↦ ?_⟩
    subst hA; have := two_le_sqrtCard hq
    have hlt : Fintype.card F + 1 < sqrtCard F ^ 3 + 1 := by
      rw [← sqrtCard_sq hq, show sqrtCard F ^ 3 = sqrtCard F ^ 2 * sqrtCard F by ring]; nlinarith
    obtain ⟨η, hη, hEq, htype', hη1⟩ :=
      twoInflexionMatrix_of_curveType_eq_nonHermitian hq htype (le_refl 2) (ne_of_lt hlt)
    have hpow : η ^ (sqrtCard F + 1) ≠ 1 := fun hpow1 ↦ by
      rw [curveType_twoInflexionMatrix_of_pow_eq_one_ne_one hq hη hpow1 hη1, Prod.mk.injEq]
        at htype'
      omega
    exact ⟨⟨η, hη, hpow⟩, (Quotient.sound hEq).symm⟩
  let dual : T → T := fun η ↦
    ⟨(η.1 ^ sqrtCard F)⁻¹, inv_ne_zero (pow_ne_zero _ η.2.1), fun hpow1 ↦ η.2.2 <| by
      have h1 : (η.1 ^ sqrtCard F) ^ (sqrtCard F + 1) = 1 := by
        rw [← inv_inv (η.1 ^ sqrtCard F), inv_pow, hpow1, inv_one]
      have h2 := congrArg (· ^ sqrtCard F) h1
      rwa [← pow_mul, mul_comm, pow_mul, pow_sqrtCard_pow_sqrtCard hq, one_pow] at h2⟩
  have hdual_ne (η : T) : dual η ≠ η := fun heq ↦ η.2.2 <| by
    have h1 : η.1 * η.1 ^ sqrtCard F = 1 := by
      conv_lhs => lhs; rw [← congrArg Subtype.val heq]
      exact inv_mul_cancel₀ (pow_ne_zero _ η.2.1)
    rwa [← pow_succ'] at h1
  have hfib (y : Quotient (curveProjEquivSetoid F)) (hy : y ∈ Finset.univ.image g) :
      (Finset.univ.filter fun x : T ↦ g x = y).card = 2 := by
    obtain ⟨η, -, rfl⟩ := Finset.mem_image.mp hy
    have hfilt : (Finset.univ.filter fun x : T ↦ g x = g η) = {η, dual η} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
      refine ⟨fun hx ↦ (areProjectivelyEquivalentCurve_twoInflexionMatrix_iff_of_pow_ne_one hq
          η.2.1 x.2.1 η.2.2 x.2.2).mp (Quotient.exact hx).symm, ?_⟩
      rintro (hx | hx)
      · rw [Subtype.ext hx]
      · rw [Subtype.ext hx]
        exact Quotient.sound ((areProjectivelyEquivalentCurve_twoInflexionMatrix_iff_of_pow_ne_one
          hq (dual η).2.1 η.2.1 (dual η).2.2 η.2.2).mpr (Or.inr (by
            dsimp [dual]; rw [inv_pow, pow_sqrtCard_pow_sqrtCard hq, inv_inv])))
    rw [hfilt, Finset.card_pair (hdual_ne η).symm]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := g) (s := (Finset.univ : Finset T))
    (t := Finset.univ.image g) fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ] at hpart
  have hT_card : Fintype.card T = (sqrtCard F + 1) * (sqrtCard F - 2) := by
    have hnz_card : {η : F | η ≠ 0}.ncard = Fintype.card F - 1 := by
      rw [show ({η : F | η ≠ 0} : Set F) = ({0} : Set F)ᶜ by ext x; simp,
        Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      show T = {η : F | η ≠ 0} \ {η : F | η ^ (sqrtCard F + 1) = 1} by ext x; simp [T],
      Set.ncard_sdiff (fun _ hx ↦ ne_zero_of_pow_sqrtCard_add_one_eq_one hx) (Set.toFinite _),
      hnz_card, ncard_pow_sqrtCard_add_one_eq_one hq, card_sub_one_eq hq]
    calc (sqrtCard F - 1) * (sqrtCard F + 1) - (sqrtCard F + 1)
        = (sqrtCard F - 1) * (sqrtCard F + 1) - 1 * (sqrtCard F + 1) := by rw [one_mul]
      _ = (sqrtCard F - 1 - 1) * (sqrtCard F + 1) := (Nat.sub_mul _ 1 _).symm
      _ = (sqrtCard F + 1) * (sqrtCard F - 2) := by rw [mul_comm, Nat.sub_sub]
  have himg_card : (Set.range g).ncard = (Finset.univ.image g).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [← hrange, himg_card]; omega

end TableOne
end TwoInflexions

/-! ### 3. Complete Classification of `N_q(C) = I_q(C)` Curves (Theorem `\label{same}`) -/
section AllInflexionCurves
variable {F : Type*} [Field F] [Fintype F]

/-- **Theorem (`\label{same}`, existence)**: over every finite field `F` of square cardinality
`q`, there exist Hermitian-relative curves of types `(√q³ + 1, √q³ + 1)`, `(√q + 1, √q + 1)`, and
`(1, 1)`. -/
theorem exists_curveType_all_inflexions (hq : IsSquare (Fintype.card F)) :
    (∃ A : GeneralLinearGroup (Fin 3) F,
        curveType A = (sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1)) ∧
      (∃ A : GeneralLinearGroup (Fin 3) F, curveType A = (sqrtCard F + 1, sqrtCard F + 1)) ∧
      (∃ A : GeneralLinearGroup (Fin 3) F, curveType A = (1, 1)) := by
  obtain ⟨η, hη_pow, hη_ne1⟩ := exists_pow_sqrtCard_add_one_eq_one_ne_one hq
  exact ⟨⟨1, curveType_of_isHermitianCurve hq (isHermitianCurve_one hq)⟩,
    ⟨twoInflexionMatrix (ne_zero_of_pow_sqrtCard_add_one_eq_one hη_pow),
      curveType_twoInflexionMatrix_of_pow_eq_one_ne_one hq
        (ne_zero_of_pow_sqrtCard_add_one_eq_one hη_pow) hη_pow hη_ne1⟩,
    exists_onePointMatrix_curveType_eq_one_one hq⟩

/-- **Theorem (`\label{same}`, classification)**: if a Hermitian-relative curve `C_A` satisfies
`ratPointCount A = ratInflexionCount A`, then `curveType A` is `(√q³ + 1, √q³ + 1)`,
`(√q + 1, √q + 1)`, or `(1, 1)`. -/
theorem curveType_mem_of_ratPointCount_eq_ratInflexionCount (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F} (h : ratPointCount A = ratInflexionCount A) :
    curveType A ∈ ({(sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1),
      (sqrtCard F + 1, sqrtCard F + 1), (1, 1)} : Set (ℕ × ℕ)) := by
  rcases eq_or_lt_of_le (one_le_ratPointCount hq A) with hN1 | hN2
  · right; right; exact (ratPointCount_eq_one_iff_curveType_eq_one_one hq A).mp hN1.symm
  · have hI2 : 2 ≤ ratInflexionCount A := by omega
    rcases curveType_mem_of_two_le_ratInflexionCount hq hI2 with hH | hS | hQ
    · left; exact hH
    · right; left; exact hS
    · exfalso; rw [Set.mem_singleton_iff, curveType_def, Prod.mk.injEq] at hQ
      have := four_le_card hq; omega
end AllInflexionCurves

end Papers.arxiv_2610_09672
