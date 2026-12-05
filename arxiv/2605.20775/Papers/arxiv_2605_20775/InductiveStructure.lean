module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20775.DoubleExtensionsOdd
public import Papers.arxiv_2605_20775.MilnorStructure
import Mathlib.LinearAlgebra.Dimension.Free
import PaperLib.LinearAlgebra.BilinearForm.Adjoint

/-!
# Section 5: Inductive Structure of Pseudo-Euclidean Novikov Superalgebras

Formalization of Section 5 of Saïd Benayadi, Sofiane Bouarroudj, and Hamza El
Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties* (`arXiv:2605.20775`):

- Canonical subalgebra and quotient superspace constructions (`subMul`, `quotientGrading`,
  `decompositionQuotientGrading`, `quotientMul`, `quotientForm`) and Proposition `\ref{reduit}`
  (repaired Part `(i)` and Part `(ii)` on the reduced quotient `I⊥ / I`).
- Theorem `\ref{central}`: every finite-dimensional even pseudo-Euclidean Novikov superalgebra
  with degenerate square `A • A` is an even or odd double extension of a graded subsuperspace of
  codimension `2`.
- Repaired Theorem `\ref{central1}`: every finite-dimensional odd pseudo-Euclidean Novikov
  superalgebra with degenerate square `A • A` is an even double extension or a repaired odd double
  extension (with central scalar `λ : K`) of a graded subsuperspace of codimension `2`.
- Inductive double-extension chain `DoubleExtChain`, Corollary `\ref{start-abel}`, Theorem
  `\ref{Milnor1}`, repaired Corollary `\ref{start-abel2}`, and Theorem L2872 (odd Milnor inductive
  description).

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 5 (lines 2554–2876).

## Formalization Notes

- Proposition `\ref{reduit}`(i) (L2564) claims that both `I` and `I⊥` are totally isotropic; only
  `I` is totally isotropic (`I ≤ I⊥`), while `I⊥` is a graded two-sided ideal.
- Theorem `\ref{central1}` (L2832) and Corollary `\ref{start-abel2}` (L2843) depend on the repaired
  odd double extension of odd bases with central scalar `λ : K` in `d • d = b₀ + λ e` (and the
  repaired Koszul sign in `IsOddAdmissibleOdd`).
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic, linear-algebra, and transfer helpers -/

private lemma eq_zero_of_eq_neg_ind {K : Type*} [Field K] [CharZero K] {a : K} (h : a = -a) :
    a = 0 := by
  have h2 : (2 : K) * a = 0 := by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma map_units_smul_ind {R M N F : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [FunLike F M N] [LinearMapClass F R M N] (f : F) (u : ℤˣ)
    (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma finrank_add_orthogonal_ind {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    {S : Submodule K A} (hgr : IsGradedSubmodule 𝒜 S) :
    Module.finrank K S + Module.finrank K (B.orthogonal S) = Module.finrank K A := by
  obtain ⟨hH, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hφ : LinearMap.ker (S.dualRestrict.comp B) = B.orthogonal S := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.ext_iff,
      Submodule.dualRestrict_apply, LinearMap.zero_apply,
      mem_orthogonal_iff_right_of_isGraded hH hS hgr]
    exact ⟨fun h y hy ↦ h ⟨y, hy⟩, fun h y ↦ h y.1 y.2⟩
  have hsurj : Function.Surjective (S.dualRestrict.comp B) := fun f ↦ by
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    obtain ⟨v, hv⟩ := (LinearMap.BilinForm.isPerfPair_iff_nondegenerate.mpr hnd).bijective_left.2
      (f.comp (S.projectionOnto T hST))
    refine ⟨v, LinearMap.ext fun x ↦ ?_⟩
    simp [LinearMap.comp_apply, Submodule.dualRestrict_apply, hv,
      Submodule.projectionOnto_apply_left]
  have hrk := LinearMap.finrank_range_add_finrank_ker (S.dualRestrict.comp B)
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hφ] at hrk

private lemma orthogonal_orthogonal_eq_self {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    {S : Submodule K A} (hgr : IsGradedSubmodule 𝒜 S) :
    B.orthogonal (B.orthogonal S) = S := by
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hle : S ≤ B.orthogonal (B.orthogonal S) := fun x hx ↦
    (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun y hy ↦
      (mem_orthogonal_iff_right_of_isGraded hH hS hgr).mp hy x hx
  have h1 := finrank_add_orthogonal_ind hPE hgr
  have h2 := finrank_add_orthogonal_ind hPE (isGradedSubmodule_orthogonal hH hS hgr)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma isGradedSubmodule_span_singleton {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {p_e : ZMod 2} {e : A}
    (he : e ∈ 𝒜 p_e) : IsGradedSubmodule 𝒜 (Submodule.span K ({e} : Set A)) := by
  intro i x hx
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  rw [map_smul]
  by_cases h : p_e = i
  · rw [proj_of_mem_same 𝒜 (h ▸ he)]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  · rw [proj_of_mem_ne 𝒜 he h, smul_zero]; exact zero_mem _

private lemma exists_homogeneous_mem_of_ne_bot {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {S : Submodule K A}
    (hgr : IsGradedSubmodule 𝒜 S) (hne : S ≠ ⊥) :
    ∃ (p_e : ZMod 2) (e : A), e ≠ 0 ∧ e ∈ 𝒜 p_e ∧ e ∈ S := by
  obtain ⟨x, hxS, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_cases h0 : proj 𝒜 0 x = 0
  · refine ⟨1, proj 𝒜 1 x, fun h1 ↦ hxne ?_, proj_mem 𝒜 1 x, hgr 1 x hxS⟩
    rw [← proj_zero_add_proj_one 𝒜 x, h0, h1, add_zero]
  · exact ⟨0, proj 𝒜 0 x, h0, proj_mem 𝒜 0 x, hgr 0 x hxS⟩

private lemma isPseudoEuclideanNovikovSuper_of_iso {K A B : Type*} [Field K] [AddCommGroup A]
    [Module K A] [AddCommGroup B] [Module K B] {𝒜 : ZMod 2 → Submodule K A}
    {ℬ : ZMod 2 → Submodule K B} {p : ZMod 2} {formA : LinearMap.BilinForm K A}
    {formB : LinearMap.BilinForm K B} {mulA : A →ₗ[K] A →ₗ[K] A} {mulB : B →ₗ[K] B →ₗ[K] B}
    (e : PseudoEuclideanIso 𝒜 ℬ mulA mulB formA formB)
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p formA mulA) :
    IsPseudoEuclideanNovikovSuper ℬ p formB mulB := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  obtain ⟨hH, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  obtain ⟨hLS, hR⟩ := (isNovikovSuper_iff 𝒜).mp hNov
  obtain ⟨hhom, hLS'⟩ := (isLeftSymmSuper_iff 𝒜).mp hLS
  have hf : ∀ x y : B, formB x y = formA (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) :=
    fun x y ↦ by simpa using e.map_form (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)
  have hm : ∀ x y : B,
      mulB x y = e.toLinearEquiv (mulA (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)) :=
    fun x y ↦ by simpa using (e.map_mul (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)).symm
  have hhomB : IsHomogeneousBilinearMap ℬ 0 mulB := fun i j x y hx hy ↦ by
    rw [hm]; exact e.map_mem_grading (hhom (e.symm_map_mem_grading hx) (e.symm_map_mem_grading hy))
  refine (isPseudoEuclideanNovikovSuper_iff ℬ).mpr
    ⟨isPseudoEuclideanSuperspace_iff.mpr
      ⟨isHomogeneousForm_iff.mpr fun i j x y hx hy hij ↦ by
        rw [hf]; exact (isHomogeneousForm_iff.mp hH) i j _ _ (e.symm_map_mem_grading hx)
          (e.symm_map_mem_grading hy) hij,
       isSuperSymmForm_iff.mpr fun i j x y hx hy ↦ by
        rw [hf, hf]; exact (isSuperSymmForm_iff.mp hS) i j _ _ (e.symm_map_mem_grading hx)
          (e.symm_map_mem_grading hy),
       ⟨fun x hx ↦ by
         simpa using congrArg e.toLinearEquiv
           (hnd.1 (e.toLinearEquiv.symm x) fun y ↦ by simpa [hf] using hx (e.toLinearEquiv y)),
        fun x hx ↦ by
         simpa using congrArg e.toLinearEquiv
           (hnd.2 (e.toLinearEquiv.symm x) fun y ↦ by simpa [hf] using hx (e.toLinearEquiv y))⟩⟩,
     (isNovikovSuper_iff ℬ).mpr
      ⟨(isLeftSymmSuper_iff ℬ).mpr ⟨hhomB, fun i j x y hx hy z ↦ by
        simpa only [LinearMap.mulAssociator_apply, hm, LinearEquiv.symm_apply_apply, map_sub,
          map_units_smul_ind] using congrArg e.toLinearEquiv
            (hLS' i j _ _ (e.symm_map_mem_grading hx) (e.symm_map_mem_grading hy)
              (e.toLinearEquiv.symm z))⟩,
       (isRSuper_iff ℬ).mpr ⟨hhomB, fun i j x y hx hy z ↦ by
        simpa only [hm, LinearEquiv.symm_apply_apply, map_units_smul_ind] using
          congrArg e.toLinearEquiv (((isRSuper_iff 𝒜).mp hR).2 i j _ _ (e.symm_map_mem_grading hx)
            (e.symm_map_mem_grading hy) (e.toLinearEquiv.symm z))⟩⟩,
     (isLeftMulSkew_iff ℬ).mpr fun i j x y hx hy z ↦ by
      rw [hm, hf, hf, LinearEquiv.symm_apply_apply, hm, LinearEquiv.symm_apply_apply]
      exact (isLeftMulSkew_iff 𝒜).mp hSkew i j _ _ (e.symm_map_mem_grading hx)
        (e.symm_map_mem_grading hy) (e.toLinearEquiv.symm z)⟩

private lemma isNilpotentSuper_of_iso {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {𝒜 : ZMod 2 → Submodule K A} {ℬ : ZMod 2 → Submodule K B}
    {formA : LinearMap.BilinForm K A} {formB : LinearMap.BilinForm K B}
    {mulA : A →ₗ[K] A →ₗ[K] A} {mulB : B →ₗ[K] B →ₗ[K] B}
    (e : PseudoEuclideanIso 𝒜 ℬ mulA mulB formA formB) (hNil : IsNilpotentSuper mulA) :
    IsNilpotentSuper mulB := by
  have hmap : ∀ n : ℕ, 1 ≤ n → (nilpotentSeries mulA n).map e.toLinearEquiv.toLinearMap =
      nilpotentSeries mulB n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases n with _ | _ | k
      · omega
      · simp [nilpotentSeries_one, Submodule.map_top,
          LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective]
      · rw [nilpotentSeries_add_two, nilpotentSeries_add_two, Submodule.map_iSup]
        refine iSup_congr fun i ↦ ?_
        rw [← ih (i.1 + 1) (by omega) (by omega), ← ih (k + 1 - i.1) (by omega) (by omega)]
        refine le_antisymm ?_ ?_
        · rw [Submodule.map_le_iff_le_comap, mulSubmodule_le_iff]
          intro x hx y hy
          rw [Submodule.mem_comap, LinearEquiv.coe_coe, e.map_mul]
          exact mul_mem_mulSubmodule ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        · rw [mulSubmodule_le_iff]
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          exact ⟨mulA x y, mul_mem_mulSubmodule hx hy, e.map_mul x y⟩
  rcases isNilpotentSuper_iff.mp hNil with ⟨n, hn, hbot⟩
  refine isNilpotentSuper_iff.mpr ⟨n, hn, ?_⟩
  rw [← hmap n hn, hbot, Submodule.map_bot]

/-! ### Subalgebra and quotient superspace constructions, and Proposition `\ref{reduit}` -/

section QuotientConstruction

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Restricted multiplication on a submodule `S` closed under `mul`. -/
def subMul (mul : A →ₗ[K] A →ₗ[K] A) (S : Submodule K A)
    (hS : ∀ x ∈ S, ∀ y ∈ S, mul x y ∈ S) : ↥S →ₗ[K] ↥S →ₗ[K] ↥S :=
  LinearMap.mk₂ K (fun x y ↦ ⟨mul x.1 y.1, hS x.1 x.2 y.1 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

@[simp] theorem coe_subMul (mul : A →ₗ[K] A →ₗ[K] A) (S : Submodule K A)
    (hS : ∀ x ∈ S, ∀ y ∈ S, mul x y ∈ S) (x y : ↥S) :
    (subMul mul S hS x y : A) = mul x.1 y.1 := by rfl

/-- Canonical `ZMod 2`-grading on the quotient `A ⧸ J` of a superspace `(A, 𝒜)` by a submodule
`J`: `(A ⧸ J)_i = π(𝒜_i)`. -/
def quotientGrading (𝒜 : ZMod 2 → Submodule K A) (J : Submodule K A) (i : ZMod 2) :
    Submodule K (A ⧸ J) :=
  (𝒜 i).map J.mkQ

theorem quotientGrading_def (𝒜 : ZMod 2 → Submodule K A) (J : Submodule K A) (i : ZMod 2) :
    quotientGrading 𝒜 J i = (𝒜 i).map J.mkQ := by rfl

@[simp] theorem mem_quotientGrading_iff {𝒜 : ZMod 2 → Submodule K A} {J : Submodule K A}
    {i : ZMod 2} {x : A ⧸ J} :
    x ∈ quotientGrading 𝒜 J i ↔ ∃ a ∈ 𝒜 i, J.mkQ a = x :=
  Submodule.mem_map

/-- Projection `J.mkQ` sends `𝒜 i` into `quotientGrading 𝒜 J i`. -/
theorem mkQ_mem_quotientGrading {𝒜 : ZMod 2 → Submodule K A} {J : Submodule K A} {i : ZMod 2}
    {a : A} (ha : a ∈ 𝒜 i) : J.mkQ a ∈ quotientGrading 𝒜 J i :=
  ⟨a, ha, rfl⟩

/-- Computable internal `ZMod 2`-decomposition on `A ⧸ J` along `quotientGrading 𝒜 J` when `J` is a
graded submodule of `(A, 𝒜)`. -/
@[instance_reducible]
def decompositionQuotientGrading (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    {J : Submodule K A} (hJ : IsGradedSubmodule 𝒜 J) :
    DirectSum.Decomposition (quotientGrading 𝒜 J) :=
  let pr (i : ZMod 2) : (A ⧸ J) →ₗ[K] ↥(quotientGrading 𝒜 J i) :=
    J.liftQ
      ((J.mkQ.comp (proj 𝒜 i)).codRestrict (quotientGrading 𝒜 J i)
        fun a ↦ mkQ_mem_quotientGrading (proj_mem 𝒜 i a))
      (fun x hx ↦ by
        rw [LinearMap.mem_ker]; apply Subtype.ext
        change J.mkQ (proj 𝒜 i x) = 0
        exact (Submodule.Quotient.mk_eq_zero J).mpr (hJ i x hx))
  DirectSum.Decomposition.ofLinearMap (quotientGrading 𝒜 J)
    ((DirectSum.lof K (ZMod 2) (fun i ↦ ↥(quotientGrading 𝒜 J i)) 0).comp (pr 0) +
      (DirectSum.lof K (ZMod 2) (fun i ↦ ↥(quotientGrading 𝒜 J i)) 1).comp (pr 1))
    (Submodule.linearMap_qext J (LinearMap.ext fun a ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, pr]
      change J.mkQ (proj 𝒜 0 a) + J.mkQ (proj 𝒜 1 a) = J.mkQ a
      rw [← map_add, proj_zero_add_proj_one]))
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ by
      rcases mem_quotientGrading_iff.mp y.2 with ⟨a, ha, hya⟩
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hsame : pr i y.1 = y := Subtype.ext <| by
        rw [← hya]; change J.mkQ (proj 𝒜 i a) = J.mkQ a; rw [proj_of_mem_same 𝒜 ha]
      have hne : ∀ {j : ZMod 2}, i ≠ j → pr j y.1 = 0 := fun {j} hij ↦ Subtype.ext <| by
        rw [← hya]; change J.mkQ (proj 𝒜 j a) = 0; rw [proj_of_mem_ne 𝒜 ha hij, map_zero]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [hsame, hne (by decide), map_zero, add_zero]
      · rw [hne (by decide), hsame, map_zero, zero_add])

/-- Quotient projection commutes with the homogeneous projections of `quotientGrading 𝒜 J`. -/
@[simp] theorem proj_quotientGrading_mk (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    (J : Submodule K A) [DirectSum.Decomposition (quotientGrading 𝒜 J)] (i : ZMod 2) (a : A) :
    proj (quotientGrading 𝒜 J) i (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (proj 𝒜 i a) := by
  change proj (quotientGrading 𝒜 J) i (J.mkQ a) = J.mkQ (proj 𝒜 i a)
  conv_lhs => rw [← proj_zero_add_proj_one 𝒜 a, map_add]
  rw [map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same _ (mkQ_mem_quotientGrading (proj_mem 𝒜 0 a)),
      proj_of_mem_ne _ (mkQ_mem_quotientGrading (proj_mem 𝒜 1 a)) (by decide), add_zero]
  · rw [proj_of_mem_ne _ (mkQ_mem_quotientGrading (proj_mem 𝒜 0 a)) (by decide),
      proj_of_mem_same _ (mkQ_mem_quotientGrading (proj_mem 𝒜 1 a)), zero_add]

/-- Canonical quotient product `π(u) •_𝒬 π(v) = π(u • v)` modulo a two-sided ideal `J`. -/
def quotientMul (mul : A →ₗ[K] A →ₗ[K] A) (J : Submodule K A) (hJ : IsTwoSidedIdeal mul J) :
    (A ⧸ J) →ₗ[K] (A ⧸ J) →ₗ[K] (A ⧸ J) :=
  let liftR : A →ₗ[K] (A ⧸ J) →ₗ[K] (A ⧸ J) :=
    { toFun := fun u ↦ J.liftQ (J.mkQ.comp (mul u)) fun v hv ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        exact (Submodule.Quotient.mk_eq_zero J).mpr ((isTwoSidedIdeal_iff.mp hJ).1 u v hv)
      map_add' := fun _ _ ↦ Submodule.linearMap_qext J (LinearMap.ext fun _ ↦ by simp)
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext J (LinearMap.ext fun _ ↦ by simp) }
  J.liftQ liftR fun u hu ↦ by
    rw [LinearMap.mem_ker]
    exact Submodule.linearMap_qext J (LinearMap.ext fun v ↦
      (Submodule.Quotient.mk_eq_zero J).mpr ((isTwoSidedIdeal_iff.mp hJ).2 u hu v))

@[simp] theorem quotientMul_mk (mul : A →ₗ[K] A →ₗ[K] A) (J : Submodule K A)
    (hJ : IsTwoSidedIdeal mul J) (u v : A) :
    quotientMul mul J hJ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mul u v) := by rfl

theorem quotientMul_mkQ (mul : A →ₗ[K] A →ₗ[K] A) (J : Submodule K A)
    (hJ : IsTwoSidedIdeal mul J) (u v : A) :
    quotientMul mul J hJ (J.mkQ u) (J.mkQ v) = J.mkQ (mul u v) := by rfl

/-- Canonical quotient bilinear form `⟨π(u), π(v)⟩_𝒬 = ⟨u, v⟩` modulo a submodule `J` in the
radical of `B`. -/
def quotientForm (B : LinearMap.BilinForm K A) (J : Submodule K A)
    (hL : ∀ x ∈ J, ∀ y : A, B x y = 0) (hR : ∀ x : A, ∀ y ∈ J, B x y = 0) :
    LinearMap.BilinForm K (A ⧸ J) :=
  let liftR : A →ₗ[K] (A ⧸ J) →ₗ[K] K :=
    { toFun := fun u ↦ J.liftQ (B u) fun v hv ↦ hR u v hv
      map_add' := fun u₁ u₂ ↦ Submodule.linearMap_qext J (LinearMap.ext fun v ↦ by
        change B (u₁ + u₂) v = B u₁ v + B u₂ v; simp)
      map_smul' := fun r u ↦ Submodule.linearMap_qext J (LinearMap.ext fun v ↦ by
        change B (r • u) v = r * B u v; simp) }
  J.liftQ liftR fun u hu ↦ by
    rw [LinearMap.mem_ker]
    exact Submodule.linearMap_qext J (LinearMap.ext fun v ↦ hL u hu v)

@[simp] theorem quotientForm_mk (B : LinearMap.BilinForm K A) (J : Submodule K A)
    (hL : ∀ x ∈ J, ∀ y : A, B x y = 0) (hR : ∀ x : A, ∀ y ∈ J, B x y = 0) (u v : A) :
    quotientForm B J hL hR (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = B u v := by rfl

theorem quotientForm_mkQ (B : LinearMap.BilinForm K A) (J : Submodule K A)
    (hL : ∀ x ∈ J, ∀ y : A, B x y = 0) (hR : ∀ x : A, ∀ y ∈ J, B x y = 0) (u v : A) :
    quotientForm B J hL hR (J.mkQ u) (J.mkQ v) = B u v := by rfl

/-- Proposition `\ref{reduit}`(i) (repaired, L2564): for a nonzero homogeneous
`e ∈ (A • A) ∩ (A • A)⊥` in a pseudo-Euclidean Novikov superalgebra, `I = K e` is a totally
isotropic (`I ≤ I⊥`) graded two-sided ideal of `(A, •)`, and `I⊥` is a graded two-sided ideal of
`(A, •)`. -/
theorem prop_reduit_part_i [CharZero K] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p p_e : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) {e : A} (he_hom : e ∈ 𝒜 p_e)
    (he_mem : e ∈ prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul)) :
    let I := Submodule.span K ({e} : Set A)
    I ≤ B.orthogonal I ∧ IsGradedSubmodule 𝒜 I ∧ IsTwoSidedIdeal mul I ∧
      IsGradedSubmodule 𝒜 (B.orthogonal I) ∧ IsTwoSidedIdeal mul (B.orthogonal I) := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp hNov).1).1
  have hSk := (isLeftMulSkew_iff 𝒜).mp hSkew
  have heL : ∀ u : A, mul e u = 0 := fun u ↦ hPN.derived_and_prod_properties.1 e he_mem.1 u
  have heR : ∀ u : A, mul u e = 0 := by
    have hNr : e ∈ B.orthogonal (prodSubmodule mul) := he_mem.2
    rwa [orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew,
      mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom] at hNr
  have hgrI : IsGradedSubmodule 𝒜 (Submodule.span K ({e} : Set A)) :=
    isGradedSubmodule_span_singleton he_hom
  have hmul_mem_IO : ∀ u v : A, mul u v ∈ B.orthogonal (Submodule.span K ({e} : Set A)) := by
    intro u v
    rw [mem_orthogonal_iff_right_of_isGraded hH hS hgrI]
    intro a ha
    rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rw [map_smul, ← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
    simp only [map_add, LinearMap.add_apply]
    have hc : ∀ i j : ZMod 2, B (mul (proj 𝒜 i u) (proj 𝒜 j v)) e = 0 := fun i j ↦ by
      rw [hSk i j _ _ (proj_mem 𝒜 i u) (proj_mem 𝒜 j v) e, heR, map_zero, smul_zero, neg_zero]
    simp [hc]
  refine ⟨fun x hx ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun y hy ↦ ?_,
    hgrI, isTwoSidedIdeal_iff.mpr ⟨fun u x hx ↦ ?_, fun x hx u ↦ ?_⟩,
    isGradedSubmodule_orthogonal hH hS hgrI,
    isTwoSidedIdeal_iff.mpr ⟨fun u v _ ↦ hmul_mem_IO u v, fun v _ u ↦ hmul_mem_IO v u⟩⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c₂, rfl⟩
    simp [he_mem.2 e he_mem.1]
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [map_smul, heR, smul_zero]; exact zero_mem _
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [map_smul, LinearMap.smul_apply, heL, smul_zero]; exact zero_mem _

/-- Proposition `\ref{reduit}`(ii) (L2565): for a nonzero homogeneous `e ∈ (A • A) ∩ (A • A)⊥`
in a finite-dimensional pseudo-Euclidean Novikov superalgebra of parity `p`, the quotient
`𝒬 = I⊥ ⧸ (I ∩ I⊥)` equipped with `quotientGrading`, `quotientMul`, and `quotientForm` is a
pseudo-Euclidean Novikov superalgebra of parity `p` satisfying `finrank K 𝒬 + 2 = finrank K A`. -/
theorem prop_reduit_part_ii [FiniteDimensional K A] [CharZero K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p p_e : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) {e : A}
    (he_ne : e ≠ 0) (he_hom : e ∈ 𝒜 p_e)
    (he_mem : e ∈ prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul)) :
    let I := Submodule.span K ({e} : Set A)
    let Iperp := B.orthogonal I
    let hpart := prop_reduit_part_i hPN he_hom he_mem
    let J := I.comap Iperp.subtype
    let mulSub := subMul mul Iperp (fun x _ y hy ↦ (isTwoSidedIdeal_iff.mp hpart.2.2.2.2).1 x y hy)
    let hJ_ideal : IsTwoSidedIdeal mulSub J :=
      isTwoSidedIdeal_iff.mpr
        ⟨fun u x hx ↦ by
          change (mulSub u x : A) ∈ I
          rw [coe_subMul]; exact (isTwoSidedIdeal_iff.mp hpart.2.2.1).1 u.1 x.1 hx,
         fun x hx u ↦ by
          change (mulSub x u : A) ∈ I
          rw [coe_subMul]; exact (isTwoSidedIdeal_iff.mp hpart.2.2.1).2 x.1 hx u.1⟩
    let hBL : ∀ x ∈ J, ∀ y : ↥Iperp, B.restrict Iperp x y = 0 := fun x hx y ↦ y.2 x.1 hx
    let hBR : ∀ x : ↥Iperp, ∀ y ∈ J, B.restrict Iperp x y = 0 := fun x y hy ↦
      (mem_orthogonal_iff_right_of_isGraded
        (isPseudoEuclideanSuperspace_iff.mp ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).1).1
        (isPseudoEuclideanSuperspace_iff.mp ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).1).2.1
        hpart.2.1).mp x.2 y.1 hy
    let _ := decompositionSubGrading 𝒜 hpart.2.2.2.1
    let hgrJ : IsGradedSubmodule (subGrading 𝒜 Iperp) J := fun i x hx ↦ by
      change (proj (subGrading 𝒜 Iperp) i x : A) ∈ I
      rw [coe_proj_subGrading 𝒜 i x]
      exact hpart.2.1 i x.1 hx
    let _ := decompositionQuotientGrading (subGrading 𝒜 Iperp) hgrJ
    IsPseudoEuclideanNovikovSuper (quotientGrading (subGrading 𝒜 Iperp) J) p
      (quotientForm (B.restrict Iperp) J hBL hBR) (quotientMul mulSub J hJ_ideal) ∧
      Module.finrank K (↥Iperp ⧸ J) + 2 = Module.finrank K A := by
  intro I Iperp hpart J mulSub hJ_ideal hBL hBR _ hgrJ _
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  obtain ⟨hLS, hR⟩ := (isNovikovSuper_iff 𝒜).mp hNov
  obtain ⟨hhom, hLS'⟩ := (isLeftSymmSuper_iff 𝒜).mp hLS
  have hQ_H : IsHomogeneousForm (quotientGrading (subGrading 𝒜 Iperp) J) p
      (quotientForm (B.restrict Iperp) J hBL hBR) :=
    isHomogeneousForm_iff.mpr <| by
      rintro i j _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hij
      rw [quotientForm_mkQ]; exact (isHomogeneousForm_iff.mp hH) i j u.1 v.1 hu hv hij
  have hQ_S : IsSuperSymmForm (quotientGrading (subGrading 𝒜 Iperp) J)
      (quotientForm (B.restrict Iperp) J hBL hBR) :=
    isSuperSymmForm_iff.mpr <| by
      rintro i j _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      rw [quotientForm_mkQ, quotientForm_mkQ]
      exact (isSuperSymmForm_iff.mp hS) i j u.1 v.1 hu hv
  have hQ_nd : (quotientForm (B.restrict Iperp) J hBL hBR).Nondegenerate := by
    rw [nondegenerate_iff_separatingLeft hQ_H hQ_S]
    intro q hq
    rcases Submodule.Quotient.mk_surjective J q with ⟨u, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    have huOO : u.1 ∈ B.orthogonal (B.orthogonal I) :=
      (mem_orthogonal_iff_right_of_isGraded hH hS hpart.2.2.2.1).mpr fun v hv ↦ by
        have h := hq (J.mkQ ⟨v, hv⟩); rwa [← Submodule.mkQ_apply, quotientForm_mkQ] at h
    rwa [orthogonal_orthogonal_eq_self hPE hpart.2.1] at huOO
  have hQ_hom : IsHomogeneousBilinearMap (quotientGrading (subGrading 𝒜 Iperp) J) 0
      (quotientMul mulSub J hJ_ideal) := by
    rintro i j _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [quotientMul_mkQ]; exact mkQ_mem_quotientGrading (hhom hu hv)
  have hQ_LS : IsLeftSymmSuper (quotientGrading (subGrading 𝒜 Iperp) J)
      (quotientMul mulSub J hJ_ideal) := by
    refine (isLeftSymmSuper_iff _).mpr ⟨hQ_hom, ?_⟩
    rintro i j _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ w
    rcases Submodule.Quotient.mk_surjective J w with ⟨z, rfl⟩
    rw [← Submodule.mkQ_apply]
    simp only [LinearMap.mulAssociator_apply, quotientMul_mkQ, ← map_sub, ← map_units_smul_ind]
    congr 1; apply Subtype.ext
    have hc := map_units_smul_ind Iperp.subtype (koszulSign i j)
      (mulSub (mulSub v u) z - mulSub v (mulSub u z))
    simpa only [Submodule.coe_subtype, Submodule.coe_sub, mulSub, coe_subMul,
      LinearMap.mulAssociator_apply] using (hLS' i j u.1 v.1 hu hv z.1).trans hc.symm
  have hQ_R : IsRSuper (quotientGrading (subGrading 𝒜 Iperp) J)
      (quotientMul mulSub J hJ_ideal) := by
    refine (isRSuper_iff _).mpr ⟨hQ_hom, ?_⟩
    rintro i j _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ w
    rcases Submodule.Quotient.mk_surjective J w with ⟨z, rfl⟩
    rw [← Submodule.mkQ_apply]
    simp only [quotientMul_mkQ, ← map_units_smul_ind J.mkQ]
    congr 1; apply Subtype.ext
    have hc := map_units_smul_ind Iperp.subtype (koszulSign i j) (mulSub (mulSub z v) u)
    simpa only [Submodule.coe_subtype, mulSub, coe_subMul] using
      (((isRSuper_iff 𝒜).mp hR).2 i j u.1 v.1 hu hv z.1).trans hc.symm
  have hQ_Sk : IsLeftMulSkew (quotientGrading (subGrading 𝒜 Iperp) J)
      (quotientForm (B.restrict Iperp) J hBL hBR) (quotientMul mulSub J hJ_ideal) :=
    (isLeftMulSkew_iff _).mpr <| by
      rintro i j _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ w
      rcases Submodule.Quotient.mk_surjective J w with ⟨z, rfl⟩
      rw [← Submodule.mkQ_apply, quotientMul_mkQ, quotientMul_mkQ, quotientForm_mkQ,
        quotientForm_mkQ]
      exact (isLeftMulSkew_iff 𝒜).mp hSkew i j u.1 v.1 hu hv z.1
  refine ⟨(isPseudoEuclideanNovikovSuper_iff _).mpr
    ⟨isPseudoEuclideanSuperspace_iff.mpr ⟨hQ_H, hQ_S, hQ_nd⟩,
      (isNovikovSuper_iff _).mpr ⟨hQ_LS, hQ_R⟩, hQ_Sk⟩, ?_⟩
  have hfinI : Module.finrank K I = 1 := finrank_span_singleton he_ne
  have hfin_add : Module.finrank K I + Module.finrank K Iperp = Module.finrank K A :=
    finrank_add_orthogonal_ind hPE hpart.2.1
  have hfinJ : Module.finrank K J = 1 := by
    have hrange : LinearMap.range (Iperp.subtype.comp J.subtype) = I := by
      ext x; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨⟨x, hpart.1 hx⟩, hx⟩, rfl⟩⟩
    have hfr := LinearEquiv.finrank_eq (LinearEquiv.ofInjective (Iperp.subtype.comp J.subtype)
      (Iperp.injective_subtype.comp J.injective_subtype))
    rwa [hrange, hfinI] at hfr
  have hquot := Submodule.finrank_quotient_add_finrank J
  omega

end QuotientConstruction

/-! ### Private hyperbolic splitting engine for double-extension extraction -/

section HyperbolicSplit

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

private lemma exists_dual_isotropic [CharZero K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p p_e : ZMod 2} {B : LinearMap.BilinForm K A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 p B) {e : A} (he_ne : e ≠ 0) (he_hom : e ∈ 𝒜 p_e)
    (hBee : B e e = 0) :
    ∃ d ∈ 𝒜 (p_e + p), B e d = 1 ∧ B d d = 0 := by
  obtain ⟨hH, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hy : ∃ y : A, B e y ≠ 0 := by
    by_contra! h; exact he_ne (hnd.1 e h)
  obtain ⟨y, hy_ne⟩ := hy
  rw [hH.apply_right_eq_proj he_hom y] at hy_ne
  set y' := proj 𝒜 (p_e + p) y
  have hy'_mem : y' ∈ 𝒜 (p_e + p) := proj_mem 𝒜 (p_e + p) y
  set d₀ : A := (B e y')⁻¹ • y'
  have hd₀_mem : d₀ ∈ 𝒜 (p_e + p) := Submodule.smul_mem _ _ hy'_mem
  have hBed₀ : B e d₀ = 1 := by
    simp only [d₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hy_ne]
  rcases eq_zero_or_eq_one p with rfl | rfl
  · rcases eq_zero_or_eq_one p_e with rfl | rfl
    · refine ⟨d₀ - ((2 : K)⁻¹ * B d₀ d₀) • e,
        sub_mem hd₀_mem (Submodule.smul_mem _ _ (by simpa using he_hom)), ?_, ?_⟩
      · simp [hBed₀, hBee]
      · have hBd₀e : B d₀ e = 1 := by
          have hs := (isSuperSymmForm_iff.mp hS) 0 0 e d₀ he_hom (by simpa using hd₀_mem)
          simpa [hBed₀] using hs
        have h2 : (2 : K) ≠ 0 := two_ne_zero
        simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hBd₀e, hBed₀, hBee, mul_one, mul_zero, sub_zero]
        field_simp [h2]; ring
    · refine ⟨d₀, hd₀_mem, hBed₀, eq_zero_of_eq_neg_ind ?_⟩
      simpa using (isSuperSymmForm_iff.mp hS) 1 1 d₀ d₀ (by simpa using hd₀_mem)
        (by simpa using hd₀_mem)
  · refine ⟨d₀, hd₀_mem, hBed₀, (isHomogeneousForm_iff.mp hH) (p_e + 1) (p_e + 1) d₀ d₀
      hd₀_mem hd₀_mem ?_⟩
    rcases eq_zero_or_eq_one p_e with rfl | rfl <;> decide

private lemma isAlmostSemiDirectContext_of_doubleExt_pn [CharZero K] {B : Type*}
    [AddCommGroup B] [Module K B] {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {p p_d p_e : ZMod 2} {formB : LinearMap.BilinForm K B} {mulB : B →ₗ[K] B →ₗ[K] B}
    {μ : LinearMap.BilinForm K B} {Dtilde ξtilde : (B × K) →ₗ[K] (B × K)} {b₀tilde : B × K}
    (hPN : IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ p_d p_e) p
      (doubleExtForm formB p_d p_e)
      (almostSemiDirectMul (centralExtMul mulB μ) Dtilde ξtilde b₀tilde 0))
    (hD : TauCeti.LinearMap.IsHomogeneous Dtilde (centralExtGrading ℬ p_e)
      (centralExtGrading ℬ p_e) p_d)
    (hξ : TauCeti.LinearMap.IsHomogeneous ξtilde (centralExtGrading ℬ p_e)
      (centralExtGrading ℬ p_e) p_d)
    (hb₀ : b₀tilde ∈ centralExtGrading ℬ p_e 0) :
    IsAlmostSemiDirectContext (centralExtGrading ℬ p_e) p_d (centralExtMul mulB μ)
      Dtilde ξtilde b₀tilde 0 := by
  let _ := decompositionCentralExtGrading ℬ p_e
  let _ := decompositionDoubleExtGrading ℬ p_d p_e
  have ⟨hL, hLs⟩ := doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN
  rw [doubleExtGrading_def] at hL hLs
  have hhom_ext := ((isLeftLeibnizSuper_iff _).mp hL).1
  have hhom_c : IsHomogeneousBilinearMap (centralExtGrading ℬ p_e) 0 (centralExtMul mulB μ) := by
    intro i j x y hx hy
    have h := hhom_ext (i := i) (j := j) (x := (0, x)) (y := (0, y))
      (mem_almostSemiDirectGrading_iff.mpr ⟨fun _ ↦ rfl, hx⟩)
      (mem_almostSemiDirectGrading_iff.mpr ⟨fun _ ↦ rfl, hy⟩)
    simpa using (mem_almostSemiDirectGrading_iff.mp h).2
  have hLc : IsLeftLeibnizSuper (centralExtGrading ℬ p_e) (centralExtMul mulB μ) :=
    (isLeftLeibnizSuper_iff _).mpr ⟨hhom_c, fun i j x y hx hy z ↦ by
      have h := ((isLeftLeibnizSuper_iff _).mp hL).2 i j (0, x) (0, y)
        (mem_almostSemiDirectGrading_iff.mpr ⟨fun _ ↦ rfl, hx⟩)
        (mem_almostSemiDirectGrading_iff.mpr ⟨fun _ ↦ rfl, hy⟩) (0, z)
      simpa using congrArg Prod.snd h⟩
  have hLsc : IsLSuper (centralExtGrading ℬ p_e) (centralExtMul mulB μ) :=
    (isLSuper_iff _).mpr ⟨hhom_c, fun i j x y hx hy z ↦ by
      have h := ((isLSuper_iff _).mp hLs).2 i j (0, x) (0, y)
        (mem_almostSemiDirectGrading_iff.mpr ⟨fun _ ↦ rfl, hx⟩)
        (mem_almostSemiDirectGrading_iff.mpr ⟨fun _ ↦ rfl, hy⟩) (0, z)
      simpa using congrArg Prod.snd h⟩
  exact (almostSemiDirect_isLeftLeibniz_and_isL_iff hLc hLsc hD hξ hb₀ (fun _ ↦ rfl)).mp ⟨hL, hLs⟩

private structure HyperbolicSplit (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    (p p_e : ZMod 2) (B : LinearMap.BilinForm K A) (mul : A →ₗ[K] A →ₗ[K] A) (e : A) where
  d : A
  hd_mem : d ∈ 𝒜 (p_e + p)
  𝔅 : Submodule K A
  hgr𝔅 : IsGradedSubmodule 𝒜 𝔅
  hfin : Module.finrank K 𝔅 + 2 = Module.finrank K A
  mulB : ↥𝔅 →ₗ[K] ↥𝔅 →ₗ[K] ↥𝔅
  hPN_B : let _ := decompositionSubGrading 𝒜 hgr𝔅
    IsPseudoEuclideanNovikovSuper (subGrading 𝒜 𝔅) p (B.restrict 𝔅) mulB
  D : ↥𝔅 →ₗ[K] ↥𝔅
  hD_skew : IsSuperSkewEnd (subGrading 𝒜 𝔅) (B.restrict 𝔅) (p_e + p) D
  ξ : ↥𝔅 →ₗ[K] ↥𝔅
  hξ_hom : TauCeti.LinearMap.IsHomogeneous ξ (subGrading 𝒜 𝔅) (subGrading 𝒜 𝔅) (p_e + p)
  b₀ : ↥𝔅
  hb₀_mem : b₀ ∈ subGrading 𝒜 𝔅 0
  lam : K
  equiv : A ≃ₗ[K] K × ↥𝔅 × K
  map_mem_grading : ∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i →
    equiv x ∈ doubleExtGrading (subGrading 𝒜 𝔅) (p_e + p) p_e i
  symm_map_mem_grading : ∀ ⦃i : ZMod 2⦄ ⦃y : K × ↥𝔅 × K⦄,
    y ∈ doubleExtGrading (subGrading 𝒜 𝔅) (p_e + p) p_e i → equiv.symm y ∈ 𝒜 i
  map_form : ∀ x y : A,
    doubleExtForm (B.restrict 𝔅) (p_e + p) p_e (equiv x) (equiv y) = B x y
  map_mul_fst : ∀ x y : A, (equiv (mul x y)).1 = 0
  map_mul_mid : ∀ x y : A,
    (equiv (mul x y)).2.1 =
      ((equiv x).1 * (equiv y).1) • b₀ + (equiv x).1 • D (equiv y).2.1 +
        (equiv y).1 • ξ (equiv x).2.1 + mulB (equiv x).2.1 (equiv y).2.1
  map_mul_snd : ∀ x y : A,
    let _ := decompositionSubGrading 𝒜 hgr𝔅
    (equiv (mul x y)).2.2 =
      (equiv x).1 * (equiv y).1 * lam +
        (equiv x).1 * (-(koszulSign (p_e + p) p • B.restrict 𝔅 b₀ (equiv y).2.1)) +
        (equiv y).1 * B (mul (equiv x).2.1.1 d) d +
        doubleExtCentralForm (subGrading 𝒜 𝔅) (p_e + p) (B.restrict 𝔅) ξ
          (equiv x).2.1 (equiv y).2.1
  hlam_zero : (p_e + p = 0 ∨ p = 0) → lam = 0
  hfd_zero : p_e + p = 0 → ∀ u : ↥𝔅, B (mul u.1 d) d = 0
  exists_c₀ : p_e + p = 1 → ∃ c₀ ∈ subGrading 𝒜 𝔅 0,
    ∀ u : ↥𝔅, B (mul u.1 d) d = B.restrict 𝔅 c₀ u

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;> decide

private lemma isHomogeneous_centralExt_map {B : Type*} [AddCommGroup B] [Module K B]
    {ℬ : ZMod 2 → Submodule K B} {p p_d : ZMod 2} (p_e : ZMod 2) {formB : LinearMap.BilinForm K B}
    (hH : IsHomogeneousForm ℬ p formB) (hsum : p_d + p_e = p)
    (f : (B × K) →ₗ[K] (B × K)) {g : B →ₗ[K] B} {s : K} {v : B}
    (hg : TauCeti.LinearMap.IsHomogeneous g ℬ ℬ p_d) (hv : v ∈ ℬ 0)
    (hf : ∀ x : B × K, f x = (g x.1, s * formB v x.1)) :
    TauCeti.LinearMap.IsHomogeneous f (centralExtGrading ℬ p_e) (centralExtGrading ℬ p_e) p_d := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx
  have hx1 := (mem_centralExtGrading_iff.mp hx).1
  rw [hf]
  refine mem_centralExtGrading_iff.mpr ⟨hg.map_mem hx1, fun hne ↦ ?_⟩
  have h0i : 0 + i ≠ p := fun h ↦ hne <| by
    rw [zero_add] at h
    rw [h, ← hsum, add_comm p_d p_e, add_assoc, zmod2_add_self, add_zero]
  rw [(isHomogeneousForm_iff.mp hH) 0 i v x.1 hv hx1 h0i, mul_zero]

private noncomputable def buildHyperbolicSplit [FiniteDimensional K A] [CharZero K]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {p p_e : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) {e : A} (he_ne : e ≠ 0) (he_hom : e ∈ 𝒜 p_e)
    (heL : ∀ x : A, mul e x = 0) (heR : ∀ x : A, mul x e = 0) (hBee : B e e = 0) :
    HyperbolicSplit 𝒜 p p_e B mul e := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  obtain ⟨hH, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hH' := isHomogeneousForm_iff.mp hH
  have hS' := isSuperSymmForm_iff.mp hS
  have hhom := ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp hNov).1).1
  have hSk := (isLeftMulSkew_iff 𝒜).mp hSkew
  have ⟨_, hLs_A⟩ := doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN
  have hmul0_A := hPN.eq_kly0.1
  set p_d : ZMod 2 := p_e + p
  have hpd_pe : p_d + p_e = p := by rw [add_right_comm, zmod2_add_self, zero_add]
  have hpd_p : p_d + p = p_e := by rw [add_assoc, zmod2_add_self, add_zero]
  have hne_pd : ∀ {i : ZMod 2}, p_d ≠ i → p_e + i ≠ p := fun h heq ↦
    h (by dsimp only [p_d]; rw [← heq, ← add_assoc, zmod2_add_self, zero_add])
  have hne_pe : ∀ {i : ZMod 2}, p_e ≠ i → i + p_d ≠ p := fun h heq ↦
    h (by rw [← hpd_p, ← heq, add_left_comm, zmod2_add_self, add_zero])
  let hd_ex := exists_dual_isotropic hPE he_ne he_hom hBee
  let d : A := hd_ex.choose
  have hd_mem : d ∈ 𝒜 p_d := hd_ex.choose_spec.1
  have hBed : B e d = 1 := hd_ex.choose_spec.2.1
  have hBdd : B d d = 0 := hd_ex.choose_spec.2.2
  have hBde : B d e = koszulSign p_d p_e • (1 : K) := by
    rw [hS' p_e p_d e d he_hom hd_mem, hBed, koszulSign_comm]
  have hBdx : ∀ x : A, B d x = koszulSign p_d p_e • B x d := fun x ↦ by
    rw [hH.apply_right_eq_proj hd_mem x, hH.apply_left_eq_proj x hd_mem, hpd_p,
      hS' p_e p_d _ d (proj_mem 𝒜 p_e x) hd_mem, koszulSign_comm]
  set H : Submodule K A := Submodule.span K ({d, e} : Set A)
  have hdH : d ∈ H := Submodule.subset_span (Set.mem_insert d {e})
  have heH : e ∈ H := Submodule.subset_span (Set.mem_insert_of_mem d rfl)
  have hgrH : IsGradedSubmodule 𝒜 H := by
    intro i x hx
    rcases Submodule.mem_span_pair.mp hx with ⟨a, b, rfl⟩
    rw [map_add, map_smul, map_smul]
    refine add_mem ?_ ?_
    · by_cases h : p_d = i
      · rw [proj_of_mem_same 𝒜 (h ▸ hd_mem)]; exact Submodule.smul_mem _ a hdH
      · rw [proj_of_mem_ne 𝒜 hd_mem h, smul_zero]; exact zero_mem _
    · by_cases h : p_e = i
      · rw [proj_of_mem_same 𝒜 (h ▸ he_hom)]; exact Submodule.smul_mem _ b heH
      · rw [proj_of_mem_ne 𝒜 he_hom h, smul_zero]; exact zero_mem _
  set 𝔅 : Submodule K A := B.orthogonal H
  have hgr𝔅 : IsGradedSubmodule 𝒜 𝔅 := isGradedSubmodule_orthogonal hH hS hgrH
  let _ := decompositionSubGrading 𝒜 hgr𝔅
  have h𝔅_e : ∀ u ∈ 𝔅, B e u = 0 := fun u hu ↦ hu e heH
  have h𝔅_d : ∀ u ∈ 𝔅, B d u = 0 := fun u hu ↦ hu d hdH
  have h𝔅_er : ∀ u ∈ 𝔅, B u e = 0 := fun u hu ↦
    (mem_orthogonal_iff_right_of_isGraded hH hS hgrH).mp hu e heH
  have h𝔅_dr : ∀ u ∈ 𝔅, B u d = 0 := fun u hu ↦
    (mem_orthogonal_iff_right_of_isGraded hH hS hgrH).mp hu d hdH
  have hpair_zero : ∀ {a b : K}, B (a • d + b • e) d = 0 → B (a • d + b • e) e = 0 →
      a = 0 ∧ b = 0 := fun {a b} hd0 he0 ↦ by
    have hb : b = 0 := by simpa [hBdd, hBed] using hd0
    rw [hb, zero_smul, add_zero, map_smul, LinearMap.smul_apply, smul_eq_mul, hBde] at he0
    exact ⟨by rcases Int.units_eq_one_or (koszulSign p_d p_e) with hs | hs <;> simpa [hs] using he0,
      hb⟩
  have hndH : (B.restrict H).Nondegenerate := by
    let _ := decompositionSubGrading 𝒜 hgrH
    have hHH : IsHomogeneousForm (subGrading 𝒜 H) p (B.restrict H) :=
      isHomogeneousForm_iff.mpr fun i j x y hx hy hij ↦ hH' i j x.1 y.1 hx hy hij
    have hSH : IsSuperSymmForm (subGrading 𝒜 H) (B.restrict H) :=
      isSuperSymmForm_iff.mpr fun i j x y hx hy ↦ hS' i j x.1 y.1 hx hy
    rw [nondegenerate_iff_separatingLeft hHH hSH]
    intro x hx
    rcases Submodule.mem_span_pair.mp x.2 with ⟨a, b, hab⟩
    have ⟨ha, hb⟩ := hpair_zero (a := a) (b := b) (by simpa [← hab] using hx ⟨d, hdH⟩)
      (by simpa [← hab] using hx ⟨e, heH⟩)
    apply Subtype.ext; rw [← hab, ha, hb]; simp
  have hcompl : IsCompl H 𝔅 := isCompl_orthogonal_of_nondegenerate_restrict hPE hgrH hndH
  have hfinH : Module.finrank K H = 2 := by
    have hli : LinearIndependent K (![d, e] : Fin 2 → A) := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      rw [Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have ⟨h0, h1⟩ := hpair_zero (a := g 0) (b := g 1)
        (by rw [hg, map_zero, LinearMap.zero_apply]) (by rw [hg, map_zero, LinearMap.zero_apply])
      fin_cases i <;> assumption
    have hsp : H = Submodule.span K (Set.range (![d, e] : Fin 2 → A)) := by
      simp [H, Set.pair_comm]
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hfin𝔅 : Module.finrank K 𝔅 + 2 = Module.finrank K A := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq H 𝔅
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfinH] at h
    omega
  have hPE_𝔅 : IsPseudoEuclideanSuperspace (subGrading 𝒜 𝔅) p (B.restrict 𝔅) := by
    have hH𝔅 : IsHomogeneousForm (subGrading 𝒜 𝔅) p (B.restrict 𝔅) :=
      isHomogeneousForm_iff.mpr fun i j u v hu hv hij ↦ hH' i j u.1 v.1 hu hv hij
    have hS𝔅 : IsSuperSymmForm (subGrading 𝒜 𝔅) (B.restrict 𝔅) :=
      isSuperSymmForm_iff.mpr fun i j u v hu hv ↦ hS' i j u.1 v.1 hu hv
    refine isPseudoEuclideanSuperspace_iff.mpr ⟨hH𝔅, hS𝔅,
      (nondegenerate_iff_separatingLeft hH𝔅 hS𝔅).mpr fun u hu ↦ Subtype.ext <| hnd.1 u.1 fun z ↦ ?_⟩
    rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : z ∈ H ⊔ 𝔅) with
      ⟨h, hh, b, hb, rfl⟩
    rw [map_add, (mem_orthogonal_iff_right_of_isGraded hH hS hgrH).mp u.2 h hh, zero_add]
    exact hu ⟨b, hb⟩
  have hBe_mul : ∀ x y : A, B e (mul x y) = 0 := fun x y ↦ by
    have heO : e ∈ B.orthogonal (prodSubmodule mul) := by
      rw [orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew,
        mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom]
      exact heR
    exact (mem_orthogonal_iff_right_of_isGraded hH hS (isGradedSubmodule_prodSubmodule 𝒜 hhom)).mp
      heO _ (mul_mem_prodSubmodule mul x y)
  have hmid_mem : ∀ x : A, x - B e x • d - B x d • e ∈ 𝔅 := fun x ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro h hh
    rcases Submodule.mem_span_pair.mp hh with ⟨a, b, rfl⟩
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBdd, hBde, hBed, hBee, hBdx x]
    rcases Int.units_eq_one_or (koszulSign p_d p_e) with hs | hs <;> simp [hs] <;> ring
  let Φinv : (K × ↥𝔅 × K) ≃ₗ[K] A :=
    { toFun := fun y ↦ y.1 • d + y.2.1.1 + y.2.2 • e
      invFun := fun x ↦ (B e x, ⟨x - B e x • d - B x d • e, hmid_mem x⟩, B x d)
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_eq_mul,
          smul_add, mul_smul]
      left_inv := fun y ↦ Prod.ext (by simp [hBed, h𝔅_e _ y.2.1.2, hBee])
        (Prod.ext
          (Subtype.ext <| by
            simp [hBed, h𝔅_e _ y.2.1.2, hBee, hBdd, h𝔅_dr _ y.2.1.2]; abel)
          (by simp [hBdd, h𝔅_dr _ y.2.1.2, hBed]))
      right_inv := fun x ↦ by dsimp only; abel }
  let Φ : A ≃ₗ[K] K × ↥𝔅 × K := Φinv.symm
  let projB : A →ₗ[K] ↥𝔅 :=
    (LinearMap.fst K ↥𝔅 K).comp ((LinearMap.snd K K (↥𝔅 × K)).comp Φ.toLinearMap)
  have hprojB_hom : ∀ {i : ZMod 2} {x : A}, x ∈ 𝒜 i → projB x ∈ subGrading 𝒜 𝔅 i := by
    intro i x hx
    change x - B e x • d - B x d • e ∈ 𝒜 i
    refine sub_mem (sub_mem hx ?_) ?_
    · by_cases h : p_d = i
      · rw [← h]; exact Submodule.smul_mem _ _ hd_mem
      · rw [hH' p_e i e x he_hom hx (hne_pd h), zero_smul]; exact zero_mem _
    · by_cases h : p_e = i
      · rw [← h]; exact Submodule.smul_mem _ _ he_hom
      · rw [hH' i p_d x d hx hd_mem (hne_pe h), zero_smul]; exact zero_mem _
  have hprojB_mul_coe : ∀ x y : A, (projB (mul x y) : A) = mul x y - B (mul x y) d • e :=
    fun x y ↦ by change mul x y - B e (mul x y) • d - B (mul x y) d • e = _; simp [hBe_mul]
  let mulB : ↥𝔅 →ₗ[K] ↥𝔅 →ₗ[K] ↥𝔅 :=
    LinearMap.mk₂ K (fun u v ↦ projB (mul u.1 v.1))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hmulB_coe : ∀ u v : ↥𝔅, (mulB u v : A) = mul u.1 v.1 - B (mul u.1 v.1) d • e :=
    fun u v ↦ hprojB_mul_coe u.1 v.1
  have hmulB_hom : IsHomogeneousBilinearMap (subGrading 𝒜 𝔅) 0 mulB := fun _ _ _ _ hu hv ↦ by
    rw [add_zero]; exact hprojB_hom (by simpa using hhom hu hv)
  have hmul_sub : ∀ x : A, ∀ u v : ↥𝔅, mul x (mulB u v).1 = mul x (mul u.1 v.1) := fun x u v ↦ by
    rw [hmulB_coe, map_sub, map_smul, heR, smul_zero, sub_zero]
  have hPN_B : IsPseudoEuclideanNovikovSuper (subGrading 𝒜 𝔅) p (B.restrict 𝔅) mulB := by
    have hL_B : IsLeftLeibnizSuper (subGrading 𝒜 𝔅) mulB :=
      (isLeftLeibnizSuper_iff _).mpr ⟨hmulB_hom, fun i j u v hu hv w ↦ by
        have h1 : mul (mulB u v).1 w.1 = 0 := by
          rw [hmulB_coe, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, heL,
            smul_zero, sub_zero, hmul0_A]
        change projB (mul (mulB u v).1 w.1) =
          projB (mul u.1 (mulB v w).1) - koszulSign i j • projB (mul v.1 (mulB u w).1)
        rw [h1, map_zero, hmul_sub, hmul_sub, ((isLSuper_iff 𝒜).mp hLs_A).2 i j u.1 v.1 hu hv w.1,
          map_units_smul_ind, sub_self]⟩
    have hLs_B : IsLSuper (subGrading 𝒜 𝔅) mulB :=
      (isLSuper_iff _).mpr ⟨hmulB_hom, fun i j u v hu hv w ↦ by
        change projB (mul u.1 (mulB v w).1) = koszulSign i j • projB (mul v.1 (mulB u w).1)
        rw [hmul_sub, hmul_sub, ((isLSuper_iff 𝒜).mp hLs_A).2 i j u.1 v.1 hu hv w.1,
          map_units_smul_ind]⟩
    have hSk_B : IsLeftMulSkew (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB :=
      (isLeftMulSkew_iff _).mpr fun i j u v hu hv w ↦ by
        change B (mulB u v).1 w.1 = -(koszulSign i j • B v.1 (mulB u w).1)
        rw [hmulB_coe, hmulB_coe, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
          h𝔅_e _ w.2, smul_zero, sub_zero, map_sub, map_smul, h𝔅_er _ v.2, smul_zero, sub_zero]
        exact hSk i j u.1 v.1 hu hv w.1
    exact (isPseudoEuclideanNovikovSuper_iff _).mpr
      ⟨hPE_𝔅, doubleExt_isNovikovSuper_of_isLeftLeibniz_and_isL hL_B hLs_B, hSk_B⟩
  let D : ↥𝔅 →ₗ[K] ↥𝔅 := projB.comp ((leftMul mul d).comp 𝔅.subtype)
  let ξ : ↥𝔅 →ₗ[K] ↥𝔅 := projB.comp ((mul.flip d).comp 𝔅.subtype)
  let b₀ : ↥𝔅 := projB (mul d d)
  let lam : K := B (mul d d) d
  have hD_coe : ∀ u : ↥𝔅, (D u : A) = mul d u.1 - B (mul d u.1) d • e := fun u ↦ by
    simp only [D, LinearMap.comp_apply, Submodule.coe_subtype, leftMul_apply]
    exact hprojB_mul_coe d u.1
  have hξ_coe : ∀ u : ↥𝔅, (ξ u : A) = mul u.1 d - B (mul u.1 d) d • e :=
    fun u ↦ hprojB_mul_coe u.1 d
  have hb₀_coe : (b₀ : A) = mul d d - lam • e := hprojB_mul_coe d d
  have hD_skew : IsSuperSkewEnd (subGrading 𝒜 𝔅) (B.restrict 𝔅) p_d D :=
    isSuperSkewEnd_iff.mpr
      ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hu ↦
          hprojB_hom (by simpa [add_comm] using hhom hd_mem hu),
       fun i u hu v ↦ by
        change B (D u).1 v.1 = -(koszulSign p_d i • B u.1 (D v).1)
        rw [hD_coe, hD_coe, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
          h𝔅_e _ v.2, smul_zero, sub_zero, map_sub, map_smul, h𝔅_er _ u.2, smul_zero, sub_zero]
        exact hSk p_d i d u.1 hd_mem hu v.1⟩
  have hξ_hom : TauCeti.LinearMap.IsHomogeneous ξ (subGrading 𝒜 𝔅) (subGrading 𝒜 𝔅) p_d :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hu ↦ hprojB_hom (by simpa using hhom hu hd_mem)
  have hdd_mem : mul d d ∈ 𝒜 0 := by simpa [zmod2_add_self] using hhom hd_mem hd_mem
  have hb₀_mem : b₀ ∈ subGrading 𝒜 𝔅 0 := hprojB_hom hdd_mem
  have hmap_grad : ∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i →
      Φ x ∈ doubleExtGrading (subGrading 𝒜 𝔅) p_d p_e i := fun i x hx ↦
    mem_doubleExtGrading_iff.mpr
      ⟨fun h ↦ hH' p_e i e x he_hom hx (hne_pd h), hprojB_hom hx,
       fun h ↦ hH' i p_d x d hx hd_mem (hne_pe h)⟩
  have hsymm_grad : ∀ ⦃i : ZMod 2⦄ ⦃y : K × ↥𝔅 × K⦄,
      y ∈ doubleExtGrading (subGrading 𝒜 𝔅) p_d p_e i → Φ.symm y ∈ 𝒜 i := by
    intro i y hy
    obtain ⟨hy1, hy2, hy3⟩ := mem_doubleExtGrading_iff.mp hy
    change y.1 • d + y.2.1.1 + y.2.2 • e ∈ 𝒜 i
    refine add_mem (add_mem ?_ hy2) ?_
    · by_cases h : p_d = i
      · rw [← h]; exact Submodule.smul_mem _ _ hd_mem
      · rw [hy1 h, zero_smul]; exact zero_mem _
    · by_cases h : p_e = i
      · rw [← h]; exact Submodule.smul_mem _ _ he_hom
      · rw [hy3 h, zero_smul]; exact zero_mem _
  have hmap_form : ∀ x y : A,
      doubleExtForm (B.restrict 𝔅) p_d p_e (Φ x) (Φ y) = B x y := by
    have hsym : ∀ u v : K × ↥𝔅 × K,
        B (Φ.symm u) (Φ.symm v) = doubleExtForm (B.restrict 𝔅) p_d p_e u v := fun u v ↦ by
      change B (u.1 • d + u.2.1.1 + u.2.2 • e) (v.1 • d + v.2.1.1 + v.2.2 • e) = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hBdd, hBde, hBed, hBee, h𝔅_d _ v.2.1.2, h𝔅_e _ v.2.1.2, h𝔅_dr _ u.2.1.2, h𝔅_er _ u.2.1.2,
        mul_zero, mul_one, zero_add, add_zero, doubleExtForm_apply,
        LinearMap.BilinForm.restrict_apply]
      rcases Int.units_eq_one_or (koszulSign p_d p_e) with hs | hs <;> simp [hs] <;> ring
    intro x y
    have h := hsym (Φ x) (Φ y)
    rw [Φ.symm_apply_apply, Φ.symm_apply_apply] at h
    exact h.symm
  have hμ_eq : ∀ u v : ↥𝔅,
      B (mul u.1 v.1) d = doubleExtCentralForm (subGrading 𝒜 𝔅) p_d (B.restrict 𝔅) ξ u v := by
    have hcell : ∀ {i j : ZMod 2} {a b : ↥𝔅}, a ∈ subGrading 𝒜 𝔅 i → b ∈ subGrading 𝒜 𝔅 j →
        B (mul a.1 b.1) d = doubleExtCentralForm (subGrading 𝒜 𝔅) p_d (B.restrict 𝔅) ξ a b := by
      intro i j a b ha hb
      rw [doubleExtCentralForm_apply_of_mem (subGrading 𝒜 𝔅) p_d (B.restrict 𝔅) ξ hb a,
        hSk i j a.1 b.1 ha hb d]
      change -(koszulSign i j • B b.1 (mul a.1 d)) = -(koszulSign j p_d • B (ξ a).1 b.1)
      have hBa : B b.1 (mul a.1 d) = B b.1 (ξ a).1 := by
        rw [hξ_coe, map_sub, map_smul, h𝔅_er _ b.2, smul_zero, sub_zero]
      rw [hBa, hS' (i + p_d) j (ξ a).1 b.1 (hξ_hom.map_mem ha) hb, smul_smul]
      have hs : koszulSign i j * koszulSign (i + p_d) j = koszulSign j p_d := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one p_d with h | h <;> rw [h] <;> decide
      rw [hs]
    intro u v
    rw [← proj_zero_add_proj_one (subGrading 𝒜 𝔅) u, ← proj_zero_add_proj_one (subGrading 𝒜 𝔅) v]
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply,
      hcell (proj_mem (subGrading 𝒜 𝔅) _ _) (proj_mem (subGrading 𝒜 𝔅) _ _)]
  have hg_eq : ∀ u : ↥𝔅, B (mul d u.1) d = -(koszulSign p_d p • B.restrict 𝔅 b₀ u) := by
    have hcell : ∀ {i : ZMod 2} {a : ↥𝔅}, a ∈ subGrading 𝒜 𝔅 i →
        B (mul d a.1) d = -(koszulSign p_d p • B b₀.1 a.1) := fun {i} {a} ha ↦ by
      rw [hSk p_d i d a.1 hd_mem ha d]
      have hBa : B a.1 (mul d d) = B b₀.1 a.1 := by
        rw [show B a.1 (mul d d) = B a.1 b₀.1 by
          rw [hb₀_coe, map_sub, map_smul, h𝔅_er _ a.2, smul_zero, sub_zero],
          hS' 0 i b₀.1 a.1 hb₀_mem ha, koszulSign_zero_left, one_smul]
      rw [hBa]
      by_cases hip : i = p
      · rw [hip]
      · rw [hH' 0 i b₀.1 a.1 hb₀_mem ha (by simpa using hip), smul_zero, smul_zero]
    intro u
    rw [← proj_zero_add_proj_one (subGrading 𝒜 𝔅) u]
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply,
      LinearMap.BilinForm.restrict_apply, hcell (proj_mem (subGrading 𝒜 𝔅) _ _), smul_add, neg_add]
    rfl
  have hmul_expand : ∀ x y : A,
      mul x y = ((Φ x).1 * (Φ y).1) • mul d d + (Φ x).1 • mul d (Φ y).2.1.1 +
        (Φ y).1 • mul (Φ x).2.1.1 d + mul (Φ x).2.1.1 (Φ y).2.1.1 := fun x y ↦ by
    have hx : x = (Φ x).1 • d + (Φ x).2.1.1 + (Φ x).2.2 • e := (Φ.symm_apply_apply x).symm
    have hy : y = (Φ y).1 • d + (Φ y).2.1.1 + (Φ y).2.2 • e := (Φ.symm_apply_apply y).symm
    conv_lhs => rw [hx, hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, heL, heR,
      smul_zero, add_zero]
    module
  have hlam0_pd : p_d = 0 → lam = 0 := fun h0 ↦ eq_zero_of_eq_neg_ind <| by
    have h1 := hSk 0 0 d d (h0 ▸ hd_mem) (h0 ▸ hd_mem) d
    have h2 := hS' 0 0 (mul d d) d hdd_mem (h0 ▸ hd_mem)
    simpa [h2] using h1
  have hlam_zero : (p_d = 0 ∨ p = 0) → lam = 0 := by
    rintro (h0 | hp0)
    · exact hlam0_pd h0
    · rcases eq_zero_or_eq_one p_d with hd0 | hd1
      · exact hlam0_pd hd0
      · exact hH' 0 1 (mul d d) d hdd_mem (hd1 ▸ hd_mem) (by rw [hp0]; decide)
  have hfd_zero : p_d = 0 → ∀ u : ↥𝔅, B (mul u.1 d) d = 0 := fun h0 u ↦ by
    have hcell : ∀ {i : ZMod 2} {a : ↥𝔅}, a ∈ subGrading 𝒜 𝔅 i → B (mul a.1 d) d = 0 := fun ha ↦
      eq_zero_of_eq_neg_ind <| by
        have h1 := hSk _ 0 _ d ha (h0 ▸ hd_mem) d
        have h2 := hS' _ 0 (mul _ d) d (by simpa using hhom ha (h0 ▸ hd_mem)) (h0 ▸ hd_mem)
        simpa [h2] using h1
    rw [← proj_zero_add_proj_one (subGrading 𝒜 𝔅) u]
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply,
      hcell (proj_mem (subGrading 𝒜 𝔅) _ _), add_zero]
  have exists_c₀ : p_d = 1 → ∃ c₀ ∈ subGrading 𝒜 𝔅 0,
      ∀ u : ↥𝔅, B (mul u.1 d) d = B.restrict 𝔅 c₀ u := fun h1 ↦ by
    let φ : Module.Dual K ↥𝔅 :=
      { toFun := fun u ↦ B (mul u.1 d) d, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
    set c₀ : ↥𝔅 := hPE_𝔅.toDualEquiv.symm φ
    have hc₀_spec : ∀ u : ↥𝔅, B.restrict 𝔅 c₀ u = B (mul u.1 d) d :=
      fun u ↦ hPE_𝔅.apply_toDualEquiv_symm φ u
    have hc₀1 : proj (subGrading 𝒜 𝔅) 1 c₀ = 0 :=
      (isPseudoEuclideanSuperspace_iff.mp hPE_𝔅).2.2.1 _ fun u ↦ by
        have hcell : ∀ i : ZMod 2,
            B.restrict 𝔅 (proj (subGrading 𝒜 𝔅) 1 c₀) (proj (subGrading 𝒜 𝔅) i u) = 0 := fun i ↦ by
          by_cases hi : i = p
          · exact hH' 1 i _ _ (proj_mem (subGrading 𝒜 𝔅) 1 c₀) (proj_mem (subGrading 𝒜 𝔅) i u)
              (by rw [hi]; rcases eq_zero_or_eq_one p with rfl | rfl <;> decide)
          · have h0 : B.restrict 𝔅 (proj (subGrading 𝒜 𝔅) 0 c₀) (proj (subGrading 𝒜 𝔅) i u) = 0 :=
              hH' 0 i _ _ (proj_mem (subGrading 𝒜 𝔅) 0 c₀) (proj_mem (subGrading 𝒜 𝔅) i u)
                (by simpa using hi)
            have hall : B.restrict 𝔅 c₀ (proj (subGrading 𝒜 𝔅) i u) = 0 := by
              rw [hc₀_spec]
              exact hH' (i + 1) 1 _ d
                (by simpa [h1] using hhom (proj_mem (subGrading 𝒜 𝔅) i u) (h1 ▸ hd_mem))
                (h1 ▸ hd_mem) (by rwa [add_assoc, zmod2_add_self, add_zero])
            have hsum := congrArg (fun z ↦ B.restrict 𝔅 z (proj (subGrading 𝒜 𝔅) i u))
              (proj_zero_add_proj_one (subGrading 𝒜 𝔅) c₀)
            rwa [map_add, LinearMap.add_apply, h0, zero_add, hall] at hsum
        rw [← proj_zero_add_proj_one (subGrading 𝒜 𝔅) u, map_add, hcell 0, hcell 1, add_zero]
    refine ⟨c₀, ?_, fun u ↦ (hc₀_spec u).symm⟩
    rw [← proj_zero_add_proj_one (subGrading 𝒜 𝔅) c₀, hc₀1, add_zero]
    exact proj_mem (subGrading 𝒜 𝔅) 0 c₀
  exact
    { d := d, hd_mem := hd_mem, 𝔅 := 𝔅, hgr𝔅 := hgr𝔅, hfin := hfin𝔅, mulB := mulB
      hPN_B := hPN_B, D := D, hD_skew := hD_skew, ξ := ξ, hξ_hom := hξ_hom, b₀ := b₀
      hb₀_mem := hb₀_mem, lam := lam, equiv := Φ, map_mem_grading := hmap_grad
      symm_map_mem_grading := hsymm_grad, map_form := hmap_form
      map_mul_fst := fun x y ↦ hBe_mul x y
      map_mul_mid := fun x y ↦ by
        change projB (mul x y) = _; rw [hmul_expand x y]; simp [b₀, D, ξ, mulB]
      map_mul_snd := fun x y ↦ by
        change B (mul x y) d = _; rw [hmul_expand x y]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hμ_eq, hg_eq, lam]
        rfl
      hlam_zero := hlam_zero, hfd_zero := hfd_zero, exists_c₀ := exists_c₀ }

private lemma evenDoubleExt_of_isotropic [FiniteDimensional K A] [CharZero K]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) {e : A} (he_ne : e ≠ 0) (he_hom : e ∈ 𝒜 p)
    (heL : ∀ x : A, mul e x = 0) (heR : ∀ x : A, mul x e = 0) (hBee : B e e = 0) :
    ∃ (𝔅 : Submodule K A) (hgr : IsGradedSubmodule 𝒜 𝔅) (mulB : ↥𝔅 →ₗ[K] ↥𝔅 →ₗ[K] ↥𝔅)
      (D ξ : ↥𝔅 →ₗ[K] ↥𝔅) (b₀ : ↥𝔅),
      let _ := decompositionSubGrading 𝒜 hgr
      Module.finrank K 𝔅 + 2 = Module.finrank K A ∧
        IsPseudoEuclideanNovikovSuper (subGrading 𝒜 𝔅) p (B.restrict 𝔅) mulB ∧
        IsEvenAdmissible (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ ∧
        Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 𝔅) 0 p) mul
          (evenDoubleExtMul (B.restrict 𝔅) mulB D ξ b₀) B
          (doubleExtForm (B.restrict 𝔅) 0 p)) := by
  have hpp : p + p = 0 := zmod2_add_self p
  let sp := buildHyperbolicSplit hPN he_ne he_hom heL heR hBee
  let _ := decompositionSubGrading 𝒜 sp.hgr𝔅
  have hH_B := (isPseudoEuclideanSuperspace_iff.mp
    ((isPseudoEuclideanNovikovSuper_iff _).mp sp.hPN_B).1).1
  have hD_skew : IsSuperSkewEnd (subGrading 𝒜 sp.𝔅) (B.restrict sp.𝔅) 0 sp.D := by
    simpa [hpp] using sp.hD_skew
  have hξ_hom : TauCeti.LinearMap.IsHomogeneous sp.ξ (subGrading 𝒜 sp.𝔅) (subGrading 𝒜 sp.𝔅) 0 := by
    simpa [hpp] using sp.hξ_hom
  have hiso : PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 sp.𝔅) 0 p) mul
      (evenDoubleExtMul (B.restrict sp.𝔅) sp.mulB sp.D sp.ξ sp.b₀) B
      (doubleExtForm (B.restrict sp.𝔅) 0 p) :=
    { toLinearEquiv := sp.equiv
      map_mem_grading := fun _ _ hx ↦ by simpa [hpp] using sp.map_mem_grading hx
      symm_map_mem_grading := fun _ _ hy ↦ sp.symm_map_mem_grading (by simpa [hpp] using hy)
      map_mul := fun x y ↦ by
        refine Prod.ext (by simp [sp.map_mul_fst]) (Prod.ext (by simp [sp.map_mul_mid]) ?_)
        have h := sp.map_mul_snd x y
        rw [sp.hlam_zero (Or.inl hpp), sp.hfd_zero hpp, hpp] at h
        simp only [evenDoubleExtMul_apply, koszulSign_zero_left, one_smul, mul_zero, zero_add,
          add_zero, doubleExtCentralForm_apply, parityTwist_zero, LinearMap.id_apply] at h ⊢
        rw [h]; ring
      map_form := fun x y ↦ by simpa [hpp] using sp.map_form x y }
  have hmul_eq : evenDoubleExtMul (B.restrict sp.𝔅) sp.mulB sp.D sp.ξ sp.b₀ =
      almostSemiDirectMul
        (centralExtMul sp.mulB (evenDoubleExtCentralForm (B.restrict sp.𝔅) sp.ξ))
        (evenDoubleExtTildeD (B.restrict sp.𝔅) sp.D sp.b₀)
        (evenDoubleExtTildeXi sp.ξ) (sp.b₀, 0) 0 := by ext x y <;> simp [sub_eq_add_neg]
  have hPN_ext := isPseudoEuclideanNovikovSuper_of_iso hiso hPN
  have hctx := isAlmostSemiDirectContext_of_doubleExt_pn (b₀tilde := (sp.b₀, 0))
    (hmul_eq ▸ hPN_ext)
    (isHomogeneous_centralExt_map p hH_B (zero_add p)
      (evenDoubleExtTildeD (B.restrict sp.𝔅) sp.D sp.b₀)
      (isSuperSkewEnd_iff.mp hD_skew).1 sp.hb₀_mem (s := -1) fun x ↦ by simp)
    (isHomogeneous_centralExt_map p hH_B (zero_add p) (evenDoubleExtTildeXi sp.ξ)
      hξ_hom (zero_mem _) (s := 0) fun x ↦ by simp)
    (mem_centralExtGrading_iff.mpr ⟨sp.hb₀_mem, fun _ ↦ rfl⟩)
  exact ⟨sp.𝔅, sp.hgr𝔅, sp.mulB, sp.D, sp.ξ, sp.b₀, sp.hfin, sp.hPN_B,
    (lemma2_evenSemiDirect_iff sp.hPN_B hD_skew hξ_hom sp.hb₀_mem).mp hctx, ⟨hiso⟩⟩

private lemma oddDoubleExtEven_of_isotropic [FiniteDimensional K A] [CharZero K]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) {e : A} (he_ne : e ≠ 0) (he_hom : e ∈ 𝒜 1)
    (heL : ∀ x : A, mul e x = 0) (heR : ∀ x : A, mul x e = 0) (hBee : B e e = 0) :
    ∃ (𝔅 : Submodule K A) (hgr : IsGradedSubmodule 𝒜 𝔅) (mulB : ↥𝔅 →ₗ[K] ↥𝔅 →ₗ[K] ↥𝔅)
      (D ξ : ↥𝔅 →ₗ[K] ↥𝔅) (b₀ c₀ : ↥𝔅),
      let _ := decompositionSubGrading 𝒜 hgr
      Module.finrank K 𝔅 + 2 = Module.finrank K A ∧
        IsPseudoEuclideanNovikovSuper (subGrading 𝒜 𝔅) 0 (B.restrict 𝔅) mulB ∧
        IsOddAdmissibleEven (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ c₀ ∧
        Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 𝔅) 1 1) mul
          (oddDoubleExtEvenMul (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ c₀) B
          (doubleExtForm (B.restrict 𝔅) 1 1)) := by
  have h10 : (1 : ZMod 2) + 0 = 1 := add_zero 1
  let sp := buildHyperbolicSplit hPN he_ne he_hom heL heR hBee
  let _ := decompositionSubGrading 𝒜 sp.hgr𝔅
  have hH_B := (isPseudoEuclideanSuperspace_iff.mp
    ((isPseudoEuclideanNovikovSuper_iff _).mp sp.hPN_B).1).1
  have hD_skew : IsSuperSkewEnd (subGrading 𝒜 sp.𝔅) (B.restrict sp.𝔅) 1 sp.D := by
    simpa [h10] using sp.hD_skew
  have hξ_hom : TauCeti.LinearMap.IsHomogeneous sp.ξ (subGrading 𝒜 sp.𝔅) (subGrading 𝒜 sp.𝔅) 1 := by
    simpa [h10] using sp.hξ_hom
  obtain ⟨c₀, hc₀_mem, hc₀_spec⟩ := sp.exists_c₀ h10
  have hiso : PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 sp.𝔅) 1 1) mul
      (oddDoubleExtEvenMul (subGrading 𝒜 sp.𝔅) (B.restrict sp.𝔅) sp.mulB sp.D sp.ξ sp.b₀ c₀) B
      (doubleExtForm (B.restrict sp.𝔅) 1 1) :=
    { toLinearEquiv := sp.equiv
      map_mem_grading := fun _ _ hx ↦ by simpa [h10] using sp.map_mem_grading hx
      symm_map_mem_grading := fun _ _ hy ↦ sp.symm_map_mem_grading (by simpa [h10] using hy)
      map_mul := fun x y ↦ by
        refine Prod.ext (by simp [sp.map_mul_fst]) (Prod.ext (by simp [sp.map_mul_mid]) ?_)
        have h := sp.map_mul_snd x y
        rw [sp.hlam_zero (Or.inr rfl), hc₀_spec, h10] at h
        simp only [oddDoubleExtEvenMul_apply, koszulSign_zero_right, one_smul, mul_zero, zero_add,
          doubleExtCentralForm_apply, parityTwist_one] at h ⊢
        rw [h]; ring
      map_form := fun x y ↦ by simpa [h10] using sp.map_form x y }
  have hmul_eq : oddDoubleExtEvenMul (subGrading 𝒜 sp.𝔅) (B.restrict sp.𝔅)
      sp.mulB sp.D sp.ξ sp.b₀ c₀ =
      almostSemiDirectMul
        (centralExtMul sp.mulB (oddCentralForm (subGrading 𝒜 sp.𝔅) (B.restrict sp.𝔅) sp.ξ))
        (oddDoubleExtEvenTildeD (B.restrict sp.𝔅) sp.D sp.b₀)
        (oddDoubleExtEvenTildeXi (B.restrict sp.𝔅) sp.ξ c₀) (sp.b₀, 0) 0 := by
    ext x y <;> simp [sub_eq_add_neg]
  have hPN_ext := isPseudoEuclideanNovikovSuper_of_iso hiso hPN
  have hctx := isAlmostSemiDirectContext_of_doubleExt_pn (b₀tilde := (sp.b₀, 0))
    (hmul_eq ▸ hPN_ext)
    (isHomogeneous_centralExt_map 1 hH_B (by decide)
      (oddDoubleExtEvenTildeD (B.restrict sp.𝔅) sp.D sp.b₀)
      (isSuperSkewEnd_iff.mp hD_skew).1 sp.hb₀_mem (s := -1) fun x ↦ by simp)
    (isHomogeneous_centralExt_map 1 hH_B (by decide)
      (oddDoubleExtEvenTildeXi (B.restrict sp.𝔅) sp.ξ c₀)
      hξ_hom hc₀_mem (s := 1) fun x ↦ by simp)
    (mem_centralExtGrading_iff.mpr ⟨sp.hb₀_mem, fun _ ↦ rfl⟩)
  exact ⟨sp.𝔅, sp.hgr𝔅, sp.mulB, sp.D, sp.ξ, sp.b₀, c₀, sp.hfin, sp.hPN_B,
    (lemma4_oddSemiDirectEven_iff sp.hPN_B hD_skew hξ_hom sp.hb₀_mem hc₀_mem).mp hctx, ⟨hiso⟩⟩

private lemma oddDoubleExtOdd_of_isotropic [FiniteDimensional K A] [CharZero K]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 1 B mul) {e : A} (he_ne : e ≠ 0) (he_hom : e ∈ 𝒜 0)
    (heL : ∀ x : A, mul e x = 0) (heR : ∀ x : A, mul x e = 0) (hBee : B e e = 0) :
    ∃ (𝔅 : Submodule K A) (hgr : IsGradedSubmodule 𝒜 𝔅) (mulB : ↥𝔅 →ₗ[K] ↥𝔅 →ₗ[K] ↥𝔅)
      (D ξ : ↥𝔅 →ₗ[K] ↥𝔅) (b₀ c₀ : ↥𝔅) (lam : K),
      let _ := decompositionSubGrading 𝒜 hgr
      Module.finrank K 𝔅 + 2 = Module.finrank K A ∧
        IsPseudoEuclideanNovikovSuper (subGrading 𝒜 𝔅) 1 (B.restrict 𝔅) mulB ∧
        IsOddAdmissibleOdd (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ c₀ ∧
        Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 𝔅) 1 0) mul
          (oddDoubleExtOddMul (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ c₀ lam) B
          (doubleExtForm (B.restrict 𝔅) 1 0)) := by
  have h01 : (0 : ZMod 2) + 1 = 1 := zero_add 1
  let sp := buildHyperbolicSplit hPN he_ne he_hom heL heR hBee
  let _ := decompositionSubGrading 𝒜 sp.hgr𝔅
  have hH_B := (isPseudoEuclideanSuperspace_iff.mp
    ((isPseudoEuclideanNovikovSuper_iff _).mp sp.hPN_B).1).1
  have hD_skew : IsSuperSkewEnd (subGrading 𝒜 sp.𝔅) (B.restrict sp.𝔅) 1 sp.D := by
    simpa [h01] using sp.hD_skew
  have hξ_hom : TauCeti.LinearMap.IsHomogeneous sp.ξ (subGrading 𝒜 sp.𝔅) (subGrading 𝒜 sp.𝔅) 1 := by
    simpa [h01] using sp.hξ_hom
  obtain ⟨c₀, hc₀_mem, hc₀_spec⟩ := sp.exists_c₀ h01
  have hiso : PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 sp.𝔅) 1 0) mul
      (oddDoubleExtOddMul (subGrading 𝒜 sp.𝔅) (B.restrict sp.𝔅) sp.mulB sp.D sp.ξ sp.b₀ c₀ sp.lam)
      B (doubleExtForm (B.restrict sp.𝔅) 1 0) :=
    { toLinearEquiv := sp.equiv
      map_mem_grading := fun _ _ hx ↦ by simpa [h01] using sp.map_mem_grading hx
      symm_map_mem_grading := fun _ _ hy ↦ sp.symm_map_mem_grading (by simpa [h01] using hy)
      map_mul := fun x y ↦ by
        refine Prod.ext (by simp [sp.map_mul_fst]) (Prod.ext (by simp [sp.map_mul_mid]) ?_)
        have h := sp.map_mul_snd x y
        rw [hc₀_spec, h01] at h
        simp only [oddDoubleExtOddMul_apply, koszulSign_one_one, Units.neg_smul, one_smul,
          neg_neg, doubleExtCentralForm_apply, parityTwist_one] at h ⊢
        rw [h]; ring
      map_form := fun x y ↦ by simpa [h01] using sp.map_form x y }
  have hmul_eq : oddDoubleExtOddMul (subGrading 𝒜 sp.𝔅) (B.restrict sp.𝔅)
      sp.mulB sp.D sp.ξ sp.b₀ c₀ sp.lam =
      almostSemiDirectMul
        (centralExtMul sp.mulB (oddCentralForm (subGrading 𝒜 sp.𝔅) (B.restrict sp.𝔅) sp.ξ))
        (oddDoubleExtOddTildeD (B.restrict sp.𝔅) sp.D sp.b₀)
        (oddDoubleExtOddTildeXi (B.restrict sp.𝔅) sp.ξ c₀) (sp.b₀, sp.lam) 0 := by
    ext x y <;> simp [sub_eq_add_neg]
  have hPN_ext := isPseudoEuclideanNovikovSuper_of_iso hiso hPN
  have hctx := isAlmostSemiDirectContext_of_doubleExt_pn (hmul_eq ▸ hPN_ext)
    (isHomogeneous_centralExt_map 0 hH_B (add_zero 1)
      (oddDoubleExtOddTildeD (B.restrict sp.𝔅) sp.D sp.b₀)
      (isSuperSkewEnd_iff.mp hD_skew).1 sp.hb₀_mem (s := 1) fun x ↦ by simp)
    (isHomogeneous_centralExt_map 0 hH_B (add_zero 1)
      (oddDoubleExtOddTildeXi (B.restrict sp.𝔅) sp.ξ c₀)
      hξ_hom hc₀_mem (s := 1) fun x ↦ by simp)
    (mem_centralExtGrading_iff.mpr ⟨sp.hb₀_mem, fun h ↦ absurd rfl h⟩)
  exact ⟨sp.𝔅, sp.hgr𝔅, sp.mulB, sp.D, sp.ξ, sp.b₀, c₀, sp.lam, sp.hfin, sp.hPN_B,
    (lemma6_oddSemiDirectOdd_iff sp.lam sp.hPN_B hD_skew hξ_hom sp.hb₀_mem hc₀_mem).mp hctx, ⟨hiso⟩⟩

private lemma exists_isotropic_normalizer_of_degenerate [CharZero K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {p : ZMod 2} {B : LinearMap.BilinForm K A}
    {mul : A →ₗ[K] A →ₗ[K] A} (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hdeg : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥) :
    ∃ (p_e : ZMod 2) (e : A), e ≠ 0 ∧ e ∈ 𝒜 p_e ∧
      (∀ x : A, mul e x = 0) ∧ (∀ x : A, mul x e = 0) ∧ B e e = 0 := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp hNov).1).1
  have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hhom
  have hgrPO := isGradedSubmodule_orthogonal hH hS hgrP
  have hgrInf : IsGradedSubmodule 𝒜 (prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul)) :=
    fun i x hx ↦ ⟨hgrP i x hx.1, hgrPO i x hx.2⟩
  obtain ⟨p_e, e, he_ne, he_hom, he_mem⟩ := exists_homogeneous_mem_of_ne_bot hgrInf hdeg
  have heL : ∀ x : A, mul e x = 0 := fun x ↦ hPN.derived_and_prod_properties.1 e he_mem.1 x
  have heR : ∀ x : A, mul x e = 0 := by
    have hNr : e ∈ B.orthogonal (prodSubmodule mul) := he_mem.2
    rw [orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew,
      mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom] at hNr
    exact hNr
  exact ⟨p_e, e, he_ne, he_hom, heL, heR, he_mem.2 e he_mem.1⟩

end HyperbolicSplit

/-! ### Converse Double-Extension Theorems (`\ref{central}` and repaired `\ref{central1}`) -/

section ConverseTheorems

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Theorem `\ref{central}` (L2610): every finite-dimensional even pseudo-Euclidean Novikov
superalgebra `(A, •, B)` with degenerate square `A • A` is isomorphic to either:
(i) an even double extension of a graded subsuperspace `𝔅` (`finrank 𝔅 + 2 = finrank A`), or
(ii) an odd double extension of such a `𝔅`. -/
theorem theorem_central [FiniteDimensional K A] [CharZero K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul)
    (hdeg : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥) :
    ∃ (𝔅 : Submodule K A) (hgr : IsGradedSubmodule 𝒜 𝔅) (mulB : ↥𝔅 →ₗ[K] ↥𝔅 →ₗ[K] ↥𝔅),
      let _ := decompositionSubGrading 𝒜 hgr
      Module.finrank K 𝔅 + 2 = Module.finrank K A ∧
        IsPseudoEuclideanNovikovSuper (subGrading 𝒜 𝔅) 0 (B.restrict 𝔅) mulB ∧
        ((∃ (D ξ : ↥𝔅 →ₗ[K] ↥𝔅) (b₀ : ↥𝔅),
            IsEvenAdmissible (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ ∧
              Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 𝔅) 0 0) mul
                (evenDoubleExtMul (B.restrict 𝔅) mulB D ξ b₀) B
                (doubleExtForm (B.restrict 𝔅) 0 0))) ∨
         (∃ (D ξ : ↥𝔅 →ₗ[K] ↥𝔅) (b₀ c₀ : ↥𝔅),
            IsOddAdmissibleEven (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ c₀ ∧
              Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 𝔅) 1 1) mul
                (oddDoubleExtEvenMul (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ c₀) B
                (doubleExtForm (B.restrict 𝔅) 1 1)))) := by
  obtain ⟨p_e, e, he_ne, he_hom, heL, heR, hBee⟩ :=
    exists_isotropic_normalizer_of_degenerate hPN hdeg
  rcases eq_zero_or_eq_one p_e with rfl | rfl
  · obtain ⟨𝔅, hgr, mulB, D, ξ, b₀, hfin, hPN_B, hAdm, hiso⟩ :=
      evenDoubleExt_of_isotropic hPN he_ne he_hom heL heR hBee
    exact ⟨𝔅, hgr, mulB, hfin, hPN_B, Or.inl ⟨D, ξ, b₀, hAdm, hiso⟩⟩
  · obtain ⟨𝔅, hgr, mulB, D, ξ, b₀, c₀, hfin, hPN_B, hAdm, hiso⟩ :=
      oddDoubleExtEven_of_isotropic hPN he_ne he_hom heL heR hBee
    exact ⟨𝔅, hgr, mulB, hfin, hPN_B, Or.inr ⟨D, ξ, b₀, c₀, hAdm, hiso⟩⟩

/-- Repaired Theorem `\ref{central1}` (L2832): every finite-dimensional odd pseudo-Euclidean
Novikov superalgebra `(A, •, B)` with degenerate square `A • A` is isomorphic to either:
(i) an even double extension of a graded subsuperspace `𝔅` (`finrank 𝔅 + 2 = finrank A`), or
(ii) a repaired odd double extension (with central scalar `lam : K`) of such a `𝔅`. -/
theorem theorem_central1 [FiniteDimensional K A] [CharZero K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 1 B mul)
    (hdeg : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥) :
    ∃ (𝔅 : Submodule K A) (hgr : IsGradedSubmodule 𝒜 𝔅) (mulB : ↥𝔅 →ₗ[K] ↥𝔅 →ₗ[K] ↥𝔅),
      let _ := decompositionSubGrading 𝒜 hgr
      Module.finrank K 𝔅 + 2 = Module.finrank K A ∧
        IsPseudoEuclideanNovikovSuper (subGrading 𝒜 𝔅) 1 (B.restrict 𝔅) mulB ∧
        ((∃ (D ξ : ↥𝔅 →ₗ[K] ↥𝔅) (b₀ : ↥𝔅),
            IsEvenAdmissible (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ ∧
              Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 𝔅) 0 1) mul
                (evenDoubleExtMul (B.restrict 𝔅) mulB D ξ b₀) B
                (doubleExtForm (B.restrict 𝔅) 0 1))) ∨
         (∃ (D ξ : ↥𝔅 →ₗ[K] ↥𝔅) (b₀ c₀ : ↥𝔅) (lam : K),
            IsOddAdmissibleOdd (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ c₀ ∧
              Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading (subGrading 𝒜 𝔅) 1 0) mul
                (oddDoubleExtOddMul (subGrading 𝒜 𝔅) (B.restrict 𝔅) mulB D ξ b₀ c₀ lam) B
                (doubleExtForm (B.restrict 𝔅) 1 0)))) := by
  obtain ⟨p_e, e, he_ne, he_hom, heL, heR, hBee⟩ :=
    exists_isotropic_normalizer_of_degenerate hPN hdeg
  rcases eq_zero_or_eq_one p_e with rfl | rfl
  · obtain ⟨𝔅, hgr, mulB, D, ξ, b₀, c₀, lam, hfin, hPN_B, hAdm, hiso⟩ :=
      oddDoubleExtOdd_of_isotropic hPN he_ne he_hom heL heR hBee
    exact ⟨𝔅, hgr, mulB, hfin, hPN_B, Or.inr ⟨D, ξ, b₀, c₀, lam, hAdm, hiso⟩⟩
  · obtain ⟨𝔅, hgr, mulB, D, ξ, b₀, hfin, hPN_B, hAdm, hiso⟩ :=
      evenDoubleExt_of_isotropic hPN he_ne he_hom heL heR hBee
    exact ⟨𝔅, hgr, mulB, hfin, hPN_B, Or.inl ⟨D, ξ, b₀, hAdm, hiso⟩⟩

end ConverseTheorems

/-! ### Inductive Double-Extension Chain and Structure Theorems -/

section InductiveChains

/-- Finite inductive sequence of even and odd double extensions of parity `p` starting from a base
class `Base` while maintaining an intermediate invariant `StepInv`. -/
inductive DoubleExtChain.{u, v} {K : Type u} [Field K] (p : ZMod 2)
    (Base StepInv : ∀ {X : Type v} [AddCommGroup X] [Module K X] (𝒳 : ZMod 2 → Submodule K X)
      [DirectSum.Decomposition 𝒳], LinearMap.BilinForm K X → (X →ₗ[K] X →ₗ[K] X) → Prop) :
    ∀ {A : Type v} [AddCommGroup A] [Module K A] (𝒜 : ZMod 2 → Submodule K A)
      [DirectSum.Decomposition 𝒜], LinearMap.BilinForm K A → (A →ₗ[K] A →ₗ[K] A) → Prop where
  /-- Base superalgebra satisfying `Base`. -/
  | base {A : Type v} [AddCommGroup A] [Module K A] {𝒜 : ZMod 2 → Submodule K A}
      [DirectSum.Decomposition 𝒜] {form : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A} :
      Base 𝒜 form mul → DoubleExtChain p Base StepInv 𝒜 form mul
  /-- Even double-extension step (valid for both `p = 0` and `p = 1`). -/
  | evenStep {A B : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
      {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
      {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
      {formA : LinearMap.BilinForm K A} {mulA : A →ₗ[K] A →ₗ[K] A}
      {formB : LinearMap.BilinForm K B} {mulB : B →ₗ[K] B →ₗ[K] B}
      (D ξ : B →ₗ[K] B) (b₀ : B) :
      DoubleExtChain p Base StepInv ℬ formB mulB →
      IsPseudoEuclideanNovikovSuper ℬ p formB mulB →
      StepInv ℬ formB mulB →
      IsEvenAdmissible ℬ formB mulB D ξ b₀ →
      Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading ℬ 0 p) mulA
        (evenDoubleExtMul formB mulB D ξ b₀) formA (doubleExtForm formB 0 p)) →
      DoubleExtChain p Base StepInv 𝒜 formA mulA
  /-- Odd double-extension step for even forms (`p = 0`). -/
  | oddStepEven {A B : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
      {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
      {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
      {formA : LinearMap.BilinForm K A} {mulA : A →ₗ[K] A →ₗ[K] A}
      {formB : LinearMap.BilinForm K B} {mulB : B →ₗ[K] B →ₗ[K] B}
      (D ξ : B →ₗ[K] B) (b₀ c₀ : B) :
      p = 0 →
      DoubleExtChain p Base StepInv ℬ formB mulB →
      IsPseudoEuclideanNovikovSuper ℬ 0 formB mulB →
      StepInv ℬ formB mulB →
      IsOddAdmissibleEven ℬ formB mulB D ξ b₀ c₀ →
      Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading ℬ 1 1) mulA
        (oddDoubleExtEvenMul ℬ formB mulB D ξ b₀ c₀) formA (doubleExtForm formB 1 1)) →
      DoubleExtChain p Base StepInv 𝒜 formA mulA
  /-- Repaired odd double-extension step for odd forms (`p = 1`, with central scalar `lam`). -/
  | oddStepOdd {A B : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
      {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
      {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
      {formA : LinearMap.BilinForm K A} {mulA : A →ₗ[K] A →ₗ[K] A}
      {formB : LinearMap.BilinForm K B} {mulB : B →ₗ[K] B →ₗ[K] B}
      (D ξ : B →ₗ[K] B) (b₀ c₀ : B) (lam : K) :
      p = 1 →
      DoubleExtChain p Base StepInv ℬ formB mulB →
      IsPseudoEuclideanNovikovSuper ℬ 1 formB mulB →
      StepInv ℬ formB mulB →
      IsOddAdmissibleOdd ℬ formB mulB D ξ b₀ c₀ →
      Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading ℬ 1 0) mulA
        (oddDoubleExtOddMul ℬ formB mulB D ξ b₀ c₀ lam) formA (doubleExtForm formB 1 0)) →
      DoubleExtChain p Base StepInv 𝒜 formA mulA

private lemma nondegenerate_prodSubmodule_of_inf_eq_bot {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hbot : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) = ⊥) :
    (B.restrict (prodSubmodule mul)).Nondegenerate := by
  obtain ⟨hPE, hNov, _⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := ((isLeftSymmSuper_iff 𝒜).mp ((isNovikovSuper_iff 𝒜).mp hNov).1).1
  exact (restrict_nondegenerate_iff_disjoint_orthogonal hH hS
    (isGradedSubmodule_prodSubmodule 𝒜 hhom)).mpr (disjoint_iff.mpr hbot)

private lemma degenerate_of_nilpotent_ne_zero {K A : Type*} [Field K] [CharZero K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (hNil : IsNilpotentSuper mul)
    (hmul : mul ≠ 0) : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥ := fun hbot ↦
  hmul <| (hPN.isNilpotentLieSuper_iff_mul_eq_zero_of_nondegenerate
    (nondegenerate_prodSubmodule_of_inf_eq_bot hPN hbot)).mp
    ((isNilpotentSuper_iff_isNilpotentLieSuper hPN).mp hNil)

private lemma isMilnor_or_degenerate {K A : Type*} [Field K] [CharZero K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) :
    IsMilnorSuper 𝒜 p B mul ∨ prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥ := by
  by_cases hbot : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) = ⊥
  · exact Or.inl ((isMilnorSuper_iff 𝒜).mpr ⟨prodSubmodule mul,
      (hPN.isMilnorSuperBy_prodSubmodule (nondegenerate_prodSubmodule_of_inf_eq_bot hPN hbot)).2⟩)
  · exact Or.inr hbot

/-- Corollary `\ref{start-abel}` (L2791): every finite-dimensional even nilpotent pseudo-Euclidean
Novikov superalgebra can be obtained by a finite sequence of even or odd double extensions of even
nilpotent pseudo-Euclidean Novikov superalgebras starting from a trivial (`mul = 0`)
superalgebra. -/
theorem corollary_start_abel.{u, v} {K : Type u} [Field K] [CharZero K]
    {A : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hNil : IsNilpotentSuper mul) :
    DoubleExtChain 0 (fun _ _ _ m ↦ m = 0) (fun _ _ _ m ↦ IsNilpotentSuper m) 𝒜 B mul := by
  generalize hdim : Module.finrank K A = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hmul : mul = 0
    · exact DoubleExtChain.base hmul
    · obtain ⟨𝔅, hgr, mulB, hfin, hPN_B, hcases⟩ :=
        theorem_central hPN (degenerate_of_nilpotent_ne_zero hPN hNil hmul)
      let _ := decompositionSubGrading 𝒜 hgr
      rcases hcases with ⟨D, ξ, b₀, hAdm, ⟨iso⟩⟩ | ⟨D, ξ, b₀, c₀, hAdm, ⟨iso⟩⟩
      · have hNilB : IsNilpotentSuper mulB :=
          remark_TT_nilpotent_of_evenDoubleExt (isNilpotentSuper_of_iso iso hNil)
        exact DoubleExtChain.evenStep D ξ b₀
          (ih (Module.finrank K 𝔅) (by omega) (subGrading 𝒜 𝔅) hPN_B hNilB rfl)
          hPN_B hNilB hAdm ⟨iso⟩
      · have hNilB : IsNilpotentSuper mulB :=
          (prop_nil_ex hPN_B hAdm).mp (isNilpotentSuper_of_iso iso hNil)
        exact DoubleExtChain.oddStepEven D ξ b₀ c₀ rfl
          (ih (Module.finrank K 𝔅) (by omega) (subGrading 𝒜 𝔅) hPN_B hNilB rfl)
          hPN_B hNilB hAdm ⟨iso⟩

/-- Theorem `\ref{Milnor1}` (L2803): every finite-dimensional even pseudo-Euclidean Novikov
superalgebra is either a Milnor superalgebra or obtained by a finite sequence of even or odd
double extensions starting from a Milnor superalgebra. -/
theorem theorem_Milnor1.{u, v} {K : Type u} [Field K] [CharZero K]
    {A : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) :
    DoubleExtChain 0 (fun 𝒳 _ form m ↦ IsMilnorSuper 𝒳 0 form m) (fun _ _ _ _ ↦ True) 𝒜 B mul := by
  generalize hdim : Module.finrank K A = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases isMilnor_or_degenerate hPN with hM | hdeg
    · exact DoubleExtChain.base hM
    · obtain ⟨𝔅, hgr, mulB, hfin, hPN_B, hcases⟩ := theorem_central hPN hdeg
      let _ := decompositionSubGrading 𝒜 hgr
      rcases hcases with ⟨D, ξ, b₀, hAdm, ⟨iso⟩⟩ | ⟨D, ξ, b₀, c₀, hAdm, ⟨iso⟩⟩
      · exact DoubleExtChain.evenStep D ξ b₀
          (ih (Module.finrank K 𝔅) (by omega) (subGrading 𝒜 𝔅) hPN_B rfl)
          hPN_B trivial hAdm ⟨iso⟩
      · exact DoubleExtChain.oddStepEven D ξ b₀ c₀ rfl
          (ih (Module.finrank K 𝔅) (by omega) (subGrading 𝒜 𝔅) hPN_B rfl)
          hPN_B trivial hAdm ⟨iso⟩

/-- Repaired Corollary `\ref{start-abel2}` (L2843): every finite-dimensional odd nilpotent
pseudo-Euclidean Novikov superalgebra can be obtained by a finite sequence of even or repaired odd
double extensions of odd nilpotent pseudo-Euclidean Novikov superalgebras starting from `{0}`
(`Subsingleton`). -/
theorem corollary_start_abel2.{u, v} {K : Type u} [Field K] [CharZero K]
    {A : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 1 B mul) (hNil : IsNilpotentSuper mul) :
    DoubleExtChain 1 (fun {X} _ _ _ _ _ _ ↦ Subsingleton X)
      (fun _ _ _ m ↦ IsNilpotentSuper m) 𝒜 B mul := by
  generalize hdim : Module.finrank K A = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hsub : Subsingleton A
    · exact DoubleExtChain.base hsub
    · by_cases hmul : mul = 0
      · have hPE := ((isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN).1
        have hpos : 0 < Module.finrank K A :=
          Module.finrank_pos_iff.mpr (not_subsingleton_iff_nontrivial.mp hsub)
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq (𝒜 0) (𝒜 1)
        rw [Superalgebra.sup_eq_top 𝒜, Superalgebra.inf_eq_bot 𝒜, finrank_top, finrank_bot,
          add_zero, ← hPE.finrank_even_eq_finrank_odd] at hsum
        have hne0 : 𝒜 0 ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hsum; omega
        obtain ⟨e, he_hom, he_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne0
        have hBee : B e e = 0 :=
          (isHomogeneousForm_iff.mp (isPseudoEuclideanSuperspace_iff.mp hPE).1) 0 0 e e he_hom
            he_hom (by decide)
        obtain ⟨𝔅, hgr, mulB, D, ξ, b₀, c₀, lam, hfin, hPN_B, hAdm, ⟨iso⟩⟩ :=
          oddDoubleExtOdd_of_isotropic hPN he_ne he_hom (fun _ ↦ by simp [hmul])
            (fun _ ↦ by simp [hmul]) hBee
        let _ := decompositionSubGrading 𝒜 hgr
        have hNilB : IsNilpotentSuper mulB :=
          (prop_nil_ex2 lam hPN_B hAdm).mp (isNilpotentSuper_of_iso iso hNil)
        exact DoubleExtChain.oddStepOdd D ξ b₀ c₀ lam rfl
          (ih (Module.finrank K 𝔅) (by omega) (subGrading 𝒜 𝔅) hPN_B hNilB rfl)
          hPN_B hNilB hAdm ⟨iso⟩
      · obtain ⟨𝔅, hgr, mulB, hfin, hPN_B, hcases⟩ :=
          theorem_central1 hPN (degenerate_of_nilpotent_ne_zero hPN hNil hmul)
        let _ := decompositionSubGrading 𝒜 hgr
        rcases hcases with ⟨D, ξ, b₀, hAdm, ⟨iso⟩⟩ | ⟨D, ξ, b₀, c₀, lam, hAdm, ⟨iso⟩⟩
        · have hNilB : IsNilpotentSuper mulB :=
            double_ex3_nilpotent_base (isNilpotentSuper_of_iso iso hNil)
          exact DoubleExtChain.evenStep D ξ b₀
            (ih (Module.finrank K 𝔅) (by omega) (subGrading 𝒜 𝔅) hPN_B hNilB rfl)
            hPN_B hNilB hAdm ⟨iso⟩
        · have hNilB : IsNilpotentSuper mulB :=
            (prop_nil_ex2 lam hPN_B hAdm).mp (isNilpotentSuper_of_iso iso hNil)
          exact DoubleExtChain.oddStepOdd D ξ b₀ c₀ lam rfl
            (ih (Module.finrank K 𝔅) (by omega) (subGrading 𝒜 𝔅) hPN_B hNilB rfl)
            hPN_B hNilB hAdm ⟨iso⟩

/-- Theorem (Section 5, L2872): every finite-dimensional odd pseudo-Euclidean Novikov superalgebra
is either a Milnor superalgebra or obtained by a finite sequence of even or repaired odd double
extensions starting from a Milnor superalgebra. -/
theorem theorem_odd_Milnor.{u, v} {K : Type u} [Field K] [CharZero K]
    {A : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 1 B mul) :
    DoubleExtChain 1 (fun 𝒳 _ form m ↦ IsMilnorSuper 𝒳 1 form m) (fun _ _ _ _ ↦ True) 𝒜 B mul := by
  generalize hdim : Module.finrank K A = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases isMilnor_or_degenerate hPN with hM | hdeg
    · exact DoubleExtChain.base hM
    · obtain ⟨𝔅, hgr, mulB, hfin, hPN_B, hcases⟩ := theorem_central1 hPN hdeg
      let _ := decompositionSubGrading 𝒜 hgr
      rcases hcases with ⟨D, ξ, b₀, hAdm, ⟨iso⟩⟩ | ⟨D, ξ, b₀, c₀, lam, hAdm, ⟨iso⟩⟩
      · exact DoubleExtChain.evenStep D ξ b₀
          (ih (Module.finrank K 𝔅) (by omega) (subGrading 𝒜 𝔅) hPN_B rfl)
          hPN_B trivial hAdm ⟨iso⟩
      · exact DoubleExtChain.oddStepOdd D ξ b₀ c₀ lam rfl
          (ih (Module.finrank K 𝔅) (by omega) (subGrading 𝒜 𝔅) hPN_B rfl)
          hPN_B trivial hAdm ⟨iso⟩

end InductiveChains

end Papers.arxiv_2605_20775
