module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Lyubimtsev, Askar Tuganbaev, "On
   Centrally Essential Subrings of Formal Triangular Matrix Rings", arXiv:2606.04726,
   https://arxiv.org/abs/2606.04726. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04726.Basic

/-!
# Central Essentiality in Formal Triangular Matrix Rings

This module formalizes Remark 1.1, Lemma 2.1, and Theorem 1.2 (Section 2.2) of Lyubimtsev and
Tuganbaev (`arXiv:2606.04726`), characterizing the center and central essentiality of
ideal-determined subrings `K(R, M, I)` of the formal triangular matrix ring `T(R, M)`.

## Main declarations

- `Papers.arxiv_2606_04726.IsCenterCentral`: bimodule centrality over the center `Z(R)`.
- `Papers.arxiv_2606_04726.centralModuleProjection`,
  `Papers.arxiv_2606_04726.exists_mem_centralModuleProjection_ne_zero`: Remark 1.1 showing that
  the off-diagonal projection `Z(M)` of the center of a centrally essential triangular subring
  containing `e₁₂(M)` is nonzero when `M` is nontrivial.
- `Papers.arxiv_2606_04726.mem_center_triangularIdealSubring_iff`: Lemma 2.1 characterizing the
  center `Z(K)` of `K = K(R, M, I)`.
- `Papers.arxiv_2606_04726.isCentrallyEssential_triangularIdealSubring_iff`,
  `Papers.arxiv_2606_04726.isCentrallyEssential_subring_upperTriangular2_iff`: Theorem 1.2
  (Section 2.2) characterizing central essentiality of `K(R, M, I)` and of unital subrings of
  `T(R, M)` containing `e₁₂(M)` and diagonal scalar matrices.

## Source correspondence

- `LyubTug26_On_Centrally_Essential_Formal_Triangular_Matrix_Rings.tex` (`arXiv:2606.04726`):
  - Remark 1.1 (Section 1, p. 2): `centralModuleProjection`,
    `exists_mem_centralModuleProjection_ne_zero`.
  - Lemma 2.1 (Section 2, p. 3): `mem_center_triangularIdealSubring_iff`.
  - Theorem 1.2 & Section 2.2 (pp. 2, 4–5):
    `isCentrallyEssential_triangularIdealSubring_iff`,
    `isCentrallyEssential_subring_upperTriangular2_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_04726

/-! ### 1. Bimodule centrality over `Z(R)` and Remark 1.1 -/

/-- An `R`-`R`-bimodule `M` is *central over the center* `Z(R)` if `m · z = z · m` for every
`z ∈ Z(R)` and `m ∈ M`. -/
class IsCenterCentral (R M : Type*) [Ring R] [SMul R M] [SMul Rᵐᵒᵖ M] : Prop where
  /-- Right and left actions of central elements of `R` on `M` agree. -/
  op_smul_eq_smul : ∀ z ∈ Subring.center R, ∀ m : M, MulOpposite.op z • m = z • m

instance (priority := 100) IsCenterCentral.of_isCentralScalar {R M : Type*} [Ring R]
    [SMul R M] [SMul Rᵐᵒᵖ M] [IsCentralScalar R M] : IsCenterCentral R M where
  op_smul_eq_smul z _ m := IsCentralScalar.op_smul_eq_smul z m

section Remark11

variable {R M : Type*} [Ring R] [AddCommGroup M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- The off-diagonal center projection `Z(M) = { m ∈ M | ∃ a b, (a, m; 0, b) ∈ Z(K) }` of a
unital subring `K` of `T(R, M)`. -/
@[nolint defsWithUnderscore]
def centralModuleProjection (K : Subring (UpperTriangular2 R M)) : Set M :=
  {m : M | ∃ a b : R, ∃ hmem : (⟨a, m, b⟩ : UpperTriangular2 R M) ∈ K,
    (⟨⟨a, m, b⟩, hmem⟩ : K) ∈ Subring.center K}

/-- Remark 1.1: If `K` is a centrally essential subring of `T(R, M)` containing all strictly
upper-triangular matrices `(0, m; 0, 0)` and `M` is nontrivial, then `Z(M)` contains a nonzero
element. -/
theorem exists_mem_centralModuleProjection_ne_zero [Nontrivial M]
    (K : Subring (UpperTriangular2 R M))
    (hoff : ∀ m : M, (⟨0, m, 0⟩ : UpperTriangular2 R M) ∈ K)
    (hK : IsCentrallyEssential K) :
    ∃ m ∈ centralModuleProjection K, m ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  let e : K := ⟨⟨0, m₀, 0⟩, hoff m₀⟩
  have he : e ≠ 0 := fun h0 ↦ hm₀ (congrArg (fun x : K ↦ x.1.snd) h0)
  obtain ⟨c, _, y, hy, _, hy0, _⟩ := hK.2 e he
  have hy_fst : y.1.fst = 0 := by
    have := congrArg (fun x : K ↦ x.1.fst) ‹e * c = y›
    simpa [e] using this.symm
  have hy_thd : y.1.thd = 0 := by
    have := congrArg (fun x : K ↦ x.1.thd) ‹e * c = y›
    simpa [e] using this.symm
  have hy_snd : y.1.snd ≠ 0 := by
    intro hs0
    apply hy0
    ext <;> simp [hy_fst, hs0, hy_thd]
  refine ⟨y.1.snd, ⟨y.1.fst, y.1.thd, ?_, ?_⟩, hy_snd⟩
  · convert y.2
  · convert hy

end Remark11

/-! ### 2. Lemma 2.1: Center of `K(R, M, I)` -/

section Lemma21

variable {R M : Type*} [Ring R] [AddCommGroup M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsCenterCentral R M]

/-- Lemma 2.1: An element `A = (a, m; 0, b)` of `K = K(R, M, I)` lies in the center `Z(K)` if
and only if `a, b ∈ Z(R)`, `a - b ∈ \mathrm{Ann}_I M`, and `m ∈ N = \mathrm{Ann}_M I ∩ C_R(M)`. -/
theorem mem_center_triangularIdealSubring_iff (I : TwoSidedIdeal R)
    (A : triangularIdealSubring R M I) :
    A ∈ Subring.center (triangularIdealSubring R M I) ↔
      A.1.fst ∈ Subring.center R ∧
      A.1.thd ∈ Subring.center R ∧
      (∀ m : M, (A.1.fst - A.1.thd) • m = 0) ∧
      A.1.snd ∈ centralAnnSubmodule R M I := by
  constructor
  · intro hA
    have hdiag : ∀ r : R,
        A * ⟨⟨r, 0, r⟩, by simp⟩ = ⟨⟨r, 0, r⟩, by simp⟩ * A :=
      fun r ↦ (Subring.mem_center_iff.mp hA ⟨⟨r, 0, r⟩, by simp⟩).symm
    have ha_center : A.1.fst ∈ Subring.center R := by
      rw [Subring.mem_center_iff]
      intro r
      have := congrArg (fun x : triangularIdealSubring R M I ↦ x.1.fst) (hdiag r)
      simpa using this.symm
    have hb_center : A.1.thd ∈ Subring.center R := by
      rw [Subring.mem_center_iff]
      intro r
      have := congrArg (fun x : triangularIdealSubring R M I ↦ x.1.thd) (hdiag r)
      simpa using this.symm
    have hm_cent : A.1.snd ∈ centralizerSubmodule R M := by
      rw [mem_centralizerSubmodule_iff]
      intro r
      have := congrArg (fun x : triangularIdealSubring R M I ↦ x.1.snd) (hdiag r)
      simpa using this
    have hann_IM : ∀ m : M, (A.1.fst - A.1.thd) • m = 0 := by
      intro m
      have hunit := Subring.mem_center_iff.mp hA ⟨⟨1, m, 1⟩, by simp⟩
      have hsnd := congrArg (fun x : triangularIdealSubring R M I ↦ x.1.snd) hunit
      simp only [Subring.coe_mul, FormalTriangularMatrix.snd_mul, one_smul,
        MulOpposite.op_one] at hsnd
      rw [IsCenterCentral.op_smul_eq_smul A.1.thd hb_center m, add_comm A.1.snd] at hsnd
      have heq : A.1.fst • m = A.1.thd • m := add_right_cancel hsnd.symm
      rw [sub_smul, heq, sub_self]
    have hm_ann : A.1.snd ∈ annModIdeal M I := by
      rw [mem_annModIdeal_iff]
      intro i hi
      have h_i := Subring.mem_center_iff.mp hA ⟨⟨i, 0, 0⟩, by simp [hi]⟩
      have hsnd := congrArg (fun x : triangularIdealSubring R M I ↦ x.1.snd) h_i
      simp only [Subring.coe_mul, FormalTriangularMatrix.snd_mul, smul_zero,
        MulOpposite.op_zero, zero_smul, add_zero] at hsnd
      rw [(mem_centralizerSubmodule_iff R M).mp hm_cent i]
      exact hsnd
    exact ⟨ha_center, hb_center, hann_IM, Submodule.mem_inf.mpr ⟨hm_ann, hm_cent⟩⟩
  · rintro ⟨ha_center, hb_center, hann_IM, hm_N⟩
    rw [Subring.mem_center_iff]
    intro A'
    obtain ⟨hm_ann, hm_cent⟩ := (mem_centralAnnSubmodule_iff R M).mp hm_N
    ext
    · exact Subring.mem_center_iff.mp ha_center A'.1.fst
    · change A'.1.fst • A.1.snd + MulOpposite.op A.1.thd • A'.1.snd =
        A.1.fst • A'.1.snd + MulOpposite.op A'.1.thd • A.1.snd
      have h1 : A'.1.fst • A.1.snd = MulOpposite.op A'.1.thd • A.1.snd := by
        have hdiff : MulOpposite.op (A'.1.fst - A'.1.thd) • A.1.snd = 0 := hm_ann _ A'.2
        rw [hm_cent (A'.1.fst - A'.1.thd), sub_smul, sub_eq_zero] at hdiff
        rw [hdiff, hm_cent A'.1.thd]
      have h2 : MulOpposite.op A.1.thd • A'.1.snd = A.1.fst • A'.1.snd := by
        rw [IsCenterCentral.op_smul_eq_smul A.1.thd hb_center A'.1.snd]
        have hd := hann_IM A'.1.snd
        rw [sub_smul, sub_eq_zero] at hd
        exact hd.symm
      rw [h1, h2, add_comm]
    · exact Subring.mem_center_iff.mp hb_center A'.1.thd

end Lemma21

private def mkTriangularIdealElem {R : Type*} (M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] (I : TwoSidedIdeal R)
    (a : R) (m : M) (b : R) (hab : a - b ∈ I) : triangularIdealSubring R M I :=
  ⟨⟨a, m, b⟩, hab⟩

private def mkTriangularDiagElem {R : Type*} (M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] (I : TwoSidedIdeal R)
    (r : R) (m : M) : triangularIdealSubring R M I :=
  ⟨⟨r, m, r⟩, by simp⟩

/-! ### 3. Theorem 1.2 (Section 2.2): Main characterization for `K(R, M, I)` -/

section Theorem12

variable {R M : Type*} [Ring R] [AddCommGroup M] [Nontrivial M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsCenterCentral R M]

omit [IsCenterCentral R M] in
private lemma nontrivial_triangularIdealSubring (I : TwoSidedIdeal R) :
    Nontrivial (triangularIdealSubring R M I) := by
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  refine ⟨⟨mkTriangularDiagElem M I 0 0, mkTriangularDiagElem M I 0 m₀, fun h0 ↦ ?_⟩⟩
  exact hm₀ (congrArg (fun x : triangularIdealSubring R M I ↦ x.1.snd) h0).symm

omit [Nontrivial M] in
private lemma center_mkTriangularDiag_of_mem_N (I : TwoSidedIdeal R) {z : R}
    (hz : z ∈ Subring.center R) {m : M} (hm : m ∈ centralAnnSubmodule R M I) :
    mkTriangularDiagElem M I z m ∈ Subring.center (triangularIdealSubring R M I) := by
  rw [mem_center_triangularIdealSubring_iff]
  refine ⟨hz, hz, fun m' ↦ ?_, hm⟩
  simp [mkTriangularDiagElem]

omit [Nontrivial M] in
private lemma forward_cond1_ideal (I : TwoSidedIdeal R)
    (hK : IsCentrallyEssential (triangularIdealSubring R M I)) :
    IsEssential (annIdealMod M I ⊓ centerSubmodule I) := by
  rw [isEssential_iff_forall_ne_zero]
  intro x hx
  have hx0 : (x : R) ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
  let X : triangularIdealSubring R M I :=
    mkTriangularIdealElem M I (x : R) 0 0 (by rw [sub_zero]; exact x.2)
  have hX : X ≠ 0 := fun h0 ↦ hx0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.fst) h0)
  obtain ⟨C, hC, _, hXC, hXC0⟩ := hK.exists_center_mul_mem_center hX
  obtain ⟨hCfst, _, _, hCsnd⟩ := (mem_center_triangularIdealSubring_iff I C).mp hC
  obtain ⟨hXCfst, _, hXCann, _⟩ := (mem_center_triangularIdealSubring_iff I (X * C)).mp hXC
  have hxsnd : (x : R) • C.1.snd = 0 := by
    have h1 := ((mem_centralAnnSubmodule_iff R M).mp hCsnd).1 (x : R) x.2
    have h2 := ((mem_centralAnnSubmodule_iff R M).mp hCsnd).2 (x : R)
    rwa [h2] at h1
  have hprod_ne : (x : R) * C.1.fst ≠ 0 := by
    intro hp0
    apply hXC0
    ext
    · exact hp0
    · change (x : R) • C.1.snd + MulOpposite.op C.1.thd • (0 : M) = 0
      rw [hxsnd, smul_zero, add_zero]
    · change (0 : R) * C.1.thd = 0
      exact zero_mul _
  let z : Subring.center R := ⟨C.1.fst, hCfst⟩
  have hcomm_prod : (z : R) * (x : R) = (x : R) * C.1.fst :=
    (Subring.mem_center_iff.mp hCfst (x : R)).symm
  refine ⟨z, Submodule.mem_inf.mpr ⟨?_, ?_⟩, fun h0 ↦ ?_⟩
  · rw [mem_annIdealMod_iff]
    intro m
    change ((z : R) * (x : R)) • m = 0
    rw [hcomm_prod]
    simpa [X, mkTriangularIdealElem] using hXCann m
  · rw [mem_centerSubmodule_iff]
    change (z : R) * (x : R) ∈ Subring.center R
    rw [hcomm_prod]
    simpa [X, mkTriangularIdealElem] using hXCfst
  · have hval : (z : R) * (x : R) = 0 := congrArg Subtype.val h0
    rw [hcomm_prod] at hval
    exact hprod_ne hval

omit [Nontrivial M] in
private lemma forward_cond1_ann (I : TwoSidedIdeal R)
    (hK : IsCentrallyEssential (triangularIdealSubring R M I)) :
    IsEssential (annIdealCenter R M I) := by
  rw [isEssential_iff_forall_ne_zero]
  intro j hj
  have hj0 : (j : R) ≠ 0 := fun h0 ↦ hj (Subtype.ext h0)
  let X : triangularIdealSubring R M I := mkTriangularDiagElem M I (j : R) 0
  have hX : X ≠ 0 := fun h0 ↦ hj0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.fst) h0)
  obtain ⟨C, hC, _, hXC, hXC0⟩ := hK.exists_center_mul_mem_center hX
  obtain ⟨hCfst, hCthd, _, hCsnd⟩ := (mem_center_triangularIdealSubring_iff I C).mp hC
  obtain ⟨hXCfst, hXCthd, _, _⟩ := (mem_center_triangularIdealSubring_iff I (X * C)).mp hXC
  have hjsnd : (j : R) • C.1.snd = 0 :=
    ((mem_annRingTwoSidedIdeal_iff R M).mp j.2) C.1.snd hCsnd
  have hne : (j : R) * C.1.fst ≠ 0 ∨ (j : R) * C.1.thd ≠ 0 := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    apply hXC0
    ext
    · exact hboth.1
    · change (j : R) • C.1.snd + MulOpposite.op C.1.thd • (0 : M) = 0
      rw [hjsnd, smul_zero, add_zero]
    · exact hboth.2
  rcases hne with hfst | hthd
  · let z : Subring.center R := ⟨C.1.fst, hCfst⟩
    have hcomm : (z : R) * (j : R) = (j : R) * C.1.fst :=
      (Subring.mem_center_iff.mp hCfst (j : R)).symm
    refine ⟨z, ?_, fun h0 ↦ hfst (hcomm ▸ congrArg Subtype.val h0)⟩
    change (z : R) * (j : R) ∈ Subring.center R
    rw [hcomm]
    simpa [X, mkTriangularDiagElem] using hXCfst
  · let z : Subring.center R := ⟨C.1.thd, hCthd⟩
    have hcomm : (z : R) * (j : R) = (j : R) * C.1.thd :=
      (Subring.mem_center_iff.mp hCthd (j : R)).symm
    refine ⟨z, ?_, fun h0 ↦ hthd (hcomm ▸ congrArg Subtype.val h0)⟩
    change (z : R) * (j : R) ∈ Subring.center R
    rw [hcomm]
    simpa [X, mkTriangularDiagElem] using hXCthd

omit [Nontrivial M] in
private lemma forward_cond2 (I : TwoSidedIdeal R)
    (hK : IsCentrallyEssential (triangularIdealSubring R M I)) :
    IsEssential (centralAnnSubmodule R M I) := by
  rw [isEssential_iff_forall_ne_zero]
  intro m hm
  let X : triangularIdealSubring R M I := mkTriangularDiagElem M I 0 m
  have hX : X ≠ 0 := fun h0 ↦ hm (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.snd) h0)
  obtain ⟨C, hC, _, hXC, hXC0⟩ := hK.exists_center_mul_mem_center hX
  obtain ⟨_, hCthd, _, _⟩ := (mem_center_triangularIdealSubring_iff I C).mp hC
  obtain ⟨_, _, _, hXCsnd⟩ := (mem_center_triangularIdealSubring_iff I (X * C)).mp hXC
  let z : Subring.center R := ⟨C.1.thd, hCthd⟩
  have hprod : (X * C).1.snd = z • m := by
    change (0 : R) • C.1.snd + MulOpposite.op C.1.thd • m = (z : R) • m
    rw [zero_smul, zero_add, IsCenterCentral.op_smul_eq_smul C.1.thd hCthd m]
  refine ⟨z, hprod ▸ hXCsnd, fun h0 ↦ ?_⟩
  apply hXC0
  ext
  · change (0 : R) * C.1.fst = 0
    exact zero_mul _
  · change (X * C).1.snd = (0 : M)
    rw [hprod, h0]
  · change (0 : R) * C.1.thd = 0
    exact zero_mul _

omit [Nontrivial M] in
private lemma backward_central_step (I : TwoSidedIdeal R)
    (h1a : IsEssential (annIdealMod M I ⊓ centerSubmodule I))
    (h1b : IsEssential (annIdealCenter R M I))
    (h2 : IsEssential (centralAnnSubmodule R M I))
    {A : triangularIdealSubring R M I} (hA : A ≠ 0) :
    ∃ x ∈ Subring.center (triangularIdealSubring R M I),
      ∃ y ∈ Subring.center (triangularIdealSubring R M I),
        x ≠ 0 ∧ y ≠ 0 ∧ A * x = y := by
  by_cases ha0 : A.1.fst = 0
  · by_cases hb0 : A.1.thd = 0
    · have hm0 : A.1.snd ≠ 0 := by
        intro hms
        apply hA
        ext <;> assumption
      obtain ⟨z, hzN, hzm0⟩ := (isEssential_iff_forall_ne_zero _).mp h2 A.1.snd hm0
      let C := mkTriangularDiagElem M I (z : R) 0
      have hC : C ∈ Subring.center (triangularIdealSubring R M I) :=
        center_mkTriangularDiag_of_mem_N I z.2 (Submodule.zero_mem _)
      have hAC : A * C = mkTriangularDiagElem M I 0 (z • A.1.snd) := by
        ext
        · simp [C, mkTriangularDiagElem, ha0]
        · change A.1.fst • (0 : M) + MulOpposite.op (z : R) • A.1.snd = (z : R) • A.1.snd
          rw [smul_zero, zero_add, IsCenterCentral.op_smul_eq_smul (z : R) z.2 A.1.snd]
        · simp [C, mkTriangularDiagElem, hb0]
      have hAC0 : A * C ≠ 0 := by
        rw [hAC]
        exact fun h0 ↦ hzm0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.snd) h0)
      have hC0 : C ≠ 0 := fun h0 ↦ hAC0 (by rw [h0, mul_zero])
      refine ⟨C, hC, A * C, ?_, hC0, hAC0, rfl⟩
      rw [hAC]
      exact center_mkTriangularDiag_of_mem_N I (Subring.zero_mem _) hzN
    · have hbI : A.1.thd ∈ I := by
        have hmem : A.1.fst - A.1.thd ∈ I := A.2
        rw [ha0, zero_sub] at hmem
        simpa using I.neg_mem hmem
      let bElem : idealCenterSubmodule I := ⟨A.1.thd, hbI⟩
      have hbElem0 : bElem ≠ 0 := fun h0 ↦ hb0 (congrArg Subtype.val h0)
      obtain ⟨c, hc, hcb0⟩ := (isEssential_iff_forall_ne_zero _).mp h1a bElem hbElem0
      obtain ⟨hcb_ann, hcb_cent⟩ := Submodule.mem_inf.mp hc
      have hcb_val0 : (c : R) * A.1.thd ≠ 0 := fun h0 ↦ hcb0 (Subtype.ext h0)
      have hbc_val0 : A.1.thd * (c : R) ≠ 0 := by
        rwa [← Subring.mem_center_iff.mp c.2 A.1.thd] at hcb_val0
      by_cases hmc : c • A.1.snd ∈ centralAnnSubmodule R M I
      · let C := mkTriangularDiagElem M I (c : R) 0
        have hC : C ∈ Subring.center (triangularIdealSubring R M I) :=
          center_mkTriangularDiag_of_mem_N I c.2 (Submodule.zero_mem _)
        have hAC : A * C = mkTriangularIdealElem M I 0 (c • A.1.snd) (A.1.thd * (c : R))
            (by
              have hbcI : A.1.thd * (c : R) ∈ I := by
                rw [Subring.mem_center_iff.mp c.2 A.1.thd]
                exact (c • bElem).2
              rw [zero_sub]
              exact I.neg_mem hbcI) := by
          ext
          · simp [C, mkTriangularDiagElem, mkTriangularIdealElem, ha0]
          · change A.1.fst • (0 : M) + MulOpposite.op (c : R) • A.1.snd = (c : R) • A.1.snd
            rw [smul_zero, zero_add, IsCenterCentral.op_smul_eq_smul (c : R) c.2 A.1.snd]
          · rfl
        have hAC0 : A * C ≠ 0 := by
          rw [hAC]
          exact fun h0 ↦ hbc_val0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.thd) h0)
        have hC0 : C ≠ 0 := fun h0 ↦ hAC0 (by rw [h0, mul_zero])
        refine ⟨C, hC, A * C, ?_, hC0, hAC0, rfl⟩
        rw [hAC, mem_center_triangularIdealSubring_iff]
        refine ⟨Subring.zero_mem _, ?_, fun m ↦ ?_, hmc⟩
        · change A.1.thd * (c : R) ∈ Subring.center R
          rw [Subring.mem_center_iff.mp c.2 A.1.thd]
          exact hcb_cent
        · simp only [mkTriangularIdealElem, zero_sub, neg_smul, neg_eq_zero]
          rw [Subring.mem_center_iff.mp c.2 A.1.thd]
          exact (mem_annIdealMod_iff M).mp hcb_ann m
      · have hmc_ne : c • A.1.snd ≠ 0 := fun h0 ↦ hmc (h0 ▸ (centralAnnSubmodule R M I).zero_mem)
        obtain ⟨z, hzN, hzm0⟩ := (isEssential_iff_forall_ne_zero _).mp h2 (c • A.1.snd) hmc_ne
        let cz : Subring.center R := z * c
        let C := mkTriangularDiagElem M I (cz : R) 0
        have hC : C ∈ Subring.center (triangularIdealSubring R M I) :=
          center_mkTriangularDiag_of_mem_N I cz.2 (Submodule.zero_mem _)
        have hAC : A * C = mkTriangularIdealElem M I 0 (z • (c • A.1.snd)) (A.1.thd * (cz : R))
            (by
              rw [zero_sub]
              exact I.neg_mem (I.mul_mem_right _ (cz : R) hbI)) := by
          ext
          · simp [C, mkTriangularDiagElem, mkTriangularIdealElem, ha0]
          · change A.1.fst • (0 : M) + MulOpposite.op (cz : R) • A.1.snd =
              (z : R) • ((c : R) • A.1.snd)
            rw [smul_zero, zero_add, IsCenterCentral.op_smul_eq_smul (cz : R) cz.2 A.1.snd]
            change ((z : R) * (c : R)) • A.1.snd = (z : R) • ((c : R) • A.1.snd)
            exact mul_smul _ _ _
          · rfl
        have hAC0 : A * C ≠ 0 := by
          rw [hAC]
          exact fun h0 ↦ hzm0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.snd) h0)
        have hC0 : C ≠ 0 := fun h0 ↦ hAC0 (by rw [h0, mul_zero])
        refine ⟨C, hC, A * C, ?_, hC0, hAC0, rfl⟩
        rw [hAC, mem_center_triangularIdealSubring_iff]
        have h_prod_eq : A.1.thd * (cz : R) = (z : R) * ((c : R) * A.1.thd) := by
          rw [Subring.mem_center_iff.mp cz.2 A.1.thd]
          exact mul_assoc _ _ _
        refine ⟨Subring.zero_mem _, ?_, fun m ↦ ?_, hzN⟩
        · change A.1.thd * (cz : R) ∈ Subring.center R
          rw [h_prod_eq]
          exact Subring.mul_mem _ z.2 hcb_cent
        · simp only [mkTriangularIdealElem, zero_sub, neg_smul, neg_eq_zero]
          have hcbm : ((c : R) * A.1.thd) • m = 0 := (mem_annIdealMod_iff M).mp hcb_ann m
          rw [h_prod_eq, mul_smul, hcbm, smul_zero]
  · by_cases haJ : A.1.fst ∈ annRingTwoSidedIdeal R M I
    · let aElem : idealCenterSubmodule (annRingTwoSidedIdeal R M I) := ⟨A.1.fst, haJ⟩
      have haElem0 : aElem ≠ 0 := fun h0 ↦ ha0 (congrArg Subtype.val h0)
      obtain ⟨c, hc, hca0⟩ := (isEssential_iff_forall_ne_zero _).mp h1b aElem haElem0
      have hca_cent : (c : R) * A.1.fst ∈ Subring.center R := hc
      have hca_val0 : (c : R) * A.1.fst ≠ 0 := fun h0 ↦ hca0 (Subtype.ext h0)
      have hac_cent : A.1.fst * (c : R) ∈ Subring.center R := by
        rwa [← Subring.mem_center_iff.mp c.2 A.1.fst] at hca_cent
      have hac_val0 : A.1.fst * (c : R) ≠ 0 := by
        rwa [← Subring.mem_center_iff.mp c.2 A.1.fst] at hca_val0
      by_cases hdiag_eq : A.1.fst * (c : R) = A.1.thd * (c : R)
      · by_cases hmc : c • A.1.snd ∈ centralAnnSubmodule R M I
        · let C := mkTriangularDiagElem M I (c : R) 0
          have hC : C ∈ Subring.center (triangularIdealSubring R M I) :=
            center_mkTriangularDiag_of_mem_N I c.2 (Submodule.zero_mem _)
          have hAC : A * C = mkTriangularDiagElem M I (A.1.fst * (c : R)) (c • A.1.snd) := by
            ext
            · rfl
            · change A.1.fst • (0 : M) + MulOpposite.op (c : R) • A.1.snd = (c : R) • A.1.snd
              rw [smul_zero, zero_add, IsCenterCentral.op_smul_eq_smul (c : R) c.2 A.1.snd]
            · exact hdiag_eq.symm
          have hAC0 : A * C ≠ 0 := by
            rw [hAC]
            exact fun h0 ↦ hac_val0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.fst) h0)
          have hC0 : C ≠ 0 := fun h0 ↦ hAC0 (by rw [h0, mul_zero])
          refine ⟨C, hC, A * C, ?_, hC0, hAC0, rfl⟩
          rw [hAC]
          exact center_mkTriangularDiag_of_mem_N I hac_cent hmc
        · have hmc_ne : c • A.1.snd ≠ 0 := fun h0 ↦ hmc (h0 ▸ (centralAnnSubmodule R M I).zero_mem)
          obtain ⟨z, hzN, hzm0⟩ := (isEssential_iff_forall_ne_zero _).mp h2 (c • A.1.snd) hmc_ne
          let cz : Subring.center R := z * c
          let C := mkTriangularDiagElem M I (cz : R) 0
          have hC : C ∈ Subring.center (triangularIdealSubring R M I) :=
            center_mkTriangularDiag_of_mem_N I cz.2 (Submodule.zero_mem _)
          have hAC : A * C =
              mkTriangularDiagElem M I (A.1.fst * (cz : R)) (z • (c • A.1.snd)) := by
            ext
            · rfl
            · change A.1.fst • (0 : M) + MulOpposite.op (cz : R) • A.1.snd =
                (z : R) • ((c : R) • A.1.snd)
              rw [smul_zero, zero_add, IsCenterCentral.op_smul_eq_smul (cz : R) cz.2 A.1.snd]
              change ((z : R) * (c : R)) • A.1.snd = (z : R) • ((c : R) • A.1.snd)
              exact mul_smul _ _ _
            · change A.1.thd * ((z : R) * (c : R)) = A.1.fst * ((z : R) * (c : R))
              rw [← mul_assoc, Subring.mem_center_iff.mp z.2 A.1.thd, mul_assoc, ← hdiag_eq,
                ← mul_assoc, ← Subring.mem_center_iff.mp z.2 A.1.fst, mul_assoc]
          have hAC0 : A * C ≠ 0 := by
            rw [hAC]
            exact fun h0 ↦ hzm0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.snd) h0)
          have hC0 : C ≠ 0 := fun h0 ↦ hAC0 (by rw [h0, mul_zero])
          refine ⟨C, hC, A * C, ?_, hC0, hAC0, rfl⟩
          rw [hAC]
          refine center_mkTriangularDiag_of_mem_N I ?_ hzN
          change A.1.fst * ((z : R) * (c : R)) ∈ Subring.center R
          rw [← mul_assoc, Subring.mem_center_iff.mp z.2 A.1.fst, mul_assoc]
          exact Subring.mul_mem _ z.2 hac_cent
      · have hdiff_I : A.1.fst * (c : R) - A.1.thd * (c : R) ∈ I := by
          rw [← sub_mul]
          exact I.mul_mem_right _ (c : R) A.2
        let diffElem : idealCenterSubmodule I :=
          ⟨A.1.fst * (c : R) - A.1.thd * (c : R), hdiff_I⟩
        have hdiff0 : diffElem ≠ 0 := fun h0 ↦ hdiag_eq (sub_eq_zero.mp (congrArg Subtype.val h0))
        obtain ⟨z, hz, hzdiff0⟩ := (isEssential_iff_forall_ne_zero _).mp h1a diffElem hdiff0
        obtain ⟨hzdiff_ann, hzdiff_cent⟩ := Submodule.mem_inf.mp hz
        have hzdiff_val0 : (z : R) * (A.1.fst * (c : R) - A.1.thd * (c : R)) ≠ 0 :=
          fun h0 ↦ hzdiff0 (Subtype.ext h0)
        let cz : Subring.center R := c * z
        have h_acz_cent : A.1.fst * (cz : R) ∈ Subring.center R := by
          change A.1.fst * ((c : R) * (z : R)) ∈ Subring.center R
          rw [← mul_assoc]
          exact Subring.mul_mem _ hac_cent z.2
        have h_bcz_cent : A.1.thd * (cz : R) ∈ Subring.center R := by
          have hrel : A.1.thd * (cz : R) =
              A.1.fst * (cz : R) - (z : R) * (A.1.fst * (c : R) - A.1.thd * (c : R)) := by
            change A.1.thd * ((c : R) * (z : R)) =
              A.1.fst * ((c : R) * (z : R)) - (z : R) * (A.1.fst * (c : R) - A.1.thd * (c : R))
            rw [← mul_assoc, ← mul_assoc,
              ← Subring.mem_center_iff.mp z.2 (A.1.fst * (c : R) - A.1.thd * (c : R)),
              sub_mul, sub_sub_cancel]
          rw [hrel]
          exact Subring.sub_mem _ h_acz_cent hzdiff_cent
        have h_diff_cz : A.1.fst * (cz : R) - A.1.thd * (cz : R) =
            (z : R) * (A.1.fst * (c : R) - A.1.thd * (c : R)) := by
          change A.1.fst * ((c : R) * (z : R)) - A.1.thd * ((c : R) * (z : R)) =
            (z : R) * (A.1.fst * (c : R) - A.1.thd * (c : R))
          rw [← mul_assoc, ← mul_assoc, ← sub_mul, Subring.mem_center_iff.mp z.2]
        have h_cz_ne : A.1.fst * (cz : R) ≠ 0 ∨ A.1.thd * (cz : R) ≠ 0 := by
          by_contra hboth
          rw [not_or, not_ne_iff, not_ne_iff] at hboth
          apply hzdiff_val0
          rw [← h_diff_cz, hboth.1, hboth.2, sub_self]
        by_cases hmcz : cz • A.1.snd ∈ centralAnnSubmodule R M I
        · let C := mkTriangularDiagElem M I (cz : R) 0
          have hC : C ∈ Subring.center (triangularIdealSubring R M I) :=
            center_mkTriangularDiag_of_mem_N I cz.2 (Submodule.zero_mem _)
          have hAC : A * C =
              mkTriangularIdealElem M I (A.1.fst * (cz : R)) (cz • A.1.snd) (A.1.thd * (cz : R))
                (by rw [h_diff_cz]; exact (z • diffElem).2) := by
            ext
            · rfl
            · change A.1.fst • (0 : M) + MulOpposite.op (cz : R) • A.1.snd = (cz : R) • A.1.snd
              rw [smul_zero, zero_add, IsCenterCentral.op_smul_eq_smul (cz : R) cz.2 A.1.snd]
            · rfl
          have hAC0 : A * C ≠ 0 := by
            rw [hAC]
            intro h0
            rcases h_cz_ne with h1 | h2'
            · exact h1 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.fst) h0)
            · exact h2' (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.thd) h0)
          have hC0 : C ≠ 0 := fun h0 ↦ hAC0 (by rw [h0, mul_zero])
          refine ⟨C, hC, A * C, ?_, hC0, hAC0, rfl⟩
          rw [hAC, mem_center_triangularIdealSubring_iff]
          refine ⟨h_acz_cent, h_bcz_cent, fun m ↦ ?_, hmcz⟩
          simp only [mkTriangularIdealElem, h_diff_cz]
          exact (mem_annIdealMod_iff M).mp hzdiff_ann m
        · have hmcz_ne : cz • A.1.snd ≠ 0 :=
            fun h0 ↦ hmcz (h0 ▸ (centralAnnSubmodule R M I).zero_mem)
          obtain ⟨z', hz'N, hzm0⟩ := (isEssential_iff_forall_ne_zero _).mp h2 (cz • A.1.snd) hmcz_ne
          let czz' : Subring.center R := cz * z'
          let C := mkTriangularDiagElem M I (czz' : R) 0
          have hC : C ∈ Subring.center (triangularIdealSubring R M I) :=
            center_mkTriangularDiag_of_mem_N I czz'.2 (Submodule.zero_mem _)
          have hAC : A * C =
              mkTriangularIdealElem M I (A.1.fst * (czz' : R)) (z' • (cz • A.1.snd))
                (A.1.thd * (czz' : R))
                (by
                  rw [← sub_mul]
                  exact I.mul_mem_right _ (czz' : R) A.2) := by
            ext
            · rfl
            · change A.1.fst • (0 : M) + MulOpposite.op (czz' : R) • A.1.snd =
                (z' : R) • ((cz : R) • A.1.snd)
              rw [smul_zero, zero_add, IsCenterCentral.op_smul_eq_smul (czz' : R) czz'.2 A.1.snd]
              have hcomm_zz : (czz' : R) = (z' : R) * (cz : R) :=
                Subring.mem_center_iff.mp z'.2 (cz : R)
              rw [hcomm_zz]
              exact mul_smul _ _ _
            · rfl
          have hAC0 : A * C ≠ 0 := by
            rw [hAC]
            exact fun h0 ↦ hzm0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.snd) h0)
          have hC0 : C ≠ 0 := fun h0 ↦ hAC0 (by rw [h0, mul_zero])
          refine ⟨C, hC, A * C, ?_, hC0, hAC0, rfl⟩
          rw [hAC, mem_center_triangularIdealSubring_iff]
          refine ⟨?_, ?_, fun m ↦ ?_, hz'N⟩
          · change A.1.fst * ((cz : R) * (z' : R)) ∈ Subring.center R
            rw [← mul_assoc]
            exact Subring.mul_mem _ h_acz_cent z'.2
          · change A.1.thd * ((cz : R) * (z' : R)) ∈ Subring.center R
            rw [← mul_assoc]
            exact Subring.mul_mem _ h_bcz_cent z'.2
          · simp only [mkTriangularIdealElem]
            change (A.1.fst * ((cz : R) * (z' : R)) - A.1.thd * ((cz : R) * (z' : R))) • m = 0
            have hfac : A.1.fst * ((cz : R) * (z' : R)) - A.1.thd * ((cz : R) * (z' : R)) =
                (z' : R) * (A.1.fst * (cz : R) - A.1.thd * (cz : R)) := by
              rw [← mul_assoc, ← mul_assoc, ← sub_mul, Subring.mem_center_iff.mp z'.2]
            have hzdm : ((z : R) * (A.1.fst * (c : R) - A.1.thd * (c : R))) • m = 0 :=
              (mem_annIdealMod_iff M).mp hzdiff_ann m
            rw [hfac, h_diff_cz, mul_smul, hzdm, smul_zero]
    · rw [mem_annRingTwoSidedIdeal_iff, not_forall] at haJ
      obtain ⟨m', hm'⟩ := haJ
      rw [not_imp] at hm'
      obtain ⟨hm'N, ham'0⟩ := hm'
      by_cases ham'N : A.1.fst • m' ∈ centralAnnSubmodule R M I
      · let C := mkTriangularDiagElem M I 0 m'
        have hC : C ∈ Subring.center (triangularIdealSubring R M I) :=
          center_mkTriangularDiag_of_mem_N I (Subring.zero_mem _) hm'N
        have hAC : A * C = mkTriangularDiagElem M I 0 (A.1.fst • m') := by
          ext
          · simp [C, mkTriangularDiagElem]
          · change A.1.fst • m' + MulOpposite.op (0 : R) • A.1.snd = A.1.fst • m'
            simp
          · simp [C, mkTriangularDiagElem]
        have hAC0 : A * C ≠ 0 := by
          rw [hAC]
          exact fun h0 ↦ ham'0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.snd) h0)
        have hC0 : C ≠ 0 := fun h0 ↦ hAC0 (by rw [h0, mul_zero])
        refine ⟨C, hC, A * C, ?_, hC0, hAC0, rfl⟩
        rw [hAC]
        exact center_mkTriangularDiag_of_mem_N I (Subring.zero_mem _) ham'N
      · have ham'_ne : A.1.fst • m' ≠ 0 :=
          fun h0 ↦ ham'N (h0 ▸ (centralAnnSubmodule R M I).zero_mem)
        obtain ⟨z, hzN, hzam'0⟩ := (isEssential_iff_forall_ne_zero _).mp h2 (A.1.fst • m') ham'_ne
        let C := mkTriangularDiagElem M I 0 (z • m')
        have hC : C ∈ Subring.center (triangularIdealSubring R M I) :=
          center_mkTriangularDiag_of_mem_N I (Subring.zero_mem _)
            ((centralAnnSubmodule R M I).smul_mem z hm'N)
        have hAC : A * C = mkTriangularDiagElem M I 0 (z • (A.1.fst • m')) := by
          ext
          · simp [C, mkTriangularDiagElem]
          · change A.1.fst • ((z : R) • m') + MulOpposite.op (0 : R) • A.1.snd =
              (z : R) • (A.1.fst • m')
            rw [MulOpposite.op_zero, zero_smul, add_zero, ← mul_smul, ← mul_smul,
              Subring.mem_center_iff.mp z.2 A.1.fst]
          · simp [C, mkTriangularDiagElem]
        have hAC0 : A * C ≠ 0 := by
          rw [hAC]
          exact fun h0 ↦ hzam'0 (congrArg (fun u : triangularIdealSubring R M I ↦ u.1.snd) h0)
        have hC0 : C ≠ 0 := fun h0 ↦ hAC0 (by rw [h0, mul_zero])
        refine ⟨C, hC, A * C, ?_, hC0, hAC0, rfl⟩
        rw [hAC]
        exact center_mkTriangularDiag_of_mem_N I (Subring.zero_mem _) hzN

/-- Theorem 1.2 (for `K = K(R, M, I)`): For a ring `R`, a nontrivial `R`-`R`-bimodule `M` central
over `Z(R)`, and a two-sided ideal `I` of `R`, the subring `K(R, M, I)` of `T(R, M)` is
centrally essential if and only if `\mathrm{Ann}_I M ∩ Z(R) ≤_e I_{Z(R)}`,
`J ∩ Z(R) ≤_e J_{Z(R)}`, and `N ≤_e M_{Z(R)}`. -/
theorem isCentrallyEssential_triangularIdealSubring_iff (I : TwoSidedIdeal R) :
    IsCentrallyEssential (triangularIdealSubring R M I) ↔
      IsEssential (annIdealMod M I ⊓ centerSubmodule I) ∧
      IsEssential (annIdealCenter R M I) ∧
      IsEssential (centralAnnSubmodule R M I) := by
  constructor
  · intro hK
    exact ⟨forward_cond1_ideal I hK, forward_cond1_ann I hK, forward_cond2 I hK⟩
  · rintro ⟨h1a, h1b, h2⟩
    exact ⟨nontrivial_triangularIdealSubring I, fun _ hA ↦ backward_central_step I h1a h1b h2 hA⟩

/-- Theorem 1.2 (for unital subrings `K ≤ T(R, M)` containing `e₁₂(M)` and diagonal scalar
matrices): `K` is centrally essential if and only if `K = K(R, M, I)` where `I` is the two-sided
ideal `{ a - b | (a, m; 0, b) ∈ K ∧ ∀ m₀ ∈ Z(M), m₀ · (a - b) = 0 }`, and conditions (1) and (2)
hold. -/
theorem isCentrallyEssential_subring_upperTriangular2_iff
    (K : Subring (UpperTriangular2 R M))
    (hoff : ∀ m : M, (⟨0, m, 0⟩ : UpperTriangular2 R M) ∈ K)
    (hdiag : ∀ r : R, (⟨r, 0, r⟩ : UpperTriangular2 R M) ∈ K) :
    IsCentrallyEssential K ↔
      ∃ I : TwoSidedIdeal R,
        K = triangularIdealSubring R M I ∧
        (∀ x : R, x ∈ I ↔ (∃ a b : R, ∃ m : M,
          (⟨a, m, b⟩ : UpperTriangular2 R M) ∈ K ∧ a - b = x) ∧
          ∀ m₀ ∈ centralModuleProjection K, MulOpposite.op x • m₀ = 0) ∧
        IsEssential (annIdealMod M I ⊓ centerSubmodule I) ∧
        IsEssential (annIdealCenter R M I) ∧
        IsEssential (centralAnnSubmodule R M I) := by
  have hK_eq : ∃ I₀ : TwoSidedIdeal R, K = triangularIdealSubring R M I₀ := by
    let S : Set R := {x : R | (⟨x, 0, 0⟩ : UpperTriangular2 R M) ∈ K}
    let I₀ : TwoSidedIdeal R := TwoSidedIdeal.mk' S
      (by
        change (⟨0, 0, 0⟩ : UpperTriangular2 R M) ∈ K
        exact K.zero_mem)
      (fun {a b} ha hb ↦ by
        change (⟨a + b, 0, 0⟩ : UpperTriangular2 R M) ∈ K
        have : (⟨a + b, 0, 0⟩ : UpperTriangular2 R M) = ⟨a, 0, 0⟩ + ⟨b, 0, 0⟩ := by ext <;> simp
        rw [this]
        exact K.add_mem ha hb)
      (fun {a} ha ↦ by
        change (⟨-a, 0, 0⟩ : UpperTriangular2 R M) ∈ K
        have : (⟨-a, 0, 0⟩ : UpperTriangular2 R M) = -⟨a, 0, 0⟩ := by ext <;> simp
        rw [this]
        exact K.neg_mem ha)
      (fun {a b} hb ↦ by
        change (⟨a * b, 0, 0⟩ : UpperTriangular2 R M) ∈ K
        have : (⟨a * b, 0, 0⟩ : UpperTriangular2 R M) = ⟨a, 0, a⟩ * ⟨b, 0, 0⟩ := by ext <;> simp
        rw [this]
        exact K.mul_mem (hdiag a) hb)
      (fun {a b} ha ↦ by
        change (⟨a * b, 0, 0⟩ : UpperTriangular2 R M) ∈ K
        have : (⟨a * b, 0, 0⟩ : UpperTriangular2 R M) = ⟨a, 0, 0⟩ * ⟨b, 0, b⟩ := by ext <;> simp
        rw [this]
        exact K.mul_mem ha (hdiag b))
    refine ⟨I₀, ?_⟩
    ext x
    simp only [mem_triangularIdealSubring_iff, I₀, TwoSidedIdeal.mem_mk', S, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hdecomp : (⟨x.fst - x.thd, 0, 0⟩ : UpperTriangular2 R M) =
          x - ⟨x.thd, 0, x.thd⟩ - ⟨0, x.snd, 0⟩ := by ext <;> simp
      rw [hdecomp]
      exact K.sub_mem (K.sub_mem hx (hdiag x.thd)) (hoff x.snd)
    · intro hx
      have hdecomp : x = ⟨x.fst - x.thd, 0, 0⟩ + ⟨x.thd, 0, x.thd⟩ + ⟨0, x.snd, 0⟩ := by
        ext <;> simp
      rw [hdecomp]
      exact K.add_mem (K.add_mem hx (hdiag x.thd)) (hoff x.snd)
  obtain ⟨I₀, rfl⟩ := hK_eq
  rw [isCentrallyEssential_triangularIdealSubring_iff]
  constructor
  · rintro ⟨h1a, h1b, h2⟩
    refine ⟨I₀, rfl, fun x ↦ ⟨fun hxI ↦ ⟨⟨x, 0, 0, by simp [hxI], sub_zero x⟩, ?_⟩, ?_⟩,
      h1a, h1b, h2⟩
    · rintro m₀ ⟨a, b, hmem, hc⟩
      have hm₀_N := ((mem_center_triangularIdealSubring_iff I₀ ⟨⟨a, m₀, b⟩, hmem⟩).mp hc).2.2.2
      exact ((mem_centralAnnSubmodule_iff R M).mp hm₀_N).1 x hxI
    · rintro ⟨⟨a, b, m, hmem, rfl⟩, _⟩
      exact hmem
  · rintro ⟨I, hKI, _, h1a, h1b, h2⟩
    have hIeq : I₀ = I := by
      ext x
      have hx_iff := SetLike.ext_iff.mp hKI ⟨x, 0, 0⟩
      simpa using hx_iff
    subst hIeq
    exact ⟨h1a, h1b, h2⟩

end Theorem12

end Papers.arxiv_2606_04726
