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

public import Papers.arxiv_2606_04726.TriangularMatrix

/-!
# Specializations to Commutative Rings, Domains, Fields, and Trivial Extensions

This module formalizes Corollaries 1.3, 1.4, 1.5, and 1.6 of Lyubimtsev and Tuganbaev
(`arXiv:2606.04726`), specializing Theorem 1.2 to commutative rings, commutative domains, fields,
and trivial square-zero extensions `TrivSqZeroExt R M`.

## Main declarations

- `Papers.arxiv_2606_04726.isCentrallyEssential_triangularIdealSubring_commRing_iff`:
  Corollary 1.3 for commutative rings `R`.
- `Papers.arxiv_2606_04726.isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot`,
  `Papers.arxiv_2606_04726.isCentrallyEssential_triangularIdealSubring_domain_iff`:
  Corollary 1.4 for commutative domains `R`, including the `I = ⊥` boundary refinement.
- `Papers.arxiv_2606_04726.commRing_triangularIdealSubring_of_field`: Corollary 1.5 showing that
  `K(R, M, I)` is commutative whenever `R` is a field and `K(R, M, I)` is centrally essential.
- `Papers.arxiv_2606_04726.isCentrallyEssential_trivSqZeroExt_iff`: Corollary 1.6 characterizing
  when the trivial extension `TrivSqZeroExt R M` is centrally essential.

## Source correspondence

- `LyubTug26_On_Centrally_Essential_Formal_Triangular_Matrix_Rings.tex` (`arXiv:2606.04726`):
  - Corollary 1.3 (Section 1, p. 2):
    `isCentrallyEssential_triangularIdealSubring_commRing_iff`.
  - Corollary 1.4 (Section 1, p. 2):
    `isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot`,
    `isCentrallyEssential_triangularIdealSubring_domain_iff`.
  - Corollary 1.5 (Section 1, p. 2):
    `commRing_triangularIdealSubring_of_field`.
  - Corollary 1.6 (Section 1, p. 3):
    `isCentrallyEssential_trivSqZeroExt_iff`.

## Implementation notes

- Corollary 1.4 (`arXiv:2606.04726`, Section 1, p. 2) states that over a commutative domain `R`,
  `K` is centrally essential iff `\mathrm{Ann}_I M ≠ 0` and `\mathrm{Ann}_M I ≤_e M`. When `I = ⊥`,
  `\mathrm{Ann}_I M = 0` while `K ≅ R ⋉ M` is commutative and centrally essential (`0 ≤_e 0` holds
  vacuously). `isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot` establishes the
  stated equivalence for `I ≠ ⊥`, and `isCentrallyEssential_triangularIdealSubring_domain_iff`
  gives the unconditional equivalence
  `(I = ⊥ ∨ annIdealMod M I ≠ ⊥) ∧ IsEssential (annModIdeal M I)`.
-/

public section

namespace Papers.arxiv_2606_04726

/-! ### 1. Corollary 1.3: Commutative base rings -/

section CommutativeCorollaries

variable {R M : Type*} [CommRing R] [AddCommGroup M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] [IsCentralScalar R M]

private lemma centerSubmodule_eq_top (I : TwoSidedIdeal R) :
    centerSubmodule I = ⊤ := by
  ext x
  simp only [mem_centerSubmodule_iff, Submodule.mem_top, iff_true]
  rw [Subring.mem_center_iff]
  intro r
  exact mul_comm r (x : R)

private lemma centralizerSubmodule_eq_top :
    centralizerSubmodule R M = ⊤ := by
  ext m
  simp only [mem_centralizerSubmodule_iff, Submodule.mem_top, iff_true]
  intro r
  exact op_smul_eq_smul r m

/-- Corollary 1.3: Over a commutative ring `R`, the subring `K = K(R, M, I)` is centrally
essential if and only if `\mathrm{Ann}_I M ≤_e I` and `\mathrm{Ann}_M I ≤_e M`. -/
theorem isCentrallyEssential_triangularIdealSubring_commRing_iff [Nontrivial M]
    (I : TwoSidedIdeal R) :
    IsCentrallyEssential (triangularIdealSubring R M I) ↔
      IsEssential (annIdealMod M I) ∧ IsEssential (annModIdeal M I) := by
  rw [isCentrallyEssential_triangularIdealSubring_iff, centerSubmodule_eq_top I,
    inf_top_eq, centralAnnSubmodule_def, centralizerSubmodule_eq_top, inf_top_eq,
    annIdealCenter_def, centerSubmodule_eq_top]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, isEssential_top, h2⟩⟩

end CommutativeCorollaries

/-! ### 2. Corollary 1.4: Commutative domains -/

section DomainCorollaries

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Nontrivial M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] [IsCentralScalar R M]

/-- Corollary 1.4 (for nonzero ideals `I ≠ ⊥`): Over a commutative domain `R`, for any nonzero
ideal `I`, the subring `K = K(R, M, I)` is centrally essential if and only if
`\mathrm{Ann}_I M ≠ ⊥` and `\mathrm{Ann}_M I ≤_e M`. -/
theorem isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) :
    IsCentrallyEssential (triangularIdealSubring R M I) ↔
      annIdealMod M I ≠ ⊥ ∧ IsEssential (annModIdeal M I) := by
  rw [isCentrallyEssential_triangularIdealSubring_commRing_iff]
  have hI' : I.asIdeal ≠ ⊥ := fun h0 ↦ hI (by
    ext x
    have := Ideal.ext_iff.mp h0 x
    simpa [TwoSidedIdeal.mem_asIdeal] using this)
  let A : Submodule R I.asIdeal :=
    { carrier := {x : I.asIdeal | ∀ m : M, (x : R) • m = 0}
      add_mem' := fun hx hy m ↦ by
        change ((_ : R) + (_ : R)) • m = 0
        rw [add_smul, hx m, hy m, add_zero]
      zero_mem' := by
        intro m
        change (0 : R) • m = 0
        exact zero_smul R m
      smul_mem' := fun r _ hx m ↦ by
        change (r * (_ : R)) • m = 0
        rw [mul_smul, hx m, smul_zero] }
  have hA_iff : IsEssential (annIdealMod M I) ↔ IsEssential A := by
    rw [isEssential_iff_forall_ne_zero, isEssential_iff_forall_ne_zero]
    constructor
    · intro h ⟨x, hxI⟩ hx0
      obtain ⟨z, hzA, hz0⟩ := h ⟨x, hxI⟩ (fun h0 ↦ hx0 (Subtype.ext (congrArg Subtype.val h0)))
      refine ⟨(z : R), hzA, fun h0 ↦ hz0 (Subtype.ext (congrArg Subtype.val h0))⟩
    · intro h ⟨x, hxI⟩ hx0
      obtain ⟨r, hrA, hr0⟩ := h ⟨x, hxI⟩ (fun h0 ↦ hx0 (Subtype.ext (congrArg Subtype.val h0)))
      let z : Subring.center R := ⟨r, Subring.mem_center_iff.mpr fun s ↦ mul_comm s r⟩
      refine ⟨z, hrA, fun h0 ↦ hr0 (Subtype.ext (congrArg Subtype.val h0))⟩
  have hA_ne : annIdealMod M I ≠ ⊥ ↔ A ≠ ⊥ := by
    constructor
    · intro hne hbot
      apply hne
      ext ⟨x, hxI⟩
      have := SetLike.ext_iff.mp hbot ⟨x, hxI⟩
      simpa [A, Subtype.ext_iff] using this
    · intro hne hbot
      apply hne
      ext ⟨x, hxI⟩
      have := SetLike.ext_iff.mp hbot ⟨x, hxI⟩
      simpa [A, Subtype.ext_iff] using this
  rw [hA_iff, isEssential_iff_ne_bot_of_isDomain hI' A, ← hA_ne]

/-- Corollary 1.4 (unconditional across all ideals `I`, including `I = ⊥`): Over a commutative
domain `R`, the subring `K = K(R, M, I)` is centrally essential if and only if
`(I = ⊥ ∨ \mathrm{Ann}_I M ≠ ⊥)` and `\mathrm{Ann}_M I ≤_e M`. -/
theorem isCentrallyEssential_triangularIdealSubring_domain_iff (I : TwoSidedIdeal R) :
    IsCentrallyEssential (triangularIdealSubring R M I) ↔
      (I = ⊥ ∨ annIdealMod M I ≠ ⊥) ∧ IsEssential (annModIdeal M I) := by
  by_cases hI : I = ⊥
  · subst hI
    rw [isCentrallyEssential_triangularIdealSubring_commRing_iff]
    have hbot : IsEssential (annIdealMod M (⊥ : TwoSidedIdeal R)) := by
      rw [isEssential_iff_forall_ne_zero]
      intro ⟨x, hx⟩ hx0
      exfalso
      apply hx0
      ext
      exact hx
    simp [hbot]
  · rw [isCentrallyEssential_triangularIdealSubring_domain_iff_of_ne_bot hI]
    simp [hI]

/-- Explicit counterexample to the unguarded statement of Corollary 1.4 at `I = ⊥`: for the
commutative domain `ℤ` and symmetric bimodule `ℤ`, `K(ℤ, ℤ, ⊥)` is centrally essential whereas
`\mathrm{Ann}_{\⊥} \mathbb{Z} = \⊥`. -/
theorem erratum_corollary14_counterexample :
    IsCentrallyEssential (triangularIdealSubring ℤ ℤ ⊥) ∧
      annIdealMod ℤ (⊥ : TwoSidedIdeal ℤ) = ⊥ := by
  refine ⟨(isCentrallyEssential_triangularIdealSubring_domain_iff (⊥ : TwoSidedIdeal ℤ)).mpr
    ⟨Or.inl rfl, ?_⟩, ?_⟩
  · rw [isEssential_iff_forall_ne_zero]
    intro m hm0
    refine ⟨1, ?_, by simpa using hm0⟩
    rw [mem_annModIdeal_iff]
    intro x hx
    rw [TwoSidedIdeal.mem_bot] at hx
    subst hx
    simp
  · ext ⟨x, hx⟩
    subst hx
    simp [Subtype.ext_iff]

end DomainCorollaries

/-! ### 3. Corollary 1.5: Fields -/

section FieldCorollary

variable {R M : Type*} [Field R] [AddCommGroup M] [Nontrivial M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- Corollary 1.5: If `R` is a field and `K = K(R, M, I)` is centrally essential, then `K` is
commutative (without needing any prior central-scalar hypothesis on `M`). -/
theorem commRing_triangularIdealSubring_of_field (I : TwoSidedIdeal R)
    (hK : IsCentrallyEssential (triangularIdealSubring R M I)) :
    ∀ x y : triangularIdealSubring R M I, x * y = y * x := by
  have hI : I = ⊥ := by
    by_contra hIne
    have hI_top : I = ⊤ := by
      rw [eq_top_iff]
      intro r _
      have hex : ∃ x ∈ I, x ≠ (0 : R) := by
        by_contra hall
        push Not at hall
        apply hIne
        ext x
        simp only [TwoSidedIdeal.mem_bot]
        exact ⟨hall x, fun h0 ↦ h0 ▸ I.zero_mem⟩
      obtain ⟨x, hxI, hx0⟩ := hex
      have h1I : (1 : R) ∈ I := by
        simpa [inv_mul_cancel₀ hx0] using I.mul_mem_left x⁻¹ x hxI
      simpa using I.mul_mem_left r 1 h1I
    subst hI_top
    have htop : triangularIdealSubring R M ⊤ = ⊤ := by
      ext x
      simp
    rw [htop] at hK
    have hUT : IsCentrallyEssential (UpperTriangular2 R M) :=
      (isCentrallyEssential_congr (Subring.topEquiv (R := UpperTriangular2 R M))).mp hK
    exact not_isCentrallyEssential_upperTriangular2 hUT
  subst hI
  have hop_eq : ∀ r : R, ∀ m : M, MulOpposite.op r • m = r • m := by
    intro r m
    by_cases hm0 : m = 0
    · subst hm0
      rw [smul_zero, smul_zero]
    · let K := triangularIdealSubring R M ⊥
      let A : K := ⟨⟨0, m, 0⟩, by
        rw [mem_triangularIdealSubring_iff, sub_self]
        exact TwoSidedIdeal.zero_mem _⟩
      have hA : A ≠ 0 := fun h0 ↦ hm0 (congrArg (fun u : K ↦ u.1.snd) h0)
      obtain ⟨B, -, -, hAB_cent, hAB_ne⟩ := hK.exists_center_mul_mem_center hA
      have hAB_val : (A * B).1 = ⟨0, MulOpposite.op B.1.thd • m, 0⟩ := by
        ext <;> simp [A]
      have hb_ne : B.1.thd ≠ 0 := by
        intro hb0
        apply hAB_ne
        ext
        · simp [hAB_val]
        · simp [hAB_val, hb0]
        · simp [hAB_val]
      let Dr : K := ⟨⟨r, 0, r⟩, by
        rw [mem_triangularIdealSubring_iff, sub_self]
        exact TwoSidedIdeal.zero_mem _⟩
      have hcomm := Subring.mem_center_iff.mp hAB_cent Dr
      have hcomm_snd := congrArg (fun u : K ↦ u.1.snd) hcomm
      have hr_comm : MulOpposite.op r • (MulOpposite.op B.1.thd • m) =
          r • (MulOpposite.op B.1.thd • m) := by
        have h' : r • (MulOpposite.op B.1.thd • m) =
            MulOpposite.op r • (MulOpposite.op B.1.thd • m) := by
          simpa [Dr, hAB_val] using hcomm_snd
        exact h'.symm
      have hleft : MulOpposite.op B.1.thd⁻¹ •
          MulOpposite.op r • (MulOpposite.op B.1.thd • m) = MulOpposite.op r • m := by
        rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
          mul_left_comm B.1.thd r B.1.thd⁻¹, mul_inv_cancel₀ hb_ne, mul_one]
      have hright : MulOpposite.op B.1.thd⁻¹ •
          (r • (MulOpposite.op B.1.thd • m)) = r • m := by
        rw [← smul_comm r (MulOpposite.op B.1.thd⁻¹), ← mul_smul, ← MulOpposite.op_mul,
          mul_inv_cancel₀ hb_ne, MulOpposite.op_one, one_smul]
      exact hleft.symm.trans ((congrArg (MulOpposite.op B.1.thd⁻¹ • ·) hr_comm).trans hright)
  intro x y
  ext
  · exact mul_comm x.1.fst y.1.fst
  · have hx_eq : x.1.fst = x.1.thd := sub_eq_zero.mp x.2
    have hy_eq : y.1.fst = y.1.thd := sub_eq_zero.mp y.2
    change x.1.fst • y.1.snd + MulOpposite.op y.1.thd • x.1.snd =
      y.1.fst • x.1.snd + MulOpposite.op x.1.thd • y.1.snd
    rw [← hx_eq, ← hy_eq, hop_eq y.1.fst x.1.snd, hop_eq x.1.fst y.1.snd, add_comm]
  · exact mul_comm x.1.thd y.1.thd

end FieldCorollary

/-! ### 4. Corollary 1.6: Trivial extensions `TrivSqZeroExt R M` -/

section TrivialExtensionCorollary

variable {R M : Type*} [Ring R] [AddCommGroup M] [Nontrivial M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsCenterCentral R M]

/-- Corollary 1.6: The trivial extension `\Lambda = R \ltimes M` (`TrivSqZeroExt R M`) is
centrally essential if and only if `J ∩ Z(R) ≤_e J_{Z(R)}` and `C_R(M) ≤_e M_{Z(R)}`, where
`J = \mathrm{Ann}_R(C_R(M))`. -/
theorem isCentrallyEssential_trivSqZeroExt_iff :
    IsCentrallyEssential (TrivSqZeroExt R M) ↔
      IsEssential (annIdealCenter R M ⊥) ∧ IsEssential (centralizerSubmodule R M) := by
  rw [isCentrallyEssential_congr (trivSqZeroExtEquivDiagonalSubring R M), diagonalSubring_def,
    isCentrallyEssential_triangularIdealSubring_iff]
  have h1 : IsEssential (annIdealMod M (⊥ : TwoSidedIdeal R) ⊓ centerSubmodule ⊥) := by
    rw [isEssential_iff_forall_ne_zero]
    intro ⟨x, hx⟩ hx0
    exfalso
    apply hx0
    ext
    exact hx
  have h2 : centralAnnSubmodule R M ⊥ = centralizerSubmodule R M := by
    have hann_top : annModIdeal M (⊥ : TwoSidedIdeal R) = ⊤ := by
      ext m
      simp only [mem_annModIdeal_iff, TwoSidedIdeal.mem_bot, forall_eq, MulOpposite.op_zero,
        zero_smul, Submodule.mem_top]
    rw [centralAnnSubmodule_def, hann_top, top_inf_eq]
  rw [h2]
  exact ⟨fun ⟨_, hJ, hC⟩ ↦ ⟨hJ, hC⟩, fun ⟨hJ, hC⟩ ↦ ⟨h1, hJ, hC⟩⟩

end TrivialExtensionCorollary

end Papers.arxiv_2606_04726
