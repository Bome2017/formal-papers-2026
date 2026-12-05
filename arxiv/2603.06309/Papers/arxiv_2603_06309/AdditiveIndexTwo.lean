module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v2), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06309.AdditiveInner
public import Papers.arxiv_2603_06309.EuclideanSymplecticDuals

/-!
# Index-2 Additive Constacyclic Codes and Their Duals

Formalization of Section 8 of Abdukhalikov and Verma, *Quasi-twisted codes and their connection
with additive constacyclic codes over finite fields* (`arXiv:2603.06309v2`), in Lean under
standard Lean axioms.

## Main declarations

* `scaledPhiBasis2`, `additiveGenPairCode`, `additiveLowerGenPairCode`,
  `mem_additiveGenPairCode_iff`, `mem_additiveLowerGenPairCode_iff`,
  `additiveGenPairCode_eq_closure`, `additiveLowerGenPairCode_eq_closure`,
  `exists_isCanonicalGenPair_additiveCode` (Theorem 8.2),
  `additiveGenPairCode_eq_gcd_factorization`,
  `additiveGenPairCode_eq_closure_gcd_factorization` (Remark 8.2).
* `symplecticInnerAdditive`, `symplecticDualAdditive`,
  `isAdditiveConstacyclicCode_symplecticDualAdditive`, `mem_symplecticDualAdditive_iff`,
  `symplecticDualAdditive_additiveCodeMapPhi2` (Remark 8.3),
  `symplecticDualAdditive_additiveGenPairCode` (Corollary 8.3),
  `evalInvCQuot`, `X_pow_natDegree_mul_evalInvCQuot`,
  `symplecticSelfOrthogonal_additiveGenPairCode_iff` (Corollary 8.4).
* `traceEuclideanInner_phiBasis2_of_isAlmostSelfDualBasisWith`,
  `traceEuclideanDual_additiveCodeMapPhi2_of_isAlmostSelfDualBasisWith`,
  `exists_isAlmostSelfDualBasis_fin_two_traceEuclideanDual`,
  `exists_isAlmostSelfDualBasis_nonsquare_fin_two_traceEuclideanDual` (Theorem 8.6),
  `traceEuclideanDual_additiveGenPairCode_of_isAlmostSelfDualBasisWith` (Corollary 8.7),
  `traceEuclideanInner_phiBasis2_of_isSelfDualBasis`,
  `traceEuclideanDual_additiveCodeMapPhi2_of_isSelfDualBasis` (Theorem 8.8),
  `traceEuclideanDual_additiveGenPairCode_of_isSelfDualBasis` (Corollary 8.9).
* `traceHermitianInner_phiBasis2_of_diag`,
  `traceHermitianDual_additiveCodeMapPhi2_of_diag` (Theorem 8.12),
  `traceHermitianDual_additiveGenPairCode_of_diag` (Corollary 8.13),
  `traceHermitianInner_phiBasis2_of_char_two`,
  `traceHermitianDual_additiveCodeMapPhi2_of_char_two` (Theorem 8.14),
  `traceHermitianDual_additiveGenPairCode_of_char_two` (Corollary 8.15).

## Source correspondence

* Section 8: Theorem 8.2, Remark 8.2, Remark 8.3, Corollaries 8.3 and 8.4, Theorem 8.6,
  Corollary 8.7, Theorem 8.8, Corollary 8.9, Equation (8.2), Theorem 8.12, Corollary 8.13,
  Theorem 8.14, Corollary 8.15.
-/

public section

open Finset Polynomial TauCeti Module

namespace Papers.arxiv_2603_06309

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot
local notation "QTCode2" => QuasiTwistedCode2

private lemma phiBasis2_eq_phiBasis {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F) (g : CQuot F m lam × CQuot F m lam) :
    phiBasis2 w m lam g = phiBasis w m lam (prodEquivFinTwo (CQuot F m lam) g) := by
  rw [phiBasis2_apply, phiBasis_apply, Fin.sum_univ_two]
  simp

private lemma castCQuot_symm_cancel {R : Type*} [CommRing R] (m : ℕ) {a b : R} (h : a = b)
    (z : CQuot R m a) : castCQuot m h.symm (castCQuot m h z) = z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [castCQuot_toConstacyclicQuot, castCQuot_toConstacyclicQuot]

private lemma castCQuot_self {R : Type*} [CommRing R] (m : ℕ) {a : R} (h : a = a)
    (z : CQuot R m a) : castCQuot m h z = z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact castCQuot_toConstacyclicQuot m h f

private lemma map_phiBasis2_toAddSubgroup {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (w : Module.Basis (Fin 2) F E) (m : ℕ) (mu : F) (C : QTCode2 F m mu) :
    ((C.restrictScalars F).map (phiBasis2 w m mu).toLinearMap).toAddSubgroup =
      additiveCodeMapPhi2 w m mu C := by
  ext f
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_map, mem_additiveCodeMapPhi2]
  rfl

private lemma symplecticInnerQT2_antiSymm_one {F : Type*} [Field F] (m : ℕ) [NeZero m]
    (c d : CQuot F m 1 × CQuot F m 1) :
    symplecticInnerQT2 m 1 c (castCQuot m inv_one.symm d.1, castCQuot m inv_one.symm d.2) =
      -symplecticInnerQT2 m 1 d (castCQuot m inv_one.symm c.1, castCQuot m inv_one.symm c.2) := by
  simp only [symplecticInnerQT2_apply]
  have hswap : ∀ (a b : CQuot F m 1),
      euclideanInnerQuot m 1 a (castCQuot m inv_one.symm b) =
        euclideanInnerQuot m 1 b (castCQuot m inv_one.symm a) := fun a b ↦ by
    rw [euclideanInnerQuot_eq_dotProduct, euclideanInnerQuot_eq_dotProduct, dotProduct_comm]
    congr 1 <;> ext i <;>
      simp only [constacyclicQuotEquivFun_apply, polyToCodeword_apply, reprPoly_castCQuot]
  rw [hswap c.1 d.2, hswap c.2 d.1]
  ring

/-! #### Scaled basis isomorphism, generator-pair additive codes, and structure -/

section ScaledPhiBasis

variable {F E : Type*} [Field F] [CommRing E] [Algebra F E]

/-- Index-`2` `F`-linear isomorphism `CQuot F m mu × CQuot F m mu ≃ₗ[F] CQuot E m (algebraMap
F E mu)` scaling the second basis vector `w 1` by `c ≠ 0`. -/
noncomputable def scaledPhiBasis2 (w : Module.Basis (Fin 2) F E) (m : ℕ) (mu c : F)
    (hc : c ≠ 0) :
    (CQuot F m mu × CQuot F m mu) ≃ₗ[F] CQuot E m (algebraMap F E mu) :=
  phiBasis2 (w.unitsSMul ![1, Units.mk0 c hc]) m mu

/-- Definitional expansion of `scaledPhiBasis2`. -/
theorem scaledPhiBasis2_def (w : Module.Basis (Fin 2) F E) (m : ℕ) (mu c : F) (hc : c ≠ 0) :
    scaledPhiBasis2 w m mu c hc = phiBasis2 (w.unitsSMul ![1, Units.mk0 c hc]) m mu := by
  rfl

/-- Pointwise evaluation of `scaledPhiBasis2`. -/
@[simp, grind =]
theorem scaledPhiBasis2_apply (w : Module.Basis (Fin 2) F E) (m : ℕ) (mu c : F) (hc : c ≠ 0)
    (x : CQuot F m mu × CQuot F m mu) :
    scaledPhiBasis2 w m mu c hc x =
      (w 0) • cquotAlgMap F E m mu x.1 + (c • w 1) • cquotAlgMap F E m mu x.2 := by
  change phiBasis2 (w.unitsSMul ![1, Units.mk0 c hc]) m mu x = _
  rw [phiBasis2_apply]
  simp [Basis.unitsSMul_apply]

/-- Scaling factor `1` recovers `phiBasis2`. -/
@[simp]
theorem scaledPhiBasis2_one (w : Module.Basis (Fin 2) F E) (m : ℕ) (mu : F) :
    scaledPhiBasis2 w m mu 1 one_ne_zero = phiBasis2 w m mu := by
  ext x; simp

/-- Expressing `scaledPhiBasis2` via `phiBasis2` with scaled second coordinate. -/
theorem scaledPhiBasis2_eq_phiBasis2_smul (w : Module.Basis (Fin 2) F E) (m : ℕ) (mu c : F)
    (hc : c ≠ 0) (x : CQuot F m mu × CQuot F m mu) :
    scaledPhiBasis2 w m mu c hc x = phiBasis2 w m mu (x.1, c • x.2) := by
  rw [scaledPhiBasis2_apply, phiBasis2_apply, cquotAlgMap_smul]
  congr 1
  rw [Algebra.smul_def c (w 1), mul_smul, smul_comm (algebraMap F E c), algebraMap_smul]

end ScaledPhiBasis

section GenPairAdditive

variable {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]

/-- Image under `phiBasis2 w m lam` of the upper-triangular generator-pair code
`codeOfGenPair m lam g₁₁ g₁₂ g₂₂`. -/
noncomputable def additiveGenPairCode (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (g₁₁ g₁₂ g₂₂ : F[X]) : AddSubgroup (CQuot E m (algebraMap F E lam)) :=
  additiveCodeMapPhi2 w m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂)

/-- Definitional expansion of `additiveGenPairCode`. -/
theorem additiveGenPairCode_def (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (g₁₁ g₁₂ g₂₂ : F[X]) :
    additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂ =
      additiveCodeMapPhi2 w m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂) := by
  rfl

/-- Image under `phiBasis2 w m lam` of the lower-triangular generator-pair code
`codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂`. -/
noncomputable def additiveLowerGenPairCode (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (f₁₁ f₂₁ f₂₂ : F[X]) : AddSubgroup (CQuot E m (algebraMap F E lam)) :=
  additiveCodeMapPhi2 w m lam (codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂)

/-- Definitional expansion of `additiveLowerGenPairCode`. -/
theorem additiveLowerGenPairCode_def (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (f₁₁ f₂₁ f₂₂ : F[X]) :
    additiveLowerGenPairCode w m lam f₁₁ f₂₁ f₂₂ =
      additiveCodeMapPhi2 w m lam (codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂) := by
  rfl

/-- `additiveGenPairCode` is an additive `lam`-constacyclic code. -/
theorem isAdditiveConstacyclicCode_additiveGenPairCode (w : Module.Basis (Fin 2) F E) (m : ℕ)
    (lam : F) (g₁₁ g₁₂ g₂₂ : F[X]) :
    IsAdditiveConstacyclicCode m lam (additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂) :=
  isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam _

/-- `additiveLowerGenPairCode` is an additive `lam`-constacyclic code. -/
theorem isAdditiveConstacyclicCode_additiveLowerGenPairCode (w : Module.Basis (Fin 2) F E)
    (m : ℕ) (lam : F) (f₁₁ f₂₁ f₂₂ : F[X]) :
    IsAdditiveConstacyclicCode m lam (additiveLowerGenPairCode w m lam f₁₁ f₂₁ f₂₂) :=
  isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam _

/-- Explicit membership characterization for `additiveGenPairCode`. -/
@[simp, grind =]
theorem mem_additiveGenPairCode_iff (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (g₁₁ g₁₂ g₂₂ : F[X]) {y : CQuot E m (algebraMap F E lam)} :
    y ∈ additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂ ↔
      ∃ u v : CQuot F m lam,
        cquotAlgMap F E m lam u *
            ((w 0) • cquotAlgMap F E m lam (toCQuot m lam g₁₁) +
              (w 1) • cquotAlgMap F E m lam (toCQuot m lam g₁₂)) +
          cquotAlgMap F E m lam v * ((w 1) • cquotAlgMap F E m lam (toCQuot m lam g₂₂)) = y := by
  rw [additiveGenPairCode_def, mem_additiveCodeMapPhi2]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, hx, rfl⟩
    obtain ⟨u, v, hx1, hx2⟩ := mem_codeOfGenPair_iff.mp hx
    refine ⟨u, v, ?_⟩
    rw [phiBasis2_apply, ← hx1, ← hx2, map_add, map_mul, map_mul, map_mul,
      mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_add, add_assoc]
  · rintro ⟨u, v, rfl⟩
    refine ⟨(u * toCQuot m lam g₁₁, u * toCQuot m lam g₁₂ + v * toCQuot m lam g₂₂),
      mem_codeOfGenPair_iff.mpr ⟨u, v, rfl, rfl⟩, ?_⟩
    rw [phiBasis2_apply, map_add, map_mul, map_mul, map_mul, mul_add, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, smul_add, add_assoc]

/-- Explicit membership characterization for `additiveLowerGenPairCode`. -/
@[simp, grind =]
theorem mem_additiveLowerGenPairCode_iff (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (f₁₁ f₂₁ f₂₂ : F[X]) {y : CQuot E m (algebraMap F E lam)} :
    y ∈ additiveLowerGenPairCode w m lam f₁₁ f₂₁ f₂₂ ↔
      ∃ u v : CQuot F m lam,
        cquotAlgMap F E m lam u * ((w 0) • cquotAlgMap F E m lam (toCQuot m lam f₁₁)) +
          cquotAlgMap F E m lam v *
            ((w 0) • cquotAlgMap F E m lam (toCQuot m lam f₂₁) +
              (w 1) • cquotAlgMap F E m lam (toCQuot m lam f₂₂)) = y := by
  rw [additiveLowerGenPairCode_def, mem_additiveCodeMapPhi2]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, hx, rfl⟩
    obtain ⟨u, v, hx1, hx2⟩ := mem_codeOfLowerGenPair_iff.mp hx
    refine ⟨u, v, ?_⟩
    rw [phiBasis2_apply, ← hx1, ← hx2, map_add, map_mul, map_mul, map_mul,
      mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_add, add_assoc]
  · rintro ⟨u, v, rfl⟩
    refine ⟨(u * toCQuot m lam f₁₁ + v * toCQuot m lam f₂₁, v * toCQuot m lam f₂₂),
      mem_codeOfLowerGenPair_iff.mpr ⟨u, v, rfl, rfl⟩, ?_⟩
    rw [phiBasis2_apply, map_add, map_mul, map_mul, map_mul, mul_add, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, smul_add, add_assoc]

/-- `additiveGenPairCode` is the `R`-module closure generated by `w 0 • g₁₁ + w 1 • g₁₂` and
`w 1 • g₂₂`. -/
theorem additiveGenPairCode_eq_closure (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (g₁₁ g₁₂ g₂₂ : F[X]) :
    additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂ =
      AddSubgroup.closure
        {y : CQuot E m (algebraMap F E lam) |
          ∃ r : CQuot F m lam,
            y = cquotAlgMap F E m lam r *
                ((w 0) • cquotAlgMap F E m lam (toCQuot m lam g₁₁) +
                  (w 1) • cquotAlgMap F E m lam (toCQuot m lam g₁₂)) ∨
              y = cquotAlgMap F E m lam r *
                ((w 1) • cquotAlgMap F E m lam (toCQuot m lam g₂₂))} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨u, v, rfl⟩ := (mem_additiveGenPairCode_iff w m lam g₁₁ g₁₂ g₂₂).mp hy
    exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨u, Or.inl rfl⟩)
      (AddSubgroup.subset_closure ⟨v, Or.inr rfl⟩)
  · rw [AddSubgroup.closure_le]
    rintro y ⟨r, rfl | rfl⟩ <;> rw [SetLike.mem_coe, mem_additiveGenPairCode_iff]
    · exact ⟨r, 0, by simp⟩
    · exact ⟨0, r, by simp⟩

/-- `additiveLowerGenPairCode` is the `R`-module closure generated by `w 0 • f₁₁` and
`w 0 • f₂₁ + w 1 • f₂₂`. -/
theorem additiveLowerGenPairCode_eq_closure (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F)
    (f₁₁ f₂₁ f₂₂ : F[X]) :
    additiveLowerGenPairCode w m lam f₁₁ f₂₁ f₂₂ =
      AddSubgroup.closure
        {y : CQuot E m (algebraMap F E lam) |
          ∃ r : CQuot F m lam,
            y = cquotAlgMap F E m lam r * ((w 0) • cquotAlgMap F E m lam (toCQuot m lam f₁₁)) ∨
              y = cquotAlgMap F E m lam r *
                ((w 0) • cquotAlgMap F E m lam (toCQuot m lam f₂₁) +
                  (w 1) • cquotAlgMap F E m lam (toCQuot m lam f₂₂))} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨u, v, rfl⟩ := (mem_additiveLowerGenPairCode_iff w m lam f₁₁ f₂₁ f₂₂).mp hy
    exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨u, Or.inl rfl⟩)
      (AddSubgroup.subset_closure ⟨v, Or.inr rfl⟩)
  · rw [AddSubgroup.closure_le]
    rintro y ⟨r, rfl | rfl⟩ <;> rw [SetLike.mem_coe, mem_additiveLowerGenPairCode_iff]
    · exact ⟨r, 0, by simp⟩
    · exact ⟨0, r, by simp⟩

/-- `additiveCodeMapPhi2 w m lam` is injective on `QTCode2 F m lam`. -/
theorem additiveCodeMapPhi2_injective (w : Module.Basis (Fin 2) F E) (m : ℕ) (lam : F) :
    Function.Injective (additiveCodeMapPhi2 w m lam) := by
  intro C₁ C₂ h
  ext c
  have hc := SetLike.ext_iff.mp h (phiBasis2 w m lam c)
  rw [mem_additiveCodeMapPhi2, mem_additiveCodeMapPhi2] at hc
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨d, hd, hd_eq⟩ := hc.mp ⟨c, h1, rfl⟩
    rwa [← (phiBasis2 w m lam).injective hd_eq]
  · obtain ⟨d, hd, hd_eq⟩ := hc.mpr ⟨c, h2, rfl⟩
    rwa [← (phiBasis2 w m lam).injective hd_eq]

end GenPairAdditive

section StructureAdditive

variable {F E : Type*} [Field F] [CommRing E] [Algebra F E]

/-- Uniqueness of canonical monic generators for `additiveGenPairCode`. -/
theorem additiveGenPairCode_eq_iff (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m] {lam : F}
    {g₁₁ g₁₂ g₂₂ g₁₁' g₁₂' g₂₂' : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂)
    (h' : IsCanonicalGenPair m lam g₁₁' g₁₂' g₂₂') (hg₁₁ : g₁₁.Monic) (hg₂₂ : g₂₂.Monic)
    (hg₁₁' : g₁₁'.Monic) (hg₂₂' : g₂₂'.Monic) :
    additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂ = additiveGenPairCode w m lam g₁₁' g₁₂' g₂₂' ↔
      g₁₁ = g₁₁' ∧ g₂₂ = g₂₂' ∧ g₁₂ = g₁₂' := by
  rw [additiveGenPairCode_def, additiveGenPairCode_def,
    (additiveCodeMapPhi2_injective w m lam).eq_iff]
  exact codeOfGenPair_eq_iff h h' hg₁₁ hg₂₂ hg₁₁' hg₂₂'

/-- Existence of canonical monic upper-triangular generators and `F`-dimension formula for every
additive `lam`-constacyclic code `C_A`. -/
theorem exists_isCanonicalGenPair_additiveCode (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m]
    {lam : F} (C_A : AddSubgroup (CQuot E m (algebraMap F E lam)))
    (hCA : IsAdditiveConstacyclicCode m lam C_A) :
    ∃ g₁₁ g₁₂ g₂₂ : F[X], g₁₁.Monic ∧ g₂₂.Monic ∧ IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂ ∧
      C_A = additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂ ∧
      Module.finrank F (additiveCodeSubmodule m lam C_A hCA) =
        2 * m - g₁₁.natDegree - g₂₂.natDegree := by
  let C := qtCode2OfAdditive w m lam C_A hCA
  obtain ⟨g₁₁, g₁₂, g₂₂, hg₁₁, hg₂₂, hcan, hC, hdim⟩ := exists_isCanonicalGenPair_and_finrank C
  have hCA_eq : C_A = additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂ := by
    rw [← additiveCodeMapPhi2_qtCode2OfAdditive w m lam C_A hCA]
    change additiveCodeMapPhi2 w m lam C = _
    rw [hC]; rfl
  refine ⟨g₁₁, g₁₂, g₂₂, hg₁₁, hg₂₂, hcan, hCA_eq, ?_⟩
  have hfin : Module.finrank F (additiveCodeSubmodule m lam C_A hCA) = Module.finrank F C := by
    have hback := finrank_additiveCodeSubmodule_mapPhi2 w m lam C
    have heq : additiveCodeMapPhi2 w m lam C = C_A :=
      additiveCodeMapPhi2_qtCode2OfAdditive w m lam C_A hCA
    let e : additiveCodeSubmodule m lam C_A hCA ≃ₗ[F]
        additiveCodeSubmodule m lam (additiveCodeMapPhi2 w m lam C)
          (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam C) :=
      { toFun := fun x ↦
          ⟨x.1,
            (mem_additiveCodeSubmodule _).mpr (heq.symm ▸ (mem_additiveCodeSubmodule _).mp x.2)⟩
        invFun := fun x ↦
          ⟨x.1, (mem_additiveCodeSubmodule _).mpr (heq ▸ (mem_additiveCodeSubmodule _).mp x.2)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, hback]
  rw [hfin, hdim]

/-- Common-gcd factorization of canonical generators inside `additiveGenPairCode` when `(m : F) ≠ 0`
and `lam ≠ 0`. -/
theorem additiveGenPairCode_eq_gcd_factorization [DecidableEq F] (w : Module.Basis (Fin 2) F E)
    {m : ℕ} [NeZero m] {lam : F} (hm : (m : F) ≠ 0) (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    let g := EuclideanDomain.gcd g₁₁ g₂₂
    let g₁₁' := g₁₁ / g
    let g₁₂' := g₁₂ / g
    let g₂₂' := g₂₂ / g
    g ∣ g₁₂ ∧
      additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂ =
        additiveGenPairCode w m lam (g * g₁₁') (g * g₁₂') (g * g₂₂') := by
  dsimp only
  obtain ⟨hg₁₁_dvd, hg₂₂_dvd, _, hcan_dvd⟩ := isCanonicalGenPair_iff.mp h
  let g := EuclideanDomain.gcd g₁₁ g₂₂
  have hg₁ : g ∣ g₁₁ := EuclideanDomain.gcd_dvd_left g₁₁ g₂₂
  have hg₂ : g ∣ g₂₂ := EuclideanDomain.gcd_dvd_right g₁₁ g₂₂
  have hg₁₂ : g ∣ g₁₂ :=
    (mul_dvd_X_pow_sub_C_mul_iff_gcd_dvd hm hlam hg₁₁_dvd hg₂₂_dvd).mp hcan_dvd
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_C (dvd_trans hg₁ hg₁₁_dvd)
  refine ⟨hg₁₂, ?_⟩
  rw [EuclideanDomain.mul_div_cancel' hg0 hg₁, EuclideanDomain.mul_div_cancel' hg0 hg₁₂,
    EuclideanDomain.mul_div_cancel' hg0 hg₂]

/-- Remark 8.2 (`\label{stca}` follow-up): for an additive cyclic code (`lam = 1`) over a finite
field `F` with `Nat.Coprime m (Nat.card F)` and basis `w 0 = α`, `w 1 = 1`, the canonical
generator gcd `g = gcd g₁₁ g₂₂` divides `g₁₂` and `additiveGenPairCode` is generated by
`α • (g * g₁₁') + (g * g₁₂')` and `g * g₂₂'`. -/
theorem additiveGenPairCode_eq_closure_gcd_factorization [Finite F] [DecidableEq F]
    (w : Module.Basis (Fin 2) F E) {α : E} (hw0 : w 0 = α) (hw1 : w 1 = 1) {m : ℕ} [NeZero m]
    (hm : Nat.Coprime m (Nat.card F)) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m (1 : F) g₁₁ g₁₂ g₂₂) :
    let g := EuclideanDomain.gcd g₁₁ g₂₂
    let g₁₁' := g₁₁ / g
    let g₁₂' := g₁₂ / g
    let g₂₂' := g₂₂ / g
    g ∣ g₁₂ ∧
      additiveGenPairCode w m 1 g₁₁ g₁₂ g₂₂ =
        AddSubgroup.closure
          {y : CQuot E m (algebraMap F E 1) |
            ∃ r : CQuot F m 1,
              y = cquotAlgMap F E m 1 r *
                  (α • cquotAlgMap F E m 1 (toCQuot m 1 (g * g₁₁')) +
                    cquotAlgMap F E m 1 (toCQuot m 1 (g * g₁₂'))) ∨
                y = cquotAlgMap F E m 1 r *
                  cquotAlgMap F E m 1 (toCQuot m 1 (g * g₂₂'))} := by
  dsimp only
  obtain ⟨hdvd, heq⟩ := additiveGenPairCode_eq_gcd_factorization w
    ((natCast_ne_zero_iff_coprime_card m).mpr hm) one_ne_zero h
  refine ⟨hdvd, ?_⟩
  rw [heq, additiveGenPairCode_eq_closure]
  simp only [hw0, hw1, one_smul]

/-- Explicit generator closure for `codeOfLowerGenPair` mapped through `scaledPhiBasis2`. -/
theorem map_scaledPhiBasis2_codeOfLowerGenPair_eq_closure (w : Module.Basis (Fin 2) F E)
    (m : ℕ) (mu c : F) (hc : c ≠ 0) (f₁₁ f₂₁ f₂₂ : F[X]) :
    (((codeOfLowerGenPair m mu f₁₁ f₂₁ f₂₂).restrictScalars F).map
        (scaledPhiBasis2 w m mu c hc).toLinearMap).toAddSubgroup =
      AddSubgroup.closure
        {y : CQuot E m (algebraMap F E mu) |
          ∃ r : CQuot F m mu,
            y = cquotAlgMap F E m mu r * ((w 0) • cquotAlgMap F E m mu (toCQuot m mu f₁₁)) ∨
              y = cquotAlgMap F E m mu r *
                ((w 0) • cquotAlgMap F E m mu (toCQuot m mu f₂₁) +
                  (c • w 1) • cquotAlgMap F E m mu (toCQuot m mu f₂₂))} := by
  apply le_antisymm
  · rintro y hy
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_map] at hy
    obtain ⟨⟨x₁, x₂⟩, hx, rfl⟩ := hy
    obtain ⟨u, v, hx1, hx2⟩ := mem_codeOfLowerGenPair_iff.mp hx
    change scaledPhiBasis2 w m mu c hc (x₁, x₂) ∈ _
    rw [scaledPhiBasis2_apply, ← hx1, ← hx2, map_add, map_mul, map_mul, map_mul, smul_add,
      ← mul_smul_comm, ← mul_smul_comm, ← mul_smul_comm, add_assoc, ← mul_add]
    exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨u, Or.inl rfl⟩)
      (AddSubgroup.subset_closure ⟨v, Or.inr rfl⟩)
  · rw [AddSubgroup.closure_le]
    rintro y ⟨r, rfl | rfl⟩
    · rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, Submodule.mem_map]
      refine ⟨(r * toCQuot m mu f₁₁, 0),
        mem_codeOfLowerGenPair_iff.mpr ⟨r, 0, by ring, by ring⟩, ?_⟩
      change scaledPhiBasis2 w m mu c hc (r * toCQuot m mu f₁₁, 0) = _
      rw [scaledPhiBasis2_apply]
      dsimp only
      rw [map_mul, map_zero (cquotAlgMap F E m mu), smul_zero, add_zero, ← mul_smul_comm]
    · rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, Submodule.mem_map]
      refine ⟨(r * toCQuot m mu f₂₁, r * toCQuot m mu f₂₂),
        mem_codeOfLowerGenPair_iff.mpr ⟨0, r, by ring, by ring⟩, ?_⟩
      change scaledPhiBasis2 w m mu c hc (r * toCQuot m mu f₂₁, r * toCQuot m mu f₂₂) = _
      rw [scaledPhiBasis2_apply]
      dsimp only
      rw [map_mul, map_mul, ← mul_smul_comm, ← mul_smul_comm, ← mul_add]

end StructureAdditive

/-! #### Symplectic inner product and symplectic duals on additive constacyclic codes -/

section SymplecticAdditive

variable {F E : Type*} [Field F] [CommRing E] [Algebra F E]

/-- Basis-dependent symplectic inner product on `CQuot E m (algebraMap F E lam) × CQuot E m
(algebraMap F E lam⁻¹)`. -/
noncomputable def symplecticInnerAdditive (w : Module.Basis (Fin 2) F E) (m : ℕ) [NeZero m]
    (lam : F) (g : CQuot E m (algebraMap F E lam))
    (f : CQuot E m (algebraMap F E lam⁻¹)) : F :=
  symplecticInnerQT2 m lam ((phiBasis2 w m lam).symm g) ((phiBasis2 w m lam⁻¹).symm f)

/-- Definitional expansion of `symplecticInnerAdditive`. -/
theorem symplecticInnerAdditive_def (w : Module.Basis (Fin 2) F E) (m : ℕ) [NeZero m] (lam : F)
    (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) :
    symplecticInnerAdditive w m lam g f =
      symplecticInnerQT2 m lam ((phiBasis2 w m lam).symm g) ((phiBasis2 w m lam⁻¹).symm f) := by
  rfl

/-- Pointwise evaluation of `symplecticInnerAdditive`. -/
@[simp, grind =]
theorem symplecticInnerAdditive_apply (w : Module.Basis (Fin 2) F E) (m : ℕ) [NeZero m] (lam : F)
    (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) :
    symplecticInnerAdditive w m lam g f =
      euclideanInnerQuot m lam ((phiBasis2 w m lam).symm g).1
          ((phiBasis2 w m lam⁻¹).symm f).2 -
        euclideanInnerQuot m lam ((phiBasis2 w m lam).symm g).2
          ((phiBasis2 w m lam⁻¹).symm f).1 := by
  rw [symplecticInnerAdditive_def, symplecticInnerQT2_apply]

/-- Evaluation of `symplecticInnerAdditive` on `phiBasis2` images. -/
theorem symplecticInnerAdditive_phiBasis2 (w : Module.Basis (Fin 2) F E) (m : ℕ) [NeZero m]
    (lam : F) (x : CQuot F m lam × CQuot F m lam)
    (y : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    symplecticInnerAdditive w m lam (phiBasis2 w m lam x) (phiBasis2 w m lam⁻¹ y) =
      symplecticInnerQT2 m lam x y := by
  rw [symplecticInnerAdditive_def, (phiBasis2 w m lam).symm_apply_apply,
    (phiBasis2 w m lam⁻¹).symm_apply_apply]

/-- Symplectic dual `C_A^{\perp_s}` of an additive code `C_A` with respect to basis `w`. -/
noncomputable def symplecticDualAdditive (w : Module.Basis (Fin 2) F E) (m : ℕ) [NeZero m]
    (lam : F) (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    AddSubgroup (CQuot E m (algebraMap F E lam⁻¹)) where
  carrier := {f | ∀ c ∈ C_A, ∀ r : CQuot F m lam⁻¹,
    symplecticInnerAdditive w m lam c (cquotAlgMap F E m lam⁻¹ r * f) = 0}
  zero_mem' _ _ _ := by
    rw [mul_zero, symplecticInnerAdditive_apply, map_zero, Prod.fst_zero, Prod.snd_zero,
      euclideanInnerQuot_zero_right, euclideanInnerQuot_zero_right, sub_zero]
  add_mem' {f₁ f₂} hf₁ hf₂ c hc r := by
    have h₁ := hf₁ c hc r
    have h₂ := hf₂ c hc r
    rw [symplecticInnerAdditive_apply] at h₁ h₂ ⊢
    rw [mul_add, map_add, Prod.fst_add, Prod.snd_add, euclideanInnerQuot_add_right,
      euclideanInnerQuot_add_right]
    linear_combination h₁ + h₂
  neg_mem' {f} hf c hc r := by
    have h := hf c hc r
    rw [symplecticInnerAdditive_apply] at h ⊢
    rw [show cquotAlgMap F E m lam⁻¹ r * -f = -(cquotAlgMap F E m lam⁻¹ r * f) by ring,
      map_neg, Prod.fst_neg, Prod.snd_neg,
      euclideanInnerQuot_neg_right, euclideanInnerQuot_neg_right]
    linear_combination -h

/-- `symplecticDualAdditive w m lam C_A` is always an additive `lam⁻¹`-constacyclic code. -/
theorem isAdditiveConstacyclicCode_symplecticDualAdditive (w : Module.Basis (Fin 2) F E)
    (m : ℕ) [NeZero m] (lam : F) (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    IsAdditiveConstacyclicCode m lam⁻¹ (symplecticDualAdditive w m lam C_A) := by
  rw [isAdditiveConstacyclicCode_iff]
  rintro s f hf c hc r
  rw [← mul_assoc, ← map_mul]
  exact hf c hc (r * s)

/-- Membership in `symplecticDualAdditive w m lam C_A` when `lam ≠ 0` and `C_A` is additive
`lam`-constacyclic. -/
theorem mem_symplecticDualAdditive_iff (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {C_A : AddSubgroup (CQuot E m (algebraMap F E lam))}
    (hCA : IsAdditiveConstacyclicCode m lam C_A) {f : CQuot E m (algebraMap F E lam⁻¹)} :
    f ∈ symplecticDualAdditive w m lam C_A ↔
      ∀ c ∈ C_A, symplecticInnerAdditive w m lam c f = 0 := by
  change (∀ c ∈ C_A, ∀ r : CQuot F m lam⁻¹,
    symplecticInnerAdditive w m lam c (cquotAlgMap F E m lam⁻¹ r * f) = 0) ↔ _
  refine ⟨fun hf c hc ↦ by simpa only [map_one, one_mul] using hf c hc 1, fun hf c hc r ↦ ?_⟩
  let C := qtCode2OfAdditive w m lam C_A hCA
  have hmem_C : ∀ z : CQuot F m lam × CQuot F m lam, z ∈ C ↔ phiBasis2 w m lam z ∈ C_A := by
    intro z
    rw [← additiveCodeMapPhi2_qtCode2OfAdditive w m lam C_A hCA]
    change z ∈ C ↔ phiBasis2 w m lam z ∈ additiveCodeMapPhi2 w m lam C
    rw [mem_additiveCodeMapPhi2]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩,
      fun ⟨z', hz', hz'_eq⟩ ↦ (phiBasis2 w m lam).injective hz'_eq ▸ hz'⟩
  let y := (phiBasis2 w m lam⁻¹).symm f
  have hy_mem : y ∈ symplecticDualQT2 m lam C := by
    rw [mem_symplecticDualQT2_iff hlam]
    intro x hx
    rw [← symplecticInnerAdditive_phiBasis2 w m lam x y, (phiBasis2 w m lam⁻¹).apply_symm_apply]
    exact hf _ ((hmem_C x).mp hx)
  have hmul : cquotAlgMap F E m lam⁻¹ r * f = phiBasis2 w m lam⁻¹ (r • y) := by
    conv_lhs => rw [← (phiBasis2 w m lam⁻¹).apply_symm_apply f]
    exact (phiBasis2_smul w m lam⁻¹ r y).symm
  have hx_mem : (phiBasis2 w m lam).symm c ∈ C :=
    (hmem_C _).mpr (by rwa [(phiBasis2 w m lam).apply_symm_apply])
  have hsr : symplecticInnerQT2 m lam ((phiBasis2 w m lam).symm c) (r • y) = 0 :=
    (mem_symplecticDualQT2_iff hlam).mp ((symplecticDualQT2 m lam C).smul_mem r hy_mem) _ hx_mem
  rw [hmul]
  conv_lhs => rw [← (phiBasis2 w m lam).apply_symm_apply c]
  rwa [symplecticInnerAdditive_phiBasis2]

/-- The symplectic dual of `additiveCodeMapPhi2 w m lam C` equals
`additiveCodeMapPhi2 w m lam⁻¹ (symplecticDualQT2 m lam C)`. -/
theorem symplecticDualAdditive_additiveCodeMapPhi2 (w : Module.Basis (Fin 2) F E) {m : ℕ}
    [NeZero m] {lam : F} (hlam : lam ≠ 0) (C : QTCode2 F m lam) :
    symplecticDualAdditive w m lam (additiveCodeMapPhi2 w m lam C) =
      additiveCodeMapPhi2 w m lam⁻¹ (symplecticDualQT2 m lam C) := by
  ext f
  let d := (phiBasis2 w m lam⁻¹).symm f
  have hf_eq : f = phiBasis2 w m lam⁻¹ d := ((phiBasis2 w m lam⁻¹).apply_symm_apply f).symm
  rw [mem_symplecticDualAdditive_iff w hlam
    (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam C), mem_additiveCodeMapPhi2]
  constructor
  · intro hf
    refine ⟨d, (mem_symplecticDualQT2_iff hlam).mpr fun x hx ↦ ?_, hf_eq.symm⟩
    rw [← symplecticInnerAdditive_phiBasis2 w m lam x d, ← hf_eq]
    exact hf _ ((mem_additiveCodeMapPhi2 w m lam C _).mpr ⟨x, hx, rfl⟩)
  · rintro ⟨d', hd', rfl⟩ c hc
    obtain ⟨x, hx, rfl⟩ := (mem_additiveCodeMapPhi2 w m lam C c).mp hc
    rw [symplecticInnerAdditive_phiBasis2]
    exact (mem_symplecticDualQT2_iff hlam).mp hd' x hx

/-- Explicit upper-triangular generator formula for the symplectic dual of
`additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂` under `IsCanonicalGenPair` and `lam ≠ 0`. -/
theorem symplecticDualAdditive_additiveGenPairCode (w : Module.Basis (Fin 2) F E) {m : ℕ}
    [NeZero m] {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    symplecticDualAdditive w m lam (additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂) =
      additiveGenPairCode w m lam⁻¹ ((X ^ m - C lam⁻¹) / g₂₂.reverse)
        ((C lam * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * (X ^ m - C lam⁻¹) *
          g₁₂.reverse) / (g₁₁.reverse * g₂₂.reverse))
        ((X ^ m - C lam⁻¹) / g₁₁.reverse) := by
  rw [additiveGenPairCode_def, symplecticDualAdditive_additiveCodeMapPhi2 w hlam,
    symplecticDualQT2_codeOfGenPair hlam h]
  rfl

/-- Polynomial evaluation `h(x⁻¹)` inside the cyclic quotient ring `ConstacyclicQuot F m 1`
(sending `X` to `(toCQuot m 1 X) ^ (m - 1)`). -/
noncomputable def evalInvCQuot {R : Type*} [CommRing R] (m : ℕ) (h : R[X]) : CQuot R m 1 :=
  h.eval₂ ((toCQuot m 1).comp (C : R →+* R[X])) ((toCQuot m 1 X) ^ (m - 1))

/-- Definitional formula for `evalInvCQuot`. -/
theorem evalInvCQuot_def {R : Type*} [CommRing R] (m : ℕ) (h : R[X]) :
    evalInvCQuot m h =
      h.eval₂ ((toCQuot m 1).comp (C : R →+* R[X])) ((toCQuot m 1 X) ^ (m - 1)) := by
  rfl

@[simp, grind =]
theorem evalInvCQuot_zero {R : Type*} [CommRing R] (m : ℕ) :
    evalInvCQuot m (0 : R[X]) = 0 := by
  rw [evalInvCQuot_def, Polynomial.eval₂_zero]

@[simp, grind =]
theorem evalInvCQuot_one {R : Type*} [CommRing R] (m : ℕ) :
    evalInvCQuot m (1 : R[X]) = 1 := by
  rw [evalInvCQuot_def, Polynomial.eval₂_one]

@[simp]
theorem evalInvCQuot_add {R : Type*} [CommRing R] (m : ℕ) (p q : R[X]) :
    evalInvCQuot m (p + q) = evalInvCQuot m p + evalInvCQuot m q := by
  rw [evalInvCQuot_def, evalInvCQuot_def, evalInvCQuot_def, Polynomial.eval₂_add]

@[simp]
theorem evalInvCQuot_mul {R : Type*} [CommRing R] (m : ℕ) (p q : R[X]) :
    evalInvCQuot m (p * q) = evalInvCQuot m p * evalInvCQuot m q := by
  rw [evalInvCQuot_def, evalInvCQuot_def, evalInvCQuot_def, Polynomial.eval₂_mul]

private lemma eval₂_toCQuot_comp_C {R : Type*} [CommRing R] (m : ℕ) (mu : R) (p : R[X]) :
    p.eval₂ ((toCQuot m mu).comp (C : R →+* R[X])) (toCQuot m mu X) = toCQuot m mu p := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a hn => rw [pow_succ, ← mul_assoc, eval₂_mul, hn, eval₂_X, ← map_mul]

/-- Relation between `evalInvCQuot` and the reciprocal polynomial `h.reverse` modulo `X ^ m - 1`:
`X ^ h.natDegree * h(X⁻¹) = h.reverse` in `CQuot R m 1`. -/
theorem X_pow_natDegree_mul_evalInvCQuot {R : Type*} [CommRing R] (m : ℕ) [NeZero m] (h : R[X]) :
    (toCQuot m 1 X) ^ h.natDegree * evalInvCQuot m h = toCQuot m 1 h.reverse := by
  have hm : 0 < m := NeZero.pos m
  let xX : CQuot R m 1 := toCQuot m 1 X
  let xInv : CQuot R m 1 := xX ^ (m - 1)
  have hx_mul : xX * xInv = 1 := by
    dsimp only [xX, xInv]
    rw [← pow_succ', Nat.sub_add_cancel hm, toConstacyclicQuot_X_pow, map_one, map_one]
  let inst : Invertible xInv := ⟨xX, hx_mul, mul_comm xX xInv ▸ hx_mul⟩
  have href := @Polynomial.eval₂_reflect_mul_pow _ _ _ _ ((toCQuot m 1).comp (C : R →+* R[X]))
    xInv inst h.natDegree h le_rfl
  have hinv_eq : ⅟xInv = xX := rfl
  have hev : (h.reflect h.natDegree).eval₂ ((toCQuot m 1).comp (C : R →+* R[X]))
      (⅟xInv) = toCQuot m 1 h.reverse := by
    rw [hinv_eq]
    exact eval₂_toCQuot_comp_C m 1 h.reverse
  rw [hev] at href
  change toCQuot m 1 h.reverse * xInv ^ h.natDegree = evalInvCQuot m h at href
  rw [← href, mul_left_comm, ← mul_pow, hx_mul, one_pow, mul_one]

private lemma toConstacyclicQuot_polyCirc_one_eq_evalInvCQuot {R : Type*} [CommRing R] (m : ℕ)
    [NeZero m] {h : R[X]} (hh : h.natDegree ≤ m) :
    toCQuot m 1 (polyCirc m 1 h) = evalInvCQuot m h := by
  rw [polyCirc_eq_C_mul_X_pow_mul_reverse 1 hh, map_one, one_mul, map_mul, map_pow,
    ← X_pow_natDegree_mul_evalInvCQuot m h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hh,
    toConstacyclicQuot_X_pow, map_one, map_one, one_mul]

private noncomputable def invCQuot {R : Type*} [CommRing R] (m : ℕ) :
    CQuot R m 1 →+* CQuot R m 1 :=
  Ideal.Quotient.lift (ConstacyclicPolyIdeal R m 1)
    (Polynomial.eval₂RingHom ((toCQuot m 1).comp (C : R →+* R[X])) ((toCQuot m 1 X) ^ (m - 1)))
    fun f hf ↦ by
      rw [Ideal.mem_span_singleton] at hf; obtain ⟨q, rfl⟩ := hf
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, RingHom.comp_apply, map_one, map_one]
      have hpow : ((toCQuot m 1 (X : R[X])) ^ (m - 1)) ^ m = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, toConstacyclicQuot_X_pow (F := R), map_one, map_one,
          one_pow]
      rw [hpow, sub_self, zero_mul]

private lemma invCQuot_toConstacyclicQuot {R : Type*} [CommRing R] (m : ℕ) (h : R[X]) :
    invCQuot m (toCQuot m 1 h) = evalInvCQuot m h :=
  rfl

private lemma invCQuot_involutive {R : Type*} [CommRing R] (m : ℕ) [NeZero m]
    (r : CQuot R m 1) : invCQuot m (invCQuot m r) = r := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction f using Polynomial.induction_on with
  | C a =>
    rw [invCQuot_toConstacyclicQuot, evalInvCQuot_def, eval₂_C, RingHom.comp_apply,
      invCQuot_toConstacyclicQuot, evalInvCQuot_def, eval₂_C, RingHom.comp_apply]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | monomial n a hn =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul]
    congr 1
    rw [invCQuot_toConstacyclicQuot, evalInvCQuot_def, eval₂_X, map_pow,
      invCQuot_toConstacyclicQuot, evalInvCQuot_def, eval₂_X, ← pow_mul]
    rcases eq_or_ne m 1 with rfl | hm1
    · have hX1 : toCQuot 1 1 (X : R[X]) = 1 := by
        simpa using toConstacyclicQuot_X_pow (F := R) 1 1
      simp [hX1]
    · have hm2 : 2 ≤ m := by have := NeZero.pos m; omega
      have hexp : (m - 1) * (m - 1) = m * (m - 2) + 1 := by
        zify [show 1 ≤ m by omega, hm2]; ring
      rw [hexp, pow_add, pow_mul, toConstacyclicQuot_X_pow (F := R), map_one, map_one, one_pow,
        one_mul, pow_one]

private lemma castCQuot_phiBasis2 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (w : Module.Basis (Fin 2) R S) (m : ℕ) {lam₁ lam₂ : R} (h : lam₁ = lam₂)
    (x : CQuot R m lam₁ × CQuot R m lam₁) :
    castCQuot m (congrArg (algebraMap R S) h) (phiBasis2 w m lam₁ x) =
      phiBasis2 w m lam₂ (castCQuot m h x.1, castCQuot m h x.2) := by
  subst h
  rw [castCQuot_self, castCQuot_self, castCQuot_self]

/-- Necessary and sufficient criterion for symplectic self-orthogonality of an additive cyclic
code `additiveGenPairCode w m 1 g₂ g₁ h` satisfying `IsCanonicalGenPair m 1 g₂ g₁ h`. -/
theorem symplecticSelfOrthogonal_additiveGenPairCode_iff (w : Module.Basis (Fin 2) F E) {m : ℕ}
    [NeZero m] {g₂ g₁ h : F[X]} (hc : IsCanonicalGenPair m 1 g₂ g₁ h) :
    additiveGenPairCode w m 1 g₂ g₁ h ≤
        (symplecticDualAdditive w m 1 (additiveGenPairCode w m 1 g₂ g₁ h)).map
          (castCQuot m (congrArg (algebraMap F E) inv_one)).toAddMonoidHom ↔
      toCQuot m 1 g₂ * evalInvCQuot m h = 0 ∧
        toCQuot m 1 g₁ * evalInvCQuot m g₂ = toCQuot m 1 g₂ * evalInvCQuot m g₁ := by
  let h1E : algebraMap F E (1 : F)⁻¹ = algebraMap F E 1 := congrArg (algebraMap F E) inv_one
  let C := codeOfGenPair m 1 g₂ g₁ h
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hg₂_le : g₂.natDegree ≤ m := hc.natDegree_g₁₁_le
  have hg₁_le : g₁.natDegree ≤ m := hc.natDegree_g₁₂_le
  have hh_le : h.natDegree ≤ m := hc.natDegree_g₂₂_le
  have hc_eval_pair :
      (∀ c ∈ C, ∀ d ∈ C,
        symplecticInnerQT2 m 1 c (castCQuot m inv_one.symm d.1,
          castCQuot m inv_one.symm d.2) = 0) ↔
      toCQuot m 1 g₂ * evalInvCQuot m h = 0 ∧
        toCQuot m 1 g₁ * evalInvCQuot m g₂ = toCQuot m 1 g₂ * evalInvCQuot m g₁ := by
    have hmul_cast : ∀ (b : CQuot F m 1) (p : F[X]),
        p.natDegree ≤ m → ∀ (a : CQuot F m 1) (q : F[X]),
        euclideanInnerQuot m 1 (a * toCQuot m 1 q)
            (castCQuot m inv_one.symm (b * toCQuot m 1 p)) =
          euclideanInnerQuot m 1 (a * (toCQuot m 1 q * evalInvCQuot m p))
            (castCQuot m inv_one.symm b) := by
      intro b p hp a q
      rw [map_mul, castCQuot_toConstacyclicQuot, euclideanInnerQuot_mul_right h1 hp,
        mul_assoc a (toCQuot m 1 q)]
      have hpoly : polyCirc m (1 : F)⁻¹ p = polyCirc m 1 p := by rw [inv_one]
      rw [hpoly, toConstacyclicQuot_polyCirc_one_eq_evalInvCQuot m hp]
    constructor
    · intro hself
      have hc1 : (toCQuot m 1 g₂, toCQuot m 1 g₁) ∈ C :=
        mem_codeOfGenPair_iff.mpr ⟨1, 0, by ring, by ring⟩
      have h12 : ∀ b : CQuot F m 1,
          euclideanInnerQuot m 1 (toCQuot m 1 g₂ * evalInvCQuot m h)
            (castCQuot m inv_one.symm b) = 0 := fun b ↦ by
        have hc2 : (0, b * toCQuot m 1 h) ∈ C :=
          mem_codeOfGenPair_iff.mpr ⟨0, b, by ring, by ring⟩
        have h0 := hself _ hc1 _ hc2
        dsimp only at h0
        rw [symplecticInnerQT2_apply, map_zero, euclideanInnerQuot_zero_right, sub_zero,
          ← one_mul (toCQuot m 1 g₂), hmul_cast b h hh_le 1 g₂, one_mul] at h0
        exact h0
      have h11 : ∀ b : CQuot F m 1,
          euclideanInnerQuot m 1
            (toCQuot m 1 g₂ * evalInvCQuot m g₁ - toCQuot m 1 g₁ * evalInvCQuot m g₂)
            (castCQuot m inv_one.symm b) = 0 := fun b ↦ by
        have h0 := hself _ hc1 _ (C.smul_mem b hc1)
        simp only [Prod.smul_mk, smul_eq_mul, symplecticInnerQT2_apply] at h0
        have h01 := hmul_cast b g₁ hg₁_le 1 g₂
        have h02 := hmul_cast b g₂ hg₂_le 1 g₁
        simp only [one_mul] at h01 h02
        rw [h01, h02, sub_eq_add_neg] at h0
        rw [sub_eq_add_neg, euclideanInnerQuot_add_left, euclideanInnerQuot_neg_left]
        exact h0
      have hsurj : Function.Surjective (castCQuot (F := F) m inv_one.symm) :=
        (castCQuot m inv_one.symm).surjective
      have h12_eq : toCQuot m 1 g₂ * evalInvCQuot m h = 0 :=
        (forall_euclideanInnerQuot_eq_zero_iff_left m 1 _).mp
          fun y ↦ by obtain ⟨b, rfl⟩ := hsurj y; exact h12 b
      have h11_eq : toCQuot m 1 g₂ * evalInvCQuot m g₁ -
          toCQuot m 1 g₁ * evalInvCQuot m g₂ = 0 :=
        (forall_euclideanInnerQuot_eq_zero_iff_left m 1 _).mp
          fun y ↦ by obtain ⟨b, rfl⟩ := hsurj y; exact h11 b
      exact ⟨h12_eq, (sub_eq_zero.mp h11_eq).symm⟩
    · rintro ⟨h12_eq, h11_eq⟩ c hc d hd
      obtain ⟨u₁, v₁, hc1, hc2⟩ := mem_codeOfGenPair_iff.mp hc
      obtain ⟨u₂, v₂, hd1, hd2⟩ := mem_codeOfGenPair_iff.mp hd
      have h21_eq : toCQuot m 1 h * evalInvCQuot m g₂ = 0 := by
        have hinv := congrArg (invCQuot m) h12_eq
        rwa [map_mul, map_zero, invCQuot_toConstacyclicQuot, ← invCQuot_toConstacyclicQuot m h,
          invCQuot_involutive, mul_comm] at hinv
      rw [symplecticInnerQT2_apply]
      dsimp only
      rw [← hc1, ← hc2, ← hd1, ← hd2, map_add, euclideanInnerQuot_add_left,
        euclideanInnerQuot_add_right, hmul_cast u₂ g₁ hg₁_le u₁ g₂,
        hmul_cast u₂ g₂ hg₂_le u₁ g₁, hmul_cast v₂ h hh_le u₁ g₂,
        hmul_cast u₂ g₂ hg₂_le v₁ h, h12_eq, h21_eq, mul_zero, mul_zero,
        euclideanInnerQuot_zero_left, euclideanInnerQuot_zero_left, add_zero, add_zero,
        ← h11_eq, sub_self]
  rw [← hc_eval_pair, additiveGenPairCode_def, symplecticDualAdditive_additiveCodeMapPhi2 w h1]
  constructor
  · intro hle c hc d hd
    have hmem : phiBasis2 w m 1 c ∈
        (additiveCodeMapPhi2 w m 1⁻¹ (symplecticDualQT2 m 1 C)).map
          (castCQuot m h1E).toAddMonoidHom :=
      hle ((mem_additiveCodeMapPhi2 w m 1 C _).mpr ⟨c, hc, rfl⟩)
    obtain ⟨y, hy, hy_eq⟩ := hmem
    obtain ⟨d', hd', rfl⟩ := (mem_additiveCodeMapPhi2 w m 1⁻¹ _ _).mp hy
    have hcast_eq : phiBasis2 w m 1 c =
        phiBasis2 w m 1 (castCQuot m inv_one d'.1, castCQuot m inv_one d'.2) := by
      rw [← hy_eq]; exact castCQuot_phiBasis2 w m inv_one d'
    have hcd' := (phiBasis2 w m 1).injective hcast_eq
    have hd'_eq : d' = (castCQuot m inv_one.symm c.1, castCQuot m inv_one.symm c.2) := by
      have hc1 : c.1 = castCQuot m inv_one d'.1 := congrArg Prod.fst hcd'
      have hc2 : c.2 = castCQuot m inv_one d'.2 := congrArg Prod.snd hcd'
      ext <;> dsimp only
      · rw [hc1, castCQuot_symm_cancel]
      · rw [hc2, castCQuot_symm_cancel]
    rw [hd'_eq] at hd'
    have hsym := (mem_symplecticDualQT2_iff h1).mp hd' d hd
    rw [symplecticInnerQT2_antiSymm_one, hsym, neg_zero]
  · intro hself y hy
    obtain ⟨c, hc, rfl⟩ := (mem_additiveCodeMapPhi2 w m 1 C y).mp hy
    refine ⟨phiBasis2 w m 1⁻¹ (castCQuot m inv_one.symm c.1, castCQuot m inv_one.symm c.2),
      ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_additiveCodeMapPhi2]
      refine ⟨(castCQuot m inv_one.symm c.1, castCQuot m inv_one.symm c.2), ?_, rfl⟩
      rw [mem_symplecticDualQT2_iff h1]
      intro d hd
      rw [symplecticInnerQT2_antiSymm_one, hself c hc d hd, neg_zero]
    · change castCQuot m h1E (phiBasis2 w m 1⁻¹ _) = phiBasis2 w m 1 c
      rw [castCQuot_phiBasis2 w m inv_one, castCQuot_symm_cancel, castCQuot_symm_cancel]

end SymplecticAdditive

/-! #### Trace Euclidean duals via almost self-dual and self-dual bases -/

section TraceEuclideanAdditive

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Trace Euclidean inner product under an almost self-dual basis `w` with last trace `ε`. -/
theorem traceEuclideanInner_phiBasis2_of_isAlmostSelfDualBasisWith
    {w : Module.Basis (Fin 2) F E} {ε : F} (hw : IsAlmostSelfDualBasisWith w ε)
    {m : ℕ} [NeZero m] (lam : F) (g : CQuot F m lam × CQuot F m lam)
    (f : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    traceEuclideanInner m lam (phiBasis2 w m lam g) (phiBasis2 w m lam⁻¹ f) =
      euclideanInnerQuot m lam g.1 f.1 + ε * euclideanInnerQuot m lam g.2 f.2 := by
  obtain ⟨h01, h10, h00, h11⟩ := isAlmostSelfDualBasisWith_fin_two_iff.mp hw
  rw [phiBasis2_eq_phiBasis, phiBasis2_eq_phiBasis, traceEuclideanInner_phiBasis,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [h01, h10, h00, h11]

/-- Trace Euclidean dual of `additiveCodeMapPhi2 w m lam C` under an almost self-dual basis `w`
with nonzero last trace `ε` (for `lam ≠ 0`). -/
theorem traceEuclideanDual_additiveCodeMapPhi2_of_isAlmostSelfDualBasisWith
    {w : Module.Basis (Fin 2) F E} {ε : F} (hε : ε ≠ 0) (hw : IsAlmostSelfDualBasisWith w ε)
    {m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0) (C : QTCode2 F m lam) :
    traceEuclideanDual m lam (additiveCodeMapPhi2 w m lam C) =
      (((euclideanDualQT2 m lam C).restrictScalars F).map
        (scaledPhiBasis2 w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup := by
  let e := scaledPhiBasis2 w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)
  ext f
  let d := e.symm f
  have hf_eq : f = e d := (e.apply_symm_apply f).symm
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_map,
    mem_traceEuclideanDual_iff hlam (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam C)]
  have hinner : ∀ x : CQuot F m lam × CQuot F m lam,
      traceEuclideanInner m lam (phiBasis2 w m lam x) f =
        euclideanInnerQT2 m lam x d := fun x ↦ by
    rw [hf_eq, scaledPhiBasis2_eq_phiBasis2_smul,
      traceEuclideanInner_phiBasis2_of_isAlmostSelfDualBasisWith hw,
      euclideanInnerQuot_smul_right, ← mul_assoc, mul_inv_cancel₀ hε, one_mul,
      euclideanInnerQT2_apply]
  constructor
  · intro hf
    refine ⟨d, (mem_euclideanDualQT2_iff hlam).mpr fun x hx ↦ ?_, hf_eq.symm⟩
    rw [← hinner x]
    exact hf _ ((mem_additiveCodeMapPhi2 w m lam C _).mpr ⟨x, hx, rfl⟩)
  · rintro ⟨d', hd', hd'_eq⟩ c hc
    obtain ⟨x, hx, rfl⟩ := (mem_additiveCodeMapPhi2 w m lam C c).mp hc
    have hd'_d : d' = d := e.injective (hd'_eq.trans hf_eq)
    rw [hinner x, ← hd'_d]
    exact (mem_euclideanDualQT2_iff hlam).mp hd' x hx

/-- Explicit lower-triangular generator form for the trace Euclidean dual of `additiveGenPairCode`
under an almost self-dual basis `w` with nonzero last trace `ε` (for `lam ≠ 0` and
`IsCanonicalGenPair`). -/
theorem traceEuclideanDual_additiveGenPairCode_of_isAlmostSelfDualBasisWith
    {w : Module.Basis (Fin 2) F E} {ε : F} (hε : ε ≠ 0) (hw : IsAlmostSelfDualBasisWith w ε)
    {m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    traceEuclideanDual m lam (additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂) =
      (((codeOfLowerGenPair m lam⁻¹ ((X ^ m - C lam⁻¹) / g₁₁.reverse)
          ((-C lam * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * (X ^ m - C lam⁻¹) *
            g₁₂.reverse) / (g₁₁.reverse * g₂₂.reverse))
          ((X ^ m - C lam⁻¹) / g₂₂.reverse)).restrictScalars F).map
        (scaledPhiBasis2 w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup := by
  rw [additiveGenPairCode_def,
    traceEuclideanDual_additiveCodeMapPhi2_of_isAlmostSelfDualBasisWith hε hw hlam,
    euclideanDualQT2_codeOfGenPair hlam h]

/-- Trace Euclidean inner product under a self-dual basis `w`. -/
theorem traceEuclideanInner_phiBasis2_of_isSelfDualBasis
    {w : Module.Basis (Fin 2) F E} (hw : IsSelfDualBasis w) {m : ℕ} [NeZero m] (lam : F)
    (g : CQuot F m lam × CQuot F m lam) (f : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    traceEuclideanInner m lam (phiBasis2 w m lam g) (phiBasis2 w m lam⁻¹ f) =
      euclideanInnerQuot m lam g.1 f.1 + euclideanInnerQuot m lam g.2 f.2 := by
  have hw1 : IsAlmostSelfDualBasisWith w 1 := isAlmostSelfDualBasisWith_one_iff.mpr hw
  simpa using traceEuclideanInner_phiBasis2_of_isAlmostSelfDualBasisWith hw1 lam g f

/-- Trace Euclidean dual of `additiveCodeMapPhi2 w m lam C` under a self-dual basis `w` (for
`lam ≠ 0`). -/
theorem traceEuclideanDual_additiveCodeMapPhi2_of_isSelfDualBasis
    {w : Module.Basis (Fin 2) F E} (hw : IsSelfDualBasis w) {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (C : QTCode2 F m lam) :
    traceEuclideanDual m lam (additiveCodeMapPhi2 w m lam C) =
      additiveCodeMapPhi2 w m lam⁻¹ (euclideanDualQT2 m lam C) := by
  have hw1 : IsAlmostSelfDualBasisWith w 1 := isAlmostSelfDualBasisWith_one_iff.mpr hw
  have h := traceEuclideanDual_additiveCodeMapPhi2_of_isAlmostSelfDualBasisWith one_ne_zero hw1
    hlam C
  simp only [inv_one, scaledPhiBasis2_one] at h
  rw [h, map_phiBasis2_toAddSubgroup]

/-- Explicit lower-triangular generator form for the trace Euclidean dual of `additiveGenPairCode`
under a self-dual basis `w` (for `lam ≠ 0` and `IsCanonicalGenPair`). -/
theorem traceEuclideanDual_additiveGenPairCode_of_isSelfDualBasis
    {w : Module.Basis (Fin 2) F E} (hw : IsSelfDualBasis w) {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    traceEuclideanDual m lam (additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂) =
      additiveLowerGenPairCode w m lam⁻¹ ((X ^ m - C lam⁻¹) / g₁₁.reverse)
        ((-C lam * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * (X ^ m - C lam⁻¹) *
          g₁₂.reverse) / (g₁₁.reverse * g₂₂.reverse))
        ((X ^ m - C lam⁻¹) / g₂₂.reverse) := by
  rw [additiveGenPairCode_def,
    traceEuclideanDual_additiveCodeMapPhi2_of_isSelfDualBasis hw hlam,
    euclideanDualQT2_codeOfGenPair hlam h]
  rfl

end TraceEuclideanAdditive

section TraceEuclideanFinite

variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

/-- Over a finite quadratic extension `E / F` (`Module.finrank F E = 2`), there exists an
almost self-dual basis `w : Module.Basis (Fin 2) F E` and nonzero `ε : F` realizing the trace
Euclidean dual via `scaledPhiBasis2` and `euclideanDualQT2`. -/
theorem exists_isAlmostSelfDualBasis_fin_two_traceEuclideanDual (hl : Module.finrank F E = 2) :
    ∃ (w : Module.Basis (Fin 2) F E) (ε : F), ∃ hε : ε ≠ 0,
      IsAlmostSelfDualBasisWith w ε ∧
        ∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 → ∀ (C : QTCode2 F m lam),
          traceEuclideanDual m lam (additiveCodeMapPhi2 w m lam C) =
            (((euclideanDualQT2 m lam C).restrictScalars F).map
              (scaledPhiBasis2 w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup := by
  obtain ⟨w₀, hw₀⟩ := exists_isAlmostSelfDualBasis F E
  obtain ⟨ε, hε, hwε⟩ := isAlmostSelfDualBasis_iff.mp hw₀
  let w : Module.Basis (Fin 2) F E := w₀.reindex (finCongr hl)
  have hw : IsAlmostSelfDualBasisWith w ε := by
    rw [isAlmostSelfDualBasisWith_iff, isTraceOrthogonalBasis_iff] at hwε
    obtain ⟨horth, hinit, hlast⟩ := hwε
    refine isAlmostSelfDualBasisWith_iff.mpr
      ⟨isTraceOrthogonalBasis_iff.mpr fun i j hij ↦ ?_, fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · simpa [w] using horth _ _ fun heq ↦ hij ((finCongr hl).symm.injective heq)
    · simpa [w] using hinit ((finCongr hl).symm i) (by simp; omega)
    · have hidx : ∀ i : Fin 2, i.1 = 1 → (finCongr hl).symm i =
          ⟨Module.finrank F E - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := fun i hi ↦
        Fin.ext (by simp [hl, hi])
      dsimp only [w]
      rw [Basis.reindex_apply, hidx _ rfl]
      exact hlast (by omega)
  exact ⟨w, ε, hε, hw, fun m _ lam hlam C ↦
    traceEuclideanDual_additiveCodeMapPhi2_of_isAlmostSelfDualBasisWith hε hw hlam C⟩

/-- Finite-field specialization of Theorem 8.6 (`\label{oddte}`) for a prescribed non-square
`ε : F` in odd characteristic (`ringChar F ≠ 2`): yields an almost self-dual basis
`w : Module.Basis (Fin 2) F E` with `Tr(w 0^2) = 1`, `Tr(w 1^2) = ε`, the inner product formula,
and the trace Euclidean dual formula via `scaledPhiBasis2`. -/
theorem exists_isAlmostSelfDualBasis_nonsquare_fin_two_traceEuclideanDual
    (hchar : ringChar F ≠ 2) (hl : Module.finrank F E = 2) {ε : F} (hε : ¬ IsSquare ε) :
    ∃ w : Module.Basis (Fin 2) F E,
      IsAlmostSelfDualBasisWith w ε ∧
        (∀ (m : ℕ) [NeZero m] (lam : F) (g : CQuot F m lam × CQuot F m lam)
          (f : CQuot F m lam⁻¹ × CQuot F m lam⁻¹),
          traceEuclideanInner m lam (phiBasis2 w m lam g) (phiBasis2 w m lam⁻¹ f) =
            euclideanInnerQuot m lam g.1 f.1 + ε * euclideanInnerQuot m lam g.2 f.2) ∧
        (∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 → ∀ (C : QTCode2 F m lam),
          traceEuclideanDual m lam (additiveCodeMapPhi2 w m lam C) =
            (((euclideanDualQT2 m lam C).restrictScalars F).map
              (scaledPhiBasis2 w m lam⁻¹ ε⁻¹
                (inv_ne_zero (fun h0 ↦ hε (h0 ▸ IsSquare.zero)))).toLinearMap).toAddSubgroup) := by
  have hε0 : ε ≠ 0 := fun h0 ↦ hε (h0 ▸ IsSquare.zero)
  have heven : Even (Module.finrank F E) := by rw [hl]; exact even_two
  obtain ⟨w₀, hw₀⟩ := exists_isAlmostSelfDualBasisWith_of_even (F := F) (E := E) hchar heven hε
  let w : Module.Basis (Fin 2) F E := w₀.reindex (finCongr hl)
  have hw : IsAlmostSelfDualBasisWith w ε := by
    rw [isAlmostSelfDualBasisWith_iff, isTraceOrthogonalBasis_iff] at hw₀
    obtain ⟨horth, hinit, hlast⟩ := hw₀
    refine isAlmostSelfDualBasisWith_iff.mpr
      ⟨isTraceOrthogonalBasis_iff.mpr fun i j hij ↦ ?_, fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · simpa [w] using horth _ _ fun heq ↦ hij ((finCongr hl).symm.injective heq)
    · simpa [w] using hinit ((finCongr hl).symm i) (by simp; omega)
    · have hidx : ∀ i : Fin 2, i.1 = 1 → (finCongr hl).symm i =
          ⟨Module.finrank F E - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := fun i hi ↦
        Fin.ext (by simp [hl, hi])
      dsimp only [w]
      rw [Basis.reindex_apply, hidx _ rfl]
      exact hlast (by omega)
  exact ⟨w, hw,
    fun m _ lam g f ↦ traceEuclideanInner_phiBasis2_of_isAlmostSelfDualBasisWith hw lam g f,
    fun m _ lam hlam C ↦
      traceEuclideanDual_additiveCodeMapPhi2_of_isAlmostSelfDualBasisWith hε0 hw hlam C⟩

/-- Over a finite quadratic extension `E / F` in characteristic `2`, there exists a self-dual
basis `w : Module.Basis (Fin 2) F E` identifying `traceEuclideanDual` directly with
`euclideanDualQT2`. -/
theorem exists_isSelfDualBasis_fin_two_traceEuclideanDual_of_char_two
    (hl : Module.finrank F E = 2) (hchar : ringChar F = 2) :
    ∃ w : Module.Basis (Fin 2) F E, IsSelfDualBasis w ∧
      ∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 → ∀ (C : QTCode2 F m lam),
        traceEuclideanDual m lam (additiveCodeMapPhi2 w m lam C) =
          additiveCodeMapPhi2 w m lam⁻¹ (euclideanDualQT2 m lam C) := by
  obtain ⟨w₀, hw₀⟩ := exists_isSelfDualBasis_of_char_two (F := F) (E := E) hchar
  let w : Module.Basis (Fin 2) F E := w₀.reindex (finCongr hl)
  have hw : IsSelfDualBasis w := by
    rw [isSelfDualBasis_iff, isTraceOrthogonalBasis_iff] at hw₀
    obtain ⟨horth, hdiag⟩ := hw₀
    refine isSelfDualBasis_iff.mpr
      ⟨isTraceOrthogonalBasis_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa [w] using horth _ _ fun heq ↦ hij ((finCongr hl).symm.injective heq)
    · simpa [w] using hdiag ((finCongr hl).symm i)
  exact ⟨w, hw, fun m _ lam hlam C ↦
    traceEuclideanDual_additiveCodeMapPhi2_of_isSelfDualBasis hw hlam C⟩

end TraceEuclideanFinite

/-! #### Trace Hermitian duals via diagonal bases and characteristic-2 symplectic bases -/

section TraceHermitianAdditive

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma involutive_of_basis_fin_two (w : Module.Basis (Fin 2) F E) (σ : E ≃ₐ[F] E) :
    Function.Involutive σ := by
  have : FiniteDimensional F E := w.finiteDimensional_of_finite
  have hfin : Module.finrank F E = 2 := by rw [Module.finrank_eq_card_basis w, Fintype.card_fin]
  intro x
  by_cases hfx : σ x = x
  · rw [hfx, hfx]
  have hnlin : ¬ LinearIndependent F ![1, x, x ^ 2] := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hfin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnlin
  push Not at hnlin
  obtain ⟨c, hsum, k, hk⟩ := hnlin
  rw [Fin.sum_univ_three] at hsum
  dsimp at hsum
  simp only [Algebra.smul_def, mul_one] at hsum
  have hc2 : c 2 ≠ 0 := by
    intro hc20
    rw [hc20, map_zero, zero_mul, add_zero] at hsum
    by_cases hc1 : c 1 = 0
    · rw [hc1, map_zero, zero_mul, add_zero] at hsum
      have hc0 : c 0 = 0 := (map_eq_zero (algebraMap F E)).mp hsum
      fin_cases k <;> contradiction
    · have hx : x = algebraMap F E (-c 0 / c 1) := by
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (algebraMap F E)).mpr hc1)]
        linear_combination hsum
      exact hfx (by rw [hx, σ.commutes])
  let u : F := c 1 / c 2
  let v : F := c 0 / c 2
  have hpoly0 : x ^ 2 + algebraMap F E u * x + algebraMap F E v = 0 := by
    have hc2E : algebraMap F E (c 2) ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hc2
    apply mul_left_cancel₀ hc2E
    dsimp only [u, v]
    rw [map_div₀, map_div₀, mul_zero]
    calc algebraMap F E (c 2) * (x ^ 2 + algebraMap F E (c 1) / algebraMap F E (c 2) * x +
          algebraMap F E (c 0) / algebraMap F E (c 2))
        = algebraMap F E (c 0) + algebraMap F E (c 1) * x + algebraMap F E (c 2) * x ^ 2 := by
          field_simp [hc2E]; ring
      _ = 0 := hsum
  have hpoly1 : σ x ^ 2 + algebraMap F E u * σ x + algebraMap F E v = 0 := by
    have hs := congrArg σ hpoly0
    simpa [map_add, map_mul, map_pow, σ.commutes] using hs
  have hpoly2 : σ (σ x) ^ 2 + algebraMap F E u * σ (σ x) + algebraMap F E v = 0 := by
    have hs := congrArg σ hpoly1
    simpa [map_add, map_mul, map_pow, σ.commutes] using hs
  have hdiff1 : (σ x - x) * (σ x + x + algebraMap F E u) = 0 := by
    linear_combination hpoly1 - hpoly0
  have hdiff2 : (σ (σ x) - σ x) * (σ (σ x) + σ x + algebraMap F E u) = 0 := by
    linear_combination hpoly2 - hpoly1
  have hsum1 : σ x + x + algebraMap F E u = 0 :=
    (mul_eq_zero.mp hdiff1).resolve_left (sub_ne_zero.mpr hfx)
  have hfx2 : σ (σ x) ≠ σ x := fun heq ↦ hfx (σ.injective heq)
  have hsum2 : σ (σ x) + σ x + algebraMap F E u = 0 :=
    (mul_eq_zero.mp hdiff2).resolve_left (sub_ne_zero.mpr hfx2)
  linear_combination hsum2 - hsum1

/-- Trace Hermitian inner product under a `hermitianTraceForm`-diagonal basis `w` with diagonal
entries `1` and `ε`. -/
theorem traceHermitianInner_phiBasis2_of_diag
    {σ : E ≃ₐ[F] E} {w : Module.Basis (Fin 2) F E} {ε : F}
    (hw01 : hermitianTraceForm F E σ (w 0) (w 1) = 0)
    (hw10 : hermitianTraceForm F E σ (w 1) (w 0) = 0)
    (hw00 : hermitianTraceForm F E σ (w 0) (w 0) = 1)
    (hw11 : hermitianTraceForm F E σ (w 1) (w 1) = ε)
    {m : ℕ} [NeZero m] (lam : F) (g : CQuot F m lam × CQuot F m lam)
    (f : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    traceHermitianInner σ m lam (phiBasis2 w m lam g) (phiBasis2 w m lam⁻¹ f) =
      euclideanInnerQuot m lam g.1 f.1 + ε * euclideanInnerQuot m lam g.2 f.2 := by
  rw [phiBasis2_eq_phiBasis, phiBasis2_eq_phiBasis, traceHermitianInner_phiBasis,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [hw01, hw10, hw00, hw11]

/-- Trace Hermitian dual of `additiveCodeMapPhi2 w m lam C` under a `hermitianTraceForm`-diagonal
basis `w` with nonzero second diagonal entry `ε` (for `lam ≠ 0`). -/
theorem traceHermitianDual_additiveCodeMapPhi2_of_diag
    {σ : E ≃ₐ[F] E} {w : Module.Basis (Fin 2) F E} {ε : F} (hε : ε ≠ 0)
    (hw01 : hermitianTraceForm F E σ (w 0) (w 1) = 0)
    (hw10 : hermitianTraceForm F E σ (w 1) (w 0) = 0)
    (hw00 : hermitianTraceForm F E σ (w 0) (w 0) = 1)
    (hw11 : hermitianTraceForm F E σ (w 1) (w 1) = ε)
    {m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0) (C : QTCode2 F m lam) :
    traceHermitianDual σ m lam (additiveCodeMapPhi2 w m lam C) =
      (((euclideanDualQT2 m lam C).restrictScalars F).map
        (scaledPhiBasis2 w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup := by
  let e := scaledPhiBasis2 w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)
  ext f
  let d := e.symm f
  have hf_eq : f = e d := (e.apply_symm_apply f).symm
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_map,
    mem_traceHermitianDual_iff (involutive_of_basis_fin_two w σ) hlam
      (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam C)]
  have hinner : ∀ x : CQuot F m lam × CQuot F m lam,
      traceHermitianInner σ m lam (phiBasis2 w m lam x) f =
        euclideanInnerQT2 m lam x d := fun x ↦ by
    rw [hf_eq, scaledPhiBasis2_eq_phiBasis2_smul,
      traceHermitianInner_phiBasis2_of_diag hw01 hw10 hw00 hw11,
      euclideanInnerQuot_smul_right, ← mul_assoc, mul_inv_cancel₀ hε, one_mul,
      euclideanInnerQT2_apply]
  constructor
  · intro hf
    refine ⟨d, (mem_euclideanDualQT2_iff hlam).mpr fun x hx ↦ ?_, hf_eq.symm⟩
    rw [← hinner x]
    exact hf _ ((mem_additiveCodeMapPhi2 w m lam C _).mpr ⟨x, hx, rfl⟩)
  · rintro ⟨d', hd', hd'_eq⟩ c hc
    obtain ⟨x, hx, rfl⟩ := (mem_additiveCodeMapPhi2 w m lam C c).mp hc
    have hd'_d : d' = d := e.injective (hd'_eq.trans hf_eq)
    rw [hinner x, ← hd'_d]
    exact (mem_euclideanDualQT2_iff hlam).mp hd' x hx

/-- Explicit lower-triangular generator form for the trace Hermitian dual of `additiveGenPairCode`
under a `hermitianTraceForm`-diagonal basis `w` with nonzero second diagonal entry `ε` (for
`lam ≠ 0` and `IsCanonicalGenPair`). -/
theorem traceHermitianDual_additiveGenPairCode_of_diag
    {σ : E ≃ₐ[F] E} {w : Module.Basis (Fin 2) F E} {ε : F} (hε : ε ≠ 0)
    (hw01 : hermitianTraceForm F E σ (w 0) (w 1) = 0)
    (hw10 : hermitianTraceForm F E σ (w 1) (w 0) = 0)
    (hw00 : hermitianTraceForm F E σ (w 0) (w 0) = 1)
    (hw11 : hermitianTraceForm F E σ (w 1) (w 1) = ε)
    {m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    traceHermitianDual σ m lam (additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂) =
      (((codeOfLowerGenPair m lam⁻¹ ((X ^ m - C lam⁻¹) / g₁₁.reverse)
          ((-C lam * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * (X ^ m - C lam⁻¹) *
            g₁₂.reverse) / (g₁₁.reverse * g₂₂.reverse))
          ((X ^ m - C lam⁻¹) / g₂₂.reverse)).restrictScalars F).map
        (scaledPhiBasis2 w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup := by
  rw [additiveGenPairCode_def,
    traceHermitianDual_additiveCodeMapPhi2_of_diag hε hw01 hw10 hw00 hw11 hlam,
    euclideanDualQT2_codeOfGenPair hlam h]

/-- Nonvanishing of `hermitianTraceForm F E σ (w 0) (w 1)` in characteristic `2` for a separable
quadratic extension and non-identity involutive `σ`. -/
theorem hermitianTraceForm_offdiag_ne_zero_of_char_two [Algebra.IsSeparable F E]
    (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (hne : σ ≠ AlgEquiv.refl) (w : Module.Basis (Fin 2) F E) :
    hermitianTraceForm F E σ (w 0) (w 1) ≠ 0 := by
  rw [hermitianTraceForm_apply]
  exact trace_mul_conj_ne_zero_of_basis_fin_two hchar hσ hne w

/-- Trace Hermitian inner product equals `δ * symplecticInnerQT2` in characteristic `2` for any
basis `w : Module.Basis (Fin 2) F E` and non-identity involutive `σ`, where
`δ = hermitianTraceForm F E σ (w 0) (w 1)`. -/
theorem traceHermitianInner_phiBasis2_of_char_two
    (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (hne : σ ≠ AlgEquiv.refl) (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m] (lam : F)
    (g : CQuot F m lam × CQuot F m lam) (f : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    traceHermitianInner σ m lam (phiBasis2 w m lam g) (phiBasis2 w m lam⁻¹ f) =
      hermitianTraceForm F E σ (w 0) (w 1) * symplecticInnerQT2 m lam g f := by
  have : FiniteDimensional F E := w.finiteDimensional_of_finite
  have : CharP F 2 := ringChar.of_eq hchar
  have halt := isAlt_hermitianTraceForm_of_char_two hchar hσ hne
  have hsymm := isSymm_hermitianTraceForm hσ
  have h00 : hermitianTraceForm F E σ (w 0) (w 0) = 0 := halt (w 0)
  have h11 : hermitianTraceForm F E σ (w 1) (w 1) = 0 := halt (w 1)
  have h10 : hermitianTraceForm F E σ (w 1) (w 0) = hermitianTraceForm F E σ (w 0) (w 1) :=
    hsymm.eq (w 1) (w 0)
  rw [phiBasis2_eq_phiBasis, phiBasis2_eq_phiBasis, traceHermitianInner_phiBasis,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [prodEquivFinTwo_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h00, h11, h10, zero_mul, zero_add, add_zero,
    symplecticInnerQT2_apply, sub_eq_add_neg, CharTwo.neg_eq, mul_add]

/-- In characteristic `2` with a separable quadratic extension and non-identity involutive `σ`,
`traceHermitianDual` coincides with `symplecticDualQT2` under `phiBasis2` for every basis `w` (and
`lam ≠ 0`). -/
theorem traceHermitianDual_additiveCodeMapPhi2_of_char_two [Algebra.IsSeparable F E]
    (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (hne : σ ≠ AlgEquiv.refl) (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (C : QTCode2 F m lam) :
    traceHermitianDual σ m lam (additiveCodeMapPhi2 w m lam C) =
      additiveCodeMapPhi2 w m lam⁻¹ (symplecticDualQT2 m lam C) := by
  have hdelta : hermitianTraceForm F E σ (w 0) (w 1) ≠ 0 :=
    hermitianTraceForm_offdiag_ne_zero_of_char_two hchar hσ hne w
  ext f
  let d := (phiBasis2 w m lam⁻¹).symm f
  have hf_eq : f = phiBasis2 w m lam⁻¹ d := ((phiBasis2 w m lam⁻¹).apply_symm_apply f).symm
  rw [mem_traceHermitianDual_iff hσ hlam
      (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w m lam C), mem_additiveCodeMapPhi2]
  constructor
  · intro hf
    refine ⟨d, (mem_symplecticDualQT2_iff hlam).mpr fun x hx ↦ ?_, hf_eq.symm⟩
    have h0 := hf _ ((mem_additiveCodeMapPhi2 w m lam C _).mpr ⟨x, hx, rfl⟩)
    rw [hf_eq, traceHermitianInner_phiBasis2_of_char_two hchar hσ hne w] at h0
    exact (mul_eq_zero.mp h0).resolve_left hdelta
  · rintro ⟨d', hd', rfl⟩ c hc
    obtain ⟨x, hx, rfl⟩ := (mem_additiveCodeMapPhi2 w m lam C c).mp hc
    rw [traceHermitianInner_phiBasis2_of_char_two hchar hσ hne w,
      (mem_symplecticDualQT2_iff hlam).mp hd' x hx, mul_zero]

/-- Explicit upper-triangular generator form for the trace Hermitian dual of `additiveGenPairCode`
in characteristic `2` under any basis `w` (for `lam ≠ 0` and `IsCanonicalGenPair`). -/
theorem traceHermitianDual_additiveGenPairCode_of_char_two [Algebra.IsSeparable F E]
    (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E} (hσ : Function.Involutive σ)
    (hne : σ ≠ AlgEquiv.refl) (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    traceHermitianDual σ m lam (additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂) =
      additiveGenPairCode w m lam⁻¹ ((X ^ m - C lam⁻¹) / g₂₂.reverse)
        ((C lam * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * (X ^ m - C lam⁻¹) *
          g₁₂.reverse) / (g₁₁.reverse * g₂₂.reverse))
        ((X ^ m - C lam⁻¹) / g₁₁.reverse) := by
  rw [additiveGenPairCode_def,
    traceHermitianDual_additiveCodeMapPhi2_of_char_two hchar hσ hne w hlam,
    symplecticDualQT2_codeOfGenPair hlam h]
  rfl

end TraceHermitianAdditive

section TraceHermitianFinite

variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

/-- Over a finite quadratic extension `E / F` of odd characteristic (`ringChar F ≠ 2`), there
exists a `finiteHermitianTraceForm F E 1`-diagonal basis `w` with nonzero second diagonal entry
`ε` (satisfying `¬ IsSquare (-ε)`) realizing the trace Hermitian dual via `scaledPhiBasis2` and
`euclideanDualQT2`. -/
theorem exists_hermitianTraceBasis_fin_two_traceHermitianDual (hchar : ringChar F ≠ 2)
    (hl : Module.finrank F E = 2) :
    ∃ (w : Module.Basis (Fin 2) F E) (ε : F), ∃ hε : ε ≠ 0, ¬ IsSquare (-ε) ∧
      finiteHermitianTraceForm F E 1 (w 0) (w 1) = 0 ∧
      finiteHermitianTraceForm F E 1 (w 1) (w 0) = 0 ∧
      finiteHermitianTraceForm F E 1 (w 0) (w 0) = 1 ∧
      finiteHermitianTraceForm F E 1 (w 1) (w 1) = ε ∧
      ∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 → ∀ (C : QTCode2 F m lam),
        traceHermitianDual (frobeniusPowAlgEquiv F E 1) m lam (additiveCodeMapPhi2 w m lam C) =
          (((euclideanDualQT2 m lam C).restrictScalars F).map
            (scaledPhiBasis2 w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup := by
  let _ := Fintype.ofFinite F
  have : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hchar)
  obtain ⟨ε₀, hε₀⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨w, ε, hε, _, hnsq, hw01, hw10, hw00, hw11, _⟩ :=
    exists_hermitianTraceBasis_fin_two (F := F) (E := E) hl hε₀
  refine ⟨w, ε, hε, hnsq, hw01, hw10, hw00, hw11, fun m _ lam hlam C ↦ ?_⟩
  rw [finiteHermitianTraceForm_def] at hw01 hw10 hw00 hw11
  exact traceHermitianDual_additiveCodeMapPhi2_of_diag hε hw01 hw10 hw00 hw11 hlam C

/-- Finite-field characteristic-`2` trace Hermitian inner-product identity using
`frobeniusPowAlgEquiv F E 1`. -/
theorem traceHermitianInner_phiBasis2_finite_char_two
    (hchar : ringChar F = 2) (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m] (lam : F)
    (g : CQuot F m lam × CQuot F m lam) (f : CQuot F m lam⁻¹ × CQuot F m lam⁻¹) :
    traceHermitianInner (frobeniusPowAlgEquiv F E 1) m lam
        (phiBasis2 w m lam g) (phiBasis2 w m lam⁻¹ f) =
      finiteHermitianTraceForm F E 1 (w 0) (w 1) * symplecticInnerQT2 m lam g f := by
  have hl : Module.finrank F E = 2 * 1 := by rw [Module.finrank_eq_card_basis w, Fintype.card_fin]
  rw [finiteHermitianTraceForm_def]
  exact traceHermitianInner_phiBasis2_of_char_two hchar (frobeniusPowAlgEquiv_involutive hl)
    (frobeniusPowAlgEquiv_ne_refl one_pos hl) w lam g f

/-- Finite-field characteristic-`2` trace Hermitian dual characterization using
`frobeniusPowAlgEquiv F E 1`. -/
theorem traceHermitianDual_additiveCodeMapPhi2_finite_char_two
    (hchar : ringChar F = 2) (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (C : QTCode2 F m lam) :
    traceHermitianDual (frobeniusPowAlgEquiv F E 1) m lam (additiveCodeMapPhi2 w m lam C) =
      additiveCodeMapPhi2 w m lam⁻¹ (symplecticDualQT2 m lam C) := by
  have hl : Module.finrank F E = 2 * 1 := by rw [Module.finrank_eq_card_basis w, Fintype.card_fin]
  exact traceHermitianDual_additiveCodeMapPhi2_of_char_two hchar
    (frobeniusPowAlgEquiv_involutive hl) (frobeniusPowAlgEquiv_ne_refl one_pos hl) w hlam C

/-- Finite-field characteristic-`2` explicit generators for the trace Hermitian dual of
`additiveGenPairCode` using `frobeniusPowAlgEquiv F E 1`. -/
theorem traceHermitianDual_additiveGenPairCode_finite_char_two
    (hchar : ringChar F = 2) (w : Module.Basis (Fin 2) F E) {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : F[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    traceHermitianDual (frobeniusPowAlgEquiv F E 1) m lam
        (additiveGenPairCode w m lam g₁₁ g₁₂ g₂₂) =
      additiveGenPairCode w m lam⁻¹ ((X ^ m - C lam⁻¹) / g₂₂.reverse)
        ((C lam * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * (X ^ m - C lam⁻¹) *
          g₁₂.reverse) / (g₁₁.reverse * g₂₂.reverse))
        ((X ^ m - C lam⁻¹) / g₁₁.reverse) := by
  have hl : Module.finrank F E = 2 * 1 := by rw [Module.finrank_eq_card_basis w, Fintype.card_fin]
  exact traceHermitianDual_additiveGenPairCode_of_char_two hchar
    (frobeniusPowAlgEquiv_involutive hl) (frobeniusPowAlgEquiv_ne_refl one_pos hl) w hlam h

end TraceHermitianFinite

end Papers.arxiv_2603_06309
