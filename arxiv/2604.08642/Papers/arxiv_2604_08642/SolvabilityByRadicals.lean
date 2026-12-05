module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Askold Khovanskii, "A necessary condition
   for solvability by radicals", arXiv:2604.08642, https://arxiv.org/abs/2604.08642. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08642.GaloisFoundations
public import Papers.arxiv_2604_08642.NormalChains
public import Papers.arxiv_2604_08642.RadicalNormalization
public import Papers.arxiv_2604_08642.CyclotomicRadicalGalois
public import Mathlib.FieldTheory.AbelRuffini

/-!
# Necessary Condition for Solvability by Radicals

Formalization of the main theorem of Askold Khovanskii's "A necessary condition for solvability
by radicals" (`arXiv:2604.08642`): if a polynomial equation over a field of characteristic zero is
solvable by radicals, then the Galois group of its splitting field is solvable, together with a
bridge to Mathlib's `solvableByRad`.

## Main declarations
- `Papers.arxiv_2604_08642.NestedNormalRadicalExt.toNestedNormalExt` and
  `Papers.arxiv_2604_08642.NestedNormalRadicalExt.isSolvable_top`: viewing a nested set of
  normal radical extensions as a nested set of normal extensions and proving solvability of its
  top Galois group.
- `Papers.arxiv_2604_08642.isSolvable_galoisGroup_of_isSolvableByRadicalsIn` and
  `Papers.arxiv_2604_08642.isSolvable_galoisGroup_of_isSolvableByRadicals`: if `P : K[X]` over a
  field `K` of characteristic zero is solvable by radicals, then the Galois group `E ≃ₐ[K] E` of
  any splitting field `E` of `P` over `K` is solvable.
- `Papers.arxiv_2604_08642.isSolvableByRadicals_iff_rootSet_subset_solvableByRad` and
  `Papers.arxiv_2604_08642.isSolvableByRadicals_of_irreducible_root_mem_solvableByRad`:
  characterization of `IsSolvableByRadicals K P` in terms of Mathlib's
  `solvableByRad K (AlgebraicClosure K)`.

## Source correspondence
Formalizes the main solvability theorem from the concluding section of
`Some_results_of_Galois_theory.tex` (`arXiv:2604.08642`), combining normalizations of radical
chains, commutativity of cyclotomic and multi-radical Galois steps, and quotient Galois groups
of normal intermediate fields, together with an equivalence to Mathlib's `solvableByRad`.

## Formalization Notes
None.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_08642

/-! ### Solvability of Nested Sets of Normal Radical Extensions -/

/-- View a nested set of normal radical extensions `K = E_0 ⊂ E_1 ⊂ ... ⊂ E_{n+1}` as a nested
set of normal extensions of length `n + 1`. -/
@[expose]
def NestedNormalRadicalExt.toNestedNormalExt {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (E : NestedNormalRadicalExt K L n) : NestedNormalExt K L (n + 1) where
  field := E.field
  base_eq := E.base_eq
  monotone := E.monotone
  normal_step := E.normal_step

/-- The intermediate fields of `E.toNestedNormalExt` coincide with those of `E`. -/
@[simp]
theorem NestedNormalRadicalExt.toNestedNormalExt_field {K L : Type*} [Field K] [Field L]
    [Algebra K L] {n : ℕ} (E : NestedNormalRadicalExt K L n) (i : Fin (n + 2)) :
    E.toNestedNormalExt.field i = E.field i :=
  rfl

/-- The top intermediate field of `E.toNestedNormalExt` coincides with `E.top`. -/
@[simp]
theorem NestedNormalRadicalExt.toNestedNormalExt_top {K L : Type*} [Field K] [Field L]
    [Algebra K L] {n : ℕ} (E : NestedNormalRadicalExt K L n) :
    E.toNestedNormalExt.top = E.top := by
  rw [NestedNormalExt.top_def, NestedNormalRadicalExt.top_def]
  rfl

private theorem isSplittingField_of_baseRingEquiv {R₁ R₂ E' : Type*} [Field R₁] [Field R₂]
    [Field E'] [Algebra R₁ E'] [Algebra R₂ E'] (e : R₁ ≃+* R₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ E' (e r) = algebraMap R₁ E' r)
    (P : R₁[X]) (hE : IsSplittingField R₁ E' P) :
    IsSplittingField R₂ E' (P.map e.toRingHom) := by
  have hcomp : (algebraMap R₂ E').comp e.toRingHom = algebraMap R₁ E' := RingHom.ext hcomm
  refine ⟨?_, ?_⟩
  · rw [Polynomial.map_map, hcomp]
    exact hE.splits
  · have hroots : (P.map e.toRingHom).rootSet E' = P.rootSet E' := by
      ext x
      simp only [mem_rootSet', Polynomial.map_map, hcomp, aeval_def, eval₂_map]
    rw [hroots, eq_top_iff]
    let A : Subalgebra R₁ E' :=
      { carrier := Algebra.adjoin R₂ (P.rootSet E')
        mul_mem' := fun ha hb ↦ Subalgebra.mul_mem _ ha hb
        one_mem' := Subalgebra.one_mem _
        add_mem' := fun ha hb ↦ Subalgebra.add_mem _ ha hb
        zero_mem' := Subalgebra.zero_mem _
        algebraMap_mem' := fun r ↦ by
          rw [← hcomm r]
          exact Subalgebra.algebraMap_mem _ (e r) }
    have hle : Algebra.adjoin R₁ (P.rootSet E') ≤ A :=
      Algebra.adjoin_le fun y hy ↦ Algebra.subset_adjoin hy
    intro x _
    exact hle (hE.adjoin_rootSet ▸ (Algebra.mem_top : x ∈ (⊤ : Subalgebra R₁ E')))

private theorem isSplittingField_X_pow_sub_one_of_baseRingEquiv {R₁ R₂ E' : Type*}
    [Field R₁] [Field R₂] [Field E'] [Algebra R₁ E'] [Algebra R₂ E'] (e : R₁ ≃+* R₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ E' (e r) = algebraMap R₁ E' r)
    (N : ℕ) (hE : IsSplittingField R₁ E' (X ^ N - 1)) :
    IsSplittingField R₂ E' (X ^ N - 1) := by
  have h := isSplittingField_of_baseRingEquiv e hcomm (X ^ N - 1) hE
  simpa using h

/-- The top Galois group `E.top ≃ₐ[K] E.top` of any nested set of normal radical extensions
`E : NestedNormalRadicalExt K L n` over a field `K` of characteristic zero is solvable. -/
theorem NestedNormalRadicalExt.isSolvable_top {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] {n : ℕ} (E : NestedNormalRadicalExt K L n) :
    Group.IsSolvable (E.top ≃ₐ[K] E.top) := by
  let C := E.toNestedNormalExt
  have hcomm : ∀ i : Fin (n + 1),
      let _ := C.stepAlgebra i
      IsMulCommutative (C.field i.succ ≃ₐ[C.field i.castSucc] C.field i.succ) := by
    intro i
    induction i using Fin.cases with
    | zero =>
      let inst0 : Algebra (E.field 0) (E.field 1) := C.stepAlgebra 0
      have hcz0 : CharZero (E.field 0) :=
        ⟨fun m n h ↦ Nat.cast_injective
          ((algebraMap K (E.field 0)).injective (by simpa only [map_natCast] using h))⟩
      let eK : K ≃+* E.field 0 :=
        (IntermediateField.botEquiv K L).symm.toRingEquiv.trans
          (IntermediateField.equivOfEq E.base_eq.symm).toRingEquiv
      have hcomm0 : ∀ r : K, @algebraMap (E.field 0) (E.field 1) _ _ inst0 (eK r) =
          algebraMap K (E.field 1) r :=
        fun _ ↦ Subtype.ext rfl
      have hsplit0 : @IsSplittingField (E.field 0) (E.field 1) _ _ inst0
          (X ^ E.cyclotomicDeg - 1) :=
        @isSplittingField_X_pow_sub_one_of_baseRingEquiv K (E.field 0) (E.field 1) _ _ _ _
          inst0 eK hcomm0 E.cyclotomicDeg E.first_splitting
      exact @isMulCommutative_of_isSplittingField_X_pow_sub_one_of_pos
        (E.field 0) (E.field 1) _ hcz0 _ inst0 E.cyclotomicDeg E.cyclotomicDeg_pos hsplit0
    | succ j =>
      let instj : Algebra (E.field j.succ.castSucc) (E.field j.succ.succ) := C.stepAlgebra j.succ
      have hcz : CharZero (E.field j.succ.castSucc) :=
        ⟨fun m n h ↦ Nat.cast_injective
          ((algebraMap K (E.field j.succ.castSucc)).injective
            (by simpa only [map_natCast] using h))⟩
      obtain ⟨_, hsplit_step⟩ := (isRelSplittingField_def _ _ _).mp (E.step_splitting j)
      have h1_le : E.field 1 ≤ E.field j.succ.castSucc :=
        E.monotone (Nat.succ_le_succ (Nat.zero_le j.val))
      let incl1 : E.field 1 →+* E.field j.succ.castSucc :=
        (IntermediateField.inclusion h1_le).toRingHom
      have hcyc1 : ((X ^ E.cyclotomicDeg - 1 : K[X]).map (algebraMap K (E.field 1))).Splits :=
        E.first_splitting.splits
      have hcycF : (X ^ E.cyclotomicDeg - 1 : (E.field j.succ.castSucc)[X]).Splits := by
        simpa [incl1] using hcyc1.map incl1
      have hdvd : (X ^ E.stepDeg j - 1 : (E.field j.succ.castSucc)[X]) ∣
          (X ^ E.cyclotomicDeg - 1 : (E.field j.succ.castSucc)[X]) := by
        obtain ⟨m, hm⟩ := E.stepDeg_dvd j
        rw [hm, pow_mul]
        exact sub_one_dvd_pow_sub_one (X ^ E.stepDeg j : (E.field j.succ.castSucc)[X]) m
      have hne : (X ^ E.cyclotomicDeg - 1 : (E.field j.succ.castSucc)[X]) ≠ 0 :=
        Polynomial.X_pow_sub_C_ne_zero E.cyclotomicDeg_pos 1
      have hroots : (X ^ E.stepDeg j - 1 : (E.field j.succ.castSucc)[X]).Splits :=
        Polynomial.Splits.of_dvd hcycF hne hdvd
      have hk_pos : 0 < E.stepDeg j :=
        Nat.pos_of_dvd_of_pos (E.stepDeg_dvd j) E.cyclotomicDeg_pos
      exact @isMulCommutative_of_isSplittingField_prod_finset
        (E.field j.succ.castSucc) (E.field j.succ.succ) _ hcz _ instj
        (E.stepDeg j) hk_pos (E.rootsBase j) hroots hsplit_step
  exact isSolvable_top_of_isMulCommutative_step C hcomm

/-! ### Necessary Condition for Solvability by Radicals -/

private theorem isSplittingField_of_algEquiv {K E₁ E₂ : Type*} [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (P : K[X]) (e : E₁ ≃ₐ[K] E₂)
    (hE₁ : IsSplittingField K E₁ P) : IsSplittingField K E₂ P := by
  have hcomp : (algebraMap K E₂) = e.toRingHom.comp (algebraMap K E₁) :=
    RingHom.ext fun k ↦ (e.commutes k).symm
  refine ⟨?_, ?_⟩
  · rw [hcomp, ← Polynomial.map_map]
    exact hE₁.splits.map e.toRingHom
  · have hroots : P.rootSet E₂ = e.toAlgHom '' P.rootSet E₁ := by
      ext y
      simp only [Set.mem_image, mem_rootSet', hcomp, ← Polynomial.map_map]
      have hinj : P.map (algebraMap K E₁) ≠ 0 ↔
          (P.map (algebraMap K E₁)).map e.toRingHom ≠ 0 := by
        refine ⟨fun h0 h ↦ h0 ?_, fun h h0 ↦ h (by rw [h0, Polynomial.map_zero])⟩
        ext n
        have h0' := congrArg (fun q : E₂[X] ↦ q.coeff n) h
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0'
        exact e.injective (h0'.trans (map_zero e.toRingEquiv).symm)
      refine ⟨fun ⟨hne, hy⟩ ↦ ⟨e.symm y, ⟨hinj.mpr hne, ?_⟩, e.apply_symm_apply y⟩, ?_⟩
      · rw [aeval_algHom_apply, hy, map_zero]
      · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
        exact ⟨hinj.mp hne, by rw [aeval_algHom_apply, hx, map_zero]⟩
    rw [hroots, ← AlgHom.map_adjoin, hE₁.adjoin_rootSet, Algebra.map_top]
    exact eq_top_iff.mpr fun y _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩

/-- If a polynomial `P : K[X]` over a field `K` of characteristic zero is solvable by radicals
inside an ambient extension `Ω / K`, then the Galois group `E ≃ₐ[K] E` of any splitting field
`E` of `P` over `K` is solvable. -/
theorem isSolvable_galoisGroup_of_isSolvableByRadicalsIn
    (K Ω : Type*) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (P : K[X])
    (hP : IsSolvableByRadicalsIn K Ω P) (E : Type*) [Field E] [Algebra K E]
    [IsSplittingField K E P] : Group.IsSolvable (E ≃ₐ[K] E) := by
  obtain ⟨n, R, ⟨π⟩⟩ := (isSolvableByRadicalsIn_def K Ω P).mp hP
  obtain ⟨E_norm, hN⟩ := exists_normalization K Ω R
  let eSplit : E ≃ₐ[K] P.SplittingField := IsSplittingField.algEquiv E P
  let ψ : R.top →ₐ[K] E_norm.top := R.topToNormalizationTop hN
  let φ : E →ₐ[K] E_norm.top := (ψ.comp π).comp eSplit.toAlgHom
  let B : IntermediateField K E_norm.top := φ.fieldRange
  let eEB : E ≃ₐ[K] B := φ.equivFieldRange
  have hB_split : IsSplittingField K B P :=
    isSplittingField_of_algEquiv P eEB ‹IsSplittingField K E P›
  have hB_fin : FiniteDimensional K B := IsSplittingField.finiteDimensional B P
  let _ : Algebra.IsAlgebraic K B := Algebra.IsAlgebraic.of_finite K B
  have hB_gal : IsGalois K B :=
    isGalois_iff.mpr ⟨inferInstance, Normal.of_isSplittingField P⟩
  have hKB : IsNormalExt K B :=
    (isNormalExt_iff_finiteDimensional_and_isGalois K B).mpr ⟨hB_fin, hB_gal⟩
  have hKE : IsNormalExt K E_norm.top := E_norm.isNormalExt_top
  let _ : B.fixingSubgroup.Normal :=
    fixingSubgroup_normal_of_isNormalExt K E_norm.top hKE B hKB
  let qEquiv := quotientFixingSubgroupMulEquiv K E_norm.top hKE B hKB
  have htop_solv : Group.IsSolvable (E_norm.top ≃ₐ[K] E_norm.top) := E_norm.isSolvable_top
  have hquot_solv :
      Group.IsSolvable ((E_norm.top ≃ₐ[K] E_norm.top) ⧸ B.fixingSubgroup) :=
    inferInstance
  have hB_solv : Group.IsSolvable (B ≃ₐ[K] B) :=
    Group.isSolvable_of_isSolvable_injective (f := qEquiv.symm.toMonoidHom) qEquiv.symm.injective
  exact Group.isSolvable_of_isSolvable_injective
    (f := eEB.autCongr.toMonoidHom) eEB.autCongr.injective

/-- If a polynomial `P : K[X]` over a field `K` of characteristic zero is solvable by radicals,
then the Galois group `E ≃ₐ[K] E` of any splitting field `E` of `P` over `K` is solvable. -/
theorem isSolvable_galoisGroup_of_isSolvableByRadicals
    (K : Type*) [Field K] [CharZero K] (P : K[X])
    (hP : IsSolvableByRadicals K P) (E : Type*) [Field E] [Algebra K E]
    [IsSplittingField K E P] : Group.IsSolvable (E ≃ₐ[K] E) :=
  isSolvable_galoisGroup_of_isSolvableByRadicalsIn K (AlgebraicClosure K) P
    ((isSolvableByRadicals_def K P).mp hP) E

/-! ### Equivalence with Mathlib's `solvableByRad` -/

private def radicalChainEmpty (K L : Type*) [Field K] [Field L] [Algebra K L] :
    RadicalChain K L 0 where
  field := fun _ ↦ ⊥
  deg := Fin.elim0
  gen := Fin.elim0
  base_eq := rfl
  deg_pos := fun i ↦ Fin.elim0 i
  pow_mem := fun i ↦ Fin.elim0 i
  step_eq := fun i ↦ Fin.elim0 i

private theorem radicalChainEmpty_top (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (radicalChainEmpty K L).top = ⊥ := by
  rw [RadicalChain.top_def]
  rfl

private def radicalChainInit {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (R : RadicalChain K L (n + 1)) : RadicalChain K L n where
  field j := R.field j.castSucc
  deg i := R.deg i.castSucc
  gen i := R.gen i.castSucc
  base_eq := R.base_eq
  deg_pos i := R.deg_pos i.castSucc
  pow_mem i := R.pow_mem i.castSucc
  step_eq i := R.step_eq i.castSucc

private theorem radicalChainInit_top {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (R : RadicalChain K L (n + 1)) :
    R.top = (radicalChainInit R).top ⊔ IntermediateField.adjoin K {R.gen (Fin.last n)} := by
  rw [RadicalChain.top_def, RadicalChain.top_def]
  exact R.step_eq (Fin.last n)

private def radicalChainSnoc {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (R : RadicalChain K L n) (d : ℕ) (hd : 0 < d) (a : L) (ha : a ^ d ∈ R.top) :
    RadicalChain K L (n + 1) where
  field := Fin.snoc R.field (R.top ⊔ IntermediateField.adjoin K {a})
  deg := Fin.snoc R.deg d
  gen := Fin.snoc R.gen a
  base_eq := by
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, R.base_eq]
  deg_pos := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]
      exact hd
    · rw [Fin.snoc_castSucc]
      exact R.deg_pos j
  pow_mem := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact ha
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact R.pow_mem j
  step_eq := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc]
      rfl
    · have hsucc : (j.castSucc : Fin (n + 1)).succ = (j.succ : Fin (n + 1)).castSucc := rfl
      rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact R.step_eq j

private theorem radicalChainSnoc_top {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (R : RadicalChain K L n) (d : ℕ) (hd : 0 < d) (a : L) (ha : a ^ d ∈ R.top) :
    (radicalChainSnoc R d hd a ha).top = R.top ⊔ IntermediateField.adjoin K {a} := by
  rw [RadicalChain.top_def]
  exact @Fin.snoc_last (n + 1) (fun _ ↦ IntermediateField K L)
    (R.top ⊔ IntermediateField.adjoin K {a}) R.field

private structure AppendChainResult (K L : Type*) [Field K] [Field L] [Algebra K L]
    {n₁ n₂ : ℕ} (R₁ : RadicalChain K L n₁) (R₂ : RadicalChain K L n₂) where
  chain : RadicalChain K L (n₁ + n₂)
  left_le : R₁.top ≤ chain.top
  right_le : R₂.top ≤ chain.top

private def radicalChainAppend {K L : Type*} [Field K] [Field L] [Algebra K L] {n₁ : ℕ}
    (R₁ : RadicalChain K L n₁) :
    ∀ {n₂ : ℕ} (R₂ : RadicalChain K L n₂), AppendChainResult K L R₁ R₂
  | 0, R₂ =>
    ⟨R₁, le_rfl, by
      have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
      rw [RadicalChain.top_def, h0, R₂.base_eq]
      exact bot_le⟩
  | m + 1, R₂ =>
    let R₂' := radicalChainInit R₂
    let ih := radicalChainAppend R₁ R₂'
    have hpow : R₂.gen (Fin.last m) ^ R₂.deg (Fin.last m) ∈ ih.chain.top := by
      have hmem : R₂.gen (Fin.last m) ^ R₂.deg (Fin.last m) ∈ R₂'.top := by
        rw [RadicalChain.top_def]
        exact R₂.pow_mem (Fin.last m)
      exact ih.right_le hmem
    let chain := radicalChainSnoc ih.chain (R₂.deg (Fin.last m))
      (R₂.deg_pos (Fin.last m)) (R₂.gen (Fin.last m)) hpow
    have htop : chain.top =
        ih.chain.top ⊔ IntermediateField.adjoin K {R₂.gen (Fin.last m)} :=
      radicalChainSnoc_top ih.chain (R₂.deg (Fin.last m))
        (R₂.deg_pos (Fin.last m)) (R₂.gen (Fin.last m)) hpow
    ⟨chain,
      le_trans ih.left_le (htop ▸ le_sup_left),
      by
        rw [htop, radicalChainInit_top R₂]
        exact sup_le_sup_right ih.right_le _⟩

private theorem radicalChain_top_le_solvableByRad {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (R : RadicalChain K L n) : R.top ≤ solvableByRad K L := by
  have hfield : ∀ j : Fin (n + 1), R.field j ≤ solvableByRad K L := by
    intro j
    induction j using Fin.induction with
    | zero =>
      rw [R.field_zero]
      exact bot_le
    | succ i ih =>
      rw [R.step_eq i]
      refine sup_le ih (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_)
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact solvableByRad.rad_mem (R.deg_pos i).ne' (ih (R.pow_mem i))
  rw [RadicalChain.top_def]
  exact hfield ⟨n, Nat.lt_succ_self n⟩

private theorem exists_radicalChain_of_mem_solvableByRad {K L : Type*} [Field K] [Field L]
    [Algebra K L] {x : L} (hx : x ∈ solvableByRad K L) :
    ∃ (n : ℕ) (R : RadicalChain K L n), x ∈ R.top := by
  induction hx using solvableByRad.induction with
  | mem k =>
    refine ⟨0, radicalChainEmpty K L, ?_⟩
    rw [radicalChainEmpty_top]
    exact algebraMap_mem _ k
  | add a b _ _ iha ihb =>
    obtain ⟨n₁, R₁, ha⟩ := iha
    obtain ⟨n₂, R₂, hb⟩ := ihb
    let res := radicalChainAppend R₁ R₂
    exact ⟨n₁ + n₂, res.chain, add_mem (res.left_le ha) (res.right_le hb)⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨n₁, R₁, ha⟩ := iha
    obtain ⟨n₂, R₂, hb⟩ := ihb
    let res := radicalChainAppend R₁ R₂
    exact ⟨n₁ + n₂, res.chain, mul_mem (res.left_le ha) (res.right_le hb)⟩
  | rad d a hd _ iha =>
    obtain ⟨n, R, ha⟩ := iha
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    refine ⟨n + 1, radicalChainSnoc R d hd_pos a ha, ?_⟩
    rw [radicalChainSnoc_top]
    have hle : IntermediateField.adjoin K {a} ≤ R.top ⊔ IntermediateField.adjoin K {a} :=
      le_sup_right
    exact hle (IntermediateField.subset_adjoin K {a} rfl)

private theorem exists_radicalChain_of_finset_subset_solvableByRad
    (K L : Type*) [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, x ∈ solvableByRad K L) :
    ∃ (n : ℕ) (R : RadicalChain K L n), (s : Set L) ⊆ R.top := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, radicalChainEmpty K L, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n₁, R₁, ha⟩ := exists_radicalChain_of_mem_solvableByRad
      (hs a (Finset.mem_insert_self a s))
    obtain ⟨n₂, R₂, hs'⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    let res := radicalChainAppend R₁ R₂
    refine ⟨n₁ + n₂, res.chain, ?_⟩
    intro x hx
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact res.left_le ha
    · exact res.right_le (hs' hx)

/-- Over a field `K`, a nonzero polynomial `P : K[X]` is solvable by radicals in the sense of
`IsSolvableByRadicals K P` if and only if every root of `P` in `AlgebraicClosure K` belongs to
Mathlib's `solvableByRad K (AlgebraicClosure K)`. -/
theorem isSolvableByRadicals_iff_rootSet_subset_solvableByRad
    (K : Type*) [Field K] (P : K[X]) (hP : P ≠ 0) :
    IsSolvableByRadicals K P ↔
      ∀ r ∈ P.rootSet (AlgebraicClosure K), r ∈ solvableByRad K (AlgebraicClosure K) := by
  let L := AlgebraicClosure K
  refine ⟨fun hsol r hr ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨n, R, ⟨φ⟩⟩ :=
      (isSolvableByRadicalsIn_def K L P).mp ((isSolvableByRadicals_def K P).mp hsol)
    let S : IntermediateField K L := IntermediateField.adjoin K (P.rootSet L)
    have hS_split : IsSplittingField K S P :=
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    let e : S ≃ₐ[K] P.SplittingField := IsSplittingField.algEquiv S P
    let ψ : S →ₐ[K] L := R.top.val.comp (φ.comp e.toAlgHom)
    have hmap : ∀ (x : L) (hx : x ∈ P.rootSet L),
        ψ ⟨x, IntermediateField.subset_adjoin K _ hx⟩ ∈ P.rootSet L := by
      intro x hx
      have hx_aeval : aeval x P = 0 := (mem_rootSet_of_ne hP).mp hx
      rw [mem_rootSet_of_ne hP]
      have hval := (aeval_algHom_apply S.val ⟨x, IntermediateField.subset_adjoin K _ hx⟩ P).symm
      have hxS : aeval (⟨x, IntermediateField.subset_adjoin K _ hx⟩ : S) P = 0 :=
        S.val.injective (hval.trans (hx_aeval.trans (map_zero S.val).symm))
      rw [aeval_algHom_apply, hxS, map_zero]
    let f : P.rootSet L → P.rootSet L :=
      fun x ↦ ⟨ψ ⟨x.1, IntermediateField.subset_adjoin K _ x.2⟩, hmap x.1 x.2⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h1 : (f x).1 = (f y).1 := congrArg Subtype.val hxy
      change ψ ⟨x.1, IntermediateField.subset_adjoin K _ x.2⟩ =
        ψ ⟨y.1, IntermediateField.subset_adjoin K _ y.2⟩ at h1
      have h2 : (⟨x.1, IntermediateField.subset_adjoin K _ x.2⟩ : S) =
          ⟨y.1, IntermediateField.subset_adjoin K _ y.2⟩ :=
        ψ.injective h1
      have h3 : (⟨x.1, IntermediateField.subset_adjoin K _ x.2⟩ : S).1 =
          (⟨y.1, IntermediateField.subset_adjoin K _ y.2⟩ : S).1 :=
        Subtype.ext_iff.mp h2
      exact Subtype.ext h3
    have hfin : Finite (P.rootSet L) := (P.rootSet L).toFinite
    have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
    obtain ⟨⟨x, hx⟩, hfx⟩ := hf_surj ⟨r, hr⟩
    have hr_eq : r = (φ (e ⟨x, IntermediateField.subset_adjoin K _ hx⟩) : L) :=
      (Subtype.ext_iff.mp hfx).symm
    rw [hr_eq]
    exact radicalChain_top_le_solvableByRad R
      (φ (e ⟨x, IntermediateField.subset_adjoin K _ hx⟩)).2
  · classical
    have hfin : Finite (P.rootSet L) := (P.rootSet L).toFinite
    let _ : Fintype (P.rootSet L) := Fintype.ofFinite (P.rootSet L)
    let s : Finset L := (P.rootSet L).toFinset
    have hs : ∀ x ∈ s, x ∈ solvableByRad K L :=
      fun x hx ↦ hr x (Set.mem_toFinset.mp hx)
    obtain ⟨n, R, hsR⟩ := exists_radicalChain_of_finset_subset_solvableByRad K L s hs
    have hroot_sub : P.rootSet L ⊆ R.top :=
      fun x hx ↦ hsR (Set.mem_toFinset.mpr hx)
    let S : IntermediateField K L := IntermediateField.adjoin K (P.rootSet L)
    have hS_le : S ≤ R.top := IntermediateField.adjoin_le_iff.mpr hroot_sub
    have hS_split : IsSplittingField K S P :=
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    let e : P.SplittingField ≃ₐ[K] S := (IsSplittingField.algEquiv S P).symm
    rw [isSolvableByRadicals_def, isSolvableByRadicalsIn_def]
    exact ⟨n, R, ⟨(IntermediateField.inclusion hS_le).comp e.toAlgHom⟩⟩

private theorem algHom_mem_solvableByRad {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ψ : L →ₐ[K] L) {x : L} (hx : x ∈ solvableByRad K L) : ψ x ∈ solvableByRad K L := by
  induction hx using solvableByRad.induction with
  | mem c =>
    rw [AlgHom.commutes]
    exact algebraMap_mem _ c
  | add a b _ _ iha ihb =>
    rw [map_add]
    exact add_mem iha ihb
  | mul a b _ _ iha ihb =>
    rw [map_mul]
    exact mul_mem iha ihb
  | rad d a hd _ iha =>
    rw [map_pow] at iha
    exact solvableByRad.rad_mem hd iha

/-- If `P : K[X]` is irreducible over a field `K` and some root of `P` in `AlgebraicClosure K`
belongs to `solvableByRad K (AlgebraicClosure K)`, then `P` is solvable by radicals over `K`. -/
theorem isSolvableByRadicals_of_irreducible_root_mem_solvableByRad
    (K : Type*) [Field K] (P : K[X]) (hP : Irreducible P)
    {r : AlgebraicClosure K} (hr_root : r ∈ P.rootSet (AlgebraicClosure K))
    (hr_solv : r ∈ solvableByRad K (AlgebraicClosure K)) :
    IsSolvableByRadicals K P := by
  let L := AlgebraicClosure K
  rw [isSolvableByRadicals_iff_rootSet_subset_solvableByRad K P hP.ne_zero]
  intro r₂ hr₂
  let Q : K[X] := P * C P.leadingCoeff⁻¹
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP.ne_zero
  have hQ_mon : Q.Monic := monic_mul_leadingCoeff_inv hP.ne_zero
  have hQ_assoc : Associated P Q :=
    ⟨⟨C P.leadingCoeff⁻¹, C P.leadingCoeff,
      by rw [← C_mul, inv_mul_cancel₀ hlc, C_1],
      by rw [← C_mul, mul_inv_cancel₀ hlc, C_1]⟩, rfl⟩
  have hQ_irred : Irreducible Q := hQ_assoc.irreducible hP
  have hr₂_aeval : aeval r₂ Q = 0 := by
    rw [aeval_mul, (mem_rootSet_of_ne hP.ne_zero).mp hr₂, zero_mul]
  have hint : IsIntegral K r := Algebra.IsIntegral.isIntegral r
  let Fr : IntermediateField K L := IntermediateField.adjoin K {r}
  let pb : PowerBasis K Fr := IntermediateField.adjoin.powerBasis hint
  have hpb_aeval : aeval pb.gen Q = 0 := by
    have hval := (aeval_algHom_apply Fr.val pb.gen Q).symm
    have hr_aeval : aeval (Fr.val pb.gen) Q = 0 := by
      change aeval r Q = 0
      rw [aeval_mul, (mem_rootSet_of_ne hP.ne_zero).mp hr_root, zero_mul]
    exact Fr.val.injective (hval.trans (hr_aeval.trans (map_zero Fr.val).symm))
  have hmin_pb : minpoly K pb.gen = Q :=
    (minpoly.eq_of_irreducible_of_monic hQ_irred hpb_aeval hQ_mon).symm
  have haeval : aeval r₂ (minpoly K pb.gen) = 0 := by
    rw [hmin_pb]
    exact hr₂_aeval
  let φ : Fr →ₐ[K] L := pb.lift r₂ haeval
  let ψ : L →ₐ[K] L := AlgHom.liftNormal φ L
  have hψr : ψ r = r₂ := by
    have hr_gen : r = algebraMap Fr L pb.gen := rfl
    rw [hr_gen, AlgHom.liftNormal_commutes]
    exact pb.lift_gen r₂ haeval
  rw [← hψr]
  exact algHom_mem_solvableByRad ψ hr_solv

end Papers.arxiv_2604_08642
