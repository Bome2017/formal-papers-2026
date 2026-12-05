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
public import Papers.arxiv_2603_06309.Structure

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# General Index-$l$ Additive Constacyclic Codes, Duals, and Example 9.8

Formalization of Section 9 of Abdukhalikov and Verma, *Quasi-twisted codes and their connection
with additive constacyclic codes over finite fields* (`arXiv:2603.06309v2`), in Lean under
standard Lean axioms.

## Main declarations

* `scaledLastPhiBasis`, `scaledLastPhiBasis_def`, `scaledLastPhiBasis_apply`,
  `scaledLastPhiBasis_symm_apply`.
* `traceEuclideanInner_phiBasis_of_isAlmostSelfDualBasisWith`,
  `traceEuclideanDual_additiveCodeMapPhi_of_isAlmostSelfDualBasisWith`,
  `exists_almostSelfDualBasis_traceEuclidean_of_finite`,
  `exists_almostSelfDualBasis_nonsquare_traceEuclidean_of_finite` (Theorem 9.1).
* `traceEuclideanInner_phiBasis_of_isSelfDualBasis`,
  `traceEuclideanDual_additiveCodeMapPhi_of_isSelfDualBasis`,
  `exists_selfDualBasis_traceEuclidean_iff_of_finite` (Theorem 9.2).
* `traceHermitianInner_phiBasis_of_isAlmostOrthonormalBasis`,
  `traceHermitianDual_additiveCodeMapPhi_of_isAlmostOrthonormalBasis`,
  `traceHermitianInner_phiBasis_of_isOrthonormalBasis`,
  `traceHermitianDual_additiveCodeMapPhi_of_isOrthonormalBasis`,
  `exists_hermitianTraceBasis_traceHermitian_of_finite` (Theorem 9.5).
* `symplecticInnerAdditiveGen`, `symplecticInnerAdditiveGen_def`,
  `symplecticInnerAdditiveGen_apply`, `symplecticInnerAdditiveGen_phiBasis`,
  `symplecticDualAdditiveGen`, `symplecticDualAdditiveGen_def`,
  `isAdditiveConstacyclicCode_symplecticDualAdditiveGen`, `mem_symplecticDualAdditiveGen_iff`,
  `symplecticDualAdditiveGen_additiveCodeMapPhi`,
  `traceHermitianInner_phiBasis_of_symplectic`,
  `traceHermitianDual_additiveCodeMapPhi_of_symplectic`,
  `exists_symplecticBasis_traceHermitian_of_char_two`,
  `exists_symplecticBasis_traceHermitian_of_finite` (Theorem 9.7).
* `example_9_8_additive_cyclic_zmod_two`, `example_9_8_span_generators`,
  `example_9_8_galoisField_two_two` (Example 9.8).

## Source correspondence

* Section 9: Theorems 9.1, 9.2, 9.5, 9.7, and Example 9.8.
-/

public section

open Finset Polynomial TauCeti Module

namespace Papers.arxiv_2603_06309

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot
local notation "QTMod" => QuasiTwistedModule
local notation "QTCode" => QuasiTwistedCode

/-! #### Scaled basis isomorphism and Theorems 9.1 and 9.2 (trace Euclidean case) -/

section TraceEuclideanGeneral

/-- Variant of `phiBasis` scaling the last coordinate (`i.1 + 1 = l`) by a nonzero `c : F`. -/
noncomputable def scaledLastPhiBasis {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (mu c : F) (hc : c ≠ 0) :
    QTMod F m l mu ≃ₗ[F] CQuot E m (algebraMap F E mu) where
  toFun f := ∑ i : Fin l, (if i.1 + 1 = l then c else 1) • (w i • cquotAlgMap F E m mu (f i))
  invFun a i := (if i.1 + 1 = l then c⁻¹ else 1) • ((phiBasis w m mu).symm a i)
  map_add' f g := by
    simp only [Pi.add_apply, map_add, smul_add, sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, cquotAlgMap_smul, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm (w i) a, smul_comm (if i.1 + 1 = l then c else 1) a]
  left_inv f := by
    have hsum : (∑ i : Fin l, (if i.1 + 1 = l then c else 1) •
        (w i • cquotAlgMap F E m mu (f i))) =
        phiBasis w m mu (fun i ↦ (if i.1 + 1 = l then c else 1) • f i) := by
      rw [phiBasis_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [cquotAlgMap_smul, smul_comm (w i)]
    ext i; dsimp only; rw [hsum, (phiBasis w m mu).symm_apply_apply]
    by_cases hi : i.1 + 1 = l <;> simp [hi, hc]
  right_inv a := by
    have hsum : (∑ i : Fin l, (if i.1 + 1 = l then c else 1) •
        (w i • cquotAlgMap F E m mu
          ((if i.1 + 1 = l then c⁻¹ else 1) • ((phiBasis w m mu).symm a i)))) =
        phiBasis w m mu ((phiBasis w m mu).symm a) := by
      rw [phiBasis_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [cquotAlgMap_smul, smul_comm (w i), smul_smul]
      by_cases hi : i.1 + 1 = l <;> simp [hi, hc]
    dsimp only; rw [hsum, (phiBasis w m mu).apply_symm_apply]

/-- Relation between `scaledLastPhiBasis` and `phiBasis`. -/
theorem scaledLastPhiBasis_def {F E : Type*} [Field F] [CommRing E] [Algebra F E] {l : ℕ}
    (w : Module.Basis (Fin l) F E) (m : ℕ) (mu c : F) (hc : c ≠ 0) (f : QTMod F m l mu) :
    scaledLastPhiBasis w m mu c hc f =
      phiBasis w m mu (fun i ↦ (if i.1 + 1 = l then c else 1) • f i) := by
  change (∑ i : Fin l, (if i.1 + 1 = l then c else 1) • (w i • cquotAlgMap F E m mu (f i))) = _
  rw [phiBasis_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [cquotAlgMap_smul, smul_comm (w i)]

/-- Pointwise evaluation of `scaledLastPhiBasis`. -/
@[simp, grind =]
theorem scaledLastPhiBasis_apply {F E : Type*} [Field F] [CommRing E] [Algebra F E] {l : ℕ}
    (w : Module.Basis (Fin l) F E) (m : ℕ) (mu c : F) (hc : c ≠ 0) (f : QTMod F m l mu) :
    scaledLastPhiBasis w m mu c hc f =
      ∑ i : Fin l, (if i.1 + 1 = l then c else 1) • (w i • cquotAlgMap F E m mu (f i)) := by
  rfl

/-- Pointwise evaluation of `(scaledLastPhiBasis w m mu c hc).symm`. -/
@[simp, grind =]
theorem scaledLastPhiBasis_symm_apply {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (mu c : F) (hc : c ≠ 0)
    (a : CQuot E m (algebraMap F E mu)) (i : Fin l) :
    (scaledLastPhiBasis w m mu c hc).symm a i =
      (if i.1 + 1 = l then c⁻¹ else 1) • ((phiBasis w m mu).symm a i) := by
  rfl

private lemma scaledLastPhiBasis_one_eq_phiBasis {F E : Type*} [Field F] [CommRing E]
    [Algebra F E] {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (mu : F) :
    (scaledLastPhiBasis w m mu 1 one_ne_zero).toLinearMap = (phiBasis w m mu).toLinearMap := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, scaledLastPhiBasis_def]
  simp

private lemma sum_almost_ortho_inner_aux {F : Type*} [Field F] {l m : ℕ} [NeZero m] {lam : F}
    (ε : F) (G : Fin l → Fin l → F) (hG_off : ∀ i j : Fin l, i ≠ j → G i j = 0)
    (hG_init : ∀ i : Fin l, i.1 + 1 < l → G i i = 1)
    (hG_last : ∀ h : 0 < l,
      G ⟨l - 1, Nat.sub_lt h zero_lt_one⟩ ⟨l - 1, Nat.sub_lt h zero_lt_one⟩ = ε)
    (g : QTMod F m l lam) (f : QTMod F m l lam⁻¹) :
    (∑ i : Fin l, ∑ j : Fin l, G i j * euclideanInnerQuot m lam (g i) (f j)) =
      ∑ i : Fin l, if i.1 + 1 = l then ε * euclideanInnerQuot m lam (g i) (f i)
        else euclideanInnerQuot m lam (g i) (f i) := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hG_off i j hj.symm, zero_mul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  split_ifs with hlast
  · have hl : 0 < l := Nat.zero_lt_of_lt i.2
    have hi_eq : i = ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, hG_last hl]
  · have hi_lt : i.1 < l := i.2
    rw [hG_init i (by omega), one_mul]

private lemma dual_eq_map_scaledLastPhiBasis_aux {F E : Type*} [Field F] [Field E] [Algebra F E]
    {l m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0) {w : Module.Basis (Fin l) F E}
    {ε : F} (hε : ε ≠ 0)
    (P : CQuot E m (algebraMap F E lam) → CQuot E m (algebraMap F E lam⁻¹) → F)
    (D : AddSubgroup (CQuot E m (algebraMap F E lam⁻¹)))
    (hP : ∀ (g : QTMod F m l lam) (f : QTMod F m l lam⁻¹),
      P (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
        ∑ i : Fin l, if i.1 + 1 = l then ε * euclideanInnerQuot m lam (g i) (f i)
          else euclideanInnerQuot m lam (g i) (f i))
    (C : QTCode F m l lam)
    (hDC : ∀ y : CQuot E m (algebraMap F E lam⁻¹),
      y ∈ D ↔ ∀ a ∈ additiveCodeMapPhi w m lam C, P a y = 0) :
    D = (((euclideanDualQT m l lam C).restrictScalars F).map
      (scaledLastPhiBasis w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup := by
  let e := scaledLastPhiBasis w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)
  have hP_e : ∀ (c : QTMod F m l lam) (d : QTMod F m l lam⁻¹),
      P (phiBasis w m lam c) (e d) = euclideanInnerQT m l lam c d := fun c d ↦ by
    rw [show e d = phiBasis w m lam⁻¹ (fun i ↦ (if i.1 + 1 = l then ε⁻¹ else 1) • d i) from
      scaledLastPhiBasis_def w m lam⁻¹ ε⁻¹ (inv_ne_zero hε) d, hP, euclideanInnerQT_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [euclideanInnerQuot_smul_right, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]
    · rw [one_smul]
  ext y
  change y ∈ D ↔ y ∈ ((euclideanDualQT m l lam C).restrictScalars F).map e.toLinearMap
  rw [hDC y, Submodule.mem_map]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change e.symm y ∈ euclideanDualQT m l lam C
    rw [mem_euclideanDualQT_iff hlam]
    intro c hc
    rw [← hP_e c (e.symm y), e.apply_symm_apply]
    exact hy (phiBasis w m lam c) ((mem_additiveCodeMapPhi w m lam C _).mpr ⟨c, hc, rfl⟩)
  · rintro ⟨d, hd, rfl⟩ a ha
    obtain ⟨c, hc, rfl⟩ := (mem_additiveCodeMapPhi w m lam C a).mp ha
    change d ∈ euclideanDualQT m l lam C at hd
    rw [mem_euclideanDualQT_iff hlam] at hd
    rw [LinearEquiv.coe_coe, hP_e]
    exact hd c hc

/-- **Trace Euclidean pairing in an almost self-dual basis**: for any `F`-basis `w` of `E`
satisfying `IsAlmostSelfDualBasisWith w ε`, `traceEuclideanInner` on `phiBasis w` weights the
last coordinate by `ε` and all preceding coordinates by `1`. -/
theorem traceEuclideanInner_phiBasis_of_isAlmostSelfDualBasisWith {F E : Type*} [Field F]
    [Field E] [Algebra F E] {l : ℕ} {w : Module.Basis (Fin l) F E} {m : ℕ} [NeZero m]
    {lam ε : F} (hw : IsAlmostSelfDualBasisWith w ε) (g : QTMod F m l lam)
    (f : QTMod F m l lam⁻¹) :
    traceEuclideanInner m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
      ∑ i : Fin l, if i.1 + 1 = l then ε * euclideanInnerQuot m lam (g i) (f i)
        else euclideanInnerQuot m lam (g i) (f i) := by
  rw [traceEuclideanInner_phiBasis]
  have hw' := isAlmostSelfDualBasisWith_iff.mp hw
  exact sum_almost_ortho_inner_aux ε (fun i j ↦ Algebra.trace F E (w i * w j))
    (isTraceOrthogonalBasis_iff.mp hw'.1) hw'.2.1 hw'.2.2 g f

/-- **Trace Euclidean dual under an almost self-dual basis**: for `lam ≠ 0`, `ε ≠ 0`, and
`IsAlmostSelfDualBasisWith w ε`, `traceEuclideanDual` corresponds to `euclideanDualQT` via
`scaledLastPhiBasis` with last-coordinate factor `ε⁻¹`. -/
theorem traceEuclideanDual_additiveCodeMapPhi_of_isAlmostSelfDualBasisWith {F E : Type*} [Field F]
    [Field E] [Algebra F E] {l : ℕ} {w : Module.Basis (Fin l) F E} {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) {ε : F} (hε : ε ≠ 0) (hw : IsAlmostSelfDualBasisWith w ε)
    (C : QTCode F m l lam) :
    traceEuclideanDual m lam (additiveCodeMapPhi w m lam C) =
      (((euclideanDualQT m l lam C).restrictScalars F).map
        (scaledLastPhiBasis w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup := by
  refine dual_eq_map_scaledLastPhiBasis_aux hlam hε (traceEuclideanInner m lam)
    (traceEuclideanDual m lam (additiveCodeMapPhi w m lam C))
    (traceEuclideanInner_phiBasis_of_isAlmostSelfDualBasisWith hw) C fun y ↦ ?_
  exact mem_traceEuclideanDual_iff hlam (isAdditiveConstacyclicCode_additiveCodeMapPhi w m lam C)

/-- Finite-field specialization of the almost self-dual trace Euclidean duality theorem using
`exists_isAlmostSelfDualBasis`. -/
theorem exists_almostSelfDualBasis_traceEuclidean_of_finite (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] :
    ∃ (w : Module.Basis (Fin (Module.finrank F E)) F E) (ε : F) (hε : ε ≠ 0),
      IsAlmostSelfDualBasisWith w ε ∧
      (∀ (m : ℕ) [NeZero m] (lam : F) (g : QTMod F m (Module.finrank F E) lam)
        (f : QTMod F m (Module.finrank F E) lam⁻¹),
        traceEuclideanInner m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
          ∑ i : Fin (Module.finrank F E),
            if i.1 + 1 = Module.finrank F E then ε * euclideanInnerQuot m lam (g i) (f i)
            else euclideanInnerQuot m lam (g i) (f i)) ∧
      (∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 →
        ∀ C : QTCode F m (Module.finrank F E) lam,
        traceEuclideanDual m lam (additiveCodeMapPhi w m lam C) =
          (((euclideanDualQT m (Module.finrank F E) lam C).restrictScalars F).map
            (scaledLastPhiBasis w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup) := by
  obtain ⟨w, hw⟩ := exists_isAlmostSelfDualBasis F E
  obtain ⟨ε, hε, hwε⟩ := isAlmostSelfDualBasis_iff.mp hw
  exact ⟨w, ε, hε, hwε,
    fun m _ lam g f ↦ traceEuclideanInner_phiBasis_of_isAlmostSelfDualBasisWith hwε g f,
    fun m _ lam hlam C ↦
      traceEuclideanDual_additiveCodeMapPhi_of_isAlmostSelfDualBasisWith hlam hε hwε C⟩

/-- Explicit non-square-`ε` specialization of Theorem 9.1: when `ringChar F ≠ 2` and
`Even (Module.finrank F E)`, for any non-square `ε : F` there exists an almost self-dual basis
`w` with last trace `ε` realizing `traceEuclideanInner` and `traceEuclideanDual`. -/
theorem exists_almostSelfDualBasis_nonsquare_traceEuclidean_of_finite (F E : Type*) [Field F]
    [Finite F] [Field E] [Finite E] [Algebra F E] (hchar : ringChar F ≠ 2)
    (heven : Even (Module.finrank F E)) {ε : F} (hε : ¬ IsSquare ε) :
    ∃ w : Module.Basis (Fin (Module.finrank F E)) F E,
      IsAlmostSelfDualBasisWith w ε ∧
      (∀ (m : ℕ) [NeZero m] (lam : F) (g : QTMod F m (Module.finrank F E) lam)
        (f : QTMod F m (Module.finrank F E) lam⁻¹),
        traceEuclideanInner m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
          ∑ i : Fin (Module.finrank F E),
            if i.1 + 1 = Module.finrank F E then ε * euclideanInnerQuot m lam (g i) (f i)
            else euclideanInnerQuot m lam (g i) (f i)) ∧
      (∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 →
        ∀ C : QTCode F m (Module.finrank F E) lam,
        traceEuclideanDual m lam (additiveCodeMapPhi w m lam C) =
          (((euclideanDualQT m (Module.finrank F E) lam C).restrictScalars F).map
            (scaledLastPhiBasis w m lam⁻¹ ε⁻¹
              (inv_ne_zero (fun h0 ↦ hε (h0 ▸ IsSquare.zero)))).toLinearMap).toAddSubgroup) := by
  have hε0 : ε ≠ 0 := fun h0 ↦ hε (h0 ▸ IsSquare.zero)
  obtain ⟨w, hw⟩ := exists_isAlmostSelfDualBasisWith_of_even (F := F) (E := E) hchar heven hε
  exact ⟨w, hw,
    fun m _ lam g f ↦ traceEuclideanInner_phiBasis_of_isAlmostSelfDualBasisWith hw g f,
    fun m _ lam hlam C ↦
      traceEuclideanDual_additiveCodeMapPhi_of_isAlmostSelfDualBasisWith hlam hε0 hw C⟩

/-- **Trace Euclidean pairing in a self-dual basis**: when `IsSelfDualBasis w`,
`traceEuclideanInner` on `phiBasis w` coincides with `euclideanInnerQT`. -/
theorem traceEuclideanInner_phiBasis_of_isSelfDualBasis {F E : Type*} [Field F] [Field E]
    [Algebra F E] {l : ℕ} {w : Module.Basis (Fin l) F E} {m : ℕ} [NeZero m] {lam : F}
    (hw : IsSelfDualBasis w) (g : QTMod F m l lam) (f : QTMod F m l lam⁻¹) :
    traceEuclideanInner m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
      euclideanInnerQT m l lam g f := by
  rw [traceEuclideanInner_phiBasis_of_isAlmostSelfDualBasisWith
    (isAlmostSelfDualBasisWith_one_iff.mpr hw)]
  simp [euclideanInnerQT_apply]

/-- **Trace Euclidean dual in a self-dual basis**: for `lam ≠ 0` and `IsSelfDualBasis w`,
`traceEuclideanDual` commutes with `additiveCodeMapPhi` and `euclideanDualQT`. -/
theorem traceEuclideanDual_additiveCodeMapPhi_of_isSelfDualBasis {F E : Type*} [Field F] [Field E]
    [Algebra F E] {l : ℕ} {w : Module.Basis (Fin l) F E} {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (hw : IsSelfDualBasis w) (C : QTCode F m l lam) :
    traceEuclideanDual m lam (additiveCodeMapPhi w m lam C) =
      additiveCodeMapPhi w m lam⁻¹ (euclideanDualQT m l lam C) := by
  rw [traceEuclideanDual_additiveCodeMapPhi_of_isAlmostSelfDualBasisWith hlam one_ne_zero
    (isAlmostSelfDualBasisWith_one_iff.mpr hw)]
  have hinv : (1 : F)⁻¹ = 1 := inv_one
  ext y
  change y ∈ ((euclideanDualQT m l lam C).restrictScalars F).map
      (scaledLastPhiBasis w m lam⁻¹ (1 : F)⁻¹ (inv_ne_zero one_ne_zero)).toLinearMap ↔
    y ∈ additiveCodeMapPhi w m lam⁻¹ (euclideanDualQT m l lam C)
  simp_rw [hinv, scaledLastPhiBasis_one_eq_phiBasis]
  rw [Submodule.mem_map, mem_additiveCodeMapPhi]
  rfl

/-- Finite-field criterion combining `exists_isSelfDualBasis_iff` with self-dual trace Euclidean
duality. -/
theorem exists_selfDualBasis_traceEuclidean_iff_of_finite (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] :
    (∃ w : Module.Basis (Fin (Module.finrank F E)) F E, IsSelfDualBasis w ∧
      (∀ (m : ℕ) [NeZero m] (lam : F) (g : QTMod F m (Module.finrank F E) lam)
        (f : QTMod F m (Module.finrank F E) lam⁻¹),
        traceEuclideanInner m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
          euclideanInnerQT m (Module.finrank F E) lam g f) ∧
      (∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 →
        ∀ C : QTCode F m (Module.finrank F E) lam,
        traceEuclideanDual m lam (additiveCodeMapPhi w m lam C) =
          additiveCodeMapPhi w m lam⁻¹ (euclideanDualQT m (Module.finrank F E) lam C))) ↔
      (ringChar F = 2 ∨ (ringChar F ≠ 2 ∧ Odd (Module.finrank F E))) := by
  rw [← exists_isSelfDualBasis_iff F E]
  refine ⟨fun ⟨w, hw, _, _⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw,
    fun m _ lam g f ↦ traceEuclideanInner_phiBasis_of_isSelfDualBasis hw g f,
    fun m _ lam hlam C ↦ traceEuclideanDual_additiveCodeMapPhi_of_isSelfDualBasis hlam hw C⟩⟩

end TraceEuclideanGeneral

/-! #### Theorem 9.5 (trace Hermitian case for general `ε ≠ 0`) -/

section TraceHermitianGeneral

/-- **Trace Hermitian pairing in an almost-orthonormal basis** (general nonzero `ε`): for any
`F`-basis `w` satisfying `IsAlmostOrthonormalBasis (hermitianTraceForm F E σ) w ε`,
`traceHermitianInner` on `phiBasis w` weights the last coordinate by `ε` and preceding coordinates
by `1`. -/
theorem traceHermitianInner_phiBasis_of_isAlmostOrthonormalBasis {F E : Type*} [Field F] [Field E]
    [Algebra F E] {l : ℕ} {w : Module.Basis (Fin l) F E} {σ : E ≃ₐ[F] E} {m : ℕ} [NeZero m]
    {lam ε : F} (hw : IsAlmostOrthonormalBasis (hermitianTraceForm F E σ) w ε)
    (g : QTMod F m l lam) (f : QTMod F m l lam⁻¹) :
    traceHermitianInner σ m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
      ∑ i : Fin l, if i.1 + 1 = l then ε * euclideanInnerQuot m lam (g i) (f i)
        else euclideanInnerQuot m lam (g i) (f i) := by
  rw [traceHermitianInner_phiBasis]
  rw [isAlmostOrthonormalBasis_iff] at hw
  exact sum_almost_ortho_inner_aux ε (fun i j ↦ hermitianTraceForm F E σ (w i) (w j))
    hw.1 hw.2.1 hw.2.2 g f

/-- **Trace Hermitian dual under an almost-orthonormal basis** (general nonzero `ε`): for
involutive `σ`, `lam ≠ 0`, `ε ≠ 0`, and `IsAlmostOrthonormalBasis (hermitianTraceForm F E σ) w ε`,
`traceHermitianDual` corresponds to `euclideanDualQT` via `scaledLastPhiBasis`. -/
theorem traceHermitianDual_additiveCodeMapPhi_of_isAlmostOrthonormalBasis {F E : Type*} [Field F]
    [Field E] [Algebra F E] {l : ℕ} {w : Module.Basis (Fin l) F E} {σ : E ≃ₐ[F] E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0) {ε : F}
    (hε : ε ≠ 0) (hw : IsAlmostOrthonormalBasis (hermitianTraceForm F E σ) w ε)
    (C : QTCode F m l lam) :
    traceHermitianDual σ m lam (additiveCodeMapPhi w m lam C) =
      (((euclideanDualQT m l lam C).restrictScalars F).map
        (scaledLastPhiBasis w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup := by
  refine dual_eq_map_scaledLastPhiBasis_aux hlam hε (traceHermitianInner σ m lam)
    (traceHermitianDual σ m lam (additiveCodeMapPhi w m lam C))
    (traceHermitianInner_phiBasis_of_isAlmostOrthonormalBasis hw) C fun y ↦ ?_
  exact mem_traceHermitianDual_iff hσ hlam
    (isAdditiveConstacyclicCode_additiveCodeMapPhi w m lam C)

/-- **Trace Hermitian pairing in an orthonormal basis** (`ε = 1`). -/
theorem traceHermitianInner_phiBasis_of_isOrthonormalBasis {F E : Type*} [Field F] [Field E]
    [Algebra F E] {l : ℕ} {w : Module.Basis (Fin l) F E} {σ : E ≃ₐ[F] E} {m : ℕ} [NeZero m]
    {lam : F} (hw : IsOrthonormalBasis (hermitianTraceForm F E σ) w)
    (g : QTMod F m l lam) (f : QTMod F m l lam⁻¹) :
    traceHermitianInner σ m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
      euclideanInnerQT m l lam g f := by
  rw [traceHermitianInner_phiBasis_of_isAlmostOrthonormalBasis
    (isAlmostOrthonormalBasis_one_iff.mpr hw)]
  simp [euclideanInnerQT_apply]

/-- **Trace Hermitian dual in an orthonormal basis** (`ε = 1`). -/
theorem traceHermitianDual_additiveCodeMapPhi_of_isOrthonormalBasis {F E : Type*} [Field F]
    [Field E] [Algebra F E] {l : ℕ} {w : Module.Basis (Fin l) F E} {σ : E ≃ₐ[F] E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0)
    (hw : IsOrthonormalBasis (hermitianTraceForm F E σ) w) (C : QTCode F m l lam) :
    traceHermitianDual σ m lam (additiveCodeMapPhi w m lam C) =
      additiveCodeMapPhi w m lam⁻¹ (euclideanDualQT m l lam C) := by
  rw [traceHermitianDual_additiveCodeMapPhi_of_isAlmostOrthonormalBasis hσ hlam one_ne_zero
    (isAlmostOrthonormalBasis_one_iff.mpr hw)]
  have hinv : (1 : F)⁻¹ = 1 := inv_one
  ext y
  change y ∈ ((euclideanDualQT m l lam C).restrictScalars F).map
      (scaledLastPhiBasis w m lam⁻¹ (1 : F)⁻¹ (inv_ne_zero one_ne_zero)).toLinearMap ↔
    y ∈ additiveCodeMapPhi w m lam⁻¹ (euclideanDualQT m l lam C)
  simp_rw [hinv, scaledLastPhiBasis_one_eq_phiBasis]
  rw [Submodule.mem_map, mem_additiveCodeMapPhi]
  rfl

/-- Unconditional finite-field specialization of trace Hermitian duality in odd characteristic
via `exists_hermitianTraceBasis` (accounting for both `IsSquare ((-1 : F) ^ r)` and
`¬ IsSquare ((-1 : F) ^ r)`). -/
theorem exists_hermitianTraceBasis_traceHermitian_of_finite {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {r : ℕ} (hr : 0 < r) (hl : Module.finrank F E = 2 * r)
    (hchar : ringChar F ≠ 2) :
    ∃ (w : Module.Basis (Fin (2 * r)) F E) (ε : F) (hε : ε ≠ 0),
      ¬ IsSquare ((-1 : F) ^ r * ε) ∧
      IsAlmostOrthonormalBasis (finiteHermitianTraceForm F E r) w ε ∧
      (∀ (m : ℕ) [NeZero m] (lam : F) (g : QTMod F m (2 * r) lam) (f : QTMod F m (2 * r) lam⁻¹),
        traceHermitianInner (frobeniusPowAlgEquiv F E r) m lam
          (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
          ∑ i : Fin (2 * r),
            if i.1 + 1 = 2 * r then ε * euclideanInnerQuot m lam (g i) (f i)
            else euclideanInnerQuot m lam (g i) (f i)) ∧
      (∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 → ∀ C : QTCode F m (2 * r) lam,
        traceHermitianDual (frobeniusPowAlgEquiv F E r) m lam (additiveCodeMapPhi w m lam C) =
          (((euclideanDualQT m (2 * r) lam C).restrictScalars F).map
            (scaledLastPhiBasis w m lam⁻¹ ε⁻¹ (inv_ne_zero hε)).toLinearMap).toAddSubgroup) := by
  let _ := Fintype.ofFinite F
  have : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hchar)
  obtain ⟨ε₀, hε₀⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨w, ε, hε, _, hnsq, hw, _⟩ := exists_hermitianTraceBasis (F := F) (E := E) hr hl hε₀
  have hw' : IsAlmostOrthonormalBasis (hermitianTraceForm F E (frobeniusPowAlgEquiv F E r)) w ε :=
    by simpa only [finiteHermitianTraceForm_def] using hw
  have hσ := frobeniusPowAlgEquiv_involutive (F := F) (E := E) hl
  refine ⟨w, ε, hε, hnsq, hw, ?_, ?_⟩
  · intro m _ lam g f
    exact traceHermitianInner_phiBasis_of_isAlmostOrthonormalBasis hw' g f
  · intro m _ lam hlam C
    exact traceHermitianDual_additiveCodeMapPhi_of_isAlmostOrthonormalBasis hσ hlam hε hw' C

end TraceHermitianGeneral

/-! #### Symplectic pairing for index `2r` and Theorem 9.7 (characteristic `2`) -/

section SymplecticGeneral

/-- Induced index-`2r` symplectic inner product on `CQuot E m (algebraMap F E lam)` transported
along `phiBasis w`. -/
noncomputable def symplecticInnerAdditiveGen {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (w : Module.Basis (Fin (2 * r)) F E) (m : ℕ) [NeZero m] (lam : F)
    (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) : F :=
  symplecticInnerQT m r lam ((phiBasis w m lam).symm g) ((phiBasis w m lam⁻¹).symm f)

/-- Definitional expansion of `symplecticInnerAdditiveGen` as a curried pairing. -/
theorem symplecticInnerAdditiveGen_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (w : Module.Basis (Fin (2 * r)) F E) (m : ℕ) [NeZero m] (lam : F) :
    symplecticInnerAdditiveGen w m lam =
      fun g f ↦ symplecticInnerQT m r lam ((phiBasis w m lam).symm g)
        ((phiBasis w m lam⁻¹).symm f) := by
  rfl

/-- Pointwise evaluation of `symplecticInnerAdditiveGen`. -/
@[simp, grind =]
theorem symplecticInnerAdditiveGen_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (w : Module.Basis (Fin (2 * r)) F E) (m : ℕ) [NeZero m] (lam : F)
    (g : CQuot E m (algebraMap F E lam)) (f : CQuot E m (algebraMap F E lam⁻¹)) :
    symplecticInnerAdditiveGen w m lam g f =
      symplecticInnerQT m r lam ((phiBasis w m lam).symm g) ((phiBasis w m lam⁻¹).symm f) := by
  rfl

/-- Evaluating `symplecticInnerAdditiveGen` on `phiBasis` images yields `symplecticInnerQT`. -/
theorem symplecticInnerAdditiveGen_phiBasis {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (w : Module.Basis (Fin (2 * r)) F E) (m : ℕ) [NeZero m] (lam : F)
    (g : QTMod F m (2 * r) lam) (f : QTMod F m (2 * r) lam⁻¹) :
    symplecticInnerAdditiveGen w m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
      symplecticInnerQT m r lam g f := by
  rw [symplecticInnerAdditiveGen_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- Induced index-`2r` symplectic dual `C_A^{\perp_s}` of an additive code `C_A` via `phiBasis w`.
-/
noncomputable def symplecticDualAdditiveGen {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (w : Module.Basis (Fin (2 * r)) F E) (m : ℕ) [NeZero m] (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    AddSubgroup (CQuot E m (algebraMap F E lam⁻¹)) where
  carrier := {f | ∀ c ∈ C_A, ∀ s : CQuot F m lam⁻¹,
    symplecticInnerAdditiveGen w m lam c (cquotAlgMap F E m lam⁻¹ s * f) = 0}
  zero_mem' _ _ _ := by simp [symplecticInnerQT_apply]
  add_mem' {f₁ f₂} hf₁ hf₂ c hc s := by
    rw [symplecticInnerAdditiveGen_apply, mul_add, map_add]
    simp only [symplecticInnerQT_apply, Pi.add_apply, euclideanInnerQuot_add_right,
      sum_add_distrib]
    have h1 : symplecticInnerQT m r lam ((phiBasis w m lam).symm c)
        ((phiBasis w m lam⁻¹).symm (cquotAlgMap F E m lam⁻¹ s * f₁)) = 0 := hf₁ c hc s
    have h2 : symplecticInnerQT m r lam ((phiBasis w m lam).symm c)
        ((phiBasis w m lam⁻¹).symm (cquotAlgMap F E m lam⁻¹ s * f₂)) = 0 := hf₂ c hc s
    simp only [symplecticInnerQT_apply] at h1 h2
    linear_combination h1 + h2
  neg_mem' {f} hf c hc s := by
    have hneg : cquotAlgMap F E m lam⁻¹ s * (-f) = -(cquotAlgMap F E m lam⁻¹ s * f) := by ring
    rw [symplecticInnerAdditiveGen_apply, hneg, map_neg]
    simp only [symplecticInnerQT_apply, Pi.neg_apply, euclideanInnerQuot_neg_right,
      sum_neg_distrib]
    have h1 : symplecticInnerQT m r lam ((phiBasis w m lam).symm c)
        ((phiBasis w m lam⁻¹).symm (cquotAlgMap F E m lam⁻¹ s * f)) = 0 := hf c hc s
    simp only [symplecticInnerQT_apply] at h1
    linear_combination -h1

/-- Underlying-set description of `symplecticDualAdditiveGen`. -/
theorem symplecticDualAdditiveGen_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (w : Module.Basis (Fin (2 * r)) F E) (m : ℕ) [NeZero m] (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    (symplecticDualAdditiveGen w m lam C_A : Set (CQuot E m (algebraMap F E lam⁻¹))) =
      {f | ∀ c ∈ C_A, ∀ s : CQuot F m lam⁻¹,
        symplecticInnerAdditiveGen w m lam c (cquotAlgMap F E m lam⁻¹ s * f) = 0} := by
  rfl

/-- `symplecticDualAdditiveGen w m lam C_A` is always an additive `lam⁻¹`-constacyclic code. -/
theorem isAdditiveConstacyclicCode_symplecticDualAdditiveGen {F E : Type*} [Field F] [Field E]
    [Algebra F E] {r : ℕ} (w : Module.Basis (Fin (2 * r)) F E) (m : ℕ) [NeZero m] (lam : F)
    (C_A : AddSubgroup (CQuot E m (algebraMap F E lam))) :
    IsAdditiveConstacyclicCode m lam⁻¹ (symplecticDualAdditiveGen w m lam C_A) := by
  rw [isAdditiveConstacyclicCode_iff]
  rintro s f hf c hc u
  change symplecticInnerAdditiveGen w m lam c (cquotAlgMap F E m lam⁻¹ u *
    (cquotAlgMap F E m lam⁻¹ s * f)) = 0
  rw [← mul_assoc, ← map_mul]
  exact hf c hc (u * s)

private lemma phiBasis_symm_cquotAlgMap_mul {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    {l : ℕ} (w : Module.Basis (Fin l) F E) (m : ℕ) (mu : F) (s : CQuot F m mu)
    (f : CQuot E m (algebraMap F E mu)) :
    (phiBasis w m mu).symm (cquotAlgMap F E m mu s * f) = s • (phiBasis w m mu).symm f := by
  apply (phiBasis w m mu).injective
  rw [LinearEquiv.apply_symm_apply, phiBasis_smul, LinearEquiv.apply_symm_apply]

/-- Membership in `symplecticDualAdditiveGen w m lam C_A` when `lam ≠ 0` and `C_A` is additive
`lam`-constacyclic. -/
theorem mem_symplecticDualAdditiveGen_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} {w : Module.Basis (Fin (2 * r)) F E} {m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0)
    {C_A : AddSubgroup (CQuot E m (algebraMap F E lam))}
    (hCA : IsAdditiveConstacyclicCode m lam C_A) {f : CQuot E m (algebraMap F E lam⁻¹)} :
    f ∈ symplecticDualAdditiveGen w m lam C_A ↔
      ∀ c ∈ C_A, symplecticInnerAdditiveGen w m lam c f = 0 := by
  change (∀ c ∈ C_A, ∀ s : CQuot F m lam⁻¹,
    symplecticInnerAdditiveGen w m lam c (cquotAlgMap F E m lam⁻¹ s * f) = 0) ↔ _
  refine ⟨fun hf c hc ↦ by simpa only [map_one, one_mul] using hf c hc 1, fun hf c hc s ↦ ?_⟩
  let u₀ : QTMod F m (2 * r) lam := (phiBasis w m lam).symm c
  let C₀ : QTCode F m (2 * r) lam := Submodule.span (CQuot F m lam) {u₀}
  have hu₀ : phiBasis w m lam u₀ = c := (phiBasis w m lam).apply_symm_apply c
  have hd : (phiBasis w m lam⁻¹).symm f ∈ symplecticDualQT m r lam C₀ := by
    rw [mem_symplecticDualQT_iff hlam]
    intro u hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hmem : phiBasis w m lam (t • u₀) ∈ C_A := by
      rw [phiBasis_smul, hu₀]
      exact (isAdditiveConstacyclicCode_iff.mp hCA) t c hc
    simpa only [symplecticInnerAdditiveGen_apply, LinearEquiv.symm_apply_apply] using hf _ hmem
  have hd_smul : s • (phiBasis w m lam⁻¹).symm f ∈ symplecticDualQT m r lam C₀ :=
    (symplecticDualQT m r lam C₀).smul_mem s hd
  rw [symplecticInnerAdditiveGen_apply, phiBasis_symm_cquotAlgMap_mul]
  exact (mem_symplecticDualQT_iff hlam).mp hd_smul u₀
    (Submodule.subset_span (Set.mem_singleton _))

/-- Under `additiveCodeMapPhi w`, `symplecticDualAdditiveGen` equals `additiveCodeMapPhi` of
`symplecticDualQT`. -/
theorem symplecticDualAdditiveGen_additiveCodeMapPhi {F E : Type*} [Field F] [Field E]
    [Algebra F E] {r : ℕ} (w : Module.Basis (Fin (2 * r)) F E) {m : ℕ} [NeZero m] {lam : F}
    (hlam : lam ≠ 0) (C : QTCode F m (2 * r) lam) :
    symplecticDualAdditiveGen w m lam (additiveCodeMapPhi w m lam C) =
      additiveCodeMapPhi w m lam⁻¹ (symplecticDualQT m r lam C) := by
  ext f
  rw [mem_symplecticDualAdditiveGen_iff hlam
    (isAdditiveConstacyclicCode_additiveCodeMapPhi w m lam C), mem_additiveCodeMapPhi]
  constructor
  · intro hf
    refine ⟨(phiBasis w m lam⁻¹).symm f, ?_, (phiBasis w m lam⁻¹).apply_symm_apply f⟩
    rw [mem_symplecticDualQT_iff hlam]
    intro c hc
    simpa only [symplecticInnerAdditiveGen_apply, LinearEquiv.symm_apply_apply] using
      hf (phiBasis w m lam c) ((mem_additiveCodeMapPhi w m lam C _).mpr ⟨c, hc, rfl⟩)
  · rintro ⟨d, hd, rfl⟩ a ha
    obtain ⟨c, hc, rfl⟩ := (mem_additiveCodeMapPhi w m lam C a).mp ha
    rw [symplecticInnerAdditiveGen_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
    exact (mem_symplecticDualQT_iff hlam).mp hd c hc

/-- **Trace Hermitian pairing in a characteristic-2 symplectic basis**: for `ringChar F = 2` and
any basis `w : Module.Basis (Fin (2 * r)) F E` symplectic for `hermitianTraceForm F E σ`,
`traceHermitianInner σ` on `phiBasis w` coincides with `symplecticInnerQT`. -/
theorem traceHermitianInner_phiBasis_of_symplectic {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} {w : Module.Basis (Fin (2 * r)) F E} {σ : E ≃ₐ[F] E} (hchar : ringChar F = 2)
    (h1 : ∀ i j : Fin r,
      hermitianTraceForm F E σ (w ⟨i.1, by omega⟩) (w ⟨r + j.1, by omega⟩) =
        if i = j then 1 else 0)
    (h2 : ∀ i j : Fin r,
      hermitianTraceForm F E σ (w ⟨r + i.1, by omega⟩) (w ⟨j.1, by omega⟩) =
        if i = j then 1 else 0)
    (h3 : ∀ i j : Fin r,
      hermitianTraceForm F E σ (w ⟨i.1, by omega⟩) (w ⟨j.1, by omega⟩) = 0)
    (h4 : ∀ i j : Fin r,
      hermitianTraceForm F E σ (w ⟨r + i.1, by omega⟩) (w ⟨r + j.1, by omega⟩) = 0)
    {m : ℕ} [NeZero m] {lam : F} (g : QTMod F m (2 * r) lam) (f : QTMod F m (2 * r) lam⁻¹) :
    traceHermitianInner σ m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
      symplecticInnerQT m r lam g f := by
  have : CharP F 2 := ringChar.of_eq hchar
  rw [traceHermitianInner_phiBasis, symplecticInnerQT_apply]
  have split_sum : ∀ (h : Fin (2 * r) → F),
      (∑ i : Fin (2 * r), h i) =
        (∑ i : Fin r, h ⟨i.1, by omega⟩) + (∑ i : Fin r, h ⟨r + i.1, by omega⟩) := fun h ↦ by
    have heq : (∑ i : Fin (2 * r), h i) = ∑ i : Fin (r + r), h ⟨i.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (two_mul r)) _ _ fun _ ↦ rfl
    rw [heq, Fin.sum_univ_add]; rfl
  rw [split_sum]
  simp_rw [split_sum, Finset.sum_add_distrib]
  have s11 : (∑ i : Fin r, ∑ j : Fin r, hermitianTraceForm F E σ (w ⟨i.1, by omega⟩)
      (w ⟨j.1, by omega⟩) * euclideanInnerQuot m lam (g ⟨i.1, by omega⟩) (f ⟨j.1, by omega⟩)) =
      0 := by
    simp [h3]
  have s22 : (∑ i : Fin r, ∑ j : Fin r, hermitianTraceForm F E σ (w ⟨r + i.1, by omega⟩)
      (w ⟨r + j.1, by omega⟩) *
        euclideanInnerQuot m lam (g ⟨r + i.1, by omega⟩) (f ⟨r + j.1, by omega⟩)) = 0 := by
    simp [h4]
  have s12 : (∑ i : Fin r, ∑ j : Fin r, hermitianTraceForm F E σ (w ⟨i.1, by omega⟩)
      (w ⟨r + j.1, by omega⟩) *
        euclideanInnerQuot m lam (g ⟨i.1, by omega⟩) (f ⟨r + j.1, by omega⟩)) =
      ∑ i : Fin r, euclideanInnerQuot m lam (g ⟨i.1, by omega⟩) (f ⟨r + i.1, by omega⟩) := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp [h1]
  have s21 : (∑ i : Fin r, ∑ j : Fin r, hermitianTraceForm F E σ (w ⟨r + i.1, by omega⟩)
      (w ⟨j.1, by omega⟩) *
        euclideanInnerQuot m lam (g ⟨r + i.1, by omega⟩) (f ⟨j.1, by omega⟩)) =
      ∑ i : Fin r, euclideanInnerQuot m lam (g ⟨r + i.1, by omega⟩) (f ⟨i.1, by omega⟩) := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp [h2]
  rw [s11, s12, s21, s22, zero_add, add_zero, sub_eq_add_neg, CharTwo.neg_eq]

/-- **Trace Hermitian dual in a characteristic-2 symplectic basis**: for `ringChar F = 2`,
involutive `σ`, `lam ≠ 0`, and a symplectic basis `w` of `hermitianTraceForm F E σ`,
`traceHermitianDual σ` commutes with `additiveCodeMapPhi w` and `symplecticDualQT`. -/
theorem traceHermitianDual_additiveCodeMapPhi_of_symplectic {F E : Type*} [Field F] [Field E]
    [Algebra F E] {r : ℕ} {w : Module.Basis (Fin (2 * r)) F E} {σ : E ≃ₐ[F] E}
    (hchar : ringChar F = 2) (hσ : Function.Involutive σ)
    (h1 : ∀ i j : Fin r,
      hermitianTraceForm F E σ (w ⟨i.1, by omega⟩) (w ⟨r + j.1, by omega⟩) =
        if i = j then 1 else 0)
    (h2 : ∀ i j : Fin r,
      hermitianTraceForm F E σ (w ⟨r + i.1, by omega⟩) (w ⟨j.1, by omega⟩) =
        if i = j then 1 else 0)
    (h3 : ∀ i j : Fin r,
      hermitianTraceForm F E σ (w ⟨i.1, by omega⟩) (w ⟨j.1, by omega⟩) = 0)
    (h4 : ∀ i j : Fin r,
      hermitianTraceForm F E σ (w ⟨r + i.1, by omega⟩) (w ⟨r + j.1, by omega⟩) = 0)
    {m : ℕ} [NeZero m] {lam : F} (hlam : lam ≠ 0) (C : QTCode F m (2 * r) lam) :
    traceHermitianDual σ m lam (additiveCodeMapPhi w m lam C) =
      additiveCodeMapPhi w m lam⁻¹ (symplecticDualQT m r lam C) := by
  ext y
  rw [mem_traceHermitianDual_iff hσ hlam
    (isAdditiveConstacyclicCode_additiveCodeMapPhi w m lam C), mem_additiveCodeMapPhi]
  constructor
  · intro hy
    refine ⟨(phiBasis w m lam⁻¹).symm y, ?_, (phiBasis w m lam⁻¹).apply_symm_apply y⟩
    rw [mem_symplecticDualQT_iff hlam]
    intro c hc
    rw [← traceHermitianInner_phiBasis_of_symplectic hchar h1 h2 h3 h4,
      (phiBasis w m lam⁻¹).apply_symm_apply]
    exact hy (phiBasis w m lam c) ((mem_additiveCodeMapPhi w m lam C _).mpr ⟨c, hc, rfl⟩)
  · rintro ⟨d, hd, rfl⟩ a ha
    obtain ⟨c, hc, rfl⟩ := (mem_additiveCodeMapPhi w m lam C a).mp ha
    rw [traceHermitianInner_phiBasis_of_symplectic hchar h1 h2 h3 h4]
    exact (mem_symplecticDualQT_iff hlam).mp hd c hc

/-- Existence of a characteristic-2 symplectic basis realizing trace Hermitian duality via
`symplecticDualQT` for any finite separable extension `E / F` with non-identity involutive `σ`. -/
theorem exists_symplecticBasis_traceHermitian_of_char_two {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] {r : ℕ}
    (hl : Module.finrank F E = 2 * r) (hchar : ringChar F = 2) {σ : E ≃ₐ[F] E}
    (hσ : Function.Involutive σ) (hne : σ ≠ AlgEquiv.refl) :
    ∃ w : Module.Basis (Fin (2 * r)) F E,
      (∀ (m : ℕ) [NeZero m] (lam : F) (g : QTMod F m (2 * r) lam) (f : QTMod F m (2 * r) lam⁻¹),
        traceHermitianInner σ m lam (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
          symplecticInnerQT m r lam g f) ∧
      (∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 → ∀ C : QTCode F m (2 * r) lam,
        traceHermitianDual σ m lam (additiveCodeMapPhi w m lam C) =
          additiveCodeMapPhi w m lam⁻¹ (symplecticDualQT m r lam C)) := by
  obtain ⟨w, h1, h2, h3, h4⟩ :=
    exists_symplectic_basis_two_mul_hermitianTraceForm_of_char_two hl hchar hσ hne
  exact ⟨w,
    fun m _ lam g f ↦ traceHermitianInner_phiBasis_of_symplectic hchar h1 h2 h3 h4 g f,
    fun m _ lam hlam C ↦
      traceHermitianDual_additiveCodeMapPhi_of_symplectic hchar hσ h1 h2 h3 h4 hlam C⟩

/-- Unconditional finite-field specialization of characteristic-2 trace Hermitian duality with
respect to `frobeniusPowAlgEquiv F E r`. -/
theorem exists_symplecticBasis_traceHermitian_of_finite {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {r : ℕ} (hr : 0 < r) (hl : Module.finrank F E = 2 * r)
    (hchar : ringChar F = 2) :
    ∃ w : Module.Basis (Fin (2 * r)) F E,
      (∀ (m : ℕ) [NeZero m] (lam : F) (g : QTMod F m (2 * r) lam) (f : QTMod F m (2 * r) lam⁻¹),
        traceHermitianInner (frobeniusPowAlgEquiv F E r) m lam
          (phiBasis w m lam g) (phiBasis w m lam⁻¹ f) =
          symplecticInnerQT m r lam g f) ∧
      (∀ (m : ℕ) [NeZero m] {lam : F}, lam ≠ 0 → ∀ C : QTCode F m (2 * r) lam,
        traceHermitianDual (frobeniusPowAlgEquiv F E r) m lam (additiveCodeMapPhi w m lam C) =
          additiveCodeMapPhi w m lam⁻¹ (symplecticDualQT m r lam C)) := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : Algebra.IsSeparable F E := inferInstance
  exact exists_symplecticBasis_traceHermitian_of_char_two hl hchar
    (frobeniusPowAlgEquiv_involutive hl) (frobeniusPowAlgEquiv_ne_refl hr hl)

end SymplecticGeneral

/-! #### Example 9.8: `(71, 2^{106})_4` additive cyclic code over $\mathbb{F}_4$ -/

section Example98

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma two_eq_zero_poly_zmod_two : (2 : (ZMod 2)[X]) = 0 := by
  change Polynomial.C (2 : ZMod 2) = 0
  rw [(by decide : (2 : ZMod 2) = 0), map_zero]

private lemma X_add_one_eq_X_sub_one_zmod_two : (X + 1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) := by
  have h1 : (1 : (ZMod 2)[X]) = -1 := by
    rw [← map_one C, ← map_neg C]
    exact congrArg C (by decide : (1 : ZMod 2) = -1)
  rw [map_one, sub_eq_add_neg, ← h1]

private lemma degree_X_pow_lt_of_lt {n m : ℕ} (h : n < m) :
    (X ^ n : (ZMod 2)[X]).degree < (m : WithBot ℕ) := by
  rw [degree_X_pow]
  exact Nat.cast_lt.mpr h

private lemma degree_add_X_pow_lt {p : (ZMod 2)[X]} {n m : ℕ}
    (hp : p.degree < (m : WithBot ℕ)) (hn : n < m) :
    (p + X ^ n).degree < (m : WithBot ℕ) :=
  (degree_add_le p _).trans_lt (max_lt hp (degree_X_pow_lt_of_lt hn))

private lemma degree_add_X_lt {p : (ZMod 2)[X]} {m : ℕ}
    (hp : p.degree < (m : WithBot ℕ)) (hm : 1 < m) :
    (p + X).degree < (m : WithBot ℕ) := by
  simpa only [pow_one] using degree_add_X_pow_lt hp hm

private lemma degree_add_one_lt {p : (ZMod 2)[X]} {m : ℕ}
    (hp : p.degree < (m : WithBot ℕ)) (hm : 0 < m) :
    (p + 1).degree < (m : WithBot ℕ) := by
  simpa only [pow_zero] using degree_add_X_pow_lt hp hm

private lemma example_9_8_g₂₂_dvd :
    (X ^ 35 + X ^ 33 + X ^ 28 + X ^ 27 + X ^ 26 + X ^ 25 + X ^ 24 + X ^ 17 + X ^ 13 + X ^ 8 +
      X ^ 7 + X ^ 5 + X ^ 4 + X + 1 : (ZMod 2)[X]) ∣ X ^ 71 - C (1 : ZMod 2) := by
  let g₂₂ : (ZMod 2)[X] := X ^ 35 + X ^ 33 + X ^ 28 + X ^ 27 + X ^ 26 + X ^ 25 + X ^ 24 +
    X ^ 17 + X ^ 13 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1
  let q₂ : (ZMod 2)[X] := X ^ 36 + X ^ 34 + X ^ 32 + X ^ 30 + X ^ 29 + X ^ 27 + X ^ 23 +
    X ^ 22 + X ^ 19 + X ^ 18 + X ^ 12 + X ^ 7 + X ^ 3 + X ^ 2 + X + 1
  let d₂ : (ZMod 2)[X] := X ^ 69 + X ^ 67 + X ^ 65 + X ^ 64 + X ^ 63 + 2 * X ^ 62 + X ^ 61 +
    2 * X ^ 60 + X ^ 59 + 2 * X ^ 58 + 2 * X ^ 57 + 2 * X ^ 56 + 2 * X ^ 55 + 2 * X ^ 54 +
    2 * X ^ 53 + X ^ 52 + 2 * X ^ 51 + X ^ 50 + 2 * X ^ 49 + X ^ 48 + 3 * X ^ 47 + 2 * X ^ 46 +
    2 * X ^ 45 + 2 * X ^ 44 + 2 * X ^ 43 + 2 * X ^ 42 + X ^ 41 + 3 * X ^ 40 + 2 * X ^ 39 +
    2 * X ^ 38 + 3 * X ^ 37 + 4 * X ^ 36 + 4 * X ^ 35 + 3 * X ^ 34 + 2 * X ^ 33 + 2 * X ^ 32 +
    3 * X ^ 31 + 3 * X ^ 30 + 3 * X ^ 29 + 3 * X ^ 28 + 4 * X ^ 27 + 3 * X ^ 26 + 2 * X ^ 25 +
    2 * X ^ 24 + 2 * X ^ 23 + X ^ 22 + 2 * X ^ 20 + 2 * X ^ 19 + X ^ 18 + X ^ 17 + X ^ 16 +
    X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + 2 * X ^ 8 + 2 * X ^ 7 +
    X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  refine ⟨q₂, ?_⟩
  rw [map_one, show (X ^ 71 - 1 : (ZMod 2)[X]) = g₂₂ * q₂ - 2 * d₂ by
    dsimp [g₂₂, q₂, d₂]; ring, two_eq_zero_poly_zmod_two, zero_mul, sub_zero]

private lemma example_9_8_g₁₁_dvd_g₁₂ :
    (X + 1 : (ZMod 2)[X]) ∣
      (X ^ 33 + X ^ 32 + X ^ 29 + X ^ 28 + X ^ 27 + X ^ 23 + X ^ 22 + X ^ 20 + X ^ 19 + X ^ 17 +
        X ^ 14 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X + 1) := by
  let g₁₁ : (ZMod 2)[X] := X + 1
  let g₁₂ : (ZMod 2)[X] := X ^ 33 + X ^ 32 + X ^ 29 + X ^ 28 + X ^ 27 + X ^ 23 + X ^ 22 +
    X ^ 20 + X ^ 19 + X ^ 17 + X ^ 14 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X + 1
  let q₁₂ : (ZMod 2)[X] := X ^ 32 + X ^ 28 + X ^ 26 + X ^ 25 + X ^ 24 + X ^ 23 + X ^ 21 +
    X ^ 20 + X ^ 18 + X ^ 17 + X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 6 + 1
  let d₁₂ : (ZMod 2)[X] := X ^ 26 + X ^ 25 + X ^ 24 + X ^ 21 + X ^ 18 + X ^ 13 + X ^ 10
  refine ⟨q₁₂, ?_⟩
  change g₁₂ = g₁₁ * q₁₂
  rw [show g₁₂ = g₁₁ * q₁₂ - 2 * d₁₂ by dsimp [g₁₁, g₁₂, q₁₂, d₁₂]; ring,
    two_eq_zero_poly_zmod_two, zero_mul, sub_zero]

private lemma example_9_8_isCanonicalGenPair :
    let g₁₁ : (ZMod 2)[X] := X + 1
    let g₁₂ : (ZMod 2)[X] := X ^ 33 + X ^ 32 + X ^ 29 + X ^ 28 + X ^ 27 + X ^ 23 + X ^ 22 +
      X ^ 20 + X ^ 19 + X ^ 17 + X ^ 14 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X + 1
    let g₂₂ : (ZMod 2)[X] := X ^ 35 + X ^ 33 + X ^ 28 + X ^ 27 + X ^ 26 + X ^ 25 + X ^ 24 +
      X ^ 17 + X ^ 13 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1
    IsCanonicalGenPair 71 (1 : ZMod 2) g₁₁ g₁₂ g₂₂ ∧
      g₁₁.natDegree = 1 ∧ g₂₂.natDegree = 35 := by
  dsimp only
  set g₁₁ : (ZMod 2)[X] := X + 1
  set g₁₂ : (ZMod 2)[X] := X ^ 33 + X ^ 32 + X ^ 29 + X ^ 28 + X ^ 27 + X ^ 23 + X ^ 22 +
    X ^ 20 + X ^ 19 + X ^ 17 + X ^ 14 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X + 1
  set g₂₂ : (ZMod 2)[X] := X ^ 35 + X ^ 33 + X ^ 28 + X ^ 27 + X ^ 26 + X ^ 25 + X ^ 24 +
    X ^ 17 + X ^ 13 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1
  have hg₁₁_dvd : g₁₁ ∣ X ^ 71 - C (1 : ZMod 2) := by
    refine ⟨∑ i ∈ range 71, X ^ i, ?_⟩
    dsimp [g₁₁]
    rw [X_add_one_eq_X_sub_one_zmod_two, map_one, mul_geom_sum]
  have hg₂₂_dvd : g₂₂ ∣ X ^ 71 - C (1 : ZMod 2) := example_9_8_g₂₂_dvd
  have hmul_dvd : g₁₁ * g₂₂ ∣ (X ^ 71 - C (1 : ZMod 2)) * g₁₂ := by
    rw [mul_comm (X ^ 71 - C (1 : ZMod 2)) g₁₂]
    exact mul_dvd_mul example_9_8_g₁₁_dvd_g₁₂ hg₂₂_dvd
  have hdeg_g₁₁ : g₁₁.degree = (1 : WithBot ℕ) := by
    simpa [g₁₁, map_one] using degree_X_add_C (1 : ZMod 2)
  have hnat_g₁₁ : g₁₁.natDegree = 1 := natDegree_eq_of_degree_eq_some hdeg_g₁₁
  have htail₁₂ : (X ^ 32 + X ^ 29 + X ^ 28 + X ^ 27 + X ^ 23 + X ^ 22 + X ^ 20 + X ^ 19 +
      X ^ 17 + X ^ 14 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X + 1 : (ZMod 2)[X]).degree <
      (33 : WithBot ℕ) := by
    apply degree_add_one_lt _ (by decide)
    apply degree_add_X_lt _ (by decide)
    iterate 14 apply degree_add_X_pow_lt _ (by decide)
    exact degree_X_pow_lt_of_lt (by decide)
  have hg₁₂_eq : g₁₂ = X ^ 33 + (X ^ 32 + X ^ 29 + X ^ 28 + X ^ 27 + X ^ 23 + X ^ 22 + X ^ 20 +
      X ^ 19 + X ^ 17 + X ^ 14 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X + 1) := by
    dsimp [g₁₂]; ring
  have hdeg_g₁₂ : g₁₂.degree = (33 : WithBot ℕ) := by
    rw [hg₁₂_eq, add_comm,
      degree_add_eq_right_of_degree_lt (by simpa [degree_X_pow] using htail₁₂),
      degree_X_pow]; rfl
  have htail₂₂ : (X ^ 33 + X ^ 28 + X ^ 27 + X ^ 26 + X ^ 25 + X ^ 24 + X ^ 17 + X ^ 13 + X ^ 8 +
      X ^ 7 + X ^ 5 + X ^ 4 + X + 1 : (ZMod 2)[X]).degree < (35 : WithBot ℕ) := by
    apply degree_add_one_lt _ (by decide)
    apply degree_add_X_lt _ (by decide)
    iterate 11 apply degree_add_X_pow_lt _ (by decide)
    exact degree_X_pow_lt_of_lt (by decide)
  have hg₂₂_eq : g₂₂ = X ^ 35 + (X ^ 33 + X ^ 28 + X ^ 27 + X ^ 26 + X ^ 25 + X ^ 24 + X ^ 17 +
      X ^ 13 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1) := by
    dsimp [g₂₂]; ring
  have hdeg_g₂₂ : g₂₂.degree = (35 : WithBot ℕ) := by
    rw [hg₂₂_eq, add_comm,
      degree_add_eq_right_of_degree_lt (by simpa [degree_X_pow] using htail₂₂),
      degree_X_pow]; rfl
  have hnat_g₂₂ : g₂₂.natDegree = 35 := natDegree_eq_of_degree_eq_some hdeg_g₂₂
  have hdeg_lt : g₁₂.degree < g₂₂.degree := by
    rw [hdeg_g₁₂, hdeg_g₂₂]; exact Nat.cast_lt.mpr (by decide : 33 < 35)
  refine ⟨?_, hnat_g₁₁, hnat_g₂₂⟩
  exact isCanonicalGenPair_iff.mpr ⟨hg₁₁_dvd, hg₂₂_dvd, hdeg_lt, hmul_dvd⟩

/-- For `m = 71` over `ZMod 2` and any quadratic extension `E / ZMod 2` with basis
`w : Module.Basis (Fin 2) (ZMod 2) E`, the given generators `(g₁₁, g₁₂, g₂₂)` form a canonical
generator pair defining an additive cyclic code of `ZMod 2`-dimension `106` and cardinality
`2 ^ 106`. -/
theorem example_9_8_additive_cyclic_zmod_two {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (w : Module.Basis (Fin 2) (ZMod 2) E) :
    let g₁₁ : (ZMod 2)[X] := X + 1
    let g₁₂ : (ZMod 2)[X] := X ^ 33 + X ^ 32 + X ^ 29 + X ^ 28 + X ^ 27 + X ^ 23 + X ^ 22 +
      X ^ 20 + X ^ 19 + X ^ 17 + X ^ 14 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X + 1
    let g₂₂ : (ZMod 2)[X] := X ^ 35 + X ^ 33 + X ^ 28 + X ^ 27 + X ^ 26 + X ^ 25 + X ^ 24 +
      X ^ 17 + X ^ 13 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1
    let C := codeOfGenPair 71 (1 : ZMod 2) g₁₁ g₁₂ g₂₂
    let C_A := additiveCodeMapPhi2 w 71 1 C
    IsCanonicalGenPair 71 (1 : ZMod 2) g₁₁ g₁₂ g₂₂ ∧
      Module.finrank (ZMod 2) (additiveCodeSubmodule 71 (1 : ZMod 2) C_A
        (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w 71 1 C)) = 106 ∧
      Nat.card C_A = 2 ^ 106 := by
  dsimp only
  set g₁₁ : (ZMod 2)[X] := X + 1
  set g₁₂ : (ZMod 2)[X] := X ^ 33 + X ^ 32 + X ^ 29 + X ^ 28 + X ^ 27 + X ^ 23 + X ^ 22 +
    X ^ 20 + X ^ 19 + X ^ 17 + X ^ 14 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X + 1
  set g₂₂ : (ZMod 2)[X] := X ^ 35 + X ^ 33 + X ^ 28 + X ^ 27 + X ^ 26 + X ^ 25 + X ^ 24 +
    X ^ 17 + X ^ 13 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1
  set C := codeOfGenPair 71 (1 : ZMod 2) g₁₁ g₁₂ g₂₂
  set C_A := additiveCodeMapPhi2 w 71 1 C
  obtain ⟨hcan, hd₁, hd₂⟩ := example_9_8_isCanonicalGenPair
  have hcan' := isCanonicalGenPair_iff.mp hcan
  have hfin_C : Module.finrank (ZMod 2) C = 106 := by
    rw [finrank_codeOfGenPair hcan'.1 hcan'.2.1 hcan'.2.2.2, hd₁, hd₂]
  have hfin_CA : Module.finrank (ZMod 2) (additiveCodeSubmodule 71 (1 : ZMod 2) C_A
      (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w 71 1 C)) = 106 := by
    rw [finrank_additiveCodeSubmodule_mapPhi2, hfin_C]
  let S := additiveCodeSubmodule 71 (1 : ZMod 2) C_A
    (isAdditiveConstacyclicCode_additiveCodeMapPhi2 w 71 1 C)
  have : Module.Finite (ZMod 2) (CQuot E 71 (algebraMap (ZMod 2) E 1)) :=
    Module.Finite.equiv (phiBasis2 w 71 1)
  have hcard_eq : Nat.card C_A = Nat.card S :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ (mem_additiveCodeSubmodule _).symm)
  have hcard_CA : Nat.card C_A = 2 ^ 106 := by
    rw [hcard_eq, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := S), hfin_CA,
      Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨hcan, hfin_CA, hcard_CA⟩

/-- Explicit generator characterization of `additiveCodeMapPhi2 w m lam (codeOfGenPair ...)` when
`w 0 = 1` and `w 1 = α`. -/
theorem example_9_8_span_generators {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (w : Module.Basis (Fin 2) (ZMod 2) E) {α : E} (hw0 : w 0 = 1) (hw1 : w 1 = α) (m : ℕ)
    (lam : ZMod 2) (g₁₁ g₁₂ g₂₂ : (ZMod 2)[X]) :
    phiBasis2 w m lam (toCQuot m lam g₁₁, toCQuot m lam g₁₂) =
        toCQuot m (algebraMap (ZMod 2) E lam)
          (g₁₁.map (algebraMap (ZMod 2) E) + C α * g₁₂.map (algebraMap (ZMod 2) E)) ∧
      phiBasis2 w m lam (0, toCQuot m lam g₂₂) =
        toCQuot m (algebraMap (ZMod 2) E lam) (C α * g₂₂.map (algebraMap (ZMod 2) E)) ∧
      additiveCodeMapPhi2 w m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂) =
        AddSubgroup.closure
          {y | ∃ r : CQuot (ZMod 2) m lam,
            y = cquotAlgMap (ZMod 2) E m lam r *
              toCQuot m (algebraMap (ZMod 2) E lam)
                (g₁₁.map (algebraMap (ZMod 2) E) + C α * g₁₂.map (algebraMap (ZMod 2) E)) ∨
            y = cquotAlgMap (ZMod 2) E m lam r *
              toCQuot m (algebraMap (ZMod 2) E lam) (C α * g₂₂.map (algebraMap (ZMod 2) E))} := by
  have h1 : phiBasis2 w m lam (toCQuot m lam g₁₁, toCQuot m lam g₁₂) =
      toCQuot m (algebraMap (ZMod 2) E lam)
        (g₁₁.map (algebraMap (ZMod 2) E) + C α * g₁₂.map (algebraMap (ZMod 2) E)) := by
    rw [phiBasis2_apply, hw0, hw1, one_smul, cquotAlgMap_toConstacyclicQuot,
      cquotAlgMap_toConstacyclicQuot, ← toConstacyclicQuot_C_mul, ← map_mul, ← map_add]
  have h2 : phiBasis2 w m lam (0, toCQuot m lam g₂₂) =
      toCQuot m (algebraMap (ZMod 2) E lam) (C α * g₂₂.map (algebraMap (ZMod 2) E)) := by
    rw [phiBasis2_apply, hw1]
    dsimp only
    rw [map_zero (cquotAlgMap (ZMod 2) E m lam), smul_zero, zero_add,
      cquotAlgMap_toConstacyclicQuot, ← toConstacyclicQuot_C_mul, ← map_mul]
  refine ⟨h1, h2, ?_⟩
  apply le_antisymm
  · rintro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_additiveCodeMapPhi2 w m lam _ y).mp hy
    obtain ⟨u, v, hfst, hsnd⟩ := mem_codeOfGenPair_iff.mp hx
    have hx_eq : x = u • (toCQuot m lam g₁₁, toCQuot m lam g₁₂) + v • (0, toCQuot m lam g₂₂) := by
      ext
      · simp [hfst]
      · simp [hsnd]
    rw [hx_eq, (phiBasis2 w m lam).map_add, phiBasis2_smul, phiBasis2_smul, h1, h2]
    exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨u, Or.inl rfl⟩)
      (AddSubgroup.subset_closure ⟨v, Or.inr rfl⟩)
  · rw [AddSubgroup.closure_le]
    rintro y ⟨r, rfl | rfl⟩
    · rw [← h1, ← phiBasis2_smul]
      exact (mem_additiveCodeMapPhi2 w m lam _ _).mpr ⟨r • (_, _),
        mem_codeOfGenPair_iff.mpr ⟨r, 0, by simp, by simp⟩, rfl⟩
    · rw [← h2, ← phiBasis2_smul]
      exact (mem_additiveCodeMapPhi2 w m lam _ _).mpr ⟨r • (0, _),
        mem_codeOfGenPair_iff.mpr ⟨0, r, by simp, by simp⟩, rfl⟩

/-- Non-vacuity witness over `GaloisField 2 2`: there exist `α : GaloisField 2 2` with
`α ^ 2 + α + 1 = 0` and a `ZMod 2`-basis `w` satisfying `w 0 = 1` and `w 1 = α`. -/
theorem example_9_8_galoisField_two_two :
    ∃ (α : GaloisField 2 2) (w : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2)),
      α ^ 2 + α + 1 = 0 ∧ w 0 = 1 ∧ w 1 = α := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]; norm_num
  have hex : ∃ α : GaloisField 2 2, α ∉ ({0, 1} : Finset (GaloisField 2 2)) := by
    by_contra! hall
    have huniv : (Finset.univ : Finset (GaloisField 2 2)) ⊆ {0, 1} := fun x _ ↦ hall x
    have hle := (Finset.card_le_card huniv).trans Finset.card_le_two
    rw [Finset.card_univ, hcard] at hle
    omega
  obtain ⟨α, hα⟩ := hex
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
  rcases hα with ⟨hα0, hα1⟩
  have hpow4 : α ^ 4 = α := by simpa [hcard] using FiniteField.pow_card α
  have h20 : (2 : GaloisField 2 2) = 0 := by
    simpa [Nat.cast_ofNat] using CharP.cast_eq_zero_iff (GaloisField 2 2) 2 2 |>.mpr dvd_rfl
  have hfact : α * (α + 1) * (α ^ 2 + α + 1) = 0 := by
    calc α * (α + 1) * (α ^ 2 + α + 1)
        = (α ^ 4 - α) + 2 * (α ^ 3 + α ^ 2 + α) := by ring
      _ = 0 := by rw [hpow4, sub_self, h20, zero_mul, add_zero]
  have hα_add1 : α + 1 ≠ 0 := by
    intro h
    have hneg : α = -1 := eq_neg_of_add_eq_zero_left h
    have hneg1 : (-1 : GaloisField 2 2) = 1 := by
      rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two]; exact h20
    exact hα1 (hneg.trans hneg1)
  have hquad : α ^ 2 + α + 1 = 0 :=
    (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hα0 hα_add1)
  have hli : LinearIndependent (ZMod 2) ![1, α] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (c 0) with hc0 | hc0 <;> rcases h01 (c 1) with hc1 | hc1
    · intro i; fin_cases i <;> simp [hc0, hc1]
    · exact absurd (by simpa [hc0, hc1] using hc) hα0
    · exfalso; simp [hc0, hc1] at hc
    · exfalso; simp only [Matrix.cons_val_zero, hc0, one_smul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hc1, add_comm] at hc
      exact hα_add1 hc
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by
    have hnat := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, ZMod.card] at hnat
    have hpow2 : 2 ^ Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ^ 2 := by
      rw [← hnat]; norm_num
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow2
  let w : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfin])
  exact ⟨α, w, hquad, by simp [w, coe_basisOfLinearIndependentOfCardEqFinrank],
    by simp [w, coe_basisOfLinearIndependentOfCardEqFinrank]⟩

end Example98

end Papers.arxiv_2603_06309
