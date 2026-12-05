module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ben Taher, K. Schmüdgen, E. H.
   Zerouali, "The Quaternionic Moment Problem", arXiv:2608.00188,
   https://arxiv.org/abs/2608.00188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00188.QuatPrelims
public import Papers.arxiv_2608_00188.QuatChoquet
public import Papers.arxiv_2608_00188.PolySpacesHermitian
public import Papers.arxiv_2608_00188.GeneralMoments
public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.Algebra.Order.Positivstellensatz
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Preordering and Hankel Criteria for `\mathbb{H}^\infty[q^*, q]`

Formalizes Section 7 (`\label{mpinfty}`, lines 2009–2167) of *The Quaternionic Moment Problem*
(`arXiv:2608.00188`): the embedding `ℝ[x₀, x₁, x₂, x₃] →ₗ[ℝ] \mathbb{H}^\infty[q^*, q]`,
basic closed semi-algebraic sets `K(\mathsf{f}) \subseteq ℍ`,
Schmüdgen's preordering criterion for compact `K(\mathsf{f})`,
Example `\label{exmp7.2}` (showing the redundant fourth preordering condition can be dropped via
Putinar's Positivstellensatz), localized Hankel matrices `H(fL)` (`\ref{eq67}`, `\ref{hgl}`), and
Corollary `\label{cor7.3}`.

## Main declarations

- `Papers.arxiv_2608_00188.fullPolyFromMv`, `isRealQuat_apply_fullPolyFromMv`: real polynomial
  embedding into `\mathbb{H}^\infty[q^*, q]` and real-valuedness of `ℍ`-linear functionals on it.
- `Papers.arxiv_2608_00188.quatBasicClosedSet`, `isClosed_quatBasicClosedSet`,
  `isCompact_quatBasicClosedSet_iff`: basic closed semi-algebraic subsets `K(\mathsf{f}) ⊆ ℍ`.
- `Papers.arxiv_2608_00188.exists_isQuatKMomentFun_quatBasicClosedSet_iff`: Theorem
  `\label{mpppreordering}`.
- `Papers.arxiv_2608_00188.exmpGen0`, `exmpGen1`, `exmpGens`,
  `exists_isQuatKMomentFun_exmpGens_four_iff`, `exists_isQuatKMomentFun_exmpGens_three_iff`,
  `qI_mem_quatBasicClosedSet_exmpGens`: Example `\label{exmp7.2}` and non-vacuity witness.
- `Papers.arxiv_2608_00188.localizedHankelMatrix`, `QuatMatrixPosSemidef`,
  `apply_fullPolyFromMv_mul_sq`, `forall_mul_sq_nonneg_iff_quatMatrixPosSemidef`,
  `exists_isQuatKMomentFun_quatBasicClosedSet_iff_hankel`: localized Hankel matrices
  (`\ref{eq67}`, `\ref{hgl}`) and Corollary `\label{cor7.3}`.

## Source correspondence

Formalizes Section 7 (`\label{mpinfty}`, lines 2009–2167) of
`TheQuaternionicMP.tex` (`arXiv:2608.00188`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix Quaternion

namespace Papers.arxiv_2608_00188

/-! ### 1. Polynomial embedding `ℝ[x₀, x₁, x₂, x₃] → \mathbb{H}^\infty[q^*, q]` and
basic closed semi-algebraic sets -/

section EmbeddingAndSemiAlgebraic

private lemma mvPolyToCMap_mem_hermitianPart (P : MvPolynomial (Fin 4) ℝ) :
    mvPolyToCMap P ∈ hermitianPart (polySpaceWithTop ⊤) := by
  rw [hermitianPart_fullPolySpace]
  exact ⟨P, rfl⟩

private lemma toQuatCMap_mvPolyToCMap_mem (P : MvPolynomial (Fin 4) ℝ) :
    toQuatCMap (mvPolyToCMap P) ∈ polySpaceWithTop ⊤ :=
  toQuatCMap_mem_of_mem_hermitianPart (mvPolyToCMap_mem_hermitianPart P)

/-- Canonical `ℝ`-linear embedding of `ℝ[x₀, x₁, x₂, x₃]` into `\mathbb{H}^\infty[q^*, q]`. -/
def fullPolyFromMv : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] polySpaceWithTop ⊤ where
  toFun P := ⟨toQuatCMap (mvPolyToCMap P), toQuatCMap_mvPolyToCMap_mem P⟩
  map_add' P Q := Subtype.ext (by simp)
  map_smul' r P := Subtype.ext (ContinuousMap.ext fun q ↦ by simp)

lemma fullPolyFromMv_def (P : MvPolynomial (Fin 4) ℝ) :
    fullPolyFromMv P =
      ⟨toQuatCMap (mvPolyToCMap P),
        toQuatCMap_mem_of_mem_hermitianPart (hermitianPart_fullPolySpace.symm ▸ ⟨P, rfl⟩)⟩ := by
  rfl

theorem coe_fullPolyFromMv (P : MvPolynomial (Fin 4) ℝ) :
    (fullPolyFromMv P : C(ℍ, ℍ)) = toQuatCMap (mvPolyToCMap P) := by
  rfl

@[simp, grind =]
theorem fullPolyFromMv_apply (P : MvPolynomial (Fin 4) ℝ) (q : ℍ) :
    (fullPolyFromMv P : C(ℍ, ℍ)) q = (mvPolyToCMap P q : ℍ) := by
  rw [coe_fullPolyFromMv, toQuatCMap_apply]

theorem fullPolyFromMv_one :
    (fullPolyFromMv 1 : C(ℍ, ℍ)) = 1 := by
  rw [coe_fullPolyFromMv, map_one, map_one]

theorem fullPolyFromMv_C (r : ℝ) :
    (fullPolyFromMv (MvPolynomial.C r) : C(ℍ, ℍ)) = ContinuousMap.const ℍ (r : ℍ) := by
  refine ContinuousMap.ext fun q ↦ ?_
  rw [fullPolyFromMv_apply, mvPolyToCMap_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  simp [Algebra.algebraMap_eq_smul_one, ContinuousMap.const_apply]

theorem fullPolyFromMv_add (P Q : MvPolynomial (Fin 4) ℝ) :
    fullPolyFromMv (P + Q) = fullPolyFromMv P + fullPolyFromMv Q :=
  map_add fullPolyFromMv P Q

theorem fullPolyFromMv_smul (r : ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    fullPolyFromMv (r • P) = r • fullPolyFromMv P :=
  map_smul fullPolyFromMv r P

theorem fullPolyFromMv_mul (P Q : MvPolynomial (Fin 4) ℝ) :
    (fullPolyFromMv (P * Q) : C(ℍ, ℍ)) =
      (fullPolyFromMv P : C(ℍ, ℍ)) * (fullPolyFromMv Q : C(ℍ, ℍ)) := by
  rw [coe_fullPolyFromMv, coe_fullPolyFromMv, coe_fullPolyFromMv, map_mul, map_mul]

theorem mvPolyToCMap_apply_eq_eval (P : MvPolynomial (Fin 4) ℝ) (q : ℍ) :
    mvPolyToCMap P q = MvPolynomial.eval (Quaternion.equivTuple ℝ q) P := by
  conv_lhs => rw [← (Quaternion.equivTuple ℝ).symm_apply_apply q]
  exact mvPolyToCMap_apply_symm P (Quaternion.equivTuple ℝ q)

private lemma isRealQuat_of_comm_qI_qJ {s : ℍ} (hI : qI * s = s * qI) (hJ : qJ * s = s * qJ) :
    IsRealQuat s := by
  have hI_l : qI * s = ⟨-s.imI, s.re, -s.imK, s.imJ⟩ := by ext <;> simp [qI_def]
  have hI_r : s * qI = ⟨-s.imI, s.re, s.imK, -s.imJ⟩ := by ext <;> simp [qI_def]
  have hJ_l : qJ * s = ⟨-s.imJ, s.imK, s.re, -s.imI⟩ := by ext <;> simp [qJ_def]
  have hJ_r : s * qJ = ⟨-s.imJ, -s.imK, s.re, s.imI⟩ := by ext <;> simp [qJ_def]
  rw [hI_l, hI_r] at hI
  rw [hJ_l, hJ_r] at hJ
  have himJ : s.imJ = 0 := by linarith [congrArg QuaternionAlgebra.imK hI]
  have himK : s.imK = 0 := by linarith [congrArg QuaternionAlgebra.imJ hI]
  have himI : s.imI = 0 := by linarith [congrArg QuaternionAlgebra.imK hJ]
  rw [isRealQuat_iff]
  ext <;> simp [himI, himJ, himK]

/-- Every two-sided `ℍ`-linear functional on `\mathbb{H}^\infty[q^*, q]` maps real polynomials
`P ∈ ℝ[x₀, x₁, x₂, x₃]` to real quaternions (`IsRealQuat`). -/
theorem isRealQuat_apply_fullPolyFromMv {L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ}
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L)
    (P : MvPolynomial (Fin 4) ℝ) :
    IsRealQuat (L (fullPolyFromMv P)) := by
  have hcomm (c : ℍ) : c * L (fullPolyFromMv P) = L (fullPolyFromMv P) * c := by
    have heq :
        (⟨ContinuousMap.const ℍ c * (fullPolyFromMv P).1,
            (isTwoSidedHSubspace_polySpaceWithTop ⊤).const_mul_mem c (fullPolyFromMv P).2⟩ :
          polySpaceWithTop ⊤) =
        ⟨(fullPolyFromMv P).1 * ContinuousMap.const ℍ c,
          (isTwoSidedHSubspace_polySpaceWithTop ⊤).mul_const_mem (fullPolyFromMv P).2 c⟩ := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply, fullPolyFromMv_apply]
      exact (Algebra.commutes (mvPolyToCMap P q) c).symm
    calc c * L (fullPolyFromMv P)
        = L ⟨ContinuousMap.const ℍ c * (fullPolyFromMv P).1,
            (isTwoSidedHSubspace_polySpaceWithTop ⊤).const_mul_mem c (fullPolyFromMv P).2⟩ :=
          (hL.map_const_mul c (fullPolyFromMv P)).symm
      _ = L ⟨(fullPolyFromMv P).1 * ContinuousMap.const ℍ c,
            (isTwoSidedHSubspace_polySpaceWithTop ⊤).mul_const_mem (fullPolyFromMv P).2 c⟩ := by
          rw [heq]
      _ = L (fullPolyFromMv P) * c := hL.map_mul_const (fullPolyFromMv P) c
  exact isRealQuat_of_comm_qI_qJ (hcomm qI) (hcomm qJ)

theorem isNonnegRealQuat_apply_fullPolyFromMv_iff {L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ}
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L)
    (P : MvPolynomial (Fin 4) ℝ) :
    IsNonnegRealQuat (L (fullPolyFromMv P)) ↔ 0 ≤ (L (fullPolyFromMv P)).re :=
  ⟨fun h ↦ h.re_nonneg,
    fun h ↦ isNonnegRealQuat_iff.mpr ⟨isRealQuat_iff.mp (isRealQuat_apply_fullPolyFromMv hL P), h⟩⟩

/-- The basic closed semi-algebraic set `K(\mathsf{f}) \subseteq ℍ` cut out by a `k`-tuple of
polynomials `f : Fin k → ℝ[x₀, x₁, x₂, x₃]`. -/
def quatBasicClosedSet {k : ℕ} (f : Fin k → MvPolynomial (Fin 4) ℝ) : Set ℍ :=
  { q : ℍ | Quaternion.equivTuple ℝ q ∈ MvPolynomial.basicClosedSet (Set.range f) }

lemma quatBasicClosedSet_def {k : ℕ} (f : Fin k → MvPolynomial (Fin 4) ℝ) :
    quatBasicClosedSet f =
      { q : ℍ | Quaternion.equivTuple ℝ q ∈ MvPolynomial.basicClosedSet (Set.range f) } := by
  rfl

@[simp, grind =]
theorem mem_quatBasicClosedSet_iff {k : ℕ} {f : Fin k → MvPolynomial (Fin 4) ℝ} {q : ℍ} :
    q ∈ quatBasicClosedSet f ↔ ∀ i : Fin k, 0 ≤ mvPolyToCMap (f i) q := by
  rw [quatBasicClosedSet_def, Set.mem_ofPred_eq, MvPolynomial.mem_basicClosedSet_iff]
  simp_rw [mvPolyToCMap_apply_eq_eval]
  exact ⟨fun h i ↦ h (f i) ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

theorem mem_quatBasicClosedSet_iff_eval {k : ℕ} {f : Fin k → MvPolynomial (Fin 4) ℝ} {q : ℍ} :
    q ∈ quatBasicClosedSet f ↔
      ∀ i : Fin k, 0 ≤ MvPolynomial.eval (Quaternion.equivTuple ℝ q) (f i) := by
  rw [mem_quatBasicClosedSet_iff]
  simp_rw [mvPolyToCMap_apply_eq_eval]

private def quatTupleHomeomorph : ℍ ≃ₜ (Fin 4 → ℝ) :=
  Quaternion.linearIsometryEquivTuple.toHomeomorph.trans
    (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph

private lemma quatBasicClosedSet_eq_preimage {k : ℕ} (f : Fin k → MvPolynomial (Fin 4) ℝ) :
    quatBasicClosedSet f =
      quatTupleHomeomorph ⁻¹' MvPolynomial.basicClosedSet (Set.range f) := by
  ext q
  have hq : quatTupleHomeomorph q = Quaternion.equivTuple ℝ q := by
    ext i
    fin_cases i <;> rfl
  simp [quatBasicClosedSet_def, hq]

theorem isClosed_quatBasicClosedSet {k : ℕ} (f : Fin k → MvPolynomial (Fin 4) ℝ) :
    IsClosed (quatBasicClosedSet f) := by
  rw [quatBasicClosedSet_eq_preimage]
  exact (MvPolynomial.isClosed_basicClosedSet (Set.range f)).preimage
    quatTupleHomeomorph.continuous

theorem isCompact_quatBasicClosedSet_iff {k : ℕ} (f : Fin k → MvPolynomial (Fin 4) ℝ) :
    IsCompact (quatBasicClosedSet f) ↔
      IsCompact (MvPolynomial.basicClosedSet (Set.range f)) := by
  rw [quatBasicClosedSet_eq_preimage]
  exact quatTupleHomeomorph.isCompact_preimage

end EmbeddingAndSemiAlgebraic

/-! ### 2. Preordering characterization and Theorem `\label{mpppreordering}` -/

section PreorderingCriterion

private def preorderingGenSet {k : ℕ} (f : Fin k → MvPolynomial (Fin 4) ℝ) :
    Set (MvPolynomial (Fin 4) ℝ) :=
  { p | ∃ (e : Fin k → Bool) (g : MvPolynomial (Fin 4) ℝ),
    p = (∏ i : Fin k, if e i then f i else 1) * g ^ 2 }

private lemma prod_bool_mul_prod_bool {k : ℕ} (f : Fin k → MvPolynomial (Fin 4) ℝ)
    (e₁ e₂ : Fin k → Bool) :
    (∏ i : Fin k, if e₁ i then f i else 1) * (∏ i : Fin k, if e₂ i then f i else 1) =
      (∏ i : Fin k, if xor (e₁ i) (e₂ i) then f i else 1) *
        (∏ i : Fin k, if e₁ i && e₂ i then f i else 1) ^ 2 := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases e₁ i <;> cases e₂ i <;> simp [sq]

private def preorderingAddSubsemiring {k : ℕ} (f : Fin k → MvPolynomial (Fin 4) ℝ) :
    Subsemiring (MvPolynomial (Fin 4) ℝ) where
  carrier := AddSubmonoid.closure (preorderingGenSet f)
  zero_mem' := (AddSubmonoid.closure (preorderingGenSet f)).zero_mem
  one_mem' := AddSubmonoid.subset_closure ⟨fun _ ↦ false, 1, by simp⟩
  add_mem' ha hb := (AddSubmonoid.closure (preorderingGenSet f)).add_mem ha hb
  mul_mem' {x y} hx hy := by
    induction hx using AddSubmonoid.closure_induction generalizing y with
    | mem x hx_gen =>
      rcases hx_gen with ⟨e₁, g₁, rfl⟩
      induction hy using AddSubmonoid.closure_induction with
      | mem y hy_gen =>
        rcases hy_gen with ⟨e₂, g₂, rfl⟩
        refine AddSubmonoid.subset_closure
          ⟨fun i ↦ xor (e₁ i) (e₂ i),
            (∏ i : Fin k, if e₁ i && e₂ i then f i else 1) * g₁ * g₂, ?_⟩
        calc ((∏ i : Fin k, if e₁ i then f i else 1) * g₁ ^ 2) *
              ((∏ i : Fin k, if e₂ i then f i else 1) * g₂ ^ 2)
            = ((∏ i : Fin k, if e₁ i then f i else 1) *
                (∏ i : Fin k, if e₂ i then f i else 1)) * (g₁ ^ 2 * g₂ ^ 2) := by ring
          _ = ((∏ i : Fin k, if xor (e₁ i) (e₂ i) then f i else 1) *
                (∏ i : Fin k, if e₁ i && e₂ i then f i else 1) ^ 2) * (g₁ ^ 2 * g₂ ^ 2) := by
              rw [prod_bool_mul_prod_bool]
          _ = (∏ i : Fin k, if xor (e₁ i) (e₂ i) then f i else 1) *
                ((∏ i : Fin k, if e₁ i && e₂ i then f i else 1) * g₁ * g₂) ^ 2 := by ring
      | zero => simp
      | add y₁ y₂ _ _ ihy₁ ihy₂ =>
        rw [mul_add]
        exact (AddSubmonoid.closure (preorderingGenSet f)).add_mem ihy₁ ihy₂
    | zero => simp
    | add x₁ x₂ _ _ ihx₁ ihx₂ =>
      rw [add_mul]
      exact (AddSubmonoid.closure (preorderingGenSet f)).add_mem (ihx₁ hy) (ihx₂ hy)

private lemma preorderingClosure_le_preorderingAddSubsemiring {k : ℕ}
    (f : Fin k → MvPolynomial (Fin 4) ℝ) :
    Subsemiring.preorderingClosure (Set.range f) ≤ preorderingAddSubsemiring f := by
  rw [Subsemiring.preorderingClosure_le_iff]
  constructor
  · rw [← Subsemiring.closure_isSquare, Subsemiring.closure_le]
    rintro _ ⟨a, rfl⟩
    change a * a ∈ AddSubmonoid.closure (preorderingGenSet f)
    exact AddSubmonoid.subset_closure ⟨fun _ ↦ false, a, by simp [sq]⟩
  · rintro _ ⟨i, rfl⟩
    change f i ∈ AddSubmonoid.closure (preorderingGenSet f)
    refine AddSubmonoid.subset_closure ⟨fun j ↦ decide (j = i), 1, ?_⟩
    simp [Finset.prod_ite_eq']

/-- General Archimedean Positivstellensatz cone criterion (`L2021–2033`): if `C` contains every
real polynomial strictly positive on `K` and `L` is nonnegative on `C`, then `L` is weakly
`K`-positive on `\mathbb{H}^\infty[q^*, q]` (taking `h = 1`). -/
theorem isWeaklyPolyKPositive_top_of_cone {K : Set ℍ} (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    {C : Set (MvPolynomial (Fin 4) ℝ)}
    (hpos_mem : ∀ P : MvPolynomial (Fin 4) ℝ,
      (∀ q ∈ K, 0 < mvPolyToCMap P q) → P ∈ C)
    (hL_nonneg : ∀ P ∈ C, IsNonnegRealQuat (L (fullPolyFromMv P))) :
    IsWeaklyPolyKPositive ⊤ K L := by
  rw [isWeaklyPolyKPositive_iff]
  intro g hg
  have hg_mem : g.1 ∈ mvPolyToCMap.range.toSubmodule := hermitianPart_fullPolySpace ▸ g.2
  obtain ⟨P, hP⟩ := hg_mem
  have hPc : mvPolyToCMap P = g.1 := hP
  have h1_mem : (1 : C(ℍ, ℝ)) ∈ hermitianPart (polySpaceWithTop ⊤) :=
    (mem_polyHerPosCone_iff.mp (one_mem_polyHerPosCone ⊤ K)).1
  refine ⟨⟨1, h1_mem⟩, fun _ _ ↦ zero_le_one, fun ε hε ↦ ?_⟩
  have hpos : ∀ q ∈ K, 0 < mvPolyToCMap (P + MvPolynomial.C ε) q := by
    intro q hq
    have hC : mvPolyToCMap (MvPolynomial.C ε) q = ε := by
      rw [mvPolyToCMap_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rfl
    rw [map_add, ContinuousMap.add_apply, hPc, hC]
    linarith [hg q hq]
  have hnn := hL_nonneg (P + MvPolynomial.C ε) (hpos_mem _ hpos)
  have heq_sub :
      (⟨toQuatCMap (g + ε • ⟨1, h1_mem⟩).1,
          toQuatCMap_mem_of_mem_hermitianPart (g + ε • ⟨1, h1_mem⟩).2⟩ :
        polySpaceWithTop ⊤) =
      fullPolyFromMv (P + MvPolynomial.C ε) := by
    refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
    simp only [fullPolyFromMv_apply, toQuatCMap_apply, Submodule.coe_add,
      Submodule.coe_smul_of_tower, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one, map_add, hPc]
    rw [mvPolyToCMap_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  rwa [heq_sub]

/-- Moment-functional consequence of `isWeaklyPolyKPositive_top_of_cone` (`L2021–2033`) for closed
`K ⊆ ℍ` via Theorem `\label{thm:quaternion_haviland}`. -/
theorem exists_isQuatKMomentFun_top_of_cone {K : Set ℍ} (hK : IsClosed K)
    (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L)
    {C : Set (MvPolynomial (Fin 4) ℝ)}
    (hpos_mem : ∀ P : MvPolynomial (Fin 4) ℝ,
      (∀ q ∈ K, 0 < mvPolyToCMap P q) → P ∈ C)
    (hL_nonneg : ∀ P ∈ C, IsNonnegRealQuat (L (fullPolyFromMv P))) :
    ∃ μ : Measure ℍ, IsQuatKMomentFun K (polySpaceWithTop ⊤) L μ :=
  (exists_isQuatKMomentFun_polySpaceWithTop_iff_weak ⊤ hK L hL).mpr
    (isWeaklyPolyKPositive_top_of_cone L hpos_mem hL_nonneg)

/-- Characterization of the preordering `T(\mathsf{f})` (`L2057–2061`) as the additive submonoid
generated by all products `(∏ i, f_i^{e_i}) * g^2` with `e ∈ {0, 1}^k` and `g ∈ ℝ[x]`. -/
theorem preorderingClosure_range_eq_addSubmonoidClosure {k : ℕ}
    (f : Fin k → MvPolynomial (Fin 4) ℝ) :
    (Subsemiring.preorderingClosure (Set.range f)).toAddSubmonoid =
      AddSubmonoid.closure { p | ∃ (e : Fin k → Bool) (g : MvPolynomial (Fin 4) ℝ),
        p = (∏ i : Fin k, if e i then f i else 1) * g ^ 2 } := by
  refine le_antisymm (preorderingClosure_le_preorderingAddSubsemiring f) ?_
  rw [AddSubmonoid.closure_le]
  rintro _ ⟨e, g, rfl⟩
  change (∏ i : Fin k, if e i then f i else 1) * g ^ 2 ∈
    Subsemiring.preorderingClosure (Set.range f)
  refine Subsemiring.mul_mem _ (Subsemiring.prod_mem _ fun i _ ↦ ?_)
    (Subsemiring.sumSq_le_preorderingClosure _
      (Subsemiring.mem_sumSq.mpr (IsSquare.sq g).isSumSq))
  cases e i
  · simp
  · simpa using Subsemiring.subset_preorderingClosure (Set.range f) ⟨i, rfl⟩

private lemma isNonnegRealQuat_preorderingClosure_of_forall {k : ℕ}
    (f : Fin k → MvPolynomial (Fin 4) ℝ) (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (hpre : ∀ (e : Fin k → Bool) (g : MvPolynomial (Fin 4) ℝ),
      IsNonnegRealQuat
        (L (fullPolyFromMv ((∏ i : Fin k, if e i then f i else 1) * g ^ 2)))) :
    ∀ p ∈ (Subsemiring.preorderingClosure (Set.range f) : Set (MvPolynomial (Fin 4) ℝ)),
      IsNonnegRealQuat (L (fullPolyFromMv p)) := by
  let M : AddSubmonoid (MvPolynomial (Fin 4) ℝ) :=
    { carrier := { p | IsNonnegRealQuat (L (fullPolyFromMv p)) }
      zero_mem' := by
        change IsNonnegRealQuat (L (fullPolyFromMv 0))
        rw [map_zero, map_zero]
        exact isNonnegRealQuat_zero
      add_mem' := fun {p q} hp hq ↦ by
        change IsNonnegRealQuat (L (fullPolyFromMv (p + q)))
        rw [fullPolyFromMv_add, map_add]
        exact hp.add hq }
  have hle : AddSubmonoid.closure (preorderingGenSet f) ≤ M := by
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨e, g, rfl⟩
    exact hpre e g
  intro p hp
  exact hle (preorderingClosure_le_preorderingAddSubsemiring f hp)

/-- **Theorem `\label{mpppreordering}`** (`L2063–2083`): if `K(\mathsf{f})` is compact and
`L : \mathbb{H}^\infty[q^*, q] → \mathbb{H}` is two-sided `ℍ`-linear, then `L` is a
`K(\mathsf{f})`-moment functional if and only if
`L(f_1^{e_1} \cdots f_k^{e_k} g^2) ≥ 0` for all `e ∈ {0, 1}^k` and `g ∈ ℝ[x₀, x₁, x₂, x₃]`. -/
theorem exists_isQuatKMomentFun_quatBasicClosedSet_iff {k : ℕ}
    (f : Fin k → MvPolynomial (Fin 4) ℝ) (hc : IsCompact (quatBasicClosedSet f))
    (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun (quatBasicClosedSet f) (polySpaceWithTop ⊤) L μ) ↔
      ∀ (e : Fin k → Bool) (g : MvPolynomial (Fin 4) ℝ),
        IsNonnegRealQuat
          (L (fullPolyFromMv ((∏ i : Fin k, if e i then f i else 1) * g ^ 2))) := by
  constructor
  · intro hμ e g
    have hpos := ((exists_isQuatKMomentFun_polySpaceWithTop_iff ⊤
      (isClosed_quatBasicClosedSet f) L hL).mp hμ)
    rw [isPolyKPositive_iff] at hpos
    let p : MvPolynomial (Fin 4) ℝ := (∏ i : Fin k, if e i then f i else 1) * g ^ 2
    have hnn : ∀ q ∈ quatBasicClosedSet f, 0 ≤ mvPolyToCMap p q := by
      intro q hq
      rw [mem_quatBasicClosedSet_iff] at hq
      rw [mvPolyToCMap_apply_eq_eval]
      simp only [p, map_mul, map_prod, map_pow]
      refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (sq_nonneg _)
      cases he : e i
      · simp
      · simp only [↓reduceIte]
        rw [← mvPolyToCMap_apply_eq_eval]
        exact hq i
    have hres := hpos ⟨mvPolyToCMap p, mvPolyToCMap_mem_hermitianPart p⟩ hnn
    have hfull : (⟨toQuatCMap (mvPolyToCMap p),
        toQuatCMap_mem_of_mem_hermitianPart (mvPolyToCMap_mem_hermitianPart p)⟩ :
          polySpaceWithTop ⊤) = fullPolyFromMv p := rfl
    rwa [hfull] at hres
  · intro hpre
    refine exists_isQuatKMomentFun_top_of_cone (isClosed_quatBasicClosedSet f) L hL
      (C := (Subsemiring.preorderingClosure (Set.range f) : Set (MvPolynomial (Fin 4) ℝ)))
      ?_ (isNonnegRealQuat_preorderingClosure_of_forall f L hpre)
    intro P hP
    refine MvPolynomial.mem_preorderingClosure_of_isCompact_of_forall_eval_pos
      (Set.finite_range f) ((isCompact_quatBasicClosedSet_iff f).mp hc) fun x hx ↦ ?_
    have hq : (Quaternion.equivTuple ℝ).symm x ∈ quatBasicClosedSet f := by
      rw [quatBasicClosedSet_def, Set.mem_ofPred_eq, Equiv.apply_symm_apply]
      exact hx
    have hev := hP ((Quaternion.equivTuple ℝ).symm x) hq
    rwa [mvPolyToCMap_apply_symm] at hev

/-- Explicit `k = 2` specialization of Theorem `\label{mpppreordering}` (`L2085–2093`). -/
theorem exists_isQuatKMomentFun_fin_two_iff
    (f : Fin 2 → MvPolynomial (Fin 4) ℝ) (hc : IsCompact (quatBasicClosedSet f))
    (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun (quatBasicClosedSet f) (polySpaceWithTop ⊤) L μ) ↔
      ∀ g : MvPolynomial (Fin 4) ℝ,
        IsNonnegRealQuat (L (fullPolyFromMv (g ^ 2))) ∧
          IsNonnegRealQuat (L (fullPolyFromMv (f 0 * g ^ 2))) ∧
          IsNonnegRealQuat (L (fullPolyFromMv (f 1 * g ^ 2))) ∧
          IsNonnegRealQuat (L (fullPolyFromMv (f 0 * f 1 * g ^ 2))) := by
  rw [exists_isQuatKMomentFun_quatBasicClosedSet_iff f hc L hL]
  constructor
  · intro h g
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h ![false, false] g
    · simpa using h ![true, false] g
    · simpa using h ![false, true] g
    · simpa [mul_assoc] using h ![true, true] g
  · intro h e g
    rw [Fin.prod_univ_two]
    cases e0 : e 0 <;> cases e1 : e 1
    · simpa using (h g).1
    · simpa using (h g).2.2.1
    · simpa using (h g).2.1
    · simpa [mul_assoc] using (h g).2.2.2

end PreorderingCriterion

/-! ### 3. Example `\label{exmp7.2}` -/

section Example72

/-- First generator `1 - q^* q = 1 - (x₀² + x₁² + x₂² + x₃²)` in Example `\label{exmp7.2}`. -/
def exmpGen0 : MvPolynomial (Fin 4) ℝ :=
  1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
    MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2)

/-- Second generator `q^* i - i q = 2 x₁` in Example `\label{exmp7.2}`. -/
def exmpGen1 : MvPolynomial (Fin 4) ℝ :=
  2 * MvPolynomial.X 1

/-- Generator tuple `f = (1 - q^* q, q^* i - i q)` in Example `\label{exmp7.2}`. -/
def exmpGens : Fin 2 → MvPolynomial (Fin 4) ℝ :=
  ![exmpGen0, exmpGen1]

lemma exmpGen0_def :
    exmpGen0 = 1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2) := by rfl

lemma exmpGen1_def : exmpGen1 = 2 * MvPolynomial.X 1 := by rfl

lemma exmpGens_def : exmpGens = ![exmpGen0, exmpGen1] := by rfl

@[simp] lemma exmpGens_zero : exmpGens 0 = exmpGen0 := by rfl
@[simp] lemma exmpGens_one : exmpGens 1 = exmpGen1 := by rfl

theorem toQuatCMap_mvPolyToCMap_exmpGen0 (q : ℍ) :
    toQuatCMap (mvPolyToCMap exmpGen0) q = 1 - star q * q := by
  rw [exmpGen0_def, toQuatCMap_apply]
  have hval : mvPolyToCMap
      (1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2)) q =
      1 - normSqCMap q := by
    simp only [map_sub, map_one, map_add, map_pow, mvPolyToCMap_X, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, ContinuousMap.add_apply, ContinuousMap.pow_apply,
      coordCMap_zero_apply, coordCMap_one_apply, coordCMap_two_apply, coordCMap_three_apply,
      normSqCMap_apply]
  rw [hval, Quaternion.coe_sub, Quaternion.coe_one, normSqCMap_eq_norm_sq,
    (star_mul_self_eq_self_mul_star q).2]

theorem toQuatCMap_mvPolyToCMap_exmpGen1 (q : ℍ) :
    toQuatCMap (mvPolyToCMap exmpGen1) q = star q * qI - qI * q := by
  rw [exmpGen1_def, toQuatCMap_apply]
  have hval : mvPolyToCMap (2 * MvPolynomial.X 1) q = 2 * q.imI := by
    rw [show (2 : MvPolynomial (Fin 4) ℝ) = MvPolynomial.C 2 by rfl]
    simp [map_mul, mvPolyToCMap_X]
  rw [hval, ← smul_eq_mul, Quaternion.coe_smul, imI_coe_eq_star_mul_sub q, smul_smul]
  norm_num

theorem mem_quatBasicClosedSet_exmpGens_iff (q : ℍ) :
    q ∈ quatBasicClosedSet exmpGens ↔ ‖q‖ ≤ 1 ∧ 0 ≤ q.imI := by
  rw [mem_quatBasicClosedSet_iff, Fin.forall_fin_two]
  have h0 : mvPolyToCMap exmpGen0 q = 1 - ‖q‖ ^ 2 := by
    rw [exmpGen0_def]
    simp only [map_sub, map_one, map_add, map_pow, mvPolyToCMap_X, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, ContinuousMap.add_apply, ContinuousMap.pow_apply,
      coordCMap_zero_apply, coordCMap_one_apply, coordCMap_two_apply, coordCMap_three_apply]
    rw [← normSqCMap_eq_norm_sq, normSqCMap_apply]
  have h1 : mvPolyToCMap exmpGen1 q = 2 * q.imI := by
    rw [exmpGen1_def, show (2 : MvPolynomial (Fin 4) ℝ) = MvPolynomial.C 2 by rfl]
    simp [map_mul, mvPolyToCMap_X]
  rw [exmpGens_zero, exmpGens_one, h0, h1]
  constructor
  · rintro ⟨hq0, hq1⟩
    refine ⟨?_, by linarith⟩
    have hsq : ‖q‖ ^ 2 ≤ 1 ^ 2 := by linarith
    nlinarith [norm_nonneg q]
  · rintro ⟨hq0, hq1⟩
    refine ⟨?_, by linarith⟩
    have hsq : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
    linarith

/-- The quadratic module generated by `{exmpGen0, exmpGen1}` is Archimedean. -/
theorem isArchimedeanQuadraticModule_exmpGens :
    (AddSubmonoid.quadraticModuleClosure (Set.range exmpGens)).IsArchimedeanQuadraticModule := by
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq]
  refine ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, 1, ?_⟩
  have heq : ((1 : ℕ) : MvPolynomial (Fin 4) ℝ) - ∑ i : Fin 4, MvPolynomial.X i ^ 2 =
      exmpGen0 := by
    rw [Nat.cast_one, Fin.sum_univ_four, exmpGen0_def]
  rw [heq]
  exact AddSubmonoid.subset_quadraticModuleClosure (Set.range exmpGens) ⟨0, rfl⟩

/-- The semi-algebraic set `K(exmpGens)` in Example `\label{exmp7.2}` is compact. -/
theorem isCompact_quatBasicClosedSet_exmpGens :
    IsCompact (quatBasicClosedSet exmpGens) := by
  rw [isCompact_quatBasicClosedSet_iff,
    ← MvPolynomial.basicClosedSet_quadraticModuleClosure (Set.range exmpGens)]
  exact isArchimedeanQuadraticModule_exmpGens.isCompact_basicClosedSet

/-- Example `\label{exmp7.2}` (four-condition form): `L` is a `K(exmpGens)`-moment functional iff
`\eqref{threeconditions}` and `\eqref{fourthcondition}` hold for all `g`. -/
theorem exists_isQuatKMomentFun_exmpGens_four_iff
    (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L) :
    (∃ μ : Measure ℍ,
        IsQuatKMomentFun (quatBasicClosedSet exmpGens) (polySpaceWithTop ⊤) L μ) ↔
      ∀ g : MvPolynomial (Fin 4) ℝ,
        IsNonnegRealQuat (L (fullPolyFromMv (g ^ 2))) ∧
          IsNonnegRealQuat (L (fullPolyFromMv (exmpGen0 * g ^ 2))) ∧
          IsNonnegRealQuat (L (fullPolyFromMv (exmpGen1 * g ^ 2))) ∧
          IsNonnegRealQuat (L (fullPolyFromMv (exmpGen0 * exmpGen1 * g ^ 2))) := by
  simpa [exmpGens_zero, exmpGens_one] using
    exists_isQuatKMomentFun_fin_two_iff exmpGens isCompact_quatBasicClosedSet_exmpGens L hL

/-- Example `\label{exmp7.2}` (reduced three-condition form): the fourth condition
`\eqref{fourthcondition}` can be omitted because the quadratic module is Archimedean (via
Putinar's Positivstellensatz). -/
theorem exists_isQuatKMomentFun_exmpGens_three_iff
    (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L) :
    (∃ μ : Measure ℍ,
        IsQuatKMomentFun (quatBasicClosedSet exmpGens) (polySpaceWithTop ⊤) L μ) ↔
      ∀ g : MvPolynomial (Fin 4) ℝ,
        IsNonnegRealQuat (L (fullPolyFromMv (g ^ 2))) ∧
          IsNonnegRealQuat (L (fullPolyFromMv (exmpGen0 * g ^ 2))) ∧
          IsNonnegRealQuat (L (fullPolyFromMv (exmpGen1 * g ^ 2))) := by
  constructor
  · intro hμ g
    have h4 := (exists_isQuatKMomentFun_exmpGens_four_iff L hL).mp hμ g
    exact ⟨h4.1, h4.2.1, h4.2.2.1⟩
  · intro h3
    let M : AddSubmonoid (MvPolynomial (Fin 4) ℝ) :=
      { carrier := { p | IsNonnegRealQuat (L (fullPolyFromMv p)) }
        zero_mem' := by
          change IsNonnegRealQuat (L (fullPolyFromMv 0))
          rw [map_zero, map_zero]
          exact isNonnegRealQuat_zero
        add_mem' := fun {p q} hp hq ↦ by
          change IsNonnegRealQuat (L (fullPolyFromMv (p + q)))
          rw [fullPolyFromMv_add, map_add]
          exact hp.add hq }
    have hM_le : AddSubmonoid.quadraticModuleClosure (Set.range exmpGens) ≤ M := by
      rw [AddSubmonoid.quadraticModuleClosure_def, AddSubmonoid.closure_le]
      rintro y (⟨a, rfl⟩ | ⟨a, p, ⟨i, rfl⟩, rfl⟩)
      · exact (h3 a).1
      · rcases i with ⟨_ | _ | _, hi⟩
        · change IsNonnegRealQuat (L (fullPolyFromMv (a ^ 2 * exmpGens 0)))
          rw [exmpGens_zero, mul_comm]
          exact (h3 a).2.1
        · change IsNonnegRealQuat (L (fullPolyFromMv (a ^ 2 * exmpGens 1)))
          rw [exmpGens_one, mul_comm]
          exact (h3 a).2.2
        · omega
    refine exists_isQuatKMomentFun_top_of_cone (isClosed_quatBasicClosedSet exmpGens) L hL
      (C := (AddSubmonoid.quadraticModuleClosure (Set.range exmpGens) :
        Set (MvPolynomial (Fin 4) ℝ))) ?_ fun P hP ↦ hM_le hP
    intro P hP
    refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
      isArchimedeanQuadraticModule_exmpGens fun x hx ↦ ?_
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
    have hq : (Quaternion.equivTuple ℝ).symm x ∈ quatBasicClosedSet exmpGens := by
      rw [quatBasicClosedSet_def, Set.mem_ofPred_eq, Equiv.apply_symm_apply]
      exact hx
    have hev := hP ((Quaternion.equivTuple ℝ).symm x) hq
    rwa [mvPolyToCMap_apply_symm] at hev

/-- Non-vacuity witness for Example `\label{exmp7.2}`: `i ∈ K(exmpGens)`. -/
theorem qI_mem_quatBasicClosedSet_exmpGens : qI ∈ quatBasicClosedSet exmpGens := by
  rw [mem_quatBasicClosedSet_exmpGens_iff]
  have hnorm : ‖qI‖ = 1 := by
    have hsq : Quaternion.normSq qI = 1 := by simp [Quaternion.normSq_def', qI_def]
    nlinarith [norm_nonneg qI,
      show ‖qI‖ ^ 2 = 1 by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, hsq]]
  simp [hnorm]

/-- Joint satisfiability witness for Example `\label{exmp7.2}` via point evaluation at `i`. -/
theorem evalPolyFunctional_qI_isQuatKMomentFun_exmpGens :
    IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) (evalPolyFunctional ⊤ qI) ∧
      IsQuatKMomentFun (quatBasicClosedSet exmpGens) (polySpaceWithTop ⊤)
        (evalPolyFunctional ⊤ qI) (Measure.dirac qI) :=
  ⟨isHLinearOnSubspace_evalPolyFunctional ⊤ qI,
    evalPolyFunctional_isQuatKMomentFun_dirac ⊤ qI_mem_quatBasicClosedSet_exmpGens⟩

end Example72

/-! ### 4. Localized Hankel matrices (`\ref{eq67}`, `\ref{hgl}`) and Corollary `\label{cor7.3}` -/

section LocalizedHankel

theorem mvPolyToCMap_monomial_one (α : Fin 4 →₀ ℕ) (q : ℍ) :
    mvPolyToCMap (MvPolynomial.monomial α 1) q =
      q.re ^ α 0 * q.imI ^ α 1 * q.imJ ^ α 2 * q.imK ^ α 3 := by
  rw [mvPolyToCMap_apply_eq_eval, MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval_C,
    one_mul, Finsupp.prod, Finset.prod_subset (Finset.subset_univ α.support)]
  · rw [Fin.prod_univ_four]
    simp [mul_assoc]
  · intro i _ hi
    rw [Iff.mp Finsupp.notMem_support_iff hi, pow_zero]

/-- The localized Hankel matrix `H(fL)` of a real-linear functional
`L : \mathbb{H}^\infty[q^*, q] → \mathbb{H}` at `f ∈ ℝ[x₀, x₁, x₂, x₃]` (`\ref{eq67}`):
`H(fL)_{α, β} := ∑ γ, f_γ • L(x^{α + β + γ})`. -/
def localizedHankelMatrix (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ) (f : MvPolynomial (Fin 4) ℝ) :
    Matrix (Fin 4 →₀ ℕ) (Fin 4 →₀ ℕ) ℍ :=
  fun α β ↦ ∑ γ ∈ f.support,
    f.coeff γ • L (fullPolyFromMv (MvPolynomial.monomial (α + β + γ) 1))

lemma localizedHankelMatrix_def (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (f : MvPolynomial (Fin 4) ℝ) :
    localizedHankelMatrix L f =
      fun α β ↦ ∑ γ ∈ f.support,
        f.coeff γ • L (fullPolyFromMv (MvPolynomial.monomial (α + β + γ) 1)) := by
  rfl

@[simp, grind =]
theorem localizedHankelMatrix_apply (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (f : MvPolynomial (Fin 4) ℝ) (α β : Fin 4 →₀ ℕ) :
    localizedHankelMatrix L f α β =
      ∑ γ ∈ f.support, f.coeff γ • L (fullPolyFromMv (MvPolynomial.monomial (α + β + γ) 1)) := by
  rfl

theorem localizedHankelMatrix_transpose (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (f : MvPolynomial (Fin 4) ℝ) :
    (localizedHankelMatrix L f)ᵀ = localizedHankelMatrix L f := by
  refine Matrix.ext fun α β ↦ ?_
  simp only [Matrix.transpose_apply, localizedHankelMatrix_apply, add_comm β α]

private lemma isRealQuat_sum {ι : Type*} (s : Finset ι) {u : ι → ℍ}
    (hu : ∀ i ∈ s, IsRealQuat (u i)) : IsRealQuat (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isRealQuat_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

theorem isRealQuat_localizedHankelMatrix {L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ}
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L)
    (f : MvPolynomial (Fin 4) ℝ) (α β : Fin 4 →₀ ℕ) :
    IsRealQuat (localizedHankelMatrix L f α β) := by
  rw [localizedHankelMatrix_apply]
  exact isRealQuat_sum _ fun γ _ ↦
    (isRealQuat_apply_fullPolyFromMv hL (MvPolynomial.monomial (α + β + γ) 1)).smul _

/-- Positive semidefiniteness for quaternion-valued matrices with real entries: every entry is
real (`IsRealQuat`) and the underlying real matrix `(H · ·).re` is `Matrix.PosSemidef`. -/
def QuatMatrixPosSemidef {n : Type*} (H : Matrix n n ℍ) : Prop :=
  (∀ i j, IsRealQuat (H i j)) ∧ Matrix.PosSemidef (fun i j ↦ (H i j).re)

lemma quatMatrixPosSemidef_def {n : Type*} (H : Matrix n n ℍ) :
    QuatMatrixPosSemidef H =
      ((∀ i j, IsRealQuat (H i j)) ∧ Matrix.PosSemidef (fun i j ↦ (H i j).re)) := by
  rfl

@[simp, grind =]
theorem quatMatrixPosSemidef_iff {n : Type*} {H : Matrix n n ℍ} :
    QuatMatrixPosSemidef H ↔
      (∀ i j, IsRealQuat (H i j)) ∧ Matrix.PosSemidef (fun i j ↦ (H i j).re) :=
  Iff.rfl

theorem QuatMatrixPosSemidef.submatrix {n m : Type*} {H : Matrix n n ℍ}
    (hH : QuatMatrixPosSemidef H) (e : m → n) :
    QuatMatrixPosSemidef (H.submatrix e e) :=
  ⟨fun i j ↦ hH.1 (e i) (e j), hH.2.submatrix e⟩

/-- Identity `\ref{hgl}`: `L(f g^2) = ∑ α β, g_α g_β H(fL)_{α, β}`. -/
theorem apply_fullPolyFromMv_mul_sq (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (f g : MvPolynomial (Fin 4) ℝ) :
    L (fullPolyFromMv (f * g ^ 2)) =
      ∑ α ∈ g.support, ∑ β ∈ g.support,
        (g.coeff α * g.coeff β) • localizedHankelMatrix L f α β := by
  have hpoly : f * g ^ 2 =
      ∑ α ∈ g.support, ∑ β ∈ g.support, ∑ γ ∈ f.support,
        (g.coeff α * g.coeff β * f.coeff γ) • MvPolynomial.monomial (α + β + γ) 1 := by
    have hf : f = ∑ γ ∈ f.support, f.coeff γ • MvPolynomial.monomial γ 1 := by
      conv_lhs => rw [MvPolynomial.as_sum f]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hg : g = ∑ α ∈ g.support, g.coeff α • MvPolynomial.monomial α 1 := by
      conv_lhs => rw [MvPolynomial.as_sum g]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hgg : g ^ 2 = ∑ α ∈ g.support, ∑ β ∈ g.support,
        (g.coeff α * g.coeff β) • MvPolynomial.monomial (α + β) 1 := by
      calc g ^ 2 = g * g := sq g
        _ = (∑ α ∈ g.support, g.coeff α • MvPolynomial.monomial α 1) *
              (∑ β ∈ g.support, g.coeff β • MvPolynomial.monomial β 1) :=
            congrArg₂ (· * ·) hg hg
        _ = ∑ α ∈ g.support, ∑ β ∈ g.support,
              (g.coeff α * g.coeff β) • MvPolynomial.monomial (α + β) 1 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, MvPolynomial.monomial_mul_monomial,
              mul_one]
    calc f * g ^ 2 = g ^ 2 * f := mul_comm f (g ^ 2)
      _ = (∑ α ∈ g.support, ∑ β ∈ g.support,
              (g.coeff α * g.coeff β) • MvPolynomial.monomial (α + β) 1) *
            (∑ γ ∈ f.support, f.coeff γ • MvPolynomial.monomial γ 1) :=
          congrArg₂ (· * ·) hgg hf
      _ = ∑ α ∈ g.support, ∑ β ∈ g.support, ∑ γ ∈ f.support,
            (g.coeff α * g.coeff β * f.coeff γ) • MvPolynomial.monomial (α + β + γ) 1 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, MvPolynomial.monomial_mul_monomial,
            mul_one]
  rw [hpoly, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_sum, map_sum, localizedHankelMatrix_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [fullPolyFromMv_smul, map_smul, mul_smul]

/-- Equivalence between `L(f g^2) ≥ 0` for all `g ∈ ℝ[x₀, x₁, x₂, x₃]` and positive
semidefiniteness of the localized Hankel matrix `H(fL)` (`L2151–2155`). -/
theorem forall_mul_sq_nonneg_iff_quatMatrixPosSemidef
    (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L)
    (f : MvPolynomial (Fin 4) ℝ) :
    (∀ g : MvPolynomial (Fin 4) ℝ, IsNonnegRealQuat (L (fullPolyFromMv (f * g ^ 2)))) ↔
      QuatMatrixPosSemidef (localizedHankelMatrix L f) := by
  have hreal : ∀ α β, IsRealQuat (localizedHankelMatrix L f α β) :=
    isRealQuat_localizedHankelMatrix hL f
  have hherm : Matrix.IsHermitian (fun α β ↦ (localizedHankelMatrix L f α β).re) := by
    ext α β
    change star (localizedHankelMatrix L f β α).re = (localizedHankelMatrix L f α β).re
    rw [star_trivial, localizedHankelMatrix_apply, localizedHankelMatrix_apply, add_comm β α]
  have hre_eq (g : MvPolynomial (Fin 4) ℝ) (x : (Fin 4 →₀ ℕ) →₀ ℝ)
      (hsupp : x.support = g.support) (hcoeff : ∀ α, x α = g.coeff α) :
      (L (fullPolyFromMv (f * g ^ 2))).re =
        x.sum fun α xα ↦
          x.sum fun β xβ ↦ star xα * (localizedHankelMatrix L f α β).re * xβ := by
    rw [apply_fullPolyFromMv_mul_sq]
    let reFun : ℍ →ₗ[ℝ] ℝ :=
      { toFun := QuaternionAlgebra.re
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hre_sum :
        (∑ α ∈ g.support, ∑ β ∈ g.support,
          (g.coeff α * g.coeff β) • localizedHankelMatrix L f α β).re =
        ∑ α ∈ g.support, ∑ β ∈ g.support,
          (g.coeff α * g.coeff β) * (localizedHankelMatrix L f α β).re := by
      change reFun (∑ α ∈ g.support, ∑ β ∈ g.support,
        (g.coeff α * g.coeff β) • localizedHankelMatrix L f α β) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [LinearMap.map_smul, smul_eq_mul]
      rfl
    rw [hre_sum]
    simp only [Finsupp.sum, star_trivial, hsupp]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hcoeff α, hcoeff β]
    ring
  rw [quatMatrixPosSemidef_iff]
  constructor
  · intro hg
    refine ⟨hreal, hherm, fun x ↦ ?_⟩
    let g : MvPolynomial (Fin 4) ℝ := ∑ α ∈ x.support, MvPolynomial.monomial α (x α)
    have hcoeff : ∀ α, x α = g.coeff α := fun α ↦ by
      classical
      simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hα
      · rfl
      · exact Iff.mp Finsupp.notMem_support_iff hα
    have hsupp : x.support = g.support := by
      ext α
      simp [MvPolynomial.mem_support_iff, ← hcoeff α]
    rw [← hre_eq g x hsupp hcoeff]
    exact (hg g).re_nonneg
  · rintro ⟨_, _, hpsd⟩ g
    rw [isNonnegRealQuat_apply_fullPolyFromMv_iff hL]
    let x : (Fin 4 →₀ ℕ) →₀ ℝ :=
      ⟨g.support, g.coeff, fun _ ↦ MvPolynomial.mem_support_iff⟩
    rw [hre_eq g x rfl fun _ ↦ rfl]
    exact hpsd x

/-- **Corollary `\label{cor7.3}`** (`L2158–2166`): if `K(\mathsf{f})` is compact and
`L : \mathbb{H}^\infty[q^*, q] → \mathbb{H}` is two-sided `ℍ`-linear, then `L` is a
`K(\mathsf{f})`-moment functional if and only if every localized Hankel matrix
`H(f_1^{e_1} \cdots f_k^{e_k} L)` (`e ∈ {0, 1}^k`) is positive semidefinite. -/
theorem exists_isQuatKMomentFun_quatBasicClosedSet_iff_hankel {k : ℕ}
    (f : Fin k → MvPolynomial (Fin 4) ℝ) (hc : IsCompact (quatBasicClosedSet f))
    (L : polySpaceWithTop ⊤ →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace (isTwoSidedHSubspace_polySpaceWithTop ⊤) L) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun (quatBasicClosedSet f) (polySpaceWithTop ⊤) L μ) ↔
      ∀ e : Fin k → Bool,
        QuatMatrixPosSemidef (localizedHankelMatrix L (∏ i : Fin k, if e i then f i else 1)) := by
  rw [exists_isQuatKMomentFun_quatBasicClosedSet_iff f hc L hL]
  simp_rw [forall_mul_sq_nonneg_iff_quatMatrixPosSemidef L hL]

end LocalizedHankel

end Papers.arxiv_2608_00188

end
