module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanlin Guan, Yuqin Guo, "Constant Chern
   holomorphic sectional curvature on two-step solvmanifolds", arXiv:2610.34820,
   https://arxiv.org/abs/2610.34820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34820.FreibertSwann

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.Trace

/-!
# Pure Type I Two-Step Solvable Hermitian Lie Algebras

Formalizes Section 3 (`\section{Pure type I}`) of `arXiv:2610.34820`:

1. **Abelian complex structure and commutative associative algebra on `𝔤'`**: under pure type I
   (`fsH J = ⊥`), the complex structure `J` is abelian (`pureI_bracket_J_J`,
   `pureI_bracket_J_left`), and the product `pureIMul J x y = ⁅J x.1, y.1⁆` makes `fsDeriv L`
   into a nilpotent commutative associative real algebra when `L` is unimodular and two-step
   solvable (`prop_pureI_algebra`).
2. **Non-existence of constant Chern holomorphic sectional curvature**: no nonabelian unimodular
   two-step solvable Hermitian Lie algebra of pure type I admits constant Chern holomorphic
   sectional curvature (`thm_pureI`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_34820.pureI_bracket_J_J`, `pureI_bracket_J_left`: Eq. (12).
- `Papers.arxiv_2610_34820.pureIMul`, `pureIMul_apply`, `pureIMul_comm`, `pureIMul_assoc`,
  `pureIPow`: Eq. (11) and powers of `(𝔤', ∘)`.
- `Papers.arxiv_2610_34820.prop_pureI_algebra`: Proposition `prop:pureI-algebra`.
- `Papers.arxiv_2610_34820.thm_pureI`: Theorem `thm:pureI`.

## Source correspondence

- Section 3 of `arXiv:2610.34820`:
  - Eq. (11): `pureIMul`, `pureIMul_apply`.
  - Eq. (12): `pureI_bracket_J_J`, `pureI_bracket_J_left`.
  - Proposition `prop:pureI-algebra`: `prop_pureI_algebra`.
  - Eqs. (13)–(18) and Theorem `thm:pureI`: `thm_pureI`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2610_34820

section PureIAlgebra

private lemma pureI_bracket_J_aux {L : Type*} [LieRing L] [LieAlgebra ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hI : IsPureTypeI L J) (x y : L) :
    ⁅J x, J y⁆ - ⁅x, y⁆ = 0 ∧ ⁅J x, y⁆ + ⁅x, J y⁆ = 0 := by
  have hN : ⁅J x, J y⁆ - ⁅x, y⁆ = J (⁅J x, y⁆ + ⁅x, J y⁆) := by
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun hJ.2 x) y
    rw [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hJ.1,
      LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply, LieAlgebra.lieBracket_apply,
      LieAlgebra.lieBracket_apply, LinearMap.zero_apply, LinearMap.zero_apply] at h1
    have h2 : (⁅J x, J y⁆ - ⁅x, y⁆) - J (⁅J x, y⁆ + ⁅x, J y⁆) = 0 := by
      rw [map_add, ← h1]; abel
    exact sub_eq_zero.mp h2
  have hmemL : ⁅J x, J y⁆ - ⁅x, y⁆ ∈ fsDeriv L :=
    (fsDeriv L).sub_mem (lie_mem_fsDeriv (J x) (J y)) (lie_mem_fsDeriv x y)
  have hmemR : ⁅J x, J y⁆ - ⁅x, y⁆ ∈ (fsDeriv L).map J := by
    rw [hN]
    exact Submodule.mem_map_of_mem ((fsDeriv L).add_mem (lie_mem_fsDeriv (J x) y)
      (lie_mem_fsDeriv x (J y)))
  have hzero : ⁅J x, J y⁆ - ⁅x, y⁆ = 0 := by
    rw [isPureTypeI_def, fsH_def] at hI
    have hmemH : ⁅J x, J y⁆ - ⁅x, y⁆ ∈ fsDeriv L ⊓ (fsDeriv L).map J := ⟨hmemL, hmemR⟩
    rwa [hI, Submodule.mem_bot] at hmemH
  have hJzero : J (⁅J x, y⁆ + ⁅x, J y⁆) = 0 := by rw [← hN, hzero]
  have hsum0 : ⁅J x, y⁆ + ⁅x, J y⁆ = 0 := by
    have hJ2 := congrArg J hJzero
    rw [hJ.apply_apply, map_zero, neg_eq_zero] at hJ2
    exact hJ2
  exact ⟨hzero, hsum0⟩

/-- Under pure type I (`𝔤' ∩ J𝔤' = 0`), `[Jx, Jy] = [x, y]` for all `x, y : L` (Eq. (12)). -/
theorem pureI_bracket_J_J {L : Type*} [LieRing L] [LieAlgebra ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hI : IsPureTypeI L J) (x y : L) :
    ⁅J x, J y⁆ = ⁅x, y⁆ :=
  sub_eq_zero.mp (pureI_bracket_J_aux hJ hI x y).1

/-- Under pure type I (`𝔤' ∩ J𝔤' = 0`), `[Jx, y] = -[x, Jy]` for all `x, y : L` (Eq. (12)). -/
theorem pureI_bracket_J_left {L : Type*} [LieRing L] [LieAlgebra ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hI : IsPureTypeI L J) (x y : L) :
    ⁅J x, y⁆ = -⁅x, J y⁆ :=
  eq_neg_of_add_eq_zero_left (pureI_bracket_J_aux hJ hI x y).2

/-- Under pure type I, `J` is an abelian complex structure: `[Z, W] = 0` on `𝔤^{1,0}`. -/
theorem pureI_oneZero_bracket_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hI : IsPureTypeI L J) (Z W : oneZeroSpace hJ) :
    ⁅Z, W⁆ = 0 := by
  apply Subtype.ext
  change ⁅(Z : ℂ ⊗[ℝ] L), (W : ℂ ⊗[ℝ] L)⁆ = 0
  rw [← oneZeroVec_realPart hJ Z, ← oneZeroVec_realPart hJ W, coe_oneZeroVec, coe_oneZeroVec]
  simp only [sub_lie, lie_sub, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
    Complex.I_mul_I, TensorProduct.neg_tmul, pureI_bracket_J_J hJ hI,
    pureI_bracket_J_left hJ hI, TensorProduct.tmul_neg]
  abel

/-- Under pure type I, all holomorphic structure constants `C_{ij}^k` vanish. -/
theorem pureI_structC_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} (h : IsHermitianLieAlgebra J g)
    (hI : IsPureTypeI L J) {ι : Type*} (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex))
    (i j k : ι) :
    structC h e i j k = 0 := by
  rw [structC_def, pureI_oneZero_bracket_eq_zero h.isComplex hI, map_zero, Finsupp.zero_apply]

/-- The bilinear product `x ∘ y = [Jx, y]` on `fsDeriv L` (Eq. (11)). -/
def pureIMul {L : Type*} [LieRing L] [LieAlgebra ℝ L] (J : Module.End ℝ L) :
    fsDeriv L →ₗ[ℝ] fsDeriv L →ₗ[ℝ] fsDeriv L where
  toFun x :=
    { toFun := fun y ↦ ⟨⁅J x.1, y.1⁆, lie_mem_fsDeriv (J x.1) y.1⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (lie_add (J x.1) y₁.1 y₂.1)
      map_smul' := fun r y ↦ Subtype.ext (lie_smul r (J x.1) y.1) }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ Subtype.ext (by
    change ⁅J (x₁.1 + x₂.1), y.1⁆ = ⁅J x₁.1, y.1⁆ + ⁅J x₂.1, y.1⁆
    rw [map_add, add_lie])
  map_smul' r x := LinearMap.ext fun y ↦ Subtype.ext (by
    change ⁅J (r • x.1), y.1⁆ = r • ⁅J x.1, y.1⁆
    rw [map_smul, smul_lie])

@[simp]
theorem pureIMul_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (J : Module.End ℝ L) (x y : fsDeriv L) :
    (pureIMul J x y : L) = ⁅J x.1, y.1⁆ := by rfl

theorem pureIMul_comm {L : Type*} [LieRing L] [LieAlgebra ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hI : IsPureTypeI L J) (x y : fsDeriv L) :
    pureIMul J x y = pureIMul J y x := by
  apply Subtype.ext
  rw [pureIMul_apply, pureIMul_apply, pureI_bracket_J_left hJ hI, ← lie_skew, neg_neg]

theorem pureIMul_assoc {L : Type*} [LieRing L] [LieAlgebra ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) (x y z : fsDeriv L) :
    pureIMul J (pureIMul J x y) z = pureIMul J x (pureIMul J y z) := by
  have hcomm_left : ∀ a b c : fsDeriv L,
      pureIMul J a (pureIMul J b c) = pureIMul J b (pureIMul J a c) := fun a b c ↦ by
    apply Subtype.ext
    rw [pureIMul_apply, pureIMul_apply, pureIMul_apply, pureIMul_apply]
    have hjac : ⁅J a.1, ⁅J b.1, c.1⁆⁆ - ⁅J b.1, ⁅J a.1, c.1⁆⁆ = ⁅⁅J a.1, J b.1⁆, c.1⁆ := by
      rw [leibniz_lie]; abel
    have h0 : ⁅⁅J a.1, J b.1⁆, c.1⁆ = 0 := by
      rw [pureI_bracket_J_J hJ hI a.1 b.1, fsDeriv_bracket_eq_zero htwo a.2 b.2, zero_lie]
    exact sub_eq_zero.mp (hjac.trans h0)
  calc pureIMul J (pureIMul J x y) z
      = pureIMul J z (pureIMul J x y) := pureIMul_comm hJ hI _ z
    _ = pureIMul J x (pureIMul J z y) := hcomm_left z x y
    _ = pureIMul J x (pureIMul J y z) := by rw [pureIMul_comm hJ hI z y]

/-- Powers `A^n` of `(fsDeriv L, pureIMul J)`, with `A^0 = A^1 = ⊤` and `A^{n+2} = A ∘ A^{n+1}`. -/
noncomputable def pureIPow {L : Type*} [LieRing L] [LieAlgebra ℝ L] (J : Module.End ℝ L) :
    ℕ → Submodule ℝ (fsDeriv L)
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => Submodule.span ℝ
      {z : fsDeriv L | ∃ x : fsDeriv L, ∃ y ∈ pureIPow J (n + 1), z = pureIMul J x y}

@[simp]
theorem pureIPow_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L] (J : Module.End ℝ L) :
    pureIPow J 0 = ⊤ := by rfl

@[simp]
theorem pureIPow_one {L : Type*} [LieRing L] [LieAlgebra ℝ L] (J : Module.End ℝ L) :
    pureIPow J 1 = ⊤ := by rfl

theorem pureIPow_succ_succ {L : Type*} [LieRing L] [LieAlgebra ℝ L] (J : Module.End ℝ L)
    (n : ℕ) :
    pureIPow J (n + 2) = Submodule.span ℝ
      {z : fsDeriv L | ∃ x : fsDeriv L, ∃ y ∈ pureIPow J (n + 1), z = pureIMul J x y} := by rfl

theorem pureIPow_two {L : Type*} [LieRing L] [LieAlgebra ℝ L] (J : Module.End ℝ L) :
    pureIPow J 2 = Submodule.span ℝ
      {z : fsDeriv L | ∃ x y : fsDeriv L, z = pureIMul J x y} := by
  rw [pureIPow_succ_succ, pureIPow_one]
  congr 1; ext z; simp

theorem pureIPow_succ_of_pos {L : Type*} [LieRing L] [LieAlgebra ℝ L] (J : Module.End ℝ L)
    {n : ℕ} (hn : 1 ≤ n) :
    pureIPow J (n + 1) = Submodule.span ℝ
      {z : fsDeriv L | ∃ x : fsDeriv L, ∃ y ∈ pureIPow J n, z = pureIMul J x y} := by
  cases n with | zero => omega | succ k => exact pureIPow_succ_succ J k

theorem pureIMul_mem_pureIPow {L : Type*} [LieRing L] [LieAlgebra ℝ L] (J : Module.End ℝ L)
    {n : ℕ} (hn : 1 ≤ n) {x y : fsDeriv L} (hy : y ∈ pureIPow J n) :
    pureIMul J x y ∈ pureIPow J (n + 1) := by
  rw [pureIPow_succ_of_pos J hn]
  exact Submodule.subset_span ⟨x, y, hy, rfl⟩

theorem pureIPow_antitone {L : Type*} [LieRing L] [LieAlgebra ℝ L] (J : Module.End ℝ L)
    {m n : ℕ} (hmn : m ≤ n) : pureIPow J n ≤ pureIPow J m := by
  have hstep : ∀ k : ℕ, pureIPow J (k + 1) ≤ pureIPow J k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pureIPow_succ_of_pos J (Nat.succ_pos k), Submodule.span_le]
      rintro z ⟨x, y, hy, rfl⟩
      cases k with
      | zero => simp
      | succ k' => exact pureIMul_mem_pureIPow J (Nat.succ_pos k') (ih hy)
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (hstep _).trans ih

@[ext]
private structure PureIAlg {L : Type*} [LieRing L] [LieAlgebra ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) where
  val : fsDeriv L

@[instance_reducible]
private def PureIAlg.instACG {L : Type*} [LieRing L] [LieAlgebra ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) :
    AddCommGroup (PureIAlg hJ htwo hI) :=
  let : Zero (PureIAlg hJ htwo hI) := ⟨⟨0⟩⟩
  let : Add (PureIAlg hJ htwo hI) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
  let : Neg (PureIAlg hJ htwo hI) := ⟨fun a ↦ ⟨-a.val⟩⟩
  let : Sub (PureIAlg hJ htwo hI) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
  let : SMul ℕ (PureIAlg hJ htwo hI) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
  let : SMul ℤ (PureIAlg hJ htwo hI) := ⟨fun z a ↦ ⟨z • a.val⟩⟩
  (by rintro ⟨_⟩ ⟨_⟩ rfl; rfl :
      Function.Injective (PureIAlg.val : PureIAlg hJ htwo hI → fsDeriv L)).addCommGroup
    PureIAlg.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instNonUnitalCommRingPureIAlg {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) :
    NonUnitalCommRing (PureIAlg hJ htwo hI) :=
  let := PureIAlg.instACG hJ htwo hI
  { toAddCommGroup := PureIAlg.instACG hJ htwo hI
    mul := fun a b ↦ ⟨pureIMul J a.val b.val⟩
    left_distrib := fun a b c ↦ PureIAlg.ext ((pureIMul J a.val).map_add b.val c.val)
    right_distrib := fun a b c ↦ PureIAlg.ext (by
      change pureIMul J (a.val + b.val) c.val = pureIMul J a.val c.val + pureIMul J b.val c.val
      rw [map_add, LinearMap.add_apply])
    zero_mul := fun a ↦ PureIAlg.ext (by
      change pureIMul J 0 a.val = 0; rw [map_zero, LinearMap.zero_apply])
    mul_zero := fun a ↦ PureIAlg.ext (by change pureIMul J a.val 0 = 0; rw [map_zero])
    mul_assoc := fun a b c ↦ PureIAlg.ext (pureIMul_assoc hJ htwo hI a.val b.val c.val)
    mul_comm := fun a b ↦ PureIAlg.ext (pureIMul_comm hJ hI a.val b.val) }

private instance instModulePureIAlg {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) :
    Module ℝ (PureIAlg hJ htwo hI) where
  smul r a := ⟨r • a.val⟩
  one_smul _ := PureIAlg.ext (one_smul ℝ _)
  mul_smul _ _ _ := PureIAlg.ext (mul_smul _ _ _)
  smul_zero _ := PureIAlg.ext (smul_zero _)
  smul_add _ _ _ := PureIAlg.ext (smul_add _ _ _)
  add_smul _ _ _ := PureIAlg.ext (add_smul _ _ _)
  zero_smul _ := PureIAlg.ext (zero_smul ℝ _)

private instance instIsScalarTowerPureIAlg {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) :
    IsScalarTower ℝ (PureIAlg hJ htwo hI) (PureIAlg hJ htwo hI) where
  smul_assoc r a b := PureIAlg.ext (by
    change pureIMul J (r • a.val) b.val = r • pureIMul J a.val b.val
    rw [map_smul, LinearMap.smul_apply])

private instance instSMulCommClassPureIAlg {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) :
    SMulCommClass ℝ (PureIAlg hJ htwo hI) (PureIAlg hJ htwo hI) where
  smul_comm r a b := PureIAlg.ext (by
    change r • pureIMul J a.val b.val = pureIMul J a.val (r • b.val)
    rw [map_smul])

private def pureIAlgEquiv {L : Type*} [LieRing L] [LieAlgebra ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) :
    fsDeriv L ≃ₗ[ℝ] PureIAlg hJ htwo hI where
  toFun x := ⟨x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl

private lemma pureIAlgEquiv_map_algPow {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) (n : ℕ) :
    (algPow (PureIAlg hJ htwo hI) n).map (pureIAlgEquiv hJ htwo hI).symm.toLinearMap =
      pureIPow J n := by
  let e := pureIAlgEquiv hJ htwo hI
  induction n with
  | zero =>
    rw [algPow_zero, pureIPow_zero, Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]
  | succ k ih =>
    cases k with
    | zero =>
      rw [algPow_one, pureIPow_one, Submodule.map_top,
        LinearMap.range_eq_top.mpr e.symm.surjective]
    | succ m =>
      rw [algPow_succ_of_pos _ (Nat.succ_pos m), pureIPow_succ_succ, Submodule.map_span]
      congr 1; ext z; constructor
      · rintro ⟨w, ⟨x, y, hy, rfl⟩, rfl⟩
        refine ⟨x.val, y.val, ?_, rfl⟩
        rw [← ih]
        exact ⟨y, hy, rfl⟩
      · rintro ⟨x, y, hy, rfl⟩
        rw [← ih] at hy
        rcases hy with ⟨y', hy', rfl⟩
        exact ⟨⟨x⟩ * y', ⟨⟨x⟩, y', hy', rfl⟩, rfl⟩

/-- Proposition `prop:pureI-algebra`: for a unimodular two-step solvable Lie algebra of pure
type I, `(𝔤', ∘)` is a nilpotent commutative associative algebra. -/
theorem prop_pureI_algebra {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J) :
    (∀ x y : fsDeriv L, pureIMul J x y = pureIMul J y x) ∧
      (∀ x y z : fsDeriv L, pureIMul J (pureIMul J x y) z = pureIMul J x (pureIMul J y z)) ∧
      (∃ N : ℕ, 1 ≤ N ∧ pureIPow J N = ⊥) := by
  refine ⟨pureIMul_comm hJ hI, pureIMul_assoc hJ htwo hI, ?_⟩
  let e := pureIAlgEquiv hJ htwo hI
  have : FiniteDimensional ℝ (PureIAlg hJ htwo hI) := Module.Finite.equiv e
  have htr_mul : ∀ x : fsDeriv L, LinearMap.trace ℝ (fsDeriv L) (pureIMul J x) = 0 := fun x ↦ by
    let f : L →ₗ[ℝ] L := LieAlgebra.ad ℝ L (J x.1)
    have hf : ∀ y : L, f y ∈ fsDeriv L := fun y ↦ lie_mem_fsDeriv (J x.1) y
    have hrest : f.restrict (fun y _ ↦ hf y) = pureIMul J x :=
      LinearMap.ext fun y ↦ Subtype.ext rfl
    have htr_eq := LinearMap.trace_restrict_eq_of_forall_mem (fsDeriv L) f hf
    rw [hrest] at htr_eq
    exact htr_eq.trans (LieAlgebra.trace_ad_eq_zero ℝ L (J x.1))
  have htr : ∀ a : PureIAlg hJ htwo hI,
      LinearMap.trace ℝ (PureIAlg hJ htwo hI) (LinearMap.mulLeft ℝ a) = 0 := fun a ↦ by
    have hconj : e.conj (pureIMul J a.val) = LinearMap.mulLeft ℝ a := by
      ext b; rfl
    rw [← hconj, LinearMap.trace_conj', htr_mul a.val]
  obtain ⟨N, hN, hbot⟩ := lem_algebra_nilpotent_of_trace_eq_zero htr
  refine ⟨N, hN, ?_⟩
  rw [← pureIAlgEquiv_map_algPow hJ htwo hI N, hbot, Submodule.map_bot]

end PureIAlgebra

section PureIMainTheorem

private lemma fsDeriv_eq_bot_iff_isLieAbelian {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    fsDeriv L = ⊥ ↔ IsLieAbelian L := by
  constructor
  · intro hbot
    refine ⟨fun x y ↦ ?_⟩
    have hmem : ⁅x, y⁆ ∈ fsDeriv L := lie_mem_fsDeriv x y
    rwa [hbot, Submodule.mem_bot] at hmem
  · intro hab
    rw [eq_bot_iff]
    intro z hz
    change z ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) at hz
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hz
    rw [Submodule.mem_bot]
    induction hz using Submodule.span_induction with
    | mem _ h => rcases h with ⟨x, y, rfl⟩; exact trivial_lie_zero L L x y
    | zero => rfl
    | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
    | smul _ _ _ h1 => rw [h1, smul_zero]

private lemma pureIPow_eq_top_of_two {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (J : Module.End ℝ L) (h2 : pureIPow J 2 = ⊤) :
    ∀ n : ℕ, 1 ≤ n → pureIPow J n = ⊤ := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact pureIPow_one J
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [pureIPow_succ_of_pos J hk1, ih hk1]
      simpa [pureIPow_two] using h2

private lemma pureIPow_two_eq_top_of_fsW_central {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J)
    (hWcent : ∀ w ∈ fsW J g, ∀ y : L, ⁅w, y⁆ = 0) :
    pureIPow J 2 = ⊤ := by
  have hS_sup_W : (fsDeriv L ⊔ (fsDeriv L).map J) ⊔ fsW J g = ⊤ := by
    rw [fsDeriv_sup_map_J_eq h]
    exact fsH_sup_fsV_sup_J_sup_fsW_eq_top h
  have hgen : ∀ x y : L,
      (⟨⁅x, y⁆, lie_mem_fsDeriv x y⟩ : fsDeriv L) ∈ pureIPow J 2 := by
    intro x y
    have hx : x ∈ (fsDeriv L ⊔ (fsDeriv L).map J) ⊔ fsW J g := by rw [hS_sup_W]; trivial
    have hy : y ∈ (fsDeriv L ⊔ (fsDeriv L).map J) ⊔ fsW J g := by rw [hS_sup_W]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨s₁, hs₁, w₁, hw₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨s₂, hs₂, w₂, hw₂, rfl⟩
    rcases Submodule.mem_sup.mp hs₁ with ⟨a₁, ha₁, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
    rcases Submodule.mem_sup.mp hs₂ with ⟨a₂, ha₂, _, ⟨b₂, hb₂, rfl⟩, rfl⟩
    have hw₁' : ⁅w₁, a₂ + J b₂ + w₂⁆ = 0 := hWcent w₁ hw₁ _
    have hw₂' : ⁅a₁ + J b₁, w₂⁆ = 0 := by
      rw [← lie_skew, hWcent w₂ hw₂ _, neg_zero]
    have hbr : ⁅a₁ + J b₁ + w₁, a₂ + J b₂ + w₂⁆ = ⁅J b₁, a₂⁆ - ⁅J b₂, a₁⁆ := by
      rw [add_lie, hw₁', add_zero, lie_add, hw₂', add_zero, add_lie, lie_add, lie_add,
        fsDeriv_bracket_eq_zero htwo ha₁ ha₂, pureI_bracket_J_J h.isComplex hI b₁ b₂,
        fsDeriv_bracket_eq_zero htwo hb₁ hb₂, zero_add, add_zero,
        ← lie_skew (J b₂) a₁, sub_eq_add_neg, neg_neg, add_comm]
    have hsub : (⟨⁅a₁ + J b₁ + w₁, a₂ + J b₂ + w₂⁆, lie_mem_fsDeriv _ _⟩ : fsDeriv L) =
        pureIMul J ⟨b₁, hb₁⟩ ⟨a₂, ha₂⟩ - pureIMul J ⟨b₂, hb₂⟩ ⟨a₁, ha₁⟩ :=
      Subtype.ext hbr
    rw [hsub]
    exact (pureIPow J 2).sub_mem (pureIMul_mem_pureIPow J le_rfl trivial)
      (pureIMul_mem_pureIPow J le_rfl trivial)
  have hall : ∀ z : L, ∀ hz : z ∈ LieAlgebra.derivedSeries ℝ L 1,
      (⟨z, hz⟩ : fsDeriv L) ∈ pureIPow J 2 := by
    intro z hz
    have hz' : z ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) := hz
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hz'
    induction hz' using Submodule.span_induction with
    | mem _ hxy => rcases hxy with ⟨x, y, rfl⟩; exact hgen x y
    | zero => exact (pureIPow J 2).zero_mem
    | add u v hu hv ihu ihv =>
      have hu' : u ∈ LieAlgebra.derivedSeries ℝ L 1 := by
        change u ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L)
        rwa [LieAlgebra.coe_derivedSeries_one_eq]
      have hv' : v ∈ LieAlgebra.derivedSeries ℝ L 1 := by
        change v ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L)
        rwa [LieAlgebra.coe_derivedSeries_one_eq]
      exact (pureIPow J 2).add_mem (ihu hu') (ihv hv')
    | smul r u hu ihu =>
      have hu' : u ∈ LieAlgebra.derivedSeries ℝ L 1 := by
        change u ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L)
        rwa [LieAlgebra.coe_derivedSeries_one_eq]
      exact (pureIPow J 2).smul_mem r (ihu hu')
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ _
  exact hall z hz

private lemma not_nilpotent_of_fsW_central {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L) (hI : IsPureTypeI L J)
    (hnonab : ¬ IsLieAbelian L) (hWcent : ∀ w ∈ fsW J g, ∀ y : L, ⁅w, y⁆ = 0)
    (hnil : ∃ N : ℕ, 1 ≤ N ∧ pureIPow J N = ⊥) : False := by
  have h2 := pureIPow_two_eq_top_of_fsW_central h htwo hI hWcent
  obtain ⟨N, hN, hbot⟩ := hnil
  have htop : pureIPow J N = ⊤ := pureIPow_eq_top_of_two J h2 N hN
  have htb : (⊤ : Submodule ℝ (fsDeriv L)) = ⊥ := htop.symm.trans hbot
  have hne : fsDeriv L ≠ ⊥ := mt fsDeriv_eq_bot_iff_isLieAbelian.mp hnonab
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hmem : (⟨z, hz⟩ : fsDeriv L) ∈ (⊥ : Submodule ℝ (fsDeriv L)) := by
    rw [← htb]; trivial
  rw [Submodule.mem_bot] at hmem
  exact hz0 (congrArg Subtype.val hmem)

private lemma fsDeriv_sup_map_J_invariant {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    ∀ x ∈ fsDeriv L ⊔ (fsDeriv L).map J, J x ∈ fsDeriv L ⊔ (fsDeriv L).map J := by
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
  rw [map_add, hJ.apply_apply]
  exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨a, ha, rfl⟩)
    (Submodule.mem_sup_left ((fsDeriv L).neg_mem hb))

@[instance_reducible]
private noncomputable def oneZeroCore {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} (h : IsHermitianLieAlgebra J g) :
    InnerProductSpace.Core ℂ (oneZeroSpace h.isComplex) where
  inner X Y := hermitianMetric h.isComplex g Y X
  conj_inner_symm X Y := by
    rw [starRingEnd_apply]; exact (hermitianMetric_conj_symm h.isSymm X Y).symm
  re_inner_nonneg := normSqOneZero_nonneg h
  add_left X Y Z := hermitianMetric_add_right Z X Y
  smul_left X Y c := by rw [starRingEnd_apply]; exact hermitianMetric_smul_right c Y X
  definite X hX := (normSqOneZero_eq_zero_iff h).mp (by
    rw [← Complex.ofReal_eq_zero, coe_normSqOneZero_eq_hermitianMetric h.isSymm X]; exact hX)

private lemma hermitianMetric_sum_left {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    {g : LinearMap.BilinForm ℝ L} {κ : Type*} (s : Finset κ)
    (u : κ → oneZeroSpace hJ) (W : oneZeroSpace hJ) :
    hermitianMetric hJ g (∑ i ∈ s, u i) W = ∑ i ∈ s, hermitianMetric hJ g (u i) W := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

private lemma hermitianMetric_orthogonal_sup_fsW {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} (h : IsHermitianLieAlgebra J g)
    {Z W : oneZeroSpace h.isComplex}
    (hZ : Z ∈ oneZeroSub h.isComplex (fsDeriv L ⊔ (fsDeriv L).map J)
      (fsDeriv_sup_map_J_invariant h.isComplex))
    (hW : W ∈ oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)) :
    hermitianMetric h.isComplex g Z W = 0 := by
  rw [mem_oneZeroSub_iff] at hZ hW
  rw [← oneZeroVec_realPart h.isComplex Z, ← oneZeroVec_realPart h.isComplex W,
    hermitianMetric_oneZeroVec h]
  have h1 : g (TauCeti.realPart L Z.1) (TauCeti.realPart L W.1) = 0 :=
    (mem_fsW.mp hW) _ hZ
  have h2 : g (TauCeti.realPart L Z.1) (J (TauCeti.realPart L W.1)) = 0 :=
    (mem_fsW.mp (fsW_J_mem h _ hW)) _ hZ
  rw [h1, h2]
  simp

private lemma projOneZero_bracket_mem_sup {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (u v : ℂ ⊗[ℝ] L) :
    projOneZero hJ ⁅u, v⁆ ∈ oneZeroSub hJ (fsDeriv L ⊔ (fsDeriv L).map J)
      (fsDeriv_sup_map_J_invariant hJ) := by
  have hbr : ⁅u, v⁆ ∈ complexSub (fsDeriv L) := bracket_mem_complexSub_fsDeriv u v
  rw [mem_complexSub_iff] at hbr
  obtain ⟨x, y, hxy⟩ := TauCeti.exists_one_tmul_add_I_tmul ⁅u, v⁆
  have hx : x ∈ fsDeriv L := by
    have hre := hbr.1
    rw [hxy, map_add, TauCeti.realPart_tmul, TauCeti.realPart_tmul] at hre
    simpa using hre
  have hy : y ∈ fsDeriv L := by
    have him := hbr.2
    rw [hxy, map_add, TauCeti.imaginaryPart_tmul, TauCeti.imaginaryPart_tmul] at him
    simpa using him
  rw [mem_oneZeroSub_iff, projOneZero_apply_coe, hxy, LinearMap.map_add,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  have hcalc : (2⁻¹ : ℂ) • (((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) -
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] J x + Complex.I ⊗ₜ[ℝ] J y)) =
      (2⁻¹ : ℂ) ⊗ₜ[ℝ] (x + J y) + ((2⁻¹ : ℂ) * Complex.I) ⊗ₜ[ℝ] (y - J x) := by
    have hsm : ∀ (c : ℂ) (w : L), c ⊗ₜ[ℝ] w = c • ((1 : ℂ) ⊗ₜ[ℝ] w) := fun c w ↦ by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm Complex.I y, hsm Complex.I (J y), smul_add, ← smul_assoc, smul_eq_mul, Complex.I_mul_I,
      neg_one_smul, TensorProduct.tmul_add, TensorProduct.tmul_sub, hsm 2⁻¹ x, hsm 2⁻¹ (J y),
      hsm (2⁻¹ * Complex.I) y, hsm (2⁻¹ * Complex.I) (J x), mul_smul]
    module
  rw [hcalc, map_add, TauCeti.realPart_tmul, TauCeti.realPart_tmul]
  have hre1 : (2⁻¹ : ℂ).re = (2⁻¹ : ℝ) := by norm_num
  have hre2 : ((2⁻¹ : ℂ) * Complex.I).re = 0 := by norm_num
  rw [hre1, hre2, zero_smul, add_zero]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.mem_sup_left hx)
    (Submodule.mem_sup_right ⟨y, hy, rfl⟩))

private lemma inter_complexSub_fsDeriv_zeroOneSpace_eq_bot {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hI : IsPureTypeI L J) {u : ℂ ⊗[ℝ] L}
    (huD : u ∈ complexSub (fsDeriv L)) (hu01 : u ∈ zeroOneSpace hJ) :
    u = 0 := by
  let Z : oneZeroSpace hJ := ⟨TauCeti.tmulConj L u, (tmulConj_mem_oneZeroSpace_iff hJ).mpr hu01⟩
  have hZD : (Z : ℂ ⊗[ℝ] L) ∈ complexSub (fsDeriv L) := tmulConj_mem_complexSub huD
  have hZH : Z ∈ oneZeroSub hJ (fsH J) (fsH_J_mem hJ) :=
    mem_oneZeroSub_fsH_of_mem_complexSub_fsDeriv hZD
  rw [mem_oneZeroSub_iff, (isPureTypeI_def J).mp hI, Submodule.mem_bot] at hZH
  have hZ0 : Z = 0 := by
    rw [← oneZeroVec_realPart hJ Z, hZH, map_zero]
  have hc0 : TauCeti.tmulConj L u = 0 := congrArg Subtype.val hZ0
  simpa [TauCeti.tmulConj_tmulConj] using congrArg (TauCeti.tmulConj L) hc0

private lemma exists_orthonormal_oneZeroSub {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (S : Submodule ℝ L) (hSJ : ∀ x ∈ S, J x ∈ S) :
    let sub := oneZeroSub h.isComplex S hSJ
    ∃ b : Fin (Module.finrank ℂ sub) → sub,
      (Submodule.span ℂ (Set.range fun i ↦ (b i : oneZeroSpace h.isComplex)) = sub) ∧
      (∀ i j, hermitianMetric h.isComplex g (b i : oneZeroSpace h.isComplex) (b j) =
        if i = j then 1 else 0) := by
  classical
  have : FiniteDimensional ℂ (oneZeroSpace h.isComplex) :=
    (inferInstance : FiniteDimensional ℂ (oneZeroSpace h.isComplex).toSubmodule)
  let : NormedAddCommGroup (oneZeroSpace h.isComplex) := (oneZeroCore h).toNormedAddCommGroup
  let : InnerProductSpace ℂ (oneZeroSpace h.isComplex) :=
    InnerProductSpace.ofCore (oneZeroCore h).toCore
  let sub := oneZeroSub h.isComplex S hSJ
  have : FiniteDimensional ℂ sub := FiniteDimensional.finiteDimensional_submodule sub
  let ob : OrthonormalBasis (Fin (Module.finrank ℂ sub)) ℂ sub := stdOrthonormalBasis ℂ sub
  refine ⟨ob, ?_, fun i j ↦ ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro Z ⟨i, rfl⟩; exact (ob i).2
    · intro Z hZ
      have hrepr : Z = ∑ i, (ob.toBasis.repr ⟨Z, hZ⟩ i) • (ob i : oneZeroSpace h.isComplex) := by
        have h0 := congrArg Subtype.val (ob.toBasis.sum_repr ⟨Z, hZ⟩)
        simpa using h0.symm
      rw [hrepr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have ho := (orthonormal_iff_ite.mp ob.orthonormal) j i
    rw [Submodule.coe_inner] at ho
    change hermitianMetric h.isComplex g (ob i : oneZeroSpace h.isComplex) (ob j) =
      if j = i then 1 else 0 at ho
    by_cases hij : i = j
    · subst hij; simpa using ho
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte] at ho ⊢
      exact ho

private lemma exists_adapted_unitary_frame {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) :
    ∃ (p m : ℕ) (e : Module.Basis (Fin p ⊕ Fin m) ℂ (oneZeroSpace h.isComplex)),
      metricMat h e = 1 ∧
      (∀ i : Fin p, e (Sum.inl i) ∈ oneZeroSub h.isComplex (fsDeriv L ⊔ (fsDeriv L).map J)
        (fsDeriv_sup_map_J_invariant h.isComplex)) ∧
      (Submodule.span ℂ (Set.range fun a : Fin m ↦ e (Sum.inr a)) =
        oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)) ∧
      2 * m = Module.finrank ℝ (fsW J g) := by
  let S : Submodule ℝ L := fsDeriv L ⊔ (fsDeriv L).map J
  have hSJ : ∀ x ∈ S, J x ∈ S := fsDeriv_sup_map_J_invariant h.isComplex
  let S10 := oneZeroSub h.isComplex S hSJ
  let W10 := oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)
  let p : ℕ := Module.finrank ℂ S10
  let m : ℕ := Module.finrank ℂ W10
  obtain ⟨bS, _, hbS_unit⟩ := exists_orthonormal_oneZeroSub h S hSJ
  obtain ⟨bW, hbW_span, hbW_unit⟩ := exists_orthonormal_oneZeroSub h (fsW J g) (fsW_J_mem h)
  let v : Fin p ⊕ Fin m → oneZeroSpace h.isComplex :=
    Sum.elim (fun i ↦ (bS i).1) (fun a ↦ (bW a).1)
  have hv_met : ∀ idx₁ idx₂ : Fin p ⊕ Fin m,
      hermitianMetric h.isComplex g (v idx₁) (v idx₂) = if idx₁ = idx₂ then 1 else 0 := by
    intro idx₁ idx₂
    rcases idx₁ with i | a <;> rcases idx₂ with j | b
    · simpa [v] using hbS_unit i j
    · simp only [v, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, ↓reduceIte]
      exact hermitianMetric_orthogonal_sup_fsW h (bS i).2 (bW b).2
    · simp only [v, Sum.elim_inr, Sum.elim_inl, Sum.inr_ne_inl, ↓reduceIte]
      rw [hermitianMetric_conj_symm h.isSymm,
        hermitianMetric_orthogonal_sup_fsW h (bS j).2 (bW a).2, star_zero]
    · simpa [v] using hbW_unit a b
  have hv_ind : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congrArg (fun Z ↦ hermitianMetric h.isComplex g Z (v k)) hc
    rw [hermitianMetric_sum_left, hermitianMetric_zero_left] at h0
    simpa [hv_met] using h0
  have hcard : Fintype.card (Fin p ⊕ Fin m) = Module.finrank ℂ (oneZeroSpace h.isComplex) := by
    have h1 : 2 * p = Module.finrank ℝ S := two_mul_finrank_oneZeroSub h.isComplex S hSJ
    have h2 : 2 * m = Module.finrank ℝ (fsW J g) :=
      two_mul_finrank_oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)
    have h3 := finrank_oneZeroSpace h.isComplex
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq S (fsW J g)
    have hsup : S ⊔ fsW J g = ⊤ := by
      dsimp only [S]
      rw [fsDeriv_sup_map_J_eq h]
      exact fsH_sup_fsV_sup_J_sup_fsW_eq_top h
    have hinf : S ⊓ fsW J g = ⊥ := (disjoint_fsDeriv_sup_J_fsW h).eq_bot
    rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at h4
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : Module.Basis (Fin p ⊕ Fin m) ℂ (oneZeroSpace h.isComplex) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_ind hcard
  have he_apply : ∀ k, e k = v k :=
    fun k ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hv_ind hcard) k
  refine ⟨p, m, e, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [metricMat_apply, he_apply i, he_apply j, hv_met i j, Matrix.one_apply]
  · intro i
    rw [he_apply (Sum.inl i)]
    exact (bS i).2
  · have hrange : Set.range (fun a : Fin m ↦ e (Sum.inr a)) =
        Set.range (fun a : Fin m ↦ (bW a : oneZeroSpace h.isComplex)) := by
      congr 1; funext a; exact he_apply (Sum.inr a)
    rw [hrange]
    exact hbW_span
  · exact two_mul_finrank_oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h)

/-- Theorem `thm:pureI`: a nonabelian unimodular two-step solvable Hermitian Lie algebra of pure
type I cannot have constant Chern holomorphic sectional curvature. -/
theorem thm_pureI {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hI : IsPureTypeI L J) (hnonab : ¬ IsLieAbelian L) :
    ¬ HasConstantChernHSC h := by
  classical
  have hnil : ∃ N : ℕ, 1 ≤ N ∧ pureIPow J N = ⊥ :=
    (prop_pureI_algebra h.isComplex htwo hI).2.2
  have hWne : fsW J g ≠ ⊥ := fun hWbot ↦
    not_nilpotent_of_fsW_central h htwo hI hnonab
      (fun w hw y ↦ by rw [hWbot, Submodule.mem_bot] at hw; rw [hw, zero_lie]) hnil
  obtain ⟨p, m, e, he_unit, _, he_Wspan, hm2⟩ := exists_adapted_unitary_frame h
  have hm_pos : 0 < m := by
    have hfin : 0 < Module.finrank ℝ (fsW J g) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hWne)
    omega
  let a₀ : Fin m := ⟨0, hm_pos⟩
  have hC0 : ∀ x y z : Fin p ⊕ Fin m, structC h e x y z = 0 :=
    fun x y z ↦ pureI_structC_eq_zero h hI e x y z
  -- Eq. (13): `D_{aq}^p = 0` for all `p, q` and `a : Fin m` in `W^{1,0}`.
  have hD13 : ∀ (a : Fin m) (q r : Fin p ⊕ Fin m),
      structD h e (Sum.inr a) q r = 0 := by
    intro a q r
    let Z : oneZeroSpace h.isComplex :=
      projOneZero h.isComplex ⁅(e r : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e q : ℂ ⊗[ℝ] L)⁆
    have hZS : Z ∈ oneZeroSub h.isComplex (fsDeriv L ⊔ (fsDeriv L).map J)
        (fsDeriv_sup_map_J_invariant h.isComplex) :=
      projOneZero_bracket_mem_sup h.isComplex _ _
    have hZW : e (Sum.inr a) ∈ oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h) := by
      rw [← he_Wspan]; exact Submodule.subset_span ⟨a, rfl⟩
    have hmet0 : hermitianMetric h.isComplex g Z (e (Sum.inr a)) = 0 :=
      hermitianMetric_orthogonal_sup_fsW h hZS hZW
    have hcoord : hermitianMetric h.isComplex g Z (e (Sum.inr a)) = e.repr Z (Sum.inr a) := by
      conv_lhs => rw [← e.sum_repr Z]
      rw [hermitianMetric_sum_left]
      have hterm : ∀ k : Fin p ⊕ Fin m,
          hermitianMetric h.isComplex g (e.repr Z k • e k) (e (Sum.inr a)) =
            if k = Sum.inr a then e.repr Z k else 0 := fun k ↦ by
        rw [hermitianMetric_smul_left, ← metricMat_apply h e k (Sum.inr a), he_unit,
          Matrix.one_apply]
        split_ifs <;> simp
      simp [hterm]
    have hrep0 : e.repr Z (Sum.inr a) = 0 := hcoord.symm.trans hmet0
    rw [structD_def]; change star (e.repr Z (Sum.inr a)) = 0; rw [hrep0, star_zero]
  by_contra hconst
  obtain ⟨c, hc⟩ := hconst
  have hnormSq_e : ∀ k : Fin p ⊕ Fin m, normSqOneZero h.isComplex g (e k) = 1 := fun k ↦ by
    rw [← Complex.ofReal_inj, coe_normSqOneZero_eq_hermitianMetric h.isSymm,
      ← metricMat_apply h e k k, he_unit, Matrix.one_apply_eq]; rfl
  -- Eq. (14): `c = R_{a \bar a a \bar a} = -∑_r |D_{ra}^a|^2 ≤ 0`.
  have hcurv_diag : ∀ a : Fin m,
      c = -∑ s : Fin p ⊕ Fin m, Complex.normSq (structD h e s (Sum.inr a) (Sum.inr a)) := by
    intro a
    have hhc := hc (e (Sum.inr a)) (e.ne_zero (Sum.inr a))
    rw [chernHSC_def, hnormSq_e, one_pow, div_one] at hhc
    have hR := chernCurv4_unitary h e he_unit (Sum.inr a) (Sum.inr a) (Sum.inr a) (Sum.inr a)
    have hR' : chernCurv4 h (e (Sum.inr a)) (e (Sum.inr a)) (e (Sum.inr a)) (e (Sum.inr a)) =
        -∑ s : Fin p ⊕ Fin m,
          (Complex.normSq (structD h e s (Sum.inr a) (Sum.inr a)) : ℂ) := by
      rw [hR, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [hD13 a, star_zero, mul_zero, sub_zero, zero_sub,
        Complex.star_def, Complex.mul_conj]
    rw [← hhc, hR', Complex.neg_re, Complex.re_sum]
    simp
  have hc_le : c ≤ 0 := by
    rw [hcurv_diag a₀]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun s _ ↦ Complex.normSq_nonneg _)
  rcases lt_or_eq_of_le hc_le with hc_neg | rfl
  · -- Case `c < 0`: take `0 ≠ x` in the last nonzero power of `A`, contradicting `lem_positive`.
    have hex_bot : ∃ N : ℕ, pureIPow J N = ⊥ := ⟨hnil.choose, hnil.choose_spec.2⟩
    let m₀ : ℕ := Nat.find hex_bot
    have hm₀_bot : pureIPow J m₀ = ⊥ := Nat.find_spec hex_bot
    have hne : fsDeriv L ≠ ⊥ := mt fsDeriv_eq_bot_iff_isLieAbelian.mp hnonab
    have htb : (⊤ : Submodule ℝ (fsDeriv L)) ≠ ⊥ := fun htop ↦ by
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hz' : (⟨z, hz⟩ : fsDeriv L) ∈ (⊥ : Submodule ℝ (fsDeriv L)) := by
        rw [← htop]; trivial
      rw [Submodule.mem_bot] at hz'
      exact hz0 (congrArg Subtype.val hz')
    have hm₀_ne0 : m₀ ≠ 0 := fun h0 ↦ htb (by rw [← pureIPow_zero J, ← h0, hm₀_bot])
    have hm₀_ne1 : m₀ ≠ 1 := fun h1 ↦ htb (by rw [← pureIPow_one J, ← h1, hm₀_bot])
    have hm₀_ge2 : 2 ≤ m₀ := by omega
    let n : ℕ := m₀ - 1
    have hn_pos : 1 ≤ n := by omega
    have hn_lt : n < m₀ := by omega
    have hn_ne : pureIPow J n ≠ ⊥ := Nat.find_min hex_bot hn_lt
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn_ne
    have hx_val_ne : x.1 ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
    have hmul_mem : pureIMul J x x ∈ pureIPow J m₀ := by
      rw [show m₀ = n + 1 by omega]
      exact pureIMul_mem_pureIPow J hn_pos hx_mem
    rw [hm₀_bot, Submodule.mem_bot] at hmul_mem
    have hcom : ⁅x.1, J x.1⁆ = 0 := by
      rw [← lie_skew, ← pureIMul_apply J x x, hmul_mem, ZeroMemClass.coe_zero, neg_zero]
    have hpos := lem_positive h hx_val_ne hcom
    have hZ_ne : oneZeroVec h.isComplex x.1 ≠ 0 := fun h0 ↦
      hx_val_ne ((oneZeroVec_bijective h.isComplex).1 (h0.trans (map_zero _).symm))
    have hhc := hc (oneZeroVec h.isComplex x.1) hZ_ne
    linarith
  · -- Case `c = 0`: derive Eqs. (15)–(18) to show `W` is central, contradicting nilpotence.
    -- Eq. (15): `D_{ra}^a = 0` for all `r, a`.
    have hD15 : ∀ (r : Fin p ⊕ Fin m) (a : Fin m),
        structD h e r (Sum.inr a) (Sum.inr a) = 0 := by
      intro r a
      have hsum := hcurv_diag a
      have hsum0 : ∑ s : Fin p ⊕ Fin m,
          Complex.normSq (structD h e s (Sum.inr a) (Sum.inr a)) = 0 := by linarith
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        Complex.normSq_nonneg _).mp hsum0 r (Finset.mem_univ r)
      exact Complex.normSq_eq_zero.mp hr0
    -- Eq. (16): `∑_{r, j} D_{rj}^l \overline{D_{jr}^i} = 0`.
    have hunim : ∀ r : Fin p ⊕ Fin m, ∑ j : Fin p ⊕ Fin m, structD h e j r j = 0 := by
      intro r
      have hu := (isUnimodular_iff_sum_structC_add_structD h e).mp inferInstance r
      simpa [hC0] using hu
    have hD16 : ∀ i l : Fin p ⊕ Fin m,
        ∑ r : Fin p ⊕ Fin m, ∑ j : Fin p ⊕ Fin m,
          structD h e r j l * star (structD h e j r i) = 0 := by
      intro i l
      have hsum_j : ∑ j : Fin p ⊕ Fin m, ∑ r : Fin p ⊕ Fin m,
          (-(structD h e r i l * star (structD h e j r j)) +
            structD h e r j l * star (structD h e j r i)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hj := jacobi_eq7_repaired h e i j j l
          simpa [hC0, sub_eq_add_neg, add_assoc] using hj
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_j
      have hfirst : (∑ j : Fin p ⊕ Fin m, ∑ r : Fin p ⊕ Fin m,
          structD h e r i l * star (structD h e j r j)) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun r _ ↦ by
          rw [← Finset.mul_sum, ← star_sum, hunim r, star_zero, mul_zero]
      rw [hfirst, neg_zero, zero_add] at hsum_j
      rwa [Finset.sum_comm] at hsum_j
    -- Eq. (17): `∑_{r, k} D_{rk}^a \overline{D_{kr}^a} = 0`.
    have hD17 : ∀ a : Fin m, ∑ k : Fin p ⊕ Fin m, ∑ r : Fin p ⊕ Fin m,
        structD h e r k (Sum.inr a) * star (structD h e k r (Sum.inr a)) = 0 := fun a ↦ by
      rw [Finset.sum_comm]
      exact hD16 (Sum.inr a) (Sum.inr a)
    -- Eq. (18): expand `4 * symmChernCurv4 h (e (Sum.inr a)) (e (Sum.inr a)) (e k) (e k) = 0`.
    have hD18 : ∀ (a : Fin m) (k : Fin p ⊕ Fin m),
        ∑ r : Fin p ⊕ Fin m,
          (structD h e k (Sum.inr a) r * star (structD h e k (Sum.inr a) r) -
            structD h e r (Sum.inr a) k * star (structD h e r (Sum.inr a) k) -
            structD h e r k (Sum.inr a) * star (structD h e r k (Sum.inr a)) -
            structD h e r k (Sum.inr a) * star (structD h e k r (Sum.inr a)) -
            star (structD h e r k (Sum.inr a)) * structD h e k r (Sum.inr a)) = 0 := by
      intro a k
      have hpol := (hasConstChernHSC_iff_symmChernCurv4 h 0).mp hc
        (e (Sum.inr a)) (e (Sum.inr a)) (e k) (e k)
      have h4 : (4 : ℂ) * symmChernCurv4 h (e (Sum.inr a)) (e (Sum.inr a)) (e k) (e k) = 0 := by
        rw [hpol]; simp
      rw [symmChernCurv4_def, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul] at h4
      rw [chernCurv4_unitary h e he_unit (Sum.inr a) (Sum.inr a) k k,
        chernCurv4_unitary h e he_unit k (Sum.inr a) (Sum.inr a) k,
        chernCurv4_unitary h e he_unit (Sum.inr a) k k (Sum.inr a),
        chernCurv4_unitary h e he_unit k k (Sum.inr a) (Sum.inr a)] at h4
      simp only [hD13 a, hD15 _ a, zero_mul, mul_zero, star_zero, sub_zero, zero_sub] at h4
      rw [← h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    -- Sum Eq. (18) over `k` to get `D_{rk}^a = 0` for all `a, r, k`.
    have hDrka : ∀ (a : Fin m) (r k : Fin p ⊕ Fin m),
        structD h e r k (Sum.inr a) = 0 := by
      intro a r k
      have hsumk : ∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
          (structD h e k' (Sum.inr a) r' * star (structD h e k' (Sum.inr a) r') -
            structD h e r' (Sum.inr a) k' * star (structD h e r' (Sum.inr a) k') -
            structD h e r' k' (Sum.inr a) * star (structD h e r' k' (Sum.inr a)) -
            structD h e r' k' (Sum.inr a) * star (structD h e k' r' (Sum.inr a)) -
            star (structD h e r' k' (Sum.inr a)) * structD h e k' r' (Sum.inr a)) = 0 :=
        Finset.sum_eq_zero fun k' _ ↦ hD18 a k'
      have hsplit : ∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
          (structD h e k' (Sum.inr a) r' * star (structD h e k' (Sum.inr a) r') -
            structD h e r' (Sum.inr a) k' * star (structD h e r' (Sum.inr a) k') -
            structD h e r' k' (Sum.inr a) * star (structD h e r' k' (Sum.inr a)) -
            structD h e r' k' (Sum.inr a) * star (structD h e k' r' (Sum.inr a)) -
            star (structD h e r' k' (Sum.inr a)) * structD h e k' r' (Sum.inr a)) =
          (∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
            structD h e k' (Sum.inr a) r' * star (structD h e k' (Sum.inr a) r')) -
          (∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
            structD h e r' (Sum.inr a) k' * star (structD h e r' (Sum.inr a) k')) -
          (∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
            structD h e r' k' (Sum.inr a) * star (structD h e r' k' (Sum.inr a))) -
          (∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
            structD h e r' k' (Sum.inr a) * star (structD h e k' r' (Sum.inr a))) -
          (∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
            star (structD h e r' k' (Sum.inr a)) * structD h e k' r' (Sum.inr a)) := by
        simp only [Finset.sum_sub_distrib]
      have hcancel : (∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
            structD h e k' (Sum.inr a) r' * star (structD h e k' (Sum.inr a) r')) =
          (∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
            structD h e r' (Sum.inr a) k' * star (structD h e r' (Sum.inr a) k')) := by
        rw [Finset.sum_comm]
      have h17star : (∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
          star (structD h e r' k' (Sum.inr a)) * structD h e k' r' (Sum.inr a)) = 0 := by
        have hst := congrArg star (hD17 a)
        simp only [star_sum, star_mul', star_star, star_zero] at hst
        simpa [mul_comm] using hst
      rw [hsplit, hcancel, sub_self, zero_sub, hD17 a, h17star, sub_zero, sub_zero] at hsumk
      have hnorm : ∑ k' : Fin p ⊕ Fin m, ∑ r' : Fin p ⊕ Fin m,
          Complex.normSq (structD h e r' k' (Sum.inr a)) = 0 := by
        have hre_normSq : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z ↦ by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hre := congrArg Complex.re hsumk
        simp only [Complex.neg_re, Complex.zero_re, neg_eq_zero, Complex.re_sum,
          hre_normSq] at hre
        exact hre
      have hkr0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
        Finset.sum_nonneg fun r' _ ↦ Complex.normSq_nonneg _).mp hnorm k (Finset.mem_univ k)
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦
        Complex.normSq_nonneg _).mp hkr0 r (Finset.mem_univ r)
      exact Complex.normSq_eq_zero.mp hr0
    -- Deduce `[e_a, e_j] = 0` and `[e_a, \bar e_j] = 0`, hence `W` is central.
    have he_conj_zero : ∀ (a : Fin m) (j : Fin p ⊕ Fin m),
        ⁅(e (Sum.inr a) : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆ = 0 := by
      intro a j
      have h01 : ⁅(e (Sum.inr a) : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆ ∈
          zeroOneSpace h.isComplex := by
        rw [bracket_oneZero_conj_basis h e (Sum.inr a) j]
        refine (zeroOneSpace h.isComplex).sum_mem fun k _ ↦ ?_
        rw [hDrka a k j, star_zero, zero_smul, zero_sub]
        exact (zeroOneSpace h.isComplex).neg_mem ((zeroOneSpace h.isComplex).smul_mem _
          ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr (e k).2))
      exact inter_complexSub_fsDeriv_zeroOneSpace_eq_bot h.isComplex hI
        (bracket_mem_complexSub_fsDeriv _ _) h01
    have he_all_zero : ∀ (a : Fin m) (v : ℂ ⊗[ℝ] L),
        ⁅(e (Sum.inr a) : ℂ ⊗[ℝ] L), v⁆ = 0 := by
      intro a v
      have h10_zero : ∀ U : oneZeroSpace h.isComplex,
          ⁅(e (Sum.inr a) : ℂ ⊗[ℝ] L), (U : ℂ ⊗[ℝ] L)⁆ = 0 := fun U ↦
        congrArg Subtype.val (pureI_oneZero_bracket_eq_zero h.isComplex hI (e (Sum.inr a)) U)
      have h01_zero : ∀ U : oneZeroSpace h.isComplex,
          ⁅(e (Sum.inr a) : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (U : ℂ ⊗[ℝ] L)⁆ = 0 := fun U ↦ by
        rw [← e.sum_repr U, Submodule.coe_sum, map_sum, lie_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [SetLike.val_smul, map_smulₛₗ, lie_smul, he_conj_zero a j, smul_zero]
      rw [← projOneZero_add_projZeroOne h.isComplex v, lie_add, h10_zero, zero_add]
      have hp01 : (projZeroOne h.isComplex v : ℂ ⊗[ℝ] L) =
          TauCeti.tmulConj L (projOneZero h.isComplex (TauCeti.tmulConj L v) : ℂ ⊗[ℝ] L) := by
        have hc := congrArg (TauCeti.tmulConj L) (projOneZero_conj_coe h.isComplex v)
        simpa [TauCeti.tmulConj_tmulConj] using hc.symm
      rw [hp01, h01_zero]
    have hWcent : ∀ w ∈ fsW J g, ∀ y : L, ⁅w, y⁆ = 0 := by
      intro w hw y
      have hw10 : oneZeroVec h.isComplex w ∈
          oneZeroSub h.isComplex (fsW J g) (fsW_J_mem h) :=
        oneZeroVec_mem_oneZeroSub_iff.mpr hw
      rw [← he_Wspan] at hw10
      have hspan : ∀ Z ∈ Submodule.span ℂ (Set.range fun a : Fin m ↦ e (Sum.inr a)),
          ⁅(Z : ℂ ⊗[ℝ] L), (1 : ℂ) ⊗ₜ[ℝ] y⁆ = 0 := by
        intro Z hZ
        induction hZ using Submodule.span_induction with
        | mem _ ha => rcases ha with ⟨a, rfl⟩; exact he_all_zero a _
        | zero => simp
        | add u v _ _ ihu ihv =>
          rw [Submodule.coe_add, add_lie, ihu, ihv, add_zero]
        | smul c u _ ihu =>
          rw [SetLike.val_smul, smul_lie, ihu, smul_zero]
      have hw_br := hspan _ hw10
      rw [coe_oneZeroVec, sub_lie, LieAlgebra.ExtendScalars.bracket_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one, mul_one] at hw_br
      have hre := congrArg (TauCeti.realPart L) hw_br
      simpa [TauCeti.realPart_tmul] using hre
    exact not_nilpotent_of_fsW_central h htwo hI hnonab hWcent hnil

end PureIMainTheorem

end Papers.arxiv_2610_34820
