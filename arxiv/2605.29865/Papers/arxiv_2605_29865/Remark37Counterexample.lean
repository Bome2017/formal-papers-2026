module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Tcheka, Guy R. Biyogmam, Bell Bogmis
   N. G, Batkam Mbatchou V. Jacky III, "Descending Chain Conditions on Leibniz Algebras",
   arXiv:2605.29865, https://arxiv.org/abs/2605.29865. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_29865/README.md.
-/

public import Papers.arxiv_2605_29865.Defs
public import TauCeti.Algebra.Lie.Sl2.Basic
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Remark 3.7 and Remark 3.2(3) Counterexample: `H ⋊ sl_2(ℚ)`

This module formalizes the counterexample from Remark 3.7 (and its refutation of Remark 3.2(3))
of Tcheka, Biyogmam, Bogmis, and Mbatchou, *Descending Chain Conditions on Leibniz Algebras*
(`arXiv:2605.29865`):

- **Raw Remark 3.7 refutations** (`remark37Raw_not_sl2_rep`, `remark37Raw_not_leftLeibniz`):
  the raw linear endomorphisms `x_α ↦ x_{α+1}`, `x_α ↦ (α - 1) x_{α-1}`, `x_α ↦ 2 α x_α` fail
  the `[a, b] = c` commutator relation on `x_1`, and the raw bracket `[x_α, v] = v(x_α),
  [v, x_α] = 0, [u, v] = u ∘ v - v ∘ u` violates the left Leibniz identity.
- **Corrected hemisemidirect product** (`SemidirectSl2Q`,
  `SemidirectSl2Q.isQuasiArtinian_idealH`, `SemidirectSl2Q.isQuasiArtinian_quotientIdealH`,
  `SemidirectSl2Q.not_isQuasiArtinian`): the hemisemidirect product `H ⋊ sl_2(ℚ)` with
  `H = ℚ^(ℚ)` has an abelian (hence quasi-Artinian) two-sided ideal `H` and a 3-dimensional
  (hence Artinian and quasi-Artinian) quotient `L ⧸ H ≃ sl_2(ℚ)`, yet `L` itself is not
  quasi-Artinian.
- **Non-`E`-closure and Remark 3.2(3) refutation** (`extClass_semidirectSl2Q`,
  `not_isEClosed_isQuasiArtinian`, `remark32_3_refuted`): `SemidirectSl2Q` lies in
  `E(q min-◁)` without lying in `q min-◁`, proving that `q min-◁` is not `E`-closed and
  refuting Remark 3.2(3).
-/

public section

namespace Papers.arxiv_2605_29865

open LeftLeibnizAlgebra LeftLeibnizIdeal

section SemidirectSl2Q

/-- Underlying vector space `(ℚ →₀ ℚ) × ℚ^3` of the hemisemidirect product `H ⋊ sl_2(ℚ)`. -/
@[ext]
structure SemidirectSl2Q where
  /-- Component in the infinite-dimensional abelian ideal `H = ℚ^(ℚ)`. -/
  hPart : ℚ →₀ ℚ
  /-- Coefficient of the raising basis element `a ∈ sl_2(ℚ)`. -/
  ua : ℚ
  /-- Coefficient of the lowering basis element `b ∈ sl_2(ℚ)`. -/
  ub : ℚ
  /-- Coefficient of the Cartan basis element `c ∈ sl_2(ℚ)`. -/
  uc : ℚ

namespace SemidirectSl2Q

instance instZero : Zero SemidirectSl2Q := ⟨⟨0, 0, 0, 0⟩⟩

noncomputable instance instAdd : Add SemidirectSl2Q :=
  ⟨fun x y => ⟨x.hPart + y.hPart, x.ua + y.ua, x.ub + y.ub, x.uc + y.uc⟩⟩

noncomputable instance instNeg : Neg SemidirectSl2Q :=
  ⟨fun x => ⟨-x.hPart, -x.ua, -x.ub, -x.uc⟩⟩

noncomputable instance instSub : Sub SemidirectSl2Q :=
  ⟨fun x y => ⟨x.hPart - y.hPart, x.ua - y.ua, x.ub - y.ub, x.uc - y.uc⟩⟩

noncomputable instance instNSmul : SMul ℕ SemidirectSl2Q :=
  ⟨fun n x => ⟨n • x.hPart, n • x.ua, n • x.ub, n • x.uc⟩⟩

noncomputable instance instZSmul : SMul ℤ SemidirectSl2Q :=
  ⟨fun z x => ⟨z • x.hPart, z • x.ua, z • x.ub, z • x.uc⟩⟩

noncomputable instance instQSmul : SMul ℚ SemidirectSl2Q :=
  ⟨fun r x => ⟨r • x.hPart, r * x.ua, r * x.ub, r * x.uc⟩⟩

instance instInhabited : Inhabited SemidirectSl2Q := ⟨0⟩

@[simp] theorem zero_hPart : (0 : SemidirectSl2Q).hPart = 0 := rfl
@[simp] theorem zero_ua : (0 : SemidirectSl2Q).ua = 0 := rfl
@[simp] theorem zero_ub : (0 : SemidirectSl2Q).ub = 0 := rfl
@[simp] theorem zero_uc : (0 : SemidirectSl2Q).uc = 0 := rfl

@[simp] theorem add_hPart (x y : SemidirectSl2Q) : (x + y).hPart = x.hPart + y.hPart := rfl
@[simp] theorem add_ua (x y : SemidirectSl2Q) : (x + y).ua = x.ua + y.ua := rfl
@[simp] theorem add_ub (x y : SemidirectSl2Q) : (x + y).ub = x.ub + y.ub := rfl
@[simp] theorem add_uc (x y : SemidirectSl2Q) : (x + y).uc = x.uc + y.uc := rfl

@[simp] theorem neg_hPart (x : SemidirectSl2Q) : (-x).hPart = -x.hPart := rfl
@[simp] theorem neg_ua (x : SemidirectSl2Q) : (-x).ua = -x.ua := rfl
@[simp] theorem neg_ub (x : SemidirectSl2Q) : (-x).ub = -x.ub := rfl
@[simp] theorem neg_uc (x : SemidirectSl2Q) : (-x).uc = -x.uc := rfl

@[simp] theorem sub_hPart (x y : SemidirectSl2Q) : (x - y).hPart = x.hPart - y.hPart := rfl
@[simp] theorem sub_ua (x y : SemidirectSl2Q) : (x - y).ua = x.ua - y.ua := rfl
@[simp] theorem sub_ub (x y : SemidirectSl2Q) : (x - y).ub = x.ub - y.ub := rfl
@[simp] theorem sub_uc (x y : SemidirectSl2Q) : (x - y).uc = x.uc - y.uc := rfl

@[simp] theorem smul_hPart (r : ℚ) (x : SemidirectSl2Q) : (r • x).hPart = r • x.hPart := rfl
@[simp] theorem smul_ua (r : ℚ) (x : SemidirectSl2Q) : (r • x).ua = r * x.ua := rfl
@[simp] theorem smul_ub (r : ℚ) (x : SemidirectSl2Q) : (r • x).ub = r * x.ub := rfl
@[simp] theorem smul_uc (r : ℚ) (x : SemidirectSl2Q) : (r • x).uc = r * x.uc := rfl

noncomputable instance instAddCommGroup : AddCommGroup SemidirectSl2Q where
  add_assoc a b c := by apply SemidirectSl2Q.ext <;> exact add_assoc _ _ _
  zero_add a := by apply SemidirectSl2Q.ext <;> exact zero_add _
  add_zero a := by apply SemidirectSl2Q.ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero x := by apply SemidirectSl2Q.ext <;> exact zero_nsmul _
  nsmul_succ n x := by
    apply SemidirectSl2Q.ext
    · exact succ_nsmul x.hPart n
    · exact succ_nsmul x.ua n
    · exact succ_nsmul x.ub n
    · exact succ_nsmul x.uc n
  zsmul := (· • ·)
  zsmul_zero' x := by apply SemidirectSl2Q.ext <;> exact zero_zsmul _
  zsmul_succ' n x := by
    apply SemidirectSl2Q.ext
    · exact (add_zsmul x.hPart (n : ℤ) 1).trans (by rw [one_zsmul]; rfl)
    · exact (add_zsmul x.ua (n : ℤ) 1).trans (by rw [one_zsmul]; rfl)
    · exact (add_zsmul x.ub (n : ℤ) 1).trans (by rw [one_zsmul]; rfl)
    · exact (add_zsmul x.uc (n : ℤ) 1).trans (by rw [one_zsmul]; rfl)
  zsmul_neg' n x := by apply SemidirectSl2Q.ext <;> exact negSucc_zsmul _ _
  neg_add_cancel a := by apply SemidirectSl2Q.ext <;> exact neg_add_cancel _
  add_comm a b := by apply SemidirectSl2Q.ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by apply SemidirectSl2Q.ext <;> exact sub_eq_add_neg _ _

noncomputable instance instModule : Module ℚ SemidirectSl2Q where
  one_smul x := by
    apply SemidirectSl2Q.ext
    · exact one_smul ℚ x.hPart
    · exact one_mul x.ua
    · exact one_mul x.ub
    · exact one_mul x.uc
  mul_smul r s x := by
    apply SemidirectSl2Q.ext
    · exact mul_smul r s x.hPart
    · exact mul_assoc r s x.ua
    · exact mul_assoc r s x.ub
    · exact mul_assoc r s x.uc
  smul_zero r := by
    apply SemidirectSl2Q.ext
    · exact smul_zero r
    · exact mul_zero r
    · exact mul_zero r
    · exact mul_zero r
  smul_add r x y := by
    apply SemidirectSl2Q.ext
    · exact smul_add r x.hPart y.hPart
    · exact mul_add r x.ua y.ua
    · exact mul_add r x.ub y.ub
    · exact mul_add r x.uc y.uc
  add_smul r s x := by
    apply SemidirectSl2Q.ext
    · exact add_smul r s x.hPart
    · exact add_mul r s x.ua
    · exact add_mul r s x.ub
    · exact add_mul r s x.uc
  zero_smul x := by
    apply SemidirectSl2Q.ext
    · exact zero_smul ℚ x.hPart
    · exact zero_mul x.ua
    · exact zero_mul x.ub
    · exact zero_mul x.uc

/-- Action of the raising basis element `a ∈ sl_2(ℚ)` on `H = ℚ^(ℚ)`. -/
noncomputable def actA (h : ℚ →₀ ℚ) : ℚ →₀ ℚ :=
  h.sum fun α r => Finsupp.single (α + 1) (-α * r)

/-- Action of the lowering basis element `b ∈ sl_2(ℚ)` on `H = ℚ^(ℚ)`. -/
noncomputable def actB (h : ℚ →₀ ℚ) : ℚ →₀ ℚ :=
  h.sum fun α r => Finsupp.single (α - 1) (α * r)

/-- Action of the Cartan basis element `c ∈ sl_2(ℚ)` on `H = ℚ^(ℚ)`. -/
noncomputable def actC (h : ℚ →₀ ℚ) : ℚ →₀ ℚ :=
  h.sum fun α r => Finsupp.single α (2 * α * r)

@[simp] theorem actA_apply (h : ℚ →₀ ℚ) (β : ℚ) :
    actA h β = -(β - 1) * h (β - 1) := by
  classical
  rw [actA, Finsupp.sum_apply, Finsupp.sum]
  have hsum :
      (∑ α ∈ h.support, (Finsupp.single (α + 1) (-α * h α)) β) =
      ∑ α ∈ h.support, if β - 1 = α then -(β - 1) * h (β - 1) else 0 := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.single_apply]
    by_cases hα : α + 1 = β
    · have hβ : β - 1 = α := sub_eq_iff_eq_add.mpr hα.symm
      simp [hα, hβ]
    · have hβ : β - 1 ≠ α := fun h' => hα (sub_eq_iff_eq_add.mp h').symm
      simp [hα, hβ]
  rw [hsum, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]

@[simp] theorem actB_apply (h : ℚ →₀ ℚ) (β : ℚ) :
    actB h β = (β + 1) * h (β + 1) := by
  classical
  rw [actB, Finsupp.sum_apply, Finsupp.sum]
  have hsum :
      (∑ α ∈ h.support, (Finsupp.single (α - 1) (α * h α)) β) =
      ∑ α ∈ h.support, if β + 1 = α then (β + 1) * h (β + 1) else 0 := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.single_apply]
    by_cases hα : α - 1 = β
    · have hβ : β + 1 = α := by linarith
      simp [hα, hβ]
    · have hβ : β + 1 ≠ α := fun h' => hα (by linarith)
      simp [hα, hβ]
  rw [hsum, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]

@[simp] theorem actC_apply (h : ℚ →₀ ℚ) (β : ℚ) :
    actC h β = 2 * β * h β := by
  classical
  rw [actC, Finsupp.sum_apply, Finsupp.sum]
  have hsum :
      (∑ α ∈ h.support, (Finsupp.single α (2 * α * h α)) β) =
      ∑ α ∈ h.support, if β = α then 2 * β * h β else 0 := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.single_apply]
    by_cases hα : α = β
    · subst hα; simp
    · rw [ite_eq_right_iff.mpr fun h => absurd h hα,
        ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hα)]
  rw [hsum, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]

noncomputable instance instBracket : Bracket SemidirectSl2Q SemidirectSl2Q where
  bracket x y :=
    { hPart := x.ua • actA y.hPart + x.ub • actB y.hPart + x.uc • actC y.hPart
      ua := 2 * (x.uc * y.ua - x.ua * y.uc)
      ub := 2 * (x.ub * y.uc - x.uc * y.ub)
      uc := x.ua * y.ub - x.ub * y.ua }

@[simp] theorem bracket_hPart (x y : SemidirectSl2Q) :
    ⁅x, y⁆.hPart = x.ua • actA y.hPart + x.ub • actB y.hPart + x.uc • actC y.hPart := rfl
@[simp] theorem bracket_ua (x y : SemidirectSl2Q) :
    ⁅x, y⁆.ua = 2 * (x.uc * y.ua - x.ua * y.uc) := rfl
@[simp] theorem bracket_ub (x y : SemidirectSl2Q) :
    ⁅x, y⁆.ub = 2 * (x.ub * y.uc - x.uc * y.ub) := rfl
@[simp] theorem bracket_uc (x y : SemidirectSl2Q) :
    ⁅x, y⁆.uc = x.ua * y.ub - x.ub * y.ua := rfl

noncomputable instance instLeftLeibnizRing : LeftLeibnizRing SemidirectSl2Q where
  add_lie x y z := by
    ext β
    · simp only [add_hPart, bracket_hPart, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, actA_apply, actB_apply, actC_apply, add_ua, add_ub, add_uc]
      ring
    · simp; ring
    · simp; ring
    · simp; ring
  lie_add x y z := by
    ext β
    · simp only [add_hPart, bracket_hPart, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, actA_apply, actB_apply, actC_apply]
      ring
    · simp; ring
    · simp; ring
    · simp; ring
  leibniz_lie x y z := by
    ext β
    · simp only [bracket_hPart, add_hPart, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, actA_apply, actB_apply, actC_apply, bracket_ua, bracket_ub, bracket_uc]
      ring
    · simp; ring
    · simp; ring
    · simp; ring

noncomputable instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra ℚ SemidirectSl2Q where
  smul_lie r x y := by
    ext β
    · simp only [smul_hPart, bracket_hPart, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, actA_apply, actB_apply, actC_apply, smul_ua, smul_ub, smul_uc]
      ring
    · simp; ring
    · simp; ring
    · simp; ring
  lie_smul r x y := by
    ext β
    · simp only [smul_hPart, bracket_hPart, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, actA_apply, actB_apply, actC_apply]
      ring
    · simp; ring
    · simp; ring
    · simp; ring

/-- Basis generator `x_α ∈ H` indexed by `α : ℚ`. -/
noncomputable def genH (α : ℚ) : SemidirectSl2Q :=
  ⟨Finsupp.single α 1, 0, 0, 0⟩

/-- Raising generator `a ∈ sl_2(ℚ)`. -/
def genA : SemidirectSl2Q := ⟨0, 1, 0, 0⟩

/-- Lowering generator `b ∈ sl_2(ℚ)`. -/
def genB : SemidirectSl2Q := ⟨0, 0, 1, 0⟩

/-- Cartan generator `c ∈ sl_2(ℚ)`. -/
def genC : SemidirectSl2Q := ⟨0, 0, 0, 1⟩

@[simp] theorem bracket_genC_genH (α : ℚ) :
    ⁅genC, genH α⁆ = (2 * α) • genH α := by
  ext β
  · simp only [genC, genH, bracket_hPart, smul_hPart, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, actA_apply, actB_apply, actC_apply, Finsupp.single_apply]
    by_cases hβα : α = β
    · subst hβα; simp
    · simp [hβα]
  · simp [genC, genH]
  · simp [genC, genH]
  · simp [genC, genH]

@[simp] theorem bracket_genA_genH (α : ℚ) :
    ⁅genA, genH α⁆ = (-α) • genH (α + 1) := by
  ext β
  · simp only [genA, genH, bracket_hPart, smul_hPart, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, actA_apply, actB_apply, actC_apply, Finsupp.single_apply]
    by_cases hβα : α + 1 = β
    · have hβ : β - 1 = α := sub_eq_iff_eq_add.mpr hβα.symm
      simp [hβα, hβ]
    · have hβ : β - 1 ≠ α := fun h' => hβα (sub_eq_iff_eq_add.mp h').symm
      simp [hβα, hβ.symm]
  · simp [genA, genH]
  · simp [genA, genH]
  · simp [genA, genH]

/-- The abelian two-sided ideal `H = (ℚ →₀ ℚ) × {0}` inside `SemidirectSl2Q`. -/
def idealH : LeftLeibnizIdeal ℚ SemidirectSl2Q where
  toSubmodule :=
    { carrier := {x : SemidirectSl2Q | x.ua = 0 ∧ x.ub = 0 ∧ x.uc = 0}
      zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun hx hy =>
        ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
      smul_mem' := fun r _ hx =>
        ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩ }
  lie_mem_left' := fun hx =>
    ⟨by simp [hx.1, hx.2.2], by simp [hx.2.1, hx.2.2], by simp [hx.1, hx.2.1]⟩
  lie_mem_right' := fun hy =>
    ⟨by simp [hy.1, hy.2.2], by simp [hy.2.1, hy.2.2], by simp [hy.1, hy.2.1]⟩

@[simp] theorem mem_idealH (x : SemidirectSl2Q) :
    x ∈ idealH ↔ x.ua = 0 ∧ x.ub = 0 ∧ x.uc = 0 := Iff.rfl

/-- The ideal `H` of `SemidirectSl2Q` is abelian. -/
theorem isAbelian_idealH : IsAbelian ℚ idealH := by
  rw [isAbelian_iff_bracket_eq_zero]
  intro x y
  have hx := (mem_idealH x.1).mp x.2
  ext β
  · simp [hx.1, hx.2.1, hx.2.2]
  · simp [hx.1, hx.2.2]
  · simp [hx.2.1, hx.2.2]
  · simp [hx.1, hx.2.1]

/-- The ideal `H` of `SemidirectSl2Q` is quasi-Artinian. -/
theorem isQuasiArtinian_idealH : IsQuasiArtinian ℚ idealH := by
  rw [isQuasiArtinian_iff_exists_common]
  intro J _
  refine ⟨1, fun _ => ?_, fun _ => ?_⟩
  · rw [isAbelian_def.mp isAbelian_idealH, idealBracket_def]
    apply idealSpan_le.mpr
    rintro _ ⟨x, hx, _, _, rfl⟩
    rw [LeftLeibnizIdeal.mem_bot] at hx
    simp [hx]
  · rw [isAbelian_def.mp isAbelian_idealH, idealBracket_def]
    apply idealSpan_le.mpr
    rintro _ ⟨_, _, y, hy, rfl⟩
    rw [LeftLeibnizIdeal.mem_bot] at hy
    simp [hy]

/-- The quotient `SemidirectSl2Q ⧸ idealH` is isomorphic as a left Leibniz `ℚ`-algebra to
`sl_2(ℚ)`. -/
noncomputable def quotientIdealHEquivSl2 :
    LeibnizEquiv ℚ (SemidirectSl2Q ⧸ idealH)
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
  let e := TauCeti.slFinTwoBasis ℚ 0
  let f := TauCeti.slFinTwoBasis ℚ 1
  let h := TauCeti.slFinTwoBasis ℚ 2
  let proj : LeibnizHom ℚ SemidirectSl2Q (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
    { toFun := fun x => x.ua • e + x.ub • f + x.uc • h
      map_add' := fun x y => by
        simp only [add_ua, add_ub, add_uc, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [smul_ua, smul_ub, smul_uc, smul_add, smul_smul, RingHom.id_apply]
      map_lie' := fun x y => by
        have hef : ⁅e, f⁆ = h := TauCeti.lie_slFinTwoBasis_zero_one ℚ
        have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew f e, hef]
        have hhe : ⁅h, e⁆ = (2 : ℚ) • e := TauCeti.lie_slFinTwoBasis_two_zero ℚ
        have heh : ⁅e, h⁆ = -((2 : ℚ) • e) := by rw [← lie_skew e h, hhe]
        have hhf : ⁅h, f⁆ = -((2 : ℚ) • f) := TauCeti.lie_slFinTwoBasis_two_one ℚ
        have hfh : ⁅f, h⁆ = (2 : ℚ) • f := by rw [← lie_skew f h, hhf, neg_neg]
        simp only [bracket_ua, bracket_ub, bracket_uc, add_lie, lie_add, smul_lie, lie_smul,
          lie_self, hef, hfe, hhe, heh, hhf, hfh, smul_zero, add_zero, zero_add]
        module }
  let qHom := idealH.liftQ proj (fun x hx => by
    rw [LeibnizHom.mem_ker]
    rw [mem_idealH] at hx
    change x.ua • e + x.ub • f + x.uc • h = 0
    simp [hx.1, hx.2.1, hx.2.2])
  let sec : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ →ₗ[ℚ] SemidirectSl2Q :=
    { toFun := fun A =>
        let v := TauCeti.slFinTwoEquivFun ℚ A
        ⟨0, v 0, v 1, v 2⟩
      map_add' := fun A B => by
        apply SemidirectSl2Q.ext <;> simp
      map_smul' := fun r A => by
        apply SemidirectSl2Q.ext <;> simp }
  have h0 : TauCeti.slFinTwoEquivFun ℚ e = ![1, 0, 0] := by
    rw [TauCeti.slFinTwoEquivFun_apply]
    ext i; fin_cases i <;> simp [e]
  have h1 : TauCeti.slFinTwoEquivFun ℚ f = ![0, 1, 0] := by
    rw [TauCeti.slFinTwoEquivFun_apply]
    ext i; fin_cases i <;> simp [f]
  have h2 : TauCeti.slFinTwoEquivFun ℚ h = ![0, 0, 1] := by
    rw [TauCeti.slFinTwoEquivFun_apply]
    ext i; fin_cases i <;> simp [h]
  { toLinearEquiv :=
      { toLinearMap := qHom.toLinearMap
        invFun := fun A => idealH.mkQ (sec A)
        left_inv := fun q => by
          induction q using Submodule.Quotient.induction_on with | _ x =>
          change idealH.mkQ (sec (proj x)) = idealH.mkQ x
          rw [← sub_eq_zero, ← map_sub, idealH.mkQ_eq_zero_iff, mem_idealH]
          have hv : TauCeti.slFinTwoEquivFun ℚ (proj x) = ![x.ua, x.ub, x.uc] := by
            change TauCeti.slFinTwoEquivFun ℚ (x.ua • e + x.ub • f + x.uc • h) =
              ![x.ua, x.ub, x.uc]
            rw [map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]
            ext i; fin_cases i <;> simp
          exact ⟨sub_eq_zero.mpr (congrFun hv 0),
            sub_eq_zero.mpr (congrFun hv 1),
            sub_eq_zero.mpr (congrFun hv 2)⟩
        right_inv := fun A => by
          change proj (sec A) = A
          apply (TauCeti.slFinTwoEquivFun ℚ).injective
          change TauCeti.slFinTwoEquivFun ℚ
            ((sec A).ua • e + (sec A).ub • f + (sec A).uc • h) =
            TauCeti.slFinTwoEquivFun ℚ A
          rw [map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]
          ext i; fin_cases i <;> simp [sec] }
    map_lie' := qHom.map_lie }

/-- The quotient `SemidirectSl2Q ⧸ idealH` is finite-dimensional, hence Artinian and
quasi-Artinian. -/
theorem isArtinianLeibniz_quotientIdealH :
    IsArtinianLeibniz ℚ (SemidirectSl2Q ⧸ idealH) := by
  have _ : FiniteDimensional ℚ (SemidirectSl2Q ⧸ idealH) :=
    quotientIdealHEquivSl2.symm.toLinearEquiv.finiteDimensional
  exact isArtinianLeibniz_of_finiteDimensional ℚ _

/-- The quotient `SemidirectSl2Q ⧸ idealH` is quasi-Artinian. -/
theorem isQuasiArtinian_quotientIdealH :
    IsQuasiArtinian ℚ (SemidirectSl2Q ⧸ idealH) :=
  isArtinianLeibniz_quotientIdealH.isQuasiArtinian

/-- The descending chain of two-sided ideals `H_n` inside `H` supported off `(1 / (n + 1)!) ℤ`. -/
def idealChain (n : ℕ) : LeftLeibnizIdeal ℚ SemidirectSl2Q where
  toSubmodule :=
    { carrier :=
        {x : SemidirectSl2Q |
          x.ua = 0 ∧ x.ub = 0 ∧ x.uc = 0 ∧
          ∀ α : ℚ, x.hPart α ≠ 0 → ∀ k : ℤ, α ≠ (k : ℚ) / (Nat.factorial (n + 1) : ℚ)}
      zero_mem' := ⟨rfl, rfl, rfl, fun _ h => (h rfl).elim⟩
      add_mem' := fun {x y} hx hy =>
        ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2.1, hy.2.2.1],
         fun α hα k => by
           simp only [add_hPart, Finsupp.add_apply] at hα
           by_cases hxα : x.hPart α = 0
           · rw [hxα, zero_add] at hα
             exact hy.2.2.2 α hα k
           · exact hx.2.2.2 α hxα k⟩
      smul_mem' := fun r {x} hx =>
        ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1],
         fun α hα k => by
           simp only [smul_hPart, Finsupp.smul_apply, smul_eq_mul] at hα
           exact hx.2.2.2 α (right_ne_zero_of_mul hα) k⟩ }
  lie_mem_left' := fun hx =>
    ⟨by simp [hx.1, hx.2.2.1], by simp [hx.2.1, hx.2.2.1], by simp [hx.1, hx.2.1],
     fun β hβ => by
       simp only [bracket_hPart, hx.1, hx.2.1, hx.2.2.1, zero_smul, add_zero,
         Finsupp.zero_apply, ne_eq, not_true_eq_false] at hβ⟩
  lie_mem_right' := fun {x y} hy =>
    ⟨by simp [hy.1, hy.2.2.1], by simp [hy.2.1, hy.2.2.1], by simp [hy.1, hy.2.1],
     fun β hβ k => by
       have hfac_ne : ((Nat.factorial (n + 1) : ℤ) : ℚ) ≠ 0 := by
         exact_mod_cast Nat.factorial_ne_zero (n + 1)
       simp only [bracket_hPart, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
         actA_apply, actB_apply, actC_apply] at hβ
       by_cases h1 : y.hPart (β - 1) ≠ 0
       · have hne := hy.2.2.2 (β - 1) h1 (k - (Nat.factorial (n + 1) : ℤ))
         intro heq
         apply hne
         rw [heq, Int.cast_sub]
         field_simp [hfac_ne]
         push_cast
         ring
       · push Not at h1
         by_cases h2 : y.hPart (β + 1) ≠ 0
         · have hne := hy.2.2.2 (β + 1) h2 (k + (Nat.factorial (n + 1) : ℤ))
           intro heq
           apply hne
           rw [heq, Int.cast_add]
           field_simp [hfac_ne]
           push_cast
           ring
         · push Not at h2
           have h3 : y.hPart β ≠ 0 := by
             intro h3'
             apply hβ
             simp [h1, h2, h3']
           exact hy.2.2.2 β h3 k⟩

@[simp] theorem mem_idealChain (n : ℕ) (x : SemidirectSl2Q) :
    x ∈ idealChain n ↔
      x.ua = 0 ∧ x.ub = 0 ∧ x.uc = 0 ∧
      ∀ α : ℚ, x.hPart α ≠ 0 → ∀ k : ℤ, α ≠ (k : ℚ) / (Nat.factorial (n + 1) : ℚ) :=
  Iff.rfl

theorem idealChain_antitone : Antitone idealChain := by
  intro m n hmn x hx
  rw [mem_idealChain] at hx ⊢
  refine ⟨hx.1, hx.2.1, hx.2.2.1, fun α hα k heq => ?_⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (Nat.add_le_add_right hmn 1)
  have hm_ne : (Nat.factorial (m + 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (m + 1)
  have hn_ne : (Nat.factorial (n + 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n + 1)
  apply hx.2.2.2 α hα (k * (d : ℤ))
  rw [heq]
  have hd' : (Nat.factorial (n + 1) : ℚ) =
      (Nat.factorial (m + 1) : ℚ) * (d : ℚ) := by
    exact_mod_cast hd
  have hd_ne : (d : ℚ) ≠ 0 := by
    intro hd0
    rw [hd0, mul_zero] at hd'
    exact hn_ne hd'
  rw [hd', Int.cast_mul, Int.cast_natCast]
  field_simp [hm_ne, hd_ne]

theorem genH_mem_idealChain (n : ℕ) :
    genH (1 / (Nat.factorial (n + 2) : ℚ)) ∈ idealChain n := by
  rw [mem_idealChain]
  refine ⟨rfl, rfl, rfl, fun α hα k heq => ?_⟩
  simp only [genH, Finsupp.single_apply] at hα
  split_ifs at hα with hαeq
  · subst hαeq
    have h1 : (Nat.factorial (n + 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n + 1)
    have h2 : (Nat.factorial (n + 2) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n + 2)
    have hcross : (Nat.factorial (n + 1) : ℚ) =
        (k : ℚ) * (Nat.factorial (n + 2) : ℚ) := by
      have h' := congrArg (fun z : ℚ =>
        z * (Nat.factorial (n + 1) : ℚ) * (Nat.factorial (n + 2) : ℚ)) heq
      field_simp [h1, h2] at h'
      linarith
    have hfac2 : Nat.factorial (n + 2) = (n + 2) * Nat.factorial (n + 1) :=
      Nat.factorial_succ (n + 1)
    have hint : (Nat.factorial (n + 1) : ℤ) =
        k * ((n + 2 : ℤ) * (Nat.factorial (n + 1) : ℤ)) := by
      have hcast : ((Nat.factorial (n + 1) : ℤ) : ℚ) =
          ((k * ((n + 2 : ℤ) * (Nat.factorial (n + 1) : ℤ)) : ℤ) : ℚ) := by
        push_cast
        have hfac2' : (Nat.factorial (n + 2) : ℚ) =
            ((n + 2 : ℚ) * (Nat.factorial (n + 1) : ℚ)) := by
          exact_mod_cast hfac2
        conv_lhs => rw [hcross, hfac2']
      exact Int.cast_injective hcast
    have hpos : (0 : ℤ) < (Nat.factorial (n + 1) : ℤ) := by
      exact_mod_cast Nat.factorial_pos (n + 1)
    have h1eq : (1 : ℤ) = k * (n + 2 : ℤ) :=
      mul_right_cancel₀ (ne_of_gt hpos) (by linarith)
    rcases le_or_gt k 0 with hk | hk <;> nlinarith [Int.natCast_nonneg n]
  · exact hα rfl

theorem genH_notMem_idealChain_succ (n : ℕ) :
    genH (1 / (Nat.factorial (n + 2) : ℚ)) ∉ idealChain (n + 1) := by
  intro hmem
  rw [mem_idealChain] at hmem
  have h1 : (genH (1 / (Nat.factorial (n + 2) : ℚ))).hPart
      (1 / (Nat.factorial (n + 2) : ℚ)) ≠ 0 := by
    simp [genH]
  exact hmem.2.2.2 (1 / (Nat.factorial (n + 2) : ℚ)) h1 1 (by simp)

private theorem sum_hPart {ι : Type*} (s : Finset ι) (f : ι → SemidirectSl2Q) :
    (∑ i ∈ s, f i).hPart = ∑ i ∈ s, (f i).hPart := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_ua {ι : Type*} (s : Finset ι) (f : ι → SemidirectSl2Q) :
    (∑ i ∈ s, f i).ua = ∑ i ∈ s, (f i).ua := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_ub {ι : Type*} (s : Finset ι) (f : ι → SemidirectSl2Q) :
    (∑ i ∈ s, f i).ub = ∑ i ∈ s, (f i).ub := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_uc {ι : Type*} (s : Finset ι) (f : ι → SemidirectSl2Q) :
    (∑ i ∈ s, f i).uc = ∑ i ∈ s, (f i).uc := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem derivedSeries_eq_top (m : ℕ) :
    derivedSeries ℚ SemidirectSl2Q m = ⊤ := by
  induction m with
  | zero => exact derivedSeries_zero
  | succ m ih =>
    rw [derivedSeries_succ, ih, eq_top_iff]
    let D := idealBracket (⊤ : LeftLeibnizIdeal ℚ SemidirectSl2Q) ⊤
    have hc : genC ∈ D := by
      have hcab : ⁅genA, genB⁆ = genC := by
        ext β <;> simp [genA, genB, genC]
      rw [← hcab]
      exact lie_mem_idealBracket trivial trivial
    have ha : genA ∈ D := by
      have hca : ((1 / 2 : ℚ)) • ⁅genC, genA⁆ = genA := by
        ext β <;> simp [genA, genC]
      rw [← hca]
      exact SMulMemClass.smul_mem _ (lie_mem_idealBracket trivial trivial)
    have hb : genB ∈ D := by
      have hcb : (-(1 / 2 : ℚ)) • ⁅genC, genB⁆ = genB := by
        ext β <;> simp [genB, genC]
      rw [← hcb]
      exact SMulMemClass.smul_mem _ (lie_mem_idealBracket trivial trivial)
    have hgen : ∀ α : ℚ, genH α ∈ D := by
      intro α
      by_cases hα : α = 0
      · subst hα
        have ha1 : ⁅genA, genH (-1)⁆ = genH 0 := by
          rw [bracket_genA_genH]
          simp
        rw [← ha1]
        exact lie_mem_idealBracket trivial trivial
      · have hcα : (1 / (2 * α)) • ⁅genC, genH α⁆ = genH α := by
          rw [bracket_genC_genH, smul_smul]
          have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
          field_simp [h2α]
          exact one_smul ℚ (genH α)
        rw [← hcα]
        exact SMulMemClass.smul_mem _ (lie_mem_idealBracket trivial trivial)
    intro x _
    have hdecomp : x = x.ua • genA + x.ub • genB + x.uc • genC +
        ∑ α ∈ x.hPart.support, x.hPart α • genH α := by
      ext β
      · simp only [add_hPart, smul_hPart, sum_hPart, genA, genB, genC, smul_zero, add_zero,
          zero_add, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, genH,
          Finsupp.single_apply]
        have hite :
            (∑ α ∈ x.hPart.support, x.hPart α * if α = β then 1 else 0) =
            ∑ α ∈ x.hPart.support, if β = α then x.hPart α else 0 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hβα : α = β
          · subst hβα; simp
          · rw [ite_eq_right_iff.mpr fun h => absurd h hβα,
              ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hβα), mul_zero]
        rw [hite, Finset.sum_ite_eq]
        split_ifs with hmem
        · rfl
        · exact Finsupp.notMem_support_iff.mp hmem
      · simp [sum_ua, genA, genB, genC, genH]
      · simp [sum_ub, genA, genB, genC, genH]
      · simp [sum_uc, genA, genB, genC, genH]
    rw [hdecomp]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact SMulMemClass.smul_mem _ ha
    · exact SMulMemClass.smul_mem _ hb
    · exact SMulMemClass.smul_mem _ hc
    · exact Submodule.sum_mem D.toSubmodule fun α _ => SMulMemClass.smul_mem _ (hgen α)

/-- `SemidirectSl2Q` is not quasi-Artinian, even though `idealH` is abelian (hence
quasi-Artinian) and `SemidirectSl2Q ⧸ idealH` is finite-dimensional (hence Artinian and
quasi-Artinian). -/
theorem not_isQuasiArtinian : ¬ IsQuasiArtinian ℚ SemidirectSl2Q := by
  intro hQA
  rcases (isQuasiArtinian_iff_exists_common ℚ SemidirectSl2Q).mp hQA
    idealChain idealChain_antitone with ⟨s, hsL, _⟩
  let g := genH (1 / (Nat.factorial (s + 2) : ℚ))
  have hg_mem : g ∈ idealChain s := genH_mem_idealChain s
  have hc_mem : genC ∈ derivedSeries ℚ SemidirectSl2Q s := by
    rw [derivedSeries_eq_top]
    trivial
  have hbr_mem : ⁅genC, g⁆ ∈ idealChain (s + 1) :=
    hsL (s + 1) (lie_mem_idealBracket hc_mem hg_mem)
  rw [bracket_genC_genH] at hbr_mem
  have hscalar : (2 * (1 / (Nat.factorial (s + 2) : ℚ)))⁻¹ •
      ((2 * (1 / (Nat.factorial (s + 2) : ℚ))) • g) ∈ idealChain (s + 1) :=
    SMulMemClass.smul_mem _ hbr_mem
  have hne : 2 * (1 / (Nat.factorial (s + 2) : ℚ)) ≠ 0 := by
    have hfac : (Nat.factorial (s + 2) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (s + 2)
    positivity
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hscalar
  exact genH_notMem_idealChain_succ s hscalar

end SemidirectSl2Q

end SemidirectSl2Q

section Remark37RefutationsAndClosure

/-- Raw linear map `x_α ↦ x_{α+1}` on `ℚ →₀ ℚ` from Remark 3.7. -/
noncomputable def remark37RawA : Module.End ℚ (ℚ →₀ ℚ) :=
  Finsupp.lsum ℚ fun α => Finsupp.lsingle (α + 1)

/-- Raw linear map `x_α ↦ (α - 1) x_{α-1}` on `ℚ →₀ ℚ` from Remark 3.7. -/
noncomputable def remark37RawB : Module.End ℚ (ℚ →₀ ℚ) :=
  Finsupp.lsum ℚ fun α => (α - 1) • Finsupp.lsingle (α - 1)

/-- Raw linear map `x_α ↦ 2 α x_α` on `ℚ →₀ ℚ` from Remark 3.7. -/
noncomputable def remark37RawC : Module.End ℚ (ℚ →₀ ℚ) :=
  Finsupp.lsum ℚ fun α => (2 * α) • Finsupp.lsingle α

@[simp] theorem remark37RawA_single (α r : ℚ) :
    remark37RawA (Finsupp.single α r) = Finsupp.single (α + 1) r := by
  simp [remark37RawA]

@[simp] theorem remark37RawB_single (α r : ℚ) :
    remark37RawB (Finsupp.single α r) = Finsupp.single (α - 1) ((α - 1) * r) := by
  simp [remark37RawB, Finsupp.smul_single, smul_eq_mul]

@[simp] theorem remark37RawC_single (α r : ℚ) :
    remark37RawC (Finsupp.single α r) = Finsupp.single α (2 * α * r) := by
  simp [remark37RawC, Finsupp.smul_single, smul_eq_mul]

/-- The raw commutator `[a, b]` sends `x_α` to `-x_α`, rather than `2 α x_α = c(x_α)`. -/
theorem remark37Raw_comm_single (α : ℚ) :
    (remark37RawA.comp remark37RawB - remark37RawB.comp remark37RawA) (Finsupp.single α 1) =
      -(Finsupp.single α 1) := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, remark37RawA_single,
    remark37RawB_single, sub_add_cancel, add_sub_cancel_right, mul_one]
  ext β
  simp only [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_apply]
  split_ifs with h <;> ring

/-- The raw linear endomorphisms from Remark 3.7 do not form an `sl_2(ℚ)`-representation:
`(a ∘ b - b ∘ a)(x_1) ≠ c(x_1)`. -/
theorem remark37Raw_not_sl2_rep :
    (remark37RawA.comp remark37RawB - remark37RawB.comp remark37RawA) (Finsupp.single 1 1) ≠
      remark37RawC (Finsupp.single 1 1) := by
  intro h
  rw [remark37Raw_comm_single] at h
  have h1 := DFunLike.congr_fun h 1
  simp at h1
  norm_num at h1

/-- Raw bracket on `(ℚ →₀ ℚ) × Module.End ℚ (ℚ →₀ ℚ)` from Remark 3.7:
`[(h₁, u), (h₂, v)] = (v(h₁), u ∘ v - v ∘ u)`. -/
noncomputable def remark37RawBracket
    (x y : (ℚ →₀ ℚ) × Module.End ℚ (ℚ →₀ ℚ)) :
    (ℚ →₀ ℚ) × Module.End ℚ (ℚ →₀ ℚ) :=
  (y.2 x.1, x.2.comp y.2 - y.2.comp x.2)

/-- The raw bracket of Remark 3.7 violates the left Leibniz identity on `(x_1, a, c)`. -/
theorem remark37Raw_not_leftLeibniz :
    let x₁ : (ℚ →₀ ℚ) × Module.End ℚ (ℚ →₀ ℚ) := (Finsupp.single 1 1, 0)
    let a : (ℚ →₀ ℚ) × Module.End ℚ (ℚ →₀ ℚ) := (0, remark37RawA)
    let c : (ℚ →₀ ℚ) × Module.End ℚ (ℚ →₀ ℚ) := (0, remark37RawC)
    remark37RawBracket x₁ (remark37RawBracket a c) ≠
      remark37RawBracket (remark37RawBracket x₁ a) c +
      remark37RawBracket a (remark37RawBracket x₁ c) := by
  intro x₁ a c h
  have hfst := congrArg (fun p : (ℚ →₀ ℚ) × Module.End ℚ (ℚ →₀ ℚ) => p.1 2) h
  simp only [x₁, a, c, remark37RawBracket, Prod.fst_add, Finsupp.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, remark37RawA_single, remark37RawC_single, map_zero,
    Finsupp.zero_apply] at hfst
  norm_num [Finsupp.single_apply] at hfst

private theorem isQuasiArtinian_of_leibnizEquiv {R : Type*} {A B : Type*} [CommRing R]
    [LeftLeibnizRing A] [LeftLeibnizAlgebra R A]
    [LeftLeibnizRing B] [LeftLeibnizAlgebra R B]
    (e : LeibnizEquiv R A B) (hA : IsQuasiArtinian R A) : IsQuasiArtinian R B := by
  rw [isQuasiArtinian_iff_exists_common] at hA ⊢
  intro J hJ
  let I : ℕ → LeftLeibnizIdeal R A := fun n => (J n).comap e.toLeibnizHom
  have hI : Antitone I := fun a b hab x hx => hJ hab hx
  rcases hA I hI with ⟨s, hsL, hsR⟩
  have hsurj : Function.Surjective e.toLeibnizHom := EquivLike.surjective e
  have hmap_eq : ∀ n : ℕ, (I n).map e.toLeibnizHom = J n := by
    intro n
    ext y
    rw [LeftLeibnizIdeal.mem_map_of_surjective hsurj]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change e (e.symm y) ∈ J n
      rwa [e.apply_symm_apply]
  have hder : (derivedSeries R A s).map e.toLeibnizHom = derivedSeries R B s :=
    map_derivedSeries_of_surjective hsurj s
  refine ⟨s, fun n => ?_, fun n => ?_⟩
  · have hm := LeftLeibnizIdeal.map_le_map e.toLeibnizHom (hsL n)
    rw [LeftLeibnizIdeal.map_idealBracket_of_surjective hsurj, hder, hmap_eq s, hmap_eq n] at hm
    exact hm
  · have hm := LeftLeibnizIdeal.map_le_map e.toLeibnizHom (hsR n)
    rw [LeftLeibnizIdeal.map_idealBracket_of_surjective hsurj, hder, hmap_eq s, hmap_eq n] at hm
    exact hm

/-- `SemidirectSl2Q` belongs to the extension closure `E(q min-◁)` via the subnormal series
`⊥ ◁ idealH ◁ SemidirectSl2Q`. -/
theorem extClass_semidirectSl2Q :
    ExtClass ℚ (fun (L : Type) _ _ => IsQuasiArtinian ℚ L) SemidirectSl2Q := by
  rw [extClass_def]
  let H : Fin 3 → LeftLeibnizSubalgebra ℚ SemidirectSl2Q :=
    ![⊥, SemidirectSl2Q.idealH.toLeftLeibnizSubalgebra, ⊤]
  refine ⟨2, H, rfl, rfl, fun i => ?_⟩
  fin_cases i
  · have hle : H 0 ≤ H 1 := bot_le
    have hl : ∀ x ∈ H 0, ∀ y ∈ H 1, ⁅x, y⁆ ∈ H 0 := by
      intro x hx _ _
      rw [show H 0 = ⊥ from rfl, LeftLeibnizSubalgebra.mem_bot] at hx
      rw [hx, LeftLeibnizRing.zero_lie]
      exact zero_mem _
    have hr : ∀ x ∈ H 1, ∀ y ∈ H 0, ⁅x, y⁆ ∈ H 0 := by
      intro _ _ y hy
      rw [show H 0 = ⊥ from rfl, LeftLeibnizSubalgebra.mem_bot] at hy
      rw [hy, LeftLeibnizRing.lie_zero]
      exact zero_mem _
    refine ⟨hle, hl, hr, ?_⟩
    have hbot : subalgebraIdealOfLe ℚ hle hl hr = ⊥ := by
      ext x
      rw [mem_subalgebraIdealOfLe, LeftLeibnizIdeal.mem_bot]
      exact LeftLeibnizSubalgebra.mem_bot.trans ZeroMemClass.coe_eq_zero
    rw [hbot]
    let eH : LeibnizEquiv ℚ SemidirectSl2Q.idealH ↥(H 1) :=
      { toLinearEquiv :=
          { toFun := fun x => ⟨x.1, x.2⟩
            invFun := fun x => ⟨x.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_lie' := fun _ _ => rfl }
    exact isQuasiArtinian_of_leibnizEquiv
      (eH.trans LeftLeibnizIdeal.quotEquivOfBot.symm)
      SemidirectSl2Q.isQuasiArtinian_idealH
  · have hle : H 1 ≤ H 2 := le_top
    have hl : ∀ x ∈ H 1, ∀ y ∈ H 2, ⁅x, y⁆ ∈ H 1 :=
      fun _ hx _ _ => SemidirectSl2Q.idealH.lie_mem_left hx
    have hr : ∀ x ∈ H 2, ∀ y ∈ H 1, ⁅x, y⁆ ∈ H 1 :=
      fun _ _ _ hy => SemidirectSl2Q.idealH.lie_mem_right hy
    refine ⟨hle, hl, hr, ?_⟩
    let J := subalgebraIdealOfLe ℚ hle hl hr
    let fwdHom : LeibnizHom ℚ SemidirectSl2Q (↥(H 2) ⧸ J) :=
      { toFun := fun x => J.mkQ ⟨x, trivial⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun _ _ => rfl }
    let fwd : LeibnizHom ℚ (SemidirectSl2Q ⧸ SemidirectSl2Q.idealH) (↥(H 2) ⧸ J) :=
      SemidirectSl2Q.idealH.liftQ fwdHom fun x hx => by
        rw [LeibnizHom.mem_ker]
        change J.mkQ ⟨x, trivial⟩ = 0
        rw [J.mkQ_eq_zero_iff, mem_subalgebraIdealOfLe]
        exact hx
    let invHom : LeibnizHom ℚ ↥(H 2) (SemidirectSl2Q ⧸ SemidirectSl2Q.idealH) :=
      { toFun := fun x => SemidirectSl2Q.idealH.mkQ x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun _ _ => rfl }
    let inv : LeibnizHom ℚ (↥(H 2) ⧸ J) (SemidirectSl2Q ⧸ SemidirectSl2Q.idealH) :=
      J.liftQ invHom fun x hx => by
        rw [LeibnizHom.mem_ker]
        change SemidirectSl2Q.idealH.mkQ x.1 = 0
        rw [SemidirectSl2Q.idealH.mkQ_eq_zero_iff]
        exact (mem_subalgebraIdealOfLe ℚ hle).mp hx
    let eQ : LeibnizEquiv ℚ (SemidirectSl2Q ⧸ SemidirectSl2Q.idealH) (↥(H 2) ⧸ J) :=
      { toLinearEquiv :=
          { toLinearMap := fwd.toLinearMap
            invFun := inv
            left_inv := fun q => by
              induction q using Submodule.Quotient.induction_on with | _ x => rfl
            right_inv := fun q => by
              induction q using Submodule.Quotient.induction_on with | _ x => rfl }
        map_lie' := fwd.map_lie }
    exact isQuasiArtinian_of_leibnizEquiv eQ SemidirectSl2Q.isQuasiArtinian_quotientIdealH

/-- The class of quasi-Artinian left Leibniz `ℚ`-algebras is not `E`-closed. -/
theorem not_isEClosed_isQuasiArtinian :
    ¬ IsEClosed ℚ (fun (L : Type) _ _ => IsQuasiArtinian ℚ L) := by
  intro hE
  have hmem :=
    ((isEClosed_def ℚ (fun (L : Type) _ _ => IsQuasiArtinian ℚ L)).mp hE SemidirectSl2Q).mp
      extClass_semidirectSl2Q
  exact SemidirectSl2Q.not_isQuasiArtinian hmem

/-- Refutation of the unguarded extension claim for Artinian quotients: there exists a left
Leibniz `ℚ`-algebra `L` with a two-sided ideal `I` such that `L ⧸ I` is Artinian while `L` fails
to be quasi-Artinian. -/
theorem remark32_3_refuted :
    ∃ (L : Type) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra ℚ L)
      (I : LeftLeibnizIdeal ℚ L),
      IsArtinianLeibniz ℚ (L ⧸ I) ∧ ¬ IsQuasiArtinian ℚ L :=
  ⟨SemidirectSl2Q, inferInstance, inferInstance, SemidirectSl2Q.idealH,
    SemidirectSl2Q.isArtinianLeibniz_quotientIdealH, SemidirectSl2Q.not_isQuasiArtinian⟩

end Remark37RefutationsAndClosure

end Papers.arxiv_2605_29865
