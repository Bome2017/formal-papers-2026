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

public import Papers.arxiv_2605_29865.SubidealsAndSocle
public import Mathlib.Algebra.Lie.Classical
import Mathlib.Tactic.FinCases

/-!
# Split Non-Lie Semisimple Socle Witness `sl₂(ℚ) ⋉ ℚ²` (Definition 5.4)

Formalization of the genuine non-Lie split semisimple left Leibniz algebra
`Sl2SemiDirectQ2 := sl₂(ℚ) ⋉ ℚ²` witnessing the faithful Definition 5.4 socle `S₁ + S₂ = ⊤`
contrasted with the proper total ideal socle `sSup {M | IsAtom M} = Leib(L) ≠ ⊤` in Tcheka,
Biyogmam, Bogmis, and Mbatchou, *Descending Chain Conditions on Leibniz Algebras*
(`arXiv:2605.29865`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_29865

open LeftLeibnizAlgebra LeftLeibnizIdeal

section SocleWitness

/-- Genuine non-Lie split semisimple left Leibniz algebra `sl₂(ℚ) ⋉ ℚ²` with bracket
`⁅(a, v), (b, w)⁆ = (⁅a, b⁆, a *ᵥ w)`. Serves as an unconditional witness for Definition 5.4:
its Leibniz kernel `ℚ²` is nonzero and minimal, it is Leibniz-simple (`IsSimpleLeibniz`) and
semisimple (`IsSemisimple`) without being ideal-simple (`¬ IsSimple`), its Definition 5.4 socle
`leibnizSocle ℚ Sl2SemiDirectQ2 sl2Subalg` equals `⊤`, while its total ideal socle
`sSup {M | IsAtom M}` is strictly `leibnizKernelIdeal ≠ ⊤`. -/
@[ext]
structure Sl2SemiDirectQ2 where
  /-- The `sl₂(ℚ)` Lie complement component. -/
  lie : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ
  /-- The `ℚ²` Leibniz-kernel module component. -/
  vec : Fin 2 → ℚ

namespace Sl2SemiDirectQ2

instance : LeftLeibnizRing Sl2SemiDirectQ2 where
  zero := ⟨0, 0⟩
  add x y := ⟨x.lie + y.lie, x.vec + y.vec⟩
  neg x := ⟨-x.lie, -x.vec⟩
  sub x y := ⟨x.lie - y.lie, x.vec - y.vec⟩
  nsmul n x := ⟨n • x.lie, n • x.vec⟩
  zsmul n x := ⟨n • x.lie, n • x.vec⟩
  bracket x y := ⟨⁅x.lie, y.lie⁆, x.lie.1.mulVec y.vec⟩
  add_assoc a b c := Sl2SemiDirectQ2.ext (add_assoc a.lie b.lie c.lie) (add_assoc a.vec b.vec c.vec)
  zero_add a := Sl2SemiDirectQ2.ext (zero_add a.lie) (zero_add a.vec)
  add_zero a := Sl2SemiDirectQ2.ext (add_zero a.lie) (add_zero a.vec)
  nsmul_zero a := Sl2SemiDirectQ2.ext (zero_nsmul a.lie) (zero_nsmul a.vec)
  nsmul_succ n a := Sl2SemiDirectQ2.ext (succ_nsmul a.lie n) (succ_nsmul a.vec n)
  zsmul_zero' a := Sl2SemiDirectQ2.ext (zero_zsmul a.lie) (zero_zsmul a.vec)
  zsmul_succ' n a := Sl2SemiDirectQ2.ext
    (by change ((n : ℤ) + 1) • a.lie = (n : ℤ) • a.lie + a.lie; rw [add_zsmul, one_zsmul])
    (by change ((n : ℤ) + 1) • a.vec = (n : ℤ) • a.vec + a.vec; rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := Sl2SemiDirectQ2.ext (negSucc_zsmul a.lie n) (negSucc_zsmul a.vec n)
  sub_eq_add_neg a b := Sl2SemiDirectQ2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := Sl2SemiDirectQ2.ext (neg_add_cancel a.lie) (neg_add_cancel a.vec)
  add_comm a b := Sl2SemiDirectQ2.ext (add_comm a.lie b.lie) (add_comm a.vec b.vec)
  add_lie x y z :=
    Sl2SemiDirectQ2.ext (_root_.add_lie x.lie y.lie z.lie) (Matrix.add_mulVec x.lie.1 y.lie.1 z.vec)
  lie_add x y z :=
    Sl2SemiDirectQ2.ext (_root_.lie_add x.lie y.lie z.lie) (Matrix.mulVec_add x.lie.1 y.vec z.vec)
  leibniz_lie x y z := Sl2SemiDirectQ2.ext (_root_.leibniz_lie x.lie y.lie z.lie) <| by
    change x.lie.1.mulVec (y.lie.1.mulVec z.vec) =
      ⁅x.lie, y.lie⁆.1.mulVec z.vec + y.lie.1.mulVec (x.lie.1.mulVec z.vec)
    rw [LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, sub_add_cancel]

instance : LeftLeibnizAlgebra ℚ Sl2SemiDirectQ2 where
  smul q x := ⟨q • x.lie, q • x.vec⟩
  one_smul a := Sl2SemiDirectQ2.ext (one_smul ℚ a.lie) (one_smul ℚ a.vec)
  mul_smul r s a := Sl2SemiDirectQ2.ext (mul_smul r s a.lie) (mul_smul r s a.vec)
  smul_zero r := Sl2SemiDirectQ2.ext (smul_zero r) (smul_zero r)
  smul_add r a b := Sl2SemiDirectQ2.ext (smul_add r a.lie b.lie) (smul_add r a.vec b.vec)
  add_smul r s a := Sl2SemiDirectQ2.ext (add_smul r s a.lie) (add_smul r s a.vec)
  zero_smul a := Sl2SemiDirectQ2.ext (zero_smul ℚ a.lie) (zero_smul ℚ a.vec)
  smul_lie q x y :=
    Sl2SemiDirectQ2.ext (_root_.smul_lie q x.lie y.lie) (Matrix.smul_mulVec q x.lie.1 y.vec)
  lie_smul q x y :=
    Sl2SemiDirectQ2.ext (_root_.lie_smul q x.lie y.lie) (Matrix.mulVec_smul x.lie.1 q y.vec)

private def matE := LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℚ)
private def matF := LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℚ)
private def matH := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℚ)
private def elemE : Sl2SemiDirectQ2 := ⟨matE, 0⟩
private def elemF : Sl2SemiDirectQ2 := ⟨matF, 0⟩
private def elemH : Sl2SemiDirectQ2 := ⟨matH, 0⟩
private def elemV0 : Sl2SemiDirectQ2 := ⟨0, (![1, 0] : Fin 2 → ℚ)⟩
private def elemV1 : Sl2SemiDirectQ2 := ⟨0, (![0, 1] : Fin 2 → ℚ)⟩

private theorem mat_trace_zero (a : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :
    a.1 1 1 = -a.1 0 0 := by
  have ht : Matrix.trace a.1 = 0 := a.2
  rw [Matrix.trace, Fin.sum_univ_two] at ht; simp only [Matrix.diag_apply] at ht; linarith

private theorem decomp (x : Sl2SemiDirectQ2) :
    x = x.lie.1 0 0 • elemH + x.lie.1 0 1 • elemE + x.lie.1 1 0 • elemF +
      x.vec 0 • elemV0 + x.vec 1 • elemV1 := by
  have htr := mat_trace_zero x.lie
  refine Sl2SemiDirectQ2.ext (Subtype.ext ?_) ?_
  · ext i j; change x.lie.1 i j = (x.lie.1 0 0 • matH.1 + x.lie.1 0 1 • matE.1 +
      x.lie.1 1 0 • matF.1 + x.vec 0 • (0 : Matrix (Fin 2) (Fin 2) ℚ) +
      x.vec 1 • (0 : Matrix (Fin 2) (Fin 2) ℚ)) i j
    fin_cases i <;> fin_cases j <;> simp [matH, matE, matF, LieAlgebra.SpecialLinear.val_single,
      LieAlgebra.SpecialLinear.val_singleSubSingle, htr]
  · ext i; change x.vec i = (x.lie.1 0 0 • (0 : Fin 2 → ℚ) + x.lie.1 0 1 • (0 : Fin 2 → ℚ) +
      x.lie.1 1 0 • (0 : Fin 2 → ℚ) + x.vec 0 • (![1, 0] : Fin 2 → ℚ) +
      x.vec 1 • (![0, 1] : Fin 2 → ℚ)) i; fin_cases i <;> simp

private theorem bracket_E_F : ⁅elemE, elemF⁆ = elemH := by
  refine Sl2SemiDirectQ2.ext (Subtype.ext ?_) (Matrix.mulVec_zero matE.1)
  ext i j; change (matE.1 * matF.1 - matF.1 * matE.1) i j = matH.1 i j
  fin_cases i <;> fin_cases j <;> simp [matE, matF, matH, LieAlgebra.SpecialLinear.val_single,
    LieAlgebra.SpecialLinear.val_singleSubSingle]
private theorem bracket_F_E : ⁅elemF, elemE⁆ = -elemH :=
  bracket_E_F ▸ Sl2SemiDirectQ2.ext (lie_skew matF matE).symm
    (by change matF.1.mulVec 0 = -(matE.1.mulVec 0); simp)
private theorem bracket_H_E : ⁅elemH, elemE⁆ = (2 : ℚ) • elemE := by
  refine Sl2SemiDirectQ2.ext (Subtype.ext ?_) (by change matH.1.mulVec 0 = (2 : ℚ) • 0; simp)
  ext i j; change (matH.1 * matE.1 - matE.1 * matH.1) i j = ((2 : ℚ) • matE.1) i j
  fin_cases i <;> fin_cases j <;> simp [matE, matH, LieAlgebra.SpecialLinear.val_single,
    LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.mul_apply]; norm_num
private theorem bracket_H_F : ⁅elemH, elemF⁆ = (-2 : ℚ) • elemF := by
  refine Sl2SemiDirectQ2.ext (Subtype.ext ?_) (by change matH.1.mulVec 0 = (-2 : ℚ) • 0; simp)
  ext i j; change (matH.1 * matF.1 - matF.1 * matH.1) i j = ((-2 : ℚ) • matF.1) i j
  fin_cases i <;> fin_cases j <;> simp [matF, matH, LieAlgebra.SpecialLinear.val_single,
    LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.mul_apply]; norm_num
private theorem bracket_H_vec (v : Fin 2 → ℚ) :
    ⁅elemH, (⟨0, v⟩ : Sl2SemiDirectQ2)⁆ = ⟨0, (![v 0, -v 1] : Fin 2 → ℚ)⟩ := by
  refine Sl2SemiDirectQ2.ext (lie_zero matH) ?_
  ext i; change (matH.1.mulVec v) i = (![v 0, -v 1] : Fin 2 → ℚ) i
  fin_cases i <;>
    simp [matH, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.mulVec, dotProduct]
private theorem bracket_E_vec (v : Fin 2 → ℚ) :
    ⁅elemE, (⟨0, v⟩ : Sl2SemiDirectQ2)⁆ = v 1 • elemV0 := by
  refine Sl2SemiDirectQ2.ext (by change ⁅matE, 0⁆ = v 1 • 0; simp) ?_
  ext i; change (matE.1.mulVec v) i = (v 1 • (![1, 0] : Fin 2 → ℚ)) i
  fin_cases i <;> simp [matE, LieAlgebra.SpecialLinear.val_single, Matrix.mulVec, dotProduct]
private theorem bracket_F_vec (v : Fin 2 → ℚ) :
    ⁅elemF, (⟨0, v⟩ : Sl2SemiDirectQ2)⁆ = v 0 • elemV1 := by
  refine Sl2SemiDirectQ2.ext (by change ⁅matF, 0⁆ = v 0 • 0; simp) ?_
  ext i; change (matF.1.mulVec v) i = (v 0 • (![0, 1] : Fin 2 → ℚ)) i
  fin_cases i <;> simp [matF, LieAlgebra.SpecialLinear.val_single, Matrix.mulVec, dotProduct]
private theorem bracket_x_E_E (x : Sl2SemiDirectQ2) :
    ⁅⁅x, elemE⁆, elemE⁆ = (-2 * x.lie.1 1 0) • elemE := by
  have htr := mat_trace_zero x.lie
  refine Sl2SemiDirectQ2.ext (Subtype.ext ?_)
    (by change ⁅x, elemE⁆.lie.1.mulVec 0 = (-2 * x.lie.1 1 0) • 0; simp)
  ext i j; change ((x.lie.1 * matE.1 - matE.1 * x.lie.1) * matE.1 -
    matE.1 * (x.lie.1 * matE.1 - matE.1 * x.lie.1)) i j = ((-2 * x.lie.1 1 0) • matE.1) i j
  fin_cases i <;> fin_cases j <;>
    simp [matE, LieAlgebra.SpecialLinear.val_single, Matrix.mul_apply, htr]; ring
private theorem bracket_x_F_F (x : Sl2SemiDirectQ2) :
    ⁅⁅x, elemF⁆, elemF⁆ = (-2 * x.lie.1 0 1) • elemF := by
  have htr := mat_trace_zero x.lie
  refine Sl2SemiDirectQ2.ext (Subtype.ext ?_)
    (by change ⁅x, elemF⁆.lie.1.mulVec 0 = (-2 * x.lie.1 0 1) • 0; simp)
  ext i j; change ((x.lie.1 * matF.1 - matF.1 * x.lie.1) * matF.1 -
    matF.1 * (x.lie.1 * matF.1 - matF.1 * x.lie.1)) i j = ((-2 * x.lie.1 0 1) • matF.1) i j
  fin_cases i <;> fin_cases j <;>
    simp [matF, LieAlgebra.SpecialLinear.val_single, Matrix.mul_apply, htr]; ring
private theorem bracket_x_E_of_diag (x : Sl2SemiDirectQ2) (hc : x.lie.1 1 0 = 0) :
    ⁅x, elemE⁆ = (2 * x.lie.1 0 0) • elemE := by
  have htr := mat_trace_zero x.lie
  refine Sl2SemiDirectQ2.ext (Subtype.ext ?_)
    (by change x.lie.1.mulVec 0 = (2 * x.lie.1 0 0) • 0; simp)
  ext i j; change (x.lie.1 * matE.1 - matE.1 * x.lie.1) i j = ((2 * x.lie.1 0 0) • matE.1) i j
  fin_cases i <;> fin_cases j <;>
    simp [matE, LieAlgebra.SpecialLinear.val_single, Matrix.mul_apply, htr, hc]; ring

/-- Membership characterization of `Leib(sl₂(ℚ) ⋉ ℚ²)`: `x ∈ Leib` iff `x.lie = 0`. -/
theorem mem_leibnizKernelIdeal_iff (x : Sl2SemiDirectQ2) :
    x ∈ leibnizKernelIdeal ℚ Sl2SemiDirectQ2 ↔ x.lie = 0 := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · let K : Submodule ℚ Sl2SemiDirectQ2 :=
      { carrier := {y | y.lie = 0}, zero_mem' := rfl
        add_mem' := fun {a b} (ha : a.lie = 0) (hb : b.lie = 0) => by
          change a.lie + b.lie = 0; rw [ha, hb, add_zero]
        smul_mem' := fun q {a} (ha : a.lie = 0) => by change q • a.lie = 0; rw [ha, smul_zero] }
    exact (show (leibnizKernelIdeal ℚ Sl2SemiDirectQ2).toSubmodule ≤ K by
      rw [leibnizKernelIdeal_toSubmodule, leibnizKernel_def, Submodule.span_le]
      rintro _ ⟨y, rfl⟩; exact lie_self y.lie) hx
  · let u : Sl2SemiDirectQ2 := ⟨matH, (![x.vec 0, -x.vec 1] : Fin 2 → ℚ)⟩
    have hsq : ⁅u, u⁆ = x := by
      refine Sl2SemiDirectQ2.ext (by change ⁅matH, matH⁆ = x.lie; rw [hx, lie_self]) ?_
      ext i; change (matH.1.mulVec (![x.vec 0, -x.vec 1] : Fin 2 → ℚ)) i = x.vec i
      fin_cases i <;>
        simp [matH, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.mulVec, dotProduct]
    exact hsq ▸ lie_self_mem_leibnizKernel u

/-- Exact identification of `Leib(sl₂(ℚ) ⋉ ℚ²)` as `{x | x.lie = 0}`, and `Leib ≠ ⊥`. -/
theorem leibnizKernelIdeal_eq :
    (leibnizKernelIdeal ℚ Sl2SemiDirectQ2 : Set Sl2SemiDirectQ2) = {x | x.lie = 0} ∧
      leibnizKernelIdeal ℚ Sl2SemiDirectQ2 ≠ ⊥ := by
  refine ⟨Set.ext mem_leibnizKernelIdeal_iff, fun hbot => ?_⟩
  have h0 : elemV0.vec 0 = (0 : Sl2SemiDirectQ2).vec 0 := congrArg (fun x => x.vec 0)
    (LeftLeibnizIdeal.mem_bot.mp (hbot ▸ (mem_leibnizKernelIdeal_iff elemV0).mpr rfl))
  change (1 : ℚ) = 0 at h0; norm_num at h0

private theorem smul_mem_cancel {I : LeftLeibnizIdeal ℚ Sl2SemiDirectQ2} {c : ℚ}
    {x : Sl2SemiDirectQ2} (hc : c ≠ 0) (h : c • x ∈ I) : x ∈ I := by
  have h' : c⁻¹ • (c • x) ∈ I := SMulMemClass.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'

/-- Complete ideal classification of `sl₂(ℚ) ⋉ ℚ²`: only `⊥`, `Leib`, and `⊤`. -/
theorem ideal_classification (I : LeftLeibnizIdeal ℚ Sl2SemiDirectQ2) :
    I = ⊥ ∨ I = leibnizKernelIdeal ℚ Sl2SemiDirectQ2 ∨ I = ⊤ := by
  by_cases hlie : ∃ x ∈ I, x.lie ≠ 0
  · rcases hlie with ⟨x, hxI, hxne⟩
    have hEF : elemE ∈ I ∨ elemF ∈ I := by
      by_cases hc : x.lie.1 1 0 ≠ 0
      · exact Or.inl <| smul_mem_cancel (mul_ne_zero (by norm_num) hc) <|
          bracket_x_E_E x ▸ I.lie_mem_left (I.lie_mem_left hxI)
      · push Not at hc
        by_cases hb : x.lie.1 0 1 ≠ 0
        · exact Or.inr <| smul_mem_cancel (mul_ne_zero (by norm_num) hb) <|
            bracket_x_F_F x ▸ I.lie_mem_left (I.lie_mem_left hxI)
        · push Not at hb
          have hd : x.lie.1 0 0 ≠ 0 := fun hd0 => hxne <| Subtype.ext <| by
            have htr := mat_trace_zero x.lie
            ext i j; fin_cases i <;> fin_cases j <;> simp [hd0, hb, hc, htr]
          exact Or.inl <| smul_mem_cancel (mul_ne_zero (by norm_num) hd) <|
            bracket_x_E_of_diag x hc ▸ I.lie_mem_left hxI
    have hHEF : elemH ∈ I ∧ elemE ∈ I ∧ elemF ∈ I := by
      rcases hEF with hE | hF
      · have hH : elemH ∈ I := bracket_E_F ▸ I.lie_mem_left hE
        exact ⟨hH, hE, smul_mem_cancel (by norm_num) (bracket_H_F ▸ I.lie_mem_left hH)⟩
      · have hH : elemH ∈ I := neg_neg elemH ▸ neg_mem (bracket_F_E ▸ I.lie_mem_left hF)
        exact ⟨hH, smul_mem_cancel (by norm_num) (bracket_H_E ▸ I.lie_mem_left hH), hF⟩
    have hV0 : elemV0 ∈ I :=
      (by simpa [elemV0] using bracket_H_vec (![1, 0] : Fin 2 → ℚ) : ⁅elemH, elemV0⁆ = elemV0) ▸
        I.lie_mem_left hHEF.1
    have hV1 : elemV1 ∈ I := by
      have h1 : ⁅elemH, elemV1⁆ = -elemV1 :=
        (bracket_H_vec (![0, 1] : Fin 2 → ℚ)).trans <|
          Sl2SemiDirectQ2.ext neg_zero.symm (by
            ext i
            change (![(0 : ℚ), -1] : Fin 2 → ℚ) i = -(elemV1.vec i)
            fin_cases i <;> simp [elemV1])
      exact neg_neg elemV1 ▸ neg_mem (h1 ▸ I.lie_mem_left hHEF.1)
    exact Or.inr <| Or.inr <| eq_top_iff.mpr fun z _ => decomp z ▸ add_mem (add_mem (add_mem
      (add_mem (SMulMemClass.smul_mem _ hHEF.1) (SMulMemClass.smul_mem _ hHEF.2.1))
      (SMulMemClass.smul_mem _ hHEF.2.2)) (SMulMemClass.smul_mem _ hV0))
      (SMulMemClass.smul_mem _ hV1)
  · push Not at hlie
    by_cases hvec : ∃ x ∈ I, x.vec ≠ 0
    · rcases hvec with ⟨x, hxI, hvne⟩
      have hx0 : x = ⟨0, x.vec⟩ := Sl2SemiDirectQ2.ext (hlie x hxI) rfl
      have hV01 : elemV0 ∈ I ∧ elemV1 ∈ I := by
        by_cases hv0 : x.vec 0 ≠ 0
        · have hV1 : elemV1 ∈ I :=
            smul_mem_cancel hv0 (bracket_F_vec x.vec ▸ hx0 ▸ I.lie_mem_right hxI)
          exact ⟨(by simpa [elemV1] using bracket_E_vec (![0, 1] : Fin 2 → ℚ) :
            ⁅elemE, elemV1⁆ = elemV0) ▸ I.lie_mem_right hV1, hV1⟩
        · push Not at hv0
          have hv1 : x.vec 1 ≠ 0 := fun hv10 => hvne <| by ext i; fin_cases i <;> simp [hv0, hv10]
          have hV0 : elemV0 ∈ I :=
            smul_mem_cancel hv1 (bracket_E_vec x.vec ▸ hx0 ▸ I.lie_mem_right hxI)
          exact ⟨hV0, (by simpa [elemV0] using bracket_F_vec (![1, 0] : Fin 2 → ℚ) :
            ⁅elemF, elemV0⁆ = elemV1) ▸ I.lie_mem_right hV0⟩
      exact Or.inr <| Or.inl <| le_antisymm
        (fun y hy => (mem_leibnizKernelIdeal_iff y).mpr (hlie y hy)) fun y hy =>
        (by simpa [(mem_leibnizKernelIdeal_iff y).mp hy] using decomp y :
          y = y.vec 0 • elemV0 + y.vec 1 • elemV1) ▸
          add_mem (SMulMemClass.smul_mem _ hV01.1) (SMulMemClass.smul_mem _ hV01.2)
    · push Not at hvec
      exact Or.inl <| eq_bot_iff.mpr fun x hx =>
        LeftLeibnizIdeal.mem_bot.mpr (Sl2SemiDirectQ2.ext (hlie x hx) (hvec x hx))

private theorem elemH_notMem_leibnizKernel :
    elemH ∉ leibnizKernelIdeal ℚ Sl2SemiDirectQ2 := by
  rw [mem_leibnizKernelIdeal_iff]; intro h0
  have := congrArg (fun a : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ => a.1 0 0) h0
  simp [elemH, matH, LieAlgebra.SpecialLinear.val_singleSubSingle] at this

/-- `sl₂(ℚ) ⋉ ℚ²` is a simple left Leibniz algebra (`IsSimpleLeibniz`). -/
theorem isSimpleLeibniz : IsSimpleLeibniz ℚ Sl2SemiDirectQ2 := by
  rw [isSimpleLeibniz_def]
  refine ⟨fun hle => elemH_notMem_leibnizKernel (hle ?_), ideal_classification⟩
  rw [← idealBracket_top_top_eq_derivedIdeal, ← bracket_E_F]
  exact lie_mem_idealBracket (LeftLeibnizIdeal.mem_top elemE) (LeftLeibnizIdeal.mem_top elemF)

/-- `sl₂(ℚ) ⋉ ℚ²` is not ideal-simple (`¬ IsSimple`), as `Leib` is proper and nonzero. -/
theorem not_isSimple : ¬ IsSimple ℚ Sl2SemiDirectQ2 := fun hS => by
  rcases ((isSimple_def ℚ Sl2SemiDirectQ2).mp hS).2
      (leibnizKernelIdeal ℚ Sl2SemiDirectQ2) with hbot | htop
  · exact leibnizKernelIdeal_eq.2 hbot
  · exact elemH_notMem_leibnizKernel (htop.symm ▸ LeftLeibnizIdeal.mem_top elemH)

/-- `sl₂(ℚ) ⋉ ℚ²` is semisimple (`solvableRadical = leibnizKernelIdeal`). -/
theorem isSemisimple : IsSemisimple ℚ Sl2SemiDirectQ2 := by
  rw [isSemisimple_def]
  refine le_antisymm ?_ (le_solvableRadical_of_isSolvable isAbelian_leibnizKernelIdeal.isSolvable)
  rw [solvableRadical_def]
  refine sSup_le fun I hI => ?_
  rcases ideal_classification I with rfl | rfl | rfl
  · exact bot_le
  · exact le_rfl
  · exfalso
    have htop_der : LeftLeibnizAlgebra.derivedIdeal ℚ Sl2SemiDirectQ2 = ⊤ := by
      rcases ideal_classification (LeftLeibnizAlgebra.derivedIdeal ℚ Sl2SemiDirectQ2) with
          hbot | hker | htop
      · exact False.elim <| elemH_notMem_leibnizKernel <| (LeftLeibnizIdeal.mem_bot.mp <| hbot ▸
          (show elemH ∈ LeftLeibnizAlgebra.derivedIdeal ℚ Sl2SemiDirectQ2 by
            rw [← idealBracket_top_top_eq_derivedIdeal, ← bracket_E_F]
            exact lie_mem_idealBracket (LeftLeibnizIdeal.mem_top _)
              (LeftLeibnizIdeal.mem_top _))) ▸ zero_mem _
      · exact False.elim
          (((isSimpleLeibniz_def ℚ Sl2SemiDirectQ2).mp isSimpleLeibniz).1 (le_of_eq hker))
      · exact htop
    have hser : ∀ k : ℕ, LeftLeibnizAlgebra.derivedSeries ℚ Sl2SemiDirectQ2 k = ⊤ := fun k => by
      induction k with
      | zero => exact LeftLeibnizAlgebra.derivedSeries_zero
      | succ k ih =>
        rw [LeftLeibnizAlgebra.derivedSeries_succ, ih, idealBracket_top_top_eq_derivedIdeal,
          htop_der]
    rcases isSolvable_def.mp (isSolvable_of_surjective (f := (⊤ : LeftLeibnizIdeal ℚ _).incl)
        (fun x => ⟨⟨x, LeftLeibnizIdeal.mem_top x⟩, rfl⟩) hI) with ⟨k, hk⟩
    exact elemH_notMem_leibnizKernel <|
      (LeftLeibnizIdeal.mem_bot.mp ((hser k ▸ hk).symm ▸ LeftLeibnizIdeal.mem_top elemH)) ▸
        zero_mem _

/-- The Lie complement subalgebra `sl₂(ℚ) × {0}` inside `sl₂(ℚ) ⋉ ℚ²`. -/
def sl2Subalg : LeftLeibnizSubalgebra ℚ Sl2SemiDirectQ2 where
  toSubmodule :=
    { carrier := {x | x.vec = 0}, zero_mem' := rfl
      add_mem' := fun {a b} (ha : a.vec = 0) (hb : b.vec = 0) => by
        change a.vec + b.vec = 0; rw [ha, hb, add_zero]
      smul_mem' := fun q {a} (ha : a.vec = 0) => by change q • a.vec = 0; rw [ha, smul_zero] }
  lie_mem' := fun {x y} _ (hy : y.vec = 0) => by
    change x.lie.1.mulVec y.vec = 0; rw [hy, Matrix.mulVec_zero]

theorem mem_sl2Subalg_iff (x : Sl2SemiDirectQ2) : x ∈ sl2Subalg ↔ x.vec = 0 := by
  unfold sl2Subalg; rfl

/-- `sl2Subalg` is a submodule complement of `Leib(sl₂(ℚ) ⋉ ℚ²)`. -/
theorem isCompl_sl2Subalg :
    IsCompl sl2Subalg.toSubmodule (leibnizKernelIdeal ℚ Sl2SemiDirectQ2).toSubmodule := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun x ⟨hxA, hxK⟩ => (Submodule.mem_bot ℚ).mpr <|
      Sl2SemiDirectQ2.ext ((mem_leibnizKernelIdeal_iff x).mp hxK) ((mem_sl2Subalg_iff x).mp hxA),
    eq_top_iff.mpr fun x _ => Submodule.mem_sup.mpr ⟨⟨x.lie, 0⟩, (mem_sl2Subalg_iff _).mpr rfl,
      ⟨0, x.vec⟩, (mem_leibnizKernelIdeal_iff _).mpr rfl,
      Sl2SemiDirectQ2.ext (add_zero _) (zero_add _)⟩⟩

/-- In `sl₂(ℚ) ⋉ ℚ²`, the Definition 5.4 socle `leibnizSocle ℚ Sl2SemiDirectQ2 sl2Subalg`
equals `⊤`. -/
theorem leibnizSocle_eq_top : leibnizSocle ℚ Sl2SemiDirectQ2 sl2Subalg = ⊤ := by
  rw [leibnizSocle_eq_top_iff sl2Subalg isCompl_sl2Subalg]
  constructor
  · let proj : LeibnizHom ℚ Sl2SemiDirectQ2 (⊤ : LeftLeibnizIdeal ℚ ↥sl2Subalg) :=
      { toFun := fun x => ⟨⟨⟨x.lie, 0⟩, (mem_sl2Subalg_iff _).mpr rfl⟩, LeftLeibnizIdeal.mem_top _⟩
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (Sl2SemiDirectQ2.ext rfl (add_zero _).symm))
        map_smul' := fun _ _ =>
          Subtype.ext (Subtype.ext (Sl2SemiDirectQ2.ext rfl (smul_zero _).symm))
        map_lie' := fun x _ =>
          Subtype.ext (Subtype.ext (Sl2SemiDirectQ2.ext rfl (Matrix.mulVec_zero x.lie.1).symm)) }
    have hpid : ∀ u : (⊤ : LeftLeibnizIdeal ℚ ↥sl2Subalg), proj u.1.1 = u := fun u =>
      Subtype.ext (Subtype.ext (Sl2SemiDirectQ2.ext rfl ((mem_sl2Subalg_iff _).mp u.1.2).symm))
    have htop_simple : IsSimple ℚ (⊤ : LeftLeibnizIdeal ℚ ↥sl2Subalg) := by
      rw [isSimple_def]
      refine ⟨⟨proj elemH, 0, fun h => elemH_notMem_leibnizKernel <|
          (mem_leibnizKernelIdeal_iff elemH).mpr
            (congrArg (fun u : (⊤ : LeftLeibnizIdeal ℚ ↥sl2Subalg) => u.1.1.lie) h)⟩,
        fun J => ?_⟩
      rcases ideal_classification (J.comap proj) with hbot | hker | htop
      · exact Or.inl <| eq_bot_iff.mpr fun u hu => LeftLeibnizIdeal.mem_bot.mpr <| Subtype.ext <|
          Subtype.ext <| by
            have hu' : u.1.1 ∈ J.comap proj := by
              change proj u.1.1 ∈ J; rwa [hpid u]
            rw [hbot, LeftLeibnizIdeal.mem_bot] at hu'
            exact hu'
      · exact Or.inl <| eq_bot_iff.mpr fun u hu => LeftLeibnizIdeal.mem_bot.mpr <| Subtype.ext <|
          Subtype.ext <| Sl2SemiDirectQ2.ext ((mem_leibnizKernelIdeal_iff _).mp (by
            have hu' : u.1.1 ∈ J.comap proj := by
              change proj u.1.1 ∈ J; rwa [hpid u]
            rwa [hker] at hu'))
            ((mem_sl2Subalg_iff _).mp u.1.2)
      · exact Or.inr <| eq_top_iff.mpr fun u _ => by
          have hu' : u.1.1 ∈ J.comap proj := htop ▸ LeftLeibnizIdeal.mem_top u.1.1
          change proj u.1.1 ∈ J at hu'
          rwa [hpid u] at hu'
    exact eq_top_iff.mpr (le_sSup htop_simple)
  · refine le_antisymm (leibnizKernelSocle_le_leibnizKernelIdeal ℚ Sl2SemiDirectQ2) ?_
    rw [leibnizKernelSocle_def]
    refine le_sSup ⟨⟨leibnizKernelIdeal_eq.2, fun M hM => ?_⟩, le_rfl⟩
    rcases ideal_classification M with rfl | rfl | rfl
    · rfl
    · exact False.elim (lt_irrefl _ hM)
    · exact False.elim (not_lt_of_ge le_top hM)

/-- In `sl₂(ℚ) ⋉ ℚ²`, the naive total ideal socle `sSup {M | IsAtom M}` does not equal `⊤`. -/
theorem sSup_isAtom_ne_top :
    sSup {M : LeftLeibnizIdeal ℚ Sl2SemiDirectQ2 | IsAtom M} ≠ ⊤ := fun htop => by
  have hle : sSup {M : LeftLeibnizIdeal ℚ Sl2SemiDirectQ2 | IsAtom M} ≤
      leibnizKernelIdeal ℚ Sl2SemiDirectQ2 := sSup_le fun M hM => by
    rcases ideal_classification M with rfl | rfl | rfl
    · exact False.elim (hM.1 rfl)
    · exact le_rfl
    · exact False.elim <| leibnizKernelIdeal_eq.2 <| hM.2 _ <| lt_of_le_of_ne le_top fun heq =>
        elemH_notMem_leibnizKernel (heq.symm ▸ LeftLeibnizIdeal.mem_top elemH)
  exact elemH_notMem_leibnizKernel ((htop ▸ hle) (LeftLeibnizIdeal.mem_top elemH))

end Sl2SemiDirectQ2

end SocleWitness

end Papers.arxiv_2605_29865
