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

public import Papers.arxiv_2605_29865.ExtensionsAndMinAbelian
public import TauCeti.Algebra.Lie.Sl2.Basic
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Concrete Examples and Proposition 4.1 Strictness Witness

This module formalizes Examples 3.11 and 3.12 (including faithful refutations of their
erroneous simplicity claims for the 2-dimensional ideal `I`) and the strictness witness for
Proposition 4.1 from Sections 3 and 4 of Tcheka, Biyogmam, Bogmis, and Mbatchou,
*Descending Chain Conditions on Leibniz Algebras* (`arXiv:2605.29865`):

- **Example 3.11** (`example311Raw_not_leftLeibniz`, `Example311LeftLeibniz`,
  `Example311LeftLeibniz.idealI`, `example311_idealI_not_isSimple`,
  `Example311LeftLeibniz.isArtinianLeibniz`, `Example311LeftLeibniz.isQuasiArtinian`):
  demonstrates that the raw right-Leibniz bracket `[e_3, e_3] = e_4, [e_4, e_3] = e_5` violates
  the left Leibniz identity; constructs the 6-dimensional left Leibniz algebra
  (`[e_2, e_2] = e_1, [e_3, e_3] = e_4, [e_3, e_4] = e_5, [e_3, e_5] = e_6`), proving it is both
  Artinian and quasi-Artinian while refuting the paper's claim that `I = span {e_1, e_2}` is
  simple.
- **Example 3.12** (`example312Raw_not_leftLeibniz`, `Example312Symmetrized`,
  `Example312Symmetrized.idealI`, `example312_idealI_not_isSimple`,
  `Example312Symmetrized.not_isArtinianLeibniz`, `Example312Symmetrized.isQuasiArtinian`):
  demonstrates that the raw un-symmetrized bracket violates the left Leibniz identity; constructs
  the infinite-dimensional skew-symmetrized algebra on `ℕ →₀ ℚ`, proving it is quasi-Artinian
  via Theorem 3.9(2) while failing to be Artinian and refuting the paper's claim that
  `I = span {e_1, e_2}` is simple.
- **Proposition 4.1 (strictness)** (`DirectSumSl2`, `not_isArtinianLeibniz_directSumSl2`,
  `quotMinSolvable_directSumSl2`, `exists_quotMinSolvable_not_isArtinianLeibniz`): over any field
  `K` of characteristic different from `2`, the countable direct sum `⨁_{n ∈ ℕ} sl_2(K)` has all
  quotients satisfying the minimal condition on solvable ideals without being Artinian.
-/

public section

namespace Papers.arxiv_2605_29865

open LeftLeibnizAlgebra LeftLeibnizIdeal

universe u

/-! ### Example 3.11: raw violation, 6D left Leibniz algebra, and non-simple ideal -/

section Example311

/-- Raw bracket `[e_2, e_2] = e_1, [e_3, e_3] = e_4, [e_4, e_3] = e_5, [e_5, e_3] = e_6`. -/
def example311RawBracket (x y : Fin 6 → ℚ) : Fin 6 → ℚ :=
  ![x 1 * y 1, 0, 0, x 2 * y 2, x 3 * y 2, x 4 * y 2]

/-- The raw bracket violates the left Leibniz identity on `(e_3, e_3, e_3)`. -/
theorem example311Raw_not_leftLeibniz :
    let e3 : Fin 6 → ℚ := ![0, 0, 1, 0, 0, 0]
    example311RawBracket e3 (example311RawBracket e3 e3) ≠
      example311RawBracket (example311RawBracket e3 e3) e3 +
      example311RawBracket e3 (example311RawBracket e3 e3) := by
  intro e3 h
  have h4 := congrFun h 4
  norm_num [e3, example311RawBracket] at h4

/-- 6-dimensional left Leibniz `ℚ`-algebra with `[e_2, e_2] = e_1, [e_3, e_3] = e_4,
[e_3, e_4] = e_5, [e_3, e_5] = e_6`. -/
@[ext]
structure Example311LeftLeibniz where
  /-- Coordinate vector in `Fin 6 → ℚ`. -/
  coords : Fin 6 → ℚ

namespace Example311LeftLeibniz

instance instZero : Zero Example311LeftLeibniz := ⟨⟨0⟩⟩
instance instAdd : Add Example311LeftLeibniz := ⟨fun x y => ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg Example311LeftLeibniz := ⟨fun x => ⟨-x.coords⟩⟩
instance instSub : Sub Example311LeftLeibniz := ⟨fun x y => ⟨x.coords - y.coords⟩⟩
instance instNSmul : SMul ℕ Example311LeftLeibniz := ⟨fun n x => ⟨n • x.coords⟩⟩
instance instZSmul : SMul ℤ Example311LeftLeibniz := ⟨fun z x => ⟨z • x.coords⟩⟩
instance instQSmul : SMul ℚ Example311LeftLeibniz := ⟨fun r x => ⟨r • x.coords⟩⟩

instance instInhabited : Inhabited Example311LeftLeibniz := ⟨0⟩

@[simp] theorem zero_coords : (0 : Example311LeftLeibniz).coords = 0 := rfl
@[simp] theorem add_coords (x y : Example311LeftLeibniz) :
    (x + y).coords = x.coords + y.coords := rfl
@[simp] theorem neg_coords (x : Example311LeftLeibniz) : (-x).coords = -x.coords := rfl
@[simp] theorem sub_coords (x y : Example311LeftLeibniz) :
    (x - y).coords = x.coords - y.coords := rfl
@[simp] theorem smul_coords (r : ℚ) (x : Example311LeftLeibniz) :
    (r • x).coords = r • x.coords := rfl

instance instAddCommGroup : AddCommGroup Example311LeftLeibniz where
  add_assoc a b c := by apply Example311LeftLeibniz.ext; exact add_assoc _ _ _
  zero_add a := by apply Example311LeftLeibniz.ext; exact zero_add _
  add_zero a := by apply Example311LeftLeibniz.ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero x := by apply Example311LeftLeibniz.ext; exact zero_nsmul _
  nsmul_succ n x := by apply Example311LeftLeibniz.ext; exact succ_nsmul x.coords n
  zsmul := (· • ·)
  zsmul_zero' x := by apply Example311LeftLeibniz.ext; exact zero_zsmul _
  zsmul_succ' n x := by
    apply Example311LeftLeibniz.ext
    exact (add_zsmul x.coords (n : ℤ) 1).trans (by rw [one_zsmul]; rfl)
  zsmul_neg' n x := by apply Example311LeftLeibniz.ext; exact negSucc_zsmul x.coords n
  neg_add_cancel a := by apply Example311LeftLeibniz.ext; exact neg_add_cancel _
  add_comm a b := by apply Example311LeftLeibniz.ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply Example311LeftLeibniz.ext; exact sub_eq_add_neg _ _

instance instModule : Module ℚ Example311LeftLeibniz where
  one_smul x := by apply Example311LeftLeibniz.ext; exact one_smul ℚ x.coords
  mul_smul r s x := by apply Example311LeftLeibniz.ext; exact mul_smul r s x.coords
  smul_zero r := by apply Example311LeftLeibniz.ext; exact smul_zero r
  smul_add r x y := by
    apply Example311LeftLeibniz.ext
    exact smul_add r x.coords y.coords
  add_smul r s x := by apply Example311LeftLeibniz.ext; exact add_smul r s x.coords
  zero_smul x := by apply Example311LeftLeibniz.ext; exact zero_smul ℚ x.coords

instance instBracket : Bracket Example311LeftLeibniz Example311LeftLeibniz where
  bracket x y :=
    ⟨![x.coords 1 * y.coords 1, 0, 0, x.coords 2 * y.coords 2,
      x.coords 2 * y.coords 3, x.coords 2 * y.coords 4]⟩

instance instLeftLeibnizRing : LeftLeibnizRing Example311LeftLeibniz where
  add_lie x y z := by
    ext i
    fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_add x y z := by
    ext i
    fin_cases i <;> simp [Bracket.bracket] <;> ring
  leibniz_lie x y z := by
    ext i
    fin_cases i <;> simp [Bracket.bracket] <;> ring

instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra ℚ Example311LeftLeibniz where
  smul_lie r x y := by
    ext i
    fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_smul r x y := by
    ext i
    fin_cases i <;> simp [Bracket.bracket] <;> ring

/-- Linear equivalence between `Example311LeftLeibniz` and `Fin 6 → ℚ`. -/
def toFunLinearEquiv : Example311LeftLeibniz ≃ₗ[ℚ] (Fin 6 → ℚ) where
  toFun x := x.coords
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The 2-dimensional two-sided ideal `I = span {e_1, e_2}` inside `Example311LeftLeibniz`. -/
def idealI : LeftLeibnizIdeal ℚ Example311LeftLeibniz where
  toSubmodule :=
    { carrier := {x | ∀ i : Fin 6, 2 ≤ i.1 → x.coords i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
      smul_mem' := fun r {x} hx i hi => by simp [hx i hi] }
  lie_mem_left' := fun {x _} hx i hi => by
    fin_cases i
    · simp at hi
    · simp at hi
    · rfl
    · exact mul_eq_zero.mpr (Or.inl (hx 2 (by decide)))
    · exact mul_eq_zero.mpr (Or.inl (hx 2 (by decide)))
    · exact mul_eq_zero.mpr (Or.inl (hx 2 (by decide)))
  lie_mem_right' := fun {_ y} hy i hi => by
    fin_cases i
    · simp at hi
    · simp at hi
    · rfl
    · exact mul_eq_zero.mpr (Or.inr (hy 2 (by decide)))
    · exact mul_eq_zero.mpr (Or.inr (hy 3 (by decide)))
    · exact mul_eq_zero.mpr (Or.inr (hy 4 (by decide)))

@[simp] theorem mem_idealI (x : Example311LeftLeibniz) :
    x ∈ idealI ↔ ∀ i : Fin 6, 2 ≤ i.1 → x.coords i = 0 :=
  Iff.rfl

/-- `Example311LeftLeibniz` is finite-dimensional, hence Artinian. -/
theorem isArtinianLeibniz : IsArtinianLeibniz ℚ Example311LeftLeibniz := by
  have _ : FiniteDimensional ℚ Example311LeftLeibniz :=
    toFunLinearEquiv.symm.finiteDimensional
  exact isArtinianLeibniz_of_finiteDimensional ℚ Example311LeftLeibniz

/-- `Example311LeftLeibniz` is quasi-Artinian. -/
theorem isQuasiArtinian : IsQuasiArtinian ℚ Example311LeftLeibniz :=
  isArtinianLeibniz.isQuasiArtinian

end Example311LeftLeibniz

/-- The two-sided ideal `I = span {e_1, e_2}` of `Example311LeftLeibniz` is not simple,
witnessed by the proper nonzero subideal `span {e_1}`. -/
theorem example311_idealI_not_isSimple :
    ¬ IsSimple ℚ Example311LeftLeibniz.idealI := by
  intro hS
  let K : LeftLeibnizIdeal ℚ Example311LeftLeibniz.idealI :=
    { toSubmodule :=
        { carrier := {x | x.1.coords 1 = 0}
          zero_mem' := rfl
          add_mem' := fun {x y} hx hy => by
            rw [Set.mem_ofPred_eq] at hx hy ⊢
            simp [hx, hy]
          smul_mem' := fun r {x} hx => by
            rw [Set.mem_ofPred_eq] at hx ⊢
            simp [hx] }
      lie_mem_left' := fun _ => rfl
      lie_mem_right' := fun _ => rfl }
  have hK : K = ⊥ ∨ K = ⊤ := ((isSimple_def ℚ Example311LeftLeibniz.idealI).mp hS).2 K
  let e1 : Example311LeftLeibniz.idealI :=
    ⟨⟨![1, 0, 0, 0, 0, 0]⟩, fun i hi => by fin_cases i <;> simp at hi <;> rfl⟩
  let e2 : Example311LeftLeibniz.idealI :=
    ⟨⟨![0, 1, 0, 0, 0, 0]⟩, fun i hi => by fin_cases i <;> simp at hi <;> rfl⟩
  rcases hK with hbot | htop
  · have he1 : e1 ∈ K := rfl
    rw [hbot, LeftLeibnizIdeal.mem_bot] at he1
    have h0 := congrArg (fun x : Example311LeftLeibniz.idealI => x.1.coords 0) he1
    norm_num [e1] at h0
  · have he2 : e2 ∈ K := by rw [htop]; trivial
    change e2.1.coords 1 = 0 at he2
    norm_num [e2] at he2

/-- The two-sided ideal `I = span {e_1, e_2}` of `Example311LeftLeibniz` is also not
Leibniz-simple (`¬ IsSimpleLeibniz`), since `[I, I] ≤ Leib(I)`. -/
theorem example311_idealI_not_isSimpleLeibniz :
    ¬ IsSimpleLeibniz ℚ Example311LeftLeibniz.idealI := by
  intro hSL
  refine ((isSimpleLeibniz_def ℚ Example311LeftLeibniz.idealI).mp hSL).1 ?_
  rw [← idealBracket_top_top_eq_derivedIdeal, idealBracket_def, idealSpan_le]
  rintro _ ⟨x, _, y, _, rfl⟩
  let e2 : Example311LeftLeibniz.idealI :=
    ⟨⟨![0, 1, 0, 0, 0, 0]⟩, fun i hi => by fin_cases i <;> simp at hi <;> rfl⟩
  have heq : ⁅x, y⁆ = (x.1.coords 1 * y.1.coords 1) • ⁅e2, e2⁆ := by
    apply Subtype.ext
    ext i
    have hx2 : x.1.coords 2 = 0 := x.2 2 (by decide)
    fin_cases i <;> simp [Bracket.bracket, e2, hx2]
  rw [heq]
  exact SMulMemClass.smul_mem _
    ((mem_leibnizKernelIdeal ℚ Example311LeftLeibniz.idealI).mpr
      (lie_self_mem_leibnizKernel e2))

end Example311

/-! ### Example 3.12: raw violation, skew-symmetrized algebra, and ideal non-simplicity -/

section Example312

/-- Raw un-symmetrized bracket (`[e_1, e_2] = e_1` and `[e_i, e_3] = e_{i+1}` for `i ≥ 4`,
indexed from `0` as `e_1 = single 0 1, e_2 = single 1 1, e_3 = single 2 1`). -/
noncomputable def example312RawBracket (x y : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  Finsupp.single 0 (x 0 * y 1) +
    Finsupp.embDomain ⟨(· + 1), add_left_injective 1⟩ (y 2 • x.filter (3 ≤ ·))

/-- The raw un-symmetrized bracket violates the left Leibniz identity on `(e_1, e_2, e_2)`. -/
theorem example312Raw_not_leftLeibniz :
    let e1 : ℕ →₀ ℚ := Finsupp.single 0 1
    let e2 : ℕ →₀ ℚ := Finsupp.single 1 1
    example312RawBracket e1 (example312RawBracket e2 e2) ≠
      example312RawBracket (example312RawBracket e1 e2) e2 +
      example312RawBracket e2 (example312RawBracket e1 e2) := by
  intro e1 e2 h
  have h0 := DFunLike.congr_fun h 0
  simp [e1, e2, example312RawBracket] at h0

/-- Infinite-dimensional skew-symmetrized left Leibniz `ℚ`-algebra on `ℕ →₀ ℚ` with
`[e_1, e_2] = e_1, [e_2, e_1] = -e_1`, `[e_{k+4}, e_3] = e_{k+5}`, and
`[e_3, e_{k+4}] = -e_{k+5}` for `k ≥ 0`. -/
@[ext]
structure Example312Symmetrized where
  /-- Underlying finitely supported coordinate vector in `ℕ →₀ ℚ`. -/
  toFinsupp : ℕ →₀ ℚ

namespace Example312Symmetrized

instance instZero : Zero Example312Symmetrized := ⟨⟨0⟩⟩
noncomputable instance instAdd : Add Example312Symmetrized :=
  ⟨fun x y => ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance instNeg : Neg Example312Symmetrized :=
  ⟨fun x => ⟨-x.toFinsupp⟩⟩
noncomputable instance instSub : Sub Example312Symmetrized :=
  ⟨fun x y => ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance instNSmul : SMul ℕ Example312Symmetrized :=
  ⟨fun n x => ⟨n • x.toFinsupp⟩⟩
noncomputable instance instZSmul : SMul ℤ Example312Symmetrized :=
  ⟨fun z x => ⟨z • x.toFinsupp⟩⟩
noncomputable instance instQSmul : SMul ℚ Example312Symmetrized :=
  ⟨fun r x => ⟨r • x.toFinsupp⟩⟩

instance instInhabited : Inhabited Example312Symmetrized := ⟨0⟩

@[simp] theorem zero_toFinsupp : (0 : Example312Symmetrized).toFinsupp = 0 := rfl
@[simp] theorem add_toFinsupp (x y : Example312Symmetrized) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] theorem neg_toFinsupp (x : Example312Symmetrized) :
    (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] theorem sub_toFinsupp (x y : Example312Symmetrized) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] theorem smul_toFinsupp (r : ℚ) (x : Example312Symmetrized) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

noncomputable instance instAddCommGroup : AddCommGroup Example312Symmetrized where
  add_assoc a b c := by apply Example312Symmetrized.ext; exact add_assoc _ _ _
  zero_add a := by apply Example312Symmetrized.ext; exact zero_add _
  add_zero a := by apply Example312Symmetrized.ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero x := by apply Example312Symmetrized.ext; exact zero_nsmul _
  nsmul_succ n x := by apply Example312Symmetrized.ext; exact succ_nsmul x.toFinsupp n
  zsmul := (· • ·)
  zsmul_zero' x := by apply Example312Symmetrized.ext; exact zero_zsmul _
  zsmul_succ' n x := by
    apply Example312Symmetrized.ext
    exact (add_zsmul x.toFinsupp (n : ℤ) 1).trans (by rw [one_zsmul]; rfl)
  zsmul_neg' n x := by apply Example312Symmetrized.ext; exact negSucc_zsmul x.toFinsupp n
  neg_add_cancel a := by apply Example312Symmetrized.ext; exact neg_add_cancel _
  add_comm a b := by apply Example312Symmetrized.ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply Example312Symmetrized.ext; exact sub_eq_add_neg _ _

noncomputable instance instModule : Module ℚ Example312Symmetrized where
  one_smul x := by apply Example312Symmetrized.ext; exact one_smul ℚ x.toFinsupp
  mul_smul r s x := by apply Example312Symmetrized.ext; exact mul_smul r s x.toFinsupp
  smul_zero r := by apply Example312Symmetrized.ext; exact smul_zero r
  smul_add r x y := by
    apply Example312Symmetrized.ext
    exact smul_add r x.toFinsupp y.toFinsupp
  add_smul r s x := by apply Example312Symmetrized.ext; exact add_smul r s x.toFinsupp
  zero_smul x := by apply Example312Symmetrized.ext; exact zero_smul ℚ x.toFinsupp

noncomputable instance instBracket : Bracket Example312Symmetrized Example312Symmetrized where
  bracket x y :=
    ⟨Finsupp.single 0 (x.toFinsupp 0 * y.toFinsupp 1 - x.toFinsupp 1 * y.toFinsupp 0) +
      Finsupp.embDomain ⟨(· + 1), add_left_injective 1⟩
        (y.toFinsupp 2 • x.toFinsupp.filter (3 ≤ ·) -
          x.toFinsupp 2 • y.toFinsupp.filter (3 ≤ ·))⟩

private theorem bracket_toFinsupp (x y : Example312Symmetrized) :
    ⁅x, y⁆.toFinsupp =
      Finsupp.single 0 (x.toFinsupp 0 * y.toFinsupp 1 - x.toFinsupp 1 * y.toFinsupp 0) +
      Finsupp.embDomain ⟨(· + 1), add_left_injective 1⟩
        (y.toFinsupp 2 • x.toFinsupp.filter (3 ≤ ·) -
          x.toFinsupp 2 • y.toFinsupp.filter (3 ≤ ·)) :=
  rfl

private theorem bracket_apply_zero (x y : Example312Symmetrized) :
    ⁅x, y⁆.toFinsupp 0 = x.toFinsupp 0 * y.toFinsupp 1 - x.toFinsupp 1 * y.toFinsupp 0 := by
  have h0 : (0 : ℕ) ∉ Set.range (fun n : ℕ => n + 1) := by
    rintro ⟨n, hn⟩
    exact Nat.succ_ne_zero n hn
  rw [bracket_toFinsupp, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.embDomain_of_notMem_range ⟨(· + 1), add_left_injective 1⟩ _ 0 h0, add_zero]

private theorem bracket_apply_one (x y : Example312Symmetrized) :
    ⁅x, y⁆.toFinsupp 1 = 0 := by
  rw [bracket_toFinsupp, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide), zero_add]
  change Finsupp.embDomain ⟨(· + 1), add_left_injective 1⟩ _
    ((⟨(· + 1), add_left_injective 1⟩ : ℕ ↪ ℕ) 0) = 0
  rw [Finsupp.embDomain_apply_self]
  simp [Finsupp.filter_apply_neg]

private theorem bracket_apply_two (x y : Example312Symmetrized) :
    ⁅x, y⁆.toFinsupp 2 = 0 := by
  rw [bracket_toFinsupp, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide), zero_add]
  change Finsupp.embDomain ⟨(· + 1), add_left_injective 1⟩ _
    ((⟨(· + 1), add_left_injective 1⟩ : ℕ ↪ ℕ) 1) = 0
  rw [Finsupp.embDomain_apply_self]
  simp [Finsupp.filter_apply_neg]

private theorem bracket_apply_three (x y : Example312Symmetrized) :
    ⁅x, y⁆.toFinsupp 3 = 0 := by
  rw [bracket_toFinsupp, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide), zero_add]
  change Finsupp.embDomain ⟨(· + 1), add_left_injective 1⟩ _
    ((⟨(· + 1), add_left_injective 1⟩ : ℕ ↪ ℕ) 2) = 0
  rw [Finsupp.embDomain_apply_self]
  simp [Finsupp.filter_apply_neg]

private theorem bracket_apply_add_four (x y : Example312Symmetrized) (k : ℕ) :
    ⁅x, y⁆.toFinsupp (k + 4) =
      x.toFinsupp (k + 3) * y.toFinsupp 2 - x.toFinsupp 2 * y.toFinsupp (k + 3) := by
  have h3 : 3 ≤ k + 3 := by omega
  rw [bracket_toFinsupp, Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), zero_add]
  change Finsupp.embDomain ⟨(· + 1), add_left_injective 1⟩ _
    ((⟨(· + 1), add_left_injective 1⟩ : ℕ ↪ ℕ) (k + 3)) = _
  rw [Finsupp.embDomain_apply_self, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, Finsupp.filter_apply_pos _ _ h3,
    Finsupp.filter_apply_pos _ _ h3]
  ring

noncomputable instance instLeftLeibnizRing : LeftLeibnizRing Example312Symmetrized where
  add_lie x y z := by
    ext n
    match n with
    | 0 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_zero]; ring
    | 1 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_one, add_zero]
    | 2 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_two, add_zero]
    | 3 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_three, add_zero]
    | k + 4 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_add_four]; ring
  lie_add x y z := by
    ext n
    match n with
    | 0 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_zero]; ring
    | 1 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_one, add_zero]
    | 2 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_two, add_zero]
    | 3 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_three, add_zero]
    | k + 4 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_add_four]; ring
  leibniz_lie x y z := by
    ext n
    match n with
    | 0 =>
      simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_zero, bracket_apply_one]
      ring
    | 1 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_one, add_zero]
    | 2 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_two, add_zero]
    | 3 => simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_three, add_zero]
    | 4 =>
      change ⁅x, ⁅y, z⁆⁆.toFinsupp (0 + 4) =
        (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆).toFinsupp (0 + 4)
      simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_add_four,
        bracket_apply_two]
      simp only [Nat.zero_add, bracket_apply_three]
      ring
    | k + 5 =>
      have hk5 : k + 5 = (k + 1) + 4 := by omega
      have hk4 : k + 1 + 3 = k + 4 := by omega
      rw [hk5]
      simp only [add_toFinsupp, Finsupp.add_apply, bracket_apply_add_four,
        bracket_apply_two, hk4]
      ring

noncomputable instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra ℚ Example312Symmetrized where
  smul_lie r x y := by
    ext n
    match n with
    | 0 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_zero]
      ring
    | 1 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_one, mul_zero]
    | 2 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_two, mul_zero]
    | 3 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_three, mul_zero]
    | k + 4 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_add_four]
      ring
  lie_smul r x y := by
    ext n
    match n with
    | 0 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_zero]
      ring
    | 1 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_one, mul_zero]
    | 2 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_two, mul_zero]
    | 3 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_three, mul_zero]
    | k + 4 =>
      simp only [smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, bracket_apply_add_four]
      ring

/-- `Example312Symmetrized` is not Artinian, witnessing the strict descending chain of ideals
`J_n = span {e_{n+4}, e_{n+5}, ...}`. -/
theorem not_isArtinianLeibniz : ¬ IsArtinianLeibniz ℚ Example312Symmetrized := by
  intro hArt
  rw [isArtinianLeibniz_iff_antitone_terminates] at hArt
  let J : ℕ → LeftLeibnizIdeal ℚ Example312Symmetrized := fun n =>
    { toSubmodule :=
        { carrier := {x | ∀ i : ℕ, i < n + 3 → x.toFinsupp i = 0}
          zero_mem' := fun _ _ => by simp
          add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
          smul_mem' := fun r {x} hx i hi => by simp [hx i hi] }
      lie_mem_left' := fun {x y} hx i hi => by
        rcases i with _ | _ | _ | _ | k
        · have h0 := hx 0 (by omega)
          have h1 := hx 1 (by omega)
          simp [bracket_apply_zero, h0, h1]
        · exact bracket_apply_one x y
        · exact bracket_apply_two x y
        · exact bracket_apply_three x y
        · have h2 := hx 2 (by omega)
          have hk3 := hx (k + 3) (by omega)
          simp [bracket_apply_add_four, h2, hk3]
      lie_mem_right' := fun {x y} hy i hi => by
        rcases i with _ | _ | _ | _ | k
        · have h0 := hy 0 (by omega)
          have h1 := hy 1 (by omega)
          simp [bracket_apply_zero, h0, h1]
        · exact bracket_apply_one x y
        · exact bracket_apply_two x y
        · exact bracket_apply_three x y
        · have h2 := hy 2 (by omega)
          have hk3 := hy (k + 3) (by omega)
          simp [bracket_apply_add_four, h2, hk3] }
  have hJ : Antitone J := fun a b hab x hx i hi => hx i (by omega)
  rcases hArt J hJ with ⟨m, hm⟩
  let g : Example312Symmetrized := ⟨Finsupp.single (m + 3) 1⟩
  have hg_in : g ∈ J m := fun i hi => by
    simp [g, Nat.ne_of_gt hi]
  have hg_out : g ∉ J (m + 1) := fun hmem => by
    have h0 := hmem (m + 3) (by omega)
    simp [g] at h0
  rw [hm (m + 1) (Nat.le_succ m)] at hg_out
  exact hg_out hg_in

/-- The 2-dimensional ideal `I = span {e_1, e_2}` inside `Example312Symmetrized`. -/
def idealI : LeftLeibnizIdeal ℚ Example312Symmetrized where
  toSubmodule :=
    { carrier := {x | ∀ i : ℕ, 2 ≤ i → x.toFinsupp i = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
      smul_mem' := fun r {x} hx i hi => by simp [hx i hi] }
  lie_mem_left' := fun {x y} hx i hi => by
    rcases i with _ | _ | _ | _ | k
    · omega
    · omega
    · exact bracket_apply_two x y
    · exact bracket_apply_three x y
    · have h2 := hx 2 (by omega)
      have hk3 := hx (k + 3) (by omega)
      simp [bracket_apply_add_four, h2, hk3]
  lie_mem_right' := fun {x y} hy i hi => by
    rcases i with _ | _ | _ | _ | k
    · omega
    · omega
    · exact bracket_apply_two x y
    · exact bracket_apply_three x y
    · have h2 := hy 2 (by omega)
      have hk3 := hy (k + 3) (by omega)
      simp [bracket_apply_add_four, h2, hk3]

@[simp] theorem mem_idealI (x : Example312Symmetrized) :
    x ∈ idealI ↔ ∀ i : ℕ, 2 ≤ i → x.toFinsupp i = 0 := Iff.rfl

/-- `Example312Symmetrized` is quasi-Artinian, deduced from the extension theorem for a
quasi-Artinian ideal and solvable quotient using `idealI`. -/
theorem isQuasiArtinian : IsQuasiArtinian ℚ Example312Symmetrized := by
  have hI_fin : FiniteDimensional ℚ idealI := by
    let e : idealI ≃ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun x => ![x.1.toFinsupp 0, x.1.toFinsupp 1]
        invFun := fun v =>
          ⟨⟨Finsupp.single 0 (v 0) + Finsupp.single 1 (v 1)⟩,
            (mem_idealI _).mpr fun i hi => by
              simp [show 0 ≠ i by omega, show 1 ≠ i by omega]⟩
        left_inv := fun x => by
          apply Subtype.ext
          ext n
          match n with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            have hk : x.1.toFinsupp (k + 2) = 0 :=
              ((mem_idealI x.1).mp x.2) (k + 2) (by omega)
            simp [hk]
        right_inv := fun v => by
          ext i; fin_cases i <;> simp
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp }
    exact e.symm.finiteDimensional
  have hI_qa : IsQuasiArtinian ℚ idealI :=
    (isArtinianLeibniz_of_finiteDimensional ℚ idealI).isQuasiArtinian
  have hQ_sol : IsSolvable ℚ (Example312Symmetrized ⧸ idealI) := by
    refine isSolvable_def.mpr ⟨2, (derivedSeries_quotient_eq_bot_iff idealI 2).mpr ?_⟩
    rw [derivedSeries_succ, derivedSeries_succ, derivedSeries_zero, idealBracket_def]
    apply idealSpan_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    intro i hi
    have h1_vanish : ∀ w ∈ idealBracket (⊤ : LeftLeibnizIdeal ℚ Example312Symmetrized) ⊤,
        w.toFinsupp 1 = 0 ∧ w.toFinsupp 2 = 0 := by
      intro w hw
      rw [idealBracket_def] at hw
      induction hw using idealSpan_induction with
      | mem _ ha =>
        rcases ha with ⟨a, _, b, _, rfl⟩
        exact ⟨bracket_apply_one a b, bracket_apply_two a b⟩
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha.1, ha.2, hb.1, hb.2]
      | smul r _ _ ha => simp [ha.1, ha.2]
      | lie_left a b _ _ => exact ⟨bracket_apply_one a b, bracket_apply_two a b⟩
      | lie_right a b _ _ => exact ⟨bracket_apply_one a b, bracket_apply_two a b⟩
    rcases h1_vanish x hx with ⟨_, hx2⟩
    rcases h1_vanish y hy with ⟨_, hy2⟩
    rcases i with _ | _ | _ | _ | k
    · omega
    · omega
    · exact bracket_apply_two x y
    · exact bracket_apply_three x y
    · simp [bracket_apply_add_four, hx2, hy2]
  exact isQuasiArtinian_of_quasiArtinian_ideal_and_solvable_quotient ℚ idealI hI_qa hQ_sol

end Example312Symmetrized

/-- The two-sided ideal `I = span {e_1, e_2}` of `Example312Symmetrized` is not simple,
witnessed by the proper nonzero subideal `span {e_1}`. -/
theorem example312_idealI_not_isSimple :
    ¬ IsSimple ℚ Example312Symmetrized.idealI := by
  intro hS
  let K : LeftLeibnizIdeal ℚ Example312Symmetrized.idealI :=
    { toSubmodule :=
        { carrier := {x | x.1.toFinsupp 1 = 0}
          zero_mem' := rfl
          add_mem' := fun {x y} hx hy => by
            rw [Set.mem_ofPred_eq] at hx hy ⊢
            simp [hx, hy]
          smul_mem' := fun r {x} hx => by
            rw [Set.mem_ofPred_eq] at hx ⊢
            simp [hx] }
      lie_mem_left' := fun {x y} _ => Example312Symmetrized.bracket_apply_one x.1 y.1
      lie_mem_right' := fun {x y} _ => Example312Symmetrized.bracket_apply_one x.1 y.1 }
  have hK : K = ⊥ ∨ K = ⊤ := ((isSimple_def ℚ Example312Symmetrized.idealI).mp hS).2 K
  let e1 : Example312Symmetrized.idealI :=
    ⟨⟨Finsupp.single 0 1⟩, fun i hi => by simp [show (0 : ℕ) ≠ i by omega]⟩
  let e2 : Example312Symmetrized.idealI :=
    ⟨⟨Finsupp.single 1 1⟩, fun i hi => by simp [show (1 : ℕ) ≠ i by omega]⟩
  rcases hK with hbot | htop
  · have he1 : e1 ∈ K := by
      change (Finsupp.single 0 (1 : ℚ)) 1 = 0
      simp
    rw [hbot, LeftLeibnizIdeal.mem_bot] at he1
    have h0 := congrArg (fun x : Example312Symmetrized.idealI => x.1.toFinsupp 0) he1
    simp [e1] at h0
  · have he2 : e2 ∈ K := by rw [htop]; trivial
    change (Finsupp.single 1 (1 : ℚ)) 1 = 0 at he2
    simp at he2

/-- The two-sided ideal `I = span {e_1, e_2}` of `Example312Symmetrized` is also not
Leibniz-simple (`¬ IsSimpleLeibniz`). -/
theorem example312_idealI_not_isSimpleLeibniz :
    ¬ IsSimpleLeibniz ℚ Example312Symmetrized.idealI := by
  intro hSL
  have hLie : leibnizKernelIdeal ℚ Example312Symmetrized.idealI = ⊥ := by
    apply LeftLeibnizIdeal.toSubmodule_injective
    rw [leibnizKernelIdeal_toSubmodule, bot_toSubmodule, leibnizKernel_eq_bot_iff]
    intro x
    apply Subtype.ext
    ext n
    rcases n with _ | _ | _ | _ | k
    · change ⁅x.1, x.1⁆.toFinsupp 0 = 0
      rw [Example312Symmetrized.bracket_apply_zero]; ring
    · exact Example312Symmetrized.bracket_apply_one x.1 x.1
    · exact Example312Symmetrized.bracket_apply_two x.1 x.1
    · exact Example312Symmetrized.bracket_apply_three x.1 x.1
    · change ⁅x.1, x.1⁆.toFinsupp (k + 4) = 0
      rw [Example312Symmetrized.bracket_apply_add_four]; ring
  exact example312_idealI_not_isSimple
    ((isSimpleLeibniz_iff_of_lie ℚ Example312Symmetrized.idealI hLie).mp hSL).1

end Example312

/-! ### Proposition 4.1 (strictness): `⨁_{n ∈ ℕ} sl_2(K)` -/

section Proposition41Strictness

open scoped DirectSum

variable (K : Type u) [Field K]

/-- The 3-dimensional special linear Lie algebra `sl_2(K)` viewed as a left Leibniz algebra. -/
abbrev Sl2Leibniz : Type u := LieAlgebra.SpecialLinear.sl (Fin 2) K

/-- Countable direct sum `⨁_{n ∈ ℕ} sl_2(K)` witnessing strictness in Proposition 4.1. -/
abbrev DirectSumSl2 : Type u := ⨁ _ : ℕ, Sl2Leibniz K

/-- The countable direct sum `⨁_{n ∈ ℕ} sl_2(K)` is not Artinian. -/
theorem not_isArtinianLeibniz_directSumSl2 : ¬ IsArtinianLeibniz K (DirectSumSl2 K) := by
  intro hArt
  rw [isArtinianLeibniz_iff_antitone_terminates] at hArt
  let J : ℕ → LeftLeibnizIdeal K (DirectSumSl2 K) := fun n =>
    { toSubmodule :=
        { carrier := {f : DirectSumSl2 K | ∀ i : ℕ, i < n → f i = 0}
          zero_mem' := fun _ _ => rfl
          add_mem' := fun {f g} hf hg i hi => by simp [hf i hi, hg i hi]
          smul_mem' := fun r {f} hf i hi => by
            rw [DirectSum.smul_apply, hf i hi, smul_zero] }
      lie_mem_left' := fun {f g} hf i hi => by
        rw [DirectSum.bracket_apply, hf i hi, zero_lie]
      lie_mem_right' := fun {f g} hg i hi => by
        rw [DirectSum.bracket_apply, hg i hi, lie_zero] }
  have hJ : Antitone J := fun a b hab f hf i hi => hf i (lt_of_lt_of_le hi hab)
  rcases hArt J hJ with ⟨m, hm⟩
  let g : DirectSumSl2 K :=
    DirectSum.of (fun _ : ℕ => Sl2Leibniz K) m (TauCeti.slFinTwoBasis K 0)
  have hg_in : g ∈ J m := fun i hi => DirectSum.of_eq_of_ne m i _ (Nat.ne_of_lt hi)
  have hg_out : g ∉ J (m + 1) := fun hmem => by
    have h0 := hmem m (Nat.lt_succ_self m)
    rw [DirectSum.of_eq_same] at h0
    exact (TauCeti.slFinTwoBasis K).ne_zero 0 h0
  rw [hm (m + 1) (Nat.le_succ m)] at hg_out
  exact hg_out hg_in

variable [NeZero (2 : K)]

/-- Over a field `K` of characteristic different from `2`, `sl_2(K)` is simple as a left Leibniz
algebra. -/
theorem isSimple_sl2Leibniz : IsSimple K (Sl2Leibniz K) := by
  let e := TauCeti.slFinTwoBasis K 0
  let f := TauCeti.slFinTwoBasis K 1
  let h := TauCeti.slFinTwoBasis K 2
  have hef : ⁅e, f⁆ = h := TauCeti.lie_slFinTwoBasis_zero_one K
  have hfe : ⁅f, e⁆ = -h := by
    rw [← lie_skew f e, hef]
  have hhe : ⁅h, e⁆ = (2 : K) • e := TauCeti.lie_slFinTwoBasis_two_zero K
  have hhf : ⁅h, f⁆ = -((2 : K) • f) := TauCeti.lie_slFinTwoBasis_two_one K
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  rw [isSimple_def]
  refine ⟨⟨⟨e, 0, (TauCeti.slFinTwoBasis K).ne_zero 0⟩⟩, fun I => ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext x
      simp only [LeftLeibnizIdeal.mem_bot]
      exact ⟨hall x, fun hx => hx ▸ zero_mem I⟩
    rcases hex with ⟨x, hxI, hx0⟩
    let c := (TauCeti.slFinTwoBasis K).repr x
    have hx_decomp : x = c 0 • e + c 1 • f + c 2 • h := by
      have hsum := (TauCeti.slFinTwoBasis K).sum_repr x
      rw [Fin.sum_univ_three] at hsum
      simpa [c, e, f, h, add_assoc] using hsum.symm
    have h_to_top : h ∈ I → I = ⊤ := by
      intro hh
      have heI : e ∈ I := by
        have heq : (2 : K)⁻¹ • ⁅h, e⁆ = e := by
          rw [hhe, smul_smul, inv_mul_cancel₀ h2, one_smul]
        rw [← heq]
        exact SMulMemClass.smul_mem _ (I.lie_mem_left hh)
      have hfI : f ∈ I := by
        have heq : (-(2 : K)⁻¹) • ⁅h, f⁆ = f := by
          rw [hhf, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h2, one_smul]
        rw [← heq]
        exact SMulMemClass.smul_mem _ (I.lie_mem_left hh)
      rw [eq_top_iff]
      intro y _
      let d := (TauCeti.slFinTwoBasis K).repr y
      have hy_decomp : y = d 0 • e + d 1 • f + d 2 • h := by
        have hsum := (TauCeti.slFinTwoBasis K).sum_repr y
        rw [Fin.sum_univ_three] at hsum
        simpa [d, e, f, h, add_assoc] using hsum.symm
      rw [hy_decomp]
      exact add_mem (add_mem (SMulMemClass.smul_mem _ heI) (SMulMemClass.smul_mem _ hfI))
        (SMulMemClass.smul_mem _ hh)
    have hhx : ⁅h, x⁆ = (2 * c 0) • e - (2 * c 1) • f := by
      rw [hx_decomp]
      simp only [lie_add, lie_smul, hhe, hhf, lie_self, smul_zero, add_zero, smul_neg,
        smul_smul, sub_eq_add_neg]
      congr 1
      · rw [mul_comm]
      · congr 1; rw [mul_comm]
    have hhhx : ⁅h, ⁅h, x⁆⁆ = (4 * c 0) • e + (4 * c 1) • f := by
      rw [hhx]
      simp only [lie_sub, lie_smul, hhe, hhf, smul_neg, sub_neg_eq_add, smul_smul]
      congr 1 <;> ring_nf
    have hhhxI : ⁅h, ⁅h, x⁆⁆ ∈ I := I.lie_mem_right (I.lie_mem_right hxI)
    by_cases hc0 : c 0 ≠ 0
    · have hfhhx : ⁅f, ⁅h, ⁅h, x⁆⁆⁆ = (-(4 * c 0)) • h := by
        rw [hhhx]
        simp only [lie_add, lie_smul, hfe, lie_self, smul_zero, add_zero, smul_neg, neg_smul]
      have hhI : h ∈ I := by
        have h4c0 : -(4 * c 0) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h4 hc0)
        have heq : (-(4 * c 0))⁻¹ • ⁅f, ⁅h, ⁅h, x⁆⁆⁆ = h := by
          rw [hfhhx, smul_smul, inv_mul_cancel₀ h4c0, one_smul]
        rw [← heq]
        exact SMulMemClass.smul_mem _ (I.lie_mem_right hhhxI)
      exact h_to_top hhI
    · push Not at hc0
      by_cases hc1 : c 1 ≠ 0
      · have hehhx : ⁅e, ⁅h, ⁅h, x⁆⁆⁆ = (4 * c 1) • h := by
          rw [hhhx]
          simp only [lie_add, lie_smul, hef, lie_self, smul_zero, zero_add]
        have hhI : h ∈ I := by
          have h4c1 : 4 * c 1 ≠ 0 := mul_ne_zero h4 hc1
          have heq : (4 * c 1)⁻¹ • ⁅e, ⁅h, ⁅h, x⁆⁆⁆ = h := by
            rw [hehhx, smul_smul, inv_mul_cancel₀ h4c1, one_smul]
          rw [← heq]
          exact SMulMemClass.smul_mem _ (I.lie_mem_right hhhxI)
        exact h_to_top hhI
      · push Not at hc1
        have hc2 : c 2 ≠ 0 := by
          intro hc2
          apply hx0
          rw [hx_decomp, hc0, hc1, hc2]
          simp
        have hhI : h ∈ I := by
          have heq : (c 2)⁻¹ • x = h := by
            rw [hx_decomp, hc0, hc1, zero_smul, zero_add, zero_smul, zero_add,
              smul_smul, inv_mul_cancel₀ hc2, one_smul]
          rw [← heq]
          exact SMulMemClass.smul_mem _ hxI
        exact h_to_top hhI

/-- Over a field `K` of characteristic different from `2`, `sl_2(K)` is not solvable. -/
theorem not_isSolvable_sl2Leibniz : ¬ IsSolvable K (Sl2Leibniz K) := by
  let e := TauCeti.slFinTwoBasis K 0
  let f := TauCeti.slFinTwoBasis K 1
  let h := TauCeti.slFinTwoBasis K 2
  have hef : ⁅e, f⁆ = h := TauCeti.lie_slFinTwoBasis_zero_one K
  have hhe : ⁅h, e⁆ = (2 : K) • e := TauCeti.lie_slFinTwoBasis_two_zero K
  have hhf : ⁅h, f⁆ = -((2 : K) • f) := TauCeti.lie_slFinTwoBasis_two_one K
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hder : ∀ k : ℕ, derivedSeries K (Sl2Leibniz K) k = ⊤ := by
    intro k
    induction k with
    | zero => exact derivedSeries_zero
    | succ k ih =>
      rw [derivedSeries_succ, ih, eq_top_iff]
      let D := idealBracket (⊤ : LeftLeibnizIdeal K (Sl2Leibniz K)) ⊤
      have hh : h ∈ D := by
        rw [← hef]
        exact lie_mem_idealBracket trivial trivial
      have he : e ∈ D := by
        have heq : (2 : K)⁻¹ • ⁅h, e⁆ = e := by
          rw [hhe, smul_smul, inv_mul_cancel₀ h2, one_smul]
        rw [← heq]
        exact SMulMemClass.smul_mem _ (lie_mem_idealBracket trivial trivial)
      have hf : f ∈ D := by
        have heq : (-(2 : K)⁻¹) • ⁅h, f⁆ = f := by
          rw [hhf, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h2, one_smul]
        rw [← heq]
        exact SMulMemClass.smul_mem _ (lie_mem_idealBracket trivial trivial)
      intro y _
      let d := (TauCeti.slFinTwoBasis K).repr y
      have hy_decomp : y = d 0 • e + d 1 • f + d 2 • h := by
        have hsum := (TauCeti.slFinTwoBasis K).sum_repr y
        rw [Fin.sum_univ_three] at hsum
        simpa [d, e, f, h, add_assoc] using hsum.symm
      rw [hy_decomp]
      exact add_mem (add_mem (SMulMemClass.smul_mem _ he) (SMulMemClass.smul_mem _ hf))
        (SMulMemClass.smul_mem _ hh)
  intro hsol
  rcases isSolvable_def.mp hsol with ⟨k, hk⟩
  rw [hder k] at hk
  have he_bot : e ∈ (⊥ : LeftLeibnizIdeal K (Sl2Leibniz K)) := hk ▸ trivial
  exact (TauCeti.slFinTwoBasis K).ne_zero 0 (LeftLeibnizIdeal.mem_bot.mp he_bot)

/-- Every quotient of `⨁_{n ∈ ℕ} sl_2(K)` satisfies the minimal condition on solvable
two-sided ideals (in fact, its only solvable ideal is `⊥`). -/
theorem quotMinSolvable_directSumSl2 (I : LeftLeibnizIdeal K (DirectSumSl2 K)) :
    IsMinSolvable K ((DirectSumSl2 K) ⧸ I) := by
  classical
  rw [isMinSolvable_iff_antitone_terminates]
  intro M _ hM
  have hM_bot : ∀ n : ℕ, M n = ⊥ := by
    intro n
    rw [eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with | _ f =>
    change I.mkQ f ∈ M n at hq
    change I.mkQ f ∈ (⊥ : LeftLeibnizIdeal K ((DirectSumSl2 K) ⧸ I))
    rw [LeftLeibnizIdeal.mem_bot, I.mkQ_eq_zero_iff]
    have hf_sum : f = ∑ i ∈ f.support, DirectSum.of (fun _ : ℕ => Sl2Leibniz K) i (f i) :=
      (DirectSum.sum_support_of f).symm
    rw [hf_sum]
    refine Submodule.sum_mem I.toSubmodule fun i _ => ?_
    let ι : LeibnizHom K (Sl2Leibniz K) (DirectSumSl2 K) :=
      { toLinearMap := DirectSum.lof K ℕ (fun _ : ℕ => Sl2Leibniz K) i
        map_lie' := fun {a b} =>
          (DirectSum.lie_of_same (fun _ : ℕ => Sl2Leibniz K) a b).symm }
    have hsim := ((isSimple_def K (Sl2Leibniz K)).mp (isSimple_sl2Leibniz K)).2
    rcases hsim (I.comap ι) with hker_bot | hker_top
    · have hcomap_sim := hsim ((M n).comap (I.mkQ.comp ι))
      rcases hcomap_sim with hM0 | hMtop
      · have hzero_fi : f i = 0 := by
          by_contra hfi
          have hnot_center : ∃ a : Sl2Leibniz K, ⁅a, f i⁆ ≠ 0 := by
            by_contra hall
            push Not at hall
            have he := hall (TauCeti.slFinTwoBasis K 0)
            have hf := hall (TauCeti.slFinTwoBasis K 1)
            have hh := hall (TauCeti.slFinTwoBasis K 2)
            let d := (TauCeti.slFinTwoBasis K).repr (f i)
            have hdecomp : f i = d 0 • TauCeti.slFinTwoBasis K 0 +
                d 1 • TauCeti.slFinTwoBasis K 1 + d 2 • TauCeti.slFinTwoBasis K 2 := by
              have hsum := (TauCeti.slFinTwoBasis K).sum_repr (f i)
              rw [Fin.sum_univ_three] at hsum
              simpa [d, add_assoc] using hsum.symm
            rw [hdecomp] at he hf hh
            simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, zero_add,
              TauCeti.lie_slFinTwoBasis_zero_one, TauCeti.lie_slFinTwoBasis_two_zero,
              TauCeti.lie_slFinTwoBasis_two_one] at he hf hh
            rw [← lie_skew (TauCeti.slFinTwoBasis K 1) (TauCeti.slFinTwoBasis K 0),
              TauCeti.lie_slFinTwoBasis_zero_one] at hf
            have hd0 : d 0 = 0 := by
              have h2 : (2 : K) ≠ 0 := NeZero.ne 2
              have hlin := Fintype.linearIndependent_iff.mp
                (TauCeti.slFinTwoBasis K).linearIndependent ![d 0 * 2, -(d 1 * 2), 0]
              have hsum0 : ∑ k : Fin 3, ![d 0 * 2, -(d 1 * 2), 0] k •
                  TauCeti.slFinTwoBasis K k = 0 := by
                rw [Fin.sum_univ_three]
                simpa [smul_smul, mul_comm, sub_eq_add_neg] using hh
              have h0 := hlin hsum0 0
              simp only [Matrix.cons_val_zero, mul_eq_zero] at h0
              exact h0.resolve_right h2
            have hd1 : d 1 = 0 := by
              have h2 : (2 : K) ≠ 0 := NeZero.ne 2
              have hlin := Fintype.linearIndependent_iff.mp
                (TauCeti.slFinTwoBasis K).linearIndependent ![d 0 * 2, -(d 1 * 2), 0]
              have hsum0 : ∑ k : Fin 3, ![d 0 * 2, -(d 1 * 2), 0] k •
                  TauCeti.slFinTwoBasis K k = 0 := by
                rw [Fin.sum_univ_three]
                simpa [smul_smul, mul_comm, sub_eq_add_neg] using hh
              have h1 := hlin hsum0 1
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero,
                mul_eq_zero] at h1
              exact h1.resolve_right h2
            have hd2 : d 2 = 0 := by
              rw [hd1, zero_smul, zero_add,
                ← lie_skew (TauCeti.slFinTwoBasis K 0) (TauCeti.slFinTwoBasis K 2),
                TauCeti.lie_slFinTwoBasis_two_zero, smul_neg, neg_eq_zero, smul_smul,
                smul_eq_zero] at he
              exact (mul_eq_zero.mp
                (he.resolve_right ((TauCeti.slFinTwoBasis K).ne_zero 0))).resolve_right
                (NeZero.ne 2)
            apply hfi
            rw [hdecomp, hd0, hd1, hd2]
            simp
          rcases hnot_center with ⟨a, ha⟩
          have hbr_mem : ⁅I.mkQ (ι a), I.mkQ f⁆ ∈ M n := (M n).lie_mem_right hq
          have hbr_eq : ⁅ι a, f⁆ = ι ⁅a, f i⁆ := by
            apply DirectSum.ext
            intro j
            rw [DirectSum.bracket_apply]
            change ⁅(DirectSum.lof K ℕ (fun _ : ℕ => Sl2Leibniz K) i a) j, f j⁆ =
              (DirectSum.lof K ℕ (fun _ : ℕ => Sl2Leibniz K) i ⁅a, f i⁆) j
            rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of]
            by_cases hj : j = i
            · subst hj
              rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
            · rw [DirectSum.of_eq_of_ne i j _ hj,
                DirectSum.of_eq_of_ne i j _ hj, zero_lie]
          have ha_mem : ⁅a, f i⁆ ∈ (M n).comap (I.mkQ.comp ι) := by
            change I.mkQ (ι ⁅a, f i⁆) ∈ M n
            rw [← hbr_eq, I.mkQ.map_lie]
            exact hbr_mem
          rw [hM0, LeftLeibnizIdeal.mem_bot] at ha_mem
          exact ha ha_mem
        simp [hzero_fi]
      · exfalso
        apply not_isSolvable_sl2Leibniz K
        let H : LeftLeibnizSubalgebra K (M n) :=
          { toSubmodule :=
              { carrier := {y : M n | ∃ a : Sl2Leibniz K, I.mkQ (ι a) = y.1}
                zero_mem' := ⟨0, by simp⟩
                add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by simp [ha, hb]⟩
                smul_mem' := fun r _ ⟨a, ha⟩ => ⟨r • a, by simp [ha]⟩ }
            lie_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨⁅a, b⁆, by simp [ha, hb]⟩ }
        have hMtop' : ∀ a : Sl2Leibniz K, I.mkQ (ι a) ∈ M n := fun a => by
          have ha : a ∈ (⊤ : LeftLeibnizIdeal K (Sl2Leibniz K)) := trivial
          rw [← hMtop] at ha
          exact ha
        let e : LeibnizEquiv K (Sl2Leibniz K) H :=
          { toLinearEquiv :=
              { toFun := fun a => ⟨⟨I.mkQ (ι a), hMtop' a⟩, a, rfl⟩
                invFun := fun y => Classical.choose y.2
                left_inv := fun a => by
                  have hspec :=
                    Classical.choose_spec (⟨a, rfl⟩ : ∃ b, I.mkQ (ι b) = I.mkQ (ι a))
                  have hsub :
                      Classical.choose (⟨a, rfl⟩ : ∃ b, I.mkQ (ι b) = I.mkQ (ι a)) - a ∈
                        I.comap ι := by
                    rw [LeftLeibnizIdeal.mem_comap, ← I.mkQ_eq_zero_iff]
                    rw [map_sub, map_sub, sub_eq_zero]
                    exact hspec
                  rw [hker_bot, LeftLeibnizIdeal.mem_bot] at hsub
                  exact sub_eq_zero.mp hsub
                right_inv := fun y => Subtype.ext (Subtype.ext (Classical.choose_spec y.2))
                map_add' := fun a b => Subtype.ext (Subtype.ext (by simp))
                map_smul' := fun r a => Subtype.ext (Subtype.ext (by simp)) }
            map_lie' := fun a b => Subtype.ext (Subtype.ext (by simp)) }
        rcases isSolvable_def.mp (hM n) with ⟨k, hk⟩
        refine isSolvable_def.mpr ⟨k, eq_bot_iff.mpr fun a ha => ?_⟩
        have hmem_H : e a ∈ derivedSeries K H k := by
          rw [← map_derivedSeries_of_surjective (f := e.toLeibnizHom)
            (EquivLike.surjective e) k]
          exact LeftLeibnizIdeal.mem_map e.toLeibnizHom ha
        have hmem_M : (e a : M n) ∈ derivedSeries K (M n) k :=
          derivedSeries_subalgebra_le H k ⟨e a, hmem_H, rfl⟩
        rw [hk, LeftLeibnizIdeal.mem_bot] at hmem_M
        have hzero : e a = 0 := Subtype.ext hmem_M
        exact EquivLike.injective e (hzero.trans (map_zero e).symm)
    · have hfi : f i ∈ I.comap ι := by rw [hker_top]; trivial
      exact hfi
  refine ⟨0, fun n _ => ?_⟩
  rw [hM_bot n, hM_bot 0]

/-- Over any field `K` of characteristic different from `2`, there exists a left Leibniz
`K`-algebra whose quotients all satisfy the minimal condition on solvable two-sided ideals, yet
which is not Artinian. -/
theorem exists_quotMinSolvable_not_isArtinianLeibniz :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra K L),
      (∀ I : LeftLeibnizIdeal K L, IsMinSolvable K (L ⧸ I)) ∧
      ¬ IsArtinianLeibniz K L :=
  ⟨DirectSumSl2 K, inferInstance, inferInstance,
    quotMinSolvable_directSumSl2 K, not_isArtinianLeibniz_directSumSl2 K⟩

end Proposition41Strictness

end Papers.arxiv_2605_29865
