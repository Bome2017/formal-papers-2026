module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Sansone, Armando Solar-Lezama,
   "Power Term Polynomial Algebra for Boolean Logic", arXiv:2603.13854,
   https://arxiv.org/abs/2603.13854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13854.PowerTerm
import Mathlib.Data.Finset.Card

/-!
# Multiplication Rewriting Principle and Power Term Polynomial Algebra

Formalization of Table `ex:multip2` (`main.tex:421-458`), Theorem (Multiplication Rewriting
Principle, `Appendix B`, `app_theorem`, `main.tex:461-830`), bilinear multiplication of power term
polynomials, variable-free CNF encoding, and the resulting Boolean ring algebra isomorphic to
`BoolPoly ι` from Emanuele Sansone and Armando Solar-Lezama,
*Power Term Polynomial Algebra for Boolean Logic* (`arXiv:2603.13854`).

## Main definitions

* `Papers.arxiv_2603_13854.MulRule`: enumeration of the 24 ordered multiplication rules in
  Table `ex:multip2`.
* `Papers.arxiv_2603_13854.mulAtomicWithRule`, `Papers.arxiv_2603_13854.mulRuleOf`,
  `Papers.arxiv_2603_13854.mulAtomic`: exact sequential 24-rule atomic multiplication calculus
  producing well-formed power term polynomials of size 1 or 3.
* `Papers.arxiv_2603_13854.PowerTermPoly.mul`: bilinear multiplication on power term polynomials.
* `Papers.arxiv_2603_13854.PowerTermPoly.ofCNF`: variable-free encoding of any CNF formula into
  a power term polynomial.
* `Papers.arxiv_2603_13854.PowerTermAlgebra`: power term polynomials modulo semantic equivalence,
  equipped with its commutative ring structure.

## Main results

* `Papers.arxiv_2603_13854.mulAtomic_eval`: semantic correctness of all 24 multiplication rules.
* `Papers.arxiv_2603_13854.mulAtomic_size_eq_expected`: exact agreement with the `Size` column
  (1 or 3) of Table `ex:multip2`.
* `Papers.arxiv_2603_13854.multiplication_rewriting_principle`: Theorem (Multiplication Rewriting
  Principle, `main.tex:461-466`).
* `Papers.arxiv_2603_13854.PowerTermPoly.eval_mul`,
  `Papers.arxiv_2603_13854.PowerTermPoly.size_mul_le`,
  `Papers.arxiv_2603_13854.PowerTermPoly.eval_ofCNF`: algebraic soundness and size bound of
  polynomial multiplication and CNF encoding.
* `Papers.arxiv_2603_13854.PowerTermAlgebra.equivBoolPoly`: canonical ring isomorphism
  `PowerTermAlgebra ι ≃+* BoolPoly ι`.
-/

public section

namespace Papers.arxiv_2603_13854

open Finset Cslib.Logic.PL

/-- Enumeration of the 24 ordered multiplication rules in Table `ex:multip2`
(`main.tex:424-455`). -/
inductive MulRule
  | rule1 | rule2 | rule3 | rule4 | rule5 | rule6 | rule7 | rule8
  | rule9 | rule10 | rule11 | rule12 | rule13 | rule14 | rule15
  | rule16 | rule17 | rule18 | rule19
  | rule20 | rule21 | rule22 | rule23 | rule24
  deriving DecidableEq

namespace MulRule

/-- The exact atomic-term count listed in the `Size` column of Table `ex:multip2`. -/
def expectedSize : MulRule → ℕ
  | .rule1 | .rule2 | .rule3 | .rule4 | .rule5 | .rule6 | .rule7 | .rule8
  | .rule10 | .rule11 | .rule12 | .rule13 | .rule14 | .rule15 | .rule20 => 1
  | .rule9 | .rule16 | .rule17 | .rule18 | .rule19
  | .rule21 | .rule22 | .rule23 | .rule24 => 3

/-- Every rule in Table `ex:multip2` produces at most 3 atomic terms. -/
theorem expectedSize_le_three (r : MulRule) : r.expectedSize ≤ 3 := by
  cases r <;> decide

end MulRule

section AtomicMultiplication

variable {ι : Type*}

private theorem card_gt_one_of_ne_empty_of_ne_one {W : Finset ι}
    (hne : W ≠ ∅) (hne1 : W.card ≠ 1) : 1 < W.card := by
  have hpos : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  omega

private theorem powerSum_of_card_one {W : Finset ι} (hW : W.card = 1) :
    BoolPoly.powerSum W = BoolPoly.monomial W := by
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hW
  rw [BoolPoly.powerSum_singleton, BoolPoly.monomial_singleton]

private theorem powerSum_of_card_zero {W : Finset ι} (hW : W.card = 0) :
    BoolPoly.powerSum W = 0 := by
  rw [Finset.card_eq_zero.mp hW, BoolPoly.powerSum_empty]

variable [DecidableEq ι]

private theorem card_sdiff_add_card_inter (U V : Finset ι) :
    (U \ V).card + (U ∩ V).card = U.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter U V),
    Finset.sdiff_union_inter]

/-- Exact decomposition of `F_U * F_V` in terms of `A = U \ V`, `B = V \ U`, `C = U ∩ V`:
`F_U * F_V = F_C + F_A * F_B + F_A * F_B * F_C`. -/
theorem powerSum_mul_decomp (U V : Finset ι) :
    BoolPoly.powerSum U * BoolPoly.powerSum V =
      BoolPoly.powerSum (U ∩ V) +
        BoolPoly.powerSum (U \ V) * BoolPoly.powerSum (V \ U) +
        BoolPoly.powerSum (U \ V) * BoolPoly.powerSum (V \ U) * BoolPoly.powerSum (U ∩ V) := by
  have hU : U = U \ V ∪ U ∩ V := (Finset.sdiff_union_inter U V).symm
  have hV : V = V \ U ∪ U ∩ V := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter V U).symm
  set A := U \ V
  set B := V \ U
  set C := U ∩ V
  have hFU : BoolPoly.powerSum U =
      BoolPoly.powerSum A * BoolPoly.powerSum C + BoolPoly.powerSum A + BoolPoly.powerSum C := by
    rw [hU, BoolPoly.powerSum_union]
  have hFV : BoolPoly.powerSum V =
      BoolPoly.powerSum B * BoolPoly.powerSum C + BoolPoly.powerSum B + BoolPoly.powerSum C := by
    rw [hV, BoolPoly.powerSum_union]
  rw [hFU, hFV]
  set fA := BoolPoly.powerSum A
  set fB := BoolPoly.powerSum B
  set fC := BoolPoly.powerSum C
  have hCC : fC * fC = fC := BoolPoly.powerSum_mul_self C
  calc (fA * fC + fA + fC) * (fB * fC + fB + fC)
      = fA * fB * (fC * fC) + fA * fB * fC + fA * fB * fC +
          fA * (fC * fC) + fA * fC +
          fB * (fC * fC) + fB * fC +
          fA * fB + fC * fC := by ring
    _ = fA * fB * fC + (fA * fB * fC + fA * fB * fC) +
          (fA * fC + fA * fC) + (fB * fC + fB * fC) + fA * fB + fC := by
        rw [hCC]; abel
    _ = fC + fA * fB + fA * fB * fC := by
        rw [BoolPoly.add_self, BoolPoly.add_self, BoolPoly.add_self]
        abel

private theorem size_three_of_distinct_powers {R U₁ U₂ U₃ : Finset ι}
    {hR₁ : Disjoint R U₁} {hR₂ : Disjoint R U₂} {hR₃ : Disjoint R U₃}
    {h₁ : 1 < U₁.card} {h₂ : 1 < U₂.card} {h₃ : 1 < U₃.card}
    (h12 : U₁ ≠ U₂) (h13 : U₁ ≠ U₃) (h23 : U₂ ≠ U₃) :
    (PowerTermPoly.ofPowerTerm (PowerTerm.ofPower R U₁ hR₁ h₁) +
      PowerTermPoly.ofPowerTerm (PowerTerm.ofPower R U₂ hR₂ h₂) +
      PowerTermPoly.ofPowerTerm (PowerTerm.ofPower R U₃ hR₃ h₃)).size = 3 := by
  refine PowerTermPoly.size_ofPowerTerm_add_three ?_ ?_ ?_
  · intro h
    have hp := congrArg PowerTerm.power h
    simp only [PowerTerm.ofPower_power] at hp
    exact h12 hp
  · intro h
    have hp := congrArg PowerTerm.power h
    simp only [PowerTerm.ofPower_power] at hp
    exact h13 hp
  · intro h
    have hp := congrArg PowerTerm.power h
    simp only [PowerTerm.ofPower_power] at hp
    exact h23 hp

private theorem size_three_rule17_shape {R₁ R₂ R₃ P : Finset ι}
    {h₁ : Disjoint R₁ P} {h₂ : Disjoint R₂ P} {hP : 1 < P.card} {h₃ : R₃.Nonempty}
    (h12 : R₁ ≠ R₂) :
    (PowerTermPoly.ofPowerTerm (PowerTerm.ofPower R₁ P h₁ hP) +
      PowerTermPoly.ofPowerTerm (PowerTerm.ofPower R₂ P h₂ hP) +
      PowerTermPoly.ofPowerTerm (PowerTerm.ofBase R₃ h₃)).size = 3 := by
  have hPne : P ≠ ∅ := (Finset.card_pos.mp (Nat.zero_lt_of_lt hP)).ne_empty
  refine PowerTermPoly.size_ofPowerTerm_add_three ?_ ?_ ?_
  · intro h
    have hb := congrArg PowerTerm.base h
    simp only [PowerTerm.ofPower_base] at hb
    exact h12 hb
  · intro h
    have hp := congrArg PowerTerm.power h
    simp only [PowerTerm.ofPower_power, PowerTerm.ofBase_power] at hp
    exact hPne hp
  · intro h
    have hp := congrArg PowerTerm.power h
    simp only [PowerTerm.ofPower_power, PowerTerm.ofBase_power] at hp
    exact hPne hp

private theorem size_three_of_distinct_bases {R₁ R₂ R₃ : Finset ι}
    {h₁ : R₁.Nonempty} {h₂ : R₂.Nonempty} {h₃ : R₃.Nonempty}
    (h12 : R₁ ≠ R₂) (h13 : R₁ ≠ R₃) (h23 : R₂ ≠ R₃) :
    (PowerTermPoly.ofPowerTerm (PowerTerm.ofBase R₁ h₁) +
      PowerTermPoly.ofPowerTerm (PowerTerm.ofBase R₂ h₂) +
      PowerTermPoly.ofPowerTerm (PowerTerm.ofBase R₃ h₃)).size = 3 := by
  refine PowerTermPoly.size_ofPowerTerm_add_three ?_ ?_ ?_
  · intro h
    have hb := congrArg PowerTerm.base h
    simp only [PowerTerm.ofBase_base] at hb
    exact h12 hb
  · intro h
    have hb := congrArg PowerTerm.base h
    simp only [PowerTerm.ofBase_base] at hb
    exact h13 hb
  · intro h
    have hb := congrArg PowerTerm.base h
    simp only [PowerTerm.ofBase_base] at hb
    exact h23 hb

private theorem size_three_rule22_shape {R₁ R₂ P₁ P₂ : Finset ι}
    {h₁ : Disjoint R₁ P₁} {h₂ : Disjoint R₁ P₂} {h₃ : Disjoint R₂ P₂}
    {hP₁ : 1 < P₁.card} {hP₂ : 1 < P₂.card}
    (hP : P₁ ≠ P₂) (hR : R₁ ≠ R₂) :
    (PowerTermPoly.ofPowerTerm (PowerTerm.ofPower R₁ P₁ h₁ hP₁) +
      PowerTermPoly.ofPowerTerm (PowerTerm.ofPower R₁ P₂ h₂ hP₂) +
      PowerTermPoly.ofPowerTerm (PowerTerm.ofPower R₂ P₂ h₃ hP₂)).size = 3 := by
  refine PowerTermPoly.size_ofPowerTerm_add_three ?_ ?_ ?_
  · intro h
    have hp := congrArg PowerTerm.power h
    simp only [PowerTerm.ofPower_power] at hp
    exact hP hp
  · intro h
    have hp := congrArg PowerTerm.power h
    simp only [PowerTerm.ofPower_power] at hp
    exact hP hp
  · intro h
    have hb := congrArg PowerTerm.base h
    simp only [PowerTerm.ofPower_base] at hb
    exact hR hb

/-- Core overlap normalization (Rules 16–24 of Table `ex:multip2`, `Appendix B`, Step 4):
handles the case `|U| > 1`, `|V| > 1`, `U ∩ V ≠ ∅`, `S ∩ V = ∅`, `T ∩ U = ∅`. -/
private def mulCoreOverlap (t₁ t₂ : PowerTerm ι)
    (hUgt : 1 < t₁.power.card) (hVgt : 1 < t₂.power.card)
    (hUV : ¬ Disjoint t₁.power t₂.power)
    (hSV : Disjoint t₁.base t₂.power) (hTU : Disjoint t₂.base t₁.power) :
    MulRule × PowerTermPoly ι :=
  let R := t₁.base ∪ t₂.base
  let U := t₁.power
  let V := t₂.power
  let A := U \ V
  let B := V \ U
  let C := U ∩ V
  have hRU : Disjoint R U := Finset.disjoint_union_left.mpr ⟨t₁.disjoint, hTU⟩
  have hRV : Disjoint R V := Finset.disjoint_union_left.mpr ⟨hSV, t₂.disjoint⟩
  have hRUV : Disjoint R (U ∪ V) := Finset.disjoint_union_right.mpr ⟨hRU, hRV⟩
  have hRA : Disjoint R A := Disjoint.mono_right Finset.sdiff_subset hRU
  have hRB : Disjoint R B := Disjoint.mono_right Finset.sdiff_subset hRV
  have hRC : Disjoint R C := Disjoint.mono_right Finset.inter_subset_left hRU
  have hCne : C.Nonempty := by
    obtain ⟨x, hxU, hxV⟩ := Finset.not_disjoint_iff.mp hUV
    exact ⟨x, Finset.mem_inter.mpr ⟨hxU, hxV⟩⟩
  have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
  have hBA : Disjoint B A := Disjoint.mono_left Finset.sdiff_subset Finset.sdiff_disjoint.symm
  have hVA : Disjoint V A := Finset.sdiff_disjoint.symm
  have hUB : Disjoint U B := Finset.sdiff_disjoint.symm
  have hBC : Disjoint B C := Disjoint.mono_right Finset.inter_subset_left Finset.sdiff_disjoint
  have hAC : Disjoint A C := Disjoint.mono_right Finset.inter_subset_right Finset.sdiff_disjoint
  if hC1 : C.card = 1 then
    have hApos : 0 < A.card := by
      have h1 : A.card + C.card = t₁.power.card := card_sdiff_add_card_inter t₁.power t₂.power
      omega
    have hBpos : 0 < B.card := by
      have h1 : B.card + (t₂.power ∩ t₁.power).card = t₂.power.card :=
        card_sdiff_add_card_inter t₂.power t₁.power
      have h2 : (t₂.power ∩ t₁.power).card = C.card := by rw [Finset.inter_comm]
      omega
    if hA1 : 1 < A.card then
      if _ : 1 < B.card then
        -- Rule 16: |C| = 1 ∧ |A| > 1 ∧ |B| > 1
        have hUVgt : 1 < (U ∪ V).card :=
          lt_of_lt_of_le hUgt (Finset.card_le_card Finset.subset_union_left)
        (.rule16,
          PowerTermPoly.ofPowerTerm (.ofPower R (U ∪ V) hRUV hUVgt) +
          PowerTermPoly.ofPowerTerm (.ofPower R U hRU hUgt) +
          PowerTermPoly.ofPowerTerm (.ofPower R V hRV hVgt))
      else
        -- Rule 17: |C| = 1 ∧ |A| > 1 ∧ |B| = 1
        have hRBA : Disjoint (R ∪ B) A := Finset.disjoint_union_left.mpr ⟨hRA, hBA⟩
        have hRVA : Disjoint (R ∪ V) A := Finset.disjoint_union_left.mpr ⟨hRA, hVA⟩
        have hRCne : (R ∪ C).Nonempty := hCne.mono Finset.subset_union_right
        (.rule17,
          PowerTermPoly.ofPowerTerm (.ofPower (R ∪ B) A hRBA hA1) +
          PowerTermPoly.ofPowerTerm (.ofPower (R ∪ V) A hRVA hA1) +
          PowerTermPoly.ofPowerTerm (.ofBase (R ∪ C) hRCne))
    else if hB1 : 1 < B.card then
      -- Rule 18: |C| = 1 ∧ |A| = 1 ∧ |B| > 1
      have hRAB : Disjoint (R ∪ A) B := Finset.disjoint_union_left.mpr ⟨hRB, hBA.symm⟩
      have hRUB : Disjoint (R ∪ U) B := Finset.disjoint_union_left.mpr ⟨hRB, hUB⟩
      have hRCne : (R ∪ C).Nonempty := hCne.mono Finset.subset_union_right
      (.rule18,
        PowerTermPoly.ofPowerTerm (.ofPower (R ∪ A) B hRAB hB1) +
        PowerTermPoly.ofPowerTerm (.ofPower (R ∪ U) B hRUB hB1) +
        PowerTermPoly.ofPowerTerm (.ofBase (R ∪ C) hRCne))
    else
      -- Rule 19: |C| = 1 ∧ |A| = 1 ∧ |B| = 1
      have hAne : A.Nonempty := Finset.card_pos.mp hApos
      have hRABne : (R ∪ A ∪ B).Nonempty :=
        (hAne.mono Finset.subset_union_right).mono Finset.subset_union_left
      have hRUVne : (R ∪ U ∪ V).Nonempty :=
        ((hCne.mono Finset.inter_subset_left).mono Finset.subset_union_right).mono
          Finset.subset_union_left
      have hRCne : (R ∪ C).Nonempty := hCne.mono Finset.subset_union_right
      (.rule19,
        PowerTermPoly.ofPowerTerm (.ofBase (R ∪ A ∪ B) hRABne) +
        PowerTermPoly.ofPowerTerm (.ofBase (R ∪ U ∪ V) hRUVne) +
        PowerTermPoly.ofPowerTerm (.ofBase (R ∪ C) hRCne))
  else
    have hCgt : 1 < C.card := by omega
    if _ : A.card = 0 ∨ B.card = 0 then
      -- Rule 20: |C| > 1 ∧ (|A| = 0 ∨ |B| = 0)
      (.rule20, PowerTermPoly.ofPowerTerm (.ofPower R C hRC hCgt))
    else if _ : 1 < A.card then
      if _ : 1 < B.card then
        -- Rule 21: |C| > 1 ∧ |A| > 1 ∧ |B| > 1
        have hUVgt : 1 < (U ∪ V).card :=
          lt_of_lt_of_le hUgt (Finset.card_le_card Finset.subset_union_left)
        (.rule21,
          PowerTermPoly.ofPowerTerm (.ofPower R (U ∪ V) hRUV hUVgt) +
          PowerTermPoly.ofPowerTerm (.ofPower R U hRU hUgt) +
          PowerTermPoly.ofPowerTerm (.ofPower R V hRV hVgt))
      else
        -- Rule 22: |C| > 1 ∧ |A| > 1 ∧ |B| = 1
        have hRBU : Disjoint (R ∪ B) U := Finset.disjoint_union_left.mpr ⟨hRU, hUB.symm⟩
        have hRBC : Disjoint (R ∪ B) C := Finset.disjoint_union_left.mpr ⟨hRC, hBC⟩
        (.rule22,
          PowerTermPoly.ofPowerTerm (.ofPower (R ∪ B) U hRBU hUgt) +
          PowerTermPoly.ofPowerTerm (.ofPower (R ∪ B) C hRBC hCgt) +
          PowerTermPoly.ofPowerTerm (.ofPower R C hRC hCgt))
    else if _ : 1 < B.card then
      -- Rule 23: |C| > 1 ∧ |A| = 1 ∧ |B| > 1
      have hRAV : Disjoint (R ∪ A) V := Finset.disjoint_union_left.mpr ⟨hRV, hVA.symm⟩
      have hRAC : Disjoint (R ∪ A) C := Finset.disjoint_union_left.mpr ⟨hRC, hAC⟩
      (.rule23,
        PowerTermPoly.ofPowerTerm (.ofPower (R ∪ A) V hRAV hVgt) +
        PowerTermPoly.ofPowerTerm (.ofPower (R ∪ A) C hRAC hCgt) +
        PowerTermPoly.ofPowerTerm (.ofPower R C hRC hCgt))
    else
      -- Rule 24: |C| > 1 ∧ |A| = 1 ∧ |B| = 1
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hRABC : Disjoint (R ∪ A ∪ B) C :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hRC, hAC⟩, hBC⟩
      have hRABne : (R ∪ A ∪ B).Nonempty :=
        (hAne.mono Finset.subset_union_right).mono Finset.subset_union_left
      (.rule24,
        PowerTermPoly.ofPowerTerm (.ofPower (R ∪ A ∪ B) C hRABC hCgt) +
        PowerTermPoly.ofPowerTerm (.ofPower R C hRC hCgt) +
        PowerTermPoly.ofPowerTerm (.ofBase (R ∪ A ∪ B) hRABne))

/-- Exact sequential 24-rule atomic multiplication calculus matching Table `ex:multip2`
(`main.tex:424-455`), returning both the firing rule number and the well-formed result
power term polynomial. -/
def mulAtomicWithRule (e f : AtomicExpr ι) : MulRule × PowerTermPoly ι :=
  match e, f with
  -- Rule 1: (S = U = ∅) ∨ (T = V = ∅)
  | .zero, _ => (.rule1, PowerTermPoly.ofAtomic .zero)
  | _, .zero => (.rule1, PowerTermPoly.ofAtomic .zero)
  -- Rule 2: S = S_I ∧ U = ∅
  | .one, f => (.rule2, PowerTermPoly.ofAtomic f)
  -- Rule 3: T = S_I ∧ V = ∅
  | e, .one => (.rule3, PowerTermPoly.ofAtomic e)
  -- Non-constant power terms S.P_U and T.P_V (Rules 4–24)
  | .term t₁, .term t₂ =>
    let S := t₁.base
    let U := t₁.power
    let T := t₂.base
    let V := t₂.power
    let R := S ∪ T
    if hU0 : U = ∅ then
      have hSne : S.Nonempty := t₁.nonempty_of_power_empty hU0
      have hRne : R.Nonempty := hSne.mono Finset.subset_union_left
      if hV0 : V = ∅ then
        (.rule4, PowerTermPoly.ofPowerTerm (.ofBase R hRne))
      else
        have hVgt : 1 < V.card := card_gt_one_of_ne_empty_of_ne_one hV0 t₂.card_power_ne_one
        if hSV : Disjoint S V then
          have hRV : Disjoint R V := Finset.disjoint_union_left.mpr ⟨hSV, t₂.disjoint⟩
          (.rule5, PowerTermPoly.ofPowerTerm (.ofPower R V hRV hVgt))
        else
          (.rule7, PowerTermPoly.ofPowerTerm (.ofBase R hRne))
    else if hV0 : V = ∅ then
      have hTne : T.Nonempty := t₂.nonempty_of_power_empty hV0
      have hRne : R.Nonempty := hTne.mono Finset.subset_union_right
      have hUgt : 1 < U.card := card_gt_one_of_ne_empty_of_ne_one hU0 t₁.card_power_ne_one
      if hTU : Disjoint T U then
        have hRU : Disjoint R U := Finset.disjoint_union_left.mpr ⟨t₁.disjoint, hTU⟩
        (.rule6, PowerTermPoly.ofPowerTerm (.ofPower R U hRU hUgt))
      else
        (.rule8, PowerTermPoly.ofPowerTerm (.ofBase R hRne))
    else
      have hUgt : 1 < U.card := card_gt_one_of_ne_empty_of_ne_one hU0 t₁.card_power_ne_one
      have hVgt : 1 < V.card := card_gt_one_of_ne_empty_of_ne_one hV0 t₂.card_power_ne_one
      if hUV : Disjoint U V then
        if hSV : Disjoint S V then
          if hTU : Disjoint T U then
            have hRU : Disjoint R U := Finset.disjoint_union_left.mpr ⟨t₁.disjoint, hTU⟩
            have hRV : Disjoint R V := Finset.disjoint_union_left.mpr ⟨hSV, t₂.disjoint⟩
            have hRUV : Disjoint R (U ∪ V) := Finset.disjoint_union_right.mpr ⟨hRU, hRV⟩
            have hUVgt : 1 < (U ∪ V).card :=
              lt_of_lt_of_le hUgt (Finset.card_le_card Finset.subset_union_left)
            (.rule9,
              PowerTermPoly.ofPowerTerm (.ofPower R (U ∪ V) hRUV hUVgt) +
              PowerTermPoly.ofPowerTerm (.ofPower R U hRU hUgt) +
              PowerTermPoly.ofPowerTerm (.ofPower R V hRV hVgt))
          else
            have hRV : Disjoint R V := Finset.disjoint_union_left.mpr ⟨hSV, t₂.disjoint⟩
            (.rule11, PowerTermPoly.ofPowerTerm (.ofPower R V hRV hVgt))
        else if hTU : Disjoint T U then
          have hRU : Disjoint R U := Finset.disjoint_union_left.mpr ⟨t₁.disjoint, hTU⟩
          (.rule10, PowerTermPoly.ofPowerTerm (.ofPower R U hRU hUgt))
        else
          have hSne : S.Nonempty := by
            obtain ⟨x, hxS, _⟩ := Finset.not_disjoint_iff.mp hSV
            exact ⟨x, hxS⟩
          have hRne : R.Nonempty := hSne.mono Finset.subset_union_left
          (.rule12, PowerTermPoly.ofPowerTerm (.ofBase R hRne))
      else if hSV : Disjoint S V then
        if hTU : Disjoint T U then
          mulCoreOverlap t₁ t₂ hUgt hVgt hUV hSV hTU
        else
          have hRV : Disjoint R V := Finset.disjoint_union_left.mpr ⟨hSV, t₂.disjoint⟩
          (.rule14, PowerTermPoly.ofPowerTerm (.ofPower R V hRV hVgt))
      else if hTU : Disjoint T U then
        have hRU : Disjoint R U := Finset.disjoint_union_left.mpr ⟨t₁.disjoint, hTU⟩
        (.rule13, PowerTermPoly.ofPowerTerm (.ofPower R U hRU hUgt))
      else
        have hSne : S.Nonempty := by
          obtain ⟨x, hxS, _⟩ := Finset.not_disjoint_iff.mp hSV
          exact ⟨x, hxS⟩
        have hRne : R.Nonempty := hSne.mono Finset.subset_union_left
        (.rule15, PowerTermPoly.ofPowerTerm (.ofBase R hRne))

/-- The multiplication rule from Table `ex:multip2` that fires on `(e, f)`. -/
def mulRuleOf (e f : AtomicExpr ι) : MulRule :=
  (mulAtomicWithRule e f).1

/-- The rewritten power term polynomial for the product `e ⊙ f` (`Table ex:multip2`). -/
def mulAtomic (e f : AtomicExpr ι) : PowerTermPoly ι :=
  (mulAtomicWithRule e f).2

/-- Joint soundness and exact-size verification for the core overlap case (Rules 16–24). -/
private theorem mulCoreOverlap_spec (t₁ t₂ : PowerTerm ι)
    (hUgt : 1 < t₁.power.card) (hVgt : 1 < t₂.power.card)
    (hUV : ¬ Disjoint t₁.power t₂.power)
    (hSV : Disjoint t₁.base t₂.power) (hTU : Disjoint t₂.base t₁.power) :
    let res := mulCoreOverlap t₁ t₂ hUgt hVgt hUV hSV hTU
    res.2.eval = t₁.eval * t₂.eval ∧ res.2.size = res.1.expectedSize := by
  have hUne : t₁.power.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hUgt)
  have hVne : t₂.power.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hVgt)
  have hCne : (t₁.power ∩ t₂.power).Nonempty := by
    obtain ⟨x, hxU, hxV⟩ := Finset.not_disjoint_iff.mp hUV
    exact ⟨x, Finset.mem_inter.mpr ⟨hxU, hxV⟩⟩
  have hCpos : 0 < (t₁.power ∩ t₂.power).card := Finset.card_pos.mpr hCne
  have hUsum := card_sdiff_add_card_inter t₁.power t₂.power
  have hVsum : (t₂.power \ t₁.power).card + (t₁.power ∩ t₂.power).card = t₂.power.card := by
    rw [Finset.inter_comm]
    exact card_sdiff_add_card_inter t₂.power t₁.power
  unfold mulCoreOverlap
  dsimp only
  by_cases hC1 : (t₁.power ∩ t₂.power).card = 1
  · simp only [hC1, dite_true]
    by_cases hA1 : 1 < (t₁.power \ t₂.power).card
    · simp only [hA1, dite_true]
      by_cases hB1 : 1 < (t₂.power \ t₁.power).card
      · -- Rule 16
        simp only [hB1, dite_true]
        refine ⟨?_, ?_⟩
        · simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
            PowerTerm.eval_of_power_nonempty hUne, PowerTerm.eval_of_power_nonempty hVne]
          rw [← mul_add, ← mul_add, ← BoolPoly.powerSum_mul_powerSum, ← BoolPoly.monomial_mul]
          ring
        · dsimp only [MulRule.expectedSize]
          have hAne : (t₁.power \ t₂.power).Nonempty := Finset.card_pos.mp (by omega)
          have hBne : (t₂.power \ t₁.power).Nonempty := Finset.card_pos.mp (by omega)
          refine size_three_of_distinct_powers ?_ ?_ ?_
          · intro h
            obtain ⟨b, hb⟩ := hBne
            exact (Finset.mem_sdiff.mp hb).2
              (h ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mp hb).1)
          · intro h
            obtain ⟨a, ha⟩ := hAne
            exact (Finset.mem_sdiff.mp ha).2
              (h ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mp ha).1)
          · intro h
            obtain ⟨a, ha⟩ := hAne
            exact (Finset.mem_sdiff.mp ha).2 (h ▸ (Finset.mem_sdiff.mp ha).1)
      · -- Rule 17
        simp only [hB1, dite_false]
        have hB1eq : (t₂.power \ t₁.power).card = 1 := by omega
        refine ⟨?_, ?_⟩
        · simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
            PowerTerm.eval_ofBase, PowerTerm.eval_of_power_nonempty hUne,
            PowerTerm.eval_of_power_nonempty hVne]
          have hRVeq : t₁.base ∪ t₂.base ∪ t₂.power =
              t₁.base ∪ t₂.base ∪ (t₂.power \ t₁.power) ∪ (t₁.power ∩ t₂.power) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            tauto
          have hFB := powerSum_of_card_one hB1eq
          have hFC := powerSum_of_card_one hC1
          calc BoolPoly.monomial (t₁.base ∪ t₂.base ∪ (t₂.power \ t₁.power)) *
                BoolPoly.powerSum (t₁.power \ t₂.power) +
                BoolPoly.monomial (t₁.base ∪ t₂.base ∪ t₂.power) *
                BoolPoly.powerSum (t₁.power \ t₂.power) +
                BoolPoly.monomial (t₁.base ∪ t₂.base ∪ t₁.power ∩ t₂.power)
              = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                  (BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                    BoolPoly.powerSum (t₁.power \ t₂.power) *
                      BoolPoly.powerSum (t₂.power \ t₁.power) +
                    BoolPoly.powerSum (t₁.power \ t₂.power) *
                      BoolPoly.powerSum (t₂.power \ t₁.power) *
                      BoolPoly.powerSum (t₁.power ∩ t₂.power)) := by
                rw [hFB, hFC, hRVeq,
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base ∪ (t₂.power \ t₁.power)),
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base) (t₂.power \ t₁.power),
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base) (t₁.power ∩ t₂.power)]
                ring
            _ = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                  (BoolPoly.powerSum t₁.power * BoolPoly.powerSum t₂.power) := by
                rw [← powerSum_mul_decomp]
            _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                  (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by
                rw [← BoolPoly.monomial_mul]; ring
        · dsimp only [MulRule.expectedSize]
          refine size_three_rule17_shape ?_
          intro h
          obtain ⟨c, hc⟩ := hCne
          have hcU : c ∈ t₁.power := (Finset.mem_inter.mp hc).1
          have hcV : c ∈ t₂.power := (Finset.mem_inter.mp hc).2
          have hcmem : c ∈ t₁.base ∪ t₂.base ∪ (t₂.power \ t₁.power) :=
            h ▸ Finset.mem_union_right _ hcV
          rcases Finset.mem_union.mp hcmem with hR | hB
          · rcases Finset.mem_union.mp hR with hS | hT
            · exact Finset.disjoint_left.mp hSV hS hcV
            · exact Finset.disjoint_left.mp hTU hT hcU
          · exact (Finset.mem_sdiff.mp hB).2 hcU
    · simp only [hA1, dite_false]
      have hA1eq : (t₁.power \ t₂.power).card = 1 := by omega
      by_cases hB1 : 1 < (t₂.power \ t₁.power).card
      · -- Rule 18
        simp only [hB1, dite_true]
        refine ⟨?_, ?_⟩
        · simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
            PowerTerm.eval_ofBase, PowerTerm.eval_of_power_nonempty hUne,
            PowerTerm.eval_of_power_nonempty hVne]
          have hRUeq : t₁.base ∪ t₂.base ∪ t₁.power =
              t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power) ∪ (t₁.power ∩ t₂.power) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            tauto
          have hFA := powerSum_of_card_one hA1eq
          have hFC := powerSum_of_card_one hC1
          calc BoolPoly.monomial (t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power)) *
                BoolPoly.powerSum (t₂.power \ t₁.power) +
                BoolPoly.monomial (t₁.base ∪ t₂.base ∪ t₁.power) *
                BoolPoly.powerSum (t₂.power \ t₁.power) +
                BoolPoly.monomial (t₁.base ∪ t₂.base ∪ t₁.power ∩ t₂.power)
              = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                  (BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                    BoolPoly.powerSum (t₁.power \ t₂.power) *
                      BoolPoly.powerSum (t₂.power \ t₁.power) +
                    BoolPoly.powerSum (t₁.power \ t₂.power) *
                      BoolPoly.powerSum (t₂.power \ t₁.power) *
                      BoolPoly.powerSum (t₁.power ∩ t₂.power)) := by
                rw [hFA, hFC, hRUeq,
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power)),
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base) (t₁.power \ t₂.power),
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base) (t₁.power ∩ t₂.power)]
                ring
            _ = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                  (BoolPoly.powerSum t₁.power * BoolPoly.powerSum t₂.power) := by
                rw [← powerSum_mul_decomp]
            _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                  (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by
                rw [← BoolPoly.monomial_mul]; ring
        · dsimp only [MulRule.expectedSize]
          refine size_three_rule17_shape ?_
          intro h
          obtain ⟨c, hc⟩ := hCne
          have hcU : c ∈ t₁.power := (Finset.mem_inter.mp hc).1
          have hcV : c ∈ t₂.power := (Finset.mem_inter.mp hc).2
          have hcmem : c ∈ t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power) :=
            h ▸ Finset.mem_union_right _ hcU
          rcases Finset.mem_union.mp hcmem with hR | hA
          · rcases Finset.mem_union.mp hR with hS | hT
            · exact Finset.disjoint_left.mp hSV hS hcV
            · exact Finset.disjoint_left.mp hTU hT hcU
          · exact (Finset.mem_sdiff.mp hA).2 hcV
      · -- Rule 19
        simp only [hB1, dite_false]
        have hB1eq : (t₂.power \ t₁.power).card = 1 := by omega
        refine ⟨?_, ?_⟩
        · simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofBase,
            PowerTerm.eval_of_power_nonempty hUne, PowerTerm.eval_of_power_nonempty hVne]
          have hUVeq : t₁.power ∪ t₂.power =
              t₁.power \ t₂.power ∪ t₂.power \ t₁.power ∪ t₁.power ∩ t₂.power := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            tauto
          have hFA := powerSum_of_card_one hA1eq
          have hFB := powerSum_of_card_one hB1eq
          have hFC := powerSum_of_card_one hC1
          calc BoolPoly.monomial (t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power) ∪
                  (t₂.power \ t₁.power)) +
                BoolPoly.monomial (t₁.base ∪ t₂.base ∪ t₁.power ∪ t₂.power) +
                BoolPoly.monomial (t₁.base ∪ t₂.base ∪ t₁.power ∩ t₂.power)
              = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                  (BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                    BoolPoly.powerSum (t₁.power \ t₂.power) *
                      BoolPoly.powerSum (t₂.power \ t₁.power) +
                    BoolPoly.powerSum (t₁.power \ t₂.power) *
                      BoolPoly.powerSum (t₂.power \ t₁.power) *
                      BoolPoly.powerSum (t₁.power ∩ t₂.power)) := by
                rw [Finset.union_assoc (t₁.base ∪ t₂.base) t₁.power t₂.power, hUVeq,
                  hFA, hFB, hFC,
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power)),
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base) (t₁.power \ t₂.power),
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base),
                  ← BoolPoly.monomial_mul (t₁.power \ t₂.power ∪ t₂.power \ t₁.power),
                  ← BoolPoly.monomial_mul (t₁.power \ t₂.power) (t₂.power \ t₁.power),
                  ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base) (t₁.power ∩ t₂.power)]
                ring
            _ = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                  (BoolPoly.powerSum t₁.power * BoolPoly.powerSum t₂.power) := by
                rw [← powerSum_mul_decomp]
            _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                  (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by
                rw [← BoolPoly.monomial_mul]; ring
        · dsimp only [MulRule.expectedSize]
          have hAne : (t₁.power \ t₂.power).Nonempty := Finset.card_pos.mp (by omega)
          refine size_three_of_distinct_bases ?_ ?_ ?_
          · intro h
            obtain ⟨c, hc⟩ := hCne
            have hcU : c ∈ t₁.power := (Finset.mem_inter.mp hc).1
            have hcV : c ∈ t₂.power := (Finset.mem_inter.mp hc).2
            have hcmem : c ∈ t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power) ∪
                (t₂.power \ t₁.power) :=
              h ▸ Finset.mem_union_right _ hcV
            rcases Finset.mem_union.mp hcmem with h1 | hB
            · rcases Finset.mem_union.mp h1 with hR | hA
              · rcases Finset.mem_union.mp hR with hS | hT
                · exact Finset.disjoint_left.mp hSV hS hcV
                · exact Finset.disjoint_left.mp hTU hT hcU
              · exact (Finset.mem_sdiff.mp hA).2 hcV
            · exact (Finset.mem_sdiff.mp hB).2 hcU
          · intro h
            obtain ⟨a, ha⟩ := hAne
            have haU : a ∈ t₁.power := (Finset.mem_sdiff.mp ha).1
            have haV : a ∉ t₂.power := (Finset.mem_sdiff.mp ha).2
            have hamem : a ∈ t₁.base ∪ t₂.base ∪ t₁.power ∩ t₂.power :=
              h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ ha)
            rcases Finset.mem_union.mp hamem with hR | hC
            · rcases Finset.mem_union.mp hR with hS | hT
              · exact Finset.disjoint_left.mp t₁.disjoint hS haU
              · exact Finset.disjoint_left.mp hTU hT haU
            · exact haV (Finset.mem_inter.mp hC).2
          · intro h
            obtain ⟨a, ha⟩ := hAne
            have haU : a ∈ t₁.power := (Finset.mem_sdiff.mp ha).1
            have haV : a ∉ t₂.power := (Finset.mem_sdiff.mp ha).2
            have hamem : a ∈ t₁.base ∪ t₂.base ∪ t₁.power ∩ t₂.power :=
              h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ haU)
            rcases Finset.mem_union.mp hamem with hR | hC
            · rcases Finset.mem_union.mp hR with hS | hT
              · exact Finset.disjoint_left.mp t₁.disjoint hS haU
              · exact Finset.disjoint_left.mp hTU hT haU
            · exact haV (Finset.mem_inter.mp hC).2
  · simp only [hC1, dite_false]
    by_cases hAB0 : (t₁.power \ t₂.power).card = 0 ∨ (t₂.power \ t₁.power).card = 0
    · -- Rule 20
      simp only [hAB0, dite_true]
      refine ⟨?_, by simp [MulRule.expectedSize]⟩
      simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
        PowerTerm.eval_of_power_nonempty hUne, PowerTerm.eval_of_power_nonempty hVne]
      have hmul : BoolPoly.powerSum t₁.power * BoolPoly.powerSum t₂.power =
          BoolPoly.powerSum (t₁.power ∩ t₂.power) := by
        rw [powerSum_mul_decomp]
        rcases hAB0 with hA0 | hB0
        · rw [powerSum_of_card_zero hA0, zero_mul, add_zero, zero_mul, add_zero]
        · rw [powerSum_of_card_zero hB0, mul_zero, add_zero, zero_mul, add_zero]
      rw [← hmul, ← BoolPoly.monomial_mul]
      ring
    · simp only [hAB0, dite_false]
      have hApos : 0 < (t₁.power \ t₂.power).card := by omega
      have hBpos : 0 < (t₂.power \ t₁.power).card := by omega
      by_cases hA1 : 1 < (t₁.power \ t₂.power).card
      · simp only [hA1, dite_true]
        by_cases hB1 : 1 < (t₂.power \ t₁.power).card
        · -- Rule 21
          simp only [hB1, dite_true]
          refine ⟨?_, ?_⟩
          · simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm,
              PowerTerm.eval_ofPower, PowerTerm.eval_of_power_nonempty hUne,
              PowerTerm.eval_of_power_nonempty hVne]
            rw [← mul_add, ← mul_add, ← BoolPoly.powerSum_mul_powerSum, ← BoolPoly.monomial_mul]
            ring
          · dsimp only [MulRule.expectedSize]
            have hAne : (t₁.power \ t₂.power).Nonempty := Finset.card_pos.mp hApos
            have hBne : (t₂.power \ t₁.power).Nonempty := Finset.card_pos.mp hBpos
            refine size_three_of_distinct_powers ?_ ?_ ?_
            · intro h
              obtain ⟨b, hb⟩ := hBne
              exact (Finset.mem_sdiff.mp hb).2
                (h ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mp hb).1)
            · intro h
              obtain ⟨a, ha⟩ := hAne
              exact (Finset.mem_sdiff.mp ha).2
                (h ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mp ha).1)
            · intro h
              obtain ⟨a, ha⟩ := hAne
              exact (Finset.mem_sdiff.mp ha).2 (h ▸ (Finset.mem_sdiff.mp ha).1)
        · -- Rule 22
          simp only [hB1, dite_false]
          have hB1eq : (t₂.power \ t₁.power).card = 1 := by omega
          refine ⟨?_, ?_⟩
          · simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm,
              PowerTerm.eval_ofPower, PowerTerm.eval_of_power_nonempty hUne,
              PowerTerm.eval_of_power_nonempty hVne]
            have hFU : BoolPoly.powerSum t₁.power =
                BoolPoly.powerSum (t₁.power \ t₂.power) * BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                BoolPoly.powerSum (t₁.power \ t₂.power) +
                BoolPoly.powerSum (t₁.power ∩ t₂.power) := by
              conv_lhs => rw [← Finset.sdiff_union_inter t₁.power t₂.power]
              exact BoolPoly.powerSum_union _ _
            have hFB := powerSum_of_card_one hB1eq
            calc BoolPoly.monomial (t₁.base ∪ t₂.base ∪ (t₂.power \ t₁.power)) *
                  BoolPoly.powerSum t₁.power +
                  BoolPoly.monomial (t₁.base ∪ t₂.base ∪ (t₂.power \ t₁.power)) *
                  BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                  BoolPoly.monomial (t₁.base ∪ t₂.base) *
                  BoolPoly.powerSum (t₁.power ∩ t₂.power)
                = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                    (BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                      BoolPoly.powerSum (t₁.power \ t₂.power) *
                        BoolPoly.powerSum (t₂.power \ t₁.power) +
                      BoolPoly.powerSum (t₁.power \ t₂.power) *
                        BoolPoly.powerSum (t₂.power \ t₁.power) *
                        BoolPoly.powerSum (t₁.power ∩ t₂.power)) := by
                  rw [← BoolPoly.monomial_mul (t₁.base ∪ t₂.base) (t₂.power \ t₁.power), ← hFB, hFU]
                  set mR := BoolPoly.monomial (t₁.base ∪ t₂.base)
                  set fA := BoolPoly.powerSum (t₁.power \ t₂.power)
                  set fB := BoolPoly.powerSum (t₂.power \ t₁.power)
                  set fC := BoolPoly.powerSum (t₁.power ∩ t₂.power)
                  have hcancel : mR * fB * fC + mR * fB * fC = 0 := BoolPoly.add_self _
                  calc mR * fB * (fA * fC + fA + fC) + mR * fB * fC + mR * fC
                      = (mR * fB * fC + mR * fB * fC) +
                          mR * (fC + fA * fB + fA * fB * fC) := by ring
                    _ = mR * (fC + fA * fB + fA * fB * fC) := by rw [hcancel, zero_add]
              _ = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                    (BoolPoly.powerSum t₁.power * BoolPoly.powerSum t₂.power) := by
                  rw [← powerSum_mul_decomp]
              _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                    (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by
                  rw [← BoolPoly.monomial_mul]; ring
          · dsimp only [MulRule.expectedSize]
            have hAne : (t₁.power \ t₂.power).Nonempty := Finset.card_pos.mp hApos
            have hBne : (t₂.power \ t₁.power).Nonempty := Finset.card_pos.mp hBpos
            refine size_three_rule22_shape ?_ ?_
            · intro h
              obtain ⟨a, ha⟩ := hAne
              exact (Finset.mem_sdiff.mp ha).2
                (Finset.mem_inter.mp (h ▸ (Finset.mem_sdiff.mp ha).1)).2
            · intro h
              obtain ⟨b, hb⟩ := hBne
              have hbV : b ∈ t₂.power := (Finset.mem_sdiff.mp hb).1
              have hbR : b ∈ t₁.base ∪ t₂.base := h ▸ Finset.mem_union_right _ hb
              rcases Finset.mem_union.mp hbR with hS | hT
              · exact Finset.disjoint_left.mp hSV hS hbV
              · exact Finset.disjoint_left.mp t₂.disjoint hT hbV
      · simp only [hA1, dite_false]
        have hA1eq : (t₁.power \ t₂.power).card = 1 := by omega
        by_cases hB1 : 1 < (t₂.power \ t₁.power).card
        · -- Rule 23
          simp only [hB1, dite_true]
          refine ⟨?_, ?_⟩
          · simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm,
              PowerTerm.eval_ofPower, PowerTerm.eval_of_power_nonempty hUne,
              PowerTerm.eval_of_power_nonempty hVne]
            have hFV : BoolPoly.powerSum t₂.power =
                BoolPoly.powerSum (t₂.power \ t₁.power) * BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                BoolPoly.powerSum (t₂.power \ t₁.power) +
                BoolPoly.powerSum (t₁.power ∩ t₂.power) := by
              conv_lhs => rw [← Finset.sdiff_union_inter t₂.power t₁.power, Finset.inter_comm]
              exact BoolPoly.powerSum_union _ _
            have hFA := powerSum_of_card_one hA1eq
            calc BoolPoly.monomial (t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power)) *
                  BoolPoly.powerSum t₂.power +
                  BoolPoly.monomial (t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power)) *
                  BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                  BoolPoly.monomial (t₁.base ∪ t₂.base) *
                  BoolPoly.powerSum (t₁.power ∩ t₂.power)
                = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                    (BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                      BoolPoly.powerSum (t₁.power \ t₂.power) *
                        BoolPoly.powerSum (t₂.power \ t₁.power) +
                      BoolPoly.powerSum (t₁.power \ t₂.power) *
                        BoolPoly.powerSum (t₂.power \ t₁.power) *
                        BoolPoly.powerSum (t₁.power ∩ t₂.power)) := by
                  rw [← BoolPoly.monomial_mul (t₁.base ∪ t₂.base) (t₁.power \ t₂.power), ← hFA, hFV]
                  set mR := BoolPoly.monomial (t₁.base ∪ t₂.base)
                  set fA := BoolPoly.powerSum (t₁.power \ t₂.power)
                  set fB := BoolPoly.powerSum (t₂.power \ t₁.power)
                  set fC := BoolPoly.powerSum (t₁.power ∩ t₂.power)
                  have hcancel : mR * fA * fC + mR * fA * fC = 0 := BoolPoly.add_self _
                  calc mR * fA * (fB * fC + fB + fC) + mR * fA * fC + mR * fC
                      = (mR * fA * fC + mR * fA * fC) +
                          mR * (fC + fA * fB + fA * fB * fC) := by ring
                    _ = mR * (fC + fA * fB + fA * fB * fC) := by rw [hcancel, zero_add]
              _ = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                    (BoolPoly.powerSum t₁.power * BoolPoly.powerSum t₂.power) := by
                  rw [← powerSum_mul_decomp]
              _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                    (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by
                  rw [← BoolPoly.monomial_mul]; ring
          · dsimp only [MulRule.expectedSize]
            have hAne : (t₁.power \ t₂.power).Nonempty := Finset.card_pos.mp hApos
            have hBne : (t₂.power \ t₁.power).Nonempty := Finset.card_pos.mp hBpos
            refine size_three_rule22_shape ?_ ?_
            · intro h
              obtain ⟨b, hb⟩ := hBne
              exact (Finset.mem_sdiff.mp hb).2
                (Finset.mem_inter.mp (h ▸ (Finset.mem_sdiff.mp hb).1)).1
            · intro h
              obtain ⟨a, ha⟩ := hAne
              have haU : a ∈ t₁.power := (Finset.mem_sdiff.mp ha).1
              have haR : a ∈ t₁.base ∪ t₂.base := h ▸ Finset.mem_union_right _ ha
              rcases Finset.mem_union.mp haR with hS | hT
              · exact Finset.disjoint_left.mp t₁.disjoint hS haU
              · exact Finset.disjoint_left.mp hTU hT haU
        · -- Rule 24
          simp only [hB1, dite_false]
          have hB1eq : (t₂.power \ t₁.power).card = 1 := by omega
          refine ⟨?_, ?_⟩
          · simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm,
              PowerTerm.eval_ofPower, PowerTerm.eval_ofBase,
              PowerTerm.eval_of_power_nonempty hUne, PowerTerm.eval_of_power_nonempty hVne]
            have hFA := powerSum_of_card_one hA1eq
            have hFB := powerSum_of_card_one hB1eq
            calc BoolPoly.monomial (t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power) ∪
                    (t₂.power \ t₁.power)) *
                  BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                  BoolPoly.monomial (t₁.base ∪ t₂.base) *
                  BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                  BoolPoly.monomial (t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power) ∪
                    (t₂.power \ t₁.power))
                = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                    (BoolPoly.powerSum (t₁.power ∩ t₂.power) +
                      BoolPoly.powerSum (t₁.power \ t₂.power) *
                        BoolPoly.powerSum (t₂.power \ t₁.power) +
                      BoolPoly.powerSum (t₁.power \ t₂.power) *
                        BoolPoly.powerSum (t₂.power \ t₁.power) *
                        BoolPoly.powerSum (t₁.power ∩ t₂.power)) := by
                  rw [← BoolPoly.monomial_mul (t₁.base ∪ t₂.base ∪ (t₁.power \ t₂.power)),
                    ← BoolPoly.monomial_mul (t₁.base ∪ t₂.base) (t₁.power \ t₂.power),
                    ← hFA, ← hFB]
                  ring
              _ = BoolPoly.monomial (t₁.base ∪ t₂.base) *
                    (BoolPoly.powerSum t₁.power * BoolPoly.powerSum t₂.power) := by
                  rw [← powerSum_mul_decomp]
              _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                    (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by
                  rw [← BoolPoly.monomial_mul]; ring
          · dsimp only [MulRule.expectedSize]
            have hAne : (t₁.power \ t₂.power).Nonempty := Finset.card_pos.mp hApos
            refine size_three_rule17_shape ?_
            intro h
            obtain ⟨a, ha⟩ := hAne
            have haU : a ∈ t₁.power := (Finset.mem_sdiff.mp ha).1
            have haR : a ∈ t₁.base ∪ t₂.base :=
              h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ ha)
            rcases Finset.mem_union.mp haR with hS | hT
            · exact Finset.disjoint_left.mp t₁.disjoint hS haU
            · exact Finset.disjoint_left.mp hTU hT haU

/-- Joint soundness and exact-size verification across all 24 rules of Table `ex:multip2`. -/
private theorem mulAtomicWithRule_spec (e f : AtomicExpr ι) :
    (mulAtomicWithRule e f).2.eval = e.eval * f.eval ∧
      (mulAtomicWithRule e f).2.size = (mulAtomicWithRule e f).1.expectedSize := by
  unfold mulAtomicWithRule
  cases e with
  | zero => exact ⟨by simp, by simp [MulRule.expectedSize]⟩
  | one =>
    cases f <;> exact ⟨by simp, by simp [MulRule.expectedSize]⟩
  | term t₁ =>
    cases f with
    | zero => exact ⟨by simp, by simp [MulRule.expectedSize]⟩
    | one => exact ⟨by simp, by simp [MulRule.expectedSize]⟩
    | term t₂ =>
      dsimp only
      by_cases hU0 : t₁.power = ∅
      · simp only [hU0, dite_true]
        by_cases hV0 : t₂.power = ∅
        · -- Rule 4
          simp only [hV0, dite_true]
          exact ⟨by
            simp [PowerTerm.eval_of_power_eq_empty hU0, PowerTerm.eval_of_power_eq_empty hV0,
              BoolPoly.monomial_mul],
            by simp [MulRule.expectedSize]⟩
        · simp only [hV0, dite_false]
          have hVne : t₂.power.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV0
          by_cases hSV : Disjoint t₁.base t₂.power
          · -- Rule 5
            simp only [hSV, dite_true]
            refine ⟨?_, by simp [MulRule.expectedSize]⟩
            simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
              AtomicExpr.eval_term, PowerTerm.eval_of_power_eq_empty hU0,
              PowerTerm.eval_of_power_nonempty hVne]
            rw [← BoolPoly.monomial_mul, mul_assoc]
          · -- Rule 7
            simp only [hSV, dite_false]
            refine ⟨?_, by simp [MulRule.expectedSize]⟩
            simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofBase, AtomicExpr.eval_term,
              PowerTerm.eval_of_power_eq_empty hU0, PowerTerm.eval_of_power_nonempty hVne]
            calc BoolPoly.monomial (t₁.base ∪ t₂.base)
                = BoolPoly.monomial t₁.base * BoolPoly.monomial t₂.base :=
                  (BoolPoly.monomial_mul _ _).symm
              _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₂.power *
                    BoolPoly.monomial t₂.base := by
                  rw [BoolPoly.monomial_mul_powerSum_of_not_disjoint hSV]
              _ = BoolPoly.monomial t₁.base *
                    (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by ring
      · simp only [hU0, dite_false]
        have hUne : t₁.power.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU0
        by_cases hV0 : t₂.power = ∅
        · simp only [hV0, dite_true]
          by_cases hTU : Disjoint t₂.base t₁.power
          · -- Rule 6
            simp only [hTU, dite_true]
            refine ⟨?_, by simp [MulRule.expectedSize]⟩
            simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower, AtomicExpr.eval_term,
              PowerTerm.eval_of_power_nonempty hUne, PowerTerm.eval_of_power_eq_empty hV0]
            rw [← BoolPoly.monomial_mul]
            ring
          · -- Rule 8
            simp only [hTU, dite_false]
            refine ⟨?_, by simp [MulRule.expectedSize]⟩
            simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofBase, AtomicExpr.eval_term,
              PowerTerm.eval_of_power_nonempty hUne, PowerTerm.eval_of_power_eq_empty hV0]
            calc BoolPoly.monomial (t₁.base ∪ t₂.base)
                = BoolPoly.monomial t₁.base * BoolPoly.monomial t₂.base :=
                  (BoolPoly.monomial_mul _ _).symm
              _ = BoolPoly.monomial t₁.base *
                    (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₁.power) := by
                  rw [BoolPoly.monomial_mul_powerSum_of_not_disjoint hTU]
              _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                    BoolPoly.monomial t₂.base := by ring
        · simp only [hV0, dite_false]
          have hVne : t₂.power.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV0
          by_cases hUV : Disjoint t₁.power t₂.power
          · simp only [hUV, dite_true]
            by_cases hSV : Disjoint t₁.base t₂.power
            · simp only [hSV, dite_true]
              by_cases hTU : Disjoint t₂.base t₁.power
              · -- Rule 9
                simp only [hTU, dite_true]
                refine ⟨?_, ?_⟩
                · simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm,
                    PowerTerm.eval_ofPower, AtomicExpr.eval_term,
                    PowerTerm.eval_of_power_nonempty hUne, PowerTerm.eval_of_power_nonempty hVne]
                  rw [← mul_add, ← mul_add, ← BoolPoly.powerSum_mul_powerSum,
                    ← BoolPoly.monomial_mul]
                  ring
                · dsimp only [MulRule.expectedSize]
                  refine size_three_of_distinct_powers ?_ ?_ ?_
                  · intro h
                    obtain ⟨v, hv⟩ := hVne
                    exact Finset.disjoint_left.mp hUV (h ▸ Finset.mem_union_right _ hv) hv
                  · intro h
                    obtain ⟨u, hu⟩ := hUne
                    exact Finset.disjoint_left.mp hUV hu (h ▸ Finset.mem_union_left _ hu)
                  · intro h
                    obtain ⟨u, hu⟩ := hUne
                    exact Finset.disjoint_left.mp hUV hu (h ▸ hu)
              · -- Rule 11
                simp only [hTU, dite_false]
                refine ⟨?_, by simp [MulRule.expectedSize]⟩
                simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
                  AtomicExpr.eval_term, PowerTerm.eval_of_power_nonempty hUne,
                  PowerTerm.eval_of_power_nonempty hVne]
                calc BoolPoly.monomial (t₁.base ∪ t₂.base) * BoolPoly.powerSum t₂.power
                    = BoolPoly.monomial t₁.base *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₁.power) *
                        BoolPoly.powerSum t₂.power := by
                      rw [BoolPoly.monomial_mul_powerSum_of_not_disjoint hTU,
                        ← BoolPoly.monomial_mul]
                  _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by ring
            · simp only [hSV, dite_false]
              by_cases hTU : Disjoint t₂.base t₁.power
              · -- Rule 10
                simp only [hTU, dite_true]
                refine ⟨?_, by simp [MulRule.expectedSize]⟩
                simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
                  AtomicExpr.eval_term, PowerTerm.eval_of_power_nonempty hUne,
                  PowerTerm.eval_of_power_nonempty hVne]
                calc BoolPoly.monomial (t₁.base ∪ t₂.base) * BoolPoly.powerSum t₁.power
                    = (BoolPoly.monomial t₁.base * BoolPoly.powerSum t₂.power) *
                        BoolPoly.monomial t₂.base * BoolPoly.powerSum t₁.power := by
                      rw [BoolPoly.monomial_mul_powerSum_of_not_disjoint hSV,
                        ← BoolPoly.monomial_mul]
                  _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by ring
              · -- Rule 12
                simp only [hTU, dite_false]
                refine ⟨?_, by simp [MulRule.expectedSize]⟩
                simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofBase,
                  AtomicExpr.eval_term, PowerTerm.eval_of_power_nonempty hUne,
                  PowerTerm.eval_of_power_nonempty hVne]
                calc BoolPoly.monomial (t₁.base ∪ t₂.base)
                    = (BoolPoly.monomial t₁.base * BoolPoly.powerSum t₂.power) *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₁.power) := by
                      rw [BoolPoly.monomial_mul_powerSum_of_not_disjoint hSV,
                        BoolPoly.monomial_mul_powerSum_of_not_disjoint hTU,
                        ← BoolPoly.monomial_mul]
                  _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by ring
          · simp only [hUV, dite_false]
            by_cases hSV : Disjoint t₁.base t₂.power
            · simp only [hSV, dite_true]
              by_cases hTU : Disjoint t₂.base t₁.power
              · -- Rules 16–24
                simp only [hTU, dite_true]
                simpa only [AtomicExpr.eval_term] using mulCoreOverlap_spec t₁ t₂ _ _ hUV hSV hTU
              · -- Rule 14
                simp only [hTU, dite_false]
                refine ⟨?_, by simp [MulRule.expectedSize]⟩
                simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
                  AtomicExpr.eval_term, PowerTerm.eval_of_power_nonempty hUne,
                  PowerTerm.eval_of_power_nonempty hVne]
                calc BoolPoly.monomial (t₁.base ∪ t₂.base) * BoolPoly.powerSum t₂.power
                    = BoolPoly.monomial t₁.base *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₁.power) *
                        BoolPoly.powerSum t₂.power := by
                      rw [BoolPoly.monomial_mul_powerSum_of_not_disjoint hTU,
                        ← BoolPoly.monomial_mul]
                  _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by ring
            · simp only [hSV, dite_false]
              by_cases hTU : Disjoint t₂.base t₁.power
              · -- Rule 13
                simp only [hTU, dite_true]
                refine ⟨?_, by simp [MulRule.expectedSize]⟩
                simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
                  AtomicExpr.eval_term, PowerTerm.eval_of_power_nonempty hUne,
                  PowerTerm.eval_of_power_nonempty hVne]
                calc BoolPoly.monomial (t₁.base ∪ t₂.base) * BoolPoly.powerSum t₁.power
                    = (BoolPoly.monomial t₁.base * BoolPoly.powerSum t₂.power) *
                        BoolPoly.monomial t₂.base * BoolPoly.powerSum t₁.power := by
                      rw [BoolPoly.monomial_mul_powerSum_of_not_disjoint hSV,
                        ← BoolPoly.monomial_mul]
                  _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by ring
              · -- Rule 15
                simp only [hTU, dite_false]
                refine ⟨?_, by simp [MulRule.expectedSize]⟩
                simp only [PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofBase,
                  AtomicExpr.eval_term, PowerTerm.eval_of_power_nonempty hUne,
                  PowerTerm.eval_of_power_nonempty hVne]
                calc BoolPoly.monomial (t₁.base ∪ t₂.base)
                    = (BoolPoly.monomial t₁.base * BoolPoly.powerSum t₂.power) *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₁.power) := by
                      rw [BoolPoly.monomial_mul_powerSum_of_not_disjoint hSV,
                        BoolPoly.monomial_mul_powerSum_of_not_disjoint hTU,
                        ← BoolPoly.monomial_mul]
                  _ = BoolPoly.monomial t₁.base * BoolPoly.powerSum t₁.power *
                        (BoolPoly.monomial t₂.base * BoolPoly.powerSum t₂.power) := by ring

/-- Semantic soundness of all 24 rules of Table `ex:multip2`:
`⟦mulAtomic e f⟧ = ⟦e⟧ * ⟦f⟧`. -/
theorem mulAtomic_eval (e f : AtomicExpr ι) :
    (mulAtomic e f).eval = e.eval * f.eval :=
  (mulAtomicWithRule_spec e f).1

/-- Exact atomic-term size match against the `Size` column (1 or 3) of Table `ex:multip2`. -/
theorem mulAtomic_size_eq_expected (e f : AtomicExpr ι) :
    (mulAtomic e f).size = (mulRuleOf e f).expectedSize :=
  (mulAtomicWithRule_spec e f).2

/-- Every atomic product rewrites to a power term polynomial of size at most 3. -/
theorem mulAtomic_size_le_three (e f : AtomicExpr ι) :
    (mulAtomic e f).size ≤ 3 := by
  rw [mulAtomic_size_eq_expected]
  exact (mulRuleOf e f).expectedSize_le_three

/-- **Theorem (Multiplication Rewriting Principle, `Appendix B`, `maintheorem`,
`main.tex:461-466`)**:
For any two atomic expressions `e, f` (power terms `S.P_U, T.P_V ∈ T` or constants `S_∅.P_∅`,
`S_I.P_∅`), the product `e ⊙ f` is semantically equivalent to the well-formed power term polynomial
`mulAtomic e f` produced by the 24-rule case analysis of Table `ex:multip2`, which contains at most
three atomic terms (and matches the `Size` column of Table `ex:multip2` verbatim). -/
theorem multiplication_rewriting_principle (e f : AtomicExpr ι) :
    (mulAtomic e f).eval = e.eval * f.eval ∧
      BoolPoly.ofFamily (mulAtomic e f).family = e.eval * f.eval ∧
      (mulAtomic e f).size = (mulRuleOf e f).expectedSize ∧
      (mulAtomic e f).size ≤ 3 :=
  ⟨mulAtomic_eval e f,
   (PowerTermPoly.ofFamily_family (mulAtomic e f)).trans (mulAtomic_eval e f),
   mulAtomic_size_eq_expected e f,
   mulAtomic_size_le_three e f⟩

private def mkBase10 (S : Finset (Fin 10)) (hS : S.Nonempty) : AtomicExpr (Fin 10) :=
  .term ⟨S, ∅, Finset.disjoint_empty_right S, by simp, fun _ => hS⟩

private def mkPow10 (S U : Finset (Fin 10)) (hSU : Disjoint S U) (hU : 1 < U.card) :
    AtomicExpr (Fin 10) :=
  .term ⟨S, U, hSU, Nat.ne_of_gt hU, fun h => by subst h; simp at hU⟩

/-- **Exhaustive non-vacuity of Table `ex:multip2`**: every single one of the 24 multiplication
rules (`rule1`–`rule24`) is genuinely inhabited on concrete non-degenerate atomic expressions over
`Fin 10` and attains its exact tabulated size (`1` or `3`). -/
theorem mulRule_inhabited (r : MulRule) :
    ∃ e f : AtomicExpr (Fin 10),
      mulRuleOf e f = r ∧ (mulAtomic e f).size = r.expectedSize := by
  have hcheck : ∀ e f : AtomicExpr (Fin 10), mulRuleOf e f = r →
      mulRuleOf e f = r ∧ (mulAtomic e f).size = r.expectedSize := fun e f h =>
    ⟨h, by rw [mulAtomic_size_eq_expected, h]⟩
  cases r with
  | rule1 => exact ⟨.zero, mkBase10 {0} (by decide), hcheck _ _ rfl⟩
  | rule2 => exact ⟨.one, mkBase10 {0} (by decide), hcheck _ _ rfl⟩
  | rule3 => exact ⟨mkBase10 {0} (by decide), .one, hcheck _ _ rfl⟩
  | rule4 => exact ⟨mkBase10 {0} (by decide), mkBase10 {1} (by decide), hcheck _ _ (by decide)⟩
  | rule5 =>
    exact ⟨mkBase10 {0} (by decide), mkPow10 {1} {2, 3} (by decide) (by decide),
      hcheck _ _ (by decide)⟩
  | rule6 =>
    exact ⟨mkPow10 {0} {1, 2} (by decide) (by decide), mkBase10 {3} (by decide),
      hcheck _ _ (by decide)⟩
  | rule7 =>
    exact ⟨mkBase10 {2} (by decide), mkPow10 {1} {2, 3} (by decide) (by decide),
      hcheck _ _ (by decide)⟩
  | rule8 =>
    exact ⟨mkPow10 {0} {1, 2} (by decide) (by decide), mkBase10 {1} (by decide),
      hcheck _ _ (by decide)⟩
  | rule9 =>
    exact ⟨mkPow10 {0} {1, 2} (by decide) (by decide),
      mkPow10 {3} {4, 5} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule10 =>
    exact ⟨mkPow10 {4} {1, 2} (by decide) (by decide),
      mkPow10 {3} {4, 5} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule11 =>
    exact ⟨mkPow10 {0} {1, 2} (by decide) (by decide),
      mkPow10 {1} {4, 5} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule12 =>
    exact ⟨mkPow10 {4} {1, 2} (by decide) (by decide),
      mkPow10 {1} {4, 5} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule13 =>
    exact ⟨mkPow10 {3} {1, 2} (by decide) (by decide),
      mkPow10 {4} {2, 3} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule14 =>
    exact ⟨mkPow10 {0} {1, 2} (by decide) (by decide),
      mkPow10 {1} {2, 3} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule15 =>
    exact ⟨mkPow10 {3} {1, 2} (by decide) (by decide),
      mkPow10 {1} {2, 3} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule16 =>
    exact ⟨mkPow10 {0} {1, 2, 3} (by decide) (by decide),
      mkPow10 {6} {3, 4, 5} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule17 =>
    exact ⟨mkPow10 {0} {1, 2, 3} (by decide) (by decide),
      mkPow10 {6} {3, 4} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule18 =>
    exact ⟨mkPow10 {0} {2, 3} (by decide) (by decide),
      mkPow10 {6} {3, 4, 5} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule19 =>
    exact ⟨mkPow10 {0} {2, 3} (by decide) (by decide),
      mkPow10 {6} {3, 4} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule20 =>
    exact ⟨mkPow10 {0} {1, 2} (by decide) (by decide),
      mkPow10 {6} {1, 2, 3} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule21 =>
    exact ⟨mkPow10 {0} {1, 2, 3, 4} (by decide) (by decide),
      mkPow10 {7} {3, 4, 5, 6} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule22 =>
    exact ⟨mkPow10 {0} {1, 2, 3, 4} (by decide) (by decide),
      mkPow10 {7} {3, 4, 5} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule23 =>
    exact ⟨mkPow10 {0} {2, 3, 4} (by decide) (by decide),
      mkPow10 {7} {3, 4, 5, 6} (by decide) (by decide), hcheck _ _ (by decide)⟩
  | rule24 =>
    exact ⟨mkPow10 {0} {2, 3, 4} (by decide) (by decide),
      mkPow10 {7} {3, 4, 5} (by decide) (by decide), hcheck _ _ (by decide)⟩

end AtomicMultiplication

/-! ### Power Term Polynomial Multiplication, CNF Encoding, and Ring Algebra (`Section 3.3`) -/

namespace PowerTermPoly

variable {ι : Type*} [DecidableEq ι]

/-- Bilinear multiplication `p ⊙ q` of power term polynomials, obtained by applying the 24-rule
atomic multiplication calculus pairwise and combining results by exclusive disjunction (`⊎`). -/
def mul (p q : PowerTermPoly ι) : PowerTermPoly ι :=
  ∑ e ∈ p.terms, ∑ f ∈ q.terms, mulAtomic e f

/-- Multiplication of power term polynomials is semantically sound:
`⟦p ⊙ q⟧ = ⟦p⟧ * ⟦q⟧`. -/
theorem eval_mul (p q : PowerTermPoly ι) :
    (p.mul q).eval = p.eval * q.eval := by
  unfold mul
  rw [eval_sum]
  calc ∑ e ∈ p.terms, (∑ f ∈ q.terms, mulAtomic e f).eval
      = ∑ e ∈ p.terms, ∑ f ∈ q.terms, (mulAtomic e f).eval :=
        Finset.sum_congr rfl fun e _ => eval_sum q.terms (mulAtomic e)
    _ = ∑ e ∈ p.terms, ∑ f ∈ q.terms, e.eval * f.eval :=
        Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr rfl fun f _ => mulAtomic_eval e f
    _ = (∑ e ∈ p.terms, e.eval) * (∑ f ∈ q.terms, f.eval) := by
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_mul]
    _ = p.eval * q.eval := by rw [eval_eq_sum p, eval_eq_sum q]

/-- Size bound for bilinear multiplication: `(p ⊙ q).size ≤ 3 * p.size * q.size`. -/
theorem size_mul_le (p q : PowerTermPoly ι) :
    (p.mul q).size ≤ 3 * p.size * q.size := by
  unfold mul
  rw [size_eq_card p, size_eq_card q]
  calc (∑ e ∈ p.terms, ∑ f ∈ q.terms, mulAtomic e f).size
      ≤ ∑ e ∈ p.terms, (∑ f ∈ q.terms, mulAtomic e f).size := size_sum_le _ _
    _ ≤ ∑ e ∈ p.terms, ∑ f ∈ q.terms, (mulAtomic e f).size :=
        Finset.sum_le_sum fun e _ => size_sum_le _ _
    _ ≤ ∑ _e ∈ p.terms, ∑ _f ∈ q.terms, 3 :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => mulAtomic_size_le_three e f
    _ = p.terms.card * (q.terms.card * 3) := by simp
    _ = 3 * p.terms.card * q.terms.card := by ring

/-- Variable-free encoding of an arbitrary CNF formula `φ` into a power term polynomial by
multiplying the size-`≤ 3` clause encodings (`Abstract`, `Section 3`, `Conclusion`). -/
def ofCNF (φ : CNF ι) : PowerTermPoly ι :=
  φ.foldr (fun c acc => (ofClause c).mul acc) (ofAtomic .one)

/-- `ofCNF φ` is semantically equivalent to the Boolean polynomial `cnfANF φ`. -/
theorem eval_ofCNF (φ : CNF ι) :
    (ofCNF φ).eval = cnfANF φ := by
  induction φ with
  | nil => simp [ofCNF]
  | cons c φ ih =>
    simp only [ofCNF, List.foldr_cons, eval_mul, eval_ofClause]
    change clauseANF c * (ofCNF φ).eval = cnfANF (c :: φ)
    rw [ih, cnfANF_cons]

end PowerTermPoly

/-! ### Quotient Algebra of Power Term Polynomials (`Section 3.3`, `Conclusion`) -/

/-- Semantic equivalence as a `Setoid` on `PowerTermPoly ι`. -/
def PowerTermPoly.semEquivSetoid (ι : Type*) : Setoid (PowerTermPoly ι) where
  r := PowerTermPoly.SemEquiv
  iseqv := ⟨fun _ => PowerTermPoly.semEquiv_iff.mpr rfl,
    fun h => PowerTermPoly.semEquiv_iff.mpr (PowerTermPoly.semEquiv_iff.mp h).symm,
    fun h1 h2 => PowerTermPoly.semEquiv_iff.mpr
      ((PowerTermPoly.semEquiv_iff.mp h1).trans (PowerTermPoly.semEquiv_iff.mp h2))⟩

/-- The algebra of power term polynomials modulo semantic equivalence (`Section 3.3`). -/
def PowerTermAlgebra (ι : Type*) :=
  Quotient (PowerTermPoly.semEquivSetoid ι)

namespace PowerTermAlgebra

variable {ι : Type*}

/-- Quotient projection `PowerTermPoly ι → PowerTermAlgebra ι`. -/
def mk (p : PowerTermPoly ι) : PowerTermAlgebra ι :=
  Quotient.mk (PowerTermPoly.semEquivSetoid ι) p

/-- Semantic evaluation lifted to `PowerTermAlgebra ι → BoolPoly ι`. -/
noncomputable def toBoolPoly : PowerTermAlgebra ι → BoolPoly ι :=
  Quotient.lift PowerTermPoly.eval fun _ _ h => PowerTermPoly.semEquiv_iff.mp h

/-- `toBoolPoly` on a quotient class is `PowerTermPoly.eval`. -/
@[simp] theorem toBoolPoly_mk (p : PowerTermPoly ι) :
    toBoolPoly (mk p) = p.eval := by
  unfold toBoolPoly mk
  rfl

/-- `toBoolPoly` is injective. -/
theorem toBoolPoly_injective : Function.Injective (toBoolPoly (ι := ι)) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q => exact Quotient.sound (PowerTermPoly.semEquiv_iff.mpr h)

/-- `toBoolPoly` is bijective. -/
theorem toBoolPoly_bijective : Function.Bijective (toBoolPoly (ι := ι)) :=
  ⟨toBoolPoly_injective, fun y => by
    obtain ⟨p, hp⟩ := PowerTermPoly.eval_surjective y
    exact ⟨mk p, hp⟩⟩

/-- Addition on `PowerTermAlgebra ι` induced by exclusive disjunction (`⊎`). -/
def add [DecidableEq ι] : PowerTermAlgebra ι → PowerTermAlgebra ι → PowerTermAlgebra ι :=
  Quotient.lift₂ (fun p q => mk (p + q)) fun p₁ q₁ p₂ q₂ h1 h2 =>
    Quotient.sound (PowerTermPoly.semEquiv_iff.mpr (by
      rw [PowerTermPoly.eval_add, PowerTermPoly.eval_add,
        PowerTermPoly.semEquiv_iff.mp h1, PowerTermPoly.semEquiv_iff.mp h2]))

/-- Multiplication on `PowerTermAlgebra ι` induced by the 24-rule rewriting calculus (`⊙`). -/
def mul [DecidableEq ι] : PowerTermAlgebra ι → PowerTermAlgebra ι → PowerTermAlgebra ι :=
  Quotient.lift₂ (fun p q => mk (p.mul q)) fun p₁ q₁ p₂ q₂ h1 h2 =>
    Quotient.sound (PowerTermPoly.semEquiv_iff.mpr (by
      rw [PowerTermPoly.eval_mul, PowerTermPoly.eval_mul,
        PowerTermPoly.semEquiv_iff.mp h1, PowerTermPoly.semEquiv_iff.mp h2]))

private theorem toBoolPoly_add [DecidableEq ι] (a b : PowerTermAlgebra ι) :
    toBoolPoly (add a b) = toBoolPoly a + toBoolPoly b := by
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
      change (p + q).eval = p.eval + q.eval
      exact PowerTermPoly.eval_add p q

private theorem toBoolPoly_mul [DecidableEq ι] (a b : PowerTermAlgebra ι) :
    toBoolPoly (mul a b) = toBoolPoly a * toBoolPoly b := by
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
      change (p.mul q).eval = p.eval * q.eval
      exact PowerTermPoly.eval_mul p q

/-- Commutative ring structure on `PowerTermAlgebra ι`, mirroring Boolean polynomial arithmetic
over `𝔽₂` (`Section 3.3`, `Conclusion`). -/
instance instCommRing [DecidableEq ι] : CommRing (PowerTermAlgebra ι) where
  zero := mk (PowerTermPoly.ofAtomic .zero)
  one := mk (PowerTermPoly.ofAtomic .one)
  add := add
  mul := mul
  neg a := a
  sub := add
  nsmul n a := if n % 2 = 0 then mk (PowerTermPoly.ofAtomic .zero) else a
  zsmul n a := if n.natAbs % 2 = 0 then mk (PowerTermPoly.ofAtomic .zero) else a
  add_assoc a b c := toBoolPoly_injective (by
    change toBoolPoly (add (add a b) c) = toBoolPoly (add a (add b c))
    simp only [toBoolPoly_add, add_assoc])
  zero_add a := toBoolPoly_injective (by
    change toBoolPoly (add (mk (PowerTermPoly.ofAtomic .zero)) a) = toBoolPoly a
    simp [toBoolPoly_add])
  add_zero a := toBoolPoly_injective (by
    change toBoolPoly (add a (mk (PowerTermPoly.ofAtomic .zero))) = toBoolPoly a
    simp [toBoolPoly_add])
  add_comm a b := toBoolPoly_injective (by
    change toBoolPoly (add a b) = toBoolPoly (add b a)
    simp only [toBoolPoly_add, add_comm])
  nsmul_zero _ := rfl
  nsmul_succ n a := toBoolPoly_injective (by
    change toBoolPoly (if (n + 1) % 2 = 0 then mk (PowerTermPoly.ofAtomic .zero) else a) =
      toBoolPoly (add (if n % 2 = 0 then mk (PowerTermPoly.ofAtomic .zero) else a) a)
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, toBoolPoly_add]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, toBoolPoly_add])
  zsmul_zero' _ := rfl
  zsmul_succ' n a := toBoolPoly_injective (by
    change toBoolPoly (if (n + 1) % 2 = 0 then mk (PowerTermPoly.ofAtomic .zero) else a) =
      toBoolPoly (add (if n % 2 = 0 then mk (PowerTermPoly.ofAtomic .zero) else a) a)
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, toBoolPoly_add]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, toBoolPoly_add])
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel a := toBoolPoly_injective (by
    change toBoolPoly (add a a) = toBoolPoly (mk (PowerTermPoly.ofAtomic .zero))
    simp [toBoolPoly_add])
  left_distrib a b c := toBoolPoly_injective (by
    change toBoolPoly (mul a (add b c)) = toBoolPoly (add (mul a b) (mul a c))
    simp only [toBoolPoly_mul, toBoolPoly_add, mul_add])
  right_distrib a b c := toBoolPoly_injective (by
    change toBoolPoly (mul (add a b) c) = toBoolPoly (add (mul a c) (mul b c))
    simp only [toBoolPoly_mul, toBoolPoly_add, add_mul])
  zero_mul a := toBoolPoly_injective (by
    change toBoolPoly (mul (mk (PowerTermPoly.ofAtomic .zero)) a) =
      toBoolPoly (mk (PowerTermPoly.ofAtomic .zero))
    simp [toBoolPoly_mul])
  mul_zero a := toBoolPoly_injective (by
    change toBoolPoly (mul a (mk (PowerTermPoly.ofAtomic .zero))) =
      toBoolPoly (mk (PowerTermPoly.ofAtomic .zero))
    simp [toBoolPoly_mul])
  mul_assoc a b c := toBoolPoly_injective (by
    change toBoolPoly (mul (mul a b) c) = toBoolPoly (mul a (mul b c))
    simp only [toBoolPoly_mul, mul_assoc])
  one_mul a := toBoolPoly_injective (by
    change toBoolPoly (mul (mk (PowerTermPoly.ofAtomic .one)) a) = toBoolPoly a
    simp [toBoolPoly_mul])
  mul_one a := toBoolPoly_injective (by
    change toBoolPoly (mul a (mk (PowerTermPoly.ofAtomic .one))) = toBoolPoly a
    simp [toBoolPoly_mul])
  mul_comm a b := toBoolPoly_injective (by
    change toBoolPoly (mul a b) = toBoolPoly (mul b a)
    simp only [toBoolPoly_mul, mul_comm])

/-- Every element of `PowerTermAlgebra ι` is idempotent: `a * a = a`. -/
@[simp] theorem mul_self [DecidableEq ι] (a : PowerTermAlgebra ι) : a * a = a :=
  toBoolPoly_injective (by
    change toBoolPoly (mul a a) = toBoolPoly a
    simp [toBoolPoly_mul])

/-- Every element of `PowerTermAlgebra ι` has additive order 2: `a + a = 0`. -/
@[simp] theorem add_self [DecidableEq ι] (a : PowerTermAlgebra ι) : a + a = 0 :=
  toBoolPoly_injective (by
    change toBoolPoly (add a a) = toBoolPoly (mk (PowerTermPoly.ofAtomic .zero))
    simp [toBoolPoly_add])

/-- **Canonical ring isomorphism between the Power Term Polynomial Algebra and the Boolean
polynomial ring (`Section 3.3`, `Conclusion`)**: `PowerTermAlgebra ι ≃+* BoolPoly ι`. -/
noncomputable def equivBoolPoly [DecidableEq ι] :
    PowerTermAlgebra ι ≃+* BoolPoly ι :=
  RingEquiv.ofBijective
    ({ toFun := toBoolPoly
       map_one' := by
         change toBoolPoly (mk (PowerTermPoly.ofAtomic .one)) = 1
         simp
       map_mul' := toBoolPoly_mul
       map_zero' := by
         change toBoolPoly (mk (PowerTermPoly.ofAtomic .zero)) = 0
         simp
       map_add' := toBoolPoly_add } : PowerTermAlgebra ι →+* BoolPoly ι)
    toBoolPoly_bijective

end PowerTermAlgebra

end Papers.arxiv_2603_13854
