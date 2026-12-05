module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03488.Defs
public import Papers.arxiv_2601_03488.DominationAndMod0
public import Papers.arxiv_2601_03488.OddCase
public import Papers.arxiv_2601_03488.ModTwoStructure
public import Papers.arxiv_2601_03488.ModTwoFamilyIII
public import Papers.arxiv_2601_03488.SmallCases

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Quadratic Dominion for $n \equiv 2 \pmod 4$, Exceptional Case $n = 6$, and Main Theorem

Completes the exact enumeration of minimum dominating words for $G_{4t+2} = C_{4t+2} \square P_2$
and assembles the full dominion formula across all $n \ge 3$ from Julian Allagan, *"Exact Dominion
of the Prism Graph: Enumeration by Congruence Class via Cyclic Words"* (`arXiv:2601.03488`).
Standard Lean axioms only.

## Main declarations

- **Decidability and family bijections ($t \ge 2$)**: `instDecidablePredIsMod2FamilyI`,
  `instDecidablePredIsMod2FamilyII`, `minDomWordEquivMod2FamilyI`, `card_isMod2FamilyI`,
  `minDomWordEquivMod2FamilyII`, `card_isMod2FamilyII`, `minDomWordEquivMod2Sum`.
- **Quadratic dominion ($n \equiv 2 \pmod 4$, $n \ge 10$)**: `dominion_prismGraph_mod_two_ge`,
  `dominion_prismGraph_mod_two_of_ge_ten`.
- **Exceptional case $n = 6$ ($t = 1$)**: `twoDMod6Word`, `isMod2FamilyI_twoDMod6Word`,
  `card_isMod2FamilyII_one`, `card_isMod2FamilyI_one`, `dominion_prismGraph_six`.
- **Main theorem and small-cases table**: `dominion_prismGraph`, `table_small_cases`.

## Source correspondence

- `dominion_prismGraph_mod_two_ge`, `dominion_prismGraph_mod_two_of_ge_ten`:
  Theorem `\label{thm:mod2-quadratic}`.
- `twoDMod6Word`, `isMod2FamilyI_twoDMod6Word`: Remark `\label{rem:exceptional}` (at $t = 1$, two
  `D` columns can coexist).
- `dominion_prismGraph_six`: Proposition `\label{prop:exceptional}`.
- `dominion_prismGraph`: Theorem `\label{thm:main-dominion}`.
- `table_small_cases`: Table `\label{tab:small-cases}` (`0_Main.tex:1093-1110`).

## Formalization Notes

- For $n = 4t + 2 \ge 10$ ($t \ge 2$), all six Section 3.4 intermediate lemmas fail (see
  `ModTwoFamilyIII`), yet the quadratic dominion formula $\zeta(G_n) = n(n+2)$ holds via the
  three-family partition `IsMod2FamilyI`, `IsMod2FamilyII`, `IsMod2FamilyIII` of sizes
  $2n$, $4n$, and $n(n - 4)$.
-/

public section

namespace Papers.arxiv_2601_03488

/-! ### 1. Cardinality of Families I and II and Quadratic Dominion ($t \ge 2$) -/

section Mod2Quadratic

noncomputable instance instDecidablePredIsMod2FamilyI {t : ℕ} :
    DecidablePred (@IsMod2FamilyI t) := fun w ↦
  decidable_of_iff' _ (isMod2FamilyI_iff w)

noncomputable instance instDecidablePredIsMod2FamilyII {t : ℕ} :
    DecidablePred (@IsMod2FamilyII t) := fun w ↦
  decidable_of_iff' _ (isMod2FamilyII_iff w)

/-- Explicit bijection between Family I minimum dominating words of length `4 * t + 2`
($t \ge 2$) and `Fin (4 * t + 2) × Bool`. -/
noncomputable def minDomWordEquivMod2FamilyI {t : ℕ} (ht : 2 ≤ t) :
    {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyI w} ≃ Fin (4 * t + 2) × Bool :=
  (Equiv.ofBijective
    (fun x : Fin (4 * t + 2) × Bool ↦
      (⟨wordShiftBack x.1 (mod2FamilyIWord t x.2),
        (isMod2FamilyI_iff_exists_wordShiftBack ht _).mpr ⟨x.1, x.2, rfl⟩⟩ :
        {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyI w}))
    ⟨fun x y hxy ↦ by
       have heq : wordShiftBack x.1 (mod2FamilyIWord t x.2) =
           wordShiftBack y.1 (mod2FamilyIWord t y.2) := congrArg Subtype.val hxy
       have hxI : IsMod2FamilyI (wordShiftBack x.1 (mod2FamilyIWord t x.2)) :=
         (isMod2FamilyI_iff_exists_wordShiftBack ht _).mpr ⟨x.1, x.2, rfl⟩
       obtain ⟨z, _, huniq⟩ := isMod2FamilyI_unique_wordShiftBack ht hxI
       exact (huniq x rfl).trans (huniq y heq).symm,
     fun w ↦ by
       obtain ⟨x, hx, _⟩ := isMod2FamilyI_unique_wordShiftBack ht w.2
       exact ⟨x, Subtype.ext hx.symm⟩⟩).symm

@[simp]
lemma coe_minDomWordEquivMod2FamilyI_symm_apply {t : ℕ} (ht : 2 ≤ t)
    (x : Fin (4 * t + 2) × Bool) :
    ((minDomWordEquivMod2FamilyI ht).symm x).1 =
      wordShiftBack x.1 (mod2FamilyIWord t x.2) := by
  rfl

/-- Exact cardinality of Family I for $G_{4t+2}$ ($t \ge 2$): `2 * (4 * t + 2)`. -/
theorem card_isMod2FamilyI {t : ℕ} (ht : 2 ≤ t) :
    Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyI w} = 2 * (4 * t + 2) := by
  rw [Fintype.card_congr (minDomWordEquivMod2FamilyI ht), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Explicit bijection between Family II minimum dominating words of length `4 * t + 2`
($t \ge 2$) and `Fin (4 * t + 2) × Bool × Bool`. -/
noncomputable def minDomWordEquivMod2FamilyII {t : ℕ} (ht : 2 ≤ t) :
    {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyII w} ≃
      Fin (4 * t + 2) × Bool × Bool :=
  (Equiv.ofBijective
    (fun x : Fin (4 * t + 2) × Bool × Bool ↦
      (⟨wordShiftBack x.1 (mod2FamilyIIWord t x.2.1 x.2.2),
        (isMod2FamilyII_iff_exists_wordShiftBack ht _).mpr
          ⟨x.1, x.2.1, x.2.2, rfl⟩⟩ :
        {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyII w}))
    ⟨fun x y hxy ↦ by
       have heq : wordShiftBack x.1 (mod2FamilyIIWord t x.2.1 x.2.2) =
           wordShiftBack y.1 (mod2FamilyIIWord t y.2.1 y.2.2) := congrArg Subtype.val hxy
       have hxII : IsMod2FamilyII (wordShiftBack x.1 (mod2FamilyIIWord t x.2.1 x.2.2)) :=
         (isMod2FamilyII_iff_exists_wordShiftBack ht _).mpr ⟨x.1, x.2.1, x.2.2, rfl⟩
       obtain ⟨z, _, huniq⟩ := isMod2FamilyII_unique_wordShiftBack ht hxII
       exact (huniq x rfl).trans (huniq y heq).symm,
     fun w ↦ by
       obtain ⟨x, hx, _⟩ := isMod2FamilyII_unique_wordShiftBack ht w.2
       exact ⟨x, Subtype.ext hx.symm⟩⟩).symm

@[simp]
lemma coe_minDomWordEquivMod2FamilyII_symm_apply {t : ℕ} (ht : 2 ≤ t)
    (x : Fin (4 * t + 2) × Bool × Bool) :
    ((minDomWordEquivMod2FamilyII ht).symm x).1 =
      wordShiftBack x.1 (mod2FamilyIIWord t x.2.1 x.2.2) := by
  rfl

/-- Exact cardinality of Family II for $G_{4t+2}$ ($t \ge 2$): `4 * (4 * t + 2)`. -/
theorem card_isMod2FamilyII {t : ℕ} (ht : 2 ≤ t) :
    Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyII w} = 4 * (4 * t + 2) := by
  rw [Fintype.card_congr (minDomWordEquivMod2FamilyII ht), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Disjoint-sum decomposition of minimum dominating words of length `4 * t + 2` into Families
I, II, and III. -/
noncomputable def minDomWordEquivMod2Sum (t : ℕ) :
    {w : Fin (4 * t + 2) → ColLetter // IsMinDomWord w} ≃
      {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyI w} ⊕
        ({w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyII w} ⊕
         {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyIII w}) where
  toFun w :=
    if hI : IsMod2FamilyI w.1 then Sum.inl ⟨w.1, hI⟩
    else if hII : IsMod2FamilyII w.1 then Sum.inr (Sum.inl ⟨w.1, hII⟩)
    else Sum.inr (Sum.inr ⟨w.1, ((mod2_family_trichotomy w.2).resolve_left hI).resolve_left hII⟩)
  invFun
    | Sum.inl w => ⟨w.1, w.2.1⟩
    | Sum.inr (Sum.inl w) => ⟨w.1, w.2.1⟩
    | Sum.inr (Sum.inr w) => ⟨w.1, w.2.1⟩
  left_inv w := by dsimp only; split_ifs <;> rfl
  right_inv x := by
    rcases x with w | w | w
    · dsimp only; split_ifs with hI <;> first | rfl | exact absurd w.2 hI
    · dsimp only; split_ifs with hI hII
      · exact absurd ⟨hI, w.2⟩ (isMod2FamilyI_disjoint_II w.1)
      · rfl
      · exact absurd w.2 hII
    · dsimp only; split_ifs with hI hII
      · exact absurd ⟨hI, w.2⟩ (isMod2FamilyI_disjoint_III w.1)
      · exact absurd ⟨hII, w.2⟩ (isMod2FamilyII_disjoint_III w.1)
      · rfl

private lemma dominion_prismGraph_mod_two_eq_sum {t : ℕ} (ht : 1 ≤ t) :
    dominion (prismGraph (4 * t + 2)) =
      Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyI w} +
        Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyII w} +
        Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyIII w} := by
  rw [dominion_prismGraph_eq_card_isMinDomWord (by omega),
    Fintype.card_congr (minDomWordEquivMod2Sum t), Fintype.card_sum, Fintype.card_sum, add_assoc]

/-- **Quadratic dominion** (`thm:mod2-quadratic`) in parameterized form: for $t \ge 2$,
$\zeta(G_{4t+2}) = (4t + 2)(4t + 4)$. -/
theorem dominion_prismGraph_mod_two_ge {t : ℕ} (ht : 2 ≤ t) :
    dominion (prismGraph (4 * t + 2)) = (4 * t + 2) * (4 * t + 4) := by
  rw [dominion_prismGraph_mod_two_eq_sum (by omega), card_isMod2FamilyI ht,
    card_isMod2FamilyII ht, card_isMod2FamilyIII (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, 4 * t = k + 2 := ⟨4 * t - 2, by omega⟩
  rw [show 4 * t - 2 = k by omega, hk]
  ring

/-- **Quadratic dominion** (`thm:mod2-quadratic`): for $n \ge 10$ with $n \equiv 2 \pmod 4$,
$\zeta(G_n) = n(n + 2)$. -/
theorem dominion_prismGraph_mod_two_of_ge_ten {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    dominion (prismGraph n) = n * (n + 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 2 := ⟨n / 4, by omega⟩
  simpa only [add_assoc] using dominion_prismGraph_mod_two_ge (by omega : 2 ≤ t)

end Mod2Quadratic

/-! ### 2. Exceptional Case $n = 6$ ($t = 1$) -/

section ExceptionalSix

private lemma isDomWord_mod2FamilyIIWord_one (b₁ b₂ : Bool) :
    IsDomWord (mod2FamilyIIWord 1 b₁ b₂) := by
  cases b₁ <;> cases b₂ <;> decide

private lemma wordWeight_mod2FamilyIIWord_one (b₁ b₂ : Bool) :
    wordWeight (mod2FamilyIIWord 1 b₁ b₂) = 4 := by
  cases b₁ <;> cases b₂ <;> decide

private lemma isMod2FamilyII_one_wordShiftBack (p : Fin 6) (b₁ b₂ : Bool) :
    IsMod2FamilyII (t := 1) (wordShiftBack p (mod2FamilyIIWord 1 b₁ b₂)) := by
  have hmin : IsMinDomWord (mod2FamilyIIWord 1 b₁ b₂) :=
    ⟨isDomWord_mod2FamilyIIWord_one b₁ b₂,
      (wordWeight_mod2FamilyIIWord_one b₁ b₂).trans
        (dominationNumber_prismGraph_mod_two (t := 1) le_rfl).symm⟩
  refine ⟨(isMinDomWord_wordShiftBack_iff p _).mpr hmin,
    fun i ↦ mod2FamilyIIWord_ne_D 1 b₁ b₂ _, colAddNat p 2, ?_⟩
  fin_cases p <;> cases b₁ <;> cases b₂ <;> decide

private lemma colExcess_mod2FamilyIIWord_one_eq_two_iff (b₁ b₂ : Bool) (i : Fin 6) :
    colExcess (mod2FamilyIIWord 1 b₁ b₂) i = 2 ↔ i = 2 := by
  fin_cases i <;> cases b₁ <;> cases b₂ <;> decide

private lemma mod2FamilyIIWord_one_inj {p₁ p₂ : Fin 6} {b₁ b₂ b₁' b₂' : Bool}
    (h : wordShiftBack p₁ (mod2FamilyIIWord 1 b₁ b₂) =
      wordShiftBack p₂ (mod2FamilyIIWord 1 b₁' b₂')) :
    p₁ = p₂ ∧ b₁ = b₁' ∧ b₂ = b₂' := by
  have hc2 : colExcess (wordShiftBack p₁ (mod2FamilyIIWord 1 b₁ b₂)) (colAddNat p₂ 2) = 2 := by
    rw [h, wordShiftBack_def, colExcess_wordShift]
    have hidx : colAddNat (colAddNat p₂ 2) (6 - p₂.val) = 2 := by
      fin_cases p₂ <;> decide
    rw [hidx]
    exact (colExcess_mod2FamilyIIWord_one_eq_two_iff b₁' b₂' 2).mpr rfl
  rw [wordShiftBack_def, colExcess_wordShift] at hc2
  have hidx2 := (colExcess_mod2FamilyIIWord_one_eq_two_iff b₁ b₂ _).mp hc2
  have hp : p₁ = p₂ := by
    fin_cases p₁ <;> fin_cases p₂ <;> first | rfl | exact absurd hidx2 (by decide)
  subst hp
  have h1 := congrFun h (colAddNat p₁ 1)
  have h2 := congrFun h (colAddNat p₁ 2)
  rw [wordShiftBack_at_add_of_lt p₁ _ (by decide),
    wordShiftBack_at_add_of_lt p₁ _ (by decide)] at h1 h2
  simp only [mod2FamilyIIWord_apply] at h1 h2
  refine ⟨rfl, ?_, ?_⟩
  · cases b₁ <;> cases b₁' <;> simp_all
  · cases b₂ <;> cases b₂' <;> simp_all

private lemma isMod2FamilyII_one_exists_wordShiftBack {w : Fin 6 → ColLetter}
    (hw : IsMod2FamilyII (t := 1) w) :
    ∃ (p : Fin 6) (b₁ b₂ : Bool), w = wordShiftBack p (mod2FamilyIIWord 1 b₁ b₂) := by
  obtain ⟨hw_min, hnoD, c, hc⟩ := hw
  let p : Fin 6 := colPred (colPred c)
  let u := wordShift p.val w
  have hu_min : IsMinDomWord u := (isMinDomWord_wordShift_iff p.val w).mpr hw_min
  have hu_noD : ∀ j : Fin 6, u j ≠ .D := fun j ↦ hnoD (colAddNat j p.val)
  have hcp : colAddNat (2 : Fin 6) p.val = c := by fin_cases c <;> decide
  have hex2 : colExcess u 2 = 2 := by rw [colExcess_wordShift, hcp]; exact hc
  have hsup2 : colSupply u 2 = 4 := by
    have h2 := colExcess_add_two_of_isDomWord hu_min.1 2; omega
  have hp1 : colPred (1 : Fin 6) = 0 := by decide
  have hs1 : colSucc (1 : Fin 6) = 2 := by decide
  have hp2 : colPred (2 : Fin 6) = 1 := by decide
  have hs2 : colSucc (2 : Fin 6) = 3 := by decide
  have hp3 : colPred (3 : Fin 6) = 2 := by decide
  have hs3 : colSucc (3 : Fin 6) = 4 := by decide
  have hwt_le : ∀ j : Fin 6, (u j).weight ≤ 1 := fun j ↦ by
    have hD := hu_noD j; cases h : u j <;> simp_all
  have hwt1 : (u 1).weight = 1 := by
    have h1 := hwt_le 1; have h2 := hwt_le 2; have h3 := hwt_le 3
    rw [colSupply_def, hp2, hs2] at hsup2; omega
  have hwt2 : (u 2).weight = 1 := by
    have h1 := hwt_le 1; have h2 := hwt_le 2; have h3 := hwt_le 3
    rw [colSupply_def, hp2, hs2] at hsup2; omega
  have hwt3 : (u 3).weight = 1 := by
    have h1 := hwt_le 1; have h2 := hwt_le 2; have h3 := hwt_le 3
    rw [colSupply_def, hp2, hs2] at hsup2; omega
  have hex1_eq : colExcess u 1 = 1 + (u 0).weight := by
    rw [colExcess_def, colSupply_def, hp1, hs1, hwt1, hwt2]; omega
  have hex3_eq : colExcess u 3 = 1 + (u 4).weight := by
    rw [colExcess_def, colSupply_def, hp3, hs3, hwt3, hwt2]; omega
  have hsum : ∑ j : Fin 6, colExcess u j = 4 := sum_colExcess_mod_two (t := 1) le_rfl hu_min
  rw [Fin.sum_univ_six] at hsum
  have hu0 : u 0 = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hu4 : u 4 = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hu3_AB : u 3 = .A ∨ u 3 = .B := (ColLetter.weight_eq_one_iff _).mp hwt3
  have hu2_AB : u 2 = .A ∨ u 2 = .B := (ColLetter.weight_eq_one_iff _).mp hwt2
  have hu5_eq : u 5 = (u 3).rowSwap := by
    have hcomp := c_forces_comp_of_isDomWord hu_min.1 hu4 ⟨hu_noD _, hu_noD _⟩
    rw [show colPred (4 : Fin 6) = 3 by decide, show colSucc (4 : Fin 6) = 5 by decide] at hcomp
    rcases hu3_AB with h | h <;> rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hu1_eq : u 1 = u 3 := by
    have hcomp := c_forces_comp_of_isDomWord hu_min.1 hu0 ⟨hu_noD _, hu_noD _⟩
    rw [show colPred (0 : Fin 6) = 5 by decide, show colSucc (0 : Fin 6) = 1 by decide,
      hu5_eq] at hcomp
    rcases hu3_AB with h | h <;> rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  let b₁ : Bool := decide (u 3 = .B)
  let b₂ : Bool := decide (u 2 = .B)
  have hxb₁ : (if b₁ then ColLetter.B else ColLetter.A) = u 3 := by
    rcases hu3_AB with h | h <;> simp [b₁, h]
  have hxb₂ : (if b₂ then ColLetter.B else ColLetter.A) = u 2 := by
    rcases hu2_AB with h | h <;> simp [b₂, h]
  have hu_eq : u = mod2FamilyIIWord 1 b₁ b₂ := by
    ext j
    fin_cases j
    · simp [hu0]
    · simp [hu1_eq, hxb₁]
    · simp [hxb₂]
    · simp [hxb₁]
    · simp [hu4]
    · simp [hu5_eq, hxb₁]
  exact ⟨p, b₁, b₂, ((wordShiftBack_eq_iff p _ w).mpr hu_eq.symm).symm⟩

/-- Exact cardinality of Family II for $G_6$ ($t = 1$): `24`. -/
theorem card_isMod2FamilyII_one :
    Fintype.card {w : Fin (4 * 1 + 2) → ColLetter // IsMod2FamilyII w} = 24 := by
  let f : Fin 6 × Bool × Bool → {w : Fin (4 * 1 + 2) → ColLetter // IsMod2FamilyII w} :=
    fun x ↦ ⟨wordShiftBack x.1 (mod2FamilyIIWord 1 x.2.1 x.2.2),
      isMod2FamilyII_one_wordShiftBack x.1 x.2.1 x.2.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨hp, hb1, hb2⟩ := mod2FamilyIIWord_one_inj (congrArg Subtype.val hxy)
      exact Prod.ext hp (Prod.ext hb1 hb2)
    · obtain ⟨p, b₁, b₂, hw⟩ := isMod2FamilyII_one_exists_wordShiftBack w.2
      exact ⟨(p, b₁, b₂), Subtype.ext hw.symm⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- The periodic two-`D` word `D C C D C C` of length `6`, witnessing Remark `\ref{rem:exceptional}`
(at $t = 1$, two `D` columns can coexist in a minimum dominating word). -/
def twoDMod6Word (i : Fin 6) : ColLetter :=
  if i.val = 0 ∨ i.val = 3 then .D else .C

lemma twoDMod6Word_def :
    twoDMod6Word = fun i : Fin 6 ↦ if i.val = 0 ∨ i.val = 3 then .D else .C := by
  rfl

@[simp]
lemma twoDMod6Word_apply (i : Fin 6) :
    twoDMod6Word i = if i.val = 0 ∨ i.val = 3 then .D else .C := by
  rfl

/-- `twoDMod6Word` (`D C C D C C`) belongs to Family I for $G_6$
(Remark `\ref{rem:exceptional}`). -/
theorem isMod2FamilyI_twoDMod6Word : IsMod2FamilyI (t := 1) twoDMod6Word := by
  have hdom : IsDomWord twoDMod6Word := by decide
  have hwt : wordWeight twoDMod6Word = (prismGraph 6).dominationNumber := by
    rw [dominationNumber_prismGraph_mod_two (t := 1) le_rfl]; decide
  exact ⟨⟨hdom, hwt⟩, 0, by decide⟩

private def HasMultipleD (w : Fin 6 → ColLetter) : Prop :=
  ∃ i j : Fin 6, i ≠ j ∧ w i = .D ∧ w j = .D

private lemma colAddNat_eq_self_imp_zero (p q : Fin 6) (h : p = colAddNat q p.val) : q = 0 := by
  fin_cases p <;> fin_cases q <;> first | rfl | exact absurd h (by decide)

private lemma colAddNat_sub_eq_zero_iff (i p : Fin 6) : colAddNat i (6 - p.val) = 0 ↔ i = p := by
  fin_cases i <;> fin_cases p <;> decide

private lemma mod2FamilyIWord_one_eq_D_iff (b : Bool) (j : Fin 6) :
    mod2FamilyIWord 1 b j = .D ↔ j = 0 := by
  fin_cases j <;> cases b <;> decide

private lemma twoDMod6Word_shift_apply (i k : Fin 6) :
    wordShiftBack ⟨i.val % 3, by omega⟩ twoDMod6Word k =
      if k = i ∨ k = colSucc (colSucc (colSucc i)) then .D else .C := by
  fin_cases i <;> fin_cases k <;> decide

private lemma singleD_familyI_exists_wordShiftBack {w : Fin 6 → ColLetter}
    (hw : IsMod2FamilyI (t := 1) w) (hsingle : ¬ HasMultipleD w) :
    ∃ (p : Fin 6) (b : Bool), w = wordShiftBack p (mod2FamilyIWord 1 b) := by
  obtain ⟨p, hp⟩ := hw.2
  let u := wordShift p.val w
  have hu_min : IsMinDomWord u := (isMinDomWord_wordShift_iff p.val w).mpr hw.1
  have hu0 : u 0 = .D := by
    dsimp only [u]; rw [wordShift_apply]; convert hp; fin_cases p <;> decide
  have hu_ne_D : ∀ q : Fin 6, q ≠ 0 → u q ≠ .D := fun q hq hqD ↦
    hsingle ⟨p, colAddNat q p.val, fun h ↦ hq (colAddNat_eq_self_imp_zero p q h), hp, hqD⟩
  have hex0 : colExcess u 0 = 2 + (u 5).weight + (u 1).weight := by
    rw [colExcess_def, colSupply_def, show colPred (0 : Fin 6) = 5 by decide,
      show colSucc (0 : Fin 6) = 1 by decide, hu0, ColLetter.weight_D]
    omega
  have hex1_ge : 2 * (u 1).weight ≤ colExcess u 1 := by
    have h2 := two_le_colSupply_of_isDomWord hu_min.1 1
    rw [colExcess_def, colSupply_def, show colPred (1 : Fin 6) = 0 by decide, hu0,
      ColLetter.weight_D]
    omega
  have hex5_ge : 2 * (u 5).weight ≤ colExcess u 5 := by
    have h2 := two_le_colSupply_of_isDomWord hu_min.1 5
    rw [colExcess_def, colSupply_def, show colSucc (5 : Fin 6) = 0 by decide, hu0,
      ColLetter.weight_D]
    omega
  have hsum : ∑ j : Fin 6, colExcess u j = 4 := sum_colExcess_mod_two (t := 1) le_rfl hu_min
  rw [Fin.sum_univ_six] at hsum
  have hu1 : u 1 = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hu5 : u 5 = .C := (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hu2_ne_C : u 2 ≠ .C := fun hC ↦
    hu_ne_D 3 (by decide) (cc_forces_D_of_isDomWord hu_min.1 (i := 1) hu1
      (by rw [show colSucc (1 : Fin 6) = 2 by decide]; exact hC)).2
  have hu2_AB : u 2 = .A ∨ u 2 = .B := by
    have hD := hu_ne_D 2 (by decide)
    cases h : u 2 <;> simp_all
  have hu4_ne_C : u 4 ≠ .C := fun hC ↦
    hu_ne_D 3 (by decide) (cc_forces_D_of_isDomWord hu_min.1 (i := 4) hC
      (by rw [show colSucc (4 : Fin 6) = 5 by decide]; exact hu5)).1
  have hu4_AB : u 4 = .A ∨ u 4 = .B := by
    have hD := hu_ne_D 4 (by decide)
    cases h : u 4 <;> simp_all
  have hex1 : colExcess u 1 = 1 := by
    rw [colExcess_def, colSupply_def, show colPred (1 : Fin 6) = 0 by decide,
      show colSucc (1 : Fin 6) = 2 by decide, hu0, hu1]
    rcases hu2_AB with h | h <;> rw [h] <;> rfl
  have hex5 : colExcess u 5 = 1 := by
    rw [colExcess_def, colSupply_def, show colPred (5 : Fin 6) = 4 by decide,
      show colSucc (5 : Fin 6) = 0 by decide, hu0, hu5]
    rcases hu4_AB with h | h <;> rw [h] <;> rfl
  rw [hu1, hu5, ColLetter.weight_C] at hex0
  have hex2 : colExcess u 2 = 0 := by omega
  have hsup2 : colSupply u 2 = 2 := (colExcess_eq_zero_iff hu_min.1 2).mp hex2
  have hu3 : u 3 = .C := by
    have h := (colSupply_eq_two_imp hu_min.1 hsup2).2.1 hu2_AB
    simpa [show colSucc (2 : Fin 6) = 3 by decide] using h.2
  have hu4_eq : u 4 = (u 2).rowSwap := by
    have hcomp := c_forces_comp_of_isDomWord hu_min.1 hu3 ⟨hu_ne_D 2 (by decide),
      hu_ne_D 4 (by decide)⟩
    rw [show colPred (3 : Fin 6) = 2 by decide, show colSucc (3 : Fin 6) = 4 by decide] at hcomp
    rcases hu2_AB with h | h <;> rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  let b : Bool := decide (u 2 = .B)
  have hxb : (if b then ColLetter.B else ColLetter.A) = u 2 := by
    rcases hu2_AB with h | h <;> simp [b, h]
  have hu_eq : u = mod2FamilyIWord 1 b := by
    ext j
    fin_cases j
    · simp [hu0]
    · simp [hu1]
    · simp [hxb]
    · simp [hu3]
    · simp [hu4_eq, hxb]
    · simp [hu5]
  exact ⟨p, b, ((wordShiftBack_eq_iff p _ w).mpr hu_eq.symm).symm⟩

private lemma mod2FamilyIWord_one_not_hasMultipleD (p : Fin 6) (b : Bool) :
    ¬ HasMultipleD (wordShiftBack p (mod2FamilyIWord 1 b)) := by
  rintro ⟨i, j, hij, hi, hj⟩
  rw [wordShiftBack_apply, mod2FamilyIWord_one_eq_D_iff, colAddNat_sub_eq_zero_iff] at hi hj
  exact hij (hi.trans hj.symm)

private lemma mod2FamilyIWord_one_inj {p₁ p₂ : Fin 6} {b₁ b₂ : Bool}
    (h : wordShiftBack p₁ (mod2FamilyIWord 1 b₁) = wordShiftBack p₂ (mod2FamilyIWord 1 b₂)) :
    p₁ = p₂ ∧ b₁ = b₂ := by
  have hD : wordShiftBack p₁ (mod2FamilyIWord 1 b₁) p₂ = .D := by
    rw [h, wordShiftBack_self]; simp
  rw [wordShiftBack_apply, mod2FamilyIWord_one_eq_D_iff, colAddNat_sub_eq_zero_iff] at hD
  subst hD
  refine ⟨rfl, ?_⟩
  have h2 := congrFun h (colAddNat p₂ 2)
  rw [wordShiftBack_at_add_of_lt p₂ _ (by decide),
    wordShiftBack_at_add_of_lt p₂ _ (by decide)] at h2
  simp only [mod2FamilyIWord_apply] at h2
  cases b₁ <;> cases b₂ <;> simp_all

private lemma multiD_familyI_exists_wordShiftBack {w : Fin 6 → ColLetter}
    (hw : IsMod2FamilyI (t := 1) w) (hmult : HasMultipleD w) :
    ∃ q : Fin 3, w = wordShiftBack ⟨q.val, by omega⟩ twoDMod6Word := by
  obtain ⟨i, j, hij, hi, hj⟩ := hmult
  have hwt : wordWeight w = 4 := hw.1.2.trans (dominationNumber_prismGraph_mod_two (t := 1) le_rfl)
  have hother_C : ∀ k : Fin 6, k ≠ i → k ≠ j → w k = .C := fun k hki hkj ↦ by
    have hle : (w i).weight + (w j).weight + (w k).weight ≤ wordWeight w := by
      rw [wordWeight_def]
      have hsub := Finset.sum_le_sum_of_subset (f := fun x : Fin 6 ↦ (w x).weight)
        (Finset.subset_univ ({i, j, k} : Finset (Fin 6)))
      rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_pair hkj.symm] at hsub
      linarith
    rw [hi, hj, ColLetter.weight_D, hwt] at hle
    exact (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hex_i : 2 ≤ colExcess w i := two_le_colExcess_of_eq_D hi
  have hex_j : 2 ≤ colExcess w j := two_le_colExcess_of_eq_D hj
  have hsum : ∑ k : Fin 6, colExcess w k = 4 := sum_colExcess_mod_two (t := 1) le_rfl hw.1
  have hpair : colExcess w i + colExcess w j = 4 := by
    have hsub := Finset.sum_le_sum_of_subset (f := colExcess w)
      (Finset.subset_univ ({i, j} : Finset (Fin 6)))
    rw [Finset.sum_pair hij, hsum] at hsub
    omega
  have hex_i_eq : colExcess w i = 2 := by omega
  have hsup_i : colSupply w i = 4 := by
    have h2 := two_le_colSupply_of_isDomWord hw.1.1 i
    rw [colExcess_def] at hex_i_eq
    omega
  have hsi_C : w (colSucc i) = .C := by
    rw [colSupply_def, hi, ColLetter.weight_D] at hsup_i
    exact (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hsi_ne_i : colSucc i ≠ i := colSucc_ne_self (by decide) i
  have hsi_ne_j : colSucc i ≠ j := fun h ↦ by cases hsi_C.symm.trans (h ▸ hj)
  have hsi_ex0 : colExcess w (colSucc i) = 0 := by
    have hsub := Finset.sum_le_sum_of_subset (f := colExcess w)
      (Finset.subset_univ ({colSucc i, i, j} : Finset (Fin 6)))
    rw [Finset.sum_insert (by simp [hsi_ne_i, hsi_ne_j]), Finset.sum_pair hij, hsum] at hsub
    omega
  have hsi_sup2 : colSupply w (colSucc i) = 2 := (colExcess_eq_zero_iff hw.1.1 _).mp hsi_ex0
  have hssi_C : w (colSucc (colSucc i)) = .C := by
    rw [colSupply_def, hsi_C, ColLetter.weight_C, colPred_colSucc, hi,
      ColLetter.weight_D] at hsi_sup2
    exact (ColLetter.weight_eq_zero_iff _).mp (by omega)
  have hsss_D : w (colSucc (colSucc (colSucc i))) = .D :=
    (cc_forces_D_of_isDomWord hw.1.1 hsi_C hssi_C).2
  have hj_eq : j = colSucc (colSucc (colSucc i)) := by
    by_contra hne
    have hne_i : colSucc (colSucc (colSucc i)) ≠ i := by fin_cases i <;> decide
    have hC := hother_C _ hne_i (Ne.symm hne)
    rw [hsss_D] at hC; cases hC
  subst hj_eq
  refine ⟨⟨i.val % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  ext k
  rw [twoDMod6Word_shift_apply i k]
  by_cases hki : k = i
  · subst hki; simp [hi]
  · by_cases hkj : k = colSucc (colSucc (colSucc i))
    · subst hkj; simp [hsss_D]
    · simp [hki, hkj, hother_C k hki hkj]

private lemma twoDMod6Word_shift_hasMultipleD (q : Fin 3) :
    IsMod2FamilyI (t := 1) (wordShiftBack ⟨q.val, by omega⟩ twoDMod6Word) ∧
      HasMultipleD (wordShiftBack ⟨q.val, by omega⟩ twoDMod6Word) := by
  refine ⟨⟨(isMinDomWord_wordShiftBack_iff _ _).mpr isMod2FamilyI_twoDMod6Word.1,
    ⟨⟨q.val, by omega⟩, by rw [wordShiftBack_self]; rfl⟩⟩, ?_⟩
  fin_cases q
  · exact ⟨0, 3, by decide, by decide, by decide⟩
  · exact ⟨1, 4, by decide, by decide, by decide⟩
  · exact ⟨2, 5, by decide, by decide, by decide⟩

/-- Exact cardinality of Family I for $G_6$ ($t = 1$): `15` (`12` single-`D` words plus `3`
shifts of `twoDMod6Word`). -/
theorem card_isMod2FamilyI_one :
    Fintype.card {w : Fin (4 * 1 + 2) → ColLetter // IsMod2FamilyI w} = 15 := by
  let f : (Fin 6 × Bool) ⊕ Fin 3 → {w : Fin (4 * 1 + 2) → ColLetter // IsMod2FamilyI w} :=
    fun
    | Sum.inl x => ⟨wordShiftBack x.1 (mod2FamilyIWord 1 x.2),
        (isMinDomWord_wordShiftBack_iff x.1 _).mpr (isMinDomWord_mod2FamilyIWord le_rfl x.2),
        x.1, by rw [wordShiftBack_self]; simp⟩
    | Sum.inr q => ⟨wordShiftBack ⟨q.val, by omega⟩ twoDMod6Word,
        (twoDMod6Word_shift_hasMultipleD q).1⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun w ↦ ?_⟩
    · have heq := congrArg Subtype.val hab
      rcases a with x | q <;> rcases b with y | r
      · obtain ⟨hp, hb⟩ := mod2FamilyIWord_one_inj heq
        exact congrArg Sum.inl (Prod.ext hp hb)
      · exfalso
        dsimp only [f] at heq
        have hmult := (twoDMod6Word_shift_hasMultipleD r).2
        rw [← heq] at hmult
        exact mod2FamilyIWord_one_not_hasMultipleD x.1 x.2 hmult
      · exfalso
        dsimp only [f] at heq
        have hmult := (twoDMod6Word_shift_hasMultipleD q).2
        rw [heq] at hmult
        exact mod2FamilyIWord_one_not_hasMultipleD y.1 y.2 hmult
      · dsimp only [f] at heq
        fin_cases q <;> fin_cases r
        · rfl
        · exact absurd (congrFun heq 0) (by decide)
        · exact absurd (congrFun heq 0) (by decide)
        · exact absurd (congrFun heq 1) (by decide)
        · rfl
        · exact absurd (congrFun heq 1) (by decide)
        · exact absurd (congrFun heq 2) (by decide)
        · exact absurd (congrFun heq 2) (by decide)
        · rfl
    · by_cases hmult : HasMultipleD w.1
      · obtain ⟨q, hw⟩ := multiD_familyI_exists_wordShiftBack w.2 hmult
        exact ⟨Sum.inr q, Subtype.ext hw.symm⟩
      · obtain ⟨p, b, hw⟩ := singleD_familyI_exists_wordShiftBack w.2 hmult
        exact ⟨Sum.inl (p, b), Subtype.ext hw.symm⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]

/-- **Exceptional dominion of $G_6 = C_6 \square P_2$** (`prop:exceptional`):
$\zeta(G_6) = 51$. -/
theorem dominion_prismGraph_six : dominion (prismGraph 6) = 51 := by
  have h := dominion_prismGraph_mod_two_eq_sum (t := 1) le_rfl
  have hIII := card_isMod2FamilyIII (t := 1) le_rfl
  rw [show prismGraph 6 = prismGraph (4 * 1 + 2) from rfl, h, card_isMod2FamilyI_one,
    card_isMod2FamilyII_one, hIII]

end ExceptionalSix

/-! ### 3. Main Dominion Theorem (`thm:main-dominion`) and Small-Cases Table (`tab:small-cases`) -/

section MainTheorem

/-- **Exact dominion of the prism graph** (`thm:main-dominion`): closed form for $\zeta(G_n)$
across all $n \ge 3$. -/
theorem dominion_prismGraph {n : ℕ} (hn : 3 ≤ n) :
    dominion (prismGraph n) =
      if n = 3 then 9
      else if n % 4 = 0 then 4
      else if n = 6 then 51
      else if n % 4 = 2 then n * (n + 2)
      else 2 * n := by
  by_cases hn3 : n = 3
  · subst hn3; simp [dominion_prismGraph_three]
  · by_cases hmod0 : n % 4 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
      simp [hn3, hmod0, dominion_prismGraph_mod_zero (by omega : 1 ≤ k)]
    · by_cases hn6 : n = 6
      · subst hn6; simp [dominion_prismGraph_six]
      · by_cases hmod2 : n % 4 = 2
        · simp [hn3, hn6, hmod2,
            dominion_prismGraph_mod_two_of_ge_ten (by omega : 10 ≤ n) hmod2]
        · simp [hn3, hmod0, hn6, hmod2,
            dominion_prismGraph_odd (by omega : 5 ≤ n) (by omega : n % 2 = 1)]

/-- Verification of all $(\gamma(G_n), \zeta(G_n))$ entries in Table `\ref{tab:small-cases}`
(`0_Main.tex:1104-1107`) for $3 \le n \le 10$. -/
theorem table_small_cases :
    ((prismGraph 3).dominationNumber = 2 ∧ dominion (prismGraph 3) = 9) ∧
    ((prismGraph 4).dominationNumber = 2 ∧ dominion (prismGraph 4) = 4) ∧
    ((prismGraph 5).dominationNumber = 3 ∧ dominion (prismGraph 5) = 10) ∧
    ((prismGraph 6).dominationNumber = 4 ∧ dominion (prismGraph 6) = 51) ∧
    ((prismGraph 7).dominationNumber = 4 ∧ dominion (prismGraph 7) = 14) ∧
    ((prismGraph 8).dominationNumber = 4 ∧ dominion (prismGraph 8) = 4) ∧
    ((prismGraph 9).dominationNumber = 5 ∧ dominion (prismGraph 9) = 18) ∧
    ((prismGraph 10).dominationNumber = 6 ∧ dominion (prismGraph 10) = 120) := by
  refine ⟨⟨dominationNumber_prismGraph_three, dominion_prismGraph_three⟩,
    ⟨dominationNumber_prismGraph_four, dominion_prismGraph_four⟩,
    ⟨dominationNumber_prismGraph_five, dominion_prismGraph_five⟩, ?_, ?_,
    ⟨dominationNumber_prismGraph_eight, dominion_prismGraph_eight⟩, ?_, ?_⟩
  · exact ⟨by simpa using dominationNumber_prismGraph (n := 6) (by decide),
      dominion_prismGraph_six⟩
  · exact ⟨by simpa using dominationNumber_prismGraph (n := 7) (by decide),
      by simpa using dominion_prismGraph (n := 7) (by decide)⟩
  · exact ⟨by simpa using dominationNumber_prismGraph (n := 9) (by decide),
      by simpa using dominion_prismGraph (n := 9) (by decide)⟩
  · exact ⟨by simpa using dominationNumber_prismGraph (n := 10) (by decide),
      by simpa using dominion_prismGraph (n := 10) (by decide)⟩

end MainTheorem

end Papers.arxiv_2601_03488
