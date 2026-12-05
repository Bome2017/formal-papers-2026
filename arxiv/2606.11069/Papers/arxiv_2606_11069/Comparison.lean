module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu,
   Xiamiao Zhao, "Adjacent comparison bounds and extremal sets for Ruzsa numbers",
   arXiv:2606.11069, https://arxiv.org/abs/2606.11069. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.RuzsaNumber
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.NumberTheory.ExplicitPrimeBounds.SqrtThreeInterval

/-!
# Comparison Bounds, Extremal Ruzsa Bases, and Adjacent Differences of Ruzsa Numbers

This module formalizes under standard Lean axioms the extremal Ruzsa basis family $\mathscr{A}_m$,
its elementary cardinality, parity, attainment, and affine-invariance properties, the multiplicative
interval comparison lemmas of Chen and Ding--Zhao, the unconditional global upper bound
$R_m \le 192$ for all positive integers $m$, the adjacent fourfold comparison bounds
$R_m \le 4 R_{m+1}$ and $R_{m+1} \le 4 R_m$, the uniform adjacent difference bound
$|R_{m+1} - R_m| \le 144$, and the uniform and asymptotic unit-step statements for adjacent Ruzsa
numbers from `arXiv:2606.11069`.

## Main declarations

* `Papers.arxiv_2606_11069.extremalBases`,
  `Papers.arxiv_2606_11069.mem_extremalBases`,
  `Papers.arxiv_2606_11069.extremalBases_nonempty`,
  `Papers.arxiv_2606_11069.nonempty_of_mem_extremalBases`,
  `Papers.arxiv_2606_11069.finsetZModEquivSubsetRange`:
  the family $\mathscr{A}_m$ of subsets realizing $R_m$ in $\mathbb{Z}_m$ and its explicit bijection
  with subsets of $[0, m - 1]$.
* `Papers.arxiv_2606_11069.card_sq_eq_sum_addConvolution`,
  `Papers.arxiv_2606_11069.two_mul_le_card_mul_succ_of_add_eq_univ`,
  `Papers.arxiv_2606_11069.sqrt_two_mul_sub_half_lt_card`,
  `Papers.arxiv_2606_11069.sq_sqrt_two_mul_sub_half_le_card_sq`,
  `Papers.arxiv_2606_11069.card_sq_le_mul_of_isBoundedAddBasis`,
  `Papers.arxiv_2606_11069.card_sq_le_mul_ruzsaNumber`:
  total representation identity and Sándor--Yang elementary cardinality bounds on additive bases.
* `Papers.arxiv_2606_11069.odd_addConvolution_iff`,
  `Papers.arxiv_2606_11069.card_odd_addConvolution_le_card`,
  `Papers.arxiv_2606_11069.exists_addConvolution_eq_ruzsaNumber`,
  `Papers.arxiv_2606_11069.vadd_mem_extremalBases`,
  `Papers.arxiv_2606_11069.units_smul_vadd_mem_extremalBases`:
  parity of representation counts, attainment of $R_m$, and translation and unit-affine invariance
  of $\mathscr{A}_m$.
* `Papers.arxiv_2606_11069.chen_comparison_nat`,
  `Papers.arxiv_2606_11069.chen_comparison`,
  `Papers.arxiv_2606_11069.ding_zhao_comparison_nat`,
  `Papers.arxiv_2606_11069.ding_zhao_comparison`,
  `Papers.arxiv_2606_11069.ruzsaNumber_le_192`:
  Chen's and Ding--Zhao's comparison lemmas and the unconditional bound $R_m \le 192$.
* `Papers.arxiv_2606_11069.ruzsaNumber_succ_le_four_mul`,
  `Papers.arxiv_2606_11069.ruzsaNumber_le_four_mul_succ`,
  `Papers.arxiv_2606_11069.ruzsaNumber_adjacent_four_bounds`,
  `Papers.arxiv_2606_11069.abs_ruzsaNumber_succ_sub_le`:
  adjacent fourfold comparison bounds and $|R_{m+1} - R_m| \le 144$.
* `Papers.arxiv_2606_11069.DingZhaoUniformAdjacentClaim`,
  `Papers.arxiv_2606_11069.DingZhaoRevisedConjecture`:
  Ding--Zhao's uniform adjacent-difference claim and revised eventual conjecture.

## Source correspondence

Corresponds to Sections 1, 3, and selected foundational remarks in Section 5 of
`Version-2-revisited.tex`:

* `\label{prop:1}` (Proposition 1.1, Chen's comparison lemma): `chen_comparison`,
  `chen_comparison_nat`.
* `\label{prop:2}` (Proposition 1.2, Ding--Zhao's comparison lemma): `ding_zhao_comparison`,
  `ding_zhao_comparison_nat`.
* `\label{eq-intro-1}` ($R_m \le 192$ for all positive integers $m$): `ruzsaNumber_le_192`.
* `\label{conj:1}` (Conjecture 1.1, Ding--Zhao uniform claim): `DingZhaoUniformAdjacentClaim`,
  `dingZhaoUniformAdjacentClaim_def`, `dingZhaoUniformAdjacentClaim_iff`.
* `\label{conj:2}` (Conjecture 1.2, Ding--Zhao revised conjecture): `DingZhaoRevisedConjecture`,
  `dingZhaoRevisedConjecture_def`, `dingZhaoRevisedConjecture_iff`.
* `\label{thm:1}` (Theorem 1.1, $|R_{m+1} - R_m| \le 144$): `abs_ruzsaNumber_succ_sub_le`.
* `\label{eq-sec-1-1}` and Sándor--Yang bounds: `extremalBases`,
  `finsetZModEquivSubsetRange`, `card_sq_eq_sum_addConvolution`,
  `two_mul_le_card_mul_succ_of_add_eq_univ`, `sqrt_two_mul_sub_half_lt_card`,
  `sq_sqrt_two_mul_sub_half_le_card_sq`, `card_sq_le_mul_of_isBoundedAddBasis`,
  `card_sq_le_mul_ruzsaNumber`.
* Parity, affine invariance, and endpoint attainment (Section 5 remark):
  `odd_addConvolution_iff`, `card_odd_addConvolution_le_card`,
  `exists_addConvolution_eq_ruzsaNumber`, `vadd_mem_extremalBases`,
  `units_smul_vadd_mem_extremalBases`.
* `\label{lem:1}` (Lemma 3.1, $R_m \le 4 R_{m+1}$ and $R_{m+1} \le 4 R_m$):
  `ruzsaNumber_succ_le_four_mul`, `ruzsaNumber_le_four_mul_succ`,
  `ruzsaNumber_adjacent_four_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2606_11069

/-! ### 1. Extremal Ruzsa Bases $\mathscr{A}_m$ and Elementary Section 1 API -/

/-- The finite family $\mathscr{A}_m$ of subsets `A ⊆ ZMod m` realizing the Ruzsa number
`ZMod.ruzsaNumber m`, i.e., satisfying `1 ≤ σ_A(n) ≤ R_m` for every `n : ZMod m`. -/
noncomputable def extremalBases (m : ℕ) [NeZero m] : Finset (Finset (ZMod m)) :=
  @Finset.filter (Finset (ZMod m))
    (fun A ↦ (A : Set (ZMod m)).IsBoundedAddBasis (ZMod.ruzsaNumber m))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `extremalBases`. -/
theorem extremalBases_def (m : ℕ) [NeZero m] :
    extremalBases m =
      @Finset.filter (Finset (ZMod m))
        (fun A ↦ (A : Set (ZMod m)).IsBoundedAddBasis (ZMod.ruzsaNumber m))
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)} :
    A ∈ extremalBases m ↔ (A : Set (ZMod m)).IsBoundedAddBasis (ZMod.ruzsaNumber m) := by
  simp [extremalBases_def]

/-- Characterization of membership in `extremalBases m` directly via `Finset.addConvolution`. -/
theorem mem_extremalBases_iff_addConvolution {m : ℕ} [NeZero m] {A : Finset (ZMod m)} :
    A ∈ extremalBases m ↔
      ∀ n : ZMod m, 1 ≤ A.addConvolution A n ∧ A.addConvolution A n ≤ ZMod.ruzsaNumber m := by
  rw [mem_extremalBases, Set.isBoundedAddBasis_coe_iff]

/-- For every positive integer `m`, the family `extremalBases m` of extremal Ruzsa bases is
nonempty. -/
theorem extremalBases_nonempty (m : ℕ) [NeZero m] : (extremalBases m).Nonempty := by
  obtain ⟨A, hA⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber m
  exact ⟨A, mem_extremalBases.mpr hA⟩

/-- Every extremal Ruzsa basis `A ∈ extremalBases m` is nonempty. -/
theorem nonempty_of_mem_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) : A.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact Set.not_isBoundedAddBasis_empty (ZMod.ruzsaNumber m)
    (by simpa using mem_extremalBases.mp hA)

/-- Canonical equivalence between finite subsets of `ZMod m` and finite subsets of `{0, ..., m - 1}`
in `ℕ`, given by `ZMod.val` and `Nat.cast`. -/
def finsetZModEquivSubsetRange (m : ℕ) [NeZero m] :
    Finset (ZMod m) ≃ {S : Finset ℕ // ∀ a ∈ S, a < m} where
  toFun A := ⟨A.image ZMod.val, fun a ha ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact ZMod.val_lt x⟩
  invFun S := S.1.image (Nat.cast : ℕ → ZMod m)
  left_inv A := by
    ext x
    simp only [Finset.mem_image]
    refine ⟨?_, fun hx ↦ ⟨x.val, ⟨x, hx, rfl⟩, ZMod.natCast_zmod_val x⟩⟩
    rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩
    simpa [ZMod.natCast_zmod_val] using hy
  right_inv := by
    rintro ⟨S, hS⟩
    apply Subtype.ext
    ext a
    simp only [Finset.mem_image]
    refine ⟨?_, fun ha ↦ ⟨(a : ZMod m), ⟨a, ha, rfl⟩, ZMod.val_natCast_of_lt (hS a ha)⟩⟩
    rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
    simpa [ZMod.val_natCast_of_lt (hS b hb)] using hb

/-- Definitional unfolding of `finsetZModEquivSubsetRange`. -/
theorem finsetZModEquivSubsetRange_def (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    (finsetZModEquivSubsetRange m A).1 = A.image ZMod.val :=
  rfl

@[simp, grind =]
theorem coe_finsetZModEquivSubsetRange_apply (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    (finsetZModEquivSubsetRange m A).1 = A.image ZMod.val :=
  rfl

@[simp, grind =]
theorem finsetZModEquivSubsetRange_symm_apply (m : ℕ) [NeZero m]
    (S : {S : Finset ℕ // ∀ a ∈ S, a < m}) :
    (finsetZModEquivSubsetRange m).symm S = S.1.image (Nat.cast : ℕ → ZMod m) :=
  rfl

/-- Cardinality preservation for `finsetZModEquivSubsetRange`. -/
@[grind =]
theorem card_finsetZModEquivSubsetRange_apply (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    #(finsetZModEquivSubsetRange m A).1 = #A :=
  Finset.card_image_of_injective A (ZMod.val_injective m)

/-- Cardinality preservation for `(finsetZModEquivSubsetRange m).symm`. -/
@[grind =]
theorem card_finsetZModEquivSubsetRange_symm_apply (m : ℕ) [NeZero m]
    (S : {S : Finset ℕ // ∀ a ∈ S, a < m}) :
    #((finsetZModEquivSubsetRange m).symm S) = #S.1 := by
  rw [← card_finsetZModEquivSubsetRange_apply m ((finsetZModEquivSubsetRange m).symm S),
    Equiv.apply_symm_apply]

/-- For any finite subset `A` of a finite abelian group `G`, the sum of representation counts
`A.addConvolution A n` over all `n : G` equals `#A ^ 2`. -/
theorem card_sq_eq_sum_addConvolution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    #A ^ 2 = ∑ n : G, A.addConvolution A n := by
  simp_rw [← Set.addRepCount_coe]
  rw [Set.sum_addRepCount, Set.ncard_coe_finset, sq]

/-- Unordered-pair counting bound for additive bases of `ZMod m`: if every residue class has at
least one representation `a + b = n` with `a, b ∈ A`, then `2 * m ≤ #A * (#A + 1)`. -/
theorem two_mul_le_card_mul_succ_of_add_eq_univ {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hcov : ∀ n : ZMod m, 1 ≤ A.addConvolution A n) :
    2 * m ≤ #A * (#A + 1) := by
  have huniv : A + A = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro n
    exact Finset.addConvolution_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hcov n))
  have hm : m ≤ (#A + 1).choose 2 := by
    calc
      m = #(Finset.univ : Finset (ZMod m)) := by simp [ZMod.card]
      _ = #(A + A) := by rw [huniv]
      _ ≤ (#A + 1).choose 2 := Finset.card_add_self_le_choose A
  rw [Nat.choose_two_right, Nat.add_sub_cancel] at hm
  calc
    2 * m ≤ 2 * ((#A + 1) * #A / 2) := Nat.mul_le_mul_left 2 hm
    _ ≤ (#A + 1) * #A := Nat.mul_div_le ((#A + 1) * #A) 2
    _ = #A * (#A + 1) := mul_comm (#A + 1) #A

/-- Strict square-root lower bound `√(2m) - 1/2 < #A` for any additive basis `A` of `ZMod m`. -/
theorem sqrt_two_mul_sub_half_lt_card {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hcov : ∀ n : ZMod m, 1 ≤ A.addConvolution A n) :
    Real.sqrt (2 * m) - 1 / 2 < (#A : ℝ) := by
  have hmul : (2 : ℝ) * m ≤ (#A : ℝ) * ((#A : ℝ) + 1) := by
    exact_mod_cast two_mul_le_card_mul_succ_of_add_eq_univ hcov
  have hsq : (2 : ℝ) * m < ((#A : ℝ) + 1 / 2) ^ 2 := by nlinarith
  have hlt : Real.sqrt (2 * m) < (#A : ℝ) + 1 / 2 := by
    calc
      Real.sqrt (2 * m) < Real.sqrt (((#A : ℝ) + 1 / 2) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hsq
      _ = (#A : ℝ) + 1 / 2 := Real.sqrt_sq (by positivity)
  linarith

/-- Squared lower bound `(√(2m) - 1/2)^2 ≤ (#A)^2` for any extremal Ruzsa basis
`A ∈ extremalBases m`. -/
theorem sq_sqrt_two_mul_sub_half_le_card_sq {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) :
    (Real.sqrt (2 * m) - 1 / 2) ^ 2 ≤ (#A : ℝ) ^ 2 := by
  have hcov : ∀ n : ZMod m, 1 ≤ A.addConvolution A n :=
    fun n ↦ (mem_extremalBases_iff_addConvolution.mp hA n).1
  have hlt := sqrt_two_mul_sub_half_lt_card hcov
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hnonneg : 0 ≤ Real.sqrt (2 * m) - 1 / 2 := by
    have hquarter : (1 / 2 : ℝ) ^ 2 ≤ 2 * m := by linarith
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (2 * m) := by
      calc
        (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * m) := Real.sqrt_le_sqrt hquarter
    linarith
  exact pow_le_pow_left₀ hnonneg hlt.le 2

/-- Upper bound `#A ^ 2 ≤ m * r` for any `r`-bounded additive basis `A` of `ZMod m`. -/
theorem card_sq_le_mul_of_isBoundedAddBasis {m r : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : (A : Set (ZMod m)).IsBoundedAddBasis r) :
    #A ^ 2 ≤ m * r := by
  rw [card_sq_eq_sum_addConvolution]
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  calc
    ∑ n : ZMod m, A.addConvolution A n ≤ ∑ _n : ZMod m, r :=
      Finset.sum_le_sum fun n _ ↦ (hA n).2
    _ = m * r := by simp [ZMod.card]

/-- Upper bound `#A ^ 2 ≤ m * ZMod.ruzsaNumber m` for any extremal Ruzsa basis
`A ∈ extremalBases m`. -/
theorem card_sq_le_mul_ruzsaNumber {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) :
    #A ^ 2 ≤ m * ZMod.ruzsaNumber m :=
  card_sq_le_mul_of_isBoundedAddBasis (mem_extremalBases.mp hA)

/-! ### 2. Parity of Representation Counts, Attainment, and Affine Invariance -/

private lemma even_card_of_invol_fixed_free {α : Type*} (f : α → α) :
    ∀ (k : ℕ) (T : Finset α), #T = k →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → Even #T := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hcard hmem hinvol hne
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · let y := f x
      have hy : y ∈ T := hmem x hx
      have hy_er : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hne x hx, hy⟩
      let T' := (T.erase x).erase y
      have hcard_er : #(T.erase x) = #T - 1 := Finset.card_erase_of_mem hx
      have hcard_T' : #T' = #(T.erase x) - 1 := Finset.card_erase_of_mem hy_er
      have hge1 : 1 ≤ #(T.erase x) := Finset.one_le_card.mpr ⟨y, hy_er⟩
      have hT_eq : #T = #T' + 2 := by omega
      have hmem' : ∀ z ∈ T', f z ∈ T' := by
        intro z hz
        have hz1 := Finset.mem_erase.mp hz
        have hz2 := Finset.mem_erase.mp hz1.2
        refine Finset.mem_erase.mpr ⟨fun hfy ↦ hz2.1
            ((hinvol z hz2.2).symm.trans ((congrArg f hfy).trans (hinvol x hx))),
          Finset.mem_erase.mpr ⟨fun hfx ↦ hz1.1
            ((hinvol z hz2.2).symm.trans (congrArg f hfx)), hmem z hz2.2⟩⟩
      have heven' : Even #T' :=
        ih #T' (by omega) T' rfl hmem'
          (fun z hz ↦ hinvol z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
          (fun z hz ↦ hne z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
      exact hT_eq ▸ heven'.add ⟨1, rfl⟩

/-- For any finite subset `A` of an abelian group `G` and any `n : G`, the representation count
`A.addConvolution A n` is odd if and only if the number of diagonal solutions `a ∈ A` with
`a + a = n` is odd. -/
theorem odd_addConvolution_iff {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (n : G) :
    Odd (A.addConvolution A n) ↔ Odd #{a ∈ A | a + a = n} := by
  rw [← Finset.card_add_eq]
  let S := {p ∈ A ×ˢ A | p.1 + p.2 = n}
  have hpart := Finset.filter_union_filter_not_eq (fun p : G × G ↦ p.1 = p.2) S
  have hdisj := Finset.disjoint_filter_filter_not S S (fun p : G × G ↦ p.1 = p.2)
  have hsplit : #{p ∈ S | p.1 = p.2} + #{p ∈ S | ¬ p.1 = p.2} = #S :=
    (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hpart)
  have hdiag : #{p ∈ S | p.1 = p.2} = #{a ∈ A | a + a = n} := by
    refine Finset.card_nbij' (fun p ↦ p.1) (fun a ↦ (a, a)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨p₁, p₂⟩ hp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1.1, by rw [← hp.2] at hp; exact hp.1.2⟩
    · intro a ha
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ha ⊢
      exact ⟨⟨⟨ha.1, ha.1⟩, ha.2⟩, trivial⟩
    · rintro ⟨p₁, p₂⟩ hp
      simp only [S, Finset.mem_coe, Finset.mem_filter] at hp
      exact Prod.ext rfl hp.2
  have hoff : Even #{p ∈ S | ¬ p.1 = p.2} := by
    refine even_card_of_invol_fixed_free Prod.swap _ _ rfl ?_ (fun p _ ↦ Prod.swap_swap p) ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, (add_comm p.2 p.1).trans hp.1.2⟩, Ne.symm hp.2⟩
    · intro p hp hswap
      exact (Finset.mem_filter.mp hp).2 (congrArg Prod.fst hswap).symm
  change Odd #S ↔ Odd #{a ∈ A | a + a = n}
  rw [← hsplit, hdiag]
  obtain ⟨k, hk⟩ := hoff
  rw [hk, Nat.odd_iff, Nat.odd_iff]
  omega

/-- In any finite abelian group `G`, at most `#A` elements `n : G` have odd representation count
`A.addConvolution A n`. -/
theorem card_odd_addConvolution_le_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    #{n : G | Odd (A.addConvolution A n)} ≤ #A := by
  have hsub : ({n : G | Odd (A.addConvolution A n)} : Finset G) ⊆ A.image fun a ↦ a + a := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, odd_addConvolution_iff] at hn
    obtain ⟨k, hk⟩ := hn
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #{a ∈ A | a + a = n})
    rw [Finset.mem_filter] at ha
    exact Finset.mem_image.mpr ⟨a, ha.1, ha.2⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Every extremal Ruzsa basis `A ∈ extremalBases m` attains the maximum representation count
`ZMod.ruzsaNumber m` at some residue class `n : ZMod m`. -/
theorem exists_addConvolution_eq_ruzsaNumber {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) :
    ∃ n : ZMod m, A.addConvolution A n = ZMod.ruzsaNumber m := by
  by_contra hno
  push Not at hno
  have hpos : 0 < ZMod.ruzsaNumber m := ZMod.ruzsaNumber_pos m
  have hbasis : (A : Set (ZMod m)).IsBoundedAddBasis (ZMod.ruzsaNumber m - 1) := by
    rw [Set.isBoundedAddBasis_coe_iff]
    intro n
    have hn := mem_extremalBases_iff_addConvolution.mp hA n
    have hne := hno n
    exact ⟨hn.1, by omega⟩
  have hle : ZMod.ruzsaNumber m ≤ ZMod.ruzsaNumber m - 1 := hbasis.ruzsaNumber_le
  omega

private lemma addConvolution_vadd_self {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (h n : G) :
    (h +ᵥ A).addConvolution (h +ᵥ A) n = A.addConvolution A (n - (h + h)) := by
  rw [← Finset.card_add_eq, ← Finset.card_add_eq]
  refine Finset.card_nbij' (fun p ↦ (p.1 - h, p.2 - h)) (fun p ↦ (h + p.1, h + p.2)) ?_ ?_
    (fun ⟨_, _⟩ _ ↦ by dsimp; exact Prod.ext (by abel_nf) (by abel_nf))
    (fun ⟨_, _⟩ _ ↦ by dsimp; exact Prod.ext (by abel_nf) (by abel_nf))
  · rintro ⟨p₁, p₂⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_vadd_finset, vadd_eq_add] at hp ⊢
    obtain ⟨⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩, hsum⟩ := hp
    simp only [add_sub_cancel_left]
    exact ⟨⟨ha₁, ha₂⟩, eq_sub_of_add_eq (by abel_nf at hsum ⊢; exact hsum)⟩
  · rintro ⟨p₁, p₂⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_vadd_finset, vadd_eq_add] at hp ⊢
    refine ⟨⟨⟨p₁, hp.1.1, rfl⟩, ⟨p₂, hp.1.2, rfl⟩⟩, ?_⟩
    calc
      (h + p₁) + (h + p₂) = (p₁ + p₂) + (h + h) := by abel_nf
      _ = n - (h + h) + (h + h) := by rw [hp.2]
      _ = n := sub_add_cancel n (h + h)

/-- The family `extremalBases m` is invariant under additive translation by any `h : ZMod m`. -/
theorem vadd_mem_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) (h : ZMod m) :
    h +ᵥ A ∈ extremalBases m := by
  rw [mem_extremalBases_iff_addConvolution] at hA ⊢
  intro n
  rw [addConvolution_vadd_self]
  exact hA (n - (h + h))

/-- The family `extremalBases m` is invariant under invertible affine transformations
`a ↦ h + u * a` for `u : (ZMod m)ˣ` and `h : ZMod m`. -/
theorem units_smul_vadd_mem_extremalBases {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) (u : (ZMod m)ˣ) (h : ZMod m) :
    h +ᵥ (A.image fun a ↦ (u : ZMod m) * a) ∈ extremalBases m := by
  refine vadd_mem_extremalBases ?_ h
  let e : ZMod m ≃+ ZMod m :=
    { toFun := fun a ↦ (u : ZMod m) * a
      invFun := fun a ↦ (↑u⁻¹ : ZMod m) * a
      left_inv := fun a ↦ by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun a ↦ by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul]
      map_add' := fun a b ↦ mul_add (u : ZMod m) a b }
  rw [mem_extremalBases] at hA ⊢
  have himg : ((A.image fun a ↦ (u : ZMod m) * a : Finset (ZMod m)) : Set (ZMod m)) =
      e '' (A : Set (ZMod m)) := by
    ext x
    simp [e]
  rw [himg]
  exact hA.addEquiv e

/-! ### 3. Integer Sum-Representation Infrastructure for Modular Lifting and Projection -/

/-- Number of ordered pairs `(s₁, s₂) ∈ S₁ ×ˢ S₂` of natural numbers with integer sum `s₁ + s₂ = s`,
corresponding to $f_{\mathcal{S}_1, \mathcal{S}_2}(s)$. -/
private def natRepCount (S₁ S₂ : Finset ℕ) (s : ℕ) : ℕ :=
  #{p ∈ S₁ ×ˢ S₂ | p.1 + p.2 = s}

private lemma natRepCount_comm (S₁ S₂ : Finset ℕ) (s : ℕ) :
    natRepCount S₁ S₂ s = natRepCount S₂ S₁ s := by
  unfold natRepCount
  refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun p _ ↦ Prod.swap_swap p)
    (fun p _ ↦ Prod.swap_swap p) <;>
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, (add_comm _ _).trans hp.2⟩

private lemma natRepCount_mono {S₁ S₂ T₁ T₂ : Finset ℕ} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) (s : ℕ) :
    natRepCount S₁ T₁ s ≤ natRepCount S₂ T₂ s := by
  unfold natRepCount
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨hS hp.1.1, hT hp.1.2⟩, hp.2⟩

private lemma natRepCount_eq_zero_of_forall_lt {S₁ S₂ : Finset ℕ} {s : ℕ}
    (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a + b < s) :
    natRepCount S₁ S₂ s = 0 := by
  unfold natRepCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hsum
  rw [Finset.mem_product] at hp
  exact (h p.1 hp.1 p.2 hp.2).ne hsum

private lemma natRepCount_eq_zero_of_forall_gt {S₁ S₂ : Finset ℕ} {s : ℕ}
    (h : ∀ a ∈ S₁, ∀ b ∈ S₂, s < a + b) :
    natRepCount S₁ S₂ s = 0 := by
  unfold natRepCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hsum
  rw [Finset.mem_product] at hp
  exact (h p.1 hp.1 p.2 hp.2).ne' hsum

private lemma natRepCount_union_self_le (S₁ S₂ : Finset ℕ) (s : ℕ) :
    natRepCount (S₁ ∪ S₂) (S₁ ∪ S₂) s ≤
      natRepCount S₁ S₁ s + 2 * natRepCount S₁ S₂ s + natRepCount S₂ S₂ s := by
  have hsub : ({p ∈ (S₁ ∪ S₂) ×ˢ (S₁ ∪ S₂) | p.1 + p.2 = s} : Finset (ℕ × ℕ)) ⊆
      ({p ∈ S₁ ×ˢ S₁ | p.1 + p.2 = s} ∪ {p ∈ S₁ ×ˢ S₂ | p.1 + p.2 = s}) ∪
        ({p ∈ S₂ ×ˢ S₁ | p.1 + p.2 = s} ∪ {p ∈ S₂ ×ˢ S₂ | p.1 + p.2 = s}) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp ⊢
    rcases hp with ⟨⟨h1 | h1, h2 | h2⟩, hs⟩
    · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, hs⟩)
    · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hs⟩)
    · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, hs⟩)
    · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, hs⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hu1 := Finset.card_union_le {p ∈ S₁ ×ˢ S₁ | p.1 + p.2 = s}
    {p ∈ S₁ ×ˢ S₂ | p.1 + p.2 = s}
  have hu2 := Finset.card_union_le {p ∈ S₂ ×ˢ S₁ | p.1 + p.2 = s}
    {p ∈ S₂ ×ˢ S₂ | p.1 + p.2 = s}
  have hcomm := natRepCount_comm S₂ S₁ s
  unfold natRepCount at hcomm ⊢
  omega

private lemma natRepCount_disjoint_union_left {S₁ S₂ : Finset ℕ} (T : Finset ℕ)
    (hdisj : Disjoint S₁ S₂) (s : ℕ) :
    natRepCount (S₁ ∪ S₂) T s = natRepCount S₁ T s + natRepCount S₂ T s := by
  unfold natRepCount
  have heq : ({p ∈ (S₁ ∪ S₂) ×ˢ T | p.1 + p.2 = s} : Finset (ℕ × ℕ)) =
      {p ∈ S₁ ×ˢ T | p.1 + p.2 = s} ∪ {p ∈ S₂ ×ˢ T | p.1 + p.2 = s} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  have hdisj' : Disjoint {p ∈ S₁ ×ˢ T | p.1 + p.2 = s} {p ∈ S₂ ×ˢ T | p.1 + p.2 = s} := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp hdisj hp1.1.1 hp2.1.1
  rw [heq, Finset.card_union_of_disjoint hdisj']

private lemma natRepCount_disjoint_union_self {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (s : ℕ) :
    natRepCount (S₁ ∪ S₂) (S₁ ∪ S₂) s =
      natRepCount S₁ S₁ s + natRepCount S₁ S₂ s + natRepCount S₂ S₁ s + natRepCount S₂ S₂ s := by
  rw [natRepCount_disjoint_union_left _ hdisj, natRepCount_comm S₁ (S₁ ∪ S₂),
    natRepCount_disjoint_union_left _ hdisj, natRepCount_comm S₂ (S₁ ∪ S₂),
    natRepCount_disjoint_union_left _ hdisj, natRepCount_comm S₁ S₂, natRepCount_comm S₂ S₁]
  omega

private lemma natRepCount_image_add_right (S T : Finset ℕ) (d s : ℕ) :
    natRepCount S (T.image (· + d)) s = if d ≤ s then natRepCount S T (s - d) else 0 := by
  split_ifs with hds
  · unfold natRepCount
    refine Finset.card_nbij' (fun p ↦ (p.1, p.2 - d)) (fun p ↦ (p.1, p.2 + d)) ?_ ?_ ?_ ?_
    · rintro ⟨p₁, p₂⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
      obtain ⟨⟨hp1, ⟨b, hb, rfl⟩⟩, hsum⟩ := hp
      exact ⟨⟨hp1, by simpa using hb⟩, by omega⟩
    · rintro ⟨p₁, p₂⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
      exact ⟨⟨hp.1.1, ⟨p₂, hp.1.2, rfl⟩⟩, by omega⟩
    · rintro ⟨p₁, p₂⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
      obtain ⟨⟨_, ⟨b, _, rfl⟩⟩, _⟩ := hp
      exact Prod.ext rfl (by dsimp; omega)
    · rintro ⟨p₁, p₂⟩ _
      exact Prod.ext rfl (by dsimp; omega)
  · refine natRepCount_eq_zero_of_forall_gt fun a _ b' hb' ↦ ?_
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb'
    omega

private lemma natRepCount_image_add_both (S T : Finset ℕ) (d₁ d₂ s : ℕ) :
    natRepCount (S.image (· + d₁)) (T.image (· + d₂)) s =
      if d₁ + d₂ ≤ s then natRepCount S T (s - (d₁ + d₂)) else 0 := by
  rw [natRepCount_image_add_right, natRepCount_comm (S.image (· + d₁)) T,
    natRepCount_image_add_right, natRepCount_comm T S]
  split_ifs
  · rw [Nat.sub_sub, add_comm d₂ d₁]
  all_goals first | rfl | omega

private lemma natRepCount_image_add_right_of_le (S T : Finset ℕ) {d s : ℕ} (h : d ≤ s) :
    natRepCount S (T.image (· + d)) s = natRepCount S T (s - d) := by
  rw [natRepCount_image_add_right]; split_ifs; rfl

private lemma natRepCount_image_add_right_of_lt (S T : Finset ℕ) {d s : ℕ} (h : s < d) :
    natRepCount S (T.image (· + d)) s = 0 := by
  rw [natRepCount_image_add_right]; split_ifs <;> first | rfl | omega

private lemma natRepCount_image_add_both_of_le (S T : Finset ℕ) {d₁ d₂ s : ℕ}
    (h : d₁ + d₂ ≤ s) :
    natRepCount (S.image (· + d₁)) (T.image (· + d₂)) s = natRepCount S T (s - (d₁ + d₂)) := by
  rw [natRepCount_image_add_both]; split_ifs; rfl

private lemma natRepCount_image_add_both_of_lt (S T : Finset ℕ) {d₁ d₂ s : ℕ}
    (h : s < d₁ + d₂) :
    natRepCount (S.image (· + d₁)) (T.image (· + d₂)) s = 0 := by
  rw [natRepCount_image_add_both]; split_ifs <;> first | rfl | omega

private lemma two_mul_natRepCount_part_le {A A₁ A₂ : Finset ℕ} (hpart : A₁ ∪ A₂ = A)
    (hdisj : Disjoint A₁ A₂) {s : ℕ} (hzero : natRepCount A₁ A₁ s = 0) :
    2 * natRepCount A A₁ s ≤ natRepCount A A s := by
  rw [← hpart, natRepCount_disjoint_union_left _ hdisj, natRepCount_disjoint_union_self hdisj]
  have hcomm := natRepCount_comm A₁ A₂ s
  omega

private lemma natRepCount_image_pred_right {S T : Finset ℕ} (hT : ∀ b ∈ T, 1 ≤ b) (s : ℕ) :
    natRepCount S (T.image (· - 1)) s = natRepCount S T (s + 1) := by
  unfold natRepCount
  refine Finset.card_nbij' (fun p ↦ (p.1, p.2 + 1)) (fun p ↦ (p.1, p.2 - 1)) ?_ ?_
    (fun ⟨_, _⟩ _ ↦ Prod.ext rfl rfl) ?_
  · rintro ⟨p₁, p₂⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    obtain ⟨⟨hp1, ⟨b, hb, rfl⟩⟩, hsum⟩ := hp
    exact ⟨⟨hp1, by rwa [Nat.sub_add_cancel (hT b hb)]⟩, by omega⟩
  · rintro ⟨p₁, p₂⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    have hb1 := hT p₂ hp.1.2
    exact ⟨⟨hp.1.1, ⟨p₂, hp.1.2, rfl⟩⟩, by omega⟩
  · rintro ⟨p₁, p₂⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    have hb1 := hT p₂ hp.1.2
    exact Prod.ext rfl (by dsimp; omega)

private lemma natRepCount_image_pred_both {S T : Finset ℕ} (hS : ∀ a ∈ S, 1 ≤ a)
    (hT : ∀ b ∈ T, 1 ≤ b) (s : ℕ) :
    natRepCount (S.image (· - 1)) (T.image (· - 1)) s = natRepCount S T (s + 2) := by
  rw [natRepCount_image_pred_right hT, natRepCount_comm (S.image (· - 1)) T,
    natRepCount_image_pred_right hS, natRepCount_comm T S]

private lemma natRepCount_add_natRepCount_eq_addConvolution {m : ℕ} [NeZero m]
    (A₀ : Finset (ZMod m)) {r : ℕ} (hr : r < m) :
    natRepCount (A₀.image ZMod.val) (A₀.image ZMod.val) r +
        natRepCount (A₀.image ZMod.val) (A₀.image ZMod.val) (r + m) =
      A₀.addConvolution A₀ (r : ZMod m) := by
  let A := A₀.image ZMod.val
  have hm_pos : 0 < m := NeZero.pos m
  have hdisj : Disjoint {p ∈ A ×ˢ A | p.1 + p.2 = r} {p ∈ A ×ˢ A | p.1 + p.2 = r + m} := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    omega
  unfold natRepCount
  change #{p ∈ A ×ˢ A | p.1 + p.2 = r} + #{p ∈ A ×ˢ A | p.1 + p.2 = r + m} =
    A₀.addConvolution A₀ (r : ZMod m)
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_add_eq]
  refine Finset.card_nbij' (fun p ↦ ((p.1 : ZMod m), (p.2 : ZMod m)))
    (fun q ↦ (q.1.val, q.2.val)) ?_ ?_ ?_ (fun q _ ↦
      Prod.ext (ZMod.natCast_zmod_val q.1) (ZMod.natCast_zmod_val q.2))
  · rintro ⟨p₁, p₂⟩ hp
    simp only [A, Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image] at hp ⊢
    rcases hp with ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hsum⟩ | ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hsum⟩
    · simp only [ZMod.natCast_zmod_val]
      exact ⟨⟨hx, hy⟩, by calc
        x + y = ((x.val + y.val : ℕ) : ZMod m) := by simp [Nat.cast_add]
        _ = (r : ZMod m) := by rw [hsum]⟩
    · simp only [ZMod.natCast_zmod_val]
      exact ⟨⟨hx, hy⟩, by calc
        x + y = ((x.val + y.val : ℕ) : ZMod m) := by simp [Nat.cast_add]
        _ = ((r + m : ℕ) : ZMod m) := by rw [hsum]
        _ = (r : ZMod m) := by simp⟩
  · rintro ⟨q₁, q₂⟩ hq
    simp only [A, Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image] at hq ⊢
    have hlt1 : q₁.val < m := ZMod.val_lt q₁
    have hlt2 : q₂.val < m := ZMod.val_lt q₂
    have hmod : (q₁.val + q₂.val) % m = r := by
      have hcast : ((q₁.val + q₂.val : ℕ) : ZMod m) = (r : ZMod m) := by
        simpa [Nat.cast_add] using hq.2
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr] at hval
    have hor : q₁.val + q₂.val = r ∨ q₁.val + q₂.val = r + m := by
      have hdiv := Nat.div_add_mod (q₁.val + q₂.val) m
      have hk_lt : (q₁.val + q₂.val) / m < 2 := Nat.div_lt_of_lt_mul (by omega)
      generalize (q₁.val + q₂.val) / m = k at hk_lt hdiv
      rcases (by omega : k = 0 ∨ k = 1) with hk | hk
      · left; rw [hk, mul_zero, zero_add, hmod] at hdiv; exact hdiv.symm
      · right; rw [hk, mul_one, hmod] at hdiv; omega
    rcases hor with hs | hs
    · exact Or.inl ⟨⟨⟨q₁, hq.1.1, rfl⟩, ⟨q₂, hq.1.2, rfl⟩⟩, hs⟩
    · exact Or.inr ⟨⟨⟨q₁, hq.1.1, rfl⟩, ⟨q₂, hq.1.2, rfl⟩⟩, hs⟩
  · rintro ⟨p₁, p₂⟩ hp
    simp only [A, Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image] at hp
    rcases hp with ⟨⟨⟨x, _, rfl⟩, ⟨y, _, rfl⟩⟩, _⟩ | ⟨⟨⟨x, _, rfl⟩, ⟨y, _, rfl⟩⟩, _⟩ <;>
      exact Prod.ext (ZMod.val_natCast_of_lt (ZMod.val_lt x))
        (ZMod.val_natCast_of_lt (ZMod.val_lt y))

private lemma exists_mem_image_val_add_eq {m R : ℕ} [NeZero m] {A₀ : Finset (ZMod m)}
    (hA₀ : (A₀ : Set (ZMod m)).IsBoundedAddBasis R) {r : ℕ} (hr : r < m) :
    ∃ a₁ ∈ A₀.image ZMod.val, ∃ a₂ ∈ A₀.image ZMod.val, a₁ + a₂ = r ∨ a₁ + a₂ = r + m := by
  have h1 : 1 ≤ A₀.addConvolution A₀ (r : ZMod m) :=
    ((Set.isBoundedAddBasis_coe_iff A₀ R).mp hA₀ (r : ZMod m)).1
  have heq := natRepCount_add_natRepCount_eq_addConvolution A₀ hr
  have hpos : 0 < natRepCount (A₀.image ZMod.val) (A₀.image ZMod.val) r ∨
      0 < natRepCount (A₀.image ZMod.val) (A₀.image ZMod.val) (r + m) := by omega
  rcases hpos with hp | hp
  · obtain ⟨p, hp'⟩ := Finset.card_pos.mp hp
    rw [Finset.mem_filter, Finset.mem_product] at hp'
    exact ⟨p.1, hp'.1.1, p.2, hp'.1.2, Or.inl hp'.2⟩
  · obtain ⟨p, hp'⟩ := Finset.card_pos.mp hp
    rw [Finset.mem_filter, Finset.mem_product] at hp'
    exact ⟨p.1, hp'.1.1, p.2, hp'.1.2, Or.inr hp'.2⟩

private lemma natRepCount_image_val_add_le {m R : ℕ} [NeZero m] {A₀ : Finset (ZMod m)}
    (hA₀ : (A₀ : Set (ZMod m)).IsBoundedAddBasis R) {r : ℕ} (hr : r < m) :
    natRepCount (A₀.image ZMod.val) (A₀.image ZMod.val) r +
      natRepCount (A₀.image ZMod.val) (A₀.image ZMod.val) (r + m) ≤ R := by
  rw [natRepCount_add_natRepCount_eq_addConvolution A₀ hr]
  exact ((Set.isBoundedAddBasis_coe_iff A₀ R).mp hA₀ (r : ZMod m)).2

private lemma natRepCount_image_val_le {m R : ℕ} [NeZero m] {A₀ : Finset (ZMod m)}
    (hA₀ : (A₀ : Set (ZMod m)).IsBoundedAddBasis R) (s : ℕ) :
    natRepCount (A₀.image ZMod.val) (A₀.image ZMod.val) s ≤ R := by
  rcases lt_or_ge s m with hlt | hge
  · exact le_self_add.trans (natRepCount_image_val_add_le hA₀ hlt)
  · rcases lt_or_ge s (2 * m) with hlt2 | hge2
    · have hr : s - m < m := by omega
      have hsum := natRepCount_image_val_add_le hA₀ hr
      have heq : s - m + m = s := by omega
      rw [heq] at hsum
      exact le_add_self.trans hsum
    · have hzero : natRepCount (A₀.image ZMod.val) (A₀.image ZMod.val) s = 0 := by
        refine natRepCount_eq_zero_of_forall_lt fun a ha b hb ↦ ?_
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
        have hx := ZMod.val_lt x
        have hy := ZMod.val_lt y
        omega
      rw [hzero]
      exact Nat.zero_le R

private lemma natRepCount_union_shift_le_of_lt {d R : ℕ} [NeZero d] {A₀ : Finset (ZMod d)}
    (hA₀ : (A₀ : Set (ZMod d)).IsBoundedAddBasis R) {S : Finset ℕ} {s : ℕ} (hs : s < d) :
    natRepCount (A₀.image ZMod.val ∪ S.image (· + d))
      (A₀.image ZMod.val ∪ S.image (· + d)) s ≤ R := by
  let A := A₀.image ZMod.val
  have h1 := natRepCount_union_self_le A (S.image (· + d)) s
  have h2 : natRepCount A (S.image (· + d)) s = 0 :=
    natRepCount_image_add_right_of_lt A S hs
  have h3 : natRepCount (S.image (· + d)) (S.image (· + d)) s = 0 :=
    natRepCount_image_add_both_of_lt S S (by omega)
  have h4 : natRepCount A A s ≤ R := natRepCount_image_val_le hA₀ s
  dsimp only [A] at h1 h2 h4
  omega

private lemma natRepCount_union_shift_le_two_mul {d R : ℕ} [NeZero d] {A₀ : Finset (ZMod d)}
    (hA₀ : (A₀ : Set (ZMod d)).IsBoundedAddBasis R) {S : Finset ℕ}
    (hS : S ⊆ A₀.image ZMod.val) (s : ℕ) :
    natRepCount (A₀.image ZMod.val ∪ S.image (· + d))
      (A₀.image ZMod.val ∪ S.image (· + d)) s ≤ 2 * R := by
  let A := A₀.image ZMod.val
  have hA_lt : ∀ a ∈ A, a < d := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact ZMod.val_lt x
  rcases lt_or_ge s d with hs1 | hs1
  · have := natRepCount_union_shift_le_of_lt hA₀ (S := S) hs1
    omega
  · have h1 := natRepCount_union_self_le A (S.image (· + d)) s
    have h2 : natRepCount A (S.image (· + d)) s ≤ natRepCount A A (s - d) := by
      rw [natRepCount_image_add_right_of_le A S hs1]
      exact natRepCount_mono Subset.rfl hS _
    rcases lt_or_ge s (2 * d) with hs2 | hs2
    · have h3 : natRepCount (S.image (· + d)) (S.image (· + d)) s = 0 :=
        natRepCount_image_add_both_of_lt S S (by omega)
      have hr : s - d < d := by omega
      have hsum : natRepCount A A (s - d) + natRepCount A A (s - d + d) ≤ R :=
        natRepCount_image_val_add_le hA₀ hr
      have heq : s - d + d = s := by omega
      rw [heq] at hsum
      dsimp only [A] at h1 h2 hsum
      omega
    · have h0 : natRepCount A A s = 0 :=
        natRepCount_eq_zero_of_forall_lt fun a ha b hb ↦ by
          have := hA_lt a ha; have := hA_lt b hb; omega
      have h3 : natRepCount (S.image (· + d)) (S.image (· + d)) s ≤
          natRepCount A A (s - 2 * d) := by
        rw [natRepCount_image_add_both_of_le S S (by omega)]
        have heq2 : s - (d + d) = s - 2 * d := by omega
        rw [heq2]
        exact natRepCount_mono hS hS _
      rcases lt_or_ge s (3 * d) with hs3 | hs3
      · have hr : s - 2 * d < d := by omega
        have hsum : natRepCount A A (s - 2 * d) + natRepCount A A (s - 2 * d + d) ≤ R :=
          natRepCount_image_val_add_le hA₀ hr
        have heq : s - 2 * d + d = s - d := by omega
        rw [heq] at hsum
        dsimp only [A] at h1 h0 h2 h3 hsum
        omega
      · have h2_zero : natRepCount A A (s - d) = 0 :=
          natRepCount_eq_zero_of_forall_lt fun a ha b hb ↦ by
            have := hA_lt a ha; have := hA_lt b hb; omega
        have h3_le : natRepCount A A (s - 2 * d) ≤ R := natRepCount_image_val_le hA₀ _
        dsimp only [A] at h1 h0 h2 h3 h2_zero h3_le
        omega

private lemma one_le_addConvolution_image_natCast {M : ℕ} {B₀ : Finset ℕ} {y : ZMod M}
    {b₁ b₂ N : ℕ} (hb₁ : b₁ ∈ B₀) (hb₂ : b₂ ∈ B₀) (hsum : b₁ + b₂ = N)
    (hy : (N : ZMod M) = y) :
    1 ≤ (B₀.image (Nat.cast : ℕ → ZMod M)).addConvolution
      (B₀.image (Nat.cast : ℕ → ZMod M)) y := by
  refine Nat.succ_le_of_lt (Finset.addConvolution_pos.mpr (Finset.mem_add.mpr ?_))
  refine ⟨(b₁ : ZMod M), Finset.mem_image_of_mem _ hb₁,
    (b₂ : ZMod M), Finset.mem_image_of_mem _ hb₂, ?_⟩
  rw [← Nat.cast_add, hsum, hy]

private lemma addConvolution_image_natCast_le_sum_range {M K : ℕ} [NeZero M]
    (B₀ : Finset ℕ) (y : ZMod M)
    (hub : ∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, b₁ + b₂ < y.val + K * M) :
    (B₀.image (Nat.cast : ℕ → ZMod M)).addConvolution
      (B₀.image (Nat.cast : ℕ → ZMod M)) y ≤
      ∑ k ∈ Finset.range K, natRepCount B₀ B₀ (y.val + k * M) := by
  classical
  let B := B₀.image (Nat.cast : ℕ → ZMod M)
  have hM_pos : 0 < M := NeZero.pos M
  have hmem_lift : ∀ z : ZMod M, z ∈ B → ∃ b ∈ B₀, (b : ZMod M) = z := fun z hz ↦
    Finset.mem_image.mp hz
  let secTotal : ZMod M → ℕ := fun z ↦ if hz : z ∈ B then (hmem_lift z hz).choose else 0
  have hsec_mem : ∀ z ∈ B, secTotal z ∈ B₀ := by
    intro z hz
    dsimp [secTotal]
    split_ifs
    exact (hmem_lift z hz).choose_spec.1
  have hsec_cast : ∀ z ∈ B, (secTotal z : ZMod M) = z := by
    intro z hz
    dsimp [secTotal]
    split_ifs
    exact (hmem_lift z hz).choose_spec.2
  have hinj_card : B.addConvolution B y ≤ #{q ∈ B₀ ×ˢ B₀ | ((q.1 + q.2 : ℕ) : ZMod M) = y} := by
    rw [← Finset.card_add_eq]
    refine Finset.card_le_card_of_injOn (fun p : ZMod M × ZMod M ↦ (secTotal p.1, secTotal p.2))
      ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨hsec_mem p.1 hp.1.1, hsec_mem p.2 hp.1.2⟩, ?_⟩
      rw [Nat.cast_add, hsec_cast p.1 hp.1.1, hsec_cast p.2 hp.1.2, hp.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext
        (by rw [← hsec_cast p₁.1 hp₁.1.1, ← hsec_cast p₂.1 hp₂.1.1, heq.1])
        (by rw [← hsec_cast p₁.2 hp₁.1.2, ← hsec_cast p₂.2 hp₂.1.2, heq.2])
  have hsub : ({q ∈ B₀ ×ˢ B₀ | ((q.1 + q.2 : ℕ) : ZMod M) = y} : Finset (ℕ × ℕ)) ⊆
      (Finset.range K).biUnion fun k ↦ {q ∈ B₀ ×ˢ B₀ | q.1 + q.2 = y.val + k * M} := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_range] at hq ⊢
    have hmod : (q.1 + q.2) % M = y.val := by
      have hval := congrArg ZMod.val hq.2
      rwa [ZMod.val_natCast] at hval
    have hdiv := Nat.div_add_mod (q.1 + q.2) M
    let k := (q.1 + q.2) / M
    have hsum_eq : q.1 + q.2 = y.val + k * M := by
      calc
        q.1 + q.2 = M * k + (q.1 + q.2) % M := hdiv.symm
        _ = y.val + k * M := by rw [hmod, mul_comm M k, add_comm]
    have hlt_all : y.val + k * M < y.val + K * M := hsum_eq ▸ hub q.1 hq.1.1 q.2 hq.1.2
    have hk_lt : k < K := (Nat.mul_lt_mul_right hM_pos).mp (by omega)
    exact ⟨k, hk_lt, hq.1, hsum_eq⟩
  exact hinj_card.trans ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)

/-! ### 4. Chen's and Ding--Zhao's Comparison Lemmas and Global Bound $R_m \le 192$ -/

/-- Natural-number formulation of Chen's comparison bound: for positive integers `m₁, m₂` with
`m₁ < m₂` and `2 * m₂ < 3 * m₁`, we have `ZMod.ruzsaNumber m₁ ≤ 6 * ZMod.ruzsaNumber m₂`. -/
theorem chen_comparison_nat {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hlt : m₁ < m₂) (hub : 2 * m₂ < 3 * m₁) :
    ZMod.ruzsaNumber m₁ ≤ 6 * ZMod.ruzsaNumber m₂ := by
  set R := ZMod.ruzsaNumber m₂
  obtain ⟨A₀, hA₀⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber m₂
  change (A₀ : Set (ZMod m₂)).IsBoundedAddBasis R at hA₀
  let A := A₀.image ZMod.val
  let A_low := A.filter fun a ↦ 2 * a < m₁
  let A' := A_low.image (· + m₂)
  let B₀ := A ∪ A'
  let B := B₀.image (Nat.cast : ℕ → ZMod m₁)
  have hm₁_pos : 0 < m₁ := NeZero.pos m₁
  have hA_lt : ∀ a ∈ A, a < m₂ := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact ZMod.val_lt x
  have hB₀_ub : ∀ b ∈ B₀, 2 * b + 1 ≤ 2 * m₂ + m₁ := by
    intro b hb
    rcases Finset.mem_union.mp hb with hbA | hbA'
    · have := hA_lt b hbA; omega
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbA'
      have := (Finset.mem_filter.mp ha).2; omega
  have hg_lt : ∀ S < m₂, natRepCount B₀ B₀ S ≤ R :=
    fun S hS ↦ natRepCount_union_shift_le_of_lt hA₀ hS
  have hg_two : ∀ S : ℕ, natRepCount B₀ B₀ S ≤ 2 * R :=
    fun S ↦ natRepCount_union_shift_le_two_mul hA₀ (Finset.filter_subset _ _) S
  have hg_high : ∀ S : ℕ, 4 * m₂ + m₁ < 2 * S + 3 → natRepCount B₀ B₀ S ≤ R := by
    intro S hS
    have h1 : natRepCount B₀ B₀ S ≤ natRepCount A A S + 2 * natRepCount A A' S +
        natRepCount A' A' S := natRepCount_union_self_le A A' S
    have h0 : natRepCount A A S = 0 :=
      natRepCount_eq_zero_of_forall_lt fun a ha b hb ↦ by
        have := hA_lt a ha; have := hA_lt b hb; omega
    have hmid : natRepCount A A' S = 0 :=
      natRepCount_eq_zero_of_forall_lt fun a ha b' hb' ↦ by
        have ha_lt := hA_lt a ha
        obtain ⟨b, hb_low, rfl⟩ := Finset.mem_image.mp hb'
        have hb_lt := (Finset.mem_filter.mp hb_low).2
        omega
    have h3 : natRepCount A' A' S ≤ R := by
      dsimp [A']
      rw [natRepCount_image_add_both_of_le A_low A_low (by omega)]
      exact (natRepCount_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) _).trans
        (natRepCount_image_val_le hA₀ _)
    omega
  have hbasis : (B : Set (ZMod m₁)).IsBoundedAddBasis (6 * R) := by
    rw [Set.isBoundedAddBasis_coe_iff]
    intro y
    refine ⟨?_, ?_⟩
    · let r := (y.val + m₁ - m₂ % m₁) % m₁
      let N := r + m₂
      have hr_lt₁ : r < m₁ := Nat.mod_lt _ hm₁_pos
      have hr_lt₂ : r < m₂ := hr_lt₁.trans hlt
      have hmod_lt : m₂ % m₁ < m₁ := Nat.mod_lt m₂ hm₁_pos
      have hN_cast : (N : ZMod m₁) = y := by
        dsimp [N, r]
        rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
          ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, ZMod.natCast_mod, sub_add_cancel]
      obtain ⟨a₁, ha₁, a₂, ha₂, hor⟩ := exists_mem_image_val_add_eq hA₀ hr_lt₂
      rcases hor with hsum | hsum
      · have hlow : 2 * a₁ < m₁ ∨ 2 * a₂ < m₁ := by omega
        rcases hlow with h1 | h2
        · exact one_le_addConvolution_image_natCast
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha₁, h1⟩)))
            (Finset.mem_union_left _ ha₂) (by dsimp [N]; omega) hN_cast
        · exact one_le_addConvolution_image_natCast
            (Finset.mem_union_left _ ha₁)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha₂, h2⟩)))
            (by dsimp [N]; omega) hN_cast
      · exact one_le_addConvolution_image_natCast
          (Finset.mem_union_left _ ha₁) (Finset.mem_union_left _ ha₂) hsum hN_cast
    · have hsum_ub : B.addConvolution B y ≤
          ∑ k ∈ Finset.range 4, natRepCount B₀ B₀ (y.val + k * m₁) :=
        addConvolution_image_natCast_le_sum_range (K := 4) B₀ y fun b₁ hb₁ b₂ hb₂ ↦ by
          have := hB₀_ub b₁ hb₁; have := hB₀_ub b₂ hb₂; omega
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        zero_mul, add_zero, one_mul] at hsum_ub
      have hy_lt : y.val < m₂ := (ZMod.val_lt y).trans hlt
      have hk0 : natRepCount B₀ B₀ y.val ≤ R := hg_lt y.val hy_lt
      have hk2 : natRepCount B₀ B₀ (y.val + 2 * m₁) ≤ 2 * R := hg_two _
      rcases lt_or_ge (y.val + m₁) m₂ with hlt_m₂ | hge_m₂
      · have hk1 : natRepCount B₀ B₀ (y.val + m₁) ≤ R := hg_lt _ hlt_m₂
        have hk3 : natRepCount B₀ B₀ (y.val + 3 * m₁) ≤ 2 * R := hg_two _
        omega
      · have hk1 : natRepCount B₀ B₀ (y.val + m₁) ≤ 2 * R := hg_two _
        have hk3 : natRepCount B₀ B₀ (y.val + 3 * m₁) ≤ R := hg_high _ (by omega)
        omega
  exact hbasis.ruzsaNumber_le

/-- Chen's comparison bound over `ℝ`: if `m₁, m₂` are positive integers satisfying
`m₁ < m₂` and `(m₂ : ℝ) < (3 / 2 : ℝ) * m₁`, then
`ZMod.ruzsaNumber m₁ ≤ 6 * ZMod.ruzsaNumber m₂`. -/
theorem chen_comparison {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hlt : m₁ < m₂) (hub : (m₂ : ℝ) < (3 / 2 : ℝ) * m₁) :
    ZMod.ruzsaNumber m₁ ≤ 6 * ZMod.ruzsaNumber m₂ := by
  have hub_nat : 2 * m₂ < 3 * m₁ := by
    have hR : 2 * (m₂ : ℝ) < 3 * (m₁ : ℝ) := by linarith
    exact_mod_cast hR
  exact chen_comparison_nat hlt hub_nat

/-- Natural-number formulation of Ding--Zhao's comparison bound: for positive integers `m₁, m₂`
satisfying `3 * m₁ ≤ 2 * m₂` and `m₂ < 2 * m₁`, we have
`ZMod.ruzsaNumber m₂ ≤ 4 * ZMod.ruzsaNumber m₁`. -/
theorem ding_zhao_comparison_nat {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hlb : 3 * m₁ ≤ 2 * m₂) (hub : m₂ < 2 * m₁) :
    ZMod.ruzsaNumber m₂ ≤ 4 * ZMod.ruzsaNumber m₁ := by
  set R := ZMod.ruzsaNumber m₁
  obtain ⟨A₀, hA₀⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber m₁
  change (A₀ : Set (ZMod m₁)).IsBoundedAddBasis R at hA₀
  let A := A₀.image ZMod.val
  let A' := A.image (· + m₁)
  let B₀ := A ∪ A'
  let B := B₀.image (Nat.cast : ℕ → ZMod m₂)
  have hm₁_pos : 0 < m₁ := NeZero.pos m₁
  have hA_lt : ∀ a ∈ A, a < m₁ := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact ZMod.val_lt x
  have hB₀_lt : ∀ b ∈ B₀, b < 2 * m₁ := by
    intro b hb
    rcases Finset.mem_union.mp hb with hbA | hbA'
    · have := hA_lt b hbA; omega
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbA'
      have := hA_lt a ha; omega
  have hg_lt : ∀ S < m₁, natRepCount B₀ B₀ S ≤ R :=
    fun S hS ↦ natRepCount_union_shift_le_of_lt hA₀ hS
  have hg_two : ∀ S : ℕ, natRepCount B₀ B₀ S ≤ 2 * R :=
    fun S ↦ natRepCount_union_shift_le_two_mul hA₀ Subset.rfl S
  have hg_ge3 : ∀ S : ℕ, 3 * m₁ ≤ S → natRepCount B₀ B₀ S ≤ R := by
    intro S hS
    have h1 : natRepCount B₀ B₀ S ≤ natRepCount A A S + 2 * natRepCount A A' S +
        natRepCount A' A' S := natRepCount_union_self_le A A' S
    have h0 : natRepCount A A S = 0 :=
      natRepCount_eq_zero_of_forall_lt fun a ha b hb ↦ by
        have := hA_lt a ha; have := hA_lt b hb; omega
    have h2 : natRepCount A A' S = 0 := by
      dsimp [A']
      rw [natRepCount_image_add_right_of_le A A (by omega)]
      exact natRepCount_eq_zero_of_forall_lt fun a ha b hb ↦ by
        have := hA_lt a ha; have := hA_lt b hb; omega
    have h3 : natRepCount A' A' S ≤ R := by
      dsimp [A']
      rw [natRepCount_image_add_both_of_le A A (by omega)]
      exact natRepCount_image_val_le hA₀ _
    omega
  have hg_ge4 : ∀ S : ℕ, 4 * m₁ ≤ S → natRepCount B₀ B₀ S = 0 := by
    intro S hS
    exact natRepCount_eq_zero_of_forall_lt fun b₁ hb₁ b₂ hb₂ ↦ by
      have := hB₀_lt b₁ hb₁; have := hB₀_lt b₂ hb₂; omega
  have hbasis : (B : Set (ZMod m₂)).IsBoundedAddBasis (4 * R) := by
    rw [Set.isBoundedAddBasis_coe_iff]
    intro y
    refine ⟨?_, ?_⟩
    · let N := if y.val < m₁ then y.val + m₂ else y.val
      have hy_lt : y.val < m₂ := ZMod.val_lt y
      have hN_bounds : m₁ ≤ N ∧ N < 3 * m₁ := by
        dsimp [N]
        split_ifs with hlt_y <;> omega
      have hN_cast : (N : ZMod m₂) = y := by
        dsimp [N]
        split_ifs with hlt_y
        · simp [Nat.cast_add]
        · exact ZMod.natCast_zmod_val y
      let r := N % m₁
      let q := N / m₁
      have hr_lt : r < m₁ := Nat.mod_lt N hm₁_pos
      have hq_ge : 1 ≤ q := Nat.div_pos hN_bounds.1 hm₁_pos
      have hq_lt : q < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hdiv := Nat.div_add_mod N m₁
      have hN_cases : N = r + m₁ ∨ N = r + 2 * m₁ := by
        change m₁ * q + r = N at hdiv
        rcases (by omega : q = 1 ∨ q = 2) with hq1 | hq2
        · left; rw [hq1, mul_one] at hdiv; omega
        · right; rw [hq2] at hdiv; omega
      obtain ⟨a₁, ha₁, a₂, ha₂, hor⟩ := exists_mem_image_val_add_eq hA₀ hr_lt
      rcases hN_cases with hN | hN <;> rcases hor with hsum | hsum
      · exact one_le_addConvolution_image_natCast
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₁))
          (Finset.mem_union_left _ ha₂) (by omega) hN_cast
      · exact one_le_addConvolution_image_natCast
          (Finset.mem_union_left _ ha₁) (Finset.mem_union_left _ ha₂) (by omega) hN_cast
      · exact one_le_addConvolution_image_natCast
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₁))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₂)) (by omega) hN_cast
      · exact one_le_addConvolution_image_natCast
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₁))
          (Finset.mem_union_left _ ha₂) (by omega) hN_cast
    · have hsum_ub : B.addConvolution B y ≤
          ∑ k ∈ Finset.range 3, natRepCount B₀ B₀ (y.val + k * m₂) :=
        addConvolution_image_natCast_le_sum_range (K := 3) B₀ y fun b₁ hb₁ b₂ hb₂ ↦ by
          have := hB₀_lt b₁ hb₁; have := hB₀_lt b₂ hb₂; omega
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        zero_mul, add_zero, one_mul] at hsum_ub
      rcases lt_or_ge y.val m₁ with hlt_m₁ | hge_m₁
      · have hk0 : natRepCount B₀ B₀ y.val ≤ R := hg_lt y.val hlt_m₁
        have hk1 : natRepCount B₀ B₀ (y.val + m₂) ≤ 2 * R := hg_two _
        have hk2 : natRepCount B₀ B₀ (y.val + 2 * m₂) ≤ R := hg_ge3 _ (by omega)
        omega
      · have hk0 : natRepCount B₀ B₀ y.val ≤ 2 * R := hg_two _
        have hk1 : natRepCount B₀ B₀ (y.val + m₂) ≤ 2 * R := hg_two _
        have hk2 : natRepCount B₀ B₀ (y.val + 2 * m₂) = 0 := hg_ge4 _ (by omega)
        omega
  exact hbasis.ruzsaNumber_le

/-- Ding--Zhao's comparison bound over `ℝ`: if `m₁, m₂` are positive integers satisfying
`(3 / 2 : ℝ) * m₁ ≤ m₂` and `m₂ < 2 * m₁`, then
`ZMod.ruzsaNumber m₂ ≤ 4 * ZMod.ruzsaNumber m₁`. -/
theorem ding_zhao_comparison {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hlb : (3 / 2 : ℝ) * m₁ ≤ m₂) (hub : m₂ < 2 * m₁) :
    ZMod.ruzsaNumber m₂ ≤ 4 * ZMod.ruzsaNumber m₁ := by
  have hlb_nat : 3 * m₁ ≤ 2 * m₂ := by
    have hR : 3 * (m₁ : ℝ) ≤ 2 * (m₂ : ℝ) := by linarith
    exact_mod_cast hR
  exact ding_zhao_comparison_nat hlb_nat hub

/-- Unconditional global upper bound `ZMod.ruzsaNumber m ≤ 192` for every positive integer `m`,
combining the Euclidean grid bound for `m ≤ 4356`, short-interval prime existence for `m > 4356`,
Chen's prime-square bound `R_{2p^2} ≤ 48`, and Ding--Zhao's comparison bound. -/
theorem ruzsaNumber_le_192 (m : ℕ) [NeZero m] : ZMod.ruzsaNumber m ≤ 192 := by
  rcases le_or_gt m 4356 with hle | hgt
  · exact (ZMod.ruzsaNumber_le_two_mul_of_le_sq (k := 66) (by decide) (by omega)).trans (by decide)
  · obtain ⟨p, hp, h3, h4⟩ := Nat.exists_prime_sq_between_three_four hgt
    have hp_pos : 0 < p := hp.pos
    have hnz : NeZero (2 * p ^ 2) := ⟨by positivity⟩
    calc
      ZMod.ruzsaNumber m ≤ 4 * ZMod.ruzsaNumber (2 * p ^ 2) :=
        ding_zhao_comparison_nat (m₁ := 2 * p ^ 2) (by omega) (by omega)
      _ ≤ 4 * 48 := Nat.mul_le_mul_left 4 (ZMod.ruzsaNumber_two_mul_sq_le_of_prime hp)
      _ = 192 := by decide

/-! ### 5. Adjacent Fourfold Comparison Bounds and Uniform Bound $|R_{m+1} - R_m| \le 144$ -/

/-- Upper bound `ZMod.ruzsaNumber (m + 1) ≤ 4 * ZMod.ruzsaNumber m` for every positive integer
`m`. -/
theorem ruzsaNumber_succ_le_four_mul (m : ℕ) [NeZero m] :
    ZMod.ruzsaNumber (m + 1) ≤ 4 * ZMod.ruzsaNumber m := by
  set R := ZMod.ruzsaNumber m
  obtain ⟨A₀, hA₀⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber m
  change (A₀ : Set (ZMod m)).IsBoundedAddBasis R at hA₀
  let A := A₀.image ZMod.val
  let A₁ := A.filter fun a ↦ m / 2 ≤ a
  let A₂ := A.filter fun a ↦ ¬ m / 2 ≤ a
  let A_plus := A₁.image (· + 1)
  let B₀ := A ∪ A_plus
  let B := B₀.image (Nat.cast : ℕ → ZMod (m + 1))
  have hm_pos : 0 < m := NeZero.pos m
  have hA_lt : ∀ a ∈ A, a < m := fun a ha ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact ZMod.val_lt x
  have hB₀_le : ∀ b ∈ B₀, b ≤ m := fun b hb ↦ by
    rcases Finset.mem_union.mp hb with hbA | hbA_plus
    · exact (hA_lt b hbA).le
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbA_plus
      have := hA_lt a (Finset.mem_of_mem_filter a ha); omega
  have hA_part : A₁ ∪ A₂ = A := Finset.filter_union_filter_not_eq _ A
  have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_filter_filter_not A A _
  have hA₁_sum_zero : ∀ s < m - 1, natRepCount A₁ A₁ s = 0 := fun s hs ↦
    natRepCount_eq_zero_of_forall_gt fun a ha b hb ↦ by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
  have hbasis : (B : Set (ZMod (m + 1))).IsBoundedAddBasis (4 * R) := by
    rw [Set.isBoundedAddBasis_coe_iff]
    intro y
    have hy_lt : y.val < m + 1 := ZMod.val_lt y
    refine ⟨?_, ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hy_lt) with hyn | hyn
      · obtain ⟨a₁, ha₁, a₂, ha₂, hor⟩ := exists_mem_image_val_add_eq hA₀ hyn
        rcases hor with hsum | hsum
        · exact one_le_addConvolution_image_natCast (Finset.mem_union_left _ ha₁)
            (Finset.mem_union_left _ ha₂) hsum (ZMod.natCast_zmod_val y)
        · have hcast : ((y.val + (m + 1) : ℕ) : ZMod (m + 1)) = y := by simp [Nat.cast_add]
          rcases (by omega : m / 2 ≤ a₁ ∨ m / 2 ≤ a₂) with h1 | h2
          · exact one_le_addConvolution_image_natCast
              (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha₁, h1⟩)))
              (Finset.mem_union_left _ ha₂) (by omega) hcast
          · exact one_le_addConvolution_image_natCast (Finset.mem_union_left _ ha₁)
              (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha₂, h2⟩)))
              (by omega) hcast
      · obtain ⟨a₁, ha₁, a₂, ha₂, hor⟩ := exists_mem_image_val_add_eq hA₀ (by omega : m - 1 < m)
        have := hA_lt a₁ ha₁; have := hA_lt a₂ ha₂
        have hcast : (m : ZMod (m + 1)) = y :=
          (congrArg Nat.cast hyn.symm).trans (ZMod.natCast_zmod_val y)
        rcases (by omega : m / 2 ≤ a₁ ∨ m / 2 ≤ a₂) with h1 | h2
        · exact one_le_addConvolution_image_natCast
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha₁, h1⟩)))
            (Finset.mem_union_left _ ha₂) (by omega) hcast
        · exact one_le_addConvolution_image_natCast (Finset.mem_union_left _ ha₁)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha₂, h2⟩)))
            (by omega) hcast
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hy_lt) with hyn | hyn
      · have hsum_ub : B.addConvolution B y ≤
            ∑ k ∈ Finset.range 2, natRepCount B₀ B₀ (y.val + k * (m + 1)) :=
          addConvolution_image_natCast_le_sum_range (K := 2) B₀ y fun b₁ hb₁ b₂ hb₂ ↦ by
            have := hB₀_le b₁ hb₁; have := hB₀_le b₂ hb₂; omega
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          zero_mul, add_zero, one_mul] at hsum_ub
        have hub_hi : natRepCount B₀ B₀ (y.val + (m + 1)) ≤
            natRepCount A A (y.val + (m + 1)) + 2 * natRepCount A A (y.val + m) +
              natRepCount A A (y.val + m - 1) := by
          have h1 : natRepCount B₀ B₀ (y.val + (m + 1)) ≤
              natRepCount A A (y.val + (m + 1)) + 2 * natRepCount A A_plus (y.val + (m + 1)) +
                natRepCount A_plus A_plus (y.val + (m + 1)) :=
            natRepCount_union_self_le A A_plus (y.val + (m + 1))
          have h2 : natRepCount A A_plus (y.val + (m + 1)) ≤ natRepCount A A (y.val + m) := by
            dsimp [A_plus]; rw [natRepCount_image_add_right_of_le A A₁ (by omega)]
            have heq : y.val + (m + 1) - 1 = y.val + m := by omega
            exact heq ▸ natRepCount_mono Subset.rfl (Finset.filter_subset _ _) _
          have h3 : natRepCount A_plus A_plus (y.val + (m + 1)) ≤
              natRepCount A A (y.val + m - 1) := by
            dsimp [A_plus]; rw [natRepCount_image_add_both_of_le A₁ A₁ (by omega)]
            have heq : y.val + (m + 1) - (1 + 1) = y.val + m - 1 := by omega
            exact heq ▸ natRepCount_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) _
          omega
        rcases eq_or_ne y.val 0 with hy0 | hy0
        · rw [hy0] at hsum_ub hub_hi; simp only [zero_add] at hsum_ub hub_hi
          have hlo : natRepCount B₀ B₀ 0 ≤ natRepCount A A 0 := by
            have h1 : natRepCount B₀ B₀ 0 ≤
                natRepCount A A 0 + 2 * natRepCount A A_plus 0 + natRepCount A_plus A_plus 0 :=
              natRepCount_union_self_le A A_plus 0
            have h2 := natRepCount_image_add_right_of_lt A A₁ (by omega : 0 < 1)
            have h3 := natRepCount_image_add_both_of_lt A₁ A₁ (by omega : 0 < 1 + 1)
            dsimp [A_plus] at h1; omega
          have h0m : natRepCount A A 0 + natRepCount A A m ≤ R := by
            simpa [A] using natRepCount_image_val_add_le hA₀ hm_pos
          have hm1 : natRepCount A A (m - 1) ≤ R := natRepCount_image_val_le hA₀ _
          have hmp1 : natRepCount A A (m + 1) ≤ R := natRepCount_image_val_le hA₀ _
          omega
        · have hlo : natRepCount B₀ B₀ y.val ≤
              natRepCount A A y.val + natRepCount A A (y.val - 1) := by
            have h1 : natRepCount B₀ B₀ y.val ≤
                natRepCount A A y.val + 2 * natRepCount A A_plus y.val +
                  natRepCount A_plus A_plus y.val :=
              natRepCount_union_self_le A A_plus y.val
            have h2 : 2 * natRepCount A A_plus y.val ≤ natRepCount A A (y.val - 1) := by
              dsimp [A_plus]; rw [natRepCount_image_add_right_of_le A A₁ (by omega)]
              exact two_mul_natRepCount_part_le hA_part hA_disj (hA₁_sum_zero _ (by omega))
            have h3 : natRepCount A_plus A_plus y.val = 0 := by
              dsimp [A_plus]; rw [natRepCount_image_add_both]
              split_ifs with hge2
              · exact hA₁_sum_zero _ (by omega)
              · rfl
            omega
          have hpair1 : natRepCount A A y.val + natRepCount A A (y.val + m) ≤ R :=
            natRepCount_image_val_add_le hA₀ hyn
          have hpair2 : natRepCount A A (y.val - 1) + natRepCount A A (y.val - 1 + m) ≤ R :=
            natRepCount_image_val_add_le hA₀ (r := y.val - 1) (by omega)
          have heq_sub : y.val - 1 + m = y.val + m - 1 := by omega
          rw [heq_sub] at hpair2
          have hhi_single : natRepCount A A (y.val + (m + 1)) ≤ R := natRepCount_image_val_le hA₀ _
          omega
      · have hsum_ub : B.addConvolution B y ≤
            ∑ k ∈ Finset.range 1, natRepCount B₀ B₀ (y.val + k * (m + 1)) :=
          addConvolution_image_natCast_le_sum_range (K := 1) B₀ y fun b₁ hb₁ b₂ hb₂ ↦ by
            have := hB₀_le b₁ hb₁; have := hB₀_le b₂ hb₂; omega
        simp only [Finset.sum_range_one, zero_mul, add_zero, hyn] at hsum_ub
        have h1 : natRepCount B₀ B₀ m ≤
            natRepCount A A m + 2 * natRepCount A A_plus m + natRepCount A_plus A_plus m :=
          natRepCount_union_self_le A A_plus m
        have hfm : natRepCount A A m ≤ R := natRepCount_image_val_le hA₀ m
        have hmid : natRepCount A A_plus m ≤ R := by
          dsimp [A_plus]; rw [natRepCount_image_add_right_of_le A A₁ hm_pos]
          exact (natRepCount_mono Subset.rfl (Finset.filter_subset _ _) _).trans
            (natRepCount_image_val_le hA₀ _)
        have htop : natRepCount A_plus A_plus m ≤ R := by
          dsimp [A_plus]; rw [natRepCount_image_add_both]
          split_ifs with hge2
          · exact (natRepCount_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) _).trans
              (natRepCount_image_val_le hA₀ _)
          · omega
        omega
  exact hbasis.ruzsaNumber_le

/-- Upper bound `ZMod.ruzsaNumber m ≤ 4 * ZMod.ruzsaNumber (m + 1)` for every positive integer
`m`. -/
theorem ruzsaNumber_le_four_mul_succ (m : ℕ) [NeZero m] :
    ZMod.ruzsaNumber m ≤ 4 * ZMod.ruzsaNumber (m + 1) := by
  rcases lt_or_ge m 3 with hm3 | hm3
  · have hm_pos : 0 < m := NeZero.pos m
    have hpos := ZMod.ruzsaNumber_pos (m + 1)
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · rw [ZMod.ruzsaNumber_one]; omega
    · rw [ZMod.ruzsaNumber_two]; omega
  · set R := ZMod.ruzsaNumber (m + 1)
    have hR2 : 2 ≤ R := ZMod.two_le_ruzsaNumber (m := m + 1) (by omega)
    obtain ⟨A₀, hA₀⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber (m + 1)
    change (A₀ : Set (ZMod (m + 1))).IsBoundedAddBasis R at hA₀
    let A := A₀.image ZMod.val
    let A₁ := A.filter fun a ↦ m + 2 ≤ 2 * a
    let A₂ := A.filter fun a ↦ ¬ m + 2 ≤ 2 * a
    let A_minus := A₁.image (· - 1)
    let B₀ := A ∪ A_minus
    let B := B₀.image (Nat.cast : ℕ → ZMod m)
    have hA_le : ∀ a ∈ A, a ≤ m := fun a ha ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; have := ZMod.val_lt x; omega
    have hA₁_pos : ∀ a ∈ A₁, 1 ≤ a := fun a ha ↦ by
      have := (Finset.mem_filter.mp ha).2; omega
    have hB₀_le : ∀ b ∈ B₀, b ≤ m := fun b hb ↦ by
      rcases Finset.mem_union.mp hb with hbA | hbA_minus
      · exact hA_le b hbA
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbA_minus
        have := hA_le a (Finset.mem_of_mem_filter a ha); omega
    have hA_part : A₁ ∪ A₂ = A := Finset.filter_union_filter_not_eq _ A
    have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_filter_filter_not A A _
    have hA₁_sum_zero : ∀ s < m + 2, natRepCount A₁ A₁ s = 0 := fun s hs ↦
      natRepCount_eq_zero_of_forall_gt fun a ha b hb ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
    have hbasis : (B : Set (ZMod m)).IsBoundedAddBasis (4 * R) := by
      rw [Set.isBoundedAddBasis_coe_iff]
      intro y
      have hy_lt : y.val < m := ZMod.val_lt y
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne y.val 0 with hy0 | hy0
        · obtain ⟨a₁, ha₁, a₂, ha₂, hor⟩ := exists_mem_image_val_add_eq hA₀ (Nat.lt_succ_self m)
          have := hA_le a₁ ha₁; have := hA_le a₂ ha₂
          have hy_eq : (m : ZMod m) = y := by
            have hy_zero : y = 0 := ZMod.val_injective m (by simpa using hy0)
            simp [hy_zero]
          exact one_le_addConvolution_image_natCast (Finset.mem_union_left _ ha₁)
            (Finset.mem_union_left _ ha₂) (by omega) hy_eq
        · obtain ⟨a₁, ha₁, a₂, ha₂, hor⟩ :=
            exists_mem_image_val_add_eq hA₀ (hy_lt.trans (Nat.lt_succ_self m))
          rcases hor with hsum | hsum
          · exact one_le_addConvolution_image_natCast (Finset.mem_union_left _ ha₁)
              (Finset.mem_union_left _ ha₂) hsum (ZMod.natCast_zmod_val y)
          · have hcast : ((y.val + m : ℕ) : ZMod m) = y := by simp [Nat.cast_add]
            rcases (by omega : m + 2 ≤ 2 * a₁ ∨ m + 2 ≤ 2 * a₂) with h1 | h2
            · exact one_le_addConvolution_image_natCast
                (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha₁, h1⟩)))
                (Finset.mem_union_left _ ha₂) (by omega) hcast
            · exact one_le_addConvolution_image_natCast (Finset.mem_union_left _ ha₁)
                (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha₂, h2⟩)))
                (by omega) hcast
      · rcases eq_or_ne y.val 0 with hy0 | hy0
        · have hsum_ub : B.addConvolution B y ≤
              ∑ k ∈ Finset.range 3, natRepCount B₀ B₀ (y.val + k * m) :=
            addConvolution_image_natCast_le_sum_range (K := 3) B₀ y fun b₁ hb₁ b₂ hb₂ ↦ by
              have := hB₀_le b₁ hb₁; have := hB₀_le b₂ hb₂; omega
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            zero_mul, one_mul, hy0] at hsum_ub
          have h0_le : natRepCount B₀ B₀ 0 ≤ 1 :=
            (Finset.card_le_card (t := {(0, 0)}) fun p hp ↦ by
              rw [Finset.mem_filter] at hp; exact Finset.mem_singleton.mpr (Prod.ext (by omega)
                (by omega))).trans (by simp)
          have h2m_le : natRepCount B₀ B₀ (2 * m) ≤ 1 :=
            (Finset.card_le_card (t := {(m, m)}) fun p hp ↦ by
              rw [Finset.mem_filter, Finset.mem_product] at hp
              have := hB₀_le p.1 hp.1.1; have := hB₀_le p.2 hp.1.2
              exact Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))).trans (by simp)
          have hm_le : natRepCount B₀ B₀ m ≤ 3 * R := by
            have h1 : natRepCount B₀ B₀ m ≤
                natRepCount A A m + 2 * natRepCount A A_minus m + natRepCount A_minus A_minus m :=
              natRepCount_union_self_le A A_minus m
            have hfm : natRepCount A A m ≤ R := natRepCount_image_val_le hA₀ m
            have hmid : 2 * natRepCount A A_minus m ≤ R := by
              dsimp [A_minus]; rw [natRepCount_image_pred_right hA₁_pos]
              exact (two_mul_natRepCount_part_le hA_part hA_disj
                (hA₁_sum_zero (m + 1) (by omega))).trans (natRepCount_image_val_le hA₀ (m + 1))
            have htop : natRepCount A_minus A_minus m ≤ R := by
              dsimp [A_minus]; rw [natRepCount_image_pred_both hA₁_pos hA₁_pos]
              exact (natRepCount_mono (Finset.filter_subset _ _)
                (Finset.filter_subset _ _) _).trans (natRepCount_image_val_le hA₀ _)
            omega
          omega
        · have hsum_ub : B.addConvolution B y ≤
              ∑ k ∈ Finset.range 2, natRepCount B₀ B₀ (y.val + k * m) :=
            addConvolution_image_natCast_le_sum_range (K := 2) B₀ y fun b₁ hb₁ b₂ hb₂ ↦ by
              have := hB₀_le b₁ hb₁; have := hB₀_le b₂ hb₂; omega
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            zero_mul, add_zero, one_mul] at hsum_ub
          have hlo : natRepCount B₀ B₀ y.val ≤
              natRepCount A A y.val + natRepCount A A (y.val + 1) := by
            have h1 : natRepCount B₀ B₀ y.val ≤
                natRepCount A A y.val + 2 * natRepCount A A_minus y.val +
                  natRepCount A_minus A_minus y.val :=
              natRepCount_union_self_le A A_minus y.val
            have hmid : 2 * natRepCount A A_minus y.val ≤ natRepCount A A (y.val + 1) := by
              dsimp [A_minus]; rw [natRepCount_image_pred_right hA₁_pos]
              exact two_mul_natRepCount_part_le hA_part hA_disj (hA₁_sum_zero _ (by omega))
            have htop : natRepCount A_minus A_minus y.val = 0 := by
              dsimp [A_minus]; rw [natRepCount_image_pred_both hA₁_pos hA₁_pos]
              exact hA₁_sum_zero _ (by omega)
            omega
          have hhi : natRepCount B₀ B₀ (y.val + m) ≤
              natRepCount A A (y.val + m) + 2 * natRepCount A A (y.val + (m + 1)) +
                natRepCount A A (y.val + 1 + (m + 1)) := by
            have h1 : natRepCount B₀ B₀ (y.val + m) ≤
                natRepCount A A (y.val + m) + 2 * natRepCount A A_minus (y.val + m) +
                  natRepCount A_minus A_minus (y.val + m) :=
              natRepCount_union_self_le A A_minus (y.val + m)
            have hmid : natRepCount A A_minus (y.val + m) ≤ natRepCount A A (y.val + (m + 1)) := by
              dsimp [A_minus]; rw [natRepCount_image_pred_right hA₁_pos]
              have heq : y.val + m + 1 = y.val + (m + 1) := by omega
              exact heq ▸ natRepCount_mono Subset.rfl (Finset.filter_subset _ _) _
            have htop : natRepCount A_minus A_minus (y.val + m) ≤
                natRepCount A A (y.val + 1 + (m + 1)) := by
              dsimp [A_minus]; rw [natRepCount_image_pred_both hA₁_pos hA₁_pos]
              have heq : y.val + m + 2 = y.val + 1 + (m + 1) := by omega
              exact heq ▸ natRepCount_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) _
            omega
          have hpair1 : natRepCount A A y.val + natRepCount A A (y.val + (m + 1)) ≤ R :=
            natRepCount_image_val_add_le hA₀ (hy_lt.trans (Nat.lt_succ_self m))
          have hpair2 :
              natRepCount A A (y.val + 1) + natRepCount A A (y.val + 1 + (m + 1)) ≤ R :=
            natRepCount_image_val_add_le hA₀ (r := y.val + 1) (by omega)
          have hsingle : natRepCount A A (y.val + m) ≤ R := natRepCount_image_val_le hA₀ _
          omega
    exact hbasis.ruzsaNumber_le

/-- Combined adjacent fourfold comparison bounds `R_m ≤ 4 R_{m+1}` and `R_{m+1} ≤ 4 R_m` for every
positive integer `m`. -/
theorem ruzsaNumber_adjacent_four_bounds (m : ℕ) [NeZero m] :
    ZMod.ruzsaNumber m ≤ 4 * ZMod.ruzsaNumber (m + 1) ∧
      ZMod.ruzsaNumber (m + 1) ≤ 4 * ZMod.ruzsaNumber m :=
  ⟨ruzsaNumber_le_four_mul_succ m, ruzsaNumber_succ_le_four_mul m⟩

/-- For every positive integer `m`, the adjacent Ruzsa numbers satisfy
`|R_{m+1} - R_m| ≤ 144`. -/
theorem abs_ruzsaNumber_succ_sub_le (m : ℕ) [NeZero m] :
    |(ZMod.ruzsaNumber (m + 1) : ℤ) - (ZMod.ruzsaNumber m : ℤ)| ≤ 144 := by
  have h1 := ruzsaNumber_le_four_mul_succ m
  have h2 := ruzsaNumber_succ_le_four_mul m
  have hub1 := ruzsaNumber_le_192 m
  have hub2 := ruzsaNumber_le_192 (m + 1)
  rw [abs_le]
  omega

/-! ### 6. Uniform and Eventual Adjacent-Difference Conjectures -/

/-- Ding--Zhao's uniform adjacent-difference claim asserting that `|R_{m+1} - R_m| ≤ 1` holds for
every positive integer `m` (subsequently disproved at `m = 36`, where `R_{36} = 6` and
`R_{37} = 4`). -/
def DingZhaoUniformAdjacentClaim : Prop :=
  ∀ (m : ℕ) [NeZero m], |(ZMod.ruzsaNumber (m + 1) : ℤ) - (ZMod.ruzsaNumber m : ℤ)| ≤ 1

/-- Definitional unfolding of `DingZhaoUniformAdjacentClaim`. -/
theorem dingZhaoUniformAdjacentClaim_def :
    DingZhaoUniformAdjacentClaim =
      (∀ (m : ℕ) [NeZero m], |(ZMod.ruzsaNumber (m + 1) : ℤ) - (ZMod.ruzsaNumber m : ℤ)| ≤ 1) :=
  rfl

/-- Logical characterization of `DingZhaoUniformAdjacentClaim`. -/
@[grind =]
theorem dingZhaoUniformAdjacentClaim_iff :
    DingZhaoUniformAdjacentClaim ↔
      ∀ (m : ℕ) [NeZero m], |(ZMod.ruzsaNumber (m + 1) : ℤ) - (ZMod.ruzsaNumber m : ℤ)| ≤ 1 :=
  Iff.rfl

/-- Ding--Zhao's revised eventual conjecture asserting that `|R_{m+1} - R_m| ≤ 1` holds for all
sufficiently large positive integers `m`. -/
def DingZhaoRevisedConjecture : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
    |(ZMod.ruzsaNumber (m + 1) : ℤ) - (ZMod.ruzsaNumber m : ℤ)| ≤ 1

/-- Definitional unfolding of `DingZhaoRevisedConjecture`. -/
theorem dingZhaoRevisedConjecture_def :
    DingZhaoRevisedConjecture =
      (∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
        |(ZMod.ruzsaNumber (m + 1) : ℤ) - (ZMod.ruzsaNumber m : ℤ)| ≤ 1) :=
  rfl

/-- Logical characterization of `DingZhaoRevisedConjecture`. -/
@[grind =]
theorem dingZhaoRevisedConjecture_iff :
    DingZhaoRevisedConjecture ↔
      ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
        |(ZMod.ruzsaNumber (m + 1) : ℤ) - (ZMod.ruzsaNumber m : ℤ)| ≤ 1 :=
  Iff.rfl

/-- Explicit threshold characterization of `DingZhaoRevisedConjecture`. -/
theorem dingZhaoRevisedConjecture_iff_exists_ge :
    DingZhaoRevisedConjecture ↔
      ∃ M : ℕ, ∀ m ≥ M, ∀ [NeZero m],
        |(ZMod.ruzsaNumber (m + 1) : ℤ) - (ZMod.ruzsaNumber m : ℤ)| ≤ 1 :=
  Filter.eventually_atTop

/-- The uniform claim `DingZhaoUniformAdjacentClaim` implies the eventual statement
`DingZhaoRevisedConjecture`. -/
theorem DingZhaoUniformAdjacentClaim.dingZhaoRevisedConjecture
    (h : DingZhaoUniformAdjacentClaim) : DingZhaoRevisedConjecture :=
  Filter.Eventually.of_forall fun m _ ↦ h m

end Papers.arxiv_2606_11069
