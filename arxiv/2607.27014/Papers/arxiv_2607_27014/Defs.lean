module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor S. Sergeev, "Upper bounds for the
   monotone rank of the unique disjointness matrix", arXiv:2607.27014,
   https://arxiv.org/abs/2607.27014. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointness
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import CslibFrontier.Computability.Communication.Nondeterministic.Functions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Section 1 Properties for Unique Disjointness Monotone Ranks

This module sets up the Section 1 definitions and background properties from Igor S. Sergeev,
"Upper bounds for the monotone rank of the unique disjointness matrix" (`arXiv:2607.27014`,
`udisj2.tex` and `udisj2_eng.tex`), built directly on the canonical carriers of `CslibFrontier`
and `Mathlib`.

## Main definitions

* `Papers.arxiv_2607_27014.uniqueDisjointnessRel`: the unique disjointness partial Boolean
  matrix `U_n` on subsets of `α` (`udisj2.tex:41-45`).
* `Papers.arxiv_2607_27014.orRank`: the covering / `OR`-rank `rk_∨` over `(𝔹, ∨, ∧)`
  (`udisj2.tex:64-72`).
* `Papers.arxiv_2607_27014.nonnegRealRank`: the nonnegative real rank `rk_{ℝ+}` over
  `(ℝ_+, +, ·)` (`udisj2.tex:66-75`).
* `Papers.arxiv_2607_27014.sumRank`: the partition / `SUM`-rank `rk_+` over `(ℕ, +, ·)`
  (`udisj2.tex:68-77`).
* `Papers.arxiv_2607_27014.sierpinskiMatrix`,
  `Papers.arxiv_2607_27014.sylvesterComplementMatrix`: the two completions `S_n` and `H_n` of
  `U_n` discussed in Section 1 (`udisj2.tex:90-95`).
* `Papers.arxiv_2607_27014.binaryEntropyBits`: the base-2 binary entropy function
  `H(x) = -x log₂ x - (1 - x) log₂ (1 - x)` (`udisj2.tex:141-143`).

## Main results

* `Papers.arxiv_2607_27014.orRank_eq_iInf_booleanRank`,
  `Papers.arxiv_2607_27014.sumRank_eq_completionNonnegRank_nat`: exact semiring-rank
  characterizations of `rk_∨` and `rk_+`.
* `Papers.arxiv_2607_27014.orRank_le_nonnegRealRank`,
  `Papers.arxiv_2607_27014.nonnegRealRank_le_sumRank`: the monotone rank chain
  `rk_∨ A ≤ rk_{ℝ+} A ≤ rk_+ A` (`udisj2.tex:79-80`).
* `Papers.arxiv_2607_27014.orRank_sierpinskiMatrix`: `rk_∨ S_n = 2 ^ n` (`udisj2.tex:95`).
* `Papers.arxiv_2607_27014.orRank_sylvesterComplementMatrix_two_eq_three`,
  `Papers.arxiv_2607_27014.orRank_sylvesterComplementMatrix_le_sub_one`,
  `Papers.arxiv_2607_27014.two_pow_pred_lt_orRank_sylvesterComplementMatrix`,
  `Papers.arxiv_2607_27014.ecomplexity_sylvesterComplementMatrix_eq`: sharp analysis of `H_n`
  showing `rk_∨ H_n = 2 ^ n` holds for `n ≤ 1`, while `2 ^ (n - 1) < rk_∨ H_n ≤ 2 ^ n - 1` for
  all `n ≥ 2` (with `rk_∨ H_2 = 3`), yet `⌈log₂ (rk_∨ H_n)⌉ = n` for all `n`.
* `Papers.arxiv_2607_27014.three_div_two_pow_le_orRank_uniqueDisjointness`: Kaibel–Weltge
  lower bound `rk_∨ U_n ≥ (3 / 2) ^ n` (`udisj2.tex:99-101`).
-/

public section

namespace Papers.arxiv_2607_27014

open Cslib Cslib.Communication Cslib.Communication.Nondeterministic Finset

section UniqueDisjointness

/-- The **unique disjointness partial Boolean matrix** `U_n` on subsets of `α`
(`udisj2.tex:41-45`, `udisj2_eng.tex:41-44`): `1` when `a ∩ b = ∅`, `0` when `|a ∩ b| = 1`, and
don't-care `*` when `|a ∩ b| > 1`. Recalls
`Cslib.Communication.Nondeterministic.uniqueDisjointnessRel`. -/
public abbrev uniqueDisjointnessRel (α : Type*) [DecidableEq α] (a b : Finset α) (z : Bool) :
    Prop :=
  Cslib.Communication.Nondeterministic.uniqueDisjointnessRel α a b z

variable {α : Type*} [DecidableEq α]

/-- Entry `(a, b)` of `U_n` is required to be `1` (`true` is the unique acceptable value) iff
`a` and `b` are disjoint. -/
theorem uniqueDisjointnessRel_one_iff (a b : Finset α) :
    ¬ uniqueDisjointnessRel α a b false ↔ Disjoint a b := by
  simp [uniqueDisjointnessRel, Cslib.Communication.Nondeterministic.uniqueDisjointnessRel]

/-- Entry `(a, b)` of `U_n` is required to be `0` (`false` is the unique acceptable value) iff
`|a ∩ b| = 1`. -/
theorem uniqueDisjointnessRel_zero_iff (a b : Finset α) :
    ¬ uniqueDisjointnessRel α a b true ↔ (a ∩ b).card = 1 := by
  simp [uniqueDisjointnessRel, Cslib.Communication.Nondeterministic.uniqueDisjointnessRel]

/-- Entry `(a, b)` of `U_n` is a don't-care `*` (both `true` and `false` are acceptable) iff
`|a ∩ b| > 1`. -/
theorem uniqueDisjointnessRel_star_iff (a b : Finset α) :
    (uniqueDisjointnessRel α a b true ∧ uniqueDisjointnessRel α a b false) ↔ 1 < (a ∩ b).card := by
  simp only [uniqueDisjointnessRel, Cslib.Communication.Nondeterministic.uniqueDisjointnessRel,
    ↓reduceIte, Bool.false_eq_true, Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

end UniqueDisjointness

section MonotoneRanks

variable {X Y : Type*}

/-- A matrix `M : Matrix X Y S` is a **completion** of the partial Boolean relation `R` (with `1`
represented by `true` and `0` by `false`) if `M x y = 1` whenever `1` is required (`¬ R x y false`)
and `M x y = 0` whenever `0` is required (`¬ R x y true`) (`udisj2.tex:60-77`). -/
def IsMatrixCompletion (S : Type*) [Zero S] [One S] (R : X → Y → Bool → Prop)
    (M : Matrix X Y S) : Prop :=
  (∀ x y, ¬ R x y false → M x y = (1 : S)) ∧ (∀ x y, ¬ R x y true → M x y = (0 : S))

/-- A Boolean matrix `M : Matrix X Y Bool` has a **Boolean rank-`r` factorization** over the
Boolean semiring `(𝔹, ∨, ∧)` if `M` is the disjunction of `r` rank-1 Boolean rectangles
(`udisj2.tex:60-65`). -/
def HasBooleanFactorization (M : Matrix X Y Bool) (r : ℕ) : Prop :=
  ∃ (T : X → Fin r → Bool) (U : Fin r → Y → Bool),
    ∀ x y, M x y = true ↔ ∃ i : Fin r, T x i = true ∧ U i y = true

/-- The **Boolean semiring rank** (`OR`-rank) of a total Boolean matrix `M : Matrix X Y Bool`:
the minimum `r` for which `M` decomposes as a disjunction of `r` combinatorial rectangles. -/
noncomputable def booleanRank (M : Matrix X Y Bool) : ℕ∞ :=
  ⨅ r : {r : ℕ // HasBooleanFactorization M r}, (r.1 : ℕ∞)

/-- The **covering / `OR`-rank** `rk_∨ R` of a partial Boolean matrix `R` (`udisj2.tex:71-72`),
defined via `Cslib.Communication.Nondeterministic.coverNumber`. -/
noncomputable abbrev orRank (R : X → Y → Bool → Prop) : ℕ∞ :=
  coverNumber true R Set.univ Set.univ

/-- The **covering / `OR`-rank** of a total Boolean matrix `f : X → Y → Bool`. -/
noncomputable abbrev orRankFun (f : X → Y → Bool) : ℕ∞ :=
  coverNumberFun true f Set.univ Set.univ

/-- The **ordered-semiring completion rank** of a partial Boolean relation `R` over `(S, +, ·)`:
the minimum `Matrix.nonnegRank` over all `S`-valued completions of `R`. -/
noncomputable def completionNonnegRank (S : Type*) [Semiring S] [PartialOrder S]
    (R : X → Y → Bool → Prop) : ℕ∞ :=
  ⨅ (M : Matrix X Y S) (_ : IsMatrixCompletion S R M), M.nonnegRank

/-- The **nonnegative real rank** `rk_{ℝ+} R` of a partial Boolean matrix `R` (`udisj2.tex:74-75`),
defined as the minimum nonnegative rank over all real completions of `R`. -/
noncomputable abbrev nonnegRealRank (R : X → Y → Bool → Prop) : ℕ∞ :=
  completionNonnegRank ℝ R

/-- The **partition / `SUM`-rank** `rk_+ R` of a partial Boolean matrix `R` (`udisj2.tex:76-77`),
defined via `Cslib.Communication.Nondeterministic.partitionCoverNumber`. -/
noncomputable abbrev sumRank (R : X → Y → Bool → Prop) : ℕ∞ :=
  partitionCoverNumber true R Set.univ Set.univ

/-- Exact equivalence between `orRank R` (rectangle covering number) and the minimum Boolean
semiring rank over all Boolean completions of `R` (`udisj2.tex:60-72`). -/
theorem orRank_eq_iInf_booleanRank (R : X → Y → Bool → Prop) :
    orRank R = ⨅ (M : Matrix X Y Bool) (_ : IsMatrixCompletion Bool R M), booleanRank M := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf fun M => le_iInf fun ⟨h1, h0⟩ => ?_
    refine le_iInf fun ⟨r, T, U, hTU⟩ => ?_
    refine coverNumber_le_iff.2 ⟨fun i => ({x | T x i = true}, {y | U i y = true}), ?_, ?_⟩
    · intro i x _ hx y _ hy
      by_contra hRz
      have hM0 : M x y = false := h0 x y hRz
      have hM1 : M x y = true := (hTU x y).2 ⟨i, hx, hy⟩
      exact Bool.false_ne_true (hM0.symm.trans hM1)
    · intro x _ y _ hRnz
      exact (hTU x y).1 (h1 x y hRnz)
  · refine le_coverNumber_iff.2 fun r C hC => ?_
    let T : X → Fin r → Bool := fun x i => decide (x ∈ (C i).1)
    let U : Fin r → Y → Bool := fun i y => decide (y ∈ (C i).2)
    let M : Matrix X Y Bool := fun x y => decide (∃ i : Fin r, T x i = true ∧ U i y = true)
    have hM1 : ∀ x y, ¬ R x y false → M x y = true := fun x y hRnz => by
      obtain ⟨i, hx, hy⟩ := hC.2 x (Set.mem_univ _) y (Set.mem_univ _) hRnz
      exact decide_eq_true ⟨i, decide_eq_true hx, decide_eq_true hy⟩
    have hM0 : ∀ x y, ¬ R x y true → M x y = false := fun x y hRz => by
      refine decide_eq_false fun ⟨i, hx, hy⟩ => ?_
      exact hRz (hC.1 i x (Set.mem_univ _) (of_decide_eq_true hx) y (Set.mem_univ _)
        (of_decide_eq_true hy))
    have hcomp : IsMatrixCompletion Bool R M := ⟨hM1, hM0⟩
    have hfac : HasBooleanFactorization M r :=
      ⟨T, U, fun x y => by simp only [M, decide_eq_true_eq]⟩
    exact iInf_le_of_le M (iInf_le_of_le hcomp
      (iInf_le (fun s : {s : ℕ // HasBooleanFactorization M s} => (s.1 : ℕ∞)) ⟨r, hfac⟩))

/-- Exact equivalence between `sumRank R` (partition cover number) and the minimum `(ℕ, +, ·)`
semiring rank over all `ℕ`-valued completions of `R` (`udisj2.tex:76-77`), recalling
`Cslib.Communication.Nondeterministic.partitionCoverNumber_eq_iInf_nonnegRank_nat`. -/
theorem sumRank_eq_completionNonnegRank_nat (R : X → Y → Bool → Prop) :
    sumRank R = completionNonnegRank ℕ R :=
  partitionCoverNumber_eq_iInf_nonnegRank_nat true R

/-- **Monotone rank lower inequality** `rk_∨ R ≤ rk_{ℝ+} R` (`udisj2.tex:79-80`). -/
theorem orRank_le_nonnegRealRank (R : X → Y → Bool → Prop) :
    orRank R ≤ nonnegRealRank R := by
  refine le_iInf fun M => le_iInf fun ⟨h1, h0⟩ => ?_
  refine Matrix.le_nonnegRank_iff.2 fun r ⟨T, U, hT, hU, hTU⟩ => ?_
  refine coverNumber_le_iff.2 ⟨fun i => ({x | T x i ≠ 0}, {y | U i y ≠ 0}), ?_, ?_⟩
  · intro i x _ hx y _ hy
    by_contra hRz
    have hM0 : M x y = 0 := h0 x y hRz
    have hMne : M x y ≠ 0 := by
      rw [← hTU]
      exact (Matrix.mul_apply_ne_zero_iff_of_nonneg hT hU x y).2 ⟨i, hx, hy⟩
    exact hMne hM0
  · intro x _ y _ hRnz
    have hM1 : M x y = 1 := h1 x y hRnz
    rw [← hTU] at hM1
    exact (Matrix.mul_apply_ne_zero_iff_of_nonneg hT hU x y).1 (by rw [hM1]; exact one_ne_zero)

/-- **Monotone rank upper inequality** `rk_{ℝ+} R ≤ rk_+ R` (`udisj2.tex:79-80`). -/
theorem nonnegRealRank_le_sumRank (R : X → Y → Bool → Prop) :
    nonnegRealRank R ≤ sumRank R := by
  rw [sumRank_eq_completionNonnegRank_nat]
  refine le_iInf fun M => le_iInf fun ⟨h1, h0⟩ => ?_
  refine Matrix.le_nonnegRank_iff.2 fun r ⟨T, U, _, _, hTU⟩ => ?_
  let M' : Matrix X Y ℝ := M.map (Nat.cast : ℕ → ℝ)
  let T' : Matrix X (Fin r) ℝ := T.map (Nat.cast : ℕ → ℝ)
  let U' : Matrix (Fin r) Y ℝ := U.map (Nat.cast : ℕ → ℝ)
  have hcomp : IsMatrixCompletion ℝ R M' :=
    ⟨fun x y h => by simp [M', h1 x y h], fun x y h => by simp [M', h0 x y h]⟩
  have hfac : M'.HasNonnegFactorization (Fin r) := by
    refine ⟨T', U', fun _ _ => Nat.cast_nonneg _, fun _ _ => Nat.cast_nonneg _, ?_⟩
    ext x y
    simp only [M', T', U', Matrix.mul_apply, Matrix.map_apply, ← hTU]
    push_cast
    rfl
  exact iInf_le_of_le M' (iInf_le_of_le hcomp
    (hfac.nonnegRank_le.trans_eq (by rw [Fintype.card_fin])))

/-- **Combined monotone rank chain** `rk_∨ R ≤ rk_+ R` (`udisj2.tex:79-80`). -/
theorem orRank_le_sumRank (R : X → Y → Bool → Prop) :
    orRank R ≤ sumRank R :=
  (orRank_le_nonnegRealRank R).trans (nonnegRealRank_le_sumRank R)

/-- Nondeterministic communication complexity of `R` equals `⌈log₂ (rk_∨ R)⌉` when `rk_∨ R` is
finite (`udisj2.tex:82-84`), recalling
`Cslib.Communication.Nondeterministic.ecomplexity_eq_clog_coverNumber`. -/
theorem ecomplexity_eq_clog_orRank {R : X → Y → Bool → Prop} {r : ℕ} (h : orRank R = r) :
    ecomplexity true R Set.univ Set.univ = Nat.clog 2 r :=
  ecomplexity_eq_clog_coverNumber h

end MonotoneRanks

section Completions

/-- The **Sierpiński (disjointness) matrix** `S_n[a, b] = (a ∩ b = ∅)` on subsets of `Fin n`
(`udisj2.tex:90-92`, footnote 1). -/
def sierpinskiMatrix (n : ℕ) (a b : Finset (Fin n)) : Bool :=
  decide (Disjoint (a : Finset (Fin n)) b)

/-- The **complement of the Boolean Sylvester matrix** `H_n[a, b] = (|a ∩ b| + 1) mod 2` on
subsets of `Fin n` (`udisj2.tex:92-94`, footnote 2). -/
def sylvesterComplementMatrix (n : ℕ) (a b : Finset (Fin n)) : Bool :=
  decide ((((a : Finset (Fin n)) ∩ b).card + 1) % 2 = 1)

/-- The Sierpiński matrix `S_n` is a completion of `U_n` (`udisj2.tex:90-92`). -/
theorem sierpinskiMatrix_isCompletion (n : ℕ) :
    IsMatrixCompletion Bool (uniqueDisjointnessRel (Fin n)) (sierpinskiMatrix n) := by
  refine ⟨fun a b h => ?_, fun a b h => ?_⟩
  · rw [uniqueDisjointnessRel_one_iff] at h
    exact decide_eq_true h
  · rw [uniqueDisjointnessRel_zero_iff] at h
    refine decide_eq_false fun hd => ?_
    rw [Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.card_empty] at h
    omega

/-- The complement of the Boolean Sylvester matrix `H_n` is a completion of `U_n`
(`udisj2.tex:92-94`). -/
theorem sylvesterComplementMatrix_isCompletion (n : ℕ) :
    IsMatrixCompletion Bool (uniqueDisjointnessRel (Fin n)) (sylvesterComplementMatrix n) := by
  refine ⟨fun a b h => ?_, fun a b h => ?_⟩
  · rw [uniqueDisjointnessRel_one_iff] at h
    change sylvesterComplementMatrix n a b = true
    simp [sylvesterComplementMatrix, Finset.disjoint_iff_inter_eq_empty.1 h]
  · rw [uniqueDisjointnessRel_zero_iff] at h
    change sylvesterComplementMatrix n a b = false
    simp [sylvesterComplementMatrix, h]

/-- Characteristic-vector equivalence between `Finset (Fin n)` and `BitString n`. -/
private def finsetToBitString (n : ℕ) : Finset (Fin n) ≃ BitString n where
  toFun a i := decide (i ∈ a)
  invFun x := Finset.univ.filter fun i => x i = true
  left_inv a := by ext i; simp
  right_inv x := by funext i; simp

private theorem disjointness_finsetToBitString (n : ℕ) (a b : Finset (Fin n)) :
    disjointness (finsetToBitString n a) (finsetToBitString n b) = sierpinskiMatrix n a b := by
  simp only [disjointness, sierpinskiMatrix, finsetToBitString, Equiv.coe_fn_mk,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Finset.disjoint_left, decide_eq_decide]
  exact ⟨fun h x hxa hxb => (h x).elim (fun h1 => h1 hxa) (fun h2 => h2 hxb),
    fun h x => if hx : x ∈ a then Or.inr (h hx) else Or.inl hx⟩

private theorem sum_bool_eq_odd {ι : Type*} (s : Finset ι) :
    (∑ _i ∈ s, (true : Bool)) = decide (s.card % 2 = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert _x s hx ih =>
    rw [Finset.sum_insert hx, ih, Finset.card_insert_of_notMem hx]
    change (true ^^ decide (s.card % 2 = 1)) = decide ((s.card + 1) % 2 = 1)
    rcases Nat.mod_two_eq_zero_or_one s.card with h | h <;> simp [h, Nat.add_mod]

private theorem dotProduct_finsetToBitString (n : ℕ) (a b : Finset (Fin n)) :
    (!(finsetToBitString n a ⬝ᵥ finsetToBitString n b)) = sylvesterComplementMatrix n a b := by
  have hdot : finsetToBitString n a ⬝ᵥ finsetToBitString n b = decide ((a ∩ b).card % 2 = 1) := by
    rw [dotProduct, ← sum_bool_eq_odd (a ∩ b)]
    have hsplit : ∑ i : Fin n, finsetToBitString n a i * finsetToBitString n b i =
        ∑ _i ∈ a ∩ b, (true : Bool) := by
      rw [← Finset.sum_subset (Finset.subset_univ (a ∩ b))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_inter] at hi
        change (decide (i ∈ a) && decide (i ∈ b)) = true
        simp [hi.1, hi.2]
      · intro i _ hi
        rw [Finset.mem_inter] at hi
        change (decide (i ∈ a) && decide (i ∈ b)) = false
        by_cases ha : i ∈ a
        · have hb : i ∉ b := fun hb => hi ⟨ha, hb⟩
          simp [ha, hb]
        · simp [ha]
    exact hsplit
  rw [hdot, sylvesterComplementMatrix]
  rcases Nat.mod_two_eq_zero_or_one (a ∩ b).card with h | h <;> simp [h, Nat.add_mod]

private theorem coverNumberFun_congr_equiv {X X' Y Y' : Type*} (eX : X ≃ X') (eY : Y ≃ Y')
    (z : Bool) (f : X' → Y' → Bool) :
    coverNumberFun z (fun x y => f (eX x) (eY y)) Set.univ Set.univ =
      coverNumberFun z f Set.univ Set.univ := by
  refine le_antisymm ?_ ?_
  · refine le_coverNumberFun_iff.2 fun _r C hC => ?_
    rw [isCover_fun_iff] at hC
    refine coverNumberFun_le_iff.2 ⟨fun i => (eX ⁻¹' (C i).1, eY ⁻¹' (C i).2),
      isCover_fun_iff.2 ⟨fun i _x _ hx _y _ hy =>
        hC.1 i _ (Set.mem_univ _) hx _ (Set.mem_univ _) hy,
        fun _x _ _y _ hxy => hC.2 _ (Set.mem_univ _) _ (Set.mem_univ _) hxy⟩⟩
  · refine le_coverNumberFun_iff.2 fun _r C hC => ?_
    rw [isCover_fun_iff] at hC
    refine coverNumberFun_le_iff.2 ⟨fun i => (eX.symm ⁻¹' (C i).1, eY.symm ⁻¹' (C i).2),
      isCover_fun_iff.2 ⟨fun i _x _ hx _y _ hy => ?_, fun _x _ _y _ hxy => ?_⟩⟩
    · simpa only [Equiv.apply_symm_apply] using
        hC.1 i _ (Set.mem_univ _) hx _ (Set.mem_univ _) hy
    · exact hC.2 _ (Set.mem_univ _) _ (Set.mem_univ _) (by simpa only [Equiv.apply_symm_apply])

/-- **The Sierpiński (disjointness) matrix has full `OR`-rank**: `rk_∨ S_n = 2 ^ n`
(`udisj2.tex:95`, `udisj2_eng.tex:82`). -/
theorem orRank_sierpinskiMatrix (n : ℕ) :
    orRankFun (sierpinskiMatrix n) = (2 ^ n : ℕ) := by
  have hfun : (fun a b => disjointness (finsetToBitString n a) (finsetToBitString n b)) =
      sierpinskiMatrix n := by
    funext a b
    exact disjointness_finsetToBitString n a b
  have heq : orRankFun (sierpinskiMatrix n) =
      coverNumberFun true (disjointness : BitString n → BitString n → Bool) Set.univ Set.univ := by
    rw [orRankFun, ← hfun]
    exact coverNumberFun_congr_equiv (finsetToBitString n) (finsetToBitString n) true
      (disjointness : BitString n → BitString n → Bool)
  rw [heq]
  refine le_antisymm ?_ ?_
  · have hcomp := ecomplexityFun_disjointness n
    have hle : ecomplexityFun true (disjointness : BitString n → BitString n → Bool)
        Set.univ Set.univ ≤ n := hcomp.le
    exact (ecomplexity_le_iff_coverNumber_le.1 hle)
  · have hfool := card_le_coverNumberFun_of_isFoolingSet
      (isFoolingSet_disjointness (Finset.univ : Finset (BitString n)))
      (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_univ, BitString.card] at hfool
    exact hfool

/-- For `n ≥ 1`, `rk_∨ H_n > 2 ^ (n - 1)` (the lower bound from Lindsey's lemma via
`Cslib.Communication.Nondeterministic.le_ecomplexityFun_false_dotProduct`). -/
theorem two_pow_pred_lt_orRank_sylvesterComplementMatrix {n : ℕ} (hn : 1 ≤ n) :
    ((2 ^ (n - 1) : ℕ) : ℕ∞) < orRankFun (sylvesterComplementMatrix n) := by
  have heq : orRankFun (sylvesterComplementMatrix n) =
      coverNumberFun false (fun x y : BitString n => x ⬝ᵥ y) Set.univ Set.univ := by
    have hfun : (fun a b => !(finsetToBitString n a ⬝ᵥ finsetToBitString n b)) =
        sylvesterComplementMatrix n := by
      funext a b
      exact dotProduct_finsetToBitString n a b
    have h1 : orRankFun (sylvesterComplementMatrix n) =
        coverNumberFun true (fun x y : BitString n => !(x ⬝ᵥ y)) Set.univ Set.univ := by
      rw [orRankFun, ← hfun]
      exact coverNumberFun_congr_equiv (finsetToBitString n) (finsetToBitString n) true
        (fun x y : BitString n => !(x ⬝ᵥ y))
    rw [h1]
    have h2 : ∀ r : ℕ,
        coverNumberFun true (fun x y : BitString n => !(x ⬝ᵥ y)) Set.univ Set.univ ≤ r ↔
          coverNumberFun false (fun x y : BitString n => x ⬝ᵥ y) Set.univ Set.univ ≤ r := by
      intro r
      simp only [coverNumberFun_le_iff, isCover_fun_iff, Bool.not_eq_true']
    refine le_antisymm ?_ ?_
    · refine le_coverNumberFun_iff.2 fun r C hC =>
        (h2 r).2 (coverNumberFun_le_iff.2 ⟨C, hC⟩)
    · refine le_coverNumberFun_iff.2 fun r C hC =>
        (h2 r).1 (coverNumberFun_le_iff.2 ⟨C, hC⟩)
  rw [heq]
  by_contra hle
  push Not at hle
  have hcomp : ecomplexityFun false (fun x y : BitString n => x ⬝ᵥ y) Set.univ Set.univ ≤
      (n - 1 : ℕ) := ecomplexity_le_iff_coverNumber_le.2 hle
  have hlow := le_ecomplexityFun_false_dotProduct (v := n)
  have hle' : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := hlow.trans hcomp
  have : n ≤ n - 1 := by exact_mod_cast hle'
  omega

/-- For `n = 0`, `rk_∨ H_0 = 1 = 2 ^ 0`. -/
theorem orRank_sylvesterComplementMatrix_zero :
    orRankFun (sylvesterComplementMatrix 0) = (1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · refine coverNumberFun_le_iff.2 ⟨fun _ => (Set.univ, Set.univ), isCover_fun_iff.2
      ⟨fun _ a _ _ b _ _ => by
        rw [sylvesterComplementMatrix, Finset.eq_empty_of_isEmpty (a ∩ b)]
        rfl,
       fun _a _ _b _ _ => ⟨0, Set.mem_univ _, Set.mem_univ _⟩⟩⟩
  · refine le_coverNumberFun_iff.2 fun _r _C hC => ?_
    rw [isCover_fun_iff] at hC
    obtain ⟨i, -, -⟩ := hC.2 ∅ (Set.mem_univ _) ∅ (Set.mem_univ _)
      (by simp [sylvesterComplementMatrix])
    exact_mod_cast (Nat.zero_lt_of_lt i.2)

/-- For `n = 1`, `rk_∨ H_1 = 2 = 2 ^ 1`. -/
theorem orRank_sylvesterComplementMatrix_one :
    orRankFun (sylvesterComplementMatrix 1) = (2 : ℕ) := by
  refine le_antisymm ?_ ?_
  · refine coverNumberFun_le_iff.2
      ⟨fun i => if i.1 = 0 then ({∅}, Set.univ) else (Set.univ, {∅}),
       isCover_fun_iff.2 ⟨?_, ?_⟩⟩
    · intro i a _ ha b _ hb
      fin_cases i
      · change a ∈ ({∅} : Set (Finset (Fin 1))) at ha
        rw [Set.mem_singleton_iff] at ha
        subst ha
        simp [sylvesterComplementMatrix]
      · change b ∈ ({∅} : Set (Finset (Fin 1))) at hb
        rw [Set.mem_singleton_iff] at hb
        subst hb
        simp [sylvesterComplementMatrix]
    · intro a _ b _ hab
      by_cases ha : a = ∅
      · exact ⟨0, by simp [ha], Set.mem_univ _⟩
      · have ha1 : a = Finset.univ := by
          ext x
          have hx0 : x = 0 := Fin.eq_zero x
          subst hx0
          simp only [Finset.mem_univ, iff_true]
          by_contra h0
          apply ha
          ext y
          rw [Fin.eq_zero y]
          simp [h0]
        by_cases hb : b = ∅
        · exact ⟨1, Set.mem_univ _, by simp [hb]⟩
        · exfalso
          have hb1 : b = Finset.univ := by
            ext x
            have hx0 : x = 0 := Fin.eq_zero x
            subst hx0
            simp only [Finset.mem_univ, iff_true]
            by_contra h0
            apply hb
            ext y
            rw [Fin.eq_zero y]
            simp [h0]
          subst ha1 hb1
          simp [sylvesterComplementMatrix] at hab
  · have hlt := two_pow_pred_lt_orRank_sylvesterComplementMatrix (n := 1) le_rfl
    refine le_coverNumberFun_iff.2 fun r C hC => ?_
    have hr : orRankFun (sylvesterComplementMatrix 1) ≤ (r : ℕ∞) :=
      coverNumberFun_le_iff.2 ⟨C, hC⟩
    have h1lt0 : ((1 : ℕ) : ℕ∞) < orRankFun (sylvesterComplementMatrix 1) := by simpa using hlt
    have h1lt : ((1 : ℕ) : ℕ∞) < (r : ℕ∞) := h1lt0.trans_le hr
    have h1lt' : 1 < r := by exact_mod_cast h1lt
    exact_mod_cast (by omega : 2 ≤ r)

/-- **Disproof of `rk_∨ H_n = 2 ^ n` for `n ≥ 2`** (`udisj2.tex:94-95`, `udisj2_eng.tex:82`):
for every `n ≥ 2`, the `2 ^ n - 1` rectangles `{∅, a} × {b | |a ∩ b| even}` (for `a ≠ ∅`) cover
all `1`-entries of `H_n`, so `rk_∨ H_n ≤ 2 ^ n - 1 < 2 ^ n`. -/
theorem orRank_sylvesterComplementMatrix_le_sub_one {n : ℕ} (hn : 2 ≤ n) :
    orRankFun (sylvesterComplementMatrix n) ≤ ((2 ^ n - 1 : ℕ) : ℕ∞) := by
  let κ := {a : Finset (Fin n) // a ≠ ∅}
  let C : κ → Set (Finset (Fin n)) × Set (Finset (Fin n)) :=
    fun a => ({∅, a.1}, {b | sylvesterComplementMatrix n a.1 b = true})
  have hcov : IsCover true (fun a b z => sylvesterComplementMatrix n a b = z)
      Set.univ Set.univ C := by
    rw [isCover_fun_iff]
    refine ⟨fun _a _x _ hx _y _ hy => ?_, fun x _ y _ hxy => ?_⟩
    · rcases hx with rfl | rfl
      · simp [sylvesterComplementMatrix]
      · exact hy
    · by_cases hx : x = ∅
      · subst hx
        by_cases hy : y = Finset.univ
        · subst hy
          let i₀ : Fin n := ⟨0, by omega⟩
          let i₁ : Fin n := ⟨1, by omega⟩
          have hi : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
          refine ⟨⟨{i₀, i₁}, Finset.insert_ne_empty _ _⟩, Or.inl rfl, ?_⟩
          change sylvesterComplementMatrix n {i₀, i₁} Finset.univ = true
          simp [sylvesterComplementMatrix, Finset.card_pair hi]
        · obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ y := by
            by_contra hall
            push Not at hall
            exact hy (Finset.eq_univ_iff_forall.2 hall)
          refine ⟨⟨{j}, Finset.singleton_ne_empty j⟩, Or.inl rfl, ?_⟩
          have hinter : ({j} : Finset (Fin n)) ∩ y = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton_left.2 hj)
          change sylvesterComplementMatrix n {j} y = true
          simp [sylvesterComplementMatrix, hinter]
      · exact ⟨⟨x, hx⟩, Or.inr rfl, hxy⟩
  have hcard : Fintype.card κ = 2 ^ n - 1 := by
    have hsum : Fintype.card κ + 1 = Fintype.card (Finset (Fin n)) := by
      have h1 : Fintype.card κ = (Finset.univ.filter fun a : Finset (Fin n) => a ≠ ∅).card := by
        rw [Fintype.card_subtype]
      rw [h1]
      have h2 := Finset.card_filter_add_card_filter_not (s :=
        (Finset.univ : Finset (Finset (Fin n))))
        (p := fun a => a ≠ ∅)
      simpa only [ne_eq, not_not, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
        Finset.card_singleton, Finset.card_univ] using h2
    rw [Fintype.card_finset, Fintype.card_fin] at hsum
    omega
  exact hcov.coverNumberFun_le.trans_eq (by rw [hcard])

/-- Concrete counterexample to `rk_∨ H_n = 2 ^ n` at `n = 2`: `rk_∨ H_2 = 3 ≠ 4`. -/
theorem orRank_sylvesterComplementMatrix_two_eq_three :
    orRankFun (sylvesterComplementMatrix 2) = (3 : ℕ) := by
  refine le_antisymm ?_ ?_
  · simpa using orRank_sylvesterComplementMatrix_le_sub_one (n := 2) le_rfl
  · have hlt := two_pow_pred_lt_orRank_sylvesterComplementMatrix (n := 2) (by omega)
    refine le_coverNumberFun_iff.2 fun r C hC => ?_
    have hr : orRankFun (sylvesterComplementMatrix 2) ≤ (r : ℕ∞) :=
      coverNumberFun_le_iff.2 ⟨C, hC⟩
    have h2lt0 : ((2 : ℕ) : ℕ∞) < orRankFun (sylvesterComplementMatrix 2) := by simpa using hlt
    have h2lt : ((2 : ℕ) : ℕ∞) < (r : ℕ∞) := h2lt0.trans_le hr
    have h2lt' : 2 < r := by exact_mod_cast h2lt
    exact_mod_cast (by omega : 3 ≤ r)

/-- **Sharp repair for `H_n`**: while `rk_∨ H_n < 2 ^ n` for all `n ≥ 2`, the nondeterministic
communication complexity of `H_n` is full, `⌈log₂ (rk_∨ H_n)⌉ = n`, for every `n : ℕ`. -/
theorem ecomplexity_sylvesterComplementMatrix_eq (n : ℕ) :
    ecomplexityFun true (sylvesterComplementMatrix n) Set.univ Set.univ = n := by
  rw [ecomplexityFun]
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 := orRank_sylvesterComplementMatrix_zero
    have hc0 : Nat.clog 2 1 = 0 := by decide
    simpa only [hc0] using ecomplexity_eq_clog_coverNumber h0
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hlow := two_pow_pred_lt_orRank_sylvesterComplementMatrix hn1
    have hup : orRankFun (sylvesterComplementMatrix n) ≤ (2 ^ n : ℕ) := by
      rcases eq_or_ne n 1 with rfl | hn2
      · rw [orRank_sylvesterComplementMatrix_one]; norm_num
      · exact (orRank_sylvesterComplementMatrix_le_sub_one (by omega)).trans
          (by exact_mod_cast Nat.sub_le (2 ^ n) 1)
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hup)
    rw [ecomplexity_eq_clog_coverNumber hr.symm]
    have hlow' : 2 ^ (n - 1) < r := by
      rw [← hr] at hlow
      exact_mod_cast hlow
    have hup' : r ≤ 2 ^ n := by
      rw [← hr] at hup
      exact_mod_cast hup
    have hclog : Nat.clog 2 r = n := by
      refine le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).2 hup') ?_
      by_contra hlt
      push Not at hlt
      have hle : Nat.clog 2 r ≤ n - 1 := by omega
      have := (Nat.clog_le_iff_le_pow one_lt_two).1 hle
      omega
    exact_mod_cast hclog

end Completions

section KaibelWeltge

/-- The weight (number of `1`-entries) of `U_n` is `3 ^ n` (`udisj2.tex:101`), recalling
`Cslib.Communication.Nondeterministic.card_disjointPairs`. -/
theorem weight_uniqueDisjointness_eq_three_pow (n : ℕ) :
    (disjointPairs (Finset.univ : Finset (Fin n))).card = 3 ^ n := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    card_disjointPairs (Finset.univ : Finset (Fin n))

/-- Every rectangle in `U_n` has weight at most `2 ^ n` (`udisj2.tex:99-100`), recalling
`Cslib.Communication.Nondeterministic.card_le_two_pow_of_isValidDisjointSet`. -/
theorem rectangle_weight_uniqueDisjointness_le_two_pow {n : ℕ}
    {R : Finset (Finset (Fin n) × Finset (Fin n))}
    (hR : IsValidDisjointSet (Finset.univ : Finset (Fin n)) R) :
    R.card ≤ 2 ^ n := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    card_le_two_pow_of_isValidDisjointSet hR

/-- **Kaibel–Weltge lower bound** (`udisj2.tex:99-101`): `rk_∨ U_n ≥ (3 / 2) ^ n`, recalling
`Cslib.Communication.Nondeterministic.three_div_two_pow_le_of_coverNumber_uniqueDisjointnessRel_le`.
-/
theorem three_div_two_pow_le_orRank_uniqueDisjointness {n r : ℕ}
    (hr : orRank (uniqueDisjointnessRel (Fin n)) ≤ r) :
    (3 / 2 : ℝ) ^ n ≤ r := by
  simpa only [Fintype.card_fin] using
    three_div_two_pow_le_of_coverNumber_uniqueDisjointnessRel_le (α := Fin n) (K := ℝ) hr

end KaibelWeltge

section Entropy

/-- The **base-2 binary entropy function** `H(x) = -x log₂ x - (1 - x) log₂ (1 - x)` on `[0, 1]`
with `H(0) = H(1) = 0` (`udisj2.tex:141-143`, `udisj2_eng.tex:125-126`). -/
noncomputable def binaryEntropyBits (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- `H(0) = 0` (`udisj2.tex:143`). -/
@[simp]
theorem binaryEntropyBits_zero : binaryEntropyBits 0 = 0 := by
  simp [binaryEntropyBits]

/-- `H(1) = 0` (`udisj2.tex:143`). -/
@[simp]
theorem binaryEntropyBits_one : binaryEntropyBits 1 = 0 := by
  simp [binaryEntropyBits]

/-- Explicit formula `H(x) = -x log₂ x - (1 - x) log₂ (1 - x)` matching `udisj2.tex:141`. -/
theorem binaryEntropyBits_eq (x : ℝ) :
    binaryEntropyBits x = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by
  rw [binaryEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
  ring

/-- `H(1 / 3) = log₂ 3 - 2 / 3` (`udisj2.tex:175`, `udisj2_eng.tex:156`). -/
theorem binaryEntropyBits_third : binaryEntropyBits (1 / 3) = Real.logb 2 3 - 2 / 3 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binaryEntropyBits_eq, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.logb, Real.logb,
    Real.logb, Real.log_div one_ne_zero (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  field_simp [hlog2]
  ring

/-- `2 ^ (n * H(x)) = exp (n * Real.binEntropy x)`. -/
theorem two_rpow_mul_binaryEntropyBits (n : ℕ) (x : ℝ) :
    (2 : ℝ) ^ ((n : ℝ) * binaryEntropyBits x) = Real.exp ((n : ℝ) * Real.binEntropy x) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binaryEntropyBits]
  congr 1
  field_simp [hlog2]

/-- `2 ^ (n * H(1 / 3)) = (3 / 4 ^ (1 / 3)) ^ n` (`udisj2.tex:174-175`). -/
theorem two_rpow_mul_binaryEntropyBits_third (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) * binaryEntropyBits (1 / 3)) =
      (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ n := by
  rw [binaryEntropyBits_third, mul_sub, mul_comm (n : ℝ) (Real.logb 2 3),
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_natCast]
  rw [div_pow, ← Real.rpow_natCast ((4 : ℝ) ^ (1 / 3 : ℝ)) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

end Entropy

end Papers.arxiv_2607_27014
