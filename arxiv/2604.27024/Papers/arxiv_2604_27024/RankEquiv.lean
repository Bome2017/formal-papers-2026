module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madina Bazarova, Faruk Alpay,
   "Finite-Horizon First-Order Rank Profiles of Regular Languages", arXiv:2604.27024,
   https://arxiv.org/abs/2604.27024. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.SecondOrder.WordMSO.Composition
public import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.FiniteLinearOrder
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Rank-`q` Equivalence, Characteristic Formulas, Composition, and Block Powers

This module formalizes Section 2.1 (rank types, characteristic formulas, composition congruence,
and long finite linear orders) and Section 6 (block-power and contexted-power equivalence) of
Madina Bazarova and Faruk Alpay, *Finite-Horizon First-Order Rank Profiles of Regular Languages*
(`arXiv:2604.27024`).

All declarations reuse the canonical word vocabulary `Cslib.Logic.WordMSO.wordLanguage`,
word structures `Cslib.Logic.WordMSO.wordStructure`, quantifier rank
`Cslib.Logic.FO.quantifierRank`, Hintikka formulas `Cslib.Logic.FO.hintikka`, and
Ehrenfeucht–Fraïssé game machinery from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2604_27024.foEquiv`: rank-`q` first-order indistinguishability `u ≡_q v`.
* `Papers.arxiv_2604_27024.rankCharSentence`: characteristic sentence `τ_{u, q}` of a word `u`
  at quantifier rank `q` (Fact 2.1, `fact:types`).
* `Papers.arxiv_2604_27024.foEquivCon`: rank-`q` equivalence as a congruence on `FreeMonoid α`
  (Lemma 2.2, `lem:composition`).
* `Papers.arxiv_2604_27024.wordPow`: `m`-fold concatenation `x ^ m` of a word `x`.

## Main results

* `Papers.arxiv_2604_27024.foEquiv_iff_wordDuplicatorWins`: equivalence of `u ≡_q v` with
  Duplicator winning the `q`-round Ehrenfeucht–Fraïssé game over finite alphabets.
* `Papers.arxiv_2604_27024.mem_language_rankCharSentence_iff` and
  `Papers.arxiv_2604_27024.quantifierRank_rankCharSentence_le`: Fact 2.1 (`fact:types`).
* `Papers.arxiv_2604_27024.foEquiv_append` and
  `Papers.arxiv_2604_27024.finite_foEquivCon_quotient`: Lemma 2.2 (`lem:composition`).
* `Papers.arxiv_2604_27024.linearOrder_realize_iff_of_two_pow_le`: Fact 2.3 (`fact:linearorders`).
* `Papers.arxiv_2604_27024.foEquiv_wordPow_of_two_pow_le`: Lemma 6.1 (`lem:block-power`).
* `Papers.arxiv_2604_27024.foEquiv_context_wordPow_of_two_pow_le`: Corollary 6.2
  (`cor:context-power`).
-/

public section

open FirstOrder Language Structure
open Cslib.Logic

namespace Papers.arxiv_2604_27024

universe u

section RankEquiv

variable {α : Type u}

/-- Two words `u` and `v` are rank-`q` first-order equivalent (`u ≡_q v`) if they satisfy the same
`FO[<]` sentences over `wordLanguage α` of quantifier rank at most `q`. -/
def foEquiv (q : ℕ) (u v : List α) : Prop :=
  ∀ φ : (WordMSO.wordLanguage α).Sentence,
    FO.quantifierRank φ ≤ q → (u ∈ WordMSO.WordFO.language φ ↔ v ∈ WordMSO.WordFO.language φ)

/-- Semantic characterization of `foEquiv`. -/
theorem foEquiv_iff {q : ℕ} {u v : List α} :
    foEquiv q u v ↔
      ∀ φ : (WordMSO.wordLanguage α).Sentence,
        FO.quantifierRank φ ≤ q →
          (u ∈ WordMSO.WordFO.language φ ↔ v ∈ WordMSO.WordFO.language φ) :=
  Iff.rfl

/-- Rank-`q` equivalent words agree on every sentence of quantifier rank at most `q`. -/
theorem foEquiv.mem_language_iff {q : ℕ} {u v : List α} (h : foEquiv q u v)
    {φ : (WordMSO.wordLanguage α).Sentence} (hφ : FO.quantifierRank φ ≤ q) :
    u ∈ WordMSO.WordFO.language φ ↔ v ∈ WordMSO.WordFO.language φ :=
  h φ hφ

/-- Reflexivity of `foEquiv`. -/
theorem foEquiv_refl (q : ℕ) (u : List α) : foEquiv q u u :=
  fun _ _ => Iff.rfl

/-- Symmetry of `foEquiv`. -/
theorem foEquiv_symm {q : ℕ} {u v : List α} (h : foEquiv q u v) : foEquiv q v u :=
  fun φ hφ => (h φ hφ).symm

/-- Transitivity of `foEquiv`. -/
theorem foEquiv_trans {q : ℕ} {u v w : List α} (h₁ : foEquiv q u v) (h₂ : foEquiv q v w) :
    foEquiv q u w :=
  fun φ hφ => (h₁ φ hφ).trans (h₂ φ hφ)

/-- Antitonicity of `foEquiv` in the quantifier rank bound. -/
theorem foEquiv_of_le {q₁ q₂ : ℕ} {u v : List α} (hle : q₁ ≤ q₂) (h : foEquiv q₂ u v) :
    foEquiv q₁ u v :=
  fun φ hφ => h φ (hφ.trans hle)

/-- Over a finite alphabet, `foEquiv q u v` is equivalent to Duplicator winning the `q`-round
Ehrenfeucht–Fraïssé game on `wordStructure u` and `wordStructure v`. -/
theorem foEquiv_iff_wordDuplicatorWins [Finite α] {q : ℕ} {u v : List α} :
    foEquiv q u v ↔ WordMSO.WordDuplicatorWins q u v Fin.elim0 Fin.elim0 := by
  rw [WordMSO.wordDuplicatorWins_iff,
    @FO.duplicatorWins_iff_forall_sentence (WordMSO.wordLanguage α)
      (Fin u.length) (Fin v.length) (WordMSO.wordStructure u) (WordMSO.wordStructure v) _ _]
  rfl

/-- Over a finite alphabet, `foEquiv q u v` is equivalent to equality of rank-`q` word types. -/
theorem foEquiv_iff_wordRankType_eq [Finite α] {q : ℕ} {u v : List α} :
    foEquiv q u v ↔ WordMSO.wordRankType q u Fin.elim0 = WordMSO.wordRankType q v Fin.elim0 := by
  rw [foEquiv_iff_wordDuplicatorWins, WordMSO.wordRankType_eq_iff]

/-- Over a finite alphabet, `foEquiv q` agrees with `Cslib.Logic.WordMSO.wordCon α q`. -/
theorem foEquiv_iff_wordCon [Finite α] {q : ℕ} {u v : List α} :
    foEquiv q u v ↔ WordMSO.wordCon α q (FreeMonoid.ofList u) (FreeMonoid.ofList v) := by
  rw [WordMSO.wordCon_iff, foEquiv_iff_wordDuplicatorWins]

/-- Rank-`q` characteristic sentence `τ_{u, q}` of a word `u` over a finite alphabet
(Fact 2.1, `fact:types`), defined as the Hintikka sentence of the rank-`q` type of `u`. -/
noncomputable def rankCharSentence [Finite α] (q : ℕ) (u : List α) :
    (WordMSO.wordLanguage α).Sentence :=
  FO.hintikka (WordMSO.wordRankType q u Fin.elim0)

/-- The characteristic sentence `τ_{u, q}` has quantifier rank at most `q`
(Fact 2.1, `fact:types`). -/
theorem quantifierRank_rankCharSentence_le [Finite α] (q : ℕ) (u : List α) :
    FO.quantifierRank (rankCharSentence q u) ≤ q :=
  FO.quantifierRank_hintikka_le _

/-- A word `v` satisfies `τ_{u, q}` if and only if `v ≡_q u` (Fact 2.1, `fact:types`). -/
theorem mem_language_rankCharSentence_iff [Finite α] (q : ℕ) (u v : List α) :
    v ∈ WordMSO.WordFO.language (rankCharSentence q u) ↔ foEquiv q v u := by
  have hreal : v ∈ WordMSO.WordFO.language (rankCharSentence q u) ↔
      WordMSO.wordRankType q v Fin.elim0 = WordMSO.wordRankType q u Fin.elim0 := by
    change @BoundedFormula.Realize (WordMSO.wordLanguage α) (Fin v.length)
      (WordMSO.wordStructure v) Empty 0 (FO.hintikka (WordMSO.wordRankType q u Fin.elim0))
      default default ↔ _
    rw [Subsingleton.elim (default : Fin 0 → Fin v.length) Fin.elim0,
      WordMSO.wordRankType_eq_rankType q v Fin.elim0]
    exact @FO.realize_hintikka (WordMSO.wordLanguage α) (Fin v.length)
      (WordMSO.wordStructure v) _ q 0 (WordMSO.wordRankType q u Fin.elim0) Fin.elim0
  exact hreal.trans foEquiv_iff_wordRankType_eq.symm

/-- Fact 2.1 (`fact:types`): existence of a rank-`q` characteristic sentence `τ_{u, q}` for every
word `u` over a finite alphabet, together with finiteness of the quotient of `foEquiv q`. -/
theorem exists_rankCharSentence [Finite α] (q : ℕ) (u : List α) :
    ∃ τ : (WordMSO.wordLanguage α).Sentence,
      FO.quantifierRank τ ≤ q ∧
        ∀ v : List α, v ∈ WordMSO.WordFO.language τ ↔ foEquiv q v u :=
  ⟨rankCharSentence q u, quantifierRank_rankCharSentence_le q u,
    mem_language_rankCharSentence_iff q u⟩

/-- Lemma 2.2 (`lem:composition`): rank-`q` equivalence is compatible with word concatenation. -/
theorem foEquiv_append [Finite α] {q : ℕ} {u u' v v' : List α}
    (hu : foEquiv q u u') (hv : foEquiv q v v') :
    foEquiv q (u ++ v) (u' ++ v') := by
  rw [foEquiv_iff_wordDuplicatorWins] at hu hv ⊢
  exact hu.append_elim0 hv

variable (α) in
/-- Lemma 2.2 (`lem:composition`): rank-`q` equivalence as a monoid congruence on `FreeMonoid α`. -/
def foEquivCon [Finite α] (q : ℕ) : Con (FreeMonoid α) where
  r u v := foEquiv q u.toList v.toList
  iseqv := ⟨fun u => foEquiv_refl q u.toList, fun h => foEquiv_symm h,
    fun h₁ h₂ => foEquiv_trans h₁ h₂⟩
  mul' h₁ h₂ := by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    exact foEquiv_append h₁ h₂

/-- The congruence `foEquivCon α q` coincides with `Cslib.Logic.WordMSO.wordCon α q`. -/
theorem foEquivCon_eq_wordCon [Finite α] (q : ℕ) :
    foEquivCon α q = WordMSO.wordCon α q := by
  ext u v
  exact foEquiv_iff_wordCon

/-- Equality in the quotient `T_q(Σ)` is rank-`q` equivalence. -/
theorem foEquivCon_mk'_eq_iff [Finite α] {q : ℕ} {u v : List α} :
    (foEquivCon α q).mk' (FreeMonoid.ofList u) = (foEquivCon α q).mk' (FreeMonoid.ofList v) ↔
      foEquiv q u v := by
  simp only [Con.coe_mk', Con.eq]
  rfl

/-- Lemma 2.2 (`lem:composition`): the quotient monoid `T_q(Σ) = Σ* / ≡_q` is finite. -/
instance finite_foEquivCon_quotient [Finite α] (q : ℕ) : Finite (foEquivCon α q).Quotient := by
  rw [foEquivCon_eq_wordCon]
  infer_instance

/-- Fact 2.3 (`fact:linearorders`): pure finite linear orders of sizes `m, m' ≥ 2 ^ q` satisfy the
same `Language.order` sentences of quantifier rank at most `q`. -/
theorem linearOrder_realize_iff_of_two_pow_le {q m m' : ℕ} (hm : 2 ^ q ≤ m) (hm' : 2 ^ q ≤ m')
    {φ : Language.order.Sentence} (hφ : FO.quantifierRank φ ≤ q) :
    (let := orderStructure (Fin m); Fin m ⊨ φ) ↔
      (let := orderStructure (Fin m'); Fin m' ⊨ φ) := by
  let := orderStructure (Fin m)
  let := orderStructure (Fin m')
  have : Language.order.OrderedStructure (Fin m) := ⟨fun _ => Iff.rfl⟩
  have : Language.order.OrderedStructure (Fin m') := ⟨fun _ => Iff.rfl⟩
  exact FO.FiniteLinearOrder.realize_iff_of_two_pow_le_card
    (M := Fin m) (N := Fin m')
    (by rw [Nat.card_fin]; omega)
    (by rw [Nat.card_fin]; omega) hφ

end RankEquiv

section BlockPower

variable {α : Type u}

/-- The `m`-fold concatenation `x ^ m` of a word `x : List α`. -/
def wordPow (x : List α) (m : ℕ) : List α :=
  (List.replicate m x).flatten

@[simp]
theorem wordPow_zero (x : List α) : wordPow x 0 = [] := by
  simp [wordPow]

@[simp]
theorem wordPow_one (x : List α) : wordPow x 1 = x := by
  simp [wordPow]

theorem wordPow_succ (x : List α) (m : ℕ) : wordPow x (m + 1) = x ++ wordPow x m := by
  simp [wordPow, List.replicate_succ]

theorem wordPow_add (x : List α) (m n : ℕ) :
    wordPow x (m + n) = wordPow x m ++ wordPow x n := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih =>
    rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, List.append_assoc]

@[simp]
theorem length_wordPow (x : List α) (m : ℕ) : (wordPow x m).length = m * x.length := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih =>
    rw [wordPow_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem ofList_wordPow (x : List α) (m : ℕ) :
    FreeMonoid.ofList (wordPow x m) = (FreeMonoid.ofList x) ^ m := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih =>
    rw [wordPow_succ, FreeMonoid.ofList_append, ih, pow_succ']

theorem wordPow_singleton (a : α) (m : ℕ) : wordPow [a] m = List.replicate m a := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih => simp [wordPow_succ, ih, List.replicate_succ]

/-- Position encoding `(i, j) ↦ i * |x| + j` from `Fin m × Fin x.length` to
`Fin (wordPow x m).length`. -/
private def blockPosEquiv (x : List α) (m : ℕ) :
    Fin m × Fin x.length ≃ Fin (wordPow x m).length :=
  finProdFinEquiv.trans (finCongr (length_wordPow x m).symm)

private theorem val_blockPosEquiv (x : List α) (m : ℕ) (p : Fin m × Fin x.length) :
    (blockPosEquiv x m p).1 = p.1.1 * x.length + p.2.1 := by
  have h : (blockPosEquiv x m p).1 = p.2.1 + x.length * p.1.1 := by
    simp [blockPosEquiv, finProdFinEquiv]
  rw [h, Nat.add_comm, Nat.mul_comm]

private theorem blockPosEquiv_lt_iff (x : List α) (m : ℕ) (p q : Fin m × Fin x.length) :
    blockPosEquiv x m p < blockPosEquiv x m q ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  simp only [Fin.lt_def, val_blockPosEquiv]
  constructor
  · intro h
    by_cases h1 : p.1.1 < q.1.1
    · exact .inl h1
    · by_cases h2 : p.1.1 = q.1.1
      · refine .inr ⟨Fin.ext h2, ?_⟩
        rw [h2] at h
        omega
      · have hgt : q.1.1 + 1 ≤ p.1.1 := by omega
        have hmul : (q.1.1 + 1) * x.length ≤ p.1.1 * x.length :=
          Nat.mul_le_mul_right x.length hgt
        have hq2 : q.2.1 < x.length := q.2.2
        have hbad : q.1.1 * x.length + q.2.1 < p.1.1 * x.length := by
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        omega
  · rintro (h1 | ⟨h1, h2⟩)
    · have hle : p.1.1 + 1 ≤ q.1.1 := h1
      have hmul : (p.1.1 + 1) * x.length ≤ q.1.1 * x.length :=
        Nat.mul_le_mul_right x.length hle
      have hp2 : p.2.1 < x.length := p.2.2
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [h1]
      exact Nat.add_lt_add_left h2 _

private theorem getElem_wordPow_blockPos (x : List α) :
    ∀ (m : ℕ) (p : Fin m × Fin x.length),
      (wordPow x m)[(blockPosEquiv x m p).1]'(blockPosEquiv x m p).2 = x[p.2.1]'p.2.2
  | 0, p => p.1.elim0
  | m + 1, (i, j) => by
    cases i using Fin.cases with
    | zero =>
      have hidx : (blockPosEquiv x (m + 1) (0, j)).1 = j.1 := by
        simp [val_blockPosEquiv]
      simp only [wordPow_succ, hidx, List.getElem_append_left j.2]
    | succ i' =>
      have hidx : (blockPosEquiv x (m + 1) (i'.succ, j)).1 =
          x.length + (blockPosEquiv x m (i', j)).1 := by
        simp [val_blockPosEquiv, Nat.succ_mul]
        omega
      have hge : x.length ≤ (blockPosEquiv x (m + 1) (i'.succ, j)).1 := by omega
      have hsub : (blockPosEquiv x (m + 1) (i'.succ, j)).1 - x.length =
          (blockPosEquiv x m (i', j)).1 := by omega
      simp only [wordPow_succ, List.getElem_append_right hge, hsub]
      exact getElem_wordPow_blockPos x m (i', j)

/-- Lifting a winning strategy in the pure finite linear-order EF game on `Fin m` and `Fin m'`
to the word EF game on `x ^ m` and `x ^ m'` by copying intra-block offsets. -/
private theorem wordDuplicatorWins_wordPow_of_order {x : List α} {m m' : ℕ} :
    ∀ (r : ℕ) {k : ℕ} (p : Fin k → Fin m × Fin x.length) (p' : Fin k → Fin m' × Fin x.length),
      (let := orderStructure (Fin m); let := orderStructure (Fin m');
        FO.DuplicatorWins Language.order r (Prod.fst ∘ p) (Prod.fst ∘ p')) →
      (∀ t, (p t).2 = (p' t).2) →
      WordMSO.WordDuplicatorWins r (wordPow x m) (wordPow x m')
        (blockPosEquiv x m ∘ p) (blockPosEquiv x m' ∘ p') := by
  let : Language.order.Structure (Fin m) := orderStructure (Fin m)
  let : Language.order.Structure (Fin m') := orderStructure (Fin m')
  have hpi : ∀ {k : ℕ} (p : Fin k → Fin m × Fin x.length) (p' : Fin k → Fin m' × Fin x.length),
      FO.PartialIso Language.order (Prod.fst ∘ p) (Prod.fst ∘ p') →
      (∀ t, (p t).2 = (p' t).2) →
      @FO.PartialIso (WordMSO.wordLanguage α) _ _
        (WordMSO.wordStructure (wordPow x m)) (WordMSO.wordStructure (wordPow x m'))
        k (blockPosEquiv x m ∘ p) (blockPosEquiv x m' ∘ p') := by
    intro k p p' hord hoff
    rw [WordMSO.wordStructure.partialIso_iff]
    refine ⟨fun t₁ t₂ => ?_, fun t => ?_⟩
    · simp only [Function.comp_apply, blockPosEquiv_lt_iff]
      have heq : (p t₁).1 = (p t₂).1 ↔ (p' t₁).1 = (p' t₂).1 := hord.eq_iff t₁ t₂
      have hle : (p t₁).1 ≤ (p t₂).1 ↔ (p' t₁).1 ≤ (p' t₂).1 :=
        hord.relMap_iff Language.orderRel.le ![t₁, t₂]
      have hlt : (p t₁).1 < (p t₂).1 ↔ (p' t₁).1 < (p' t₂).1 := by
        rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle, ne_eq, ne_eq, heq]
      rw [hlt, heq, hoff t₁, hoff t₂]
    · exact (getElem_wordPow_blockPos x m (p t)).trans
        ((congrArg (fun j : Fin x.length => x[j]) (hoff t)).trans
          (getElem_wordPow_blockPos x m' (p' t)).symm)
  intro r
  induction r with
  | zero =>
    intro k p p' hord hoff
    exact WordMSO.WordDuplicatorWins.zero_iff.2 (hpi p p' hord.partialIso hoff)
  | succ r ih =>
    intro k p p' hord hoff
    refine WordMSO.WordDuplicatorWins.succ_iff.2 ⟨hpi p p' hord.partialIso hoff, ?_, ?_⟩
    · intro c
      let q := (blockPosEquiv x m).symm c
      obtain ⟨i', hi'⟩ := hord.forth q.1
      refine ⟨blockPosEquiv x m' (i', q.2), ?_⟩
      have hsnocL : (Fin.snoc (blockPosEquiv x m ∘ p) c : Fin (k + 1) → _) =
          blockPosEquiv x m ∘ Fin.snoc p q := by
        ext t
        induction t using Fin.lastCases with
        | last => simp [q]
        | cast t => simp
      have hsnocR : (Fin.snoc (blockPosEquiv x m' ∘ p') (blockPosEquiv x m' (i', q.2)) :
          Fin (k + 1) → _) = blockPosEquiv x m' ∘ Fin.snoc p' (i', q.2) := by
        ext t
        induction t using Fin.lastCases with
        | last => simp
        | cast t => simp
      have hfstL : Prod.fst ∘ (Fin.snoc p q : Fin (k + 1) → _) =
          Fin.snoc (Prod.fst ∘ p) q.1 := by
        ext t
        induction t using Fin.lastCases with
        | last => simp
        | cast t => simp
      have hfstR : Prod.fst ∘ (Fin.snoc p' (i', q.2) : Fin (k + 1) → _) =
          Fin.snoc (Prod.fst ∘ p') i' := by
        ext t
        induction t using Fin.lastCases with
        | last => simp
        | cast t => simp
      rw [hsnocL, hsnocR]
      refine ih (Fin.snoc p q) (Fin.snoc p' (i', q.2)) ?_ ?_
      · rwa [hfstL, hfstR]
      · intro t
        induction t using Fin.lastCases with
        | last => simp
        | cast t => simp [hoff t]
    · intro d
      let q' := (blockPosEquiv x m').symm d
      obtain ⟨i, hi⟩ := hord.back q'.1
      refine ⟨blockPosEquiv x m (i, q'.2), ?_⟩
      have hsnocL : (Fin.snoc (blockPosEquiv x m ∘ p) (blockPosEquiv x m (i, q'.2)) :
          Fin (k + 1) → _) = blockPosEquiv x m ∘ Fin.snoc p (i, q'.2) := by
        ext t
        induction t using Fin.lastCases with
        | last => simp
        | cast t => simp
      have hsnocR : (Fin.snoc (blockPosEquiv x m' ∘ p') d : Fin (k + 1) → _) =
          blockPosEquiv x m' ∘ Fin.snoc p' q' := by
        ext t
        induction t using Fin.lastCases with
        | last => simp [q']
        | cast t => simp
      have hfstL : Prod.fst ∘ (Fin.snoc p (i, q'.2) : Fin (k + 1) → _) =
          Fin.snoc (Prod.fst ∘ p) i := by
        ext t
        induction t using Fin.lastCases with
        | last => simp
        | cast t => simp
      have hfstR : Prod.fst ∘ (Fin.snoc p' q' : Fin (k + 1) → _) =
          Fin.snoc (Prod.fst ∘ p') q'.1 := by
        ext t
        induction t using Fin.lastCases with
        | last => simp
        | cast t => simp
      rw [hsnocL, hsnocR]
      refine ih (Fin.snoc p (i, q'.2)) (Fin.snoc p' q') ?_ ?_
      · rwa [hfstL, hfstR]
      · intro t
        induction t using Fin.lastCases with
        | last => simp
        | cast t => simp [hoff t]

/-- Lemma 6.1 (`lem:block-power`, EF game form): for any word `x` (generalizing `x ∈ Σ^+`) and
`m, m' ≥ 2 ^ q`, Duplicator wins the `q`-round word game on `x ^ m` and `x ^ m'`. -/
theorem wordDuplicatorWins_wordPow_of_two_pow_le (x : List α) {q m m' : ℕ}
    (hm : 2 ^ q ≤ m) (hm' : 2 ^ q ≤ m') :
    WordMSO.WordDuplicatorWins q (wordPow x m) (wordPow x m') Fin.elim0 Fin.elim0 := by
  let : Language.order.Structure (Fin m) := orderStructure (Fin m)
  let : Language.order.Structure (Fin m') := orderStructure (Fin m')
  have : Language.order.OrderedStructure (Fin m) := ⟨fun _ => Iff.rfl⟩
  have : Language.order.OrderedStructure (Fin m') := ⟨fun _ => Iff.rfl⟩
  have hord : FO.DuplicatorWins Language.order q
      (Prod.fst ∘ (Fin.elim0 : Fin 0 → Fin m × Fin x.length))
      (Prod.fst ∘ (Fin.elim0 : Fin 0 → Fin m' × Fin x.length)) := by
    rw [FO.FiniteLinearOrder.duplicatorWins_iff_card]
    right
    rw [Nat.card_fin, Nat.card_fin]
    omega
  have hwin := wordDuplicatorWins_wordPow_of_order q
    (Fin.elim0 : Fin 0 → Fin m × Fin x.length)
    (Fin.elim0 : Fin 0 → Fin m' × Fin x.length) hord (fun t => t.elim0)
  have heq1 : blockPosEquiv x m ∘ (Fin.elim0 : Fin 0 → Fin m × Fin x.length) = Fin.elim0 :=
    Subsingleton.elim _ _
  have heq2 : blockPosEquiv x m' ∘ (Fin.elim0 : Fin 0 → Fin m' × Fin x.length) = Fin.elim0 :=
    Subsingleton.elim _ _
  rwa [heq1, heq2] at hwin

/-- Lemma 6.1 (`lem:block-power`): for any word `x` (generalizing `x ∈ Σ^+`) and `m, m' ≥ 2 ^ q`,
`x ^ m ≡_q x ^ m'`. -/
theorem foEquiv_wordPow_of_two_pow_le (x : List α) {q m m' : ℕ}
    (hm : 2 ^ q ≤ m) (hm' : 2 ^ q ≤ m') :
    foEquiv q (wordPow x m) (wordPow x m') := by
  intro φ hφ
  exact (wordDuplicatorWins_wordPow_of_two_pow_le x hm hm').mem_language_iff hφ

/-- Fact 2.3 (`fact:linearorders`, unary word form): for any letter `a` and `m, m' ≥ 2 ^ q`,
`a ^ m ≡_q a ^ m'`. -/
theorem foEquiv_replicate_of_two_pow_le (a : α) {q m m' : ℕ}
    (hm : 2 ^ q ≤ m) (hm' : 2 ^ q ≤ m') :
    foEquiv q (List.replicate m a) (List.replicate m' a) := by
  simpa only [wordPow_singleton] using
    foEquiv_wordPow_of_two_pow_le [a] hm hm'

/-- Corollary 6.2 (`cor:context-power`): for any context words `r, s`, word `x` (generalizing
`x ∈ Σ^+`), and `m, m' ≥ 2 ^ q`, `r x ^ m s ≡_q r x ^ m' s`. -/
theorem foEquiv_context_wordPow_of_two_pow_le (r s x : List α)
    {q m m' : ℕ} (hm : 2 ^ q ≤ m) (hm' : 2 ^ q ≤ m') :
    foEquiv q (r ++ wordPow x m ++ s) (r ++ wordPow x m' ++ s) := by
  intro φ hφ
  have hmid := wordDuplicatorWins_wordPow_of_two_pow_le x hm hm'
  have hfull : WordMSO.WordDuplicatorWins q (r ++ wordPow x m ++ s) (r ++ wordPow x m' ++ s)
      Fin.elim0 Fin.elim0 :=
    ((WordMSO.WordDuplicatorWins.refl q r Fin.elim0).append_elim0 hmid).append_elim0
      (WordMSO.WordDuplicatorWins.refl q s Fin.elim0)
  exact hfull.mem_language_iff hφ

end BlockPower

end Papers.arxiv_2604_27024
