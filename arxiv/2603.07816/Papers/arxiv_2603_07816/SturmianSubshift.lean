module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_07816.ContinuedFractions
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.MorseHedlund
public import Papers.arxiv_2603_07816.SturmianFrequencies
public import Papers.arxiv_2603_07816.SturmianStandard

import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Combinatorics.Words.FibonacciWord
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Constructions
import Papers.arxiv_2603_07816.SturmianRenorm

/-!
# Standard Sturmian Words: Subshift, Parametrization, and Growth

Formalizes the second half of Chapter 1, Section 3.4 ("An efficient construction of Sturmian words")
together with Exercise `exo:sturmian_rotation` (3) from Chapter 1, Section 3.5 of Mélodie Andrieu's
lecture notes *Infinite Words with very Low Factor Complexity: an introduction to Combinatorics on
Words* (`arXiv:2603.07816`) under standard Lean axioms.

## Main declarations

* Standard Sturmian predicate and subshift characterization (`exo:subshif`):
  `IsStandardSturmian`, `isStandardSturmian_def`, `isStandardSturmian_iff`,
  `IsStandardSturmian.isSturmian`, `exists_nonstandard_sturmian`,
  `mem_closure_range_shiftWord_iff`, `mem_closure_range_shiftWord_iff_factors_eq`,
  `existsUnique_standardSturmian_same_factors`, `existsUnique_standardSturmian_mem_closure`.
* Left-special prefix characterization (`exo:sturmian_rotation` (3)):
  `isStandardSturmian_iff_forall_prefixWord_isLeftSpecial`.
* Frequency-ratio parametrization and prefix growth rate (Corollary and Remark, Ch. 1 §3.4):
  `existsUnique_standardSturmian_freqRatio`, `dirComp_length_fib_lower`, `dirComp_length_exp_lower`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`),
Ch. 1 §3.4 (lines 649–724) and Ch. 1 §3.5 Exercise `exo:sturmian_rotation` (3) (line 1061).

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Set Topology

namespace Papers.arxiv_2603_07816

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma factor_of_sublist_eq {w : ℕ → Fin 2} {x y l r : List (Fin 2)}
    (hy : y ∈ oneSidedWordFactors w) (heq : y = l ++ x ++ r) : x ∈ oneSidedWordFactors w := by
  rw [heq] at hy
  exact mem_oneSidedWordFactors_of_append_left (mem_oneSidedWordFactors_of_append_right hy)

/-! ### Standard Sturmian Words, Subshift (`exo:subshif`), Parametrization & Left-Specials -/

section SubshiftAndParametrization

/-- A binary infinite word `w : ℕ → Fin 2` is standard Sturmian if it is constructed from a
directive sequence via `standardSturmianWord`. -/
def IsStandardSturmian (w : ℕ → Fin 2) : Prop :=
  ∃ s : ℕ → Fin 2, ∃ hs : dirSubstSeq s, w = standardSturmianWord s hs

theorem isStandardSturmian_def (w : ℕ → Fin 2) :
    IsStandardSturmian w =
      (∃ s : ℕ → Fin 2, ∃ hs : dirSubstSeq s, w = standardSturmianWord s hs) := by rfl

@[simp] theorem isStandardSturmian_iff {w : ℕ → Fin 2} :
    IsStandardSturmian w ↔
      ∃ s : ℕ → Fin 2, ∃ hs : dirSubstSeq s, w = standardSturmianWord s hs := Iff.rfl

/-- Every standard Sturmian word is Sturmian. -/
theorem IsStandardSturmian.isSturmian {w : ℕ → Fin 2} (hw : IsStandardSturmian w) :
    IsSturmian w := by obtain ⟨s, hs, rfl⟩ := hw; exact IsSturmian_standardSturmianWord s hs

/-- Exercise `exo:subshif` (1): there exist Sturmian words that are not standard. -/
theorem exists_nonstandard_sturmian :
    ∃ w : ℕ → Fin 2, IsSturmian w ∧ ¬ IsStandardSturmian w := by
  refine ⟨shiftWord 1 fiboWord, fiboWord_isSturmian.shiftWord 1, ?_⟩
  rintro ⟨s, hs, hEq⟩
  have hw0 : (shiftWord 1 fiboWord) 0 = 1 := by
    rw [shiftWord_apply, Nat.zero_add, fiboWord_apply, List.fibonacciWord_one]; rfl
  have hs0 : s 0 = 1 := by
    have h0 := congrFun hEq 0
    rw [standardSturmianWord_eq_substInf s hs, substInf_sigmaBit_zero] at h0
    exact h0.symm.trans hw0
  have h00 : [0, 0] ∉ oneSidedWordFactors (standardSturmianWord s hs) := by
    have hnot := (IsSturmian_standardSturmianWord s hs).double_one_sub_typeBit_not_mem_factors
    rw [sturmianTypeBit_standardSturmianWord, hs0] at hnot
    simpa using hnot
  rw [← hEq, oneSidedWordFactors_shiftWord_eq_of_recurrent fiboWord_isSturmian.isRecurrent 1,
    ← sturmianTypeOne_iff] at h00
  exact h00 sturmianTypeOne_fiboWord

private lemma substList_singleton_fn {α : Type*} (u : List α) : substList (fun a ↦ [a]) u = u := by
  induction u with | nil => exact substList_nil _ | cons a u ih => simp [substList_cons, ih]

private lemma substList_dirComp_mem_factors {w : ℕ → Fin 2} (hw : IsSturmian w) (n : ℕ) :
    ∀ {v : List (Fin 2)}, v ∈ oneSidedWordFactors (sturmianRenorm^[n] w) →
      substList (dirComp (sturmianRenormType w) n) v ∈ oneSidedWordFactors w := by
  induction n generalizing w with
  | zero =>
    intro v hv
    have hfn : dirComp (sturmianRenormType w) 0 = fun a ↦ [a] := funext fun a ↦ dirComp_zero _ a
    rwa [hfn, substList_singleton_fn]
  | succ n ih =>
    intro v hv; set wn := sturmianRenorm^[n] w; set in' := sturmianRenormType w n
    have hwn1 : sturmianRenorm^[n + 1] w = renormLetter in' wn := by
      rw [Function.iterate_succ_apply', sturmianRenorm_eq_renormLetter, sturmianTypeBit_def,
        sturmianRenormType_iterate, Nat.zero_add]
    have hno : [1 - in', 1 - in'] ∉ oneSidedWordFactors wn := by
      have hnot := (hw.sturmianRenorm_iterate n).double_one_sub_typeBit_not_mem_factors
      rwa [sturmianTypeBit_def, sturmianRenormType_iterate, Nat.zero_add] at hnot
    rw [hwn1] at hv
    have hsub := exo_resubstitute_part2 (hw.sturmianRenorm_iterate n) hno hv
    have ihv := ih hw hsub
    have hcomp : dirComp (sturmianRenormType w) (n + 1) = fun a ↦ substList
        (dirComp (sturmianRenormType w) n) (sigmaBit (sturmianRenormType w n) a) :=
      funext fun a ↦ dirComp_succ _ n a
    rwa [hcomp, ← substList_comp]

private lemma standardSturmian_forall_prefixWord_isLeftSpecial {s : ℕ → Fin 2}
    (hs : dirSubstSeq s) (n : ℕ) :
    IsLeftSpecial (standardSturmianWord s hs) (prefixWord (standardSturmianWord s hs) n) := by
  set w := standardSturmianWord s hs; have hw := IsSturmian_standardSturmianWord s hs
  obtain ⟨m, hm⟩ := tendsto_atTop_atTop.mp (commonPrefix_length_tendsto_atTop hs) n
  have hm_le := hm m le_rfl
  set wm := sturmianRenorm^[m] w; have hwm : IsSturmian wm := hw.sturmianRenorm_iterate m
  have htb : sturmianTypeBit wm = s m := by
    rw [sturmianTypeBit_def, sturmianRenormType_iterate, Nat.zero_add,
      sturmianRenormType_standardSturmianWord]
  have hmem_pair : ∀ c : Fin 2, [c, s m] ∈ oneSidedWordFactors wm := fun c ↦ by
    rcases fin2_eq_or_eq_one_sub (s m) c with h | h
    · rw [h, ← htb]; exact hwm.double_typeBit_mem_factors
    · rw [h]; rcases fin2_cases (s m) with hsm | hsm <;> rw [hsm]
      · exact hwm.mem_factors_one_zero
      · exact hwm.mem_factors_zero_one
  have hcp_eq : commonPrefix s m = dirComp s m (s m) := by
    rw [commonPrefix_def]; rcases fin2_cases (s m) with hsm | hsm <;> simp [hsm]
  have hpref_n : prefixWord w n <+: commonPrefix s m := by
    rw [← prefixWord_commonPrefix_eq hs m, prefixWord_def, prefixWord_def]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le
    rw [hd, infSlice_add]; exact List.prefix_append _ _
  rw [isLeftSpecial_fin2_iff]
  have hside : ∀ c : Fin 2, c :: prefixWord w n ∈ oneSidedWordFactors w := fun c ↦ by
    have hsub := substList_dirComp_mem_factors hw m (hmem_pair c)
    rw [sturmianRenormType_standardSturmianWord, substList_cons, substList_singleton, ← hcp_eq]
      at hsub
    have hne := dirComp_ne_nil s m c; have hlast := dirComp_last_eq s m c
    rw [← List.dropLast_append_getLast hne, hlast, List.append_assoc, List.singleton_append] at hsub
    obtain ⟨t, ht⟩ := hpref_n; rw [← ht] at hsub
    have hsub' : ((dirComp s m c).dropLast ++ (c :: prefixWord w n)) ++ t ∈
        oneSidedWordFactors w := by simpa [List.append_assoc, List.cons_append] using hsub
    exact mem_oneSidedWordFactors_of_append_left (mem_oneSidedWordFactors_of_append_right hsub')
  exact ⟨hside 0, hside 1⟩

/-- Topological subshift characterization: in the product topology on `ℕ → Fin 2`, `w` lies in
the orbit closure of `w₀` under `shiftWord` iff `oneSidedWordFactors w ⊆ oneSidedWordFactors w₀`.
-/
theorem mem_closure_range_shiftWord_iff (w w₀ : ℕ → Fin 2) :
    w ∈ closure (Set.range fun n : ℕ ↦ shiftWord n w₀) ↔
      oneSidedWordFactors w ⊆ oneSidedWordFactors w₀ := by
  constructor
  · intro hw u ⟨pos, hpos⟩; rw [← hpos]
    let m := pos + u.length; let U : Set (ℕ → Fin 2) := {y | ∀ i < m, y i = w i}
    have hU_open : IsOpen U := by
      have hset : U = ⋂ i ∈ Finset.range m, (fun y : ℕ → Fin 2 ↦ y i) ⁻¹' {w i} := by
        ext y; simp [U, Finset.mem_range]
      rw [hset]
      exact Finset.finite_toSet (Finset.range m) |>.isOpen_biInter fun i _ ↦
        (isOpen_discrete _).preimage (continuous_apply i)
    obtain ⟨_, hnU, n, rfl⟩ := mem_closure_iff.mp hw U hU_open (fun _ _ ↦ rfl)
    refine ⟨n + pos, List.ext_getElem (by simp) fun j hj hj' ↦ ?_⟩
    rw [length_infSlice] at hj hj'
    have h1 := hnU (pos + j) (by omega); dsimp only at h1
    rw [shiftWord_apply, Nat.add_comm (pos + j) n, ← Nat.add_assoc] at h1
    simpa [getElem_infSlice] using h1
  · intro hsub; rw [mem_closure_iff]; intro o ho hwo
    rw [isOpen_pi_iff] at ho; obtain ⟨I, u, hu, hIo⟩ := ho w hwo
    let m := I.sup id + 1
    obtain ⟨n, hn⟩ := hsub (⟨0, by rw [prefixWord_def, length_infSlice]⟩ :
      prefixWord w m ∈ oneSidedWordFactors w)
    rw [length_prefixWord] at hn
    refine ⟨shiftWord n w₀, hIo (Set.mem_pi.mpr fun i hi ↦ ?_), n, rfl⟩
    have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have heq := congrArg (·[i]?) hn
    rw [List.getElem?_eq_getElem (by simp [him]), List.getElem?_eq_getElem (by simp [him]),
      getElem_infSlice, getElem_prefixWord, Option.some.injEq] at heq
    rw [shiftWord_apply, Nat.add_comm i n, heq]; exact (hu i hi).2

/-- For two Sturmian words `w, w₀ : ℕ → Fin 2`, `w` lies in the orbit closure of `w₀` if and
only if `w` and `w₀` share the exact same set of finite factors. -/
theorem mem_closure_range_shiftWord_iff_factors_eq {w w₀ : ℕ → Fin 2} (hw : IsSturmian w)
    (hw₀ : IsSturmian w₀) :
    w ∈ closure (Set.range fun n : ℕ ↦ shiftWord n w₀) ↔
      oneSidedWordFactors w = oneSidedWordFactors w₀ := by
  rw [mem_closure_range_shiftWord_iff]
  refine ⟨fun hsub ↦ ?_, fun heq ↦ heq.subset⟩; ext u
  refine ⟨fun hu ↦ hsub hu, fun hu₀ ↦ ?_⟩
  have hlang_sub : oneSidedLanguageOfLength w u.length ⊆ oneSidedLanguageOfLength w₀ u.length :=
    fun _ hv ↦ mem_oneSidedLanguageOfLength_iff_factors.mpr
      ⟨hsub (mem_oneSidedLanguageOfLength_iff_factors.mp hv).1,
        (mem_oneSidedLanguageOfLength_iff_factors.mp hv).2⟩
  have hcard : (oneSidedLanguageOfLength w₀ u.length).ncard ≤
      (oneSidedLanguageOfLength w u.length).ncard := by
    rw [← oneSidedComplexity_def, ← oneSidedComplexity_def,
      isSturmian_iff.mp hw₀ u.length, isSturmian_iff.mp hw u.length]
  have hlang_eq := Set.eq_of_subset_of_ncard_le hlang_sub hcard
    (oneSidedLanguageOfLength_finite w₀ u.length)
  have huL : u ∈ oneSidedLanguageOfLength w₀ u.length :=
    mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hu₀, rfl⟩
  rw [← hlang_eq] at huL; exact (mem_oneSidedLanguageOfLength_iff_factors.mp huL).1

private lemma eq_of_isSturmian_forall_prefix_leftSpecial {w w₀ : ℕ → Fin 2} (hw : IsSturmian w)
    (hfac : oneSidedWordFactors w = oneSidedWordFactors w₀)
    (hwl : ∀ n, IsLeftSpecial w (prefixWord w n))
    (hw₀l : ∀ n, IsLeftSpecial w₀ (prefixWord w₀ n)) : w = w₀ := by
  funext k
  have hls : IsLeftSpecial w (prefixWord w₀ (k + 1)) := by
    rw [isLeftSpecial_fin2_iff, hfac]; exact isLeftSpecial_fin2_iff.mp (hw₀l (k + 1))
  have hpref := (hw.existsUnique_leftSpecial (k + 1)).unique
    ⟨mem_oneSidedLanguageOfLength_iff_factors.mpr
      ⟨(isLeftSpecial_iff.mp (hwl (k + 1))).1, length_prefixWord _ _⟩, hwl (k + 1)⟩
    ⟨mem_oneSidedLanguageOfLength_iff_factors.mpr
      ⟨(isLeftSpecial_iff.mp hls).1, length_prefixWord _ _⟩, hls⟩
  have hget := congrArg (·[k]?) hpref
  rwa [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    getElem_prefixWord, getElem_prefixWord, Option.some.injEq] at hget

/-- Exercise `exo:subshif` (2) (language form): every Sturmian word `w` shares its factor language
with a unique standard Sturmian word `w₀`. -/
theorem existsUnique_standardSturmian_same_factors {w : ℕ → Fin 2} (hw : IsSturmian w) :
    ∃! w₀ : ℕ → Fin 2, IsStandardSturmian w₀ ∧ oneSidedWordFactors w = oneSidedWordFactors w₀ := by
  set s := sturmianRenormType w
  have hs : dirSubstSeq s :=
    dirSubstSeq_iff.mpr ⟨hw.renormType_frequently 0, hw.renormType_frequently 1⟩
  set w₀ := standardSturmianWord s hs
  have hw₀ : IsSturmian w₀ := IsSturmian_standardSturmianWord s hs
  have heq_fac : oneSidedWordFactors w = oneSidedWordFactors w₀ := by
    have hsub : oneSidedWordFactors w₀ ⊆ oneSidedWordFactors w := by
      intro u ⟨pos, hpos⟩; rw [← hpos]
      obtain ⟨m, hm⟩ :=
        tendsto_atTop_atTop.mp (commonPrefix_length_tendsto_atTop hs) (pos + u.length)
      have hm_le := hm m le_rfl
      have hcp_mem : commonPrefix s m ∈ oneSidedWordFactors w := by
        have hsing : ∀ a : Fin 2, [a] ∈ oneSidedWordFactors (sturmianRenorm^[m] w) := fun a ↦ by
          have hmem := (hw.sturmianRenorm_iterate m).mem_factors_zero_one
          fin_cases a <;> first
            | exact mem_oneSidedWordFactors_of_append_right (u := [0]) (v := [1]) hmem
            | exact mem_oneSidedWordFactors_of_append_left (u := [0]) (v := [1]) hmem
        have hdir : ∀ a : Fin 2, dirComp s m a ∈ oneSidedWordFactors w := fun a ↦ by
          simpa [substList_singleton] using substList_dirComp_mem_factors hw m (hsing a)
        rw [commonPrefix_def]; split_ifs <;> [exact hdir 0; exact hdir 1]
      have h1 : infSlice w₀ 0 (pos + u.length) = infSlice w₀ 0 pos ++ infSlice w₀ pos u.length := by
        rw [infSlice_add, Nat.zero_add]
      have h2 := infSlice_add w₀ 0 (pos + u.length)
        ((commonPrefix s m).length - (pos + u.length))
      rw [Nat.zero_add, Nat.add_sub_cancel' hm_le, ← prefixWord_def,
        prefixWord_commonPrefix_eq hs m, h1] at h2
      exact factor_of_sublist_eq hcp_mem h2
    exact ((mem_closure_range_shiftWord_iff_factors_eq hw₀ hw).mp
      ((mem_closure_range_shiftWord_iff w₀ w).mpr hsub)).symm
  refine ⟨w₀, ⟨⟨s, hs, rfl⟩, heq_fac⟩, ?_⟩
  rintro w₁ ⟨⟨s₁, hs₁, rfl⟩, hfac₁⟩
  exact (eq_of_isSturmian_forall_prefix_leftSpecial hw₀ (heq_fac.symm.trans hfac₁)
    (standardSturmian_forall_prefixWord_isLeftSpecial hs)
    (standardSturmian_forall_prefixWord_isLeftSpecial hs₁)).symm

/-- Exercise `exo:subshif` (2) (topological subshift form): every Sturmian word `w` lies in the
orbit closure `closure {shiftWord n w₀ | n : ℕ}` of a unique standard Sturmian word `w₀`. -/
theorem existsUnique_standardSturmian_mem_closure {w : ℕ → Fin 2} (hw : IsSturmian w) :
    ∃! w₀ : ℕ → Fin 2, IsStandardSturmian w₀ ∧
      w ∈ closure (Set.range fun n : ℕ ↦ shiftWord n w₀) := by
  obtain ⟨w₀, ⟨hstd, hfac⟩, huniq⟩ := existsUnique_standardSturmian_same_factors hw
  refine ⟨w₀, ⟨hstd, (mem_closure_range_shiftWord_iff_factors_eq hw hstd.isSturmian).mpr hfac⟩, ?_⟩
  rintro w₁ ⟨hstd₁, hmem₁⟩
  exact huniq w₁ ⟨hstd₁, (mem_closure_range_shiftWord_iff_factors_eq hw hstd₁.isSturmian).mp hmem₁⟩

/-- Exercise `exo:sturmian_rotation` (3): a Sturmian word is standard if and only if every
finite prefix of it is left-special. -/
theorem isStandardSturmian_iff_forall_prefixWord_isLeftSpecial {w : ℕ → Fin 2}
    (hw : IsSturmian w) :
    IsStandardSturmian w ↔ ∀ n : ℕ, IsLeftSpecial w (prefixWord w n) := by
  constructor
  · rintro ⟨s, hs, rfl⟩ n; exact standardSturmian_forall_prefixWord_isLeftSpecial hs n
  · intro hall
    obtain ⟨w₀, ⟨⟨s₀, hs₀, rfl⟩, hfac⟩, -⟩ := existsUnique_standardSturmian_same_factors hw
    exact ⟨s₀, hs₀, eq_of_isSturmian_forall_prefix_leftSpecial hw hfac hall
      (standardSturmian_forall_prefixWord_isLeftSpecial hs₀)⟩

private lemma runBlockLetter_eq_ite_std (k : ℕ) :
    runBlockLetter k = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [runBlockLetter_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.add_mod]

private def runSum (a : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | k + 1 => runSum a k + a k

private lemma runSum_lt_add_two (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ k → 1 ≤ a k) :
    ∀ n : ℕ, n < runSum a (n + 2)
  | 0 => by have := ha 1 le_rfl; simp [runSum]; omega
  | n + 1 => by
    have := runSum_lt_add_two a ha n; have := ha (n + 2) (by omega)
    rw [show n + 1 + 2 = n + 2 + 1 by omega, runSum]; omega

private noncomputable def seqOfRunLengths (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ k → 1 ≤ a k) (n : ℕ) :
    Fin 2 := by
  classical exact runBlockLetter (Nat.find (⟨n + 1, show n < runSum a (n + 1 + 1) from
    runSum_lt_add_two a ha n⟩ : ∃ k, n < runSum a (k + 1)))

private lemma runSum_mono (a : ℕ → ℕ) : Monotone (runSum a) :=
  monotone_nat_of_le_succ fun k ↦ by simp [runSum]

private lemma seqOfRunLengths_eq_on_block (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ k → 1 ≤ a k)
    {k m : ℕ} (hlo : runSum a k ≤ m) (hhi : m < runSum a (k + 1)) :
    seqOfRunLengths a ha m = runBlockLetter k := by
  classical dsimp only [seqOfRunLengths]
  have hex : ∃ j, m < runSum a (j + 1) := ⟨m + 1, runSum_lt_add_two a ha m⟩
  have hfind : Nat.find hex = k := le_antisymm (Nat.find_min' hex hhi) <| by
    by_contra hlt
    have := (Nat.find_spec hex).trans_le (runSum_mono a (by omega : Nat.find hex + 1 ≤ k)); omega
  rw [hfind]

private lemma seqOfRunLengths_dirSubstSeq (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ k → 1 ≤ a k) :
    dirSubstSeq (seqOfRunLengths a ha) := by
  rw [dirSubstSeq_iff]
  refine ⟨fun N ↦ ⟨runSum a (2 * N + 2), ?_, ?_⟩, fun N ↦ ⟨runSum a (2 * N + 1), ?_, ?_⟩⟩
  · have := runSum_lt_add_two a ha (2 * N); omega
  · have := ha (2 * N + 2) (by omega)
    rw [seqOfRunLengths_eq_on_block a ha le_rfl (by simp [runSum]; omega),
      runBlockLetter_eq_ite_std]; simp
  · cases N with
    | zero => omega
    | succ N =>
      have := runSum_lt_add_two a ha (2 * N + 1)
      rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 2 by omega]; omega
  · have := ha (2 * N + 1) (by omega)
    rw [seqOfRunLengths_eq_on_block a ha le_rfl (by simp [runSum]; omega),
      runBlockLetter_eq_ite_std]; simp [Nat.add_mod]

private lemma runBoundary_seqOfRunLengths (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ k → 1 ≤ a k) (k : ℕ) :
    runBoundary (seqOfRunLengths a ha) k = runSum a k := by
  induction k with
  | zero => simp [runSum]
  | succ k ih =>
    rw [runBoundary_succ, ih]
    have hne : seqOfRunLengths a ha (runSum a (k + 1)) ≠ runBlockLetter k := by
      have := ha (k + 1) (by omega)
      rw [seqOfRunLengths_eq_on_block a ha le_rfl (by simp [runSum]; omega), runBlockLetter_succ]
      exact fin2_ne_one_sub _
    refine le_antisymm (Nat.sInf_le ⟨runSum_mono a (Nat.le_succ k), hne⟩)
      (le_csInf ⟨runSum a (k + 1), runSum_mono a (Nat.le_succ k), hne⟩ fun m ⟨hm1, hm2⟩ ↦ ?_)
    by_contra hlt; exact hm2 (seqOfRunLengths_eq_on_block a ha hm1 (by omega))

private lemma runLengthSeq_seqOfRunLengths (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ k → 1 ≤ a k) (k : ℕ) :
    runLengthSeq (seqOfRunLengths a ha) k = a k := by
  rw [runLengthSeq_def, runBoundary_seqOfRunLengths, runBoundary_seqOfRunLengths, runSum]; omega

private lemma dirSubstSeq_eq_of_runLengthSeq_eq {s s' : ℕ → Fin 2} (hs : dirSubstSeq s)
    (hs' : dirSubstSeq s') (h : runLengthSeq s = runLengthSeq s') : s = s' := by
  have hbd_eq : ∀ k, runBoundary s k = runBoundary s' k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := (runBoundary_mem_of_frequently hs.frequently k).1
      have h2 := (runBoundary_mem_of_frequently hs'.frequently k).1
      have hk := congrFun h k; rw [runLengthSeq_def, runLengthSeq_def] at hk; omega
  have hbd_step : ∀ k ≥ 1, runBoundary s k < runBoundary s (k + 1) := fun k hk ↦ by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hmem := runBoundary_mem_of_frequently hs.frequently (k' + 1)
    have heq := runBoundary_apply_succ_of_frequently hs.frequently k'
    have hne : runBoundary s (k' + 1) ≠ runBoundary s (k' + 1 + 1) := fun h ↦ hmem.2 (h ▸ heq)
    omega
  have hbd_top : ∀ n, ∃ k, n < runBoundary s (k + 1) := fun n ↦ by
    suffices h : ∀ k, k ≤ runBoundary s (k + 1) from ⟨n + 1, by have := h (n + 1); omega⟩
    intro k; induction k with
    | zero => omega
    | succ k ih => have := hbd_step (k + 1) (by omega); omega
  have hval : ∀ (t : ℕ → Fin 2), dirSubstSeq t → ∀ {k n : ℕ},
      runBoundary t k ≤ n → n < runBoundary t (k + 1) → t n = runBlockLetter k := by
    intro t _ k n h1 h2; by_contra hne
    have : runBoundary t (k + 1) ≤ n := by rw [runBoundary_succ]; exact Nat.sInf_le ⟨h1, hne⟩
    omega
  funext n; classical
  let k := Nat.find (hbd_top n); have hk_hi := Nat.find_spec (hbd_top n)
  have hk_lo : runBoundary s k ≤ n := by
    cases hk : k with | zero => simp | succ k' =>
      have := Nat.find_min (hbd_top n) (show k' < k by rw [hk]; omega); omega
  exact (hval s hs hk_lo hk_hi).trans
    (hval s' hs' (by rwa [← hbd_eq k]) (by rwa [← hbd_eq (k + 1)])).symm

/-- Corollary (Ch. 1 §3.4): for every positive irrational number `x`, there exists a unique
standard Sturmian word `w₀` satisfying `letterFreq w₀ 0 / letterFreq w₀ 1 = x`. -/
theorem existsUnique_standardSturmian_freqRatio {x : ℝ} (hx : 0 < x) (hirr : Irrational x) :
    ∃! w₀ : ℕ → Fin 2, IsStandardSturmian w₀ ∧ letterFreq w₀ 0 / letterFreq w₀ 1 = x := by
  have ha : ∀ k, 1 ≤ k → 1 ≤ posCFQuot x k := fun _ hk ↦ one_le_posCFQuot_of_irrational hirr hk
  let s := seqOfRunLengths (posCFQuot x) ha
  have hs := seqOfRunLengths_dirSubstSeq (posCFQuot x) ha
  set w₀ := standardSturmianWord s hs; have hw₀ := IsSturmian_standardSturmianWord s hs
  have hrat : letterFreq w₀ 0 / letterFreq w₀ 1 = x := by
    let y₁ : {y : ℝ // 0 < y ∧ Irrational y} :=
      ⟨letterFreq w₀ 0 / letterFreq w₀ 1,
        div_pos (hw₀.letterFreq_pos 0) (hw₀.letterFreq_pos 1), hw₀.irrational_freqRatio⟩
    suffices h : y₁ = ⟨x, hx, hirr⟩ from congrArg Subtype.val h
    refine posIrratCFEquiv.injective (Prod.ext ?_ (funext fun k ↦ PNat.eq ?_))
    · rw [posIrratCFEquiv_apply_fst_eq_posCFQuot, posIrratCFEquiv_apply_fst_eq_posCFQuot,
        posCFQuot_freqRatio_standardSturmianWord, runLengthSeq_seqOfRunLengths]
    · rw [posIrratCFEquiv_apply_snd_eq_posCFQuot, posIrratCFEquiv_apply_snd_eq_posCFQuot,
        posCFQuot_freqRatio_standardSturmianWord, runLengthSeq_seqOfRunLengths]
  refine ⟨w₀, ⟨⟨s, hs, rfl⟩, hrat⟩, ?_⟩
  rintro w₁ ⟨⟨s₁, hs₁, rfl⟩, hrat₁⟩
  have hrun : runLengthSeq s₁ = runLengthSeq s := funext fun k ↦ by
    rw [← posCFQuot_freqRatio_standardSturmianWord s₁ hs₁ k, hrat₁, ← hrat,
      posCFQuot_freqRatio_standardSturmianWord]
  have hs_eq := dirSubstSeq_eq_of_runLengthSeq_eq hs₁ hs hrun; subst hs_eq; rfl

private lemma dirComp_run_lengths (s : ℕ → Fin 2) (m : ℕ) (i : Fin 2) :
    ∀ b : ℕ, (∀ r < b, s (m + r) = i) →
      (dirComp s (m + b) i).length = (dirComp s m i).length ∧
      (dirComp s (m + b) (1 - i)).length =
        b * (dirComp s m i).length + (dirComp s m (1 - i)).length := fun b ↦ by
  induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro hrun; obtain ⟨ih1, ih2⟩ := ih fun r hr ↦ hrun r (by omega)
    rw [← Nat.add_assoc]; rcases fin2_cases i with rfl | rfl
    · obtain ⟨h0, h1⟩ := dirComp_succ_of_eq_zero (hrun b (by omega))
      simp only [h0, h1, List.length_append, show (1 : Fin 2) - 0 = 1 by decide] at ih1 ih2 ⊢
      exact ⟨ih1, by rw [ih1, ih2, Nat.succ_mul]; omega⟩
    · obtain ⟨h0, h1⟩ := dirComp_succ_of_eq_one (hrun b (by omega))
      simp only [h0, h1, List.length_append, show (1 : Fin 2) - 1 = 0 by decide] at ih1 ih2 ⊢
      exact ⟨ih1, by rw [ih1, ih2, Nat.succ_mul]; omega⟩

/-- Remark (Ch. 1 §3.4): across the first `k + 1` continued-fraction runs (`runBoundary s (k + 1)`),
`(commonPrefix s (runBoundary s (k + 1))).length` grows at least as fast as `Nat.fib (k + 2)`. -/
theorem dirComp_length_fib_lower {s : ℕ → Fin 2} (hs : dirSubstSeq s) (k : ℕ) :
    Nat.fib (k + 2) ≤ (commonPrefix s (runBoundary s (k + 1))).length := by
  have hfreq := hs.frequently
  have hpair : ∀ j : ℕ,
      Nat.fib (j + 1) ≤ (dirComp s (runBoundary s j) (runBlockLetter j)).length ∧
      (j = 0 ∨ Nat.fib j ≤ (dirComp s (runBoundary s j) (1 - runBlockLetter j)).length) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      have hle := (runBoundary_mem_of_frequently hfreq j).1
      have hrun : ∀ r < runLengthSeq s j,
          s (runBoundary s j + r) = runBlockLetter j := fun r hr ↦ by
        by_contra hne; have hinf : runBoundary s (j + 1) ≤ runBoundary s j + r := by
          rw [runBoundary_succ]; exact Nat.sInf_le ⟨by omega, hne⟩
        rw [runLengthSeq_def] at hr; omega
      have hrl := dirComp_run_lengths s (runBoundary s j) (runBlockLetter j) (runLengthSeq s j) hrun
      rw [runLengthSeq_def, Nat.add_sub_cancel' hle] at hrl
      rw [runBlockLetter_succ, fin2_one_sub_one_sub]
      refine ⟨?_, Or.inr ?_⟩
      · cases j with
        | zero =>
          rw [hrl.2]; simp only [Nat.reduceAdd, Nat.fib_two]
          have := List.length_pos_iff.mpr
            (dirComp_ne_nil s (runBoundary s 0) (1 - runBlockLetter 0))
          omega
        | succ j' =>
          have hmem := runBoundary_mem_of_frequently hfreq (j' + 1)
          have heq := runBoundary_apply_succ_of_frequently hfreq j'
          have hne : runBoundary s (j' + 1) ≠ runBoundary s (j' + 1 + 1) :=
            fun h ↦ hmem.2 (h ▸ heq)
          have hle2 := hmem.1
          have hb1 : 1 ≤ runLengthSeq s (j' + 1) := by rw [runLengthSeq_def]; omega
          have ih1 := ih.1; rcases ih.2 with h0 | ih2
          · omega
          · rw [hrl.2, show j' + 1 + 1 + 1 = (j' + 1) + 2 by omega, Nat.fib_add_two]
            have hmul := Nat.le_mul_of_pos_left
              (dirComp s (runBoundary s (j' + 1)) (runBlockLetter (j' + 1))).length hb1
            rw [runLengthSeq_def] at hmul; omega
      · rw [hrl.1]; exact ih.1
  have heq := runBoundary_apply_succ_of_frequently hfreq k
  rw [commonPrefix_def, heq]; rcases fin2_cases (runBlockLetter (k + 1)) with h0 | h1
  · rw [h0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; simpa [h0] using (hpair (k + 1)).1
  · rw [h1, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]; simpa [h1] using (hpair (k + 1)).1

/-- Remark (Ch. 1 §3.4): exponential lower bound on prefix growth across `2 * m` continued-fraction
runs: `2 ^ m ≤ (dirComp s (runBoundary s (2 * m)) 0).length`. -/
theorem dirComp_length_exp_lower {s : ℕ → Fin 2} (hs : dirSubstSeq s) (m : ℕ) :
    2 ^ m ≤ (dirComp s (runBoundary s (2 * m)) 0).length := by
  have hpow : ∀ t, 2 ^ t ≤ Nat.fib (2 * t + 1) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, mul_two, show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, Nat.fib_add_two]
      have hmono : Nat.fib (2 * t + 1) ≤ Nat.fib (2 * t + 1 + 1) := Nat.fib_mono (by omega)
      omega
  cases m with
  | zero => simp
  | succ m =>
    have hfib := dirComp_length_fib_lower hs (2 * m + 1)
    have heq := runBoundary_apply_succ_of_frequently hs.frequently (2 * m + 1)
    have hblk : runBlockLetter (2 * m + 1 + 1) = 0 := by
      rw [runBlockLetter_eq_ite_std]; simp [show (2 * m + 1 + 1) % 2 = 0 by omega]
    rw [commonPrefix_def, heq, hblk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hfib
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    exact (hpow (m + 1)).trans (by simpa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using hfib)

end SubshiftAndParametrization

end Papers.arxiv_2603_07816
