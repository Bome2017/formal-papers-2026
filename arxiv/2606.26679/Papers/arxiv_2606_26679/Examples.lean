module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26679.Complexity

/-!
# Worked Paper Examples and Joint Non-Vacuity Witnesses

This module instantiates the paper's worked examples (`main.tex:525-611`, `757-764`, `1169-1172`,
`1227-1244`) on the computable Boolean character-predicate effective Boolean algebra (`charEBA`),
supplying unconditional, non-degenerate joint non-vacuity witnesses for `proposition_replicating`,
`thm_sparse_matching_bound` (both replicating `2`-sparse and non-replicating regimes), and
`corollary_sparse_matching_equiv`.

## Main definitions

- `charEBA`: computable Boolean character-predicate effective Boolean algebra on `Char`.
- `charLit`: single-character literal c-regex predicate.
- `exReplicating`, `exFigure2`, `exTwoSparse`, `exNonReplicating`, `exUnbounded`: concrete
  c-regexes from Examples 1, 2, 5 and Figures 1, 2, 3.

## Main results

- `exReplicating_isReplicating`, `exReplicating_matches_aaa`, `exReplicating_rejects_a`:
  Example 1 (`main.tex:531-571`).
- `exTwoSparse_isTwoSparse`, `exTwoSparse_thm1_witness`: replicating `2`-sparse joint non-vacuity
  witness for Example 5 and Theorem 1 (`main.tex:1169-1184`, `1234`).
- `exNonReplicating_not_isReplicating`, `exNonReplicating_prop1_thm1_witness`: non-replicating
  joint non-vacuity witness for Proposition 1 and Theorem 1 (`main.tex:924-928`, `1179-1184`,
  `1228`).
- `exUnbounded_prop1_thm1_witness`: unbounded-range `(a a*){2, ∞}` witness exercising `rewriteInf`
  in Proposition 1 and `h = ∞` sparsity in Theorem 1.
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib.Algorithms.Lean CRegex

/-- Computable effective Boolean algebra of Boolean character predicates over `Char`. -/
abbrev charEBA : EffectiveBooleanAlgebra Char (Char → Bool) :=
  EffectiveBooleanAlgebra.ofBoolPred Char

/-- Single-character literal c-regex matching exactly `c : Char`. -/
abbrev charLit (c : Char) : CRegex (Char → Bool) :=
  .pred (· == c)

private theorem mem_language_charLit {c : Char} {w : List Char} :
    w ∈ (charLit c).language charEBA ↔ w = [c] := by
  rw [CRegex.language_pred]
  change (∃ a : Char, (a == c) = true ∧ w = [a]) ↔ w = [c]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨a, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨c, rfl, rfl⟩

/-- Example 1 / Figure 1 c-regex `(a a*){2, 100}` (`main.tex:525-571`). -/
@[expose]
def exReplicating : CRegex (Char → Bool) :=
  .count (.concat (charLit 'a') (.star (charLit 'a'))) 2 (100 : ℕ∞) (by decide)

/-- Figure 2 c-regex `a ((b c){2, 10})+ d{3, 3}` (`main.tex:618-619`, `757-764`). -/
@[expose]
def exFigure2 : CRegex (Char → Bool) :=
  .concat (charLit 'a')
    (.concat
      (.plus (.count (.concat (charLit 'b') (charLit 'c')) 2 (10 : ℕ∞) (by decide)))
      (.count (charLit 'd') 3 (3 : ℕ∞) (by decide)))

/-- Case-study replicating `2`-sparse family `(a a*){0, k}` (`main.tex:1169-1172`, `1234`). -/
@[expose]
def exTwoSparse (k : ℕ) : CRegex (Char → Bool) :=
  .count (.concat (charLit 'a') (.star (charLit 'a'))) 0 (k : ℕ∞)
    (by exact_mod_cast Nat.zero_le k)

/-- Case-study non-replicating family `a* a{k, k}` (`main.tex:1228`). -/
@[expose]
def exNonReplicating (k : ℕ) : CRegex (Char → Bool) :=
  .concat (.star (charLit 'a')) (.count (charLit 'a') k (k : ℕ∞) le_rfl)

/-- Unbounded-counter c-regex `(a a*){2, ∞}` exercising `rewriteInf` and `h = ∞` sparsity. -/
@[expose]
def exUnbounded : CRegex (Char → Bool) :=
  .count (.concat (charLit 'a') (.star (charLit 'a'))) 2 ⊤ le_top

/-! ### Example 1 (`(a a*){2, 100}`, `main.tex:531-571`) -/

theorem exReplicating_isFlat : exReplicating.IsFlat := by
  simp [IsFlat, countingHeight, exReplicating]

theorem exReplicating_isTwoSparse : exReplicating.IsDSparse 2 := by
  refine ⟨exReplicating_isFlat, fun c ↦ ?_⟩
  cases c with
  | inl u => cases u; decide
  | inr c' => cases c' with | inl e => exact e.elim | inr e => exact e.elim

theorem exReplicating_matches_aaa : ['a', 'a', 'a'] ∈ exReplicating.language charEBA := by
  dsimp only [exReplicating]
  rw [CRegex.mem_language_count_iff]
  refine ⟨3, by omega, by decide, ?_⟩
  rw [show (['a', 'a', 'a'] : List Char) = ['a'] ++ ['a'] ++ ['a'] by rfl]
  have ha : (['a'] : List Char) ∈
      (CRegex.concat (charLit 'a') (.star (charLit 'a'))).language charEBA := by
    rw [CRegex.language_concat, Language.mem_mul]
    refine ⟨['a'], mem_language_charLit.mpr rfl, [], ?_, rfl⟩
    rw [CRegex.language_star]
    exact Language.nil_mem_kstar _
  rw [pow_succ, pow_succ, pow_one, Language.mem_mul]
  exact ⟨['a'] ++ ['a'], Language.mem_mul.mpr ⟨['a'], ha, ['a'], ha, rfl⟩, ['a'], ha, rfl⟩

theorem exReplicating_rejects_a : ['a'] ∉ exReplicating.language charEBA := by
  dsimp only [exReplicating]
  rw [CRegex.mem_language_count_iff]
  rintro ⟨i, hi2, _, hpow⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rw [pow_succ, pow_succ, Language.mem_mul] at hpow
  obtain ⟨u, hu, v, hv, heq⟩ := hpow
  rw [Language.mem_mul] at hu
  obtain ⟨u₁, _, u₂, hu₂, rfl⟩ := hu
  rw [CRegex.language_concat, Language.mem_mul] at hu₂ hv
  obtain ⟨x₁, hx₁, _, _, h1⟩ := hu₂
  obtain ⟨x₂, hx₂, _, _, h2⟩ := hv
  rw [mem_language_charLit] at hx₁ hx₂
  have hlen : (['a'] : List Char).length = u₁.length + u₂.length + v.length := by
    have := congrArg List.length heq
    simp only [List.length_append] at this
    exact this.symm
  have hlen1 : 1 ≤ u₂.length := by
    have := congrArg List.length h1
    simp only [List.length_append, hx₁, List.length_singleton] at this
    omega
  have hlen2 : 1 ≤ v.length := by
    have := congrArg List.length h2
    simp only [List.length_append, hx₂, List.length_singleton] at this
    omega
  simp only [List.length_singleton] at hlen
  omega

/-- The position CA of `(a a*){2, 100}` is genuinely replicating (`main.tex:887-891`). -/
theorem exReplicating_isReplicating : (positionCA charEBA exReplicating).IsReplicating := by
  dsimp only [exReplicating]
  let r : CRegex (Char → Bool) :=
    .count (.concat (charLit 'a') (.star (charLit 'a'))) 2 (100 : ℕ∞) (by decide)
  change (positionCA charEBA r).IsReplicating
  let p : PosState r := some (Sum.inl ())
  let c : CounterVar r := Sum.inl ()
  have hflat : r.IsFlat := by simp [r, IsFlat, countingHeight]
  have hin : (positionCA charEBA r).InScope c p :=
    (positionCA_inScope_iff charEBA hflat c p).mpr rfl
  have h100 : (100 : ℕ∞) ≠ 0 := by decide
  have ht1 : mkPosTransition r p .normal (Sum.inr ()) ∈ (positionCA charEBA r).transitions := by
    simp only [positionCA, List.mem_append, List.mem_map]
    refine Or.inr ⟨(Sum.inl (), .normal, Sum.inr ()), ?_, rfl⟩
    simp only [r, followList, firstList, lastList, owner, nullable, h100, ↓reduceIte]
    exact List.mem_dedup.mpr (List.mem_append_left _
      (List.mem_dedup.mpr (List.mem_append_right _ List.mem_cons_self)))
  have ht2 : mkPosTransition r p .incLoop (Sum.inl ()) ∈ (positionCA charEBA r).transitions := by
    simp only [positionCA, List.mem_append, List.mem_map]
    refine Or.inr ⟨(Sum.inl (), .incLoop, Sum.inl ()), ?_, rfl⟩
    simp only [r, followList, firstList, lastList, owner, nullable, h100, ↓reduceIte]
    exact List.mem_dedup.mpr (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.mp ht1
  obtain ⟨j, hj, htj⟩ := List.mem_iff_getElem.mp ht2
  have hne : (⟨i, hi⟩ : Fin (positionCA charEBA r).transitions.length) ≠ ⟨j, hj⟩ := by
    intro heq
    have hval : (positionCA charEBA r).transitions[i] = (positionCA charEBA r).transitions[j] := by
      have := congrArg (fun k : Fin (positionCA charEBA r).transitions.length ↦
        (positionCA charEBA r).transitions[k]) heq
      simpa only [Fin.getElem_fin] using this
    rw [hti, htj] at hval
    cases congrArg Transition.dst hval
  refine ⟨c, p, hin, ⟨i, hi⟩, ⟨j, hj⟩, hne, ?_, ?_, ?_, ?_, ⟨'a', ?_, ?_⟩⟩
  · exact congrArg Transition.src hti
  · exact congrArg Transition.src htj
  · left; simp only [Fin.getElem_fin, hti]; rfl
  · right; simp only [Fin.getElem_fin, htj]; rfl
  · simp only [Fin.getElem_fin, hti]; rfl
  · simp only [Fin.getElem_fin, htj]; rfl

/-! ### Figure 2 (`a((bc){2,10})+d{3,3}`, `main.tex:618-619`, `757-764`) -/

theorem exFigure2_isFlat : exFigure2.IsFlat := by
  simp [IsFlat, countingHeight, exFigure2]

theorem exFigure2_predCount : exFigure2.predCount = 4 := rfl

theorem exFigure2_matches :
    ['a', 'b', 'c', 'b', 'c', 'd', 'd', 'd'] ∈ exFigure2.language charEBA := by
  dsimp only [exFigure2]
  rw [CRegex.language_concat, Language.mem_mul]
  refine ⟨['a'], mem_language_charLit.mpr rfl, ['b', 'c', 'b', 'c', 'd', 'd', 'd'], ?_, rfl⟩
  rw [CRegex.language_concat, Language.mem_mul]
  refine ⟨['b', 'c', 'b', 'c'], ?_, ['d', 'd', 'd'], ?_, rfl⟩
  · rw [CRegex.mem_language_plus_iff]
    refine ⟨1, le_rfl, ?_⟩
    rw [pow_one, CRegex.mem_language_count_iff]
    refine ⟨2, le_rfl, by decide, ?_⟩
    have hbc : (['b', 'c'] : List Char) ∈
        (CRegex.concat (charLit 'b') (charLit 'c')).language charEBA := by
      rw [CRegex.language_concat, Language.mem_mul]
      exact ⟨['b'], mem_language_charLit.mpr rfl, ['c'], mem_language_charLit.mpr rfl, rfl⟩
    rw [pow_two, Language.mem_mul]
    exact ⟨['b', 'c'], hbc, ['b', 'c'], hbc, rfl⟩
  · rw [CRegex.mem_language_count_iff]
    refine ⟨3, le_rfl, by decide, ?_⟩
    have hd : (['d'] : List Char) ∈ (charLit 'd').language charEBA := mem_language_charLit.mpr rfl
    rw [pow_succ, pow_succ, pow_one, Language.mem_mul]
    exact ⟨['d', 'd'], Language.mem_mul.mpr ⟨['d'], hd, ['d'], hd, rfl⟩, ['d'], hd, rfl⟩

/-! ### Example 5 and Replicating `2`-Sparse Joint Non-Vacuity Witness (`main.tex:1169-1184`) -/

theorem exTwoSparse_isFlat (k : ℕ) : (exTwoSparse k).IsFlat := by
  simp [IsFlat, countingHeight, exTwoSparse]

theorem exTwoSparse_isTwoSparse (k : ℕ) : (exTwoSparse k).IsDSparse 2 := by
  apply CRegex.example_two_sparse (exTwoSparse_isFlat k)
  intro c
  cases c with
  | inl u => cases u; exact Or.inl rfl
  | inr c' => cases c' with | inl e => exact e.elim | inr e => exact e.elim

/-- Joint non-vacuity witness for **Theorem 1** (`thm_sparse_matching_bound`) on a replicating
`2`-sparse c-regex `(a a*){0, 100}` (`main.tex:1179-1184`, `1234`). -/
theorem exTwoSparse_thm1_witness :
    (exTwoSparse 100).IsDSparse 2 ∧
    ((matchSparseCountingSetM charEBA (exTwoSparse 100) ['a', 'a', 'a']).ret = true ↔
      ['a', 'a', 'a'] ∈ (exTwoSparse 100).language charEBA) ∧
    (matchSparseCountingSetM charEBA (exTwoSparse 100) ['a', 'a', 'a']).time ≤
      18 * (2 + 1) * ((exTwoSparse 100).predCount + 1) ^ 2 * (3 + 1) := by
  have hd := exTwoSparse_isTwoSparse 100
  have hthm := thm_sparse_matching_bound charEBA hd ['a', 'a', 'a']
  exact ⟨hd, hthm.1, hthm.2.1⟩

/-! ### Non-Replicating Joint Non-Vacuity Witness (`a* a{k, k}`, `main.tex:1228`) -/

theorem exNonReplicating_isFlat (k : ℕ) : (exNonReplicating k).IsFlat := by
  simp [IsFlat, countingHeight, exNonReplicating]

/-- The position CA of `a* a{k, k}` (`k ≥ 1`) is non-replicating (`main.tex:1228`): the sole
counter-scope state has only one outgoing transition (its `inc` self-loop). -/
theorem exNonReplicating_not_isReplicating {k : ℕ} (hk : 1 ≤ k) :
    ¬ (positionCA charEBA (exNonReplicating k)).IsReplicating := by
  dsimp only [exNonReplicating]
  let r : CRegex (Char → Bool) := .concat (.star (charLit 'a')) (.count (charLit 'a') k k le_rfl)
  change ¬ (positionCA charEBA r).IsReplicating
  rintro ⟨c, p, hin, i, j, hij, hsi, hsj, _, _, _⟩
  have hflat : r.IsFlat := by simp [r, IsFlat, countingHeight]
  rw [positionCA_inScope_iff charEBA hflat] at hin
  have hk0 : (k : ℕ∞) ≠ 0 := by
    intro h
    have h0 : (k : ℕ∞) = ((0 : ℕ) : ℕ∞) := h
    have : k = 0 := ENat.natCast_inj.mp h0
    omega
  have hp_eq : p = some (Sum.inr ()) := by
    cases p with
    | none => simp at hin
    | some pos =>
      cases pos with
      | inl u => cases u; dsimp only [r, owner, Option.bind] at hin; cases hin
      | inr u => cases u; rfl
  subst hp_eq
  have hfirst : firstList r = [Sum.inl (), Sum.inr ()] := by
    simp only [r, firstList, nullable, hk0, ↓reduceIte]
    rfl
  have hfollow : followList r =
      [(Sum.inl (), EdgeKind.normal, Sum.inl ()),
       (Sum.inr (), EdgeKind.incLoop, Sum.inr ()),
       (Sum.inl (), EdgeKind.normal, Sum.inr ())] := by
    have hfl : followList r =
        ([(Sum.inl (), EdgeKind.normal, Sum.inl ()),
          (Sum.inr (), EdgeKind.incLoop, Sum.inr ()),
          (Sum.inl (), EdgeKind.normal, Sum.inr ())] :
          List (Pos r × EdgeKind × Pos r)).dedup := by
      simp only [r, followList, firstList, lastList, owner, hk0, ↓reduceIte,
        List.nil_append, Option.isSome_none, Bool.false_eq_true, false_and]
      rfl
    rw [hfl]
    apply List.Nodup.dedup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> cases h
  have hsrcs : (positionCA charEBA r).transitions.map Transition.src =
      [none, none, some (Sum.inl ()), some (Sum.inr ()), some (Sum.inl ())] := by
    rw [positionCA, List.map_append, hfirst, hfollow]
    rfl
  have hidx_eq : ∀ m : Fin (positionCA charEBA r).transitions.length,
      (positionCA charEBA r).transitions[m].src = some (Sum.inr ()) → m.val = 3 := by
    intro ⟨m, hm⟩ hsrc
    have hget : ((positionCA charEBA r).transitions.map Transition.src)[m]? =
        some (some (Sum.inr ())) := by
      rw [List.getElem?_eq_getElem (by simp [hm]), List.getElem_map]
      exact congrArg some hsrc
    rw [hsrcs] at hget
    match m, hget with
    | 0, h => cases h
    | 1, h => cases h
    | 2, h => cases h
    | 3, _ => rfl
    | 4, h => cases h
    | _ + 5, h => cases h
  exact hij (Fin.ext ((hidx_eq i hsi).trans (hidx_eq j hsj).symm))

/-- Joint non-vacuity witness for both **Proposition 1** (`proposition_replicating`) and
**Theorem 1** (`thm_sparse_matching_bound`) in the non-replicating regime on `a* a{5, 5}`
(`main.tex:924-928`, `1179-1184`, `1228`). -/
theorem exNonReplicating_prop1_thm1_witness :
    (exNonReplicating 5).IsDSparse 10 ∧
    ¬ (positionCA charEBA (exNonReplicating 5)).IsReplicating ∧
    (matchCountingSetM charEBA (exNonReplicating 5).rewriteInf ['a', 'a', 'a', 'a', 'a']).time ≤
      116 * ((exNonReplicating 5).predCount + 1) ^ 2 * (5 + 1) ∧
    (matchSparseCountingSetM charEBA (exNonReplicating 5) ['a', 'a', 'a', 'a', 'a']).time ≤
      29 * ((exNonReplicating 5).predCount + 1) ^ 2 * (5 + 1) := by
  have hflat := exNonReplicating_isFlat 5
  have hd : (exNonReplicating 5).IsDSparse 10 := by
    refine ⟨hflat, fun c ↦ ?_⟩
    cases c with
    | inl e => exact e.elim
    | inr c' =>
      cases c' with
      | inl u => cases u; decide
      | inr e => exact e.elim
  have hnr := exNonReplicating_not_isReplicating (k := 5) (by omega)
  have hp1 := proposition_replicating charEBA hflat ['a', 'a', 'a', 'a', 'a']
  have ht1 := thm_sparse_matching_bound charEBA hd ['a', 'a', 'a', 'a', 'a']
  exact ⟨hd, hnr, hp1.2.2 hnr, ht1.2.2 hnr⟩

/-- Joint non-vacuity witness on an unbounded-range c-regex `(a a*){2, ∞}`, exercising
`rewriteInf` in Proposition 1 and `h = ∞` (`2`-sparsity) in Theorem 1. -/
theorem exUnbounded_prop1_thm1_witness :
    exUnbounded.IsDSparse 2 ∧
    ((matchCountingSetM charEBA exUnbounded.rewriteInf ['a', 'a']).ret = true ↔
      ['a', 'a'] ∈ exUnbounded.language charEBA) ∧
    (matchSparseCountingSetM charEBA exUnbounded ['a', 'a']).time ≤
      18 * (2 + 1) * (exUnbounded.predCount + 1) ^ 2 * (2 + 1) := by
  have hflat : exUnbounded.IsFlat := by simp [IsFlat, countingHeight, exUnbounded]
  have hd : exUnbounded.IsDSparse 2 := by
    apply CRegex.example_two_sparse hflat
    intro c
    cases c with
    | inl u => cases u; exact Or.inr rfl
    | inr c' => cases c' with | inl e => exact e.elim | inr e => exact e.elim
  have hp1 := proposition_replicating charEBA hflat ['a', 'a']
  have ht1 := thm_sparse_matching_bound charEBA hd ['a', 'a']
  exact ⟨hd, hp1.1, ht1.2.1⟩

end Papers.arxiv_2606_26679
