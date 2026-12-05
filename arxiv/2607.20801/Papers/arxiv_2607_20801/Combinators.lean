module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20801.GradedMonad
import Mathlib.Tactic.Ring

/-!
# Soundness and Equational Laws for §3.4 Library Combinators

Proves grade-preservation, disjointness-existence, and denotational mass characterizations for
all derived `Imp` combinators in `pearl.tex` §3.4 (`foldmN`, `knightMap`, `knightN`, `intervalMap`,
`intervalN`, `mergeTagGrades`, `tagMap`, `tagN`, `foldN`, `scanN`).

## Main declarations

- `Papers.arxiv_2607_20801.isSortedGrade_of_mergeTagGrades`,
  `Papers.arxiv_2607_20801.mem_mergeTagGrades_iff`,
  `Papers.arxiv_2607_20801.exists_mergeTagGrades_of_nodup`,
  `Papers.arxiv_2607_20801.exists_mergeTagGrades_numberedTags`: grade well-formedness and
  existence of `mergeTagGrades` for distinct dot-free prefixes and numbered tags (`k ≤ 9`).
- `Papers.arxiv_2607_20801.totalMassOfImp_foldmN`,
  `Papers.arxiv_2607_20801.massOfImp_foldmN_succ`: unit-mass preservation and one-step
  recurrence for `foldmN`.
- `Papers.arxiv_2607_20801.totalMassOfImp_knightMap`,
  `Papers.arxiv_2607_20801.massOfImp_knightMap`,
  `Papers.arxiv_2607_20801.totalMassOfImp_intervalMap`,
  `Papers.arxiv_2607_20801.massOfImp_intervalMap`: product characterizations for `knightMap`,
  `knightN`, `intervalMap`, and `intervalN`.
- `Papers.arxiv_2607_20801.totalMassOfImp_tagMap`,
  `Papers.arxiv_2607_20801.massOfImp_tagMap`,
  `Papers.arxiv_2607_20801.totalMassOfImp_foldN`,
  `Papers.arxiv_2607_20801.massOfImp_foldN_eq`,
  `Papers.arxiv_2607_20801.massOfImp_foldN_two`,
  `Papers.arxiv_2607_20801.totalMassOfImp_scanN`,
  `Papers.arxiv_2607_20801.massOfImp_scanN_eq`: product and sequential-fold laws for `tagMap`,
  `tagN`, `foldN`, and `scanN`.

## Source correspondence

- `pearl.tex` §3.4 (`\label{sec:library-combinators}`, lines 660–687).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

private lemma list_map_snd_mul_sum {α : Type} (xs : List (α × ℝ)) (c : ℝ) :
    (xs.map fun p ↦ p.2 * c).sum = (xs.map Prod.snd).sum * c := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_mul_ite_eq {α : Type} [DecidableEq α]
    (xs : List (α × ℝ)) (x0 : α) (c : ℝ) :
    (xs.map fun p ↦ p.2 * (if p.1 = x0 then c else 0)).sum =
      (((xs.filter fun p ↦ decide (p.1 = x0)).map Prod.snd).sum) * c := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hpx : p.1 = x0
    · simp only [hpx, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      ring
    · simp only [hpx, ↓reduceIte, decide_false, Bool.false_eq_true, mul_zero, zero_add]
      exact ih

/-- `mergeTagGrades` preserves strict grade sorting. -/
theorem isSortedGrade_of_mergeTagGrades {g G : List KnightName} (hg : IsSortedGrade g)
    {ts : List KnightName} (h : mergeTagGrades ts g = some G) : IsSortedGrade G := by
  induction ts generalizing G with
  | nil =>
    rw [mergeTagGrades_nil, Option.some.injEq] at h
    subst h
    exact isSortedGrade_nil
  | cons t ts ih =>
    rw [mergeTagGrades_cons] at h
    cases hrest : mergeTagGrades ts g with
    | none => rw [hrest] at h; contradiction
    | some G' =>
      rw [hrest, Option.bind_some] at h
      exact isSortedGrade_of_mergeGrades (isSortedGrade_tagGrade t hg) (ih hrest) h

/-- Elements of a merged tag grade `mergeTagGrades ts g = some G` are precisely `tagName t n`
for `t ∈ ts` and `n ∈ g`. -/
theorem mem_mergeTagGrades_iff {g G ts : List KnightName}
    (h : mergeTagGrades ts g = some G) (k : KnightName) :
    k ∈ G ↔ ∃ t ∈ ts, ∃ n ∈ g, tagName t n = k := by
  induction ts generalizing G with
  | nil =>
    rw [mergeTagGrades_nil, Option.some.injEq] at h
    subst h
    simp
  | cons t ts ih =>
    rw [mergeTagGrades_cons] at h
    cases hrest : mergeTagGrades ts g with
    | none => rw [hrest] at h; contradiction
    | some G' =>
      rw [hrest, Option.bind_some] at h
      rw [mem_mergeGrades_iff h, mem_tagGrade_iff, ih hrest]
      constructor
      · rintro (⟨n, hn, rfl⟩ | ⟨t', ht', n, hn, rfl⟩)
        · exact ⟨t, List.mem_cons_self, n, hn, rfl⟩
        · exact ⟨t', List.mem_cons_of_mem t ht', n, hn, rfl⟩
      · rintro ⟨t', ht', n, hn, rfl⟩
        rcases List.mem_cons.mp ht' with rfl | ht''
        · exact Or.inl ⟨n, hn, rfl⟩
        · exact Or.inr ⟨t', ht'', n, hn, rfl⟩

/-- Distinct dot-free tag prefixes always merge cleanly over any strictly sorted grade `g`. -/
theorem exists_mergeTagGrades_of_nodup {g ts : List KnightName} (hg : IsSortedGrade g)
    (hnodup : ts.Nodup) (hdot : ∀ t ∈ ts, '.' ∉ t.toList) :
    ∃ G : List KnightName, mergeTagGrades ts g = some G := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    rw [List.nodup_cons] at hnodup
    rcases ih hnodup.2 (fun t' ht' ↦ hdot t' (List.mem_cons_of_mem t ht')) with ⟨G', hG'⟩
    have hsortG' : IsSortedGrade G' := isSortedGrade_of_mergeTagGrades hg hG'
    have hdisj : List.Disjoint (tagGrade t g) G' := by
      intro k hk1 hk2
      rw [mem_tagGrade_iff] at hk1
      rw [mem_mergeTagGrades_iff hG'] at hk2
      rcases hk1 with ⟨n1, _, rfl⟩
      rcases hk2 with ⟨t', ht', n2, _, heq⟩
      have ht_eq := ((tagName_eq_iff_of_not_dot
        (hdot t List.mem_cons_self) (hdot t' (List.mem_cons_of_mem t ht'))).mp heq.symm).1
      exact hnodup.1 (ht_eq ▸ ht')
    rcases (mergeGrades_some_iff_disjoint (isSortedGrade_tagGrade t hg) hsortG').mpr hdisj with
      ⟨G, hhead⟩
    exact ⟨G, by rw [mergeTagGrades_cons, hG', Option.bind_some, hhead]⟩

/-- For `k ≤ 9` and any dot-free prefix, `mergeTagGrades (numberedTags prefixName k) g` always
succeeds on any strictly sorted grade `g`. -/
theorem exists_mergeTagGrades_numberedTags (prefixName : KnightName)
    (hdot : '.' ∉ prefixName.toList) {k : ℕ} (hk : k ≤ 9) {g : List KnightName}
    (hg : IsSortedGrade g) :
    ∃ G : List KnightName, mergeTagGrades (numberedTags prefixName k) g = some G :=
  exists_mergeTagGrades_of_nodup hg (nodup_of_isSortedGrade (isSortedGrade_numberedTags _ hk))
    (not_dot_mem_numberedTags prefixName hdot hk)

/-- Total mass of `foldmN k step init` is `1` whenever every `step a` has unit total mass. -/
theorem totalMassOfImp_foldmN {α : Type} (k : ℕ) (step : α → Imp [] α) (init : α)
    (v : KnightValuation) (hstep : ∀ a : α, totalMassOfImp (step a) v = 1) :
    totalMassOfImp (foldmN k step init) v = 1 := by
  induction k generalizing init with
  | zero =>
    rw [foldmN_zero, totalMassOfImp_def, weightedOutcomes_impReturn]
    simp
  | succ k ih =>
    rw [foldmN_succ, totalMassOfImp_bind]
    have hmap : ((weightedOutcomes (step init) v).map fun p ↦
        p.2 * totalMassOfImp (foldmN k step p.1) v) =
        (weightedOutcomes (step init) v).map Prod.snd :=
      List.map_congr_left fun p _ ↦ by rw [ih p.1, mul_one]
    rw [hmap, ← totalMassOfImp_def, hstep init]

/-- One-step expansion of unnormalized mass for `foldmN (k + 1)`. -/
theorem massOfImp_foldmN_succ {α : Type} [DecidableEq α] (k : ℕ) (step : α → Imp [] α)
    (init : α) (v : KnightValuation) (b : α) :
    massOfImp (foldmN (k + 1) step init) v b =
      ((weightedOutcomes (step init) v).map
        fun p ↦ p.2 * massOfImp (foldmN k step p.1) v b).sum := by
  rw [foldmN_succ, massOfImp_bind]

/-- Total normalizing mass of `knightMap hsort` is `1` under every valuation. -/
theorem totalMassOfImp_knightMap {g : List KnightName} (hsort : IsSortedGrade g)
    (v : KnightValuation) :
    totalMassOfImp (knightMap hsort) v = 1 := by
  induction g with
  | nil =>
    rw [knightMap_nil, totalMassOfImp_def, weightedOutcomes_impReturn]
    simp
  | cons n ns ih =>
    have hns : IsSortedGrade ns :=
      (isSortedGrade_iff _).mpr (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2
    rw [knightMap_cons, totalMassOfImp_bind]
    simp only [knight_def, weightedOutcomes_impKnight, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, one_mul, add_zero, totalMassOfImp_bind]
    have hret : ∀ bs : List Bool, totalMassOfImp (Imp.impReturn (v n :: bs)) v = 1 :=
      fun bs ↦ by simp [totalMassOfImp_def]
    simp only [hret, mul_one]
    have hih := ih hns
    rwa [totalMassOfImp_def] at hih

/-- `knightMap hsort` assigns deterministic unit mass to `g.map v` (`§3.4`). -/
theorem massOfImp_knightMap {g : List KnightName} (hsort : IsSortedGrade g)
    (v : KnightValuation) (bs : List Bool) :
    massOfImp (knightMap hsort) v bs = if bs = g.map v then 1 else 0 := by
  induction g generalizing bs with
  | nil =>
    rw [knightMap_nil, List.map_nil, massOfImp_impReturn]
    simp [eq_comm]
  | cons n ns ih =>
    have hns : IsSortedGrade ns :=
      (isSortedGrade_iff _).mpr (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2
    rw [knightMap_cons, massOfImp_bind]
    simp only [knight_def, weightedOutcomes_impKnight, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, one_mul, add_zero, massOfImp_bind]
    cases bs with
    | nil =>
      simp only [reduceCtorEq, ↓reduceIte, massOfImp_impReturn, mul_zero]
      simp
    | cons b0 bs0 =>
      simp only [massOfImp_impReturn, List.cons.injEq]
      by_cases hb : v n = b0
      · have hsimp : (weightedOutcomes (knightMap hns) v).map (fun p ↦
            p.2 * (if v n = b0 ∧ p.1 = bs0 then (1 : ℝ) else 0)) =
            (weightedOutcomes (knightMap hns) v).map (fun p ↦
              p.2 * massOfImp (Imp.impReturn p.1) v bs0) :=
          List.map_congr_left fun p _ ↦ by
            simp only [hb, true_and, massOfImp_impReturn]
        rw [hsimp, ← massOfImp_bind (mergeGrades_nil_right ns),
          massOfImp_bind_return_right, ih hns bs0]
        simp [hb.symm]
      · have hzero : (weightedOutcomes (knightMap hns) v).map (fun p ↦
            p.2 * (if v n = b0 ∧ p.1 = bs0 then (1 : ℝ) else 0)) =
            (weightedOutcomes (knightMap hns) v).map fun _ ↦ (0 : ℝ) :=
          List.map_congr_left fun p _ ↦ by simp [hb]
        rw [hzero, List.sum_map_zero]
        have hne : b0 ≠ v n := Ne.symm hb
        simp [hne]

/-- Total mass of `knightN` is `1` under every valuation (`§3.4`). -/
theorem totalMassOfImp_knightN (prefixName : KnightName) (k : ℕ)
    (hsort : IsSortedGrade (numberedNames prefixName k)) (v : KnightValuation) :
    totalMassOfImp (knightN prefixName k hsort) v = 1 := by
  rw [knightN_def]
  exact totalMassOfImp_knightMap hsort v

/-- Unnormalized probability mass of `knightN` (`§3.4`). -/
theorem massOfImp_knightN (prefixName : KnightName) (k : ℕ)
    (hsort : IsSortedGrade (numberedNames prefixName k)) (v : KnightValuation)
    (bs : List Bool) :
    massOfImp (knightN prefixName k hsort) v bs =
      if bs = (numberedNames prefixName k).map v then 1 else 0 := by
  rw [knightN_def]
  exact massOfImp_knightMap hsort v bs

/-- Total mass of `intervalMap hsort lo hi` is `1` under every valuation (`§3.4`). -/
theorem totalMassOfImp_intervalMap {g : List KnightName} (hsort : IsSortedGrade g)
    (lo hi : ℝ) (v : KnightValuation) :
    totalMassOfImp (intervalMap hsort lo hi) v = 1 := by
  induction g with
  | nil =>
    rw [intervalMap_nil, totalMassOfImp_def, weightedOutcomes_impReturn]
    simp
  | cons n ns ih =>
    have hns : IsSortedGrade ns :=
      (isSortedGrade_iff _).mpr (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2
    rw [intervalMap_cons, totalMassOfImp_bind]
    have htail : ∀ b : Bool,
        totalMassOfImp (Imp.impBind (mergeGrades_nil_right ns)
          (intervalMap hns lo hi) fun bs ↦ Imp.impReturn (b :: bs)) v = 1 := by
      intro b
      rw [totalMassOfImp_bind]
      have hret : ∀ bs : List Bool, totalMassOfImp (Imp.impReturn (b :: bs)) v = 1 :=
        fun bs ↦ by simp [totalMassOfImp_def]
      simp only [hret, mul_one]
      have hih := ih hns
      rwa [totalMassOfImp_def] at hih
    simp only [htail, mul_one, ← totalMassOfImp_def]
    simp [totalMassOfImp_def, interval_def, weightedOutcomes_impBind, weightedOutcomes_impKnight,
      weightedOutcomes_impFlip]

/-- Exact product formula for `massOfImp (intervalMap hsort lo hi) v bs` (`§3.4`). -/
theorem massOfImp_intervalMap {g : List KnightName} (hsort : IsSortedGrade g)
    (lo hi : ℝ) (v : KnightValuation) (bs : List Bool) :
    massOfImp (intervalMap hsort lo hi) v bs =
      if bs.length = g.length then
        ((g.zip bs).map fun nb ↦
          if nb.2 then clamp01 (if v nb.1 then hi else lo)
          else 1 - clamp01 (if v nb.1 then hi else lo)).prod
      else 0 := by
  induction g generalizing bs with
  | nil =>
    rw [intervalMap_nil, List.length_nil, massOfImp_impReturn]
    cases bs <;> simp
  | cons n ns ih =>
    have hns : IsSortedGrade ns :=
      (isSortedGrade_iff _).mpr (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2
    rw [intervalMap_cons, massOfImp_bind]
    simp only [interval_def, weightedOutcomes_impBind, weightedOutcomes_impKnight,
      weightedOutcomes_impFlip, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, one_mul, List.sum_cons, List.sum_nil, add_zero]
    cases bs with
    | nil =>
      simp only [massOfImp_bind, massOfImp_impReturn, reduceCtorEq, ↓reduceIte, mul_zero,
        List.length_nil, List.length_cons, Nat.zero_ne_add_one]
      simp
    | cons b0 bs0 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
        List.map_cons, List.prod_cons]
      have hbranch : ∀ b : Bool,
          massOfImp (Imp.impBind (mergeGrades_nil_right ns) (intervalMap hns lo hi)
            fun bs' ↦ Imp.impReturn (b :: bs')) v (b0 :: bs0) =
          if b = b0 then massOfImp (intervalMap hns lo hi) v bs0 else 0 := by
        intro b
        rw [massOfImp_bind]
        simp only [massOfImp_impReturn, List.cons.injEq]
        by_cases hb : b = b0
        · simp only [hb, true_and, ↓reduceIte]
          have hsub : (weightedOutcomes (intervalMap hns lo hi) v).map
              (fun p ↦ p.2 * (if p.1 = bs0 then (1 : ℝ) else 0)) =
              (weightedOutcomes (intervalMap hns lo hi) v).map
                (fun p ↦ p.2 * massOfImp (Imp.impReturn p.1) v bs0) :=
            List.map_congr_left fun p _ ↦ by simp [massOfImp_impReturn]
          rw [hsub, ← massOfImp_bind (mergeGrades_nil_right ns), massOfImp_bind_return_right]
        · have hsub : (weightedOutcomes (intervalMap hns lo hi) v).map
              (fun p ↦ p.2 * (if b = b0 ∧ p.1 = bs0 then (1 : ℝ) else 0)) =
              (weightedOutcomes (intervalMap hns lo hi) v).map fun _ ↦ (0 : ℝ) :=
            List.map_congr_left fun p _ ↦ by simp [hb]
          rw [hsub, List.sum_map_zero]
          simp [hb]
      rw [hbranch true, hbranch false, ih hns bs0]
      cases b0 <;> simp

/-- Total mass of `intervalN` is `1` under every valuation (`§3.4`). -/
theorem totalMassOfImp_intervalN (prefixName : KnightName) (k : ℕ) (lo hi : ℝ)
    (hsort : IsSortedGrade (numberedNames prefixName k)) (v : KnightValuation) :
    totalMassOfImp (intervalN prefixName k lo hi hsort) v = 1 := by
  rw [intervalN_def]
  exact totalMassOfImp_intervalMap hsort lo hi v

/-- Unnormalized probability mass of `intervalN` (`§3.4`). -/
theorem massOfImp_intervalN (prefixName : KnightName) (k : ℕ) (lo hi : ℝ)
    (hsort : IsSortedGrade (numberedNames prefixName k)) (v : KnightValuation)
    (bs : List Bool) :
    massOfImp (intervalN prefixName k lo hi hsort) v bs =
      if bs.length = (numberedNames prefixName k).length then
        (((numberedNames prefixName k).zip bs).map fun nb ↦
          if nb.2 then clamp01 (if v nb.1 then hi else lo)
          else 1 - clamp01 (if v nb.1 then hi else lo)).prod
      else 0 := by
  rw [intervalN_def]
  exact massOfImp_intervalMap hsort lo hi v bs

/-- Total mass of `tagMap ts m h` factors as the product of total masses under each tag (`§3.4`).
-/
theorem totalMassOfImp_tagMap {α : Type} {g G : List KnightName} (ts : List KnightName)
    (m : Imp g α) (h : mergeTagGrades ts g = some G) (v : KnightValuation) :
    totalMassOfImp (tagMap ts m h) v =
      (ts.map fun t ↦ totalMassOfImp m (fun n ↦ v (tagName t n))).prod := by
  induction ts generalizing G with
  | nil =>
    have hG : G = [] := (Option.some.inj h).symm
    subst hG
    rw [tagMap_nil, totalMassOfImp_def, weightedOutcomes_impReturn]
    simp
  | cons t ts ih =>
    have h' := h
    rw [mergeTagGrades_cons] at h'
    cases hrest : mergeTagGrades ts g with
    | none => rw [hrest] at h'; contradiction
    | some G' =>
      rw [hrest, Option.bind_some] at h'
      rw [tagMap_cons t ts m h hrest h', totalMassOfImp_bind]
      have htail : ∀ x : α,
          totalMassOfImp (Imp.impBind (mergeGrades_nil_right G') (tagMap ts m hrest)
            fun xs ↦ Imp.impReturn (x :: xs)) v =
          totalMassOfImp (tagMap ts m hrest) v := by
        intro x
        rw [totalMassOfImp_bind, totalMassOfImp_def]
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        simp [totalMassOfImp_def]
      simp only [htail, ih hrest]
      rw [list_map_snd_mul_sum, ← totalMassOfImp_def, tag_def, totalMassOfImp_impTag,
        List.map_cons, List.prod_cons]

/-- Unnormalized probability mass of `tagMap ts m h` factors across tagged outcomes (`§3.4`). -/
theorem massOfImp_tagMap {α : Type} [DecidableEq α] {g G : List KnightName}
    (ts : List KnightName) (m : Imp g α) (h : mergeTagGrades ts g = some G)
    (v : KnightValuation) (xs : List α) :
    massOfImp (tagMap ts m h) v xs =
      if xs.length = ts.length then
        ((ts.zip xs).map fun tx ↦ massOfImp m (fun n ↦ v (tagName tx.1 n)) tx.2).prod
      else 0 := by
  induction ts generalizing G xs with
  | nil =>
    have hG : G = [] := (Option.some.inj h).symm
    subst hG
    rw [tagMap_nil, List.length_nil, massOfImp_impReturn]
    cases xs <;> simp
  | cons t ts ih =>
    have h' := h
    rw [mergeTagGrades_cons] at h'
    cases hrest : mergeTagGrades ts g with
    | none => rw [hrest] at h'; contradiction
    | some G' =>
      rw [hrest, Option.bind_some] at h'
      rw [tagMap_cons t ts m h hrest h', massOfImp_bind]
      cases xs with
      | nil =>
        simp only [massOfImp_bind, massOfImp_impReturn, reduceCtorEq, ↓reduceIte, mul_zero,
          List.length_nil, List.length_cons, Nat.zero_ne_add_one]
        simp
      | cons x0 xs0 =>
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
          List.map_cons, List.prod_cons]
        have hinner : ∀ x : α,
            massOfImp (Imp.impBind (mergeGrades_nil_right G') (tagMap ts m hrest)
              fun xs' ↦ Imp.impReturn (x :: xs')) v (x0 :: xs0) =
            if x = x0 then massOfImp (tagMap ts m hrest) v xs0 else 0 := by
          intro x
          rw [massOfImp_bind]
          simp only [massOfImp_impReturn, List.cons.injEq]
          by_cases hx : x = x0
          · simp only [hx, true_and, ↓reduceIte]
            have hsub : (weightedOutcomes (tagMap ts m hrest) v).map
                (fun p ↦ p.2 * (if p.1 = xs0 then (1 : ℝ) else 0)) =
                (weightedOutcomes (tagMap ts m hrest) v).map
                  (fun p ↦ p.2 * massOfImp (Imp.impReturn p.1) v xs0) :=
              List.map_congr_left fun p _ ↦ by simp [massOfImp_impReturn]
            rw [hsub, ← massOfImp_bind (mergeGrades_nil_right G'),
              massOfImp_bind_return_right]
          · have hsub : (weightedOutcomes (tagMap ts m hrest) v).map
                (fun p ↦ p.2 * (if x = x0 ∧ p.1 = xs0 then (1 : ℝ) else 0)) =
                (weightedOutcomes (tagMap ts m hrest) v).map fun _ ↦ (0 : ℝ) :=
              List.map_congr_left fun p _ ↦ by simp [hx]
            rw [hsub, List.sum_map_zero]
            simp [hx]
        simp only [hinner]
        rw [list_map_mul_ite_eq, ← massOfImp_def, tag_def, massOfImp_impTag, ih hrest xs0]
        by_cases hlen : xs0.length = ts.length <;> simp [hlen]

/-- Total mass of `tagN` factors over the `k` numbered tags (`§3.4`). -/
theorem totalMassOfImp_tagN {α : Type} {g G : List KnightName} (prefixName : KnightName)
    (k : ℕ) (m : Imp g α) (h : mergeTagGrades (numberedTags prefixName k) g = some G)
    (v : KnightValuation) :
    totalMassOfImp (tagN prefixName k m h) v =
      ((numberedTags prefixName k).map
        fun t ↦ totalMassOfImp m (fun n ↦ v (tagName t n))).prod := by
  rw [tagN_def]
  exact totalMassOfImp_tagMap (numberedTags prefixName k) m h v

/-- Unnormalized probability mass of `tagN` (`§3.4`). -/
theorem massOfImp_tagN {α : Type} [DecidableEq α] {g G : List KnightName}
    (prefixName : KnightName) (k : ℕ) (m : Imp g α)
    (h : mergeTagGrades (numberedTags prefixName k) g = some G)
    (v : KnightValuation) (xs : List α) :
    massOfImp (tagN prefixName k m h) v xs =
      if xs.length = (numberedTags prefixName k).length then
        (((numberedTags prefixName k).zip xs).map
          fun tx ↦ massOfImp m (fun n ↦ v (tagName tx.1 n)) tx.2).prod
      else 0 := by
  rw [tagN_def]
  exact massOfImp_tagMap (numberedTags prefixName k) m h v xs

/-- Total mass of `foldN ts m init step h` matches `tagMap ts m h` (`§3.4`). -/
theorem totalMassOfImp_foldN {α σ : Type} {g G : List KnightName} (ts : List KnightName)
    (m : Imp g α) (init : σ) (step : σ → α → σ) (h : mergeTagGrades ts g = some G)
    (v : KnightValuation) :
    totalMassOfImp (foldN ts m init step h) v =
      (ts.map fun t ↦ totalMassOfImp m (fun n ↦ v (tagName t n))).prod := by
  rw [foldN_def, totalMassOfImp_bind]
  have hret : ∀ xs : List α, totalMassOfImp (Imp.impReturn (xs.foldl step init)) v = 1 :=
    fun xs ↦ by simp [totalMassOfImp_def]
  simp only [hret, mul_one, ← totalMassOfImp_def, totalMassOfImp_tagMap]

/-- Unnormalized mass characterization for `foldN` (`§3.4`). -/
theorem massOfImp_foldN_eq {α σ : Type} [DecidableEq σ] {g G : List KnightName}
    (ts : List KnightName) (m : Imp g α) (init : σ) (step : σ → α → σ)
    (h : mergeTagGrades ts g = some G) (v : KnightValuation) (s : σ) :
    massOfImp (foldN ts m init step h) v s =
      ((weightedOutcomes (tagMap ts m h) v).map
        fun p ↦ if p.1.foldl step init = s then p.2 else 0).sum := by
  rw [foldN_def, massOfImp_bind]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp [massOfImp_impReturn]

/-- Two-step expansion of `foldN [t₁, t₂]` matching manual sequential `bind` (`§3.4`). -/
theorem massOfImp_foldN_two {α σ : Type} [DecidableEq σ] {g G : List KnightName}
    (t₁ t₂ : KnightName) (m : Imp g α) (init : σ) (step : σ → α → σ)
    (h : mergeTagGrades [t₁, t₂] g = some G) (v : KnightValuation) (s : σ) :
    massOfImp (foldN [t₁, t₂] m init step h) v s =
      ((weightedOutcomes m (fun n ↦ v (tagName t₁ n))).map fun p₁ ↦
        p₁.2 * ((weightedOutcomes m (fun n ↦ v (tagName t₂ n))).map fun p₂ ↦
          if step (step init p₁.1) p₂.1 = s then p₂.2 else 0).sum).sum := by
  rw [massOfImp_foldN_eq]
  have h1 : mergeTagGrades [t₂] g = some (tagGrade t₂ g) := by
    simp [mergeTagGrades_cons, mergeTagGrades_nil]
  have h2 : mergeGrades (tagGrade t₁ g) (tagGrade t₂ g) = some G := by
    simpa [mergeTagGrades_cons, h1] using h
  rw [tagMap_cons t₁ [t₂] m h h1 h2]
  have h1' : mergeTagGrades ([] : List KnightName) g = some [] := rfl
  have h2' : mergeGrades (tagGrade t₂ g) [] = some (tagGrade t₂ g) := mergeGrades_nil_right _
  rw [tagMap_cons t₂ [] m h1 h1' h2', tagMap_nil]
  simp only [weightedOutcomes_impBind, weightedOutcomes_impReturn, tag_def, weightedOutcomes_impTag,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    mul_one, List.map_flatMap, List.foldl_cons]
  clear h h1 h2 h1' h2'
  induction weightedOutcomes m (fun n ↦ v (tagName t₁ n)) with
  | nil => simp
  | cons p₁ ps₁ ih₁ =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih₁]
    congr 1
    induction weightedOutcomes m (fun n ↦ v (tagName t₂ n)) with
    | nil => simp
    | cons p₂ ps₂ ih₂ =>
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.sum_append, List.map_cons, List.sum_cons, List.sum_nil, List.foldl_cons,
        List.foldl_nil, ih₂]
      by_cases hcond : step (step init p₁.1) p₂.1 = s <;> simp [hcond]; ring

/-- Total mass of `scanN ts m init step h` matches `tagMap ts m h` (`§3.4`). -/
theorem totalMassOfImp_scanN {α σ : Type} {g G : List KnightName} (ts : List KnightName)
    (m : Imp g α) (init : σ) (step : σ → α → σ) (h : mergeTagGrades ts g = some G)
    (v : KnightValuation) :
    totalMassOfImp (scanN ts m init step h) v =
      (ts.map fun t ↦ totalMassOfImp m (fun n ↦ v (tagName t n))).prod := by
  rw [scanN_def, totalMassOfImp_bind]
  have hret : ∀ xs : List α, totalMassOfImp (Imp.impReturn (xs.scanl step init)) v = 1 :=
    fun xs ↦ by simp [totalMassOfImp_def]
  simp only [hret, mul_one, ← totalMassOfImp_def, totalMassOfImp_tagMap]

/-- Unnormalized mass characterization for `scanN` (`§3.4`). -/
theorem massOfImp_scanN_eq {α σ : Type} [DecidableEq σ] {g G : List KnightName}
    (ts : List KnightName) (m : Imp g α) (init : σ) (step : σ → α → σ)
    (h : mergeTagGrades ts g = some G) (v : KnightValuation) (ss : List σ) :
    massOfImp (scanN ts m init step h) v ss =
      ((weightedOutcomes (tagMap ts m h) v).map
        fun p ↦ if p.1.scanl step init = ss then p.2 else 0).sum := by
  rw [scanN_def, massOfImp_bind]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp [massOfImp_impReturn]

end Papers.arxiv_2607_20801
