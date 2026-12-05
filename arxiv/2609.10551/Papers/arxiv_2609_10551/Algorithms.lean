module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md. Mahfujur Rahman, Alistair Barros, Raja Jurdak, Darshika Koggalahewa, "EVTradeMatch: A
Mobility-Aware Multi-Objective Matching Framework for EV--EV Energy Trading", arXiv:2609.10551v1,
https://arxiv.org/abs/2609.10551v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_10551.MilpFormulation

/-!
# Selection, Feasibility Repair, and Fitness Evaluation Algorithms for EVTradeMatch

Formalization of Section 4.7 (`\label{sec:pg-nsga2}`) Algorithms 2, 3, and 4 (Sections 4.7.2--4.7.4)
in Rahman--Barros--Jurdak--Koggalahewa (*EVTradeMatch: A Mobility-Aware Multi-Objective Matching
Framework for EV--EV Energy Trading*, arXiv:2609.10551):

1. **Algorithm 2 (`\label{alg:select-session}`)**: `ScoringMode`, `sessionUtility`, `slotUsage`,
   `feasibleCandidates`, `selectSession`, `constructInitialCandidateFromList`,
   `constructInitialCandidate`, utility optimality, and preservation of `IsSessionSetFeasible` and
   `IsMilpFeasible`.
2. **Algorithm 3 (`\label{alg:repair-feasibility}`, `\eqref{eq:repair-score}`)**: `repairScore`,
   `step1Filter`, `step2ConsumerRepair`, `step3ProviderRepair`, `step4CapacityRepair`,
   `repairFeasibility`, unconditional feasibility, idempotence, positive-capacity non-emptiness, and
   step-wise optimality.
3. **Algorithm 4 (`\label{alg:evaluate-fitness}`)**: `evalF1`--`evalF4`, `xUniq`, `violC6`,
   `violC4`, `violC5`, `violC1`--`violC3`, `totalViolation`, `FitnessRecord`, `evaluateFitness`,
   `totalViolation_eq_zero_iff`, `totalViolation_repairFeasibility`, and MILP equivalence.
4. **Non-vacuity witnesses**: `exampleRepair_witness` and `conflictRepair_witness`.

## Main declarations

- Tie-breaking & selection: `tripleTieLe`, `sessionTieLe`, `scoreDescLe`, `scoreSorted`,
  `bestByScore`, `topKByScore`, `selectBestPerFiber`.
- Algorithm 2: `ScoringMode`, `sessionUtility`, `slotUsage`, `feasibleCandidates`,
  `mem_feasibleCandidates_iff`, `selectSession`, `selectSession_eq_none_iff`,
  `selectSession_mem_feasibleCandidates`, `selectSession_optimal_utility`,
  `insert_selectSession_isSessionSetFeasible`, `constructInitialCandidate`,
  `constructInitialCandidate_isSessionSetFeasible`.
- Algorithm 3: `repairScore`, `step1Filter`, `step2ConsumerRepair`, `step3ProviderRepair`,
  `step4CapacityRepair`, `repairFeasibility`, `repairFeasibility_subset_step1`,
  `repairFeasibility_isSessionSetFeasible`, `repairFeasibility_isMilpFeasible`,
  `repairFeasibility_eq_of_isSessionSetFeasible`, `repairFeasibility_nonempty_of_pos_cap`,
  `step2ConsumerRepair_optimal`, `step3ProviderRepair_optimal`.
- Algorithm 4: `evalF1`--`evalF4`, `xUniq`, `violC6`, `violC4`, `violC5`, `violC1`--`violC3`,
  `totalViolation`, `FitnessRecord`, `evaluateFitness`, `totalViolation_eq_zero_iff`,
  `totalViolation_repairFeasibility`,
  `evalF1_eq_sessionSet_of_nodup`--`evalF4_eq_sessionSet_of_nodup`,
  `evalObjectives_eq_milp_of_nodup`.
- Witnesses: `exampleRepair_witness`, `conflictRepair_witness`.

## Source correspondence

* Section 4.7 (PG-NSGA-II, Sections 4.7.2–4.7.4): Algorithm 2 (`SelectSession`), Algorithm 3
  (`RepairFeasibility` and repair score), and Algorithm 4 (`EvaluateFitness`).
-/

@[expose] public section

namespace Papers.arxiv_2609_10551

/-! ### 1. Deterministic tie-breaking and score-ordered selection -/

section DeterministicSelection

/-- Lexicographic total order on `(j, k, t) : S × K × Fin T` breaking ties in `selectSession`. -/
def tripleTieLe {S K : Type*} {T : ℕ} [LinearOrder S] [LinearOrder K]
    (a b : S × K × Fin T) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))

lemma tripleTieLe_def {S K : Type*} {T : ℕ} [LinearOrder S] [LinearOrder K]
    (a b : S × K × Fin T) : tripleTieLe a b =
      (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))) := rfl

/-- Transitivity of `tripleTieLe`. -/
instance instIsTransTripleTieLe {S K : Type*} {T : ℕ} [LinearOrder S] [LinearOrder K] :
    IsTrans (S × K × Fin T) tripleTieLe where
  trans _ _ _ h1 h2 := by
    rcases h1 with a | ⟨e1, b | ⟨e2, c⟩⟩ <;> rcases h2 with a' | ⟨e1', b' | ⟨e2', c'⟩⟩ <;>
      first | exact Or.inl (a.trans a') | exact Or.inl (e1' ▸ a) | exact Or.inl (e1.symm ▸ a') |
        exact Or.inr ⟨e1.trans e1', Or.inl (b.trans b')⟩ |
        exact Or.inr ⟨e1.trans e1', Or.inl (e2' ▸ b)⟩ |
        exact Or.inr ⟨e1.trans e1', Or.inl (e2.symm ▸ b')⟩ |
        exact Or.inr ⟨e1.trans e1', Or.inr ⟨e2.trans e2', c.trans c'⟩⟩

/-- Antisymmetry of `tripleTieLe`. -/
instance instAntisymmTripleTieLe {S K : Type*} {T : ℕ} [LinearOrder S] [LinearOrder K] :
    Std.Antisymm (tripleTieLe (S := S) (K := K) (T := T)) where
  antisymm _ _ h1 h2 := by
    rcases h1 with a | ⟨e1, b | ⟨e2, c⟩⟩ <;> rcases h2 with a' | ⟨e1', b' | ⟨e2', c'⟩⟩ <;>
      first | exact absurd (a.trans a') (lt_irrefl _) |
        exact absurd a (by rw [e1']; exact lt_irrefl _) |
        exact absurd a' (by rw [e1]; exact lt_irrefl _) | exact absurd (b.trans b') (lt_irrefl _) |
        exact absurd b (by rw [e2']; exact lt_irrefl _) |
        exact absurd b' (by rw [e2]; exact lt_irrefl _) |
        exact Prod.ext e1 (Prod.ext e2 (le_antisymm c c'))

/-- Totality of `tripleTieLe`. -/
instance instTotalTripleTieLe {S K : Type*} {T : ℕ} [LinearOrder S] [LinearOrder K] :
    Std.Total (tripleTieLe (S := S) (K := K) (T := T)) where
  total a b := by
    rcases lt_trichotomy a.1 b.1 with h1 | e1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.2.1 b.2.1 with h2 | e2 | h2
      · exact Or.inl (Or.inr ⟨e1, Or.inl h2⟩)
      · rcases le_total a.2.2 b.2.2 with h3 | h3 <;>
          [exact Or.inl (Or.inr ⟨e1, Or.inr ⟨e2, h3⟩⟩);
           exact Or.inr (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, h3⟩⟩)]
      · exact Or.inr (Or.inr ⟨e1.symm, Or.inl h2⟩)
    · exact Or.inr (Or.inl h1)

/-- Lexicographic total order on `Session C S K T` breaking ties in `repairFeasibility`. -/
def sessionTieLe {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S] [LinearOrder K]
    (a b : Session C S K T) : Prop :=
  a.consumer < b.consumer ∨ (a.consumer = b.consumer ∧
    tripleTieLe (a.provider, a.wcp, a.slot) (b.provider, b.wcp, b.slot))

lemma sessionTieLe_def {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S] [LinearOrder K]
    (a b : Session C S K T) : sessionTieLe a b = (a.consumer < b.consumer ∨ (a.consumer =
      b.consumer ∧ tripleTieLe (a.provider, a.wcp, a.slot) (b.provider, b.wcp, b.slot))) := rfl

/-- Transitivity of `sessionTieLe`. -/
instance instIsTransSessionTieLe {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S]
    [LinearOrder K] : IsTrans (Session C S K T) sessionTieLe where
  trans _ _ _ h1 h2 := by
    rcases h1 with a | ⟨e1, b⟩ <;> rcases h2 with a' | ⟨e1', b'⟩ <;>
      first | exact Or.inl (a.trans a') | exact Or.inl (e1' ▸ a) | exact Or.inl (e1.symm ▸ a') |
        exact Or.inr ⟨e1.trans e1', IsTrans.trans _ _ _ b b'⟩

/-- Antisymmetry of `sessionTieLe`. -/
instance instAntisymmSessionTieLe {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S]
    [LinearOrder K] : Std.Antisymm (sessionTieLe (C := C) (S := S) (K := K) (T := T)) where
  antisymm _ _ h1 h2 := by
    rcases h1 with a | ⟨e1, b⟩ <;> rcases h2 with a' | ⟨e1', b'⟩ <;>
      first | exact absurd (a.trans a') (lt_irrefl _) |
        exact absurd a (by rw [e1']; exact lt_irrefl _) |
        exact absurd a' (by rw [e1]; exact lt_irrefl _) |
        (have ht := antisymm b b'; exact Session.ext e1 (congrArg Prod.fst ht)
          (congrArg (fun p ↦ p.2.1) ht) (congrArg (fun p ↦ p.2.2) ht))

/-- Totality of `sessionTieLe`. -/
instance instTotalSessionTieLe {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S]
    [LinearOrder K] : Std.Total (sessionTieLe (C := C) (S := S) (K := K) (T := T)) where
  total a b := by
    rcases lt_trichotomy a.consumer b.consumer with h1 | e1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases total_of tripleTieLe (a.provider, a.wcp, a.slot) (b.provider, b.wcp, b.slot) with
        h2 | h2 <;> [exact Or.inl (Or.inr ⟨e1, h2⟩); exact Or.inr (Or.inr ⟨e1.symm, h2⟩)]
    · exact Or.inr (Or.inl h1)

/-- Score-descending total order induced by `score : α → ℝ` and tie-breaker `tieLe`. -/
def scoreDescLe {α : Type*} (score : α → ℝ) (tieLe : α → α → Prop) (a b : α) : Prop :=
  score b < score a ∨ (score b = score a ∧ tieLe a b)

lemma scoreDescLe_def {α : Type*} (score : α → ℝ) (tieLe : α → α → Prop) (a b : α) :
    scoreDescLe score tieLe a b = (score b < score a ∨ (score b = score a ∧ tieLe a b)) := rfl

/-- Transitivity of `scoreDescLe`. -/
instance instIsTransScoreDescLe {α : Type*} (score : α → ℝ) (tieLe : α → α → Prop)
    [IsTrans α tieLe] : IsTrans α (scoreDescLe score tieLe) where
  trans a b c h1 h2 := by
    rcases h1 with x | ⟨e1, y⟩ <;> rcases h2 with x' | ⟨e1', y'⟩ <;>
      first | exact Or.inl (x'.trans x) | exact Or.inl (e1'.symm ▸ x) |
        exact Or.inl (e1 ▸ x') | exact Or.inr ⟨e1'.trans e1, IsTrans.trans a b c y y'⟩

/-- Antisymmetry of `scoreDescLe`. -/
instance instAntisymmScoreDescLe {α : Type*} (score : α → ℝ) (tieLe : α → α → Prop)
    [Std.Antisymm tieLe] : Std.Antisymm (scoreDescLe score tieLe) where
  antisymm _ _ h1 h2 := by
    rcases h1 with x | ⟨e1, y⟩ <;> rcases h2 with x' | ⟨e1', y'⟩ <;>
      first | exact absurd (x.trans x') (lt_irrefl _) |
        exact absurd x (by rw [e1']; exact lt_irrefl _) |
        exact absurd x' (by rw [e1]; exact lt_irrefl _) | exact antisymm y y'

/-- Totality of `scoreDescLe`. -/
instance instTotalScoreDescLe {α : Type*} (score : α → ℝ) (tieLe : α → α → Prop)
    [Std.Total tieLe] : Std.Total (scoreDescLe score tieLe) where
  total a b := by
    rcases lt_trichotomy (score b) (score a) with h | e | h
    · exact Or.inl (Or.inl h)
    · rcases total_of tieLe a b with hab | hba <;>
        [exact Or.inl (Or.inr ⟨e, hab⟩); exact Or.inr (Or.inr ⟨e.symm, hba⟩)]
    · exact Or.inr (Or.inl h)

section ScoreOps
variable {α : Type*} (score : α → ℝ) (tieLe : α → α → Prop)
  [IsTrans α tieLe] [Std.Antisymm tieLe] [Std.Total tieLe]

/-- Deterministic enumeration of `A : Finset α` sorted descending by `score`, ties by `tieLe`. -/
noncomputable def scoreSorted (A : Finset α) : List α := by
  classical exact A.sort (scoreDescLe score tieLe)
lemma scoreSorted_def (A : Finset α) :
    scoreSorted score tieLe A = (by classical exact A.sort (scoreDescLe score tieLe)) := rfl
private lemma mem_scoreSorted {A : Finset α} {a : α} :
    a ∈ scoreSorted score tieLe A ↔ a ∈ A := by
  classical rw [scoreSorted_def]; exact Finset.mem_sort _
private lemma length_scoreSorted (A : Finset α) : (scoreSorted score tieLe A).length = A.card := by
  classical rw [scoreSorted_def]; exact Finset.length_sort _
private lemma nodup_scoreSorted (A : Finset α) : (scoreSorted score tieLe A).Nodup := by
  classical rw [scoreSorted_def]; exact Finset.sort_nodup A _
private lemma pairwise_scoreSorted (A : Finset α) :
    (scoreSorted score tieLe A).Pairwise (scoreDescLe score tieLe) := by
  classical rw [scoreSorted_def]; exact Finset.pairwise_sort A _

/-- Deterministic highest-scoring element of `A : Finset α`, or `none` when `A = ∅`. -/
noncomputable def bestByScore (A : Finset α) : Option α := (scoreSorted score tieLe A).head?
lemma bestByScore_def (A : Finset α) :
    bestByScore score tieLe A = (scoreSorted score tieLe A).head? := rfl
private lemma bestByScore_eq_none_iff {A : Finset α} :
    bestByScore score tieLe A = none ↔ A = ∅ := by
  rw [bestByScore_def, List.head?_eq_none_iff, ← List.length_eq_zero_iff,
    length_scoreSorted, Finset.card_eq_zero]
private lemma bestByScore_mem {A : Finset α} {a : α} (h : bestByScore score tieLe A = some a) :
    a ∈ A := by
  obtain ⟨_, ht⟩ := List.head?_eq_some_iff.mp h
  exact (mem_scoreSorted score tieLe).mp (ht ▸ List.mem_cons_self)
private lemma bestByScore_optimal {A : Finset α} {a : α}
    (h : bestByScore score tieLe A = some a) : ∀ b ∈ A, score b ≤ score a := by
  intro b hb; obtain ⟨_, ht⟩ := List.head?_eq_some_iff.mp h
  have hp := pairwise_scoreSorted score tieLe A; rw [ht, List.pairwise_cons] at hp
  rcases List.mem_cons.mp (ht ▸ (mem_scoreSorted score tieLe).mpr hb) with rfl | hbt
  · exact le_rfl
  · rcases hp.1 b hbt with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]
private lemma bestByScore_singleton (a : α) : bestByScore score tieLe {a} = some a := by
  classical simp only [bestByScore_def, scoreSorted_def, Finset.sort_singleton, List.head?_cons]

/-- Deterministic subset of at most `k` highest-scoring elements of `A : Finset α`. -/
noncomputable def topKByScore (k : ℕ) (A : Finset α) : Finset α := by
  classical exact ((scoreSorted score tieLe A).take k).toFinset
lemma topKByScore_def (k : ℕ) (A : Finset α) :
    topKByScore score tieLe k A =
      (by classical exact ((scoreSorted score tieLe A).take k).toFinset) := rfl
private lemma topKByScore_subset (k : ℕ) (A : Finset α) :
    topKByScore score tieLe k A ⊆ A := by
  classical intro _ ha; rw [topKByScore_def, List.mem_toFinset] at ha
  exact (mem_scoreSorted score tieLe).mp (List.mem_of_mem_take ha)
private lemma card_topKByScore (k : ℕ) (A : Finset α) :
    (topKByScore score tieLe k A).card = min k A.card := by
  classical rw [topKByScore_def,
    List.toFinset_card_of_nodup ((nodup_scoreSorted score tieLe A).sublist (List.take_sublist k _)),
    List.length_take, length_scoreSorted]
private lemma topKByScore_eq_self_of_card_le {k : ℕ} {A : Finset α} (hk : A.card ≤ k) :
    topKByScore score tieLe k A = A := by
  classical refine Finset.eq_of_subset_of_card_le (topKByScore_subset score tieLe k A) ?_
  rw [card_topKByScore, min_eq_right hk]
private lemma topKByScore_optimal {k : ℕ} {A : Finset α} {a b : α}
    (ha : a ∈ topKByScore score tieLe k A) (hb : b ∈ A)
    (hb_not : b ∉ topKByScore score tieLe k A) : score b ≤ score a := by
  classical
  set L := scoreSorted score tieLe A; rw [topKByScore_def, List.mem_toFinset] at ha hb_not
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hi_k : i < min k L.length := by rwa [List.length_take] at hi
  rw [List.getElem_take]
  obtain ⟨j, hj_L, hj_eq⟩ := List.mem_iff_getElem.mp ((mem_scoreSorted score tieLe).mpr hb)
  have hij : i < j := by
    by_contra hji; push Not at hji
    have hj_k : j < (L.take k).length := by rw [List.length_take]; exact lt_of_le_of_lt hji hi_k
    have hmem : (L.take k)[j] ∈ L.take k := List.getElem_mem hj_k
    rw [List.getElem_take] at hmem; exact hb_not (hj_eq ▸ hmem)
  rw [← hj_eq]
  rcases (List.pairwise_iff_getElem.mp (pairwise_scoreSorted score tieLe A)) i j
      (lt_of_lt_of_le hi_k (min_le_right _ _)) hj_L hij with hlt | ⟨heq, _⟩ <;>
    [exact hlt.le; exact heq.le]

/-- Per-fiber best selection: retain the single `score`-maximizing element per `key` fiber. -/
noncomputable def selectBestPerFiber {κ : Type*} [DecidableEq α] [DecidableEq κ]
    (key : α → κ) (A : Finset α) : Finset α :=
  (A.image key).biUnion fun k ↦ (bestByScore score tieLe (A.filter (key · = k))).toFinset
lemma selectBestPerFiber_def {κ : Type*} [DecidableEq α] [DecidableEq κ]
    (key : α → κ) (A : Finset α) : selectBestPerFiber score tieLe key A =
      (A.image key).biUnion fun k ↦
        (bestByScore score tieLe (A.filter (key · = k))).toFinset := rfl
private lemma mem_selectBestPerFiber_iff {κ : Type*} [DecidableEq α] [DecidableEq κ]
    {key : α → κ} {A : Finset α} {a : α} : a ∈ selectBestPerFiber score tieLe key A ↔
      a ∈ A ∧ bestByScore score tieLe (A.filter (key · = key a)) = some a := by
  rw [selectBestPerFiber_def, Finset.mem_biUnion]; constructor
  · rintro ⟨_, -, ha⟩; rw [Option.mem_toFinset] at ha
    have hm := Finset.mem_filter.mp (bestByScore_mem _ _ ha); exact ⟨hm.1, hm.2.symm ▸ ha⟩
  · rintro ⟨haA, hb⟩; exact ⟨key a, Finset.mem_image_of_mem _ haA, Option.mem_toFinset.mpr hb⟩
private lemma selectBestPerFiber_subset {κ : Type*} [DecidableEq α] [DecidableEq κ]
    (key : α → κ) (A : Finset α) : selectBestPerFiber score tieLe key A ⊆ A :=
  fun _ ha ↦ ((mem_selectBestPerFiber_iff score tieLe).mp ha).1
private lemma selectBestPerFiber_card_le_one {κ : Type*} [DecidableEq α] [DecidableEq κ]
    (key : α → κ) (A : Finset α) (k : κ) :
    ((selectBestPerFiber score tieLe key A).filter (key · = k)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ ?_
  obtain ⟨ha₁', hk₁⟩ := Finset.mem_filter.mp ha₁; obtain ⟨ha₂', hk₂⟩ := Finset.mem_filter.mp ha₂
  have h1 := ((mem_selectBestPerFiber_iff score tieLe).mp ha₁').2
  have h2 := ((mem_selectBestPerFiber_iff score tieLe).mp ha₂').2
  rw [hk₁] at h1; rw [hk₂] at h2; exact Option.some.inj (h1.symm.trans h2)
private lemma selectBestPerFiber_eq_self {κ : Type*} [DecidableEq α] [DecidableEq κ]
    {key : α → κ} {A : Finset α} (hc : ∀ k : κ, (A.filter (key · = k)).card ≤ 1) :
    selectBestPerFiber score tieLe key A = A := by
  refine Finset.Subset.antisymm (selectBestPerFiber_subset score tieLe key A) fun a ha ↦ ?_
  rw [mem_selectBestPerFiber_iff]
  have hf : A.filter (key · = key a) = {a} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨ha, rfl⟩,
      fun b hb ↦ Finset.card_le_one.mp (hc (key a)) b hb a (Finset.mem_filter.mpr ⟨ha, rfl⟩)⟩
  refine ⟨ha, ?_⟩; rw [hf]; exact bestByScore_singleton _ _ a
private lemma selectBestPerFiber_nonempty {κ : Type*} [DecidableEq α] [DecidableEq κ]
    {key : α → κ} {A : Finset α} (hne : A.Nonempty) :
    (selectBestPerFiber score tieLe key A).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hne
  have hne_f : (A.filter (key · = key a₀)).Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
  cases hb : bestByScore score tieLe (A.filter (key · = key a₀)) with
  | none => exact False.elim (hne_f.ne_empty ((bestByScore_eq_none_iff _ _).mp hb))
  | some a =>
    have hm := Finset.mem_filter.mp (bestByScore_mem _ _ hb)
    exact ⟨a, (mem_selectBestPerFiber_iff score tieLe).mpr ⟨hm.1, hm.2.symm ▸ hb⟩⟩
private lemma mem_selectBestPerFiber_of_unique {κ : Type*} [DecidableEq α] [DecidableEq κ]
    {key : α → κ} {A : Finset α} {a : α} (ha : a ∈ A)
    (hu : ∀ b ∈ A, key b = key a → b = a) : a ∈ selectBestPerFiber score tieLe key A := by
  rw [mem_selectBestPerFiber_iff]; refine ⟨ha, ?_⟩
  have hf : A.filter (key · = key a) = {a} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨ha, rfl⟩,
      fun b hb ↦ hu b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2⟩
  rw [hf]; exact bestByScore_singleton _ _ a

end ScoreOps
end DeterministicSelection

/-! ### 2. Algorithm 2: Feasible Session Selection (`\label{alg:select-session}`) -/

section Algorithm2SelectSession

/-- Scoring mode selecting the prediction-guided utility function during session selection. -/
inductive ScoringMode | suitability | energy | hybrid
  deriving DecidableEq, Repr

section SessionUtility
variable {C S K : Type*} {T : ℕ}

/-- Prediction-guided session utility `π(s)` combining suitability, energy, and tie noise. -/
noncomputable def sessionUtility (inst : TradingInstance C S K T) (mode : ScoringMode)
    (eMax : ℝ) (eps : Session C S K T → ℝ) (s : Session C S K T) : ℝ :=
  match mode with
  | .suitability => inst.pairSuit s.consumer s.provider s.wcp + eps s
  | .energy => inst.maxTransfer s.consumer s.provider s.wcp + eps s
  | .hybrid => 0.4 * inst.pairSuit s.consumer s.provider s.wcp +
      0.6 * inst.maxTransfer s.consumer s.provider s.wcp / eMax + eps s
lemma sessionUtility_def (inst : TradingInstance C S K T) (mode : ScoringMode) (eMax : ℝ)
    (eps : Session C S K T → ℝ) (s : Session C S K T) :
    sessionUtility inst mode eMax eps s = match mode with
      | .suitability => inst.pairSuit s.consumer s.provider s.wcp + eps s
      | .energy => inst.maxTransfer s.consumer s.provider s.wcp + eps s
      | .hybrid => 0.4 * inst.pairSuit s.consumer s.provider s.wcp +
          0.6 * inst.maxTransfer s.consumer s.provider s.wcp / eMax + eps s := rfl
@[simp, grind =] lemma sessionUtility_suitability (inst : TradingInstance C S K T) (eMax : ℝ)
    (eps : Session C S K T → ℝ) (s : Session C S K T) :
    sessionUtility inst .suitability eMax eps s =
      inst.pairSuit s.consumer s.provider s.wcp + eps s := rfl
@[simp, grind =] lemma sessionUtility_energy (inst : TradingInstance C S K T) (eMax : ℝ)
    (eps : Session C S K T → ℝ) (s : Session C S K T) :
    sessionUtility inst .energy eMax eps s =
      inst.maxTransfer s.consumer s.provider s.wcp + eps s := rfl
@[simp, grind =] lemma sessionUtility_hybrid (inst : TradingInstance C S K T) (eMax : ℝ)
    (eps : Session C S K T → ℝ) (s : Session C S K T) :
    sessionUtility inst .hybrid eMax eps s = 0.4 * inst.pairSuit s.consumer s.provider s.wcp +
      0.6 * inst.maxTransfer s.consumer s.provider s.wcp / eMax + eps s := rfl

/-- Current WCP-slot usage `u_{kt}`: number of sessions in `M` assigned to `(k, t)`. -/
def slotUsage [DecidableEq K] (M : Finset (Session C S K T)) (k : K) (t : Fin T) : ℕ :=
  (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card
lemma slotUsage_def [DecidableEq K] (M : Finset (Session C S K T)) (k : K) (t : Fin T) :
    slotUsage M k t = (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card := rfl
@[simp, grind =] lemma slotUsage_empty [DecidableEq K] (k : K) (t : Fin T) :
    slotUsage (∅ : Finset (Session C S K T)) k t = 0 := by simp [slotUsage_def]
lemma slotUsage_insert_of_eq [DecidableEq C] [DecidableEq S] [DecidableEq K]
    {M : Finset (Session C S K T)} {s : Session C S K T} (hs : s ∉ M) :
    slotUsage (insert s M) s.wcp s.slot = slotUsage M s.wcp s.slot + 1 := by
  rw [slotUsage_def, slotUsage_def, Finset.filter_insert, ite_eq_left ⟨rfl, rfl⟩,
    Finset.card_insert_of_notMem (fun h ↦ hs (Finset.mem_filter.mp h).1)]
lemma slotUsage_insert_of_ne [DecidableEq C] [DecidableEq S] [DecidableEq K]
    {M : Finset (Session C S K T)} {s : Session C S K T} {k : K} {t : Fin T}
    (hne : s.wcp ≠ k ∨ s.slot ≠ t) : slotUsage (insert s M) k t = slotUsage M k t := by
  rw [slotUsage_def, slotUsage_def, Finset.filter_insert,
    ite_eq_right (fun h ↦ hne.elim (fun hk ↦ absurd h.1 hk) (fun ht ↦ absurd h.2 ht))]

/-- Feasible candidate set `\mathcal{F}_i` of `(j, k, t)` triples for consumer `i` under `M`. -/
noncomputable def feasibleCandidates [Fintype S] [Fintype K] [DecidableEq K]
    (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) (i : C) :
    Finset (S × K × Fin T) := by
  classical
  exact if ∃ s ∈ M, s.consumer = i then ∅ else Finset.univ.filter fun p ↦
    inst.spatialIndC i p.2.1 = 1 ∧ inst.spatialIndS p.1 p.2.1 = 1 ∧
      (∀ s ∈ M, s.provider ≠ p.1) ∧ inst.temporalInd i p.1 p.2.1 p.2.2 = 1 ∧
      slotUsage M p.2.1 p.2.2 < inst.cap p.2.1 p.2.2
lemma feasibleCandidates_def [Fintype S] [Fintype K] [DecidableEq K]
    (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) (i : C) :
    feasibleCandidates inst M i = (by
      classical
      exact if ∃ s ∈ M, s.consumer = i then ∅ else Finset.univ.filter fun p ↦
        inst.spatialIndC i p.2.1 = 1 ∧ inst.spatialIndS p.1 p.2.1 = 1 ∧
          (∀ s ∈ M, s.provider ≠ p.1) ∧ inst.temporalInd i p.1 p.2.1 p.2.2 = 1 ∧
          slotUsage M p.2.1 p.2.2 < inst.cap p.2.1 p.2.2) := rfl

/-- Exact membership characterization for `feasibleCandidates inst M i`. -/
@[simp, grind =] theorem mem_feasibleCandidates_iff [Fintype S] [Fintype K] [DecidableEq K]
    (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) (i : C)
    (p : S × K × Fin T) :
    p ∈ feasibleCandidates inst M i ↔ (∀ s ∈ M, s.consumer ≠ i) ∧
      (∀ s ∈ M, s.provider ≠ p.1) ∧ inst.spatialIndC i p.2.1 = 1 ∧
      inst.spatialIndS p.1 p.2.1 = 1 ∧ inst.temporalInd i p.1 p.2.1 p.2.2 = 1 ∧
      slotUsage M p.2.1 p.2.2 < inst.cap p.2.1 p.2.2 := by
  classical rw [feasibleCandidates_def]
  by_cases hi : ∃ s ∈ M, s.consumer = i
  · rw [ite_eq_left hi]; simp only [Finset.notMem_empty, false_iff, not_and]
    intro hno; obtain ⟨s, hs, hsi⟩ := hi; exact absurd hsi (hno s hs)
  · rw [ite_eq_right hi]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; push Not at hi
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨hi, h3, h1, h2, h4, h5⟩,
      fun ⟨_, h2, h3, h4, h5, h6⟩ ↦ ⟨h3, h4, h2, h5, h6⟩⟩

/-- Every triple in `feasibleCandidates inst M i` induces a session in `feasibleUniverse inst`. -/
theorem mem_feasibleUniverse_of_mem_feasibleCandidates [Fintype C] [Fintype S] [Fintype K]
    [DecidableEq K] {inst : TradingInstance C S K T} {M : Finset (Session C S K T)} {i : C}
    {p : S × K × Fin T} (hp : p ∈ feasibleCandidates inst M i) :
    (⟨i, p.1, p.2.1, p.2.2⟩ : Session C S K T) ∈ feasibleUniverse inst := by
  rw [mem_feasibleCandidates_iff] at hp; rw [mem_feasibleUniverse_iff]
  exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩

/-- Feasible session selection: selects a feasible `(j, k, t)` maximizing `sessionUtility` with
tie-breaking `tripleTieLe`, or `none` if `feasibleCandidates` is empty. -/
noncomputable def selectSession [Fintype S] [Fintype K] [LinearOrder S] [LinearOrder K]
    (inst : TradingInstance C S K T) (mode : ScoringMode) (eMax : ℝ)
    (eps : Session C S K T → ℝ) (M : Finset (Session C S K T)) (i : C) :
    Option (S × K × Fin T) :=
  bestByScore (fun p ↦ sessionUtility inst mode eMax eps ⟨i, p.1, p.2.1, p.2.2⟩)
    tripleTieLe (feasibleCandidates inst M i)
lemma selectSession_def [Fintype S] [Fintype K] [LinearOrder S] [LinearOrder K]
    (inst : TradingInstance C S K T) (mode : ScoringMode) (eMax : ℝ)
    (eps : Session C S K T → ℝ) (M : Finset (Session C S K T)) (i : C) :
    selectSession inst mode eMax eps M i =
      bestByScore (fun p ↦ sessionUtility inst mode eMax eps ⟨i, p.1, p.2.1, p.2.2⟩)
        tripleTieLe (feasibleCandidates inst M i) := rfl

/-- `selectSession` returns `none` if and only if `feasibleCandidates inst M i = ∅`. -/
theorem selectSession_eq_none_iff [Fintype S] [Fintype K] [LinearOrder S] [LinearOrder K]
    (inst : TradingInstance C S K T) (mode : ScoringMode) (eMax : ℝ)
    (eps : Session C S K T → ℝ) (M : Finset (Session C S K T)) (i : C) :
    selectSession inst mode eMax eps M i = none ↔ feasibleCandidates inst M i = ∅ :=
  bestByScore_eq_none_iff _ _

/-- Every triple returned by `selectSession` belongs to `feasibleCandidates inst M i`. -/
theorem selectSession_mem_feasibleCandidates [Fintype S] [Fintype K] [LinearOrder S]
    [LinearOrder K] {inst : TradingInstance C S K T} {mode : ScoringMode} {eMax : ℝ}
    {eps : Session C S K T → ℝ} {M : Finset (Session C S K T)} {i : C} {p : S × K × Fin T}
    (hp : selectSession inst mode eMax eps M i = some p) : p ∈ feasibleCandidates inst M i :=
  bestByScore_mem _ _ hp

/-- The triple returned by `selectSession` maximizes `sessionUtility` over
`feasibleCandidates inst M i`. -/
theorem selectSession_optimal_utility [Fintype S] [Fintype K] [LinearOrder S] [LinearOrder K]
    {inst : TradingInstance C S K T} {mode : ScoringMode} {eMax : ℝ}
    {eps : Session C S K T → ℝ} {M : Finset (Session C S K T)} {i : C} {p : S × K × Fin T}
    (hp : selectSession inst mode eMax eps M i = some p) :
    ∀ q ∈ feasibleCandidates inst M i,
      sessionUtility inst mode eMax eps ⟨i, q.1, q.2.1, q.2.2⟩ ≤
        sessionUtility inst mode eMax eps ⟨i, p.1, p.2.1, p.2.2⟩ :=
  bestByScore_optimal _ _ hp

/-- Inserting the session selected by `selectSession` into a feasible set `M` preserves both
`IsSessionSetFeasible` and `IsMilpFeasible` of `sessionIndicator`. -/
theorem insert_selectSession_isSessionSetFeasible [Fintype C] [Fintype S] [Fintype K]
    [DecidableEq C] [LinearOrder S] [LinearOrder K] {inst : TradingInstance C S K T}
    {mode : ScoringMode} {eMax : ℝ} {eps : Session C S K T → ℝ}
    {M : Finset (Session C S K T)} {i : C} {p : S × K × Fin T}
    (hM : IsSessionSetFeasible inst M) (hp : selectSession inst mode eMax eps M i = some p) :
    IsSessionSetFeasible inst (insert ⟨i, p.1, p.2.1, p.2.2⟩ M) ∧
      IsMilpFeasible inst (sessionIndicator (insert ⟨i, p.1, p.2.1, p.2.2⟩ M)) := by
  have hc := selectSession_mem_feasibleCandidates hp
  have hm := (mem_feasibleCandidates_iff inst M i p).mp hc
  set s₀ : Session C S K T := ⟨i, p.1, p.2.1, p.2.2⟩
  have hfeas : IsSessionSetFeasible inst (insert s₀ M) := by
    refine ⟨Finset.insert_subset_iff.mpr
      ⟨mem_feasibleUniverse_of_mem_feasibleCandidates hc, hM.subset_feasibleUniverse⟩,
      fun i' ↦ ?_, fun j' ↦ ?_, fun k' t' ↦ ?_⟩
    · rw [Finset.filter_insert]; split_ifs with hi'
      · have hf : M.filter (·.consumer = i') = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro s hs he; exact hm.1 s hs (he.trans hi'.symm)
        simp [hf]
      · exact hM.consumer_card_le_one i'
    · rw [Finset.filter_insert]; split_ifs with hj'
      · have hf : M.filter (·.provider = j') = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro s hs he; exact hm.2.1 s hs (he.trans hj'.symm)
        simp [hf]
      · exact hM.provider_card_le_one j'
    · rw [← slotUsage_def]; by_cases hkt : s₀.wcp = k' ∧ s₀.slot = t'
      · rcases hkt with ⟨rfl, rfl⟩
        rw [slotUsage_insert_of_eq (fun hs ↦ hm.1 s₀ hs rfl)]; exact hm.2.2.2.2.2
      · rw [not_and_or] at hkt; rw [slotUsage_insert_of_ne hkt, slotUsage_def]
        exact hM.wcp_slot_card_le_cap k' t'
  exact ⟨hfeas, (isMilpFeasible_sessionIndicator_iff inst (insert s₀ M)).mpr hfeas⟩

/-- Sequential consumer-order candidate construction using `selectSession` along `order`. -/
noncomputable def constructInitialCandidateFromList [Fintype S] [Fintype K] [DecidableEq C]
    [LinearOrder S] [LinearOrder K] (inst : TradingInstance C S K T) (mode : ScoringMode)
    (eMax : ℝ) (eps : Session C S K T → ℝ) (order : List C) : Finset (Session C S K T) :=
  order.foldl (fun M i ↦ match selectSession inst mode eMax eps M i with
    | none => M | some p => insert ⟨i, p.1, p.2.1, p.2.2⟩ M) ∅
lemma constructInitialCandidateFromList_def [Fintype S] [Fintype K] [DecidableEq C]
    [LinearOrder S] [LinearOrder K] (inst : TradingInstance C S K T) (mode : ScoringMode)
    (eMax : ℝ) (eps : Session C S K T → ℝ) (order : List C) :
    constructInitialCandidateFromList inst mode eMax eps order =
      order.foldl (fun M i ↦ match selectSession inst mode eMax eps M i with
        | none => M | some p => insert ⟨i, p.1, p.2.1, p.2.2⟩ M) ∅ := rfl

/-- `constructInitialCandidateFromList` produces a feasible set for any `order : List C`. -/
theorem constructInitialCandidateFromList_isSessionSetFeasible [Fintype C] [Fintype S] [Fintype K]
    [DecidableEq C] [LinearOrder S] [LinearOrder K] (inst : TradingInstance C S K T)
    (mode : ScoringMode) (eMax : ℝ) (eps : Session C S K T → ℝ) (order : List C) :
    IsSessionSetFeasible inst (constructInitialCandidateFromList inst mode eMax eps order) := by
  rw [constructInitialCandidateFromList_def]
  have hstep : ∀ (l : List C) (M : Finset (Session C S K T)), IsSessionSetFeasible inst M →
      IsSessionSetFeasible inst (l.foldl (fun M i ↦ match selectSession inst mode eMax eps M i with
        | none => M | some p => insert ⟨i, p.1, p.2.1, p.2.2⟩ M) M) := by
    intro l; induction l with
    | nil => exact fun _ hM ↦ hM
    | cons i rest ih =>
      intro M hM; rw [List.foldl_cons]; apply ih
      cases hs : selectSession inst mode eMax eps M i with
      | none => exact hM
      | some p => exact (insert_selectSession_isSessionSetFeasible hM hs).1
  exact hstep order ∅ (IsSessionSetFeasible.empty inst)

/-- Canonical initial candidate constructed in ascending consumer order `Finset.univ.sort`. -/
noncomputable def constructInitialCandidate [Fintype C] [Fintype S] [Fintype K]
    [LinearOrder C] [LinearOrder S] [LinearOrder K] (inst : TradingInstance C S K T)
    (mode : ScoringMode) (eMax : ℝ) (eps : Session C S K T → ℝ) : Finset (Session C S K T) :=
  constructInitialCandidateFromList inst mode eMax eps (Finset.univ.sort (· ≤ ·))
lemma constructInitialCandidate_def [Fintype C] [Fintype S] [Fintype K] [LinearOrder C]
    [LinearOrder S] [LinearOrder K] (inst : TradingInstance C S K T) (mode : ScoringMode)
    (eMax : ℝ) (eps : Session C S K T → ℝ) :
    constructInitialCandidate inst mode eMax eps =
      constructInitialCandidateFromList inst mode eMax eps (Finset.univ.sort (· ≤ ·)) := rfl

/-- Every candidate produced by `constructInitialCandidate` satisfies `IsSessionSetFeasible`. -/
theorem constructInitialCandidate_isSessionSetFeasible [Fintype C] [Fintype S] [Fintype K]
    [LinearOrder C] [LinearOrder S] [LinearOrder K] (inst : TradingInstance C S K T)
    (mode : ScoringMode) (eMax : ℝ) (eps : Session C S K T → ℝ) :
    IsSessionSetFeasible inst (constructInitialCandidate inst mode eMax eps) :=
  constructInitialCandidateFromList_isSessionSetFeasible inst mode eMax eps _

end SessionUtility
end Algorithm2SelectSession

/-! ### 3. Algorithm 3: Feasibility Repair (`\label{alg:repair-feasibility}`) -/

section Algorithm3RepairFeasibility
variable {C S K : Type*} {T : ℕ}

/-- Deterministic repair score weighting suitability times energy against normalized travel
distance and arrival-time mismatch penalties. -/
noncomputable def repairScore (inst : TradingInstance C S K T) (lam mu : ℝ)
    (s : Session C S K T) : ℝ :=
  inst.pairSuit s.consumer s.provider s.wcp * inst.maxTransfer s.consumer s.provider s.wcp -
    lam * ((inst.distC s.consumer s.wcp + inst.distS s.provider s.wcp) / inst.distNorm) -
    mu * (|inst.arrC s.consumer s.wcp - inst.arrS s.provider s.wcp| / inst.waitNorm)
lemma repairScore_def (inst : TradingInstance C S K T) (lam mu : ℝ) (s : Session C S K T) :
    repairScore inst lam mu s =
      inst.pairSuit s.consumer s.provider s.wcp * inst.maxTransfer s.consumer s.provider s.wcp -
        lam * ((inst.distC s.consumer s.wcp + inst.distS s.provider s.wcp) / inst.distNorm) -
        mu * (|inst.arrC s.consumer s.wcp - inst.arrS s.provider s.wcp| / inst.waitNorm) := rfl
@[simp, grind =] lemma repairScore_mk (inst : TradingInstance C S K T) (lam mu : ℝ)
    (i : C) (j : S) (k : K) (t : Fin T) :
    repairScore inst lam mu ⟨i, j, k, t⟩ = inst.pairSuit i j k * inst.maxTransfer i j k -
      lam * ((inst.distC i k + inst.distS j k) / inst.distNorm) -
      mu * (|inst.arrC i k - inst.arrS j k| / inst.waitNorm) := rfl

/-- Deduplicate candidate session list `x` and filter to `feasibleUniverse inst`. -/
noncomputable def step1Filter [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    Finset (Session C S K T) := by
  classical exact x.dedup.toFinset.filter (· ∈ feasibleUniverse inst)
lemma step1Filter_def [Fintype C] [Fintype S] [Fintype K] (inst : TradingInstance C S K T)
    (x : List (Session C S K T)) : step1Filter inst x =
      (by classical exact x.dedup.toFinset.filter (· ∈ feasibleUniverse inst)) := rfl
/-- Membership characterization for `step1Filter inst x`. -/
@[simp, grind =] theorem mem_step1Filter_iff [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (x : List (Session C S K T)) (s : Session C S K T) :
    s ∈ step1Filter inst x ↔ s ∈ x ∧ s ∈ feasibleUniverse inst := by
  classical rw [step1Filter_def, Finset.mem_filter, List.mem_toFinset, List.mem_dedup]
/-- Every session surviving `step1Filter inst x` belongs to `feasibleUniverse inst`. -/
theorem step1Filter_subset_feasibleUniverse [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    step1Filter inst x ⊆ feasibleUniverse inst :=
  fun s hs ↦ ((mem_step1Filter_iff inst x s).mp hs).2
/-- When `x.toFinset = M` and `M ⊆ feasibleUniverse inst`, `step1Filter inst x = M`. -/
theorem step1Filter_eq_of_subset [Fintype C] [Fintype S] [Fintype K]
    [DecidableEq C] [DecidableEq S] [DecidableEq K] (inst : TradingInstance C S K T)
    {x : List (Session C S K T)} {M : Finset (Session C S K T)}
    (hx : x.toFinset = M) (hsub : M ⊆ feasibleUniverse inst) : step1Filter inst x = M := by
  ext s; rw [mem_step1Filter_iff, ← List.mem_toFinset, hx]
  exact ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, hsub hs⟩⟩

section Steps234
variable [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Keep the best `repairScore` session for each consumer EV decision event. -/
noncomputable def step2ConsumerRepair (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) : Finset (Session C S K T) :=
  selectBestPerFiber (repairScore inst lam mu) sessionTieLe Session.consumer M
lemma step2ConsumerRepair_def (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) : step2ConsumerRepair inst lam mu M =
      selectBestPerFiber (repairScore inst lam mu) sessionTieLe Session.consumer M := rfl
/-- Consumer repair returns a subset of its input session set `M`. -/
theorem step2ConsumerRepair_subset (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) : step2ConsumerRepair inst lam mu M ⊆ M :=
  selectBestPerFiber_subset _ _ _ M
/-- After consumer repair, each consumer `i` participates in at most one session. -/
theorem step2ConsumerRepair_consumer_card_le_one (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) (i : C) :
    ((step2ConsumerRepair inst lam mu M).filter (·.consumer = i)).card ≤ 1 :=
  selectBestPerFiber_card_le_one _ _ _ M i
/-- Consumer repair retains an optimal-`repairScore` session for each consumer. -/
theorem step2ConsumerRepair_optimal {inst : TradingInstance C S K T} {lam mu : ℝ}
    {M : Finset (Session C S K T)} {s s' : Session C S K T}
    (hs : s ∈ step2ConsumerRepair inst lam mu M) (hs' : s' ∈ M)
    (heq : s'.consumer = s.consumer) :
    repairScore inst lam mu s' ≤ repairScore inst lam mu s :=
  bestByScore_optimal _ _ ((mem_selectBestPerFiber_iff _ _).mp hs).2 s'
    (Finset.mem_filter.mpr ⟨hs', heq⟩)

/-- Keep the best `repairScore` session for each provider EV decision event. -/
noncomputable def step3ProviderRepair (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) : Finset (Session C S K T) :=
  selectBestPerFiber (repairScore inst lam mu) sessionTieLe Session.provider M
lemma step3ProviderRepair_def (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) : step3ProviderRepair inst lam mu M =
      selectBestPerFiber (repairScore inst lam mu) sessionTieLe Session.provider M := rfl
/-- Provider repair returns a subset of its input session set `M`. -/
theorem step3ProviderRepair_subset (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) : step3ProviderRepair inst lam mu M ⊆ M :=
  selectBestPerFiber_subset _ _ _ M
/-- After provider repair, each provider `j` participates in at most one session. -/
theorem step3ProviderRepair_provider_card_le_one (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) (j : S) :
    ((step3ProviderRepair inst lam mu M).filter (·.provider = j)).card ≤ 1 :=
  selectBestPerFiber_card_le_one _ _ _ M j
/-- Provider repair retains an optimal-`repairScore` session for each provider. -/
theorem step3ProviderRepair_optimal {inst : TradingInstance C S K T} {lam mu : ℝ}
    {M : Finset (Session C S K T)} {s s' : Session C S K T}
    (hs : s ∈ step3ProviderRepair inst lam mu M) (hs' : s' ∈ M)
    (heq : s'.provider = s.provider) :
    repairScore inst lam mu s' ≤ repairScore inst lam mu s :=
  bestByScore_optimal _ _ ((mem_selectBestPerFiber_iff _ _).mp hs).2 s'
    (Finset.mem_filter.mpr ⟨hs', heq⟩)

/-- Retain at most `inst.cap k t` top-scoring sessions per WCP-slot pair `(k, t)`. -/
noncomputable def step4CapacityRepair (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) : Finset (Session C S K T) :=
  (M.image fun s ↦ (s.wcp, s.slot)).biUnion fun kt ↦
    topKByScore (repairScore inst lam mu) sessionTieLe (inst.cap kt.1 kt.2)
      (M.filter fun s ↦ s.wcp = kt.1 ∧ s.slot = kt.2)
lemma step4CapacityRepair_def (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) : step4CapacityRepair inst lam mu M =
      (M.image fun s ↦ (s.wcp, s.slot)).biUnion fun kt ↦
        topKByScore (repairScore inst lam mu) sessionTieLe (inst.cap kt.1 kt.2)
          (M.filter fun s ↦ s.wcp = kt.1 ∧ s.slot = kt.2) := rfl
private lemma mem_step4CapacityRepair_iff {inst : TradingInstance C S K T} {lam mu : ℝ}
    {M : Finset (Session C S K T)} {s : Session C S K T} :
    s ∈ step4CapacityRepair inst lam mu M ↔
      s ∈ topKByScore (repairScore inst lam mu) sessionTieLe (inst.cap s.wcp s.slot)
        (M.filter fun s' ↦ s'.wcp = s.wcp ∧ s'.slot = s.slot) := by
  rw [step4CapacityRepair_def, Finset.mem_biUnion]; constructor
  · rintro ⟨⟨_, _⟩, -, hs⟩
    obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.mp (topKByScore_subset _ _ _ _ hs); exact hs
  · intro hs; exact ⟨(s.wcp, s.slot), Finset.mem_image_of_mem _
      (Finset.mem_filter.mp (topKByScore_subset _ _ _ _ hs)).1, hs⟩
/-- Capacity repair returns a subset of its input session set `M`. -/
theorem step4CapacityRepair_subset (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) : step4CapacityRepair inst lam mu M ⊆ M :=
  fun _ hs ↦ (Finset.mem_filter.mp
    (topKByScore_subset _ _ _ _ (mem_step4CapacityRepair_iff.mp hs))).1
private lemma step4CapacityRepair_filter_eq (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) (k : K) (t : Fin T) :
    (step4CapacityRepair inst lam mu M).filter (fun s ↦ s.wcp = k ∧ s.slot = t) =
      topKByScore (repairScore inst lam mu) sessionTieLe (inst.cap k t)
        (M.filter fun s ↦ s.wcp = k ∧ s.slot = t) := by
  ext s; rw [Finset.mem_filter, mem_step4CapacityRepair_iff]; constructor
  · rintro ⟨hs, rfl, rfl⟩; exact hs
  · intro hs; obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.mp (topKByScore_subset _ _ _ _ hs)
    exact ⟨hs, rfl, rfl⟩
/-- After capacity repair, at most `inst.cap k t` sessions remain at `(k, t)`. -/
theorem step4CapacityRepair_wcp_slot_card_le_cap (inst : TradingInstance C S K T) (lam mu : ℝ)
    (M : Finset (Session C S K T)) (k : K) (t : Fin T) :
    ((step4CapacityRepair inst lam mu M).filter fun s ↦ s.wcp = k ∧ s.slot = t).card ≤
      inst.cap k t := by
  rw [step4CapacityRepair_filter_eq, card_topKByScore]; exact min_le_left _ _
/-- Capacity repair retains sessions whose `repairScore` is at least that of any session
dropped from the same `(wcp, slot)` pair. -/
theorem step4CapacityRepair_optimal {inst : TradingInstance C S K T} {lam mu : ℝ}
    {M : Finset (Session C S K T)} {s s' : Session C S K T}
    (hs : s ∈ step4CapacityRepair inst lam mu M) (hs' : s' ∈ M)
    (hs'_not : s' ∉ step4CapacityRepair inst lam mu M)
    (hk : s'.wcp = s.wcp) (ht : s'.slot = s.slot) :
    repairScore inst lam mu s' ≤ repairScore inst lam mu s := by
  refine topKByScore_optimal _ _ (mem_step4CapacityRepair_iff.mp hs)
    (Finset.mem_filter.mpr ⟨hs', hk, ht⟩) ?_
  intro hm; apply hs'_not; rw [mem_step4CapacityRepair_iff, hk, ht]; exact hm
private lemma step4CapacityRepair_eq_self (inst : TradingInstance C S K T) (lam mu : ℝ)
    {M : Finset (Session C S K T)}
    (hcap : ∀ k : K, ∀ t : Fin T, (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card ≤ inst.cap k t) :
    step4CapacityRepair inst lam mu M = M := by
  refine Finset.Subset.antisymm (step4CapacityRepair_subset inst lam mu M) fun s hs ↦ ?_
  rw [mem_step4CapacityRepair_iff, topKByScore_eq_self_of_card_le _ _ (hcap s.wcp s.slot)]
  exact Finset.mem_filter.mpr ⟨hs, rfl, rfl⟩
private lemma step4CapacityRepair_nonempty (inst : TradingInstance C S K T) (lam mu : ℝ)
    {M : Finset (Session C S K T)} (hne : M.Nonempty)
    (hcap : ∀ k : K, ∀ t : Fin T, 0 < inst.cap k t) :
    (step4CapacityRepair inst lam mu M).Nonempty := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hfn : (M.filter fun s ↦ s.wcp = s₀.wcp ∧ s.slot = s₀.slot).Nonempty :=
    ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, rfl, rfl⟩⟩
  have hp : 0 < ((step4CapacityRepair inst lam mu M).filter
      fun s ↦ s.wcp = s₀.wcp ∧ s.slot = s₀.slot).card := by
    rw [step4CapacityRepair_filter_eq, card_topKByScore]
    exact lt_min (hcap s₀.wcp s₀.slot) (Finset.card_pos.mpr hfn)
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hp; exact ⟨s, (Finset.mem_filter.mp hs).1⟩

/-- Feasibility repair: transforms any candidate list `x` into a globally feasible session set
via universe filtering, consumer repair, provider repair, and capacity repair. -/
noncomputable def repairFeasibility [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (lam mu : ℝ) (x : List (Session C S K T)) :
    Finset (Session C S K T) :=
  step4CapacityRepair inst lam mu
    (step3ProviderRepair inst lam mu (step2ConsumerRepair inst lam mu (step1Filter inst x)))
lemma repairFeasibility_def [Fintype C] [Fintype S] [Fintype K] (inst : TradingInstance C S K T)
    (lam mu : ℝ) (x : List (Session C S K T)) :
    repairFeasibility inst lam mu x = step4CapacityRepair inst lam mu
      (step3ProviderRepair inst lam mu
        (step2ConsumerRepair inst lam mu (step1Filter inst x))) := rfl

/-- Every repaired session belongs to `step1Filter inst x`. -/
theorem repairFeasibility_subset_step1 [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (lam mu : ℝ) (x : List (Session C S K T)) :
    repairFeasibility inst lam mu x ⊆ step1Filter inst x := by
  rw [repairFeasibility_def]
  exact (step4CapacityRepair_subset _ _ _ _).trans
    ((step3ProviderRepair_subset _ _ _ _).trans (step2ConsumerRepair_subset _ _ _ _))

/-- Unconditional global feasibility: `repairFeasibility inst lam mu x` satisfies
`IsSessionSetFeasible` for every candidate list `x : List (Session C S K T)`. -/
theorem repairFeasibility_isSessionSetFeasible [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (lam mu : ℝ) (x : List (Session C S K T)) :
    IsSessionSetFeasible inst (repairFeasibility inst lam mu x) := by
  set M₁ := step1Filter inst x; set M₂ := step2ConsumerRepair inst lam mu M₁
  set M₃ := step3ProviderRepair inst lam mu M₂
  have h43 := step4CapacityRepair_subset inst lam mu M₃
  have h32 := step3ProviderRepair_subset inst lam mu M₂
  refine ⟨(repairFeasibility_subset_step1 inst lam mu x).trans
      (step1Filter_subset_feasibleUniverse inst x), fun i ↦ ?_, fun j ↦ ?_, fun k t ↦ ?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ (h43.trans h32))).trans
      (step2ConsumerRepair_consumer_card_le_one inst lam mu M₁ i)
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ h43)).trans
      (step3ProviderRepair_provider_card_le_one inst lam mu M₂ j)
  · exact step4CapacityRepair_wcp_slot_card_le_cap inst lam mu M₃ k t

/-- MILP feasibility of the binary indicator of `repairFeasibility inst lam mu x`. -/
theorem repairFeasibility_isMilpFeasible [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (lam mu : ℝ) (x : List (Session C S K T)) :
    IsMilpFeasible inst (sessionIndicator (repairFeasibility inst lam mu x)) :=
  (isMilpFeasible_sessionIndicator_iff inst _).mpr
    (repairFeasibility_isSessionSetFeasible inst lam mu x)

/-- Exact idempotence of `repairFeasibility`: whenever `x.toFinset = M` and `M` is feasible,
`repairFeasibility inst lam mu x = M`. -/
theorem repairFeasibility_eq_of_isSessionSetFeasible [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (lam mu : ℝ) {x : List (Session C S K T)}
    {M : Finset (Session C S K T)} (hx : x.toFinset = M) (hM : IsSessionSetFeasible inst M) :
    repairFeasibility inst lam mu x = M := by
  rw [repairFeasibility_def, step1Filter_eq_of_subset inst hx hM.subset_feasibleUniverse,
    step2ConsumerRepair_def, selectBestPerFiber_eq_self _ _ hM.consumer_card_le_one,
    step3ProviderRepair_def, selectBestPerFiber_eq_self _ _ hM.provider_card_le_one,
    step4CapacityRepair_eq_self inst lam mu hM.wcp_slot_card_le_cap]

/-- If `x` contains a session in `feasibleUniverse inst` and every capacity is positive, then
`repairFeasibility inst lam mu x` is nonempty. -/
theorem repairFeasibility_nonempty_of_pos_cap [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (lam mu : ℝ) {x : List (Session C S K T)}
    (hx : ∃ s ∈ x, s ∈ feasibleUniverse inst) (hcap : ∀ k : K, ∀ t : Fin T, 0 < inst.cap k t) :
    (repairFeasibility inst lam mu x).Nonempty := by
  rw [repairFeasibility_def, step3ProviderRepair_def, step2ConsumerRepair_def]
  obtain ⟨s, hsx, hsu⟩ := hx
  exact step4CapacityRepair_nonempty inst lam mu (selectBestPerFiber_nonempty _ _
    (selectBestPerFiber_nonempty _ _ ⟨s, (mem_step1Filter_iff inst x s).mpr ⟨hsx, hsu⟩⟩)) hcap

end Steps234
end Algorithm3RepairFeasibility

/-! ### 4. Algorithm 4: Constraint-Aware Fitness Evaluation (`\label{alg:evaluate-fitness}`) -/

section Algorithm4EvaluateFitness
variable {C S K : Type*} {T : ℕ}

/-- Match count objective `f₁(x)` evaluated on a candidate session list `x`. -/
def evalF1 (x : List (Session C S K T)) : ℝ := (x.map fun _ ↦ (1 : ℝ)).sum
/-- Transferred energy objective `f₂(x)` evaluated on a candidate session list `x`. -/
noncomputable def evalF2 (inst : TradingInstance C S K T) (x : List (Session C S K T)) : ℝ :=
  (x.map fun s ↦ inst.maxTransfer s.consumer s.provider s.wcp).sum
/-- Mobility cost objective `f₃(x)` evaluated on a candidate session list `x`. -/
noncomputable def evalF3 (inst : TradingInstance C S K T) (x : List (Session C S K T)) : ℝ :=
  (x.map fun s ↦ inst.sessionMobilityCost s.consumer s.provider s.wcp).sum
/-- Suitability objective `f₄(x)` evaluated on a candidate session list `x`. -/
noncomputable def evalF4 (inst : TradingInstance C S K T) (x : List (Session C S K T)) : ℝ :=
  (x.map fun s ↦ inst.pairSuit s.consumer s.provider s.wcp).sum
lemma evalF1_def (x : List (Session C S K T)) : evalF1 x = (x.map fun _ ↦ (1 : ℝ)).sum := rfl
lemma evalF2_def (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    evalF2 inst x = (x.map fun s ↦ inst.maxTransfer s.consumer s.provider s.wcp).sum := rfl
lemma evalF3_def (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    evalF3 inst x =
      (x.map fun s ↦ inst.sessionMobilityCost s.consumer s.provider s.wcp).sum := rfl
lemma evalF4_def (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    evalF4 inst x = (x.map fun s ↦ inst.pairSuit s.consumer s.provider s.wcp).sum := rfl
@[simp, grind =] lemma evalF1_eq_length (x : List (Session C S K T)) :
    evalF1 x = (x.length : ℝ) := by rw [evalF1_def]; simp

section ViolationsAndRecord
variable [DecidableEq C] [DecidableEq S] [DecidableEq K]

/-- Duplicate-free list `x^{\mathrm{uniq}}` retaining one copy of each distinct session in `x`. -/
def xUniq (x : List (Session C S K T)) : List (Session C S K T) := x.dedup
lemma xUniq_def (x : List (Session C S K T)) : xUniq x = x.dedup := rfl
@[simp, grind =] lemma mem_xUniq_iff (x : List (Session C S K T)) (s : Session C S K T) :
    s ∈ xUniq x ↔ s ∈ x := List.mem_dedup
lemma nodup_xUniq (x : List (Session C S K T)) : (xUniq x).Nodup := List.nodup_dedup x

private lemma countP_xUniq_eq_card_filter (x : List (Session C S K T))
    (p : Session C S K T → Prop) [DecidablePred p] :
    (xUniq x).countP (fun s ↦ decide (p s)) = (x.toFinset.filter p).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_xUniq x).filter _)]
  congr 1; ext s
  simp only [List.mem_toFinset, List.mem_filter, mem_xUniq_iff, decide_eq_true_eq,
    Finset.mem_filter]

private lemma sum_excess_eq_zero_iff {ι : Type*} [Fintype ι] (f b : ι → ℕ) :
    (∑ i : ι, if b i < f i then f i - b i else 0) = 0 ↔ ∀ i : ι, f i ≤ b i := by
  rw [Finset.sum_eq_zero_iff]; refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i); split_ifs at hi with hlt
    · omega
    · exact Nat.le_of_not_lt hlt
  · split_ifs with hlt <;> [exact False.elim (hlt.not_ge (h i)); rfl]

/-- Duplicate-session violation count `|x| - |x.dedup|`. -/
def violC6 (x : List (Session C S K T)) : ℕ := x.length - (xUniq x).length
lemma violC6_def (x : List (Session C S K T)) : violC6 x = x.length - (xUniq x).length := rfl
@[simp, grind =] theorem violC6_eq_zero_iff (x : List (Session C S K T)) :
    violC6 x = 0 ↔ x.Nodup := by
  rw [violC6_def, xUniq_def, Nat.sub_eq_zero_iff_le, List.nodup_iff_le_length_dedup]

/-- Spatial-feasibility violation count over deduplicated sessions `xUniq x`. -/
noncomputable def violC4 (inst : TradingInstance C S K T) (x : List (Session C S K T)) : ℕ := by
  classical exact (xUniq x).countP (fun s ↦
    decide (inst.spatialIndC s.consumer s.wcp = 0 ∨ inst.spatialIndS s.provider s.wcp = 0))
lemma violC4_def (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    violC4 inst x = (by
      classical exact (xUniq x).countP (fun s ↦
        decide (inst.spatialIndC s.consumer s.wcp = 0 ∨
          inst.spatialIndS s.provider s.wcp = 0))) := rfl
theorem violC4_eq_zero_iff (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    violC4 inst x = 0 ↔ ∀ s ∈ x,
      inst.spatialIndC s.consumer s.wcp = 1 ∧ inst.spatialIndS s.provider s.wcp = 1 := by
  classical rw [violC4_def, List.countP_eq_zero]
  simp only [mem_xUniq_iff, decide_eq_true_eq, not_or]
  refine ⟨fun h s hs ↦ ⟨(inst.spatialIndC_isBinary _ _).eq_one_of_ne_zero (h s hs).1,
      (inst.spatialIndS_isBinary _ _).eq_one_of_ne_zero (h s hs).2⟩,
    fun h s hs ↦ ⟨by rw [(h s hs).1]; norm_num, by rw [(h s hs).2]; norm_num⟩⟩

/-- Temporal-feasibility violation count over deduplicated sessions `xUniq x`. -/
noncomputable def violC5 (inst : TradingInstance C S K T) (x : List (Session C S K T)) : ℕ := by
  classical exact (xUniq x).countP (fun s ↦
    decide (inst.temporalInd s.consumer s.provider s.wcp s.slot = 0))
lemma violC5_def (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    violC5 inst x = (by
      classical exact (xUniq x).countP (fun s ↦
        decide (inst.temporalInd s.consumer s.provider s.wcp s.slot = 0))) := rfl
theorem violC5_eq_zero_iff (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    violC5 inst x = 0 ↔ ∀ s ∈ x, inst.temporalInd s.consumer s.provider s.wcp s.slot = 1 := by
  classical rw [violC5_def, List.countP_eq_zero]; simp only [mem_xUniq_iff, decide_eq_true_eq]
  refine ⟨fun h s hs ↦ (inst.temporalInd_isBinary _ _ _ _).eq_one_of_ne_zero (h s hs),
    fun h s hs ↦ by rw [h s hs]; norm_num⟩

/-- Consumer one-to-one excess violation count over deduplicated sessions `xUniq x`. -/
def violC1 [Fintype C] (x : List (Session C S K T)) : ℕ :=
  ∑ i : C, let n := (xUniq x).countP fun s ↦ decide (s.consumer = i)
    if 1 < n then n - 1 else 0
lemma violC1_def [Fintype C] (x : List (Session C S K T)) :
    violC1 x = ∑ i : C, let n := (xUniq x).countP fun s ↦ decide (s.consumer = i)
      if 1 < n then n - 1 else 0 := rfl
theorem violC1_eq_zero_iff [Fintype C] (x : List (Session C S K T)) :
    violC1 x = 0 ↔ ∀ i : C, (x.toFinset.filter (·.consumer = i)).card ≤ 1 := by
  rw [violC1_def]; simp_rw [countP_xUniq_eq_card_filter]; exact sum_excess_eq_zero_iff _ _

/-- Provider one-to-one excess violation count over deduplicated sessions `xUniq x`. -/
def violC2 [Fintype S] (x : List (Session C S K T)) : ℕ :=
  ∑ j : S, let n := (xUniq x).countP fun s ↦ decide (s.provider = j)
    if 1 < n then n - 1 else 0
lemma violC2_def [Fintype S] (x : List (Session C S K T)) :
    violC2 x = ∑ j : S, let n := (xUniq x).countP fun s ↦ decide (s.provider = j)
      if 1 < n then n - 1 else 0 := rfl
theorem violC2_eq_zero_iff [Fintype S] (x : List (Session C S K T)) :
    violC2 x = 0 ↔ ∀ j : S, (x.toFinset.filter (·.provider = j)).card ≤ 1 := by
  rw [violC2_def]; simp_rw [countP_xUniq_eq_card_filter]; exact sum_excess_eq_zero_iff _ _

/-- WCP-slot capacity excess violation count over deduplicated sessions `xUniq x`. -/
def violC3 [Fintype K] (inst : TradingInstance C S K T) (x : List (Session C S K T)) : ℕ :=
  ∑ k : K, ∑ t : Fin T,
    let n := (xUniq x).countP fun s ↦ decide (s.wcp = k ∧ s.slot = t)
    if inst.cap k t < n then n - inst.cap k t else 0
lemma violC3_def [Fintype K] (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    violC3 inst x = ∑ k : K, ∑ t : Fin T,
      let n := (xUniq x).countP fun s ↦ decide (s.wcp = k ∧ s.slot = t)
      if inst.cap k t < n then n - inst.cap k t else 0 := rfl
theorem violC3_eq_zero_iff [Fintype K] (inst : TradingInstance C S K T)
    (x : List (Session C S K T)) : violC3 inst x = 0 ↔ ∀ k : K, ∀ t : Fin T,
      (x.toFinset.filter fun s ↦ s.wcp = k ∧ s.slot = t).card ≤ inst.cap k t := by
  rw [violC3_def]; simp_rw [countP_xUniq_eq_card_filter, ← Fintype.sum_prod_type']
  simpa only [Prod.forall] using
    sum_excess_eq_zero_iff (fun p : K × Fin T ↦ (x.toFinset.filter fun s ↦
      s.wcp = p.1 ∧ s.slot = p.2).card) (fun p ↦ inst.cap p.1 p.2)

/-- Aggregate constraint violation `violC1 + violC2 + violC3 + violC4 + violC5 + violC6`. -/
noncomputable def totalViolation [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (x : List (Session C S K T)) : ℕ :=
  violC1 x + violC2 x + violC3 inst x + violC4 inst x + violC5 inst x + violC6 x
lemma totalViolation_def [Fintype C] [Fintype S] [Fintype K] (inst : TradingInstance C S K T)
    (x : List (Session C S K T)) : totalViolation inst x =
      violC1 x + violC2 x + violC3 inst x + violC4 inst x + violC5 inst x + violC6 x := rfl

/-- Zero-violation characterization: `totalViolation inst x = 0` iff `x.Nodup` and
`IsSessionSetFeasible inst x.toFinset`. -/
theorem totalViolation_eq_zero_iff [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (x : List (Session C S K T)) :
    totalViolation inst x = 0 ↔ x.Nodup ∧ IsSessionSetFeasible inst x.toFinset := by
  rw [totalViolation_def]
  have hsum : violC1 x + violC2 x + violC3 inst x + violC4 inst x + violC5 inst x + violC6 x = 0 ↔
      violC1 x = 0 ∧ violC2 x = 0 ∧ violC3 inst x = 0 ∧ violC4 inst x = 0 ∧
        violC5 inst x = 0 ∧ violC6 x = 0 := by omega
  rw [hsum, violC1_eq_zero_iff, violC2_eq_zero_iff, violC3_eq_zero_iff, violC4_eq_zero_iff,
    violC5_eq_zero_iff, violC6_eq_zero_iff, isSessionSetFeasible_iff]
  constructor
  · rintro ⟨hc1, hc2, hc3, hc4, hc5, hnd⟩; refine ⟨hnd, fun s hs ↦ ?_, hc1, hc2, hc3⟩
    rw [List.mem_toFinset] at hs; rw [mem_feasibleUniverse_iff]
    exact ⟨(hc4 s hs).1, (hc4 s hs).2, hc5 s hs⟩
  · rintro ⟨hnd, hsub, hc1, hc2, hc3⟩; refine ⟨hc1, hc2, hc3, fun s hs ↦ ?_, fun s hs ↦ ?_, hnd⟩
    · have hu := (mem_feasibleUniverse_iff inst s).mp (hsub (List.mem_toFinset.mpr hs))
      exact ⟨hu.1, hu.2.1⟩
    · exact ((mem_feasibleUniverse_iff inst s).mp (hsub (List.mem_toFinset.mpr hs))).2.2

/-- Fitness evaluation record `(x, f₁(x), f₂(x), f₃(x), f₄(x), Viol(x))`. -/
@[ext] structure FitnessRecord (C S K : Type*) (T : ℕ) where
  /-- Evaluated candidate session list `x`. -/
  candidate : List (Session C S K T)
  /-- Evaluated match count `f₁(x)`. -/
  f1 : ℝ
  /-- Evaluated transferred energy `f₂(x)`. -/
  f2 : ℝ
  /-- Evaluated mobility cost `f₃(x)`. -/
  f3 : ℝ
  /-- Evaluated prediction-derived suitability `f₄(x)`. -/
  f4 : ℝ
  /-- Aggregate constraint violation `Viol(x)`. -/
  viol : ℕ

/-- Constraint-aware fitness evaluation computing all four objectives and `totalViolation` for
each candidate session list in `pop`. -/
noncomputable def evaluateFitness [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (pop : List (List (Session C S K T))) :
    List (FitnessRecord C S K T) :=
  pop.map fun x ↦ ⟨x, evalF1 x, evalF2 inst x, evalF3 inst x, evalF4 inst x,
    totalViolation inst x⟩
lemma evaluateFitness_def [Fintype C] [Fintype S] [Fintype K] (inst : TradingInstance C S K T)
    (pop : List (List (Session C S K T))) : evaluateFitness inst pop = pop.map fun x ↦
      ⟨x, evalF1 x, evalF2 inst x, evalF3 inst x, evalF4 inst x, totalViolation inst x⟩ := rfl
@[simp, grind =] lemma evaluateFitness_length [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (pop : List (List (Session C S K T))) :
    (evaluateFitness inst pop).length = pop.length := by rw [evaluateFitness_def, List.length_map]

/-- On duplicate-free `x`, `evalF1 x` equals `sessionSetMatchCount x.toFinset`. -/
theorem evalF1_eq_sessionSet_of_nodup {x : List (Session C S K T)} (hx : x.Nodup) :
    evalF1 x = sessionSetMatchCount x.toFinset := by
  rw [evalF1_eq_length, sessionSetMatchCount_eq_card, List.toFinset_card_of_nodup hx]
/-- On duplicate-free `x`, `evalF2 inst x` equals `sessionSetTransferredEnergy inst x.toFinset`. -/
theorem evalF2_eq_sessionSet_of_nodup (inst : TradingInstance C S K T)
    {x : List (Session C S K T)} (hx : x.Nodup) :
    evalF2 inst x = sessionSetTransferredEnergy inst x.toFinset := by
  rw [evalF2_def, sessionSetTransferredEnergy_def, List.sum_toFinset _ hx]
/-- On duplicate-free `x`, `evalF3 inst x` equals `sessionSetMobilityCost inst x.toFinset`. -/
theorem evalF3_eq_sessionSet_of_nodup (inst : TradingInstance C S K T)
    {x : List (Session C S K T)} (hx : x.Nodup) :
    evalF3 inst x = sessionSetMobilityCost inst x.toFinset := by
  rw [evalF3_def, sessionSetMobilityCost_def, List.sum_toFinset _ hx]
/-- On duplicate-free `x`, `evalF4 inst x` equals `sessionSetSuitability inst x.toFinset`. -/
theorem evalF4_eq_sessionSet_of_nodup (inst : TradingInstance C S K T)
    {x : List (Session C S K T)} (hx : x.Nodup) :
    evalF4 inst x = sessionSetSuitability inst x.toFinset := by
  rw [evalF4_def, sessionSetSuitability_def, List.sum_toFinset _ hx]

/-- On duplicate-free `x`, all four list-evaluated objectives agree with the MILP objectives at
`sessionIndicator x.toFinset`. -/
theorem evalObjectives_eq_milp_of_nodup [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) {x : List (Session C S K T)} (hx : x.Nodup) :
    evalF1 x = matchCountObj (sessionIndicator x.toFinset) ∧
      evalF2 inst x = transferredEnergyObj inst (sessionIndicator x.toFinset) ∧
      evalF3 inst x = mobilityCostObj inst (sessionIndicator x.toFinset) ∧
      evalF4 inst x = suitabilityObj inst (sessionIndicator x.toFinset) := by
  simp only [matchCountObj_sessionIndicator, transferredEnergyObj_sessionIndicator,
    mobilityCostObj_sessionIndicator, suitabilityObj_sessionIndicator]
  exact ⟨evalF1_eq_sessionSet_of_nodup hx, evalF2_eq_sessionSet_of_nodup inst hx,
    evalF3_eq_sessionSet_of_nodup inst hx, evalF4_eq_sessionSet_of_nodup inst hx⟩

end ViolationsAndRecord

/-- Every list enumeration of a repaired session set achieves `totalViolation = 0`. -/
theorem totalViolation_repairFeasibility [Fintype C] [Fintype S] [Fintype K]
    [LinearOrder C] [LinearOrder S] [LinearOrder K] (inst : TradingInstance C S K T)
    (lam mu : ℝ) (x : List (Session C S K T)) :
    totalViolation inst (repairFeasibility inst lam mu x).toList = 0 := by
  rw [totalViolation_eq_zero_iff, Finset.toList_toFinset]
  exact ⟨Finset.nodup_toList _, repairFeasibility_isSessionSetFeasible inst lam mu x⟩

end Algorithm4EvaluateFitness

/-! ### 5. Non-vacuity and algorithm-step witnesses -/

section Witnesses

private lemma ex_distC (i k : Fin 2) :
    exampleTradingInstance.distC i k = if i = k then 4 else 12 := rfl
private lemma ex_distS (j k : Fin 2) :
    exampleTradingInstance.distS j k = if j = k then 5 else 12 := rfl
private lemma ex_arrC (i k : Fin 2) :
    exampleTradingInstance.arrC i k = if k = 0 then 1 / 4 else 5 / 4 := rfl
private lemma ex_arrS (j k : Fin 2) :
    exampleTradingInstance.arrS j k = if k = 0 then 1 / 2 else 3 / 2 := rfl
private lemma ex_waitC (i : Fin 2) : exampleTradingInstance.waitC i = 1 / 2 := rfl
private lemma ex_waitS (j : Fin 2) : exampleTradingInstance.waitS j = 1 / 2 := rfl
private lemma ex_cap (k t : Fin 2) : exampleTradingInstance.cap k t = 1 := rfl
private lemma ex_slotDur : exampleTradingInstance.slotDur = 1 := rfl
private lemma ex_distMaxC : exampleTradingInstance.distMaxC = 10 := rfl
private lemma ex_distMaxS : exampleTradingInstance.distMaxS = 10 := rfl
private lemma ex_matching : exampleMatching = {⟨0, 0, 0, 0⟩, ⟨1, 1, 1, 1⟩} := rfl

private lemma mem_feasibleUniverse_example_iff (s : Session (Fin 2) (Fin 2) (Fin 2) 2) :
    s ∈ feasibleUniverse exampleTradingInstance ↔ s = ⟨0, 0, 0, 0⟩ ∨ s = ⟨1, 1, 1, 1⟩ := by
  rw [mem_feasibleUniverse_iff_bounds]; rcases s with ⟨i, j, k, t⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t <;>
    simp [ex_distC, ex_distS, ex_arrC, ex_arrS, ex_waitC, ex_waitS, ex_slotDur, ex_distMaxC,
      ex_distMaxS, TradingInstance.slotIndC_eq_one_iff,
      TradingInstance.slotIndS_eq_one_iff] <;> norm_num

private lemma example_feasibleCandidates_eq (M : Finset (Session (Fin 2) (Fin 2) (Fin 2) 2))
    (i : Fin 2) (q : Fin 2 × Fin 2 × Fin 2)
    (h : ∀ p : Fin 2 × Fin 2 × Fin 2, ((∀ s ∈ M, s.consumer ≠ i) ∧
      (∀ s ∈ M, s.provider ≠ p.1) ∧ exampleTradingInstance.spatialIndC i p.2.1 = 1 ∧
      exampleTradingInstance.spatialIndS p.1 p.2.1 = 1 ∧
      exampleTradingInstance.temporalInd i p.1 p.2.1 p.2.2 = 1 ∧
      slotUsage M p.2.1 p.2.2 < exampleTradingInstance.cap p.2.1 p.2.2) ↔ p = q) :
    feasibleCandidates exampleTradingInstance M i = {q} := by
  ext p; rw [mem_feasibleCandidates_iff, Finset.mem_singleton, h p]

/-- Infeasible candidate list on `exampleTradingInstance` violating all six constraints C1--C6. -/
def exampleInfeasibleList : List (Session (Fin 2) (Fin 2) (Fin 2) 2) :=
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨1, 1, 1, 1⟩]

/-- Non-vacuity witness on `exampleTradingInstance` and `exampleMatching`:
`constructInitialCandidate` builds `exampleMatching`; `exampleInfeasibleList` violates all six
constraints C1--C6 (`0 < totalViolation`); `repairFeasibility` maps it to `exampleMatching` with
`totalViolation = 0`; `evaluateFitness` records `(2, 45, 7/10, 9/8, 0)`; and `repairFeasibility`
is idempotent on `exampleMatching`. -/
theorem exampleRepair_witness :
    constructInitialCandidate exampleTradingInstance .suitability 25 (fun _ ↦ 0) =
        exampleMatching ∧
      (0 < violC1 exampleInfeasibleList ∧ 0 < violC2 exampleInfeasibleList ∧
        0 < violC3 exampleTradingInstance exampleInfeasibleList ∧
        0 < violC4 exampleTradingInstance exampleInfeasibleList ∧
        0 < violC5 exampleTradingInstance exampleInfeasibleList ∧
        0 < violC6 exampleInfeasibleList ∧
        0 < totalViolation exampleTradingInstance exampleInfeasibleList) ∧
      repairFeasibility exampleTradingInstance 1 1 exampleInfeasibleList = exampleMatching ∧
      totalViolation exampleTradingInstance
        (repairFeasibility exampleTradingInstance 1 1 exampleInfeasibleList).toList = 0 ∧
      repairFeasibility exampleTradingInstance 1 1 exampleMatching.toList = exampleMatching ∧
      (evaluateFitness exampleTradingInstance
        [(repairFeasibility exampleTradingInstance 1 1 exampleInfeasibleList).toList]).head?.map
          (fun r ↦ (r.f1, r.f2, r.f3, r.f4, r.viol)) = some (2, 45, 7 / 10, 9 / 8, 0) := by
  have hfeas := exampleMatching_witness.1
  have hinit : constructInitialCandidate exampleTradingInstance .suitability 25 (fun _ ↦ 0) =
      exampleMatching := by
    rw [constructInitialCandidate_def, constructInitialCandidateFromList_def, Fin.sort_univ,
      List.finRange_succ, List.finRange_succ, List.finRange_zero]
    simp only [List.map_cons, List.map_nil, Fin.succ_zero_eq_one, List.foldl_cons, List.foldl_nil]
    have hc0 : feasibleCandidates exampleTradingInstance ∅ (0 : Fin 2) = {(0, 0, 0)} := by
      refine example_feasibleCandidates_eq ∅ 0 (0, 0, 0) fun ⟨j, k, t⟩ ↦ ?_
      fin_cases j <;> fin_cases k <;> fin_cases t <;>
        simp [ex_distC, ex_distS, ex_arrC, ex_arrS, ex_waitC, ex_waitS, ex_cap, ex_slotDur,
          ex_distMaxC, ex_distMaxS, TradingInstance.spatialIndC_eq_one_iff,
          TradingInstance.spatialIndS_eq_one_iff, TradingInstance.temporalInd_eq_one_iff,
          TradingInstance.slotIndC_eq_one_iff, TradingInstance.slotIndS_eq_one_iff] <;> norm_num
    have hs0 : selectSession exampleTradingInstance .suitability 25 (fun _ ↦ 0) ∅ (0 : Fin 2) =
        some (0, 0, 0) := by rw [selectSession_def, hc0]; exact bestByScore_singleton _ _ _
    rw [hs0]; dsimp only
    have hc1 : feasibleCandidates exampleTradingInstance (insert ⟨0, 0, 0, 0⟩ ∅) (1 : Fin 2) =
        {(1, 1, 1)} := by
      refine example_feasibleCandidates_eq _ 1 (1, 1, 1) fun ⟨j, k, t⟩ ↦ ?_
      fin_cases j <;> fin_cases k <;> fin_cases t <;>
        simp [slotUsage_def, ex_distC, ex_distS, ex_arrC, ex_arrS, ex_waitC, ex_waitS, ex_cap,
          ex_slotDur, ex_distMaxC, ex_distMaxS, TradingInstance.spatialIndC_eq_one_iff,
          TradingInstance.spatialIndS_eq_one_iff, TradingInstance.temporalInd_eq_one_iff,
          TradingInstance.slotIndC_eq_one_iff, TradingInstance.slotIndS_eq_one_iff] <;> norm_num
    have hs1 : selectSession exampleTradingInstance .suitability 25 (fun _ ↦ 0)
        (insert ⟨0, 0, 0, 0⟩ ∅) (1 : Fin 2) = some (1, 1, 1) := by
      rw [selectSession_def, hc1]; exact bestByScore_singleton _ _ _
    rw [hs1, ex_matching]; ext s; simp [or_comm]
  have hv1 : 0 < violC1 exampleInfeasibleList := by decide
  have hv2 : 0 < violC2 exampleInfeasibleList := by decide
  have hv3 : 0 < violC3 exampleTradingInstance exampleInfeasibleList := by
    rw [Nat.pos_iff_ne_zero, ne_eq, violC3_eq_zero_iff]; push Not
    exact ⟨0, 0, by rw [ex_cap]; exact show 1 < _ by decide⟩
  have hv4 : 0 < violC4 exampleTradingInstance exampleInfeasibleList := by
    rw [Nat.pos_iff_ne_zero, ne_eq, violC4_eq_zero_iff]; push Not
    refine ⟨⟨0, 1, 0, 0⟩, by decide, fun _ h ↦ ?_⟩
    rw [TradingInstance.spatialIndS_eq_one_iff, ex_distS, ex_distMaxS] at h; norm_num at h
  have hv5 : 0 < violC5 exampleTradingInstance exampleInfeasibleList := by
    rw [Nat.pos_iff_ne_zero, ne_eq, violC5_eq_zero_iff]; push Not
    refine ⟨⟨0, 0, 0, 1⟩, by decide, fun h ↦ ?_⟩
    rw [TradingInstance.temporalInd_eq_one_iff, TradingInstance.slotIndC_eq_one_iff, ex_arrC,
      ex_slotDur] at h; norm_num at h
  have hv6 : 0 < violC6 exampleInfeasibleList := by decide
  have hvt : 0 < totalViolation exampleTradingInstance exampleInfeasibleList := by
    rw [totalViolation_def]; omega
  have hrep : repairFeasibility exampleTradingInstance 1 1 exampleInfeasibleList =
      exampleMatching := by
    have hstep1 : step1Filter exampleTradingInstance exampleInfeasibleList = exampleMatching := by
      ext s; rw [mem_step1Filter_iff, mem_feasibleUniverse_example_iff, ex_matching]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, by rintro (rfl | rfl) <;> refine ⟨?_, by simp⟩ <;> decide⟩
    rw [repairFeasibility_def, hstep1, step2ConsumerRepair_def,
      selectBestPerFiber_eq_self _ _ hfeas.consumer_card_le_one, step3ProviderRepair_def,
      selectBestPerFiber_eq_self _ _ hfeas.provider_card_le_one,
      step4CapacityRepair_eq_self _ _ _ hfeas.wcp_slot_card_le_cap]
  have hviol0 := totalViolation_repairFeasibility exampleTradingInstance 1 1 exampleInfeasibleList
  have hidem := repairFeasibility_eq_of_isSessionSetFeasible exampleTradingInstance 1 1
    (Finset.toList_toFinset exampleMatching) hfeas
  have heval : (evaluateFitness exampleTradingInstance
      [(repairFeasibility exampleTradingInstance 1 1 exampleInfeasibleList).toList]).head?.map
        (fun r ↦ (r.f1, r.f2, r.f3, r.f4, r.viol)) = some (2, 45, 7 / 10, 9 / 8, 0) := by
    rw [evaluateFitness_def, List.map_cons, List.map_nil, List.head?_cons, Option.map_some]
    dsimp only; rw [hviol0, hrep]
    have hob := evalObjectives_eq_milp_of_nodup exampleTradingInstance (Finset.nodup_toList
      (repairFeasibility exampleTradingInstance 1 1 exampleInfeasibleList))
    rw [Finset.toList_toFinset, hrep] at hob
    have hw := exampleMatching_witness
    rw [hob.1, hob.2.1, hob.2.2.1, hob.2.2.2, hw.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.2.1]
  exact ⟨hinit, ⟨hv1, hv2, hv3, hv4, hv5, hv6, hvt⟩, hrep, hviol0, hidem, heval⟩

/-- Multi-conflict `TradingInstance (Fin 3) (Fin 3) (Fin 1) 1` where every session is
spatiotemporally feasible, exercising consumer, provider, and WCP-slot capacity pruning inside
`repairFeasibility`. -/
noncomputable def conflictWitnessInstance : TradingInstance (Fin 3) (Fin 3) (Fin 1) 1 where
  distC _ _ := 2; distS _ _ := 2; arrC _ _ := 1 / 2; arrS _ _ := 1 / 2; waitC _ := 1; waitS _ := 1
  demandC i := (i.1 : ℝ) + 2; supplyS j := 2 * (j.1 : ℝ) + 1; chargeSpeed _ := 10; cap _ _ := 1
  slotDur := 1; distMaxC := 10; distMaxS := 10; rawScoreC _ _ := 0; rawScoreS _ _ := 0
  distNorm := 10; waitNorm := 1; weightDist := 1 / 2; weightWait := 1 / 2

private lemma conflictWitnessInstance_mem_univ (s : Session (Fin 3) (Fin 3) (Fin 1) 1) :
    s ∈ feasibleUniverse conflictWitnessInstance := by
  rw [mem_feasibleUniverse_iff_bounds]
  have hsl : s.slot = 0 := Fin.ext (Nat.lt_one_iff.mp s.slot.isLt)
  refine ⟨by change (2 : ℝ) ≤ 10; norm_num, by change (2 : ℝ) ≤ 10; norm_num,
    by change |(1 / 2 : ℝ) - 1 / 2| ≤ min 1 1; norm_num, ?_, ?_⟩ <;>
    · first | rw [TradingInstance.slotIndC_eq_one_iff, hsl] |
        rw [TradingInstance.slotIndS_eq_one_iff, hsl]
      change ((0 : Fin 1).1 : ℝ) * 1 ≤ 1 / 2 ∧ (1 / 2 : ℝ) < (((0 : Fin 1).1 : ℝ) + 1) * 1
      simp only [Fin.val_zero]; norm_num

private lemma conflict_mem_elim {s : Session (Fin 3) (Fin 3) (Fin 1) 1}
    (hs : s ∈ ({⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨2, 2, 0, 0⟩} :
      Finset (Session (Fin 3) (Fin 3) (Fin 1) 1))) :
    s = ⟨0, 0, 0, 0⟩ ∨ s = ⟨0, 1, 0, 0⟩ ∨ s = ⟨1, 1, 0, 0⟩ ∨ s = ⟨2, 2, 0, 0⟩ := by
  simpa using hs

/-- Non-vacuity witness exercising all four repair stages on `conflictWitnessInstance`:
`[⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨2, 2, 0, 0⟩]` has strictly positive violations and
repairs uniquely to `{⟨2, 2, 0, 0⟩}` with `totalViolation = 0`. -/
theorem conflictRepair_witness :
    let x : List (Session (Fin 3) (Fin 3) (Fin 1) 1) :=
      [⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨2, 2, 0, 0⟩]
    0 < totalViolation conflictWitnessInstance x ∧
      repairFeasibility conflictWitnessInstance 0 0 x = {⟨2, 2, 0, 0⟩} ∧
      totalViolation conflictWitnessInstance
        (repairFeasibility conflictWitnessInstance 0 0 x).toList = 0 := by
  intro x
  have hviol_pos : 0 < totalViolation conflictWitnessInstance x := by
    have hv1 : 0 < violC1 x := by decide
    rw [totalViolation_def]; omega
  have hscore : ∀ i j : Fin 3, repairScore conflictWitnessInstance 0 0 ⟨i, j, 0, 0⟩ =
      min ((i.1 : ℝ) + 2) (2 * (j.1 : ℝ) + 1) / 2 := by
    intro i j; rw [repairScore_mk]
    simp only [zero_mul, sub_zero, TradingInstance.pairSuit_def, TradingInstance.maxTransfer_def,
      pairSuitability_eq_mean, transferCap_def]
    change ((suitabilityProb 0 + suitabilityProb 0) / 2) *
        min ((i.1 : ℝ) + 2) (min (2 * (j.1 : ℝ) + 1) (10 * 1)) =
      min ((i.1 : ℝ) + 2) (2 * (j.1 : ℝ) + 1) / 2
    have hj10 : 2 * (j.1 : ℝ) + 1 ≤ 10 * 1 := by
      have hj : (j.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.2
      linarith
    rw [suitabilityProb_zero, min_eq_left hj10]
    have hc : (2⁻¹ + 2⁻¹ : ℝ) / 2 = 2⁻¹ := by norm_num
    rw [hc, mul_comm, div_eq_mul_inv]
  have hstep1 : step1Filter conflictWitnessInstance x =
      {⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨2, 2, 0, 0⟩} := by
    ext s; rw [mem_step1Filter_iff]
    simp only [x, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, conflictWitnessInstance_mem_univ s⟩⟩
  set M₁ := step1Filter conflictWitnessInstance x
  set M₂ := step2ConsumerRepair conflictWitnessInstance 0 0 M₁
  set M₃ := step3ProviderRepair conflictWitnessInstance 0 0 M₂
  have h00_lt : repairScore conflictWitnessInstance 0 0 ⟨0, 0, 0, 0⟩ <
      repairScore conflictWitnessInstance 0 0 ⟨0, 1, 0, 0⟩ := by
    simp only [hscore, Fin.val_zero, Fin.val_one]; norm_num
  have h01_lt : repairScore conflictWitnessInstance 0 0 ⟨0, 1, 0, 0⟩ <
      repairScore conflictWitnessInstance 0 0 ⟨1, 1, 0, 0⟩ := by
    simp only [hscore, Fin.val_zero, Fin.val_one]; norm_num
  have h11_lt : repairScore conflictWitnessInstance 0 0 ⟨1, 1, 0, 0⟩ <
      repairScore conflictWitnessInstance 0 0 ⟨2, 2, 0, 0⟩ := by
    simp only [hscore, Fin.val_one, Fin.val_two]; norm_num
  have h00_not2 : (⟨0, 0, 0, 0⟩ : Session (Fin 3) (Fin 3) (Fin 1) 1) ∉ M₂ :=
    fun h00 ↦ h00_lt.not_ge (step2ConsumerRepair_optimal h00 (by rw [hstep1]; simp) rfl)
  have h11_in2 : (⟨1, 1, 0, 0⟩ : Session (Fin 3) (Fin 3) (Fin 1) 1) ∈ M₂ := by
    refine mem_selectBestPerFiber_of_unique _ _ (by rw [hstep1]; simp) fun b hb _ ↦ ?_
    rw [hstep1] at hb; rcases conflict_mem_elim hb with rfl | rfl | rfl | rfl <;> simp_all
  have h01_not3 : (⟨0, 1, 0, 0⟩ : Session (Fin 3) (Fin 3) (Fin 1) 1) ∉ M₃ :=
    fun h01 ↦ h01_lt.not_ge (step3ProviderRepair_optimal h01 h11_in2 rfl)
  have h22_in2 : (⟨2, 2, 0, 0⟩ : Session (Fin 3) (Fin 3) (Fin 1) 1) ∈ M₂ := by
    refine mem_selectBestPerFiber_of_unique _ _ (by rw [hstep1]; simp) fun b hb _ ↦ ?_
    rw [hstep1] at hb; rcases conflict_mem_elim hb with rfl | rfl | rfl | rfl <;> simp_all
  have h22_in3 : (⟨2, 2, 0, 0⟩ : Session (Fin 3) (Fin 3) (Fin 1) 1) ∈ M₃ := by
    refine mem_selectBestPerFiber_of_unique _ _ h22_in2 fun b hb _ ↦ ?_
    have hb1 := step2ConsumerRepair_subset _ _ _ _ hb; rw [hstep1] at hb1
    rcases conflict_mem_elim hb1 with rfl | rfl | rfl | rfl <;> simp_all
  have hrep : repairFeasibility conflictWitnessInstance 0 0 x = {⟨2, 2, 0, 0⟩} := by
    rw [repairFeasibility_def]
    change step4CapacityRepair conflictWitnessInstance 0 0 M₃ = {⟨2, 2, 0, 0⟩}
    have h4_le : (step4CapacityRepair conflictWitnessInstance 0 0 M₃).card ≤ 1 := by
      have hf : step4CapacityRepair conflictWitnessInstance 0 0 M₃ =
          (step4CapacityRepair conflictWitnessInstance 0 0 M₃).filter
            (fun s ↦ s.wcp = 0 ∧ s.slot = 0) := by
        ext s; simp only [Finset.mem_filter, iff_self_and]; intro _
        exact ⟨Fin.ext (Nat.lt_one_iff.mp s.wcp.isLt), Fin.ext (Nat.lt_one_iff.mp s.slot.isLt)⟩
      rw [hf]; exact step4CapacityRepair_wcp_slot_card_le_cap conflictWitnessInstance 0 0 M₃ 0 0
    obtain ⟨s₄, hs₄⟩ := step4CapacityRepair_nonempty conflictWitnessInstance 0 0 ⟨_, h22_in3⟩
      (fun _ _ ↦ by change 0 < 1; norm_num)
    have h22_mem4 : (⟨2, 2, 0, 0⟩ : Session (Fin 3) (Fin 3) (Fin 1) 1) ∈
        step4CapacityRepair conflictWitnessInstance 0 0 M₃ := by
      by_contra hnot
      have hle := step4CapacityRepair_optimal hs₄ h22_in3 hnot
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      have hs₃ := step4CapacityRepair_subset _ _ _ _ hs₄
      have hs₁ := (step3ProviderRepair_subset _ _ _ _).trans
        (step2ConsumerRepair_subset _ _ _ _) hs₃
      rw [hstep1] at hs₁
      rcases conflict_mem_elim hs₁ with rfl | rfl | rfl | rfl
      · exact absurd (step3ProviderRepair_subset _ _ _ _ hs₃) h00_not2
      · exact absurd hs₃ h01_not3
      · exact h11_lt.not_ge hle
      · exact hnot hs₄
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h22_mem4, fun s hs ↦
      Finset.card_le_one.mp h4_le s hs _ h22_mem4⟩
  exact ⟨hviol_pos, hrep, totalViolation_repairFeasibility conflictWitnessInstance 0 0 x⟩

end Witnesses

end Papers.arxiv_2609_10551
