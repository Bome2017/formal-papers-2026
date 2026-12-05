module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyuan Yang, Charles Yuan, "The
   Time-Space Complexity of Checking Multiple Assertions in Quantum Programs", arXiv:2607.11665,
   https://arxiv.org/abs/2607.11665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11665.SharedTransfer

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Complexity of the `ListAll` Task (Section 7)

This module formalizes Section 7 (`sec:listAll`, `main.tex:462-529`) of `arXiv:2607.11665`:
- Theorem `thm:multi-round-list-lb` (`multi_round_list_lb`): any `T`-round strategy solving
  `ListAll` satisfies `S * T ≥ n`.
- Strategy `str:multi-round-listAll` (`partitionedFullReporting`) and Theorem
  `thm:multi-round-list-ub` (`multi_round_list_ub`): for every `1 ≤ T`, a disjoint `T`-round
  strategy solving `ListAll` with `S = ⌈n / T⌉` ancillas per round (`S * T ≤ n + T`), one
  checker call per assertion (`C = 1`), `M = n` total measurements, and zero ancilla-processing
  gates (`G = 0`).
- Corollary `cor:single-round-list-complexity` (`single_round_list_complexity`): tight
  single-round complexity `S = Θ(n)` (exact optimal `S = n`).
- Theorem `thm:multi-round-list-complexity` (`multi_round_list_complexity`): for all
  `1 ≤ T ≤ n`, tight multi-round complexity `S = Θ(n / T)` (`n ≤ S * T ≤ 2 * n`).
-/

public section

namespace Papers.arxiv_2607_11665

open Matrix Finset Cslib.Quantum

/-! ### Lower bound (Theorem `thm:multi-round-list-lb`) -/

/-- **Theorem `thm:multi-round-list-lb` (`main.tex:468-478`)**:
For any `T`-round strategy `S` solving `ListAll` with at most `s` ancillas per round,
`n ≤ s * T`. -/
theorem multi_round_list_lb_of_le {n T s : ℕ} (S : Strategy n T)
    (hs : ∀ t : Fin T, (S.rounds t).ancillas ≤ s)
    (hS : S.SolvesTask (@taskList n)) :
    n ≤ s * T := by
  rw [Strategy.solvesTask_iff] at hS
  rcases hS with ⟨dec, hdec⟩
  have hex : ∀ x : Fin n → Bool,
      ∃ R : S.Transcript, 0 < S.transcriptProb (witnessProgram x) R :=
    fun x => S.exists_pos_transcriptProb (witnessProgram x)
  choose witnessR hwitnessR using hex
  have hinj : Function.Injective witnessR := by
    intro x y hxy
    have hx : dec (witnessR x) = taskList x :=
      hdec 1 (witnessProgram x) x (hasDeterministicFailurePattern_witnessProgram x) _ (hwitnessR x)
    have hy : dec (witnessR y) = taskList y :=
      hdec 1 (witnessProgram y) y (hasDeterministicFailurePattern_witnessProgram y) _ (hwitnessR y)
    rw [hxy] at hx
    exact taskList_injective n (hx.symm.trans hy)
  have hcard_le : Fintype.card (Fin n → Bool) ≤ Fintype.card S.Transcript :=
    Fintype.card_le_of_injective witnessR hinj
  have hlhs : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hrhs : Fintype.card S.Transcript ≤ 2 ^ (s * T) := by
    calc Fintype.card S.Transcript
        = ∏ t : Fin T, Fintype.card (Readout (S.rounds t)) := Fintype.card_pi
      _ = ∏ t : Fin T, 2 ^ (S.rounds t).measured.card := by
            refine Finset.prod_congr rfl fun t _ => ?_
            simp
      _ ≤ ∏ _t : Fin T, 2 ^ s := by
            refine Finset.prod_le_prod fun t _ => ?_
            have hcard_m : (S.rounds t).measured.card ≤ (S.rounds t).ancillas := by
              calc (S.rounds t).measured.card
                  ≤ (Finset.univ : Finset (Fin (S.rounds t).ancillas)).card :=
                      Finset.card_le_univ _
                _ = (S.rounds t).ancillas := by simp
            exact Nat.pow_le_pow_right (by norm_num) (hcard_m.trans (hs t))
      _ = (2 ^ s) ^ T := by simp
      _ = 2 ^ (s * T) := (Nat.pow_mul 2 s T).symm
  have hpow : 2 ^ n ≤ 2 ^ (s * T) := by omega
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

/-- **Theorem `thm:multi-round-list-lb` (`main.tex:468-478`)**, stated with `S.spaceBudget`. -/
theorem multi_round_list_lb {n T : ℕ} (S : Strategy n T)
    (hS : S.SolvesTask (@taskList n)) :
    n ≤ S.spaceBudget * T :=
  multi_round_list_lb_of_le S S.ancillas_le_spaceBudget hS

/-! ### Constructive upper bound (`str:multi-round-listAll`, `thm:multi-round-list-ub`) -/

/-- Ceiling division `⌈n / T⌉ = (n + T - 1) / T`. -/
def ceilDiv (n T : ℕ) : ℕ :=
  (n + T - 1) / T

theorem le_ceilDiv_mul {n T : ℕ} (hT : 1 ≤ T) : n ≤ ceilDiv n T * T := by
  rw [ceilDiv]
  have hmod := Nat.div_add_mod (n + T - 1) T
  have hlt : (n + T - 1) % T < T := Nat.mod_lt _ (by omega)
  have hmul : (n + T - 1) / T * T = T * ((n + T - 1) / T) := Nat.mul_comm _ _
  omega

theorem ceilDiv_mul_le (n T : ℕ) : ceilDiv n T * T ≤ n + T - 1 := by
  rw [ceilDiv]
  exact Nat.div_mul_le_self (n + T - 1) T

theorem ceilDiv_one (n : ℕ) : ceilDiv n 1 = n := by
  simp [ceilDiv]

private theorem sub_mul_lt_of_lt_succ_mul {a b s : ℕ} (h1 : a * s ≤ b) (h2 : b < (a + 1) * s) :
    b - a * s < s := by
  have hadd : (a + 1) * s = a * s + s := Nat.add_one_mul a s
  omega

/-- Enabled contiguous index block `E_t = {i | t * s ≤ i < (t + 1) * s}` of round `t`
in Strategy `str:multi-round-listAll`. -/
def partitionBlock (n T : ℕ) (t : Fin T) : Finset (Fin n) :=
  let s := ceilDiv n T
  Finset.univ.filter fun i : Fin n => t.1 * s ≤ i.1 ∧ i.1 < (t.1 + 1) * s

theorem mem_partitionBlock {n T : ℕ} {t : Fin T} {i : Fin n} :
    i ∈ partitionBlock n T t ↔
      t.1 * ceilDiv n T ≤ i.1 ∧ i.1 < (t.1 + 1) * ceilDiv n T := by
  simp [partitionBlock]

theorem partitionBlock_disjoint (n T : ℕ) {t₁ t₂ : Fin T} (hne : t₁ ≠ t₂) :
    Disjoint (partitionBlock n T t₁) (partitionBlock n T t₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_partitionBlock] at hi₁ hi₂
  have hval : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hstep : (t₁.1 + 1) * ceilDiv n T ≤ t₂.1 * ceilDiv n T :=
      Nat.mul_le_mul_right _ hlt
    omega
  · have hstep : (t₂.1 + 1) * ceilDiv n T ≤ t₁.1 * ceilDiv n T :=
      Nat.mul_le_mul_right _ hgt
    omega

theorem partitionBlock_card_le (n T : ℕ) (t : Fin T) :
    (partitionBlock n T t).card ≤ ceilDiv n T := by
  let s := ceilDiv n T
  have hinj : ∀ a ∈ partitionBlock n T t, ∀ b ∈ partitionBlock n T t,
      a.1 - t.1 * s = b.1 - t.1 * s → a = b := by
    intro a ha b hb heq
    rw [mem_partitionBlock] at ha hb
    dsimp only [s] at heq
    exact Fin.ext (by omega)
  have hsub : (partitionBlock n T t).image (fun i : Fin n => i.1 - t.1 * s) ⊆ Finset.range s := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [mem_partitionBlock] at hi
    exact Finset.mem_range.mpr (sub_mul_lt_of_lt_succ_mul hi.1 hi.2)
  calc (partitionBlock n T t).card
      = ((partitionBlock n T t).image (fun i : Fin n => i.1 - t.1 * s)).card :=
          (Finset.card_image_of_injOn fun a ha b hb h => hinj a ha b hb h).symm
    _ ≤ (Finset.range s).card := Finset.card_le_card hsub
    _ = s := Finset.card_range s

private theorem ceilDiv_pos_of_fin {n T : ℕ} (hT : 1 ≤ T) (i : Fin n) : 0 < ceilDiv n T := by
  have hle := le_ceilDiv_mul (n := n) hT
  have hi2 := i.2
  by_contra h0
  have hs0 : ceilDiv n T = 0 := by omega
  rw [hs0, zero_mul] at hle
  omega

private theorem div_ceilDiv_lt {n T : ℕ} (hT : 1 ≤ T) (i : Fin n) : i.1 / ceilDiv n T < T := by
  rw [Nat.div_lt_iff_lt_mul (ceilDiv_pos_of_fin hT i)]
  calc i.1 < n := i.2
    _ ≤ ceilDiv n T * T := le_ceilDiv_mul hT
    _ = T * ceilDiv n T := Nat.mul_comm _ _

theorem exists_mem_partitionBlock {n T : ℕ} (hT : 1 ≤ T) (i : Fin n) :
    ∃ t : Fin T, i ∈ partitionBlock n T t := by
  have hspos := ceilDiv_pos_of_fin hT i
  have htlt := div_ceilDiv_lt hT i
  refine ⟨⟨i.1 / ceilDiv n T, htlt⟩, ?_⟩
  rw [mem_partitionBlock]
  refine ⟨Nat.div_mul_le_self i.1 (ceilDiv n T), ?_⟩
  have hmod := Nat.div_add_mod i.1 (ceilDiv n T)
  have hlt := Nat.mod_lt i.1 hspos
  have hcomm : i.1 / ceilDiv n T * ceilDiv n T = ceilDiv n T * (i.1 / ceilDiv n T) :=
    Nat.mul_comm _ _
  have hmul : (i.1 / ceilDiv n T + 1) * ceilDiv n T =
      i.1 / ceilDiv n T * ceilDiv n T + ceilDiv n T := Nat.add_one_mul _ _
  dsimp only
  omega

/-- Round-`t` instrumentation of **Strategy `str:multi-round-listAll` (Partitioned Full Reporting,
`main.tex:489-495`)**: enables the contiguous block `partitionBlock n T t`, allocates `s = ⌈n / T⌉`
ancillas (one per enabled slot), checks each enabled assertion once with zero ancilla-processing
gates, and measures exactly the ancillas corresponding to enabled assertions. -/
def partitionedRound (n T : ℕ) (t : Fin T) : Instrumentation n :=
  let s := ceilDiv n T
  { ancillas := s
    enabled := partitionBlock n T t
    block := fun i =>
      if h : t.1 * s ≤ i.1 ∧ i.1 < (t.1 + 1) * s then
        [.checker ⟨i.1 - t.1 * s, sub_mul_lt_of_lt_succ_mul h.1 h.2⟩]
      else
        []
    measured := (partitionBlock n T t).attach.image fun i =>
      ⟨i.1.1 - t.1 * s, by
        have hi := (Finset.mem_filter.mp i.2).2
        exact sub_mul_lt_of_lt_succ_mul hi.1 hi.2⟩ }

/-- **Strategy `str:multi-round-listAll` (Partitioned Full Reporting, `main.tex:489-495`)**. -/
def partitionedFullReporting (n T : ℕ) : Strategy n T where
  rounds t := partitionedRound n T t

theorem partitionedFullReporting_isDisjoint (n T : ℕ) :
    (partitionedFullReporting n T).isDisjoint := by
  rw [Strategy.isDisjoint_iff]
  intro t₁ t₂ hne
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [partitionedFullReporting, partitionedRound, partitionBlock, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi₁ hi₂
  have hval : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hstep : (t₁.1 + 1) * ceilDiv n T ≤ t₂.1 * ceilDiv n T :=
      Nat.mul_le_mul_right _ hlt
    omega
  · have hstep : (t₂.1 + 1) * ceilDiv n T ≤ t₁.1 * ceilDiv n T :=
      Nat.mul_le_mul_right _ hgt
    omega

theorem partitionedFullReporting_ancillas (n T : ℕ) (t : Fin T) :
    ((partitionedFullReporting n T).rounds t).ancillas = ceilDiv n T := by
  rfl

theorem partitionedFullReporting_spaceBudget {n T : ℕ} (hT : 1 ≤ T) :
    (partitionedFullReporting n T).spaceBudget = ceilDiv n T := by
  rw [Strategy.spaceBudget_eq]
  apply le_antisymm
  · exact Finset.sup_le fun t _ => le_refl _
  · exact Finset.le_sup (f := fun t : Fin T => ((partitionedFullReporting n T).rounds t).ancillas)
      (Finset.mem_univ ⟨0, hT⟩)

/-- Total number of terminal measurements across all rounds of `partitionedFullReporting` is `n`
(`M = n`, `main.tex:507`). -/
theorem partitionedFullReporting_total_measurements {n T : ℕ} (hT : 1 ≤ T) :
    ∑ t : Fin T, ((partitionedFullReporting n T).rounds t).measured.card = n := by
  have hcard_round : ∀ t : Fin T,
      ((partitionedFullReporting n T).rounds t).measured.card = (partitionBlock n T t).card := by
    intro t
    let f : { i // i ∈ partitionBlock n T t } → Fin (ceilDiv n T) := fun i =>
      ⟨i.1.1 - t.1 * ceilDiv n T, by
        have hi := (Finset.mem_filter.mp i.2).2
        exact sub_mul_lt_of_lt_succ_mul hi.1 hi.2⟩
    change ((partitionBlock n T t).attach.image f).card = (partitionBlock n T t).card
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro a b hab
      have ha := (Finset.mem_filter.mp a.2).2
      have hb := (Finset.mem_filter.mp b.2).2
      have hval : a.1.1 - t.1 * ceilDiv n T = b.1.1 - t.1 * ceilDiv n T := congrArg Fin.val hab
      exact Subtype.ext (Fin.ext (by omega))
  simp_rw [hcard_round]
  rw [← Finset.card_biUnion]
  · have hunion : Finset.univ.biUnion (partitionBlock n T) = (Finset.univ : Finset (Fin n)) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact exists_mem_partitionBlock hT i
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · intro t₁ _ t₂ _ hne
    exact (Strategy.isDisjoint_iff _).mp (partitionedFullReporting_isDisjoint n T) t₁ t₂ hne

private theorem segmentUnitary_partitionedRound_ket {n T : ℕ} (t : Fin T) (F : Fin n → Bool)
    (k : ℕ) (hk : k ≤ n) :
    Matrix.toEuclideanCLM (n := Fin (partitionedRound n T t).ancillas → Bool) (𝕜 := ℂ)
      (segmentUnitary (inducedUTS (partitionedRound n T t)) 0 k (by omega)
        (fun j => F ⟨j.1, by omega⟩)).1
      (ket (zeroBits (partitionedRound n T t).ancillas)) =
      ket (fun a : Fin (partitionedRound n T t).ancillas =>
        if h : t.1 * ceilDiv n T + a.1 < k then F ⟨t.1 * ceilDiv n T + a.1, by omega⟩
        else false) := by
  induction k with
  | zero =>
    rw [segmentUnitary_zero, OneMemClass.coe_one, map_one, one_apply_eq_self]
    congr 1
    ext a
    simp
  | succ k ih =>
    have hlt : k < n := by omega
    have hseg := segmentUnitary_succ (inducedUTS (partitionedRound n T t)) 0 k (by omega)
      (fun j : Fin (k + 1) => F ⟨j.1, by omega⟩)
    have hcoe : (segmentUnitary (inducedUTS (partitionedRound n T t)) 0 (k + 1) (by omega)
        (fun j => F ⟨j.1, by omega⟩)).1 =
        (inducedAncillaUnitary (partitionedRound n T t) ⟨k, hlt⟩ (F ⟨k, hlt⟩)).1 *
        (segmentUnitary (inducedUTS (partitionedRound n T t)) 0 k (by omega)
          (fun j => F ⟨j.1, by omega⟩)).1 := by
      simpa only [inducedUTS_trans, zero_add, Submonoid.coe_mul, Fin.val_castSucc] using
        congrArg Subtype.val hseg
    rw [hcoe, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih (by omega)]
    by_cases hmem : t.1 * ceilDiv n T ≤ k ∧ k < (t.1 + 1) * ceilDiv n T
    · have hen : (⟨k, hlt⟩ : Fin n) ∈ (partitionedRound n T t).enabled := by
        simp [partitionedRound, partitionBlock, hmem]
      have hblock : (partitionedRound n T t).block ⟨k, hlt⟩ =
          [.checker ⟨k - t.1 * ceilDiv n T, sub_mul_lt_of_lt_succ_mul hmem.1 hmem.2⟩] := by
        simp [partitionedRound, hmem]
      have hind : inducedAncillaUnitary (partitionedRound n T t) ⟨k, hlt⟩ (F ⟨k, hlt⟩) =
          inducedAncillaOp (partitionedRound n T t).ancillas (F ⟨k, hlt⟩)
            (.checker ⟨k - t.1 * ceilDiv n T, sub_mul_lt_of_lt_succ_mul hmem.1 hmem.2⟩) := by
        rw [inducedAncillaUnitary_eq]
        simp only [hen, ↓reduceIte, hblock, inducedAncillaBlock_cons,
          inducedAncillaBlock_nil, one_mul]
      rw [hind]
      cases hFk : F ⟨k, hlt⟩
      · rw [inducedAncillaOp_checker_false, OneMemClass.coe_one, map_one, one_apply_eq_self]
        congr 1
        ext a
        by_cases ha : t.1 * ceilDiv n T + a.1 = k
        · have h1 : ¬ t.1 * ceilDiv n T + a.1 < k := by omega
          have h2 : t.1 * ceilDiv n T + a.1 < k + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hidx : (⟨t.1 * ceilDiv n T + a.1, by omega⟩ : Fin n) = ⟨k, hlt⟩ := Fin.ext ha
          rw [hidx, hFk]
        · by_cases hlt1 : t.1 * ceilDiv n T + a.1 < k
          · have hlt2 : t.1 * ceilDiv n T + a.1 < k + 1 := by omega
            simp [hlt1, hlt2]
          · have hlt2 : ¬ t.1 * ceilDiv n T + a.1 < k + 1 := by omega
            simp [hlt1, hlt2]
      · rw [inducedAncillaOp_checker_true]
        change Matrix.toEuclideanCLM
            (n := Fin (partitionedRound n T t).ancillas → Bool) (𝕜 := ℂ)
            (ancillaBitFlip (partitionedRound n T t).ancillas
              ⟨k - t.1 * ceilDiv n T, sub_mul_lt_of_lt_succ_mul hmem.1 hmem.2⟩) _ = _
        rw [toEuclideanCLM_ancillaBitFlip_ket]
        congr 1
        ext a
        by_cases ha : a = ⟨k - t.1 * ceilDiv n T, sub_mul_lt_of_lt_succ_mul hmem.1 hmem.2⟩
        · subst ha
          have heq : t.1 * ceilDiv n T + (k - t.1 * ceilDiv n T) = k := by omega
          have h1 : ¬ t.1 * ceilDiv n T + (k - t.1 * ceilDiv n T) < k := by omega
          have h2 : t.1 * ceilDiv n T + (k - t.1 * ceilDiv n T) < k + 1 := by omega
          simp only [Function.update_self, h1, h2, ↓reduceDIte, Bool.not_false]
          have hidx : (⟨t.1 * ceilDiv n T + (k - t.1 * ceilDiv n T), by omega⟩ : Fin n) =
              ⟨k, hlt⟩ := Fin.ext heq
          rw [hidx, hFk]
        · simp only [Function.update, ha, ↓reduceDIte]
          have hne : t.1 * ceilDiv n T + a.1 ≠ k := by
            intro heq
            apply ha
            ext
            dsimp
            omega
          by_cases hlt1 : t.1 * ceilDiv n T + a.1 < k
          · have hlt2 : t.1 * ceilDiv n T + a.1 < k + 1 := by omega
            simp [hlt1, hlt2]
          · have hlt2 : ¬ t.1 * ceilDiv n T + a.1 < k + 1 := by omega
            simp [hlt1, hlt2]
    · have hen : (⟨k, hlt⟩ : Fin n) ∉ (partitionedRound n T t).enabled := by
        simp [partitionedRound, partitionBlock, hmem]
      rw [inducedAncillaUnitary_eq]
      simp only [hen, ↓reduceIte, OneMemClass.coe_one, map_one, one_apply_eq_self]
      congr 1
      ext a
      have hne : t.1 * ceilDiv n T + a.1 ≠ k := by
        intro heq
        apply hmem
        have ha : a.1 < ceilDiv n T := a.2
        have hadd : (t.1 + 1) * ceilDiv n T = t.1 * ceilDiv n T + ceilDiv n T := Nat.add_one_mul _ _
        omega
      by_cases hlt1 : t.1 * ceilDiv n T + a.1 < k
      · have hlt2 : t.1 * ceilDiv n T + a.1 < k + 1 := by omega
        simp [hlt1, hlt2]
      · have hlt2 : ¬ t.1 * ceilDiv n T + a.1 < k + 1 := by omega
        simp [hlt1, hlt2]

/-- **Strategy `str:multi-round-listAll` solves `ListAll`** for every `1 ≤ T`. -/
theorem partitionedFullReporting_solves_listAll {n T : ℕ} (hT : 1 ≤ T) :
    (partitionedFullReporting n T).SolvesTask (@taskList n) := by
  rw [Strategy.solvesTask_iff]
  let dec : (partitionedFullReporting n T).Transcript → Finset (Fin n) := fun R =>
    Finset.univ.filter fun i : Fin n =>
      if hs : 0 < ceilDiv n T then
        if ht : i.1 / ceilDiv n T < T then
          let t : Fin T := ⟨i.1 / ceilDiv n T, ht⟩
          have hmem : i ∈ partitionBlock n T t := by
            simp only [partitionBlock, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Nat.div_mul_le_self i.1 (ceilDiv n T), ?_⟩
            have hmod := Nat.div_add_mod i.1 (ceilDiv n T)
            have hlt := Nat.mod_lt i.1 hs
            have hcomm : i.1 / ceilDiv n T * ceilDiv n T = ceilDiv n T * (i.1 / ceilDiv n T) :=
              Nat.mul_comm _ _
            have hmul : (i.1 / ceilDiv n T + 1) * ceilDiv n T =
                i.1 / ceilDiv n T * ceilDiv n T + ceilDiv n T := Nat.add_one_mul _ _
            change i.1 < (i.1 / ceilDiv n T + 1) * ceilDiv n T
            omega
          let a : Fin ((partitionedFullReporting n T).rounds t).ancillas :=
            ⟨i.1 - t.1 * ceilDiv n T, by
              have hi := (Finset.mem_filter.mp hmem).2
              exact sub_mul_lt_of_lt_succ_mul hi.1 hi.2⟩
          have ha : a ∈ ((partitionedFullReporting n T).rounds t).measured := by
            change a ∈ (partitionBlock n T t).attach.image _
            exact Finset.mem_image.mpr ⟨⟨i, hmem⟩, Finset.mem_attach _ _, rfl⟩
          R t ⟨a, ha⟩ = true
        else false
      else false
  refine ⟨dec, fun q Q F hF R hpos => ?_⟩
  have hread : ∀ t : Fin T,
      R t = restrictReadout ((partitionedFullReporting n T).rounds t)
        (fun a : Fin ((partitionedFullReporting n T).rounds t).ancillas =>
          if h : t.1 * ceilDiv n T + a.1 < n then F ⟨t.1 * ceilDiv n T + a.1, h⟩ else false) := by
    intro t
    have htpos : 0 < readoutProb ((partitionedFullReporting n T).rounds t)
        (execFinalState ((partitionedFullReporting n T).rounds t) Q) (R t) := by
      by_contra hle
      have h0 : readoutProb ((partitionedFullReporting n T).rounds t)
          (execFinalState ((partitionedFullReporting n T).rounds t) Q) (R t) = 0 :=
        le_antisymm (not_lt.mp hle) (readoutProb_nonneg _ _ _)
      have hprod0 : (partitionedFullReporting n T).transcriptProb Q R = 0 := by
        rw [Strategy.transcriptProb_eq]
        exact Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    rw [execFinalState_deterministic ((partitionedFullReporting n T).rounds t) Q hF,
      readoutProb_prodState ((partitionedFullReporting n T).rounds t)
        (norm_bareFinalState Q)] at htpos
    have hfin : finalState (inducedUTS ((partitionedFullReporting n T).rounds t)) F =
        ket (fun a : Fin ((partitionedFullReporting n T).rounds t).ancillas =>
          if h : t.1 * ceilDiv n T + a.1 < n then F ⟨t.1 * ceilDiv n T + a.1, h⟩ else false) := by
      rw [finalState_eq, inputOperator_eq, inducedUTS_init]
      exact segmentUnitary_partitionedRound_ket t F n (le_refl n)
    rw [hfin] at htpos
    by_contra hne
    have hzero : measureProb
        (ket (fun a : Fin ((partitionedFullReporting n T).rounds t).ancillas =>
          if h : t.1 * ceilDiv n T + a.1 < n then F ⟨t.1 * ceilDiv n T + a.1, h⟩ else false))
        (Finset.univ.filter fun y =>
          restrictReadout ((partitionedFullReporting n T).rounds t) y = R t) = 0 := by
      rw [measureProb]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyr : restrictReadout ((partitionedFullReporting n T).rounds t) y = R t :=
        (Finset.mem_filter.mp hy).2
      have hyn : y ≠ fun a : Fin ((partitionedFullReporting n T).rounds t).ancillas =>
          if h : t.1 * ceilDiv n T + a.1 < n then F ⟨t.1 * ceilDiv n T + a.1, h⟩ else false := by
        intro heq; apply hne; rw [← hyr, heq]
      simp [ket_apply, hyn]
    linarith
  ext i
  simp only [dec, mem_taskList, Finset.mem_filter, Finset.mem_univ, true_and]
  have hspos := ceilDiv_pos_of_fin hT i
  have htlt := div_ceilDiv_lt hT i
  simp only [hspos, htlt, ↓reduceDIte]
  rw [hread ⟨i.1 / ceilDiv n T, htlt⟩, restrictReadout_apply]
  have heq : i.1 / ceilDiv n T * ceilDiv n T + (i.1 - i.1 / ceilDiv n T * ceilDiv n T) = i.1 := by
    have hle := Nat.div_mul_le_self i.1 (ceilDiv n T)
    omega
  have hlt_n : i.1 / ceilDiv n T * ceilDiv n T +
      (i.1 - i.1 / ceilDiv n T * ceilDiv n T) < n := by
    have hi2 := i.2
    omega
  simp only [hlt_n, ↓reduceDIte]
  have hfin_eq : (⟨i.1 / ceilDiv n T * ceilDiv n T +
      (i.1 - i.1 / ceilDiv n T * ceilDiv n T), hlt_n⟩ : Fin n) = i := Fin.ext heq
  rw [hfin_eq]

/-- **Theorem `thm:multi-round-list-ub` (`main.tex:480-501`)**:
For every `1 ≤ T` (in particular every `1 ≤ T ≤ n`), there exists a disjoint `T`-round strategy
solving `ListAll` with `S = ⌈n / T⌉` ancillas per round and `S * T ≤ n + T`. -/
theorem multi_round_list_ub {n T : ℕ} (hT : 1 ≤ T) :
    ∃ S : Strategy n T,
      S.isDisjoint ∧
      S.SolvesTask (@taskList n) ∧
      S.spaceBudget = ceilDiv n T ∧
      S.spaceBudget * T ≤ n + T := by
  refine ⟨partitionedFullReporting n T, partitionedFullReporting_isDisjoint n T,
    partitionedFullReporting_solves_listAll hT, partitionedFullReporting_spaceBudget hT, ?_⟩
  rw [partitionedFullReporting_spaceBudget hT]
  have hle := ceilDiv_mul_le n T
  omega

/-- **Corollary `cor:single-round-list-complexity` (`main.tex:510-517`)**:
The single-round space complexity of `ListAll` is tightly `Θ(n)` (exact optimal space `S = n`). -/
theorem single_round_list_complexity (n : ℕ) :
    (∀ S : Strategy n 1, S.SolvesTask (@taskList n) → n ≤ S.spaceBudget) ∧
    (∃ S : Strategy n 1, S.SolvesTask (@taskList n) ∧ S.spaceBudget = n) := by
  constructor
  · intro S hS
    simpa only [mul_one] using multi_round_list_lb S hS
  · rcases multi_round_list_ub (n := n) (T := 1) (le_refl 1) with ⟨S, _, hsol, hsp, _⟩
    exact ⟨S, hsol, by rw [hsp, ceilDiv_one]⟩

/-- **Theorem `thm:multi-round-list-complexity` (`main.tex:519-528`)**:
For all `1 ≤ T ≤ n`, the multi-round time-space complexity of `ListAll` is tightly `S = Θ(n / T)`:
every `T`-round solver satisfies `(n : ℝ) / T ≤ S.spaceBudget`, and there exists a disjoint
`T`-round solver satisfying `S.spaceBudget ≤ 2 * (n : ℝ) / T`. -/
theorem multi_round_list_complexity {n T : ℕ} (hT1 : 1 ≤ T) (hTn : T ≤ n) :
    (∀ S : Strategy n T, S.SolvesTask (@taskList n) →
      (n : ℝ) / (T : ℝ) ≤ (S.spaceBudget : ℝ)) ∧
    (∃ S : Strategy n T, S.isDisjoint ∧ S.SolvesTask (@taskList n) ∧
      (S.spaceBudget : ℝ) ≤ 2 * ((n : ℝ) / (T : ℝ))) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  constructor
  · intro S hS
    rw [div_le_iff₀ hTpos]
    exact_mod_cast multi_round_list_lb S hS
  · rcases multi_round_list_ub (n := n) hT1 with ⟨S, hdisj, hsol, _, hmul⟩
    refine ⟨S, hdisj, hsol, ?_⟩
    rw [mul_div_assoc', le_div_iff₀ hTpos]
    have h2n : S.spaceBudget * T ≤ 2 * n := by omega
    exact_mod_cast h2n

end Papers.arxiv_2607_11665
