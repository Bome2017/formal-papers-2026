module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16527.ClassicalCircuit
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Pipelined Conditionally-Clean-Ancilla Binary Tree for `MCX`

This module constructs the 3-clock pipelined binary reduction circuit used to realize
logarithmic-depth, linear-size `MCX` with a single clean ancilla qubit (`MCX.lean`).
For `m ≥ 5` controls and one clean ancilla `m`, `exists_mcxPipeline` produces a circuit `P`
of depth `≤ 6 * L` and size `≤ 2 * 2^L` (`L ≤ Nat.log 2 m`), leaving `L` root wires, `2^L`
conditionally-true free wires, and at most `2^L` untouched remainder control wires.

## Main results

* `Papers.arxiv_2603_16527.exists_mcxPipeline`: existence and full correctness/depth/size
  specification of the 3-clock pipelined binary reduction circuit.
-/

public section

namespace Papers.arxiv_2603_16527

/-! ### Stage indexing and wire layout -/

/-- Starting index of stage `j`: `stageStart j = 2^j + j - 1`. Stage `j` owns `2^j` main
wires `[stageStart j, stageStart j + 2^j)` and `1` extra wire `stageStart j + 2^j`. -/
private def stageStart (j : ℕ) : ℕ := 2 ^ j + j - 1

private theorem stageStart_zero : stageStart 0 = 0 := by rfl

private theorem stageStart_succ (j : ℕ) : stageStart (j + 1) = stageStart j + 2 ^ j + 1 := by
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  simp only [stageStart, Nat.pow_succ]
  omega

private theorem stageStart_mono {i j : ℕ} (h : i ≤ j) : stageStart i ≤ stageStart j := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => rw [stageStart_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

private theorem two_pow_le_stageStart {j : ℕ} (hj : 1 ≤ j) : 2 ^ j ≤ stageStart j := by
  simp only [stageStart]; omega

/-- Maximal number of full pipelined stages for `m ≥ 5`: maximal `L` with `stageStart L ≤ m`. -/
private def pipeLevels (m : ℕ) : ℕ :=
  if stageStart (Nat.log 2 m) ≤ m then Nat.log 2 m else Nat.log 2 m - 1

private theorem pipeLevels_spec {m : ℕ} (hm : 5 ≤ m) :
    2 ≤ pipeLevels m ∧
    pipeLevels m ≤ Nat.log 2 m ∧
    stageStart (pipeLevels m) ≤ m ∧
    m < stageStart (pipeLevels m + 1) := by
  unfold pipeLevels
  set k := Nat.log 2 m
  have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ m)
  have hpow_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hsucc : m < stageStart (k + 1) := by simp only [stageStart]; omega
  by_cases hle : stageStart k ≤ m
  · simp only [hle, ite_true]
    exact ⟨hk2, le_rfl, trivial, hsucc⟩
  · simp only [hle, ite_false]
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk_eq : k = 2 := by omega
      have : stageStart k = 5 := by simp [hk_eq, stageStart]
      omega
    have hprev_le : stageStart (k - 1) ≤ m := by
      have hpow_sub : k - 1 ≤ 2 ^ (k - 1) := by
        have := Nat.lt_two_pow_self (n := k - 1); omega
      have h2eq : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
        have h1 : k = (k - 1) + 1 := by omega
        conv_rhs => rw [h1, Nat.pow_succ]
        omega
      simp only [stageStart]
      omega
    have hkm1 : k - 1 + 1 = k := by omega
    refine ⟨by omega, by omega, hprev_le, ?_⟩
    rw [hkm1]; omega

private def mainIdx (i u : ℕ) : ℕ := stageStart i + u
private def extraIdx (j : ℕ) : ℕ := stageStart j + 2 ^ j
private def rootIdx (m j : ℕ) : ℕ := if j = 0 then m else extraIdx (j - 1)

private theorem mainIdx_lt_extraIdx {i u : ℕ} (hu : u < 2 ^ i) : mainIdx i u < extraIdx i := by
  simp only [mainIdx, extraIdx]; omega

private theorem extraIdx_lt_stageStart_succ (j : ℕ) : extraIdx j < stageStart (j + 1) := by
  rw [stageStart_succ]; simp only [extraIdx]; omega

private theorem mainIdx_lt_stageStart_of_lt {i j u : ℕ} (hij : i < j) (hu : u < 2 ^ i) :
    mainIdx i u < stageStart j := by
  calc mainIdx i u < extraIdx i := mainIdx_lt_extraIdx hu
    _ < stageStart (i + 1) := extraIdx_lt_stageStart_succ i
    _ ≤ stageStart j := stageStart_mono hij

private theorem extraIdx_lt_stageStart_of_lt {i j : ℕ} (hij : i < j) :
    extraIdx i < stageStart j := by
  calc extraIdx i < stageStart (i + 1) := extraIdx_lt_stageStart_succ i
    _ ≤ stageStart j := stageStart_mono hij

private theorem mainIdx_inj {i₁ i₂ u₁ u₂ : ℕ} (hu₁ : u₁ < 2 ^ i₁) (hu₂ : u₂ < 2 ^ i₂)
    (heq : mainIdx i₁ u₁ = mainIdx i₂ u₂) : i₁ = i₂ ∧ u₁ = u₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := mainIdx_lt_stageStart_of_lt hlt hu₁
      simp only [mainIdx] at heq h1; omega
    · have h2 := mainIdx_lt_stageStart_of_lt hgt hu₂
      simp only [mainIdx] at heq h2; omega
  subst hi
  simp only [mainIdx] at heq
  exact ⟨rfl, by omega⟩

private theorem mainIdx_ne_extraIdx {i j u : ℕ} (hu : u < 2 ^ i) : mainIdx i u ≠ extraIdx j := by
  intro heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h1 := mainIdx_lt_stageStart_of_lt hlt hu
    simp only [mainIdx, extraIdx] at heq h1; have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
  · have := mainIdx_lt_extraIdx hu; omega
  · have h2 := extraIdx_lt_stageStart_of_lt hgt
    simp only [mainIdx, extraIdx] at heq h2; omega

private theorem extraIdx_inj {j₁ j₂ : ℕ} (heq : extraIdx j₁ = extraIdx j₂) : j₁ = j₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := extraIdx_lt_stageStart_of_lt hlt
    simp only [extraIdx] at heq h1; have : 1 ≤ 2 ^ j₂ := Nat.one_le_two_pow; omega
  · have h2 := extraIdx_lt_stageStart_of_lt hgt
    simp only [extraIdx] at heq h2; have : 1 ≤ 2 ^ j₁ := Nat.one_le_two_pow; omega

/-! ### Pipeline gate layers and disjointness -/

private def mainGate (m L i u : ℕ) (hL : stageStart L ≤ m) (hi : i + 1 < L) (hu : u < 2 ^ i) :
    ClassicalGate (m + 2) :=
  .toffoli
    ⟨mainIdx (i + 1) (2 * u), by
      have := mainIdx_lt_stageStart_of_lt hi (u := 2 * u) (by rw [Nat.pow_succ]; omega); omega⟩
    ⟨mainIdx (i + 1) (2 * u + 1), by
      have := mainIdx_lt_stageStart_of_lt hi (u := 2 * u + 1) (by rw [Nat.pow_succ]; omega); omega⟩
    ⟨mainIdx i u, by
      have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; omega⟩
    (by intro h; simp only [Fin.ext_iff, mainIdx] at h; omega)
    (by
      intro h; simp only [Fin.ext_iff] at h
      have := (mainIdx_inj (by rw [Nat.pow_succ]; omega) hu h).1; omega)
    (by
      intro h; simp only [Fin.ext_iff] at h
      have := (mainIdx_inj (by rw [Nat.pow_succ]; omega) hu h).1; omega)

private theorem mainGate_target (m L i u : ℕ) (hL : stageStart L ≤ m) (hi : i + 1 < L)
    (hu : u < 2 ^ i) :
    (mainGate m L i u hL hi hu).target =
      ⟨mainIdx i u, by have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; omega⟩ := by
  rw [mainGate, ClassicalGate.target_toffoli]

private theorem mainGate_wireSet (m L i u : ℕ) (hL : stageStart L ≤ m) (hi : i + 1 < L)
    (hu : u < 2 ^ i) :
    (mainGate m L i u hL hi hu).wireSet =
      {⟨mainIdx (i + 1) (2 * u), by
          have := mainIdx_lt_stageStart_of_lt hi (u := 2 * u) (by rw [Nat.pow_succ]; omega); omega⟩,
       ⟨mainIdx (i + 1) (2 * u + 1), by
          have := mainIdx_lt_stageStart_of_lt hi (u := 2 * u + 1) (by rw [Nat.pow_succ]; omega)
          omega⟩,
       ⟨mainIdx i u, by have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; omega⟩} := by
  rw [mainGate, ClassicalGate.wireSet_toffoli]

private def rootGate (m L j : ℕ) (hL : stageStart L ≤ m) (hj : j < L) :
    ClassicalGate (m + 2) :=
  .toffoli
    ⟨mainIdx 0 0, by
      have := mainIdx_lt_stageStart_of_lt (by omega : 0 < L) (by norm_num : 0 < 2 ^ 0); omega⟩
    ⟨extraIdx j, by have := extraIdx_lt_stageStart_of_lt hj; omega⟩
    ⟨rootIdx m j, by
      by_cases hj0 : j = 0
      · simp [rootIdx, hj0]
      · simp only [rootIdx, hj0, ite_false]
        have := extraIdx_lt_stageStart_of_lt (by omega : j - 1 < L); omega⟩
    (by intro h; simp only [Fin.ext_iff] at h; exact mainIdx_ne_extraIdx (by norm_num) h)
    (by
      intro h; simp only [Fin.ext_iff] at h
      by_cases hj0 : j = 0
      · simp only [rootIdx, hj0, ite_true, mainIdx, stageStart_zero] at h
        have h1 := extraIdx_lt_stageStart_of_lt (by omega : 0 < L)
        simp only [extraIdx, stageStart_zero, Nat.pow_zero] at h1
        omega
      · simp only [rootIdx, hj0, ite_false] at h
        exact mainIdx_ne_extraIdx (by norm_num) h)
    (by
      intro h; simp only [Fin.ext_iff] at h
      by_cases hj0 : j = 0
      · subst hj0
        simp only [rootIdx, ite_true] at h
        have := extraIdx_lt_stageStart_of_lt hj; omega
      · simp only [rootIdx, hj0, ite_false] at h
        have := extraIdx_inj h; omega)

private theorem rootGate_target (m L j : ℕ) (hL : stageStart L ≤ m) (hj : j < L) :
    (rootGate m L j hL hj).target =
      ⟨rootIdx m j, by
        by_cases hj0 : j = 0
        · simp [rootIdx, hj0]
        · simp only [rootIdx, hj0, ite_false]
          have := extraIdx_lt_stageStart_of_lt (by omega : j - 1 < L); omega⟩ := by
  rw [rootGate, ClassicalGate.target_toffoli]

private theorem rootGate_wireSet (m L j : ℕ) (hL : stageStart L ≤ m) (hj : j < L) :
    (rootGate m L j hL hj).wireSet =
      {⟨mainIdx 0 0, by
          have := mainIdx_lt_stageStart_of_lt (by omega : 0 < L) (by norm_num : 0 < 2 ^ 0); omega⟩,
       ⟨extraIdx j, by have := extraIdx_lt_stageStart_of_lt hj; omega⟩,
       ⟨rootIdx m j, by
          by_cases hj0 : j = 0
          · simp [rootIdx, hj0]
          · simp only [rootIdx, hj0, ite_false]
            have := extraIdx_lt_stageStart_of_lt (by omega : j - 1 < L); omega⟩} := by
  rw [rootGate, ClassicalGate.wireSet_toffoli]

private def stepMainGates (m L : ℕ) (hL : stageStart L ≤ m) (t : ℕ) :
    List (ClassicalGate (m + 2)) :=
  (List.range L).flatMap fun j =>
    (List.range j).flatMap fun i =>
      if h : 3 * j - i = t ∧ i + 1 < L then
        (List.range (2 ^ i)).attach.map fun ⟨u, hu⟩ =>
          mainGate m L i u hL h.2 (List.mem_range.mp hu)
      else []

private def stepRootGates (m L : ℕ) (hL : stageStart L ≤ m) (t : ℕ) :
    List (ClassicalGate (m + 2)) :=
  (List.range L).flatMap fun j =>
    if h : 3 * j + 1 = t ∧ j < L then [rootGate m L j hL h.2] else []

private def stepToffoliGates (m L : ℕ) (hL : stageStart L ≤ m) (t : ℕ) :
    List (ClassicalGate (m + 2)) :=
  stepMainGates m L hL t ++ stepRootGates m L hL t

private theorem mem_stepMainGates_iff {m L : ℕ} (hL : stageStart L ≤ m) (t : ℕ)
    (g : ClassicalGate (m + 2)) :
    g ∈ stepMainGates m L hL t ↔
      ∃ (j i u : ℕ) (hj : j < L) (hij : i < j) (hu : u < 2 ^ i),
        3 * j - i = t ∧ g = mainGate m L i u hL (by omega) hu := by
  simp only [stepMainGates, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, i, hij, hg⟩
    by_cases h : 3 * j - i = t ∧ i + 1 < L
    · rw [dite_eq_left h] at hg
      rcases List.mem_map.mp hg with ⟨⟨u, hu⟩, _, rfl⟩
      exact ⟨j, i, u, hj, hij, List.mem_range.mp hu, h.1, rfl⟩
    · rw [dite_eq_right h] at hg; simp at hg
  · rintro ⟨j, i, u, hj, hij, hu, ht, rfl⟩
    refine ⟨j, hj, i, hij, ?_⟩
    have hcond : 3 * j - i = t ∧ i + 1 < L := ⟨ht, by omega⟩
    rw [dite_eq_left hcond]
    exact List.mem_map.mpr ⟨⟨u, List.mem_range.mpr hu⟩, List.mem_attach _ _, rfl⟩

private theorem mem_stepRootGates_iff {m L : ℕ} (hL : stageStart L ≤ m) (t : ℕ)
    (g : ClassicalGate (m + 2)) :
    g ∈ stepRootGates m L hL t ↔
      ∃ (j : ℕ) (hj : j < L), 3 * j + 1 = t ∧ g = rootGate m L j hL hj := by
  simp only [stepRootGates, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, hg⟩
    by_cases h : 3 * j + 1 = t ∧ j < L
    · rw [dite_eq_left h, List.mem_singleton] at hg
      exact ⟨j, hj, h.1, hg⟩
    · rw [dite_eq_right h] at hg; simp at hg
  · rintro ⟨j, hj, ht, rfl⟩
    refine ⟨j, hj, ?_⟩
    have hcond : 3 * j + 1 = t ∧ j < L := ⟨ht, hj⟩
    rw [dite_eq_left hcond]; simp

private theorem mainGate_disjoint {m L i₁ i₂ u₁ u₂ : ℕ} {hL : stageStart L ≤ m}
    {hi₁ : i₁ + 1 < L} {hi₂ : i₂ + 1 < L} {hu₁ : u₁ < 2 ^ i₁} {hu₂ : u₂ < 2 ^ i₂}
    (h : (i₁ = i₂ ∧ u₁ ≠ u₂) ∨ (i₁ + 2 ≤ i₂) ∨ (i₂ + 2 ≤ i₁)) :
    Disjoint (mainGate m L i₁ u₁ hL hi₁ hu₁).wireSet (mainGate m L i₂ u₂ hL hi₂ hu₂).wireSet := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rw [mainGate_wireSet] at hq1 hq2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
  have eq_val : ∀ {a b : Fin (m + 2)}, a = b → a.val = b.val := fun e => congrArg Fin.val e
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with h2 | h2 | h2 <;>
    have hv := eq_val h2 <;> simp only at hv
  all_goals
    first
    | (have hp := mainIdx_inj (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) hv; omega)
    | (have hp := mainIdx_inj (by rw [Nat.pow_succ]; omega) hu₂ hv; omega)
    | (have hp := mainIdx_inj hu₁ (by rw [Nat.pow_succ]; omega) hv; omega)
    | (have hp := mainIdx_inj hu₁ hu₂ hv; omega)

private theorem mainGate_rootGate_disjoint {m L i u j : ℕ} {hL : stageStart L ≤ m}
    {hi : i + 1 < L} {hu : u < 2 ^ i} {hj : j < L} (hi2 : 1 ≤ i) :
    Disjoint (mainGate m L i u hL hi hu).wireSet (rootGate m L j hL hj).wireSet := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rw [mainGate_wireSet] at hq1
  rw [rootGate_wireSet] at hq2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
  have eq_val : ∀ {a b : Fin (m + 2)}, a = b → a.val = b.val := fun e => congrArg Fin.val e
  have hnot_root : ∀ {k v : ℕ}, k < L → v < 2 ^ k → mainIdx k v ≠ rootIdx m j := by
    intro k v hk hv heq
    by_cases hj0 : j = 0
    · simp only [rootIdx, hj0, ite_true] at heq
      have := mainIdx_lt_stageStart_of_lt hk hv; omega
    · simp only [rootIdx, hj0, ite_false] at heq
      exact mainIdx_ne_extraIdx hv heq
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with h2 | h2 | h2 <;>
    have hv := eq_val h2 <;> simp only at hv
  · have := (mainIdx_inj (by rw [Nat.pow_succ]; omega) (by norm_num) hv).1; omega
  · exact mainIdx_ne_extraIdx (by rw [Nat.pow_succ]; omega) hv
  · exact hnot_root hi (by rw [Nat.pow_succ]; omega) hv
  · have := (mainIdx_inj (by rw [Nat.pow_succ]; omega) (by norm_num) hv).1; omega
  · exact mainIdx_ne_extraIdx (by rw [Nat.pow_succ]; omega) hv
  · exact hnot_root hi (by rw [Nat.pow_succ]; omega) hv
  · have := (mainIdx_inj hu (by norm_num) hv).1; omega
  · exact mainIdx_ne_extraIdx hu hv
  · exact hnot_root (by omega) hu hv

private theorem pairwise_flatMap_aux {α β : Type*} {R : β → β → Prop} {l : List α}
    {f : α → List β}
    (hf : ∀ a ∈ l, (f a).Pairwise R)
    (hcross : l.Pairwise fun a₁ a₂ => ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, R b₁ b₂) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rcases List.pairwise_cons.mp hcross with ⟨ha, hl⟩
    refine ⟨hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) hl, ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rcases List.mem_flatMap.mp hb₂ with ⟨a₂, ha₂, hb₂'⟩
    exact ha a₂ ha₂ b₁ hb₁ b₂ hb₂'

private theorem stepToffoliGates_pairwise {m L : ℕ} (hL : stageStart L ≤ m) (t : ℕ) :
    (stepToffoliGates m L hL t).Pairwise fun a b => Disjoint a.wireSet b.wireSet := by
  rw [stepToffoliGates, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · apply pairwise_flatMap_aux
    · intro j _
      apply pairwise_flatMap_aux
      · intro i _
        by_cases h : 3 * j - i = t ∧ i + 1 < L
        · rw [dite_eq_left h, List.pairwise_map]
          have hnd : (List.range (2 ^ i)).attach.Pairwise fun x y => x.1 ≠ y.1 :=
            (List.nodup_attach.mpr List.nodup_range).imp fun hne heq => hne (Subtype.ext heq)
          exact hnd.imp fun hne => mainGate_disjoint (Or.inl ⟨rfl, hne⟩)
        · rw [dite_eq_right h]; exact List.Pairwise.nil
      · refine List.Pairwise.imp_of_mem (R := (· < ·)) ?_ List.pairwise_lt_range
        intro i₁ i₂ hi₁ hi₂ hlt g₁ hg₁ g₂ hg₂
        have hi1 : i₁ < j := List.mem_range.mp hi₁
        have hi2 : i₂ < j := List.mem_range.mp hi₂
        by_cases h1 : 3 * j - i₁ = t ∧ i₁ + 1 < L
        · by_cases h2 : 3 * j - i₂ = t ∧ i₂ + 1 < L
          · exfalso; omega
          · rw [dite_eq_right h2] at hg₂; simp at hg₂
        · rw [dite_eq_right h1] at hg₁; simp at hg₁
    · refine List.Pairwise.imp_of_mem (R := (· < ·)) ?_ List.pairwise_lt_range
      intro j₁ j₂ _ _ hlt g₁ hg₁ g₂ hg₂
      simp only [List.mem_flatMap, List.mem_range] at hg₁ hg₂
      rcases hg₁ with ⟨i₁, hi₁, hg₁⟩
      rcases hg₂ with ⟨i₂, hi₂, hg₂⟩
      by_cases h1 : 3 * j₁ - i₁ = t ∧ i₁ + 1 < L
      · by_cases h2 : 3 * j₂ - i₂ = t ∧ i₂ + 1 < L
        · rw [dite_eq_left h1] at hg₁
          rw [dite_eq_left h2] at hg₂
          rcases List.mem_map.mp hg₁ with ⟨⟨u₁, _⟩, _, rfl⟩
          rcases List.mem_map.mp hg₂ with ⟨⟨u₂, _⟩, _, rfl⟩
          exact mainGate_disjoint (Or.inr (Or.inl (by omega)))
        · rw [dite_eq_right h2] at hg₂; simp at hg₂
      · rw [dite_eq_right h1] at hg₁; simp at hg₁
  · apply pairwise_flatMap_aux
    · intro j _
      by_cases h : 3 * j + 1 = t ∧ j < L
      · rw [dite_eq_left h]; simp
      · rw [dite_eq_right h]; exact List.Pairwise.nil
    · refine List.pairwise_lt_range.imp ?_
      intro j₁ j₂ hlt g₁ hg₁ g₂ hg₂
      by_cases h1 : 3 * j₁ + 1 = t ∧ j₁ < L
      · by_cases h2 : 3 * j₂ + 1 = t ∧ j₂ < L
        · exfalso; omega
        · rw [dite_eq_right h2] at hg₂; simp at hg₂
      · rw [dite_eq_right h1] at hg₁; simp at hg₁
  · intro g₁ hg₁ g₂ hg₂
    rcases (mem_stepMainGates_iff hL t g₁).mp hg₁ with ⟨j₁, i₁, u₁, hj₁, hij₁, hu₁, ht₁, rfl⟩
    rcases (mem_stepRootGates_iff hL t g₂).mp hg₂ with ⟨j₂, hj₂, ht₂, rfl⟩
    exact mainGate_rootGate_disjoint (by omega)

private def stepToffoliLayer (m L : ℕ) (hL : stageStart L ≤ m) (t : ℕ) :
    ClassicalLayer (m + 2) :=
  ⟨stepToffoliGates m L hL t, stepToffoliGates_pairwise hL t⟩

private def stepPreXTargets (m L : ℕ) (hL : stageStart L ≤ m) (t : ℕ) : List (Fin (m + 2)) :=
  (stepToffoliGates m L hL t).filterMap fun g =>
    if g.target.val = m then none else some g.target

private theorem stepPreXTargets_nodup {m L : ℕ} (hL : stageStart L ≤ m) (t : ℕ) :
    (stepPreXTargets m L hL t).Nodup := by
  have hp := stepToffoliGates_pairwise hL t
  have aux : ∀ gs : List (ClassicalGate (m + 2)),
      gs.Pairwise (fun a b => Disjoint a.wireSet b.wireSet) →
      (gs.filterMap fun g => if g.target.val = m then none else some g.target).Nodup := by
    intro gs
    induction gs with
    | nil => intro _; exact List.nodup_nil
    | cons g gs ih =>
      intro hp
      rcases List.pairwise_cons.mp hp with ⟨hg, hgs⟩
      simp only [List.filterMap_cons]
      by_cases hm : g.target.val = m
      · simp only [hm, ite_true]; exact ih hgs
      · simp only [hm, ite_false, List.nodup_cons]
        refine ⟨?_, ih hgs⟩
        intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨g', hg', heq⟩
        by_cases hm' : g'.target.val = m
        · simp [hm'] at heq
        · simp only [hm', ite_false, Option.some.injEq] at heq
          exact Finset.disjoint_left.mp (hg g' hg') g.target_mem_wireSet
            (heq ▸ g'.target_mem_wireSet)
  exact aux (stepToffoliGates m L hL t) hp

private def stepPreXLayer (m L : ℕ) (hL : stageStart L ≤ m) (t : ℕ) : ClassicalLayer (m + 2) :=
  ClassicalLayer.xLayer (stepPreXTargets m L hL t) (stepPreXTargets_nodup hL t)

private def pipeStep (m L : ℕ) (hL : stageStart L ≤ m) (t : ℕ) : ClassicalCircuit (m + 2) :=
  (ClassicalCircuit.ofLayer (stepPreXLayer m L hL t)).append
    (ClassicalCircuit.ofLayer (stepToffoliLayer m L hL t))

private def pipePrefix (m L : ℕ) (hL : stageStart L ≤ m) : ℕ → ClassicalCircuit (m + 2)
  | 0 => ClassicalCircuit.empty (m + 2)
  | T + 1 => (pipePrefix m L hL T).append (pipeStep m L hL T)

private theorem pipePrefix_depth (m L : ℕ) (hL : stageStart L ≤ m) (T : ℕ) :
    (pipePrefix m L hL T).depth = 2 * T := by
  induction T with
  | zero => simp [pipePrefix]
  | succ T ih => simp [pipePrefix, pipeStep, ih]; omega

private theorem pipeStep_size_le (m L : ℕ) (hL : stageStart L ≤ m) (t : ℕ) :
    (pipeStep m L hL t).size ≤ 2 * (stepToffoliGates m L hL t).length := by
  have hlen : (stepPreXTargets m L hL t).length ≤ (stepToffoliGates m L hL t).length :=
    List.length_filterMap_le _ _
  simp only [pipeStep, ClassicalCircuit.size_append, ClassicalCircuit.size_ofLayer,
    stepPreXLayer, ClassicalLayer.gates_xLayer, List.length_map, stepToffoliLayer]
  omega

private theorem sum_range_swap (T : ℕ) (A : List ℕ) (f : ℕ → ℕ → ℕ) :
    ((List.range T).map fun t => (A.map fun a => f t a).sum).sum =
      (A.map fun a => ((List.range T).map fun t => f t a).sum).sum := by
  induction A with
  | nil => simp
  | cons a A ihA =>
    simp only [List.map_cons, List.sum_cons, ← ihA]
    induction (List.range T) with
    | nil => simp
    | cons t ts iht => simp only [List.map_cons, List.sum_cons, iht]; omega

private theorem sum_range_single_le (T val c : ℕ) :
    ((List.range T).map fun t => if val = t then c else 0).sum ≤ c := by
  have aux : ∀ k, ((List.range k).map fun t => if val = t then c else 0).sum =
      if val < k then c else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.map_append, List.sum_append, ihk]
      simp only [List.map_singleton, List.sum_singleton]
      by_cases h1 : val < k
      · have h2 : val ≠ k := by omega
        have h3 : val < k + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : val = k
        · subst h2; simp
        · have h3 : ¬val < k + 1 := by omega
          simp [h1, h2, h3]
  rw [aux T]
  split_ifs <;> omega

private theorem sum_map_le_of_le (l : List ℕ) (f g : ℕ → ℕ) (hle : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ihl =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle x (List.mem_cons_self ..))
      (ihl (fun y hy => hle y (List.mem_cons_of_mem x hy)))

private theorem sum_stepToffoliGates_le (m L : ℕ) (hL : stageStart L ≤ m) :
    ((List.range (3 * L)).map fun t => (stepToffoliGates m L hL t).length).sum ≤ 2 ^ L := by
  have hsplit : ∀ T,
      ((List.range T).map fun t => (stepToffoliGates m L hL t).length).sum =
      ((List.range T).map fun t => (stepMainGates m L hL t).length).sum +
      ((List.range T).map fun t => (stepRootGates m L hL t).length).sum := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.map_append,
        List.sum_append, List.sum_append, List.sum_append, ih]
      simp [stepToffoliGates]; omega
  rw [hsplit]
  have hmain_le : ((List.range (3 * L)).map fun t => (stepMainGates m L hL t).length).sum ≤
      ((List.range L).map fun j => ((List.range j).map fun i => 2 ^ i).sum).sum := by
    have hstep : ∀ t, (stepMainGates m L hL t).length =
        ((List.range L).map fun j =>
          ((List.range j).map fun i =>
            if 3 * j - i = t ∧ i + 1 < L then 2 ^ i else 0).sum).sum := by
      intro t
      simp only [stepMainGates, List.length_flatMap]
      congr 1; apply List.map_congr_left; intro j _
      congr 1; apply List.map_congr_left; intro i _
      split_ifs <;> simp
    calc ((List.range (3 * L)).map fun t => (stepMainGates m L hL t).length).sum
        = ((List.range (3 * L)).map fun t =>
            ((List.range L).map fun j =>
              ((List.range j).map fun i =>
                if 3 * j - i = t ∧ i + 1 < L then 2 ^ i else 0).sum).sum).sum := by
          congr 1; apply List.map_congr_left; intro t _; exact hstep t
      _ = ((List.range L).map fun j =>
            ((List.range (3 * L)).map fun t =>
              ((List.range j).map fun i =>
                if 3 * j - i = t ∧ i + 1 < L then 2 ^ i else 0).sum).sum).sum :=
          sum_range_swap _ _ _
      _ = ((List.range L).map fun j =>
            ((List.range j).map fun i =>
              ((List.range (3 * L)).map fun t =>
                if 3 * j - i = t ∧ i + 1 < L then 2 ^ i else 0).sum).sum).sum := by
          congr 1; apply List.map_congr_left; intro j _; exact sum_range_swap _ _ _
      _ ≤ ((List.range L).map fun j => ((List.range j).map fun i => 2 ^ i).sum).sum := by
          apply sum_map_le_of_le; intro j _
          apply sum_map_le_of_le; intro i _
          by_cases hi : i + 1 < L
          · simp only [hi, and_true]; exact sum_range_single_le _ (3 * j - i) (2 ^ i)
          · simp [hi]
  have hroot_le : ((List.range (3 * L)).map fun t => (stepRootGates m L hL t).length).sum ≤ L := by
    have hstep : ∀ t, (stepRootGates m L hL t).length =
        ((List.range L).map fun j => if 3 * j + 1 = t ∧ j < L then 1 else 0).sum := by
      intro t
      simp only [stepRootGates, List.length_flatMap]
      congr 1; apply List.map_congr_left; intro j _
      split_ifs <;> simp
    calc ((List.range (3 * L)).map fun t => (stepRootGates m L hL t).length).sum
        = ((List.range (3 * L)).map fun t =>
            ((List.range L).map fun j => if 3 * j + 1 = t ∧ j < L then 1 else 0).sum).sum := by
          congr 1; apply List.map_congr_left; intro t _; exact hstep t
      _ = ((List.range L).map fun j =>
            ((List.range (3 * L)).map fun t =>
              if 3 * j + 1 = t ∧ j < L then 1 else 0).sum).sum := sum_range_swap _ _ _
      _ ≤ ((List.range L).map fun _ => 1).sum := by
          apply sum_map_le_of_le; intro j hj
          have hjL : j < L := List.mem_range.mp hj
          simp only [hjL, and_true]
          exact sum_range_single_le _ (3 * j + 1) 1
      _ = L := by simp
  have hgeom : ∀ k, ((List.range k).map fun i => 2 ^ i).sum = 2 ^ k - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.map_append, List.sum_append, ihk]
      simp only [List.map_singleton, List.sum_singleton, Nat.pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have hgeom2 : ∀ k, ((List.range k).map fun j =>
      ((List.range j).map fun i => 2 ^ i).sum).sum + k = 2 ^ k - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        hgeom k]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      simp only [Nat.pow_succ]; omega
  have h2 := hgeom2 L
  have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  omega

private theorem pipePrefix_size_le (m L : ℕ) (hL : stageStart L ≤ m) :
    (pipePrefix m L hL (3 * L)).size ≤ 2 * 2 ^ L := by
  have hsum : ∀ T, (pipePrefix m L hL T).size ≤
      2 * ((List.range T).map fun t => (stepToffoliGates m L hL t).length).sum := by
    intro T; induction T with
    | zero => simp [pipePrefix]
    | succ T ih =>
      rw [pipePrefix, ClassicalCircuit.size_append, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      have hstep := pipeStep_size_le m L hL T
      omega
  calc (pipePrefix m L hL (3 * L)).size
      ≤ 2 * ((List.range (3 * L)).map fun t => (stepToffoliGates m L hL t).length).sum := hsum _
    _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 (sum_stepToffoliGates_le m L hL)

/-! ### Exact step semantics and pipeline correctness invariant -/

private theorem pipePrefix_target_ne_top (m L : ℕ) (hL : stageStart L ≤ m) (T : ℕ) :
    ∀ A ∈ (pipePrefix m L hL T).layers, ∀ g ∈ A.gates, ⟨m + 1, by omega⟩ ∉ g.wireSet := by
  have hgate_lt : ∀ t, ∀ g ∈ stepToffoliGates m L hL t,
      ∀ q ∈ g.wireSet, q.val < m + 1 := by
    intro t g hg q hq
    rw [stepToffoliGates, List.mem_append] at hg
    rcases hg with hm | hr
    · rcases (mem_stepMainGates_iff hL t g).mp hm with ⟨j, i, u, hj, hij, hu, _, rfl⟩
      rw [mainGate_wireSet] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · have := mainIdx_lt_stageStart_of_lt (by omega : i + 1 < L) (u := 2 * u)
          (by rw [Nat.pow_succ]; omega); simp only; omega
      · have := mainIdx_lt_stageStart_of_lt (by omega : i + 1 < L) (u := 2 * u + 1)
          (by rw [Nat.pow_succ]; omega); simp only; omega
      · have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; simp only; omega
    · rcases (mem_stepRootGates_iff hL t g).mp hr with ⟨j, hj, _, rfl⟩
      rw [rootGate_wireSet] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · have := mainIdx_lt_stageStart_of_lt (by omega : 0 < L) (by norm_num : 0 < 2 ^ 0)
        simp only; omega
      · have := extraIdx_lt_stageStart_of_lt hj; simp only; omega
      · by_cases hj0 : j = 0
        · simp [rootIdx, hj0]
        · simp only [rootIdx, hj0, ite_false]
          have := extraIdx_lt_stageStart_of_lt (by omega : j - 1 < L); omega
  induction T with
  | zero => simp [pipePrefix]
  | succ T ih =>
    intro A hA g hg hmem
    simp only [pipePrefix, pipeStep, ClassicalCircuit.layers_append,
      ClassicalCircuit.layers_ofLayer, List.mem_append, List.mem_singleton] at hA
    rcases hA with hA' | rfl | rfl
    · exact ih A hA' g hg hmem
    · simp only [stepPreXLayer, ClassicalLayer.gates_xLayer, List.mem_map] at hg
      rcases hg with ⟨q, hq, rfl⟩
      simp only [ClassicalGate.wireSet_x, Finset.mem_singleton] at hmem
      subst hmem
      rcases List.mem_filterMap.mp hq with ⟨g₀, hg₀, heq⟩
      by_cases hm0 : g₀.target.val = m
      · simp [hm0] at heq
      · simp only [hm0, ite_false, Option.some.injEq] at heq
        have hlt := hgate_lt T g₀ hg₀ g₀.target g₀.target_mem_wireSet
        rw [heq] at hlt; simp at hlt
    · have hlt := hgate_lt T g hg ⟨m + 1, by omega⟩ hmem
      simp at hlt

private theorem pipeStep_run_of_not_target {m L : ℕ} (hL : stageStart L ≤ m) (t : ℕ)
    (s : Fin (m + 2) → Bool) (q : Fin (m + 2))
    (hq : ∀ g ∈ stepToffoliGates m L hL t, g.target ≠ q) :
    (pipeStep m L hL t).run s q = s q := by
  simp only [pipeStep, ClassicalCircuit.run_append, ClassicalCircuit.run_ofLayer]
  rw [(stepToffoliLayer m L hL t).run_of_not_target _ hq]
  rw [stepPreXLayer, ClassicalLayer.run_xLayer]
  have hnot : q ∉ stepPreXTargets m L hL t := by
    intro hm
    rcases List.mem_filterMap.mp hm with ⟨g, hg, heq⟩
    by_cases hm0 : g.target.val = m
    · simp [hm0] at heq
    · simp only [hm0, ite_false, Option.some.injEq] at heq
      exact hq g hg heq
  simp [hnot]

private theorem pipeStep_run_target {m L : ℕ} (hL : stageStart L ≤ m) (t : ℕ)
    (s : Fin (m + 2) → Bool) {g : ClassicalGate (m + 2)}
    (hg : g ∈ stepToffoliGates m L hL t) :
    (pipeStep m L hL t).run s g.target =
      g.step ((stepPreXLayer m L hL t).run s) g.target := by
  simp only [pipeStep, ClassicalCircuit.run_append, ClassicalCircuit.run_ofLayer]
  exact (stepToffoliLayer m L hL t).run_target_of_mem _ hg

private theorem pipeStep_preX_of_mem {m L : ℕ} (hL : stageStart L ≤ m) (t : ℕ)
    (s : Fin (m + 2) → Bool) {g : ClassicalGate (m + 2)}
    (hg : g ∈ stepToffoliGates m L hL t) (q : Fin (m + 2)) (hq : q ∈ g.wireSet) :
    (stepPreXLayer m L hL t).run s q =
      if q = g.target ∧ q.val ≠ m then !s q else s q := by
  rw [stepPreXLayer, ClassicalLayer.run_xLayer]
  by_cases hqt : q = g.target
  · subst hqt
    by_cases hm : g.target.val = m
    · have hnot : g.target ∉ stepPreXTargets m L hL t := by
        intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨g', hg', heq⟩
        by_cases hm' : g'.target.val = m
        · simp [hm'] at heq
        · simp only [hm', ite_false, Option.some.injEq] at heq
          exact hm' (heq ▸ hm)
      simp [hm, hnot]
    · have hmem : g.target ∈ stepPreXTargets m L hL t := by
        rw [stepPreXTargets, List.mem_filterMap]
        exact ⟨g, hg, by simp [hm]⟩
      simp [hm, hmem]
  · have hnot : q ∉ stepPreXTargets m L hL t := by
      intro hmem
      rcases List.mem_filterMap.mp hmem with ⟨g', hg', heq⟩
      by_cases hm' : g'.target.val = m
      · simp [hm'] at heq
      · simp only [hm', ite_false, Option.some.injEq] at heq
        have hne : g ≠ g' := fun h => hqt (by rw [← heq, h])
        have hdisj : Disjoint g.wireSet g'.wireSet := by
          have hp := stepToffoliGates_pairwise hL t
          have aux : ∀ gs : List (ClassicalGate (m + 2)),
              gs.Pairwise (fun a b => Disjoint a.wireSet b.wireSet) →
              g ∈ gs → g' ∈ gs → g ≠ g' → Disjoint g.wireSet g'.wireSet := by
            intro gs; induction gs with
            | nil => intro _ h; cases h
            | cons a gs ih =>
              intro hp hg1 hg2 hne'
              rcases List.pairwise_cons.mp hp with ⟨ha, hgs⟩
              rcases List.mem_cons.mp hg1 with rfl | hg1'
              · rcases List.mem_cons.mp hg2 with rfl | hg2'
                · exact (hne' rfl).elim
                · exact ha g' hg2'
              · rcases List.mem_cons.mp hg2 with rfl | hg2'
                · exact (ha g hg1').symm
                · exact ih hgs hg1' hg2' hne'
          exact aux _ hp hg hg' hne
        exact Finset.disjoint_left.mp hdisj hq (heq ▸ g'.target_mem_wireSet)
    simp [hqt, hnot]

private def blockVal {m : ℕ} (L : ℕ) (hL : stageStart L ≤ m) (s : Fin (m + 2) → Bool)
    (j : ℕ) (hj : j < L) : (d : ℕ) → (u : ℕ) → Bool
  | 0, u =>
    if h : u < 2 ^ j then
      s ⟨mainIdx j u, by have := mainIdx_lt_stageStart_of_lt hj h; omega⟩
    else true
  | d + 1, u => blockVal L hL s j hj d (2 * u) && blockVal L hL s j hj d (2 * u + 1)

private theorem blockVal_eq_true_iff {m L : ℕ} (hL : stageStart L ≤ m)
    (s : Fin (m + 2) → Bool) (j : ℕ) (hj : j < L) (d u : ℕ)
    (hdu : (u + 1) * 2 ^ d ≤ 2 ^ j) :
    blockVal L hL s j hj d u = true ↔
      ∀ v (hv : v < 2 ^ d),
        s ⟨mainIdx j (u * 2 ^ d + v), by
          have hlt : u * 2 ^ d + v < 2 ^ j := by
            calc u * 2 ^ d + v < u * 2 ^ d + 2 ^ d := by omega
              _ = (u + 1) * 2 ^ d := by ring
              _ ≤ 2 ^ j := hdu
          have := mainIdx_lt_stageStart_of_lt hj hlt; omega⟩ = true := by
  induction d generalizing u with
  | zero =>
    have hu : u < 2 ^ j := by simpa using hdu
    simp only [blockVal, hu, dite_true, Nat.pow_zero, mul_one]
    constructor
    · intro h v hv
      have hv0 : v = 0 := by omega
      subst hv0; simpa using h
    · intro h; simpa using h 0 (by omega)
  | succ d ih =>
    have h1 : (2 * u + 1) * 2 ^ d ≤ 2 ^ j := by
      have hmul : (2 * u + 1) * 2 ^ d + 2 ^ d = (u + 1) * 2 ^ (d + 1) := by
        rw [Nat.pow_succ]; ring
      have hpos : 0 ≤ 2 ^ d := Nat.zero_le _
      omega
    have h2 : (2 * u + 1 + 1) * 2 ^ d ≤ 2 ^ j := by
      have hmul : (2 * u + 1 + 1) * 2 ^ d = (u + 1) * 2 ^ (d + 1) := by
        rw [Nat.pow_succ]; ring
      omega
    simp only [blockVal, Bool.and_eq_true, ih (2 * u) h1, ih (2 * u + 1) h2]
    constructor
    · rintro ⟨hL', hR'⟩ v hv
      by_cases hlt : v < 2 ^ d
      · have hidx : u * 2 ^ (d + 1) + v = (2 * u) * 2 ^ d + v := by rw [Nat.pow_succ]; ring
        convert hL' v hlt using 2
        exact Fin.ext (by simp [mainIdx, hidx])
      · have hsub : v - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hv; omega
        have hadd : 2 ^ d + (v - 2 ^ d) = v := by omega
        have hidx : u * 2 ^ (d + 1) + v = (2 * u + 1) * 2 ^ d + (v - 2 ^ d) := by
          have hr : u * 2 ^ (d + 1) + (2 ^ d + (v - 2 ^ d)) =
              (2 * u + 1) * 2 ^ d + (v - 2 ^ d) := by rw [Nat.pow_succ]; ring
          omega
        convert hR' (v - 2 ^ d) hsub using 2
        exact Fin.ext (by simp [mainIdx, hidx])
    · intro h
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have hidx : (2 * u) * 2 ^ d + v = u * 2 ^ (d + 1) + v := by rw [Nat.pow_succ]; ring
        convert h v (by rw [Nat.pow_succ]; omega) using 2
        exact Fin.ext (by simp [mainIdx, hidx])
      · have hidx : (2 * u + 1) * 2 ^ d + v = u * 2 ^ (d + 1) + (2 ^ d + v) := by
          rw [Nat.pow_succ]; ring
        convert h (2 ^ d + v) (by rw [Nat.pow_succ]; omega) using 2
        exact Fin.ext (by simp [mainIdx, hidx])

private theorem pipePrefix_unchanged {m L : ℕ} (hL : stageStart L ≤ m)
    (s : Fin (m + 2) → Bool) (q : Fin (m + 2)) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : ∀ t, t₁ ≤ t → t < t₂ → ∀ g ∈ stepToffoliGates m L hL t, g.target ≠ q) :
    (pipePrefix m L hL t₂).run s q = (pipePrefix m L hL t₁).run s q := by
  induction hle with
  | refl => rfl
  | @step k hlk ih =>
    rw [pipePrefix, ClassicalCircuit.run_append,
      pipeStep_run_of_not_target hL k _ q (h k hlk (Nat.lt_succ_self k)),
      ih (fun t h1 h2 => h t h1 (Nat.lt_succ_of_lt h2))]

private theorem extraIdx_not_targeted_lt {m L : ℕ} (hL : stageStart L ≤ m)
    {j t : ℕ} (hj : j < L) (ht : t < 3 * j + 4) :
    ∀ g ∈ stepToffoliGates m L hL t,
      g.target ≠ ⟨extraIdx j, by have := extraIdx_lt_stageStart_of_lt hj; omega⟩ := by
  intro g hg heq
  rw [stepToffoliGates, List.mem_append] at hg
  rcases hg with hm | hr
  · rcases (mem_stepMainGates_iff hL t g).mp hm with ⟨j', i, u, _, _, hu, _, rfl⟩
    rw [mainGate_target, Fin.ext_iff] at heq
    exact mainIdx_ne_extraIdx hu heq
  · rcases (mem_stepRootGates_iff hL t g).mp hr with ⟨j', hj', ht', rfl⟩
    rw [rootGate_target, Fin.ext_iff] at heq
    by_cases hj'0 : j' = 0
    · simp only [rootIdx, hj'0, ite_true] at heq
      have := extraIdx_lt_stageStart_of_lt hj; omega
    · simp only [rootIdx, hj'0, ite_false] at heq
      have := extraIdx_inj heq; omega

private theorem rootIdx_not_targeted_ge {m L : ℕ} (hL : stageStart L ≤ m)
    {r t : ℕ} (_hr : r < L) (ht : 3 * r + 2 ≤ t)
    (hr_lt : rootIdx m r < m + 2) :
    ∀ g ∈ stepToffoliGates m L hL t, g.target ≠ ⟨rootIdx m r, hr_lt⟩ := by
  intro g hg heq
  rw [stepToffoliGates, List.mem_append] at hg
  rcases hg with hm | hr'
  · rcases (mem_stepMainGates_iff hL t g).mp hm with ⟨j', i, u, hj', hij', hu, _, rfl⟩
    rw [mainGate_target, Fin.ext_iff] at heq
    by_cases hr0 : r = 0
    · simp only [rootIdx, hr0, ite_true] at heq
      have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; omega
    · simp only [rootIdx, hr0, ite_false] at heq
      exact mainIdx_ne_extraIdx hu heq
  · rcases (mem_stepRootGates_iff hL t g).mp hr' with ⟨j', hj', ht', rfl⟩
    rw [rootGate_target, Fin.ext_iff] at heq
    by_cases hr0 : r = 0
    · by_cases hj'0 : j' = 0
      · omega
      · simp only [rootIdx, hr0, hj'0, ite_true, ite_false] at heq
        have := extraIdx_lt_stageStart_of_lt (by omega : j' - 1 < L); omega
    · by_cases hj'0 : j' = 0
      · simp only [rootIdx, hr0, hj'0, ite_true, ite_false] at heq
        have := extraIdx_lt_stageStart_of_lt (by omega : r - 1 < L); omega
      · simp only [rootIdx, hr0, hj'0, ite_false] at heq
        have := extraIdx_inj heq; omega

private theorem mainIdx_target_step {m L : ℕ} (hL : stageStart L ≤ m)
    {i u t : ℕ} (hi : i < L) (hu : u < 2 ^ i)
    (hno : ∀ j, i < j → j < L → 3 * j - i ≠ t) :
    ∀ g ∈ stepToffoliGates m L hL t,
      g.target ≠ ⟨mainIdx i u, by have := mainIdx_lt_stageStart_of_lt hi hu; omega⟩ := by
  intro g hg heq
  rw [stepToffoliGates, List.mem_append] at hg
  rcases hg with hm | hr
  · rcases (mem_stepMainGates_iff hL t g).mp hm with ⟨j', i', u', hj', hij', hu', ht', rfl⟩
    rw [mainGate_target, Fin.ext_iff] at heq
    have := (mainIdx_inj hu' hu heq).1
    subst this
    exact hno j' hij' hj' ht'
  · rcases (mem_stepRootGates_iff hL t g).mp hr with ⟨j', hj', _, rfl⟩
    rw [rootGate_target, Fin.ext_iff] at heq
    by_cases hj'0 : j' = 0
    · simp only [rootIdx, hj'0, ite_true] at heq
      have := mainIdx_lt_stageStart_of_lt hi hu; omega
    · simp only [rootIdx, hj'0, ite_false] at heq
      exact mainIdx_ne_extraIdx hu heq.symm

private theorem pipePrefix_spec {m L : ℕ} (hL : stageStart L ≤ m) (hL1 : 1 ≤ L)
    (s : Fin (m + 2) → Bool) (hanc : s ⟨m, by omega⟩ = false) :
    let st := (pipePrefix m L hL (3 * L)).run s
    ((∀ r (hr : r < L),
        st ⟨rootIdx m r, by
          by_cases hr0 : r = 0
          · simp [rootIdx, hr0]
          · simp only [rootIdx, hr0, ite_false]
            have := extraIdx_lt_stageStart_of_lt (by omega : r - 1 < L); omega⟩ = true) ↔
      (∀ q (hq : q < stageStart L), s ⟨q, by omega⟩ = true)) ∧
    ((∀ q (hq : q < stageStart L), s ⟨q, by omega⟩ = true) →
      (∀ i (hi : i < L) u (hu : u < 2 ^ i),
        st ⟨mainIdx i u, by have := mainIdx_lt_stageStart_of_lt hi hu; omega⟩ = true) ∧
      st ⟨extraIdx (L - 1), by
        have := extraIdx_lt_stageStart_of_lt (by omega : L - 1 < L); omega⟩ = true) := by
  have hmain_and_root : ∀ j (hj : j < L),
      ((∀ q (hq : q < stageStart j),
          s ⟨q, by have := stageStart_mono (by omega : j ≤ L); omega⟩ = true) →
        ∀ i (hij : i ≤ j) u (hu : u < 2 ^ i),
          (pipePrefix m L hL (3 * j - i + 1)).run s
            ⟨mainIdx i u, by have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; omega⟩ =
            blockVal L hL s j hj (j - i) u) ∧
      ((∀ r (hr : r ≤ j),
          (pipePrefix m L hL (3 * r + 2)).run s
            ⟨rootIdx m r, by
              by_cases hr0 : r = 0
              · simp [rootIdx, hr0]
              · simp only [rootIdx, hr0, ite_false]
                have := extraIdx_lt_stageStart_of_lt (by omega : r - 1 < L); omega⟩ = true) ↔
        (∀ q (hq : q < stageStart (j + 1)),
          s ⟨q, by have := stageStart_mono (by omega : j + 1 ≤ L); omega⟩ = true)) := by
    intro j
    induction j with
    | zero =>
      intro hj0
      have h0_lt_m : mainIdx 0 0 < m + 2 := by
        have := mainIdx_lt_stageStart_of_lt hj0 (by norm_num : 0 < 2 ^ 0); omega
      have he0_lt_m : extraIdx 0 < m + 2 := by
        have := extraIdx_lt_stageStart_of_lt hj0; omega
      have hval0 : (pipePrefix m L hL 2).run s ⟨rootIdx m 0, by simp [rootIdx]⟩ =
          (s ⟨0, by omega⟩ && s ⟨1, by omega⟩) := by
        have hst1_anc : (pipePrefix m L hL 1).run s ⟨m, by omega⟩ = false := by
          rw [pipePrefix_unchanged hL s _ (Nat.zero_le 1) (fun t _ ht g hg heq => by
            rw [stepToffoliGates, List.mem_append] at hg
            rcases hg with hm | hr
            · rcases (mem_stepMainGates_iff hL t g).mp hm with ⟨j', i', u', hj', hij', hu', _, rfl⟩
              rw [mainGate_target, Fin.ext_iff] at heq
              have := mainIdx_lt_stageStart_of_lt (by omega : i' < L) hu'; omega
            · rcases (mem_stepRootGates_iff hL t g).mp hr with ⟨j', hj', ht', rfl⟩
              omega)]
          simpa [pipePrefix] using hanc
        have hst1_0 : (pipePrefix m L hL 1).run s ⟨mainIdx 0 0, h0_lt_m⟩ = s ⟨0, by omega⟩ := by
          rw [pipePrefix_unchanged hL s _ (Nat.zero_le 1) (fun t _ ht =>
            mainIdx_target_step hL hj0 (by norm_num) (fun j' hj' _ => by omega))]
          simp [pipePrefix, mainIdx, stageStart_zero]
        have hst1_1 : (pipePrefix m L hL 1).run s ⟨extraIdx 0, he0_lt_m⟩ = s ⟨1, by omega⟩ := by
          rw [pipePrefix_unchanged hL s _ (Nat.zero_le 1) (fun t _ ht =>
            extraIdx_not_targeted_lt hL hj0 (by omega))]
          simp [pipePrefix, extraIdx, stageStart_zero]
        have hgmem : rootGate m L 0 hL hj0 ∈ stepToffoliGates m L hL 1 := by
          rw [stepToffoliGates, List.mem_append]
          exact Or.inr ((mem_stepRootGates_iff hL 1 _).mpr ⟨0, hj0, rfl, rfl⟩)
        have hrun := pipeStep_run_target hL 1 ((pipePrefix m L hL 1).run s) hgmem
        have hpx0 := pipeStep_preX_of_mem hL 1 ((pipePrefix m L hL 1).run s) hgmem
          ⟨mainIdx 0 0, h0_lt_m⟩ (by rw [rootGate_wireSet]; simp)
        have hpx1 := pipeStep_preX_of_mem hL 1 ((pipePrefix m L hL 1).run s) hgmem
          ⟨extraIdx 0, he0_lt_m⟩ (by rw [rootGate_wireSet]; simp)
        have hpxt := pipeStep_preX_of_mem hL 1 ((pipePrefix m L hL 1).run s) hgmem
          ⟨rootIdx m 0, by simp [rootIdx]⟩ (by rw [rootGate_wireSet]; simp)
        have htarg_eq := rootGate_target m L 0 hL hj0
        rw [pipePrefix, ClassicalCircuit.run_append, ← htarg_eq, hrun]
        have hstep_g : ∀ st : Fin (m + 2) → Bool,
            (rootGate m L 0 hL hj0).step st (rootGate m L 0 hL hj0).target =
              (st ⟨rootIdx m 0, by simp [rootIdx]⟩ ^^
                (st ⟨mainIdx 0 0, h0_lt_m⟩ && st ⟨extraIdx 0, he0_lt_m⟩)) := by
          intro st
          rw [rootGate, ClassicalGate.step_toffoli, ClassicalGate.target_toffoli,
            Function.update_self]
        rw [hstep_g, hpx0, hpx1, hpxt, htarg_eq]
        have hne0 : (⟨mainIdx 0 0, h0_lt_m⟩ : Fin (m + 2)) ≠ ⟨rootIdx m 0, by simp [rootIdx]⟩ := by
          intro h; have hv := congrArg Fin.val h
          have h1 := extraIdx_lt_stageStart_of_lt hj0
          simp only [extraIdx, stageStart_zero, Nat.pow_zero] at h1
          simp only [mainIdx, rootIdx, stageStart_zero, ite_true] at hv; omega
        have hne1 : (⟨extraIdx 0, he0_lt_m⟩ : Fin (m + 2)) ≠ ⟨rootIdx m 0, by simp [rootIdx]⟩ := by
          intro h; have hv := congrArg Fin.val h
          have := extraIdx_lt_stageStart_of_lt hj0
          simp only [rootIdx, ite_true] at hv; omega
        have hrm0 : (⟨rootIdx m 0, by simp [rootIdx]⟩ : Fin (m + 2)).val = m := by simp [rootIdx]
        have hcond0 : ¬((⟨mainIdx 0 0, h0_lt_m⟩ : Fin (m + 2)) = ⟨rootIdx m 0, by simp [rootIdx]⟩ ∧
            (⟨mainIdx 0 0, h0_lt_m⟩ : Fin (m + 2)).val ≠ m) := fun hc => hne0 hc.1
        have hcond1 : ¬((⟨extraIdx 0, he0_lt_m⟩ : Fin (m + 2)) = ⟨rootIdx m 0, by simp [rootIdx]⟩ ∧
            (⟨extraIdx 0, he0_lt_m⟩ : Fin (m + 2)).val ≠ m) := fun hc => hne1 hc.1
        have hcondt : ¬((⟨rootIdx m 0, by simp [rootIdx]⟩ : Fin (m + 2)) =
            ⟨rootIdx m 0, by simp [rootIdx]⟩ ∧
            (⟨rootIdx m 0, by simp [rootIdx]⟩ : Fin (m + 2)).val ≠ m) := fun hc => hc.2 hrm0
        rw [ite_eq_right hcondt, ite_eq_right hcond0, ite_eq_right hcond1]
        have hr0_fin : (⟨rootIdx m 0, by simp [rootIdx]⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
          Fin.ext hrm0
        rw [hr0_fin, hst1_anc, hst1_0, hst1_1]; simp
      refine ⟨?_, ?_⟩
      · intro _ i hij u hu
        have hi0 : i = 0 := by omega
        have hu0 : u = 0 := by subst hi0; norm_num at hu; omega
        subst hi0; subst hu0
        rw [pipePrefix_unchanged hL s _ (Nat.zero_le 1) (fun t _ ht =>
          mainIdx_target_step hL hj0 (by norm_num) (fun j' hj' _ => by omega))]
        simp [pipePrefix, blockVal]
      · constructor
        · intro hroot q hq
          have hr0 := hroot 0 le_rfl
          rw [hval0, Bool.and_eq_true] at hr0
          rw [stageStart_succ, stageStart_zero] at hq
          have hq01 : q = 0 ∨ q = 1 := by omega
          rcases hq01 with rfl | rfl
          · exact hr0.1
          · exact hr0.2
        · intro hall r hr
          have hr0 : r = 0 := by omega
          subst hr0
          rw [hval0, hall 0 (by rw [stageStart_succ, stageStart_zero]; omega),
            hall 1 (by rw [stageStart_succ, stageStart_zero]; omega)]
          rfl
    | succ j ih =>
      intro hj1
      have hj : j < L := by omega
      rcases ih hj with ⟨ih_main, ih_root⟩
      have hmain_step :
          (∀ q (hq : q < stageStart (j + 1)),
            s ⟨q, by have := stageStart_mono (by omega : j + 1 ≤ L); omega⟩ = true) →
          ∀ i (hij : i ≤ j + 1) u (hu : u < 2 ^ i),
            (pipePrefix m L hL (3 * (j + 1) - i + 1)).run s
              ⟨mainIdx i u, by have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; omega⟩ =
              blockVal L hL s (j + 1) hj1 (j + 1 - i) u := by
        intro hPprev
        have hPj : ∀ q (hq : q < stageStart j),
            s ⟨q, by have := stageStart_mono (by omega : j ≤ L); omega⟩ = true := fun q hq =>
          hPprev q (lt_of_lt_of_le hq (stageStart_mono (Nat.le_succ j)))
        suffices hd : ∀ d (hd_le : d ≤ j + 1) u (hu : u < 2 ^ (j + 1 - d)),
            (pipePrefix m L hL (3 * (j + 1) - (j + 1 - d) + 1)).run s
              ⟨mainIdx (j + 1 - d) u, by
                have := mainIdx_lt_stageStart_of_lt (by omega : j + 1 - d < L) hu; omega⟩ =
              blockVal L hL s (j + 1) hj1 d u by
          intro i hij u hu
          have hsub : j + 1 - (j + 1 - i) = i := by omega
          have h := hd (j + 1 - i) (by omega) u (by rwa [hsub])
          convert h using 2 <;> simp [hsub]
        intro d
        induction d with
        | zero =>
          intro _ u hu
          have hsub : j + 1 - 0 = j + 1 := by omega
          have hu' : u < 2 ^ (j + 1) := by simpa [hsub] using hu
          simp only [hsub]
          rw [pipePrefix_unchanged hL s _ (Nat.zero_le _) (fun t _ ht =>
            mainIdx_target_step hL hj1 hu' (fun j' hj' _ => by omega))]
          simp [pipePrefix, blockVal, hu']
        | succ d ihd =>
          intro hd_le u hu
          set i := j + 1 - (d + 1)
          have hi_lt : i < j + 1 := by omega
          have hi1 : i + 1 = j + 1 - d := by omega
          have ht_eq : 3 * (j + 1) - i = 3 * (j + 1) - (i + 1) + 1 := by omega
          have h2u : 2 * u < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
          have h2u1 : 2 * u + 1 < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
          have hc1_val : (pipePrefix m L hL (3 * (j + 1) - i)).run s
              ⟨mainIdx (i + 1) (2 * u), by
                have := mainIdx_lt_stageStart_of_lt (by omega : i + 1 < L) h2u; omega⟩ =
              blockVal L hL s (j + 1) hj1 d (2 * u) := by
            have := ihd (by omega) (2 * u) (by rwa [← hi1])
            convert this using 2 <;> simp [hi1, ht_eq]
          have hc2_val : (pipePrefix m L hL (3 * (j + 1) - i)).run s
              ⟨mainIdx (i + 1) (2 * u + 1), by
                have := mainIdx_lt_stageStart_of_lt (by omega : i + 1 < L) h2u1; omega⟩ =
              blockVal L hL s (j + 1) hj1 d (2 * u + 1) := by
            have := ihd (by omega) (2 * u + 1) (by rwa [← hi1])
            convert this using 2 <;> simp [hi1, ht_eq]
          have htarg_true : (pipePrefix m L hL (3 * (j + 1) - i)).run s
              ⟨mainIdx i u, by have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; omega⟩ =
              true := by
            rw [pipePrefix_unchanged hL s _ (by omega : 3 * j - i + 1 ≤ 3 * (j + 1) - i)
              (fun t h1 h2 => mainIdx_target_step hL (by omega) hu (fun j' hj' _ => by omega))]
            rw [ih_main hPj i (by omega) u hu]
            have hdu : (u + 1) * 2 ^ (j - i) ≤ 2 ^ j := by
              calc (u + 1) * 2 ^ (j - i) ≤ 2 ^ i * 2 ^ (j - i) :=
                    Nat.mul_le_mul_right _ (by omega)
                _ = 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
            rw [blockVal_eq_true_iff hL s j hj (j - i) u hdu]
            intro v hv
            have hlt_pow : u * 2 ^ (j - i) + v < 2 ^ j := by
              calc u * 2 ^ (j - i) + v < u * 2 ^ (j - i) + 2 ^ (j - i) := by omega
                _ = (u + 1) * 2 ^ (j - i) := by ring
                _ ≤ 2 ^ j := hdu
            exact hPprev _ (mainIdx_lt_stageStart_of_lt (Nat.lt_succ_self j) hlt_pow)
          set t := 3 * (j + 1) - i
          let w1 : Fin (m + 2) := ⟨mainIdx (i + 1) (2 * u), by
            have := mainIdx_lt_stageStart_of_lt (by omega : i + 1 < L) h2u; omega⟩
          let w2 : Fin (m + 2) := ⟨mainIdx (i + 1) (2 * u + 1), by
            have := mainIdx_lt_stageStart_of_lt (by omega : i + 1 < L) h2u1; omega⟩
          let wt : Fin (m + 2) := ⟨mainIdx i u, by
            have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; omega⟩
          have hgmem : mainGate m L i u hL (by omega) hu ∈ stepToffoliGates m L hL t := by
            rw [stepToffoliGates, List.mem_append]
            exact Or.inl ((mem_stepMainGates_iff hL t _).mpr
              ⟨j + 1, i, u, hj1, hi_lt, hu, rfl, rfl⟩)
          have hrun := pipeStep_run_target hL t ((pipePrefix m L hL t).run s) hgmem
          have hpx1 := pipeStep_preX_of_mem hL t ((pipePrefix m L hL t).run s) hgmem w1
            (by rw [mainGate_wireSet]; simp [w1])
          have hpx2 := pipeStep_preX_of_mem hL t ((pipePrefix m L hL t).run s) hgmem w2
            (by rw [mainGate_wireSet]; simp [w2])
          have hpxt := pipeStep_preX_of_mem hL t ((pipePrefix m L hL t).run s) hgmem wt
            (by rw [mainGate_wireSet]; simp [wt])
          have htarg_eq : (mainGate m L i u hL (by omega) hu).target = wt :=
            mainGate_target m L i u hL (by omega) hu
          change (pipePrefix m L hL (t + 1)).run s wt = blockVal L hL s (j + 1) hj1 (d + 1) u
          rw [pipePrefix, ClassicalCircuit.run_append, ← htarg_eq, hrun]
          have hstep_g : ∀ st : Fin (m + 2) → Bool,
              (mainGate m L i u hL (by omega) hu).step st
                (mainGate m L i u hL (by omega) hu).target = (st wt ^^ (st w1 && st w2)) := by
            intro st
            rw [mainGate, ClassicalGate.step_toffoli, ClassicalGate.target_toffoli,
              Function.update_self]
          rw [hstep_g, hpx1, hpx2, hpxt, htarg_eq]
          have hne1 : w1 ≠ wt := by
            intro h; simp only [w1, wt, Fin.ext_iff] at h
            have := (mainIdx_inj h2u hu h).1; omega
          have hne2 : w2 ≠ wt := by
            intro h; simp only [w2, wt, Fin.ext_iff] at h
            have := (mainIdx_inj h2u1 hu h).1; omega
          have hnem : wt.val ≠ m := by
            have := mainIdx_lt_stageStart_of_lt (by omega : i < L) hu; simp only [wt]; omega
          simp only [hne1, hne2, false_and, ite_false]
          rw [show (pipePrefix m L hL t).run s wt = true from htarg_true,
            show (pipePrefix m L hL t).run s w1 = _ from hc1_val,
            show (pipePrefix m L hL t).run s w2 = _ from hc2_val]
          simp [blockVal, hnem]
      refine ⟨hmain_step, ?_⟩
      have hroot_val : (∀ q (hq : q < stageStart (j + 1)),
            s ⟨q, by have := stageStart_mono (by omega : j + 1 ≤ L); omega⟩ = true) →
          (pipePrefix m L hL (3 * (j + 1) + 2)).run s
            ⟨rootIdx m (j + 1), by
              simp only [rootIdx, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
              have := extraIdx_lt_stageStart_of_lt hj; omega⟩ =
            (blockVal L hL s (j + 1) hj1 (j + 1) 0 &&
              s ⟨extraIdx (j + 1), by have := extraIdx_lt_stageStart_of_lt hj1; omega⟩) := by
        intro hPprev
        set t := 3 * (j + 1) + 1
        let w0 : Fin (m + 2) := ⟨mainIdx 0 0, by
          have := mainIdx_lt_stageStart_of_lt (by omega : 0 < L) (by norm_num : 0 < 2 ^ 0); omega⟩
        let w1 : Fin (m + 2) := ⟨extraIdx (j + 1), by
          have := extraIdx_lt_stageStart_of_lt hj1; omega⟩
        let wt : Fin (m + 2) := ⟨rootIdx m (j + 1), by
          simp only [rootIdx, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          have := extraIdx_lt_stageStart_of_lt hj; omega⟩
        have hmain0 : (pipePrefix m L hL t).run s w0 = blockVal L hL s (j + 1) hj1 (j + 1) 0 := by
          simpa [t, w0] using hmain_step hPprev 0 (Nat.zero_le _) 0 (by norm_num)
        have hextra_cur : (pipePrefix m L hL t).run s w1 = s w1 := by
          rw [pipePrefix_unchanged hL s _ (Nat.zero_le t) (fun t' _ ht' =>
            extraIdx_not_targeted_lt hL hj1 (by omega)), pipePrefix, ClassicalCircuit.run_empty]
        have hextra_prev : (pipePrefix m L hL t).run s
            ⟨extraIdx j, by have := extraIdx_lt_stageStart_of_lt hj; omega⟩ = true := by
          rw [pipePrefix_unchanged hL s _ (Nat.zero_le t) (fun t' _ ht' =>
            extraIdx_not_targeted_lt hL hj (by omega)), pipePrefix, ClassicalCircuit.run_empty]
          exact hPprev _ (extraIdx_lt_stageStart_succ j)
        have hgmem : rootGate m L (j + 1) hL hj1 ∈ stepToffoliGates m L hL t := by
          rw [stepToffoliGates, List.mem_append]
          exact Or.inr ((mem_stepRootGates_iff hL t _).mpr ⟨j + 1, hj1, rfl, rfl⟩)
        have hrun := pipeStep_run_target hL t ((pipePrefix m L hL t).run s) hgmem
        have hpx0 := pipeStep_preX_of_mem hL t ((pipePrefix m L hL t).run s) hgmem w0
          (by rw [rootGate_wireSet]; simp [w0])
        have hpx1 := pipeStep_preX_of_mem hL t ((pipePrefix m L hL t).run s) hgmem w1
          (by rw [rootGate_wireSet]; simp [w1])
        have hpxt := pipeStep_preX_of_mem hL t ((pipePrefix m L hL t).run s) hgmem wt
          (by rw [rootGate_wireSet]; simp [wt])
        have htarg_eq : (rootGate m L (j + 1) hL hj1).target = wt :=
          rootGate_target m L (j + 1) hL hj1
        change (pipePrefix m L hL (t + 1)).run s wt =
          (blockVal L hL s (j + 1) hj1 (j + 1) 0 && s w1)
        rw [pipePrefix, ClassicalCircuit.run_append, ← htarg_eq, hrun]
        have hstep_g : ∀ st : Fin (m + 2) → Bool,
            (rootGate m L (j + 1) hL hj1).step st (rootGate m L (j + 1) hL hj1).target =
              (st wt ^^ (st w0 && st w1)) := by
          intro st
          rw [rootGate, ClassicalGate.step_toffoli, ClassicalGate.target_toffoli,
            Function.update_self]
        rw [hstep_g, hpx0, hpx1, hpxt, htarg_eq]
        have hne0 : w0 ≠ wt := by
          intro h; simp only [w0, wt, Fin.ext_iff, rootIdx, Nat.succ_ne_zero, ite_false,
            Nat.add_sub_cancel] at h
          exact mainIdx_ne_extraIdx (by norm_num) h
        have hne1 : w1 ≠ wt := by
          intro h; simp only [w1, wt, Fin.ext_iff, rootIdx, Nat.succ_ne_zero, ite_false,
            Nat.add_sub_cancel] at h
          have := extraIdx_inj h; omega
        simp only [hne0, hne1, false_and, ite_false]
        have hrt_eq : wt = ⟨extraIdx j, by have := extraIdx_lt_stageStart_of_lt hj; omega⟩ := by
          simp [wt, rootIdx]
        have hex_ne : extraIdx j ≠ m := by
          have := extraIdx_lt_stageStart_of_lt hj; omega
        rw [hrt_eq, hextra_prev, hmain0, hextra_cur]
        simp [hex_ne]
      constructor
      · intro hroots q hq
        have hPprev : ∀ q' (hq' : q' < stageStart (j + 1)),
            s ⟨q', by have := stageStart_mono (by omega : j + 1 ≤ L); omega⟩ = true :=
          ih_root.mp (fun r hr => hroots r (Nat.le_succ_of_le hr))
        by_cases hlt : q < stageStart (j + 1)
        · exact hPprev q hlt
        · have hrj1 := hroots (j + 1) le_rfl
          rw [hroot_val hPprev, Bool.and_eq_true] at hrj1
          rw [blockVal_eq_true_iff hL s (j + 1) hj1 (j + 1) 0 (by simp)] at hrj1
          rw [stageStart_succ] at hq
          by_cases hqm : q < extraIdx (j + 1)
          · have hv : q - stageStart (j + 1) < 2 ^ (j + 1) := by simp [extraIdx] at hqm; omega
            have := hrj1.1 (q - stageStart (j + 1)) hv
            convert this using 2
            exact Fin.ext (by simp [mainIdx]; omega)
          · have hqe : q = extraIdx (j + 1) := by simp [extraIdx] at hqm ⊢; omega
            convert hrj1.2 using 2
            exact Fin.ext hqe
      · intro hall r hr
        by_cases hrj : r ≤ j
        · exact ih_root.mpr (fun q hq =>
            hall q (lt_of_lt_of_le hq (stageStart_mono (Nat.le_succ _)))) r hrj
        · have hreq : r = j + 1 := by omega
          subst hreq
          have hPprev : ∀ q (hq : q < stageStart (j + 1)),
              s ⟨q, by have := stageStart_mono (by omega : j + 1 ≤ L); omega⟩ = true :=
            fun q hq => hall q (lt_of_lt_of_le hq (stageStart_mono (Nat.le_succ _)))
          rw [hroot_val hPprev, Bool.and_eq_true]
          refine ⟨?_, hall _ (extraIdx_lt_stageStart_succ (j + 1))⟩
          rw [blockVal_eq_true_iff hL s (j + 1) hj1 (j + 1) 0 (by simp)]
          intro v hv
          exact hall _ (mainIdx_lt_stageStart_of_lt (Nat.lt_succ_self (j + 1)) (by simpa using hv))
  have hLm1 : L - 1 < L := by omega
  have hLm1_succ : L - 1 + 1 = L := by omega
  rcases hmain_and_root (L - 1) hLm1 with ⟨hlast_main, hlast_root⟩
  have hfreeze : ∀ r (hr : r < L) (hr_lt : rootIdx m r < m + 2),
      (pipePrefix m L hL (3 * L)).run s ⟨rootIdx m r, hr_lt⟩ =
        (pipePrefix m L hL (3 * r + 2)).run s ⟨rootIdx m r, hr_lt⟩ := fun r hr hr_lt =>
    pipePrefix_unchanged hL s _ (by omega : 3 * r + 2 ≤ 3 * L)
      (fun t h1 _ => rootIdx_not_targeted_ge hL hr h1 hr_lt)
  refine ⟨?_, ?_⟩
  · constructor
    · intro hst q hq
      have h1 : ∀ r (hr : r ≤ L - 1),
          (pipePrefix m L hL (3 * r + 2)).run s
            ⟨rootIdx m r, by
              by_cases hr0 : r = 0
              · simp [rootIdx, hr0]
              · simp only [rootIdx, hr0, ite_false]
                have := extraIdx_lt_stageStart_of_lt (by omega : r - 1 < L); omega⟩ = true := by
        intro r hr
        rw [← hfreeze r (by omega)]
        exact hst r (by omega)
      exact hlast_root.mp h1 q (by rwa [hLm1_succ])
    · intro hall r hr
      rw [hfreeze r hr]
      exact hlast_root.mpr (fun q hq => hall q (by rwa [← hLm1_succ])) r (by omega)
  · intro hall
    have hPprev : ∀ q (hq : q < stageStart (L - 1)),
        s ⟨q, by have := stageStart_mono (by omega : L - 1 ≤ L); omega⟩ = true :=
      fun q hq => hall q (lt_of_lt_of_le hq (stageStart_mono (by omega)))
    refine ⟨?_, ?_⟩
    · intro i hi u hu
      have hlast_t : 3 * (L - 1) - i + 1 ≤ 3 * L := by omega
      rw [pipePrefix_unchanged hL s _ hlast_t (fun t h1 h2 =>
        mainIdx_target_step hL hi hu (fun j' hj' hj'L => by omega))]
      rw [hlast_main hPprev i (by omega) u hu]
      have hdu : (u + 1) * 2 ^ (L - 1 - i) ≤ 2 ^ (L - 1) := by
        calc (u + 1) * 2 ^ (L - 1 - i) ≤ 2 ^ i * 2 ^ (L - 1 - i) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (L - 1) := by rw [← Nat.pow_add]; congr 1; omega
      rw [blockVal_eq_true_iff hL s (L - 1) hLm1 (L - 1 - i) u hdu]
      intro v hv
      have hlt_pow : u * 2 ^ (L - 1 - i) + v < 2 ^ (L - 1) := by
        calc u * 2 ^ (L - 1 - i) + v < u * 2 ^ (L - 1 - i) + 2 ^ (L - 1 - i) := by omega
          _ = (u + 1) * 2 ^ (L - 1 - i) := by ring
          _ ≤ 2 ^ (L - 1) := hdu
      exact hall _ (mainIdx_lt_stageStart_of_lt hLm1 hlt_pow)
    · rw [pipePrefix_unchanged hL s _ (Nat.zero_le (3 * L)) (fun t _ ht =>
        extraIdx_not_targeted_lt hL hLm1 (by omega))]
      rw [pipePrefix, ClassicalCircuit.run_empty]
      exact hall _ (extraIdx_lt_stageStart_of_lt hLm1)

/-! ### Bundled public pipeline interface -/

/-- Existence and full specification of the 3-clock pipelined binary reduction circuit for `m ≥ 5`:
produces `L` root wires (`2 ≤ L ≤ Nat.log 2 m`), `2^L` conditionally-true free wires, and
`≤ 2^L` untouched remainder controls in depth `≤ 6 * L` and size `≤ 2 * 2^L`. -/
theorem exists_mcxPipeline {m : ℕ} (hm : 5 ≤ m) :
    ∃ (L : ℕ) (P : ClassicalCircuit (m + 2))
      (roots freeWires rem : List (Fin (m + 2))),
      2 ≤ L ∧ L ≤ Nat.log 2 m ∧ 2 ^ L ≤ m ∧
      P.depth ≤ 6 * L ∧ P.size ≤ 2 * 2 ^ L ∧
      roots.Nodup ∧ freeWires.Nodup ∧ rem.Nodup ∧
      roots.length = L ∧ freeWires.length = 2 ^ L ∧
      rem.length ≤ 2 ^ L ∧ rem.length ≤ m ∧
      (∀ q ∈ roots, q.val < m + 1) ∧
      (∀ q ∈ freeWires, q.val < m + 1) ∧
      (∀ q ∈ rem, q.val < m + 1) ∧
      (∀ q ∈ roots, q ∉ freeWires) ∧
      (∀ q ∈ rem, q ∉ freeWires) ∧
      (∀ q ∈ rem, q ∉ roots) ∧
      (∀ A ∈ P.layers, ∀ g ∈ A.gates, ⟨m + 1, by omega⟩ ∉ g.wireSet) ∧
      (∀ s : Fin (m + 2) → Bool, s ⟨m, by omega⟩ = false →
        (∀ q ∈ rem, P.run s q = s q) ∧
        (allTrue roots (P.run s) = true → ∀ w ∈ freeWires, P.run s w = true) ∧
        ((allTrue roots (P.run s) && allTrue rem s) =
          allTrue ((List.finRange m).map (Fin.castLE (by omega))) s)) := by
  have hspec := pipeLevels_spec hm
  set L := pipeLevels m
  change 2 ≤ L ∧ L ≤ Nat.log 2 m ∧ stageStart L ≤ m ∧ m < stageStart (L + 1) at hspec
  rcases hspec with ⟨hL2, hL_log, hL_le, hm_lt⟩
  have hL1 : 1 ≤ L := by omega
  have hpowL_le : 2 ^ L ≤ m := le_trans (two_pow_le_stageStart hL1) hL_le
  set P := pipePrefix m L hL_le (3 * L)
  let roots : List (Fin (m + 2)) :=
    (List.range L).attach.map fun ⟨r, hr⟩ =>
      ⟨rootIdx m r, by
        have hrL : r < L := List.mem_range.mp hr
        by_cases hr0 : r = 0
        · simp [rootIdx, hr0]
        · simp only [rootIdx, hr0, ite_false]
          have := extraIdx_lt_stageStart_of_lt (by omega : r - 1 < L); omega⟩
  let mainWires : List (Fin (m + 2)) :=
    (List.range L).attach.flatMap fun ⟨i, hi⟩ =>
      (List.range (2 ^ i)).attach.map fun ⟨u, hu⟩ =>
        ⟨mainIdx i u, by
          have := mainIdx_lt_stageStart_of_lt (List.mem_range.mp hi) (List.mem_range.mp hu); omega⟩
  let lastExtra : Fin (m + 2) :=
    ⟨extraIdx (L - 1), by have := extraIdx_lt_stageStart_of_lt (by omega : L - 1 < L); omega⟩
  let freeWires : List (Fin (m + 2)) := lastExtra :: mainWires
  let rem : List (Fin (m + 2)) :=
    (List.range (m - stageStart L)).attach.map fun ⟨k, hk⟩ =>
      ⟨stageStart L + k, by have := List.mem_range.mp hk; omega⟩
  have hroots_len : roots.length = L := by simp [roots]
  have hfree_len : freeWires.length = 2 ^ L := by
    have hmain_len : mainWires.length = 2 ^ L - 1 := by
      have aux : ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < L),
          (l.attach.flatMap fun ⟨i, hi⟩ =>
            (List.range (2 ^ i)).attach.map fun ⟨u, hu⟩ =>
              (⟨mainIdx i u, by
                have := mainIdx_lt_stageStart_of_lt (hl i hi) (List.mem_range.mp hu); omega⟩ :
                Fin (m + 2))).length =
            (l.map fun i => 2 ^ i).sum := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a l ih =>
          intro hl
          simp only [List.attach_cons, List.flatMap_cons, List.length_append, List.length_map,
            List.length_attach, List.length_range, List.map_cons, List.sum_cons]
          congr 1
          rw [List.flatMap_map]
          exact ih (fun i hi => hl i (List.mem_cons_of_mem a hi))
      have h1 := aux (List.range L) (fun i hi => List.mem_range.mp hi)
      have hgeom : ∀ k, ((List.range k).map fun i => 2 ^ i).sum = 2 ^ k - 1 := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.sum_append, ihk]
          simp only [List.map_singleton, List.sum_singleton, Nat.pow_succ]
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      exact h1.trans (hgeom L)
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    simp only [freeWires, List.length_cons, hmain_len]; omega
  have hrem_len : rem.length = m - stageStart L := by simp [rem]
  have hrem_le : rem.length ≤ 2 ^ L := by rw [hrem_len, stageStart_succ] at *; omega
  have hroots_nodup : roots.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr List.nodup_range)]
    intro ⟨r₁, hr₁⟩ _ ⟨r₂, hr₂⟩ _ heq
    dsimp only at heq; simp only [Fin.ext_iff] at heq
    have h1 : r₁ < L := List.mem_range.mp hr₁
    have h2 : r₂ < L := List.mem_range.mp hr₂
    apply Subtype.ext; dsimp only
    by_cases h10 : r₁ = 0 <;> by_cases h20 : r₂ = 0
    · omega
    · simp only [rootIdx, h10, h20, ite_true, ite_false] at heq
      have := extraIdx_lt_stageStart_of_lt (by omega : r₂ - 1 < L); omega
    · simp only [rootIdx, h10, h20, ite_true, ite_false] at heq
      have := extraIdx_lt_stageStart_of_lt (by omega : r₁ - 1 < L); omega
    · simp only [rootIdx, h10, h20, ite_false] at heq
      have := extraIdx_inj heq; omega
  have hfree_nodup : freeWires.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm'
      simp only [mainWires, List.mem_flatMap, List.mem_map] at hm'
      rcases hm' with ⟨⟨i, _⟩, _, ⟨u, hu⟩, _, heq⟩
      simp only [lastExtra, Fin.ext_iff] at heq
      exact mainIdx_ne_extraIdx (List.mem_range.mp hu) heq
    · apply pairwise_flatMap_aux
      · intro ⟨i, hi⟩ _
        rw [List.pairwise_map]
        have hnd : (List.range (2 ^ i)).attach.Pairwise fun x y => x.1 ≠ y.1 :=
          (List.nodup_attach.mpr List.nodup_range).imp fun hne heq => hne (Subtype.ext heq)
        exact hnd.imp fun {x y} hne heq => by
          simp only [Fin.ext_iff] at heq
          exact hne (mainIdx_inj (List.mem_range.mp x.2) (List.mem_range.mp y.2) heq).2
      · have hnd_i : (List.range L).attach.Pairwise fun x y => x.1 ≠ y.1 :=
          (List.nodup_attach.mpr List.nodup_range).imp fun hne heq => hne (Subtype.ext heq)
        refine hnd_i.imp ?_
        intro ⟨i₁, _⟩ ⟨i₂, _⟩ hne q₁ hq₁ q₂ hq₂ heq
        rcases List.mem_map.mp hq₁ with ⟨⟨u₁, hu₁⟩, _, rfl⟩
        rcases List.mem_map.mp hq₂ with ⟨⟨u₂, hu₂⟩, _, rfl⟩
        simp only [Fin.ext_iff] at heq
        exact hne (mainIdx_inj (List.mem_range.mp hu₁) (List.mem_range.mp hu₂) heq).1
  have hrem_nodup : rem.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr List.nodup_range)]
    intro ⟨k₁, _⟩ _ ⟨k₂, _⟩ _ heq
    dsimp only at heq; simp only [Fin.ext_iff] at heq
    exact Subtype.ext (by dsimp only; omega)
  refine ⟨L, P, roots, freeWires, rem, hL2, hL_log, hpowL_le, ?_,
    pipePrefix_size_le m L hL_le, hroots_nodup, hfree_nodup, hrem_nodup, hroots_len, hfree_len,
    hrem_le, by omega, ?_, ?_, ?_, ?_, ?_, ?_, pipePrefix_target_ne_top m L hL_le (3 * L), ?_⟩
  · rw [pipePrefix_depth]; omega
  · intro q hq
    rcases List.mem_map.mp hq with ⟨⟨r, hr⟩, _, rfl⟩
    have hrL : r < L := List.mem_range.mp hr
    dsimp only
    by_cases hr0 : r = 0
    · simp [rootIdx, hr0]
    · simp only [rootIdx, hr0, ite_false]
      have := extraIdx_lt_stageStart_of_lt (by omega : r - 1 < L); omega
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hmain
    · have := extraIdx_lt_stageStart_of_lt (by omega : L - 1 < L); simp [lastExtra]; omega
    · simp only [mainWires, List.mem_flatMap, List.mem_map] at hmain
      rcases hmain with ⟨⟨i, hi⟩, _, ⟨u, hu⟩, _, rfl⟩
      dsimp only
      have := mainIdx_lt_stageStart_of_lt (List.mem_range.mp hi) (List.mem_range.mp hu); omega
  · intro q hq
    rcases List.mem_map.mp hq with ⟨⟨k, hk⟩, _, rfl⟩
    dsimp only; have := List.mem_range.mp hk; omega
  · intro q hqr hqf
    rcases List.mem_map.mp hqr with ⟨⟨r, hr⟩, _, rfl⟩
    have hrL : r < L := List.mem_range.mp hr
    rcases List.mem_cons.mp hqf with heq | hmain
    · simp only [lastExtra, Fin.ext_iff] at heq
      by_cases hr0 : r = 0
      · simp only [rootIdx, hr0, ite_true] at heq
        have := extraIdx_lt_stageStart_of_lt (by omega : L - 1 < L); omega
      · simp only [rootIdx, hr0, ite_false] at heq
        have := extraIdx_inj heq; omega
    · simp only [mainWires, List.mem_flatMap, List.mem_map] at hmain
      rcases hmain with ⟨⟨i, hi⟩, _, ⟨u, hu⟩, _, heq⟩
      simp only [Fin.ext_iff] at heq
      by_cases hr0 : r = 0
      · simp only [rootIdx, hr0, ite_true] at heq
        have := mainIdx_lt_stageStart_of_lt (List.mem_range.mp hi) (List.mem_range.mp hu); omega
      · simp only [rootIdx, hr0, ite_false] at heq
        exact mainIdx_ne_extraIdx (List.mem_range.mp hu) heq
  · intro q hqr hqf
    rcases List.mem_map.mp hqr with ⟨⟨k, _⟩, _, rfl⟩
    rcases List.mem_cons.mp hqf with heq | hmain
    · simp only [lastExtra, Fin.ext_iff] at heq
      have := extraIdx_lt_stageStart_of_lt (by omega : L - 1 < L); omega
    · simp only [mainWires, List.mem_flatMap, List.mem_map] at hmain
      rcases hmain with ⟨⟨i, hi⟩, _, ⟨u, hu⟩, _, heq⟩
      simp only [Fin.ext_iff] at heq
      have := mainIdx_lt_stageStart_of_lt (List.mem_range.mp hi) (List.mem_range.mp hu); omega
  · intro q hqr hqroot
    rcases List.mem_map.mp hqr with ⟨⟨k, hk⟩, _, rfl⟩
    have hk_lt : k < m - stageStart L := List.mem_range.mp hk
    rcases List.mem_map.mp hqroot with ⟨⟨r, hr⟩, _, heq⟩
    have hrL : r < L := List.mem_range.mp hr
    simp only [Fin.ext_iff] at heq
    by_cases hr0 : r = 0
    · simp only [rootIdx, hr0, ite_true] at heq; omega
    · simp only [rootIdx, hr0, ite_false] at heq
      have := extraIdx_lt_stageStart_of_lt (by omega : r - 1 < L); omega
  · intro s hanc
    rcases pipePrefix_spec hL_le hL1 s hanc with ⟨hps_roots, hps_free⟩
    have hroots_iff : allTrue roots (P.run s) = true ↔
        ∀ q (hq : q < stageStart L), s ⟨q, by omega⟩ = true := by
      rw [allTrue_eq_true_iff]
      constructor
      · intro h
        apply hps_roots.mp
        intro r hr
        exact h _ (List.mem_map.mpr ⟨⟨r, List.mem_range.mpr hr⟩, List.mem_attach _ _, rfl⟩)
      · intro h q hq
        rcases List.mem_map.mp hq with ⟨⟨r, hr⟩, _, rfl⟩
        exact hps_roots.mpr h r (List.mem_range.mp hr)
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨⟨k, hk⟩, _, rfl⟩
      rw [pipePrefix_unchanged hL_le s _ (Nat.zero_le (3 * L)) (fun t _ _ g hg heq => by
        rw [stepToffoliGates, List.mem_append] at hg
        rcases hg with hm' | hr'
        · rcases (mem_stepMainGates_iff hL_le t g).mp hm' with ⟨j', i', u', hj', hij', hu', _, rfl⟩
          rw [mainGate_target, Fin.ext_iff] at heq; dsimp only at heq
          have := mainIdx_lt_stageStart_of_lt (by omega : i' < L) hu'; omega
        · rcases (mem_stepRootGates_iff hL_le t g).mp hr' with ⟨j', hj', _, rfl⟩
          rw [rootGate_target, Fin.ext_iff] at heq; dsimp only at heq
          by_cases hj'0 : j' = 0
          · simp only [rootIdx, hj'0, ite_true] at heq
            have := List.mem_range.mp hk; omega
          · simp only [rootIdx, hj'0, ite_false] at heq
            have := extraIdx_lt_stageStart_of_lt (by omega : j' - 1 < L); omega)]
      rw [pipePrefix, ClassicalCircuit.run_empty]
    · intro hrt w hw
      have hP := hroots_iff.mp hrt
      rcases hps_free hP with ⟨hmain_t, hextra_t⟩
      rcases List.mem_cons.mp hw with rfl | hmain
      · exact hextra_t
      · simp only [mainWires, List.mem_flatMap, List.mem_map] at hmain
        rcases hmain with ⟨⟨i, hi⟩, _, ⟨u, hu⟩, _, rfl⟩
        exact hmain_t i (List.mem_range.mp hi) u (List.mem_range.mp hu)
    · apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, hroots_iff, allTrue_eq_true_iff, allTrue_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩ q hq
        rcases List.mem_map.mp hq with ⟨⟨u, hu⟩, _, rfl⟩
        by_cases hul : u < stageStart L
        · exact h1 u hul
        · have hk : u - stageStart L < m - stageStart L := by omega
          have hmem : (⟨u, by omega⟩ : Fin (m + 2)) ∈ rem :=
            List.mem_map.mpr ⟨⟨u - stageStart L, List.mem_range.mpr hk⟩, List.mem_attach _ _,
              Fin.ext (by dsimp only; omega)⟩
          exact h2 _ hmem
      · intro h
        refine ⟨fun q hq => h _ (List.mem_map.mpr ⟨⟨q, by omega⟩, List.mem_finRange _, rfl⟩),
          fun q hq => ?_⟩
        rcases List.mem_map.mp hq with ⟨⟨k, hk⟩, _, rfl⟩
        have hk_lt : k < m - stageStart L := List.mem_range.mp hk
        exact h _ (List.mem_map.mpr ⟨⟨stageStart L + k, by omega⟩, List.mem_finRange _, rfl⟩)

end Papers.arxiv_2603_16527
