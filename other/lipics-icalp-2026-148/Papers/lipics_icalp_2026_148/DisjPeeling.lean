module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_148.ThresholdReductions
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Disjointness Combinatorics (Claim 45 & Lemma 47)

This module proves Lemma 44 (`INT_{km}^{(k)} ∈ ELDL_{k, 0}`), Claim 45 (every 1-monochromatic
rectangle of `DISJ_n` has cardinality at most `2 ^ n`), and Lemma 47 (greedy peeling of the
balanced restriction of `DISJ_{3m}`).
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Finset

/-! ### 1. Lemma 44: `INT_{km}^{(k)} ∈ ELDL_{k, 0}` of size `k * m` -/

section Lemma44

/-- Flattened form of `layeredInt k m` on `(Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)`. -/
@[expose] def layeredIntFlat (k m : ℕ)
    (p : (Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)) : Bool :=
  layeredInt k m (Function.curry p.1, Function.curry p.2)

private theorem countAlternations_replicate_append_int (b : Bool) (n : ℕ) (l : List Bool) :
    DecisionList.countAlternations (List.replicate (n + 1) b ++ l) =
      DecisionList.countAlternations (b :: l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : DecisionList.countAlternations (b :: (List.replicate (n + 1) b ++ l)) =
        DecisionList.countAlternations (List.replicate (n + 1) b ++ l) := by
      rw [List.replicate_succ, List.cons_append, DecisionList.countAlternations_cons_cons]
      simp
    rw [List.replicate_succ, List.cons_append, h1, ih]

private theorem countAlternations_flatMap_int {α β : Type*}
    (is : List α) (f : α → List β) (g : β → Bool) (out : α → Bool) (d : Bool)
    (hpos : ∀ i ∈ is, 0 < (f i).length)
    (hout : ∀ i ∈ is, ∀ e ∈ f i, g e = out i) :
    DecisionList.countAlternations ((is.flatMap f).map g ++ [d]) =
      DecisionList.countAlternations (is.map out ++ [d]) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons,
      List.cons_append]
    have hmap : (f i).map g = List.replicate (f i).length (out i) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.length_map .., fun b hb => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact hout i List.mem_cons_self e he
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos i List.mem_cons_self))
    rw [hmap, hr, countAlternations_replicate_append_int]
    have ih' := ih (fun a ha => hpos a (List.mem_cons_of_mem i ha))
      (fun a ha => hout a (List.mem_cons_of_mem i ha))
    cases h1 : (is.flatMap f).map g ++ [d] with
    | nil => simp at h1
    | cons a as =>
      cases h2 : is.map out ++ [d] with
      | nil => simp at h2
      | cons c cs =>
        have hac : a = c := by
          cases is with
          | nil =>
            simp only [List.flatMap_nil, List.map_nil, List.nil_append] at h1 h2
            rw [h1] at h2
            exact (List.cons.inj h2).1
          | cons i' is' =>
            simp only [List.map_cons, List.cons_append] at h2
            have hc : c = out i' := (List.cons.inj h2).1.symm
            have hne' : f i' ≠ [] :=
              List.ne_nil_of_length_pos (hpos i' (List.mem_cons_of_mem i List.mem_cons_self))
            cases hf : f i' with
            | nil => exact absurd hf hne'
            | cons e0 es0 =>
              simp only [List.flatMap_cons, hf, List.map_append, List.map_cons,
                List.cons_append] at h1
              have ha : a = g e0 := (List.cons.inj h1).1.symm
              rw [ha, hc]
              exact hout i' (List.mem_cons_of_mem i List.mem_cons_self) e0 (by rw [hf]; simp)
        subst hac
        rw [h1, h2] at ih'
        simp only [DecisionList.countAlternations_cons_cons, ih']

/-- **Lemma 44**: `INT_{km}^{(k)}` (`layeredIntFlat k m`) is computable by an all-true-trigger
`ELDL` of size `k * m` and alternation depth at most `k` (with exact depth `k` and
`firstOutput = false` when `k ≥ 1`, `m ≥ 1`). -/
theorem layeredInt_eldl_upper_bound (k m : ℕ) :
    ∃ L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)),
      L.UsesClass IsELTF₂ ∧ L.AllTriggersTrue ∧ L.Computes (layeredIntFlat k m) ∧
      L.size = k * m ∧ L.altDepth ≤ k ∧
      (1 ≤ k → 1 ≤ m → L.altDepth = k ∧ L.firstOutput = false) := by
  let q11 (i : Fin k) (j : Fin m)
      (p : (Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)) : Bool :=
    p.1 (i, j) && p.2 (i, j)
  let blockEntries (i : Fin k) :
      List (DecisionListEntry ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool))) :=
    let out : Bool := decide ((i.1 + 1) % 2 = 0)
    (List.finRange m).map fun j => ⟨q11 i j, true, out⟩
  let L : DecisionList ((Fin k × Fin m → Bool) × (Fin k × Fin m → Bool)) :=
    ⟨(List.finRange k).flatMap blockEntries, decide (k % 2 = 1)⟩
  have hblock_len : ∀ i : Fin k, (blockEntries i).length = m := fun i => by simp [blockEntries]
  have hblock_out : ∀ i : Fin k, ∀ e ∈ blockEntries i, e.output = decide ((i.1 + 1) % 2 = 0) := by
    intro i e he
    simp only [blockEntries, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    rfl
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [L, List.mem_flatMap] at he
    obtain ⟨i, _, he⟩ := he
    simp only [blockEntries, List.mem_map] at he
    obtain ⟨j, _, rfl⟩ := he
    refine ⟨-2, fun a => if a = (i, j) then 1 else 0, fun a => if a = (i, j) then 1 else 0,
      fun p => ?_⟩
    have hs1 : ∑ a : Fin k × Fin m, (if a = (i, j) then (1 : ℤ) else 0) * bitInt (p.1 a) =
        bitInt (p.1 (i, j)) := by
      rw [Finset.sum_eq_single (i, j)
        (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have hs2 : ∑ a : Fin k × Fin m, (if a = (i, j) then (1 : ℤ) else 0) * bitInt (p.2 a) =
        bitInt (p.2 (i, j)) := by
      rw [Finset.sum_eq_single (i, j)
        (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    rw [hs1, hs2]
    cases h1 : p.1 (i, j) <;> cases h2 : p.2 (i, j) <;> simp [q11, bitInt_eq_ite, h1, h2]
  · intro e he
    simp only [L, List.mem_flatMap] at he
    obtain ⟨i, _, he⟩ := he
    simp only [blockEntries, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    rfl
  · intro p
    have hblock_fires : ∀ i : Fin k,
        (∃ e ∈ blockEntries i, e.query p = e.trigger) ↔
          intFn (Function.curry p.1 i, Function.curry p.2 i) = true := by
      intro i
      constructor
      · rintro ⟨e, he, hfe⟩
        simp only [blockEntries, List.mem_map] at he
        obtain ⟨j, _, rfl⟩ := he
        simp only [q11, Bool.and_eq_true] at hfe
        rw [intFn_eq, disjFn_eq]
        simp only [Cslib.Communication.disjointness, Bool.not_eq_true',
          decide_eq_false_iff_not, not_forall]
        exact ⟨j, by simp [Function.curry, hfe.1, hfe.2]⟩
      · intro hint
        rw [intFn_eq, disjFn_eq] at hint
        simp only [Cslib.Communication.disjointness, Bool.not_eq_true',
          decide_eq_false_iff_not, not_forall] at hint
        obtain ⟨j, hj⟩ := hint
        have h1 : p.1 (i, j) = true := by
          cases h : p.1 (i, j) <;> simp [Function.curry, h] at hj; rfl
        have h2 : p.2 (i, j) = true := by
          cases h : p.2 (i, j) <;> simp [Function.curry, h] at hj; rfl
        exact ⟨⟨q11 i j, true, decide ((i.1 + 1) % 2 = 0)⟩,
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, by simp [q11, h1, h2]⟩
    have heval_scan : ∀ (is : List (Fin k)),
        DecisionList.evalList (is.flatMap blockEntries) L.default p =
        match is.find? (fun i => intFn (Function.curry p.1 i, Function.curry p.2 i)) with
        | none => L.default
        | some i => decide ((i.1 + 1) % 2 = 0) := by
      intro is
      induction is with
      | nil => rfl
      | cons i rest ih =>
        simp only [List.flatMap_cons, DecisionList.evalList_append, List.find?_cons]
        cases hint : intFn (Function.curry p.1 i, Function.curry p.2 i)
        · rw [DecisionList.evalList_eq_default_of_not_firesAny]
          · exact ih
          · intro e he hf
            have := (hblock_fires i).mp ⟨e, he, hf⟩
            rw [hint] at this; cases this
        · exact DecisionList.evalList_eq_of_const_output (hblock_out i)
            ((hblock_fires i).mpr hint)
    change DecisionList.evalList ((List.finRange k).flatMap blockEntries) L.default p = _
    rw [heval_scan (List.finRange k)]
    rfl
  · simp [L, DecisionList.size_eq_length, List.length_flatMap, hblock_len, List.map_const',
      List.sum_replicate]
  · by_cases hm0 : m = 0
    · have hnil : L.entries = [] := by
        rw [List.eq_nil_iff_length_eq_zero]
        simp [L, List.length_flatMap, hblock_len, hm0]
      simp [DecisionList.altDepth_eq, DecisionList.outputs_eq, hnil,
        DecisionList.countAlternations_singleton]
    · rw [DecisionList.altDepth_eq, DecisionList.outputs_eq]
      rw [countAlternations_flatMap_int (List.finRange k) blockEntries (·.output)
        (fun i => decide ((i.1 + 1) % 2 = 0)) L.default
        (fun i _ => by rw [hblock_len]; omega) (fun i _ => hblock_out i)]
      have hle := DecisionList.countAlternations_le_length_sub_one
        ((List.finRange k).map (fun i => decide ((i.1 + 1) % 2 = 0)) ++ [L.default])
      simpa using hle
  · intro hk hm
    have halt_exact : ∀ (t : ℕ),
        DecisionList.countAlternations
          ((List.range t).map (fun j => decide ((j + 1) % 2 = 0)) ++
            [decide (t % 2 = 1)]) = t := by
      intro t
      have hgen : ∀ (t offset : ℕ),
          DecisionList.countAlternations
            ((List.range t).map (fun j => decide ((offset + j + 1) % 2 = 0)) ++
              [decide ((offset + t) % 2 = 1)]) = t := by
        intro t
        induction t with
        | zero => intro offset; simp [DecisionList.countAlternations_singleton]
        | succ t ih =>
          intro offset
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
          have hcomp : ((fun j => decide ((offset + j + 1) % 2 = 0)) ∘ Nat.succ) =
              fun j => decide (((offset + 1) + j + 1) % 2 = 0) := by
            funext j; simp only [Function.comp_def, decide_eq_decide]; omega
          rw [hcomp]
          have hhead : ((List.range t).map (fun j => decide (((offset + 1) + j + 1) % 2 = 0)) ++
              [decide ((offset + (t + 1)) % 2 = 1)]).head? =
              some (decide ((offset + 2) % 2 = 0)) := by
            cases t with
            | zero =>
              simp only [List.range_zero, List.map_nil, List.nil_append, List.head?_cons,
                Option.some.injEq, decide_eq_decide]
              omega
            | succ t' =>
              rw [List.range_succ_eq_map, List.map_cons, List.cons_append, List.head?_cons]
          cases htail : ((List.range t).map (fun j => decide (((offset + 1) + j + 1) % 2 = 0)) ++
              [decide ((offset + (t + 1)) % 2 = 1)]) with
          | nil => simp at htail
          | cons b bs =>
            rw [htail] at hhead
            simp only [List.head?_cons, Option.some.injEq] at hhead
            have hne : decide ((offset + 0 + 1) % 2 = 0) ≠ b := by
              rw [hhead]
              intro heq
              have hiff := eq_iff_iff.mp
                (by simpa [decide_eq_true_eq] using congrArg (· = true) heq)
              omega
            rw [DecisionList.countAlternations_cons_cons]
            split_ifs
            have ih' := ih (offset + 1)
            have hdef : offset + 1 + t = offset + (t + 1) := by omega
            rw [hdef, htail] at ih'
            rw [ih']
            omega
      simpa using hgen t 0
    constructor
    · rw [DecisionList.altDepth_eq, DecisionList.outputs_eq]
      rw [countAlternations_flatMap_int (List.finRange k) blockEntries (·.output)
        (fun i => decide ((i.1 + 1) % 2 = 0)) L.default
        (fun i _ => by rw [hblock_len]; omega) (fun i _ => hblock_out i)]
      have hmap_eq : (List.finRange k).map (fun i => decide ((i.1 + 1) % 2 = 0)) =
          (List.range k).map (fun j => decide ((j + 1) % 2 = 0)) := by
        apply List.ext_getElem <;> simp
      rw [hmap_eq]
      exact halt_exact k
    · have hhead_fin : ∀ {n : ℕ} (hn : 0 < n),
          ∃ rest, List.finRange n = ⟨0, hn⟩ :: rest := by
        intro n hn
        cases n with
        | zero => omega
        | succ n' => exact ⟨_, List.finRange_succ⟩
      obtain ⟨rk, hrk⟩ := hhead_fin (by omega : 0 < k)
      obtain ⟨rm, hrm⟩ := hhead_fin (by omega : 0 < m)
      have hent : L.entries =
          ⟨q11 ⟨0, by omega⟩ ⟨0, by omega⟩, true, false⟩ ::
            (rm.map (fun j => ⟨q11 ⟨0, by omega⟩ j, true, false⟩) ++
              rk.flatMap blockEntries) := by
        simp only [L, hrk, List.flatMap_cons, blockEntries, hrm, List.map_cons, List.cons_append]
        rfl
      rw [DecisionList.firstOutput_eq_head, hent]

end Lemma44

/-! ### 2. Claim 45, Balanced `DISJ_{3m}`, and Lemma 47 -/

section DisjCombinatorics

/-- **Claim 45**: Every 1-monochromatic rectangle `A × B` of `DISJ_n` has cardinality
`|A| * |B| ≤ 2 ^ n`. -/
theorem disj_one_mono_rect_card_le {n : ℕ} (A B : Finset (BitString n))
    (hmono : ∀ x ∈ A, ∀ y ∈ B, disjFn (x, y) = true) :
    A.card * B.card ≤ 2 ^ n := by
  classical
  induction n with
  | zero =>
    have hA : A.card ≤ 1 := (Finset.card_le_univ A).trans_eq (by simp)
    have hB : B.card ≤ 1 := (Finset.card_le_univ B).trans_eq (by simp)
    nlinarith
  | succ n ih =>
    let A0 := A.filter fun x => x (Fin.last n) = false
    let A1 := A.filter fun x => x (Fin.last n) = true
    let B0 := B.filter fun y => y (Fin.last n) = false
    let B1 := B.filter fun y => y (Fin.last n) = true
    have hA_card : A.card = A0.card + A1.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
        cases x (Fin.last n) <;> simp
      · rw [Finset.disjoint_left]; intro x h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; cases h2'
    have hB_card : B.card = B0.card + B1.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext y
        simp only [B0, B1, Finset.mem_union, Finset.mem_filter]
        cases y (Fin.last n) <;> simp
      · rw [Finset.disjoint_left]; intro y h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; cases h2'
    have hproj_card : ∀ (S : Finset (BitString (n + 1))) (b : Bool),
        (∀ x ∈ S, x (Fin.last n) = b) → (S.image Fin.init).card = S.card := by
      intro S b hb
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hxy j) i
      exact (hb x hx).trans (hb y hy).symm
    have hproj_disj : ∀ (S T : Finset (BitString (n + 1))), S ⊆ A → T ⊆ B →
        ∀ x' ∈ S.image Fin.init, ∀ y' ∈ T.image Fin.init, disjFn (x', y') = true := by
      intro S T hSA hTB x' hx' y' hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      have hd := hmono x (hSA hx) y (hTB hy)
      rw [disjFn_eq] at hd ⊢
      simp only [Cslib.Communication.disjointness, decide_eq_true_eq] at hd ⊢
      intro i
      exact hd i.castSucc
    have hA1B1 : A1 = ∅ ∨ B1 = ∅ := by
      by_contra h
      push Not at h
      obtain ⟨x, hx⟩ := h.1
      obtain ⟨y, hy⟩ := h.2
      have hd := hmono x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      simp only [disjFn_eq, Cslib.Communication.disjointness, decide_eq_true_eq] at hd
      have hlast := hd (Fin.last n)
      have hx1 : x (Fin.last n) = true := (Finset.mem_filter.mp hx).2
      have hy1 : y (Fin.last n) = true := (Finset.mem_filter.mp hy).2
      rw [hx1, hy1] at hlast
      simp at hlast
    rcases hA1B1 with hA1 | hB1
    · have h1 := ih (A0.image Fin.init) (B0.image Fin.init)
        (hproj_disj A0 B0 (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have h2 := ih (A0.image Fin.init) (B1.image Fin.init)
        (hproj_disj A0 B1 (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [hproj_card A0 false (fun x hx => (Finset.mem_filter.mp hx).2),
        hproj_card B0 false (fun y hy => (Finset.mem_filter.mp hy).2)] at h1
      rw [hproj_card A0 false (fun x hx => (Finset.mem_filter.mp hx).2),
        hproj_card B1 true (fun y hy => (Finset.mem_filter.mp hy).2)] at h2
      rw [hA_card, hB_card, hA1, Finset.card_empty, add_zero, mul_add, pow_succ]
      omega
    · have h1 := ih (A0.image Fin.init) (B0.image Fin.init)
        (hproj_disj A0 B0 (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have h2 := ih (A1.image Fin.init) (B0.image Fin.init)
        (hproj_disj A1 B0 (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [hproj_card A0 false (fun x hx => (Finset.mem_filter.mp hx).2),
        hproj_card B0 false (fun y hy => (Finset.mem_filter.mp hy).2)] at h1
      rw [hproj_card A1 true (fun x hx => (Finset.mem_filter.mp hx).2),
        hproj_card B0 false (fun y hy => (Finset.mem_filter.mp hy).2)] at h2
      rw [hA_card, hB_card, hB1, Finset.card_empty, add_zero, add_mul, pow_succ]
      omega

/-- Balanced strings of length `3 * m` with exact Hamming weight `m`, used in the restricted
communication matrix of `DISJ_{3m}` and `INT_{3mk}^{(k)}`. -/
abbrev BalVec (m : ℕ) : Type :=
  {x : BitString (3 * m) // (Finset.univ.filter fun i : Fin (3 * m) => x i = true).card = m}

/-- Cardinality of `BalVec m` equals `N = (3 * m).choose m`. -/
theorem card_balVec (m : ℕ) : Fintype.card (BalVec m) = (3 * m).choose m := by
  classical
  let φ : BalVec m → {S : Finset (Fin (3 * m)) // S.card = m} :=
    fun x => ⟨Finset.univ.filter fun i => x.1 i = true, x.2⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro x₁ x₂ heq
      have hS := congrArg Subtype.val heq
      apply Subtype.ext
      funext i
      have hi : (x₁.1 i = true) ↔ (x₂.1 i = true) := by
        have := Finset.ext_iff.mp hS i
        simpa [φ] using this
      cases h1 : x₁.1 i <;> cases h2 : x₂.1 i <;> simp_all
    · intro S
      let x : BitString (3 * m) := fun i => decide (i ∈ S.1)
      have hfilt : (Finset.univ.filter fun i => x i = true) = S.1 := by
        ext i; simp [x]
      exact ⟨⟨x, by simpa [hfilt] using S.2⟩, Subtype.ext hfilt⟩
  rw [Fintype.card_of_bijective hbij, Fintype.card_subtype]
  have hpow : (Finset.univ.filter fun S : Finset (Fin (3 * m)) => S.card = m) =
      Finset.powersetCard m Finset.univ := by ext S; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Every row `x : BalVec m` has exact disjointness degree `D = (2 * m).choose m`. -/
theorem card_balVec_disj_row (m : ℕ) (x : BalVec m) :
    (Finset.univ.filter fun y : BalVec m => disjFn (x.1, y.1) = true).card = (2 * m).choose m := by
  classical
  let Z : Finset (Fin (3 * m)) := Finset.univ.filter fun i => x.1 i = false
  have hZ_card : Z.card = 2 * m := by
    have hsum : (Finset.univ.filter fun i => x.1 i = true).card + Z.card = 3 * m := by
      rw [← Finset.card_union_of_disjoint]
      · have hu : (Finset.univ.filter fun i => x.1 i = true) ∪ Z = Finset.univ := by
          ext i; simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; cases x.1 i <;> simp
        rw [hu, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro i h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; cases h2'
    have hx := x.2
    omega
  let φ : {y : BalVec m // disjFn (x.1, y.1) = true} →
      {S : Finset (Fin (3 * m)) // S ∈ Z.powersetCard m} :=
    fun y => ⟨Finset.univ.filter fun i => y.1.1 i = true, by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, y.1.2⟩
      intro i hi
      have hyi : y.1.1 i = true := (Finset.mem_filter.mp hi).2
      have hd := y.2
      simp only [disjFn_eq, Cslib.Communication.disjointness, decide_eq_true_eq] at hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have hxi := hd i
      cases h : x.1 i <;> simp [h, hyi] at hxi ⊢⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro y₁ y₂ heq
      have hS := congrArg Subtype.val heq
      apply Subtype.ext; apply Subtype.ext; funext i
      have hi : (y₁.1.1 i = true) ↔ (y₂.1.1 i = true) := by
        have := Finset.ext_iff.mp hS i
        simpa [φ] using this
      cases h1 : y₁.1.1 i <;> cases h2 : y₂.1.1 i <;> simp_all
    · intro S
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp S.2
      let y : BitString (3 * m) := fun i => decide (i ∈ S.1)
      have hfilt : (Finset.univ.filter fun i => y i = true) = S.1 := by ext i; simp [y]
      have hd : disjFn (x.1, y) = true := by
        simp only [disjFn_eq, Cslib.Communication.disjointness, decide_eq_true_eq]
        intro i
        by_cases hi : i ∈ S.1
        · have hxf : x.1 i = false := (Finset.mem_filter.mp (hsub hi)).2
          simp [hxf]
        · simp [y, hi]
      exact ⟨⟨⟨y, by simpa [hfilt] using hcard⟩, hd⟩, Subtype.ext hfilt⟩
  have hc := Fintype.card_of_bijective hbij
  rw [Fintype.card_subtype, Fintype.card_coe, Finset.card_powersetCard, hZ_card] at hc
  exact hc

/-- Symmetric column degree: every column `y : BalVec m` has degree `D = (2 * m).choose m`. -/
theorem card_balVec_disj_col (m : ℕ) (y : BalVec m) :
    (Finset.univ.filter fun x : BalVec m => disjFn (x.1, y.1) = true).card = (2 * m).choose m := by
  have heq : (Finset.univ.filter fun x : BalVec m => disjFn (x.1, y.1) = true) =
      Finset.univ.filter fun x : BalVec m => disjFn (y.1, x.1) = true := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [disjFn_eq, disjFn_eq, Cslib.Communication.disjointness, Cslib.Communication.disjointness]
    simp only [decide_eq_true_eq]
    exact forall_congr' fun _ => by simp only [Bool.and_comm]
  rw [heq]
  exact card_balVec_disj_row m y

/-- Lower bound on the central binomial coefficient:
`2 ^ (2 * m) ≤ (2 * m + 1) * (2 * m).choose m`. -/
theorem two_pow_le_mul_centralBinom (m : ℕ) :
    2 ^ (2 * m) ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  rw [← hsum]
  calc ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
      ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [Nat.mul_div_right m (by decide : 0 < 2)] using Nat.choose_le_middle k (2 * m)
    _ = (2 * m + 1) * (2 * m).choose m := by simp

/-- **Lemma 47**: Let `N = (3 * m).choose m` and `D = (2 * m).choose m`. Removing at most `N / 10`
rows and at most `N / 10` columns from the balanced restriction of `DISJ_{3m}` leaves at least
`4 * N * D / 5` ones, and greedy peeling yields sub-indices `R' ⊆ R₀`, `C' ⊆ C₀` with
`|R'| ≥ N / 2`, `|C'| ≥ N / 2`, and every row/column in `R' × C'` having at least `3 * D / 8`
ones. -/
theorem disj_restricted_peeling (m : ℕ) (R₀ C₀ : Finset (BalVec m))
    (hR₀ : 10 * ((3 * m).choose m - R₀.card) ≤ (3 * m).choose m)
    (hC₀ : 10 * ((3 * m).choose m - C₀.card) ≤ (3 * m).choose m) :
    let N := (3 * m).choose m
    let D := (2 * m).choose m
    4 * (N * D) ≤ 5 * ((R₀ ×ˢ C₀).filter fun p => disjFn (p.1.1, p.2.1) = true).card ∧
    ∃ R' C' : Finset (BalVec m), R' ⊆ R₀ ∧ C' ⊆ C₀ ∧
      N ≤ 2 * R'.card ∧ N ≤ 2 * C'.card ∧
      (∀ x ∈ R', 3 * D ≤ 8 * (C'.filter fun y => disjFn (x.1, y.1) = true).card) ∧
      (∀ y ∈ C', 3 * D ≤ 8 * (R'.filter fun x => disjFn (x.1, y.1) = true).card) := by
  classical
  dsimp only
  set N := (3 * m).choose m
  set D := (2 * m).choose m
  have hN_eq : Fintype.card (BalVec m) = N := card_balVec m
  have hD_pos : 0 < D := Nat.choose_pos (by omega)
  have hR₀_le : R₀.card ≤ N := by rw [← hN_eq]; exact Finset.card_le_univ R₀
  have hC₀_le : C₀.card ≤ N := by rw [← hN_eq]; exact Finset.card_le_univ C₀
  let ones (R C : Finset (BalVec m)) : ℕ :=
    ((R ×ˢ C).filter fun p => disjFn (p.1.1, p.2.1) = true).card
  -- Helper lemmas expressing `ones R C` as row-sum and column-sum.
  have hones_row : ∀ R C : Finset (BalVec m),
      ones R C = ∑ x ∈ R, (C.filter fun y => disjFn (x.1, y.1) = true).card := by
    intro R C
    unfold ones
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => by
      rw [Finset.card_filter]
  have hones_col : ∀ R C : Finset (BalVec m),
      ones R C = ∑ y ∈ C, (R.filter fun x => disjFn (x.1, y.1) = true).card := by
    intro R C
    unfold ones
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => by
      rw [Finset.card_filter]
  -- Total ones on `univ × univ` equals `N * D`.
  have hones_univ : ones Finset.univ Finset.univ = N * D := by
    rw [hones_row]
    simp only [card_balVec_disj_row m, Finset.sum_const, Finset.card_univ, hN_eq, smul_eq_mul]
    rfl
  -- Part 1: removing `N - |R₀|` rows and `N - |C₀|` columns deletes at most
  -- `(2N - |R₀| - |C₀|) * D` ones.
  have hones_R₀C₀ : N * D ≤ ones R₀ C₀ + (N - R₀.card) * D + (N - C₀.card) * D := by
    let allOnes := ((Finset.univ : Finset (BalVec m)) ×ˢ Finset.univ).filter
      fun p : BalVec m × BalVec m => disjFn (p.1.1, p.2.1) = true
    let badR := ((Finset.univ \ R₀) ×ˢ Finset.univ).filter
      fun p : BalVec m × BalVec m => disjFn (p.1.1, p.2.1) = true
    let badC := (Finset.univ ×ˢ (Finset.univ \ C₀)).filter
      fun p : BalVec m × BalVec m => disjFn (p.1.1, p.2.1) = true
    have hsub : allOnes ⊆ ((R₀ ×ˢ C₀).filter fun p => disjFn (p.1.1, p.2.1) = true) ∪
        badR ∪ badC := by
      intro ⟨x, y⟩ hp
      have hd := (Finset.mem_filter.mp hp).2
      by_cases hx : x ∈ R₀
      · by_cases hy : y ∈ C₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hd⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩, hd⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, Finset.mem_univ _⟩, hd⟩))
    have hbadR_card : badR.card = (N - R₀.card) * D := by
      rw [show badR.card = ones (Finset.univ \ R₀) Finset.univ from rfl, hones_row]
      simp only [card_balVec_disj_row m, Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset (Finset.subset_univ R₀), Finset.card_univ, hN_eq]
      rfl
    have hbadC_card : badC.card = (N - C₀.card) * D := by
      rw [show badC.card = ones Finset.univ (Finset.univ \ C₀) from rfl, hones_col]
      simp only [card_balVec_disj_col m, Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset (Finset.subset_univ C₀), Finset.card_univ, hN_eq]
      rfl
    have hle := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le
      (((R₀ ×ˢ C₀).filter fun p => disjFn (p.1.1, p.2.1) = true) ∪ badR) badC
    have hu2 := Finset.card_union_le ((R₀ ×ˢ C₀).filter fun p => disjFn (p.1.1, p.2.1) = true) badR
    have hall : allOnes.card = N * D := hones_univ
    have hones_eq : ((R₀ ×ˢ C₀).filter fun p => disjFn (p.1.1, p.2.1) = true).card =
        ones R₀ C₀ := rfl
    omega
  have hpart1 : 4 * (N * D) ≤ 5 * ones R₀ C₀ := by
    have h1 : 10 * ((N - R₀.card) * D) ≤ N * D := by
      calc 10 * ((N - R₀.card) * D) = (10 * (N - R₀.card)) * D := by ring
        _ ≤ N * D := Nat.mul_le_mul_right D hR₀
    have h2 : 10 * ((N - C₀.card) * D) ≤ N * D := by
      calc 10 * ((N - C₀.card) * D) = (10 * (N - C₀.card)) * D := by ring
        _ ≤ N * D := Nat.mul_le_mul_right D hC₀
    omega
  refine ⟨hpart1, ?_⟩
  -- Part 2: Greedy peeling by strong induction on `R.card + C.card`!
  have hpeel : ∀ (k : ℕ) (R C : Finset (BalVec m)), R.card + C.card = k →
      R ⊆ R₀ → C ⊆ C₀ →
      8 * ones R₀ C₀ ≤ 8 * ones R C + 3 * ((R₀.card - R.card) + (C₀.card - C.card)) * D →
      ∃ R' C' : Finset (BalVec m), R' ⊆ R ∧ C' ⊆ C ∧
        8 * ones R₀ C₀ ≤ 8 * ones R' C' + 3 * ((R₀.card - R'.card) + (C₀.card - C'.card)) * D ∧
        (∀ x ∈ R', 3 * D ≤ 8 * (C'.filter fun y => disjFn (x.1, y.1) = true).card) ∧
        (∀ y ∈ C', 3 * D ≤ 8 * (R'.filter fun x => disjFn (x.1, y.1) = true).card) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro R C hcard hRsub hCsub hinv
      by_cases hrow : ∃ x ∈ R, 8 * (C.filter fun y => disjFn (x.1, y.1) = true).card < 3 * D
      · obtain ⟨x, hxR, hdeg⟩ := hrow
        let R1 := R.erase x
        have hR1_sub : R1 ⊆ R := Finset.erase_subset x R
        have hR1_card : R1.card + 1 = R.card := Finset.card_erase_add_one hxR
        have hones_step : ones R C = ones R1 C +
            (C.filter fun y => disjFn (x.1, y.1) = true).card := by
          rw [hones_row R C, hones_row R1 C, ← Finset.add_sum_erase _ _ hxR, add_comm]
        have hR1_le : R1.card ≤ R₀.card := Finset.card_le_card (hR1_sub.trans hRsub)
        have hR_le : R.card ≤ R₀.card := Finset.card_le_card hRsub
        have hinv1 : 8 * ones R₀ C₀ ≤
            8 * ones R1 C + 3 * ((R₀.card - R1.card) + (C₀.card - C.card)) * D := by
          have hsub_eq : R₀.card - R1.card = (R₀.card - R.card) + 1 := by omega
          have hadd_eq : 3 * (((R₀.card - R.card) + 1) + (C₀.card - C.card)) * D =
              3 * ((R₀.card - R.card) + (C₀.card - C.card)) * D + 3 * D := by ring
          calc 8 * ones R₀ C₀
              ≤ 8 * ones R C + 3 * ((R₀.card - R.card) + (C₀.card - C.card)) * D := hinv
            _ = 8 * ones R1 C + 8 * (C.filter fun y => disjFn (x.1, y.1) = true).card +
                  3 * ((R₀.card - R.card) + (C₀.card - C.card)) * D := by
                rw [hones_step]; ring
            _ ≤ 8 * ones R1 C + 3 * D +
                  3 * ((R₀.card - R.card) + (C₀.card - C.card)) * D := by omega
            _ = 8 * ones R1 C + 3 * ((R₀.card - R1.card) + (C₀.card - C.card)) * D := by
                rw [hsub_eq, hadd_eq]; ring
        obtain ⟨R', C', hR', hC', hinv', h1, h2⟩ := ih (R1.card + C.card) (by omega) R1 C rfl
          (hR1_sub.trans hRsub) hCsub hinv1
        exact ⟨R', C', hR'.trans hR1_sub, hC', hinv', h1, h2⟩
      · by_cases hcol : ∃ y ∈ C, 8 * (R.filter fun x => disjFn (x.1, y.1) = true).card < 3 * D
        · obtain ⟨y, hyC, hdeg⟩ := hcol
          let C1 := C.erase y
          have hC1_sub : C1 ⊆ C := Finset.erase_subset y C
          have hC1_card : C1.card + 1 = C.card := Finset.card_erase_add_one hyC
          have hones_step : ones R C = ones R C1 +
              (R.filter fun x => disjFn (x.1, y.1) = true).card := by
            rw [hones_col R C, hones_col R C1, ← Finset.add_sum_erase _ _ hyC, add_comm]
          have hC1_le : C1.card ≤ C₀.card := Finset.card_le_card (hC1_sub.trans hCsub)
          have hC_le : C.card ≤ C₀.card := Finset.card_le_card hCsub
          have hinv1 : 8 * ones R₀ C₀ ≤
              8 * ones R C1 + 3 * ((R₀.card - R.card) + (C₀.card - C1.card)) * D := by
            have hsub_eq : C₀.card - C1.card = (C₀.card - C.card) + 1 := by omega
            have hadd_eq : 3 * ((R₀.card - R.card) + ((C₀.card - C.card) + 1)) * D =
                3 * ((R₀.card - R.card) + (C₀.card - C.card)) * D + 3 * D := by ring
            calc 8 * ones R₀ C₀
                ≤ 8 * ones R C + 3 * ((R₀.card - R.card) + (C₀.card - C.card)) * D := hinv
              _ = 8 * ones R C1 + 8 * (R.filter fun x => disjFn (x.1, y.1) = true).card +
                    3 * ((R₀.card - R.card) + (C₀.card - C.card)) * D := by
                  rw [hones_step]; ring
              _ ≤ 8 * ones R C1 + 3 * D +
                    3 * ((R₀.card - R.card) + (C₀.card - C.card)) * D := by omega
              _ = 8 * ones R C1 + 3 * ((R₀.card - R.card) + (C₀.card - C1.card)) * D := by
                  rw [hsub_eq, hadd_eq]; ring
          obtain ⟨R', C', hR', hC', hinv', h1, h2⟩ := ih (R.card + C1.card) (by omega) R C1 rfl
            hRsub (hC1_sub.trans hCsub) hinv1
          exact ⟨R', C', hR', hC'.trans hC1_sub, hinv', h1, h2⟩
        · push Not at hrow hcol
          exact ⟨R, C, Finset.Subset.refl _, Finset.Subset.refl _, hinv, hrow, hcol⟩
  obtain ⟨R', C', hR'sub, hC'sub, hinv, hrow_deg, hcol_deg⟩ :=
    hpeel (R₀.card + C₀.card) R₀ C₀ rfl (Finset.Subset.refl _) (Finset.Subset.refl _) (by simp)
  -- Upper bounds `ones R' C' ≤ R'.card * D` and `ones R' C' ≤ C'.card * D`.
  have hones_le_R' : ones R' C' ≤ R'.card * D := by
    rw [hones_row]
    calc ∑ x ∈ R', (C'.filter fun y => disjFn (x.1, y.1) = true).card
        ≤ ∑ x ∈ R', (Finset.univ.filter fun y : BalVec m => disjFn (x.1, y.1) = true).card :=
          Finset.sum_le_sum fun x _ => Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_univ C'))
      _ = R'.card * D := by
          simp only [card_balVec_disj_row m, Finset.sum_const, smul_eq_mul]
          rfl
  have hones_le_C' : ones R' C' ≤ C'.card * D := by
    rw [hones_col]
    calc ∑ y ∈ C', (R'.filter fun x => disjFn (x.1, y.1) = true).card
        ≤ ∑ y ∈ C', (Finset.univ.filter fun x : BalVec m => disjFn (x.1, y.1) = true).card :=
          Finset.sum_le_sum fun y _ => Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_univ R'))
      _ = C'.card * D := by
          simp only [card_balVec_disj_col m, Finset.sum_const, smul_eq_mul]
          rfl
  -- Exact arithmetic: `N * D + 3 * (|R'| + |C'|) * D ≤ 8 * ones R' C'`, so
  -- `N ≤ 2 * min(|R'|, |C'|)`.
  have hR'_le : R'.card ≤ R₀.card := Finset.card_le_card hR'sub
  have hC'_le : C'.card ≤ C₀.card := Finset.card_le_card hC'sub
  have hcomb : N * D + 3 * (R'.card + C'.card) * D ≤ 8 * ones R' C' := by
    have h1 : 8 * (N * D) ≤ 8 * ones R₀ C₀ + 8 * ((N - R₀.card) + (N - C₀.card)) * D := by
      have : 8 * ((N - R₀.card) + (N - C₀.card)) * D =
          8 * ((N - R₀.card) * D) + 8 * ((N - C₀.card) * D) := by ring
      omega
    have h2 : 8 * (N * D) ≤ 8 * ones R' C' +
        5 * ((N - R₀.card) + (N - C₀.card)) * D +
        3 * ((N - R'.card) + (N - C'.card)) * D := by
      have hsub1 : (N - R₀.card) + (R₀.card - R'.card) = N - R'.card := by omega
      have hsub2 : (N - C₀.card) + (C₀.card - C'.card) = N - C'.card := by omega
      have halg : 8 * ((N - R₀.card) + (N - C₀.card)) * D +
            3 * ((R₀.card - R'.card) + (C₀.card - C'.card)) * D =
          5 * ((N - R₀.card) + (N - C₀.card)) * D +
            3 * ((N - R'.card) + (N - C'.card)) * D := by
        rw [← hsub1, ← hsub2]; ring
      omega
    have h3 : 5 * ((N - R₀.card) + (N - C₀.card)) * D ≤ N * D := by
      have : 5 * ((N - R₀.card) + (N - C₀.card)) ≤ N := by omega
      exact Nat.mul_le_mul_right D this
    have h4 : 3 * ((N - R'.card) + (N - C'.card)) * D + 3 * (R'.card + C'.card) * D =
        6 * (N * D) := by
      have h5 : (N - R'.card) + (N - C'.card) + (R'.card + C'.card) = 2 * N := by omega
      calc 3 * ((N - R'.card) + (N - C'.card)) * D + 3 * (R'.card + C'.card) * D
          = 3 * ((N - R'.card) + (N - C'.card) + (R'.card + C'.card)) * D := by ring
        _ = 3 * (2 * N) * D := by rw [h5]
        _ = 6 * (N * D) := by ring
    omega
  have hmin : N ≤ 2 * min R'.card C'.card := by
    have hm1 : ones R' C' ≤ min R'.card C'.card * D := by
      rcases le_total R'.card C'.card with h | h
      · rw [min_eq_left h]; exact hones_le_R'
      · rw [min_eq_right h]; exact hones_le_C'
    have hm2 : 2 * min R'.card C'.card ≤ R'.card + C'.card := by omega
    have hm3 : N * D ≤ 2 * min R'.card C'.card * D := by
      have : 3 * (2 * min R'.card C'.card) * D ≤ 3 * (R'.card + C'.card) * D :=
        Nat.mul_le_mul_right D (Nat.mul_le_mul_left 3 hm2)
      have : 8 * ones R' C' ≤ 8 * (min R'.card C'.card * D) := Nat.mul_le_mul_left 8 hm1
      have : 3 * (2 * min R'.card C'.card) * D = 6 * (min R'.card C'.card * D) := by ring
      have : 2 * min R'.card C'.card * D = 2 * (min R'.card C'.card * D) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right hm3 hD_pos
  exact ⟨R', C', hR'sub, hC'sub, by omega, by omega, hrow_deg, hcol_deg⟩

end DisjCombinatorics

end Papers.lipics_icalp_2026_148
