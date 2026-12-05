module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.SwappingAndFreePool

/-!
# Canonical Paired-Block Decomposition Definitions and Structural Invariants

This module defines the paired-block decomposition (`PairedBlock`, `SymplecticBlockDecomp`,
`pairedSet`, `decomposeCol`, `SymplecticBlockDecomp.IsCanonical`) corresponding to
`\eqref{generalsymplecticdecompose}` of Olga Azenhas, *The inverse reduction map in the quantum
Littlewood-Richardson bijection* (`arXiv:2606.24840v2`), and proves its reconstruction,
canonicity, parity, and unpaired-word properties under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-- The subword `pairedSet a` consisting of entries `x ∈ a` whose parity-swap `Nat.paritySwap x`
also belongs to `a` (representing `a ∩ s(a)`). -/
def pairedSet (a : List ℕ) : List ℕ :=
  a.filter fun x ↦ decide (Nat.paritySwap x ∈ a)

/-- Definitional formula for `pairedSet`. -/
theorem pairedSet_def (a : List ℕ) :
    pairedSet a = a.filter fun x ↦ decide (Nat.paritySwap x ∈ a) := rfl

/-- Evaluation of `pairedSet` on `[]`. -/
@[simp]
theorem pairedSet_nil : pairedSet [] = [] := rfl

/-- `pairedSet a` is a sublist of `a`. -/
theorem pairedSet_sublist (a : List ℕ) : (pairedSet a).Sublist a :=
  List.filter_sublist

/-- Membership characterization for `pairedSet a`. -/
@[simp, grind =]
theorem mem_pairedSet_iff {a : List ℕ} {x : ℕ} :
    x ∈ pairedSet a ↔ x ∈ a ∧ Nat.paritySwap x ∈ a := by
  simp [pairedSet_def]

/-- `pairedSet a` is invariant under `Nat.paritySwap`. -/
theorem mem_pairedSet_paritySwap_iff {a : List ℕ} {x : ℕ} :
    x ∈ pairedSet a ↔ Nat.paritySwap x ∈ pairedSet a := by
  simp only [mem_pairedSet_iff, paritySwap_involutive_nat]
  exact and_comm

/-- For strictly increasing `a`, `pairedSet a` is strictly increasing. -/
theorem pairwise_lt_pairedSet {a : List ℕ} (ha : a.Pairwise (· < ·)) :
    (pairedSet a).Pairwise (· < ·) :=
  ha.filter _

/-- A **paired block** `PairedBlock` together with its trailing unpaired word `tail`,
representing the interval `List.range' start len` followed by `tail`. -/
@[ext]
structure PairedBlock where
  /-- First (odd) entry of the paired consecutive interval. -/
  start : ℕ
  /-- Even length `len ≥ 2` of the paired consecutive interval. -/
  len : ℕ
  /-- Trailing unpaired word `u_j` between this paired block and the next. -/
  tail : List ℕ
  deriving DecidableEq, Repr

/-- The list of entries represented by a `PairedBlock`. -/
def PairedBlock.toList (blk : PairedBlock) : List ℕ :=
  List.range' blk.start blk.len ++ blk.tail

/-- Definitional formula for `PairedBlock.toList`. -/
theorem PairedBlock.toList_def (blk : PairedBlock) :
    blk.toList = List.range' blk.start blk.len ++ blk.tail := rfl

/-- Total number of entries in `blk.toList`. -/
def PairedBlock.length (blk : PairedBlock) : ℕ :=
  blk.len + blk.tail.length

/-- Definitional formula for `PairedBlock.length`. -/
theorem PairedBlock.length_def (blk : PairedBlock) :
    blk.length = blk.len + blk.tail.length := rfl

/-- `(blk.toList).length = blk.length`. -/
@[simp, grind =]
theorem PairedBlock.length_toList (blk : PairedBlock) : blk.toList.length = blk.length := by
  simp [toList_def, length_def]

/-- Canonical paired-block decomposition of a column list `a` into an initial unpaired word
`headWord` followed by a list of `PairedBlock`s. -/
@[ext]
structure SymplecticBlockDecomp where
  /-- Leading unpaired word `v_1 ... v_{m_0}` before the first paired block. -/
  headWord : List ℕ
  /-- Maximal paired consecutive intervals `A_j` paired with their trailing unpaired words `u_j`. -/
  blocks : List PairedBlock
  deriving DecidableEq, Repr

/-- Reconstruct the full column list from a `SymplecticBlockDecomp`. -/
def SymplecticBlockDecomp.toList (d : SymplecticBlockDecomp) : List ℕ :=
  d.headWord ++ (d.blocks.map PairedBlock.toList).flatten

/-- Definitional formula for `SymplecticBlockDecomp.toList`. -/
theorem SymplecticBlockDecomp.toList_def (d : SymplecticBlockDecomp) :
    d.toList = d.headWord ++ (d.blocks.map PairedBlock.toList).flatten := rfl

/-- Sum of paired-block lengths `∑ t_j` in a `SymplecticBlockDecomp`. -/
def SymplecticBlockDecomp.blockLenSum (d : SymplecticBlockDecomp) : ℕ :=
  (d.blocks.map PairedBlock.len).sum

/-- Definitional formula for `SymplecticBlockDecomp.blockLenSum`. -/
theorem SymplecticBlockDecomp.blockLenSum_def (d : SymplecticBlockDecomp) :
    d.blockLenSum = (d.blocks.map PairedBlock.len).sum := rfl

/-- Number of entries strictly preceding the `j`-th paired block in `d.toList`. -/
def SymplecticBlockDecomp.prefixLen (d : SymplecticBlockDecomp) (j : ℕ) : ℕ :=
  d.headWord.length + ((d.blocks.take j).map PairedBlock.length).sum

/-- Definitional formula for `SymplecticBlockDecomp.prefixLen`. -/
theorem SymplecticBlockDecomp.prefixLen_def (d : SymplecticBlockDecomp) (j : ℕ) :
    d.prefixLen j = d.headWord.length + ((d.blocks.take j).map PairedBlock.length).sum := rfl

/-- Auxiliary scanner extracting the maximal consecutive run starting at `cur` whose entries
satisfy `isPaired`. -/
def takeConsecRun (isPaired : ℕ → Bool) (cur : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | y :: ys =>
    if y = cur ∧ isPaired y then
      let res := takeConsecRun isPaired (cur + 1) ys
      (res.1 + 1, res.2)
    else
      (0, y :: ys)

/-- Fuel-indexed recursive scanner decomposing a column suffix into `PairedBlock`s. -/
def decomposeBlocksFuel (isPaired : ℕ → Bool) : ℕ → List ℕ → List PairedBlock
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: rest =>
    if isPaired b then
      let run := takeConsecRun isPaired (b + 1) rest
      let after := run.2.span fun x ↦ !isPaired x
      ⟨b, run.1 + 1, after.1⟩ :: decomposeBlocksFuel isPaired fuel after.2
    else
      decomposeBlocksFuel isPaired fuel rest

/-- Evaluation of `takeConsecRun` on `[]`. -/
@[simp]
theorem takeConsecRun_nil (isPaired : ℕ → Bool) (cur : ℕ) :
    takeConsecRun isPaired cur [] = (0, []) := rfl

/-- Step equation for `takeConsecRun` on `y :: ys`. -/
theorem takeConsecRun_cons (isPaired : ℕ → Bool) (cur y : ℕ) (ys : List ℕ) :
    takeConsecRun isPaired cur (y :: ys) =
      if y = cur ∧ isPaired y then
        let res := takeConsecRun isPaired (cur + 1) ys
        (res.1 + 1, res.2)
      else (0, y :: ys) := rfl

/-- Evaluation of `decomposeBlocksFuel` with `0` fuel. -/
@[simp]
theorem decomposeBlocksFuel_zero (isPaired : ℕ → Bool) (xs : List ℕ) :
    decomposeBlocksFuel isPaired 0 xs = [] := rfl

/-- Evaluation of `decomposeBlocksFuel` on `[]`. -/
@[simp]
theorem decomposeBlocksFuel_nil (isPaired : ℕ → Bool) (fuel : ℕ) :
    decomposeBlocksFuel isPaired fuel [] = [] := by
  cases fuel <;> rfl

/-- Step equation for `decomposeBlocksFuel` on `fuel + 1` and `b :: rest`. -/
theorem decomposeBlocksFuel_succ_cons (isPaired : ℕ → Bool) (fuel b : ℕ) (rest : List ℕ) :
    decomposeBlocksFuel isPaired (fuel + 1) (b :: rest) =
      if isPaired b then
        let run := takeConsecRun isPaired (b + 1) rest
        let after := run.2.span fun x ↦ !isPaired x
        ⟨b, run.1 + 1, after.1⟩ :: decomposeBlocksFuel isPaired fuel after.2
      else
        decomposeBlocksFuel isPaired fuel rest := rfl

/-- Canonical paired-block decomposition of any column list `a : List ℕ` into an initial
unpaired word `headWord` and maximal consecutive paired blocks `blocks`. -/
def decomposeCol (a : List ℕ) : SymplecticBlockDecomp :=
  let isPaired : ℕ → Bool := fun x ↦ decide (Nat.paritySwap x ∈ a)
  let init := a.span fun x ↦ !isPaired x
  ⟨init.1, decomposeBlocksFuel isPaired a.length init.2⟩

/-- Definitional formula for `decomposeCol`. -/
theorem decomposeCol_def (a : List ℕ) :
    decomposeCol a =
      let isPaired : ℕ → Bool := fun x ↦ decide (Nat.paritySwap x ∈ a)
      let init := a.span fun x ↦ !isPaired x
      ⟨init.1, decomposeBlocksFuel isPaired a.length init.2⟩ := rfl

/-- Evaluation of `decomposeCol` on `[]`. -/
@[simp]
theorem decomposeCol_nil : decomposeCol [] = ⟨[], []⟩ := rfl

private theorem length_takeConsecRun_snd_le (isPaired : ℕ → Bool) (cur : ℕ) (ys : List ℕ) :
    (takeConsecRun isPaired cur ys).2.length ≤ ys.length := by
  induction ys generalizing cur with
  | nil => simp [takeConsecRun]
  | cons y ys ih =>
    simp only [takeConsecRun]
    split_ifs
    · exact Nat.le_succ_of_le (ih (cur + 1))
    · exact le_rfl

/-- Structural specification of `takeConsecRun`. -/
theorem takeConsecRun_spec (isPaired : ℕ → Bool) (cur : ℕ) (ys : List ℕ) :
    let res := takeConsecRun isPaired cur ys
    List.range' cur res.1 ++ res.2 = ys ∧
    (∀ x ∈ List.range' cur res.1, isPaired x = true) ∧
    (∀ z rs, res.2 = z :: rs → ¬ (z = cur + res.1 ∧ isPaired z = true)) := by
  induction ys generalizing cur with
  | nil => simp [takeConsecRun]
  | cons y ys ih =>
    simp only [takeConsecRun]
    split_ifs with hif
    · rcases hif with ⟨rfl, hy_p⟩
      rcases ih (y + 1) with ⟨hsplit, hmem, hstop⟩
      refine ⟨by rw [List.range'_succ, List.cons_append, hsplit], fun x hx ↦ ?_, fun z rs ↦ ?_⟩
      · rw [List.range'_succ, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hy_p
        · exact hmem x hx'
      · rw [show y + ((takeConsecRun isPaired (y + 1) ys).1 + 1) =
          (y + 1) + (takeConsecRun isPaired (y + 1) ys).1 by omega]
        exact hstop z rs
    · refine ⟨by simp, by simp, fun z rs hcons ↦ ?_⟩
      cases hcons; simpa using hif

/-- Specification of `List.span` splitting a list at the first element failing `p`. -/
theorem span_spec {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.span p).1 ++ (xs.span p).2 = xs ∧
    (∀ x ∈ (xs.span p).1, p x = true) ∧
    (∀ y ys, (xs.span p).2 = y :: ys → p y = false) := by
  rw [List.span_eq_takeWhile_dropWhile]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x = true
    · simp only [List.takeWhile_cons_of_pos hp, List.dropWhile_cons_of_pos hp, List.cons_append,
        List.mem_cons]
      refine ⟨congrArg (x :: ·) ih.1, ?_, ih.2.2⟩
      rintro z (rfl | hz)
      · exact hp
      · exact ih.2.1 z hz
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      rw [List.takeWhile_cons_of_neg, List.dropWhile_cons_of_neg]
      · refine ⟨rfl, by simp, fun y ys hcons ↦ ?_⟩
        cases hcons; exact hpf
      · simp [hpf]
      · simp [hpf]

private def HeadPaired (isPaired : ℕ → Bool) : List ℕ → Prop
  | [] => True
  | b :: _ => isPaired b = true

private def PairedClosed (isPaired : ℕ → Bool) (xs : List ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧
  (∀ x ∈ xs, 1 ≤ x) ∧
  (∀ x ∈ xs, isPaired x = true → Nat.paritySwap x ∈ xs ∧ isPaired (Nat.paritySwap x) = true)

private theorem headPaired_span_not (isPaired : ℕ → Bool) (xs : List ℕ) :
    HeadPaired isPaired (xs.span fun x ↦ !isPaired x).2 := by
  cases heq : (xs.span fun x ↦ !isPaired x).2 with
  | nil => trivial
  | cons y ys =>
    have h := (span_spec (fun x ↦ !isPaired x) xs).2.2 y ys heq
    simpa [HeadPaired] using h

private theorem decomposeBlocksFuel_toList_and_filter (isPaired : ℕ → Bool) (fuel : ℕ)
    (xs : List ℕ) (hlen : xs.length ≤ fuel) (hhead : HeadPaired isPaired xs) :
    ((decomposeBlocksFuel isPaired fuel xs).map PairedBlock.toList).flatten = xs ∧
    ((decomposeBlocksFuel isPaired fuel xs).map
      fun blk ↦ List.range' blk.start blk.len).flatten = xs.filter isPaired := by
  induction fuel generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil; simp [decomposeBlocksFuel]
  | succ fuel ih =>
    cases xs with
    | nil => simp [decomposeBlocksFuel]
    | cons b rest =>
      have hbp : isPaired b = true := hhead
      simp only [decomposeBlocksFuel, hbp, ↓reduceIte]
      set run := takeConsecRun isPaired (b + 1) rest
      set after := run.2.span fun x ↦ !isPaired x
      have hrun := takeConsecRun_spec isPaired (b + 1) rest
      have hspan := span_spec (fun x ↦ !isPaired x) run.2
      have hafter_len : after.2.length ≤ fuel := by
        have h1 : after.1.length + after.2.length = run.2.length := by
          rw [← List.length_append]
          exact congrArg List.length hspan.1
        have h2 : run.2.length ≤ rest.length := length_takeConsecRun_snd_le isPaired (b + 1) rest
        simp only [List.length_cons] at hlen
        omega
      rcases ih after.2 hafter_len (headPaired_span_not isPaired run.2) with ⟨ih_to, ih_filt⟩
      have hxs_split : b :: rest = List.range' b (run.1 + 1) ++ after.1 ++ after.2 := by
        rw [List.append_assoc, hspan.1, List.range'_succ, List.cons_append, hrun.1]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, PairedBlock.toList_def, List.append_assoc]
        rw [ih_to, hspan.1, List.range'_succ, List.cons_append, hrun.1]
      · have hf1 : (List.range' b (run.1 + 1)).filter isPaired = List.range' b (run.1 + 1) := by
          rw [List.filter_eq_self]
          intro x hx
          rcases List.mem_range'.mp hx with ⟨k, hk, rfl⟩
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simpa using hbp
          · have hlt : k - 1 < (takeConsecRun isPaired (b + 1) rest).1 := by
              dsimp only [run] at hk; omega
            exact hrun.2.1 (b + 1 * k) (List.mem_range'.mpr ⟨k - 1, hlt, by omega⟩)
        have hf2 : after.1.filter isPaired = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have h1 := hspan.2.1 x hx
          simpa using h1
        simp only [List.map_cons, List.flatten_cons]
        rw [ih_filt, hxs_split, List.filter_append, List.filter_append, hf1, hf2, List.append_nil]

private theorem odd_head_of_pairedClosed {isPaired : ℕ → Bool} {b : ℕ} {rest : List ℕ}
    (hclosed : PairedClosed isPaired (b :: rest)) (hbp : isPaired b = true) : ¬ Even b := by
  intro he
  have hb_pos : 1 ≤ b := hclosed.2.1 b (by simp)
  have hswap := (hclosed.2.2 b (by simp) hbp).1
  rw [Nat.paritySwap_apply_even he] at hswap
  rcases List.pairwise_cons.mp hclosed.1 with ⟨hb_lt, _⟩
  rcases List.mem_cons.mp hswap with heq | hmem_rest
  · omega
  · have := hb_lt (b - 1) hmem_rest; omega

private theorem even_run_of_pairedClosed {isPaired : ℕ → Bool} {b : ℕ} {rest : List ℕ}
    (hclosed : PairedClosed isPaired (b :: rest)) (hbp : isPaired b = true)
    (hb_odd : ¬ Even b) : Even ((takeConsecRun isPaired (b + 1) rest).1 + 1) := by
  set run := takeConsecRun isPaired (b + 1) rest
  have hrun := takeConsecRun_spec isPaired (b + 1) rest
  have hxs_split : b :: rest = List.range' b (run.1 + 1) ++ run.2 := by
    rw [List.range'_succ, List.cons_append, hrun.1]
  by_contra hodd_len
  let e := b + run.1
  have he_odd : ¬ Even e := by
    have hrun_even : Even run.1 := by
      rcases Nat.even_or_odd run.1 with he | ⟨k, hk⟩
      · exact he
      · exact absurd ⟨k + 1, by omega⟩ hodd_len
    rcases hrun_even with ⟨r, hr⟩
    intro ⟨k, hk⟩
    exact hb_odd ⟨k - r, by omega⟩
  have he_mem : e ∈ b :: rest := by
    rw [hxs_split, List.mem_append]
    exact Or.inl (List.mem_range'.mpr ⟨run.1, Nat.lt_succ_self run.1, by simp [e]⟩)
  have he_paired : isPaired e = true := by
    rcases Nat.eq_zero_or_pos run.1 with h0 | hpos_run
    · simpa [e, h0] using hbp
    · have hlt : run.1 - 1 < (takeConsecRun isPaired (b + 1) rest).1 := by
        dsimp only [run] at hpos_run ⊢; omega
      exact hrun.2.1 e (List.mem_range'.mpr ⟨run.1 - 1, hlt, by dsimp only [e]; omega⟩)
  have hswap_e := hclosed.2.2 e he_mem he_paired
  rw [Nat.paritySwap_apply_odd he_odd] at hswap_e
  have he1_mem : b + (run.1 + 1) ∈ run.2 := by
    have hmem := hswap_e.1
    rw [hxs_split, List.mem_append] at hmem
    rcases hmem with hr | hr2
    · rw [List.mem_range'] at hr; omega
    · exact hr2
  cases hrun2 : run.2 with
  | nil => simp [hrun2] at he1_mem
  | cons z zs =>
    have hpair_split : (List.range' b (run.1 + 1) ++ z :: zs).Pairwise (· < ·) := by
      rw [← hrun2, ← hxs_split]; exact hclosed.1
    have he_lt_z : e < z := (List.pairwise_append.mp hpair_split).2.2 e
      (List.mem_range'.mpr ⟨run.1, Nat.lt_succ_self run.1, by simp [e]⟩) z (by simp)
    have hz_le : z ≤ b + (run.1 + 1) := by
      rw [hrun2, List.mem_cons] at he1_mem
      rcases he1_mem with rfl | hzs
      · exact le_rfl
      · exact ((List.pairwise_cons.mp (List.pairwise_append.mp hpair_split).2.1).1 _ hzs).le
    have hz_eq : z = (b + 1) + run.1 := by omega
    have hz_p : isPaired z = true := by rw [show z = e + 1 by omega]; exact hswap_e.2
    exact hrun.2.2 z zs hrun2 ⟨hz_eq, hz_p⟩

private theorem pairedClosed_after_span {isPaired : ℕ → Bool} {b : ℕ} {rest : List ℕ}
    (hclosed : PairedClosed isPaired (b :: rest)) (hb_odd : ¬ Even b)
    (hlen_even : Even ((takeConsecRun isPaired (b + 1) rest).1 + 1)) :
    PairedClosed isPaired
      ((takeConsecRun isPaired (b + 1) rest).2.span fun x ↦ !isPaired x).2 := by
  set run := takeConsecRun isPaired (b + 1) rest
  set after := run.2.span fun x ↦ !isPaired x
  have hrun := takeConsecRun_spec isPaired (b + 1) rest
  have hspan := span_spec (fun x ↦ !isPaired x) run.2
  have hxs_split : b :: rest = List.range' b (run.1 + 1) ++ (after.1 ++ after.2) := by
    rw [hspan.1, List.range'_succ, List.cons_append, hrun.1]
  have hsub_after : after.2.Sublist (b :: rest) := by
    rw [hxs_split]
    exact (List.sublist_append_right after.1 after.2).trans (List.sublist_append_right _ _)
  refine ⟨hclosed.1.sublist hsub_after, fun z hz ↦ hclosed.2.1 z (hsub_after.subset hz),
    fun z hz hzp ↦ ?_⟩
  have hswap := hclosed.2.2 z (hsub_after.subset hz) hzp
  refine ⟨?_, hswap.2⟩
  have hz_ge : b + (run.1 + 1) ≤ z := by
    have hpair2 : (List.range' b (run.1 + 1) ++ (after.1 ++ after.2)).Pairwise (· < ·) := by
      rw [← hxs_split]; exact hclosed.1
    have hb_last : b + run.1 ∈ List.range' b (run.1 + 1) :=
      List.mem_range'.mpr ⟨run.1, Nat.lt_succ_self run.1, by simp⟩
    have hlt := (List.pairwise_append.mp hpair2).2.2 (b + run.1) hb_last z (by simp [hz])
    omega
  have hs_ge : b + (run.1 + 1) ≤ Nat.paritySwap z := by
    by_cases hze : Even z
    · rw [Nat.paritySwap_apply_even hze]
      rcases eq_or_lt_of_le hz_ge with heq | hlt
      · exfalso
        rcases hlen_even with ⟨k, hk⟩
        have hlen_eq : run.1 + 1 = k + k := hk
        rcases (heq ▸ hze) with ⟨m', hm'⟩
        exact hb_odd ⟨m' - k, by omega⟩
      · omega
    · rw [Nat.paritySwap_apply_odd hze]; omega
  have hmem_s := hswap.1
  rw [hxs_split, List.mem_append, List.mem_append] at hmem_s
  rcases hmem_s with h1 | (h2 | h3)
  · rw [List.mem_range'] at h1; omega
  · have hf : (!isPaired (Nat.paritySwap z)) = true := hspan.2.1 _ h2
    rw [hswap.2] at hf; simp at hf
  · exact h3

private theorem decomposeBlocksFuel_head_eq (isPaired : ℕ → Bool) (fuel : ℕ) (xs : List ℕ)
    (b' : ℕ) (rest' : List ℕ) (hxs : xs = b' :: rest') (hf : 0 < fuel)
    (hb : isPaired b' = true) :
    ∃ tail blks', decomposeBlocksFuel isPaired fuel xs =
      ⟨b', (takeConsecRun isPaired (b' + 1) rest').1 + 1, tail⟩ :: blks' := by
  cases fuel with
  | zero => omega
  | succ f =>
    subst hxs
    rw [decomposeBlocksFuel, ite_eq_left_iff.mpr fun hn ↦ absurd hb hn]
    exact ⟨_, _, rfl⟩

private theorem decomposeBlocksFuel_props (isPaired : ℕ → Bool) (fuel : ℕ) (xs : List ℕ)
    (hlen : xs.length ≤ fuel) (hhead : HeadPaired isPaired xs)
    (hclosed : PairedClosed isPaired xs) :
    (∀ blk ∈ decomposeBlocksFuel isPaired fuel xs,
      ¬ Even blk.start ∧ Even blk.len ∧ 2 ≤ blk.len ∧
      (∀ x ∈ blk.tail, isPaired x = false)) ∧
    (∀ j (hj : j + 1 < (decomposeBlocksFuel isPaired fuel xs).length),
      (decomposeBlocksFuel isPaired fuel xs)[j].tail = [] →
      (decomposeBlocksFuel isPaired fuel xs)[j].start +
        (decomposeBlocksFuel isPaired fuel xs)[j].len <
        (decomposeBlocksFuel isPaired fuel xs)[j + 1].start) := by
  induction fuel generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil; simp [decomposeBlocksFuel]
  | succ fuel ih =>
    cases xs with
    | nil => simp [decomposeBlocksFuel]
    | cons b rest =>
      have hbp : isPaired b = true := hhead
      simp only [decomposeBlocksFuel, hbp, ↓reduceIte]
      set run := takeConsecRun isPaired (b + 1) rest
      set after := run.2.span fun x ↦ !isPaired x
      have hrun := takeConsecRun_spec isPaired (b + 1) rest
      have hspan := span_spec (fun x ↦ !isPaired x) run.2
      have hb_odd := odd_head_of_pairedClosed hclosed hbp
      have hlen_even := even_run_of_pairedClosed hclosed hbp hb_odd
      have hlen_ge : 2 ≤ run.1 + 1 := by
        rcases hlen_even with ⟨k, hk⟩
        have hk' : (takeConsecRun isPaired (b + 1) rest).1 + 1 = k + k := hk
        change 2 ≤ (takeConsecRun isPaired (b + 1) rest).1 + 1
        omega
      have hafter_tail : ∀ x ∈ after.1, isPaired x = false :=
        fun x hx ↦ by simpa using hspan.2.1 x hx
      have hafter_closed := pairedClosed_after_span hclosed hb_odd hlen_even
      have hafter_len : after.2.length ≤ fuel := by
        have h1 : after.1.length + after.2.length = run.2.length := by
          rw [← List.length_append]
          exact congrArg List.length hspan.1
        have h2 : run.2.length ≤ rest.length := length_takeConsecRun_snd_le isPaired (b + 1) rest
        simp only [List.length_cons] at hlen
        omega
      rcases ih after.2 hafter_len (headPaired_span_not isPaired run.2) hafter_closed with
        ⟨ih_props, ih_sep⟩
      refine ⟨fun blk hblk ↦ ?_, fun j hj htail ↦ ?_⟩
      · simp only [List.mem_cons] at hblk
        rcases hblk with rfl | hrest
        · exact ⟨hb_odd, hlen_even, hlen_ge, hafter_tail⟩
        · exact ih_props blk hrest
      · rcases j with _ | j
        · simp only [List.getElem_cons_zero] at htail ⊢
          have heq_run2 : after.2 = run.2 := by
            have := hspan.1; rw [htail, List.nil_append] at this; exact this
          obtain hafter_nil | ⟨b', rest', hafter_cons⟩ :
              after.2 = [] ∨ ∃ b' rest', after.2 = b' :: rest' := by
            cases after.2 with
            | nil => exact Or.inl rfl
            | cons b' rest' => exact Or.inr ⟨b', rest', rfl⟩
          · dsimp only [after] at hafter_nil
            rw [hafter_nil] at hj
            simp only [List.length_cons] at hj
            cases fuel with
            | zero => simp [decomposeBlocksFuel] at hj
            | succ fuel' => simp [decomposeBlocksFuel] at hj
          · have hb'_p : isPaired b' = true := by
              have hhd := headPaired_span_not isPaired run.2; rw [hafter_cons] at hhd; exact hhd
            have hf_pos : 0 < fuel := by
              have hpos : 0 < after.2.length := by rw [hafter_cons]; simp
              omega
            obtain ⟨tail', blks', hdec⟩ :=
              decomposeBlocksFuel_head_eq isPaired fuel after.2 b' rest' hafter_cons hf_pos hb'_p
            dsimp only [after, run] at hdec
            simp only [hdec, List.getElem_cons_succ, List.getElem_cons_zero]
            have hrun2_eq : run.2 = b' :: rest' := heq_run2.symm.trans hafter_cons
            have hne : b' ≠ (b + 1) + run.1 :=
              fun heq ↦ hrun.2.2 b' rest' hrun2_eq ⟨heq, hb'_p⟩
            have hxs_split : b :: rest = List.range' b (run.1 + 1) ++ run.2 := by
              rw [List.range'_succ, List.cons_append, hrun.1]
            have hpair_split : (List.range' b (run.1 + 1) ++ b' :: rest').Pairwise (· < ·) := by
              rw [← hrun2_eq, ← hxs_split]; exact hclosed.1
            have hlast_mem : b + run.1 ∈ List.range' b (run.1 + 1) :=
              List.mem_range'.mpr ⟨run.1, Nat.lt_succ_self run.1, by simp⟩
            have hlt := (List.pairwise_append.mp hpair_split).2.2
              (b + run.1) hlast_mem b' (by simp)
            dsimp only [run] at hne hlt ⊢; omega
        · simp only [List.getElem_cons_succ] at htail ⊢
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
          exact ih_sep j hj htail

/-- Reconstructing `toList` from `decomposeCol a` always recovers `a`. -/
@[simp, grind =]
theorem toList_decomposeCol (a : List ℕ) : (decomposeCol a).toList = a := by
  rw [decomposeCol_def, SymplecticBlockDecomp.toList_def]
  dsimp only
  set isPaired : ℕ → Bool := fun x ↦ decide (Nat.paritySwap x ∈ a)
  have hspan := span_spec (fun x ↦ !isPaired x) a
  have hlen : (a.span fun x ↦ !isPaired x).2.length ≤ a.length := by
    have h1 := congrArg List.length hspan.1
    simp only [List.length_append] at h1
    omega
  have hdec := (decomposeBlocksFuel_toList_and_filter isPaired a.length
    (a.span fun x ↦ !isPaired x).2 hlen (headPaired_span_not isPaired a)).1
  rw [hdec, hspan.1]

/-- Validity predicate for a canonical paired-block decomposition `d : SymplecticBlockDecomp`
with maximal odd-even paired runs. -/
def SymplecticBlockDecomp.IsCanonical (d : SymplecticBlockDecomp) : Prop :=
  d.toList.Pairwise (· < ·) ∧
  (∀ x ∈ d.toList, 1 ≤ x) ∧
  (∀ x ∈ d.headWord, Nat.paritySwap x ∉ d.toList) ∧
  (∀ blk ∈ d.blocks,
    ¬ Even blk.start ∧ Even blk.len ∧ 2 ≤ blk.len ∧
    ∀ x ∈ blk.tail, Nat.paritySwap x ∉ d.toList) ∧
  (∀ j (hj : j + 1 < d.blocks.length),
    d.blocks[j].tail = [] → d.blocks[j].start + d.blocks[j].len < d.blocks[j + 1].start)

/-- Definitional characterization of `SymplecticBlockDecomp.IsCanonical`. -/
theorem SymplecticBlockDecomp.isCanonical_def (d : SymplecticBlockDecomp) :
    d.IsCanonical ↔
      d.toList.Pairwise (· < ·) ∧
      (∀ x ∈ d.toList, 1 ≤ x) ∧
      (∀ x ∈ d.headWord, Nat.paritySwap x ∉ d.toList) ∧
      (∀ blk ∈ d.blocks,
        ¬ Even blk.start ∧ Even blk.len ∧ 2 ≤ blk.len ∧
        ∀ x ∈ blk.tail, Nat.paritySwap x ∉ d.toList) ∧
      (∀ j (hj : j + 1 < d.blocks.length),
        d.blocks[j].tail = [] → d.blocks[j].start + d.blocks[j].len < d.blocks[j + 1].start) :=
  Iff.rfl

/-- For any strictly increasing positive column `a`, `decomposeCol a` satisfies `IsCanonical`. -/
theorem isCanonical_decomposeCol {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) : (decomposeCol a).IsCanonical := by
  rw [SymplecticBlockDecomp.isCanonical_def, toList_decomposeCol, decomposeCol_def]
  dsimp only
  set isPaired : ℕ → Bool := fun x ↦ decide (Nat.paritySwap x ∈ a)
  set init := a.span fun x ↦ !isPaired x
  have hspan := span_spec (fun x ↦ !isPaired x) a
  have hsub_init : init.2.Sublist a := hspan.1 ▸ List.sublist_append_right init.1 init.2
  have hhead_not : ∀ x ∈ init.1, Nat.paritySwap x ∉ a :=
    fun x hx ↦ by simpa [isPaired] using hspan.2.1 x hx
  have hclosed_init : PairedClosed isPaired init.2 := by
    refine ⟨ha.sublist hsub_init, fun x hx ↦ hpos x (hsub_init.subset hx), fun x hx hxp ↦ ?_⟩
    have hs_mem : Nat.paritySwap x ∈ a := by simpa [isPaired] using hxp
    refine ⟨?_, by simpa [isPaired, paritySwap_involutive_nat] using hsub_init.subset hx⟩
    have hs_mem' := hs_mem
    rw [← hspan.1, List.mem_append] at hs_mem'
    rcases hs_mem' with h1 | h2
    · exact absurd (by simpa [paritySwap_involutive_nat] using hsub_init.subset hx)
        (hhead_not (Nat.paritySwap x) h1)
    · exact h2
  have hprops := decomposeBlocksFuel_props isPaired a.length init.2 hsub_init.length_le
    (headPaired_span_not isPaired a) hclosed_init
  refine ⟨ha, hpos, hhead_not, ?_, hprops.2⟩
  intro blk hblk
  rcases hprops.1 blk hblk with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, fun x hx ↦ by simpa [isPaired] using h4 x hx⟩

/-- The paired blocks of `decomposeCol a` flatten directly to `pairedSet a`. -/
theorem pairedSet_eq_blocks_flatten (a : List ℕ) :
    pairedSet a =
      ((decomposeCol a).blocks.map fun blk ↦ List.range' blk.start blk.len).flatten := by
  rw [decomposeCol_def]
  dsimp only
  set isPaired : ℕ → Bool := fun x ↦ decide (Nat.paritySwap x ∈ a)
  set init := a.span fun x ↦ !isPaired x
  have hspan := span_spec (fun x ↦ !isPaired x) a
  have hfilt1 : init.1.filter isPaired = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx; simpa using hspan.2.1 x hx
  have hpaired : pairedSet a = init.2.filter isPaired := by
    rw [pairedSet_def]
    have hsplit : a.filter isPaired = init.1.filter isPaired ++ init.2.filter isPaired := by
      rw [← List.filter_append, hspan.1]
    rw [hsplit, hfilt1, List.nil_append]
  have hlen : init.2.length ≤ a.length :=
    (hspan.1 ▸ List.sublist_append_right init.1 init.2).length_le
  rw [hpaired]
  exact (decomposeBlocksFuel_toList_and_filter isPaired a.length init.2 hlen
    (headPaired_span_not isPaired a)).2.symm

/-- Total length of paired blocks in `decomposeCol a` equals `(pairedSet a).length`. -/
theorem blockLenSum_decomposeCol (a : List ℕ) :
    (decomposeCol a).blockLenSum = (pairedSet a).length := by
  rw [pairedSet_eq_blocks_flatten, List.length_flatten, SymplecticBlockDecomp.blockLenSum_def,
    List.map_map]
  congr 1
  refine List.map_congr_left fun blk _ ↦ ?_
  simp [List.length_range']

/-- For strictly increasing positive `a`, `(decomposeCol a).blockLenSum` is even. -/
theorem even_blockLenSum_decomposeCol {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) : Even (decomposeCol a).blockLenSum := by
  have hc := isCanonical_decomposeCol ha hpos
  rw [SymplecticBlockDecomp.blockLenSum_def]
  have hsum : ∀ blks : List PairedBlock,
      (∀ blk ∈ blks, Even blk.len) → Even (blks.map PairedBlock.len).sum := by
    intro blks hblks
    induction blks with
    | nil => exact Even.zero
    | cons blk bs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hblks blk (by simp)).add (ih fun b hb ↦ hblks b (by simp [hb]))
  exact hsum _ fun blk hblk ↦ (hc.2.2.2.1 blk hblk).2.1

/-- For strictly increasing positive `a`, `(pairedSet a).length` is even. -/
theorem even_length_pairedSet {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    Even (pairedSet a).length := by
  rw [← blockLenSum_decomposeCol]
  exact even_blockLenSum_decomposeCol ha hpos

/-- Total paired-block length is bounded above by `a.length`. -/
theorem blockLenSum_decomposeCol_le (a : List ℕ) :
    (decomposeCol a).blockLenSum ≤ a.length := by
  rw [blockLenSum_decomposeCol]
  exact (pairedSet_sublist a).length_le

/-- The leading unpaired word `headWord` of any canonical decomposition satisfies
`NoOddEvenPair`. -/
theorem noOddEvenPair_headWord_of_isCanonical {d : SymplecticBlockDecomp} (hd : d.IsCanonical) :
    NoOddEvenPair d.headWord := by
  intro x hx hswap
  exact hd.2.2.1 x hx
    (by rw [SymplecticBlockDecomp.toList_def, List.mem_append]; exact Or.inl hswap)

/-- Every trailing unpaired word `blk.tail` of any canonical decomposition satisfies
`NoOddEvenPair`. -/
theorem noOddEvenPair_tail_of_isCanonical {d : SymplecticBlockDecomp} (hd : d.IsCanonical)
    {blk : PairedBlock} (hblk : blk ∈ d.blocks) : NoOddEvenPair blk.tail := by
  intro x hx hswap
  have hswap_mem : Nat.paritySwap x ∈ d.toList := by
    rw [SymplecticBlockDecomp.toList_def, List.mem_append, List.mem_flatten]
    exact Or.inr ⟨blk.toList, List.mem_map.mpr ⟨blk, hblk, rfl⟩,
      by rw [PairedBlock.toList_def, List.mem_append]; exact Or.inr hswap⟩
  exact (hd.2.2.2.1 blk hblk).2.2.2 x hx hswap_mem

/-- Both `headWord` and every `blk.tail` of `decomposeCol a` satisfy `NoOddEvenPair` when `a` is
strictly increasing and positive. -/
theorem noOddEvenPair_words_decomposeCol {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    NoOddEvenPair (decomposeCol a).headWord ∧
      ∀ blk ∈ (decomposeCol a).blocks, NoOddEvenPair blk.tail :=
  have hc := isCanonical_decomposeCol ha hpos
  ⟨noOddEvenPair_headWord_of_isCanonical hc, fun _ hblk ↦ noOddEvenPair_tail_of_isCanonical hc hblk⟩

end Papers.arxiv_2606_24840
