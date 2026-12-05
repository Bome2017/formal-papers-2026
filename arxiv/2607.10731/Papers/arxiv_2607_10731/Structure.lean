module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Baghel, "On the upper bound of
   the generalization of $\mathsf{FFD}$ to solve $q$BP for some special cases",
   arXiv:2607.10731, https://arxiv.org/abs/2607.10731. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10731.Defs

import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Structural Properties of $\mathsf{FFDq}$, Example 3.1, and Proposition 3.1

Formalizes the structural results of Section 4 of `arXiv:2607.10731`:

- **Last-bin opener blocking invariant** (`lastBin_head_blocks_all_real`,
  `lastBin_head_blocks_dropLast_real`): for any nonempty stream of nonnegative items, the first
  item $u$ of the last bin of $\mathsf{FFDq}$ permanently blocks every earlier bin (and belongs
  to the last bin itself).
- **Strict copy-growth theorem** (`ffdqBins_lt_succ`): every copy of a nonempty instance $D$
  opens at least one new bin in $\mathsf{FFDq}$.
- **Proposition 3.1** (`prop: same ffdq packing`, `main.tex:339-348`):
  $\mathsf{FFDq}(D'_q) = \mathsf{FFDq}(D_q)$ (`proposition_3_1_same_ffdq_packing`) and
  $\mathsf{OPT}(D'_q) \le \mathsf{OPT}(D_q)$ (`optBins_subinstance_le`).
- **Regularity of $x$** (`main.tex:315`): $x$ is placed regularly as the opener of the last bin
  in the $q$-th copy (`lastBinFirstItem_isRegularPlacement`).
- **Example 3.1** (`main.tex:325-327`): exact $\mathsf{FFDq}$ packings for $D = \{30, 20, 15\}$,
  $S = 50$ when $q = 1$ (`{30, 20}, {15}`) and $q = 2$ (`{30, 20}, {15, 30}, {20, 15}`), plus
  agreement with `Cslib.Algorithms.Lean.BinPacking.firstFit` at $q = 1$.
- **Standing-hypothesis non-vacuity** (`standing_hypotheses_nonvacuous`).
-/

public section

namespace Papers.arxiv_2607_10731

open scoped List

/-! ## Last-bin opener blocking invariant -/

private theorem mem_ffdqInsert_of_same_length {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    [LinearOrder R] [DecidableLE R] {S : R} {size : ι → R} {a : ι} :
    ∀ {bins : List (List ι)} {c : List ι},
      (ffdqInsert S size a bins).length = bins.length →
      c ∈ ffdqInsert S size a bins →
      c ∈ bins ∨ ∃ b ∈ bins, (b.map size).sum + size a ≤ S ∧ a ∉ b ∧ c = b ++ [a]
  | [], _, hlen, _ => by simp [ffdqInsert] at hlen
  | b :: bs, c, hlen, hc => by
    simp only [ffdqInsert] at hlen hc
    split_ifs at hlen hc with hcond
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr ⟨b, List.mem_cons_self, hcond.1, hcond.2, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ hc)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl List.mem_cons_self
      · have hlen' : (ffdqInsert S size a bs).length = bs.length := by simpa using hlen
        rcases mem_ffdqInsert_of_same_length hlen' hc with h | ⟨b', hb', h1, h2, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', h1, h2, rfl⟩

private theorem sum_map_append_le_of_nonneg {ι R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {size : ι → R} (hpos : ∀ i, 0 ≤ size i)
    (b ext : List ι) : (b.map size).sum ≤ ((b ++ ext).map size).sum := by
  rw [List.map_append, List.sum_append]
  have hext : 0 ≤ (ext.map size).sum := by
    induction ext with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hpos a) ih
  exact le_add_of_nonneg_right hext

private theorem head_getLast_ffdqInsert_same_length {ι R : Type*} [DecidableEq ι]
    [AddCommMonoid R] [LinearOrder R] [DecidableLE R] {S : R} {size : ι → R} {a : ι}
    {bins : List (List ι)} (hne : bins ≠ []) (hnd : ∀ b ∈ bins, b ≠ [])
    (hlen : (ffdqInsert S size a bins).length = bins.length) :
    have hne' : ffdqInsert S size a bins ≠ [] := by
      intro h; rw [h, List.length_nil] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
    ((ffdqInsert S size a bins).getLast hne').head
        (ne_nil_of_mem_ffdqInsert hnd _ (List.getLast_mem hne')) =
      (bins.getLast hne).head (hnd _ (List.getLast_mem hne)) := by
  induction bins with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    cases bs with
    | nil =>
      by_cases hcond : (b.map size).sum + size a ≤ S ∧ a ∉ b
      · have hins : ffdqInsert S size a [b] = [b ++ [a]] := ffdqInsert_cons_of_fits hcond
        simp only [hins, List.getLast_singleton]
        have hbne : b ≠ [] := hnd b List.mem_cons_self
        cases b with
        | nil => exact absurd rfl hbne
        | cons x xs => rfl
      · have hins : ffdqInsert S size a [b] = [b, [a]] := by
          rw [ffdqInsert_cons_of_not_fits hcond, ffdqInsert_nil]
        rw [hins] at hlen
        simp at hlen
    | cons b₂ bs₂ =>
      by_cases hcond : (b.map size).sum + size a ≤ S ∧ a ∉ b
      · have hins : ffdqInsert S size a (b :: b₂ :: bs₂) = (b ++ [a]) :: b₂ :: bs₂ :=
          ffdqInsert_cons_of_fits hcond
        simp only [hins, List.getLast_cons (List.cons_ne_nil b₂ bs₂)]
      · have hins : ffdqInsert S size a (b :: b₂ :: bs₂) =
            b :: ffdqInsert S size a (b₂ :: bs₂) :=
          ffdqInsert_cons_of_not_fits hcond
        have hlen' : (ffdqInsert S size a (b₂ :: bs₂)).length = (b₂ :: bs₂).length := by
          rw [hins] at hlen
          simpa using hlen
        have hne_tail : ffdqInsert S size a (b₂ :: bs₂) ≠ [] := by
          intro h; rw [h] at hlen'; simp at hlen'
        have htail_eq := ih (List.cons_ne_nil b₂ bs₂)
          (fun c hc ↦ hnd c (List.mem_cons_of_mem _ hc)) hlen'
        simp only [hins, List.getLast_cons hne_tail, List.getLast_cons (List.cons_ne_nil b₂ bs₂)]
        exact htail_eq

/-- Every bin in a nonempty `ffdqPackFrom` state is blocked by the head of its last bin,
provided this invariant holds initially on `acc` and sizes are nonnegative. -/
theorem lastBin_head_blocks_ffdqPackFrom {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    [LinearOrder R] [DecidableLE R] [IsOrderedAddMonoid R]
    {S : R} {size : ι → R} (hpos : ∀ i, 0 ≤ size i)
    {acc : List (List ι)} (hnd : ∀ b ∈ acc, b ≠ [])
    (hinv : ∀ (hne : acc ≠ []),
      let u := (acc.getLast hne).head (hnd _ (List.getLast_mem hne))
      ∀ b ∈ acc, S < (b.map size).sum + size u ∨ u ∈ b)
    (s : List ι) (hne : ffdqPackFrom S size acc s ≠ []) :
    let u := ((ffdqPackFrom S size acc s).getLast hne).head
      (ne_nil_of_mem_ffdqPackFrom hnd _ (List.getLast_mem hne))
    ∀ b ∈ ffdqPackFrom S size acc s, S < (b.map size).sum + size u ∨ u ∈ b := by
  induction s generalizing acc with
  | nil =>
    exact hinv hne
  | cons a s ih =>
    apply ih (acc := ffdqInsert S size a acc) (ne_nil_of_mem_ffdqInsert hnd)
    intro hne1
    by_cases hopens : (ffdqInsert S size a acc).length = acc.length + 1
    · have hblock := (ffdqInsert_length_eq_succ_iff S size a acc).mp hopens
      have heq := ffdqInsert_of_opens hblock
      have hhead : ((ffdqInsert S size a acc).getLast hne1).head
          (ne_nil_of_mem_ffdqInsert hnd _ (List.getLast_mem hne1)) = a := by
        simp [heq]
      dsimp only
      intro b hb
      rw [hhead]
      rw [heq] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hblock b hb
      · rw [List.mem_singleton.mp hb]
        exact Or.inr List.mem_cons_self
    · have hlen_eq : (ffdqInsert S size a acc).length = acc.length := by
        have h1 := length_ffdqInsert_le S size a acc
        have h2 := length_ffdqInsert_le_succ S size a acc
        omega
      have hacc_ne : acc ≠ [] := by
        intro hnil
        rw [hnil, ffdqInsert_nil] at hlen_eq
        simp at hlen_eq
      have hhead := head_getLast_ffdqInsert_same_length hacc_ne hnd hlen_eq
      dsimp only
      intro b hb
      rw [hhead]
      set u := (acc.getLast hacc_ne).head (hnd _ (List.getLast_mem hacc_ne))
      rcases mem_ffdqInsert_of_same_length hlen_eq hb with hb0 | ⟨b₀, hb₀, _, _, rfl⟩
      · exact hinv hacc_ne b hb0
      · rcases hinv hacc_ne b₀ hb₀ with hgt | hmem
        · left
          have hle := sum_map_append_le_of_nonneg hpos b₀ [a]
          exact lt_of_lt_of_le hgt (add_le_add_left hle (size u))
        · exact Or.inr (List.mem_append_left [a] hmem)

/-- Every bin in `ffdqPackStream` is blocked by the head of its last bin. -/
theorem lastBin_head_blocks_ffdqPackStream {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    [LinearOrder R] [DecidableLE R] [IsOrderedAddMonoid R]
    {S : R} {size : ι → R} (hpos : ∀ i, 0 ≤ size i)
    {s : List ι} (hne : ffdqPackStream S size s ≠ []) :
    let bins := ffdqPackStream S size s
    let u := (bins.getLast hne).head (ne_nil_of_mem_ffdqPackStream (List.getLast_mem hne))
    ∀ b ∈ bins, S < (b.map size).sum + size u ∨ u ∈ b :=
  lastBin_head_blocks_ffdqPackFrom hpos (by simp) (fun h ↦ absurd rfl h) s hne

/-- In `ffdqPackRealStream`, every bin is blocked by the head `u` of the last bin
(either `S < load + size u` or `u ∈ b`). -/
theorem lastBin_head_blocks_all_real {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    (hpos : ∀ i, 0 ≤ size i) {stream : List (Fin n)} (hne : stream ≠ []) :
    let bins := ffdqPackRealStream S size stream
    let hne' : bins ≠ [] := ffdqPackRealStream_ne_nil hne
    let u := (bins.getLast hne').head (ne_nil_of_mem_ffdqPackRealStream (List.getLast_mem hne'))
    ∀ b ∈ bins, S < (b.map size).sum + size u ∨ u ∈ b := by
  have h := @lastBin_head_blocks_ffdqPackStream (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) _
    S size hpos stream (by
      rw [← ffdqPackRealStream_eq_stream]
      exact ffdqPackRealStream_ne_nil hne)
  simpa only [← ffdqPackRealStream_eq_stream] using h

/-- Every strictly earlier bin in `ffdqPackRealStream` blocks the first item `u` of the last bin. -/
theorem lastBin_head_blocks_dropLast_real {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    (hpos : ∀ i, 0 ≤ size i) {stream : List (Fin n)} (hne : stream ≠ []) :
    let bins := ffdqPackRealStream S size stream
    let hne' : bins ≠ [] := ffdqPackRealStream_ne_nil hne
    let u := (bins.getLast hne').head (ne_nil_of_mem_ffdqPackRealStream (List.getLast_mem hne'))
    ∀ b ∈ bins.dropLast, S < (b.map size).sum + size u ∨ u ∈ b := by
  intro bins hne' u b hb
  exact lastBin_head_blocks_all_real hpos hne b (List.dropLast_subset bins hb)

/-! ## Copy-growth theorem and Proposition 3.1 -/

private theorem length_lt_ffdqPackFrom_of_blocked {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    [LinearOrder R] [DecidableLE R] [IsOrderedAddMonoid R]
    {S : R} {size : ι → R} (hpos : ∀ i, 0 ≤ size i)
    {acc : List (List ι)} {u : ι} (hblock : ∀ b ∈ acc, S < (b.map size).sum + size u ∨ u ∈ b)
    {s : List ι} (hu : u ∈ s) :
    acc.length < (ffdqPackFrom S size acc s).length := by
  induction s generalizing acc with
  | nil => simp at hu
  | cons a s ih =>
    simp only [ffdqPackFrom_cons]
    by_cases hgt : acc.length < (ffdqInsert S size a acc).length
    · exact lt_of_lt_of_le hgt (length_le_ffdqPackFrom S size _ s)
    · have hlen_eq : (ffdqInsert S size a acc).length = acc.length := by
        have h1 := length_ffdqInsert_le S size a acc
        omega
      rcases List.mem_cons.mp hu with rfl | hu'
      · exfalso
        have hopens := (ffdqInsert_length_eq_succ_iff S size u acc).mpr hblock
        omega
      · have hblock' : ∀ b ∈ ffdqInsert S size a acc, S < (b.map size).sum + size u ∨ u ∈ b := by
          intro b hb
          rcases mem_ffdqInsert_of_same_length hlen_eq hb with hb0 | ⟨b₀, hb₀, _, _, rfl⟩
          · exact hblock b hb0
          · rcases hblock b₀ hb₀ with hlt | hmem
            · left
              exact lt_of_lt_of_le hlt
                (add_le_add_left (sum_map_append_le_of_nonneg hpos b₀ [a]) (size u))
            · exact Or.inr (List.mem_append_left [a] hmem)
        rw [← hlen_eq]
        exact ih hblock' hu'

/-- **Copy-growth theorem**: for any nonempty instance `inst` and any `q ≥ 0`, packing the
`(q + 1)`-th copy strictly increases the number of bins used by $\mathsf{FFDq}$. -/
theorem ffdqBins_lt_succ (inst : QBPInstance) (q : ℕ) (hD : 0 < inst.numItems) :
    ffdqBins inst q < ffdqBins inst (q + 1) := by
  rw [ffdqBins_eq_length, ffdqBins_eq_length, ffdqPack_eq_realStream, ffdqPack_eq_realStream,
    ffdqPackRealStream_eq_stream, ffdqPackRealStream_eq_stream]
  simp only [ffdqPackStream_eq, qCopies_succ, ffdqPackFrom_append]
  cases q with
  | zero =>
    simp only [qCopies_zero, ffdqPackFrom_nil, List.length_nil]
    have hne : (List.finRange inst.numItems) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have hne' := ffdqPackRealStream_ne_nil (S := inst.cap) (size := inst.size) hne
    rw [ffdqPackRealStream_eq_stream] at hne'
    exact List.length_pos_iff.mpr hne'
  | succ q' =>
    have hne_prev : qCopies inst.numItems (q' + 1) ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [length_qCopies, List.length_nil] at this
      have hpos : 0 < (q' + 1) * inst.numItems := Nat.mul_pos (Nat.succ_pos q') hD
      omega
    have hne_pack : @ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size (qCopies inst.numItems (q' + 1)) ≠ [] := by
      rw [← ffdqPackRealStream_eq_stream]
      exact ffdqPackRealStream_ne_nil hne_prev
    have hblock := @lastBin_head_blocks_ffdqPackStream (Fin inst.numItems) ℝ _ _ _
      (Classical.decRel (· ≤ ·)) _ inst.cap inst.size (fun i ↦ le_of_lt (inst.size_pos i))
      (qCopies inst.numItems (q' + 1)) hne_pack
    set u := ((@ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size (qCopies inst.numItems (q' + 1))).getLast hne_pack).head _
    exact @length_lt_ffdqPackFrom_of_blocked (Fin inst.numItems) ℝ _ _ _
      (Classical.decRel (· ≤ ·)) _ inst.cap inst.size (fun i ↦ le_of_lt (inst.size_pos i))
      _ u hblock (List.finRange inst.numItems) (List.mem_finRange u)

private theorem head_getLast_ffdqPackFrom_same_length {ι R : Type*} [DecidableEq ι]
    [AddCommMonoid R] [LinearOrder R] [DecidableLE R] {S : R} {size : ι → R}
    (t : List ι) (bs : List (List ι)) (hne : bs ≠ []) (hnd_bs : ∀ c ∈ bs, c ≠ [])
    (hlen : (ffdqPackFrom S size bs t).length = bs.length) :
    have hne_end : ffdqPackFrom S size bs t ≠ [] := by
      intro h; rw [h, List.length_nil] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
    ((ffdqPackFrom S size bs t).getLast hne_end).head
        (ne_nil_of_mem_ffdqPackFrom hnd_bs _ (List.getLast_mem hne_end)) =
      (bs.getLast hne).head (hnd_bs _ (List.getLast_mem hne)) := by
  induction t generalizing bs with
  | nil => rfl
  | cons x tx iht =>
    simp only [ffdqPackFrom_cons] at hlen ⊢
    have hstep_len : (ffdqInsert S size x bs).length = bs.length := by
      have h1 := length_ffdqInsert_le S size x bs
      have h2 := length_le_ffdqPackFrom S size (ffdqInsert S size x bs) tx
      omega
    have hne_x : ffdqInsert S size x bs ≠ [] := by
      intro h; rw [h] at hstep_len
      exact hne (List.eq_nil_of_length_eq_zero hstep_len.symm)
    have h1 := iht (ffdqInsert S size x bs) hne_x (ne_nil_of_mem_ffdqInsert hnd_bs) (by omega)
    have h2 := head_getLast_ffdqInsert_same_length hne hnd_bs hstep_len
    exact h1.trans h2

private theorem exists_opener_eq_lastBin_head {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    [LinearOrder R] [DecidableLE R] {S : R} {size : ι → R}
    {acc : List (List ι)} (hnd : ∀ b ∈ acc, b ≠ []) {s : List ι}
    (hlt : acc.length < (ffdqPackFrom S size acc s).length) :
    ∃ pre post : List ι, ∃ a : ι,
      s = pre ++ a :: post ∧
      (ffdqPackFrom S size acc (pre ++ [a])).length = (ffdqPackFrom S size acc s).length ∧
      (ffdqPackFrom S size acc pre).length + 1 = (ffdqPackFrom S size acc (pre ++ [a])).length ∧
      a = ((ffdqPackFrom S size acc s).getLast (by
            intro h; rw [h, List.length_nil] at hlt; exact Nat.not_lt_zero _ hlt)).head
          (ne_nil_of_mem_ffdqPackFrom hnd _ (List.getLast_mem _)) := by
  induction s generalizing acc with
  | nil => simp at hlt
  | cons b s ih =>
    simp only [ffdqPackFrom_cons] at hlt ⊢
    by_cases hmore : (ffdqInsert S size b acc).length <
        (ffdqPackFrom S size (ffdqInsert S size b acc) s).length
    · obtain ⟨pre, post, a, hs, hlen_end, hlen_open, ha⟩ :=
        ih (ne_nil_of_mem_ffdqInsert hnd) hmore
      refine ⟨b :: pre, post, a, by simp [hs], ?_, ?_, ha⟩
      · simpa [ffdqPackFrom_cons] using hlen_end
      · simpa [ffdqPackFrom_cons] using hlen_open
    · have hlen_tail : (ffdqPackFrom S size (ffdqInsert S size b acc) s).length =
          (ffdqInsert S size b acc).length := by
        have hle := length_le_ffdqPackFrom S size (ffdqInsert S size b acc) s
        omega
      have hopens : (ffdqInsert S size b acc).length = acc.length + 1 := by
        have hle := length_ffdqInsert_le_succ S size b acc
        omega
      refine ⟨[], s, b, rfl, ?_, ?_, ?_⟩
      · simpa [ffdqPackFrom_cons] using hlen_tail.symm
      · simpa [ffdqPackFrom_cons] using hopens.symm
      · have hblock := (ffdqInsert_length_eq_succ_iff S size b acc).mp hopens
        have hins_eq := ffdqInsert_of_opens hblock
        have hne1 : ffdqInsert S size b acc ≠ [] := by rw [hins_eq]; simp
        have hfinal := head_getLast_ffdqPackFrom_same_length s (ffdqInsert S size b acc) hne1
          (ne_nil_of_mem_ffdqInsert hnd) hlen_tail
        rw [hfinal]
        simp [hins_eq]

/-- Helper decomposing the final copy of `ffdqPack inst q` at `lastBinFirstItem`. -/
private theorem final_copy_opener_spec (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    let accPrev := @ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size (qCopies inst.numItems (q - 1))
    let a := lastBinFirstItem inst q hD hq
    let pre := (List.finRange inst.numItems).take a.val
    (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size accPrev (pre ++ [a])).length = ffdqBins inst q ∧
    (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size accPrev pre).length + 1 =
      (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size accPrev (pre ++ [a])).length := by
  have hlt : ffdqBins inst (q - 1) < ffdqBins inst q := by
    have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel hq
    simpa [hqeq] using ffdqBins_lt_succ inst (q - 1) hD
  have hqeq : qCopies inst.numItems q =
      qCopies inst.numItems (q - 1) ++ List.finRange inst.numItems := by
    have h1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
    conv_lhs => rw [← h1]
    exact qCopies_succ inst.numItems (q - 1)
  have hpack_eq : ffdqPack inst q =
      @ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·)) inst.cap inst.size
        (@ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
          inst.cap inst.size (qCopies inst.numItems (q - 1)))
        (List.finRange inst.numItems) := by
    rw [ffdqPack_eq_realStream, ffdqPackRealStream_eq_stream]
    simp only [ffdqPackStream_eq, hqeq, ffdqPackFrom_append]
  have hnd_acc : ∀ b ∈ @ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size (qCopies inst.numItems (q - 1)), b ≠ [] :=
    fun b hb ↦ @ne_nil_of_mem_ffdqPackStream (Fin inst.numItems) ℝ _ _ _
      (Classical.decRel (· ≤ ·)) inst.cap inst.size _ b hb
  have hlt' : (@ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size (qCopies inst.numItems (q - 1))).length <
      (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·)) inst.cap inst.size
        (@ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
          inst.cap inst.size (qCopies inst.numItems (q - 1)))
        (List.finRange inst.numItems)).length := by
    rw [ffdqBins_eq_length, ffdqBins_eq_length, ffdqPack_eq_realStream,
      ffdqPackRealStream_eq_stream] at hlt
    simpa [hpack_eq] using hlt
  obtain ⟨pre, post, a, hsplit, hlen_end, hlen_open, ha⟩ :=
    @exists_opener_eq_lastBin_head (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size _ hnd_acc (List.finRange inst.numItems) hlt'
  have ha_eq : a = lastBinFirstItem inst q hD hq := by
    rw [lastBinFirstItem_eq_head]
    have hhead_eq : ∀ {l₁ l₂ : List (List (Fin inst.numItems))} (heq : l₁ = l₂)
        (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
        (hn₁ : l₁.getLast h₁ ≠ []) (hn₂ : l₂.getLast h₂ ≠ []),
        (l₁.getLast h₁).head hn₁ = (l₂.getLast h₂).head hn₂ := by
      rintro _ _ rfl _ _ _ _
      rfl
    exact ha.trans (hhead_eq hpack_eq.symm _ _ _ _)
  have hpre_eq : pre = (List.finRange inst.numItems).take a.val := by
    have hidx : pre.length = a.val := by
      have hlen_lt : pre.length < (List.finRange inst.numItems).length := by
        rw [hsplit, List.length_append, List.length_cons]; omega
      have hget : (List.finRange inst.numItems)[pre.length]'hlen_lt = a := by simp [hsplit]
      rw [List.getElem_finRange] at hget
      exact congrArg Fin.val hget
    rw [← hidx, hsplit, List.take_left]
  dsimp only
  rw [← ha_eq, ← hpre_eq, ffdqBins_eq_length, hpack_eq]
  exact ⟨hlen_end, hlen_open⟩

/-- **Proposition 3.1** (`prop: same ffdq packing`, `main.tex:339-348`):
truncating the $q$-th copy of $D_q$ right after the first item $x$ of the last bin yields the
exact same number of $\mathsf{FFDq}$ bins: $\mathsf{FFDq}(D'_q) = \mathsf{FFDq}(D_q)$. -/
theorem proposition_3_1_same_ffdq_packing (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    ffdqBinsSub inst q hD hq = ffdqBins inst q := by
  have hspec := (final_copy_opener_spec inst q hD hq).1
  rw [ffdqBinsSub_eq_length, ffdqPackSub_eq_realStream, subinstanceStream_eq_append,
    ffdqPackRealStream_eq_stream]
  have htake : (List.finRange inst.numItems).take ((lastBinFirstItem inst q hD hq).val + 1) =
      (List.finRange inst.numItems).take (lastBinFirstItem inst q hD hq).val ++
        [lastBinFirstItem inst q hD hq] := by
    have hlt : (lastBinFirstItem inst q hD hq).val < (List.finRange inst.numItems).length := by
      simp
    rw [List.take_succ_eq_append_getElem hlt]
    simp
  rw [htake]
  simpa [ffdqPackStream_eq, ffdqPackFrom_append] using hspec

/-- Right-hand monotonicity inequality of Theorem 3.1 (`main.tex:354`):
$\mathsf{OPT}(D'_q) \le \mathsf{OPT}(D_q)$. -/
theorem optBins_subinstance_le (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    optBins inst.cap inst.size (subinstanceStream inst q hD hq) ≤
      optBins inst.cap inst.size (qCopies inst.numItems q) := by
  apply optBins_mono_sublist (fun i ↦ le_of_lt (inst.size_pos i)) _ (fun i _ ↦ inst.size_le i)
  have hqeq : qCopies inst.numItems q =
      qCopies inst.numItems (q - 1) ++ List.finRange inst.numItems := by
    have h1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
    conv_lhs => rw [← h1]
    exact qCopies_succ inst.numItems (q - 1)
  rw [hqeq, subinstanceStream_eq_append]
  exact List.Sublist.append_left (List.take_sublist _ _) _

/-- The last bin of `ffdqPackSub` is the singleton `[lastBinFirstItem inst q hD hq]`, because
`lastBinFirstItem` is the very last item of `subinstanceStream` and opens a new bin. -/
theorem ffdqPackSub_getLast_eq_singleton (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q)
    (hne : ffdqPackSub inst q hD hq ≠ []) :
    (ffdqPackSub inst q hD hq).getLast hne = [lastBinFirstItem inst q hD hq] := by
  have hopen := (final_copy_opener_spec inst q hD hq).2
  set a := lastBinFirstItem inst q hD hq
  set accPrev := @ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
    inst.cap inst.size (qCopies inst.numItems (q - 1))
  set pre := (List.finRange inst.numItems).take a.val
  set before := @ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
    inst.cap inst.size accPrev pre
  have htake : (List.finRange inst.numItems).take (a.val + 1) = pre ++ [a] := by
    have hlt : a.val < (List.finRange inst.numItems).length := by simp
    rw [List.take_succ_eq_append_getElem hlt]
    simp [pre]
  have hpack_sub : ffdqPackSub inst q hD hq =
      @ffdqInsert (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size a before := by
    rw [ffdqPackSub_eq_realStream, subinstanceStream_eq_append, ffdqPackRealStream_eq_stream]
    change @ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size (qCopies inst.numItems (q - 1) ++
        (List.finRange inst.numItems).take (a.val + 1)) = _
    rw [htake]
    simp [ffdqPackStream_eq, ffdqPackFrom_append, before, accPrev]
  have hins_len : (@ffdqInsert (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size a before).length = before.length + 1 := by
    have hopen' : before.length + 1 =
        (@ffdqInsert (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
          inst.cap inst.size a before).length := by
      simpa [ffdqPackFrom_append, ffdqPackFrom_cons, ffdqPackFrom_nil, before, accPrev, pre]
        using hopen
    exact hopen'.symm
  have hblk := (@ffdqInsert_length_eq_succ_iff (Fin inst.numItems) ℝ _ _ _
    (Classical.decRel (· ≤ ·)) inst.cap inst.size a before).mp hins_len
  have heq : ffdqPackSub inst q hD hq = before ++ [[a]] :=
    hpack_sub.trans (@ffdqInsert_of_opens (Fin inst.numItems) ℝ _ _ _
      (Classical.decRel (· ≤ ·)) inst.cap inst.size a before hblk)
  simp [heq]

/-- **Definition 3.2 remark** (`main.tex:315`): the first item `x` of the last bin is inserted
by a regular placement (opening the last bin) during the $q$-th copy. -/
theorem lastBinFirstItem_isRegularPlacement (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    let accBefore := ffdqPackRealStream inst.cap inst.size
      (qCopies inst.numItems (q - 1) ++
        (List.finRange inst.numItems).take (lastBinFirstItem inst q hD hq).val)
    @IsRegularPlacement (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size (lastBinFirstItem inst q hD hq) accBefore := by
  have hopen := (final_copy_opener_spec inst q hD hq).2
  have hplace_eq : ∀ (x : Fin inst.numItems) (bs : List (List (Fin inst.numItems))),
      (@ffdqInsert (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size x bs).length = bs.length + 1 →
      @ffdqPlaceIdx (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size x bs = bs.length := by
    intro x bs hlen
    have hblk := (@ffdqInsert_length_eq_succ_iff (Fin inst.numItems) ℝ _ _ _
      (Classical.decRel (· ≤ ·)) inst.cap inst.size x bs).mp hlen
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have hnot : ¬((b.map inst.size).sum + inst.size x ≤ inst.cap ∧ x ∉ b) := by
        rintro ⟨h1, h2⟩
        rcases hblk b List.mem_cons_self with hgt | hmem
        · exact not_lt_of_ge h1 hgt
        · exact h2 hmem
      rw [@ffdqPlaceIdx_cons_of_not_fits (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size x b bs hnot]
      simp only [List.length_cons]
      have hopen' : (@ffdqInsert (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
          inst.cap inst.size x bs).length = bs.length + 1 :=
        (@ffdqInsert_length_eq_succ_iff (Fin inst.numItems) ℝ _ _ _
          (Classical.decRel (· ≤ ·)) inst.cap inst.size x bs).mpr
          fun b' hb' ↦ hblk b' (List.mem_cons_of_mem _ hb')
      rw [ih hopen' (fun b' hb' ↦ hblk b' (List.mem_cons_of_mem _ hb'))]
      omega
  rw [isRegularPlacement_iff]
  have hopen_acc : (@ffdqInsert (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size (lastBinFirstItem inst q hD hq)
      (ffdqPackRealStream inst.cap inst.size
        (qCopies inst.numItems (q - 1) ++
          (List.finRange inst.numItems).take (lastBinFirstItem inst q hD hq).val))).length =
      (ffdqPackRealStream inst.cap inst.size
        (qCopies inst.numItems (q - 1) ++
          (List.finRange inst.numItems).take (lastBinFirstItem inst q hD hq).val)).length + 1 := by
    rw [ffdqPackRealStream_eq_stream]
    simpa [ffdqPackStream_eq, ffdqPackFrom_append, ffdqPackFrom_cons, ffdqPackFrom_nil]
      using hopen.symm
  rw [hplace_eq (lastBinFirstItem inst q hD hq) _ hopen_acc]
  omega

/-! ## Example 3.1 (`main.tex:325-327`) and Standing-Hypothesis Non-Vacuity -/

/-- Natural-number sizes for Example 3.1: $D = \{30, 20, 15\}$. -/
@[expose] def example31SizesNat : Fin 3 → ℕ
  | ⟨0, _⟩ => 30
  | ⟨1, _⟩ => 20
  | ⟨2, _⟩ => 15

/-- **Example 3.1** (`main.tex:325-327`): the instance $D = \{30, 20, 15\}$ with bin capacity
$S = 50$. -/
def example31Inst : QBPInstance where
  cap := (50 : ℕ)
  cap_pos := by norm_num
  numItems := 3
  size i := (example31SizesNat i : ℝ)
  size_pos i := by
    fin_cases i <;> simp [example31SizesNat]
  size_le i := by
    fin_cases i <;> norm_num [example31SizesNat]
  antitone i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [example31SizesNat] <;> norm_num

/-- **Example 3.1 ($q = 1$)** (`main.tex:326`): $\mathsf{FFDq}(D_1)$ packs $\{30, 20, 15\}$ into
$\{30, 20\}, \{15\}$, coinciding with `Cslib.Algorithms.Lean.BinPacking.firstFit`. -/
theorem example_3_1_q1 :
    (ffdqPack example31Inst 1).map (List.map example31Inst.size) = [[30, 20], [15]] ∧
    (ffdqPackStream 50 example31SizesNat (qCopies 3 1)).map (List.map example31SizesNat) =
      Cslib.Algorithms.Lean.BinPacking.firstFit 50 ((List.finRange 3).map example31SizesNat) := by
  constructor
  · rw [ffdqPack_eq_realStream]
    change (ffdqPackRealStream (50 : ℕ) (fun i ↦ (example31SizesNat i : ℝ)) (qCopies 3 1)).map
      (List.map fun i ↦ (example31SizesNat i : ℝ)) = [[30, 20], [15]]
    rw [ffdqPackRealStream_natCast]
    have hnat : (ffdqPackStream 50 example31SizesNat (qCopies 3 1)).map
        (List.map example31SizesNat) = [[30, 20], [15]] := by decide
    have hcast : ∀ bs : List (List (Fin 3)),
        bs.map (List.map fun i ↦ (example31SizesNat i : ℝ)) =
          (bs.map (List.map example31SizesNat)).map (List.map Nat.cast) := by
      intro bs
      simp [List.map_map, Function.comp_def]
    rw [hcast, hnat]
    norm_num
  · rw [qCopies_one]
    exact ffdqPackStream_map_eq_cslib_firstFit 50 example31SizesNat (List.nodup_finRange 3)

/-- **Example 3.1 ($q = 2$)** (`main.tex:326`): $\mathsf{FFDq}(D_2)$ packs two copies of
$\{30, 20, 15\}$ with $S = 50$ into $\{30, 20\}, \{15, 30\}, \{20, 15\}$. -/
theorem example_3_1_q2 :
    (ffdqPack example31Inst 2).map (List.map example31Inst.size) =
      [[30, 20], [15, 30], [20, 15]] := by
  rw [ffdqPack_eq_realStream]
  change (ffdqPackRealStream (50 : ℕ) (fun i ↦ (example31SizesNat i : ℝ)) (qCopies 3 2)).map
    (List.map fun i ↦ (example31SizesNat i : ℝ)) = [[30, 20], [15, 30], [20, 15]]
  rw [ffdqPackRealStream_natCast]
  have hnat : (ffdqPackStream 50 example31SizesNat (qCopies 3 2)).map
      (List.map example31SizesNat) = [[30, 20], [15, 30], [20, 15]] := by decide
  have hcast : ∀ bs : List (List (Fin 3)),
      bs.map (List.map fun i ↦ (example31SizesNat i : ℝ)) =
        (bs.map (List.map example31SizesNat)).map (List.map Nat.cast) := by
    intro bs
    simp [List.map_map, Function.comp_def]
  rw [hcast, hnat]
  norm_num

/-- **Standing-hypothesis non-vacuity witness**: there exists a non-degenerate $q$BP instance
with integer capacity $S = 50$, strictly distinct positive integer sizes summing to $65 > S$,
$q = 2 \ge 1$, and exact optimal packing of $3$ bins (matching $\mathsf{FFDq}(D_2) = 3$). -/
theorem standing_hypotheses_nonvacuous :
    ∃ (inst : QBPInstance) (q : ℕ),
      0 < inst.numItems ∧
      2 ≤ q ∧
      Function.Injective inst.size ∧
      inst.cap < (Finset.univ.sum inst.size) ∧
      ffdqBins inst q = 3 ∧
      optBins inst.cap inst.size (qCopies inst.numItems q) = 3 := by
  refine ⟨example31Inst, 2, by decide, by omega, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [example31Inst, example31SizesNat]
  · change (50 : ℝ) < ∑ i : Fin 3, (example31SizesNat i : ℝ)
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv]
    simp [example31SizesNat]
    norm_num
  · have h2 := example_3_1_q2
    have hlen := congrArg List.length h2
    rw [ffdqBins_eq_length]
    simpa using hlen
  · apply le_antisymm
    · have hpack := isQBPPacking_ffdqPack example31Inst 2
      have hlen : (ffdqPack example31Inst 2).length = 3 := by
        have h2 := example_3_1_q2
        simpa using congrArg List.length h2
      rw [← hlen]
      exact optBins_le_of_isQBPPacking hpack
    · obtain ⟨opt, hopt_opt⟩ := exists_optimal_packing (S := example31Inst.cap)
        (size := example31Inst.size) (stream := qCopies 3 2) (fun i _ ↦ example31Inst.size_le i)
      obtain ⟨hopt, hlen⟩ := isOptimalQBPPacking_iff.mp hopt_opt
      have hvol := hopt.sum_le_mul_length
      have hsum : ((qCopies 3 2).map example31Inst.size).sum = 130 := by
        rw [qCopies_succ, qCopies_one]
        simp [example31Inst, example31SizesNat, List.finRange]
        norm_num
      rw [hsum, hlen] at hvol
      have hcap : example31Inst.cap = 50 := by simp [example31Inst]
      rw [hcap] at hvol
      have hgt : (2 : ℝ) < (optBins 50 example31Inst.size (qCopies 3 2) : ℝ) := by linarith
      have hgt' : 2 < optBins 50 example31Inst.size (qCopies 3 2) := by exact_mod_cast hgt
      change 3 ≤ optBins 50 example31Inst.size (qCopies 3 2)
      omega

end Papers.arxiv_2607_10731
