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

public import CslibFrontier.Algorithms.Lean.BinPacking.FirstFit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for $q$-Times Bin Packing ($q$BP) and $\mathsf{FFDq}$

Formalizes the definitions and notation of Sections 1, 3, and 4 of Dinesh Kumar Baghel,
"On the upper bound of the generalization of $\mathsf{FFD}$ to solve $q$BP for some special
cases" (`arXiv:2607.10731`), including:

- Input instances `QBPInstance` (`D`, bin capacity `S > 0`, non-increasing order `D^↓`),
- $q$-times bin packing validity `IsQBPPacking` (constraints C1 and C2) and optimal bin count
  `optBins` ($\mathsf{OPT}$), together with canonical bridges to
  `Cslib.Algorithms.Lean.BinPacking.IsPacking` and `Cslib.Algorithms.Lean.BinPacking.firstFit`,
- The $\mathsf{FFDq}$ packing algorithm (`ffdqInsert`, `ffdqPackStream`, `ffdqPack`, `ffdqBins`),
- Large items (`IsLargeItem`, Def. 3.1), regular vs. fallback placements (`IsRegularStep`,
  Def. 3.2), regular vs. transition bins (`IsRegularBin`, Def. 3.3), and the truncated
  subinstance $D'_q$ (`subinstanceStream`, Def. 3.4),
- Weighting functions `WeightingFunction`, $i$-th largest bin item size `ithLargestSize`
  ($d_B^i$), $L$-bins (`lBins`), Baker's functional $\overline{W}$ (`wBar`), the general
  weighting function $W^*$ (`generalWeightStar`), and the case-specific weighting functions
  for Cases `(A3)`, `(a)`, and `(b)`.
-/

public section

namespace Papers.arxiv_2607_10731

open scoped List

/-! ## Input instances and streams -/

/-- An input instance $D$ for the $q$-times bin packing problem ($q$BP): a bin capacity $S > 0$
and $n$ indexed items with sizes in $(0, S]$ ordered non-increasingly ($D^\downarrow$). -/
@[ext]
structure QBPInstance where
  /-- Bin capacity $S$. -/
  cap : ℝ
  /-- Bin capacity is positive. -/
  cap_pos : 0 < cap
  /-- Number of items in the base instance $D$. -/
  numItems : ℕ
  /-- Size $d_i$ of item $i \in D$. -/
  size : Fin numItems → ℝ
  /-- Every item has positive size. -/
  size_pos : ∀ i, 0 < size i
  /-- Every item fits in a bin of capacity $S$. -/
  size_le : ∀ i, size i ≤ cap
  /-- Items are indexed in non-increasing order of size ($D^\downarrow$). -/
  antitone : Antitone size

/-- The stream $D_q$ consisting of $q$ consecutive copies of $D^\downarrow$ (`0, 1, ..., n-1`). -/
@[expose] def qCopies (n q : ℕ) : List (Fin n) :=
  (List.replicate q (List.finRange n)).flatten

@[simp]
theorem qCopies_zero (n : ℕ) : qCopies n 0 = [] := by
  simp [qCopies]

theorem qCopies_succ (n q : ℕ) : qCopies n (q + 1) = qCopies n q ++ List.finRange n := by
  simp [qCopies, List.replicate_succ', List.flatten_append]

theorem qCopies_one (n : ℕ) : qCopies n 1 = List.finRange n := by
  simp [qCopies]

theorem length_qCopies (n q : ℕ) : (qCopies n q).length = q * n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [qCopies_succ, List.length_append, ih, List.length_finRange, Nat.succ_mul]

theorem count_qCopies {n : ℕ} (q : ℕ) (i : Fin n) : (qCopies n q).count i = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [qCopies_succ, List.count_append, ih, List.count_finRange]

theorem mem_qCopies_iff {n q : ℕ} {i : Fin n} : i ∈ qCopies n q ↔ 0 < q := by
  rw [← List.count_pos_iff, count_qCopies]

/-! ## Valid $q$BP packings and optimal bin count -/

/-- A valid packing of an item stream `stream` into bins of capacity `S` satisfying the
$q$BP constraints: the bins partition `stream` (C2 when `stream = D_q`), each bin contains at
most one copy of each item ID (C1), and each bin's total size is at most `S`. -/
structure IsQBPPacking (S : ℝ) {n : ℕ} (size : Fin n → ℝ)
    (stream : List (Fin n)) (bins : List (List (Fin n))) : Prop where
  /-- Together the bins contain the exact multiset of item occurrences in `stream`. -/
  perm : bins.flatten ~ stream
  /-- Constraint C1: each item appears at most once in any bin. -/
  nodup : ∀ b ∈ bins, b.Nodup
  /-- Capacity constraint: total size of items in every bin is at most `S`. -/
  sum_le : ∀ b ∈ bins, (b.map size).sum ≤ S

namespace IsQBPPacking

variable {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {stream : List (Fin n)} {bins : List (List (Fin n))}

/-- Total size of the stream equals the sum of bin loads. -/
theorem sum_eq (h : IsQBPPacking S size stream bins) :
    (stream.map size).sum = (bins.map fun b ↦ (b.map size).sum).sum := by
  rw [← (h.perm.map size).sum_eq, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

/-- Volume bound: total size of all packed items is at most `S * bins.length`. -/
theorem sum_le_mul_length (h : IsQBPPacking S size stream bins) :
    (stream.map size).sum ≤ S * bins.length := by
  rw [h.sum_eq]
  have hlen : ∀ bs : List (List (Fin n)), (∀ b ∈ bs, (b.map size).sum ≤ S) →
      (bs.map fun b ↦ (b.map size).sum).sum ≤ S * bs.length := by
    intro bs hbs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hb := hbs b List.mem_cons_self
      have htail := ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
      linarith
  exact hlen bins h.sum_le

/-- Constraint C2: for `stream = qCopies n q`, every item appears in exactly `q` distinct bins. -/
theorem count_bins_containing {q : ℕ} (h : IsQBPPacking S size (qCopies n q) bins) (i : Fin n) :
    (bins.filter (fun b ↦ decide (i ∈ b))).length = q := by
  have hcnt : (bins.flatten).count i = q := by
    rw [h.perm.count_eq, count_qCopies]
  rw [List.count_flatten] at hcnt
  have hmap : bins.map (List.count i) = bins.map (fun b ↦ if i ∈ b then 1 else 0) := by
    refine List.map_congr_left fun b hb ↦ ?_
    by_cases hi : i ∈ b
    · simp only [hi, ↓reduceIte]
      exact (List.nodup_iff_count_le_one.mp (h.nodup b hb) i).antisymm
        (List.count_pos_iff.mpr hi)
    · simp [hi, List.count_eq_zero.mpr hi]
  rw [hmap] at hcnt
  have hsum : ∀ bs : List (List (Fin n)),
      (bs.map fun b ↦ if i ∈ b then (1 : ℕ) else 0).sum =
        (bs.filter fun b ↦ decide (i ∈ b)).length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      by_cases hi : i ∈ b <;> simp [hi, ih, Nat.add_comm]
  rw [hsum] at hcnt
  exact hcnt

/-- Bridge to `Cslib.Algorithms.Lean.BinPacking.IsPacking`: when capacity and sizes are natural
numbers cast to `ℝ`, projecting every bin to its item sizes gives a `Cslib` bin packing. -/
theorem toCslibIsPacking {C : ℕ} {sz : Fin n → ℕ}
    (h : IsQBPPacking (C : ℝ) (fun i ↦ (sz i : ℝ)) stream bins) :
    Cslib.Algorithms.Lean.BinPacking.IsPacking C (stream.map sz) (bins.map (List.map sz)) where
  perm := by
    rw [← List.map_flatten]
    exact h.perm.map sz
  sum_le := by
    intro b hb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    have hle := h.sum_le b₀ hb₀
    have hsum : (b₀.map fun i ↦ (sz i : ℝ)).sum = ((b₀.map sz).sum : ℝ) := by
      clear hb₀ hb hle
      induction b₀ with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [hsum] at hle
    exact_mod_cast hle

/-- Every item in a valid packing fits in a bin (assuming nonnegativity of sizes). -/
theorem le_of_mem (h : IsQBPPacking S size stream bins) (hpos : ∀ i, 0 ≤ size i)
    {i : Fin n} (hi : i ∈ stream) : size i ≤ S := by
  obtain ⟨b, hb, hib⟩ := List.mem_flatten.mp (h.perm.mem_iff.mpr hi)
  have h1 : size i ≤ (b.map size).sum :=
    List.single_le_sum (fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact hpos j) (size i) (List.mem_map_of_mem hib)
  exact h1.trans (h.sum_le b hb)

/-- A valid packing of a nonempty stream has at least one bin. -/
theorem ne_nil (h : IsQBPPacking S size stream bins) (hne : stream ≠ []) : bins ≠ [] := by
  rintro rfl
  exact hne (List.Perm.nil_eq h.perm).symm

end IsQBPPacking

/-- Packing each item occurrence into its own singleton bin is a valid $q$BP packing. -/
theorem isQBPPacking_singleton {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {stream : List (Fin n)}
    (hfit : ∀ i ∈ stream, size i ≤ S) :
    IsQBPPacking S size stream (stream.map fun i ↦ [i]) where
  perm := by
    rw [← List.flatMap_def, List.flatMap_singleton']
  nodup := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact List.nodup_singleton i
  sum_le := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    simpa using hfit i hi

/-- The minimum number of bins $\mathsf{OPT}(\text{stream})$ required by any valid $q$BP packing
of `stream`. -/
noncomputable def optBins (S : ℝ) {n : ℕ} (size : Fin n → ℝ) (stream : List (Fin n)) : ℕ :=
  sInf { k : ℕ | ∃ bins, IsQBPPacking S size stream bins ∧ bins.length = k }

/-- A packing `bins` is an optimal $q$BP packing of `stream` if it is valid and achieves
`optBins S size stream`. -/
def IsOptimalQBPPacking (S : ℝ) {n : ℕ} (size : Fin n → ℝ)
    (stream : List (Fin n)) (bins : List (List (Fin n))) : Prop :=
  IsQBPPacking S size stream bins ∧ bins.length = optBins S size stream

theorem optBins_le_of_isQBPPacking {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {stream : List (Fin n)}
    {bins : List (List (Fin n))} (h : IsQBPPacking S size stream bins) :
    optBins S size stream ≤ bins.length :=
  Nat.sInf_le ⟨bins, h, rfl⟩

theorem exists_optimal_packing {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {stream : List (Fin n)}
    (hfit : ∀ i ∈ stream, size i ≤ S) :
    ∃ bins, IsOptimalQBPPacking S size stream bins := by
  have hne : { k : ℕ | ∃ bins, IsQBPPacking S size stream bins ∧ bins.length = k }.Nonempty :=
    ⟨stream.length, stream.map fun i ↦ [i], isQBPPacking_singleton hfit, List.length_map ..⟩
  exact Nat.sInf_mem hne

/-- Monotonicity of $\mathsf{OPT}$: removing items from a stream cannot increase the optimal
number of bins (when item sizes are nonnegative). -/
theorem optBins_mono_sublist {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    (hpos : ∀ i, 0 ≤ size i) {s₁ s₂ : List (Fin n)} (hsub : s₁ <+ s₂)
    (hfit : ∀ i ∈ s₂, size i ≤ S) :
    optBins S size s₁ ≤ optBins S size s₂ := by
  obtain ⟨bins₂, hpack₂, hlen₂⟩ := exists_optimal_packing hfit
  have hfilter : ∀ (t : List (Fin n)) (bs : List (List (Fin n))),
      t <+ bs.flatten →
      ∃ bs' : List (List (Fin n)),
        bs'.length = bs.length ∧
        bs'.flatten ~ t ∧
        (∀ b' ∈ bs', ∃ b ∈ bs, b' <+ b) := by
    intro t bs
    induction bs generalizing t with
    | nil =>
      intro ht
      simp only [List.flatten_nil, List.sublist_nil] at ht
      subst ht
      exact ⟨[], rfl, List.Perm.refl _, by simp⟩
    | cons b bs ih =>
      intro ht
      rw [List.flatten_cons, List.sublist_append_iff] at ht
      obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ := ht
      obtain ⟨bs', hlen', hperm', hmem'⟩ := ih t₂ ht₂
      refine ⟨t₁ :: bs', by simp [hlen'], ?_, ?_⟩
      · rw [List.flatten_cons]
        exact hperm'.append_left t₁
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨b, List.mem_cons_self, ht₁⟩
        · obtain ⟨b₀, hb₀, hsub₀⟩ := hmem' c hc
          exact ⟨b₀, List.mem_cons_of_mem _ hb₀, hsub₀⟩
  obtain ⟨t, ht_perm, ht_sub⟩ := hsub.subperm.trans hpack₂.perm.symm.subperm
  obtain ⟨bins₁, hlen₁, hperm₁, hmem₁⟩ := hfilter t bins₂ ht_sub
  have hpack₁ : IsQBPPacking S size s₁ bins₁ := by
    refine ⟨hperm₁.trans ht_perm, ?_, ?_⟩
    · intro b' hb'
      obtain ⟨b, hb, hsb⟩ := hmem₁ b' hb'
      exact (hpack₂.nodup b hb).sublist hsb
    · intro b' hb'
      obtain ⟨b, hb, hsb⟩ := hmem₁ b' hb'
      have hle : (b'.map size).sum ≤ (b.map size).sum := by
        clear hpack₂ hlen₂ hperm₁ hmem₁ hb hb' ht_sub ht_perm hsub
        induction hsb with
        | slnil => simp
        | cons a _ ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [hpos a]
        | cons_cons a _ ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith
      exact hle.trans (hpack₂.sum_le b hb)
  rw [← hlen₂, ← hlen₁]
  exact optBins_le_of_isQBPPacking hpack₁

/-! ## The $\mathsf{FFDq}$ algorithm -/

/-- Insert item `a` into the first bin of `bins` that has enough remaining capacity and does not
already contain `a` (constraint C1), or open a new bin `[a]` at the end. -/
@[expose] def ffdqInsert {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] (S : R) (size : ι → R) (a : ι) : List (List ι) → List (List ι)
  | [] => [[a]]
  | b :: bs =>
    if (b.map size).sum + size a ≤ S ∧ a ∉ b then
      (b ++ [a]) :: bs
    else
      b :: ffdqInsert S size a bs

/-- Pack an item stream `stream` sequentially using $\mathsf{FFDq}$ starting from `acc`. -/
@[expose] def ffdqPackFrom {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] (S : R) (size : ι → R) (acc : List (List ι)) (stream : List ι) :
    List (List ι) :=
  stream.foldl (fun bins a ↦ ffdqInsert S size a bins) acc

/-- Pack an item stream `stream` using $\mathsf{FFDq}$ starting from an empty bin list. -/
@[expose] def ffdqPackStream {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] (S : R) (size : ι → R) (stream : List ι) : List (List ι) :=
  ffdqPackFrom S size [] stream

/-- The $\mathsf{FFDq}$ packing of a real-valued stream (using classical order decidability on
`ℝ`). -/
noncomputable def ffdqPackRealStream (S : ℝ) {n : ℕ} (size : Fin n → ℝ)
    (stream : List (Fin n)) : List (List (Fin n)) :=
  @ffdqPackStream (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size stream

/-- The $\mathsf{FFDq}$ packing of the $q$-copy input stream $D_q$ for instance `inst`. -/
noncomputable def ffdqPack (inst : QBPInstance) (q : ℕ) : List (List (Fin inst.numItems)) :=
  ffdqPackRealStream inst.cap inst.size (qCopies inst.numItems q)

/-- The number of bins $\mathsf{FFDq}(D_q)$ used by $\mathsf{FFDq}$ on `inst` with `q` copies. -/
noncomputable def ffdqBins (inst : QBPInstance) (q : ℕ) : ℕ :=
  (ffdqPack inst q).length

/-- Order-embedding transport: if `f : ℕ → ℝ` is `Nat.cast`, then running `ffdqInsert` in `ℝ`
produces the exact same bin list as running `ffdqInsert` computably in `ℕ`. -/
theorem ffdqInsert_natCast {ι : Type*} [DecidableEq ι] (C : ℕ) (sz : ι → ℕ) (a : ι)
    (bins : List (List ι)) :
    @ffdqInsert ι ℝ _ _ _ (Classical.decRel (· ≤ ·)) (C : ℝ) (fun i ↦ (sz i : ℝ)) a bins =
      ffdqInsert C sz a bins := by
  induction bins with
  | nil => rfl
  | cons b bs ih =>
    simp only [ffdqInsert]
    have hiff : ((b.map fun i ↦ (sz i : ℝ)).sum + (sz a : ℝ) ≤ (C : ℝ)) ↔
        (b.map sz).sum + sz a ≤ C := by
      have hsum : (b.map fun i ↦ (sz i : ℝ)).sum = ((b.map sz).sum : ℝ) := by
        induction b with
        | nil => simp
        | cons x l ihl => simp [ihl]
      rw [hsum]
      exact_mod_cast Iff.rfl
    by_cases h : (b.map sz).sum + sz a ≤ C ∧ a ∉ b
    · have h' : (b.map fun i ↦ (sz i : ℝ)).sum + (sz a : ℝ) ≤ (C : ℝ) ∧ a ∉ b :=
        ⟨hiff.mpr h.1, h.2⟩
      simp [h, h']
    · have h' : ¬((b.map fun i ↦ (sz i : ℝ)).sum + (sz a : ℝ) ≤ (C : ℝ) ∧ a ∉ b) :=
        fun hc ↦ h ⟨hiff.mp hc.1, hc.2⟩
      simp [h, h', ih]

/-- Order-embedding transport for `ffdqPackRealStream` from computable `ℕ` execution. -/
theorem ffdqPackRealStream_natCast {n : ℕ} (C : ℕ) (sz : Fin n → ℕ) (stream : List (Fin n)) :
    ffdqPackRealStream (C : ℝ) (fun i ↦ (sz i : ℝ)) stream =
      ffdqPackStream C sz stream := by
  unfold ffdqPackRealStream ffdqPackStream ffdqPackFrom
  simp only [ffdqInsert_natCast]

/-- Bridge to `Cslib.Algorithms.Lean.BinPacking.firstFit`: when `stream` has no duplicate item
IDs (such as `q = 1`), projecting `ffdqPackStream` to item sizes coincides with `Cslib`'s
`firstFit`. -/
theorem ffdqPackStream_map_eq_cslib_firstFit {n : ℕ} (C : ℕ) (sz : Fin n → ℕ)
    {stream : List (Fin n)} (hnodup : stream.Nodup) :
    (ffdqPackStream C sz stream).map (List.map sz) =
      Cslib.Algorithms.Lean.BinPacking.firstFit C (stream.map sz) := by
  have hstep : ∀ (a : Fin n) (bins : List (List (Fin n))),
      (∀ b ∈ bins, a ∉ b) →
      (ffdqInsert C sz a bins).map (List.map sz) =
        Cslib.Algorithms.Lean.BinPacking.firstFitInsert C (sz a) (bins.map (List.map sz)) := by
    intro a bins hfresh
    induction bins with
    | nil => simp [ffdqInsert, Cslib.Algorithms.Lean.BinPacking.firstFitInsert]
    | cons b bs ih =>
      have ha : a ∉ b := hfresh b List.mem_cons_self
      simp only [ffdqInsert, ha, not_false_eq_true, and_true,
        List.map_cons, Cslib.Algorithms.Lean.BinPacking.firstFitInsert]
      split_ifs with hfit
      · simp
      · simp [ih fun b' hb' ↦ hfresh b' (List.mem_cons_of_mem _ hb')]
  have hfold : ∀ (s : List (Fin n)) (acc : List (List (Fin n))),
      s.Nodup → (∀ a ∈ s, ∀ b ∈ acc, a ∉ b) →
      (ffdqPackFrom C sz acc s).map (List.map sz) =
        (s.map sz).foldl (fun bs x ↦ Cslib.Algorithms.Lean.BinPacking.firstFitInsert C x bs)
          (acc.map (List.map sz)) := by
    intro s
    induction s with
    | nil => intro acc _ _; rfl
    | cons a s ih =>
      intro acc hnd hdisj
      rw [List.nodup_cons] at hnd
      simp only [ffdqPackFrom, List.foldl_cons, List.map_cons]
      have h1 := hstep a acc (hdisj a List.mem_cons_self)
      rw [← h1]
      apply ih (ffdqInsert C sz a acc) hnd.2
      intro x hx b hb
      have hne : x ≠ a := fun h ↦ hnd.1 (h ▸ hx)
      have hmem_ins : ∀ {bs : List (List (Fin n))} {c : List (Fin n)},
          c ∈ ffdqInsert C sz a bs →
          c ∈ bs ∨ (∃ b₀ ∈ bs, c = b₀ ++ [a]) ∨ c = [a] := by
        intro bs
        induction bs with
        | nil =>
          intro c hc
          simp only [ffdqInsert, List.mem_singleton] at hc
          exact Or.inr (Or.inr hc)
        | cons b₀ bs₀ ihb =>
          intro c hc
          simp only [ffdqInsert] at hc
          split_ifs at hc with hcond
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact Or.inr (Or.inl ⟨b₀, List.mem_cons_self, rfl⟩)
            · exact Or.inl (List.mem_cons_of_mem _ hc)
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact Or.inl List.mem_cons_self
            · rcases ihb hc with h | ⟨b₁, hb₁, rfl⟩ | rfl
              · exact Or.inl (List.mem_cons_of_mem _ h)
              · exact Or.inr (Or.inl ⟨b₁, List.mem_cons_of_mem _ hb₁, rfl⟩)
              · exact Or.inr (Or.inr rfl)
      rcases hmem_ins hb with h | ⟨b₀, hb₀, rfl⟩ | rfl
      · exact hdisj x (List.mem_cons_of_mem _ hx) b h
      · simp [hdisj x (List.mem_cons_of_mem _ hx) b₀ hb₀, hne]
      · simp [hne]
  exact hfold stream [] hnodup (by simp)

/-! ## Core invariants of `ffdqInsert` and `ffdqPackStream` -/

section FFDqInvariants

variable {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R] [DecidableLE R]

theorem perm_flatten_ffdqInsert (S : R) (size : ι → R) (a : ι) (bins : List (List ι)) :
    (ffdqInsert S size a bins).flatten ~ bins.flatten ++ [a] := by
  induction bins with
  | nil => simp [ffdqInsert]
  | cons b bs ih =>
    simp only [ffdqInsert]
    split_ifs with h
    · simpa [List.flatten_cons, List.append_assoc] using
        (List.perm_append_comm (l₁ := [a]) (l₂ := bs.flatten)).append_left b
    · simpa [List.flatten_cons, List.append_assoc] using ih.append_left b

theorem mem_ffdqInsert {S : R} {size : ι → R} {a : ι} :
    ∀ {bins : List (List ι)} {c : List ι}, c ∈ ffdqInsert S size a bins →
      c ∈ bins ∨ (∃ b ∈ bins, (b.map size).sum + size a ≤ S ∧ a ∉ b ∧ c = b ++ [a]) ∨ c = [a]
  | [], c, hc => by
    simp only [ffdqInsert, List.mem_singleton] at hc
    exact Or.inr (Or.inr hc)
  | b :: bs, c, hc => by
    simp only [ffdqInsert] at hc
    split_ifs at hc with h
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr (Or.inl ⟨b, List.mem_cons_self, h.1, h.2, rfl⟩)
      · exact Or.inl (List.mem_cons_of_mem _ hc)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl List.mem_cons_self
      · rcases mem_ffdqInsert hc with hc | ⟨b', hb', h1, h2, rfl⟩ | rfl
        · exact Or.inl (List.mem_cons_of_mem _ hc)
        · exact Or.inr (Or.inl ⟨b', List.mem_cons_of_mem _ hb', h1, h2, rfl⟩)
        · exact Or.inr (Or.inr rfl)

theorem length_ffdqInsert_le (S : R) (size : ι → R) (a : ι) (bins : List (List ι)) :
    bins.length ≤ (ffdqInsert S size a bins).length := by
  induction bins with
  | nil => simp [ffdqInsert]
  | cons b bs ih =>
    simp only [ffdqInsert]
    split_ifs <;> simp [ih]

theorem length_ffdqInsert_le_succ (S : R) (size : ι → R) (a : ι) (bins : List (List ι)) :
    (ffdqInsert S size a bins).length ≤ bins.length + 1 := by
  induction bins with
  | nil => simp [ffdqInsert]
  | cons b bs ih =>
    simp only [ffdqInsert]
    split_ifs <;> simp [ih]

theorem ffdqInsert_length_eq_succ_iff (S : R) (size : ι → R) (a : ι) (bins : List (List ι)) :
    (ffdqInsert S size a bins).length = bins.length + 1 ↔
      ∀ b ∈ bins, S < (b.map size).sum + size a ∨ a ∈ b := by
  induction bins with
  | nil => simp [ffdqInsert]
  | cons b bs ih =>
    simp only [ffdqInsert, List.length_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · simp only [List.length_cons, Nat.left_eq_add, one_ne_zero, false_iff, not_and]
      intro hb _
      rcases hb with hgt | hmem
      · exact not_lt_of_ge h.1 hgt
      · exact h.2 hmem
    · rw [List.length_cons, Nat.add_right_cancel_iff, ih]
      have hb : S < (b.map size).sum + size a ∨ a ∈ b := by
        by_cases h1 : (b.map size).sum + size a ≤ S
        · exact Or.inr (Classical.byContradiction fun h2 ↦ h ⟨h1, h2⟩)
        · exact Or.inl (lt_of_not_ge h1)
      simp [hb]

theorem ffdqInsert_of_opens {S : R} {size : ι → R} {a : ι} {bins : List (List ι)}
    (h : ∀ b ∈ bins, S < (b.map size).sum + size a ∨ a ∈ b) :
    ffdqInsert S size a bins = bins ++ [[a]] := by
  induction bins with
  | nil => simp [ffdqInsert]
  | cons b bs ih =>
    simp only [ffdqInsert]
    have hb : ¬((b.map size).sum + size a ≤ S ∧ a ∉ b) := by
      rintro ⟨h1, h2⟩
      rcases h b List.mem_cons_self with hgt | hmem
      · exact not_lt_of_ge h1 hgt
      · exact h2 hmem
    simp [hb, ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')]

theorem ffdqInsert_prefix_mono (S : R) (size : ι → R) (a : ι) (bins : List (List ι))
    (j : ℕ) (hj : j < bins.length) :
    ∃ ext : List ι,
      (ffdqInsert S size a bins)[j]'(lt_of_lt_of_le hj (length_ffdqInsert_le S size a bins)) =
        bins[j]'hj ++ ext := by
  induction bins generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    simp only [ffdqInsert]
    cases j with
    | zero =>
      split_ifs
      · exact ⟨[a], rfl⟩
      · exact ⟨[], by simp⟩
    | succ j =>
      have hj' : j < bs.length := Nat.lt_of_succ_lt_succ hj
      split_ifs
      · exact ⟨[], by simp⟩
      · exact ih j hj'

theorem ffdqPackFrom_append (S : R) (size : ι → R) (acc : List (List ι)) (s₁ s₂ : List ι) :
    ffdqPackFrom S size acc (s₁ ++ s₂) = ffdqPackFrom S size (ffdqPackFrom S size acc s₁) s₂ := by
  simp [ffdqPackFrom, List.foldl_append]

theorem length_le_ffdqPackFrom (S : R) (size : ι → R) (acc : List (List ι)) (s : List ι) :
    acc.length ≤ (ffdqPackFrom S size acc s).length := by
  induction s generalizing acc with
  | nil => simp [ffdqPackFrom]
  | cons a s ih =>
    simp only [ffdqPackFrom, List.foldl_cons]
    exact (length_ffdqInsert_le S size a acc).trans (ih _)

@[simp]
theorem ffdqPackFrom_nil (S : R) (size : ι → R) (acc : List (List ι)) :
    ffdqPackFrom S size acc [] = acc := rfl

@[simp]
theorem ffdqPackFrom_cons (S : R) (size : ι → R) (acc : List (List ι)) (a : ι) (s : List ι) :
    ffdqPackFrom S size acc (a :: s) = ffdqPackFrom S size (ffdqInsert S size a acc) s := rfl

theorem ffdqPackFrom_prefix_mono (S : R) (size : ι → R) (acc : List (List ι)) (s : List ι)
    (j : ℕ) (hj : j < acc.length) :
    ∃ ext : List ι,
      (ffdqPackFrom S size acc s)[j]'(lt_of_lt_of_le hj (length_le_ffdqPackFrom S size acc s)) =
        acc[j]'hj ++ ext := by
  induction s generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons a s ih =>
    obtain ⟨ext₁, h₁⟩ := ffdqInsert_prefix_mono S size a acc j hj
    have hj₁ : j < (ffdqInsert S size a acc).length :=
      lt_of_lt_of_le hj (length_ffdqInsert_le S size a acc)
    obtain ⟨ext₂, h₂⟩ := ih (ffdqInsert S size a acc) hj₁
    refine ⟨ext₁ ++ ext₂, ?_⟩
    simpa [ffdqPackFrom_cons, h₁, List.append_assoc] using h₂

theorem ne_nil_of_mem_ffdqInsert {S : R} {size : ι → R} {a : ι} {bins : List (List ι)}
    (h : ∀ b ∈ bins, b ≠ []) : ∀ c ∈ ffdqInsert S size a bins, c ≠ [] := by
  intro c hc
  rcases mem_ffdqInsert hc with hc | ⟨_, _, _, _, rfl⟩ | rfl
  · exact h c hc
  · simp
  · simp

theorem ne_nil_of_mem_ffdqPackFrom {S : R} {size : ι → R} {acc : List (List ι)} {s : List ι}
    (hacc : ∀ b ∈ acc, b ≠ []) : ∀ b ∈ ffdqPackFrom S size acc s, b ≠ [] := by
  induction s generalizing acc with
  | nil => exact hacc
  | cons a s ih =>
    simp only [ffdqPackFrom_cons]
    exact ih (ne_nil_of_mem_ffdqInsert hacc)

theorem ne_nil_of_mem_ffdqPackStream {S : R} {size : ι → R} {s : List ι}
    {b : List ι} (hb : b ∈ ffdqPackStream S size s) : b ≠ [] :=
  ne_nil_of_mem_ffdqPackFrom (by simp) b hb

theorem perm_flatten_ffdqPackFrom (S : R) (size : ι → R) (acc : List (List ι)) (s : List ι) :
    (ffdqPackFrom S size acc s).flatten ~ acc.flatten ++ s := by
  induction s generalizing acc with
  | nil => simp [ffdqPackFrom]
  | cons a s ih =>
    simp only [ffdqPackFrom, List.foldl_cons]
    refine (ih (ffdqInsert S size a acc)).trans ?_
    have h1 := (perm_flatten_ffdqInsert S size a acc).append_right s
    simpa [List.append_assoc] using h1

theorem perm_flatten_ffdqPackStream (S : R) (size : ι → R) (s : List ι) :
    (ffdqPackStream S size s).flatten ~ s := by
  simpa [ffdqPackStream] using perm_flatten_ffdqPackFrom S size [] s

theorem nodup_of_mem_ffdqPackFrom {S : R} {size : ι → R} {acc : List (List ι)} {s : List ι}
    (hacc : ∀ b ∈ acc, b.Nodup) : ∀ b ∈ ffdqPackFrom S size acc s, b.Nodup := by
  induction s generalizing acc with
  | nil => exact hacc
  | cons a s ih =>
    simp only [ffdqPackFrom, List.foldl_cons]
    apply ih
    intro c hc
    rcases mem_ffdqInsert hc with hc | ⟨b, hb, _, ha, rfl⟩ | rfl
    · exact hacc c hc
    · exact List.nodup_append.mpr ⟨hacc b hb, List.nodup_singleton a, by
        intro x hx y hy
        rw [List.mem_singleton.mp hy]
        exact fun heq ↦ ha (heq ▸ hx)⟩
    · exact List.nodup_singleton a

theorem sum_le_of_mem_ffdqPackFrom {S : R} {size : ι → R} {acc : List (List ι)} {s : List ι}
    (hacc : ∀ b ∈ acc, (b.map size).sum ≤ S) (hs : ∀ a ∈ s, size a ≤ S) :
    ∀ b ∈ ffdqPackFrom S size acc s, (b.map size).sum ≤ S := by
  induction s generalizing acc with
  | nil => exact hacc
  | cons a s ih =>
    simp only [ffdqPackFrom, List.foldl_cons]
    apply ih _ (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
    intro c hc
    rcases mem_ffdqInsert hc with hc | ⟨b, _, hfit, _, rfl⟩ | rfl
    · exact hacc c hc
    · simpa [List.map_append, List.sum_append] using hfit
    · simpa using hs a List.mem_cons_self

end FFDqInvariants

/-- $\mathsf{FFDq}$ always produces a valid $q$BP packing when all items fit in capacity $S$. -/
theorem isQBPPacking_ffdqPackRealStream {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {stream : List (Fin n)} (hfit : ∀ i ∈ stream, size i ≤ S) :
    IsQBPPacking S size stream (ffdqPackRealStream S size stream) := by
  unfold ffdqPackRealStream
  exact ⟨@perm_flatten_ffdqPackStream (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size stream,
    @nodup_of_mem_ffdqPackFrom (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size [] stream
      (by simp),
    @sum_le_of_mem_ffdqPackFrom (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size [] stream
      (by simp) hfit⟩

/-- $\mathsf{FFDq}(D_q)$ is a valid $q$BP packing of $D_q$. -/
theorem isQBPPacking_ffdqPack (inst : QBPInstance) (q : ℕ) :
    IsQBPPacking inst.cap inst.size (qCopies inst.numItems q) (ffdqPack inst q) :=
  isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i

/-- The $\mathsf{FFDq}$ packing of a nonempty stream is nonempty. -/
theorem ffdqPackRealStream_ne_nil {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {stream : List (Fin n)} (hne : stream ≠ []) :
    ffdqPackRealStream S size stream ≠ [] := by
  intro h
  have hperm := @perm_flatten_ffdqPackStream (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·))
    S size stream
  change (ffdqPackRealStream S size stream).flatten ~ stream at hperm
  rw [h, List.flatten_nil] at hperm
  exact hne (List.Perm.nil_eq hperm).symm

theorem ffdqPack_ne_nil (inst : QBPInstance) {q : ℕ} (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    ffdqPack inst q ≠ [] := by
  apply ffdqPackRealStream_ne_nil
  intro h
  have hlen := length_qCopies inst.numItems q
  rw [h, List.length_nil] at hlen
  have hpos : 0 < q * inst.numItems := Nat.mul_pos (by omega) hD
  omega

/-! ## Definitions 3.1–3.4 from Section 4 of the paper -/

/-- **Definition 3.1** (`def: large item`, `main.tex:307-309`): an item is *large* if its size
exceeds $S / 2$. -/
def IsLargeItem (S z : ℝ) : Prop :=
  S / 2 < z

/-- An $L$-bin (`main.tex:359`) is a bin containing at least one large item ($> S/2$). -/
def IsLBin (S : ℝ) {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) : Prop :=
  ∃ i ∈ b, IsLargeItem S (size i)

/-- The bin index into which `ffdqInsert` places item `a` (0-indexed; equals `bins.length`
when a new bin is opened). -/
@[expose] def ffdqPlaceIdx {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] (S : R) (size : ι → R) (a : ι) : List (List ι) → ℕ
  | [] => 0
  | b :: bs =>
    if (b.map size).sum + size a ≤ S ∧ a ∉ b then 0 else 1 + ffdqPlaceIdx S size a bs

/-- **Definition 3.2** (`def: regular item and fallback item`, `main.tex:311-316`): when inserting
item `a` into existing bins `bins`, the placement is *regular* iff no bin numbered higher than
the receiving bin is nonempty (i.e., `a` either enters the currently last bin `bins.length - 1`
or opens a new last bin `bins.length`); otherwise it is a *fallback* item. -/
def IsRegularPlacement {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] (S : R) (size : ι → R) (a : ι) (bins : List (List ι)) : Prop :=
  bins.length - 1 ≤ ffdqPlaceIdx S size a bins

/-- A placement is a *fallback* placement (`main.tex:314`) iff it is not regular. -/
def IsFallbackPlacement {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] (S : R) (size : ι → R) (a : ι) (bins : List (List ι)) : Prop :=
  ¬ IsRegularPlacement S size a bins

/-- **Definition 3.3** (`def: regular bin and transition bin`, `main.tex:318-321`): relative to a
region partition `region : ℝ → ι`, a bin `b` (other than the last bin) is *regular* iff all items
packed in it belong to a single region; otherwise it is a *transition* bin. -/
def IsRegularBin {n : ℕ} {ι : Type*} (size : Fin n → ℝ) (region : ℝ → ι)
    (b : List (Fin n)) : Prop :=
  ∃ r : ι, ∀ i ∈ b, region (size i) = r

/-- A bin is a *transition* bin (`main.tex:320`) iff it is not regular. -/
def IsTransitionBin {n : ℕ} {ι : Type*} (size : Fin n → ℝ) (region : ℝ → ι)
    (b : List (Fin n)) : Prop :=
  ¬ IsRegularBin size region b

/-- The first item packed in the last bin of $\mathsf{FFDq}(D_q)$ (`main.tex:298`). -/
noncomputable def lastBinFirstItem (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) : Fin inst.numItems :=
  let lastBin := (ffdqPack inst q).getLast (ffdqPack_ne_nil inst hD hq)
  lastBin.head (ne_nil_of_mem_ffdqPackStream (List.getLast_mem (ffdqPack_ne_nil inst hD hq)))

/-- The size $x$ of the first item in the last bin of $\mathsf{FFDq}(D_q)$ (`main.tex:298`). -/
noncomputable def lastBinFirstSize (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) : ℝ :=
  inst.size (lastBinFirstItem inst q hD hq)

/-- **Definition 3.4** (`def: D prime q`, `main.tex:332-335`): the truncated input stream
$D'_q$ consisting of $q - 1$ full sorted copies of $D$ followed by the prefix of $D^\downarrow$
from the largest item through the item `lastBinFirstItem` (of size $x$). -/
noncomputable def subinstanceStream (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) : List (Fin inst.numItems) :=
  qCopies inst.numItems (q - 1) ++
    (List.finRange inst.numItems).take ((lastBinFirstItem inst q hD hq).val + 1)

/-- The $\mathsf{FFDq}$ packing of the subinstance $D'_q$. -/
noncomputable def ffdqPackSub (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) : List (List (Fin inst.numItems)) :=
  ffdqPackRealStream inst.cap inst.size (subinstanceStream inst q hD hq)

/-- The number of bins $\mathsf{FFDq}(D'_q)$ used by $\mathsf{FFDq}$ on $D'_q$. -/
noncomputable def ffdqBinsSub (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) : ℕ :=
  (ffdqPackSub inst q hD hq).length

/-! ## Weighting functions, $i$-th largest items, and Baker's $\overline{W}$ -/

/-- A Baker-style weighting function (`main.tex:273-275`): a nondecreasing function into
$[0, 1]$. -/
@[ext]
structure WeightingFunction where
  /-- Weight assigned to an item of size `z`. -/
  weight : ℝ → ℝ
  /-- Weights are nonnegative. -/
  nonneg : ∀ z, 0 ≤ weight z
  /-- Weights are at most `1`. -/
  le_one : ∀ z, weight z ≤ 1
  /-- Weighting function is nondecreasing. -/
  mono : Monotone weight

/-- Total weight $W(B)$ of all items in a bin `b` (`main.tex:291`). -/
def binWeight (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) : ℝ :=
  (b.map (fun i ↦ W.weight (size i))).sum

/-- Total weight $W(\mathcal{B}_P)$ of a collection of bins (`main.tex:292`). -/
def binsWeight (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (bins : List (List (Fin n))) : ℝ :=
  (bins.map (binWeight W size)).sum

/-- Total weight of all item occurrences in a stream. -/
def streamWeight (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (stream : List (Fin n)) : ℝ :=
  (stream.map (fun i ↦ W.weight (size i))).sum

theorem binsWeight_eq_streamWeight {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {stream : List (Fin n)} {bins : List (List (Fin n))}
    (h : IsQBPPacking S size stream bins) (W : WeightingFunction) :
    binsWeight W size bins = streamWeight W size stream := by
  unfold binsWeight binWeight streamWeight
  rw [← (h.perm.map (fun i ↦ W.weight (size i))).sum_eq, List.map_flatten, List.sum_flatten,
    List.map_map]
  rfl

/-- The sizes of items in bin `b` sorted in non-increasing order. -/
noncomputable def sortedBinSizes {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) : List ℝ :=
  let _ := Classical.propDecidable
  (b.map size).mergeSort (fun x y ↦ decide (y ≤ x))

/-- The $k$-th largest item size $d_B^k$ in bin `b` (`main.tex:271`), 1-indexed (`k = 1` is the
largest item), returning `0` when `b` has fewer than `k` items (`k = 0` also returns `0`). -/
noncomputable def ithLargestSize {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) (k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | k' + 1 => (sortedBinSizes size b).getD k' 0

/-- The weight $W(d_B^k)$ of the $k$-th largest item in bin `b`, returning `0` if `b` has fewer
than `k` items (`main.tex:291`). -/
noncomputable def ithItemWeight (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (b : List (Fin n)) (k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | k' + 1 =>
    match (sortedBinSizes size b)[k']? with
    | some z => W.weight z
    | none => 0

/-- Sum $W(k, \mathcal{B}_P)$ of the weights of all $k$-th largest items across a list of bins
(`main.tex:293`). -/
noncomputable def totalIthWeight (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (bins : List (List (Fin n))) (k : ℕ) : ℝ :=
  (bins.map (fun b ↦ ithItemWeight W size b k)).sum

/-- Filter a packing to its $L$-bins (bins containing a large item $> S / 2$, `main.tex:359`). -/
noncomputable def lBins (S : ℝ) {n : ℕ} (size : Fin n → ℝ)
    (bins : List (List (Fin n))) : List (List (Fin n)) :=
  let _ := Classical.propDecidable
  bins.filter (fun b ↦ decide (IsLBin S size b))

/-- Filter a packing to its non-$L$-bins. -/
noncomputable def nonLBins (S : ℝ) {n : ℕ} (size : Fin n → ℝ)
    (bins : List (List (Fin n))) : List (List (Fin n)) :=
  let _ := Classical.propDecidable
  bins.filter (fun b ↦ !decide (IsLBin S size b))

/-- Baker's modified total weight $\overline{W} = \sum_{p} W(p) - W(2, L_P) - W(3, L_P)$
(`main.tex:463`). -/
noncomputable def wBar (W : WeightingFunction) (S : ℝ) {n : ℕ} (size : Fin n → ℝ)
    (bins : List (List (Fin n))) : ℝ :=
  binsWeight W size bins
    - totalIthWeight W size (lBins S size bins) 2
    - totalIthWeight W size (lBins S size bins) 3

/-- The general weighting function $W^*$ from `main.tex:585-593` (for $0 < x \le S/2$). -/
noncomputable def generalWeightStar (S x z : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  let a : ℕ := Nat.floor (S / x)
  if z < x then 0
  else if S / 2 < z then 1
  else if z ≤ S / (a : ℝ) then 1 / (a : ℝ)
  else
    let j : ℕ := Nat.floor (S / z)
    if z ≤ (S - x) / (j : ℝ) then (1 - 1 / (a : ℝ)) / (j : ℝ)
    else 1 / (j : ℝ)

/-- Case `(a)` weighting function (`tab: weighting function case a`, `main.tex:611-621`) for
$S/4 < x \le S/3$. -/
noncomputable def weightCaseAFn (S x z : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if z < x then 0
  else if z ≤ (S - x) / 2 then 1 / 3
  else if z ≤ S / 2 then 1 / 2
  else 1

/-- Case `(b)` weighting function (`tab: weighting function for case b`, `main.tex:641-655`) for
$\frac{2}{11} S < x \le S/5$. -/
noncomputable def weightCaseBFn (S x z : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if z < x then 0
  else if z ≤ S / 4 then 1 / 5
  else if z ≤ (S - x) / 3 then 4 / 15
  else if z ≤ S / 3 then 1 / 3
  else if z ≤ (S - x) / 2 then 2 / 5
  else if z ≤ S / 2 then 1 / 2
  else 1

/-- Table 2 weighting function for Case `(A3)` (`tab:weighting scheme`, `main.tex:532-543`,
with the $W_1 = S/2 \mapsto 1/2$ typo corrected as used at `main.tex:560`). -/
noncomputable def weightCaseA3Table2Fn (S x z : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if z ≤ S / 3 then 0
  else if z ≤ x then 1 / 3
  else if z ≤ S / 2 then 1 / 2
  else 1

/-- Standard two-level Baker weighting function ($0$ on $(-\infty, x)$, $1/2$ on $[x, S/2]$,
$1$ on $(S/2, \infty)$), coinciding with $W^*$ for $S/3 < x \le S/2$. -/
noncomputable def weightHalfFn (S x z : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if z < x then 0
  else if z ≤ S / 2 then 1 / 2
  else 1

/-- `weightHalfFn` bundled as a `WeightingFunction` whenever $x \le S / 2$. -/
noncomputable def weightHalf (S x : ℝ) : WeightingFunction where
  weight := weightHalfFn S x
  nonneg z := by
    unfold weightHalfFn
    split_ifs <;> norm_num
  le_one z := by
    unfold weightHalfFn
    split_ifs <;> norm_num
  mono a b hab := by
    unfold weightHalfFn
    split_ifs <;> linarith

/-- `weightCaseA3Table2Fn` bundled as a `WeightingFunction` when $S / 3 < x \le S / 2$. -/
noncomputable def weightCaseA3Table2 (S x : ℝ) : WeightingFunction where
  weight := weightCaseA3Table2Fn S x
  nonneg z := by
    unfold weightCaseA3Table2Fn
    split_ifs <;> norm_num
  le_one z := by
    unfold weightCaseA3Table2Fn
    split_ifs <;> norm_num
  mono a b hab := by
    unfold weightCaseA3Table2Fn
    split_ifs <;> linarith

/-- `weightCaseAFn` bundled as a `WeightingFunction` (nondecreasing into `[0, 1]`). -/
noncomputable def weightCaseA (S x : ℝ) : WeightingFunction where
  weight := weightCaseAFn S x
  nonneg z := by
    unfold weightCaseAFn
    split_ifs <;> norm_num
  le_one z := by
    unfold weightCaseAFn
    split_ifs <;> norm_num
  mono a b hab := by
    unfold weightCaseAFn
    split_ifs <;> linarith

/-- `weightCaseBFn` bundled as a `WeightingFunction` (nondecreasing into `[0, 1]`). -/
noncomputable def weightCaseB (S x : ℝ) : WeightingFunction where
  weight := weightCaseBFn S x
  nonneg z := by
    unfold weightCaseBFn
    split_ifs <;> norm_num
  le_one z := by
    unfold weightCaseBFn
    split_ifs <;> norm_num
  mono a b hab := by
    unfold weightCaseBFn
    split_ifs <;> linarith

/-! ## Semantic API lemmas for opaque definitions -/

/-- Characterization of `IsOptimalQBPPacking`. -/
theorem isOptimalQBPPacking_iff {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {stream : List (Fin n)}
    {bins : List (List (Fin n))} :
    IsOptimalQBPPacking S size stream bins ↔
      IsQBPPacking S size stream bins ∧ bins.length = optBins S size stream := by rfl

/-- Characterization of `IsLargeItem` (`main.tex:307-309`). -/
theorem isLargeItem_iff {S z : ℝ} : IsLargeItem S z ↔ S / 2 < z := by rfl

/-- Characterization of `IsLBin` (`main.tex:359`). -/
theorem isLBin_iff {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)} :
    IsLBin S size b ↔ ∃ i ∈ b, S / 2 < size i := by rfl

/-- Characterization of `IsRegularPlacement` (`main.tex:311-316`). -/
theorem isRegularPlacement_iff {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] {S : R} {size : ι → R} {a : ι} {bins : List (List ι)} :
    IsRegularPlacement S size a bins ↔ bins.length - 1 ≤ ffdqPlaceIdx S size a bins := by rfl

/-- Characterization of `IsFallbackPlacement` (`main.tex:314`). -/
theorem isFallbackPlacement_iff {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] {S : R} {size : ι → R} {a : ι} {bins : List (List ι)} :
    IsFallbackPlacement S size a bins ↔ ¬ IsRegularPlacement S size a bins := by rfl

/-- Characterization of `IsRegularBin` (`main.tex:318-321`). -/
theorem isRegularBin_iff {n : ℕ} {ι : Type*} {size : Fin n → ℝ} {region : ℝ → ι}
    {b : List (Fin n)} :
    IsRegularBin size region b ↔ ∃ r : ι, ∀ i ∈ b, region (size i) = r := by rfl

/-- Characterization of `IsTransitionBin` (`main.tex:320`). -/
theorem isTransitionBin_iff {n : ℕ} {ι : Type*} {size : Fin n → ℝ} {region : ℝ → ι}
    {b : List (Fin n)} :
    IsTransitionBin size region b ↔ ¬ IsRegularBin size region b := by rfl

/-- Every bin produced by `ffdqPackRealStream` is nonempty. -/
theorem ne_nil_of_mem_ffdqPackRealStream {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {stream : List (Fin n)} {b : List (Fin n)} (hb : b ∈ ffdqPackRealStream S size stream) :
    b ≠ [] :=
  @ne_nil_of_mem_ffdqPackStream (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size stream b hb

/-- Inserting into an empty bin list opens a singleton bin. -/
theorem ffdqInsert_nil {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] (S : R) (size : ι → R) (a : ι) :
    ffdqInsert S size a [] = [[a]] := rfl

/-- When `a` fits in `b` without violating C1, `ffdqInsert` appends `a` to `b`. -/
theorem ffdqInsert_cons_of_fits {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] {S : R} {size : ι → R} {a : ι} {b : List ι} {bs : List (List ι)}
    (h : (b.map size).sum + size a ≤ S ∧ a ∉ b) :
    ffdqInsert S size a (b :: bs) = (b ++ [a]) :: bs := by
  simp [ffdqInsert, h]

/-- When `a` cannot be placed in `b`, `ffdqInsert` recurses on the tail `bs`. -/
theorem ffdqInsert_cons_of_not_fits {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] {S : R} {size : ι → R} {a : ι} {b : List ι} {bs : List (List ι)}
    (h : ¬((b.map size).sum + size a ≤ S ∧ a ∉ b)) :
    ffdqInsert S size a (b :: bs) = b :: ffdqInsert S size a bs := by
  simp [ffdqInsert, h]

/-- Equational characterization of `ffdqPackStream` in terms of `ffdqPackFrom`. -/
theorem ffdqPackStream_eq {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] (S : R) (size : ι → R) (stream : List ι) :
    ffdqPackStream S size stream = ffdqPackFrom S size [] stream := rfl

/-- Placement index into an empty bin list is `0`. -/
theorem ffdqPlaceIdx_nil {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] (S : R) (size : ι → R) (a : ι) :
    ffdqPlaceIdx S size a [] = 0 := rfl

/-- When `a` fits in `b`, `ffdqPlaceIdx` returns `0`. -/
theorem ffdqPlaceIdx_cons_of_fits {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] [LinearOrder R]
    [DecidableLE R] {S : R} {size : ι → R} {a : ι} {b : List ι} {bs : List (List ι)}
    (h : (b.map size).sum + size a ≤ S ∧ a ∉ b) :
    ffdqPlaceIdx S size a (b :: bs) = 0 := by
  simp [ffdqPlaceIdx, h]

/-- When `a` cannot be placed in `b`, `ffdqPlaceIdx` increments and recurses on `bs`. -/
theorem ffdqPlaceIdx_cons_of_not_fits {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    [LinearOrder R] [DecidableLE R] {S : R} {size : ι → R} {a : ι} {b : List ι}
    {bs : List (List ι)} (h : ¬((b.map size).sum + size a ≤ S ∧ a ∉ b)) :
    ffdqPlaceIdx S size a (b :: bs) = 1 + ffdqPlaceIdx S size a bs := by
  simp [ffdqPlaceIdx, h]

/-- Equational characterization of `ffdqPackRealStream` in terms of `ffdqPackStream`. -/
theorem ffdqPackRealStream_eq_stream (S : ℝ) {n : ℕ} (size : Fin n → ℝ) (stream : List (Fin n)) :
    ffdqPackRealStream S size stream =
      @ffdqPackStream (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size stream := by rfl

/-- Equational characterization of `ffdqPack` in terms of `ffdqPackRealStream`. -/
theorem ffdqPack_eq_realStream (inst : QBPInstance) (q : ℕ) :
    ffdqPack inst q = ffdqPackRealStream inst.cap inst.size (qCopies inst.numItems q) := by rfl

/-- Equational characterization of `ffdqBins` as the length of `ffdqPack`. -/
theorem ffdqBins_eq_length (inst : QBPInstance) (q : ℕ) :
    ffdqBins inst q = (ffdqPack inst q).length := by rfl

/-- Equational characterization of `subinstanceStream`. -/
theorem subinstanceStream_eq_append (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    subinstanceStream inst q hD hq =
      qCopies inst.numItems (q - 1) ++
        (List.finRange inst.numItems).take ((lastBinFirstItem inst q hD hq).val + 1) := by rfl

/-- Equational characterization of `ffdqPackSub`. -/
theorem ffdqPackSub_eq_realStream (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    ffdqPackSub inst q hD hq =
      ffdqPackRealStream inst.cap inst.size (subinstanceStream inst q hD hq) := by rfl

/-- Equational characterization of `ffdqBinsSub`. -/
theorem ffdqBinsSub_eq_length (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    ffdqBinsSub inst q hD hq = (ffdqPackSub inst q hD hq).length := by rfl

/-- Every bin produced by `ffdqPack` is nonempty. -/
theorem ne_nil_of_mem_ffdqPack {inst : QBPInstance} {q : ℕ} {b : List (Fin inst.numItems)}
    (hb : b ∈ ffdqPack inst q) : b ≠ [] :=
  ne_nil_of_mem_ffdqPackRealStream hb

/-- Equational characterization of `lastBinFirstItem`. -/
theorem lastBinFirstItem_eq_head (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    lastBinFirstItem inst q hD hq =
      ((ffdqPack inst q).getLast (ffdqPack_ne_nil inst hD hq)).head
        (ne_nil_of_mem_ffdqPack (List.getLast_mem (ffdqPack_ne_nil inst hD hq))) := by rfl

/-- Equational characterization of `lastBinFirstSize`. -/
theorem lastBinFirstSize_eq (inst : QBPInstance) (q : ℕ)
    (hD : 0 < inst.numItems) (hq : 1 ≤ q) :
    lastBinFirstSize inst q hD hq = inst.size (lastBinFirstItem inst q hD hq) := by rfl

theorem binWeight_eq_sum (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) :
    binWeight W size b = (b.map (fun i ↦ W.weight (size i))).sum := by rfl

@[simp]
theorem binWeight_nil (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ) :
    binWeight W size [] = 0 := by rfl

@[simp]
theorem binWeight_cons (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (i : Fin n) (b : List (Fin n)) :
    binWeight W size (i :: b) = W.weight (size i) + binWeight W size b := by rfl

theorem binWeight_append (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (b₁ b₂ : List (Fin n)) :
    binWeight W size (b₁ ++ b₂) = binWeight W size b₁ + binWeight W size b₂ := by
  simp [binWeight]

theorem binWeight_nonneg (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) :
    0 ≤ binWeight W size b := by
  induction b with
  | nil => simp
  | cons a l ih =>
    simp only [binWeight_cons]
    exact add_nonneg (W.nonneg _) ih

theorem binsWeight_eq_sum (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (bins : List (List (Fin n))) :
    binsWeight W size bins = (bins.map (binWeight W size)).sum := by rfl

@[simp]
theorem binsWeight_nil (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ) :
    binsWeight W size [] = 0 := by rfl

@[simp]
theorem binsWeight_cons (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (b : List (Fin n)) (bs : List (List (Fin n))) :
    binsWeight W size (b :: bs) = binWeight W size b + binsWeight W size bs := by rfl

theorem binsWeight_append (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (bs₁ bs₂ : List (List (Fin n))) :
    binsWeight W size (bs₁ ++ bs₂) = binsWeight W size bs₁ + binsWeight W size bs₂ := by
  simp [binsWeight]

theorem streamWeight_eq_sum (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (stream : List (Fin n)) :
    streamWeight W size stream = (stream.map (fun i ↦ W.weight (size i))).sum := by rfl

theorem totalIthWeight_eq_sum (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (bins : List (List (Fin n))) (k : ℕ) :
    totalIthWeight W size bins k = (bins.map (fun b ↦ ithItemWeight W size b k)).sum := by rfl

@[simp]
theorem totalIthWeight_nil (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ) (k : ℕ) :
    totalIthWeight W size [] k = 0 := by rfl

@[simp]
theorem totalIthWeight_cons (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (b : List (Fin n)) (bs : List (List (Fin n))) (k : ℕ) :
    totalIthWeight W size (b :: bs) k =
      ithItemWeight W size b k + totalIthWeight W size bs k := by rfl

theorem totalIthWeight_append (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (bs₁ bs₂ : List (List (Fin n))) (k : ℕ) :
    totalIthWeight W size (bs₁ ++ bs₂) k =
      totalIthWeight W size bs₁ k + totalIthWeight W size bs₂ k := by
  simp [totalIthWeight]

@[simp]
theorem ithItemWeight_zero (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (b : List (Fin n)) : ithItemWeight W size b 0 = 0 := by rfl

theorem ithItemWeight_nonneg (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (b : List (Fin n)) (k : ℕ) : 0 ≤ ithItemWeight W size b k := by
  unfold ithItemWeight
  cases k with
  | zero => exact le_refl (0 : ℝ)
  | succ k' =>
    dsimp only
    cases (sortedBinSizes size b)[k']? with
    | none => exact le_refl (0 : ℝ)
    | some z => exact W.nonneg z

/-- Membership in `lBins` characterizes $L$-bins in the packing. -/
theorem mem_lBins_iff {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {bins : List (List (Fin n))}
    {b : List (Fin n)} : b ∈ lBins S size bins ↔ b ∈ bins ∧ IsLBin S size b := by
  unfold lBins
  simp only [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]

/-- Membership in `nonLBins` characterizes non-$L$-bins in the packing. -/
theorem mem_nonLBins_iff {S : ℝ} {n : ℕ} {size : Fin n → ℝ} {bins : List (List (Fin n))}
    {b : List (Fin n)} : b ∈ nonLBins S size bins ↔ b ∈ bins ∧ ¬ IsLBin S size b := by
  unfold nonLBins
  simp only [List.mem_filter, Bool.not_eq_true',
    @decide_eq_false_iff_not _ (Classical.propDecidable _)]

@[simp]
theorem lBins_nil (S : ℝ) {n : ℕ} (size : Fin n → ℝ) :
    lBins S size [] = [] := by rfl

theorem lBins_cons_of_isLBin {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {b : List (Fin n)} {bs : List (List (Fin n))} (h : IsLBin S size b) :
    lBins S size (b :: bs) = b :: lBins S size bs := by
  unfold lBins
  simp only [List.filter_cons, @decide_eq_true _ (Classical.propDecidable _) h, ↓reduceIte]

theorem lBins_cons_of_not_isLBin {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {b : List (Fin n)} {bs : List (List (Fin n))} (h : ¬ IsLBin S size b) :
    lBins S size (b :: bs) = lBins S size bs := by
  unfold lBins
  simp only [List.filter_cons, @decide_eq_false _ (Classical.propDecidable _) h,
    Bool.false_eq_true, ↓reduceIte]

@[simp]
theorem nonLBins_nil (S : ℝ) {n : ℕ} (size : Fin n → ℝ) :
    nonLBins S size [] = [] := by rfl

theorem nonLBins_cons_of_isLBin {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {b : List (Fin n)} {bs : List (List (Fin n))} (h : IsLBin S size b) :
    nonLBins S size (b :: bs) = nonLBins S size bs := by
  unfold nonLBins
  simp only [List.filter_cons, @decide_eq_true _ (Classical.propDecidable _) h, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]

theorem nonLBins_cons_of_not_isLBin {S : ℝ} {n : ℕ} {size : Fin n → ℝ}
    {b : List (Fin n)} {bs : List (List (Fin n))} (h : ¬ IsLBin S size b) :
    nonLBins S size (b :: bs) = b :: nonLBins S size bs := by
  unfold nonLBins
  simp only [List.filter_cons, @decide_eq_false _ (Classical.propDecidable _) h, Bool.not_false,
    ↓reduceIte]

private theorem length_filter_add_length_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp] <;> omega

private theorem sum_map_filter_add_filter_not {α : Type*} (p : α → Bool) (f : α → ℝ) (l : List α) :
    ((l.filter p).map f).sum + ((l.filter (fun x ↦ !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp] <;> linarith

/-- Partition of bin count into $L$-bins and non-$L$-bins. -/
theorem length_eq_lBins_add_nonLBins (S : ℝ) {n : ℕ} (size : Fin n → ℝ)
    (bins : List (List (Fin n))) :
    bins.length = (lBins S size bins).length + (nonLBins S size bins).length := by
  unfold lBins nonLBins
  exact (length_filter_add_length_filter_not
    (fun b ↦ @decide (IsLBin S size b) (Classical.propDecidable _)) bins).symm

/-- Partition of total bin weight into $L$-bins and non-$L$-bins. -/
theorem binsWeight_eq_lBins_add_nonLBins (W : WeightingFunction) (S : ℝ) {n : ℕ}
    (size : Fin n → ℝ) (bins : List (List (Fin n))) :
    binsWeight W size bins =
      binsWeight W size (lBins S size bins) + binsWeight W size (nonLBins S size bins) := by
  unfold binsWeight lBins nonLBins
  exact (sum_map_filter_add_filter_not
    (fun b ↦ @decide (IsLBin S size b) (Classical.propDecidable _)) (binWeight W size) bins).symm

/-- Equational characterization of `wBar`. -/
theorem wBar_eq (W : WeightingFunction) (S : ℝ) {n : ℕ} (size : Fin n → ℝ)
    (bins : List (List (Fin n))) :
    wBar W S size bins =
      binsWeight W size bins
        - totalIthWeight W size (lBins S size bins) 2
        - totalIthWeight W size (lBins S size bins) 3 := by rfl

/-- `sortedBinSizes` is a permutation of `b.map size`. -/
theorem sortedBinSizes_perm {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) :
    sortedBinSizes size b ~ b.map size := by
  unfold sortedBinSizes
  exact List.mergeSort_perm (b.map size) _

/-- `sortedBinSizes` preserves length. -/
theorem sortedBinSizes_length {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) :
    (sortedBinSizes size b).length = b.length := by
  rw [(sortedBinSizes_perm size b).length_eq, List.length_map]

/-- Membership in `sortedBinSizes`. -/
theorem mem_sortedBinSizes_iff {n : ℕ} {size : Fin n → ℝ} {b : List (Fin n)} {z : ℝ} :
    z ∈ sortedBinSizes size b ↔ ∃ i ∈ b, size i = z := by
  rw [(sortedBinSizes_perm size b).mem_iff, List.mem_map]

/-- `sortedBinSizes` is sorted in non-increasing order (`x ≥ y`). -/
theorem sortedBinSizes_pairwise {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) :
    (sortedBinSizes size b).Pairwise (fun x y ↦ y ≤ x) := by
  unfold sortedBinSizes
  have hp := List.pairwise_mergeSort
    (le := fun x y : ℝ ↦ @decide (y ≤ x) (Classical.propDecidable _))
    (by
      intro a b c hab hbc
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hab hbc ⊢
      exact le_trans hbc hab)
    (by
      intro a b
      rw [Bool.or_eq_true, @decide_eq_true_eq _ (Classical.propDecidable _),
        @decide_eq_true_eq _ (Classical.propDecidable _)]
      exact le_total b a)
    (b.map size)
  exact hp.imp fun h ↦ by rwa [@decide_eq_true_eq _ (Classical.propDecidable _)] at h

/-- The sum of `sortedBinSizes` equals the bin's load `(b.map size).sum`. -/
theorem sortedBinSizes_sum {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) :
    (sortedBinSizes size b).sum = (b.map size).sum :=
  (sortedBinSizes_perm size b).sum_eq

/-- The bin's total weight equals the sum of `W.weight` over `sortedBinSizes`. -/
theorem binWeight_eq_sortedBinSizes_sum (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (b : List (Fin n)) :
    binWeight W size b = ((sortedBinSizes size b).map W.weight).sum := by
  unfold binWeight
  have hcomp : b.map (fun i ↦ W.weight (size i)) = (b.map size).map W.weight := by
    simp [List.map_map, Function.comp_def]
  rw [hcomp, ← ((sortedBinSizes_perm size b).map W.weight).sum_eq]

/-- Evaluation of `ithLargestSize` at `k + 1`. -/
theorem ithLargestSize_succ_eq {n : ℕ} (size : Fin n → ℝ) (b : List (Fin n)) (k : ℕ) :
    ithLargestSize size b (k + 1) = (sortedBinSizes size b).getD k 0 := by rfl

/-- Evaluation of `ithItemWeight` at `k + 1` in terms of `(sortedBinSizes size b)[k]?`. -/
theorem ithItemWeight_succ_eq (W : WeightingFunction) {n : ℕ} (size : Fin n → ℝ)
    (b : List (Fin n)) (k : ℕ) :
    ithItemWeight W size b (k + 1) =
      match (sortedBinSizes size b)[k]? with
      | some z => W.weight z
      | none => 0 := by rfl

/-- Evaluation of `generalWeightStar`. -/
theorem generalWeightStar_apply (S x z : ℝ) :
    generalWeightStar S x z =
      let _ := Classical.propDecidable
      let a : ℕ := Nat.floor (S / x)
      if z < x then 0
      else if S / 2 < z then 1
      else if z ≤ S / (a : ℝ) then 1 / (a : ℝ)
      else
        let j : ℕ := Nat.floor (S / z)
        if z ≤ (S - x) / (j : ℝ) then (1 - 1 / (a : ℝ)) / (j : ℝ)
        else 1 / (j : ℝ) := by rfl

/-- Evaluation of `weightHalf`. -/
theorem weightHalf_apply (S x z : ℝ) :
    (weightHalf S x).weight z =
      let _ := Classical.propDecidable
      if z < x then 0 else if z ≤ S / 2 then 1 / 2 else 1 := by rfl

/-- Evaluation of `weightCaseA`. -/
theorem weightCaseA_apply (S x z : ℝ) :
    (weightCaseA S x).weight z =
      let _ := Classical.propDecidable
      if z < x then 0
      else if z ≤ (S - x) / 2 then 1 / 3
      else if z ≤ S / 2 then 1 / 2
      else 1 := by rfl

/-- Evaluation of `weightCaseB`. -/
theorem weightCaseB_apply (S x z : ℝ) :
    (weightCaseB S x).weight z =
      let _ := Classical.propDecidable
      if z < x then 0
      else if z ≤ S / 4 then 1 / 5
      else if z ≤ (S - x) / 3 then 4 / 15
      else if z ≤ S / 3 then 1 / 3
      else if z ≤ (S - x) / 2 then 2 / 5
      else if z ≤ S / 2 then 1 / 2
      else 1 := by rfl

/-- Evaluation of `weightCaseA3Table2`. -/
theorem weightCaseA3Table2_apply (S x z : ℝ) :
    (weightCaseA3Table2 S x).weight z =
      let _ := Classical.propDecidable
      if z ≤ S / 3 then 0
      else if z ≤ x then 1 / 3
      else if z ≤ S / 2 then 1 / 2
      else 1 := by rfl

end Papers.arxiv_2607_10731
