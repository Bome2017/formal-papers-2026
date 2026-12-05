module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.GeneralOracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indexed Fan-Out & All Boolean Functions Circuit (`arXiv:2607.28402`, §4.2)

This module supplies the two core building blocks for Lupanov's optimal-size construction:

* `indexedFanoutCircuit` — parallel disjoint fan-out according to an arbitrary index map
* `allBoolFuncsCircuit` — computes all `2^(2^q)` Boolean functions on `q` variables in
  `O(2^(2^q))` size and `O(2^q)` depth
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem fin_ne' {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

/-! ### Parallel indexed fan-out circuit -/

/-- Given `idx : Fin tgtCnt → Fin srcCnt`, copies each source wire `u` into every target wire
`srcCnt + m` with `idx m = u` using pairwise disjoint `fanoutCircuit` blocks.
Wire layout: `0 .. srcCnt - 1` (sources), `srcCnt .. srcCnt + tgtCnt - 1` (targets). -/
noncomputable def indexedFanoutCircuit {srcCnt tgtCnt : ℕ} (idx : Fin tgtCnt → Fin srcCnt) :
    Circuit (srcCnt + tgtCnt) :=
  let N := srcCnt + tgtCnt
  let oneSrc : Fin srcCnt → Circuit N := fun u =>
    let bucket : List (Fin tgtCnt) := (List.finRange tgtCnt).filter fun m => decide (idx m = u)
    let k := bucket.length
    let e : Fin (1 + k) ↪ Fin N :=
      finEmb (fun i =>
        if h : i.val = 0 then ⟨u.val, by have := u.isLt; omega⟩
        else ⟨srcCnt + (bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩).val,
          by have := (bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩) (by
        intro a b hab
        have hnd : bucket.Nodup := (List.nodup_finRange tgtCnt).filter _
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceDIte] at hab
        · exact Fin.ext (by omega)
        · have hv := congrArg Fin.val hab; dsimp at hv; have := u.isLt; omega
        · have hv := congrArg Fin.val hab; dsimp at hv; have := u.isLt; omega
        · have hv := congrArg Fin.val hab; dsimp at hv
          have hg : bucket.get ⟨a.val - 1, by have := a.isLt; omega⟩ =
              bucket.get ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (Nat.add_left_cancel hv)
          have hidx := (List.nodup_iff_injective_get.mp hnd) hg
          have hval := congrArg Fin.val hidx; dsimp at hval
          exact Fin.ext (by omega))
    Circuit.mapWires e (fanoutCircuit k)
  (List.finRange srcCnt).flatMap oneSrc

/-- `indexedFanoutCircuit idx` uses only gates from `nctGateSet`. -/
theorem isOver_indexedFanoutCircuit {srcCnt tgtCnt : ℕ} (idx : Fin tgtCnt → Fin srcCnt) :
    Circuit.IsOver nctGateSet (indexedFanoutCircuit idx) := by
  unfold indexedFanoutCircuit
  exact isOver_flatMap _ _ fun _ _ => isOver_mapWires _ (isOver_fanoutCircuit _)

/-- Size and depth bounds for `indexedFanoutCircuit idx`:
size `≤ 2 * tgtCnt` and depth `≤ 2 * Nat.clog 2 tgtCnt + 1`. -/
theorem indexedFanoutCircuit_resources {srcCnt tgtCnt : ℕ} (idx : Fin tgtCnt → Fin srcCnt) :
    (indexedFanoutCircuit idx).length ≤ 2 * tgtCnt ∧
    circuitDepth (indexedFanoutCircuit idx) ≤ 2 * Nat.clog 2 tgtCnt + 1 := by
  unfold indexedFanoutCircuit
  dsimp only
  let N := srcCnt + tgtCnt
  let bucketOf : Fin srcCnt → List (Fin tgtCnt) := fun u =>
    (List.finRange tgtCnt).filter fun m => decide (idx m = u)
  let oneSrc : Fin srcCnt → Circuit N := fun u =>
    let bucket := bucketOf u
    let k := bucket.length
    let e : Fin (1 + k) ↪ Fin N :=
      finEmb (fun i =>
        if h : i.val = 0 then ⟨u.val, by have := u.isLt; omega⟩
        else ⟨srcCnt + (bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩).val,
          by have := (bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩) (by
        intro a b hab
        have hnd : bucket.Nodup := (List.nodup_finRange tgtCnt).filter _
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceDIte] at hab
        · exact Fin.ext (by omega)
        · have hv := congrArg Fin.val hab; dsimp at hv; have := u.isLt; omega
        · have hv := congrArg Fin.val hab; dsimp at hv; have := u.isLt; omega
        · have hv := congrArg Fin.val hab; dsimp at hv
          have hg : bucket.get ⟨a.val - 1, by have := a.isLt; omega⟩ =
              bucket.get ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (Nat.add_left_cancel hv)
          have hidx := (List.nodup_iff_injective_get.mp hnd) hg
          have hval := congrArg Fin.val hidx; dsimp at hval
          exact Fin.ext (by omega))
    Circuit.mapWires e (fanoutCircuit k)
  have hsum_len : ((List.finRange srcCnt).map fun u => (bucketOf u).length).sum = tgtCnt := by
    have hsum_eq : ((List.finRange srcCnt).map fun u => (bucketOf u).length).sum =
        ∑ u : Fin srcCnt, (Finset.univ.filter fun m : Fin tgtCnt => idx m = u).card := by
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hnd : (bucketOf u).Nodup := (List.nodup_finRange tgtCnt).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext m; simp [bucketOf]
    rw [hsum_eq, ← Finset.card_biUnion]
    · have huniv : (Finset.univ.biUnion fun u : Fin srcCnt =>
          Finset.univ.filter fun m : Fin tgtCnt => idx m = u) = Finset.univ := by
        ext m; simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  constructor
  · change ((List.finRange srcCnt).flatMap oneSrc).length ≤ 2 * tgtCnt
    rw [List.length_flatMap]
    calc ((List.finRange srcCnt).map fun u => (oneSrc u).length).sum
        ≤ ((List.finRange srcCnt).map fun u => 2 * (bucketOf u).length).sum := by
          refine List.sum_le_sum fun u _ => ?_
          simpa [oneSrc, Circuit.mapWires] using (fanoutCircuit_resources (bucketOf u).length).1
      _ = 2 * ((List.finRange srcCnt).map fun u => (bucketOf u).length).sum := by
          rw [← List.sum_map_mul_left]
      _ = 2 * tgtCnt := by rw [hsum_len]
  · change circuitDepth ((List.finRange srcCnt).flatMap oneSrc) ≤ 2 * Nat.clog 2 tgtCnt + 1
    refine circuitDepth_flatMap_le_of_pairwise_disjoint (List.finRange srcCnt) oneSrc ?_ ?_
    · intro u _
      have hlen : (bucketOf u).length ≤ tgtCnt :=
        (List.length_filter_le _ _).trans (by simp)
      have hd : circuitDepth (oneSrc u) ≤ 2 * Nat.clog 2 (bucketOf u).length + 1 := by
        dsimp only [oneSrc]
        rw [circuitDepth_mapWires]
        exact (fanoutCircuit_resources (bucketOf u).length).2
      have hclog : Nat.clog 2 (bucketOf u).length ≤ Nat.clog 2 tgtCnt :=
        Nat.clog_mono_right 2 hlen
      omega
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange srcCnt)
      intro u₁ u₂ _ _ hne
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro q hq1 hq2
      have hmem : ∀ u : Fin srcCnt, q ∈ circuitWires (oneSrc u) →
          q.val = u.val ∨
            ∃ _ : srcCnt ≤ q.val,
              idx ⟨q.val - srcCnt, by have := q.isLt; dsimp only [N] at this; omega⟩ = u := by
        intro u hqu
        rcases mem_circuitWires.mp hqu with ⟨g, hg, hqg⟩
        rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
        rw [wireSet_mapWires] at hqg
        rcases Finset.mem_map.mp hqg with ⟨i, _, rfl⟩
        rw [finEmb_apply]
        by_cases hi0 : i.val = 0
        · left; simp [hi0]
        · right
          simp only [hi0, ↓reduceDIte]
          refine ⟨by omega, ?_⟩
          have hget := List.get_mem (bucketOf u) ⟨i.val - 1, by have := i.isLt; omega⟩
          have hfilt := (List.mem_filter.mp hget).2
          have hidx_eq : idx ((bucketOf u).get ⟨i.val - 1, by have := i.isLt; omega⟩) = u := by
            simpa using hfilt
          convert hidx_eq using 2
          ext; dsimp; omega
      rcases hmem u₁ hq1 with h1 | ⟨h1ge, h1eq⟩ <;> rcases hmem u₂ hq2 with h2 | ⟨h2ge, h2eq⟩
      · exact hne (Fin.ext (by omega))
      · have := u₁.isLt; omega
      · have := u₂.isLt; omega
      · exact hne (h1eq.symm.trans h2eq)

/-- Exact classical action of `indexedFanoutCircuit idx`:
leaves source wires `0 .. srcCnt - 1` untouched and XORs `z (idx m)` into target `srcCnt + m`. -/
theorem computesClassical_indexedFanoutCircuit {srcCnt tgtCnt : ℕ}
    (idx : Fin tgtCnt → Fin srcCnt) :
    ComputesClassical (indexedFanoutCircuit idx)
      (fun z q =>
        if h : srcCnt ≤ q.val then
          xor (z q) (z ⟨(idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩).val,
            by have := (idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩).isLt; omega⟩)
        else z q) := by
  unfold indexedFanoutCircuit
  dsimp only
  let N := srcCnt + tgtCnt
  let bucketOf : Fin srcCnt → List (Fin tgtCnt) := fun u =>
    (List.finRange tgtCnt).filter fun m => decide (idx m = u)
  let oneSrc : Fin srcCnt → Circuit N := fun u =>
    let bucket := bucketOf u
    let k := bucket.length
    let e : Fin (1 + k) ↪ Fin N :=
      finEmb (fun i =>
        if h : i.val = 0 then ⟨u.val, by have := u.isLt; omega⟩
        else ⟨srcCnt + (bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩).val,
          by have := (bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩) (by
        intro a b hab
        have hnd : bucket.Nodup := (List.nodup_finRange tgtCnt).filter _
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceDIte] at hab
        · exact Fin.ext (by omega)
        · have hv := congrArg Fin.val hab; dsimp at hv; have := u.isLt; omega
        · have hv := congrArg Fin.val hab; dsimp at hv; have := u.isLt; omega
        · have hv := congrArg Fin.val hab; dsimp at hv
          have hg : bucket.get ⟨a.val - 1, by have := a.isLt; omega⟩ =
              bucket.get ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (Nat.add_left_cancel hv)
          have hidx := (List.nodup_iff_injective_get.mp hnd) hg
          have hval := congrArg Fin.val hidx; dsimp at hval
          exact Fin.ext (by omega))
    Circuit.mapWires e (fanoutCircuit k)
  have hOne : ∀ u : Fin srcCnt,
      ComputesClassical (oneSrc u)
        (fun z q =>
          if h : srcCnt ≤ q.val then
            if idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩ = u then
              xor (z q) (z ⟨u.val, by have := u.isLt; omega⟩)
            else z q
          else z q) := by
    intro u
    let bucket := bucketOf u
    let k := bucket.length
    let e : Fin (1 + k) ↪ Fin N :=
      finEmb (fun i =>
        if h : i.val = 0 then ⟨u.val, by have := u.isLt; omega⟩
        else ⟨srcCnt + (bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩).val,
          by have := (bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩).isLt; omega⟩) (by
        intro a b hab
        have hnd : bucket.Nodup := (List.nodup_finRange tgtCnt).filter _
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceDIte] at hab
        · exact Fin.ext (by omega)
        · have hv := congrArg Fin.val hab; dsimp at hv; have := u.isLt; omega
        · have hv := congrArg Fin.val hab; dsimp at hv; have := u.isLt; omega
        · have hv := congrArg Fin.val hab; dsimp at hv
          have hg : bucket.get ⟨a.val - 1, by have := a.isLt; omega⟩ =
              bucket.get ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (Nat.add_left_cancel hv)
          have hidx := (List.nodup_iff_injective_get.mp hnd) hg
          have hval := congrArg Fin.val hidx; dsimp at hval
          exact Fin.ext (by omega))
    rw [computesClassical_iff]
    intro z
    have hmap := (computesClassical_mapWires e (computesClassical_fanoutCircuit k)).eval z
    change Circuit.eval (oneSrc u) (ket z) = _
    rw [hmap]; congr 1; funext q
    have he0 : e ⟨0, by omega⟩ = ⟨u.val, by have := u.isLt; omega⟩ := by
      ext; dsimp only [e]; rw [finEmb_apply]; simp
    by_cases hq : srcCnt ≤ q.val
    · simp only [hq, ↓reduceDIte]
      let m : Fin tgtCnt := ⟨q.val - srcCnt, by have := q.isLt; omega⟩
      by_cases hidx : idx m = u
      · simp only [m] at hidx
        simp only [hidx, ↓reduceIte]
        have hmem : m ∈ bucket := by
          simp [bucket, bucketOf, m, hidx]
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
        have hqe : q = e ⟨j.val + 1, by have := j.isLt; omega⟩ := by
          ext; dsimp only [e]; rw [finEmb_apply]; dsimp
          have hget : bucket[j.val] = m := by simpa using hj
          rw [hget]; dsimp [m]; omega
        conv_lhs => rw [hqe]; rw [glue_apply_emb]
        rw [ite_eq_right (show ¬ (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (1 + k)).val = 0
          by dsimp; omega)]
        simp only [Function.comp_apply, he0]; rw [← hqe]
      · simp only [m] at hidx
        simp only [hidx, ↓reduceIte]
        refine glue_of_not e _ z fun i hi => ?_
        have hv := congrArg Fin.val hi
        dsimp only [e] at hv; rw [finEmb_apply] at hv
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte] at hv; have := u.isLt; omega
        · simp only [hi0, ↓reduceDIte] at hv
          have hget_mem := List.get_mem bucket ⟨i.val - 1, by have := i.isLt; omega⟩
          have hfilt : idx (bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩) = u := by
            simpa [bucket, bucketOf] using (List.mem_filter.mp hget_mem).2
          have hm_eq : bucket.get ⟨i.val - 1, by have := i.isLt; omega⟩ =
              ⟨q.val - srcCnt, by have := q.isLt; omega⟩ := Fin.ext (by dsimp at hv ⊢; omega)
          rw [hm_eq] at hfilt; exact hidx hfilt
    · simp only [hq, ↓reduceDIte]
      by_cases hqu : q = ⟨u.val, by have := u.isLt; omega⟩
      · rw [hqu, ← he0, glue_apply_emb]; simp
      · refine glue_of_not e _ z fun i hi => ?_
        have hv := congrArg Fin.val hi
        dsimp only [e] at hv; rw [finEmb_apply] at hv
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte] at hv; exact hqu (Fin.ext (by dsimp at hv ⊢; omega))
        · simp only [hi0, ↓reduceDIte] at hv; omega
  suffices hlist : ∀ (l : List (Fin srcCnt)), l.Nodup →
      ComputesClassical (l.flatMap oneSrc)
        (fun z q =>
          if h : srcCnt ≤ q.val then
            if idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩ ∈ l then
              xor (z q) (z ⟨(idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩).val,
                by have := (idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩).isLt; omega⟩)
            else z q
          else z q) by
    rw [computesClassical_iff]; intro z
    rw [(hlist (List.finRange srcCnt) (List.nodup_finRange srcCnt)).eval z]
    congr 1; funext q
    by_cases hq : srcCnt ≤ q.val
    · simp only [hq, ↓reduceDIte, List.mem_finRange, ↓reduceIte]
    · simp only [hq, ↓reduceDIte]
  intro l hl
  induction l with
  | nil =>
    rw [computesClassical_iff]; intro z
    have : (fun q : Fin N =>
        if h : srcCnt ≤ q.val then
          if idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩ ∈ ([] : List (Fin srcCnt)) then
            xor (z q) (z ⟨(idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩).val,
              by have := (idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩).isLt; omega⟩)
          else z q
        else z q) = z := by funext q; by_cases hq : srcCnt ≤ q.val <;> simp [hq]
    rw [this]; exact computesClassical_nil.eval z
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    have hcomp := computesClassical_append (hOne a) (ih hl')
    rw [computesClassical_iff]; intro z
    rw [List.flatMap_cons, hcomp.eval z]
    congr 1; funext q
    simp only [Function.comp_apply]
    by_cases hq : srcCnt ≤ q.val
    · simp only [hq, ↓reduceDIte]
      let u := idx ⟨q.val - srcCnt, by have := q.isLt; omega⟩
      have hu_lt : ¬ (srcCnt ≤ u.val) := by have := u.isLt; omega
      have hza : ¬ (srcCnt ≤ a.val) := by have := a.isLt; omega
      by_cases hua : u = a
      · have hnotl : ¬ u ∈ l := by rw [hua]; exact ha
        have hmem : u ∈ a :: l := by rw [hua]; exact List.mem_cons_self
        rw [ite_eq_right hnotl, ite_eq_left hua, ite_eq_left hmem]
        have hval_eq : a.val = u.val := congrArg Fin.val hua.symm
        congr 1; congr 1; exact Fin.ext hval_eq
      · by_cases hmeml : u ∈ l
        · have hmem : u ∈ a :: l := List.mem_cons_of_mem a hmeml
          rw [ite_eq_left hmeml, ite_eq_left hmem, ite_eq_right hua, dite_eq_right hu_lt]
        · have hnot : ¬ u ∈ a :: l := by
            intro h; rcases List.mem_cons.mp h with h1 | h2
            · exact hua h1
            · exact hmeml h2
          rw [ite_eq_right hmeml, ite_eq_right hnot, ite_eq_right hua]
    · simp only [hq, ↓reduceDIte]

/-! ### ANF bitmask encoding and computing all `2^(2^q)` Boolean functions -/

/-- Evaluates the `q`-variable Boolean function whose ANF coefficient bitmask is `m : ℕ`. -/
def evalAnfMask (q m : ℕ) (y : Fin q → Bool) : Bool :=
  finXor fun k : Fin (2 ^ q) => m.testBit k.val && monomialBit q y k.val

theorem evalAnfMask_zero (q : ℕ) (y : Fin q → Bool) : evalAnfMask q 0 y = false := by
  apply boolZ2_injective
  unfold evalAnfMask
  have h0 : boolZ2 false = 0 := by simpa using boolZ2_finXor (N := 0) Fin.elim0
  rw [boolZ2_finXor, h0]
  simp [h0]

theorem evalAnfMask_two_pow_add {q k m : ℕ} (hk : k < 2 ^ q) (hm : m < 2 ^ k)
    (y : Fin q → Bool) :
    evalAnfMask q (2 ^ k + m) y = xor (evalAnfMask q m y) (monomialBit q y k) := by
  apply boolZ2_injective
  unfold evalAnfMask
  have h0 : boolZ2 false = 0 := by simpa using boolZ2_finXor (N := 0) Fin.elim0
  rw [boolZ2_xor, boolZ2_finXor, boolZ2_finXor]
  have hterm : ∀ i : Fin (2 ^ q),
      boolZ2 ((2 ^ k + m).testBit i.val && monomialBit q y i.val) =
        boolZ2 (m.testBit i.val && monomialBit q y i.val) +
          (if i = ⟨k, hk⟩ then boolZ2 (monomialBit q y k) else 0) := by
    intro i
    rw [testBit_two_pow_add hm]
    by_cases hik : i = ⟨k, hk⟩
    · subst hik
      have hm_false : m.testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hm]; rfl
      simp [hm_false, h0]
    · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
      simp [hik, hne]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem sum_ite_two_pow_lt {N : ℕ} (b : Fin N → Bool) :
    (∑ k : Fin N, if b k then 2 ^ k.val else 0) < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun k : Fin N => b k.castSucc)
    have hpow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
    cases b (Fin.last N) <;> simp <;> omega

private theorem testBit_sum_ite_two_pow {N : ℕ} (b : Fin N → Bool) (i : Fin N) :
    (∑ k : Fin N, if b k then 2 ^ k.val else 0).testBit i.val = b i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    let S := ∑ k : Fin N, if b k.castSucc then 2 ^ k.val else 0
    have hSlt : S < 2 ^ N := sum_ite_two_pow_lt (fun k : Fin N => b k.castSucc)
    have hadd : (S + if b (Fin.last N) then 2 ^ N else 0) =
        if b (Fin.last N) then 2 ^ N + S else S := by
      cases b (Fin.last N) <;> simp [Nat.add_comm]
    change (S + if b (Fin.last N) then 2 ^ N else 0).testBit i.val = b i
    rw [hadd]
    by_cases hil : i.val < N
    · have hi_eq : i = (⟨i.val, hil⟩ : Fin N).castSucc := Fin.ext rfl
      cases hbl : b (Fin.last N)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hi_eq]; exact ih (fun k => b k.castSucc) ⟨i.val, hil⟩
      · simp only [↓reduceIte, testBit_two_pow_add hSlt,
          show decide (i.val = N) = false by simp; omega, Bool.false_or]
        rw [hi_eq]; exact ih (fun k => b k.castSucc) ⟨i.val, hil⟩
    · have hi_last : i = Fin.last N := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
      subst hi_last
      cases hbl : b (Fin.last N)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hSlt]; rfl
      · simp only [↓reduceIte, testBit_two_pow_add hSlt, Fin.val_last, decide_true, Bool.true_or]

/-- Canonical index in `Fin (2 ^ (2 ^ q))` encoding a Boolean function `h : (Fin q → Bool) → Bool`
via its ANF coefficient vector. -/
noncomputable def anfMask {q : ℕ} (h : (Fin q → Bool) → Bool) : Fin (2 ^ (2 ^ q)) :=
  ⟨∑ k : Fin (2 ^ q), if anfCoeffBit h k then 2 ^ k.val else 0,
    sum_ite_two_pow_lt (anfCoeffBit h)⟩

theorem evalAnfMask_anfMask {q : ℕ} (h : (Fin q → Bool) → Bool) (y : Fin q → Bool) :
    evalAnfMask q (anfMask h).val y = h y := by
  unfold evalAnfMask
  rw [eq_general_polynomial h y]
  congr 1; funext k
  have hbit : (anfMask h).val.testBit k.val = anfCoeffBit h k :=
    testBit_sum_ite_two_pow (anfCoeffBit h) k
  rw [hbit, Bool.and_comm]

/-- Circuit on `q + G + (K + (G - 1))` wires (`K = 2^q`, `G = 2^K`) computing all `G = 2^(2^q)`
Boolean functions on `q` variables into wires `q .. q + G - 1` while restoring all
`K + (G - 1)` scratch wires back to `0`. -/
noncomputable def allBoolFuncsCircuit (q : ℕ) :
    Circuit (q + 2 ^ (2 ^ q) + (2 ^ q + (2 ^ (2 ^ q) - 1))) :=
  let K := 2 ^ q
  let G := 2 ^ K
  let N := q + G + (K + (G - 1))
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hKG : K ≤ G := le_of_lt Nat.lt_two_pow_self
  have hG1 : 1 ≤ G := by omega
  let eMon : Fin (q + K + (K - 1)) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < q then ⟨i.val, by omega⟩
      else ⟨q + G + (i.val - q), by have := i.isLt; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let CmonQ := Circuit.mapWires eMon (monomialCircuit q)
  let fanOne : Fin K → Circuit N := fun k =>
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    let e : Fin (1 + 2 ^ k.val) ↪ Fin N :=
      finEmb (fun i =>
        if h : i.val = 0 then ⟨q + G + k.val, by have := k.isLt; omega⟩
        else ⟨q + G + K + (2 ^ k.val - 1) + (i.val - 1), by have := i.isLt; omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    Circuit.mapWires e (fanoutCircuit (2 ^ k.val))
  let CfanQ : Circuit N := (List.finRange K).flatMap fanOne
  let stepLayer : Fin K → Circuit N := fun k =>
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    let L1 : Circuit N := (List.finRange (2 ^ k.val)).map fun r =>
      have hr := r.isLt
      cnotGate ⟨q + r.val, by omega⟩ ⟨q + 2 ^ k.val + r.val, by omega⟩
        (fin_ne' (by dsimp; omega))
    let L2 : Circuit N := (List.finRange (2 ^ k.val)).map fun r =>
      have hr := r.isLt
      cnotGate ⟨q + G + K + (2 ^ k.val - 1) + r.val, by omega⟩
        ⟨q + 2 ^ k.val + r.val, by omega⟩
        (fin_ne' (by dsimp; omega))
    L1 ++ L2
  let Cbuild : Circuit N := (List.finRange K).flatMap stepLayer
  CmonQ ++ CfanQ ++ Cbuild ++ CfanQ ++ CmonQ.reverse

/-- `allBoolFuncsCircuit q` uses only gates from `nctGateSet`. -/
theorem isOver_allBoolFuncsCircuit (q : ℕ) :
    Circuit.IsOver nctGateSet (allBoolFuncsCircuit q) := by
  unfold allBoolFuncsCircuit
  dsimp only
  refine isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_mapWires _ (isOver_monomialCircuit q))
      (isOver_flatMap _ _ fun _ _ => isOver_mapWires _ (isOver_fanoutCircuit _)))
      (isOver_flatMap _ _ fun _ _ => isOver_append ?_ ?_))
      (isOver_flatMap _ _ fun _ _ => isOver_mapWires _ (isOver_fanoutCircuit _)))
    (isOver_reverse (isOver_mapWires _ (isOver_monomialCircuit q)))
  · intro g hg; rcases List.mem_map.mp hg with ⟨r, _, rfl⟩; exact cnotGate_mem_nctGateSet _ _ _
  · intro g hg; rcases List.mem_map.mp hg with ⟨r, _, rfl⟩; exact cnotGate_mem_nctGateSet _ _ _

/-- Size and depth bounds for `allBoolFuncsCircuit q`:
size `≤ 16 * 2^(2^q)` and depth `≤ 16 * 2^q + 8`. -/
theorem allBoolFuncsCircuit_resources (q : ℕ) :
    (allBoolFuncsCircuit q).length ≤ 16 * 2 ^ (2 ^ q) ∧
    circuitDepth (allBoolFuncsCircuit q) ≤ 16 * 2 ^ q + 8 := by
  have hsum_pow : ∀ m : ℕ, ((List.finRange m).map fun k : Fin m => 2 ^ k.val).sum = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map]
      simp only [Function.comp_def, Fin.val_castSucc, List.map_singleton, List.sum_singleton,
        Fin.val_last, ih]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
  unfold allBoolFuncsCircuit
  dsimp only
  let K := 2 ^ q
  let G := 2 ^ K
  let N := q + G + (K + (G - 1))
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hqK : q ≤ K := le_of_lt Nat.lt_two_pow_self
  have hKG : K ≤ G := le_of_lt Nat.lt_two_pow_self
  have hG1 : 1 ≤ G := by omega
  set eMon : Fin (q + K + (K - 1)) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < q then ⟨i.val, by dsimp only [N]; omega⟩
      else ⟨q + G + (i.val - q), by have := i.isLt; dsimp only [N]; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  set CmonQ := Circuit.mapWires eMon (monomialCircuit q)
  set fanOne : Fin K → Circuit N := fun k =>
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    let e : Fin (1 + 2 ^ k.val) ↪ Fin N :=
      finEmb (fun i =>
        if h : i.val = 0 then ⟨q + G + k.val, by have := k.isLt; dsimp only [N]; omega⟩
        else ⟨q + G + K + (2 ^ k.val - 1) + (i.val - 1),
          by have := i.isLt; dsimp only [N]; omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    Circuit.mapWires e (fanoutCircuit (2 ^ k.val))
  set CfanQ : Circuit N := (List.finRange K).flatMap fanOne
  set stepLayer : Fin K → Circuit N := fun k =>
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    let L1 : Circuit N := (List.finRange (2 ^ k.val)).map fun r =>
      have hr := r.isLt
      cnotGate ⟨q + r.val, by dsimp only [N]; omega⟩
        ⟨q + 2 ^ k.val + r.val, by dsimp only [N]; omega⟩ (fin_ne' (by dsimp; omega))
    let L2 : Circuit N := (List.finRange (2 ^ k.val)).map fun r =>
      have hr := r.isLt
      cnotGate ⟨q + G + K + (2 ^ k.val - 1) + r.val, by dsimp only [N]; omega⟩
        ⟨q + 2 ^ k.val + r.val, by dsimp only [N]; omega⟩ (fin_ne' (by dsimp; omega))
    L1 ++ L2
  set Cbuild : Circuit N := (List.finRange K).flatMap stepLayer
  have hLenMon : CmonQ.length ≤ 5 * K := by
    simpa [CmonQ, Circuit.mapWires] using (monomialCircuit_resources q).1
  have hDepMon : circuitDepth CmonQ ≤ 5 * q + 3 := by
    rw [circuitDepth_mapWires]; exact (monomialCircuit_resources q).2
  have hLenFan : CfanQ.length ≤ 2 * (G - 1) := by
    rw [List.length_flatMap]
    calc ((List.finRange K).map fun k => (fanOne k).length).sum
        ≤ ((List.finRange K).map fun k : Fin K => 2 * 2 ^ k.val).sum := by
          refine List.sum_le_sum fun k _ => ?_
          simpa [fanOne, Circuit.mapWires] using (fanoutCircuit_resources (2 ^ k.val)).1
      _ = 2 * ((List.finRange K).map fun k : Fin K => 2 ^ k.val).sum := by
          rw [← List.sum_map_mul_left]
      _ = 2 * (G - 1) := by rw [hsum_pow K]
  have hLenBuild : Cbuild.length = 2 * (G - 1) := by
    dsimp only [Cbuild]
    rw [List.length_flatMap]
    have heq : ((List.finRange K).map fun k => (stepLayer k).length) =
        (List.finRange K).map fun k : Fin K => 2 * 2 ^ k.val := by
      refine List.map_congr_left fun k _ => ?_
      simp [stepLayer]; ring
    rw [heq, List.sum_map_mul_left, hsum_pow K]
  have hDepFan : circuitDepth CfanQ ≤ 2 * K + 1 := by
    refine circuitDepth_flatMap_le_of_pairwise_disjoint (List.finRange K) fanOne ?_ ?_
    · intro k _
      have hd : circuitDepth (fanOne k) ≤ 2 * Nat.clog 2 (2 ^ k.val) + 1 := by
        dsimp only [fanOne]
        rw [circuitDepth_mapWires]
        exact (fanoutCircuit_resources (2 ^ k.val)).2
      rw [Nat.clog_pow 2 k.val (by omega)] at hd
      have := k.isLt; omega
    · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_finRange K)
      intro a b _ _ hab
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro w hwa hwb
      have hmem : ∀ k : Fin K, w ∈ circuitWires (fanOne k) →
          w.val = q + G + k.val ∨
            (q + G + K + (2 ^ k.val - 1) ≤ w.val ∧
              w.val < q + G + K + (2 ^ (k.val + 1) - 1)) := by
        intro k hwk
        rcases mem_circuitWires.mp hwk with ⟨g, hg, hwg⟩
        rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
        rw [wireSet_mapWires] at hwg
        rcases Finset.mem_map.mp hwg with ⟨i, _, rfl⟩
        rw [finEmb_apply]
        have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
        have hpow2 : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by ring
        have hi := i.isLt
        by_cases hi0 : i.val = 0
        · left; simp [hi0]
        · right; simp only [hi0, ↓reduceDIte]; omega
      have ha_lt : a.val < b.val := hab
      have hpow_ab : 2 ^ (a.val + 1) ≤ 2 ^ b.val := Nat.pow_le_pow_right (by omega) ha_lt
      have h1a : 1 ≤ 2 ^ a.val := Nat.one_le_two_pow
      have h1b : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
      have h1a1 : 1 ≤ 2 ^ (a.val + 1) := Nat.one_le_two_pow
      rcases hmem a hwa with h1 | ⟨h1l, h1r⟩ <;> rcases hmem b hwb with h2 | ⟨h2l, h2r⟩
      · omega
      · have := a.isLt; omega
      · have := b.isLt; omega
      · omega
  have hDepStep : ∀ k : Fin K, circuitDepth (stepLayer k) ≤ 2 := by
    intro k
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    have hmap_dep : ∀ (f : Fin (2 ^ k.val) → PlacedGate N),
        (∀ r, (f r).1 ≥ 1) →
        (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (wireSet (f r₁)) (wireSet (f r₂))) →
        circuitDepth ((List.finRange (2 ^ k.val)).map f) ≤ 1 := by
      intro f hpos hdisj
      have hflat : (List.finRange (2 ^ k.val)).map f =
          (List.finRange (2 ^ k.val)).flatMap fun r => [f r] := by
        induction (List.finRange (2 ^ k.val)) with
        | nil => rfl
        | cons a l ih => simp [ih]
      rw [hflat]
      refine circuitDepth_flatMap_le_of_pairwise_disjoint _ _ (fun r _ =>
        le_of_eq (circuitDepth_singleton (f r) (hpos r))) ?_
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (2 ^ k.val))
      intro r₁ r₂ _ _ hne
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro w h1 h2
      rcases mem_circuitWires.mp h1 with ⟨g₁, hg₁, hw1⟩
      rcases mem_circuitWires.mp h2 with ⟨g₂, hg₂, hw2⟩
      rw [List.mem_singleton] at hg₁ hg₂; subst hg₁; subst hg₂
      exact Finset.disjoint_left.mp (hdisj r₁ r₂ hne) hw1 hw2
    have hL1 : circuitDepth ((List.finRange (2 ^ k.val)).map fun r =>
        cnotGate (N := N) ⟨q + r.val, by have := r.isLt; dsimp only [N]; omega⟩
          ⟨q + 2 ^ k.val + r.val, by have := r.isLt; dsimp only [N]; omega⟩
          (fin_ne' (by dsimp; omega))) ≤ 1 := by
      refine hmap_dep _ (fun _ => by simp) fun r₁ r₂ hne => ?_
      rw [wireSet_cnotGate, wireSet_cnotGate, Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hr1 := r₁.isLt; have hr2 := r₂.isLt
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        (have hv := congrArg Fin.val h; dsimp at hv; exact hne (Fin.ext (by omega)))
    have hL2 : circuitDepth ((List.finRange (2 ^ k.val)).map fun r =>
        cnotGate (N := N)
          ⟨q + G + K + (2 ^ k.val - 1) + r.val, by have := r.isLt; dsimp only [N]; omega⟩
          ⟨q + 2 ^ k.val + r.val, by have := r.isLt; dsimp only [N]; omega⟩
          (fin_ne' (by dsimp; omega))) ≤ 1 := by
      refine hmap_dep _ (fun _ => by simp) fun r₁ r₂ hne => ?_
      rw [wireSet_cnotGate, wireSet_cnotGate, Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hr1 := r₁.isLt; have hr2 := r₂.isLt
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        (have hv := congrArg Fin.val h; dsimp at hv; exact hne (Fin.ext (by omega)))
    dsimp only [stepLayer]
    exact (circuitDepth_append_le _ _).trans (by omega)
  have hDepBuild : circuitDepth Cbuild ≤ 2 * K := by
    refine (circuitDepth_flatMap_le_sum (List.finRange K) stepLayer).trans ?_
    calc ((List.finRange K).map fun k => circuitDepth (stepLayer k)).sum
        ≤ ((List.finRange K).map fun _ : Fin K => 2).sum :=
          List.sum_le_sum fun k _ => hDepStep k
      _ = 2 * K := by simp [Nat.mul_comm]
  have hDepMonRev : circuitDepth CmonQ.reverse = circuitDepth CmonQ :=
    circuitDepth_reverse CmonQ
      (arity_pos_of_isOver_nct (isOver_mapWires eMon (isOver_monomialCircuit q)))
  constructor
  · simp only [List.length_append, List.length_reverse]
    change CmonQ.length + CfanQ.length + Cbuild.length + CfanQ.length + CmonQ.length ≤ 16 * G
    omega
  · have d1 := circuitDepth_append_le (CmonQ ++ CfanQ ++ Cbuild ++ CfanQ) CmonQ.reverse
    have d2 := circuitDepth_append_le (CmonQ ++ CfanQ ++ Cbuild) CfanQ
    have d3 := circuitDepth_append_le (CmonQ ++ CfanQ) Cbuild
    have d4 := circuitDepth_append_le CmonQ CfanQ
    change circuitDepth (CmonQ ++ CfanQ ++ Cbuild ++ CfanQ ++ CmonQ.reverse) ≤ 16 * K + 8
    omega

/-- Exact classical action of `allBoolFuncsCircuit q`:
given input `y` on `0 .. q - 1` and `false` on all `G + K + (G - 1)` remaining wires,
outputs `evalAnfMask q m y` on wire `q + m` (`m < G`) and restores all scratch wires to `false`. -/
theorem eval_allBoolFuncsCircuit (q : ℕ)
    (w : Fin (q + 2 ^ (2 ^ q) + (2 ^ q + (2 ^ (2 ^ q) - 1))) → Bool)
    (hzero : ∀ r : Fin (2 ^ (2 ^ q) + (2 ^ q + (2 ^ (2 ^ q) - 1))),
      w ⟨q + r.val, by have := r.isLt; omega⟩ = false) :
    Circuit.eval (allBoolFuncsCircuit q) (ket w) =
      ket (fun i =>
        if h1 : i.val < q then w i
        else if _ : i.val < q + 2 ^ (2 ^ q) then
          evalAnfMask q (i.val - q) (fun j => w ⟨j.val, by omega⟩)
        else false) := by
  unfold allBoolFuncsCircuit
  dsimp only
  let K := 2 ^ q
  let G := 2 ^ K
  let N := q + G + (K + (G - 1))
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hKG : K ≤ G := le_of_lt Nat.lt_two_pow_self
  have hG1 : 1 ≤ G := by omega
  let y : Fin q → Bool := fun j =>
    w ⟨j.val, by have := j.isLt; have := Nat.one_le_two_pow (n := 2 ^ q); omega⟩
  set eMon : Fin (q + K + (K - 1)) ↪ Fin N :=
    finEmb (fun i =>
      if h : i.val < q then ⟨i.val, by dsimp only [N]; omega⟩
      else ⟨q + G + (i.val - q), by have := i.isLt; dsimp only [N]; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  set CmonQ := Circuit.mapWires eMon (monomialCircuit q)
  set fanOne : Fin K → Circuit N := fun k =>
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    let e : Fin (1 + 2 ^ k.val) ↪ Fin N :=
      finEmb (fun i =>
        if h : i.val = 0 then ⟨q + G + k.val, by have := k.isLt; dsimp only [N]; omega⟩
        else ⟨q + G + K + (2 ^ k.val - 1) + (i.val - 1),
          by have := i.isLt; dsimp only [N]; omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    Circuit.mapWires e (fanoutCircuit (2 ^ k.val))
  set CfanQ : Circuit N := (List.finRange K).flatMap fanOne
  set stepLayer : Fin K → Circuit N := fun k =>
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    let L1 : Circuit N := (List.finRange (2 ^ k.val)).map fun r =>
      have hr := r.isLt
      cnotGate ⟨q + r.val, by dsimp only [N]; omega⟩
        ⟨q + 2 ^ k.val + r.val, by dsimp only [N]; omega⟩ (fin_ne' (by dsimp; omega))
    let L2 : Circuit N := (List.finRange (2 ^ k.val)).map fun r =>
      have hr := r.isLt
      cnotGate ⟨q + G + K + (2 ^ k.val - 1) + r.val, by dsimp only [N]; omega⟩
        ⟨q + 2 ^ k.val + r.val, by dsimp only [N]; omega⟩ (fin_ne' (by dsimp; omega))
    L1 ++ L2
  set Cbuild : Circuit N := (List.finRange K).flatMap stepLayer
  -- Step 1: CmonQ on any state agreeing with `w` on `0..q-1` and `false` on `q+G..N-1`.
  have hMonAct : ∀ (u : Fin N → Bool),
      (∀ j : Fin q, u ⟨j.val, by dsimp only [N]; omega⟩ = y j) →
      (∀ r : Fin (K + (G - 1)),
        u ⟨q + G + r.val, by have := r.isLt; dsimp only [N]; omega⟩ = false) →
      Circuit.eval CmonQ (ket u) =
        ket (fun i =>
          if h1 : i.val < q + G then u i
          else if h2 : i.val < q + G + K then monomialBit q y (i.val - (q + G))
          else false) := by
    intro u huy huanc
    have hsub := eval_monomialCircuit q (u ∘ eMon)
      (fun m => by
        have he : eMon ⟨q + m.val, by omega⟩ = ⟨q + G + m.val, by dsimp only [N]; omega⟩ := by
          ext; dsimp only [eMon]; rw [finEmb_apply]; dsimp
          split_ifs <;> (dsimp; omega)
        simp only [Function.comp_apply, he]
        exact huanc ⟨m.val, by have := m.isLt; omega⟩)
      (fun a => by
        have he : eMon ⟨q + K + a.val, by have := a.isLt; omega⟩ =
            ⟨q + G + K + a.val, by have := a.isLt; dsimp only [N]; omega⟩ := by
          ext; dsimp only [eMon]; rw [finEmb_apply]; dsimp
          split_ifs <;> (dsimp; omega)
        change u (eMon ⟨q + K + a.val, by have := a.isLt; omega⟩) = false
        rw [he]
        have := huanc ⟨K + a.val, by have := a.isLt; omega⟩
        convert this using 2; ext; dsimp; omega)
    rw [eval_mapWires_ket eMon (monomialCircuit q) u _ hsub]
    congr 1; funext i
    by_cases h1 : i.val < q
    · have hie : i = eMon ⟨i.val, by omega⟩ := by
        ext; dsimp only [eMon]; rw [finEmb_apply]; dsimp; rw [dite_eq_left h1]
      rw [dite_eq_left (show i.val < q + G by omega)]
      conv_lhs => rw [hie]; rw [glue_apply_emb]
      rw [dite_eq_left h1, Function.comp_apply, ← hie]
    · by_cases h2 : i.val < q + G
      · have hnot : ∀ j, eMon j ≠ i := fun j hj => by
          have hv := congrArg Fin.val hj
          dsimp only [eMon] at hv; rw [finEmb_apply] at hv
          split_ifs at hv <;> (dsimp at hv; omega)
        rw [glue_of_not eMon _ u hnot, dite_eq_left h2]
      · by_cases h3 : i.val < q + G + K
        · have hie : i = eMon ⟨q + (i.val - (q + G)), by omega⟩ := by
            ext; dsimp only [eMon]; rw [finEmb_apply]; dsimp; split_ifs <;> (dsimp; omega)
          rw [dite_eq_right h2, dite_eq_left h3]
          conv_lhs => rw [hie]; rw [glue_apply_emb]
          rw [dite_eq_right (show ¬ (q + (i.val - (q + G)) < q) by omega),
            ite_eq_left (show q + (i.val - (q + G)) < q + K by omega)]
          congr 1
          · funext j
            have hej : eMon ⟨j.val, by omega⟩ = ⟨j.val, by dsimp only [N]; omega⟩ := by
              ext; dsimp only [eMon]; rw [finEmb_apply]; dsimp; rw [dite_eq_left j.isLt]
            simp only [Function.comp_apply, hej, huy j]
          · dsimp; omega
        · by_cases h4 : i.val < q + G + K + (K - 1)
          · have hie : i = eMon ⟨q + (i.val - (q + G)), by omega⟩ := by
              ext; dsimp only [eMon]; rw [finEmb_apply]; dsimp; split_ifs <;> (dsimp; omega)
            rw [dite_eq_right h2, dite_eq_right h3]
            conv_lhs => rw [hie]; rw [glue_apply_emb]
            rw [dite_eq_right (show ¬ (q + (i.val - (q + G)) < q) by omega),
              ite_eq_right (show ¬ (q + (i.val - (q + G)) < q + K) by omega)]
          · have hnot : ∀ j, eMon j ≠ i := fun j hj => by
              have hv := congrArg Fin.val hj
              dsimp only [eMon] at hv; rw [finEmb_apply] at hv
              have := j.isLt
              split_ifs at hv <;> (dsimp at hv; omega)
            rw [glue_of_not eMon _ u hnot, dite_eq_right h2, dite_eq_right h3]
            have := huanc ⟨i.val - (q + G), by have := i.isLt; dsimp only [N] at this; omega⟩
            convert this using 2; ext; dsimp; omega
  -- Step 2: CfanQ action.
  have hFanOne : ∀ k : Fin K, ComputesClassical (fanOne k)
      (fun z i =>
        if q + G + K + (2 ^ k.val - 1) ≤ i.val ∧ i.val < q + G + K + (2 ^ (k.val + 1) - 1) then
          xor (z i) (z ⟨q + G + k.val, by have := k.isLt; dsimp only [N]; omega⟩)
        else z i) := by
    intro k
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
    have h1k : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    have hpow2 : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by ring
    let e : Fin (1 + 2 ^ k.val) ↪ Fin N :=
      finEmb (fun i =>
        if h : i.val = 0 then ⟨q + G + k.val, by have := k.isLt; dsimp only [N]; omega⟩
        else ⟨q + G + K + (2 ^ k.val - 1) + (i.val - 1),
          by have := i.isLt; dsimp only [N]; omega⟩) (by
        intro a b hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
    rw [computesClassical_iff]; intro z
    have hmap := (computesClassical_mapWires e (computesClassical_fanoutCircuit (2 ^ k.val))).eval z
    change Circuit.eval (fanOne k) (ket z) = _
    rw [hmap]; congr 1; funext i
    have he0 : e ⟨0, by omega⟩ = ⟨q + G + k.val, by have := k.isLt; dsimp only [N]; omega⟩ := by
      ext; dsimp only [e]; rw [finEmb_apply]; simp
    by_cases hi : q + G + K + (2 ^ k.val - 1) ≤ i.val ∧ i.val < q + G + K + (2 ^ (k.val + 1) - 1)
    · have hie : i = e ⟨i.val - (q + G + K + (2 ^ k.val - 1)) + 1, by omega⟩ := by
        ext; dsimp only [e]; rw [finEmb_apply]; dsimp; omega
      rw [ite_eq_left hi]
      conv_lhs => rw [hie]; rw [glue_apply_emb]
      rw [ite_eq_right (show ¬ (⟨i.val - (q + G + K + (2 ^ k.val - 1)) + 1, by omega⟩ :
        Fin (1 + 2 ^ k.val)).val = 0 by dsimp; omega)]
      simp only [Function.comp_apply, he0]; rw [← hie]
    · simp only [hi, ↓reduceIte]
      by_cases hik : i = ⟨q + G + k.val, by have := k.isLt; dsimp only [N]; omega⟩
      · subst hik; rw [← he0, glue_apply_emb]; simp
      · refine glue_of_not e _ z fun j hj => ?_
        have hv := congrArg Fin.val hj
        dsimp only [e] at hv; rw [finEmb_apply] at hv
        split_ifs at hv
        · exact hik (Fin.ext (by dsimp at hv ⊢; omega))
        · have := j.isLt; dsimp at hv; exact hi ⟨by omega, by omega⟩
  have hFanAll : ComputesClassical CfanQ
      (fun z i =>
        if hi : q + G + K ≤ i.val then
          xor (z i) (z ⟨q + G + Nat.log 2 (i.val - (q + G + K) + 1), by
            have hlt : i.val - (q + G + K) + 1 < G := by
              have := i.isLt; dsimp only [N] at this; omega
            have hlg : Nat.log 2 (i.val - (q + G + K) + 1) < K :=
              (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
            dsimp only [N]; omega⟩)
        else z i) := by
    suffices hpref : ∀ (m : ℕ) (hm : m ≤ K),
        ComputesClassical ((List.finRange m).flatMap fun k => fanOne ⟨k.val, by omega⟩)
          (fun z i =>
            if hi : q + G + K ≤ i.val ∧ i.val < q + G + K + (2 ^ m - 1) then
              xor (z i) (z ⟨q + G + Nat.log 2 (i.val - (q + G + K) + 1), by
                have hlt : i.val - (q + G + K) + 1 < 2 ^ m := by
                  have := Nat.one_le_two_pow (n := m); omega
                have hlg : Nat.log 2 (i.val - (q + G + K) + 1) < m :=
                  (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
                dsimp only [N]; omega⟩)
            else z i) by
      rw [computesClassical_iff]; intro z
      have hcf : CfanQ = (List.finRange K).flatMap fun k => fanOne ⟨k.val, k.isLt⟩ := rfl
      rw [hcf, (hpref K le_rfl).eval z]; congr 1; funext i
      have hilt : i.val < q + G + K + (G - 1) := by have := i.isLt; dsimp only [N] at this; omega
      by_cases hi : q + G + K ≤ i.val
      · rw [dite_eq_left ⟨hi, hilt⟩, dite_eq_left hi]
      · rw [dite_eq_right (fun h => hi h.1), dite_eq_right hi]
    intro m hm
    induction m with
    | zero =>
      rw [computesClassical_iff]; intro z
      have : (fun i : Fin N =>
          if hi : q + G + K ≤ i.val ∧ i.val < q + G + K + (2 ^ 0 - 1) then
            xor (z i) (z ⟨q + G + Nat.log 2 (i.val - (q + G + K) + 1),
              by dsimp only [N]; omega⟩)
          else z i) = z := by
        funext i
        rw [dite_eq_right (by intro h; omega)]
      rw [this]; exact computesClassical_nil.eval z
    | succ m ih =>
      have hflat : ((List.finRange (m + 1)).flatMap fun k => fanOne ⟨k.val, by omega⟩) =
          ((List.finRange m).flatMap fun k => fanOne ⟨k.val, by omega⟩) ++
          fanOne ⟨m, by omega⟩ := by
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        congr 1; rw [List.flatMap_map]; rfl
      have hcomp := computesClassical_append (ih (by omega)) (hFanOne ⟨m, by omega⟩)
      rw [computesClassical_iff]; intro z
      rw [hflat, hcomp.eval z]; congr 1; funext i
      simp only [Function.comp_apply]
      have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      have hnot_src : ¬ (q + G + K ≤ q + G + m ∧ q + G + m < q + G + K + (2 ^ m - 1)) := by omega
      by_cases hband : q + G + K + (2 ^ m - 1) ≤ i.val ∧ i.val < q + G + K + (2 ^ (m + 1) - 1)
      · have hnot_prev : ¬ (q + G + K ≤ i.val ∧ i.val < q + G + K + (2 ^ m - 1)) := by omega
        have hin_new : q + G + K ≤ i.val ∧ i.val < q + G + K + (2 ^ (m + 1) - 1) := by omega
        have hlog : Nat.log 2 (i.val - (q + G + K) + 1) = m :=
          Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
        rw [ite_eq_left hband, dite_eq_right hnot_prev, dite_eq_right hnot_src,
          dite_eq_left hin_new]
        congr 1; congr 1; exact Fin.ext (by dsimp; rw [hlog])
      · simp only [hband, ↓reduceIte]
        by_cases hprev : q + G + K ≤ i.val ∧ i.val < q + G + K + (2 ^ m - 1)
        · have hin_new : q + G + K ≤ i.val ∧ i.val < q + G + K + (2 ^ (m + 1) - 1) := by omega
          simp only [hprev, hin_new]
        · have hnot_new : ¬ (q + G + K ≤ i.val ∧ i.val < q + G + K + (2 ^ (m + 1) - 1)) := by omega
          simp only [hprev, ↓reduceDIte, hnot_new]
  -- Step 3: CNOT-layer helper for `stepLayer k`.
  have hCnotLayer : ∀ (k : Fin K) (srcBase : ℕ)
      (hsrc : srcBase + 2 ^ k.val ≤ N)
      (hdisj : ∀ (r₁ r₂ : Fin (2 ^ k.val)), srcBase + r₁.val ≠ q + 2 ^ k.val + r₂.val),
      have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
        calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
      ComputesClassical
        ((List.finRange (2 ^ k.val)).map fun r =>
          cnotGate (N := N) ⟨srcBase + r.val, by have := r.isLt; omega⟩
            ⟨q + 2 ^ k.val + r.val, by have := r.isLt; dsimp only [N]; omega⟩
            (fin_ne' (by dsimp; exact hdisj r r)))
        (fun z i =>
          if hi : q + 2 ^ k.val ≤ i.val ∧ i.val < q + 2 ^ (k.val + 1) then
            xor (z i) (z ⟨srcBase + (i.val - (q + 2 ^ k.val)), by
              have : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by ring
              omega⟩)
          else z i) := by
    intro k srcBase hsrc hdisj
    have hpow : 2 ^ k.val + 2 ^ k.val ≤ G := by
      calc 2 ^ k.val + 2 ^ k.val = 2 ^ (k.val + 1) := by ring
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) k.isLt
    have hpow2 : 2 ^ (k.val + 1) = 2 ^ k.val + 2 ^ k.val := by ring
    suffices hlist : ∀ (l : List (Fin (2 ^ k.val))), l.Nodup →
        ComputesClassical
          (l.map fun r =>
            cnotGate (N := N) ⟨srcBase + r.val, by have := r.isLt; omega⟩
              ⟨q + 2 ^ k.val + r.val, by have := r.isLt; dsimp only [N]; omega⟩
              (fin_ne' (by dsimp; exact hdisj r r)))
          (fun z i =>
            if hi : q + 2 ^ k.val ≤ i.val ∧ i.val < q + 2 ^ (k.val + 1) then
              if (⟨i.val - (q + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈ l then
                xor (z i) (z ⟨srcBase + (i.val - (q + 2 ^ k.val)), by omega⟩)
              else z i
            else z i) by
      rw [computesClassical_iff]; intro z
      rw [(hlist (List.finRange (2 ^ k.val)) (List.nodup_finRange _)).eval z]
      congr 1; funext i
      by_cases hi : q + 2 ^ k.val ≤ i.val ∧ i.val < q + 2 ^ (k.val + 1)
      · simp only [hi, List.mem_finRange, ↓reduceIte]
      · simp only [hi, ↓reduceDIte]
    intro l hl
    induction l with
    | nil =>
      rw [computesClassical_iff]; intro z
      have : (fun i : Fin N =>
          if hi : q + 2 ^ k.val ≤ i.val ∧ i.val < q + 2 ^ (k.val + 1) then
            if (⟨i.val - (q + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈
                ([] : List (Fin (2 ^ k.val)))
            then xor (z i) (z ⟨srcBase + (i.val - (q + 2 ^ k.val)), by omega⟩) else z i
          else z i) = z := by
        funext i; by_cases hi : q + 2 ^ k.val ≤ i.val ∧ i.val < q + 2 ^ (k.val + 1) <;> simp [hi]
      rw [this]; exact computesClassical_nil.eval z
    | cons a l ih =>
      obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
      have h1 := computesClassical_cnotGate (N := N)
        ⟨srcBase + a.val, by have := a.isLt; omega⟩
        ⟨q + 2 ^ k.val + a.val, by have := a.isLt; dsimp only [N]; omega⟩
        (fin_ne' (by dsimp; exact hdisj a a))
      have hcomp := computesClassical_append h1 (ih hl')
      rw [computesClassical_iff]; intro z
      rw [List.map_cons, ← List.singleton_append, hcomp.eval z]
      congr 1; funext i
      simp only [Function.comp_apply]
      by_cases hi : q + 2 ^ k.val ≤ i.val ∧ i.val < q + 2 ^ (k.val + 1)
      · rw [dite_eq_left hi, dite_eq_left hi]
        by_cases hia : i = ⟨q + 2 ^ k.val + a.val, by have := a.isLt; dsimp only [N]; omega⟩
        · have hiv : i.val = q + 2 ^ k.val + a.val := congrArg Fin.val hia
          have hfin : (⟨i.val - (q + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) = a :=
            Fin.ext (by dsimp; omega)
          simp only [hfin, ha, ↓reduceIte, List.mem_cons_self]
          conv_lhs => rw [hia]; rw [Function.update_self]
          congr 1
          · exact congrArg z hia.symm
          · congr 1; ext; dsimp; omega
        · rw [Function.update_of_ne hia]
          have hne_idx : (⟨i.val - (q + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ≠ a := by
            intro h; apply hia; ext; dsimp; have := congrArg Fin.val h; dsimp at this; omega
          by_cases hmem : (⟨i.val - (q + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈ l
          · have hmem' : (⟨i.val - (q + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈ a :: l :=
              List.mem_cons_of_mem a hmem
            have hne_src : (⟨srcBase + (i.val - (q + 2 ^ k.val)), by omega⟩ : Fin N) ≠
                ⟨q + 2 ^ k.val + a.val, by have := a.isLt; dsimp only [N]; omega⟩ :=
              fin_ne' (by dsimp; exact hdisj ⟨i.val - (q + 2 ^ k.val), by omega⟩ a)
            simp only [hmem, hmem', ↓reduceIte, Function.update_of_ne hne_src]
          · have hnot' : ¬ (⟨i.val - (q + 2 ^ k.val), by omega⟩ : Fin (2 ^ k.val)) ∈ a :: l := by
              intro h; rcases List.mem_cons.mp h with h1 | h2
              · exact hne_idx h1
              · exact hmem h2
            simp only [hmem, hnot', ↓reduceIte]
      · simp only [hi, ↓reduceDIte]
        have hia : i ≠ ⟨q + 2 ^ k.val + a.val, by have := a.isLt; dsimp only [N]; omega⟩ := by
          intro h; rw [h] at hi; dsimp at hi; have := a.isLt; omega
        exact Function.update_of_ne hia _ _
  -- Step 4: Trace the state through all 5 stages.
  let state : (m : ℕ) → m ≤ K → Fin N → Bool := fun m hm i =>
    if h1 : i.val < q then w i
    else if h2 : i.val < q + 2 ^ m then evalAnfMask q (i.val - q) y
    else if h3 : i.val < q + G then false
    else if h4 : i.val < q + G + K then monomialBit q y (i.val - (q + G))
    else monomialBit q y (Nat.log 2 (i.val - (q + G + K) + 1))
  have hStep0 : Circuit.eval (CmonQ ++ CfanQ) (ket w) = ket (state 0 (Nat.zero_le K)) := by
    rw [Circuit.eval_append, hMonAct w (fun _ => rfl) (fun r => by
      have := hzero ⟨G + r.val, by have := r.isLt; dsimp only [K, G] at *; omega⟩
      convert this using 2; ext; dsimp; omega), hFanAll.eval _]
    congr 1; funext i
    by_cases h1 : i.val < q
    · simp [state, h1, show ¬ (q + G + K ≤ i.val) by omega, show i.val < q + G by omega]
    · by_cases h2 : i.val < q + G
      · have hw0 : w i = false := by
          have := hzero ⟨i.val - q, by dsimp only [K, G] at *; omega⟩
          convert this using 2; ext; dsimp; omega
        by_cases h20 : i.val < q + 2 ^ 0
        · have hiq : i.val - q = 0 := by omega
          simp only [state, h1, h2, h20, ↓reduceDIte, show ¬ (q + G + K ≤ i.val) by omega,
            hw0, hiq, evalAnfMask_zero]
        · simp only [state, h1, h2, h20, ↓reduceDIte, show ¬ (q + G + K ≤ i.val) by omega, hw0]
      · by_cases h3 : i.val < q + G + K
        · simp only [state, h1, h2, h3, ↓reduceDIte, show ¬ (q + G + K ≤ i.val) by omega,
            show ¬ (i.val < q + 2 ^ 0) by omega]
        · have hge : q + G + K ≤ i.val := by omega
          have hlt : i.val - (q + G + K) + 1 < G := by
            have := i.isLt; dsimp only [N] at this; omega
          have hlg : Nat.log 2 (i.val - (q + G + K) + 1) < K :=
            (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
          simp only [h1, h2, h3, hge, ↓reduceDIte, state, show ¬ (i.val < q + 2 ^ 0) by omega,
            show ¬ (q + G + Nat.log 2 (i.val - (q + G + K) + 1) < q + G) by omega,
            show q + G + Nat.log 2 (i.val - (q + G + K) + 1) < q + G + K by omega, Bool.false_xor]
          congr 1; omega
  have hBuildStep : ∀ (m : ℕ) (hm : m ≤ K),
      Circuit.eval ((List.finRange m).flatMap fun k => stepLayer ⟨k.val, by omega⟩)
        (ket (state 0 (Nat.zero_le K))) = ket (state m hm) := by
    intro m hm
    induction m with
    | zero => simp [Circuit.eval_nil]
    | succ m ih =>
      have hflat : ((List.finRange (m + 1)).flatMap fun k => stepLayer ⟨k.val, by omega⟩) =
          ((List.finRange m).flatMap fun k => stepLayer ⟨k.val, by omega⟩) ++
          stepLayer ⟨m, by omega⟩ := by
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        congr 1; rw [List.flatMap_map]; rfl
      have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow : 2 ^ m + 2 ^ m ≤ G := by
        calc 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by ring
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hm
      have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      have hL1 := hCnotLayer ⟨m, by omega⟩ q (by dsimp only [N]; omega)
        (fun r₁ r₂ h => by have := r₁.isLt; omega)
      have hL2 := hCnotLayer ⟨m, by omega⟩ (q + G + K + (2 ^ m - 1)) (by dsimp only [N]; omega)
        (fun r₁ r₂ h => by have := r₁.isLt; have := r₂.isLt; dsimp at *; omega)
      rw [hflat, Circuit.eval_append, ih (by omega)]
      change Circuit.eval (_ ++ _) _ = _
      rw [Circuit.eval_append, hL1.eval _, hL2.eval _]
      congr 1; funext i
      by_cases hband : q + 2 ^ m ≤ i.val ∧ i.val < q + 2 ^ (m + 1)
      · simp only [hband, and_self, ↓reduceDIte]
        have hnot1 : ¬ (q + 2 ^ m ≤ q + (i.val - (q + 2 ^ m)) ∧
            q + (i.val - (q + 2 ^ m)) < q + 2 ^ (m + 1)) := by omega
        have hnot2 : ¬ (q + 2 ^ m ≤ q + G + K + (2 ^ m - 1) + (i.val - (q + 2 ^ m)) ∧
            q + G + K + (2 ^ m - 1) + (i.val - (q + 2 ^ m)) < q + 2 ^ (m + 1)) := by omega
        simp only [hnot2, ↓reduceDIte]
        have hst_i : state m (by omega) i = false := by
          simp [state, show ¬ i.val < q by omega, show ¬ i.val < q + 2 ^ m by omega,
            show i.val < q + G by omega]
        have hst_prev : state m (by omega) ⟨q + (i.val - (q + 2 ^ m)), by dsimp only [N]; omega⟩ =
            evalAnfMask q (i.val - (q + 2 ^ m)) y := by
          simp only [state, show ¬ (q + (i.val - (q + 2 ^ m)) < q) by omega,
            show q + (i.val - (q + 2 ^ m)) < q + 2 ^ m by omega, ↓reduceDIte]
          congr 1; omega
        have hst_copy : state m (by omega)
            ⟨q + G + K + (2 ^ m - 1) + (i.val - (q + 2 ^ m)), by dsimp only [N]; omega⟩ =
            monomialBit q y m := by
          have hlog : Nat.log 2 (q + G + K + (2 ^ m - 1) + (i.val - (q + 2 ^ m)) -
              (q + G + K) + 1) = m :=
            Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
          simp only [state,
            show ¬ (q + G + K + (2 ^ m - 1) + (i.val - (q + 2 ^ m)) < q) by omega,
            show ¬ (q + G + K + (2 ^ m - 1) + (i.val - (q + 2 ^ m)) < q + 2 ^ m) by omega,
            show ¬ (q + G + K + (2 ^ m - 1) + (i.val - (q + 2 ^ m)) < q + G) by omega,
            show ¬ (q + G + K + (2 ^ m - 1) + (i.val - (q + 2 ^ m)) < q + G + K) by omega,
            ↓reduceDIte, hlog]
        rw [hst_i, Bool.false_xor, hst_prev, hst_copy]
        simp only [state, show ¬ i.val < q by omega, show i.val < q + 2 ^ (m + 1) by omega,
          ↓reduceDIte]
        have hsub : i.val - q = 2 ^ m + (i.val - (q + 2 ^ m)) := by omega
        rw [hsub, evalAnfMask_two_pow_add (by omega) (by omega) y]
      · simp only [hband, ↓reduceDIte]
        by_cases h1 : i.val < q
        · simp [state, h1]
        · by_cases h2 : i.val < q + 2 ^ m
          · simp [state, h1, h2, show i.val < q + 2 ^ (m + 1) by omega]
          · simp [state, h1, h2, show ¬ (i.val < q + 2 ^ (m + 1)) by omega]
  let wFinal : Fin N → Bool := fun i =>
    if h1 : i.val < q then w i
    else if h2 : i.val < q + G then evalAnfMask q (i.val - q) y
    else false
  have hAfterFanBack : Circuit.eval (CmonQ ++ CfanQ ++ Cbuild ++ CfanQ) (ket w) =
      Circuit.eval CmonQ (ket wFinal) := by
    rw [Circuit.eval_append, Circuit.eval_append, hStep0]
    have hcb : Cbuild = (List.finRange K).flatMap fun k => stepLayer ⟨k.val, k.isLt⟩ := rfl
    rw [hcb, hBuildStep K le_rfl, hFanAll.eval _]
    rw [hMonAct wFinal (fun j => by simp [wFinal, j.isLt, y]) (fun r => by
      simp [wFinal, show ¬ (q + G + r.val < q) by omega,
        show ¬ (q + G + r.val < q + G) by omega])]
    congr 1; funext i
    by_cases h1 : i.val < q
    · simp [state, wFinal, h1, show ¬ (q + G + K ≤ i.val) by omega, show i.val < q + G by omega]
    · by_cases h2 : i.val < q + G
      · simp only [state, wFinal, h1, h2, ↓reduceDIte, show ¬ (q + G + K ≤ i.val) by omega,
          show i.val < q + 2 ^ K by exact h2]
      · by_cases h3 : i.val < q + G + K
        · simp only [state, h1, h2, h3, ↓reduceDIte, show ¬ (q + G + K ≤ i.val) by omega,
            show ¬ (i.val < q + 2 ^ K) by exact h2]
        · have hge : q + G + K ≤ i.val := by omega
          have hlt : i.val - (q + G + K) + 1 < G := by
            have := i.isLt; dsimp only [N] at this; omega
          have hlg : Nat.log 2 (i.val - (q + G + K) + 1) < K :=
            (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
          simp only [h1, h2, h3, hge, ↓reduceDIte, state,
            show ¬ (i.val < q + 2 ^ K) by exact h2,
            show ¬ (q + G + Nat.log 2 (i.val - (q + G + K) + 1) < q) by omega,
            show ¬ (q + G + Nat.log 2 (i.val - (q + G + K) + 1) < q + G) by omega,
            show ¬ (q + G + Nat.log 2 (i.val - (q + G + K) + 1) < q + 2 ^ K) by
              dsimp only [G]; omega,
            show q + G + Nat.log 2 (i.val - (q + G + K) + 1) < q + G + K by omega]
          have hsub : q + G + Nat.log 2 (i.val - (q + G + K) + 1) - (q + G) =
              Nat.log 2 (i.val - (q + G + K) + 1) := by omega
          rw [hsub, Bool.xor_self]
  rw [Circuit.eval_append, hAfterFanBack,
    eval_reverse_eval_of_isOver_nct (isOver_mapWires eMon (isOver_monomialCircuit q))]


end Papers.arxiv_2607_28402
