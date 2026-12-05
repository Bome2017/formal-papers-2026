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

public import Papers.arxiv_2606_24840.BlockDecomposition

/-!
# Greedy-with-Cap Inverse Expansion Definitions and Combinatorial Invariants

This module defines the greedy-with-cap inverse expansion of an arbitrary symplectic column
(`blockCap`, `capAt`, `greedyPickPairs`, `expPoolPairs`, `expPool`, `expCol`) corresponding to
`\eqref{exp}` and `\eqref{generalsymplectic}` of Olga Azenhas, *The inverse reduction map in the
quantum Littlewood-Richardson bijection* (`arXiv:2606.24840`), and proves all basic monotonicity,
parity, upper-bound, and prefix-saturation invariants under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

private theorem pairwise_lt_range'_one_exp (m : ℕ) :
    (List.range' 1 m).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega

/-! ### 1. Block capacity bounds and `capAt` -/

/-- The maximum number of free pairs' entries that may be inserted strictly before the `j`-th
paired block of `d` without triggering removal on that block: `start - 2 * prefixLen - len -
1`. -/
def SymplecticBlockDecomp.blockCap (d : SymplecticBlockDecomp) (j : Fin d.blocks.length) : ℕ :=
  d.blocks[j.1].start - 2 * d.prefixLen j.1 - d.blocks[j.1].len - 1

/-- Definitional formula for `SymplecticBlockDecomp.blockCap`. -/
theorem SymplecticBlockDecomp.blockCap_def (d : SymplecticBlockDecomp) (j : Fin d.blocks.length) :
    d.blockCap j = d.blocks[j.1].start - 2 * d.prefixLen j.1 - d.blocks[j.1].len - 1 := rfl

/-- When `d` is canonical and `d.toList` is symplectic, every `d.blockCap j` is even and adds
tightly to `2 * d.prefixLen j.1 + d.blocks[j.1].len + 1`. -/
theorem SymplecticBlockDecomp.blockCap_spec {d : SymplecticBlockDecomp} (hd : d.IsCanonical)
    (hsym : IsSymplecticCol d.toList) (j : Fin d.blocks.length) :
    2 * d.prefixLen j.1 + d.blocks[j.1].len + 1 + d.blockCap j = d.blocks[j.1].start ∧
      Even (d.blockCap j) := by
  have hge := block_start_ge_of_isCanonical_isSymplecticCol hd hsym j.isLt
  have hblk := hd.2.2.2.1 d.blocks[j.1] (List.getElem_mem j.isLt)
  rw [SymplecticBlockDecomp.blockCap_def]
  refine ⟨by omega, ?_⟩
  rcases hblk.2.1 with ⟨k, hk⟩
  rcases Nat.even_or_odd d.blocks[j.1].start with hs_even | ⟨m, hm⟩
  · exact absurd hs_even hblk.1
  · refine ⟨m - d.prefixLen j.1 - k, by omega⟩

/-- The cumulative insertion capacity `capAt a l u` at position `u`: the minimum of `l -
a.length` and `blockCap j` over all paired blocks `j` of `decomposeCol a` starting strictly
above `u`. -/
def capAt (a : List ℕ) (l u : ℕ) : ℕ :=
  let d := decomposeCol a
  (List.finRange d.blocks.length).foldl
    (fun acc j ↦ if u < d.blocks[j.1].start then min acc (d.blockCap j) else acc)
    (l - a.length)

/-- Definitional formula for `capAt`. -/
theorem capAt_def (a : List ℕ) (l u : ℕ) :
    capAt a l u =
      let d := decomposeCol a
      (List.finRange d.blocks.length).foldl
        (fun acc j ↦ if u < d.blocks[j.1].start then min acc (d.blockCap j) else acc)
        (l - a.length) := rfl

private theorem foldl_cap_step_le_init (a : List ℕ) (u : ℕ)
    (js : List (Fin (decomposeCol a).blocks.length)) (init : ℕ) :
    js.foldl (fun acc j ↦
      if u < (decomposeCol a).blocks[j.1].start then min acc ((decomposeCol a).blockCap j)
      else acc) init ≤ init := by
  induction js generalizing init with
  | nil => exact le_rfl
  | cons j js ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact (ih _).trans (min_le_left _ _)
    · exact ih init

/-- `capAt a l u ≤ l - a.length` for every `u`. -/
theorem capAt_le_sub (a : List ℕ) (l u : ℕ) : capAt a l u ≤ l - a.length :=
  foldl_cap_step_le_init a u _ (l - a.length)

private theorem foldl_cap_le_mem (a : List ℕ) (u : ℕ)
    (js : List (Fin (decomposeCol a).blocks.length)) (init : ℕ)
    {j : Fin (decomposeCol a).blocks.length} (hj : j ∈ js)
    (hu : u < (decomposeCol a).blocks[j.1].start) :
    js.foldl (fun acc k ↦
      if u < (decomposeCol a).blocks[k.1].start then min acc ((decomposeCol a).blockCap k)
      else acc) init ≤ (decomposeCol a).blockCap j := by
  induction js generalizing init with
  | nil => simp at hj
  | cons k js ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj'
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hu hn)]
      exact (foldl_cap_step_le_init a u js _).trans (min_le_right _ _)
    · exact ih _ hj'

/-- Whenever a paired block `j` starts strictly above `u`, `capAt a l u ≤ blockCap j`. -/
theorem capAt_le_blockCap (a : List ℕ) (l u : ℕ) (j : Fin (decomposeCol a).blocks.length)
    (hu : u < (decomposeCol a).blocks[j.1].start) :
    capAt a l u ≤ (decomposeCol a).blockCap j :=
  foldl_cap_le_mem a u _ (l - a.length) (List.mem_finRange j) hu

private theorem foldl_cap_eq_init_or_exists (a : List ℕ) (u : ℕ)
    (js : List (Fin (decomposeCol a).blocks.length)) (init : ℕ) :
    let res := js.foldl (fun acc j ↦
      if u < (decomposeCol a).blocks[j.1].start then min acc ((decomposeCol a).blockCap j)
      else acc) init
    res = init ∨ ∃ j ∈ js, u < (decomposeCol a).blocks[j.1].start ∧
      res = (decomposeCol a).blockCap j := by
  induction js generalizing init with
  | nil => left; rfl
  | cons j js ih =>
    simp only [List.foldl_cons]
    by_cases hu : u < (decomposeCol a).blocks[j.1].start
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hu hn)]
      rcases ih (min init ((decomposeCol a).blockCap j)) with h_init | ⟨k, hk, hku, hkeq⟩
      · by_cases hle : init ≤ (decomposeCol a).blockCap j
        · left; rw [h_init, min_eq_left hle]
        · right; refine ⟨j, by simp, hu, ?_⟩; rw [h_init, min_eq_right (le_of_not_ge hle)]
      · right; exact ⟨k, by simp [hk], hku, hkeq⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
      rcases ih init with h_init | ⟨k, hk, hku, hkeq⟩
      · left; exact h_init
      · right; exact ⟨k, by simp [hk], hku, hkeq⟩

/-- Either `capAt a l u = l - a.length` or `capAt a l u = (decomposeCol a).blockCap j` for some
block `j` starting strictly above `u`. -/
theorem capAt_eq_sub_or_exists_blockCap (a : List ℕ) (l u : ℕ) :
    capAt a l u = l - a.length ∨
      ∃ j : Fin (decomposeCol a).blocks.length,
        u < (decomposeCol a).blocks[j.1].start ∧ capAt a l u = (decomposeCol a).blockCap j := by
  simpa [capAt_def] using
    foldl_cap_eq_init_or_exists a u (List.finRange (decomposeCol a).blocks.length) (l - a.length)

private theorem foldl_cap_mono (a : List ℕ) {u v : ℕ} (huv : u ≤ v)
    (js : List (Fin (decomposeCol a).blocks.length)) {init₁ init₂ : ℕ} (hi : init₁ ≤ init₂) :
    js.foldl (fun acc j ↦
      if u < (decomposeCol a).blocks[j.1].start then min acc ((decomposeCol a).blockCap j)
      else acc) init₁ ≤
    js.foldl (fun acc j ↦
      if v < (decomposeCol a).blocks[j.1].start then min acc ((decomposeCol a).blockCap j)
      else acc) init₂ := by
  induction js generalizing init₁ init₂ with
  | nil => exact hi
  | cons j js ih =>
    simp only [List.foldl_cons]
    split_ifs with hu hv hv
    · exact ih (min_le_min hi le_rfl)
    · exact ih (le_trans (min_le_left _ _) hi)
    · exfalso; omega
    · exact ih hi

/-- `capAt a l` is monotonically non-decreasing in `u`. -/
theorem capAt_mono (a : List ℕ) (l : ℕ) : Monotone (capAt a l) :=
  fun _ _ huv ↦ foldl_cap_mono a huv _ le_rfl

/-- If `l - a.length` and every `blockCap` are even, then `capAt a l u` is even for every `u`. -/
theorem even_capAt {a : List ℕ} {l : ℕ} (hl : Even (l - a.length))
    (hcap : ∀ j : Fin (decomposeCol a).blocks.length, Even ((decomposeCol a).blockCap j))
    (u : ℕ) : Even (capAt a l u) := by
  rcases capAt_eq_sub_or_exists_blockCap a l u with h | ⟨j, _, h⟩
  · rw [h]; exact hl
  · rw [h]; exact hcap j

/-- Above all block starts, `capAt a l u = l - a.length`. -/
theorem capAt_eq_sub_of_ge_all (a : List ℕ) (l u : ℕ)
    (hge : ∀ j : Fin (decomposeCol a).blocks.length, (decomposeCol a).blocks[j.1].start ≤ u) :
    capAt a l u = l - a.length := by
  rcases capAt_eq_sub_or_exists_blockCap a l u with h | ⟨j, hlt, _⟩
  · exact h
  · exfalso; have := hge j; omega

/-! ### 2. Greedy pair selection and expansion column `expCol` -/

/-- Greedy pair selector: scans ordered pairs `p :: ps` with running picked count `acc`,
accepting `p` whenever `acc + 2 ≤ cap p.1`. -/
def greedyPickPairs (cap : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | p :: ps, acc =>
    if acc + 2 ≤ cap p.1 then
      p :: greedyPickPairs cap ps (acc + 2)
    else
      greedyPickPairs cap ps acc

/-- Definitional recursion for `greedyPickPairs`. -/
@[simp]
theorem greedyPickPairs_nil (cap : ℕ → ℕ) (acc : ℕ) : greedyPickPairs cap [] acc = [] := rfl

/-- Definitional step for `greedyPickPairs`. -/
theorem greedyPickPairs_cons (cap : ℕ → ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (acc : ℕ) :
    greedyPickPairs cap (p :: ps) acc =
      if acc + 2 ≤ cap p.1 then p :: greedyPickPairs cap ps (acc + 2)
      else greedyPickPairs cap ps acc := rfl

/-- `greedyPickPairs cap ps acc` is always a sublist of `ps`. -/
theorem greedyPickPairs_sublist (cap : ℕ → ℕ) (ps : List (ℕ × ℕ)) (acc : ℕ) :
    (greedyPickPairs cap ps acc).Sublist ps := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [greedyPickPairs_cons]
    split_ifs
    · exact (ih (acc + 2)).cons_cons p
    · exact (ih acc).cons p

private theorem le_cap_of_mem_greedyPickPairs (cap : ℕ → ℕ) (ps : List (ℕ × ℕ)) (acc : ℕ)
    {q : ℕ × ℕ} (hq : q ∈ greedyPickPairs cap ps acc) : acc + 2 ≤ cap q.1 := by
  induction ps generalizing acc with
  | nil => simp at hq
  | cons p ps ih =>
    rw [greedyPickPairs_cons] at hq
    split_ifs at hq with hif
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact hif
      · have := ih (acc + 2) hq'; omega
    · exact ih acc hq

/-- Upper capacity bound on the prefix of `greedyPickPairs` below `M`. -/
theorem add_two_mul_count_lt_le_of_greedyPickPairs (cap : ℕ → ℕ) (ps : List (ℕ × ℕ))
    (acc M bound : ℕ) (hacc : acc ≤ bound) (hcap : ∀ p ∈ ps, p.1 < M → cap p.1 ≤ bound) :
    acc + 2 * ((greedyPickPairs cap ps acc).filter (fun p ↦ decide (p.1 < M))).length ≤ bound := by
  induction ps generalizing acc with
  | nil => simpa using hacc
  | cons p ps ih =>
    have hcap' : ∀ q ∈ ps, q.1 < M → cap q.1 ≤ bound := fun q hq ↦ hcap q (by simp [hq])
    rw [greedyPickPairs_cons]
    split_ifs with hif
    · rw [List.filter_cons]
      by_cases hpM : p.1 < M
      · simp only [decide_eq_true hpM, ↓reduceIte, List.length_cons]
        have hle := hcap p (by simp) hpM
        have ih' := ih (acc + 2) (by omega) hcap'
        omega
      · simp only [decide_eq_false hpM, Bool.false_eq_true, ↓reduceIte]
        by_cases h_zero :
            ((greedyPickPairs cap ps (acc + 2)).filter (fun r ↦ decide (r.1 < M))).length = 0
        · rw [h_zero]; simpa using hacc
        · obtain ⟨q, hq_filt⟩ :=
            List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero h_zero)
          rw [List.mem_filter, decide_eq_true_eq] at hq_filt
          have hq_ps : q ∈ ps := (greedyPickPairs_sublist cap ps (acc + 2)).subset hq_filt.1
          have hq_cap := hcap' q hq_ps hq_filt.2
          have hq_acc := le_cap_of_mem_greedyPickPairs cap ps (acc + 2) hq_filt.1
          have ih' := ih (acc + 2) (by omega) hcap'
          omega
    · exact ih acc hacc hcap'

/-- Global upper bound on the length of `greedyPickPairs`. -/
theorem add_two_mul_length_le_of_greedyPickPairs (cap : ℕ → ℕ) (ps : List (ℕ × ℕ))
    (acc bound : ℕ) (hacc : acc ≤ bound) (hcap : ∀ p ∈ ps, cap p.1 ≤ bound) :
    acc + 2 * (greedyPickPairs cap ps acc).length ≤ bound := by
  induction ps generalizing acc with
  | nil => simpa using hacc
  | cons p ps ih =>
    have hcap' : ∀ q ∈ ps, cap q.1 ≤ bound := fun q hq ↦ hcap q (by simp [hq])
    rw [greedyPickPairs_cons]
    split_ifs with hif
    · rw [List.length_cons]
      have hle := hcap p (by simp)
      have ih' := ih (acc + 2) (by omega) hcap'
      omega
    · exact ih acc hacc hcap'

/-- Exact acceptance/rejection threshold at any pair `q ∈ ps` when `.1` is strictly increasing. -/
theorem greedyPickPairs_mem_iff_lt_cap (cap : ℕ → ℕ) (ps : List (ℕ × ℕ)) (acc : ℕ)
    (hps : (ps.map Prod.fst).Pairwise (· < ·)) (heven_acc : Even acc)
    (heven_cap : ∀ x, Even (cap x)) {q : ℕ × ℕ} (hq : q ∈ ps) :
    (q ∈ greedyPickPairs cap ps acc →
      acc + 2 * ((greedyPickPairs cap ps acc).filter (fun p ↦ decide (p.1 < q.1))).length + 2 ≤
        cap q.1) ∧
    (q ∉ greedyPickPairs cap ps acc →
      cap q.1 ≤
        acc + 2 * ((greedyPickPairs cap ps acc).filter (fun p ↦ decide (p.1 < q.1))).length) := by
  induction ps generalizing acc with
  | nil => simp at hq
  | cons p ps ih =>
    rw [List.map_cons, List.pairwise_cons] at hps
    have hps_tail : (ps.map Prod.fst).Pairwise (· < ·) := hps.2
    have hp_lt_all : ∀ r ∈ ps, p.1 < r.1 := fun r hr ↦ hps.1 r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq_ps
    · have hfilt_nil : ∀ acc',
          ((greedyPickPairs cap ps acc').filter (fun r ↦ decide (r.1 < q.1))).length = 0 := by
        intro acc'
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro r hr
        have hr_ps : r ∈ ps := (greedyPickPairs_sublist cap ps acc').subset hr
        have hlt := hp_lt_all r hr_ps
        simp; omega
      rw [greedyPickPairs_cons]
      split_ifs with hif
      · simp only [List.filter_cons, decide_eq_false (by omega : ¬ q.1 < q.1),
          Bool.false_eq_true, ↓reduceIte, hfilt_nil]
        refine ⟨fun _ ↦ by simpa using hif, fun hn ↦ absurd (by simp) hn⟩
      · rw [hfilt_nil]
        refine ⟨fun hm ↦ ?_, fun _ ↦ ?_⟩
        · exfalso
          have hm_ps : q ∈ ps := (greedyPickPairs_sublist cap ps acc).subset hm
          have hlt := hp_lt_all q hm_ps
          omega
        · rcases heven_acc with ⟨k, hk⟩
          rcases heven_cap q.1 with ⟨m, hm⟩
          omega
    · have hp_lt_q : p.1 < q.1 := hp_lt_all q hq_ps
      have hne_pq : q ≠ p := fun heq ↦ by rw [heq] at hp_lt_q; omega
      have heven_acc2 : Even (acc + 2) := heven_acc.add even_two
      rw [greedyPickPairs_cons]
      split_ifs with hif
      · have ih' := ih (acc + 2) hps_tail heven_acc2 hq_ps
        simp only [List.mem_cons, hne_pq, false_or, List.filter_cons, decide_eq_true hp_lt_q,
          ↓reduceIte, List.length_cons]
        refine ⟨fun hm ↦ by have h1 := ih'.1 hm; omega, fun hn ↦ by have h2 := ih'.2 hn; omega⟩
      · exact ih acc hps_tail heven_acc hq_ps

/-- Selected free pairs `expPoolPairs n l a` for expanding a column `a` to length `l`. -/
def expPoolPairs (n l : ℕ) (a : List ℕ) : List (ℕ × ℕ) :=
  greedyPickPairs (capAt a l) (freePoolPairs n a) 0

/-- Definitional formula for `expPoolPairs`. -/
theorem expPoolPairs_def (n l : ℕ) (a : List ℕ) :
    expPoolPairs n l a = greedyPickPairs (capAt a l) (freePoolPairs n a) 0 := rfl

/-- Selected free elements `expPool n l a` (flattening `expPoolPairs n l a`). -/
def expPool (n l : ℕ) (a : List ℕ) : List ℕ :=
  (expPoolPairs n l a).flatMap fun p ↦ [p.1, p.2]

/-- Definitional formula for `expPool`. -/
theorem expPool_def (n l : ℕ) (a : List ℕ) :
    expPool n l a = (expPoolPairs n l a).flatMap fun p ↦ [p.1, p.2] := rfl

/-- The candidate expanded column `expCol n l a`, merging `a` and `expPool n l a` in sorted
order within `{1, …, 2n}`. -/
def expCol (n l : ℕ) (a : List ℕ) : List ℕ :=
  (List.range' 1 (2 * n)).filter fun x ↦ decide (x ∈ a ∨ x ∈ expPool n l a)

/-- Definitional formula for `expCol`. -/
theorem expCol_def (n l : ℕ) (a : List ℕ) :
    expCol n l a =
      (List.range' 1 (2 * n)).filter fun x ↦ decide (x ∈ a ∨ x ∈ expPool n l a) := rfl

/-- `expPoolPairs n l a` is a sublist of `freePoolPairs n a`. -/
theorem expPoolPairs_sublist (n l : ℕ) (a : List ℕ) :
    (expPoolPairs n l a).Sublist (freePoolPairs n a) :=
  greedyPickPairs_sublist _ _ 0

private theorem flatMap_pairs_sublist {ps₁ ps₂ : List (ℕ × ℕ)} (hsub : ps₁.Sublist ps₂) :
    (ps₁.flatMap fun p ↦ [p.1, p.2]).Sublist (ps₂.flatMap fun p ↦ [p.1, p.2]) := by
  induction hsub with
  | slnil => simp
  | @cons ps₁ ps₂ x _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | @cons_cons ps₁ ps₂ x _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.Sublist.append_left ih _

/-- `expPool n l a` is a sublist of `freePool n a`. -/
theorem expPool_sublist_freePool (n l : ℕ) (a : List ℕ) :
    (expPool n l a).Sublist (freePool n a) := by
  rw [expPool_def, freePool_eq_flatMap_pairs]
  exact flatMap_pairs_sublist (expPoolPairs_sublist n l a)

/-- Length of `expPool n l a` equals twice `(expPoolPairs n l a).length`. -/
theorem length_expPool (n l : ℕ) (a : List ℕ) :
    (expPool n l a).length = 2 * (expPoolPairs n l a).length := by
  rw [expPool_def, List.length_flatMap]
  induction expPoolPairs n l a with
  | nil => simp
  | cons p ps ih => simp [List.map_cons, List.sum_cons]; omega

/-- The length of `expPool n l a` is always even and at most `l - a.length`. -/
theorem length_expPool_le (n l : ℕ) (a : List ℕ) :
    (expPool n l a).length ≤ l - a.length := by
  rw [length_expPool, expPoolPairs_def]
  have h := add_two_mul_length_le_of_greedyPickPairs (capAt a l) (freePoolPairs n a) 0
    (l - a.length) (Nat.zero_le _) (fun p _ ↦ capAt_le_sub a l p.1)
  omega

/-- The length of `expPool n l a` is always even. -/
theorem even_length_expPool (n l : ℕ) (a : List ℕ) : Even (expPool n l a).length :=
  ⟨(expPoolPairs n l a).length, by rw [length_expPool]; omega⟩

/-- Every element of `expPool n l a` belongs to `freePool n a`. -/
theorem mem_freePool_of_mem_expPool {n l : ℕ} {a : List ℕ} {x : ℕ} (hx : x ∈ expPool n l a) :
    x ∈ freePool n a :=
  (expPool_sublist_freePool n l a).subset hx

/-- `expPool n l a` is strictly increasing. -/
theorem pairwise_lt_expPool (n l : ℕ) (a : List ℕ) : (expPool n l a).Pairwise (· < ·) :=
  (pairwise_lt_freePool n a).sublist (expPool_sublist_freePool n l a)

/-- `expPool n l a` is invariant under `Nat.paritySwap`. -/
theorem mem_expPool_paritySwap_iff {n l : ℕ} {a : List ℕ} {x : ℕ} :
    x ∈ expPool n l a ↔ Nat.paritySwap x ∈ expPool n l a := by
  have himp : ∀ z, z ∈ expPool n l a → Nat.paritySwap z ∈ expPool n l a := by
    intro z hz
    rw [expPool_def, List.mem_flatMap] at hz ⊢
    rcases hz with ⟨p, hp, hzp⟩
    have hspec := mem_freePoolPairs_spec ((expPoolPairs_sublist n l a).subset hp)
    refine ⟨p, hp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp ⊢
    rcases hzp with rfl | rfl
    · right; rw [Nat.paritySwap_apply_odd hspec.2.1, hspec.1]
    · left; rw [Nat.paritySwap_apply_even hspec.2.2.1, hspec.1]; omega
  exact ⟨himp x, fun hx ↦ by simpa [paritySwap_involutive_nat x] using himp (Nat.paritySwap x) hx⟩

/-- `expCol n l a` is strictly increasing. -/
theorem pairwise_lt_expCol (n l : ℕ) (a : List ℕ) : (expCol n l a).Pairwise (· < ·) :=
  (pairwise_lt_range'_one_exp (2 * n)).filter _

/-- Membership in `expCol n l a` for bounded `a`. -/
theorem mem_expCol_iff {n l t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a) {x : ℕ} :
    x ∈ expCol n l a ↔ x ∈ a ∨ x ∈ expPool n l a := by
  simp only [expCol_def, List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨_, hx⟩; exact hx
  · rintro (hxa | hxp)
    · have hb := ha.2.2 x hxa; exact ⟨⟨x - 1, by omega, by omega⟩, Or.inl hxa⟩
    · have hb := mem_freePool_bounds (mem_freePool_of_mem_expPool hxp)
      exact ⟨⟨x - 1, by omega, by omega⟩, Or.inr hxp⟩

/-- Every entry of `expCol n l a` lies in `[1, 2n]`. -/
theorem mem_expCol_bounds {n l : ℕ} {a : List ℕ} {x : ℕ} (hx : x ∈ expCol n l a) :
    1 ≤ x ∧ x ≤ 2 * n := by
  simp only [expCol_def, List.mem_filter, List.mem_range', decide_eq_true_eq] at hx
  rcases hx.1 with ⟨i, hi, rfl⟩
  omega

/-- `a` and `expPool n l a` are disjoint. -/
theorem disjoint_expPool (n l : ℕ) (a : List ℕ) :
    ∀ x, ¬ (x ∈ a ∧ x ∈ expPool n l a) := fun _ ⟨hxa, hxp⟩ ↦
  (mem_freePool_iff.mp (mem_freePool_of_mem_expPool hxp)).2.2.1 hxa

/-- The length of `expCol n l a` equals `a.length + (expPool n l a).length`. -/
theorem length_expCol {n l t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a) :
    (expCol n l a).length = a.length + (expPool n l a).length := by
  classical
  have hc : (expCol n l a).toFinset = a.toFinset ∪ (expPool n l a).toFinset := by
    ext x; simp only [List.mem_toFinset, Finset.mem_union, mem_expCol_iff ha]
  have hdisj : Disjoint a.toFinset (expPool n l a).toFinset := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact disjoint_expPool n l a x ⟨List.mem_toFinset.mp h1, List.mem_toFinset.mp h2⟩
  rw [← List.toFinset_card_of_nodup (pairwise_lt_expCol n l a).nodup, hc,
    Finset.card_union_of_disjoint hdisj,
    List.toFinset_card_of_nodup ha.2.1.nodup,
    List.toFinset_card_of_nodup (pairwise_lt_expPool n l a).nodup]

end Papers.arxiv_2606_24840
