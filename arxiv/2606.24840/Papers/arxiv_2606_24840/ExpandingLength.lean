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

public import Papers.arxiv_2606_24840.ExpandingDefs

/-!
# Cardinality and Saturation Analysis of Greedy-with-Cap Expansion

This module proves that for any strict bounded symplectic column `a` of length
`t ≤ min l (2 * n - l)` with `l ≤ 2 * n` and `Even (l - t)`, the greedy-with-cap selector
`expPoolPairs n l a` attains full length `l - t` (`length_expPool_eq`), so `expCol n l a` is a
strict bounded column of length `l` (`isStrictBoundedColumn_expCol`).

The key mechanism is a maximal-saturated-block cancellation identity paired with interval counting
for `freePool` on odd-bounded intervals (`card_freePool_Ico_ge`, `card_freePool_Ico_block_ge`),
reused in `ExpandingGeneral` to verify `remCol (expCol n l a) = expPool n l a`.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

private theorem pairwise_lt_range'_step_one (u len : ℕ) :
    (List.range' u len).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega

private theorem pairwise_lt_range_nat (n : ℕ) : (List.range n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega

/-! ### 1. Pair ordering, block-start ordering, and list filter lengths -/

private theorem pairwise_fst_filterMap_of_lt {xs : List ℕ} (hxs : xs.Pairwise (· < ·))
    (f : ℕ → Option (ℕ × ℕ))
    (hf : ∀ {m₁ m₂ : ℕ} {p₁ p₂ : ℕ × ℕ},
      m₁ < m₂ → f m₁ = some p₁ → f m₂ = some p₂ → p₁.1 < p₂.1) :
    ((xs.filterMap f).map Prod.fst).Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hxs
    cases hfx : f x with
    | none => simpa [hfx] using ih hxs.2
    | some p =>
      rw [List.filterMap_cons_some hfx, List.map_cons, List.pairwise_cons]
      refine ⟨fun r hr ↦ ?_, ih hxs.2⟩
      rw [List.mem_map] at hr
      rcases hr with ⟨q, hq, rfl⟩
      rw [List.mem_filterMap] at hq
      rcases hq with ⟨m, hm, hfm⟩
      exact hf (hxs.1 m hm) hfx hfm

/-- First coordinates of `freePoolPairs n a` are strictly increasing. -/
theorem pairwise_fst_lt_freePoolPairs (n : ℕ) (a : List ℕ) :
    ((freePoolPairs n a).map Prod.fst).Pairwise (· < ·) := by
  rw [freePoolPairs_def]
  refine pairwise_fst_filterMap_of_lt (pairwise_lt_range_nat n) _ ?_
  intro m₁ m₂ p₁ p₂ hm h1 h2
  split_ifs at h1 h2
  cases h1; cases h2; omega

private theorem take_sum_length_add_le {blks : List PairedBlock} {j₁ j₂ : ℕ}
    (hj : j₁ < j₂) (hj₂ : j₂ ≤ blks.length) :
    ((blks.take j₁).map PairedBlock.length).sum + blks[j₁].length ≤
      ((blks.take j₂).map PairedBlock.length).sum := by
  induction blks generalizing j₁ j₂ with
  | nil => simp at hj₂; omega
  | cons b bs ih =>
    cases j₁ with
    | zero =>
      cases j₂ with
      | zero => omega
      | succ j₂' => simp [List.take_succ_cons]
    | succ j₁' =>
      cases j₂ with
      | zero => omega
      | succ j₂' =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        simp only [List.length_cons] at hj₂
        have ih' := ih (j₁ := j₁') (j₂ := j₂') (by omega) (by omega)
        omega

/-- In a canonical decomposition, strictly earlier blocks precede strictly later block starts. -/
theorem block_end_le_next_start {d : SymplecticBlockDecomp} (hd : d.IsCanonical)
    {j₁ j₂ : ℕ} (hj : j₁ < j₂) (hj₂ : j₂ < d.blocks.length) :
    d.blocks[j₁].start + d.blocks[j₁].len ≤ d.blocks[j₂].start := by
  have hj₁ : j₁ < d.blocks.length := lt_trans hj hj₂
  have hblk₁ := hd.2.2.2.1 d.blocks[j₁] (List.getElem_mem hj₁)
  have hblk₂ := hd.2.2.2.1 d.blocks[j₂] (List.getElem_mem hj₂)
  have hlen₁ : 2 ≤ d.blocks[j₁].len := hblk₁.2.2.1
  have hlen₂ : 2 ≤ d.blocks[j₂].len := hblk₂.2.2.1
  have hsum := take_sum_length_add_le hj hj₂.le
  have hplen : d.prefixLen j₁ + (d.blocks[j₁].len - 1) < d.prefixLen j₂ := by
    rw [SymplecticBlockDecomp.prefixLen_def, SymplecticBlockDecomp.prefixLen_def]
    rw [PairedBlock.length_def] at hsum
    omega
  obtain ⟨hlt₁, hget₁⟩ := d.getElem_toList_prefixLen hj₁ (by omega : d.blocks[j₁].len - 1 < _)
  obtain ⟨hlt₂, hget₂⟩ := d.getElem_toList_prefixLen hj₂ (by omega : 0 < d.blocks[j₂].len)
  have hlt := (List.pairwise_iff_getElem.mp hd.1)
    (d.prefixLen j₁ + (d.blocks[j₁].len - 1)) (d.prefixLen j₂) hlt₁
    (by simpa [Nat.add_zero] using hlt₂) hplen
  have hget₂' : d.toList[d.prefixLen j₂]'(by simpa [Nat.add_zero] using hlt₂) =
      d.blocks[j₂].start := by
    simpa [Nat.add_zero] using hget₂
  rw [hget₁, hget₂'] at hlt
  omega

/-- In a canonical decomposition, block starts are strictly increasing in the block index. -/
theorem block_start_strictMono {d : SymplecticBlockDecomp} (hd : d.IsCanonical)
    {j₁ j₂ : ℕ} (hj : j₁ < j₂) (hj₂ : j₂ < d.blocks.length) :
    d.blocks[j₁].start < d.blocks[j₂].start := by
  have h := block_end_le_next_start hd hj hj₂
  have hlen₁ := (hd.2.2.2.1 d.blocks[j₁] (List.getElem_mem (lt_trans hj hj₂))).2.2.1
  omega

/-- Number of elements `< M` in a list plus elements `≥ M` equals total length. -/
theorem length_filter_lt_add_ge (l : List ℕ) (M : ℕ) :
    (l.filter (fun x ↦ decide (x < M))).length +
      (l.filter (fun x ↦ decide (M ≤ x))).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x < M
    · have hnx : ¬ (M ≤ x) := by omega
      simp [hx, hnx]; omega
    · have hge : M ≤ x := by omega
      simp [hx, hge]; omega

/-- Splitting `filter (· < v)` at an intermediate threshold `u ≤ v`. -/
theorem length_filter_lt_add_Ico (l : List ℕ) {u v : ℕ} (huv : u ≤ v) :
    (l.filter (fun x ↦ decide (x < u))).length +
      (l.filter (fun x ↦ decide (u ≤ x ∧ x < v))).length =
      (l.filter (fun x ↦ decide (x < v))).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxu : x < u
    · have hxv : x < v := lt_of_lt_of_le hxu huv
      have hnot : ¬ (u ≤ x ∧ x < v) := by omega
      simp only [List.filter_cons, decide_eq_true hxu, decide_eq_true hxv, decide_eq_false hnot,
        ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · by_cases hxv : x < v
      · have hico : u ≤ x ∧ x < v := ⟨by omega, hxv⟩
        simp only [List.filter_cons, decide_eq_false hxu, decide_eq_true hxv, decide_eq_true hico,
          ↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · have hnot : ¬ (u ≤ x ∧ x < v) := by omega
        simp only [List.filter_cons, decide_eq_false hxu, decide_eq_false hxv,
          decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, ih]

/-- Monotonicity of filtered-count below threshold `M₁ ≤ M₂`. -/
theorem length_filter_lt_mono {α : Type*} (f : α → ℕ) (xs : List α) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    (xs.filter (fun p ↦ decide (f p < M₁))).length ≤
      (xs.filter (fun p ↦ decide (f p < M₂))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h1 : f x < M₁
    · have h2 : f x < M₂ := lt_of_lt_of_le h1 hM
      simp [h1, h2, ih]
    · by_cases h2 : f x < M₂
      · simp [h1, h2]; omega
      · simp [h1, h2, ih]

private theorem length_flatMap_pair (ps : List (ℕ × ℕ)) :
    (ps.flatMap fun p ↦ [p.1, p.2]).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons]; omega

/-- Counting entries `< M` in a flattened list of adjacent `(odd, odd+1)` pairs for odd `M`. -/
theorem length_flatMap_pair_filter_lt_of_odd (ps : List (ℕ × ℕ))
    (hps : ∀ p ∈ ps, p.2 = p.1 + 1 ∧ ¬ Even p.1) {M : ℕ} (hM : ¬ Even M) :
    ((ps.flatMap fun p ↦ [p.1, p.2]).filter (fun x ↦ decide (x < M))).length =
      2 * (ps.filter (fun p ↦ decide (p.1 < M))).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hps' : ∀ q ∈ ps, q.2 = q.1 + 1 ∧ ¬ Even q.1 := fun q hq ↦ hps q (by simp [hq])
    have hp := hps p (by simp)
    have ih' := ih hps'
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
    by_cases hp1 : p.1 < M
    · have hne : p.1 + 1 ≠ M := fun heq ↦ hM (heq ▸ Nat.even_add_one.mpr hp.2)
      have hp2 : p.2 < M := by omega
      simp only [decide_eq_true hp1, decide_eq_true hp2, ↓reduceIte, List.filter_cons,
        List.filter_nil, List.length_cons, List.length_nil]
      omega
    · have hp2 : ¬ p.2 < M := by omega
      simp only [decide_eq_false hp1, decide_eq_false hp2, Bool.false_eq_true, ↓reduceIte,
        List.filter_cons, List.filter_nil, List.length_nil]
      omega

/-- For odd `M`, `(expPool n l a).filter (· < M)` has length twice that of `expPoolPairs`. -/
theorem length_expPool_filter_lt_of_odd (n l : ℕ) (a : List ℕ) {M : ℕ} (hM : ¬ Even M) :
    ((expPool n l a).filter (fun x ↦ decide (x < M))).length =
      2 * ((expPoolPairs n l a).filter (fun p ↦ decide (p.1 < M))).length := by
  rw [expPool_def]
  refine length_flatMap_pair_filter_lt_of_odd _ (fun p hp ↦ ?_) hM
  have hs := mem_freePoolPairs_spec ((expPoolPairs_sublist n l a).subset hp)
  exact ⟨hs.1, hs.2.1⟩

/-- For odd `M`, `(freePool n a).filter (· < M)` has length twice that of `freePoolPairs`. -/
theorem length_freePool_filter_lt_of_odd (n : ℕ) (a : List ℕ) {M : ℕ} (hM : ¬ Even M) :
    ((freePool n a).filter (fun x ↦ decide (x < M))).length =
      2 * ((freePoolPairs n a).filter (fun p ↦ decide (p.1 < M))).length := by
  rw [freePool_eq_flatMap_pairs]
  exact length_flatMap_pair_filter_lt_of_odd _
    (fun p hp ↦ ⟨(mem_freePoolPairs_spec hp).1, (mem_freePoolPairs_spec hp).2.1⟩) hM

/-- For odd `M`, `(expPool n l a).filter (M ≤ ·)` has length twice that of `expPoolPairs`. -/
theorem length_expPool_filter_ge_of_odd (n l : ℕ) (a : List ℕ) {M : ℕ} (hM : ¬ Even M) :
    ((expPool n l a).filter (fun x ↦ decide (M ≤ x))).length =
      2 * ((expPoolPairs n l a).filter (fun p ↦ decide (M ≤ p.1))).length := by
  have h1 := length_filter_lt_add_ge (expPool n l a) M
  have h2 := length_expPool_filter_lt_of_odd n l a hM
  have h3 := length_expPool n l a
  have h4 := length_filter_lt_add_ge ((expPoolPairs n l a).map Prod.fst) M
  have hm1 : (((expPoolPairs n l a).map Prod.fst).filter (fun x ↦ decide (x < M))).length =
      ((expPoolPairs n l a).filter (fun p ↦ decide (p.1 < M))).length := by
    rw [List.filter_map, List.length_map]; rfl
  have hm2 : (((expPoolPairs n l a).map Prod.fst).filter (fun x ↦ decide (M ≤ x))).length =
      ((expPoolPairs n l a).filter (fun p ↦ decide (M ≤ p.1))).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hm1, hm2, List.length_map] at h4
  omega

/-- For odd `M`, `(freePool n a).filter (M ≤ ·)` has length twice that of `freePoolPairs`. -/
theorem length_freePool_filter_ge_of_odd (n : ℕ) (a : List ℕ) {M : ℕ} (hM : ¬ Even M) :
    ((freePool n a).filter (fun x ↦ decide (M ≤ x))).length =
      2 * ((freePoolPairs n a).filter (fun p ↦ decide (M ≤ p.1))).length := by
  have h1 := length_filter_lt_add_ge (freePool n a) M
  have h2 := length_freePool_filter_lt_of_odd n a hM
  have h3 := length_freePool_eq_two_mul_pairs n a
  have h4 := length_filter_lt_add_ge ((freePoolPairs n a).map Prod.fst) M
  have hm1 : (((freePoolPairs n a).map Prod.fst).filter (fun x ↦ decide (x < M))).length =
      ((freePoolPairs n a).filter (fun p ↦ decide (p.1 < M))).length := by
    rw [List.filter_map, List.length_map]; rfl
  have hm2 : (((freePoolPairs n a).map Prod.fst).filter (fun x ↦ decide (M ≤ x))).length =
      ((freePoolPairs n a).filter (fun p ↦ decide (M ≤ p.1))).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hm1, hm2, List.length_map] at h4
  omega

/-! ### 2. Interval counting for `freePool` on odd-bounded intervals `[u, v)` -/

private theorem paritySwap_mem_Ico_of_odd {u v y : ℕ} (hu : ¬ Even u) (hv : ¬ Even v)
    (hy1 : u ≤ y) (hy2 : y < v) : u ≤ Nat.paritySwap y ∧ Nat.paritySwap y < v := by
  by_cases hye : Even y
  · rw [Nat.paritySwap_apply_even hye]
    have hne : y ≠ u := fun heq ↦ hu (heq ▸ hye)
    omega
  · rw [Nat.paritySwap_apply_odd hye]
    have hne : y + 1 ≠ v := fun heq ↦ hv (heq ▸ Nat.even_add_one.mpr hye)
    omega

private theorem mem_range'_paritySwap_iff {B L z : ℕ} (hB : ¬ Even B) (hL : Even L) :
    z ∈ List.range' B L ↔ Nat.paritySwap z ∈ List.range' B L := by
  have himp : ∀ w ∈ List.range' B L, Nat.paritySwap w ∈ List.range' B L := by
    intro w hw
    rw [List.mem_range'] at hw ⊢
    rcases hw with ⟨k, hk, rfl⟩
    simp only [Nat.one_mul]
    rcases hL with ⟨m, hm⟩
    by_cases hke : Even k
    · have hodd : ¬ Even (B + k) := by
        rcases hke with ⟨r, rfl⟩; intro ⟨s, hs⟩; exact hB ⟨s - r, by omega⟩
      rw [Nat.paritySwap_apply_odd hodd]
      have hne : k ≠ m + m - 1 := by
        intro heq
        have hlt : k < m + m := by omega
        have hodd_k : ¬ Even (m + m - 1) := by intro ⟨r, hr⟩; omega
        exact hodd_k (heq ▸ hke)
      exact ⟨k + 1, by omega, by omega⟩
    · have heven : Even (B + k) := by
        rcases Nat.even_or_odd k with hk' | ⟨r, rfl⟩
        · exact absurd hk' hke
        · rcases Nat.even_or_odd B with hB' | ⟨s, rfl⟩
          · exact absurd hB' hB
          · exact ⟨s + r + 1, by omega⟩
      rw [Nat.paritySwap_apply_even heven]
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hke (h0 ▸ Even.zero)
      exact ⟨k - 1, by omega, by omega⟩
  exact ⟨himp z, fun hs ↦ by simpa [paritySwap_involutive_nat z] using himp (Nat.paritySwap z) hs⟩

private theorem freePool_Ico_finset_subset {n u v : ℕ} {a : List ℕ} (hu1 : 1 ≤ u)
    (hu : ¬ Even u) (hv : ¬ Even v) (hvn : v ≤ 2 * n + 1) :
    let I := (List.range' u (v - u)).toFinset
    let aI := (a.filter (fun z ↦ decide (u ≤ z ∧ z < v)))
    I \ (aI.toFinset ∪ (aI.map Nat.paritySwap).toFinset) ⊆
      ((freePool n a).filter (fun x ↦ decide (u ≤ x ∧ x < v))).toFinset := by
  classical
  intro I aI y hy
  simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_range',
    List.mem_filter, decide_eq_true_eq, List.mem_map, not_or, not_and, not_exists, I, aI] at hy ⊢
  rcases hy with ⟨⟨k, hk, rfl⟩, hna, hns⟩
  have hyu : u ≤ u + 1 * k := by omega
  have hyv : u + 1 * k < v := by omega
  have hs := paritySwap_mem_Ico_of_odd hu hv hyu hyv
  have hna' : u + 1 * k ∉ a := fun hm ↦ hna hm hyu hyv
  have hns' : Nat.paritySwap (u + 1 * k) ∉ a :=
    fun hm ↦ hns _ ⟨hm, hs.1, hs.2⟩ (paritySwap_involutive_nat _)
  exact ⟨mem_freePool_iff.mpr ⟨by omega, by omega, hna', hns'⟩, hyu, hyv⟩

private theorem finset_card_sdiff_lower {α : Type*} [DecidableEq α] (I B F : Finset α)
    (hsub : I \ B ⊆ F) : I.card - B.card ≤ F.card := by
  have hcov : I ⊆ (I \ B) ∪ B := fun x hx ↦ by
    by_cases hxB : x ∈ B <;> simp [hx, hxB]
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le (I \ B) B)
  have h2 := Finset.card_le_card hsub
  omega

/-- Lower bound on the count of `freePool n a` entries inside any odd-bounded `[u, v)`. -/
theorem card_freePool_Ico_ge {n u v : ℕ} {a : List ℕ} (ha_pair : a.Pairwise (· < ·))
    (hu1 : 1 ≤ u) (hu : ¬ Even u) (hv : ¬ Even v) (huv : u ≤ v) (hvn : v ≤ 2 * n + 1) :
    (v - u) - 2 * (a.filter (fun z ↦ decide (u ≤ z ∧ z < v))).length ≤
      ((freePool n a).filter (fun x ↦ decide (u ≤ x ∧ x < v))).length := by
  classical
  let I := (List.range' u (v - u)).toFinset
  let aI := a.filter (fun z ↦ decide (u ≤ z ∧ z < v))
  let B := aI.toFinset ∪ (aI.map Nat.paritySwap).toFinset
  let F := ((freePool n a).filter (fun x ↦ decide (u ≤ x ∧ x < v))).toFinset
  have hsub := freePool_Ico_finset_subset (a := a) hu1 hu hv hvn
  have hlow := finset_card_sdiff_lower I B F hsub
  have hI : I.card = v - u := by
    rw [List.toFinset_card_of_nodup (pairwise_lt_range'_step_one u (v - u)).nodup,
      List.length_range']
  have hB : B.card ≤ 2 * aI.length := by
    have h1 := Finset.card_union_le aI.toFinset (aI.map Nat.paritySwap).toFinset
    have h2 : aI.toFinset.card ≤ aI.length := List.toFinset_card_le _
    have h3 : (aI.map Nat.paritySwap).toFinset.card ≤ aI.length :=
      (List.toFinset_card_le _).trans (by simp)
    dsimp only [B]
    omega
  have hF : F.card = ((freePool n a).filter (fun x ↦ decide (u ≤ x ∧ x < v))).length :=
    List.toFinset_card_of_nodup ((pairwise_lt_freePool n a).sublist List.filter_sublist).nodup
  have _ := ha_pair.nodup
  dsimp only [I, aI, B, F] at hlow hI hB hF
  omega

private theorem decomposeCol_getElem_prefixLen (a : List ℕ) {j k : ℕ}
    (hj : j < (decomposeCol a).blocks.length) (hk : k < (decomposeCol a).blocks[j].len) :
    ∃ (hlt : (decomposeCol a).prefixLen j + k < a.length),
      a[(decomposeCol a).prefixLen j + k]'hlt = (decomposeCol a).blocks[j].start + k := by
  obtain ⟨hlt, hget⟩ := (decomposeCol a).getElem_toList_prefixLen hj hk
  have hlt' : (decomposeCol a).prefixLen j + k < a.length := by
    simpa [toList_decomposeCol] using hlt
  refine ⟨hlt', ?_⟩
  simpa [toList_decomposeCol] using hget

/-- Block-aware lower bound on `freePool n a` inside `[B, v)` when `[B, B + L)` is a paired
block of `decomposeCol a` contained in `[B, v)`. -/
theorem card_freePool_Ico_block_ge {n v : ℕ} {a : List ℕ} (ha_pair : a.Pairwise (· < ·))
    (ha_pos : ∀ x ∈ a, 1 ≤ x) {j : Fin (decomposeCol a).blocks.length}
    (hv : ¬ Even v) (hvn : v ≤ 2 * n + 1)
    (hBv : (decomposeCol a).blocks[j.1].start + (decomposeCol a).blocks[j.1].len ≤ v) :
    let B := (decomposeCol a).blocks[j.1].start
    let L := (decomposeCol a).blocks[j.1].len
    (v - B) - (2 * (a.filter (fun z ↦ decide (B ≤ z ∧ z < v))).length - L) ≤
      ((freePool n a).filter (fun x ↦ decide (B ≤ x ∧ x < v))).length := by
  classical
  intro B L
  have hc := isCanonical_decomposeCol ha_pair ha_pos
  have hblk := hc.2.2.2.1 (decomposeCol a).blocks[j.1] (List.getElem_mem j.isLt)
  have hB_odd : ¬ Even B := hblk.1
  have hL_even : Even L := hblk.2.1
  have hB1 : 1 ≤ B := by
    obtain ⟨hlt, hget⟩ := decomposeCol_getElem_prefixLen a j.isLt (by omega : 0 < L)
    have hlt0 : (decomposeCol a).prefixLen j.1 < a.length := by simpa [Nat.add_zero] using hlt
    have hget' : a[(decomposeCol a).prefixLen j.1]'hlt0 = B := by
      simpa [B, Nat.add_zero] using hget
    exact hget' ▸ ha_pos _ (List.getElem_mem hlt0)
  have hA_sub : ∀ z ∈ List.range' B L, z ∈ a ∧ B ≤ z ∧ z < v := by
    intro z hz
    rw [List.mem_range'] at hz
    rcases hz with ⟨k, hk, hzk⟩
    simp only [Nat.one_mul] at hzk
    subst hzk
    obtain ⟨hlt, hget⟩ := decomposeCol_getElem_prefixLen a j.isLt hk
    have hget' : a[(decomposeCol a).prefixLen j.1 + k]'hlt = B + k := by
      simpa [B] using hget
    exact ⟨hget' ▸ List.getElem_mem hlt, by omega, by omega⟩
  let I := (List.range' B (v - B)).toFinset
  let aI := a.filter (fun z ↦ decide (B ≤ z ∧ z < v))
  let A_j := List.range' B L
  let a_rest := aI.filter (fun z ↦ decide (B + L ≤ z))
  let Bset := aI.toFinset ∪ (aI.map Nat.paritySwap).toFinset
  let F := ((freePool n a).filter (fun x ↦ decide (B ≤ x ∧ x < v))).toFinset
  have hsplit : aI.toFinset = A_j.toFinset ∪ a_rest.toFinset := by
    ext z
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      aI, a_rest, A_j, List.mem_range']
    constructor
    · rintro ⟨hza, hzB, hzv⟩
      by_cases hzBL : z < B + L
      · left; exact ⟨z - B, by omega, by omega⟩
      · right; exact ⟨⟨hza, hzB, hzv⟩, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨hz, _⟩)
      · exact hA_sub (B + 1 * k) (List.mem_range'.mpr ⟨k, hk, rfl⟩)
      · exact hz
  have hdisj : Disjoint A_j.toFinset a_rest.toFinset := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [List.mem_toFinset, List.mem_range', List.mem_filter, decide_eq_true_eq, A_j,
      a_rest] at h1 h2
    omega
  have hlen_aI : aI.length = L + a_rest.length := by
    have hn_aI : aI.Nodup := (ha_pair.sublist List.filter_sublist).nodup
    have hn_rest : a_rest.Nodup := hn_aI.sublist List.filter_sublist
    have hn_A : A_j.Nodup := (pairwise_lt_range'_step_one B L).nodup
    have hcard := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hn_aI,
      List.toFinset_card_of_nodup hn_A, List.length_range',
      List.toFinset_card_of_nodup hn_rest] at hcard
    exact hcard
  have hBset_sub :
      Bset ⊆ A_j.toFinset ∪ (a_rest.toFinset ∪ (a_rest.map Nat.paritySwap).toFinset) := by
    intro z hz
    simp only [Bset, Finset.mem_union, List.mem_toFinset, List.mem_map] at hz ⊢
    rcases hz with h1 | ⟨w, hw, rfl⟩
    · rw [← List.mem_toFinset, hsplit, Finset.mem_union] at h1
      rcases h1 with hA | hr
      · left; exact List.mem_toFinset.mp hA
      · right; left; exact List.mem_toFinset.mp hr
    · rw [← List.mem_toFinset, hsplit, Finset.mem_union] at hw
      rcases hw with hA | hr
      · left; exact (mem_range'_paritySwap_iff hB_odd hL_even).mp (List.mem_toFinset.mp hA)
      · right; right; exact ⟨w, List.mem_toFinset.mp hr, rfl⟩
  have hBset_card : Bset.card ≤ 2 * aI.length - L := by
    have h1 := Finset.card_le_card hBset_sub
    have h2 := Finset.card_union_le A_j.toFinset
      (a_rest.toFinset ∪ (a_rest.map Nat.paritySwap).toFinset)
    have h3 := Finset.card_union_le a_rest.toFinset (a_rest.map Nat.paritySwap).toFinset
    have hA_card : A_j.toFinset.card = L := by
      rw [List.toFinset_card_of_nodup (pairwise_lt_range'_step_one B L).nodup, List.length_range']
    have hr1 : a_rest.toFinset.card ≤ a_rest.length := List.toFinset_card_le _
    have hr2 : (a_rest.map Nat.paritySwap).toFinset.card ≤ a_rest.length :=
      (List.toFinset_card_le _).trans (by simp)
    omega
  have hsub := freePool_Ico_finset_subset (a := a) hB1 hB_odd hv hvn
  have hlow := finset_card_sdiff_lower I Bset F hsub
  have hI : I.card = v - B := by
    rw [List.toFinset_card_of_nodup (pairwise_lt_range'_step_one B (v - B)).nodup,
      List.length_range']
  have hF : F.card = ((freePool n a).filter (fun x ↦ decide (B ≤ x ∧ x < v))).length :=
    List.toFinset_card_of_nodup ((pairwise_lt_freePool n a).sublist List.filter_sublist).nodup
  dsimp only [I, aI, Bset, F] at hlow hI hBset_card hF hlen_aI
  omega

/-! ### 3. Block saturation and exact expansion length -/

/-- Block `j` of `decomposeCol a` is **saturated** in `expPoolPairs n l a` when the selected
entries strictly below `blocks[j].start` attain `blockCap j`. -/
def IsSatBlock (n l : ℕ) (a : List ℕ) (j : Fin (decomposeCol a).blocks.length) : Prop :=
  2 * ((expPoolPairs n l a).filter
    (fun p ↦ decide (p.1 < (decomposeCol a).blocks[j.1].start))).length =
    (decomposeCol a).blockCap j

/-- Definitional characterization of `IsSatBlock`. -/
theorem isSatBlock_def (n l : ℕ) (a : List ℕ) (j : Fin (decomposeCol a).blocks.length) :
    IsSatBlock n l a j ↔
      2 * ((expPoolPairs n l a).filter
        (fun p ↦ decide (p.1 < (decomposeCol a).blocks[j.1].start))).length =
        (decomposeCol a).blockCap j := Iff.rfl

/-- Decidability of `IsSatBlock n l a`. -/
instance instDecidablePredIsSatBlock (n l : ℕ) (a : List ℕ) :
    DecidablePred (IsSatBlock n l a) :=
  fun j ↦ inferInstanceAs (Decidable
    (2 * ((expPoolPairs n l a).filter
      (fun p ↦ decide (p.1 < (decomposeCol a).blocks[j.1].start))).length =
      (decomposeCol a).blockCap j))

/-- Upper bound `2 * #(expPoolPairs < blocks[j].start) ≤ blockCap j` at every paired block `j`. -/
theorem two_mul_count_lt_block_le_blockCap (n l : ℕ) (a : List ℕ)
    (j : Fin (decomposeCol a).blocks.length) :
    2 * ((expPoolPairs n l a).filter
      (fun p ↦ decide (p.1 < (decomposeCol a).blocks[j.1].start))).length ≤
      (decomposeCol a).blockCap j := by
  rw [expPoolPairs_def]
  have h := add_two_mul_count_lt_le_of_greedyPickPairs (capAt a l) (freePoolPairs n a) 0
    (decomposeCol a).blocks[j.1].start ((decomposeCol a).blockCap j) (Nat.zero_le _)
    (fun p _ hp ↦ capAt_le_blockCap a l p.1 j hp)
  omega

/-- Any pair `q ∈ freePoolPairs n a` rejected from `expPoolPairs n l a` while still strictly
below total capacity `l - a.length` witnesses a saturated block starting strictly above
`q.1`. -/
theorem exists_satBlock_of_not_mem_expPoolPairs {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) (heven : Even (l - t))
    {q : ℕ × ℕ} (hq : q ∈ freePoolPairs n a) (hq_not : q ∉ expPoolPairs n l a)
    (hcap_lt : 2 * ((expPoolPairs n l a).filter (fun p ↦ decide (p.1 < q.1))).length < l - t) :
    ∃ j : Fin (decomposeCol a).blocks.length,
      q.1 < (decomposeCol a).blocks[j.1].start ∧ IsSatBlock n l a j := by
  have heven_lt : Even (l - a.length) := by rwa [ha.1]
  have heven_caps : ∀ j : Fin (decomposeCol a).blocks.length, Even ((decomposeCol a).blockCap j) :=
    fun j ↦ ((decomposeCol a).blockCap_spec (isCanonical_decomposeCol ha.2.1
      fun x hx ↦ (ha.2.2 x hx).1) (by simpa [toList_decomposeCol] using hsym) j).2
  have hthr := (greedyPickPairs_mem_iff_lt_cap (capAt a l) (freePoolPairs n a) 0
    (pairwise_fst_lt_freePoolPairs n a) Even.zero (even_capAt heven_lt heven_caps) hq).2
  rw [← expPoolPairs_def] at hthr
  have hcap_q := hthr hq_not
  have hlt_sub : capAt a l q.1 < l - a.length := by rw [ha.1]; omega
  rcases capAt_eq_sub_or_exists_blockCap a l q.1 with heq_sub | ⟨j, hq_lt_B, hcap_eq⟩
  · omega
  · refine ⟨j, hq_lt_B, ?_⟩
    have hmono := length_filter_lt_mono Prod.fst (expPoolPairs n l a) hq_lt_B.le
    have hupp := two_mul_count_lt_block_le_blockCap n l a j
    rw [isSatBlock_def]
    omega

/-- Count of entries `< B` and `≥ B` in `a` at the start `B` of the `j`-th paired block. -/
theorem length_a_filter_ge_of_prefixLen {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) {j : Fin (decomposeCol a).blocks.length} :
    let d := decomposeCol a
    let B := d.blocks[j.1].start
    (a.filter (fun z ↦ decide (B ≤ z))).length = a.length - d.prefixLen j.1 ∧
      (a.filter (fun z ↦ decide (z < B))).length = d.prefixLen j.1 := by
  intro d B
  have hc := isCanonical_decomposeCol ha hpos
  have hlen_block := (hc.2.2.2.1 d.blocks[j.1] (List.getElem_mem j.isLt)).2.2.1
  obtain ⟨hlt, hget⟩ := decomposeCol_getElem_prefixLen a j.isLt (by omega : 0 < d.blocks[j.1].len)
  have hlt0 : d.prefixLen j.1 < a.length := by simpa [d, Nat.add_zero] using hlt
  have hget' : a[d.prefixLen j.1]'hlt0 = B := by simpa [B, d, Nat.add_zero] using hget
  have hflt1 : a.filter (fun z ↦ decide (z < B)) = a.take (d.prefixLen j.1) := by
    have h1 : (a.take (d.prefixLen j.1)).filter (fun z ↦ decide (z < B)) =
        a.take (d.prefixLen j.1) := by
      rw [List.filter_eq_self]
      intro z hz
      rw [List.mem_take_iff_getElem] at hz
      rcases hz with ⟨i, hi, rfl⟩
      have hi' : i < d.prefixLen j.1 := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hlt_i := (List.pairwise_iff_getElem.mp ha) i (d.prefixLen j.1)
        (lt_trans hi' hlt0) hlt0 hi'
      simp [B, hget' ▸ hlt_i]
    have h2 : (a.drop (d.prefixLen j.1)).filter (fun z ↦ decide (z < B)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro z hz
      rw [List.mem_iff_getElem] at hz
      rcases hz with ⟨i, hi, rfl⟩
      have hlen_drop : d.prefixLen j.1 + i < a.length := by rw [List.length_drop] at hi; omega
      rw [List.getElem_drop]
      have hle_i : B ≤ a[d.prefixLen j.1 + i] := by
        cases i with
        | zero => simp [B, hget']
        | succ i' =>
          have hlt_i := (List.pairwise_iff_getElem.mp ha) (d.prefixLen j.1)
            (d.prefixLen j.1 + (i' + 1)) hlt0 hlen_drop (by omega)
          rw [hget'] at hlt_i
          exact hlt_i.le
      simp [not_lt.mpr hle_i]
    have hsplit_a : a.filter (fun z ↦ decide (z < B)) =
        (a.take (d.prefixLen j.1)).filter (fun z ↦ decide (z < B)) ++
        (a.drop (d.prefixLen j.1)).filter (fun z ↦ decide (z < B)) := by
      rw [← List.filter_append, List.take_append_drop]
    rw [hsplit_a, h1, h2, List.append_nil]
  have hlt_len : (a.filter (fun z ↦ decide (z < B))).length = d.prefixLen j.1 := by
    rw [hflt1, List.length_take_of_le hlt0.le]
  have hsum := length_filter_lt_add_ge a B
  exact ⟨by omega, hlt_len⟩

private theorem expPoolPairs_eq_freePoolPairs_of_no_sat {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) (heven : Even (l - t))
    (h_lt : 2 * (expPoolPairs n l a).length < l - t)
    (hno : ∀ j : Fin (decomposeCol a).blocks.length, ¬ IsSatBlock n l a j) :
    expPoolPairs n l a = freePoolPairs n a := by
  have hmem : ∀ q ∈ freePoolPairs n a, q ∈ expPoolPairs n l a := by
    intro q hq
    by_contra hnot
    have hlt_q : 2 * ((expPoolPairs n l a).filter (fun p ↦ decide (p.1 < q.1))).length < l - t :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 List.filter_sublist.length_le) h_lt
    obtain ⟨j, _, hj⟩ := exists_satBlock_of_not_mem_expPoolPairs ha hsym heven hq hnot hlt_q
    exact hno j hj
  have hsub := expPoolPairs_sublist n l a
  have hcard : (expPoolPairs n l a).length = (freePoolPairs n a).length := by
    classical
    have hn1 : (expPoolPairs n l a).Nodup :=
      ((pairwise_fst_lt_freePoolPairs n a).nodup.of_map _).sublist hsub
    have hn2 : (freePoolPairs n a).Nodup := (pairwise_fst_lt_freePoolPairs n a).nodup.of_map _
    have hfin : (expPoolPairs n l a).toFinset = (freePoolPairs n a).toFinset := by
      ext q; simp only [List.mem_toFinset]
      exact ⟨fun hm ↦ hsub.subset hm, hmem q⟩
    simpa [List.toFinset_card_of_nodup hn1, List.toFinset_card_of_nodup hn2] using
      congrArg Finset.card hfin
  exact hsub.eq_of_length hcard

/-- Exact pair-count equality `2 * (expPoolPairs n l a).length = l - t` for every admissible
symplectic column `a` of length `t ≤ min l (2 * n - l)` with `Even (l - t)`. -/
theorem length_expPoolPairs_eq {n l t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) :
    2 * (expPoolPairs n l a).length = l - t := by
  classical
  have ⟨htl, htn⟩ := le_min_iff.mp ht
  have hle : 2 * (expPoolPairs n l a).length ≤ l - t := by
    rw [← length_expPool, ← ha.1]; exact length_expPool_le n l a
  by_contra hne
  have hlt : 2 * (expPoolPairs n l a).length < l - t := lt_of_le_of_ne hle hne
  have hlt_2n : 2 * (expPoolPairs n l a).length < 2 * n - 2 * t := by omega
  by_cases hsat : ∃ j : Fin (decomposeCol a).blocks.length, IsSatBlock n l a j
  · let S : Finset (Fin (decomposeCol a).blocks.length) := Finset.univ.filter (IsSatBlock n l a)
    have hS : S.Nonempty := by rcases hsat with ⟨j, hj⟩; exact ⟨j, by simp [S, hj]⟩
    let jstar := S.max' hS
    have hjstar_sat : IsSatBlock n l a jstar := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hjstar_max : ∀ j, IsSatBlock n l a j → j ≤ jstar :=
      fun j hj ↦ S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    let d := decomposeCol a
    let B := d.blocks[jstar.1].start
    let L := d.blocks[jstar.1].len
    let P := d.prefixLen jstar.1
    have hc := isCanonical_decomposeCol ha.2.1 fun x hx ↦ (ha.2.2 x hx).1
    have hblk := hc.2.2.2.1 d.blocks[jstar.1] (List.getElem_mem jstar.isLt)
    have hB_odd : ¬ Even B := hblk.1
    have hsym_d : IsSymplecticCol d.toList := by
      dsimp only [d]; rw [toList_decomposeCol]; exact hsym
    have hspec := d.blockCap_spec hc hsym_d jstar
    have hP_len : P + L ≤ t := by
      have hsub := take_sum_length_add_le jstar.isLt
        (le_rfl : d.blocks.length ≤ d.blocks.length)
      have htot := congrArg List.length (toList_decomposeCol a)
      rw [SymplecticBlockDecomp.toList_def, List.length_append, List.length_flatten,
        List.map_map, ha.1] at htot
      have hmap : d.blocks.map (List.length ∘ PairedBlock.toList) =
          d.blocks.map PairedBlock.length :=
        List.map_congr_left fun blk _ ↦ blk.length_toList
      rw [List.take_length] at hsub
      rw [hmap] at htot
      dsimp only [P, L, d] at hsub htot ⊢
      rw [SymplecticBlockDecomp.prefixLen_def]
      rw [PairedBlock.length_def] at hsub
      omega
    have hB_mem : B ∈ a := by
      obtain ⟨hltB, hgetB⟩ := decomposeCol_getElem_prefixLen a jstar.isLt (by omega : 0 < L)
      have hltB0 : P < a.length := by simpa [P, d, Nat.add_zero] using hltB
      have hgetB' : a[P]'hltB0 = B := by simpa [P, B, d, Nat.add_zero] using hgetB
      exact hgetB' ▸ List.getElem_mem hltB0
    have hBL_bnd : B + L ≤ 2 * n + 1 := by
      obtain ⟨hltBL, hgetBL⟩ := decomposeCol_getElem_prefixLen a jstar.isLt
        (by omega : L - 1 < L)
      have hmem := hgetBL ▸ List.getElem_mem hltBL
      have hbnd := (ha.2.2 _ hmem).2
      have hL2 : 2 ≤ L := hblk.2.2.1
      dsimp only [B, L, d] at hbnd ⊢
      omega
    have h_all_above : ∀ q ∈ freePoolPairs n a, B ≤ q.1 → q ∈ expPoolPairs n l a := by
      intro q hq hBq
      by_contra hnot
      have hq_ne_B : q.1 ≠ B := fun heq ↦ (mem_freePoolPairs_spec hq).2.2.2.2.2.1 |>
        fun hq_free ↦ (mem_freePool_iff.mp hq_free).2.2.1 (heq ▸ hB_mem)
      have hB_lt_q : B < q.1 := lt_of_le_of_ne hBq hq_ne_B.symm
      have hlt_q : 2 * ((expPoolPairs n l a).filter (fun p ↦ decide (p.1 < q.1))).length < l - t :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 List.filter_sublist.length_le) hlt
      obtain ⟨j', hq_lt_j', hj'_sat⟩ :=
        exists_satBlock_of_not_mem_expPoolPairs ha hsym heven hq hnot hlt_q
      have hj'_gt : jstar < j' := by
        refine Fin.lt_def.mpr ?_
        by_contra hle'
        rcases eq_or_lt_of_le (show j'.1 ≤ jstar.1 by omega) with heq | hlt'
        · have heq' : (decomposeCol a).blocks[j'.1].start = B := by
            dsimp only [B, d]; rw [show j' = jstar from Fin.ext heq]
          omega
        · have hlt_B := block_start_strictMono hc hlt' jstar.isLt
          dsimp only [B, d] at hB_lt_q
          omega
      exact (not_le_of_gt hj'_gt) (hjstar_max j' hj'_sat)
    have heq_above : (expPoolPairs n l a).filter (fun p ↦ decide (B ≤ p.1)) =
        (freePoolPairs n a).filter (fun p ↦ decide (B ≤ p.1)) := by
      classical
      have hsub := (expPoolPairs_sublist n l a).filter (fun p ↦ decide (B ≤ p.1))
      refine hsub.eq_of_length (le_antisymm hsub.length_le ?_)
      have hn1 : ((freePoolPairs n a).filter (fun p ↦ decide (B ≤ p.1))).Nodup :=
        ((pairwise_fst_lt_freePoolPairs n a).nodup.of_map _).sublist List.filter_sublist
      have hn2 : ((expPoolPairs n l a).filter (fun p ↦ decide (B ≤ p.1))).Nodup :=
        hn1.sublist hsub
      rw [← List.toFinset_card_of_nodup hn1, ← List.toFinset_card_of_nodup hn2]
      refine Finset.card_le_card fun q hq ↦ ?_
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq ⊢
      exact ⟨h_all_above q hq.1 hq.2, hq.2⟩
    have h2n1_odd : ¬ Even (2 * n + 1) := by
      rw [Nat.even_add_one]; exact not_not.mpr (even_two_mul n)
    have hIco_free : (freePool n a).filter (fun x ↦ decide (B ≤ x)) =
        (freePool n a).filter (fun x ↦ decide (B ≤ x ∧ x < 2 * n + 1)) :=
      List.filter_congr fun x hx ↦ by
        have hb := (mem_freePool_bounds hx).2; simp [show x < 2 * n + 1 by omega]
    have hIco_a : a.filter (fun z ↦ decide (B ≤ z)) =
        a.filter (fun z ↦ decide (B ≤ z ∧ z < 2 * n + 1)) :=
      List.filter_congr fun z hz ↦ by
        have hb := (ha.2.2 z hz).2; simp [show z < 2 * n + 1 by omega]
    have hcard_free := card_freePool_Ico_block_ge ha.2.1 (fun x hx ↦ (ha.2.2 x hx).1)
      (j := jstar) h2n1_odd le_rfl hBL_bnd
    dsimp only at hcard_free
    dsimp only [B, L, P, d] at *
    rw [← hIco_free, ← hIco_a, (length_a_filter_ge_of_prefixLen ha.2.1
      fun x hx ↦ (ha.2.2 x hx).1).1, ha.1] at hcard_free
    have hge_exp : ((expPool n l a).filter
        (fun x ↦ decide ((decomposeCol a).blocks[jstar.1].start ≤ x))).length =
        ((freePool n a).filter
          (fun x ↦ decide ((decomposeCol a).blocks[jstar.1].start ≤ x))).length := by
      rw [length_expPool_filter_ge_of_odd n l a hB_odd,
        length_freePool_filter_ge_of_odd n a hB_odd, heq_above]
    have hlt_exp : ((expPool n l a).filter
        (fun x ↦ decide (x < (decomposeCol a).blocks[jstar.1].start))).length =
        (decomposeCol a).blockCap jstar := by
      rw [length_expPool_filter_lt_of_odd n l a hB_odd]
      rw [isSatBlock_def] at hjstar_sat
      exact hjstar_sat
    have hsum_exp := length_filter_lt_add_ge (expPool n l a) (decomposeCol a).blocks[jstar.1].start
    rw [length_expPool] at hsum_exp
    omega
  · have heq_pairs := expPoolPairs_eq_freePoolPairs_of_no_sat ha hsym heven hlt
      fun j hj ↦ hsat ⟨j, hj⟩
    have hfree_low := two_mul_sub_two_mul_le_length_freePool ha
    rw [length_freePool_eq_two_mul_pairs, ← heq_pairs] at hfree_low
    omega

/-- Exact length `(expPool n l a).length = l - t` for every admissible symplectic column `a`. -/
theorem length_expPool_eq {n l t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) :
    (expPool n l a).length = l - t := by
  rw [length_expPool]
  exact length_expPoolPairs_eq ha hsym hl ht heven

/-- Exact length `(expCol n l a).length = l` for every admissible symplectic column `a`. -/
theorem length_expCol_eq {n l t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) :
    (expCol n l a).length = l := by
  rw [length_expCol ha, ha.1, length_expPool_eq ha hsym hl ht heven]
  have htl : t ≤ l := le_trans ht (min_le_left _ _)
  omega

/-- The expanded column `expCol n l a` is a strict bounded column of length `l` in `{1, …, 2n}`. -/
theorem isStrictBoundedColumn_expCol {n l t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) :
    IsStrictBoundedColumn n l (expCol n l a) :=
  ⟨length_expCol_eq ha hsym hl ht heven, pairwise_lt_expCol n l a, fun _ hx ↦ mem_expCol_bounds hx⟩

end Papers.arxiv_2606_24840
