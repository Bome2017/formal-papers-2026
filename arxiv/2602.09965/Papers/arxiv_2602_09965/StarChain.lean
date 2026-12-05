module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09965.StarTransposition

/-!
# $\Sigma E$-Chains of 2-Set Star Transposition Graphs

Formalizes the $\Sigma E$-chain embeddings $\kappa_k^j$, disjoint neighborliness (and the
`(\ref{z2})` correction), and disjoint fragmentality partitions from Section 8 (`\label{Cs}`,
lines 384–413 and 424–426) of Italo J. Dejter, *"List and total colorings of multiset
permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`).

## Main declarations

- **Shift and neighboring embeddings**: `shiftSym`, `shiftSym_def`, `shiftSym_apply`,
  `shiftSym_last`, `kappaMap`, `kappaMap_def`, `kappaMap_apply_lt`, `kappaMap_apply_ge`,
  `kappaMap_adj_iff`, `kappaEmb`, `kappaEmb_def`, `kappaEmb_apply`, `disjoint_range_kappaEmb`,
  `pairwiseDisjoint_range_kappaEmb`, `mem_range_kappaEmb_iff`.
- **Open neighborhoods and corrected neighborliness**: `extNeighbors`, `extNeighbors_def`,
  `mem_extNeighbors_iff`, `extNeighbors_kappaEmb_fst_eq`, `pairwiseDisjoint_extNeighbors_kappaEmb`,
  `disjoint_sigmaSet_two_mul_add_one`, `iUnion_extNeighbors_kappaEmb`, `extNeighborsKappaEmbEquiv`,
  `card_extNeighbors_kappaEmb`, `card_iUnion_singleton_extNeighbors_two`,
  `card_sigmaSet_three_two`, `ne_iUnion_singleton_extNeighbors_sigmaSet_two`,
  `ne_iUnion_extNeighbors_sigmaSet_two`, `kappaEmb_two_val_two`.
- **Disjoint fragmentality partitions**: `fragSwap`, `fragSwap_def`, `fragSwap_zero`,
  `fragEmb`, `fragEmb_def`, `fragEmb_apply`, `FragIndex`, `instFintypeFragIndex`,
  `fragEmb_mem_sigmaSet`, `pairwiseDisjoint_fragEmb_image_sigmaSet`,
  `iUnion_fragEmb_image_sigmaSet`, `card_fragIndex_eq`, `exists_fragEmb_partition_any`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 8 (`\label{Cs}`, lines 384–413, 424–426): `kappaEmb`, `iUnion_extNeighbors_kappaEmb`,
  `kappaEmb_two_val_two`, `fragEmb`, `exists_fragEmb_partition_any`.

## Formalization notes

- Display `(\ref{z2})` (line 399) sums over $j = 1, \dots, k - 1$ instead of all $k + 1$ shifts
  and equates the neighborhood union to $\Sigma_k^{k+1}$ rather than
  $\Sigma_{2k}^{k+1} \sqcup \Sigma_{2k+1}^{k+1}$; for $k = 2$, the union over $j \in \{1\}$ has
  size $12 \ne 18 = |\Sigma_2^3|$ (`ne_iUnion_singleton_extNeighbors_sigmaSet_two`,
  `ne_iUnion_extNeighbors_sigmaSet_two`).
-/

public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. $\Sigma E$-Chains: `kappaEmb`, Neighborliness, Counterexample, and Fragmentality -/

section SigmaEChain

/-- Cyclic symbol shift on `Fin (k + 1)` mapping `k ↦ j` and `x < k ↦ (x + j + 1) mod (k + 1)`.
-/
@[expose] def shiftSym (k : ℕ) (j : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) where
  toFun x := ⟨(x.val + j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  invFun y := ⟨(y.val + 2 * k + 1 - j.val) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  left_inv x := Fin.ext <| by
    dsimp only; have hx := x.isLt; have hj := j.isLt
    rcases Nat.lt_or_ge (x.val + j.val + 1) (k + 1) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt,
        show x.val + j.val + 1 + 2 * k + 1 - j.val = x.val + 2 * (k + 1) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    · have hm : (x.val + j.val + 1) % (k + 1) = x.val + j.val + 1 - (k + 1) := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hm, show x.val + j.val + 1 - (k + 1) + 2 * k + 1 - j.val = x.val + (k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  right_inv y := Fin.ext <| by
    dsimp only; have hy := y.isLt; have hj := j.isLt
    have hm : ((y.val + 2 * k + 1 - j.val) % (k + 1) + j.val + 1) % (k + 1) =
        ((y.val + 2 * k + 1 - j.val) + j.val + 1) % (k + 1) := by
      simp [Nat.add_assoc, Nat.mod_add_mod]
    rw [hm, show y.val + 2 * k + 1 - j.val + j.val + 1 = y.val + 2 * (k + 1) by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

theorem shiftSym_def (k : ℕ) (j x : Fin (k + 1)) :
    shiftSym k j x = ⟨(x.val + j.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := rfl

@[simp, grind =]
theorem shiftSym_apply (k : ℕ) (j x : Fin (k + 1)) :
    (shiftSym k j x).val = (x.val + j.val + 1) % (k + 1) := rfl

@[simp, grind =]
theorem shiftSym_last (k : ℕ) (j : Fin (k + 1)) :
    shiftSym k j ⟨k, Nat.lt_succ_self k⟩ = j := Fin.ext <| by
  rw [shiftSym_apply, show k + j.val + 1 = j.val + (k + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem shiftSym_ne_of_lt (k : ℕ) (j : Fin (k + 1)) {x : ℕ} (hx : x < k) :
    shiftSym k j ⟨x, by omega⟩ ≠ j := fun h ↦ by
  have h1 := congrArg Fin.val ((shiftSym k j).injective (h.trans (shiftSym_last k j).symm))
  simp only at h1; omega

/-- Embedding map `κ_k^j : V_k^2 → V_{k+1}^2` from display `(\ref{z3})`, shifting the first
`2 * k` entries by `j + 1 mod (k + 1)` and appending `j, j` at positions `2 * k, 2 * k + 1`. -/
@[expose] def kappaMap (k : ℕ) (j : Fin (k + 1)) (v : MultisetPerm k 2) :
    MultisetPerm (k + 1) 2 where
  toFun r :=
    if _ : r.val < 2 * k then shiftSym k j ⟨(v ⟨r.val, by omega⟩).val, by omega⟩ else j
  card_filter_eq c := by
    let f : Fin ((k + 1) * 2) → Fin (k + 1) := fun r ↦
      if _ : r.val < 2 * k then shiftSym k j ⟨(v ⟨r.val, by omega⟩).val, by omega⟩ else j
    change (Finset.univ.filter fun r ↦ f r = c).card = 2
    by_cases hcj : c = j
    · rcases hcj with rfl
      have heq : Finset.univ.filter (fun r ↦ f r = c) =
          {⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, f]
        split_ifs with hr
        · refine ⟨fun h ↦ absurd h (shiftSym_ne_of_lt k c (v ⟨r.val, by omega⟩).isLt), ?_⟩
          rintro (rfl | rfl) <;> simp at hr
        · refine ⟨fun _ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> rfl⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hr) with h1 | h1
          · exact Or.inl (Fin.ext h1.symm)
          · exact Or.inr (Fin.ext (by dsimp; omega))
      rw [heq, Finset.card_pair (Fin.ne_of_val_ne (by simp))]
    · let d := (shiftSym k j).symm c
      have hd_ne : d ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h ↦
        hcj (by rw [← shiftSym_last k j, ← h, (shiftSym k j).apply_symm_apply])
      have hd_lt : d.val < k := by have := Fin.val_ne_of_ne hd_ne; dsimp at this; omega
      have hmem_lt : ∀ r : Fin ((k + 1) * 2), f r = c → r.val < 2 * k := fun r hr ↦ by
        simp only [f] at hr; split_ifs at hr with hlt
        · exact hlt
        · exact absurd hr (Ne.symm hcj)
      trans (Finset.univ.filter fun s : Fin (k * 2) ↦ v s = ⟨d.val, hd_lt⟩).card
      · refine Finset.card_bij
          (fun r hr ↦ ⟨r.val, by have := hmem_lt r (Finset.mem_filter.mp hr).2; omega⟩)
          (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun s hs ↦ ?_)
        · have hr' := (Finset.mem_filter.mp hr).2
          simp only [f] at hr'; split_ifs at hr' with hr_lt
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hsd :
                shiftSym k j ⟨(v ⟨r.val, by omega⟩).val, by omega⟩ = shiftSym k j d := by
              simpa [d] using hr'
            have hval := congrArg Fin.val ((shiftSym k j).injective hsd)
            exact Fin.ext (by simp only at hval; exact hval)
          · exact absurd hr' (Ne.symm hcj)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨⟨s.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
          simp only [f]; split_ifs with hs_lt
          · have hs_eq : (⟨(v ⟨s.val, by omega⟩).val, by omega⟩ : Fin (k + 1)) = d :=
              Fin.ext (by simpa using congrArg Fin.val hs)
            rw [hs_eq]; exact (shiftSym k j).apply_symm_apply c
          · exact absurd (by omega) hs_lt
      · exact v.card_filter_coe_eq ⟨d.val, hd_lt⟩

theorem kappaMap_def (k : ℕ) (j : Fin (k + 1)) (v : MultisetPerm k 2) :
    kappaMap k j v =
      { toFun := fun r ↦
          if _ : r.val < 2 * k then shiftSym k j ⟨(v ⟨r.val, by omega⟩).val, by omega⟩ else j
        card_filter_eq := (kappaMap k j v).card_filter_eq } := rfl

@[simp, grind =]
theorem kappaMap_apply_lt (k : ℕ) (j : Fin (k + 1)) (v : MultisetPerm k 2)
    {r : Fin ((k + 1) * 2)} (hr : r.val < 2 * k) :
    kappaMap k j v r = shiftSym k j ⟨(v ⟨r.val, by omega⟩).val, by omega⟩ := by
  change (if _ : r.val < 2 * k then
    shiftSym k j ⟨(v ⟨r.val, by omega⟩).val, by omega⟩ else j) = _
  split_ifs; rfl

@[simp, grind =]
theorem kappaMap_apply_ge (k : ℕ) (j : Fin (k + 1)) (v : MultisetPerm k 2)
    {r : Fin ((k + 1) * 2)} (hr : 2 * k ≤ r.val) :
    kappaMap k j v r = j := by
  change (if _ : r.val < 2 * k then
    shiftSym k j ⟨(v ⟨r.val, by omega⟩).val, by omega⟩ else j) = _
  split_ifs with hlt
  · omega
  · rfl

/-- `kappaMap k j` preserves and reflects adjacency between `ST_k^2` and `ST_{k+1}^2`. -/
theorem kappaMap_adj_iff (k : ℕ) (j : Fin (k + 1)) (u v : MultisetPerm k 2) :
    (starTranspositionGraph (k + 1) 2).Adj (kappaMap k j u) (kappaMap k j v) ↔
      (starTranspositionGraph k 2).Adj u v := by
  cases k with
  | zero =>
    constructor
    · intro hadj
      rw [starTranspositionGraph_adj_iff (by omega) (by omega)] at hadj
      obtain ⟨i, _, hne, _⟩ := hadj
      exact absurd (by rw [kappaMap_apply_ge 0 j u (Nat.zero_le _),
        kappaMap_apply_ge 0 j u (Nat.zero_le _)]) hne
    · intro hadj
      have ⟨hpos, _⟩ := (involutionPermGraph_adj_iff (isPrefixInvolution_one (0 * 2))).mp hadj
      omega
  | succ m =>
    let k := m + 1
    have hk : 0 < k := Nat.succ_pos m
    rw [starTranspositionGraph_adj_iff hk (by omega),
      starTranspositionGraph_adj_iff (Nat.succ_pos k) (by omega)]
    constructor
    · rintro ⟨i, hiz, hne, heq⟩
      have hi_lt : i.val < 2 * k := by
        by_contra hge
        have hu0_ne_j : kappaMap k j u (MultisetPerm.zeroFin (Nat.succ_pos k) (by omega)) ≠ j := by
          rw [kappaMap_apply_lt k j u (by rw [MultisetPerm.val_zeroFin]; omega)]
          exact shiftSym_ne_of_lt k j (u _).isLt
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with hi2k | hi2k1
        · have heq2k := congrArg (· ⟨2 * k, by omega⟩) heq
          rw [show i = ⟨2 * k, by omega⟩ from Fin.ext hi2k.symm, MultisetPerm.swapZero_apply_self,
            kappaMap_apply_ge k j v (by dsimp; omega)] at heq2k
          exact hu0_ne_j heq2k.symm
        · have heq2k1 := congrArg (· ⟨2 * k + 1, by omega⟩) heq
          have hiv : i.val = 2 * k + 1 := by have := i.isLt; omega
          rw [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext hiv, MultisetPerm.swapZero_apply_self,
            kappaMap_apply_ge k j v (by dsimp; omega)] at heq2k1
          exact hu0_ne_j heq2k1.symm
      refine ⟨⟨i.val, by omega⟩, fun h ↦ hiz (Fin.ext (by simpa using congrArg Fin.val h)), ?_,
        MultisetPerm.ext fun r ↦ ?_⟩
      · intro h; apply hne
        rw [kappaMap_apply_lt k j u (by rw [MultisetPerm.val_zeroFin]; omega),
          kappaMap_apply_lt k j u hi_lt]
        exact congrArg (fun x : Fin k ↦ shiftSym k j ⟨x.val, by omega⟩)
          (Fin.ext (congrArg Fin.val h))
      · have hr := congrArg (· ⟨r.val, by omega⟩) heq
        have hrlt : r.val < k * 2 := r.isLt
        rw [kappaMap_apply_lt k j v (by dsimp; omega), MultisetPerm.swapZero_apply] at hr
        have hsw :
            (Equiv.swap (MultisetPerm.zeroFin (Nat.succ_pos k) (by omega)) i
              ⟨r.val, by omega⟩).val =
            (Equiv.swap (MultisetPerm.zeroFin hk (by omega)) ⟨i.val, by omega⟩ r).val := by
          simp only [Equiv.swap_apply_def, Fin.ext_iff, MultisetPerm.val_zeroFin]
          split_ifs <;> simp_all
        rw [kappaMap_apply_lt k j u (by rw [hsw]; omega)] at hr
        have hval := congrArg Fin.val ((shiftSym k j).injective hr)
        exact Fin.ext (by simpa [MultisetPerm.swapZero_apply, hsw] using hval)
    · rintro ⟨i, hiz, hne, heq⟩
      refine ⟨⟨i.val, by omega⟩, fun h ↦ hiz (Fin.ext (by simpa using congrArg Fin.val h)), ?_,
        MultisetPerm.ext fun r ↦ ?_⟩
      · rw [kappaMap_apply_lt k j u (by rw [MultisetPerm.val_zeroFin]; omega),
          kappaMap_apply_lt k j u (by dsimp; omega)]
        intro h; apply hne
        have hval := congrArg Fin.val ((shiftSym k j).injective h)
        simp only at hval
        rw [show MultisetPerm.zeroFin hk (by omega) = ⟨0, by omega⟩ from
          Fin.ext (MultisetPerm.val_zeroFin hk _)]
        exact Fin.ext hval
      · rw [MultisetPerm.swapZero_apply]
        by_cases hr_lt : r.val < 2 * k
        · have hsw :
              (Equiv.swap (MultisetPerm.zeroFin (Nat.succ_pos k) (by omega))
                ⟨i.val, by omega⟩ r).val =
              (Equiv.swap (MultisetPerm.zeroFin hk (by omega)) i ⟨r.val, by omega⟩).val := by
            simp only [Equiv.swap_apply_def, Fin.ext_iff, MultisetPerm.val_zeroFin]
            split_ifs <;> simp_all
          rw [kappaMap_apply_lt k j v hr_lt, kappaMap_apply_lt k j u (by rw [hsw]; omega)]
          have hv := congrArg (· ⟨r.val, by omega⟩) heq
          rw [MultisetPerm.swapZero_apply] at hv
          congr 1; exact Fin.ext (by simpa [hsw] using congrArg Fin.val hv)
        · have hne0 : r ≠ MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) := fun h ↦
            hr_lt (by rw [h, MultisetPerm.val_zeroFin]; omega)
          have hnei : r ≠ ⟨i.val, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hnei,
            kappaMap_apply_ge k j v (Nat.le_of_not_lt hr_lt),
            kappaMap_apply_ge k j u (Nat.le_of_not_lt hr_lt)]

/-- Induced subgraph embedding `κ_k^j : ST_k^2 ↪g ST_{k+1}^2`. -/
@[expose] def kappaEmb (k : ℕ) (j : Fin (k + 1)) :
    starTranspositionGraph k 2 ↪g starTranspositionGraph (k + 1) 2 where
  toFun := kappaMap k j
  inj' u v h := MultisetPerm.ext fun r ↦ by
    have hr := congrArg (fun w : MultisetPerm (k + 1) 2 ↦ w ⟨r.val, by omega⟩) h
    rw [kappaMap_apply_lt k j u (by dsimp; omega),
      kappaMap_apply_lt k j v (by dsimp; omega)] at hr
    exact Fin.ext (by simpa using congrArg Fin.val ((shiftSym k j).injective hr))
  map_rel_iff' {u v} := kappaMap_adj_iff k j u v

theorem kappaEmb_def (k : ℕ) (j : Fin (k + 1)) :
    (kappaEmb k j : MultisetPerm k 2 → MultisetPerm (k + 1) 2) = kappaMap k j := rfl

@[simp, grind =]
theorem kappaEmb_apply (k : ℕ) (j : Fin (k + 1)) (v : MultisetPerm k 2) :
    kappaEmb k j v = kappaMap k j v := rfl

/-- Disjointness property (a) of the neighboring embeddings `κ_k^j`: distinct `j₁ ≠ j₂` have
disjoint ranges. -/
theorem disjoint_range_kappaEmb (k : ℕ) {j₁ j₂ : Fin (k + 1)} (hne : j₁ ≠ j₂) :
    Disjoint (Set.range (kappaEmb k j₁)) (Set.range (kappaEmb k j₂)) := by
  refine Set.disjoint_left.mpr ?_
  rintro w ⟨u, rfl⟩ ⟨v, hv⟩
  have h0 := congrArg (· ⟨2 * k, by omega⟩) hv
  rw [kappaEmb_apply, kappaEmb_apply, kappaMap_apply_ge k j₁ u (by dsimp; omega),
    kappaMap_apply_ge k j₂ v (by dsimp; omega)] at h0
  exact hne h0.symm

/-- The ranges `Set.range (kappaEmb k j)` are pairwise disjoint across `j : Fin (k + 1)`. -/
theorem pairwiseDisjoint_range_kappaEmb (k : ℕ) :
    (Set.univ : Set (Fin (k + 1))).PairwiseDisjoint (fun j ↦ Set.range (kappaEmb k j)) :=
  fun _ _ _ _ hij ↦ disjoint_range_kappaEmb k hij

/-- Characterization of `Set.range (kappaEmb k j)`: `u` lies in the range iff `u` has symbol `j`
at positions `2 * k` and `2 * k + 1`. -/
theorem mem_range_kappaEmb_iff (k : ℕ) (j : Fin (k + 1)) (u : MultisetPerm (k + 1) 2) :
    u ∈ Set.range (kappaEmb k j) ↔
      u ⟨2 * k, by omega⟩ = j ∧ u ⟨2 * k + 1, by omega⟩ = j := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨by simp [kappaMap_apply_ge], by simp [kappaMap_apply_ge]⟩
  · rintro ⟨h1, h2⟩
    have hlt_ne : ∀ r : Fin (k * 2), u ⟨r.val, by omega⟩ ≠ j := fun r hr ↦ by
      let S : Finset (Fin ((k + 1) * 2)) :=
        {⟨r.val, by omega⟩, ⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩}
      have hSsub : S ⊆ Finset.univ.filter fun p ↦ u p = j := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton, S] at hp
        rcases hp with rfl | rfl | rfl <;> simp [hr, h1, h2]
      have hcard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
          Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]
      have hle := Finset.card_le_card hSsub
      rw [hcard, u.card_filter_coe_eq j] at hle; omega
    let pre : Fin (k * 2) → Fin k := fun r ↦
      let y := (shiftSym k j).symm (u ⟨r.val, by omega⟩)
      have hy_ne : y ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h ↦
        hlt_ne r (by rw [← shiftSym_last k j, ← h, (shiftSym k j).apply_symm_apply])
      ⟨y.val, by have := Fin.val_ne_of_ne hy_ne; dsimp at this; omega⟩
    let v : MultisetPerm k 2 :=
      { toFun := pre
        card_filter_eq := fun c ↦ by
          trans (Finset.univ.filter fun p : Fin ((k + 1) * 2) ↦
            u p = shiftSym k j ⟨c.val, by omega⟩).card
          · refine Finset.card_bij (fun r _ ↦ ⟨r.val, by omega⟩) (fun r hr ↦ ?_)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (fun p hp ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pre] at hr ⊢
              have hy : (shiftSym k j).symm (u ⟨r.val, by omega⟩) = ⟨c.val, by omega⟩ :=
                Fin.ext (by simpa using congrArg Fin.val hr)
              rw [← hy, (shiftSym k j).apply_symm_apply]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              have hne_j : u p ≠ j := hp ▸ shiftSym_ne_of_lt k j c.isLt
              have hp_lt : p.val < 2 * k := by
                by_contra hge
                rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with hp2k | hp2k1
                · exact hne_j (by rw [show p = ⟨2 * k, by omega⟩ from Fin.ext hp2k.symm, h1])
                · have hpv : p.val = 2 * k + 1 := by have := p.isLt; omega
                  exact hne_j (by rw [show p = ⟨2 * k + 1, by omega⟩ from Fin.ext hpv, h2])
              refine ⟨⟨p.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                Fin.ext rfl⟩
              simp only [pre]
              have hsym : (shiftSym k j).symm (u ⟨p.val, by omega⟩) = ⟨c.val, by omega⟩ :=
                (shiftSym k j).symm_apply_eq.mpr hp
              exact Fin.ext (by simpa using congrArg Fin.val hsym)
          · exact u.card_filter_coe_eq _ }
    refine ⟨v, MultisetPerm.ext fun r ↦ ?_⟩
    rw [kappaEmb_apply]
    by_cases hr : r.val < 2 * k
    · rw [kappaMap_apply_lt k j v hr]
      have hpre : (⟨(v ⟨r.val, by omega⟩).val, by omega⟩ : Fin (k + 1)) =
          (shiftSym k j).symm (u ⟨r.val, by omega⟩) := Fin.ext (by simp [v, pre])
      rw [hpre, (shiftSym k j).apply_symm_apply]
    · rw [kappaMap_apply_ge k j v (Nat.le_of_not_lt hr)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hr) with hr2k | hr2k1
      · exact (show r = ⟨2 * k, by omega⟩ from Fin.ext hr2k.symm) ▸ h1.symm
      · have hrv : r.val = 2 * k + 1 := by have := r.isLt; omega
        exact (show r = ⟨2 * k + 1, by omega⟩ from Fin.ext hrv) ▸ h2.symm

/-- Open external neighborhood `N(S) = {w ∉ S | ∃ u ∈ S, G.Adj u w}` of a vertex subset `S`. -/
@[expose] def extNeighbors {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  {w ∈ Sᶜ | ∃ u ∈ S, G.Adj u w}

theorem extNeighbors_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    extNeighbors G S = {w ∈ Sᶜ | ∃ u ∈ S, G.Adj u w} := rfl

@[simp, grind =]
theorem mem_extNeighbors_iff {V : Type*} {G : SimpleGraph V} {S : Set V} {w : V} :
    w ∈ extNeighbors G S ↔ w ∉ S ∧ ∃ u ∈ S, G.Adj u w := Iff.rfl

/-- Every vertex in the open neighborhood `N(κ_k^j(V_k^2))` has initial entry `w 0 = j`. -/
theorem extNeighbors_kappaEmb_fst_eq {k : ℕ} (hk : 0 < k) (j : Fin (k + 1))
    {w : MultisetPerm (k + 1) 2}
    (hw : w ∈ extNeighbors (starTranspositionGraph (k + 1) 2) (Set.range (kappaEmb k j))) :
    w ⟨0, by omega⟩ = j := by
  rw [mem_extNeighbors_iff] at hw
  obtain ⟨hw_not, u, hu, hadj⟩ := hw
  rw [mem_range_kappaEmb_iff] at hu hw_not
  rw [starTranspositionGraph_adj_iff (Nat.succ_pos k) (by omega)] at hadj
  obtain ⟨i, _, _, rfl⟩ := hadj
  have hi_ge : 2 * k ≤ i.val := by
    by_contra hi_lt; apply hw_not
    have h1 : (⟨2 * k, by omega⟩ : Fin ((k + 1) * 2)) ≠
        MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
      Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)
    have h2 : (⟨2 * k + 1, by omega⟩ : Fin ((k + 1) * 2)) ≠
        MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
      Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)
    exact ⟨by
        rw [MultisetPerm.swapZero_apply_of_ne _ _ u h1 (Fin.ne_of_val_ne (by dsimp; omega)),
          hu.1],
      by
        rw [MultisetPerm.swapZero_apply_of_ne _ _ u h2 (Fin.ne_of_val_ne (by dsimp; omega)),
          hu.2]⟩
  have h0 : (⟨0, by omega⟩ : Fin ((k + 1) * 2)) =
      MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
    Fin.ext (MultisetPerm.val_zeroFin _ _).symm
  rw [h0, MultisetPerm.swapZero_apply_zeroFin]
  rcases Nat.eq_or_lt_of_le hi_ge with hi2k | hi2k1
  · exact (show i = ⟨2 * k, by omega⟩ from Fin.ext hi2k.symm) ▸ hu.1
  · have hiv : i.val = 2 * k + 1 := by have := i.isLt; omega
    exact (show i = ⟨2 * k + 1, by omega⟩ from Fin.ext hiv) ▸ hu.2

/-- Disjointness of the open neighborhoods `N(κ_k^j(V_k^2))` across `j : Fin (k + 1)`. -/
theorem pairwiseDisjoint_extNeighbors_kappaEmb {k : ℕ} (hk : 0 < k) :
    (Set.univ : Set (Fin (k + 1))).PairwiseDisjoint
      (fun j ↦ extNeighbors (starTranspositionGraph (k + 1) 2) (Set.range (kappaEmb k j))) :=
  fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    hne ((extNeighbors_kappaEmb_fst_eq hk j₁ hw₁).symm.trans
      (extNeighbors_kappaEmb_fst_eq hk j₂ hw₂))

/-- Disjointness of `Σ_{2k}^{k+1}` and `Σ_{2k+1}^{k+1}` for `0 < k`. -/
theorem disjoint_sigmaSet_two_mul_add_one {k : ℕ} (hk : 0 < k) :
    Disjoint
      (MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨2 * k, by omega⟩)
      (MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨2 * k + 1, by omega⟩) :=
  MultisetPerm.pairwiseDisjoint_sigmaSet (k + 1) (Nat.succ_pos k)
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega))

/-- Repaired neighborliness property (b) for `κ_k^j`:
`⋃ j, N(κ_k^j(V_k^2)) = Σ_{2k}^{k+1} ∪ Σ_{2k+1}^{k+1}`. -/
theorem iUnion_extNeighbors_kappaEmb {k : ℕ} (hk : 0 < k) :
    (⋃ j : Fin (k + 1),
      extNeighbors (starTranspositionGraph (k + 1) 2) (Set.range (kappaEmb k j))) =
      MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨2 * k, by omega⟩ ∪
        MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨2 * k + 1, by omega⟩ := by
  ext w
  simp only [Set.mem_iUnion, mem_extNeighbors_iff, Set.mem_union, MultisetPerm.mem_sigmaSet_iff]
  constructor
  · rintro ⟨j, hw_not, u, hu, hadj⟩
    have hw0 := extNeighbors_kappaEmb_fst_eq hk j ⟨hw_not, u, hu, hadj⟩
    rw [mem_range_kappaEmb_iff] at hu hw_not
    rw [starTranspositionGraph_adj_iff (Nat.succ_pos k) (by omega)] at hadj
    obtain ⟨i, _, _, heq_w⟩ := hadj
    by_cases hi2k : i = ⟨2 * k, by omega⟩
    · right
      have hne0 : (⟨2 * k + 1, by omega⟩ : Fin ((k + 1) * 2)) ≠
          MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
        Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)
      have hnei : (⟨2 * k + 1, by omega⟩ : Fin ((k + 1) * 2)) ≠ i := by
        rw [hi2k]; exact Fin.ne_of_val_ne (by dsimp; omega)
      have h := MultisetPerm.swapZero_apply_of_ne (Nat.succ_pos k) (by omega) u hne0 hnei
      rw [← heq_w, hu.2] at h; exact hw0.trans h.symm
    · left
      have hne0 : (⟨2 * k, by omega⟩ : Fin ((k + 1) * 2)) ≠
          MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
        Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)
      have h := MultisetPerm.swapZero_apply_of_ne (Nat.succ_pos k) (by omega) u hne0 (Ne.symm hi2k)
      rw [← heq_w, hu.1] at h; exact hw0.trans h.symm
  · rintro (h2k | h2k1)
    · let j := w ⟨0, by omega⟩
      have hne_last : w ⟨2 * k + 1, by omega⟩ ≠ j := fun h ↦ by
        obtain ⟨_, _, huniq⟩ := MultisetPerm.existsUnique_eq_zero_of_two (Nat.succ_pos k) w
        have hi1 := huniq ⟨2 * k, by omega⟩ ⟨Fin.ne_of_val_ne (by dsimp; omega), h2k⟩
        have hi2 := huniq ⟨2 * k + 1, by omega⟩ ⟨Fin.ne_of_val_ne (by dsimp; omega), h.symm⟩
        have hval := congrArg Fin.val (hi1.trans hi2.symm); dsimp at hval; omega
      have hne_z : w (MultisetPerm.zeroFin (Nat.succ_pos k) (by omega)) ≠
          w ⟨2 * k + 1, by omega⟩ := by
        rw [show MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) = ⟨0, by omega⟩ from
          Fin.ext (MultisetPerm.val_zeroFin _ _)]
        exact hne_last.symm
      refine ⟨j, fun hmem ↦ hne_last ((mem_range_kappaEmb_iff k j w).mp hmem).2,
        w.swapZero (Nat.succ_pos k) (by omega) ⟨2 * k + 1, by omega⟩, ?_,
        (starTranspositionGraph_adj_swapZero (Nat.succ_pos k) (by omega) w hne_z).symm⟩
      rw [mem_range_kappaEmb_iff]
      have hne0 : (⟨2 * k, by omega⟩ : Fin ((k + 1) * 2)) ≠
          MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
        Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)
      refine ⟨?_, by rw [MultisetPerm.swapZero_apply_self]; rfl⟩
      rw [MultisetPerm.swapZero_apply_of_ne _ _ w hne0 (Fin.ne_of_val_ne (by dsimp; omega))]
      exact h2k.symm
    · let j := w ⟨0, by omega⟩
      have hne_prev : w ⟨2 * k, by omega⟩ ≠ j := fun h ↦ by
        obtain ⟨_, _, huniq⟩ := MultisetPerm.existsUnique_eq_zero_of_two (Nat.succ_pos k) w
        have hi1 := huniq ⟨2 * k, by omega⟩ ⟨Fin.ne_of_val_ne (by dsimp; omega), h.symm⟩
        have hi2 := huniq ⟨2 * k + 1, by omega⟩ ⟨Fin.ne_of_val_ne (by dsimp; omega), h2k1⟩
        have hval := congrArg Fin.val (hi1.trans hi2.symm); dsimp at hval; omega
      have hne_z : w (MultisetPerm.zeroFin (Nat.succ_pos k) (by omega)) ≠
          w ⟨2 * k, by omega⟩ := by
        rw [show MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) = ⟨0, by omega⟩ from
          Fin.ext (MultisetPerm.val_zeroFin _ _)]
        exact hne_prev.symm
      refine ⟨j, fun hmem ↦ hne_prev ((mem_range_kappaEmb_iff k j w).mp hmem).1,
        w.swapZero (Nat.succ_pos k) (by omega) ⟨2 * k, by omega⟩, ?_,
        (starTranspositionGraph_adj_swapZero (Nat.succ_pos k) (by omega) w hne_z).symm⟩
      rw [mem_range_kappaEmb_iff]
      have hne0 : (⟨2 * k + 1, by omega⟩ : Fin ((k + 1) * 2)) ≠
          MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
        Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)
      refine ⟨by rw [MultisetPerm.swapZero_apply_self]; rfl, ?_⟩
      rw [MultisetPerm.swapZero_apply_of_ne _ _ w hne0 (Fin.ne_of_val_ne (by dsimp; omega))]
      exact h2k1.symm

/-- Each open neighborhood `N(κ_k^j(V_k^2))` (`0 < k`) is in bijection with
`MultisetPerm k 2 × Fin 2`. -/
noncomputable def extNeighborsKappaEmbEquiv {k : ℕ} (hk : 0 < k) (j : Fin (k + 1)) :
    extNeighbors (starTranspositionGraph (k + 1) 2) (Set.range (kappaEmb k j)) ≃
      MultisetPerm k 2 × Fin 2 := by
  let g : MultisetPerm k 2 × Fin 2 →
      extNeighbors (starTranspositionGraph (k + 1) 2) (Set.range (kappaEmb k j)) := fun ⟨v, r⟩ ↦
    let i : Fin ((k + 1) * 2) := if r = 0 then ⟨2 * k, by omega⟩ else ⟨2 * k + 1, by omega⟩
    ⟨(kappaMap k j v).swapZero (Nat.succ_pos k) (by omega) i, by
      have hu0 : kappaMap k j v (MultisetPerm.zeroFin (Nat.succ_pos k) (by omega)) ≠ j := by
        rw [kappaMap_apply_lt k j v (by rw [MultisetPerm.val_zeroFin]; omega)]
        exact shiftSym_ne_of_lt k j (v _).isLt
      have hne0 : (kappaMap k j v) (MultisetPerm.zeroFin (Nat.succ_pos k) (by omega)) ≠
          (kappaMap k j v) i := by
        have hi_ge : 2 * k ≤ i.val := by dsimp [i]; split_ifs <;> dsimp <;> omega
        rw [kappaMap_apply_ge k j v hi_ge]; exact hu0
      rw [mem_extNeighbors_iff]
      refine ⟨fun hmem ↦ ?_, kappaMap k j v, ⟨v, rfl⟩,
        starTranspositionGraph_adj_swapZero (Nat.succ_pos k) (by omega) _ hne0⟩
      rw [mem_range_kappaEmb_iff] at hmem
      have hself : (kappaMap k j v).swapZero (Nat.succ_pos k) (by omega) i i = j := by
        dsimp [i]; split_ifs with hr
        · simpa [i, hr] using hmem.1
        · simpa [i, hr] using hmem.2
      rw [MultisetPerm.swapZero_apply_self] at hself; exact hu0 hself⟩
  refine (Equiv.ofBijective g ⟨?_, ?_⟩).symm
  · rintro ⟨v₁, r₁⟩ ⟨v₂, r₂⟩ heq
    have hw := congrArg Subtype.val heq
    dsimp [g] at hw
    have hr : r₁ = r₂ := by
      by_contra hne
      have hne0 : (⟨2 * k + 1, by omega⟩ : Fin ((k + 1) * 2)) ≠
          MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
        Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)
      have hnei : (⟨2 * k + 1, by omega⟩ : Fin ((k + 1) * 2)) ≠ ⟨2 * k, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      fin_cases r₁ <;> fin_cases r₂
      · exact hne rfl
      · have hval :
            ((kappaMap k j v₁).swapZero (Nat.succ_pos k) (by omega) ⟨2 * k, by omega⟩)
              ⟨2 * k + 1, by omega⟩ =
            ((kappaMap k j v₂).swapZero (Nat.succ_pos k) (by omega) ⟨2 * k + 1, by omega⟩)
              ⟨2 * k + 1, by omega⟩ := by
          have hw' := congrArg (· ⟨2 * k + 1, by omega⟩) hw
          split_ifs at hw' <;> first | exact hw' | simp_all [Fin.ext_iff]
        rw [MultisetPerm.swapZero_apply_of_ne _ _ _ hne0 hnei,
          kappaMap_apply_ge k j v₁ (by dsimp; omega), MultisetPerm.swapZero_apply_self,
          kappaMap_apply_lt k j v₂ (by rw [MultisetPerm.val_zeroFin]; omega)] at hval
        exact shiftSym_ne_of_lt k j (v₂ _).isLt hval.symm
      · have hval :
            ((kappaMap k j v₁).swapZero (Nat.succ_pos k) (by omega) ⟨2 * k + 1, by omega⟩)
              ⟨2 * k + 1, by omega⟩ =
            ((kappaMap k j v₂).swapZero (Nat.succ_pos k) (by omega) ⟨2 * k, by omega⟩)
              ⟨2 * k + 1, by omega⟩ := by
          have hw' := congrArg (· ⟨2 * k + 1, by omega⟩) hw
          split_ifs at hw' <;> first | exact hw' | simp_all [Fin.ext_iff]
        rw [MultisetPerm.swapZero_apply_self,
          kappaMap_apply_lt k j v₁ (by rw [MultisetPerm.val_zeroFin]; omega),
          MultisetPerm.swapZero_apply_of_ne _ _ _ hne0 hnei,
          kappaMap_apply_ge k j v₂ (by dsimp; omega)] at hval
        exact shiftSym_ne_of_lt k j (v₁ _).isLt hval
      · exact hne rfl
    subst hr
    refine Prod.ext ((kappaEmb k j).injective ?_) rfl
    have hsw := congrArg (fun x : MultisetPerm (k + 1) 2 ↦
      x.swapZero (Nat.succ_pos k) (by omega)
        (if r₁ = 0 then ⟨2 * k, by omega⟩ else ⟨2 * k + 1, by omega⟩)) hw
    simpa [MultisetPerm.swapZero_swapZero] using hsw
  · rintro ⟨w, hw_not, _, ⟨v, rfl⟩, hadj⟩
    rw [starTranspositionGraph_adj_iff (Nat.succ_pos k) (by omega)] at hadj
    obtain ⟨i, _, _, rfl⟩ := hadj
    have hi_ge : 2 * k ≤ i.val := by
      by_contra hi_lt; apply hw_not; rw [mem_range_kappaEmb_iff]
      have h1 : (⟨2 * k, by omega⟩ : Fin ((k + 1) * 2)) ≠
          MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
        Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)
      have h2 : (⟨2 * k + 1, by omega⟩ : Fin ((k + 1) * 2)) ≠
          MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
        Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)
      exact ⟨by
          rw [MultisetPerm.swapZero_apply_of_ne _ _ _ h1 (Fin.ne_of_val_ne (by dsimp; omega)),
            kappaEmb_apply, kappaMap_apply_ge k j v (by dsimp; omega)],
        by
          rw [MultisetPerm.swapZero_apply_of_ne _ _ _ h2 (Fin.ne_of_val_ne (by dsimp; omega)),
            kappaEmb_apply, kappaMap_apply_ge k j v (by dsimp; omega)]⟩
    rcases Nat.eq_or_lt_of_le hi_ge with hi2k | hi2k1
    · refine ⟨(v, 0), Subtype.ext ?_⟩
      simp [g, show i = ⟨2 * k, by omega⟩ from Fin.ext hi2k.symm]
    · refine ⟨(v, 1), Subtype.ext ?_⟩
      have hiv : i.val = 2 * k + 1 := by have := i.isLt; omega
      simp [g, show i = ⟨2 * k + 1, by omega⟩ from Fin.ext hiv]

/-- Cardinality of each open neighborhood `N(κ_k^j(V_k^2))` for `0 < k`: `2 * |V_k^2|`. -/
theorem card_extNeighbors_kappaEmb {k : ℕ} (hk : 0 < k) (j : Fin (k + 1)) :
    Nat.card (extNeighbors (starTranspositionGraph (k + 1) 2) (Set.range (kappaEmb k j))) =
      2 * Fintype.card (MultisetPerm k 2) := by
  rw [Nat.card_congr (extNeighborsKappaEmbEquiv hk j), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]

/-- Counterexample refuting display `(\ref{z2})` at `k = 2`: the single-term union over
`j ∈ {1}` has cardinality `12`, whereas `|Σ_2^3| = 18`. -/
theorem card_iUnion_singleton_extNeighbors_two :
    Nat.card (⋃ j ∈ ({⟨1, by omega⟩} : Set (Fin 3)),
      extNeighbors (starTranspositionGraph 3 2) (Set.range (kappaEmb 2 j))) = 12 := by
  have heq : (⋃ j ∈ ({⟨1, by omega⟩} : Set (Fin 3)),
      extNeighbors (starTranspositionGraph 3 2) (Set.range (kappaEmb 2 j))) =
      extNeighbors (starTranspositionGraph 3 2) (Set.range (kappaEmb 2 ⟨1, by omega⟩)) := by simp
  rw [heq, card_extNeighbors_kappaEmb (by omega), MultisetPerm.card_multisetPerm_two_two]

/-- Cardinality of `Σ_2^3`: `90 / 5 = 18`. -/
theorem card_sigmaSet_three_two :
    Nat.card (MultisetPerm.sigmaSet 3 (by omega) ⟨2, by omega⟩) = 18 := by
  rw [MultisetPerm.card_sigmaSet (hi := by decide), MultisetPerm.card_multisetPerm_three_two]

/-- Display `(\ref{z2})` fails at `k = 2` for the literal index `{1}`. -/
theorem ne_iUnion_singleton_extNeighbors_sigmaSet_two :
    (⋃ j ∈ ({⟨1, by omega⟩} : Set (Fin 3)),
      extNeighbors (starTranspositionGraph 3 2) (Set.range (kappaEmb 2 j))) ≠
      MultisetPerm.sigmaSet 3 (by omega) ⟨2, by omega⟩ := by
  intro h
  have hc := congrArg (fun S : Set (MultisetPerm 3 2) ↦ Nat.card S) h
  rw [card_iUnion_singleton_extNeighbors_two, card_sigmaSet_three_two] at hc; omega

/-- Even taking the full union over `Fin 3`, the open neighborhood union equals
`Σ_4^3 ∪ Σ_5^3`, not `Σ_2^3`. -/
theorem ne_iUnion_extNeighbors_sigmaSet_two :
    (⋃ j : Fin 3, extNeighbors (starTranspositionGraph 3 2) (Set.range (kappaEmb 2 j))) ≠
      MultisetPerm.sigmaSet 3 (by omega) ⟨2, by omega⟩ := by
  intro h
  have h1 := iUnion_extNeighbors_kappaEmb (by omega : 0 < 2)
  let v : MultisetPerm 3 2 :=
    (MultisetPerm.canonicalWord 3 2 two_pos).swapPos ⟨1, by omega⟩ ⟨4, by omega⟩
  have hv : v ∈ MultisetPerm.sigmaSet 3 (by omega) ⟨4, by omega⟩ := by
    rw [MultisetPerm.mem_sigmaSet_iff]
    decide
  have hmem : v ∈ MultisetPerm.sigmaSet 3 (by omega) ⟨2, by omega⟩ := by
    rw [← h, h1]; exact Or.inl hv
  exact Set.disjoint_left.mp
    (MultisetPerm.pairwiseDisjoint_sigmaSet 3 (by omega)
      (x := ⟨4, by omega⟩) (y := ⟨2, by omega⟩)
      (Fin.ne_of_val_ne (by decide)) (Fin.ne_of_val_ne (by decide))
      (Fin.ne_of_val_ne (by decide))) hv hmem

/-- Example 22 (`te021026.tex`, lines 406–410): at `k = 2, j = 2`, `κ_2^2` preserves the first
four entries and appends `2, 2`. -/
theorem kappaEmb_two_val_two (v : MultisetPerm 2 2) :
    (∀ r : Fin 4, kappaEmb 2 ⟨2, by omega⟩ v ⟨r.val, by omega⟩ = ⟨(v r).val, by omega⟩) ∧
      kappaEmb 2 ⟨2, by omega⟩ v ⟨4, by omega⟩ = ⟨2, by omega⟩ ∧
      kappaEmb 2 ⟨2, by omega⟩ v ⟨5, by omega⟩ = ⟨2, by omega⟩ := by
  refine ⟨fun r ↦ Fin.ext ?_, ?_, ?_⟩
  · rw [kappaEmb_apply, kappaMap_apply_lt 2 ⟨2, by omega⟩ v (by dsimp; omega), shiftSym_apply]
    have hvr : (v ⟨r.val, by omega⟩).val < 2 := (v _).isLt
    rw [show (v ⟨r.val, by omega⟩).val + 2 + 1 = (v ⟨r.val, by omega⟩).val + 3 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [kappaEmb_apply, kappaMap_apply_ge 2 ⟨2, by omega⟩ v (by dsimp; omega)]
  · rw [kappaEmb_apply, kappaMap_apply_ge 2 ⟨2, by omega⟩ v (by dsimp; omega)]

/-- Fragmentality position swap `(p, 2k)` in `Fin ((k + 1) * 2)`. -/
@[expose] def fragSwap (k : ℕ) (p : Fin (2 * k + 1)) : Equiv.Perm (Fin ((k + 1) * 2)) :=
  Equiv.swap ⟨p.val, by omega⟩ ⟨2 * k, by omega⟩

theorem fragSwap_def (k : ℕ) (p : Fin (2 * k + 1)) :
    fragSwap k p = Equiv.swap ⟨p.val, by omega⟩ ⟨2 * k, by omega⟩ := rfl

/-- `fragSwap k p` fixes position `0` whenever `0 < k` and `p.val ≠ 0`. -/
theorem fragSwap_zero {k : ℕ} (hk : 0 < k) {p : Fin (2 * k + 1)} (hp0 : p.val ≠ 0) :
    fragSwap k p (MultisetPerm.zeroFin (Nat.succ_pos k) (by omega)) =
      MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
  Equiv.swap_apply_of_ne_of_ne
    (Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; exact hp0)).symm
    (Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega)).symm

/-- Disjoint fragmentality embeddings `fragEmb` indexed by `(j, p)` with `p.val ≠ 0`. -/
@[expose] def fragEmb (k : ℕ) (hk : 0 < k) (j : Fin (k + 1))
    (p : {p : Fin (2 * k + 1) // p.val ≠ 0}) :
    starTranspositionGraph k 2 ↪g starTranspositionGraph (k + 1) 2 :=
  (tailPermActStarIso (Nat.succ_pos k) (by omega) (fragSwap k p.1)
    (fragSwap_zero hk p.2)).toEmbedding.comp (kappaEmb k j)

theorem fragEmb_def (k : ℕ) (hk : 0 < k) (j : Fin (k + 1))
    (p : {p : Fin (2 * k + 1) // p.val ≠ 0}) :
    (fragEmb k hk j p : MultisetPerm k 2 → MultisetPerm (k + 1) 2) =
      fun v ↦ (kappaMap k j v).permAct (fragSwap k p.1) := rfl

@[simp, grind =]
theorem fragEmb_apply (k : ℕ) (hk : 0 < k) (j : Fin (k + 1))
    (p : {p : Fin (2 * k + 1) // p.val ≠ 0}) (v : MultisetPerm k 2) :
    fragEmb k hk j p v = (kappaMap k j v).permAct (fragSwap k p.1) := rfl

private lemma fragEmb_eq_j_iff {k : ℕ} (hk : 0 < k) (j : Fin (k + 1))
    (p : {p : Fin (2 * k + 1) // p.val ≠ 0}) (v : MultisetPerm k 2) (r : Fin (2 * k + 1)) :
    fragEmb k hk j p v ⟨r.val, by omega⟩ = j ↔ r = p.1 := by
  rw [fragEmb_apply, MultisetPerm.permAct_apply]
  by_cases hrp : r = p.1
  · subst hrp
    rw [fragSwap, Equiv.swap_apply_left, kappaMap_apply_ge k j v (by dsimp; omega)]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have hne_p : (⟨r.val, by omega⟩ : Fin ((k + 1) * 2)) ≠ ⟨p.1.val, by omega⟩ :=
      fun h ↦ hrp (Fin.ext (by simpa using congrArg Fin.val h))
    by_cases hr2k : r.val = 2 * k
    · have hp_lt : p.1.val < 2 * k := by
        have := p.1.isLt; have hne : p.1.val ≠ 2 * k := fun h ↦ hrp (Fin.ext (hr2k.trans h.symm))
        omega
      rw [fragSwap, show (⟨r.val, by omega⟩ : Fin ((k + 1) * 2)) = ⟨2 * k, by omega⟩ from
        Fin.ext hr2k, Equiv.swap_apply_right, kappaMap_apply_lt k j v (by dsimp; exact hp_lt)]
      exact ⟨fun h ↦ absurd h (shiftSym_ne_of_lt k j (v _).isLt), fun h ↦ absurd h hrp⟩
    · have hr_lt : r.val < 2 * k := by have := r.isLt; omega
      rw [fragSwap, Equiv.swap_apply_of_ne_of_ne hne_p (Fin.ne_of_val_ne (by dsimp; exact hr2k)),
        kappaMap_apply_lt k j v (by dsimp; exact hr_lt)]
      exact ⟨fun h ↦ absurd h (shiftSym_ne_of_lt k j (v _).isLt), fun h ↦ absurd h hrp⟩

private lemma fragEmb_apply_last {k : ℕ} (hk : 0 < k) (j : Fin (k + 1))
    (p : {p : Fin (2 * k + 1) // p.val ≠ 0}) (v : MultisetPerm k 2) :
    fragEmb k hk j p v ⟨2 * k + 1, by omega⟩ = j := by
  rw [fragEmb_apply, MultisetPerm.permAct_apply, fragSwap,
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
      (Fin.ne_of_val_ne (by dsimp; omega)),
    kappaMap_apply_ge k j v (by dsimp; omega)]

/-- Index type of the `(k + 1) * (2 * k - 1)` fragmentality embeddings for `b : Fin (2 * k)`. -/
@[expose] def FragIndex (k : ℕ) (b : Fin (2 * k)) : Type :=
  {jp : Fin (k + 1) × Fin (2 * k + 1) // jp.2.val ≠ 0 ∧ jp.2.val ≠ b.val}

instance instFintypeFragIndex (k : ℕ) (b : Fin (2 * k)) : Fintype (FragIndex k b) :=
  Subtype.fintype _

/-- For `idx : FragIndex k b` and `v ∈ Σ_b^k`, `fragEmb` maps `v` into `Σ_b^{k+1}`. -/
theorem fragEmb_mem_sigmaSet {k : ℕ} (hk : 0 < k) {b : Fin (2 * k)} (idx : FragIndex k b)
    {v : MultisetPerm k 2} (hv : v ∈ MultisetPerm.sigmaSet k hk b) :
    fragEmb k hk idx.1.1 ⟨idx.1.2, idx.2.1⟩ v ∈
      MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨b.val, by omega⟩ := by
  rw [MultisetPerm.mem_sigmaSet_iff] at hv ⊢
  rw [fragEmb_apply, MultisetPerm.permAct_apply, MultisetPerm.permAct_apply]
  have h0_fix : fragSwap k idx.1.2 ⟨0, Nat.mul_pos (Nat.succ_pos k) two_pos⟩ =
      ⟨0, Nat.mul_pos (Nat.succ_pos k) two_pos⟩ := by
    have hz := fragSwap_zero hk idx.2.1
    rwa [show MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) =
      ⟨0, Nat.mul_pos (Nat.succ_pos k) two_pos⟩ from
      Fin.ext (MultisetPerm.val_zeroFin _ _)] at hz
  have hb_fix :
      fragSwap k idx.1.2 (Fin.cast (Nat.mul_comm 2 (k + 1)) ⟨b.val, by omega⟩) =
        ⟨b.val, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; exact idx.2.2.symm))
      (Fin.ne_of_val_ne (by dsimp; omega))
  rw [h0_fix, hb_fix, kappaMap_apply_lt k idx.1.1 v (by dsimp; omega),
    kappaMap_apply_lt k idx.1.1 v (by dsimp; omega)]
  have hv_val : (v ⟨0, by omega⟩).val = (v ⟨b.val, by omega⟩).val := by
    have hcast : (⟨b.val, by omega⟩ : Fin (k * 2)) = b.cast (Nat.mul_comm 2 k) := Fin.ext rfl
    rw [hcast]; exact congrArg Fin.val hv
  exact congrArg (shiftSym k idx.1.1) (Fin.ext hv_val)

/-- Pairwise disjointness of the `(k + 1) * (2 * k - 1)` fragmentality images. -/
theorem pairwiseDisjoint_fragEmb_image_sigmaSet {k : ℕ} (hk : 0 < k) (b : Fin (2 * k)) :
    (Set.univ : Set (FragIndex k b)).PairwiseDisjoint
      (fun idx ↦ fragEmb k hk idx.1.1 ⟨idx.1.2, idx.2.1⟩ '' MultisetPerm.sigmaSet k hk b) := by
  rintro ⟨⟨j₁, p₁⟩, hp₁⟩ _ ⟨⟨j₂, p₂⟩, hp₂⟩ _ hne
  refine Set.disjoint_left.mpr ?_
  rintro w ⟨u, _, rfl⟩ ⟨v, _, hv⟩
  dsimp only at hv
  have hj : j₁ = j₂ := by
    have hlast := congrArg (· ⟨2 * k + 1, by omega⟩) hv
    rw [fragEmb_apply_last hk j₁ ⟨p₁, hp₁.1⟩ u, fragEmb_apply_last hk j₂ ⟨p₂, hp₂.1⟩ v] at hlast
    exact hlast.symm
  subst hj
  have hp : p₁ = p₂ := by
    have hval : fragEmb k hk j₁ ⟨p₂, hp₂.1⟩ v ⟨p₁.val, by omega⟩ = j₁ := by
      rw [hv]; exact (fragEmb_eq_j_iff hk j₁ ⟨p₁, hp₁.1⟩ u p₁).mpr rfl
    exact (fragEmb_eq_j_iff hk j₁ ⟨p₂, hp₂.1⟩ v p₁).mp hval
  exact hne (Subtype.ext (Prod.ext rfl hp))

/-- Disjoint fragmentality union: the `(k + 1) * (2 * k - 1)` fragmentality images partition
`Σ_b^{k+1}` for every nonzero `b : Fin (2 * k)`. -/
theorem iUnion_fragEmb_image_sigmaSet {k : ℕ} (hk : 0 < k) {b : Fin (2 * k)}
    (hb : b ≠ ⟨0, Nat.mul_pos two_pos hk⟩) :
    (⋃ idx : FragIndex k b,
      fragEmb k hk idx.1.1 ⟨idx.1.2, idx.2.1⟩ '' MultisetPerm.sigmaSet k hk b) =
      MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨b.val, by omega⟩ := by
  ext w; simp only [Set.mem_iUnion]; constructor
  · rintro ⟨idx, v, hv, rfl⟩; exact fragEmb_mem_sigmaSet hk idx hv
  · intro hw
    let j : Fin (k + 1) := w ⟨2 * k + 1, by omega⟩
    let S : Finset (Fin ((k + 1) * 2)) := Finset.univ.filter fun r ↦ w r = j
    have hScard : S.card = 2 := w.card_filter_eq j
    have hmem_last : (⟨2 * k + 1, by omega⟩ : Fin ((k + 1) * 2)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hEraseCard : (S.erase ⟨2 * k + 1, by omega⟩).card = 1 := by
      rw [Finset.card_erase_of_mem hmem_last, hScard]
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hEraseCard
    have hq_mem : q ∈ S.erase ⟨2 * k + 1, by omega⟩ := hq ▸ Finset.mem_singleton_self q
    have hq_ne : q ≠ ⟨2 * k + 1, by omega⟩ := (Finset.mem_erase.mp hq_mem).1
    have hqj : w q = j := (Finset.mem_filter.mp (Finset.mem_erase.mp hq_mem).2).2
    have hq_lt : q.val < 2 * k + 1 := by
      have := q.isLt; have := Fin.val_ne_of_ne hq_ne; dsimp at this; omega
    let p : Fin (2 * k + 1) := ⟨q.val, hq_lt⟩
    have hb_val_ne : b.val ≠ 0 := Fin.val_ne_of_ne hb
    have hw0_eq_hb : w ⟨0, by omega⟩ = w ⟨b.val, by omega⟩ := by
      simpa [MultisetPerm.mem_sigmaSet_iff] using hw
    have hp0 : p.val ≠ 0 := by
      intro h0; dsimp [p] at h0
      have hwbj : w ⟨b.val, by omega⟩ = j :=
        hw0_eq_hb.symm.trans (by rw [← hqj]; congr 1; exact Fin.ext h0.symm)
      have hb_mem : (⟨b.val, by omega⟩ : Fin ((k + 1) * 2)) ∈ S.erase ⟨2 * k + 1, by omega⟩ :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwbj⟩⟩
      rw [hq, Finset.mem_singleton] at hb_mem
      have hval := congrArg Fin.val hb_mem; dsimp at hval; omega
    have hpb : p.val ≠ b.val := by
      intro hqb; dsimp [p] at hqb
      have hw0j : w ⟨0, by omega⟩ = j :=
        hw0_eq_hb.trans (by rw [← hqj]; congr 1; exact Fin.ext hqb.symm)
      have h0_mem : (⟨0, by omega⟩ : Fin ((k + 1) * 2)) ∈ S.erase ⟨2 * k + 1, by omega⟩ :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0j⟩⟩
      rw [hq, Finset.mem_singleton] at h0_mem
      have hval := congrArg Fin.val h0_mem; dsimp at hval; omega
    obtain ⟨v, hv_eq⟩ : w.permAct (fragSwap k p) ∈ Set.range (kappaEmb k j) := by
      rw [mem_range_kappaEmb_iff]; refine ⟨?_, ?_⟩
      · rw [MultisetPerm.permAct_apply, fragSwap, Equiv.swap_apply_right]
        exact (show (⟨p.val, by omega⟩ : Fin ((k + 1) * 2)) = q from Fin.ext rfl) ▸ hqj
      · rw [MultisetPerm.permAct_apply, fragSwap,
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [p]; omega))
            (Fin.ne_of_val_ne (by dsimp; omega))]
    let idx : FragIndex k b := ⟨(j, p), ⟨hp0, hpb⟩⟩
    have hw_eq : w = fragEmb k hk idx.1.1 ⟨idx.1.2, idx.2.1⟩ v := by
      rw [fragEmb_apply, ← kappaEmb_apply, hv_eq, ← MultisetPerm.permAct_mul, fragSwap,
        Equiv.swap_mul_self, MultisetPerm.permAct_one]
    have hv_sig : v ∈ MultisetPerm.sigmaSet k hk b := by
      rw [MultisetPerm.mem_sigmaSet_iff]
      have h0 : w ⟨0, by omega⟩ = shiftSym k j ⟨(v ⟨0, by omega⟩).val, by omega⟩ := by
        rw [hw_eq, fragEmb_apply, MultisetPerm.permAct_apply]
        have hfix0 : fragSwap k p ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          have hz := fragSwap_zero hk hp0
          rwa [show MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) = ⟨0, by omega⟩ from
            Fin.ext (MultisetPerm.val_zeroFin _ _)] at hz
        rw [hfix0, kappaMap_apply_lt k j v (by dsimp; omega)]
      have hb' : w ⟨b.val, by omega⟩ =
          shiftSym k j ⟨(v ⟨b.val, by omega⟩).val, by omega⟩ := by
        rw [hw_eq, fragEmb_apply, MultisetPerm.permAct_apply, fragSwap,
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [p]; exact hpb.symm))
            (Fin.ne_of_val_ne (by dsimp; omega)),
          kappaMap_apply_lt k j v (by dsimp; omega)]
      have hval :=
        congrArg Fin.val ((shiftSym k j).injective (h0.symm.trans (hw0_eq_hb.trans hb')))
      have hcast : (⟨b.val, by omega⟩ : Fin (k * 2)) = b.cast (Nat.mul_comm 2 k) := Fin.ext rfl
      rw [← hcast]; exact Fin.ext (by simpa using hval)
    exact ⟨idx, v, hv_sig, hw_eq.symm⟩

/-- Exact cardinality `(k + 1) * (2 * k - 1)` of `FragIndex k b` for `0 < k` and nonzero `b`. -/
theorem card_fragIndex_eq {k : ℕ} (hk : 0 < k) {b : Fin (2 * k)}
    (hb : b ≠ ⟨0, Nat.mul_pos two_pos hk⟩) :
    Fintype.card (FragIndex k b) = (k + 1) * (2 * k - 1) := by
  classical
  let P := {p : Fin (2 * k + 1) // p.val ≠ 0 ∧ p.val ≠ b.val}
  have heq : FragIndex k b ≃ Fin (k + 1) × P :=
    { toFun := fun jp ↦ (jp.1.1, ⟨jp.1.2, jp.2⟩), invFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hPcard : Fintype.card P = 2 * k - 1 := by
    have hcomp :
        (Finset.univ.filter fun p : Fin (2 * k + 1) ↦ p.val ≠ 0 ∧ p.val ≠ b.val) =
          Finset.univ \ {⟨0, by omega⟩, ⟨b.val, by omega⟩} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
    rw [Fintype.card_subtype, hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_fin,
      Finset.card_pair (Fin.ne_of_val_ne (by dsimp; exact (Fin.val_ne_of_ne hb).symm))]
    omega
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin, hPcard]

/-- Fragmentality partition for ANY nonzero `a : Fin (2 * (k + 1))` by composing `fragEmb` with
the graph automorphism swapping `1` and `a`. -/
theorem exists_fragEmb_partition_any {k : ℕ} (hk : 0 < k) {a : Fin (2 * (k + 1))}
    (ha : a ≠ ⟨0, Nat.mul_pos two_pos (Nat.succ_pos k)⟩) :
    ∃ Φ : FragIndex k ⟨1, by omega⟩ →
        (starTranspositionGraph k 2 ↪g starTranspositionGraph (k + 1) 2),
      Fintype.card (FragIndex k ⟨1, by omega⟩) = (k + 1) * (2 * k - 1) ∧
      (Set.univ : Set (FragIndex k ⟨1, by omega⟩)).PairwiseDisjoint
        (fun idx ↦ Φ idx '' MultisetPerm.sigmaSet k hk ⟨1, by omega⟩) ∧
      (⋃ idx, Φ idx '' MultisetPerm.sigmaSet k hk ⟨1, by omega⟩) =
        MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) a := by
  let b : Fin (2 * k) := ⟨1, by omega⟩
  have hb : b ≠ ⟨0, Nat.mul_pos two_pos hk⟩ := Fin.ne_of_val_ne (by dsimp [b]; omega)
  have ha0 : a.val ≠ 0 := by have := Fin.val_ne_of_ne ha; dsimp at this; exact this
  let σ : Equiv.Perm (Fin ((k + 1) * 2)) := Equiv.swap ⟨1, by omega⟩ ⟨a.val, by omega⟩
  have hσ0 : σ (MultisetPerm.zeroFin (Nat.succ_pos k) (by omega)) =
      MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) :=
    Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; omega))
      (Fin.ne_of_val_ne (by rw [MultisetPerm.val_zeroFin]; dsimp; exact ha0.symm))
  have hσ0' : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have hz := hσ0
    rwa [show MultisetPerm.zeroFin (Nat.succ_pos k) (by omega) = ⟨0, by omega⟩ from
      Fin.ext (MultisetPerm.val_zeroFin _ _)] at hz
  let iso := tailPermActStarIso (Nat.succ_pos k) (by omega) σ hσ0
  let Φ :
      FragIndex k b → (starTranspositionGraph k 2 ↪g starTranspositionGraph (k + 1) 2) :=
    fun idx ↦ iso.toEmbedding.comp (fragEmb k hk idx.1.1 ⟨idx.1.2, idx.2.1⟩)
  have hiso_img :
      iso '' MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) ⟨b.val, by omega⟩ =
        MultisetPerm.sigmaSet (k + 1) (Nat.succ_pos k) a := by
    ext w; rw [Set.mem_image]; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [MultisetPerm.mem_sigmaSet_iff] at hu ⊢
      rw [tailPermActStarIso_apply, MultisetPerm.permAct_apply, MultisetPerm.permAct_apply,
        hσ0',
        show σ (a.cast (Nat.mul_comm 2 (k + 1))) = ⟨1, by omega⟩ from Equiv.swap_apply_right _ _]
      exact hu
    · intro hw
      refine ⟨iso.symm w, ?_, iso.apply_symm_apply w⟩
      rw [MultisetPerm.mem_sigmaSet_iff] at hw ⊢
      rw [tailPermActStarIso_symm_apply, Equiv.swap_inv, MultisetPerm.permAct_apply,
        MultisetPerm.permAct_apply, hσ0',
        show σ (Fin.cast (Nat.mul_comm 2 (k + 1)) ⟨b.val, by omega⟩) =
          a.cast (Nat.mul_comm 2 (k + 1)) from Equiv.swap_apply_left _ _]
      exact hw
  refine ⟨Φ, card_fragIndex_eq hk hb, ?_, ?_⟩
  · intro idx₁ _ idx₂ _ hij
    refine Set.disjoint_left.mpr fun w ⟨x, hx₁, heqx⟩ ⟨y, hy₂, heqy⟩ ↦ ?_
    have hdisj := pairwiseDisjoint_fragEmb_image_sigmaSet hk b trivial trivial hij
    have hxy : fragEmb k hk idx₁.1.1 ⟨idx₁.1.2, idx₁.2.1⟩ x =
        fragEmb k hk idx₂.1.1 ⟨idx₂.1.2, idx₂.2.1⟩ y :=
      iso.injective (heqx.trans heqy.symm)
    exact Set.disjoint_left.mp hdisj
      (Set.mem_image_of_mem _ hx₁) (hxy ▸ Set.mem_image_of_mem _ hy₂)
  · have hcomp : (⋃ idx, Φ idx '' MultisetPerm.sigmaSet k hk b) =
        iso '' (⋃ idx : FragIndex k b,
          fragEmb k hk idx.1.1 ⟨idx.1.2, idx.2.1⟩ '' MultisetPerm.sigmaSet k hk b) := by
      ext w; simp only [Set.mem_iUnion, Set.mem_image, Φ]; constructor
      · rintro ⟨idx, v, hv, rfl⟩; exact ⟨_, ⟨idx, v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨idx, v, hv, rfl⟩, rfl⟩; exact ⟨idx, v, hv, rfl⟩
    rw [hcomp, iUnion_fragEmb_image_sigmaSet hk hb, hiso_img]

end SigmaEChain

end Papers.arxiv_2602_09965
