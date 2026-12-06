module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "$L_2$ Turán Problems for
   Small Tournaments and Stability", arXiv:2609.05042, https://arxiv.org/abs/2609.05042.
   Original paper copyright (c) 2026 Daniel Iľkovič, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2609_05042.StrongFourChain

/-!
# Exact $L_2$ Out-Degree Turán Number and Structural Uniqueness for $R_4$

This module completes the proof of the exact out-degree $L_2$ Turán theorem and extremal uniqueness
up to digraph isomorphism for the strongly connected $4$-vertex self-converse tournament $R_4$
(`r4Tournament`) from `arXiv:2609.05042`, proved under standard Lean axioms:

1. **Exact arc counts of $T_3(m)$ and the block-merge optimization (`Part 3`)**:
   evaluating `(directedTuran m 3).arcCount` across all residue classes modulo `3`, defining the
   exact `ℤ`-valued downstream-weighted and terminal merge increments `mergeDeltaW`,
   `mergeDelta0`, and `mergeDelta`, proving strict positivity of every downstream merge
   (`1 ≤ u`, `1 ≤ v`, `1 ≤ W`) and every terminal merge except peeling off a single sink from
   `3 * q` (`1 ≤ q`), and deducing that `optimalBlockSizes m` is the unique maximizer of
   `outDegreeSqSum (turanBlockChain sizes)` among all positive block-size lists summing to `m`.
2. **Canonical identification with `extremalR4 m` and blow-up rigidity (`Part 4`)**:
   identifying `turanBlockChain (optimalBlockSizes m)` with `extremalR4 m` via an explicit
   order-preserving isomorphism, proving that every $R_4$-extremal digraph `D` satisfies
   `D = extremalBlowup hext` (`IsR4Extremal.eq_extremalBlowup`), and establishing that a finite
   digraph on an `m`-element vertex type `V` is $R_4$-extremal if and only if it is isomorphic to
   `extremalR4 m`.
3. **Closed-form $L_2$ Turán numbers across modulo-`3` residue classes**:
   evaluating `exL2Out m r4Tournament` as `outDegreeSqSum (extremalR4 m)` and proving the exact
   polynomial formulas on `3 * q`, `3 * q + 1`, `3 * q + 2`, and arbitrary `m : ℕ`.

## Main declarations

- `Papers.arxiv_2609_05042.mergeDeltaW`,
  `Papers.arxiv_2609_05042.mergeDelta0`,
  `Papers.arxiv_2609_05042.mergeDelta`,
  `Papers.arxiv_2609_05042.mergeDelta_pos_of_W_pos`,
  `Papers.arxiv_2609_05042.mergeDelta0_pos_iff`
- `Papers.arxiv_2609_05042.optimalBlockSizes`,
  `Papers.arxiv_2609_05042.outDegreeSqSum_turanBlockChain_lt_of_ne_optimalBlockSizes`,
  `Papers.arxiv_2609_05042.isoTuranBlockChainOptimalExtremalR4`
- `Papers.arxiv_2609_05042.IsR4Extremal.eq_extremalBlowup`,
  `Papers.arxiv_2609_05042.IsR4Extremal.nonempty_iso_extremalR4`,
  `Papers.arxiv_2609_05042.isR4Extremal_extremalR4`,
  `Papers.arxiv_2609_05042.isR4Extremal_iff_nonempty_iso_extremalR4`,
  `Papers.arxiv_2609_05042.outDegreeSqSum_eq_exL2Out_r4Tournament_iff_nonempty_iso_extremalR4`
- `Papers.arxiv_2609_05042.exL2Out_r4Tournament`,
  `Papers.arxiv_2609_05042.exL2Out_r4Tournament_three_mul`,
  `Papers.arxiv_2609_05042.exL2Out_r4Tournament_three_mul_add_one`,
  `Papers.arxiv_2609_05042.exL2Out_r4Tournament_three_mul_add_two`,
  `Papers.arxiv_2609_05042.exL2Out_r4Tournament_all`,
  `Papers.arxiv_2609_05042.exL2Out_r4Tournament_mod_three`

## Source correspondence

- `main__5_.tex`:
  - Section 3.1, Theorem 3.2 (, lines 186–198):
    `isR4Extremal_iff_nonempty_iso_extremalR4`,
    `outDegreeSqSum_eq_exL2Out_r4Tournament_iff_nonempty_iso_extremalR4`,
    `exL2Out_r4Tournament`, `exL2Out_r4Tournament_three_mul`,
    `exL2Out_r4Tournament_three_mul_add_one`, `exL2Out_r4Tournament_three_mul_add_two`,
    `exL2Out_r4Tournament_all`, `exL2Out_r4Tournament_mod_three`.
  - Section 5, Part 3 (lines 418–459): `mergeDeltaW`, `mergeDelta0`, `mergeDelta`,
    `mergeDelta_pos_of_W_pos`, `mergeDelta0_pos_iff`, `optimalBlockSizes`,
    `outDegreeSqSum_turanBlockChain_lt_of_ne_optimalBlockSizes`.
  - Section 5, Part 4 (lines 460–463): `IsR4Extremal.eq_extremalBlowup`,
    `IsR4Extremal.nonempty_iso_extremalR4`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_05042

/-! ### 1. Exact Arc Counts of $T_3(m)$ -/

section ArcCountThree

private lemma sum_modThree_part_mul_sub (m : ℕ) :
    (directedTuran m 3).arcCount =
      ∑ r : Fin 3,
        #(Finset.univ.filter fun v : Fin m ↦ v.val % 3 = r.val) *
          (m - #(Finset.univ.filter fun v : Fin m ↦ v.val % 3 = r.val)) := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  let cls : Fin m → Fin 3 := fun u ↦ ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := cls)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib :
      Finset.univ.filter (fun u : Fin m ↦ cls u = r) =
        Finset.univ.filter (fun u : Fin m ↦ u.val % 3 = r.val) := by
    ext u; simp [cls, Fin.ext_iff]
  rw [hfib]
  calc
    ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val % 3 = r.val), (directedTuran m 3).outDegree u
      = ∑ _u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val % 3 = r.val),
          (m - #(Finset.univ.filter fun v : Fin m ↦ v.val % 3 = r.val)) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [outDegree_directedTuran, (Finset.mem_filter.mp hu).2]
    _ = #(Finset.univ.filter fun v : Fin m ↦ v.val % 3 = r.val) *
          (m - #(Finset.univ.filter fun v : Fin m ↦ v.val % 3 = r.val)) := by simp

private lemma card_modThree_part_step (u : ℕ) (r : Fin 3) :
    #(Finset.univ.filter fun v : Fin (u + 1) ↦ v.val % 3 = r.val) =
      #(Finset.univ.filter fun v : Fin u ↦ v.val % 3 = r.val) +
        if u % 3 = r.val then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc, Fin.val_last]

private lemma card_modThree_parts_mul (q : ℕ) :
    #(Finset.univ.filter fun v : Fin (3 * q) ↦ v.val % 3 = 0) = q ∧
      #(Finset.univ.filter fun v : Fin (3 * q) ↦ v.val % 3 = 1) = q ∧
      #(Finset.univ.filter fun v : Fin (3 * q) ↦ v.val % 3 = 2) = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : 3 * (q + 1) = 3 * q + 1 + 1 + 1 := by omega
    rw [hmul]
    simp only [card_modThree_part_step (3 * q + 1 + 1) ⟨0, by decide⟩,
      card_modThree_part_step (3 * q + 1) ⟨0, by decide⟩,
      card_modThree_part_step (3 * q) ⟨0, by decide⟩,
      card_modThree_part_step (3 * q + 1 + 1) ⟨1, by decide⟩,
      card_modThree_part_step (3 * q + 1) ⟨1, by decide⟩,
      card_modThree_part_step (3 * q) ⟨1, by decide⟩,
      card_modThree_part_step (3 * q + 1 + 1) ⟨2, by decide⟩,
      card_modThree_part_step (3 * q + 1) ⟨2, by decide⟩,
      card_modThree_part_step (3 * q) ⟨2, by decide⟩]
    have hm0 : (3 * q) % 3 = 0 := by omega
    have hm1 : (3 * q + 1) % 3 = 1 := by omega
    have hm2 : (3 * q + 1 + 1) % 3 = 2 := by omega
    rw [hm0, hm1, hm2]; simp only [↓reduceIte]; norm_num; omega

/-- Exact arc count `(directedTuran (3 * q) 3).arcCount = 6 * q ^ 2`. -/
theorem arcCount_directedTuran_three_mul (q : ℕ) :
    (directedTuran (3 * q) 3).arcCount = 6 * q ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := card_modThree_parts_mul q
  rw [sum_modThree_part_mul_sub, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]
  have hs : 3 * q - q = 2 * q := by omega
  rw [hs]; ring

/-- Exact arc count `(directedTuran (3 * q + 1) 3).arcCount = 6 * q ^ 2 + 4 * q`. -/
theorem arcCount_directedTuran_three_mul_add_one (q : ℕ) :
    (directedTuran (3 * q + 1) 3).arcCount = 6 * q ^ 2 + 4 * q := by
  obtain ⟨h0, h1, h2⟩ := card_modThree_parts_mul q
  rw [sum_modThree_part_mul_sub, Fin.sum_univ_three]
  have c0 := card_modThree_part_step (3 * q) 0
  have c1 := card_modThree_part_step (3 * q) 1
  have c2 := card_modThree_part_step (3 * q) 2
  have hm0 : (3 * q) % 3 = 0 := by omega
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at c0 c1 c2 ⊢
  rw [c0, c1, c2, h0, h1, h2, hm0]; simp only [↓reduceIte]; norm_num
  have hs1 : 3 * q - q = 2 * q := by omega
  have hs2 : 3 * q + 1 - q = 2 * q + 1 := by omega
  rw [hs1, hs2]; ring

/-- Exact arc count `(directedTuran (3 * q + 2) 3).arcCount = 6 * q ^ 2 + 8 * q + 2`. -/
theorem arcCount_directedTuran_three_mul_add_two (q : ℕ) :
    (directedTuran (3 * q + 2) 3).arcCount = 6 * q ^ 2 + 8 * q + 2 := by
  obtain ⟨h0, h1, h2⟩ := card_modThree_parts_mul q
  have heq : 3 * q + 2 = 3 * q + 1 + 1 := by omega
  rw [heq, sum_modThree_part_mul_sub, Fin.sum_univ_three]
  have c0 := (card_modThree_part_step (3 * q + 1) 0).trans
    (congrArg (· + _) (card_modThree_part_step (3 * q) 0))
  have c1 := (card_modThree_part_step (3 * q + 1) 1).trans
    (congrArg (· + _) (card_modThree_part_step (3 * q) 1))
  have c2 := (card_modThree_part_step (3 * q + 1) 2).trans
    (congrArg (· + _) (card_modThree_part_step (3 * q) 2))
  have hm0 : (3 * q) % 3 = 0 := by omega
  have hm1 : (3 * q + 1) % 3 = 1 := by omega
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at c0 c1 c2 ⊢
  rw [c0, c1, c2, h0, h1, h2, hm0, hm1]; simp only [↓reduceIte]; norm_num
  have hs1 : 3 * q + 1 - q = 2 * q + 1 := by omega
  have hs2 : 3 * q + 1 + 1 - q = 2 * q + 2 := by omega
  rw [hs1, hs2]; ring

end ArcCountThree

/-! ### 2. Part 3: Block-Merge Increments and Unique Maximization by `optimalBlockSizes` -/

section BlockMergeOptimization

/-- Downstream-linear coefficient `Δ_W(u, v) : ℤ` when merging two adjacent $T_3$-blocks of sizes
`u` and `v`:
`2 * (arcCount(T_3(u + v)) - arcCount(T_3(u)) - arcCount(T_3(v)) - u * v)`. -/
noncomputable def mergeDeltaW (u v : ℕ) : ℤ :=
  2 * ((directedTuran (u + v) 3).arcCount : ℤ) -
    2 * ((directedTuran u 3).arcCount : ℤ) -
    2 * ((directedTuran v 3).arcCount : ℤ) -
    2 * (u : ℤ) * (v : ℤ)

/-- Definitional unfolding of `mergeDeltaW`. -/
lemma mergeDeltaW_def (u v : ℕ) :
    mergeDeltaW u v =
      2 * ((directedTuran (u + v) 3).arcCount : ℤ) -
        2 * ((directedTuran u 3).arcCount : ℤ) -
        2 * ((directedTuran v 3).arcCount : ℤ) -
        2 * (u : ℤ) * (v : ℤ) := by rfl

/-- Terminal merge increment `Δ_0(u, v) : ℤ` when merging two adjacent $T_3$-blocks of sizes `u` and
`v` with `W = 0` downstream vertices:
`f(u + v) - (f(u) + 2 * v * e(u) + u * v^2 + f(v))`. -/
noncomputable def mergeDelta0 (u v : ℕ) : ℤ :=
  (outDegreeSqSum (directedTuran (u + v) 3) : ℤ) -
    ((outDegreeSqSum (directedTuran u 3) : ℤ) +
      2 * (v : ℤ) * ((directedTuran u 3).arcCount : ℤ) +
      (u : ℤ) * (v : ℤ) ^ 2 +
      (outDegreeSqSum (directedTuran v 3) : ℤ))

/-- Definitional unfolding of `mergeDelta0`. -/
lemma mergeDelta0_def (u v : ℕ) :
    mergeDelta0 u v =
      (outDegreeSqSum (directedTuran (u + v) 3) : ℤ) -
        ((outDegreeSqSum (directedTuran u 3) : ℤ) +
          2 * (v : ℤ) * ((directedTuran u 3).arcCount : ℤ) +
          (u : ℤ) * (v : ℤ) ^ 2 +
          (outDegreeSqSum (directedTuran v 3) : ℤ)) := by rfl

/-- Total degree-square sum increment `Δ(u, v, W) = Δ_0(u, v) + W * Δ_W(u, v)` when merging two
adjacent $T_3$-blocks `(u, v)` followed by a tail of total size `W`. -/
noncomputable def mergeDelta (u v W : ℕ) : ℤ :=
  mergeDelta0 u v + (W : ℤ) * mergeDeltaW u v

/-- Definitional unfolding of `mergeDelta`. -/
lemma mergeDelta_def (u v W : ℕ) :
    mergeDelta u v W = mergeDelta0 u v + (W : ℤ) * mergeDeltaW u v := by rfl

/-- **Exact adjacent-block merge identity**: replacing two consecutive blocks `u :: v :: tail` by
`(u + v) :: tail` in `turanBlockChain` changes `outDegreeSqSum` by `mergeDelta u v tail.sum` in
`ℤ`. -/
theorem outDegreeSqSum_turanBlockChain_merge_int (u v : ℕ) (tail : List ℕ) :
    (outDegreeSqSum (turanBlockChain ((u + v) :: tail)) : ℤ) -
        (outDegreeSqSum (turanBlockChain (u :: v :: tail)) : ℤ) =
      mergeDelta u v tail.sum := by
  rw [outDegreeSqSum_turanBlockChain_cons (u + v) tail,
    outDegreeSqSum_turanBlockChain_cons u (v :: tail),
    outDegreeSqSum_turanBlockChain_cons v tail,
    List.sum_cons, mergeDelta_def, mergeDelta0_def, mergeDeltaW_def]
  push_cast
  ring

/-- Downstream-linear coefficient lower bound `2 * u * v - 4 ≤ 3 * mergeDeltaW u v` for all
`u, v : ℕ`. -/
theorem three_mul_mergeDeltaW_ge (u v : ℕ) :
    2 * (u : ℤ) * (v : ℤ) - 4 ≤ 3 * mergeDeltaW u v := by
  let a := u / 3
  let b := v / 3
  have hu : u = 3 * a ∨ u = 3 * a + 1 ∨ u = 3 * a + 2 := by omega
  have hv : v = 3 * b ∨ v = 3 * b + 1 ∨ v = 3 * b + 2 := by omega
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · have huv : u + v = 3 * (a + b) := by omega
    rw [mergeDeltaW_def, huv, hu, hv,
      arcCount_directedTuran_three_mul, arcCount_directedTuran_three_mul,
      arcCount_directedTuran_three_mul]
    push_cast; nlinarith
  · have huv : u + v = 3 * (a + b) + 1 := by omega
    rw [mergeDeltaW_def, huv, hu, hv,
      arcCount_directedTuran_three_mul_add_one, arcCount_directedTuran_three_mul,
      arcCount_directedTuran_three_mul_add_one]
    push_cast; nlinarith
  · have huv : u + v = 3 * (a + b) + 2 := by omega
    rw [mergeDeltaW_def, huv, hu, hv,
      arcCount_directedTuran_three_mul_add_two, arcCount_directedTuran_three_mul,
      arcCount_directedTuran_three_mul_add_two]
    push_cast; nlinarith
  · have huv : u + v = 3 * (a + b) + 1 := by omega
    rw [mergeDeltaW_def, huv, hu, hv,
      arcCount_directedTuran_three_mul_add_one, arcCount_directedTuran_three_mul_add_one,
      arcCount_directedTuran_three_mul]
    push_cast; nlinarith
  · have huv : u + v = 3 * (a + b) + 2 := by omega
    rw [mergeDeltaW_def, huv, hu, hv,
      arcCount_directedTuran_three_mul_add_two, arcCount_directedTuran_three_mul_add_one,
      arcCount_directedTuran_three_mul_add_one]
    push_cast; nlinarith
  · have huv : u + v = 3 * (a + b + 1) := by omega
    rw [mergeDeltaW_def, huv, hu, hv,
      arcCount_directedTuran_three_mul, arcCount_directedTuran_three_mul_add_one,
      arcCount_directedTuran_three_mul_add_two]
    push_cast; nlinarith
  · have huv : u + v = 3 * (a + b) + 2 := by omega
    rw [mergeDeltaW_def, huv, hu, hv,
      arcCount_directedTuran_three_mul_add_two, arcCount_directedTuran_three_mul_add_two,
      arcCount_directedTuran_three_mul]
    push_cast; nlinarith
  · have huv : u + v = 3 * (a + b + 1) := by omega
    rw [mergeDeltaW_def, huv, hu, hv,
      arcCount_directedTuran_three_mul, arcCount_directedTuran_three_mul_add_two,
      arcCount_directedTuran_three_mul_add_one]
    push_cast; nlinarith
  · have huv : u + v = 3 * (a + b + 1) + 1 := by omega
    rw [mergeDeltaW_def, huv, hu, hv,
      arcCount_directedTuran_three_mul_add_one, arcCount_directedTuran_three_mul_add_two,
      arcCount_directedTuran_three_mul_add_two]
    push_cast; nlinarith

/-- Nonnegativity `0 ≤ mergeDeltaW u v` for all positive block sizes `1 ≤ u`, `1 ≤ v`. -/
theorem mergeDeltaW_nonneg {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) : 0 ≤ mergeDeltaW u v := by
  have hge := three_mul_mergeDeltaW_ge u v
  have hu' : (1 : ℤ) ≤ (u : ℤ) := by omega
  have hv' : (1 : ℤ) ≤ (v : ℤ) := by omega
  have h2 : -2 ≤ 3 * mergeDeltaW u v := by nlinarith
  omega

/-- Exact exception identity `mergeDelta0 (3 * q) 1 = -q` for peeling off a terminal sink. -/
theorem mergeDelta0_three_mul_one (q : ℕ) : mergeDelta0 (3 * q) 1 = -(q : ℤ) := by
  rw [mergeDelta0_def, outDegreeSqSum_directedTuran_three_mul_add_one,
    outDegreeSqSum_directedTuran_three_mul, arcCount_directedTuran_three_mul]
  have h1 : outDegreeSqSum (directedTuran 1 3) = 0 := by
    simpa using outDegreeSqSum_directedTuran_three_mul_add_one 0
  rw [h1]; push_cast; ring

/-- **Complete classification of terminal merges (`W = 0`)**: for `1 ≤ u` and `1 ≤ v`,
`0 < mergeDelta0 u v` holds if and only if `(u, v)` is not `(3 * q, 1)` for any `q ≥ 1`
(equivalently, `¬ (v = 1 ∧ u % 3 = 0)`). -/
theorem mergeDelta0_pos_iff {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    0 < mergeDelta0 u v ↔ ¬ (v = 1 ∧ u % 3 = 0) := by
  let a := u / 3
  let b := v / 3
  have hu3 : u = 3 * a ∨ u = 3 * a + 1 ∨ u = 3 * a + 2 := by omega
  have hv3 : v = 3 * b ∨ v = 3 * b + 1 ∨ v = 3 * b + 2 := by omega
  rcases hu3 with hu3 | hu3 | hu3 <;> rcases hv3 with hv3 | hv3 | hv3
  · have ha : 1 ≤ a := by omega
    have hb : 1 ≤ b := by omega
    have huv : u + v = 3 * (a + b) := by omega
    have hnot : ¬ (v = 1 ∧ u % 3 = 0) := by omega
    simp only [hnot, not_false_eq_true, iff_true]
    rw [mergeDelta0_def, huv, hu3, hv3,
      outDegreeSqSum_directedTuran_three_mul, outDegreeSqSum_directedTuran_three_mul,
      outDegreeSqSum_directedTuran_three_mul, arcCount_directedTuran_three_mul]
    push_cast; nlinarith
  · rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
    · have hv1 : v = 1 := by omega
      have htrue : v = 1 ∧ u % 3 = 0 := ⟨hv1, by omega⟩
      refine iff_of_false ?_ (not_not_intro htrue)
      rw [hu3, hv1, mergeDelta0_three_mul_one]; omega
    · have ha : 1 ≤ a := by omega
      have hnot : ¬ (v = 1 ∧ u % 3 = 0) := by omega
      simp only [hnot, not_false_eq_true, iff_true]
      have huv : u + v = 3 * (a + b) + 1 := by omega
      rw [mergeDelta0_def, huv, hu3, hv3,
        outDegreeSqSum_directedTuran_three_mul_add_one, outDegreeSqSum_directedTuran_three_mul,
        outDegreeSqSum_directedTuran_three_mul_add_one, arcCount_directedTuran_three_mul]
      push_cast; nlinarith
  · have ha : 1 ≤ a := by omega
    have hnot : ¬ (v = 1 ∧ u % 3 = 0) := by omega
    simp only [hnot, not_false_eq_true, iff_true]
    have huv : u + v = 3 * (a + b) + 2 := by omega
    rw [mergeDelta0_def, huv, hu3, hv3,
      outDegreeSqSum_directedTuran_three_mul_add_two, outDegreeSqSum_directedTuran_three_mul,
      outDegreeSqSum_directedTuran_three_mul_add_two, arcCount_directedTuran_three_mul]
    push_cast; nlinarith
  · have hb : 1 ≤ b := by omega
    have hnot : ¬ (v = 1 ∧ u % 3 = 0) := by omega
    simp only [hnot, not_false_eq_true, iff_true]
    have huv : u + v = 3 * (a + b) + 1 := by omega
    rw [mergeDelta0_def, huv, hu3, hv3,
      outDegreeSqSum_directedTuran_three_mul_add_one,
      outDegreeSqSum_directedTuran_three_mul_add_one,
      outDegreeSqSum_directedTuran_three_mul, arcCount_directedTuran_three_mul_add_one]
    push_cast; nlinarith
  · have hnot : ¬ (v = 1 ∧ u % 3 = 0) := by omega
    simp only [hnot, not_false_eq_true, iff_true]
    have huv : u + v = 3 * (a + b) + 2 := by omega
    rw [mergeDelta0_def, huv, hu3, hv3,
      outDegreeSqSum_directedTuran_three_mul_add_two,
      outDegreeSqSum_directedTuran_three_mul_add_one,
      outDegreeSqSum_directedTuran_three_mul_add_one,
      arcCount_directedTuran_three_mul_add_one]
    push_cast; nlinarith
  · have hnot : ¬ (v = 1 ∧ u % 3 = 0) := by omega
    simp only [hnot, not_false_eq_true, iff_true]
    have huv : u + v = 3 * (a + b + 1) := by omega
    rw [mergeDelta0_def, huv, hu3, hv3,
      outDegreeSqSum_directedTuran_three_mul, outDegreeSqSum_directedTuran_three_mul_add_one,
      outDegreeSqSum_directedTuran_three_mul_add_two, arcCount_directedTuran_three_mul_add_one]
    push_cast; nlinarith
  · have hb : 1 ≤ b := by omega
    have hnot : ¬ (v = 1 ∧ u % 3 = 0) := by omega
    simp only [hnot, not_false_eq_true, iff_true]
    have huv : u + v = 3 * (a + b) + 2 := by omega
    rw [mergeDelta0_def, huv, hu3, hv3,
      outDegreeSqSum_directedTuran_three_mul_add_two,
      outDegreeSqSum_directedTuran_three_mul_add_two,
      outDegreeSqSum_directedTuran_three_mul, arcCount_directedTuran_three_mul_add_two]
    push_cast; nlinarith
  · have hnot : ¬ (v = 1 ∧ u % 3 = 0) := by omega
    simp only [hnot, not_false_eq_true, iff_true]
    have huv : u + v = 3 * (a + b + 1) := by omega
    rw [mergeDelta0_def, huv, hu3, hv3,
      outDegreeSqSum_directedTuran_three_mul, outDegreeSqSum_directedTuran_three_mul_add_two,
      outDegreeSqSum_directedTuran_three_mul_add_one, arcCount_directedTuran_three_mul_add_two]
    push_cast; nlinarith
  · have hnot : ¬ (v = 1 ∧ u % 3 = 0) := by omega
    simp only [hnot, not_false_eq_true, iff_true]
    have huv : u + v = 3 * (a + b + 1) + 1 := by omega
    rw [mergeDelta0_def, huv, hu3, hv3,
      outDegreeSqSum_directedTuran_three_mul_add_one,
      outDegreeSqSum_directedTuran_three_mul_add_two,
      outDegreeSqSum_directedTuran_three_mul_add_two, arcCount_directedTuran_three_mul_add_two]
    push_cast; nlinarith

/-- **Strict positivity of every non-terminal merge (`1 ≤ W`)**: whenever `1 ≤ u`, `1 ≤ v`, and
`1 ≤ W`, merging adjacent blocks `(u, v)` with `W` downstream vertices strictly increases
`outDegreeSqSum` (`0 < mergeDelta u v W`). -/
theorem mergeDelta_pos_of_W_pos {u v W : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hW : 1 ≤ W) :
    0 < mergeDelta u v W := by
  by_cases hex : v = 1 ∧ u % 3 = 0
  · rcases hex with ⟨rfl, hu3⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, u = 3 * q := ⟨u / 3, by omega⟩
    have hq : 1 ≤ q := by omega
    have hdW : mergeDeltaW (3 * q) 1 = 2 * (q : ℤ) := by
      rw [mergeDeltaW_def, arcCount_directedTuran_three_mul_add_one,
        arcCount_directedTuran_three_mul]
      have he1 : (directedTuran 1 3).arcCount = 0 := by
        simpa using arcCount_directedTuran_three_mul_add_one 0
      rw [he1]; push_cast; ring
    rw [mergeDelta_def, mergeDelta0_three_mul_one, hdW]
    nlinarith
  · have hd0 : 0 < mergeDelta0 u v := (mergeDelta0_pos_iff hu hv).mpr hex
    have hdW : 0 ≤ mergeDeltaW u v := mergeDeltaW_nonneg hu hv
    rw [mergeDelta_def]; nlinarith

/-- The optimal positive block-size list summing to `m`:
- `[]` for `m = 0`,
- `[1]` for `m = 1`,
- `[m - 1, 1]` for `m ≥ 4` with `m % 3 = 1`,
- `[m]` whenever `m ≥ 1` and `m % 3 ≠ 1`. -/
def optimalBlockSizes (m : ℕ) : List ℕ :=
  if m = 0 then []
  else if m = 1 then [1]
  else if m % 3 = 1 then [m - 1, 1]
  else [m]

/-- Definitional unfolding of `optimalBlockSizes`. -/
lemma optimalBlockSizes_def (m : ℕ) :
    optimalBlockSizes m =
      if m = 0 then []
      else if m = 1 then [1]
      else if m % 3 = 1 then [m - 1, 1]
      else [m] := by rfl

/-- Every entry of `optimalBlockSizes m` is at least `1`. -/
theorem mem_optimalBlockSizes_pos {m u : ℕ} (hu : u ∈ optimalBlockSizes m) : 1 ≤ u := by
  rw [optimalBlockSizes_def] at hu
  split_ifs at hu with h0 h1 hm3 <;> simp_all <;> omega

/-- The sum of `optimalBlockSizes m` is `m`. -/
@[simp] theorem sum_optimalBlockSizes (m : ℕ) : (optimalBlockSizes m).sum = m := by
  rw [optimalBlockSizes_def]
  split_ifs with h0 h1 hm3 <;> simp_all
  omega

private lemma outDegreeSqSum_turanBlockChain_singleton (m : ℕ) :
    outDegreeSqSum (turanBlockChain [m]) = outDegreeSqSum (directedTuran m 3) := by
  rw [outDegreeSqSum_turanBlockChain_cons, outDegreeSqSum_turanBlockChain_nil, List.sum_nil]
  ring

private lemma outDegreeSqSum_turanBlockChain_lt_split_sink (q : ℕ) (hq : 1 ≤ q) :
    outDegreeSqSum (turanBlockChain [3 * q + 1]) <
      outDegreeSqSum (turanBlockChain [3 * q, 1]) := by
  have h := outDegreeSqSum_turanBlockChain_merge_int (3 * q) 1 []
  rw [List.sum_nil, mergeDelta_def, Int.ofNat_zero, zero_mul, add_zero,
    mergeDelta0_three_mul_one] at h
  omega

/-- **Unique maximization of `outDegreeSqSum (turanBlockChain sizes)` by `optimalBlockSizes m`**:
for every positive block-size list `sizes` summing to `m`,
`outDegreeSqSum (turanBlockChain sizes) ≤ outDegreeSqSum (turanBlockChain (optimalBlockSizes m))`,
with strict inequality whenever `sizes ≠ optimalBlockSizes m`. -/
theorem outDegreeSqSum_turanBlockChain_lt_of_ne_optimalBlockSizes :
    ∀ {m : ℕ} {sizes : List ℕ},
      (∀ u ∈ sizes, 1 ≤ u) →
      sizes.sum = m →
      sizes ≠ optimalBlockSizes m →
      outDegreeSqSum (turanBlockChain sizes) <
        outDegreeSqSum (turanBlockChain (optimalBlockSizes m)) := by
  intro m sizes hpos hsum hne
  suffices hgen : ∀ L : ℕ, ∀ s : List ℕ, s.length ≤ L →
      (∀ u ∈ s, 1 ≤ u) → s.sum = m → s ≠ optimalBlockSizes m →
      outDegreeSqSum (turanBlockChain s) <
        outDegreeSqSum (turanBlockChain (optimalBlockSizes m)) by
    exact hgen sizes.length sizes le_rfl hpos hsum hne
  intro L
  induction L with
  | zero =>
    intro s hlen _ hs_sum hs_ne
    have hs_nil : s = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hs_nil
    have hm0 : m = 0 := hs_sum.symm
    subst hm0
    exact absurd (by simp [optimalBlockSizes_def]) hs_ne
  | succ L ih =>
    intro s hlen hs_pos hs_sum hs_ne
    rcases s with _ | ⟨u, tail⟩
    · have hm0 : m = 0 := hs_sum.symm
      subst hm0
      exact absurd (by simp [optimalBlockSizes_def]) hs_ne
    · rcases tail with _ | ⟨v, rest⟩
      · have hu1 : 1 ≤ u := hs_pos u List.mem_cons_self
        have hum : u = m := by simpa using hs_sum
        subst hum
        have hu0 : u ≠ 0 := by omega
        by_cases h1 : u = 1
        · subst h1
          exact absurd (by simp [optimalBlockSizes_def]) hs_ne
        · by_cases hm3 : u % 3 = 1
          · have hopt : optimalBlockSizes u = [u - 1, 1] := by
              rw [optimalBlockSizes_def]; simp [hu0, h1, hm3]
            rw [hopt]
            obtain ⟨q, rfl⟩ : ∃ q : ℕ, u = 3 * q + 1 := ⟨u / 3, by omega⟩
            have hq : 1 ≤ q := by omega
            have hsub : 3 * q + 1 - 1 = 3 * q := by omega
            rw [hsub]
            exact outDegreeSqSum_turanBlockChain_lt_split_sink q hq
          · have hopt : optimalBlockSizes u = [u] := by
              rw [optimalBlockSizes_def]; simp [hu0, h1, hm3]
            exact absurd hopt.symm hs_ne
      · rcases rest with _ | ⟨w, rest'⟩
        · have hu1 : 1 ≤ u := hs_pos u List.mem_cons_self
          have hv1 : 1 ≤ v := hs_pos v (List.mem_cons_of_mem u List.mem_cons_self)
          have hm_eq : u + v = m := by simpa using hs_sum
          by_cases hex : v = 1 ∧ u % 3 = 0
          · rcases hex with ⟨rfl, hu3⟩
            have hm_ne0 : m ≠ 0 := by omega
            have hm_ne1 : m ≠ 1 := by omega
            have hm_mod : m % 3 = 1 := by omega
            have hu_sub : u = m - 1 := by omega
            have hopt : optimalBlockSizes m = [u, 1] := by
              rw [optimalBlockSizes_def]; simp [hm_ne0, hm_ne1, hm_mod, hu_sub]
            exact absurd hopt.symm hs_ne
          · have hd0 : 0 < mergeDelta0 u v := (mergeDelta0_pos_iff hu1 hv1).mpr hex
            have hmerge_id := outDegreeSqSum_turanBlockChain_merge_int u v []
            rw [List.sum_nil, mergeDelta_def, Int.ofNat_zero, zero_mul, add_zero] at hmerge_id
            have hlt_merge :
                outDegreeSqSum (turanBlockChain [u, v]) <
                  outDegreeSqSum (turanBlockChain [u + v]) := by omega
            by_cases heq_opt : [u + v] = optimalBlockSizes m
            · exact heq_opt ▸ hlt_merge
            · exact hlt_merge.trans (ih [u + v] (by simp at hlen ⊢; omega)
                (by intro x hx; simp at hx; omega) (by simpa using hm_eq) heq_opt)
        · let tail' := w :: rest'
          have hu1 : 1 ≤ u := hs_pos u List.mem_cons_self
          have hv1 : 1 ≤ v := hs_pos v (List.mem_cons_of_mem u List.mem_cons_self)
          have hw1 : 1 ≤ w :=
            hs_pos w (List.mem_cons_of_mem u (List.mem_cons_of_mem v List.mem_cons_self))
          have hW1 : 1 ≤ tail'.sum := by
            change 1 ≤ (w :: rest').sum; rw [List.sum_cons]; omega
          have hd_pos : 0 < mergeDelta u v tail'.sum := mergeDelta_pos_of_W_pos hu1 hv1 hW1
          have hmerge_id := outDegreeSqSum_turanBlockChain_merge_int u v tail'
          have hlt_merge :
              outDegreeSqSum (turanBlockChain (u :: v :: tail')) <
                outDegreeSqSum (turanBlockChain ((u + v) :: tail')) := by omega
          let s' := (u + v) :: tail'
          have hs'_pos : ∀ x ∈ s', 1 ≤ x := by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
            · omega
            · exact hs_pos x (List.mem_cons_of_mem u (List.mem_cons_of_mem v hmem))
          have hs'_sum : s'.sum = m := by
            dsimp only [s', tail']
            simp only [List.sum_cons] at hs_sum ⊢
            omega
          by_cases heq_opt : s' = optimalBlockSizes m
          · exact heq_opt ▸ hlt_merge
          · exact hlt_merge.trans (ih s' (by simp [s'] at hlen ⊢; omega) hs'_pos hs'_sum heq_opt)

/-- Weak maximization corollary: every positive block-size list summing to `m` has `outDegreeSqSum`
at most that of `optimalBlockSizes m`. -/
theorem outDegreeSqSum_turanBlockChain_le_optimalBlockSizes {m : ℕ} {sizes : List ℕ}
    (hpos : ∀ u ∈ sizes, 1 ≤ u) (hsum : sizes.sum = m) :
    outDegreeSqSum (turanBlockChain sizes) ≤
      outDegreeSqSum (turanBlockChain (optimalBlockSizes m)) := by
  by_cases hne : sizes = optimalBlockSizes m
  · exact hne ▸ le_rfl
  · exact (outDegreeSqSum_turanBlockChain_lt_of_ne_optimalBlockSizes hpos hsum hne).le

private lemma turanBlockChain_cast_eq_adj {l₁ l₂ : List ℕ} (hl : l₁ = l₂)
    (x y : Fin l₁.sum) :
    (turanBlockChain l₁).Adj x y ↔
      (turanBlockChain l₂).Adj (finCongr (congrArg List.sum hl) x)
        (finCongr (congrArg List.sum hl) y) := by
  subst hl; rfl

/-- Explicit order-preserving digraph isomorphism between
`turanBlockChain (optimalBlockSizes m)` and `extremalR4 m`. -/
def isoTuranBlockChainOptimalExtremalR4 (m : ℕ) :
    (turanBlockChain (optimalBlockSizes m)).Iso (extremalR4 m) where
  toEquiv := finCongr (sum_optimalBlockSizes m)
  map_rel_iff' := by
    intro x y
    let x' : Fin m := finCongr (sum_optimalBlockSizes m) x
    let y' : Fin m := finCongr (sum_optimalBlockSizes m) y
    change (extremalR4 m).Adj x' y' ↔ (turanBlockChain (optimalBlockSizes m)).Adj x y
    symm
    have hx_val : x'.val = x.val := rfl
    have hy_val : y'.val = y.val := rfl
    by_cases h0 : m = 0
    · subst h0; exact Fin.elim0 x'
    · by_cases h1 : m = 1
      · subst h1
        have hx0 : x.val = 0 := by have := x'.isLt; omega
        have hy0 : y.val = 0 := by have := y'.isLt; omega
        have hxy : x = y := Fin.ext (hx0.trans hy0.symm)
        have hxy' : x' = y' := Fin.ext (by omega)
        rw [hxy, hxy']
        exact iff_of_false
          ((isLoopless_turanBlockChain _).not_adj_self y)
          ((isLoopless_extremalR4 1).not_adj_self y')
      · by_cases hm3 : m % 3 = 1
        · have hopt : optimalBlockSizes m = [m - 1, 1] := by
            rw [optimalBlockSizes_def]; simp [h0, h1, hm3]
          have hcore : extremalR4CoreSize m = m - 1 := extremalR4CoreSize_eq_sub_one hm3
          let ex := finCongr (congrArg List.sum hopt) x
          let ey := finCongr (congrArg List.sum hopt) y
          have hex_val : ex.val = x.val := rfl
          have hey_val : ey.val = y.val := rfl
          rw [turanBlockChain_cast_eq_adj hopt x y, extremalR4_adj, hcore, hx_val, hy_val]
          change (turanBlockChain [m - 1, 1]).Adj ex ey ↔ _
          by_cases hxl : ex.val < m - 1 <;> by_cases hyl : ey.val < m - 1
          · rw [turanBlockChain_cons_adj_of_lt hxl hyl, directedTuran_adj]
            simp only [hex_val, hey_val] at hxl hyl ⊢
            have hnx : ¬ m - 1 ≤ x.val := Nat.not_le_of_lt hxl
            have hny : ¬ m - 1 ≤ y.val := Nat.not_le_of_lt hyl
            simp [hxl, hyl, hnx, hny]
          · have hadj := turanBlockChain_cons_adj_of_lt_of_ge hxl hyl
            simp only [hex_val, hey_val] at hxl hyl
            exact iff_of_true hadj (.inr (.inl ⟨hxl, Nat.le_of_not_lt hyl⟩))
          · have hnadj := not_turanBlockChain_cons_adj_of_ge_of_lt hxl hyl
            simp only [hex_val, hey_val] at hxl hyl
            refine iff_of_false hnadj ?_
            rintro (⟨hx_lt, -⟩ | ⟨hx_lt, -⟩ | ⟨-, hy_ge, -⟩) <;> omega
          · rw [turanBlockChain_cons_adj_of_ge hxl hyl]
            have hsame :
                (⟨ex.val - (m - 1), sub_lt_tail_sum _ hxl⟩ : Fin [1].sum) =
                  ⟨ey.val - (m - 1), sub_lt_tail_sum _ hyl⟩ := by
              ext; dsimp only [hex_val, hey_val]
              have := x'.isLt; have := y'.isLt; omega
            rw [hsame]
            refine iff_of_false ((isLoopless_turanBlockChain [1]).not_adj_self _) ?_
            simp only [hex_val, hey_val] at hxl hyl
            have hnot_lt : ¬ x' < y' := by
              rw [Fin.lt_def, hx_val, hy_val]
              have := x'.isLt; have := y'.isLt; omega
            rintro (⟨hx_lt, -⟩ | ⟨hx_lt, -⟩ | ⟨-, -, hlt⟩)
            · omega
            · omega
            · exact hnot_lt hlt
        · have hopt : optimalBlockSizes m = [m] := by
            rw [optimalBlockSizes_def]; simp [h0, h1, hm3]
          let ex := finCongr (congrArg List.sum hopt) x
          let ey := finCongr (congrArg List.sum hopt) y
          have hex_val : ex.val = x.val := rfl
          have hey_val : ey.val = y.val := rfl
          have hxl : ex.val < m := by rw [hex_val, ← hx_val]; exact x'.isLt
          have hyl : ey.val < m := by rw [hey_val, ← hy_val]; exact y'.isLt
          rw [turanBlockChain_cast_eq_adj hopt x y]
          change (turanBlockChain [m]).Adj ex ey ↔ _
          rw [turanBlockChain_cons_adj_of_lt hxl hyl,
            extremalR4_eq_directedTuran hm3, directedTuran_adj, directedTuran_adj,
            hex_val, hey_val, hx_val, hy_val]

/-- Exact equality `outDegreeSqSum (turanBlockChain (optimalBlockSizes m)) =
outDegreeSqSum (extremalR4 m)`. -/
theorem outDegreeSqSum_turanBlockChain_optimalBlockSizes (m : ℕ) :
    outDegreeSqSum (turanBlockChain (optimalBlockSizes m)) = outDegreeSqSum (extremalR4 m) :=
  outDegreeSqSum_iso_eq (isoTuranBlockChainOptimalExtremalR4 m)

end BlockMergeOptimization

/-! ### 3. Part 4: Blow-Up Rigidity (`D = extremalBlowup`) and Extremal Uniqueness -/

section RigidityAndUniqueness

/-- **Blow-up rigidity (`D = D'`)**: every $R_4$-extremal digraph `D` on a finite vertex type `V`
coincides arc-for-arc with its representative blow-up `extremalBlowup hext`. -/
theorem IsR4Extremal.eq_extremalBlowup {V : Type*} [Fintype V] {D : Digraph V}
    (hext : IsR4Extremal D) :
    D = extremalBlowup hext := by
  classical
  let m := Fintype.card V
  let D' := extremalBlowup hext
  obtain ⟨p, blk, u, hu_pos, hu_ncard, hsum_u, ⟨Φ⟩, hinter, hintra⟩ :=
    hext.exists_block_decomposition
  have hopt_eq : List.ofFn u = optimalBlockSizes m := by
    by_contra hne
    have hlt := outDegreeSqSum_turanBlockChain_lt_of_ne_optimalBlockSizes
      (fun x hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hu_pos i) hsum_u hne
    let eV : Fin (optimalBlockSizes m).sum ≃ V :=
      Fintype.equivOfCardEq ((Fintype.card_fin _).trans (sum_optimalBlockSizes m))
    let η := (turanBlockChain (optimalBlockSizes m)).isoMapEquiv eV
    have hl := η.isLoopless_iff.mp (isLoopless_turanBlockChain (optimalBlockSizes m))
    have hf : r4Tournament.IsFree ((turanBlockChain (optimalBlockSizes m)).mapEquiv eV) := by
      rw [Digraph.isFree_iff, ← η.containsCopy_iff_right]
      exact Digraph.isFree_iff.mp (isFree_r4Tournament_turanBlockChain (optimalBlockSizes m))
    have hub :
        outDegreeSqSum (turanBlockChain (optimalBlockSizes m)) ≤
          outDegreeSqSum (turanBlockChain (List.ofFn u)) :=
      calc
        outDegreeSqSum (turanBlockChain (optimalBlockSizes m))
            = outDegreeSqSum ((turanBlockChain (optimalBlockSizes m)).mapEquiv eV) :=
          outDegreeSqSum_iso_eq η
        _ ≤ outDegreeSqSum D := hext.outDegreeSqSum_le hl hf
        _ = outDegreeSqSum D' := (outDegreeSqSum_extremalBlowup_eq hext).symm
        _ = outDegreeSqSum (turanBlockChain (List.ofFn u)) := outDegreeSqSum_iso_eq Φ
    exact hlt.not_ge hub
  have hu1_singleton : ∀ i : Fin p, 0 < i.val → u i = 1 ∧ i.val = 1 ∧ p = 2 := by
    intro i hi_pos
    have hlen : (optimalBlockSizes m).length = p :=
      (congrArg List.length hopt_eq).symm.trans List.length_ofFn
    rw [optimalBlockSizes_def] at hlen hopt_eq
    split_ifs at hlen hopt_eq with h0 h1 hm3
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen
      have hi1 : i.val = 1 := by omega
      have hget : (List.ofFn u)[i.val]'(by simp [i.isLt]) = u i := List.getElem_ofFn _
      have hget_opt : (List.ofFn u)[i.val]'(by simp [i.isLt]) = 1 := by simp [hopt_eq, hi1]
      exact ⟨hget.symm.trans hget_opt, hi1, hlen.symm⟩
    · simp at hlen; omega
  have hsub_adj : ∀ x y : V, D.Adj x y → D'.Adj x y := by
    intro x y hxy
    have hnot_nonadj : ¬ (nonadjSetoid hext).r x y := by
      rw [nonadjSetoid_rel]; exact fun h ↦ h.1 hxy
    rcases lt_trichotomy (blk x) (blk y) with hlt | heq | hgt
    · exact (hinter hlt).1
    · exact (hintra heq).mpr hnot_nonadj
    · exfalso
      obtain ⟨hu_x1, hbx1, hp2⟩ := hu1_singleton (blk x) (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)
      have hsink : ∀ z : V, ¬ D'.Adj x z := by
        intro z hxz
        rcases lt_trichotomy (blk z) (blk x) with h1 | h2 | h3
        · exact (hinter h1).2.1 hxz
        · have hnc := (hu_ncard (blk x)).trans hu_x1
          obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hnc
          have hxw : x = w := Set.mem_singleton_iff.mp (hw ▸ rfl)
          have hzw : z = w := Set.mem_singleton_iff.mp (hw ▸ h2)
          rw [hxw, hzw] at hxz
          exact (isLoopless_extremalBlowup hext).not_adj_self w hxz
        · have hlt_z : (blk z).val < p := (blk z).isLt
          rw [Fin.lt_def, hbx1] at h3; omega
      have hout0 : D'.outDegree x = 0 := Digraph.outDegree_eq_zero_iff.mpr hsink
      have hD0 : D.outDegree x = 0 := (outDegree_eq_extremalBlowup hext x).trans hout0
      exact Digraph.outDegree_eq_zero_iff.mp hD0 y hxy
  ext x y
  refine ⟨hsub_adj x y, fun hxy' ↦ ?_⟩
  by_contra hnxy
  have hsub_finset :
      Finset.univ.filter (fun z : V ↦ D.Adj x z) ⊂
        Finset.univ.filter (fun z : V ↦ D'.Adj x z) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, hsub_adj x z (Finset.mem_filter.mp hz).2⟩,
        fun heq_f ↦ hnxy (Finset.mem_filter.mp (heq_f.symm ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy'⟩)).2⟩
  have hlt_deg : D.outDegree x < D'.outDegree x := by
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    exact Finset.card_lt_card hsub_finset
  exact (outDegree_eq_extremalBlowup hext x).not_lt hlt_deg

/-- **Uniqueness up to digraph isomorphism**: every $R_4$-extremal digraph `D` on an `m`-element
finite vertex type `V` is isomorphic to `extremalR4 m`. -/
theorem IsR4Extremal.nonempty_iso_extremalR4 {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m) {D : Digraph V} (hext : IsR4Extremal D) :
    Nonempty (D.Iso (extremalR4 m)) := by
  obtain ⟨p, blk, u, hu_pos, _, hsum_u, ⟨Φ⟩, -, -⟩ := hext.exists_block_decomposition
  have hsum_m : (List.ofFn u).sum = m := hsum_u.trans hcard
  have hopt_eq : List.ofFn u = optimalBlockSizes m := by
    by_contra hne
    have hlt := outDegreeSqSum_turanBlockChain_lt_of_ne_optimalBlockSizes
      (fun x hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hu_pos i) hsum_m hne
    let eV : Fin (optimalBlockSizes m).sum ≃ V :=
      Fintype.equivOfCardEq
        ((Fintype.card_fin _).trans ((sum_optimalBlockSizes m).trans hcard.symm))
    let η := (turanBlockChain (optimalBlockSizes m)).isoMapEquiv eV
    have hl := η.isLoopless_iff.mp (isLoopless_turanBlockChain (optimalBlockSizes m))
    have hf : r4Tournament.IsFree ((turanBlockChain (optimalBlockSizes m)).mapEquiv eV) := by
      rw [Digraph.isFree_iff, ← η.containsCopy_iff_right]
      exact Digraph.isFree_iff.mp (isFree_r4Tournament_turanBlockChain (optimalBlockSizes m))
    have hub :
        outDegreeSqSum (turanBlockChain (optimalBlockSizes m)) ≤
          outDegreeSqSum (turanBlockChain (List.ofFn u)) :=
      calc
        outDegreeSqSum (turanBlockChain (optimalBlockSizes m))
            = outDegreeSqSum ((turanBlockChain (optimalBlockSizes m)).mapEquiv eV) :=
          outDegreeSqSum_iso_eq η
        _ ≤ outDegreeSqSum D := hext.outDegreeSqSum_le hl hf
        _ = outDegreeSqSum (extremalBlowup hext) := (outDegreeSqSum_extremalBlowup_eq hext).symm
        _ = outDegreeSqSum (turanBlockChain (List.ofFn u)) := outDegreeSqSum_iso_eq Φ
    exact hlt.not_ge hub
  have hD_eq : D = extremalBlowup hext := hext.eq_extremalBlowup
  let castBlowup : D.Iso (extremalBlowup hext) := hD_eq ▸ RelIso.refl _
  let castChain :
      (turanBlockChain (List.ofFn u)).Iso (turanBlockChain (optimalBlockSizes m)) :=
    hopt_eq ▸ RelIso.refl _
  exact ⟨castBlowup.trans (Φ.trans (castChain.trans (isoTuranBlockChainOptimalExtremalR4 m)))⟩

/-- `extremalR4 m` is itself $R_4$-extremal for every `m : ℕ`. -/
theorem isR4Extremal_extremalR4 (m : ℕ) : IsR4Extremal (extremalR4 m) := by
  obtain ⟨D₀, hD₀⟩ := exists_isR4Extremal_fin m
  obtain ⟨φ⟩ := hD₀.nonempty_iso_extremalR4 (Fintype.card_fin m)
  exact (Iso.isR4Extremal_iff φ).mp hD₀

/-- **Exact characterization of $R_4$-extremal digraphs**: on any `m`-element finite vertex type
`V`, a digraph `D` is $R_4$-extremal if and only if `D` is isomorphic to `extremalR4 m`. -/
theorem isR4Extremal_iff_nonempty_iso_extremalR4 {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m) {D : Digraph V} :
    IsR4Extremal D ↔ Nonempty (D.Iso (extremalR4 m)) :=
  ⟨fun h ↦ h.nonempty_iso_extremalR4 hcard,
    fun ⟨φ⟩ ↦ (Iso.isR4Extremal_iff φ).mpr (isR4Extremal_extremalR4 m)⟩

/-- **Exact out-degree $L_2$ Turán theorem for $R_4$**: `exL2Out m r4Tournament` equals
`outDegreeSqSum (extremalR4 m)` for every `m : ℕ`. -/
theorem exL2Out_r4Tournament (m : ℕ) :
    exL2Out m r4Tournament = outDegreeSqSum (extremalR4 m) :=
  ((isR4Extremal_iff_outDegreeSqSum_eq_exL2Out (Fintype.card_fin m)).mp
    (isR4Extremal_extremalR4 m)).2.2.symm

/-- **Uniqueness of $L_2$ maximizers for $R_4$**: for any loopless `r4Tournament`-free digraph `D`
on an `m`-element finite vertex type `V`, `outDegreeSqSum D = exL2Out m r4Tournament` holds if and
only if `D` is isomorphic to `extremalR4 m`. -/
theorem outDegreeSqSum_eq_exL2Out_r4Tournament_iff_nonempty_iso_extremalR4
    {V : Type*} [Fintype V] {m : ℕ} (hcard : Fintype.card V = m) {D : Digraph V}
    (hloop : D.IsLoopless) (hfree : r4Tournament.IsFree D) :
    outDegreeSqSum D = exL2Out m r4Tournament ↔ Nonempty (D.Iso (extremalR4 m)) := by
  rw [← isR4Extremal_iff_nonempty_iso_extremalR4 hcard,
    isR4Extremal_iff_outDegreeSqSum_eq_exL2Out hcard]
  exact ⟨fun h ↦ ⟨hloop, hfree, h⟩, fun h ↦ h.2.2⟩

end RigidityAndUniqueness

/-! ### 4. Closed-Form Polynomial Evaluations of `exL2Out m r4Tournament` -/

section ClosedFormFormulas

/-- Closed-form evaluation `exL2Out (3 * q) r4Tournament = 12 * q ^ 3`. -/
theorem exL2Out_r4Tournament_three_mul (q : ℕ) :
    exL2Out (3 * q) r4Tournament = 12 * q ^ 3 := by
  rw [exL2Out_r4Tournament, outDegreeSqSum_extremalR4_three_mul]

/-- Closed-form evaluation `exL2Out (3 * q + 1) r4Tournament = 12 * q ^ 3 + 12 * q ^ 2 + 3 * q`
for all `q : ℕ` (including `q = 0`, where both sides equal `0`). -/
theorem exL2Out_r4Tournament_three_mul_add_one (q : ℕ) :
    exL2Out (3 * q + 1) r4Tournament = 12 * q ^ 3 + 12 * q ^ 2 + 3 * q := by
  rw [exL2Out_r4Tournament, outDegreeSqSum_extremalR4_three_mul_add_one]

/-- Closed-form evaluation
`exL2Out (3 * q + 2) r4Tournament = 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2`. -/
theorem exL2Out_r4Tournament_three_mul_add_two (q : ℕ) :
    exL2Out (3 * q + 2) r4Tournament = 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2 := by
  rw [exL2Out_r4Tournament, outDegreeSqSum_extremalR4_three_mul_add_two]

/-- Combined exact evaluations of `exL2Out m r4Tournament` across all three residue classes modulo
`3`. -/
theorem exL2Out_r4Tournament_all (q : ℕ) :
    exL2Out (3 * q) r4Tournament = 12 * q ^ 3 ∧
      exL2Out (3 * q + 1) r4Tournament = 12 * q ^ 3 + 12 * q ^ 2 + 3 * q ∧
      exL2Out (3 * q + 2) r4Tournament = 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2 :=
  ⟨exL2Out_r4Tournament_three_mul q,
    exL2Out_r4Tournament_three_mul_add_one q,
    exL2Out_r4Tournament_three_mul_add_two q⟩

/-- Closed-form piecewise polynomial formula for `exL2Out m r4Tournament` in terms of `q = m / 3`
and `m % 3`, matching all three branches of the source theorem on `R_4` for every `m : ℕ`. -/
theorem exL2Out_r4Tournament_mod_three (m : ℕ) :
    exL2Out m r4Tournament =
      let q := m / 3
      if m % 3 = 0 then 12 * q ^ 3
      else if m % 3 = 1 then 12 * q ^ 3 + 12 * q ^ 2 + 3 * q
      else 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2 := by
  dsimp only
  let q := m / 3
  have hm : m = 3 * q ∨ m = 3 * q + 1 ∨ m = 3 * q + 2 := by omega
  rcases hm with hm | hm | hm
  · have hmod : m % 3 = 0 := by omega
    have hq_eq : m / 3 = q := rfl
    simp only [hmod, ↓reduceIte, hq_eq]
    rw [hm, exL2Out_r4Tournament_three_mul]
  · have hmod1 : m % 3 = 1 := by omega
    have hq_eq : m / 3 = q := rfl
    simp only [hmod1, ↓reduceIte, hq_eq]; norm_num
    rw [hm, exL2Out_r4Tournament_three_mul_add_one]
  · have hmod2 : m % 3 = 2 := by omega
    have hq_eq : m / 3 = q := rfl
    simp only [hmod2, hq_eq]; norm_num
    rw [hm, exL2Out_r4Tournament_three_mul_add_two]

end ClosedFormFormulas

end Papers.arxiv_2609_05042
