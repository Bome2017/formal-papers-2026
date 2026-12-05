module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "Formal Foundations and
   Proof-Carrying Certificates for q-ary Covering Codes in Lean 4", arXiv:2606.09600 (v1),
   https://arxiv.org/abs/2606.09600v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09600.CoveringNumber

/-!
# Two-Block Cyclic Upper Bound for `K_q(3, 1)`

Formalizes Section 9.4 of Andreas Florath, *Formal
Foundations and Proof-Carrying Certificates for q-ary Covering Codes in Lean 4*
(`arXiv:2606.09600v1`), proved under standard Lean axioms.

Given an alphabet size `q`, splitting `{0, ..., q - 1}` into consecutive blocks `[0, q / 2)` and
`[q / 2, q)` and taking the cyclic length-three code `(i, (i + j) mod m, j)` on each block
yields a finite covering code of radius `1` and cardinality `(q / 2) ^ 2 + (q - q / 2) ^ 2 =
(q ^ 2 + 1) / 2`.

## Main declarations
* `Papers.arxiv_2606_09600.cyclicBlockWord`,
  `Papers.arxiv_2606_09600.cyclicBlockCode`,
  `Papers.arxiv_2606_09600.card_cyclicBlockCode`,
  `Papers.arxiv_2606_09600.card_cyclicBlockCode_le`.
* `Papers.arxiv_2606_09600.cyclicBlockCode_covers_of_two_in_block`,
  `Papers.arxiv_2606_09600.cyclicBlockCode_covers_of_card_in_block`.
* `Papers.arxiv_2606_09600.twoBlockCyclic331Code`,
  `Papers.arxiv_2606_09600.card_twoBlockCyclic331Code`,
  `Papers.arxiv_2606_09600.card_twoBlockCyclic331Code_le`,
  `Papers.arxiv_2606_09600.twoBlockCyclic331Code_covers`,
  `Papers.arxiv_2606_09600.twoBlockCyclic331Upper_valid`,
  `Papers.arxiv_2606_09600.twoBlockCyclic331_eq`,
  `Papers.arxiv_2606_09600.twoBlockCyclic331Upper_ceil_valid`.
* `Papers.arxiv_2606_09600.minCoveringCard_three_one_le`,
  `Papers.arxiv_2606_09600.minCoveringCard_three_one_le_ceil`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 9.4,
  Appendix A (`\label{app:artifact-map}`, Table `\label{tab:artifact-map}`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

section BlockCyclicCode

/-- Length-three cyclic codeword `(off + i, off + (i + j) mod m, off + j)` supported on the
contiguous block `[off, off + m)` inside `Fin q`. -/
def cyclicBlockWord (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m) : QaryWord q 3 :=
  fun k ↦ match k.1 with
    | 0 => ⟨off + i.1, by omega⟩
    | 1 => ⟨off + (i.1 + j.1) % m, by
        have hlt : (i.1 + j.1) % m < m := Nat.mod_lt _ i.pos
        omega⟩
    | _ => ⟨off + j.1, by omega⟩

/-- Definitional expansion of `cyclicBlockWord`. -/
theorem cyclicBlockWord_def (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m) :
    cyclicBlockWord q m off hm i j =
      fun k : Fin 3 ↦ match k.1 with
        | 0 => ⟨off + i.1, by omega⟩
        | 1 => ⟨off + (i.1 + j.1) % m, by
            have hlt : (i.1 + j.1) % m < m := Nat.mod_lt _ i.pos
            omega⟩
        | _ => ⟨off + j.1, by omega⟩ := by
  rfl

/-- Natural-number value of coordinate `0` of `cyclicBlockWord`. -/
@[simp, grind =]
theorem cyclicBlockWord_val_zero (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m) :
    (cyclicBlockWord q m off hm i j 0).1 = off + i.1 := by
  rfl

/-- Natural-number value of coordinate `1` of `cyclicBlockWord`. -/
@[simp, grind =]
theorem cyclicBlockWord_val_one (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m) :
    (cyclicBlockWord q m off hm i j 1).1 = off + (i.1 + j.1) % m := by
  rfl

/-- Natural-number value of coordinate `2` of `cyclicBlockWord`. -/
@[simp, grind =]
theorem cyclicBlockWord_val_two (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m) :
    (cyclicBlockWord q m off hm i j 2).1 = off + j.1 := by
  rfl

/-- Coordinate `0` of `cyclicBlockWord` as an element of `Fin q`. -/
theorem cyclicBlockWord_zero (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m) :
    cyclicBlockWord q m off hm i j 0 = ⟨off + i.1, by omega⟩ := by
  rfl

/-- Coordinate `1` of `cyclicBlockWord` as an element of `Fin q`. -/
theorem cyclicBlockWord_one (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m) :
    cyclicBlockWord q m off hm i j 1 =
      ⟨off + (i.1 + j.1) % m, by
        have hlt : (i.1 + j.1) % m < m := Nat.mod_lt _ i.pos
        omega⟩ := by
  rfl

/-- Coordinate `2` of `cyclicBlockWord` as an element of `Fin q`. -/
theorem cyclicBlockWord_two (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m) :
    cyclicBlockWord q m off hm i j 2 = ⟨off + j.1, by omega⟩ := by
  rfl

/-- Every coordinate of `cyclicBlockWord` lies in the contiguous interval `[off, off + m)`. -/
theorem cyclicBlockWord_mem_block (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m)
    (k : Fin 3) :
    off ≤ (cyclicBlockWord q m off hm i j k).1 ∧
      (cyclicBlockWord q m off hm i j k).1 < off + m := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact ⟨Nat.le_add_right off i.1, Nat.add_lt_add_left i.isLt off⟩
  · exact ⟨Nat.le_add_right off _, Nat.add_lt_add_left (Nat.mod_lt _ i.pos) off⟩
  · exact ⟨Nat.le_add_right off j.1, Nat.add_lt_add_left j.isLt off⟩
  · omega

/-- Coordinates `0` and `2` recover the parameters `(i, j)` of `cyclicBlockWord`. -/
theorem cyclicBlockWord_injective (q m off : ℕ) (hm : off + m ≤ q) :
    Function.Injective (fun p : Fin m × Fin m ↦ cyclicBlockWord q m off hm p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h0 : (cyclicBlockWord q m off hm i₁ j₁ 0).1 =
      (cyclicBlockWord q m off hm i₂ j₂ 0).1 := congrArg (fun w ↦ (w 0).1) h
  have h2 : (cyclicBlockWord q m off hm i₁ j₁ 2).1 =
      (cyclicBlockWord q m off hm i₂ j₂ 2).1 := congrArg (fun w ↦ (w 2).1) h
  simp only [cyclicBlockWord_val_zero, cyclicBlockWord_val_two] at h0 h2
  exact Prod.ext (Fin.ext (Nat.add_left_cancel h0)) (Fin.ext (Nat.add_left_cancel h2))

/-- Equality characterization for two cyclic block codewords on the same block. -/
theorem cyclicBlockWord_eq_iff (q m off : ℕ) (hm : off + m ≤ q) (i₁ j₁ i₂ j₂ : Fin m) :
    cyclicBlockWord q m off hm i₁ j₁ = cyclicBlockWord q m off hm i₂ j₂ ↔
      i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hp : (i₁, j₁) = (i₂, j₂) := cyclicBlockWord_injective q m off hm h
    exact Prod.ext_iff.mp hp
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Finite cyclic block code of length `3` supported on `[off, off + m)` inside `Fin q`. -/
def cyclicBlockCode (q m off : ℕ) (hm : off + m ≤ q) : Finset (QaryWord q 3) :=
  (Finset.univ : Finset (Fin m × Fin m)).image fun p ↦ cyclicBlockWord q m off hm p.1 p.2

/-- Definitional expansion of `cyclicBlockCode`. -/
theorem cyclicBlockCode_def (q m off : ℕ) (hm : off + m ≤ q) :
    cyclicBlockCode q m off hm =
      (Finset.univ : Finset (Fin m × Fin m)).image fun p ↦
        cyclicBlockWord q m off hm p.1 p.2 := by
  rfl

/-- Membership characterization for `cyclicBlockCode`. -/
@[simp, grind =]
theorem mem_cyclicBlockCode_iff {q m off : ℕ} {hm : off + m ≤ q} {c : QaryWord q 3} :
    c ∈ cyclicBlockCode q m off hm ↔ ∃ i j : Fin m, cyclicBlockWord q m off hm i j = c := by
  rw [cyclicBlockCode_def]
  simp

/-- Every cyclic block codeword belongs to `cyclicBlockCode`. -/
theorem cyclicBlockWord_mem_cyclicBlockCode (q m off : ℕ) (hm : off + m ≤ q) (i j : Fin m) :
    cyclicBlockWord q m off hm i j ∈ cyclicBlockCode q m off hm :=
  mem_cyclicBlockCode_iff.mpr ⟨i, j, rfl⟩

/-- Every coordinate of any codeword in `cyclicBlockCode` lies in `[off, off + m)`. -/
theorem mem_cyclicBlockCode_bounds {q m off : ℕ} {hm : off + m ≤ q} {c : QaryWord q 3}
    (hc : c ∈ cyclicBlockCode q m off hm) (k : Fin 3) :
    off ≤ (c k).1 ∧ (c k).1 < off + m := by
  obtain ⟨i, j, rfl⟩ := mem_cyclicBlockCode_iff.mp hc
  exact cyclicBlockWord_mem_block q m off hm i j k

/-- Exact cardinality of `cyclicBlockCode q m off hm` is `m ^ 2`. -/
theorem card_cyclicBlockCode (q m off : ℕ) (hm : off + m ≤ q) :
    (cyclicBlockCode q m off hm).card = m ^ 2 := by
  rw [cyclicBlockCode_def,
    Finset.card_image_of_injective _ (cyclicBlockWord_injective q m off hm)]
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- Upper bound `(cyclicBlockCode q m off hm).card ≤ m ^ 2`. -/
theorem card_cyclicBlockCode_le (q m off : ℕ) (hm : off + m ≤ q) :
    (cyclicBlockCode q m off hm).card ≤ m ^ 2 :=
  (card_cyclicBlockCode q m off hm).le

/-- Cyclic block codes on separated intervals `[off₁, off₁ + m₁)` and `[off₂, off₂ + m₂)`
with `off₁ + m₁ ≤ off₂` are disjoint. -/
theorem disjoint_cyclicBlockCode {q m₁ off₁ m₂ off₂ : ℕ}
    (hm₁ : off₁ + m₁ ≤ q) (hm₂ : off₂ + m₂ ≤ q) (hsep : off₁ + m₁ ≤ off₂) :
    Disjoint (cyclicBlockCode q m₁ off₁ hm₁) (cyclicBlockCode q m₂ off₂ hm₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  have h₁ := (mem_cyclicBlockCode_bounds hc₁ 0).2
  have h₂ := (mem_cyclicBlockCode_bounds hc₂ 0).1
  omega

end BlockCyclicCode

section BlockCovering

private lemma add_sub_mod_eq {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (b + m - a) % m) % m = b := by
  rw [Nat.add_mod_mod]
  have h : a + (b + m - a) = b + m := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma sub_add_mod_eq {m a b : ℕ} (ha : a < m) (hb : b < m) :
    ((a + m - b) % m + b) % m = a := by
  rw [Nat.add_comm]
  exact add_sub_mod_eq hb ha

/-- Two length-`3` words that agree at two distinct coordinates lie within Hamming distance `1`. -/
theorem dist_le_one_of_agree_two {q : ℕ} {x y : QaryWord q 3} {a b : Fin 3}
    (hab : a ≠ b) (ha : x a = y a) (hb : x b = y b) : dist x y ≤ 1 := by
  rw [dist_eq_card_filter]
  have hsub :
      (Finset.univ.filter fun k : Fin 3 ↦ x k ≠ y k) ⊆ ({a, b}ᶜ : Finset (Fin 3)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hk ⊢
    exact ⟨fun h ↦ hk (h ▸ ha), fun h ↦ hk (h ▸ hb)⟩
  have hcard : ({a, b}ᶜ : Finset (Fin 3)).card = 1 := by
    rw [Finset.card_compl, Finset.card_pair hab, Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans_eq hcard

/-- If coordinates `0` and `1` of `x` lie in `[off, off + m)`, then `x` is within Hamming
distance `1` of a codeword in `cyclicBlockCode q m off hm`. -/
theorem cyclicBlockCode_covers_of_zero_one (q m off : ℕ) (hm : off + m ≤ q)
    (x : QaryWord q 3)
    (h0 : off ≤ (x 0).1 ∧ (x 0).1 < off + m)
    (h1 : off ≤ (x 1).1 ∧ (x 1).1 < off + m) :
    ∃ c ∈ cyclicBlockCode q m off hm, dist x c ≤ 1 := by
  have hmpos : 0 < m := by omega
  have ha : (x 0).1 - off < m := by omega
  have hb : (x 1).1 - off < m := by omega
  let i : Fin m := ⟨(x 0).1 - off, ha⟩
  let j : Fin m := ⟨((x 1).1 - off + m - ((x 0).1 - off)) % m, Nat.mod_lt _ hmpos⟩
  refine ⟨cyclicBlockWord q m off hm i j, cyclicBlockWord_mem_cyclicBlockCode q m off hm i j, ?_⟩
  refine dist_le_one_of_agree_two (a := 0) (b := 1) (by decide) ?_ ?_
  · apply Fin.ext
    rw [cyclicBlockWord_val_zero]
    change (x 0).1 = off + ((x 0).1 - off)
    omega
  · apply Fin.ext
    rw [cyclicBlockWord_val_one]
    have hmod := add_sub_mod_eq ha hb
    change (x 1).1 = off + ((x 0).1 - off + ((x 1).1 - off + m - ((x 0).1 - off)) % m) % m
    rw [hmod]
    omega

/-- If coordinates `0` and `2` of `x` lie in `[off, off + m)`, then `x` is within Hamming
distance `1` of a codeword in `cyclicBlockCode q m off hm`. -/
theorem cyclicBlockCode_covers_of_zero_two (q m off : ℕ) (hm : off + m ≤ q)
    (x : QaryWord q 3)
    (h0 : off ≤ (x 0).1 ∧ (x 0).1 < off + m)
    (h2 : off ≤ (x 2).1 ∧ (x 2).1 < off + m) :
    ∃ c ∈ cyclicBlockCode q m off hm, dist x c ≤ 1 := by
  have ha : (x 0).1 - off < m := by omega
  have hb : (x 2).1 - off < m := by omega
  let i : Fin m := ⟨(x 0).1 - off, ha⟩
  let j : Fin m := ⟨(x 2).1 - off, hb⟩
  refine ⟨cyclicBlockWord q m off hm i j, cyclicBlockWord_mem_cyclicBlockCode q m off hm i j, ?_⟩
  refine dist_le_one_of_agree_two (a := 0) (b := 2) (by decide) ?_ ?_
  · apply Fin.ext
    rw [cyclicBlockWord_val_zero]
    change (x 0).1 = off + ((x 0).1 - off)
    omega
  · apply Fin.ext
    rw [cyclicBlockWord_val_two]
    change (x 2).1 = off + ((x 2).1 - off)
    omega

/-- If coordinates `1` and `2` of `x` lie in `[off, off + m)`, then `x` is within Hamming
distance `1` of a codeword in `cyclicBlockCode q m off hm`. -/
theorem cyclicBlockCode_covers_of_one_two (q m off : ℕ) (hm : off + m ≤ q)
    (x : QaryWord q 3)
    (h1 : off ≤ (x 1).1 ∧ (x 1).1 < off + m)
    (h2 : off ≤ (x 2).1 ∧ (x 2).1 < off + m) :
    ∃ c ∈ cyclicBlockCode q m off hm, dist x c ≤ 1 := by
  have hmpos : 0 < m := by omega
  have ha : (x 1).1 - off < m := by omega
  have hb : (x 2).1 - off < m := by omega
  let i : Fin m := ⟨((x 1).1 - off + m - ((x 2).1 - off)) % m, Nat.mod_lt _ hmpos⟩
  let j : Fin m := ⟨(x 2).1 - off, hb⟩
  refine ⟨cyclicBlockWord q m off hm i j, cyclicBlockWord_mem_cyclicBlockCode q m off hm i j, ?_⟩
  refine dist_le_one_of_agree_two (a := 1) (b := 2) (by decide) ?_ ?_
  · apply Fin.ext
    rw [cyclicBlockWord_val_one]
    have hmod := sub_add_mod_eq ha hb
    change (x 1).1 = off + (((x 1).1 - off + m - ((x 2).1 - off)) % m + ((x 2).1 - off)) % m
    rw [hmod]
    omega
  · apply Fin.ext
    rw [cyclicBlockWord_val_two]
    change (x 2).1 = off + ((x 2).1 - off)
    omega

/-- Block covering lemma: if at least one pair of coordinates of `x` lies in `[off, off + m)`,
then `x` lies within Hamming distance `1` of a codeword in `cyclicBlockCode q m off hm`. -/
theorem cyclicBlockCode_covers_of_two_in_block (q m off : ℕ) (hm : off + m ≤ q)
    (x : QaryWord q 3)
    (hx :
      ((off ≤ (x 0).1 ∧ (x 0).1 < off + m) ∧ (off ≤ (x 1).1 ∧ (x 1).1 < off + m)) ∨
      ((off ≤ (x 0).1 ∧ (x 0).1 < off + m) ∧ (off ≤ (x 2).1 ∧ (x 2).1 < off + m)) ∨
      ((off ≤ (x 1).1 ∧ (x 1).1 < off + m) ∧ (off ≤ (x 2).1 ∧ (x 2).1 < off + m))) :
    ∃ c ∈ cyclicBlockCode q m off hm, dist x c ≤ 1 := by
  rcases hx with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · exact cyclicBlockCode_covers_of_zero_one q m off hm x h0 h1
  · exact cyclicBlockCode_covers_of_zero_two q m off hm x h0 h2
  · exact cyclicBlockCode_covers_of_one_two q m off hm x h1 h2

private lemma fin3_card_eq_sum (s : Finset (Fin 3)) :
    s.card =
      (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 1 else 0) + (if 2 ∈ s then 1 else 0) := by
  have h : s.card = ∑ k : Fin 3, if k ∈ s then 1 else 0 := by
    simp [Finset.sum_ite_mem]
  rw [h, Fin.sum_univ_three]

private lemma two_mem_fin3_of_card_ge_two {s : Finset (Fin 3)} (hs : 2 ≤ s.card) :
    (0 ∈ s ∧ 1 ∈ s) ∨ (0 ∈ s ∧ 2 ∈ s) ∨ (1 ∈ s ∧ 2 ∈ s) := by
  have hcard := fin3_card_eq_sum s
  by_cases h0 : 0 ∈ s <;> by_cases h1 : 1 ∈ s <;> by_cases h2 : 2 ∈ s <;> simp_all

/-- Cardinality form of the block covering lemma: if at least `2` coordinates of `x` lie in
`[off, off + m)`, then `x` lies within Hamming distance `1` of `cyclicBlockCode q m off hm`. -/
theorem cyclicBlockCode_covers_of_card_in_block (q m off : ℕ) (hm : off + m ≤ q)
    (x : QaryWord q 3)
    (hcard : 2 ≤ (Finset.univ.filter fun k : Fin 3 ↦
      off ≤ (x k).1 ∧ (x k).1 < off + m).card) :
    ∃ c ∈ cyclicBlockCode q m off hm, dist x c ≤ 1 := by
  have htwo := two_mem_fin3_of_card_ge_two hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htwo
  exact cyclicBlockCode_covers_of_two_in_block q m off hm x htwo

end BlockCovering

section TwoBlockUnion

/-- Uniform two-block cyclic covering code of length `3` over `Fin q`, taking the union of the
cyclic block codes on `[0, q / 2)` and `[q / 2, q)`. -/
def twoBlockCyclic331Code (q : ℕ) : Finset (QaryWord q 3) :=
  cyclicBlockCode q (q / 2) 0 (by omega) ∪
    cyclicBlockCode q (q - q / 2) (q / 2) (by omega)

/-- Definitional expansion of `twoBlockCyclic331Code`. -/
theorem twoBlockCyclic331Code_def (q : ℕ) :
    twoBlockCyclic331Code q =
      cyclicBlockCode q (q / 2) 0 (by omega) ∪
        cyclicBlockCode q (q - q / 2) (q / 2) (by omega) := by
  rfl

/-- Membership characterization for `twoBlockCyclic331Code`. -/
@[simp, grind =]
theorem mem_twoBlockCyclic331Code_iff (q : ℕ) (c : QaryWord q 3) :
    c ∈ twoBlockCyclic331Code q ↔
      c ∈ cyclicBlockCode q (q / 2) 0 (by omega) ∨
        c ∈ cyclicBlockCode q (q - q / 2) (q / 2) (by omega) := by
  rw [twoBlockCyclic331Code_def, Finset.mem_union]

/-- Exact cardinality of `twoBlockCyclic331Code q` is `(q / 2) ^ 2 + (q - q / 2) ^ 2`. -/
theorem card_twoBlockCyclic331Code (q : ℕ) :
    (twoBlockCyclic331Code q).card = (q / 2) ^ 2 + (q - q / 2) ^ 2 := by
  rw [twoBlockCyclic331Code_def,
    Finset.card_union_of_disjoint (disjoint_cyclicBlockCode (by omega) (by omega) (by omega)),
    card_cyclicBlockCode, card_cyclicBlockCode]

/-- Upper bound `(twoBlockCyclic331Code q).card ≤ (q / 2) ^ 2 + (q - q / 2) ^ 2`. -/
theorem card_twoBlockCyclic331Code_le (q : ℕ) :
    (twoBlockCyclic331Code q).card ≤ (q / 2) ^ 2 + (q - q / 2) ^ 2 :=
  (card_twoBlockCyclic331Code q).le

/-- Covering property: for every `q`, `twoBlockCyclic331Code q` is a radius-`1` covering code
of `QaryWord q 3`. -/
theorem twoBlockCyclic331Code_covers (q : ℕ) : CoversFinset (twoBlockCyclic331Code q) 1 := by
  rw [coversFinset_def]
  intro x
  let s₁ : Finset (Fin 3) := Finset.univ.filter fun k : Fin 3 ↦ (x k).1 < q / 2
  let s₂ : Finset (Fin 3) := Finset.univ.filter fun k : Fin 3 ↦ q / 2 ≤ (x k).1
  have hsum : s₁.card + s₂.card = 3 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3))) (fun k : Fin 3 ↦ (x k).1 < q / 2)
    simpa [s₁, s₂, not_lt, Finset.card_univ, Fintype.card_fin] using hpart
  have hpig : 2 ≤ s₁.card ∨ 2 ≤ s₂.card := by omega
  rcases hpig with hs₁ | hs₂
  · have hsub : s₁ ⊆ Finset.univ.filter
        fun k : Fin 3 ↦ 0 ≤ (x k).1 ∧ (x k).1 < 0 + q / 2 := by
      intro k hk
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨Nat.zero_le _, by omega⟩
    obtain ⟨c, hc, hdist⟩ := cyclicBlockCode_covers_of_card_in_block q (q / 2) 0 (by omega) x
      (hs₁.trans (Finset.card_le_card hsub))
    exact ⟨c, (mem_twoBlockCyclic331Code_iff q c).mpr (Or.inl hc), hdist⟩
  · have hsub : s₂ ⊆ Finset.univ.filter
        fun k : Fin 3 ↦ q / 2 ≤ (x k).1 ∧ (x k).1 < q / 2 + (q - q / 2) := by
      intro k hk
      simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hlt : (x k).1 < q := (x k).isLt
      exact ⟨hk, by omega⟩
    obtain ⟨c, hc, hdist⟩ := cyclicBlockCode_covers_of_card_in_block q (q - q / 2) (q / 2)
      (by omega) x (hs₂.trans (Finset.card_le_card hsub))
    exact ⟨c, (mem_twoBlockCyclic331Code_iff q c).mpr (Or.inr hc), hdist⟩

/-- Uniform two-block cyclic upper-bound certificate `K_q(3, 1) ≤ (q / 2) ^ 2 + (q - q / 2) ^ 2`
for all `q` (Section 9.4). -/
theorem twoBlockCyclic331Upper_valid (q : ℕ) :
    QaryKUpper q 3 1 ((q / 2) ^ 2 + (q - q / 2) ^ 2) := by
  rw [qaryKUpper_def]
  exact ⟨twoBlockCyclic331Code q, card_twoBlockCyclic331Code_le q, twoBlockCyclic331Code_covers q⟩

/-- Algebraic identity `(q / 2) ^ 2 + (q - q / 2) ^ 2 = (q ^ 2 + 1) / 2` equating the two-block
cyclic upper bound with `⌈q ^ 2 / 2⌉` (Section 9.4). -/
theorem twoBlockCyclic331_eq (q : ℕ) :
    (q / 2) ^ 2 + (q - q / 2) ^ 2 = (q ^ 2 + 1) / 2 := by
  rcases Nat.even_or_odd' q with ⟨k, rfl | rfl⟩
  · have hk1 : 2 * k / 2 = k := by omega
    have hk2 : 2 * k - k = k := by omega
    have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by
      rw [sq, sq, Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
    rw [hk1, hk2, hsq]
    omega
  · have hk1 : (2 * k + 1) / 2 = k := by omega
    have hk2 : 2 * k + 1 - k = k + 1 := by omega
    have hsq1 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by
      rw [sq, sq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hsq2 : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by
      have h2k : 2 * k * (2 * k) = 4 * k ^ 2 := by
        rw [sq, Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
      rw [sq, Nat.add_mul, Nat.mul_add, Nat.mul_add, h2k]
      omega
    rw [hk1, hk2, hsq1, hsq2]
    omega

/-- Ceiling-form uniform two-block cyclic upper bound `K_q(3, 1) ≤ (q ^ 2 + 1) / 2` for all
`q` (Section 9.4). -/
theorem twoBlockCyclic331Upper_ceil_valid (q : ℕ) :
    QaryKUpper q 3 1 ((q ^ 2 + 1) / 2) := by
  rw [← twoBlockCyclic331_eq q]
  exact twoBlockCyclic331Upper_valid q

end TwoBlockUnion

section CanonicalBridges

/-- Canonical `TauCeti.minCoveringCard` version of `twoBlockCyclic331Upper_valid` for `1 ≤ q`. -/
theorem minCoveringCard_three_one_le {q : ℕ} (hq : 1 ≤ q) :
    TauCeti.minCoveringCard q 3 1 ≤ (q / 2) ^ 2 + (q - q / 2) ^ 2 :=
  (qaryKUpper_iff_minCoveringCard_le hq 3 1 _).mp (twoBlockCyclic331Upper_valid q)

/-- Canonical `TauCeti.minCoveringCard` version of `twoBlockCyclic331Upper_ceil_valid` for
`1 ≤ q`. -/
theorem minCoveringCard_three_one_le_ceil {q : ℕ} (hq : 1 ≤ q) :
    TauCeti.minCoveringCard q 3 1 ≤ (q ^ 2 + 1) / 2 :=
  (qaryKUpper_iff_minCoveringCard_le hq 3 1 _).mp (twoBlockCyclic331Upper_ceil_valid q)

end CanonicalBridges

end Papers.arxiv_2606_09600
