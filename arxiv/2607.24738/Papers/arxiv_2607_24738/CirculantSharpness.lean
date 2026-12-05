module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Antipath

/-!
# Circulant Tournaments and Restricted Subtournaments for Antipath Sharpness

This module constructs the `t`-regular circulant tournament `circulantTournament t` on
`ZMod (2 * t + 1)` and its `k`-vertex induced subtournament `inducedCirculantTournament k` on
`Fin k`, establishing their tournament, degree, minimum semidegree, and minimum pseudo-semidegree
identities together with the `k = 2` antipath and anticycle sharpness properties used in
Proposition 1.4 of Gao and Lo (`arXiv:2607.24738v1`). All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2607_24738.circulantTournament`,
  `Papers.arxiv_2607_24738.circulantTournament_def`,
  `Papers.arxiv_2607_24738.circulantTournament_adj`,
  `Papers.arxiv_2607_24738.instDecidableRelCirculantTournamentAdj`: the `t`-regular circulant
  tournament on `ZMod (2 * t + 1)`.
- `Papers.arxiv_2607_24738.isTournament_circulantTournament`,
  `Papers.arxiv_2607_24738.outDegree_circulantTournament`,
  `Papers.arxiv_2607_24738.inDegree_circulantTournament`,
  `Papers.arxiv_2607_24738.minSemidegree_circulantTournament`,
  `Papers.arxiv_2607_24738.minPseudoSemidegree_circulantTournament`: tournament and degree API for
  `circulantTournament`.
- `Papers.arxiv_2607_24738.not_containsAntipath_four_circulantTournament_two`,
  `Papers.arxiv_2607_24738.not_containsAnticycle_four_circulantTournament_two`: absence of
  `4`-antipaths and `4`-anticycles in the `2`-regular tournament on `ZMod 5`.
- `Papers.arxiv_2607_24738.inducedCirculantTournament`,
  `Papers.arxiv_2607_24738.inducedCirculantTournament_def`,
  `Papers.arxiv_2607_24738.inducedCirculantTournament_adj`,
  `Papers.arxiv_2607_24738.instDecidableRelInducedCirculantTournamentAdj`,
  `Papers.arxiv_2607_24738.isTournament_inducedCirculantTournament`,
  `Papers.arxiv_2607_24738.minSemidegree_inducedCirculantTournament`: the `k`-vertex tournament
  on `Fin k` attaining minimum semidegree `(k - 1) / 2` for `1 ≤ k`.

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 1, Proposition 1.4 (`lines 158–170`): `circulantTournament`,
    `isTournament_circulantTournament`, `minSemidegree_circulantTournament`,
    `pseudoSemidegree_circulantTournament`, `not_containsAntipath_four_circulantTournament_two`,
    `not_containsAnticycle_four_circulantTournament_two`, `inducedCirculantTournament`,
    `isTournament_inducedCirculantTournament`, `minSemidegree_inducedCirculantTournament`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Circulant Tournaments and Restricted Subtournaments -/

section CirculantTournament

/-- The `t`-regular circulant tournament on `ZMod (2 * t + 1)` with an arc `u → v` whenever
`1 ≤ (v - u).val ≤ t`. -/
def circulantTournament (t : ℕ) : Digraph (ZMod (2 * t + 1)) where
  Adj u v := 1 ≤ (v - u).val ∧ (v - u).val ≤ t

/-- Definitional unfolding of `circulantTournament`. -/
lemma circulantTournament_def (t : ℕ) :
    circulantTournament t =
      ⟨fun u v : ZMod (2 * t + 1) ↦ 1 ≤ (v - u).val ∧ (v - u).val ≤ t⟩ :=
  (rfl)

/-- Adjacency characterization for `circulantTournament`. -/
@[simp, grind =] theorem circulantTournament_adj (t : ℕ) (u v : ZMod (2 * t + 1)) :
    (circulantTournament t).Adj u v ↔ 1 ≤ (v - u).val ∧ (v - u).val ≤ t := by
  rw [circulantTournament_def]

/-- Decidable adjacency instance for `circulantTournament`. -/
instance instDecidableRelCirculantTournamentAdj (t : ℕ) :
    DecidableRel (circulantTournament t).Adj :=
  fun u v ↦ decidable_of_iff' _ (circulantTournament_adj t u v)

private lemma zmod_neg_val_of_ne_zero {n : ℕ} [NeZero n] {d : ZMod n} (hd : d ≠ 0) :
    (-d).val = n - d.val := by
  have hsum : (d + -d).val = 0 := by simp
  have hdn : d.val < n := ZMod.val_lt d
  have hn : (-d).val < n := ZMod.val_lt (-d)
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd (by
    rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero])
  have hn_pos : 0 < (-d).val := Nat.pos_of_ne_zero fun h0 ↦ hd (neg_eq_zero.mp (by
    rw [← ZMod.natCast_zmod_val (-d), h0, Nat.cast_zero]))
  rw [ZMod.val_add] at hsum
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum
  rcases q with _ | _ | q
  · omega
  · omega
  · rw [Nat.mul_add, Nat.mul_add] at hq
    omega

/-- For every `t : ℕ`, `circulantTournament t` is a tournament on `ZMod (2 * t + 1)`. -/
theorem isTournament_circulantTournament (t : ℕ) : (circulantTournament t).IsTournament := by
  have : NeZero (2 * t + 1) := ⟨Nat.succ_ne_zero _⟩
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun u h ↦ by simp only [circulantTournament_adj, sub_self, ZMod.val_zero] at h; omega,
    fun u v hne ↦ ?_⟩
  have hd : v - u ≠ 0 := sub_ne_zero.mpr hne.symm
  have hpos : 0 < (v - u).val := Nat.pos_of_ne_zero fun h0 ↦ hd (by
    rw [← ZMod.natCast_zmod_val (v - u), h0, Nat.cast_zero])
  have hlt : (v - u).val < 2 * t + 1 := ZMod.val_lt _
  have hneg : (u - v).val = 2 * t + 1 - (v - u).val := by
    rw [show u - v = -(v - u) by ring, zmod_neg_val_of_ne_zero hd]
  simp only [circulantTournament_adj, hneg]
  omega

/-- Every vertex of `circulantTournament t` has outdegree `t`. -/
theorem outDegree_circulantTournament (t : ℕ) (u : ZMod (2 * t + 1)) :
    (circulantTournament t).outDegree u = t := by
  have : NeZero (2 * t + 1) := ⟨Nat.succ_ne_zero _⟩
  rw [outDegree_eq_card_filter]
  conv_rhs => rw [← Fintype.card_fin t]
  refine (Finset.card_bij
    (fun (i : Fin t) _ ↦ u + ((i.val + 1 : ℕ) : ZMod (2 * t + 1)))
    (fun i _ ↦ ?_)
    (fun i _ j _ hij ↦ ?_)
    (fun w hw ↦ ?_)).symm
  · have hi : i.val + 1 < 2 * t + 1 := by omega
    simp only [mem_filter, mem_univ, true_and, circulantTournament_adj, add_sub_cancel_left,
      ZMod.val_natCast_of_lt hi]
    omega
  · have hi : i.val + 1 < 2 * t + 1 := by omega
    have hj : j.val + 1 < 2 * t + 1 := by omega
    have hval := congrArg ZMod.val (add_left_cancel hij)
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext (by omega)
  · simp only [mem_filter, mem_univ, true_and, circulantTournament_adj] at hw
    refine ⟨⟨(w - u).val - 1, by omega⟩, mem_univ _, ?_⟩
    simp only [show (w - u).val - 1 + 1 = (w - u).val by omega, ZMod.natCast_zmod_val]
    ring

/-- Every vertex of `circulantTournament t` has indegree `t`. -/
theorem inDegree_circulantTournament (t : ℕ) (u : ZMod (2 * t + 1)) :
    (circulantTournament t).inDegree u = t := by
  have hsum := (isTournament_circulantTournament t).outDegree_add_inDegree u
  rw [outDegree_circulantTournament, ZMod.card, Nat.add_sub_cancel] at hsum
  omega

/-- `circulantTournament t` has minimum semidegree `t`. -/
theorem minSemidegree_circulantTournament (t : ℕ) :
    (circulantTournament t).minSemidegree = t := by
  apply le_antisymm
  · exact ((circulantTournament t).minSemidegree_le_outDegree 0).trans_eq
      (outDegree_circulantTournament t 0)
  · rw [le_minSemidegree_iff]
    intro v
    exact ⟨(outDegree_circulantTournament t v).ge, (inDegree_circulantTournament t v).ge⟩

/-- `circulantTournament t` has minimum pseudo-semidegree `t`. -/
theorem pseudoSemidegree_circulantTournament (t : ℕ) :
    (circulantTournament t).minPseudoSemidegree = t := by
  cases t with
  | zero =>
    have hbot : circulantTournament 0 = ⊥ := by
      ext u v
      simp only [circulantTournament_adj, bot_adj, iff_false, not_and]
      have hlt : (v - u).val < 2 * 0 + 1 := ZMod.val_lt _
      omega
    rw [hbot, minPseudoSemidegree_bot]
  | succ m =>
    have : NeZero (2 * (m + 1) + 1) := ⟨Nat.succ_ne_zero _⟩
    have h01 : (circulantTournament (m + 1)).Adj 0 1 := by
      have hlt : 1 < 2 * (m + 1) + 1 := by omega
      simp only [circulantTournament_adj, sub_zero, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt hlt]
      omega
    refine le_antisymm ?_
      ((minSemidegree_circulantTournament (m + 1)).symm.le.trans
        (circulantTournament (m + 1)).minSemidegree_le_minPseudoSemidegree)
    exact (le_outDegree_of_le_minPseudoSemidegree_of_adj le_rfl h01).trans_eq
      (outDegree_circulantTournament (m + 1) 0)

private lemma outDegree_lt_three_contradiction {V : Type*} [Fintype V] {T : Digraph V}
    (hout : ∀ v : V, T.outDegree v = 2) {a x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : T.Adj a x) (hay : T.Adj a y) (haz : T.Adj a z) : False := by
  have hsub : ({x, y, z} : Set V) ⊆ T.outNeighborSet a := by
    rintro w (rfl | rfl | rfl) <;> assumption
  have hcard : ({x, y, z} : Set V).ncard ≤ (T.outNeighborSet a).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]),
    Set.ncard_insert_of_notMem (by simp [hyz]), Set.ncard_singleton,
    ← outDegree_def, hout a] at hcard
  omega

private lemma not_containsCopy_antipath_four_true {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (hout : ∀ v : V, T.outDegree v = 2) :
    ¬ (antipath true 4).ContainsCopy T := by
  rintro ⟨f⟩
  have hout2_le : ∀ w : V, T.Adj (f 2) w → w = f 1 ∨ w = f 3 := by
    intro w h2w
    by_contra hneither
    push Not at hneither
    exact outDegree_lt_three_contradiction hout (x := f 1) (y := f 3) (z := w)
      (f.injective.ne (by decide)) hneither.1.symm hneither.2.symm
      (f.map_adj (u := 2) (v := 1) (by decide)) (f.map_adj (u := 2) (v := 3) (by decide)) h2w
  have h02 : T.Adj (f 0) (f 2) := (hT.adj_iff_not_adj (f.injective.ne (by decide))).mpr
    fun h20 ↦ (hout2_le (f 0) h20).elim
      (fun heq ↦ Fin.zero_ne_one (f.injective heq))
      (fun heq ↦ absurd (f.injective heq) (by decide))
  have h42 : T.Adj (f 4) (f 2) := (hT.adj_iff_not_adj (f.injective.ne (by decide))).mpr
    fun h24 ↦ (hout2_le (f 4) h24).elim
      (fun heq ↦ absurd (f.injective heq) (by decide))
      (fun heq ↦ absurd (f.injective heq) (by decide))
  rcases hT.adj_or_adj (f.injective.ne (by decide : (0 : Fin 5) ≠ 4)) with h04 | h40
  · exact outDegree_lt_three_contradiction hout (x := f 1) (y := f 2) (z := f 4)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.map_adj (u := 0) (v := 1) (by decide)) h02 h04
  · exact outDegree_lt_three_contradiction hout (x := f 3) (y := f 2) (z := f 0)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.map_adj (u := 4) (v := 3) (by decide)) h42 h40

/-- `circulantTournament 2` on `ZMod 5` contains no `4`-antipath. -/
theorem not_containsAntipath_four_circulantTournament_two :
    ¬ (circulantTournament 2).ContainsAntipath 4 := by
  rintro ⟨b, ⟨f⟩⟩
  cases b
  · have f' : (antipath true 4).Copy (circulantTournament 2).reverse :=
      antipath_reverse false 4 ▸ f.reverse
    exact not_containsCopy_antipath_four_true
      (isTournament_reverse_iff.mpr (isTournament_circulantTournament 2))
      (fun v ↦ (outDegree_reverse _ v).trans (inDegree_circulantTournament 2 v)) ⟨f'⟩
  · exact not_containsCopy_antipath_four_true (isTournament_circulantTournament 2)
      (outDegree_circulantTournament 2) ⟨f⟩

/-- `circulantTournament 2` on `ZMod 5` contains no `4`-anticycle. -/
theorem not_containsAnticycle_four_circulantTournament_two :
    ¬ (circulantTournament 2).ContainsAnticycle 4 := by
  rintro ⟨_, _, ⟨f⟩⟩
  have hT := isTournament_circulantTournament 2
  have hout := outDegree_circulantTournament 2
  rcases hT.adj_or_adj (f.injective.ne (by decide : (0 : ZMod 4) ≠ 2)) with h02 | h20
  · exact outDegree_lt_three_contradiction hout (x := f 1) (y := f 3) (z := f 2)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.map_adj (u := 0) (v := 1) (by decide)) (f.map_adj (u := 0) (v := 3) (by decide)) h02
  · exact outDegree_lt_three_contradiction hout (x := f 1) (y := f 3) (z := f 0)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.map_adj (u := 2) (v := 1) (by decide)) (f.map_adj (u := 2) (v := 3) (by decide)) h20

/-- The `k`-vertex tournament obtained by restricting `circulantTournament (k / 2)` along
`i ↦ (i.val : ZMod (2 * (k / 2) + 1))`. -/
def inducedCirculantTournament (k : ℕ) : Digraph (Fin k) where
  Adj i j :=
    (circulantTournament (k / 2)).Adj (i.val : ZMod (2 * (k / 2) + 1))
      (j.val : ZMod (2 * (k / 2) + 1))

/-- Definitional unfolding of `inducedCirculantTournament`. -/
lemma inducedCirculantTournament_def (k : ℕ) :
    inducedCirculantTournament k =
      ⟨fun i j : Fin k ↦ (circulantTournament (k / 2)).Adj
        (i.val : ZMod (2 * (k / 2) + 1)) (j.val : ZMod (2 * (k / 2) + 1))⟩ :=
  (rfl)

/-- Adjacency characterization for `inducedCirculantTournament`. -/
@[simp, grind =] theorem inducedCirculantTournament_adj (k : ℕ) (i j : Fin k) :
    (inducedCirculantTournament k).Adj i j ↔
      (circulantTournament (k / 2)).Adj (i.val : ZMod (2 * (k / 2) + 1))
        (j.val : ZMod (2 * (k / 2) + 1)) := by
  rw [inducedCirculantTournament_def]

/-- Decidable adjacency instance for `inducedCirculantTournament`. -/
instance instDecidableRelInducedCirculantTournamentAdj (k : ℕ) :
    DecidableRel (inducedCirculantTournament k).Adj :=
  fun i j ↦ decidable_of_iff' _ (inducedCirculantTournament_adj k i j)

private lemma finToZMod_injective (k : ℕ) :
    Injective (fun i : Fin k ↦ (i.val : ZMod (2 * (k / 2) + 1))) := by
  intro i j hij
  have : NeZero (2 * (k / 2) + 1) := ⟨Nat.succ_ne_zero _⟩
  have hi : i.val < 2 * (k / 2) + 1 := by have := i.isLt; omega
  have hj : j.val < 2 * (k / 2) + 1 := by have := j.isLt; omega
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
  exact Fin.ext hval

/-- `inducedCirculantTournament k` is a tournament on `Fin k`. -/
theorem isTournament_inducedCirculantTournament (k : ℕ) :
    (inducedCirculantTournament k).IsTournament := by
  have hT := isTournament_circulantTournament (k / 2)
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun i h ↦ hT.isLoopless.not_adj_self _ (by rwa [inducedCirculantTournament_adj] at h),
    fun i j hne ↦ ?_⟩
  simp only [inducedCirculantTournament_adj]
  exact hT.adj_iff_not_adj ((finToZMod_injective k).ne hne)

private noncomputable def inducedCirculantIsoOfOdd {k : ℕ} (hodd : k = 2 * (k / 2) + 1) :
    (inducedCirculantTournament k).Iso (circulantTournament (k / 2)) :=
  let emb : Fin k → ZMod (2 * (k / 2) + 1) := fun j ↦ (j.val : ZMod (2 * (k / 2) + 1))
  have hbij : Bijective emb :=
    (Fintype.bijective_iff_injective_and_card emb).mpr
      ⟨finToZMod_injective k, by rw [Fintype.card_fin, ZMod.card]; exact hodd⟩
  { toEquiv := Equiv.ofBijective emb hbij
    map_rel_iff' := fun {_ _} ↦ by simp [Equiv.ofBijective_apply, emb] }

private lemma outDegree_inducedCirculantTournament_ge {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (k - 1) / 2 ≤ (inducedCirculantTournament k).outDegree i := by
  have : NeZero (2 * (k / 2) + 1) := ⟨Nat.succ_ne_zero _⟩
  let emb : Fin k → ZMod (2 * (k / 2) + 1) := fun j ↦ (j.val : ZMod (2 * (k / 2) + 1))
  by_cases hodd : k = 2 * (k / 2) + 1
  · have hout := (inducedCirculantIsoOfOdd hodd).outDegree_eq i
    rw [outDegree_circulantTournament] at hout
    omega
  · have hk_even : k = 2 * (k / 2) := by omega
    let x := emb i
    let z0 : ZMod (2 * (k / 2) + 1) := k
    have hsub : (univ.filter fun z : ZMod (2 * (k / 2) + 1) ↦
          (circulantTournament (k / 2)).Adj x z) ⊆
        insert z0 ((univ.filter fun j : Fin k ↦
          (inducedCirculantTournament k).Adj i j).image emb) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      by_cases hzk : z.val < k
      · refine mem_insert_of_mem (mem_image.mpr ⟨⟨z.val, hzk⟩, ?_, ?_⟩)
        · simp only [mem_filter, mem_univ, true_and, inducedCirculantTournament_adj]
          simpa [emb, x, ZMod.natCast_zmod_val] using hz
        · simp [emb]
      · have hle : z.val < 2 * (k / 2) + 1 := ZMod.val_lt z
        have hzk_eq : z.val = k := by omega
        have hzeq : z = z0 := by rw [← ZMod.natCast_zmod_val z, hzk_eq]
        exact mem_insert.mpr (.inl hzeq)
    have hcard := Finset.card_le_card hsub
    rw [← outDegree_eq_card_filter, outDegree_circulantTournament] at hcard
    have hcard_ins : #(insert z0 ((univ.filter fun j : Fin k ↦
        (inducedCirculantTournament k).Adj i j).image emb)) ≤
        (inducedCirculantTournament k).outDegree i + 1 := by
      calc _ ≤ #((univ.filter fun j : Fin k ↦ (inducedCirculantTournament k).Adj i j).image
            emb) + 1 := Finset.card_insert_le _ _
        _ = (inducedCirculantTournament k).outDegree i + 1 := by
          rw [Finset.card_image_of_injective _ (finToZMod_injective k),
            ← outDegree_eq_card_filter]
    omega

private lemma inDegree_inducedCirculantTournament_ge {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (k - 1) / 2 ≤ (inducedCirculantTournament k).inDegree i := by
  have htot := (isTournament_inducedCirculantTournament k).outDegree_add_inDegree i
  rw [Fintype.card_fin] at htot
  have hout := outDegree_inducedCirculantTournament_ge hk i
  let emb : Fin k → ZMod (2 * (k / 2) + 1) := fun j ↦ (j.val : ZMod (2 * (k / 2) + 1))
  by_cases hodd : k = 2 * (k / 2) + 1
  · have hin := (inducedCirculantIsoOfOdd hodd).inDegree_eq i
    rw [inDegree_circulantTournament] at hin
    omega
  · have hk_even : k = 2 * (k / 2) := by omega
    have hlt : (inducedCirculantTournament k).outDegree i ≤ k / 2 := by
      rw [outDegree_eq_card_filter]
      calc #(univ.filter fun j : Fin k ↦ (inducedCirculantTournament k).Adj i j)
          = #((univ.filter fun j : Fin k ↦ (inducedCirculantTournament k).Adj i j).image emb) :=
            (Finset.card_image_of_injective _ (finToZMod_injective k)).symm
        _ ≤ #(univ.filter fun z : ZMod (2 * (k / 2) + 1) ↦
              (circulantTournament (k / 2)).Adj (emb i) z) := by
            refine Finset.card_le_card fun z hz ↦ ?_
            rcases mem_image.mp hz with ⟨j, hj, rfl⟩
            simp only [mem_filter, mem_univ, true_and, inducedCirculantTournament_adj] at hj ⊢
            exact hj
        _ = k / 2 := by rw [← outDegree_eq_card_filter, outDegree_circulantTournament]
    omega

/-- `inducedCirculantTournament k` has minimum semidegree `(k - 1) / 2` for `1 ≤ k`. -/
theorem minSemidegree_inducedCirculantTournament {k : ℕ} (hk : 1 ≤ k) :
    (inducedCirculantTournament k).minSemidegree = (k - 1) / 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hge : (k - 1) / 2 ≤ (inducedCirculantTournament k).minSemidegree := by
    rw [le_minSemidegree_iff]
    exact fun i ↦ ⟨outDegree_inducedCirculantTournament_ge hk i,
      inDegree_inducedCirculantTournament_ge hk i⟩
  refine le_antisymm ?_ hge
  have hsum_out : ∑ i : Fin k, (inducedCirculantTournament k).outDegree i = k * (k - 1) / 2 := by
    have harc := (isTournament_inducedCirculantTournament k).arcCount_eq_choose_two
    rw [Fintype.card_fin, Nat.choose_two_right] at harc
    rwa [sum_outDegree_eq_arcCount]
  by_contra hlt
  push Not at hlt
  have hmin : (k - 1) / 2 + 1 ≤ (inducedCirculantTournament k).minSemidegree := hlt
  have hsum_ge : k * ((k - 1) / 2 + 1) ≤ k * (k - 1) / 2 := by
    calc k * ((k - 1) / 2 + 1)
        = ∑ _i : Fin k, ((k - 1) / 2 + 1) := by simp
      _ ≤ ∑ i : Fin k, (inducedCirculantTournament k).outDegree i :=
          Finset.sum_le_sum fun i _ ↦
            hmin.trans ((inducedCirculantTournament k).minSemidegree_le_outDegree i)
      _ = k * (k - 1) / 2 := hsum_out
  have h2_le : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le _ 2
  have h2_lt : k * (k - 1) < k * (2 * ((k - 1) / 2 + 1)) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hk
  have h2_eq : k * (2 * ((k - 1) / 2 + 1)) = 2 * (k * ((k - 1) / 2 + 1)) := by ring
  omega

end CirculantTournament

end Papers.arxiv_2607_24738
