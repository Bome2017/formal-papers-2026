module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.Defs

/-!
# The 5-Layer `8L`-Vertex Planar Ring Graph `ring5Graph L`

Defines the `8 * L`-vertex `5`-layer planar ring `ring5Graph hL` (`3 ≤ L`), its explicit
clockwise neighbor lists `ring5Nbs`, its dart rotation permutation `ring5RotPerm`, and the
`L`-vertex outer facial cycle starting at `ring5OuterDart`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Cyclic Arithmetic on `Fin` -/

section FinCyclic

/-- Cyclic successor on `Fin n` (for `0 < n`). -/
@[expose]
def finNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- Value projection of `finNext`. -/
@[simp]
theorem finNext_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finNext hn i).1 = (i.1 + 1) % n :=
  rfl

/-- Cyclic predecessor on `Fin n` (for `0 < n`). -/
@[expose]
def finPrev {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩

/-- Value projection of `finPrev`. -/
@[simp]
theorem finPrev_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finPrev hn i).1 = (i.1 + n - 1) % n :=
  rfl

lemma finPrev_finNext {n : ℕ} (hn : 0 < n) (i : Fin n) :
    finPrev hn (finNext hn i) = i := by
  apply Fin.ext; dsimp only [finPrev, finNext]
  by_cases h : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + n - 1 = i.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  · have hi : i.1 + 1 = n := by omega
    rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

lemma finNext_finPrev {n : ℕ} (hn : 0 < n) (i : Fin n) :
    finNext hn (finPrev hn i) = i := by
  apply Fin.ext; dsimp only [finPrev, finNext]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : i.1 + n - 1 + 1 = i.1 + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

lemma finNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    finNext (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [finNext] at hv
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv; omega

lemma finNext_ne_finPrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finNext (by omega) i ≠ finPrev (by omega) i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [finNext, finPrev] at hv
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · by_cases hlast : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlast,
        show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · rw [show i.1 + 1 = n by omega, Nat.mod_self,
        show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv
      omega

lemma finNext_injective {n : ℕ} (hn : 0 < n) : Function.Injective (finNext hn) :=
  Function.LeftInverse.injective (finPrev_finNext hn)

lemma finPrev_injective {n : ℕ} (hn : 0 < n) : Function.Injective (finPrev hn) :=
  Function.LeftInverse.injective (finNext_finPrev hn)

lemma finNext_eq_iff_eq_finPrev {n : ℕ} (hn : 0 < n) {i j : Fin n} :
    finNext hn i = j ↔ i = finPrev hn j :=
  ⟨fun h ↦ by rw [← h, finPrev_finNext], fun h ↦ by rw [h, finNext_finPrev]⟩

/-- Even embedding `i ↦ 2i` from `Fin L` into `Fin (2 * L)`. -/
@[expose]
def even2 {L : ℕ} (i : Fin L) : Fin (2 * L) :=
  ⟨2 * i.1, by omega⟩

/-- Value projection of `even2`. -/
theorem even2_val {L : ℕ} (i : Fin L) : (even2 i).1 = 2 * i.1 :=
  rfl

/-- Odd embedding `i ↦ 2i + 1` from `Fin L` into `Fin (2 * L)`. -/
@[expose]
def odd2 {L : ℕ} (i : Fin L) : Fin (2 * L) :=
  ⟨2 * i.1 + 1, by omega⟩

/-- Value projection of `odd2`. -/
theorem odd2_val {L : ℕ} (i : Fin L) : (odd2 i).1 = 2 * i.1 + 1 :=
  rfl

/-- Preceding odd index `2i - 1 mod 2L` in `Fin (2 * L)`. -/
@[expose]
def predOdd2 {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin (2 * L) :=
  finPrev (by omega) (even2 i)

/-- Relation between `predOdd2` and `finPrev` of `even2`. -/
theorem predOdd2_eq_finPrev_even2 {L : ℕ} (hL : 0 < L) (i : Fin L) :
    predOdd2 hL i = finPrev (by omega) (even2 i) :=
  rfl

lemma finNext_even2 {L : ℕ} (hL : 0 < L) (i : Fin L) :
    finNext (by omega) (even2 i) = odd2 i := by
  apply Fin.ext; dsimp only [finNext, even2, odd2]
  exact Nat.mod_eq_of_lt (by omega)

lemma finNext_odd2 {L : ℕ} (hL : 0 < L) (i : Fin L) :
    finNext (by omega) (odd2 i) = even2 (finNext hL i) := by
  apply Fin.ext; dsimp only [finNext, even2, odd2]
  by_cases h : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; omega
  · have hi : i.1 + 1 = L := by omega
    rw [hi, Nat.mod_self, show 2 * i.1 + 1 + 1 = 2 * L by omega, Nat.mod_self]

lemma finPrev_odd2 {L : ℕ} (hL : 0 < L) (i : Fin L) :
    finPrev (by omega) (odd2 i) = even2 i := by
  rw [← finNext_even2 hL i, finPrev_finNext]

lemma predOdd2_eq_odd2_finPrev {L : ℕ} (hL : 0 < L) (i : Fin L) :
    predOdd2 hL i = odd2 (finPrev hL i) := by
  apply finNext_injective (by omega : 0 < 2 * L)
  rw [predOdd2, finNext_finPrev, finNext_odd2 hL, finNext_finPrev]

lemma finNext_predOdd2 {L : ℕ} (hL : 0 < L) (i : Fin L) :
    finNext (by omega) (predOdd2 hL i) = even2 i :=
  finNext_finPrev (by omega) (even2 i)

lemma even2_injective {L : ℕ} : Function.Injective (@even2 L) := fun _ _ h ↦ by
  apply Fin.ext; have hv := congrArg Fin.val h; dsimp [even2] at hv; omega

lemma odd2_injective {L : ℕ} : Function.Injective (@odd2 L) := fun _ _ h ↦ by
  apply Fin.ext; have hv := congrArg Fin.val h; dsimp [odd2] at hv; omega

lemma even2_ne_odd2 {L : ℕ} (i j : Fin L) : even2 i ≠ odd2 j := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [even2, odd2] at hv; omega

/-- Helper for decomposing `j : Fin (2 * L)` into `even2 i` or `odd2 i`. -/
lemma fin_two_mul_cases {L : ℕ} (j : Fin (2 * L)) :
    (∃ i : Fin L, j = even2 i) ∨ (∃ i : Fin L, j = odd2 i) := by
  rcases Nat.even_or_odd' j.1 with ⟨k, hk | hk⟩
  · left; exact ⟨⟨k, by omega⟩, Fin.ext (by dsimp [even2]; omega)⟩
  · right; exact ⟨⟨k, by omega⟩, Fin.ext (by dsimp [odd2]; omega)⟩

end FinCyclic

/-! ### 2. The 5-Layer `8L`-Vertex Ring Graph `ring5Graph L` -/

section Ring5Def

/-- Vertex type of the 5-layer planar ring `ring5Graph L`, having `8 * L` vertices arranged in
five concentric cycles `l0` (`L`), `l1` (`2L`), `l2` (`2L`), `l3` (`2L`), and `l4` (`L`). -/
inductive Ring5V (L : ℕ) where
  | l0 (i : Fin L)
  | l1 (j : Fin (2 * L))
  | l2 (j : Fin (2 * L))
  | l3 (j : Fin (2 * L))
  | l4 (i : Fin L)
  deriving DecidableEq

/-- Explicit equivalence `Ring5V L ≃ Fin L ⊕ Fin (2*L) ⊕ Fin (2*L) ⊕ Fin (2*L) ⊕ Fin L`. -/
@[expose]
def ring5VEquiv (L : ℕ) :
    Ring5V L ≃ Fin L ⊕ Fin (2 * L) ⊕ Fin (2 * L) ⊕ Fin (2 * L) ⊕ Fin L where
  toFun
    | .l0 i => .inl i
    | .l1 j => .inr (.inl j)
    | .l2 j => .inr (.inr (.inl j))
    | .l3 j => .inr (.inr (.inr (.inl j)))
    | .l4 i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl i => .l0 i
    | .inr (.inl j) => .l1 j
    | .inr (.inr (.inl j)) => .l2 j
    | .inr (.inr (.inr (.inl j))) => .l3 j
    | .inr (.inr (.inr (.inr i))) => .l4 i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ <;> rfl

/-- Layer-0 branch of `(ring5VEquiv L).symm`. -/
@[simp]
theorem ring5VEquiv_symm_inl (L : ℕ) (i : Fin L) :
    (ring5VEquiv L).symm (.inl i) = .l0 i := rfl

/-- Layer-1 branch of `(ring5VEquiv L).symm`. -/
@[simp]
theorem ring5VEquiv_symm_inr_inl (L : ℕ) (j : Fin (2 * L)) :
    (ring5VEquiv L).symm (.inr (.inl j)) = .l1 j := rfl

/-- Layer-2 branch of `(ring5VEquiv L).symm`. -/
@[simp]
theorem ring5VEquiv_symm_inr_inr_inl (L : ℕ) (j : Fin (2 * L)) :
    (ring5VEquiv L).symm (.inr (.inr (.inl j))) = .l2 j := rfl

/-- Layer-3 branch of `(ring5VEquiv L).symm`. -/
@[simp]
theorem ring5VEquiv_symm_inr_inr_inr_inl (L : ℕ) (j : Fin (2 * L)) :
    (ring5VEquiv L).symm (.inr (.inr (.inr (.inl j)))) = .l3 j := rfl

/-- Layer-4 branch of `(ring5VEquiv L).symm`. -/
@[simp]
theorem ring5VEquiv_symm_inr_inr_inr_inr (L : ℕ) (i : Fin L) :
    (ring5VEquiv L).symm (.inr (.inr (.inr (.inr i)))) = .l4 i := rfl

instance instFintypeRing5V (L : ℕ) : Fintype (Ring5V L) :=
  Fintype.ofEquiv _ (ring5VEquiv L).symm

theorem card_ring5V (L : ℕ) : Fintype.card (Ring5V L) = 8 * L := by
  rw [Fintype.card_congr (ring5VEquiv L)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Layer index (`0..4`) of a vertex in `Ring5V L`. -/
@[expose]
def Ring5V.layer {L : ℕ} : Ring5V L → Fin 5
  | .l0 _ => 0
  | .l1 _ => 1
  | .l2 _ => 2
  | .l3 _ => 3
  | .l4 _ => 4

/-- Layer of `Ring5V.l0`. -/
@[simp] theorem Ring5V.layer_l0 {L : ℕ} (i : Fin L) : (Ring5V.l0 i).layer = 0 := rfl

/-- Layer of `Ring5V.l1`. -/
@[simp] theorem Ring5V.layer_l1 {L : ℕ} (j : Fin (2 * L)) : (Ring5V.l1 j).layer = 1 := rfl

/-- Layer of `Ring5V.l2`. -/
@[simp] theorem Ring5V.layer_l2 {L : ℕ} (j : Fin (2 * L)) : (Ring5V.l2 j).layer = 2 := rfl

/-- Layer of `Ring5V.l3`. -/
@[simp] theorem Ring5V.layer_l3 {L : ℕ} (j : Fin (2 * L)) : (Ring5V.l3 j).layer = 3 := rfl

/-- Layer of `Ring5V.l4`. -/
@[simp] theorem Ring5V.layer_l4 {L : ℕ} (i : Fin L) : (Ring5V.l4 i).layer = 4 := rfl

/-- Layer-reflection involution swapping `l0 ↔ l4` and `l1 ↔ l3` while fixing `l2`. -/
@[expose]
def Ring5V.flip {L : ℕ} : Ring5V L → Ring5V L
  | .l0 i => .l4 i
  | .l1 j => .l3 j
  | .l2 j => .l2 j
  | .l3 j => .l1 j
  | .l4 i => .l0 i

@[simp]
theorem Ring5V.flip_flip {L : ℕ} (v : Ring5V L) : v.flip.flip = v := by
  cases v <;> rfl

/-- Adjacency predicate for the 5-layer planar ring `ring5Graph L` (for `3 ≤ L`). -/
@[expose]
def ring5Adj {L : ℕ} (hL : 3 ≤ L) : Ring5V L → Ring5V L → Prop
  | .l0 i, .l0 i' => i' = finNext (by omega) i ∨ i' = finPrev (by omega) i
  | .l0 i, .l1 j => j = predOdd2 (by omega) i ∨ j = even2 i ∨ j = odd2 i
  | .l1 j, .l0 i => j = predOdd2 (by omega) i ∨ j = even2 i ∨ j = odd2 i
  | .l1 j, .l1 j' => j' = finNext (by omega) j ∨ j' = finPrev (by omega) j
  | .l1 j, .l2 k => k = j ∨ k = finNext (by omega) j
  | .l2 k, .l1 j => k = j ∨ k = finNext (by omega) j
  | .l2 k, .l2 k' => k' = finNext (by omega) k ∨ k' = finPrev (by omega) k
  | .l2 k, .l3 j => k = j ∨ k = finNext (by omega) j
  | .l3 j, .l2 k => k = j ∨ k = finNext (by omega) j
  | .l3 j, .l3 j' => j' = finNext (by omega) j ∨ j' = finPrev (by omega) j
  | .l3 j, .l4 i => j = predOdd2 (by omega) i ∨ j = even2 i ∨ j = odd2 i
  | .l4 i, .l3 j => j = predOdd2 (by omega) i ∨ j = even2 i ∨ j = odd2 i
  | .l4 i, .l4 i' => i' = finNext (by omega) i ∨ i' = finPrev (by omega) i
  | _, _ => False

instance instDecidableRelRing5Adj {L : ℕ} (hL : 3 ≤ L) : DecidableRel (ring5Adj hL) := by
  intro u v
  cases u <;> cases v <;> dsimp only [ring5Adj] <;> infer_instance

/-- The 5-layer `8 * L`-vertex planar ring simple graph (`3 ≤ L`). -/
@[expose]
def ring5Graph {L : ℕ} (hL : 3 ≤ L) : SimpleGraph (Ring5V L) where
  Adj := ring5Adj hL
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> dsimp only [ring5Adj] at h ⊢
    all_goals first
      | exact h
      | exact h.symm.imp (fun hx ↦ ((finNext_eq_iff_eq_finPrev _).mpr hx).symm)
          (fun hx ↦ (finNext_eq_iff_eq_finPrev _).mp hx.symm)⟩
  loopless := ⟨fun u h ↦ by
    cases u <;> dsimp only [ring5Adj] at h
    all_goals rcases h with h | h
    · exact finNext_ne_self (by omega) _ h.symm
    · exact finNext_ne_self (by omega) _ ((finNext_eq_iff_eq_finPrev _).mpr h)
    · exact finNext_ne_self (by omega) _ h.symm
    · exact finNext_ne_self (by omega) _ ((finNext_eq_iff_eq_finPrev _).mpr h)
    · exact finNext_ne_self (by omega) _ h.symm
    · exact finNext_ne_self (by omega) _ ((finNext_eq_iff_eq_finPrev _).mpr h)
    · exact finNext_ne_self (by omega) _ h.symm
    · exact finNext_ne_self (by omega) _ ((finNext_eq_iff_eq_finPrev _).mpr h)
    · exact finNext_ne_self (by omega) _ h.symm
    · exact finNext_ne_self (by omega) _ ((finNext_eq_iff_eq_finPrev _).mpr h)⟩

instance instDecidableRelRing5Graph {L : ℕ} (hL : 3 ≤ L) : DecidableRel (ring5Graph hL).Adj :=
  instDecidableRelRing5Adj hL

/-- Layer-reflection `Ring5V.flip` is a graph automorphism of `ring5Graph hL`. -/
@[expose]
def ring5FlipIso {L : ℕ} (hL : 3 ≤ L) : ring5Graph hL ≃g ring5Graph hL where
  toFun := Ring5V.flip
  invFun := Ring5V.flip
  left_inv := Ring5V.flip_flip
  right_inv := Ring5V.flip_flip
  map_rel_iff' := by
    intro u v
    cases u <;> cases v <;> rfl

/-- Action of `ring5FlipIso` on vertices. -/
@[simp]
theorem ring5FlipIso_apply {L : ℕ} (hL : 3 ≤ L) (v : Ring5V L) :
    ring5FlipIso hL v = v.flip :=
  rfl

/-- Adjacent vertices in `ring5Graph hL` lie in layers differing by at most `1`. -/
theorem ring5Graph_adj_layer_diff {L : ℕ} {hL : 3 ≤ L} {u w : Ring5V L}
    (h : (ring5Graph hL).Adj u w) :
    u.layer.1 ≤ w.layer.1 + 1 ∧ w.layer.1 ≤ u.layer.1 + 1 := by
  cases u <;> cases w <;> simp [ring5Graph, ring5Adj] at h ⊢

/-- Layer-0 to layer-0 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l0_l0 {L : ℕ} {hL : 3 ≤ L} {i i' : Fin L} :
    (ring5Graph hL).Adj (.l0 i) (.l0 i') ↔
      i' = finNext (by omega) i ∨ i' = finPrev (by omega) i := Iff.rfl

/-- Layer-0 to layer-1 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l0_l1 {L : ℕ} {hL : 3 ≤ L} {i : Fin L} {j : Fin (2 * L)} :
    (ring5Graph hL).Adj (.l0 i) (.l1 j) ↔
      j = predOdd2 (by omega) i ∨ j = even2 i ∨ j = odd2 i := Iff.rfl

/-- Layer-1 to layer-0 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l1_l0 {L : ℕ} {hL : 3 ≤ L} {j : Fin (2 * L)} {i : Fin L} :
    (ring5Graph hL).Adj (.l1 j) (.l0 i) ↔
      j = predOdd2 (by omega) i ∨ j = even2 i ∨ j = odd2 i := Iff.rfl

/-- Layer-1 to layer-1 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l1_l1 {L : ℕ} {hL : 3 ≤ L} {j j' : Fin (2 * L)} :
    (ring5Graph hL).Adj (.l1 j) (.l1 j') ↔
      j' = finNext (by omega) j ∨ j' = finPrev (by omega) j := Iff.rfl

/-- Layer-1 to layer-2 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l1_l2 {L : ℕ} {hL : 3 ≤ L} {j k : Fin (2 * L)} :
    (ring5Graph hL).Adj (.l1 j) (.l2 k) ↔ k = j ∨ k = finNext (by omega) j := Iff.rfl

/-- Layer-2 to layer-1 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l2_l1 {L : ℕ} {hL : 3 ≤ L} {k j : Fin (2 * L)} :
    (ring5Graph hL).Adj (.l2 k) (.l1 j) ↔ k = j ∨ k = finNext (by omega) j := Iff.rfl

/-- Layer-2 to layer-2 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l2_l2 {L : ℕ} {hL : 3 ≤ L} {k k' : Fin (2 * L)} :
    (ring5Graph hL).Adj (.l2 k) (.l2 k') ↔
      k' = finNext (by omega) k ∨ k' = finPrev (by omega) k := Iff.rfl

/-- Layer-2 to layer-3 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l2_l3 {L : ℕ} {hL : 3 ≤ L} {k j : Fin (2 * L)} :
    (ring5Graph hL).Adj (.l2 k) (.l3 j) ↔ k = j ∨ k = finNext (by omega) j := Iff.rfl

/-- Layer-3 to layer-2 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l3_l2 {L : ℕ} {hL : 3 ≤ L} {j k : Fin (2 * L)} :
    (ring5Graph hL).Adj (.l3 j) (.l2 k) ↔ k = j ∨ k = finNext (by omega) j := Iff.rfl

/-- Layer-3 to layer-3 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l3_l3 {L : ℕ} {hL : 3 ≤ L} {j j' : Fin (2 * L)} :
    (ring5Graph hL).Adj (.l3 j) (.l3 j') ↔
      j' = finNext (by omega) j ∨ j' = finPrev (by omega) j := Iff.rfl

/-- Layer-3 to layer-4 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l3_l4 {L : ℕ} {hL : 3 ≤ L} {j : Fin (2 * L)} {i : Fin L} :
    (ring5Graph hL).Adj (.l3 j) (.l4 i) ↔
      j = predOdd2 (by omega) i ∨ j = even2 i ∨ j = odd2 i := Iff.rfl

/-- Layer-4 to layer-3 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l4_l3 {L : ℕ} {hL : 3 ≤ L} {i : Fin L} {j : Fin (2 * L)} :
    (ring5Graph hL).Adj (.l4 i) (.l3 j) ↔
      j = predOdd2 (by omega) i ∨ j = even2 i ∨ j = odd2 i := Iff.rfl

/-- Layer-4 to layer-4 adjacency in `ring5Graph`. -/
theorem ring5Graph_adj_l4_l4 {L : ℕ} {hL : 3 ≤ L} {i i' : Fin L} :
    (ring5Graph hL).Adj (.l4 i) (.l4 i') ↔
      i' = finNext (by omega) i ∨ i' = finPrev (by omega) i := Iff.rfl

end Ring5Def

/-! ### 3. Explicit Genus-0 Planar Rotation Scheme for `ring5Graph L` -/

section Ring5Planarity

/-- Explicit clockwise cyclic neighbor list at every vertex of `ring5Graph L`. -/
@[expose]
def ring5Nbs {L : ℕ} (hL : 3 ≤ L) : Ring5V L → List (Ring5V L)
  | .l0 i =>
      [.l0 (finPrev (by omega) i), .l0 (finNext (by omega) i),
       .l1 (odd2 i), .l1 (even2 i), .l1 (predOdd2 (by omega) i)]
  | .l1 j =>
      if h : j.1 % 2 = 0 then
        let i : Fin L := ⟨j.1 / 2, by omega⟩
        [.l0 i, .l1 (finNext (by omega) j), .l2 (finNext (by omega) j),
         .l2 j, .l1 (finPrev (by omega) j)]
      else
        let i : Fin L := ⟨j.1 / 2, by omega⟩
        [.l0 i, .l0 (finNext (by omega) i), .l1 (finNext (by omega) j),
         .l2 (finNext (by omega) j), .l2 j, .l1 (finPrev (by omega) j)]
  | .l2 k =>
      [.l1 (finPrev (by omega) k), .l1 k, .l2 (finNext (by omega) k),
       .l3 k, .l3 (finPrev (by omega) k), .l2 (finPrev (by omega) k)]
  | .l3 j =>
      if h : j.1 % 2 = 0 then
        let i : Fin L := ⟨j.1 / 2, by omega⟩
        [.l2 j, .l2 (finNext (by omega) j), .l3 (finNext (by omega) j),
         .l4 i, .l3 (finPrev (by omega) j)]
      else
        let i : Fin L := ⟨j.1 / 2, by omega⟩
        [.l2 j, .l2 (finNext (by omega) j), .l3 (finNext (by omega) j),
         .l4 (finNext (by omega) i), .l4 i, .l3 (finPrev (by omega) j)]
  | .l4 i =>
      [.l3 (predOdd2 (by omega) i), .l3 (even2 i), .l3 (odd2 i),
       .l4 (finNext (by omega) i), .l4 (finPrev (by omega) i)]

/-- Neighbor list at a layer-0 vertex. -/
theorem ring5Nbs_l0 {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    ring5Nbs hL (.l0 i) =
      [.l0 (finPrev (by omega) i), .l0 (finNext (by omega) i),
       .l1 (odd2 i), .l1 (even2 i), .l1 (predOdd2 (by omega) i)] := rfl

/-- Neighbor list at a layer-1 vertex. -/
theorem ring5Nbs_l1 {L : ℕ} (hL : 3 ≤ L) (j : Fin (2 * L)) :
    ring5Nbs hL (.l1 j) =
      if _ : j.1 % 2 = 0 then
        let i : Fin L := ⟨j.1 / 2, by omega⟩
        [.l0 i, .l1 (finNext (by omega) j), .l2 (finNext (by omega) j),
         .l2 j, .l1 (finPrev (by omega) j)]
      else
        let i : Fin L := ⟨j.1 / 2, by omega⟩
        [.l0 i, .l0 (finNext (by omega) i), .l1 (finNext (by omega) j),
         .l2 (finNext (by omega) j), .l2 j, .l1 (finPrev (by omega) j)] := rfl

/-- Neighbor list at a layer-2 vertex. -/
theorem ring5Nbs_l2 {L : ℕ} (hL : 3 ≤ L) (k : Fin (2 * L)) :
    ring5Nbs hL (.l2 k) =
      [.l1 (finPrev (by omega) k), .l1 k, .l2 (finNext (by omega) k),
       .l3 k, .l3 (finPrev (by omega) k), .l2 (finPrev (by omega) k)] := rfl

/-- Neighbor list at a layer-3 vertex. -/
theorem ring5Nbs_l3 {L : ℕ} (hL : 3 ≤ L) (j : Fin (2 * L)) :
    ring5Nbs hL (.l3 j) =
      if _ : j.1 % 2 = 0 then
        let i : Fin L := ⟨j.1 / 2, by omega⟩
        [.l2 j, .l2 (finNext (by omega) j), .l3 (finNext (by omega) j),
         .l4 i, .l3 (finPrev (by omega) j)]
      else
        let i : Fin L := ⟨j.1 / 2, by omega⟩
        [.l2 j, .l2 (finNext (by omega) j), .l3 (finNext (by omega) j),
         .l4 (finNext (by omega) i), .l4 i, .l3 (finPrev (by omega) j)] := rfl

/-- Neighbor list at a layer-4 vertex. -/
theorem ring5Nbs_l4 {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    ring5Nbs hL (.l4 i) =
      [.l3 (predOdd2 (by omega) i), .l3 (even2 i), .l3 (odd2 i),
       .l4 (finNext (by omega) i), .l4 (finPrev (by omega) i)] := rfl

/-- Auxiliary recursion helper for `listCycleNext`. -/
@[expose]
def listCycleNextGo {α : Type*} [DecidableEq α] (x first : α) : List α → α
  | [] => first
  | [b] => if b = x then first else x
  | b :: c :: ts => if b = x then c else listCycleNextGo x first (c :: ts)

/-- Successor of `x` in a cyclic list `l` (returning `l[0]` after the last element). -/
@[expose]
def listCycleNext {α : Type*} [DecidableEq α] (l : List α) (x : α) : α :=
  match l with
  | [] => x
  | a :: rest => listCycleNextGo x a (a :: rest)

/-- Evaluation of `listCycleNext` on a 5-element cyclic list. -/
theorem listCycleNext_five {α : Type*} [DecidableEq α] (a b c d e x : α) :
    listCycleNext [a, b, c, d, e] x =
      if a = x then b else if b = x then c else if c = x then d else
      if d = x then e else if e = x then a else x :=
  rfl

/-- Evaluation of `listCycleNext` on a 6-element cyclic list. -/
theorem listCycleNext_six {α : Type*} [DecidableEq α] (a b c d e f x : α) :
    listCycleNext [a, b, c, d, e, f] x =
      if a = x then b else if b = x then c else if c = x then d else
      if d = x then e else if e = x then f else if f = x then a else x :=
  rfl

/-- Predecessor of `x` in a cyclic list `l`. -/
@[expose]
def listCyclePrev {α : Type*} [DecidableEq α] (l : List α) (x : α) : α :=
  listCycleNext l.reverse x

private lemma listCycleNext_go_mem {α : Type*} [DecidableEq α] {first x : α} :
    ∀ {l : List α}, x ∈ l → listCycleNextGo x first l =
      if h : l.idxOf x + 1 < l.length then l[l.idxOf x + 1]'h else first
  | [], hx => by simp at hx
  | [b], hx => by
    have rfl' : b = x := (List.mem_singleton.mp hx).symm
    subst rfl'; simp [listCycleNextGo]
  | b :: c :: ts, hx => by
    unfold listCycleNextGo
    by_cases hbx : b = x
    · subst hbx; simp
    · simp only [hbx, ↓reduceIte]
      have hx' : x ∈ c :: ts := (List.mem_cons.mp hx).resolve_left (Ne.symm hbx)
      rw [listCycleNext_go_mem hx']
      have hidx : (b :: c :: ts).idxOf x = (c :: ts).idxOf x + 1 := by
        rw [List.idxOf_cons_ne _ hbx]
      simp only [hidx, List.length_cons]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · rfl

private lemma listCycleNext_getElem {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (hne : l ≠ []) {i : ℕ} (hi : i < l.length) :
    listCycleNext l (l[i]'hi) = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    dsimp only [listCycleNext]
    have hmem : (a :: rest)[i]'hi ∈ a :: rest := List.getElem_mem hi
    rw [listCycleNext_go_mem hmem]
    have hidx : (a :: rest).idxOf ((a :: rest)[i]'hi) = i := hnd.idxOf_getElem i hi
    simp only [hidx]
    split_ifs with hlt
    · have hmod : (i + 1) % (rest.length + 1) = i + 1 := Nat.mod_eq_of_lt hlt
      simp [hmod]
    · have hmod : (i + 1) % (rest.length + 1) = 0 := by
        have hlen : (a :: rest).length = rest.length + 1 := rfl
        have : i + 1 = rest.length + 1 := by omega
        rw [this, Nat.mod_self]
      simp [hmod]

/-- `listCycleNext l` preserves membership in a duplicate-free list `l`. -/
lemma listCycleNext_mem {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x : α} (hx : x ∈ l) : listCycleNext l x ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [listCycleNext_getElem hnd (List.ne_nil_of_length_pos (by omega)) hi]
  exact List.getElem_mem _

private lemma listCycleNext_not_mem {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∉ l) : listCycleNext l x = x := by
  cases l with
  | nil => rfl
  | cons a rest =>
    dsimp only [listCycleNext]
    have hgo : ∀ m : List α, m ≠ [] → x ∉ m → listCycleNextGo x a m = x := by
      intro m
      induction m with
      | nil => intro hne; exact (hne rfl).elim
      | cons b bs ih =>
        intro _ hm
        have hbx : b ≠ x := fun h ↦ hm (by simp [h])
        cases bs with
        | nil => simp [listCycleNextGo, hbx]
        | cons c ts =>
          have hrec : x ∉ c :: ts := fun h ↦ hm (List.mem_cons_of_mem _ h)
          simp [listCycleNextGo, hbx, ih (List.cons_ne_nil _ _) hrec]
    exact hgo (a :: rest) (List.cons_ne_nil _ _) hx

/-- Build a permutation `Equiv.Perm α` acting as a single cycle on a `Nodup` list `l`
(and fixing elements outside `l`). -/
@[expose]
def listCyclePerm {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) : Equiv.Perm α where
  toFun := listCycleNext l
  invFun := listCyclePrev l
  left_inv x := by
    by_cases hx : x ∈ l
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [listCycleNext_getElem hnd hne hi]
      dsimp only [listCyclePrev]
      have hrev_ne : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      have hrev_nd : l.reverse.Nodup := List.nodup_reverse.mpr hnd
      have hlen : l.reverse.length = l.length := List.length_reverse
      set j := (i + 1) % l.length
      have hj : j < l.length := Nat.mod_lt _ (by omega)
      have hrev_idx : l[j]'hj = l.reverse[l.length - 1 - j]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      rw [hrev_idx, listCycleNext_getElem hrev_nd hrev_ne (by omega), List.getElem_reverse]
      congr 1
      by_cases hlt : i + 1 < l.length
      · have hj_eq : j = i + 1 := Nat.mod_eq_of_lt hlt
        have h1 : (l.length - 1 - j + 1) % l.reverse.length = l.length - 1 - i := by
          rw [hlen, hj_eq, show l.length - 1 - (i + 1) + 1 = l.length - 1 - i by omega,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1]; omega
      · have hi_eq : i = l.length - 1 := by omega
        have hj_eq : j = 0 := by
          dsimp only [j]; rw [hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have h1 : (l.length - 1 - j + 1) % l.reverse.length = 0 := by
          rw [hlen, hj_eq, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [h1]; omega
    · rw [listCycleNext_not_mem hx, listCyclePrev,
        listCycleNext_not_mem (by simpa using hx)]
  right_inv x := by
    by_cases hx : x ∈ l
    · have hx' : x ∈ l.reverse := List.mem_reverse.mpr hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx'
      have hne : l ≠ [] := List.ne_nil_of_length_pos (by simp at hi; omega)
      have hrev_ne : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      have hrev_nd : l.reverse.Nodup := List.nodup_reverse.mpr hnd
      have hlen : l.reverse.length = l.length := List.length_reverse
      dsimp only [listCyclePrev]
      rw [listCycleNext_getElem hrev_nd hrev_ne hi, List.getElem_reverse]
      rw [listCycleNext_getElem hnd hne (by omega), List.getElem_reverse]
      congr 1
      by_cases hlt : i + 1 < l.length
      · have hm : (i + 1) % l.reverse.length = i + 1 := by rw [hlen]; exact Nat.mod_eq_of_lt hlt
        rw [hm, show l.length - 1 - (i + 1) + 1 = l.length - 1 - i by omega,
          Nat.mod_eq_of_lt (by omega)]
      · have hi_eq : i = l.length - 1 := by omega
        have hm : (i + 1) % l.reverse.length = 0 := by
          rw [hlen, hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [hm, Nat.sub_zero, show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
        omega
    · dsimp only [listCyclePrev]
      rw [listCycleNext_not_mem (l := l.reverse) (by simpa using hx), listCycleNext_not_mem hx]

private lemma listCyclePerm_pow_getElem {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (hne : l ≠ []) (i k : ℕ) (hi : i < l.length) :
    ((listCyclePerm l hnd) ^ k) (l[i]'hi) = l[(i + k) % l.length]'(Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change listCycleNext l _ = _
    rw [listCycleNext_getElem hnd hne (Nat.mod_lt _ (by omega))]
    congr 1
    rw [Nat.add_mod ((i + k) % l.length) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma listCyclePerm_sameCycle {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) : (listCyclePerm l hnd).SameCycle x y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  let k := (j + l.length - i) % l.length
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, listCyclePerm_pow_getElem hnd hne i k hi]
  congr 1
  dsimp only [k]
  rw [Nat.add_mod i ((j + l.length - i) % l.length), Nat.mod_mod, ← Nat.add_mod]
  have hadd : i + (j + l.length - i) = j + l.length := by omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma ring5Nbs_mem_iff {L : ℕ} (hL : 3 ≤ L) (u v : Ring5V L) :
    v ∈ ring5Nbs hL u ↔ (ring5Graph hL).Adj u v := by
  cases u with
  | l0 i =>
    cases v <;> simp only [ring5Nbs, ring5Graph, ring5Adj, List.mem_cons, List.not_mem_nil,
      or_false, Ring5V.l0.injEq, Ring5V.l1.injEq, reduceCtorEq, false_or, or_false]
    · tauto
    · tauto
  | l1 j =>
    dsimp only [ring5Nbs]
    split_ifs with hpar
    · have hj_eq : j = even2 ⟨j.1 / 2, by omega⟩ := Fin.ext (by dsimp [even2]; omega)
      cases v with
      | l0 i =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l0.injEq, reduceCtorEq,
          ring5Graph, ring5Adj]
        constructor
        · rintro rfl; right; left; exact hj_eq
        · rintro (h | h | h)
          · rw [predOdd2_eq_odd2_finPrev] at h
            exact (even2_ne_odd2 _ _ (hj_eq.symm.trans h)).elim
          · exact (even2_injective (hj_eq.symm.trans h)).symm
          · exact (even2_ne_odd2 _ _ (hj_eq.symm.trans h)).elim
      | l1 j' =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l1.injEq, reduceCtorEq,
          false_or, ring5Graph, ring5Adj]
      | l2 k =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l2.injEq, reduceCtorEq,
          false_or, ring5Graph, ring5Adj]
        tauto
      | l3 _ => simp [ring5Graph, ring5Adj]
      | l4 _ => simp [ring5Graph, ring5Adj]
    · have hj_eq : j = odd2 ⟨j.1 / 2, by omega⟩ := Fin.ext (by dsimp [odd2]; omega)
      cases v with
      | l0 i =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l0.injEq, reduceCtorEq,
          ring5Graph, ring5Adj]
        constructor
        · rintro (rfl | rfl)
          · right; right; exact hj_eq
          · left; rw [predOdd2_eq_odd2_finPrev, finPrev_finNext]; exact hj_eq
        · rintro (h | h | h)
          · right
            rw [predOdd2_eq_odd2_finPrev] at h
            have hi := odd2_injective (hj_eq.symm.trans h)
            exact ((finNext_eq_iff_eq_finPrev _).mpr hi).symm
          · exact (even2_ne_odd2 _ _ (h.symm.trans hj_eq)).elim
          · left; exact (odd2_injective (hj_eq.symm.trans h)).symm
      | l1 j' =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l1.injEq, reduceCtorEq,
          false_or, ring5Graph, ring5Adj]
      | l2 k =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l2.injEq, reduceCtorEq,
          false_or, ring5Graph, ring5Adj]
        tauto
      | l3 _ => simp [ring5Graph, ring5Adj]
      | l4 _ => simp [ring5Graph, ring5Adj]
  | l2 k =>
    cases v with
    | l0 _ => simp [ring5Nbs, ring5Graph, ring5Adj]
    | l1 j =>
      simp only [ring5Nbs, List.mem_cons, List.not_mem_nil, or_false, Ring5V.l1.injEq,
        reduceCtorEq, ring5Graph, ring5Adj]
      constructor
      · rintro (rfl | rfl)
        · right; rw [finNext_finPrev]
        · left; rfl
      · rintro (rfl | hk)
        · right; rfl
        · left; exact (finNext_eq_iff_eq_finPrev _).mp hk.symm
    | l2 k' =>
      simp only [ring5Nbs, List.mem_cons, List.not_mem_nil, or_false, Ring5V.l2.injEq,
        reduceCtorEq, false_or, ring5Graph, ring5Adj]
    | l3 j =>
      simp only [ring5Nbs, List.mem_cons, List.not_mem_nil, or_false, Ring5V.l3.injEq,
        reduceCtorEq, false_or, ring5Graph, ring5Adj]
      constructor
      · rintro (rfl | rfl)
        · left; rfl
        · right; rw [finNext_finPrev]
      · rintro (rfl | hk)
        · left; rfl
        · right; exact (finNext_eq_iff_eq_finPrev _).mp hk.symm
    | l4 _ => simp [ring5Nbs, ring5Graph, ring5Adj]
  | l3 j =>
    dsimp only [ring5Nbs]
    split_ifs with hpar
    · have hj_eq : j = even2 ⟨j.1 / 2, by omega⟩ := Fin.ext (by dsimp [even2]; omega)
      cases v with
      | l0 _ => simp [ring5Graph, ring5Adj]
      | l1 _ => simp [ring5Graph, ring5Adj]
      | l2 k =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l2.injEq, reduceCtorEq,
          ring5Graph, ring5Adj]
      | l3 j' =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l3.injEq, reduceCtorEq,
          false_or, ring5Graph, ring5Adj]
      | l4 i =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l4.injEq, reduceCtorEq,
          false_or, ring5Graph, ring5Adj]
        constructor
        · rintro rfl; right; left; exact hj_eq
        · rintro (h | h | h)
          · rw [predOdd2_eq_odd2_finPrev] at h
            exact (even2_ne_odd2 _ _ (hj_eq.symm.trans h)).elim
          · exact (even2_injective (hj_eq.symm.trans h)).symm
          · exact (even2_ne_odd2 _ _ (hj_eq.symm.trans h)).elim
    · have hj_eq : j = odd2 ⟨j.1 / 2, by omega⟩ := Fin.ext (by dsimp [odd2]; omega)
      cases v with
      | l0 _ => simp [ring5Graph, ring5Adj]
      | l1 _ => simp [ring5Graph, ring5Adj]
      | l2 k =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l2.injEq, reduceCtorEq,
          ring5Graph, ring5Adj]
      | l3 j' =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l3.injEq, reduceCtorEq,
          false_or, ring5Graph, ring5Adj]
      | l4 i =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ring5V.l4.injEq, reduceCtorEq,
          false_or, ring5Graph, ring5Adj]
        constructor
        · rintro (rfl | rfl)
          · left; rw [predOdd2_eq_odd2_finPrev, finPrev_finNext]; exact hj_eq
          · right; right; exact hj_eq
        · rintro (h | h | h)
          · left
            rw [predOdd2_eq_odd2_finPrev] at h
            have hi := odd2_injective (hj_eq.symm.trans h)
            exact ((finNext_eq_iff_eq_finPrev _).mpr hi).symm
          · exact (even2_ne_odd2 _ _ (h.symm.trans hj_eq)).elim
          · right; exact (odd2_injective (hj_eq.symm.trans h)).symm
  | l4 i =>
    cases v <;> simp only [ring5Nbs, ring5Graph, ring5Adj, List.mem_cons, List.not_mem_nil,
      or_false, Ring5V.l3.injEq, Ring5V.l4.injEq, reduceCtorEq, false_or, or_false]

lemma ring5Nbs_nodup {L : ℕ} (hL : 3 ≤ L) (u : Ring5V L) : (ring5Nbs hL u).Nodup := by
  have h1 : ∀ i : Fin L, finPrev (by omega) i ≠ finNext (by omega) i :=
    fun i h ↦ finNext_ne_finPrev hL i h.symm
  have h2 : ∀ j : Fin (2 * L), finNext (by omega) j ≠ finPrev (by omega) j :=
    fun j ↦ finNext_ne_finPrev (by omega) j
  have h3 : ∀ j : Fin (2 * L), finNext (by omega) j ≠ j :=
    fun j ↦ finNext_ne_self (by omega) j
  have h4 : ∀ j : Fin (2 * L), finPrev (by omega) j ≠ j :=
    fun j h ↦ finNext_ne_self (by omega) j ((finNext_eq_iff_eq_finPrev _).mpr h.symm)
  cases u with
  | l0 i =>
    simp only [ring5Nbs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Ring5V.l0.injEq, Ring5V.l1.injEq, reduceCtorEq, not_or, not_false_eq_true, List.nodup_nil,
      and_true, true_and]
    refine ⟨h1 i, ⟨(even2_ne_odd2 i i).symm, ?_⟩, ?_⟩
    · rw [predOdd2_eq_odd2_finPrev]
      intro heq
      have := odd2_injective heq
      exact finNext_ne_self (by omega) (finPrev (by omega) i)
        ((finNext_finPrev _ _).trans this)
    · rw [predOdd2_eq_odd2_finPrev]; exact even2_ne_odd2 _ _
  | l1 j =>
    dsimp only [ring5Nbs]
    split_ifs
    · simp [h2 j, h3 j]
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩⟩
      · simp [(finNext_ne_self (by omega : 2 ≤ L) _).symm]
      · simp
      · simp [h2 j]
      · simp [h3 j]
      · simp
  | l2 k =>
    simp [ring5Nbs, h4 k, h2 k, (h4 k).symm]
  | l3 j =>
    dsimp only [ring5Nbs]
    split_ifs
    · simp [(h3 j).symm, h2 j]
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩⟩
      · simp [(h3 j).symm]
      · simp
      · simp [h2 j]
      · simp [finNext_ne_self (by omega : 2 ≤ L)]
      · simp
  | l4 i =>
    simp only [ring5Nbs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Ring5V.l3.injEq, Ring5V.l4.injEq, reduceCtorEq, not_or, not_false_eq_true, List.nodup_nil,
      and_true, true_and]
    refine ⟨⟨?_, ?_⟩, even2_ne_odd2 i i, finNext_ne_finPrev hL i⟩
    · rw [predOdd2_eq_odd2_finPrev]; exact (even2_ne_odd2 _ _).symm
    · rw [predOdd2_eq_odd2_finPrev]
      intro heq
      exact finNext_ne_self (by omega) _ ((finNext_finPrev _ _).trans (odd2_injective heq).symm)

/-- Explicit vertex-rotation permutation on darts of `ring5Graph hL` (`3 ≤ L`). -/
@[expose]
def ring5RotPerm {L : ℕ} (hL : 3 ≤ L) : Equiv.Perm (ring5Graph hL).Dart where
  toFun d :=
    ⟨(d.fst, listCyclePerm (ring5Nbs hL d.fst) (ring5Nbs_nodup hL d.fst) d.snd),
      (ring5Nbs_mem_iff hL d.fst _).mp
        (listCycleNext_mem (ring5Nbs_nodup hL d.fst) ((ring5Nbs_mem_iff hL d.fst d.snd).mpr d.adj))⟩
  invFun d :=
    ⟨(d.fst, (listCyclePerm (ring5Nbs hL d.fst) (ring5Nbs_nodup hL d.fst)).symm d.snd),
      (ring5Nbs_mem_iff hL d.fst _).mp (by
        change listCycleNext (ring5Nbs hL d.fst).reverse d.snd ∈ ring5Nbs hL d.fst
        rw [← List.mem_reverse]
        exact listCycleNext_mem (List.nodup_reverse.mpr (ring5Nbs_nodup hL d.fst))
          (List.mem_reverse.mpr ((ring5Nbs_mem_iff hL d.fst d.snd).mpr d.adj)))⟩
  left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (Equiv.symm_apply_apply _ _))
  right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (Equiv.apply_symm_apply _ _))

/-- `ring5RotPerm hL` preserves dart tails. -/
theorem ring5RotPerm_fst {L : ℕ} (hL : 3 ≤ L) (d : (ring5Graph hL).Dart) :
    (ring5RotPerm hL d).fst = d.fst :=
  rfl

/-- Outgoing darts with the same tail lie in a single cycle of `ring5RotPerm hL`. -/
theorem ring5RotPerm_sameCycle {L : ℕ} (hL : 3 ≤ L) {d₁ d₂ : (ring5Graph hL).Dart}
    (hfst : d₁.fst = d₂.fst) : (ring5RotPerm hL).SameCycle d₁ d₂ := by
  have hmem₁ : d₁.snd ∈ ring5Nbs hL d₁.fst := (ring5Nbs_mem_iff hL _ _).mpr d₁.adj
  have hmem₂ : d₂.snd ∈ ring5Nbs hL d₁.fst := by
    rw [hfst]; exact (ring5Nbs_mem_iff hL _ _).mpr d₂.adj
  let π := listCyclePerm (ring5Nbs hL d₁.fst) (ring5Nbs_nodup hL d₁.fst)
  obtain ⟨k, hk⟩ := listCyclePerm_sameCycle (ring5Nbs_nodup hL d₁.fst) hmem₁ hmem₂
  refine ⟨k, ?_⟩
  have hpow : ∀ m : ℤ,
      ((ring5RotPerm hL) ^ m) d₁ =
        ⟨(d₁.fst, (π ^ m) d₁.snd),
          by
            rw [← ring5Nbs_mem_iff]
            by_contra hnot
            have hfix : ∀ n : ℤ, (π ^ n) ((π ^ m) d₁.snd) = (π ^ m) d₁.snd := by
              intro n
              induction n using Int.induction_on with
              | zero => rfl
              | succ r ih =>
                rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
                exact listCycleNext_not_mem hnot
              | pred r ih =>
                rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
                exact listCycleNext_not_mem (by simpa using hnot)
            have hback := hfix (-m)
            rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
              Equiv.Perm.one_apply] at hback
            exact hnot (hback ▸ hmem₁)⟩ := by
    intro m
    induction m using Int.induction_on with
    | zero => exact Dart.ext _ _ rfl
    | succ r ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change π ((π ^ (r : ℤ)) d₁.snd) = (π ^ (1 + (r : ℤ))) d₁.snd
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    | pred r ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change π⁻¹ ((π ^ (-(r : ℤ))) d₁.snd) = (π ^ (-1 + -(r : ℤ))) d₁.snd
      rw [zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  apply Dart.ext
  rw [hpow k]
  exact Prod.ext hfst hk

/-- The forward face permutation `ring5RotPerm hL * dartSymmPerm` of `ring5Graph hL`. -/
@[expose]
def ring5FacePerm {L : ℕ} (hL : 3 ≤ L) : Equiv.Perm (ring5Graph hL).Dart :=
  ring5RotPerm hL * (ring5Graph hL).dartSymmPerm

/-- Product formula for `ring5FacePerm`. -/
theorem ring5FacePerm_eq {L : ℕ} (hL : 3 ≤ L) :
    ring5FacePerm hL = ring5RotPerm hL * (ring5Graph hL).dartSymmPerm :=
  rfl

/-- The outer facial walk of `ring5Graph hL` starting at `(l0 0, l0 1)` traverses all `L` vertices
of layer `0` in order `(l0 0, l0 1, ..., l0 (L - 1))`. -/
@[expose]
def ring5OuterDart {L : ℕ} (hL : 3 ≤ L) : (ring5Graph hL).Dart :=
  ⟨(.l0 ⟨0, by omega⟩, .l0 (finNext (by omega) ⟨0, by omega⟩)), Or.inl rfl⟩

/-- First endpoint of `ring5OuterDart`. -/
@[simp]
theorem ring5OuterDart_fst {L : ℕ} (hL : 3 ≤ L) :
    (ring5OuterDart hL).fst = .l0 ⟨0, by omega⟩ :=
  rfl

/-- Second endpoint of `ring5OuterDart`. -/
@[simp]
theorem ring5OuterDart_snd {L : ℕ} (hL : 3 ≤ L) :
    (ring5OuterDart hL).snd = .l0 (finNext (by omega) ⟨0, by omega⟩) :=
  rfl

/-- Explicit head vertex under `ring5RotPerm hL`. -/
theorem ring5RotPerm_snd {L : ℕ} (hL : 3 ≤ L) (d : (ring5Graph hL).Dart) :
    (ring5RotPerm hL d).snd = listCycleNext (ring5Nbs hL d.fst) d.snd :=
  rfl

/-- One step of `ring5FacePerm hL` along the outer layer-`0` cycle. -/
theorem ring5FacePerm_outer {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    ring5FacePerm hL ⟨(.l0 i, .l0 (finNext (by omega) i)), Or.inl rfl⟩ =
      ⟨(.l0 (finNext (by omega) i), .l0 (finNext (by omega) (finNext (by omega) i))),
        Or.inl rfl⟩ := by
  refine Dart.ext _ _ (Prod.ext rfl ?_)
  change listCycleNext (ring5Nbs hL (.l0 (finNext (by omega) i))) (.l0 i) = _
  simp [ring5Nbs_l0, listCycleNext_five, finPrev_finNext]

/-- `k`-th iterate of `ring5FacePerm hL` starting from `ring5OuterDart hL`. -/
theorem ring5FacePerm_pow_outer {L : ℕ} (hL : 3 ≤ L) (k : ℕ) :
    ((ring5FacePerm hL) ^ k) (ring5OuterDart hL) =
      ⟨(.l0 ⟨k % L, Nat.mod_lt _ (by omega)⟩,
        .l0 (finNext (by omega) ⟨k % L, Nat.mod_lt _ (by omega)⟩)), Or.inl rfl⟩ := by
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.zero_mod]
    rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, ring5FacePerm_outer]
    apply Dart.ext
    have hidx : finNext (by omega) ⟨k % L, Nat.mod_lt _ (by omega)⟩ =
        ⟨(k + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [finNext]
      rw [Nat.add_mod (k % L) 1, Nat.mod_mod, ← Nat.add_mod]
    simp [hidx]

end Ring5Planarity

end Papers.arxiv_2607_13677
