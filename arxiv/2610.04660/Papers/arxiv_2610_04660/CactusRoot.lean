module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04660.CactusConstruction
public import Papers.arxiv_2610_04660.ExcursionDeletion

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle-Graph Strong Orientations and the Cactus Root Distance Lemma

Formalizes strong-orientation distance properties of cycle graphs `cycleGraph n` (`n ≥ 3`) and
Lemma `lem:cactus-root` of Ai, Feng, Lei, and Ren, *The asymptotic maximum oriented diameter of
graphs* (`arXiv:2610.04660`).

## Main declarations

- `Papers.arxiv_2610_04660.cycleGraph_strong_orientation_dichotomy`,
  `Papers.arxiv_2610_04660.cycleGraph_strong_orientation_dist_le`,
  `Papers.arxiv_2610_04660.cycleGraph_strong_orientation_adj_dist`,
  `Papers.arxiv_2610_04660.cycleGraph_strong_orientation_adj_nbrs_dist`: strong-orientation
  dichotomy and exact directed distances on `cycleGraph n` (`n ≥ 3`).
- `Papers.arxiv_2610_04660.cactusBlock_root_eccent`,
  `Papers.arxiv_2610_04660.cactusBlock_exists_dist_root_eq`: the root `none` of `cactusBlock r`
  has undirected eccentricity `r`.
- `Papers.arxiv_2610_04660.cactusBlock_strong_orientation_root_dist`,
  `Papers.arxiv_2610_04660.cactusBlock_strong_orientation_root_sup`,
  `Papers.arxiv_2610_04660.cactusBlock_strong_orientation_root_ecc`: Lemma `lem:cactus-root`,
  showing that in every strong orientation of `cactusBlock r`, the maximum directed distances to
  and from the root `none` both equal `r * (r + 1)`.

## Source correspondence

- `lem:cactus-root` (`new4__2_.tex:534-567`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph Relation

section CycleGraphOrientations

/-! ### Strong Orientations of Cycle Graphs -/

private abbrev finMod (n : ℕ) [NeZero n] (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩

private lemma finMod_zero (n : ℕ) [NeZero n] : finMod n 0 = 0 :=
  Fin.ext (Nat.zero_mod n)

private lemma finMod_succ (n k : ℕ) [NeZero n] : finMod n (k + 1) = finMod n k + 1 := by
  apply Fin.ext
  change (k + 1) % n = (k % n + (1 : Fin n).val) % n
  rw [Fin.val_one']
  exact Nat.add_mod k 1 n

private lemma finMod_val {n : ℕ} [NeZero n] (i : Fin n) : finMod n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma fin_neg_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (-1 : Fin n).val = n - 1 := by
  have hone : (1 : Fin n).val = 1 := Fin.val_one_of_two_le hn
  rw [Fin.val_neg, hone]
  split_ifs with h
  · have := congrArg Fin.val h; rw [hone, Fin.val_zero] at this; omega
  · rfl

private lemma arrowWalk_length_cast {V : Type*} {Q : V → V → Type*} {u v w : V} (h : v = w)
    (p : TauCeti.ArrowWalk Q u v) : TauCeti.ArrowWalk.length (h ▸ p) = p.length := by
  subst h; rfl

private lemma cycleGraph_strong_orientation_step_forward {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {D : Digraph (Fin n)} (hor : D.IsOrientationOf (cycleGraph n)) (hsc : D.IsStronglyConnected)
    (h01 : D.Adj 0 1) : ∀ i : Fin n, D.Adj i (i + 1) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hsucc : ∀ i : Fin n, D.Adj i (i + 1) → D.Adj (i + 1) (i + 1 + 1) := by
    intro i hi
    rcases hor.adj_or_adj_of_adj (TauCeti.cycleGraph_adj_add_one hn (i + 1)) with hdir | hrev
    · exact hdir
    · exfalso
      have hno_out : ∀ w : Fin n, ¬ D.Adj (i + 1) w := by
        intro w hw
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hor.adj_of_adj hw) with
          rfl | h2
        · exact hor.isOriented.not_adj_symm hw hrev
        · rw [add_right_cancel h2.symm] at hw; exact hor.isOriented.not_adj_symm hi hw
      obtain ⟨w, hne⟩ := exists_ne (i + 1)
      cases ReflTransGen.cases_head (hsc (i + 1) w) with
      | inl heq => exact hne heq.symm
      | inr hstep => obtain ⟨u, hu, _⟩ := hstep; exact hno_out u hu
  have hnat : ∀ k : ℕ, D.Adj (finMod n k) (finMod n k + 1) := by
    intro k; induction k with
    | zero => simpa [finMod_zero] using h01
    | succ k ih => simpa [finMod_succ] using hsucc (finMod n k) ih
  intro i; simpa [finMod_val] using hnat i.val

/-- **Strong orientation dichotomy for cycle graphs**: every strongly connected orientation of
`cycleGraph n` (`n ≥ 3`) is a directed cycle in either the `+1` or `-1` orientation. -/
theorem cycleGraph_strong_orientation_dichotomy {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {D : Digraph (Fin n)} (hor : D.IsOrientationOf (cycleGraph n))
    (hsc : D.IsStronglyConnected) :
    (∀ i : Fin n, D.Adj i (i + 1)) ∨ (∀ i : Fin n, D.Adj (i + 1) i) := by
  rcases hor.adj_or_adj_of_adj (TauCeti.cycleGraph_adj_add_one hn 0) with h01 | h10
  · exact Or.inl (cycleGraph_strong_orientation_step_forward hn hor hsc (by simpa using h01))
  · exact Or.inr (cycleGraph_strong_orientation_step_forward hn
      (Digraph.isOrientationOf_reverse_iff.mpr hor)
      (fun u v ↦ Digraph.reflTransGen_reverse_iff.mpr (hsc v u)) (by simpa using h10))

private lemma cycleGraph_forward_walk_length {n : ℕ} [NeZero n] {D : Digraph (Fin n)}
    (hor : D.IsOrientationOf (cycleGraph n)) (hstep : ∀ i : Fin n, D.Adj i (i + 1)) :
    ∀ {a b : Fin n} (p : TauCeti.ArrowWalk D.AdjHom a b), b = a + finMod n p.length := by
  have huniq : ∀ x y : Fin n, D.Adj x y → y = x + 1 := by
    intro x y hxy
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hor.adj_of_adj hxy) with rfl | rfl
    · rfl
    · exact absurd (hstep y) (hor.isOriented.not_adj_symm hxy)
  intro a b p; induction p with
  | nil => simp [finMod_zero]
  | @cons y z q e ih =>
    obtain rfl := huniq y z e.down
    change y + 1 = a + finMod n (TauCeti.ArrowWalk.length q + 1)
    conv_lhs => rw [ih]
    rw [finMod_succ, add_assoc]

private lemma cycleGraph_forward_exists_walk {n : ℕ} [NeZero n] {D : Digraph (Fin n)}
    (hstep : ∀ i : Fin n, D.Adj i (i + 1)) (a : Fin n) :
    ∀ k : ℕ, ∃ p : TauCeti.ArrowWalk D.AdjHom a (a + finMod n k), p.length = k := by
  intro k; induction k with
  | zero => rw [finMod_zero, add_zero]; exact ⟨TauCeti.ArrowWalk.nil a, rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    rw [finMod_succ, ← add_assoc]
    exact ⟨p.cons ⟨hstep _⟩, by simp [hp]⟩

/-- Exact directed distances in the `+1` cyclic orientation of `cycleGraph n`. -/
theorem cycleGraph_dist_eq_of_forall_adj_add_one {n : ℕ} [NeZero n]
    {D : Digraph (Fin n)} (hor : D.IsOrientationOf (cycleGraph n))
    (hstep : ∀ i : Fin n, D.Adj i (i + 1)) :
    D.IsStronglyConnected ∧ ∀ a b : Fin n, D.dist a b = (b - a).val := by
  have hcast : ∀ a b : Fin n, a + finMod n (b - a).val = b := fun a b ↦ by
    rw [finMod_val, add_sub_cancel]
  have hsc : D.IsStronglyConnected := fun a b ↦ by
    obtain ⟨p, _⟩ := cycleGraph_forward_exists_walk hstep a (b - a).val
    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨hcast a b ▸ p⟩
  refine ⟨hsc, fun a b ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := cycleGraph_forward_exists_walk hstep a (b - a).val
    exact (hsc.dist_le_length (hcast a b ▸ p)).trans (by rw [arrowWalk_length_cast, hp])
  · obtain ⟨p, _, hp⟩ := hsc.exists_isPath_length_eq_dist a b
    have hwalk := cycleGraph_forward_walk_length hor hstep p
    by_contra! hlt
    have hlt_n : p.length < n := hp ▸ hlt.trans (b - a).isLt
    have hval := congrArg Fin.val (eq_sub_of_add_eq' hwalk.symm)
    change p.length % n = (b - a).val at hval
    rw [Nat.mod_eq_of_lt hlt_n] at hval; omega

/-- Exact directed distances in the `-1` cyclic orientation of `cycleGraph n`. -/
theorem cycleGraph_dist_eq_of_forall_adj_add_one_symm {n : ℕ} [NeZero n]
    {D : Digraph (Fin n)} (hor : D.IsOrientationOf (cycleGraph n))
    (hstep : ∀ i : Fin n, D.Adj (i + 1) i) :
    D.IsStronglyConnected ∧ ∀ a b : Fin n, D.dist a b = (a - b).val := by
  obtain ⟨hsc_rev, hdist⟩ := cycleGraph_dist_eq_of_forall_adj_add_one
    (Digraph.isOrientationOf_reverse_iff.mpr hor) hstep
  refine ⟨fun u v ↦ Digraph.reflTransGen_reverse_iff.mp (hsc_rev v u), fun a b ↦ ?_⟩
  rw [← D.dist_reverse b a]; exact hdist b a

/-- Every strongly connected orientation of `cycleGraph n` (`n ≥ 3`) has diameter `≤ n - 1`. -/
theorem cycleGraph_strong_orientation_dist_le {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hor : D.IsOrientationOf (cycleGraph n)) (hsc : D.IsStronglyConnected) (a b : Fin n) :
    D.dist a b ≤ n - 1 := by
  have : NeZero n := ⟨by omega⟩
  rcases cycleGraph_strong_orientation_dichotomy hn hor hsc with h | h
  · rw [(cycleGraph_dist_eq_of_forall_adj_add_one hor h).2 a b]
    exact Nat.le_sub_one_of_lt (b - a).isLt
  · rw [(cycleGraph_dist_eq_of_forall_adj_add_one_symm hor h).2 a b]
    exact Nat.le_sub_one_of_lt (a - b).isLt

/-- For adjacent `p, q` in a strong orientation of `cycleGraph n` (`n ≥ 3`),
`{D.dist p q, D.dist q p} = {1, n - 1}`. -/
theorem cycleGraph_strong_orientation_adj_dist {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hor : D.IsOrientationOf (cycleGraph n)) (hsc : D.IsStronglyConnected) {p q : Fin n}
    (hadj : (cycleGraph n).Adj p q) :
    (D.dist p q = 1 ∧ D.dist q p = n - 1) ∨ (D.dist p q = n - 1 ∧ D.dist q p = 1) := by
  have : NeZero n := ⟨by omega⟩
  have hone : (1 : Fin n).val = 1 := Fin.val_one_of_two_le (by omega)
  have hneg : (-1 : Fin n).val = n - 1 := fin_neg_one_val (by omega)
  rcases cycleGraph_strong_orientation_dichotomy hn hor hsc with h | h
  · have hd := (cycleGraph_dist_eq_of_forall_adj_add_one hor h).2
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · refine Or.inl ⟨?_, ?_⟩
      · rw [hd, add_sub_cancel_left, hone]
      · rw [hd]; simp [hneg]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hd]; simp [hneg]
      · rw [hd, add_sub_cancel_left, hone]
  · have hd := (cycleGraph_dist_eq_of_forall_adj_add_one_symm hor h).2
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hd]; simp [hneg]
      · rw [hd, add_sub_cancel_left, hone]
    · refine Or.inl ⟨?_, ?_⟩
      · rw [hd, add_sub_cancel_left, hone]
      · rw [hd]; simp [hneg]

/-- For distinct neighbors `p, q` of `z` in a strong orientation of `cycleGraph n` (`n ≥ 3`),
either `D.dist z p = n - 1 ∧ D.dist q z = n - 1` or vice versa. -/
theorem cycleGraph_strong_orientation_adj_nbrs_dist {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hor : D.IsOrientationOf (cycleGraph n)) (hsc : D.IsStronglyConnected) {z p q : Fin n}
    (hp : (cycleGraph n).Adj z p) (hq : (cycleGraph n).Adj z q) (hpq : p ≠ q) :
    (D.dist z p = n - 1 ∧ D.dist q z = n - 1) ∨
      (D.dist z q = n - 1 ∧ D.dist p z = n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hneg : (-1 : Fin n).val = n - 1 := fin_neg_one_val (by omega)
  have hpq_cases : (p = z + 1 ∧ z = q + 1) ∨ (z = p + 1 ∧ q = z + 1) := by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hp with hp1 | hp2 <;>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hq with hq1 | hq2
    · exact absurd (hp1.trans hq1.symm) hpq
    · exact Or.inl ⟨hp1, hq2⟩
    · exact Or.inr ⟨hp2, hq1⟩
    · exact absurd (add_right_cancel (hp2.symm.trans hq2)) hpq
  rcases cycleGraph_strong_orientation_dichotomy hn hor hsc with h | h
  · have hd := (cycleGraph_dist_eq_of_forall_adj_add_one hor h).2
    rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨by rw [hd]; simp [hneg], by rw [hd]; simp [hneg]⟩
    · exact Or.inl ⟨by rw [hd]; simp [hneg], by rw [hd]; simp [hneg]⟩
  · have hd := (cycleGraph_dist_eq_of_forall_adj_add_one_symm hor h).2
    rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨by rw [hd]; simp [hneg], by rw [hd]; simp [hneg]⟩
    · exact Or.inr ⟨by rw [hd]; simp [hneg], by rw [hd]; simp [hneg]⟩

end CycleGraphOrientations

section CactusRootLemma

/-! ### Lemma `lem:cactus-root`: Root Eccentricity and Strong-Orientation Root Distances -/

/-- Every vertex of `cactusBlock r` has extended undirected distance `≤ r` from `none`. -/
theorem cactusBlock_edist_root_le (r : ℕ) (x : BVert r) :
    (cactusBlock r).edist none x ≤ r := by
  induction r with
  | zero => rw [bvert_zero_eq_none x]; simp
  | succ r ih =>
    rcases x with _ | (k | (x | x))
    · simp
    · calc (cactusBlock (r + 1)).edist none (some (.inl k))
          ≤ (cycleGraph (2 * r + 3)).edist 0 (Fin.succ k) := by
            simpa using Hom.edist_le (cactusCycEmb r).toHom 0 (Fin.succ k)
        _ ≤ (cycleGraph (2 * r + 3)).eccent 0 := edist_le_eccent
        _ = ((r + 1 : ℕ) : ℕ∞) := by
            rw [eccent_cycleGraph, show (2 * r + 3) / 2 = r + 1 by omega]
    · have hadj : (cactusBlock (r + 1)).Adj none (some (.inl 0)) := by simp
      have hcopy : (cactusBlock (r + 1)).edist (some (.inl 0)) (some (.inr (.inl x))) ≤ r := by
        rw [← cactusLeftEmb_apply_none r, ← cactusLeftEmb_apply_some r x]
        exact (Hom.edist_le (cactusLeftEmb r).toHom none (some x)).trans (ih (some x))
      calc (cactusBlock (r + 1)).edist none (some (.inr (.inl x)))
          ≤ (cactusBlock (r + 1)).edist none (some (.inl 0)) +
              (cactusBlock (r + 1)).edist (some (.inl 0)) (some (.inr (.inl x))) :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + (r : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hadj).le hcopy
        _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; ring
    · have hadj : (cactusBlock (r + 1)).Adj none (some (.inl (Fin.last (2 * r + 1)))) := by simp
      have hcopy : (cactusBlock (r + 1)).edist (some (.inl (Fin.last (2 * r + 1))))
          (some (.inr (.inr x))) ≤ r := by
        rw [← cactusRightEmb_apply_none r, ← cactusRightEmb_apply_some r x]
        exact (Hom.edist_le (cactusRightEmb r).toHom none (some x)).trans (ih (some x))
      calc (cactusBlock (r + 1)).edist none (some (.inr (.inr x)))
          ≤ (cactusBlock (r + 1)).edist none (some (.inl (Fin.last (2 * r + 1)))) +
              (cactusBlock (r + 1)).edist (some (.inl (Fin.last (2 * r + 1))))
                (some (.inr (.inr x))) := SimpleGraph.edist_triangle
        _ ≤ 1 + (r : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hadj).le hcopy
        _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Every vertex of `cactusBlock r` has `ℕ`-valued undirected distance `≤ r` from `none`. -/
theorem cactusBlock_dist_root_le (r : ℕ) (x : BVert r) :
    (cactusBlock r).dist none x ≤ r :=
  ENat.toNat_le_of_le_natCast (cactusBlock_edist_root_le r x)

/-- The root `none` of `cactusBlock r` has undirected eccentricity `r` (`lem:cactus-root`, 1). -/
theorem cactusBlock_root_eccent (r : ℕ) : (cactusBlock r).eccent none = r := by
  induction r with
  | zero =>
    have : Subsingleton (BVert 0) :=
      ⟨fun a b ↦ (bvert_zero_eq_none a).trans (bvert_zero_eq_none b).symm⟩
    rw [eccent_eq_zero_of_subsingleton, Nat.cast_zero]
  | succ r ih =>
    refine le_antisymm
      ((SimpleGraph.eccent_le_iff (none : BVert (r + 1)) (r + 1)).mpr
        (cactusBlock_edist_root_le (r + 1))) ?_
    obtain ⟨x, hx⟩ := (cactusBlock r).exists_edist_eq_eccent_of_finite none
    have hx_r : (cactusBlock r).edist none x = r := hx.trans ih
    have hsplit := edist_eq_add_of_mem_not_mem (cactusLeftEmb_range_boundary r)
      ⟨x, rfl⟩ (none_notMem_range_cactusLeftEmb r)
    have hcopy := edist_emb_eq_of_single_boundary (cactusLeftEmb r) none
      (cactusLeftEmb_range_boundary r) x none
    have hadj : (cactusBlock (r + 1)).edist (cactusLeftEmb r none) none = 1 :=
      edist_eq_one_iff_adj.mpr (by simp)
    calc ((r + 1 : ℕ) : ℕ∞) = (r : ℕ∞) + 1 := by push_cast; ring
      _ = (cactusBlock r).edist x none + 1 := by rw [SimpleGraph.edist_comm, hx_r]
      _ = (cactusBlock (r + 1)).edist (cactusLeftEmb r x) none := by rw [hsplit, hcopy, hadj]
      _ = (cactusBlock (r + 1)).edist none (cactusLeftEmb r x) := SimpleGraph.edist_comm
      _ ≤ (cactusBlock (r + 1)).eccent none := edist_le_eccent

/-- Some vertex of `cactusBlock r` attains undirected distance `r` from the root `none`. -/
theorem cactusBlock_exists_dist_root_eq (r : ℕ) :
    ∃ x : BVert r, (cactusBlock r).dist none x = r := by
  obtain ⟨x, hx⟩ := (cactusBlock_connected r).exists_dist_eq_toNat_eccent none
  rw [cactusBlock_root_eccent r, ENat.toNat_natCast] at hx; exact ⟨x, hx⟩

private lemma cactusBlock_strong_orientation_root_dist_aux (r : ℕ) :
    ∀ {D : Digraph (BVert r)}, D.IsOrientationOf (cactusBlock r) → D.IsStronglyConnected →
      (∀ x : BVert r, D.dist x none ≤ aSeq r) ∧
        (∀ x : BVert r, D.dist none x ≤ aSeq r) ∧
        (∃ x : BVert r, D.dist x none = aSeq r) ∧
        (∃ x : BVert r, D.dist none x = aSeq r) := by
  induction r with
  | zero =>
    intro D _ _
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, ⟨none, by simp⟩, ⟨none, by simp⟩⟩ <;>
      rw [bvert_zero_eq_none x] <;> simp
  | succ r ih =>
    intro D hor hsc
    let D_L := comapDigraph D (cactusLeftEmb r)
    have hor_L : D_L.IsOrientationOf (cactusBlock r) :=
      isOrientationOf_comapDigraph (cactusLeftEmb r) hor
    obtain ⟨hsc_L, hdist_L⟩ := isStronglyConnected_and_dist_comapDigraph_of_single_boundary
      (cactusLeftEmb r) hor hsc none (cactusLeftEmb_range_boundary r)
    obtain ⟨hL_to_le, hL_from_le, ⟨xL_to, hxL_to⟩, ⟨xL_from, hxL_from⟩⟩ := ih hor_L hsc_L
    let D_R := comapDigraph D (cactusRightEmb r)
    have hor_R : D_R.IsOrientationOf (cactusBlock r) :=
      isOrientationOf_comapDigraph (cactusRightEmb r) hor
    obtain ⟨hsc_R, hdist_R⟩ := isStronglyConnected_and_dist_comapDigraph_of_single_boundary
      (cactusRightEmb r) hor hsc none (cactusRightEmb_range_boundary r)
    obtain ⟨hR_to_le, hR_from_le, ⟨xR_to, hxR_to⟩, ⟨xR_from, hxR_from⟩⟩ := ih hor_R hsc_R
    let D_C := comapDigraph D (cactusCycEmb r)
    have hor_C : D_C.IsOrientationOf (cycleGraph (2 * r + 3)) :=
      isOrientationOf_comapDigraph (cactusCycEmb r) hor
    obtain ⟨hsc_C, hdist_C⟩ := isStronglyConnected_and_dist_comapDigraph_of_two_boundaries
      (cactusCycEmb r) hor hsc (range_cactusCycEmb_eq_inter r) (z₁ := cactusCycEmb r 1)
      (cactusCycEmb_one_mem_cactusNonLeftSet r) (cactusNonLeftSet_boundary r)
      (Fin.last (2 * r + 2)) (cactusNonRightSet_boundary r)
    have hC_le : ∀ a b : Fin (2 * r + 3), D_C.dist a b ≤ 2 * r + 2 := fun a b ↦ by
      simpa using cycleGraph_strong_orientation_dist_le (by omega) hor_C hsc_C a b
    have hL_from_split : ∀ x : BVert r,
        D.dist none (cactusLeftEmb r x) = D_C.dist 0 1 + D_L.dist none x := fun x ↦ by
      rw [digraph_dist_eq_add_of_not_mem_mem hor hsc (cactusLeftEmb_range_boundary r)
        (none_notMem_range_cactusLeftEmb r) ⟨x, rfl⟩,
        hdist_L none x, ← cactusCycEmb_apply_zero r, cactusLeftEmb_apply_none r,
        ← cactusCycEmb_apply_one r, hdist_C 0 1]
    have hL_to_split : ∀ x : BVert r,
        D.dist (cactusLeftEmb r x) none = D_L.dist x none + D_C.dist 1 0 := fun x ↦ by
      rw [digraph_dist_eq_add_of_mem_not_mem hor hsc (cactusLeftEmb_range_boundary r)
        ⟨x, rfl⟩ (none_notMem_range_cactusLeftEmb r),
        hdist_L x none, ← cactusCycEmb_apply_zero r, cactusLeftEmb_apply_none r,
        ← cactusCycEmb_apply_one r, hdist_C 1 0]
    have hR_from_split : ∀ x : BVert r,
        D.dist none (cactusRightEmb r x) =
          D_C.dist 0 (Fin.last (2 * r + 2)) + D_R.dist none x := fun x ↦ by
      rw [digraph_dist_eq_add_of_not_mem_mem hor hsc (cactusRightEmb_range_boundary r)
        (none_notMem_range_cactusRightEmb r) ⟨x, rfl⟩,
        hdist_R none x, ← cactusCycEmb_apply_zero r, cactusRightEmb_apply_none r,
        ← cactusCycEmb_apply_last r, hdist_C 0 (Fin.last (2 * r + 2))]
    have hR_to_split : ∀ x : BVert r,
        D.dist (cactusRightEmb r x) none =
          D_R.dist x none + D_C.dist (Fin.last (2 * r + 2)) 0 := fun x ↦ by
      rw [digraph_dist_eq_add_of_mem_not_mem hor hsc (cactusRightEmb_range_boundary r)
        ⟨x, rfl⟩ (none_notMem_range_cactusRightEmb r),
        hdist_R x none, ← cactusCycEmb_apply_zero r, cactusRightEmb_apply_none r,
        ← cactusCycEmb_apply_last r, hdist_C (Fin.last (2 * r + 2)) 0]
    have hto_le : ∀ v : BVert (r + 1), D.dist v none ≤ aSeq (r + 1) := by
      rintro (_ | (k | (x | x)))
      · simp
      · calc D.dist (some (.inl k)) none = D_C.dist (Fin.succ k) 0 := by
              rw [← cactusCycEmb_apply_succ r k, ← cactusCycEmb_apply_zero r, hdist_C]
          _ ≤ 2 * r + 2 := hC_le (Fin.succ k) 0
          _ ≤ aSeq (r + 1) := by rw [aSeq_succ]; omega
      · rw [← cactusLeftEmb_apply_some r x, hL_to_split (some x), aSeq_succ]
        have h1 := hL_to_le (some x); have h2 := hC_le 1 0; omega
      · rw [← cactusRightEmb_apply_some r x, hR_to_split (some x), aSeq_succ]
        have h1 := hR_to_le (some x); have h2 := hC_le (Fin.last (2 * r + 2)) 0; omega
    have hfrom_le : ∀ v : BVert (r + 1), D.dist none v ≤ aSeq (r + 1) := by
      rintro (_ | (k | (x | x)))
      · simp
      · calc D.dist none (some (.inl k)) = D_C.dist 0 (Fin.succ k) := by
              rw [← cactusCycEmb_apply_zero r, ← cactusCycEmb_apply_succ r k, hdist_C]
          _ ≤ 2 * r + 2 := hC_le 0 (Fin.succ k)
          _ ≤ aSeq (r + 1) := by rw [aSeq_succ]; omega
      · rw [← cactusLeftEmb_apply_some r x, hL_from_split (some x), aSeq_succ]
        have h1 := hL_from_le (some x); have h2 := hC_le 0 1; omega
      · rw [← cactusRightEmb_apply_some r x, hR_from_split (some x), aSeq_succ]
        have h1 := hR_from_le (some x); have h2 := hC_le 0 (Fin.last (2 * r + 2)); omega
    have hadj01 : (cycleGraph (2 * r + 3)).Adj 0 1 := by
      simpa using TauCeti.cycleGraph_adj_add_one (m := 2 * r + 3) (by omega) 0
    have hadj0last : (cycleGraph (2 * r + 3)).Adj 0 (Fin.last (2 * r + 2)) := by
      rw [show (Fin.last (2 * r + 2) : Fin (2 * r + 3)) = Fin.succ (Fin.last (2 * r + 1)) from
        (Fin.succ_last _).symm, cycleGraph_adj_zero_succ]
      exact Or.inr rfl
    have h1last : (1 : Fin (2 * r + 3)) ≠ Fin.last (2 * r + 2) := by
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < 2 * r + 3)]
    rcases cycleGraph_strong_orientation_adj_nbrs_dist (by omega) hor_C hsc_C
        hadj01 hadj0last h1last with ⟨h01, hlast0⟩ | ⟨h0last, h10⟩
    · refine ⟨hto_le, hfrom_le, ⟨cactusRightEmb r xR_to, ?_⟩, ⟨cactusLeftEmb r xL_from, ?_⟩⟩
      · rw [hR_to_split xR_to, hxR_to, hlast0, show (2 * r + 3) - 1 = 2 * r + 2 from rfl,
          aSeq_succ]; ring
      · rw [hL_from_split xL_from, hxL_from, h01, show (2 * r + 3) - 1 = 2 * r + 2 from rfl,
          aSeq_succ]; ring
    · refine ⟨hto_le, hfrom_le, ⟨cactusLeftEmb r xL_to, ?_⟩, ⟨cactusRightEmb r xR_from, ?_⟩⟩
      · rw [hL_to_split xL_to, hxL_to, h10, show (2 * r + 3) - 1 = 2 * r + 2 from rfl,
          aSeq_succ]; ring
      · rw [hR_from_split xR_from, hxR_from, h0last, show (2 * r + 3) - 1 = 2 * r + 2 from rfl,
          aSeq_succ]; ring

/-- In every strong orientation of `B_r`, every vertex has distance `≤ r * (r + 1)` to `none`. -/
theorem cactusBlock_strong_orientation_dist_to_root_le (r : ℕ) {D : Digraph (BVert r)}
    (hor : D.IsOrientationOf (cactusBlock r)) (hsc : D.IsStronglyConnected) (x : BVert r) :
    D.dist x none ≤ r * (r + 1) := by
  rw [← aSeq_def r]
  exact (cactusBlock_strong_orientation_root_dist_aux r hor hsc).1 x

/-- In every strong orientation of `B_r`, every vertex has distance `≤ r * (r + 1)` from `none`. -/
theorem cactusBlock_strong_orientation_dist_from_root_le (r : ℕ) {D : Digraph (BVert r)}
    (hor : D.IsOrientationOf (cactusBlock r)) (hsc : D.IsStronglyConnected) (x : BVert r) :
    D.dist none x ≤ r * (r + 1) := by
  rw [← aSeq_def r]
  exact (cactusBlock_strong_orientation_root_dist_aux r hor hsc).2.1 x

/-- In every strong orientation of `B_r`, some vertex has distance `r * (r + 1)` to `none`. -/
theorem cactusBlock_strong_orientation_exists_dist_to_root_eq (r : ℕ) {D : Digraph (BVert r)}
    (hor : D.IsOrientationOf (cactusBlock r)) (hsc : D.IsStronglyConnected) :
    ∃ x : BVert r, D.dist x none = r * (r + 1) := by
  rw [← aSeq_def r]
  exact (cactusBlock_strong_orientation_root_dist_aux r hor hsc).2.2.1

/-- In every strong orientation of `B_r`, some vertex has distance `r * (r + 1)` from `none`. -/
theorem cactusBlock_strong_orientation_exists_dist_from_root_eq (r : ℕ) {D : Digraph (BVert r)}
    (hor : D.IsOrientationOf (cactusBlock r)) (hsc : D.IsStronglyConnected) :
    ∃ x : BVert r, D.dist none x = r * (r + 1) := by
  rw [← aSeq_def r]
  exact (cactusBlock_strong_orientation_root_dist_aux r hor hsc).2.2.2

/-- **Root distance lemma (`lem:cactus-root`)**: in every strong orientation of `B_r`, the
suprema of directed distances to and from `none` both equal `r * (r + 1)`. -/
theorem cactusBlock_strong_orientation_root_dist (r : ℕ) {D : Digraph (BVert r)}
    (hor : D.IsOrientationOf (cactusBlock r)) (hsc : D.IsStronglyConnected) :
    (⨆ x : BVert r, D.dist x none) = r * (r + 1) ∧
      (⨆ x : BVert r, D.dist none x) = r * (r + 1) := by
  obtain ⟨hto_le, hfrom_le, ⟨x_to, hx_to⟩, ⟨x_from, hx_from⟩⟩ :=
    cactusBlock_strong_orientation_root_dist_aux r hor hsc
  have hbdd_to : BddAbove (Set.range fun x : BVert r ↦ D.dist x none) :=
    ⟨aSeq r, by rintro _ ⟨x, rfl⟩; exact hto_le x⟩
  have hbdd_from : BddAbove (Set.range fun x : BVert r ↦ D.dist none x) :=
    ⟨aSeq r, by rintro _ ⟨x, rfl⟩; exact hfrom_le x⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [← aSeq_def r]; exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hto_le x)
  · rw [← aSeq_def r, ← hx_to]; exact le_csSup hbdd_to ⟨x_to, rfl⟩
  · rw [← aSeq_def r]
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hfrom_le x)
  · rw [← aSeq_def r, ← hx_from]; exact le_csSup hbdd_from ⟨x_from, rfl⟩

/-- `Finset.univ.sup` form of Lemma `lem:cactus-root`. -/
theorem cactusBlock_strong_orientation_root_sup (r : ℕ) {D : Digraph (BVert r)}
    (hor : D.IsOrientationOf (cactusBlock r)) (hsc : D.IsStronglyConnected) :
    Finset.univ.sup (fun x : BVert r ↦ D.dist x none) = r * (r + 1) ∧
      Finset.univ.sup (fun x : BVert r ↦ D.dist none x) = r * (r + 1) := by
  obtain ⟨hto_le, hfrom_le, ⟨x_to, hx_to⟩, ⟨x_from, hx_from⟩⟩ :=
    cactusBlock_strong_orientation_root_dist_aux r hor hsc
  simp only [← aSeq_def r]
  refine ⟨le_antisymm (Finset.sup_le fun x _ ↦ hto_le x) ?_,
    le_antisymm (Finset.sup_le fun x _ ↦ hfrom_le x) ?_⟩
  · rw [← hx_to]
    exact Finset.le_sup (f := fun x : BVert r ↦ D.dist x none) (Finset.mem_univ x_to)
  · rw [← hx_from]
    exact Finset.le_sup (f := fun x : BVert r ↦ D.dist none x) (Finset.mem_univ x_from)

/-- `Digraph.ecc` form of Lemma `lem:cactus-root`. -/
theorem cactusBlock_strong_orientation_root_ecc (r : ℕ) {D : Digraph (BVert r)}
    (hor : D.IsOrientationOf (cactusBlock r)) (hsc : D.IsStronglyConnected) :
    D.ecc (none : BVert r) = r * (r + 1) := by
  rw [hsc.ecc_eq_sup]
  exact (cactusBlock_strong_orientation_root_sup r hor hsc).2

end CactusRootLemma

end Papers.arxiv_2610_04660

end
