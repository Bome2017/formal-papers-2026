module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Contained Plotkin–Rao–Smith Balanced Separators for $K_r$-Minor-Free Graphs

This module gives an elementary, self-contained proof (under standard Lean axioms, with zero
external `megatheorem`s) of sublinear balanced separators for finite $K_r$-minor-free graphs via
the Plotkin–Rao–Smith (SODA 1994) shallow-BFS / clique-minor method:

- `IsBalancedSep G S`: every connected component of `G.induce (S : Set V)ᶜ` has at most
  `2 * Fintype.card V / 3` vertices.
- `exists_finset_isBalancedSep_of_not_isMinor`: every finite $K_r$-minor-free graph `G` on `V`
  admits a balanced separator `S : Finset V` with
  `(#S : ℝ) ≤ 65 * r^2 * √|V| * √√|V|`.
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph

public section

/-- A vertex subset `S : Finset V` is a balanced separator of `G` if every connected component of
`G.induce (S : Set V)ᶜ` has cardinality at most `2 * Fintype.card V / 3`. -/
@[expose] def IsBalancedSep {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ C : (G.induce (S : Set V)ᶜ).ConnectedComponent,
    (Nat.card C.supp : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3

private def liftInducedWalk {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {a b : A} (p : (G.induce A).Walk a b) (hp : ∀ z ∈ p.support, z.1 ∈ B) :
    (G.induce B).Walk ⟨a.1, hp a p.start_mem_support⟩ ⟨b.1, hp b p.end_mem_support⟩ :=
  match a, b, p with
  | _, _, .nil => .nil
  | a, _, .cons (v := v) hadj p' =>
      have hadjB : (G.induce B).Adj ⟨a.1, hp a (List.mem_cons_self ..)⟩
          ⟨v.1, hp v (List.mem_cons_of_mem _ p'.start_mem_support)⟩ := hadj
      .cons hadjB (liftInducedWalk p' fun z hz => hp z (List.mem_cons_of_mem _ hz))

private theorem bernoulli_real {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, 1 + (k : ℝ) * x ≤ (1 + x) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := bernoulli_real hx k
      have h1 : 0 ≤ (k : ℝ) * x * x := by positivity
      calc
        1 + ((k + 1 : ℕ) : ℝ) * x = 1 + (k : ℝ) * x + x := by push_cast; ring
        _ ≤ (1 + (k : ℝ) * x) * (1 + x) := by nlinarith
        _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + x) ^ (k + 1) := (pow_succ _ _).symm

private theorem clog_add_one_le_sixteen_fourth_root {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 (n + 1) : ℝ) + 1 ≤ 16 * Real.sqrt (Real.sqrt (n : ℝ)) := by
  set k := Nat.clog 2 (n + 1)
  have hq1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2
  by_cases hk : k ≤ 15
  · have hkr : (k : ℝ) + 1 ≤ 16 := by exact_mod_cast (by omega : k + 1 ≤ 16)
    linarith
  · push Not at hk
    have hpow_le : 2 ^ (k - 1) ≤ n := by
      have hlt : 2 ^ (k - 1) < n + 1 := by
        have hpos : 0 < k := by omega
        have hlt_clog : k - 1 < Nat.clog 2 (n + 1) := by omega
        exact (Nat.lt_clog_iff_pow_lt (by omega)).mp hlt_clog
      omega
    have hpoly : ∀ m : ℕ, 16 ≤ m → (m + 1) ^ 4 ≤ 16 ^ 4 * 2 ^ (m - 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
          have hstep : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
            have h1 : (m + 2) ^ 4 = (m + 1) ^ 4 + 4 * (m + 1) ^ 3 + 6 * (m + 1) ^ 2 +
                4 * (m + 1) + 1 := by ring
            have h2 : 4 * (m + 1) ^ 3 + 6 * (m + 1) ^ 2 + 4 * (m + 1) + 1 ≤ (m + 1) ^ 4 := by
              have hm1 : 17 ≤ m + 1 := by omega
              have hsq : 17 * (m + 1) ≤ (m + 1) ^ 2 := by nlinarith
              have hcb : 17 * (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by nlinarith
              have hqd : 17 * (m + 1) ^ 3 ≤ (m + 1) ^ 4 := by nlinarith
              nlinarith
            omega
          have hexp : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hexp, pow_succ]
          calc
            (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := hstep
            _ ≤ 2 * (16 ^ 4 * 2 ^ (m - 1)) := Nat.mul_le_mul_left 2 ih
            _ = 16 ^ 4 * (2 ^ (m - 1) * 2) := by ring
    have hnat : (k + 1) ^ 4 ≤ 16 ^ 4 * n :=
      (hpoly k (by omega)).trans (Nat.mul_le_mul_left _ hpow_le)
    have hreal : ((k : ℝ) + 1) ^ 4 ≤ (16 : ℝ) ^ 4 * (n : ℝ) := by exact_mod_cast hnat
    have hsq1 : ((k : ℝ) + 1) ^ 2 ≤ (16 : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
      have h1 : (((k : ℝ) + 1) ^ 2) ^ 2 ≤ ((16 : ℝ) ^ 2 * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      exact le_of_sq_le_sq h1 (by positivity)
    have hsq2 : ((k : ℝ) + 1) ^ 2 ≤ (16 * Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; linarith
    exact le_of_sq_le_sq hsq2 (by positivity)

/-! ### 1. BFS Balls and Shortest Paths Inside a Vertex Subset -/

private def bfsBall {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) (w : V) : ℕ → Finset V
  | 0 => {w}
  | k + 1 => bfsBall G B w k ∪ B.filter fun u => ∃ v ∈ bfsBall G B w k, G.Adj v u

private theorem mem_bfsBall_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) (w : V) : w ∈ bfsBall G B w 0 :=
  mem_singleton_self w

private theorem bfsBall_subset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} {w : V} (hw : w ∈ B) :
    ∀ k : ℕ, bfsBall G B w k ⊆ B
  | 0 => singleton_subset_iff.mpr hw
  | k + 1 => union_subset (bfsBall_subset G hw k) (filter_subset _ B)

private theorem bfsBall_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) (w : V) (k : ℕ) :
    bfsBall G B w k ⊆ bfsBall G B w (k + 1) :=
  subset_union_left

private theorem bfsBall_adj_mem_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} {w : V} {k : ℕ} {u v : V}
    (hu : u ∈ bfsBall G B w k) (hv : v ∈ B) (hadj : G.Adj u v) :
    v ∈ bfsBall G B w (k + 1) :=
  mem_union_right _ (mem_filter.mpr ⟨hv, u, hu, hadj⟩)

private theorem exists_walk_of_mem_bfsBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} {w : V} (hw : w ∈ B) :
    ∀ (k : ℕ) {u : V}, u ∈ bfsBall G B w k →
      ∃ (huB : u ∈ B) (p : (G.induce (B : Set V)).Walk ⟨w, hw⟩ ⟨u, huB⟩), p.length ≤ k
  | 0, u, hu => by
      have heq : u = w := mem_singleton.mp hu
      subst heq
      exact ⟨hw, SimpleGraph.Walk.nil, le_rfl⟩
  | k + 1, u, hu => by
      rcases mem_union.mp hu with hprev | hnew
      · obtain ⟨huB, p, hp⟩ := exists_walk_of_mem_bfsBall G hw k hprev
        exact ⟨huB, p, hp.trans (Nat.le_succ k)⟩
      · obtain ⟨huB, v, hv, hadj⟩ := mem_filter.mp hnew
        obtain ⟨hvB, p, hp⟩ := exists_walk_of_mem_bfsBall G hw k hv
        refine ⟨huB, p.concat (show (G.induce (B : Set V)).Adj ⟨v, hvB⟩ ⟨u, huB⟩ from hadj), ?_⟩
        rw [SimpleGraph.Walk.length_concat]; omega

/-! ### 2. Separator State Invariant and Inductive Step (Plotkin–Rao–Smith) -/

private structure SepState {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r D ℓ : ℕ) where
  X : Finset V
  B : Finset V
  p : ℕ
  Z : Fin p → Finset V
  disj_XB : Disjoint X B
  Z_nonempty : ∀ i, (Z i).Nonempty
  Z_conn : ∀ i, (G.induce (Z i : Set V)).Connected
  Z_size : ∀ i, #(Z i) ≤ 2 * r * D
  Z_disj : Pairwise fun i j => Disjoint (Z i) (Z j)
  Z_disj_X : ∀ i, Disjoint (Z i) X
  Z_disj_B : ∀ i, Disjoint (Z i) B
  Z_adj : ∀ i j, i ≠ j → ∃ x ∈ Z i, ∃ y ∈ Z j, G.Adj x y
  Z_touch_B : ∀ i, ∃ x ∈ Z i, ∃ y ∈ B, G.Adj x y
  B_conn : (G.induce (B : Set V)).Connected
  B_heavy : 2 * (Fintype.card V : ℝ) / 3 < (#B : ℝ)
  B_isol : ∀ u ∈ B, ∀ v : V, G.Adj u v → v ∈ B ∨ v ∈ X ∨ ∃ i, v ∈ Z i
  X_bound : (#X : ℝ) ≤ (#(univ \ (X ∪ univ.biUnion Z ∪ B)) : ℝ) / (ℓ : ℝ)

private theorem SepState.p_lt_r {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r D ℓ : ℕ} (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G)
    (st : SepState G r D ℓ) : st.p < r := by
  by_contra hge
  push Not at hge
  apply hfree
  refine ⟨fun i : Fin r => (st.Z ⟨i.1, lt_of_lt_of_le i.2 hge⟩ : Set V), ?_, ?_, ?_, ?_⟩
  · intro i; exact Finset.coe_nonempty.mpr (st.Z_nonempty _)
  · intro i; exact st.Z_conn _
  · intro i j hne
    have hne' : (⟨i.1, lt_of_lt_of_le i.2 hge⟩ : Fin st.p) ≠ ⟨j.1, lt_of_lt_of_le j.2 hge⟩ :=
      fun h => hne (Fin.ext (congrArg (Fin.val : Fin st.p → ℕ) h))
    exact Finset.disjoint_coe.mpr (st.Z_disj hne')
  · intro i j hadj
    have hne : i ≠ j := hadj
    have hne' : (⟨i.1, lt_of_lt_of_le i.2 hge⟩ : Fin st.p) ≠ ⟨j.1, lt_of_lt_of_le j.2 hge⟩ :=
      fun h => hne (Fin.ext (congrArg (Fin.val : Fin st.p → ℕ) h))
    obtain ⟨x, hx, y, hy, hxy⟩ := st.Z_adj _ _ hne'
    exact ⟨x, hx, y, hy, hxy⟩

/-- Helper: given a vertex set `A` containing `st.X ∪ ⋃ st.Z` and a connected component `K` of
`G \ A` with `> 2n/3` vertices, `K` must lie strictly inside `st.B \ A`. -/
private theorem heavy_component_subset_B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r D ℓ : ℕ} (st : SepState G r D ℓ)
    (A : Finset V) (hA_sub : st.X ∪ univ.biUnion st.Z ⊆ A)
    (K : (G.induce (A : Set V)ᶜ).ConnectedComponent)
    (hK_heavy : 2 * (Fintype.card V : ℝ) / 3 < (Nat.card K.supp : ℝ)) :
    ∃ B' : Finset V,
      (∀ v, v ∈ B' ↔ ∃ hv : v ∉ A, (G.induce (A : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ = K) ∧
      B' ⊆ st.B \ A ∧ #B' = Nat.card K.supp := by
  classical
  let B' : Finset V := univ.filter fun v =>
    ∃ hv : v ∉ A, (G.induce (A : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ = K
  have hB'_mem : ∀ v, v ∈ B' ↔
      ∃ hv : v ∉ A, (G.induce (A : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ = K := fun v => by
    simp [B']
  have hcard_eq : #B' = Nat.card K.supp := by
    have hbij : B' ≃ K.supp :=
      { toFun := fun x =>
          have hx := (hB'_mem x.1).mp x.2
          ⟨⟨x.1, hx.choose⟩, hx.choose_spec⟩
        invFun := fun y =>
          ⟨y.1.1, (hB'_mem y.1.1).mpr ⟨y.1.2, y.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    rw [← Fintype.card_coe, Fintype.card_congr hbij, Nat.card_eq_fintype_card]
  refine ⟨B', hB'_mem, ?_, hcard_eq⟩
  have hinter : (B' ∩ st.B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint B' st.B := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : #B' + #st.B ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
    have hleR : (#B' : ℝ) + (#st.B : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hle
    rw [hcard_eq] at hleR
    linarith [st.B_heavy]
  obtain ⟨v₀, hv₀⟩ := hinter
  have hv₀B' := (mem_inter.mp hv₀).1
  have hv₀B := (mem_inter.mp hv₀).2
  rcases (hB'_mem v₀).mp hv₀B' with ⟨hv₀A, hv₀K⟩
  let Ac : Set V := (A : Set V)ᶜ
  have hwalk_stay : ∀ (x y : Ac),
      (G.induce Ac).Reachable x y → x.1 ∈ st.B → y.1 ∈ st.B := by
    intro x y hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih =>
        intro haB
        have hb_or := st.B_isol a.1 haB b.1 hab
        have hbNotA : b.1 ∉ A := b.2
        have hbB : b.1 ∈ st.B := by
          rcases hb_or with h1 | h2 | ⟨i, h3⟩
          · exact h1
          · exact False.elim (hbNotA (hA_sub (mem_union_left _ h2)))
          · exact False.elim
              (hbNotA (hA_sub (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, h3⟩))))
        exact ih hbB
  intro u hu
  rcases (hB'_mem u).mp hu with ⟨huA, huK⟩
  have hreach : (G.induce (A : Set V)ᶜ).Reachable ⟨v₀, hv₀A⟩ ⟨u, huA⟩ :=
    SimpleGraph.ConnectedComponent.eq.mp (hv₀K.trans huK.symm)
  exact mem_sdiff.mpr ⟨hwalk_stay ⟨v₀, hv₀A⟩ ⟨u, huA⟩ hreach hv₀B, huA⟩

/-- Filter a family of branch sets `Z' : Fin p' → Finset V` to keep only those touching `B'`. -/
private theorem step_transition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r D ℓ : ℕ}
    (X' : Finset V) (p' : ℕ) (Z' : Fin p' → Finset V)
    (hZ_ne : ∀ i, (Z' i).Nonempty)
    (hZ_conn : ∀ i, (G.induce (Z' i : Set V)).Connected)
    (hZ_size : ∀ i, #(Z' i) ≤ 2 * r * D)
    (hZ_disj : Pairwise fun i j => Disjoint (Z' i) (Z' j))
    (hZ_disj_X : ∀ i, Disjoint (Z' i) X')
    (hZ_adj : ∀ i j, i ≠ j → ∃ x ∈ Z' i, ∃ y ∈ Z' j, G.Adj x y)
    (B' : Finset V)
    (hB'_conn : (G.induce (B' : Set V)).Connected)
    (hB'_heavy : 2 * (Fintype.card V : ℝ) / 3 < (#B' : ℝ))
    (hB'_disj_A' : Disjoint B' (X' ∪ univ.biUnion Z'))
    (hB'_isol : ∀ u ∈ B', ∀ v : V, G.Adj u v → v ∈ B' ∨ v ∈ X' ∨ ∃ i, v ∈ Z' i)
    (hX'_bound : (#X' : ℝ) ≤ (#(univ \ ((X' ∪ univ.biUnion Z') ∪ B')) : ℝ) / (ℓ : ℝ)) :
    ∃ st' : SepState G r D ℓ, st'.B = B' := by
  classical
  let keep : Finset (Fin p') := univ.filter fun i => ∃ x ∈ Z' i, ∃ y ∈ B', G.Adj x y
  let e : Fin #keep ≃ keep := keep.equivFin.symm
  let Z'' : Fin #keep → Finset V := fun j => Z' (e j).1
  have he_inj : Function.Injective (fun j => (e j).1) := fun j₁ j₂ h =>
    e.injective (Subtype.ext h)
  have hsub_A : X' ∪ univ.biUnion Z'' ⊆ X' ∪ univ.biUnion Z' := by
    intro v hv
    rcases mem_union.mp hv with h1 | h2
    · exact mem_union_left _ h1
    · rcases mem_biUnion.mp h2 with ⟨j, _, hj⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨(e j).1, mem_univ _, hj⟩)
  refine ⟨{
    X := X'
    B := B'
    p := #keep
    Z := Z''
    disj_XB := (Finset.disjoint_union_right.mp hB'_disj_A').1.symm
    Z_nonempty := fun j => hZ_ne _
    Z_conn := fun j => hZ_conn _
    Z_size := fun j => hZ_size _
    Z_disj := fun j₁ j₂ hne => hZ_disj (fun h => hne (he_inj h))
    Z_disj_X := fun j => hZ_disj_X _
    Z_disj_B := fun j => by
      have hdisj_biU := (Finset.disjoint_union_right.mp hB'_disj_A').2
      exact (Finset.disjoint_left.mpr fun v hvB hvZ =>
        Finset.disjoint_left.mp hdisj_biU hvB (mem_biUnion.mpr ⟨(e j).1, mem_univ _, hvZ⟩)).symm
    Z_adj := fun j₁ j₂ hne => hZ_adj _ _ (fun h => hne (he_inj h))
    Z_touch_B := fun j => (mem_filter.mp (e j).2).2
    B_conn := hB'_conn
    B_heavy := hB'_heavy
    B_isol := fun u hu v hadj => by
      rcases hB'_isol u hu v hadj with h1 | h2 | ⟨i, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · have hi_keep : i ∈ keep := mem_filter.mpr ⟨mem_univ i, v, h3, u, hu, hadj.symm⟩
        let j := e.symm ⟨i, hi_keep⟩
        have hj : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi_keep⟩)
        exact Or.inr (Or.inr ⟨j, by simpa [Z'', hj] using h3⟩)
    X_bound := by
      refine hX'_bound.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have hsub_W : univ \ ((X' ∪ univ.biUnion Z') ∪ B') ⊆
          univ \ ((X' ∪ univ.biUnion Z'') ∪ B') := by
        intro v hv
        rw [mem_sdiff] at hv ⊢
        refine ⟨hv.1, fun hmem => hv.2 ?_⟩
        rcases mem_union.mp hmem with hA | hB
        · exact mem_union_left _ (hsub_A hA)
        · exact mem_union_right _ hB
      exact_mod_cast Finset.card_le_card hsub_W
  }, rfl⟩

private theorem add_branch_set_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r D ℓ : ℕ} (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G)
    (st : SepState G r D ℓ) (C : Finset V)
    (hC_sub : C ⊆ st.B) (hC_ne : C.Nonempty)
    (hC_conn : (G.induce (C : Set V)).Connected) (hC_size : #C ≤ 2 * r * D)
    (hC_touch : ∀ i : Fin st.p, ∃ x ∈ st.Z i, ∃ y ∈ C, G.Adj x y) :
    (∃ S : Finset V, IsBalancedSep G S ∧
      (#S : ℝ) ≤ (Fintype.card V : ℝ) / (ℓ : ℝ) + 2 * (r : ℝ) ^ 2 * (D : ℝ)) ∨
    (∃ st' : SepState G r D ℓ, #st'.B < #st.B) := by
  classical
  let Z' : Fin (st.p + 1) → Finset V := Fin.snoc st.Z C
  have hZ'_ne : ∀ i, (Z' i).Nonempty :=
    Fin.lastCases (by simpa [Z'] using hC_ne) (fun i => by simpa [Z'] using st.Z_nonempty i)
  have hZ'_conn : ∀ i, (G.induce (Z' i : Set V)).Connected :=
    Fin.lastCases
      (by
        have h : Z' (Fin.last st.p) = C := by simp [Z']
        rw [h]; exact hC_conn)
      (fun i => by
        have h : Z' i.castSucc = st.Z i := by simp [Z']
        rw [h]; exact st.Z_conn i)
  have hZ'_size : ∀ i, #(Z' i) ≤ 2 * r * D :=
    Fin.lastCases (by simpa [Z'] using hC_size) (fun i => by simpa [Z'] using st.Z_size i)
  have hZ'_disj : Pairwise fun i j => Disjoint (Z' i) (Z' j) := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
      simpa [Z'] using (Finset.disjoint_of_subset_right hC_sub (st.Z_disj_B j')).symm
    · refine Fin.lastCases (fun _ => ?_) (fun j' hne' => ?_) j
      · simpa [Z'] using Finset.disjoint_of_subset_right hC_sub (st.Z_disj_B i')
      · have hne'' : i' ≠ j' := fun h => hne' (by rw [h])
        simpa [Z'] using st.Z_disj hne''
  have hZ'_disj_X : ∀ i, Disjoint (Z' i) st.X :=
    Fin.lastCases
      (by simpa [Z'] using (Finset.disjoint_of_subset_right hC_sub st.disj_XB).symm)
      (fun i => by simpa [Z'] using st.Z_disj_X i)
  have hZ'_adj : ∀ i j, i ≠ j → ∃ x ∈ Z' i, ∃ y ∈ Z' j, G.Adj x y := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
      obtain ⟨x, hx, y, hy, hxy⟩ := hC_touch j'
      exact ⟨y, by simpa [Z'] using hy, x, by simpa [Z'] using hx, hxy.symm⟩
    · refine Fin.lastCases (fun _ => ?_) (fun j' hne' => ?_) j
      · obtain ⟨x, hx, y, hy, hxy⟩ := hC_touch i'
        exact ⟨x, by simpa [Z'] using hx, y, by simpa [Z'] using hy, hxy⟩
      · have hne'' : i' ≠ j' := fun h => hne' (by rw [h])
        simpa [Z'] using st.Z_adj i' j' hne''
  -- `st.p + 1 ≤ r` (actually `< r` since `Z'` is a `K_{p+1}`-minor model!)
  have hp1_lt_r : st.p + 1 < r := by
    by_contra hge
    push Not at hge
    apply hfree
    refine ⟨fun i : Fin r => (Z' ⟨i.1, lt_of_lt_of_le i.2 hge⟩ : Set V),
      fun i => Finset.coe_nonempty.mpr (hZ'_ne _),
      fun i => hZ'_conn _,
      fun i j hne =>
        Finset.disjoint_coe.mpr
          (hZ'_disj fun h => hne (Fin.ext (congrArg (Fin.val : Fin (st.p + 1) → ℕ) h))),
      fun i j hadj => by
        obtain ⟨x, hx, y, hy, hxy⟩ :=
          hZ'_adj ⟨i.1, lt_of_lt_of_le i.2 hge⟩ ⟨j.1, lt_of_lt_of_le j.2 hge⟩
            (fun h => hadj (Fin.ext (congrArg (Fin.val : Fin (st.p + 1) → ℕ) h)))
        exact ⟨x, hx, y, hy, hxy⟩⟩
  let A' : Finset V := st.X ∪ univ.biUnion Z'
  have hA_sub_A' : st.X ∪ univ.biUnion st.Z ⊆ A' := by
    intro v hv
    rcases mem_union.mp hv with h1 | h2
    · exact mem_union_left _ h1
    · rcases mem_biUnion.mp h2 with ⟨i, _, hi⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i.castSucc, mem_univ _, by simpa [Z'] using hi⟩)
  by_cases hbal : IsBalancedSep G A'
  · left
    refine ⟨A', hbal, ?_⟩
    have hcard_A' : #A' ≤ #st.X + ∑ i : Fin (st.p + 1), #(Z' i) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hcard_A'R : (#A' : ℝ) ≤ (#st.X : ℝ) + ∑ i : Fin (st.p + 1), (#(Z' i) : ℝ) := by
      exact_mod_cast hcard_A'
    have hX_le : (#st.X : ℝ) ≤ (Fintype.card V : ℝ) / (ℓ : ℝ) :=
      st.X_bound.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity))
    have hZ_sum : ∑ i : Fin (st.p + 1), (#(Z' i) : ℝ) ≤ 2 * (r : ℝ) ^ 2 * (D : ℝ) := by
      calc
        ∑ i : Fin (st.p + 1), (#(Z' i) : ℝ)
            ≤ ∑ _i : Fin (st.p + 1), (2 * (r : ℝ) * (D : ℝ)) :=
              Finset.sum_le_sum fun i _ => by exact_mod_cast hZ'_size i
        _ = ((st.p + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (D : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (r : ℝ) * (2 * (r : ℝ) * (D : ℝ)) := by
              have hpR : ((st.p + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_of_lt hp1_lt_r
              exact mul_le_mul_of_nonneg_right hpR (by positivity)
        _ = 2 * (r : ℝ) ^ 2 * (D : ℝ) := by ring
    linarith
  · right
    unfold IsBalancedSep at hbal
    push Not at hbal
    obtain ⟨K, hK_heavy⟩ := hbal
    obtain ⟨B', hB'_mem, hB'_sub, hB'_card⟩ := heavy_component_subset_B st A' hA_sub_A' K hK_heavy
    have hB'_heavy : 2 * (Fintype.card V : ℝ) / 3 < (#B' : ℝ) := by rw [hB'_card]; exact hK_heavy
    have hB'_conn : (G.induce (B' : Set V)).Connected := by
      have hne_B' : B'.Nonempty := by
        have hpos : (0 : ℝ) < (#B' : ℝ) := lt_of_le_of_lt (by positivity) hB'_heavy
        exact Finset.card_pos.mp (by exact_mod_cast hpos)
      obtain ⟨v₀, hv₀⟩ := hne_B'
      have : Nonempty (B' : Set V) := ⟨⟨v₀, hv₀⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ => ?_⟩
      rcases (hB'_mem u).mp hu with ⟨huA, huK⟩
      rcases (hB'_mem w).mp hw with ⟨hwA, hwK⟩
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (huK.trans hwK.symm)
      have hsupp : ∀ z ∈ p.support, z.1 ∈ B' := by
        intro z hz
        have hreach : (G.induce (A' : Set V)ᶜ).Reachable ⟨u, huA⟩ z :=
          ⟨p.takeUntil z hz⟩
        exact (hB'_mem z.1).mpr ⟨z.2,
          (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm.trans huK⟩
      exact ⟨liftInducedWalk p hsupp⟩
    have hB'_disj_A' : Disjoint B' A' := by
      rw [Finset.disjoint_left]
      intro v hvB' hvA'
      exact (mem_sdiff.mp (hB'_sub hvB')).2 hvA'
    have hB'_isol : ∀ u ∈ B', ∀ v : V, G.Adj u v → v ∈ B' ∨ v ∈ st.X ∨ ∃ i, v ∈ Z' i := by
      intro u hu v hadj
      by_cases hvA : v ∈ A'
      · rcases mem_union.mp hvA with hX | hZ
        · exact Or.inr (Or.inl hX)
        · rcases mem_biUnion.mp hZ with ⟨i, _, hi⟩
          exact Or.inr (Or.inr ⟨i, hi⟩)
      · left
        rcases (hB'_mem u).mp hu with ⟨huA, huK⟩
        have hadj' : (G.induce (A' : Set V)ᶜ).Adj ⟨u, huA⟩ ⟨v, hvA⟩ := hadj
        exact (hB'_mem v).mpr ⟨hvA,
          (SimpleGraph.ConnectedComponent.eq.mpr hadj'.reachable).symm.trans huK⟩
    have hX_bound' : (#st.X : ℝ) ≤ (#(univ \ (A' ∪ B')) : ℝ) / (ℓ : ℝ) := by
      refine st.X_bound.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have hsub_W : univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B) ⊆ univ \ (A' ∪ B') := by
        intro v hv
        rw [mem_sdiff] at hv ⊢
        refine ⟨hv.1, fun hmem => hv.2 ?_⟩
        rcases mem_union.mp hmem with hA' | hB'
        · rcases mem_union.mp hA' with hX | hZ'
          · exact mem_union_left _ (mem_union_left _ hX)
          · rcases mem_biUnion.mp hZ' with ⟨i, _, hi⟩
            refine Fin.lastCases (fun h => ?_) (fun i' h => ?_) i hi
            · exact mem_union_right _ (hC_sub (by simpa [Z'] using h))
            · exact mem_union_left _
                (mem_union_right _ (mem_biUnion.mpr ⟨i', mem_univ _, by simpa [Z'] using h⟩))
        · exact mem_union_right _ (mem_sdiff.mp (hB'_sub hB')).1
      exact_mod_cast Finset.card_le_card hsub_W
    obtain ⟨st', hst'B⟩ := step_transition st.X (st.p + 1) Z' hZ'_ne hZ'_conn hZ'_size hZ'_disj
      hZ'_disj_X hZ'_adj B' hB'_conn hB'_heavy hB'_disj_A' hB'_isol hX_bound'
    refine ⟨st', ?_⟩
    rw [hst'B]
    obtain ⟨c, hcC⟩ := hC_ne
    have hcA' : c ∈ A' :=
      mem_union_right _ (mem_biUnion.mpr ⟨Fin.last st.p, mem_univ _, by simpa [Z'] using hcC⟩)
    have hssub : B' ⊂ st.B := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv => (mem_sdiff.mp (hB'_sub hv)).1, fun heq => ?_⟩
      have hcB' : c ∈ B' := heq.symm ▸ hC_sub hcC
      exact (mem_sdiff.mp (hB'_sub hcB')).2 hcA'
    exact Finset.card_lt_card hssub

private theorem sepState_induction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    {r D ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hD_grow : (Fintype.card V : ℝ) < (1 + 1 / (ℓ : ℝ)) ^ D)
    (hD1 : 1 ≤ D) (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G) :
    ∀ (m : ℕ) (st : SepState G r D ℓ), #st.B ≤ m →
      ∃ S : Finset V, IsBalancedSep G S ∧
        (#S : ℝ) ≤ (Fintype.card V : ℝ) / (ℓ : ℝ) + 2 * (r : ℝ) ^ 2 * (D : ℝ) := by
  classical
  intro m
  induction m with
  | zero =>
      intro st hB0
      have h0 : #st.B = 0 := Nat.eq_zero_of_le_zero hB0
      have hpos := st.B_heavy
      rw [h0] at hpos
      have : (0 : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 := by positivity
      linarith
  | succ m ih =>
      intro st hBm
      have hpr : st.p < r := st.p_lt_r hfree
      by_cases hp0 : st.p = 0
      · -- Pick any vertex `v₀ ∈ st.B` and add `C = {v₀}` as the first branch set
        have hBne : st.B.Nonempty := by
          have hpos : (0 : ℝ) < (#st.B : ℝ) := lt_of_le_of_lt (by positivity) st.B_heavy
          exact Finset.card_pos.mp (by exact_mod_cast hpos)
        obtain ⟨v₀, hv₀⟩ := hBne
        have hC_conn : (G.induce (({v₀} : Finset V) : Set V)).Connected := by
          have : Nonempty (({v₀} : Finset V) : Set V) := ⟨⟨v₀, mem_singleton_self v₀⟩⟩
          refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
          have ha' : a = v₀ := mem_singleton.mp ha
          have hb' : b = v₀ := mem_singleton.mp hb
          subst ha' hb'; exact SimpleGraph.Reachable.refl _
        have hC_size : #({v₀} : Finset V) ≤ 2 * r * D := by
          rw [Finset.card_singleton]
          have hr1 : 1 ≤ r := by omega
          have hmul : 1 ≤ r * D := Nat.mul_pos hr1 hD1
          have hassoc : 2 * r * D = 2 * (r * D) := by ring
          omega
        have hC_touch : ∀ i : Fin st.p, ∃ x ∈ st.Z i, ∃ y ∈ ({v₀} : Finset V), G.Adj x y :=
          fun i => (Nat.not_lt_zero i.1 (hp0 ▸ i.2)).elim
        rcases add_branch_set_step hfree st {v₀} (singleton_subset_iff.mpr hv₀)
            (singleton_nonempty v₀) hC_conn hC_size hC_touch with hdone | ⟨st', hlt⟩
        · exact hdone
        · exact ih st' (by omega)
      · -- `st.p ≥ 1`: pick `w i ∈ st.B` adjacent to `st.Z i` for each `i : Fin st.p`
        let w : Fin st.p → V := fun i => (st.Z_touch_B i).choose_spec.2.choose
        have hwB : ∀ i, w i ∈ st.B := fun i => (st.Z_touch_B i).choose_spec.2.choose_spec.1
        have hw_adj : ∀ i, ∃ x ∈ st.Z i, G.Adj x (w i) := fun i =>
          ⟨(st.Z_touch_B i).choose, (st.Z_touch_B i).choose_spec.1,
            (st.Z_touch_B i).choose_spec.2.choose_spec.2⟩
        -- Check whether some `(i, k)` (`k < D`) gives a low-expansion BFS cut inside `st.B`
        by_cases hcut : ∃ (i : Fin st.p) (k : ℕ), k < D ∧
            (#(bfsBall G st.B (w i) k) : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 ∧
            (#(bfsBall G st.B (w i) (k + 1) \ bfsBall G st.B (w i) k) : ℝ) ≤
              (#(bfsBall G st.B (w i) k) : ℝ) / (ℓ : ℝ)
        · -- Subcase A: add the BFS layer `N_cut` to `st.X` and cut off `bfsBall G st.B (w i) k`
          obtain ⟨i, k, _, hball_le, hlayer_le⟩ := hcut
          let ball := bfsBall G st.B (w i) k
          let layer := bfsBall G st.B (w i) (k + 1) \ ball
          have hball_sub : ball ⊆ st.B := bfsBall_subset G (hwB i) k
          have hlayer_sub : layer ⊆ st.B := sdiff_subset.trans (bfsBall_subset G (hwB i) (k + 1))
          let X' : Finset V := st.X ∪ layer
          let A' : Finset V := X' ∪ univ.biUnion st.Z
          have hA_sub_A' : st.X ∪ univ.biUnion st.Z ⊆ A' := by
            intro v hv
            rcases mem_union.mp hv with h1 | h2
            · exact mem_union_left _ (mem_union_left _ h1)
            · exact mem_union_right _ h2
          have hX'_le_Wball : (#X' : ℝ) ≤
              (#(univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B)) : ℝ) / (ℓ : ℝ) +
              (#ball : ℝ) / (ℓ : ℝ) := by
            have h1 : (#X' : ℝ) ≤ (#st.X : ℝ) + (#layer : ℝ) := by
              exact_mod_cast Finset.card_union_le st.X layer
            linarith [st.X_bound]
          have hdisj_W_ball : Disjoint (univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B)) ball := by
            rw [Finset.disjoint_left]; intro v hvW hvball
            exact (mem_sdiff.mp hvW).2 (mem_union_right _ (hball_sub hvball))
          have hWball_card : #(univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B)) + #ball ≤
              Fintype.card V := by
            rw [← Finset.card_union_of_disjoint hdisj_W_ball]; exact Finset.card_le_univ _
          by_cases hbal : IsBalancedSep G A'
          · refine ⟨A', hbal, ?_⟩
            have hcard_A' : (#A' : ℝ) ≤ (#X' : ℝ) + ∑ j : Fin st.p, (#(st.Z j) : ℝ) := by
              have hnat : #A' ≤ #X' + ∑ j : Fin st.p, #(st.Z j) :=
                (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
              exact_mod_cast hnat
            have hX'_ub : (#X' : ℝ) ≤ (Fintype.card V : ℝ) / (ℓ : ℝ) := by
              have hsumR : (#(univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B)) : ℝ) + (#ball : ℝ) ≤
                  (Fintype.card V : ℝ) := by exact_mod_cast hWball_card
              have hdiv : (#(univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B)) : ℝ) / (ℓ : ℝ) +
                  (#ball : ℝ) / (ℓ : ℝ) ≤ (Fintype.card V : ℝ) / (ℓ : ℝ) := by
                rw [← add_div]; exact div_le_div_of_nonneg_right hsumR (by positivity)
              linarith
            have hZ_sum : ∑ j : Fin st.p, (#(st.Z j) : ℝ) ≤ 2 * (r : ℝ) ^ 2 * (D : ℝ) := by
              calc
                ∑ j : Fin st.p, (#(st.Z j) : ℝ)
                    ≤ ∑ _j : Fin st.p, (2 * (r : ℝ) * (D : ℝ)) :=
                      Finset.sum_le_sum fun j _ => by exact_mod_cast st.Z_size j
                _ = (st.p : ℝ) * (2 * (r : ℝ) * (D : ℝ)) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ ≤ (r : ℝ) * (2 * (r : ℝ) * (D : ℝ)) := by
                      have hpR : (st.p : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_of_lt hpr
                      exact mul_le_mul_of_nonneg_right hpR (by positivity)
                _ = 2 * (r : ℝ) ^ 2 * (D : ℝ) := by ring
            linarith
          · unfold IsBalancedSep at hbal
            push Not at hbal
            obtain ⟨K, hK_heavy⟩ := hbal
            obtain ⟨B', hB'_mem, hB'_sub, hB'_card⟩ :=
              heavy_component_subset_B st A' hA_sub_A' K hK_heavy
            have hB'_heavy : 2 * (Fintype.card V : ℝ) / 3 < (#B' : ℝ) := by
              rw [hB'_card]; exact hK_heavy
            have hB'_disj_ball : Disjoint B' ball := by
              rw [Finset.disjoint_left]
              intro v hvB' hvball
              let A'c : Set V := (A' : Set V)ᶜ
              have hwalk_ball : ∀ (x y : A'c),
                  (G.induce A'c).Reachable x y → x.1 ∈ ball → y.1 ∈ ball := by
                intro x y hreach
                obtain ⟨q⟩ := hreach
                induction q with
                | nil => exact id
                | @cons a b c hab _ ihq =>
                    intro ha_ball
                    have hb_or := st.B_isol a.1 (hball_sub ha_ball) b.1 hab
                    have hbNotA' : b.1 ∉ A' := b.2
                    have hbB : b.1 ∈ st.B := by
                      rcases hb_or with h1 | h2 | ⟨j, h3⟩
                      · exact h1
                      · exact False.elim (hbNotA' (mem_union_left _ (mem_union_left _ h2)))
                      · exact False.elim (hbNotA' (mem_union_right _
                          (mem_biUnion.mpr ⟨j, mem_univ _, h3⟩)))
                    have hb_succ : b.1 ∈ bfsBall G st.B (w i) (k + 1) :=
                      bfsBall_adj_mem_succ G ha_ball hbB hab
                    have hb_ball : b.1 ∈ ball := by
                      by_contra hnot
                      have hlay : b.1 ∈ layer := mem_sdiff.mpr ⟨hb_succ, hnot⟩
                      exact hbNotA' (mem_union_left _ (mem_union_right _ hlay))
                    exact ihq hb_ball
              have hB'_sub_ball : B' ⊆ ball := by
                intro u hu
                rcases (hB'_mem v).mp hvB' with ⟨hvA', hvK⟩
                rcases (hB'_mem u).mp hu with ⟨huA', huK⟩
                have hreach := SimpleGraph.ConnectedComponent.eq.mp (hvK.trans huK.symm)
                exact hwalk_ball ⟨v, hvA'⟩ ⟨u, huA'⟩ hreach hvball
              have hle : (#B' : ℝ) ≤ (#ball : ℝ) := by
                exact_mod_cast Finset.card_le_card hB'_sub_ball
              linarith
            have hB'_conn : (G.induce (B' : Set V)).Connected := by
              have hne_B' : B'.Nonempty := by
                have hpos : (0 : ℝ) < (#B' : ℝ) := lt_of_le_of_lt (by positivity) hB'_heavy
                exact Finset.card_pos.mp (by exact_mod_cast hpos)
              obtain ⟨v₀, hv₀⟩ := hne_B'
              have : Nonempty (B' : Set V) := ⟨⟨v₀, hv₀⟩⟩
              refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
              rcases (hB'_mem u).mp hu with ⟨huA, huK⟩
              rcases (hB'_mem v).mp hv with ⟨hvA, hvK⟩
              obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.eq.mp (huK.trans hvK.symm)
              have hsupp : ∀ z ∈ q.support, z.1 ∈ B' := fun z hz =>
                (hB'_mem z.1).mpr ⟨z.2,
                  (SimpleGraph.ConnectedComponent.eq.mpr ⟨q.takeUntil z hz⟩).symm.trans huK⟩
              exact ⟨liftInducedWalk q hsupp⟩
            have hB'_disj_A' : Disjoint B' A' := by
              rw [Finset.disjoint_left]; intro v hvB' hvA'
              exact (mem_sdiff.mp (hB'_sub hvB')).2 hvA'
            have hB'_isol : ∀ u ∈ B', ∀ v : V, G.Adj u v → v ∈ B' ∨ v ∈ X' ∨ ∃ j, v ∈ st.Z j := by
              intro u hu v hadj
              by_cases hvA : v ∈ A'
              · rcases mem_union.mp hvA with hX' | hZ
                · exact Or.inr (Or.inl hX')
                · rcases mem_biUnion.mp hZ with ⟨j, _, hj⟩
                  exact Or.inr (Or.inr ⟨j, hj⟩)
              · left
                rcases (hB'_mem u).mp hu with ⟨huA, huK⟩
                have hadj' : (G.induce (A' : Set V)ᶜ).Adj ⟨u, huA⟩ ⟨v, hvA⟩ := hadj
                exact (hB'_mem v).mpr ⟨hvA,
                  (SimpleGraph.ConnectedComponent.eq.mpr hadj'.reachable).symm.trans huK⟩
            have hZ_disj_X' : ∀ j : Fin st.p, Disjoint (st.Z j) X' := fun j =>
              Finset.disjoint_union_right.mpr
                ⟨st.Z_disj_X j, Finset.disjoint_of_subset_right hlayer_sub (st.Z_disj_B j)⟩
            have hX'_bound : (#X' : ℝ) ≤ (#(univ \ (A' ∪ B')) : ℝ) / (ℓ : ℝ) := by
              have hsub_W : (univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B)) ∪ ball ⊆
                  univ \ (A' ∪ B') := by
                intro v hv
                rw [mem_sdiff]
                refine ⟨mem_univ v, fun hmem => ?_⟩
                rcases mem_union.mp hv with hvW | hvball
                · rcases mem_union.mp hmem with hA' | hB'
                  · rcases mem_union.mp hA' with hX' | hZ
                    · rcases mem_union.mp hX' with hX | hlay
                      · exact (mem_sdiff.mp hvW).2 (mem_union_left _ (mem_union_left _ hX))
                      · exact (mem_sdiff.mp hvW).2 (mem_union_right _ (hlayer_sub hlay))
                    · exact (mem_sdiff.mp hvW).2 (mem_union_left _ (mem_union_right _ hZ))
                  · exact (mem_sdiff.mp hvW).2 (mem_union_right _ (mem_sdiff.mp (hB'_sub hB')).1)
                · rcases mem_union.mp hmem with hA' | hB'
                  · rcases mem_union.mp hA' with hX' | hZ
                    · rcases mem_union.mp hX' with hX | hlay
                      · exact Finset.disjoint_left.mp st.disj_XB hX (hball_sub hvball)
                      · exact (mem_sdiff.mp hlay).2 hvball
                    · rcases mem_biUnion.mp hZ with ⟨j, _, hj⟩
                      exact Finset.disjoint_left.mp (st.Z_disj_B j) hj (hball_sub hvball)
                  · exact Finset.disjoint_left.mp hB'_disj_ball hB' hvball
              have hcard_le : #(univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B)) + #ball ≤
                  #(univ \ (A' ∪ B')) := by
                rw [← Finset.card_union_of_disjoint hdisj_W_ball]
                exact Finset.card_le_card hsub_W
              have hcard_leR : (#(univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B)) : ℝ) + (#ball : ℝ) ≤
                  (#(univ \ (A' ∪ B')) : ℝ) := by exact_mod_cast hcard_le
              have hdiv : (#(univ \ (st.X ∪ univ.biUnion st.Z ∪ st.B)) : ℝ) / (ℓ : ℝ) +
                  (#ball : ℝ) / (ℓ : ℝ) ≤ (#(univ \ (A' ∪ B')) : ℝ) / (ℓ : ℝ) := by
                rw [← add_div]; exact div_le_div_of_nonneg_right hcard_leR (by positivity)
              exact hX'_le_Wball.trans hdiv
            obtain ⟨st', hst'B⟩ := step_transition X' st.p st.Z st.Z_nonempty st.Z_conn st.Z_size
              st.Z_disj hZ_disj_X' st.Z_adj B' hB'_conn hB'_heavy hB'_disj_A' hB'_isol hX'_bound
            have hwi_ball : w i ∈ ball := by
              have hmono : ∀ t : ℕ, w i ∈ bfsBall G st.B (w i) t := by
                intro t; induction t with
                | zero => exact mem_bfsBall_zero G st.B (w i)
                | succ t iht => exact bfsBall_mono G st.B (w i) t iht
              exact hmono k
            have hssub : B' ⊂ st.B := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun v hv => (mem_sdiff.mp (hB'_sub hv)).1, fun heq => ?_⟩
              exact Finset.disjoint_left.mp hB'_disj_ball (heq.symm ▸ hwB i) hwi_ball
            have hlt : #st'.B < #st.B := hst'B ▸ Finset.card_lt_card hssub
            exact ih st' (by omega)
        · -- Subcase B: every BFS ball of radius `D` around `w i` has `> 2n/3` vertices!
          push Not at hcut
          have hball_heavy : ∀ i : Fin st.p,
              2 * (Fintype.card V : ℝ) / 3 < (#(bfsBall G st.B (w i) D) : ℝ) := by
            intro i
            have hgrow : ∀ k : ℕ, k ≤ D →
                2 * (Fintype.card V : ℝ) / 3 < (#(bfsBall G st.B (w i) k) : ℝ) ∨
                (1 + 1 / (ℓ : ℝ)) ^ k ≤ (#(bfsBall G st.B (w i) k) : ℝ) := by
              intro k
              induction k with
              | zero =>
                  intro _; right
                  simp [bfsBall]
              | succ k ihk =>
                  intro hkD
                  rcases ihk (by omega) with hbig | hpow
                  · left
                    have hle : (#(bfsBall G st.B (w i) k) : ℝ) ≤
                        (#(bfsBall G st.B (w i) (k + 1)) : ℝ) := by
                      exact_mod_cast Finset.card_le_card (bfsBall_mono G st.B (w i) k)
                    linarith
                  · by_cases hbig : 2 * (Fintype.card V : ℝ) / 3 < (#(bfsBall G st.B (w i) k) : ℝ)
                    · left
                      have hle : (#(bfsBall G st.B (w i) k) : ℝ) ≤
                          (#(bfsBall G st.B (w i) (k + 1)) : ℝ) := by
                        exact_mod_cast Finset.card_le_card (bfsBall_mono G st.B (w i) k)
                      linarith
                    · right
                      have hlay_gt := hcut i k (by omega) (not_lt.mp hbig)
                      have hsplit : #(bfsBall G st.B (w i) (k + 1)) =
                          #(bfsBall G st.B (w i) k) +
                          #(bfsBall G st.B (w i) (k + 1) \ bfsBall G st.B (w i) k) := by
                        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
                        congr 1
                        exact (Finset.union_sdiff_of_subset (bfsBall_mono G st.B (w i) k)).symm
                      have hsplitR : (#(bfsBall G st.B (w i) (k + 1)) : ℝ) =
                          (#(bfsBall G st.B (w i) k) : ℝ) +
                          (#(bfsBall G st.B (w i) (k + 1) \ bfsBall G st.B (w i) k) : ℝ) := by
                        exact_mod_cast hsplit
                      have hstep : (1 + 1 / (ℓ : ℝ)) * (#(bfsBall G st.B (w i) k) : ℝ) ≤
                          (#(bfsBall G st.B (w i) (k + 1)) : ℝ) := by
                        have hmul : (1 + 1 / (ℓ : ℝ)) * (#(bfsBall G st.B (w i) k) : ℝ) =
                            (#(bfsBall G st.B (w i) k) : ℝ) +
                            (#(bfsBall G st.B (w i) k) : ℝ) / (ℓ : ℝ) := by ring
                        rw [hmul, hsplitR]; linarith
                      calc
                        (1 + 1 / (ℓ : ℝ)) ^ (k + 1)
                            = (1 + 1 / (ℓ : ℝ)) * (1 + 1 / (ℓ : ℝ)) ^ k := by
                              rw [pow_succ, mul_comm]
                        _ ≤ (1 + 1 / (ℓ : ℝ)) * (#(bfsBall G st.B (w i) k) : ℝ) :=
                            mul_le_mul_of_nonneg_left hpow (by positivity)
                        _ ≤ (#(bfsBall G st.B (w i) (k + 1)) : ℝ) := hstep
            rcases hgrow D le_rfl with hbig | hpow
            · exact hbig
            · exfalso
              have hle_n : (#(bfsBall G st.B (w i) D) : ℝ) ≤ (Fintype.card V : ℝ) := by
                exact_mod_cast Finset.card_le_univ _
              linarith
          -- Connect `w 0` to every `w i` by a walk in `G.induce st.B` of length `≤ 2 * D`
          let i₀ : Fin st.p := ⟨0, by omega⟩
          have hshort_walk : ∀ i : Fin st.p,
              ∃ p : (G.induce (st.B : Set V)).Walk ⟨w i₀, hwB i₀⟩ ⟨w i, hwB i⟩,
                p.length ≤ 2 * D := by
            intro i
            have hinter : (bfsBall G st.B (w i₀) D ∩ bfsBall G st.B (w i) D).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr hemp
              have hle : #(bfsBall G st.B (w i₀) D) + #(bfsBall G st.B (w i) D) ≤
                  Fintype.card V := by
                rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
              have hleR : (#(bfsBall G st.B (w i₀) D) : ℝ) + (#(bfsBall G st.B (w i) D) : ℝ) ≤
                  (Fintype.card V : ℝ) := by exact_mod_cast hle
              linarith [hball_heavy i₀, hball_heavy i]
            obtain ⟨mid, hmid⟩ := hinter
            obtain ⟨hmidB₁, p₁, hp₁⟩ :=
              exists_walk_of_mem_bfsBall G (hwB i₀) D (mem_inter.mp hmid).1
            obtain ⟨hmidB₂, p₂, hp₂⟩ :=
              exists_walk_of_mem_bfsBall G (hwB i) D (mem_inter.mp hmid).2
            refine ⟨p₁.append p₂.reverse, ?_⟩
            rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
            omega
          let walkOf : (i : Fin st.p) →
              (G.induce (st.B : Set V)).Walk ⟨w i₀, hwB i₀⟩ ⟨w i, hwB i⟩ :=
            fun i => (hshort_walk i).choose
          have hwalkLen : ∀ i : Fin st.p, (walkOf i).length ≤ 2 * D :=
            fun i => (hshort_walk i).choose_spec
          let pathVerts : Fin st.p → Finset V := fun i =>
            ((walkOf i).support.map Subtype.val).toFinset
          let C : Finset V := insert (w i₀) (univ.biUnion fun i => pathVerts i \ {w i₀})
          have hpath_sub_C : ∀ i : Fin st.p, pathVerts i ⊆ C := by
            intro i v hv
            by_cases hvw : v = w i₀
            · subst hvw; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ i,
                mem_sdiff.mpr ⟨hv, by simpa using hvw⟩⟩)
          have hC_sub : C ⊆ st.B := by
            intro v hv
            rcases mem_insert.mp hv with rfl | hbiU
            · exact hwB i₀
            · rcases mem_biUnion.mp hbiU with ⟨i, _, hi⟩
              have hv_p := (mem_sdiff.mp hi).1
              rw [List.mem_toFinset, List.mem_map] at hv_p
              rcases hv_p with ⟨x, _, rfl⟩
              exact x.2
          have hC_ne : C.Nonempty := ⟨w i₀, mem_insert_self _ _⟩
          have hC_conn : (G.induce (C : Set V)).Connected := by
            have hw₀C : w i₀ ∈ C := mem_insert_self _ _
            have : Nonempty (C : Set V) := ⟨⟨w i₀, hw₀C⟩⟩
            have hreach_root : ∀ x : (C : Set V),
                (G.induce (C : Set V)).Reachable ⟨w i₀, hw₀C⟩ x := by
              rintro ⟨v, hvC⟩
              rcases mem_insert.mp hvC with rfl | hbiU
              · exact SimpleGraph.Reachable.refl _
              · rcases mem_biUnion.mp hbiU with ⟨i, _, hi⟩
                have hv_p := (mem_sdiff.mp hi).1
                rw [List.mem_toFinset, List.mem_map] at hv_p
                rcases hv_p with ⟨z, hz_supp, rfl⟩
                let q := (walkOf i).takeUntil z hz_supp
                have hq_sub : ∀ y ∈ q.support, y.1 ∈ C := fun y hy =>
                  hpath_sub_C i (List.mem_toFinset.mpr
                    (List.mem_map.mpr
                      ⟨y, SimpleGraph.Walk.support_takeUntil_subset_support _ _ hy, rfl⟩))
                exact ⟨liftInducedWalk q hq_sub⟩
            exact ⟨fun a b => (hreach_root a).symm.trans (hreach_root b)⟩
          have hC_size : #C ≤ 2 * r * D := by
            have hper : ∀ i : Fin st.p, #(pathVerts i \ {w i₀}) ≤ 2 * D := by
              intro i
              have hw_mem : w i₀ ∈ pathVerts i :=
                List.mem_toFinset.mpr
                  (List.mem_map.mpr ⟨⟨w i₀, hwB i₀⟩, (walkOf i).start_mem_support, rfl⟩)
              have hcard_sdiff : #(pathVerts i \ {w i₀}) = #(pathVerts i) - 1 := by
                rw [Finset.card_sdiff_of_subset (singleton_subset_iff.mpr hw_mem),
                  Finset.card_singleton]
              have hcard_le : #(pathVerts i) ≤ (walkOf i).length + 1 := by
                calc
                  #(pathVerts i) ≤ ((walkOf i).support.map Subtype.val).length :=
                    List.toFinset_card_le _
                  _ = (walkOf i).support.length := List.length_map ..
                  _ = (walkOf i).length + 1 := SimpleGraph.Walk.length_support _
              have hlen := hwalkLen i
              omega
            calc
              #C ≤ 1 + #(univ.biUnion fun i : Fin st.p => pathVerts i \ {w i₀}) :=
                (Finset.card_insert_le _ _).trans (by omega)
              _ ≤ 1 + ∑ i : Fin st.p, #(pathVerts i \ {w i₀}) :=
                Nat.add_le_add_left Finset.card_biUnion_le 1
              _ ≤ 1 + ∑ _i : Fin st.p, (2 * D) :=
                Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hper i) 1
              _ = 1 + st.p * (2 * D) := by simp
              _ ≤ 1 + (r - 1) * (2 * D) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1
              _ ≤ 2 * r * D := by
                have hr1 : 1 ≤ r := by omega
                have h1 : (r - 1) * (2 * D) + 2 * D = 2 * r * D := by
                  calc
                    (r - 1) * (2 * D) + 2 * D = (r - 1 + 1) * (2 * D) := by ring
                    _ = r * (2 * D) := by rw [Nat.sub_add_cancel hr1]
                    _ = 2 * r * D := by ring
                omega
          have hC_touch : ∀ i : Fin st.p, ∃ x ∈ st.Z i, ∃ y ∈ C, G.Adj x y := by
            intro i
            obtain ⟨x, hx, hadj⟩ := hw_adj i
            have hwiC : w i ∈ C := hpath_sub_C i
              (List.mem_toFinset.mpr
                (List.mem_map.mpr ⟨⟨w i, hwB i⟩, (walkOf i).end_mem_support, rfl⟩))
            exact ⟨x, hx, w i, hwiC, hadj⟩
          rcases add_branch_set_step hfree st C hC_sub hC_ne hC_conn hC_size hC_touch with
            hdone | ⟨st', hlt⟩
          · exact hdone
          · exact ih st' (by omega)

/-- **Plotkin–Rao–Smith Sublinear Balanced Separator Theorem (unconditional)**:
every finite `K_r`-minor-free graph `G` on `V` admits a balanced separator `S : Finset V` of size
`(#S : ℝ) ≤ 65 * r² * √|V| * √√|V|`. -/
theorem exists_finset_isBalancedSep_of_not_isMinor {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G) :
    ∃ S : Finset V, IsBalancedSep G S ∧
      (#S : ℝ) ≤ 65 * (r : ℝ) ^ 2 * Real.sqrt (Fintype.card V : ℝ) *
        Real.sqrt (Real.sqrt (Fintype.card V : ℝ)) := by
  classical
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    subst h0
    apply hfree
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  set n := Fintype.card V
  by_cases hn0 : n = 0
  · refine ⟨∅, fun C => ?_, by simp [hn0]⟩
    exfalso
    obtain ⟨x, _⟩ := C.nonempty_supp
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    exact this.false x.1
  have hn1 : 1 ≤ n := by omega
  by_cases hbal0 : IsBalancedSep G ∅
  · exact ⟨∅, hbal0, by simp only [card_empty, Nat.cast_zero]; positivity⟩
  unfold IsBalancedSep at hbal0
  push Not at hbal0
  obtain ⟨K, hK_heavy⟩ := hbal0
  -- Choose `ℓ = Nat.sqrt (Nat.sqrt n) + 1`, `D = ℓ * (Nat.clog 2 (n + 1) + 1)`
  let ℓ : ℕ := Nat.sqrt (Nat.sqrt n) + 1
  let D : ℕ := ℓ * (Nat.clog 2 (n + 1) + 1)
  have hℓ1 : 1 ≤ ℓ := by dsimp only [ℓ]; omega
  have hD1 : 1 ≤ D := Nat.mul_pos hℓ1 (by omega)
  have hD_grow : (n : ℝ) < (1 + 1 / (ℓ : ℝ)) ^ D := by
    have hbase : (2 : ℝ) ≤ (1 + 1 / (ℓ : ℝ)) ^ ℓ := by
      have h1 := bernoulli_real (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ)) ℓ
      have hne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
      have h2 : (ℓ : ℝ) * (1 / (ℓ : ℝ)) = 1 := by field_simp
      linarith
    have hpow : (2 : ℝ) ^ (Nat.clog 2 (n + 1) + 1) ≤ (1 + 1 / (ℓ : ℝ)) ^ D := by
      change (2 : ℝ) ^ (Nat.clog 2 (n + 1) + 1) ≤ (1 + 1 / (ℓ : ℝ)) ^ (ℓ * (Nat.clog 2 (n + 1) + 1))
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) hbase _
    have hclog_nat : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by omega) (n + 1)
    have hclogR : (n : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by exact_mod_cast hclog_nat
    have h2ge : (2 : ℝ) ^ Nat.clog 2 (n + 1) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 1) + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    linarith
  -- Build initial `SepState` from the heavy component `K` of `G.induce ∅ᶜ`
  let B₀ : Finset V := univ.filter fun v =>
    (G.induce ((∅ : Finset V) : Set V)ᶜ).connectedComponentMk ⟨v, by simp⟩ = K
  have hB₀_card : #B₀ = Nat.card K.supp := by
    have hbij : B₀ ≃ K.supp :=
      { toFun := fun x => ⟨⟨x.1, by simp⟩, (mem_filter.mp x.2).2⟩
        invFun := fun y => ⟨y.1.1, mem_filter.mpr ⟨mem_univ _, y.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    rw [← Fintype.card_coe, Fintype.card_congr hbij, Nat.card_eq_fintype_card]
  have hB₀_heavy : 2 * (n : ℝ) / 3 < (#B₀ : ℝ) := by rw [hB₀_card]; exact hK_heavy
  have hB₀_conn : (G.induce (B₀ : Set V)).Connected := by
    have hne_B₀ : B₀.Nonempty := by
      have hpos : (0 : ℝ) < (#B₀ : ℝ) := lt_of_le_of_lt (by positivity) hB₀_heavy
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    obtain ⟨v₀, hv₀⟩ := hne_B₀
    have : Nonempty (B₀ : Set V) := ⟨⟨v₀, hv₀⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ => ?_⟩
    have huK := (mem_filter.mp hu).2
    have hwK := (mem_filter.mp hw).2
    obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.eq.mp (huK.trans hwK.symm)
    have hsupp : ∀ z ∈ q.support, z.1 ∈ B₀ := fun z hz =>
      mem_filter.mpr ⟨mem_univ _,
        (SimpleGraph.ConnectedComponent.eq.mpr ⟨q.takeUntil z hz⟩).symm.trans huK⟩
    exact ⟨liftInducedWalk q hsupp⟩
  let st₀ : SepState G r D ℓ :=
    { X := ∅
      B := B₀
      p := 0
      Z := Fin.elim0
      disj_XB := Finset.disjoint_empty_left _
      Z_nonempty := fun i => i.elim0
      Z_conn := fun i => i.elim0
      Z_size := fun i => i.elim0
      Z_disj := fun i => i.elim0
      Z_disj_X := fun i => i.elim0
      Z_disj_B := fun i => i.elim0
      Z_adj := fun i => i.elim0
      Z_touch_B := fun i => i.elim0
      B_conn := hB₀_conn
      B_heavy := hB₀_heavy
      B_isol := fun u hu v hadj => by
        left
        have huK := (mem_filter.mp hu).2
        have hadj' : (G.induce ((∅ : Finset V) : Set V)ᶜ).Adj ⟨u, by simp⟩ ⟨v, by simp⟩ := hadj
        exact mem_filter.mpr ⟨mem_univ _,
          (SimpleGraph.ConnectedComponent.eq.mpr hadj'.reachable).symm.trans huK⟩
      X_bound := by simp only [card_empty, Nat.cast_zero]; positivity }
  obtain ⟨S, hSbal, hScard⟩ := sepState_induction G hℓ1 hD_grow hD1 hfree (#st₀.B) st₀ le_rfl
  refine ⟨S, hSbal, hScard.trans ?_⟩
  -- Compare `n / ℓ + 2 * r ^ 2 * D` against `65 * r ^ 2 * √n * √√n`
  let q : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hq1 : 1 ≤ q := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq_sq : q * q = Real.sqrt (n : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hq_4 : q * q * (q * q) = (n : ℝ) := by
    rw [hq_sq, Real.mul_self_sqrt (by positivity)]
  have hq_le_ell : q ≤ (ℓ : ℝ) := by
    have h1 : Real.sqrt (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
      have hlt : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
      have hltR : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt
      exact (Real.sqrt_lt' (by positivity)).mpr hltR
    have h2 : Nat.sqrt n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 := Nat.lt_succ_sqrt' (Nat.sqrt n)
    have h3 : (n : ℝ) < (((Nat.sqrt (Nat.sqrt n) + 1) : ℕ) : ℝ) ^ 4 := by
      have hnat1 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
      have hnat2 : Nat.sqrt n + 1 ≤ (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 := h2
      have hnat3 : n < ((Nat.sqrt (Nat.sqrt n) + 1) ^ 2) ^ 2 :=
        lt_of_lt_of_le hnat1 (Nat.pow_le_pow_left hnat2 2)
      have hnat4 : n < (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by
        have h22 : ((Nat.sqrt (Nat.sqrt n) + 1) ^ 2) ^ 2 = (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by
          ring
        omega
      exact_mod_cast hnat4
    have h4 : q ^ 4 ≤ (ℓ : ℝ) ^ 4 := by
      have : q ^ 4 = (n : ℝ) := by
        calc q ^ 4 = q * q * (q * q) := by ring
          _ = (n : ℝ) := hq_4
      rw [this]; exact le_of_lt h3
    have h5 : q ^ 2 ≤ (ℓ : ℝ) ^ 2 := by
      have hsq : (q ^ 2) ^ 2 ≤ ((ℓ : ℝ) ^ 2) ^ 2 := by linarith
      exact le_of_sq_le_sq hsq (by positivity)
    exact le_of_sq_le_sq h5 (by positivity)
  have hell_le_2q : (ℓ : ℝ) ≤ 2 * q := by
    have hsq1 : (Nat.sqrt (Nat.sqrt n) : ℝ) ^ 2 ≤ (Nat.sqrt n : ℝ) := by
      rw [sq]; exact_mod_cast Nat.sqrt_le (Nat.sqrt n)
    have hsq2 : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
      rw [sq]; exact_mod_cast Nat.sqrt_le n
    have hle1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hsq2
    have hle2 : (Nat.sqrt (Nat.sqrt n) : ℝ) ≤ q :=
      (Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)).mpr (hsq1.trans hle1)
    have hcast : (ℓ : ℝ) = (Nat.sqrt (Nat.sqrt n) : ℝ) + 1 := by dsimp only [ℓ]; push_cast; rfl
    linarith
  have hterm1 : (n : ℝ) / (ℓ : ℝ) ≤ Real.sqrt (n : ℝ) * q := by
    calc
      (n : ℝ) / (ℓ : ℝ) ≤ (n : ℝ) / q := div_le_div_of_nonneg_left (by positivity) hq_pos hq_le_ell
      _ = Real.sqrt (n : ℝ) * q := by
            rw [div_eq_iff (ne_of_gt hq_pos), ← hq_sq]; linarith
  have hterm2 : 2 * (r : ℝ) ^ 2 * (D : ℝ) ≤ 64 * (r : ℝ) ^ 2 * Real.sqrt (n : ℝ) * q := by
    have hclog := clog_add_one_le_sixteen_fourth_root hn1
    have hD_cast : (D : ℝ) = (ℓ : ℝ) * ((Nat.clog 2 (n + 1) : ℝ) + 1) := by
      dsimp only [D]; push_cast; rfl
    have hD_le : (D : ℝ) ≤ 32 * Real.sqrt (n : ℝ) := by
      rw [hD_cast]
      have h1 : (ℓ : ℝ) * ((Nat.clog 2 (n + 1) : ℝ) + 1) ≤ (2 * q) * (16 * q) :=
        mul_le_mul hell_le_2q hclog (by positivity) (by positivity)
      have h2 : (2 * q) * (16 * q) = 32 * Real.sqrt (n : ℝ) := by linarith
      linarith
    have hD_le_q : (D : ℝ) ≤ 32 * Real.sqrt (n : ℝ) * q := by
      have : 32 * Real.sqrt (n : ℝ) ≤ 32 * Real.sqrt (n : ℝ) * q := by nlinarith
      linarith
    have hr2_nn : 0 ≤ 2 * (r : ℝ) ^ 2 := by positivity
    nlinarith
  have hr2_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    nlinarith
  have hq3_nn : 0 ≤ Real.sqrt (n : ℝ) * q := by positivity
  nlinarith

end

end Papers.arxiv_2605_23509
