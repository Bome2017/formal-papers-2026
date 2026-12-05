module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_08706.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Helpers, Active Net Count, and Centroid Tree Shortcutting (`arXiv:2608.08706`, §4)

Supporting combinatorial machinery for Section 4 (`HopReduction.lean`):

* Graph lifting (`liftGraph`), functional edge graphs (`funGraph`), projected edge graphs
  (`projGraph`), and finite-union edge bounds.
* **Claim 4.2** (`sum_active_card_le_ten_mul`, `\label[claim]{clm:active-count}`,
  `main.tex:507-513`):
  In nested hierarchical `2^i`-nets `N_0 ⊇ N_1 ⊇ …`, the active sets `A_i` satisfy
  `∑_{i < H} |A_i| ≤ 10 n`.
* **Alon–Schieber Centroid Tree Shortcutting** (`exists_tree_shortcutting`, `main.tex:528`):
  Every finite rooted tree on `N` vertices admits `≤ N ⌊log₂ N⌋` ancestor-descendant shortcut
  edges giving `≤ 2`-hop ancestor-descendant paths along tree paths.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_08706

/-! ### 1. Graph Lifting, Unions, and Projection Helpers -/

section GraphHelpers

/-- Lift a simple graph on a finite subset `Y : Finset X` to a simple graph on `X`. -/
@[expose]
def liftGraph {X : Type*} (Y : Finset X) (G : SimpleGraph Y) : SimpleGraph X where
  Adj u v := ∃ hu : u ∈ Y, ∃ hv : v ∈ Y, G.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hu, _, h⟩ ↦ G.loopless.irrefl ⟨_, hu⟩ h⟩

/-- Canonical graph homomorphism from `G` on `Y` into `liftGraph Y G` on `X`. -/
@[expose]
def liftHom {X : Type*} (Y : Finset X) (G : SimpleGraph Y) :
    G →g liftGraph Y G where
  toFun x := x.val
  map_rel' {x y} h := ⟨x.property, y.property, h⟩

lemma liftGraph_edgeSet_eq_image {X : Type*} (Y : Finset X) (G : SimpleGraph Y) :
    (liftGraph Y G).edgeSet = (Sym2.map Subtype.val) '' G.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, liftGraph, Set.mem_image]
    constructor
    · rintro ⟨hu, hv, hadj⟩
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet] at he'
        change s(a.val, b.val) = s(u, v) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a.property, b.property, he'⟩
        · exact ⟨b.property, a.property, he'.symm⟩

lemma liftGraph_edgeSet_ncard_le {X : Type*} (Y : Finset X) (G : SimpleGraph Y) :
    (liftGraph Y G).edgeSet.ncard ≤ G.edgeSet.ncard := by
  rw [liftGraph_edgeSet_eq_image]
  exact Set.ncard_image_le (Set.toFinite G.edgeSet)

lemma liftGraph_walk_of_le {X : Type*} [PseudoMetricSpace X] {Y : Finset X}
    {G_Y : SimpleGraph Y} {G : SimpleGraph X} (h : liftGraph Y G_Y ≤ G)
    {x y : X} (hx : x ∈ Y) (hy : y ∈ Y) (p : G_Y.Walk ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ q : G.Walk x y, q.length = p.length ∧ walkWeight dist q = walkWeight dist p := by
  have hrec : ∀ {a b : Y} (w : G_Y.Walk a b),
      ∃ q : G.Walk a.val b.val, q.length = w.length ∧ walkWeight dist q = walkWeight dist w := by
    intro a b w
    induction w with
    | nil => exact ⟨.nil, rfl, by simp only [walkWeight_nil]⟩
    | @cons u v z huv w' ih =>
      obtain ⟨q', hl, hw⟩ := ih
      exact ⟨.cons (h ⟨u.property, v.property, huv⟩) q', by simp [hl], by simp [hw]; rfl⟩
  exact hrec p

/-- Simple graph connecting each `x ∈ S` to `f x` (ignoring self-loops). -/
@[expose]
def funGraph {X : Type*} (S : Finset X) (f : X → X) : SimpleGraph X where
  Adj u v := u ≠ v ∧ ((u ∈ S ∧ f u = v) ∨ (v ∈ S ∧ f v = u))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma funGraph_edgeSet_ncard_le {X : Type*} (S : Finset X) (f : X → X) :
    (funGraph S f).edgeSet.ncard ≤ S.card := by
  classical
  have hsub : (funGraph S f).edgeSet ⊆ (S.image (fun x ↦ s(x, f x)) : Set (Sym2 X)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, funGraph] at he
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      rcases he.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, Sym2.eq_swap⟩
  calc
    (funGraph S f).edgeSet.ncard
        ≤ ((S.image (fun x ↦ s(x, f x)) : Finset (Sym2 X)) : Set _).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (S.image (fun x ↦ s(x, f x))).card := Set.ncard_coe_finset _
    _ ≤ S.card := Finset.card_image_le

lemma sup_edgeSet_ncard_le {X : Type*} (G₁ G₂ : SimpleGraph X) :
    (G₁ ⊔ G₂).edgeSet.ncard ≤ G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_sup]
  exact Set.ncard_union_le _ _

lemma finset_sup_edgeSet_ncard_le {ι X : Type*}
    (s : Finset ι) (F : ι → SimpleGraph X) :
    (s.sup F).edgeSet.ncard ≤ ∑ i ∈ s, (F i).edgeSet.ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (sup_edgeSet_ncard_le _ _).trans (Nat.add_le_add_left ih _)

/-- Graph obtained by projecting an undirected edge set `E` on `V` along a vertex map `lbl`. -/
@[expose]
def projGraph {V X : Type*} (E : Finset (Sym2 V)) (lbl : V → X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ u v : V, s(u, v) ∈ E ∧ lbl u = x ∧ lbl v = y
  symm := ⟨fun _ _ ⟨hne, u, v, hE, hu, hv⟩ ↦
    ⟨hne.symm, v, u, by rwa [Sym2.eq_swap], hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma projGraph_edgeSet_ncard_le {V X : Type*} (E : Finset (Sym2 V)) (lbl : V → X) :
    (projGraph E lbl).edgeSet.ncard ≤ E.card := by
  classical
  have hsub : (projGraph E lbl).edgeSet ⊆ (E.image (Sym2.map lbl) : Set (Sym2 X)) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, projGraph] at he
      rcases he.2 with ⟨u, v, hE, rfl, rfl⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨s(u, v), hE, rfl⟩
  calc
    (projGraph E lbl).edgeSet.ncard
        ≤ ((E.image (Sym2.map lbl) : Finset (Sym2 X)) : Set _).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (E.image (Sym2.map lbl)).card := Set.ncard_coe_finset _
    _ ≤ E.card := Finset.card_image_le

lemma walk_of_adj_or_eq {X : Type*} [PseudoMetricSpace X] {G : SimpleGraph X}
    {x y : X} (h : x = y ∨ G.Adj x y) :
    ∃ p : G.Walk x y, p.length ≤ 1 ∧ walkWeight dist p = dist x y := by
  rcases h with rfl | hadj
  · exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
  · exact ⟨SimpleGraph.Walk.cons hadj .nil, by simp, by simp⟩

lemma nat_le_floor_of_lt {k : ℕ} {r : ℝ} (h : (k : ℝ) < r) :
    k ≤ ⌊r⌋₊ := by
  by_contra hlt
  push Not at hlt
  have h1 : (⌊r⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
  linarith [Nat.lt_floor_add_one r]

lemma logb_two_le_two_mul_log {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 2 * Real.log x := by
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

end GraphHelpers

/-! ### 2. Claim 4.2: Active Net Points in Hierarchical Nets -/

section ActiveCount

/-- Active points at level `i`: points `z ∈ N i` that have another point `w ∈ N i` within
distance `8 * 2^i * d₀` (`main.tex:505`). -/
noncomputable def activeNetPoints {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (N : ℕ → Finset X) (d₀ : ℝ) (i : ℕ) : Finset X := by
  classical
  exact (N i).filter fun z ↦ ∃ w ∈ N i, w ≠ z ∧ dist z w ≤ 8 * (2 : ℝ) ^ i * d₀

/-- Membership characterization for `activeNetPoints`. -/
theorem mem_activeNetPoints_iff {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {N : ℕ → Finset X} {d₀ : ℝ} {i : ℕ} {z : X} :
    z ∈ activeNetPoints N d₀ i ↔
      z ∈ N i ∧ ∃ w ∈ N i, w ≠ z ∧ dist z w ≤ 8 * (2 : ℝ) ^ i * d₀ := by
  classical
  simp [activeNetPoints]

/-- Helper telescoping inequality on `ℕ`: `∑_{i < H} a_i ≤ ∑_{i < 5} a_i + ∑_{i < H} a_{i+5}`. -/
private lemma sum_range_le_head_add_shift (a : ℕ → ℕ) (H : ℕ) :
    ∑ i ∈ Finset.range H, a i ≤
      (∑ i ∈ Finset.range 5, a i) + ∑ i ∈ Finset.range H, a (i + 5) := by
  by_cases hH : H ≤ 5
  · calc
      ∑ i ∈ Finset.range H, a i ≤ ∑ i ∈ Finset.range 5, a i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hH)
      _ ≤ _ := Nat.le_add_right _ _
  · push Not at hH
    have hH5 : 5 + (H - 5) = H := by omega
    have hsplit : ∑ i ∈ Finset.range H, a i =
        (∑ i ∈ Finset.range 5, a i) + ∑ j ∈ Finset.range (H - 5), a (5 + j) := by
      conv_lhs => rw [← hH5, Finset.sum_range_add]
    rw [hsplit]
    refine Nat.add_le_add_left ?_ _
    have hshift : ∑ j ∈ Finset.range (H - 5), a (5 + j) =
        ∑ j ∈ Finset.range (H - 5), a (j + 5) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm]
    rw [hshift]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- **Claim 4.2** (`main.tex:507-513`, `\label[claim]{clm:active-count}`):
For nested hierarchical nets `N_0 ⊇ N_1 ⊇ …` where each `N i` (`i ≥ 1`) is `(2^i * d₀)`-separated
(`d₀ > 0`) and `|N 0| ≤ n`, the active sets `A i = activeNetPoints N d₀ i` satisfy
`∑_{i < H} |A i| ≤ 10 * n`. -/
theorem sum_active_card_le_ten_mul {X : Type*} [MetricSpace X] [DecidableEq X]
    (N : ℕ → Finset X) {d₀ : ℝ} (hd₀ : 0 < d₀) (n H : ℕ)
    (hmono : ∀ i : ℕ, N (i + 1) ⊆ N i)
    (hsep : ∀ i ≥ 1, ∀ u ∈ N i, ∀ v ∈ N i, u ≠ v → (2 : ℝ) ^ i * d₀ < dist u v)
    (hcard0 : (N 0).card ≤ n) :
    ∑ i ∈ Finset.range H, (activeNetPoints N d₀ i).card ≤ 10 * n := by
  classical
  have hmono_le : ∀ {i j : ℕ}, i ≤ j → N j ⊆ N i := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact (hmono _).trans ih
  have hlevel : ∀ i : ℕ,
      (activeNetPoints N d₀ i).card + 2 * (N (i + 5)).card ≤ 2 * (N i).card := by
    intro i
    let A := activeNetPoints N d₀ i
    let S := N (i + 5) ∩ A
    let T := A \ N (i + 5)
    have hrad_pos : 0 < (2 : ℝ) ^ i * d₀ := by positivity
    have hS_le_T : S.card ≤ T.card := by
      have hchoice : ∀ z ∈ S, ∃ w ∈ T, dist z w ≤ 8 * (2 : ℝ) ^ i * d₀ := by
        intro z hz
        have hz5 : z ∈ N (i + 5) := (Finset.mem_inter.mp hz).1
        have hzA : z ∈ A := (Finset.mem_inter.mp hz).2
        simp only [A, activeNetPoints, Finset.mem_filter] at hzA
        obtain ⟨hzN, w, hwN, hwne, hdw⟩ := hzA
        have hwA : w ∈ A := by
          simp only [A, activeNetPoints, Finset.mem_filter]
          exact ⟨hwN, z, hzN, hwne.symm, by rwa [dist_comm]⟩
        have hw_not5 : w ∉ N (i + 5) := by
          intro hw5
          have hgt := hsep (i + 5) (by omega) z hz5 w hw5 hwne.symm
          have hpow : (2 : ℝ) ^ (i + 5) * d₀ = 32 * ((2 : ℝ) ^ i * d₀) := by
            rw [pow_add]; ring
          linarith
        exact ⟨w, Finset.mem_sdiff.mpr ⟨hwA, hw_not5⟩, hdw⟩
      let f : S → T := fun z ↦ ⟨(hchoice z.val z.property).choose,
        (hchoice z.val z.property).choose_spec.1⟩
      have hf_inj : Function.Injective f := by
        intro z₁ z₂ hfeq
        have hval : (f z₁).val = (f z₂).val := congrArg Subtype.val hfeq
        have hd1 : dist z₁.val (f z₁).val ≤ 8 * (2 : ℝ) ^ i * d₀ :=
          (hchoice z₁.val z₁.property).choose_spec.2
        have hd2 : dist z₂.val (f z₂).val ≤ 8 * (2 : ℝ) ^ i * d₀ :=
          (hchoice z₂.val z₂.property).choose_spec.2
        by_contra hne
        have hne' : z₁.val ≠ z₂.val := fun h ↦ hne (Subtype.ext h)
        have hgt := hsep (i + 5) (by omega) z₁.val (Finset.mem_inter.mp z₁.property).1
          z₂.val (Finset.mem_inter.mp z₂.property).1 hne'
        have htri : dist z₁.val z₂.val ≤ dist z₁.val (f z₁).val + dist (f z₁).val z₂.val :=
          dist_triangle _ _ _
        rw [hval, dist_comm (f z₂).val z₂.val] at htri
        rw [hval] at hd1
        have hpow : (2 : ℝ) ^ (i + 5) * d₀ = 32 * ((2 : ℝ) ^ i * d₀) := by
          rw [pow_add]; ring
        linarith
      simpa using Fintype.card_le_of_injective f hf_inj
    have hA_eq : S.card + T.card = A.card := by
      have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦
        (Finset.mem_sdiff.mp hxT).2 (Finset.mem_inter.mp hxS).1
      have hunion : S ∪ T = A := by
        ext x
        simp only [S, T, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hN5_sub : N (i + 5) ⊆ N i := hmono_le (by omega)
    have hA_sub : A ⊆ N i := Finset.filter_subset _ _
    have hN5_split : (N (i + 5)).card = (N (i + 5) \ A).card + S.card := by
      have hdisj : Disjoint (N (i + 5) \ A) S := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hunion : (N (i + 5) \ A) ∪ S = N (i + 5) := by
        ext x
        simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsdiff_le : (N (i + 5) \ A).card ≤ (N i \ A).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff hN5_sub (Finset.Subset.refl _))
    have hNi_split : (N i \ A).card + A.card = (N i).card :=
      Finset.card_sdiff_add_card_eq_card hA_sub
    change A.card + 2 * (N (i + 5)).card ≤ 2 * (N i).card
    omega
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range H) ↦ hlevel i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have htele := sum_range_le_head_add_shift (fun i ↦ (N i).card) H
  have hhead : ∑ i ∈ Finset.range 5, (N i).card ≤ 5 * n := by
    calc
      ∑ i ∈ Finset.range 5, (N i).card ≤ ∑ _i ∈ Finset.range 5, n :=
        Finset.sum_le_sum fun i _ ↦ (Finset.card_le_card (hmono_le (Nat.zero_le i))).trans hcard0
      _ = 5 * n := by simp
  omega

end ActiveCount

/-! ### 3. Alon–Schieber Centroid Tree Shortcutting (`main.tex:528`) -/

section TreeShortcutting

/-- Ancestor relation for a parent map `par : V → V`: `u` is an ancestor of `v`. -/
def IsAnc {V : Type*} (par : V → V) (u v : V) : Prop :=
  ∃ k : ℕ, par^[k] v = u

lemma isAnc_iff {V : Type*} {par : V → V} {u v : V} :
    IsAnc par u v ↔ ∃ k : ℕ, par^[k] v = u := Iff.rfl

lemma isAnc_refl {V : Type*} (par : V → V) (u : V) : IsAnc par u u :=
  ⟨0, rfl⟩

lemma isAnc_trans {V : Type*} {par : V → V} {a b c : V}
    (hab : IsAnc par a b) (hbc : IsAnc par b c) : IsAnc par a c := by
  rcases hab with ⟨k₁, rfl⟩
  rcases hbc with ⟨k₂, rfl⟩
  exact ⟨k₁ + k₂, by rw [Function.iterate_add_apply]⟩

lemma isAnc_par_self {V : Type*} (par : V → V) (u : V) : IsAnc par (par u) u :=
  ⟨1, rfl⟩

lemma isAnc_par_of_isAnc_ne {V : Type*} {par : V → V} {u v : V}
    (h : IsAnc par u v) (hne : u ≠ v) : IsAnc par u (par v) := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero => exact (hne hk.symm).elim
  | succ k =>
    rw [Function.iterate_succ_apply] at hk
    exact ⟨k, hk⟩

lemma level_le_of_isAnc {V : Type*} {par : V → V} {level : V → ℕ} {root : V}
    (hroot : par root = root) (hinc : ∀ v, v ≠ root → level v < level (par v))
    {u v : V} (h : IsAnc par u v) : level v ≤ level u := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hEq : par^[k] v = root
    · rw [hEq] at ih ⊢
      rw [hroot]
      exact ih
    · exact ih.trans (hinc _ hEq).le

lemma level_lt_of_isAnc_ne {V : Type*} {par : V → V} {level : V → ℕ} {root : V}
    (hroot : par root = root) (hinc : ∀ v, v ≠ root → level v < level (par v))
    {u v : V} (h : IsAnc par u v) (hne : u ≠ v) : level v < level u := by
  rcases h with ⟨k, rfl⟩
  cases k with
  | zero => exact (hne rfl).elim
  | succ k =>
    rw [Function.iterate_succ_apply]
    by_cases hv : v = root
    · have hfix : ∀ m, par^[m] root = root := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, hroot]
      rw [hv, hfix] at hne
      exact (hne rfl).elim
    · exact (hinc v hv).trans_le (level_le_of_isAnc hroot hinc ⟨k, rfl⟩)

lemma isAnc_antisymm {V : Type*} {par : V → V} {level : V → ℕ} {root : V}
    (hroot : par root = root) (hinc : ∀ v, v ≠ root → level v < level (par v))
    {u v : V} (huv : IsAnc par u v) (hvu : IsAnc par v u) : u = v := by
  by_contra hne
  have h1 := level_lt_of_isAnc_ne hroot hinc huv hne
  have h2 := level_lt_of_isAnc_ne hroot hinc hvu (Ne.symm hne)
  omega

lemma isAnc_total_of_desc {V : Type*} {par : V → V} {a b v : V}
    (ha : IsAnc par a v) (hb : IsAnc par b v) : IsAnc par a b ∨ IsAnc par b a := by
  rcases ha with ⟨k₁, rfl⟩
  rcases hb with ⟨k₂, rfl⟩
  rcases le_total k₁ k₂ with h | h
  · right
    refine ⟨k₂ - k₁, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
  · left
    refine ⟨k₁ - k₂, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]

/-- A subset `S` of a rooted finite tree is a rooted subtree with root `r ∈ S`. -/
def IsSubtree {V : Type*} (par : V → V) (level : V → ℕ) (S : Finset V) (r : V) : Prop :=
  r ∈ S ∧ (∀ v ∈ S, v ≠ r → par v ∈ S ∧ level v < level (par v))

/-- Characterization of `IsSubtree`. -/
theorem isSubtree_iff {V : Type*} {par : V → V} {level : V → ℕ} {S : Finset V} {r : V} :
    IsSubtree par level S r ↔
      r ∈ S ∧ (∀ v ∈ S, v ≠ r → par v ∈ S ∧ level v < level (par v)) := by
  rw [IsSubtree]

lemma isAnc_root_of_isSubtree {V : Type*} {par : V → V} {level : V → ℕ}
    {S : Finset V} {r : V} (hS : IsSubtree par level S r) :
    ∀ v ∈ S, IsAnc par r v := by
  have hmax : ∀ v ∈ S, level v ≤ level r := by
    intro v hv
    have hrec : ∀ d : ℕ, ∀ w ∈ S, S.sup level - level w = d → level w ≤ level r := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro w hw hd
        by_cases hwr : w = r
        · rw [hwr]
        · have ⟨hpS, hlt⟩ := hS.2 w hw hwr
          have hle_sup : level (par w) ≤ S.sup level := Finset.le_sup (f := level) hpS
          have hlt_d : S.sup level - level (par w) < d := by omega
          exact hlt.le.trans (ih _ hlt_d (par w) hpS rfl)
    exact hrec _ v hv rfl
  have hrec2 : ∀ d : ℕ, ∀ v ∈ S, level r - level v = d → IsAnc par r v := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hv hd
      by_cases hvr : v = r
      · rw [hvr]; exact isAnc_refl par r
      · have ⟨hpS, hlt⟩ := hS.2 v hv hvr
        have hle := hmax (par v) hpS
        have hlt_d : level r - level (par v) < d := by omega
        exact isAnc_trans (ih _ hlt_d (par v) hpS rfl) (isAnc_par_self par v)
  intro v hv
  exact hrec2 _ v hv rfl

/-- **Alon–Schieber Centroid Tree Shortcutting** (`main.tex:528`, citing `[AS87]`):
Given a finite rooted tree `(S, r, par, level)` inside a global monotone parent structure, there is
a set `E` of at most `|S| * Nat.log 2 |S|` undirected ancestor-descendant edges on `S` such that
every ancestor-descendant pair `(a, b)` in `S` is connected in `≤ 2` hops via a vertex `m ∈ S`
lying on the tree path between `a` and `b`. -/
theorem exists_tree_shortcutting {V : Type*}
    (par : V → V) (level : V → ℕ) (root : V)
    (hroot : par root = root) (hinc : ∀ v, v ≠ root → level v < level (par v)) :
    ∀ (N : ℕ) (S : Finset V) (r : V),
      S.card ≤ N → IsSubtree par level S r →
      ∃ E : Finset (Sym2 V),
        E.card ≤ S.card * Nat.log 2 S.card ∧
        (∀ e ∈ E, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ IsAnc par u v ∧ e = s(u, v)) ∧
        (∀ a ∈ S, ∀ b ∈ S, IsAnc par a b →
          a = b ∨ s(a, b) ∈ E ∨
            ∃ m ∈ S, IsAnc par a m ∧ IsAnc par m b ∧ s(a, m) ∈ E ∧ s(m, b) ∈ E) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S r hSN hS
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hS.1⟩
    by_cases hcard1 : S.card = 1
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro a ha b hb _
      have ha' : a = r := Finset.card_le_one.mp hcard1.le a ha r hS.1
      have hb' : b = r := Finset.card_le_one.mp hcard1.le b hb r hS.1
      exact Or.inl (ha'.trans hb'.symm)
    · have hSge2 : 2 ≤ S.card := by omega
      let sub : V → Finset V := fun v ↦ S.filter fun w ↦ IsAnc par v w
      let heavy : Finset V := S.filter fun v ↦ S.card < 2 * (sub v).card
      have hr_heavy : r ∈ heavy := by
        refine Finset.mem_filter.mpr ⟨hS.1, ?_⟩
        have hsubr : sub r = S := by
          ext w
          simp only [sub, Finset.mem_filter, and_iff_left_iff_imp]
          exact isAnc_root_of_isSubtree hS w
        rw [hsubr]
        omega
      obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image heavy level ⟨r, hr_heavy⟩
      have hcS : c ∈ S := (Finset.mem_filter.mp hc_mem).1
      have hc_heavy : S.card < 2 * (sub c).card := (Finset.mem_filter.mp hc_mem).2
      let children : Finset V := S.filter fun u ↦ u ≠ r ∧ par u = c
      let top : Finset V := S.filter fun w ↦ ¬ IsAnc par c w
      have htop_card : top.card + (sub c).card = S.card := by
        have hdisj : Disjoint top (sub c) := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
          (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
        have hunion : top ∪ sub c = S := by
          ext w
          simp only [top, sub, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have htop_le_half : top.card ≤ S.card / 2 := by omega
      have hchild_mem : ∀ w ∈ sub c, w ≠ c → ∃ u ∈ children, w ∈ sub u := by
        intro w hw hwc
        have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
        have hcw : IsAnc par c w := (Finset.mem_filter.mp hw).2
        have hrec : ∀ d : ℕ, ∀ x ∈ S, IsAnc par c x → x ≠ c →
            level c - level x = d → ∃ u ∈ children, IsAnc par u x := by
          intro d
          induction d using Nat.strong_induction_on with
          | _ d ihd =>
            intro x hxS hcx hxc hd
            have hxr : x ≠ r := by
              intro hEq
              rw [hEq] at hcx hxc
              have hrc : IsAnc par r c := isAnc_root_of_isSubtree hS c hcS
              exact hxc (isAnc_antisymm hroot hinc hrc hcx)
            have ⟨hpxS, hlt⟩ := hS.2 x hxS hxr
            have hcpx : IsAnc par c (par x) := isAnc_par_of_isAnc_ne hcx hxc.symm
            by_cases hpxc : par x = c
            · exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxr, hpxc⟩, isAnc_refl par x⟩
            · have hlt2 : level (par x) < level c :=
                level_lt_of_isAnc_ne hroot hinc hcpx (Ne.symm hpxc)
              have hd' : level c - level (par x) < d := by omega
              obtain ⟨u, hu, hupx⟩ := ihd _ hd' (par x) hpxS hcpx hpxc rfl
              exact ⟨u, hu, isAnc_trans hupx (isAnc_par_self par x)⟩
        obtain ⟨u, hu, hux⟩ := hrec _ w hwS hcw hwc rfl
        exact ⟨u, hu, Finset.mem_filter.mpr ⟨hwS, hux⟩⟩
      have hchild_sub : ∀ u ∈ children, IsSubtree par level (sub u) u := by
        intro u hu
        have huS : u ∈ S := (Finset.mem_filter.mp hu).1
        refine ⟨Finset.mem_filter.mpr ⟨huS, isAnc_refl par u⟩, ?_⟩
        intro v hv hvu
        have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
        have huv : IsAnc par u v := (Finset.mem_filter.mp hv).2
        have hvr : v ≠ r := by
          intro hEq
          rw [hEq] at huv hvu
          have hru : IsAnc par r u := isAnc_root_of_isSubtree hS u huS
          exact hvu (isAnc_antisymm hroot hinc hru huv)
        have ⟨hpS, hlt⟩ := hS.2 v hvS hvr
        exact ⟨Finset.mem_filter.mpr ⟨hpS, isAnc_par_of_isAnc_ne huv hvu.symm⟩, hlt⟩
      have hchild_le_half : ∀ u ∈ children, (sub u).card ≤ S.card / 2 := by
        intro u hu
        have huS : u ∈ S := (Finset.mem_filter.mp hu).1
        have hne_r : u ≠ r := (Finset.mem_filter.mp hu).2.1
        have hpar_u : par u = c := (Finset.mem_filter.mp hu).2.2
        have hlt_lvl : level u < level c := by
          rw [← hpar_u]; exact (hS.2 u huS hne_r).2
        have hu_not_heavy : u ∉ heavy := by
          intro hmem
          have hle := hc_min u hmem
          omega
        simp only [heavy, Finset.mem_filter, huS, true_and, not_lt] at hu_not_heavy
        omega
      have hchild_disj : (children : Set V).PairwiseDisjoint sub := by
        intro u₁ hu₁ u₂ hu₂ hne
        refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        have h1 : IsAnc par u₁ w := (Finset.mem_filter.mp hw₁).2
        have h2 : IsAnc par u₂ w := (Finset.mem_filter.mp hw₂).2
        have hpar1 : par u₁ = c := (Finset.mem_filter.mp hu₁).2.2
        have hpar2 : par u₂ = c := (Finset.mem_filter.mp hu₂).2.2
        have hlt1 : level u₁ < level c := by
          rw [← hpar1]
          exact (hS.2 u₁ (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₁).2.1).2
        have hlt2 : level u₂ < level c := by
          rw [← hpar2]
          exact (hS.2 u₂ (Finset.mem_filter.mp hu₂).1 (Finset.mem_filter.mp hu₂).2.1).2
        rcases isAnc_total_of_desc h1 h2 with h12 | h21
        · have hcu2 : IsAnc par u₁ (par u₂) := isAnc_par_of_isAnc_ne h12 hne
          rw [hpar2] at hcu2
          have := level_le_of_isAnc hroot hinc hcu2
          omega
        · have hcu1 : IsAnc par u₂ (par u₁) := isAnc_par_of_isAnc_ne h21 hne.symm
          rw [hpar1] at hcu1
          have := level_le_of_isAnc hroot hinc hcu1
          omega
      have hsub_c_erase : (sub c).erase c = children.biUnion sub := by
        ext w
        simp only [Finset.mem_erase, Finset.mem_biUnion]
        constructor
        · rintro ⟨hwc, hw⟩
          exact hchild_mem w hw hwc
        · rintro ⟨u, hu, hw⟩
          have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
          have huw : IsAnc par u w := (Finset.mem_filter.mp hw).2
          have hparu : par u = c := (Finset.mem_filter.mp hu).2.2
          have hcu : IsAnc par c u := ⟨1, hparu⟩
          have hcw : IsAnc par c w := isAnc_trans hcu huw
          have hwc : w ≠ c := by
            intro hEq
            rw [hEq] at huw
            have huc : u = c := isAnc_antisymm hroot hinc huw hcu
            have hlt : level u < level c := by
              rw [← hparu]
              exact (hS.2 u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2.1).2
            rw [huc] at hlt
            omega
          exact ⟨hwc, Finset.mem_filter.mpr ⟨hwS, hcw⟩⟩
      have hsum_parts : top.card + ∑ u ∈ children, (sub u).card = S.card - 1 := by
        have hc_in_sub : c ∈ sub c := Finset.mem_filter.mpr ⟨hcS, isAnc_refl par c⟩
        have hbi : (children.biUnion sub).card = ∑ u ∈ children, (sub u).card :=
          Finset.card_biUnion hchild_disj
        rw [← hsub_c_erase, Finset.card_erase_of_mem hc_in_sub] at hbi
        omega
      have hrec_child : ∀ u : V, u ∈ children →
          ∃ Eu : Finset (Sym2 V),
            Eu.card ≤ (sub u).card * Nat.log 2 (sub u).card ∧
            (∀ e ∈ Eu, ∃ x ∈ sub u, ∃ y ∈ sub u, x ≠ y ∧ IsAnc par x y ∧ e = s(x, y)) ∧
            (∀ a ∈ sub u, ∀ b ∈ sub u, IsAnc par a b →
              a = b ∨ s(a, b) ∈ Eu ∨
                ∃ m ∈ sub u, IsAnc par a m ∧ IsAnc par m b ∧
                  s(a, m) ∈ Eu ∧ s(m, b) ∈ Eu) := by
        intro u hu
        have hle := hchild_le_half u hu
        exact ih (sub u).card (by omega) (sub u) u le_rfl (hchild_sub u hu)
      have hrec_top : ∃ Etop : Finset (Sym2 V),
          Etop.card ≤ top.card * Nat.log 2 top.card ∧
          (∀ e ∈ Etop, ∃ x ∈ top, ∃ y ∈ top, x ≠ y ∧ IsAnc par x y ∧ e = s(x, y)) ∧
          (∀ a ∈ top, ∀ b ∈ top, IsAnc par a b →
            a = b ∨ s(a, b) ∈ Etop ∨
              ∃ m ∈ top, IsAnc par a m ∧ IsAnc par m b ∧ s(a, m) ∈ Etop ∧ s(m, b) ∈ Etop) := by
        by_cases htop_empty : top = ∅
        · rw [htop_empty]
          exact ⟨∅, by simp, by simp, by simp⟩
        · have hcr : c ≠ r := by
            intro hEq
            apply htop_empty
            ext w
            simp only [top, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
            rw [hEq]
            exact isAnc_root_of_isSubtree hS w
          have hr_top : r ∈ top := by
            refine Finset.mem_filter.mpr ⟨hS.1, ?_⟩
            intro hcr'
            exact hcr (isAnc_antisymm hroot hinc hcr' (isAnc_root_of_isSubtree hS c hcS))
          have htop_sub : IsSubtree par level top r := by
            refine ⟨hr_top, ?_⟩
            intro v hv hvr
            have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
            have hncv : ¬ IsAnc par c v := (Finset.mem_filter.mp hv).2
            have ⟨hpS, hlt⟩ := hS.2 v hvS hvr
            refine ⟨Finset.mem_filter.mpr ⟨hpS, ?_⟩, hlt⟩
            intro hcpv
            exact hncv (isAnc_trans hcpv (isAnc_par_self par v))
          exact ih top.card (by omega) top r le_rfl htop_sub
      obtain ⟨Etop, hEtop_card, hEtop_wf, hEtop_hop⟩ := hrec_top
      let Echild : V → Finset (Sym2 V) := fun u ↦
        if hu : u ∈ children then (hrec_child u hu).choose else ∅
      have hEchild_spec : ∀ u (hu : u ∈ children),
          (Echild u).card ≤ (sub u).card * Nat.log 2 (sub u).card ∧
          (∀ e ∈ Echild u, ∃ x ∈ sub u, ∃ y ∈ sub u, x ≠ y ∧ IsAnc par x y ∧ e = s(x, y)) ∧
          (∀ a ∈ sub u, ∀ b ∈ sub u, IsAnc par a b →
            a = b ∨ s(a, b) ∈ Echild u ∨
              ∃ m ∈ sub u, IsAnc par a m ∧ IsAnc par m b ∧
                s(a, m) ∈ Echild u ∧ s(m, b) ∈ Echild u) := by
        intro u hu
        simpa [Echild, hu] using (hrec_child u hu).choose_spec
      let compC : Finset V := (S.erase c).filter fun v ↦ IsAnc par c v ∨ IsAnc par v c
      let Ecent : Finset (Sym2 V) := compC.image fun v ↦ s(c, v)
      let E : Finset (Sym2 V) := Ecent ∪ Etop ∪ children.biUnion Echild
      have hlog_sub : ∀ k : ℕ, k ≤ S.card / 2 →
          k * Nat.log 2 k ≤ k * (Nat.log 2 S.card - 1) := by
        intro k hk
        by_cases hk0 : k = 0
        · simp [hk0]
        · refine Nat.mul_le_mul_left k ?_
          have h1 : Nat.log 2 k ≤ Nat.log 2 (S.card / 2) := Nat.log_mono_right hk
          have h2 : Nat.log 2 (S.card / 2) + 1 ≤ Nat.log 2 S.card := by
            rw [Nat.le_log_iff_pow_le (by norm_num) (by omega), pow_succ, mul_comm]
            have hpow : 2 ^ Nat.log 2 (S.card / 2) ≤ S.card / 2 :=
              Nat.pow_log_le_self 2 (by omega)
            omega
          omega
      have hlog_ge1 : 1 ≤ Nat.log 2 S.card :=
        Nat.le_log_of_pow_le (by norm_num) (by simpa using hSge2)
      refine ⟨E, ?_, ?_, ?_⟩
      · have hEcent_le : Ecent.card ≤ S.card - 1 := by
          calc
            Ecent.card ≤ compC.card := Finset.card_image_le
            _ ≤ (S.erase c).card := Finset.card_filter_le _ _
            _ = S.card - 1 := Finset.card_erase_of_mem hcS
        have hEtop_le : Etop.card ≤ top.card * (Nat.log 2 S.card - 1) :=
          hEtop_card.trans (hlog_sub top.card htop_le_half)
        have hEch_le : (children.biUnion Echild).card ≤
            (∑ u ∈ children, (sub u).card) * (Nat.log 2 S.card - 1) := by
          calc
            (children.biUnion Echild).card ≤ ∑ u ∈ children, (Echild u).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ u ∈ children, (sub u).card * (Nat.log 2 S.card - 1) :=
              Finset.sum_le_sum fun u hu ↦
                (hEchild_spec u hu).1.trans (hlog_sub _ (hchild_le_half u hu))
            _ = (∑ u ∈ children, (sub u).card) * (Nat.log 2 S.card - 1) :=
              (Finset.sum_mul _ _ _).symm
        have hEu : E.card ≤ Ecent.card + Etop.card + (children.biUnion Echild).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hstep : (S.card - 1) + (S.card - 1) * (Nat.log 2 S.card - 1) =
            (S.card - 1) * Nat.log 2 S.card := by
          calc
            (S.card - 1) + (S.card - 1) * (Nat.log 2 S.card - 1)
                = (S.card - 1) * (1 + (Nat.log 2 S.card - 1)) := by ring
            _ = (S.card - 1) * Nat.log 2 S.card := by
              congr 1; omega
        have htot : E.card ≤ (S.card - 1) * Nat.log 2 S.card := by
          calc
            E.card ≤ (S.card - 1) + top.card * (Nat.log 2 S.card - 1) +
                (∑ u ∈ children, (sub u).card) * (Nat.log 2 S.card - 1) := by omega
            _ = (S.card - 1) + (top.card + ∑ u ∈ children, (sub u).card) *
                (Nat.log 2 S.card - 1) := by ring
            _ = (S.card - 1) + (S.card - 1) * (Nat.log 2 S.card - 1) := by rw [hsum_parts]
            _ = (S.card - 1) * Nat.log 2 S.card := hstep
        exact htot.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      · intro e he
        simp only [E, Finset.mem_union, Finset.mem_biUnion] at he
        rcases he with (he | he) | ⟨u, hu, he⟩
        · rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
          have hv' := Finset.mem_filter.mp hv
          have hvne : v ≠ c := (Finset.mem_erase.mp hv'.1).1
          have hvS : v ∈ S := (Finset.mem_erase.mp hv'.1).2
          rcases hv'.2 with hcv | hvc
          · exact ⟨c, hcS, v, hvS, hvne.symm, hcv, rfl⟩
          · exact ⟨v, hvS, c, hcS, hvne, hvc, Sym2.eq_swap⟩
        · obtain ⟨x, hx, y, hy, hne, hanc, rfl⟩ := hEtop_wf e he
          exact ⟨x, (Finset.mem_filter.mp hx).1, y, (Finset.mem_filter.mp hy).1, hne, hanc, rfl⟩
        · obtain ⟨x, hx, y, hy, hne, hanc, rfl⟩ := (hEchild_spec u hu).2.1 e he
          exact ⟨x, (Finset.mem_filter.mp hx).1, y, (Finset.mem_filter.mp hy).1, hne, hanc, rfl⟩
      · intro a ha b hb hab
        by_cases hEq : a = b
        · exact Or.inl hEq
        · by_cases hac : a = c
          · subst hac
            refine Or.inr (Or.inl ?_)
            have hb_comp : b ∈ compC := Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨Ne.symm hEq, hb⟩, Or.inl hab⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ hb_comp))
          · by_cases hbc : b = c
            · subst hbc
              refine Or.inr (Or.inl ?_)
              have ha_comp : a ∈ compC := Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hEq, ha⟩, Or.inr hab⟩
              have hmem : s(b, a) ∈ Ecent := Finset.mem_image_of_mem _ ha_comp
              rw [Sym2.eq_swap] at hmem
              exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
            · by_cases hca : IsAnc par c a
              · have ha_subc : a ∈ sub c := Finset.mem_filter.mpr ⟨ha, hca⟩
                obtain ⟨u, hu, hau⟩ := hchild_mem a ha_subc hac
                have hbu : b ∈ sub u := Finset.mem_filter.mpr
                  ⟨hb, isAnc_trans (Finset.mem_filter.mp hau).2 hab⟩
                rcases (hEchild_spec u hu).2.2 a hau b hbu hab with
                  rfl | hmem | ⟨m, hm, ham, hmb, h1, h2⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨u, hu, hmem⟩)))
                · exact Or.inr (Or.inr ⟨m, (Finset.mem_filter.mp hm).1, ham, hmb,
                    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, h1⟩),
                    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, h2⟩)⟩)
              · by_cases hcb : IsAnc par c b
                · have hac_anc : IsAnc par a c := (isAnc_total_of_desc hab hcb).resolve_right hca
                  have ha_comp : a ∈ compC := Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr ⟨hac, ha⟩, Or.inr hac_anc⟩
                  have hb_comp : b ∈ compC := Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr ⟨hbc, hb⟩, Or.inl hcb⟩
                  have h1 : s(a, c) ∈ E := by
                    have hmem : s(c, a) ∈ Ecent := Finset.mem_image_of_mem _ ha_comp
                    rw [Sym2.eq_swap] at hmem
                    exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
                  have h2 : s(c, b) ∈ E :=
                    Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_image_of_mem _ hb_comp))
                  exact Or.inr (Or.inr ⟨c, hcS, hac_anc, hcb, h1, h2⟩)
                · have ha_top : a ∈ top := Finset.mem_filter.mpr ⟨ha, hca⟩
                  have hb_top : b ∈ top := Finset.mem_filter.mpr ⟨hb, hcb⟩
                  rcases hEtop_hop a ha_top b hb_top hab with
                    rfl | hmem | ⟨m, hm, ham, hmb, h1, h2⟩
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl (Finset.mem_union_left _
                      (Finset.mem_union_right _ hmem)))
                  · exact Or.inr (Or.inr ⟨m, (Finset.mem_filter.mp hm).1, ham, hmb,
                      Finset.mem_union_left _ (Finset.mem_union_right _ h1),
                      Finset.mem_union_left _ (Finset.mem_union_right _ h2)⟩)

end TreeShortcutting

end Papers.arxiv_2608_08706
