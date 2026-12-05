module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12890.BasicBounds
public import Papers.arxiv_2607_12890.DiamondFree
public import Papers.arxiv_2607_12890.UnitPartition

/-!
# Configuration I Reduction for Diamond-Free Graphs (`arXiv:2607.12890v1`)

Formalizes the Configuration I inductive step and shared triangle-unit reduction helpers
(such as `card_sub_six_eq`, `card_six_of_two_tris`, and `isClawFree_and_isDiamondFree_of_tri_ext`)
used across both Configuration I and Configuration II in the proof of Theorem 2.4
(`\label{diamond-freeZleqalpha}`, lines 559–582) of Jorge Lozano, Shahla Nasserasr, and
Thomas Wall, *"Claw-free cubic graphs and zero forcing"*.

## Main declarations

- `zeroForcingNumber_le_of_configI`: inductive bound $Z(G) \le \lfloor n / 3 \rfloor$ when a
  finite connected claw-free cubic diamond-free graph on $n \ge 18$ vertices contains
  Configuration I.

## Source correspondence

Corresponds to the Configuration I case of Theorem 2.4 (`\label{diamond-freeZleqalpha}`,
lines 559–582) of `ClawFreeCubic-Lozano-Nasserasr-Wall.tex`.
-/

public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section SharedReductionHelpers

variable {V : Type*} {G : SimpleGraph V}

lemma card_sub_six_eq [Fintype V] [DecidableEq V] {R : Finset V} (hR : R.card = 6) :
    Fintype.card {x : V // x ∉ R} = Fintype.card V - 6 := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, hR]

lemma card_six_of_two_tris [DecidableEq V] {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂})
    (hab1 : a₁ ≠ b₁) (hac1 : a₁ ≠ c₁) (hbc1 : b₁ ≠ c₁)
    (hab2 : a₂ ≠ b₂) (hac2 : a₂ ≠ c₂) (hbc2 : b₂ ≠ c₂) :
    ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V).card = 6 := by
  have heq : ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) = {a₁, b₁, c₁} ∪ {a₂, b₂, c₂} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_insert_of_notMem (by simp [hab1, hac1]), Finset.card_pair hbc1,
    Finset.card_insert_of_notMem (by simp [hab2, hac2]), Finset.card_pair hbc2]

lemma notMem_two_tris_iff [DecidableEq V]
    (E : TriUnitEnv G) {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (hT₁ : E.triOf a₁ = {a₁, b₁, c₁}) (hT₂ : E.triOf a₂ = {a₂, b₂, c₂}) (z : V) :
    z ∉ ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) ↔
      E.triOf z ≠ E.triOf a₁ ∧ E.triOf z ≠ E.triOf a₂ := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hz ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun ⟨h1, h2⟩ hm ↦ ?_⟩
  · have hm : z ∈ E.triOf a₁ := h ▸ E.triOf_mem z
    rw [hT₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm; tauto
  · have hm : z ∈ E.triOf a₂ := h ▸ E.triOf_mem z
    rw [hT₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm; tauto
  · rcases hm with hz | hz | hz | hz | hz | hz
    · exact h1 (hz ▸ rfl)
    · exact h1 (hz ▸ E.triOf_eq_of_mem (by rw [hT₁]; simp : b₁ ∈ E.triOf a₁))
    · exact h1 (hz ▸ E.triOf_eq_of_mem (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁))
    · exact h2 (hz ▸ rfl)
    · exact h2 (hz ▸ E.triOf_eq_of_mem (by rw [hT₂]; simp : b₂ ∈ E.triOf a₂))
    · exact h2 (hz ▸ E.triOf_eq_of_mem (by rw [hT₂]; simp : c₂ ∈ E.triOf a₂))

lemma tri_rot12 [DecidableEq V] {a b c : V} : ({a, b, c} : Finset V) = {b, a, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma tri_rot13 [DecidableEq V] {a b c : V} : ({a, b, c} : Finset V) = {c, a, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma tri_rot23 [DecidableEq V] {a b c : V} : ({a, b, c} : Finset V) = {c, b, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma tri_swap23 [DecidableEq V] {a b c : V} : ({a, b, c} : Finset V) = {a, c, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma tri_cyc123 [DecidableEq V] {a b c : V} : ({a, b, c} : Finset V) = {b, c, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma hex6_swap12 [DecidableEq V] {a₁ b₁ c₁ a₂ b₂ c₂ : V} :
    ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) = {a₂, b₂, c₂, a₁, b₁, c₁} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma hex6_swap23_1 [DecidableEq V] {a₁ b₁ c₁ a₂ b₂ c₂ : V} :
    ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) = {a₁, c₁, b₁, a₂, b₂, c₂} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma hex6_swap23_2 [DecidableEq V] {a₁ b₁ c₁ a₂ b₂ c₂ : V} :
    ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) = {a₁, b₁, c₁, a₂, c₂, b₂} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma isClawFree_and_isDiamondFree_of_tri_ext
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (tri : W → Finset W) (ext : W → W)
    (hcard3 : ∀ u, (tri u).card = 3)
    (hmem_tri : ∀ u, u ∈ tri u)
    (htri_eq : ∀ {u y}, y ∈ tri u → tri y = tri u)
    (hclique : ∀ u y z, y ∈ tri u → z ∈ tri u → y ≠ z → H.Adj y z)
    (hext_invol : ∀ u, ext (ext u) = u)
    (hext_notMem : ∀ u, ext u ∉ tri u)
    (hadj_iff : ∀ u y, H.Adj u y ↔ (y ∈ tri u ∧ y ≠ u) ∨ y = ext u) :
    H.IsClawFree ∧ IsDiamondFree H ∧ H.IsRegularOfDegree 3 ∧
      IsEmpty ((⊤ : SimpleGraph (Fin 4)) ↪g H) := by
  classical
  have hex_pair : ∀ u : W, ∃ y z : W, y ≠ z ∧ y ≠ u ∧ z ≠ u ∧ tri u = {u, y, z} := by
    intro u
    obtain ⟨y, z, hyz, heq⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem (hmem_tri u), hcard3 u] : ((tri u).erase u).card = 2)
    have hy : y ∈ (tri u).erase u := by rw [heq]; simp
    have hz : z ∈ (tri u).erase u := by rw [heq]; simp
    refine ⟨y, z, hyz, (Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp hz).1, ?_⟩
    rw [← Finset.insert_erase (hmem_tri u), heq]
  have hcubic : H.IsRegularOfDegree 3 := by
    intro u
    obtain ⟨y, z, hyz, hyu, hzu, htu⟩ := hex_pair u
    have hw_ne_y : ext u ≠ y := fun h ↦ hext_notMem u (h ▸ (by rw [htu]; simp))
    have hw_ne_z : ext u ≠ z := fun h ↦ hext_notMem u (h ▸ (by rw [htu]; simp))
    have hnb : H.neighborFinset u = {y, z, ext u} := by
      ext q; rw [mem_neighborFinset, hadj_iff, htu]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro (⟨hq | hq | hq, hne⟩ | hq)
        · exact absurd hq hne
        · exact Or.inl hq
        · exact Or.inr (Or.inl hq)
        · exact Or.inr (Or.inr hq)
      · rintro (hq | hq | hq)
        · exact Or.inl ⟨Or.inr (Or.inl hq), hq ▸ hyu⟩
        · exact Or.inl ⟨Or.inr (Or.inr hq), hq ▸ hzu⟩
        · exact Or.inr hq
    rw [← card_neighborFinset_eq_degree, hnb,
      Finset.card_insert_of_notMem (by simp [hyz, hw_ne_y.symm]),
      Finset.card_pair hw_ne_z.symm]
  have hnot_ext_tri : ∀ u y, y ∈ tri u → y ≠ u → ¬ H.Adj (ext u) y := by
    intro u y hy_in hyu hwy
    rcases (hadj_iff (ext u) y).mp hwy with ⟨hy_tri, _⟩ | hy_eq
    · exact hext_notMem u (by rw [← htri_eq hy_in, htri_eq hy_tri]; exact hmem_tri (ext u))
    · exact hyu (hy_eq.trans (hext_invol u))
  have h2 := isClawFree_and_isDiamondFree_of_cubic_triangle_matching hcubic fun u ↦ by
    obtain ⟨y, z, hyz, hyu, hzu, htu⟩ := hex_pair u
    have hy_in : y ∈ tri u := by rw [htu]; simp
    have hz_in : z ∈ tri u := by rw [htu]; simp
    exact ⟨y, z, ext u, hclique u u y (hmem_tri u) hy_in hyu.symm,
      hclique u u z (hmem_tri u) hz_in hzu.symm, (hadj_iff u (ext u)).mpr (Or.inr rfl),
      hclique u y z hy_in hz_in hyz, hnot_ext_tri u y hy_in hyu, hnot_ext_tri u z hz_in hzu⟩
  have hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ↪g H) := ⟨fun e ↦ by
    obtain ⟨y, z, hyz, hyu, _, htu⟩ := hex_pair (e 0)
    have hnot_wy := hnot_ext_tri (e 0) y (by rw [htu]; simp) hyu
    have hmem3 : ∀ i : Fin 3, e i.succ = y ∨ e i.succ = z ∨ e i.succ = ext (e 0) := fun i ↦ by
      have hadj0 : (⊤ : SimpleGraph (Fin 4)).Adj 0 i.succ := by fin_cases i <;> decide
      rcases (hadj_iff (e 0) (e i.succ)).mp (e.map_adj_iff.mpr hadj0) with ⟨hm, hne⟩ | h
      · rw [htu, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h0 | hy | hz
        · exact absurd h0 hne
        · exact Or.inl hy
        · exact Or.inr (Or.inl hz)
      · exact Or.inr (Or.inr h)
    have h12 : e 1 ≠ e 2 := fun h ↦ absurd (e.injective h) (by decide)
    have h13 : e 1 ≠ e 3 := fun h ↦ absurd (e.injective h) (by decide)
    have h23 : e 2 ≠ e 3 := fun h ↦ absurd (e.injective h) (by decide)
    have ha12 : H.Adj (e 1) (e 2) := e.map_adj_iff.mpr (by decide)
    have ha13 : H.Adj (e 1) (e 3) := e.map_adj_iff.mpr (by decide)
    have ha23 : H.Adj (e 2) (e 3) := e.map_adj_iff.mpr (by decide)
    have hm1 := hmem3 0; have hm2 := hmem3 1; have hm3 := hmem3 2
    change e 1 = y ∨ e 1 = z ∨ e 1 = ext (e 0) at hm1
    change e 2 = y ∨ e 2 = z ∨ e 2 = ext (e 0) at hm2
    change e 3 = y ∨ e 3 = z ∨ e 3 = ext (e 0) at hm3
    rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
      rcases hm3 with h3 | h3 | h3 <;>
      (rw [h1] at h12 h13 ha12 ha13; rw [h2] at h12 h23 ha12 ha23;
       rw [h3] at h13 h23 ha13 ha23) <;>
      first | exact h12 rfl | exact h13 rfl | exact h23 rfl |
        exact hnot_wy ha12 | exact hnot_wy ha12.symm |
        exact hnot_wy ha13 | exact hnot_wy ha13.symm |
        exact hnot_wy ha23 | exact hnot_wy ha23.symm⟩
  exact ⟨h2.1, h2.2, hcubic, hnk4⟩

/-- Restriction of the triangle unit `E.triOf u.1` to the induced subtype `{x : V // x ∉ R}`. -/
def triSub (E : TriUnitEnv G) {R : Finset V}
    (hclosed : ∀ u : {x : V // x ∉ R}, ∀ z ∈ E.triOf u.1, z ∉ R)
    (u : {x : V // x ∉ R}) : Finset {x : V // x ∉ R} :=
  (E.triOf u.1).attach.map
    { toFun := fun (z : {y : V // y ∈ E.triOf u.1}) ↦ ⟨z.1, hclosed u z.1 z.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (@Subtype.val V (· ∉ R)) h) }

lemma card_triSub (E : TriUnitEnv G) {R : Finset V}
    (hclosed : ∀ u : {x : V // x ∉ R}, ∀ z ∈ E.triOf u.1, z ∉ R)
    (u : {x : V // x ∉ R}) :
    (triSub E hclosed u).card = (E.triOf u.1).card := by
  simp [triSub]

lemma mem_triSub (E : TriUnitEnv G) {R : Finset V}
    (hclosed : ∀ u : {x : V // x ∉ R}, ∀ z ∈ E.triOf u.1, z ∉ R)
    (u y : {x : V // x ∉ R}) :
    y ∈ triSub E hclosed u ↔ y.1 ∈ E.triOf u.1 := by
  simp only [triSub, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, ha, hay⟩ ↦ (congrArg Subtype.val hay) ▸ ha, fun hy ↦ ⟨y.1, hy, Subtype.ext rfl⟩⟩

lemma triOf_perm [DecidableEq V] (E : TriUnitEnv G) {a x y z : V}
    (hx : x ∈ E.triOf a) (heq : E.triOf a = {x, y, z}) :
    E.triOf x = {x, y, z} :=
  (E.triOf_eq_of_mem hx).trans heq

lemma notMem_two_tris_of_mem_tri [DecidableEq V] (E : TriUnitEnv G) {R : Finset V}
    {a₁ a₂ u q : V} (hR : R = E.triOf a₁ ∪ E.triOf a₂) (hu : u ∉ R) (hq : q ∈ E.triOf u) :
    q ∉ R := by
  rw [hR] at hu ⊢; simp only [Finset.mem_union] at hu ⊢
  rintro (h1 | h2)
  · exact hu (Or.inl (((E.triOf_eq_of_mem hq).symm.trans (E.triOf_eq_of_mem h1)) ▸ E.triOf_mem u))
  · exact hu (Or.inr (((E.triOf_eq_of_mem hq).symm.trans (E.triOf_eq_of_mem h2)) ▸ E.triOf_mem u))

lemma ncard_image_val_union_le {p : V → Prop}
    (B' : Set {x : V // p x}) (S : Finset V) :
    (Subtype.val '' B' ∪ (S : Set V)).ncard ≤ B'.ncard + S.card := by
  calc (Subtype.val '' B' ∪ (S : Set V)).ncard
      ≤ (Subtype.val '' B').ncard + (S : Set V).ncard := Set.ncard_union_le _ _
    _ ≤ B'.ncard + S.card := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

lemma forcingPrefix_succ_eq (B : Set V) (L : List (V × V)) (k : ℕ) (hk : k < L.length) :
    forcingPrefix B L (k + 1) = insert L[k].2 (forcingPrefix B L k) := by
  ext x
  simp only [forcingPrefix_def, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
  tauto

lemma forcingPrefix_ordered_dichotomy (B : Set V) (L : List (V × V)) (x y : V) :
    (∀ k ≤ L.length, y ∈ forcingPrefix B L k → x ∈ forcingPrefix B L k) ∨
      (∀ k ≤ L.length, x ∈ forcingPrefix B L k → y ∈ forcingPrefix B L k) := by
  by_cases h1 : ∀ k ≤ L.length, y ∈ forcingPrefix B L k → x ∈ forcingPrefix B L k
  · exact Or.inl h1
  · right; push Not at h1; obtain ⟨k, hk, hyk, hxk⟩ := h1
    intro m hm hxm
    have hmon : ∀ a b, a ≤ b → forcingPrefix B L a ⊆ forcingPrefix B L b := by
      intro a b hab v hv
      rcases (mem_forcingPrefix B L a v).mp hv with hvB | htake
      · exact (mem_forcingPrefix B L b v).mpr (Or.inl hvB)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htake
        obtain ⟨j, hj, hpj⟩ := List.mem_take_iff_getElem.mp hp
        refine (mem_forcingPrefix B L b _).mpr (Or.inr (List.mem_map.mpr ⟨p, ?_, rfl⟩))
        exact List.mem_take_iff_getElem.mpr ⟨j, by omega, hpj⟩
    have hkm : k ≤ m := by by_contra hlt; exact hxk (hmon m k (by omega) hxm)
    exact hmon k m hkm hyk

lemma prefix_image_mem_of_step {V' : Type*}
    {B' : Set V'} {L' : List (V' × V')} (f : V' → V) (C : Set V)
    (h0 : ∀ x' ∈ B', f x' ∈ C)
    {m : ℕ} (hm : m ≤ L'.length)
    (hstep : ∀ (k : ℕ) (hk : k < L'.length), k < m →
      (∀ x' ∈ forcingPrefix B' L' k, f x' ∈ C) → f L'[k].2 ∈ C) :
    ∀ k ≤ m, ∀ x' ∈ forcingPrefix B' L' k, f x' ∈ C := by
  intro k hk
  induction k with
  | zero => intro x' hx'; rw [forcingPrefix_zero] at hx'; exact h0 x' hx'
  | succ k ih =>
    intro x' hx'
    have hkm : k < m := Nat.lt_of_succ_le hk
    have hk_lt : k < L'.length := hkm.trans_le hm
    rw [forcingPrefix_succ_eq B' L' k hk_lt, Set.mem_insert_iff] at hx'
    rcases hx' with rfl | hx'
    · exact hstep k hk_lt hkm (ih (Nat.le_of_succ_le hk))
    · exact ih (Nat.le_of_succ_le hk) x' hx'

lemma reachable_or_hit_of_walk (R : Finset V) (H : SimpleGraph {x : V // x ∉ R})
    (hlift : ∀ {u v : {x : V // x ∉ R}}, G.Adj u.1 v.1 → H.Adj u v)
    {x y : V} (p : G.Walk x y) (hx : x ∉ R) :
    (∃ hy : y ∉ R, H.Reachable ⟨x, hx⟩ ⟨y, hy⟩) ∨
      ∃ (w : {z : V // z ∉ R}) (r : V), r ∈ R ∧ H.Reachable ⟨x, hx⟩ w ∧ G.Adj w.1 r := by
  induction p with
  | nil => exact Or.inl ⟨hx, Reachable.refl _⟩
  | @cons u v z huv q ih =>
    by_cases hv : v ∈ R
    · exact Or.inr ⟨⟨u, hx⟩, v, hv, Reachable.refl _, huv⟩
    · have hadjH : H.Adj ⟨u, hx⟩ ⟨v, hv⟩ := hlift huv
      rcases ih hv with ⟨hz, hreach⟩ | ⟨w, r, hr, hreach, hwr⟩
      · exact Or.inl ⟨hz, hadjH.reachable.trans hreach⟩
      · exact Or.inr ⟨w, r, hr, hadjH.reachable.trans hreach, hwr⟩

lemma eq_extNbr_of_notMem_two_tris_of_adj [DecidableEq V]
    (E : TriUnitEnv G) {a₁ a₂ u q : V}
    (hu : u ∉ E.triOf a₁ ∪ E.triOf a₂) (hq : q ∈ E.triOf a₁ ∪ E.triOf a₂)
    (hadj : G.Adj u q) : u = E.extNbr q := by
  have hnot_tri : q ∉ E.triOf u := fun hm ↦
    notMem_two_tris_of_mem_tri E rfl hu hm hq
  calc u = E.extNbr (E.extNbr u) := (E.extNbr_invol u).symm
    _ = E.extNbr q := congrArg E.extNbr (E.extNbr_uniq hadj hnot_tri).symm

lemma step_image_mem_of_notMem_R [Finite V] [DecidableEq V]
    (E : TriUnitEnv G) {R : Finset V} {a₁ a₂ : V}
    (hR_tris : R = E.triOf a₁ ∪ E.triOf a₂)
    {H : SimpleGraph {x : V // x ∉ R}}
    (hG_to_H : ∀ u v : {x : V // x ∉ R}, G.Adj u.1 v.1 → H.Adj u v)
    {B : Set V} {B' : Set {x : V // x ∉ R}}
    {L' : List ({x : V // x ∉ R} × {x : V // x ∉ R})} (hL' : H.IsForcingSeq B' L')
    (k : ℕ) (hk : k < L'.length)
    (hprev : ∀ x' ∈ forcingPrefix B' L' k, x'.1 ∈ G.zeroForcingClosure B)
    (hadj_step : G.Adj L'[k].1.1 L'[k].2.1)
    (hR_nbr : ∀ r ∈ R, L'[k].1.1 = E.extNbr r → r ∈ G.zeroForcingClosure B) :
    L'[k].2.1 ∈ G.zeroForcingClosure B := by
  refine step_image_mem_of_forcingPrefix rfl hL' Subtype.val k hk hprev hadj_step
    fun q haq _ hextra ↦ ?_
  by_cases hqR : q ∈ R
  · exact hR_nbr q hqR (eq_extNbr_of_notMem_two_tris_of_adj E
      (hR_tris ▸ L'[k].1.2) (hR_tris ▸ hqR) haq)
  · let q' : {x : V // x ∉ R} := ⟨q, hqR⟩
    have hq'_eq : L'[k].2 = q' := by
      by_contra hne; exact hextra q' (hG_to_H L'[k].1 q' haq) (Ne.symm hne) rfl
    exact False.elim (‹q ≠ L'[k].2.1› (congrArg Subtype.val hq'_eq.symm))

lemma force_ext_of_tri [Finite V] [DecidableEq V]
    (E : TriUnitEnv G) {B : Set V} {a b c d : V}
    (hT : E.triOf a = {a, b, c}) (had : E.extNbr a = d)
    (ha : a ∈ G.zeroForcingClosure B) (hb : b ∈ G.zeroForcingClosure B)
    (hc : c ∈ G.zeroForcingClosure B) :
    d ∈ G.zeroForcingClosure B := by
  refine mem_zeroForcingClosure_of_neighbors ha (had ▸ E.extNbr_adj a) fun q haq hqd ↦ ?_
  rcases (E.adj_iff a q).mp haq with ⟨hq, _⟩ | rfl
  · rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl (G.ne_of_adj haq)
    · exact hb
    · exact hc
  · rw [had] at hqd; exact absurd rfl hqd

lemma force_third_of_tri [Finite V] [DecidableEq V]
    (E : TriUnitEnv G) {B : Set V} {a b c d : V}
    (hT : E.triOf a = {a, b, c}) (hab : a ≠ b) (had : E.extNbr a = d)
    (ha : a ∈ G.zeroForcingClosure B) (hc : c ∈ G.zeroForcingClosure B)
    (hd : d ∈ G.zeroForcingClosure B) :
    b ∈ G.zeroForcingClosure B := by
  refine mem_zeroForcingClosure_of_neighbors ha
    ((E.adj_iff a b).mpr (Or.inl ⟨by rw [hT]; simp, hab.symm⟩)) fun q haq hqb ↦ ?_
  rcases (E.adj_iff a q).mp haq with ⟨hq, _⟩ | rfl
  · rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl (G.ne_of_adj haq)
    · exact absurd rfl hqb
    · exact hc
  · rw [had]; exact hd

end SharedReductionHelpers

section ConfigIReduction

variable {V : Type*} {G : SimpleGraph V}

/-- The reduced graph $G'$ in Configuration I obtained by removing $T_1 \cup T_2$ and adding the
edge $\{d_1, d_2\}$ where $d_1 = \mathrm{ext}(c_1)$ and $d_2 = \mathrm{ext}(c_2)$. -/
private def configIReduced (G : SimpleGraph V) (R : Finset V) (d₁ d₂ : V) :
    SimpleGraph {x : V // x ∉ R} where
  Adj u v := u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = d₁ ∧ v.1 = d₂) ∨ (u.1 = d₂ ∧ v.1 = d₁))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ((G.adj_comm _ _).mp h)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def swapOnePairExt [DecidableEq V] (E : TriUnitEnv G) {R : Finset V} (d₁ d₂ : V)
    (hd₁ : d₁ ∉ R) (hd₂ : d₂ ∉ R)
    (hother : ∀ u : {z : V // z ∉ R}, u.1 ≠ d₁ → u.1 ≠ d₂ → E.extNbr u.1 ∉ R)
    (u : {z : V // z ∉ R}) : {z : V // z ∉ R} :=
  if hu1 : u.1 = d₁ then ⟨d₂, hd₂⟩
  else if hu2 : u.1 = d₂ then ⟨d₁, hd₁⟩
  else ⟨E.extNbr u.1, hother u hu1 hu2⟩

private lemma configIReduced_props [Fintype V] [DecidableEq V] (E : TriUnitEnv G)
    {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (hT₁ : E.triOf a₁ = {a₁, b₁, c₁}) (hT₂ : E.triOf a₂ = {a₂, b₂, c₂})
    (hne12 : E.triOf a₁ ≠ E.triOf a₂)
    (hac1 : a₁ ≠ c₁) (hbc1 : b₁ ≠ c₁)
    (hac2 : a₂ ≠ c₂) (hbc2 : b₂ ≠ c₂)
    (ha12 : E.extNbr a₁ = a₂) (hb12 : E.extNbr b₁ = b₂)
    (hnadj_d12 : ¬ G.Adj (E.extNbr c₁) (E.extNbr c₂)) :
    let R : Finset V := {a₁, b₁, c₁, a₂, b₂, c₂}
    let G' := configIReduced G R (E.extNbr c₁) (E.extNbr c₂)
    G'.IsClawFree ∧ IsDiamondFree G' ∧
      (∀ [DecidableRel G'.Adj], G'.IsRegularOfDegree 3) ∧
      IsEmpty ((⊤ : SimpleGraph (Fin 4)) ↪g G') := by
  classical
  intro R G'
  have ha21 : E.extNbr a₂ = a₁ := by rw [← ha12, E.extNbr_invol]
  have hb21 : E.extNbr b₂ = b₁ := by rw [← hb12, E.extNbr_invol]
  have hdisj : Disjoint (E.triOf a₁) (E.triOf a₂) := E.disjoint_of_ne hne12
  have hnot_in_R : ∀ z : V, z ∉ R ↔ E.triOf z ≠ E.triOf a₁ ∧ E.triOf z ≠ E.triOf a₂ :=
    notMem_two_tris_iff E hT₁ hT₂
  set d₁ := E.extNbr c₁; set d₂ := E.extNbr c₂
  have hd1_inv : E.extNbr d₁ = c₁ := E.extNbr_invol c₁
  have hd2_inv : E.extNbr d₂ = c₂ := E.extNbr_invol c₂
  have hd12 : d₁ ≠ d₂ := fun h ↦
    Finset.disjoint_left.mp hdisj (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁)
      (by rw [hT₂]; simp [show c₁ = c₂ by rw [← hd1_inv, ← hd2_inv, h]] : c₁ ∈ E.triOf a₂)
  have hd1_notR : d₁ ∉ R := by
    rw [hnot_in_R]
    refine ⟨fun h ↦ E.extNbr_notMem c₁ ?_, fun h ↦ ?_⟩
    · rw [E.triOf_eq_of_mem (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁), ← h]; exact E.triOf_mem d₁
    · have hm : d₁ ∈ E.triOf a₂ := h ▸ E.triOf_mem d₁
      rw [hT₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · exact hac1 (Eq.symm (by rw [← hd1_inv, h1, ha21]))
      · exact hbc1 (Eq.symm (by rw [← hd1_inv, h2, hb21]))
      · exact hnadj_d12 (by
          have h : G.Adj c₂ d₂ := E.extNbr_adj c₂; rw [← h3] at h; exact h)
  have hd2_notR : d₂ ∉ R := by
    rw [hnot_in_R]
    refine ⟨fun h ↦ ?_, fun h ↦ E.extNbr_notMem c₂ ?_⟩
    · have hm : d₂ ∈ E.triOf a₁ := h ▸ E.triOf_mem d₂
      rw [hT₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · exact hac2 (Eq.symm (by rw [← hd2_inv, h1, ha12]))
      · exact hbc2 (Eq.symm (by rw [← hd2_inv, h2, hb12]))
      · exact hnadj_d12 (by
          have h : G.Adj c₁ d₁ := E.extNbr_adj c₁; rw [← h3] at h; exact h.symm)
    · rw [E.triOf_eq_of_mem (by rw [hT₂]; simp : c₂ ∈ E.triOf a₂), ← h]; exact E.triOf_mem d₂
  have hclosed : ∀ u : {x : V // x ∉ R}, ∀ z ∈ E.triOf u.1, z ∉ R := fun u z hz ↦ by
    rw [hnot_in_R, E.triOf_eq_of_mem hz]; exact (hnot_in_R u.1).mp u.2
  have hext_notR : ∀ u : {x : V // x ∉ R}, u.1 ≠ d₁ → u.1 ≠ d₂ → E.extNbr u.1 ∉ R := by
    intro u hu1 hu2 hm
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h
    · exact ((hnot_in_R u.1).mp u.2).2 (by rw [← E.extNbr_invol u.1, h, ha12])
    · exact ((hnot_in_R u.1).mp u.2).2 (by
        rw [← E.extNbr_invol u.1, h, hb12]
        exact E.triOf_eq_of_mem (by rw [hT₂]; simp : b₂ ∈ E.triOf a₂))
    · exact hu1 (by rw [← E.extNbr_invol u.1, h])
    · exact ((hnot_in_R u.1).mp u.2).1 (by rw [← E.extNbr_invol u.1, h, ha21])
    · exact ((hnot_in_R u.1).mp u.2).1 (by
        rw [← E.extNbr_invol u.1, h, hb21]
        exact E.triOf_eq_of_mem (by rw [hT₁]; simp : b₁ ∈ E.triOf a₁))
    · exact hu2 (by rw [← E.extNbr_invol u.1, h])
  let ext' := swapOnePairExt E d₁ d₂ hd1_notR hd2_notR hext_notR
  have hmain := isClawFree_and_isDiamondFree_of_tri_ext (H := G')
    (triSub E hclosed) ext'
    (fun u ↦ by rw [card_triSub, (E.triOf_unit u.1).1.2])
    (fun u ↦ (mem_triSub E hclosed u u).mpr (E.triOf_mem u.1))
    (fun {u y} hy ↦ by
      rw [mem_triSub] at hy; ext z; rw [mem_triSub, mem_triSub, E.triOf_eq_of_mem hy])
    (fun u y z hy hz hyz ↦ by
      rw [mem_triSub] at hy hz
      exact ⟨hyz, Or.inl ((E.triOf_unit u.1).1.isClique hy hz (fun h ↦ hyz (Subtype.ext h)))⟩)
    (fun u ↦ by
      have h1 : E.extNbr u.1 ≠ d₁ := fun h ↦
        u.2 (by rw [← E.extNbr_invol u.1, h, hd1_inv]; simp [R])
      have h2 : E.extNbr u.1 ≠ d₂ := fun h ↦
        u.2 (by rw [← E.extNbr_invol u.1, h, hd2_inv]; simp [R])
      apply Subtype.ext; simp only [ext', swapOnePairExt]
      split_ifs <;> dsimp only at * <;> simp_all [E.extNbr_invol])
    (fun u hm ↦ by
      rw [mem_triSub] at hm
      simp only [ext', swapOnePairExt] at hm
      split_ifs at hm with h1 h2
      · exact hnadj_d12 ((E.triOf_unit d₁).1.isClique (E.triOf_mem d₁) (h1 ▸ hm) hd12)
      · exact hnadj_d12 ((E.triOf_unit d₂).1.isClique (E.triOf_mem d₂) (h2 ▸ hm) hd12.symm).symm
      · exact E.extNbr_notMem u.1 hm)
    (fun u y ↦ by
      rw [mem_triSub]
      refine ⟨fun ⟨hne, hadj⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hadj with hadjG | ⟨hu1, hy2⟩ | ⟨hu2, hy1⟩
        · rcases (E.adj_iff u.1 y.1).mp hadjG with ⟨hy_tri, _⟩ | hy_ext
          · exact Or.inl ⟨hy_tri, hne.symm⟩
          · have h1 : u.1 ≠ d₁ := fun h ↦ y.2 (by rw [hy_ext, h, hd1_inv]; simp [R])
            have h2 : u.1 ≠ d₂ := fun h ↦ y.2 (by rw [hy_ext, h, hd2_inv]; simp [R])
            exact Or.inr (Subtype.ext
              (by simp [ext', swapOnePairExt, h1, h2, hy_ext]))
        · have hu1' : u.1 = d₁ := hu1
          exact Or.inr (Subtype.ext
            (by simp [ext', swapOnePairExt, hu1', hy2]; rfl))
        · have hu2' : u.1 = d₂ := hu2
          exact Or.inr (Subtype.ext
            (by simp [ext', swapOnePairExt, hu2', hd12.symm, hy1]; rfl))
      · rcases h with ⟨hy_tri, hyu⟩ | rfl
        · exact ⟨hyu.symm, Or.inl ((E.triOf_unit u.1).1.isClique (E.triOf_mem u.1) hy_tri
            (fun h ↦ hyu (Subtype.ext h.symm)))⟩
        · simp only [ext', swapOnePairExt]
          split_ifs with h1 h2
          · exact ⟨fun h ↦ hd12 (h1.symm.trans (congrArg Subtype.val h)), Or.inr (Or.inl ⟨h1, rfl⟩)⟩
          · exact ⟨fun h ↦ hd12 ((congrArg Subtype.val h).symm.trans h2),
              Or.inr (Or.inr ⟨h2, rfl⟩)⟩
          · refine ⟨fun h ↦ E.extNbr_notMem u.1 ?_, Or.inl (E.extNbr_adj u.1)⟩
            have h' : u.1 = E.extNbr u.1 := congrArg Subtype.val h
            rw [← h']; exact E.triOf_mem u.1)
  exact ⟨hmain.1, hmain.2.1, fun {inst} ↦ Subsingleton.elim inst _ ▸ hmain.2.2.1, hmain.2.2.2⟩

private lemma configI_lift_of_le [Fintype V] [DecidableEq V]
    (E : TriUnitEnv G) {R : Finset V}
    {x₁ y₁ z₁ x₂ y₂ z₂ w₁ w₂ : V}
    {G' : SimpleGraph {x : V // x ∉ R}}
    {B' : Set {x : V // x ∉ R}} {L' : List ({x : V // x ∉ R} × {x : V // x ∉ R})}
    (hw1_notR : w₁ ∉ R) (hw2_notR : w₂ ∉ R)
    (hR_eq : R = {x₁, y₁, z₁, x₂, y₂, z₂})
    (hTx₁ : E.triOf x₁ = {x₁, y₁, z₁}) (hTx₂ : E.triOf x₂ = {x₂, y₂, z₂})
    (hxy1 : x₁ ≠ y₁) (hxz1 : x₁ ≠ z₁) (hyz1 : y₁ ≠ z₁)
    (hxy2 : x₂ ≠ y₂) (hxz2 : x₂ ≠ z₂) (hyz2 : y₂ ≠ z₂)
    (hx12 : E.extNbr x₁ = x₂) (hx21 : E.extNbr x₂ = x₁)
    (hy12 : E.extNbr y₁ = y₂) (hy21 : E.extNbr y₂ = y₁)
    (hz1w1 : E.extNbr z₁ = w₁) (hz2w2 : E.extNbr z₂ = w₂)
    (hG'_adj : ∀ u v : {x : V // x ∉ R}, G'.Adj u v ↔
      u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = w₁ ∧ v.1 = w₂) ∨ (u.1 = w₂ ∧ v.1 = w₁)))
    (hL' : G'.IsForcingSeq B' L')
    (huniv' : B' ∪ {v | v ∈ L'.map Prod.snd} = Set.univ)
    (hcard6 : 6 ≤ Fintype.card V) (hB'_card : B'.ncard ≤ (Fintype.card V - 6) / 3)
    (hord : ∀ k ≤ L'.length,
      ⟨w₂, hw2_notR⟩ ∈ forcingPrefix B' L' k → ⟨w₁, hw1_notR⟩ ∈ forcingPrefix B' L' k) :
    G.zeroForcingNumber ≤ Fintype.card V / 3 := by
  classical
  let B : Set V := Subtype.val '' B' ∪ ({x₁, z₁} : Finset V)
  let C := G.zeroForcingClosure B
  let w₁' : {x : V // x ∉ R} := ⟨w₁, hw1_notR⟩
  let w₂' : {x : V // x ∉ R} := ⟨w₂, hw2_notR⟩
  have hR_tris : R = E.triOf x₁ ∪ E.triOf x₂ := by
    rw [hR_eq, hTx₁, hTx₂]; ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
  have hex_w1 : ∃ k, k ≤ L'.length ∧ w₁' ∈ forcingPrefix B' L' k :=
    ⟨L'.length, le_rfl,
      by rw [forcingPrefix_of_length_le B' L' le_rfl, huniv']; exact Set.mem_univ _⟩
  let m := Nat.find hex_w1
  obtain ⟨hm_le, hw1'_in⟩ := Nat.find_spec hex_w1
  have hpref1 : ∀ k ≤ m, ∀ u' ∈ forcingPrefix B' L' k, u'.1 ∈ C := by
    refine prefix_image_mem_of_step Subtype.val C
      (fun u' hu' ↦ G.subset_zeroForcingClosure B (Or.inl ⟨u', hu', rfl⟩)) hm_le
      fun k hk hk_lt hprev ↦ ?_
    have hzf := hL' ⟨k, hk⟩
    have hw1_not_k : w₁' ∉ forcingPrefix B' L' k := fun hw1_k ↦
      Nat.find_min hex_w1 hk_lt ⟨hk.le, hw1_k⟩
    have hu'_ne1 : L'[k].1 ≠ w₁' := fun h ↦ hw1_not_k (h ▸ hzf.1)
    have hu'_ne2 : L'[k].1 ≠ w₂' := fun h ↦ by
      have hw2_k : ⟨w₂, hw2_notR⟩ ∈ forcingPrefix B' L' k := by
        change w₂' ∈ forcingPrefix B' L' k; exact h ▸ hzf.1
      exact hw1_not_k (hord k hk.le hw2_k)
    have hadj_step : G.Adj L'[k].1.1 L'[k].2.1 := by
      rcases (hG'_adj L'[k].1 L'[k].2).mp hzf.2.2.1 with ⟨_, h | h | h⟩
      · exact h
      · exact absurd (Subtype.ext h.1) hu'_ne1
      · exact absurd (Subtype.ext h.1) hu'_ne2
    refine step_image_mem_of_notMem_R E hR_tris
      (fun u v huv ↦ (hG'_adj u v).mpr
        ⟨fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h), Or.inl huv⟩)
      hL' k hk hprev hadj_step fun q hqR hu_eq ↦ ?_
    rw [hR_eq] at hqR; simp only [Finset.mem_insert, Finset.mem_singleton] at hqR
    rcases hqR with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (L'[k].1.2 (by rw [hu_eq, hx12, hR_eq]; simp))
    · exact False.elim (L'[k].1.2 (by rw [hu_eq, hy12, hR_eq]; simp))
    · exact False.elim (hu'_ne1 (Subtype.ext (hu_eq.trans hz1w1)))
    · exact False.elim (L'[k].1.2 (by rw [hu_eq, hx21, hR_eq]; simp))
    · exact False.elim (L'[k].1.2 (by rw [hu_eq, hy21, hR_eq]; simp))
    · exact False.elim (hu'_ne2 (Subtype.ext (hu_eq.trans hz2w2)))
  have hw1_C : w₁ ∈ C := hpref1 _ le_rfl w₁' hw1'_in
  have hx1_C : x₁ ∈ C := G.subset_zeroForcingClosure B (Or.inr (by simp))
  have hz1_C : z₁ ∈ C := G.subset_zeroForcingClosure B (Or.inr (by simp))
  have hy1_C : y₁ ∈ C := force_third_of_tri E
    (triOf_perm E (by rw [hTx₁]; simp) (by rw [hTx₁]; ext; simp; tauto))
    hyz1.symm hz1w1 hz1_C hx1_C hw1_C
  have hx2_C : x₂ ∈ C := force_ext_of_tri E hTx₁ hx12 hx1_C hy1_C hz1_C
  have hy2_C : y₂ ∈ C := force_ext_of_tri E
    (triOf_perm E (by rw [hTx₁]; simp) (by rw [hTx₁]; ext; simp; tauto)) hy12 hy1_C hx1_C hz1_C
  have hz2_C : z₂ ∈ C := force_third_of_tri E
    (triOf_perm E (E.triOf_mem x₂) (by rw [hTx₂]; ext; simp; tauto)) hxz2 hx21 hx2_C hy2_C hx1_C
  have hw2_C : w₂ ∈ C := force_ext_of_tri E
    (triOf_perm E (by rw [hTx₂]; simp) (by rw [hTx₂]; ext; simp; tauto)) hz2w2 hz2_C hx2_C hy2_C
  have hR_sub_C : ∀ r ∈ R, r ∈ C := by
    intro r hr; rw [hR_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hall_L' : ∀ k ≤ L'.length, ∀ u' ∈ forcingPrefix B' L' k, u'.1 ∈ C := by
    refine prefix_image_mem_of_step Subtype.val C
      (fun u' hu' ↦ G.subset_zeroForcingClosure B (Or.inl ⟨u', hu', rfl⟩)) le_rfl
      fun k hk _ hprev ↦ ?_
    rcases (hG'_adj L'[k].1 L'[k].2).mp (hL' ⟨k, hk⟩).2.2.1 with ⟨_, hadjG | ⟨_, hv⟩ | ⟨_, hv⟩⟩
    · exact step_image_mem_of_notMem_R E hR_tris
        (fun u v huv ↦ (hG'_adj u v).mpr
          ⟨fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h), Or.inl huv⟩)
        hL' k hk hprev hadjG fun r hr _ ↦ hR_sub_C r hr
    · rw [hv]; exact hw2_C
    · rw [hv]; exact hw1_C
  have hB_zf : G.IsZeroForcingSet B := by
    rw [isZeroForcingSet_iff]; ext v; simp only [Set.mem_univ, iff_true]
    by_cases hvR : v ∈ R
    · exact hR_sub_C v hvR
    · exact hall_L' L'.length le_rfl ⟨v, hvR⟩
        (by rw [forcingPrefix_of_length_le B' L' le_rfl, huniv']; exact Set.mem_univ _)
  have hB_le : B.ncard ≤ B'.ncard + 2 :=
    (ncard_image_val_union_le B' _).trans (Nat.add_le_add_left Finset.card_le_two _)
  exact (G.zeroForcingNumber_le_of_isZeroForcingSet hB_zf).trans (by omega)

/-- Inductive bound $Z(G) \le \lfloor n / 3 \rfloor$ when $G$ contains Configuration I. -/
theorem zeroForcingNumber_le_of_configI.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 18 ≤ Fintype.card V)
    (E : TriUnitEnv G) (hcfg : HasConfigI E)
    (ih : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → H.IsClawFree → IsDiamondFree H → H.IsRegularOfDegree 3 →
      12 ≤ Fintype.card W → Fintype.card W < Fintype.card V →
      H.zeroForcingNumber ≤ Fintype.card W / 3) :
    G.zeroForcingNumber ≤ Fintype.card V / 3 := by
  classical
  obtain ⟨a₁, b₁, c₁, a₂, b₂, c₂, hT₁, hT₂, hne12,
    hab1, hac1, hbc1, hab2, hac2, hbc2, ha12, hb12, hnadj_d12⟩ := hcfg
  obtain ⟨R, hR⟩ : ∃ R : Finset V, R = {a₁, b₁, c₁, a₂, b₂, c₂} := ⟨_, rfl⟩
  obtain ⟨d₁, hd1⟩ : ∃ d₁ : V, d₁ = E.extNbr c₁ := ⟨_, rfl⟩
  obtain ⟨d₂, hd2⟩ : ∃ d₂ : V, d₂ = E.extNbr c₂ := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph {x : V // x ∉ R}, G' = configIReduced G R d₁ d₂ := ⟨_, rfl⟩
  have hnadj' : ¬ G.Adj d₁ d₂ := hd1 ▸ hd2 ▸ hnadj_d12
  have hdisj : Disjoint (E.triOf a₁) (E.triOf a₂) := E.disjoint_of_ne hne12
  have hR_card : R.card = 6 :=
    hR ▸ card_six_of_two_tris (hT₁ ▸ hT₂ ▸ hdisj) hab1 hac1 hbc1 hab2 hac2 hbc2
  have hV'_card : Fintype.card {x : V // x ∉ R} = Fintype.card V - 6 := card_sub_six_eq hR_card
  have ha21 : E.extNbr a₂ = a₁ := by rw [← ha12, E.extNbr_invol]
  have hb21 : E.extNbr b₂ = b₁ := by rw [← hb12, E.extNbr_invol]
  have hd1_inv : E.extNbr d₁ = c₁ := by rw [hd1, E.extNbr_invol]
  have hd2_inv : E.extNbr d₂ = c₂ := by rw [hd2, E.extNbr_invol]
  have hnot_in_R : ∀ z : V, z ∉ R ↔ E.triOf z ≠ E.triOf a₁ ∧ E.triOf z ≠ E.triOf a₂ := by
    rw [hR]; exact notMem_two_tris_iff E hT₁ hT₂
  have hd12 : d₁ ≠ d₂ := fun h ↦ Finset.disjoint_left.mp hdisj
    (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁)
    (by rw [hT₂]; simp [show c₁ = c₂ by rw [← hd1_inv, ← hd2_inv, h]] : c₁ ∈ E.triOf a₂)
  have hd1_notR : d₁ ∉ R := by
    rw [hnot_in_R]
    refine ⟨fun h ↦ E.extNbr_notMem c₁ ?_, fun h ↦ ?_⟩
    · rw [← hd1, E.triOf_eq_of_mem (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁), ← h]
      exact E.triOf_mem d₁
    · have hm : d₁ ∈ E.triOf a₂ := h ▸ E.triOf_mem d₁
      rw [hT₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · exact hac1 (Eq.symm (by rw [← hd1_inv, h1, ha21]))
      · exact hbc1 (Eq.symm (by rw [← hd1_inv, h2, hb21]))
      · have hd2_c1 : d₂ = c₁ := by rw [hd2, ← h3, hd1_inv]
        have hadj_c2_c1 : G.Adj c₂ c₁ := by
          have h := (E.extNbr_adj c₁).symm
          rw [← hd1, h3] at h
          exact h
        exact hnadj' (by rw [h3, hd2_c1]; exact hadj_c2_c1)
  have hd2_notR : d₂ ∉ R := by
    rw [hnot_in_R]
    refine ⟨fun h ↦ ?_, fun h ↦ E.extNbr_notMem c₂ ?_⟩
    · have hm : d₂ ∈ E.triOf a₁ := h ▸ E.triOf_mem d₂
      rw [hT₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · exact hac2 (Eq.symm (by rw [← hd2_inv, h1, ha12]))
      · exact hbc2 (Eq.symm (by rw [← hd2_inv, h2, hb12]))
      · have hd1_c2 : d₁ = c₂ := by rw [hd1, ← h3, hd2_inv]
        have hadj_c2_c1 : G.Adj c₂ c₁ := by
          have h := E.extNbr_adj c₂
          rw [← hd2, h3] at h
          exact h
        exact hnadj' (by rw [hd1_c2, h3]; exact hadj_c2_c1)
    · rw [← hd2, E.triOf_eq_of_mem (by rw [hT₂]; simp : c₂ ∈ E.triOf a₂), ← h]
      exact E.triOf_mem d₂
  let d₁' : {x : V // x ∉ R} := ⟨d₁, hd1_notR⟩
  let d₂' : {x : V // x ∉ R} := ⟨d₂, hd2_notR⟩
  have hG'_iff : ∀ u v : {x : V // x ∉ R}, G'.Adj u v ↔
      u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = d₁ ∧ v.1 = d₂) ∨ (u.1 = d₂ ∧ v.1 = d₁)) := by
    intro u v; rw [hG']; exact Iff.rfl
  have hadj_d12' : G'.Adj d₁' d₂' :=
    (hG'_iff d₁' d₂').mpr ⟨fun h ↦ hd12 (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hG'_conn : G'.Connected := by
    have : Nonempty {x : V // x ∉ R} := ⟨d₁'⟩
    refine ⟨fun u v ↦ ?_⟩
    have hto1 : ∀ u : {x : V // x ∉ R}, G'.Reachable u d₁' := by
      intro u; obtain ⟨p⟩ := hconn u.1 d₁
      rcases reachable_or_hit_of_walk R G'
        (fun {x y} hxy ↦ (hG'_iff _ _).mpr
          ⟨fun h ↦ G.ne_of_adj hxy (congrArg Subtype.val h), Or.inl hxy⟩)
        p u.2 with ⟨_, hreach⟩ | ⟨w, r, hr, hreach, hwr⟩
      · exact hreach
      · have hr_not_tri : r ∉ E.triOf w.1 := fun hm ↦
          notMem_two_tris_of_mem_tri E (a₁ := a₁) (a₂ := a₂)
            (by rw [hR, hT₁, hT₂]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_union]; tauto) w.2 hm hr
        have hw_eq : w.1 = E.extNbr r := by rw [E.extNbr_uniq hwr hr_not_tri, E.extNbr_invol]
        rw [hR] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (w.2 (by rw [hw_eq, ha12, hR]; simp))
        · exact False.elim (w.2 (by rw [hw_eq, hb12, hR]; simp))
        · exact (Subtype.ext (hw_eq.trans hd1.symm) : w = d₁') ▸ hreach
        · exact False.elim (w.2 (by rw [hw_eq, ha21, hR]; simp))
        · exact False.elim (w.2 (by rw [hw_eq, hb21, hR]; simp))
        · exact hreach.trans
            ((Subtype.ext (hw_eq.trans hd2.symm) : w = d₂') ▸ hadj_d12'.symm.reachable)
    exact (hto1 u).trans (hto1 v).symm
  have hprops := configIReduced_props E hT₁ hT₂ hne12 hac1 hbc1 hac2 hbc2 ha12 hb12 hnadj_d12
  dsimp only at hprops
  rw [← hR, ← hd1, ← hd2, ← hG'] at hprops
  have hG'_zf : G'.zeroForcingNumber ≤ (Fintype.card V - 6) / 3 := by
    rw [← hV'_card]
    exact ih G' hG'_conn hprops.1 hprops.2.1 hprops.2.2.1
      (by rw [hV'_card]; omega) (by rw [hV'_card]; omega)
  obtain ⟨B', hB'_zf, hB'_card⟩ := G'.exists_isZeroForcingSet_ncard_eq
  obtain ⟨L', hL', _, _, huniv', _⟩ := G'.exists_isForcingSeq_of_isZeroForcingSet hB'_zf
  rcases forcingPrefix_ordered_dichotomy B' L' d₁' d₂' with h12 | h21
  · exact configI_lift_of_le E hd1_notR hd2_notR hR hT₁ hT₂ hab1 hac1 hbc1 hab2 hac2 hbc2
      ha12 ha21 hb12 hb21 hd1.symm hd2.symm hG'_iff hL' huniv' (by omega) (by omega) h12
  · exact configI_lift_of_le E hd2_notR hd1_notR (hR.trans hex6_swap12) hT₂ hT₁
      hab2 hac2 hbc2 hab1 hac1 hbc1 ha21 ha12 hb21 hb12 hd2.symm hd1.symm
      (fun u v ↦ (hG'_iff u v).trans (by tauto)) hL' huniv' (by omega) (by omega) h21

end ConfigIReduction

end Papers.arxiv_2607_12890

end
