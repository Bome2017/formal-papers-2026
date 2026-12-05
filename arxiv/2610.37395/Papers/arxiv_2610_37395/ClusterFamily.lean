module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weining Zhu, "Code uniqueness of 4-cell
   connected disjoint clusters in spatial chromatic model", arXiv:2610.37395 (v1),
   https://arxiv.org/abs/2610.37395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2610_37395.ClusterEmbedding
public import Papers.arxiv_2610_37395.ClusterTemplates

/-!
# Classification of 4-Cell Connected Clusters via Canonical Templates

Formalizes the structural classification theorem representing every 4-cell connected (4-cc)
cluster in `Fin n` via one of the 60 canonical templates of `ClusterTemplates` lifted along a
strictly monotone value embedding into `Fin (n + 6)`, following Weining Zhu, *"Code uniqueness of
4-cell connected disjoint clusters in spatial chromatic model"* (`arXiv:2610.37395v1`).

## Main declarations

- `movedSubcodes`, `movedSubcodes_nonempty_of_isMCCCluster`:
  the finite set of subcode values in `Fin n` whose locations vary across a cluster.
- `exists_canonicalCluster60_representation`:
  every 4-cc cluster in `Fin n` embeds into `Fin (n + 6)` as a lifted canonical 4-cc template
  anchored at its minimum moved subcode and preserving consecutive transition intervals.

## Source correspondence

- `arXiv:2610.37395v1` (`SCM4CellCode.tex`):
  - Graph-theoretic classification into the five neighbor-group configurations `(G21, G3)`,
    `(G11, G22)`, `(G11, G11)`, `(G21, G21)`, `(G11, G21)` and reduction of general transition
    intervals and bases to the 6-element canonical model (Section 3.1, Eq. (8), lines 284--335,
    and Section 3.2, Eq. (17), lines 437--465): `exists_canonicalCluster60_representation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37395

section Classification4CC

/-- The set of subcode values in `Fin n` moved between at least two component cells of `z`. -/
def movedSubcodes {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun a : Fin n ↦ ∃ c₁ ∈ z, ∃ c₂ ∈ z, c₁.symm a ≠ c₂.symm a

/-- Unfolding lemma for `movedSubcodes`. -/
lemma movedSubcodes_def {n : ℕ} (z : Finset (Equiv.Perm (Fin n))) :
    movedSubcodes z =
      Finset.univ.filter fun a : Fin n ↦ ∃ c₁ ∈ z, ∃ c₂ ∈ z, c₁.symm a ≠ c₂.symm a :=
  rfl

/-- Every 4-cc cluster moves at least one subcode value. -/
lemma movedSubcodes_nonempty_of_isMCCCluster {n : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster 4 z) : (movedSubcodes z).Nonempty := by
  have hlt : 1 < z.card := by rw [hz.1]; omega
  rcases Finset.one_lt_card.mp hlt with ⟨c₁, hc₁, c₂, hc₂, hne⟩
  have hsymm : (c₁.symm : Fin n → Fin n) ≠ (c₂.symm : Fin n → Fin n) :=
    fun h ↦ hne (Equiv.symm_bijective.injective (DFunLike.coe_injective h))
  rcases Function.ne_iff.mp hsymm with ⟨a, ha⟩
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, c₁, hc₁, c₂, hc₂, ha⟩⟩

private lemma mem_movedSubcodes_of_valueTransition {n : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    {c₁ c₂ : Equiv.Perm (Fin n)} (hc₁ : c₁ ∈ z) (hc₂ : c₂ ∈ z) {u w : Fin n}
    (huw : u ≠ w) (heq : c₂ = valueTransition c₁ u w) :
    u ∈ movedSubcodes z ∧ w ∈ movedSubcodes z := by
  have hsymm : c₂.symm = c₁.symm * Equiv.swap u w := by
    rw [heq, valueTransition_def, ← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, mul_inv_rev]; simp
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, c₁, hc₁, c₂, hc₂, ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, c₁, hc₁, c₂, hc₂, ?_⟩⟩
  · rw [hsymm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
    exact fun h ↦ huw (c₁.symm.injective h)
  · rw [hsymm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
    exact fun h ↦ huw (c₁.symm.injective h.symm)

private lemma walk_exists_edge_symm_ne {n : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    {a : Fin n} {u v : (z : Set (Equiv.Perm (Fin n)))}
    (p : ((scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))).Walk u v)
    (hne : u.1.symm a ≠ v.1.symm a) :
    ∃ d₀ ∈ z, ∃ d₁ ∈ z, scmAdj d₀ d₁ ∧ d₀.symm a ≠ d₁.symm a := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons x y w hadj p' ih =>
    by_cases hxy : x.1.symm a = y.1.symm a
    · exact ih (hxy ▸ hne)
    · exact ⟨x.1, x.2, y.1, y.2, hadj, hxy⟩

private lemma exists_min_edge_of_isMCCCluster {n : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster 4 z) (hne : (movedSubcodes z).Nonempty) :
    ∃ d₀ ∈ z, ∃ d₁ ∈ z, ∃ (a₀ : ℕ) (ha₀ : a₀ + 1 < n),
      ((movedSubcodes z).min' hne : ℕ) = a₀ ∧
      d₁ = valueTransition d₀ ⟨a₀, Nat.lt_of_succ_lt ha₀⟩ ⟨a₀ + 1, ha₀⟩ := by
  let amin := (movedSubcodes z).min' hne
  have hamin_mem : amin ∈ movedSubcodes z := Finset.min'_mem (movedSubcodes z) hne
  rcases (Finset.mem_filter.mp hamin_mem).2 with ⟨c₁, hc₁, c₂, hc₂, hsymm_ne⟩
  rcases hz.2.preconnected ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ with ⟨p⟩
  rcases walk_exists_edge_symm_ne p hsymm_ne with ⟨d₀, hd₀, d₁, hd₁, hadj, hd_ne⟩
  rcases hadj with ⟨b, hb, heq⟩
  let u : Fin n := ⟨b, Nat.lt_of_succ_lt hb⟩
  let w : Fin n := ⟨b + 1, hb⟩
  have huw : u ≠ w := by
    intro h; have := congrArg Fin.val h; dsimp [u, w] at this; omega
  have hmem := mem_movedSubcodes_of_valueTransition hd₀ hd₁ huw heq
  have hle : amin ≤ u := Finset.min'_le (movedSubcodes z) u hmem.1
  have hor : amin = u ∨ amin = w := by
    by_contra hnot
    push Not at hnot
    have hsymm : d₁.symm = d₀.symm * Equiv.swap u w := by
      rw [heq, valueTransition_def, ← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, mul_inv_rev]
      simp; rfl
    apply hd_ne
    rw [hsymm, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
  have hab : amin.val = b := by
    rcases hor with h1 | h2
    · exact congrArg Fin.val h1
    · have h2v : amin.val = b + 1 := congrArg Fin.val h2
      have hlev : amin.val ≤ b := hle
      omega
  exact ⟨d₀, hd₀, d₁, hd₁, b, hb, hab, heq⟩

private lemma walk_exists_edge_out_of_set {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u w : V} (p : G.Walk u w) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact absurd hu hw
  | @cons x y z hadj p' ih =>
    by_cases hy : y ∈ S
    · exact ih hy hw
    · exact ⟨x, hu, y, hy, hadj⟩

private lemma decompose_connected4_from_edge {m : ℕ} {z' : Finset (Equiv.Perm (Fin m))}
    (hz' : IsMCCCluster 4 z') {c₀ c₁ : Equiv.Perm (Fin m)}
    (hc₀ : c₀ ∈ z') (hc₁ : c₁ ∈ z') (hc01 : c₀ ≠ c₁) :
    ∃ x y : Equiv.Perm (Fin m),
      z' = {c₀, c₁, x, y} ∧ x ≠ c₀ ∧ x ≠ c₁ ∧ y ≠ c₀ ∧ y ≠ c₁ ∧ x ≠ y ∧
      ((scmAdj c₁ x ∧ scmAdj x y) ∨
       (scmAdj c₀ x ∧ scmAdj x y) ∨
       (scmAdj c₀ x ∧ scmAdj c₀ y) ∨
       (scmAdj c₁ x ∧ scmAdj c₁ y) ∨
       (scmAdj c₀ x ∧ scmAdj c₁ y)) := by
  let rest := z' \ {c₀, c₁}
  have hsub : ({c₀, c₁} : Finset (Equiv.Perm (Fin m))) ⊆ z' := by
    intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hcard_rest : rest.card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hz'.1, Finset.card_pair hc01]
  rcases Finset.card_eq_two.mp hcard_rest with ⟨x₀, y₀, hxy₀, hrest_eq⟩
  have hmem_rest : ∀ w : Equiv.Perm (Fin m), w ∈ rest ↔ w = x₀ ∨ w = y₀ := by
    intro w; rw [hrest_eq]; simp
  have hx₀ : x₀ ∈ z' ∧ x₀ ≠ c₀ ∧ x₀ ≠ c₁ := by
    have h := (hmem_rest x₀).mpr (Or.inl rfl)
    simp only [rest, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hy₀ : y₀ ∈ z' ∧ y₀ ≠ c₀ ∧ y₀ ≠ c₁ := by
    have h := (hmem_rest y₀).mpr (Or.inr rfl)
    simp only [rest, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hz_eq0 : z' = {c₀, c₁, x₀, y₀} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases hw0 : w = c₀
      · exact Or.inl hw0
      · by_cases hw1 : w = c₁
        · exact Or.inr (Or.inl hw1)
        · have hwr : w ∈ rest := Finset.mem_sdiff.mpr ⟨hw, by simp [hw0, hw1]⟩
          rcases (hmem_rest w).mp hwr with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact hc₀
      · exact hc₁
      · exact hx₀.1
      · exact hy₀.1
  let S₁ : Set (z' : Set (Equiv.Perm (Fin m))) := {v | v.1 = c₀ ∨ v.1 = c₁}
  rcases hz'.2.preconnected ⟨c₀, hc₀⟩ ⟨x₀, hx₀.1⟩ with ⟨p₁⟩
  rcases walk_exists_edge_out_of_set (S := S₁) p₁ (Or.inl rfl)
    (fun h ↦ by cases h with | inl h => exact hx₀.2.1 h | inr h => exact hx₀.2.2 h) with
    ⟨u₁, hu₁, v₁, hv₁, hadj₁⟩
  have hv₁_cases : v₁.1 = x₀ ∨ v₁.1 = y₀ := by
    have hv₁_mem : v₁.1 ∈ ({c₀, c₁, x₀, y₀} : Finset (Equiv.Perm (Fin m))) := hz_eq0 ▸ v₁.2
    have hnot1 : v₁.1 ≠ c₀ := fun h ↦ hv₁ (Or.inl h)
    have hnot2 : v₁.1 ≠ c₁ := fun h ↦ hv₁ (Or.inr h)
    simp only [Finset.mem_insert, Finset.mem_singleton, hnot1, hnot2, false_or] at hv₁_mem
    exact hv₁_mem
  have hex_x : ∃ x y : Equiv.Perm (Fin m),
      z' = {c₀, c₁, x, y} ∧ x ≠ c₀ ∧ x ≠ c₁ ∧ y ≠ c₀ ∧ y ≠ c₁ ∧ x ≠ y ∧
      (scmAdj c₀ x ∨ scmAdj c₁ x) := by
    rcases hv₁_cases with hvx | hvy
    · refine ⟨x₀, y₀, hz_eq0, hx₀.2.1, hx₀.2.2, hy₀.2.1, hy₀.2.2, hxy₀, ?_⟩
      rcases hu₁ with hu0 | hu1
      · left; exact hu0 ▸ hvx ▸ hadj₁
      · right; exact hu1 ▸ hvx ▸ hadj₁
    · have hz_swap : z' = {c₀, c₁, y₀, x₀} := by
        rw [hz_eq0]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨y₀, x₀, hz_swap, hy₀.2.1, hy₀.2.2, hx₀.2.1, hx₀.2.2, hxy₀.symm, ?_⟩
      rcases hu₁ with hu0 | hu1
      · left; exact hu0 ▸ hvy ▸ hadj₁
      · right; exact hu1 ▸ hvy ▸ hadj₁
  rcases hex_x with ⟨x, y, hz_eq, hx0, hx1, hy0, hy1, hxy, hadj_x⟩
  have hy_mem : y ∈ z' := by rw [hz_eq]; simp
  let S₂ : Set (z' : Set (Equiv.Perm (Fin m))) := {v | v.1 = c₀ ∨ v.1 = c₁ ∨ v.1 = x}
  rcases hz'.2.preconnected ⟨c₀, hc₀⟩ ⟨y, hy_mem⟩ with ⟨p₂⟩
  rcases walk_exists_edge_out_of_set (S := S₂) p₂ (Or.inl rfl)
    (fun h ↦ by
      rcases h with h | h | h
      · exact hy0 h
      · exact hy1 h
      · exact hxy.symm h) with ⟨u₂, hu₂, v₂, hv₂, hadj₂⟩
  have hv₂_eq : v₂.1 = y := by
    have hv₂_mem : v₂.1 ∈ ({c₀, c₁, x, y} : Finset (Equiv.Perm (Fin m))) := hz_eq ▸ v₂.2
    have hnot1 : v₂.1 ≠ c₀ := fun h ↦ hv₂ (Or.inl h)
    have hnot2 : v₂.1 ≠ c₁ := fun h ↦ hv₂ (Or.inr (Or.inl h))
    have hnot3 : v₂.1 ≠ x := fun h ↦ hv₂ (Or.inr (Or.inr h))
    simp only [Finset.mem_insert, Finset.mem_singleton, hnot1, hnot2, hnot3,
      false_or] at hv₂_mem
    exact hv₂_mem
  have hadj_y : scmAdj c₀ y ∨ scmAdj c₁ y ∨ scmAdj x y := by
    rcases hu₂ with hu0 | hu1 | hux
    · left; exact hu0 ▸ hv₂_eq ▸ hadj₂
    · right; left; exact hu1 ▸ hv₂_eq ▸ hadj₂
    · right; right; exact hux ▸ hv₂_eq ▸ hadj₂
  rcases hadj_x with h0x | h1x
  · rcases hadj_y with h0y | h1y | hxy_adj
    · exact ⟨x, y, hz_eq, hx0, hx1, hy0, hy1, hxy, Or.inr (Or.inr (Or.inl ⟨h0x, h0y⟩))⟩
    · exact ⟨x, y, hz_eq, hx0, hx1, hy0, hy1, hxy, Or.inr (Or.inr (Or.inr (Or.inr ⟨h0x, h1y⟩)))⟩
    · exact ⟨x, y, hz_eq, hx0, hx1, hy0, hy1, hxy, Or.inr (Or.inl ⟨h0x, hxy_adj⟩)⟩
  · rcases hadj_y with h0y | h1y | hxy_adj
    · have hz_swap : z' = {c₀, c₁, y, x} := by
        rw [hz_eq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact ⟨y, x, hz_swap, hy0, hy1, hx0, hx1, hxy.symm,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨h0y, h1x⟩)))⟩
    · exact ⟨x, y, hz_eq, hx0, hx1, hy0, hy1, hxy, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1x, h1y⟩)))⟩
    · exact ⟨x, y, hz_eq, hx0, hx1, hy0, hy1, hxy, Or.inl ⟨h1x, hxy_adj⟩⟩

private lemma orderEmbOfFin_consecutive {m k : ℕ} {S : Finset (Fin m)} (hS : S.card = k)
    {x y : Fin m} (hx : x ∈ S) (hy : y ∈ S) (hxy : (y : ℕ) = (x : ℕ) + 1) :
    ∃ (q : ℕ) (hq : q + 1 < k),
      S.orderEmbOfFin hS ⟨q, Nat.lt_of_succ_lt hq⟩ = x ∧
      S.orderEmbOfFin hS ⟨q + 1, hq⟩ = y := by
  let v := S.orderEmbOfFin hS
  have hx_range : x ∈ Set.range v := by rw [Finset.range_orderEmbOfFin]; exact hx
  have hy_range : y ∈ Set.range v := by rw [Finset.range_orderEmbOfFin]; exact hy
  rcases hx_range with ⟨i, hi⟩
  rcases hy_range with ⟨j, hj⟩
  have hij : i < j := by
    rw [← v.lt_iff_lt, hi, hj]
    exact Fin.lt_def.mpr (by omega)
  have hq : i.val + 1 < k := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
  refine ⟨i.val, hq, ?_, ?_⟩
  · have hi_eq : (⟨i.val, Nat.lt_of_succ_lt hq⟩ : Fin k) = i := Fin.ext rfl
    rw [hi_eq, hi]
  · have hlt1 : i < ⟨i.val + 1, hq⟩ := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
    have hle2 : (⟨i.val + 1, hq⟩ : Fin k) ≤ j := Fin.le_def.mpr (Nat.succ_le_of_lt hij)
    have hv1 : (x : ℕ) < (v ⟨i.val + 1, hq⟩ : ℕ) := by
      rw [← hi]; exact Fin.lt_def.mp (v.lt_iff_lt.mpr hlt1)
    have hv2 : (v ⟨i.val + 1, hq⟩ : ℕ) ≤ (y : ℕ) := by
      rw [← hj]; exact Fin.le_def.mp (v.le_iff_le.mpr hle2)
    have hval_eq : (v ⟨i.val + 1, hq⟩ : ℕ) = (y : ℕ) := by omega
    exact Fin.ext hval_eq

private lemma build_value_embedding {n : ℕ} {a₀ b₁ b₂ : ℕ}
    (ha₀_lt : a₀ + 1 < n) (hb₁_lt : b₁ + 1 < n) (hb₂_lt : b₂ + 1 < n)
    (hb₁_ge : a₀ ≤ b₁) (hb₂_ge : a₀ ≤ b₂) :
    ∃ v : Fin 6 ↪o Fin (n + 6),
      (v 0 : ℕ) = a₀ ∧
      (v 1 : ℕ) = a₀ + 1 ∧
      (∃ u₁ : Fin 5,
        v u₁.castSucc = ⟨b₁, by omega⟩ ∧ v u₁.succ = ⟨b₁ + 1, by omega⟩) ∧
      (∃ u₂ : Fin 5,
        v u₂.castSucc = ⟨b₂, by omega⟩ ∧ v u₂.succ = ⟨b₂ + 1, by omega⟩) := by
  let S₀ : Finset (Fin (n + 6)) :=
    {⟨a₀, by omega⟩, ⟨a₀ + 1, by omega⟩, ⟨b₁, by omega⟩, ⟨b₁ + 1, by omega⟩,
     ⟨b₂, by omega⟩, ⟨b₂ + 1, by omega⟩}
  have hS₀_ne : S₀.Nonempty := ⟨⟨a₀, by omega⟩, by simp [S₀]⟩
  have hS₀_card_le : S₀.card ≤ 6 := by
    dsimp [S₀]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (by simp)))))))))
  have hS₀_bounds : ∀ w ∈ S₀, a₀ ≤ (w : ℕ) ∧ (w : ℕ) < n := by
    intro w hw
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega
  let M : ℕ := (S₀.max' hS₀_ne : ℕ)
  have hM_lt : M < n := (hS₀_bounds (S₀.max' hS₀_ne) (Finset.max'_mem S₀ hS₀_ne)).2
  let pad : Finset (Fin (n + 6)) :=
    Finset.univ.image fun t : Fin 6 ↦ ⟨M + 1 + t.val, by omega⟩
  have hpad_card : pad.card = 6 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  let T : Finset (Fin (n + 6)) := S₀ ∪ pad
  have hT_card : 6 ≤ T.card := by
    calc
      6 = pad.card := hpad_card.symm
      _ ≤ T.card := Finset.card_le_card Finset.subset_union_right
  let emb6 : Fin 6 ↪o Fin T.card := OrderEmbedding.ofStrictMono (Fin.castLE hT_card) (fun _ _ h ↦ h)
  let v : Fin 6 ↪o Fin (n + 6) := emb6.trans (T.orderEmbOfFin rfl)
  have hT_ge_a₀ : ∀ w ∈ T, a₀ ≤ (w : ℕ) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw₀ | hwp
    · exact (hS₀_bounds w hw₀).1
    · rcases Finset.mem_image.mp hwp with ⟨t, _, rfl⟩
      have ha_le_M : a₀ ≤ M := (hS₀_bounds (S₀.max' hS₀_ne) (Finset.max'_mem S₀ hS₀_ne)).1
      dsimp; omega
  have hv0 : (v 0 : ℕ) = a₀ := by
    have hv0_eq : v 0 = T.min' (Finset.card_pos.mp (by omega)) :=
      Finset.orderEmbOfFin_zero rfl (by omega)
    have hmin_le : (T.min' (Finset.card_pos.mp (by omega)) : ℕ) ≤ a₀ :=
      Finset.min'_le T ⟨a₀, by omega⟩ (Finset.mem_union_left _ (by simp [S₀]))
    have hle_min : a₀ ≤ (T.min' (Finset.card_pos.mp (by omega)) : ℕ) :=
      hT_ge_a₀ _ (Finset.min'_mem T _)
    rw [hv0_eq]; omega
  have hconsec_sub : ∀ {x y : Fin (n + 6)}, x ∈ S₀ → y ∈ S₀ → (y : ℕ) = (x : ℕ) + 1 →
      ∃ u : Fin 5, v u.castSucc = x ∧ v u.succ = y := by
    intro x y hx hy hxy
    rcases orderEmbOfFin_consecutive rfl (Finset.mem_union_left _ hx)
      (Finset.mem_union_left _ hy) hxy with ⟨q, hq, hqx, hqy⟩
    have hq_lt5 : q < 5 := by
      have hq' : q + 1 < T.card := hq
      have hi_lt : ∀ i : Fin (q + 2), i.val < T.card := fun i ↦ by have := i.isLt; omega
      let pre : Finset (Fin (q + 2)) := Finset.univ
      let emb : Fin (q + 2) ↪ Fin (n + 6) :=
        ⟨fun i ↦ T.orderEmbOfFin rfl ⟨i.val, hi_lt i⟩, fun i j hij ↦ Fin.ext (by
          have := Fin.ext_iff.mp ((T.orderEmbOfFin rfl).injective hij)
          dsimp at this; omega)⟩
      have hsub : pre.map emb ⊆ S₀ := by
        intro w hw
        rcases Finset.mem_map.mp hw with ⟨i, _, rfl⟩
        have hmemT : T.orderEmbOfFin rfl ⟨i.val, hi_lt i⟩ ∈ T :=
          Finset.orderEmbOfFin_mem T rfl _
        rcases Finset.mem_union.mp hmemT with hw₀ | hwp
        · exact hw₀
        · exfalso
          rcases Finset.mem_image.mp hwp with ⟨t, _, htw⟩
          have hle_y : (T.orderEmbOfFin rfl ⟨i.val, hi_lt i⟩ : ℕ) ≤ (y : ℕ) := by
            rw [← hqy]
            exact (T.orderEmbOfFin rfl).le_iff_le.mpr (Fin.le_def.mpr (by dsimp; omega))
          have hyM : (y : ℕ) ≤ M := Finset.le_max' S₀ y hy
          rw [← htw] at hle_y; dsimp at hle_y; omega
      have hcard_le := Finset.card_le_card hsub
      simp only [pre, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard_le
      omega
    exact ⟨⟨q, hq_lt5⟩, hqx, hqy⟩
  rcases hconsec_sub (x := ⟨a₀, by omega⟩) (y := ⟨a₀ + 1, by omega⟩)
    (by simp [S₀]) (by simp [S₀]) rfl with ⟨u₀, hu0a, hu0b⟩
  have hu0_zero : u₀ = 0 := by
    have : (v u₀.castSucc : ℕ) = (v 0 : ℕ) := by rw [hu0a, hv0]
    exact Fin.ext (by
      have := Fin.ext_iff.mp (v.injective (Fin.ext this))
      dsimp at this; omega)
  have hv1 : (v 1 : ℕ) = a₀ + 1 := by
    have hu0s : u₀.succ = 1 := by rw [hu0_zero]; rfl
    rw [← hu0s, hu0b]
  exact ⟨v, hv0, hv1,
    hconsec_sub (x := ⟨b₁, by omega⟩) (y := ⟨b₁ + 1, by omega⟩) (by simp [S₀]) (by simp [S₀]) rfl,
    hconsec_sub (x := ⟨b₂, by omega⟩) (y := ⟨b₂ + 1, by omega⟩) (by simp [S₀]) (by simp [S₀]) rfl⟩

private def spanningSwaps60 (idx : Fin 60) : List (Fin 5) :=
  if h1 : idx.val < 16 then
    let k : Fin 4 := ⟨idx.val / 4, by omega⟩
    let j : Fin 4 := ⟨idx.val % 4, by omega⟩
    [0, ⟨k.val + 1, by omega⟩, g3SwapIdx k j]
  else if h2 : idx.val < 32 then
    let m := idx.val - 16
    let k : Fin 4 := ⟨m / 4, by omega⟩
    let j : Fin 4 := ⟨m % 4, by omega⟩
    [0, ⟨k.val + 1, by omega⟩, g22SwapIdx k j]
  else if h3 : idx.val < 38 then
    let p : Fin 6 := ⟨idx.val - 32, by omega⟩
    let q := pair6 p
    [0, ⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩]
  else if h4 : idx.val < 44 then
    let p : Fin 6 := ⟨idx.val - 38, by omega⟩
    let q := pair6 p
    [0, ⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩]
  else
    let m := idx.val - 44
    let k₁ : Fin 4 := ⟨m / 4, by omega⟩
    let k₂ : Fin 4 := ⟨m % 4, by omega⟩
    [0, ⟨k₁.val + 1, by omega⟩, ⟨k₂.val + 1, by omega⟩]

private def swapOccursInCanonicalB (idx : Fin 60) (q : Fin 5) : Bool :=
  let l := (canonicalCluster60List idx).map permToList6
  (canonicalCluster60List idx).any fun π₁ ↦
    l.contains (permToList6 (valueTransition π₁ q.castSucc q.succ))

private lemma all_swap_in_spanningSwaps60 :
    (List.finRange 60).all (fun idx ↦
      (List.finRange 5).all fun q ↦
        !swapOccursInCanonicalB idx q || (spanningSwaps60 idx).contains q) = true := by
  decide

private lemma mem_spanningSwaps60_of_swap_occurs {idx : Fin 60} {q : Fin 5}
    (h : ∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
      π₂ = valueTransition π₁ q.castSucc q.succ) :
    q ∈ spanningSwaps60 idx := by
  have hall := List.all_eq_true.mp all_swap_in_spanningSwaps60 idx (List.mem_finRange idx)
  have hq := List.all_eq_true.mp hall q (List.mem_finRange q)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hq
  rcases hq with hnot | hmem
  · exfalso
    rcases h with ⟨π₁, hπ₁, π₂, hπ₂, heq⟩
    have hπ₁L : π₁ ∈ canonicalCluster60List idx := by
      rw [canonicalCluster60_def] at hπ₁
      rw [canonicalCluster60List_def]
      split_ifs at hπ₁ ⊢ <;> simp_all
    have hπ₂L : π₂ ∈ canonicalCluster60List idx := by
      rw [canonicalCluster60_def] at hπ₂
      rw [canonicalCluster60List_def]
      split_ifs at hπ₂ ⊢ <;> simp_all
    have htrue : swapOccursInCanonicalB idx q = true := by
      simp only [swapOccursInCanonicalB, List.any_eq_true, List.contains_iff_mem, List.mem_map]
      exact ⟨π₁, hπ₁L, π₂, hπ₂L, congrArg permToList6 heq⟩
    rw [htrue] at hnot
    exact Bool.noConfusion hnot
  · exact hmem

private lemma consecutive_of_mem_spanningSwaps60 {m : ℕ} {v : Fin 6 ↪o Fin m}
    {idx : Fin 60} {u₁ u₂ : Fin 5}
    (hspan : ∀ q ∈ spanningSwaps60 idx, q = 0 ∨ q = u₁ ∨ q = u₂)
    (h0 : (v 1 : ℕ) = (v 0 : ℕ) + 1)
    (h1 : (v u₁.succ : ℕ) = (v u₁.castSucc : ℕ) + 1)
    (h2 : (v u₂.succ : ℕ) = (v u₂.castSucc : ℕ) + 1)
    {q : Fin 5}
    (hq : ∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
      π₂ = valueTransition π₁ q.castSucc q.succ) :
    (v q.succ : ℕ) = (v q.castSucc : ℕ) + 1 := by
  rcases hspan q (mem_spanningSwaps60_of_swap_occurs hq) with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private lemma lift_step_of_orderEmb {m : ℕ} (v : Fin 6 ↪o Fin m)
    (c₀ w : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin 6))
    (hw : w = liftValuePerm v π * c₀)
    {b : ℕ} (hb : b + 1 < m) {u : Fin 5}
    (hua : v u.castSucc = ⟨b, Nat.lt_of_succ_lt hb⟩) (hub : v u.succ = ⟨b + 1, hb⟩) :
    valueTransition w ⟨b, Nat.lt_of_succ_lt hb⟩ ⟨b + 1, hb⟩ =
      liftValuePerm v (valueTransition π u.castSucc u.succ) * c₀ := by
  rw [hw, liftValuePerm_valueTransition_mul_right, hua, hub]

private lemma lift_g11_step {m : ℕ} (v : Fin 6 ↪o Fin m) (c₀ : Equiv.Perm (Fin m))
    (k : Fin 4) {b : ℕ} (hb : b + 1 < m)
    (hua : v ⟨k.val + 1, by omega⟩ = ⟨b, Nat.lt_of_succ_lt hb⟩)
    (hub : v ⟨k.val + 2, by omega⟩ = ⟨b + 1, hb⟩) :
    valueTransition c₀ ⟨b, Nat.lt_of_succ_lt hb⟩ ⟨b + 1, hb⟩ =
      liftValuePerm v (g11Cell k) * c₀ := by
  have hc₀ : c₀ = liftValuePerm v seedCell6 * c₀ := by
    rw [seedCell6_def, liftValuePerm_one, one_mul]
  have hstep := lift_step_of_orderEmb v c₀ c₀ seedCell6 hc₀ hb
    (u := ⟨k.val + 1, by omega⟩) hua hub
  simpa [g11Cell_def] using hstep

private lemma lift_g21_step {m : ℕ} (v : Fin 6 ↪o Fin m) (c₀ c₁ : Equiv.Perm (Fin m))
    (hc₁ : c₁ = liftValuePerm v minTransCell6 * c₀)
    (k : Fin 4) {b : ℕ} (hb : b + 1 < m)
    (hua : v ⟨k.val + 1, by omega⟩ = ⟨b, Nat.lt_of_succ_lt hb⟩)
    (hub : v ⟨k.val + 2, by omega⟩ = ⟨b + 1, hb⟩) :
    valueTransition c₁ ⟨b, Nat.lt_of_succ_lt hb⟩ ⟨b + 1, hb⟩ =
      liftValuePerm v (g21Cell k) * c₀ := by
  have hstep := lift_step_of_orderEmb v c₀ c₁ minTransCell6 hc₁ hb
    (u := ⟨k.val + 1, by omega⟩) hua hub
  simpa [g21Cell_def] using hstep

private lemma lift_minTransCell6_eq {m : ℕ} (v : Fin 6 ↪o Fin m) (c₀ c₁ : Equiv.Perm (Fin m))
    {a₀ : ℕ} (ha₀_lt : a₀ + 1 < m) (hv0 : (v 0 : ℕ) = a₀) (hv1 : (v 1 : ℕ) = a₀ + 1)
    (hc1_eq : c₁ = valueTransition c₀ ⟨a₀, Nat.lt_of_succ_lt ha₀_lt⟩ ⟨a₀ + 1, ha₀_lt⟩) :
    c₁ = liftValuePerm v minTransCell6 * c₀ := by
  have hv0_fin : v 0 = ⟨a₀, Nat.lt_of_succ_lt ha₀_lt⟩ := Fin.ext hv0
  have hv1_fin : v 1 = ⟨a₀ + 1, ha₀_lt⟩ := Fin.ext hv1
  rw [minTransCell6_def, seedCell6_def, liftValuePerm_valueTransition_mul_right,
    liftValuePerm_one, one_mul, hv0_fin, hv1_fin, hc1_eq]

private lemma consecutive_of_spanning {m : ℕ} {v : Fin 6 ↪o Fin m} {idx : Fin 60}
    {u₁ u₂ : Fin 5} {b₁ b₂ : ℕ} (hb₁ : b₁ + 1 < m) (hb₂ : b₂ + 1 < m)
    (hv01 : (v 1 : ℕ) = (v 0 : ℕ) + 1)
    (hu1a : v u₁.castSucc = ⟨b₁, Nat.lt_of_succ_lt hb₁⟩) (hu1b : v u₁.succ = ⟨b₁ + 1, hb₁⟩)
    (hu2a : v u₂.castSucc = ⟨b₂, Nat.lt_of_succ_lt hb₂⟩) (hu2b : v u₂.succ = ⟨b₂ + 1, hb₂⟩)
    (hspan : ∀ q ∈ spanningSwaps60 idx, q = 0 ∨ q = u₁ ∨ q = u₂) :
    ∀ q : Fin 5,
      (∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
        π₂ = valueTransition π₁ q.castSucc q.succ) →
      (v q.succ : ℕ) = (v q.castSucc : ℕ) + 1 := by
  have h1 := congrArg Fin.val hu1a
  have h2 := congrArg Fin.val hu1b
  have h3 := congrArg Fin.val hu2a
  have h4 := congrArg Fin.val hu2b
  simp only at h1 h2 h3 h4
  intro q hq
  exact consecutive_of_mem_spanningSwaps60 hspan hv01 (by omega) (by omega) hq

private lemma pair6_branch_common {m : ℕ} {v : Fin 6 ↪o Fin m} {z' : Finset (Equiv.Perm (Fin m))}
    {c₀ c₁ x y : Equiv.Perm (Fin m)} (hz'_eq : z' = {c₀, c₁, x, y})
    (hc1_lift : c₁ = liftValuePerm v minTransCell6 * c₀)
    {a₀ b₁ b₂ : ℕ} (hb₁ : b₁ + 1 < m) (hb₂ : b₂ + 1 < m)
    (hv0 : (v 0 : ℕ) = a₀) (hv1 : (v 1 : ℕ) = a₀ + 1)
    {u₁ u₂ : Fin 5}
    (hu1a : v u₁.castSucc = ⟨b₁, Nat.lt_of_succ_lt hb₁⟩) (hu1b : v u₁.succ = ⟨b₁ + 1, hb₁⟩)
    (hu2a : v u₂.castSucc = ⟨b₂, Nat.lt_of_succ_lt hb₂⟩) (hu2b : v u₂.succ = ⟨b₂ + 1, hb₂⟩)
    {k₁ k₂ : Fin 4} (hk12_ne : k₁ ≠ k₂)
    (hk1 : u₁ = ⟨k₁.val + 1, by have := k₁.isLt; omega⟩)
    (hk2 : u₂ = ⟨k₂.val + 1, by have := k₂.isLt; omega⟩)
    (cell : Fin 4 → Equiv.Perm (Fin 6))
    (hx_lift : x = liftValuePerm v (cell k₁) * c₀)
    (hy_lift : y = liftValuePerm v (cell k₂) * c₀)
    (idxOf : Fin 6 → Fin 60)
    (hidx_canon : ∀ p : Fin 6,
      canonicalCluster60 (idxOf p) =
        {seedCell6, minTransCell6, cell (pair6 p).1, cell (pair6 p).2})
    (hidx_span : ∀ p : Fin 6, ∀ r ∈ spanningSwaps60 (idxOf p),
      r = 0 ∨
      r = ⟨(pair6 p).1.val + 1, by have := (pair6 p).1.isLt; omega⟩ ∨
      r = ⟨(pair6 p).2.val + 1, by have := (pair6 p).2.isLt; omega⟩) :
    ∃ (idx : Fin 60) (v' : Fin 6 ↪o Fin m),
      z' = liftCluster v' c₀ (canonicalCluster60 idx) ∧
      (v' 0 : ℕ) = a₀ ∧
      ∀ q : Fin 5,
        (∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
          π₂ = valueTransition π₁ q.castSucc q.succ) →
        (v' q.succ : ℕ) = (v' q.castSucc : ℕ) + 1 := by
  rcases lt_or_gt_of_ne hk12_ne with hlt | hgt
  · rcases exists_pair6_of_lt hlt with ⟨p, hp⟩
    refine ⟨idxOf p, v, ?_, hv0, consecutive_of_spanning hb₁ hb₂ (by omega) hu1a hu1b hu2a hu2b
      fun r hr ↦ ?_⟩
    · rw [hidx_canon p, hp, liftCluster_four_cells, seedCell6_def, liftValuePerm_one, one_mul,
        ← hc1_lift, ← hx_lift, ← hy_lift, hz'_eq]
    · rcases hidx_span p r hr with rfl | h2 | h3
      · exact Or.inl rfl
      · right; left; replace h2 := congrArg Fin.val h2; dsimp only at h2
        rw [hp] at h2; ext; rw [hk1]; exact h2
      · right; right; replace h3 := congrArg Fin.val h3; dsimp only at h3
        rw [hp] at h3; ext; rw [hk2]; exact h3
  · rcases exists_pair6_of_lt hgt with ⟨p, hp⟩
    refine ⟨idxOf p, v, ?_, hv0, consecutive_of_spanning hb₁ hb₂ (by omega) hu1a hu1b hu2a hu2b
      fun r hr ↦ ?_⟩
    · rw [hidx_canon p, hp, liftCluster_four_cells, seedCell6_def, liftValuePerm_one, one_mul,
        ← hc1_lift, ← hx_lift, ← hy_lift, hz'_eq]
      ext w; simp [or_comm]
    · rcases hidx_span p r hr with rfl | h2 | h3
      · exact Or.inl rfl
      · right; right; replace h2 := congrArg Fin.val h2; dsimp only at h2
        rw [hp] at h2; ext; rw [hk2]; exact h2
      · right; left; replace h3 := congrArg Fin.val h3; dsimp only at h3
        rw [hp] at h3; ext; rw [hk1]; exact h3

private lemma ne_of_valueTransition_eq {m : ℕ} {v : Fin 6 ↪o Fin m}
    {w₁ w₂ z₁ z₂ : Equiv.Perm (Fin m)}
    {b₁ b₂ : ℕ} (hb₁ : b₁ + 1 < m) (hb₂ : b₂ + 1 < m)
    (heq₁ : w₁ = valueTransition z₁ ⟨b₁, Nat.lt_of_succ_lt hb₁⟩ ⟨b₁ + 1, hb₁⟩)
    (heq₂ : w₂ = valueTransition z₂ ⟨b₂, Nat.lt_of_succ_lt hb₂⟩ ⟨b₂ + 1, hb₂⟩)
    {u₁ u₂ : Fin 5}
    (hu1 : v u₁.castSucc = ⟨b₁, Nat.lt_of_succ_lt hb₁⟩)
    (hu2 : v u₂.castSucc = ⟨b₂, Nat.lt_of_succ_lt hb₂⟩)
    (hz : (z₂ = w₁ ∧ w₂ ≠ z₁) ∨ (z₁ = z₂ ∧ w₁ ≠ w₂)) :
    u₁ ≠ u₂ := by
  rintro rfl
  have hb : b₁ = b₂ := by
    have := congrArg Fin.val (hu1.symm.trans hu2)
    simpa using this
  subst hb
  rcases hz with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · apply hw
    rw [heq₂, heq₁]
    simp [valueTransition_def]
  · exact hw (heq₁.trans heq₂.symm)

lemma classify_4cc_of_valueEmb {m : ℕ} {z' : Finset (Equiv.Perm (Fin m))}
    (hz' : IsMCCCluster 4 z') {c₀ c₁ : Equiv.Perm (Fin m)}
    (hc₀ : c₀ ∈ z') (hc₁ : c₁ ∈ z') {a₀ : ℕ} (ha₀_lt : a₀ + 1 < m)
    (hc1_eq : c₁ = valueTransition c₀ ⟨a₀, Nat.lt_of_succ_lt ha₀_lt⟩ ⟨a₀ + 1, ha₀_lt⟩)
    (hbuild : ∀ (b₁ b₂ : ℕ) (hb₁ : b₁ + 1 < m) (hb₂ : b₂ + 1 < m),
      (∃ x ∈ z', x = valueTransition c₁ ⟨b₁, Nat.lt_of_succ_lt hb₁⟩ ⟨b₁ + 1, hb₁⟩ ∨
                 x = valueTransition c₀ ⟨b₁, Nat.lt_of_succ_lt hb₁⟩ ⟨b₁ + 1, hb₁⟩) →
      (∃ y ∈ z', ∃ w ∈ z', y = valueTransition w ⟨b₂, Nat.lt_of_succ_lt hb₂⟩ ⟨b₂ + 1, hb₂⟩) →
      ∃ v : Fin 6 ↪o Fin m,
        (v 0 : ℕ) = a₀ ∧ (v 1 : ℕ) = a₀ + 1 ∧
        (∃ u₁ : Fin 5,
          v u₁.castSucc = ⟨b₁, Nat.lt_of_succ_lt hb₁⟩ ∧ v u₁.succ = ⟨b₁ + 1, hb₁⟩) ∧
        (∃ u₂ : Fin 5,
          v u₂.castSucc = ⟨b₂, Nat.lt_of_succ_lt hb₂⟩ ∧ v u₂.succ = ⟨b₂ + 1, hb₂⟩)) :
    ∃ (idx : Fin 60) (v : Fin 6 ↪o Fin m),
      z' = liftCluster v c₀ (canonicalCluster60 idx) ∧
      (v 0 : ℕ) = a₀ ∧
      ∀ q : Fin 5,
        (∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
          π₂ = valueTransition π₁ q.castSucc q.succ) →
        (v q.succ : ℕ) = (v q.castSucc : ℕ) + 1 := by
  have hc01 : c₀ ≠ c₁ := fun h ↦ scmAdj_irrefl c₀ ⟨a₀, ha₀_lt, h.trans hc1_eq⟩
  rcases decompose_connected4_from_edge hz' hc₀ hc₁ hc01 with
    ⟨x, y, hz'_eq, hx0, hx1, hy0, hy1, hxy, hcases⟩
  have hx_mem : x ∈ z' := by rw [hz'_eq]; simp
  have hy_mem : y ∈ z' := by rw [hz'_eq]; simp
  rcases hcases with ⟨h1x, hxy_adj⟩ | ⟨h0x, hxy_adj⟩ | ⟨h0x, h0y⟩ | ⟨h1x, h1y⟩ | ⟨h0x, h1y⟩
  · -- Case (G21, G3)
    rcases h1x with ⟨b₁, hb₁, hx_eq⟩
    rcases hxy_adj with ⟨b₂, hb₂, hy_eq⟩
    rcases hbuild b₁ b₂ hb₁ hb₂ ⟨x, hx_mem, Or.inl hx_eq⟩ ⟨y, hy_mem, x, hx_mem, hy_eq⟩ with
      ⟨v, hv0, hv1, ⟨u₁, hu1a, hu1b⟩, ⟨u₂, hu2a, hu2b⟩⟩
    have hv0' : v (0 : Fin 5).castSucc = ⟨a₀, Nat.lt_of_succ_lt ha₀_lt⟩ := Fin.ext hv0
    have hu₁_ne : u₁ ≠ 0 := (ne_of_valueTransition_eq ha₀_lt hb₁ hc1_eq hx_eq hv0' hu1a
      (Or.inl ⟨rfl, hx0⟩)).symm
    have hu₁_lt := u₁.isLt
    let k : Fin 4 := ⟨u₁.val - 1, by omega⟩
    have hu₁_eq : u₁ = ⟨k.val + 1, by omega⟩ := by ext; dsimp [k]; omega
    have hu₂_ne : u₂ ≠ ⟨k.val + 1, by omega⟩ := by
      rw [← hu₁_eq]
      exact (ne_of_valueTransition_eq hb₁ hb₂ hx_eq hy_eq hu1a hu2a (Or.inl ⟨rfl, hy1⟩)).symm
    rcases exists_g3SwapIdx k u₂ hu₂_ne with ⟨j, hj⟩
    have hk_lt := k.isLt; have hj_lt := j.isLt
    let idx : Fin 60 := ⟨4 * k.val + j.val, by omega⟩
    have hidx : canonicalCluster60 idx = {seedCell6, minTransCell6, g21Cell k, g3Cell k j} := by
      rw [canonicalCluster60_def]; dsimp only [idx]; split_ifs with h1 h2 h3 h4 <;> try omega
      have hk' : (⟨(4 * k.val + j.val) / 4, by omega⟩ : Fin 4) = k := by ext; dsimp; omega
      have hj' : (⟨(4 * k.val + j.val) % 4, by omega⟩ : Fin 4) = j := by ext; dsimp; omega
      rw [hk', hj']
    have hc1_lift := lift_minTransCell6_eq v c₀ c₁ ha₀_lt hv0 hv1 hc1_eq
    have hx_lift : x = liftValuePerm v (g21Cell k) * c₀ := by
      rw [hx_eq]; exact lift_g21_step v c₀ c₁ hc1_lift k hb₁
        (by have h : (⟨k.val + 1, by omega⟩ : Fin 6) = u₁.castSucc := by ext; dsimp [k]; omega
            rw [h]; exact hu1a)
        (by have h : (⟨k.val + 2, by omega⟩ : Fin 6) = u₁.succ := by ext; dsimp [k]; omega
            rw [h]; exact hu1b)
    have hy_lift : y = liftValuePerm v (g3Cell k j) * c₀ := by
      rw [hy_eq, g3Cell_def, hj]
      exact lift_step_of_orderEmb v c₀ x (g21Cell k) hx_lift hb₂ hu2a hu2b
    refine ⟨idx, v, ?_, hv0, consecutive_of_spanning hb₁ hb₂ (by omega) hu1a hu1b hu2a hu2b
      fun r hr ↦ ?_⟩
    · rw [hidx, liftCluster_four_cells, seedCell6_def, liftValuePerm_one, one_mul,
        ← hc1_lift, ← hx_lift, ← hy_lift, hz'_eq]
    · simp only [spanningSwaps60] at hr; dsimp only [idx] at hr
      split_ifs at hr with h1 h2 h3 h4 <;> try omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hk' : (⟨(4 * k.val + j.val) / 4, by omega⟩ : Fin 4) = k := by ext; dsimp; omega
      have hj' : (⟨(4 * k.val + j.val) % 4, by omega⟩ : Fin 4) = j := by ext; dsimp; omega
      rcases hr with rfl | h2 | h3
      · exact Or.inl rfl
      · replace h2 := congrArg Fin.val h2; dsimp only at h2
        right; left; ext; dsimp [k] at h2 ⊢; omega
      · rw [hk', hj', hj] at h3; exact Or.inr (Or.inr h3)
  · -- Case (G11, G22)
    rcases h0x with ⟨b₁, hb₁, hx_eq⟩
    rcases hxy_adj with ⟨b₂, hb₂, hy_eq⟩
    rcases hbuild b₁ b₂ hb₁ hb₂ ⟨x, hx_mem, Or.inr hx_eq⟩ ⟨y, hy_mem, x, hx_mem, hy_eq⟩ with
      ⟨v, hv0, hv1, ⟨u₁, hu1a, hu1b⟩, ⟨u₂, hu2a, hu2b⟩⟩
    have hv0' : v (0 : Fin 5).castSucc = ⟨a₀, Nat.lt_of_succ_lt ha₀_lt⟩ := Fin.ext hv0
    have hu₁_ne : u₁ ≠ 0 := (ne_of_valueTransition_eq ha₀_lt hb₁ hc1_eq hx_eq hv0' hu1a
      (Or.inr ⟨rfl, hx1.symm⟩)).symm
    have hu₁_lt := u₁.isLt
    let k : Fin 4 := ⟨u₁.val - 1, by omega⟩
    have hu₁_eq : u₁ = ⟨k.val + 1, by omega⟩ := by ext; dsimp [k]; omega
    have hu₂_ne : u₂ ≠ ⟨k.val + 1, by omega⟩ := by
      rw [← hu₁_eq]
      exact (ne_of_valueTransition_eq hb₁ hb₂ hx_eq hy_eq hu1a hu2a (Or.inl ⟨rfl, hy0⟩)).symm
    rcases exists_g22SwapIdx k u₂ hu₂_ne with ⟨j, hj⟩
    have hk_lt := k.isLt; have hj_lt := j.isLt
    let idx : Fin 60 := ⟨16 + 4 * k.val + j.val, by omega⟩
    have hidx : canonicalCluster60 idx = {seedCell6, minTransCell6, g11Cell k, g22Cell k j} := by
      rw [canonicalCluster60_def]; dsimp only [idx]; split_ifs with h1 h2 h3 h4 <;> try omega
      have hk' : (⟨((16 + 4 * k.val + j.val) - 16) / 4, by omega⟩ : Fin 4) = k := by
        ext; dsimp; omega
      have hj' : (⟨((16 + 4 * k.val + j.val) - 16) % 4, by omega⟩ : Fin 4) = j := by
        ext; dsimp; omega
      rw [hk', hj']
    have hc1_lift := lift_minTransCell6_eq v c₀ c₁ ha₀_lt hv0 hv1 hc1_eq
    have hx_lift : x = liftValuePerm v (g11Cell k) * c₀ := by
      rw [hx_eq]; exact lift_g11_step v c₀ k hb₁
        (by have h : (⟨k.val + 1, by omega⟩ : Fin 6) = u₁.castSucc := by ext; dsimp [k]; omega
            rw [h]; exact hu1a)
        (by have h : (⟨k.val + 2, by omega⟩ : Fin 6) = u₁.succ := by ext; dsimp [k]; omega
            rw [h]; exact hu1b)
    have hy_lift : y = liftValuePerm v (g22Cell k j) * c₀ := by
      rw [hy_eq, g22Cell_def, hj]
      exact lift_step_of_orderEmb v c₀ x (g11Cell k) hx_lift hb₂ hu2a hu2b
    refine ⟨idx, v, ?_, hv0, consecutive_of_spanning hb₁ hb₂ (by omega) hu1a hu1b hu2a hu2b
      fun r hr ↦ ?_⟩
    · rw [hidx, liftCluster_four_cells, seedCell6_def, liftValuePerm_one, one_mul,
        ← hc1_lift, ← hx_lift, ← hy_lift, hz'_eq]
    · simp only [spanningSwaps60] at hr; dsimp only [idx] at hr
      split_ifs at hr with h1 h2 h3 h4 <;> try omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hk' : (⟨((16 + 4 * k.val + j.val) - 16) / 4, by omega⟩ : Fin 4) = k := by
        ext; dsimp; omega
      have hj' : (⟨((16 + 4 * k.val + j.val) - 16) % 4, by omega⟩ : Fin 4) = j := by
        ext; dsimp; omega
      rcases hr with rfl | h2 | h3
      · exact Or.inl rfl
      · replace h2 := congrArg Fin.val h2; dsimp only at h2
        right; left; ext; dsimp [k] at h2 ⊢; omega
      · rw [hk', hj', hj] at h3; exact Or.inr (Or.inr h3)
  · -- Case (G11, G11)
    rcases h0x with ⟨b₁, hb₁, hx_eq⟩
    rcases h0y with ⟨b₂, hb₂, hy_eq⟩
    rcases hbuild b₁ b₂ hb₁ hb₂ ⟨x, hx_mem, Or.inr hx_eq⟩ ⟨y, hy_mem, c₀, hc₀, hy_eq⟩ with
      ⟨v, hv0, hv1, ⟨u₁, hu1a, hu1b⟩, ⟨u₂, hu2a, hu2b⟩⟩
    have hv0' : v (0 : Fin 5).castSucc = ⟨a₀, Nat.lt_of_succ_lt ha₀_lt⟩ := Fin.ext hv0
    have hu₁_ne : u₁ ≠ 0 := (ne_of_valueTransition_eq ha₀_lt hb₁ hc1_eq hx_eq hv0' hu1a
      (Or.inr ⟨rfl, hx1.symm⟩)).symm
    have hu₂_ne : u₂ ≠ 0 := (ne_of_valueTransition_eq ha₀_lt hb₂ hc1_eq hy_eq hv0' hu2a
      (Or.inr ⟨rfl, hy1.symm⟩)).symm
    have hu₁_lt := u₁.isLt; have hu₂_lt := u₂.isLt
    let k₁ : Fin 4 := ⟨u₁.val - 1, by omega⟩
    let k₂ : Fin 4 := ⟨u₂.val - 1, by omega⟩
    have hu₁_eq : u₁ = ⟨k₁.val + 1, by omega⟩ := by ext; dsimp [k₁]; omega
    have hu₂_eq : u₂ = ⟨k₂.val + 1, by omega⟩ := by ext; dsimp [k₂]; omega
    have hu12_ne : u₁ ≠ u₂ := ne_of_valueTransition_eq hb₁ hb₂ hx_eq hy_eq hu1a hu2a
      (Or.inr ⟨rfl, hxy⟩)
    have hk12_ne : k₁ ≠ k₂ := fun h ↦
      hu12_ne (by rw [hu₁_eq, hu₂_eq]; congr 1; exact congrArg (fun k : Fin 4 ↦ k.val + 1) h)
    have hc1_lift := lift_minTransCell6_eq v c₀ c₁ ha₀_lt hv0 hv1 hc1_eq
    have hx_lift : x = liftValuePerm v (g11Cell k₁) * c₀ := by
      rw [hx_eq]; exact lift_g11_step v c₀ k₁ hb₁
        (by have h : (⟨k₁.val + 1, by omega⟩ : Fin 6) = u₁.castSucc := by ext; dsimp [k₁]; omega
            rw [h]; exact hu1a)
        (by have h : (⟨k₁.val + 2, by omega⟩ : Fin 6) = u₁.succ := by ext; dsimp [k₁]; omega
            rw [h]; exact hu1b)
    have hy_lift : y = liftValuePerm v (g11Cell k₂) * c₀ := by
      rw [hy_eq]; exact lift_g11_step v c₀ k₂ hb₂
        (by have h : (⟨k₂.val + 1, by omega⟩ : Fin 6) = u₂.castSucc := by ext; dsimp [k₂]; omega
            rw [h]; exact hu2a)
        (by have h : (⟨k₂.val + 2, by omega⟩ : Fin 6) = u₂.succ := by ext; dsimp [k₂]; omega
            rw [h]; exact hu2b)
    exact pair6_branch_common hz'_eq hc1_lift hb₁ hb₂ hv0 hv1 hu1a hu1b hu2a hu2b
      hk12_ne hu₁_eq hu₂_eq g11Cell hx_lift hy_lift (fun p ↦ ⟨32 + p.val, by omega⟩)
      (fun p ↦ by
        rw [canonicalCluster60_def]; dsimp only; split_ifs with h1 h2 h3 h4 <;> try omega
        have hp' : (⟨(32 + p.val) - 32, by omega⟩ : Fin 6) = p := by ext; dsimp; omega
        rw [hp'])
      (fun p r hr ↦ by
        simp only [spanningSwaps60] at hr; split_ifs at hr with h1 h2 h3 h4 <;> try omega
        have hp' : (⟨(32 + p.val) - 32, by omega⟩ : Fin 6) = p := by ext; dsimp; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | h2 | h3
        · exact Or.inl rfl
        · right; left; replace h2 := congrArg Fin.val h2; dsimp only at h2
          rw [hp'] at h2; ext; exact h2
        · right; right; replace h3 := congrArg Fin.val h3; dsimp only at h3
          rw [hp'] at h3; ext; exact h3)
  · -- Case (G21, G21)
    rcases h1x with ⟨b₁, hb₁, hx_eq⟩
    rcases h1y with ⟨b₂, hb₂, hy_eq⟩
    rcases hbuild b₁ b₂ hb₁ hb₂ ⟨x, hx_mem, Or.inl hx_eq⟩ ⟨y, hy_mem, c₁, hc₁, hy_eq⟩ with
      ⟨v, hv0, hv1, ⟨u₁, hu1a, hu1b⟩, ⟨u₂, hu2a, hu2b⟩⟩
    have hv0' : v (0 : Fin 5).castSucc = ⟨a₀, Nat.lt_of_succ_lt ha₀_lt⟩ := Fin.ext hv0
    have hu₁_ne : u₁ ≠ 0 := (ne_of_valueTransition_eq ha₀_lt hb₁ hc1_eq hx_eq hv0' hu1a
      (Or.inl ⟨rfl, hx0⟩)).symm
    have hu₂_ne : u₂ ≠ 0 := (ne_of_valueTransition_eq ha₀_lt hb₂ hc1_eq hy_eq hv0' hu2a
      (Or.inl ⟨rfl, hy0⟩)).symm
    have hu₁_lt := u₁.isLt; have hu₂_lt := u₂.isLt
    let k₁ : Fin 4 := ⟨u₁.val - 1, by omega⟩
    let k₂ : Fin 4 := ⟨u₂.val - 1, by omega⟩
    have hu₁_eq : u₁ = ⟨k₁.val + 1, by omega⟩ := by ext; dsimp [k₁]; omega
    have hu₂_eq : u₂ = ⟨k₂.val + 1, by omega⟩ := by ext; dsimp [k₂]; omega
    have hu12_ne : u₁ ≠ u₂ := ne_of_valueTransition_eq hb₁ hb₂ hx_eq hy_eq hu1a hu2a
      (Or.inr ⟨rfl, hxy⟩)
    have hk12_ne : k₁ ≠ k₂ := fun h ↦
      hu12_ne (by rw [hu₁_eq, hu₂_eq]; congr 1; exact congrArg (fun k : Fin 4 ↦ k.val + 1) h)
    have hc1_lift := lift_minTransCell6_eq v c₀ c₁ ha₀_lt hv0 hv1 hc1_eq
    have hx_lift : x = liftValuePerm v (g21Cell k₁) * c₀ := by
      rw [hx_eq]; exact lift_g21_step v c₀ c₁ hc1_lift k₁ hb₁
        (by have h : (⟨k₁.val + 1, by omega⟩ : Fin 6) = u₁.castSucc := by ext; dsimp [k₁]; omega
            rw [h]; exact hu1a)
        (by have h : (⟨k₁.val + 2, by omega⟩ : Fin 6) = u₁.succ := by ext; dsimp [k₁]; omega
            rw [h]; exact hu1b)
    have hy_lift : y = liftValuePerm v (g21Cell k₂) * c₀ := by
      rw [hy_eq]; exact lift_g21_step v c₀ c₁ hc1_lift k₂ hb₂
        (by have h : (⟨k₂.val + 1, by omega⟩ : Fin 6) = u₂.castSucc := by ext; dsimp [k₂]; omega
            rw [h]; exact hu2a)
        (by have h : (⟨k₂.val + 2, by omega⟩ : Fin 6) = u₂.succ := by ext; dsimp [k₂]; omega
            rw [h]; exact hu2b)
    exact pair6_branch_common hz'_eq hc1_lift hb₁ hb₂ hv0 hv1 hu1a hu1b hu2a hu2b
      hk12_ne hu₁_eq hu₂_eq g21Cell hx_lift hy_lift (fun p ↦ ⟨38 + p.val, by omega⟩)
      (fun p ↦ by
        rw [canonicalCluster60_def]; dsimp only; split_ifs with h1 h2 h3 h4 <;> try omega
        have hp' : (⟨(38 + p.val) - 38, by omega⟩ : Fin 6) = p := by ext; dsimp; omega
        rw [hp'])
      (fun p r hr ↦ by
        simp only [spanningSwaps60] at hr; split_ifs at hr with h1 h2 h3 h4 <;> try omega
        have hp' : (⟨(38 + p.val) - 38, by omega⟩ : Fin 6) = p := by ext; dsimp; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | h2 | h3
        · exact Or.inl rfl
        · right; left; replace h2 := congrArg Fin.val h2; dsimp only at h2
          rw [hp'] at h2; ext; exact h2
        · right; right; replace h3 := congrArg Fin.val h3; dsimp only at h3
          rw [hp'] at h3; ext; exact h3)
  · -- Case (G11, G21)
    rcases h0x with ⟨b₁, hb₁, hx_eq⟩
    rcases h1y with ⟨b₂, hb₂, hy_eq⟩
    rcases hbuild b₁ b₂ hb₁ hb₂ ⟨x, hx_mem, Or.inr hx_eq⟩ ⟨y, hy_mem, c₁, hc₁, hy_eq⟩ with
      ⟨v, hv0, hv1, ⟨u₁, hu1a, hu1b⟩, ⟨u₂, hu2a, hu2b⟩⟩
    have hv0' : v (0 : Fin 5).castSucc = ⟨a₀, Nat.lt_of_succ_lt ha₀_lt⟩ := Fin.ext hv0
    have hu₁_ne : u₁ ≠ 0 := (ne_of_valueTransition_eq ha₀_lt hb₁ hc1_eq hx_eq hv0' hu1a
      (Or.inr ⟨rfl, hx1.symm⟩)).symm
    have hu₂_ne : u₂ ≠ 0 := (ne_of_valueTransition_eq ha₀_lt hb₂ hc1_eq hy_eq hv0' hu2a
      (Or.inl ⟨rfl, hy0⟩)).symm
    have hu₁_lt := u₁.isLt; have hu₂_lt := u₂.isLt
    let k₁ : Fin 4 := ⟨u₁.val - 1, by omega⟩
    let k₂ : Fin 4 := ⟨u₂.val - 1, by omega⟩
    have hk₁_lt := k₁.isLt; have hk₂_lt := k₂.isLt
    let idx : Fin 60 := ⟨44 + 4 * k₁.val + k₂.val, by omega⟩
    have hidx : canonicalCluster60 idx =
        {seedCell6, minTransCell6, g11Cell k₁, g21Cell k₂} := by
      rw [canonicalCluster60_def]; dsimp only [idx]; split_ifs with h1 h2 h3 h4 <;> try omega
      have hk1' : (⟨((44 + 4 * k₁.val + k₂.val) - 44) / 4, by omega⟩ : Fin 4) = k₁ := by
        ext; dsimp; omega
      have hk2' : (⟨((44 + 4 * k₁.val + k₂.val) - 44) % 4, by omega⟩ : Fin 4) = k₂ := by
        ext; dsimp; omega
      rw [hk1', hk2']
    have hc1_lift := lift_minTransCell6_eq v c₀ c₁ ha₀_lt hv0 hv1 hc1_eq
    have hx_lift : x = liftValuePerm v (g11Cell k₁) * c₀ := by
      rw [hx_eq]; exact lift_g11_step v c₀ k₁ hb₁
        (by have h : (⟨k₁.val + 1, by omega⟩ : Fin 6) = u₁.castSucc := by ext; dsimp [k₁]; omega
            rw [h]; exact hu1a)
        (by have h : (⟨k₁.val + 2, by omega⟩ : Fin 6) = u₁.succ := by ext; dsimp [k₁]; omega
            rw [h]; exact hu1b)
    have hy_lift : y = liftValuePerm v (g21Cell k₂) * c₀ := by
      rw [hy_eq]; exact lift_g21_step v c₀ c₁ hc1_lift k₂ hb₂
        (by have h : (⟨k₂.val + 1, by omega⟩ : Fin 6) = u₂.castSucc := by ext; dsimp [k₂]; omega
            rw [h]; exact hu2a)
        (by have h : (⟨k₂.val + 2, by omega⟩ : Fin 6) = u₂.succ := by ext; dsimp [k₂]; omega
            rw [h]; exact hu2b)
    refine ⟨idx, v, ?_, hv0, consecutive_of_spanning hb₁ hb₂ (by omega) hu1a hu1b hu2a hu2b
      fun r hr ↦ ?_⟩
    · rw [hidx, liftCluster_four_cells, seedCell6_def, liftValuePerm_one, one_mul,
        ← hc1_lift, ← hx_lift, ← hy_lift, hz'_eq]
    · simp only [spanningSwaps60] at hr
      dsimp only [idx] at hr
      split_ifs at hr with h1 h2 h3 h4 <;> try omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | h2 | h3
      · exact Or.inl rfl
      · replace h2 := congrArg Fin.val h2; dsimp only at h2
        right; left; ext; dsimp [k₁] at h2 ⊢; omega
      · replace h3 := congrArg Fin.val h3; dsimp only at h3
        right; right; ext; dsimp [k₂] at h3 ⊢; omega

/-- **4-cc Classification Theorem**: for any `n : ℕ` and any 4-cc cluster `z` on `Fin n`,
there exist a canonical template index `idx : Fin 60`, a strictly monotone value embedding
`v : Fin 6 ↪o Fin (n + 6)`, and an embedded anchor cell `c₀ ∈ embedClusterPlus6 z` such that:
1. `embedClusterPlus6 z = liftCluster v c₀ (canonicalCluster60 idx)`,
2. `(v 0 : ℕ)` equals the minimum moved subcode value of `z`, and
3. for every `q : Fin 5` whose adjacent value swap `(q.castSucc, q.succ)` occurs in
   `canonicalCluster60 idx`, `(v q.succ : ℕ) = (v q.castSucc : ℕ) + 1`. -/
theorem exists_canonicalCluster60_representation {n : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster 4 z) :
    ∃ (idx : Fin 60) (v : Fin 6 ↪o Fin (n + 6)) (c₀ : Equiv.Perm (Fin (n + 6))),
      c₀ ∈ embedClusterPlus6 z ∧
      embedClusterPlus6 z = liftCluster v c₀ (canonicalCluster60 idx) ∧
      (v 0 : ℕ) = ((movedSubcodes z).min' (movedSubcodes_nonempty_of_isMCCCluster hz) : ℕ) ∧
      ∀ q : Fin 5,
        (∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
          π₂ = valueTransition π₁ q.castSucc q.succ) →
        (v q.succ : ℕ) = (v q.castSucc : ℕ) + 1 := by
  have hne := movedSubcodes_nonempty_of_isMCCCluster hz
  rcases exists_min_edge_of_isMCCCluster hz hne with ⟨d₀, hd₀, d₁, hd₁, a₀, ha₀_lt, hamin, hd1_eq⟩
  let z' := embedClusterPlus6 z
  have hz' : IsMCCCluster 4 z' := (embedClusterPlus6_isMCCCluster z).mpr hz
  let c₀ := embedPermPlus6 d₀
  let c₁ := embedPermPlus6 d₁
  have hc₀ : c₀ ∈ z' := Finset.mem_map.mpr ⟨d₀, hd₀, rfl⟩
  have hc₁ : c₁ ∈ z' := Finset.mem_map.mpr ⟨d₁, hd₁, rfl⟩
  have hc1_eq : c₁ = valueTransition c₀ ⟨a₀, by omega⟩ ⟨a₀ + 1, by omega⟩ := by
    dsimp [c₀, c₁]; rw [hd1_eq, embedPermPlus6_valueTransition]; rfl
  have hmin_le_moved : ∀ {w₁ w₂ : Equiv.Perm (Fin (n + 6))} {b : ℕ} (hb : b + 1 < n + 6),
      w₁ ∈ z' → w₂ ∈ z' → w₂ = valueTransition w₁ ⟨b, Nat.lt_of_succ_lt hb⟩ ⟨b + 1, hb⟩ →
      a₀ ≤ b ∧ b + 1 < n := by
    intro w₁ w₂ b hb hw₁ hw₂ heq
    have hb_lt_n : b + 1 < n := by
      have hadj : scmAdj w₁ w₂ := ⟨b, hb, heq⟩
      dsimp only [z'] at hw₁ hw₂
      rw [embedClusterPlus6_def] at hw₁ hw₂
      rcases Finset.mem_map.mp hw₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_map.mp hw₂ with ⟨e₂, _, rfl⟩
      rcases (scmAdj_embedPermPlus6 e₁ e₂).mp hadj with ⟨b', hb', heq'⟩
      have heq'' : embedPermPlus6 e₂ =
          valueTransition (embedPermPlus6 e₁) ⟨b', by omega⟩ ⟨b' + 1, by omega⟩ := by
        rw [heq', embedPermPlus6_valueTransition]; rfl
      change embedPermPlus6 e₂ = _ at heq
      have hval := congrArg
        (fun σ : Equiv.Perm (Fin (n + 6)) ↦
          σ ((embedPermPlus6 e₁).symm ⟨b, Nat.lt_of_succ_lt hb⟩))
        (heq.symm.trans heq'')
      simp only [valueTransition_apply, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply,
        Equiv.swap_apply_left] at hval
      by_cases hbb : b = b'
      · omega
      · by_cases hbb1 : b = b' + 1
        · subst hbb1
          rw [Equiv.swap_apply_right] at hval
          have := congrArg Fin.val hval; dsimp at this; omega
        · have hne1 : (⟨b, Nat.lt_of_succ_lt hb⟩ : Fin (n + 6)) ≠ ⟨b', by omega⟩ :=
            fun h ↦ hbb (congrArg Fin.val h)
          have hne2 : (⟨b, Nat.lt_of_succ_lt hb⟩ : Fin (n + 6)) ≠ ⟨b' + 1, by omega⟩ :=
            fun h ↦ hbb1 (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hval
          have := congrArg Fin.val hval; dsimp at this; omega
    dsimp only [z'] at hw₁ hw₂
    rw [embedClusterPlus6_def] at hw₁ hw₂
    rcases Finset.mem_map.mp hw₁ with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_map.mp hw₂ with ⟨e₂, he₂, rfl⟩
    have he2_eq : e₂ = valueTransition e₁ ⟨b, Nat.lt_of_succ_lt hb_lt_n⟩ ⟨b + 1, hb_lt_n⟩ := by
      apply embedPermPlus6_injective
      exact heq.trans (by rw [embedPermPlus6_valueTransition]; rfl)
    have huw : (⟨b, Nat.lt_of_succ_lt hb_lt_n⟩ : Fin n) ≠ ⟨b + 1, hb_lt_n⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hmem_b := (mem_movedSubcodes_of_valueTransition he₁ he₂ huw he2_eq).1
    have hle : (movedSubcodes z).min' hne ≤ ⟨b, Nat.lt_of_succ_lt hb_lt_n⟩ :=
      Finset.min'_le (movedSubcodes z) _ hmem_b
    have hle_nat : ((movedSubcodes z).min' hne : ℕ) ≤ b := hle
    exact ⟨by omega, hb_lt_n⟩
  rcases classify_4cc_of_valueEmb hz' hc₀ hc₁ (by omega) hc1_eq
    (fun b₁ b₂ hb₁ hb₂ ⟨x, hx_mem, hx_or⟩ ⟨y, hy_mem, w, hw_mem, hy_eq⟩ ↦ by
      have hb₁_bounds : a₀ ≤ b₁ ∧ b₁ + 1 < n := by
        rcases hx_or with h1 | h0
        · exact hmin_le_moved hb₁ hc₁ hx_mem h1
        · exact hmin_le_moved hb₁ hc₀ hx_mem h0
      have hb₂_bounds : a₀ ≤ b₂ ∧ b₂ + 1 < n := hmin_le_moved hb₂ hw_mem hy_mem hy_eq
      exact build_value_embedding ha₀_lt hb₁_bounds.2 hb₂_bounds.2 hb₁_bounds.1 hb₂_bounds.1) with
    ⟨idx, v, hz'_eq, hv0, hconsec⟩
  exact ⟨idx, v, c₀, hc₀, hz'_eq, by omega, hconsec⟩

/-- Any 4-cc cluster on `Fin 6` containing `1` (`seedCell6`) and `minTransCell6` is equal to
one of the 60 canonical cluster templates `canonicalCluster60 idx`. -/
theorem exists_canonicalCluster60_of_mem_one_minTrans {W : Finset (Equiv.Perm (Fin 6))}
    (hW : IsMCCCluster 4 W) (h1 : (1 : Equiv.Perm (Fin 6)) ∈ W)
    (hmin : minTransCell6 ∈ W) :
    ∃ idx : Fin 60, W = canonicalCluster60 idx := by
  let idEmb : Fin 6 ↪o Fin 6 := RelEmbedding.refl (· ≤ ·)
  rcases classify_4cc_of_valueEmb hW h1 hmin (by decide) rfl
    (fun b₁ b₂ hb₁ hb₂ _ _ ↦ ⟨idEmb, rfl, rfl,
      ⟨⟨b₁, by omega⟩, rfl, rfl⟩, ⟨⟨b₂, by omega⟩, rfl, rfl⟩⟩) with
    ⟨idx, v, hW_eq, _, _⟩
  refine ⟨idx, ?_⟩
  have hv_id : v = idEmb := by
    refine orderEmb_eq_of_range_eq v idEmb ?_
    have huniv : Finset.univ.image v = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ v.injective]; simp)
    ext x
    have hx := Finset.ext_iff.mp huniv x
    simpa [idEmb] using hx
  subst hv_id
  rw [hW_eq, liftCluster_def]
  ext π
  have hid_perm : ∀ α : Equiv.Perm (Fin 6), liftValuePerm idEmb α * 1 = α := by
    intro α
    ext x
    have h1 : liftValuePerm idEmb α (idEmb x) = idEmb (α x) := liftValuePerm_apply idEmb α x
    exact congrArg Fin.val h1
  simp [hid_perm]

end Classification4CC

end Papers.arxiv_2610_37395
