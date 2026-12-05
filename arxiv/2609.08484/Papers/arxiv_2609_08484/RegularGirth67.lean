module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Michael S. Lang, "Sequence
   b-colorings in graphs", arXiv:2609.08484, https://arxiv.org/abs/2609.08484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08484.Basic
public import Papers.arxiv_2609_08484.CyclesMod12
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Sequence b-Colorings of Regular Graphs: Girth Toolkit, Kouider's Theorem, and Girth 6

Formalizes the girth infrastructure, Kouider's theorem, and Theorem `t:girth6` from Section 5 of
`arXiv:2609.08484` (excluding Proposition `p:Heawood`, which is formalized in
`Heawood.lean`):
- Girth bridges (`not_isAcyclic_of_isRegularOfDegree_ge_two`,
  `le_girth_iff_le_egirth_of_isRegularOfDegree_ge_two`), short-cycle prohibitions, and
  conflict-avoiding bijection lemmas (`exists_equiv_avoiding_partialInj`,
  `exists_equiv_avoiding_opp`, `exists_sec_equiv_avoiding`).
- Two-step neighborhood structures (`TwoStepNbhd`, `mkTwoStepNbhd`, `EdgeSide`, `mkEdgeSide`) and
  parameterized partial coloring extension (`exists_coloring_extend_of_inj_part`).
- Theorem `t:girth6`: every finite nonempty `d`-regular graph (`d ≥ 2`) of girth at least `6`
  realizes `(2, 1^d)`.
- Kouider's theorem (`[Koui-04]`): every finite nonempty `d`-regular graph of girth at least `6`
  realizes `(1^{d+1})` and has `bChromaticNumber G = d + 1`, together with the `φ_S(G) = d + 1`
  corollary (`seqBChromaticNumber_eq_add_one_of_realizesFinSeq`).

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 5
  (`\label{s:reg}`, lines 452–485).
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2609_08484

/-! ### 1. Girth Bridges, Short-Cycle Prohibitions, and Combinatorial Helpers -/

section GirthToolkit

private lemma ncard_neighborSet_eq_of_regular {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (v : V) : (G.neighborSet v).ncard = d := by
  rw [SimpleGraph.ncard_neighborSet, hreg v]

/-- A finite nonempty `d`-regular graph with `d ≥ 2` contains a cycle. -/
theorem not_isAcyclic_of_isRegularOfDegree_ge_two {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) : ¬ G.IsAcyclic := by
  have hncard := ncard_neighborSet_eq_of_regular hreg
  classical
  cases nonempty_fintype V
  intro hacyc
  have he := hacyc.ncard_edgeSet_add_one_le_card
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at he
  simp_rw [← SimpleGraph.ncard_neighborSet, hncard] at hs
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card] at hs
  have hmul : 2 * Nat.card V ≤ Nat.card V * d := by
    rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hd
  omega

/-- On a finite nonempty `d`-regular graph with `d ≥ 2`, `k ≤ G.girth ↔ (k : ℕ∞) ≤ G.egirth`. -/
theorem le_girth_iff_le_egirth_of_isRegularOfDegree_ge_two {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (k : ℕ) :
    k ≤ G.girth ↔ (k : ℕ∞) ≤ G.egirth := by
  have hne : G.egirth ≠ ⊤ :=
    SimpleGraph.egirth_eq_top.not.mpr (not_isAcyclic_of_isRegularOfDegree_ge_two hd hreg)
  rw [SimpleGraph.girth, ← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne]

private lemma walk_isCycle_of_cons_nodup {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) (q : G.Walk v u) (hnodup : q.support.Nodup) (hlen : 2 ≤ q.length) :
    (Walk.cons h q).IsCycle :=
  Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [Walk.isPath_def] using hnodup, by simpa using Nat.succ_le_succ hlen⟩

/-- A graph with extended girth at least `4` contains no triangle. -/
lemma no_triangle_of_egirth_ge_four {V : Type*} {G : SimpleGraph V}
    (hg : (4 : ℕ∞) ≤ G.egirth) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have hc : w.IsCycle := walk_isCycle_of_cons_nodup hab (.cons hbc (.cons hca .nil))
    (by simp [hbc.ne, hab.ne', hca.ne]) (by simp)
  have hle := hg.trans hc.egirth_le_length
  dsimp [w] at hle; norm_cast at hle

/-- A graph with extended girth at least `5` contains no `4`-cycle. -/
lemma no_c4_of_egirth_ge_five {V : Type*} {G : SimpleGraph V}
    (hg : (5 : ℕ∞) ≤ G.egirth) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hc : w.IsCycle := walk_isCycle_of_cons_nodup hab (.cons hbc (.cons hcd (.cons hda .nil)))
    (by simp [hbc.ne, hbd, hab.ne', hcd.ne, hac.symm, hda.ne]) (by simp)
  have hle := hg.trans hc.egirth_le_length
  dsimp [w] at hle; norm_cast at hle

/-- A graph with extended girth at least `6` contains no `5`-cycle. -/
lemma no_c5_of_egirth_ge_six {V : Type*} {G : SimpleGraph V}
    (hg : (6 : ℕ∞) ≤ G.egirth) {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hnd : [a, b, c, d, e].Nodup) : False := by
  have hp : [b, c, d, e, a].Nodup :=
    hnd.perm (List.perm_append_comm (l₁ := [a]) (l₂ := [b, c, d, e]))
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil))))
  have hc : w.IsCycle := walk_isCycle_of_cons_nodup hab
    (.cons hbc (.cons hcd (.cons hde (.cons hea .nil)))) (by simpa using hp) (by simp)
  have hle := hg.trans hc.egirth_le_length
  dsimp [w] at hle; norm_cast at hle

/-- A graph with extended girth at least `7` contains no `6`-cycle. -/
lemma no_c6_of_egirth_ge_seven {V : Type*} {G : SimpleGraph V}
    (hg : (7 : ℕ∞) ≤ G.egirth) {a b c d e f : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a)
    (hnd : [a, b, c, d, e, f].Nodup) : False := by
  have hp : [b, c, d, e, f, a].Nodup :=
    hnd.perm (List.perm_append_comm (l₁ := [a]) (l₂ := [b, c, d, e, f]))
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))
  have hc : w.IsCycle := walk_isCycle_of_cons_nodup hab
    (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))
    (by simpa using hp) (by simp)
  have hle := hg.trans hc.egirth_le_length
  dsimp [w] at hle; norm_cast at hle

/-- A graph with extended girth at least `8` contains no `7`-cycle. -/
lemma no_c7_of_egirth_ge_eight {V : Type*} {G : SimpleGraph V}
    (hg : (8 : ℕ∞) ≤ G.egirth) {a b c d e f g : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfg : G.Adj f g) (hga : G.Adj g a)
    (hnd : [a, b, c, d, e, f, g].Nodup) : False := by
  have hp : [b, c, d, e, f, g, a].Nodup :=
    hnd.perm (List.perm_append_comm (l₁ := [a]) (l₂ := [b, c, d, e, f, g]))
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg (.cons hga .nil))))))
  have hc : w.IsCycle := walk_isCycle_of_cons_nodup hab
    (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg (.cons hga .nil))))))
    (by simpa using hp) (by simp)
  have hle := hg.trans hc.egirth_le_length
  dsimp [w] at hle; norm_cast at hle

/-- Cardinality of `Fin n` excluding two distinct elements. -/
lemma card_subtype_ne_two {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Fintype.card {c : Fin n // c ≠ a ∧ c ≠ b} = n - 2 := by
  have h1 : Fintype.card {c : Fin n // ¬ (c = a ∨ c = b)} =
      Fintype.card {c : Fin n // c ≠ a ∧ c ≠ b} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_or)
  have h2 : (Finset.univ.filter fun c : Fin n ↦ c = a ∨ c = b) = {a, b} := by ext c; simp
  rw [← h1, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, h2,
    Finset.card_pair hab]

/-- Given a partial injection `forb : α → Option β` between finite types of equal cardinality
`≥ 2`, there exists a bijection `f : α ≃ β` avoiding `forb` at every element. -/
lemma exists_equiv_avoiding_partialInj {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) (h2 : 2 ≤ Fintype.card α) (forb : α → Option β)
    (hinj : ∀ a₁ a₂ b, forb a₁ = some b → forb a₂ = some b → a₁ = a₂) :
    ∃ f : α ≃ β, ∀ a : α, forb a ≠ some (f a) := by
  classical
  let S : Finset α := Finset.univ.filter fun a ↦ (forb a).isSome
  let g : ↥S → β := fun a ↦ (forb a.1).get (Finset.mem_filter.mp a.2).2
  have hg_inj : Function.Injective g := fun a₁ a₂ heq ↦
    Subtype.ext (hinj a₁.1 a₂.1 (g a₁) (Option.some_get _).symm
      (heq ▸ (Option.some_get _).symm))
  let T : Finset β := Finset.univ.image g
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]
  have hrest_card : Fintype.card ↥(Sᶜ : Finset α) = Fintype.card ↥(Tᶜ : Finset β) := by
    simp only [Fintype.card_coe, Finset.card_compl]; omega
  let eRest : ↥(Sᶜ : Finset α) ≃ ↥(Tᶜ : Finset β) :=
    (Fintype.equivFinOfCardEq hrest_card).trans (Fintype.equivFin _).symm
  let e₀fn : α → β := fun a ↦
    if ha : a ∈ S then g ⟨a, ha⟩ else (eRest ⟨a, Finset.mem_compl.mpr ha⟩).1
  have he₀_inj : Function.Injective e₀fn := fun a₁ a₂ heq ↦ by
    by_cases h₁ : a₁ ∈ S <;> by_cases h₂ : a₂ ∈ S <;> simp only [e₀fn, h₁, h₂, ↓reduceDIte] at heq
    · exact congrArg Subtype.val (hg_inj heq)
    · exact absurd (heq ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
        (Finset.mem_compl.mp (eRest ⟨a₂, Finset.mem_compl.mpr h₂⟩).2)
    · exact absurd (heq.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
        (Finset.mem_compl.mp (eRest ⟨a₁, Finset.mem_compl.mpr h₁⟩).2)
    · exact congrArg Subtype.val (eRest.injective (Subtype.ext heq))
  let e₀ : α ≃ β := Equiv.ofBijective e₀fn
    ((Fintype.bijective_iff_injective_and_card e₀fn).mpr ⟨he₀_inj, hcard⟩)
  have he₀_S : ∀ a (ha : a ∈ S), forb a = some (e₀ a) := fun a ha ↦ by
    change forb a = some (if ha' : a ∈ S then g ⟨a, ha'⟩ else _)
    simp only [ha, ↓reduceDIte]; exact (Option.some_get _).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm α, ∀ a ∈ S, σ a ≠ a := by
    by_cases hS0 : S.card = 0
    · exact ⟨Equiv.refl α, fun a ha ↦ by rw [Finset.card_eq_zero.mp hS0] at ha; simp at ha⟩
    · by_cases hS1 : S.card = 1
      · obtain ⟨a₀, hS_eq⟩ := Finset.card_eq_one.mp hS1
        obtain ⟨a₁, a₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
        obtain ⟨b, hb⟩ : ∃ b : α, b ≠ a₀ := if h : a₁ = a₀ then ⟨a₂, h ▸ hne.symm⟩ else ⟨a₁, h⟩
        refine ⟨Equiv.swap a₀ b, fun a ha ↦ ?_⟩
        rw [hS_eq, Finset.mem_singleton] at ha; rw [ha, Equiv.swap_apply_left]; exact hb
      · have hS2 : 2 ≤ S.card := by omega
        have : NeZero S.card := ⟨by omega⟩
        let eFin : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
        let τ : Equiv.Perm ↥S := (eFin.trans (Equiv.addRight ⟨1, by omega⟩)).trans eFin.symm
        let σfn : α → α := fun a ↦ if ha : a ∈ S then (τ ⟨a, ha⟩).1 else a
        have hσinj : Function.Injective σfn := fun a₁ a₂ heq ↦ by
          by_cases h₁ : a₁ ∈ S <;> by_cases h₂ : a₂ ∈ S <;>
            simp only [σfn, h₁, h₂, ↓reduceDIte] at heq
          · exact congrArg Subtype.val (τ.injective (Subtype.ext heq))
          · exact absurd (heq ▸ (τ ⟨a₁, h₁⟩).2) h₂
          · exact absurd (heq.symm ▸ (τ ⟨a₂, h₂⟩).2) h₁
          · exact heq
        refine ⟨Equiv.ofBijective σfn
            ((Fintype.bijective_iff_injective_and_card σfn).mpr ⟨hσinj, rfl⟩), fun a ha ↦ ?_⟩
        change (if ha' : a ∈ S then (τ ⟨a, ha'⟩).1 else a) ≠ a
        simp only [ha, ↓reduceDIte]
        intro hfix
        have hfin := congrArg eFin (Subtype.ext hfix : τ ⟨a, ha⟩ = ⟨a, ha⟩)
        simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_addRight] at hfin
        have h10 : (⟨1, by omega⟩ : Fin S.card) = 0 :=
          add_left_cancel (a := eFin ⟨a, ha⟩) (hfin.trans (add_zero _).symm)
        exact absurd (congrArg Fin.val h10) (by simp)
  refine ⟨σ.trans e₀, fun a hforb ↦ ?_⟩
  have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by rw [hforb]; rfl⟩
  exact hσ a ha (e₀.injective (Option.some.inj (hforb.symm.trans (he₀_S a ha))))

/-- Five-element list `Nodup` helper from pairwise distinctness conditions. -/
lemma nodup5 {α : Type*} {a b c d e : α}
    (h₁ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) (h₂ : b ≠ c ∧ b ≠ d ∧ b ≠ e)
    (h₃ : c ≠ d ∧ c ≠ e) (h₄ : d ≠ e) : [a, b, c, d, e].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- Six-element list `Nodup` helper from pairwise distinctness conditions. -/
lemma nodup6 {α : Type*} {a b c d e f : α}
    (h₁ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f)
    (h₂ : b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f)
    (h₃ : c ≠ d ∧ c ≠ e ∧ c ≠ f) (h₄ : d ≠ e ∧ d ≠ f) (h₅ : e ≠ f) :
    [a, b, c, d, e, f].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- Seven-element list `Nodup` helper from pairwise distinctness conditions. -/
lemma nodup7 {α : Type*} {a b c d e f g : α}
    (h₁ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ a ≠ g)
    (h₂ : b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ b ≠ g)
    (h₃ : c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ c ≠ g)
    (h₄ : d ≠ e ∧ d ≠ f ∧ d ≠ g) (h₅ : e ≠ f ∧ e ≠ g) (h₆ : f ≠ g) :
    [a, b, c, d, e, f, g].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- Constructs a bijection `α ≃ β` avoiding color conflicts across an edge-matching to `Opp`. -/
lemma exists_equiv_avoiding_opp {V α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph V} {d : ℕ} (hcard : Fintype.card α = Fintype.card β)
    (h2 : 2 ≤ Fintype.card α) (toV : α → V) (toCol : β → Fin (d + 1))
    (hinjCol : Function.Injective toCol) (Opp : Finset V) (colOpp : ↥Opp → Fin (d + 1))
    (hright : ∀ a (z₁ z₂ : ↥Opp), G.Adj (toV a) z₁.1 → G.Adj (toV a) z₂.1 → z₁ = z₂)
    (hleft : ∀ a₁ a₂ (z₁ z₂ : ↥Opp), G.Adj (toV a₁) z₁.1 → G.Adj (toV a₂) z₂.1 → a₁ = a₂) :
    ∃ g : α ≃ β, ∀ a (z : ↥Opp), G.Adj (toV a) z.1 → toCol (g a) ≠ colOpp z := by
  classical
  let forb : α → Option β := fun a ↦
    if h : ∃ z : ↥Opp, ∃ b : β, toCol b = colOpp z ∧ G.Adj (toV a) z.1 then
      some h.choose_spec.choose
    else none
  have hinj : ∀ a₁ a₂ b, forb a₁ = some b → forb a₂ = some b → a₁ = a₂ := fun a₁ a₂ b h₁ h₂ ↦ by
    dsimp [forb] at h₁ h₂
    split_ifs at h₁ with hex₁
    split_ifs at h₂ with hex₂
    exact hleft a₁ a₂ hex₁.choose hex₂.choose
      hex₁.choose_spec.choose_spec.2 hex₂.choose_spec.choose_spec.2
  obtain ⟨g, hg⟩ := exists_equiv_avoiding_partialInj hcard h2 forb hinj
  refine ⟨g, fun a z hadj heq ↦ ?_⟩
  have hex : ∃ z' : ↥Opp, ∃ b : β, toCol b = colOpp z' ∧ G.Adj (toV a) z'.1 := ⟨z, g a, heq, hadj⟩
  have hz_eq : hex.choose = z := hright a hex.choose z hex.choose_spec.choose_spec.2 hadj
  have hb_eq : hex.choose_spec.choose = g a :=
    hinjCol (hex.choose_spec.choose_spec.1.trans (hz_eq ▸ heq.symm))
  exact hg a (by simp only [forb, hex, ↓reduceDIte, hb_eq])

/-- Constructs indexed bijections `↥(sec i) ≃ K i` fixing `root ↦ c₀` and avoiding `Opp`. -/
lemma exists_sec_equiv_avoiding {V I : Type*}
    {G : SimpleGraph V} {d : ℕ} (hd : 3 ≤ d) (sec : I → Finset V) (i₀ : I) (root : V)
    (hroot : root ∈ sec i₀) (K : I → Type) [∀ i, Fintype (K i)]
    (toCol : ∀ {i : I}, K i → Fin (d + 1)) (htocol : ∀ {i : I}, Function.Injective (@toCol i))
    (hsec_card : ∀ i, (sec i).card = d - 1) (hK_card : ∀ i, Fintype.card (K i) = d - 1)
    (c₀ : K i₀) (Opp : Finset V) (colOpp : ↥Opp → Fin (d + 1))
    (h_d3 : d = 3 → ∀ (c : K i₀) (z : ↥Opp), c ≠ c₀ → toCol c ≠ colOpp z)
    (hmatch_right : ∀ (i : I) (p : ↥(sec i)) (z₁ z₂ : ↥Opp),
      G.Adj p.1 z₁.1 → G.Adj p.1 z₂.1 → z₁ = z₂)
    (hmatch_left : ∀ (i : I) (p₁ p₂ : ↥(sec i)) (z₁ z₂ : ↥Opp),
      G.Adj p₁.1 z₁.1 → G.Adj p₂.1 z₂.1 → p₁ = p₂) :
    ∃ f : (i : I) → ↥(sec i) ≃ K i,
      (f i₀ ⟨root, hroot⟩ = c₀) ∧
      (∀ (i : I) (p : ↥(sec i)) (z : ↥Opp), p.1 ≠ root → G.Adj p.1 z.1 →
        toCol (f i p) ≠ colOpp z) := by
  classical
  have hex_ne : ∀ (i : I), i ≠ i₀ →
      ∃ g : ↥(sec i) ≃ K i, ∀ (p : ↥(sec i)) (z : ↥Opp),
        G.Adj p.1 z.1 → toCol (g p) ≠ colOpp z := fun i _ ↦
    exists_equiv_avoiding_opp (by simp [hsec_card i, hK_card i]) (by simp [hsec_card i]; omega)
      Subtype.val (@toCol i) (@htocol i) Opp colOpp (hmatch_right i) (hmatch_left i)
  let S' := {p : ↥(sec i₀) // p.1 ≠ root}
  let K' := {c : K i₀ // c ≠ c₀}
  have hS'_card : Fintype.card S' = d - 2 := by
    have hc : Fintype.card {p : ↥(sec i₀) // p ≠ ⟨root, hroot⟩} = d - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe, hsec_card i₀]
      omega
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦
      ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩)).trans hc
  have hK'_card : Fintype.card K' = d - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hK_card i₀]; omega
  obtain ⟨g', hg'⟩ : ∃ g' : S' ≃ K', ∀ (p : S') (z : ↥Opp),
      G.Adj p.1.1 z.1 → toCol (g' p).1 ≠ colOpp z := by
    by_cases hd3 : d = 3
    · let g' : S' ≃ K' := (Fintype.equivFinOfCardEq hS'_card).trans
        (Fintype.equivFinOfCardEq hK'_card).symm
      exact ⟨g', fun p z _ ↦ h_d3 hd3 (g' p).1 z (g' p).2⟩
    · exact exists_equiv_avoiding_opp (hS'_card.trans hK'_card.symm) (by rw [hS'_card]; omega)
        (fun p : S' ↦ p.1.1) (fun c : K' ↦ toCol c.1)
        ((@htocol i₀).comp Subtype.val_injective) Opp colOpp (fun p ↦ hmatch_right i₀ p.1)
        (fun p₁ p₂ z₁ z₂ ha₁ ha₂ ↦ Subtype.ext (hmatch_left i₀ p₁.1 p₂.1 z₁ z₂ ha₁ ha₂))
  choose gNe hgNe using hex_ne
  let g₀fn : ↥(sec i₀) → K i₀ := fun p ↦ if hp : p.1 = root then c₀ else (g' ⟨p, hp⟩).1
  have hg₀_inj : Function.Injective g₀fn := fun p₁ p₂ heq ↦ by
    by_cases h₁ : p₁.1 = root <;> by_cases h₂ : p₂.1 = root <;>
      simp only [g₀fn, h₁, h₂, ↓reduceDIte] at heq
    · exact Subtype.ext (h₁.trans h₂.symm)
    · exact absurd heq.symm (g' ⟨p₂, h₂⟩).2
    · exact absurd heq (g' ⟨p₁, h₁⟩).2
    · exact congrArg Subtype.val (g'.injective (Subtype.ext heq))
  let g₀ : ↥(sec i₀) ≃ K i₀ := Equiv.ofBijective g₀fn
    ((Fintype.bijective_iff_injective_and_card g₀fn).mpr
      ⟨hg₀_inj, by simp [hsec_card i₀, hK_card i₀]⟩)
  refine ⟨fun i ↦ if hi : i = i₀ then hi ▸ g₀ else gNe i hi, by simp [g₀, g₀fn],
    fun i p z hpr hadj ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi; simp only [↓reduceDIte, g₀, Equiv.ofBijective_apply, g₀fn, hpr]
    exact hg' ⟨p, hpr⟩ z hadj
  · simp only [hi, ↓reduceDIte]; exact hgNe i hi p z hadj

end GirthToolkit

/-! ### 2. Shared Two-Step Neighborhood Structure (`d ≥ 2`, `egirth ≥ 6`) -/

section TwoStepNbhd

/-- Indexed first and second neighborhoods around a base vertex `x` in a `d`-regular graph of
extended girth at least `6`. -/
structure TwoStepNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (hd : 2 ≤ d) (hncard : ∀ v : V, (G.neighborSet v).ncard = d)
    (hg : (6 : ℕ∞) ≤ G.egirth) (x : V) where
  /-- First-neighborhood enumeration `N(x) = {xv i | i : Fin d}`. -/
  xv : Fin d → V
  xv_inj : Function.Injective xv
  adj_x_xv : ∀ i : Fin d, G.Adj x (xv i)
  surj_x : ∀ w : V, G.Adj x w → ∃ i : Fin d, xv i = w
  /-- Second-neighborhood enumeration `N(xv i) \ {x} = {bv i j _ | j ≠ i}`. -/
  bv : (i j : Fin d) → j ≠ i → V
  bv_inj_same : ∀ (i j₁ j₂ : Fin d) (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i),
    bv i j₁ h₁ = bv i j₂ h₂ → j₁ = j₂
  adj_xv_bv : ∀ (i j : Fin d) (hij : j ≠ i), G.Adj (xv i) (bv i j hij)
  bv_ne_x : ∀ (i j : Fin d) (hij : j ≠ i), bv i j hij ≠ x
  surj_xv : ∀ (i : Fin d) (w : V), G.Adj (xv i) w → w = x ∨ ∃ (j : Fin d) (hij : j ≠ i),
    bv i j hij = w

/-- Constructs a `TwoStepNbhd` around `x`. -/
noncomputable def mkTwoStepNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (hd : 2 ≤ d) (hncard : ∀ v : V, (G.neighborSet v).ncard = d)
    (hg : (6 : ℕ∞) ≤ G.egirth) (x : V) : TwoStepNbhd G d hd hncard hg x := by
  let nbr (v : V) : Finset V := (Set.toFinite (G.neighborSet v)).toFinset
  have hmem_nbr (v w : V) : w ∈ nbr v ↔ G.Adj v w := Set.Finite.mem_toFinset _
  have hcard_nbr (v : V) : (nbr v).card = d := by
    rw [← Set.ncard_coe_finset]; simpa [nbr, Set.Finite.coe_toFinset] using hncard v
  let ex : Fin d ≃ ↥(nbr x) := (Fintype.equivFinOfCardEq (by simp [hcard_nbr x])).symm
  let B (i : Fin d) : Finset V := (nbr (ex i).1).erase x
  have hx_mem (i : Fin d) : x ∈ nbr (ex i).1 :=
    (hmem_nbr _ _).mpr ((hmem_nbr _ _).mp (ex i).2).symm
  have hBcard (i : Fin d) : (B i).card = d - 1 := by
    rw [Finset.card_erase_of_mem (hx_mem i), hcard_nbr]
  have hKcard (i : Fin d) : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    simp [Fintype.card_subtype_compl, Fintype.card_fin]
  let eb (i : Fin d) : {j : Fin d // j ≠ i} ≃ ↥(B i) :=
    (Fintype.equivFinOfCardEq (hKcard i)).trans
      (Fintype.equivFinOfCardEq (by simp [hBcard i])).symm
  refine ⟨fun i ↦ (ex i).1, fun i₁ i₂ h ↦ ex.injective (Subtype.ext h),
    fun i ↦ (hmem_nbr _ _).mp (ex i).2, ?_,
    fun i j hij ↦ (eb i ⟨j, hij⟩).1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, hi⟩ := ex.surjective ⟨w, (hmem_nbr _ _).mpr hw⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · intro i j₁ j₂ h₁ h₂ heq
    exact congrArg Subtype.val ((eb i).injective (Subtype.ext heq))
  · intro i j hij
    exact (hmem_nbr _ _).mp (Finset.mem_of_mem_erase (eb i ⟨j, hij⟩).2)
  · intro i j hij
    exact (Finset.mem_erase.mp (eb i ⟨j, hij⟩).2).1
  · intro i w hw
    by_cases hwx : w = x
    · exact Or.inl hwx
    · right
      have hwB : w ∈ B i := Finset.mem_erase.mpr ⟨hwx, (hmem_nbr _ _).mpr hw⟩
      obtain ⟨⟨j, hij⟩, hj⟩ := (eb i).surjective ⟨w, hwB⟩
      exact ⟨j, hij, congrArg Subtype.val hj⟩

lemma TwoStepNbhd.xv_ne_x {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {hd : 2 ≤ d} {hncard : ∀ v : V, (G.neighborSet v).ncard = d}
    {hg : (6 : ℕ∞) ≤ G.egirth} {x : V} (N : TwoStepNbhd G d hd hncard hg x) (i : Fin d) :
    N.xv i ≠ x := (N.adj_x_xv i).ne'

lemma TwoStepNbhd.not_adj_xv {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {hd : 2 ≤ d} {hncard : ∀ v : V, (G.neighborSet v).ncard = d}
    {hg : (6 : ℕ∞) ≤ G.egirth} {x : V} (N : TwoStepNbhd G d hd hncard hg x) (i j : Fin d) :
    ¬ G.Adj (N.xv i) (N.xv j) := fun hadj ↦
  no_triangle_of_egirth_ge_four (le_trans (by decide) hg) (N.adj_x_xv i) hadj (N.adj_x_xv j).symm

lemma TwoStepNbhd.bv_ne_xv {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {hd : 2 ≤ d} {hncard : ∀ v : V, (G.neighborSet v).ncard = d}
    {hg : (6 : ℕ∞) ≤ G.egirth} {x : V} (N : TwoStepNbhd G d hd hncard hg x)
    (i j : Fin d) (hij : j ≠ i) (k : Fin d) : N.bv i j hij ≠ N.xv k := fun heq ↦
  N.not_adj_xv i k (heq ▸ N.adj_xv_bv i j hij)

lemma TwoStepNbhd.bv_inj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {hd : 2 ≤ d} {hncard : ∀ v : V, (G.neighborSet v).ncard = d}
    {hg : (6 : ℕ∞) ≤ G.egirth} {x : V} (N : TwoStepNbhd G d hd hncard hg x)
    {i₁ j₁ i₂ j₂ : Fin d} {h₁ : j₁ ≠ i₁} {h₂ : j₂ ≠ i₂}
    (heq : N.bv i₁ j₁ h₁ = N.bv i₂ j₂ h₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  by_cases hi : i₁ = i₂
  · subst hi; exact ⟨rfl, N.bv_inj_same i₁ j₁ j₂ h₁ h₂ heq⟩
  · exfalso
    exact no_c4_of_egirth_ge_five (le_trans (by decide) hg)
      (N.adj_x_xv i₁) (N.adj_xv_bv i₁ j₁ h₁)
      (heq ▸ N.adj_xv_bv i₂ j₂ h₂).symm (N.adj_x_xv i₂).symm
      (N.bv_ne_x i₁ j₁ h₁).symm (fun h ↦ hi (N.xv_inj h))

lemma TwoStepNbhd.not_adj_x_bv {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {hd : 2 ≤ d} {hncard : ∀ v : V, (G.neighborSet v).ncard = d}
    {hg : (6 : ℕ∞) ≤ G.egirth} {x : V} (N : TwoStepNbhd G d hd hncard hg x)
    (i j : Fin d) (hij : j ≠ i) : ¬ G.Adj x (N.bv i j hij) := fun hadj ↦
  no_triangle_of_egirth_ge_four (le_trans (by decide) hg)
    (N.adj_x_xv i) (N.adj_xv_bv i j hij) hadj.symm

lemma TwoStepNbhd.not_adj_xv_bv {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {hd : 2 ≤ d} {hncard : ∀ v : V, (G.neighborSet v).ncard = d}
    {hg : (6 : ℕ∞) ≤ G.egirth} {x : V} (N : TwoStepNbhd G d hd hncard hg x)
    {k i j : Fin d} (hij : j ≠ i) (hki : k ≠ i) : ¬ G.Adj (N.xv k) (N.bv i j hij) := fun hadj ↦
  no_c4_of_egirth_ge_five (le_trans (by decide) hg)
    (N.adj_x_xv k) hadj (N.adj_xv_bv i j hij).symm (N.adj_x_xv i).symm
    (N.bv_ne_x i j hij).symm (fun h ↦ hki (N.xv_inj h))

lemma TwoStepNbhd.not_adj_bv {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} {hd : 2 ≤ d} {hncard : ∀ v : V, (G.neighborSet v).ncard = d}
    {hg : (6 : ℕ∞) ≤ G.egirth} {x : V} (N : TwoStepNbhd G d hd hncard hg x)
    {i₁ j₁ i₂ j₂ : Fin d} (h₁ : j₁ ≠ i₁) (h₂ : j₂ ≠ i₂) :
    ¬ G.Adj (N.bv i₁ j₁ h₁) (N.bv i₂ j₂ h₂) := fun hadj ↦ by
  by_cases hi : i₁ = i₂
  · subst hi
    exact no_triangle_of_egirth_ge_four (le_trans (by decide) hg)
      (N.adj_xv_bv i₁ j₁ h₁) hadj (N.adj_xv_bv i₁ j₂ h₂).symm
  · have hne_xv : N.xv i₁ ≠ N.xv i₂ := fun h ↦ hi (N.xv_inj h)
    have hnd : [x, N.xv i₁, N.bv i₁ j₁ h₁, N.bv i₂ j₂ h₂, N.xv i₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨(N.xv_ne_x i₁).symm, (N.bv_ne_x i₁ j₁ h₁).symm, (N.bv_ne_x i₂ j₂ h₂).symm,
          (N.xv_ne_x i₂).symm⟩,
        ⟨(N.bv_ne_xv i₁ j₁ h₁ i₁).symm, (N.bv_ne_xv i₂ j₂ h₂ i₁).symm, hne_xv⟩,
        ⟨hadj.ne, (N.bv_ne_xv i₁ j₁ h₁ i₂)⟩, (N.bv_ne_xv i₂ j₂ h₂ i₂)⟩
    exact no_c5_of_egirth_ge_six hg (N.adj_x_xv i₁) (N.adj_xv_bv i₁ j₁ h₁) hadj
      (N.adj_xv_bv i₂ j₂ h₂).symm (N.adj_x_xv i₂).symm hnd

/-- Extends an injective parameterized partial coloring to all of `G` while witnessing CDVs. -/
lemma exists_coloring_extend_of_inj_part {V P : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} (toV : P → V) (hinj : Function.Injective toV) (pCol : P → Fin (d + 1))
    (hprop : ∀ p q : P, G.Adj (toV p) (toV q) → pCol p ≠ pCol q)
    (hdeg : ∀ v : V, v ∉ Set.range toV → (G.neighborSet v).ncard ≤ d) :
    ∃ c : G.Coloring (Fin (d + 1)),
      (∀ p : P, c (toV p) = pCol p) ∧
      (∀ p : P, (∀ a : Fin (d + 1), a = pCol p ∨ ∃ q : P, G.Adj (toV p) (toV q) ∧ pCol q = a) →
        IsCDV G c (toV p)) := by
  classical
  let S : Set V := Set.range toV
  let col₀ : S → Fin (d + 1) := fun s ↦ pCol s.2.choose
  have hcol₀_eq (p : P) : col₀ ⟨toV p, p, rfl⟩ = pCol p := by
    dsimp [col₀]; exact congrArg pCol (hinj (⟨toV p, p, rfl⟩ : S).2.choose_spec)
  have hcol₀_prop : ∀ u v : S, G.Adj u.1 v.1 → col₀ u ≠ col₀ v := fun u v hadj ↦ by
    apply hprop u.2.choose v.2.choose
    simpa [u.2.choose_spec, v.2.choose_spec] using hadj
  obtain ⟨c, hc⟩ := exists_coloring_extend_subset G d S col₀ hcol₀_prop hdeg
  refine ⟨c, fun p ↦ (hc ⟨toV p, p, rfl⟩).trans (hcol₀_eq p), fun p hdom ↦ ?_⟩
  refine IsCDV.of_partial_coloring hc ⟨toV p, p, rfl⟩ fun a ↦ ?_
  rcases hdom a with rfl | ⟨q, hadj, rfl⟩
  · exact Or.inl (hcol₀_eq p).symm
  · exact Or.inr ⟨⟨toV q, q, rfl⟩, hadj, hcol₀_eq q⟩

/-- Two-step neighborhood on one side of an edge `u ~ v`: neighbors `nbrv i ∈ N(u) \ {v}` and
second-neighborhood sets `sec i = N(nbrv i) \ {u}`. -/
structure EdgeSide {V : Type*} (G : SimpleGraph V) (I : Type*) [Fintype I] (u v : V) where
  /-- First-step neighbors of `u` distinct from `v`. -/
  nbrv : I → V
  nbrv_inj : Function.Injective nbrv
  adj_root : ∀ i : I, G.Adj u (nbrv i)
  ne_opp : ∀ i : I, nbrv i ≠ v
  /-- Second-step neighbor sets `N(nbrv i) \ {u}`. -/
  sec : I → Finset V
  sec_card : ∀ i : I, (sec i).card = Fintype.card I
  sec_adj : ∀ (i : I) {w : V}, w ∈ sec i → G.Adj (nbrv i) w
  sec_ne_root : ∀ (i : I) {w : V}, w ∈ sec i → w ≠ u

/-- Constructs an `EdgeSide G I u v` around an edge `G.Adj u v` in a `d`-regular graph. -/
noncomputable def mkEdgeSide {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} {d : ℕ} (hncard : ∀ x : V, (G.neighborSet x).ncard = d)
    (hI : Fintype.card I = d - 1) {u v : V} (huv : G.Adj u v) : EdgeSide G I u v := by
  let nbr (x : V) : Finset V := (Set.toFinite (G.neighborSet x)).toFinset
  have hmem (x w : V) : w ∈ nbr x ↔ G.Adj x w := Set.Finite.mem_toFinset _
  have hcard (x : V) : (nbr x).card = d := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hncard x
  let S := (nbr u).erase v
  have hScard : S.card = d - 1 := by
    rw [Finset.card_erase_of_mem ((hmem _ _).mpr huv), hcard]
  let e : I ≃ ↥S := (Fintype.equivFinOfCardEq hI).trans
    (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  refine ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h),
    fun i ↦ (hmem _ _).mp (Finset.mem_of_mem_erase (e i).2),
    fun i ↦ (Finset.mem_erase.mp (e i).2).1,
    fun i ↦ (nbr (e i).1).erase u, fun i ↦ ?_,
    fun i _ hw ↦ (hmem _ _).mp (Finset.mem_of_mem_erase hw),
    fun i _ hw ↦ (Finset.mem_erase.mp hw).1⟩
  have hu : u ∈ nbr (e i).1 := (hmem _ _).mpr ((hmem _ _).mp (Finset.mem_of_mem_erase (e i).2)).symm
  rw [Finset.card_erase_of_mem hu, hcard, hI]

section EdgeSideProps

variable {V I : Type*} [Fintype I] {G : SimpleGraph V} {u v : V}

lemma EdgeSide.nbrv_ne_root (s : EdgeSide G I u v) (i : I) : s.nbrv i ≠ u :=
  (s.adj_root i).ne'

lemma EdgeSide.not_adj_nbrv (s : EdgeSide G I u v) (hg4 : (4 : ℕ∞) ≤ G.egirth)
    (i j : I) : ¬ G.Adj (s.nbrv i) (s.nbrv j) := fun h ↦
  no_triangle_of_egirth_ge_four hg4 (s.adj_root i) h (s.adj_root j).symm

lemma EdgeSide.sec_ne_opp (s : EdgeSide G I u v) (hg4 : (4 : ℕ∞) ≤ G.egirth)
    (huv : G.Adj u v) (i : I) {w : V} (hw : w ∈ s.sec i) : w ≠ v := by
  rintro rfl; exact no_triangle_of_egirth_ge_four hg4 huv (s.sec_adj i hw).symm (s.adj_root i).symm

lemma EdgeSide.sec_ne_nbrv (s : EdgeSide G I u v) (hg4 : (4 : ℕ∞) ≤ G.egirth)
    (i j : I) {w : V} (hw : w ∈ s.sec i) : w ≠ s.nbrv j := by
  rintro rfl; exact s.not_adj_nbrv hg4 i j (s.sec_adj i hw)

lemma EdgeSide.sec_not_adj_root (s : EdgeSide G I u v) (hg4 : (4 : ℕ∞) ≤ G.egirth)
    (i : I) {w : V} (hw : w ∈ s.sec i) : ¬ G.Adj u w := fun h ↦
  no_triangle_of_egirth_ge_four hg4 (s.adj_root i) (s.sec_adj i hw) h.symm

lemma EdgeSide.sec_not_adj_opp (s : EdgeSide G I u v) (hg5 : (5 : ℕ∞) ≤ G.egirth)
    (huv : G.Adj u v) (i : I) {w : V} (hw : w ∈ s.sec i) : ¬ G.Adj v w := fun h ↦
  no_c4_of_egirth_ge_five hg5 (s.adj_root i) (s.sec_adj i hw) h.symm huv.symm
    (s.sec_ne_root i hw).symm (s.ne_opp i)

lemma EdgeSide.sec_not_adj_nbrv_ne (s : EdgeSide G I u v) (hg5 : (5 : ℕ∞) ≤ G.egirth)
    {i j : I} (hij : j ≠ i) {w : V} (hw : w ∈ s.sec i) : ¬ G.Adj (s.nbrv j) w := fun h ↦
  no_c4_of_egirth_ge_five hg5 (s.adj_root j) h (s.sec_adj i hw).symm (s.adj_root i).symm
    (s.sec_ne_root i hw).symm (fun heq ↦ hij (s.nbrv_inj heq))

lemma EdgeSide.sec_disj (s : EdgeSide G I u v) (hg5 : (5 : ℕ∞) ≤ G.egirth)
    {i j : I} (hij : i ≠ j) {w : V} (hwi : w ∈ s.sec i) : w ∉ s.sec j := fun hwj ↦
  s.sec_not_adj_nbrv_ne hg5 hij.symm hwi (s.sec_adj j hwj)

lemma EdgeSide.sec_not_adj_sec (s : EdgeSide G I u v) (hg6 : (6 : ℕ∞) ≤ G.egirth)
    {i j : I} {w₁ w₂ : V} (h₁ : w₁ ∈ s.sec i) (h₂ : w₂ ∈ s.sec j) : ¬ G.Adj w₁ w₂ :=
  fun hadj ↦ by
    by_cases hij : i = j
    · subst hij
      exact no_triangle_of_egirth_ge_four (le_trans (by decide) hg6) (s.sec_adj i h₁) hadj
        (s.sec_adj i h₂).symm
    · have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg6
      exact no_c5_of_egirth_ge_six hg6 (s.adj_root i) (s.sec_adj i h₁) hadj
        (s.sec_adj j h₂).symm (s.adj_root j).symm <|
        nodup5 ⟨(s.nbrv_ne_root i).symm, (s.sec_ne_root i h₁).symm,
            (s.sec_ne_root j h₂).symm, (s.nbrv_ne_root j).symm⟩
          ⟨(s.sec_ne_nbrv hg4 i i h₁).symm, (s.sec_ne_nbrv hg4 j i h₂).symm,
            fun h ↦ hij (s.nbrv_inj h)⟩
          ⟨hadj.ne, s.sec_ne_nbrv hg4 i j h₁⟩ (s.sec_ne_nbrv hg4 j j h₂)

lemma EdgeSide.nbrv_ne_opp (s₁ : EdgeSide G I u v) (s₂ : EdgeSide G I v u)
    (hg4 : (4 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) (i j : I) : s₁.nbrv i ≠ s₂.nbrv j := fun h ↦
  no_triangle_of_egirth_ge_four hg4 huv (s₂.adj_root j) (h ▸ s₁.adj_root i).symm

lemma EdgeSide.not_adj_nbrv_opp (s₁ : EdgeSide G I u v) (s₂ : EdgeSide G I v u)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) (i j : I) :
    ¬ G.Adj (s₁.nbrv i) (s₂.nbrv j) := fun h ↦
  no_c4_of_egirth_ge_five hg5 (s₁.adj_root i) h (s₂.adj_root j).symm huv.symm
    (s₂.ne_opp j).symm (s₁.ne_opp i)

lemma EdgeSide.sec_ne_nbrv_opp (s₁ : EdgeSide G I u v) (s₂ : EdgeSide G I v u)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) (i j : I) {w : V} (hw : w ∈ s₁.sec i) :
    w ≠ s₂.nbrv j := by
  rintro rfl; exact s₁.not_adj_nbrv_opp s₂ hg5 huv i j (s₁.sec_adj i hw)

lemma EdgeSide.sec_not_adj_nbrv_opp (s₁ : EdgeSide G I u v) (s₂ : EdgeSide G I v u)
    (hg6 : (6 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) (i j : I) {w : V} (hw : w ∈ s₁.sec i) :
    ¬ G.Adj (s₂.nbrv j) w := fun h ↦ by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg6
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg6
  exact no_c5_of_egirth_ge_six hg6 (s₁.adj_root i) (s₁.sec_adj i hw) h.symm
    (s₂.adj_root j).symm huv.symm <|
    nodup5 ⟨(s₁.nbrv_ne_root i).symm, (s₁.sec_ne_root i hw).symm, (s₂.ne_opp j).symm, huv.ne⟩
      ⟨(s₁.sec_ne_nbrv hg4 i i hw).symm, s₁.nbrv_ne_opp s₂ hg4 huv i j, s₁.ne_opp i⟩
      ⟨s₁.sec_ne_nbrv_opp s₂ hg5 huv i j hw, s₁.sec_ne_opp hg4 huv i hw⟩ (s₂.nbrv_ne_root j)

lemma EdgeSide.sec_disj_opp (s₁ : EdgeSide G I u v) (s₂ : EdgeSide G I v u)
    (hg6 : (6 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) {i j : I} {w : V} (h₁ : w ∈ s₁.sec i) :
    w ∉ s₂.sec j := fun h₂ ↦ s₁.sec_not_adj_nbrv_opp s₂ hg6 huv i j h₁ (s₂.sec_adj j h₂)

lemma EdgeSide.sec_not_adj_sec_opp (s₁ : EdgeSide G I u v) (s₂ : EdgeSide G I v u)
    (hg : (7 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) {i j : I} {w₁ w₂ : V}
    (h₁ : w₁ ∈ s₁.sec i) (h₂ : w₂ ∈ s₂.sec j) : ¬ G.Adj w₁ w₂ := fun hadj ↦ by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg
  exact no_c6_of_egirth_ge_seven hg (s₁.adj_root i) (s₁.sec_adj i h₁) hadj
    (s₂.sec_adj j h₂).symm (s₂.adj_root j).symm huv.symm <|
    nodup6 ⟨(s₁.nbrv_ne_root i).symm, (s₁.sec_ne_root i h₁).symm,
        (s₂.sec_ne_opp hg4 huv.symm j h₂).symm, (s₂.ne_opp j).symm, huv.ne⟩
      ⟨(s₁.sec_ne_nbrv hg4 i i h₁).symm, (s₂.sec_ne_nbrv_opp s₁ hg5 huv.symm j i h₂).symm,
        s₁.nbrv_ne_opp s₂ hg4 huv i j, s₁.ne_opp i⟩
      ⟨hadj.ne, s₁.sec_ne_nbrv_opp s₂ hg5 huv i j h₁, s₁.sec_ne_opp hg4 huv i h₁⟩
      ⟨s₂.sec_ne_nbrv hg4 j j h₂, s₂.sec_ne_root j h₂⟩ (s₂.nbrv_ne_root j)

end EdgeSideProps

end TwoStepNbhd

/-! ### 3. Theorem `t:girth6` (`(2, 1^d)`) and Kouider's Theorem (`(1^{d+1})`) -/

section Girth6AndKouider

private lemma realizes_oneAddFinSeq_three_of_isRegularOfDegree_two {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 2)
    (hg : (6 : ℕ∞) ≤ G.egirth) : RealizesFinSeq G (oneAddFinSeq 3) := by
  have hncard := ncard_neighborSet_eq_of_regular hreg
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C : G.ConnectedComponent := G.connectedComponentMk v₀
  let H : SimpleGraph C.supp := C.toSimpleGraph
  let : Fintype C.supp := Fintype.ofFinite C.supp
  have hHreg : H.IsRegularOfDegree 2 := fun u ↦ by
    rw [← SimpleGraph.ncard_neighborSet]
    have hbij : (H.neighborSet u).ncard = (G.neighborSet u.1).ncard :=
      Set.ncard_congr (fun w _ ↦ w.1) (fun _ hw ↦ hw) (fun _ _ _ _ h ↦ Subtype.ext h)
        fun y hy ↦ ⟨⟨y, by
          have hu : G.connectedComponentMk u.1 = C := u.2
          exact (ConnectedComponent.sound (Adj.reachable hy).symm).trans hu⟩, hy, rfl⟩
    rw [hbij, hncard]
  obtain ⟨hn3, ⟨iso⟩⟩ :=
    SimpleGraph.nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two
      C.connected_toSimpleGraph hHreg
  let n := Fintype.card ↥C
  change 3 ≤ n at hn3
  change H ≃g cycleGraph n at iso
  have hsub : H ⊑ G := ⟨⟨Subtype.val, fun h ↦ h⟩, Subtype.val_injective⟩
  have hn6 : 6 ≤ n := by
    have hle1 : (6 : ℕ∞) ≤ (cycleGraph n).egirth :=
      hg.trans (hsub.egirth_le.trans_eq iso.egirth_eq)
    have hlen : n - 3 + 3 = n := by omega
    have hc := (cycleGraph.isCycle_cycle (n := n - 3)).egirth_le_length
    rw [cycleGraph.length_cycle, hlen] at hc
    exact Nat.cast_le.mp (hle1.trans hc)
  let a := (n - 2) / 4
  let b := ((n - 2) % 4) / 2
  let c := (n - 2) % 2
  have hrealC : RealizesFinSeq (cycleGraph n) (finSeq3 2 1 1) :=
    (cycleGraph_realizes_t11_iff (n := n) (a := a) (b := b) (c := c) (t := 2)
      (by omega) (by dsimp [b]; omega) (by dsimp [c]; omega)
      (by dsimp [a, b, c]; omega) (by decide)).mpr (by dsimp [a, c]; omega)
  have hrealH : RealizesFinSeq H (oneAddFinSeq 3) := by
    have hseq : finSeq3 2 1 1 = oneAddFinSeq 3 := by ext i; fin_cases i <;> simp
    exact hseq ▸ (iso_realizesFinSeq_iff iso (finSeq3 2 1 1)).mpr hrealC
  obtain ⟨c₀, hc₀⟩ := realizesFinSeq_iff.mp hrealH
  have hsurj : Function.Surjective c₀ :=
    hc₀.surjective (fun i ↦ by rw [oneAddFinSeq_apply]; split_ifs <;> simp)
  have hprop : ∀ u v : C.supp, G.Adj u.1 v.1 → c₀ u ≠ c₀ v := fun _ _ h ↦ c₀.valid h
  have hdeg : ∀ v : V, v ∉ (C.supp : Set V) → (G.neighborSet v).ncard ≤ 2 :=
    fun v _ ↦ by rw [hncard]
  obtain ⟨col, hcol⟩ := exists_coloring_extend_subset G 2 C.supp c₀ hprop hdeg
  refine realizesFinSeq_iff.mpr ⟨col, coloringRealizes_iff.mpr fun i ↦ ?_⟩
  have hcdv_sub : (fun u : C.supp ↦ u.1) '' {u : C.supp | c₀ u = i ∧ IsCDV H c₀ u} ⊆
      {v : V | col v = i ∧ IsCDV G col v} := by
    rintro _ ⟨u, ⟨hci, hcdv⟩, rfl⟩
    refine ⟨(hcol u).trans hci, IsCDV.of_partial_coloring hcol u fun a ↦ ?_⟩
    obtain ⟨w, hw⟩ := hsurj a
    rcases (isCDV_iff.mp hcdv) a ⟨w, hw⟩ with heq | ⟨w', hadj, hw'⟩
    · exact Or.inl heq
    · exact Or.inr ⟨w', hadj, hw'⟩
  have hle := (coloringRealizes_iff.mp hc₀) i
  rw [cdvCount_def] at hle ⊢
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective] at hle
  exact hle.trans (Set.ncard_le_ncard hcdv_sub)

private inductive VPart6 (d : ℕ) (V : Type*) (A : Finset V) where
  | ptX
  | ptXv (i : Fin d)
  | ptBv (i j : Fin d) (hij : j ≠ i)
  | ptA (a : ↥A)

private lemma realizes_oneAddFinSeq_of_ge_three_of_egirth_ge_six {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : (6 : ℕ∞) ≤ G.egirth) :
    RealizesFinSeq G (oneAddFinSeq (d + 1)) := by
  have hncard := ncard_neighborSet_eq_of_regular hreg
  classical
  cases nonempty_fintype V
  have : NeZero d := ⟨by omega⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  let N := mkTwoStepNbhd G d (by omega) hncard hg x
  let i₀ : Fin d := ⟨1, by omega⟩
  have hi₀_ne : i₀ ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀])
  let y : V := N.bv i₀ 0 hi₀_ne.symm
  let nbr (v : V) : Finset V := (Set.toFinite (G.neighborSet v)).toFinset
  have hmem_nbr (v w : V) : w ∈ nbr v ↔ G.Adj v w := Set.Finite.mem_toFinset _
  have hcard_nbr (v : V) : (nbr v).card = d := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hncard v
  let A : Finset V := (nbr y).erase (N.xv i₀)
  have hxi₀_mem : N.xv i₀ ∈ nbr y := (hmem_nbr _ _).mpr (N.adj_xv_bv i₀ 0 hi₀_ne.symm).symm
  have hAcard : A.card = d - 1 := by rw [Finset.card_erase_of_mem hxi₀_mem, hcard_nbr]
  have hy_adj : ∀ a ∈ A, G.Adj y a := fun a ha ↦ (hmem_nbr _ _).mp (Finset.mem_of_mem_erase ha)
  have ha_ne_xi₀ : ∀ a ∈ A, a ≠ N.xv i₀ := fun a ha ↦ (Finset.mem_erase.mp ha).1
  let KA := {c : Fin (d + 1) // c ≠ (0 : Fin d).castSucc ∧ c ≠ i₀.castSucc}
  have hKA_card : Fintype.card KA = d - 1 := by
    have hne : (0 : Fin d).castSucc ≠ i₀.castSucc :=
      fun h ↦ hi₀_ne (Fin.castSucc_injective d h).symm
    simpa [KA] using card_subtype_ne_two hne
  let colA : ↥A ≃ KA := (Fintype.equivFinOfCardEq (by simp [hAcard])).trans
    (Fintype.equivFinOfCardEq hKA_card).symm
  have ha_ne_x : ∀ a ∈ A, a ≠ x := fun a ha hax ↦
    N.not_adj_x_bv i₀ 0 hi₀_ne.symm (hax ▸ (hy_adj a ha).symm)
  have ha_ne_xv : ∀ a ∈ A, ∀ k : Fin d, a ≠ N.xv k := fun a ha k hak ↦ by
    by_cases hk : k = i₀
    · exact ha_ne_xi₀ a ha (hak.trans (congrArg N.xv hk))
    · exact N.not_adj_xv_bv hi₀_ne.symm hk (hak ▸ (hy_adj a ha).symm)
  have ha_ne_bv : ∀ a ∈ A, ∀ {i j : Fin d} (hij : j ≠ i), a ≠ N.bv i j hij :=
    fun a ha _ _ hij hab ↦ N.not_adj_bv hi₀_ne.symm hij (hab ▸ hy_adj a ha)
  have ha_not_adj_x : ∀ a ∈ A, ¬ G.Adj x a := fun a ha hadj ↦
    no_c4_of_egirth_ge_five (le_trans (by decide) hg)
      (N.adj_x_xv i₀) (N.adj_xv_bv i₀ 0 hi₀_ne.symm) (hy_adj a ha) hadj.symm
      (N.bv_ne_x i₀ 0 hi₀_ne.symm).symm (fun h ↦ ha_ne_xv a ha i₀ h.symm)
  have ha_not_adj_xv : ∀ a ∈ A, ∀ k : Fin d, ¬ G.Adj (N.xv k) a := fun a ha k hadj ↦ by
    by_cases hk : k = i₀
    · subst hk
      exact no_triangle_of_egirth_ge_four (le_trans (by decide) hg)
        (N.adj_xv_bv i₀ 0 hi₀_ne.symm) (hy_adj a ha) hadj.symm
    · have hnd : [x, N.xv i₀, y, a, N.xv k].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(N.xv_ne_x i₀).symm, (N.bv_ne_x i₀ 0 hi₀_ne.symm).symm, (ha_ne_x a ha).symm,
            (N.xv_ne_x k).symm⟩,
          ⟨(N.bv_ne_xv i₀ 0 hi₀_ne.symm i₀).symm, (ha_ne_xv a ha i₀).symm,
            fun h ↦ hk (N.xv_inj h.symm)⟩,
          ⟨(hy_adj a ha).ne, (N.bv_ne_xv i₀ 0 hi₀_ne.symm k)⟩, ha_ne_xv a ha k⟩
      exact no_c5_of_egirth_ge_six hg (N.adj_x_xv i₀) (N.adj_xv_bv i₀ 0 hi₀_ne.symm)
        (hy_adj a ha) hadj.symm (N.adj_x_xv k).symm hnd
  have ha_not_adj_A : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂ := fun a₁ h₁ a₂ h₂ hadj ↦
    no_triangle_of_egirth_ge_four (le_trans (by decide) hg)
      (hy_adj a₁ h₁) hadj (hy_adj a₂ h₂).symm
  have ha_not_adj_bv_same : ∀ a ∈ A, ∀ (j : Fin d) (hij : j ≠ i₀), j ≠ 0 →
      ¬ G.Adj (N.bv i₀ j hij) a := fun a ha j hij hj0 hadj ↦
    no_c4_of_egirth_ge_five (le_trans (by decide) hg)
      (N.adj_xv_bv i₀ 0 hi₀_ne.symm) (hy_adj a ha) hadj.symm (N.adj_xv_bv i₀ j hij).symm
      (ha_ne_xv a ha i₀).symm (fun h ↦ hj0 (N.bv_inj h).2.symm)
  have ha_match_bv_right : ∀ a ∈ A, ∀ {j k₁ k₂ : Fin d} (h₁ : k₁ ≠ j) (h₂ : k₂ ≠ j),
      G.Adj a (N.bv j k₁ h₁) → G.Adj a (N.bv j k₂ h₂) → k₁ = k₂ :=
    fun a ha j k₁ k₂ h₁ h₂ hadj₁ hadj₂ ↦ by
      by_contra hne
      exact no_c4_of_egirth_ge_five (le_trans (by decide) hg)
        hadj₁ (N.adj_xv_bv j k₁ h₁).symm (N.adj_xv_bv j k₂ h₂) hadj₂.symm
        (ha_ne_xv a ha j) (fun h ↦ hne (N.bv_inj h).2)
  have ha_match_bv_left : ∀ {j k : Fin d} (hk : k ≠ j) (hj : j ≠ i₀) {a₁ a₂ : V},
      a₁ ∈ A → a₂ ∈ A → G.Adj a₁ (N.bv j k hk) → G.Adj a₂ (N.bv j k hk) → a₁ = a₂ :=
    fun {j k} hk hj {a₁ a₂} ha₁ ha₂ hadj₁ hadj₂ ↦ by
      by_contra hne
      exact no_c4_of_egirth_ge_five (le_trans (by decide) hg)
        (hy_adj a₁ ha₁) hadj₁ hadj₂.symm (hy_adj a₂ ha₂).symm
        (fun h ↦ hj (N.bv_inj h).1.symm) hne
  let KB (j : Fin d) := {c : Fin (d + 1) // c ≠ Fin.last d ∧ c ≠ j.castSucc}
  have hKB_card (j : Fin d) : Fintype.card (KB j) = d - 1 := by
    simpa [KB] using card_subtype_ne_two (Fin.castSucc_lt_last j).ne'
  have hK_card (j : Fin d) : Fintype.card {k : Fin d // k ≠ j} = d - 1 := by
    simp [Fintype.card_subtype_compl, Fintype.card_fin]
  have hbj_ex : ∀ (j : Fin d), j ≠ i₀ →
      ∃ f : {k : Fin d // k ≠ j} ≃ KB j,
        ∀ (k : {k : Fin d // k ≠ j}) (a : ↥A), G.Adj a.1 (N.bv j k.1 k.2) →
          (colA a).1 ≠ (f k).1 := fun j hj ↦ by
    let forb : {k : Fin d // k ≠ j} → Option (KB j) := fun k ↦
      if h : ∃ a : ↥A, G.Adj a.1 (N.bv j k.1 k.2) ∧
          (colA a).1 ≠ Fin.last d ∧ (colA a).1 ≠ j.castSucc then
        some ⟨(colA h.choose).1, h.choose_spec.2.1, h.choose_spec.2.2⟩
      else none
    have hinj : ∀ k₁ k₂ c, forb k₁ = some c → forb k₂ = some c → k₁ = k₂ := fun k₁ k₂ c h₁ h₂ ↦ by
      dsimp [forb] at h₁ h₂
      split_ifs at h₁ with hex₁
      split_ifs at h₂ with hex₂
      rw [Option.some.injEq] at h₁ h₂
      have hval : (colA hex₁.choose).1 = (colA hex₂.choose).1 :=
        congrArg (Subtype.val : KB j → Fin (d + 1)) (h₁.trans h₂.symm)
      have ha_eq : hex₁.choose = hex₂.choose := colA.injective (Subtype.ext hval)
      exact Subtype.ext (ha_match_bv_right hex₁.choose.1 hex₁.choose.2 k₁.2 k₂.2
        hex₁.choose_spec.1 (ha_eq ▸ hex₂.choose_spec.1))
    obtain ⟨f, hf⟩ := exists_equiv_avoiding_partialInj
      ((hK_card j).trans (hKB_card j).symm) (by rw [hK_card]; omega) forb hinj
    refine ⟨f, fun k a hadj heq ↦ ?_⟩
    have hmem : (colA a).1 ≠ Fin.last d ∧ (colA a).1 ≠ j.castSucc := heq ▸ (f k).2
    have hex : ∃ a' : ↥A, G.Adj a'.1 (N.bv j k.1 k.2) ∧
        (colA a').1 ≠ Fin.last d ∧ (colA a').1 ≠ j.castSucc := ⟨a, hadj, hmem.1, hmem.2⟩
    have ha_eq : hex.choose = a := Subtype.ext
      (ha_match_bv_left k.2 hj hex.choose.2 a.2 hex.choose_spec.1 hadj)
    exact hf k (by simp only [forb, hex, ↓reduceDIte, ha_eq]; exact congrArg some (Subtype.ext heq))
  choose bj hbj using hbj_ex
  let toV : VPart6 d V A → V
    | .ptX => x | .ptXv i => N.xv i | .ptBv i j hij => N.bv i j hij | .ptA a => a.1
  have htoV_inj : Function.Injective toV := by
    rintro p q heq; cases p <;> cases q <;> simp only [toV] at heq
    · rfl
    · exact absurd heq.symm (N.xv_ne_x _)
    · exact absurd heq.symm (N.bv_ne_x _ _ _)
    · exact absurd heq.symm (ha_ne_x _ (Subtype.coe_prop _))
    · exact absurd heq (N.xv_ne_x _)
    · exact congrArg VPart6.ptXv (N.xv_inj heq)
    · exact absurd heq.symm (N.bv_ne_xv _ _ _ _)
    · exact absurd heq.symm (ha_ne_xv _ (Subtype.coe_prop _) _)
    · exact absurd heq (N.bv_ne_x _ _ _)
    · exact absurd heq (N.bv_ne_xv _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := N.bv_inj heq; rfl
    · exact absurd heq.symm (ha_ne_bv _ (Subtype.coe_prop _) _)
    · exact absurd heq (ha_ne_x _ (Subtype.coe_prop _))
    · exact absurd heq (ha_ne_xv _ (Subtype.coe_prop _) _)
    · exact absurd heq (ha_ne_bv _ (Subtype.coe_prop _) _)
    · exact congrArg VPart6.ptA (Subtype.ext heq)
  let pCol : VPart6 d V A → Fin (d + 1)
    | .ptX => Fin.last d
    | .ptXv i => i.castSucc
    | .ptBv i j hij => if hi : i = i₀ then j.castSucc else (bj i hi ⟨j, hij⟩).1
    | .ptA a => (colA a).1
  have hpCol_bv_ne (i j : Fin d) (hij : j ≠ i) :
      pCol (.ptBv i j hij) ≠ Fin.last d ∧ pCol (.ptBv i j hij) ≠ i.castSucc := by
    dsimp [pCol]; split_ifs with hi
    · subst hi; exact ⟨(Fin.castSucc_lt_last j).ne, fun h ↦ hij (Fin.castSucc_injective d h)⟩
    · exact (bj i hi ⟨j, hij⟩).2
  have hadj_bv_A (i j : Fin d) (hij : j ≠ i) (a : ↥A) (hadj : G.Adj (N.bv i j hij) a.1) :
      pCol (.ptBv i j hij) ≠ (colA a).1 := by
    by_cases hi : i = i₀
    · subst hi; by_cases hj : j = 0
      · subst hj; change pCol (.ptBv i₀ 0 hi₀_ne.symm) ≠ (colA a).1
        simpa [pCol] using (colA a).2.1.symm
      · exact (ha_not_adj_bv_same a.1 a.2 j hij hj hadj).elim
    · dsimp [pCol]; split_ifs; exact (hbj i hi ⟨j, hij⟩ a hadj.symm).symm
  have hprop : ∀ p q : VPart6 d V A, G.Adj (toV p) (toV q) → pCol p ≠ pCol q := fun p q hadj ↦ by
    cases p <;> cases q <;> dsimp [toV] at hadj
    · exact (G.irrefl hadj).elim
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (N.not_adj_x_bv _ _ _ hadj).elim
    · exact (ha_not_adj_x _ (Subtype.coe_prop _) hadj).elim
    · exact (Fin.castSucc_lt_last _).ne
    · exact (N.not_adj_xv _ _ hadj).elim
    · rename_i k i j hij
      by_cases hki : k = i
      · subst hki; exact (hpCol_bv_ne k j hij).2.symm
      · exact (N.not_adj_xv_bv hij hki hadj).elim
    · exact (ha_not_adj_xv _ (Subtype.coe_prop _) _ hadj).elim
    · exact (N.not_adj_x_bv _ _ _ hadj.symm).elim
    · rename_i i j hij k
      by_cases hki : k = i
      · subst hki; exact (hpCol_bv_ne k j hij).2
      · exact (N.not_adj_xv_bv hij hki hadj.symm).elim
    · exact (N.not_adj_bv _ _ hadj).elim
    · exact hadj_bv_A _ _ _ _ hadj
    · exact (ha_not_adj_x _ (Subtype.coe_prop _) hadj.symm).elim
    · exact (ha_not_adj_xv _ (Subtype.coe_prop _) _ hadj.symm).elim
    · exact (hadj_bv_A _ _ _ _ hadj.symm).symm
    · exact (ha_not_adj_A _ (Subtype.coe_prop _) _ (Subtype.coe_prop _) hadj).elim
  obtain ⟨c, hagree, hcdv⟩ := exists_coloring_extend_of_inj_part toV htoV_inj pCol hprop
    (fun v _ ↦ by rw [hncard])
  have hcdv_X : IsCDV G c x := hcdv .ptX fun a ↦
    Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨.ptXv i, N.adj_x_xv i, rfl⟩) a
  have hcdv_xv (i : Fin d) : IsCDV G c (N.xv i) := hcdv (.ptXv i) fun a ↦ by
    refine Fin.lastCases (Or.inr ⟨.ptX, (N.adj_x_xv i).symm, rfl⟩) (fun j ↦ ?_) a
    by_cases hji : j = i
    · subst hji; exact Or.inl rfl
    · by_cases hi : i = i₀
      · subst hi
        exact Or.inr ⟨.ptBv i₀ j hji, N.adj_xv_bv i₀ j hji, by simp [pCol]⟩
      · have hjmem : j.castSucc ≠ Fin.last d ∧ j.castSucc ≠ i.castSucc :=
          ⟨(Fin.castSucc_lt_last j).ne, fun h ↦ hji (Fin.castSucc_injective d h)⟩
        obtain ⟨k, hk⟩ := (bj i hi).surjective ⟨j.castSucc, hjmem⟩
        refine Or.inr ⟨.ptBv i k.1 k.2, N.adj_xv_bv i k.1 k.2, ?_⟩
        dsimp [pCol]; split_ifs; exact congrArg Subtype.val hk
  have hcdv_y : IsCDV G c y := hcdv (.ptBv i₀ 0 hi₀_ne.symm) fun a ↦ by
    by_cases ha0 : a = (0 : Fin d).castSucc
    · exact Or.inl (by simpa [pCol] using ha0)
    · by_cases hai₀ : a = i₀.castSucc
      · exact Or.inr ⟨.ptXv i₀, (N.adj_xv_bv i₀ 0 hi₀_ne.symm).symm, hai₀.symm⟩
      · obtain ⟨k, hk⟩ := colA.surjective ⟨a, ha0, hai₀⟩
        exact Or.inr ⟨.ptA k, hy_adj k.1 k.2, congrArg Subtype.val hk⟩
  refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun a ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · have hd0 : d ≠ 0 := by omega
    rw [oneAddFinSeq_apply, Fin.val_last]; simp only [hd0, ↓reduceIte, cdvCount_def]
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hagree .ptX, hcdv_X⟩)
  · by_cases hi0 : i = 0
    · subst hi0
      rw [oneAddFinSeq_apply, Fin.val_castSucc, Fin.val_zero]
      simp only [↓reduceIte, cdvCount_def]
      have hne : N.xv 0 ≠ y := (N.bv_ne_xv i₀ 0 hi₀_ne.symm 0).symm
      have hsub : ({N.xv 0, y} : Set V) ⊆ {v : V | c v = (0 : Fin d).castSucc ∧ IsCDV G c v} := by
        rintro v (rfl | rfl)
        · exact ⟨hagree (.ptXv 0), hcdv_xv 0⟩
        · exact ⟨by simpa [pCol] using hagree (.ptBv i₀ 0 hi₀_ne.symm), hcdv_y⟩
      exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub)
    · rw [oneAddFinSeq_apply, Fin.val_castSucc]
      simp only [Fin.val_eq_zero_iff, hi0, ↓reduceIte, cdvCount_def]
      exact Nat.succ_le_of_lt
        ((Set.ncard_pos (Set.toFinite _)).mpr ⟨N.xv i, hagree (.ptXv i), hcdv_xv i⟩)

/-- Theorem `t:girth6`: every finite nonempty `d`-regular graph (`d ≥ 2`) with `(6 : ℕ∞) ≤ G.egirth`
realizes `(2, 1^d)`. -/
theorem realizes_oneAddFinSeq_of_isRegularOfDegree_of_egirth_ge_six {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : (6 : ℕ∞) ≤ G.egirth) :
    RealizesFinSeq G (oneAddFinSeq (d + 1)) := by
  rcases eq_or_lt_of_le hd with rfl | hgt
  · exact realizes_oneAddFinSeq_three_of_isRegularOfDegree_two hreg hg
  · exact realizes_oneAddFinSeq_of_ge_three_of_egirth_ge_six hgt hreg hg

/-- Theorem `t:girth6` stated directly with `6 ≤ G.girth`. -/
theorem realizes_oneAddFinSeq_of_isRegularOfDegree_of_girth_ge_six {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : 6 ≤ G.girth) :
    RealizesFinSeq G (oneAddFinSeq (d + 1)) :=
  realizes_oneAddFinSeq_of_isRegularOfDegree_of_egirth_ge_six hd hreg
    ((le_girth_iff_le_egirth_of_isRegularOfDegree_ge_two hd hreg 6).mp hg)

/-- Consequence of `t:girth6` for the infinite sequence `(2, 1^∞)`. -/
theorem realizesInfSeq_two_one_of_isRegularOfDegree_of_egirth_ge_six {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : (6 : ℕ∞) ≤ G.egirth) :
    RealizesInfSeq G (consSeq 2 (constSeq 1)) :=
  realizesInfSeq_iff.mpr ⟨d + 1, Nat.succ_pos d, by
    rw [prefixSeq_cons_two_one]
    exact realizes_oneAddFinSeq_of_isRegularOfDegree_of_egirth_ge_six hd hreg hg⟩

/-- Kouider's theorem (`[Koui-04]`): every finite nonempty `d`-regular graph with
`(6 : ℕ∞) ≤ G.egirth` realizes `(1^{d+1})`. -/
theorem kouider_realizes_constFinSeq_one {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hg : (6 : ℕ∞) ≤ G.egirth) : RealizesFinSeq G (constFinSeq 1 (d + 1)) := by
  have hncard := ncard_neighborSet_eq_of_regular hreg
  classical
  cases nonempty_fintype V
  rcases le_or_gt 2 d with hd2 | hd2
  · have hmono : constFinSeq 1 (d + 1) ≤ oneAddFinSeq (d + 1) := by
      intro i; rw [constFinSeq_apply, oneAddFinSeq_apply]; split_ifs <;> simp
    exact (realizes_oneAddFinSeq_of_isRegularOfDegree_of_egirth_ge_six hd2 hreg hg).mono hmono
  · rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      let c : G.Coloring (Fin 1) := Coloring.mk (fun _ ↦ 0) fun {u v} hadj ↦ by
        have h0 : (G.neighborSet u).ncard = 0 := hncard u
        have hpos : 0 < (G.neighborSet u).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hadj⟩
        omega
      refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun i ↦ ?_⟩
      fin_cases i
      rw [constFinSeq_apply, cdvCount_def]
      refine Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, rfl, ?_⟩)
      rw [isCDV_iff]; intro a _; fin_cases a; exact Or.inl rfl
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      have h1 : (G.neighborSet v₀).ncard = 1 := hncard v₀
      obtain ⟨v₁, hv₁⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet v₀))).mp (by omega)
      let S : Finset V := {v₀, v₁}
      let col₀ : S → Fin 2 := fun v ↦ if v.1 = v₀ then 0 else 1
      have hcol₀ : ∀ u v : S, G.Adj u.1 v.1 → col₀ u ≠ col₀ v := fun u v hadj ↦ by
        dsimp [col₀]
        have huv : u.1 ≠ v.1 := hadj.ne
        rcases Finset.mem_insert.mp u.2 with hu | hu <;>
          rcases Finset.mem_insert.mp v.2 with hv | hv
        · exact (huv (hu.trans hv.symm)).elim
        · rw [Finset.mem_singleton] at hv; simp [hu, hv, hv₁.ne']
        · rw [Finset.mem_singleton] at hu; simp [hu, hv, hv₁.ne']
        · rw [Finset.mem_singleton] at hu hv; exact (huv (hu.trans hv.symm)).elim
      obtain ⟨c, hc⟩ := exists_coloring_extend_of_degree_le G 1 S col₀ hcol₀
        (fun v _ ↦ by rw [hncard])
      have hv₀S : v₀ ∈ S := Finset.mem_insert_self v₀ {v₁}
      have hv₁S : v₁ ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      have hc₀ : c v₀ = 0 := by simpa [col₀] using hc ⟨v₀, hv₀S⟩
      have hc₁ : c v₁ = 1 := by simpa [col₀, hv₁.ne'] using hc ⟨v₁, hv₁S⟩
      have hcdv₀ : IsCDV G c v₀ := by
        rw [isCDV_iff]; intro a _; fin_cases a
        · exact Or.inl hc₀.symm
        · exact Or.inr ⟨v₁, hv₁, hc₁⟩
      have hcdv₁ : IsCDV G c v₁ := by
        rw [isCDV_iff]; intro a _; fin_cases a
        · exact Or.inr ⟨v₀, hv₁.symm, hc₀⟩
        · exact Or.inl hc₁.symm
      refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun i ↦ ?_⟩
      fin_cases i <;> rw [constFinSeq_apply, cdvCount_def]
      · exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hc₀, hcdv₀⟩)
      · exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v₁, hc₁, hcdv₁⟩)

/-- Kouider's theorem (`[Koui-04]`): every finite nonempty `d`-regular graph with
`(6 : ℕ∞) ≤ G.egirth` has b-chromatic number `d + 1`. -/
theorem kouider_bChromaticNumber {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hg : (6 : ℕ∞) ≤ G.egirth) : bChromaticNumber G = d + 1 := by
  have hncard := ncard_neighborSet_eq_of_regular hreg
  classical
  cases nonempty_fintype V
  have hmax : G.maxDegree ≤ d := SimpleGraph.maxDegree_le_of_forall_degree_le G d fun v ↦ by
    rw [← SimpleGraph.ncard_neighborSet, hncard v]
  have hle : bChromaticNumber G ≤ d + 1 :=
    (bChromaticNumber_le_maxDegree_add_one G).trans (Nat.succ_le_succ hmax)
  obtain ⟨c, hsurj, hb⟩ :=
    realizesFinSeq_constFinSeq_one_iff.mp (kouider_realizes_constFinSeq_one hreg hg)
  exact le_antisymm hle (le_bChromaticNumber (Nat.succ_pos d) c hsurj hb)

/-- Kouider's theorem (`[Koui-04]`) stated directly with `6 ≤ G.girth`. -/
theorem kouider_bChromaticNumber_of_girth {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hg : 6 ≤ G.girth) : bChromaticNumber G = d + 1 :=
  kouider_bChromaticNumber hreg ((Nat.cast_le.mpr hg).trans SimpleGraph.natCast_girth_le_egirth)

/-- If a finite `d`-regular graph realizes the `(d+1)`-term prefix of a positive sequence `s`,
then `φ_s(G) = d + 1`. -/
theorem seqBChromaticNumber_eq_add_one_of_realizesFinSeq {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {s : ℕ → ℕ} (hs : ∀ i, 1 ≤ s i) (hreal : RealizesFinSeq G (prefixSeq s (d + 1))) :
    seqBChromaticNumber G s = d + 1 := by
  have hncard := ncard_neighborSet_eq_of_regular hreg
  classical
  cases nonempty_fintype V
  have hmax : G.maxDegree ≤ d := SimpleGraph.maxDegree_le_of_forall_degree_le G d fun v ↦ by
    rw [← SimpleGraph.ncard_neighborSet, hncard v]
  have hle : seqBChromaticNumber G s ≤ d + 1 :=
    (seqBChromaticNumber_le_bChromaticNumber hs).trans
      ((bChromaticNumber_le_maxDegree_add_one G).trans (Nat.succ_le_succ hmax))
  exact le_antisymm hle
    (le_seqBChromaticNumber hs (mem_seqSpectrum_iff.mpr ⟨Nat.succ_pos d, hreal⟩))

end Girth6AndKouider

end Papers.arxiv_2609_08484
