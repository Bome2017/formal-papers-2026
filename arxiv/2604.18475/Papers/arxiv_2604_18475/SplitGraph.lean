module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan, Shubh Narayan Singh, Surbhi
   Kumari, Shidra Jamil, "On the Independence Number of the Prime-Coprime Graph of a Finite
   Group", arXiv:2604.18475, https://arxiv.org/abs/2604.18475. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.OrderOfElement.PrimeCoprimeGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import PaperLib.Combinatorics.ErdosHajnal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

/-!
# Split Graph Characterization for Prime-Coprime Graphs (`arXiv:2604.18475`, Section 3)

Formalization of the split-graph characterization of `Group.primeCoprimeGraph G` for finite
nontrivial groups `G`, complete-splitness, and the independence number under the split hypothesis,
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_18475.indepNum_join`,
  `Papers.arxiv_2604_18475.IsNonemptySplitPartition`,
  `Papers.arxiv_2604_18475.IsNonemptySplit`,
  `Papers.arxiv_2604_18475.IsCompleteSplitPartition`,
  `Papers.arxiv_2604_18475.IsCompleteSplit`,
  `Papers.arxiv_2604_18475.isNonemptySplit_primeCoprimeGraph_iff_isSplit`
- `Papers.arxiv_2604_18475.primeCoprimeGraph_isSplit_iff`,
  `Papers.arxiv_2604_18475.primeCoprimeGraph_simpleIsSplit_iff`,
  `Papers.arxiv_2604_18475.primeCoprimeGraph_isCompleteSplit_of_isSplit`,
  `Papers.arxiv_2604_18475.primeCoprimeGraph_isCompleteSplit_of_simpleIsSplit`,
  `Papers.arxiv_2604_18475.indepNum_primeCoprimeGraph_of_isSplit`

## Source correspondence

`p2-rr-sns-arxiv-version.tex` (Section 2 line 112 and Section 3
lines 160–231): line 112 (`IsNonemptySplitPartition`, `IsNonemptySplit`, `IsCompleteSplitPartition`,
`IsCompleteSplit`), `\label{th_complete-split-grph-class}` (`primeCoprimeGraph_isSplit_iff`,
`primeCoprimeGraph_simpleIsSplit_iff`), `\label{cor_split-implies-complete-split}`
(`primeCoprimeGraph_isCompleteSplit_of_isSplit`,
`primeCoprimeGraph_isCompleteSplit_of_simpleIsSplit`), and `\label{cor_ind-no-of-split-graph}`
(`indepNum_primeCoprimeGraph_of_isSplit`).

## Formalization Notes

In the proof of `\label{th_complete-split-grph-class}` (lines 170–171), the paper claims that
`{u, v, x, y}` (`|u| = |v| = p_i p_j`, `|x| = |y| = p_j p_ℓ` when `ω(|g|) ≥ 3`, and
`|u| = |v| = p^a`, `|x| = |y| = p q` when `ω(|g|) = 2`) induces `2K_2`. In fact, `(u, v)` and
`(x, y)` are non-adjacent while all four cross-pairs have prime order gcd and are adjacent, so
`{u, v, x, y}` induces `C_4` rather than `2K_2`; splitness still forbids `C_4`. The paper proof
also inspects only one `g ∈ G \ P(G)` and omits showing all elements of `G \ P(G)` share the
same prime `p` or pair `{p, q}`; this formalization supplies that check via `C_4`-freeness on
`{g₁, g₁⁻¹, g₂, g₂⁻¹}`.
-/

@[expose] public section

namespace Papers.arxiv_2604_18475

open PaperLib

/-! ### Independence Number of Complete Joins and Nonempty / Complete Split Graphs -/

section JoinAndSplitDefs

variable {V W : Type*}

/-- The independence number of the complete join of two finite simple graphs equals the maximum of
their independence numbers. -/
theorem indepNum_join [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).indepNum = max G.indepNum H.indepNum := by
  rw [← SimpleGraph.cliqueNum_compl, SimpleGraph.compl_join_eq_sum_compl,
    SimpleGraph.cliqueNum_sum, SimpleGraph.cliqueNum_compl, SimpleGraph.cliqueNum_compl]

/-- A pair `(K, I)` is a **nonempty split partition** of `G` if `K` and `I` are nonempty and
form a split partition of `G`. -/
def IsNonemptySplitPartition (G : SimpleGraph V) (K I : Set V) : Prop :=
  K.Nonempty ∧ I.Nonempty ∧ G.IsSplitPartition K I

/-- Definitional expansion of `IsNonemptySplitPartition`. -/
lemma isNonemptySplitPartition_def (G : SimpleGraph V) (K I : Set V) :
    IsNonemptySplitPartition G K I = (K.Nonempty ∧ I.Nonempty ∧ G.IsSplitPartition K I) := rfl

/-- Logical characterization of `IsNonemptySplitPartition`. -/
@[grind =] theorem isNonemptySplitPartition_iff {G : SimpleGraph V} {K I : Set V} :
    IsNonemptySplitPartition G K I ↔ K.Nonempty ∧ I.Nonempty ∧ G.IsSplitPartition K I := Iff.rfl

/-- A simple graph `G` is a **nonempty split graph** if it admits a nonempty split partition. -/
def IsNonemptySplit (G : SimpleGraph V) : Prop := ∃ K I : Set V, IsNonemptySplitPartition G K I

/-- Definitional expansion of `IsNonemptySplit`. -/
lemma isNonemptySplit_def (G : SimpleGraph V) :
    IsNonemptySplit G = ∃ K I : Set V, IsNonemptySplitPartition G K I := rfl

/-- Logical characterization of `IsNonemptySplit`. -/
@[grind =] theorem isNonemptySplit_iff {G : SimpleGraph V} :
    IsNonemptySplit G ↔ ∃ K I : Set V, IsNonemptySplitPartition G K I := Iff.rfl

/-- A pair `(K, I)` is a **complete split partition** of `G` if it is a nonempty split partition
and every vertex of `K` is adjacent to every vertex of `I`. -/
def IsCompleteSplitPartition (G : SimpleGraph V) (K I : Set V) : Prop :=
  IsNonemptySplitPartition G K I ∧ ∀ k ∈ K, ∀ i ∈ I, G.Adj k i

/-- Definitional expansion of `IsCompleteSplitPartition`. -/
lemma isCompleteSplitPartition_def (G : SimpleGraph V) (K I : Set V) :
    IsCompleteSplitPartition G K I =
      (IsNonemptySplitPartition G K I ∧ ∀ k ∈ K, ∀ i ∈ I, G.Adj k i) := rfl

/-- Logical characterization of `IsCompleteSplitPartition`. -/
@[grind =] theorem isCompleteSplitPartition_iff {G : SimpleGraph V} {K I : Set V} :
    IsCompleteSplitPartition G K I ↔
      IsNonemptySplitPartition G K I ∧ ∀ k ∈ K, ∀ i ∈ I, G.Adj k i := Iff.rfl

/-- A simple graph `G` is a **complete split graph** if it admits a complete split partition. -/
def IsCompleteSplit (G : SimpleGraph V) : Prop := ∃ K I : Set V, IsCompleteSplitPartition G K I

/-- Definitional expansion of `IsCompleteSplit`. -/
lemma isCompleteSplit_def (G : SimpleGraph V) :
    IsCompleteSplit G = ∃ K I : Set V, IsCompleteSplitPartition G K I := rfl

/-- Logical characterization of `IsCompleteSplit`. -/
@[grind =] theorem isCompleteSplit_iff {G : SimpleGraph V} :
    IsCompleteSplit G ↔ ∃ K I : Set V, IsCompleteSplitPartition G K I := Iff.rfl

/-- Every nonempty split graph is split in the sense of `SimpleGraph.IsSplit`. -/
theorem IsNonemptySplit.isSplit {G : SimpleGraph V} (h : IsNonemptySplit G) : G.IsSplit :=
  let ⟨K, I, hKI⟩ := h; ⟨K, I, hKI.2.2⟩

/-- Every complete split graph is a nonempty split graph. -/
theorem IsCompleteSplit.isNonemptySplit {G : SimpleGraph V} (h : IsCompleteSplit G) :
    IsNonemptySplit G :=
  let ⟨K, I, hKI⟩ := h; ⟨K, I, hKI.1⟩

/-- Every complete split graph is split in the sense of `SimpleGraph.IsSplit`. -/
theorem IsCompleteSplit.isSplit {G : SimpleGraph V} (h : IsCompleteSplit G) : G.IsSplit :=
  h.isNonemptySplit.isSplit

private noncomputable def completeSplitJoinIso {G : SimpleGraph V} {K I : Set V}
    (h : IsCompleteSplitPartition G K I) :
    (⊤ : SimpleGraph K).join (⊥ : SimpleGraph I) ≃g G := by
  classical
  have hs := h.1.2.2
  let e₀ : K ⊕ I ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦
        if hv : v ∈ K then .inl ⟨v, hv⟩ else .inr ⟨v, (hs.mem_or_mem v).resolve_left hv⟩
      left_inv := by
        rintro (⟨k, hk⟩ | ⟨i, hi⟩) <;> simp [*, hs.disjoint.notMem_of_mem_right]
      right_inv := fun v ↦ by by_cases hv : v ∈ K <;> simp [hv] }
  refine ⟨e₀, fun {a b} ↦ ?_⟩
  rcases a with ⟨k₁, hk₁⟩ | ⟨i₁, hi₁⟩ <;> rcases b with ⟨k₂, hk₂⟩ | ⟨i₂, hi₂⟩
  · exact ⟨fun hadj ↦ Subtype.coe_ne_coe.mp (G.ne_of_adj hadj),
      fun hne ↦ hs.isClique hk₁ hk₂ (Subtype.coe_ne_coe.mpr hne)⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ h.2 k₁ hk₁ i₂ hi₂⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ (h.2 k₂ hk₂ i₁ hi₁).symm⟩
  · exact ⟨fun hadj ↦ hs.isIndepSet hi₁ hi₂ (G.ne_of_adj hadj) hadj, False.elim⟩

/-- The independence number of a finite graph with complete split partition `(K, I)` is
`Nat.card I`. -/
theorem IsCompleteSplitPartition.indepNum_eq [Finite V] {G : SimpleGraph V} {K I : Set V}
    (h : IsCompleteSplitPartition G K I) : G.indepNum = Nat.card I := by
  have hK_ne : Nonempty K := h.1.1.to_subtype
  have hI_ne : Nonempty I := h.1.2.1.to_subtype
  rw [SimpleGraph.indepNum_congr (completeSplitJoinIso h).symm, indepNum_join,
    ← SimpleGraph.cliqueNum_compl, compl_top, SimpleGraph.cliqueNum_bot,
    ← SimpleGraph.cliqueNum_compl, compl_bot, SimpleGraph.cliqueNum_top, max_eq_right Nat.card_pos]

/-- For any nontrivial group `G`, `Group.primeCoprimeGraph G` is a nonempty split graph if and only
if it is a split graph in the sense of `SimpleGraph.IsSplit`. -/
theorem isNonemptySplit_primeCoprimeGraph_iff_isSplit {G : Type*} [Group G] [Nontrivial G] :
    IsNonemptySplit (Group.primeCoprimeGraph G) ↔ (Group.primeCoprimeGraph G).IsSplit := by
  refine ⟨IsNonemptySplit.isSplit, fun ⟨K, I, hKI⟩ ↦ ?_⟩
  have hK : K.Nonempty := by
    by_contra hK_empty
    rw [Set.not_nonempty_iff_eq_empty] at hK_empty
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    have hI : I = Set.univ := by rw [hKI.eq_compl_right, hK_empty, Set.compl_empty]
    exact hKI.isIndepSet (hI ▸ Set.mem_univ 1) (hI ▸ Set.mem_univ x) hx.symm
      (Group.primeCoprimeGraph_adj_one_left.mpr hx)
  rcases I.eq_empty_or_nonempty with hI_empty | hI_ne
  · obtain ⟨x, hx⟩ := exists_ne (1 : G)
    refine ⟨({(1 : G)} : Set G)ᶜ, {(1 : G)}, ⟨x, hx⟩, ⟨1, Set.mem_singleton 1⟩, ?_⟩
    rw [SimpleGraph.isSplitPartition_compl_left_iff]
    have hKu : K = Set.univ := by rw [hKI.eq_compl_left, hI_empty, Set.compl_empty]
    exact ⟨(hKu ▸ hKI.isClique).subset (Set.subset_univ _), Set.pairwise_singleton _ _⟩
  · exact ⟨K, I, hK, hI_ne, hKI⟩

end JoinAndSplitDefs

/-! ### Split Graph Characterization of `Group.primeCoprimeGraph` -/

section SplitCharacterization

private def cycleGraphFourEmbedding {V : Type*} {H : SimpleGraph V} {u v x y : V}
    (hne_uv : u ≠ v) (hne_xy : x ≠ y) (hnuv : ¬ H.Adj u v) (hnxy : ¬ H.Adj x y)
    (hux : H.Adj u x) (huy : H.Adj u y) (hvx : H.Adj v x) (hvy : H.Adj v y) :
    SimpleGraph.cycleGraph 4 ↪g H := by
  let f : Fin 4 → V := fun | 0 => u | 1 => x | 2 => v | 3 => y
  have hne_ux := hux.ne; have hne_uy := huy.ne; have hne_vx := hvx.ne; have hne_vy := hvy.ne
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
      first | exact hne rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
  have hrel (i j : Fin 4) : H.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 4).Adj i j := by
    have h10 := hux.symm; have h21 := hvx.symm; have h32 := hvy.symm; have h03 := huy.symm
    have hnvu : ¬ H.Adj v u := fun h ↦ hnuv h.symm
    have hnyx : ¬ H.Adj y x := fun h ↦ hnxy h.symm
    fin_cases i <;> fin_cases j <;> dsimp [f] <;>
      first
      | exact ⟨fun h ↦ (H.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ ‹_›⟩
      | exact ⟨fun h ↦ absurd h ‹_›, fun h ↦ absurd h (by decide)⟩
  exact ⟨⟨f, hf_inj⟩, fun {i j} ↦ hrel i j⟩

private lemma not_mem_primeIdentitySet_iff {G : Type*} [Group G] [Finite G] {g : G} :
    g ∉ Group.primeIdentitySet G ↔ 1 < orderOf g ∧ ¬ Nat.Prime (orderOf g) := by
  have hpos : 0 < orderOf g := orderOf_pos g
  rw [Group.mem_primeIdentitySet_iff, not_or]; exact and_congr_left' (by omega)

private lemma ne_inv_of_composite {G : Type*} [Group G] {u : G}
    (hu : 1 < orderOf u ∧ ¬ Nat.Prime (orderOf u)) : u ≠ u⁻¹ := fun hinv ↦ by
  have hsq : u ^ 2 = 1 := by rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel u
  have hle : orderOf u ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq)
  exact hu.2 ((by omega : orderOf u = 2) ▸ Nat.prime_two)

private lemma not_adj_self_inv_of_composite {G : Type*} [Group G] {u : G}
    (hu : 1 < orderOf u ∧ ¬ Nat.Prime (orderOf u)) :
    ¬ (Group.primeCoprimeGraph G).Adj u u⁻¹ := fun hadj ↦ by
  rw [Group.primeCoprimeGraph_adj, orderOf_inv, Nat.gcd_self] at hadj
  exact hadj.2.elim hu.1.ne' hu.2

private lemma not_gcd_one_or_prime_of_isSplit {G : Type*} [Group G]
    (hsplit : (Group.primeCoprimeGraph G).IsSplit) {u x : G}
    (hu : 1 < orderOf u ∧ ¬ Nat.Prime (orderOf u))
    (hx : 1 < orderOf x ∧ ¬ Nat.Prime (orderOf x)) :
    ¬ (Nat.gcd (orderOf u) (orderOf x) = 1 ∨ Nat.Prime (Nat.gcd (orderOf u) (orderOf x))) := by
  intro hgcd
  have hadj : ∀ a b : G, orderOf a = orderOf u → orderOf b = orderOf x →
      (Group.primeCoprimeGraph G).Adj a b := fun a b ha hb ↦
    Group.primeCoprimeGraph_adj.mpr ⟨fun hab ↦ by
      rw [ha.symm.trans (hab ▸ hb), Nat.gcd_self] at hgcd
      exact hgcd.elim hx.1.ne' hx.2, by rwa [ha, hb]⟩
  exact hsplit.isEmpty_cycleGraph_four_embedding.false
    (cycleGraphFourEmbedding (ne_inv_of_composite hu) (ne_inv_of_composite hx)
      (not_adj_self_inv_of_composite hu) (not_adj_self_inv_of_composite hx)
      (hadj u x rfl rfl) (hadj u x⁻¹ rfl (orderOf_inv x))
      (hadj u⁻¹ x (orderOf_inv u) rfl) (hadj u⁻¹ x⁻¹ (orderOf_inv u) (orderOf_inv x)))

private lemma coprime_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime p q :=
  hp.coprime_iff_not_dvd.mpr fun h ↦ hne (hq.eq_one_or_self_of_dvd p h |>.resolve_left hp.ne_one)

private lemma not_mul_dvd_of_isSplit {G : Type*} [Group G] [Finite G]
    (hsplit : (Group.primeCoprimeGraph G).IsSplit) {g : G} {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hac : a ≠ c)
    (hab : a * b ∣ orderOf g) (hbc : b * c ∣ orderOf g) : False := by
  have hu := orderOf_pow_orderOf_div (orderOf_pos g).ne' hab
  have hx := orderOf_pow_orderOf_div (orderOf_pos g).ne' hbc
  have hgcd : Nat.gcd (orderOf (g ^ (orderOf g / (a * b))))
      (orderOf (g ^ (orderOf g / (b * c)))) = b := by
    rw [hu, hx, mul_comm a b, Nat.gcd_mul_left, coprime_of_prime_ne ha hc hac, mul_one]
  refine not_gcd_one_or_prime_of_isSplit hsplit ?_ ?_ (Or.inr (hgcd ▸ hb))
  · rw [hu]; exact ⟨one_lt_mul_of_lt_of_le ha.one_lt hb.one_lt.le,
      Nat.not_prime_mul ha.ne_one hb.ne_one⟩
  · rw [hx]; exact ⟨one_lt_mul_of_lt_of_le hb.one_lt hc.one_lt.le,
      Nat.not_prime_mul hb.ne_one hc.ne_one⟩

private lemma orderOf_eq_prime_pow_or_mul_of_isSplit {G : Type*} [Group G] [Finite G]
    (hsplit : (Group.primeCoprimeGraph G).IsSplit) {g : G}
    (hg : g ∉ Group.primeIdentitySet G) :
    (∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ orderOf g = p ^ k) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ orderOf g = p * q) := by
  obtain ⟨hlt, hnp⟩ := not_mem_primeIdentitySet_iff.mp hg
  have hne0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have hle2 : (orderOf g).primeFactors.card ≤ 2 := by
    by_contra hltc
    obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h13, h23⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (orderOf g).primeFactors.card)
    have hP₁ := Nat.prime_of_mem_primeFactors hp₁
    have hP₂ := Nat.prime_of_mem_primeFactors hp₂
    have hP₃ := Nat.prime_of_mem_primeFactors hp₃
    exact not_mul_dvd_of_isSplit hsplit hP₁ hP₂ hP₃ h13
      ((coprime_of_prime_ne hP₁ hP₂ h12).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp₁) (Nat.dvd_of_mem_primeFactors hp₂))
      ((coprime_of_prime_ne hP₂ hP₃ h23).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp₂) (Nat.dvd_of_mem_primeFactors hp₃))
  have hpos : 0 < (orderOf g).primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hlt)
  rcases (by omega : (orderOf g).primeFactors.card = 1 ∨ (orderOf g).primeFactors.card = 2) with
    hc1 | hc2
  · obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp hc1
    have hp := Nat.prime_of_mem_primeFactors (hpf ▸ Finset.mem_singleton_self p)
    let k := (orderOf g).factorization p
    have hk_eq : orderOf g = p ^ k := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne0, Finsupp.prod,
        Nat.support_factorization, hpf, Finset.prod_singleton]
    have hk_ge : 2 ≤ k := by
      by_contra hklt
      rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
      · rw [hk0, pow_zero] at hk_eq; omega
      · rw [hk1, pow_one] at hk_eq; exact hnp (hk_eq ▸ hp)
    exact Or.inl ⟨p, k, hp, hk_ge, hk_eq⟩
  · obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp hc2
    have hp_m : p ∈ (orderOf g).primeFactors := hpf ▸ Finset.mem_insert_self p {q}
    have hq_m : q ∈ (orderOf g).primeFactors :=
      hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hp := Nat.prime_of_mem_primeFactors hp_m
    have hq := Nat.prime_of_mem_primeFactors hq_m
    have hfac : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → a ∣ orderOf g → b ∣ orderOf g →
        (orderOf g).factorization a = 1 := fun a b ha hb hab ha_d hb_d ↦ by
      have h1 := ha.factorization_pos_of_dvd hne0 ha_d
      have h2 : ¬ 2 ≤ (orderOf g).factorization a := by
        rw [← ha.pow_dvd_iff_le_factorization hne0]
        exact fun ha2 ↦ not_mul_dvd_of_isSplit hsplit ha ha hb hab (sq a ▸ ha2)
          ((coprime_of_prime_ne ha hb hab).mul_dvd_of_dvd_of_dvd ha_d hb_d)
      omega
    have hmul_eq : orderOf g = p * q := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne0, Finsupp.prod,
        Nat.support_factorization, hpf, Finset.prod_pair hpq]
      have hp_d := Nat.dvd_of_mem_primeFactors hp_m
      have hq_d := Nat.dvd_of_mem_primeFactors hq_m
      rw [hfac p q hp hq hpq hp_d hq_d, hfac q p hq hp hpq.symm hq_d hp_d, pow_one, pow_one]
    exact Or.inr ⟨p, q, hp, hq, hpq, hmul_eq⟩

private lemma gcd_prime_pow_mul_one_or_prime {p k r s : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hs : s.Prime) (hrs : r ≠ s) :
    Nat.gcd (p ^ k) (r * s) = 1 ∨ Nat.Prime (Nat.gcd (p ^ k) (r * s)) := by
  have aux : ∀ a : ℕ, a.Prime → p ≠ a →
      Nat.gcd (p ^ k) (p * a) = 1 ∨ Nat.Prime (Nat.gcd (p ^ k) (p * a)) := fun a ha hne ↦ by
    have hdvd : Nat.gcd (p ^ k) (p * a) ∣ p :=
      (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
        ((coprime_of_prime_ne hp ha hne).pow_left k)).dvd_of_dvd_mul_right
        (Nat.gcd_dvd_right _ _)
    exact (hp.eq_one_or_self_of_dvd _ hdvd).imp id fun h ↦ by rw [h]; exact hp
  by_cases hpr : p = r
  · subst hpr; exact aux s hs hrs
  · by_cases hps : p = s
    · subst hps; rw [mul_comm r p]; exact aux r hr hrs.symm
    · exact Or.inl (((coprime_of_prime_ne hp hr hpr).pow_left k).mul_right
        ((coprime_of_prime_ne hp hs hps).pow_left k)).gcd_eq_one

private lemma primeCoprimeGraph_cases_of_simpleIsSplit {G : Type*} [Group G] [Finite G]
    (hsplit : (Group.primeCoprimeGraph G).IsSplit) :
    (Set.univ \ Group.primeIdentitySet G = ∅) ∨
      (∃ p : ℕ, p.Prime ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
        ∃ k : ℕ, 2 ≤ k ∧ orderOf g = p ^ k) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
        orderOf g = p * q) := by
  by_cases hempty : Set.univ \ Group.primeIdentitySet G = ∅
  · exact Or.inl hempty
  · obtain ⟨g₀, -, hg₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hg₀_comp := not_mem_primeIdentitySet_iff.mp hg₀
    rcases orderOf_eq_prime_pow_or_mul_of_isSplit hsplit hg₀ with
      ⟨p, k, hp, hk, hord₀⟩ | ⟨p, q, hp, hq, hpq, hord₀⟩
    · refine Or.inr (Or.inl ⟨p, hp, fun g hg ↦ ?_⟩)
      have hngcd := not_gcd_one_or_prime_of_isSplit hsplit hg₀_comp
        (not_mem_primeIdentitySet_iff.mp hg)
      rcases orderOf_eq_prime_pow_or_mul_of_isSplit hsplit hg with
        ⟨r, ℓ, hr, hℓ, hord⟩ | ⟨r, s, hr, hs, hrs, hord⟩
      · have hpr : p = r := by
          by_contra hne
          exact hngcd (Or.inl (by
            rw [hord₀, hord, ((coprime_of_prime_ne hp hr hne).pow k ℓ).gcd_eq_one]))
        subst hpr; exact ⟨ℓ, hℓ, hord⟩
      · exact False.elim (hngcd (by
          rw [hord₀, hord]; exact gcd_prime_pow_mul_one_or_prime hp hr hs hrs))
    · refine Or.inr (Or.inr ⟨p, q, hp, hq, hpq, fun g hg ↦ ?_⟩)
      have hngcd := not_gcd_one_or_prime_of_isSplit hsplit hg₀_comp
        (not_mem_primeIdentitySet_iff.mp hg)
      rw [hord₀] at hngcd
      set d := Nat.gcd (p * q) (orderOf g)
      have dvd_d : ∀ a b : ℕ, a.Prime → b.Prime → d ∣ a * b → a ∣ d := fun a b ha hb h_ab ↦ by
        by_contra hna
        have hd_dvd : d ∣ b := (ha.coprime_iff_not_dvd.mpr hna).symm.dvd_of_dvd_mul_left h_ab
        exact hngcd ((hb.eq_one_or_self_of_dvd d hd_dvd).imp id fun h ↦ by rw [h]; exact hb)
      have hpq_dvd : p * q ∣ orderOf g :=
        ((coprime_of_prime_ne hp hq hpq).mul_dvd_of_dvd_of_dvd
          (dvd_d p q hp hq (Nat.gcd_dvd_left _ _))
          (dvd_d q p hq hp (mul_comm p q ▸ Nat.gcd_dvd_left _ _))).trans (Nat.gcd_dvd_right _ _)
      rcases orderOf_eq_prime_pow_or_mul_of_isSplit hsplit hg with
        ⟨r, ℓ, hr, _, hord⟩ | ⟨r, s, hr, hs, _, hord⟩
      · rw [hord] at hpq_dvd
        have hd : ∀ {a : ℕ}, a.Prime → a ∣ r ^ ℓ → a = r := fun ha h ↦
          hr.eq_one_or_self_of_dvd _ (ha.dvd_of_dvd_pow h) |>.resolve_left ha.ne_one
        exact absurd ((hd hp (dvd_trans (dvd_mul_right p q) hpq_dvd)).trans
          (hd hq (dvd_trans (dvd_mul_left q p) hpq_dvd)).symm) hpq
      · rw [hord] at hpq_dvd ⊢
        have dvd_rs : ∀ {a : ℕ}, a.Prime → a ∣ r * s → a = r ∨ a = s := fun ha h_dvd ↦
          (ha.dvd_mul.mp h_dvd).imp
            (fun h ↦ hr.eq_one_or_self_of_dvd _ h |>.resolve_left ha.ne_one)
            (fun h ↦ hs.eq_one_or_self_of_dvd _ h |>.resolve_left ha.ne_one)
        rcases dvd_rs hp (dvd_trans (dvd_mul_right p q) hpq_dvd) with rfl | rfl <;>
          rcases dvd_rs hq (dvd_trans (dvd_mul_left q p) hpq_dvd) with hqr | hqs
        · exact absurd hqr.symm hpq
        · rw [hqs]
        · rw [hqr, mul_comm]
        · exact absurd hqs.symm hpq

private lemma isCompleteSplitPartition_primeIdentitySet {G : Type*} [Group G] [Finite G]
    (hne : (Set.univ \ Group.primeIdentitySet G).Nonempty)
    (hcases :
      (∃ p : ℕ, p.Prime ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
        ∃ k : ℕ, 2 ≤ k ∧ orderOf g = p ^ k) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
        orderOf g = p * q)) :
    IsCompleteSplitPartition (Group.primeCoprimeGraph G)
      (Group.primeIdentitySet G) (Group.primeIdentitySet G)ᶜ := by
  refine ⟨⟨⟨1, Group.one_mem_primeIdentitySet⟩, ⟨hne.some, hne.some_mem.2⟩, ?_⟩, ?_⟩
  · rw [SimpleGraph.isSplitPartition_compl_right_iff]
    refine ⟨Group.isClique_primeCoprimeGraph_primeIdentitySet, fun u hu v hv _ hadj ↦ ?_⟩
    rw [Group.primeCoprimeGraph_adj] at hadj
    rcases hcases with ⟨p, hp, hpow⟩ | ⟨p, q, hp, hq, _, hmul⟩
    · obtain ⟨k₁, hk₁, hu_ord⟩ := hpow u hu; obtain ⟨k₂, hk₂, hv_ord⟩ := hpow v hv
      have hp2_d : p ^ 2 ∣ Nat.gcd (orderOf u) (orderOf v) :=
        Nat.dvd_gcd (hu_ord ▸ pow_dvd_pow p hk₁) (hv_ord ▸ pow_dvd_pow p hk₂)
      have hp2_le : p ^ 2 ≤ Nat.gcd (orderOf u) (orderOf v) :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (orderOf_pos u)) hp2_d
      have h4_le : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
      rcases hadj.2 with h1 | hd_prime
      · omega
      · rcases hd_prime.eq_one_or_self_of_dvd p
            (dvd_trans (dvd_pow_self p (by decide)) hp2_d) with h | h
        · exact hp.ne_one h
        · have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
          omega
    · rw [hmul u hu, hmul v hv, Nat.gcd_self] at hadj
      rcases hadj.2 with h1 | hprime
      · have : 1 < p * q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le; omega
      · exact Nat.not_prime_mul hp.ne_one hq.ne_one hprime
  · exact fun k hk i hi ↦ Group.isUniversal_of_mem_primeIdentitySet hk (ne_of_mem_of_not_mem hk hi)

private lemma eq_top_of_sdiff_primeIdentitySet_empty {G : Type*} [Group G]
    (hempty : Set.univ \ Group.primeIdentitySet G = ∅) : Group.primeCoprimeGraph G = ⊤ := by
  rw [Group.primeCoprimeGraph_eq_top_iff]
  intro g; by_contra hg
  have hs : g ∈ Set.univ \ Group.primeIdentitySet G := ⟨Set.mem_univ g, hg⟩
  rw [hempty] at hs; exact hs

private lemma isCompleteSplit_primeCoprimeGraph_of_cases {G : Type*} [Group G] [Finite G]
    [Nontrivial G]
    (hcases :
      (Set.univ \ Group.primeIdentitySet G = ∅) ∨
        (∃ p : ℕ, p.Prime ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
          ∃ k : ℕ, 2 ≤ k ∧ orderOf g = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
          orderOf g = p * q)) :
    IsCompleteSplit (Group.primeCoprimeGraph G) := by
  by_cases hempty : Set.univ \ Group.primeIdentitySet G = ∅
  · obtain ⟨x, hx⟩ := exists_ne (1 : G)
    refine ⟨({(1 : G)} : Set G)ᶜ, {(1 : G)}, ⟨⟨x, hx⟩, ⟨1, Set.mem_singleton 1⟩, ?_⟩, ?_⟩
    · rw [SimpleGraph.isSplitPartition_compl_left_iff]
      exact ⟨eq_top_of_sdiff_primeIdentitySet_empty hempty ▸ SimpleGraph.IsClique.top _,
        Set.pairwise_singleton _ _⟩
    · intro k hk i hi; rw [Set.mem_singleton_iff] at hi; subst hi
      exact Group.primeCoprimeGraph_adj_one_right.mpr hk
  · exact ⟨Group.primeIdentitySet G, (Group.primeIdentitySet G)ᶜ,
      isCompleteSplitPartition_primeIdentitySet (Set.nonempty_iff_ne_empty.mpr hempty)
        (hcases.resolve_left hempty)⟩

/-- **Split graph characterization for prime-coprime graphs**: for any finite nontrivial group `G`,
`Group.primeCoprimeGraph G` is a nonempty split graph if and only if either `G \ P(G)` is empty,
every element of `G \ P(G)` has order `p ^ k` (`k ≥ 2`) for a fixed prime `p`, or every element of
`G \ P(G)` has order `p * q` for fixed distinct primes `p ≠ q`. -/
theorem primeCoprimeGraph_isSplit_iff {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    IsNonemptySplit (Group.primeCoprimeGraph G) ↔
      (Set.univ \ Group.primeIdentitySet G = ∅) ∨
        (∃ p : ℕ, p.Prime ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
          ∃ k : ℕ, 2 ≤ k ∧ orderOf g = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
          orderOf g = p * q) :=
  ⟨fun h ↦ primeCoprimeGraph_cases_of_simpleIsSplit h.isSplit,
    fun h ↦ (isCompleteSplit_primeCoprimeGraph_of_cases h).isNonemptySplit⟩

/-- Companion characterization for `SimpleGraph.IsSplit` on `Group.primeCoprimeGraph G` for any
finite nontrivial group `G`. -/
theorem primeCoprimeGraph_simpleIsSplit_iff {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    (Group.primeCoprimeGraph G).IsSplit ↔
      (Set.univ \ Group.primeIdentitySet G = ∅) ∨
        (∃ p : ℕ, p.Prime ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
          ∃ k : ℕ, 2 ≤ k ∧ orderOf g = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∀ g : G, g ∉ Group.primeIdentitySet G →
          orderOf g = p * q) :=
  isNonemptySplit_primeCoprimeGraph_iff_isSplit.symm.trans primeCoprimeGraph_isSplit_iff

/-- Every finite nontrivial group whose prime-coprime graph is a nonempty split graph actually has
a complete split prime-coprime graph. -/
theorem primeCoprimeGraph_isCompleteSplit_of_isSplit {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (h : IsNonemptySplit (Group.primeCoprimeGraph G)) :
    IsCompleteSplit (Group.primeCoprimeGraph G) :=
  isCompleteSplit_primeCoprimeGraph_of_cases (primeCoprimeGraph_isSplit_iff.mp h)

/-- Companion complete-split corollary from `SimpleGraph.IsSplit` on
`Group.primeCoprimeGraph G`. -/
theorem primeCoprimeGraph_isCompleteSplit_of_simpleIsSplit {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (h : (Group.primeCoprimeGraph G).IsSplit) :
    IsCompleteSplit (Group.primeCoprimeGraph G) :=
  primeCoprimeGraph_isCompleteSplit_of_isSplit
    (isNonemptySplit_primeCoprimeGraph_iff_isSplit.mpr h)

/-- **Independence number of split prime-coprime graphs**: for any finite nontrivial group `G`
whose prime-coprime graph is split, the independence number is `1` when `G \ P(G) = ∅`, and
`Nat.card G - Nat.card (Group.primeIdentitySet G)` otherwise. -/
theorem indepNum_primeCoprimeGraph_of_isSplit {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (h : (Group.primeCoprimeGraph G).IsSplit) :
    (Group.primeCoprimeGraph G).indepNum =
      @ite ℕ (Set.univ \ Group.primeIdentitySet G = ∅) (Classical.propDecidable _) 1
        (Nat.card G - Nat.card (Group.primeIdentitySet G)) := by
  split_ifs with hempty
  · rw [eq_top_of_sdiff_primeIdentitySet_empty hempty, ← SimpleGraph.cliqueNum_compl, compl_top,
      SimpleGraph.cliqueNum_bot]
  · have hpart := isCompleteSplitPartition_primeIdentitySet (Set.nonempty_iff_ne_empty.mpr hempty)
      ((primeCoprimeGraph_cases_of_simpleIsSplit h).resolve_left hempty)
    rw [hpart.indepNum_eq, Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_coe_set_eq]

end SplitCharacterization

/-! ### Non-Degenerate Witnesses across All Split Regimes -/

section Witnesses

private lemma orderOf_multiplicative_ofAdd_zmod {n : ℕ} [NeZero n] (k : ZMod n) :
    orderOf (Multiplicative.ofAdd k) = n / Nat.gcd n k.val := by
  change addOrderOf k = n / Nat.gcd n k.val
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  exact ZMod.addOrderOf_coe k.val (NeZero.ne n)

private lemma zmod_indepNum_eq {n : ℕ} [NeZero n] [Nontrivial (Multiplicative (ZMod n))]
    (hsplit : (Group.primeCoprimeGraph (Multiplicative (ZMod n))).IsSplit)
    (k₀ : ZMod n) (hk₀ : ¬ (n / Nat.gcd n k₀.val = 1 ∨ Nat.Prime (n / Nat.gcd n k₀.val))) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod n))).indepNum =
      n - (Finset.univ.filter fun k : ZMod n ↦
        n / Nat.gcd n k.val = 1 ∨ Nat.Prime (n / Nat.gcd n k.val)).card := by
  rw [indepNum_primeCoprimeGraph_of_isSplit hsplit]
  have hne : Set.univ \ Group.primeIdentitySet (Multiplicative (ZMod n)) ≠ ∅ := fun h0 ↦ by
    have hmem : Multiplicative.ofAdd k₀ ∈
        Set.univ \ Group.primeIdentitySet (Multiplicative (ZMod n)) := by
      refine ⟨Set.mem_univ _, fun hmem ↦ hk₀ ?_⟩
      rwa [Group.mem_primeIdentitySet_iff, orderOf_multiplicative_ofAdd_zmod] at hmem
    rw [h0] at hmem; exact hmem
  split_ifs with h0
  · exact absurd h0 hne
  · let S := Finset.univ.filter fun k : ZMod n ↦
      n / Nat.gcd n k.val = 1 ∨ Nat.Prime (n / Nat.gcd n k.val)
    have hcard : Nat.card (Group.primeIdentitySet (Multiplicative (ZMod n))) = S.card := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      refine Nat.card_congr
        ⟨fun ⟨g, hg⟩ ↦ ⟨Multiplicative.toAdd g, ?_⟩,
         fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, ?_⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      · simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hord : orderOf g = n / Nat.gcd n (Multiplicative.toAdd g).val :=
          orderOf_multiplicative_ofAdd_zmod (Multiplicative.toAdd g)
        rwa [Group.mem_primeIdentitySet_iff, hord] at hg
      · simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rwa [Group.mem_primeIdentitySet_iff, orderOf_multiplicative_ofAdd_zmod]
    rw [hcard,
      Nat.card_congr ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Nat.card_zmod]

/-- Witness for the complete-graph split regime: `Group.primeCoprimeGraph (Multiplicative (ZMod 3))`
is complete split with independence number `1`. -/
theorem isCompleteSplit_primeCoprimeGraph_zmod_three :
    IsCompleteSplit (Group.primeCoprimeGraph (Multiplicative (ZMod 3))) ∧
      (Group.primeCoprimeGraph (Multiplicative (ZMod 3))).indepNum = 1 := by
  have hsplit : (Group.primeCoprimeGraph (Multiplicative (ZMod 3))).IsSplit := by
    rw [Group.primeCoprimeGraph_zmod_three_eq_top]; exact SimpleGraph.isSplit_top
  refine ⟨primeCoprimeGraph_isCompleteSplit_of_simpleIsSplit hsplit, ?_⟩
  rw [Group.primeCoprimeGraph_zmod_three_eq_top, ← SimpleGraph.cliqueNum_compl, compl_top,
    SimpleGraph.cliqueNum_bot]

/-- Witness for the prime-power split regime with multiple exponents (`4 = 2^2` and `8 = 2^3`):
`Group.primeCoprimeGraph (Multiplicative (ZMod 8))` is split and complete split. -/
theorem isNonemptySplit_primeCoprimeGraph_zmod_eight :
    IsNonemptySplit (Group.primeCoprimeGraph (Multiplicative (ZMod 8))) ∧
      IsCompleteSplit (Group.primeCoprimeGraph (Multiplicative (ZMod 8))) := by
  let hnt : Nontrivial (Multiplicative (ZMod 8)) := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
  have hsplit : IsNonemptySplit (Group.primeCoprimeGraph (Multiplicative (ZMod 8))) := by
    rw [primeCoprimeGraph_isSplit_iff]
    refine Or.inr (Or.inl ⟨2, Nat.prime_two, fun g hg ↦ ?_⟩)
    rcases Multiplicative.ofAdd.surjective g with ⟨k, rfl⟩
    rw [Group.mem_primeIdentitySet_iff, orderOf_multiplicative_ofAdd_zmod] at hg
    rw [orderOf_multiplicative_ofAdd_zmod]
    have h8 : ∀ x : ZMod 8, ¬ (8 / Nat.gcd 8 x.val = 1 ∨ Nat.Prime (8 / Nat.gcd 8 x.val)) →
        8 / Nat.gcd 8 x.val = 2 ^ 2 ∨ 8 / Nat.gcd 8 x.val = 2 ^ 3 := by decide
    rcases h8 k hg with h | h
    · exact ⟨2, le_rfl, h⟩
    · exact ⟨3, by decide, h⟩
  exact ⟨hsplit, primeCoprimeGraph_isCompleteSplit_of_isSplit hsplit⟩

/-- The independence number of `Group.primeCoprimeGraph (Multiplicative (ZMod 8))` is `6`. -/
theorem indepNum_primeCoprimeGraph_zmod_eight :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 8))).indepNum = 6 := by
  let hnt : Nontrivial (Multiplicative (ZMod 8)) := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
  rw [zmod_indepNum_eq isNonemptySplit_primeCoprimeGraph_zmod_eight.1.isSplit (1 : ZMod 8)
    (by decide)]
  decide

/-- Witness for the distinct-primes semiprime split regime (`6 = 2 * 3`):
`Group.primeCoprimeGraph (Multiplicative (ZMod 6))` is split and complete split. -/
theorem isNonemptySplit_primeCoprimeGraph_zmod_six :
    IsNonemptySplit (Group.primeCoprimeGraph (Multiplicative (ZMod 6))) ∧
      IsCompleteSplit (Group.primeCoprimeGraph (Multiplicative (ZMod 6))) := by
  let hnt : Nontrivial (Multiplicative (ZMod 6)) := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
  have hsplit : IsNonemptySplit (Group.primeCoprimeGraph (Multiplicative (ZMod 6))) := by
    rw [primeCoprimeGraph_isSplit_iff]
    refine Or.inr (Or.inr ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, fun g hg ↦ ?_⟩)
    rcases Multiplicative.ofAdd.surjective g with ⟨k, rfl⟩
    rw [Group.mem_primeIdentitySet_iff, orderOf_multiplicative_ofAdd_zmod] at hg
    rw [orderOf_multiplicative_ofAdd_zmod]
    exact (by decide : ∀ x : ZMod 6,
      ¬ (6 / Nat.gcd 6 x.val = 1 ∨ Nat.Prime (6 / Nat.gcd 6 x.val)) →
      6 / Nat.gcd 6 x.val = 2 * 3) k hg
  exact ⟨hsplit, primeCoprimeGraph_isCompleteSplit_of_isSplit hsplit⟩

/-- The independence number of `Group.primeCoprimeGraph (Multiplicative (ZMod 6))` is `2`. -/
theorem indepNum_primeCoprimeGraph_zmod_six :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 6))).indepNum = 2 := by
  let hnt : Nontrivial (Multiplicative (ZMod 6)) := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
  rw [zmod_indepNum_eq isNonemptySplit_primeCoprimeGraph_zmod_six.1.isSplit (1 : ZMod 6)
    (by decide)]
  decide

/-- Non-split witness: `Group.primeCoprimeGraph (Multiplicative (ZMod 12))` is not a split graph
(since elements of order `4` and `6` yield an induced `4`-cycle). -/
theorem not_isSplit_primeCoprimeGraph_zmod_twelve :
    ¬ (Group.primeCoprimeGraph (Multiplicative (ZMod 12))).IsSplit ∧
      ¬ IsNonemptySplit (Group.primeCoprimeGraph (Multiplicative (ZMod 12))) := by
  have hnot : ¬ (Group.primeCoprimeGraph (Multiplicative (ZMod 12))).IsSplit := fun hs ↦
    not_gcd_one_or_prime_of_isSplit hs
      (u := Multiplicative.ofAdd (3 : ZMod 12)) (x := Multiplicative.ofAdd (2 : ZMod 12))
      (by rw [orderOf_multiplicative_ofAdd_zmod]; decide)
      (by rw [orderOf_multiplicative_ofAdd_zmod]; decide)
      (by rw [orderOf_multiplicative_ofAdd_zmod, orderOf_multiplicative_ofAdd_zmod]
          exact Or.inr (by decide))
  exact ⟨hnot, fun h ↦ hnot h.isSplit⟩

end Witnesses

end Papers.arxiv_2604_18475
