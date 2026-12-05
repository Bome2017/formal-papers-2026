module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Tang, Wenqian Zhang, "Spectral
   radius and maximum matching covered graphs with bounded matching number", arXiv:2606.06157
   (v1), https://arxiv.org/abs/2606.06157v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaximumMatchingCovered
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2606_06157.Defs
public import Papers.arxiv_2606_06157.MainLemma

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Spectral-Radius Theorems for Maximum Matching Covered Graphs (`arXiv:2606.06157`)

This module formalizes Section 4 of Tang–Zhang (`arXiv:2606.06157`, `paper.tex:437-490`) together
with Theorem `\label{1}` (`paper.tex:137-145`) and joint non-vacuity witnesses under standard Lean
axioms:

## Main declarations

- `lemma_gallai_edmonds`: Gallai–Edmonds decomposition consequences (`paper.tex:446-453`).
- `lemma_C_eq_empty`: Niu–Lian–Wang characterization for connected graphs without a perfect
  matching (`paper.tex:457-459`).
- `not_exists_isPerfectMatching_of_matchingNumber_le`, `not_isMaximumMatchingCovered_G0Graph`,
  `not_isMaximumMatchingCovered_H0Graph`: absence of perfect matchings and non-coveredness of the
  extremal graphs `G0Graph n k` and `H0Graph n k` (`paper.tex:465-467`).
- `inFamilyG_of_not_isMaximumMatchingCovered`: Gallai–Edmonds reduction placing non-covered
  connected graphs with bounded matching number inside `\mathcal{G}_{n,k}` (`paper.tex:469-490`).
- `theorem_main_case1`, `theorem_main_case2`, `theorem_main`: main spectral-radius criteria for
  maximum-matching-covered graphs with matching number at most `(n - k) / 2`
  (`paper.tex:149-153`).
- `theorem_1`: specialization to graphs without perfect matchings at `k = 2` (even `n`) and
  `k = 1` (odd `n`) (`paper.tex:137-145`).
- `matchingNumber_HbGraph_one`, `isMaximumMatchingCovered_HbGraph_one`, and concrete
  non-vacuity witnesses `theorem_main_case1_pos_witness`, `theorem_main_case1_exc_witness`,
  `theorem_main_case2_pos_witness`, `theorem_main_case2_exc_witness`,
  `theorem_1_even_pos_witness`, `theorem_1_even_exc_witness`, `theorem_1_odd_pos_witness`,
  `theorem_1_odd_exc_witness`.
-/

public section

namespace Papers.arxiv_2606_06157

open SimpleGraph Matrix

/-! ### 1. Gallai–Edmonds Setup and Non-Coveredness of `G₀` and `H₀` -/

section Setup

/-- Gallai–Edmonds structure consequences for finite simple graphs (`paper.tex:446-453`):
factor-criticality of the components of `D(G)`, existence of a perfect matching on `C(G)`,
positive surplus of `A(G)`, and tightness of every maximum matching. -/
theorem lemma_gallai_edmonds {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∀ K ∈ G.gallaiEdmondsComps Finset.univ, (G.induce (K : Set V)).IsFactorCritical) ∧
    (∃ M : (G.induce (G.gallaiEdmondsC : Set V)).Subgraph, M.IsPerfectMatching) ∧
    (∀ S : Finset V, S ⊆ G.gallaiEdmondsA Finset.univ → S.Nonempty →
      S.card < (@Finset.filter (Finset V) (fun K ↦ ∃ a ∈ S, ∃ d ∈ K, G.Adj a d)
        (Classical.decPred _) (G.gallaiEdmondsComps Finset.univ)).card) ∧
    (∀ m : V → Option V, G.IsMatchOn Finset.univ m →
      matchedOn Finset.univ m = G.maxMatchedOn Finset.univ →
      (∀ c ∈ G.gallaiEdmondsC, ∃ c' ∈ G.gallaiEdmondsC, m c = some c') ∧
      (∀ a ∈ G.gallaiEdmondsA Finset.univ, ∃ d ∈ G.gallaiEdmondsD Finset.univ, m a = some d) ∧
      ∀ K ∈ G.gallaiEdmondsComps Finset.univ,
        (∃! x, x ∈ K ∧ (m x = none ∨ ∃ a ∈ G.gallaiEdmondsA Finset.univ, m x = some a)) ∧
        ∀ x ∈ K, (m x = none ∨ ∃ a ∈ G.gallaiEdmondsA Finset.univ, m x = some a) →
          ∀ y ∈ K, y ≠ x → ∃ z ∈ K, m y = some z) :=
  ⟨fun _ hK ↦ G.isFactorCritical_induce_of_mem_gallaiEdmondsComps hK,
   G.exists_isPerfectMatching_induce_gallaiEdmondsC,
   fun _ hS hne ↦ G.gallaiEdmondsA_positive_surplus hS hne,
   fun _ hm hmax ↦ G.gallai_edmonds_maxMatch_structure hm hmax⟩

/-- A connected finite simple graph without a perfect matching is maximum-matching-covered if
and only if `C(G) = ∅` and `A(G)` is an independent set (`paper.tex:457-459`). -/
theorem lemma_C_eq_empty {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hnoPM : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    G.IsMaximumMatchingCovered ↔
      G.gallaiEdmondsC = ∅ ∧ G.IsIndepSet (G.gallaiEdmondsA Finset.univ : Set V) :=
  hG.isMaximumMatchingCovered_iff_gallaiEdmondsC_empty_and_isIndepSet_A hnoPM

private lemma two_mul_ncard_coe_edgeSet_eq_card_verts {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.coe.edgeSet.ncard = Nat.card M.verts := by
  classical
  have _ : Fintype M.verts := Fintype.ofFinite _
  have hcard : M.coe.edgeSet.ncard = M.coe.edgeFinset.card := by
    rw [← Set.ncard_coe_finset M.coe.edgeFinset, SimpleGraph.coe_edgeFinset]
  rw [hcard, Nat.card_eq_fintype_card, ← M.coe.sum_degrees_eq_twice_card_edges]
  trans ∑ _v : M.verts, 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    obtain ⟨w, hw, huniq⟩ := hM v.2
    convert (@SimpleGraph.degree_eq_one_iff_existsUnique_adj _ M.coe v
      (Subgraph.coeFiniteAt v)).mpr
      ⟨⟨w, M.edge_vert hw.symm⟩, hw, fun y hy ↦ Subtype.ext (huniq y.1 hy)⟩
  · simp

/-- Any nonempty finite graph of order `n` (`1 ≤ n`) whose matching number is at most
`(n - k) / 2` with `1 ≤ k` admits no perfect matching (`paper.tex:467`). -/
theorem not_exists_isPerfectMatching_of_matchingNumber_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hcard : Fintype.card V = n)
    (hmatch : G.matchingNumber ≤ (n - k) / 2) :
    ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  have hle := hM.1.ncard_coe_edgeSet_le_matchingNumber
  have htwice := two_mul_ncard_coe_edgeSet_eq_card_verts hM.1
  have hcardV : Nat.card M.verts = n := by
    rw [hM.2.verts_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ,
      Nat.card_eq_fintype_card, hcard]
  rw [hcardV] at htwice
  omega

/-- For `1 ≤ k`, `k + 4 ≤ n`, and `n ≡ k [MOD 2]`, `G0Graph n k` is not maximum-matching-covered
(`paper.tex:465`). -/
theorem not_isMaximumMatchingCovered_G0Graph {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hpar : n ≡ k [MOD 2]) : ¬ (G0Graph n k).IsMaximumMatchingCovered := by
  classical
  have hdiv : 2 ∣ n - k := by rw [Nat.ModEq] at hpar; omega
  rcases hdiv with ⟨q, hq⟩
  have hq_eq : (n - k) / 2 = q := by omega
  have hq2 : 2 ≤ q := by omega
  let V0 := Fin ((n - k) / 2) ⊕ Fin ((n + k) / 2)
  let u₀ : V0 := .inl ⟨0, by omega⟩
  let u₁ : V0 := .inl ⟨1, by omega⟩
  have hadj : (G0Graph n k).Adj u₀ u₁ := by simp [u₀, u₁, Fin.ext_iff]
  intro hcov
  obtain ⟨m, hm, hmax, hm0⟩ :=
    (isMaximumMatchingCovered_iff_forall_adj_exists_isMatchOn _).mp hcov hadj
  have hm1 : m u₁ = some u₀ := hm.2 _ _ hm0
  let S_inl := Finset.univ.filter fun x : Fin ((n - k) / 2) ↦ (m (.inl x)).isSome
  let S_inr := Finset.univ.filter fun y : Fin ((n + k) / 2) ↦ (m (.inr y)).isSome
  have hsplit : matchedOn Finset.univ m = S_inl.card + S_inr.card := by
    rw [matchedOn_def]
    let e : {z : V0 // z ∈ Finset.univ.filter (fun z ↦ (m z).isSome)} ≃
        {x : Fin ((n - k) / 2) // x ∈ S_inl} ⊕ {y : Fin ((n + k) / 2) // y ∈ S_inr} :=
      { toFun := fun ⟨z, hz⟩ ↦ match z with
          | .inl x => .inl ⟨x, by simpa [S_inl] using hz⟩
          | .inr y => .inr ⟨y, by simpa [S_inr] using hz⟩
        invFun := Sum.elim
          (fun ⟨x, hx⟩ ↦ ⟨.inl x, by simpa [S_inl] using hx⟩)
          (fun ⟨y, hy⟩ ↦ ⟨.inr y, by simpa [S_inr] using hy⟩)
        left_inv := fun ⟨z, _⟩ ↦ by cases z <;> rfl
        right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_sum] at hc
    exact hc
  have hSinl_le : S_inl.card ≤ q := by
    have hle := S_inl.card_le_univ
    simpa [Fintype.card_fin, hq_eq] using hle
  let pair01 : Finset (Fin ((n - k) / 2)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hpair_card : pair01.card = 2 :=
    Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)
  have hEx_inr : ∀ y : {y // y ∈ S_inr},
      ∃ x : {x : Fin ((n - k) / 2) // x ∉ pair01}, m (.inr y.1) = some (.inl x.1) := by
    rintro ⟨y, hy⟩
    have hsome : (m (.inr y)).isSome := (Finset.mem_filter.mp hy).2
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    rcases w with x | z
    · refine ⟨⟨x, fun hx ↦ ?_⟩, hw⟩
      simp only [pair01, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have := (hm.2 (.inr y) u₀ hw).symm.trans hm0; dsimp only [u₁] at this; cases this
      · have := (hm.2 (.inr y) u₁ hw).symm.trans hm1; dsimp only [u₀] at this; cases this
    · exact absurd (hm.1 (.inr y) (.inr z) hw).2.2 (G0Graph_adj_inr y z)
  let φ : {y // y ∈ S_inr} → {x : Fin ((n - k) / 2) // x ∉ pair01} :=
    fun y ↦ (hEx_inr y).choose
  have hφ_inj : Function.Injective φ := fun y₁ y₂ heq ↦ by
    have h1 := (hEx_inr y₁).choose_spec
    have h2 := (hEx_inr y₂).choose_spec
    have hinl : (φ y₁).1 = (φ y₂).1 := congrArg Subtype.val heq
    have h1' : m (.inl (φ y₁).1) = some (.inr y₁.1) := hm.2 (.inr y₁.1) (.inl (φ y₁).1) h1
    have h2' : m (.inl (φ y₂).1) = some (.inr y₂.1) := hm.2 (.inr y₂.1) (.inl (φ y₂).1) h2
    rw [hinl, h2'] at h1'
    exact Subtype.ext (Sum.inr.inj (Option.some.inj h1').symm)
  have hSinr_le : S_inr.card ≤ q - 2 := by
    have hle := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin,
      hpair_card, hq_eq] at hle
    exact hle
  have hmax_eq : (G0Graph n k).maxMatchedOn Finset.univ = 2 * q := by
    rw [← two_mul_matchingNumber_eq_maxMatchedOn, matchingNumber_G0Graph hk (by omega) ⟨q, hq⟩,
      hq_eq]
  omega

/-- For `1 ≤ k`, `k + 4 ≤ n`, and `n ≡ k [MOD 2]`, `H0Graph n k` is not maximum-matching-covered
(`paper.tex:465`). -/
theorem not_isMaximumMatchingCovered_H0Graph {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hpar : n ≡ k [MOD 2]) : ¬ (H0Graph n k).IsMaximumMatchingCovered := by
  classical
  have hdiv : 2 ∣ n - k := by rw [Nat.ModEq] at hpar; omega
  rcases hdiv with ⟨q, hq⟩
  have hq_eq : (n - k) / 2 = q := by omega
  have hq2 : 2 ≤ q := by omega
  let aLen := n - k - 2 * 2 + 1
  let bLen := k + 2 - 1
  let V := Fin 2 ⊕ (Fin aLen ⊕ Σ _ : Fin bLen, Fin 1)
  let u₀ : V := .inl 0
  let u₁ : V := .inl 1
  have hadj : (H0Graph n k).Adj u₀ u₁ := by
    rw [H0Graph_def, HbGraph_adj_inl]
    decide
  intro hcov
  obtain ⟨m, hm, hmax, hm0⟩ :=
    (isMaximumMatchingCovered_iff_forall_adj_exists_isMatchOn _).mp hcov hadj
  have hm1 : m u₁ = some u₀ := hm.2 _ _ hm0
  let S_inl := Finset.univ.filter fun x : Fin 2 ↦ (m (.inl x)).isSome
  let S_mid := Finset.univ.filter fun x : Fin aLen ↦ (m (.inr (.inl x))).isSome
  let S_bot := Finset.univ.filter fun p : Σ _ : Fin bLen, Fin 1 ↦ (m (.inr (.inr p))).isSome
  have hsplit : matchedOn Finset.univ m = S_inl.card + (S_mid.card + S_bot.card) := by
    rw [matchedOn_def]
    let e : {z : V // z ∈ Finset.univ.filter (fun z ↦ (m z).isSome)} ≃
        {x : Fin 2 // x ∈ S_inl} ⊕
          ({x : Fin aLen // x ∈ S_mid} ⊕ {p : Σ _ : Fin bLen, Fin 1 // p ∈ S_bot}) :=
      { toFun := fun ⟨z, hz⟩ ↦ match z with
          | .inl x => .inl ⟨x, by simpa [S_inl] using hz⟩
          | .inr (.inl x) => .inr (.inl ⟨x, by simpa [S_mid] using hz⟩)
          | .inr (.inr p) => .inr (.inr ⟨p, by simpa [S_bot] using hz⟩)
        invFun := Sum.elim
          (fun ⟨x, hx⟩ ↦ ⟨.inl x, by simpa [S_inl] using hx⟩)
          (Sum.elim
            (fun ⟨x, hx⟩ ↦ ⟨.inr (.inl x), by simpa [S_mid] using hx⟩)
            (fun ⟨p, hp⟩ ↦ ⟨.inr (.inr p), by simpa [S_bot] using hp⟩))
        left_inv := fun ⟨z, _⟩ ↦ by rcases z with _ | (_ | _) <;> rfl
        right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | (⟨_, _⟩ | ⟨_, _⟩) <;> rfl }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_sum] at hc
    exact hc
  have hSinl_le : S_inl.card ≤ 2 := by simpa using S_inl.card_le_univ
  have hSbot_zero : S_bot.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hp).2
    have hadj_pw := (hm.1 (.inr (.inr p)) w hw).2.2
    rcases w with i | (y | q')
    · fin_cases i
      · have := (hm.2 (.inr (.inr p)) u₀ hw).symm.trans hm0; dsimp only [u₁] at this; cases this
      · have := (hm.2 (.inr (.inr p)) u₁ hw).symm.trans hm1; dsimp only [u₀] at this; cases this
    · exact not_HbGraph_adj_inr_inr_inr_inl p y (by rw [H0Graph_def] at hadj_pw; exact hadj_pw)
    · exact HbGraph_adj_inr_inr_inr_inr (by rw [H0Graph_def] at hadj_pw; exact hadj_pw)
  have hmid_closed : ∀ x : Fin aLen, ∀ w, m (.inr (.inl x)) = some w →
      ∃ y : Fin aLen, w = .inr (.inl y) := by
    intro x w hw
    have hadj_xw := (hm.1 (.inr (.inl x)) w hw).2.2
    rcases w with i | (y | p)
    · fin_cases i
      · have := (hm.2 (.inr (.inl x)) u₀ hw).symm.trans hm0; dsimp only [u₁] at this; cases this
      · have := (hm.2 (.inr (.inl x)) u₁ hw).symm.trans hm1; dsimp only [u₀] at this; cases this
    · exact ⟨y, rfl⟩
    · exact False.elim (not_HbGraph_adj_inr_inl_inr_inr x p
        (by rw [H0Graph_def] at hadj_xw; exact hadj_xw))
  let mMid : Fin aLen → Option (Fin aLen) := fun x ↦
    match m (.inr (.inl x)) with
    | some (.inr (.inl y)) => some y
    | _ => none
  have hmMid_match : (⊤ : SimpleGraph (Fin aLen)).IsMatchOn Finset.univ mMid := by
    refine ⟨fun x y hxy ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, fun x y hxy ↦ ?_⟩
    · dsimp only [mMid] at hxy
      rcases hm_eq : m (.inr (.inl x)) with _ | (i | (z | p)) <;>
        (rw [hm_eq] at hxy; cases hxy)
      have hadj_xy := (hm.1 (.inr (.inl x)) (.inr (.inl y)) hm_eq).2.2
      rw [H0Graph_def, HbGraph_adj_inr_inl_inr_inl] at hadj_xy
      exact hadj_xy
    · dsimp only [mMid] at hxy ⊢
      rcases hm_eq : m (.inr (.inl x)) with _ | (i | (z | p)) <;>
        (rw [hm_eq] at hxy; cases hxy)
      rw [hm.2 (.inr (.inl x)) (.inr (.inl y)) hm_eq]
  have hmMid_eq : matchedOn Finset.univ mMid = S_mid.card := by
    rw [matchedOn_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_mid, mMid]
    rcases hmx : m (.inr (.inl x)) with _ | w
    · simp
    · obtain ⟨y, rfl⟩ := hmid_closed x w hmx
      simp
  have hSmid_even : Even S_mid.card := hmMid_eq ▸ even_matchedOn hmMid_match
  have hSmid_le : S_mid.card ≤ 2 * q - 4 := by
    have hle := S_mid.card_le_univ
    rw [Fintype.card_fin] at hle
    rcases hSmid_even with ⟨r, hr⟩
    omega
  have hmax_eq : (H0Graph n k).maxMatchedOn Finset.univ = 2 * q := by
    rw [← two_mul_matchingNumber_eq_maxMatchedOn, matchingNumber_H0Graph hk hn ⟨q, hq⟩, hq_eq]
  omega

end Setup

/-! ### 2. Reduction from Non-Covered Graphs to `\mathcal{G}_{n,k}` -/

section Reduction

private lemma exists_adj_A_C_of_walk {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hu : u ∉ G.gallaiEdmondsC) (hv : v ∈ G.gallaiEdmondsC) :
    ∃ b ∈ G.gallaiEdmondsA Finset.univ, ∃ c ∈ G.gallaiEdmondsC, G.Adj b c := by
  induction p with
  | nil => exact absurd hv hu
  | @cons u w v hadj q ih =>
    by_cases hw : w ∈ G.gallaiEdmondsC
    · have huA : u ∈ G.gallaiEdmondsA Finset.univ := by
        by_contra huNotA
        have huD : u ∈ G.gallaiEdmondsD Finset.univ := by
          by_contra huNotD
          exact hu (mem_gallaiEdmondsC.mpr ⟨huNotD, huNotA⟩)
        exact G.not_adj_gallaiEdmondsD_gallaiEdmondsC huD hw hadj
      exact ⟨u, huA, w, hw, hadj⟩
    · exact ih hw hv

private lemma mem_comp_of_reachable_in_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S K : Finset V} (hBS : G.gallaiEdmondsA Finset.univ ⊆ S)
    (hK : K ∈ G.gallaiEdmondsComps Finset.univ)
    {u v : ↥((S : Set V)ᶜ)} (hr : (G.induce ((S : Set V)ᶜ)).Reachable u v) (hu : u.1 ∈ K) :
    v.1 ∈ K := by
  classical
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    apply ih
    have hCclosed := (G.gallaiEdmondsComps_props Finset.univ).2.1
    have hKsub : K ⊆ G.gallaiEdmondsD Finset.univ :=
      ((G.gallaiEdmondsComps_props Finset.univ).1 K hK).2.1
    have haD : a.1 ∈ G.gallaiEdmondsD Finset.univ := hKsub hu
    have hbNotS : b.1 ∉ S := b.2
    have hbNotA : b.1 ∉ G.gallaiEdmondsA Finset.univ := fun hbA ↦ hbNotS (hBS hbA)
    have hbNotC : b.1 ∉ G.gallaiEdmondsC := fun hbC ↦
      G.not_adj_gallaiEdmondsD_gallaiEdmondsC haD hbC hab
    have hbD : b.1 ∈ G.gallaiEdmondsD Finset.univ := by
      by_contra hbNotD
      exact hbNotC (mem_gallaiEdmondsC.mpr ⟨hbNotD, hbNotA⟩)
    exact hCclosed K hK a.1 hu b.1 hbD hab

/-- Any connected finite graph of order `n` with matching number at most `(n - k) / 2` that is
not maximum-matching-covered belongs to `\mathcal{G}_{n,k}` (`paper.tex:469-490`). -/
theorem inFamilyG_of_not_isMaximumMatchingCovered {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n) (hpar : n ≡ k [MOD 2])
    (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hmatch : G.matchingNumber ≤ (n - k) / 2) (hnotcov : ¬ G.IsMaximumMatchingCovered) :
    InFamilyG G n k := by
  classical
  have hdiv : 2 ∣ n - k := by rw [Nat.ModEq] at hpar; omega
  rcases hdiv with ⟨q, hq⟩
  have hq_eq : (n - k) / 2 = q := by omega
  have hnoPM := not_exists_isPerfectMatching_of_matchingNumber_le hk (by omega) hcard hmatch
  have hnotBoth : ¬ (G.gallaiEdmondsC = ∅ ∧ G.IsIndepSet (G.gallaiEdmondsA Finset.univ : Set V)) :=
    fun h ↦ hnotcov ((lemma_C_eq_empty hconn hnoPM).mpr h)
  have hGE_id := two_mul_matchingNumber_add_card_gallaiEdmondsComps G
  rw [hcard] at hGE_id
  have hq_ge :
      (G.gallaiEdmondsA Finset.univ).card + k ≤ (G.gallaiEdmondsComps Finset.univ).card := by
    omega
  rw [inFamilyG_iff]
  refine ⟨hcard, hmatch, ?_⟩
  have hprops := G.gallaiEdmondsComps_props Finset.univ
  by_cases hCne : G.gallaiEdmondsC.Nonempty
  · obtain ⟨u, huC⟩ := hCne
    have hC_even : Even G.gallaiEdmondsC.card := even_card_gallaiEdmondsC G
    have hC2 : 2 ≤ G.gallaiEdmondsC.card := by
      rcases hC_even with ⟨r, hr⟩
      have hpos : 0 < G.gallaiEdmondsC.card := Finset.card_pos.mpr ⟨u, huC⟩
      omega
    have hComps_ne : (G.gallaiEdmondsComps Finset.univ).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨K₀, hK₀⟩ := hComps_ne
    obtain ⟨d₀, hd₀K₀⟩ := (hprops.1 K₀ hK₀).1
    have hd₀D : d₀ ∈ G.gallaiEdmondsD Finset.univ := (hprops.1 K₀ hK₀).2.1 hd₀K₀
    have hd₀NotC : d₀ ∉ G.gallaiEdmondsC :=
      Finset.disjoint_left.mp G.disjoint_gallaiEdmondsD_gallaiEdmondsC hd₀D
    obtain ⟨p⟩ := hconn.preconnected d₀ u
    obtain ⟨b₀, hb₀A, -, -, -⟩ := exists_adj_A_C_of_walk p hd₀NotC huC
    have hA_pos : 1 ≤ (G.gallaiEdmondsA Finset.univ).card := Finset.card_pos.mpr ⟨b₀, hb₀A⟩
    let S : Finset V := insert u (G.gallaiEdmondsA Finset.univ)
    have huNotA : u ∉ G.gallaiEdmondsA Finset.univ := (mem_gallaiEdmondsC.mp huC).2
    have hS_card : S.card = (G.gallaiEdmondsA Finset.univ).card + 1 :=
      Finset.card_insert_of_notMem huNotA
    have hBS : G.gallaiEdmondsA Finset.univ ⊆ S := Finset.subset_insert _ _
    have hSD : Disjoint S (G.gallaiEdmondsD Finset.univ) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨(mem_gallaiEdmondsC.mp huC).1,
        (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ).symm⟩
    have hc₀_ex : (G.gallaiEdmondsC.erase u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem huC]
      omega
    obtain ⟨c₀, hc₀_er⟩ := hc₀_ex
    have hc₀_ne : c₀ ≠ u := (Finset.mem_erase.mp hc₀_er).1
    have hc₀C : c₀ ∈ G.gallaiEdmondsC := (Finset.mem_erase.mp hc₀_er).2
    have hc₀NotS : c₀ ∈ ((S : Set V)ᶜ) := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert, not_or]
      exact ⟨hc₀_ne, (mem_gallaiEdmondsC.mp hc₀C).2⟩
    let H := G.induce ((S : Set V)ᶜ)
    have hK_mem : ∀ K : {K // K ∈ G.gallaiEdmondsComps Finset.univ},
        ∃ x : V, x ∈ K.1 ∧ x ∈ ((S : Set V)ᶜ) := fun ⟨K, hK⟩ ↦ by
      obtain ⟨x, hxK⟩ := (hprops.1 K hK).1
      have hxD : x ∈ G.gallaiEdmondsD Finset.univ := (hprops.1 K hK).2.1 hxK
      exact ⟨x, hxK, Finset.disjoint_left.mp hSD.symm hxD⟩
    let φ : Option {K // K ∈ G.gallaiEdmondsComps Finset.univ} → H.ConnectedComponent
      | none => H.connectedComponentMk ⟨c₀, hc₀NotS⟩
      | some K => H.connectedComponentMk ⟨(hK_mem K).choose, (hK_mem K).choose_spec.2⟩
    have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦ by
      rcases a₁ with _ | ⟨K₁, hK₁⟩ <;> rcases a₂ with _ | ⟨K₂, hK₂⟩
      · rfl
      · have hr := (SimpleGraph.ConnectedComponent.exact heq).symm
        have hc₀K₂ := mem_comp_of_reachable_in_compl hBS hK₂ hr (hK_mem ⟨K₂, hK₂⟩).choose_spec.1
        have hc₀D : c₀ ∈ G.gallaiEdmondsD Finset.univ := (hprops.1 K₂ hK₂).2.1 hc₀K₂
        exact False.elim
          (Finset.disjoint_left.mp G.disjoint_gallaiEdmondsD_gallaiEdmondsC hc₀D hc₀C)
      · have hr := SimpleGraph.ConnectedComponent.exact heq
        have hc₀K₁ := mem_comp_of_reachable_in_compl hBS hK₁ hr (hK_mem ⟨K₁, hK₁⟩).choose_spec.1
        have hc₀D : c₀ ∈ G.gallaiEdmondsD Finset.univ := (hprops.1 K₁ hK₁).2.1 hc₀K₁
        exact False.elim
          (Finset.disjoint_left.mp G.disjoint_gallaiEdmondsD_gallaiEdmondsC hc₀D hc₀C)
      · have hr := SimpleGraph.ConnectedComponent.exact heq
        have hx₁_in_K₂ := mem_comp_of_reachable_in_compl hBS hK₂ hr.symm
          (hK_mem ⟨K₂, hK₂⟩).choose_spec.1
        have hx₁_in_K₁ := (hK_mem ⟨K₁, hK₁⟩).choose_spec.1
        by_contra hne
        have hKne : K₁ ≠ K₂ := fun h ↦ hne (congrArg _ (Subtype.ext h))
        exact Finset.disjoint_left.mp (hprops.2.2.1 hK₁ hK₂ hKne) hx₁_in_K₁ hx₁_in_K₂
    have hle_comp := Nat.card_le_card_of_injective φ hφ_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe] at hle_comp
    dsimp only [H] at hle_comp
    exact ⟨S, by omega, by omega⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hCne
    have hA_notIndep : ¬ G.IsIndepSet (G.gallaiEdmondsA Finset.univ : Set V) :=
      fun h ↦ hnotBoth ⟨hCne, h⟩
    simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe,
      not_forall, not_not] at hA_notIndep
    rcases hA_notIndep with ⟨a₁, ha₁, a₂, ha₂, hne, -⟩
    have hA2 : 2 ≤ (G.gallaiEdmondsA Finset.univ).card :=
      Finset.one_lt_card.mpr ⟨a₁, ha₁, a₂, ha₂, hne⟩
    let S := G.gallaiEdmondsA Finset.univ
    have hSD : Disjoint S (G.gallaiEdmondsD Finset.univ) :=
      (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ).symm
    let H := G.induce ((S : Set V)ᶜ)
    have hK_mem : ∀ K : {K // K ∈ G.gallaiEdmondsComps Finset.univ},
        ∃ x : V, x ∈ K.1 ∧ x ∈ ((S : Set V)ᶜ) := fun ⟨K, hK⟩ ↦ by
      obtain ⟨x, hxK⟩ := (hprops.1 K hK).1
      have hxD : x ∈ G.gallaiEdmondsD Finset.univ := (hprops.1 K hK).2.1 hxK
      exact ⟨x, hxK, Finset.disjoint_left.mp hSD.symm hxD⟩
    let φ : {K // K ∈ G.gallaiEdmondsComps Finset.univ} → H.ConnectedComponent :=
      fun K ↦ H.connectedComponentMk ⟨(hK_mem K).choose, (hK_mem K).choose_spec.2⟩
    have hφ_inj : Function.Injective φ := fun ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ heq ↦ by
      have hr := SimpleGraph.ConnectedComponent.exact heq
      have hx₁_in_K₂ := mem_comp_of_reachable_in_compl (Finset.Subset.refl _) hK₂ hr.symm
        (hK_mem ⟨K₂, hK₂⟩).choose_spec.1
      have hx₁_in_K₁ := (hK_mem ⟨K₁, hK₁⟩).choose_spec.1
      by_contra hne'
      have hKne : K₁ ≠ K₂ := fun h ↦ hne' (Subtype.ext h)
      exact Finset.disjoint_left.mp (hprops.2.2.1 hK₁ hK₂ hKne) hx₁_in_K₁ hx₁_in_K₂
    have hle_comp := Nat.card_le_card_of_injective φ hφ_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle_comp
    dsimp only [H] at hle_comp
    exact ⟨S, hA2, hq_ge.trans hle_comp⟩

end Reduction

/-! ### 3. Main Theorems -/

section MainTheorems

/-- Case 1 of the main spectral-radius theorem (`paper.tex:151`): for `1 ≤ k`,
`k + 4 ≤ n ≤ 3 * k + 6`, and `n ≡ k [MOD 2]`, any connected graph `G` of order `n` with matching
number at most `(n - k) / 2` and `(G0Graph n k).adjSpectralRadius ≤ G.adjSpectralRadius` is
maximum-matching-covered unless `G` is isomorphic to `G0Graph n k`. -/
theorem theorem_main_case1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hk : 1 ≤ k) (hn_lb : k + 4 ≤ n) (hn_ub : n ≤ 3 * k + 6)
    (hpar : n ≡ k [MOD 2]) (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hmatch : G.matchingNumber ≤ (n - k) / 2)
    (hrho : (G0Graph n k).adjSpectralRadius ≤ G.adjSpectralRadius) :
    G.IsMaximumMatchingCovered ∨ Nonempty (G ≃g G0Graph n k) := by
  by_cases hcov : G.IsMaximumMatchingCovered
  · exact Or.inl hcov
  · have hmem := inFamilyG_of_not_isMaximumMatchingCovered hk hn_lb hpar hcard hconn hmatch hcov
    obtain ⟨hle, hiff⟩ := main_lemma_case1 hk hn_lb hn_ub hpar hmem
    exact Or.inr (hiff.mp (le_antisymm hle hrho))

/-- Case 2 of the main spectral-radius theorem (`paper.tex:152`): for `1 ≤ k`, `3 * k + 8 ≤ n`,
and `n ≡ k [MOD 2]`, any connected graph `G` of order `n` with matching number at most `(n - k) / 2`
and `(H0Graph n k).adjSpectralRadius ≤ G.adjSpectralRadius` is maximum-matching-covered unless
`G` is isomorphic to `H0Graph n k`. -/
theorem theorem_main_case2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hk : 1 ≤ k) (hn_lb : 3 * k + 8 ≤ n) (hpar : n ≡ k [MOD 2])
    (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hmatch : G.matchingNumber ≤ (n - k) / 2)
    (hrho : (H0Graph n k).adjSpectralRadius ≤ G.adjSpectralRadius) :
    G.IsMaximumMatchingCovered ∨ Nonempty (G ≃g H0Graph n k) := by
  by_cases hcov : G.IsMaximumMatchingCovered
  · exact Or.inl hcov
  · have hmem :=
      inFamilyG_of_not_isMaximumMatchingCovered hk (by omega) hpar hcard hconn hmatch hcov
    obtain ⟨hle, hiff⟩ := main_lemma_case2 hk hn_lb hpar hmem
    exact Or.inr (hiff.mp (le_antisymm hle hrho))

/-- Main spectral-radius theorem (`paper.tex:149-153`): for `1 ≤ k`, `k + 4 ≤ n`, and
`n ≡ k [MOD 2]`, if `G` is a connected graph of order `n` with matching number at most
`(n - k) / 2`, then:
(i) for `n ≤ 3 * k + 6`, `(G0Graph n k).adjSpectralRadius ≤ G.adjSpectralRadius` implies
`G.IsMaximumMatchingCovered` unless `G ≃g G0Graph n k`;
(ii) for `3 * k + 8 ≤ n`, `(H0Graph n k).adjSpectralRadius ≤ G.adjSpectralRadius` implies
`G.IsMaximumMatchingCovered` unless `G ≃g H0Graph n k`. -/
theorem theorem_main {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hk : 1 ≤ k) (hn_lb : k + 4 ≤ n) (hpar : n ≡ k [MOD 2])
    (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hmatch : G.matchingNumber ≤ (n - k) / 2) :
    (n ≤ 3 * k + 6 → (G0Graph n k).adjSpectralRadius ≤ G.adjSpectralRadius →
      G.IsMaximumMatchingCovered ∨ Nonempty (G ≃g G0Graph n k)) ∧
    (3 * k + 8 ≤ n → (H0Graph n k).adjSpectralRadius ≤ G.adjSpectralRadius →
      G.IsMaximumMatchingCovered ∨ Nonempty (G ≃g H0Graph n k)) :=
  ⟨fun hn_ub hrho ↦ theorem_main_case1 hk hn_lb hn_ub hpar hcard hconn hmatch hrho,
   fun hn_3k8 hrho ↦ theorem_main_case2 hk hn_3k8 hpar hcard hconn hmatch hrho⟩

/-- If a finite graph `G` of order `n` has no perfect matching, then `2 * G.matchingNumber < n`. -/
theorem two_mul_matchingNumber_lt_of_not_exists_isPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hcard : Fintype.card V = n)
    (hnoPM : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    2 * G.matchingNumber < n := by
  have hle : 2 * G.matchingNumber ≤ n := by
    simpa [Nat.card_eq_fintype_card, hcard] using G.matchingNumber_le_card_div_two
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨M, hM, -, hMcard⟩ := cliqueUnion_two_isContained_iff_exists_isMatching.mp
    (cliqueUnion_two_isContained_matchingNumber G)
  have hverts_card : Nat.card M.verts = Fintype.card V := by
    rw [← two_mul_ncard_coe_edgeSet_eq_card_verts hM, hMcard, heq, hcard]
  have hspan : M.IsSpanning := by
    classical
    have hfin : M.verts.toFinset.card = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hverts_card
    have huniv : M.verts.toFinset = Finset.univ := Finset.eq_univ_of_card _ hfin
    intro x
    exact Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)
  exact hnoPM ⟨M, hM, hspan⟩

/-- Niu–Lian–Wang theorem (`paper.tex:137-145`, `155`) derived from `theorem_main` by
specializing to `k = 2` for even `n ≥ 5` and `k = 1` for odd `n ≥ 5`. -/
theorem theorem_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 5 ≤ n) (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hnoPM : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    (Even n →
      (n ≤ 12 → (G0Graph n 2).adjSpectralRadius ≤ G.adjSpectralRadius →
        G.IsMaximumMatchingCovered ∨ Nonempty (G ≃g G0Graph n 2)) ∧
      (14 ≤ n → (H0Graph n 2).adjSpectralRadius ≤ G.adjSpectralRadius →
        G.IsMaximumMatchingCovered ∨ Nonempty (G ≃g H0Graph n 2))) ∧
    (Odd n →
      (n ≤ 9 → (G0Graph n 1).adjSpectralRadius ≤ G.adjSpectralRadius →
        G.IsMaximumMatchingCovered ∨ Nonempty (G ≃g G0Graph n 1)) ∧
      (11 ≤ n → (H0Graph n 1).adjSpectralRadius ≤ G.adjSpectralRadius →
        G.IsMaximumMatchingCovered ∨ Nonempty (G ≃g H0Graph n 1))) := by
  have hlt := two_mul_matchingNumber_lt_of_not_exists_isPerfectMatching hcard hnoPM
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hpar : n ≡ 2 [MOD 2] := by rw [Nat.ModEq]; omega
    have hm_le : G.matchingNumber ≤ (n - 2) / 2 := by omega
    exact theorem_main (by decide) (by omega) hpar hcard hconn hm_le
  · have hpar : n ≡ 1 [MOD 2] := by rw [Nat.ModEq]; omega
    have hm_le : G.matchingNumber ≤ (n - 1) / 2 := by omega
    exact theorem_main (by decide) (by omega) hpar hcard hconn hm_le

end MainTheorems

/-! ### 4. Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def flipEven {r : ℕ} (i : Fin (2 * r)) : Fin (2 * r) :=
  ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by
    have hi := i.isLt
    split_ifs <;> omega⟩

private lemma flipEven_ne {r : ℕ} (i : Fin (2 * r)) : flipEven i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [flipEven] at hv
  split_ifs at hv <;> omega

private lemma flipEven_involutive {r : ℕ} (i : Fin (2 * r)) : flipEven (flipEven i) = i := by
  apply Fin.ext
  dsimp only [flipEven]
  split_ifs <;> omega

/-- Matching number of `HbGraph n k 1` for `1 ≤ k`, `k + 4 ≤ n`, and `2 ∣ n - k`. -/
theorem matchingNumber_HbGraph_one {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n) (hdiv : 2 ∣ n - k) :
    (HbGraph n k 1).matchingNumber = (n - k) / 2 := by
  classical
  rcases hdiv with ⟨q, hq⟩
  have hq_eq : (n - k) / 2 = q := by omega
  have hq2 : 2 ≤ q := by omega
  rw [hq_eq]
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.matchingNumber_le_iff.mpr fun j hj ↦ ?_
    rcases SimpleGraph.cliqueUnion_two_isContained_iff.mp hj with ⟨f, g, hf, hg, hfg, hadj⟩
    let J₁ := Finset.univ.filter fun i : Fin j ↦ f i = .inl 0 ∨ g i = .inl 0
    let J₂ := Finset.univ \ J₁
    have hJ₁_le : J₁.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      rcases (Finset.mem_filter.mp hi₁).2 with h1 | h1 <;>
        rcases (Finset.mem_filter.mp hi₂).2 with h2 | h2
      · exact hf (h1.trans h2.symm)
      · exact absurd (h1.trans h2.symm) (hfg i₁ i₂)
      · exact absurd (h2.trans h1.symm) (hfg i₂ i₁)
      · exact hg (h1.trans h2.symm)
    have hJ₂_sub : ∀ i : J₂, ∃ x y : Fin (n - k - 2 * 1 + 1),
        f i.1 = .inr (.inl x) ∧ g i.1 = .inr (.inl y) := fun i ↦ by
      have hnotin : i.1 ∉ J₁ := (Finset.mem_sdiff.mp i.2).2
      simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnotin
      rcases hf_eq : f i.1 with u | (x | x)
      · exact False.elim (hnotin.1 (hf_eq.trans (congrArg Sum.inl (Fin.eq_zero u))))
      · rcases hg_eq : g i.1 with v | (y | y)
        · exact False.elim (hnotin.2 (hg_eq.trans (congrArg Sum.inl (Fin.eq_zero v))))
        · exact ⟨x, y, rfl, rfl⟩
        · exact False.elim (not_HbGraph_adj_inr_inl_inr_inr x y (hf_eq ▸ hg_eq ▸ hadj i.1))
      · rcases hg_eq : g i.1 with v | (y | y)
        · exact False.elim (hnotin.2 (hg_eq.trans (congrArg Sum.inl (Fin.eq_zero v))))
        · exact False.elim (not_HbGraph_adj_inr_inr_inr_inl x y (hf_eq ▸ hg_eq ▸ hadj i.1))
        · exact False.elim (HbGraph_adj_inr_inr_inr_inr (hf_eq ▸ hg_eq ▸ hadj i.1))
    choose px py hpxy using hJ₂_sub
    let χ : Fin 2 × J₂ → Fin (n - k - 2 * 1 + 1) := fun ⟨c, i⟩ ↦ if c = 0 then px i else py i
    have hχ_inj : Function.Injective χ := by
      rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
      dsimp only [χ] at heq
      fin_cases c₁ <;> fin_cases c₂ <;> simp only [Fin.isValue] at heq
      · exact congrArg (Prod.mk 0) (Subtype.ext (hf ((hpxy i₁).1.trans
          ((congrArg (Sum.inr ∘ Sum.inl) heq).trans (hpxy i₂).1.symm))))
      · exact absurd ((hpxy i₁).1.trans
          ((congrArg (Sum.inr ∘ Sum.inl) heq).trans (hpxy i₂).2.symm)) (hfg i₁.1 i₂.1)
      · exact absurd ((hpxy i₂).1.trans
          ((congrArg (Sum.inr ∘ Sum.inl) heq.symm).trans (hpxy i₁).2.symm)) (hfg i₂.1 i₁.1)
      · exact congrArg (Prod.mk 1) (Subtype.ext (hg ((hpxy i₁).2.trans
          ((congrArg (Sum.inr ∘ Sum.inl) heq).trans (hpxy i₂).2.symm))))
    have hJ₂_le : 2 * J₂.card ≤ n - k - 2 * 1 + 1 := by
      simpa [Fintype.card_prod] using Fintype.card_le_of_injective χ hχ_inj
    have hsplit : j = J₁.card + J₂.card := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin j)) J₁
      rw [Finset.inter_eq_right.mpr (Finset.subset_univ J₁)] at h
      simpa [J₂, add_comm] using h.symm
    omega
  · refine SimpleGraph.le_matchingNumber_iff.mpr
      (SimpleGraph.cliqueUnion_two_isContained_iff.mpr ?_)
    let V := Fin 1 ⊕ (Fin (n - k - 2 * 1 + 1) ⊕ Σ _ : Fin (k + 1 - 1), Fin 1)
    let f : Fin q → V := fun i ↦
      if i.1 = 0 then .inl 0 else .inr (.inl ⟨2 * (i.1 - 1), by omega⟩)
    let g : Fin q → V := fun i ↦
      if i.1 = 0 then .inr (.inr ⟨⟨0, by omega⟩, 0⟩)
      else .inr (.inl ⟨2 * (i.1 - 1) + 1, by omega⟩)
    refine ⟨f, g, ?_, ?_, ?_, fun i ↦ ?_⟩
    · intro i₁ i₂ heq
      dsimp only [f] at heq
      by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0 <;>
        simp only [h1, h2, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at heq <;>
        first | exact Fin.ext (by omega) | cases heq
    · intro i₁ i₂ heq
      dsimp only [g] at heq
      by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0 <;>
        simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff] at heq <;>
        first | exact Fin.ext (by omega) | cases heq
    · intro i₁ i₂ heq
      dsimp only [f, g] at heq
      by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0 <;>
        simp only [h1, h2, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff] at heq <;>
        first | cases heq | omega
    · dsimp only [f, g]
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]
        exact HbGraph_adj_inl_inr _ _
      · simp only [hi, ↓reduceIte, HbGraph_adj_inr_inl_inr_inl, ne_eq, Fin.ext_iff]
        omega

private lemma exists_top_matchOn_finset {m r : ℕ} (T : Finset (Fin m)) (hcard : T.card = 2 * r) :
    ∃ p : Fin m → Option (Fin m),
      (∀ w, w ∈ T ↔ (p w).isSome) ∧
      (∀ w y, p w = some y → w ∈ T ∧ y ∈ T ∧ w ≠ y ∧ p y = some w) := by
  classical
  have hTc : Fintype.card T = 2 * r := (Fintype.card_coe T).trans hcard
  let e : T ≃ Fin (2 * r) := Fintype.equivFinOfCardEq hTc
  let f : T → T := fun x ↦ e.symm (flipEven (e x))
  have hf_ne : ∀ x, f x ≠ x := fun x hx ↦ flipEven_ne (e x) (e.symm_apply_eq.mp hx)
  have hf_inv : ∀ x, f (f x) = x := fun x ↦ by
    dsimp only [f]
    rw [e.apply_symm_apply, flipEven_involutive, e.symm_apply_apply]
  refine ⟨fun w ↦ if hw : w ∈ T then some (f ⟨w, hw⟩).1 else none, fun w ↦ ?_, fun w y hwy ↦ ?_⟩
  · by_cases hw : w ∈ T <;> simp [hw]
  · by_cases hw : w ∈ T
    · simp only [hw, ↓reduceDIte, Option.some.injEq] at hwy
      have hy : y ∈ T := hwy ▸ (f ⟨w, hw⟩).2
      have hne : w ≠ y := fun heq ↦ hf_ne ⟨w, hw⟩ (Subtype.ext (hwy.trans heq.symm))
      have hsub : (⟨y, hy⟩ : T) = f ⟨w, hw⟩ := Subtype.ext hwy.symm
      refine ⟨hw, hy, hne, ?_⟩
      simp only [hy, ↓reduceDIte, hsub, hf_inv]
    · simp [hw] at hwy

private lemma maxMatchedOn_hbGraph_one {n k q : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hq : n - k = 2 * q) : (HbGraph n k 1).maxMatchedOn Finset.univ = 2 * q := by
  rw [← two_mul_matchingNumber_eq_maxMatchedOn, matchingNumber_HbGraph_one hk hn ⟨q, hq⟩]
  have hdiv : (n - k) / 2 = q := by omega
  rw [hdiv]

private lemma matchedOn_hbGraph_one_fin1_add_aLen {n k q : ℕ} (hq : n - k = 2 * q) (hq2 : 2 ≤ q)
    (m : Fin 1 ⊕ (Fin (n - k - 2 * 1 + 1) ⊕ Σ _ : Fin (k + 1 - 1), Fin 1) →
      Option (Fin 1 ⊕ (Fin (n - k - 2 * 1 + 1) ⊕ Σ _ : Fin (k + 1 - 1), Fin 1)))
    (hisSome : ∀ z, (m z).isSome ↔ (∃ u, z = .inl u) ∨ (∃ w, z = .inr (.inl w))) :
    matchedOn Finset.univ m = 2 * q := by
  classical
  let aLen := n - k - 2 * 1 + 1
  let bLen := k + 1 - 1
  let V := Fin 1 ⊕ (Fin aLen ⊕ Σ _ : Fin bLen, Fin 1)
  rw [matchedOn_def]
  let e : {z : V // z ∈ Finset.univ.filter (fun z ↦ (m z).isSome)} ≃ Fin 1 ⊕ Fin aLen :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | .inl u => .inl u
        | .inr (.inl w) => .inr w
        | .inr (.inr p) => False.elim (by
          have hs := (hisSome (.inr (.inr p))).mp (Finset.mem_filter.mp hz).2
          rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
      invFun := Sum.elim
        (fun u ↦ ⟨.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hisSome (.inl u)).mpr (Or.inl ⟨u, rfl⟩)⟩⟩)
        (fun w ↦ ⟨.inr (.inl w), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hisSome (.inr (.inl w))).mpr (Or.inr ⟨w, rfl⟩)⟩⟩)
      left_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with u | (w | p)
        · rfl
        · rfl
        · have hs := (hisSome (.inr (.inr p))).mp (Finset.mem_filter.mp hz).2
          rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      right_inv := fun s ↦ by rcases s with u | w <;> rfl }
  have hcard : (Finset.univ.filter fun z : V ↦ (m z).isSome).card = 1 + aLen := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin] at hc
    exact hc
  rw [hcard]
  omega

private lemma hbGraph_one_case_inl_inr_inl {n k q : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hq : n - k = 2 * q) (a : Fin (n - k - 2 * 1 + 1)) :
    ∃ m, (HbGraph n k 1).IsMatchOn Finset.univ m ∧
      matchedOn Finset.univ m = (HbGraph n k 1).maxMatchedOn Finset.univ ∧
      m (.inl 0) = some (.inr (.inl a)) := by
  classical
  have hq2 : 2 ≤ q := by omega
  let aLen := n - k - 2 * 1 + 1
  let bLen := k + 1 - 1
  let V := Fin 1 ⊕ (Fin aLen ⊕ Σ _ : Fin bLen, Fin 1)
  let T : Finset (Fin aLen) := Finset.univ.erase a
  have hT_card : T.card = 2 * (q - 1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨p, hp_mem, hp_symm⟩ := exists_top_matchOn_finset T hT_card
  let m : V → Option V := fun z ↦ match z with
    | .inl _ => some (.inr (.inl a))
    | .inr (.inl w) => if w = a then some (.inl 0) else (p w).map fun x ↦ .inr (.inl x)
    | .inr (.inr _) => none
  have hm : (HbGraph n k 1).IsMatchOn Finset.univ m := by
    refine ⟨fun u v huv ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, fun u v huv ↦ ?_⟩
    · rcases u with u | (w | q')
      · dsimp only [m] at huv; cases huv; exact HbGraph_adj_inl_inr _ _
      · dsimp only [m] at huv
        split_ifs at huv with hw
        · cases huv; exact HbGraph_adj_inr_inl _ _
        · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp huv
          rw [HbGraph_adj_inr_inl_inr_inl]
          exact (hp_symm w y hy).2.2.1
      · dsimp only [m] at huv; cases huv
    · rcases u with u | (w | q')
      · dsimp only [m] at huv; cases huv
        have hu0 : u = 0 := Fin.eq_zero u
        subst hu0
        simp [m]
      · dsimp only [m] at huv
        split_ifs at huv with hw
        · cases huv; simp [m, hw]
        · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp huv
          obtain ⟨-, hyT, -, hpy⟩ := hp_symm w y hy
          have hya : y ≠ a := (Finset.mem_erase.mp hyT).1
          simp [m, hya, hpy]
      · dsimp only [m] at huv; cases huv
  have hisSome : ∀ z : V, (m z).isSome ↔ (∃ u, z = .inl u) ∨ (∃ w, z = .inr (.inl w)) := by
    rintro (u | (w | q'))
    · simp [m]
    · constructor
      · intro _; exact Or.inr ⟨w, rfl⟩
      · intro _; dsimp only [m]
        split_ifs with hw
        · simp
        · simp only [Option.isSome_map]
          exact (hp_mem w).mp (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)
    · simp only [m, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  refine ⟨m, hm, ?_, rfl⟩
  rw [matchedOn_hbGraph_one_fin1_add_aLen hq hq2 m hisSome, maxMatchedOn_hbGraph_one hk hn hq]

private lemma hbGraph_one_case_inl_inr_inr {n k q : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hq : n - k = 2 * q) (j : Fin (k + 1 - 1)) :
    ∃ m, (HbGraph n k 1).IsMatchOn Finset.univ m ∧
      matchedOn Finset.univ m = (HbGraph n k 1).maxMatchedOn Finset.univ ∧
      m (.inl 0) = some (.inr (.inr ⟨j, 0⟩)) := by
  classical
  have hq2 : 2 ≤ q := by omega
  let aLen := n - k - 2 * 1 + 1
  let bLen := k + 1 - 1
  let V := Fin 1 ⊕ (Fin aLen ⊕ Σ _ : Fin bLen, Fin 1)
  let a₀ : Fin aLen := ⟨0, by omega⟩
  let T : Finset (Fin aLen) := Finset.univ.erase a₀
  have hT_card : T.card = 2 * (q - 1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨p, hp_mem, hp_symm⟩ := exists_top_matchOn_finset T hT_card
  let target : Σ _ : Fin bLen, Fin 1 := ⟨j, 0⟩
  let m : V → Option V := fun z ↦ match z with
    | .inl _ => some (.inr (.inr target))
    | .inr (.inl w) => (p w).map fun x ↦ .inr (.inl x)
    | .inr (.inr q') => if q' = target then some (.inl 0) else none
  have hm : (HbGraph n k 1).IsMatchOn Finset.univ m := by
    refine ⟨fun u v huv ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, fun u v huv ↦ ?_⟩
    · rcases u with u | (w | q')
      · dsimp only [m] at huv; cases huv; exact HbGraph_adj_inl_inr _ _
      · dsimp only [m] at huv
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp huv
        rw [HbGraph_adj_inr_inl_inr_inl]
        exact (hp_symm w y hy).2.2.1
      · dsimp only [m] at huv
        split_ifs at huv with hq'
        cases huv; exact HbGraph_adj_inr_inl _ _
    · rcases u with u | (w | q')
      · dsimp only [m] at huv; cases huv
        have hu0 : u = 0 := Fin.eq_zero u
        subst hu0
        simp [m]
      · dsimp only [m] at huv
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp huv
        obtain ⟨-, -, -, hpy⟩ := hp_symm w y hy
        simp [m, hpy]
      · dsimp only [m] at huv
        split_ifs at huv with hq'
        cases huv; subst hq'; simp [m]
  have hisSome : ∀ z : V, (m z).isSome ↔
      z = .inl 0 ∨ z = .inr (.inr target) ∨ ∃ w ∈ T, z = .inr (.inl w) := by
    rintro (u | (w | q'))
    · have hu0 : u = 0 := Fin.eq_zero u
      subst hu0; simp [m]
    · simp only [m, Option.isSome_map]
      constructor
      · intro hp; exact Or.inr (Or.inr ⟨w, (hp_mem w).mpr hp, rfl⟩)
      · rintro (h | h | ⟨w', hw', h⟩)
        · cases h
        · cases h
        · have : w = w' := Sum.inl.inj (Sum.inr.inj h)
          exact (hp_mem w).mp (this ▸ hw')
    · dsimp only [m]
      split_ifs with hq'
      · subst hq'; simp
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro (h | h | ⟨_, _, h⟩)
        · cases h
        · exact hq' (Sum.inr.inj (Sum.inr.inj h))
        · cases h
  let e : {z : V // z ∈ Finset.univ.filter (fun z ↦ (m z).isSome)} ≃ Fin 2 ⊕ T :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | .inl _ => .inl 0
        | .inr (.inr _) => .inl 1
        | .inr (.inl w) => .inr ⟨w, by
            have hs := (hisSome (.inr (.inl w))).mp (Finset.mem_filter.mp hz).2
            rcases hs with h | h | ⟨w', hw', h⟩
            · cases h
            · cases h
            · have : w = w' := Sum.inl.inj (Sum.inr.inj h)
              exact this ▸ hw'⟩
      invFun := Sum.elim
        (fun i ↦ match i with
          | 0 => ⟨.inl 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hisSome (.inl 0)).mpr (Or.inl rfl)⟩⟩
          | 1 => ⟨.inr (.inr target), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hisSome (.inr (.inr target))).mpr (Or.inr (Or.inl rfl))⟩⟩)
        (fun w ↦ ⟨.inr (.inl w.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hisSome (.inr (.inl w.1))).mpr (Or.inr (Or.inr ⟨w.1, w.2, rfl⟩))⟩⟩)
      left_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with u | (w | q')
        · have hu0 : u = 0 := Fin.eq_zero u; subst hu0; rfl
        · rfl
        · have hs := (hisSome (.inr (.inr q'))).mp (Finset.mem_filter.mp hz).2
          rcases hs with h | h | ⟨_, _, h⟩
          · cases h
          · exact Subtype.ext h.symm
          · cases h
      right_inv := fun s ↦ by
        rcases s with i | w
        · fin_cases i <;> rfl
        · rfl }
  have hm_card : matchedOn Finset.univ m = 2 * q := by
    rw [matchedOn_def]
    have h1 : (Finset.univ.filter fun z : V ↦ (m z).isSome).card = 2 + T.card := by
      have hc := Fintype.card_congr e
      simp only [Fintype.card_coe, Fintype.card_sum] at hc
      exact hc
    rw [h1, hT_card]; omega
  exact ⟨m, hm, hm_card.trans (maxMatchedOn_hbGraph_one hk hn hq).symm, rfl⟩

private lemma hbGraph_one_case_inr_inl {n k q : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hq : n - k = 2 * q) {a b : Fin (n - k - 2 * 1 + 1)} (hab : a ≠ b) :
    ∃ m, (HbGraph n k 1).IsMatchOn Finset.univ m ∧
      matchedOn Finset.univ m = (HbGraph n k 1).maxMatchedOn Finset.univ ∧
      m (.inr (.inl a)) = some (.inr (.inl b)) := by
  classical
  have hq2 : 2 ≤ q := by omega
  let aLen := n - k - 2 * 1 + 1
  let bLen := k + 1 - 1
  let V := Fin 1 ⊕ (Fin aLen ⊕ Σ _ : Fin bLen, Fin 1)
  let S_ab : Finset (Fin aLen) := ((Finset.univ : Finset (Fin aLen)).erase a).erase b
  have hSab_card : S_ab.card = 2 * q - 3 := by
    have hbmem : b ∈ (Finset.univ : Finset (Fin aLen)).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by omega : 0 < S_ab.card)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
  let T : Finset (Fin aLen) := S_ab.erase c
  have hT_card : T.card = 2 * (q - 2) := by
    rw [Finset.card_erase_of_mem hc_mem, hSab_card]; omega
  obtain ⟨p, hp_mem, hp_symm⟩ := exists_top_matchOn_finset T hT_card
  let m : V → Option V := fun z ↦ match z with
    | .inl _ => some (.inr (.inl c))
    | .inr (.inl w) =>
      if w = a then some (.inr (.inl b))
      else if w = b then some (.inr (.inl a))
      else if w = c then some (.inl 0)
      else (p w).map fun x ↦ .inr (.inl x)
    | .inr (.inr _) => none
  have hm : (HbGraph n k 1).IsMatchOn Finset.univ m := by
    refine ⟨fun u v huv ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, fun u v huv ↦ ?_⟩
    · rcases u with u | (w | q')
      · dsimp only [m] at huv; cases huv; exact HbGraph_adj_inl_inr _ _
      · dsimp only [m] at huv
        split_ifs at huv with h1 h2 h3
        · cases huv; subst h1; rw [HbGraph_adj_inr_inl_inr_inl]; exact hab
        · cases huv; subst h2; rw [HbGraph_adj_inr_inl_inr_inl]; exact hab.symm
        · cases huv; exact HbGraph_adj_inr_inl _ _
        · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp huv
          rw [HbGraph_adj_inr_inl_inr_inl]
          exact (hp_symm w y hy).2.2.1
      · dsimp only [m] at huv; cases huv
    · rcases u with u | (w | q')
      · dsimp only [m] at huv; cases huv
        have hu0 : u = 0 := Fin.eq_zero u; subst hu0
        simp [m, hca, hcb]
      · dsimp only [m] at huv
        split_ifs at huv with h1 h2 h3
        · cases huv; subst h1; simp [m, hab.symm]
        · cases huv; subst h2; simp [m]
        · cases huv; subst h3; simp [m]
        · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp huv
          obtain ⟨-, hyT, -, hpy⟩ := hp_symm w y hy
          have hyc : y ≠ c := (Finset.mem_erase.mp hyT).1
          have hyb : y ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hyT).2).1
          have hya : y ≠ a :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hyT).2).2).1
          simp [m, hya, hyb, hyc, hpy]
      · dsimp only [m] at huv; cases huv
  have hisSome : ∀ z : V, (m z).isSome ↔ (∃ u, z = .inl u) ∨ (∃ w, z = .inr (.inl w)) := by
    rintro (u | (w | q'))
    · simp [m]
    · constructor
      · intro _; exact Or.inr ⟨w, rfl⟩
      · intro _; dsimp only [m]
        split_ifs with h1 h2 h3
        · simp
        · simp
        · simp
        · simp only [Option.isSome_map]
          exact (hp_mem w).mp (Finset.mem_erase.mpr
            ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩)
    · simp only [m, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  refine ⟨m, hm, ?_, by simp [m]⟩
  rw [matchedOn_hbGraph_one_fin1_add_aLen hq hq2 m hisSome, maxMatchedOn_hbGraph_one hk hn hq]

/-- For `1 ≤ k`, `k + 4 ≤ n`, and `2 ∣ n - k`, `HbGraph n k 1` is maximum-matching-covered. -/
theorem isMaximumMatchingCovered_HbGraph_one {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hdiv : 2 ∣ n - k) : (HbGraph n k 1).IsMaximumMatchingCovered := by
  rcases hdiv with ⟨q, hq⟩
  rw [isMaximumMatchingCovered_iff_forall_adj_exists_isMatchOn]
  intro u v huv
  rcases u with u₀ | (a | ⟨j, y⟩) <;> rcases v with v₀ | (b | ⟨j', y'⟩)
  · rw [HbGraph_adj_inl] at huv
    exact absurd (Subsingleton.elim u₀ v₀) huv
  · have hu0 : u₀ = 0 := Fin.eq_zero u₀; subst hu0
    exact hbGraph_one_case_inl_inr_inl hk hn hq b
  · have hu0 : u₀ = 0 := Fin.eq_zero u₀; subst hu0
    have hy' : y' = 0 := Fin.eq_zero y'; subst hy'
    exact hbGraph_one_case_inl_inr_inr hk hn hq j'
  · have hv0 : v₀ = 0 := Fin.eq_zero v₀; subst hv0
    obtain ⟨m, hm, hmax, hm0⟩ := hbGraph_one_case_inl_inr_inl hk hn hq a
    exact ⟨m, hm, hmax, hm.2 _ _ hm0⟩
  · rw [HbGraph_adj_inr_inl_inr_inl] at huv
    exact hbGraph_one_case_inr_inl hk hn hq huv
  · exact absurd huv (not_HbGraph_adj_inr_inl_inr_inr a ⟨j', y'⟩)
  · have hv0 : v₀ = 0 := Fin.eq_zero v₀; subst hv0
    have hy0 : y = 0 := Fin.eq_zero y; subst hy0
    obtain ⟨m, hm, hmax, hm0⟩ := hbGraph_one_case_inl_inr_inr hk hn hq j
    exact ⟨m, hm, hmax, hm.2 _ _ hm0⟩
  · exact absurd huv (not_HbGraph_adj_inr_inr_inr_inl ⟨j, y⟩ b)
  · exact absurd huv HbGraph_adj_inr_inr_inr_inr

/-- Joint non-vacuity witness for Case 1 of the main spectral-radius theorem: at `n = 5`, `k = 1`,
`HbGraph 5 1 1` is connected of order `5`, has matching number at most `(5 - 1) / 2`, has
adjacency spectral radius strictly exceeding `(G0Graph 5 1).adjSpectralRadius = 3`, is
maximum-matching-covered, and is not isomorphic to `G0Graph 5 1`. -/
theorem theorem_main_case1_pos_witness :
    let V := Fin 1 ⊕ (Fin (5 - 1 - 2 * 1 + 1) ⊕ Σ _ : Fin (1 + 1 - 1), Fin 1)
    let G := HbGraph 5 1 1
    Fintype.card V = 5 ∧ G.Connected ∧ G.matchingNumber ≤ (5 - 1) / 2 ∧
      (G0Graph 5 1).adjSpectralRadius < G.adjSpectralRadius ∧
      G.IsMaximumMatchingCovered ∧ ¬ Nonempty (G ≃g G0Graph 5 1) := by
  intro V G
  have hg0 : (G0Graph 5 1).adjSpectralRadius = 3 := by
    rw [adjSpectralRadius_G0Graph_eq (by decide) (by decide)]
    have h100 : ((5 : ℝ) - 1 - 2) ^ 2 + 4 * ((5 : ℝ) ^ 2 - 1 ^ 2) = 10 ^ 2 := by norm_num
    push_cast
    rw [h100, Real.sqrt_sq (by norm_num)]
    norm_num
  let x : V → ℝ := fun z ↦ match z with
    | .inl _ => 8
    | .inr (.inl _) => 6
    | .inr (.inr _) => 3
  have hx_ne : x ≠ 0 := by
    intro h
    have hx0 := congrFun h (.inl 0)
    dsimp only [x] at hx0
    norm_num at hx0
  have hsum3 : ∀ f : Fin (5 - 1 - 2 * 1 + 1) → ℝ, ∑ i, f i = f 0 + f 1 + f 2 :=
    fun f ↦ Fin.sum_univ_three f
  have hxx : x ⬝ᵥ x = 181 := by
    dsimp only [V]
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_one, hsum3, x]
    norm_num
  have hxAx : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 552 := by
    dsimp only [V, G]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_sigma,
      Fin.sum_univ_one, hsum3, SimpleGraph.adjMatrix_apply, HbGraph_adj_inl,
      HbGraph_adj_inl_inr, HbGraph_adj_inr_inl, HbGraph_adj_inr_inl_inr_inl,
      HbGraph_adj_inr_inr_inr_inr, not_HbGraph_adj_inr_inl_inr_inr,
      not_HbGraph_adj_inr_inr_inr_inl, ne_eq, x]
    norm_num [Fin.ext_iff]
  have hle_rho : (552 / 181 : ℝ) ≤ G.adjSpectralRadius := by
    refine SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne ?_
    rw [hxx, hxAx]
    norm_num
  have hlt_rho : (G0Graph 5 1).adjSpectralRadius < G.adjSpectralRadius := by
    rw [hg0]
    linarith
  refine ⟨card_HbGraph (by decide) (by decide) (by decide), connected_HbGraph (by decide),
    (matchingNumber_HbGraph_one (by decide) (by decide) (by decide)).le, hlt_rho,
    isMaximumMatchingCovered_HbGraph_one (by decide) (by decide) (by decide), ?_⟩
  rintro ⟨e⟩
  exact hlt_rho.ne e.adjSpectralRadius_eq.symm

/-- Joint non-vacuity witness for the exceptional graph in Case 1 of the main spectral-radius
theorem: at `n = 5`, `k = 1`, `G0Graph 5 1` satisfies all standing and Case 1 hypotheses and fails
to be maximum-matching-covered. -/
theorem theorem_main_case1_exc_witness :
    let V := Fin ((5 - 1) / 2) ⊕ Fin ((5 + 1) / 2)
    let G := G0Graph 5 1
    Fintype.card V = 5 ∧ G.Connected ∧ G.matchingNumber ≤ (5 - 1) / 2 ∧
      (G0Graph 5 1).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ¬ G.IsMaximumMatchingCovered :=
  ⟨card_G0Graph (by decide) (by decide), connected_G0Graph (by decide),
    (matchingNumber_G0Graph (by decide) (by decide) (by decide)).le, le_rfl,
    not_isMaximumMatchingCovered_G0Graph (by decide) (by decide) (by decide)⟩

/-- Joint non-vacuity witness for Case 2 of the main spectral-radius theorem: at `n = 11`, `k = 1`,
`HbGraph 11 1 1` is connected of order `11`, has matching number at most `(11 - 1) / 2`, has
adjacency spectral radius strictly exceeding `(H0Graph 11 1).adjSpectralRadius`, is
maximum-matching-covered, and is not isomorphic to `H0Graph 11 1`. -/
theorem theorem_main_case2_pos_witness :
    let V := Fin 1 ⊕ (Fin (11 - 1 - 2 * 1 + 1) ⊕ Σ _ : Fin (1 + 1 - 1), Fin 1)
    let G := HbGraph 11 1 1
    Fintype.card V = 11 ∧ G.Connected ∧ G.matchingNumber ≤ (11 - 1) / 2 ∧
      (H0Graph 11 1).adjSpectralRadius < G.adjSpectralRadius ∧
      G.IsMaximumMatchingCovered ∧ ¬ Nonempty (G ≃g H0Graph 11 1) := by
  intro V G
  have hh0_lt : (H0Graph 11 1).adjSpectralRadius < 9 := by
    rw [adjSpectralRadius_H0Graph_eq]
    apply adjSpectralRadius_lt_of_phiHb_pos (by decide) (by decide) (by decide)
    intro x hx
    rw [eval_phiHb]
    push_cast
    have hid :
        x ^ 3 + (2 - 11 + 1 + 1) * x ^ 2 +
            (-(2 ^ 2) - 2 * 1 + 2 * 2 - 11 + 1) * x +
            2 * (2 + 1 - 1) * (11 - 2 * 2 - 1) =
          (x - 9) * (x ^ 2 + 2 * x + 6) + 78 := by
      ring
    have hprod : 0 ≤ (x - 9) * (x ^ 2 + 2 * x + 6) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  let fFun : Fin 10 → V := fun i ↦
    if hi : i.1 = 0 then .inl 0 else .inr (.inl ⟨i.1 - 1, by omega⟩)
  have hf_inj : Function.Injective fFun := fun i j heq ↦ by
    dsimp only [fFun] at heq
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceDIte] at heq; cases heq
    · simp only [hi, hj, ↓reduceDIte] at heq; cases heq
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hval := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj heq))
      dsimp only at hval
      exact Fin.ext (by omega)
  let f : (⊤ : SimpleGraph (Fin 10)) →g G :=
    { toFun := fFun
      map_rel' := fun {i j} hij ↦ by
        have hne : i ≠ j := hij
        dsimp only [fFun, G]
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · exact absurd (Fin.ext (by omega)) hne
        · simp only [hi, hj, ↓reduceDIte]; exact HbGraph_adj_inl_inr _ _
        · simp only [hi, hj, ↓reduceDIte]; exact HbGraph_adj_inr_inl _ _
        · simp only [hi, hj, ↓reduceDIte, HbGraph_adj_inr_inl_inr_inl, ne_eq, Fin.ext_iff]
          omega }
  have hle_rho : (9 : ℝ) ≤ G.adjSpectralRadius := by
    have hle := f.adjSpectralRadius_le_of_injective hf_inj
    rw [SimpleGraph.adjSpectralRadius_top, Fintype.card_fin] at hle
    norm_num at hle
    exact hle
  have hlt_rho : (H0Graph 11 1).adjSpectralRadius < G.adjSpectralRadius := hh0_lt.trans_le hle_rho
  refine ⟨card_HbGraph (by decide) (by decide) (by decide), connected_HbGraph (by decide),
    (matchingNumber_HbGraph_one (by decide) (by decide) (by decide)).le, hlt_rho,
    isMaximumMatchingCovered_HbGraph_one (by decide) (by decide) (by decide), ?_⟩
  rintro ⟨e⟩
  exact hlt_rho.ne e.adjSpectralRadius_eq.symm

/-- Joint non-vacuity witness for the exceptional graph in Case 2 of the main spectral-radius
theorem: at `n = 11`, `k = 1`, `H0Graph 11 1` satisfies all standing and Case 2 hypotheses and
fails to be maximum-matching-covered. -/
theorem theorem_main_case2_exc_witness :
    let V := Fin 2 ⊕ (Fin (11 - 1 - 2 * 2 + 1) ⊕ Σ _ : Fin (1 + 2 - 1), Fin 1)
    let G := H0Graph 11 1
    Fintype.card V = 11 ∧ G.Connected ∧ G.matchingNumber ≤ (11 - 1) / 2 ∧
      (H0Graph 11 1).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ¬ G.IsMaximumMatchingCovered :=
  ⟨card_H0Graph (by decide), connected_H0Graph 11 1,
    (matchingNumber_H0Graph (by decide) (by decide) (by decide)).le, le_rfl,
    not_isMaximumMatchingCovered_H0Graph (by decide) (by decide) (by decide)⟩

/-- Joint non-vacuity witness for the even-order positive case of `theorem_1`: at `n = 8`,
`HbGraph 8 2 1` is connected of order `8`, admits no perfect matching, has adjacency spectral radius
strictly exceeding `(G0Graph 8 2).adjSpectralRadius = 5`, is maximum-matching-covered, and is not
isomorphic to `G0Graph 8 2`. -/
theorem theorem_1_even_pos_witness :
    let V := Fin 1 ⊕ (Fin (8 - 2 - 2 * 1 + 1) ⊕ Σ _ : Fin (2 + 1 - 1), Fin 1)
    let G := HbGraph 8 2 1
    Even 8 ∧ Fintype.card V = 8 ∧ G.Connected ∧ (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      (G0Graph 8 2).adjSpectralRadius < G.adjSpectralRadius ∧
      G.IsMaximumMatchingCovered ∧ ¬ Nonempty (G ≃g G0Graph 8 2) := by
  intro V G
  have hg0 : (G0Graph 8 2).adjSpectralRadius = 5 := by
    rw [adjSpectralRadius_G0Graph_eq (by decide) (by decide)]
    have h256 : ((8 : ℝ) - 2 - 2) ^ 2 + 4 * ((8 : ℝ) ^ 2 - 2 ^ 2) = 16 ^ 2 := by norm_num
    push_cast
    rw [h256, Real.sqrt_sq (by norm_num)]
    norm_num
  let fFun : Fin 6 → V := fun i ↦
    if hi : i.1 = 0 then .inl 0 else .inr (.inl ⟨i.1 - 1, by omega⟩)
  have hf_inj : Function.Injective fFun := fun i j heq ↦ by
    dsimp only [fFun] at heq
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceDIte] at heq; cases heq
    · simp only [hi, hj, ↓reduceDIte] at heq; cases heq
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hval := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj heq))
      dsimp only at hval
      exact Fin.ext (by omega)
  let f : (⊤ : SimpleGraph (Fin 6)) →g G :=
    { toFun := fFun
      map_rel' := fun {i j} hij ↦ by
        have hne : i ≠ j := hij
        dsimp only [fFun, G]
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · exact absurd (Fin.ext (by omega)) hne
        · simp only [hi, hj, ↓reduceDIte]; exact HbGraph_adj_inl_inr _ _
        · simp only [hi, hj, ↓reduceDIte]; exact HbGraph_adj_inr_inl _ _
        · simp only [hi, hj, ↓reduceDIte, HbGraph_adj_inr_inl_inr_inl, ne_eq, Fin.ext_iff]
          omega }
  have hnot : ¬ (Function.Bijective f ∧ ∀ u v : Fin 6,
      (⊤ : SimpleGraph (Fin 6)).Adj u v ↔ G.Adj (f u) (f v)) := by
    rintro ⟨hbij, -⟩
    obtain ⟨i, hi⟩ := hbij.2 (.inr (.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩))
    change fFun i = _ at hi
    dsimp only [fFun] at hi
    split_ifs at hi; cases hi
  have hlt_rho : (G0Graph 8 2).adjSpectralRadius < G.adjSpectralRadius := by
    have hlt := (connected_HbGraph (n := 8) (k :=
      2) (by decide)).adjSpectralRadius_lt_of_hom_injective_of_not_iso
      f hf_inj hnot
    rw [SimpleGraph.adjSpectralRadius_top, Fintype.card_fin] at hlt
    rw [hg0]
    norm_num at hlt ⊢
    exact hlt
  have hcard : Fintype.card V = 8 := card_HbGraph (by decide) (by decide) (by decide)
  have hmatch : G.matchingNumber ≤ (8 - 2) / 2 :=
    (matchingNumber_HbGraph_one (by decide) (by decide) (by decide)).le
  refine ⟨⟨4, rfl⟩, hcard, connected_HbGraph (by decide),
    not_exists_isPerfectMatching_of_matchingNumber_le (by decide) (by decide) hcard hmatch,
    hlt_rho, isMaximumMatchingCovered_HbGraph_one (by decide) (by decide) (by decide), ?_⟩
  rintro ⟨e⟩
  exact hlt_rho.ne e.adjSpectralRadius_eq.symm

/-- Joint non-vacuity witness for the even-order exceptional case of `theorem_1`: at `n = 8`,
`G0Graph 8 2` is connected of order `8`, admits no perfect matching, and fails to be
maximum-matching-covered. -/
theorem theorem_1_even_exc_witness :
    let V := Fin ((8 - 2) / 2) ⊕ Fin ((8 + 2) / 2)
    let G := G0Graph 8 2
    Even 8 ∧ Fintype.card V = 8 ∧ G.Connected ∧ (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      (G0Graph 8 2).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ¬ G.IsMaximumMatchingCovered := by
  have hcard : Fintype.card (Fin ((8 - 2) / 2) ⊕ Fin ((8 + 2) / 2)) = 8 :=
    card_G0Graph (by decide) (by decide)
  have hmatch : (G0Graph 8 2).matchingNumber ≤ (8 - 2) / 2 :=
    (matchingNumber_G0Graph (by decide) (by decide) (by decide)).le
  exact ⟨⟨4, rfl⟩, hcard, connected_G0Graph (by decide),
    not_exists_isPerfectMatching_of_matchingNumber_le (by decide) (by decide) hcard hmatch,
    le_rfl, not_isMaximumMatchingCovered_G0Graph (by decide) (by decide) (by decide)⟩

/-- Joint non-vacuity witness for the odd-order positive case of `theorem_1`: at `n = 5`,
`HbGraph 5 1 1` is connected of order `5`, admits no perfect matching, has adjacency spectral radius
strictly exceeding `(G0Graph 5 1).adjSpectralRadius`, is maximum-matching-covered, and is not
isomorphic to `G0Graph 5 1`. -/
theorem theorem_1_odd_pos_witness :
    let V := Fin 1 ⊕ (Fin (5 - 1 - 2 * 1 + 1) ⊕ Σ _ : Fin (1 + 1 - 1), Fin 1)
    let G := HbGraph 5 1 1
    Odd 5 ∧ Fintype.card V = 5 ∧ G.Connected ∧ (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      (G0Graph 5 1).adjSpectralRadius < G.adjSpectralRadius ∧
      G.IsMaximumMatchingCovered ∧ ¬ Nonempty (G ≃g G0Graph 5 1) := by
  obtain ⟨hcard, hconn, hmatch, hlt, hcov, hniso⟩ := theorem_main_case1_pos_witness
  exact ⟨⟨2, rfl⟩, hcard, hconn,
    not_exists_isPerfectMatching_of_matchingNumber_le (by decide) (by decide) hcard hmatch,
    hlt, hcov, hniso⟩

/-- Joint non-vacuity witness for the odd-order exceptional case of `theorem_1`: at `n = 5`,
`G0Graph 5 1` is connected of order `5`, admits no perfect matching, and fails to be
maximum-matching-covered. -/
theorem theorem_1_odd_exc_witness :
    let V := Fin ((5 - 1) / 2) ⊕ Fin ((5 + 1) / 2)
    let G := G0Graph 5 1
    Odd 5 ∧ Fintype.card V = 5 ∧ G.Connected ∧ (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      (G0Graph 5 1).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ¬ G.IsMaximumMatchingCovered := by
  obtain ⟨hcard, hconn, hmatch, hle, hncov⟩ := theorem_main_case1_exc_witness
  exact ⟨⟨2, rfl⟩, hcard, hconn,
    not_exists_isPerfectMatching_of_matchingNumber_le (by decide) (by decide) hcard hmatch,
    hle, hncov⟩

end NonVacuityWitnesses

end Papers.arxiv_2606_06157
