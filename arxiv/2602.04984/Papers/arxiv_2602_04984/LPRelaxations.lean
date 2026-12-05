module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04984.ExtendedFormulation

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Strength of LP Relaxations

Formalizes Section 2.2 of Ciccarelli, Furini, Hojny, and Lübbecke
(`arXiv:2602.04984v2`):

- **LP relaxations:** `IsNatLPFeasible` / `lpValNat` (`\ILPnatLP`), `IsE1LPFeasible` /
  `lpValE1Max` / `lpValE1Min` (`\oldBPLP`), and `IsE2LPFeasible` / `lpValE2` (`\zigbaseLP`), with
  explicit `Nonempty` and `BddBelow`/`BddAbove` guarantees.
- **Lemma 2:** `lem_auxstrength`.
- **Proposition 1 (`\lpvalnat ≤ \lpvalzig`):** `natLPFeasible_of_e2LPFeasible` and
  `lpValNat_le_lpValE2`.
- **Proposition 2 (`\lpvalbp ≤ \lpvalzig`):** `e1LPFeasible_of_e2LPFeasible`,
  `lpValE1Min_le_lpValE2`, and `lpValE1Min_allCliques_eq_lpValE2`.
- **Theorem 3:** `thm_strength`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_04984

section LPRelaxationStrength

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### LP relaxations of `\ILPnat`, `\oldBP`, and `\zigbase` -/

/-- LP relaxation of `\ILPnat` (`\ILPnatLP`). -/
def IsNatLPFeasible (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
  ∀ F ∈ spanningForests G,
    (k : ℝ) - (Fintype.card V : ℝ) + (F.card : ℝ) ≤
      ∑ v : V, ((forestDeg F v : ℝ) - 1) * x v

/-- Optimal objective value `\lpvalnat` of `\ILPnatLP`. -/
noncomputable def lpValNat (G : SimpleGraph V) (c : V → ℝ) (k : ℕ) : ℝ :=
  sInf ((fun x : V → ℝ ↦ ∑ v : V, c v * x v) '' {x | IsNatLPFeasible G k x})

/-- LP relaxation of `\oldBP` (`\oldBPLP`) with clique family `C'`. -/
def IsE1LPFeasible (C' : Finset (Finset V)) (k : ℕ) (lam : Finset V → ℝ) : Prop :=
  lam ∅ = 0 ∧
  (∀ S ∈ nonemptySubsets V, 0 ≤ lam S ∧ lam S ≤ 1) ∧
  (∑ S ∈ nonemptySubsets V, lam S = k) ∧
  (∀ v : V, ∑ S ∈ vertexSubsets v, lam S ≤ 1) ∧
  (∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1)

lemma isE1LPFeasible_of_nonneg {C' : Finset (Finset V)} {k : ℕ} {lam : Finset V → ℝ}
    (h0 : lam ∅ = 0) (hnn : ∀ S ∈ nonemptySubsets V, 0 ≤ lam S)
    (hcard : ∑ S ∈ nonemptySubsets V, lam S = k)
    (hv : ∀ v : V, ∑ S ∈ vertexSubsets v, lam S ≤ 1)
    (hC : ∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1) :
    IsE1LPFeasible C' k lam := by
  refine ⟨h0, fun S hS ↦ ⟨hnn S hS, ?_⟩, hcard, hv, hC⟩
  obtain ⟨v, hvS⟩ := mem_nonemptySubsets_iff.mp hS
  have hle : lam S ≤ ∑ T ∈ vertexSubsets v, lam T :=
    Finset.single_le_sum (fun T hTv ↦
      hnn T (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hTv⟩))
      (mem_vertexSubsets_iff.mpr hvS)
  exact hle.trans (hv v)

/-- Maximum retained-weight LP value of `\oldBPLP`. -/
noncomputable def lpValE1Max (C' : Finset (Finset V)) (c : V → ℝ) (k : ℕ) : ℝ :=
  sSup (extendedE1Obj c '' {lam | IsE1LPFeasible C' k lam})

/-- Equivalent cut-cost minimization LP value `\lpvalbp` of `\oldBPLP`. -/
noncomputable def lpValE1Min (C' : Finset (Finset V)) (c : V → ℝ) (k : ℕ) : ℝ :=
  sInf ((fun lam : Finset V → ℝ ↦ (∑ v : V, c v) - extendedE1Obj c lam) ''
    {lam | IsE1LPFeasible C' k lam})

/-- LP relaxation of `\zigbase` (`\zigbaseLP`). -/
def IsE2LPFeasible (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) (lam : Finset V → ℝ) : Prop :=
  lam ∅ = 0 ∧
  (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
  (∀ S ∈ nonemptySubsets V, 0 ≤ lam S ∧ lam S ≤ 1) ∧
  (∑ S ∈ nonemptySubsets V, lam S = k) ∧
  (∀ v : V, ∑ S ∈ vertexSubsets v, lam S + x v = 1) ∧
  (∀ C ∈ allCliques G, ∑ S ∈ intersectingSubsets C, lam S ≤ 1)

lemma isE2LPFeasible_of_nonneg {G : SimpleGraph V} {k : ℕ} {x : V → ℝ} {lam : Finset V → ℝ}
    (h0 : lam ∅ = 0) (hxnn : ∀ v : V, 0 ≤ x v)
    (hlnn : ∀ S ∈ nonemptySubsets V, 0 ≤ lam S)
    (hcard : ∑ S ∈ nonemptySubsets V, lam S = k)
    (hv : ∀ v : V, ∑ S ∈ vertexSubsets v, lam S + x v = 1)
    (hC : ∀ C ∈ allCliques G, ∑ S ∈ intersectingSubsets C, lam S ≤ 1) :
    IsE2LPFeasible G k x lam := by
  have hv_le : ∀ v : V, ∑ S ∈ vertexSubsets v, lam S ≤ 1 := fun v ↦ by
    have h1 := hv v
    have h2 := hxnn v
    linarith
  refine ⟨h0, fun v ↦ ⟨hxnn v, ?_⟩, fun S hS ↦ ⟨hlnn S hS, ?_⟩, hcard, hv, hC⟩
  · have hpos : 0 ≤ ∑ S ∈ vertexSubsets v, lam S :=
      Finset.sum_nonneg fun S hSv ↦
        hlnn S (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hSv⟩)
    linarith [hv v]
  · obtain ⟨v, hvS⟩ := mem_nonemptySubsets_iff.mp hS
    have hle : lam S ≤ ∑ T ∈ vertexSubsets v, lam T :=
      Finset.single_le_sum (fun T hTv ↦
        hlnn T (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hTv⟩))
        (mem_vertexSubsets_iff.mpr hvS)
    exact hle.trans (hv_le v)

/-- Optimal objective value `\lpvalzig` of `\zigbaseLP`. -/
noncomputable def lpValE2 (G : SimpleGraph V) (c : V → ℝ) (k : ℕ) : ℝ :=
  sInf ((fun p : (V → ℝ) × (Finset V → ℝ) ↦ ∑ v : V, c v * p.1 v) ''
    {p | IsE2LPFeasible G k p.1 p.2})

lemma natLP_bddBelow {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} :
    BddBelow ((fun x : V → ℝ ↦ ∑ v : V, c v * x v) '' {x | IsNatLPFeasible G k x}) := by
  refine ⟨∑ v : V, (-|c v|), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have h1 := hx.1 v
  have hle : c v * x v ≥ -|c v| := by
    have hab := neg_le_self (abs_nonneg (c v))
    rcases le_total 0 (c v) with hc | hc
    · have h0 : 0 ≤ c v * x v := mul_nonneg hc h1.1
      have ha : -|c v| ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
      linarith
    · rw [abs_of_nonpos hc, neg_neg]
      have hmul : c v * 1 ≤ c v * x v := mul_le_mul_of_nonpos_left h1.2 hc
      linarith
  exact hle

lemma natLP_nonempty_of_feasible {G : SimpleGraph V} {k : ℕ}
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    {x : V → ℝ | IsNatLPFeasible G k x}.Nonempty := by
  obtain ⟨V₀, hcut⟩ := hfeas
  let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
  have hx01 : ∀ v, x v = 0 ∨ x v = 1 := fun v ↦ by dsimp [x]; split_ifs <;> simp
  have hnat := (naturalSol_equiv_kVCP (fun _ : V ↦ (0 : ℝ))).2.1 V₀ hcut
  exact ⟨x, fun v ↦ by rcases hx01 v with h | h <;> simp [h], hnat.1.2⟩

lemma e1LP_bddAbove {C' : Finset (Finset V)} (c : V → ℝ) {k : ℕ} :
    BddAbove (extendedE1Obj c '' {lam | IsE1LPFeasible C' k lam}) := by
  refine ⟨∑ S ∈ nonemptySubsets V, ∑ v ∈ S, |c v|, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  rw [extendedE1Obj_def]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hl := hlam.2.1 S hS
  have hle1 : ∑ v ∈ S, c v ≤ ∑ v ∈ S, |c v| := Finset.sum_le_sum fun v _ ↦ le_abs_self (c v)
  have hle2 : 0 ≤ ∑ v ∈ S, |c v| := Finset.sum_nonneg fun v _ ↦ abs_nonneg (c v)
  have hmul : (∑ v ∈ S, c v) * lam S ≤ (∑ v ∈ S, |c v|) * lam S :=
    mul_le_mul_of_nonneg_right hle1 hl.1
  have hmul2 : (∑ v ∈ S, |c v|) * lam S ≤ ∑ v ∈ S, |c v| := by
    calc (∑ v ∈ S, |c v|) * lam S ≤ (∑ v ∈ S, |c v|) * 1 := mul_le_mul_of_nonneg_left hl.2 hle2
      _ = ∑ v ∈ S, |c v| := mul_one _
  exact hmul.trans hmul2

lemma e1LP_min_bddBelow {C' : Finset (Finset V)} (c : V → ℝ) {k : ℕ} :
    BddBelow ((fun lam : Finset V → ℝ ↦ (∑ v : V, c v) - extendedE1Obj c lam) ''
      {lam | IsE1LPFeasible C' k lam}) := by
  obtain ⟨M, hM⟩ := e1LP_bddAbove (C' := C') c (k := k)
  refine ⟨(∑ v : V, c v) - M, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  linarith [hM ⟨lam, hlam, rfl⟩]

lemma e1LP_nonempty_of_feasible {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') {k : ℕ} (hk : 1 ≤ k)
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    {lam : Finset V → ℝ | IsE1LPFeasible C' k lam}.Nonempty := by
  obtain ⟨V₀, hcut⟩ := hfeas
  obtain ⟨lam, hE1, _⟩ := (extendedE1_feasible_iff hC' hk V₀).mp hcut
  exact ⟨lam, isE1LPFeasible_of_nonneg hE1.1 (fun S hS ↦ by
    rcases hE1.2.1 S hS with h | h <;> linarith) hE1.2.2.1 hE1.2.2.2.1 hE1.2.2.2.2⟩

lemma e2LP_bddBelow {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} :
    BddBelow ((fun p : (V → ℝ) × (Finset V → ℝ) ↦ ∑ v : V, c v * p.1 v) ''
      {p | IsE2LPFeasible G k p.1 p.2}) := by
  refine ⟨∑ v : V, (-|c v|), ?_⟩
  rintro _ ⟨⟨x, lam⟩, hfeas, rfl⟩
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have h1 := hfeas.2.1 v
  rcases le_total 0 (c v) with hc | hc
  · have h0 : 0 ≤ c v * x v := mul_nonneg hc h1.1
    have ha : -|c v| ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
    linarith
  · rw [abs_of_nonpos hc, neg_neg]
    have hmul : c v * 1 ≤ c v * x v := mul_le_mul_of_nonpos_left h1.2 hc
    linarith

lemma e2LP_nonempty_of_feasible {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    {p : (V → ℝ) × (Finset V → ℝ) | IsE2LPFeasible G k p.1 p.2}.Nonempty := by
  obtain ⟨V₀, hcut⟩ := hfeas
  let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
  have hx01 : ∀ v, x v = 0 ∨ x v = 1 := fun v ↦ by dsimp [x]; split_ifs <;> simp
  have hV₀ : Finset.univ.filter (fun v ↦ x v = 1) = V₀ := by ext v; simp [x]
  obtain ⟨lam, hzig⟩ := (zigBaseCont_iff_isKVertexCut hk).mpr ⟨hx01, hV₀ ▸ hcut⟩
  exact ⟨(x, lam), isE2LPFeasible_of_nonneg hzig.1
    (fun v ↦ by rcases hx01 v with h | h <;> linarith) hzig.2.2.1
    hzig.2.2.2.1 hzig.2.2.2.2.1 hzig.2.2.2.2.2⟩

/-- Identity relating `lpValE1Min` and `lpValE1Max` whenever `\oldBPLP` is feasible. -/
theorem lpValE1Min_eq_sub_lpValE1Max {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    lpValE1Min C' c k = (∑ v : V, c v) - lpValE1Max C' c k := by
  obtain ⟨lam₀, hlam₀⟩ := e1LP_nonempty_of_feasible hC' hk hfeas
  have hneMax : (extendedE1Obj c '' {lam | IsE1LPFeasible C' k lam}).Nonempty :=
    ⟨extendedE1Obj c lam₀, lam₀, hlam₀, rfl⟩
  have hneMin : ((fun lam : Finset V → ℝ ↦ (∑ v : V, c v) - extendedE1Obj c lam) ''
      {lam | IsE1LPFeasible C' k lam}).Nonempty :=
    ⟨_, lam₀, hlam₀, rfl⟩
  rw [lpValE1Min, lpValE1Max]
  apply le_antisymm
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine csSup_le hneMax ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hmem : (∑ v : V, c v) - extendedE1Obj c lam ∈
        ((fun l : Finset V → ℝ ↦ (∑ v : V, c v) - extendedE1Obj c l) ''
          {l | IsE1LPFeasible C' k l}) := ⟨lam, hlam, rfl⟩
    linarith [csInf_le (e1LP_min_bddBelow (C' := C') c (k := k)) hmem]
  · refine le_csInf hneMin ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hmem : extendedE1Obj c lam ∈
        (extendedE1Obj c '' {l | IsE1LPFeasible C' k l}) := ⟨lam, hlam, rfl⟩
    linarith [le_csSup (e1LP_bddAbove (C' := C') c (k := k)) hmem]

/-! ### Lemma 2, Propositions 1–2, and Theorem 3 -/

private lemma forest_edges_subset_card_le_sub_one {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : F ∈ spanningForests G) {S : Finset V} (hS : S ∈ nonemptySubsets V) :
    (F.filter fun e ↦ e.toFinset ⊆ S).card ≤ S.card - 1 := by
  let F_S := F.filter fun e ↦ e.toFinset ⊆ S
  classical
  obtain ⟨hFG, hFA⟩ := mem_spanningForests_iff.mp hF
  let fS : Sym2 ↑(S : Set V) → Sym2 V := Sym2.map Subtype.val
  have hfSinj : Function.Injective fS := Sym2.map.injective Subtype.coe_injective
  let B_S : Finset (Sym2 ↑(S : Set V)) := Finset.univ.filter fun e ↦ fS e ∈ F_S
  have hB_S_image : B_S.image fS = F_S := by
    ext e
    simp only [Finset.mem_image, B_S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e', he', rfl⟩; exact he'
    · intro he
      have heS := (Finset.mem_filter.mp he).2
      induction e using Sym2.inductionOn with | _ u v =>
        exact ⟨s(⟨u, heS (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))⟩,
          ⟨v, heS (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))⟩), he, rfl⟩
  have hB_S_card : B_S.card = F_S.card := by
    rw [← hB_S_image, Finset.card_image_of_injective _ hfSinj]
  have hB_S_sub : (B_S : Set (Sym2 ↑(S : Set V))) ⊆ (⊤ : SimpleGraph ↑(S : Set V)).edgeSet := by
    intro e he
    have hfS_mem : fS e ∈ F_S := (Finset.mem_filter.mp he).2
    have heG : fS e ∈ G.edgeSet := hFG (Finset.mem_filter.mp hfS_mem).1
    have hnd : ¬ (fS e).IsDiag := G.not_isDiag_of_mem_edgeSet heG
    induction e using Sym2.inductionOn with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      intro hab
      apply hnd
      rw [hab]
      exact Sym2.mk_isDiag_iff.mpr rfl
  have hB_S_acyc : (SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V)))).IsAcyclic := by
    let hom : SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V))) →g
        SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) :=
      ⟨Subtype.val, fun {a b} hab ↦ by
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hab.1).2).1,
          fun heq ↦ hab.2 (Subtype.ext heq)⟩⟩
    exact hFA.comap hom Subtype.coe_injective
  have hrankS := (⊤ : SimpleGraph ↑(S : Set V)).card_add_card_connectedComponent_of_subset_edgeSet
    hB_S_sub hB_S_acyc
  have hnonemptyS : Nonempty
      (SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V)))).ConnectedComponent :=
    let ⟨v, hv⟩ := mem_nonemptySubsets_iff.mp hS
    ⟨(SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V)))).connectedComponentMk ⟨v, hv⟩⟩
  have hcard_comp_pos : 1 ≤ Nat.card
      (SimpleGraph.fromEdgeSet (B_S : Set (Sym2 ↑(S : Set V)))).ConnectedComponent :=
    Nat.card_pos
  have hcardS_eq : Nat.card ↑(S : Set V) = S.card := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe S
  rw [hB_S_card, hcardS_eq] at hrankS
  exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hcard_comp_pos F_S.card).trans_eq hrankS)

private lemma sum_vertexSubsets_card_eq {f : Finset V → ℝ} :
    ∑ v : V, ∑ S ∈ vertexSubsets v, f S = ∑ S ∈ nonemptySubsets V, (S.card : ℝ) * f S := by
  calc ∑ v : V, ∑ S ∈ vertexSubsets v, f S
      = ∑ v : V, ∑ S ∈ nonemptySubsets V, if v ∈ S then f S else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [vertexSubsets_def, Finset.sum_filter]
    _ = ∑ S ∈ nonemptySubsets V, ∑ v : V, if v ∈ S then f S else 0 := Finset.sum_comm
    _ = ∑ S ∈ nonemptySubsets V, ∑ _v ∈ S, f S := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
    _ = ∑ S ∈ nonemptySubsets V, (S.card : ℝ) * f S := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Lemma 2:** for any forest `F ∈ ℱ_G` and feasible `(x, lam)` of
`\zigbaseLP`, `∑_{e ∈ F} ∑_{S ∈ 𝒮^⊆(e)} lam S ≤ |V| - ∑ x_v - k`. -/
theorem lem_auxstrength {G : SimpleGraph V} {F : Finset (Sym2 V)} (hF : F ∈ spanningForests G)
    {k : ℕ} {x : V → ℝ} {lam : Finset V → ℝ} (hfeas : IsE2LPFeasible G k x lam) :
    ∑ e ∈ F, ∑ S ∈ edgeSupersetSubsets e, lam S ≤
      (Fintype.card V : ℝ) - ∑ v : V, x v - (k : ℝ) := by
  have hswap : ∑ e ∈ F, ∑ S ∈ edgeSupersetSubsets e, lam S =
      ∑ S ∈ nonemptySubsets V, ((F.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) * lam S := by
    calc ∑ e ∈ F, ∑ S ∈ edgeSupersetSubsets e, lam S
        = ∑ e ∈ F, ∑ S ∈ nonemptySubsets V, if e.toFinset ⊆ S then lam S else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [edgeSupersetSubsets_def, Finset.sum_filter]
      _ = ∑ S ∈ nonemptySubsets V, ∑ e ∈ F, if e.toFinset ⊆ S then lam S else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ nonemptySubsets V, ∑ _e ∈ F.filter (fun e ↦ e.toFinset ⊆ S), lam S := by
          refine Finset.sum_congr rfl fun S _ ↦ by rw [← Finset.sum_filter]
      _ = ∑ S ∈ nonemptySubsets V, ((F.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) * lam S := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
  have hle : ∑ S ∈ nonemptySubsets V, ((F.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) * lam S ≤
      ∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * lam S := by
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hcard_le : ((F.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) ≤ (S.card : ℝ) - 1 := by
      have h1 : 1 ≤ S.card := (mem_nonemptySubsets_iff.mp hS).card_pos
      have hcast : ((F.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast forest_edges_subset_card_le_sub_one hF hS
      rwa [Nat.cast_sub h1, Nat.cast_one] at hcast
    exact mul_le_mul_of_nonneg_right hcard_le (hfeas.2.2.1 S hS).1
  have hid : ∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * lam S =
      (Fintype.card V : ℝ) - ∑ v : V, x v - (k : ℝ) := by
    have hsplit : ∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * lam S =
        ∑ S ∈ nonemptySubsets V, (S.card : ℝ) * lam S - ∑ S ∈ nonemptySubsets V, lam S := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul]
    have hsum_v : ∑ v : V, ∑ S ∈ vertexSubsets v, lam S = (Fintype.card V : ℝ) - ∑ v : V, x v := by
      have h1 := Finset.sum_congr rfl fun v (_ : v ∈ (Finset.univ : Finset V)) ↦
        hfeas.2.2.2.2.1 v
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
      linarith
    rw [hsplit, ← sum_vertexSubsets_card_eq, hsum_v, hfeas.2.2.2.1]
  linarith

/-- Proposition 1 (feasibility transfer): for any feasible `(x, lam)` of `\zigbaseLP`, `x` is
feasible for `\ILPnatLP`. -/
theorem natLPFeasible_of_e2LPFeasible {G : SimpleGraph V} {k : ℕ} {x : V → ℝ} {lam : Finset V → ℝ}
    (hfeas : IsE2LPFeasible G k x lam) : IsNatLPFeasible G k x := by
  refine ⟨hfeas.2.1, fun F hF ↦ ?_⟩
  obtain ⟨hFG, _⟩ := mem_spanningForests_iff.mp hF
  have hdj : Disjoint (F : Set (Sym2 V)) Sym2.diagSet :=
    Set.disjoint_left.mpr fun e he ↦ G.not_isDiag_of_mem_edgeSet (hFG he)
  have hE : ∀ ⦃u v : V⦄, G.Adj u v → ∑ S ∈ edgeSubsets s(u, v), lam S ≤ 1 := fun u v huv ↦ by
    have hcl : ({u, v} : Finset V) ∈ allCliques G := by
      rw [mem_allCliques_iff]
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact huv
      · exact huv.symm
      · exact (hab rfl).elim
    simpa [edgeSubsets_symm_eq] using hfeas.2.2.2.2.2 {u, v} hcl
  have hdual := singleLevel_dual_redundant hfeas.2.2.2.2.1 hE
  have hsum : (F.card : ℝ) ≤
      ∑ e ∈ F, (∑ S ∈ edgeSupersetSubsets e, lam S + ∑ w ∈ e.toFinset, x w) := by
    calc (F.card : ℝ) = ∑ _e ∈ F, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun e he ↦ hdual e (mem_graphEdges_iff.mpr (hFG he))
  rw [Finset.sum_add_distrib, ← sum_forestDeg_mul F hdj x] at hsum
  have haux := lem_auxstrength hF hfeas
  have hdeg_split : ∑ v : V, ((forestDeg F v : ℝ) - 1) * x v =
      (∑ v : V, (forestDeg F v : ℝ) * x v) - ∑ v : V, x v := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul]
  linarith

/-- **Proposition 1 (`\lpvalnat ≤ \lpvalzig`):** whenever `k`-VCP is feasible (`1 ≤ k`), the LP
relaxation of `\zigbase` is at least as tight as the LP relaxation of `\ILPnat`. -/
theorem lpValNat_le_lpValE2 {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    lpValNat G c k ≤ lpValE2 G c k := by
  obtain ⟨p₀, hp₀⟩ := e2LP_nonempty_of_feasible (G := G) hk hfeas
  have hne2 : ((fun p : (V → ℝ) × (Finset V → ℝ) ↦ ∑ v : V, c v * p.1 v) ''
      {p | IsE2LPFeasible G k p.1 p.2}).Nonempty := ⟨_, p₀, hp₀, rfl⟩
  rw [lpValE2]
  refine le_csInf hne2 ?_
  rintro _ ⟨⟨x, lam⟩, hsol, rfl⟩
  exact csInf_le (natLP_bddBelow (G := G) c)
    ⟨x, natLPFeasible_of_e2LPFeasible hsol, rfl⟩

/-- Proposition 2 (feasibility and objective transfer): for any `(x, lam)` feasible for `\zigbaseLP`
and any clique family `C' ⊆ 𝒞`, `lam` is feasible for `\oldBPLP` with the complementary
objective identity `(∑ v, c v) - extendedE1Obj c lam = ∑ v, c v * x v`. -/
theorem e1LPFeasible_of_e2LPFeasible {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : ∀ C ∈ C', G.IsClique (C : Set V)) (c : V → ℝ) {k : ℕ} {x : V → ℝ} {lam : Finset V → ℝ}
    (hfeas : IsE2LPFeasible G k x lam) :
    IsE1LPFeasible C' k lam ∧ (∑ v : V, c v) - extendedE1Obj c lam = ∑ v : V, c v * x v := by
  have hv_le : ∀ v : V, ∑ S ∈ vertexSubsets v, lam S ≤ 1 := fun v ↦ by
    linarith [hfeas.2.1 v, hfeas.2.2.2.2.1 v]
  have hE1 : IsE1LPFeasible C' k lam :=
    ⟨hfeas.1, hfeas.2.2.1, hfeas.2.2.2.1, hv_le,
      fun C hC ↦ hfeas.2.2.2.2.2 C (mem_allCliques_iff.mpr (hC' C hC))⟩
  have hobj : (∑ v : V, c v) - extendedE1Obj c lam = ∑ v : V, c v * x v := by
    have hx_sub : ∀ v : V, c v * x v = c v - c v * ∑ S ∈ vertexSubsets v, lam S := fun v ↦ by
      linarith [hfeas.2.2.2.2.1 v, show c v * (∑ S ∈ vertexSubsets v, lam S + x v) = c v by
        rw [hfeas.2.2.2.2.1 v, mul_one]]
    have hsum_swap : ∑ v : V, c v * ∑ S ∈ vertexSubsets v, lam S = extendedE1Obj c lam := by
      calc ∑ v : V, c v * ∑ S ∈ vertexSubsets v, lam S
          = ∑ v : V, ∑ S ∈ vertexSubsets v, c v * lam S :=
            Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
        _ = ∑ v : V, ∑ S ∈ nonemptySubsets V, if v ∈ S then c v * lam S else 0 :=
            Finset.sum_congr rfl fun v _ ↦ by rw [vertexSubsets_def, Finset.sum_filter]
        _ = ∑ S ∈ nonemptySubsets V, ∑ v : V, if v ∈ S then c v * lam S else 0 := Finset.sum_comm
        _ = ∑ S ∈ nonemptySubsets V, ∑ v ∈ S, c v * lam S := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_filter]
            exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
        _ = extendedE1Obj c lam := by
            rw [extendedE1Obj_def]
            refine Finset.sum_congr rfl fun S _ ↦ (Finset.sum_mul _ _ _).symm
    calc (∑ v : V, c v) - extendedE1Obj c lam
        = (∑ v : V, c v) - ∑ v : V, c v * ∑ S ∈ vertexSubsets v, lam S := by rw [hsum_swap]
      _ = ∑ v : V, (c v - c v * ∑ S ∈ vertexSubsets v, lam S) := by rw [Finset.sum_sub_distrib]
      _ = ∑ v : V, c v * x v := Finset.sum_congr rfl fun v _ ↦ (hx_sub v).symm
  exact ⟨hE1, hobj⟩

/-- **Proposition 2 (part 1, `\lpvalbp ≤ \lpvalzig`):** whenever `k`-VCP is feasible (`1 ≤ k`) and
`C' ⊆ 𝒞`, `\lpvalbp` is bounded above by `\lpvalzig`. -/
theorem lpValE1Min_le_lpValE2 {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : ∀ C ∈ C', G.IsClique (C : Set V)) (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    lpValE1Min C' c k ≤ lpValE2 G c k := by
  obtain ⟨p₀, hp₀⟩ := e2LP_nonempty_of_feasible (G := G) hk hfeas
  have hne2 : ((fun p : (V → ℝ) × (Finset V → ℝ) ↦ ∑ v : V, c v * p.1 v) ''
      {p | IsE2LPFeasible G k p.1 p.2}).Nonempty := ⟨_, p₀, hp₀, rfl⟩
  rw [lpValE2]
  refine le_csInf hne2 ?_
  rintro _ ⟨⟨x, lam⟩, hsol, rfl⟩
  obtain ⟨hE1, hobj⟩ := e1LPFeasible_of_e2LPFeasible hC' c hsol
  dsimp only at hE1 hobj ⊢
  rw [← hobj]
  exact csInf_le (e1LP_min_bddBelow (C' := C') c) ⟨lam, hE1, rfl⟩

/-- **Proposition 2 (part 2, equality when `C' = 𝒞`):** when `\oldBP` uses all cliques
`allCliques G`, `\lpvalbp(G, c, k) = \lpvalzig(G, c, k)`. -/
theorem lpValE1Min_allCliques_eq_lpValE2 {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    lpValE1Min (allCliques G) c k = lpValE2 G c k := by
  apply le_antisymm
  · exact lpValE1Min_le_lpValE2 (fun C hC ↦ mem_allCliques_iff.mp hC) c hk hfeas
  · obtain ⟨lam₀, hlam₀⟩ := e1LP_nonempty_of_feasible (isEdgeCoveringCliques_allCliques G) hk hfeas
    have hne1 : ((fun lam : Finset V → ℝ ↦ (∑ v : V, c v) - extendedE1Obj c lam) ''
        {lam | IsE1LPFeasible (allCliques G) k lam}).Nonempty := ⟨_, lam₀, hlam₀, rfl⟩
    rw [lpValE1Min]
    refine le_csInf hne1 ?_
    rintro _ ⟨lam, hE1, rfl⟩
    let x : V → ℝ := fun v ↦ 1 - ∑ S ∈ vertexSubsets v, lam S
    have hE2 : IsE2LPFeasible G k x lam := by
      refine isE2LPFeasible_of_nonneg hE1.1 (fun v ↦ ?_) (fun S hS ↦ (hE1.2.1 S hS).1)
        hE1.2.2.1 (fun v ↦ by dsimp [x]; ring) hE1.2.2.2.2
      dsimp [x]; linarith [hE1.2.2.2.1 v]
    have hobj := (e1LPFeasible_of_e2LPFeasible
      (fun C hC ↦ mem_allCliques_iff.mp hC) c hE2).2
    dsimp only at hobj ⊢
    rw [hobj]
    exact csInf_le (e2LP_bddBelow (G := G) c) ⟨(x, lam), hE2, rfl⟩

/-- **Theorem 3:** whenever `k`-VCP is feasible (`1 ≤ k`) and `C'` is an
edge-covering family of cliques, `\lpvalnat ≤ \lpvalzig` and `\lpvalbp ≤ \lpvalzig`. -/
theorem thm_strength {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    lpValNat G c k ≤ lpValE2 G c k ∧ lpValE1Min C' c k ≤ lpValE2 G c k :=
  ⟨lpValNat_le_lpValE2 c hk hfeas, lpValE1Min_le_lpValE2 hC'.1 c hk hfeas⟩

end LPRelaxationStrength

end Papers.arxiv_2602_04984
