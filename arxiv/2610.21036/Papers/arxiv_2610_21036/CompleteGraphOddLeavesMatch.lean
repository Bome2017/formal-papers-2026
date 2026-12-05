module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.CompleteGraphOddLeavesCyc
public import Papers.arxiv_2610_21036.CompleteGraphOddLeavesStar

import Mathlib.Tactic.FinCases

/-!
# Matching Partition for Construction I (`arXiv:2610.21036`)

Top-level matching-partition context, `1`-factorization family `oddM`, and palette adjacency
characterization lemmas for Construction I (`\label{c-odd-leaves}`, Section 3.3) of Jiangxu Kong,
"Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), formalized under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2610_21036

section OddLeavesMatch

private def oddACMap (h : ℕ) : OddCycDom h → OddVert h
  | .z => .b | .x => .x | .L i => .inA i | .O j => .inB j | .C k => .inC k

private def oddBCMap (h : ℕ) : OddCycDom h → OddVert h
  | .z => .a | .x => .x | .L j => .inB j | .O i => .inA i | .C k => .inC k

private def oddSAMap (h : ℕ) : OddStarDom h → OddVert h
  | .z₀ => .b | .z₁ => .c | .z₂ => .x | .L i => .inA i | .C k => .inC k

private def oddSBMap (h : ℕ) : OddStarDom h → OddVert h
  | .z₀ => .a | .z₁ => .c | .z₂ => .x | .L j => .inB j | .C k => .inC k

private def oddιAC (h : ℕ) : OddCycDom h ↪ OddVert h :=
  ⟨oddACMap h, fun d₁ d₂ h' ↦ by cases d₁ <;> cases d₂ <;> cases h' <;> rfl⟩

private def oddιBC (h : ℕ) : OddCycDom h ↪ OddVert h :=
  ⟨oddBCMap h, fun d₁ d₂ h' ↦ by cases d₁ <;> cases d₂ <;> cases h' <;> rfl⟩

private def oddιSA (h : ℕ) : OddStarDom h ↪ OddVert h :=
  ⟨oddSAMap h, fun d₁ d₂ h' ↦ by cases d₁ <;> cases d₂ <;> cases h' <;> rfl⟩

private def oddιSB (h : ℕ) : OddStarDom h ↪ OddVert h :=
  ⟨oddSBMap h, fun d₁ d₂ h' ↦ by cases d₁ <;> cases d₂ <;> cases h' <;> rfl⟩

private lemma oddιAC_apply (h : ℕ) (d : OddCycDom h) : oddιAC h d = oddACMap h d := rfl
private lemma oddιBC_apply (h : ℕ) (d : OddCycDom h) : oddιBC h d = oddBCMap h d := rfl
private lemma oddιSA_apply (h : ℕ) (d : OddStarDom h) : oddιSA h d = oddSAMap h d := rfl
private lemma oddιSB_apply (h : ℕ) (d : OddStarDom h) : oddιSB h d = oddSBMap h d := rfl

/-- Bundled matching-partition context for Construction I (`2 ≤ h`), storing the balanced
extension (`S_C`), cyclic replaced bipartite `1`-factorizations (`P_AC`, `P_BC`), rainbow-star
modifications (`S_A`, `S_B`), and switched bipartite `1`-factorization (`M_sw`). -/
structure OddLeavesCtx (h : ℕ) (hh : 2 ≤ h) where
  /-- First half-partition of the `C`-leaf index set `Fin (2 * h)`. -/
  C₀ : Finset (Fin (2 * h))
  /-- Second half-partition of the `C`-leaf index set `Fin (2 * h)`. -/
  C₁ : Finset (Fin (2 * h))
  /-- Subset of `A`-leaf indices matched by `P_BC` via `.O`. -/
  A' : Finset (Fin (2 * h - 1))
  /-- Subset of `B`-leaf indices matched by `P_AC` via `.O`. -/
  B' : Finset (Fin (2 * h - 1))
  /-- Involution family for the balanced extension `S_C`. -/
  σSC : Fin (2 * h) → OddVert h → OddVert h
  hC_disj : Disjoint C₀ C₁
  hC_union : C₀ ∪ C₁ = Finset.univ
  hσSC_invol : ∀ t, Function.Involutive (σSC t)
  hσSC_disj : ∀ t₁ t₂ p q, p ≠ q → σSC t₁ p = q → σSC t₂ p = q → t₁ = t₂
  hσSC_covC : ∀ t k, σSC t (.inC k) ≠ .inC k
  hσSC_mem : ∀ t p q, p ≠ q → σSC t p = q →
    (∃ k₁ k₂, k₁ ≠ k₂ ∧ s(p, q) = s(.inC k₁, .inC k₂)) ∨ s(p, q) = s(.a, .b) ∨
    (∃ i, i ∉ A' ∧ s(p, q) = s(.a, .inA i)) ∨ (∃ j, j ∉ B' ∧ s(p, q) = s(.b, .inB j)) ∨
    (∃ k ∈ C₁, s(p, q) = s(.a, .inC k)) ∨ (∃ k ∈ C₀, s(p, q) = s(.b, .inC k))
  hcovSC_CC : ∀ k₁ k₂, k₁ ≠ k₂ → ∃ t, σSC t (.inC k₁) = .inC k₂
  hcovSC_ab : ∃ t, σSC t .a = .b
  hcovSC_aA : ∀ i, i ∉ A' → ∃ t, σSC t .a = .inA i
  hcovSC_bB : ∀ j, j ∉ B' → ∃ t, σSC t .b = .inB j
  hcovSC_aC₁ : ∀ k ∈ C₁, ∃ t, σSC t .a = .inC k
  hcovSC_bC₀ : ∀ k ∈ C₀, ∃ t, σSC t .b = .inC k
  /-- Involution family for the cyclic modified bipartite `1`-factorization `P_AC`. -/
  σAC : Fin (2 * h) → OddCycDom h → OddCycDom h
  hσAC_invol : ∀ t, Function.Involutive (σAC t)
  hσAC_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σAC t₁ d₁ = d₂ → σAC t₂ d₁ = d₂ → t₁ = t₂
  hσAC_covL : ∀ t i, σAC t (.L i) ≠ .L i
  hσAC_covC : ∀ t k, σAC t (.C k) ≠ .C k
  hσAC_mem : ∀ t d₁ d₂, d₁ ≠ d₂ → σAC t d₁ = d₂ →
    (∃ i k, s(d₁, d₂) = s(.L i, .C k)) ∨ (∃ k, k ∉ C₀ ∧ s(d₁, d₂) = s(.z, .C k)) ∨
    (∃ k ∈ C₀, s(d₁, d₂) = s(.x, .C k)) ∨ (∃ j ∈ B', s(d₁, d₂) = s(.z, .O j))
  hcovAC_LC : ∀ i k, ∃ t, σAC t (.L i) = .C k
  hcovAC_zC : ∀ k, k ∉ C₀ → ∃ t, σAC t .z = .C k
  hcovAC_xC : ∀ k ∈ C₀, ∃ t, σAC t .x = .C k
  hcovAC_zO : ∀ j ∈ B', ∃ t, σAC t .z = .O j
  /-- Involution family for the cyclic modified bipartite `1`-factorization `P_BC`. -/
  σBC : Fin (2 * h) → OddCycDom h → OddCycDom h
  hσBC_invol : ∀ t, Function.Involutive (σBC t)
  hσBC_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σBC t₁ d₁ = d₂ → σBC t₂ d₁ = d₂ → t₁ = t₂
  hσBC_covL : ∀ t i, σBC t (.L i) ≠ .L i
  hσBC_covC : ∀ t k, σBC t (.C k) ≠ .C k
  hσBC_mem : ∀ t d₁ d₂, d₁ ≠ d₂ → σBC t d₁ = d₂ →
    (∃ i k, s(d₁, d₂) = s(.L i, .C k)) ∨ (∃ k, k ∉ C₁ ∧ s(d₁, d₂) = s(.z, .C k)) ∨
    (∃ k ∈ C₁, s(d₁, d₂) = s(.x, .C k)) ∨ (∃ i ∈ A', s(d₁, d₂) = s(.z, .O i))
  hcovBC_LC : ∀ i k, ∃ t, σBC t (.L i) = .C k
  hcovBC_zC : ∀ k, k ∉ C₁ → ∃ t, σBC t .z = .C k
  hcovBC_xC : ∀ k ∈ C₁, ∃ t, σBC t .x = .C k
  hcovBC_zO : ∀ i ∈ A', ∃ t, σBC t .z = .O i
  /-- Isolated `A`-leaf matched to `.c` by the extra color `.pabLast`. -/
  aStar : Fin (2 * h - 1)
  /-- First half of `A`-leaves paired by `.pabLast` and linked to `.c` in `S_A`. -/
  U_A : Finset (Fin (2 * h - 1))
  /-- Second half of `A`-leaves paired by `.pabLast`, linked to `.x` in `S_A`, and switched in
  `M_sw`. -/
  V_A : Finset (Fin (2 * h - 1))
  /-- Bijection pairing `U_A` and `V_A` under the extra color `.pabLast`. -/
  m_A : U_A ≃ V_A
  /-- Involution family for the rainbow-star modification `S_A`. -/
  σSA : Fin (2 * h - 1) → OddStarDom h → OddStarDom h
  hUV_A_disj : Disjoint U_A V_A
  haU_A : aStar ∉ U_A
  haV_A : aStar ∉ V_A
  hUV_A_cov : ∀ i, i = aStar ∨ i ∈ U_A ∨ i ∈ V_A
  hσSA_invol : ∀ t, Function.Involutive (σSA t)
  hσSA_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σSA t₁ d₁ = d₂ → σSA t₂ d₁ = d₂ → t₁ = t₂
  hσSA_covL : ∀ t i, σSA t (.L i) ≠ .L i
  hσSA_mem : ∀ t d₁ d₂, d₁ ≠ d₂ → σSA t d₁ = d₂ →
    (∃ i, s(d₁, d₂) = s(.z₀, .L i)) ∨
    (∃ i j, i ≠ j ∧ s(d₁, d₂) = s(.L i, .L j) ∧ ∀ u' : U_A, s(i, j) ≠ s(u'.1, (m_A u').1)) ∨
    (∃ u' : U_A, s(d₁, d₂) = s(.z₁, .L u'.1)) ∨
    (∃ v' : V_A, s(d₁, d₂) = s(.z₂, .L v'.1)) ∨ (∃ k ∈ C₀, s(d₁, d₂) = s(.z₁, .C k))
  hcovSA_LL : ∀ i j, i ≠ j → (∀ u' : U_A, s(i, j) ≠ s(u'.1, (m_A u').1)) →
    ∃ t, σSA t (.L i) = .L j
  hcovSA_z₀L : ∀ i, ∃ t, σSA t .z₀ = .L i
  hcovSA_z₁U : ∀ u' : U_A, ∃ t, σSA t .z₁ = .L u'.1
  hcovSA_z₂V : ∀ v' : V_A, ∃ t, σSA t .z₂ = .L v'.1
  hcovSA_z₁C : ∀ k ∈ C₀, ∃ t, σSA t .z₁ = .C k
  /-- Isolated `B`-leaf matched to `.x` by the extra color `.pabLast`. -/
  bStar : Fin (2 * h - 1)
  /-- First half of `B`-leaves paired by `.pabLast`, linked to `.c` in `S_B`, and switched in
  `M_sw`. -/
  U_B : Finset (Fin (2 * h - 1))
  /-- Second half of `B`-leaves paired by `.pabLast` and linked to `.x` in `S_B`. -/
  V_B : Finset (Fin (2 * h - 1))
  /-- Bijection pairing `U_B` and `V_B` under the extra color `.pabLast`. -/
  m_B : U_B ≃ V_B
  /-- Involution family for the rainbow-star modification `S_B`. -/
  σSB : Fin (2 * h - 1) → OddStarDom h → OddStarDom h
  hUV_B_disj : Disjoint U_B V_B
  hbU_B : bStar ∉ U_B
  hbV_B : bStar ∉ V_B
  hUV_B_cov : ∀ i, i = bStar ∨ i ∈ U_B ∨ i ∈ V_B
  hσSB_invol : ∀ t, Function.Involutive (σSB t)
  hσSB_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σSB t₁ d₁ = d₂ → σSB t₂ d₁ = d₂ → t₁ = t₂
  hσSB_covL : ∀ t i, σSB t (.L i) ≠ .L i
  hσSB_mem : ∀ t d₁ d₂, d₁ ≠ d₂ → σSB t d₁ = d₂ →
    (∃ i, s(d₁, d₂) = s(.z₀, .L i)) ∨
    (∃ i j, i ≠ j ∧ s(d₁, d₂) = s(.L i, .L j) ∧ ∀ u' : U_B, s(i, j) ≠ s(u'.1, (m_B u').1)) ∨
    (∃ u' : U_B, s(d₁, d₂) = s(.z₁, .L u'.1)) ∨
    (∃ v' : V_B, s(d₁, d₂) = s(.z₂, .L v'.1)) ∨ (∃ k ∈ C₁, s(d₁, d₂) = s(.z₁, .C k))
  hcovSB_LL : ∀ i j, i ≠ j → (∀ u' : U_B, s(i, j) ≠ s(u'.1, (m_B u').1)) →
    ∃ t, σSB t (.L i) = .L j
  hcovSB_z₀L : ∀ i, ∃ t, σSB t .z₀ = .L i
  hcovSB_z₁U : ∀ u' : U_B, ∃ t, σSB t .z₁ = .L u'.1
  hcovSB_z₂V : ∀ v' : V_B, ∃ t, σSB t .z₂ = .L v'.1
  hcovSB_z₁C : ∀ k ∈ C₁, ∃ t, σSB t .z₁ = .C k
  /-- Switched bipartite `1`-factorization `M_sw` between `A_set`, `B_set`, and `{.c, .x}`. -/
  M_sw : Fin ((2 * h - 1) + 1) → SimpleGraph (OddVert h)
  hsw_le : ∀ t, M_sw t ≤ switchedBipartiteGraph
    (Finset.univ.image OddVert.inA) (Finset.univ.image OddVert.inB)
    (V_A.image OddVert.inA) (U_B.image OddVert.inB) .c .x
  hsw_disj : Pairwise (fun t₁ t₂ : Fin ((2 * h - 1) + 1) ↦ Disjoint (M_sw t₁) (M_sw t₂))
  hsw_sup : (⨆ t : Fin ((2 * h - 1) + 1), M_sw t) = switchedBipartiteGraph
    (Finset.univ.image OddVert.inA) (Finset.univ.image OddVert.inB)
    (V_A.image OddVert.inA) (U_B.image OddVert.inB) .c .x
  hsw_cov : ∀ t, ∀ v ∈ (Finset.univ.image OddVert.inA) ∪ (Finset.univ.image OddVert.inB) ∪
    ({OddVert.c, OddVert.x} : Finset (OddVert h)), ∃! w : OddVert h, (M_sw t).Adj v w
  hsw_miss : ∀ t, ∀ v, v ∉ (Finset.univ.image OddVert.inA) ∪ (Finset.univ.image OddVert.inB) ∪
    ({OddVert.c, OddVert.x} : Finset (OddVert h)) → ∀ w : OddVert h, ¬ (M_sw t).Adj v w

private lemma nonempty_oddLeavesCtx {h : ℕ} (hh : 2 ≤ h) : Nonempty (OddLeavesCtx h hh) := by
  classical
  obtain ⟨C₀, C₁, A', B', σSC, hC_disj, hC_union, hC₀_card, hC₁_card, hA'_card, hB'_card,
    hσSC_invol, hσSC_disj, hσSC_covC, _, _, hσSC_mem, hcovSC_CC, hcovSC_ab,
    hcovSC_aA, hcovSC_bB, hcovSC_aC₁, hcovSC_bC₀⟩ := exists_oddSCMatching hh
  obtain ⟨σAC, hσAC_invol, hσAC_disj, hσAC_covL, hσAC_covC, hσAC_mem,
    hcovAC_LC, hcovAC_zC, hcovAC_xC, hcovAC_zO⟩ :=
    exists_oddCyclicMatching (by omega) C₀ B' hC₀_card hB'_card
  obtain ⟨σBC, hσBC_invol, hσBC_disj, hσBC_covL, hσBC_covC, hσBC_mem,
    hcovBC_LC, hcovBC_zC, hcovBC_xC, hcovBC_zO⟩ :=
    exists_oddCyclicMatching (by omega) C₁ A' hC₁_card hA'_card
  obtain ⟨aStar, U_A, V_A, m_A, σSA, hUV_A_disj, haU_A, haV_A, _, hV_A_card,
    hUV_A_cov, hσSA_invol, hσSA_disj, hσSA_covL, hσSA_mem,
    hcovSA_LL, hcovSA_z₀L, hcovSA_z₁U, hcovSA_z₂V, hcovSA_z₁C⟩ :=
    exists_oddRainbowStarMatching hh C₀ hC₀_card
  obtain ⟨bStar, U_B, V_B, m_B, σSB, hUV_B_disj, hbU_B, hbV_B, hU_B_card, _,
    hUV_B_cov, hσSB_invol, hσSB_disj, hσSB_covL, hσSB_mem,
    hcovSB_LL, hcovSB_z₀L, hcovSB_z₁U, hcovSB_z₂V, hcovSB_z₁C⟩ :=
    exists_oddRainbowStarMatching hh C₁ hC₁_card
  let A_set : Finset (OddVert h) := Finset.univ.image OddVert.inA
  let B_set : Finset (OddVert h) := Finset.univ.image OddVert.inB
  have hAB_disj : Disjoint A_set B_set := Finset.disjoint_left.mpr fun _ hpA hpB ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hpB; cases h'
  have hA_card : A_set.card = 2 * h - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ OddVert.inA.inj h'), Finset.card_univ,
      Fintype.card_fin]
  have hB_card : B_set.card = 2 * h - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ OddVert.inB.inj h'), Finset.card_univ,
      Fintype.card_fin]
  have hA₁_sub : V_A.image OddVert.inA ⊆ A_set := Finset.image_subset_image (Finset.subset_univ _)
  have hB₁_sub : U_B.image OddVert.inB ⊆ B_set := Finset.image_subset_image (Finset.subset_univ _)
  have hAB₁_card : (V_A.image OddVert.inA).card = (U_B.image OddVert.inB).card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ OddVert.inA.inj h'),
      Finset.card_image_of_injective _ (fun _ _ h' ↦ OddVert.inB.inj h'), hV_A_card, hU_B_card]
  obtain ⟨M_sw, hsw_le, hsw_disj, hsw_sup, hsw_cov, hsw_miss⟩ :=
    exists_switched_bipartite_oneFactorization hAB_disj hA_card hB_card (by simp : OddVert.c ≠ .x)
      (by simp [A_set]) (by simp [B_set]) (by simp [A_set]) (by simp [B_set])
      hA₁_sub hB₁_sub hAB₁_card
  exact ⟨⟨C₀, C₁, A', B', σSC, hC_disj, hC_union, hσSC_invol, hσSC_disj, hσSC_covC, hσSC_mem,
    hcovSC_CC, hcovSC_ab, hcovSC_aA, hcovSC_bB, hcovSC_aC₁, hcovSC_bC₀, σAC, hσAC_invol,
    hσAC_disj, hσAC_covL, hσAC_covC, hσAC_mem, hcovAC_LC, hcovAC_zC, hcovAC_xC, hcovAC_zO,
    σBC, hσBC_invol, hσBC_disj, hσBC_covL, hσBC_covC, hσBC_mem, hcovBC_LC, hcovBC_zC, hcovBC_xC,
    hcovBC_zO, aStar, U_A, V_A, m_A, σSA, hUV_A_disj, haU_A, haV_A, hUV_A_cov, hσSA_invol,
    hσSA_disj, hσSA_covL, hσSA_mem, hcovSA_LL, hcovSA_z₀L, hcovSA_z₁U, hcovSA_z₂V, hcovSA_z₁C,
    bStar, U_B, V_B, m_B, σSB, hUV_B_disj, hbU_B, hbV_B, hUV_B_cov, hσSB_invol, hσSB_disj,
    hσSB_covL, hσSB_mem, hcovSB_LL, hcovSB_z₀L, hcovSB_z₁U, hcovSB_z₂V, hcovSB_z₁C, M_sw, hsw_le,
    hsw_disj, hsw_sup, hsw_cov, hsw_miss⟩⟩

/-- Constructs an `OddLeavesCtx h hh` instance for every `2 ≤ h`. -/
noncomputable def mkOddLeavesCtx {h : ℕ} (hh : 2 ≤ h) : OddLeavesCtx h hh :=
  Classical.choice (nonempty_oddLeavesCtx hh)

private def oddInvLast {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh) : OddVert h → OddVert h
  | .c => .inA ctx.aStar
  | .x => .inB ctx.bStar
  | .inA i =>
    if _ : i = ctx.aStar then .c
    else if hiU : i ∈ ctx.U_A then .inA (ctx.m_A ⟨i, hiU⟩).1
    else if hiV : i ∈ ctx.V_A then .inA (ctx.m_A.symm ⟨i, hiV⟩).1 else .inA i
  | .inB j =>
    if _ : j = ctx.bStar then .x
    else if hjU : j ∈ ctx.U_B then .inB (ctx.m_B ⟨j, hjU⟩).1
    else if hjV : j ∈ ctx.V_B then .inB (ctx.m_B.symm ⟨j, hjV⟩).1 else .inB j
  | p => p

private lemma oddInvLast_inA_iff {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (i j : Fin (2 * h - 1)) :
    oddInvLast ctx (.inA i) = .inA j ↔ ∃ u' : ctx.U_A, s(i, j) = s(u'.1, (ctx.m_A u').1) := by
  refine ⟨fun h' ↦ ?_, fun ⟨u', hs⟩ ↦ ?_⟩
  · dsimp only [oddInvLast] at h'
    by_cases h1 : i = ctx.aStar
    · simp only [h1, ↓reduceDIte] at h'; cases h'
    · by_cases h2 : i ∈ ctx.U_A
      · simp only [h1, h2, ↓reduceDIte] at h'
        exact ⟨⟨i, h2⟩, by rw [OddVert.inA.inj h']⟩
      · by_cases h3 : i ∈ ctx.V_A
        · simp only [h1, h2, h3, ↓reduceDIte] at h'
          exact ⟨ctx.m_A.symm ⟨i, h3⟩,
            by rw [OddVert.inA.inj h', Equiv.apply_symm_apply, Sym2.eq_swap]⟩
        · rcases ctx.hUV_A_cov i with h'' | h'' | h'' <;> contradiction
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [oddInvLast, show u'.1 ≠ ctx.aStar from fun h' ↦ ctx.haU_A (h' ▸ u'.2), u'.2]
    · have hm := (ctx.m_A u').2
      have h1 : (ctx.m_A u').1 ≠ ctx.aStar := fun h' ↦ ctx.haV_A (h' ▸ hm)
      have h2 : (ctx.m_A u').1 ∉ ctx.U_A :=
        fun h' ↦ Finset.disjoint_left.mp ctx.hUV_A_disj h' hm
      simp [oddInvLast, h1, h2, hm]

private lemma oddInvLast_inB_iff {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (i j : Fin (2 * h - 1)) :
    oddInvLast ctx (.inB i) = .inB j ↔ ∃ u' : ctx.U_B, s(i, j) = s(u'.1, (ctx.m_B u').1) := by
  refine ⟨fun h' ↦ ?_, fun ⟨u', hs⟩ ↦ ?_⟩
  · dsimp only [oddInvLast] at h'
    by_cases h1 : i = ctx.bStar
    · simp only [h1, ↓reduceDIte] at h'; cases h'
    · by_cases h2 : i ∈ ctx.U_B
      · simp only [h1, h2, ↓reduceDIte] at h'
        exact ⟨⟨i, h2⟩, by rw [OddVert.inB.inj h']⟩
      · by_cases h3 : i ∈ ctx.V_B
        · simp only [h1, h2, h3, ↓reduceDIte] at h'
          exact ⟨ctx.m_B.symm ⟨i, h3⟩,
            by rw [OddVert.inB.inj h', Equiv.apply_symm_apply, Sym2.eq_swap]⟩
        · rcases ctx.hUV_B_cov i with h'' | h'' | h'' <;> contradiction
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [oddInvLast, show u'.1 ≠ ctx.bStar from fun h' ↦ ctx.hbU_B (h' ▸ u'.2), u'.2]
    · have hm := (ctx.m_B u').2
      have h1 : (ctx.m_B u').1 ≠ ctx.bStar := fun h' ↦ ctx.hbV_B (h' ▸ hm)
      have h2 : (ctx.m_B u').1 ∉ ctx.U_B :=
        fun h' ↦ Finset.disjoint_left.mp ctx.hUV_B_disj h' hm
      simp [oddInvLast, h1, h2, hm]

private lemma oddInvLast_invol {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh) :
    Function.Involutive (oddInvLast ctx) := fun p ↦ by
  cases p with
  | a | b | inC _ => rfl
  | c | x => simp [oddInvLast]
  | inA i =>
    dsimp only [oddInvLast]; split_ifs with h1 h2 h3
    · subst h1; rfl
    · exact (oddInvLast_inA_iff ctx _ _).mpr ⟨⟨i, h2⟩, Sym2.eq_swap⟩
    · exact (oddInvLast_inA_iff ctx _ _).mpr ⟨ctx.m_A.symm ⟨i, h3⟩, by simp⟩
    · rcases ctx.hUV_A_cov i with h' | h' | h' <;> contradiction
  | inB j =>
    dsimp only [oddInvLast]; split_ifs with h1 h2 h3
    · subst h1; rfl
    · exact (oddInvLast_inB_iff ctx _ _).mpr ⟨⟨j, h2⟩, Sym2.eq_swap⟩
    · exact (oddInvLast_inB_iff ctx _ _).mpr ⟨ctx.m_B.symm ⟨j, h3⟩, by simp⟩
    · rcases ctx.hUV_B_cov j with h' | h' | h' <;> contradiction

private lemma oddInvLast_inA_ne {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (i : Fin (2 * h - 1)) : oddInvLast ctx (.inA i) ≠ .inA i := fun h' ↦ by
  obtain ⟨u', hs⟩ := (oddInvLast_inA_iff ctx i i).mp h'
  rcases Sym2.eq_iff.mp hs with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;>
    exact Finset.disjoint_left.mp ctx.hUV_A_disj u'.2 (h' ▸ (ctx.m_A u').2)

private lemma oddInvLast_inB_ne {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (j : Fin (2 * h - 1)) : oddInvLast ctx (.inB j) ≠ .inB j := fun h' ↦ by
  obtain ⟨u', hs⟩ := (oddInvLast_inB_iff ctx j j).mp h'
  rcases Sym2.eq_iff.mp hs with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;>
    exact Finset.disjoint_left.mp ctx.hUV_B_disj u'.2 (h' ▸ (ctx.m_B u').2)

private def oddSigmaO (h : ℕ) (t : Fin 2) (p : OddVert h) : OddVert h :=
  if t = 0 then match p with | .a => .c | .c => .a | .b => .x | .x => .b | p => p
  else match p with | .b => .c | .c => .b | .a => .x | .x => .a | p => p

private lemma oddSigmaO_invol (h : ℕ) (t : Fin 2) : Function.Involutive (oddSigmaO h t) :=
  fun p ↦ by fin_cases t <;> cases p <;> rfl

/-- Color-indexed `1`-factorization family `M_γ` on `OddVert h` for Construction I (`2 ≤ h`). -/
def oddM {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh) :
    OddColor h → SimpleGraph (OddVert h)
  | .pabSw t => ctx.M_sw (t.cast (by omega))
  | .pabLast => graphOfInvol (oddInvLast ctx) (oddInvLast_invol ctx)
  | .pac t => liftGraphOfInvol (oddιAC h) (ctx.σAC t) (ctx.hσAC_invol t)
  | .pbc t => liftGraphOfInvol (oddιBC h) (ctx.σBC t) (ctx.hσBC_invol t)
  | .sa t => liftGraphOfInvol (oddιSA h) (ctx.σSA t) (ctx.hσSA_invol t)
  | .sb t => liftGraphOfInvol (oddιSB h) (ctx.σSB t) (ctx.hσSB_invol t)
  | .sc t => graphOfInvol (ctx.σSC t) (ctx.hσSC_invol t)
  | .o t => graphOfInvol (oddSigmaO h t) (oddSigmaO_invol h t)

/-- Every color class `oddM ctx γ` is a matching (every vertex has degree at most `1`). -/
theorem oddM_match {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (γ : OddColor h) (p q₁ q₂ : OddVert h)
    (h₁ : (oddM ctx γ).Adj p q₁) (h₂ : (oddM ctx γ).Adj p q₂) : q₁ = q₂ := by
  cases γ with
  | pabSw t =>
    by_cases hp : p ∈ (Finset.univ.image OddVert.inA) ∪ (Finset.univ.image OddVert.inB) ∪
        ({OddVert.c, OddVert.x} : Finset (OddVert h))
    · obtain ⟨_, _, huniq⟩ := ctx.hsw_cov (t.cast (by omega)) p hp
      exact (huniq q₁ h₁).trans (huniq q₂ h₂).symm
    · exact absurd h₁ (ctx.hsw_miss (t.cast (by omega)) p hp q₁)
  | pabLast | sc _ | o _ => exact graphOfInvol_match _ _ h₁ h₂
  | pac _ | pbc _ | sa _ | sb _ => exact liftGraphOfInvol_match _ _ _ h₁ h₂

private def oddFamUpper {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (p q : OddVert h) : OddColorFamily :=
  match p, q with
  | .a, .b => .sc
  | .a, .c | .a, .x | .b, .c | .b, .x => .o
  | .c, .x => .pabSw
  | .inA _, .inB _ => .pabSw
  | .inA _, .inC _ => .pac
  | .inB _, .inC _ => .pbc
  | .inC _, .inC _ => .sc
  | .inA i, .inA j => if oddInvLast ctx (.inA i) = .inA j then .pabLast else .sa
  | .inB i, .inB j => if oddInvLast ctx (.inB i) = .inB j then .pabLast else .sb
  | .a, .inA i => if i ∈ ctx.A' then .pbc else .sc
  | .a, .inB _ => .sb
  | .a, .inC k => if k ∈ ctx.C₀ then .pbc else .sc
  | .b, .inA _ => .sa
  | .b, .inB j => if j ∈ ctx.B' then .pac else .sc
  | .b, .inC k => if k ∈ ctx.C₁ then .pac else .sc
  | .c, .inA i => if i = ctx.aStar then .pabLast else if i ∈ ctx.U_A then .sa else .pabSw
  | .c, .inB j => if j ∈ ctx.U_B then .sb else .pabSw
  | .c, .inC k => if k ∈ ctx.C₀ then .sa else .sb
  | .x, .inA i => if i ∈ ctx.V_A then .sa else .pabSw
  | .x, .inB j => if j = ctx.bStar then .pabLast else if j ∈ ctx.V_B then .sb else .pabSw
  | .x, .inC k => if k ∈ ctx.C₀ then .pac else .pbc
  | _, _ => .o

private def oddFamAux {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (p q : OddVert h) : OddColorFamily :=
  if p.rank ≤ q.rank then oddFamUpper ctx p q else oddFamUpper ctx q p

private lemma oddFamAux_symm {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh) (p q : OddVert h) :
    oddFamAux ctx p q = oddFamAux ctx q p := by
  dsimp only [oddFamAux]
  by_cases h1 : p.rank < q.rank
  · simp [h1.le, not_le.mpr h1]
  · by_cases h2 : q.rank < p.rank
    · simp [h2.le, not_le.mpr h2]
    · have hrank : p.rank = q.rank := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      simp only [hrank, le_refl, ↓reduceIte]
      cases p <;> cases q <;>
        simp only [OddVert.rank_a, OddVert.rank_b, OddVert.rank_c, OddVert.rank_x,
          OddVert.rank_inA, OddVert.rank_inB, OddVert.rank_inC] at hrank
      all_goals first
        | exact absurd hrank (by decide)
        | rfl
        | (dsimp only [oddFamUpper]; simp only [oddInvLast_inA_iff]; rw [Sym2.eq_swap])
        | (dsimp only [oddFamUpper]; simp only [oddInvLast_inB_iff]; rw [Sym2.eq_swap])

private def oddFam {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh) :
    Sym2 (OddVert h) → OddColorFamily :=
  Sym2.lift ⟨oddFamAux ctx, oddFamAux_symm ctx⟩

private lemma oddFam_eq {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (p q : OddVert h) (hle : p.rank ≤ q.rank) :
    oddFam ctx s(p, q) = oddFamUpper ctx p q := by
  change oddFamAux ctx p q = oddFamUpper ctx p q; simp [oddFamAux, hle]

private lemma oddFam_c_pabSw {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh) {w : OddVert h}
    (hw : w ∈ ctx.V_A.image OddVert.inA ∪
      (Finset.univ.image OddVert.inB \ ctx.U_B.image OddVert.inB)) :
    oddFam ctx s(.c, w) = .pabSw := by
  rcases Finset.mem_union.mp hw with hw1 | hw0
  · obtain ⟨i, hiV, rfl⟩ := Finset.mem_image.mp hw1
    have h1 : i ≠ ctx.aStar := fun h' ↦ ctx.haV_A (h' ▸ hiV)
    have h2 : i ∉ ctx.U_A := fun h' ↦ Finset.disjoint_left.mp ctx.hUV_A_disj h' hiV
    rw [oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper, h1, h2]
  · obtain ⟨hjB, hjB1⟩ := Finset.mem_sdiff.mp hw0
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hjB
    rw [oddFam_eq ctx _ _ (by simp)]
    simp [oddFamUpper, show j ∉ ctx.U_B from fun h' ↦ hjB1 (Finset.mem_image_of_mem _ h')]

private lemma oddFam_x_pabSw {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh) {w : OddVert h}
    (hw : w ∈ (Finset.univ.image OddVert.inA \ ctx.V_A.image OddVert.inA) ∪
      ctx.U_B.image OddVert.inB) :
    oddFam ctx s(.x, w) = .pabSw := by
  rcases Finset.mem_union.mp hw with hw0 | hw1
  · obtain ⟨hiA, hiA1⟩ := Finset.mem_sdiff.mp hw0
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hiA
    rw [oddFam_eq ctx _ _ (by simp)]
    simp [oddFamUpper, show i ∉ ctx.V_A from fun h' ↦ hiA1 (Finset.mem_image_of_mem _ h')]
  · obtain ⟨j, hjU, rfl⟩ := Finset.mem_image.mp hw1
    have h1 : j ≠ ctx.bStar := fun h' ↦ ctx.hbU_B (h' ▸ hjU)
    have h2 : j ∉ ctx.V_B := fun h' ↦ Finset.disjoint_left.mp ctx.hUV_B_disj hjU h'
    rw [oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper, h1, h2]

private lemma oddM_pabSw_adj_fam {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (t : Fin (2 * h)) (p q : OddVert h) (hadj : (oddM ctx (.pabSw t)).Adj p q) :
    OddColorFamily.pabSw = oddFam ctx s(p, q) := by
  have hadj' := ctx.hsw_le (t.cast (by omega)) hadj
  rw [switchedBipartiteGraph_adj] at hadj'
  rcases hadj'.2 with ⟨hp, hq⟩ | ⟨hq, hp⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, hq⟩ | ⟨rfl, hp⟩ | ⟨rfl, hq⟩ | ⟨rfl, hp⟩
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq
    rw [oddFam_eq ctx _ _ (by simp)]; rfl
  · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
    rw [Sym2.eq_swap, oddFam_eq ctx _ _ (by simp)]; rfl
  · rw [oddFam_eq ctx _ _ (by simp)]; rfl
  · rw [Sym2.eq_swap, oddFam_eq ctx _ _ (by simp)]; rfl
  · exact (oddFam_c_pabSw ctx (Finset.mem_union.mpr hq)).symm
  · rw [Sym2.eq_swap]; exact (oddFam_c_pabSw ctx (Finset.mem_union.mpr hp)).symm
  · exact (oddFam_x_pabSw ctx (Finset.mem_union.mpr hq)).symm
  · rw [Sym2.eq_swap]; exact (oddFam_x_pabSw ctx (Finset.mem_union.mpr hp)).symm

private lemma oddM_pabLast_adj_fam {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (p q : OddVert h) (hadj : (oddM ctx .pabLast).Adj p q) :
    OddColorFamily.pabLast = oddFam ctx s(p, q) := by
  rw [oddM, graphOfInvol_adj] at hadj; rcases hadj with ⟨hne, rfl⟩
  cases p with
  | a | b | inC _ => exact absurd rfl hne
  | c | x => rw [oddFam_eq ctx _ _ (by simp [oddInvLast])]; simp [oddInvLast, oddFamUpper]
  | inA i =>
    dsimp only [oddInvLast] at hne ⊢
    by_cases h1 : i = ctx.aStar
    · simp only [h1, ↓reduceDIte] at hne ⊢
      rw [Sym2.eq_swap, oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper]
    · by_cases h2 : i ∈ ctx.U_A
      · simp only [h1, h2, ↓reduceDIte]
        rw [oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper, oddInvLast, h1, h2]
      · by_cases h3 : i ∈ ctx.V_A
        · simp only [h1, h2, h3, ↓reduceDIte]
          rw [oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper, oddInvLast, h1, h2, h3]
        · simp only [h1, h2, h3, ↓reduceDIte] at hne; exact absurd rfl hne
  | inB j =>
    dsimp only [oddInvLast] at hne ⊢
    by_cases h1 : j = ctx.bStar
    · simp only [h1, ↓reduceDIte] at hne ⊢
      rw [Sym2.eq_swap, oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper]
    · by_cases h2 : j ∈ ctx.U_B
      · simp only [h1, h2, ↓reduceDIte]
        rw [oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper, oddInvLast, h1, h2]
      · by_cases h3 : j ∈ ctx.V_B
        · simp only [h1, h2, h3, ↓reduceDIte]
          rw [oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper, oddInvLast, h1, h2, h3]
        · simp only [h1, h2, h3, ↓reduceDIte] at hne; exact absurd rfl hne

private lemma oddM_adj_fam {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (γ : OddColor h) (p q : OddVert h) (hadj : (oddM ctx γ).Adj p q) :
    γ.family = oddFam ctx s(p, q) := by
  cases γ with
  | pabSw t => exact oddM_pabSw_adj_fam ctx t p q hadj
  | pabLast => exact oddM_pabLast_adj_fam ctx p q hadj
  | pac t =>
    rw [oddM, liftGraphOfInvol_adj] at hadj; obtain ⟨d₁, rfl, hne, rfl⟩ := hadj
    rcases ctx.hσAC_mem t d₁ (ctx.σAC t d₁) (fun h' ↦ hne h'.symm) rfl with
      ⟨i, k, hs⟩ | ⟨k, hk, hs⟩ | ⟨k, hk, hs⟩ | ⟨j, hj, hs⟩ <;>
      (change _ = oddFam ctx (Sym2.map (oddιAC h) s(d₁, ctx.σAC t d₁));
       rw [congrArg (Sym2.map (oddιAC h)) hs, Sym2.map_mk, oddιAC_apply, oddιAC_apply,
         oddFam_eq ctx _ _ (by simp [oddACMap])])
    · rfl
    · have hk1 : k ∈ ctx.C₁ :=
        (Finset.mem_union.mp (ctx.hC_union ▸ Finset.mem_univ k)).resolve_left hk
      simp [oddFamUpper, oddACMap, hk1]
    · simp [oddFamUpper, oddACMap, hk]
    · simp [oddFamUpper, oddACMap, hj]
  | pbc t =>
    rw [oddM, liftGraphOfInvol_adj] at hadj; obtain ⟨d₁, rfl, hne, rfl⟩ := hadj
    rcases ctx.hσBC_mem t d₁ (ctx.σBC t d₁) (fun h' ↦ hne h'.symm) rfl with
      ⟨j, k, hs⟩ | ⟨k, hk, hs⟩ | ⟨k, hk, hs⟩ | ⟨i, hi, hs⟩ <;>
      (change _ = oddFam ctx (Sym2.map (oddιBC h) s(d₁, ctx.σBC t d₁));
       rw [congrArg (Sym2.map (oddιBC h)) hs, Sym2.map_mk, oddιBC_apply, oddιBC_apply,
         oddFam_eq ctx _ _ (by simp [oddBCMap])])
    · rfl
    · have hk0 : k ∈ ctx.C₀ :=
        (Finset.mem_union.mp (ctx.hC_union ▸ Finset.mem_univ k)).resolve_right hk
      simp [oddFamUpper, oddBCMap, hk0]
    · simp [oddFamUpper, oddBCMap, Finset.disjoint_left.mp ctx.hC_disj.symm hk]
    · simp [oddFamUpper, oddBCMap, hi]
  | sa t =>
    rw [oddM, liftGraphOfInvol_adj] at hadj; obtain ⟨d₁, rfl, hne, rfl⟩ := hadj
    rcases ctx.hσSA_mem t d₁ (ctx.σSA t d₁) (fun h' ↦ hne h'.symm) rfl with
      ⟨i, hs⟩ | ⟨i, j, hij, hs, hnr⟩ | ⟨u', hs⟩ | ⟨v', hs⟩ | ⟨k, hk, hs⟩ <;>
      (change _ = oddFam ctx (Sym2.map (oddιSA h) s(d₁, ctx.σSA t d₁));
       rw [congrArg (Sym2.map (oddιSA h)) hs, Sym2.map_mk, oddιSA_apply, oddιSA_apply,
         oddFam_eq ctx _ _ (by simp [oddSAMap])])
    · rfl
    · have hnot : oddInvLast ctx (.inA i) ≠ .inA j := fun h' ↦
        let ⟨u', hs'⟩ := (oddInvLast_inA_iff ctx i j).mp h'; hnr u' hs'
      simp [oddFamUpper, oddSAMap, hnot]
    · simp [oddFamUpper, oddSAMap,
        show u'.1 ≠ ctx.aStar from fun h' ↦ ctx.haU_A (h' ▸ u'.2), u'.2]
    · simp [oddFamUpper, oddSAMap, v'.2]
    · simp [oddFamUpper, oddSAMap, hk]
  | sb t =>
    rw [oddM, liftGraphOfInvol_adj] at hadj; obtain ⟨d₁, rfl, hne, rfl⟩ := hadj
    rcases ctx.hσSB_mem t d₁ (ctx.σSB t d₁) (fun h' ↦ hne h'.symm) rfl with
      ⟨j, hs⟩ | ⟨i, j, hij, hs, hnr⟩ | ⟨u', hs⟩ | ⟨v', hs⟩ | ⟨k, hk, hs⟩ <;>
      (change _ = oddFam ctx (Sym2.map (oddιSB h) s(d₁, ctx.σSB t d₁));
       rw [congrArg (Sym2.map (oddιSB h)) hs, Sym2.map_mk, oddιSB_apply, oddιSB_apply,
         oddFam_eq ctx _ _ (by simp [oddSBMap])])
    · rfl
    · have hnot : oddInvLast ctx (.inB i) ≠ .inB j := fun h' ↦
        let ⟨u', hs'⟩ := (oddInvLast_inB_iff ctx i j).mp h'; hnr u' hs'
      simp [oddFamUpper, oddSBMap, hnot]
    · simp [oddFamUpper, oddSBMap, u'.2]
    · simp [oddFamUpper, oddSBMap,
        show v'.1 ≠ ctx.bStar from fun h' ↦ ctx.hbV_B (h' ▸ v'.2), v'.2]
    · simp [oddFamUpper, oddSBMap, Finset.disjoint_left.mp ctx.hC_disj.symm hk]
  | sc t =>
    rw [oddM, graphOfInvol_adj] at hadj
    rcases ctx.hσSC_mem t p q hadj.1 hadj.2 with
      ⟨k₁, k₂, _, hs⟩ | hs | ⟨i, hi, hs⟩ | ⟨j, hj, hs⟩ | ⟨k, hk, hs⟩ | ⟨k, hk, hs⟩
    · rw [hs, oddFam_eq ctx _ _ (by simp)]; rfl
    · rw [hs, oddFam_eq ctx _ _ (by simp)]; rfl
    · rw [hs, oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper, hi]
    · rw [hs, oddFam_eq ctx _ _ (by simp)]; simp [oddFamUpper, hj]
    · rw [hs, oddFam_eq ctx _ _ (by simp)]
      simp [oddFamUpper, Finset.disjoint_left.mp ctx.hC_disj.symm hk]
    · rw [hs, oddFam_eq ctx _ _ (by simp)]
      simp [oddFamUpper, Finset.disjoint_left.mp ctx.hC_disj hk]
  | o t =>
    rw [oddM, graphOfInvol_adj] at hadj; rcases hadj with ⟨hne, rfl⟩
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · cases p with
      | a | b => simp only [oddSigmaO, ite_true]; rw [oddFam_eq ctx _ _ (by simp)]; rfl
      | c | x =>
        simp only [oddSigmaO, ite_true]; rw [Sym2.eq_swap, oddFam_eq ctx _ _ (by simp)]; rfl
      | inA _ | inB _ | inC _ => exact absurd (by simp [oddSigmaO]) hne
    · cases p with
      | a | b =>
        simp only [oddSigmaO, eq_false (by decide : (1 : Fin 2) ≠ 0), ite_false]
        rw [oddFam_eq ctx _ _ (by simp)]; rfl
      | c | x =>
        simp only [oddSigmaO, eq_false (by decide : (1 : Fin 2) ≠ 0), ite_false]
        rw [Sym2.eq_swap, oddFam_eq ctx _ _ (by simp)]; rfl
      | inA _ | inB _ | inC _ => exact absurd (by simp [oddSigmaO]) hne

/-- Distinct colors in `OddColor h` have edge-disjoint matchings under `oddM ctx`. -/
theorem oddM_disj {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (γ₁ γ₂ : OddColor h) (p q : OddVert h)
    (h1 : (oddM ctx γ₁).Adj p q) (h2 : (oddM ctx γ₂).Adj p q) : γ₁ = γ₂ := by
  have hfam : γ₁.family = γ₂.family :=
    (oddM_adj_fam ctx γ₁ p q h1).trans (oddM_adj_fam ctx γ₂ p q h2).symm
  cases γ₁ with
  | pabSw t₁ => cases γ₂ with
    | pabSw t₂ =>
      by_contra hne
      exact SimpleGraph.disjoint_left.mp (ctx.hsw_disj fun h' ↦ hne <| congrArg OddColor.pabSw <|
        Fin.ext (by simpa using congrArg Fin.val h')) p q h1 h2
    | _ => cases hfam
  | pabLast => cases γ₂ with | pabLast => rfl | _ => cases hfam
  | pac t₁ => cases γ₂ with
    | pac t₂ =>
      exact congrArg OddColor.pac <|
        liftGraphOfInvol_disj (oddιAC h) ctx.σAC ctx.hσAC_invol ctx.hσAC_disj h1 h2
    | _ => cases hfam
  | pbc t₁ => cases γ₂ with
    | pbc t₂ =>
      exact congrArg OddColor.pbc <|
        liftGraphOfInvol_disj (oddιBC h) ctx.σBC ctx.hσBC_invol ctx.hσBC_disj h1 h2
    | _ => cases hfam
  | sa t₁ => cases γ₂ with
    | sa t₂ =>
      exact congrArg OddColor.sa <|
        liftGraphOfInvol_disj (oddιSA h) ctx.σSA ctx.hσSA_invol ctx.hσSA_disj h1 h2
    | _ => cases hfam
  | sb t₁ => cases γ₂ with
    | sb t₂ =>
      exact congrArg OddColor.sb <|
        liftGraphOfInvol_disj (oddιSB h) ctx.σSB ctx.hσSB_invol ctx.hσSB_disj h1 h2
    | _ => cases hfam
  | sc t₁ => cases γ₂ with
    | sc t₂ =>
      rw [oddM, graphOfInvol_adj] at h1 h2
      exact congrArg OddColor.sc (ctx.hσSC_disj _ _ p q h1.1 h1.2 h2.2)
    | _ => cases hfam
  | o t₁ => cases γ₂ with
    | o t₂ =>
      rw [oddM, graphOfInvol_adj] at h1 h2
      rcases (by omega : t₁ = 0 ∨ t₁ = 1) with rfl | rfl <;>
        rcases (by omega : t₂ = 0 ∨ t₂ = 1) with rfl | rfl
      · rfl
      · simp only [oddSigmaO, eq_false (by decide : (1 : Fin 2) ≠ 0), ite_true,
          ite_false] at h1 h2
        cases p <;> first | exact absurd h1.2 h1.1 | cases (h1.2.trans h2.2.symm)
      · simp only [oddSigmaO, eq_false (by decide : (1 : Fin 2) ≠ 0), ite_true,
          ite_false] at h1 h2
        cases p <;> first | exact absurd h1.2 h1.1 | cases (h1.2.trans h2.2.symm)
      · rfl
    | _ => cases hfam

private lemma oddM_cov_rank_le {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (p q : OddVert h) (hrank : p.rank ≤ q.rank) (hpq : p ≠ q) :
    ∃ γ, (oddM ctx γ).Adj p q := by
  have hsw_of : ∀ {u v : OddVert h},
      (switchedBipartiteGraph (Finset.univ.image OddVert.inA) (Finset.univ.image OddVert.inB)
        (ctx.V_A.image OddVert.inA) (ctx.U_B.image OddVert.inB) .c .x).Adj u v →
      ∃ γ, (oddM ctx γ).Adj u v := fun {u v} hadj ↦ by
    rw [← ctx.hsw_sup, SimpleGraph.iSup_adj] at hadj; obtain ⟨t', ht'⟩ := hadj
    exact ⟨.pabSw (t'.cast (by omega)), by simpa [oddM] using ht'⟩
  have hcy_AC : ∀ {d₁ d₂}, (∃ t, ctx.σAC t d₁ = d₂) → d₁ ≠ d₂ →
      ∃ γ, (oddM ctx γ).Adj (oddACMap h d₁) (oddACMap h d₂) := by
    rintro d₁ d₂ ⟨t, ht⟩ hne
    exact ⟨.pac t, (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ht ▸ hne.symm, congrArg _ ht⟩⟩
  have hcy_BC : ∀ {d₁ d₂}, (∃ t, ctx.σBC t d₁ = d₂) → d₁ ≠ d₂ →
      ∃ γ, (oddM ctx γ).Adj (oddBCMap h d₁) (oddBCMap h d₂) := by
    rintro d₁ d₂ ⟨t, ht⟩ hne
    exact ⟨.pbc t, (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ht ▸ hne.symm, congrArg _ ht⟩⟩
  have hst_SA : ∀ {d₁ d₂}, (∃ t, ctx.σSA t d₁ = d₂) → d₁ ≠ d₂ →
      ∃ γ, (oddM ctx γ).Adj (oddSAMap h d₁) (oddSAMap h d₂) := by
    rintro d₁ d₂ ⟨t, ht⟩ hne
    exact ⟨.sa t, (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ht ▸ hne.symm, congrArg _ ht⟩⟩
  have hst_SB : ∀ {d₁ d₂}, (∃ t, ctx.σSB t d₁ = d₂) → d₁ ≠ d₂ →
      ∃ γ, (oddM ctx γ).Adj (oddSBMap h d₁) (oddSBMap h d₂) := by
    rintro d₁ d₂ ⟨t, ht⟩ hne
    exact ⟨.sb t, (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ht ▸ hne.symm, congrArg _ ht⟩⟩
  have hsc : ∀ {t : Fin (2 * h)} {u v : OddVert h},
      u ≠ v → ctx.σSC t u = v → (oddM ctx (.sc t)).Adj u v := fun huv h' ↦
    graphOfInvol_adj.mpr ⟨huv, h'⟩
  have ho : ∀ {t : Fin 2} {u v : OddVert h},
      u ≠ v → oddSigmaO h t u = v → (oddM ctx (.o t)).Adj u v := fun huv h' ↦
    graphOfInvol_adj.mpr ⟨huv, h'⟩
  have hpabLast : ∀ {u v : OddVert h}, u ≠ v → oddInvLast ctx u = v →
      (oddM ctx .pabLast).Adj u v := fun huv h' ↦ graphOfInvol_adj.mpr ⟨huv, h'⟩
  have hA_sd : ∀ i, i ∉ ctx.V_A →
      OddVert.inA i ∈ Finset.univ.image OddVert.inA \ ctx.V_A.image OddVert.inA := fun i hiV ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h' ↦ by
      obtain ⟨i', hi', he⟩ := Finset.mem_image.mp h'; exact hiV (OddVert.inA.inj he ▸ hi')⟩
  have hB_sd : ∀ j, j ∉ ctx.U_B →
      OddVert.inB j ∈ Finset.univ.image OddVert.inB \ ctx.U_B.image OddVert.inB := fun j hjU ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h' ↦ by
      obtain ⟨j', hj', he⟩ := Finset.mem_image.mp h'; exact hjU (OddVert.inB.inj he ▸ hj')⟩
  cases p with
  | a =>
    cases q with
    | a => exact absurd rfl hpq
    | b => obtain ⟨t, ht⟩ := ctx.hcovSC_ab; exact ⟨.sc t, hsc hpq ht⟩
    | c => exact ⟨.o 0, ho hpq rfl⟩
    | x => exact ⟨.o 1, ho hpq rfl⟩
    | inA i =>
      by_cases hi : i ∈ ctx.A'
      · exact hcy_BC (ctx.hcovBC_zO i hi) (by simp)
      · obtain ⟨t, ht⟩ := ctx.hcovSC_aA i hi; exact ⟨.sc t, hsc hpq ht⟩
    | inB j => exact hst_SB (ctx.hcovSB_z₀L j) (by simp)
    | inC k =>
      by_cases hk : k ∈ ctx.C₀
      · exact hcy_BC (ctx.hcovBC_zC k (Finset.disjoint_left.mp ctx.hC_disj hk)) (by simp)
      · have hk1 : k ∈ ctx.C₁ :=
          (Finset.mem_union.mp (ctx.hC_union ▸ Finset.mem_univ k)).resolve_left hk
        obtain ⟨t, ht⟩ := ctx.hcovSC_aC₁ k hk1; exact ⟨.sc t, hsc hpq ht⟩
  | b =>
    cases q with
    | a => simp at hrank
    | b => exact absurd rfl hpq
    | c => exact ⟨.o 1, ho hpq rfl⟩
    | x => exact ⟨.o 0, ho hpq rfl⟩
    | inA i => exact hst_SA (ctx.hcovSA_z₀L i) (by simp)
    | inB j =>
      by_cases hj : j ∈ ctx.B'
      · exact hcy_AC (ctx.hcovAC_zO j hj) (by simp)
      · obtain ⟨t, ht⟩ := ctx.hcovSC_bB j hj; exact ⟨.sc t, hsc hpq ht⟩
    | inC k =>
      by_cases hk : k ∈ ctx.C₁
      · exact hcy_AC (ctx.hcovAC_zC k (Finset.disjoint_left.mp ctx.hC_disj.symm hk)) (by simp)
      · have hk0 : k ∈ ctx.C₀ :=
          (Finset.mem_union.mp (ctx.hC_union ▸ Finset.mem_univ k)).resolve_right hk
        obtain ⟨t, ht⟩ := ctx.hcovSC_bC₀ k hk0; exact ⟨.sc t, hsc hpq ht⟩
  | c =>
    cases q with
    | a | b => simp at hrank
    | c => exact absurd rfl hpq
    | x =>
      exact hsw_of (switchedBipartiteGraph_adj.mpr ⟨hpq, Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl⟩⟩)
    | inA i =>
      by_cases hia : i = ctx.aStar
      · exact ⟨.pabLast, hpabLast hpq (by simp [oddInvLast, hia])⟩
      · by_cases hiU : i ∈ ctx.U_A
        · exact hst_SA (ctx.hcovSA_z₁U ⟨i, hiU⟩) (by simp)
        · have hiV : i ∈ ctx.V_A := (ctx.hUV_A_cov i).resolve_left hia |>.resolve_left hiU
          exact hsw_of (switchedBipartiteGraph_adj.mpr ⟨hpq, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨rfl, Or.inl (Finset.mem_image_of_mem _ hiV)⟩⟩)
    | inB j =>
      by_cases hjU : j ∈ ctx.U_B
      · exact hst_SB (ctx.hcovSB_z₁U ⟨j, hjU⟩) (by simp)
      · exact hsw_of (switchedBipartiteGraph_adj.mpr ⟨hpq, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨rfl, Or.inr (hB_sd j hjU)⟩⟩)
    | inC k =>
      by_cases hk : k ∈ ctx.C₀
      · exact hst_SA (ctx.hcovSA_z₁C k hk) (by simp)
      · exact hst_SB (ctx.hcovSB_z₁C k
          ((Finset.mem_union.mp (ctx.hC_union ▸ Finset.mem_univ k)).resolve_left hk)) (by simp)
  | x =>
    cases q with
    | a | b | c => simp at hrank
    | x => exact absurd rfl hpq
    | inA i =>
      by_cases hiV : i ∈ ctx.V_A
      · exact hst_SA (ctx.hcovSA_z₂V ⟨i, hiV⟩) (by simp)
      · exact hsw_of (switchedBipartiteGraph_adj.mpr ⟨hpq, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inl (hA_sd i hiV)⟩⟩)
    | inB j =>
      by_cases hjb : j = ctx.bStar
      · exact ⟨.pabLast, hpabLast hpq (by simp [oddInvLast, hjb])⟩
      · by_cases hjV : j ∈ ctx.V_B
        · exact hst_SB (ctx.hcovSB_z₂V ⟨j, hjV⟩) (by simp)
        · have hjU : j ∈ ctx.U_B := (ctx.hUV_B_cov j).resolve_left hjb |>.resolve_right hjV
          exact hsw_of (switchedBipartiteGraph_adj.mpr ⟨hpq, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inl ⟨rfl, Or.inr (Finset.mem_image_of_mem _ hjU)⟩⟩)
    | inC k =>
      by_cases hk : k ∈ ctx.C₀
      · exact hcy_AC (ctx.hcovAC_xC k hk) (by simp)
      · exact hcy_BC (ctx.hcovBC_xC k
          ((Finset.mem_union.mp (ctx.hC_union ▸ Finset.mem_univ k)).resolve_left hk)) (by simp)
  | inA i =>
    cases q with
    | a | b | c | x => simp at hrank
    | inA j =>
      have hij : i ≠ j := fun h' ↦ hpq (congrArg OddVert.inA h')
      by_cases hinv : oddInvLast ctx (.inA i) = .inA j
      · exact ⟨.pabLast, hpabLast hpq hinv⟩
      · exact hst_SA (ctx.hcovSA_LL i j hij fun u' hs ↦
          hinv ((oddInvLast_inA_iff ctx i j).mpr ⟨u', hs⟩)) (by simp [hij])
    | inB j =>
      exact hsw_of (switchedBipartiteGraph_adj.mpr ⟨hpq,
        Or.inl ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩)
    | inC k => exact hcy_AC (ctx.hcovAC_LC i k) (by simp)
  | inB j =>
    cases q with
    | a | b | c | x | inA _ => simp at hrank
    | inB j₂ =>
      have hij : j ≠ j₂ := fun h' ↦ hpq (congrArg OddVert.inB h')
      by_cases hinv : oddInvLast ctx (.inB j) = .inB j₂
      · exact ⟨.pabLast, hpabLast hpq hinv⟩
      · exact hst_SB (ctx.hcovSB_LL j j₂ hij fun u' hs ↦
          hinv ((oddInvLast_inB_iff ctx j j₂).mpr ⟨u', hs⟩)) (by simp [hij])
    | inC k => exact hcy_BC (ctx.hcovBC_LC j k) (by simp)
  | inC k =>
    cases q with
    | a | b | c | x | inA _ | inB _ => simp at hrank
    | inC k₂ =>
      obtain ⟨t, ht⟩ := ctx.hcovSC_CC k k₂ (fun h' ↦ hpq (congrArg OddVert.inC h'))
      exact ⟨.sc t, hsc hpq ht⟩

/-- Every distinct pair of vertices in `OddVert h` is matched by some color in `oddM ctx`. -/
theorem oddM_cov {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (p q : OddVert h) (hpq : p ≠ q) : ∃ γ, (oddM ctx γ).Adj p q := by
  rcases le_total p.rank q.rank with h' | h'
  · exact oddM_cov_rank_le ctx p q h' hpq
  · obtain ⟨γ, hγ⟩ := oddM_cov_rank_le ctx q p h' hpq.symm; exact ⟨γ, hγ.symm⟩

/-- Every edge incident to `.a` in `oddM ctx` has family `.pbc`, `.sb`, `.sc`, or `.o`. -/
theorem oddM_adj_a_family {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    {γ : OddColor h} {w : OddVert h} (hadj : (oddM ctx γ).Adj .a w) :
    γ.family = .pbc ∨ γ.family = .sb ∨ γ.family = .sc ∨ γ.family = .o := by
  have hfam := (oddM_adj_fam ctx γ .a w hadj).trans (oddFam_eq ctx .a w (by cases w <;> simp))
  cases w <;> first
    | exact (hadj.ne rfl).elim
    | (dsimp only [oddFamUpper] at hfam; try split_ifs at hfam) <;> simp [hfam]

/-- Every edge incident to `.b` in `oddM ctx` has family `.pac`, `.sa`, `.sc`, or `.o`. -/
theorem oddM_adj_b_family {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    {γ : OddColor h} {w : OddVert h} (hadj : (oddM ctx γ).Adj .b w) :
    γ.family = .pac ∨ γ.family = .sa ∨ γ.family = .sc ∨ γ.family = .o := by
  have hfam : γ.family = oddFam ctx s(.b, w) := oddM_adj_fam ctx γ .b w hadj
  cases w with
  | a =>
    rw [Sym2.eq_swap, oddFam_eq ctx _ _ (by simp)] at hfam
    simp [oddFamUpper] at hfam; simp [hfam]
  | b => exact (hadj.ne rfl).elim
  | c | x | inA _ | inB _ | inC _ =>
    rw [oddFam_eq ctx _ _ (by simp)] at hfam
    dsimp only [oddFamUpper] at hfam; try split_ifs at hfam
    all_goals simp [hfam]

/-- Every edge incident to `.c` in `oddM ctx` has family `.pabSw`, `.pabLast`, `.sa`, `.sb`, or
`.o`. -/
theorem oddM_adj_c_family {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    {γ : OddColor h} {w : OddVert h} (hadj : (oddM ctx γ).Adj .c w) :
    γ.family = .pabSw ∨ γ.family = .pabLast ∨ γ.family = .sa ∨ γ.family = .sb ∨ γ.family = .o := by
  have hfam : γ.family = oddFam ctx s(.c, w) := oddM_adj_fam ctx γ .c w hadj
  cases w with
  | a | b =>
    rw [Sym2.eq_swap, oddFam_eq ctx _ _ (by simp)] at hfam
    simp [oddFamUpper] at hfam; simp [hfam]
  | c => exact (hadj.ne rfl).elim
  | x | inA _ | inB _ | inC _ =>
    rw [oddFam_eq ctx _ _ (by simp)] at hfam
    dsimp only [oddFamUpper] at hfam; try split_ifs at hfam
    all_goals simp [hfam]

/-- Every color in the `A`-palette (`pabSw`, `pabLast`, `pac`, `sa`) is incident to `.inA i`. -/
theorem oddM_exists_adj_inA {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (i : Fin (2 * h - 1)) {γ : OddColor h}
    (hγ : γ.family = .pabSw ∨ γ.family = .pabLast ∨ γ.family = .pac ∨ γ.family = .sa) :
    ∃ w : OddVert h, (oddM ctx γ).Adj (.inA i) w := by
  cases γ with
  | pabSw t =>
    obtain ⟨w, hw, _⟩ := ctx.hsw_cov (t.cast (by omega)) (.inA i)
      (Finset.mem_union.mpr <| Or.inl <| Finset.mem_union.mpr <| Or.inl <|
        Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨w, hw⟩
  | pabLast => exact ⟨oddInvLast ctx (.inA i),
      graphOfInvol_adj.mpr ⟨(oddInvLast_inA_ne ctx i).symm, rfl⟩⟩
  | pac t => exact ⟨oddιAC h (ctx.σAC t (.L i)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.hσAC_covL t i, rfl⟩⟩
  | sa t => exact ⟨oddιSA h (ctx.σSA t (.L i)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.hσSA_covL t i, rfl⟩⟩
  | _ => simp at hγ

/-- Every color in the `B`-palette (`pabSw`, `pabLast`, `pbc`, `sb`) is incident to `.inB j`. -/
theorem oddM_exists_adj_inB {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (j : Fin (2 * h - 1)) {γ : OddColor h}
    (hγ : γ.family = .pabSw ∨ γ.family = .pabLast ∨ γ.family = .pbc ∨ γ.family = .sb) :
    ∃ w : OddVert h, (oddM ctx γ).Adj (.inB j) w := by
  cases γ with
  | pabSw t =>
    obtain ⟨w, hw, _⟩ := ctx.hsw_cov (t.cast (by omega)) (.inB j)
      (Finset.mem_union.mpr <| Or.inl <| Finset.mem_union.mpr <| Or.inr <|
        Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨w, hw⟩
  | pabLast => exact ⟨oddInvLast ctx (.inB j),
      graphOfInvol_adj.mpr ⟨(oddInvLast_inB_ne ctx j).symm, rfl⟩⟩
  | pbc t => exact ⟨oddιBC h (ctx.σBC t (.L j)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.hσBC_covL t j, rfl⟩⟩
  | sb t => exact ⟨oddιSB h (ctx.σSB t (.L j)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.hσSB_covL t j, rfl⟩⟩
  | _ => simp at hγ

/-- Every color in the `C`-palette (`pac`, `pbc`, `sc`) is incident to `.inC k`. -/
theorem oddM_exists_adj_inC {h : ℕ} {hh : 2 ≤ h} (ctx : OddLeavesCtx h hh)
    (k : Fin (2 * h)) {γ : OddColor h}
    (hγ : γ.family = .pac ∨ γ.family = .pbc ∨ γ.family = .sc) :
    ∃ w : OddVert h, (oddM ctx γ).Adj (.inC k) w := by
  cases γ with
  | pac t => exact ⟨oddιAC h (ctx.σAC t (.C k)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.hσAC_covC t k, rfl⟩⟩
  | pbc t => exact ⟨oddιBC h (ctx.σBC t (.C k)),
      (liftGraphOfInvol_adj_img _ _ _ _ _).mpr ⟨ctx.hσBC_covC t k, rfl⟩⟩
  | sc t => exact ⟨ctx.σSC t (.inC k), graphOfInvol_adj.mpr ⟨(ctx.hσSC_covC t k).symm, rfl⟩⟩
  | _ => simp at hγ

end OddLeavesMatch

end Papers.arxiv_2610_21036
