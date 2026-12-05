module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Nonisomorphic Graphs Can
   Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards", arXiv:2608.11930,
   https://arxiv.org/abs/2608.11930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11930.AltSixGadget
public import Papers.arxiv_2608_11930.Main
public import Papers.arxiv_2608_11930.SeventyEightGadget
public import PaperLib.Combinatorics.SimpleGraph.VertexDeck

import Mathlib.Tactic.FinCases

/-!
# Explicit 234-Vertex Pair from Alternative 6-Port Seed `C_5 ⊔ K_1` (`arXiv:2608.11930`)

Formalizes the 234-vertex connected nonisomorphic pair `(altSixGraphG, altSixGraphH)` at `t = 27`
built from the alternative 6-port seed `C_5 ⊔ K_1`, proving equal degree sequences and exact
common-card overlap `155 > 154 = Q(234)` from Section 4 (`\label{sec:experiment}`,
`\label{tab:checks}` row 4) of Sergey Ivanov, *"Nonisomorphic Graphs Can Share an Arbitrarily
Large Fraction of Their Vertex-Deleted Cards"* (`arXiv:2608.11930`,
`Common_Card_Overlap_Fixed_r_v4.tex`).

## Main declarations

* `Papers.arxiv_2608_11930.altSixOrder`, `Papers.arxiv_2608_11930.altSixOrder_val`:
  order `6t + 21 + 51` and numerical check `234`, `155 > 154 = Q(234)` at `t = 27`.
* `Papers.arxiv_2608_11930.altSixGraphG`, `Papers.arxiv_2608_11930.altSixGraphH`:
  the explicit 234-vertex graphs on `Fin 234`.
* `Papers.arxiv_2608_11930.altSixGraphG_connected`,
  `Papers.arxiv_2608_11930.altSixGraphH_connected`,
  `Papers.arxiv_2608_11930.altSixGraph_not_iso`,
  `Papers.arxiv_2608_11930.altSixGraph_sameDegreeSequence`,
  `Papers.arxiv_2608_11930.altSixGraph_deckOverlap_ge`,
  `Papers.arxiv_2608_11930.altSixGraph_deckOverlap_gt_bbfQ`,
  `Papers.arxiv_2608_11930.altSixGraph_deckOverlap_eq`,
  `Papers.arxiv_2608_11930.altSix_234`:
  full proof that `(altSixGraphG, altSixGraphH)` is connected, nonisomorphic, has the same degree
  sequence, and has exact common-card overlap `155 > 154 = Q(234)`.

## Source correspondence

* Section 4 (`\label{sec:experiment}`, `\label{tab:checks}` row 4): all declarations above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11930

/-! ### Explicit 234-Vertex Pair and Exact Overlap `155` (`tab:checks` row 4) -/

section AltSix234

/-- Order `n'_{6, t} = 6t + 21 + C'_6` for the alternative 6-port construction. -/
noncomputable def altSixOrder (t : ℕ) : ℕ :=
  6 * t + 3 * 7 + altSixNonportCount

/-- Numerical check at `r = 6` and `t = 27`: `altSixOrder 27 = 234`,
`overlapLowerBound 3 27 = 155`, and `bbfQ 234 = 154`. -/
theorem altSixOrder_val :
    altSixOrder 27 = 234 ∧
    overlapLowerBound 3 27 = 155 ∧
    2 * ((altSixOrder 27 - 1) / 3) = 154 := by
  rw [altSixOrder, altSixNonportCount_val, overlapLowerBound_three]
  omega

/-- Port-class size vector `(28, 29, 30, 31, 32, 33)` for the 234-vertex graph `G`. -/
def altSixSizesG : Fin 6 → ℕ := aVec 3 27

/-- Port-class size vector `(29, 28, 30, 31, 32, 33)` for the 234-vertex graph `H`. -/
def altSixSizesH : Fin 6 → ℕ := bVec 3 27

/-- The 234-vertex blowup with `altSixSizesG` has cardinality `234`. -/
theorem card_altSixBlowupVertex_G :
    Fintype.card (AltSixBlowupVertex altSixSizesG) = 234 := by
  rw [card_altSixBlowupVertex]
  change (∑ i : Fin (2 * 3), aVec 3 27 i) + 51 = 234
  rw [sum_aVec]

/-- The 234-vertex blowup with `altSixSizesH` has cardinality `234`. -/
theorem card_altSixBlowupVertex_H :
    Fintype.card (AltSixBlowupVertex altSixSizesH) = 234 := by
  rw [card_altSixBlowupVertex]
  change (∑ i : Fin (2 * 3), bVec 3 27 i) + 51 = 234
  rw [sum_bVec]

/-- The 234-vertex graph `G` constructed from seed `C_5 ⊔ K_1` at `t = 27`. -/
noncomputable def altSixGraphG : SimpleGraph (Fin 234) :=
  (altSixBlowupGraph altSixSizesG).overFin card_altSixBlowupVertex_G

/-- The 234-vertex graph `H` constructed from seed `C_5 ⊔ K_1` at `t = 27`. -/
noncomputable def altSixGraphH : SimpleGraph (Fin 234) :=
  (altSixBlowupGraph altSixSizesH).overFin card_altSixBlowupVertex_H

/-- Graph isomorphism between `altSixGraphG` and `altSixBlowupGraph altSixSizesG`. -/
noncomputable def altSixGraphG_iso_blowup :
    altSixGraphG ≃g altSixBlowupGraph altSixSizesG :=
  ((altSixBlowupGraph altSixSizesG).overFinIso card_altSixBlowupVertex_G).symm

/-- Graph isomorphism between `altSixGraphH` and `altSixBlowupGraph altSixSizesH`. -/
noncomputable def altSixGraphH_iso_blowup :
    altSixGraphH ≃g altSixBlowupGraph altSixSizesH :=
  ((altSixBlowupGraph altSixSizesH).overFinIso card_altSixBlowupVertex_H).symm

/-- The 234-vertex graph `altSixGraphG` is connected. -/
theorem altSixGraphG_connected : altSixGraphG.Connected :=
  altSixGraphG_iso_blowup.connected_iff.mpr (altSixBlowupGraph_connected altSixSizesG)

/-- The 234-vertex graph `altSixGraphH` is connected. -/
theorem altSixGraphH_connected : altSixGraphH.Connected :=
  altSixGraphH_iso_blowup.connected_iff.mpr (altSixBlowupGraph_connected altSixSizesH)

private lemma altSixSizesG_eq (i : Fin 6) : altSixSizesG i = 27 + i.1 + 1 :=
  aVec_def 3 27 i

private lemma altSixSizesH_eq (i : Fin 6) : altSixSizesH i = 27 + (swap01 3 i).1 + 1 :=
  (bVec_apply 3 27 i).trans (aVec_def 3 27 (swap01 3 i))

private lemma altSixSizesG_ge28 (i : Fin 6) : 28 ≤ altSixSizesG i := by
  rw [altSixSizesG_eq]; omega

private lemma altSixSizesH_ge28 (i : Fin 6) : 28 ≤ altSixSizesH i := by
  exact altSixSizesG_ge28 (swap01 3 i)

/-- The 234-vertex graphs `altSixGraphG` and `altSixGraphH` are nonisomorphic. -/
theorem altSixGraph_not_iso : IsEmpty (altSixGraphG ≃g altSixGraphH) := by
  refine ⟨fun φ ↦ ?_⟩
  have hiso : Nonempty (altSixBlowupGraph altSixSizesG ≃g altSixBlowupGraph altSixSizesH) :=
    ⟨altSixGraphG_iso_blowup.symm.trans (φ.trans altSixGraphH_iso_blowup)⟩
  obtain ⟨σ, hσ, hsizes⟩ :=
    (altSixBlowup_iso_iff (fun i ↦ by have := altSixSizesG_ge28 i; omega)
      (fun i ↦ by have := altSixSizesH_ge28 i; omega)).mp hiso
  have hswap : σ = swap01 3 := by
    ext i
    have hi := hsizes i
    rw [altSixSizesG_eq, altSixSizesH_eq] at hi
    have hval : i.1 = (swap01 3 (σ i)).1 := by omega
    have hact := congrArg (swap01 3) (Fin.ext hval)
    rw [swap01_self] at hact
    exact congrArg Fin.val hact.symm
  rw [hswap, sign_swap01 (k := 3) (by omega)] at hσ
  cases hσ

/-- The 234-vertex graphs `altSixGraphG` and `altSixGraphH` have the same degree sequence. -/
theorem altSixGraph_sameDegreeSequence :
    SimpleGraph.SameDegreeSequence altSixGraphG altSixGraphH := by
  have h1 := altSixGraphG_iso_blowup.sameDegreeSequence
  have h2 := altSixGraphH_iso_blowup.symm.sameDegreeSequence
  have hmid := altSixBlowupGraph_sameDegreeSequence_of_perm (swap01 3)
    (aVec_eq_bVec_swap01 3 27)
  exact h1.trans (hmid.trans h2)

private noncomputable def altSixGoodPortSet : Finset (AltSixBlowupVertex altSixSizesG) := by
  classical
  exact Finset.univ.filter fun v ↦
    match v with
    | .port j _ => 0 < j.1
    | _ => False

private lemma mem_altSixGoodPortSet_iff {v : AltSixBlowupVertex altSixSizesG} :
    v ∈ altSixGoodPortSet ↔ ∃ j u, v = .port j u ∧ 0 < j.1 := by
  classical
  rw [altSixGoodPortSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  cases v with
  | port j u => exact ⟨fun hj ↦ ⟨j, u, rfl, hj⟩, fun ⟨_, _, h, hj'⟩ ↦ by cases h; exact hj'⟩
  | pair _ => exact ⟨fun h ↦ False.elim h, fun ⟨_, _, h, _⟩ ↦ by cases h⟩
  | sel _ => exact ⟨fun h ↦ False.elim h, fun ⟨_, _, h, _⟩ ↦ by cases h⟩

private lemma card_altSixGoodPortSet : altSixGoodPortSet.card = 155 := by
  classical
  let posPorts : Finset (Fin 6) := Finset.univ.filter (fun j : Fin 6 ↦ 0 < j.1)
  let e : {v : AltSixBlowupVertex altSixSizesG // v ∈ altSixGoodPortSet} ≃
      Σ j : posPorts, Fin (altSixSizesG j.1) :=
    { toFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | .port j u, hv => ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            obtain ⟨_, _, heq, hj'⟩ := mem_altSixGoodPortSet_iff.mp hv
            rw [(altSixBlowupPort_inj_val heq).1]; exact hj'⟩⟩, u⟩
        | .pair _, hv => False.elim (by simp [altSixGoodPortSet] at hv)
        | .sel _, hv => False.elim (by simp [altSixGoodPortSet] at hv)
      invFun := fun ⟨⟨j, hj⟩, u⟩ ↦
        ⟨.port j u, mem_altSixGoodPortSet_iff.mpr ⟨j, u, rfl, (Finset.mem_filter.mp hj).2⟩⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨_, _⟩ | _ | _ <;> [rfl; exact False.elim (by simp [altSixGoodPortSet] at hv);
          exact False.elim (by simp [altSixGoodPortSet] at hv)]
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ j : posPorts, altSixSizesG j.1) = ∑ j ∈ posPorts, altSixSizesG j :=
    Finset.sum_coe_sort posPorts altSixSizesG
  have hsum_pos : ∑ j ∈ posPorts, altSixSizesG j = overlapLowerBound 3 27 := by
    change ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * 3) ↦ 0 < j.1), aVec 3 27 j =
      overlapLowerBound 3 27
    exact sum_aVec_pos (k := 3) (by omega) 27
  rw [hsum, hsum_pos, overlapLowerBound_three]

private def altSixMatchGoodPort :
    AltSixBlowupVertex altSixSizesG → AltSixBlowupVertex altSixSizesH
  | .port j u =>
      if hj1 : j.1 = 1 then
        .port ⟨0, by omega⟩ (Fin.cast (by rw [altSixSizesH, bVec_zero (by omega), altSixSizesG,
          aVec_def, hj1]) u)
      else if hj2 : 2 ≤ j.1 then
        .port j (Fin.cast (by rw [altSixSizesH, bVec_of_two_le (by omega) 27 hj2, altSixSizesG,
          aVec_def]) u)
      else .sel ⟨altSixSeed, altSixSeed_mem_altSixOrbit⟩
  | .pair _ => .sel ⟨altSixSeed, altSixSeed_mem_altSixOrbit⟩
  | .sel _ => .sel ⟨altSixSeed, altSixSeed_mem_altSixOrbit⟩

private lemma altSixMatchGoodPort_injOn :
    Set.InjOn altSixMatchGoodPort altSixGoodPortSet := by
  intro v₁ hv₁ v₂ hv₂ hEq
  obtain ⟨j₁, u₁, rfl, hj₁⟩ := mem_altSixGoodPortSet_iff.mp (Finset.mem_coe.mp hv₁)
  obtain ⟨j₂, u₂, rfl, hj₂⟩ := mem_altSixGoodPortSet_iff.mp (Finset.mem_coe.mp hv₂)
  by_cases h11 : j₁.1 = 1 <;> by_cases h21 : j₂.1 = 1
  · simp only [altSixMatchGoodPort, h11, ↓reduceDIte, h21] at hEq
    have hu := (altSixBlowupPort_inj_val hEq).2
    simp only [Fin.val_cast] at hu
    exact altSixBlowupPort_eq_of_eq (Fin.ext (by omega)) hu
  · have h22 : 2 ≤ j₂.1 := by omega
    simp only [altSixMatchGoodPort, h11, ↓reduceDIte, h21, h22] at hEq
    have hval := congrArg Fin.val (altSixBlowupPort_inj_val hEq).1
    simp at hval; omega
  · have h12 : 2 ≤ j₁.1 := by omega
    simp only [altSixMatchGoodPort, h11, ↓reduceDIte, h12, h21] at hEq
    have hval := congrArg Fin.val (altSixBlowupPort_inj_val hEq).1
    simp at hval; omega
  · have h12 : 2 ≤ j₁.1 := by omega
    have h22 : 2 ≤ j₂.1 := by omega
    simp only [altSixMatchGoodPort, h11, ↓reduceDIte, h12, h21, h22] at hEq
    have hpair := altSixBlowupPort_inj_val hEq
    simp only [Fin.val_cast] at hpair
    exact altSixBlowupPort_eq_of_eq hpair.1 hpair.2

private noncomputable def altSixGoodPortCardIso
    (v : AltSixBlowupVertex altSixSizesG) (hv : v ∈ altSixGoodPortSet) :
    (altSixBlowupGraph altSixSizesG).vertexCard v ≃g
      (altSixBlowupGraph altSixSizesH).vertexCard (altSixMatchGoodPort v) := by
  cases v with
  | pair _ => exact False.elim (by simp [altSixGoodPortSet] at hv)
  | sel _ => exact False.elim (by simp [altSixGoodPortSet] at hv)
  | port j u =>
    have hj : 0 < j.1 := by
      obtain ⟨j', _, heq, hj'⟩ := mem_altSixGoodPortSet_iff.mp hv
      rw [(altSixBlowupPort_inj_val heq).1]; exact hj'
    by_cases hj1 : j.1 = 1
    · have htarget : altSixMatchGoodPort (.port j u) =
          .port ⟨0, by omega⟩ (Fin.cast (by rw [altSixSizesH, bVec_zero (by omega), altSixSizesG,
            aVec_def, hj1]) u) := by simp [altSixMatchGoodPort, hj1]
      rw [htarget]
      have hab : ∀ i : Fin 6,
          Function.update altSixSizesG j (altSixSizesG j - 1) i =
            Function.update altSixSizesH ⟨0, by omega⟩ (altSixSizesH ⟨0, by omega⟩ - 1)
              ((1 : Equiv.Perm (Fin 6)) i) := by
        intro i; rw [Equiv.Perm.coe_one, id_eq]
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0
          have hij : (⟨0, by omega⟩ : Fin 6) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hij, Function.update_self, altSixSizesG, aVec_def,
            altSixSizesH, bVec_zero (by omega)]; simp
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self, Function.update_of_ne hi0]
            have hi1 : i = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hi1, altSixSizesG, aVec_def, altSixSizesH, bVec_one (by omega)]; simp
          · rw [Function.update_of_ne hij, Function.update_of_ne hi0]
            have hi2 : 2 ≤ i.1 := by
              by_contra hlt
              rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h0 | h1
              · exact hi0 (Fin.ext h0)
              · exact hij (Fin.ext (by omega))
            rw [altSixSizesH, bVec_of_two_le (by omega) 27 hi2, altSixSizesG, aVec_def]
      exact (altSixBlowupVertexCardPortIso altSixSizesG j u).trans
        ((altSixBlowupIsoOfEvenPerm (1 : Equiv.Perm (Fin 6)) Equiv.Perm.sign_one hab).trans
          (altSixBlowupVertexCardPortIso altSixSizesH ⟨0, by omega⟩ _).symm)
    · have hj2 : 2 ≤ j.1 := by omega
      have htarget : altSixMatchGoodPort (.port j u) =
          .port j (Fin.cast (by rw [altSixSizesH, bVec_of_two_le (by omega) 27 hj2, altSixSizesG,
            aVec_def]) u) := by simp [altSixMatchGoodPort, hj1, hj2]
      rw [htarget]
      let jPrev : Fin 6 := ⟨j.1 - 1, by omega⟩
      have hjPrev_ne : jPrev ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp [jPrev] at this; omega
      let σ : Equiv.Perm (Fin 6) := swap01 3 * Equiv.swap jPrev j
      have hσ : Equiv.Perm.sign σ = 1 := by
        rw [Equiv.Perm.sign_mul, sign_swap01 (k := 3) (by omega),
          Equiv.Perm.sign_swap hjPrev_ne]
        decide
      have hswapj : swap01 3 j = j := swap01_apply_of_two_le (by omega) hj2
      have hswap_ne_j : ∀ x : Fin 6, x ≠ j → swap01 3 x ≠ j := fun x hx h ↦
        hx ((swap01 3).injective (h.trans hswapj.symm))
      have hab : ∀ i : Fin 6,
          Function.update altSixSizesG j (altSixSizesG j - 1) i =
            Function.update altSixSizesH j (altSixSizesH j - 1) (σ i) := by
        intro i
        by_cases hijP : i = jPrev
        · subst i
          rw [Function.update_of_ne hjPrev_ne]
          have hσP : σ jPrev = j := by
            change swap01 3 (Equiv.swap jPrev j jPrev) = j
            rw [Equiv.swap_apply_left, hswapj]
          rw [hσP, Function.update_self, altSixSizesH, bVec_of_two_le (by omega) 27 hj2,
            altSixSizesG, aVec_def]
          dsimp [jPrev]; omega
        · by_cases hij : i = j
          · subst i
            rw [Function.update_self]
            have hσj : σ j = swap01 3 jPrev := by
              change swap01 3 (Equiv.swap jPrev j j) = swap01 3 jPrev
              rw [Equiv.swap_apply_right]
            rw [hσj, Function.update_of_ne (hswap_ne_j jPrev hjPrev_ne)]
            change aVec 3 27 j - 1 = bVec 3 27 (swap01 3 jPrev)
            rw [← aVec_eq_bVec_swap01, aVec_def, aVec_def]; dsimp [jPrev]; omega
          · rw [Function.update_of_ne hij]
            have hσi : σ i = swap01 3 i := by
              change swap01 3 (Equiv.swap jPrev j i) = swap01 3 i
              rw [Equiv.swap_apply_of_ne_of_ne hijP hij]
            rw [hσi, Function.update_of_ne (hswap_ne_j i hij)]
            exact aVec_eq_bVec_swap01 3 27 i
      exact (altSixBlowupVertexCardPortIso altSixSizesG j u).trans
        ((altSixBlowupIsoOfEvenPerm σ hσ hab).trans
          (altSixBlowupVertexCardPortIso altSixSizesH j _).symm)

/-- Lower bound `155 ≤ altSixGraphG.deckOverlap altSixGraphH` (`tab:checks` row 4). -/
theorem altSixGraph_deckOverlap_ge : 155 ≤ altSixGraphG.deckOverlap altSixGraphH := by
  let eG : Fin 234 ≃ AltSixBlowupVertex altSixSizesG := altSixGraphG_iso_blowup.toEquiv
  let eH : Fin 234 ≃ AltSixBlowupVertex altSixSizesH := altSixGraphH_iso_blowup.toEquiv
  let S : Finset (Fin 234) := altSixGoodPortSet.map eG.symm.toEmbedding
  have hS : S.card = 155 := by rw [Finset.card_map, card_altSixGoodPortSet]
  rw [← hS]
  let ι : Fin 234 → Fin 234 := fun x ↦ eH.symm (altSixMatchGoodPort (eG x))
  refine SimpleGraph.le_deckOverlap_of_injOn
      (G := altSixGraphG) (H := altSixGraphH) (S := S) (ι := ι) ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, S] at hx hy
    rcases hx with ⟨vx, hvx, rfl⟩; rcases hy with ⟨vy, hvy, rfl⟩
    have hxy' : ι (eG.symm vx) = ι (eG.symm vy) := hxy
    dsimp [ι] at hxy'
    rw [eG.apply_symm_apply, eG.apply_symm_apply] at hxy'
    rw [altSixMatchGoodPort_injOn hvx hvy (eH.symm.injective hxy')]
  · intro x hx
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, S] at hx
    rcases hx with ⟨v, hv, rfl⟩
    let ψ := altSixGoodPortCardIso v hv
    have e1 : altSixGraphG.vertexCard (eG.symm v) ≃g
        (altSixBlowupGraph altSixSizesG).vertexCard v := by
      have h := altSixGraphG_iso_blowup.vertexCard (eG.symm v)
      have happly : altSixGraphG_iso_blowup (eG.symm v) = v := eG.apply_symm_apply v
      rwa [happly] at h
    have e2 : (altSixBlowupGraph altSixSizesH).vertexCard (altSixMatchGoodPort v) ≃g
        altSixGraphH.vertexCard (ι (eG.symm v)) := by
      have h := altSixGraphH_iso_blowup.symm.vertexCard (altSixMatchGoodPort v)
      have happly : altSixGraphH_iso_blowup.symm (altSixMatchGoodPort v) = ι (eG.symm v) := by
        change eH.symm (altSixMatchGoodPort v) =
          eH.symm (altSixMatchGoodPort (eG (eG.symm v)))
        rw [eG.apply_symm_apply]
      rwa [happly] at h
    exact ⟨e1.trans (ψ.trans e2)⟩

/-- The overlap of `altSixGraphG` and `altSixGraphH` strictly exceeds `bbfQ 234 = 154`. -/
theorem altSixGraph_deckOverlap_gt_bbfQ : bbfQ 234 < altSixGraphG.deckOverlap altSixGraphH := by
  have hq : bbfQ 234 = 154 := by rw [bbfQ_def]
  rw [hq]
  exact Nat.lt_of_lt_of_le (by decide) altSixGraph_deckOverlap_ge

private lemma altSix_pair_sep_avoid (q₀ : Option (PairVert 6)) {i j : Fin 6} (hij : i ≠ j) :
    ∃ q : PairVert 6, some q ≠ q₀ ∧ i ∈ q.1 ∧ j ∉ q.1 := by
  revert q₀ i j hij; decide

private lemma ncard_altSix_pair_ge68 {a : Fin 6 → ℕ} (ha : ∀ i, 28 ≤ a i) (q : PairVert 6) :
    68 ≤ ((altSixBlowupGraph a).neighborSet (.pair q)).ncard := by
  rw [SimpleGraph.ncard_neighborSet, altSixBlowupGraph_degree_pair]
  have h2 : q.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag q.1 q.2
  have hsum : 56 ≤ ∑ i ∈ q.1.toFinset, a i := by
    calc 56 = ∑ _i ∈ q.1.toFinset, 28 := by simp [h2]
      _ ≤ ∑ i ∈ q.1.toFinset, a i := Finset.sum_le_sum fun i _ ↦ ha i
  omega

private lemma altSix_card_deg_le5_iff {a : Fin 6 → ℕ} (ha : ∀ i, 28 ≤ a i)
    (v₀ : AltSixBlowupVertex a) (u : {w : AltSixBlowupVertex a // w ≠ v₀}) :
    (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ≤ 5 ↔ ∃ i k, u.1 = .port i k := by
  rw [ncard_neighborSet_vertexCard_lt_of_ne, SimpleGraph.ncard_neighborSet]
  cases hu : u.1 with
  | port i k =>
    rw [altSixBlowupGraph_degree_port]
    split_ifs <;> exact ⟨fun _ ↦ ⟨i, k, rfl⟩, fun _ ↦ by omega⟩
  | pair q =>
    have h68 := ncard_altSix_pair_ge68 ha q
    rw [SimpleGraph.ncard_neighborSet] at h68
    split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, _, h⟩ ↦ by cases h⟩
  | sel F =>
    rw [altSixBlowupGraph_degree_sel]
    split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, _, h⟩ ↦ by cases h⟩

private lemma altSix_card_deg_sel_iff {a : Fin 6 → ℕ} (ha : ∀ i, 28 ≤ a i)
    (v₀ : AltSixBlowupVertex a) (u : {w : AltSixBlowupVertex a // w ≠ v₀}) :
    (39 ≤ (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ∧
      (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ≤ 40) ↔ ∃ F, u.1 = .sel F := by
  rw [ncard_neighborSet_vertexCard_lt_of_ne, SimpleGraph.ncard_neighborSet]
  cases hu : u.1 with
  | port i k =>
    rw [altSixBlowupGraph_degree_port]
    split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, h⟩ ↦ by cases h⟩
  | pair q =>
    have h68 := ncard_altSix_pair_ge68 ha q
    rw [SimpleGraph.ncard_neighborSet] at h68
    split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, h⟩ ↦ by cases h⟩
  | sel F =>
    rw [altSixBlowupGraph_degree_sel]
    split_ifs <;> exact ⟨fun _ ↦ ⟨F, rfl⟩, fun _ ↦ by omega⟩

private lemma altSix_card_deg_ge67_iff {a : Fin 6 → ℕ} (ha : ∀ i, 28 ≤ a i)
    (v₀ : AltSixBlowupVertex a) (u : {w : AltSixBlowupVertex a // w ≠ v₀}) :
    67 ≤ (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ↔ ∃ q, u.1 = .pair q := by
  rw [ncard_neighborSet_vertexCard_lt_of_ne, SimpleGraph.ncard_neighborSet]
  cases hu : u.1 with
  | port i k =>
    rw [altSixBlowupGraph_degree_port]
    split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, h⟩ ↦ by cases h⟩
  | pair q =>
    have h68 := ncard_altSix_pair_ge68 ha q
    rw [SimpleGraph.ncard_neighborSet] at h68
    split_ifs <;> exact ⟨fun _ ↦ ⟨q, rfl⟩, fun _ ↦ by omega⟩
  | sel F =>
    rw [altSixBlowupGraph_degree_sel]
    split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, h⟩ ↦ by cases h⟩

private lemma altSix_count_deg_le5 {a : Fin 6 → ℕ} (ha : ∀ i, 28 ≤ a i)
    (v₀ : AltSixBlowupVertex a) :
    (Finset.univ.filter fun u : {w : AltSixBlowupVertex a // w ≠ v₀} ↦
      (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ≤ 5).card =
        match v₀ with
        | .port _ _ => (∑ i : Fin 6, a i) - 1
        | .pair _ => ∑ i : Fin 6, a i
        | .sel _ => ∑ i : Fin 6, a i := by
  classical
  have hcard :
      (Finset.univ.filter fun u : {w : AltSixBlowupVertex a // w ≠ v₀} ↦
        (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ≤ 5).card =
      Fintype.card {u : {w : AltSixBlowupVertex a // w ≠ v₀} // ∃ i k, u.1 = .port i k} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u, (altSix_card_deg_le5_iff ha v₀ u).mp (Finset.mem_filter.mp hu).2⟩
        invFun := fun ⟨u, hu⟩ ↦
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (altSix_card_deg_le5_iff ha v₀ u).mpr hu⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard]
  cases v₀ with
  | port i₀ k₀ =>
    have e : {u : {w : AltSixBlowupVertex a // w ≠ .port i₀ k₀} // ∃ i k, u.1 = .port i k} ≃
        {p : Σ i : Fin 6, Fin (a i) // p ≠ ⟨i₀, k₀⟩} :=
      { toFun := fun ⟨⟨w, hw⟩, h⟩ ↦ match w, hw, h with
          | .port i k, hw, _ => ⟨⟨i, k⟩, fun heq ↦ hw (by cases heq; rfl)⟩
          | .pair _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
          | .sel _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
        invFun := fun ⟨⟨i, k⟩, hk⟩ ↦
          ⟨⟨.port i k, fun heq ↦ hk (by cases heq; rfl)⟩, ⟨i, k, rfl⟩⟩
        left_inv := fun ⟨⟨w, _⟩, h⟩ ↦ by
          rcases w with ⟨_, _⟩ | _ | _ <;> [rfl; exfalso; exfalso] <;>
            rcases h with ⟨_, _, h⟩ <;> cases h
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr e]
    have hsub := SimpleGraph.card_subtype_ne_eq (V := Σ i : Fin 6, Fin (a i)) ⟨i₀, k₀⟩
    rw [Fintype.card_sigma] at hsub; simp [Fintype.card_fin] at hsub ⊢
  | pair q₀ =>
    have e : {u : {w : AltSixBlowupVertex a // w ≠ .pair q₀} // ∃ i k, u.1 = .port i k} ≃
        Σ i : Fin 6, Fin (a i) :=
      { toFun := fun ⟨⟨w, hw⟩, h⟩ ↦ match w, hw, h with
          | .port i k, _, _ => ⟨i, k⟩
          | .pair _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
          | .sel _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
        invFun := fun ⟨i, k⟩ ↦ ⟨⟨.port i k, by simp⟩, ⟨i, k, rfl⟩⟩
        left_inv := fun ⟨⟨w, _⟩, h⟩ ↦ by
          rcases w with ⟨_, _⟩ | _ | _ <;> [rfl; exfalso; exfalso] <;>
            rcases h with ⟨_, _, h⟩ <;> cases h
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]; simp
  | sel s₀ =>
    have e : {u : {w : AltSixBlowupVertex a // w ≠ .sel s₀} // ∃ i k, u.1 = .port i k} ≃
        Σ i : Fin 6, Fin (a i) :=
      { toFun := fun ⟨⟨w, hw⟩, h⟩ ↦ match w, hw, h with
          | .port i k, _, _ => ⟨i, k⟩
          | .pair _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
          | .sel _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
        invFun := fun ⟨i, k⟩ ↦ ⟨⟨.port i k, by simp⟩, ⟨i, k, rfl⟩⟩
        left_inv := fun ⟨⟨w, _⟩, h⟩ ↦ by
          rcases w with ⟨_, _⟩ | _ | _ <;> [rfl; exfalso; exfalso] <;>
            rcases h with ⟨_, _, h⟩ <;> cases h
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]; simp

private lemma altSix_count_deg_sel {a : Fin 6 → ℕ} (ha : ∀ i, 28 ≤ a i)
    (v₀ : AltSixBlowupVertex a) :
    (Finset.univ.filter fun u : {w : AltSixBlowupVertex a // w ≠ v₀} ↦
      39 ≤ (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ∧
      (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ≤ 40).card =
        match v₀ with
        | .port _ _ => 36
        | .pair _ => 36
        | .sel _ => 35 := by
  classical
  have hcard :
      (Finset.univ.filter fun u : {w : AltSixBlowupVertex a // w ≠ v₀} ↦
        39 ≤ (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ∧
        (((altSixBlowupGraph a).vertexCard v₀).neighborSet u).ncard ≤ 40).card =
      Fintype.card {u : {w : AltSixBlowupVertex a // w ≠ v₀} // ∃ F, u.1 = .sel F} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u, (altSix_card_deg_sel_iff ha v₀ u).mp (Finset.mem_filter.mp hu).2⟩
        invFun := fun ⟨u, hu⟩ ↦
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (altSix_card_deg_sel_iff ha v₀ u).mpr hu⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard]
  cases v₀ with
  | port i₀ k₀ =>
    have e : {u : {w : AltSixBlowupVertex a // w ≠ .port i₀ k₀} // ∃ F, u.1 = .sel F} ≃
        altSixOrbit :=
      { toFun := fun x ↦ x.2.choose
        invFun := fun F ↦ ⟨⟨.sel F, by simp⟩, ⟨F, rfl⟩⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Subtype.ext h.choose_spec.symm)
        right_inv := fun F ↦
          (AltSixBlowupVertex.sel.inj
            (Exists.choose_spec (p := fun G ↦
              (AltSixBlowupVertex.sel F : AltSixBlowupVertex a) = .sel G) ⟨F, rfl⟩)).symm }
    rw [Fintype.card_congr e, Fintype.card_coe, altSixOrbit_card]
  | pair q₀ =>
    have e : {u : {w : AltSixBlowupVertex a // w ≠ .pair q₀} // ∃ F, u.1 = .sel F} ≃
        altSixOrbit :=
      { toFun := fun x ↦ x.2.choose
        invFun := fun F ↦ ⟨⟨.sel F, by simp⟩, ⟨F, rfl⟩⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Subtype.ext h.choose_spec.symm)
        right_inv := fun F ↦
          (AltSixBlowupVertex.sel.inj
            (Exists.choose_spec (p := fun G ↦
              (AltSixBlowupVertex.sel F : AltSixBlowupVertex a) = .sel G) ⟨F, rfl⟩)).symm }
    rw [Fintype.card_congr e, Fintype.card_coe, altSixOrbit_card]
  | sel F₀ =>
    have e : {u : {w : AltSixBlowupVertex a // w ≠ .sel F₀} // ∃ F, u.1 = .sel F} ≃
        {F : altSixOrbit // F ≠ F₀} :=
      { toFun := fun x ↦
          ⟨x.2.choose, fun heq ↦ x.1.2 (x.2.choose_spec.trans (congrArg _ heq))⟩
        invFun := fun ⟨F, hF⟩ ↦
          ⟨⟨.sel F, fun heq ↦ hF (AltSixBlowupVertex.sel.inj heq)⟩, ⟨F, rfl⟩⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Subtype.ext h.choose_spec.symm)
        right_inv := fun ⟨F, _⟩ ↦ Subtype.ext (AltSixBlowupVertex.sel.inj
          (Exists.choose_spec (p := fun G ↦
            (AltSixBlowupVertex.sel F : AltSixBlowupVertex a) = .sel G) ⟨F, rfl⟩)).symm }
    rw [Fintype.card_congr e]
    have hcomp := Fintype.card_subtype_compl (fun F : altSixOrbit ↦ F = F₀)
    have huniq : Fintype.card {F : altSixOrbit // F = F₀} = 1 := Fintype.card_unique
    have hsub : Fintype.card {F : altSixOrbit // F ≠ F₀} =
        Fintype.card {F : altSixOrbit // ¬ F = F₀} :=
      Fintype.card_congr (Equiv.refl _)
    rw [hsub, hcomp, huniq, Fintype.card_coe, altSixOrbit_card]

private lemma altSix_ncard_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (H.neighborSet (φ v)).ncard = (G.neighborSet v).ncard := by
  rw [← φ.image_neighborSet, Set.ncard_image_of_injective _ φ.injective]

private lemma altSix_count_filter_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun u : V ↦ P (G.neighborSet u).ncard).card =
      (Finset.univ.filter fun w : W ↦ P (H.neighborSet w).ncard).card := by
  classical
  let e : {u : V // P (G.neighborSet u).ncard} ≃ {w : W // P (H.neighborSet w).ncard} :=
    { toFun := fun u ↦ ⟨φ u.1, by rw [altSix_ncard_eq_of_iso φ]; exact u.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1, by rw [altSix_ncard_eq_of_iso φ.symm]; exact w.2⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1) }
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  let e1 : (Finset.univ.filter fun u : V ↦ P (G.neighborSet u).ncard) ≃
      {u : V // P (G.neighborSet u).ncard} :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e2 : (Finset.univ.filter fun w : W ↦ P (H.neighborSet w).ncard) ≃
      {w : W // P (H.neighborSet w).ncard} :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.card_congr (e1.trans (e.trans e2.symm))

private lemma altSix_nonport_card_parity {a b : Fin 6 → ℕ}
    (ha : ∀ i, 28 ≤ a i) (hb : ∀ i, 28 ≤ b i)
    {v₀ : AltSixBlowupVertex a} {w₀ : AltSixBlowupVertex b}
    (hmatch : (∃ q₀ q₀', v₀ = .pair q₀ ∧ w₀ = .pair q₀') ∨
      (∃ s₀ s₀', v₀ = .sel s₀ ∧ w₀ = .sel s₀'))
    (φ : (altSixBlowupGraph a).vertexCard v₀ ≃g (altSixBlowupGraph b).vertexCard w₀) :
    ∃ τ : Equiv.Perm (Fin 6), Equiv.Perm.sign τ = 1 ∧ ∀ i : Fin 6, a i = b (τ i) := by
  classical
  have ha1 : ∀ i, 1 ≤ a i := fun i ↦ Nat.le_trans (by omega) (ha i)
  have hb1 : ∀ i, 1 ≤ b i := fun i ↦ Nat.le_trans (by omega) (hb i)
  have hv₀_port : ∀ i k, (AltSixBlowupVertex.port i k : AltSixBlowupVertex a) ≠ v₀ := fun i k h ↦ by
    rcases hmatch with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> cases h
  have hw₀_port : ∀ j l, (AltSixBlowupVertex.port j l : AltSixBlowupVertex b) ≠ w₀ := fun j l h ↦ by
    rcases hmatch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
  let optA : Option (PairVert 6) := match v₀ with | .pair q => some q | _ => none
  let optB : Option (PairVert 6) := match w₀ with | .pair q => some q | _ => none
  have hoptA : ∀ q : PairVert 6,
      some q ≠ optA → (AltSixBlowupVertex.pair q : AltSixBlowupVertex a) ≠ v₀ :=
    fun q hq heq ↦ by cases heq; exact hq rfl
  have hoptB : ∀ q : PairVert 6,
      some q ≠ optB → (AltSixBlowupVertex.pair q : AltSixBlowupVertex b) ≠ w₀ :=
    fun q hq heq ↦ by cases heq; exact hq rfl
  have hport_map : ∀ i k, ∃ j l hj, φ ⟨.port i k, hv₀_port i k⟩ = ⟨.port j l, hj⟩ := by
    intro i k
    have hle : (((altSixBlowupGraph b).vertexCard w₀).neighborSet
        (φ ⟨.port i k, hv₀_port i k⟩)).ncard ≤ 5 := by
      rw [altSix_ncard_eq_of_iso φ]; exact (altSix_card_deg_le5_iff ha v₀ _).mpr ⟨i, k, rfl⟩
    obtain ⟨j, l, hjl⟩ := (altSix_card_deg_le5_iff hb w₀ _).mp hle
    exact ⟨j, l, hjl ▸ hw₀_port j l, Subtype.ext hjl⟩
  have hpair_map : ∀ q (hq : AltSixBlowupVertex.pair q ≠ v₀),
      ∃ q' hq', φ ⟨.pair q, hq⟩ = ⟨.pair q', hq'⟩ := fun q hq ↦ by
    have hge : 67 ≤ (((altSixBlowupGraph b).vertexCard w₀).neighborSet
        (φ ⟨.pair q, hq⟩)).ncard := by
      rw [altSix_ncard_eq_of_iso φ]; exact (altSix_card_deg_ge67_iff ha v₀ _).mpr ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := (altSix_card_deg_ge67_iff hb w₀ _).mp hge
    exact ⟨q', hq' ▸ (φ ⟨.pair q, hq⟩).2, Subtype.ext hq'⟩
  have hpair_inv : ∀ q (hq : AltSixBlowupVertex.pair q ≠ w₀),
      ∃ q₁ hq₁, φ.symm ⟨.pair q, hq⟩ = ⟨.pair q₁, hq₁⟩ := fun q hq ↦ by
    have hge : 67 ≤ (((altSixBlowupGraph a).vertexCard v₀).neighborSet
        (φ.symm ⟨.pair q, hq⟩)).ncard := by
      rw [altSix_ncard_eq_of_iso φ.symm]; exact (altSix_card_deg_ge67_iff hb w₀ _).mpr ⟨q, rfl⟩
    obtain ⟨q₁, hq₁⟩ := (altSix_card_deg_ge67_iff ha v₀ _).mp hge
    exact ⟨q₁, hq₁ ▸ (φ.symm ⟨.pair q, hq⟩).2, Subtype.ext hq₁⟩
  let idxOf : Fin 6 → Fin 6 := fun i ↦ (hport_map i ⟨0, ha1 i⟩).choose
  have hsame_idx : ∀ i k, ∃ l hl, φ ⟨.port i k, hv₀_port i k⟩ = ⟨.port (idxOf i) l, hl⟩ := by
    intro i k
    obtain ⟨j, l, hl, hjl⟩ := hport_map i k
    obtain ⟨l0, hl0', hl0⟩ := (hport_map i ⟨0, ha1 i⟩).choose_spec
    have hj : j = idxOf i := by
      by_contra hne
      obtain ⟨q, hq_ne, hq1, hq2⟩ := altSix_pair_sep_avoid optB hne
      have hqB := hoptB q hq_ne
      obtain ⟨q₁, hq₁, hq₁_eq⟩ := hpair_inv q hqB
      have hinv : φ ⟨.pair q₁, hq₁⟩ = ⟨.pair q, hqB⟩ := by rw [← hq₁_eq, φ.apply_symm_apply]
      have hadj1 : ((altSixBlowupGraph a).vertexCard v₀).Adj
          ⟨.port i k, hv₀_port i k⟩ ⟨.pair q₁, hq₁⟩ := by
        rw [← φ.map_rel_iff, hjl, hinv]; exact hq1
      have hadj1' : ((altSixBlowupGraph a).vertexCard v₀).Adj
          ⟨.port i ⟨0, ha1 i⟩, hv₀_port i ⟨0, ha1 i⟩⟩ ⟨.pair q₁, hq₁⟩ := hadj1
      have hadj2' : ((altSixBlowupGraph b).vertexCard w₀).Adj
          ⟨.port (idxOf i) l0, hl0'⟩ ⟨.pair q, hqB⟩ := by
        rw [← hl0, ← hinv, φ.map_rel_iff]; exact hadj1'
      exact hq2 hadj2'
    subst hj; exact ⟨l, hl, hjl⟩
  have hidx_inj : Function.Injective idxOf := by
    intro i₁ i₂ hEq
    by_contra hne
    obtain ⟨q, hq_ne, hq1, hq2⟩ := altSix_pair_sep_avoid optA hne
    have hqA := hoptA q hq_ne
    obtain ⟨q', hq', hq'_eq⟩ := hpair_map q hqA
    obtain ⟨l1, hl1', hl1⟩ := hsame_idx i₁ ⟨0, ha1 i₁⟩
    obtain ⟨l2, hl2', hl2⟩ := hsame_idx i₂ ⟨0, ha1 i₂⟩
    have h1 : ((altSixBlowupGraph b).vertexCard w₀).Adj
        ⟨.port (idxOf i₁) l1, hl1'⟩ ⟨.pair q', hq'⟩ := by
      rw [← hl1, ← hq'_eq, φ.map_rel_iff]; exact hq1
    have h2 : ((altSixBlowupGraph b).vertexCard w₀).Adj
        ⟨.port (idxOf i₂) l2, hl2'⟩ ⟨.pair q', hq'⟩ := by
      change idxOf i₂ ∈ q'.1; rw [← hEq]; exact h1
    have h2' : ((altSixBlowupGraph a).vertexCard v₀).Adj
        ⟨.port i₂ ⟨0, ha1 i₂⟩, hv₀_port i₂ ⟨0, ha1 i₂⟩⟩ ⟨.pair q, hqA⟩ := by
      rw [← φ.map_rel_iff, hl2, hq'_eq]; exact h2
    exact hq2 h2'
  let τ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective idxOf ((Fintype.bijective_iff_injective_and_card idxOf).mpr ⟨hidx_inj, rfl⟩)
  have hsizes : ∀ i : Fin 6, a i = b (τ i) := fun i ↦ by
    let S1 : Finset {u : AltSixBlowupVertex a // u ≠ v₀} :=
      Finset.univ.image fun k : Fin (a i) ↦ ⟨.port i k, hv₀_port i k⟩
    let S2 : Finset {w : AltSixBlowupVertex b // w ≠ w₀} :=
      Finset.univ.image fun l : Fin (b (τ i)) ↦ ⟨.port (τ i) l, hw₀_port (τ i) l⟩
    have hS1 : S1.card = a i := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    have hS2 : S2.card = b (τ i) := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    have hmap_S1 : S1.image φ = S2 := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, S1, S2]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; obtain ⟨l, _, h⟩ := hsame_idx i k; exact ⟨l, h.symm⟩
      · rintro ⟨l, rfl⟩
        have hle : (((altSixBlowupGraph a).vertexCard v₀).neighborSet
            (φ.symm ⟨.port (τ i) l, hw₀_port (τ i) l⟩)).ncard ≤ 5 := by
          rw [altSix_ncard_eq_of_iso φ.symm]
          exact (altSix_card_deg_le5_iff hb w₀ _).mpr ⟨τ i, l, rfl⟩
        obtain ⟨i', k', hik'⟩ := (altSix_card_deg_le5_iff ha v₀ _).mp hle
        have hinv : φ.symm ⟨.port (τ i) l, hw₀_port (τ i) l⟩ = ⟨.port i' k', hv₀_port i' k'⟩ :=
          Subtype.ext hik'
        obtain ⟨l', _, h'⟩ := hsame_idx i' k'
        have heq := φ.apply_symm_apply ⟨.port (τ i) l, hw₀_port (τ i) l⟩
        rw [hinv, h'] at heq
        have hi' : i' = i := hidx_inj (AltSixBlowupVertex.port.inj (Subtype.ext_iff.mp heq)).1
        subst hi'
        refine ⟨⟨.port i' k', hv₀_port i' k'⟩, ⟨k', rfl⟩, ?_⟩
        rw [← hinv, φ.apply_symm_apply]
    rw [← hS1, ← hS2, ← hmap_S1, Finset.card_image_of_injective _ φ.injective]
  have hpair_exact : ∀ q (hq : AltSixBlowupVertex.pair q ≠ v₀),
      ∃ hq', φ ⟨.pair q, hq⟩ = ⟨.pair (permPair τ q), hq'⟩ := fun q hq ↦ by
    obtain ⟨q', hq', hq'_eq⟩ := hpair_map q hq
    have hqq' : q' = permPair τ q := by
      let a₀ : Fin 6 := q.1.out.1
      let b₀ : Fin 6 := q.1.out.2
      have hqab : q.1 = s(a₀, b₀) := (Sym2.mk_fst_out_snd_out q.1).symm
      have hab₀ : a₀ ≠ b₀ := fun h ↦ q.2 (by rw [hqab, h]; exact Sym2.diag_isDiag b₀)
      have hmem : ∀ i : Fin 6, i ∈ q.1 → τ i ∈ q'.1 := fun i hi ↦ by
        obtain ⟨l, _, hlk⟩ := hsame_idx i ⟨0, ha1 i⟩
        have hadj : ((altSixBlowupGraph b).vertexCard w₀).Adj
            (φ ⟨.port i ⟨0, ha1 i⟩, hv₀_port i ⟨0, ha1 i⟩⟩) (φ ⟨.pair q, hq⟩) :=
          φ.map_rel_iff.mpr ((altSixBlowupGraph_adj_port_pair a i ⟨0, ha1 i⟩ q).mpr hi)
        rw [hlk, hq'_eq] at hadj
        exact hadj
      have hval : q'.1 = s(τ a₀, τ b₀) := (Sym2.mem_and_mem_iff (τ.injective.ne hab₀)).mp
        ⟨hmem a₀ (by rw [hqab]; simp), hmem b₀ (by rw [hqab]; simp)⟩
      exact Subtype.ext (by rw [hval, permPair_apply_val, hqab, Sym2.map_mk])
    subst hqq'; exact ⟨hq', hq'_eq⟩
  have hsel_exists : ∃ F₀ : altSixOrbit, ∃ hF₀ : AltSixBlowupVertex.sel F₀ ≠ v₀,
      ∃ F' : altSixOrbit, ∃ hF' : AltSixBlowupVertex.sel F' ≠ w₀,
        φ ⟨.sel F₀, hF₀⟩ = ⟨.sel F', hF'⟩ ∧
          (∀ q : PairVert 6, q.1 ∈ F₀.1.edgeSet → AltSixBlowupVertex.pair q ≠ v₀) ∧
          (∀ q' : PairVert 6, q'.1 ∈ F'.1.edgeSet → AltSixBlowupVertex.pair q' ≠ w₀) := by
    rcases hmatch with ⟨q₀, q₀', rfl, rfl⟩ | ⟨s₀, s₀', rfl, rfl⟩
    · obtain ⟨F₀, hF₀_nmem⟩ := exists_altSixOrbit_notMem q₀
      have hdeg40 : (((altSixBlowupGraph a).vertexCard (.pair q₀)).neighborSet
          ⟨.sel F₀, by simp⟩).ncard = 40 := by
        rw [ncard_neighborSet_vertexCard_lt_of_ne, SimpleGraph.ncard_neighborSet]
        have hnadj : ¬ (altSixBlowupGraph a).Adj (.sel F₀) (.pair q₀) := by
          rw [altSixBlowupGraph_adj_sel_pair]; exact hF₀_nmem
        rw [ite_eq_right hnadj, altSixBlowupGraph_degree_sel]
      have hdeg40' : (((altSixBlowupGraph b).vertexCard (.pair q₀')).neighborSet
          (φ ⟨.sel F₀, by simp⟩)).ncard = 40 := by
        rw [altSix_ncard_eq_of_iso φ, hdeg40]
      obtain ⟨F', hF'⟩ :=
        (altSix_card_deg_sel_iff hb (.pair q₀') (φ ⟨.sel F₀, by simp⟩)).mp ⟨by omega, by omega⟩
      have hF'_nmem : q₀'.1 ∉ F'.1.edgeSet := fun hmem ↦ by
        have h40 := hdeg40'
        have hsub : φ ⟨.sel F₀, by simp⟩ = ⟨.sel F', by simp⟩ := Subtype.ext hF'
        rw [hsub, ncard_neighborSet_vertexCard_lt_of_ne, SimpleGraph.ncard_neighborSet] at h40
        have hadj : (altSixBlowupGraph b).Adj (.sel F') (.pair q₀') :=
          (altSixBlowupGraph_adj_sel_pair b F' q₀').mpr hmem
        rw [ite_eq_left hadj, altSixBlowupGraph_degree_sel] at h40
        omega
      refine ⟨F₀, by simp, F', by simp, Subtype.ext hF', ?_, ?_⟩
      · intro q hq heq
        have heq' : q = q₀ := AltSixBlowupVertex.pair.inj heq
        subst heq'; exact hF₀_nmem hq
      · intro q' hq' heq
        have heq' : q' = q₀' := AltSixBlowupVertex.pair.inj heq
        subst heq'; exact hF'_nmem hq'
    · obtain ⟨F₀, hF₀_ne⟩ := exists_ne_altSixOrbit s₀
      have hF₀ : (AltSixBlowupVertex.sel F₀ : AltSixBlowupVertex a) ≠ .sel s₀ :=
        fun h ↦ hF₀_ne (AltSixBlowupVertex.sel.inj h)
      have hdeg39 : 39 ≤ (((altSixBlowupGraph b).vertexCard (.sel s₀')).neighborSet
          (φ ⟨.sel F₀, hF₀⟩)).ncard ∧
          (((altSixBlowupGraph b).vertexCard (.sel s₀')).neighborSet
            (φ ⟨.sel F₀, hF₀⟩)).ncard ≤ 40 := by
        rw [altSix_ncard_eq_of_iso φ]
        exact (altSix_card_deg_sel_iff ha (.sel s₀) _).mpr ⟨F₀, rfl⟩
      obtain ⟨F', hF'⟩ := (altSix_card_deg_sel_iff hb (.sel s₀') _).mp hdeg39
      have hF'_ne : (AltSixBlowupVertex.sel F' : AltSixBlowupVertex b) ≠ .sel s₀' :=
        hF' ▸ (φ ⟨.sel F₀, hF₀⟩).2
      exact ⟨F₀, hF₀, F', hF'_ne, Subtype.ext hF', fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  obtain ⟨F₀, hF₀, F', hF', hφ_sel, hq_ok, hq'_ok⟩ := hsel_exists
  have hedge : ∀ q : PairVert 6, q.1 ∈ F₀.1.edgeSet ↔ q.1 ∈ (permMap τ⁻¹ F'.1).edgeSet := by
    intro q
    have hperm : (permPair τ q).1 ∈ F'.1.edgeSet ↔ q.1 ∈ (permMap τ⁻¹ F'.1).edgeSet := by
      have h := mem_edgeSet_permMap_pairVert τ (permMap τ⁻¹ F'.1) q
      simpa [permMap_inv_cancel_right] using h
    rw [← hperm]
    constructor
    · intro hq
      have hq_ne := hq_ok q hq
      obtain ⟨hq', hq'_eq⟩ := hpair_exact q hq_ne
      have hadj' := φ.map_rel_iff.mpr
        (show ((altSixBlowupGraph a).vertexCard v₀).Adj ⟨.sel F₀, hF₀⟩ ⟨.pair q, hq_ne⟩ from
          (altSixBlowupGraph_adj_sel_pair a F₀ q).mpr hq)
      change ((altSixBlowupGraph b).vertexCard w₀).Adj
        (φ ⟨.sel F₀, hF₀⟩) (φ ⟨.pair q, hq_ne⟩) at hadj'
      rw [hφ_sel, hq'_eq] at hadj'
      exact hadj'
    · intro hq'
      have hq'_ne := hq'_ok (permPair τ q) hq'
      obtain ⟨q₁, hq₁, hq₁_eq⟩ := hpair_inv (permPair τ q) hq'_ne
      obtain ⟨_, hq₁'_eq⟩ := hpair_exact q₁ hq₁
      have heq : φ ⟨.pair q₁, hq₁⟩ = ⟨.pair (permPair τ q), hq'_ne⟩ := by
        rw [← hq₁_eq, φ.apply_symm_apply]
      rw [hq₁'_eq] at heq
      have hq1_eq : q₁ = q :=
        (permPair τ).injective (AltSixBlowupVertex.pair.inj (Subtype.ext_iff.mp heq))
      subst hq1_eq
      have hadj' : ((altSixBlowupGraph b).vertexCard w₀).Adj
          (φ ⟨.sel F₀, hF₀⟩) (φ ⟨.pair q₁, hq₁⟩) := by
        rw [hφ_sel, hq₁'_eq]; exact hq'
      exact φ.map_rel_iff.mp hadj'
  have hgraph : permMap τ⁻¹ F'.1 = F₀.1 := (simpleGraph_eq_of_pairVert_edgeSet_iff hedge).symm
  have hmem : permMap τ F₀.1 ∈ altSixOrbit := by
    rw [← hgraph, permMap_inv_cancel_right]; exact F'.2
  obtain ⟨α, hα, hEq⟩ := mem_altSixOrbit.mp hmem
  obtain ⟨β, hβ, hF₀_eq⟩ := mem_altSixOrbit.mp F₀.2
  have hstab : permMap (α⁻¹ * τ * β) altSixSeed = altSixSeed := by
    rw [permMap_mul, permMap_mul, hF₀_eq, ← hEq, permMap_inv_cancel_left]
  have hsign := altSixSeedAut_even (isoOfPermMapEq hstab)
  have hsign' : Equiv.Perm.sign (α⁻¹ * τ * β) = 1 := hsign
  simp only [map_mul, map_inv, hα, hβ, inv_one, one_mul, mul_one] at hsign'
  exact ⟨τ, hsign', hsizes⟩

private lemma altSix_bad_vertex_no_iso_card (v : AltSixBlowupVertex altSixSizesG)
    (hv : v ∉ altSixGoodPortSet) (w : AltSixBlowupVertex altSixSizesH) :
    IsEmpty ((altSixBlowupGraph altSixSizesG).vertexCard v ≃g
      (altSixBlowupGraph altSixSizesH).vertexCard w) := by
  refine ⟨fun φ ↦ ?_⟩
  have hsumG : ∑ i : Fin 6, altSixSizesG i = 183 := by
    change ∑ i : Fin (2 * 3), aVec 3 27 i = 183
    rw [sum_aVec]
  have hsumH : ∑ i : Fin 6, altSixSizesH i = 183 := by
    change ∑ i : Fin (2 * 3), bVec 3 27 i = 183
    rw [sum_bVec]
  cases v with
  | port i k =>
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exfalso; exact hv (mem_altSixGoodPortSet_iff.mpr ⟨1, k, rfl, by decide⟩)
      · exfalso; exact hv (mem_altSixGoodPortSet_iff.mpr ⟨2, k, rfl, by decide⟩)
      · exfalso; exact hv (mem_altSixGoodPortSet_iff.mpr ⟨3, k, rfl, by decide⟩)
      · exfalso; exact hv (mem_altSixGoodPortSet_iff.mpr ⟨4, k, rfl, by decide⟩)
      · exfalso; exact hv (mem_altSixGoodPortSet_iff.mpr ⟨5, k, rfl, by decide⟩)
    subst hi0
    cases w with
    | port j l =>
      have hiso : Nonempty
          (altSixBlowupGraph (Function.update altSixSizesG 0 (altSixSizesG 0 - 1)) ≃g
            altSixBlowupGraph (Function.update altSixSizesH j (altSixSizesH j - 1))) :=
        ⟨(altSixBlowupVertexCardPortIso altSixSizesG 0 k).symm.trans
          (φ.trans (altSixBlowupVertexCardPortIso altSixSizesH j l))⟩
      have ha2 : ∀ x, 2 ≤ Function.update altSixSizesG 0 (altSixSizesG 0 - 1) x := fun x ↦ by
        fin_cases x <;> decide
      have hb2 : ∀ x, 2 ≤ Function.update altSixSizesH j (altSixSizesH j - 1) x := fun x ↦ by
        fin_cases j <;> fin_cases x <;> decide
      obtain ⟨τ, hτ, hsizes⟩ := (altSixBlowup_iso_iff ha2 hb2).mp hiso
      have h0 := hsizes 0
      fin_cases j
      · have hne : ∀ x : Fin 6,
            Function.update altSixSizesG 0 (altSixSizesG 0 - 1) 0 ≠
              Function.update altSixSizesH 0 (altSixSizesH 0 - 1) x := by decide
        exact hne (τ 0) h0
      · have hswap : τ = swap01 3 := by
          ext x
          have hx := hsizes x
          have huniq : ∀ p q : Fin 6,
              Function.update altSixSizesG 0 (altSixSizesG 0 - 1) p =
                Function.update altSixSizesH 1 (altSixSizesH 1 - 1) q → q = swap01 3 p := by
            decide
          exact congrArg Fin.val (huniq x (τ x) hx)
        rw [hswap, sign_swap01 (k := 3) (by omega)] at hτ
        cases hτ
      · have hne : ∀ x : Fin 6,
            Function.update altSixSizesG 0 (altSixSizesG 0 - 1) 0 ≠
              Function.update altSixSizesH 2 (altSixSizesH 2 - 1) x := by decide
        exact hne (τ 0) h0
      · have hne : ∀ x : Fin 6,
            Function.update altSixSizesG 0 (altSixSizesG 0 - 1) 0 ≠
              Function.update altSixSizesH 3 (altSixSizesH 3 - 1) x := by decide
        exact hne (τ 0) h0
      · have hne : ∀ x : Fin 6,
            Function.update altSixSizesG 0 (altSixSizesG 0 - 1) 0 ≠
              Function.update altSixSizesH 4 (altSixSizesH 4 - 1) x := by decide
        exact hne (τ 0) h0
      · have hne : ∀ x : Fin 6,
            Function.update altSixSizesG 0 (altSixSizesG 0 - 1) 0 ≠
              Function.update altSixSizesH 5 (altSixSizesH 5 - 1) x := by decide
        exact hne (τ 0) h0
    | pair q' =>
      have hc := altSix_count_filter_eq_of_iso φ (· ≤ 5)
      rw [altSix_count_deg_le5 altSixSizesG_ge28 (.port 0 k),
        altSix_count_deg_le5 altSixSizesH_ge28 (.pair q'), hsumG, hsumH] at hc
      dsimp only at hc; omega
    | sel s' =>
      have hc := altSix_count_filter_eq_of_iso φ (· ≤ 5)
      rw [altSix_count_deg_le5 altSixSizesG_ge28 (.port 0 k),
        altSix_count_deg_le5 altSixSizesH_ge28 (.sel s'), hsumG, hsumH] at hc
      dsimp only at hc; omega
  | pair q =>
    cases w with
    | port j l =>
      have hc := altSix_count_filter_eq_of_iso φ (· ≤ 5)
      rw [altSix_count_deg_le5 altSixSizesG_ge28 (.pair q),
        altSix_count_deg_le5 altSixSizesH_ge28 (.port j l), hsumG, hsumH] at hc
      dsimp only at hc; omega
    | pair q' =>
      obtain ⟨τ, hτ, hsizes⟩ := altSix_nonport_card_parity altSixSizesG_ge28 altSixSizesH_ge28
        (Or.inl ⟨q, q', rfl, rfl⟩) φ
      have hswap : τ = swap01 3 := by
        ext x
        have hx := hsizes x
        rw [altSixSizesG_eq, altSixSizesH_eq] at hx
        have hval : x.1 = (swap01 3 (τ x)).1 := by omega
        have hact := congrArg (swap01 3) (Fin.ext hval)
        rw [swap01_self] at hact
        exact congrArg Fin.val hact.symm
      rw [hswap, sign_swap01 (k := 3) (by omega)] at hτ; cases hτ
    | sel s' =>
      have hc := altSix_count_filter_eq_of_iso φ (fun d ↦ 39 ≤ d ∧ d ≤ 40)
      rw [altSix_count_deg_sel altSixSizesG_ge28 (.pair q),
        altSix_count_deg_sel altSixSizesH_ge28 (.sel s')] at hc
      dsimp only at hc; omega
  | sel s =>
    cases w with
    | port j l =>
      have hc := altSix_count_filter_eq_of_iso φ (· ≤ 5)
      rw [altSix_count_deg_le5 altSixSizesG_ge28 (.sel s),
        altSix_count_deg_le5 altSixSizesH_ge28 (.port j l), hsumG, hsumH] at hc
      dsimp only at hc; omega
    | pair q' =>
      have hc := altSix_count_filter_eq_of_iso φ (fun d ↦ 39 ≤ d ∧ d ≤ 40)
      rw [altSix_count_deg_sel altSixSizesG_ge28 (.sel s),
        altSix_count_deg_sel altSixSizesH_ge28 (.pair q')] at hc
      dsimp only at hc; omega
    | sel s' =>
      obtain ⟨τ, hτ, hsizes⟩ := altSix_nonport_card_parity altSixSizesG_ge28 altSixSizesH_ge28
        (Or.inr ⟨s, s', rfl, rfl⟩) φ
      have hswap : τ = swap01 3 := by
        ext x
        have hx := hsizes x
        rw [altSixSizesG_eq, altSixSizesH_eq] at hx
        have hval : x.1 = (swap01 3 (τ x)).1 := by omega
        have hact := congrArg (swap01 3) (Fin.ext hval)
        rw [swap01_self] at hact
        exact congrArg Fin.val hact.symm
      rw [hswap, sign_swap01 (k := 3) (by omega)] at hτ; cases hτ

/-- **Verification table (`tab:checks`, row 4)**: The exact common-card overlap
`b(altSixGraphG, altSixGraphH)` equals `155` (no deletion from port `0`, pair vertices, or
selector vertices yields an additional common card). -/
theorem altSixGraph_deckOverlap_eq : altSixGraphG.deckOverlap altSixGraphH = 155 := by
  classical
  refine le_antisymm ?_ altSixGraph_deckOverlap_ge
  let eG : Fin 234 ≃ AltSixBlowupVertex altSixSizesG := altSixGraphG_iso_blowup.toEquiv
  let eH : Fin 234 ≃ AltSixBlowupVertex altSixSizesH := altSixGraphH_iso_blowup.toEquiv
  let goodG : Finset (Fin 234) := altSixGoodPortSet.map eG.symm.toEmbedding
  let badG : Finset (Fin 234) := Finset.univ \ goodG
  have hdisj : Disjoint goodG badG := disjoint_sdiff_self_right
  have huniv : goodG ∪ badG = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hval : (Finset.univ : Finset (Fin 234)).val = goodG.val + badG.val := by
    rw [← huniv, ← Finset.disjUnion_eq_union goodG badG hdisj, Finset.disjUnion_val]
  have hdeck_split : altSixGraphG.vertexDeck =
      goodG.val.map altSixGraphG.unlabeledCard + badG.val.map altSixGraphG.unlabeledCard := by
    rw [SimpleGraph.vertexDeck_def, hval, Multiset.map_add]
  have hbad_notMem :
      ∀ c ∈ badG.val.map altSixGraphG.unlabeledCard, c ∉ altSixGraphH.vertexDeck := by
    intro c hc hH
    rcases Multiset.mem_map.mp hc with ⟨x, hx, rfl⟩
    rw [SimpleGraph.vertexDeck_def] at hH
    rcases Multiset.mem_map.mp hH with ⟨y, _, hy⟩
    obtain ⟨ψ⟩ := (SimpleGraph.unlabeledCard_eq_iff altSixGraphG altSixGraphH x y).mp hy.symm
    have hnot : eG x ∉ altSixGoodPortSet := fun hmem ↦ by
      have hbad : x ∈ Finset.univ \ goodG := hx
      exact (Finset.mem_sdiff.mp hbad).2
        (Finset.mem_map.mpr ⟨eG x, hmem, eG.symm_apply_apply x⟩)
    have hne := altSix_bad_vertex_no_iso_card (eG x) hnot (eH y)
    have e1 : (altSixBlowupGraph altSixSizesG).vertexCard (eG x) ≃g altSixGraphG.vertexCard x := by
      have h := altSixGraphG_iso_blowup.symm.vertexCard (eG x)
      have happly : altSixGraphG_iso_blowup.symm (eG x) = x := eG.symm_apply_apply x
      rwa [happly] at h
    have e2 : altSixGraphH.vertexCard y ≃g (altSixBlowupGraph altSixSizesH).vertexCard (eH y) :=
      altSixGraphH_iso_blowup.vertexCard y
    exact hne.false (e1.trans (ψ.trans e2))
  have hle_multi : altSixGraphG.vertexDeck ∩ altSixGraphH.vertexDeck ≤
      goodG.val.map altSixGraphG.unlabeledCard := by
    rw [hdeck_split, Multiset.le_iff_count]
    intro c
    rw [Multiset.count_inter, Multiset.count_add]
    by_cases hc : c ∈ altSixGraphH.vertexDeck
    · have hzero : Multiset.count c (badG.val.map altSixGraphG.unlabeledCard) = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hbad_notMem c hmem hc
      rw [hzero, add_zero]
      exact min_le_left _ _
    · have hzero : Multiset.count c altSixGraphH.vertexDeck = 0 := Multiset.count_eq_zero.mpr hc
      rw [hzero]; simp
  rw [SimpleGraph.deckOverlap_def]
  calc (altSixGraphG.vertexDeck ∩ altSixGraphH.vertexDeck).card
      ≤ (goodG.val.map altSixGraphG.unlabeledCard).card := Multiset.card_le_card hle_multi
    _ = goodG.card := by simp
    _ = 155 := by rw [Finset.card_map, card_altSixGoodPortSet]

/-- Combined verification theorem (`\label{tab:checks}`, row 4): the alternative 6-port seed
`C_5 ⊔ K_1` at `t = 27` gives connected, nonisomorphic `234`-vertex graphs with equal degree
sequences and exact common-card overlap `155 > 154 = Q(234)`. -/
theorem altSix_234 :
    ∃ G H : SimpleGraph (Fin 234),
      G.Connected ∧ H.Connected ∧ IsEmpty (G ≃g H) ∧
        SimpleGraph.SameDegreeSequence G H ∧
        G.deckOverlap H = 155 ∧ bbfQ 234 < G.deckOverlap H :=
  ⟨altSixGraphG, altSixGraphH, altSixGraphG_connected, altSixGraphH_connected,
    altSixGraph_not_iso, altSixGraph_sameDegreeSequence,
    altSixGraph_deckOverlap_eq, altSixGraph_deckOverlap_gt_bbfQ⟩

end AltSix234

end Papers.arxiv_2608_11930
