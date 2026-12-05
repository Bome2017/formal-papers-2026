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

public import Papers.arxiv_2607_12890.DiamondFreeInduction
public import Papers.arxiv_2607_12890.QuestionOne
public import Papers.arxiv_2607_12890.QuestionOneNoBracelet

/-!
# Question 1: Complete Characterization of $Z(G) = \alpha(G) + 1$ (`arXiv:2607.12890v1`)

Synthesizes the three structural cases of Section 2.1 (lines 348–655) of Jorge Lozano,
Shahla Nasserasr, and Thomas Wall, *"Claw-free cubic graphs and zero forcing"*, to establish the
complete characterization of connected claw-free cubic graphs satisfying $Z(G) = \alpha(G) + 1$
(Equation `(2.1)`, lines 350–352):

$$Z(G) = \alpha(G) + 1 \iff G \cong C_3 \Box K_2 \;\lor\; G \cong N_2 \;\lor\; G \cong N_3.$$

## Main declarations

- `zeroForcingNumber_le_indepNum_of_not_iso_exceptional`: every finite connected claw-free cubic
  graph $G \not\cong K_4$ not isomorphic to $C_3 \Box K_2$, $N_2$, or $N_3$ satisfies
  $Z(G) \le \alpha(G)$.
- `zeroForcingNumber_le_indepNum_add_one`: every finite connected claw-free cubic graph
  $G \not\cong K_4$ satisfies $Z(G) \le \alpha(G) + 1$.
- `zeroForcingNumber_eq_indepNum_add_one_iff`: Equation `(2.1)` characterization for ALL finite
  connected claw-free cubic graphs $G$ (including $K_4$, since $Z(K_4) = 3 \neq 2 = \alpha(K_4)+1$).
- Non-vacuity witness theorems (`prismC3K2_satisfies_questionOne_eq`,
  `diamondNecklace_two_satisfies_questionOne_eq`, `diamondNecklace_three_satisfies_questionOne_eq`).

## Source correspondence

Corresponds to Section 2.1 (Equation `(2.1)`, lines 348–655) of
`ClawFreeCubic-Lozano-Nasserasr-Wall.tex`.
-/

public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section QuestionOneCharacterization

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite connected claw-free cubic graph $G \not\cong K_4$ that is not isomorphic to
$C_3 \Box K_2$, $N_2$, or $N_3$ satisfies $Z(G) \le \alpha(G)$. -/
theorem zeroForcingNumber_le_indepNum_of_not_iso_exceptional
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hnprism : IsEmpty (G ≃g prismC3K2))
    (hnn2 : IsEmpty (G ≃g diamondNecklace 2))
    (hnn3 : IsEmpty (G ≃g diamondNecklace 3)) :
    G.zeroForcingNumber ≤ G.indepNum := by
  by_cases hT : triangleUnitCount G = 0
  · exact (zeroForcingNumber_le_indepNum_add_one_of_triangleUnitCount_eq_zero
      hconn hclaw hcubic hnk4 hT).2 hnn2 hnn3
  · have hTpos : 0 < triangleUnitCount G := Nat.pos_of_ne_zero hT
    by_cases hD : diamondUnitCount G = 0
    · have hdiam : IsDiamondFree G :=
        (isDiamondFree_of_diamondUnitCount_eq_zero hconn hclaw hcubic hnk4 hD).1
      have hcard12 : 12 ≤ Fintype.card V :=
        twelve_le_card_of_isDiamondFree_of_ne_prismC3K2 hconn hclaw hcubic hnk4 hdiam hnprism
      exact zeroForcingNumber_le_indepNum_of_isDiamondFree hconn hclaw hcubic hdiam hcard12
    · have hDpos : 0 < diamondUnitCount G := Nat.pos_of_ne_zero hD
      by_cases hbr : HasDiamondBracelet G
      · exact zeroForcingNumber_le_indepNum_of_hasDiamondBracelet hconn hclaw hcubic hnk4 hbr
      · exact zeroForcingNumber_le_indepNum_of_pos_of_not_hasDiamondBracelet
          hconn hclaw hcubic hnk4 hTpos hDpos hbr

/-- Davila–Henning upper bound (Section 1, line 336): every finite connected claw-free cubic
graph $G \not\cong K_4$ satisfies $Z(G) \le \alpha(G) + 1$. -/
theorem zeroForcingNumber_le_indepNum_add_one
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    G.zeroForcingNumber ≤ G.indepNum + 1 := by
  by_cases hprism : Nonempty (G ≃g prismC3K2)
  · obtain ⟨e⟩ := hprism
    have h := (zeroForcingNumber_eq_indepNum_add_one_of_iso_prismC3K2 e).2.2
    omega
  · by_cases hn2 : Nonempty (G ≃g diamondNecklace 2)
    · obtain ⟨e⟩ := hn2
      rw [e.zeroForcingNumber_eq, indepNum_eq_of_iso e,
        diamondNecklace_zeroForcingNumber (by decide), diamondNecklace_indepNum (by decide)]
    · by_cases hn3 : Nonempty (G ≃g diamondNecklace 3)
      · obtain ⟨e⟩ := hn3
        rw [e.zeroForcingNumber_eq, indepNum_eq_of_iso e,
          diamondNecklace_zeroForcingNumber (by decide), diamondNecklace_indepNum (by decide)]
      · have hle := zeroForcingNumber_le_indepNum_of_not_iso_exceptional hconn hclaw hcubic hnk4
          ⟨fun e ↦ hprism ⟨e⟩⟩ ⟨fun e ↦ hn2 ⟨e⟩⟩ ⟨fun e ↦ hn3 ⟨e⟩⟩
        omega

/-- **Question 1 Main Theorem (Equation `(2.1)`, lines 350–352)**: for any finite connected
claw-free cubic graph $G$, $Z(G) = \alpha(G) + 1$ holds if and only if $G$ is isomorphic to
$C_3 \Box K_2$, $N_2$, or $N_3$. -/
theorem zeroForcingNumber_eq_indepNum_add_one_iff
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3) :
    G.zeroForcingNumber = G.indepNum + 1 ↔
      Nonempty (G ≃g prismC3K2) ∨
        Nonempty (G ≃g diamondNecklace 2) ∨
        Nonempty (G ≃g diamondNecklace 3) := by
  constructor
  · intro heq
    by_cases hk4 : Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G)
    · obtain ⟨e⟩ := hk4
      have hzf : G.zeroForcingNumber = 3 := by
        rw [← e.zeroForcingNumber_eq, top_fin4_zeroForcingNumber]
      have hal : G.indepNum = 1 := by
        rw [← indepNum_eq_of_iso e, top_fin4_indepNum]
      omega
    · have hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G) := ⟨fun e ↦ hk4 ⟨e⟩⟩
      by_contra hnot
      push Not at hnot
      obtain ⟨hnp, hnn2, hnn3⟩ := hnot
      have hle := zeroForcingNumber_le_indepNum_of_not_iso_exceptional hconn hclaw hcubic hnk4
        hnp hnn2 hnn3
      omega
  · intro h
    rcases h with h | h | h
    · obtain ⟨e⟩ := h
      exact (zeroForcingNumber_eq_indepNum_add_one_of_iso_prismC3K2 e).2.2
    · obtain ⟨e⟩ := h
      rw [e.zeroForcingNumber_eq, indepNum_eq_of_iso e,
        diamondNecklace_zeroForcingNumber (by decide), diamondNecklace_indepNum (by decide)]
    · obtain ⟨e⟩ := h
      rw [e.zeroForcingNumber_eq, indepNum_eq_of_iso e,
        diamondNecklace_zeroForcingNumber (by decide), diamondNecklace_indepNum (by decide)]

/-- Non-vacuity witness: $C_3 \Box K_2$ satisfies $Z = 3 = \alpha + 1$. -/
theorem prismC3K2_satisfies_questionOne_eq :
    prismC3K2.zeroForcingNumber = prismC3K2.indepNum + 1 := by
  rw [prismC3K2_zeroForcingNumber_eq_three, prismC3K2_indepNum_eq_two]

/-- Non-vacuity witness: $N_2$ satisfies $Z(N_2) = 4 = \alpha(N_2) + 1$. -/
theorem diamondNecklace_two_satisfies_questionOne_eq :
    (diamondNecklace 2).zeroForcingNumber = (diamondNecklace 2).indepNum + 1 := by
  rw [diamondNecklace_zeroForcingNumber (by decide), diamondNecklace_indepNum (by decide)]

/-- Non-vacuity witness: $N_3$ satisfies $Z(N_3) = 5 = \alpha(N_3) + 1$. -/
theorem diamondNecklace_three_satisfies_questionOne_eq :
    (diamondNecklace 3).zeroForcingNumber = (diamondNecklace 3).indepNum + 1 := by
  rw [diamondNecklace_zeroForcingNumber (by decide), diamondNecklace_indepNum (by decide)]

end QuestionOneCharacterization

end Papers.arxiv_2607_12890
