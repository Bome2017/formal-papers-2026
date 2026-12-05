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
public import Papers.arxiv_2607_12890.DiamondFreeConfigI
public import Papers.arxiv_2607_12890.DiamondFreeConfigII
public import Papers.arxiv_2607_12890.DiamondFreeTwelve
public import Papers.arxiv_2607_12890.UnitPartition

/-!
# Theorem 2.4: $Z(G) \le \alpha(G) = \frac{n}{3}$ for Diamond-Free Graphs (`arXiv:2607.12890v1`)

Formalizes Theorem 2.4 (`\label{diamond-freeZleqalpha}`, lines 559–582) of Jorge Lozano,
Shahla Nasserasr, and Thomas Wall, *"Claw-free cubic graphs and zero forcing"*: every finite
connected claw-free cubic and diamond-free graph $G$ on $n \ge 12$ vertices satisfies
$$Z(G) \le \alpha(G) = \frac{n}{3}.$$

## Main declarations

- `zeroForcingNumber_le_indepNum_of_isDiamondFree`: Theorem 2.4 ($Z(G) \le \alpha(G)$ for
  finite connected claw-free cubic diamond-free graphs on at least $12$ vertices).
- `zeroForcingNumber_le_card_div_three_of_isDiamondFree`: combined form $Z(G) \le n / 3$
  from Theorem 2.4 and Lemma 2.3.

## Source correspondence

Corresponds to Theorem 2.4 (`\label{diamond-freeZleqalpha}`, lines 559–582) of
`ClawFreeCubic-Lozano-Nasserasr-Wall.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section MainTheorems

/-- **Theorem 2.4 (`\label{diamond-freeZleqalpha}`, lines 559–582)**: for every finite connected
claw-free cubic diamond-free graph $G$ on $n \ge 12$ vertices, $Z(G) \le n / 3$. -/
theorem zeroForcingNumber_le_card_div_three_of_isDiamondFree.{u} {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hdiam : IsDiamondFree G) (hcard : 12 ≤ Fintype.card V) :
    G.zeroForcingNumber ≤ Fintype.card V / 3 := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → H.IsClawFree → H.IsRegularOfDegree 3 →
      IsDiamondFree H → 12 ≤ Fintype.card W → H.zeroForcingNumber ≤ Fintype.card W / 3 from
    h (Fintype.card V) G rfl hconn hclaw hcubic hdiam hcard
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H _ hn Hconn Hclaw Hcubic Hdiam Hcard
    classical
    have hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g H) :=
      ⟨fun e ↦ absurd (Fintype.card_congr e.toEquiv) (by simp; omega)⟩
    by_cases h12 : Fintype.card W = 12
    · obtain ⟨_, hzf, _⟩ :=
        exists_iso_diamondFreeTwelve_of_card_eq_twelve Hconn Hclaw Hcubic Hdiam h12
      omega
    · let E : TriUnitEnv H := mkTriUnitEnv Hconn Hclaw Hcubic Hdiam hnk4
      have h3dvd : 3 ∣ Fintype.card W := three_dvd_card_of_triUnitEnv E
      have hD : diamondUnitCount H = 0 := diamondUnitCount_eq_zero_of_isDiamondFree Hdiam
      have hTcard : Fintype.card W = 3 * triangleUnitCount H :=
        (isDiamondFree_of_diamondUnitCount_eq_zero Hconn Hclaw Hcubic hnk4 hD).2
      have heven : Even (triangleUnitCount H) := even_triangleUnitCount Hconn Hclaw Hcubic hnk4
      have hcard18 : 18 ≤ Fintype.card W := by
        obtain ⟨k, hk⟩ := heven
        omega
      have ih' : ∀ {U : Type u} [Fintype U] [DecidableEq U] (K : SimpleGraph U)
          [DecidableRel K.Adj], K.Connected → K.IsClawFree → IsDiamondFree K →
          K.IsRegularOfDegree 3 → 12 ≤ Fintype.card U → Fintype.card U < Fintype.card W →
          K.zeroForcingNumber ≤ Fintype.card U / 3 := by
        intro U _ _ K _ Kconn Kclaw Kdiam Kcubic Kcard Klt
        exact ih (Fintype.card U) (hn ▸ Klt) K rfl Kconn Kclaw Kcubic Kdiam Kcard
      rcases exists_configI_or_configII Hconn hcard18 E with hcfg1 | hcfg2
      · exact zeroForcingNumber_le_of_configI Hconn hcard18 E hcfg1 ih'
      · exact zeroForcingNumber_le_of_configII Hconn hcard18 E hcfg2 ih'

/-- **Theorem 2.4 (`\label{diamond-freeZleqalpha}`, lines 559–582)**: for every finite connected
claw-free cubic diamond-free graph $G$ on $n \ge 12$ vertices, $Z(G) \le \alpha(G)$. -/
theorem zeroForcingNumber_le_indepNum_of_isDiamondFree.{u} {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hdiam : IsDiamondFree G) (hcard : 12 ≤ Fintype.card V) :
    G.zeroForcingNumber ≤ G.indepNum := by
  have hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G) :=
    ⟨fun e ↦ absurd (Fintype.card_congr e.toEquiv) (by simp; omega)⟩
  rw [indepNum_eq_card_div_three_of_isDiamondFree hconn hclaw hcubic hdiam hnk4]
  exact zeroForcingNumber_le_card_div_three_of_isDiamondFree hconn hclaw hcubic hdiam hcard

end MainTheorems

end Papers.arxiv_2607_12890

end
