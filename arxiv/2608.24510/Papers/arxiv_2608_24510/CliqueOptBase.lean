module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.Caterpillar
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clique Cost Formula and Lemma `prop:opt_clique`

This module provides the foundational clique-embedding results for Section 2.2
(`main.tex:842-863`, `980-982`):

1. `fullCliqueCost Δ N` and `computableInPolyTime_fullCliqueCost`: closed-form `O(1)` arithmetic
   formula for `opt_{Cater_Δ}(K_N)` and its binary polynomial-time computability.
2. `graphCost_top_eq_of_iso`, `two_mul_graphCost_top_layout`: exact clique-cost identities for
   caterpillar layouts.
3. **Lemma `prop:opt_clique`** (`isFullDegreeCaterpillar_of_isOptimal_top`): every optimal
   degree-`Δ` caterpillar (`Δ ≥ 2`) for the complete graph `K_N` (`⊤`) is full.
-/

namespace Papers.arxiv_2608_24510

open SimpleGraph Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

public section

/-! ### Closed-form clique cost and polynomial-time computability -/

/-- Exact cost of an optimal (equivalently, any full) degree-`Δ` caterpillar on the `N`-vertex
complete graph `K_N` (`opt_{Cater_Δ}(K_N)`, `main.tex:750`, `980-982`), valid for all `Δ ≥ 2`
and `N ≥ 1`. -/
def fullCliqueCost (Δ N : ℕ) : ℕ :=
  if N ≤ 1 then 0
  else if N ≤ 2 then 1
  else if N ≤ Δ + 1 then (N - 1) * (N - 1)
  else
    let a := Δ - 1
    let q := (N - 3) / a
    let rem := (N - 3) % a
    let k := q + 1
    let m := q - 1
    let b := Δ
    let c := rem + 2
    let legPart := 2 * (N - 1) * (N - k)
    let segPart :=
      2 * (k - 1) * c * b + c * a * m * (k - 1) + b * a * m * (k - 1) +
        a * a * (m * (m - 1) * (m + 1) / 3)
    (legPart + segPart) / 2

theorem fullCliqueCost_of_le_one {Δ N : ℕ} (h : N ≤ 1) : fullCliqueCost Δ N = 0 := by
  unfold fullCliqueCost; simp only [h, ↓reduceIte]

theorem fullCliqueCost_of_eq_two {Δ N : ℕ} (h : N = 2) : fullCliqueCost Δ N = 1 := by
  subst h; unfold fullCliqueCost; simp

theorem fullCliqueCost_of_le_add_one {Δ N : ℕ} (h1 : 3 ≤ N) (h2 : N ≤ Δ + 1) :
    fullCliqueCost Δ N = (N - 1) * (N - 1) := by
  unfold fullCliqueCost
  have ha : ¬N ≤ 1 := by omega
  have hb : ¬N ≤ 2 := by omega
  simp only [ha, hb, h2, ↓reduceIte]

theorem fullCliqueCost_of_ge {Δ N : ℕ} (hΔ : 2 ≤ Δ) (h : Δ + 2 ≤ N) :
    fullCliqueCost Δ N =
      let a := Δ - 1
      let q := (N - 3) / a
      let rem := (N - 3) % a
      let k := q + 1
      let m := q - 1
      let b := Δ
      let c := rem + 2
      let legPart := 2 * (N - 1) * (N - k)
      let segPart :=
        2 * (k - 1) * c * b + c * a * m * (k - 1) + b * a * m * (k - 1) +
          a * a * (m * (m - 1) * (m + 1) / 3)
      (legPart + segPart) / 2 := by
  unfold fullCliqueCost
  have ha : ¬N ≤ 1 := by omega
  have hb : ¬N ≤ 2 := by omega
  have hc : ¬N ≤ Δ + 1 := by omega
  simp only [ha, hb, hc, ↓reduceIte]

/-- For every fixed `Δ : ℕ`, `fullCliqueCost Δ` is computable in deterministic polynomial time
in binary (`encNat`). -/
theorem computableInPolyTime_fullCliqueCost (Δ : ℕ) :
    ComputableInPolyTime (fullCliqueCost Δ) encNat encNat := by
  have hmul : ∀ {f g : ℕ → ℕ},
      ComputableInPolyTime f encNat encNat →
      ComputableInPolyTime g encNat encNat →
      ComputableInPolyTime (fun N ↦ f N * g N) encNat encNat :=
    fun hf hg ↦ binary_mul.comp (hf.prod hg)
  have hid : ComputableInPolyTime (fun N : ℕ ↦ N) encNat encNat := id'
  have hN1 : ComputableInPolyTime (fun N : ℕ ↦ N - 1) encNat encNat :=
    binary_sub' hid (const 1)
  have hN3 : ComputableInPolyTime (fun N : ℕ ↦ N - 3) encNat encNat :=
    binary_sub' hid (const 3)
  have hq : ComputableInPolyTime (fun N : ℕ ↦ (N - 3) / (Δ - 1)) encNat encNat :=
    binary_div' hN3 (const (Δ - 1))
  have hrem : ComputableInPolyTime (fun N : ℕ ↦ (N - 3) % (Δ - 1)) encNat encNat :=
    binary_mod' hN3 (const (Δ - 1))
  have hk : ComputableInPolyTime (fun N : ℕ ↦ (N - 3) / (Δ - 1) + 1) encNat encNat :=
    binary_add' hq (const 1)
  have hk1 : ComputableInPolyTime (fun N : ℕ ↦ (N - 3) / (Δ - 1) + 1 - 1) encNat encNat :=
    binary_sub' hk (const 1)
  have hm : ComputableInPolyTime (fun N : ℕ ↦ (N - 3) / (Δ - 1) - 1) encNat encNat :=
    binary_sub' hq (const 1)
  have hc : ComputableInPolyTime (fun N : ℕ ↦ (N - 3) % (Δ - 1) + 2) encNat encNat :=
    binary_add' hrem (const 2)
  have hleg : ComputableInPolyTime
      (fun N : ℕ ↦ 2 * (N - 1) * (N - ((N - 3) / (Δ - 1) + 1))) encNat encNat :=
    hmul (hmul (const 2) hN1) (binary_sub' hid hk)
  have ht1 : ComputableInPolyTime
      (fun N : ℕ ↦ 2 * ((N - 3) / (Δ - 1) + 1 - 1) * ((N - 3) % (Δ - 1) + 2) * Δ)
      encNat encNat :=
    hmul (hmul (hmul (const 2) hk1) hc) (const Δ)
  have ht2 : ComputableInPolyTime
      (fun N : ℕ ↦ ((N - 3) % (Δ - 1) + 2) * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) *
        ((N - 3) / (Δ - 1) + 1 - 1)) encNat encNat :=
    hmul (hmul (hmul hc (const (Δ - 1))) hm) hk1
  have ht3 : ComputableInPolyTime
      (fun N : ℕ ↦ Δ * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) * ((N - 3) / (Δ - 1) + 1 - 1))
      encNat encNat :=
    hmul (hmul (hmul (const Δ) (const (Δ - 1))) hm) hk1
  have hm_prod : ComputableInPolyTime
      (fun N : ℕ ↦ ((N - 3) / (Δ - 1) - 1) * (((N - 3) / (Δ - 1) - 1) - 1) *
        (((N - 3) / (Δ - 1) - 1) + 1) / 3) encNat encNat :=
    binary_div' (hmul (hmul hm (binary_sub' hm (const 1))) (binary_add' hm (const 1))) (const 3)
  have ht4 : ComputableInPolyTime
      (fun N : ℕ ↦ (Δ - 1) * (Δ - 1) *
        (((N - 3) / (Δ - 1) - 1) * (((N - 3) / (Δ - 1) - 1) - 1) *
          (((N - 3) / (Δ - 1) - 1) + 1) / 3)) encNat encNat :=
    hmul (hmul (const (Δ - 1)) (const (Δ - 1))) hm_prod
  have hseg : ComputableInPolyTime
      (fun N : ℕ ↦
        2 * ((N - 3) / (Δ - 1) + 1 - 1) * ((N - 3) % (Δ - 1) + 2) * Δ +
        ((N - 3) % (Δ - 1) + 2) * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) *
          ((N - 3) / (Δ - 1) + 1 - 1) +
        Δ * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) * ((N - 3) / (Δ - 1) + 1 - 1) +
        (Δ - 1) * (Δ - 1) *
          (((N - 3) / (Δ - 1) - 1) * (((N - 3) / (Δ - 1) - 1) - 1) *
            (((N - 3) / (Δ - 1) - 1) + 1) / 3)) encNat encNat :=
    binary_add' (binary_add' (binary_add' ht1 ht2) ht3) ht4
  have hmain : ComputableInPolyTime
      (fun N : ℕ ↦
        (2 * (N - 1) * (N - ((N - 3) / (Δ - 1) + 1)) +
          (2 * ((N - 3) / (Δ - 1) + 1 - 1) * ((N - 3) % (Δ - 1) + 2) * Δ +
          ((N - 3) % (Δ - 1) + 2) * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) *
            ((N - 3) / (Δ - 1) + 1 - 1) +
          Δ * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) * ((N - 3) / (Δ - 1) + 1 - 1) +
          (Δ - 1) * (Δ - 1) *
            (((N - 3) / (Δ - 1) - 1) * (((N - 3) / (Δ - 1) - 1) - 1) *
              (((N - 3) / (Δ - 1) - 1) + 1) / 3))) / 2) encNat encNat :=
    binary_div' (binary_add' hleg hseg) (const 2)
  have hstar : ComputableInPolyTime (fun N : ℕ ↦ (N - 1) * (N - 1)) encNat encNat := hmul hN1 hN1
  have hb3 : ComputableInPolyTime (fun N : ℕ ↦ decide (N ≤ Δ + 1)) encNat encBool :=
    binary_le' hid (const (Δ + 1))
  have hb2 : ComputableInPolyTime (fun N : ℕ ↦ decide (N ≤ 2)) encNat encBool :=
    binary_le' hid (const 2)
  have hb1 : ComputableInPolyTime (fun N : ℕ ↦ decide (N ≤ 1)) encNat encBool :=
    binary_le' hid (const 1)
  have hfn : ComputableInPolyTime
      (fun N : ℕ ↦
        if decide (N ≤ 1) then 0
        else if decide (N ≤ 2) then 1
        else if decide (N ≤ Δ + 1) then (N - 1) * (N - 1)
        else
          (2 * (N - 1) * (N - ((N - 3) / (Δ - 1) + 1)) +
            (2 * ((N - 3) / (Δ - 1) + 1 - 1) * ((N - 3) % (Δ - 1) + 2) * Δ +
            ((N - 3) % (Δ - 1) + 2) * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) *
              ((N - 3) / (Δ - 1) + 1 - 1) +
            Δ * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) * ((N - 3) / (Δ - 1) + 1 - 1) +
            (Δ - 1) * (Δ - 1) *
              (((N - 3) / (Δ - 1) - 1) * (((N - 3) / (Δ - 1) - 1) - 1) *
                (((N - 3) / (Δ - 1) - 1) + 1) / 3))) / 2) encNat encNat :=
    ite' hb1 (const 0) (ite' hb2 (const 1) (ite' hb3 hstar hmain))
  have heq : fullCliqueCost Δ =
      (fun N : ℕ ↦
        if decide (N ≤ 1) then 0
        else if decide (N ≤ 2) then 1
        else if decide (N ≤ Δ + 1) then (N - 1) * (N - 1)
        else
          (2 * (N - 1) * (N - ((N - 3) / (Δ - 1) + 1)) +
            (2 * ((N - 3) / (Δ - 1) + 1 - 1) * ((N - 3) % (Δ - 1) + 2) * Δ +
            ((N - 3) % (Δ - 1) + 2) * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) *
              ((N - 3) / (Δ - 1) + 1 - 1) +
            Δ * (Δ - 1) * ((N - 3) / (Δ - 1) - 1) * ((N - 3) / (Δ - 1) + 1 - 1) +
            (Δ - 1) * (Δ - 1) *
              (((N - 3) / (Δ - 1) - 1) * (((N - 3) / (Δ - 1) - 1) - 1) *
                (((N - 3) / (Δ - 1) - 1) + 1) / 3))) / 2) := by
    funext N
    unfold fullCliqueCost
    simp only [decide_eq_true_eq]
  rw [heq]
  exact hfn

/-! ### Exact clique-cost identities for caterpillar layouts -/

/-- Graph-isomorphic host graphs have the same clique cost `graphCost ⊤`. -/
theorem graphCost_top_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {C₁ : SimpleGraph V} {C₂ : SimpleGraph W} (e : C₁ ≃g C₂) :
    graphCost (⊤ : SimpleGraph V) C₁ = graphCost (⊤ : SimpleGraph W) C₂ := by
  have h2 : 2 * graphCost (⊤ : SimpleGraph V) C₁ = 2 * graphCost (⊤ : SimpleGraph W) C₂ := by
    rw [graphCost_top_eq, graphCost_top_eq]
    refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
    refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
    exact (e.dist_eq u v).symm
  omega

/-- Exact segment-size decomposition of `2 * graphCost ⊤ L.toSimpleGraph` for any caterpillar
layout `L`. -/
theorem two_mul_graphCost_top_layout {V : Type*} [Fintype V] (L : CaterpillarLayout V) :
    2 * graphCost (⊤ : SimpleGraph V) L.toSimpleGraph =
      2 * (Fintype.card V - 1) * (Fintype.card V - L.spine.length) +
        ∑ i : Fin L.spine.length, ∑ j : Fin L.spine.length,
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) * (L.segVerts i).card * (L.segVerts j).card := by
  classical
  rw [graphCost_top_eq]
  have hsplit : ∀ u v : V,
      L.toSimpleGraph.dist u v =
        Int.natAbs (((L.segIdx u).val : ℤ) - ((L.segIdx v).val : ℤ)) +
          ((if u = v then 0 else if L.IsLeg u then 1 else 0) +
           (if u = v then 0 else if L.IsLeg v then 1 else 0)) := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.dist_self]
    · rw [L.dist_toSimpleGraph huv]
      simp only [huv, ↓reduceIte]
      omega
  calc
    ∑ u : V, ∑ v : V, L.toSimpleGraph.dist u v
      = (∑ u : V, ∑ v : V, Int.natAbs (((L.segIdx u).val : ℤ) - ((L.segIdx v).val : ℤ))) +
        ((∑ u : V, ∑ v : V, if u = v then 0 else if L.IsLeg u then 1 else 0) +
         (∑ u : V, ∑ v : V, if u = v then 0 else if L.IsLeg v then 1 else 0)) := by
          simp_rw [hsplit, Finset.sum_add_distrib]
    _ = (∑ i : Fin L.spine.length, ∑ j : Fin L.spine.length,
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) * (L.segVerts i).card * (L.segVerts j).card) +
        2 * (Fintype.card V - 1) * (Fintype.card V - L.spine.length) := by
          congr 1
          · have hfib : ∀ f : Fin L.spine.length → ℕ,
                ∑ u : V, f (L.segIdx u) = ∑ i : Fin L.spine.length, f i * (L.segVerts i).card := by
              intro f
              rw [← Finset.sum_fiberwise_of_maps_to (g := L.segIdx)
                (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hset : Finset.univ.filter (fun u : V ↦ L.segIdx u = i) = L.segVerts i := by
                ext u; simp [L.mem_segVerts]
              rw [hset]
              calc
                ∑ u ∈ L.segVerts i, f (L.segIdx u)
                  = ∑ _u ∈ L.segVerts i, f i :=
                      Finset.sum_congr rfl fun u hu ↦ by rw [(L.mem_segVerts i u).mp hu]
                _ = (L.segVerts i).card * f i := by simp
                _ = f i * (L.segVerts i).card := mul_comm _ _
            calc
              ∑ u : V, ∑ v : V, Int.natAbs (((L.segIdx u).val : ℤ) - ((L.segIdx v).val : ℤ))
                = ∑ u : V, ∑ j : Fin L.spine.length,
                    Int.natAbs (((L.segIdx u).val : ℤ) - (j.val : ℤ)) * (L.segVerts j).card :=
                      Finset.sum_congr rfl fun u _ ↦
                        hfib (fun j ↦ Int.natAbs (((L.segIdx u).val : ℤ) - (j.val : ℤ)))
              _ = ∑ i : Fin L.spine.length,
                    (∑ j : Fin L.spine.length,
                      Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) * (L.segVerts j).card) *
                    (L.segVerts i).card :=
                      hfib (fun i ↦ ∑ j : Fin L.spine.length,
                        Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) * (L.segVerts j).card)
              _ = ∑ i : Fin L.spine.length, ∑ j : Fin L.spine.length,
                    Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) *
                      (L.segVerts i).card * (L.segVerts j).card := by
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun j _ ↦ by ring
          · have hleg_card : (Finset.univ.filter fun u : V ↦ L.IsLeg u).card =
                Fintype.card V - L.spine.length := by
              have hsum := L.sum_card_legs_add_spine_eq_card
              have htot : (Finset.univ.filter fun u : V ↦ L.IsLeg u).card =
                  ∑ i : Fin L.spine.length, (L.legs i).card := by
                rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := L.segIdx)
                  (s := Finset.univ.filter fun u : V ↦ L.IsLeg u) (t := Finset.univ)
                  (fun _ _ ↦ Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hset : (Finset.univ.filter fun u : V ↦ L.IsLeg u).filter
                    (fun u ↦ L.segIdx u = i) = L.legs i := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, L.mem_legs]
                  constructor
                  · rintro ⟨hleg, hseg⟩
                    exact ⟨hseg, fun heq ↦ (L.isLeg_iff_not_isSpine u).mp hleg
                      (by rw [heq]; exact L.isSpine_spineVert i)⟩
                  · rintro ⟨hseg, hne⟩
                    exact ⟨(L.isLeg_iff_not_isSpine u).mpr fun hsp ↦
                      hne (by rw [← hseg, (L.isSpine_iff u).mp hsp]), hseg⟩
                rw [Finset.sum_const, smul_eq_mul, mul_one, hset]
              omega
            have hleg1 : (∑ u : V, ∑ v : V, if u = v then 0 else if L.IsLeg u then 1 else 0) =
                (Fintype.card V - 1) * (Fintype.card V - L.spine.length) := by
              have hinner : ∀ u : V,
                  (∑ v : V, if u = v then 0 else if L.IsLeg u then 1 else 0) =
                  (if L.IsLeg u then 1 else 0) * (Fintype.card V - 1) := by
                intro u
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
                simp only [↓reduceIte, zero_add]
                calc
                  ∑ v ∈ Finset.univ.erase u, (if u = v then 0 else if L.IsLeg u then 1 else 0)
                    = ∑ _v ∈ Finset.univ.erase u, (if L.IsLeg u then 1 else 0) :=
                        Finset.sum_congr rfl fun v hv ↦ by
                          have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
                          simp [hne]
                  _ = (Finset.univ.erase u).card * (if L.IsLeg u then 1 else 0) := by simp
                  _ = (if L.IsLeg u then 1 else 0) * (Fintype.card V - 1) := by
                        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
                          mul_comm]
              simp_rw [hinner, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const,
                smul_eq_mul, mul_one, hleg_card, mul_comm]
            have hleg2 : (∑ u : V, ∑ v : V, if u = v then 0 else if L.IsLeg v then 1 else 0) =
                (Fintype.card V - 1) * (Fintype.card V - L.spine.length) := by
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_).trans hleg1
              by_cases h : v = u
              · subst h; simp
              · have h' : u ≠ v := Ne.symm h
                simp [h, h']
            rw [hleg1, hleg2]; ring
    _ = _ := add_comm _ _

/-- Exact cost-change identity in `ℕ` for moving a leg `v` to segment `j` on `K_N`. -/
theorem graphCost_top_moveLeg_eq {V : Type*} [Fintype V] [DecidableEq V]
    (L : CaterpillarLayout V) {v : V} (hv : L.IsLeg v) (j : Fin L.spine.length) :
    graphCost (⊤ : SimpleGraph V) (L.moveLeg v hv j).toSimpleGraph +
        ∑ x ∈ Finset.univ.erase v, L.toSimpleGraph.dist v x =
      graphCost (⊤ : SimpleGraph V) L.toSimpleGraph +
        ∑ x ∈ Finset.univ.erase v, (L.moveLeg v hv j).toSimpleGraph.dist v x := by
  classical
  have hdist_other : ∀ x y : V, x ≠ v → y ≠ v →
      (L.moveLeg v hv j).toSimpleGraph.dist x y = L.toSimpleGraph.dist x y := by
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy; simp [SimpleGraph.dist_self]
    · rw [(L.moveLeg v hv j).dist_toSimpleGraph hxy, L.dist_toSimpleGraph hxy]
      simp only [L.moveLeg_segIdx_of_ne hv j hx, L.moveLeg_segIdx_of_ne hv j hy,
        L.moveLeg_isLeg hv j]
  have hsplit : ∀ K : SimpleGraph V,
      2 * graphCost (⊤ : SimpleGraph V) K =
        (∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, K.dist x y) +
          2 * ∑ x ∈ Finset.univ.erase v, K.dist v x := by
    intro K
    rw [graphCost_top_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hvrow : ∑ y : V, K.dist v y = ∑ y ∈ Finset.univ.erase v, K.dist v y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.dist_self, zero_add]
    have hrest : ∑ x ∈ Finset.univ.erase v, ∑ y : V, K.dist x y =
        (∑ x ∈ Finset.univ.erase v, K.dist v x) +
          ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, K.dist x y := by
      have h1 : ∀ x ∈ Finset.univ.erase v,
          ∑ y : V, K.dist x y = K.dist v x + ∑ y ∈ Finset.univ.erase v, K.dist x y := by
        intro x _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.dist_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    rw [hvrow, hrest]; ring
  have h1 := hsplit (L.moveLeg v hv j).toSimpleGraph
  have h2 := hsplit L.toSimpleGraph
  have hsame : ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v,
        (L.moveLeg v hv j).toSimpleGraph.dist x y =
      ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, L.toSimpleGraph.dist x y :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
      hdist_other x y (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy)
  omega

/-- Spine vertex identity for `L.reverse`. -/
theorem reverse_spineVert {V : Type*} (L : CaterpillarLayout V)
    (i : Fin L.reverse.spine.length) :
    L.reverse.spineVert i =
      L.spineVert ⟨L.spine.length - 1 - i.val, by
        have hi : i.val < L.spine.length := by rw [← L.reverse_spine_length]; exact i.isLt
        omega⟩ :=
  L.reverse_spineVert_eq i

/-- Reversing a non-leaf layout preserves `IsNonLeaf`. -/
theorem isNonLeaf_reverse {V : Type*} [Fintype V] {L : CaterpillarLayout V}
    (hNL : L.IsNonLeaf) : L.reverse.IsNonLeaf := by
  rw [CaterpillarLayout.isNonLeaf_iff] at hNL ⊢
  intro i
  rw [L.reverse_toSimpleGraph, reverse_spineVert]
  exact hNL _

/-- Leg counts of `L.reverse` are the reversed leg counts of `L`. -/
theorem reverse_legs_card {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.reverse.spine.length) :
    (L.reverse.legs i).card =
      (L.legs ⟨L.spine.length - 1 - i.val, by
        have hi : i.val < L.spine.length := by rw [← L.reverse_spine_length]; exact i.isLt
        omega⟩).card := by
  classical
  have hi : i.val < L.spine.length := by rw [← L.reverse_spine_length]; exact i.isLt
  let i' : Fin L.spine.length := ⟨L.spine.length - 1 - i.val, by omega⟩
  have hset : L.reverse.legs i = L.legs i' := by
    ext x
    simp only [L.reverse.mem_legs, L.mem_legs, reverse_spineVert]
    constructor
    · rintro ⟨hidx, hne⟩
      refine ⟨Fin.ext ?_, hne⟩
      have hv := congrArg Fin.val hidx
      rw [L.reverse_segIdx_val] at hv
      change (L.segIdx x).val = L.spine.length - 1 - i.val
      omega
    · rintro ⟨hidx, hne⟩
      refine ⟨Fin.ext ?_, hne⟩
      have hv := congrArg Fin.val hidx
      change (L.segIdx x).val = L.spine.length - 1 - i.val at hv
      rw [L.reverse_segIdx_val]
      omega
  rw [hset]

/-- Number of non-leaf neighbors of a spine vertex is bounded by its number of adjacent spine
positions. -/
theorem nonLeaf_neighbor_card_spineVert {V : Type*} [Fintype V]
    {L : CaterpillarLayout V} (i : Fin L.spine.length) :
    (by classical exact ((L.toSimpleGraph.neighborFinset (L.spineVert i)).filter
      fun w ↦ w ∈ nonLeafSet L.toSimpleGraph).card) ≤
      (if 0 < i.val then 1 else 0) + (if i.val + 1 < L.spine.length then 1 else 0) := by
  classical
  have hsub : ((L.toSimpleGraph.neighborFinset (L.spineVert i)).filter
      fun w ↦ w ∈ nonLeafSet L.toSimpleGraph) ⊆
      (if h0 : 0 < i.val then {L.spineVert ⟨i.val - 1, by omega⟩} else ∅) ∪
      (if h1 : i.val + 1 < L.spine.length then {L.spineVert ⟨i.val + 1, h1⟩} else ∅) := by
    intro w hw
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    have hw_sp : L.IsSpine w := by
      by_contra hnot
      have hdeg1 := L.degree_toSimpleGraph_of_isLeg ((L.isLeg_iff_not_isSpine w).mpr hnot)
      exact ((mem_nonLeafSet_iff).mp hw.2) hdeg1
    have hadj := (L.toSimpleGraph_adj (L.spineVert i) w).mp hw.1
    rcases hadj with ⟨-, -, hstep⟩ | ⟨-, hleg, -⟩ | ⟨hleg, -, -⟩
    · have hseg_i : L.segIdx (L.spineVert i) = i := L.segIdx_spine i
      rw [hseg_i] at hstep
      rw [Finset.mem_union]
      rcases hstep with h1 | h2
      · right
        have hlt : i.val + 1 < L.spine.length := by omega
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
        rw [← (L.isSpine_iff w).mp hw_sp]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · left
        have hpos : 0 < i.val := by omega
        simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
        rw [← (L.isSpine_iff w).mp hw_sp]
        congr 1; exact Fin.ext (by dsimp only; omega)
    · exact absurd hw_sp ((L.isLeg_iff_not_isSpine w).mp hleg)
    · exact absurd (L.isSpine_spineVert i) ((L.isLeg_iff_not_isSpine _).mp hleg)
  have hle := Finset.card_le_card hsub
  have hu := Finset.card_union_le
    (if h0 : 0 < i.val then ({L.spineVert ⟨i.val - 1, by omega⟩} : Finset V) else ∅)
    (if h1 : i.val + 1 < L.spine.length then {L.spineVert ⟨i.val + 1, h1⟩} else ∅)
  have hc1 : (if h0 : 0 < i.val then ({L.spineVert ⟨i.val - 1, by omega⟩} : Finset V) else ∅).card =
      if 0 < i.val then 1 else 0 := by split_ifs <;> simp
  have hc2 : (if h1 : i.val + 1 < L.spine.length then
      ({L.spineVert ⟨i.val + 1, h1⟩} : Finset V) else ∅).card =
      if i.val + 1 < L.spine.length then 1 else 0 := by split_ifs <;> simp
  omega

private theorem moveLeg_hasMaxDegree_of_lt {V : Type*} [Fintype V] {Δ : ℕ}
    {L : CaterpillarLayout V} (hΔ : L.HasMaxDegree Δ) {v : V} (hv : L.IsLeg v)
    {j : Fin L.spine.length}
    (hdeg_lt : (L.legs j).card + (if 0 < j.val then 1 else 0) +
      (if j.val + 1 < L.spine.length then 1 else 0) < Δ) :
    (L.moveLeg v hv j).HasMaxDegree Δ := by
  classical
  have hlen_eq : (L.moveLeg v hv j).spine.length = L.spine.length := rfl
  rw [CaterpillarLayout.hasMaxDegree_iff] at hΔ ⊢
  intro i
  let i0 : Fin L.spine.length := ⟨i.val, by have := i.isLt; omega⟩
  have hsp_v : (L.moveLeg v hv j).spineVert i = L.spineVert i0 := rfl
  by_cases hij : i0 = j
  · have hsub : (L.moveLeg v hv j).legs i ⊆ insert v (L.legs i0) := by
      intro x hx
      rw [Finset.mem_insert]
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        rw [CaterpillarLayout.mem_legs] at hx ⊢
        refine ⟨?_, by rw [← hsp_v]; exact hx.2⟩
        have h1 : ((L.moveLeg v hv j).segIdx x).val = i.val := congrArg Fin.val hx.1
        have h2 : (L.moveLeg v hv j).segIdx x = L.segIdx x := L.moveLeg_segIdx_of_ne hv j hxv
        exact Fin.ext (by rw [← congrArg Fin.val h2]; exact h1)
    have hcard : ((L.moveLeg v hv j).legs i).card ≤ (L.legs i0).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [hij] at hcard
    have hi_val : i.val = j.val := congrArg Fin.val hij
    have hl_val : (L.moveLeg v hv j).spine.length = L.spine.length := hlen_eq
    change ((L.moveLeg v hv j).legs i).card + (if 0 < i.val then 1 else 0) +
      (if i.val + 1 < (L.moveLeg v hv j).spine.length then 1 else 0) ≤ Δ
    rw [hi_val, hl_val]
    omega
  · have hsub : (L.moveLeg v hv j).legs i ⊆ L.legs i0 := by
      intro x hx
      rw [CaterpillarLayout.mem_legs] at hx ⊢
      have hxv : x ≠ v := by
        intro heq
        have h1 : ((L.moveLeg v hv j).segIdx v).val = i.val :=
          congrArg Fin.val ((congrArg (L.moveLeg v hv j).segIdx heq.symm).trans hx.1)
        have h2 : ((L.moveLeg v hv j).segIdx v).val = j.val :=
          congrArg Fin.val (L.moveLeg_segIdx_self hv j)
        exact hij (Fin.ext (by dsimp only [i0]; omega))
      refine ⟨?_, by rw [← hsp_v]; exact hx.2⟩
      have h1 : ((L.moveLeg v hv j).segIdx x).val = i.val := congrArg Fin.val hx.1
      have h2 : (L.moveLeg v hv j).segIdx x = L.segIdx x := L.moveLeg_segIdx_of_ne hv j hxv
      exact Fin.ext (by rw [← congrArg Fin.val h2]; exact h1)
    have hcard : ((L.moveLeg v hv j).legs i).card ≤ (L.legs i0).card := Finset.card_le_card hsub
    have hle := hΔ i0
    have hl_val : (L.moveLeg v hv j).spine.length = L.spine.length := hlen_eq
    have hi_val : i.val = i0.val := rfl
    change ((L.moveLeg v hv j).legs i).card + (if 0 < i.val then 1 else 0) +
      (if i.val + 1 < (L.moveLeg v hv j).spine.length then 1 else 0) ≤ Δ
    rw [hi_val, hl_val]
    omega

/-- Core oriented step of Lemma `prop:opt_clique`: a non-full non-leaf layout with
`r_0 ≤ r_{k-1}` and `k ≥ 2` is strictly improved on `K_N` by moving a leg of `s_0` to the
closest non-full segment `s_i` (`i ≥ 1`). -/
private theorem isFull_of_oriented_optimal_top {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {L : CaterpillarLayout V} (hNL : L.IsNonLeaf) (hL_len : 2 ≤ L.spine.length)
    (hopt : IsOptimalFor (degreeCaterpillars V Δ) (⊤ : SimpleGraph V) L.toSimpleGraph)
    (hr0_le : (L.legs ⟨0, by omega⟩).card ≤ (L.legs ⟨L.spine.length - 1, by omega⟩).card) :
    IsFullDegreeCaterpillar Δ L.toSimpleGraph := by
  classical
  have hopt' := isOptimalFor_iff.mp hopt
  have hdegCat : IsDegreeCaterpillar Δ L.toSimpleGraph := mem_degreeCaterpillars.mp hopt'.1
  let i0 : Fin L.spine.length := ⟨0, by omega⟩
  let ilast : Fin L.spine.length := ⟨L.spine.length - 1, by omega⟩
  by_contra hnotfull
  have hL_max : L.HasMaxDegree Δ := by
    rw [CaterpillarLayout.hasMaxDegree_iff]
    intro j
    rw [← L.degree_toSimpleGraph_spineVert j]
    exact ((isDegreeCaterpillar_iff).mp hdegCat).2 (L.spineVert j)
  have hr0_pos : 0 < (L.legs i0).card := by
    have hmem := (CaterpillarLayout.isNonLeaf_iff.mp hNL) i0
    rw [mem_nonLeafSet_iff, L.degree_toSimpleGraph_spineVert i0] at hmem
    have h1 : (if 0 < i0.val then 1 else 0) = 0 := rfl
    have h2 : (if i0.val + 1 < L.spine.length then 1 else 0) = 1 := by simp [i0]; omega
    omega
  have hex_nonfull : ∃ j : Fin L.spine.length, 0 < j.val ∧
      L.toSimpleGraph.degree (L.spineVert j) < Δ := by
    by_contra hall
    push Not at hall
    apply hnotfull
    rw [isFullDegreeCaterpillar_iff]
    refine ⟨hdegCat, L.spineVert i0, fun v hv ↦ ?_⟩
    have hv_sp : L.IsSpine v := by
      by_contra hnot
      exact ((mem_nonLeafSet_iff).mp hv)
        (L.degree_toSimpleGraph_of_isLeg ((L.isLeg_iff_not_isSpine v).mpr hnot))
    by_cases h0 : (L.segIdx v).val = 0
    · right
      have hidx : L.segIdx v = i0 := Fin.ext h0
      have hv0 : v = L.spineVert i0 := by rw [← (L.isSpine_iff v).mp hv_sp, hidx]
      refine ⟨hv0, ?_⟩
      rw [hv0]
      have hle := nonLeaf_neighbor_card_spineVert (L := L) i0
      have ha : (if 0 < i0.val then 1 else 0) = 0 := rfl
      have hb : (if i0.val + 1 < L.spine.length then 1 else 0) = 1 := by simp [i0]; omega
      omega
    · left
      have hge := hall (L.segIdx v) (by omega)
      rw [(L.isSpine_iff v).mp hv_sp] at hge
      have hle := ((isDegreeCaterpillar_iff).mp hdegCat).2 v
      omega
  have hex_nat : ∃ m : ℕ, ∃ hm : m < L.spine.length, 0 < m ∧
      L.toSimpleGraph.degree (L.spineVert ⟨m, hm⟩) < Δ := by
    obtain ⟨j, hjpos, hjlt⟩ := hex_nonfull
    exact ⟨j.val, j.isLt, hjpos, hjlt⟩
  let iVal : ℕ := Nat.find hex_nat
  obtain ⟨hi_lt, hi_pos, hi_deg⟩ := Nat.find_spec hex_nat
  let i : Fin L.spine.length := ⟨iVal, hi_lt⟩
  have hmid_full : ∀ t : Fin L.spine.length, 0 < t.val → t.val < i.val →
      (L.segVerts t).card = Δ - 1 := by
    intro t ht0 hti
    have hnot : ¬(∃ hm : t.val < L.spine.length, 0 < t.val ∧
        L.toSimpleGraph.degree (L.spineVert ⟨t.val, hm⟩) < Δ) :=
      Nat.find_min hex_nat hti
    have hge : Δ ≤ L.toSimpleGraph.degree (L.spineVert t) := by
      by_contra hlt
      have hteq : (⟨t.val, t.isLt⟩ : Fin L.spine.length) = t := Fin.ext rfl
      exact hnot ⟨t.isLt, ht0, by rw [hteq]; omega⟩
    have hle := ((isDegreeCaterpillar_iff).mp hdegCat).2 (L.spineVert t)
    have hdeg := L.degree_toSimpleGraph_spineVert t
    have hseg := L.card_segVerts_eq_card_legs_add_one t
    have h1 : (if 0 < t.val then 1 else 0) = 1 := by simp [ht0]
    have h2 : (if t.val + 1 < L.spine.length then 1 else 0) = 1 := by
      have : t.val + 1 < L.spine.length := by omega
      simp [this]
    omega
  obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hr0_pos
  have hv_seg : L.segIdx v = i0 := ((L.mem_legs i0 v).mp hv_mem).1
  have hv_leg : L.IsLeg v := (L.isLeg_iff_not_isSpine v).mpr fun hsp ↦
    ((L.mem_legs i0 v).mp hv_mem).2 (by rw [← hv_seg, (L.isSpine_iff v).mp hsp])
  have hL'_max : (L.moveLeg v hv_leg i).HasMaxDegree Δ := by
    apply moveLeg_hasMaxDegree_of_lt hL_max hv_leg
    rwa [← L.degree_toSimpleGraph_spineVert i]
  have hL'_cat : (L.moveLeg v hv_leg i).toSimpleGraph ∈ degreeCaterpillars V Δ :=
    mem_degreeCaterpillars.mpr
      ((L.moveLeg v hv_leg i).toSimpleGraph_isDegreeCaterpillar hL'_max (Or.inl (by omega)))
  have hD_lt : ∑ x ∈ Finset.univ.erase v, (L.moveLeg v hv_leg i).toSimpleGraph.dist v x <
      ∑ x ∈ Finset.univ.erase v, L.toSimpleGraph.dist v x := by
    have hdist_old : ∀ x ∈ Finset.univ.erase v,
        L.toSimpleGraph.dist v x = (L.segIdx x).val + 1 + if L.IsLeg x then 1 else 0 := by
      intro x hx
      have hne : v ≠ x := (Finset.ne_of_mem_erase hx).symm
      rw [L.dist_toSimpleGraph hne]
      simp only [hv_seg, hv_leg, ↓reduceIte, i0]
      have h0 : Int.natAbs (((0 : ℕ) : ℤ) - ((L.segIdx x).val : ℤ)) = (L.segIdx x).val := by omega
      rw [h0]
    have hdist_new : ∀ x ∈ Finset.univ.erase v,
        (L.moveLeg v hv_leg i).toSimpleGraph.dist v x =
          Int.natAbs ((i.val : ℤ) - ((L.segIdx x).val : ℤ)) + 1 +
            if L.IsLeg x then 1 else 0 := by
      intro x hx
      have hne : v ≠ x := (Finset.ne_of_mem_erase hx).symm
      rw [(L.moveLeg v hv_leg i).dist_toSimpleGraph hne]
      simp only [L.moveLeg_segIdx_self, L.moveLeg_segIdx_of_ne hv_leg i hne.symm,
        L.moveLeg_isLeg hv_leg i, hv_leg, ↓reduceIte]
    rw [Finset.sum_congr rfl hdist_new, Finset.sum_congr rfl hdist_old]
    simp_rw [Finset.sum_add_distrib]
    suffices hseg_lt :
        ∑ x ∈ Finset.univ.erase v, Int.natAbs ((i.val : ℤ) - ((L.segIdx x).val : ℤ)) <
          ∑ x ∈ Finset.univ.erase v, (L.segIdx x).val by omega
    have hfib_erase : ∀ f : Fin L.spine.length → ℕ,
        ∑ x ∈ Finset.univ.erase v, f (L.segIdx x) =
          ∑ j : Fin L.spine.length,
            f j * ((L.segVerts j).card - if j = i0 then 1 else 0) := by
      intro f
      rw [← Finset.sum_fiberwise_of_maps_to (g := L.segIdx)
        (s := Finset.univ.erase v) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hset : (Finset.univ.erase v).filter (fun x : V ↦ L.segIdx x = j) =
          (L.segVerts j).erase v := by
        ext x; simp [L.mem_segVerts, and_comm]
      rw [hset]
      have hcard_e : ((L.segVerts j).erase v).card =
          (L.segVerts j).card - if j = i0 then 1 else 0 := by
        by_cases hj0 : j = i0
        · subst hj0
          rw [Finset.card_erase_of_mem ((L.mem_segVerts i0 v).mpr hv_seg)]
          simp
        · rw [Finset.erase_eq_of_notMem (by rw [L.mem_segVerts]; rw [hv_seg]; exact Ne.symm hj0)]
          simp [hj0]
      calc
        ∑ x ∈ (L.segVerts j).erase v, f (L.segIdx x)
          = ∑ _x ∈ (L.segVerts j).erase v, f j :=
              Finset.sum_congr rfl fun x hx ↦ by
                rw [(L.mem_segVerts j x).mp (Finset.mem_of_mem_erase hx)]
        _ = ((L.segVerts j).erase v).card * f j := by simp
        _ = f j * ((L.segVerts j).card - if j = i0 then 1 else 0) := by
              rw [hcard_e, mul_comm]
    rw [hfib_erase (fun j ↦ Int.natAbs ((i.val : ℤ) - (j.val : ℤ))), hfib_erase Fin.val]
    let S_mid : Finset (Fin L.spine.length) := Finset.univ.filter fun t ↦ 0 < t.val ∧ t.val < i.val
    let S_hi : Finset (Fin L.spine.length) := Finset.univ.filter fun t ↦ i.val ≤ t.val
    have hpart : ∀ g : Fin L.spine.length → ℕ,
        ∑ j : Fin L.spine.length, g j = g i0 + (∑ t ∈ S_mid, g t) + ∑ t ∈ S_hi, g t := by
      intro g
      have hu1 : (Finset.univ : Finset (Fin L.spine.length)) = {i0} ∪ (S_mid ∪ S_hi) := by
        ext t
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, S_mid, S_hi,
          Finset.mem_filter, true_and, true_iff]
        by_cases h0 : t.val = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases hi' : t.val < i.val
          · exact Or.inr (Or.inl ⟨by omega, hi'⟩)
          · exact Or.inr (Or.inr (by omega))
      have hd1 : Disjoint ({i0} : Finset (Fin L.spine.length)) (S_mid ∪ S_hi) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_union]
        simp only [S_mid, S_hi, Finset.mem_filter, Finset.mem_univ, true_and, i0]
        dsimp only [i]
        omega
      have hd2 : Disjoint S_mid S_hi := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [S_mid, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
        omega
      rw [hu1, Finset.sum_union hd1, Finset.sum_singleton, Finset.sum_union hd2, add_assoc]
    rw [hpart, hpart]
    have hmid_eq :
        ∑ t ∈ S_mid, Int.natAbs ((i.val : ℤ) - (t.val : ℤ)) *
            ((L.segVerts t).card - if t = i0 then 1 else 0) =
        ∑ t ∈ S_mid, t.val * ((L.segVerts t).card - if t = i0 then 1 else 0) := by
      have hsimp_l : ∀ t ∈ S_mid,
          Int.natAbs ((i.val : ℤ) - (t.val : ℤ)) *
            ((L.segVerts t).card - if t = i0 then 1 else 0) =
          (i.val - t.val) * (Δ - 1) := by
        intro t ht
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hne : t ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0] at this; omega
        simp only [hne, ↓reduceIte, Nat.sub_zero, hmid_full t ht.1 ht.2]
        congr 1; omega
      have hsimp_r : ∀ t ∈ S_mid,
          t.val * ((L.segVerts t).card - if t = i0 then 1 else 0) = t.val * (Δ - 1) := by
        intro t ht
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hne : t ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0] at this; omega
        simp only [hne, ↓reduceIte, Nat.sub_zero, hmid_full t ht.1 ht.2]
      rw [Finset.sum_congr rfl hsimp_l, Finset.sum_congr rfl hsimp_r]
      refine Finset.sum_bij (fun t ht ↦ ⟨i.val - t.val, by
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht; omega⟩)
        ?_ ?_ ?_ ?_
      · intro t ht
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro b hb
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨⟨i.val - b.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro t _; rfl
    have hi0_l : Int.natAbs ((i.val : ℤ) - (i0.val : ℤ)) *
        ((L.segVerts i0).card - if i0 = i0 then 1 else 0) = i.val * (L.legs i0).card := by
      simp only [↓reduceIte, L.card_segVerts_eq_card_legs_add_one, Nat.add_sub_cancel, i0]
      have h0 : Int.natAbs ((i.val : ℤ) - ((0 : ℕ) : ℤ)) = i.val := by omega
      rw [h0]
    have hi0_r : i0.val * ((L.segVerts i0).card - if i0 = i0 then 1 else 0) = 0 := by
      simp [i0]
    have hhi_diff :
        (∑ t ∈ S_hi, Int.natAbs ((i.val : ℤ) - (t.val : ℤ)) *
            ((L.segVerts t).card - if t = i0 then 1 else 0)) +
          i.val * (∑ t ∈ S_hi, (L.segVerts t).card) =
        ∑ t ∈ S_hi, t.val * ((L.segVerts t).card - if t = i0 then 1 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hne : t ≠ i0 := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [i0, i] at hv ht; omega
      simp only [hne, ↓reduceIte, Nat.sub_zero]
      have habs : Int.natAbs ((i.val : ℤ) - (t.val : ℤ)) = t.val - i.val := by omega
      rw [habs, ← Nat.add_mul, Nat.sub_add_cancel ht]
    have hhi_lb : (L.legs i0).card < ∑ t ∈ S_hi, (L.segVerts t).card := by
      have hlast_mem : ilast ∈ S_hi := by
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, ilast, i]
        omega
      have hle := Finset.single_le_sum (f := fun t ↦ (L.segVerts t).card)
        (fun _ _ ↦ Nat.zero_le _) hlast_mem
      rw [L.card_segVerts_eq_card_legs_add_one] at hle
      have hr0_le' : (L.legs i0).card ≤ (L.legs ilast).card := hr0_le
      omega
    have hmul_lt : i.val * (L.legs i0).card < i.val * ∑ t ∈ S_hi, (L.segVerts t).card :=
      Nat.mul_lt_mul_of_pos_left hhi_lb hi_pos
    rw [hi0_l, hi0_r, zero_add, hmid_eq]
    omega
  have hcost_eq := graphCost_top_moveLeg_eq L hv_leg i
  have hmin := hopt'.2 (L.moveLeg v hv_leg i).toSimpleGraph hL'_cat
  omega

/-- **Lemma `prop:opt_clique`** (`main.tex:842-863`): for every `Δ ≥ 2`, every optimal
degree-`Δ` caterpillar for the complete graph `K_N` (`⊤`) is full. -/
theorem isFullDegreeCaterpillar_of_isOptimal_top {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {C : SimpleGraph V} (hopt : IsOptimalFor (degreeCaterpillars V Δ) (⊤ : SimpleGraph V) C) :
    IsFullDegreeCaterpillar Δ C := by
  classical
  have hopt' := isOptimalFor_iff.mp hopt
  have hdegCat : IsDegreeCaterpillar Δ C := mem_degreeCaterpillars.mp hopt'.1
  have hcat : IsCaterpillar C := (isDegreeCaterpillar_iff.mp hdegCat).1
  have htree : C.IsTree := (isCaterpillar_iff.mp hcat).1
  have hne : Nonempty V := htree.connected.nonempty
  by_cases hcard3 : 3 ≤ Fintype.card V
  · obtain ⟨L₀, hL₀_eq, hL₀_NL⟩ :=
      CaterpillarLayout.exists_nonleaf_layout_of_isCaterpillar hcat hcard3
    by_cases hk1 : L₀.spine.length = 1
    · rw [isFullDegreeCaterpillar_iff]
      refine ⟨hdegCat, L₀.spineVert ⟨0, L₀.spine_length_pos⟩, fun v hv ↦ Or.inr ?_⟩
      have hv_sp : L₀.IsSpine v := by
        by_contra hnot
        have hdeg1 := L₀.degree_toSimpleGraph_of_isLeg ((L₀.isLeg_iff_not_isSpine v).mpr hnot)
        rw [hL₀_eq] at hdeg1
        exact ((mem_nonLeafSet_iff).mp hv) hdeg1
      have hidx : L₀.segIdx v = ⟨0, L₀.spine_length_pos⟩ := Fin.ext (by omega)
      have hv0 : v = L₀.spineVert ⟨0, L₀.spine_length_pos⟩ := by
        rw [← (L₀.isSpine_iff v).mp hv_sp, hidx]
      refine ⟨hv0, ?_⟩
      rw [hv0]
      have hle := nonLeaf_neighbor_card_spineVert (L := L₀) ⟨0, L₀.spine_length_pos⟩
      rw [hL₀_eq] at hle
      dsimp only at hle
      have h0 : (if 0 < (0 : ℕ) then 1 else 0) = 0 := rfl
      have h1 : (if 0 + 1 < L₀.spine.length then 1 else 0) = 0 := by simp [hk1]
      omega
    · have hk2 : 2 ≤ L₀.spine.length := by have := L₀.spine_length_pos; omega
      by_cases hdir : (L₀.legs ⟨0, by omega⟩).card ≤ (L₀.legs ⟨L₀.spine.length - 1, by omega⟩).card
      · rw [← hL₀_eq]
        exact isFull_of_oriented_optimal_top hΔ hL₀_NL hk2 (hL₀_eq.symm ▸ hopt) hdir
      · have hrev_len : 2 ≤ L₀.reverse.spine.length := by
          rw [L₀.reverse_spine_length]; exact hk2
        have hrev_eq : L₀.reverse.toSimpleGraph = C := by rw [L₀.reverse_toSimpleGraph, hL₀_eq]
        have hrev_dir : (L₀.reverse.legs ⟨0, by omega⟩).card ≤
            (L₀.reverse.legs ⟨L₀.reverse.spine.length - 1, by omega⟩).card := by
          rw [reverse_legs_card, reverse_legs_card]
          have hlen_r : L₀.reverse.spine.length = L₀.spine.length := List.length_reverse
          have h1 : (⟨L₀.spine.length - 1 - 0, by omega⟩ : Fin L₀.spine.length) =
              ⟨L₀.spine.length - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h2 : (⟨L₀.spine.length - 1 - (L₀.reverse.spine.length - 1), by omega⟩ :
              Fin L₀.spine.length) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, h2]
          omega
        rw [← hrev_eq]
        exact isFull_of_oriented_optimal_top hΔ (isNonLeaf_reverse hL₀_NL) hrev_len
          (hrev_eq.symm ▸ hopt) hrev_dir
  · rw [isFullDegreeCaterpillar_iff]
    refine ⟨hdegCat, Classical.arbitrary V, fun v hv ↦ Or.inr ?_⟩
    by_cases hc1 : Fintype.card V = 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨Subsingleton.elim v _, ?_⟩
      have hdeg0 : C.degree v = 0 := by
        have hlt : C.degree v < 1 := by rw [← hc1]; exact C.degree_lt_card_verts v
        omega
      have hle : ((C.neighborFinset v).filter fun w ↦ w ∈ nonLeafSet C).card ≤ C.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_filter_le _ _
      omega
    · have hc2 : Fintype.card V = 2 := by
        have := Fintype.card_pos (α := V)
        omega
      have hdeg1 : C.degree v = 1 := by
        have hlt : C.degree v < 2 := by rw [← hc2]; exact C.degree_lt_card_verts v
        have hpos : 0 < C.degree v := by
          obtain ⟨u, w, huw⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
          have hne_v : ∃ z : V, z ≠ v := by
            by_cases h : u = v
            · exact ⟨w, fun h' ↦ huw (h.trans h'.symm)⟩
            · exact ⟨u, h⟩
          obtain ⟨z, hzv⟩ := hne_v
          obtain ⟨p⟩ := htree.connected v z
          cases p with
          | nil => exact absurd rfl hzv.symm
          | @cons _ y _ hvy _ =>
            exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset C v y).mpr hvy⟩
        omega
      exact absurd hdeg1 ((mem_nonLeafSet_iff).mp hv)

end

end Papers.arxiv_2608_24510
