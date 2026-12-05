module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.DeleteHeavy
public import Papers.arxiv_2602_18317.FindHole
public import Papers.arxiv_2602_18317.GyarfasSeparator
public import Papers.arxiv_2602_18317.HoleGeometry
public import Papers.arxiv_2602_18317.LayerCones

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branching Family Definitions and Long-Hole Setup (`arXiv:2602.18317`)

Defines the step-counted branching-family enumeration `buildBranchingFamily` for Claim 1
(`clm:set_X`, `main.tex:451-472`) together with shared parameter arithmetic, hole connectivity,
component separation, and long-hole reduction lemmas used by `BranchingFamily.lean`.

## Main definitions

* `Papers.arxiv_2602_18317.branchForHeight`: generates pairs `(X, I₀)` for a fixed layer height.
* `Papers.arxiv_2602_18317.branchForI0`: generates pairs `(X, I₀)` for one guessed set `I₀`.
* `Papers.arxiv_2602_18317.buildBranchingFamily`: step-counted enumeration of $\mathcal{X}$.

## Main results

* `Papers.arxiv_2602_18317.branchParams_arith`: parameter inequalities for `β`, `γ`, `K`, `b`,
  and `d`.
* `Papers.arxiv_2602_18317.branchForHeight_bounds`: length and time bounds for `branchForHeight`.
* `Papers.arxiv_2602_18317.longHole_component_setup`: shared connectivity, shortest-hole, and
  3-vertex attachment setup for the long-hole branch `G₁`.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

section BranchingSetup

variable {V : Type*}

/-! ### 1. Arithmetic Bounds for Branching Parameters -/

/-- Numerical inequalities tying `β ≤ 1/5`, `t ≥ 4`, `γ = β^3 / (1000 * t)`, `K = ⌈5 / β⌉`,
`b = 4 * K + 1`, and `d = 2 * b * K`. -/
theorem branchParams_arith {t : ℕ} (ht : 4 ≤ t) {β : ℝ} (hβ0 : 0 < β) (hβ5 : β ≤ 1 / 5) :
    let γ := β ^ 3 / (1000 * (t : ℝ))
    let K := Nat.ceil (5 / β)
    let b := 4 * K + 1
    let d := 2 * b * K
    25 ≤ K ∧ 0 < γ ∧ γ < 1 ∧
    5 ≤ (K : ℝ) * β ∧
    (t : ℝ) * γ ≤ β / 5 ∧
    ((max (2 * t + 8) (6 * d) : ℕ) : ℝ) * γ ≤ β ∧
    ((3 * d : ℕ) : ℝ) * γ ≤ β / 5 := by
  intro γ K b d
  have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith
  have h5β : (25 : ℝ) ≤ 5 / β := by
    rw [le_div_iff₀ hβ0]; linarith
  have hK_ge_div : 5 / β ≤ (K : ℝ) := Nat.le_ceil _
  have hK_ge25 : 25 ≤ K := by
    have : (25 : ℝ) ≤ (K : ℝ) := h5β.trans hK_ge_div
    exact_mod_cast this
  have hK_lt : (K : ℝ) < 5 / β + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKβ_ge : 5 ≤ (K : ℝ) * β := by
    have := mul_le_mul_of_nonneg_right hK_ge_div (le_of_lt hβ0)
    rwa [div_mul_cancel₀ _ (ne_of_gt hβ0)] at this
  have hKβ_le : 5 * (K : ℝ) * β ≤ 26 := by
    have h1 : (K : ℝ) * β < (5 / β + 1) * β := mul_lt_mul_of_pos_right hK_lt hβ0
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hβ0), one_mul] at h1
    linarith
  have hbβ_le : (b : ℝ) * β ≤ 21 := by
    have hbR : (b : ℝ) = 4 * (K : ℝ) + 1 := by simp [b]
    rw [hbR]; nlinarith
  have hdβ2_le : 5 * (d : ℝ) * β ^ 2 ≤ 1092 := by
    have hdR : (d : ℝ) = 2 * (b : ℝ) * (K : ℝ) := by simp [d]
    have hprod : ((b : ℝ) * β) * (5 * (K : ℝ) * β) ≤ 21 * 26 := by
      have h1 : 0 ≤ (b : ℝ) * β := by positivity
      have h2 : 0 ≤ 5 * (K : ℝ) * β := by positivity
      nlinarith
    have heq : 5 * (d : ℝ) * β ^ 2 = 2 * (((b : ℝ) * β) * (5 * (K : ℝ) * β)) := by
      rw [hdR]; ring
    linarith
  have hγ0 : 0 < γ := by positivity
  have htγ : (t : ℝ) * γ = β ^ 3 / 1000 := by
    dsimp only [γ]; field_simp
  have hβ2_le : β ^ 2 ≤ 1 / 25 := by nlinarith
  have htγ_le : (t : ℝ) * γ ≤ β / 5 := by
    rw [htγ]; nlinarith
  have hγ1 : γ < 1 := by nlinarith
  have h3dγ : ((3 * d : ℕ) : ℝ) * γ ≤ β / 5 := by
    have hcast : ((3 * d : ℕ) : ℝ) = 3 * (d : ℝ) := by push_cast; ring
    rw [hcast]
    have hnum : 3 * (d : ℝ) * γ * (1000 * (t : ℝ)) = 3 * (d : ℝ) * β ^ 3 := by
      dsimp only [γ]; field_simp
    have hden_pos : (0 : ℝ) < 1000 * (t : ℝ) := by linarith
    have hbound : 3 * (d : ℝ) * β ^ 3 ≤ (β / 5) * (1000 * (t : ℝ)) := by
      have h1 : 5 * (d : ℝ) * β ^ 3 ≤ 1092 * β := by
        have := mul_le_mul_of_nonneg_right hdβ2_le (le_of_lt hβ0)
        linarith [show 5 * (d : ℝ) * β ^ 2 * β = 5 * (d : ℝ) * β ^ 3 by ring]
      nlinarith
    nlinarith
  have hmax_le : ((max (2 * t + 8) (6 * d) : ℕ) : ℝ) * γ ≤ β := by
    rcases le_total (2 * t + 8) (6 * d) with hle | hle
    · rw [max_eq_right hle]
      have hcast : ((6 * d : ℕ) : ℝ) = 2 * ((3 * d : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; linarith
    · rw [max_eq_left hle]
      have hcast : ((2 * t + 8 : ℕ) : ℝ) ≤ 4 * (t : ℝ) := by push_cast; linarith
      nlinarith
  exact ⟨hK_ge25, hγ0, hγ1, hKβ_ge, htγ_le, hmax_le, h3dγ⟩

/-! ### 2. Step-Counted Construction of the Branching Family $\mathcal{X}$ -/

/-- Step-counted generation of pairs `(X, I₀)` for a fixed layer height `h'` in the long-hole
regime of Claim 1 (`main.tex:593-757`). -/
@[expose] def branchForHeight [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (K_strata b d : ℕ) (I₀ X₀ X₁ : Finset V) (V₁ : Finset V)
    (H₁ : List ↥(V₁ : Set V)) (hm : 0 < H₁.length) (layers : List (Finset ↥(V₁ : Set V)))
    (h' : ℕ) : TimeM ℕ (List (Finset V × Finset V)) :=
  let G₁ := G.induce (V₁ : Set V)
  let H₁set : Finset ↥(V₁ : Set V) := H₁.toFinset
  let X₂ : Finset V := (layers.getD h' ∅).image Subtype.val
  let V₂ : Finset ↥(V₁ : Set V) := (Finset.range h').biUnion fun k ↦ layers.getD k ∅
  charge 1 <|
    seqM (timedCones G₁ H₁set layers h') fun cones ↦
      let D : Fin H₁.length → Finset ↥(V₁ : Set V) := fun i ↦
        V₂.filter fun v ↦ H₁[i] ∈ cones v
      seqM (timedFindMinHeavyArc hm D V₂.card) fun ⟨a₁, L⟩ ↦
        let m := H₁.length
        let pairList : List (Finset V × Finset V) :=
          (List.range K_strata).flatMap fun j₃ ↦
            (List.range K_strata).map fun j₄ ↦
              let a := (a₁ + m - d + 2 * j₃ * b) % m
              let a' := (a₁ + L + 2 * j₄ * b) % m
              let X₃ : Finset V := (arcFiberUnion hm D a b).image Subtype.val
              let X₄ : Finset V := (arcFiberUnion hm D a' b).image Subtype.val
              if L ≤ d then
                let gap := cyclicFwd m a a'
                let Harc : Finset V :=
                  (Finset.Ico b gap).image fun r ↦ (H₁[(a + r) % m]'(Nat.mod_lt _ hm)).1
                let X₅ : Finset V := closedNbhdFinset G Harc
                (X₀ ∪ X₁ ∪ X₂ ∪ X₃ ∪ X₄ ∪ X₅, I₀)
              else
                (X₀ ∪ X₁ ∪ X₂ ∪ X₃ ∪ X₄, I₀)
        ⟨pairList, K_strata * K_strata * (Fintype.card V * Fintype.card V + 1) + 1⟩

/-- Step-counted generation of pairs `(X, I₀)` for a single guessed independent set `I₀ ∈ ℐ₀`. -/
@[expose] def branchForI0 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) (t K_strata : ℕ) (I₀ : Finset V) :
    TimeM ℕ (List (Finset V × Finset V)) :=
  let b := 4 * K_strata + 1
  let d := 2 * b * K_strata
  let X₀ : Finset V := closedNbhdFinset G I₀
  let V₀ : Finset V := Finset.univ \ X₀
  charge (Fintype.card V * Fintype.card V + 1) <|
    seqM (rep.induceFinset V₀) fun rep₀ ↦
      seqM (findShortestLongHole rep₀ t) fun optH ↦
        match optH with
        | none =>
          seqM (findGyarfasSeparator rep₀ t) fun Q₀ ↦
            let Q : Finset V := Q₀.image Subtype.val
            let X : Finset V := X₀ ∪ closedNbhdFinset G Q
            ⟨[(X, I₀)], Fintype.card V * Fintype.card V + 1⟩
        | some H₀ =>
          if _hshort : H₀.length ≤ max (2 * t + 8) (6 * d) then
            let Hset : Finset V := (H₀.map Subtype.val).toFinset
            let X : Finset V := X₀ ∪ closedNbhdFinset G Hset
            ⟨[(X, I₀)], Fintype.card V * Fintype.card V + 1⟩
          else
            let hm : 0 < H₀.length := by omega
            let P₀ : Finset ↥(V₀ : Set V) := (H₀.take (t - 1)).toFinset
            let H₀set : Finset ↥(V₀ : Set V) := H₀.toFinset
            let X₁₀ : Finset ↥(V₀ : Set V) :=
              Finset.univ.filter fun v ↦ v ∉ H₀set ∧ ∃ u ∈ P₀, (G.induce (V₀ : Set V)).Adj u v
            let X₁ : Finset V := X₁₀.image Subtype.val
            charge (Fintype.card V * Fintype.card V + 1) <|
              seqM (timedReachable rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)) fun V₁₀ ↦
                let V₁ : Finset V := V₁₀.image Subtype.val
                if hsub : ∀ v ∈ H₀, v.1 ∈ V₁ then
                  let H₁ : List ↥(V₁ : Set V) :=
                    H₀.attach.map fun ⟨v, hv⟩ ↦ ⟨v.1, hsub v hv⟩
                  let hm₁ : 0 < H₁.length := by simp [H₁, hm]
                  let G₁ := G.induce (V₁ : Set V)
                  let H₁set : Finset ↥(V₁ : Set V) := H₁.toFinset
                  seqM (timedBFSLayers G₁ H₁set K_strata) fun layers ↦
                    timedFlatMap
                      (branchForHeight (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm₁ layers)
                      (List.range' 1 K_strata)
                else
                  ⟨[], 1⟩

/-- Step-counted branching family enumeration (`clm:set_X`, `main.tex:451-472`). -/
@[expose] def buildBranchingFamily [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (t K_heavy K_strata : ℕ) :
    TimeM ℕ (List (Finset V × Finset V)) :=
  charge 1 <|
    seqM (enumerateHeavyCover rep K_heavy) fun famI0 ↦
      timedFlatMap (branchForI0 rep t K_strata) famI0

/-- Return list of `buildBranchingFamily`. -/
theorem buildBranchingFamily_ret [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (t K_heavy K_strata : ℕ) :
    (buildBranchingFamily rep t K_heavy K_strata).ret =
      (enumerateHeavyCover rep K_heavy).ret.flatMap fun I₀ ↦
        (branchForI0 rep t K_strata I₀).ret := by
  simp only [buildBranchingFamily, charge_ret, seqM_ret, timedFlatMap_ret]

/-- Time cost of `buildBranchingFamily`. -/
theorem buildBranchingFamily_time [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (t K_heavy K_strata : ℕ) :
    (buildBranchingFamily rep t K_heavy K_strata).time =
      1 + ((enumerateHeavyCover rep K_heavy).time +
        (timedFlatMap (branchForI0 rep t K_strata)
          (enumerateHeavyCover rep K_heavy).ret).time) := by
  simp only [buildBranchingFamily, charge_time, seqM_time]

/-- Characterization of membership in `(branchForHeight ...).ret`. -/
theorem mem_branchForHeight_ret_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (K_strata b d : ℕ) (I₀ X₀ X₁ : Finset V) (V₁ : Finset V)
    (H₁ : List ↥(V₁ : Set V)) (hm : 0 < H₁.length) (layers : List (Finset ↥(V₁ : Set V)))
    (h' : ℕ) (p : Finset V × Finset V) :
    let G₁ := G.induce (V₁ : Set V)
    let H₁set : Finset ↥(V₁ : Set V) := H₁.toFinset
    let X₂ : Finset V := (layers.getD h' ∅).image Subtype.val
    let V₂ : Finset ↥(V₁ : Set V) := (Finset.range h').biUnion fun k ↦ layers.getD k ∅
    let cones := (timedCones G₁ H₁set layers h').ret
    let D : Fin H₁.length → Finset ↥(V₁ : Set V) := fun i ↦
      V₂.filter fun v ↦ H₁[i] ∈ cones v
    let a₁ := (timedFindMinHeavyArc hm D V₂.card).ret.1
    let L := (timedFindMinHeavyArc hm D V₂.card).ret.2
    let m := H₁.length
    p ∈ (branchForHeight (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm layers h').ret ↔
      ∃ j₃ < K_strata, ∃ j₄ < K_strata,
        let a := (a₁ + m - d + 2 * j₃ * b) % m
        let a' := (a₁ + L + 2 * j₄ * b) % m
        let X₃ : Finset V := (arcFiberUnion hm D a b).image Subtype.val
        let X₄ : Finset V := (arcFiberUnion hm D a' b).image Subtype.val
        p = if L ≤ d then
          let gap := cyclicFwd m a a'
          let Harc : Finset V :=
            (Finset.Ico b gap).image fun r ↦ (H₁[(a + r) % m]'(Nat.mod_lt _ hm)).1
          let X₅ : Finset V := closedNbhdFinset G Harc
          (X₀ ∪ X₁ ∪ X₂ ∪ X₃ ∪ X₄ ∪ X₅, I₀)
        else
          (X₀ ∪ X₁ ∪ X₂ ∪ X₃ ∪ X₄, I₀) := by
  simp only [branchForHeight, charge_ret, seqM_ret, List.mem_flatMap, List.mem_range,
    List.mem_map]
  constructor
  · rintro ⟨j₃, hj₃, j₄, hj₄, hEq⟩
    exact ⟨j₃, hj₃, j₄, hj₄, hEq.symm⟩
  · rintro ⟨j₃, hj₃, j₄, hj₄, hEq⟩
    exact ⟨j₃, hj₃, j₄, hj₄, hEq.symm⟩

/-- Return list and time cost of `branchForI0` when `findShortestLongHole` returns `none`. -/
theorem branchForI0_of_none [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) (t K_strata : ℕ) (I₀ : Finset V)
    (hopt :
      (findShortestLongHole (rep.induceFinset (Finset.univ \ closedNbhdFinset G I₀)).ret t).ret =
        none) :
    let X₀ := closedNbhdFinset G I₀
    let V₀ := Finset.univ \ X₀
    let rep₀ := (rep.induceFinset V₀).ret
    let Q := (findGyarfasSeparator rep₀ t).ret.image Subtype.val
    (branchForI0 rep t K_strata I₀).ret = [(X₀ ∪ closedNbhdFinset G Q, I₀)] ∧
    (branchForI0 rep t K_strata I₀).time =
      (Fintype.card V * Fintype.card V + 1) +
        ((rep.induceFinset V₀).time +
          ((findShortestLongHole rep₀ t).time +
            ((findGyarfasSeparator rep₀ t).time +
              (Fintype.card V * Fintype.card V + 1)))) := by
  simp only [branchForI0, charge_ret, charge_time, seqM_ret, seqM_time, hopt, and_self]

/-- Return list and time cost of `branchForI0` in the short-hole case. -/
theorem branchForI0_of_short [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) (t K_strata : ℕ) (I₀ : Finset V)
    {H₀ : List ↥((Finset.univ \ closedNbhdFinset G I₀ : Finset V) : Set V)}
    (hopt :
      (findShortestLongHole (rep.induceFinset (Finset.univ \ closedNbhdFinset G I₀)).ret t).ret =
        some H₀)
    (hshort : H₀.length ≤ max (2 * t + 8) (6 * (2 * (4 * K_strata + 1) * K_strata))) :
    let X₀ := closedNbhdFinset G I₀
    let V₀ := Finset.univ \ X₀
    let rep₀ := (rep.induceFinset V₀).ret
    let Hset : Finset V := (H₀.map Subtype.val).toFinset
    (branchForI0 rep t K_strata I₀).ret = [(X₀ ∪ closedNbhdFinset G Hset, I₀)] ∧
    (branchForI0 rep t K_strata I₀).time =
      (Fintype.card V * Fintype.card V + 1) +
        ((rep.induceFinset V₀).time +
          ((findShortestLongHole rep₀ t).time +
            (Fintype.card V * Fintype.card V + 1))) := by
  simp only [branchForI0, charge_ret, charge_time, seqM_ret, seqM_time, hopt, hshort, ↓reduceDIte,
    and_self]

/-- Return list and time cost of `branchForI0` in the long-hole case (when `H₀` lies in `V₁`). -/
theorem branchForI0_of_long [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) (t K_strata : ℕ) (I₀ : Finset V)
    {H₀ : List ↥((Finset.univ \ closedNbhdFinset G I₀ : Finset V) : Set V)}
    (hopt :
      (findShortestLongHole (rep.induceFinset (Finset.univ \ closedNbhdFinset G I₀)).ret t).ret =
        some H₀)
    (hlong : ¬ H₀.length ≤ max (2 * t + 8) (6 * (2 * (4 * K_strata + 1) * K_strata)))
    (hm : 0 < H₀.length)
    (hsub :
      let X₀ := closedNbhdFinset G I₀
      let V₀ := Finset.univ \ X₀
      let rep₀ := (rep.induceFinset V₀).ret
      let P₀ : Finset ↥(V₀ : Set V) := (H₀.take (t - 1)).toFinset
      let H₀set : Finset ↥(V₀ : Set V) := H₀.toFinset
      let X₁₀ : Finset ↥(V₀ : Set V) :=
        Finset.univ.filter fun v ↦ v ∉ H₀set ∧ ∃ u ∈ P₀, (G.induce (V₀ : Set V)).Adj u v
      ∀ v ∈ H₀, v.1 ∈
        ((timedReachable rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)).ret).image Subtype.val) :
    let b := 4 * K_strata + 1
    let d := 2 * b * K_strata
    let X₀ := closedNbhdFinset G I₀
    let V₀ := Finset.univ \ X₀
    let rep₀ := (rep.induceFinset V₀).ret
    let P₀ : Finset ↥(V₀ : Set V) := (H₀.take (t - 1)).toFinset
    let H₀set : Finset ↥(V₀ : Set V) := H₀.toFinset
    let X₁₀ : Finset ↥(V₀ : Set V) :=
      Finset.univ.filter fun v ↦ v ∉ H₀set ∧ ∃ u ∈ P₀, (G.induce (V₀ : Set V)).Adj u v
    let X₁ : Finset V := X₁₀.image Subtype.val
    let V₁₀ := (timedReachable rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)).ret
    let V₁ : Finset V := V₁₀.image Subtype.val
    let H₁ : List ↥(V₁ : Set V) := H₀.attach.map fun ⟨v, hv⟩ ↦ ⟨v.1, hsub v hv⟩
    let hm₁ : 0 < H₁.length := by simp [H₁, hm]
    let G₁ := G.induce (V₁ : Set V)
    let layers := (timedBFSLayers G₁ H₁.toFinset K_strata).ret
    (branchForI0 rep t K_strata I₀).ret =
      (timedFlatMap
        (branchForHeight (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm₁ layers)
        (List.range' 1 K_strata)).ret ∧
    (branchForI0 rep t K_strata I₀).time =
      (Fintype.card V * Fintype.card V + 1) +
        ((rep.induceFinset V₀).time +
          ((findShortestLongHole rep₀ t).time +
            ((Fintype.card V * Fintype.card V + 1) +
              ((timedReachable rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)).time +
                ((timedBFSLayers G₁ H₁.toFinset K_strata).time +
                  (timedFlatMap
                    (branchForHeight (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm₁ layers)
                    (List.range' 1 K_strata)).time))))) := by
  dsimp only at hsub
  simp only [branchForI0, charge_ret, charge_time, seqM_ret, seqM_time, hopt, hlong, ↓reduceDIte]
  split_ifs with hsub'
  · simp only [seqM_ret, seqM_time, and_self]
  · exact absurd hsub hsub'

/-! ### 3. Shared Component, Hole-Connectivity, and Long-Hole Setup Lemmas -/

/-- If `D` is connected and disjoint from `X`, and `U` is closed under edges outside `X`, then
either `D ⊆ U` or `Disjoint D U`. -/
theorem component_subset_or_disjoint {G : SimpleGraph V}
    {X U D : Finset V} (hD_conn : (G.induce (D : Set V)).Connected)
    (hD_sub : ∀ v ∈ D, v ∉ X)
    (hU_closed : ∀ u ∈ U, ∀ w : V, w ∉ X → G.Adj u w → w ∈ U) :
    D ⊆ U ∨ Disjoint D U := by
  by_cases hinter : ∃ x ∈ D, x ∈ U
  · left
    obtain ⟨x, hxD, hxU⟩ := hinter
    intro y hyD
    obtain ⟨p⟩ := hD_conn ⟨x, hxD⟩ ⟨y, hyD⟩
    have hlift : ∀ {a b : ↥(D : Set V)} (q : (G.induce (D : Set V)).Walk a b),
        a.1 ∈ U → b.1 ∈ U := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a₁ a₂ _ h12 _ ih =>
        intro ha₁
        exact ih (hU_closed a₁.1 ha₁ a₂.1 (hD_sub a₂.1 a₂.2) h12)
    exact hlift p hxU
  · right
    push Not at hinter
    exact Finset.disjoint_left.mpr hinter

/-- Every hole induces a connected subgraph. -/
theorem connected_of_isHoleList {G : SimpleGraph V} {t : ℕ} {H : List V}
    (hH : IsHoleList G t H) :
    (G.induce {v : V | v ∈ H}).Connected := by
  obtain ⟨hcyc, _⟩ := isHoleList_iff.mp hH
  obtain ⟨_, h3, hadj⟩ := isInducedCycleList_iff.mp hcyc
  have hm_pos : 0 < H.length := by omega
  rw [connected_iff]
  refine ⟨?_, ⟨⟨H[0]'hm_pos, List.getElem_mem hm_pos⟩⟩⟩
  have hstep : ∀ (k : ℕ) (hk : k < H.length),
      (G.induce {v : V | v ∈ H}).Reachable
        ⟨H[0]'hm_pos, List.getElem_mem hm_pos⟩ ⟨H[k]'hk, List.getElem_mem hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj_k : (G.induce {v : V | v ∈ H}).Adj
          ⟨H[k]'(by omega), List.getElem_mem (by omega)⟩
          ⟨H[k + 1]'hk, List.getElem_mem hk⟩ := by
        have h := hadj ⟨k, by omega⟩ ⟨k + 1, hk⟩
        simp only [Fin.getElem_fin] at h
        change G.Adj (H[k]'(by omega)) (H[k + 1]'hk)
        rw [h, cycleGraph_adj_iff_cyclicDist h3]
        change cyclicDist H.length k (k + 1) = 1
        have h1 : cyclicFwd H.length k (k + 1) = 1 :=
          cyclicFwd_add_right hm_pos k (r := 1) (by omega)
        have hne : k % H.length ≠ (k + 1) % H.length := by
          intro hm; rw [← cyclicFwd_eq_zero_iff hm_pos, h1] at hm; omega
        rw [cyclicDist_eq_min_sub hm_pos hne, h1]; omega
      exact (ih (by omega)).trans hadj_k.reachable
  intro x y
  obtain ⟨ix, hix, hx⟩ := List.getElem_of_mem x.2
  obtain ⟨iy, hiy, hy⟩ := List.getElem_of_mem y.2
  have hxeq : x = ⟨H[ix]'hix, List.getElem_mem hix⟩ := Subtype.ext hx.symm
  have hyeq : y = ⟨H[iy]'hiy, List.getElem_mem hiy⟩ := Subtype.ext hy.symm
  rw [hxeq, hyeq]
  exact (hstep ix hix).symm.trans (hstep iy hiy)

/-- Length and time bounds for `branchForHeight`. -/
theorem branchForHeight_bounds [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (K_strata b d : ℕ) (I₀ X₀ X₁ : Finset V) (V₁ : Finset V)
    (H₁ : List ↥(V₁ : Set V)) (hm : 0 < H₁.length) (hH₁_nd : H₁.Nodup)
    (layers : List (Finset ↥(V₁ : Set V))) {h' : ℕ} (hh' : 1 ≤ h') (hlen : h' ≤ layers.length)
    (hHconn : ((G.induce (V₁ : Set V)).induce (H₁.toFinset : Set ↥(V₁ : Set V))).Connected)
    (hlayers : ∀ (k : ℕ) (hk : k < h') (v : ↥(V₁ : Set V)),
      v ∈ layers[k]'(by omega) ↔
        v ∈ bfsLayer (G.induce (V₁ : Set V)) (H₁.toFinset : Set ↥(V₁ : Set V)) k)
    (hH'le : h' ≤ K_strata) :
    let res := branchForHeight (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm layers h'
    res.ret.length = K_strata * K_strata ∧
    res.time ≤ (K_strata * K_strata + K_strata + 5) * (Fintype.card V + 3) ^ 3 := by
  let G₁ := G.induce (V₁ : Set V)
  let H₁set : Finset ↥(V₁ : Set V) := H₁.toFinset
  have hcones := timedCones_spec (G := G₁) (Hset := H₁set) hHconn layers hh' hlen hlayers
  set V₂ : Finset ↥(V₁ : Set V) := (Finset.range h').biUnion fun k ↦
    if hk : k < layers.length then layers[k]'hk else ∅
  have hV₂_eq : ((Finset.range h').biUnion fun k ↦ layers.getD k ∅) = V₂ := by
    refine Finset.biUnion_congr rfl fun k hk ↦ ?_
    have hkl : k < layers.length := by rw [Finset.mem_range] at hk; omega
    simp [hkl]
  set cones := (timedCones G₁ H₁set layers h').ret
  let D : Fin H₁.length → Finset ↥(V₁ : Set V) := fun i ↦
    V₂.filter fun v ↦ H₁[i] ∈ cones v
  have hcov : ∀ v ∈ V₂, ∃ i : Fin H₁.length, v ∈ D i := by
    intro v hv
    have hV₂_iff : ∀ z : ↥(V₁ : Set V), z ∈ (V₂ : Set ↥(V₁ : Set V)) ↔
        ∃ j < h', z ∈ bfsLayer G₁ (H₁set : Set ↥(V₁ : Set V)) j := by
      intro z
      simp only [V₂, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, hz⟩
        have hjl : j < layers.length := by omega
        simp only [hjl, ↓reduceDIte] at hz
        exact ⟨j, hj, (hlayers j hj z).mp hz⟩
      · rintro ⟨j, hj, hz⟩
        have hjl : j < layers.length := by omega
        exact ⟨j, hj, by simp only [hjl, ↓reduceDIte]; exact (hlayers j hj z).mpr hz⟩
    have hconn₂ := connected_induce_prefix_layers hh' hHconn hV₂_iff
    obtain ⟨⟨a₀, ha₀⟩⟩ := hHconn.nonempty
    have hH₂ne : ({x : ↥(V₂ : Set ↥(V₁ : Set V)) | x.1 ∈ H₁set} : Set _).Nonempty :=
      ⟨⟨a₀, (hV₂_iff a₀).mpr ⟨0, hh', by rw [bfsLayer_zero]; exact ha₀⟩⟩, ha₀⟩
    obtain ⟨u, hu⟩ := cone_nonempty_of_connected hconn₂ hH₂ne ⟨v, hv⟩
    have huH : u.1 ∈ H₁ := List.mem_toFinset.mp (mem_cone_iff.mp hu).1
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem huH
    refine ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨hv, ?_⟩⟩
    have hspec := (hcones.2 ⟨v, hv⟩ u).mpr hu
    simpa [heq] using hspec
  have harc := timedFindMinHeavyArc_spec hm D V₂ hcov
  have hcardV₁ : Fintype.card ↥(V₁ : Set V) ≤ Fintype.card V := Fintype.card_subtype_le _
  have hV₂_card : V₂.card ≤ Fintype.card V := (Finset.card_le_univ V₂).trans hcardV₁
  have hm_le : H₁.length ≤ Fintype.card V := by
    have h1 : H₁.length = H₁.toFinset.card := (List.toFinset_card_of_nodup hH₁_nd).symm
    rw [h1]; exact (Finset.card_le_univ _).trans hcardV₁
  have hlen_pairs :
      ((List.range K_strata).flatMap fun j₃ ↦
        (List.range K_strata).map fun j₄ ↦
          let a := ((timedFindMinHeavyArc hm D V₂.card).ret.1 + H₁.length - d + 2 * j₃ * b) %
            H₁.length
          let a' := ((timedFindMinHeavyArc hm D V₂.card).ret.1 +
            (timedFindMinHeavyArc hm D V₂.card).ret.2 + 2 * j₄ * b) % H₁.length
          let X₃ := (arcFiberUnion hm D a b).image Subtype.val
          let X₄ := (arcFiberUnion hm D a' b).image Subtype.val
          if (timedFindMinHeavyArc hm D V₂.card).ret.2 ≤ d then
            let gap := cyclicFwd H₁.length a a'
            let Harc := (Finset.Ico b gap).image fun r ↦
              (H₁[(a + r) % H₁.length]'(Nat.mod_lt _ hm)).1
            (X₀ ∪ X₁ ∪ (layers.getD h' ∅).image Subtype.val ∪ X₃ ∪ X₄ ∪
              closedNbhdFinset G Harc, I₀)
          else
            (X₀ ∪ X₁ ∪ (layers.getD h' ∅).image Subtype.val ∪ X₃ ∪ X₄, I₀)).length =
        K_strata * K_strata := by
    simp [List.length_flatMap]
  refine ⟨?_, ?_⟩
  · simpa only [branchForHeight, charge_ret, seqM_ret, hV₂_eq] using hlen_pairs
  · have ht1 : (timedCones G₁ H₁set layers h').time ≤
        K_strata * (Fintype.card V * Fintype.card V + 2) + Fintype.card V + 2 := by
      have hsq : Fintype.card ↥(V₁ : Set V) * Fintype.card ↥(V₁ : Set V) ≤
          Fintype.card V * Fintype.card V := Nat.mul_le_mul hcardV₁ hcardV₁
      have hmul : h' * (Fintype.card ↥(V₁ : Set V) * Fintype.card ↥(V₁ : Set V) + 2) ≤
          K_strata * (Fintype.card V * Fintype.card V + 2) :=
        Nat.mul_le_mul hH'le (by omega)
      have := hcones.1
      omega
    have ht2 : (timedFindMinHeavyArc hm D V₂.card).time ≤
        (Fintype.card V + 1) * (Fintype.card V + 1) * (2 * Fintype.card V + 3) + 1 := by
      have h1 : (H₁.length + 1) * (H₁.length + 1) ≤ (Fintype.card V + 1) * (Fintype.card V + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 := Nat.mul_le_mul h1 (show H₁.length + V₂.card + 3 ≤ 2 * Fintype.card V + 3 by omega)
      have := harc.1
      omega
    have hcube : (Fintype.card V + 3) ^ 3 =
        (Fintype.card V + 3) * ((Fintype.card V + 3) * (Fintype.card V + 3)) := by ring
    simp only [branchForHeight, charge_time, seqM_time]
    rw [hV₂_eq]
    change 1 + ((timedCones G₁ H₁set layers h').time +
      ((timedFindMinHeavyArc hm D V₂.card).time +
        (K_strata * K_strata * (Fintype.card V * Fintype.card V + 1) + 1))) ≤ _
    nlinarith

/-- Shared setup for the long-hole component `V₁` and its lifted shortest long hole `H₁`:
proves `H₀ ⊆ V₁`, `H₁` is a shortest long hole in `G₁ = G[V₁]`, `G₁` and `G₁[H₁]` are connected,
and every vertex of `G₁ \ H₁` attaches to `H₁` inside a 3-vertex cyclic arc (Claim 2). -/
theorem longHole_component_setup [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {V₀ : Finset V} (rep₀ : AdjListRep (G.induce (V₀ : Set V)))
    {t : ℕ} (ht : 4 ≤ t) {H₀ : List ↥(V₀ : Set V)}
    (hH₀_short : IsShortestLongHole (G.induce (V₀ : Set V)) t H₀)
    (hH₀_len : 2 * t + 8 < H₀.length) :
    let G₀ := G.induce (V₀ : Set V)
    let hm : 0 < H₀.length := by omega
    let P₀ : Finset ↥(V₀ : Set V) := (H₀.take (t - 1)).toFinset
    let H₀set : Finset ↥(V₀ : Set V) := H₀.toFinset
    let X₁₀ : Finset ↥(V₀ : Set V) :=
      Finset.univ.filter fun v ↦ v ∉ H₀set ∧ ∃ u ∈ P₀, G₀.Adj u v
    let V₁₀ := (timedReachable rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)).ret
    let V₁ : Finset V := V₁₀.image Subtype.val
    ∃ hsub : ∀ v ∈ H₀, v.1 ∈ V₁,
      let H₁ : List ↥(V₁ : Set V) := H₀.attach.map fun ⟨v, hv⟩ ↦ ⟨v.1, hsub v hv⟩
      let G₁ := G.induce (V₁ : Set V)
      (∀ v ∈ V₁, v ∈ V₀) ∧
      H₁.Nodup ∧
      IsShortestLongHole G₁ t H₁ ∧
      (G₁.induce (H₁.toFinset : Set ↥(V₁ : Set V))).Connected ∧
      G₁.Connected ∧
      (∀ v : ↥(V₁ : Set V), v ∉ H₁ →
        ∃ a < H₁.length, ∀ i : Fin H₁.length, G₁.Adj v H₁[i] →
          cyclicFwd H₁.length a i.val < 3) := by
  intro G₀ hm P₀ H₀set X₁₀ V₁₀ V₁
  have hreach := timedReachable_spec rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)
  have hH₀_hole : IsHoleList G₀ t H₀ := (isShortestLongHole_iff.mp hH₀_short).1
  have hH₀_nd : H₀.Nodup := (isInducedCycleList_iff.mp (isHoleList_iff.mp hH₀_hole).1).1
  have hH₀_conn : (G₀.induce {v | v ∈ H₀}).Connected := connected_of_isHoleList hH₀_hole
  have hH₀_nX₁₀ : ∀ v ∈ H₀, v ∉ X₁₀ := fun v hv hX ↦
    (Finset.mem_filter.mp hX).2.1 (List.mem_toFinset.mpr hv)
  have hH₀_sub_V₁₀ : ∀ v ∈ H₀, v ∈ V₁₀ := by
    intro v hv
    rw [hreach.2 v]
    refine ⟨decide_eq_true (hH₀_nX₁₀ _ (List.getElem_mem hm)),
      decide_eq_true (hH₀_nX₁₀ v hv), ?_⟩
    obtain ⟨q⟩ := hH₀_conn ⟨H₀[0]'hm, List.getElem_mem hm⟩ ⟨v, hv⟩
    let ι : G₀.induce {z | z ∈ H₀} →g G₀.induce {z | decide (z ∉ X₁₀) = true} :=
      ⟨fun z ↦ ⟨z.1, decide_eq_true (hH₀_nX₁₀ z.1 z.2)⟩, fun h ↦ h⟩
    exact ⟨q.map ι⟩
  have hsub : ∀ v ∈ H₀, v.1 ∈ V₁ := fun v hv ↦ Finset.mem_image.mpr ⟨v, hH₀_sub_V₁₀ v hv, rfl⟩
  have hmap : (H₀.attach.map fun ⟨v, hv⟩ ↦ (⟨v.1, hsub v hv⟩ : ↥(V₁ : Set V))).map Subtype.val =
      H₀.map Subtype.val := List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
  have hV₁_sub_V₀ : ∀ v ∈ V₁, v ∈ V₀ := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  refine ⟨hsub, hV₁_sub_V₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.Nodup.of_map Subtype.val (hmap ▸ hH₀_nd.map Subtype.val_injective)
  · rw [isShortestLongHole_iff]
    refine ⟨isHoleList_map_val_iff.mp (hmap ▸ isHoleList_map_val_iff.mpr hH₀_hole), fun L hL ↦ ?_⟩
    let L₀ : List ↥(V₀ : Set V) := L.map fun z ↦ ⟨z.1, hV₁_sub_V₀ z.1 z.2⟩
    have hL₀_map : L₀.map Subtype.val = L.map Subtype.val := by simp [L₀]
    have hle := (isShortestLongHole_iff.mp hH₀_short).2 L₀
      (isHoleList_map_val_iff.mp (hL₀_map ▸ isHoleList_map_val_iff.mpr hL))
    simpa [L₀] using hle
  · let H₁ : List ↥(V₁ : Set V) := H₀.attach.map fun ⟨v, hv⟩ ↦ ⟨v.1, hsub v hv⟩
    have hhole : IsHoleList (G.induce (V₁ : Set V)) t H₁ :=
      isHoleList_map_val_iff.mp (hmap ▸ isHoleList_map_val_iff.mpr hH₀_hole)
    have hset : (H₁.toFinset : Set ↥(V₁ : Set V)) = {z | z ∈ H₁} := by
      ext z; simp only [Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq]
    rw [hset]
    exact connected_of_isHoleList hhole
  · have hV₁₀_conn : (G₀.induce (V₁₀ : Set ↥(V₀ : Set V))).Connected := by
      rw [connected_iff]
      refine ⟨fun a b ↦ ?_, ⟨⟨H₀[0]'hm, hH₀_sub_V₁₀ _ (List.getElem_mem hm)⟩⟩⟩
      obtain ⟨h0, _, hra⟩ := (hreach.2 a.1).mp a.2
      obtain ⟨_, _, hrb⟩ := (hreach.2 b.1).mp b.2
      obtain ⟨q⟩ := hra.symm.trans hrb
      have hsupp : ∀ w ∈ q.support, w.1 ∈ V₁₀ := fun w hw ↦
        (hreach.2 w.1).mpr ⟨h0, w.2, hra.trans ⟨q.takeUntil w hw⟩⟩
      let ι : G₀.induce {z | decide (z ∉ X₁₀) = true} →g G₀ := ⟨Subtype.val, fun h ↦ h⟩
      exact ⟨(q.map ι).induce (V₁₀ : Set ↥(V₀ : Set V)) (fun w hw ↦ by
        rcases List.mem_map.mp (Walk.support_map ι q ▸ hw) with ⟨z, hz, rfl⟩
        exact hsupp z hz)⟩
    let e : G₀.induce (V₁₀ : Set ↥(V₀ : Set V)) ≃g G.induce (V₁ : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, hV₁_sub_V₀ y.1 y.2⟩, by
          rcases Finset.mem_image.mp y.2 with ⟨u, hu, huq⟩
          exact (show u = ⟨y.1, hV₁_sub_V₀ y.1 y.2⟩ from Subtype.ext huq) ▸ hu⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact hV₁₀_conn.map e.toHom e.surjective
  · intro v hv
    have hV₁_sub_V₀ : ∀ z ∈ V₁, z ∈ V₀ := fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩; exact u.2
    let v₀ : ↥(V₀ : Set V) := ⟨v.1, hV₁_sub_V₀ v.1 v.2⟩
    have hv₀_notH : v₀ ∉ H₀ := fun hmem ↦ hv (by
      have : v = ⟨v₀.1, hsub v₀ hmem⟩ := rfl
      exact this ▸ List.mem_map.mpr ⟨⟨v₀, hmem⟩, List.mem_attach _ _, rfl⟩)
    have hv₀_nX₁₀ : v₀ ∉ X₁₀ := by
      rcases Finset.mem_image.mp v.2 with ⟨u, hu, huq⟩
      have hu_eq : u = v₀ := Subtype.ext huq
      have hdec := ((hreach.2 u).mp hu).2.1
      rw [hu_eq, decide_eq_true_eq] at hdec; exact hdec
    rcases claim_attach_to_hole ht hH₀_short hv₀_notH with ⟨c, hc, harc'⟩ | hall
    · refine ⟨c, by simpa using hc, fun i hi ↦ ?_⟩
      have hi' : i.val < H₀.length := by simpa using i.isLt
      have hidx_eq : ((H₀.attach.map (fun x : {z // z ∈ H₀} ↦
          (⟨x.1.1, hsub x.1 x.2⟩ : ↥(V₁ : Set V))))[i]).1 = (H₀[i.val]'hi').1 := by simp
      have hadj₀ : G₀.Adj v₀ (H₀[i.val]'hi') := by
        change G.Adj v.1 (H₀[i.val]'hi').1
        rw [← hidx_eq]; exact hi
      simpa using harc' ⟨i.val, hi'⟩ hadj₀
    · exfalso
      obtain ⟨r, hr, _, hadj⟩ := hall 0
      have hmemP : H₀[(0 + r) % H₀.length]'(Nat.mod_lt _ hm) ∈ P₀ := by
        rw [List.mem_toFinset]
        have hget : (H₀.take (t - 1))[r]'(by simp; omega) =
            H₀[(0 + r) % H₀.length]'(Nat.mod_lt _ hm) := by
          rw [List.getElem_take]; simp [Nat.mod_eq_of_lt (show r < H₀.length by omega)]
        rw [← hget]; exact List.getElem_mem _
      exact hv₀_nX₁₀ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hmH ↦ hv₀_notH (List.mem_toFinset.mp hmH), _, hmemP, hadj.symm⟩)

/-- Shared cone-fiber and induced-hole setup on `G₂ = G₁[V₂]` for a given height `h'` (`1 ≤ h'`). -/
theorem longHole_prefix_setup [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {V₁ : Finset V} {t : ℕ} {H₁ : List ↥(V₁ : Set V)}
    (hH₁_short : IsShortestLongHole (G.induce (V₁ : Set V)) t H₁)
    (hH₁_conn : ((G.induce (V₁ : Set V)).induce (H₁.toFinset : Set ↥(V₁ : Set V))).Connected)
    (hattach₁ : ∀ v : ↥(V₁ : Set V), v ∉ H₁ →
      ∃ a < H₁.length, ∀ i : Fin H₁.length, (G.induce (V₁ : Set V)).Adj v H₁[i] →
        cyclicFwd H₁.length a i.val < 3)
    (layers : List (Finset ↥(V₁ : Set V))) {h' : ℕ} (hh' : 1 ≤ h') (hlen : h' ≤ layers.length)
    (hlayers : ∀ (k : ℕ) (hk : k < h') (v : ↥(V₁ : Set V)),
      v ∈ layers[k]'(by omega) ↔
        v ∈ bfsLayer (G.induce (V₁ : Set V)) (H₁.toFinset : Set ↥(V₁ : Set V)) k) :
    let G₁ := G.induce (V₁ : Set V)
    let V₂ : Finset ↥(V₁ : Set V) := (Finset.range h').biUnion fun k ↦
      if hk : k < layers.length then layers[k]'hk else ∅
    let G₂ := G₁.induce (V₂ : Set ↥(V₁ : Set V))
    ∃ hH₁V₂ : ∀ z ∈ H₁, z ∈ V₂,
      let H₂ : List ↥(V₂ : Set ↥(V₁ : Set V)) := H₁.attach.map fun ⟨z, hz⟩ ↦ ⟨z, hH₁V₂ z hz⟩
      ((Finset.range h').biUnion fun k ↦ layers.getD k ∅) = V₂ ∧
      (∀ z : ↥(V₁ : Set V), z ∈ (V₂ : Set ↥(V₁ : Set V)) ↔
        ∃ j < h', z ∈ bfsLayer G₁ (H₁.toFinset : Set ↥(V₁ : Set V)) j) ∧
      H₂.length = H₁.length ∧
      IsShortestLongHole G₂ t H₂ ∧
      (∀ v : ↥(V₂ : Set ↥(V₁ : Set V)), v ∉ H₂ →
        ∃ c < H₂.length, ∀ i : Fin H₂.length, G₂.Adj v H₂[i] →
          cyclicFwd H₂.length c i.val < 3) ∧
      ({u : ↥(V₂ : Set ↥(V₁ : Set V)) | u ∈ H₂} : Set _) =
        {x : ↥(V₂ : Set ↥(V₁ : Set V)) | x.1 ∈ H₁.toFinset} ∧
      (∀ v : ↥(V₂ : Set ↥(V₁ : Set V)), ∃ r ≤ h' - 1, v ∈ bfsLayer G₂ {u | u ∈ H₂} r) ∧
      (∀ v ∈ V₂, ∃ i : Fin H₁.length,
        H₁[i] ∈ (timedCones G₁ H₁.toFinset layers h').ret v) := by
  intro G₁ V₂ G₂
  have hV₂_eq : ((Finset.range h').biUnion fun k ↦ layers.getD k ∅) = V₂ := by
    refine Finset.biUnion_congr rfl fun k hk ↦ ?_
    have hkl : k < layers.length := by rw [Finset.mem_range] at hk; omega
    simp [hkl]
  have hV₂_iff : ∀ z : ↥(V₁ : Set V), z ∈ (V₂ : Set ↥(V₁ : Set V)) ↔
      ∃ j < h', z ∈ bfsLayer G₁ (H₁.toFinset : Set ↥(V₁ : Set V)) j := by
    intro z
    simp only [V₂, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hz⟩
      have hjl : j < layers.length := by omega
      simp only [hjl, ↓reduceDIte] at hz
      exact ⟨j, hj, (hlayers j hj z).mp hz⟩
    · rintro ⟨j, hj, hz⟩
      have hjl : j < layers.length := by omega
      exact ⟨j, hj, by simp only [hjl, ↓reduceDIte]; exact (hlayers j hj z).mpr hz⟩
  have hH₁V₂ : ∀ z ∈ H₁, z ∈ V₂ := fun z hz ↦
    (hV₂_iff z).mpr ⟨0, hh', by rw [bfsLayer_zero]; exact List.mem_toFinset.mpr hz⟩
  let H₂ : List ↥(V₂ : Set ↥(V₁ : Set V)) := H₁.attach.map fun ⟨z, hz⟩ ↦ ⟨z, hH₁V₂ z hz⟩
  have hH₂_len : H₂.length = H₁.length := by simp [H₂]
  have hH₂_map : H₂.map Subtype.val = H₁ := List.ext_getElem (by simp [H₂]) fun i h1 h2 ↦ by
    simp [H₂]
  have hH₂_set : ({u : ↥(V₂ : Set ↥(V₁ : Set V)) | u ∈ H₂} : Set _) =
      {x : ↥(V₂ : Set ↥(V₁ : Set V)) | x.1 ∈ H₁.toFinset} := by
    ext z
    simp only [Set.mem_ofPred_eq, H₂, List.mem_map, List.mem_attach, true_and, List.mem_toFinset]
    exact ⟨fun ⟨⟨u, hu⟩, heq⟩ ↦ (congrArg (fun x : ↥(V₂ : Set ↥(V₁ : Set V)) ↦ x.1) heq) ▸ hu,
      fun hz ↦ ⟨⟨z.1, hz⟩, rfl⟩⟩
  have hcones := timedCones_spec (G := G₁) (Hset := H₁.toFinset) hH₁_conn layers hh' hlen hlayers
  refine ⟨hH₁V₂, hV₂_eq, hV₂_iff, hH₂_len, ?_, ?_, hH₂_set, ?_, ?_⟩
  · exact isShortestLongHole_of_sub_induce (S := (V₂ : Set ↥(V₁ : Set V))) (H := H₂)
      (hH₂_map.symm ▸ hH₁_short)
  · intro v hv
    have hv_notH₁ : v.1 ∉ H₁ := fun hmH ↦ hv (by
      have : v = ⟨v.1, hH₁V₂ v.1 hmH⟩ := rfl
      exact this ▸ List.mem_map.mpr ⟨⟨v.1, hmH⟩, List.mem_attach _ _, rfl⟩)
    obtain ⟨c, hc, hcat⟩ := hattach₁ v.1 hv_notH₁
    refine ⟨c, by rw [hH₂_len]; exact hc, fun i hi ↦ ?_⟩
    have hi' : i.val < H₁.length := by rw [← hH₂_len]; exact i.isLt
    have hget : H₂[i].1 = H₁[i.val]'hi' := by simp [H₂]
    have hadj₁ : G₁.Adj v.1 (H₁[i.val]'hi') := by
      change G₁.Adj v.1 H₂[i].1 at hi; rwa [hget] at hi
    simpa [hH₂_len] using hcat ⟨i.val, hi'⟩ hadj₁
  · intro v
    obtain ⟨j, hj, hvj⟩ := (hV₂_iff v.1).mp v.2
    refine ⟨j, by omega, ?_⟩
    rw [hH₂_set]
    exact (bfsLayer_induce_prefix_iff hh' hH₁_conn hV₂_iff hj v).mpr hvj
  · intro v hv
    have hconn₂ := connected_induce_prefix_layers hh' hH₁_conn hV₂_iff
    obtain ⟨⟨a₀, ha₀⟩⟩ := hH₁_conn.nonempty
    have hH₂ne : ({x : ↥(V₂ : Set ↥(V₁ : Set V)) | x.1 ∈ H₁.toFinset} : Set _).Nonempty :=
      ⟨⟨a₀, (hV₂_iff a₀).mpr ⟨0, hh', by rw [bfsLayer_zero]; exact ha₀⟩⟩, ha₀⟩
    obtain ⟨u, hu⟩ := cone_nonempty_of_connected hconn₂ hH₂ne ⟨v, hv⟩
    have huH : u.1 ∈ H₁ := List.mem_toFinset.mp (mem_cone_iff.mp hu).1
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem huH
    refine ⟨⟨idx, hidx⟩, ?_⟩
    simpa [heq] using (hcones.2 ⟨v, hv⟩ u).mpr hu

end BranchingSetup

end Papers.arxiv_2602_18317

end
