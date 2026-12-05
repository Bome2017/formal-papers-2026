module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.StructuralDichotomy
public import Papers.arxiv_2610_13556.VertexCoverFPT
public import Papers.arxiv_2610_13556.CocoverFPT
public import Papers.arxiv_2610_13556.CocoverWeakFPT

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main FPT Recognition and Exact Computation Theorem for Chromatic Villainy

Formalizes Section 5.5 (**Theorem 5.1**, , , and
**Corollary 5.2**, ) of Jiang, Jiang, Li, Wang, and Zhang
(`arXiv:2610.13556`).

Combining the structural dichotomy (`structural_dichotomy_of_weakVillainy_le`), the small
vertex-cover Presburger quantifier-elimination algorithm (`computeVillainyCover`,
`computeWeakVillainyCover`), and the small complement-cover type-compression algorithms
(`computeVillainyCocover`, `computeWeakVillainyCocover`), we construct:
1. `recognizeVillainyBounded`: for any threshold `t : ℕ`, computes
   `min (villainy G) (t + 1)` and `min (weakVillainy G) (t + 1)` in time
   `recognitionBoundedFptBound t * (Fintype.card V + 1) ^ 4` (with constant exponent `4`
   independent of `t`).
2. `computeVillainyExact`: by testing thresholds `0, 1, 2, 4, ...` and stopping at the first
   non-rejecting structural branch, computes `(villainy G, weakVillainy G)` exactly without
   either parameter being supplied, in time
   `exactVillainyFptBound (weakVillainy G) * (Fintype.card V + 1) ^ 4`.
3. Polynomial-time fixed-threshold deciders (`decideVillainyEq`, `decideWeakVillainyEq`,
   `decideVillainyLe`, `decideWeakVillainyLe`) running in `O(n ^ 4)` steps for every fixed `t`,
   yielding **Corollary 5.2**.

## Main declarations

- `Papers.arxiv_2610_13556.recognizeVillainyBranch`,
  `Papers.arxiv_2610_13556.recognizeVillainyBounded`: threshold-`t` recognition branch and
  truncated pair `(min (villainy G) (t + 1), min (weakVillainy G) (t + 1))`.
- `Papers.arxiv_2610_13556.recognizeVillainyBounded_eq`,
  `Papers.arxiv_2610_13556.recognitionBoundedFptBound`,
  `Papers.arxiv_2610_13556.recognitionBoundedSteps_le`: bounded-threshold part of
  **Theorem 5.1**.
- `Papers.arxiv_2610_13556.computeVillainyExact`,
  `Papers.arxiv_2610_13556.computeVillainyExact_eq`,
  `Papers.arxiv_2610_13556.exactVillainyFptBound`,
  `Papers.arxiv_2610_13556.exactVillainySteps_le`: exact computation part of **Theorem 5.1**.
- `Papers.arxiv_2610_13556.decideVillainyEq`,
  `Papers.arxiv_2610_13556.decideWeakVillainyEq`,
  `Papers.arxiv_2610_13556.fixed_threshold_polytime_complexity`: **Corollary 5.2**.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  - **Theorem 5.1** (, , lines 1303–1321 and
    proof at lines 1763–1804): `recognizeVillainyBounded`, `recognizeVillainyBounded_eq`,
    `recognitionBoundedSteps_le`, `computeVillainyExact`, `computeVillainyExact_eq`,
    `exactVillainySteps_le`.
  - **Corollary 5.2** (, lines 1318–1320 and 1806–1810):
    `decideVillainyEq`, `decideWeakVillainyEq`, `decideVillainyLe`, `decideWeakVillainyLe`,
    `fixed_threshold_polytime_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset PresburgerFormula

section BoundedRecognition

/-- Canonical linear order on a `Fintype V` induced by `Fintype.equivFin V`. -/
@[instance_reducible]
noncomputable def canonicalLinearOrder {V : Type*} [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

/-- Maximum matching witness of `G`, attaining `G.maxMatchingSize`. -/
noncomputable def maxMatchingWitness {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Sym2 V) :=
  Classical.choose G.exists_isMatchingSet_card_eq_maxMatchingSize

lemma maxMatchingWitness_spec {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsMatchingSet (maxMatchingWitness G : Set (Sym2 V)) ∧
      #(maxMatchingWitness G) = G.maxMatchingSize :=
  Classical.choose_spec G.exists_isMatchingSet_card_eq_maxMatchingSize

private lemma isClique_compl_of_isVertexCover_compl {V : Type*}
    {G : SimpleGraph V} {U : Finset V} (hU : Gᶜ.IsVertexCover (U : Set V)) :
    G.IsClique (Uᶜ : Set V) := by
  intro u hu v hv hne
  by_contra hnot
  rcases hU ((G.compl_adj u v).mpr ⟨hne, hnot⟩) with h1 | h2
  · exact hu h1
  · exact hv h2

/-- Structural threshold-`t` recognition branch: returns `none` when the structural dichotomy
certifies `weakVillainy G > t`, and returns `some (b, bw)` with exact values `(b, bw) =
(villainy G, weakVillainy G)` whenever either `G` has a small matching (`ν(G) ≤ t`) or `Gᶜ` has a
small matching (`ν(Gᶜ) ≤ 2t`) and `χ(G) ≥ n - 2t`. -/
noncomputable def recognizeVillainyBranch {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Option (ℕ × ℕ) :=
  let n := Fintype.card V
  if n = 0 then some (0, 0)
  else
    let M := maxMatchingWitness G
    if #M ≤ t then
      let U := SimpleGraph.edgeMatchingVerts M
      some (computeVillainyCover G U, computeWeakVillainyCover G U)
    else
      let Mbar := maxMatchingWitness Gᶜ
      if 2 * t < #Mbar then none
      else
        let U := SimpleGraph.edgeMatchingVerts Mbar
        let ordV := canonicalLinearOrder (V := V)
        let k := @computeChromaticNumberCocover V _ ordV G _ U
        if k < n - 2 * t then none
        else
          some (@computeVillainyCocover V _ ordV G _ U,
                @computeWeakVillainyCocover V _ ordV G _ U)

/-- Threshold-`t` recognition output `(min (villainy G) (t + 1), min (weakVillainy G) (t + 1))`. -/
noncomputable def recognizeVillainyBounded {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : ℕ × ℕ :=
  match recognizeVillainyBranch G t with
  | none => (t + 1, t + 1)
  | some p => (min p.1 (t + 1), min p.2 (t + 1))

/-- Exactness of `recognizeVillainyBranch`: whenever an exact-computation branch is reached
(`some p`), `p = (villainy G, weakVillainy G)`; whenever rejection occurs (`none`),
`t < weakVillainy G` (and hence `t < villainy G`). -/
theorem recognizeVillainyBranch_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    match recognizeVillainyBranch G t with
    | none => t < weakVillainy G ∧ t < villainy G
    | some p => p = (villainy G, weakVillainy G) := by
  dsimp only [recognizeVillainyBranch]
  split_ifs with hn0 hM hMbar hk
  · have hv0 : villainy G = 0 := Nat.eq_zero_of_le_zero (hn0 ▸ villainy_le_card G)
    have hw0 : weakVillainy G = 0 := Nat.eq_zero_of_le_zero (hn0 ▸ weakVillainy_le_card G)
    simp [hv0, hw0]
  · obtain ⟨hM_match, hM_card⟩ := maxMatchingWitness_spec G
    have hU_vc : G.IsVertexCover (SimpleGraph.edgeMatchingVerts (maxMatchingWitness G) : Set V) :=
      isVertexCover_edgeMatchingVerts_of_card_eq_maxMatchingSize hM_match hM_card
    obtain ⟨hb, hbw⟩ := computeVillainyCover_eq (G := G) hU_vc
    exact Prod.ext hb hbw
  · have hnuG : t < G.maxMatchingSize := by
      rw [← (maxMatchingWitness_spec G).2]; exact Nat.not_le.mp hM
    have hnuGc : 2 * t < Gᶜ.maxMatchingSize := by
      rw [← (maxMatchingWitness_spec Gᶜ).2]; exact hMbar
    have hw_gt : t < weakVillainy G := by
      by_contra hle
      rcases structural_dichotomy_of_weakVillainy_le G (Nat.not_lt.mp hle) with
        ⟨h1, _⟩ | ⟨_, h2, _⟩
      · omega
      · omega
    exact ⟨hw_gt, lt_of_lt_of_le hw_gt (weakVillainy_le_villainy G)⟩
  · obtain ⟨hMb_match, hMb_card⟩ := maxMatchingWitness_spec Gᶜ
    have hU_vc : Gᶜ.IsVertexCover
        (SimpleGraph.edgeMatchingVerts (maxMatchingWitness Gᶜ) : Set V) :=
      isVertexCover_edgeMatchingVerts_of_card_eq_maxMatchingSize hMb_match hMb_card
    have hU_clq : G.IsClique
        ((SimpleGraph.edgeMatchingVerts (maxMatchingWitness Gᶜ))ᶜ : Set V) :=
      isClique_compl_of_isVertexCover_compl hU_vc
    let ordV := canonicalLinearOrder (V := V)
    have hk_eq : @computeChromaticNumberCocover V _ ordV G _
        (SimpleGraph.edgeMatchingVerts (maxMatchingWitness Gᶜ)) = G.chromaticNumber.toNat :=
      @computeChromaticNumberCocover_eq V _ ordV G _ _ hU_clq
    rw [hk_eq] at hk
    have hnuG : t < G.maxMatchingSize := by
      rw [← (maxMatchingWitness_spec G).2]; exact Nat.not_le.mp hM
    have hw_gt : t < weakVillainy G := by
      by_contra hle
      rcases structural_dichotomy_of_weakVillainy_le G (Nat.not_lt.mp hle) with
        ⟨h1, _⟩ | ⟨hchr, _, _⟩
      · omega
      · omega
    exact ⟨hw_gt, lt_of_lt_of_le hw_gt (weakVillainy_le_villainy G)⟩
  · obtain ⟨hMb_match, hMb_card⟩ := maxMatchingWitness_spec Gᶜ
    have hU_vc : Gᶜ.IsVertexCover
        (SimpleGraph.edgeMatchingVerts (maxMatchingWitness Gᶜ) : Set V) :=
      isVertexCover_edgeMatchingVerts_of_card_eq_maxMatchingSize hMb_match hMb_card
    have hU_clq : G.IsClique
        ((SimpleGraph.edgeMatchingVerts (maxMatchingWitness Gᶜ))ᶜ : Set V) :=
      isClique_compl_of_isVertexCover_compl hU_vc
    let ordV := canonicalLinearOrder (V := V)
    have hb := @computeVillainyCocover_eq V _ ordV G _ _ hU_clq
    have hbw := @computeWeakVillainyCocover_eq V _ ordV G _ _ hU_clq
    exact Prod.ext hb hbw

/-- **Theorem 5.1 (, bounded-threshold correctness)**: for every `t : ℕ`,
`recognizeVillainyBounded G t = (min (villainy G) (t + 1), min (weakVillainy G) (t + 1))`. -/
theorem recognizeVillainyBounded_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    recognizeVillainyBounded G t = (min (villainy G) (t + 1), min (weakVillainy G) (t + 1)) := by
  have hspec := recognizeVillainyBranch_spec G t
  dsimp only [recognizeVillainyBounded]
  cases hbr : recognizeVillainyBranch G t with
  | none =>
    rw [hbr] at hspec
    rcases hspec with ⟨hw, hv⟩
    exact Prod.ext (min_eq_right (Nat.succ_le_of_lt hv)).symm
      (min_eq_right (Nat.succ_le_of_lt hw)).symm
  | some p =>
    rw [hbr] at hspec
    subst hspec
    rfl

/-- Explicit step count of `recognizeVillainyBranch G t` (and `recognizeVillainyBounded G t`). -/
noncomputable def recognitionBoundedSteps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : ℕ :=
  let n := Fintype.card V
  if n = 0 then 1
  else
    let M := maxMatchingWitness G
    if #M ≤ t then
      let U := SimpleGraph.edgeMatchingVerts M
      let k := computeChromaticNumberCover G U
      let qfT := cooperQE (coverParamFormula (#U) k (coverAdjMatrix G U) true)
      let qfF := cooperQE (coverParamFormula (#U) k (coverAdjMatrix G U) false)
      (n + 1) ^ 3 +
        (chromaticNumberCoverSteps (#U) n +
          (n + 1) * (formulaSize qfT * (coverNumParams (#U) + 1))) +
        (chromaticNumberCoverSteps (#U) n +
          (n + 1) * (formulaSize qfF * (coverNumParams (#U) + 1))) + 1
    else
      let Mbar := maxMatchingWitness Gᶜ
      if 2 * t < #Mbar then
        2 * (n + 1) ^ 3 + 1
      else
        let U := SimpleGraph.edgeMatchingVerts Mbar
        let ordV := canonicalLinearOrder (V := V)
        let k := @computeChromaticNumberCocover V _ ordV G _ U
        if k < n - 2 * t then
          2 * (n + 1) ^ 3 + @chromaticNumberCocoverSteps V _ ordV G _ U + 1
        else
          2 * (n + 1) ^ 3 +
            @cocoverAlgorithmSteps V _ ordV G _ U +
            @weakCocoverAlgorithmSteps V _ ordV G _ U + 1

/-- Nondecreasing envelope of `coverFptBound` over `{0, ..., s}`. -/
noncomputable def maxCoverFptBound (s : ℕ) : ℕ :=
  ((List.range (s + 1)).map coverFptBound).foldl max 1

private lemma le_foldl_max_list : ∀ (l : List ℕ) (init x : ℕ),
    x ∈ l → x ≤ l.foldl max init
  | [], _, _, hx => by cases hx
  | a :: t, init, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have h1 : x ≤ max init x := le_max_right init x
      have hinc : ∀ (l' : List ℕ) (u : ℕ), u ≤ l'.foldl max u := by
        intro l'; induction l' with
        | nil => intro _; exact le_rfl
        | cons y ys ih => intro u; exact (le_max_left u y).trans (ih _)
      exact h1.trans (hinc t _)
    · exact le_foldl_max_list t _ x hxt

lemma coverFptBound_le_maxCoverFptBound {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    coverFptBound s₁ ≤ maxCoverFptBound s₂ := by
  dsimp only [maxCoverFptBound]
  refine le_foldl_max_list _ 1 _ (List.mem_map.mpr ⟨s₁, ?_, rfl⟩)
  exact List.mem_range.mpr (by omega)

lemma maxCoverFptBound_mono {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    maxCoverFptBound s₁ ≤ maxCoverFptBound s₂ := by
  dsimp only [maxCoverFptBound]
  have happ : (List.range (s₂ + 1)).map coverFptBound =
      (List.range (s₁ + 1)).map coverFptBound ++
        ((List.range (s₂ - s₁)).map (fun i ↦ s₁ + 1 + i)).map coverFptBound := by
    rw [← List.map_append]
    congr 1
    have hsplit : s₂ + 1 = (s₁ + 1) + (s₂ - s₁) := by omega
    rw [hsplit, List.range_add]
  rw [happ, List.foldl_append]
  have hinc : ∀ (l : List ℕ) (u : ℕ), u ≤ l.foldl max u := by
    intro l; induction l with
    | nil => intro _; exact le_rfl
    | cons y ys ih => intro u; exact (le_max_left u y).trans (ih _)
  exact hinc _ _

/-- Explicit computable FPT bound `f(t)` in **Theorem 5.1**, paired with
constant degree `c = 4` independent of `t`. -/
noncomputable def recognitionBoundedFptBound (t : ℕ) : ℕ :=
  2 * maxCoverFptBound (2 * t) +
    cocoverFptBound (4 * t) (2 * t) +
    weakCocoverFptBound (4 * t) (2 * t) + 4

private lemma cocoverFptBound_def_local (s e : ℕ) :
    cocoverFptBound s e =
      16 * 2 ^ (10 * s * e + 10 * (s + e) * (Nat.log 2 (s + e + 2) + 1)) := rfl

private lemma weakCocoverFptBound_def_local (s e : ℕ) :
    weakCocoverFptBound s e =
      64 * 2 ^ (10 * s * e + 10 * (s + e) * (Nat.log 2 (s + e + 2) + 1)) := rfl

lemma cocoverFptBound_mono {s₁ e₁ s₂ e₂ : ℕ} (hs : s₁ ≤ s₂) (he : e₁ ≤ e₂) :
    cocoverFptBound s₁ e₁ ≤ cocoverFptBound s₂ e₂ := by
  rw [cocoverFptBound_def_local, cocoverFptBound_def_local]
  have hlog : Nat.log 2 (s₁ + e₁ + 2) + 1 ≤ Nat.log 2 (s₂ + e₂ + 2) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hexp : 10 * s₁ * e₁ + 10 * (s₁ + e₁) * (Nat.log 2 (s₁ + e₁ + 2) + 1) ≤
      10 * s₂ * e₂ + 10 * (s₂ + e₂) * (Nat.log 2 (s₂ + e₂ + 2) + 1) := by
    have h1 : 10 * s₁ * e₁ ≤ 10 * s₂ * e₂ := by nlinarith
    have h2 : 10 * (s₁ + e₁) * (Nat.log 2 (s₁ + e₁ + 2) + 1) ≤
        10 * (s₂ + e₂) * (Nat.log 2 (s₂ + e₂ + 2) + 1) :=
      Nat.mul_le_mul (by omega) hlog
    omega
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) hexp)

lemma weakCocoverFptBound_mono {s₁ e₁ s₂ e₂ : ℕ} (hs : s₁ ≤ s₂) (he : e₁ ≤ e₂) :
    weakCocoverFptBound s₁ e₁ ≤ weakCocoverFptBound s₂ e₂ := by
  rw [weakCocoverFptBound_def_local, weakCocoverFptBound_def_local]
  have hlog : Nat.log 2 (s₁ + e₁ + 2) + 1 ≤ Nat.log 2 (s₂ + e₂ + 2) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hexp : 10 * s₁ * e₁ + 10 * (s₁ + e₁) * (Nat.log 2 (s₁ + e₁ + 2) + 1) ≤
      10 * s₂ * e₂ + 10 * (s₂ + e₂) * (Nat.log 2 (s₂ + e₂ + 2) + 1) := by
    have h1 : 10 * s₁ * e₁ ≤ 10 * s₂ * e₂ := by nlinarith
    have h2 : 10 * (s₁ + e₁) * (Nat.log 2 (s₁ + e₁ + 2) + 1) ≤
        10 * (s₂ + e₂) * (Nat.log 2 (s₂ + e₂ + 2) + 1) :=
      Nat.mul_le_mul (by omega) hlog
    omega
  exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) hexp)

lemma recognitionBoundedFptBound_mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    recognitionBoundedFptBound t₁ ≤ recognitionBoundedFptBound t₂ := by
  dsimp only [recognitionBoundedFptBound]
  have h1 := maxCoverFptBound_mono (by omega : 2 * t₁ ≤ 2 * t₂)
  have h2 := cocoverFptBound_mono (by omega : 4 * t₁ ≤ 4 * t₂) (by omega : 2 * t₁ ≤ 2 * t₂)
  have h3 := weakCocoverFptBound_mono (by omega : 4 * t₁ ≤ 4 * t₂) (by omega : 2 * t₁ ≤ 2 * t₂)
  omega

/-- **Theorem 5.1 (, bounded-threshold FPT running time)**: for every `t : ℕ`,
`recognitionBoundedSteps G t ≤ recognitionBoundedFptBound t * (Fintype.card V + 1) ^ 4`. -/
theorem recognitionBoundedSteps_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    recognitionBoundedSteps G t ≤ recognitionBoundedFptBound t * (Fintype.card V + 1) ^ 4 := by
  let n := Fintype.card V
  have hpos_n4 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow 4 (n + 1) (by omega)
  have hn2_le_n4 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hn3_le_n4 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hbound_ge4 : 4 ≤ recognitionBoundedFptBound t := by
    dsimp only [recognitionBoundedFptBound]; omega
  dsimp only [recognitionBoundedSteps]
  split_ifs with hn0 hM hMbar hk
  · exact hpos_n4.trans (Nat.le_mul_of_pos_left _ (by omega))
  · obtain ⟨hM_match, _⟩ := maxMatchingWitness_spec G
    let U := SimpleGraph.edgeMatchingVerts (maxMatchingWitness G)
    have hU_le : #U ≤ 2 * t := by
      rw [hM_match.card_edgeMatchingVerts]; omega
    have hcovT := coverAlgorithmSteps_le G U true
    have hcovF := coverAlgorithmSteps_le G U false
    have hg_le : coverFptBound (#U) ≤ maxCoverFptBound (2 * t) :=
      coverFptBound_le_maxCoverFptBound hU_le
    have hcovT' : chromaticNumberCoverSteps (#U) n +
        (n + 1) * (formulaSize (cooperQE (coverParamFormula (#U)
          (computeChromaticNumberCover G U) (coverAdjMatrix G U) true)) *
            (coverNumParams (#U) + 1)) ≤
        maxCoverFptBound (2 * t) * (n + 1) ^ 4 :=
      hcovT.trans (Nat.mul_le_mul hg_le hn2_le_n4)
    have hcovF' : chromaticNumberCoverSteps (#U) n +
        (n + 1) * (formulaSize (cooperQE (coverParamFormula (#U)
          (computeChromaticNumberCover G U) (coverAdjMatrix G U) false)) *
            (coverNumParams (#U) + 1)) ≤
        maxCoverFptBound (2 * t) * (n + 1) ^ 4 :=
      hcovF.trans (Nat.mul_le_mul hg_le hn2_le_n4)
    have hfpt_def : recognitionBoundedFptBound t =
        2 * maxCoverFptBound (2 * t) + cocoverFptBound (4 * t) (2 * t) +
          weakCocoverFptBound (4 * t) (2 * t) + 4 := rfl
    calc (n + 1) ^ 3 + _ + _ + 1
        ≤ (n + 1) ^ 4 + maxCoverFptBound (2 * t) * (n + 1) ^ 4 +
            maxCoverFptBound (2 * t) * (n + 1) ^ 4 + (n + 1) ^ 4 := by
          gcongr
      _ = (2 * maxCoverFptBound (2 * t) + 2) * (n + 1) ^ 4 := by ring
      _ ≤ recognitionBoundedFptBound t * (n + 1) ^ 4 := by
          rw [hfpt_def]; nlinarith
  · have hfpt_def : recognitionBoundedFptBound t =
        2 * maxCoverFptBound (2 * t) + cocoverFptBound (4 * t) (2 * t) +
          weakCocoverFptBound (4 * t) (2 * t) + 4 := rfl
    calc 2 * (n + 1) ^ 3 + 1
        ≤ 2 * (n + 1) ^ 4 + (n + 1) ^ 4 := by gcongr
      _ = 3 * (n + 1) ^ 4 := by ring
      _ ≤ recognitionBoundedFptBound t * (n + 1) ^ 4 := by
          rw [hfpt_def]; nlinarith
  · obtain ⟨hMb_match, _⟩ := maxMatchingWitness_spec Gᶜ
    let U := SimpleGraph.edgeMatchingVerts (maxMatchingWitness Gᶜ)
    have hU_le : #U ≤ 4 * t := by
      rw [hMb_match.card_edgeMatchingVerts]; omega
    let ordV := canonicalLinearOrder (V := V)
    have hchr := @chromaticNumberCocoverSteps_le V _ ordV G _ U (4 * t) hU_le
    have hpow_le : 4 * 2 ^ (4 * t * (Nat.log 2 (4 * t + 2) + 1)) ≤
        cocoverFptBound (4 * t) (2 * t) := by
      rw [cocoverFptBound_def_local]
      have hlog : Nat.log 2 (4 * t + 2) + 1 ≤ Nat.log 2 (4 * t + 2 * t + 2) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      have hexp : 4 * t * (Nat.log 2 (4 * t + 2) + 1) ≤
          10 * (4 * t) * (2 * t) + 10 * (4 * t + 2 * t) * (Nat.log 2 (4 * t + 2 * t + 2) + 1) := by
        nlinarith
      have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexp
      nlinarith
    have hchr' : @chromaticNumberCocoverSteps V _ ordV G _ U ≤
        cocoverFptBound (4 * t) (2 * t) * (n + 1) ^ 4 :=
      hchr.trans (Nat.mul_le_mul_right _ hpow_le)
    have hfpt_def : recognitionBoundedFptBound t =
        2 * maxCoverFptBound (2 * t) + cocoverFptBound (4 * t) (2 * t) +
          weakCocoverFptBound (4 * t) (2 * t) + 4 := rfl
    calc 2 * (n + 1) ^ 3 + @chromaticNumberCocoverSteps V _ ordV G _ U + 1
        ≤ 2 * (n + 1) ^ 4 + cocoverFptBound (4 * t) (2 * t) * (n + 1) ^ 4 + (n + 1) ^ 4 := by
          gcongr
      _ = (cocoverFptBound (4 * t) (2 * t) + 3) * (n + 1) ^ 4 := by ring
      _ ≤ recognitionBoundedFptBound t * (n + 1) ^ 4 := by
          rw [hfpt_def]; nlinarith
  · obtain ⟨hMb_match, hMb_card⟩ := maxMatchingWitness_spec Gᶜ
    let U := SimpleGraph.edgeMatchingVerts (maxMatchingWitness Gᶜ)
    have hU_vc : Gᶜ.IsVertexCover (U : Set V) :=
      isVertexCover_edgeMatchingVerts_of_card_eq_maxMatchingSize hMb_match hMb_card
    have hU_clq : G.IsClique (Uᶜ : Set V) := isClique_compl_of_isVertexCover_compl hU_vc
    have hU_le : #U ≤ 4 * t := by
      rw [hMb_match.card_edgeMatchingVerts]; omega
    let ordV := canonicalLinearOrder (V := V)
    have hk_eq : @computeChromaticNumberCocover V _ ordV G _ U = G.chromaticNumber.toNat :=
      @computeChromaticNumberCocover_eq V _ ordV G _ U hU_clq
    have hk_ge : Fintype.card V - 2 * t ≤ @computeChromaticNumberCocover V _ ordV G _ U :=
      Nat.not_lt.mp hk
    have he_le : n - G.chromaticNumber.toNat ≤ 2 * t := by
      dsimp only [n]
      rw [← hk_eq]
      omega
    have hcoc := @cocoverAlgorithmSteps_le V _ ordV G _ U hU_clq (4 * t) (2 * t) hU_le he_le
    have hwcoc := @weakCocoverAlgorithmSteps_le V _ ordV G _ U hU_clq (4 * t) (2 * t) hU_le he_le
    have hfpt_def : recognitionBoundedFptBound t =
        2 * maxCoverFptBound (2 * t) + cocoverFptBound (4 * t) (2 * t) +
          weakCocoverFptBound (4 * t) (2 * t) + 4 := rfl
    calc 2 * (n + 1) ^ 3 + @cocoverAlgorithmSteps V _ ordV G _ U +
            @weakCocoverAlgorithmSteps V _ ordV G _ U + 1
        ≤ 2 * (n + 1) ^ 4 + cocoverFptBound (4 * t) (2 * t) * (n + 1) ^ 4 +
            weakCocoverFptBound (4 * t) (2 * t) * (n + 1) ^ 4 + (n + 1) ^ 4 := by
          gcongr
      _ = (cocoverFptBound (4 * t) (2 * t) + weakCocoverFptBound (4 * t) (2 * t) + 3) *
            (n + 1) ^ 4 := by ring
      _ ≤ recognitionBoundedFptBound t * (n + 1) ^ 4 := by
          rw [hfpt_def]; nlinarith

end BoundedRecognition

section ExactComputation

/-- Doubling threshold sequence `0, 1, 2, 4, 8, ...`: `doublingThreshold 0 = 0` and
`doublingThreshold (r + 1) = 2 ^ r`. -/
def doublingThreshold : ℕ → ℕ
  | 0 => 0
  | r + 1 => 2 ^ r

lemma doublingThreshold_le_two_mul {r b : ℕ} (hb : 0 < b) (hr : r ≤ Nat.log 2 b + 2) :
    doublingThreshold r ≤ 2 * b := by
  cases r with
  | zero => simp [doublingThreshold]
  | succ r' =>
    dsimp only [doublingThreshold]
    have hr' : r' ≤ Nat.log 2 b + 1 := by omega
    calc 2 ^ r' ≤ 2 ^ (Nat.log 2 b + 1) := Nat.pow_le_pow_right (by omega) hr'
      _ = 2 * 2 ^ (Nat.log 2 b) := pow_succ' 2 _
      _ ≤ 2 * b := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

lemma exists_doubling_round_ge (b : ℕ) :
    ∃ r ≤ Nat.log 2 b + 2, b ≤ doublingThreshold r := by
  by_cases hb0 : b = 0
  · subst hb0; exact ⟨0, by simp, le_rfl⟩
  · refine ⟨Nat.log 2 b + 2, le_rfl, ?_⟩
    dsimp only [doublingThreshold]
    exact (Nat.lt_pow_succ_log_self (by omega : 1 < 2) b).le

/-- Fuel-bounded search running `recognizeVillainyBranch` at thresholds `0, 1, 2, 4, ...` starting
from index `r`, stopping at the first exact-computation branch. -/
noncomputable def exactVillainySearch {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | fuel + 1, r =>
    match recognizeVillainyBranch G (doublingThreshold r) with
    | some p => p
    | none => exactVillainySearch G fuel (r + 1)

/-- Step count of `exactVillainySearch G fuel r`. -/
noncomputable def exactVillainySearchSteps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, r =>
    recognitionBoundedSteps G (doublingThreshold r) +
      match recognizeVillainyBranch G (doublingThreshold r) with
      | some _ => 0
      | none => exactVillainySearchSteps G fuel (r + 1)

/-- **Theorem 5.1 (, exact FPT algorithm)**: computes
`(villainy G, weakVillainy G)` without either parameter being supplied by running
`recognizeVillainyBranch` at thresholds `0, 1, 2, 4, ...` and returning the first un-truncated
answer. -/
noncomputable def computeVillainyExact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ × ℕ :=
  exactVillainySearch G (Fintype.card V + 3) 0

/-- Total step count of `computeVillainyExact G`. -/
noncomputable def exactVillainySteps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  exactVillainySearchSteps G (Fintype.card V + 3) 0

private lemma exactVillainySearch_eq_and_steps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r_stop : ℕ}
    (hstop : weakVillainy G ≤ doublingThreshold r_stop)
    (hstop_le : r_stop ≤ Nat.log 2 (weakVillainy G) + 2)
    (hzero : weakVillainy G = 0 → r_stop = 0) :
    ∀ (fuel r : ℕ), r ≤ r_stop → r_stop - r < fuel →
      exactVillainySearch G fuel r = (villainy G, weakVillainy G) ∧
        exactVillainySearchSteps G fuel r ≤
          (r_stop - r + 1) * recognitionBoundedFptBound (2 * weakVillainy G) *
            (Fintype.card V + 1) ^ 4
  | 0, r, _, hfuel => by omega
  | fuel + 1, r, hr_le, hfuel => by
    dsimp only [exactVillainySearch, exactVillainySearchSteps]
    have hspec := recognizeVillainyBranch_spec G (doublingThreshold r)
    have hthresh_le : doublingThreshold r ≤ 2 * weakVillainy G := by
      by_cases hw0 : weakVillainy G = 0
      · have hr0 : r = 0 := Nat.eq_zero_of_le_zero (hr_le.trans (Nat.le_of_eq (hzero hw0)))
        subst hr0
        simp [doublingThreshold]
      · exact doublingThreshold_le_two_mul (by omega) (hr_le.trans hstop_le)
    have hstep_r : recognitionBoundedSteps G (doublingThreshold r) ≤
        recognitionBoundedFptBound (2 * weakVillainy G) * (Fintype.card V + 1) ^ 4 :=
      (recognitionBoundedSteps_le G (doublingThreshold r)).trans
        (Nat.mul_le_mul_right _ (recognitionBoundedFptBound_mono hthresh_le))
    cases hbr : recognizeVillainyBranch G (doublingThreshold r) with
    | some p =>
      rw [hbr] at hspec
      refine ⟨hspec, ?_⟩
      rw [Nat.add_zero]
      have h1 : 1 ≤ r_stop - r + 1 := by omega
      exact hstep_r.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega)))
    | none =>
      rw [hbr] at hspec
      have hr_ne : r ≠ r_stop := by
        rintro rfl; omega
      have hrec := exactVillainySearch_eq_and_steps G hstop hstop_le hzero fuel (r + 1)
        (by omega) (by omega)
      refine ⟨hrec.1, ?_⟩
      have hcnt : r_stop - r + 1 = 1 + (r_stop - (r + 1) + 1) := by omega
      calc recognitionBoundedSteps G (doublingThreshold r) +
              exactVillainySearchSteps G fuel (r + 1)
          ≤ recognitionBoundedFptBound (2 * weakVillainy G) * (Fintype.card V + 1) ^ 4 +
              (r_stop - (r + 1) + 1) * recognitionBoundedFptBound (2 * weakVillainy G) *
                (Fintype.card V + 1) ^ 4 := Nat.add_le_add hstep_r hrec.2
        _ = (1 + (r_stop - (r + 1) + 1)) * recognitionBoundedFptBound (2 * weakVillainy G) *
              (Fintype.card V + 1) ^ 4 := by ring
        _ = (r_stop - r + 1) * recognitionBoundedFptBound (2 * weakVillainy G) *
              (Fintype.card V + 1) ^ 4 := by rw [← hcnt]

private lemma exists_doubling_stop {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ r_stop, weakVillainy G ≤ doublingThreshold r_stop ∧
      r_stop ≤ Nat.log 2 (weakVillainy G) + 2 ∧
      (weakVillainy G = 0 → r_stop = 0) := by
  by_cases hw0 : weakVillainy G = 0
  · exact ⟨0, by simp [hw0, doublingThreshold], by simp, fun _ ↦ rfl⟩
  · obtain ⟨r_stop, hstop_le, hstop⟩ := exists_doubling_round_ge (weakVillainy G)
    exact ⟨r_stop, hstop, hstop_le, fun h ↦ absurd h hw0⟩

/-- **Theorem 5.1 (, exactness)**: for every finite simple graph `G`,
`computeVillainyExact G = (villainy G, weakVillainy G)`. -/
theorem computeVillainyExact_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    computeVillainyExact G = (villainy G, weakVillainy G) := by
  obtain ⟨r_stop, hstop, hstop_le, hzero⟩ := exists_doubling_stop G
  have hlog_le : Nat.log 2 (weakVillainy G) ≤ Fintype.card V :=
    (Nat.log_le_self 2 _).trans (weakVillainy_le_card G)
  exact (exactVillainySearch_eq_and_steps G hstop hstop_le hzero (Fintype.card V + 3) 0
    (Nat.zero_le _) (by omega)).1

/-- Explicit computable FPT bound `h(w)` in **Theorem 5.1** as a
function of `w = weakVillainy G` alone, paired with constant exponent `c = 4`. -/
noncomputable def exactVillainyFptBound (w : ℕ) : ℕ :=
  (Nat.log 2 w + 3) * recognitionBoundedFptBound (2 * w)

/-- **Theorem 5.1 (, FPT running time)**:
`exactVillainySteps G ≤ exactVillainyFptBound (weakVillainy G) * (Fintype.card V + 1) ^ 4`. -/
theorem exactVillainySteps_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    exactVillainySteps G ≤ exactVillainyFptBound (weakVillainy G) * (Fintype.card V + 1) ^ 4 := by
  obtain ⟨r_stop, hstop, hstop_le, hzero⟩ := exists_doubling_stop G
  have hlog_le : Nat.log 2 (weakVillainy G) ≤ Fintype.card V :=
    (Nat.log_le_self 2 _).trans (weakVillainy_le_card G)
  have hrec := (exactVillainySearch_eq_and_steps G hstop hstop_le hzero (Fintype.card V + 3) 0
    (Nat.zero_le _) (by omega)).2
  rw [Nat.sub_zero] at hrec
  dsimp only [exactVillainySteps, exactVillainyFptBound]
  exact hrec.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

end ExactComputation

section FixedThresholdComplexity

/-- Polynomial-time decider for `villainy G ≤ t` at fixed `t : ℕ`. -/
noncomputable def decideVillainyLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Bool :=
  decide ((recognizeVillainyBounded G t).1 ≤ t)

/-- Polynomial-time decider for `weakVillainy G ≤ t` at fixed `t : ℕ`. -/
noncomputable def decideWeakVillainyLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Bool :=
  decide ((recognizeVillainyBounded G t).2 ≤ t)

/-- Polynomial-time decider for `villainy G = t` at fixed `t : ℕ`. -/
noncomputable def decideVillainyEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Bool :=
  decide ((recognizeVillainyBounded G t).1 = t)

/-- Polynomial-time decider for `weakVillainy G = t` at fixed `t : ℕ`. -/
noncomputable def decideWeakVillainyEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Bool :=
  decide ((recognizeVillainyBounded G t).2 = t)

@[simp]
theorem decideVillainyLe_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    decideVillainyLe G t = true ↔ villainy G ≤ t := by
  simp only [decideVillainyLe, recognizeVillainyBounded_eq, decide_eq_true_eq]
  omega

@[simp]
theorem decideWeakVillainyLe_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    decideWeakVillainyLe G t = true ↔ weakVillainy G ≤ t := by
  simp only [decideWeakVillainyLe, recognizeVillainyBounded_eq, decide_eq_true_eq]
  omega

@[simp]
theorem decideVillainyEq_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    decideVillainyEq G t = true ↔ villainy G = t := by
  simp only [decideVillainyEq, recognizeVillainyBounded_eq, decide_eq_true_eq]
  omega

@[simp]
theorem decideWeakVillainyEq_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    decideWeakVillainyEq G t = true ↔ weakVillainy G = t := by
  simp only [decideWeakVillainyEq, recognizeVillainyBounded_eq, decide_eq_true_eq]
  omega

/-- **Corollary 5.2**: for every fixed threshold `t : ℕ`, there is
a constant `C` (independent of the graph size `n = Fintype.card V`) such that threshold (`≤ t`) and
exact-value (`= t`) recognition for both `villainy G` and `weakVillainy G` are decided in at most
`C * (n + 1) ^ 4` steps (polynomial time of fixed degree `4`). -/
theorem fixed_threshold_polytime_complexity (t : ℕ) :
    ∃ C : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (decideVillainyLe G t = true ↔ villainy G ≤ t) ∧
      (decideWeakVillainyLe G t = true ↔ weakVillainy G ≤ t) ∧
      (decideVillainyEq G t = true ↔ villainy G = t) ∧
      (decideWeakVillainyEq G t = true ↔ weakVillainy G = t) ∧
      recognitionBoundedSteps G t ≤ C * (Fintype.card V + 1) ^ 4 :=
  ⟨recognitionBoundedFptBound t, fun G ↦
    ⟨decideVillainyLe_eq_true_iff G t,
     decideWeakVillainyLe_eq_true_iff G t,
     decideVillainyEq_eq_true_iff G t,
     decideWeakVillainyEq_eq_true_iff G t,
     recognitionBoundedSteps_le G t⟩⟩

/-- **Corollary 5.2 (, NP-completeness contrapositive)**: if a
problem `Q` reduces to recognizing `villainy G = t` (or `weakVillainy G = t`) for a fixed `t` via
a polynomial-time map `f` with `|V(f(x))| ≤ B * (size(x) + 1) ^ k`, then `Q` is decidable in
polynomial time `C' * (size(x) + 1) ^ (k * 4)`. -/
theorem polytime_of_polytime_reduction_to_fixed_threshold
    {α : Type*} (size : α → ℕ) (Q : α → Prop)
    (t : ℕ) (useWeak : Bool)
    (f : α → Σ n : ℕ, SimpleGraph (Fin n))
    (hf_corr : ∀ x : α, Q x ↔
      if useWeak then weakVillainy (f x).2 = t else villainy (f x).2 = t)
    {B k : ℕ} (hf_size : ∀ x : α, (f x).1 ≤ B * (size x + 1) ^ k) :
    ∃ (dec : α → Bool) (C' d' : ℕ),
      (∀ x : α, dec x = true ↔ Q x) ∧
      (∀ x : α,
        @recognitionBoundedSteps _ _ _ (f x).2 (Classical.decRel _) t ≤
          C' * (size x + 1) ^ d') := by
  refine ⟨fun x ↦ if useWeak then @decideWeakVillainyEq _ _ _ (f x).2 (Classical.decRel _) t
      else @decideVillainyEq _ _ _ (f x).2 (Classical.decRel _) t,
    recognitionBoundedFptBound t * (B + 1) ^ 4, k * 4, fun x ↦ ?_, fun x ↦ ?_⟩
  · cases useWeak <;> simp [hf_corr x]
  · have hstep := @recognitionBoundedSteps_le _ _ _ (f x).2 (Classical.decRel _) t
    rw [Fintype.card_fin] at hstep
    have hsz : (f x).1 + 1 ≤ (B + 1) * (size x + 1) ^ k := by
      have hpos : 1 ≤ (size x + 1) ^ k := Nat.one_le_pow k (size x + 1) (by omega)
      have := hf_size x
      nlinarith
    have hpow : ((f x).1 + 1) ^ 4 ≤ (B + 1) ^ 4 * (size x + 1) ^ (k * 4) := by
      calc ((f x).1 + 1) ^ 4 ≤ ((B + 1) * (size x + 1) ^ k) ^ 4 :=
            Nat.pow_le_pow_left hsz 4
        _ = (B + 1) ^ 4 * ((size x + 1) ^ k) ^ 4 := mul_pow _ _ 4
        _ = (B + 1) ^ 4 * (size x + 1) ^ (k * 4) := by rw [← pow_mul]
    calc @recognitionBoundedSteps _ _ _ (f x).2 (Classical.decRel _) t
        ≤ recognitionBoundedFptBound t * ((f x).1 + 1) ^ 4 := hstep
      _ ≤ recognitionBoundedFptBound t * ((B + 1) ^ 4 * (size x + 1) ^ (k * 4)) :=
          Nat.mul_le_mul_left _ hpow
      _ = recognitionBoundedFptBound t * (B + 1) ^ 4 * (size x + 1) ^ (k * 4) := by ring

end FixedThresholdComplexity

end Papers.arxiv_2610_13556
