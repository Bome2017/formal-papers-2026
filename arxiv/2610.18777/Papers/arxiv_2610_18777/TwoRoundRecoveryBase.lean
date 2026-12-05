module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.RandLowerBoundTools

import CslibFrontier.Probability.BoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Round Layer-Recovery Algorithm: Algorithm, Factorization, and Stage-1 Analysis

Foundation for Section 3.6 (`prop:two-round-layer-recovery`, `k-round-lb-updated.tex:1039-1269`)
of "Bipartite Matching with Few Rounds of Demand Queries" (`arXiv:2610.18777`):

- `randPrefixPerm`: prefix-randomised demand-query permutation with exact `Equiv.swap`-equivariance.
- `twoRoundRecoveryAlg`: the 2-round randomised demand-query algorithm using at most `n` queries per
  round, proved always valid (`twoRoundRecoveryAlg_alwaysValid`) with exact cardinality formula
  (`twoRoundRecoveryDet_eval`).
- `ColA`, `colADist`, `distA`, `rowBDist`, `distB`, `assembleCfg`, `layeredConfigDist_factor`:
  exact two-stage `(L_A, L_B)` factorization of `layeredConfigDist (k := 2)`.
- `GoodA` and `prob_not_GoodA_le`: Stage-1 concentration bounds on `(layers, L_A-edges)` via
  `HasBoundedDifferences`.
- `acceptedSetA`, `acceptedSetGraph_assembleCfg`, and `acceptedSetA_subset_T2_and_card_le`.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability
open Cslib.Probability.PMF
open scoped BigOperators

/-! ### Shared finite-PMF utility lemmas -/

/-- Bridge `pmfProb` to `PMF.toOuterMeasure` for `HasBoundedDifferences` tail inequalities. -/
theorem pmfProb_eq_toOuterMeasure {Ω : Type*} [Finite Ω] (p : PMF Ω) (E : Set Ω) :
    pmfProb p E = (p.toOuterMeasure E).toReal := by
  have := Fintype.ofFinite Ω
  classical
  rw [pmfProb_eq_sum, PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ by
      by_cases h : ω ∈ E <;> simp [Set.indicator, h, PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : ω ∈ E <;> simp [Set.indicator, h]

/-- Finite union bound for `pmfProb` over any `Fintype` index set. -/
theorem pmfProb_iUnion_le {Ω ι : Type*} [Finite Ω] [Fintype ι] (p : PMF Ω) (E : ι → Set Ω) :
    pmfProb p (⋃ i : ι, E i) ≤ ∑ i : ι, pmfProb p (E i) := by
  have := Fintype.ofFinite Ω
  classical
  rw [pmfProb_eq_sum]
  simp_rw [pmfProb_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h : ω ∈ ⋃ i : ι, E i
  · simp only [h, ↓reduceIte]
    rcases Set.mem_iUnion.mp h with ⟨i₀, hi₀⟩
    calc
      (p ω).toReal = (if ω ∈ E i₀ then (p ω).toReal else 0) := by simp [hi₀]
      _ ≤ ∑ i : ι, if ω ∈ E i then (p ω).toReal else 0 :=
            Finset.single_le_sum (f := fun i : ι ↦ if ω ∈ E i then (p ω).toReal else 0)
              (fun i _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
              (Finset.mem_univ i₀)
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Additivity of `pmfProb` on disjoint events over a finite space. -/
theorem pmfProb_union_disjoint {Ω : Type*} [Finite Ω] (p : PMF Ω) {E F : Set Ω}
    (hdisj : Disjoint E F) :
    pmfProb p (E ∪ F) = pmfProb p E + pmfProb p F := by
  have := Fintype.ofFinite Ω
  classical
  rw [pmfProb_eq_sum, pmfProb_eq_sum, pmfProb_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hE : ω ∈ E
  · have hF : ω ∉ F := Set.disjoint_left.mp hdisj hE
    simp [hE, hF]
  · by_cases hF : ω ∈ F <;> simp [hE, hF]

/-! ### Prefix-randomised demand-query permutations -/

/-- Demand-query permutation that places `S` as its prefix ordered according to `π`. -/
noncomputable def randPrefixPerm {n : ℕ} (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  (permWithPrefix (S.map π.symm.toEmbedding)).trans π

/-- A vertex `v` lies in the prefix of length `|S|` of `randPrefixPerm S π` iff `v ∈ S`. -/
theorem randPrefixPerm_lt_iff {n : ℕ} (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (v : Fin n) :
    ((randPrefixPerm S π).symm v).val < S.card ↔ v ∈ S := by
  unfold randPrefixPerm
  simp only [Equiv.symm_trans_apply]
  have hcard : (S.map π.symm.toEmbedding).card = S.card := Finset.card_map _
  rw [← hcard, permWithPrefix_lt_iff]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w, hw, hEq⟩
    exact π.symm.injective hEq ▸ hw
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- `dem G ⟨u, randPrefixPerm S π⟩` returns a vertex of `S` iff `u` has a neighbour in `S`. -/
theorem dem_randPrefixPerm_mem_iff {n : ℕ} (G : BipartiteGraph n) (u : Fin n) (S : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    (∃ v ∈ S, dem G ⟨u, randPrefixPerm S π⟩ = some v) ↔ ∃ v ∈ S, G (u, v) = true := by
  constructor
  · rintro ⟨v, hvS, hdem⟩
    exact ⟨v, hvS, (dem_eq_some_iff.mp hdem).1⟩
  · rintro ⟨w, hwS, hGw⟩
    cases hdem : dem G ⟨u, randPrefixPerm S π⟩ with
    | none =>
      have := dem_eq_none_iff.mp hdem w
      rw [hGw] at this
      exact Bool.noConfusion this
    | some v =>
      refine ⟨v, ?_, rfl⟩
      by_contra hvnot
      have hwlt : ((randPrefixPerm S π).symm w).val < S.card :=
        (randPrefixPerm_lt_iff S π w).mpr hwS
      have hvge : S.card ≤ ((randPrefixPerm S π).symm v).val := by
        by_contra hlt
        exact hvnot ((randPrefixPerm_lt_iff S π v).mp (lt_of_not_ge hlt))
      have hlt : (randPrefixPerm S π).symm w < (randPrefixPerm S π).symm v :=
        Fin.lt_def.mpr (lt_of_lt_of_le hwlt hvge)
      have hfalse := (dem_eq_some_iff.mp hdem).2 w hlt
      rw [hGw] at hfalse
      exact Bool.noConfusion hfalse

/-- If a permutation `τ` preserves `S` setwise, then `randPrefixPerm S (π.trans τ)` equals
`(randPrefixPerm S π).trans τ`. -/
theorem randPrefixPerm_trans_equiv {n : ℕ} (S : Finset (Fin n)) (π τ : Equiv.Perm (Fin n))
    (hτ : ∀ x, τ x ∈ S ↔ x ∈ S) :
    randPrefixPerm S (π.trans τ) = (randPrefixPerm S π).trans τ := by
  unfold randPrefixPerm
  have hS : S.map (π.trans τ).symm.toEmbedding = S.map π.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_trans_apply]
    constructor
    · rintro ⟨y, hyS, hEq⟩
      refine ⟨τ.symm y, (hτ (τ.symm y)).mp (by simpa using hyS), hEq⟩
    · rintro ⟨y, hyS, hEq⟩
      refine ⟨τ y, (hτ y).mpr hyS, by simpa using hEq⟩
  rw [hS]
  ext i
  rfl

/-- Applying a right-vertex permutation `τ` simultaneously to the graph and the query permutation
equivariantly maps the demand response by `τ`. -/
theorem dem_trans_perm {n : ℕ} (G : BipartiteGraph n) (u : Fin n) (σ τ : Equiv.Perm (Fin n)) :
    dem (fun p : Fin n × Fin n ↦ G (p.1, τ.symm p.2)) ⟨u, σ.trans τ⟩ =
      (dem G ⟨u, σ⟩).map τ := by
  cases h : dem G ⟨u, σ⟩ with
  | none =>
    rw [Option.map_none, dem_eq_none_iff]
    intro v
    exact dem_eq_none_iff.mp h (τ.symm v)
  | some v =>
    rw [Option.map_some, dem_eq_some_iff]
    have hv := dem_eq_some_iff.mp h
    refine ⟨by simpa using hv.1, fun w hw ↦ ?_⟩
    have hw' : σ.symm (τ.symm w) < σ.symm v := by
      simpa [Equiv.symm_trans_apply] using hw
    exact hv.2 (τ.symm w) hw'

/-! ### Group indexing and the two-round layer-recovery algorithm -/

/-- Index inside `L_A = Fin (n / 2)` of the `i`-th vertex in group `j`. -/
def groupIdx {n g t : ℕ} (hgt : g * t ≤ n / 2) (j : Fin g) (i : Fin t) : Fin (n / 2) :=
  ⟨j.1 * t + i.1, lt_of_lt_of_le (by nlinarith [j.isLt, i.isLt]) hgt⟩

/-- Left vertex in `Fin n` corresponding to `groupIdx hgt j i`. -/
def groupVertex {n g t : ℕ} (hgt : g * t ≤ n / 2) (j : Fin g) (i : Fin t) : Fin n :=
  ⟨j.1 * t + i.1, lt_of_lt_of_le (groupIdx hgt j i).isLt (Nat.div_le_self n 2)⟩

/-- Random tape for the two-round layer-recovery algorithm: Round 1 chooses `g` tuples of `ℓ`
vertices in `R`, and Round 2 chooses one permutation of `R` per vertex in `L_B`. -/
abbrev TwoRoundTape (n g ℓ : ℕ) : Type :=
  (Fin g → Fin ℓ → Fin n) × (Fin (n - n / 2) → Equiv.Perm (Fin n))

/-- Round 1 random distribution: `g` independent `ℓ`-tuples of i.i.d. uniform right vertices. -/
noncomputable def distR1 (n g ℓ : ℕ) (hn : 1 ≤ n) : PMF (Fin g → Fin ℓ → Fin n) :=
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  pi fun _ : Fin g ↦ pi fun _ : Fin ℓ ↦ uniformOfFintype (Fin n)

/-- Round 2 random permutation distribution: independent uniform permutations of `Fin n` for each
vertex in `L_B`. -/
noncomputable def distR2Perm (n : ℕ) : PMF (Fin (n - n / 2) → Equiv.Perm (Fin n)) :=
  pi fun _ : Fin (n - n / 2) ↦ uniformOfFintype (Equiv.Perm (Fin n))

/-- Joint randomness distribution of the two-round algorithm. -/
noncomputable def twoRoundDist (n g ℓ : ℕ) (hn : 1 ≤ n) : PMF (TwoRoundTape n g ℓ) :=
  (distR1 n g ℓ hn).bind fun ω₁ ↦ (distR2Perm n).map fun ω₂ ↦ (ω₁, ω₂)

/-- Target subset `S_j ⊆ R` proposed for group `j` by Round 1 tape `ω₁`. -/
def groupTargetSet {n g ℓ : ℕ} (ω₁ : Fin g → Fin ℓ → Fin n) (j : Fin g) : Finset (Fin n) :=
  Finset.univ.image (ω₁ j)

/-- Accepted subset `S ⊆ R` reconstructed from the Round 1 oracle responses. -/
def acceptedSetFromResp {n g t ℓ : ℕ} (ω₁ : Fin g → Fin ℓ → Fin n)
    (resp : Fin (g * t) → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.biUnion fun j : Fin g ↦
    if ∀ i : Fin t, ∀ v ∈ groupTargetSet ω₁ j,
        resp ⟨j.1 * t + i.1, by nlinarith [j.isLt, i.isLt]⟩ ≠ some v
    then groupTargetSet ω₁ j
    else ∅

/-- Accepted subset `S(G, ω₁)` expressed directly in terms of graph edges incident to `L_A`. -/
def acceptedSetGraph {n g t ℓ : ℕ} (hgt : g * t ≤ n / 2) (G : BipartiteGraph n)
    (ω₁ : Fin g → Fin ℓ → Fin n) : Finset (Fin n) :=
  Finset.univ.biUnion fun j : Fin g ↦
    if ∀ i : Fin t, ∀ v ∈ groupTargetSet ω₁ j, G (groupVertex hgt j i, v) = false
    then groupTargetSet ω₁ j
    else ∅

/-- Round 2 matching extractor: for each `v ∈ S` returned by at least one vertex of `L_B`, retain
the edge from the earliest `idx : Fin (n - n / 2)` returning `some v`. -/
def extractRound2Matching {n : ℕ} (S : Finset (Fin n))
    (resp : Fin (n - n / 2) → Option (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter fun idx : Fin (n - n / 2) ↦
    ∃ v ∈ S, resp idx = some v ∧
      ∀ idx' : Fin (n - n / 2), idx' < idx → resp idx' ≠ some v).image fun idx ↦
    (⟨n / 2 + idx.1, by omega⟩, (resp idx).getD ⟨0, by have := idx.isLt; omega⟩)

/-- Deterministic realization of the two-round algorithm for a fixed tape `ω = (ω₁, ω₂)`. -/
noncomputable def twoRoundRecoveryDet {n g t ℓ : ℕ} (hgt : g * t ≤ n / 2)
    (ω : TwoRoundTape n g ℓ) : DetDemandAlg n (Finset (Fin n × Fin n)) 2 n :=
  let r1Queries : List (DemandQuery n) :=
    (List.finRange (g * t)).map fun p ↦
      let j : Fin g := ⟨p.1 / t, Nat.div_lt_of_lt_mul (Nat.mul_comm g t ▸ p.isLt)⟩
      ⟨⟨p.1, by omega⟩, permWithPrefix (groupTargetSet ω.1 j)⟩
  .step r1Queries (by simp only [r1Queries, List.length_map, List.length_finRange]; omega)
    fun ans1 ↦
      let resp1 : Fin (g * t) → Option (Fin n) := fun p ↦
        ans1 ⟨p.1, by simp only [r1Queries, List.length_map, List.length_finRange]; exact p.isLt⟩
      let S := acceptedSetFromResp ω.1 resp1
      let r2Queries : List (DemandQuery n) :=
        (List.finRange (n - n / 2)).map fun idx ↦
          ⟨⟨n / 2 + idx.1, by omega⟩, randPrefixPerm S (ω.2 idx)⟩
      .step r2Queries (by simp only [r2Queries, List.length_map, List.length_finRange]; omega)
        fun ans2 ↦
          let resp2 : Fin (n - n / 2) → Option (Fin n) := fun idx ↦
            ans2 ⟨idx.1, by
              simp only [r2Queries, List.length_map, List.length_finRange]; exact idx.isLt⟩
          .done (extractRound2Matching S resp2)

/-- The two-round randomised demand-query algorithm of Proposition `prop:two-round-layer-recovery`,
using at most `n` demand queries in each of its 2 rounds. -/
noncomputable def twoRoundRecoveryAlg {n g t ℓ : ℕ} (hn : 1 ≤ n) (hgt : g * t ≤ n / 2) :
    RandDemandAlg n 2 n (TwoRoundTape n g ℓ) (Finset (Fin n × Fin n)) where
  dist := twoRoundDist n g ℓ hn
  alg := twoRoundRecoveryDet hgt

/-- Exact characterization of the output of `twoRoundRecoveryDet` on graph `G`: it is always a
valid matching of `G`, and its cardinality equals the number of vertices in `acceptedSetGraph`
returned by at least one vertex in `L_B`. -/
theorem twoRoundRecoveryDet_eval {n g t ℓ : ℕ} (ht : 1 ≤ t) (hgt : g * t ≤ n / 2)
    (G : BipartiteGraph n) (ω : TwoRoundTape n g ℓ) :
    let M := (twoRoundRecoveryDet hgt ω).eval G
    let S := acceptedSetGraph hgt G ω.1
    IsMatching G M ∧
      M.card = (S.filter fun v ↦
        ∃ idx : Fin (n - n / 2),
          dem G ⟨⟨n / 2 + idx.1, by omega⟩, randPrefixPerm S (ω.2 idx)⟩ = some v).card := by
  classical
  simp only [twoRoundRecoveryDet, DetDemandAlg.eval_step, DetDemandAlg.eval_done,
    Fin.getElem_fin, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  set S := acceptedSetGraph hgt G ω.1
  have hS_eq : acceptedSetFromResp ω.1
      (fun p : Fin (g * t) ↦
        dem G ⟨⟨p.1, by omega⟩, permWithPrefix (groupTargetSet ω.1
          ⟨p.1 / t, Nat.div_lt_of_lt_mul (Nat.mul_comm g t ▸ p.isLt)⟩)⟩) = S := by
    dsimp only [S]
    unfold acceptedSetFromResp acceptedSetGraph
    refine Finset.biUnion_congr rfl fun j _ ↦ ?_
    have hiff :
        (∀ i : Fin t, ∀ v ∈ groupTargetSet ω.1 j,
          dem G ⟨⟨j.1 * t + i.1, by
              have := j.isLt; have := i.isLt; have := Nat.div_le_self n 2; nlinarith⟩,
            permWithPrefix (groupTargetSet ω.1
              ⟨(j.1 * t + i.1) / t,
                Nat.div_lt_of_lt_mul (Nat.mul_comm g t ▸ (by nlinarith [j.isLt, i.isLt]))⟩)⟩ ≠
            some v) ↔
        (∀ i : Fin t, ∀ v ∈ groupTargetSet ω.1 j, G (groupVertex hgt j i, v) = false) := by
      refine forall_congr' fun i ↦ ?_
      have hdiv : (j.1 * t + i.1) / t = j.1 := by
        rw [Nat.mul_comm j.1 t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt i.isLt]
        omega
      have hq_eq : (⟨⟨j.1 * t + i.1, by
            have := j.isLt; have := i.isLt; have := Nat.div_le_self n 2; nlinarith⟩,
          permWithPrefix (groupTargetSet ω.1
            ⟨(j.1 * t + i.1) / t,
              Nat.div_lt_of_lt_mul (Nat.mul_comm g t ▸ (by nlinarith [j.isLt, i.isLt]))⟩)⟩ :
          DemandQuery n) =
          ⟨groupVertex hgt j i, permWithPrefix (groupTargetSet ω.1 j)⟩ := by
        congr 1
        congr 1
        congr 1
        exact Fin.ext hdiv
      simp_rw [hq_eq]
      have hpm := dem_permWithPrefix_mem_iff G (groupVertex hgt j i) (groupTargetSet ω.1 j)
      constructor
      · intro hno v hv
        cases hG : G (groupVertex hgt j i, v) with
        | false => rfl
        | true =>
          obtain ⟨w, hwS, hw⟩ := hpm.mpr ⟨v, hv, hG⟩
          exact absurd hw (hno w hwS)
      · intro hall v hv hdem
        obtain ⟨w, hwS, hGw⟩ := hpm.mp ⟨v, hv, hdem⟩
        have := hall w hwS
        rw [hGw] at this; exact Bool.noConfusion this
    simp only [hiff]
  simp only [hS_eq]
  set resp2 : Fin (n - n / 2) → Option (Fin n) := fun idx ↦
    dem G ⟨⟨n / 2 + idx.1, by omega⟩, randPrefixPerm S (ω.2 idx)⟩
  set F : Finset (Fin (n - n / 2)) :=
    Finset.univ.filter fun idx : Fin (n - n / 2) ↦
      ∃ v ∈ S, resp2 idx = some v ∧
        ∀ idx' : Fin (n - n / 2), idx' < idx → resp2 idx' ≠ some v
  have hF_spec : ∀ idx ∈ F, ∃ v ∈ S, resp2 idx = some v ∧
      ∀ idx' : Fin (n - n / 2), idx' < idx → resp2 idx' ≠ some v := by
    intro idx hidx
    exact (Finset.mem_filter.mp hidx).2
  have hmatch : IsMatching G (extractRound2Matching S resp2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨idx, hidx, rfl⟩
      obtain ⟨v, _, hrv, _⟩ := hF_spec idx hidx
      simp only [hrv, Option.getD_some]
      exact (dem_eq_some_iff.mp hrv).1
    · intro u v₁ v₂ h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨idx₁, _, heq₁⟩
      rcases Finset.mem_image.mp h₂ with ⟨idx₂, _, heq₂⟩
      have hidx_eq : idx₁ = idx₂ := by
        have h1' := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq₁
        have h2' := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq₂
        dsimp only at h1' h2'
        exact Fin.ext (by omega)
      subst hidx_eq
      exact (congrArg Prod.snd heq₁).symm.trans (congrArg Prod.snd heq₂)
    · intro u₁ u₂ v h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨idx₁, hidx₁, heq₁⟩
      rcases Finset.mem_image.mp h₂ with ⟨idx₂, hidx₂, heq₂⟩
      obtain ⟨v₁, _, hr₁, hmin₁⟩ := hF_spec idx₁ hidx₁
      obtain ⟨v₂, _, hr₂, hmin₂⟩ := hF_spec idx₂ hidx₂
      have hv1 : v₁ = v := by have := congrArg Prod.snd heq₁; simpa [hr₁] using this
      have hv2 : v₂ = v := by have := congrArg Prod.snd heq₂; simpa [hr₂] using this
      subst hv1; subst hv2
      have hidx_eq : idx₁ = idx₂ := by
        rcases lt_trichotomy idx₁ idx₂ with hlt | heq | hgt
        · exact absurd hr₁ (hmin₂ idx₁ hlt)
        · exact heq
        · exact absurd hr₂ (hmin₁ idx₂ hgt)
      subst hidx_eq
      exact (congrArg Prod.fst heq₁).symm.trans (congrArg Prod.fst heq₂)
  have hcard : (extractRound2Matching S resp2).card =
      (S.filter fun v ↦ ∃ idx : Fin (n - n / 2), resp2 idx = some v).card := by
    have hinj1 : (extractRound2Matching S resp2).card = F.card := by
      unfold extractRound2Matching
      refine Finset.card_image_of_injOn fun idx₁ _ idx₂ _ heq ↦ ?_
      have := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq
      dsimp only at this
      exact Fin.ext (by omega)
    rw [hinj1]
    set T := S.filter fun v ↦ ∃ idx : Fin (n - n / 2), resp2 idx = some v
    refine Finset.card_bij (fun idx _ ↦ (resp2 idx).getD ⟨0, by have := idx.isLt; omega⟩) ?_ ?_ ?_
    · intro idx hidx
      obtain ⟨v, hvS, hrv, _⟩ := hF_spec idx hidx
      simp only [hrv, Option.getD_some, T, Finset.mem_filter]
      exact ⟨hvS, idx, hrv⟩
    · intro idx₁ hidx₁ idx₂ hidx₂ heq
      obtain ⟨v₁, _, hr₁, hmin₁⟩ := hF_spec idx₁ hidx₁
      obtain ⟨v₂, _, hr₂, hmin₂⟩ := hF_spec idx₂ hidx₂
      simp only [hr₁, hr₂, Option.getD_some] at heq
      subst heq
      rcases lt_trichotomy idx₁ idx₂ with hlt | heq | hgt
      · exact absurd hr₁ (hmin₂ idx₁ hlt)
      · exact heq
      · exact absurd hr₂ (hmin₁ idx₂ hgt)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, idx₀, hidx₀⟩
      set A := Finset.univ.filter fun idx : Fin (n - n / 2) ↦ resp2 idx = some v
      have hAne : A.Nonempty := ⟨idx₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx₀⟩⟩
      let idxMin := A.min' hAne
      have hminEq : resp2 idxMin = some v := (Finset.mem_filter.mp (Finset.min'_mem A hAne)).2
      refine ⟨idxMin, ?_, by simp [hminEq]⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hminEq]
      refine ⟨v, hvS, rfl, fun idx' hlt heq' ↦ ?_⟩
      have hle : idxMin ≤ idx' :=
        Finset.min'_le A idx' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq'⟩)
      exact not_lt_of_ge hle hlt
  exact ⟨hmatch, hcard⟩

/-- `twoRoundRecoveryAlg` always outputs a valid matching of `G`. -/
theorem twoRoundRecoveryAlg_alwaysValid {n g t ℓ : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hgt : g * t ≤ n / 2) :
    (twoRoundRecoveryAlg (g := g) (t := t) (ℓ := ℓ) hn hgt).AlwaysValid := by
  rw [RandDemandAlg.alwaysValid_iff]
  intro ω G
  exact (twoRoundRecoveryDet_eval ht hgt G ω).1

/-! ### Two-stage (`L_A`, `L_B`) factorization of `layeredConfigDist (k := 2)` -/

/-- State of one right vertex `v ∈ R` restricted to its layer and edges incident to `L_A`. -/
abbrev ColA (n : ℕ) : Type := Fin 3 × (Fin (n / 2) → Bool)

/-- Single-column `L_A`-restricted distribution for the 3-layer graph model. -/
noncomputable def colADist {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (h2α : (2 : ℝ) * α ≤ 1) :
    PMF (ColA n) :=
  (layerPMF 2 α hα0 h2α).bind fun j ↦
    (pi fun _ : Fin (n / 2) ↦
      bernoulliPMF (layerEdgeProb n 2 j) (layerEdgeProb_mem_Icc (k := 2) hn j).1
        (layerEdgeProb_mem_Icc (k := 2) hn j).2).map fun colA ↦ (j, colA)

/-- Pointwise `toReal` formula for `colADist`. -/
theorem colADist_toReal {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (h2α : (2 : ℝ) * α ≤ 1)
    (c : ColA n) :
    (colADist hn α hα0 h2α c).toReal =
      layerProb 2 α c.1 *
        ∏ u : Fin (n / 2),
          (bernoulliPMF (layerEdgeProb n 2 c.1) (layerEdgeProb_mem_Icc (k := 2) hn c.1).1
            (layerEdgeProb_mem_Icc (k := 2) hn c.1).2 (c.2 u)).toReal := by
  have hraw : colADist hn α hα0 h2α c =
      layerPMF 2 α hα0 h2α c.1 *
        (pi fun _ : Fin (n / 2) ↦
          bernoulliPMF (layerEdgeProb n 2 c.1) (layerEdgeProb_mem_Icc (k := 2) hn c.1).1
            (layerEdgeProb_mem_Icc (k := 2) hn c.1).2) c.2 := by
    simp only [colADist, PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single c.1]
    · congr 1
      rw [tsum_eq_single c.2]
      · simp
      · intro col hcol
        have hne : c ≠ (c.1, col) := fun h ↦ hcol (congrArg Prod.snd h).symm
        simp [hne]
    · intro j hj
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun col ↦ ?_)
      have hne : c ≠ (j, col) := fun h ↦ hj (congrArg Prod.fst h).symm
      simp [hne]
  rw [hraw, ENNReal.toReal_mul, layerPMF_toReal, pi_apply, ENNReal.toReal_prod]

/-- Stage-1 distribution over layers and `L_A`-incident edges (independent across `v : Fin n`). -/
noncomputable def distA {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (h2α : (2 : ℝ) * α ≤ 1) :
    PMF (Fin n → ColA n) :=
  pi fun _ : Fin n ↦ colADist hn α hα0 h2α

/-- Conditional distribution of a single `L_B` row given the layer assignment from `cA`. -/
noncomputable def rowBDist {n : ℕ} (hn : 1 ≤ n) (cA : Fin n → ColA n) : PMF (Fin n → Bool) :=
  pi fun v : Fin n ↦
    bernoulliPMF (layerEdgeProb n 2 (cA v).1) (layerEdgeProb_mem_Icc (k := 2) hn (cA v).1).1
      (layerEdgeProb_mem_Icc (k := 2) hn (cA v).1).2

/-- Stage-2 distribution over all `L_B` rows (independent across `u : Fin (n - n / 2)`). -/
noncomputable def distB {n : ℕ} (hn : 1 ≤ n) (cA : Fin n → ColA n) :
    PMF (Fin (n - n / 2) → Fin n → Bool) :=
  pi fun _ : Fin (n - n / 2) ↦ rowBDist hn cA

/-- Reassemble a full `LayeredConfig n 2` from its `L_A`-restriction `cA` and `L_B`-rows `rB`. -/
def assembleCfg {n : ℕ} (cA : Fin n → ColA n) (rB : Fin (n - n / 2) → Fin n → Bool) :
    LayeredConfig n 2 :=
  fun v ↦
    ((cA v).1, fun u ↦ if h : u.1 < n / 2 then (cA v).2 ⟨u.1, h⟩
                        else rB ⟨u.1 - n / 2, by omega⟩ v)

/-- `assembleCfg` is a bijection between `(Fin n → ColA n) × (Fin (n - n / 2) → Fin n → Bool)`
and `LayeredConfig n 2`. -/
def assembleCfgEquiv (n : ℕ) :
    ((Fin n → ColA n) × (Fin (n - n / 2) → Fin n → Bool)) ≃ LayeredConfig n 2 where
  toFun p := assembleCfg p.1 p.2
  invFun cfg :=
    (fun v ↦ ((cfg v).1, fun uA ↦ (cfg v).2 ⟨uA.1, by omega⟩),
     fun uB v ↦ (cfg v).2 ⟨n / 2 + uB.1, by omega⟩)
  left_inv p := by
    rcases p with ⟨cA, rB⟩
    apply Prod.ext
    · funext v
      apply Prod.ext
      · rfl
      · funext uA
        simp only [assembleCfg, uA.isLt, ↓reduceDIte, Fin.eta]
    · funext uB v
      dsimp only [assembleCfg]
      have hnot : ¬ (n / 2 + uB.1 < n / 2) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg (fun x ↦ rB x v) (Fin.ext (by dsimp only; omega))
  right_inv cfg := by
    funext v
    apply Prod.ext
    · rfl
    · funext u
      dsimp only [assembleCfg]
      split_ifs with h
      · rfl
      · exact congrArg (cfg v).2 (Fin.ext (by dsimp only; omega))

/-- Exact two-stage factorization of `layeredConfigDist (k := 2)` into `distA` followed by
`distB`. -/
theorem layeredConfigDist_factor {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α)
    (h2α : (2 : ℝ) * α ≤ 1) :
    layeredConfigDist (n := n) (k := 2) hn α hα0 h2α =
      (distA hn α hα0 h2α).bind fun cA ↦ (distB hn cA).map fun rB ↦ assembleCfg cA rB := by
  refine PMF.ext fun cfg ↦ ?_
  set cA0 : Fin n → ColA n := (assembleCfgEquiv n).symm cfg |>.1
  set rB0 : Fin (n - n / 2) → Fin n → Bool := (assembleCfgEquiv n).symm cfg |>.2
  have hass : assembleCfg cA0 rB0 = cfg := (assembleCfgEquiv n).apply_symm_apply cfg
  have hrhs : ((distA hn α hα0 h2α).bind fun cA ↦
      (distB hn cA).map fun rB ↦ assembleCfg cA rB) cfg =
      distA hn α hα0 h2α cA0 * distB hn cA0 rB0 := by
    simp only [PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single cA0]
    · congr 1
      rw [tsum_eq_single rB0]
      · simp [hass]
      · intro rB hrB
        have hne : cfg ≠ assembleCfg cA0 rB := fun h ↦ by
          have hpair : (cA0, rB0) = (cA0, rB) := (assembleCfgEquiv n).injective (hass.trans h)
          exact hrB (congrArg Prod.snd hpair).symm
        simp [hne]
    · intro cA hcA
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun rB ↦ ?_)
      have hne : cfg ≠ assembleCfg cA rB := fun h ↦ by
        have hpair : (cA0, rB0) = (cA, rB) := (assembleCfgEquiv n).injective (hass.trans h)
        exact hcA (congrArg Prod.fst hpair).symm
      simp [hne]
  rw [hrhs]
  have h1 : (layeredConfigDist (n := n) (k := 2) hn α hα0 h2α cfg).toReal =
      (distA hn α hα0 h2α cA0 * distB hn cA0 rB0).toReal := by
    rw [ENNReal.toReal_mul, layeredConfigDist_eq]
    simp only [distA, distB, rowBDist, pi_apply, ENNReal.toReal_prod,
      columnDist_toReal, colADist_toReal]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]
    conv_rhs => arg 2; arg 2; rw [Finset.prod_comm]
    conv_rhs => arg 2; rw [← Finset.prod_mul_distrib]
    have hlayer : ∀ v : Fin n, (cA0 v).1 = (cfg v).1 := fun _ ↦ rfl
    simp_rw [hlayer]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [colEdgesPMF_eq]
    simp only [pi_apply, ENNReal.toReal_prod]
    let eSplit : Fin (n / 2) ⊕ Fin (n - n / 2) ≃ Fin n :=
      { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨n / 2 + j.1, by omega⟩)
        invFun := fun u ↦ if h : u.1 < n / 2 then Sum.inl ⟨u.1, h⟩
                          else Sum.inr ⟨u.1 - n / 2, by omega⟩
        left_inv := fun s ↦ by
          cases s with
          | inl i => simp [i.isLt]
          | inr j =>
            have hnot : ¬ (n / 2 + j.1 < n / 2) := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]
            ext; dsimp only; omega
        right_inv := fun u ↦ by
          dsimp only
          split_ifs with h
          · rfl
          · ext; simp only [Sum.elim_inr]; omega }
    rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
    rfl
  have hne1 : layeredConfigDist (n := n) (k := 2) hn α hα0 h2α cfg ≠ ⊤ := PMF.apply_ne_top _ _
  have hne2 : distA hn α hα0 h2α cA0 * distB hn cA0 rB0 ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  exact (ENNReal.toReal_eq_toReal_iff' hne1 hne2).mp h1

/-! ### Stage-1 (`L_A`) concentration bounds via `HasBoundedDifferences` -/

/-- Good event on the stage-1 `(layers, L_A-edges)` realization `cA`. -/
def GoodA {n g t : ℕ} (a₀ : ℝ) (hgt : g * t ≤ n / 2) (cA : Fin n → ColA n) : Prop :=
  (((Finset.univ.filter fun v : Fin n ↦ (cA v).1.1 < 2).card : ℝ) ≤
      4 * a₀ * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
  (∀ j : Fin g,
    (((Finset.univ.filter fun v : Fin n ↦
        (cA v).1 = Fin.last 2 ∧ ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true).card : ℝ) ≤
      2 * (n : ℝ) ^ (3 / 4 : ℝ))) ∧
  (∀ v : Fin n, (cA v).1.1 < 2 → ∀ j : Fin g, ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true) ∧
  ((n : ℝ) / 4 ≤
    ((Finset.univ.filter fun v : Fin n ↦
      (cA v).1 = Fin.last 2 ∧ ∀ uA : Fin (n / 2), (cA v).2 uA = false).card : ℝ))

/-- Marginal expectation of a sum of identical column scores under `distA`. -/
private theorem pmfExpect_distA_sum {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α)
    (h2α : (2 : ℝ) * α ≤ 1) (score : ColA n → ℝ) :
    ∑ cA : Fin n → ColA n, (distA hn α hα0 h2α cA).toReal * (∑ v : Fin n, score (cA v)) =
      (n : ℝ) * pmfExpect (colADist hn α hα0 h2α) score := by
  have h1 : (∑ cA : Fin n → ColA n, (distA hn α hα0 h2α cA).toReal * ∑ v : Fin n, score (cA v)) =
      ∑ v : Fin n, pmfExpect (distA hn α hα0 h2α) (fun cA ↦ score (cA v)) := by
    simp_rw [pmfExpect_eq_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1]
  have hcoord : ∀ v : Fin n, pmfExpect (distA hn α hα0 h2α) (fun cA ↦ score (cA v)) =
      pmfExpect (colADist hn α hα0 h2α) score := fun v ↦ by
    have hprod := pmfExpect_pi_prod (fun _ : Fin n ↦ colADist hn α hα0 h2α)
      (fun w c ↦ if w = v then score c else (1 : ℝ))
    have hL : (fun cA : Fin n → ColA n ↦ ∏ w : Fin n, if w = v then score (cA w) else (1 : ℝ)) =
        fun cA ↦ score (cA v) := by funext cA; simp
    have hR : ∏ w : Fin n, pmfExpect (colADist hn α hα0 h2α)
        (fun c ↦ if w = v then score c else (1 : ℝ)) =
        pmfExpect (colADist hn α hα0 h2α) score := by
      rw [Finset.prod_eq_single v]
      · simp
      · intro w _ hw; simp [hw, pmfExpect_const]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
    change pmfExpect (pi fun _ : Fin n ↦ colADist hn α hα0 h2α) (fun cA ↦ score (cA v)) = _
    rw [← hL, hprod, hR]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Probability of a fixed subset of `m` i.i.d. `Bernoulli(p)` bits all being `false`. -/
private theorem prob_bernoulli_subset_all_false {M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset (Fin M)) :
    pmfProb (pi fun _ : Fin M ↦ bernoulliPMF p hp0 hp1)
      {x : Fin M → Bool | ∀ u ∈ I, x u = false} = (1 - p) ^ I.card := by
  classical
  rw [pmfProb_eq_expect]
  have hL : (fun x : Fin M → Bool ↦
      if x ∈ {x : Fin M → Bool | ∀ u ∈ I, x u = false} then (1 : ℝ) else 0) =
      fun x ↦ ∏ u : Fin M, if u ∈ I then (if x u = false then (1 : ℝ) else 0) else 1 := by
    funext x
    by_cases h : ∀ u ∈ I, x u = false
    · have hm : x ∈ {x : Fin M → Bool | ∀ u ∈ I, x u = false} := h
      simp only [hm, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun u _ ↦ ?_
      by_cases hu : u ∈ I
      · simp [hu, h u hu]
      · simp [hu]
    · have hm : x ∉ {x : Fin M → Bool | ∀ u ∈ I, x u = false} := h
      simp only [hm, ↓reduceIte]
      push Not at h
      obtain ⟨u₀, hu₀I, hx₀⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
      simp [hu₀I, hx₀]
  rw [hL, pmfExpect_pi_prod (fun _ : Fin M ↦ bernoulliPMF p hp0 hp1)
    (fun u b ↦ if u ∈ I then (if b = false then (1 : ℝ) else 0) else 1)]
  have hfac : ∀ u : Fin M,
      pmfExpect (bernoulliPMF p hp0 hp1)
        (fun b ↦ if u ∈ I then (if b = false then (1 : ℝ) else 0) else 1) =
      if u ∈ I then 1 - p else 1 := fun u ↦ by
    by_cases hu : u ∈ I
    · simp only [hu, ↓reduceIte, pmfExpect_eq_sum, Fintype.sum_bool, bernoulliPMF_toReal]
      simp
    · simp [hu, pmfExpect_const]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hcard : (Finset.univ.filter fun u : Fin M ↦ u ∈ I).card = I.card := by
    congr 1; ext u; simp
  rw [hcard]

/-- Stage-1 failure probability bound for `GoodA` under `distA`. -/
theorem prob_not_GoodA_le {n g t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (hgt : g * t ≤ n / 2)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (h2α : (2 : ℝ) * (a₀ * (n : ℝ) ^ (-(1 / 4 : ℝ))) ≤ 1 / 4)
    (ht_le : (t : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ)) :
    let hn1 : 1 ≤ n := by omega
    let α : ℝ := a₀ * (n : ℝ) ^ (-(1 / 4 : ℝ))
    have hα0 : 0 ≤ α := by positivity
    have h2α1 : (2 : ℝ) * α ≤ 1 := by linarith
    pmfProb (distA hn1 α hα0 h2α1) {cA | ¬ GoodA a₀ hgt cA} ≤
      Real.exp (-8 * a₀ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) +
      (g : ℝ) * Real.exp (-2 * (n : ℝ) ^ (1 / 2 : ℝ)) +
      (n : ℝ) * (g : ℝ) * Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) +
      Real.exp (-(n : ℝ) / 32) := by
  classical
  intro hn1 α hα0 h2α1
  set μA := distA hn1 α hα0 h2α1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set E1 : Set (Fin n → ColA n) :=
    {cA | 4 * a₀ * (n : ℝ) ^ (3 / 4 : ℝ) <
      ((Finset.univ.filter fun v : Fin n ↦ (cA v).1.1 < 2).card : ℝ)}
  set E2j : Fin g → Set (Fin n → ColA n) := fun j ↦
    {cA | 2 * (n : ℝ) ^ (3 / 4 : ℝ) <
      ((Finset.univ.filter fun v : Fin n ↦
        (cA v).1 = Fin.last 2 ∧ ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true).card : ℝ)}
  set E3vj : Fin n × Fin g → Set (Fin n → ColA n) := fun p ↦
    {cA | (cA p.1).1.1 < 2 ∧ ∀ i : Fin t, (cA p.1).2 (groupIdx hgt p.2 i) = false}
  set E4 : Set (Fin n → ColA n) :=
    {cA | ((Finset.univ.filter fun v : Fin n ↦
      (cA v).1 = Fin.last 2 ∧ ∀ uA : Fin (n / 2), (cA v).2 uA = false).card : ℝ) < (n : ℝ) / 4}
  -- Bound `Pr[E1]` via McDiarmid.
  have hE1 : pmfProb μA E1 ≤ Real.exp (-8 * a₀ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
    let sc : ColA n → ℝ := fun c ↦ if c.1.1 < 2 then 1 else 0
    have hbd : HasBoundedDifferences (fun cA : Fin n → ColA n ↦ ∑ v : Fin n, sc (cA v))
        (fun _ ↦ 1) :=
      hasBoundedDifferences_sum fun _ a b ↦ by dsimp only [sc]; split_ifs <;> norm_num
    have hmean1 : pmfExpect (colADist hn1 α hα0 h2α1) sc = 2 * α := by
      rw [pmfExpect_eq_sum, Fintype.sum_prod_type]
      have hinner : ∀ j : Fin 3,
          ∑ col : Fin (n / 2) → Bool, (colADist hn1 α hα0 h2α1 (j, col)).toReal * sc (j, col) =
          layerProb 2 α j * (if j.1 < 2 then 1 else 0) := fun j ↦ by
        have hcol1 : ∑ col : Fin (n / 2) → Bool,
            ((pi fun _ : Fin (n / 2) ↦
              bernoulliPMF (layerEdgeProb n 2 j) (layerEdgeProb_mem_Icc (k := 2) hn1 j).1
                (layerEdgeProb_mem_Icc (k := 2) hn1 j).2) col).toReal = 1 := by
          have := pmfExpect_const (pi fun _ : Fin (n / 2) ↦
            bernoulliPMF (layerEdgeProb n 2 j) (layerEdgeProb_mem_Icc (k := 2) hn1 j).1
              (layerEdgeProb_mem_Icc (k := 2) hn1 j).2) (1 : ℝ)
          rw [pmfExpect_eq_sum] at this; simpa using this
        have hcongr : ∀ col : Fin (n / 2) → Bool,
            (colADist hn1 α hα0 h2α1 (j, col)).toReal * sc (j, col) =
            (layerProb 2 α j * (if j.1 < 2 then 1 else 0)) *
              ((pi fun _ : Fin (n / 2) ↦
                bernoulliPMF (layerEdgeProb n 2 j) (layerEdgeProb_mem_Icc (k := 2) hn1 j).1
                  (layerEdgeProb_mem_Icc (k := 2) hn1 j).2) col).toReal := fun col ↦ by
          rw [colADist_toReal]; simp only [pi_apply, ENNReal.toReal_prod, sc]; ring
        simp_rw [hcongr, ← Finset.mul_sum, hcol1, mul_one]
      simp_rw [hinner, Fin.sum_univ_three, layerProb_eq]
      norm_num
      ring
    have hmean : ∑ cA : Fin n → ColA n, (μA cA).toReal * (∑ v : Fin n, sc (cA v)) =
        2 * a₀ * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [pmfExpect_distA_sum hn1 α hα0 h2α1 sc, hmean1]
      dsimp only [α]
      have hrp : (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
      rw [show (n : ℝ) * (2 * (a₀ * (n : ℝ) ^ (-(1 / 4 : ℝ)))) =
        2 * a₀ * ((n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) by ring, hrp]
    have hε : 0 ≤ 2 * a₀ * (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hmcd := hbd.pi_ge_mean_add (fun _ : Fin n ↦ colADist hn1 α hα0 h2α1) hε
    rw [← pmfProb_eq_toOuterMeasure] at hmcd
    have hsub : E1 ⊆ {cA : Fin n → ColA n |
        (∑ y, (μA y).toReal * ∑ v : Fin n, sc (y v)) + 2 * a₀ * (n : ℝ) ^ (3 / 4 : ℝ) ≤
          ∑ v : Fin n, sc (cA v)} := by
      intro cA hcA
      have hcard : (∑ v : Fin n, sc (cA v)) =
          ((Finset.univ.filter fun v : Fin n ↦ (cA v).1.1 < 2).card : ℝ) := by
        dsimp only [sc]; rw [Finset.sum_boole]
      simp only [Set.mem_ofPred_eq, hmean, hcard]
      exact le_of_lt (by linarith [show 4 * a₀ * (n : ℝ) ^ (3 / 4 : ℝ) <
        ((Finset.univ.filter fun v : Fin n ↦ (cA v).1.1 < 2).card : ℝ) from hcA])
    refine (pmfProb_mono μA hsub).trans (hmcd.trans (le_of_eq (congrArg Real.exp ?_)))
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hrp : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      norm_num
    calc
      -2 * (2 * a₀ * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (n : ℝ)
          = -8 * a₀ ^ 2 * (((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (n : ℝ)) := by ring
      _ = -8 * a₀ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [hrp]
  -- Bound `Pr[E2j j]` for each `j : Fin g` via McDiarmid.
  have hE2j : ∀ j : Fin g, pmfProb μA (E2j j) ≤ Real.exp (-2 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
    intro j
    let Ij : Finset (Fin (n / 2)) := Finset.univ.image (groupIdx hgt j)
    have hIj_card : Ij.card = t := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ h; ext; have := congrArg Fin.val h; dsimp only [groupIdx] at this; omega
    let sc : ColA n → ℝ := fun c ↦
      if c.1 = Fin.last 2 ∧ ∃ i : Fin t, c.2 (groupIdx hgt j i) = true then 1 else 0
    have hbd : HasBoundedDifferences (fun cA : Fin n → ColA n ↦ ∑ v : Fin n, sc (cA v))
        (fun _ ↦ 1) :=
      hasBoundedDifferences_sum fun _ a b ↦ by dsimp only [sc]; split_ifs <;> norm_num
    have hmean1_le : pmfExpect (colADist hn1 α hα0 h2α1) sc ≤ (t : ℝ) / (n : ℝ) := by
      rw [pmfExpect_eq_sum, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (Fin.last 2)]
      · set p2 := layerEdgeProb n 2 (Fin.last 2)
        have hp2_eq : p2 = 1 / (n : ℝ) := by
          rw [show p2 = layerEdgeProb n 2 (Fin.last 2) from rfl,
            layerEdgeProb_last (by omega : 1 ≤ 2), one_div]
        have hp2_Icc := layerEdgeProb_mem_Icc (k := 2) hn1 (Fin.last 2)
        set qPMF := pi fun _ : Fin (n / 2) ↦ bernoulliPMF p2 hp2_Icc.1 hp2_Icc.2
        have hsum_eq : ∑ col : Fin (n / 2) → Bool,
            (colADist hn1 α hα0 h2α1 (Fin.last 2, col)).toReal * sc (Fin.last 2, col) =
            layerProb 2 α (Fin.last 2) * pmfProb qPMF {col | ∃ u ∈ Ij, col u = true} := by
          rw [pmfProb_eq_expect, pmfExpect_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ ↦ ?_
          rw [colADist_toReal]
          have hiff : (∃ i : Fin t, col (groupIdx hgt j i) = true) ↔
              (∃ u ∈ Ij, col u = true) := by
            constructor
            · rintro ⟨i, hi⟩
              exact ⟨groupIdx hgt j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩
            · rintro ⟨u, hu, hcol⟩
              rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
              exact ⟨i, hcol⟩
          dsimp only [sc, qPMF]
          simp only [true_and, pi_apply, ENNReal.toReal_prod, Set.mem_ofPred_eq, hiff]
          ring
        rw [hsum_eq]
        have hcomp := pmfProb_compl qPMF {col : Fin (n / 2) → Bool | ∀ u ∈ Ij, col u = false}
        have hset : ({col : Fin (n / 2) → Bool | ∀ u ∈ Ij, col u = false})ᶜ =
            {col : Fin (n / 2) → Bool | ∃ u ∈ Ij, col u = true} := by
          ext col
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Bool.not_eq_false,
            exists_prop]
        rw [hset, prob_bernoulli_subset_all_false p2 hp2_Icc.1 hp2_Icc.2 Ij, hIj_card] at hcomp
        have hprob_eq : pmfProb qPMF {col | ∃ u ∈ Ij, col u = true} = 1 - (1 - p2) ^ t := by
          linarith
        have hbern : 1 - (t : ℝ) * p2 ≤ (1 - p2) ^ t := by
          have h1 := one_add_mul_le_pow (a := -p2) (by linarith [hp2_Icc.2]) t
          have h2 : 1 + -p2 = 1 - p2 := by ring
          rw [h2] at h1
          linarith
        have hprob_le : pmfProb qPMF {col | ∃ u ∈ Ij, col u = true} ≤ (t : ℝ) / (n : ℝ) := by
          rw [hprob_eq, hp2_eq]
          have h1 : 1 - (1 - 1 / (n : ℝ)) ^ t ≤ (t : ℝ) * (1 / (n : ℝ)) := by
            rw [← hp2_eq]; linarith
          have h2 : (t : ℝ) * (1 / (n : ℝ)) = (t : ℝ) / (n : ℝ) := by ring
          linarith
        have hlp_le1 : layerProb 2 α (Fin.last 2) ≤ 1 := by
          rw [layerProb_eq]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, Nat.cast_ofNat]
          linarith
        have hlp_nn : 0 ≤ layerProb 2 α (Fin.last 2) := by
          rw [layerProb_eq]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, Nat.cast_ofNat]
          linarith
        nlinarith [pmfProb_nonneg qPMF {col | ∃ u ∈ Ij, col u = true}]
      · intro r _ hr
        refine Finset.sum_eq_zero fun col _ ↦ ?_
        have hsc0 : sc (r, col) = 0 := by simp only [sc, hr, false_and, ↓reduceIte]
        rw [hsc0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hmean_le : ∑ cA : Fin n → ColA n, (μA cA).toReal * (∑ v : Fin n, sc (cA v)) ≤
        (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [pmfExpect_distA_sum hn1 α hα0 h2α1 sc]
      have h1 : (n : ℝ) * pmfExpect (colADist hn1 α hα0 h2α1) sc ≤ (n : ℝ) * ((t : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hmean1_le hn_pos.le
      have h2 : (n : ℝ) * ((t : ℝ) / (n : ℝ)) = (t : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
      linarith
    have hε : 0 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hmcd := hbd.pi_ge_mean_add (fun _ : Fin n ↦ colADist hn1 α hα0 h2α1) hε
    rw [← pmfProb_eq_toOuterMeasure] at hmcd
    have hsub : E2j j ⊆ {cA : Fin n → ColA n |
        (∑ y, (μA y).toReal * ∑ v : Fin n, sc (y v)) + (n : ℝ) ^ (3 / 4 : ℝ) ≤
          ∑ v : Fin n, sc (cA v)} := by
      intro cA hcA
      have hcard : (∑ v : Fin n, sc (cA v)) =
          ((Finset.univ.filter fun v : Fin n ↦
            (cA v).1 = Fin.last 2 ∧ ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true).card : ℝ) := by
        dsimp only [sc]; rw [Finset.sum_boole]
      simp only [Set.mem_ofPred_eq, hcard]
      exact le_of_lt (by linarith [show 2 * (n : ℝ) ^ (3 / 4 : ℝ) <
        ((Finset.univ.filter fun v : Fin n ↦
          (cA v).1 = Fin.last 2 ∧ ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true).card : ℝ)
        from hcA])
    refine (pmfProb_mono μA hsub).trans (hmcd.trans (le_of_eq (congrArg Real.exp ?_)))
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hrp : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      norm_num
    calc
      -2 * ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (n : ℝ)
          = -2 * (((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (n : ℝ)) := by ring
      _ = -2 * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [hrp]
  -- Bound `Pr[E3vj (v, j)]` for each `(v, j) : Fin n × Fin g`.
  have hE3vj : ∀ p : Fin n × Fin g,
      pmfProb μA (E3vj p) ≤ Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
    rintro ⟨v, j⟩
    let Ij : Finset (Fin (n / 2)) := Finset.univ.image (groupIdx hgt j)
    have hIj_card : Ij.card = t := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ h; ext; have := congrArg Fin.val h; dsimp only [groupIdx] at this; omega
    let ind : ColA n → ℝ := fun c ↦
      if c.1.1 < 2 ∧ ∀ i : Fin t, c.2 (groupIdx hgt j i) = false then 1 else 0
    have hmarg : pmfProb μA (E3vj (v, j)) = pmfExpect (colADist hn1 α hα0 h2α1) ind := by
      rw [pmfProb_eq_expect]
      have hprod := pmfExpect_pi_prod (fun _ : Fin n ↦ colADist hn1 α hα0 h2α1)
        (fun w c ↦ if w = v then ind c else (1 : ℝ))
      have hL : (fun cA : Fin n → ColA n ↦
          if cA ∈ E3vj (v, j) then (1 : ℝ) else 0) =
          fun cA ↦ ∏ w : Fin n, if w = v then ind (cA w) else (1 : ℝ) := by
        funext cA; simp [E3vj, ind]
      have hR : ∏ w : Fin n, pmfExpect (colADist hn1 α hα0 h2α1)
          (fun c ↦ if w = v then ind c else (1 : ℝ)) =
          pmfExpect (colADist hn1 α hα0 h2α1) ind := by
        rw [Finset.prod_eq_single v]
        · simp
        · intro w _ hw; simp [hw, pmfExpect_const]
        · intro hnot; exact absurd (Finset.mem_univ v) hnot
      change pmfExpect (pi fun _ : Fin n ↦ colADist hn1 α hα0 h2α1) _ = _
      rw [hL, hprod, hR]
    rw [hmarg, pmfExpect_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hiff_Ij : ∀ col : Fin (n / 2) → Bool,
        (∀ i : Fin t, col (groupIdx hgt j i) = false) ↔ (∀ u ∈ Ij, col u = false) := fun col ↦ by
      constructor
      · intro h u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact h i
      · intro h i; exact h _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    -- Layer 0: edge prob = 1, so `(1 - 1)^t = 0`.
    have h0 : ∑ col : Fin (n / 2) → Bool,
        (colADist hn1 α hα0 h2α1 (0, col)).toReal * ind (0, col) = 0 := by
      have hp0 : layerEdgeProb n 2 (0 : Fin 3) = 1 := by
        rw [layerEdgeProb_eq]; simp
      have hsum : ∑ col : Fin (n / 2) → Bool,
          (colADist hn1 α hα0 h2α1 (0, col)).toReal * ind (0, col) =
          layerProb 2 α 0 * (1 - layerEdgeProb n 2 (0 : Fin 3)) ^ t := by
        have hIcc := layerEdgeProb_mem_Icc (k := 2) hn1 (0 : Fin 3)
        rw [← hIj_card, ← prob_bernoulli_subset_all_false _ hIcc.1 hIcc.2 Ij,
          pmfProb_eq_expect, pmfExpect_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ ↦ ?_
        rw [colADist_toReal]
        simp only [ind, pi_apply, ENNReal.toReal_prod, Set.mem_ofPred_eq, hiff_Ij col]
        have h0lt : ((0 : Fin 3) : ℕ) < 2 := by decide
        simp only [h0lt, true_and]
        ring
      rw [hsum, hp0, sub_self, zero_pow (by omega : t ≠ 0), mul_zero]
    -- Layer 1: edge prob = `n^{-1/2}`, so prob = `α * (1 - n^{-1/2})^t ≤ exp(-t / n^{1/2})`.
    have h1 : ∑ col : Fin (n / 2) → Bool,
        (colADist hn1 α hα0 h2α1 (1, col)).toReal * ind (1, col) ≤
        Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
      have hp1 : layerEdgeProb n 2 (1 : Fin 3) = 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [layerEdgeProb_eq]
        have h1val : ((1 : Fin 3) : ℕ) = 1 := rfl
        rw [h1val, Nat.cast_one, Nat.cast_ofNat, one_div, one_div]
      have hIcc := layerEdgeProb_mem_Icc (k := 2) hn1 (1 : Fin 3)
      have hsum : ∑ col : Fin (n / 2) → Bool,
          (colADist hn1 α hα0 h2α1 (1, col)).toReal * ind (1, col) =
          layerProb 2 α 1 * (1 - layerEdgeProb n 2 (1 : Fin 3)) ^ t := by
        rw [← hIj_card, ← prob_bernoulli_subset_all_false _ hIcc.1 hIcc.2 Ij,
          pmfProb_eq_expect, pmfExpect_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ ↦ ?_
        rw [colADist_toReal]
        simp only [ind, pi_apply, ENNReal.toReal_prod, Set.mem_ofPred_eq, hiff_Ij col]
        have h1lt : ((1 : Fin 3) : ℕ) < 2 := by decide
        simp only [h1lt, true_and]
        ring
      rw [hsum]
      have hlp1 : layerProb 2 α 1 = α := by rw [layerProb_eq]; norm_num
      rw [hlp1, hp1]
      have hp1_le1 : 1 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by rw [← hp1]; exact hIcc.2
      have hexp1 : 1 - 1 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ Real.exp (-(1 / (n : ℝ) ^ (1 / 2 : ℝ))) := by
        linarith [Real.add_one_le_exp (-(1 / (n : ℝ) ^ (1 / 2 : ℝ)))]
      have hnn : 0 ≤ 1 - 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
      have hpow : (1 - 1 / (n : ℝ) ^ (1 / 2 : ℝ)) ^ t ≤
          Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
        calc
          (1 - 1 / (n : ℝ) ^ (1 / 2 : ℝ)) ^ t
              ≤ (Real.exp (-(1 / (n : ℝ) ^ (1 / 2 : ℝ)))) ^ t :=
                pow_le_pow_left₀ hnn hexp1 t
          _ = Real.exp ((t : ℝ) * (-(1 / (n : ℝ) ^ (1 / 2 : ℝ)))) :=
                (Real.exp_nat_mul _ t).symm
          _ = Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by congr 1; ring
      exact (mul_le_of_le_one_left (pow_nonneg hnn t) (by linarith)).trans hpow
    -- Layer 2: `ind (2, col) = 0`.
    have h2 : ∑ col : Fin (n / 2) → Bool,
        (colADist hn1 α hα0 h2α1 (2, col)).toReal * ind (2, col) = 0 := by
      refine Finset.sum_eq_zero fun col _ ↦ ?_
      have hind0 : ind (2, col) = 0 := by
        dsimp only [ind]
        simp only [Fin.val_two, lt_self_iff_false, false_and, ↓reduceIte]
      rw [hind0, mul_zero]
    linarith
  -- Bound `Pr[E4]` via McDiarmid.
  have hE4 : pmfProb μA E4 ≤ Real.exp (-(n : ℝ) / 32) := by
    let sc : ColA n → ℝ := fun c ↦
      if c.1 = Fin.last 2 ∧ ∀ uA : Fin (n / 2), c.2 uA = false then 1 else 0
    have hbd : HasBoundedDifferences (fun cA : Fin n → ColA n ↦ ∑ v : Fin n, sc (cA v))
        (fun _ ↦ 1) :=
      hasBoundedDifferences_sum fun _ a b ↦ by dsimp only [sc]; split_ifs <;> norm_num
    have hmean1_ge : (3 / 8 : ℝ) ≤ pmfExpect (colADist hn1 α hα0 h2α1) sc := by
      rw [pmfExpect_eq_sum, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (Fin.last 2)]
      · set p2 := layerEdgeProb n 2 (Fin.last 2)
        have hp2_eq : p2 = 1 / (n : ℝ) := by
          rw [show p2 = layerEdgeProb n 2 (Fin.last 2) from rfl,
            layerEdgeProb_last (by omega : 1 ≤ 2), one_div]
        have hp2_Icc := layerEdgeProb_mem_Icc (k := 2) hn1 (Fin.last 2)
        have hsum_eq : ∑ col : Fin (n / 2) → Bool,
            (colADist hn1 α hα0 h2α1 (Fin.last 2, col)).toReal * sc (Fin.last 2, col) =
            layerProb 2 α (Fin.last 2) * (1 - p2) ^ (n / 2) := by
          have hall := prob_bernoulli_subset_all_false p2 hp2_Icc.1 hp2_Icc.2
            (Finset.univ : Finset (Fin (n / 2)))
          simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, forall_const] at hall
          rw [← hall, pmfProb_eq_expect, pmfExpect_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ ↦ ?_
          rw [colADist_toReal]
          simp only [sc, true_and, pi_apply, ENNReal.toReal_prod, Set.mem_ofPred_eq]
          ring
        rw [hsum_eq, hp2_eq]
        have hp2_le1 : 1 / (n : ℝ) ≤ 1 := by rw [← hp2_eq]; exact hp2_Icc.2
        have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ (n / 2) := by
          have h1 := one_add_mul_le_pow (a := -(1 / (n : ℝ))) (by linarith) (n / 2)
          have hsub_eq : 1 + -(1 / (n : ℝ)) = 1 - 1 / (n : ℝ) := by ring
          rw [hsub_eq] at h1
          have hdiv_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
            have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
            linarith
          have hmul : ((n / 2 : ℕ) : ℝ) * (1 / (n : ℝ)) ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ hn_pos]; linarith
          linarith
        have hlp_ge : (3 / 4 : ℝ) ≤ layerProb 2 α (Fin.last 2) := by
          rw [layerProb_eq]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, Nat.cast_ofNat]
          linarith
        nlinarith
      · intro r _ hr
        refine Finset.sum_eq_zero fun col _ ↦ ?_
        have hsc0 : sc (r, col) = 0 := by simp only [sc, hr, false_and, ↓reduceIte]
        rw [hsc0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hmean_ge : (3 / 8 : ℝ) * (n : ℝ) ≤
        ∑ cA : Fin n → ColA n, (μA cA).toReal * (∑ v : Fin n, sc (cA v)) := by
      rw [pmfExpect_distA_sum hn1 α hα0 h2α1 sc]
      nlinarith
    have hε : 0 ≤ (n : ℝ) / 8 := by positivity
    have hmcd := hbd.pi_le_mean_sub (fun _ : Fin n ↦ colADist hn1 α hα0 h2α1) hε
    rw [← pmfProb_eq_toOuterMeasure] at hmcd
    have hsub : E4 ⊆ {cA : Fin n → ColA n |
        ∑ v : Fin n, sc (cA v) ≤
          (∑ y, (μA y).toReal * ∑ v : Fin n, sc (y v)) - (n : ℝ) / 8} := by
      intro cA hcA
      have hcard : (∑ v : Fin n, sc (cA v)) =
          ((Finset.univ.filter fun v : Fin n ↦
            (cA v).1 = Fin.last 2 ∧ ∀ uA : Fin (n / 2), (cA v).2 uA = false).card : ℝ) := by
        dsimp only [sc]; rw [Finset.sum_boole]
      simp only [Set.mem_ofPred_eq, hcard]
      exact le_of_lt (by linarith [show ((Finset.univ.filter fun v : Fin n ↦
        (cA v).1 = Fin.last 2 ∧ ∀ uA : Fin (n / 2), (cA v).2 uA = false).card : ℝ) < (n : ℝ) / 4
        from hcA])
    refine (pmfProb_mono μA hsub).trans (hmcd.trans (le_of_eq (congrArg Real.exp ?_)))
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn_pos.ne']
    ring
  -- Union bound over `E1`, `⋃ j, E2j j`, `⋃ (v, j), E3vj (v, j)`, and `E4`.
  have hcover : {cA : Fin n → ColA n | ¬ GoodA a₀ hgt cA} ⊆
      E1 ∪ (⋃ j : Fin g, E2j j) ∪ (⋃ p : Fin n × Fin g, E3vj p) ∪ E4 := by
    intro cA hnot
    by_contra hmem
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hmem
    rcases hmem with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    apply hnot
    refine ⟨not_lt.mp h1, fun j ↦ not_lt.mp (h2 j), fun v hv j ↦ ?_, not_lt.mp h4⟩
    by_contra hno
    push Not at hno
    exact h3 (v, j) ⟨hv, fun i ↦ Bool.eq_false_iff.mpr (hno i)⟩
  have hU2 : pmfProb μA (⋃ j : Fin g, E2j j) ≤ (g : ℝ) * Real.exp (-2 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
    calc
      pmfProb μA (⋃ j : Fin g, E2j j)
          ≤ ∑ j : Fin g, pmfProb μA (E2j j) := pmfProb_iUnion_le μA E2j
      _ ≤ ∑ _j : Fin g, Real.exp (-2 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ hE2j j
      _ = (g : ℝ) * Real.exp (-2 * (n : ℝ) ^ (1 / 2 : ℝ)) := by simp
  have hU3 : pmfProb μA (⋃ p : Fin n × Fin g, E3vj p) ≤
      (n : ℝ) * (g : ℝ) * Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
    calc
      pmfProb μA (⋃ p : Fin n × Fin g, E3vj p)
          ≤ ∑ p : Fin n × Fin g, pmfProb μA (E3vj p) := pmfProb_iUnion_le μA E3vj
      _ ≤ ∑ _p : Fin n × Fin g, Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun p _ ↦ hE3vj p
      _ = (n : ℝ) * (g : ℝ) * Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
            simp [Fintype.card_prod, Nat.cast_mul]
  have hu1 := pmfProb_union_le μA (E1 ∪ (⋃ j : Fin g, E2j j) ∪ (⋃ p : Fin n × Fin g, E3vj p)) E4
  have hu2 := pmfProb_union_le μA (E1 ∪ (⋃ j : Fin g, E2j j)) (⋃ p : Fin n × Fin g, E3vj p)
  have hu3 := pmfProb_union_le μA E1 (⋃ j : Fin g, E2j j)
  linarith [pmfProb_mono μA hcover]

/-! ### Stage-1 accepted set `acceptedSetA` -/

/-- Accepted set `S` as a pure function of `(cA, ω₁)` (independent of `L_B` edges). -/
def acceptedSetA {n g t ℓ : ℕ} (hgt : g * t ≤ n / 2) (cA : Fin n → ColA n)
    (ω₁ : Fin g → Fin ℓ → Fin n) : Finset (Fin n) :=
  Finset.univ.biUnion fun j : Fin g ↦
    if ∀ i : Fin t, ∀ v ∈ groupTargetSet ω₁ j, (cA v).2 (groupIdx hgt j i) = false
    then groupTargetSet ω₁ j
    else ∅

/-- `acceptedSetGraph` on an assembled configuration equals `acceptedSetA`. -/
theorem acceptedSetGraph_assembleCfg {n g t ℓ : ℕ} (hgt : g * t ≤ n / 2)
    (cA : Fin n → ColA n) (rB : Fin (n - n / 2) → Fin n → Bool) (ω₁ : Fin g → Fin ℓ → Fin n) :
    acceptedSetGraph hgt (assembleCfg cA rB).graph ω₁ = acceptedSetA hgt cA ω₁ := by
  classical
  unfold acceptedSetGraph acceptedSetA
  refine Finset.biUnion_congr rfl fun j _ ↦ ?_
  have hiff : (∀ i : Fin t, ∀ v ∈ groupTargetSet ω₁ j,
      (assembleCfg cA rB).graph (groupVertex hgt j i, v) = false) ↔
      (∀ i : Fin t, ∀ v ∈ groupTargetSet ω₁ j, (cA v).2 (groupIdx hgt j i) = false) := by
    refine forall_congr' fun i ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
    have hlt : (groupVertex hgt j i).1 < n / 2 := (groupIdx hgt j i).isLt
    simp only [LayeredConfig.graph_apply, assembleCfg, hlt, ↓reduceDIte]
    rfl
  simp only [hiff]

/-- Under `GoodA`, every vertex in `acceptedSetA` lies in layer `T₂ = Fin.last 2`, and
`|acceptedSetA| ≤ g * ℓ`. -/
theorem acceptedSetA_subset_T2_and_card_le {n g t ℓ : ℕ} {a₀ : ℝ} (hgt : g * t ≤ n / 2)
    {cA : Fin n → ColA n} (hGood : GoodA a₀ hgt cA) (ω₁ : Fin g → Fin ℓ → Fin n) :
    (∀ v ∈ acceptedSetA hgt cA ω₁, (cA v).1 = Fin.last 2) ∧
    (acceptedSetA hgt cA ω₁).card ≤ g * ℓ := by
  classical
  constructor
  · intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    split_ifs at hvj with hacc
    · by_contra hne
      have hlt : (cA v).1.1 < 2 := by
        have := (cA v).1.isLt
        have : (cA v).1.1 ≠ 2 := fun h ↦ hne (Fin.ext h)
        omega
      obtain ⟨i, hi⟩ := hGood.2.2.1 v hlt j
      have hfalse := hacc i v hvj
      rw [hi] at hfalse
      exact Bool.noConfusion hfalse
    · exact absurd hvj (Finset.notMem_empty v)
  · calc
      (acceptedSetA hgt cA ω₁).card
          ≤ ∑ j : Fin g, (if ∀ i : Fin t, ∀ v ∈ groupTargetSet ω₁ j,
              (cA v).2 (groupIdx hgt j i) = false
              then groupTargetSet ω₁ j else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin g, ℓ := Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · exact Finset.card_image_le.trans (by simp)
            · simp
      _ = g * ℓ := by simp

/-- Unfolding equation for `groupTargetSet`. -/
theorem groupTargetSet_eq {n g ℓ : ℕ} (ω₁ : Fin g → Fin ℓ → Fin n) (j : Fin g) :
    groupTargetSet ω₁ j = Finset.univ.image (ω₁ j) := by rfl

/-- Unfolding equation for `distR1`. -/
theorem distR1_eq {n g ℓ : ℕ} (hn : 1 ≤ n) [Nonempty (Fin n)] :
    distR1 n g ℓ hn = pi fun _ : Fin g ↦ pi fun _ : Fin ℓ ↦ uniformOfFintype (Fin n) := by
  unfold distR1; congr

/-- Unfolding equation for `distR2Perm`. -/
theorem distR2Perm_eq (n : ℕ) :
    distR2Perm n = pi fun _ : Fin (n - n / 2) ↦ uniformOfFintype (Equiv.Perm (Fin n)) := by rfl

/-- Unfolding equation for `twoRoundDist`. -/
theorem twoRoundDist_eq (n g ℓ : ℕ) (hn : 1 ≤ n) :
    twoRoundDist n g ℓ hn = (distR1 n g ℓ hn).bind fun ω₁ ↦ (distR2Perm n).map fun ω₂ ↦ (ω₁, ω₂) :=
  by rfl

/-- Distribution field of `twoRoundRecoveryAlg`. -/
theorem twoRoundRecoveryAlg_dist {n g t ℓ : ℕ} (hn : 1 ≤ n) (hgt : g * t ≤ n / 2) :
    (twoRoundRecoveryAlg (ℓ := ℓ) hn hgt).dist = twoRoundDist n g ℓ hn := by rfl

/-- Algorithm field of `twoRoundRecoveryAlg`. -/
theorem twoRoundRecoveryAlg_alg {n g t ℓ : ℕ} (hn : 1 ≤ n) (hgt : g * t ≤ n / 2)
    (ω : TwoRoundTape n g ℓ) :
    (twoRoundRecoveryAlg (ℓ := ℓ) hn hgt).alg ω = twoRoundRecoveryDet hgt ω := by rfl

/-- Unfolding equation for `rowBDist`. -/
theorem rowBDist_eq {n : ℕ} (hn : 1 ≤ n) (cA : Fin n → ColA n) :
    rowBDist hn cA =
      pi fun v : Fin n ↦
        bernoulliPMF (layerEdgeProb n 2 (cA v).1)
          (layerEdgeProb_mem_Icc (k := 2) hn (cA v).1).1
          (layerEdgeProb_mem_Icc (k := 2) hn (cA v).1).2 := by rfl

/-- Unfolding equation for `distB`. -/
theorem distB_eq {n : ℕ} (hn : 1 ≤ n) (cA : Fin n → ColA n) :
    distB hn cA = pi fun _ : Fin (n - n / 2) ↦ rowBDist hn cA := by rfl

/-- Graph adjacency of `assembleCfg cA rB` on `L_B` vertices. -/
theorem assembleCfg_graph_LB {n : ℕ} (cA : Fin n → ColA n)
    (rB : Fin (n - n / 2) → Fin n → Bool) (idx : Fin (n - n / 2)) (v : Fin n) :
    (assembleCfg cA rB).graph (⟨n / 2 + idx.1, by omega⟩, v) = rB idx v := by
  have hnot : ¬ (n / 2 + idx.1 < n / 2) := by omega
  simp only [LayeredConfig.graph_apply, assembleCfg, hnot, ↓reduceDIte]
  exact congrArg (fun x ↦ rB x v) (Fin.ext (by dsimp only; omega))

/-- Unfolding equivalence for `GoodA`. -/
theorem GoodA_iff {n g t : ℕ} (a₀ : ℝ) (hgt : g * t ≤ n / 2) (cA : Fin n → ColA n) :
    GoodA a₀ hgt cA ↔
      (((Finset.univ.filter fun v : Fin n ↦ (cA v).1.1 < 2).card : ℝ) ≤
          4 * a₀ * (n : ℝ) ^ (3 / 4 : ℝ)) ∧
      (∀ j : Fin g,
        (((Finset.univ.filter fun v : Fin n ↦
            (cA v).1 = Fin.last 2 ∧ ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true).card : ℝ) ≤
          2 * (n : ℝ) ^ (3 / 4 : ℝ))) ∧
      (∀ v : Fin n, (cA v).1.1 < 2 →
        ∀ j : Fin g, ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true) ∧
      ((n : ℝ) / 4 ≤
        ((Finset.univ.filter fun v : Fin n ↦
          (cA v).1 = Fin.last 2 ∧ ∀ uA : Fin (n / 2), (cA v).2 uA = false).card : ℝ)) := by
  exact Iff.rfl

/-- Unfolding equation for `acceptedSetA`. -/
theorem acceptedSetA_eq {n g t ℓ : ℕ} (hgt : g * t ≤ n / 2) (cA : Fin n → ColA n)
    (ω₁ : Fin g → Fin ℓ → Fin n) :
    acceptedSetA hgt cA ω₁ =
      Finset.univ.biUnion fun j : Fin g ↦
        if ∀ i : Fin t, ∀ v ∈ groupTargetSet ω₁ j, (cA v).2 (groupIdx hgt j i) = false
        then groupTargetSet ω₁ j
        else ∅ := by rfl

/-- Evaluation lemma for `assembleCfgEquiv`. -/
theorem assembleCfgEquiv_apply {n : ℕ}
    (p : (Fin n → ColA n) × (Fin (n - n / 2) → Fin n → Bool)) :
    assembleCfgEquiv n p = assembleCfg p.1 p.2 := by rfl

end Papers.arxiv_2610_18777
