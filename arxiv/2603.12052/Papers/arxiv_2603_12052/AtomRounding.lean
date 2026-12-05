module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.AtomExpansion
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 5.2: Randomized Atom Rounding and Cost Bounds

This file formalizes the randomized rounding procedure and cost/ratio analysis of Section 5 and
Appendix B.2–B.4 of Lolck, Thorup, and Yan (`arXiv:2603.12052`):
- Randomized rounding `atomRoundFromPMFOn`, `atomRoundPMFOn`, `atomRoundPMF`, `atomStepWorkOn`;
- **Lemma `lem:C-minus-K`** (`expected_atom_round_sdiff_le`);
- **Lemma `lem:atom-our-cost`** (`atom_our_cost_le`);
- **Lemma `lem:atom-opt-cost`** (`atom_opt_cost_ge`);
- **Equation `eqn:atom-ratio-1a`** (`atom_ratio_1`), counterexample to the literal pointwise `7/2`
  ratio in `eqn:atom-ratio-2a` (`counterexample_atom_ratio_2a_seven_halves`), and the sharp
  pointwise repair (`atom_ratio_2_repaired`);
- **Theorem 4 (`thm:pivot-with-good-cluster`)** (`pivot_with_good_cluster_on`,
  `pivot_with_good_cluster`) proved with the exact literal paper ratio
  `2 + 7 ε' (1 + 2 ε') / (2 (1 - 2 ε')^2)` for all `0 ≤ ε' < 1/6`.
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

section RandomizedRoundingAndCosts

variable {V : Type*} [DecidableEq V]

/-- Clamped Bernoulli `PMF Bool` with parameter `max 0 (min 1 p)`, constructed directly via
`PMF.ofFintype` to avoid deprecated `PMF.bernoulli`. -/
private noncomputable def bernoulliPMF (p : ℝ) : PMF Bool :=
  let q : ℝ := max 0 (min 1 p)
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    have hq0 : 0 ≤ q := le_max_left _ _
    have hq1 : q ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (by linarith)]
    norm_num)

private lemma bernoulliPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p true).toReal = p := by
  unfold bernoulliPMF
  simp only [PMF.ofFintype_apply, ↓reduceIte]
  have hq : max 0 (min 1 p) = p :=
    (max_eq_right (le_min (by norm_num) hp0)).trans (min_eq_right hp1)
  rw [hq, ENNReal.toReal_ofReal hp0]

private lemma bernoulliPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p false).toReal = 1 - p := by
  unfold bernoulliPMF
  simp only [PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
  have hq : max 0 (min 1 p) = p :=
    (max_eq_right (le_min (by norm_num) hp0)).trans (min_eq_right hp1)
  rw [hq, ENNReal.toReal_ofReal (by linarith)]

/-- Per-vertex inclusion `PMF Bool` for rounding around an expanded atom `K' ⊆ S`. -/
private noncomputable def atomVertexPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (S K' : Finset V) (v : V) : PMF Bool :=
  if v ∈ K' then PMF.pure true
  else if v ∈ S then bernoulliPMF (atomIncludeProbOn G S K' v)
  else PMF.pure false

/-- Effective inclusion probability of vertex `v` in the rounded cluster around `K'`. -/
noncomputable def atomEffProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (S K' : Finset V) (v : V) : ℝ :=
  if v ∈ K' then 1 else if v ∈ S then atomIncludeProbOn G S K' v else 0

theorem atomEffProb_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} {v : V} (hv : v ∈ K') :
    atomEffProb G S K' v = 1 := by
  simp [atomEffProb, hv]

theorem atomEffProb_of_mem_sdiff (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} {v : V} (hv : v ∈ S \ K') :
    atomEffProb G S K' v = atomIncludeProbOn G S K' v := by
  obtain ⟨hvS, hvK'⟩ := Finset.mem_sdiff.mp hv
  simp [atomEffProb, hvS, hvK']

private lemma atomVertexPMF_true_toReal (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} (hKne : K'.Nonempty) (v : V) :
    (atomVertexPMF G S K' v true).toReal = atomEffProb G S K' v := by
  unfold atomVertexPMF atomEffProb
  split_ifs with h1 h2
  · simp
  · exact bernoulliPMF_true (atomIncludeProbOn_nonneg G S K' v)
      (atomIncludeProbOn_le_one G S hKne v)
  · simp

private lemma atomVertexPMF_false_toReal (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} (hKne : K'.Nonempty) (v : V) :
    (atomVertexPMF G S K' v false).toReal = 1 - atomEffProb G S K' v := by
  unfold atomVertexPMF atomEffProb
  split_ifs with h1 h2
  · simp
  · exact bernoulliPMF_false (atomIncludeProbOn_nonneg G S K' v)
      (atomIncludeProbOn_le_one G S hKne v)
  · simp

variable [Fintype V]

/-- Randomized rounding `PMF (Finset V)` given an already-expanded atom `K' ⊆ S`:
includes every `v ∈ K'` deterministically and each `v ∈ S \ K'` independently with probability
`p_v = β_v / (1 + α_v)` (L711). -/
noncomputable def atomRoundFromPMFOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S K' : Finset V) : PMF (Finset V) :=
  (Cslib.Probability.PMF.pi (atomVertexPMF G S K')).map fun f ↦ S.filter (fun v ↦ f v = true)

/-- **Section 5 full atom-rounding step `PMF (Finset V)`**: first expands `K` via `expandAtomOn`
and then performs independent randomized rounding via `atomRoundFromPMFOn`. -/
noncomputable def atomRoundPMFOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε' : ℝ) (K : Finset V) : PMF (Finset V) :=
  atomRoundFromPMFOn G S (expandAtomOn G S ε' K)

/-- Full-graph Section 5 atom-rounding distribution. -/
noncomputable def atomRoundPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε' : ℝ) (K : Finset V) : PMF (Finset V) :=
  atomRoundPMFOn G Finset.univ ε' K

/-- Work model for constructing `C` from `K` in Section 5 (L200, L762): proportional to the sum of
closed degrees of vertices in the expanded atom `K' ⊆ C`. -/
noncomputable def atomStepWorkOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε' : ℝ) (K : Finset V) : ℕ :=
  ∑ v ∈ expandAtomOn G S ε' K, closedDegreeOn G S v

/-- Expected algorithm step cost `E[ALG_t]` of `atomRoundPMFOn`. -/
@[expose] noncomputable def expectedAtomAlgCostOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε' : ℝ) (K : Finset V) : ℝ :=
  ∑ C : Finset V, (atomRoundPMFOn G S ε' K C).toReal * (stepAlgCostOn G S C : ℝ)

/-- Expected optimal cost decrease `E[OPT_t]` of `atomRoundPMFOn`. -/
@[expose] noncomputable def expectedAtomOptDecrOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε' : ℝ) (K : Finset V) : ℝ :=
  ∑ C : Finset V, (atomRoundPMFOn G S ε' K C).toReal * (stepOptDecrOn G S C : ℝ)

theorem expectedAtomAlgCostOn_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε' : ℝ) (K : Finset V) :
    expectedAtomAlgCostOn G S ε' K =
      ∑ C : Finset V, (atomRoundFromPMFOn G S (expandAtomOn G S ε' K) C).toReal *
        (stepAlgCostOn G S C : ℝ) := by
  rfl

theorem expectedAtomOptDecrOn_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε' : ℝ) (K : Finset V) :
    expectedAtomOptDecrOn G S ε' K =
      ∑ C : Finset V, (atomRoundFromPMFOn G S (expandAtomOn G S ε' K) C).toReal *
        (stepOptDecrOn G S C : ℝ) := by
  rfl

theorem atomRoundPMF_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε' : ℝ) (K : Finset V) :
    atomRoundPMF G ε' K = atomRoundPMFOn G Finset.univ ε' K := by
  rfl

/-- Every cluster `C` in the support of `atomRoundFromPMFOn G S K'` satisfies `K' ⊆ C ⊆ S`. -/
theorem atomRoundFromPMFOn_support (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} (hK'S : K' ⊆ S) {C : Finset V}
    (hC : C ∈ (atomRoundFromPMFOn G S K').support) : K' ⊆ C ∧ C ⊆ S := by
  unfold atomRoundFromPMFOn at hC
  rw [PMF.mem_support_map_iff] at hC
  obtain ⟨f, hf, rfl⟩ := hC
  rw [Cslib.Probability.PMF.mem_support_pi_iff] at hf
  refine ⟨fun v hv ↦ Finset.mem_filter.mpr ⟨hK'S hv, ?_⟩, Finset.filter_subset _ _⟩
  have hfv := hf v
  unfold atomVertexPMF at hfv
  simp only [hv, ↓reduceIte, PMF.mem_support_pure_iff] at hfv
  exact hfv

/-- Every cluster `C` in the support of `atomRoundPMFOn G S ε' K` satisfies `K ⊆ C ∧ C ⊆ S`. -/
theorem atomRoundPMFOn_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K : Finset V} (hKS : K ⊆ S) (hKne : K.Nonempty)
    {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε' : ε' < 1 / 6) (hgood : IsGoodClusterOn G S ε' K)
    {C : Finset V} (hC : C ∈ (atomRoundPMFOn G S ε' K).support) :
    K ⊆ C ∧ C ⊆ S := by
  obtain ⟨P, hopt, _⟩ := exists_isOptimalClusteringOn G S
  obtain ⟨hKK', hK'S, _, _, _⟩ := atom_expansion_spec G hKS hKne hε'0 hε' hgood hopt
  obtain ⟨hK'C, hCS⟩ := atomRoundFromPMFOn_support G hK'S hC
  exact ⟨hKK'.trans hK'C, hCS⟩

/-- Every cluster `C` in the support of `atomRoundPMFOn G S ε' K` satisfies `K ⊆ K' ⊆ C ⊆ S`, so
in particular `C.Nonempty` and `atomStepWorkOn G S ε' K ≤ ∑ v ∈ C, closedDegreeOn G S v`. -/
theorem atomRoundPMFOn_valid (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K : Finset V} (hKS : K ⊆ S) (hKne : K.Nonempty)
    {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε' : ε' < 1 / 6) (hgood : IsGoodClusterOn G S ε' K)
    {C : Finset V} (hC : C ∈ (atomRoundPMFOn G S ε' K).support) :
    C.Nonempty ∧ C ⊆ S ∧ atomStepWorkOn G S ε' K ≤ ∑ v ∈ C, closedDegreeOn G S v := by
  obtain ⟨P, hopt, _⟩ := exists_isOptimalClusteringOn G S
  obtain ⟨hKK', hK'S, _, _, _⟩ := atom_expansion_spec G hKS hKne hε'0 hε' hgood hopt
  obtain ⟨hK'C, hCS⟩ := atomRoundFromPMFOn_support G hK'S hC
  exact ⟨hKne.mono (hKK'.trans hK'C), hCS, Finset.sum_le_sum_of_subset hK'C⟩

private lemma pmf_bool_sum_toReal (p : PMF Bool) : ∑ b : Bool, (p b).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, ← ENNReal.toReal_sum (fun b _ ↦ PMF.apply_ne_top p b)] at *
  rw [h, ENNReal.toReal_one]

/-- Single-coordinate expectation under a product `PMF` on `V → Bool`. -/
private lemma sum_pi_mul_single (q : V → PMF Bool) (u : V) (g : Bool → ℝ) :
    ∑ f : V → Bool, (Cslib.Probability.PMF.pi q f).toReal * g (f u) =
      ∑ b : Bool, (q u b).toReal * g b := by
  let h : V → Bool → ℝ := fun w b ↦ (q w b).toReal * (if w = u then g b else 1)
  have hprod : ∀ f : V → Bool,
      (Cslib.Probability.PMF.pi q f).toReal * g (f u) = ∏ w : V, h w (f w) := by
    intro f
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single u]
    · simp
    · intro w _ hwu; simp [hwu]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single u]
  · simp [h]
  · intro w _ hwu
    simp only [h, hwu, ↓reduceIte, mul_one, pmf_bool_sum_toReal]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Pair-coordinate expectation under a product `PMF` on `V → Bool` for `u ≠ v`. -/
private lemma sum_pi_mul_pair (q : V → PMF Bool) {u v : V} (huv : u ≠ v) (g₁ g₂ : Bool → ℝ) :
    ∑ f : V → Bool, (Cslib.Probability.PMF.pi q f).toReal * (g₁ (f u) * g₂ (f v)) =
      (∑ b₁ : Bool, (q u b₁).toReal * g₁ b₁) * (∑ b₂ : Bool, (q v b₂).toReal * g₂ b₂) := by
  let h : V → Bool → ℝ := fun w b ↦
    (q w b).toReal * (if w = u then g₁ b else if w = v then g₂ b else 1)
  have hprod : ∀ f : V → Bool,
      (Cslib.Probability.PMF.pi q f).toReal * (g₁ (f u) * g₂ (f v)) = ∏ w : V, h w (f w) := by
    intro f
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    congr 1
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_pair huv]; simp [huv.symm]
    · intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_pair huv]; simp [h, huv.symm]
  · intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp only [h, hw.1, hw.2, ↓reduceIte, mul_one, pmf_bool_sum_toReal]

omit [Fintype V] in
/-- Double-counting symmetry of cross-edges between `K'` and `S \ K'`. -/
theorem sum_beta_le_eps_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} (hK'S : K' ⊆ S) (hKne : K'.Nonempty) {ε' : ℝ}
    (hcross : ∑ u ∈ K', (#(closedNeighborOn G S u \ K') : ℝ) ≤ ε' * (#K' : ℝ) ^ 2) :
    ∑ v ∈ S \ K', betaParamOn G S K' v ≤ ε' * (#K' : ℝ) := by
  have hKpos : (0 : ℝ) < (#K' : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hKne)
  have hsymm : ∑ v ∈ S \ K', (#(closedNeighborOn G S v ∩ K') : ℝ) =
      ∑ u ∈ K', (#(closedNeighborOn G S u \ K') : ℝ) := by
    have hL : ∑ v ∈ S \ K', (#(closedNeighborOn G S v ∩ K') : ℝ) =
        ∑ v ∈ S \ K', ∑ u ∈ K', if u ∈ closedNeighborOn G S v then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_boole]
      have hs : K'.filter (· ∈ closedNeighborOn G S v) = closedNeighborOn G S v ∩ K' := by
        ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [hs]
    have hR : ∑ u ∈ K', (#(closedNeighborOn G S u \ K') : ℝ) =
        ∑ u ∈ K', ∑ v ∈ S \ K', if v ∈ closedNeighborOn G S u then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_boole]
      have hs : (S \ K').filter (· ∈ closedNeighborOn G S u) = closedNeighborOn G S u \ K' := by
        ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_closedNeighborOn]; tauto
      rw [hs]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [mem_closedNeighborOn_comm (Finset.mem_sdiff.mp hv).1 (hK'S hu)]
  have hsum_mul : (∑ v ∈ S \ K', betaParamOn G S K' v) * (#K' : ℝ) =
      ∑ v ∈ S \ K', (#(closedNeighborOn G S v ∩ K') : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ betaParamOn_mul_card G S hKne v
  have hle : (∑ v ∈ S \ K', betaParamOn G S K' v) * (#K' : ℝ) ≤ (ε' * (#K' : ℝ)) * (#K' : ℝ) := by
    rw [hsum_mul, hsymm]; linarith
  exact le_of_mul_le_mul_right hle hKpos

/-- **Lemma `lem:C-minus-K` (L713)**: For any `K' ⊆ S` with `∑_{u ∈ K'} |N_S(u) \ K'| ≤ ε' |K'|^2`,
the expected number of extra vertices `E[|C \ K'|]` added by randomized rounding is at most
`ε' |K'|`. -/
theorem expected_atom_round_sdiff_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} (hK'S : K' ⊆ S) (hKne : K'.Nonempty) {ε' : ℝ}
    (hcross : ∑ u ∈ K', (#(closedNeighborOn G S u \ K') : ℝ) ≤ ε' * (#K' : ℝ) ^ 2) :
    ∑ C : Finset V, (atomRoundFromPMFOn G S K' C).toReal * (#(C \ K') : ℝ) ≤
      ε' * (#K' : ℝ) := by
  unfold atomRoundFromPMFOn
  rw [Cslib.Probability.PMF.sum_map_mul]
  have hcard : ∀ f : V → Bool,
      (#((S.filter (fun v ↦ f v = true)) \ K') : ℝ) =
        ∑ v ∈ S \ K', if f v = true then (1 : ℝ) else 0 := by
    intro f
    rw [Finset.sum_boole]
    have hs : (S \ K').filter (fun v ↦ f v = true) = (S.filter fun v ↦ f v = true) \ K' := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [hs]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_eq : ∑ v ∈ S \ K',
      ∑ f : V → Bool, (Cslib.Probability.PMF.pi (atomVertexPMF G S K') f).toReal *
        (if f v = true then (1 : ℝ) else 0) =
      ∑ v ∈ S \ K', atomIncludeProbOn G S K' v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨hvS, hvK'⟩ := Finset.mem_sdiff.mp hv
    rw [sum_pi_mul_single (g := fun b ↦ if b = true then (1 : ℝ) else 0), Fintype.sum_bool]
    simp [atomVertexPMF_true_toReal G hKne v, atomEffProb, hvS, hvK']
  rw [hsum_eq]
  exact (Finset.sum_le_sum fun v _ ↦ atomIncludeProbOn_le_beta G S K' v).trans
    (sum_beta_le_eps_card G hK'S hKne hcross)

/-- Exact pairwise expectation formula for `2 * E[stepAlgCostOn G S C]` under
`atomRoundFromPMFOn G S K'`. -/
theorem two_mul_expected_alg_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} (hKne : K'.Nonempty) :
    2 * ∑ C : Finset V, (atomRoundFromPMFOn G S K' C).toReal * (stepAlgCostOn G S C : ℝ) =
      ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then
        if G.Adj u v then
          atomEffProb G S K' u * (1 - atomEffProb G S K' v) +
            (1 - atomEffProb G S K' u) * atomEffProb G S K' v
        else atomEffProb G S K' u * atomEffProb G S K' v
      else 0 := by
  unfold atomRoundFromPMFOn
  rw [Cslib.Probability.PMF.sum_map_mul, Finset.mul_sum]
  have hstep : ∀ f : V → Bool,
      (2 : ℝ) * (stepAlgCostOn G S (S.filter fun v ↦ f v = true) : ℝ) =
        ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then
          if G.Adj u v then
            (if f u = true then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0) +
              (if f u = false then (1 : ℝ) else 0) * (if f v = true then (1 : ℝ) else 0)
          else (if f u = true then (1 : ℝ) else 0) * (if f v = true then (1 : ℝ) else 0)
        else 0 := by
    intro f
    set C := S.filter fun v ↦ f v = true
    have hCS : C ⊆ S := Finset.filter_subset _ _
    have h2 : (2 : ℝ) * (stepAlgCostOn G S C : ℝ) =
        (∑ u ∈ C, (#(C \ closedNeighborOn G S u) : ℝ)) +
          2 * ∑ u ∈ C, (#(closedNeighborOn G S u \ C) : ℝ) := by
      exact_mod_cast two_mul_stepAlgCostOn G hCS
    rw [h2]
    have hnon : ∑ u ∈ C, (#(C \ closedNeighborOn G S u) : ℝ) =
        ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then
          if G.Adj u v then (0 : ℝ) else
            (if f u = true then (1 : ℝ) else 0) * (if f v = true then (1 : ℝ) else 0)
        else 0 := by
      have h1 : ∀ u ∈ C, (#(C \ closedNeighborOn G S u) : ℝ) =
          ∑ v ∈ S, if u ≠ v then if G.Adj u v then (0 : ℝ) else
            (if f u = true then (1 : ℝ) else 0) * (if f v = true then (1 : ℝ) else 0) else 0 := by
        intro u huC
        have hfu : f u = true := (Finset.mem_filter.mp huC).2
        have heq : ∑ v ∈ S, (if u ≠ v then if G.Adj u v then (0 : ℝ) else
            (if f u = true then (1 : ℝ) else 0) * (if f v = true then (1 : ℝ) else 0) else 0) =
            ∑ v ∈ S, if v ∈ C \ closedNeighborOn G S u then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun v hvS ↦ ?_
          by_cases huv : u = v
          · subst huv; simp [mem_closedNeighborOn_self hvS]
          · have hmem : v ∈ C \ closedNeighborOn G S u ↔ ¬ G.Adj u v ∧ f v = true := by
              simp only [C, Finset.mem_sdiff, Finset.mem_filter, mem_closedNeighborOn,
                hvS, true_and, Ne.symm huv, false_or]
              tauto
            by_cases hadj : G.Adj u v <;> by_cases hfv : f v = true <;>
              simp [huv, hmem, hadj, hfu, hfv]
        rw [heq, Finset.sum_boole]
        have hs : S.filter (· ∈ C \ closedNeighborOn G S u) = C \ closedNeighborOn G S u := by
          ext v; simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hCS h.1, h⟩⟩
        rw [hs]
      rw [Finset.sum_congr rfl h1]
      refine Finset.sum_subset hCS fun u huS huC ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      have hfu : f u ≠ true := fun h ↦ huC (Finset.mem_filter.mpr ⟨huS, h⟩)
      by_cases huv : u ≠ v <;> by_cases hadj : G.Adj u v <;> simp [huv, hadj, hfu]
    have hcross : ∑ u ∈ C, (#(closedNeighborOn G S u \ C) : ℝ) =
        ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then if G.Adj u v then
          (if f u = true then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
        else 0 else 0 := by
      have h1 : ∀ u ∈ C, (#(closedNeighborOn G S u \ C) : ℝ) =
          ∑ v ∈ S, if u ≠ v then if G.Adj u v then
            (if f u = true then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
          else 0 else 0 := by
        intro u huC
        have hfu : f u = true := (Finset.mem_filter.mp huC).2
        have heq : ∑ v ∈ S, (if u ≠ v then if G.Adj u v then
            (if f u = true then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
            else 0 else 0) =
            ∑ v ∈ S, if v ∈ closedNeighborOn G S u \ C then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun v hvS ↦ ?_
          by_cases huv : u = v
          · subst huv; simp [huC]
          · have hmem : v ∈ closedNeighborOn G S u \ C ↔ G.Adj u v ∧ f v = false := by
              simp only [C, Finset.mem_sdiff, Finset.mem_filter, mem_closedNeighborOn,
                hvS, true_and, Ne.symm huv, false_or]
              cases f v <;> simp
            by_cases hadj : G.Adj u v <;> cases hfv : f v <;>
              simp [huv, hmem, hadj, hfu, hfv]
        rw [heq, Finset.sum_boole]
        have hs : S.filter (· ∈ closedNeighborOn G S u \ C) = closedNeighborOn G S u \ C := by
          ext v; simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨closedNeighborOn_subset h.1, h⟩⟩
        rw [hs]
      rw [Finset.sum_congr rfl h1]
      refine Finset.sum_subset hCS fun u huS huC ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      have hfu : f u ≠ true := fun h ↦ huC (Finset.mem_filter.mpr ⟨huS, h⟩)
      by_cases huv : u ≠ v <;> by_cases hadj : G.Adj u v <;> simp [huv, hadj, hfu]
    have hcross_symm : ∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then if G.Adj u v then
          (if f u = false then (1 : ℝ) else 0) * (if f v = true then (1 : ℝ) else 0)
        else 0 else 0) = ∑ u ∈ C, (#(closedNeighborOn G S u \ C) : ℝ) := by
      rw [hcross, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := Ne.symm huv
        have hadj : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
        by_cases h : G.Adj u v <;> simp [huv, hvu, hadj, h, mul_comm]
    calc
      (∑ u ∈ C, (#(C \ closedNeighborOn G S u) : ℝ)) +
          2 * ∑ u ∈ C, (#(closedNeighborOn G S u \ C) : ℝ)
          = (∑ u ∈ C, (#(C \ closedNeighborOn G S u) : ℝ)) +
              ((∑ u ∈ C, (#(closedNeighborOn G S u \ C) : ℝ)) +
                ∑ u ∈ C, (#(closedNeighborOn G S u \ C) : ℝ)) := by ring
      _ = (∑ u ∈ S, ∑ v ∈ S, if u ≠ v then if G.Adj u v then (0 : ℝ) else
              (if f u = true then (1 : ℝ) else 0) * (if f v = true then (1 : ℝ) else 0) else 0) +
            ((∑ u ∈ S, ∑ v ∈ S, if u ≠ v then if G.Adj u v then
              (if f u = true then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
              else 0 else 0) +
              ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then if G.Adj u v then
                (if f u = false then (1 : ℝ) else 0) * (if f v = true then (1 : ℝ) else 0)
                else 0 else 0) :=
            congrArg₂ (· + ·) hnon (congrArg₂ (· + ·) hcross hcross_symm.symm)
      _ = _ := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> ring
  have hlhs : ∑ f : V → Bool, (2 : ℝ) *
      ((Cslib.Probability.PMF.pi (atomVertexPMF G S K') f).toReal *
        (stepAlgCostOn G S (S.filter fun v ↦ f v = true) : ℝ)) =
      ∑ f : V → Bool, (Cslib.Probability.PMF.pi (atomVertexPMF G S K') f).toReal *
        ((2 : ℝ) * (stepAlgCostOn G S (S.filter fun v ↦ f v = true) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs]
  simp_rw [hstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, mul_add, Finset.sum_add_distrib]
      rw [sum_pi_mul_pair _ huv (g₁ := fun b ↦ if b = true then 1 else 0)
            (g₂ := fun b ↦ if b = false then 1 else 0),
          sum_pi_mul_pair _ huv (g₁ := fun b ↦ if b = false then 1 else 0)
            (g₂ := fun b ↦ if b = true then 1 else 0)]
      simp [atomVertexPMF_true_toReal G hKne, atomVertexPMF_false_toReal G hKne]
    · simp only [hadj, ↓reduceIte]
      rw [sum_pi_mul_pair _ huv (g₁ := fun b ↦ if b = true then 1 else 0)
            (g₂ := fun b ↦ if b = true then 1 else 0)]
      simp [atomVertexPMF_true_toReal G hKne]

/-- Exact pairwise expectation lower bound for `2 * E[stepOptDecrOn G S C]` relative to any optimal
clustering `P : Finpartition S`. -/
theorem two_mul_expected_opt_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} (hKne : K'.Nonempty)
    {P : Finpartition S} (hopt : IsOptimalClusteringOn G S P) :
    ∑ u ∈ S, ∑ v ∈ S,
        (if pairDisagree G P u v then
          atomEffProb G S K' u + atomEffProb G S K' v -
            atomEffProb G S K' u * atomEffProb G S K' v
        else 0) ≤
      2 * ∑ C : Finset V, (atomRoundFromPMFOn G S K' C).toReal * (stepOptDecrOn G S C : ℝ) := by
  unfold atomRoundFromPMFOn
  rw [Cslib.Probability.PMF.sum_map_mul, Finset.mul_sum]
  have hpt : ∀ f : V → Bool,
      (∑ u ∈ S, ∑ v ∈ S, if pairDisagree G P u v then
          (1 : ℝ) - (if f u = false then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
        else 0) ≤
      (2 : ℝ) * (stepOptDecrOn G S (S.filter fun v ↦ f v = true) : ℝ) := by
    intro f
    set C := S.filter fun v ↦ f v = true
    have hopt_eq : optCostOn G S = clusteringCostOn G S P := hopt.cost_eq.symm
    have hopt_rem : optCostOn G (S \ C) ≤ clusteringCostOn G (S \ C) (P.restrict sdiff_subset) :=
      optCostOn_le G _
    have h2decr : (orderedDisagreeCostOn G S P -
        orderedDisagreeCostOn G (S \ C) (P.restrict sdiff_subset) : ℕ) ≤
        2 * stepOptDecrOn G S C := by
      rw [stepOptDecrOn_eq_sub, hopt_eq]
      have h1 := two_mul_clusteringCostOn G S P
      have h2 := two_mul_clusteringCostOn G (S \ C) (P.restrict sdiff_subset)
      omega
    have hsub := orderedDisagreeCostOn_sub_restrict G P (sdiff_subset : S \ C ⊆ S)
    have hsdiff_sdiff : S \ (S \ C) = C := Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)
    rw [hsdiff_sdiff] at hsub
    have hsum_eq :
        ((orderedDisagreeCostOn G S P -
          orderedDisagreeCostOn G (S \ C) (P.restrict sdiff_subset) : ℕ) : ℝ) =
        ∑ u ∈ S, ∑ v ∈ S, if pairDisagree G P u v then
          (1 : ℝ) - (if f u = false then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
        else 0 := by
      rw [hsub, Nat.cast_add]
      have hA : ((∑ u ∈ C, #{v ∈ S | pairDisagree G P u v} : ℕ) : ℝ) =
          ∑ u ∈ C, ∑ v ∈ S, if pairDisagree G P u v then (1 : ℝ) else 0 := by
        push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_boole]
      have hB : ((∑ u ∈ S \ C, #{v ∈ C | pairDisagree G P u v} : ℕ) : ℝ) =
          ∑ u ∈ S \ C, ∑ v ∈ S, if pairDisagree G P u v then
            (if v ∈ C then (1 : ℝ) else 0) else 0 := by
        push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter]
        have hrew : (S.filter (pairDisagree G P u)).filter (· ∈ C) =
            C.filter (pairDisagree G P u) := by
          ext v; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨_, hp⟩, hvC⟩ ↦ ⟨hvC, hp⟩,
            fun ⟨hvC, hp⟩ ↦ ⟨⟨Finset.filter_subset _ _ hvC, hp⟩, hvC⟩⟩
        rw [Finset.sum_boole, hrew]
      rw [hA, hB]
      have hsplit : ∑ u ∈ S, ∑ v ∈ S, (if pairDisagree G P u v then
            (1 : ℝ) - (if f u = false then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
          else 0) =
          (∑ u ∈ C, ∑ v ∈ S, if pairDisagree G P u v then
            (1 : ℝ) - (if f u = false then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
          else 0) +
          (∑ u ∈ S \ C, ∑ v ∈ S, if pairDisagree G P u v then
            (1 : ℝ) - (if f u = false then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
          else 0) := by
        rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
      rw [hsplit]
      congr 1
      · refine Finset.sum_congr rfl fun u huC ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        have hfu : f u = true := (Finset.mem_filter.mp huC).2
        simp [hfu]
      · refine Finset.sum_congr rfl fun u huSC ↦ Finset.sum_congr rfl fun v hvS ↦ ?_
        have hfu : f u = false := by
          cases h : f u
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huSC).1, h⟩)
              (Finset.mem_sdiff.mp huSC).2
        have hvC : v ∈ C ↔ f v = true := by simp [C, hvS]
        cases hfv : f v
        · have hvnot : v ∉ C := by rw [hvC, hfv]; simp
          simp [hfu, hvnot]
        · have hvin : v ∈ C := by rw [hvC]; exact hfv
          simp [hfu, hvin]
    rw [← hsum_eq]
    exact_mod_cast h2decr
  have havg : ∑ f : V → Bool, (Cslib.Probability.PMF.pi (atomVertexPMF G S K') f).toReal *
      (∑ u ∈ S, ∑ v ∈ S, if pairDisagree G P u v then
        (1 : ℝ) - (if f u = false then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
      else 0) ≤
      ∑ f : V → Bool, (2 : ℝ) *
        ((Cslib.Probability.PMF.pi (atomVertexPMF G S K') f).toReal *
          (stepOptDecrOn G S (S.filter fun v ↦ f v = true) : ℝ)) := by
    refine Finset.sum_le_sum fun f _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hpt f) ENNReal.toReal_nonneg
  have hEq : ∑ f : V → Bool, (Cslib.Probability.PMF.pi (atomVertexPMF G S K') f).toReal *
      (∑ u ∈ S, ∑ v ∈ S, if pairDisagree G P u v then
        (1 : ℝ) - (if f u = false then (1 : ℝ) else 0) * (if f v = false then (1 : ℝ) else 0)
      else 0) =
      ∑ u ∈ S, ∑ v ∈ S,
        if pairDisagree G P u v then
          atomEffProb G S K' u + atomEffProb G S K' v -
            atomEffProb G S K' u * atomEffProb G S K' v
        else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hpd : pairDisagree G P u v
    · have huv : u ≠ v := fun h ↦ not_pairDisagree_self G P v (h ▸ hpd)
      simp only [hpd, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib]
      have htot :
          ∑ f : V → Bool, (Cslib.Probability.PMF.pi (atomVertexPMF G S K') f).toReal = 1 := by
        have htsum := (Cslib.Probability.PMF.pi (atomVertexPMF G S K')).tsum_coe
        rw [tsum_fintype] at htsum
        rw [← ENNReal.toReal_sum (fun f _ ↦ PMF.apply_ne_top _ f), htsum, ENNReal.toReal_one]
      rw [htot, sum_pi_mul_pair _ huv (g₁ := fun b ↦ if b = false then 1 else 0)
            (g₂ := fun b ↦ if b = false then 1 else 0)]
      simp [atomVertexPMF_false_toReal G hKne]
      ring
    · simp only [hpd, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [← hEq]
  exact havg

/-- **Lemma `lem:atom-our-cost` (L737)**: Expected algorithm cost of randomized rounding around
`K' ⊆ S` (with `∑_{u ∈ K'} |N_S(u) \ K'| ≤ ε' |K'|^2`) is at most
`|K'^-| + ∑_{v ∈ S \ K'} (p_v (1 - β_v + α_v + ε'/2) + (1 - p_v) β_v) |K'|`. -/
theorem atom_our_cost_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' : Finset V} (hK'S : K' ⊆ S) (hKne : K'.Nonempty) {ε' : ℝ}
    (hcross : ∑ u ∈ K', (#(closedNeighborOn G S u \ K') : ℝ) ≤ ε' * (#K' : ℝ) ^ 2) :
    ∑ C : Finset V, (atomRoundFromPMFOn G S K' C).toReal * (stepAlgCostOn G S C : ℝ) ≤
      (∑ u ∈ K', (#(K' \ closedNeighborOn G S u) : ℝ)) / 2 +
        ∑ v ∈ S \ K',
          (atomIncludeProbOn G S K' v *
              (1 - betaParamOn G S K' v + alphaParamOn G S K' v + ε' / 2) +
            (1 - atomIncludeProbOn G S K' v) * betaParamOn G S K' v) * (#K' : ℝ) := by
  have h2 := two_mul_expected_alg_eq G hKne (S := S)
  suffices hdoub :
      ∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then
          if G.Adj u v then
            atomEffProb G S K' u * (1 - atomEffProb G S K' v) +
              (1 - atomEffProb G S K' u) * atomEffProb G S K' v
          else atomEffProb G S K' u * atomEffProb G S K' v
        else 0) ≤
      (∑ u ∈ K', (#(K' \ closedNeighborOn G S u) : ℝ)) +
        2 * ∑ v ∈ S \ K',
          (atomIncludeProbOn G S K' v *
              (1 - betaParamOn G S K' v + alphaParamOn G S K' v + ε' / 2) +
            (1 - atomIncludeProbOn G S K' v) * betaParamOn G S K' v) * (#K' : ℝ) by linarith
  let p := atomEffProb G S K'
  have hp_K' : ∀ u ∈ K', p u = 1 := fun u hu ↦ by simp [p, atomEffProb, hu]
  have hp_out : ∀ v ∈ S \ K', p v = atomIncludeProbOn G S K' v := fun v hv ↦ by
    obtain ⟨hvS, hvK'⟩ := Finset.mem_sdiff.mp hv; simp [p, atomEffProb, hvS, hvK']
  have hp_nn : ∀ v ∈ S, 0 ≤ p v := fun v hv ↦ by
    by_cases h : v ∈ K'
    · rw [hp_K' v h]; norm_num
    · rw [hp_out v (Finset.mem_sdiff.mpr ⟨hv, h⟩)]; exact atomIncludeProbOn_nonneg G S K' v
  let term : V → V → ℝ := fun u v ↦ if u ≠ v then
    if G.Adj u v then p u * (1 - p v) + (1 - p u) * p v else p u * p v else 0
  have hsymm_t : ∀ u v, term u v = term v u := fun u v ↦ by
    dsimp [term]
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      have hadj : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
      by_cases h : G.Adj u v <;> simp [huv, hvu, hadj, h] <;> ring
  have hdecomp : ∑ u ∈ S, ∑ v ∈ S, term u v =
      (∑ u ∈ K', ∑ v ∈ K', term u v) +
      2 * (∑ v ∈ S \ K', ∑ u ∈ K', term v u) +
      (∑ u ∈ S \ K', ∑ v ∈ S \ K', term u v) := by
    rw [← Finset.sum_sdiff hK'S]
    have hsplit : ∀ A : Finset V, ∑ u ∈ A, ∑ v ∈ S, term u v =
        (∑ u ∈ A, ∑ v ∈ S \ K', term u v) + (∑ u ∈ A, ∑ v ∈ K', term u v) := fun A ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_sdiff hK'S).symm
    rw [hsplit (S \ K'), hsplit K']
    have hswap : ∑ u ∈ K', ∑ v ∈ S \ K', term u v = ∑ v ∈ S \ K', ∑ u ∈ K', term v u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ hsymm_t u v
    rw [hswap]; ring
  rw [show ∑ u ∈ S, ∑ v ∈ S, _ = ∑ u ∈ S, ∑ v ∈ S, term u v from rfl, hdecomp]
  -- Block 1: `K' × K'`.
  have hB1 : ∑ u ∈ K', ∑ v ∈ K', term u v = ∑ u ∈ K', (#(K' \ closedNeighborOn G S u) : ℝ) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hrow : ∑ v ∈ K', term u v =
        ∑ v ∈ K', if v ∉ closedNeighborOn G S u then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      dsimp [term]; rw [hp_K' u hu, hp_K' v hv]
      have hvS : v ∈ S := hK'S hv
      by_cases huv : u = v
      · subst huv; simp [mem_closedNeighborOn_self hvS]
      · have hvu : v ≠ u := Ne.symm huv
        have hmemN : v ∈ closedNeighborOn G S u ↔ G.Adj u v := by
          rw [mem_closedNeighborOn]; simp [hvS, hvu]
        by_cases hadj : G.Adj u v <;> simp [huv, hmemN, hadj]
    rw [hrow, Finset.sum_boole]
    have hs : K'.filter (· ∉ closedNeighborOn G S u) = K' \ closedNeighborOn G S u := by
      ext v; simp [Finset.mem_filter, Finset.mem_sdiff]
    rw [hs]
  -- Block 2: `(S \ K') × K'`.
  have hB2 : ∑ v ∈ S \ K', ∑ u ∈ K', term v u =
      ∑ v ∈ S \ K',
        (p v * (1 - betaParamOn G S K' v) + (1 - p v) * betaParamOn G S K' v) * (#K' : ℝ) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hrow : ∑ u ∈ K', term v u =
        p v * (#(K' \ closedNeighborOn G S v) : ℝ) +
          (1 - p v) * (#(closedNeighborOn G S v ∩ K') : ℝ) := by
      have h1 : ∀ u ∈ K', term v u =
          p v * (if u ∉ closedNeighborOn G S v then (1 : ℝ) else 0) +
            (1 - p v) * (if u ∈ closedNeighborOn G S v then (1 : ℝ) else 0) := by
        intro u hu
        dsimp [term]; rw [hp_K' u hu]
        have huS : u ∈ S := hK'S hu
        have hvu : v ≠ u := fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ hu)
        have hmemN : u ∈ closedNeighborOn G S v ↔ G.Adj v u := by
          rw [mem_closedNeighborOn]; simp [huS, Ne.symm hvu]
        by_cases hadj : G.Adj v u <;> simp [hvu, hmemN, hadj]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_boole, Finset.sum_boole]
      have hs1 : K'.filter (· ∉ closedNeighborOn G S v) = K' \ closedNeighborOn G S v := by
        ext u; simp [Finset.mem_filter, Finset.mem_sdiff]
      have hs2 : K'.filter (· ∈ closedNeighborOn G S v) = closedNeighborOn G S v ∩ K' := by
        ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [hs1, hs2]
    rw [hrow]
    have hKpart : (#(K' \ closedNeighborOn G S v) : ℝ) +
        (#(closedNeighborOn G S v ∩ K') : ℝ) = (#K' : ℝ) := by
      rw [Finset.inter_comm]
      exact_mod_cast Finset.card_sdiff_add_card_inter K' (closedNeighborOn G S v)
    have hβ := (betaParamOn_mul_card G S hKne v).symm
    have hnon : (#(K' \ closedNeighborOn G S v) : ℝ) = (1 - betaParamOn G S K' v) * (#K' : ℝ) := by
      linarith
    rw [hnon, hβ]; ring
  -- Block 3: `(S \ K') × (S \ K')`.
  have hsum_p_le : ∑ v ∈ S \ K', p v ≤ ε' * (#K' : ℝ) := by
    have h1 : ∑ v ∈ S \ K', p v = ∑ v ∈ S \ K', atomIncludeProbOn G S K' v :=
      Finset.sum_congr rfl fun v hv ↦ hp_out v hv
    rw [h1]
    exact (Finset.sum_le_sum fun v _ ↦ atomIncludeProbOn_le_beta G S K' v).trans
      (sum_beta_le_eps_card G hK'S hKne hcross)
  have hB3 : ∑ u ∈ S \ K', ∑ v ∈ S \ K', term u v ≤
      ∑ u ∈ S \ K', (2 * p u * alphaParamOn G S K' u + p u * ε') * (#K' : ℝ) := by
    have hpt : ∀ u ∈ S \ K', ∀ v ∈ S \ K', term u v ≤
        (if u ≠ v ∧ G.Adj u v then p u + p v else 0) + p u * p v := by
      intro u hu v hv
      have hu0 := hp_nn u (Finset.mem_sdiff.mp hu).1
      have hv0 := hp_nn v (Finset.mem_sdiff.mp hv).1
      dsimp [term]
      by_cases huv : u = v
      · subst huv
        simp only [not_true_eq_false, ↓reduceIte, SimpleGraph.irrefl, and_self, zero_add]
        exact mul_nonneg hu0 hu0
      · by_cases hadj : G.Adj u v
        · simp only [huv, hadj, not_false_eq_true, ↓reduceIte, and_self]
          nlinarith
        · simp only [huv, hadj, not_false_eq_true, ↓reduceIte, and_false, zero_add,
            le_refl]
    have hle1 : ∑ u ∈ S \ K', ∑ v ∈ S \ K', term u v ≤
        (∑ u ∈ S \ K', ∑ v ∈ S \ K', if u ≠ v ∧ G.Adj u v then p u + p v else 0) +
          ∑ u ∈ S \ K', ∑ v ∈ S \ K', p u * p v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v hv ↦ hpt u hu v hv
    have hedges : ∑ u ∈ S \ K', ∑ v ∈ S \ K', (if u ≠ v ∧ G.Adj u v then p u + p v else 0) ≤
        2 * ∑ u ∈ S \ K', p u * (alphaParamOn G S K' u * (#K' : ℝ)) := by
      have hsplit : ∑ u ∈ S \ K', ∑ v ∈ S \ K', (if u ≠ v ∧ G.Adj u v then p u + p v else 0) =
          (∑ u ∈ S \ K', ∑ v ∈ S \ K', if u ≠ v ∧ G.Adj u v then p u else 0) +
            (∑ u ∈ S \ K', ∑ v ∈ S \ K', if u ≠ v ∧ G.Adj u v then p v else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      have hsymm_e : ∑ u ∈ S \ K', ∑ v ∈ S \ K', (if u ≠ v ∧ G.Adj u v then p v else 0) =
          ∑ u ∈ S \ K', ∑ v ∈ S \ K', (if u ≠ v ∧ G.Adj u v then p u else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        have : (v ≠ u ∧ G.Adj v u) ↔ (u ≠ v ∧ G.Adj u v) :=
          ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        simp only [this]
      rw [hsplit, hsymm_e, ← two_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ ?_) (by norm_num)
      have heq : ∑ v ∈ S \ K', (if u ≠ v ∧ G.Adj u v then p u else 0) =
          p u * ∑ v ∈ S \ K', if u ≠ v ∧ G.Adj u v then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      rw [heq, Finset.sum_boole, alphaParamOn_mul_card G S hKne u]
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_))
        (hp_nn u (Finset.mem_sdiff.mp hu).1)
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_closedNeighborOn] at hv ⊢
      exact ⟨⟨hv.1.1, Or.inr hv.2.2⟩, hv.1.2⟩
    have hnonedges : ∑ u ∈ S \ K', ∑ v ∈ S \ K', p u * p v ≤
        ∑ u ∈ S \ K', p u * (ε' * (#K' : ℝ)) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum_p_le (hp_nn u (Finset.mem_sdiff.mp hu).1)
    calc
      ∑ u ∈ S \ K', ∑ v ∈ S \ K', term u v
          ≤ (2 * ∑ u ∈ S \ K', p u * (alphaParamOn G S K' u * (#K' : ℝ))) +
              ∑ u ∈ S \ K', p u * (ε' * (#K' : ℝ)) := hle1.trans (add_le_add hedges hnonedges)
      _ = ∑ u ∈ S \ K', (2 * p u * alphaParamOn G S K' u + p u * ε') * (#K' : ℝ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hB1, hB2]
  have hrhs_eq :
      2 * (∑ v ∈ S \ K', (p v * (1 - betaParamOn G S K' v) +
            (1 - p v) * betaParamOn G S K' v) * (#K' : ℝ)) +
        ∑ u ∈ S \ K', (2 * p u * alphaParamOn G S K' u + p u * ε') * (#K' : ℝ) =
      2 * ∑ v ∈ S \ K',
        (atomIncludeProbOn G S K' v *
            (1 - betaParamOn G S K' v + alphaParamOn G S K' v + ε' / 2) +
          (1 - atomIncludeProbOn G S K' v) * betaParamOn G S K' v) * (#K' : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hp_out v hv]; ring
  linarith

omit [Fintype V] in
/-- Symmetric 3-block (`K' ⊔ R ⊔ O`) double-sum identity. -/
theorem sum_three_blocks {S K' R O : Finset V}
    (h1 : Disjoint K' R) (h2 : Disjoint (K' ∪ R) O) (h3 : (K' ∪ R) ∪ O = S)
    (f : V → V → ℝ) (hsymm : ∀ u v, f u v = f v u) :
    ∑ u ∈ S, ∑ v ∈ S, f u v =
      (∑ u ∈ K', ∑ v ∈ K', f u v) +
      2 * (∑ v ∈ O, ∑ u ∈ K', f v u) +
      2 * (∑ v ∈ R, ∑ u ∈ K', f v u) +
      2 * (∑ u ∈ R, ∑ v ∈ O, f u v) +
      (∑ u ∈ R, ∑ v ∈ R, f u v) +
      (∑ u ∈ O, ∑ v ∈ O, f u v) := by
  have hsplitS : ∀ g : V → ℝ, ∑ x ∈ S, g x =
      (∑ x ∈ K', g x) + (∑ x ∈ R, g x) + (∑ x ∈ O, g x) := fun g ↦ by
    rw [← h3, Finset.sum_union h2, Finset.sum_union h1]
  rw [hsplitS]
  simp_rw [hsplitS, Finset.sum_add_distrib]
  have hsw1 : ∑ u ∈ K', ∑ v ∈ O, f u v = ∑ v ∈ O, ∑ u ∈ K', f v u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ hsymm u v
  have hsw2 : ∑ u ∈ K', ∑ v ∈ R, f u v = ∑ v ∈ R, ∑ u ∈ K', f v u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ hsymm u v
  have hsw3 : ∑ u ∈ O, ∑ v ∈ R, f u v = ∑ u ∈ R, ∑ v ∈ O, f u v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hsymm v u
  linarith

/-- **Lemma `lem:atom-opt-cost` (L745)**: Expected decrease in optimal cost when peeling `C` sampled
from `atomRoundFromPMFOn G S K'` (where `K' ⊆ C' ∈ P.parts` for optimal `P` and
`|C' \ K'| ≤ 2 ε' |K'|`) is at least
`|K'^-| + ∑_{v ∈ S \ C'} β_v |K'| + ∑_{v ∈ C' \ K'} (1 - β_v + p_v (α_v - 2 ε')) |K'|`. -/
theorem atom_opt_cost_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K' C' : Finset V} (hK'S : K' ⊆ S) (hKne : K'.Nonempty)
    {P : Finpartition S} (hopt : IsOptimalClusteringOn G S P)
    (hC' : C' ∈ P.parts) (hK'C' : K' ⊆ C') {ε' : ℝ}
    (hC'sdiff : (#(C' \ K') : ℝ) ≤ 2 * ε' * (#K' : ℝ)) :
    (∑ u ∈ K', (#(K' \ closedNeighborOn G S u) : ℝ)) / 2 +
      (∑ v ∈ S \ C', betaParamOn G S K' v * (#K' : ℝ)) +
      (∑ v ∈ C' \ K',
        (1 - betaParamOn G S K' v +
          atomIncludeProbOn G S K' v * (alphaParamOn G S K' v - 2 * ε')) * (#K' : ℝ)) ≤
      ∑ C : Finset V, (atomRoundFromPMFOn G S K' C).toReal * (stepOptDecrOn G S C : ℝ) := by
  have h2 := two_mul_expected_opt_ge G hKne hopt
  set R := C' \ K'
  set O := S \ C'
  have hC'S : C' ⊆ S := P.subset hC'
  have hRS : R ⊆ S := sdiff_subset.trans hC'S
  have hOS : O ⊆ S := sdiff_subset
  have hdisj_K'R : Disjoint K' R := disjoint_sdiff_self_right
  have hK'R_eq : K' ∪ R = C' := Finset.union_sdiff_of_subset hK'C'
  have hdisj_C'O : Disjoint (K' ∪ R) O := hK'R_eq ▸ disjoint_sdiff_self_right
  have hC'O_eq : (K' ∪ R) ∪ O = S := hK'R_eq ▸ Finset.union_sdiff_of_subset hC'S
  let p := atomEffProb G S K'
  let l : V → V → ℝ := fun u v ↦
    if pairDisagree G P u v then p u + p v - p u * p v else 0
  have hl_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ l u v := fun u hu v hv ↦ by
    dsimp [l]
    split_ifs
    · have hu0 : 0 ≤ p u := by
        by_cases h : u ∈ K'
        · simp [p, atomEffProb, h]
        · simp [p, atomEffProb, hu, h, atomIncludeProbOn_nonneg]
      have hv0 : 0 ≤ p v := by
        by_cases h : v ∈ K'
        · simp [p, atomEffProb, h]
        · simp [p, atomEffProb, hv, h, atomIncludeProbOn_nonneg]
      have hu1 : p u ≤ 1 := by
        by_cases h : u ∈ K'
        · simp [p, atomEffProb, h]
        · simp [p, atomEffProb, hu, h, atomIncludeProbOn_le_one G S hKne]
      nlinarith
    · rfl
  have hl_symm : ∀ u v, l u v = l v u := fun u v ↦ by
    dsimp [l]
    have hpd : pairDisagree G P u v ↔ pairDisagree G P v u :=
      ⟨pairDisagree_symm, pairDisagree_symm⟩
    by_cases h : pairDisagree G P u v
    · have h2 := hpd.mp h; simp only [h, h2, ↓reduceIte]; ring
    · have h2 : ¬ pairDisagree G P v u := fun x ↦ h (hpd.mpr x); simp only [h, h2, ↓reduceIte]
  have hfull := sum_three_blocks hdisj_K'R hdisj_C'O hC'O_eq l hl_symm
  have hRR : 0 ≤ ∑ u ∈ R, ∑ v ∈ R, l u v :=
    Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦ hl_nn u (hRS hu) v (hRS hv)
  have hOO : 0 ≤ ∑ u ∈ O, ∑ v ∈ O, l u v :=
    Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦ hl_nn u (hOS hu) v (hOS hv)
  -- Block 1: `K' × K'`.
  have hB1 : ∑ u ∈ K', ∑ v ∈ K', l u v = ∑ u ∈ K', (#(K' \ closedNeighborOn G S u) : ℝ) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hrow : ∑ v ∈ K', l u v = ∑ v ∈ K', if v ∉ closedNeighborOn G S u then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvS : v ∈ S := hK'S hv
      have hsame : P.part u = P.part v := by
        rw [P.part_eq_of_mem hC' (hK'C' hu), P.part_eq_of_mem hC' (hK'C' hv)]
      dsimp [l]; simp only [p, atomEffProb, hu, hv, ↓reduceIte]
      by_cases huv : u = v
      · subst huv; simp [not_pairDisagree_self, mem_closedNeighborOn_self hvS]
      · have hvu : v ≠ u := Ne.symm huv
        have hmemN : v ∈ closedNeighborOn G S u ↔ G.Adj u v := by
          rw [mem_closedNeighborOn]; simp [hvS, hvu]
        by_cases hadj : G.Adj u v <;> simp [pairDisagree_iff, huv, hsame, hmemN, hadj]
    rw [hrow, Finset.sum_boole]
    have hs : K'.filter (· ∉ closedNeighborOn G S u) = K' \ closedNeighborOn G S u := by
      ext v; simp [Finset.mem_filter, Finset.mem_sdiff]
    rw [hs]
  -- Block 2: `O × K'`.
  have hB2 : ∑ v ∈ O, ∑ u ∈ K', l v u = ∑ v ∈ O, betaParamOn G S K' v * (#K' : ℝ) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨hvS, hvC'⟩ := Finset.mem_sdiff.mp hv
    have hrow : ∑ u ∈ K', l v u = ∑ u ∈ K', if u ∈ closedNeighborOn G S v then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huS : u ∈ S := hK'S hu
      have hvu : v ≠ u := fun h ↦ hvC' (h ▸ hK'C' hu)
      have hdiff : P.part v ≠ P.part u := by
        rw [P.part_eq_of_mem hC' (hK'C' hu)]; exact fun heq ↦ hvC' (heq ▸ P.mem_part hvS)
      have hmemN : u ∈ closedNeighborOn G S v ↔ G.Adj v u := by
        rw [mem_closedNeighborOn]; simp [huS, Ne.symm hvu]
      dsimp [l]; simp only [p, atomEffProb, hu, ↓reduceIte]
      by_cases hadj : G.Adj v u <;> simp [pairDisagree_iff, hvu, hdiff, hmemN, hadj]
    rw [hrow, Finset.sum_boole, betaParamOn_mul_card G S hKne v]
    have hs : K'.filter (· ∈ closedNeighborOn G S v) = closedNeighborOn G S v ∩ K' := by
      ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hs]
  -- Block 3: `R × K'`.
  have hB3 : ∑ v ∈ R, ∑ u ∈ K', l v u = ∑ v ∈ R, (1 - betaParamOn G S K' v) * (#K' : ℝ) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨hvC', hvK'⟩ := Finset.mem_sdiff.mp hv
    have hrow : ∑ u ∈ K', l v u = ∑ u ∈ K', if u ∉ closedNeighborOn G S v then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huS : u ∈ S := hK'S hu
      have hvu : v ≠ u := fun h ↦ hvK' (h ▸ hu)
      have hsame : P.part v = P.part u := by
        rw [P.part_eq_of_mem hC' hvC', P.part_eq_of_mem hC' (hK'C' hu)]
      have hmemN : u ∈ closedNeighborOn G S v ↔ G.Adj v u := by
        rw [mem_closedNeighborOn]; simp [huS, Ne.symm hvu]
      dsimp [l]; simp only [p, atomEffProb, hu, ↓reduceIte]
      by_cases hadj : G.Adj v u <;> simp [pairDisagree_iff, hvu, hsame, hmemN, hadj]
    rw [hrow, Finset.sum_boole]
    have hs : K'.filter (· ∉ closedNeighborOn G S v) = K' \ closedNeighborOn G S v := by
      ext u; simp [Finset.mem_filter, Finset.mem_sdiff]
    rw [hs]
    have hKpart : (#(K' \ closedNeighborOn G S v) : ℝ) +
        (#(closedNeighborOn G S v ∩ K') : ℝ) = (#K' : ℝ) := by
      rw [Finset.inter_comm]
      exact_mod_cast Finset.card_sdiff_add_card_inter K' (closedNeighborOn G S v)
    have hβ := (betaParamOn_mul_card G S hKne v).symm
    linarith
  -- Block 4: `R × O`.
  have hB4 : ∑ v ∈ R, (atomIncludeProbOn G S K' v * (alphaParamOn G S K' v - 2 * ε')) * (#K' : ℝ) ≤
      ∑ v ∈ R, ∑ w ∈ O, l v w := by
    refine Finset.sum_le_sum fun v hvR ↦ ?_
    obtain ⟨hvC', hvK'⟩ := Finset.mem_sdiff.mp hvR
    have hvS : v ∈ S := hC'S hvC'
    have hpv : p v = atomIncludeProbOn G S K' v := by simp [p, atomEffProb, hvS, hvK']
    have hpv_nn : 0 ≤ p v := hpv ▸ atomIncludeProbOn_nonneg G S K' v
    have hrow_ge : p v * (#(closedNeighborOn G S v ∩ O) : ℝ) ≤ ∑ w ∈ O, l v w := by
      have h1 : p v * (#(closedNeighborOn G S v ∩ O) : ℝ) =
          ∑ w ∈ O, if w ∈ closedNeighborOn G S v then p v else 0 := by
        have heq : closedNeighborOn G S v ∩ O = O.filter (· ∈ closedNeighborOn G S v) := by
          ext w; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
        rw [heq, ← Finset.sum_boole, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
      rw [h1]
      refine Finset.sum_le_sum fun w hwO ↦ ?_
      obtain ⟨hwS, hwC'⟩ := Finset.mem_sdiff.mp hwO
      have hvw : v ≠ w := fun h ↦ hwC' (h ▸ hvC')
      have hdiff : P.part v ≠ P.part w := by
        rw [P.part_eq_of_mem hC' hvC']; exact fun heq ↦ hwC' (heq ▸ P.mem_part hwS)
      have hmemN : w ∈ closedNeighborOn G S v ↔ G.Adj v w := by
        rw [mem_closedNeighborOn]; simp [hwS, Ne.symm hvw]
      have hpw_nn : 0 ≤ p w := by
        have hwK' : w ∉ K' := fun h ↦ hwC' (hK'C' h)
        simp [p, atomEffProb, hwS, hwK', atomIncludeProbOn_nonneg]
      have hpv_le1 : p v ≤ 1 := hpv ▸ atomIncludeProbOn_le_one G S hKne v
      dsimp [l]
      by_cases hadj : G.Adj v w
      · have hpd : pairDisagree G P v w := ⟨hvw, Or.inl ⟨hadj, hdiff⟩⟩
        simp only [hpd, hmemN, hadj, ↓reduceIte]
        nlinarith
      · have hnpd : ¬ pairDisagree G P v w := by
          rintro ⟨_, ⟨h, _⟩ | ⟨_, heq⟩⟩
          · exact hadj h
          · exact hdiff heq
        simp only [hnpd, hmemN, hadj, ↓reduceIte]; rfl
    have hNO_ge : (alphaParamOn G S K' v - 2 * ε') * (#K' : ℝ) ≤
        (#(closedNeighborOn G S v ∩ O) : ℝ) := by
      have hsub : closedNeighborOn G S v \ K' ⊆ (closedNeighborOn G S v ∩ O) ∪ R := by
        intro x hx
        obtain ⟨hxN, hxK'⟩ := Finset.mem_sdiff.mp hx
        have hxS : x ∈ S := closedNeighborOn_subset hxN
        by_cases hxC' : x ∈ C'
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxC', hxK'⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hxN, Finset.mem_sdiff.mpr ⟨hxS, hxC'⟩⟩)
      have hle : (#(closedNeighborOn G S v \ K') : ℝ) ≤
          (#(closedNeighborOn G S v ∩ O) : ℝ) + (#R : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hα := (alphaParamOn_mul_card G S hKne v).symm
      linarith
    calc
      (atomIncludeProbOn G S K' v * (alphaParamOn G S K' v - 2 * ε')) * (#K' : ℝ)
          = p v * ((alphaParamOn G S K' v - 2 * ε') * (#K' : ℝ)) := by rw [hpv]; ring
      _ ≤ p v * (#(closedNeighborOn G S v ∩ O) : ℝ) := mul_le_mul_of_nonneg_left hNO_ge hpv_nn
      _ ≤ ∑ w ∈ O, l v w := hrow_ge
  have hsum_R :
      (∑ v ∈ R, (1 - betaParamOn G S K' v) * (#K' : ℝ)) +
        ∑ v ∈ R, (atomIncludeProbOn G S K' v * (alphaParamOn G S K' v - 2 * ε')) * (#K' : ℝ) =
      ∑ v ∈ R, (1 - betaParamOn G S K' v +
        atomIncludeProbOn G S K' v * (alphaParamOn G S K' v - 2 * ε')) * (#K' : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

end RandomizedRoundingAndCosts

end Papers.arxiv_2603_12052

end
