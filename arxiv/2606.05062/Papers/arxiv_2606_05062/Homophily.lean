module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume Llabrés, Maxi San Miguel, Raúl Toral,
   "Partisan voter model on complex networks: Dynamics of local ordering", arXiv:2606.05062
   (v2), https://arxiv.org/abs/2606.05062, DOI: https://doi.org/10.1016/j.chaos.2026.118987.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05062.Defs
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Partisan Voter Model on Complex Networks: Preference-Based Attachment

Formalizes Section 4 of Jaume Llabrés, Maxi San Miguel, and Raúl Toral,
*Partisan voter model on complex networks: Dynamics of local ordering* (`arXiv:2606.05062v2`).
All results are proved under standard Lean axioms.

## Main declarations

- `homophilyWeight`, `baHomophilyProb`: preference-based attachment weight `h_{ij}` and
  Barabási–Albert homophily attachment probability `P_{j → i}` (Equations (24)–(25)).
- `baHomophilyProb_half`, `baHomophilyProb_one_of_ne`, `baHomophilyProb_zero_of_eq`: exact
  reduction to standard preferential attachment at `h = 1/2` and decoupling limits at `h = 1`
  and `h = 0`.
- `baHomophilyEdges`, `baHomophilyMeanDegree`, `tendsto_baHomophilyMeanDegree`: exact edge count
  `E(N) = 4N - 10` and asymptotic average degree `μ(N) → 2m = 8` for `m_0 = 4, m = 4`.
- `baHomophily_pure_activeDensity`, `baHomophily_pure_activeDensity_decomp`,
  `tendsto_baHomophily_pure_activeDensity`: at `h = 1`, cross-preference edges remain confined
  to the balanced `K_4` seed (`4` active links), yielding `ρ = ρ^s = 4 / (4N - 10) → 0`.

## Source correspondence

- `main_v3_arXiv.tex`, Section 4, Equations (24)–(25).
-/

public section

namespace Papers.arxiv_2606_05062

open Finset SimpleGraph Filter

section AttachmentKernel

/-- Preference-based attachment weight `h_{ij}` equal to `h` when `p_i = p_j` and `1 - h` when
`p_i ≠ p_j` (`main_v3_arXiv.tex`, Eq. (25)). -/
@[expose] noncomputable def homophilyWeight (h : ℝ) (pi pj : Spin) : ℝ :=
  if pi = pj then h else 1 - h

theorem homophilyWeight_def (h : ℝ) (pi pj : Spin) :
    homophilyWeight h pi pj = if pi = pj then h else 1 - h := rfl

@[simp]
theorem homophilyWeight_same (h : ℝ) (p : Spin) :
    homophilyWeight h p p = h := by
  simp [homophilyWeight_def]

@[simp]
theorem homophilyWeight_diff (h : ℝ) (p : Spin) :
    homophilyWeight h p p.neg = 1 - h := by
  have hne : p ≠ p.neg := by cases p <;> decide
  simp [homophilyWeight_def, hne]

theorem homophilyWeight_comm (h : ℝ) (pi pj : Spin) :
    homophilyWeight h pi pj = homophilyWeight h pj pi := by
  simp only [homophilyWeight_def, eq_comm]

theorem homophilyWeight_nonneg {h : ℝ} (hh : h ∈ Set.Icc 0 1) (pi pj : Spin) :
    0 ≤ homophilyWeight h pi pj := by
  rw [homophilyWeight_def]
  split_ifs <;> linarith [hh.1, hh.2]

theorem homophilyWeight_le_one {h : ℝ} (hh : h ∈ Set.Icc 0 1) (pi pj : Spin) :
    homophilyWeight h pi pj ≤ 1 := by
  rw [homophilyWeight_def]
  split_ifs <;> linarith [hh.1, hh.2]

/-- In the heterophilic regime `h < 1/2`, opposite-preference weight exceeds same-preference
weight (`main_v3_arXiv.tex`, Section 4). -/
theorem homophilyWeight_heterophilic {h : ℝ} (hh : h < 1 / 2) (p : Spin) :
    homophilyWeight h p p < homophilyWeight h p p.neg := by
  simp only [homophilyWeight_same, homophilyWeight_diff]
  linarith

/-- In the homophilic regime `h > 1/2`, same-preference weight exceeds opposite-preference
weight (`main_v3_arXiv.tex`, Section 4). -/
theorem homophilyWeight_homophilic {h : ℝ} (hh : 1 / 2 < h) (p : Spin) :
    homophilyWeight h p p.neg < homophilyWeight h p p := by
  simp only [homophilyWeight_same, homophilyWeight_diff]
  linarith

/-- Barabási–Albert homophily attachment probability
`P_{j → i} = h_{ij} k_i / ∑_ℓ h_{ℓ j} k_ℓ` (`main_v3_arXiv.tex`, Eq. (24)). -/
@[expose] noncomputable def baHomophilyProb {V : Type*} [Fintype V] (h : ℝ) (p : V → Spin)
    (deg : V → ℕ) (j i : V) : ℝ :=
  homophilyWeight h (p i) (p j) * (deg i : ℝ) /
    ∑ l : V, homophilyWeight h (p l) (p j) * (deg l : ℝ)

theorem baHomophilyProb_def {V : Type*} [Fintype V] (h : ℝ) (p : V → Spin)
    (deg : V → ℕ) (j i : V) :
    baHomophilyProb h p deg j i =
      homophilyWeight h (p i) (p j) * (deg i : ℝ) /
        ∑ l : V, homophilyWeight h (p l) (p j) * (deg l : ℝ) := rfl

theorem baHomophilyProb_nonneg {V : Type*} [Fintype V] {h : ℝ} (hh : h ∈ Set.Icc 0 1)
    (p : V → Spin) (deg : V → ℕ) (j i : V) :
    0 ≤ baHomophilyProb h p deg j i := by
  rw [baHomophilyProb_def]
  refine div_nonneg (mul_nonneg (homophilyWeight_nonneg hh _ _) (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonneg fun l _ ↦ ?_
  exact mul_nonneg (homophilyWeight_nonneg hh _ _) (Nat.cast_nonneg _)

/-- Normalization `∑_i P_{j → i} = 1` whenever the total attachment weight is nonzero. -/
theorem sum_baHomophilyProb {V : Type*} [Fintype V] (h : ℝ) (p : V → Spin) (deg : V → ℕ) (j : V)
    (hden : ∑ l : V, homophilyWeight h (p l) (p j) * (deg l : ℝ) ≠ 0) :
    ∑ i : V, baHomophilyProb h p deg j i = 1 := by
  simp only [baHomophilyProb_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hden

/-- At `h = 1 / 2`, preference-based attachment recovers the standard Barabási–Albert
preferential attachment probability `P_{j → i} = k_i / ∑_ℓ k_ℓ`. -/
theorem baHomophilyProb_half {V : Type*} [Fintype V] (p : V → Spin) (deg : V → ℕ) (j i : V) :
    baHomophilyProb (1 / 2) p deg j i = (deg i : ℝ) / ∑ l : V, (deg l : ℝ) := by
  have hw : ∀ pi pj : Spin, homophilyWeight (1 / 2) pi pj = 1 / 2 := by
    intro pi pj
    rw [homophilyWeight_def]
    split_ifs <;> norm_num
  simp only [baHomophilyProb_def, hw, ← Finset.mul_sum]
  by_cases hsum : ∑ l : V, (deg l : ℝ) = 0
  · simp [hsum]
  · field_simp [hsum]

/-- In the pure homophily limit `h = 1`, attachment probability to opposite-preference nodes
vanishes (`P_{j → i} = 0` for `p_i ≠ p_j`). -/
theorem baHomophilyProb_one_of_ne {V : Type*} [Fintype V] (p : V → Spin) (deg : V → ℕ)
    {j i : V} (hne : p i ≠ p j) :
    baHomophilyProb 1 p deg j i = 0 := by
  simp [baHomophilyProb_def, homophilyWeight_def, hne]

/-- In the pure heterophily limit `h = 0`, attachment probability to same-preference nodes
vanishes (`P_{j → i} = 0` for `p_i = p_j`). -/
theorem baHomophilyProb_zero_of_eq {V : Type*} [Fintype V] (p : V → Spin) (deg : V → ℕ)
    {j i : V} (heq : p i = p j) :
    baHomophilyProb 0 p deg j i = 0 := by
  simp [baHomophilyProb_def, homophilyWeight_def, heq]

end AttachmentKernel

section GrowthAndPureHomophily

/-- Number of edges `E(N) = C(4, 2) + 4 (N - 4)` in the Barabási–Albert homophily network grown
from a `K_4` seed (`m_0 = 4`) by adding `m = 4` links per arriving node. -/
@[expose] def baHomophilyEdges (N : ℕ) : ℕ :=
  Nat.choose 4 2 + 4 * (N - 4)

theorem baHomophilyEdges_def (N : ℕ) :
    baHomophilyEdges N = Nat.choose 4 2 + 4 * (N - 4) := rfl

theorem baHomophilyEdges_eq {N : ℕ} (hN : 4 ≤ N) :
    baHomophilyEdges N = 4 * N - 10 := by
  rw [baHomophilyEdges_def]
  have hc : Nat.choose 4 2 = 6 := by decide
  omega

/-- Mean degree `μ(N) = 2 E(N) / N` of an `N`-node Barabási–Albert homophily graph with
`m_0 = 4` and `m = 4`. -/
@[expose] noncomputable def baHomophilyMeanDegree (N : ℕ) : ℝ :=
  2 * (baHomophilyEdges N : ℝ) / (N : ℝ)

theorem baHomophilyMeanDegree_def (N : ℕ) :
    baHomophilyMeanDegree N = 2 * (baHomophilyEdges N : ℝ) / (N : ℝ) := rfl

theorem baHomophilyMeanDegree_eq {N : ℕ} (hN : 4 ≤ N) :
    baHomophilyMeanDegree N = 8 - 20 / (N : ℝ) := by
  have hE : (baHomophilyEdges N : ℝ) = 4 * (N : ℝ) - 10 := by
    rw [baHomophilyEdges_eq hN]
    have h10 : 10 ≤ 4 * N := by omega
    rw [Nat.cast_sub h10]
    push_cast
    ring
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [baHomophilyMeanDegree_def, hE]
  field_simp [hN0]
  ring

/-- Asymptotic mean degree `μ(N) → 2m = 8` as `N → ∞` (`main_v3_arXiv.tex`, Section 4). -/
theorem tendsto_baHomophilyMeanDegree :
    Tendsto baHomophilyMeanDegree atTop (nhds 8) := by
  have hlim : Tendsto (fun N : ℕ ↦ 8 - (20 : ℝ) / (N : ℝ)) atTop (nhds (8 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  exact (baHomophilyMeanDegree_eq hN).symm

/-- Pure homophily limit `h = 1`: when `G` is grown from a balanced `K_4` seed `S` (`2` nodes with
preference `+1`, `2` nodes with preference `-1`, giving `4` cross-preference seed edges) and every
later link connects same-preference nodes, the preference-aligned configuration `s = p` has active
link density `ρ = 4 / (4N - 10)`. -/
theorem baHomophily_pure_activeDensity {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Spin) {N : ℕ}
    (hN : 4 ≤ N) (hedges : totalLinks G = baHomophilyEdges N)
    (S : Finset V) (hSplus : (S.filter fun i ↦ p i = .plus).card = 2)
    (hSminus : (S.filter fun i ↦ p i = .minus).card = 2)
    (hseed : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
    (hcross : ∀ u v : V, G.Adj u v → p u ≠ p v → u ∈ S ∧ v ∈ S) :
    activeDensity G p = 4 / (4 * (N : ℝ) - 10) := by
  classical
  let Splus := S.filter fun i ↦ p i = .plus
  let Sminus := S.filter fun i ↦ p i = .minus
  have hdisj : Disjoint Splus Sminus := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1] at h2
  have hunion : Splus ∪ Sminus = S := by
    ext i
    simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      cases hp : p i
      · exact Or.inl ⟨hi, rfl⟩
      · exact Or.inr ⟨hi, rfl⟩
  have hinner_eq : ∀ i ∈ S,
      (∑ j ∈ G.neighborFinset i, (1 - (p i).toReal * (p j).toReal)) =
        ∑ j ∈ S, (if p i = p j then (0 : ℝ) else 2) := by
    intro i hi
    have hsub1 :
        ∑ j ∈ G.neighborFinset i, (1 - (p i).toReal * (p j).toReal) =
          ∑ j ∈ G.neighborFinset i ∩ S, (if p i = p j then (0 : ℝ) else 2) := by
      rw [← Finset.sum_sdiff
        (Finset.inter_subset_left : G.neighborFinset i ∩ S ⊆ G.neighborFinset i)]
      have hdiff0 :
          ∑ j ∈ G.neighborFinset i \ (G.neighborFinset i ∩ S),
            (1 - (p i).toReal * (p j).toReal) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hj
        have hnotS : j ∉ S := fun hS ↦ hj.2 ⟨hj.1, hS⟩
        have hpij : p i = p j := by
          by_contra hne
          exact hnotS (hcross i j hj.1 hne).2
        simp only [Spin.one_sub_mul_toReal_eq, hpij, ↓reduceIte]
      rw [hdiff0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ Spin.one_sub_mul_toReal_eq (p i) (p j)
    have hsub2 :
        ∑ j ∈ S, (if p i = p j then (0 : ℝ) else 2) =
          ∑ j ∈ G.neighborFinset i ∩ S, (if p i = p j then (0 : ℝ) else 2) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_right : G.neighborFinset i ∩ S ⊆ S)]
      have hdiff0 :
          ∑ j ∈ S \ (G.neighborFinset i ∩ S), (if p i = p j then (0 : ℝ) else 2) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hj
        have hnotN : ¬ G.Adj i j := fun hA ↦ hj.2 ⟨hA, hj.1⟩
        have hji : i = j := by
          by_contra hne
          exact hnotN (hseed i hi j hj.1 hne)
        simp [hji]
      rw [hdiff0, zero_add]
    rw [hsub1, hsub2]
  have houter :
      ∑ i : V, ∑ j ∈ G.neighborFinset i, (1 - (p i).toReal * (p j).toReal) =
        ∑ i ∈ S, ∑ j ∈ S, (if p i = p j then (0 : ℝ) else 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl hinner_eq
    · intro i _ hiS
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [SimpleGraph.mem_neighborFinset] at hj
      have hpij : p i = p j := by
        by_contra hne
        exact hiS (hcross i j hj hne).1
      simp only [Spin.one_sub_mul_toReal_eq, hpij, ↓reduceIte]
  have hrow_plus : ∀ i ∈ Splus, ∑ j ∈ S, (if p i = p j then (0 : ℝ) else 2) = 4 := by
    intro i hi
    have hpi : p i = .plus := (Finset.mem_filter.mp hi).2
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ Splus, (if p i = p j then (0 : ℝ) else 2) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hpj : p j = .plus := (Finset.mem_filter.mp hj).2
      simp [hpi, hpj]
    have h2 : ∑ j ∈ Sminus, (if p i = p j then (0 : ℝ) else 2) = 4 := by
      have hconst : ∀ j ∈ Sminus, (if p i = p j then (0 : ℝ) else 2) = 2 := by
        intro j hj
        have hpj : p j = .minus := (Finset.mem_filter.mp hj).2
        simp [hpi, hpj]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hSminus]
      norm_num
    rw [h1, h2, zero_add]
  have hrow_minus : ∀ i ∈ Sminus, ∑ j ∈ S, (if p i = p j then (0 : ℝ) else 2) = 4 := by
    intro i hi
    have hpi : p i = .minus := (Finset.mem_filter.mp hi).2
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ Splus, (if p i = p j then (0 : ℝ) else 2) = 4 := by
      have hconst : ∀ j ∈ Splus, (if p i = p j then (0 : ℝ) else 2) = 2 := by
        intro j hj
        have hpj : p j = .plus := (Finset.mem_filter.mp hj).2
        simp [hpi, hpj]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hSplus]
      norm_num
    have h2 : ∑ j ∈ Sminus, (if p i = p j then (0 : ℝ) else 2) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hpj : p j = .minus := (Finset.mem_filter.mp hj).2
      simp [hpi, hpj]
    rw [h1, h2, add_zero]
  have hnum :
      ∑ i : V, ∑ j ∈ G.neighborFinset i, (1 - (p i).toReal * (p j).toReal) = 16 := by
    have hsplit :
        (∑ i ∈ S, ∑ j ∈ S, (if p i = p j then (0 : ℝ) else 2)) =
          (∑ i ∈ Splus, ∑ j ∈ S, (if p i = p j then (0 : ℝ) else 2)) +
          (∑ i ∈ Sminus, ∑ j ∈ S, (if p i = p j then (0 : ℝ) else 2)) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [houter, hsplit,
      Finset.sum_congr rfl hrow_plus, Finset.sum_congr rfl hrow_minus,
      Finset.sum_const, Finset.sum_const, hSplus, hSminus]
    norm_num
  have hE : (totalLinks G : ℝ) = 4 * (N : ℝ) - 10 := by
    rw [hedges, baHomophilyEdges_eq hN]
    have h10 : 10 ≤ 4 * N := by omega
    rw [Nat.cast_sub h10]
    push_cast
    ring
  have hden0 : 4 * (N : ℝ) - 10 ≠ 0 := by
    have hNreal : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [activeDensity_def, hnum, hE]
  field_simp [hden0]
  norm_num

/-- In the preference-aligned configuration `s = p` of the pure-homophily graph (`h = 1`),
`ρ^+ = ρ^- = ρ^u = 0` and all active links belong to satisfied agents (`ρ^s = 4 / (4N - 10)`). -/
theorem baHomophily_pure_activeDensity_decomp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Spin) {N : ℕ}
    (hN : 4 ≤ N) (hedges : totalLinks G = baHomophilyEdges N)
    (S : Finset V) (hSplus : (S.filter fun i ↦ p i = .plus).card = 2)
    (hSminus : (S.filter fun i ↦ p i = .minus).card = 2)
    (hseed : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
    (hcross : ∀ u v : V, G.Adj u v → p u ≠ p v → u ∈ S ∧ v ∈ S) :
    activeDensityPlus G p p = 0 ∧
    activeDensityMinus G p p = 0 ∧
    activeDensitySat G p p = 4 / (4 * (N : ℝ) - 10) ∧
    activeDensityUnsat G p p = 0 := by
  have hp : activeDensityPlus G p p = 0 := by
    rw [activeDensityPlus_def]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    cases p i <;> cases p j <;> simp [Spin.toReal_plus, Spin.toReal_minus]
  have hm : activeDensityMinus G p p = 0 := by
    rw [activeDensityMinus_def]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    cases p i <;> cases p j <;> simp [Spin.toReal_plus, Spin.toReal_minus]
  have hu : activeDensityUnsat G p p = 0 := by
    rw [activeDensityUnsat_def]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    cases p i <;> cases p j <;> simp [Spin.toReal_plus, Spin.toReal_minus]
  have hsum := activeDensity_eq_sum G p p
  have htot := baHomophily_pure_activeDensity G p hN hedges S hSplus hSminus hseed hcross
  refine ⟨hp, hm, ?_, hu⟩
  linarith

/-- In the pure homophily limit `h = 1`, the stationary active-link density `4 / (4N - 10)`
converges to `0` as `N → ∞` (`main_v3_arXiv.tex`, Section 4). -/
theorem tendsto_baHomophily_pure_activeDensity :
    Tendsto (fun N : ℕ ↦ (4 : ℝ) / (4 * (N : ℝ) - 10)) atTop (nhds 0) := by
  have hden : Tendsto (fun N : ℕ ↦ 4 * (N : ℝ) - 10) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-10)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  exact tendsto_const_nhds.div_atTop hden

end GrowthAndPureHomophily

end Papers.arxiv_2606_05062
