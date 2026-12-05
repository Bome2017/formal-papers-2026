module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UniformForest
public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.MomentsAndDelta
public import Papers.arxiv_2609_26134.RationalEnclosures
public import Papers.arxiv_2609_26134.PeelingAndMarking
public import Papers.arxiv_2609_26134.DegreeSquareAnalytic
public import Papers.arxiv_2609_26134.ExactSeam
public import Papers.arxiv_2609_26134.ComponentMoments
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Main Theorems and Canonical `UniformForest` Bridges

This module completes the proof of Theorem 1.1 (`\label{thm:main}`) and Corollary 7.3
(`\label{cor:strict}`) of `arXiv:2609.26134v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and bridges the paper's `completeForestFinset` / `forestProb`
formalism to the canonical `SimpleGraph.forestFinset`, `SimpleGraph.forestProb`,
`SimpleGraph.forestJointProb`, `SimpleGraph.ForestPairwiseNegCorrAt`,
`SimpleGraph.ForestStrictPairwiseNegCorrAt`, and `SimpleGraph.KahnWinklerConjecture` predicates in
`PaperLib.Combinatorics.SimpleGraph.UniformForest`:

* **Section 6 (`\label{thm:D}`)**: `meanDegSq_ge` ($\mathbf{E}[D_n] \ge 5 n - 29 / 2$ for every
  $n \ge 24$) and `meanDegSq_sharpness` (failure for every $7 \le n \le 23$).
* **Section 7.1 (`\label{prop:adj}`, `ADJ_n`)**: `n2_sub_13n_add_16_threshold`,
  `strictAdjOrbitIneq_of_meanComp_le_two`, `strictAdjOrbitIneq`, and `adjOrbitIneq` ($n \ge 3$).
* **Section 7.2 (`DIS_n`)**: `disjointDelta_ge_of_ge_651` ($\Delta(n) \ge 12065893 / 1300000000$),
  `disjointDelta_ge_sharper_of_ge_651` ($\Delta(n) \ge 87 / 1000$), `disjointDelta_pos_of_ge_651`,
  `strictDisOrbitIneq`, and `disOrbitIneq` ($n \ge 4$).
* **Theorem 1.1 (`\label{thm:main}`), Corollary 7.3 (`\label{cor:strict}`), and `UniformForest`
  bridges**: `forestProb_pairwiseNegCorr_complete`, `forestProb_strictPairwiseNegCorr_complete`,
  `completeFin_forestFinset_eq`, `completeFin_forestCount_eq`, `completeFin_forestEdgeCount_eq`,
  `completeFin_forestPairCount_eq`, `completeFin_forestProb_eq`, `completeFin_forestJointProb_eq`,
  `completeGraph_forestPairwiseNegCorrAt` (every $n : \mathbb{N}$),
  `completeGraph_forestStrictPairwiseNegCorrAt` ($n \ge 3$),
  `completeGraph_forestPairwiseNegCorrAt_fintype`,
  `completeGraph_forestStrictPairwiseNegCorrAt_fintype`,
  `uniformForestPMF_pairwiseNegCorr_complete`, `kahnWinklerConjecture_iff_noncomplete`, and
  `four_exact_orbit_counts` (`(38, 14, 4, 5)` with ratios `38 / 49` and `95 / 98`).
-/

public section

namespace Papers.arxiv_2609_26134

/-! ### Section 6: Unconditional degree-square bound (`\label{thm:D}`) and sharpness -/

/-- Theorem 6.1 (`\label{thm:D}`): $\mathbf{E}[D_n] \ge 5 n - \tfrac{29}{2}$ for every
$n \ge 24$. -/
theorem meanDegSq_ge {n : ℕ} (hn : 24 ≤ n) : 5 * (n : ℝ) - 29 / 2 ≤ meanDegSq n := by
  by_cases hn650 : n ≤ 650
  · exact meanDegSq_ge_650 hn hn650
  · exact meanDegSq_ge_of_ge_500 (fun _ hm ↦ normForestCount_le_seventeen_tenths hm) (by omega)

/-- Sharpness of Theorem 6.1 (`\label{thm:D}`): $\mathbf{E}[D_n] < 5 n - \tfrac{29}{2}$ for
every $7 \le n \le 23$. -/
theorem meanDegSq_sharpness {n : ℕ} (hn7 : 7 ≤ n) (hn23 : n ≤ 23) :
    meanDegSq n < 5 * (n : ℝ) - 29 / 2 :=
  meanDegSq_lt_of_seven_le_le_twentyThree hn7 hn23

/-! ### Section 7.1: Adjacent orbit (`\label{prop:adj}` and unconditional `ADJ_n`) -/

/-- Exact integer threshold for $n^2 - 13 n + 16 \ge 0$: fails at $n = 11$ ($11^2 - 13 \cdot 11 +
16 = -6 < 0$) and holds for all $n \ge 12$. -/
theorem n2_sub_13n_add_16_threshold :
    ((11 : ℤ) ^ 2 - 13 * 11 + 16 < 0) ∧
      (∀ n : ℕ, 12 ≤ n → (0 : ℤ) ≤ (n : ℤ) ^ 2 - 13 * (n : ℤ) + 16) := by
  refine ⟨by norm_num, fun n hn ↦ ?_⟩
  have h12 : (12 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hsq : (n : ℤ) ^ 2 - 13 * (n : ℤ) + 16 = ((n : ℤ) - 12) * ((n : ℤ) - 1) + 4 := by ring
  nlinarith

/-- Proposition 7.2 (`\label{prop:adj}`): if $n \ge 12$ and $\mathbf{E}[c_n] \le 2$, then the
adjacent-orbit inequality $\mathrm{(ADJ}_n\mathrm{)}$ holds strictly. -/
theorem strictAdjOrbitIneq_of_meanComp_le_two {n : ℕ} (hn : 12 ≤ n) (hμ : meanComp n ≤ 2) :
    StrictAdjOrbitIneq n := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hA_pos : (0 : ℝ) < (forestCount n : ℝ) := Nat.cast_pos.mpr (forestCount_pos n)
  have hE_pos : (0 : ℝ) < (edgeForestCount n : ℝ) :=
    Nat.cast_pos.mpr (edgeForestCount_pos hn2)
  have hnr : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hterm : 2 * ((n : ℝ) - 2) * (adjForestCount n : ℝ) < 3 * (edgeForestCount n : ℝ) := by
    have hnat : ((2 * (n - 2) * adjForestCount n : ℕ) : ℝ) <
        ((3 * edgeForestCount n : ℕ) : ℝ) := by
      exact_mod_cast two_mul_sub_two_mul_adjForestCount_lt hn3
    push_cast [Nat.cast_sub hn2] at hnat
    exact hnat
  have hadj_lt : (adjForestCount n : ℝ) < 3 / (2 * ((n : ℝ) - 2)) * (edgeForestCount n : ℝ) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 2 * ((n : ℝ) - 2))]
    linarith [hterm]
  have hpoly : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 13 * (n : ℝ) + 16 := by
    have hsq : (n : ℝ) ^ 2 - 13 * (n : ℝ) + 16 = ((n : ℝ) - 12) * ((n : ℝ) - 1) + 4 := by ring
    nlinarith
  have hchoose : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hc := congrArg (Nat.cast (R := ℝ)) (two_mul_edgeCount_top n)
    rw [edgeCount_top, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc
    exact hc
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by nlinarith
  have hcmp : 3 / (2 * ((n : ℝ) - 2)) ≤ ((n : ℝ) - meanComp n) / (n.choose 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hchoose_pos]
    have h1 : 3 * (n.choose 2 : ℝ) ≤ 2 * ((n : ℝ) - 2) * ((n : ℝ) - 2) := by nlinarith
    have h2 : 2 * ((n : ℝ) - 2) * ((n : ℝ) - 2) ≤ 2 * ((n : ℝ) - 2) * ((n : ℝ) - meanComp n) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hEA : (edgeForestCount n : ℝ) / (forestCount n : ℝ) =
      ((n : ℝ) - meanComp n) / (n.choose 2 : ℝ) := edgeForestCount_div_forestCount_eq hn2
  have hmul : (adjForestCount n : ℝ) * (forestCount n : ℝ) < (edgeForestCount n : ℝ) ^ 2 := by
    calc (adjForestCount n : ℝ) * (forestCount n : ℝ)
        < (3 / (2 * ((n : ℝ) - 2)) * (edgeForestCount n : ℝ)) * (forestCount n : ℝ) :=
            mul_lt_mul_of_pos_right hadj_lt hA_pos
      _ ≤ (((n : ℝ) - meanComp n) / (n.choose 2 : ℝ) * (edgeForestCount n : ℝ)) *
            (forestCount n : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcmp hE_pos.le) hA_pos.le
      _ = ((edgeForestCount n : ℝ) / (forestCount n : ℝ) * (edgeForestCount n : ℝ)) *
            (forestCount n : ℝ) := by rw [← hEA]
      _ = (edgeForestCount n : ℝ) ^ 2 := by field_simp
  rw [strictAdjOrbitIneq_iff]
  exact_mod_cast hmul

/-- Unconditional strict adjacent-orbit inequality $\mathrm{(ADJ}_n\mathrm{)}$ for every
$n \ge 3$. -/
theorem strictAdjOrbitIneq {n : ℕ} (hn : 3 ≤ n) : StrictAdjOrbitIneq n := by
  by_cases hn12 : n ≤ 1200
  · exact strictAdjOrbitIneq_1200 hn hn12
  · exact strictAdjOrbitIneq_of_meanComp_le_two (by omega)
      (by linarith [(meanComp_ge_and_le (by omega : 651 ≤ n)).2])

/-- Unconditional adjacent-orbit inequality $\mathrm{(ADJ}_n\mathrm{)}$ for every $n \ge 3$. -/
theorem adjOrbitIneq {n : ℕ} (hn : 3 ≤ n) : AdjOrbitIneq n :=
  (strictAdjOrbitIneq hn).adjOrbitIneq

/-! ### Section 7.2: Disjoint orbit (`DIS_n` and quantitative $\Delta$-margins) -/

/-- Explicit disjoint-orbit gap lower bound $\Delta(n) \ge \frac{12065893}{1300000000} > 0.00928$
for every $n \ge 651$ using the conservative threshold $2.99$. -/
theorem disjointDelta_ge_of_ge_651 {n : ℕ} (hn : 651 ≤ n) :
    (12065893 / 1300000000 : ℝ) ≤ disjointDelta n := by
  have hD : 5 * (n : ℝ) - 29 / 2 ≤ meanDegSq n := meanDegSq_ge (by omega)
  obtain ⟨hμ_lo, hμ_hi⟩ := meanComp_ge_and_le hn
  have hμ1 : 1 ≤ meanComp n := by linarith
  have hμ2 : meanComp n ≤ 2 := by linarith
  have hC2 : secondMomentComp n ≤ 299 / 100 :=
    (secondMomentComp_le hn).trans (by norm_num)
  have hrem_le : deltaRem n (meanComp n) ≤ 22 / 650 := by
    have hr := (deltaRem_pos_and_le (by omega : 4 ≤ n) hμ1 hμ2).2
    have hn_r : (651 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hr.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hpoly : (14819 / 10 ^ 4 : ℝ) ^ 2 ≤ (meanComp n) ^ 2 := by nlinarith
  have hbound : (-29 / 2 : ℝ) + 2 + 9 * (14819 / 10 ^ 4) + (14819 / 10 ^ 4) ^ 2 -
      299 / 100 - 22 / 650 = 12065893 / 1300000000 := by
    have hq : (((-29 / 2 : ℚ) + 2 + 9 * (14819 / 10 ^ 4) + (14819 / 10 ^ 4) ^ 2 -
        299 / 100 - 22 / 650 : ℚ) : ℝ) = ((12065893 / 1300000000 : ℚ) : ℝ) := by
      rw [assemblyDeltaBound_eq]
    push_cast at hq; exact hq
  rw [disjointDelta_eq_comp_moments (by omega)]
  linarith

/-- Sharper disjoint-orbit gap lower bound $\Delta(n) \ge 0.0870$ ($113075893 / 1300000000$
using `secondMomentComp_le`, and $> 0.0870$ using the exact `4 * 1.538952^2 + 4 * 1.538952 - 2`
remainder bound at $n \ge 651$) for every $n \ge 651$. -/
theorem disjointDelta_ge_sharper_of_ge_651 {n : ℕ} (hn : 651 ≤ n) :
    (113075893 / 1300000000 : ℝ) ≤ disjointDelta n ∧ (87 / 10 ^ 3 : ℝ) ≤ disjointDelta n := by
  have hD : 5 * (n : ℝ) - 29 / 2 ≤ meanDegSq n := meanDegSq_ge (by omega)
  obtain ⟨hμ_lo, hμ_hi⟩ := meanComp_ge_and_le hn
  have hμ1 : 1 ≤ meanComp n := by linarith
  have hμ2 : meanComp n ≤ 2 := by linarith
  have hC2 : secondMomentComp n ≤ 29123 / 10 ^ 4 := secondMomentComp_le hn
  have hrem_le22 : deltaRem n (meanComp n) ≤ 22 / 650 := by
    have hr := (deltaRem_pos_and_le (by omega : 4 ≤ n) hμ1 hμ2).2
    have hn_r : (651 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hr.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hrem_tight : deltaRem n (meanComp n) ≤ 14 / 650 := by
    rw [deltaRem_def]
    have hn_r : (651 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum_le : (4 * (meanComp n) ^ 2 + 4 * meanComp n - 2) * (n : ℝ) - 6 * (meanComp n) ^ 2 ≤
        14 * (n : ℝ) := by
      have hm_le : 4 * (meanComp n) ^ 2 + 4 * meanComp n - 2 ≤ 14 := by nlinarith
      nlinarith [sq_nonneg (meanComp n)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    calc ((4 * (meanComp n) ^ 2 + 4 * meanComp n - 2) * (n : ℝ) - 6 * (meanComp n) ^ 2) /
            ((n : ℝ) * ((n : ℝ) - 1))
        ≤ (14 * (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 14 / ((n : ℝ) - 1) := by field_simp
      _ ≤ 14 / 650 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hpoly : (14819 / 10 ^ 4 : ℝ) ^ 2 ≤ (meanComp n) ^ 2 := by nlinarith
  rw [disjointDelta_eq_comp_moments (by omega)]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity $\Delta(n) > 0$ for every $n \ge 651$. -/
theorem disjointDelta_pos_of_ge_651 {n : ℕ} (hn : 651 ≤ n) : 0 < disjointDelta n :=
  lt_of_lt_of_le (by norm_num) (disjointDelta_ge_of_ge_651 hn)

/-- Unconditional strict disjoint-orbit inequality $\mathrm{(DIS}_n\mathrm{)}$ for every
$n \ge 4$. -/
theorem strictDisOrbitIneq {n : ℕ} (hn : 4 ≤ n) : StrictDisOrbitIneq n := by
  by_cases hn12 : n ≤ 1200
  · exact strictDisOrbitIneq_1200 hn hn12
  · exact (strictDisOrbitIneq_iff_disjointDelta_pos hn).mpr
      (disjointDelta_pos_of_ge_651 (by omega))

/-- Unconditional disjoint-orbit inequality $\mathrm{(DIS}_n\mathrm{)}$ for every $n \ge 4$. -/
theorem disOrbitIneq {n : ℕ} (hn : 4 ≤ n) : DisOrbitIneq n :=
  (strictDisOrbitIneq hn).disOrbitIneq

/-! ### Theorem 1.1 (`\label{thm:main}`), Corollary 7.3 (`\label{cor:strict}`), and bridges -/

/-- Exact pair counts and correlation ratios at $n = 4$ (Section 1.1):
$(A, N_e, N_{\mathrm{adj}}, N_{\mathrm{dis}}) = (38, 14, 4, 5)$, adjacent ratio $38 / 49$, and
disjoint ratio $95 / 98$. -/
theorem four_exact_orbit_counts :
    (forestCount 4 = 38 ∧ edgeForestCount 4 = 14 ∧
      adjForestCount 4 = 4 ∧ disForestCount 4 = 5) ∧
    ((adjForestCount 4 : ℝ) * (forestCount 4 : ℝ) / (edgeForestCount 4 : ℝ) ^ 2 = 38 / 49) ∧
    ((disForestCount 4 : ℝ) * (forestCount 4 : ℝ) / (edgeForestCount 4 : ℝ) ^ 2 = 95 / 98) := by
  obtain ⟨hA, hE, hAdj, hDis⟩ := forest_anchors_four_seven.1
  refine ⟨⟨hA, hE, hAdj, hDis⟩, ?_, ?_⟩
  · rw [hA, hE, hAdj]; norm_num
  · rw [hA, hE, hDis]; norm_num

/-- Theorem 1.1 (`\label{thm:main}`) in `forestProb` form: for every $n \ge 2$ and every pair of
distinct edges $e \ne f$ of $K_n$,
$\mathbf{P}(e \in F_n \wedge f \in F_n) \le \mathbf{P}(e \in F_n)\mathbf{P}(f \in F_n)$. -/
theorem forestProb_pairwiseNegCorr_complete {n : ℕ}
    ⦃e f : Sym2 (Fin n)⦄ (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet)
    (hf : f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) (hef : e ≠ f) :
    forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) ≤
      forestProb n (fun F ↦ e ∈ F.edgeSet) * forestProb n (fun F ↦ f ∈ F.edgeSet) :=
  (pairwiseNegCorr_complete_iff_orbits n).mpr
    ⟨fun hn3 ↦ adjOrbitIneq hn3, fun hn4 ↦ disOrbitIneq hn4⟩ he hf hef

/-- Corollary 7.3 (`\label{cor:strict}`) in `forestProb` form: for every $n \ge 3$ and every pair
of distinct edges $e \ne f$ of $K_n$,
$\mathbf{P}(e \in F_n \wedge f \in F_n) < \mathbf{P}(e \in F_n)\mathbf{P}(f \in F_n)$. -/
theorem forestProb_strictPairwiseNegCorr_complete {n : ℕ} (hn : 3 ≤ n)
    ⦃e f : Sym2 (Fin n)⦄ (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet)
    (hf : f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) (hef : e ≠ f) :
    forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) <
      forestProb n (fun F ↦ e ∈ F.edgeSet) * forestProb n (fun F ↦ f ∈ F.edgeSet) :=
  (strictPairwiseNegCorr_complete_iff_orbits hn).mpr
    ⟨strictAdjOrbitIneq hn, fun hn4 ↦ strictDisOrbitIneq hn4⟩ he hf hef

/-- Bridge from `(⊤ : SimpleGraph (Fin n)).forestFinset` to `completeForestFinset n`. -/
theorem completeFin_forestFinset_eq (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).forestFinset = completeForestFinset n := by
  ext F
  simp [SimpleGraph.mem_forestFinset_iff, mem_completeForestFinset_iff]

/-- Bridge from `(⊤ : SimpleGraph (Fin n)).forestCount` to `forestCount n`. -/
theorem completeFin_forestCount_eq (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).forestCount = forestCount n := by
  rw [SimpleGraph.forestCount_def, forestCount_def, completeFin_forestFinset_eq]

/-- Bridge from `(⊤ : SimpleGraph (Fin n)).forestEdgeCount e` to `forestsWithEdge n e`. -/
theorem completeFin_forestEdgeCount_eq (n : ℕ) (e : Sym2 (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).forestEdgeCount e = forestsWithEdge n e := by
  classical
  rw [SimpleGraph.forestEdgeCount_eq_card_filter, forestsWithEdge_def, completeFin_forestFinset_eq]

/-- Bridge from `(⊤ : SimpleGraph (Fin n)).forestPairCount e f` to `forestsWithPair n e f`. -/
theorem completeFin_forestPairCount_eq (n : ℕ) (e f : Sym2 (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).forestPairCount e f = forestsWithPair n e f := by
  classical
  rw [SimpleGraph.forestPairCount_eq_card_filter, forestsWithPair_def, completeFin_forestFinset_eq]

/-- Bridge from `(⊤ : SimpleGraph (Fin n)).forestProb e` to `forestProb n`. -/
theorem completeFin_forestProb_eq (n : ℕ) (e : Sym2 (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).forestProb e = forestProb n (fun F ↦ e ∈ F.edgeSet) := by
  rw [SimpleGraph.forestProb_def, forestProb_mem_edgeSet, completeFin_forestEdgeCount_eq,
    completeFin_forestCount_eq]

/-- Bridge from `(⊤ : SimpleGraph (Fin n)).forestJointProb e f` to `forestProb n`. -/
theorem completeFin_forestJointProb_eq (n : ℕ) (e f : Sym2 (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).forestJointProb e f =
      forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) := by
  rw [SimpleGraph.forestJointProb_def, forestProb_mem_edgeSet_pair, completeFin_forestPairCount_eq,
    completeFin_forestCount_eq]

/-- Theorem 1.1 (`\label{thm:main}`) on the canonical `PaperLib` carrier
`SimpleGraph.ForestPairwiseNegCorrAt` for every `n : ℕ` (vacuous for `n < 2`). -/
theorem completeGraph_forestPairwiseNegCorrAt (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).ForestPairwiseNegCorrAt := by
  rw [SimpleGraph.forestPairwiseNegCorrAt_iff]
  intro e f he hf hef
  rw [completeFin_forestJointProb_eq, completeFin_forestProb_eq, completeFin_forestProb_eq]
  exact forestProb_pairwiseNegCorr_complete he hf hef

/-- Corollary 7.3 (`\label{cor:strict}`) on the canonical `PaperLib` carrier
`SimpleGraph.ForestStrictPairwiseNegCorrAt` for every $n \ge 3$. -/
theorem completeGraph_forestStrictPairwiseNegCorrAt {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).ForestStrictPairwiseNegCorrAt := by
  rw [SimpleGraph.forestStrictPairwiseNegCorrAt_iff]
  intro e f he hf hef
  rw [completeFin_forestJointProb_eq, completeFin_forestProb_eq, completeFin_forestProb_eq]
  exact forestProb_strictPairwiseNegCorr_complete hn he hf hef

/-- Universe-polymorphic complete-graph specialisation of Theorem 1.1 (`\label{thm:main}`): for
any nonempty or empty finite type `V` with `Fintype V`,
`(⊤ : SimpleGraph V).ForestPairwiseNegCorrAt` holds unconditionally. -/
theorem completeGraph_forestPairwiseNegCorrAt_fintype (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).ForestPairwiseNegCorrAt := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := e
      map_rel_iff' := by simp [e] }
  exact (φ.forestPairwiseNegCorrAt_iff).mpr
    (completeGraph_forestPairwiseNegCorrAt (Fintype.card V))

/-- Universe-polymorphic complete-graph specialisation of Corollary 7.3 (`\label{cor:strict}`): for
any finite type `V` with `3 ≤ Fintype.card V`, `(⊤ : SimpleGraph V).ForestStrictPairwiseNegCorrAt`
holds unconditionally. -/
theorem completeGraph_forestStrictPairwiseNegCorrAt_fintype {V : Type*} [Fintype V]
    (hcard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).ForestStrictPairwiseNegCorrAt := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := e
      map_rel_iff' := by simp [e] }
  exact (φ.forestStrictPairwiseNegCorrAt_iff).mpr
    (completeGraph_forestStrictPairwiseNegCorrAt hcard)

/-- Explicit measure-theoretic form of Theorem 1.1 (`\label{thm:main}`) using
`SimpleGraph.uniformForestPMF` and `MeasureTheory.Measure.real`. -/
theorem uniformForestPMF_pairwiseNegCorr_complete {n : ℕ}
    ⦃e f : Sym2 (Fin n)⦄ (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet)
    (hf : f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) (hef : e ≠ f)
    [MeasurableSpace (SimpleGraph (Fin n))] [MeasurableSingletonClass (SimpleGraph (Fin n))] :
    (⊤ : SimpleGraph (Fin n)).uniformForestPMF.toMeasure.real
        {F : SimpleGraph (Fin n) | e ∈ F.edgeSet ∧ f ∈ F.edgeSet} ≤
      (⊤ : SimpleGraph (Fin n)).uniformForestPMF.toMeasure.real
          {F : SimpleGraph (Fin n) | e ∈ F.edgeSet} *
        (⊤ : SimpleGraph (Fin n)).uniformForestPMF.toMeasure.real
          {F : SimpleGraph (Fin n) | f ∈ F.edgeSet} := by
  rw [SimpleGraph.real_toMeasure_uniformForestPMF_pair,
    SimpleGraph.real_toMeasure_uniformForestPMF_edgeSet,
    SimpleGraph.real_toMeasure_uniformForestPMF_edgeSet]
  exact (SimpleGraph.forestPairwiseNegCorrAt_iff.mp
    (completeGraph_forestPairwiseNegCorrAt n)) he hf hef

/-- Equivalence relating the canonical open Kahn--Winkler conjecture
(`SimpleGraph.KahnWinklerConjecture`, `\label{conj:gw}`) to its non-complete restriction, showing
that Theorem 1.1 resolves the complete-graph case unconditionally. -/
theorem kahnWinklerConjecture_iff_noncomplete :
    SimpleGraph.KahnWinklerConjecture ↔
      ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
        G ≠ ⊤ → G.ForestPairwiseNegCorrAt := by
  rw [SimpleGraph.kahnWinklerConjecture_iff]
  refine ⟨fun h V _ G _ ↦ h V G, fun h V _ G ↦ ?_⟩
  by_cases hG : G = ⊤
  · subst hG; exact completeGraph_forestPairwiseNegCorrAt_fintype V
  · exact h V G hG

end Papers.arxiv_2609_26134
