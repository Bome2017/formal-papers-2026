module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poojan Shah, "Noisy k-means++ is Not too
   Noisy", arXiv:2608.02318, https://arxiv.org/abs/2608.02318. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02318.AdaptiveAdversary

import Papers.arxiv_2608_02318.SamplingGame

/-!
# Potential Analysis for Noisy $k$-Means++ (Section 4, Lemmas 4.1–4.6)

Formalization of Section 4 and Theorem 1.1 (`thm:main`) of Poojan Shah,
*"Noisy $k$-means++ is Not too Noisy"* (`arXiv:2608.02318`).

## Main definitions

- `coveredClusters`, `uncoveredClusters`, `coveredPoints`, `uncoveredPoints`, `uncoveredCount`,
  `wastedInd`: covered/uncovered optimal clusters and wasted-round indicator (Definition
  `def:cover-uncover`, `main.tex:749-763`).
- `uncoveredAvgCost`, `potential`: average uncovered cluster cost $\rho_j$ and wasted-round
  potential $\Psi_k = \sum_{j=2}^k I_j \rho_j$ (`main.tex:793-801`).
## Main results

- `first_center_cluster_bound`: Lemma `lem:first-center` (`main.tex:737-740`).
- `other_centers_cluster_bound`: Lemma `lem:other-centers` (`main.tex:742-745`).
- `covered_clusters_bound`: Lemma `lem:covered-clusters` (`main.tex:788-790`).
- `potential_upper_bound`: Lemma `lem:upper-bound-potential` (`main.tex:805-839`).
-/

public section

namespace Papers.arxiv_2608_02318

open MeasureTheory Filter
open scoped BigOperators ENNReal

section PartitionHelpers

variable {d : ℕ}

/-- Pointwise weighted bound for Lemma 4.1 (`lem:first-center`, `main.tex:737-740`):
for any nonempty cluster $A_\nu \subseteq X$ and $\varepsilon$-noisy uniform distribution $q$,
$\sum_{y \in A_\nu} q(y) \varphi(A_\nu, \{y\}) \le 2r (\sum_{y \in A_\nu} q(y))
\mathrm{OPT}_1(A_\nu)$. -/
theorem sum_noisy_uniform_mul_kmeansCost_le {X Aν : Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hsub : Aν ⊆ X) (hAν : Aν.Nonempty) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hq : IsNoisyDist X (uniformDist X) q ε) :
    ∑ y ∈ Aν, q y * kmeansCost Aν {y} ≤
      2 * noiseRatio ε * (∑ y ∈ Aν, q y) * optCost Aν 1 := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    have hXne : X.Nonempty := hAν.mono hsub
    exact_mod_cast hXne.card_pos
  have hupper : ∑ y ∈ Aν, q y * kmeansCost Aν {y} ≤
      ((1 + ε) / (X.card : ℝ)) * (2 * (Aν.card : ℝ) * optCost Aν 1) := by
    calc
      ∑ y ∈ Aν, q y * kmeansCost Aν {y}
          ≤ ∑ y ∈ Aν, ((1 + ε) * uniformDist X y) * kmeansCost Aν {y} := by
            refine Finset.sum_le_sum fun y hy ↦
              mul_le_mul_of_nonneg_right (hq.upper y (hsub hy)) (kmeansCost_nonneg _ _)
      _ = ((1 + ε) / (X.card : ℝ)) * ∑ y ∈ Aν, kmeansCost Aν {y} := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [uniformDist_of_mem (hsub hy)]
            ring
      _ = ((1 + ε) / (X.card : ℝ)) * (2 * (Aν.card : ℝ) * optCost Aν 1) := by
            rw [sum_kmeansCost_singleton_eq_two_mul hAν, optCost_one_eq_centroid hAν]
  have hlower : (1 - ε) * ((Aν.card : ℝ) / (X.card : ℝ)) ≤ ∑ y ∈ Aν, q y := by
    calc
      (1 - ε) * ((Aν.card : ℝ) / (X.card : ℝ))
          = ∑ y ∈ Aν, (1 - ε) * uniformDist X y := by
            have heq : ∀ y ∈ Aν, (1 - ε) * uniformDist X y = (1 - ε) * (X.card : ℝ)⁻¹ :=
              fun y hy ↦ by rw [uniformDist_of_mem (hsub hy)]
            rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ ∑ y ∈ Aν, q y := Finset.sum_le_sum fun y hy ↦ hq.lower y (hsub hy)
  have heq : ((1 + ε) / (X.card : ℝ)) * (2 * (Aν.card : ℝ) * optCost Aν 1) =
      2 * noiseRatio ε * ((1 - ε) * ((Aν.card : ℝ) / (X.card : ℝ))) * optCost Aν 1 := by
    rw [noiseRatio_eq]
    field_simp [ne_of_gt h1m, ne_of_gt hXpos]
  have hfactor_nn : 0 ≤ 2 * noiseRatio ε * optCost Aν 1 := by
    have hr := one_le_noiseRatio hε0 hε1
    have ho := optCost_nonneg Aν 1
    positivity
  calc
    ∑ y ∈ Aν, q y * kmeansCost Aν {y}
        ≤ 2 * noiseRatio ε * ((1 - ε) * ((Aν.card : ℝ) / (X.card : ℝ))) * optCost Aν 1 := by
          rwa [← heq]
    _ ≤ 2 * noiseRatio ε * (∑ y ∈ Aν, q y) * optCost Aν 1 := by
          have := mul_le_mul_of_nonneg_left hlower hfactor_nn
          linarith

/-- Classic Arthur–Vassilvitskii weighted triangle inequality on a cluster $A_\nu$:
$\sum_{y \in A_\nu} \varphi(y, C) \varphi(A_\nu, C \cup \{y\}) \le
8 \varphi(A_\nu, C) \mathrm{OPT}_1(A_\nu)$. -/
theorem sum_pointCost_mul_kmeansCost_insert_le {Aν C : Finset (EuclideanSpace ℝ (Fin d))}
    (hAν : Aν.Nonempty) (hC : C.Nonempty) :
    ∑ y ∈ Aν, pointCost y C * kmeansCost Aν (insert y C) ≤
      8 * kmeansCost Aν C * optCost Aν 1 := by
  have hAcard : (0 : ℝ) < (Aν.card : ℝ) := by exact_mod_cast hAν.card_pos
  have hpoint : ∀ y ∈ Aν,
      (Aν.card : ℝ) * pointCost y C ≤ 2 * kmeansCost Aν {y} + 2 * kmeansCost Aν C := by
    intro y _
    have htri : ∀ x ∈ Aν, pointCost y C ≤ 2 * ‖x - y‖ ^ 2 + 2 * pointCost x C := by
      intro x _
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_pointCost_eq x hC
      have hpc : pointCost y C ≤ ‖y - c‖ ^ 2 := pointCost_le y hc_mem
      have hnorm : ‖y - c‖ ≤ ‖x - y‖ + ‖x - c‖ := by
        have hsub : y - c = (y - x) + (x - c) := by abel
        rw [hsub, norm_sub_rev x y]
        exact norm_add_le (y - x) (x - c)
      have hsq : ‖y - c‖ ^ 2 ≤ (‖x - y‖ + ‖x - c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : (‖x - y‖ + ‖x - c‖) ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖x - c‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x - y‖ - ‖x - c‖)]
      rw [hc_eq]
      linarith
    have hsum := Finset.sum_le_sum htri
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← kmeansCost_singleton_right, ← kmeansCost_eq_sum] at hsum
    exact hsum
  have hterm : ∀ y ∈ Aν,
      pointCost y C * kmeansCost Aν (insert y C) ≤
        (4 / (Aν.card : ℝ)) * kmeansCost Aν C * kmeansCost Aν {y} := by
    intro y hy
    have hle1 : kmeansCost Aν (insert y C) ≤ kmeansCost Aν C :=
      kmeansCost_anti Aν hC (Finset.subset_insert y C)
    have hle2 : kmeansCost Aν (insert y C) ≤ kmeansCost Aν {y} :=
      kmeansCost_anti Aν (Finset.singleton_nonempty y)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self y C))
    have hpc_le : pointCost y C ≤
        (2 / (Aν.card : ℝ)) * kmeansCost Aν {y} + (2 / (Aν.card : ℝ)) * kmeansCost Aν C := by
      have hp := hpoint y hy
      rw [show (2 / (Aν.card : ℝ)) * kmeansCost Aν {y} + (2 / (Aν.card : ℝ)) * kmeansCost Aν C =
        (2 * kmeansCost Aν {y} + 2 * kmeansCost Aν C) / (Aν.card : ℝ) by ring]
      exact (le_div_iff₀ hAcard).mpr (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hpc_le (kmeansCost_nonneg Aν (insert y C))
    have h2 : (2 / (Aν.card : ℝ)) * kmeansCost Aν {y} * kmeansCost Aν (insert y C) ≤
        (2 / (Aν.card : ℝ)) * kmeansCost Aν {y} * kmeansCost Aν C :=
      mul_le_mul_of_nonneg_left hle1 (mul_nonneg (by positivity) (kmeansCost_nonneg _ _))
    have h3 : (2 / (Aν.card : ℝ)) * kmeansCost Aν C * kmeansCost Aν (insert y C) ≤
        (2 / (Aν.card : ℝ)) * kmeansCost Aν C * kmeansCost Aν {y} :=
      mul_le_mul_of_nonneg_left hle2 (mul_nonneg (by positivity) (kmeansCost_nonneg _ _))
    have hdist :
        ((2 / (Aν.card : ℝ)) * kmeansCost Aν {y} + (2 / (Aν.card : ℝ)) * kmeansCost Aν C) *
          kmeansCost Aν (insert y C) =
        (2 / (Aν.card : ℝ)) * kmeansCost Aν {y} * kmeansCost Aν (insert y C) +
          (2 / (Aν.card : ℝ)) * kmeansCost Aν C * kmeansCost Aν (insert y C) := by ring
    have hsum4 :
        (2 / (Aν.card : ℝ)) * kmeansCost Aν {y} * kmeansCost Aν C +
          (2 / (Aν.card : ℝ)) * kmeansCost Aν C * kmeansCost Aν {y} =
        (4 / (Aν.card : ℝ)) * kmeansCost Aν C * kmeansCost Aν {y} := by ring
    linarith
  calc
    ∑ y ∈ Aν, pointCost y C * kmeansCost Aν (insert y C)
        ≤ ∑ y ∈ Aν, (4 / (Aν.card : ℝ)) * kmeansCost Aν C * kmeansCost Aν {y} :=
          Finset.sum_le_sum hterm
    _ = (4 / (Aν.card : ℝ)) * kmeansCost Aν C * ∑ y ∈ Aν, kmeansCost Aν {y} := by
          rw [Finset.mul_sum]
    _ = (4 / (Aν.card : ℝ)) * kmeansCost Aν C * (2 * (Aν.card : ℝ) * optCost Aν 1) := by
          rw [sum_kmeansCost_singleton_eq_two_mul hAν, optCost_one_eq_centroid hAν]
    _ = 8 * kmeansCost Aν C * optCost Aν 1 := by
          field_simp [ne_of_gt hAcard]
          ring

/-- Pointwise weighted bound for Lemma 4.2 (`lem:other-centers`, `main.tex:742-745`):
for any nonempty cluster $A_\nu \subseteq X$, nonempty center set $C$ with $\varphi(X, C) > 0$,
and $\varepsilon$-noisy $D^2$-distribution $q$,
$\sum_{y \in A_\nu} q(y) \varphi(A_\nu, C \cup \{y\}) \le
8r (\sum_{y \in A_\nu} q(y)) \mathrm{OPT}_1(A_\nu)$. -/
theorem sum_noisy_d2_mul_kmeansCost_insert_le {X Aν C : Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hsub : Aν ⊆ X) (hAν : Aν.Nonempty) (hC : C.Nonempty)
    (hXpos : 0 < kmeansCost X C) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hq : IsNoisyDist X (d2Prob X C) q ε) :
    ∑ y ∈ Aν, q y * kmeansCost Aν (insert y C) ≤
      8 * noiseRatio ε * (∑ y ∈ Aν, q y) * optCost Aν 1 := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hupper : ∑ y ∈ Aν, q y * kmeansCost Aν (insert y C) ≤
      ((1 + ε) / kmeansCost X C) * (8 * kmeansCost Aν C * optCost Aν 1) := by
    calc
      ∑ y ∈ Aν, q y * kmeansCost Aν (insert y C)
          ≤ ∑ y ∈ Aν, ((1 + ε) * d2Prob X C y) * kmeansCost Aν (insert y C) := by
            refine Finset.sum_le_sum fun y hy ↦
              mul_le_mul_of_nonneg_right (hq.upper y (hsub hy)) (kmeansCost_nonneg _ _)
      _ = ((1 + ε) / kmeansCost X C) * ∑ y ∈ Aν, pointCost y C * kmeansCost Aν (insert y C) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [d2Prob_of_mem (hsub hy)]
            ring
      _ ≤ ((1 + ε) / kmeansCost X C) * (8 * kmeansCost Aν C * optCost Aν 1) :=
            mul_le_mul_of_nonneg_left (sum_pointCost_mul_kmeansCost_insert_le hAν hC)
              (div_nonneg (by linarith) (le_of_lt hXpos))
  have hlower : (1 - ε) * (kmeansCost Aν C / kmeansCost X C) ≤ ∑ y ∈ Aν, q y := by
    calc
      (1 - ε) * (kmeansCost Aν C / kmeansCost X C)
          = ∑ y ∈ Aν, (1 - ε) * d2Prob X C y := by
            rw [kmeansCost_eq_sum, Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [d2Prob_of_mem (hsub hy)]
      _ ≤ ∑ y ∈ Aν, q y := Finset.sum_le_sum fun y hy ↦ hq.lower y (hsub hy)
  have heq : ((1 + ε) / kmeansCost X C) * (8 * kmeansCost Aν C * optCost Aν 1) =
      8 * noiseRatio ε * ((1 - ε) * (kmeansCost Aν C / kmeansCost X C)) * optCost Aν 1 := by
    rw [noiseRatio_eq]
    field_simp [ne_of_gt h1m, ne_of_gt hXpos]
  have hfactor_nn : 0 ≤ 8 * noiseRatio ε * optCost Aν 1 := by
    have hr := one_le_noiseRatio hε0 hε1
    have ho := optCost_nonneg Aν 1
    positivity
  calc
    ∑ y ∈ Aν, q y * kmeansCost Aν (insert y C)
        ≤ 8 * noiseRatio ε * ((1 - ε) * (kmeansCost Aν C / kmeansCost X C)) * optCost Aν 1 := by
          rwa [← heq]
    _ ≤ 8 * noiseRatio ε * (∑ y ∈ Aν, q y) * optCost Aν 1 := by
          have := mul_le_mul_of_nonneg_left hlower hfactor_nn
          linarith

end PartitionHelpers

section CoverDefinitions

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ} {ε : ℝ}

/-- **Definition 4.3 (`def:cover-uncover`, `main.tex:749-763`)**: Indices of optimal clusters
covered after round $j$: $\mathcal{H}_j = \{\nu : C_j \cap A_\nu \neq \emptyset\}$. -/
noncomputable def coveredClusters (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun ν : Fin k ↦ (P.centers j ω ∩ A ν).Nonempty

/-- **Definition 4.3 (`def:cover-uncover`)**: Indices of optimal clusters uncovered after round $j$:
$\mathcal{U}_j = \{\nu : C_j \cap A_\nu = \emptyset\}$. -/
noncomputable def uncoveredClusters (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun ν : Fin k ↦ ¬ (P.centers j ω ∩ A ν).Nonempty

/-- **Definition 4.3 (`def:cover-uncover`)**: Points in covered optimal clusters after round $j$:
$H_j = \bigcup_{\nu \in \mathcal{H}_j} A_\nu$. -/
noncomputable def coveredPoints (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (coveredClusters P A j ω).biUnion A

/-- **Definition 4.3 (`def:cover-uncover`)**: Points in uncovered optimal clusters after round $j$:
$U_j = \bigcup_{\nu \in \mathcal{U}_j} A_\nu$. -/
noncomputable def uncoveredPoints (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (uncoveredClusters P A j ω).biUnion A

/-- **Definition 4.3 (`def:cover-uncover`)**: Number of uncovered optimal clusters after round $j$:
$u_j = |\mathcal{U}_j|$. -/
noncomputable def uncoveredCount (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) : ℕ :=
  (uncoveredClusters P A j ω).card

/-- **Definition 4.3 (`def:cover-uncover`, `main.tex:757-760`)**: Wasted-round indicator
$I_j = \mathbf{1}\{Y_j \in H_{j-1}\}$ for $1 \le j \le k$ (and $0$ outside $[1, k]$). -/
noncomputable def wastedInd (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if h : 1 ≤ j ∧ j ≤ k then
    if P.Y ⟨j - 1, by omega⟩ ω ∈ coveredPoints P A (j - 1) ω then 1 else 0
  else 0

/-- Average clustering cost of uncovered clusters after round $j$ (`main.tex:793-799`):
$\rho_j = \varphi(U_j, C_j) / u_j$ if $u_j > 0$, and $0$ if $u_j = 0$. -/
noncomputable def uncoveredAvgCost (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) : ℝ :=
  if uncoveredCount P A j ω = 0 then 0
  else kmeansCost (uncoveredPoints P A j ω) (P.centers j ω) / (uncoveredCount P A j ω : ℝ)

/-- Wasted-round potential $\Psi_k = \sum_{j=2}^k I_j \rho_j$ (`main.tex:800`). -/
noncomputable def potential (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 2 k, wastedInd P A j ω * uncoveredAvgCost P A j ω

theorem mem_coveredClusters (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) (ν : Fin k) :
    ν ∈ coveredClusters P A j ω ↔ (P.centers j ω ∩ A ν).Nonempty := by
  classical
  simp [coveredClusters]

theorem mem_uncoveredClusters (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) (ν : Fin k) :
    ν ∈ uncoveredClusters P A j ω ↔ ¬ (P.centers j ω ∩ A ν).Nonempty := by
  classical
  simp [uncoveredClusters]

theorem coveredClusters_eq_filter (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω)
    [DecidablePred fun ν : Fin k ↦ (P.centers j ω ∩ A ν).Nonempty] :
    coveredClusters P A j ω =
      Finset.univ.filter fun ν : Fin k ↦ (P.centers j ω ∩ A ν).Nonempty := by
  ext ν
  simp [mem_coveredClusters]

theorem uncoveredClusters_eq_filter (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω)
    [DecidablePred fun ν : Fin k ↦ ¬ (P.centers j ω ∩ A ν).Nonempty] :
    uncoveredClusters P A j ω =
      Finset.univ.filter fun ν : Fin k ↦ ¬ (P.centers j ω ∩ A ν).Nonempty := by
  ext ν
  simp [mem_uncoveredClusters]

theorem coveredPoints_eq_biUnion (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    coveredPoints P A j ω = (coveredClusters P A j ω).biUnion A := by
  classical
  rfl

theorem uncoveredPoints_eq_biUnion (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    uncoveredPoints P A j ω = (uncoveredClusters P A j ω).biUnion A := by
  classical
  rfl

theorem uncoveredCount_eq_card (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    uncoveredCount P A j ω = (uncoveredClusters P A j ω).card := by rfl

theorem wastedInd_of_mem (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (ω : Ω) :
    wastedInd P A j ω =
      if P.Y ⟨j - 1, by omega⟩ ω ∈ coveredPoints P A (j - 1) ω then 1 else 0 := by
  classical
  unfold wastedInd
  have hcond : 1 ≤ j ∧ j ≤ k := ⟨hj1, hjk⟩
  simp only [hcond, and_self, ↓reduceDIte]

theorem uncoveredAvgCost_eq_ite (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    uncoveredAvgCost P A j ω =
      if uncoveredCount P A j ω = 0 then 0
      else kmeansCost (uncoveredPoints P A j ω) (P.centers j ω) /
        (uncoveredCount P A j ω : ℝ) := by rfl

theorem potential_eq_sum (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ω : Ω) :
    potential P A ω = ∑ j ∈ Finset.Icc 2 k, wastedInd P A j ω * uncoveredAvgCost P A j ω := by
  rfl

/-- Pull-out identity for round-$j$ step expectations against any bounded $\mathcal{F}_j$-measurable
family `f ω x`:
$\int_E f(\omega, Y_{j+1}(\omega))\,d\mu =
\int_E \sum_{x \in X} q_{j+1}(\omega, x) f(\omega, x)\,d\mu$. -/
theorem NoisyKMeansProcess.setIntegral_eval_Y_eq [IsFiniteMeasure μ]
    (P : NoisyKMeansProcess μ X k ε) (j : Fin k)
    {E : Set Ω} (hE : MeasurableSet[P.ℱ j.1] E)
    (f : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : ∀ x ∈ X, Measurable[P.ℱ j.1] (fun ω ↦ f ω x))
    (hf_bdd : ∀ x ∈ X, ∃ M : ℝ, ∀ ω, |f ω x| ≤ M) :
    ∫ ω in E, f ω (P.Y j ω) ∂μ = ∫ ω in E, (∑ x ∈ X, P.q j ω x * f ω x) ∂μ := by
  classical
  have hpoint : ∀ ω, f ω (P.Y j ω) =
      ∑ x ∈ X, (if P.Y j ω = x then (1 : ℝ) else 0) * f ω x := fun ω ↦ by
    rw [Finset.sum_eq_single (P.Y j ω)]
    · simp
    · intro x _ hne
      simp [Ne.symm hne]
    · intro hnot; exact absurd (P.hY_mem j ω) hnot
  have hterm_int : ∀ x ∈ X,
      IntegrableOn (fun ω ↦ (if P.Y j ω = x then (1 : ℝ) else 0) * f ω x) E μ := fun x hx ↦ by
    obtain ⟨M, hM⟩ := hf_bdd x hx
    have hI_meas : Measurable (fun ω ↦ if P.Y j ω = x then (1 : ℝ) else 0) :=
      measurable_const.ite (P.ℱ.le (j.1 + 1) _ (P.hY_meas j x)) measurable_const
    have hf_m : Measurable (fun ω ↦ f ω x) := (hf_meas x hx).mono (P.ℱ.le j.1) le_rfl
    refine (Integrable.of_bound (hI_meas.mul hf_m).aestronglyMeasurable (max M 0)
      (ae_of_all _ fun ω ↦ ?_)).integrableOn
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    split_ifs
    · simp only [abs_one, one_mul]; exact le_trans (hM ω) (le_max_left M 0)
    · simp only [abs_zero, zero_mul]; exact le_max_right M 0
  have hq_int : ∀ x ∈ X, IntegrableOn (fun ω ↦ P.q j ω x * f ω x) E μ := fun x hx ↦ by
    obtain ⟨M, hM⟩ := hf_bdd x hx
    have hq_m : Measurable (fun ω ↦ P.q j ω x) := (P.hq_meas j x).mono (P.ℱ.le j.1) le_rfl
    have hf_m : Measurable (fun ω ↦ f ω x) := (hf_meas x hx).mono (P.ℱ.le j.1) le_rfl
    refine (Integrable.of_bound (hq_m.mul hf_m).aestronglyMeasurable (max M 0)
      (ae_of_all _ fun ω ↦ ?_)).integrableOn
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.q_nonneg j ω x)]
    calc
      P.q j ω x * |f ω x| ≤ 1 * max M 0 :=
        mul_le_mul (P.q_le_one j ω x) (le_trans (hM ω) (le_max_left M 0)) (abs_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  simp_rw [hpoint]
  rw [MeasureTheory.integral_finsetSum X hterm_int, MeasureTheory.integral_finsetSum X hq_int]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hI_meas : Measurable (fun ω ↦ if P.Y j ω = x then (1 : ℝ) else 0) :=
    measurable_const.ite (P.ℱ.le (j.1 + 1) _ (P.hY_meas j x)) measurable_const
  have hI_bdd : ∃ C : ℝ, ∀ ω, |if P.Y j ω = x then (1 : ℝ) else 0| ≤ C :=
    ⟨1, fun ω ↦ by split_ifs <;> norm_num⟩
  exact setIntegral_mul_of_condExp_ae_eq (P.ℱ.le j.1)
    (hf_meas x hx) (hf_bdd x hx) hI_meas hI_bdd (P.hcond_sample j x) hE

private theorem coveredClusters_disjoint_uncovered (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    Disjoint (coveredClusters P A j ω) (uncoveredClusters P A j ω) := by
  classical
  rw [Finset.disjoint_left]
  intro ν h1 h2
  simp only [coveredClusters, uncoveredClusters, Finset.mem_filter, Finset.mem_univ,
    true_and] at h1 h2
  exact h2 h1

theorem coveredClusters_union_uncovered (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    coveredClusters P A j ω ∪ uncoveredClusters P A j ω = Finset.univ := by
  classical
  ext ν
  simp only [coveredClusters, uncoveredClusters, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  exact em _

private theorem covered_add_uncovered_card (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    (coveredClusters P A j ω).card + uncoveredCount P A j ω = k := by
  unfold uncoveredCount
  rw [← Finset.card_union_of_disjoint (coveredClusters_disjoint_uncovered P A j ω),
    coveredClusters_union_uncovered, Finset.card_univ, Fintype.card_fin]

theorem coveredPoints_union_uncoveredPoints (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    (j : ℕ) (ω : Ω) :
    coveredPoints P A j ω ∪ uncoveredPoints P A j ω = X := by
  classical
  unfold coveredPoints uncoveredPoints
  rw [← Finset.union_biUnion, coveredClusters_union_uncovered, hA.biUnion_eq]

theorem coveredPoints_disjoint_uncoveredPoints (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    (j : ℕ) (ω : Ω) :
    Disjoint (coveredPoints P A j ω) (uncoveredPoints P A j ω) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxH hxU
  obtain ⟨ν₁, hν₁, hx₁⟩ := Finset.mem_biUnion.mp hxH
  obtain ⟨ν₂, hν₂, hx₂⟩ := Finset.mem_biUnion.mp hxU
  have hne : ν₁ ≠ ν₂ := fun heq ↦
    Finset.disjoint_left.mp (coveredClusters_disjoint_uncovered P A j ω) hν₁ (heq ▸ hν₂)
  exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne) hx₁ hx₂

theorem kmeansCost_eq_covered_add_uncovered (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    (j : ℕ) (ω : Ω) (C : Finset (EuclideanSpace ℝ (Fin d))) :
    kmeansCost X C =
      kmeansCost (coveredPoints P A j ω) C + kmeansCost (uncoveredPoints P A j ω) C := by
  classical
  have hunion := coveredPoints_union_uncoveredPoints P hA j ω
  have hdisj := coveredPoints_disjoint_uncoveredPoints P hA j ω
  calc
    kmeansCost X C = kmeansCost (coveredPoints P A j ω ∪ uncoveredPoints P A j ω) C := by
      rw [hunion]
    _ = kmeansCost (coveredPoints P A j ω) C + kmeansCost (uncoveredPoints P A j ω) C :=
      kmeansCost_union_disjoint hdisj C

theorem uncoveredCount_ge (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    (j : ℕ) (ω : Ω) :
    k - j ≤ uncoveredCount P A j ω := by
  classical
  have hcov_le : (coveredClusters P A j ω).card ≤ j := by
    have hpick : ∀ ν : coveredClusters P A j ω, ∃ x ∈ P.centers j ω, x ∈ A ν.1 := fun ν ↦ by
      have hne := (Finset.mem_filter.mp ν.2).2
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    choose f hfC hfA using hpick
    have hinj : Function.Injective (fun ν : coveredClusters P A j ω ↦
        (⟨f ν, hfC ν⟩ : P.centers j ω)) := by
      intro ν₁ ν₂ h
      have hf_eq : f ν₁ = f ν₂ := congrArg Subtype.val h
      by_contra hne
      have hne' : ν₁.1 ≠ ν₂.1 := fun h1 ↦ hne (Subtype.ext h1)
      exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne') (hfA ν₁) (hf_eq ▸ hfA ν₂)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_coe] at hcard
    exact le_trans hcard (P.centers_card_le j ω)
  have hsum := covered_add_uncovered_card P A j ω
  omega

private theorem coveredClusters_zero (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ω : Ω) :
    coveredClusters P A 0 ω = ∅ := by
  classical
  ext ν
  simp [coveredClusters, P.centers_zero]

private theorem coveredClusters_mono (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (ω : Ω) :
    coveredClusters P A j₁ ω ⊆ coveredClusters P A j₂ ω := by
  classical
  intro ν hν
  simp only [coveredClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
  exact hν.mono (Finset.inter_subset_inter_right (P.centers_mono h ω))

private theorem uncoveredClusters_anti (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (ω : Ω) :
    uncoveredClusters P A j₂ ω ⊆ uncoveredClusters P A j₁ ω := by
  classical
  intro ν hν
  simp only [uncoveredClusters, Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
  intro hne
  exact hν (hne.mono (Finset.inter_subset_inter_right (P.centers_mono h ω)))

theorem uncoveredPoints_anti (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (ω : Ω) :
    uncoveredPoints P A j₂ ω ⊆ uncoveredPoints P A j₁ ω := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left A (uncoveredClusters_anti P A h ω)

theorem exists_unique_cluster_of_mem {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    (hA : IsOptimalPartition X k A) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ∃! ν : Fin k, x ∈ A ν := by
  rw [← hA.biUnion_eq] at hx
  obtain ⟨ν, -, hxν⟩ := Finset.mem_biUnion.mp hx
  refine ⟨ν, hxν, fun ν' hxν' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne) hxν' hxν

theorem uncoveredClusters_succ_of_mem_covered (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    {j : ℕ} (hj : j < k) (ω : Ω) (hmem : P.Y ⟨j, hj⟩ ω ∈ coveredPoints P A j ω) :
    uncoveredClusters P A (j + 1) ω = uncoveredClusters P A j ω := by
  classical
  ext ν
  simp only [uncoveredClusters, Finset.mem_filter, Finset.mem_univ, true_and, P.centers_succ hj ω]
  constructor
  · intro h hne
    exact h (hne.mono (Finset.inter_subset_inter_right (Finset.subset_insert _ _)))
  · intro h ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_insert] at hx
    rcases hx.1 with rfl | hxC
    · obtain ⟨ν', hν'cov, hYν'⟩ := Finset.mem_biUnion.mp hmem
      have heq : ν = ν' := by
        by_contra hne
        exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne) hx.2 hYν'
      have hcov := (Finset.mem_filter.mp hν'cov).2
      exact h (heq ▸ hcov)
    · exact h ⟨x, Finset.mem_inter.mpr ⟨hxC, hx.2⟩⟩

theorem uncoveredClusters_succ_of_mem_uncovered (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    {j : ℕ} (hj : j < k) (ω : Ω) {νstar : Fin k}
    (hY : P.Y ⟨j, hj⟩ ω ∈ A νstar) :
    uncoveredClusters P A (j + 1) ω = (uncoveredClusters P A j ω).erase νstar := by
  classical
  ext ν
  simp only [Finset.mem_erase, uncoveredClusters, Finset.mem_filter, Finset.mem_univ, true_and,
    P.centers_succ hj ω]
  constructor
  · intro h
    refine ⟨?_, fun hne ↦ h (hne.mono (Finset.inter_subset_inter_right (Finset.subset_insert _ _)))⟩
    intro heq
    exact h ⟨P.Y ⟨j, hj⟩ ω, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, heq ▸ hY⟩⟩
  · rintro ⟨hne, h⟩ ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_insert] at hx
    rcases hx.1 with rfl | hxC
    · exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne) hx.2 hY
    · exact h ⟨x, Finset.mem_inter.mpr ⟨hxC, hx.2⟩⟩

/-- Counting identity $u_k = \sum_{s=2}^k I_s$ (`main.tex:1019-1024`). -/
theorem uncoveredCount_final_eq_sum_wasted (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A) (ω : Ω) :
    (uncoveredCount P A k ω : ℝ) = ∑ s ∈ Finset.Icc 2 k, wastedInd P A s ω := by
  classical
  have hmain : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (uncoveredCount P A j ω : ℝ) + (j : ℝ) =
        (k : ℝ) + ∑ s ∈ Finset.Icc 2 j, wastedInd P A s ω := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.reduceAdd, Finset.Icc_eq_empty (by omega : ¬(2 ≤ 1)), Finset.sum_empty,
          add_zero, Nat.cast_one]
        obtain ⟨ν₀, hν₀, huniq⟩ := exists_unique_cluster_of_mem hA (P.hY_mem ⟨0, P.hk1⟩ ω)
        have hcov1 : coveredClusters P A 1 ω = {ν₀} := by
          ext ν
          simp only [coveredClusters, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, P.centers_one ω]
          constructor
          · rintro ⟨x, hx⟩
            rw [Finset.mem_inter, Finset.mem_singleton] at hx
            exact huniq ν (hx.1 ▸ hx.2)
          · rintro rfl
            exact ⟨P.Y ⟨0, P.hk1⟩ ω, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hν₀⟩⟩
        have hsum := covered_add_uncovered_card P A 1 ω
        rw [hcov1, Finset.card_singleton] at hsum
        have : (1 : ℝ) + (uncoveredCount P A 1 ω : ℝ) = (k : ℝ) := by exact_mod_cast hsum
        linarith
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hmk : m < k := by omega
        have hih := ih hm1 (le_of_lt hmk)
        have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hW : wastedInd P A (m + 1) ω =
            if P.Y ⟨m, hmk⟩ ω ∈ coveredPoints P A m ω then 1 else 0 := by
          unfold wastedInd
          have hcond : 1 ≤ m + 1 ∧ m + 1 ≤ k := ⟨by omega, hjk⟩
          simp only [hcond, and_self, ↓reduceDIte, Nat.add_sub_cancel]
        rw [hW]
        by_cases hcov : P.Y ⟨m, hmk⟩ ω ∈ coveredPoints P A m ω
        · have hu_eq : uncoveredCount P A (m + 1) ω = uncoveredCount P A m ω := by
            unfold uncoveredCount
            rw [uncoveredClusters_succ_of_mem_covered P hA hmk ω hcov]
          simp only [hcov, ↓reduceIte, hu_eq, Nat.cast_add, Nat.cast_one]
          linarith
        · obtain ⟨νstar, hYν, _⟩ := exists_unique_cluster_of_mem hA (P.hY_mem ⟨m, hmk⟩ ω)
          have hν_uncov : νstar ∈ uncoveredClusters P A m ω := by
            simp only [uncoveredClusters, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hne
            apply hcov
            exact Finset.mem_biUnion.mpr ⟨νstar,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hYν⟩
          have hu_eq : uncoveredCount P A (m + 1) ω = uncoveredCount P A m ω - 1 := by
            unfold uncoveredCount
            rw [uncoveredClusters_succ_of_mem_uncovered P hA hmk ω hYν,
              Finset.card_erase_of_mem hν_uncov]
          have hu_pos : 1 ≤ uncoveredCount P A m ω :=
            Finset.one_le_card.mpr ⟨νstar, hν_uncov⟩
          have hu_cast : (uncoveredCount P A (m + 1) ω : ℝ) = (uncoveredCount P A m ω : ℝ) - 1 := by
            rw [hu_eq, Nat.cast_sub hu_pos, Nat.cast_one]
          simp only [hcov, ↓reduceIte, hu_cast, Nat.cast_add, Nat.cast_one]
          linarith
  have hk := hmain k P.hk1 le_rfl
  linarith

theorem kmeansCost_uncoveredPoints_eq_mul (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    kmeansCost (uncoveredPoints P A j ω) (P.centers j ω) =
      (uncoveredCount P A j ω : ℝ) * uncoveredAvgCost P A j ω := by
  unfold uncoveredAvgCost
  by_cases hu : uncoveredCount P A j ω = 0
  · simp only [hu, ↓reduceIte, Nat.cast_zero, zero_mul]
    have hemp : uncoveredClusters P A j ω = ∅ := Finset.card_eq_zero.mp hu
    simp [uncoveredPoints, hemp, kmeansCost_eq_sum]
  · simp only [hu, ↓reduceIte]
    have hne : (uncoveredCount P A j ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu
    field_simp [hne]

theorem uncoveredAvgCost_nonneg (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (j : ℕ) (ω : Ω) :
    0 ≤ uncoveredAvgCost P A j ω := by
  unfold uncoveredAvgCost
  split_ifs
  · exact le_rfl
  · exact div_nonneg (kmeansCost_nonneg _ _) (Nat.cast_nonneg _)

end CoverDefinitions

section CoreLemmas

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ} {ε : ℝ}

/-- **Lemma 4.1 (`lem:first-center`, `main.tex:737-740`)** (set-integral form):
$\int_{\{Y_1 \in A_\nu\}} \varphi(A_\nu, C_1)\,d\mu \le
2r\,\mathrm{OPT}_1(A_\nu)\,\mu(\{Y_1 \in A_\nu\})$. -/
theorem first_center_cluster_setIntegral_le [IsFiniteMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    (ν : Fin k) :
    ∫ ω in {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν}, kmeansCost (A ν) (P.centers 1 ω) ∂μ ≤
      2 * noiseRatio ε * optCost (A ν) 1 * μ.real {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν} := by
  classical
  have hAν_sub : A ν ⊆ X := by
    rw [← hA.biUnion_eq]
    exact Finset.subset_biUnion_of_mem A (Finset.mem_univ ν)
  have hmeas_ev : MeasurableSet {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν} := by
    have heq : {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν} =
        ⋃ x ∈ A ν, {ω | P.Y ⟨0, P.hk1⟩ ω = x} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.biUnion (A ν).countable_toSet fun x _ ↦
      P.ℱ.le 1 _ (P.hY_meas ⟨0, P.hk1⟩ x)
  have hL : ∫ ω in {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν}, kmeansCost (A ν) (P.centers 1 ω) ∂μ =
      ∫ ω in Set.univ,
        (∑ x ∈ X, P.q ⟨0, P.hk1⟩ ω x * (if x ∈ A ν then kmeansCost (A ν) {x} else 0)) ∂μ := by
    rw [← integral_indicator hmeas_ev, ← setIntegral_univ]
    have hcongr : ∀ ω, {ω' | P.Y ⟨0, P.hk1⟩ ω' ∈ A ν}.indicator
        (fun ω' ↦ kmeansCost (A ν) (P.centers 1 ω')) ω =
        (if P.Y ⟨0, P.hk1⟩ ω ∈ A ν then kmeansCost (A ν) {P.Y ⟨0, P.hk1⟩ ω} else 0) := fun ω ↦ by
      by_cases h : P.Y ⟨0, P.hk1⟩ ω ∈ A ν
      · simp [Set.indicator_of_mem, h, P.centers_one]
      · simp [Set.indicator_of_notMem, h]
    simp_rw [hcongr]
    exact P.setIntegral_eval_Y_eq ⟨0, P.hk1⟩ MeasurableSet.univ
      (fun _ x ↦ if x ∈ A ν then kmeansCost (A ν) {x} else 0)
      (fun _ _ ↦ measurable_const)
      (fun x _ ↦ ⟨|if x ∈ A ν then kmeansCost (A ν) {x} else 0|, fun _ ↦ le_rfl⟩)
  have hR : μ.real {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν} =
      ∫ ω in Set.univ, (∑ x ∈ X, P.q ⟨0, P.hk1⟩ ω x * (if x ∈ A ν then (1 : ℝ) else 0)) ∂μ := by
    have h1 : μ.real {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν} =
        ∫ ω in Set.univ, (if P.Y ⟨0, P.hk1⟩ ω ∈ A ν then (1 : ℝ) else 0) ∂μ := by
      rw [setIntegral_univ]
      have heq : (fun ω ↦ if P.Y ⟨0, P.hk1⟩ ω ∈ A ν then (1 : ℝ) else 0) =
          {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : P.Y ⟨0, P.hk1⟩ ω ∈ A ν <;> simp [h]
      rw [heq, integral_indicator_const _ hmeas_ev, smul_eq_mul, mul_one]
    rw [h1]
    exact P.setIntegral_eval_Y_eq ⟨0, P.hk1⟩ MeasurableSet.univ
      (fun _ x ↦ if x ∈ A ν then (1 : ℝ) else 0)
      (fun _ _ ↦ measurable_const)
      (fun _ _ ↦ ⟨1, fun _ ↦ by split_ifs <;> norm_num⟩)
  rw [hL, hR, ← integral_const_mul]
  have hint_L : IntegrableOn
      (fun ω ↦ ∑ x ∈ X, P.q ⟨0, P.hk1⟩ ω x * (if x ∈ A ν then kmeansCost (A ν) {x} else 0))
      Set.univ μ := by
    refine MeasureTheory.integrable_finsetSum X fun x _ ↦ ?_
    have hm : Measurable (fun ω ↦ P.q ⟨0, P.hk1⟩ ω x) :=
      (P.hq_meas ⟨0, P.hk1⟩ x).mono (P.ℱ.le 0) le_rfl
    refine (Integrable.of_bound (hm.mul measurable_const).aestronglyMeasurable
      |if x ∈ A ν then kmeansCost (A ν) {x} else 0| (ae_of_all _ fun ω ↦ ?_)).integrableOn
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.q_nonneg _ ω x)]
    calc
      P.q ⟨0, P.hk1⟩ ω x * |if x ∈ A ν then kmeansCost (A ν) {x} else 0|
          ≤ 1 * |if x ∈ A ν then kmeansCost (A ν) {x} else 0| :=
            mul_le_mul_of_nonneg_right (P.q_le_one _ ω x) (abs_nonneg _)
      _ = |if x ∈ A ν then kmeansCost (A ν) {x} else 0| := one_mul _
  have hint_R : IntegrableOn
      (fun ω ↦ 2 * noiseRatio ε * optCost (A ν) 1 *
        ∑ x ∈ X, P.q ⟨0, P.hk1⟩ ω x * (if x ∈ A ν then (1 : ℝ) else 0))
      Set.univ μ := by
    refine Integrable.const_mul (MeasureTheory.integrable_finsetSum X fun x _ ↦ ?_) _
    have hm : Measurable (fun ω ↦ P.q ⟨0, P.hk1⟩ ω x) :=
      (P.hq_meas ⟨0, P.hk1⟩ x).mono (P.ℱ.le 0) le_rfl
    refine (Integrable.of_bound (hm.mul measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)).integrableOn
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.q_nonneg _ ω x)]
    split_ifs
    · simpa using P.q_le_one ⟨0, P.hk1⟩ ω x
    · simp
  refine setIntegral_mono_on hint_L hint_R MeasurableSet.univ fun ω _ ↦ ?_
  have hsum_L : ∑ x ∈ X, P.q ⟨0, P.hk1⟩ ω x * (if x ∈ A ν then kmeansCost (A ν) {x} else 0) =
      ∑ x ∈ A ν, P.q ⟨0, P.hk1⟩ ω x * kmeansCost (A ν) {x} := by
    rw [← Finset.sum_subset hAν_sub]
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    · intro x _ hnot; simp [hnot]
  have hsum_R : ∑ x ∈ X, P.q ⟨0, P.hk1⟩ ω x * (if x ∈ A ν then (1 : ℝ) else 0) =
      ∑ x ∈ A ν, P.q ⟨0, P.hk1⟩ ω x := by
    rw [← Finset.sum_subset hAν_sub]
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    · intro x _ hnot; simp [hnot]
  rw [hsum_L, hsum_R]
  have hstep := sum_noisy_uniform_mul_kmeansCost_le hAν_sub (hA.nonempty ν) P.hε0 P.hε1
    (P.hq_first ω)
  linarith

/-- **Lemma 4.1 (`lem:first-center`, `main.tex:737-740`)** (conditional-expectation form):
$\mathbf{E}[\varphi(A_\nu, C_1) \mid Y_1 \in A_\nu] \le 2r\,\mathrm{OPT}_1(A_\nu)$. -/
theorem first_center_cluster_bound [IsFiniteMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    (ν : Fin k) (hpos : 0 < μ.real {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν}) :
    (∫ ω in {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν}, kmeansCost (A ν) (P.centers 1 ω) ∂μ) /
        μ.real {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν} ≤
      2 * noiseRatio ε * optCost (A ν) 1 :=
  (div_le_iff₀ hpos).mpr (first_center_cluster_setIntegral_le P hA ν)

/-- **Lemma 4.2 (`lem:other-centers`, `main.tex:742-745`)** (set-integral form over any
$\mathcal{F}_j$-measurable event $E$):
$\int_{E \cap \{Y_{j+1} \in A_\nu\}} \varphi(A_\nu, C_{j+1})\,d\mu \le
8r\,\mathrm{OPT}_1(A_\nu)\,\mu(E \cap \{Y_{j+1} \in A_\nu\})$. -/
theorem other_centers_cluster_setIntegral_le [IsFiniteMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    (j : Fin k) (hj : 0 < j.1) (ν : Fin k)
    {E : Set Ω} (hE : MeasurableSet[P.ℱ j.1] E) :
    ∫ ω in E ∩ {ω | P.Y j ω ∈ A ν}, kmeansCost (A ν) (P.centers (j.1 + 1) ω) ∂μ ≤
      8 * noiseRatio ε * optCost (A ν) 1 * μ.real (E ∩ {ω | P.Y j ω ∈ A ν}) := by
  classical
  have hAν_sub : A ν ⊆ X := by
    rw [← hA.biUnion_eq]
    exact Finset.subset_biUnion_of_mem A (Finset.mem_univ ν)
  have hmeas_Y : MeasurableSet {ω | P.Y j ω ∈ A ν} := by
    have heq : {ω | P.Y j ω ∈ A ν} = ⋃ x ∈ A ν, {ω | P.Y j ω = x} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.biUnion (A ν).countable_toSet fun x _ ↦ P.ℱ.le (j.1 + 1) _ (P.hY_meas j x)
  have hmeas_E : MeasurableSet E := P.ℱ.le j.1 _ hE
  let f : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω x ↦
    if x ∈ A ν then kmeansCost (A ν) (insert x (P.centers j.1 ω)) else 0
  let gf : EuclideanSpace ℝ (Fin d) → (Fin j.1 → X) → ℝ := fun x seq ↦
    if x ∈ A ν then kmeansCost (A ν) (insert x (Finset.univ.image fun i ↦ (seq i).1)) else 0
  have hf_eq : ∀ x, (fun ω ↦ f ω x) = fun ω ↦ gf x
      (fun i : Fin j.1 ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt j.2)⟩ ω, P.hY_mem _ ω⟩) :=
    fun x ↦ by
      ext ω
      simp only [f, gf, P.centers_eq_prefix_image (Nat.le_of_lt j.2) ω]
  have hf_meas : ∀ x ∈ X, Measurable[P.ℱ j.1] (fun ω ↦ f ω x) := fun x _ ↦ by
    rw [hf_eq x]
    exact P.measurable_of_prefix (Nat.le_of_lt j.2) (gf x)
  have hf_bdd : ∀ x ∈ X, ∃ M : ℝ, ∀ ω, |f ω x| ≤ M := fun x _ ↦ by
    simp_rw [congrFun (hf_eq x)]
    exact P.bounded_of_prefix (Nat.le_of_lt j.2) (gf x)
  have hL : ∫ ω in E ∩ {ω | P.Y j ω ∈ A ν}, kmeansCost (A ν) (P.centers (j.1 + 1) ω) ∂μ =
      ∫ ω in E, (∑ x ∈ X, P.q j ω x * f ω x) ∂μ := by
    rw [← setIntegral_indicator hmeas_Y]
    have hcongr : ∀ ω, {ω' | P.Y j ω' ∈ A ν}.indicator
        (fun ω' ↦ kmeansCost (A ν) (P.centers (j.1 + 1) ω')) ω = f ω (P.Y j ω) := fun ω ↦ by
      by_cases h : P.Y j ω ∈ A ν
      · simp [Set.indicator_of_mem, h, f, P.centers_succ j.2]
      · simp [Set.indicator_of_notMem, h, f]
    simp_rw [hcongr]
    exact P.setIntegral_eval_Y_eq j hE f hf_meas hf_bdd
  have hR : μ.real (E ∩ {ω | P.Y j ω ∈ A ν}) =
      ∫ ω in E, (∑ x ∈ X, P.q j ω x * (if x ∈ A ν then (1 : ℝ) else 0)) ∂μ := by
    have h1 : μ.real (E ∩ {ω | P.Y j ω ∈ A ν}) =
        ∫ ω in E, (if P.Y j ω ∈ A ν then (1 : ℝ) else 0) ∂μ := by
      have heq : (fun ω ↦ if P.Y j ω ∈ A ν then (1 : ℝ) else 0) =
          {ω | P.Y j ω ∈ A ν}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : P.Y j ω ∈ A ν <;> simp [h]
      rw [heq, setIntegral_indicator hmeas_Y, setIntegral_const, smul_eq_mul, mul_one]
    rw [h1]
    exact P.setIntegral_eval_Y_eq j hE (fun _ x ↦ if x ∈ A ν then (1 : ℝ) else 0)
      (fun _ _ ↦ measurable_const) (fun _ _ ↦ ⟨1, fun _ ↦ by split_ifs <;> norm_num⟩)
  rw [hL, hR, ← integral_const_mul]
  have hint_L : IntegrableOn (fun ω ↦ ∑ x ∈ X, P.q j ω x * f ω x) E μ := by
    refine MeasureTheory.integrable_finsetSum X fun x hx ↦ ?_
    obtain ⟨M, hM⟩ := hf_bdd x hx
    have hqm : Measurable (fun ω ↦ P.q j ω x) := (P.hq_meas j x).mono (P.ℱ.le j.1) le_rfl
    have hfm : Measurable (fun ω ↦ f ω x) := (hf_meas x hx).mono (P.ℱ.le j.1) le_rfl
    refine (Integrable.of_bound (hqm.mul hfm).aestronglyMeasurable (max M 0)
      (ae_of_all _ fun ω ↦ ?_)).integrableOn
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.q_nonneg j ω x)]
    calc
      P.q j ω x * |f ω x| ≤ 1 * max M 0 :=
        mul_le_mul (P.q_le_one j ω x) (le_trans (hM ω) (le_max_left M 0)) (abs_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  have hint_R : IntegrableOn
      (fun ω ↦ 8 * noiseRatio ε * optCost (A ν) 1 *
        ∑ x ∈ X, P.q j ω x * (if x ∈ A ν then (1 : ℝ) else 0)) E μ := by
    refine Integrable.const_mul (MeasureTheory.integrable_finsetSum X fun x _ ↦ ?_) _
    have hqm : Measurable (fun ω ↦ P.q j ω x) := (P.hq_meas j x).mono (P.ℱ.le j.1) le_rfl
    refine (Integrable.of_bound (hqm.mul measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)).integrableOn
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.q_nonneg j ω x)]
    split_ifs
    · simpa using P.q_le_one j ω x
    · simp
  refine setIntegral_mono_on hint_L hint_R hmeas_E fun ω _ ↦ ?_
  have hsum_L : ∑ x ∈ X, P.q j ω x * f ω x =
      ∑ x ∈ A ν, P.q j ω x * kmeansCost (A ν) (insert x (P.centers j.1 ω)) := by
    rw [← Finset.sum_subset hAν_sub]
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [f, hx]
    · intro x _ hnot; simp [f, hnot]
  have hsum_R : ∑ x ∈ X, P.q j ω x * (if x ∈ A ν then (1 : ℝ) else 0) =
      ∑ x ∈ A ν, P.q j ω x := by
    rw [← Finset.sum_subset hAν_sub]
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    · intro x _ hnot; simp [hnot]
  rw [hsum_L, hsum_R]
  have hCne : (P.centers j.1 ω).Nonempty := P.centers_nonempty hj ω
  have hXpos : 0 < kmeansCost X (P.centers j.1 ω) := P.kmeansCost_centers_pos hj j.2 ω
  have hstep := sum_noisy_d2_mul_kmeansCost_insert_le hAν_sub (hA.nonempty ν) hCne hXpos
    P.hε0 P.hε1 (P.hq_step_centers j hj ω)
  linarith

/-- **Lemma 4.2 (`lem:other-centers`, `main.tex:742-745`)** (conditional-expectation form):
for every $1 \le j < k$, optimal cluster $A_\nu$, and $\mathcal{F}_j$-measurable event $E$ with
$\mu(E \cap \{Y_{j+1} \in A_\nu\}) > 0$,
$\mathbf{E}[\varphi(A_\nu, C_{j+1}) \mid E, Y_{j+1} \in A_\nu] \le 8r\,\mathrm{OPT}_1(A_\nu)$. -/
theorem other_centers_cluster_bound [IsFiniteMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    (j : Fin k) (hj : 0 < j.1) (ν : Fin k)
    {E : Set Ω} (hE : MeasurableSet[P.ℱ j.1] E)
    (hpos : 0 < μ.real (E ∩ {ω | P.Y j ω ∈ A ν})) :
    (∫ ω in E ∩ {ω | P.Y j ω ∈ A ν}, kmeansCost (A ν) (P.centers (j.1 + 1) ω) ∂μ) /
        μ.real (E ∩ {ω | P.Y j ω ∈ A ν}) ≤
      8 * noiseRatio ε * optCost (A ν) 1 :=
  (div_le_iff₀ hpos).mpr (other_centers_cluster_setIntegral_le P hA j hj ν hE)

/-- **Lemma 4.5 (`lem:covered-clusters`, `main.tex:788-790`)**:
For every round $0 \le j \le k$,
$\mathbf{E}[\varphi(H_j, C_j)] \le 8r\,\mathrm{OPT}_k(X)$. -/
theorem covered_clusters_bound [IsProbabilityMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    {j : ℕ} (hjk : j ≤ k) :
    ∫ ω, kmeansCost (coveredPoints P A j ω) (P.centers j ω) ∂μ ≤
      8 * noiseRatio ε * optCost X k := by
  classical
  have hpoint : ∀ ω, kmeansCost (coveredPoints P A j ω) (P.centers j ω) =
      ∑ ν : Fin k, if ν ∈ coveredClusters P A j ω
        then kmeansCost (A ν) (P.centers j ω) else 0 := fun ω ↦ by
    unfold coveredPoints
    rw [kmeansCost_biUnion _ A (fun i _ j _ hij ↦ hA.pairwise_disjoint hij),
      ← Finset.sum_subset (Finset.subset_univ _)]
    · exact Finset.sum_congr rfl fun ν hν ↦ by simp [hν]
    · intro ν _ hnot; simp [hnot]
  have hterm_int : ∀ ν : Fin k,
      Integrable (fun ω ↦ if ν ∈ coveredClusters P A j ω
        then kmeansCost (A ν) (P.centers j ω) else 0) μ := fun ν ↦ by
    let g : (Fin j → X) → ℝ := fun seq ↦
      let C := Finset.univ.image fun i : Fin j ↦ (seq i).1
      if (C ∩ A ν).Nonempty then kmeansCost (A ν) C else 0
    have hprefix : (fun ω ↦ if ν ∈ coveredClusters P A j ω
        then kmeansCost (A ν) (P.centers j ω) else 0) =
        fun ω ↦ g (fun i : Fin j ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hjk⟩ ω, P.hY_mem _ ω⟩) := by
      ext ω
      simp only [g, coveredClusters, Finset.mem_filter, Finset.mem_univ, true_and,
        P.centers_eq_prefix_image hjk ω]
    rw [hprefix]
    exact P.integrable_of_prefix hjk g
  simp_rw [hpoint]
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun ν _ ↦ hterm_int ν)]
  have hcluster : ∀ ν : Fin k,
      ∫ ω, (if ν ∈ coveredClusters P A j ω
        then kmeansCost (A ν) (P.centers j ω) else 0) ∂μ ≤
      8 * noiseRatio ε * optCost (A ν) 1 := by
    intro ν
    -- Partition `{ω | ν ∈ coveredClusters P A j ω}` by the first covering round `t : Fin j`.
    let F : Fin j → Set Ω := fun t ↦
      {ω | ν ∉ coveredClusters P A t.1 ω} ∩ {ω | P.Y ⟨t.1, lt_of_lt_of_le t.2 hjk⟩ ω ∈ A ν}
    have hF_meas : ∀ t : Fin j, MeasurableSet (F t) := fun t ↦ by
      have h1 : MeasurableSet[P.ℱ t.1] {ω | ν ∉ coveredClusters P A t.1 ω} := by
        let Q : (Fin t.1 → X) → Prop := fun seq ↦
          ¬ ((Finset.univ.image fun i : Fin t.1 ↦ (seq i).1) ∩ A ν).Nonempty
        have heq : {ω | ν ∉ coveredClusters P A t.1 ω} =
            {ω | Q fun i : Fin t.1 ↦
              ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (le_trans (Nat.le_of_lt t.2) hjk)⟩ ω,
                P.hY_mem _ ω⟩} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Q, coveredClusters, Finset.mem_filter, Finset.mem_univ,
            true_and, P.centers_eq_prefix_image (le_trans (Nat.le_of_lt t.2) hjk) ω]
        rw [heq]
        exact P.measurableSet_of_prefix (le_trans (Nat.le_of_lt t.2) hjk) Q
      have h2 : MeasurableSet {ω | P.Y ⟨t.1, lt_of_lt_of_le t.2 hjk⟩ ω ∈ A ν} := by
        have heq : {ω | P.Y ⟨t.1, lt_of_lt_of_le t.2 hjk⟩ ω ∈ A ν} =
            ⋃ x ∈ A ν, {ω | P.Y ⟨t.1, lt_of_lt_of_le t.2 hjk⟩ ω = x} := by ext ω; simp
        rw [heq]
        exact MeasurableSet.biUnion (A ν).countable_toSet fun x _ ↦
          P.ℱ.le (t.1 + 1) _ (P.hY_meas _ x)
      exact (P.ℱ.le t.1 _ h1).inter h2
    have hF_disj : Pairwise fun t₁ t₂ : Fin j ↦ Disjoint (F t₁) (F t₂) := by
      intro t₁ t₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · apply h2.1
        simp only [coveredClusters, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨P.Y ⟨t₁.1, lt_of_lt_of_le t₁.2 hjk⟩ ω,
          Finset.mem_inter.mpr ⟨P.mem_centers_of_lt hlt ω, h1.2⟩⟩
      · apply h1.1
        simp only [coveredClusters, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨P.Y ⟨t₂.1, lt_of_lt_of_le t₂.2 hjk⟩ ω,
          Finset.mem_inter.mpr ⟨P.mem_centers_of_lt hgt ω, h2.2⟩⟩
    have hcov_eq_iUnion : {ω | ν ∈ coveredClusters P A j ω} = ⋃ t : Fin j, F t := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F, Set.mem_inter_iff]
      constructor
      · intro hcov
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hcov).2
        rw [Finset.mem_inter, P.centers_eq_prefix_image hjk ω, Finset.mem_image] at hx
        obtain ⟨⟨t, -, rfl⟩, hY⟩ := hx
        have hex : ∃ n : ℕ, ∃ hn : n < j, P.Y ⟨n, lt_of_lt_of_le hn hjk⟩ ω ∈ A ν :=
          ⟨t.1, t.2, hY⟩
        let t0 := Nat.find hex
        have ht0_spec := Nat.find_spec hex
        obtain ⟨ht0_lt, ht0_mem⟩ := ht0_spec
        refine ⟨⟨t0, ht0_lt⟩, ?_, ht0_mem⟩
        simp only [coveredClusters, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨y, hy⟩
        rw [Finset.mem_inter, P.centers_eq_prefix_image (le_trans (Nat.le_of_lt ht0_lt) hjk) ω,
          Finset.mem_image] at hy
        obtain ⟨⟨s, -, rfl⟩, hYs⟩ := hy
        exact Nat.find_min hex s.2 ⟨lt_trans s.2 ht0_lt, hYs⟩
      · rintro ⟨t, -, hY⟩
        simp only [coveredClusters, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨P.Y ⟨t.1, lt_of_lt_of_le t.2 hjk⟩ ω,
          Finset.mem_inter.mpr ⟨P.mem_centers_of_lt t.2 ω, hY⟩⟩
    have hint_cost : Integrable (fun ω ↦ kmeansCost (A ν) (P.centers j ω)) μ := by
      let g : (Fin j → X) → ℝ := fun seq ↦
        kmeansCost (A ν) (Finset.univ.image fun i : Fin j ↦ (seq i).1)
      have hprefix : (fun ω ↦ kmeansCost (A ν) (P.centers j ω)) =
          fun ω ↦ g (fun i : Fin j ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hjk⟩ ω, P.hY_mem _ ω⟩) := by
        ext ω; simp only [g, P.centers_eq_prefix_image hjk ω]
      rw [hprefix]
      exact P.integrable_of_prefix hjk g
    have hiUnion_eq : ⋃ t : Fin j, F t = ⋃ t ∈ (Finset.univ : Finset (Fin j)), F t := by
      ext ω; simp
    have hsplit_int : ∫ ω, (if ν ∈ coveredClusters P A j ω
        then kmeansCost (A ν) (P.centers j ω) else 0) ∂μ =
        ∑ t : Fin j, ∫ ω in F t, kmeansCost (A ν) (P.centers j ω) ∂μ := by
      have hind : (fun ω ↦ if ν ∈ coveredClusters P A j ω
          then kmeansCost (A ν) (P.centers j ω) else 0) =
          {ω | ν ∈ coveredClusters P A j ω}.indicator
            (fun ω ↦ kmeansCost (A ν) (P.centers j ω)) := by
        ext ω; by_cases h : ν ∈ coveredClusters P A j ω <;> simp [h]
      rw [hind, integral_indicator (hcov_eq_iUnion ▸ MeasurableSet.iUnion hF_meas), hcov_eq_iUnion,
        hiUnion_eq]
      rw [MeasureTheory.integral_biUnion_finset Finset.univ (fun t _ ↦ hF_meas t)
        (fun t₁ _ t₂ _ hne ↦ hF_disj hne) (fun t _ ↦ hint_cost.integrableOn)]
    have hstep_t : ∀ t : Fin j,
        ∫ ω in F t, kmeansCost (A ν) (P.centers j ω) ∂μ ≤
          8 * noiseRatio ε * optCost (A ν) 1 * μ.real (F t) := by
      intro t
      have hmono_int : ∫ ω in F t, kmeansCost (A ν) (P.centers j ω) ∂μ ≤
          ∫ ω in F t, kmeansCost (A ν) (P.centers (t.1 + 1) ω) ∂μ := by
        have hint_t : Integrable (fun ω ↦ kmeansCost (A ν) (P.centers (t.1 + 1) ω)) μ := by
          let g : (Fin (t.1 + 1) → X) → ℝ := fun seq ↦
            kmeansCost (A ν) (Finset.univ.image fun i : Fin (t.1 + 1) ↦ (seq i).1)
          have hprefix : (fun ω ↦ kmeansCost (A ν) (P.centers (t.1 + 1) ω)) =
              fun ω ↦ g (fun i : Fin (t.1 + 1) ↦
                ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (le_trans (Nat.succ_le_of_lt t.2) hjk)⟩ ω,
                  P.hY_mem _ ω⟩) := by
            ext ω; simp only [g, P.centers_eq_prefix_image (le_trans (Nat.succ_le_of_lt t.2) hjk) ω]
          rw [hprefix]
          exact P.integrable_of_prefix (le_trans (Nat.succ_le_of_lt t.2) hjk) g
        refine setIntegral_mono_on hint_cost.integrableOn hint_t.integrableOn (hF_meas t)
          fun ω _ ↦ kmeansCost_anti (A ν) (P.centers_nonempty (Nat.succ_pos t.1) ω)
            (P.centers_mono (Nat.succ_le_of_lt t.2) ω)
      refine le_trans hmono_int ?_
      by_cases ht0 : t.1 = 0
      · have hF0 : F t = {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν} := by
          ext ω
          simp only [F, ht0, coveredClusters_zero, Finset.notMem_empty, not_false_eq_true,
            Set.mem_inter_iff, Set.mem_ofPred_eq, true_and]
        rw [hF0, ht0]
        have h1 := first_center_cluster_setIntegral_le P hA ν
        have hnn : 0 ≤ noiseRatio ε * optCost (A ν) 1 *
            μ.real {ω | P.Y ⟨0, P.hk1⟩ ω ∈ A ν} := by
          have hr := one_le_noiseRatio P.hε0 P.hε1
          have ho := optCost_nonneg (A ν) 1
          exact mul_nonneg (mul_nonneg (by linarith) ho) measureReal_nonneg
        linarith
      · have ht_pos : 0 < t.1 := Nat.pos_of_ne_zero ht0
        have hE_meas : MeasurableSet[P.ℱ t.1] {ω | ν ∉ coveredClusters P A t.1 ω} := by
          let Q : (Fin t.1 → X) → Prop := fun seq ↦
            ¬ ((Finset.univ.image fun i : Fin t.1 ↦ (seq i).1) ∩ A ν).Nonempty
          have heq : {ω | ν ∉ coveredClusters P A t.1 ω} =
              {ω | Q fun i : Fin t.1 ↦
                ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (le_trans (Nat.le_of_lt t.2) hjk)⟩ ω,
                  P.hY_mem _ ω⟩} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Q, coveredClusters, Finset.mem_filter, Finset.mem_univ,
              true_and, P.centers_eq_prefix_image (le_trans (Nat.le_of_lt t.2) hjk) ω]
          rw [heq]
          exact P.measurableSet_of_prefix (le_trans (Nat.le_of_lt t.2) hjk) Q
        exact other_centers_cluster_setIntegral_le P hA ⟨t.1, lt_of_lt_of_le t.2 hjk⟩ ht_pos ν
          hE_meas
    have hsum_meas : ∑ t : Fin j, μ.real (F t) ≤ 1 := by
      have hbi : ∑ t : Fin j, μ.real (F t) = μ.real (⋃ t : Fin j, F t) := by
        rw [hiUnion_eq,
          measureReal_biUnion_finset (fun t₁ _ t₂ _ hne ↦ hF_disj hne) (fun t _ ↦ hF_meas t)]
      rw [hbi]
      calc
        μ.real (⋃ t : Fin j, F t) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [Measure.real]
    have hcoeff_nn : 0 ≤ 8 * noiseRatio ε * optCost (A ν) 1 := by
      have hr := one_le_noiseRatio P.hε0 P.hε1
      have ho := optCost_nonneg (A ν) 1
      positivity
    rw [hsplit_int]
    calc
      ∑ t : Fin j, ∫ ω in F t, kmeansCost (A ν) (P.centers j ω) ∂μ
          ≤ ∑ t : Fin j, 8 * noiseRatio ε * optCost (A ν) 1 * μ.real (F t) :=
            Finset.sum_le_sum fun t _ ↦ hstep_t t
      _ = 8 * noiseRatio ε * optCost (A ν) 1 * ∑ t : Fin j, μ.real (F t) := by
            rw [← Finset.mul_sum]
      _ ≤ 8 * noiseRatio ε * optCost (A ν) 1 * 1 :=
            mul_le_mul_of_nonneg_left hsum_meas hcoeff_nn
      _ = 8 * noiseRatio ε * optCost (A ν) 1 := mul_one _
  calc
    ∑ ν : Fin k, ∫ ω, (if ν ∈ coveredClusters P A j ω
        then kmeansCost (A ν) (P.centers j ω) else 0) ∂μ
        ≤ ∑ ν : Fin k, 8 * noiseRatio ε * optCost (A ν) 1 :=
          Finset.sum_le_sum fun ν _ ↦ hcluster ν
    _ = 8 * noiseRatio ε * ∑ ν : Fin k, optCost (A ν) 1 := by rw [← Finset.mul_sum]
    _ = 8 * noiseRatio ε * optCost X k := by rw [hA.cost_eq]

/-- **Lemma 4.6 (`lem:upper-bound-potential`, `main.tex:805-839`)**:
$\mathbf{E}[\Psi_k] \le 8 r^2 (\ln k + 1) \mathrm{OPT}_k(X)$. -/
theorem potential_upper_bound [IsProbabilityMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A) :
    ∫ ω, potential P A ω ∂μ ≤
      8 * (noiseRatio ε) ^ 2 * (Real.log k + 1) * optCost X k := by
  classical
  have hr1 : 1 ≤ noiseRatio ε := one_le_noiseRatio P.hε0 P.hε1
  have hterm_int : ∀ j ∈ Finset.Icc 2 k,
      Integrable (fun ω ↦ wastedInd P A j ω * uncoveredAvgCost P A j ω) μ := fun j hj ↦ by
    have hj1 : 1 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    let g : (Fin j → X) → ℝ := fun seq ↦
      let Cprev := Finset.univ.image fun i : Fin (j - 1) ↦ (seq ⟨i.1, by omega⟩).1
      let Ccur := Finset.univ.image fun i : Fin j ↦ (seq i).1
      let Hprev := (Finset.univ.filter fun ν : Fin k ↦ (Cprev ∩ A ν).Nonempty).biUnion A
      let Ucur := Finset.univ.filter fun ν : Fin k ↦ ¬ (Ccur ∩ A ν).Nonempty
      let Ival : ℝ := if (seq ⟨j - 1, by omega⟩).1 ∈ Hprev then 1 else 0
      let rhoval : ℝ := if Ucur.card = 0 then 0 else kmeansCost (Ucur.biUnion A) Ccur / Ucur.card
      Ival * rhoval
    have hprefix : (fun ω ↦ wastedInd P A j ω * uncoveredAvgCost P A j ω) =
        fun ω ↦ g (fun i : Fin j ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hjk⟩ ω, P.hY_mem _ ω⟩) := by
      ext ω
      have hcond : 1 ≤ j ∧ j ≤ k := ⟨hj1, hjk⟩
      have hCprev : P.centers (j - 1) ω =
          Finset.univ.image fun i : Fin (j - 1) ↦ P.Y ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩ ω :=
        P.centers_eq_prefix_image (by omega) ω
      have hCcur : P.centers j ω =
          Finset.univ.image fun i : Fin j ↦ P.Y ⟨i.1, lt_of_lt_of_le i.2 hjk⟩ ω :=
        P.centers_eq_prefix_image hjk ω
      simp only [g, wastedInd, hcond, and_self, ↓reduceDIte, coveredPoints, coveredClusters,
        uncoveredAvgCost, uncoveredCount, uncoveredPoints, uncoveredClusters, hCprev, hCcur]
    rw [hprefix]
    exact P.integrable_of_prefix hjk g
  have hstep : ∀ j ∈ Finset.Icc 2 k,
      ∫ ω, wastedInd P A j ω * uncoveredAvgCost P A j ω ∂μ ≤
        8 * (noiseRatio ε) ^ 2 * optCost X k / ((k - (j - 1) : ℕ) : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    let m : ℕ := j - 1
    have hm1 : 1 ≤ m := by omega
    have hmk : m < k := by omega
    have hm_succ : m + 1 = j := by omega
    let jFin : Fin k := ⟨m, hmk⟩
    have hpt_le : ∀ ω, wastedInd P A j ω * uncoveredAvgCost P A j ω ≤
        wastedInd P A j ω * uncoveredAvgCost P A m ω := fun ω ↦ by
      have hcond : 1 ≤ j ∧ j ≤ k := ⟨by omega, hjk⟩
      simp only [wastedInd, hcond, and_self, ↓reduceDIte]
      by_cases hmem : P.Y jFin ω ∈ coveredPoints P A m ω
      · simp only [jFin, m, hmem, ↓reduceIte, one_mul]
        have hu_eq : uncoveredClusters P A j ω = uncoveredClusters P A m ω := by
          rw [← hm_succ]
          exact uncoveredClusters_succ_of_mem_covered P hA hmk ω hmem
        have huc_eq : uncoveredCount P A j ω = uncoveredCount P A m ω := by
          unfold uncoveredCount; rw [hu_eq]
        have hup_eq : uncoveredPoints P A j ω = uncoveredPoints P A m ω := by
          unfold uncoveredPoints; rw [hu_eq]
        unfold uncoveredAvgCost
        rw [huc_eq, hup_eq]
        split_ifs with h0
        · exact le_rfl
        · exact div_le_div_of_nonneg_right
            (kmeansCost_anti _ (P.centers_nonempty hm1 ω) (P.centers_mono (by omega) ω))
            (Nat.cast_nonneg _)
      · simp only [jFin, m, hmem, ↓reduceIte, zero_mul, le_rfl]
    let f : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω y ↦
      if y ∈ coveredPoints P A m ω then uncoveredAvgCost P A m ω else 0
    let gf : EuclideanSpace ℝ (Fin d) → (Fin m → X) → ℝ := fun y seq ↦
      let C := Finset.univ.image fun i : Fin m ↦ (seq i).1
      let H := (Finset.univ.filter fun ν : Fin k ↦ (C ∩ A ν).Nonempty).biUnion A
      let U := Finset.univ.filter fun ν : Fin k ↦ ¬ (C ∩ A ν).Nonempty
      if y ∈ H then (if U.card = 0 then 0 else kmeansCost (U.biUnion A) C / U.card) else 0
    have hf_eq : ∀ y, (fun ω ↦ f ω y) = fun ω ↦ gf y
        (fun i : Fin m ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (le_of_lt hmk)⟩ ω, P.hY_mem _ ω⟩) :=
      fun y ↦ by
        ext ω
        simp only [f, gf, coveredPoints, coveredClusters, uncoveredAvgCost, uncoveredCount,
          uncoveredPoints, uncoveredClusters, P.centers_eq_prefix_image (le_of_lt hmk) ω]
    have hf_meas : ∀ y ∈ X, Measurable[P.ℱ m] (fun ω ↦ f ω y) := fun y _ ↦ by
      rw [hf_eq y]
      exact P.measurable_of_prefix (le_of_lt hmk) (gf y)
    have hf_bdd : ∀ y ∈ X, ∃ M : ℝ, ∀ ω, |f ω y| ≤ M := fun y _ ↦ by
      simp_rw [congrFun (hf_eq y)]
      exact P.bounded_of_prefix (le_of_lt hmk) (gf y)
    have hint_mid : Integrable (fun ω ↦ wastedInd P A j ω * uncoveredAvgCost P A m ω) μ := by
      let gmid : (Fin j → X) → ℝ := fun seq ↦
        let Cprev := Finset.univ.image fun i : Fin m ↦ (seq ⟨i.1, by omega⟩).1
        let Hprev := (Finset.univ.filter fun ν : Fin k ↦ (Cprev ∩ A ν).Nonempty).biUnion A
        let Uprev := Finset.univ.filter fun ν : Fin k ↦ ¬ (Cprev ∩ A ν).Nonempty
        let Ival : ℝ := if (seq ⟨m, by omega⟩).1 ∈ Hprev then 1 else 0
        let rhoval : ℝ :=
          if Uprev.card = 0 then 0 else kmeansCost (Uprev.biUnion A) Cprev / Uprev.card
        Ival * rhoval
      have hprefix : (fun ω ↦ wastedInd P A j ω * uncoveredAvgCost P A m ω) =
          fun ω ↦ gmid (fun i : Fin j ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hjk⟩ ω, P.hY_mem _ ω⟩) := by
        ext ω
        have hcond : 1 ≤ j ∧ j ≤ k := ⟨by omega, hjk⟩
        simp only [gmid, wastedInd, hcond, and_self, ↓reduceDIte, coveredPoints, coveredClusters,
          uncoveredAvgCost, uncoveredCount, uncoveredPoints, uncoveredClusters, m,
          P.centers_eq_prefix_image (le_of_lt hmk) ω]
      rw [hprefix]
      exact P.integrable_of_prefix hjk gmid
    have hmid_eq : ∫ ω, wastedInd P A j ω * uncoveredAvgCost P A m ω ∂μ =
        ∫ ω, (∑ y ∈ X, P.q jFin ω y * f ω y) ∂μ := by
      have hcongr : ∀ ω, wastedInd P A j ω * uncoveredAvgCost P A m ω = f ω (P.Y jFin ω) := by
        intro ω
        have hcond : 1 ≤ j ∧ j ≤ k := ⟨by omega, hjk⟩
        simp only [wastedInd, hcond, and_self, ↓reduceDIte, f, jFin, m]
        split_ifs <;> simp
      simp_rw [hcongr]
      simpa only [setIntegral_univ] using
        P.setIntegral_eval_Y_eq jFin MeasurableSet.univ f hf_meas hf_bdd
    have hint_rhs : Integrable (fun ω ↦
        (noiseRatio ε / ((k - m : ℕ) : ℝ)) *
          kmeansCost (coveredPoints P A m ω) (P.centers m ω)) μ := by
      refine Integrable.const_mul ?_ _
      let grhs : (Fin m → X) → ℝ := fun seq ↦
        let C := Finset.univ.image fun i : Fin m ↦ (seq i).1
        kmeansCost ((Finset.univ.filter fun ν : Fin k ↦ (C ∩ A ν).Nonempty).biUnion A) C
      have hprefix : (fun ω ↦ kmeansCost (coveredPoints P A m ω) (P.centers m ω)) =
          fun ω ↦ grhs
            (fun i : Fin m ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (le_of_lt hmk)⟩ ω, P.hY_mem _ ω⟩) := by
        ext ω
        simp only [grhs, coveredPoints, coveredClusters, P.centers_eq_prefix_image (le_of_lt hmk) ω]
      rw [hprefix]
      exact P.integrable_of_prefix (le_of_lt hmk) grhs
    have hint_sum : Integrable (fun ω ↦ ∑ y ∈ X, P.q jFin ω y * f ω y) μ := by
      refine MeasureTheory.integrable_finsetSum X fun y hy ↦ ?_
      obtain ⟨M, hM⟩ := hf_bdd y hy
      have hqm : Measurable (fun ω ↦ P.q jFin ω y) := (P.hq_meas jFin y).mono (P.ℱ.le m) le_rfl
      have hfm : Measurable (fun ω ↦ f ω y) := (hf_meas y hy).mono (P.ℱ.le m) le_rfl
      exact Integrable.of_bound (hqm.mul hfm).aestronglyMeasurable (max M 0)
        (ae_of_all _ fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.q_nonneg jFin ω y)]
          calc
            P.q jFin ω y * |f ω y| ≤ 1 * max M 0 :=
              mul_le_mul (P.q_le_one jFin ω y) (le_trans (hM ω) (le_max_left M 0)) (abs_nonneg _)
                zero_le_one
            _ = max M 0 := one_mul _)
    have hpoint_bound : ∀ ω, ∑ y ∈ X, P.q jFin ω y * f ω y ≤
        (noiseRatio ε / ((k - m : ℕ) : ℝ)) *
          kmeansCost (coveredPoints P A m ω) (P.centers m ω) := by
      intro ω
      have hH_sub : coveredPoints P A m ω ⊆ X := by
        intro x hx
        have hunion := coveredPoints_union_uncoveredPoints P hA m ω
        rw [← hunion]
        exact Finset.mem_union_left _ hx
      have hsum_eq : ∑ y ∈ X, P.q jFin ω y * f ω y =
          (∑ y ∈ coveredPoints P A m ω, P.q jFin ω y) * uncoveredAvgCost P A m ω := by
        rw [← Finset.sum_subset hH_sub, Finset.sum_mul]
        · exact Finset.sum_congr rfl fun y hy ↦ by simp [f, hy]
        · intro y _ hnot; simp [f, hnot]
      rw [hsum_eq]
      have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - m by omega)
      by_cases hu0 : uncoveredCount P A m ω = 0
      · simp only [uncoveredAvgCost, hu0, ↓reduceIte, mul_zero]
        exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hkm_pos)) (kmeansCost_nonneg _ _)
      · by_cases hcostU0 : kmeansCost (uncoveredPoints P A m ω) (P.centers m ω) = 0
        · simp only [uncoveredAvgCost, hu0, ↓reduceIte, hcostU0, zero_div, mul_zero]
          exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hkm_pos)) (kmeansCost_nonneg _ _)
        · have hcostU_pos : 0 < kmeansCost (uncoveredPoints P A m ω) (P.centers m ω) :=
            lt_of_le_of_ne (kmeansCost_nonneg _ _) (Ne.symm hcostU0)
          have hcostX_pos : 0 < kmeansCost X (P.centers m ω) := P.kmeansCost_centers_pos hm1 hmk ω
          have hcostX_ge : kmeansCost (uncoveredPoints P A m ω) (P.centers m ω) ≤
              kmeansCost X (P.centers m ω) := by
            rw [kmeansCost_eq_covered_add_uncovered P hA m ω]
            linarith [kmeansCost_nonneg (coveredPoints P A m ω) (P.centers m ω)]
          have hqH_le : ∑ y ∈ coveredPoints P A m ω, P.q jFin ω y ≤
              (1 + ε) * kmeansCost (coveredPoints P A m ω) (P.centers m ω) /
                kmeansCost X (P.centers m ω) := by
            calc
              ∑ y ∈ coveredPoints P A m ω, P.q jFin ω y
                  ≤ ∑ y ∈ coveredPoints P A m ω,
                      (1 + ε) * d2Prob X (P.centers m ω) y :=
                    Finset.sum_le_sum fun y hy ↦
                      (P.hq_step_centers jFin hm1 ω).upper y (hH_sub hy)
              _ = (1 + ε) * kmeansCost (coveredPoints P A m ω) (P.centers m ω) /
                    kmeansCost X (P.centers m ω) := by
                    rw [kmeansCost_eq_sum, Finset.mul_sum, Finset.sum_div]
                    refine Finset.sum_congr rfl fun y hy ↦ ?_
                    rw [d2Prob_of_mem (hH_sub hy)]; ring
          have hqH_le_r : ∑ y ∈ coveredPoints P A m ω, P.q jFin ω y ≤
              noiseRatio ε * kmeansCost (coveredPoints P A m ω) (P.centers m ω) /
                kmeansCost (uncoveredPoints P A m ω) (P.centers m ω) := by
            have h1p_le_r : 1 + ε ≤ noiseRatio ε := by
              rw [noiseRatio_eq, le_div_iff₀ (sub_pos.mpr P.hε1)]
              nlinarith [P.hε0]
            have hstep1 : (1 + ε) * kmeansCost (coveredPoints P A m ω) (P.centers m ω) /
                kmeansCost X (P.centers m ω) ≤
                noiseRatio ε * kmeansCost (coveredPoints P A m ω) (P.centers m ω) /
                  kmeansCost (uncoveredPoints P A m ω) (P.centers m ω) := by
              calc
                (1 + ε) * kmeansCost (coveredPoints P A m ω) (P.centers m ω) /
                    kmeansCost X (P.centers m ω)
                    ≤ (1 + ε) * kmeansCost (coveredPoints P A m ω) (P.centers m ω) /
                        kmeansCost (uncoveredPoints P A m ω) (P.centers m ω) :=
                      div_le_div_of_nonneg_left
                        (mul_nonneg (by linarith [P.hε0]) (kmeansCost_nonneg _ _))
                        hcostU_pos hcostX_ge
                _ ≤ noiseRatio ε * kmeansCost (coveredPoints P A m ω) (P.centers m ω) /
                      kmeansCost (uncoveredPoints P A m ω) (P.centers m ω) :=
                      div_le_div_of_nonneg_right
                        (mul_le_mul_of_nonneg_right h1p_le_r (kmeansCost_nonneg _ _))
                        (le_of_lt hcostU_pos)
            exact le_trans hqH_le hstep1
          have hu_ge : ((k - m : ℕ) : ℝ) ≤ (uncoveredCount P A m ω : ℝ) := by
            exact_mod_cast uncoveredCount_ge P hA m ω
          have hu_pos : (0 : ℝ) < (uncoveredCount P A m ω : ℝ) := lt_of_lt_of_le hkm_pos hu_ge
          unfold uncoveredAvgCost
          simp only [hu0, ↓reduceIte]
          calc
            (∑ y ∈ coveredPoints P A m ω, P.q jFin ω y) *
                (kmeansCost (uncoveredPoints P A m ω) (P.centers m ω) /
                  (uncoveredCount P A m ω : ℝ))
                ≤ (noiseRatio ε * kmeansCost (coveredPoints P A m ω) (P.centers m ω) /
                    kmeansCost (uncoveredPoints P A m ω) (P.centers m ω)) *
                  (kmeansCost (uncoveredPoints P A m ω) (P.centers m ω) /
                    (uncoveredCount P A m ω : ℝ)) :=
                  mul_le_mul_of_nonneg_right hqH_le_r
                    (div_nonneg (le_of_lt hcostU_pos) (le_of_lt hu_pos))
            _ = (noiseRatio ε / (uncoveredCount P A m ω : ℝ)) *
                  kmeansCost (coveredPoints P A m ω) (P.centers m ω) := by
                  field_simp [ne_of_gt hcostU_pos, ne_of_gt hu_pos]
            _ ≤ (noiseRatio ε / ((k - m : ℕ) : ℝ)) *
                  kmeansCost (coveredPoints P A m ω) (P.centers m ω) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_left (by linarith) hkm_pos hu_ge)
                    (kmeansCost_nonneg _ _)
    calc
      ∫ ω, wastedInd P A j ω * uncoveredAvgCost P A j ω ∂μ
          ≤ ∫ ω, wastedInd P A j ω * uncoveredAvgCost P A m ω ∂μ :=
            integral_mono (hterm_int j hj) hint_mid hpt_le
      _ = ∫ ω, (∑ y ∈ X, P.q jFin ω y * f ω y) ∂μ := hmid_eq
      _ ≤ ∫ ω, (noiseRatio ε / ((k - m : ℕ) : ℝ)) *
            kmeansCost (coveredPoints P A m ω) (P.centers m ω) ∂μ :=
            integral_mono hint_sum hint_rhs hpoint_bound
      _ = (noiseRatio ε / ((k - m : ℕ) : ℝ)) *
            ∫ ω, kmeansCost (coveredPoints P A m ω) (P.centers m ω) ∂μ :=
            integral_const_mul _ _
      _ ≤ (noiseRatio ε / ((k - m : ℕ) : ℝ)) * (8 * noiseRatio ε * optCost X k) :=
            mul_le_mul_of_nonneg_left (covered_clusters_bound P hA (le_of_lt hmk))
              (div_nonneg (by linarith) (Nat.cast_nonneg _))
      _ = 8 * (noiseRatio ε) ^ 2 * optCost X k / ((k - (j - 1) : ℕ) : ℝ) := by
            ring
  unfold potential
  rw [MeasureTheory.integral_finsetSum (Finset.Icc 2 k) hterm_int]
  have hharm_eq : ∑ j ∈ Finset.Icc 2 k, ((k - (j - 1) : ℕ) : ℝ)⁻¹ = harmonicNum (k - 1) := by
    rw [harmonicNum_eq_sum]
    refine Finset.sum_nbij (fun j ↦ k - (j - 1)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro h hh
      simp only [Finset.mem_coe, Finset.mem_Icc] at hh
      exact ⟨k + 1 - h, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩
    · intro j _
      rfl
  have hharm_le : harmonicNum (k - 1) ≤ Real.log k + 1 := harmonicNum_pred_le_log_add_one P.hk1
  calc
    ∑ j ∈ Finset.Icc 2 k, ∫ ω, wastedInd P A j ω * uncoveredAvgCost P A j ω ∂μ
        ≤ ∑ j ∈ Finset.Icc 2 k,
            8 * (noiseRatio ε) ^ 2 * optCost X k / ((k - (j - 1) : ℕ) : ℝ) :=
          Finset.sum_le_sum hstep
    _ = 8 * (noiseRatio ε) ^ 2 * optCost X k *
          ∑ j ∈ Finset.Icc 2 k, ((k - (j - 1) : ℕ) : ℝ)⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    _ = 8 * (noiseRatio ε) ^ 2 * optCost X k * harmonicNum (k - 1) := by rw [hharm_eq]
    _ ≤ 8 * (noiseRatio ε) ^ 2 * optCost X k * (Real.log k + 1) :=
          mul_le_mul_of_nonneg_left hharm_le (by
            have ho := optCost_nonneg X k
            positivity)
    _ = 8 * (noiseRatio ε) ^ 2 * (Real.log k + 1) * optCost X k := by ring

end CoreLemmas

end Papers.arxiv_2608_02318

end
