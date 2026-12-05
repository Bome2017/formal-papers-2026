module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Shivaramakrishna Pragada,
   "Energy and independence number", arXiv:2607.19817, https://arxiv.org/abs/2607.19817.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19817.DeletionInequality
public import Papers.arxiv_2607_19817.HierarchyBounds
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.Combinatorics.SpectralGraph.ShannonPower
import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Proof of Fajtlowicz's Energy-Independence Conjecture and Corollaries

This module formalizes Section 3 and the Section 1 corollaries of Hitesh Kumar and
Shivaramakrishna Pragada, *Energy and independence number* (`arXiv:2607.19817`), under standard
Lean axioms.

Combining the closed-neighbourhood deletion inequality from `DeletionInequality` with the
structural bounds from `EnergySDP` and `HierarchyBounds`, we prove Theorem 1.2 (settling
Conjecture 1.1 of Fajtlowicz), deduce the vertex-cover, adjacency-inertia, and
theta/projective-rank/fractional-chromatic corollaries from Section 1, and verify tightness on
complete graphs $K_n$ (including $K_3$) and strict separation on the 5-cycle $C_5$.

## Main declarations

- **Main theorem (Theorem 1.2 / Conjecture 1.1)**:
  `two_mul_card_sub_indepNum_le_energy`, `fajtlowicz_conjecture_energy_ge`.
- **Section 1 corollaries**:
  `two_mul_vertexCoverNum_toNat_le_energy`, `two_mul_le_energy_of_vertexCoverNum_eq`,
  `two_mul_max_inertia_le_energy`, `two_mul_posInertia_le_energy`,
  `two_mul_negInertia_le_energy`, `two_mul_card_pos_adjEigenvalues_le_energy`,
  `two_mul_card_neg_adjEigenvalues_le_energy`, `two_mul_card_sub_schrijverTheta_le_energy`,
  `two_mul_card_sub_lovaszTheta_le_energy`, `two_mul_card_sub_projectiveRank_compl_le_energy`,
  `two_mul_card_sub_fractionalChromaticNumber_compl_le_energy`, `energy_ge_hierarchy_bounds`.
- **Canonical benchmarks**:
  `energy_eq_two_mul_card_sub_indepNum_top`, `benchmark_complete_fin_three`,
  `charpoly_adjMatrix_cycleGraph_five`, `energy_cycleGraph_five`, `benchmark_cycleGraph_five`.

## Source correspondence

Corresponds to `energy_independence.tex`:
- Section 3 (`\label{sec:main_proof}`, lines 258–287) and Section 1 `\label{thm:main}`,
  `\label{conj:energy}` (lines 93–96, 116–119):
  `two_mul_card_sub_indepNum_le_energy`, `fajtlowicz_conjecture_energy_ge`.
- Section 1, `\label{eq:tau}` (lines 99–103):
  `two_mul_vertexCoverNum_toNat_le_energy`, `two_mul_le_energy_of_vertexCoverNum_eq`.
- Section 1, inertia corollary (lines 123–128):
  `two_mul_max_inertia_le_energy`, `two_mul_posInertia_le_energy`,
  `two_mul_negInertia_le_energy`, `two_mul_card_pos_adjEigenvalues_le_energy`,
  `two_mul_card_neg_adjEigenvalues_le_energy`.
- Section 1, `\label{eq:fractional_chromatic}` and sandwich corollaries (lines 109–112, 130–133):
  `two_mul_card_sub_schrijverTheta_le_energy`, `two_mul_card_sub_lovaszTheta_le_energy`,
  `two_mul_card_sub_projectiveRank_compl_le_energy`,
  `two_mul_card_sub_fractionalChromaticNumber_compl_le_energy`, `energy_ge_hierarchy_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19817

open scoped Papers.arxiv_2607_19817

/-! ### 1. Main Theorem: Proof by Strong Induction on Order -/

section MainTheorem

private lemma two_mul_card_sub_indepNum_le_energy_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      2 * ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) ≤ G.energy := by
  intro n
  refine Nat.strongRecOn
    (motive := fun n ↦ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      2 * ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) ≤ G.energy)
    n fun m ih {V} _ _ G _ hm ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hcard0 : Fintype.card V = 0 := hm
    have hind0 : G.indepNum = 0 := by
      have hle := indepNum_le_card G
      omega
    have he0 : G.energy = 0 := by
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
      exact G.energy_eq_zero_iff_eq_bot.mpr (Subsingleton.elim G ⊥)
    rw [hcard0, hind0, he0]
    norm_num
  · by_cases hm1 : m = 1
    · subst hm1
      have hcard1 : Fintype.card V = 1 := hm
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hind1 : G.indepNum = 1 :=
        le_antisymm (hcard1 ▸ indepNum_le_card G) G.one_le_indepNum
      have he0 : G.energy = 0 := by
        have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact G.energy_eq_zero_iff_eq_bot.mpr (Subsingleton.elim G ⊥)
      rw [hcard1, hind1, he0]
      norm_num
    · have hcard2 : 2 ≤ Fintype.card V := by omega
      have hterm :
          ∀ v : V,
            2 * ((Fintype.card V : ℝ) - (G.indepNum : ℝ) - (G.degree v : ℝ)) ≤
              (G.deleteClosedNeighborhood v).energy := by
        intro v
        have hdeg_le : 1 + G.degree v ≤ Fintype.card V := one_add_degree_le_card G v
        have hdel_card :
            Fintype.card {u : V // u ∉ G.closedNeighborSet v} =
              Fintype.card V - 1 - G.degree v :=
          card_notMem_closedNeighborSet G v
        have hlt : Fintype.card {u : V // u ∉ G.closedNeighborSet v} < m := by omega
        have hih := ih (Fintype.card {u : V // u ∉ G.closedNeighborSet v}) hlt
          (G.deleteClosedNeighborhood v) rfl
        have hcard_cast :
            (Fintype.card {u : V // u ∉ G.closedNeighborSet v} : ℝ) =
              (Fintype.card V : ℝ) - 1 - (G.degree v : ℝ) := by
          have hnat :
              Fintype.card {u : V // u ∉ G.closedNeighborSet v} + (1 + G.degree v) =
                Fintype.card V := by
            omega
          have hreal :
              ((Fintype.card {u : V // u ∉ G.closedNeighborSet v} : ℝ)) +
                (1 + (G.degree v : ℝ)) = (Fintype.card V : ℝ) := by
            exact_mod_cast hnat
          linarith
        have hind_del :
            ((G.deleteClosedNeighborhood v).indepNum : ℝ) ≤ (G.indepNum : ℝ) - 1 := by
          have hreal :
              ((G.deleteClosedNeighborhood v).indepNum : ℝ) + 1 ≤ (G.indepNum : ℝ) := by
            exact_mod_cast indepNum_deleteClosedNeighborhood_add_one_le G v
          linarith
        linarith
      have hsum_deg :
          (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
        rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
      have hsum_lower :
          2 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) -
              2 * (G.edgeFinset.card : ℝ)) ≤
            ∑ v : V, (G.deleteClosedNeighborhood v).energy := by
        have hsum_le :
            (∑ v : V, 2 * ((Fintype.card V : ℝ) - (G.indepNum : ℝ) - (G.degree v : ℝ))) ≤
              ∑ v : V, (G.deleteClosedNeighborhood v).energy :=
          Finset.sum_le_sum fun v _ ↦ hterm v
        have heval :
            (∑ v : V, 2 * ((Fintype.card V : ℝ) - (G.indepNum : ℝ) - (G.degree v : ℝ))) =
              2 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) -
                2 * (G.edgeFinset.card : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, hsum_deg]
        linarith
      have hdel_ineq := neighbourhood_deletion_inequality G
      have hmul :
          (Fintype.card V : ℝ) * (2 * ((Fintype.card V : ℝ) - (G.indepNum : ℝ))) ≤
            (Fintype.card V : ℝ) * G.energy := by
        linarith
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : 0 < Fintype.card V)
      exact le_of_mul_le_mul_left hmul hn_pos

/-- **Fajtlowicz's energy-independence conjecture**: for every finite simple graph `G` of order
`n = Fintype.card V`, `2 * (n - α(G)) ≤ E(G)`. -/
theorem two_mul_card_sub_indepNum_le_energy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) ≤ G.energy :=
  two_mul_card_sub_indepNum_le_energy_aux (Fintype.card V) G rfl

/-- Natural-number subtraction form of the energy-independence inequality:
`2 * (Fintype.card V - G.indepNum) ≤ G.energy`. -/
theorem fajtlowicz_conjecture_energy_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((Fintype.card V - G.indepNum : ℕ) : ℝ) ≤ G.energy := by
  have hle : G.indepNum ≤ Fintype.card V := indepNum_le_card G
  have hcast : ((Fintype.card V - G.indepNum : ℕ) : ℝ) =
      (Fintype.card V : ℝ) - (G.indepNum : ℝ) := by
    have hnat : Fintype.card V - G.indepNum + G.indepNum = Fintype.card V := Nat.sub_add_cancel hle
    have hreal : ((Fintype.card V - G.indepNum : ℕ) : ℝ) + (G.indepNum : ℝ) =
        (Fintype.card V : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hcast]
  exact two_mul_card_sub_indepNum_le_energy G

end MainTheorem

/-! ### 2. Section 1 Corollaries: Vertex Cover, Inertia, and SDP Hierarchy -/

section Corollaries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Vertex-cover energy bound (Akbari–Küçükçifçi–Saveh–Yazıcı conjecture)**: via Gallai's
identity `α(G) + τ(G) = n`, `2 * G.vertexCoverNum.toNat ≤ G.energy`. -/
theorem two_mul_vertexCoverNum_toNat_le_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.vertexCoverNum.toNat : ℝ) ≤ G.energy := by
  rw [vertexCoverNum_toNat_eq_card_sub_indepNum G]
  exact fajtlowicz_conjecture_energy_ge G

/-- `ℕ∞`-equality variant of the vertex-cover energy bound: if `G.vertexCoverNum = (k : ℕ∞)`,
then `2 * (k : ℝ) ≤ G.energy`. -/
theorem two_mul_le_energy_of_vertexCoverNum_eq (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : G.vertexCoverNum = (k : ℕ∞)) : 2 * (k : ℝ) ≤ G.energy := by
  have htoNat : G.vertexCoverNum.toNat = k := by simp [hk]
  rw [← htoNat]
  exact two_mul_vertexCoverNum_toNat_le_energy G

/-- **Adjacency inertia corollary (resolving Aouchiche–Hansen Conjectures #20 and #21)**:
`2 * max (n⁺(G)) (n⁻(G)) ≤ G.energy`. -/
theorem two_mul_max_inertia_le_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (max G.isHermitian_adjMatrix_real.posInertia
      G.isHermitian_adjMatrix_real.negInertia : ℝ) ≤ G.energy := by
  have hnat :
      max G.isHermitian_adjMatrix_real.posInertia G.isHermitian_adjMatrix_real.negInertia ≤
        Fintype.card V - G.indepNum :=
    max_inertia_le_card_sub_indepNum G
  have hreal :
      (max G.isHermitian_adjMatrix_real.posInertia G.isHermitian_adjMatrix_real.negInertia : ℝ) ≤
        ((Fintype.card V - G.indepNum : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact (mul_le_mul_of_nonneg_left hreal (by norm_num)).trans (fajtlowicz_conjecture_energy_ge G)

/-- **Aouchiche–Hansen Conjecture #20**: `2 * n⁺(G) ≤ G.energy`. -/
theorem two_mul_posInertia_le_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.isHermitian_adjMatrix_real.posInertia : ℝ) ≤ G.energy := by
  have hle :
      (G.isHermitian_adjMatrix_real.posInertia : ℝ) ≤
        (max G.isHermitian_adjMatrix_real.posInertia
          G.isHermitian_adjMatrix_real.negInertia : ℝ) := by
    exact_mod_cast le_max_left G.isHermitian_adjMatrix_real.posInertia
      G.isHermitian_adjMatrix_real.negInertia
  exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans (two_mul_max_inertia_le_energy G)

/-- **Aouchiche–Hansen Conjecture #21**: `2 * n⁻(G) ≤ G.energy`. -/
theorem two_mul_negInertia_le_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.isHermitian_adjMatrix_real.negInertia : ℝ) ≤ G.energy := by
  have hle :
      (G.isHermitian_adjMatrix_real.negInertia : ℝ) ≤
        (max G.isHermitian_adjMatrix_real.posInertia
          G.isHermitian_adjMatrix_real.negInertia : ℝ) := by
    exact_mod_cast le_max_right G.isHermitian_adjMatrix_real.posInertia
      G.isHermitian_adjMatrix_real.negInertia
  exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans (two_mul_max_inertia_le_energy G)

/-- Positive adjacency-eigenvalue count form of Conjecture #20:
`2 * #{i | 0 < λᵢ(G)} ≤ E(G)`. -/
theorem two_mul_card_pos_adjEigenvalues_le_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i).card : ℝ) ≤
      G.energy := by
  rw [← posInertia_adjMatrix_eq_card_pos_adjEigenvalues G]
  exact two_mul_posInertia_le_energy G

/-- Negative adjacency-eigenvalue count form of Conjecture #21:
`2 * #{i | λᵢ(G) < 0} ≤ E(G)`. -/
theorem two_mul_card_neg_adjEigenvalues_le_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i < 0).card : ℝ) ≤
      G.energy := by
  rw [← negInertia_adjMatrix_eq_card_neg_adjEigenvalues G]
  exact two_mul_negInertia_le_energy G

/-- **Schrijver theta bound**: `2 * (n - ϑ⁻(G)) ≤ E(G)`. -/
theorem two_mul_card_sub_schrijverTheta_le_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((Fintype.card V : ℝ) - G.schrijverTheta) ≤ G.energy := by
  have h := (theta_projectiveRank_fractionalChromatic_chain G).1
  linarith [two_mul_card_sub_indepNum_le_energy G]

/-- **Lovász theta bound (settling Abiad et al. Conjecture 6.1)**: `2 * (n - ϑ(G)) ≤ E(G)`. -/
theorem two_mul_card_sub_lovaszTheta_le_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((Fintype.card V : ℝ) - G.lovaszTheta) ≤ G.energy := by
  have h := (theta_projectiveRank_fractionalChromatic_chain G).2.1
  linarith [two_mul_card_sub_schrijverTheta_le_energy G]

/-- **Projective rank bound**: `2 * (n - ξ_f(Gᶜ)) ≤ E(G)`. -/
theorem two_mul_card_sub_projectiveRank_compl_le_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((Fintype.card V : ℝ) - projectiveRank Gᶜ) ≤ G.energy := by
  have h := (theta_projectiveRank_fractionalChromatic_chain G).2.2.1
  linarith [two_mul_card_sub_lovaszTheta_le_energy G]

/-- **Fractional chromatic complement bound (Abiad–Coutinho–Juliano–Reijnders)**:
`2 * (n - χ_f(Gᶜ)) ≤ E(G)`. -/
theorem two_mul_card_sub_fractionalChromaticNumber_compl_le_energy (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * ((Fintype.card V : ℝ) - Gᶜ.fractionalChromaticNumber) ≤ G.energy := by
  have h := (theta_projectiveRank_fractionalChromatic_chain G).2.2.2
  linarith [two_mul_card_sub_projectiveRank_compl_le_energy G]

/-- Full semidefinite and chromatic relaxation hierarchy culminating in the energy-independence
inequality:
`2(n - χ_f(Gᶜ)) ≤ 2(n - ξ_f(Gᶜ)) ≤ 2(n - ϑ(G)) ≤ 2(n - ϑ⁻(G)) ≤ 2(n - α(G)) ≤ E(G)`. -/
theorem energy_ge_hierarchy_bounds (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((Fintype.card V : ℝ) - Gᶜ.fractionalChromaticNumber) ≤
        2 * ((Fintype.card V : ℝ) - projectiveRank Gᶜ) ∧
      2 * ((Fintype.card V : ℝ) - projectiveRank Gᶜ) ≤
        2 * ((Fintype.card V : ℝ) - G.lovaszTheta) ∧
      2 * ((Fintype.card V : ℝ) - G.lovaszTheta) ≤
        2 * ((Fintype.card V : ℝ) - G.schrijverTheta) ∧
      2 * ((Fintype.card V : ℝ) - G.schrijverTheta) ≤
        2 * ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) ∧
      2 * ((Fintype.card V : ℝ) - (G.indepNum : ℝ)) ≤ G.energy := by
  rcases theta_projectiveRank_fractionalChromatic_chain G with ⟨h1, h2, h3, h4⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    two_mul_card_sub_indepNum_le_energy G⟩

end Corollaries

/-! ### 3. Non-Vacuity and Canonical Benchmarks ($K_n$, $K_3$, and $C_5$) -/

section Benchmarks

/-- Tightness of the energy-independence inequality on every nonempty complete graph `K_n`:
`(⊤ : SimpleGraph (Fin n)).energy = 2 * (n - α(K_n))`. -/
theorem energy_eq_two_mul_card_sub_indepNum_top {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).energy =
      2 * ((Fintype.card (Fin n) : ℝ) - ((⊤ : SimpleGraph (Fin n)).indepNum : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.energy_top hn, SimpleGraph.indepNum_top_of_nonempty, Fintype.card_fin]
  have hnat : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hreal : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_one]
  linarith

/-- Non-vacuity and sharpness benchmark on the triangle `K_3 = (⊤ : SimpleGraph (Fin 3))`:
the energy-independence inequality holds with equality `4 = 4`, and the neighbourhood deletion
inequality holds with equality `12 + 0 = 12`. -/
theorem benchmark_complete_fin_three :
    (⊤ : SimpleGraph (Fin 3)).indepNum = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).energy = 4 ∧
      2 * ((Fintype.card (Fin 3) : ℝ) - ((⊤ : SimpleGraph (Fin 3)).indepNum : ℝ)) =
        (⊤ : SimpleGraph (Fin 3)).energy ∧
      4 * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) +
        ∑ v : Fin 3, ((⊤ : SimpleGraph (Fin 3)).deleteClosedNeighborhood v).energy =
        (Fintype.card (Fin 3) : ℝ) * (⊤ : SimpleGraph (Fin 3)).energy := by
  have hind : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 :=
    SimpleGraph.indepNum_top_of_nonempty
  have hen : (⊤ : SimpleGraph (Fin 3)).energy = 4 := by
    rw [SimpleGraph.energy_top (by decide : 1 ≤ 3)]
    norm_num
  have htight :
      2 * ((Fintype.card (Fin 3) : ℝ) - ((⊤ : SimpleGraph (Fin 3)).indepNum : ℝ)) =
        (⊤ : SimpleGraph (Fin 3)).energy :=
    (energy_eq_two_mul_card_sub_indepNum_top (n := 3) (by decide)).symm
  have hedge : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hdel :
      ∀ v : Fin 3, ((⊤ : SimpleGraph (Fin 3)).deleteClosedNeighborhood v).energy = 0 := by
    intro v
    have : IsEmpty {u : Fin 3 // u ∉ (⊤ : SimpleGraph (Fin 3)).closedNeighborSet v} := by
      refine ⟨fun ⟨u, hu⟩ ↦ ?_⟩
      simp only [SimpleGraph.mem_closedNeighborSet, SimpleGraph.top_adj, not_or, not_ne_iff] at hu
      exact hu.1 hu.2.symm
    exact (SimpleGraph.energy_eq_zero_iff_eq_bot _).mpr (Subsingleton.elim _ ⊥)
  refine ⟨hind, hen, htight, ?_⟩
  rw [hedge, hen, Finset.sum_eq_zero fun v _ ↦ hdel v]
  norm_num

/-- Characteristic polynomial of the real adjacency matrix of `cycleGraph 5`:
`((cycleGraph 5).adjMatrix ℝ).charpoly = (X - 2) * (X ^ 2 + X - 1) ^ 2`. -/
theorem charpoly_adjMatrix_cycleGraph_five :
    ((SimpleGraph.cycleGraph 5).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2 := by
  have hA :
      (SimpleGraph.cycleGraph 5).adjMatrix ℤ =
        Matrix.of fun i j : Fin 5 ↦
          if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then (1 : ℤ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hint :
      ((SimpleGraph.cycleGraph 5).adjMatrix ℤ).charpoly =
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2 := by
    rw [hA, Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Matrix.det_fin_four, Matrix.sub_apply, Matrix.submatrix_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Fin.succAbove, Fin.lt_def]
    norm_num [Matrix.of_apply]
    ring
  have hmap :
      (SimpleGraph.cycleGraph 5).adjMatrix ℝ =
        ((SimpleGraph.cycleGraph 5).adjMatrix ℤ).map (Int.castRingHom ℝ) := by
    ext i j
    by_cases hadj : (SimpleGraph.cycleGraph 5).Adj i j <;>
      simp [SimpleGraph.adjMatrix_apply, hadj]
  have hcp :
      ((SimpleGraph.cycleGraph 5).adjMatrix ℝ).charpoly =
        (((SimpleGraph.cycleGraph 5).adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) := by
    rw [hmap, ← Matrix.charpoly_map]
  rw [hcp, hint]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, eq_intCast, Int.cast_ofNat]
  simp only [← Polynomial.C_ofNat]

/-- Exact graph energy of the 5-cycle `cycleGraph 5`:
`E(C_5) = 2 + 2 * √5`. -/
theorem energy_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).energy = 2 + 2 * Real.sqrt 5 := by
  let φ₁ : ℝ := (-1 + Real.sqrt 5) / 2
  let φ₂ : ℝ := (-1 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad :
      (Polynomial.X - Polynomial.C φ₁) * (Polynomial.X - Polynomial.C φ₂) =
        Polynomial.X ^ 2 + Polynomial.X - 1 := by
    have hsum : φ₁ + φ₂ = -1 := by dsimp [φ₁, φ₂]; ring
    have hprod : φ₁ * φ₂ = -1 := by
      dsimp [φ₁, φ₂]
      calc ((-1 + Real.sqrt 5) / 2) * ((-1 - Real.sqrt 5) / 2)
          = (1 - Real.sqrt 5 ^ 2) / 4 := by ring
        _ = (1 - 5) / 4 := by rw [hsq5]
        _ = -1 := by norm_num
    calc (Polynomial.X - Polynomial.C φ₁) * (Polynomial.X - Polynomial.C φ₂)
        = Polynomial.X ^ 2 - Polynomial.C (φ₁ + φ₂) * Polynomial.X +
            Polynomial.C (φ₁ * φ₂) := by
          simp only [Polynomial.C_add, Polynomial.C_mul]
          ring
      _ = Polynomial.X ^ 2 + Polynomial.X - 1 := by
          rw [hsum, hprod, map_neg, map_one]
          ring
  have hcp :
      ((SimpleGraph.cycleGraph 5).adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C 2) ^ 1 *
          ((Polynomial.X - Polynomial.C φ₁) ^ 2 * (Polynomial.X - Polynomial.C φ₂) ^ 2) := by
    rw [charpoly_adjMatrix_cycleGraph_five, ← hquad, pow_one]
    ring
  have hp1 : (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 1 ≠ 0 :=
    pow_ne_zero 1 (Polynomial.X_sub_C_ne_zero 2)
  have hq1 : (Polynomial.X - Polynomial.C φ₁) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero φ₁)
  have hq2 : (Polynomial.X - Polynomial.C φ₂) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero φ₂)
  rw [SimpleGraph.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul hp1 (mul_ne_zero hq1 hq2) hcp,
    Matrix.sum_abs_roots_mul hq1 hq2,
    Matrix.sum_map_abs_roots_X_sub_C_pow,
    Matrix.sum_map_abs_roots_X_sub_C_pow,
    Matrix.sum_map_abs_roots_X_sub_C_pow]
  have hlt1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ₁_pos : 0 < φ₁ := by dsimp [φ₁]; linarith
  have hφ₂_neg : φ₂ < 0 := by dsimp [φ₂]; linarith
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hφ₁_pos, abs_of_neg hφ₂_neg]
  dsimp [φ₁, φ₂]
  ring

/-- Benchmark on the 5-cycle `cycleGraph 5`: `α(C_5) = 2`, `ϑ(C_5) = √5`,
`E(C_5) = 2 + 2√5`, and strict separation `2(5 - ϑ(C_5)) < 2(5 - α(C_5)) < E(C_5)`. -/
theorem benchmark_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).indepNum = 2 ∧
      (SimpleGraph.cycleGraph 5).lovaszTheta = Real.sqrt 5 ∧
      (SimpleGraph.cycleGraph 5).energy = 2 + 2 * Real.sqrt 5 ∧
      2 * ((Fintype.card (Fin 5) : ℝ) - (SimpleGraph.cycleGraph 5).lovaszTheta) <
        2 * ((Fintype.card (Fin 5) : ℝ) - ((SimpleGraph.cycleGraph 5).indepNum : ℝ)) ∧
      2 * ((Fintype.card (Fin 5) : ℝ) - ((SimpleGraph.cycleGraph 5).indepNum : ℝ)) <
        (SimpleGraph.cycleGraph 5).energy := by
  have hind : (SimpleGraph.cycleGraph 5).indepNum = 2 := SimpleGraph.indepNum_cycleGraph_five
  have htheta : (SimpleGraph.cycleGraph 5).lovaszTheta = Real.sqrt 5 :=
    SimpleGraph.lovaszTheta_cycleGraph_five
  have hen : (SimpleGraph.cycleGraph 5).energy = 2 + 2 * Real.sqrt 5 := energy_cycleGraph_five
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hind, htheta, hen, ?_, ?_⟩
  · rw [hind, htheta, Fintype.card_fin]
    norm_num
    linarith
  · rw [hind, hen, Fintype.card_fin]
    norm_num
    linarith

end Benchmarks

end Papers.arxiv_2607_19817
