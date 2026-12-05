module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20961.Curvature
public import Papers.arxiv_2609_20961.MonotoneEnds
public import PaperLib.Order.Monotone.UnimodalSequence

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Central Log-Concavity and Unimodality of Independence Sequences for Large Forests

Synthesis of the central hard-core local limit log-concavity estimate with the monotone initial
and antitone terminal segments for independence sequences of sufficiently large finite forests:

1. `central_logConcave`: strict log-concavity
   $i_k(F)^2 > i_{k - 1}(F) i_{k + 1}(F)$ for all sufficiently large finite forests $F$ on $n$
   vertices and every integer $k$ satisfying $n / 5 \le k \le 17 \alpha(F) / 25$.
2. `forest_indepSeq_unimodal`: unimodality of the finite independence sequence
   $(i_0(F), i_1(F), \dots, i_{\alpha(F)}(F))$ for every sufficiently large finite forest $F$.
3. `exists_large_forest_witness` and `exists_large_tree_unimodal_witness`: non-vacuity witnesses
   instantiating the standing hypotheses and unimodality conclusion on concrete path graphs.

## Main declarations

- `Papers.arxiv_2609_20961.central_logConcave`
- `Papers.arxiv_2609_20961.forest_indepSeq_unimodal`
- `Papers.arxiv_2609_20961.exists_large_forest_witness`
- `Papers.arxiv_2609_20961.exists_large_tree_unimodal_witness`

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Theorem 1.1 and Theorem 1.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open SimpleGraph

/-- Strict log-concavity of the independence sequence on the central index interval
$n / 5 \le k \le 17 \alpha(F) / 25$ for all sufficiently large finite forests $F$ on $n$
vertices. -/
theorem central_logConcave :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V : Type*} [Fintype V], N₀ ≤ Fintype.card V →
      ∀ (F : SimpleGraph V), F.IsAcyclic → ∀ k : ℕ,
        (Fintype.card V : ℝ) / 5 ≤ (k : ℝ) →
        (k : ℝ) ≤ 17 * (F.indepNum : ℝ) / 25 →
        F.indepSetCount k ^ 2 > F.indepSetCount (k - 1) * F.indepSetCount (k + 1) := by
  obtain ⟨N₀, hN₀, hmean⟩ := exists_mean_interval_logConcave
  refine ⟨N₀, hN₀, fun {V} _ hN F hF k hk_lo hk_hi ↦ ?_⟩
  have hcard_pos : 0 < Fintype.card V := lt_of_lt_of_le (by omega) hN
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  obtain ⟨hμ_lo, hμ_hi⟩ := forest_hardCoreMean_range hF
  exact hmean hN F hF k (hμ_lo.trans hk_lo) (hk_hi.trans hμ_hi.le)

/-- Unimodality of the independence sequence $(i_0(F), \dots, i_{\alpha(F)}(F))$ for all
sufficiently large finite forests $F$. -/
theorem forest_indepSeq_unimodal :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {V : Type*} [Fintype V], N₀ ≤ Fintype.card V →
      ∀ (F : SimpleGraph V), F.IsAcyclic →
        IsUnimodalFin (fun k : Fin (F.indepNum + 1) ↦ F.indepSetCount k.1) := by
  classical
  obtain ⟨N₁, _, hcent⟩ := central_logConcave
  refine ⟨max N₁ 100, by omega, fun {V} _ hN F hF ↦ ?_⟩
  have hN₁ : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hN
  have hn100 : 100 ≤ Fintype.card V := (le_max_right _ _).trans hN
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have htwo : Fintype.card V ≤ 2 * F.indepNum := acyclic_card_le_two_mul_indepNum hF
  have hα50 : 50 ≤ F.indepNum := by omega
  let L : ℕ := ⌈(Fintype.card V : ℝ) / 4⌉₊
  let R : ℕ := ⌈(2 * (F.indepNum : ℝ) - 1) / 3⌉₊
  have hn_real : (Fintype.card V : ℝ) ≤ 2 * (F.indepNum : ℝ) := by exact_mod_cast htwo
  have hα_real : (50 : ℝ) ≤ (F.indepNum : ℝ) := by exact_mod_cast hα50
  have hL_ge : (Fintype.card V : ℝ) / 5 ≤ (L : ℝ) := by
    have hL_ceil : (Fintype.card V : ℝ) / 4 ≤ (L : ℝ) := Nat.le_ceil _
    linarith
  have hL_lt : (L : ℝ) < (Fintype.card V : ℝ) / 4 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hR_ge : (2 * (F.indepNum : ℝ) - 1) / 3 ≤ (R : ℝ) := Nat.le_ceil _
  have hR_lt : (R : ℝ) < (2 * (F.indepNum : ℝ) - 1) / 3 + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hLR_real : (L : ℝ) < (R : ℝ) := by linarith
  have hLR : L ≤ R := by exact_mod_cast hLR_real.le
  have hR_hi : (R : ℝ) ≤ 17 * (F.indepNum : ℝ) / 25 := by linarith
  have hR_le_α : R ≤ F.indepNum := by
    have h : (R : ℝ) ≤ (F.indepNum : ℝ) := by linarith
    exact_mod_cast h
  have hcent_range : ∀ k : ℕ, L ≤ k → k ≤ R →
      F.indepSetCount k ^ 2 > F.indepSetCount (k - 1) * F.indepSetCount (k + 1) := by
    intro k hkL hkR
    have hkL_r : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkL
    have hkR_r : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast hkR
    exact hcent hN₁ F hF k (hL_ge.trans hkL_r) (hkR_r.trans hR_hi)
  let S : Finset ℕ := (Finset.Icc L R).filter
    fun k ↦ k = R ∨ F.indepSetCount (k + 1) ≤ F.indepSetCount k
  have hR_mem : R ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩, Or.inl rfl⟩
  let m : ℕ := S.min' ⟨R, hR_mem⟩
  have hm_mem : m ∈ S := Finset.min'_mem S ⟨R, hR_mem⟩
  have hm_icc : m ∈ Finset.Icc L R := (Finset.mem_filter.mp hm_mem).1
  have hLm : L ≤ m := (Finset.mem_Icc.mp hm_icc).1
  have hmR : m ≤ R := (Finset.mem_Icc.mp hm_icc).2
  have hm_prop : m = R ∨ F.indepSetCount (m + 1) ≤ F.indepSetCount m :=
    (Finset.mem_filter.mp hm_mem).2
  have hm_lt_α : m < F.indepNum + 1 := by omega
  have hanti_mid : ∀ k : ℕ, m ≤ k → k < R →
      F.indepSetCount (k + 1) ≤ F.indepSetCount k := by
    intro k hmk hkR
    induction k, hmk using Nat.le_induction with
    | base =>
      rcases hm_prop with heq | hle
      · exact absurd heq hkR.ne
      · exact hle
    | succ t hmt ih =>
      have htR : t < R := by omega
      have hprev : F.indepSetCount (t + 1) ≤ F.indepSetCount t := ih htR
      have hlogc := hcent_range (t + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hlogc
      have hmul : F.indepSetCount t * F.indepSetCount (t + 2) <
          F.indepSetCount t * F.indepSetCount (t + 1) := by
        calc
          F.indepSetCount t * F.indepSetCount (t + 2)
            < F.indepSetCount (t + 1) ^ 2 := hlogc
          _ = F.indepSetCount (t + 1) * F.indepSetCount (t + 1) := sq _
          _ ≤ F.indepSetCount t * F.indepSetCount (t + 1) := Nat.mul_le_mul_right _ hprev
      exact (Nat.lt_of_mul_lt_mul_left hmul).le
  refine ⟨⟨m, hm_lt_α⟩, IsModeOfFin.of_adjacent (fun i hi him ↦ ?_) (fun j hj hmj ↦ ?_)⟩
  · change F.indepSetCount i.1 ≤ F.indepSetCount (i.1 + 1)
    have him' : i.1 < m := him
    rcases le_or_gt (i.1 + 1) L with hiL | hLi
    · exact acyclic_indepSetCount_mono_prefix hF (Nat.le_succ i.1) hiL
    · have hi_mem_icc : i.1 ∈ Finset.Icc L R := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hi_not_mem : i.1 ∉ S := fun hiS ↦ by
        have hmi : m ≤ i.1 := Finset.min'_le S i.1 hiS
        omega
      have hnot : ¬ (i.1 = R ∨ F.indepSetCount (i.1 + 1) ≤ F.indepSetCount i.1) := by
        intro hdisj
        exact hi_not_mem (Finset.mem_filter.mpr ⟨hi_mem_icc, hdisj⟩)
      omega
  · change F.indepSetCount (j.1 + 1) ≤ F.indepSetCount j.1
    have hmj' : m ≤ j.1 := hmj
    rcases le_or_gt R j.1 with hRj | hjR
    · exact bipartite_indepSetCount_anti_tail hF.isBipartite hRj (Nat.le_succ j.1)
        (by omega : j.1 + 1 ≤ F.indepNum)
    · exact hanti_mid j.1 hmj' hjR

/-- Non-vacuity witness showing that arbitrarily large nonempty finite forests exist. -/
theorem exists_large_forest_witness (N₀ : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      N₀ ≤ Fintype.card V ∧ F.IsAcyclic ∧ Nonempty V :=
  ⟨Fin (N₀ + 2), inferInstance, SimpleGraph.pathGraph (N₀ + 2), by simp,
    SimpleGraph.isAcyclic_pathGraph (N₀ + 2), ⟨0⟩⟩

/-- Non-vacuity witness instantiating the unimodality theorem on a finite path tree with at
least `100` vertices and nontrivial independence-sequence index type. -/
theorem exists_large_tree_unimodal_witness :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      100 ≤ Fintype.card V ∧ F.IsTree ∧ Nontrivial (Fin (F.indepNum + 1)) ∧
        IsUnimodalFin (fun k : Fin (F.indepNum + 1) ↦ F.indepSetCount k.1) := by
  obtain ⟨N₀, _, hmain⟩ := forest_indepSeq_unimodal
  let F : SimpleGraph (Fin (N₀ + 100)) := SimpleGraph.pathGraph (N₀ + 100)
  have hTree : F.IsTree := by
    change (SimpleGraph.pathGraph ((N₀ + 99) + 1)).IsTree
    exact SimpleGraph.isTree_pathGraph_add_one (N₀ + 99)
  have hα : 1 ≤ F.indepNum := by
    have hv : F.IsIndepSet (({0} : Finset (Fin (N₀ + 100))) : Set (Fin (N₀ + 100))) := by
      simp [IsIndepSet]
    simpa using hv.card_le_indepNum
  have hNontriv : Nontrivial (Fin (F.indepNum + 1)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact ⟨Fin (N₀ + 100), inferInstance, F, by simp, hTree, hNontriv,
    hmain (by simp) F hTree.isAcyclic⟩

end Papers.arxiv_2609_20961
