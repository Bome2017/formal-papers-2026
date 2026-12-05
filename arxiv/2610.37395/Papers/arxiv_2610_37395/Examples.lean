module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weining Zhu, "Code uniqueness of 4-cell
   connected disjoint clusters in spatial chromatic model", arXiv:2610.37395 (v1),
   https://arxiv.org/abs/2610.37395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37395.Main

/-!
# Worked Examples, Joint Non-Vacuity Witnesses, and Sharpness Counterexamples

Formalizes the concrete spatial chromatic model examples from Figures 1 and 2 of Weining Zhu,
*"Code uniqueness of 4-cell connected disjoint clusters in spatial chromatic model"*
(`arXiv:2610.37395v1`), together with a joint non-vacuity witness for `IsMCCDClusters 4` and
sharpness examples showing that neither disjointness nor 4-cell connectivity can be omitted
from Theorem 1.

## Main declarations

- `fig1_chamberCode_rrb`:
  Fig. 1(f) concrete 3-entity planar configuration `{R, G, B}` in general position whose `(RRB)`
  chamber receives chromatic code `(2, 1, 0)`.
- `fig2a_two_cluster_code`, `fig2a_four_cluster_code`:
  Fig. 2(a) 2-cc and 4-cc clusters on 4 entities with chromatic codes `(4, 1, 6, 1)` and
  `(3, 11, 2, 8)`.
- `fig2b_chain_tree_ring_4cc`:
  Fig. 2(b) and Eq. (7) chain, tree, and ring 4-cc clusters on 6 entities.
- `concrete_4ccd_jointly_inhabited`:
  joint non-vacuity witness showing two concrete disjoint 4-cc clusters in `Fin 6` with distinct
  chromatic codes.
- `non_disjoint_4cc_equal_code_example`:
  sharpness witness from Section 3.2 (line 396) and Section 4 (line 472) showing two distinct
  non-disjoint 4-cc clusters (`canonicalCluster60 45` and `canonicalCluster60 48`) with identical
  chromatic code `(2, 2, 10, 10, 16, 20)`.
- `disconnected_4_cluster_equal_code_example`:
  sharpness witness from Section 4 (line 472) showing two disjoint disconnected 4-clusters with
  identical chromatic code `(2, 2, 10, 10, 18, 18)`.

## Source correspondence

- `arXiv:2610.37395v1` (`SCM4CellCode.tex`):
  - Fig. 1(f) three-entity encoding `(RRB) ↦ (2, 1, 0)` (Section 2.1, line 64):
    `fig1_chamberCode_rrb`.
  - Fig. 2(a) 2-cluster `z(4,1,6,1)` and 4-cluster `z(3,11,2,8)` (Section 2.2, line 118):
    `fig2a_two_cluster_code`, `fig2a_four_cluster_code`.
  - Fig. 2(b) chain, tree, and ring 4-cc clusters (Section 2.2, line 118, and Eq. (7), line 267):
    `fig2b_chain_tree_ring_4cc`.
  - Necessity of disjointness and connectivity (Section 3.2 line 396 & Section 4 line 472):
    `non_disjoint_4cc_equal_code_example`, `disconnected_4_cluster_equal_code_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37395

section WorkedExamples

private lemma walk_exists_edge_out_of_set {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {S : Set V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y w hadj q ih =>
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, hu, y, hy, hadj⟩

/-- **Fig. 1(f)** (Section 2.1, line 64): for three entities `R = (-1, 0)`, `G = (0, 2)`,
`B = (2, 0)` in `EuclideanSpace ℝ (Fin 2)`, the point `x = (-1/2, 1/2)` lies in general position
inside the `(RRB)` chamber and receives chromatic code `(2, 1, 0)`. -/
theorem fig1_chamberCode_rrb :
    ∃ (entities : Fin 3 ↪ EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
      (hx : InGeneralPosition entities x),
      chamberCode entities x hx 0 = 2 ∧
      chamberCode entities x hx 1 = 1 ∧
      chamberCode entities x hx 2 = 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  let p2 : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, 1 / 2]
  let entities : Fin 3 ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨![p0, p1, p2], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | (have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
           dsimp [p0, p1, p2] at h
           norm_num at h)⟩
  have he0 : entities 0 = !₂[-1, 0] := rfl
  have he1 : entities 1 = !₂[0, 2] := rfl
  have he2 : entities 2 = !₂[2, 0] := rfl
  have hd0 : dist x (entities 0) = (Real.sqrt 2)⁻¹ := by
    rw [he0, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq]
    dsimp [x]
    norm_num [Real.sqrt_inv]
  have hd1 : dist x (entities 1) = Real.sqrt 5 / Real.sqrt 2 := by
    rw [he1, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq]
    dsimp [x]
    norm_num [Real.sqrt_div]
  have hd2 : dist x (entities 2) = Real.sqrt 13 / Real.sqrt 2 := by
    rw [he2, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq]
    dsimp [x]
    norm_num [Real.sqrt_div]
  have h01 : dist x (entities 0) < dist x (entities 1) := by
    rw [hd0, hd1, ← Real.sqrt_inv, ← Real.sqrt_div (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h12 : dist x (entities 1) < dist x (entities 2) := by
    rw [hd1, hd2, ← Real.sqrt_div (by norm_num), ← Real.sqrt_div (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h02 : dist x (entities 0) < dist x (entities 2) := lt_trans h01 h12
  have hx : InGeneralPosition entities x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact ne_of_lt h01 | exact ne_of_lt h02 |
        exact ne_of_lt h12 | exact ne_of_gt h01 | exact ne_of_gt h02 | exact ne_of_gt h12
  have hs0 : (Finset.univ.filter fun j : Fin 3 ↦
      j ≠ 0 ∧ dist x (entities 0) < dist x (entities j)) = {1, 2} := by
    ext j; fin_cases j <;> simp [h01, h02]
  have hs1 : (Finset.univ.filter fun j : Fin 3 ↦
      j ≠ 1 ∧ dist x (entities 1) < dist x (entities j)) = {2} := by
    ext j; fin_cases j <;> simp [not_lt_of_gt h01, h12]
  have hs2 : (Finset.univ.filter fun j : Fin 3 ↦
      j ≠ 2 ∧ dist x (entities 2) < dist x (entities j)) = ∅ := by
    ext j; fin_cases j <;> simp [not_lt_of_gt h02, not_lt_of_gt h12]
  refine ⟨entities, x, hx, ?_, ?_, ?_⟩
  · apply Fin.ext; rw [chamberCode_apply, halfSpaceVote_def, hs0]; decide
  · apply Fin.ext; rw [chamberCode_apply, halfSpaceVote_def, hs1]; decide
  · apply Fin.ext; rw [chamberCode_apply, halfSpaceVote_def, hs2]; decide

private lemma clusterCode_four_eq {n : ℕ} (a b c d : Equiv.Perm (Fin n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (i : Fin n) :
    clusterCode ({a, b, c, d} : Finset (Equiv.Perm (Fin n))) i =
      (a i : ℕ) + (b i : ℕ) + (c i : ℕ) + (d i : ℕ) := by
  rw [clusterCode_def, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]
  omega

/-- **Fig. 2(a)** (Section 2.2, line 118, two-cell example): in the 4-entity SCM, merging
`c₁(2,0,3,1)` and `c₂(2,1,3,0)` produces a 2-cc cluster with chromatic code `(4, 1, 6, 1)`. -/
theorem fig2a_two_cluster_code :
    let c₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1
    let c₂ : Equiv.Perm (Fin 4) := valueTransition c₁ 0 1
    let z : Finset (Equiv.Perm (Fin 4)) := {c₁, c₂}
    IsMCCCluster 2 z ∧
      clusterCode z 0 = 4 ∧ clusterCode z 1 = 1 ∧ clusterCode z 2 = 6 ∧ clusterCode z 3 = 1 := by
  intro c₁ c₂ z
  have hadj : scmAdj c₁ c₂ := ⟨0, by omega, rfl⟩
  have hne : c₁ ≠ c₂ := by decide
  have hsum : ∀ i : Fin 4, clusterCode z i = (c₁ i : ℕ) + (c₂ i : ℕ) := fun i ↦ by
    rw [clusterCode_def, Finset.sum_pair hne]
  refine ⟨⟨Finset.card_pair hne, ?_⟩,
    by rw [hsum]; decide, by rw [hsum]; decide, by rw [hsum]; decide, by rw [hsum]; decide⟩
  let G := (scmGraph 4).induce (z : Set (Equiv.Perm (Fin 4)))
  have hadj_sub : G.Adj ⟨c₁, by simp [z]⟩ ⟨c₂, by simp [z]⟩ := hadj
  refine ⟨fun u v ↦ ?_⟩
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  simp only [z, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨hadj_sub.toWalk⟩
  · exact ⟨hadj_sub.symm.toWalk⟩
  · exact ⟨SimpleGraph.Walk.nil⟩

/-- **Fig. 2(a)** (Section 2.2, line 118, four-cell example): in the 4-entity SCM, merging
`c₁(2,3,0,1)`, `c₂(1,3,0,2)`, `c₃(0,3,1,2)`, and `c₄(0,2,1,3)` produces a 4-cc cluster with
chromatic code `(3, 11, 2, 8)`. -/
theorem fig2a_four_cluster_code :
    let c₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let c₂ : Equiv.Perm (Fin 4) := valueTransition c₁ 1 2
    let c₃ : Equiv.Perm (Fin 4) := valueTransition c₂ 0 1
    let c₄ : Equiv.Perm (Fin 4) := valueTransition c₃ 2 3
    let z : Finset (Equiv.Perm (Fin 4)) := {c₁, c₂, c₃, c₄}
    IsMCCCluster 4 z ∧
      clusterCode z 0 = 3 ∧ clusterCode z 1 = 11 ∧ clusterCode z 2 = 2 ∧ clusterCode z 3 = 8 := by
  intro c₁ c₂ c₃ c₄ z
  have h01 : scmAdj c₁ c₂ := ⟨1, by omega, rfl⟩
  have h12 : scmAdj c₂ c₃ := ⟨0, by omega, rfl⟩
  have h23 : scmAdj c₃ c₄ := ⟨2, by omega, rfl⟩
  have hsum : ∀ i : Fin 4, clusterCode z i = (c₁ i : ℕ) + (c₂ i : ℕ) + (c₃ i : ℕ) + (c₄ i : ℕ) :=
    fun i ↦ clusterCode_four_eq c₁ c₂ c₃ c₄
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i
  refine ⟨isMCCCluster_of_chain4 (by decide) h01 h12 h23,
    by rw [hsum]; decide, by rw [hsum]; decide, by rw [hsum]; decide, by rw [hsum]; decide⟩

/-- **Fig. 2(b) and Eq. (7)** (lines 118, 267, 309--316):
1. Chain-type 4-cc cluster `{214035, 124035, 125034, 025134}` in `Fin 6` with chromatic code
   `(4, 7, 18, 1, 12, 18)`.
2. Chain-type 4-cc cluster `canonicalCluster60 0 = {012345, 102345, 201345, 210345}` with t-code
   `(5, 2, 5, 12, 16, 20)`.
3. Tree-type 4-cc cluster `canonicalCluster60 32` (`(G11, G11)`) and ring-type 4-cc cluster
   `canonicalCluster60 4` (`(G21, G3)` ring) are both valid 4-cc clusters on `Fin 6`. -/
theorem fig2b_chain_tree_ring_4cc :
    (let c₁ : Equiv.Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 4 3
     let c₂ : Equiv.Perm (Fin 6) := valueTransition c₁ 1 2
     let c₃ : Equiv.Perm (Fin 6) := valueTransition c₂ 4 5
     let c₄ : Equiv.Perm (Fin 6) := valueTransition c₃ 0 1
     let zChain : Finset (Equiv.Perm (Fin 6)) := {c₁, c₂, c₃, c₄}
     IsMCCCluster 4 zChain ∧
       clusterCode zChain 0 = 4 ∧ clusterCode zChain 1 = 7 ∧ clusterCode zChain 2 = 18 ∧
       clusterCode zChain 3 = 1 ∧ clusterCode zChain 4 = 12 ∧ clusterCode zChain 5 = 18) ∧
    (IsMCCCluster 4 (canonicalCluster60 0) ∧
      clusterCode (canonicalCluster60 0) 0 = 5 ∧
      clusterCode (canonicalCluster60 0) 1 = 2 ∧
      clusterCode (canonicalCluster60 0) 2 = 5 ∧
      clusterCode (canonicalCluster60 0) 3 = 12 ∧
      clusterCode (canonicalCluster60 0) 4 = 16 ∧
      clusterCode (canonicalCluster60 0) 5 = 20) ∧
    IsMCCCluster 4 (canonicalCluster60 32) ∧
    IsMCCCluster 4 (canonicalCluster60 4) := by
  refine ⟨?_, ?_, canonicalCluster60_isMCCCluster 32, canonicalCluster60_isMCCCluster 4⟩
  · intro c₁ c₂ c₃ c₄ zChain
    have h01 : scmAdj c₁ c₂ := ⟨1, by omega, rfl⟩
    have h12 : scmAdj c₂ c₃ := ⟨4, by omega, rfl⟩
    have h23 : scmAdj c₃ c₄ := ⟨0, by omega, rfl⟩
    have hsum : ∀ i : Fin 6,
        clusterCode zChain i = (c₁ i : ℕ) + (c₂ i : ℕ) + (c₃ i : ℕ) + (c₄ i : ℕ) :=
      fun i ↦ clusterCode_four_eq c₁ c₂ c₃ c₄
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i
    refine ⟨isMCCCluster_of_chain4 (by decide) h01 h12 h23,
      by rw [hsum]; decide, by rw [hsum]; decide, by rw [hsum]; decide,
      by rw [hsum]; decide, by rw [hsum]; decide, by rw [hsum]; decide⟩
  · have h0_eq : canonicalCluster60 0 =
        {1, Equiv.swap 0 1, Equiv.swap 1 2 * Equiv.swap 0 1,
         Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1} := by
      rw [canonicalCluster60_def]; rfl
    have hsum : ∀ i : Fin 6, clusterCode (canonicalCluster60 0) i =
        ((1 : Equiv.Perm (Fin 6)) i : ℕ) + (Equiv.swap (0 : Fin 6) 1 i : ℕ) +
          ((Equiv.swap (1 : Fin 6) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 6)) i : ℕ) +
          ((Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 :
            Equiv.Perm (Fin 6)) i : ℕ) := fun i ↦ by
      rw [h0_eq]
      exact clusterCode_four_eq (1 : Equiv.Perm (Fin 6)) (Equiv.swap 0 1)
        (Equiv.swap 1 2 * Equiv.swap 0 1) (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i
    refine ⟨canonicalCluster60_isMCCCluster 0,
      by rw [hsum]; decide, by rw [hsum]; decide, by rw [hsum]; decide,
      by rw [hsum]; decide, by rw [hsum]; decide, by rw [hsum]; decide⟩

/-- **Joint non-vacuity witness**: there exist two concrete, non-degenerate, disjoint 4-cc
clusters `z₁` and `z₂` in `Fin 6` satisfying `IsMCCDClusters 4 z₁ z₂` (and hence having
distinct chromatic codes by `code_uniqueness_4ccd`). -/
theorem concrete_4ccd_jointly_inhabited :
    ∃ z₁ z₂ : Finset (Equiv.Perm (Fin 6)),
      IsMCCDClusters 4 z₁ z₂ ∧ clusterCode z₁ ≠ clusterCode z₂ := by
  let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
  let z₁ : Finset (Equiv.Perm (Fin 6)) := canonicalCluster60 0
  let z₂ : Finset (Equiv.Perm (Fin 6)) := z₁.map (Equiv.mulRight τ).toEmbedding
  have hz₁ : IsMCCCluster 4 z₁ := canonicalCluster60_isMCCCluster 0
  have hz₂ : IsMCCCluster 4 z₂ := isMCCCluster_map_mulRight hz₁ τ
  have h0_eq : z₁ =
      {1, Equiv.swap 0 1, Equiv.swap 1 2 * Equiv.swap 0 1,
       Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1} := by
    dsimp [z₁]; rw [canonicalCluster60_def]; rfl
  have hdisj : Disjoint z₁ z₂ := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases Finset.mem_map.mp hc₂ with ⟨d, hd₁, heq⟩
    have hc3 : (c 3 : ℕ) = 3 := by
      rw [h0_eq] at hc₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁
      rcases hc₁ with rfl | rfl | rfl | rfl <;> decide
    have hd0 : (d 0 : ℕ) ≤ 2 := by
      rw [h0_eq] at hd₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁
      rcases hd₁ with rfl | rfl | rfl | rfl <;> decide
    have hτ3 : τ 3 = 0 := by decide
    have hval : (c 3 : ℕ) = (d 0 : ℕ) := by
      rw [← heq]
      simp [Equiv.Perm.coe_mul, hτ3]
    omega
  have hmccd : IsMCCDClusters 4 z₁ z₂ := ⟨hz₁, hz₂, hdisj⟩
  exact ⟨z₁, z₂, hmccd, code_uniqueness_4ccd hmccd⟩

/-- **Sharpness (necessity of disjointness, Section 3.2 line 396 & Section 4 line 472)**: two
distinct 4-cc clusters generated from the same seed cell (`canonicalCluster60 51` and
`canonicalCluster60 57`) share cells (`1` and `Equiv.swap 0 1`) and have identical chromatic
code `(2, 2, 10, 10, 18, 18)`. -/
theorem non_disjoint_4cc_equal_code_example :
    ∃ z₁ z₂ : Finset (Equiv.Perm (Fin 6)),
      IsMCCCluster 4 z₁ ∧ IsMCCCluster 4 z₂ ∧
      z₁ ≠ z₂ ∧ ¬ Disjoint z₁ z₂ ∧ clusterCode z₁ = clusterCode z₂ := by
  have h51 : canonicalCluster60 51 =
      {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 4 5 * Equiv.swap 0 1} := by
    rw [canonicalCluster60_def]
    split_ifs <;> first | omega | rfl
  have h57 : canonicalCluster60 57 =
      {1, Equiv.swap 0 1, Equiv.swap 4 5, Equiv.swap 2 3 * Equiv.swap 0 1} := by
    rw [canonicalCluster60_def]
    split_ifs <;> first | omega | rfl
  have hne : canonicalCluster60 51 ≠ canonicalCluster60 57 := by
    intro heq
    have hmem : Equiv.swap (2 : Fin 6) 3 ∈ canonicalCluster60 51 := by
      rw [h51]; simp
    rw [heq, h57] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> exact absurd h (by decide)
  have hnot_disj : ¬ Disjoint (canonicalCluster60 51) (canonicalCluster60 57) := by
    rw [Finset.not_disjoint_iff]
    exact ⟨1, by rw [h51]; simp, by rw [h57]; simp⟩
  refine ⟨canonicalCluster60 51, canonicalCluster60 57,
    canonicalCluster60_isMCCCluster 51, canonicalCluster60_isMCCCluster 57,
    hne, hnot_disj, ?_⟩
  have hsum51 : ∀ k : Fin 6, clusterCode (canonicalCluster60 51) k =
      ((1 : Equiv.Perm (Fin 6)) k : ℕ) + (Equiv.swap (0 : Fin 6) 1 k : ℕ) +
        (Equiv.swap (2 : Fin 6) 3 k : ℕ) +
        ((Equiv.swap (4 : Fin 6) 5 * Equiv.swap 0 1 : Equiv.Perm (Fin 6)) k : ℕ) := fun k ↦ by
    rw [h51]
    exact clusterCode_four_eq (1 : Equiv.Perm (Fin 6)) (Equiv.swap 0 1) (Equiv.swap 2 3)
      (Equiv.swap 4 5 * Equiv.swap 0 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k
  have hsum57 : ∀ k : Fin 6, clusterCode (canonicalCluster60 57) k =
      ((1 : Equiv.Perm (Fin 6)) k : ℕ) + (Equiv.swap (0 : Fin 6) 1 k : ℕ) +
        (Equiv.swap (4 : Fin 6) 5 k : ℕ) +
        ((Equiv.swap (2 : Fin 6) 3 * Equiv.swap 0 1 : Equiv.Perm (Fin 6)) k : ℕ) := fun k ↦ by
    rw [h57]
    exact clusterCode_four_eq (1 : Equiv.Perm (Fin 6)) (Equiv.swap 0 1) (Equiv.swap 4 5)
      (Equiv.swap 2 3 * Equiv.swap 0 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k
  ext k
  rw [hsum51, hsum57]
  fin_cases k <;> decide

/-- **Sharpness (necessity of connectivity, Section 4, line 472)**: two disjoint 4-element
clusters whose induced subgraphs in `scmGraph 6` are disconnected can have identical cluster
chromatic codes. -/
theorem disconnected_4_cluster_equal_code_example :
    ∃ z₁ z₂ : Finset (Equiv.Perm (Fin 6)),
      z₁.card = 4 ∧ z₂.card = 4 ∧
      ¬ IsMCCCluster 4 z₁ ∧ ¬ IsMCCCluster 4 z₂ ∧
      Disjoint z₁ z₂ ∧ clusterCode z₁ = clusterCode z₂ := by
  let s01 : Equiv.Perm (Fin 6) := Equiv.swap 0 1
  let s23 : Equiv.Perm (Fin 6) := Equiv.swap 2 3
  let s45 : Equiv.Perm (Fin 6) := Equiv.swap 4 5
  let z₁ : Finset (Equiv.Perm (Fin 6)) := {1, s01 * s23, s45, s01 * s23 * s45}
  let z₂ : Finset (Equiv.Perm (Fin 6)) := {s01, s23, s01 * s45, s23 * s45}
  have hnot1 : ¬ IsMCCCluster 4 z₁ := by
    intro hcc
    rcases hcc.2.preconnected ⟨1, by simp [z₁]⟩ ⟨s01 * s23, by simp [z₁]⟩ with ⟨p⟩
    let S : Set (z₁ : Set (Equiv.Perm (Fin 6))) := {u | u.1 = 1 ∨ u.1 = s45}
    rcases walk_exists_edge_out_of_set p (S := S) (Or.inl rfl)
      (fun h ↦ by
        rcases h with h | h <;> exact absurd h (by decide)) with
      ⟨u, hu, v, hv, hadj⟩
    have hadj' : scmAdj u.1 v.1 := hadj
    have hdist : chromaticDist u.1 v.1 = 2 := (scmAdj_iff_chromaticDist_eq_two u.1 v.1).mp hadj'
    have hu_mem : u.1 = 1 ∨ u.1 = s45 := hu
    have hv_mem : v.1 = s01 * s23 ∨ v.1 = s01 * s23 * s45 := by
      have hv_z : v.1 ∈ z₁ := v.2
      have hv1 : v.1 ≠ 1 := fun h ↦ hv (Or.inl h)
      have hv2 : v.1 ≠ s45 := fun h ↦ hv (Or.inr h)
      simp only [z₁, Finset.mem_insert, Finset.mem_singleton, hv1, hv2, false_or] at hv_z
      exact hv_z
    rcases hu_mem with hu_eq | hu_eq <;> rcases hv_mem with hv_eq | hv_eq <;>
      (rw [hu_eq, hv_eq] at hdist; exact absurd hdist (by decide))
  have hnot2 : ¬ IsMCCCluster 4 z₂ := by
    intro hcc
    rcases hcc.2.preconnected ⟨s01, by simp [z₂]⟩ ⟨s23, by simp [z₂]⟩ with ⟨p⟩
    let S : Set (z₂ : Set (Equiv.Perm (Fin 6))) := {u | u.1 = s01 ∨ u.1 = s01 * s45}
    rcases walk_exists_edge_out_of_set p (S := S) (Or.inl rfl)
      (fun h ↦ by
        rcases h with h | h <;> exact absurd h (by decide)) with
      ⟨u, hu, v, hv, hadj⟩
    have hadj' : scmAdj u.1 v.1 := hadj
    have hdist : chromaticDist u.1 v.1 = 2 := (scmAdj_iff_chromaticDist_eq_two u.1 v.1).mp hadj'
    have hu_mem : u.1 = s01 ∨ u.1 = s01 * s45 := hu
    have hv_mem : v.1 = s23 ∨ v.1 = s23 * s45 := by
      have hv_z : v.1 ∈ z₂ := v.2
      have hv1 : v.1 ≠ s01 := fun h ↦ hv (Or.inl h)
      have hv2 : v.1 ≠ s01 * s45 := fun h ↦ hv (Or.inr h)
      simp only [z₂, Finset.mem_insert, Finset.mem_singleton, hv1, hv2, false_or] at hv_z
      exact hv_z
    rcases hu_mem with hu_eq | hu_eq <;> rcases hv_mem with hv_eq | hv_eq <;>
      (rw [hu_eq, hv_eq] at hdist; exact absurd hdist (by decide))
  have hcard1 : z₁.card = 4 := by
    dsimp [z₁]
    rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; decide),
      Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, left_eq_mul, not_or]; decide),
      Finset.card_pair (by decide)]
  have hcard2 : z₂.card = 4 := by
    dsimp [z₂]
    rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, left_eq_mul, Finset.mem_singleton, not_or]; decide),
      Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, left_eq_mul, not_or]; decide),
      Finset.card_pair (by decide)]
  have hdisj : Disjoint z₁ z₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [z₁, z₂, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl | rfl <;>
      rcases hx2 with h | h | h | h <;> exact absurd h (by decide)
  have hsum1 : ∀ k : Fin 6, clusterCode z₁ k =
      ((1 : Equiv.Perm (Fin 6)) k : ℕ) + ((s01 * s23) k : ℕ) +
        (s45 k : ℕ) + ((s01 * s23 * s45) k : ℕ) := fun k ↦
    clusterCode_four_eq _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k
  have hsum2 : ∀ k : Fin 6, clusterCode z₂ k =
      (s01 k : ℕ) + (s23 k : ℕ) + ((s01 * s45) k : ℕ) + ((s23 * s45) k : ℕ) := fun k ↦
    clusterCode_four_eq _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k
  refine ⟨z₁, z₂, hcard1, hcard2, hnot1, hnot2, hdisj, ?_⟩
  ext k
  rw [hsum1, hsum2]
  fin_cases k <;> decide

end WorkedExamples

end Papers.arxiv_2610_37395
