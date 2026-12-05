module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Haotian Zeng, Qingying
   Zhang, "The eigenvector centrality of hypergraphs", arXiv:2604.19466 (v1),
   https://arxiv.org/abs/2604.19466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_2604_19466.AdjacencySpectrum

/-!
# Eigenvector Centrality `hec` and Spectral Reductions for Hypergraphs

Formalizes Theorem 3.6, Definition 3.7 (`hec`), Remark 3.8, and the uniform/graph
centrality reductions of Section 3 (*Eigenvector centrality of hypergraphs*) of Changjiang Bu,
Haotian Zeng, and Qingying Zhang, *The eigenvector centrality of hypergraphs*
(`arXiv:2604.19466v1`):

1. **Existence and scaling uniqueness** (Theorem 3.6): for a connected hypergraph `H`
   with `E(H).Nonempty` and hyperedges of size `≥ 2`, `ρ(𝒜_H) > 0` and Equation (3.3)
   admits a unique strictly positive solution up to positive scalar multiples for
   `λ = (adjacencyTensor H).spectralRadius`.
2. **Hypergraph eigenvector centrality `hec` and ranking equivalence** (Definition 3.7 and Remark
   3.8): `hec H` is the unique positive `ℓ_{s(H)+1}`-unit eigenvector of `adjacencyTensor H`, and
   `hecScoreVec H = (hec H)^{[s(H)]}` induces the identical weak and strict vertex rankings while
   solving the geometric-mean centrality Equation (3.1).
3. **Uniform and graph centrality reductions** (Abstract, Section 1, Section 3 lines 229–233,
   Remark 3.4, and Section 5): when `H` is `r`-uniform, `hec H` coincides with Benson's uniform
   hypergraph eigenvector centrality (`perronEigenvector hr (H.adjTensor r)`); when `H` is the
   `2`-uniform hypergraph of a connected simple graph `G`, `hec H` coincides with Bonacich's
   `ℓ_2`-normalized graph eigenvector centrality solving `x_i = (1 / ρ(A_G)) ∑_{j ∈ N_G(i)} x_j`.

## Main declarations

* `Papers.arxiv_2604_19466.spectralRadius_adjacencyTensor_pos`,
  `Papers.arxiv_2604_19466.exists_pos_liftedCentrality_and_unique_up_to_smul`:
  Theorem 3.6.
* `Papers.arxiv_2604_19466.hec`, `Papers.arxiv_2604_19466.existsUnique_hec`,
  `Papers.arxiv_2604_19466.satisfiesLiftedCentralityEq_hec`:
  Definition 3.7.
* `Papers.arxiv_2604_19466.hecScoreVec`, `Papers.arxiv_2604_19466.hecScoreVec_le_iff`,
  `Papers.arxiv_2604_19466.hecScoreVec_lt_iff`,
  `Papers.arxiv_2604_19466.satisfiesGeomMeanCentralityEq_powVec_iff`,
  `Papers.arxiv_2604_19466.satisfiesGeomMeanCentralityEq_hecScoreVec`:
  Remark 3.8.
* `Papers.arxiv_2604_19466.hec_eq_perronEigenvector_adjTensor`,
  `Papers.arxiv_2604_19466.hec_graph_neighbor_sum`:
  Benson uniform hypergraph reduction and Bonacich graph reduction.

## Source correspondence

* `1126.tex`, Section 3 (lines 228–368):
  Graph centrality opening (lines 229–233) -> `hec_graph_neighbor_sum`;
  Theorem 3.6 (lines 324–355) -> `spectralRadius_adjacencyTensor_pos`,
  `exists_pos_liftedCentrality_and_unique_up_to_smul`;
  Definition 3.7 (lines 357–361) -> `hec`, `existsUnique_hec`, `satisfiesLiftedCentralityEq_hec`;
  Remark 3.8 (lines 363–367) -> `hecScoreVec`, `hecScoreVec_le_iff`, `hecScoreVec_lt_iff`,
  `satisfiesGeomMeanCentralityEq_powVec_iff`, `satisfiesGeomMeanCentralityEq_hecScoreVec`;
  Uniform reduction (lines 114–117, 155–156, 300–309, 686–687) ->
  `hec_eq_perronEigenvector_adjTensor`.
-/

public section

namespace Papers.arxiv_2604_19466

open Finset Hypergraph Hypermatrix Matrix Relation

/-! ### Theorem 3.6: Existence and scaling uniqueness of positive solution -/

section ExistenceUniqueness

variable {V : Type*} [Fintype V]

/-- For a connected hypergraph with at least one hyperedge (all of size `≥ 2`), the spectral radius
`ρ(𝒜_H)` is strictly positive. -/
theorem spectralRadius_adjacencyTensor_pos {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hE : E(H).Nonempty) (hConn : H.IsConnected) :
    0 < (adjacencyTensor H).spectralRadius := by
  have hnt : Nontrivial V := (edgeSet_nonempty_iff_nontrivial hV h2 hConn).mp hE
  have _ : Nonempty V := hnt.to_nonempty
  have hIrr : (adjacencyTensor H).IsWeaklyIrreducible :=
    (isWeaklyIrreducible_adjacencyTensor_iff hV h2).mpr hConn
  exact hIrr.spectralRadius_pos (two_le_lcmOrder_succ h2) (isNonneg_adjacencyTensor H)

/-- **Theorem 3.6**: let `H` be a connected hypergraph on `V(H) = Set.univ` with
nonempty edge set and hyperedges of size at least `2`. Then for
`λ = (adjacencyTensor H).spectralRadius`, Equation (3.3) has a strictly positive solution
`y ∈ posOrthant V`, and any positive vector `z ∈ posOrthant V` solves Equation (3.3) if and
only if `z` is a positive scalar multiple of `y`. -/
theorem exists_pos_liftedCentrality_and_unique_up_to_smul {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hE : E(H).Nonempty)
    (hConn : H.IsConnected) :
    ∃ y ∈ posOrthant V,
      SatisfiesLiftedCentralityEq H (adjacencyTensor H).spectralRadius y ∧
      ∀ z ∈ posOrthant V,
        (SatisfiesLiftedCentralityEq H (adjacencyTensor H).spectralRadius z ↔
          ∃ c : ℝ, 0 < c ∧ z = c • y) := by
  have hnt : Nontrivial V := (edgeSet_nonempty_iff_nontrivial hV h2 hConn).mp hE
  have _ : Nonempty V := hnt.to_nonempty
  have hρ : 0 < (adjacencyTensor H).spectralRadius :=
    spectralRadius_adjacencyTensor_pos hV h2 hE hConn
  have hIrr : (adjacencyTensor H).IsWeaklyIrreducible :=
    (isWeaklyIrreducible_adjacencyTensor_iff hV h2).mpr hConn
  obtain ⟨_, y, hy_pos, hy_eig, hy_uniq⟩ :=
    perron_frobenius_weaklyIrreducible (two_le_lcmOrder_succ h2)
      (isNonneg_adjacencyTensor H) hIrr
  have pos_ne_zero : ∀ w ∈ posOrthant V, w ≠ 0 := fun w hw h0 ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ((mem_posOrthant.mp hw) v₀).ne' (congrFun h0 v₀)
  refine ⟨y, hy_pos,
    (satisfiesLiftedCentralityEq_iff_isEigenvector h2 hρ.ne' (pos_ne_zero y hy_pos)).mpr hy_eig,
    fun z hz_pos ↦ ?_⟩
  rw [satisfiesLiftedCentralityEq_iff_isEigenvector h2 hρ.ne' (pos_ne_zero z hz_pos),
    hy_uniq z hz_pos]

end ExistenceUniqueness

/-! ### Definition 3.7, Remark 3.8, and Uniform / Graph Centrality Reductions -/

section HECAndReductions

variable {V : Type*} [Fintype V]

/-- **Hypergraph eigenvector centrality `hec`** (Definition 3.7): for a connected hypergraph `H`
with `s = lcmOrder H`, the unique strictly positive vector `y` satisfying
`𝒜_H y^s = ρ(𝒜_H) y^{[s]}` normalized by `‖y‖_{s+1} = 1` (`y ∈ unitSphereNonneg (s + 1) V`). -/
noncomputable def hec [Nonempty V] (H : Hypergraph V) : V → ℝ :=
  if hs : 2 ≤ lcmOrder H + 1 then
    perronEigenvector hs (adjacencyTensor H)
  else
    uniformVec (lcmOrder H + 1) V

lemma hec_def [Nonempty V] (H : Hypergraph V) :
    hec H =
      if hs : 2 ≤ lcmOrder H + 1 then
        perronEigenvector hs (adjacencyTensor H)
      else
        uniformVec (lcmOrder H + 1) V := by
  rfl

theorem hec_eq_perronEigenvector [Nonempty V] {H : Hypergraph V}
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) :
    hec H = perronEigenvector (two_le_lcmOrder_succ h2) (adjacencyTensor H) := by
  have hs : 2 ≤ lcmOrder H + 1 := two_le_lcmOrder_succ h2
  simp [hec_def, hs]

/-- `hec H` always has strictly positive coordinates (`hec H ∈ posOrthant V`). -/
theorem hec_mem_posOrthant [Nonempty V] (H : Hypergraph V) : hec H ∈ posOrthant V := by
  rw [hec_def]
  split_ifs with hs
  · exact perronEigenvector_mem_posOrthant hs (adjacencyTensor H)
  · exact uniformVec_mem_posOrthant

/-- `hec H` always lies on the nonnegative `ℓ_{s(H)+1}` unit sphere `∑ i, (hec H i)^{s+1} = 1`. -/
theorem hec_mem_unitSphereNonneg [Nonempty V] (H : Hypergraph V) :
    hec H ∈ unitSphereNonneg (lcmOrder H + 1) V := by
  rw [hec_def]
  split_ifs with hs
  · exact perronEigenvector_mem_unitSphereNonneg hs (adjacencyTensor H)
  · exact uniformVec_mem_unitSphereNonneg (Nat.succ_pos _)

/-- For a connected hypergraph `H`, `hec H` is an eigenvector of `adjacencyTensor H` corresponding
to `(adjacencyTensor H).spectralRadius`. -/
theorem isEigenvector_hec [Nonempty V] {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) :
    (adjacencyTensor H).IsEigenvector (adjacencyTensor H).spectralRadius (hec H) := by
  rw [hec_eq_perronEigenvector h2]
  exact isEigenvector_perronEigenvector (two_le_lcmOrder_succ h2) (isNonneg_adjacencyTensor H)
    ((isWeaklyIrreducible_adjacencyTensor_iff hV h2).mpr hConn)

/-- **Definition 3.7 (Uniqueness of `hec`)**: for a connected hypergraph `H`, `hec H` is the unique
strictly positive `ℓ_{s(H)+1}`-unit-norm eigenvector of `adjacencyTensor H`. -/
theorem existsUnique_hec [Nonempty V] {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) :
    ∃! y : V → ℝ,
      y ∈ unitSphereNonneg (lcmOrder H + 1) V ∧ y ∈ posOrthant V ∧
        (adjacencyTensor H).IsEigenvector (adjacencyTensor H).spectralRadius y := by
  refine ⟨hec H, ⟨hec_mem_unitSphereNonneg H, hec_mem_posOrthant H,
    isEigenvector_hec hV h2 hConn⟩, fun y ⟨hy_sph, _, hy_eig⟩ ↦ ?_⟩
  rw [hec_eq_perronEigenvector h2]
  exact eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg
    (two_le_lcmOrder_succ h2) (isNonneg_adjacencyTensor H)
    ((isWeaklyIrreducible_adjacencyTensor_iff hV h2).mpr hConn) hy_sph hy_eig

/-- `hec H` solves Equation (3.3) for `λ = (adjacencyTensor H).spectralRadius`. -/
theorem satisfiesLiftedCentralityEq_hec [Nonempty V] {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hE : E(H).Nonempty) (hConn : H.IsConnected) :
    SatisfiesLiftedCentralityEq H (adjacencyTensor H).spectralRadius (hec H) := by
  have hρ : 0 < (adjacencyTensor H).spectralRadius :=
    spectralRadius_adjacencyTensor_pos hV h2 hE hConn
  have hne : hec H ≠ 0 := ne_zero_of_mem_unitSphereNonneg (Nat.succ_pos _)
    (hec_mem_unitSphereNonneg H)
  exact (satisfiesLiftedCentralityEq_iff_isEigenvector h2 hρ.ne' hne).mpr
    (isEigenvector_hec hV h2 hConn)

/-- The geometric-mean centrality score vector `x = y^{[s(H)]}` of Remark 3.8. -/
noncomputable def hecScoreVec [Nonempty V] (H : Hypergraph V) : V → ℝ :=
  powVec (lcmOrder H) (hec H)

lemma hecScoreVec_def [Nonempty V] (H : Hypergraph V) :
    hecScoreVec H = powVec (lcmOrder H) (hec H) := by
  rfl

@[simp]
theorem hecScoreVec_apply [Nonempty V] (H : Hypergraph V) (i : V) :
    hecScoreVec H i = hec H i ^ lcmOrder H := by
  rfl

theorem hecScoreVec_mem_posOrthant [Nonempty V] (H : Hypergraph V) :
    hecScoreVec H ∈ posOrthant V :=
  mem_posOrthant.mpr fun i ↦ pow_pos ((mem_posOrthant.mp (hec_mem_posOrthant H)) i) _

/-- **Remark 3.8 (Identical weak vertex ranking)**: `hecScoreVec H = (hec H)^{[s(H)]}` induces the
exact same weak vertex ordering as `hec H`. -/
theorem hecScoreVec_le_iff [Nonempty V] {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard)
    (i j : V) :
    hecScoreVec H i ≤ hecScoreVec H j ↔ hec H i ≤ hec H j := by
  have hs : lcmOrder H ≠ 0 := by have := one_le_lcmOrder h2; omega
  have hi : 0 ≤ hec H i := ((mem_posOrthant.mp (hec_mem_posOrthant H)) i).le
  have hj : 0 ≤ hec H j := ((mem_posOrthant.mp (hec_mem_posOrthant H)) j).le
  exact pow_le_pow_iff_left₀ hi hj hs

/-- **Remark 3.8 (Identical strict vertex ranking)**: `hecScoreVec H = (hec H)^{[s(H)]}` induces
the exact same strict vertex ordering as `hec H`. -/
theorem hecScoreVec_lt_iff [Nonempty V] {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard)
    (i j : V) :
    hecScoreVec H i < hecScoreVec H j ↔ hec H i < hec H j := by
  have hs : lcmOrder H ≠ 0 := by have := one_le_lcmOrder h2; omega
  have hi : 0 ≤ hec H i := ((mem_posOrthant.mp (hec_mem_posOrthant H)) i).le
  have hj : 0 ≤ hec H j := ((mem_posOrthant.mp (hec_mem_posOrthant H)) j).le
  exact pow_lt_pow_iff_left₀ hi hj hs

/-- **Remark 3.8 (Equivalence between Equations (3.1) and (3.3))**: for any positive
vector `y ∈ posOrthant V`, `y` satisfies Equation (3.3) if and only if `x = y^{[s(H)]}`
satisfies Equation (3.1). -/
theorem satisfiesGeomMeanCentralityEq_powVec_iff (H : Hypergraph V) (lam : ℝ)
    {y : V → ℝ} (hy : y ∈ posOrthant V) :
    SatisfiesGeomMeanCentralityEq H lam (powVec (lcmOrder H) y) ↔
      SatisfiesLiftedCentralityEq H lam y := by
  rw [satisfiesGeomMeanCentralityEq_iff, satisfiesLiftedCentralityEq_iff]
  refine forall_congr' fun i ↦ ?_
  rw [powVec_apply]
  have hsum :
      (∑ k ∈ Finset.Icc 2 H.maxRank,
        ∑ e ∈ incEdgesOfCard H k i,
          (edgeComplementProd (powVec (lcmOrder H) y) e i) ^ (1 / ((k - 1 : ℕ) : ℝ))) =
      ∑ k ∈ Finset.Icc 2 H.maxRank,
        ∑ e ∈ incEdgesOfCard H k i,
          (edgeComplementProd y e i) ^ (lcmOrder H / (k - 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rcases mem_incEdgesOfCard.mp he with ⟨heE, -, rfl⟩
    have heFin : e ∈ H.edgeFinset := Hypergraph.mem_edgeFinset.mpr heE
    have hdvd : #e - 1 ∣ lcmOrder H := dvd_lcmOrder_of_mem_edgeFinset heFin
    have hk2 : 2 ≤ #e := (Finset.mem_Icc.mp hk).1
    have hprod_pos : 0 < edgeComplementProd y e i :=
      edgeComplementProd_pos (fun j ↦ (mem_posOrthant.mp hy) j) e i
    rw [edgeComplementProd_pow, ← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le]
    have hexp : ((lcmOrder H : ℝ) * (1 / ((#e - 1 : ℕ) : ℝ))) =
        ((lcmOrder H / (#e - 1) : ℕ) : ℝ) := by
      have hmul : (#e - 1) * (lcmOrder H / (#e - 1)) = lcmOrder H := Nat.mul_div_cancel' hdvd
      have hne : ((#e - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (lcmOrder H : ℝ) * (1 / ((#e - 1 : ℕ) : ℝ))
          = (((( #e - 1) * (lcmOrder H / (#e - 1)) : ℕ) : ℝ)) / ((#e - 1 : ℕ) : ℝ) := by
              rw [hmul, mul_one_div]
        _ = ((lcmOrder H / (#e - 1) : ℕ) : ℝ) := by
              push_cast
              exact mul_div_cancel_left₀ _ hne
    rw [hexp, Real.rpow_natCast]
  rw [hsum]

/-- **Remark 3.8**: `hecScoreVec H = (hec H)^{[s(H)]}` solves Equation (3.1) for
`λ = (adjacencyTensor H).spectralRadius`. -/
theorem satisfiesGeomMeanCentralityEq_hecScoreVec [Nonempty V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hE : E(H).Nonempty)
    (hConn : H.IsConnected) :
    SatisfiesGeomMeanCentralityEq H (adjacencyTensor H).spectralRadius (hecScoreVec H) :=
  (satisfiesGeomMeanCentralityEq_powVec_iff H (adjacencyTensor H).spectralRadius
    (hec_mem_posOrthant H)).mpr (satisfiesLiftedCentralityEq_hec hV h2 hE hConn)

/-- **Benson uniform hypergraph centrality reduction** (Abstract, Section 1, Remark 3.4, and
Section 5): for a connected `r`-uniform hypergraph `H` (`2 ≤ r`, `E(H).Nonempty`), `hec H` equals
the Perron eigenvector of `H.adjTensor r` and
`(adjacencyTensor H).spectralRadius = H.spectralRadius r`. -/
theorem hec_eq_perronEigenvector_adjTensor [Nonempty V] {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hV : V(H) = Set.univ) (hU : H.IsUniform r) (hE : E(H).Nonempty) (hConn : H.IsConnected) :
    hec H = perronEigenvector hr (H.adjTensor r) ∧
      (adjacencyTensor H).spectralRadius = H.spectralRadius r := by
  have h2 : ∀ f ∈ E(H), 2 ≤ f.ncard := fun f hf ↦ by rw [hU.ncard_eq hf]; exact hr
  have hs : lcmOrder H = r - 1 := lcmOrder_of_isUniform hU hE
  have hord : lcmOrder H + 1 = r := by omega
  let u : V → ℝ := perronEigenvector hr (H.adjTensor r)
  have hu_pos : u ∈ posOrthant V := perronEigenvector_mem_posOrthant hr (H.adjTensor r)
  have hu_sph : u ∈ unitSphereNonneg (lcmOrder H + 1) V := by
    rw [hord]
    exact perronEigenvector_mem_unitSphereNonneg hr (H.adjTensor r)
  have hIrr_unif : (H.adjTensor r).IsWeaklyIrreducible := by
    rw [isWeaklyIrreducible_iff_isStronglyConnected_digraph hr (H.isNonneg_adjTensor r)]
    have hdig : (H.adjTensor r).digraph = (adjacencyTensor H).digraph := by
      ext x y
      simp only [Hypermatrix.digraph_adj]
      refine ⟨?_, ?_⟩
      · rintro ⟨m, hm_ne, ⟨_, rfl⟩, j, hj1, rfl⟩
        refine ⟨m ∘ Fin.cast hord, ?_, ⟨Nat.succ_pos _, rfl⟩, Fin.cast hord.symm j,
          by simpa using hj1, by simp⟩
        rwa [adjacencyTensor_cast_eq_adjTensor hr hU hE m]
      · rintro ⟨m, hm_ne, ⟨_, rfl⟩, j, hj1, rfl⟩
        refine ⟨m ∘ Fin.cast hord.symm, ?_, ⟨by omega, rfl⟩, Fin.cast hord j,
          by simpa using hj1, by simp⟩
        have heq := adjacencyTensor_cast_eq_adjTensor hr hU hE (m ∘ Fin.cast hord.symm)
        have hcomp : (m ∘ Fin.cast hord.symm) ∘ Fin.cast hord = m := by
          ext i; simp
        rw [hcomp] at heq
        rwa [← heq]
    rw [hdig]
    exact (isStronglyConnected_digraph_adjacencyTensor_iff hV h2).mpr hConn
  have hu_eig_unif : (H.adjTensor r).IsEigenvector (H.adjTensor r).spectralRadius u :=
    isEigenvector_perronEigenvector hr (H.isNonneg_adjTensor r) hIrr_unif
  have hcontract_eq : ∀ x : V → ℝ,
      contract (adjacencyTensor H) x = contract (H.adjTensor r) x := by
    intro x
    funext i
    rw [Hypergraph.contract_adjTensor_apply (by omega) hU x i,
      contract_adjacencyTensor_eq_sum_incEdgeFinset h2 x i]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hcard_e : #e = r :=
      hU.card_eq_of_mem_edgeFinset
        (Hypergraph.mem_edgeFinset.mpr (Hypergraph.mem_incEdgeFinset.mp he).1)
    classical
    rw [hs, hcard_e, Nat.div_self (by omega), pow_one, edgeComplementProd_def]
  have hu_eig_adj : (adjacencyTensor H).IsEigenvector (H.adjTensor r).spectralRadius u := by
    rw [Hypermatrix.isEigenvector_iff] at hu_eig_unif ⊢
    rcases hu_eig_unif with ⟨hu_ne, hu_c⟩
    refine ⟨hu_ne, ?_⟩
    rw [hcontract_eq, hu_c, hs, Nat.add_sub_cancel]
  have hρ_eq : (H.adjTensor r).spectralRadius = (adjacencyTensor H).spectralRadius :=
    eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (Nat.succ_pos _)
      (isNonneg_adjacencyTensor H) hu_pos hu_eig_adj
  have hu_eq_hec : u = hec H := by
    rw [hec_eq_perronEigenvector h2]
    exact eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg
      (two_le_lcmOrder_succ h2) (isNonneg_adjacencyTensor H)
      ((isWeaklyIrreducible_adjacencyTensor_iff hV h2).mpr hConn)
      hu_sph (hρ_eq ▸ hu_eig_adj)
  exact ⟨hu_eq_hec.symm, hρ_eq.symm.trans (Hypergraph.spectralRadius_def r H).symm⟩

/-- **Bonacich graph eigenvector centrality reduction** (Section 1, Section 3 lines 229–233, and
Section 5): for a connected simple graph `G` on a finite nontrivial vertex set `V`, viewing `G` as
the `2`-uniform hypergraph `H = G.toUniformHypergraph.toHypergraph`, we have `s(H) = 1`,
`(adjacencyTensor H).spectralRadius = G.adjSpectralRadius > 0`, `hec H` is an `ℓ_2`-unit positive
eigenvector of `G.adjMatrix ℝ`, and for every `i : V`,
`hec H i = (1 / G.adjSpectralRadius) * ∑ j ∈ G.neighborFinset i, hec H j`. -/
theorem hec_graph_neighbor_sum [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) :
    let H : Hypergraph V := G.toUniformHypergraph.toHypergraph
    lcmOrder H = 1 ∧
      (adjacencyTensor H).spectralRadius = G.adjSpectralRadius ∧
      0 < G.adjSpectralRadius ∧
      G.adjMatrix ℝ *ᵥ hec H = G.adjSpectralRadius • hec H ∧
      hec H ⬝ᵥ hec H = 1 ∧
      ∀ i : V, hec H i = (1 / G.adjSpectralRadius) * ∑ j ∈ G.neighborFinset i, hec H j := by
  intro H
  have hV : V(H) = Set.univ := G.toUniformHypergraph.toHypergraph_vertexSet
  have hU : H.IsUniform 2 := G.toUniformHypergraph.isUniform_toHypergraph
  have h2 : ∀ f ∈ E(H), 2 ≤ f.ncard := fun f hf ↦ by rw [hU.ncard_eq hf]
  have hs : lcmOrder H = 1 := lcmOrder_of_isUniform_two hU
  have hwalk : ∀ {a b : V}, G.Walk a b → ReflTransGen H.Adj a b := by
    intro a b w
    induction w with
    | nil => exact ReflTransGen.refl
    | @cons x y z hadj _ ih =>
      refine ReflTransGen.head ⟨(({x, y} : Finset V) : Set V), ?_, by simp, by simp⟩ ih
      rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
        SimpleGraph.insert_mem_toUniformHypergraph_edges]
      exact hadj
  have hConn : H.IsConnected := by
    rw [Hypergraph.isConnected_def]
    refine ⟨hV ▸ Set.univ_nonempty, fun u hu v hv ↦ ?_⟩
    rw [Hypergraph.vertReachable_def]
    obtain ⟨w⟩ := hG u v
    exact ⟨hu, hv, hwalk w⟩
  have hE : E(H).Nonempty := (edgeSet_nonempty_iff_nontrivial hV h2 hConn).mpr ‹Nontrivial V›
  have hcontract_mat : ∀ x : V → ℝ, contract (adjacencyTensor H) x = G.adjMatrix ℝ *ᵥ x := by
    intro x
    funext i
    rw [contract_adjacencyTensor_eq_sum_incEdgeFinset h2 x i, SimpleGraph.adjMatrix_mulVec_apply]
    symm
    refine Finset.sum_bij (fun j _ ↦ ({i, j} : Finset V))
      (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ _ heq ↦ ?_)
      (fun e he ↦ ?_)
      (fun j hj ↦ ?_)
    · have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
      have heE : (({i, j} : Finset V) : Set V) ∈ E(H) := by
        rwa [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
          SimpleGraph.insert_mem_toUniformHypergraph_edges]
      exact Hypergraph.mem_incEdgeFinset.mpr ⟨heE, by simp⟩
    · have hne₁ : i ≠ j₁ := ((G.mem_neighborFinset i j₁).mp hj₁).ne
      have hmem : j₁ ∈ ({i, j₂} : Finset V) := heq ▸ by simp
      rcases Finset.mem_insert.mp hmem with rfl | hsingleton
      · exact absurd rfl hne₁
      · exact Finset.mem_singleton.mp hsingleton
    · rcases Hypergraph.mem_incEdgeFinset.mp he with ⟨heE, hi⟩
      have hc : #e = 2 := hU.card_eq_of_mem_edgeFinset (Hypergraph.mem_edgeFinset.mpr heE)
      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
      rcases Finset.mem_insert.mp hi with rfl | hb
      · have hadj : G.Adj i b := by
          rwa [← SimpleGraph.insert_mem_toUniformHypergraph_edges,
            ← TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
        exact ⟨b, (G.mem_neighborFinset i b).mpr hadj, rfl⟩
      · have hib : i = b := Finset.mem_singleton.mp hb
        subst hib
        have hpair : ({a, i} : Finset V) = {i, a} := Finset.pair_comm a i
        have hadj : G.Adj i a := by
          rw [← SimpleGraph.insert_mem_toUniformHypergraph_edges,
            ← TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet, ← hpair]
          exact heE
        exact ⟨a, (G.mem_neighborFinset i a).mpr hadj, hpair.symm⟩
    · have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
      have hij : i ∉ ({j} : Finset V) := by simp [hadj.ne]
      have hc : #({i, j} : Finset V) = 2 := Finset.card_pair hadj.ne
      rw [hs, hc, Nat.div_self Nat.zero_lt_one, pow_one, edgeComplementProd_def,
        Finset.erase_insert hij, Finset.prod_singleton]
  obtain ⟨vG, hvG_pos, hvG_dot, hvG_eig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  have hvG_posO : vG ∈ posOrthant V := mem_posOrthant.mpr hvG_pos
  have hvG_sph : vG ∈ unitSphereNonneg (lcmOrder H + 1) V := by
    rw [hs, mem_unitSphereNonneg]
    refine ⟨fun i ↦ (hvG_pos i).le, ?_⟩
    simpa [dotProduct, sq] using hvG_dot
  have hvG_ne : vG ≠ 0 := ne_zero_of_mem_unitSphereNonneg (Nat.succ_pos _) hvG_sph
  have hvG_heig : (adjacencyTensor H).IsEigenvector G.adjSpectralRadius vG := by
    rw [Hypermatrix.isEigenvector_iff]
    refine ⟨hvG_ne, ?_⟩
    rw [hcontract_mat, hvG_eig, hs, Nat.add_sub_cancel, powVec_one_exp]
  have hρ_eq : G.adjSpectralRadius = (adjacencyTensor H).spectralRadius :=
    eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (Nat.succ_pos _)
      (isNonneg_adjacencyTensor H) hvG_posO hvG_heig
  have hvG_eq_hec : vG = hec H := by
    rw [hec_eq_perronEigenvector h2]
    exact eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg
      (two_le_lcmOrder_succ h2) (isNonneg_adjacencyTensor H)
      ((isWeaklyIrreducible_adjacencyTensor_iff hV h2).mpr hConn)
      hvG_sph (hρ_eq ▸ hvG_heig)
  have hρ_pos : 0 < G.adjSpectralRadius := by
    rw [hρ_eq]
    exact spectralRadius_adjacencyTensor_pos hV h2 hE hConn
  refine ⟨hs, hρ_eq.symm, hρ_pos, hvG_eq_hec ▸ hvG_eig, hvG_eq_hec ▸ hvG_dot, fun i ↦ ?_⟩
  have hrow := congrFun (hvG_eq_hec ▸ hvG_eig) i
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hne : G.adjSpectralRadius ≠ 0 := hρ_pos.ne'
  calc hec H i
      = (1 / G.adjSpectralRadius) * (G.adjSpectralRadius * hec H i) := by field_simp [hne]
    _ = (1 / G.adjSpectralRadius) * ∑ j ∈ G.neighborFinset i, hec H j := by rw [← hrow]

end HECAndReductions

end Papers.arxiv_2604_19466
