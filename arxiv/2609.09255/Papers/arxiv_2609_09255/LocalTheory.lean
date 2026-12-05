module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Chaitanya, Cameron Musco, Aristides
   Gionis, "CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs",
   arXiv:2609.09255 (v1), https://arxiv.org/abs/2609.09255v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09255.Basic

import Mathlib.Tactic.Positivity

/-!
# Local Theory of the CAST-`ρ` Update: Marginals, Unbiasedness, Connectivity, and Rank

Formalizes the base `CAST-1` (`ρ = 1`) reduction and the local structural theory of the `CAST-ρ`
update in *CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs*
(`arXiv:2609.09255v1`) under standard Lean axioms.

## Main declarations

- `schurCliqueNetwork_conductance_of_ne`, `expandedClique_eq_star_schurComplement`,
  `mpEffectiveResistance_expandedClique`, `aux_edge_wustEdgeProb`,
  `expandedCliqueWeight_div_wustEdgeProb`: star Schur complement, series effective resistance,
  weighted random spanning-tree marginals, and inverse-marginal conductances on the expanded clique.
- `auxOneEquiv`, `edgeLeverageScore_schurClique`, `wustEdgeProb_schurClique`,
  `invMarginalConductance_schurClique`, `castUpdate_one_eq_invMarginalEstimator`,
  `wustTreeProb_expandedClique_one_eq`: closed-form `CAST-1` (`ρ = 1`) formulas on `K_v` and exact
  realization-level and law-level reduction to the inverse-marginal one-tree WUST estimator.
- `wustExpectation_sum_edgeIndicator`, `sum_wustEdgeProb_smul_castAtomMatrix`,
  `wustExpectation_castUpdate_eq_schurCliqueLaplacian`: WUST linearity and unbiasedness
  `𝔼[K̂_v] = K_v` for all `1 ≤ d` and `1 ≤ ρ`.
- `castUpdateNetwork`, `castUpdateNetwork_conductance_of_ne`, `laplacianMatrix_castUpdateNetwork`,
  `posSemidef_castUpdate`, `castUpdateNetwork_supportGraph_adj`,
  `card_edgeFinset_supportGraph_castUpdateNetwork_le`, `connected_castUpdateNetwork`,
  `isTree_supportGraph_castUpdateNetwork_one`, `ker_castUpdate_iff_const`,
  `rank_castUpdate_eq_sub_one`, `castCycleWitnessTree`, `castCycleWitnessTree_not_isTree`:
  contracted terminal resistor network, `ρ * d - 1` support-edge sparsity bound, connected support,
  `ρ = 1` tree specialization, `d = 3, ρ = 2` cyclic witness, nullspace `span{1_d}`, and rank
  `d - 1`.

## Source correspondence

`Preprint.tex` (`arXiv:2609.09255v1`):
- `\label{sec:cast-update}`, `\label{eqn:cast-update}` (`§3.1, L401–430`, `§4.2, L687–689`):
  `card_edgeFinset_supportGraph_castUpdateNetwork_le`, `resistorNetworkOfWeight_schurClique_eq`,
  `weightedLapMatrix_schurClique_eq`, `edgeLeverageScore_schurClique`, `wustEdgeProb_schurClique`,
  `invMarginalConductance_schurClique`, `auxOneEquiv`, `castUpdate_one_eq_invMarginalEstimator`,
  `wustTreeProb_expandedClique_one_eq`.
- `\label{lem:aux-marginals}`, `\label{app:aux_marginals}` (`§4.1, L624–640`,
  `Appendix B.2, L1311–1339`): `expandedClique_eq_star_schurComplement`,
  `mpEffectiveResistance_expandedClique`, `aux_edge_wustEdgeProb`,
  `expandedCliqueWeight_div_wustEdgeProb`.
- `\label{thm:cast-unbiased}`, `\label{app:thm_unbiasedness}` (`§4.1, L642–650`,
  `Appendix B.3, L1341–1372`): `wustExpectation_sum_edgeIndicator`,
  `sum_wustEdgeProb_smul_castAtomMatrix`, `wustExpectation_castUpdate_eq_schurCliqueLaplacian`.
- `\label{thm:cast-connected}`, `\label{app:thm_cast_connected}` (`§4.1, L657–665`,
  `Appendix B.4, L1374–1398`): `castUpdateNetwork`, `castUpdateNetwork_conductance_of_ne`,
  `laplacianMatrix_castUpdateNetwork`, `posSemidef_castUpdate`,
  `castUpdateNetwork_supportGraph_adj`, `connected_castUpdateNetwork`,
  `isTree_supportGraph_castUpdateNetwork_one`, `castCycleWitnessTree`,
  `castCycleWitnessTree_not_isTree`.
- `\label{cor:correct-rank}`, `\label{app:correct-rank}` (`§4.1, L667–676`,
  `Appendix B.5, L1402–1413`): `ker_castUpdate_iff_const`, `rank_castUpdate_eq_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09255

open Matrix SimpleGraph ElectricalNetwork
open scoped MatrixOrder BigOperators

/-! ### 1. Auxiliary-Edge Marginals and Base `CAST-1` Reduction -/

section AuxMarginals

/-- For strictly positive incident star conductances `θ`, off-diagonal conductances of
`schurCliqueNetwork θ` equal `θ i * θ j / weightSum θ`. -/
theorem schurCliqueNetwork_conductance_of_ne {n : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) {i j : Fin n} (hij : i ≠ j) :
    (schurCliqueNetwork θ).conductance i j = θ i * θ j / weightSum θ := by
  have hlt_case : ∀ {u v : Fin n}, u < v →
      (schurCliqueNetwork θ).conductance u v = θ u * θ v / weightSum θ := fun {u v} huv ↦ by
    have hent := congrFun (congrFun (schurCliqueLaplacian_eq_sum_lt hθ) u) v
    rw [schurCliqueLaplacian_def, ResistorNetwork.laplacianMatrix_apply_ne _ huv.ne] at hent
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hent
    rw [Finset.sum_eq_single (u, v)] at hent
    · simp only [rankOnePair_apply, huv.ne, huv.ne.symm, ↓reduceIte] at hent; linarith
    · rintro ⟨x, y⟩ hxy hne
      have hxylt : x < y := (Finset.mem_filter.mp hxy).2
      suffices h0 : rankOnePair x y u v = 0 by rw [h0, mul_zero]
      rw [rankOnePair_apply]
      by_cases hu : u = x ∨ u = y
      · by_cases hv : v = x ∨ v = y
        · exfalso; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          exacts [lt_irrefl _ huv, hne rfl, lt_asymm huv hxylt, lt_irrefl _ huv]
        · push Not at hv; simp [hv.1, hv.2]
      · push Not at hu; simp [hu.1, hu.2]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) hnot
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_case hlt
  · rw [(schurCliqueNetwork θ).conductance_symm, hlt_case hgt, mul_comm]

/-- Eliminating the star center `Sum.inl ()` from `pivotStarNetwork` with auxiliary conductances
`auxConductance a` yields `(productCliqueNetwork (auxConductance a)).laplacianMatrix` up to the
canonical index equivalence `finProdFinEquiv : AuxVertex d ρ ≃ Fin (d * ρ)`. -/
theorem expandedClique_eq_star_schurComplement {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    let cFlat : Fin (d * ρ) → ℝ := fun k ↦ auxConductance a (finProdFinEquiv.symm k)
    let L := (pivotStarNetwork cFlat).laplacianMatrix
    let L_zz : Matrix Unit Unit ℝ := L.submatrix Sum.inl Sum.inl
    let L_zP : Matrix Unit (Fin (d * ρ)) ℝ := L.submatrix Sum.inl Sum.inr
    let L_Pz : Matrix (Fin (d * ρ)) Unit ℝ := L.submatrix Sum.inr Sum.inl
    let L_PP : Matrix (Fin (d * ρ)) (Fin (d * ρ)) ℝ := L.submatrix Sum.inr Sum.inr
    (L_PP - L_Pz * L_zz⁻¹ * L_zP).submatrix finProdFinEquiv finProdFinEquiv =
      (productCliqueNetwork (auxConductance (ρ := ρ) a)).laplacianMatrix := by
  intro cFlat L L_zz L_zP L_Pz L_PP
  have hcFlat : ∀ k : Fin (d * ρ), 0 < cFlat k := fun _ ↦ auxConductance_pos hρ ha _
  change (L_PP - L_Pz * L_zz⁻¹ * L_zP).submatrix finProdFinEquiv finProdFinEquiv = _
  rw [schurCliqueLaplacian_eq_star_schurComplement (Nat.mul_pos hd hρ) hcFlat,
    schurCliqueLaplacian_def]
  have hsum : weightSum cFlat = weightSum (auxConductance (ρ := ρ) a) := by
    rw [weightSum_def, weightSum_def]; exact Equiv.sum_comp finProdFinEquiv.symm (auxConductance a)
  have hcond : ∀ p q : AuxVertex d ρ,
      (schurCliqueNetwork cFlat).conductance (finProdFinEquiv p) (finProdFinEquiv q) =
        (productCliqueNetwork (auxConductance (ρ := ρ) a)).conductance p q := fun p q ↦ by
    by_cases hpq : p = q
    · subst hpq; simp only [ResistorNetwork.conductance_self]
    · rw [schurCliqueNetwork_conductance_of_ne hcFlat
          (fun h ↦ hpq (finProdFinEquiv.injective h)),
        productCliqueNetwork_conductance_of_ne (auxConductance_pos hρ ha) hpq, hsum]
      simp only [cFlat, Equiv.symm_apply_apply]
  ext p q; rw [Matrix.submatrix_apply, ResistorNetwork.laplacianMatrix_apply,
    ResistorNetwork.laplacianMatrix_apply]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte, ← Equiv.sum_comp finProdFinEquiv
      (fun r ↦ (schurCliqueNetwork cFlat).conductance (finProdFinEquiv p) r)]
    exact Finset.sum_congr rfl fun r _ ↦ hcond p r
  · simp only [hpq, show finProdFinEquiv p ≠ finProdFinEquiv q from
      fun h ↦ hpq (finProdFinEquiv.injective h), ↓reduceIte, hcond p q]

/-- For `1 ≤ d`, `1 ≤ ρ`, positive terminal conductances `a > 0`, and distinct auxiliary vertices
`p ≠ q`, the Moore--Penrose effective resistance in the expanded Schur clique equals
`1 / c_p + 1 / c_q`. -/
theorem mpEffectiveResistance_expandedClique {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) {p q : AuxVertex d ρ} (hpq : p ≠ q) :
    ((⊤ : SimpleGraph (AuxVertex d ρ)).resistorNetworkOfWeight
      (expandedCliqueWeight a)).mpEffectiveResistance p q =
      1 / auxConductance a p + 1 / auxConductance a q := by
  rw [resistorNetworkOfWeight_expandedClique_eq hd hρ ha]
  exact mpEffectiveResistance_productCliqueNetwork (auxConductance_pos hρ ha) hpq

/-- Auxiliary-edge WUST inclusion marginal: for `1 ≤ d`, `1 ≤ ρ`, `a > 0`, and distinct auxiliary
copies `p ≠ q`, the weighted random spanning-tree inclusion probability of `s(p, q)` on the
expanded Schur clique equals `(c_p + c_q) / weightSum a`. -/
theorem aux_edge_wustEdgeProb {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) {p q : AuxVertex d ρ} (hpq : p ≠ q) :
    (⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) s(p, q) =
      (auxConductance a p + auxConductance a q) / weightSum a := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (AuxVertex d ρ) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hw : ∀ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeSet, 0 < expandedCliqueWeight a e :=
    fun _ he ↦ expandedCliqueWeight_pos hd hρ ha he
  rw [SimpleGraph.wustEdgeProb_eq_mul_mpEffectiveResistance SimpleGraph.connected_top hw hpq,
    expandedCliqueWeight_mk_of_ne a hpq, mpEffectiveResistance_expandedClique hd hρ ha hpq]
  field_simp [(auxConductance_pos hρ ha p).ne', (auxConductance_pos hρ ha q).ne',
    (weightSum_pos ha).ne']; ring

/-- Inverse-marginal reweighting identity on the expanded Schur clique: for `1 ≤ d`, `1 ≤ ρ`,
`a > 0`, and `p ≠ q`, dividing `expandedCliqueWeight a s(p, q)` by its WUST inclusion marginal
yields the series conductance `c_p * c_q / (c_p + c_q)`. -/
theorem expandedCliqueWeight_div_wustEdgeProb {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) {p q : AuxVertex d ρ} (hpq : p ≠ q) :
    expandedCliqueWeight a s(p, q) /
        ((⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) s(p, q)) =
      auxConductance a p * auxConductance a q / (auxConductance a p + auxConductance a q) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [expandedCliqueWeight_mk_of_ne a hpq, aux_edge_wustEdgeProb hd hρ ha hpq]
  field_simp [(weightSum_pos ha).ne',
    (add_pos (auxConductance_pos hρ ha p) (auxConductance_pos hρ ha q)).ne']

/-- The resistor network induced on `(⊤ : SimpleGraph (Fin d))` by
`(schurCliqueNetwork a).conductanceSym2` coincides with `schurCliqueNetwork a`. -/
theorem resistorNetworkOfWeight_schurClique_eq {d : ℕ} (a : Fin d → ℝ) :
    (⊤ : SimpleGraph (Fin d)).resistorNetworkOfWeight (schurCliqueNetwork a).conductanceSym2 =
      schurCliqueNetwork a := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [ResistorNetwork.conductance_self]
  · rw [resistorNetworkOfWeight_conductance_of_adj (hij : (⊤ : SimpleGraph (Fin d)).Adj i j),
      ResistorNetwork.conductanceSym2_mk,
      max_eq_right ((schurCliqueNetwork a).conductance_nonneg i j)]

/-- The weighted graph Laplacian of `(⊤ : SimpleGraph (Fin d))` under
`(schurCliqueNetwork a).conductanceSym2` equals `schurCliqueLaplacian a`. -/
theorem weightedLapMatrix_schurClique_eq {d : ℕ} (a : Fin d → ℝ) :
    (⊤ : SimpleGraph (Fin d)).weightedLapMatrix (schurCliqueNetwork a).conductanceSym2 =
      schurCliqueLaplacian a := by
  rw [← laplacianMatrix_resistorNetworkOfWeight_eq_weightedLapMatrix
      (fun e _ ↦ (schurCliqueNetwork a).conductanceSym2_nonneg e),
    resistorNetworkOfWeight_schurClique_eq, schurCliqueLaplacian_def]

/-- Closed-form edge leverage scores on the Schur clique `K_v`: for `a > 0` and distinct terminals
`i ≠ j`, `edgeLeverageScore ⊤ w_{K_v} s(i, j) = (a i + a j) / weightSum a`. -/
theorem edgeLeverageScore_schurClique {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    {i j : Fin d} (hij : i ≠ j) :
    edgeLeverageScore (⊤ : SimpleGraph (Fin d)) (schurCliqueNetwork a).conductanceSym2 s(i, j) =
      (a i + a j) / weightSum a := by
  have : Nonempty (Fin d) := ⟨i⟩
  rw [edgeLeverageScore_of_adj _ (hij : (⊤ : SimpleGraph (Fin d)).Adj i j),
    resistorNetworkOfWeight_schurClique_eq, ResistorNetwork.conductanceSym2_mk,
    schurCliqueNetwork_conductance_of_ne ha hij, mpEffectiveResistance_schurClique ha hij]
  field_simp [(ha i).ne', (ha j).ne', (weightSum_pos ha).ne']; ring

/-- Closed-form WUST edge inclusion probabilities on the Schur clique `K_v`: for `a > 0` and
distinct terminals `i ≠ j`, `wustEdgeProb` equals `(a i + a j) / weightSum a`. -/
theorem wustEdgeProb_schurClique {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    {i j : Fin d} (hij : i ≠ j) :
    (⊤ : SimpleGraph (Fin d)).wustEdgeProb (schurCliqueNetwork a).conductanceSym2 s(i, j) =
      (a i + a j) / weightSum a := by
  have : Nonempty (Fin d) := ⟨i⟩
  have hw : ∀ e ∈ (⊤ : SimpleGraph (Fin d)).edgeSet,
      0 < (schurCliqueNetwork a).conductanceSym2 e := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [ResistorNetwork.conductanceSym2_mk,
        schurCliqueNetwork_conductance_of_ne ha ((SimpleGraph.mem_edgeSet _).mp he)]
      exact div_pos (mul_pos (ha u) (ha v)) (weightSum_pos ha)
  rw [← edgeLeverageScore_eq_wustEdgeProb SimpleGraph.connected_top hw hij,
    edgeLeverageScore_schurClique ha hij]

/-- Closed-form inverse-marginal reweighted conductance on the Schur clique `K_v`: for `a > 0` and
`i ≠ j`, dividing the clique conductance `a i * a j / weightSum a` by its WUST marginal yields the
two-hop series conductance `a i * a j / (a i + a j)`. -/
theorem invMarginalConductance_schurClique {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    {i j : Fin d} (hij : i ≠ j) :
    (schurCliqueNetwork a).conductanceSym2 s(i, j) /
        ((⊤ : SimpleGraph (Fin d)).wustEdgeProb (schurCliqueNetwork a).conductanceSym2 s(i, j)) =
      a i * a j / (a i + a j) := by
  have : Nonempty (Fin d) := ⟨i⟩
  rw [ResistorNetwork.conductanceSym2_mk, schurCliqueNetwork_conductance_of_ne ha hij,
    wustEdgeProb_schurClique ha hij]
  field_simp [(weightSum_pos ha).ne', (add_pos (ha i) (ha j)).ne']

/-- Canonical bijection `AuxVertex d 1 ≃ Fin d` identifying each singleton auxiliary block `(i, 0)`
at `ρ = 1` with its terminal `i`. -/
def auxOneEquiv (d : ℕ) : AuxVertex d 1 ≃ Fin d where
  toFun p := p.1
  invFun i := (i, 0)
  left_inv := fun ⟨_, k⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 k)
  right_inv _ := rfl

/-- Evaluation of `auxOneEquiv d` on an auxiliary vertex `p : AuxVertex d 1`. -/
@[simp]
theorem auxOneEquiv_apply {d : ℕ} (p : AuxVertex d 1) : auxOneEquiv d p = p.1 := by
  rw [auxOneEquiv]; rfl

/-- Evaluation of `(auxOneEquiv d).symm` on a terminal `i : Fin d`. -/
@[simp]
theorem auxOneEquiv_symm_apply {d : ℕ} (i : Fin d) : (auxOneEquiv d).symm i = (i, 0) := by
  rw [auxOneEquiv]; rfl

private lemma sym2_map_auxOneEquiv_mk {d : ℕ} (p q : AuxVertex d 1) :
    Sym2.map (auxOneEquiv d) s(p, q) = s(p.1, q.1) := by
  change s(auxOneEquiv d p, auxOneEquiv d q) = s(p.1, q.1)
  rw [auxOneEquiv_apply, auxOneEquiv_apply]

private lemma adj_simpleGraph_auxOneEquiv {d : ℕ} (S : SimpleGraph (AuxVertex d 1))
    (p q : AuxVertex d 1) :
    ((auxOneEquiv d).simpleGraph S).Adj (auxOneEquiv d p) (auxOneEquiv d q) ↔ S.Adj p q := by
  change S.Adj ((auxOneEquiv d).symm (auxOneEquiv d p))
    ((auxOneEquiv d).symm (auxOneEquiv d q)) ↔ S.Adj p q
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma mem_edgeSet_simpleGraph_auxOneEquiv {d : ℕ} (S : SimpleGraph (AuxVertex d 1))
    (e : Sym2 (AuxVertex d 1)) :
    Sym2.map (auxOneEquiv d) e ∈ ((auxOneEquiv d).simpleGraph S).edgeSet ↔ e ∈ S.edgeSet := by
  induction e using Sym2.ind with
  | _ p q =>
    change s(auxOneEquiv d p, auxOneEquiv d q) ∈ ((auxOneEquiv d).simpleGraph S).edgeSet ↔
      s(p, q) ∈ S.edgeSet
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    exact adj_simpleGraph_auxOneEquiv S p q

private lemma sym2_map_auxOneEquiv_injective {d : ℕ} :
    Function.Injective (Sym2.map (auxOneEquiv d)) :=
  Sym2.map.injective (auxOneEquiv d).injective

private lemma sym2_map_auxOneEquiv_symm {d : ℕ} (e' : Sym2 (Fin d)) :
    Sym2.map (auxOneEquiv d) (Sym2.map (auxOneEquiv d).symm e') = e' := by
  rw [Sym2.map_map, show (auxOneEquiv d) ∘ (auxOneEquiv d).symm = id from
    funext (auxOneEquiv d).right_inv, Sym2.map_id]; rfl

/-- Realization-level `CAST-1` reduction: for `a > 0` and every graph `T` on `AuxVertex d 1`,
`castUpdate (ρ := 1) a T` coincides identically with the WUST inverse-marginal estimator
`invMarginalEstimator` on `(⊤ : SimpleGraph (Fin d))` applied to `(auxOneEquiv d).simpleGraph T`. -/
theorem castUpdate_one_eq_invMarginalEstimator {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (T : SimpleGraph (AuxVertex d 1)) :
    castUpdate (ρ := 1) a T =
      invMarginalEstimator (⊤ : SimpleGraph (Fin d)) (schurCliqueNetwork a).conductanceSym2
        (treeMarginal ⊤ (wustTreeProb ⊤ (schurCliqueNetwork a).conductanceSym2))
        ((auxOneEquiv d).simpleGraph T) := by
  rw [castUpdate_def, invMarginalEstimator_def]
  refine Finset.sum_bij (fun e _ ↦ Sym2.map (auxOneEquiv d) e)
    (fun e he ↦ ?_) (fun _ _ _ _ h ↦ sym2_map_auxOneEquiv_injective h)
    (fun e' he' ↦ ⟨Sym2.map (auxOneEquiv d).symm e', ?_, sym2_map_auxOneEquiv_symm e'⟩)
    (fun e he ↦ ?_)
  · induction e using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := SimpleGraph.mem_edgeFinset.mp he
      rw [sym2_map_auxOneEquiv_mk]
      exact SimpleGraph.mem_edgeFinset.mpr fun h ↦ hpq (Prod.ext h (Subsingleton.elim p.2 q.2))
  · induction e' using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := SimpleGraph.mem_edgeFinset.mp he'
      change s((auxOneEquiv d).symm i, (auxOneEquiv d).symm j) ∈ _
      rw [auxOneEquiv_symm_apply, auxOneEquiv_symm_apply]
      exact SimpleGraph.mem_edgeFinset.mpr fun h ↦ hij (congrArg Prod.fst h)
  · have hmem := (mem_edgeSet_simpleGraph_auxOneEquiv T e).symm
    induction e using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := SimpleGraph.mem_edgeFinset.mp he
      have hpq1 : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h (Subsingleton.elim p.2 q.2))
      by_cases heT : s(p, q) ∈ T.edgeSet
      · have heT' : s(p.1, q.1) ∈ ((auxOneEquiv d).simpleGraph T).edgeSet := by
          simpa only [sym2_map_auxOneEquiv_mk] using hmem.mp heT
        rw [sym2_map_auxOneEquiv_mk]
        simp only [heT, heT', ↓reduceIte, castAtomMatrix_mk,
          castAtomConductance_eq le_rfl a p q, Nat.cast_one, div_one, one_mul, auxTerminal_def,
          treeMarginal_wustTreeProb, invMarginalConductance_schurClique ha hpq1,
          rankOnePairSym2_mk]
      · have heT' : s(p.1, q.1) ∉ ((auxOneEquiv d).simpleGraph T).edgeSet := by
          simpa only [sym2_map_auxOneEquiv_mk] using mt hmem.mpr heT
        rw [sym2_map_auxOneEquiv_mk]
        simp only [heT, heT', ↓reduceIte, zero_smul]

private lemma spanningTreeWeight_auxOneEquiv {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (S : SimpleGraph (AuxVertex d 1)) :
    S.spanningTreeWeight (expandedCliqueWeight (ρ := 1) a) =
      ((auxOneEquiv d).simpleGraph S).spanningTreeWeight
        (schurCliqueNetwork a).conductanceSym2 := by
  let _ : Fintype S.edgeSet := Fintype.ofFinite S.edgeSet
  let _ : Fintype ((auxOneEquiv d).simpleGraph S).edgeSet := Fintype.ofFinite _
  rw [SimpleGraph.spanningTreeWeight_def, SimpleGraph.spanningTreeWeight_def]
  refine Finset.prod_bij (fun e _ ↦ Sym2.map (auxOneEquiv d) e)
    (fun e he ↦ ((auxOneEquiv d).simpleGraph S).mem_edgeFinset.mpr
      ((mem_edgeSet_simpleGraph_auxOneEquiv S e).mpr (S.mem_edgeFinset.mp he)))
    (fun _ _ _ _ h ↦ sym2_map_auxOneEquiv_injective h)
    (fun e' he' ↦ ⟨Sym2.map (auxOneEquiv d).symm e', S.mem_edgeFinset.mpr ?_,
      sym2_map_auxOneEquiv_symm e'⟩) (fun e he ↦ ?_)
  · exact (mem_edgeSet_simpleGraph_auxOneEquiv S _).mp ((sym2_map_auxOneEquiv_symm e').symm ▸
      (((auxOneEquiv d).simpleGraph S).mem_edgeFinset.mp he'))
  · induction e using Sym2.ind with
    | _ p q =>
      have hadj : S.Adj p q := S.mem_edgeSet.mp (S.mem_edgeFinset.mp he)
      have hpq : p ≠ q := hadj.ne
      have hpq1 : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h (Subsingleton.elim p.2 q.2))
      rw [expandedCliqueWeight_mk_of_ne a hpq, sym2_map_auxOneEquiv_mk,
        ResistorNetwork.conductanceSym2_mk, schurCliqueNetwork_conductance_of_ne ha hpq1,
        auxConductance_def, auxConductance_def, Nat.cast_one, div_one, div_one]

private lemma mem_spanningTrees_top_auxOneEquiv {d : ℕ} (S : SimpleGraph (AuxVertex d 1)) :
    S ∈ (⊤ : SimpleGraph (AuxVertex d 1)).spanningTrees ↔
      (auxOneEquiv d).simpleGraph S ∈ (⊤ : SimpleGraph (Fin d)).spanningTrees := by
  let iso : S ≃g (auxOneEquiv d).simpleGraph S :=
    { toEquiv := auxOneEquiv d
      map_rel_iff' := fun {p q} ↦ adj_simpleGraph_auxOneEquiv S p q }
  rw [SimpleGraph.mem_spanningTrees_iff, SimpleGraph.mem_spanningTrees_iff]
  exact ⟨fun ⟨_, htree⟩ ↦ ⟨le_top, iso.isTree_iff.mp htree⟩,
    fun ⟨_, htree⟩ ↦ ⟨le_top, iso.isTree_iff.mpr htree⟩⟩

/-- Distribution-level `CAST-1` reduction: for `a > 0` and every graph `T` on `AuxVertex d 1`, the
WUST probability mass of `T` on the `ρ = 1` expanded Schur clique equals the WUST probability mass
of `(auxOneEquiv d).simpleGraph T` on the Schur clique `K_v`. -/
theorem wustTreeProb_expandedClique_one_eq {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (T : SimpleGraph (AuxVertex d 1)) :
    wustTreeProb ⊤ (expandedCliqueWeight (ρ := 1) a) T =
      wustTreeProb ⊤ (schurCliqueNetwork a).conductanceSym2 ((auxOneEquiv d).simpleGraph T) := by
  have hpart : (⊤ : SimpleGraph (AuxVertex d 1)).spanningTreePartitionFun
        (expandedCliqueWeight (ρ := 1) a) =
      (⊤ : SimpleGraph (Fin d)).spanningTreePartitionFun
        (schurCliqueNetwork a).conductanceSym2 := by
    rw [SimpleGraph.spanningTreePartitionFun_def, SimpleGraph.spanningTreePartitionFun_def]
    refine Finset.sum_bij (fun S _ ↦ (auxOneEquiv d).simpleGraph S)
      (fun S hS ↦ (mem_spanningTrees_top_auxOneEquiv S).mp hS)
      (fun _ _ _ _ h ↦ (auxOneEquiv d).simpleGraph.injective h)
      (fun S' hS' ↦ ⟨(auxOneEquiv d).simpleGraph.symm S', ?_,
        (auxOneEquiv d).simpleGraph.apply_symm_apply S'⟩)
      (fun S _ ↦ spanningTreeWeight_auxOneEquiv ha S)
    rwa [mem_spanningTrees_top_auxOneEquiv, Equiv.apply_symm_apply]
  rw [wustTreeProb_def, wustTreeProb_def, hpart]
  by_cases hT : T ∈ (⊤ : SimpleGraph (AuxVertex d 1)).spanningTrees
  · have hT' : (auxOneEquiv d).simpleGraph T ∈ (⊤ : SimpleGraph (Fin d)).spanningTrees :=
      (mem_spanningTrees_top_auxOneEquiv T).mp hT
    simp only [hT, hT', ↓reduceIte, spanningTreeWeight_auxOneEquiv ha T]
  · have hT' : (auxOneEquiv d).simpleGraph T ∉ (⊤ : SimpleGraph (Fin d)).spanningTrees :=
      mt (mem_spanningTrees_top_auxOneEquiv T).mpr hT
    simp only [hT, hT', ↓reduceIte]

end AuxMarginals

/-! ### 2. Unbiasedness of the Contracted `CAST-ρ` Update -/

section Unbiasedness

private lemma sum_edgeFinset_top_eq_univ {W M : Type*} [Fintype W] [DecidableEq W]
    [AddCommMonoid M] (g : Sym2 W → M) (hdiag : ∀ p : W, g s(p, p) = 0) :
    ∑ e ∈ (⊤ : SimpleGraph W).edgeFinset, g e = ∑ e : Sym2 W, g e := by
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  induction e using Sym2.ind with
  | _ p q =>
    by_cases hpq : p = q
    · subst hpq; exact hdiag p
    · exact absurd (SimpleGraph.mem_edgeFinset.mpr hpq) he

private lemma two_smul_sum_sym2_module {W M : Type*} [Fintype W] [AddCommGroup M]
    (g : Sym2 W → M) (hdiag : ∀ p : W, g s(p, p) = 0) :
    2 • ∑ e : Sym2 W, g e = ∑ p : W, ∑ q : W, g s(p, q) := by
  classical
  let φ : W × W → Sym2 W := fun x ↦ s(x.1, x.2)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (W × W)))
    (t := (Finset.univ : Finset (Sym2 W))) (g := φ) (f := fun x ↦ g s(x.1, x.2))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← Fintype.sum_prod_type', ← hfib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ p q =>
    by_cases hpq : p = q
    · subst hpq
      have hz : ∀ x ∈ Finset.univ.filter (fun x : W × W ↦ φ x = s(p, p)), g s(x.1, x.2) = 0 := by
        rintro ⟨u, v⟩ hx; have hm : s(u, v) = s(p, p) := (Finset.mem_filter.mp hx).2
        dsimp only; rw [hm, hdiag]
      rw [Finset.sum_eq_zero hz, hdiag, smul_zero]
    · have hfilt : Finset.univ.filter (fun x : W × W ↦ φ x = s(p, q)) = {(p, q), (q, p)} := by
        ext ⟨u, v⟩; simp [φ]
      rw [hfilt, Finset.sum_pair (fun h ↦ hpq (congrArg Prod.fst h))]
      dsimp only; rw [Sym2.eq_swap (a := q) (b := p), two_smul]

/-- Linearity of `wustExpectation` over edge-inclusion indicator sums in any `ℝ`-module `E`:
`𝔼_{T ~ WUST(G, w)}[∑_{e ∈ E(G)} 1_{e ∈ T} M_e] = ∑_{e ∈ E(G)} ℙ(e ∈ T) • M_e`. -/
theorem wustExpectation_sum_edgeIndicator {W E : Type*} [Fintype W] [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph W) [Fintype G.edgeSet] (w : Sym2 W → ℝ) (M : Sym2 W → E) :
    wustExpectation G w (fun T ↦ ∑ e ∈ G.edgeFinset,
        @ite E (e ∈ T.edgeSet) (Classical.propDecidable _) (M e) 0) =
      ∑ e ∈ G.edgeFinset, G.wustEdgeProb w e • M e := by
  rw [wustExpectation_def, Finset.smul_sum]; simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [← Finset.smul_sum]
  have hinner : (∑ T ∈ G.spanningTrees, T.spanningTreeWeight w •
        @ite E (e ∈ T.edgeSet) (Classical.propDecidable _) (M e) 0) =
      (∑ T ∈ G.spanningTrees,
        @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) • M e := by
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases he : e ∈ T.edgeSet <;> simp only [he, ↓reduceIte, smul_zero, zero_smul]
  rw [hinner, smul_smul, SimpleGraph.wustEdgeProb_def, div_eq_inv_mul]

/-- Marginal-weighted sum of contracted auxiliary-edge matrices: for `1 ≤ d`, `1 ≤ ρ`, and `a > 0`,
`∑_{e ∈ E^{exp}} ℙ(e ∈ T) • H_e = schurCliqueLaplacian a`. -/
theorem sum_wustEdgeProb_smul_castAtomMatrix {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
        ((⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) e) •
          castAtomMatrix a e = schurCliqueLaplacian a := by
  let g : Sym2 (AuxVertex d ρ) → Matrix (Fin d) (Fin d) ℝ := fun e ↦
    ((⊤ : SimpleGraph (AuxVertex d ρ)).wustEdgeProb (expandedCliqueWeight a) e) •
      castAtomMatrix a e
  have hdiag : ∀ p : AuxVertex d ρ, g s(p, p) = 0 := fun p ↦ by
    simp only [g, castAtomMatrix_mk, rankOnePair_self, smul_zero]
  have hpair : ∀ p q : AuxVertex d ρ, g s(p, q) =
      (auxConductance a p * auxConductance a q / weightSum a) •
        rankOnePair (auxTerminal p) (auxTerminal q) := fun p q ↦ by
    by_cases hterm : auxTerminal p = auxTerminal q
    · simp only [g, castAtomMatrix_mk_of_same_terminal a hterm, smul_zero, hterm, rankOnePair_self]
    · have hpq : p ≠ q := fun h ↦ hterm (congrArg auxTerminal h)
      simp only [g, aux_edge_wustEdgeProb hd hρ ha hpq, castAtomMatrix_mk, smul_smul]; congr 1
      field_simp [(add_pos (auxConductance_pos hρ ha p) (auxConductance_pos hρ ha q)).ne']
  have htwo := two_smul_sum_sym2_module g hdiag; simp_rw [hpair] at htwo
  have hblock : (∑ p : AuxVertex d ρ, ∑ q : AuxVertex d ρ,
        (auxConductance a p * auxConductance a q / weightSum a) •
          rankOnePair (auxTerminal p) (auxTerminal q)) =
      ∑ i : Fin d, ∑ j : Fin d, (schurCliqueNetwork a).conductance i j • rankOnePair i j := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [auxTerminal_mk, ← Finset.sum_smul]
    by_cases hij : i = j
    · subst hij; simp only [rankOnePair_self, smul_zero]
    · congr 1
      have hfac : (∑ k : Fin ρ, ∑ l : Fin ρ,
            auxConductance a (i, k) * auxConductance a (j, l) / weightSum a) =
          (∑ k : Fin ρ, auxConductance a (i, k)) *
            (∑ l : Fin ρ, auxConductance a (j, l)) / weightSum a := by
        rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_div]
      rw [hfac, sum_auxConductance_block hρ a i, sum_auxConductance_block hρ a j,
        schurCliqueNetwork_conductance_of_ne ha hij]
  rw [hblock] at htwo
  change ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset, g e = schurCliqueLaplacian a
  rw [sum_edgeFinset_top_eq_univ g hdiag, schurCliqueLaplacian_def,
    ResistorNetwork.laplacianMatrix_eq_sum_rankOnePair, ← htwo, two_smul, ← two_smul ℝ,
    smul_smul]; norm_num

/-- Unbiasedness of `CAST-ρ`: for `1 ≤ d`, `1 ≤ ρ`, and positive incident conductances `a > 0`,
the WUST expectation of `castUpdate a` on the expanded Schur clique equals `schurCliqueLaplacian a`.
-/
theorem wustExpectation_castUpdate_eq_schurCliqueLaplacian {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    wustExpectation (⊤ : SimpleGraph (AuxVertex d ρ)) (expandedCliqueWeight a) (castUpdate a) =
      schurCliqueLaplacian a := by
  rw [funext (castUpdate_def (ρ := ρ) a), wustExpectation_sum_edgeIndicator,
    sum_wustEdgeProb_smul_castAtomMatrix hd hρ ha]

end Unbiasedness

/-! ### 3. Connected Support, Edge Sparsity, and Local Rank -/

section ConnectedAndRank

/-- Contracted terminal resistor network on `Fin d` associated with an auxiliary graph `T` on
`AuxVertex d ρ`, aggregating cross-block series conductances `c_p * c_q / (c_p + c_q)` and
discarding within-block self-loops. -/
noncomputable def castUpdateNetwork {d ρ : ℕ} (a : Fin d → ℝ)
    (T : SimpleGraph (AuxVertex d ρ)) : ResistorNetwork (Fin d) where
  conductance i j := if i = j then 0 else ∑ k : Fin ρ, ∑ l : Fin ρ,
    @ite ℝ (T.Adj (i, k) (j, l)) (Classical.propDecidable _)
      (max 0 (auxConductance a (i, k) * auxConductance a (j, l) /
        (auxConductance a (i, k) + auxConductance a (j, l)))) 0
  conductance_nonneg i j := by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, le_refl]
    · simp only [hij, ↓reduceIte]; refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
      by_cases hadj : T.Adj (i, k) (j, l) <;> simp only [hadj, ↓reduceIte, le_max_left, le_refl]
  conductance_symm i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hadj : T.Adj (i, k) (j, l)
      · simp only [hadj, hadj.symm, ↓reduceIte,
          mul_comm (auxConductance a (i, k)) (auxConductance a (j, l)),
          add_comm (auxConductance a (i, k)) (auxConductance a (j, l))]
      · simp only [hadj, show ¬ T.Adj (j, l) (i, k) from fun h ↦ hadj h.symm, ↓reduceIte]
  conductance_self _ := by simp only [↓reduceIte]

/-- For `1 ≤ ρ`, `a > 0`, and distinct terminals `i ≠ j`, the conductance of `castUpdateNetwork a T`
between `i` and `j` equals the sum over `k, l : Fin ρ` of `c_{(i, k)} c_{(j, l)} /
(c_{(i, k)} + c_{(j, l)})` over edges of `T` joining `(i, k)` to `(j, l)`. -/
theorem castUpdateNetwork_conductance_of_ne {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (T : SimpleGraph (AuxVertex d ρ)) {i j : Fin d} (hij : i ≠ j) :
    (castUpdateNetwork a T).conductance i j = ∑ k : Fin ρ, ∑ l : Fin ρ,
      @ite ℝ (T.Adj (i, k) (j, l)) (Classical.propDecidable _)
        (auxConductance a (i, k) * auxConductance a (j, l) /
          (auxConductance a (i, k) + auxConductance a (j, l))) 0 := by
  change (if i = j then 0 else _) = _; simp only [hij, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hadj : T.Adj (i, k) (j, l)
  · simp only [hadj, ↓reduceIte, max_eq_right (div_nonneg
      (mul_nonneg (auxConductance_pos hρ ha _).le (auxConductance_pos hρ ha _).le)
      (add_pos (auxConductance_pos hρ ha _) (auxConductance_pos hρ ha _)).le)]
  · simp only [hadj, ↓reduceIte]

/-- For `1 ≤ ρ` and `a > 0`, the Laplacian matrix of `castUpdateNetwork a T` coincides with
`castUpdate a T`. -/
theorem laplacianMatrix_castUpdateNetwork {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (T : SimpleGraph (AuxVertex d ρ)) :
    (castUpdateNetwork a T).laplacianMatrix = castUpdate a T := by
  let g : Sym2 (AuxVertex d ρ) → Matrix (Fin d) (Fin d) ℝ := fun e ↦
    @ite (Matrix (Fin d) (Fin d) ℝ) (e ∈ T.edgeSet) (Classical.propDecidable _)
      (castAtomMatrix a e) 0
  have hdiag : ∀ p : AuxVertex d ρ, g s(p, p) = 0 := fun p ↦ by
    have hnot : s(p, p) ∉ T.edgeSet := by rw [SimpleGraph.mem_edgeSet]; exact T.loopless.irrefl p
    simp only [g, hnot, ↓reduceIte]
  have htwo := two_smul_sum_sym2_module g hdiag
  have hdouble : (∑ i : Fin d, ∑ j : Fin d, (castUpdateNetwork a T).conductance i j •
        rankOnePair i j) = ∑ p : AuxVertex d ρ, ∑ q : AuxVertex d ρ, g s(p, q) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hij : i = j
    · subst hij; simp only [rankOnePair_self, smul_zero]
      refine (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_).symm
      by_cases hadj : T.Adj (i, k) (i, l)
      · simp only [g, T.mem_edgeSet.mpr hadj, ↓reduceIte, castAtomMatrix_mk, auxTerminal_mk,
          rankOnePair_self, smul_zero]
      · simp only [g, show s((i, k), (i, l)) ∉ T.edgeSet from fun h ↦ hadj (T.mem_edgeSet.mp h),
          ↓reduceIte]
    · rw [castUpdateNetwork_conductance_of_ne hρ ha T hij, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; by_cases hadj : T.Adj (i, k) (j, l)
      · simp only [g, hadj, T.mem_edgeSet.mpr hadj, ↓reduceIte, castAtomMatrix_mk, auxTerminal_mk]
      · simp only [g, hadj, show s((i, k), (j, l)) ∉ T.edgeSet from
          fun h ↦ hadj (T.mem_edgeSet.mp h), ↓reduceIte, zero_smul]
  rw [ResistorNetwork.laplacianMatrix_eq_sum_rankOnePair, hdouble, ← htwo, castUpdate_def,
    show (∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset, g e) = ∑ e, g e from
      sum_edgeFinset_top_eq_univ g hdiag, two_smul, ← two_smul ℝ, smul_smul]; norm_num

/-- Every realization `castUpdate a T` (`1 ≤ ρ`, `a > 0`) is symmetric positive semidefinite. -/
theorem posSemidef_castUpdate {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (T : SimpleGraph (AuxVertex d ρ)) :
    (castUpdate a T).PosSemidef := by
  rw [← laplacianMatrix_castUpdateNetwork hρ ha T]
  exact (castUpdateNetwork a T).posSemidef_laplacianMatrix

/-- For `1 ≤ ρ` and `a > 0`, two terminals `i, j : Fin d` are adjacent in
`(castUpdateNetwork a T).supportGraph` if and only if `i ≠ j` and `T` contains at least one
cross-block edge between `(i, k)` and `(j, l)`. -/
theorem castUpdateNetwork_supportGraph_adj {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (T : SimpleGraph (AuxVertex d ρ)) (i j : Fin d) :
    (castUpdateNetwork a T).supportGraph.Adj i j ↔
      i ≠ j ∧ ∃ k l : Fin ρ, T.Adj (i, k) (j, l) := by
  rw [ResistorNetwork.supportGraph_adj]; by_cases hij : i = j
  · subst hij; simp [ResistorNetwork.conductance_self]
  · rw [castUpdateNetwork_conductance_of_ne hρ ha T hij]
    let wkl (k l : Fin ρ) := auxConductance a (i, k) * auxConductance a (j, l) /
      (auxConductance a (i, k) + auxConductance a (j, l))
    have hw_pos : ∀ k l : Fin ρ, 0 < wkl k l := fun _ _ ↦
      div_pos (mul_pos (auxConductance_pos hρ ha _) (auxConductance_pos hρ ha _))
        (add_pos (auxConductance_pos hρ ha _) (auxConductance_pos hρ ha _))
    refine ⟨fun hpos ↦ ⟨hij, ?_⟩, fun ⟨_, k₀, l₀, hadj₀⟩ ↦ ?_⟩
    · by_contra hnone; push Not at hnone
      linarith [show (∑ k : Fin ρ, ∑ l : Fin ρ,
          @ite ℝ (T.Adj (i, k) (j, l)) (Classical.propDecidable _) (wkl k l) 0) = 0 from
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hnone k l]]
    · have hnn : ∀ k l : Fin ρ,
          0 ≤ @ite ℝ (T.Adj (i, k) (j, l)) (Classical.propDecidable _) (wkl k l) 0 := fun k l ↦ by
        by_cases h : T.Adj (i, k) (j, l) <;> simp only [h, ↓reduceIte, (hw_pos k l).le, le_refl]
      have h1 : wkl k₀ l₀ ≤ ∑ l : Fin ρ,
          @ite ℝ (T.Adj (i, k₀) (j, l)) (Classical.propDecidable _) (wkl k₀ l) 0 := by
        simpa only [hadj₀, ↓reduceIte] using
          Finset.single_le_sum (fun l _ ↦ hnn k₀ l) (Finset.mem_univ l₀)
      exact lt_of_lt_of_le (hw_pos k₀ l₀) (h1.trans <|
        Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hnn k l) (Finset.mem_univ k₀))

/-- Support-graph sparsity bound: for `1 ≤ ρ`, `a > 0`, and every spanning tree `T` of the expanded
Schur clique on `AuxVertex d ρ`, the terminal support graph `(castUpdateNetwork a T).supportGraph`
has at most `ρ * d - 1` edges. -/
theorem card_edgeFinset_supportGraph_castUpdateNetwork_le {d ρ : ℕ} (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) {T : SimpleGraph (AuxVertex d ρ)}
    [Fintype (castUpdateNetwork a T).supportGraph.edgeSet]
    (hT : T ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).spanningTrees) :
    (castUpdateNetwork a T).supportGraph.edgeFinset.card ≤ ρ * d - 1 := by
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  have hsub : (castUpdateNetwork a T).supportGraph.edgeFinset ⊆
      T.edgeFinset.image (Sym2.map auxTerminal) := fun e he ↦ by
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : (castUpdateNetwork a T).supportGraph.Adj i j := by
        rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      obtain ⟨_, k, l, hTadj⟩ := (castUpdateNetwork_supportGraph_adj hρ ha T i j).mp hadj
      exact Finset.mem_image.mpr ⟨s((i, k), (j, l)),
        T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr hTadj), by
          change s(auxTerminal (i, k), auxTerminal (j, l)) = s(i, j)
          rw [auxTerminal_mk, auxTerminal_mk]⟩
  have htree : T.IsTree := (SimpleGraph.mem_spanningTrees_iff.mp hT).2
  have hcardT : T.edgeFinset.card + 1 = d * ρ := by
    have hc := htree.card_edgeFinset
    rwa [show Fintype.card (AuxVertex d ρ) = d * ρ from by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]] at hc
  have hle : (castUpdateNetwork a T).supportGraph.edgeFinset.card ≤ T.edgeFinset.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcomm : d * ρ = ρ * d := Nat.mul_comm d ρ
  omega

private lemma reachable_supportGraph_of_reachable_aux {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) {T : SimpleGraph (AuxVertex d ρ)} {p q : AuxVertex d ρ}
    (hpq : T.Reachable p q) : (castUpdateNetwork a T).supportGraph.Reachable p.1 q.1 := by
  obtain ⟨w⟩ := hpq; induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons u v _ huv _ ih =>
    by_cases huv1 : u.1 = v.1
    · rw [huv1]; exact ih
    · exact ((castUpdateNetwork_supportGraph_adj hρ ha T u.1 v.1).mpr
        ⟨huv1, u.2, v.2, huv⟩).reachable.trans ih

/-- Connected local support of `CAST-ρ`: for `1 ≤ d`, `1 ≤ ρ`, `a > 0`, and every spanning tree `T`
of the expanded Schur clique, `castUpdateNetwork a T` is connected on `Fin d`. -/
theorem connected_castUpdateNetwork {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) {T : SimpleGraph (AuxVertex d ρ)}
    (hT : T ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).spanningTrees) :
    (castUpdateNetwork a T).Connected := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩; let k₀ : Fin ρ := ⟨0, by omega⟩
  rw [ResistorNetwork.connected_iff]
  exact SimpleGraph.Connected.mk fun i j ↦ reachable_supportGraph_of_reachable_aux hρ ha
    ((SimpleGraph.mem_spanningTrees_iff.mp hT).2.connected.preconnected (i, k₀) (j, k₀))

/-- When `ρ = 1` and `a > 0`, for every spanning tree `T` of `(⊤ : SimpleGraph (AuxVertex d 1))`,
`(castUpdateNetwork a T).supportGraph` is itself a tree on `Fin d`. -/
theorem isTree_supportGraph_castUpdateNetwork_one {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) {T : SimpleGraph (AuxVertex d 1)}
    (hT : T ∈ (⊤ : SimpleGraph (AuxVertex d 1)).spanningTrees) :
    (castUpdateNetwork a T).supportGraph.IsTree := by
  let iso : T ≃g (castUpdateNetwork a T).supportGraph :=
    { toFun := fun p ↦ p.1, invFun := fun i ↦ (i, 0)
      left_inv := fun ⟨_, k⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 k), right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {p q} ↦ by
        rcases p with ⟨i, k⟩; rcases q with ⟨j, l⟩
        rw [Equiv.coe_fn_mk, castUpdateNetwork_supportGraph_adj le_rfl ha T i j]
        refine ⟨fun ⟨_, k', l', hadj⟩ ↦ ?_, fun hadj ↦ ⟨?_, k, l, hadj⟩⟩
        · rwa [Subsingleton.elim k k', Subsingleton.elim l l']
        · rintro rfl; exact hadj.ne (Prod.ext rfl (Subsingleton.elim k l)) }
  exact iso.isTree_iff.mp (SimpleGraph.mem_spanningTrees_iff.mp hT).2

/-- Local nullspace characterization for `CAST-ρ`: for `1 ≤ d`, `1 ≤ ρ`, `a > 0`, and every
spanning tree `T` of the expanded Schur clique, `(castUpdate a T).mulVec x = 0` holds if and only
if `x` is constant on `Fin d`. -/
theorem ker_castUpdate_iff_const {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) {T : SimpleGraph (AuxVertex d ρ)}
    (hT : T ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).spanningTrees) (x : Fin d → ℝ) :
    (castUpdate a T).mulVec x = 0 ↔ ∃ c : ℝ, x = Function.const (Fin d) c := by
  rw [← laplacianMatrix_castUpdateNetwork hρ ha T,
    ResistorNetwork.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected
      (connected_castUpdateNetwork hd hρ ha hT) x]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, funext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun i ↦ congrFun hc i⟩⟩

/-- Local rank of `CAST-ρ`: for `1 ≤ d`, `1 ≤ ρ`, `a > 0`, and every spanning tree `T` of the
expanded Schur clique, `(castUpdate a T).rank = d - 1`. -/
theorem rank_castUpdate_eq_sub_one {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) {T : SimpleGraph (AuxVertex d ρ)}
    (hT : T ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).spanningTrees) :
    (castUpdate a T).rank = d - 1 := by
  rw [← laplacianMatrix_castUpdateNetwork hρ ha T,
    ResistorNetwork.rank_laplacianMatrix_of_connected (connected_castUpdateNetwork hd hρ ha hT),
    Fintype.card_fin]

end ConnectedAndRank

/-! ### 4. Concrete `d = 3, ρ = 2` Cyclic-Support Witness -/

section NonTreeWitness

private def auxSixEquiv : Fin 6 ≃ AuxVertex 3 2 where
  toFun | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (2, 0) | 4 => (2, 1) | 5 => (0, 1)
  invFun | (0, 0) => 0 | (1, 0) => 1 | (1, 1) => 2 | (2, 0) => 3 | (2, 1) => 4 | (0, 1) => 5
  left_inv x := by fin_cases x <;> rfl
  right_inv p := by rcases p with ⟨i, k⟩; fin_cases i <;> fin_cases k <;> rfl

/-- Explicit 6-vertex path spanning tree `(0,0)—(1,0)—(1,1)—(2,0)—(2,1)—(0,1)` on `AuxVertex 3 2`
whose terminal contraction is the complete triangle `⊤` on `Fin 3`. -/
def castCycleWitnessTree : SimpleGraph (AuxVertex 3 2) where
  Adj p q := (auxSixEquiv.symm p).val + 1 = (auxSixEquiv.symm q).val ∨
    (auxSixEquiv.symm q).val + 1 = (auxSixEquiv.symm p).val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

/-- For `d = 3, ρ = 2` and any `a > 0`, `castCycleWitnessTree` is a spanning tree on `AuxVertex 3 2`
whose contracted terminal support graph equals `⊤ : SimpleGraph (Fin 3)` (connected yet not a tree).
-/
theorem castCycleWitnessTree_not_isTree {a : Fin 3 → ℝ} (ha : ∀ i : Fin 3, 0 < a i) :
    castCycleWitnessTree ∈ (⊤ : SimpleGraph (AuxVertex 3 2)).spanningTrees ∧
      (castUpdateNetwork a castCycleWitnessTree).supportGraph = (⊤ : SimpleGraph (Fin 3)) ∧
      (castUpdateNetwork a castCycleWitnessTree).Connected ∧
      ¬ (castUpdateNetwork a castCycleWitnessTree).supportGraph.IsTree := by
  let _ : DecidableRel castCycleWitnessTree.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))
  have hreach0 : ∀ m : Fin 6, castCycleWitnessTree.Reachable (auxSixEquiv 0) (auxSixEquiv m) := by
    rintro ⟨m, hm⟩; induction m with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      have hk : k < 6 := by omega
      have hadj : castCycleWitnessTree.Adj (auxSixEquiv ⟨k, hk⟩) (auxSixEquiv ⟨k + 1, hm⟩) := by
        change (auxSixEquiv.symm (auxSixEquiv ⟨k, hk⟩)).val + 1 =
            (auxSixEquiv.symm (auxSixEquiv ⟨k + 1, hm⟩)).val ∨ _
        simp only [Equiv.symm_apply_apply, true_or]
      exact (ih hk).trans hadj.reachable
  have hconn : castCycleWitnessTree.Connected := SimpleGraph.Connected.mk fun p q ↦ by
    have hp := hreach0 (auxSixEquiv.symm p); have hq := hreach0 (auxSixEquiv.symm q)
    rw [Equiv.apply_symm_apply] at hp hq; exact hp.symm.trans hq
  have hcard_e : Nat.card castCycleWitnessTree.edgeSet + 1 = Nat.card (AuxVertex 3 2) := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card',
      show castCycleWitnessTree.edgeSet.toFinset = castCycleWitnessTree.edgeFinset by ext; simp,
      Nat.card_eq_fintype_card]; decide
  have hmem : castCycleWitnessTree ∈ (⊤ : SimpleGraph (AuxVertex 3 2)).spanningTrees :=
    SimpleGraph.mem_spanningTrees_iff.mpr
      ⟨le_top, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_e⟩⟩
  have hsupp : (castUpdateNetwork a castCycleWitnessTree).supportGraph =
      (⊤ : SimpleGraph (Fin 3)) := by
    ext i j; rw [castUpdateNetwork_supportGraph_adj (by decide) ha castCycleWitnessTree i j,
      SimpleGraph.top_adj]; fin_cases i <;> fin_cases j <;> decide
  refine ⟨hmem, hsupp, connected_castUpdateNetwork (by decide) (by decide) ha hmem, ?_⟩
  rw [hsupp]; intro htree; have hcard3 := htree.card_edgeFinset
  have hedge_top : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [hedge_top, Fintype.card_fin] at hcard3; omega

end NonTreeWitness

end Papers.arxiv_2609_09255

end
