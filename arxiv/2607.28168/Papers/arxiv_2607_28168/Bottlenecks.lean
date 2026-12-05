module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "On Leader Selection for
   Strong Structural Controllability in Matrix-Weighted Networks", arXiv:2607.28168,
   https://arxiv.org/abs/2607.28168. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28168.Defs
public import PaperLib.Optimization.Control.Controllability.Hautus
public import Mathlib.Basic.Real.Basic

/-!
# Structural Bottlenecks, Counterexamples, and Spectral PBH Criteria

This module formalizes Section III.A, Section III.B, and Section IV of Lanhao Zhao,
*On Leader Selection for Strong Structural Controllability in Matrix-Weighted Networks*
(`arXiv:2607.28168`):

* **Section III.A (Generalized Equitable Partitions & Invariant Subspace Trapping)**:
  `IsGenEquitablePartition` (`eq:ep_def`), its equivalence with summing over in-neighbors
  `c₂ ∩ G.inNeighbors r`, the quotient state evolution matrix `quotientStateMatrix`, the algebraic
  intertwining identity `stateMatrix_mul_characteristicMatrix` (`eq:quotient`), and invariant
  subspace trapping (`invariant_subspace_trapping`, `controllableDim_le_of_isGenEquitablePartition`,
  `sscsDim_le_of_isGenEquitablePartition`, and cell-constant symmetric-input invariance).
* **Section III.B (Layer-Specific Reachability: Counterexample & Sharp Repairs)**:
  the explicit counterexample `exists_unreachable_layer_yet_full_sscs` demonstrating that under
  nontrivial internal dynamics $A$, a node unreachable in a single basis layer $G_m$ (with an
  unseeded `SSC-m`) need not prevent full strong structural controllability across all
  same-layer-support realizations, together with the two sharp repairs:
  1. `union_digraph_reachable_of_controllable`: controllability for arbitrary $A$ forces every
     vertex to be reachable from `leaders` in the union support digraph `G.supportDigraph` (and
     every structural source component of `G.supportDigraph` to intersect `leaders`).
  2. `basis_disconnection_trapping_of_scalar_dynamics` and
     `strict_reachability_condition_of_scalar_dynamics`: under scalar internal dynamics
     $A = c I_d$ where basis layers decouple across coordinates, any vertex unreachable in a
     coordinate layer $G_m$ (or any unseeded `SSC-m`) strictly traps the controllable dimension
     below $nd$.
* **Section IV (Structural Dilation Immunity: Counterexample & Sharp PBH Criterion)**:
  the explicit counterexample `exists_phase1_phase2_yet_not_sscs` showing that Phase I layer-root
  coverage, singleton-cell separation ($|\pi| = n$), and nonzero diagonal blocks $A - d_i \neq 0$
  do not suffice for full SSC when $A - d_i$ has rank deficiency, paired with the sharp PBH
  eigenvector characterization `isStronglyStructurallyControllable_iff_pbh`.

## Main declarations

* `Papers.arxiv_2607_28168.IsGenEquitablePartition`,
  `Papers.arxiv_2607_28168.isGenEquitablePartition_iff_inNeighbors`,
  `Papers.arxiv_2607_28168.quotientStateMatrix`,
  `Papers.arxiv_2607_28168.stateMatrix_mul_characteristicMatrix`,
  `Papers.arxiv_2607_28168.invariant_subspace_trapping`,
  `Papers.arxiv_2607_28168.controllableDim_le_of_isGenEquitablePartition`,
  `Papers.arxiv_2607_28168.sscsDim_le_of_isGenEquitablePartition`.
* `Papers.arxiv_2607_28168.exists_unreachable_layer_yet_full_sscs`,
  `Papers.arxiv_2607_28168.union_digraph_reachable_of_controllable`,
  `Papers.arxiv_2607_28168.basis_disconnection_trapping_of_scalar_dynamics`,
  `Papers.arxiv_2607_28168.strict_reachability_condition_of_scalar_dynamics`,
  `Papers.arxiv_2607_28168.phase1RootSet`,
  `Papers.arxiv_2607_28168.phase1RootSet_intersects_ssc`.
* `Papers.arxiv_2607_28168.exists_phase1_phase2_yet_not_sscs`,
  `Papers.arxiv_2607_28168.isControllable_stateMatrix_iff_pbh`,
  `Papers.arxiv_2607_28168.isStronglyStructurallyControllable_iff_pbh`.

## Source correspondence

Corresponds to `0730ldzxz.tex` (`arXiv:2607.28168`), Section III.A
(Definition 1, `eq:ep_def`, Lemma 1, `eq:quotient`), Section III.B (Lemma 2, Definition 2,
Theorem 1), and Section IV (Theorem 5).

## Formalization Notes

* Lemma 2 and Theorem 1 (`arXiv:2607.28168`, Section III.B) omit the coordinate-decoupling /
  scalar internal dynamics assumption; `exists_unreachable_layer_yet_full_sscs` provides a
  counterexample for general $A$, and `union_digraph_reachable_of_controllable` /
  `strict_reachability_condition_of_scalar_dynamics` formalize the sharp repairs.
* Theorem 5 (`arXiv:2607.28168`, Section IV) claims that $A - d_i \neq 0$ together with Phase I
  and Phase II guarantees full SSC, overlooking rank deficiency of $A - d_i$;
  `exists_phase1_phase2_yet_not_sscs` provides a counterexample, and
  `isStronglyStructurallyControllable_iff_pbh` gives the sharp PBH spectral characterization.
-/

public section

namespace Papers.arxiv_2607_28168

open Matrix

/-! ### Section III.A: Generalized Equitable Partitions and Invariant Subspace Trapping -/

section EquitablePartition

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- A partition `π` of `V` is a generalized equitable partition (`eq:ep_def`) for a matrix-weighted
network `G` if for every pair of cells `c₁, c₂ ∈ π.parts` and any two vertices `r, s ∈ c₁`, their
aggregate incoming interaction blocks from `c₂` coincide:
$\sum_{t \in c_2} \mathcal{A}_{rt} = \sum_{t \in c_2} \mathcal{A}_{st}$. -/
@[expose] def IsGenEquitablePartition (G : MatrixWeightedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ c₁ ∈ π.parts, ∀ c₂ ∈ π.parts, ∀ r ∈ c₁, ∀ s ∈ c₁,
    ∑ t ∈ c₂, G.weight r t = ∑ t ∈ c₂, G.weight s t

/-- Definitional unfolding of `IsGenEquitablePartition`. -/
theorem isGenEquitablePartition_def (G : MatrixWeightedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsGenEquitablePartition G π =
      ∀ c₁ ∈ π.parts, ∀ c₂ ∈ π.parts, ∀ r ∈ c₁, ∀ s ∈ c₁,
        ∑ t ∈ c₂, G.weight r t = ∑ t ∈ c₂, G.weight s t :=
  rfl

/-- Restricting the weight sum over a vertex subset `c` to `c ∩ G.inNeighbors r` does not change
its value since `G.weight r t = 0` outside `G.inNeighbors r`. -/
theorem sum_weight_inter_inNeighbors_eq_sum_weight (G : MatrixWeightedGraph V d)
    (c : Finset V) (r : V) :
    ∑ t ∈ c ∩ G.inNeighbors r, G.weight r t = ∑ t ∈ c, G.weight r t := by
  have hfilter : c ∩ G.inNeighbors r = c.filter fun t ↦ G.weight r t ≠ 0 := by
    ext t
    simp [Finset.mem_inter, G.mem_inNeighbors_iff]
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : G.weight r t = 0 <;> simp [h]

/-- Equivalence of `IsGenEquitablePartition` with the in-neighbor form (`eq:ep_def`):
$\sum_{t \in V_j \cap N_r} \mathcal{A}_{rt} = \sum_{t \in V_j \cap N_s} \mathcal{A}_{st}$. -/
theorem isGenEquitablePartition_iff_inNeighbors (G : MatrixWeightedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsGenEquitablePartition G π ↔
      ∀ c₁ ∈ π.parts, ∀ c₂ ∈ π.parts, ∀ r ∈ c₁, ∀ s ∈ c₁,
        ∑ t ∈ c₂ ∩ G.inNeighbors r, G.weight r t =
          ∑ t ∈ c₂ ∩ G.inNeighbors s, G.weight s t := by
  simp_rw [isGenEquitablePartition_def, sum_weight_inter_inNeighbors_eq_sum_weight]

private noncomputable def cellRep (π : Finpartition (Finset.univ : Finset V)) (c : π.parts) : V :=
  (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot c.2)).choose

private lemma cellRep_mem (π : Finpartition (Finset.univ : Finset V)) (c : π.parts) :
    cellRep π c ∈ c.1 :=
  (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot c.2)).choose_spec

private lemma exists_unique_part (π : Finpartition (Finset.univ : Finset V)) (r : V) :
    ∃ c : π.parts, r ∈ c.1 ∧ ∀ c' : π.parts, r ∈ c'.1 → c' = c := by
  have hr : r ∈ π.parts.sup id := by
    rw [π.sup_parts]
    exact Finset.mem_univ r
  obtain ⟨c, hc, hrc⟩ := Finset.mem_sup.mp hr
  refine ⟨⟨c, hc⟩, hrc, fun c' hrc' ↦ ?_⟩
  by_contra hne
  have hdisj := π.disjoint c'.2 hc (Subtype.coe_ne_coe.mpr hne)
  exact Finset.disjoint_left.mp hdisj hrc' hrc

/-- The quotient state evolution matrix $\bar{L}_\pi \in \mathbb{R}^{kd \times kd}$ induced by a
partition `π` of `V`, with off-diagonal blocks $C_{ij} = \sum_{t \in V_j} \mathcal{A}_{r_i t}$
and diagonal blocks $\tilde{C}_{ii} = A - \sum_{m \neq i} C_{im}$. -/
@[expose] noncomputable def quotientStateMatrix (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (π : Finpartition (Finset.univ : Finset V)) :
    Matrix (π.parts × Fin d) (π.parts × Fin d) ℝ :=
  Matrix.of fun p q ↦
    let r : V := (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot p.1.2)).choose
    if p.1 = q.1 then
      (A - ∑ c_m ∈ π.parts.erase p.1.1, ∑ t ∈ c_m, G.weight r t) p.2 q.2
    else
      (∑ t ∈ q.1.1, G.weight r t) p.2 q.2

/-- Definitional unfolding of `quotientStateMatrix`. -/
theorem quotientStateMatrix_def (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (π : Finpartition (Finset.univ : Finset V)) :
    quotientStateMatrix A G π =
      Matrix.of fun p q ↦
        let r : V := (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot p.1.2)).choose
        if p.1 = q.1 then
          (A - ∑ c_m ∈ π.parts.erase p.1.1, ∑ t ∈ c_m, G.weight r t) p.2 q.2
        else
          (∑ t ∈ q.1.1, G.weight r t) p.2 q.2 :=
  rfl

/-- Entrywise evaluation of `quotientStateMatrix`. -/
@[simp]
theorem quotientStateMatrix_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (G : MatrixWeightedGraph V d) (π : Finpartition (Finset.univ : Finset V))
    (p q : π.parts × Fin d) :
    quotientStateMatrix A G π p q =
      let r : V := (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot p.1.2)).choose
      if p.1 = q.1 then
        (A - ∑ c_m ∈ π.parts.erase p.1.1, ∑ t ∈ c_m, G.weight r t) p.2 q.2
      else
        (∑ t ∈ q.1.1, G.weight r t) p.2 q.2 :=
  rfl

/-- **Quotient Intertwining Identity (`eq:quotient`)**: if `π` is a generalized equitable partition
for `G`, then $\bar{L} P_\pi = P_\pi \bar{L}_\pi$. -/
theorem stateMatrix_mul_characteristicMatrix {A : Matrix (Fin d) (Fin d) ℝ}
    {G : MatrixWeightedGraph V d} {π : Finpartition (Finset.univ : Finset V)}
    (hep : IsGenEquitablePartition G π) :
    G.stateMatrix A * characteristicMatrix π =
      characteristicMatrix π * quotientStateMatrix A G π := by
  ext ⟨r, α⟩ ⟨c_j, β⟩
  obtain ⟨c_i, hr_i, huniq⟩ := exists_unique_part π r
  have hlhs :
      ((G.stateMatrix A * characteristicMatrix π : Matrix _ _ ℝ) (r, α) (c_j, β)) =
        ∑ s ∈ c_j.1, G.stateMatrix A (r, α) (s, β) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, characteristicMatrix_apply, mul_ite,
      mul_one, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ c_j.1)
      (fun s _ hs ↦ Finset.sum_eq_zero fun γ _ ↦ by simp [hs])]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.sum_eq_single β (fun γ _ hne ↦ by simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [hs]
  have hrhs :
      ((characteristicMatrix π * quotientStateMatrix A G π : Matrix _ _ ℝ) (r, α) (c_j, β)) =
        quotientStateMatrix A G π (c_i, α) (c_j, β) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, characteristicMatrix_apply, ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum_eq_single c_i
      (fun c _ hne ↦ Finset.sum_eq_zero fun γ _ ↦ by
        have hnot : ¬ (r ∈ c.1 ∧ α = γ) := fun h ↦ hne (huniq c h.1)
        simp [hnot])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single α (fun γ _ hne ↦ by simp [hne.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [hr_i]
  rw [hlhs, hrhs]
  set r₀ : V := (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot c_i.2)).choose
  have hr₀_i : r₀ ∈ c_i.1 :=
    (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot c_i.2)).choose_spec
  by_cases hcij : c_i = c_j
  · subst hcij
    simp only [quotientStateMatrix_apply, ↓reduceIte]
    have hsplit : ∑ s ∈ c_i.1, G.stateMatrix A (r, α) (s, β) =
        (A - G.blockInDegree r) α β + ∑ s ∈ c_i.1, G.weight r s α β := by
      rw [← Finset.add_sum_erase c_i.1 _ hr_i]
      simp only [MatrixWeightedGraph.stateMatrix_apply, ↓reduceIte]
      congr 1
      have hself : G.weight r r α β = 0 := by simp
      rw [← Finset.add_sum_erase c_i.1 (fun s ↦ G.weight r s α β) hr_i, hself, zero_add]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
      simp [hrs]
    have hdeg : G.blockInDegree r =
        (∑ s ∈ c_i.1, G.weight r s) + ∑ c_m ∈ π.parts.erase c_i.1, ∑ s ∈ c_m, G.weight r s := by
      calc
        G.blockInDegree r = ∑ j ∈ π.parts.sup id, G.weight r j := by
          rw [MatrixWeightedGraph.blockInDegree_def, π.sup_parts]
        _ = ∑ c_m ∈ π.parts, ∑ s ∈ c_m, G.weight r s := by
          have hbi : π.parts.sup id = π.parts.biUnion id := by
            ext x
            simp
          rw [hbi, Finset.sum_biUnion π.disjoint]
          rfl
        _ = (∑ s ∈ c_i.1, G.weight r s) + ∑ c_m ∈ π.parts.erase c_i.1, ∑ s ∈ c_m, G.weight r s :=
          (Finset.add_sum_erase π.parts _ c_i.2).symm
    have hcongr : ∑ c_m ∈ π.parts.erase c_i.1, ∑ s ∈ c_m, G.weight r s =
        ∑ c_m ∈ π.parts.erase c_i.1, ∑ s ∈ c_m, G.weight r₀ s :=
      Finset.sum_congr rfl fun c_m hc_m ↦
        hep c_i.1 c_i.2 c_m (Finset.mem_of_mem_erase hc_m) r hr_i r₀ hr₀_i
    rw [hsplit, hdeg, hcongr]
    change A α β - ((∑ s ∈ c_i.1, G.weight r s) +
        ∑ c_m ∈ π.parts.erase c_i.1, ∑ s ∈ c_m, G.weight r₀ s) α β +
      ∑ s ∈ c_i.1, G.weight r s α β =
      A α β - (∑ c_m ∈ π.parts.erase c_i.1, ∑ s ∈ c_m, G.weight r₀ s) α β
    simp only [Matrix.add_apply, Matrix.sum_apply]
    ring
  · simp only [quotientStateMatrix_apply, hcij, ↓reduceIte]
    have hdisj := π.disjoint c_i.2 c_j.2 (Subtype.coe_ne_coe.mpr hcij)
    have hsum : ∑ s ∈ c_j.1, G.stateMatrix A (r, α) (s, β) = (∑ s ∈ c_j.1, G.weight r s) α β := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hrs : r ≠ s := fun heq ↦ Finset.disjoint_left.mp hdisj hr_i (heq ▸ hs)
      simp [MatrixWeightedGraph.stateMatrix_apply, hrs]
    rw [hsum, hep c_i.1 c_i.2 c_j.1 c_j.2 r hr_i r₀ hr₀_i]

/-- Any state vector `y : V × Fin d → ℝ` that is constant on every cell of `π` lies in the range
of the characteristic matrix `characteristicMatrix π`. -/
theorem mem_range_characteristicMatrix_of_cellConstant
    {π : Finpartition (Finset.univ : Finset V)} {y : V × Fin d → ℝ}
    (hy : ∀ c ∈ π.parts, ∀ r ∈ c, ∀ s ∈ c, ∀ α : Fin d, y (r, α) = y (s, α)) :
    y ∈ LinearMap.range (characteristicMatrix (d := d) π).mulVecLin := by
  refine ⟨fun q ↦ y (cellRep π q.1, q.2), ?_⟩
  ext ⟨r, α⟩
  obtain ⟨c_i, hr_i, huniq⟩ := exists_unique_part π r
  simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    characteristicMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c_i
    (fun c _ hne ↦ Finset.sum_eq_zero fun γ _ ↦ by
      have hnot : ¬ (r ∈ c.1 ∧ α = γ) := fun h ↦ hne (huniq c h.1)
      simp [hnot])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  rw [Finset.sum_eq_single α (fun γ _ hne ↦ by simp [hne.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [hr_i, and_self, ↓reduceIte]
  exact hy c_i.1 c_i.2 (cellRep π c_i) (cellRep_mem π c_i) r hr_i α

/-- Under a generalized equitable partition `π`, the column space of `characteristicMatrix π` is
invariant under all powers `(G.stateMatrix A) ^ k` (`k : ℕ`). -/
theorem pow_stateMatrix_mulVec_mem_range_characteristicMatrix
    {A : Matrix (Fin d) (Fin d) ℝ} {G : MatrixWeightedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hep : IsGenEquitablePartition G π)
    {y : V × Fin d → ℝ}
    (hy : y ∈ LinearMap.range (characteristicMatrix (d := d) π).mulVecLin) (k : ℕ) :
    (G.stateMatrix A) ^ k *ᵥ y ∈
      LinearMap.range (characteristicMatrix (d := d) π).mulVecLin := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    have hz' : characteristicMatrix π *ᵥ z = (G.stateMatrix A) ^ k *ᵥ y := hz
    refine ⟨quotientStateMatrix A G π *ᵥ z, ?_⟩
    change characteristicMatrix π *ᵥ (quotientStateMatrix A G π *ᵥ z) =
      (G.stateMatrix A) ^ (k + 1) *ᵥ y
    rw [Matrix.mulVec_mulVec, ← stateMatrix_mul_characteristicMatrix hep,
      ← Matrix.mulVec_mulVec, hz', Matrix.mulVec_mulVec, ← pow_succ']

/-- **Invariant Subspace Trapping (General Symmetric-Input Form, Lemma 1)**: if `π` is a
generalized equitable partition for `G` and every column of an input matrix `B` is constant on
each cell of `π`, then the controllable subspace of `(G.stateMatrix A, B)` is contained in
$\mathrm{im}(P_\pi)$. -/
theorem invariant_subspace_trapping_of_cellConstant {m : Type*} [Fintype m]
    {A : Matrix (Fin d) (Fin d) ℝ} {G : MatrixWeightedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hep : IsGenEquitablePartition G π)
    {B : Matrix (V × Fin d) m ℝ}
    (hB : ∀ (j : m) (c : Finset V), c ∈ π.parts → ∀ r ∈ c, ∀ s ∈ c, ∀ α : Fin d,
      B (r, α) j = B (s, α) j) :
    Matrix.controllabilitySubspace (G.stateMatrix A) B ≤
      LinearMap.range (characteristicMatrix (d := d) π).mulVecLin := by
  rw [Matrix.controllabilitySubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_
  rintro _ ⟨u, rfl⟩
  rw [mulVecLin_apply, ← Matrix.mulVec_mulVec]
  refine pow_stateMatrix_mulVec_mem_range_characteristicMatrix hep ?_ k
  refine mem_range_characteristicMatrix_of_cellConstant fun c hc r hr s hs α ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB j c hc r hr s hs α]

/-- **Invariant Subspace Trapping (Lemma 1)**: if `π` is a generalized equitable partition for `G`
and every leader belongs to a trivial cell of `π`, then
$\mathcal{W}_w \subseteq \mathrm{im}(P_\pi)$. -/
theorem invariant_subspace_trapping {A : Matrix (Fin d) (Fin d) ℝ}
    {G : MatrixWeightedGraph V d} {π : Finpartition (Finset.univ : Finset V)}
    {leaders : Finset V} (hep : IsGenEquitablePartition G π)
    (htriv : ∀ v ∈ leaders, ∀ c ∈ π.parts, v ∈ c → c.card = 1) :
    controllableSubspace A G leaders ≤
      LinearMap.range (characteristicMatrix (d := d) π).mulVecLin := by
  refine invariant_subspace_trapping_of_cellConstant hep fun q c hc r hr s hs α ↦ ?_
  by_cases hrl : r ∈ leaders
  · have hcard : c.card = 1 := htriv r hrl c hc hr
    have hrs : r = s := Finset.card_le_one.mp hcard.le r hr s hs
    subst hrs
    rfl
  · have hsl : s ∉ leaders := by
      intro hsl
      have hcard : c.card = 1 := htriv s hsl c hc hs
      exact hrl ((Finset.card_le_one.mp hcard.le r hr s hs).symm ▸ hsl)
    simp [leaderInputMatrix_apply, hrl, hsl]

/-- **EP Upper Bound on Controllable Dimension (Lemma 1)**: under a generalized equitable partition
`π` with trivial leader cells, $\dim(\mathcal{W}_w) \le |\pi| \cdot d$. -/
theorem controllableDim_le_of_isGenEquitablePartition {A : Matrix (Fin d) (Fin d) ℝ}
    {G : MatrixWeightedGraph V d} {π : Finpartition (Finset.univ : Finset V)}
    {leaders : Finset V} (hep : IsGenEquitablePartition G π)
    (htriv : ∀ v ∈ leaders, ∀ c ∈ π.parts, v ∈ c → c.card = 1) :
    controllableDim A G leaders ≤ π.parts.card * d := by
  calc
    controllableDim A G leaders
        = Module.finrank ℝ (controllableSubspace A G leaders) := rfl
    _ ≤ Module.finrank ℝ (LinearMap.range (characteristicMatrix (d := d) π).mulVecLin) :=
        Submodule.finrank_mono (invariant_subspace_trapping hep htriv)
    _ = (characteristicMatrix (d := d) π).rank := rfl
    _ ≤ π.parts.card * d := rank_characteristicMatrix_le π

/-- **EP Upper Bound on SSCS Dimension (Lemma 1)**: under a generalized equitable partition `π`
with trivial leader cells, $\mathcal{W}' \le |\pi| \cdot d$. -/
theorem sscsDim_le_of_isGenEquitablePartition {A : Matrix (Fin d) (Fin d) ℝ}
    {G : MatrixWeightedGraph V d} {π : Finpartition (Finset.univ : Finset V)}
    {leaders : Finset V} (hep : IsGenEquitablePartition G π)
    (htriv : ∀ v ∈ leaders, ∀ c ∈ π.parts, v ∈ c → c.card = 1) :
    sscsDim A G leaders ≤ π.parts.card * d :=
  (sscsDim_le_self A G leaders).trans (controllableDim_le_of_isGenEquitablePartition hep htriv)

end EquitablePartition

/-! ### Section III.B: Layer-Specific Reachability — Counterexample and Sharp Repairs -/

section LayerReachability

private def basisE11 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def basisE22 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

private def basisTwo (m : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if m = 0 then basisE11 else basisE22

private lemma linearIndependent_basisTwo : LinearIndependent ℝ basisTwo := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  fin_cases m
  · have h00 := congrFun (congrFun hc 0) 0
    simpa [basisTwo, basisE11, basisE22, Fin.sum_univ_two] using h00
  · have h11 := congrFun (congrFun hc 1) 1
    simpa [basisTwo, basisE11, basisE22, Fin.sum_univ_two] using h11

/-- **Counterexample to Lemma 2 / Theorem 1 under General Internal Dynamics**: on $n = 2$ nodes
with $d = 2$ internal states,
$A = \bigl[\begin{smallmatrix} 0 & 0 \\ 1 & 0 \end{smallmatrix}\bigr]$,
orthogonal basis $B_1 = E_{11}$, $B_2 = E_{22}$, edge weight $\mathcal{A}_{21} = B_1$, and leader
set $V_L = \{0\}$, vertex `1` has no directed path from $V_L$ in layer $G_2$ (`layerDigraph w 1`)
and `{1}` is an unseeded `SSC-2`, yet EVERY same-layer-support realization `G'` is completely
controllable ($\dim(\mathcal{W}_{w'}) = 4 = nd$, so the layer-support SSCS dimension equals $4$).
-/
theorem exists_unreachable_layer_yet_full_sscs :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : BasisDecomp 2 (Fin 2))
      (w : Fin 2 → Fin 2 → Fin 2 → ℝ) (G : MatrixWeightedGraph (Fin 2) 2)
      (leaders : Finset (Fin 2)),
      IsLayerDecomp B w G ∧
      (∀ u ∈ leaders, ¬ Relation.ReflTransGen (layerDigraph w 1).Adj u 1) ∧
      IsStructuralSourceComponent (layerDigraph w 1)
        (@Quiver.StronglyConnectedComponent.mk (Fin 2) ⟨(layerDigraph w 1).AdjHom⟩ 1) ∧
      (∀ u ∈ leaders,
        @Quiver.StronglyConnectedComponent.mk (Fin 2) ⟨(layerDigraph w 1).AdjHom⟩ u ≠
          @Quiver.StronglyConnectedComponent.mk (Fin 2) ⟨(layerDigraph w 1).AdjHom⟩ 1) ∧
      (∀ (w' : Fin 2 → Fin 2 → Fin 2 → ℝ) (G' : MatrixWeightedGraph (Fin 2) 2),
        IsLayerDecomp B w' G' → IsSameLayerSupport w' w →
          Matrix.IsControllable (G'.stateMatrix A) (leaderInputMatrix leaders) ∧
            controllableDim A G' leaders = 2 * 2) ∧
      sInf {k : ℕ | ∃ (w' : Fin 2 → Fin 2 → Fin 2 → ℝ)
        (G' : MatrixWeightedGraph (Fin 2) 2),
        IsLayerDecomp B w' G' ∧ IsSameLayerSupport w' w ∧
          controllableDim A G' leaders = k} = 2 * 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let B : BasisDecomp 2 (Fin 2) := ⟨basisTwo, linearIndependent_basisTwo⟩
  let w : Fin 2 → Fin 2 → Fin 2 → ℝ := fun m i j ↦ if m = 0 ∧ i = 1 ∧ j = 0 then 1 else 0
  let G : MatrixWeightedGraph (Fin 2) 2 :=
    { weight := fun i j ↦ if i = 1 ∧ j = 0 then basisE11 else 0
      weight_diag := fun v ↦ by fin_cases v <;> simp }
  let leaders : Finset (Fin 2) := {0}
  have hwG : IsLayerDecomp B w G := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [G, B, w, basisTwo, Fin.sum_univ_two]
  have hlayer1_adj : ∀ a b : Fin 2, ¬ (layerDigraph w 1).Adj a b := by
    intro a b hadj
    simp [layerDigraph_adj, w] at hadj
  have hunreach : ∀ u ∈ leaders, ¬ Relation.ReflTransGen (layerDigraph w 1).Adj u 1 := by
    intro u hu hpath
    have hu0 : u = 0 := Finset.mem_singleton.mp hu
    subst hu0
    cases hpath with
    | tail _ hadj => exact hlayer1_adj _ _ hadj
  have hssc : IsStructuralSourceComponent (layerDigraph w 1)
      (@Quiver.StronglyConnectedComponent.mk (Fin 2) ⟨(layerDigraph w 1).AdjHom⟩ 1) := by
    rw [isStructuralSourceComponent_iff]
    intro u v _ huv
    exact False.elim (hlayer1_adj u v huv)
  have hunseeded : ∀ u ∈ leaders,
      @Quiver.StronglyConnectedComponent.mk (Fin 2) ⟨(layerDigraph w 1).AdjHom⟩ u ≠
        @Quiver.StronglyConnectedComponent.mk (Fin 2) ⟨(layerDigraph w 1).AdjHom⟩ 1 := by
    intro u hu heq
    have hu0 : u = 0 := Finset.mem_singleton.mp hu
    subst hu0
    exact hunreach 0 (Finset.mem_singleton_self 0)
      (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp heq).1
  have hctrl : ∀ (w' : Fin 2 → Fin 2 → Fin 2 → ℝ) (G' : MatrixWeightedGraph (Fin 2) 2),
      IsLayerDecomp B w' G' → IsSameLayerSupport w' w →
        Matrix.IsControllable (G'.stateMatrix A) (leaderInputMatrix leaders) ∧
          controllableDim A G' leaders = 2 * 2 := by
    intro w' G' hw' hsupp
    have hα : w' 0 1 0 ≠ 0 := (hsupp 0 1 0).mpr (by simp [w])
    have hw'_zero : ∀ m i j, ¬ (m = 0 ∧ i = 1 ∧ j = 0) → w' m i j = 0 := by
      intro m i j hnot
      by_contra hne
      have h0 := (hsupp m i j).mp hne
      simp [w, hnot] at h0
    have hG'_10 : G'.weight 1 0 = w' 0 1 0 • basisE11 := by
      rw [hw' 1 0]
      simp [B, basisTwo, hw'_zero]
    have hG'_00 : G'.weight 0 0 = 0 := G'.weight_diag 0
    have hG'_11 : G'.weight 1 1 = 0 := G'.weight_diag 1
    have hG'_01 : G'.weight 0 1 = 0 := by
      rw [hw' 0 1]
      simp [B, basisTwo, hw'_zero]
    have hisCtrl : Matrix.IsControllable (G'.stateMatrix A) (leaderInputMatrix leaders) := by
      rw [Matrix.isControllable_real_iff_pbh]
      intro lam v hv heig hMv
      have hv00 : v (0, 0) = 0 := by
        have h := congrFun hMv (0, 0)
        simpa [leaders, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          leaderInputMatrix_apply] using h
      have hv01 : v (0, 1) = 0 := by
        have h := congrFun hMv (0, 1)
        simpa [leaders, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          leaderInputMatrix_apply] using h
      have hv10 : v (1, 0) = 0 := by
        have h := congrFun heig (0, 0)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.map_apply, Matrix.transpose_apply, MatrixWeightedGraph.stateMatrix_apply,
          MatrixWeightedGraph.blockInDegree_def, hG'_00, hG'_01, hG'_10, hG'_11, hv00, hv01,
          A, basisE11, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Pi.smul_apply] at h
        norm_num at h
        exact h.resolve_left hα
      have hv11 : v (1, 1) = 0 := by
        have h := congrFun heig (1, 0)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.map_apply, Matrix.transpose_apply, MatrixWeightedGraph.stateMatrix_apply,
          MatrixWeightedGraph.blockInDegree_def, hG'_00, hG'_01, hG'_10, hG'_11, hv00, hv01, hv10,
          A, basisE11, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Pi.smul_apply] at h
        norm_num at h
        exact h
      apply hv
      ext ⟨i, α⟩
      fin_cases i <;> fin_cases α <;> simp [hv00, hv01, hv10, hv11]
    refine ⟨hisCtrl, ?_⟩
    have hrank := (Matrix.controllabilityRank_eq_card_iff_isControllable
      (G'.stateMatrix A) (leaderInputMatrix leaders)).mpr hisCtrl
    simpa [controllableDim_def] using hrank
  refine ⟨A, B, w, G, leaders, hwG, hunreach, hssc, hunseeded, hctrl, ?_⟩
  refine le_antisymm ?_ (le_csInf ⟨2 * 2, w, G, hwG, fun _ _ _ ↦ Iff.rfl, (hctrl w G hwG
    (fun _ _ _ ↦ Iff.rfl)).2⟩ ?_)
  · exact Nat.sInf_le ⟨w, G, hwG, fun _ _ _ ↦ Iff.rfl, (hctrl w G hwG (fun _ _ _ ↦ Iff.rfl)).2⟩
  · rintro k ⟨w', G', hw', hsupp, rfl⟩
    exact (hctrl w' G' hw' hsupp).2.ge

/-- **Sharp Repair 1 (Union-Graph Reachability for Arbitrary Internal Dynamics)**: for any
$A \in \mathbb{R}^{d \times d}$ ($d > 0$) and any matrix-weighted network `G`, if
`(G.stateMatrix A, leaderInputMatrix leaders)` is controllable (or strongly structurally
controllable), then every vertex `v : V` is reachable from `leaders` in `G.supportDigraph`, and
every structural source component of `G.supportDigraph` intersects `leaders`. -/
theorem union_digraph_reachable_of_controllable {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ} {G : MatrixWeightedGraph V d}
    {leaders : Finset V}
    (hctrl : Matrix.IsControllable (G.stateMatrix A) (leaderInputMatrix leaders)) :
    (∀ v : V, ∃ u ∈ leaders, Relation.ReflTransGen G.supportDigraph.Adj u v) ∧
      (∀ C : @Quiver.StronglyConnectedComponent V ⟨G.supportDigraph.AdjHom⟩,
        IsStructuralSourceComponent G.supportDigraph C →
        ∃ u ∈ leaders,
          @Quiver.StronglyConnectedComponent.mk V ⟨G.supportDigraph.AdjHom⟩ u = C) := by
  let R : Set V := {v : V | ∃ u ∈ leaders, Relation.ReflTransGen G.supportDigraph.Adj u v}
  let S : Submodule ℝ (V × Fin d → ℝ) :=
    { carrier := {x | ∀ p : V × Fin d, p.1 ∉ R → x p = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy p hp ↦ by simp [hx p hp, hy p hp]
      smul_mem' := fun c _ hx p hp ↦ by simp [hx p hp] }
  have hM : ∀ y : V × Fin d → ℝ, leaderInputMatrix (d := d) leaders *ᵥ y ∈ S := by
    intro y p hp
    have hnotL : p.1 ∉ leaders := fun hL ↦ hp ⟨p.1, hL, .refl⟩
    simp [leaderInputMatrix_mulVec, hnotL]
  have hstep : ∀ x ∈ S, G.stateMatrix A *ᵥ x ∈ S := by
    intro x hx p hp
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    by_cases hjR : j ∈ R
    · have hij : p.1 ≠ j := fun heq ↦ hp (heq ▸ hjR)
      have hadj : ¬ G.supportDigraph.Adj j p.1 := by
        rintro hadj
        obtain ⟨u, huL, hup⟩ := hjR
        exact hp ⟨u, huL, hup.tail hadj⟩
      have hw0 : G.weight p.1 j = 0 := not_not.mp hadj
      simp [MatrixWeightedGraph.stateMatrix_apply, hij, hw0]
    · simp [hx (j, β) hjR]
  have hpow : ∀ (k : ℕ) (y : V × Fin d → ℝ),
      ((G.stateMatrix A) ^ k * leaderInputMatrix (d := d) leaders) *ᵥ y ∈ S := by
    intro k
    induction k with
    | zero =>
      intro y
      simpa using hM y
    | succ k ih =>
      intro y
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact hstep _ (ih y)
  have hsub : controllableSubspace A G leaders ≤ S := by
    rw [controllableSubspace_def, Matrix.controllabilitySubspace_eq_reachableSubmodule,
      Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨y, rfl⟩
    exact hpow k y
  have hreach : ∀ v : V, v ∈ R := by
    intro v
    by_contra hv
    let α₀ : Fin d := ⟨0, hd⟩
    have htop : controllableSubspace A G leaders = ⊤ := by
      rw [controllableSubspace_def, Matrix.controllabilitySubspace_eq_reachableSubmodule]
      exact hctrl
    have hmem : (Pi.single (v, α₀) (1 : ℝ) : V × Fin d → ℝ) ∈ S :=
      hsub (htop ▸ Submodule.mem_top)
    have h0 := hmem (v, α₀) hv
    simp at h0
  refine ⟨hreach, fun C hC ↦ ?_⟩
  obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨G.supportDigraph.AdjHom⟩ C
  obtain ⟨u, huL, huv⟩ := hreach v
  refine ⟨u, huL, ?_⟩
  have hcond : Relation.ReflTransGen G.supportDigraph.condensation.Adj
      (@Quiver.StronglyConnectedComponent.mk V ⟨G.supportDigraph.AdjHom⟩ u)
      (@Quiver.StronglyConnectedComponent.mk V ⟨G.supportDigraph.AdjHom⟩ v) :=
    Digraph.reflTransGen_condensation_iff_le.mpr
      (Digraph.stronglyConnectedComponent_mk_le_mk_iff.mpr huv)
  exact hC.eq_of_reflTransGen hcond

/-- **Sharp Repair 2a (Basis Disconnection Trapping under Scalar Internal Dynamics)**: when
internal dynamics are scalar ($A = c I_d$) and basis layers decompose along coordinate directions
(every `B.basis m'` is diagonal and only layer `m` acts on coordinate `m`), any vertex `v`
unreachable from `leaders` in `layerDigraph w m` strictly bounds `controllableDim` and `sscsDim`
below `Fintype.card V * d`. -/
theorem basis_disconnection_trapping_of_scalar_dynamics
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {B : BasisDecomp d (Fin d)}
    (hB : ∀ (m : Fin d) (α β : Fin d), B.basis m α β ≠ 0 → α = m ∧ β = m)
    {w : Fin d → V → V → ℝ} {G : MatrixWeightedGraph V d} (hw : IsLayerDecomp B w G)
    {c : ℝ} {leaders : Finset V} {m : Fin d} {v : V}
    (hunreach : ∀ u ∈ leaders, ¬ Relation.ReflTransGen (layerDigraph w m).Adj u v) :
    controllableDim (c • (1 : Matrix (Fin d) (Fin d) ℝ)) G leaders < Fintype.card V * d ∧
      sscsDim (c • (1 : Matrix (Fin d) (Fin d) ℝ)) G leaders < Fintype.card V * d := by
  let A : Matrix (Fin d) (Fin d) ℝ := c • (1 : Matrix (Fin d) (Fin d) ℝ)
  let R_m : Set V := {x : V | ∃ u ∈ leaders, Relation.ReflTransGen (layerDigraph w m).Adj u x}
  let S_m : Submodule ℝ (V × Fin d → ℝ) :=
    { carrier := {x | ∀ i : V, i ∉ R_m → x (i, m) = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun r _ hx i hi ↦ by simp [hx i hi] }
  have hM : ∀ y : V × Fin d → ℝ, leaderInputMatrix (d := d) leaders *ᵥ y ∈ S_m := by
    intro y i hi
    have hnotL : i ∉ leaders := fun hL ↦ hi ⟨i, hL, .refl⟩
    simp [leaderInputMatrix_mulVec, hnotL]
  have hstep : ∀ x ∈ S_m, G.stateMatrix A *ᵥ x ∈ S_m := by
    intro x hx i hi
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      by_cases hβm : β = m
      · subst β
        simp [hx i hi]
      · have hA0 : A m β = 0 := by simp [A, Ne.symm hβm]
        have hdeg0 : G.blockInDegree i m β = 0 := by
          rw [MatrixWeightedGraph.blockInDegree_def, Matrix.sum_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hw i k, Matrix.sum_apply]
          refine Finset.sum_eq_zero fun m' _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul]
          by_cases hB0 : B.basis m' m β = 0
          · simp [hB0]
          · have hpair := hB m' m β hB0
            exact False.elim (hβm (hpair.2.trans hpair.1.symm))
        simp [MatrixWeightedGraph.stateMatrix_apply, hA0, hdeg0]
    · by_cases hβm : β = m
      · subst β
        by_cases hjR : j ∈ R_m
        · have hadj : ¬ (layerDigraph w m).Adj j i := by
            rintro hadj
            obtain ⟨u, huL, huj⟩ := hjR
            exact hi ⟨u, huL, huj.tail hadj⟩
          have hw0 : w m i j = 0 := not_not.mp hadj
          have hW0 : G.weight i j m m = 0 := by
            rw [hw i j, Matrix.sum_apply]
            refine Finset.sum_eq_zero fun m' _ ↦ ?_
            simp only [Matrix.smul_apply, smul_eq_mul]
            by_cases hm' : m' = m
            · subst hm'
              simp [hw0]
            · by_cases hB0 : B.basis m' m m = 0
              · simp [hB0]
              · exact False.elim (hm' (hB m' m m hB0).1.symm)
          simp [MatrixWeightedGraph.stateMatrix_apply, hij, hW0]
        · simp [hx j hjR]
      · have hW0 : G.weight i j m β = 0 := by
          rw [hw i j, Matrix.sum_apply]
          refine Finset.sum_eq_zero fun m' _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul]
          by_cases hB0 : B.basis m' m β = 0
          · simp [hB0]
          · have hpair := hB m' m β hB0
            exact False.elim (hβm (hpair.2.trans hpair.1.symm))
        simp [MatrixWeightedGraph.stateMatrix_apply, hij, hW0]
  have hpow : ∀ (k : ℕ) (y : V × Fin d → ℝ),
      ((G.stateMatrix A) ^ k * leaderInputMatrix (d := d) leaders) *ᵥ y ∈ S_m := by
    intro k
    induction k with
    | zero =>
      intro y
      simpa using hM y
    | succ k ih =>
      intro y
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact hstep _ (ih y)
  have hsub : controllableSubspace A G leaders ≤ S_m := by
    rw [controllableSubspace_def, Matrix.controllabilitySubspace_eq_reachableSubmodule,
      Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨y, rfl⟩
    exact hpow k y
  have hne_top : S_m ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single (v, m) (1 : ℝ) : V × Fin d → ℝ) ∈ S_m :=
      htop ▸ Submodule.mem_top
    have hvnot : v ∉ R_m := by
      rintro ⟨u, huL, huv⟩
      exact hunreach u huL huv
    have h0 := hmem v hvnot
    simp at h0
  have hdim_lt : controllableDim A G leaders < Fintype.card V * d := by
    calc
      controllableDim A G leaders
          = Module.finrank ℝ (controllableSubspace A G leaders) := rfl
      _ ≤ Module.finrank ℝ S_m := Submodule.finrank_mono hsub
      _ < Module.finrank ℝ (V × Fin d → ℝ) := Submodule.finrank_lt hne_top
      _ = Fintype.card V * d := by simp [Module.finrank_fintype_fun_eq_card]
  exact ⟨hdim_lt, (sscsDim_le_self A G leaders).trans_lt hdim_lt⟩

/-- **Sharp Repair 2b (Strict Reachability Condition under Scalar Internal Dynamics, Theorem 1)**:
when internal dynamics are scalar ($A = c I_d$) and basis layers decompose along coordinate
directions, if there exists a layer `m` and a structural source component `C` of `layerDigraph w m`
disjoint from `leaders`, then `controllableDim` and `sscsDim` are strictly less than
`Fintype.card V * d`. -/
theorem strict_reachability_condition_of_scalar_dynamics
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {B : BasisDecomp d (Fin d)}
    (hB : ∀ (m : Fin d) (α β : Fin d), B.basis m α β ≠ 0 → α = m ∧ β = m)
    {w : Fin d → V → V → ℝ} {G : MatrixWeightedGraph V d} (hw : IsLayerDecomp B w G)
    {c : ℝ} {leaders : Finset V} {m : Fin d}
    {C : @Quiver.StronglyConnectedComponent V ⟨(layerDigraph w m).AdjHom⟩}
    (hC : IsStructuralSourceComponent (layerDigraph w m) C)
    (hdisj : ∀ u ∈ leaders,
      @Quiver.StronglyConnectedComponent.mk V ⟨(layerDigraph w m).AdjHom⟩ u ≠ C) :
    controllableDim (c • (1 : Matrix (Fin d) (Fin d) ℝ)) G leaders < Fintype.card V * d ∧
      sscsDim (c • (1 : Matrix (Fin d) (Fin d) ℝ)) G leaders < Fintype.card V * d := by
  obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V
    ⟨(layerDigraph w m).AdjHom⟩ C
  refine basis_disconnection_trapping_of_scalar_dynamics (m := m) (v := v) hB hw fun u huL huv ↦ ?_
  have hcond : Relation.ReflTransGen (layerDigraph w m).condensation.Adj
      (@Quiver.StronglyConnectedComponent.mk V ⟨(layerDigraph w m).AdjHom⟩ u)
      (@Quiver.StronglyConnectedComponent.mk V ⟨(layerDigraph w m).AdjHom⟩ v) :=
    Digraph.reflTransGen_condensation_iff_le.mpr
      (Digraph.stronglyConnectedComponent_mk_le_mk_iff.mpr huv)
  exact hdisj u huL (hC.eq_of_reflTransGen hcond)

/-- Phase I root leader set $V_{\mathrm{roots}}$ (Section III.C): selects one maximum-out-degree
representative vertex from every structural source component (`SSC-m`) across all basis layers
`m : ι`. -/
@[expose] noncomputable def phase1RootSet {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (w : ι → V → V → ℝ) : Finset V := by
  classical
  exact Finset.univ.biUnion fun m : ι ↦
    let sccMk : V → @Quiver.StronglyConnectedComponent V ⟨(layerDigraph w m).AdjHom⟩ :=
      @Quiver.StronglyConnectedComponent.mk V ⟨(layerDigraph w m).AdjHom⟩
    let outDeg : V → ℕ := fun v ↦
      (Finset.univ.filter fun u ↦ (layerDigraph w m).Adj v u).card
    ((Finset.univ.image sccMk).filter fun C ↦
      IsStructuralSourceComponent (layerDigraph w m) C).image
      fun C ↦
        have hne : (Finset.univ.filter fun v ↦ sccMk v = C).Nonempty := by
          obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V
            ⟨(layerDigraph w m).AdjHom⟩ C
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
        Classical.choose (Finset.exists_max_image _ outDeg hne)

/-- Definitional unfolding of `phase1RootSet`. -/
theorem phase1RootSet_def {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (w : ι → V → V → ℝ) :
    phase1RootSet w = by
      classical
      exact Finset.univ.biUnion fun m : ι ↦
        let sccMk : V → @Quiver.StronglyConnectedComponent V ⟨(layerDigraph w m).AdjHom⟩ :=
          @Quiver.StronglyConnectedComponent.mk V ⟨(layerDigraph w m).AdjHom⟩
        let outDeg : V → ℕ := fun v ↦
          (Finset.univ.filter fun u ↦ (layerDigraph w m).Adj v u).card
        ((Finset.univ.image sccMk).filter fun C ↦
          IsStructuralSourceComponent (layerDigraph w m) C).image
          fun C ↦
            have hne : (Finset.univ.filter fun v ↦ sccMk v = C).Nonempty := by
              obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V
                ⟨(layerDigraph w m).AdjHom⟩ C
              exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
            Classical.choose (Finset.exists_max_image _ outDeg hne) :=
  rfl

/-- **Phase I Coverage Guarantee (Section III.C)**: `phase1RootSet w` contains at least one
representative vertex from every structural source component `C` of every layer `m : ι`. -/
theorem phase1RootSet_intersects_ssc {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (w : ι → V → V → ℝ) (m : ι)
    (C : @Quiver.StronglyConnectedComponent V ⟨(layerDigraph w m).AdjHom⟩)
    (hC : IsStructuralSourceComponent (layerDigraph w m) C) :
    ∃ u ∈ phase1RootSet w,
      @Quiver.StronglyConnectedComponent.mk V ⟨(layerDigraph w m).AdjHom⟩ u = C := by
  classical
  let sccMk : V → @Quiver.StronglyConnectedComponent V ⟨(layerDigraph w m).AdjHom⟩ :=
    @Quiver.StronglyConnectedComponent.mk V ⟨(layerDigraph w m).AdjHom⟩
  let outDeg : V → ℕ := fun v ↦ (Finset.univ.filter fun u ↦ (layerDigraph w m).Adj v u).card
  obtain ⟨v₀, hv₀⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V
    ⟨(layerDigraph w m).AdjHom⟩ C
  have hne : (Finset.univ.filter fun v ↦ sccMk v = C).Nonempty :=
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  let u := Classical.choose (Finset.exists_max_image _ outDeg hne)
  have hu_mem : u ∈ Finset.univ.filter fun v ↦ sccMk v = C :=
    (Classical.choose_spec (Finset.exists_max_image _ outDeg hne)).1
  refine ⟨u, ?_, (Finset.mem_filter.mp hu_mem).2⟩
  rw [phase1RootSet_def]
  refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, Finset.mem_image.mpr ⟨C, ?_, rfl⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v₀, Finset.mem_univ v₀, hv₀⟩, hC⟩

end LayerReachability

/-! ### Section IV: Structural Dilation Immunity Counterexample and Sharp PBH Criterion -/

section StructuralDilationAndPBH

/-- **Counterexample to Theorem 5 (Structural Dilation Immunity)**: on $n = 2$ nodes with $d = 2$
internal states, $A = \bigl[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr]$,
interaction weight $\mathcal{A}_{21} = E_{11}$, and leader set $V_L = \{0\}$:
* $V_L$ covers every `IsStructuralSourceComponent` in every non-empty layer (Phase I satisfied);
* the discrete partition $\pi = \{\{0\}, \{1\}\}$ is a generalized equitable partition with
  $|\pi| = 2 = n$ trivial cells (Phase II satisfied);
* every diagonal block $A - d_i$ is nonzero;
* yet row $(1, 1)$ of both $\bar{L}$ and $M$ vanishes identically, so
  $\dim(\mathcal{W}_w) \le 3 < 4$ and the system is not strongly structurally controllable. -/
theorem exists_phase1_phase2_yet_not_sscs :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : BasisDecomp 2 (Fin 2))
      (w : Fin 2 → Fin 2 → Fin 2 → ℝ) (G : MatrixWeightedGraph (Fin 2) 2)
      (leaders : Finset (Fin 2)) (π : Finpartition (Finset.univ : Finset (Fin 2))),
      IsLayerDecomp B w G ∧
      (∀ (m : Fin 2)
        (C : @Quiver.StronglyConnectedComponent (Fin 2) ⟨(layerDigraph w m).AdjHom⟩),
        (∃ a b : Fin 2, (layerDigraph w m).Adj a b) →
        IsStructuralSourceComponent (layerDigraph w m) C →
        ∃ u ∈ leaders,
          @Quiver.StronglyConnectedComponent.mk (Fin 2) ⟨(layerDigraph w m).AdjHom⟩ u = C) ∧
      IsGenEquitablePartition G π ∧
      π.parts.card = 2 ∧
      (∀ c ∈ π.parts, c.card = 1) ∧
      (∀ i : Fin 2, A - G.blockInDegree i ≠ 0) ∧
      controllableDim A G leaders ≤ 3 ∧
      controllableDim A G leaders < 4 ∧
      ¬ IsStronglyStructurallyControllable A G leaders := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : BasisDecomp 2 (Fin 2) := ⟨basisTwo, linearIndependent_basisTwo⟩
  let w : Fin 2 → Fin 2 → Fin 2 → ℝ := fun m i j ↦ if m = 0 ∧ i = 1 ∧ j = 0 then 1 else 0
  let G : MatrixWeightedGraph (Fin 2) 2 :=
    { weight := fun i j ↦ if i = 1 ∧ j = 0 then basisE11 else 0
      weight_diag := fun v ↦ by fin_cases v <;> simp }
  let leaders : Finset (Fin 2) := {0}
  let π : Finpartition (Finset.univ : Finset (Fin 2)) :=
    { parts := {{0}, {1}}
      supIndep := by decide
      sup_parts := by decide
      bot_notMem := by decide }
  have hwG : IsLayerDecomp B w G := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [G, B, w, basisTwo, Fin.sum_univ_two]
  have hphase1 : ∀ (m : Fin 2)
      (C : @Quiver.StronglyConnectedComponent (Fin 2) ⟨(layerDigraph w m).AdjHom⟩),
      (∃ a b : Fin 2, (layerDigraph w m).Adj a b) →
      IsStructuralSourceComponent (layerDigraph w m) C →
      ∃ u ∈ leaders,
        @Quiver.StronglyConnectedComponent.mk (Fin 2) ⟨(layerDigraph w m).AdjHom⟩ u = C := by
    intro m C ⟨a, b, hab⟩ hC
    fin_cases m
    · obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective (Fin 2)
        ⟨(layerDigraph w 0).AdjHom⟩ C
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      fin_cases v
      · rfl
      · have h01 : (layerDigraph w 0).Adj 0 1 := by simp [layerDigraph_adj, w]
        exact (isStructuralSourceComponent_iff _ _).mp hC 0 1 rfl h01
    · simp [layerDigraph_adj, w] at hab
  have hparts_triv : ∀ c ∈ π.parts, c.card = 1 := by
    intro c hc
    have hmem : c = {0} ∨ c = {1} := by simpa [π] using hc
    rcases hmem with rfl | rfl <;> simp
  have hep : IsGenEquitablePartition G π := by
    intro c₁ hc₁ c₂ hc₂ r hr s hs
    have hcard : c₁.card = 1 := hparts_triv c₁ hc₁
    have hrs : r = s := Finset.card_le_one.mp hcard.le r hr s hs
    subst hrs
    rfl
  have hparts_card : π.parts.card = 2 := by decide
  have hdiag_ne : ∀ i : Fin 2, A - G.blockInDegree i ≠ 0 := by
    intro i h0
    fin_cases i
    · have h01 := congrFun (congrFun h0 0) 1
      simp [A, G, MatrixWeightedGraph.blockInDegree_def] at h01
    · have h00 := congrFun (congrFun h0 0) 0
      simp [A, G, basisE11, MatrixWeightedGraph.blockInDegree_def] at h00
  have hnot_ctrl : ¬ Matrix.IsControllable (G.stateMatrix A) (leaderInputMatrix leaders) := by
    rw [Matrix.isControllable_real_iff_pbh]
    push Not
    let v : Fin 2 × Fin 2 → ℂ := Pi.single (1, 1) 1
    refine ⟨0, v, ?_, ?_, ?_⟩
    · intro h0
      have h := congrFun h0 (1, 1)
      simp [v] at h
    · ext ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v, A, G, basisE11, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, MatrixWeightedGraph.stateMatrix_apply,
          MatrixWeightedGraph.blockInDegree_def]
    · ext ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        simp [v, leaders, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          leaderInputMatrix_apply]
  have hnot_sscs : ¬ IsStronglyStructurallyControllable A G leaders := fun hsscs ↦
    hnot_ctrl (hsscs G (isSameSupport_refl G))
  have hdim_ne : controllableDim A G leaders ≠ 4 := by
    intro h4
    have h4' : Matrix.controllabilityRank (G.stateMatrix A) (leaderInputMatrix leaders) =
        Fintype.card (Fin 2 × Fin 2) := by
      simpa [controllableDim_def] using h4
    exact hnot_ctrl
      ((Matrix.controllabilityRank_eq_card_iff_isControllable
        (G.stateMatrix A) (leaderInputMatrix leaders)).mp h4')
  have hdim_le : controllableDim A G leaders ≤ 4 := by
    simpa [controllableDim_def] using
      Matrix.controllabilityRank_le (G.stateMatrix A) (leaderInputMatrix leaders)
  refine ⟨A, B, w, G, leaders, π, hwG, hphase1, hep, hparts_card, hparts_triv, hdiag_ne,
    by omega, by omega, hnot_sscs⟩

private lemma leaderInputMatrix_transpose_map_mulVec_apply
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (leaders : Finset V) (v : V × Fin d → ℂ) (p : V × Fin d) :
    (((leaderInputMatrix (d := d) leaders)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) p =
      if p.1 ∈ leaders then v p else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    leaderInputMatrix_apply, apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul]
  by_cases hp : p.1 ∈ leaders
  · rw [Finset.sum_eq_single p
      (fun x _ hne ↦ by simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [hp]
  · rw [Finset.sum_eq_zero fun x _ ↦ ?_]
    · simp [hp]
    · by_cases hxp : x = p <;> simp [hxp, hp]

private lemma leaderInputMatrix_transpose_map_mulVec_ne_zero_iff
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (leaders : Finset V) (v : V × Fin d → ℂ) :
    (((leaderInputMatrix (d := d) leaders)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0) ↔
      ∃ u ∈ leaders, ∃ α : Fin d, v (u, α) ≠ 0 := by
  rw [ne_eq, funext_iff]
  simp_rw [leaderInputMatrix_transpose_map_mulVec_apply, Pi.zero_apply]
  constructor
  · intro h
    by_contra hall
    push Not at hall
    apply h
    intro ⟨u, α⟩
    split_ifs with hu
    · exact hall u hu α
    · rfl
  · rintro ⟨u, hu, α, hv⟩ hall
    have h0 := hall (u, α)
    simp [hu, hv] at h0

/-- **Popov–Belevitch–Hautus (PBH) Controllability Criterion for Matrix-Weighted Networks**:
for a fixed realization `G`, `(G.stateMatrix A, leaderInputMatrix leaders)` is controllable over
`ℝ` if and only if no nonzero left complex eigenvector `v` of `G.stateMatrix A` vanishes across
all leader vertices `u ∈ leaders` and internal coordinates `α : Fin d`. -/
theorem isControllable_stateMatrix_iff_pbh {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    Matrix.IsControllable (G.stateMatrix A) (leaderInputMatrix leaders) ↔
      ∀ (lam : ℂ) (v : V × Fin d → ℂ),
        v ≠ 0 →
        ((G.stateMatrix A)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v →
        ∃ u ∈ leaders, ∃ α : Fin d, v (u, α) ≠ 0 := by
  rw [Matrix.isControllable_real_iff_pbh]
  simp_rw [leaderInputMatrix_transpose_map_mulVec_ne_zero_iff]

/-- **Sharp PBH Characterization of Strong Structural Controllability (Section IV Repair)**:
a matrix-weighted network `(G, A)` with leader set `leaders` is strongly structurally
controllable if and only if for every same-support realization `G'` (`IsSameSupport G' G`),
every complex eigenvalue `lam : ℂ`, and every nonzero left eigenvector `v : V × Fin d → ℂ` of
`G'.stateMatrix A`, there exist a leader `u ∈ leaders` and a coordinate `α : Fin d` such that
`v (u, α) ≠ 0`. -/
theorem isStronglyStructurallyControllable_iff_pbh {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (G : MatrixWeightedGraph V d) (leaders : Finset V) :
    IsStronglyStructurallyControllable A G leaders ↔
      ∀ (G' : MatrixWeightedGraph V d), IsSameSupport G' G →
        ∀ (lam : ℂ) (v : V × Fin d → ℂ),
          v ≠ 0 →
          ((G'.stateMatrix A)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v →
          ∃ u ∈ leaders, ∃ α : Fin d, v (u, α) ≠ 0 := by
  simp_rw [isStronglyStructurallyControllable_def, isControllable_stateMatrix_iff_pbh]

end StructuralDilationAndPBH

end Papers.arxiv_2607_28168
