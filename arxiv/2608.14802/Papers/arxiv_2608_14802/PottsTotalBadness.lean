module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_14802.LongTimeRecovery
public import Papers.arxiv_2608_14802.PottsTrappingContinuation

import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Loss Without Recovery and Total Badness for the Three-State Potts Model

This module completes the proof of loss without recovery (persistent total badness at all
sufficiently large times) for the three-state ferromagnetic Potts model on locally finite
`3`-regular trees (`d = 2`) starting from either an `f`-saddle `l_-^{(i)}` or the repelling free
fixed point `l_free` in the low-temperature regime `θ > 4`, together with the complete fixed-point
regime summary across `θ ∈ (1 + 2 √2, 4)` and `θ ∈ (4, ∞)` under standard Lean axioms
(`arXiv:2608.14802v1`):

1. **Annular homogeneous propagation and trapping into root neighbors**:
   `exists_dist_eq_of_isRegularOfDegree_succ`, `ssubset_ballFinset_of_le_dist`,
   `boundaryMessage_ballFinset_annulus_eq_iterate`, and `boundaryMessage_ballFinset_mem_trapping`.
2. **Spin-permutation equivariance of Potts boundary messages and root marginals**:
   `spinFlipProb_comp_perm`, `spinFlipFieldMap_comp_perm`,
   `inhomRecursionFinset_pottsTransfer_comp_perm`,
   `timeDepInhomRecursionFinset_pottsTransfer_comp_perm`,
   `boundaryMessage_pottsTransfer_comp_perm`, `rootMarginal_pottsTransfer_comp_perm`, and
   `singleSiteCondProb_pottsTransfer_comp_perm`.
3. **Uniform root-marginal `liminf` separation, total badness, and phase-diagram summary**:
   `exists_pottsRootMarginalSeparation_of_saddleZero_or_free`,
   `exists_pottsRootMarginalSeparation`, `exists_forall_isBadConfig_potts_of_saddle_or_free`,
   `exists_pottsRootMarginalSeparation_regularTree`,
   `exists_forall_isBadConfig_potts_regularTree`, `pottsLongTimeDichotomy_regularTree`, and
   `exists_forall_isBadConfig_potts_five_regularTree`.

Spin values `{1, 2, 3}` in the source text are indexed by `Fin 3` via `0 ↔ spin 1`, `1 ↔ spin 2`,
and `2 ↔ spin 3`.

## Main declarations

- `Papers.arxiv_2608_14802.boundaryMessage_ballFinset_annulus_eq_iterate`,
  `Papers.arxiv_2608_14802.boundaryMessage_ballFinset_mem_trapping`
- `Papers.arxiv_2608_14802.boundaryMessage_pottsTransfer_comp_perm`,
  `Papers.arxiv_2608_14802.singleSiteCondProb_pottsTransfer_comp_perm`
- `Papers.arxiv_2608_14802.exists_pottsRootMarginalSeparation_of_saddleZero_or_free`,
  `Papers.arxiv_2608_14802.exists_pottsRootMarginalSeparation`,
  `Papers.arxiv_2608_14802.exists_forall_isBadConfig_potts_of_saddle_or_free`
- `Papers.arxiv_2608_14802.exists_pottsRootMarginalSeparation_regularTree`,
  `Papers.arxiv_2608_14802.exists_forall_isBadConfig_potts_regularTree`,
  `Papers.arxiv_2608_14802.pottsLongTimeDichotomy_regularTree`,
  `Papers.arxiv_2608_14802.exists_forall_isBadConfig_potts_five_regularTree`

## Source correspondence

Corresponds to `arXiv:2608.14802v1`:
- `\label{thm: Loss without recovery}` and `\label{eq: Root marginal separation thm}`:
  `Papers.arxiv_2608_14802.exists_pottsRootMarginalSeparation_of_saddleZero_or_free`,
  `Papers.arxiv_2608_14802.exists_pottsRootMarginalSeparation`,
  `Papers.arxiv_2608_14802.exists_forall_isBadConfig_potts_of_saddle_or_free`,
  `Papers.arxiv_2608_14802.exists_pottsRootMarginalSeparation_regularTree`,
  `Papers.arxiv_2608_14802.exists_forall_isBadConfig_potts_regularTree`.
- `\label{tab: long-time results time-evolved measure Potts}`:
  `Papers.arxiv_2608_14802.pottsLongTimeDichotomy_regularTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph Topology

/-! ### 1. Annular Homogeneous Message Propagation and Trapping into Root Neighbors -/

section AnnularTrapping

/-- On any locally finite `(d + 1)`-regular tree with `1 ≤ d`, every graph sphere of radius `m : ℕ`
around any root `o : V` is nonempty. -/
theorem exists_dist_eq_of_isRegularOfDegree_succ {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hd : 1 ≤ d) (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) (o : V) :
    ∀ m : ℕ, ∃ v : V, G.dist o v = m
  | 0 => ⟨o, G.dist_self⟩
  | 1 => by
    have hcard : (G.neighborFinset o).card = d + 1 :=
      (G.card_neighborFinset_eq_degree o).trans (hReg o)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset o).card)
    exact ⟨v, G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset o v).mp hv)⟩
  | m + 2 => by
    obtain ⟨w, hw⟩ := exists_dist_eq_of_isRegularOfDegree_succ hd hTree hReg o (m + 1)
    have hwo : w ≠ o := by rintro rfl; simp at hw
    have hcard : (hTree.childrenFinset o w).card = d := card_childrenFinset_of_ne hTree hReg hwo
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (hTree.childrenFinset o w).card)
    have hcd : G.dist o c = G.dist o w + 1 :=
      (hTree.isChild_iff_adj_and_dist_eq.mp (hTree.mem_childrenFinset_iff.mp hc)).2
    exact ⟨c, by omega⟩

/-- On any locally finite `(d + 1)`-regular tree with `1 ≤ d`, if every vertex of `A : Finset V`
has distance at most `R` from `o` and `1 ≤ N`, then `A` is a strict subset of
`hTree.ballFinset o (R + N)`. -/
theorem ssubset_ballFinset_of_le_dist {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : 1 ≤ d) (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1)) (o : V)
    {A : Finset V} {R N : ℕ} (hR : ∀ u ∈ A, G.dist o u ≤ R) (hN : 1 ≤ N) :
    A ⊂ hTree.ballFinset o (R + N) := by
  have hsub : A ⊆ hTree.ballFinset o (R + N) := fun u hu ↦
    hTree.mem_ballFinset_iff.mpr (by rw [vertexLength_def]; exact (hR u hu).trans (by omega))
  obtain ⟨v, hv⟩ := exists_dist_eq_of_isRegularOfDegree_succ hd hTree hReg o (R + N)
  refine Finset.ssubset_iff_of_subset hsub |>.mpr ⟨v, ?_, fun hvA ↦ ?_⟩
  · exact hTree.mem_ballFinset_iff.mpr (by rw [vertexLength_def]; omega)
  · have hle := hR v hvA
    omega

/-- Through a constant-spin annulus `hTree.ballFinset o (R + N) \ A` (`∀ u ∈ A, G.dist o u ≤ R`)
with constant conditioning spin `b : S`, the inward `boundaryMessage` at distance
`R + N + 1 - k` (`k ≤ N`) from `o` equals the `k`-th homogeneous iterate
`(timeDepHomRecursion Q d t b)^[k] l`. -/
theorem boundaryMessage_ballFinset_annulus_eq_iterate {V S : Type*} [Fintype S]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} {l : S → ℝ}
    (hl_fp : homRecursion Q d l = l) (t : ℝ) (o : V) {A : Finset V} {R : ℕ}
    (hR : ∀ u ∈ A, G.dist o u ≤ R) (N : ℕ) (η : V → S) (b : S) :
    ∀ {k : ℕ}, k ≤ N → ∀ {z : V}, G.dist o z = R + N + 1 - k →
      boundaryMessage hTree Q l t o (hTree.ballFinset o (R + N))
        (concatConfig A η (fun _ ↦ b)) z = (timeDepHomRecursion Q d t b)^[k] l
  | 0, _, z, hz => by
    have hzo : z ≠ o := by rintro rfl; simp at hz
    have hsec : ∀ u ∈ hTree.ballFinset o (R + N), u ≠ o → ¬hTree.IsAncestor o z u :=
      fun u hu _ hzu ↦ by
        have hu_le : G.dist o u ≤ R + N := by
          simpa [vertexLength_def] using hTree.mem_ballFinset_iff.mp hu
        have hadd := hTree.isAncestor_iff_dist_add_dist_eq.mp hzu
        omega
    simpa using boundaryMessage_eq_of_notMem_sector hTree hReg hl_fp t o _ _ hzo hsec
  | k + 1, hk, z, hz => by
    have hzo : z ≠ o := by rintro rfl; simp at hz; omega
    have hz_ball : z ∈ hTree.ballFinset o (R + N) :=
      hTree.mem_ballFinset_iff.mpr (by rw [vertexLength_def]; omega)
    have hz_notA : z ∉ A := fun hzA ↦ by
      have hle := hR z hzA
      omega
    have hch : ∀ c ∈ hTree.childrenFinset o z,
        boundaryMessage hTree Q l t o (hTree.ballFinset o (R + N))
          (concatConfig A η (fun _ ↦ b)) c = (timeDepHomRecursion Q d t b)^[k] l :=
      fun c hc ↦ by
        have hcd : G.dist o c = G.dist o z + 1 :=
          (hTree.isChild_iff_adj_and_dist_eq.mp (hTree.mem_childrenFinset_iff.mp hc)).2
        exact boundaryMessage_ballFinset_annulus_eq_iterate hTree hReg hl_fp t o hR N η b
          (Nat.le_of_succ_le hk) (by omega)
    rw [boundaryMessage_of_mem hTree hReg hl_fp t o _ _ hz_ball hzo,
      concatConfig_of_notMem hz_notA, timeDepInhomRecursionFinset_congr Q t b hch,
      timeDepInhomRecursionFinset_const Q t b (card_childrenFinset_of_ne hTree hReg hzo),
      ← Function.iterate_succ_apply' (timeDepHomRecursion Q d t b) k l]

/-- Once the `N`-step homogeneous iterate `(timeDepHomRecursion Q d t b)^[N] l` enters a set
`U : Set (S → ℝ)` that is forward-invariant under `timeDepInhomRecursion Q t j` for all `j : S`,
every inward `boundaryMessage` inside `hTree.ballFinset o (R + 1) \ {o}` (in particular at every
neighbor `y ∈ G.neighborFinset o`) belongs to `U`, uniformly in `η : V → S`. -/
theorem boundaryMessage_ballFinset_mem_trapping {V S : Type*} [Fintype S] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {Q : S → S → ℝ} {l : S → ℝ} (hl_fp : homRecursion Q d l = l) (t : ℝ) (o : V)
    {A : Finset V} {R N : ℕ} (hR : ∀ u ∈ A, G.dist o u ≤ R) {U : Set (S → ℝ)}
    (hU_inv : ∀ (j : S) (v : Fin d → S → ℝ),
      (∀ m, v m ∈ U) → timeDepInhomRecursion Q t j v ∈ U)
    {b : S} (hN : (timeDepHomRecursion Q d t b)^[N] l ∈ U) (η : V → S)
    {z : V} (hzo : z ≠ o) (hzR : G.dist o z ≤ R + 1) :
    boundaryMessage hTree Q l t o (hTree.ballFinset o (R + N))
      (concatConfig A η (fun _ ↦ b)) z ∈ U := by
  let ζ := concatConfig A η (fun _ ↦ b)
  have haux (rem : ℕ) : ∀ {w : V}, R + 1 - G.dist o w = rem → w ≠ o → G.dist o w ≤ R + 1 →
      boundaryMessage hTree Q l t o (hTree.ballFinset o (R + N)) ζ w ∈ U := by
    induction rem with
    | zero =>
      intro w hrem _ hwR
      have hw_eq : G.dist o w = R + N + 1 - N := by omega
      rw [boundaryMessage_ballFinset_annulus_eq_iterate hTree hReg hl_fp t o hR N η b le_rfl hw_eq]
      exact hN
    | succ rem ih =>
      intro w hrem hwo hwR
      have hw_ball : w ∈ hTree.ballFinset o (R + N) :=
        hTree.mem_ballFinset_iff.mpr (by rw [vertexLength_def]; omega)
      let C := hTree.childrenFinset o w
      have hcard : Fintype.card C = d :=
        (Fintype.card_coe C).trans (card_childrenFinset_of_ne hTree hReg hwo)
      let e : Fin d ≃ C := (Fintype.equivFinOfCardEq hcard).symm
      have hch : ∀ m : Fin d,
          boundaryMessage hTree Q l t o (hTree.ballFinset o (R + N)) ζ (e m).1 ∈ U := fun m ↦ by
        have hc := hTree.mem_childrenFinset_iff.mp (e m).2
        have hcd : G.dist o (e m).1 = G.dist o w + 1 :=
          (hTree.isChild_iff_adj_and_dist_eq.mp hc).2
        exact ih (by omega) hc.ne_root (by omega)
      rw [boundaryMessage_of_mem hTree hReg hl_fp t o _ _ hw_ball hwo,
        timeDepInhomRecursionFinset_eq_timeDepInhomRecursion Q t (ζ w) _ e]
      exact hU_inv (ζ w) _ hch
  exact haux (R + 1 - G.dist o z) rfl hzo hzR

end AnnularTrapping

/-! ### 2. Spin-Permutation Equivariance of Potts Boundary Messages and Root Marginals -/

section SpinPermutationSymmetry

/-- Permutation invariance of the symmetric single-site spin-flip kernel `spinFlipProb S t`. -/
@[simp] theorem spinFlipProb_comp_perm {S : Type*} [Fintype S] (t : ℝ) (σ : Equiv.Perm S)
    (a b : S) : spinFlipProb S t (σ a) (σ b) = spinFlipProb S t a b := by
  by_cases hab : a = b
  · subst hab; rw [spinFlipProb_self, spinFlipProb_self]
  · rw [spinFlipProb_of_ne t (σ.injective.ne hab), spinFlipProb_of_ne t hab]

/-- Equivariance of `spinFlipFieldMap` under spin permutations `σ : Equiv.Perm S`. -/
theorem spinFlipFieldMap_comp_perm {S : Type*} [Fintype S] (t : ℝ) (k : S) (v : S → ℝ)
    (σ : Equiv.Perm S) :
    spinFlipFieldMap S t (σ k) (v ∘ σ.symm) = spinFlipFieldMap S t k v ∘ σ.symm := by
  ext i
  simp only [spinFlipFieldMap_apply, Function.comp_apply]
  have hnum : spinFlipProb S t i (σ k) * v (σ.symm i) =
      spinFlipProb S t (σ.symm i) k * v (σ.symm i) := by
    rw [← spinFlipProb_comp_perm t σ (σ.symm i) k, σ.apply_symm_apply]
  have hden : (∑ j : S, spinFlipProb S t j (σ k) * v (σ.symm j)) =
      ∑ j : S, spinFlipProb S t j k * v j := by
    rw [← Equiv.sum_comp σ fun j ↦ spinFlipProb S t j (σ k) * v (σ.symm j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [spinFlipProb_comp_perm, σ.symm_apply_apply]
  rw [hnum, hden]

/-- Spin-permutation equivariance of `inhomRecursionFinset (pottsTransfer θ)`. -/
theorem inhomRecursionFinset_pottsTransfer_comp_perm {V : Type*} (θ : ℝ) (C : Finset V)
    (m : V → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    inhomRecursionFinset (pottsTransfer θ) C (fun c ↦ m c ∘ σ.symm) =
      inhomRecursionFinset (pottsTransfer θ) C m ∘ σ.symm := by
  ext i
  simp only [inhomRecursionFinset_apply, Function.comp_apply,
    transferLinear_pottsTransfer_comp_perm]
  congr 1
  exact Equiv.sum_comp σ.symm fun b ↦ ∏ c ∈ C, transferLinear (pottsTransfer θ) (m c) b

/-- Spin-permutation equivariance of `timeDepInhomRecursionFinset (pottsTransfer θ)`. -/
theorem timeDepInhomRecursionFinset_pottsTransfer_comp_perm {V : Type*} (θ t : ℝ) (k : Fin 3)
    (C : Finset V) (m : V → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    timeDepInhomRecursionFinset (pottsTransfer θ) t (σ k) C (fun c ↦ m c ∘ σ.symm) =
      timeDepInhomRecursionFinset (pottsTransfer θ) t k C m ∘ σ.symm := by
  ext i
  rw [timeDepInhomRecursionFinset_apply, inhomRecursionFinset_pottsTransfer_comp_perm,
    spinFlipFieldMap_comp_perm]
  rfl

/-- Spin-permutation equivariance of non-root Potts `boundaryMessage`s (`w ≠ o`). -/
theorem boundaryMessage_pottsTransfer_comp_perm {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1)) {θ : ℝ} {l : Fin 3 → ℝ}
    (hl_fp : homRecursion (pottsTransfer θ) d l = l) (t : ℝ) (o : V) (K : Finset V)
    (ζ : V → Fin 3) (σ : Equiv.Perm (Fin 3)) {w : V} (hwo : w ≠ o) :
    boundaryMessage hTree (pottsTransfer θ) (l ∘ σ.symm) t o K (σ ∘ ζ) w =
      boundaryMessage hTree (pottsTransfer θ) l t o K ζ w ∘ σ.symm := by
  classical
  have hl_perm : homRecursion (pottsTransfer θ) d (l ∘ σ.symm) = l ∘ σ.symm := by
    rw [homRecursion_pottsTransfer_comp_perm, hl_fp]
  let R : ℕ := (K.erase o).sup (G.dist o)
  have haux (rem : ℕ) : ∀ {z : V}, R + 1 - G.dist o z = rem → z ≠ o →
      boundaryMessage hTree (pottsTransfer θ) (l ∘ σ.symm) t o K (σ ∘ ζ) z =
        boundaryMessage hTree (pottsTransfer θ) l t o K ζ z ∘ σ.symm := by
    induction rem with
    | zero =>
      intro z hrem hzo
      have hsec : ∀ u ∈ K, u ≠ o → ¬hTree.IsAncestor o z u := fun u huK huo hzu ↦ by
        have huR : G.dist o u ≤ R := Finset.le_sup (f := G.dist o) (Finset.mem_erase.mpr ⟨huo, huK⟩)
        have hadd := hTree.isAncestor_iff_dist_add_dist_eq.mp hzu
        omega
      rw [boundaryMessage_eq_of_notMem_sector hTree hReg hl_perm t o K (σ ∘ ζ) hzo hsec,
        boundaryMessage_eq_of_notMem_sector hTree hReg hl_fp t o K ζ hzo hsec]
    | succ rem ih =>
      intro z hrem hzo
      have hch : ∀ c ∈ hTree.childrenFinset o z,
          boundaryMessage hTree (pottsTransfer θ) (l ∘ σ.symm) t o K (σ ∘ ζ) c =
            boundaryMessage hTree (pottsTransfer θ) l t o K ζ c ∘ σ.symm := fun c hc ↦ by
        have hc' := hTree.mem_childrenFinset_iff.mp hc
        have hcd : G.dist o c = G.dist o z + 1 := (hTree.isChild_iff_adj_and_dist_eq.mp hc').2
        exact ih (by omega) hc'.ne_root
      by_cases hzK : z ∈ K
      · rw [boundaryMessage_of_mem hTree hReg hl_perm t o K (σ ∘ ζ) hzK hzo,
          boundaryMessage_of_mem hTree hReg hl_fp t o K ζ hzK hzo, Function.comp_apply,
          timeDepInhomRecursionFinset_congr (pottsTransfer θ) t (σ (ζ z)) hch,
          timeDepInhomRecursionFinset_pottsTransfer_comp_perm]
      · rw [boundaryMessage_of_notMem hTree hReg hl_perm t o K (σ ∘ ζ) hzK hzo,
          boundaryMessage_of_notMem hTree hReg hl_fp t o K ζ hzK hzo,
          inhomRecursionFinset_congr (pottsTransfer θ) hch,
          inhomRecursionFinset_pottsTransfer_comp_perm]
  exact haux (R + 1 - G.dist o w) rfl hwo

/-- Spin-permutation equivariance of `rootMarginal (pottsTransfer θ)`. -/
theorem rootMarginal_pottsTransfer_comp_perm {m : ℕ} (θ t : ℝ) (a : Fin 3)
    (lVec : Fin m → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    rootMarginal (pottsTransfer θ) t (σ a) (fun r ↦ lVec r ∘ σ.symm) =
      rootMarginal (pottsTransfer θ) t a lVec := by
  have hw : ∀ b : Fin 3, rootWeight (pottsTransfer θ) (fun r ↦ lVec r ∘ σ.symm) b =
      rootWeight (pottsTransfer θ) lVec (σ.symm b) := fun b ↦ by
    simp only [rootWeight_apply, transferLinear_pottsTransfer_comp_perm]
  have hZ : rootPartition (pottsTransfer θ) (fun r ↦ lVec r ∘ σ.symm) =
      rootPartition (pottsTransfer θ) lVec := by
    rw [rootPartition_def, rootPartition_def]
    simp_rw [hw]
    exact Equiv.sum_comp σ.symm fun b ↦ rootWeight (pottsTransfer θ) lVec b
  rw [rootMarginal_def, rootMarginal_def, hZ]
  congr 1
  simp_rw [hw]
  rw [← Equiv.sum_comp σ fun b ↦
    spinFlipProb (Fin 3) t b (σ a) * rootWeight (pottsTransfer θ) lVec (σ.symm b)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [spinFlipProb_comp_perm, σ.symm_apply_apply]

/-- The probability simplex `simplex S` is invariant under coordinate permutations `σ`. -/
theorem mem_simplex_comp_perm {S : Type*} [Finite S] {v : S → ℝ} (hv : v ∈ simplex S)
    (σ : Equiv.Perm S) : v ∘ σ ∈ simplex S := by
  cases nonempty_fintype S
  exact mem_simplex_iff.mpr ⟨fun i ↦ nonneg_of_mem_simplex hv (σ i),
    (Equiv.sum_comp σ v).trans (sum_eq_one_of_mem_simplex hv)⟩

/-- Spin-permutation equivariance of `singleSiteCondProb` for the three-state Potts
`timeEvolvedTreeMeasure` on any locally finite `(d + 1)`-regular tree. -/
theorem singleSiteCondProb_pottsTransfer_comp_perm {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {θ : ℝ} (hθ : 0 < θ) {l : Fin 3 → ℝ} (hl_mem : l ∈ simplex (Fin 3))
    (hl_fp : homRecursion (pottsTransfer θ) d l = l) {t : ℝ} (ht : 0 ≤ t) (o : V) (Δ : Finset V)
    (ζ : V → Fin 3) (a : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    let hQ := isPosSymmetricTransfer_pottsTransfer hθ
    let hl_perm_mem := mem_simplex_comp_perm hl_mem σ.symm
    let hl_perm_fp : homRecursion (pottsTransfer θ) d (l ∘ σ.symm) = l ∘ σ.symm := by
      rw [homRecursion_pottsTransfer_comp_perm, hl_fp]
    singleSiteCondProb (timeEvolvedTreeMeasure G hTree hReg hQ hl_perm_mem hl_perm_fp t ht)
        o Δ (σ ∘ ζ) (σ a) =
      singleSiteCondProb (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht) o Δ ζ a := by
  intro hQ hl_perm_mem hl_perm_fp
  have hcard : Fintype.card (G.neighborFinset o) = d + 1 :=
    (Fintype.card_coe _).trans ((G.card_neighborFinset_eq_degree o).trans (hReg o))
  let e_o : Fin (d + 1) ≃ G.neighborFinset o := (Fintype.equivFinOfCardEq hcard).symm
  rw [singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal
      hTree hReg hQ hl_perm_mem hl_perm_fp t ht o Δ (σ ∘ ζ) (σ a) e_o,
    singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal
      hTree hReg hQ hl_mem hl_fp t ht o Δ ζ a e_o]
  have hmsg : (fun r : Fin (d + 1) ↦
      boundaryMessage hTree (pottsTransfer θ) (l ∘ σ.symm) t o Δ (σ ∘ ζ) (e_o r).1) =
      fun r : Fin (d + 1) ↦
        boundaryMessage hTree (pottsTransfer θ) l t o Δ ζ (e_o r).1 ∘ σ.symm := by
    ext r j
    have hne : (e_o r).1 ≠ o := ((G.mem_neighborFinset o (e_o r).1).mp (e_o r).2).ne.symm
    rw [boundaryMessage_pottsTransfer_comp_perm hTree hReg hl_fp t o Δ ζ σ hne]
  rw [hmsg, rootMarginal_pottsTransfer_comp_perm]

end SpinPermutationSymmetry

/-! ### 3. Root-Marginal Separation, Total Badness, and Complete Potts Regime Dichotomy -/

section PottsLossWithoutRecovery

/-- Every `f`-saddle or free fixed point of the three-state Potts recursion lies in
`simplex (Fin 3)`. -/
theorem mem_simplex_of_saddle_or_free {θ : ℝ} {l : Fin 3 → ℝ}
    (hl : IsPottsFSaddle θ l ∨ l = pottsFreeFixed) : l ∈ simplex (Fin 3) := by
  rcases hl with hsad | rfl
  · exact hsad.1
  · exact pottsFreeFixed_mem_simplex

/-- Every `f`-saddle or free fixed point (`0 < θ`) is a fixed point of
`homRecursion (pottsTransfer θ) 2`. -/
theorem homRecursion_of_saddle_or_free {θ : ℝ} (hθ : 0 < θ) {l : Fin 3 → ℝ}
    (hl : IsPottsFSaddle θ l ∨ l = pottsFreeFixed) :
    homRecursion (pottsTransfer θ) 2 l = l := by
  rcases hl with hsad | rfl
  · exact hsad.2.1
  · exact homRecursion_pottsFreeFixed (by linarith)

/-- Every symmetry-breaking vector `pottsFixedMinus θ i` is an `f`-saddle for `θ > 1 + 2 √2`,
`θ ≠ 4`. -/
theorem isPottsFSaddle_pottsFixedMinus {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (hθ4 : θ ≠ 4)
    (i : Fin 3) : IsPottsFSaddle θ (pottsFixedMinus θ i) :=
  (isPottsFSaddle_iff_eq_pottsFixedMinus hθ hθ4).mpr ⟨i, rfl⟩

/-- Any `l` equal to `pottsFixedMinus θ 0` or `pottsFreeFixed` (`4 < θ`) satisfies
`IsPottsFSaddle θ l ∨ l = pottsFreeFixed`. -/
theorem isPottsFSaddle_or_free_of_saddleZero_or_free {θ : ℝ} (hθ : 4 < θ) {l : Fin 3 → ℝ}
    (hl : l = pottsFixedMinus θ 0 ∨ l = pottsFreeFixed) :
    IsPottsFSaddle θ l ∨ l = pottsFreeFixed := by
  rcases hl with rfl | rfl
  · exact Or.inl (isPottsFSaddle_pottsFixedMinus
      (three_lt_one_add_two_mul_sqrt_two.2.trans hθ) (by linarith) 0)
  · exact Or.inr rfl

private theorem abs_singleSiteCondProb_sub_le_one {V S : Type*} [MeasurableSpace S]
    (μ : Measure (V → S)) (o : V) (Δ : Finset V) (ζ₁ ζ₂ : V → S) (a : S) :
    |singleSiteCondProb μ o Δ ζ₁ a - singleSiteCondProb μ o Δ ζ₂ a| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨by linarith [singleSiteCondProb_le_one μ o Δ ζ₁ a, singleSiteCondProb_nonneg μ o Δ ζ₂ a],
     by linarith [singleSiteCondProb_le_one μ o Δ ζ₂ a, singleSiteCondProb_nonneg μ o Δ ζ₁ a]⟩

private theorem le_liminf_of_forall_ge_and_le_one {u : ℕ → ℝ} {ε : ℝ}
    (hge : ∀ n : ℕ, ε ≤ u n) (hle : ∀ n : ℕ, u n ≤ 1) :
    IsBoundedUnder (· ≤ ·) atTop u ∧ IsBoundedUnder (· ≥ ·) atTop u ∧
      ε ≤ Filter.liminf u atTop := by
  have hb_le : IsBoundedUnder (· ≤ ·) atTop u := ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hle n⟩⟩
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop u := ⟨ε, eventually_atTop.mpr ⟨0, fun n _ ↦ hge n⟩⟩
  exact ⟨hb_le, hb_ge, le_liminf_of_le hb_le.isCoboundedUnder_ge (Eventually.of_forall hge)⟩

private theorem iterate_timeDepHomRecursion_mem_simplex {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t)
    (k : Fin 3) {l : Fin 3 → ℝ} (hl : l ∈ simplex (Fin 3)) :
    ∀ n : ℕ, (timeDepHomRecursion (pottsTransfer θ) 2 t k)^[n] l ∈ simplex (Fin 3)
  | 0 => hl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact timeDepHomRecursion_mem_simplex (pottsTransfer_pos hθ) 2 ht k
      (iterate_timeDepHomRecursion_mem_simplex hθ ht k hl n)

/-- **Loss without recovery for `l = pottsFixedMinus θ 0` (`l_-^{(1)}`) or `l = pottsFreeFixed`**
(`4 < θ`): on any locally finite `3`-regular tree `G` with distinguished root `o : V`, there exists
`tB > 0` such that for every `t ≥ tB`, there exists `ε > 0` (`ε = C * exp (-(3 / 2) * t)`) with the
property that for every exhausting sequence `Λ : ℕ → Finset V`, there exists a sequence of finite
sets `Δ : ℕ → Finset V` with `∀ n, Λ n ⊂ Δ n` such that for every configuration `η : V → Fin 3`,
the single-site conditional probability gap at spin `1 : Fin 3` (`spin 2`) between exterior
conditionings `1 : Fin 3` (`spin 2`) and `2 : Fin 3` (`spin 3`) on `Δ n \ Λ n` is bounded below by
`ε` for every `n` and in `Filter.liminf` as `n → ∞`. -/
theorem exists_pottsRootMarginalSeparation_of_saddleZero_or_free {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hTree : G.IsTree) (hReg : G.IsRegularOfDegree 3) (o : V)
    {θ : ℝ} (hθ : 4 < θ) {l : Fin 3 → ℝ} (hl : l = pottsFixedMinus θ 0 ∨ l = pottsFreeFixed) :
    let hθ_pos : 0 < θ := by linarith
    let hl_sf := isPottsFSaddle_or_free_of_saddleZero_or_free hθ hl
    ∃ (tB : ℝ) (htB : 0 < tB), ∀ (t : ℝ) (ht : tB ≤ t),
      let μ := timeEvolvedTreeMeasure G hTree hReg (isPosSymmetricTransfer_pottsTransfer hθ_pos)
        (mem_simplex_of_saddle_or_free hl_sf) (homRecursion_of_saddle_or_free hθ_pos hl_sf) t
        (htB.le.trans ht)
      ∃ ε > 0, ∀ (Λ : ℕ → Finset V), IsExhaustingSeq Λ →
        ∃ Δ : ℕ → Finset V, (∀ n : ℕ, Λ n ⊂ Δ n) ∧ ∀ η : V → Fin 3,
          let u : ℕ → ℝ := fun n ↦
            |singleSiteCondProb μ o (Δ n) (concatConfig (Λ n) η (fun _ ↦ 1)) 1 -
              singleSiteCondProb μ o (Δ n) (concatConfig (Λ n) η (fun _ ↦ 2)) 1|
          (∀ n : ℕ, ε ≤ u n) ∧ IsBoundedUnder (· ≤ ·) atTop u ∧
            IsBoundedUnder (· ≥ ·) atTop u ∧ ε ≤ Filter.liminf u atTop := by
  intro hθ_pos hl_sf
  have hl_mem := mem_simplex_of_saddle_or_free hl_sf
  have hl_fp := homRecursion_of_saddle_or_free hθ_pos hl_sf
  have hQ := isPosSymmetricTransfer_pottsTransfer hθ_pos
  obtain ⟨tB, htB, r₂, _, r₃, _, C, hC, _, _, _, _, _, _, hall⟩ :=
    exists_pottsTotalBadnessTrapping hθ hl
  set U₂ := adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ 1) r₂
  set U₃ := adaptedSimplexBall (pottsTransfer θ) (pottsFixedPlus θ 2) r₃
  refine ⟨tB, htB, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := htB.le.trans ht
  obtain ⟨horb, ⟨hlim₁, hlim₂, htrap⟩, hsep, _, _, _⟩ := hall t ht
  have hopen₂ := isOpen_adaptedNorm_ball (pottsTransfer θ) (pottsFixedPlus θ 1) r₂
  have hopen₃ := isOpen_adaptedNorm_ball (pottsTransfer θ) (pottsFixedPlus θ 2) r₃
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((horb 1 (Or.inl rfl)).1.eventually
    (hopen₂.mem_nhds (mem_adaptedSimplexBall_iff.mp hlim₁).2))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((horb 2 (Or.inr rfl)).1.eventually
    (hopen₃.mem_nhds (mem_adaptedSimplexBall_iff.mp hlim₂).2))
  let N : ℕ := max 1 (max N₁ N₂)
  have hN_pos : 1 ≤ N := le_max_left _ _
  have hiter₁ : (timeDepHomRecursion (pottsTransfer θ) 2 t 1)^[N] l ∈ U₂ :=
    mem_adaptedSimplexBall_iff.mpr ⟨iterate_timeDepHomRecursion_mem_simplex hθ_pos ht0 1 hl_mem N,
      hN₁ N ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hiter₂ : (timeDepHomRecursion (pottsTransfer θ) 2 t 2)^[N] l ∈ U₃ :=
    mem_adaptedSimplexBall_iff.mpr ⟨iterate_timeDepHomRecursion_mem_simplex hθ_pos ht0 2 hl_mem N,
      hN₂ N ((le_max_right _ _).trans (le_max_right _ _))⟩
  let ε : ℝ := C * Real.exp (-(3 / 2 : ℝ) * t)
  have hcard_o : Fintype.card (G.neighborFinset o) = 3 :=
    (Fintype.card_coe _).trans ((G.card_neighborFinset_eq_degree o).trans (hReg o))
  let e_o : Fin 3 ≃ G.neighborFinset o := (Fintype.equivFinOfCardEq hcard_o).symm
  refine ⟨ε, mul_pos hC (Real.exp_pos _), fun Λ _ ↦ ?_⟩
  let R : ℕ → ℕ := fun n ↦ (Λ n).sup (G.dist o)
  let Δ : ℕ → Finset V := fun n ↦ hTree.ballFinset o (R n + N)
  have hR_le (n : ℕ) (u : V) (hu : u ∈ Λ n) : G.dist o u ≤ R n := Finset.le_sup (f := G.dist o) hu
  refine ⟨Δ, fun n ↦ ssubset_ballFinset_of_le_dist (by decide : 1 ≤ 2) hTree hReg o (hR_le n)
      hN_pos, fun η ↦ ?_⟩
  let μ := timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht0
  have hpt (n : ℕ) : ε ≤ |singleSiteCondProb μ o (Δ n) (concatConfig (Λ n) η (fun _ ↦ 1)) 1 -
      singleSiteCondProb μ o (Δ n) (concatConfig (Λ n) η (fun _ ↦ 2)) 1| := by
    let ζ₁ := concatConfig (Λ n) η (fun _ ↦ 1)
    let ζ₂ := concatConfig (Λ n) η (fun _ ↦ 2)
    rw [singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal
        hTree hReg hQ hl_mem hl_fp t ht0 o (Δ n) ζ₁ 1 e_o,
      singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal
        hTree hReg hQ hl_mem hl_fp t ht0 o (Δ n) ζ₂ 1 e_o]
    refine hsep _ _ (fun m ↦ ?_) (fun m ↦ ?_)
    · have hy := (G.mem_neighborFinset o (e_o m).1).mp (e_o m).2
      exact boundaryMessage_ballFinset_mem_trapping hTree hReg hl_fp t o (hR_le n)
        (fun j ↦ (htrap j).1) hiter₁ η hy.ne.symm
        ((G.dist_eq_one_iff_adj.mpr hy).trans_le (Nat.le_add_left 1 (R n)))
    · have hy := (G.mem_neighborFinset o (e_o m).1).mp (e_o m).2
      exact boundaryMessage_ballFinset_mem_trapping hTree hReg hl_fp t o (hR_le n)
        (fun j ↦ (htrap j).2) hiter₂ η hy.ne.symm
        ((G.dist_eq_one_iff_adj.mpr hy).trans_le (Nat.le_add_left 1 (R n)))
  obtain ⟨hb_le, hb_ge, hlim⟩ := le_liminf_of_forall_ge_and_le_one hpt
    fun n ↦ abs_singleSiteCondProb_sub_le_one μ o (Δ n) _ _ 1
  exact ⟨hpt, hb_le, hb_ge, hlim⟩

/-- **Loss without recovery across all `f`-saddles and the free fixed point** (`4 < θ`): for any
locally finite `3`-regular tree `G`, any root `o : V`, and any boundary law `l` satisfying
`IsPottsFSaddle θ l ∨ l = pottsFreeFixed`, there exist a root observation spin `a : Fin 3`,
distinct exterior boundary spins `b₁ ≠ b₂` in `Fin 3`, and `tB > 0` such that for every `t ≥ tB`,
there exists `ε > 0` separating the single-site root conditional probabilities across every
exhausting sequence `Λ` and every configuration `η : V → Fin 3`. -/
theorem exists_pottsRootMarginalSeparation {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree 3) (o : V) {θ : ℝ} (hθ : 4 < θ)
    {l : Fin 3 → ℝ} (hl : IsPottsFSaddle θ l ∨ l = pottsFreeFixed) :
    let hθ_pos : 0 < θ := by linarith
    ∃ (a b₁ b₂ : Fin 3), b₁ ≠ b₂ ∧ ∃ (tB : ℝ) (htB : 0 < tB), ∀ (t : ℝ) (ht : tB ≤ t),
      let μ := timeEvolvedTreeMeasure G hTree hReg (isPosSymmetricTransfer_pottsTransfer hθ_pos)
        (mem_simplex_of_saddle_or_free hl) (homRecursion_of_saddle_or_free hθ_pos hl) t
        (htB.le.trans ht)
      ∃ ε > 0, ∀ (Λ : ℕ → Finset V), IsExhaustingSeq Λ →
        ∃ Δ : ℕ → Finset V, (∀ n : ℕ, Λ n ⊂ Δ n) ∧ ∀ η : V → Fin 3,
          let u : ℕ → ℝ := fun n ↦
            |singleSiteCondProb μ o (Δ n) (concatConfig (Λ n) η (fun _ ↦ b₁)) a -
              singleSiteCondProb μ o (Δ n) (concatConfig (Λ n) η (fun _ ↦ b₂)) a|
          (∀ n : ℕ, ε ≤ u n) ∧ IsBoundedUnder (· ≤ ·) atTop u ∧
            IsBoundedUnder (· ≥ ·) atTop u ∧ ε ≤ Filter.liminf u atTop := by
  intro hθ_pos
  have hθ' := three_lt_one_add_two_mul_sqrt_two.2.trans hθ
  have ⟨σ, l₀, hl₀, hl_eq⟩ : ∃ (σ : Equiv.Perm (Fin 3)) (l₀ : Fin 3 → ℝ),
      (l₀ = pottsFixedMinus θ 0 ∨ l₀ = pottsFreeFixed) ∧ l = l₀ ∘ σ.symm := by
    rcases hl with hsad | rfl
    · obtain ⟨i, rfl⟩ := (isPottsFSaddle_iff_eq_pottsFixedMinus hθ' (by linarith)).mp hsad
      refine ⟨Equiv.swap 0 i, pottsFixedMinus θ 0, Or.inl rfl, ?_⟩
      rw [pottsFixedMinus_comp_perm, Equiv.symm_symm, Equiv.swap_apply_left]
    · exact ⟨1, pottsFreeFixed, Or.inr rfl, rfl⟩
  have hl₀_sf := isPottsFSaddle_or_free_of_saddleZero_or_free hθ hl₀
  have hl₀_mem := mem_simplex_of_saddle_or_free hl₀_sf
  have hl₀_fp := homRecursion_of_saddle_or_free hθ_pos hl₀_sf
  obtain ⟨tB, htB, hsep₀⟩ :=
    exists_pottsRootMarginalSeparation_of_saddleZero_or_free G hTree hReg o hθ hl₀
  refine ⟨σ 1, σ 1, σ 2, σ.injective.ne (by decide), tB, htB, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := htB.le.trans ht
  obtain ⟨ε, hε, hΛ_sep⟩ := hsep₀ t ht
  refine ⟨ε, hε, fun Λ hΛ ↦ ?_⟩
  obtain ⟨Δ, hΔ_sub, hη_sep⟩ := hΛ_sep Λ hΛ
  refine ⟨Δ, hΔ_sub, fun η ↦ ?_⟩
  let η' : V → Fin 3 := σ.symm ∘ η
  have hconcat (b : Fin 3) (n : ℕ) :
      concatConfig (Λ n) η (fun _ ↦ σ b) = σ ∘ concatConfig (Λ n) η' (fun _ ↦ b) := by
    ext v; by_cases hv : v ∈ Λ n <;> simp [hv, η']
  have heq_prob (b : Fin 3) (n : ℕ) :
      singleSiteCondProb
          (timeEvolvedTreeMeasure G hTree hReg (isPosSymmetricTransfer_pottsTransfer hθ_pos)
            (mem_simplex_of_saddle_or_free hl) (homRecursion_of_saddle_or_free hθ_pos hl) t ht0)
          o (Δ n) (concatConfig (Λ n) η (fun _ ↦ σ b)) (σ 1) =
        singleSiteCondProb
          (timeEvolvedTreeMeasure G hTree hReg (isPosSymmetricTransfer_pottsTransfer hθ_pos)
            hl₀_mem hl₀_fp t ht0)
          o (Δ n) (concatConfig (Λ n) η' (fun _ ↦ b)) 1 := by
    subst hl_eq
    rw [hconcat b n]
    exact singleSiteCondProb_pottsTransfer_comp_perm G hTree hReg hθ_pos hl₀_mem hl₀_fp ht0 o
      (Δ n) (concatConfig (Λ n) η' (fun _ ↦ b)) 1 σ
  let μ₁ := timeEvolvedTreeMeasure G hTree hReg (isPosSymmetricTransfer_pottsTransfer hθ_pos)
    (mem_simplex_of_saddle_or_free hl) (homRecursion_of_saddle_or_free hθ_pos hl) t ht0
  let μ₀ := timeEvolvedTreeMeasure G hTree hReg (isPosSymmetricTransfer_pottsTransfer hθ_pos)
    hl₀_mem hl₀_fp t ht0
  let u₁ : ℕ → ℝ := fun n ↦
    |singleSiteCondProb μ₁ o (Δ n) (concatConfig (Λ n) η (fun _ ↦ σ 1)) (σ 1) -
      singleSiteCondProb μ₁ o (Δ n) (concatConfig (Λ n) η (fun _ ↦ σ 2)) (σ 1)|
  let u₀ : ℕ → ℝ := fun n ↦
    |singleSiteCondProb μ₀ o (Δ n) (concatConfig (Λ n) η' (fun _ ↦ 1)) 1 -
      singleSiteCondProb μ₀ o (Δ n) (concatConfig (Λ n) η' (fun _ ↦ 2)) 1|
  have hu_eq : u₁ = u₀ := funext fun n ↦ by
    dsimp only [u₁, u₀, μ₁, μ₀]; rw [heq_prob 1 n, heq_prob 2 n]
  change (∀ n : ℕ, ε ≤ u₁ n) ∧ IsBoundedUnder (· ≤ ·) atTop u₁ ∧
    IsBoundedUnder (· ≥ ·) atTop u₁ ∧ ε ≤ Filter.liminf u₁ atTop
  rw [hu_eq]
  exact hη_sep η'

/-- **Total badness and persistent non-Gibbsianness** (`4 < θ`): for any locally finite `3`-regular
tree `G` and any boundary law `l` that is either an `f`-saddle (`IsPottsFSaddle θ l`) or the free
fixed point (`l = pottsFreeFixed`), there exists `tB > 0` such that at every time `t ≥ tB`, every
configuration `η : V → Fin 3` is bad for `timeEvolvedTreeMeasure` (`IsBadConfig`), and consequently
`timeEvolvedTreeMeasure` is not quasilocally Gibbs (`¬IsQuasilocallyGibbs`). -/
theorem exists_forall_isBadConfig_potts_of_saddle_or_free {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hTree : G.IsTree) (hReg : G.IsRegularOfDegree 3) {θ : ℝ} (hθ : 4 < θ)
    {l : Fin 3 → ℝ} (hl : IsPottsFSaddle θ l ∨ l = pottsFreeFixed) :
    let hθ_pos : 0 < θ := by linarith
    ∃ (tB : ℝ) (htB : 0 < tB), ∀ (t : ℝ) (ht : tB ≤ t),
      let μ := timeEvolvedTreeMeasure G hTree hReg (isPosSymmetricTransfer_pottsTransfer hθ_pos)
        (mem_simplex_of_saddle_or_free hl) (homRecursion_of_saddle_or_free hθ_pos hl) t
        (htB.le.trans ht)
      (∀ η : V → Fin 3, IsBadConfig μ η) ∧ ¬IsQuasilocallyGibbs μ := by
  intro hθ_pos
  let o : V := Classical.choice hTree.connected.nonempty
  obtain ⟨a, b₁, b₂, _, tB, htB, hsep⟩ := exists_pottsRootMarginalSeparation G hTree hReg o hθ hl
  refine ⟨tB, htB, fun t ht ↦ ?_⟩
  let μ := timeEvolvedTreeMeasure G hTree hReg (isPosSymmetricTransfer_pottsTransfer hθ_pos)
    (mem_simplex_of_saddle_or_free hl) (homRecursion_of_saddle_or_free hθ_pos hl) t
    (htB.le.trans ht)
  obtain ⟨ε, hε, hΛ_sep⟩ := hsep t ht
  obtain ⟨Δ, hΔ_sub, hη_sep⟩ := hΛ_sep (hTree.ballFinset o) (isExhaustingSeq_ballFinset hTree o)
  have hbad : ∀ η : V → Fin 3, IsBadConfig μ η := fun η hGood ↦ by
    have htend := (isGoodConfig_iff_singleSite μ η).mp hGood o a (hTree.ballFinset o)
      (isExhaustingSeq_ballFinset hTree o)
    have hpt := (hη_sep η).1
    have hle_sup : ∀ n : ℕ, ε ≤ sSup (singleSiteOscSet μ η o a (hTree.ballFinset o n)) := fun n ↦
      (hpt n).trans <| le_csSup (bddAbove_singleSiteOscSet μ η o a _)
        ⟨fun _ ↦ b₁, fun _ ↦ b₂, Δ n, (hΔ_sub n).subset, rfl⟩
    have hε_le_zero : ε ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hle_sup)
    linarith
  exact ⟨hbad, fun hGibbs ↦ hbad (fun _ ↦ 0) (hGibbs (fun _ ↦ 0))⟩

end PottsLossWithoutRecovery

/-! ### 4. Concrete Instantiations on the Infinite `3`-Regular Cayley Tree and Regime Table -/

section ConcreteCayleyTreeSummary

/-- Concrete instantiation on the canonical infinite `3`-regular Cayley tree
`SimpleGraph.regularTreeGraph 3` with root `SimpleGraph.regularTreeRoot 3`: for `4 < θ` and
`l = pottsFixedMinus θ 0 ∨ l = pottsFreeFixed`, uniform `liminf` separation holds at spin `1`
(`spin 2`) between exterior conditionings `1` (`spin 2`) and `2` (`spin 3`). -/
theorem exists_pottsRootMarginalSeparation_regularTree {θ : ℝ} (hθ : 4 < θ) {l : Fin 3 → ℝ}
    (hl : l = pottsFixedMinus θ 0 ∨ l = pottsFreeFixed) :
    let hθ_pos : 0 < θ := by linarith
    let hl_sf := isPottsFSaddle_or_free_of_saddleZero_or_free hθ hl
    ∃ (tB : ℝ) (htB : 0 < tB), ∀ (t : ℝ) (ht : tB ≤ t),
      let μ := timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
        (isRegularOfDegree_regularTreeGraph 3) (isPosSymmetricTransfer_pottsTransfer hθ_pos)
        (mem_simplex_of_saddle_or_free hl_sf) (homRecursion_of_saddle_or_free hθ_pos hl_sf) t
        (htB.le.trans ht)
      ∃ ε > 0, ∀ (Λ : ℕ → Finset (RegularTreeVertex 3)), IsExhaustingSeq Λ →
        ∃ Δ : ℕ → Finset (RegularTreeVertex 3), (∀ n : ℕ, Λ n ⊂ Δ n) ∧
          ∀ η : RegularTreeVertex 3 → Fin 3,
            ε ≤ Filter.liminf (fun n ↦
              |singleSiteCondProb μ (regularTreeRoot 3) (Δ n)
                  (concatConfig (Λ n) η (fun _ ↦ 1)) 1 -
                singleSiteCondProb μ (regularTreeRoot 3) (Δ n)
                  (concatConfig (Λ n) η (fun _ ↦ 2)) 1|) atTop := by
  intro hθ_pos hl_sf
  obtain ⟨tB, htB, hsep⟩ := exists_pottsRootMarginalSeparation_of_saddleZero_or_free
    (regularTreeGraph 3) (isTree_regularTreeGraph 3) (isRegularOfDegree_regularTreeGraph 3)
    (regularTreeRoot 3) hθ hl
  exact ⟨tB, htB, fun t ht ↦ let ⟨ε, hε, hΛ⟩ := hsep t ht;
    ⟨ε, hε, fun Λ hΛ_ex ↦ let ⟨Δ, hΔ, hη⟩ := hΛ Λ hΛ_ex; ⟨Δ, hΔ, fun η ↦ (hη η).2.2.2⟩⟩⟩

/-- Concrete total-badness instantiation on `SimpleGraph.regularTreeGraph 3` across all `f`-saddles
and the free fixed point for `4 < θ`. -/
theorem exists_forall_isBadConfig_potts_regularTree {θ : ℝ} (hθ : 4 < θ) {l : Fin 3 → ℝ}
    (hl : IsPottsFSaddle θ l ∨ l = pottsFreeFixed) :
    let hθ_pos : 0 < θ := by linarith
    ∃ (tB : ℝ) (htB : 0 < tB), ∀ (t : ℝ) (ht : tB ≤ t),
      let μ := timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
        (isRegularOfDegree_regularTreeGraph 3) (isPosSymmetricTransfer_pottsTransfer hθ_pos)
        (mem_simplex_of_saddle_or_free hl) (homRecursion_of_saddle_or_free hθ_pos hl) t
        (htB.le.trans ht)
      (∀ η : RegularTreeVertex 3 → Fin 3, IsBadConfig μ η) ∧ ¬IsQuasilocallyGibbs μ :=
  exists_forall_isBadConfig_potts_of_saddle_or_free (regularTreeGraph 3)
    (isTree_regularTreeGraph 3) (isRegularOfDegree_regularTreeGraph 3) hθ hl

/-- Complete long-time dynamical Gibbs-non-Gibbs summary on `SimpleGraph.regularTreeGraph 3` across
the non-uniqueness regime `θ > 1 + 2 √2`:
1. Every symmetry-breaking `f`-stable state `pottsFixedPlus θ i` recovers quasilocal Gibbsianness
   at large times for all `θ > 1 + 2 √2`.
2. In the intermediate regime `1 + 2 √2 < θ < 4`, the free state `pottsFreeFixed` is `f`-stable and
   recovers quasilocal Gibbsianness at large times.
3. In the low-temperature regime `4 < θ`, both the repelling free state `pottsFreeFixed` and every
   `f`-saddle `pottsFixedMinus θ i` suffer persistent total badness (`∀ η, IsBadConfig`) at all
   sufficiently large times. -/
theorem pottsLongTimeDichotomy_regularTree {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    let hθ_pos : 0 < θ := by linarith [three_lt_one_add_two_mul_sqrt_two.1]
    (∀ i : Fin 3, ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t),
      IsQuasilocallyGibbs (timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
        (isRegularOfDegree_regularTreeGraph 3) (isPosSymmetricTransfer_pottsTransfer hθ_pos)
        (pottsFixedPlus_mem_simplex hθ i) (homRecursion_pottsFixedPlus hθ i) t (htR.trans ht))) ∧
    (θ < 4 → ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t),
      IsQuasilocallyGibbs (timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
        (isRegularOfDegree_regularTreeGraph 3) (isPosSymmetricTransfer_pottsTransfer hθ_pos)
        pottsFreeFixed_mem_simplex (homRecursion_pottsFreeFixed (by linarith [hθ_pos])) t
        (htR.trans ht))) ∧
    (4 < θ →
      (∃ (tB : ℝ) (htB : 0 < tB), ∀ (t : ℝ) (ht : tB ≤ t),
        ∀ η : RegularTreeVertex 3 → Fin 3,
          IsBadConfig (timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
            (isRegularOfDegree_regularTreeGraph 3) (isPosSymmetricTransfer_pottsTransfer hθ_pos)
            pottsFreeFixed_mem_simplex (homRecursion_pottsFreeFixed (by linarith [hθ_pos])) t
            (htB.le.trans ht)) η) ∧
      (∀ i : Fin 3, ∃ (tB : ℝ) (htB : 0 < tB), ∀ (t : ℝ) (ht : tB ≤ t),
        ∀ η : RegularTreeVertex 3 → Fin 3,
          IsBadConfig (timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
            (isRegularOfDegree_regularTreeGraph 3) (isPosSymmetricTransfer_pottsTransfer hθ_pos)
            (pottsFixedMinus_mem_simplex hθ i) (homRecursion_pottsFixedMinus hθ i) t
            (htB.le.trans ht)) η)) := by
  intro hθ_pos
  refine ⟨fun i ↦ exists_quasilocallyGibbs_pottsFixedPlus_regularTree hθ i,
    fun hlt4 ↦ exists_quasilocallyGibbs_pottsFreeFixed_regularTree ⟨hθ, hlt4⟩,
    fun hgt4 ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · obtain ⟨tB, htB, hbad⟩ :=
      exists_forall_isBadConfig_potts_regularTree (l := pottsFreeFixed) hgt4 (Or.inr rfl)
    exact ⟨tB, htB, fun t ht ↦ (hbad t ht).1⟩
  · obtain ⟨tB, htB, hbad⟩ := exists_forall_isBadConfig_potts_regularTree hgt4
      (Or.inl (isPottsFSaddle_pottsFixedMinus hθ (by linarith) i))
    exact ⟨tB, htB, fun t ht ↦ (hbad t ht).1⟩

/-- Concrete intended-domain non-vacuity check at `θ = 5 > 4` on `SimpleGraph.regularTreeGraph 3`:
for both `pottsFixedMinus 5 0` (`l_-^{(1)}`) and `pottsFreeFixed` (`l_free`), every configuration on
the infinite `3`-regular Cayley tree is bad at all sufficiently large times. -/
theorem exists_forall_isBadConfig_potts_five_regularTree :
    let h5 : (0 : ℝ) < 5 := by norm_num
    let h5_sp : 1 + 2 * Real.sqrt 2 < (5 : ℝ) :=
      three_lt_one_add_two_mul_sqrt_two.2.trans (by norm_num)
    (∃ (tB : ℝ) (htB : 0 < tB), ∀ (t : ℝ) (ht : tB ≤ t),
      ∀ η : RegularTreeVertex 3 → Fin 3,
        IsBadConfig (timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
          (isRegularOfDegree_regularTreeGraph 3) (isPosSymmetricTransfer_pottsTransfer h5)
          (pottsFixedMinus_mem_simplex h5_sp 0) (homRecursion_pottsFixedMinus h5_sp 0) t
          (htB.le.trans ht)) η) ∧
    (∃ (tB : ℝ) (htB : 0 < tB), ∀ (t : ℝ) (ht : tB ≤ t),
      ∀ η : RegularTreeVertex 3 → Fin 3,
        IsBadConfig (timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
          (isRegularOfDegree_regularTreeGraph 3) (isPosSymmetricTransfer_pottsTransfer h5)
          pottsFreeFixed_mem_simplex (homRecursion_pottsFreeFixed (by norm_num)) t
          (htB.le.trans ht)) η) := by
  have hdich := pottsLongTimeDichotomy_regularTree
    (three_lt_one_add_two_mul_sqrt_two.2.trans (by norm_num : (4 : ℝ) < 5))
  obtain ⟨hfree, hsad⟩ := hdich.2.2 (by norm_num)
  exact ⟨hsad 0, hfree⟩

end ConcreteCayleyTreeSummary

end Papers.arxiv_2608_14802
