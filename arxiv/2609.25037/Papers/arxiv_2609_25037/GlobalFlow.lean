/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Jiang, "Discrete Concavity of
   Token-Graph Spectral Radii via Lorentzian Semigroups", arXiv:2609.25037,
   https://arxiv.org/abs/2609.25037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.LieTrotter
public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolarize
public import Papers.arxiv_2609_25037.LocalGate

/-!
# Global Lorentzian Heat Flow via Lie–Trotter Product Formula

Formalizes Section 4 (`eq:initial-polynomial`, `eq:global-generator`, `eq:trotter`, `lem:global`,
and `eq:Phi-expansion`) of `main.tex` (`arXiv:2609.25037v1`) inside
`namespace Papers.arxiv_2609_25037`:
1. All-level initial polynomial $\Phi_0(y, z) = \prod_i (y + z_i)$ (`initTokenPoly`), its subset
   and level-slice decompositions, degree bound, and Lorentzianity (`isLorentzian_initTokenPoly`).
2. Global heat flow semigroup `globalHeatFlowMatrix` / `globalHeatFlowPoly`, the global state
   $\Phi_{\vartheta, t}$ (`globalHeatFlowState`), degree bounds, and bounded-operator composition
   (`localGatePoly_comp`).
3. Lie–Trotter approximants (`trotterStepMatrix`, `trotterStepPoly`, `trotterApproxPoly`),
   preservation of Lorentzianity along finite Trotter sweeps, matrix and coefficientwise
   convergence via `Matrix.tendsto_ofFn_prod_exp_div_pow_mulVec`, and closedness of the
   Lorentzian cone yielding `isLorentzian_globalHeatFlowState` (`lem:global`).
4. Exact all-level expansion `globalHeatFlowState_eq_sum` (`eq:Phi-expansion`) and slice coefficient
   formula `coeff_globalHeatFlowState_boundedMultiIdx`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25037

open Filter Topology WeightedGraph
open scoped Matrix

/-! ### 1. All-Level Initial Polynomial -/

section InitialPolynomial

variable {V : Type*}

private lemma hasDegBound_sum {ι I R : Type*} [CommSemiring R] {κ : I → ℕ}
    (s : Finset ι) (g : ι → MvPolynomial I R)
    (hg : ∀ i ∈ s, MvPolynomial.HasDegBound κ (g i)) :
    MvPolynomial.HasDegBound κ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- The all-level initial polynomial `∏ i : V, (y + z_i)` in `MvPolynomial (Option V) ℝ`. -/
noncomputable def initTokenPoly (V : Type*) [Fintype V] : MvPolynomial (Option V) ℝ :=
  ∏ i : V, (MvPolynomial.X none + MvPolynomial.X (some i))

theorem initTokenPoly_def (V : Type*) [Fintype V] :
    initTokenPoly V = ∏ i : V, (MvPolynomial.X none + MvPolynomial.X (some i)) := rfl

/-- Subset expansion of `initTokenPoly V` into `y^{n - |S|} z^S`. -/
theorem initTokenPoly_eq_sum_subsets (V : Type*) [Fintype V] :
    initTokenPoly V =
      ∑ S : Finset V,
        boundedBasisMonomial
          (⟨Fintype.card V - S.card, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, S) := by
  classical
  rw [initTokenPoly_def]
  have hswap : (∏ i : V, (MvPolynomial.X none + MvPolynomial.X (some i) :
      MvPolynomial (Option V) ℝ)) =
      ∏ i ∈ (Finset.univ : Finset V), (MvPolynomial.X (some i) + MvPolynomial.X none) :=
    Finset.prod_congr rfl fun i _ ↦ add_comm _ _
  rw [hswap, Finset.prod_add (fun i : V ↦ (MvPolynomial.X (some i) : MvPolynomial (Option V) ℝ))
    (fun _ : V ↦ (MvPolynomial.X none : MvPolynomial (Option V) ℝ)) Finset.univ,
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
    mul_comm, boundedBasisMonomial_def]

/-- Level-slice expansion of `boundedVecToPoly (levelToBoundedVec hk c)`. -/
theorem boundedVecToPoly_levelToBoundedVec [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V)
    (c : TokenConfig V k → ℝ) :
    boundedVecToPoly (levelToBoundedVec hk c) =
      ∑ S : TokenConfig V k,
        MvPolynomial.C (c S) *
          boundedBasisMonomial
            (⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, S.1) := by
  classical
  let q₀ : Fin (Fintype.card V + 1) :=
    ⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  rw [boundedVecToPoly_def, Fintype.sum_prod_type, Finset.sum_eq_single q₀]
  · have hfilt : (∑ S : Finset V,
        MvPolynomial.C (levelToBoundedVec hk c (q₀, S)) * boundedBasisMonomial (q₀, S)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = k),
          MvPolynomial.C (levelToBoundedVec hk c (q₀, S)) * boundedBasisMonomial (q₀, S) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : S.card = k
      · simp [hS]
      · have hne : (q₀, S).2.card ≠ k := hS
        simp [hS, levelToBoundedVec_apply_of_ne hk c (Or.inr hne)]
    rw [hfilt]
    exact (Finset.sum_bij (fun S _ ↦ S.1)
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      fun S _ ↦ by rw [levelToBoundedVec_apply_slice hk c S]).symm
  · intro q _ hq
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hne : (q, S).1 ≠ q₀ := hq
    simp [levelToBoundedVec_apply_of_ne hk c (Or.inl hne)]
  · intro hq₀; exact absurd (Finset.mem_univ q₀) hq₀

/-- Decomposition of `initTokenPoly V` as the sum of all level-`k` all-ones slices. -/
theorem initTokenPoly_eq_sum_levelToBoundedVec (V : Type*) [Fintype V] :
    initTokenPoly V =
      ∑ k : Fin (Fintype.card V + 1),
        boundedVecToPoly (levelToBoundedVec (Nat.lt_succ_iff.mp k.2) (tokenOnes V k.1)) := by
  classical
  rw [initTokenPoly_eq_sum_subsets]
  simp_rw [boundedVecToPoly_levelToBoundedVec, tokenOnes_apply, map_one, one_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset V)))
    (t := (Finset.univ : Finset (Fin (Fintype.card V + 1))))
    (g := fun S : Finset V ↦ (⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S)⟩ :
      Fin (Fintype.card V + 1)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : Finset.univ.filter (fun S : Finset V ↦
      (⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S)⟩ : Fin (Fintype.card V + 1)) = k) =
      Finset.univ.filter (fun S : Finset V ↦ S.card = k.1) := by
    ext S; simp [Fin.ext_iff]
  rw [hfilt]
  refine (Finset.sum_bij (fun S _ ↦ S.1)
    (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
    fun S _ ↦ ?_).symm
  congr 2; exact Fin.ext (by rw [S.2])

/-- Bounded vector representation of `initTokenPoly V` as a sum of level-`k` all-ones slices. -/
theorem polyToBoundedVec_initTokenPoly (V : Type*) [Fintype V] :
    polyToBoundedVec (initTokenPoly V) =
      ∑ k : Fin (Fintype.card V + 1),
        levelToBoundedVec (Nat.lt_succ_iff.mp k.2) (tokenOnes V k.1) := by
  rw [initTokenPoly_eq_sum_levelToBoundedVec, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ polyToBoundedVec_boundedVecToPoly _

/-- `initTokenPoly V` satisfies the coordinatewise degree bound `tokenKappa V`. -/
theorem hasDegBound_initTokenPoly (V : Type*) [Fintype V] :
    MvPolynomial.HasDegBound (tokenKappa V) (initTokenPoly V) := by
  rw [initTokenPoly_eq_sum_levelToBoundedVec]
  exact hasDegBound_sum Finset.univ _ fun k _ ↦ hasDegBound_boundedVecToPoly _

/-- `initTokenPoly V` is Lorentzian of degree `Fintype.card V`. -/
theorem isLorentzian_initTokenPoly (V : Type*) [Fintype V] :
    (initTokenPoly V).IsLorentzian (Fintype.card V) := by
  rw [initTokenPoly_def]
  have hlin : ∀ i : V, (MvPolynomial.X none + MvPolynomial.X (some i) :
      MvPolynomial (Option V) ℝ).IsLorentzian 1 := fun i ↦
    MvPolynomial.isLorentzian_one_iff.mpr
      ⟨(MvPolynomial.isHomogeneous_X ℝ none).add (MvPolynomial.isHomogeneous_X ℝ (some i)),
        fun m ↦ by
          classical
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
            MvPolynomial.coeff_X]
          split_ifs <;> norm_num⟩
  simpa using MvPolynomial.isLorentzian_finset_prod (Finset.univ : Finset V)
    (fun i ↦ (MvPolynomial.X none + MvPolynomial.X (some i) : MvPolynomial (Option V) ℝ))
    (fun _ ↦ 1) (fun i _ ↦ hlin i)

end InitialPolynomial

/-! ### 2. Global Heat Flow Operator and State -/

section GlobalHeatFlow

variable {V : Type*}

/-- Matrix on `BoundedIdx V` of the global heat flow semigroup `exp(t • L^(ϑ))`. -/
noncomputable def globalHeatFlowMatrix [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    Matrix (BoundedIdx V) (BoundedIdx V) ℝ := by
  classical exact NormedSpace.exp (t • globalGenMatrix w ϑ)

theorem globalHeatFlowMatrix_def [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    globalHeatFlowMatrix w ϑ t = by
      classical exact NormedSpace.exp (t • globalGenMatrix w ϑ) := rfl

/-- Explicit `DecidableEq`-independent evaluation of `globalHeatFlowMatrix`. -/
theorem globalHeatFlowMatrix_eq [Fintype V] [DecidableEq V] (w : V → V → ℝ) (ϑ t : ℝ) :
    globalHeatFlowMatrix w ϑ t = NormedSpace.exp (t • globalGenMatrix w ϑ) := by
  classical rw [globalHeatFlowMatrix_def]; convert rfl

/-- At `t = 0`, `globalHeatFlowMatrix w ϑ 0` is the identity matrix. -/
@[simp]
theorem globalHeatFlowMatrix_zero_time [Fintype V] [DecidableEq V] (w : V → V → ℝ) (ϑ : ℝ) :
    globalHeatFlowMatrix w ϑ 0 = 1 := by
  rw [globalHeatFlowMatrix_eq, zero_smul, NormedSpace.exp_zero]

/-- The global heat flow operator `exp(t • L^(ϑ))` acting on `MvPolynomial (Option V) ℝ`. -/
noncomputable def globalHeatFlowPoly [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    MvPolynomial (Option V) ℝ →ₗ[ℝ] MvPolynomial (Option V) ℝ :=
  boundedVecToPoly ∘ₗ Matrix.mulVecLin (globalHeatFlowMatrix w ϑ t) ∘ₗ polyToBoundedVec

theorem globalHeatFlowPoly_def [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    globalHeatFlowPoly w ϑ t =
      boundedVecToPoly ∘ₗ Matrix.mulVecLin (globalHeatFlowMatrix w ϑ t) ∘ₗ polyToBoundedVec := rfl

/-- The time-`t` global heat flow state `Φ_{ϑ, t} = exp(t • L^(ϑ)) Φ_0`. -/
noncomputable def globalHeatFlowState [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    MvPolynomial (Option V) ℝ :=
  globalHeatFlowPoly w ϑ t (initTokenPoly V)

theorem globalHeatFlowState_def [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    globalHeatFlowState w ϑ t = globalHeatFlowPoly w ϑ t (initTokenPoly V) := rfl

/-- Every polynomial in the image of `globalHeatFlowPoly` satisfies `HasDegBound (tokenKappa V)`.
-/
theorem hasDegBound_globalHeatFlowPoly [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ)
    (f : MvPolynomial (Option V) ℝ) :
    MvPolynomial.HasDegBound (tokenKappa V) (globalHeatFlowPoly w ϑ t f) :=
  hasDegBound_boundedVecToPoly _

/-- `globalHeatFlowState w ϑ t` satisfies `HasDegBound (tokenKappa V)`. -/
theorem hasDegBound_globalHeatFlowState [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) :
    MvPolynomial.HasDegBound (tokenKappa V) (globalHeatFlowState w ϑ t) :=
  hasDegBound_globalHeatFlowPoly w ϑ t (initTokenPoly V)

/-- At `t = 0`, `globalHeatFlowPoly w ϑ 0` acts as the identity on `tokenKappa V`-bounded
polynomials. -/
theorem globalHeatFlowPoly_zero_time [Fintype V] (w : V → V → ℝ) (ϑ : ℝ)
    {f : MvPolynomial (Option V) ℝ} (hf : MvPolynomial.HasDegBound (tokenKappa V) f) :
    globalHeatFlowPoly w ϑ 0 f = f := by
  classical
  rw [globalHeatFlowPoly_def, LinearMap.comp_apply, LinearMap.comp_apply,
    globalHeatFlowMatrix_zero_time, Matrix.mulVecLin_apply, Matrix.one_mulVec,
    boundedVecToPoly_polyToBoundedVec hf]

/-- At `t = 0`, `globalHeatFlowState w ϑ 0 = initTokenPoly V`. -/
@[simp]
theorem globalHeatFlowState_zero_time [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    globalHeatFlowState w ϑ 0 = initTokenPoly V :=
  globalHeatFlowPoly_zero_time w ϑ (hasDegBound_initTokenPoly V)

/-- Composition law for bounded-space linear operators induced by matrices on `BoundedIdx V`. -/
theorem localGatePoly_comp [Fintype V] (M₁ M₂ : Matrix (BoundedIdx V) (BoundedIdx V) ℝ) :
    (boundedVecToPoly ∘ₗ Matrix.mulVecLin M₁ ∘ₗ polyToBoundedVec) ∘ₗ
        (boundedVecToPoly ∘ₗ Matrix.mulVecLin M₂ ∘ₗ polyToBoundedVec) =
      boundedVecToPoly ∘ₗ Matrix.mulVecLin (M₁ * M₂) ∘ₗ polyToBoundedVec := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, polyToBoundedVec_boundedVecToPoly,
    Matrix.mulVec_mulVec]

end GlobalHeatFlow

/-! ### 3. Lie–Trotter Approximants and Lorentzian Preservation -/

section LieTrotterPreservation

variable {V : Type*}

/-- Enumeration equivalence between `Fin ((Fintype.card V).choose 2)` and the `2`-element
subsets of `V`. -/
noncomputable def edgePairEquiv (V : Type*) [Fintype V] :
    Fin ((Fintype.card V).choose 2) ≃
      {e : Finset V // e ∈ (Finset.univ : Finset V).powersetCard 2} := by
  classical
  exact (finCongr (by rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ])).trans
    (Fintype.equivFin {e : Finset V // e ∈ (Finset.univ : Finset V).powersetCard 2}).symm

/-- Every enumerated pair `(edgePairEquiv V j).1` has cardinality `2`. -/
theorem card_edgePairEquiv [Fintype V] (j : Fin ((Fintype.card V).choose 2)) :
    (edgePairEquiv V j).1.card = 2 :=
  (Finset.mem_powersetCard.mp (edgePairEquiv V j).2).2

/-- Single Lie–Trotter sweep matrix over all unordered vertex pairs of `V` at step time `s`. -/
noncomputable def trotterStepMatrix [Fintype V] (w : V → V → ℝ) (ϑ s : ℝ) :
    Matrix (BoundedIdx V) (BoundedIdx V) ℝ := by
  classical
  exact (List.ofFn fun j : Fin ((Fintype.card V).choose 2) ↦
    localGateMatrix (edgePairEquiv V j).1 ϑ (s * edgeSetWeight w (edgePairEquiv V j).1)).prod

theorem trotterStepMatrix_def [Fintype V] (w : V → V → ℝ) (ϑ s : ℝ) :
    trotterStepMatrix w ϑ s = by
      classical
      exact (List.ofFn fun j : Fin ((Fintype.card V).choose 2) ↦
        localGateMatrix (edgePairEquiv V j).1 ϑ
          (s * edgeSetWeight w (edgePairEquiv V j).1)).prod := rfl

/-- Explicit `DecidableEq`-independent evaluation of `trotterStepMatrix`. -/
theorem trotterStepMatrix_eq [Fintype V] [DecidableEq V] (w : V → V → ℝ) (ϑ s : ℝ) :
    trotterStepMatrix w ϑ s =
      (List.ofFn fun j : Fin ((Fintype.card V).choose 2) ↦
        localGateMatrix (edgePairEquiv V j).1 ϑ
          (s * edgeSetWeight w (edgePairEquiv V j).1)).prod := by
  classical rw [trotterStepMatrix_def]; convert rfl

/-- Single Lie–Trotter sweep operator acting on `MvPolynomial (Option V) ℝ`. -/
noncomputable def trotterStepPoly [Fintype V] (w : V → V → ℝ) (ϑ s : ℝ) :
    MvPolynomial (Option V) ℝ →ₗ[ℝ] MvPolynomial (Option V) ℝ :=
  boundedVecToPoly ∘ₗ Matrix.mulVecLin (trotterStepMatrix w ϑ s) ∘ₗ polyToBoundedVec

theorem trotterStepPoly_def [Fintype V] (w : V → V → ℝ) (ϑ s : ℝ) :
    trotterStepPoly w ϑ s =
      boundedVecToPoly ∘ₗ Matrix.mulVecLin (trotterStepMatrix w ϑ s) ∘ₗ polyToBoundedVec := rfl

/-- The `r`-step Lie–Trotter polynomial approximant applied to `initTokenPoly V`. -/
noncomputable def trotterApproxPoly [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) (r : ℕ) :
    MvPolynomial (Option V) ℝ := by
  classical
  exact boundedVecToPoly
    ((trotterStepMatrix w ϑ (t / (r : ℝ)) ^ r) *ᵥ polyToBoundedVec (initTokenPoly V))

theorem trotterApproxPoly_def [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) (r : ℕ) :
    trotterApproxPoly w ϑ t r = by
      classical
      exact boundedVecToPoly
        ((trotterStepMatrix w ϑ (t / (r : ℝ)) ^ r) *ᵥ polyToBoundedVec (initTokenPoly V)) := rfl

/-- Explicit `DecidableEq`-independent evaluation of `trotterApproxPoly`. -/
theorem trotterApproxPoly_eq [Fintype V] [DecidableEq V] (w : V → V → ℝ) (ϑ t : ℝ) (r : ℕ) :
    trotterApproxPoly w ϑ t r =
      boundedVecToPoly
        ((trotterStepMatrix w ϑ (t / (r : ℝ)) ^ r) *ᵥ polyToBoundedVec (initTokenPoly V)) := by
  classical rw [trotterApproxPoly_def]; convert rfl

/-- Every polynomial `trotterApproxPoly w ϑ t r` satisfies `HasDegBound (tokenKappa V)`. -/
theorem hasDegBound_trotterApproxPoly [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) (r : ℕ) :
    MvPolynomial.HasDegBound (tokenKappa V) (trotterApproxPoly w ϑ t r) := by
  classical rw [trotterApproxPoly_eq]; exact hasDegBound_boundedVecToPoly _

private lemma boundedOp_pow_apply [Fintype V] [DecidableEq V]
    (M : Matrix (BoundedIdx V) (BoundedIdx V) ℝ) (r : ℕ) {f : MvPolynomial (Option V) ℝ}
    (hf : MvPolynomial.HasDegBound (tokenKappa V) f) :
    boundedVecToPoly ((M ^ r) *ᵥ polyToBoundedVec f) =
      ((boundedVecToPoly ∘ₗ Matrix.mulVecLin M ∘ₗ polyToBoundedVec) ^ r) f := by
  induction r with
  | zero => simp [boundedVecToPoly_polyToBoundedVec hf]
  | succ r ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, mul_apply_eq_comp, ← ih,
      LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      polyToBoundedVec_boundedVecToPoly]

/-- Operator-power formulation of `trotterApproxPoly w ϑ t r`. -/
theorem trotterApproxPoly_eq_pow [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ) (r : ℕ) :
    trotterApproxPoly w ϑ t r =
      ((trotterStepPoly w ϑ (t / (r : ℝ))) ^ r) (initTokenPoly V) := by
  classical
  rw [trotterApproxPoly_eq, trotterStepPoly_def]
  exact boundedOp_pow_apply _ r (hasDegBound_initTokenPoly V)

private lemma isLorentzian_list_prod_localGateMatrix [Fintype V] [DecidableEq V] {ϑ : ℝ}
    (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (L : List (Finset V × ℝ))
    (hL : ∀ p ∈ L, p.1.card = 2 ∧ 0 ≤ p.2) {d : ℕ} {f : MvPolynomial (Option V) ℝ}
    (hf : f.IsLorentzian d) (hb : MvPolynomial.HasDegBound (tokenKappa V) f) :
    (boundedVecToPoly ((L.map fun p ↦ localGateMatrix p.1 ϑ p.2).prod *ᵥ
      polyToBoundedVec f)).IsLorentzian d := by
  induction L generalizing f with
  | nil => simpa [boundedVecToPoly_polyToBoundedVec hb] using hf
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ∀ q ∈ L, q.1.card = 2 ∧ 0 ≤ q.2 :=
      fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
    have ihf := ih hL' hf hb
    let g := boundedVecToPoly
      ((L.map fun q ↦ localGateMatrix q.1 ϑ q.2).prod *ᵥ polyToBoundedVec f)
    have hge : boundedVecToPoly
        (((p :: L).map fun q ↦ localGateMatrix q.1 ϑ q.2).prod *ᵥ polyToBoundedVec f) =
        localGatePoly p.1 ϑ p.2 g := by
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, localGatePoly_def,
        LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
        polyToBoundedVec_boundedVecToPoly]
    rw [hge]
    exact isLorentzian_localGatePoly hp.1 hp.2 hϑ.1 hϑ.2 ihf (hasDegBound_boundedVecToPoly _)

/-- A single Lie–Trotter sweep `trotterStepPoly w ϑ s` preserves Lorentzianity of any
`tokenKappa V`-bounded polynomial when `w` is a graph weight, `-1 ≤ ϑ ≤ 1`, and `0 ≤ s`. -/
theorem isLorentzian_trotterStepPoly [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ s : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (hs : 0 ≤ s) {d : ℕ} {f : MvPolynomial (Option V) ℝ}
    (hf : f.IsLorentzian d) (hb : MvPolynomial.HasDegBound (tokenKappa V) f) :
    (trotterStepPoly w ϑ s f).IsLorentzian d := by
  classical
  let L : List (Finset V × ℝ) := List.ofFn fun j : Fin ((Fintype.card V).choose 2) ↦
    ((edgePairEquiv V j).1, s * edgeSetWeight w (edgePairEquiv V j).1)
  have hL : ∀ p ∈ L, p.1.card = 2 ∧ 0 ≤ p.2 := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    exact ⟨card_edgePairEquiv j, mul_nonneg hs (edgeSetWeight_nonneg hw _)⟩
  have hprod : trotterStepMatrix w ϑ s = (L.map fun p ↦ localGateMatrix p.1 ϑ p.2).prod := by
    rw [trotterStepMatrix_eq]; dsimp only [L]; rw [List.map_ofFn]; rfl
  rw [trotterStepPoly_def, LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    hprod]
  exact isLorentzian_list_prod_localGateMatrix hϑ L hL hf hb

private lemma isLorentzian_trotterStepMatrix_pow [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {ϑ s : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (hs : 0 ≤ s) (r : ℕ)
    {d : ℕ} {f : MvPolynomial (Option V) ℝ} (hf : f.IsLorentzian d)
    (hb : MvPolynomial.HasDegBound (tokenKappa V) f) :
    (boundedVecToPoly ((trotterStepMatrix w ϑ s ^ r) *ᵥ polyToBoundedVec f)).IsLorentzian d := by
  induction r with
  | zero => simpa [boundedVecToPoly_polyToBoundedVec hb] using hf
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep : boundedVecToPoly (trotterStepMatrix w ϑ s *ᵥ
        ((trotterStepMatrix w ϑ s ^ r) *ᵥ polyToBoundedVec f)) =
        trotterStepPoly w ϑ s
          (boundedVecToPoly ((trotterStepMatrix w ϑ s ^ r) *ᵥ polyToBoundedVec f)) := by
      rw [trotterStepPoly_def, LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
        polyToBoundedVec_boundedVecToPoly]
    rw [hstep]
    exact isLorentzian_trotterStepPoly hw hϑ hs ih (hasDegBound_boundedVecToPoly _)

/-- Every finite-step Lie–Trotter approximant `trotterApproxPoly w ϑ t r` is Lorentzian of
degree `Fintype.card V` when `w` is a graph weight, `-1 ≤ ϑ ≤ 1`, and `0 ≤ t`. -/
theorem isLorentzian_trotterApproxPoly [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) (r : ℕ) :
    (trotterApproxPoly w ϑ t r).IsLorentzian (Fintype.card V) := by
  classical
  rw [trotterApproxPoly_eq]
  exact isLorentzian_trotterStepMatrix_pow hw hϑ (div_nonneg ht (Nat.cast_nonneg r)) r
    (isLorentzian_initTokenPoly V) (hasDegBound_initTokenPoly V)

private lemma sum_edgePairEquiv_smul_localEdgeGenMatrix [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    (∑ j : Fin ((Fintype.card V).choose 2),
      edgeSetWeight w (edgePairEquiv V j).1 • localEdgeGenMatrix (edgePairEquiv V j).1 ϑ) =
      globalGenMatrix w ϑ := by
  classical
  rw [Fintype.sum_equiv (edgePairEquiv V) _
    (fun e : {e : Finset V // e ∈ (Finset.univ : Finset V).powersetCard 2} ↦
      edgeSetWeight w e.1 • localEdgeGenMatrix e.1 ϑ)
    fun _ ↦ rfl]
  rw [Finset.sum_coe_sort ((Finset.univ : Finset V).powersetCard 2)
    (fun e ↦ edgeSetWeight w e • localEdgeGenMatrix e ϑ), ← globalGenMatrix_def]

private lemma trotterStepMatrix_eq_prod_exp [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (ϑ t : ℝ) (r : ℕ) :
    trotterStepMatrix w ϑ (t / (r : ℝ)) =
      (List.ofFn fun j : Fin ((Fintype.card V).choose 2) ↦
        NormedSpace.exp ((t / (r : ℝ)) •
          (edgeSetWeight w (edgePairEquiv V j).1 •
            localEdgeGenMatrix (edgePairEquiv V j).1 ϑ))).prod := by
  rw [trotterStepMatrix_eq]
  exact congrArg List.prod (congrArg List.ofFn
    (funext fun j ↦ by rw [localGateMatrix_eq, smul_smul]))

/-- Matrix Lie–Trotter convergence `trotterStepMatrix w ϑ (t / r) ^ r → globalHeatFlowMatrix w ϑ t`.
-/
theorem tendsto_trotterStepMatrix_pow [Fintype V] [DecidableEq V] (w : V → V → ℝ) (ϑ t : ℝ) :
    Tendsto (fun r : ℕ ↦ trotterStepMatrix w ϑ (t / (r : ℝ)) ^ r) atTop
      (nhds (globalHeatFlowMatrix w ϑ t)) := by
  let F : Fin ((Fintype.card V).choose 2) → Matrix (BoundedIdx V) (BoundedIdx V) ℝ :=
    fun j ↦ edgeSetWeight w (edgePairEquiv V j).1 • localEdgeGenMatrix (edgePairEquiv V j).1 ϑ
  have hlim := Matrix.tendsto_ofFn_prod_exp_div_pow F t
  rw [show (∑ j : Fin ((Fintype.card V).choose 2), F j) = globalGenMatrix w ϑ from
    sum_edgePairEquiv_smul_localEdgeGenMatrix w ϑ, ← globalHeatFlowMatrix_eq] at hlim
  exact hlim.congr fun r ↦ by rw [trotterStepMatrix_eq_prod_exp]

/-- Matrix–vector convergence of the Lie–Trotter approximant on `BoundedIdx V → ℝ`. -/
theorem tendsto_trotterStepMatrix_pow_mulVec [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (ϑ t : ℝ) (v : BoundedIdx V → ℝ) :
    Tendsto (fun r : ℕ ↦ (trotterStepMatrix w ϑ (t / (r : ℝ)) ^ r) *ᵥ v) atTop
      (nhds (globalHeatFlowMatrix w ϑ t *ᵥ v)) := by
  let F : Fin ((Fintype.card V).choose 2) → Matrix (BoundedIdx V) (BoundedIdx V) ℝ :=
    fun j ↦ edgeSetWeight w (edgePairEquiv V j).1 • localEdgeGenMatrix (edgePairEquiv V j).1 ϑ
  have hlim := Matrix.tendsto_ofFn_prod_exp_div_pow_mulVec F t v
  rw [show (∑ j : Fin ((Fintype.card V).choose 2), F j) = globalGenMatrix w ϑ from
    sum_edgePairEquiv_smul_localEdgeGenMatrix w ϑ, ← globalHeatFlowMatrix_eq] at hlim
  exact hlim.congr fun r ↦ by rw [trotterStepMatrix_eq_prod_exp]

/-- Coefficientwise convergence of `trotterApproxPoly w ϑ t r` to `globalHeatFlowState w ϑ t`. -/
theorem tendsto_coeff_trotterApproxPoly [Fintype V] (w : V → V → ℝ) (ϑ t : ℝ)
    (m : Option V →₀ ℕ) :
    Tendsto (fun r : ℕ ↦ (trotterApproxPoly w ϑ t r).coeff m) atTop
      (nhds ((globalHeatFlowState w ϑ t).coeff m)) := by
  classical
  have hvec := tendsto_trotterStepMatrix_pow_mulVec w ϑ t (polyToBoundedVec (initTokenPoly V))
  have hcoord := tendsto_pi_nhds.mp hvec
  have heval : ∀ r : ℕ, (trotterApproxPoly w ϑ t r).coeff m =
      (boundedVecToPoly
        ((trotterStepMatrix w ϑ (t / (r : ℝ)) ^ r) *ᵥ
          polyToBoundedVec (initTokenPoly V))).coeff m := fun r ↦ by
    rw [trotterApproxPoly_eq]
  simp_rw [heval, globalHeatFlowState_def, globalHeatFlowPoly_def, LinearMap.comp_apply,
    Matrix.mulVecLin_apply, coeff_boundedVecToPoly]
  split_ifs with h
  · exact hcoord h.choose
  · exact tendsto_const_nhds

/-- For every graph weight `w`, `-1 ≤ ϑ ≤ 1`, and `t ≥ 0`, the global heat flow state
`globalHeatFlowState w ϑ t` is Lorentzian of degree `Fintype.card V`. -/
theorem isLorentzian_globalHeatFlowState [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) :
    (globalHeatFlowState w ϑ t).IsLorentzian (Fintype.card V) :=
  MvPolynomial.isLorentzian_of_tendsto_coeff
    (Eventually.of_forall fun r ↦ isLorentzian_trotterApproxPoly hw hϑ ht r)
    (tendsto_coeff_trotterApproxPoly w ϑ t)

end LieTrotterPreservation

/-! ### 4. All-Level Expansion -/

section AllLevelExpansion

variable {V : Type*}

/-- Exact all-level expansion of `globalHeatFlowState w ϑ t` in terms of the fixed-level
matrix exponentials `exp(t • H_k^(ϑ)) *ᵥ 1_k`. -/
theorem globalHeatFlowState_eq_sum [Fintype V] [DecidableEq V] (w : V → V → ℝ) (ϑ t : ℝ) :
    globalHeatFlowState w ϑ t =
      ∑ k : Fin (Fintype.card V + 1),
        ∑ S : TokenConfig V k.1,
          MvPolynomial.C
              ((NormedSpace.exp (t • tokenHamiltonian w k.1 ϑ) *ᵥ tokenOnes V k.1) S) *
            boundedBasisMonomial
              (⟨Fintype.card V - k.1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, S.1) := by
  rw [globalHeatFlowState_def, globalHeatFlowPoly_def, LinearMap.comp_apply,
    LinearMap.comp_apply, Matrix.mulVecLin_apply, globalHeatFlowMatrix_eq,
    polyToBoundedVec_initTokenPoly, Matrix.mulVec_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [exp_globalGenMatrix_mulVec_levelToBoundedVec w (Nat.lt_succ_iff.mp k.2) ϑ t
      (tokenOnes V k.1),
    boundedVecToPoly_levelToBoundedVec]

/-- Coefficient extraction on level-`k` basis monomials of `globalHeatFlowState w ϑ t`. -/
theorem coeff_globalHeatFlowState_boundedMultiIdx [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (ϑ t : ℝ) {k : ℕ} (hk : k ≤ Fintype.card V) (S : TokenConfig V k) :
    (globalHeatFlowState w ϑ t).coeff
        (boundedMultiIdx (⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, S.1)) =
      (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k) S := by
  let p₀ : BoundedIdx V := (⟨Fintype.card V - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, S.1)
  have hcoeff : (globalHeatFlowState w ϑ t).coeff (boundedMultiIdx p₀) =
      polyToBoundedVec (globalHeatFlowState w ϑ t) p₀ := rfl
  rw [hcoeff, globalHeatFlowState_def, globalHeatFlowPoly_def, LinearMap.comp_apply,
    LinearMap.comp_apply, Matrix.mulVecLin_apply, polyToBoundedVec_boundedVecToPoly,
    globalHeatFlowMatrix_eq, polyToBoundedVec_initTokenPoly, Matrix.mulVec_sum, Finset.sum_apply]
  have hsingle : ∀ k' : Fin (Fintype.card V + 1),
      (NormedSpace.exp (t • globalGenMatrix w ϑ) *ᵥ
        levelToBoundedVec (Nat.lt_succ_iff.mp k'.2) (tokenOnes V k'.1)) p₀ =
        (levelToBoundedVec (Nat.lt_succ_iff.mp k'.2)
          (NormedSpace.exp (t • tokenHamiltonian w k'.1 ϑ) *ᵥ tokenOnes V k'.1)) p₀ := by
    intro k'
    rw [exp_globalGenMatrix_mulVec_levelToBoundedVec w (Nat.lt_succ_iff.mp k'.2) ϑ t
      (tokenOnes V k'.1)]
  simp_rw [hsingle]
  let k₀ : Fin (Fintype.card V + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  rw [Finset.sum_eq_single k₀]
  · exact levelToBoundedVec_apply_slice hk _ S
  · intro k' _ hne
    have hcard_ne : p₀.2.card ≠ k'.1 := by
      rw [S.2]; exact fun h ↦ hne (Fin.ext h.symm)
    exact levelToBoundedVec_apply_of_ne (Nat.lt_succ_iff.mp k'.2) _ (Or.inr hcard_ne)
  · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀

end AllLevelExpansion

end Papers.arxiv_2609_25037
