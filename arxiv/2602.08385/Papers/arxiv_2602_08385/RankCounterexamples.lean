module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schrotshamer, Bernd Kolar, Markus
   Schöberl, "Testing Backward-Flatness of Nonlinear Discrete-Time Systems", arXiv:2602.08385,
   https://arxiv.org/abs/2602.08385. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08385.JacobianRank

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Counterexamples to the Unqualified `< m` Rank Bound in Corollary 2

Formalization of the explicit `m`-dimensional counterexamples and universal standard-Lean-axioms
refutations of the unqualified `< m` rank bound in Corollary 2 of
Section 4.2 of Schrotshamer, Kolar, and Schöberl (`arXiv:2602.08385v1`), together with a joint
standing-hypothesis non-vacuity witness for Proposition 1 and Corollary 2.

## Main declarations

- **Pure-delay forward-flat counterexample**: `delayExtendedPlant`, `delayFxCLM`, `delayFuCLM`,
  `delayForwardFlatRep`, `forwardFlat_rank_top_eq_m_counterexample`,
  `forwardFlat_rank_top_eq_m_counterexample_1d`, `forwardFlat_rank_top_eq_m_counterexample_2d`.
- **Associated delay backward-flat counterexample**: `delayAssocFxCLM`, `delayAssocFuCLM`,
  `delayAssocBackwardFlatRep`, `backwardFlat_rank_bottom_eq_m_counterexample`,
  `backwardFlat_rank_bottom_eq_m_counterexample_1d`,
  `backwardFlat_rank_bottom_eq_m_counterexample_2d`.
- **Universal refutations and non-vacuity witness**: `not_cor_flatness_rank_forward_lt_m`,
  `not_cor_flatness_rank_backward_lt_m`, `standing_hypotheses_nonvacuous_witness`.

## Formalization Notes

- **Unqualified `< m` bound in Corollary 2**:
  Corollary 2(i) asserts unconditionally for any forward-flat system that
  `\mathrm{rank}(\partial_{y_{[R_2 - 1]}} F_x) = \mathrm{rank}(\partial_{y_{[R_2]}} F_u) < m`,
  and Corollary 2(ii) asserts the symmetric `< m` bound at `y_{[-R_1]}` for any backward-flat
  system. In general, the rank of `\partial_{y_{[R_2]}} F_u` (resp. `\partial_{y_{[-R_1]}} F_x`)
  is bounded above by `m`, equals `m` iff that slice derivative is injective, and is `< m` iff
  that slice derivative fails to be injective (`cor_flatness_rank_forward_lt_m`,
  `rank_jacSliceFx_bottom_eq_rank_jacSliceG_bottom`). While `< m` holds in Example 1 (`R_1 =
  (3, 2)` where the highest-shift coordinates enter through a rank-`1` combination), it fails
  whenever each input/state component is parameterized independently by its own extremal shift,
  e.g., for the pure delay system `x^+ = u` (`R_2 = (1, \dots, 1)`) and its time-mirrored
  associated system (`R_1 = (1, \dots, 1)`), where the slice Jacobians equal `I_m` of rank `m`.
  All refutations and witnesses here use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_08385

open Filter Function Matrix Set Topology

/-! ### Counterexamples to the Unqualified `< m` Bound in Corollary 2 -/

section Counterexamples

/-- `m`-dimensional one-step pure delay plant `x^+ = u`, `y = x`, extended by `\zeta = x`. -/
noncomputable abbrev delayExtendedPlant := @Dynamics.DiscreteTime.delayExtendedPlant
/-- Continuous linear map extracting the `0`-th jet slice `w \mapsto (j \mapsto w_{j, 0})`. -/
abbrev delayFxCLM := @Dynamics.DiscreteTime.delayFxCLM
/-- Continuous linear map extracting the `1`-st jet slice `w \mapsto (j \mapsto w_{j, 1})`. -/
abbrev delayFuCLM := @Dynamics.DiscreteTime.delayFuCLM
/-- Canonical forward-flat representation (`Q₁ = 0, Q₂ = 0, R₁ = 0, R₂ = (1, ..., 1)`) of the
`m`-dimensional pure delay plant `x^+ = u` with flat output `y = x` around `(0, 0)`. -/
noncomputable abbrev delayForwardFlatRep (m : ℕ) :
    FlatRepresentation (delayExtendedPlant m) 0 0 0 0 0 (fun _ ↦ 1) :=
  Dynamics.DiscreteTime.delayForwardFlatRep m 0

/-- **General `m`-input counterexample to the unqualified `< m` bound in Corollary 2(i)**. -/
theorem forwardFlat_rank_top_eq_m_counterexample (m : ℕ) :
    IsForwardFlatAt (delayExtendedPlant m) 0 0 ∧
    (jacSliceFx (delayForwardFlatRep m) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ) - 1) 0)
      0 (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = m ∧
    (jacSliceFu (delayForwardFlatRep m) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ)) 0)
      (fun _ ↦ 1) (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = m := by
  refine ⟨(isForwardFlatAt_iff _ _ _).mpr ⟨0, fun _ ↦ 1, ⟨delayForwardFlatRep m⟩⟩, ?_, ?_⟩
  · have hmat : jacSliceFx (delayForwardFlatRep m) (trajJet (fun _ ↦ 0)
        (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ) - 1) 0)
        0 (fun _ ↦ by simp) (fun _ ↦ by simp) = 1 := by
      ext i j; rw [jacSliceFx_apply]; dsimp only [delayForwardFlatRep]
      rw [Dynamics.DiscreteTime.delayForwardFlatRep_Fx, (delayFxCLM m).hasFDerivAt.fderiv]
      simp [delayFxCLM, Dynamics.DiscreteTime.delayFxCLM_apply, sliceInject_apply,
        Matrix.one_apply, Pi.single_apply]
    rw [hmat, Matrix.rank_one, Fintype.card_fin]
  · have hmat : jacSliceFu (delayForwardFlatRep m) (trajJet (fun _ ↦ 0)
        (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ)) 0)
        (fun _ ↦ 1) (fun _ ↦ by simp) (fun _ ↦ by simp) = 1 := by
      ext i j; rw [jacSliceFu_apply]; dsimp only [delayForwardFlatRep]
      rw [Dynamics.DiscreteTime.delayForwardFlatRep_Fu, (delayFuCLM m).hasFDerivAt.fderiv]
      simp [delayFuCLM, Dynamics.DiscreteTime.delayFuCLM_apply, sliceInject_apply,
        Matrix.one_apply, Pi.single_apply]
    rw [hmat, Matrix.rank_one, Fintype.card_fin]

/-- **1-input counterexample to the unqualified `< m` bound in Corollary 2(i)** (`n = m = 1`). -/
theorem forwardFlat_rank_top_eq_m_counterexample_1d :
    IsForwardFlatAt (delayExtendedPlant 1) 0 0 ∧
    (jacSliceFx (delayForwardFlatRep 1) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((0 : Fin 1 → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ) - 1) 0)
      0 (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = 1 ∧
    (jacSliceFu (delayForwardFlatRep 1) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((0 : Fin 1 → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ)) 0)
      (fun _ ↦ 1) (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = 1 :=
  forwardFlat_rank_top_eq_m_counterexample 1

/-- **2-input counterexample to the unqualified `< m` bound in Corollary 2(i)** (`n = m = 2`). -/
theorem forwardFlat_rank_top_eq_m_counterexample_2d :
    IsForwardFlatAt (delayExtendedPlant 2) 0 0 ∧
    (jacSliceFx (delayForwardFlatRep 2) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ) - 1) 0)
      0 (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = 2 ∧
    (jacSliceFu (delayForwardFlatRep 2) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ ((1 : ℕ) : ℤ)) 0)
      (fun _ ↦ 1) (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = 2 :=
  forwardFlat_rank_top_eq_m_counterexample 2

/-- Continuous linear map extracting the `(-1)`-st jet slice for the associated delay plant. -/
def delayAssocFxCLM (m : ℕ) :
    ShiftJet m (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
      (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) →L[ℝ] (Fin m → ℝ) where
  toFun w j := w ⟨j, -1, by simp, by simp⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (⟨j, -1, by simp, by simp⟩ : ShiftIndex m _ _)

@[simp]
theorem delayAssocFxCLM_apply (m : ℕ)
    (w : ShiftJet m (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
      (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1)) (j : Fin m) :
    delayAssocFxCLM m w j = w ⟨j, -1, by simp, by simp⟩ := by
  rfl

/-- Continuous linear map extracting the `0`-th jet slice for the associated delay plant. -/
def delayAssocFuCLM (m : ℕ) :
    ShiftJet m (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
      (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) →L[ℝ] (Fin m → ℝ) where
  toFun w j := w ⟨j, 0, by simp, by simp⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (⟨j, 0, by simp, by simp⟩ : ShiftIndex m _ _)

@[simp]
theorem delayAssocFuCLM_apply (m : ℕ)
    (w : ShiftJet m (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
      (fun j ↦ ((0 : Fin m → ℕ) j : ℤ))) (j : Fin m) :
    delayAssocFuCLM m w j = w ⟨j, 0, by simp, by simp⟩ := by
  rfl

/-- Canonical backward-flat representation (`Q₁ = 0, Q₂ = 0, R₁ = (1, ..., 1), R₂ = 0`) of the
time-mirrored associated delay plant `(delayExtendedPlant m).associated` around `(0, 0)`. -/
noncomputable def delayAssocBackwardFlatRep (m : ℕ) :
    FlatRepresentation (delayExtendedPlant m).associated 0 0 0 0 (fun _ ↦ 1) 0 where
  stateNbhd := Set.univ; inputNbhd := Set.univ; extNbhd := Set.univ
  fxNbhd := Set.univ; flatNbhd := Set.univ
  isOpen_stateNbhd := isOpen_univ; isOpen_inputNbhd := isOpen_univ; isOpen_extNbhd := isOpen_univ
  isOpen_fxNbhd := isOpen_univ; isOpen_flatNbhd := isOpen_univ
  x₀_mem_stateNbhd := trivial; u₀_mem_inputNbhd := trivial; g_mem_extNbhd := trivial
  nbhd_subset_domain _ _ := by
    rw [associated_domain, Dynamics.DiscreteTime.delayExtendedPlant_codomain]; trivial
  φ _ _ v _ := v; Fx := delayAssocFxCLM m; Fu := delayAssocFuCLM m
  contDiffOn_φ :=
    ((contDiff_snd (𝕜 := ℝ)).comp ((contDiff_fst (𝕜 := ℝ)).comp contDiff_snd)).contDiffOn
  contDiffOn_Fx := (delayAssocFxCLM m).contDiff.contDiffOn
  contDiffOn_Fu := (delayAssocFuCLM m).contDiff.contDiffOn
  flatNbhd_compat _ _ := ⟨trivial, trivial⟩; Fx_mem_stateNbhd _ _ := trivial
  eq_consistent := ⟨trivial,
    by
      ext j; dsimp only [delayAssocFxCLM]
      change (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by simp)
        (trajJet (fun _ ↦ (0 : Fin m → ℝ)) (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
          (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0)) ⟨j, -1, by simp, by simp⟩ = (0 : Fin m → ℝ) j
      rw [shiftJetProj_apply (A := fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
        (B := fun j ↦ ((0 : Fin m → ℕ) j : ℤ))
        (A' := fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
        (B' := fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) (fun _ ↦ le_rfl) (fun j ↦ by simp)
        (trajJet (fun _ ↦ (0 : Fin m → ℝ)) (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
          (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0) j (-1) ⟨by simp, by simp⟩, trajJet_apply],
    by ext j; simp⟩
  traj_to_flat_Fx t₀ z v η htraj _ _ := by
    refine ⟨trivial, ?_⟩; ext j
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact j.elim0
    · rw [Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff] at htraj
      have h1 : (Finset.univ.sup fun _ : Fin m ↦ (1 : ℕ)) = 1 := le_antisymm
        (Finset.sup_le fun _ _ ↦ le_rfl) (Finset.le_sup (f := fun _ ↦ 1) (Finset.mem_univ ⟨0, hm⟩))
      have h0 : (Finset.univ.sup (0 : Fin m → ℕ)) = 0 := by simp
      have hstep := (htraj (t₀ - 1) (by rw [h1, h0]; omega) (by rw [h0]; simp)).2.1
      rw [associated_f, Dynamics.DiscreteTime.delayExtendedPlant_ψx, sub_add_cancel] at hstep
      dsimp only [delayAssocFxCLM]; change trajJet v _ _ t₀ ⟨j, -1, by simp, by simp⟩ = z t₀ j
      rw [trajJet_apply]; convert congrFun hstep.symm j using 2; ring
  traj_to_flat t₀ z v η htraj _ := by
    refine ⟨trivial, ?_, by ext j; simp⟩; ext j
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact j.elim0
    · rw [Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff] at htraj
      have h1 : (Finset.univ.sup fun _ : Fin m ↦ (1 : ℕ)) = 1 := le_antisymm
        (Finset.sup_le fun _ _ ↦ le_rfl) (Finset.le_sup (f := fun _ ↦ 1) (Finset.mem_univ ⟨0, hm⟩))
      have h0 : (Finset.univ.sup (0 : Fin m → ℕ)) = 0 := by simp
      have hstep := (htraj (t₀ - 1) (by rw [h1, h0]; omega) (by rw [h0]; simp)).2.1
      rw [associated_f, Dynamics.DiscreteTime.delayExtendedPlant_ψx, sub_add_cancel] at hstep
      dsimp only [delayAssocFxCLM]; change trajJet v _ _ t₀ ⟨j, -1, by simp, by simp⟩ = z t₀ j
      rw [trajJet_apply]; convert congrFun hstep.symm j using 2; ring
  flat_to_step t₀ y _ _ := by
    refine ⟨by rw [associated_domain, Dynamics.DiscreteTime.delayExtendedPlant_codomain]; trivial,
      ?_, trivial, trivial, trivial⟩
    ext j; simp [Dynamics.DiscreteTime.delayExtendedPlant_ψx]
  flat_to_output t₀ y _ := by ext j; simp

@[simp]
theorem delayAssocBackwardFlatRep_Fx (m : ℕ) :
    (delayAssocBackwardFlatRep m).Fx = delayAssocFxCLM m := by
  rfl

@[simp]
theorem delayAssocBackwardFlatRep_Fu (m : ℕ) :
    (delayAssocBackwardFlatRep m).Fu = delayAssocFuCLM m := by
  rfl

@[simp]
theorem delayAssocBackwardFlatRep_φ (m : ℕ) :
    (delayAssocBackwardFlatRep m).φ = fun _ _ v _ ↦ v := by
  rfl

@[simp]
theorem delayAssocBackwardFlatRep_eqOutput (m : ℕ) :
    (delayAssocBackwardFlatRep m).eqOutput = 0 := by
  rw [Dynamics.DiscreteTime.FlatRepresentation.eqOutput_def]; rfl

/-- **General `m`-input counterexample to the unqualified `< m` bound in Corollary 2(ii)**. -/
theorem backwardFlat_rank_bottom_eq_m_counterexample (m : ℕ) :
    IsBackwardFlatAt (delayExtendedPlant m).associated 0 0 ∧
    (jacSliceFx (delayAssocBackwardFlatRep m) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
      (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) 0)
      (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = m ∧
    (jacSliceG (delayAssocBackwardFlatRep m) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
      (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0)
      (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = m := by
  refine ⟨(isBackwardFlatAt_iff _ _ _).mpr ⟨0, fun _ ↦ 1, ⟨delayAssocBackwardFlatRep m⟩⟩, ?_, ?_⟩
  · have hmat : jacSliceFx (delayAssocBackwardFlatRep m) (trajJet (fun _ ↦ 0)
        (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) 0)
        (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp) = 1 := by
      ext i j
      rw [jacSliceFx_apply, delayAssocBackwardFlatRep_Fx, (delayAssocFxCLM m).hasFDerivAt.fderiv]
      dsimp only [delayAssocFxCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      change (sliceInject (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
        (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)
        (Pi.single j 1)) ⟨i, -1, by simp, by simp⟩ = (1 : Matrix (Fin m) (Fin m) ℝ) i j
      rw [sliceInject_apply_same (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
        (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)
        (Pi.single j 1) i ⟨by simp, by simp⟩, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hmat, Matrix.rank_one, Fintype.card_fin]
  · have hmat : jacSliceG (delayAssocBackwardFlatRep m) (trajJet (fun _ ↦ 0)
        (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0)
        (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp) = 1 := by
      ext i j
      let L : ShiftJet m (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
          (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) →L[ℝ] (Fin m → ℝ) :=
        (delayAssocFxCLM m).comp (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by simp))
      have hfun : (fun w' ↦ (delayExtendedPlant m).associated.g
          ((delayAssocBackwardFlatRep m).Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w'))
          ((delayAssocBackwardFlatRep m).Fu w')) = L := by
        ext w' k
        rw [delayAssocBackwardFlatRep_Fx, delayAssocBackwardFlatRep_Fu,
          associated_g, Dynamics.DiscreteTime.delayExtendedPlant_ψu]; rfl
      rw [jacSliceG_apply, hfun, L.hasFDerivAt.fderiv]
      have hL_apply : L (sliceInject (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
          (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)
          (Pi.single j 1)) i = if i = j then (1 : ℝ) else 0 := by
        dsimp only [L, ContinuousLinearMap.comp_apply, delayAssocFxCLM,
          ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        change (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by simp) (sliceInject
          (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ))
          (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp) (Pi.single j 1)))
          ⟨i, -1, by simp, by simp⟩ = if i = j then (1 : ℝ) else 0
        rw [shiftJetProj_apply (A := fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
          (B := fun j ↦ ((0 : Fin m → ℕ) j : ℤ))
          (A' := fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
          (B' := fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) (fun _ ↦ le_rfl) (fun j ↦ by simp)
          (sliceInject (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
            (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)
            (Pi.single j 1)) i (-1) ⟨by simp, by simp⟩,
          sliceInject_apply_same (fun j ↦ -((fun _ : Fin m ↦ (1 : ℕ)) j : ℤ))
            (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)
            (Pi.single j 1) i ⟨by simp, by simp⟩, Pi.single_apply, eq_comm]
      rw [hL_apply, Matrix.one_apply]
    rw [hmat, Matrix.rank_one, Fintype.card_fin]

/-- **1-input counterexample to the unqualified `< m` bound in Corollary 2(ii)** (`n = m = 1`). -/
theorem backwardFlat_rank_bottom_eq_m_counterexample_1d :
    IsBackwardFlatAt (delayExtendedPlant 1).associated 0 0 ∧
    (jacSliceFx (delayAssocBackwardFlatRep 1) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((fun _ : Fin 1 ↦ (1 : ℕ)) j : ℤ)) (fun j ↦ ((0 : Fin 1 → ℕ) j : ℤ) - 1) 0)
      (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = 1 ∧
    (jacSliceG (delayAssocBackwardFlatRep 1) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((fun _ : Fin 1 ↦ (1 : ℕ)) j : ℤ)) (fun j ↦ ((0 : Fin 1 → ℕ) j : ℤ)) 0)
      (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = 1 :=
  backwardFlat_rank_bottom_eq_m_counterexample 1

/-- **2-input counterexample to the unqualified `< m` bound in Corollary 2(ii)** (`n = m = 2`). -/
theorem backwardFlat_rank_bottom_eq_m_counterexample_2d :
    IsBackwardFlatAt (delayExtendedPlant 2).associated 0 0 ∧
    (jacSliceFx (delayAssocBackwardFlatRep 2) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((fun _ : Fin 2 ↦ (1 : ℕ)) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) 0)
      (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = 2 ∧
    (jacSliceG (delayAssocBackwardFlatRep 2) (trajJet (fun _ ↦ 0)
      (fun j ↦ -((fun _ : Fin 2 ↦ (1 : ℕ)) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ)) 0)
      (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp)).rank = 2 :=
  backwardFlat_rank_bottom_eq_m_counterexample 2

/-- **Universal refutation of Corollary 2(i)'s unqualified `< m` bound** under standard Lean
axioms, proved from the non-degenerate 2-input pure delay system `delayExtendedPlant 2`
(`n = 2 ≥ 1`, `m = 2 ≥ 1`, equilibrium `(0, 0)`). -/
theorem not_cor_flatness_rank_forward_lt_m :
    ¬ ∀ {n m : ℕ} (_hn : 1 ≤ n) (_hm : 1 ≤ m) (E : ExtendedPlant n m)
        (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
        (_heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
        {Q₂ R₂ : Fin m → ℕ} (F : FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂),
      (jacSliceFx F
        (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -((0 : Fin m → ℕ) j : ℤ))
          (fun j ↦ (R₂ j : ℤ) - 1) 0)
        (fun j ↦ (R₂ j : ℤ) - 1) (fun j ↦ by have := F.one_le_R2_of_forward j; simp; omega)
        (fun _ ↦ le_rfl)).rank < m := by
  intro h
  have heq0 : IsEquilibrium (delayExtendedPlant 2).toDiscretePlant 0 0 :=
    (Dynamics.DiscreteTime.isEquilibrium_iff (delayExtendedPlant 2).toDiscretePlant 0 0).mpr
      ⟨trivial, rfl⟩
  have hlt := h (by decide) (by decide) (delayExtendedPlant 2) 0 0 heq0 (delayForwardFlatRep 2)
  have heq := (forwardFlat_rank_top_eq_m_counterexample 2).2.1
  have hφ : (delayForwardFlatRep 2).eqOutput = 0 := by
    rw [Dynamics.DiscreteTime.FlatRepresentation.eqOutput_def]; rfl
  have hmat : jacSliceFx (delayForwardFlatRep 2)
        (trajJet (fun _ ↦ (delayForwardFlatRep 2).eqOutput) (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((fun _ : Fin 2 ↦ (1 : ℕ)) j : ℤ) - 1) 0)
        (fun j ↦ ((fun _ : Fin 2 ↦ (1 : ℕ)) j : ℤ) - 1)
        (fun j ↦ by have := (delayForwardFlatRep 2).one_le_R2_of_forward j; simp)
        (fun _ ↦ le_rfl) =
      jacSliceFx (delayForwardFlatRep 2) (trajJet (fun _ ↦ 0) (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
        (fun _ ↦ ((1 : ℕ) : ℤ) - 1) 0) 0 (fun _ ↦ by simp) (fun _ ↦ by simp) := by
    ext i j; rw [jacSliceFx_apply, jacSliceFx_apply, hφ]; simp [sliceInject_apply]
  rw [hmat, heq] at hlt; omega

/-- **Universal refutation of Corollary 2(ii)'s unqualified `< m` bound** under standard Lean
axioms, proved from the time-mirrored 2-input delay system `(delayExtendedPlant 2).associated`
(`n = 2 ≥ 1`, `m = 2 ≥ 1`, equilibrium `(0, 0)`). -/
theorem not_cor_flatness_rank_backward_lt_m :
    ¬ ∀ {n m : ℕ} (_hn : 1 ≤ n) (_hm : 1 ≤ m) (E : ExtendedPlant n m)
        (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
        (_heq : IsEquilibrium E.toDiscretePlant x₀ u₀)
        {Q₁ R₁ : Fin m → ℕ} (F : FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0),
      (jacSliceFx F
        (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ))
          (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) 0) (fun j ↦ -(R₁ j : ℤ)) (fun _ ↦ le_rfl)
        (fun j ↦ by have := F.one_le_R1_of_backward j; simp; omega)).rank < m := by
  intro h
  have heq0 : IsEquilibrium (delayExtendedPlant 2).associated.toDiscretePlant 0 0 :=
    (Dynamics.DiscreteTime.isEquilibrium_iff
      (delayExtendedPlant 2).associated.toDiscretePlant 0 0).mpr
      ⟨by rw [associated_domain, Dynamics.DiscreteTime.delayExtendedPlant_codomain]; trivial,
        by simp [Dynamics.DiscreteTime.delayExtendedPlant_ψx]⟩
  have hlt := h (by decide) (by decide) (delayExtendedPlant 2).associated 0 0 heq0
    (delayAssocBackwardFlatRep 2)
  have heq := (backwardFlat_rank_bottom_eq_m_counterexample 2).2.1
  have hφ := delayAssocBackwardFlatRep_eqOutput 2
  have hmat : jacSliceFx (delayAssocBackwardFlatRep 2)
        (trajJet (fun _ ↦ (delayAssocBackwardFlatRep 2).eqOutput)
          (fun j ↦ -((fun _ : Fin 2 ↦ (1 : ℕ)) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) 0)
        (fun j ↦ -((fun _ : Fin 2 ↦ (1 : ℕ)) j : ℤ)) (fun _ ↦ le_rfl)
        (fun j ↦ by have := (delayAssocBackwardFlatRep 2).one_le_R1_of_backward j; simp) =
      jacSliceFx (delayAssocBackwardFlatRep 2) (trajJet (fun _ ↦ 0)
        (fun j ↦ -((fun _ : Fin 2 ↦ (1 : ℕ)) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) 0)
        (fun _ ↦ -1) (fun _ ↦ by simp) (fun _ ↦ by simp) := by
    ext i j; rw [jacSliceFx_apply, jacSliceFx_apply, hφ]; simp
  rw [hmat, heq] at hlt; omega

/-- Joint standing-hypothesis non-vacuity witness for Proposition 1 and Corollary 2 (`n = m = 2`,
non-trivial `n, m ≥ 1`, `E.f` submersive, `E.g` full column rank, equilibrium `(0, 0)`, and
both forward-flatness of `delayExtendedPlant 2` and backward-flatness of
`(delayExtendedPlant 2).associated`). -/
theorem standing_hypotheses_nonvacuous_witness :
    (1 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ)) ∧
      IsEquilibrium (delayExtendedPlant 2).toDiscretePlant 0 0 ∧
      IsEquilibrium (delayExtendedPlant 2).associated.toDiscretePlant 0 0 ∧
      IsForwardFlatAt (delayExtendedPlant 2) 0 0 ∧
      IsBackwardFlatAt (delayExtendedPlant 2).associated 0 0 :=
  ⟨⟨by decide, by decide⟩,
    (Dynamics.DiscreteTime.isEquilibrium_iff (delayExtendedPlant 2).toDiscretePlant 0 0).mpr
      ⟨trivial, rfl⟩,
    (Dynamics.DiscreteTime.isEquilibrium_iff
      (delayExtendedPlant 2).associated.toDiscretePlant 0 0).mpr
      ⟨by rw [associated_domain, Dynamics.DiscreteTime.delayExtendedPlant_codomain]; trivial,
        by simp [Dynamics.DiscreteTime.delayExtendedPlant_ψx]⟩,
    (forwardFlat_rank_top_eq_m_counterexample 2).1,
    (backwardFlat_rank_bottom_eq_m_counterexample 2).1⟩

end Counterexamples
end Papers.arxiv_2602_08385
