module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_02480.ArrangementCounterexamples
public import Papers.arxiv_2604_02480.NeuralNetworkCore

import PaperLib.Topology.PL.Lattice

/-!
# Repaired Expressivity Limitation and `k = 2` Network Characterization

Formalization of the repaired Expressivity Limitation theorem (`\label{thm:EL}`, `lines 701–759`)
and `k = 2` network characterization (`lines 791–804`) of Pragnya Das, *Piecewise Linear Functions
and Neural Network Expressivity via Discriminantal Arrangements* (`arXiv:2604.02480`), together
with non-vacuity verification on `coordPlusSumArr` (`IsDiscriminantalArrangement 3 2
coordPlusSumArr`) and `netCoordPlusSum`.

## Main declarations

- **Repaired Lemma 6.2 and Expressivity Limitation (`\label{thm:EL}`, `lines 701–759`)**:
  - `Papers.arxiv_2604_02480.mobiusTransform_eq_zero_of_dep_indepSupport`,
    `Papers.arxiv_2604_02480.repaired_expressivity_limitation`,
    `Papers.arxiv_2604_02480.repaired_expressivity_limitation_of_chamber`,
    `Papers.arxiv_2604_02480.repaired_expressivity_limitation_of_chamber_maxout`.
- **Non-vacuity witness on `coordPlusSumArr` (`A(3, 2)`)**:
  - `Papers.arxiv_2604_02480.coordPlusSumArr_shifted_cubes_in_chamber`,
    `Papers.arxiv_2604_02480.netCoordPlusSum`,
    `Papers.arxiv_2604_02480.isConformingReLUNetwork_netCoordPlusSum`,
    `Papers.arxiv_2604_02480.setFunOf_netCoordPlusSum_mem_indepSupportSpace`.
- **Repaired `k = 2` network characterization (`lines 791–804`)**:
  - `Papers.arxiv_2604_02480.repaired_k2_network_characterization`,
    `Papers.arxiv_2604_02480.repaired_k2_network_characterization_maxout`,
    `Papers.arxiv_2604_02480.netCoordPlusSum_eq_of_eqOn_card_le_two`.

## Source correspondence

In `main.tex`:

- Section 6.1 (`lines 701–709`): `mobiusTransform_eq_zero_of_dep_indepSupport`.
- Section 6.1 (`lines 710–759`): `repaired_expressivity_limitation`,
  `repaired_expressivity_limitation_of_chamber`,
  `repaired_expressivity_limitation_of_chamber_maxout`, `coordPlusSumArr_shifted_cubes_in_chamber`,
  `netCoordPlusSum`, `isConformingReLUNetwork_netCoordPlusSum`,
  `setFunOf_netCoordPlusSum_mem_indepSupportSpace`.
- Section 6.4 (`lines 791–804`): `repaired_k2_network_characterization`,
  `repaired_k2_network_characterization_maxout`, `netCoordPlusSum_eq_of_eqOn_card_le_two`.

## Formalization Notes

- **Independent-support and chamber-cube conditions (`lines 701–759`, `791–804`)**:
  Verbatim `\label{thm:EL}` and Section 6.4 fail for `netFourTwo` on `fourTwoCounterArr`
  (`A(4, 2)`). Under the repaired independent-support hypothesis
  (`indepSupportSpace (discriminantalMatroid n k)`) or the geometric shifted-cube chamber
  containment condition (`hcubes`), every `A`-conforming ReLU
  or maxout network has Möbius transform supported on subsets of size `≤ k`, and for `k = 2` its
  set function is uniquely determined by subsets of cardinality at most `2`
  (`repaired_expressivity_limitation_of_chamber`, `repaired_k2_network_characterization`),
  instantiated non-vacuously on `coordPlusSumArr` and `netCoordPlusSum`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Repaired Expressivity Limitation -/

section RepairedExpressivity

/-- Repaired Lemma 6.2: when `M.E = Set.univ`, any set function `F` satisfying all shifted circuit
constraints `alphaOp C (T ↦ F (T ∪ R)) = 0` (`C` circuit, `Disjoint C R`) has `mobiusTransform F`
vanishing on every dependent finite set `S`. -/
theorem mobiusTransform_eq_zero_of_dep_indepSupport {α : Type*} [DecidableEq α]
    {M : Matroid α} (hME : M.E = Set.univ) {F : Finset α → ℝ}
    (hshift : ∀ C R : Finset α, M.IsCircuit (C : Set α) → Disjoint C R →
      alphaOp C (fun T ↦ F (T ∪ R)) = 0)
    {S : Finset α} (hdep : M.Dep (S : Set α)) :
    mobiusTransform F S = 0 := by
  have hmem := (mem_indepSupportSpace_iff_shifted_circuits hME F).mpr hshift
  exact (mem_indepSupportSpace_iff_of_ground_univ hME F).mp hmem S hdep.not_indep

/-- Repaired Theorem `\label{thm:EL}`: whenever a CPWL function `f` (in particular, computed by an
`A`-conforming ReLU or maxout network) induces a set function `setFunOf f` in
`indepSupportSpace (discriminantalMatroid n k)`, its Möbius transform vanishes on every subset
`S` with `#S > k`, and `setFunOf f` depends only on interactions of cardinality at most `k`. -/
theorem repaired_expressivity_limitation {n k : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : setFunOf f ∈ indepSupportSpace (discriminantalMatroid n k)) :
    (∀ S : Finset (Fin n), k < #S → mobiusTransform (setFunOf f) S = 0) ∧
      ∀ S : Finset (Fin n),
        setFunOf f S = ∑ T ∈ S.powerset with #T ≤ k, mobiusTransform (setFunOf f) T := by
  refine ⟨fun S hS ↦ ?_, fun S ↦ ?_⟩
  · refine (mem_indepSupportSpace_iff_of_ground_univ
      (discriminantalMatroid_ground n k) _).mp hf S ?_
    rw [discriminantalMatroid_finset_indep_iff]; omega
  · have hzeta := congrFun (zetaTransform_mobiusTransform (setFunOf f)) S
    rw [zetaTransform_apply] at hzeta
    rw [← hzeta, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    by_cases hTk : #T ≤ k
    · rw [ite_eq_left hTk]
    · rw [ite_eq_right hTk]
      refine (mem_indepSupportSpace_iff_of_ground_univ
        (discriminantalMatroid_ground n k) _).mp hf T ?_
      rw [discriminantalMatroid_finset_indep_iff]; exact hTk

private lemma setFunOf_mem_indepSupportSpace_of_chamber {ι : Type*} {n k : ℕ} (hk : 1 ≤ k)
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (hcubes : ∀ C R : Finset (Fin n), #C = k + 1 → Disjoint C R →
      ∃ K : HyperplaneArrangement.FaceOfDim A n,
        ∀ T ⊆ C, indicatorVec (T ∪ R) ∈ closure K.1.1)
    {f : (Fin n → ℝ) → ℝ} (hf : f ∈ arrangementCPWLSubmodule A) :
    setFunOf f ∈ indepSupportSpace (discriminantalMatroid n k) := by
  rw [mem_indepSupportSpace_iff_shifted_circuits (discriminantalMatroid_ground n k)]
  intro C R hC hCR
  rw [discriminantalMatroid_finset_isCircuit_iff] at hC
  obtain ⟨K, hK⟩ := hcubes C R hC hCR
  have hcomp : IsArrangementCompatible A f := (mem_arrangementCPWLSubmodule_iff A f).mp hf
  obtain ⟨g, hg⟩ := hcomp.eqOn_closure K
  let gShift : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    g.comp ((ContinuousAffineMap.id ℝ (Fin n → ℝ)) +
      ContinuousAffineMap.const ℝ (Fin n → ℝ) (indicatorVec R))
  have halpha_eq : alphaOp C (fun T ↦ setFunOf f (T ∪ R)) =
      alphaOp C (setFunOf (fun x ↦ f (x + indicatorVec R))) := by
    rw [alphaOp_apply, alphaOp_apply]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [setFunOf_apply, setFunOf_apply,
      indicatorVec_union_of_disjoint (hCR.mono_left (Finset.mem_powerset.mp hT))]
  rw [halpha_eq]
  refine alphaOp_eq_zero_of_eqOn_affine (C := C) gShift (by omega) ?_
  rintro _ ⟨T, hT, rfl⟩
  have hTC : T ⊆ C := Finset.mem_powerset.mp hT
  have hvec : indicatorVec T + indicatorVec R = indicatorVec (T ∪ R) :=
    (indicatorVec_union_of_disjoint (hCR.mono_left hTC)).symm
  have hshift_eq : gShift (indicatorVec T) = g (indicatorVec T + indicatorVec R) := rfl
  dsimp only
  rw [hshift_eq, hvec]
  exact hg (hK T hTC)

/-- Geometric chamber-cube condition implying `\label{thm:EL}` for every `A`-conforming ReLU
network: if every shifted `(k + 1)`-circuit cube `{1_{T ∪ R} | T ⊆ C}` lies inside a single
full-dimensional chamber closure of `A`, then every `A`-conforming ReLU network output induces a
set function in `indepSupportSpace (discriminantalMatroid n k)`. -/
theorem repaired_expressivity_limitation_of_chamber {ι : Type*} {n k : ℕ} (hk : 1 ≤ k)
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (hcubes : ∀ C R : Finset (Fin n), #C = k + 1 → Disjoint C R →
      ∃ K : HyperplaneArrangement.FaceOfDim A n,
        ∀ T ⊆ C, indicatorVec (T ∪ R) ∈ closure K.1.1)
    {net : ReLUNetwork n 1} (hnet : IsConformingReLUNetwork A net) :
    setFunOf (fun x ↦ net.eval x 0) ∈ indepSupportSpace (discriminantalMatroid n k) :=
  setFunOf_mem_indepSupportSpace_of_chamber hk A hcubes
    (ReLUNetwork.eval_mem_arrangementCPWLSubmodule hnet 0)

/-- Geometric chamber-cube condition implying `\label{thm:EL}` for every `A`-conforming maxout
network. -/
theorem repaired_expressivity_limitation_of_chamber_maxout {ι : Type*} {n k : ℕ} (hk : 1 ≤ k)
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (hcubes : ∀ C R : Finset (Fin n), #C = k + 1 → Disjoint C R →
      ∃ K : HyperplaneArrangement.FaceOfDim A n,
        ∀ T ⊆ C, indicatorVec (T ∪ R) ∈ closure K.1.1)
    {net : MaxoutNetwork n 1} (hnet : IsConformingMaxoutNetwork A net) :
    setFunOf (fun x ↦ net.eval x 0) ∈ indepSupportSpace (discriminantalMatroid n k) :=
  setFunOf_mem_indepSupportSpace_of_chamber hk A hcubes
    (MaxoutNetwork.eval_mem_arrangementCPWLSubmodule hnet 0)

end RepairedExpressivity

/-! ### 2. Non-Vacuity Witness on `coordPlusSumArr` and Repaired `k = 2` Characterization -/

section K2Networks

/-- The discriminantal arrangement `coordPlusSumArr` (`A(3, 2)`) satisfies the chamber-cube
hypothesis of `repaired_expressivity_limitation_of_chamber` and
`repaired_k2_network_characterization`: every shifted cube lies in the closure of the positive
quadrant chamber `{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem coordPlusSumArr_shifted_cubes_in_chamber :
    ∀ C R : Finset (Fin 3), #C = 3 → Disjoint C R →
      ∃ K : HyperplaneArrangement.FaceOfDim coordPlusSumArr 3,
        ∀ T ⊆ C, indicatorVec (T ∪ R) ∈ closure K.1.1 := by
  let p₀ : Fin 3 → ℝ := ![1, 1, 0]
  let F₀ : HyperplaneArrangement.Face coordPlusSumArr :=
    HyperplaneArrangement.faceAt coordPlusSumArr p₀
  have hF₀_eq : F₀.1 = {x : Fin 3 → ℝ | 0 < x 0 ∧ 0 < x 1} := by
    ext x
    simp only [F₀, HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
      funext_iff, HyperplaneArrangement.signVector_apply, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1⟩ i ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1
      simp only [eval_coordPlusSumArr_zero, eval_coordPlusSumArr_one, p₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, sign_one] at h0 h1
      exact ⟨sign_eq_one_iff.mp h0, sign_eq_one_iff.mp h1⟩
    · fin_cases i <;> simp [p₀, sign_eq_one_iff.mpr hx0, sign_eq_one_iff.mpr hx1,
        sign_eq_one_iff.mpr (add_pos hx0 hx1)]
  have hdim : HyperplaneArrangement.faceDim F₀.1 = 3 := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_fin_fun] using HyperplaneArrangement.faceDim_le_finrank F₀.1
    · refine HyperplaneArrangement.le_faceDim_of_openBox (k := 3) (L := LinearMap.id)
        (fun _ _ h ↦ h) (a := fun _ ↦ 1) (b := fun _ ↦ 2) (fun _ ↦ by norm_num) ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [hF₀_eq]
      exact ⟨lt_trans zero_lt_one (hw 0 (Set.mem_univ 0)).1,
        lt_trans zero_lt_one (hw 1 (Set.mem_univ 1)).1⟩
  intro _ R _ _
  refine ⟨⟨F₀, hdim⟩, fun T _ ↦ ?_⟩
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun m : ℕ ↦ indicatorVec (T ∪ R) + (fun _ ↦ 1 / ((m : ℝ) + 1)), fun m ↦ ?_, ?_⟩
  · rw [hF₀_eq]
    have hnonneg : ∀ i : Fin 3, 0 ≤ indicatorVec (T ∪ R) i := fun i ↦ by
      simp only [indicatorVec_apply]; split_ifs <;> norm_num
    have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    exact ⟨add_pos_of_nonneg_of_pos (hnonneg 0) hpos, add_pos_of_nonneg_of_pos (hnonneg 1) hpos⟩
  · have htend : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Filter.Tendsto
        (fun m : ℕ ↦ indicatorVec (T ∪ R) + (fun _ ↦ (1 : ℝ) / ((m : ℝ) + 1)))
        Filter.atTop (nhds (indicatorVec (T ∪ R) + (0 : Fin 3 → ℝ))) :=
      (tendsto_const_nhds (x := indicatorVec (T ∪ R))).add (tendsto_pi_nhds.mpr fun _ ↦ htend)
    rwa [add_zero] at hlim

/-- Non-vacuity witness for `repaired_expressivity_limitation_of_chamber`: a 1-hidden-layer ReLU
network on `coordPlusSumArr` (`IsDiscriminantalArrangement 3 2 coordPlusSumArr`) computing
`x ↦ max 0 (x 0)`. -/
def netCoordPlusSum : ReLUNetwork 3 1 :=
  let L : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
      (fun _ : Fin 1 ↦ (1 : ℝ))).toContinuousAffineMap
  .compReLU (.affine L) (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).toContinuousAffineMap

/-- `netCoordPlusSum` is `coordPlusSumArr`-conforming. -/
theorem isConformingReLUNetwork_netCoordPlusSum :
    IsConformingReLUNetwork coordPlusSumArr netCoordPlusSum := by
  have hc := isDiscriminantalArrangement_coordPlusSumArr.1
  have h0fst : ∀ x : Fin 3 → ℝ, (coordPlusSumArr 0).1 x = x 0 := fun x ↦ by
    have h := (isCentralArrangement_iff coordPlusSumArr).mp hc 0
    have he := eval_coordPlusSumArr_zero x
    rwa [HyperplaneArrangement.eval_def, h, sub_zero] at he
  let L : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
      (fun _ : Fin 1 ↦ (1 : ℝ))).toContinuousAffineMap
  refine isConformingReLUNetwork_of_hidden (prev := .affine L)
    (fun j ↦ by
      fin_cases j
      have hcomp : (fun x : Fin 3 → ℝ ↦ L x 0) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).toContinuousAffineMap :=
        funext fun x ↦ by simp [L]
      exact hcomp ▸ IsArrangementCompatible.continuousAffineMap coordPlusSumArr _)
    (fun i ↦ ?_) _
  fin_cases i
  simpa [L, h0fst] using
    isArrangementCompatible_posPart_hyperplane coordPlusSumArr hc 0 1 (Or.inl rfl)

/-- `setFunOf (fun x ↦ netCoordPlusSum.eval x 0)` lies in `indepSupportSpace
(discriminantalMatroid 3 2)`. -/
theorem setFunOf_netCoordPlusSum_mem_indepSupportSpace :
    setFunOf (fun x ↦ netCoordPlusSum.eval x 0) ∈
      indepSupportSpace (discriminantalMatroid 3 2) :=
  repaired_expressivity_limitation_of_chamber (by decide : 1 ≤ 2) coordPlusSumArr
    coordPlusSumArr_shifted_cubes_in_chamber isConformingReLUNetwork_netCoordPlusSum

/-- Repaired Section 6.4 characterization for `k = 2` (ReLU networks): under the chamber-cube
hypothesis for `k = 2`, any two `A`-conforming ReLU networks agreeing on all subsets of
cardinality at most `2` induce identical set functions everywhere. -/
theorem repaired_k2_network_characterization {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ}
    (hcubes : ∀ C R : Finset (Fin n), #C = 3 → Disjoint C R →
      ∃ K : HyperplaneArrangement.FaceOfDim A n,
        ∀ T ⊆ C, indicatorVec (T ∪ R) ∈ closure K.1.1)
    {net₁ net₂ : ReLUNetwork n 1} (hnet₁ : IsConformingReLUNetwork A net₁)
    (hnet₂ : IsConformingReLUNetwork A net₂)
    (heq : ∀ T : Finset (Fin n), #T ≤ 2 →
      setFunOf (fun x ↦ net₁.eval x 0) T = setFunOf (fun x ↦ net₂.eval x 0) T) :
    setFunOf (fun x ↦ net₁.eval x 0) = setFunOf (fun x ↦ net₂.eval x 0) :=
  indepSupport_unifTwo_eq_of_eqOn
    (repaired_expressivity_limitation_of_chamber (by decide : 1 ≤ 2) A hcubes hnet₁)
    (repaired_expressivity_limitation_of_chamber (by decide : 1 ≤ 2) A hcubes hnet₂) heq

/-- Repaired Section 6.4 characterization for `k = 2` (maxout networks). -/
theorem repaired_k2_network_characterization_maxout {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ}
    (hcubes : ∀ C R : Finset (Fin n), #C = 3 → Disjoint C R →
      ∃ K : HyperplaneArrangement.FaceOfDim A n,
        ∀ T ⊆ C, indicatorVec (T ∪ R) ∈ closure K.1.1)
    {net₁ net₂ : MaxoutNetwork n 1} (hnet₁ : IsConformingMaxoutNetwork A net₁)
    (hnet₂ : IsConformingMaxoutNetwork A net₂)
    (heq : ∀ T : Finset (Fin n), #T ≤ 2 →
      setFunOf (fun x ↦ net₁.eval x 0) T = setFunOf (fun x ↦ net₂.eval x 0) T) :
    setFunOf (fun x ↦ net₁.eval x 0) = setFunOf (fun x ↦ net₂.eval x 0) :=
  indepSupport_unifTwo_eq_of_eqOn
    (repaired_expressivity_limitation_of_chamber_maxout (by decide : 1 ≤ 2) A hcubes hnet₁)
    (repaired_expressivity_limitation_of_chamber_maxout (by decide : 1 ≤ 2) A hcubes hnet₂) heq

/-- Concrete intended-domain application of `repaired_k2_network_characterization` to
`coordPlusSumArr` and `netCoordPlusSum`. -/
theorem netCoordPlusSum_eq_of_eqOn_card_le_two {net₂ : ReLUNetwork 3 1}
    (hnet₂ : IsConformingReLUNetwork coordPlusSumArr net₂)
    (heq : ∀ T : Finset (Fin 3), #T ≤ 2 →
      setFunOf (fun x ↦ netCoordPlusSum.eval x 0) T = setFunOf (fun x ↦ net₂.eval x 0) T) :
    setFunOf (fun x ↦ netCoordPlusSum.eval x 0) = setFunOf (fun x ↦ net₂.eval x 0) :=
  repaired_k2_network_characterization coordPlusSumArr_shifted_cubes_in_chamber
    isConformingReLUNetwork_netCoordPlusSum hnet₂ heq

end K2Networks

end Papers.arxiv_2604_02480

end
