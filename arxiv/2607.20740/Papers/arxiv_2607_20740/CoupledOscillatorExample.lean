module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Krhac, Frederic P. Schuller,
   "High-resolution decomposition of canonical Hamiltonian systems", arXiv:2607.20740 (v1),
   https://arxiv.org/abs/2607.20740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20740.InterconnectionRefinement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Coupled `$N = 2$` Canonical Harmonic Oscillator Instantiation

This module instantiates the high-resolution decomposition and topological interconnection network
from `HighResDirac.lean` and `InterconnectionRefinement.lean` on the genuine canonical phase space
`T^*(\mathbb{R} \times \mathbb{R})` with coupled Hamiltonian
`H(q_0, q_1, p_0, p_1) = \frac{1}{2}(p_0^2 + q_0^2 + p_1^2 + q_1^2) + 3 q_0 q_1`.

## Main declarations

- `Papers.«arxiv-2607.20740».coupledOscillatorHamiltonian`,
  `Papers.«arxiv-2607.20740».coupledOscillatorTrajectory`,
  `Papers.«arxiv-2607.20740».coupledOscillatorHamiltonian_zero`,
  `Papers.«arxiv-2607.20740».coupledOscillator_rankTwo_energy`,
  `Papers.«arxiv-2607.20740».coupledOscillator_isHamiltonianTrajectory`,
  `Papers.«arxiv-2607.20740».coupledOscillator_mem_interconnectedDiracSet`.

## Source correspondence

- `main.tex`: Sections 4.1–4.4 (`\label{hiresDleaner}`,
  `\label{totD}`).
-/

@[expose] public section

noncomputable section

open Bundle Finset Manifold TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2607_20740

/-! ### Non-vacuity instantiation: coupled `$N = 2$` canonical harmonic oscillator -/

section CoupledOscillator

/-- Coupled `$N = 2$` harmonic oscillator Hamiltonian on `T^*(\mathbb{R} \times \mathbb{R})`:
`H(q_0, q_1, p_0, p_1) = \frac{1}{2}(p_0^2 + q_0^2 + p_1^2 + q_1^2) + 3 q_0 q_1`. -/
def coupledOscillatorHamiltonian
    (z : CotangentBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (∀ _ : Fin 2, ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ((z.2 (Pi.single 0 1)) ^ 2 + (z.proj 0) ^ 2 +
    (z.2 (Pi.single 1 1)) ^ 2 + (z.proj 1) ^ 2) + 3 * (z.proj 0) * (z.proj 1)

/-- Symmetric normal-mode trajectory `(q_0(t), q_1(t)) = (\cos(2t), \cos(2t))`,
`(p_0(t), p_1(t)) = (-2\sin(2t), -2\sin(2t))` for the coupled oscillator
(`\omega^2 = 1 + 3 = 4`). -/
def coupledOscillatorTrajectory (t : ℝ) :
    CotangentBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (∀ _ : Fin 2, ℝ) :=
  TotalSpace.mk' ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ)
    (fun _ : Fin 2 ↦ Real.cos (2 * t))
    ((-2 * Real.sin (2 * t)) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))

private lemma cotangentBundleMerge_snd_apply_real2
    (x : SplitPhaseSpace (fun _ : Fin 2 ↦ 𝓘(ℝ)) (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    (cotangentBundleMerge (fun _ : Fin 2 ↦ 𝓘(ℝ)) (fun _ : Fin 2 ↦ ℝ) x).2
      (Pi.single i (1 : ℝ)) = (x i).2 (1 : ℝ) := by
  change ((mergeCotangentPullback (fun _ : Fin 2 ↦ 𝓘(ℝ)) (fun _ : Fin 2 ↦ ℝ)
      (fun n ↦ (x n).proj)) (fun n ↦ (x n).snd))
    (show TangentSpace (totalConfigModel (fun _ : Fin 2 ↦ 𝓘(ℝ))) (fun n ↦ (x n).proj) from
      Pi.single i (1 : ℝ)) = _
  rw [mergeCotangentPullback_apply]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two]
    have h0 :
        tangentPiProj (fun _ : Fin 2 ↦ 𝓘(ℝ)) (fun _ : Fin 2 ↦ ℝ) (u := fun n ↦ (x n).proj)
          (Pi.single 0 1) 0 = (1 : ℝ) :=
      rfl
    have h1 :
        tangentPiProj (fun _ : Fin 2 ↦ 𝓘(ℝ)) (fun _ : Fin 2 ↦ ℝ) (u := fun n ↦ (x n).proj)
          (Pi.single 0 1) 1 = 0 :=
      rfl
    rw [h0, h1, (x 1).2.map_zero, add_zero]
  · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two]
    have h0 :
        tangentPiProj (fun _ : Fin 2 ↦ 𝓘(ℝ)) (fun _ : Fin 2 ↦ ℝ) (u := fun n ↦ (x n).proj)
          (Pi.single 1 1) 0 = 0 :=
      rfl
    have h1 :
        tangentPiProj (fun _ : Fin 2 ↦ 𝓘(ℝ)) (fun _ : Fin 2 ↦ ℝ) (u := fun n ↦ (x n).proj)
          (Pi.single 1 1) 1 = (1 : ℝ) :=
      rfl
    rw [h0, h1, (x 0).2.map_zero, zero_add]

/-- The coupled oscillator Hamiltonian vanishes at the zero reference configuration. -/
theorem coupledOscillatorHamiltonian_zero :
    let I₂ : ∀ _ : Fin 2, ModelWithCorners ℝ ℝ ℝ := fun _ ↦ 𝓘(ℝ)
    let Q₂ : ∀ _ : Fin 2, Type := fun _ ↦ ℝ
    let z₀ : SplitPhaseSpace I₂ Q₂ := fun _ ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) (0 : ℝ →L[ℝ] ℝ)
    coupledOscillatorHamiltonian (cotangentBundleMerge I₂ Q₂ z₀) = 0 := by
  intro I₂ Q₂ z₀
  dsimp only [I₂, Q₂, coupledOscillatorHamiltonian]
  rw [cotangentBundleMerge_snd_apply_real2, cotangentBundleMerge_snd_apply_real2]
  simp [z₀]
  rfl

/-- The rank-`2` Möbius energy component of `coupledOscillatorHamiltonian` is the non-trivial
interaction potential `H_{\{0,1\}}((q_0, p_0), (q_1, p_1)) = 3 q_0 q_1`. -/
theorem coupledOscillator_rankTwo_energy :
    let I₂ : ∀ _ : Fin 2, ModelWithCorners ℝ ℝ ℝ := fun _ ↦ 𝓘(ℝ)
    let Q₂ : ∀ _ : Fin 2, Type := fun _ ↦ ℝ
    let z₀ : SplitPhaseSpace I₂ Q₂ := fun _ ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) (0 : ℝ →L[ℝ] ℝ)
    let i01 : MultiIndex 2 2 := ⟨![0, 1], by decide⟩
    ∀ w : SubPhaseSpace I₂ Q₂ i01,
      highResEnergyFunction I₂ Q₂ z₀ coupledOscillatorHamiltonian i01 w =
        3 * (w 0).proj * (w 1).proj := by
  intro I₂ Q₂ z₀ i01 w
  have hpow : (i01.toFinset.powerset.filter Finset.Nonempty) =
      {{0}, {1}, {0, 1}} := by
    decide
  rw [highResEnergyFunction_def, hpow]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.card_singleton,
    Finset.card_insert_of_notMem (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Nat.sub_self, pow_zero, one_zsmul,
    show (2 - 1 : ℕ) = 1 by decide, pow_one, neg_smul,
    coupledOscillatorHamiltonian]
  rw [cotangentBundleMerge_snd_apply_real2, cotangentBundleMerge_snd_apply_real2,
    cotangentBundleMerge_snd_apply_real2, cotangentBundleMerge_snd_apply_real2,
    cotangentBundleMerge_snd_apply_real2, cotangentBundleMerge_snd_apply_real2]
  have h00 :
      (cotangentBundleMerge I₂ Q₂
        (restrictTuple ({0} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀)).proj 0 =
        (w 0).proj := by
    change (restrictTuple ({0} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 0).proj = _
    rw [restrictTuple_of_mem (by decide)]
    exact congrArg TotalSpace.proj (embedSubPhase_apply_of_idx I₂ Q₂ z₀ i01 w 0)
  have h01 :
      (cotangentBundleMerge I₂ Q₂
        (restrictTuple ({0} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀)).proj 1 = 0 := by
    change (restrictTuple ({0} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 1).proj = 0
    rw [restrictTuple_of_notMem (by decide)]
  have h10 :
      (cotangentBundleMerge I₂ Q₂
        (restrictTuple ({1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀)).proj 0 = 0 := by
    change (restrictTuple ({1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 0).proj = 0
    rw [restrictTuple_of_notMem (by decide)]
  have h11 :
      (cotangentBundleMerge I₂ Q₂
        (restrictTuple ({1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀)).proj 1 =
        (w 1).proj := by
    change (restrictTuple ({1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 1).proj = _
    rw [restrictTuple_of_mem (by decide)]
    exact congrArg TotalSpace.proj (embedSubPhase_apply_of_idx I₂ Q₂ z₀ i01 w 1)
  have h20 :
      (cotangentBundleMerge I₂ Q₂
        (restrictTuple ({0, 1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀)).proj 0 =
        (w 0).proj := by
    change (restrictTuple ({0, 1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 0).proj = _
    rw [restrictTuple_of_mem (by decide)]
    exact congrArg TotalSpace.proj (embedSubPhase_apply_of_idx I₂ Q₂ z₀ i01 w 0)
  have h21 :
      (cotangentBundleMerge I₂ Q₂
        (restrictTuple ({0, 1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀)).proj 1 =
        (w 1).proj := by
    change (restrictTuple ({0, 1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 1).proj = _
    rw [restrictTuple_of_mem (by decide)]
    exact congrArg TotalSpace.proj (embedSubPhase_apply_of_idx I₂ Q₂ z₀ i01 w 1)
  have hp00 :
      (restrictTuple ({0} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 0).2 (1 : ℝ) =
        (w 0).2 (1 : ℝ) := by
    rw [restrictTuple_of_mem (by decide)]
    have heq : embedSubPhase I₂ Q₂ z₀ i01 w 0 = w 0 :=
      embedSubPhase_apply_of_idx I₂ Q₂ z₀ i01 w 0
    rw [heq]
  have hp01 :
      (restrictTuple ({0} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 1).2 (1 : ℝ) = 0 := by
    rw [restrictTuple_of_notMem (by decide)]
    rfl
  have hp10 :
      (restrictTuple ({1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 0).2 (1 : ℝ) = 0 := by
    rw [restrictTuple_of_notMem (by decide)]
    rfl
  have hp11 :
      (restrictTuple ({1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 1).2 (1 : ℝ) =
        (w 1).2 (1 : ℝ) := by
    rw [restrictTuple_of_mem (by decide)]
    have heq : embedSubPhase I₂ Q₂ z₀ i01 w 1 = w 1 :=
      embedSubPhase_apply_of_idx I₂ Q₂ z₀ i01 w 1
    rw [heq]
  have hp20 :
      (restrictTuple ({0, 1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 0).2 (1 : ℝ) =
        (w 0).2 (1 : ℝ) := by
    rw [restrictTuple_of_mem (by decide)]
    have heq : embedSubPhase I₂ Q₂ z₀ i01 w 0 = w 0 :=
      embedSubPhase_apply_of_idx I₂ Q₂ z₀ i01 w 0
    rw [heq]
  have hp21 :
      (restrictTuple ({0, 1} : Finset (Fin 2)) (embedSubPhase I₂ Q₂ z₀ i01 w) z₀ 1).2 (1 : ℝ) =
        (w 1).2 (1 : ℝ) := by
    rw [restrictTuple_of_mem (by decide)]
    have heq : embedSubPhase I₂ Q₂ z₀ i01 w 1 = w 1 :=
      embedSubPhase_apply_of_idx I₂ Q₂ z₀ i01 w 1
    rw [heq]
  rw [h00, h01, h10, h11, h20, h21, hp00, hp01, hp10, hp11, hp20, hp21]
  ring

private lemma coupledOscillator_extChartAt_apply
    (w z : CotangentBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (∀ _ : Fin 2, ℝ)) :
    extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ)) w z = (z.proj, z.2) := by
  rw [CotangentBundle.extChartAt_apply]
  have hchart_base : ∀ y : ∀ _ : Fin 2, ℝ,
      chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) w.proj y = y := by
    intro y
    funext i
    change (chartAt ℝ (w.proj i)) (y i) = y i
    rw [chartAt_self_eq]
    rfl
  have hbase : extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) w.proj z.proj = z.proj := by
    rw [extChartAt, OpenPartialHomeomorph.extend_coe]
    exact congrArg (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (hchart_base z.proj)
  have hmem : z.proj ∈ (chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) w.proj).source := by
    intro i _
    change z.proj i ∈ (chartAt ℝ (w.proj i)).source
    rw [chartAt_self_eq]
    exact Set.mem_univ _
  have hext_id : ∀ x y : ∀ _ : Fin 2, ℝ,
      extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x y = y := by
    intro x y
    funext i
    change (chartAt ℝ (x i)) (y i) = y i
    rw [chartAt_self_eq]
    rfl
  have hext_symm_id : ∀ x y : ∀ _ : Fin 2, ℝ,
      (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x).symm y = y := by
    intro x y
    funext i
    change (chartAt ℝ (x i)).symm (y i) = y i
    rw [chartAt_self_eq]
    rfl
  have htriv :
      (trivializationAt (∀ _ : Fin 2, ℝ)
        (TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) w.proj).symmL ℝ z.proj =
      ContinuousLinearMap.id ℝ (∀ _ : Fin 2, ℝ) := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hmem, tangentBundleCore_coordChange]
    have hcomp :
        (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) z.proj ∘
          (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) w.proj).symm) = id := by
      funext y
      dsimp only [Function.comp_apply, id_eq]
      rw [hext_symm_id, hext_id]
    have hrange :
        Set.range (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) = Set.univ :=
      Set.range_eq_univ.mpr fun y ↦ ⟨y, rfl⟩
    have hderiv :
        fderivWithin ℝ
          (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) z.proj ∘
            (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) w.proj).symm)
          (Set.range (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)))
          ((extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) w.proj) z.proj) =
          ContinuousLinearMap.id ℝ (∀ _ : Fin 2, ℝ) := by
      rw [hcomp, hrange, fderivWithin_univ, fderiv_id]
    exact hderiv
  rw [hbase, htriv]
  refine Prod.ext rfl ?_
  ext v
  rfl

private lemma coupledOscillator_extChartAt_symm_apply
    (w : CotangentBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (∀ _ : Fin 2, ℝ))
    (q : ∀ _ : Fin 2, ℝ) (p : (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ) :
    (extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ)) w).symm (q, p) =
      TotalSpace.mk' ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ) q p := by
  have hq_src : q ∈ (chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) w.proj).source := by
    intro i _
    change q i ∈ (chartAt ℝ (w.proj i)).source
    rw [chartAt_self_eq]
    exact Set.mem_univ _
  have hq : q ∈ (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) w.proj).target := by
    rw [extChartAt, OpenPartialHomeomorph.extend_target]
    refine ⟨?_, ?_⟩
    · intro i _
      change q i ∈ (chartAt ℝ (w.proj i)).target
      rw [chartAt_self_eq]
      exact Set.mem_univ _
    · exact Set.mem_range.mpr ⟨q, rfl⟩
  rw [CotangentBundle.extChartAt_symm_apply w p hq]
  have hext_id : ∀ x y : ∀ _ : Fin 2, ℝ,
      extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x y = y := by
    intro x y
    funext i
    change (chartAt ℝ (x i)) (y i) = y i
    rw [chartAt_self_eq]
    rfl
  have hext_symm_id : ∀ x y : ∀ _ : Fin 2, ℝ,
      (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x).symm y = y := by
    intro x y
    funext i
    change (chartAt ℝ (x i)).symm (y i) = y i
    rw [chartAt_self_eq]
    rfl
  have hbase : (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) w.proj).symm q = q :=
    hext_symm_id w.proj q
  have htriv :
      (trivializationAt (∀ _ : Fin 2, ℝ)
        (TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) w.proj).continuousLinearMapAt
        ℝ q = ContinuousLinearMap.id ℝ (∀ _ : Fin 2, ℝ) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq_src,
      tangentBundleCore_coordChange]
    have hcomp :
        (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) w.proj ∘
          (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) q).symm) = id := by
      funext y
      dsimp only [Function.comp_apply, id_eq]
      rw [hext_symm_id, hext_id]
    have hrange :
        Set.range (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) = Set.univ :=
      Set.range_eq_univ.mpr fun y ↦ ⟨y, rfl⟩
    have hderiv :
        fderivWithin ℝ
          (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) w.proj ∘
            (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) q).symm)
          (Set.range (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)))
          (extChartAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) q q) =
          ContinuousLinearMap.id ℝ (∀ _ : Fin 2, ℝ) := by
      rw [hcomp, hrange, fderivWithin_univ, fderiv_id]
    exact hderiv
  rw [hbase, htriv]
  exact CotangentBundle.ext rfl (fun _ ↦ rfl)

private lemma apply_single_clm (p : (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ) (i : Fin 2) :
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) p = p (Pi.single i (1 : ℝ)) := rfl

private lemma coupledOscillatorHamiltonian_hasMFDerivAt
    (w : CotangentBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (∀ _ : Fin 2, ℝ)) :
    HasMFDerivAt
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))
      𝓘(ℝ) coupledOscillatorHamiltonian w
      ((w.2 (Pi.single 0 1)) •
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).comp
            (ContinuousLinearMap.snd ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
        (w.proj 0 + 3 * w.proj 1) •
          ((ContinuousLinearMap.proj (0 : Fin 2)).comp
            (ContinuousLinearMap.fst ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
        (w.2 (Pi.single 1 1)) •
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1)).comp
            (ContinuousLinearMap.snd ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
        (w.proj 1 + 3 * w.proj 0) •
          ((ContinuousLinearMap.proj (1 : Fin 2)).comp
            (ContinuousLinearMap.fst ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ)))) := by
  let E₂ := ∀ _ : Fin 2, ℝ
  let Lq0 : E₂ × (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E₂ (E₂ →L[ℝ] ℝ))
  let Lq1 : E₂ × (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E₂ (E₂ →L[ℝ] ℝ))
  let Lp0 : E₂ × (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).comp
      (ContinuousLinearMap.snd ℝ E₂ (E₂ →L[ℝ] ℝ))
  let Lp1 : E₂ × (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1)).comp
      (ContinuousLinearMap.snd ℝ E₂ (E₂ →L[ℝ] ℝ))
  let g : E₂ × (E₂ →L[ℝ] ℝ) → ℝ := fun qp ↦
    (1 / 2 : ℝ) * (Lp0 qp * Lp0 qp + Lq0 qp * Lq0 qp + Lp1 qp * Lp1 qp + Lq1 qp * Lq1 qp) +
      3 * Lq0 qp * Lq1 qp
  have hfderiv :
      HasFDerivAt g
        ((w.2 (Pi.single 0 1)) • Lp0 + (w.proj 0 + 3 * w.proj 1) • Lq0 +
          (w.2 (Pi.single 1 1)) • Lp1 + (w.proj 1 + 3 * w.proj 0) • Lq1)
        (w.proj, w.2) := by
    have hp0 := (Lp0.hasFDerivAt (x := (w.proj, w.2))).mul (Lp0.hasFDerivAt (x := (w.proj, w.2)))
    have hq0 := (Lq0.hasFDerivAt (x := (w.proj, w.2))).mul (Lq0.hasFDerivAt (x := (w.proj, w.2)))
    have hp1 := (Lp1.hasFDerivAt (x := (w.proj, w.2))).mul (Lp1.hasFDerivAt (x := (w.proj, w.2)))
    have hq1 := (Lq1.hasFDerivAt (x := (w.proj, w.2))).mul (Lq1.hasFDerivAt (x := (w.proj, w.2)))
    have hsum := (((hp0.add hq0).add hp1).add hq1).const_mul (1 / 2 : ℝ)
    have hmul := ((Lq0.hasFDerivAt (x := (w.proj, w.2))).const_mul 3).mul
      (Lq1.hasFDerivAt (x := (w.proj, w.2)))
    refine (hsum.add hmul).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Lp0, Lq0, Lp1, Lq1, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    let pw : (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ := w.2
    change (1 / 2 : ℝ) *
        (pw (Pi.single 0 1) * v.2 (Pi.single 0 1) + pw (Pi.single 0 1) * v.2 (Pi.single 0 1) +
          (w.proj 0 * v.1 0 + w.proj 0 * v.1 0) +
          (pw (Pi.single 1 1) * v.2 (Pi.single 1 1) + pw (Pi.single 1 1) * v.2 (Pi.single 1 1)) +
          (w.proj 1 * v.1 1 + w.proj 1 * v.1 1)) +
      (3 * w.proj 0 * v.1 1 + w.proj 1 * (3 * v.1 0)) =
      pw (Pi.single 0 1) * v.2 (Pi.single 0 1) + (w.proj 0 + 3 * w.proj 1) * v.1 0 +
        pw (Pi.single 1 1) * v.2 (Pi.single 1 1) + (w.proj 1 + 3 * w.proj 0) * v.1 1
    ring
  refine ⟨?_, ?_⟩
  · have hcont_chart : ContinuousAt
        (extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, E₂ →L[ℝ] ℝ)) w) w :=
      continuousAt_extChartAt w
    have hcomp_eq : coupledOscillatorHamiltonian =
        g ∘ extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, E₂ →L[ℝ] ℝ)) w := by
      funext z
      dsimp only [Function.comp_apply]
      rw [coupledOscillator_extChartAt_apply]
      let pz : (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ := z.2
      change (1 / 2 : ℝ) * ((pz (Pi.single 0 1)) ^ 2 + (z.proj 0) ^ 2 +
        (pz (Pi.single 1 1)) ^ 2 + (z.proj 1) ^ 2) + 3 * (z.proj 0) * (z.proj 1) =
        g (z.proj, pz)
      simp only [g, Lp0, Lq0, Lp1, Lq1, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply]
      ring
    rw [hcomp_eq]
    have hg_cont : ContinuousAt g
        (extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, E₂ →L[ℝ] ℝ)) w w) := by
      rw [coupledOscillator_extChartAt_apply]
      exact hfderiv.continuousAt
    exact hg_cont.comp hcont_chart
  · have hwritten :
        writtenInExtChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, E₂ →L[ℝ] ℝ)) 𝓘(ℝ) w coupledOscillatorHamiltonian = g := by
      funext qp
      rcases qp with ⟨q, p⟩
      dsimp only [writtenInExtChartAt, Function.comp_apply]
      rw [coupledOscillator_extChartAt_symm_apply]
      change coupledOscillatorHamiltonian
        (TotalSpace.mk' ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ) q p) = g (q, p)
      change (1 / 2 : ℝ) * ((p (Pi.single 0 1)) ^ 2 + (q 0) ^ 2 +
        (p (Pi.single 1 1)) ^ 2 + (q 1) ^ 2) + 3 * (q 0) * (q 1) = g (q, p)
      simp only [g, Lp0, Lq0, Lp1, Lq1, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply]
      ring
    have hrange :
        Set.range ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ, E₂ →L[ℝ] ℝ)) =
          Set.univ :=
      Set.range_eq_univ.mpr fun qp ↦ ⟨qp, rfl⟩
    rw [hwritten, coupledOscillator_extChartAt_apply, hrange]
    refine hasFDerivWithinAt_univ.mpr ?_
    have heq_fderiv :
        ((tangentSpaceCastModel 𝓘(ℝ) (coupledOscillatorHamiltonian w) :
            TangentSpace 𝓘(ℝ) (coupledOscillatorHamiltonian w) →L[ℝ] ℝ).comp
          (((w.2 (Pi.single 0 1)) •
              ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).comp
                (ContinuousLinearMap.snd ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
            (w.proj 0 + 3 * w.proj 1) •
              ((ContinuousLinearMap.proj (0 : Fin 2)).comp
                (ContinuousLinearMap.fst ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
            (w.2 (Pi.single 1 1)) •
              ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1)).comp
                (ContinuousLinearMap.snd ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
            (w.proj 1 + 3 * w.proj 0) •
              ((ContinuousLinearMap.proj (1 : Fin 2)).comp
                (ContinuousLinearMap.fst ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ)))).comp
          (tangentSpaceCastModel ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
            𝓘(ℝ, (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ)) w).symm.toContinuousLinearMap)) =
        ((w.2 (Pi.single 0 1)) • Lp0 + (w.proj 0 + 3 * w.proj 1) • Lq0 +
          (w.2 (Pi.single 1 1)) • Lp1 + (w.proj 1 + 3 * w.proj 0) • Lq1) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    exact (congrFun (congrArg (HasFDerivAt g) heq_fderiv.symm) (w.proj, w.snd)).mp hfderiv

private lemma coupledOscillatorTrajectory_hasMFDerivAt (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ)
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))
      coupledOscillatorTrajectory t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t),
         (-4 * Real.cos (2 * t)) •
           (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))) := by
  let E₂ := ∀ _ : Fin 2, ℝ
  let q_fn : ℝ → E₂ := fun s _ ↦ Real.cos (2 * s)
  let p_fn : ℝ → (E₂ →L[ℝ] ℝ) := fun s ↦
    (-2 * Real.sin (2 * s)) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))
  have htraj : ∀ s : ℝ,
      coupledOscillatorTrajectory s =
        TotalSpace.mk' ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ) (q_fn s) (p_fn s) := by
    intro s
    dsimp only [coupledOscillatorTrajectory, q_fn, p_fn]
  have hq : HasDerivAt q_fn (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t)) t := by
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t := by
      have h0 := (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
      have hd : (-Real.sin (2 * t)) * (2 * 1) = -2 * Real.sin (2 * t) := by ring
      rwa [hd] at h0
    have hq_eq : q_fn = fun s : ℝ ↦ Real.cos (2 * s) • (fun _ : Fin 2 ↦ (1 : ℝ)) :=
      funext fun _ ↦ funext fun _ ↦ (mul_one _).symm
    have hq'_eq : (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t)) =
        (-2 * Real.sin (2 * t)) • (fun _ : Fin 2 ↦ (1 : ℝ)) :=
      funext fun _ ↦ (mul_one _).symm
    rw [hq_eq, hq'_eq]
    exact hcos.smul_const (fun _ : Fin 2 ↦ (1 : ℝ))
  have hp : HasDerivAt p_fn
      ((-4 * Real.cos (2 * t)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) t := by
    have h0 := ((Real.hasDerivAt_sin (2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2)).const_mul (-2)
    have hd : (-2 : ℝ) * (Real.cos (2 * t) * (2 * 1)) = -4 * Real.cos (2 * t) := by ring
    rw [hd] at h0
    exact h0.smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))
  have hqp : HasFDerivAt (fun s : ℝ ↦ (q_fn s, p_fn s))
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t),
         (-4 * Real.cos (2 * t)) •
           (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))) t :=
    hq.hasFDerivAt.prodMk hp.hasFDerivAt
  refine ⟨?_, ?_⟩
  · have hinv_cont := continuousAt_extChartAt_symm
        (I := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ, E₂ →L[ℝ] ℝ))
        (coupledOscillatorTrajectory t)
    have hinv_cont' : ContinuousAt
        (extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, E₂ →L[ℝ] ℝ)) (coupledOscillatorTrajectory t)).symm
        ((fun s : ℝ ↦ (q_fn s, p_fn s)) t) := by
      have hpt : (extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, E₂ →L[ℝ] ℝ)) (coupledOscillatorTrajectory t))
          (coupledOscillatorTrajectory t) = (fun s : ℝ ↦ (q_fn s, p_fn s)) t := by
        rw [coupledOscillator_extChartAt_apply, htraj t]
        rfl
      rwa [hpt] at hinv_cont
    have heq : coupledOscillatorTrajectory =
        (extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, E₂ →L[ℝ] ℝ)) (coupledOscillatorTrajectory t)).symm ∘
        fun s : ℝ ↦ (q_fn s, p_fn s) := by
      funext s
      dsimp only [Function.comp_apply]
      rw [coupledOscillator_extChartAt_symm_apply, htraj s]
    rw [heq]
    exact ContinuousAt.comp
      (f := fun s : ℝ ↦ (q_fn s, p_fn s))
      (g := (extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, E₂ →L[ℝ] ℝ)) (coupledOscillatorTrajectory t)).symm)
      hinv_cont' hqp.continuousAt
  · have hwritten :
        writtenInExtChartAt 𝓘(ℝ)
          ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ, E₂ →L[ℝ] ℝ))
          t coupledOscillatorTrajectory = fun s : ℝ ↦ (q_fn s, p_fn s) := by
      funext s
      dsimp only [writtenInExtChartAt, Function.comp_apply]
      rw [coupledOscillator_extChartAt_apply]
      have hsymm_s : (extChartAt 𝓘(ℝ) t).symm s = s := by
        change (chartAt ℝ t).symm s = s
        rw [chartAt_self_eq]
        rfl
      rw [hsymm_s, htraj s]
      rfl
    have hrange : Set.range 𝓘(ℝ) = Set.univ := Set.range_eq_univ.mpr fun y ↦ ⟨y, rfl⟩
    rw [hwritten, hrange]
    refine hasFDerivWithinAt_univ.mpr ?_
    have heq_fderiv :
        ((tangentSpaceCastModel ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
            𝓘(ℝ, (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ)) (coupledOscillatorTrajectory t) :
            TangentSpace ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
              𝓘(ℝ, (∀ _ : Fin 2, ℝ) →L[ℝ] ℝ)) (coupledOscillatorTrajectory t) →L[ℝ]
              E₂ × (E₂ →L[ℝ] ℝ)).comp
          (((1 : ℝ →L[ℝ] ℝ).smulRight
            (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t),
             (-4 * Real.cos (2 * t)) •
               (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))).comp
          (tangentSpaceCastModel 𝓘(ℝ) t).symm.toContinuousLinearMap)) =
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t),
           (-4 * Real.cos (2 * t)) •
             (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    exact (congrFun (congrArg (HasFDerivAt (fun s : ℝ ↦ (q_fn s, p_fn s))) heq_fderiv.symm) t).mp
      hqp

/-- The normal-mode curve `coupledOscillatorTrajectory` is a canonical Hamiltonian trajectory
of `coupledOscillatorHamiltonian` (`eq. 43`). -/
theorem coupledOscillator_isHamiltonianTrajectory :
    IsHamiltonianTrajectory
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (∀ _ : Fin 2, ℝ)
      coupledOscillatorHamiltonian
      coupledOscillatorTrajectory := by
  rw [isHamiltonianTrajectory_iff]
  intro t
  ext v
  have hdH : hamiltonianDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (∀ _ : Fin 2, ℝ)
      coupledOscillatorHamiltonian (coupledOscillatorTrajectory t) =
      ((coupledOscillatorTrajectory t).2 (Pi.single 0 1)) •
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).comp
            (ContinuousLinearMap.snd ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
        ((coupledOscillatorTrajectory t).proj 0 +
          3 * (coupledOscillatorTrajectory t).proj 1) •
          ((ContinuousLinearMap.proj (0 : Fin 2)).comp
            (ContinuousLinearMap.fst ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
        ((coupledOscillatorTrajectory t).2 (Pi.single 1 1)) •
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1)).comp
            (ContinuousLinearMap.snd ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
        ((coupledOscillatorTrajectory t).proj 1 +
          3 * (coupledOscillatorTrajectory t).proj 0) •
          ((ContinuousLinearMap.proj (1 : Fin 2)).comp
            (ContinuousLinearMap.fst ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) :=
    (coupledOscillatorHamiltonian_hasMFDerivAt (coupledOscillatorTrajectory t)).mfderiv
  have hvel : curveVelocity (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (∀ _ : Fin 2, ℝ)
      coupledOscillatorTrajectory t =
      (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t),
       (-4 * Real.cos (2 * t)) •
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) := by
    rw [curveVelocity_def, (coupledOscillatorTrajectory_hasMFDerivAt t).mfderiv]
    exact one_smul ℝ _
  rw [hdH, canonicalFlat_def, canonicalSymplecticForm_def, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply, CotangentBundle.symplecticForm_apply, hvel]
  let v' : (∀ _ : Fin 2, ℝ) × ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ) := v
  have hsymp :
      (strongDualCotangentSymplecticForm.toBilinForm
        (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t),
         (-4 * Real.cos (2 * t)) •
           (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))) v' =
      v'.2 (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t)) -
        ((-4 * Real.cos (2 * t)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
           ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) v'.1 :=
    strongDualCotangentSymplecticForm_apply _ _
  change (strongDualCotangentSymplecticForm.toBilinForm
    (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t),
     (-4 * Real.cos (2 * t)) •
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))) v' = _
  rw [hsymp]
  have h1vec : (fun _ : Fin 2 ↦ (1 : ℝ)) =
      (Pi.single (0 : Fin 2) (1 : ℝ) + Pi.single (1 : Fin 2) (1 : ℝ)) := by
    ext i
    fin_cases i <;> simp
  have hconst : (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t)) =
      (-2 * Real.sin (2 * t)) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i
    simp
  have hdp : v'.2 (fun _ : Fin 2 ↦ -2 * Real.sin (2 * t)) =
      (-2 * Real.sin (2 * t)) * (v'.2 (Pi.single 0 1) + v'.2 (Pi.single 1 1)) := by
    rw [hconst, h1vec, map_smul, map_add, smul_eq_mul]
  change _ =
    (((coupledOscillatorTrajectory t).2 (Pi.single 0 1)) •
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).comp
          (ContinuousLinearMap.snd ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
      ((coupledOscillatorTrajectory t).proj 0 +
        3 * (coupledOscillatorTrajectory t).proj 1) •
        ((ContinuousLinearMap.proj (0 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
      ((coupledOscillatorTrajectory t).2 (Pi.single 1 1)) •
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1)).comp
          (ContinuousLinearMap.snd ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ))) +
      ((coupledOscillatorTrajectory t).proj 1 +
        3 * (coupledOscillatorTrajectory t).proj 0) •
        ((ContinuousLinearMap.proj (1 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (∀ _ : Fin 2, ℝ) ((∀ _ : Fin 2, ℝ) →L[ℝ] ℝ)))) v'
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, hdp]
  have hq0 : (coupledOscillatorTrajectory t).proj 0 = Real.cos (2 * t) := rfl
  have hq1 : (coupledOscillatorTrajectory t).proj 1 = Real.cos (2 * t) := rfl
  have hp0 : (coupledOscillatorTrajectory t).2 (Pi.single 0 1) = -2 * Real.sin (2 * t) := by
    change ((-2 * Real.sin (2 * t)) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))
      (Pi.single 0 1) = -2 * Real.sin (2 * t)
    simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      one_ne_zero, ↓reduceIte, smul_eq_mul, add_zero, mul_one]
  have hp1 : (coupledOscillatorTrajectory t).2 (Pi.single 1 1) = -2 * Real.sin (2 * t) := by
    change ((-2 * Real.sin (2 * t)) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))
      (Pi.single 1 1) = -2 * Real.sin (2 * t)
    simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      zero_ne_one, ↓reduceIte, smul_eq_mul, zero_add, mul_one]
  rw [hq0, hq1, hp0, hp1]
  ring

/-- **Full end-to-end non-vacuity theorem**: along `coupledOscillatorTrajectory`, at every time
`t : \mathbb{R}`, the high-resolution energy-storage family
`((dH_\alpha)_{x_\alpha(t)}, \dot x_\alpha(t))_{\alpha \in \mathcal{I}}` lies in the
interconnected Dirac network `interconnectedDiracSet` (`eq. 1017`). -/
theorem coupledOscillator_mem_interconnectedDiracSet :
    let I₂ : ∀ _ : Fin 2, ModelWithCorners ℝ ℝ ℝ := fun _ ↦ 𝓘(ℝ)
    let Q₂ : ∀ _ : Fin 2, Type := fun _ ↦ ℝ
    let z₀ : SplitPhaseSpace I₂ Q₂ := fun _ ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) (0 : ℝ →L[ℝ] ℝ)
    ∀ t : ℝ,
      (fun α : TotalMultiIndex 2 ↦
        (mvfderiv (subPhaseModel I₂ α.2)
            (highResEnergyFunction I₂ Q₂ z₀ coupledOscillatorHamiltonian α.2)
            (highResCurve I₂ Q₂ coupledOscillatorTrajectory α.2 t),
          subCurveVelocity I₂ Q₂ coupledOscillatorTrajectory α.2 t)) ∈
        interconnectedDiracSet I₂ Q₂
          (cotangentBundleSplit I₂ Q₂ (coupledOscillatorTrajectory t)) := by
  intro I₂ Q₂ z₀ t
  let E₂ := ∀ _ : Fin 2, ℝ
  let Lq0 : E₂ × (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E₂ (E₂ →L[ℝ] ℝ))
  let Lq1 : E₂ × (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E₂ (E₂ →L[ℝ] ℝ))
  let Lp0 : E₂ × (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).comp
      (ContinuousLinearMap.snd ℝ E₂ (E₂ →L[ℝ] ℝ))
  let Lp1 : E₂ × (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1)).comp
      (ContinuousLinearMap.snd ℝ E₂ (E₂ →L[ℝ] ℝ))
  have hpoly : ContDiff ℝ ∞
      (fun qp : E₂ × (E₂ →L[ℝ] ℝ) ↦
        (1 / 2 : ℝ) * ((Lp0 qp) ^ 2 + (Lq0 qp) ^ 2 + (Lp1 qp) ^ 2 + (Lq1 qp) ^ 2) +
          3 * (Lq0 qp) * (Lq1 qp)) :=
    ((((Lp0.contDiff.pow 2).add (Lq0.contDiff.pow 2)).add (Lp1.contDiff.pow 2)).add
      (Lq1.contDiff.pow 2)).const_smul (1 / 2 : ℝ) |>.add
      ((Lq0.contDiff.const_smul (3 : ℝ)).mul Lq1.contDiff)
  have hH_smooth : ContMDiff (cotangentModel (totalConfigModel I₂)) 𝓘(ℝ) ∞
      coupledOscillatorHamiltonian := by
    intro w
    have hchart : ContMDiffAt (cotangentModel (totalConfigModel I₂))
        𝓘(ℝ, E₂ × (E₂ →L[ℝ] ℝ)) ∞
        (extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, E₂ →L[ℝ] ℝ)) w) w :=
      contMDiffAt_extChartAt
    have heq : coupledOscillatorHamiltonian =
        (fun qp : E₂ × (E₂ →L[ℝ] ℝ) ↦
          (1 / 2 : ℝ) * ((Lp0 qp) ^ 2 + (Lq0 qp) ^ 2 + (Lp1 qp) ^ 2 + (Lq1 qp) ^ 2) +
            3 * (Lq0 qp) * (Lq1 qp)) ∘
        extChartAt ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          𝓘(ℝ, E₂ →L[ℝ] ℝ)) w := by
      funext z
      dsimp only [Function.comp_apply]
      rw [coupledOscillator_extChartAt_apply]
      have hp0 : z.2 (Pi.single 0 (1 : ℝ)) = Lp0 (z.proj, z.2) := rfl
      have hp1 : z.2 (Pi.single 1 (1 : ℝ)) = Lp1 (z.proj, z.2) := rfl
      have hq0 : z.proj 0 = Lq0 (z.proj, z.2) := rfl
      have hq1 : z.proj 1 = Lq1 (z.proj, z.2) := rfl
      change (1 / 2 : ℝ) * ((z.2 (Pi.single 0 (1 : ℝ))) ^ 2 + (z.proj 0) ^ 2 +
        (z.2 (Pi.single 1 (1 : ℝ))) ^ 2 + (z.proj 1) ^ 2) + 3 * (z.proj 0) * (z.proj 1) =
        (1 / 2 : ℝ) * ((Lp0 (z.proj, z.2)) ^ 2 + (Lq0 (z.proj, z.2)) ^ 2 +
          (Lp1 (z.proj, z.2)) ^ 2 + (Lq1 (z.proj, z.2)) ^ 2) +
          3 * (Lq0 (z.proj, z.2)) * (Lq1 (z.proj, z.2))
      rw [hp0, hp1, hq0, hq1]
    rw [heq]
    exact hpoly.contMDiff.contMDiffAt.comp w hchart
  have hdiff : ∀ (s : ℝ) (α : TotalMultiIndex 2),
      MDifferentiableAt (subPhaseModel I₂ α.2) 𝓘(ℝ)
        (highResEnergyFunction I₂ Q₂ z₀ coupledOscillatorHamiltonian α.2)
        (highResCurve I₂ Q₂ coupledOscillatorTrajectory α.2 s) := by
    intro s α
    refine (ContMDiff.mdifferentiable (n := ∞) ?_ (by decide) _)
    refine ContMDiff.sum fun S _ ↦ ?_
    let cS : ℝ := (((-(1 : ℤ)) ^ (α.1.1 - S.card) : ℤ) : ℝ)
    have hzsmul :
        (fun w : SubPhaseSpace I₂ Q₂ α.2 ↦
          (-(1 : ℤ)) ^ (α.1.1 - S.card) •
            coupledOscillatorHamiltonian
              (cotangentBundleMerge I₂ Q₂
                (restrictTuple S (embedSubPhase I₂ Q₂ z₀ α.2 w) z₀))) =
        (fun x : ℝ ↦ cS * x) ∘
          fun w : SubPhaseSpace I₂ Q₂ α.2 ↦
            coupledOscillatorHamiltonian
              (cotangentBundleMerge I₂ Q₂
                (restrictTuple S (embedSubPhase I₂ Q₂ z₀ α.2 w) z₀)) := by
      funext w
      exact zsmul_eq_mul _ _
    rw [hzsmul]
    refine ((contDiff_const (c := cS)).mul contDiff_id).contMDiff.comp ?_
    have hrest : ContMDiff (subPhaseModel I₂ α.2) (splitPhaseModel I₂) ∞
        (fun w : SubPhaseSpace I₂ Q₂ α.2 ↦
          restrictTuple S (embedSubPhase I₂ Q₂ z₀ α.2 w) z₀) := by
      refine contMDiff_pi_iff.2 fun n ↦ ?_
      by_cases hnS : n ∈ S
      · by_cases hnα : n ∈ Set.range α.2.1
        · rcases hnα with ⟨k, rfl⟩
          have hfn : (fun w : SubPhaseSpace I₂ Q₂ α.2 ↦
              restrictTuple S (embedSubPhase I₂ Q₂ z₀ α.2 w) z₀ (α.2.1 k)) =
              fun w ↦ w k := by
            funext w
            rw [restrictTuple_of_mem hnS, embedSubPhase_apply_of_idx]
          rw [hfn]
          exact contMDiff_apply
        · have hfn : (fun w : SubPhaseSpace I₂ Q₂ α.2 ↦
              restrictTuple S (embedSubPhase I₂ Q₂ z₀ α.2 w) z₀ n) =
              fun _ ↦ z₀ n := by
            funext w
            rw [restrictTuple_of_mem hnS, embedSubPhase_def]
            exact dite_eq_right hnα
          rw [hfn]
          exact contMDiff_const
      · have hfn : (fun w : SubPhaseSpace I₂ Q₂ α.2 ↦
            restrictTuple S (embedSubPhase I₂ Q₂ z₀ α.2 w) z₀ n) =
            fun _ ↦ z₀ n := by
          funext w
          rw [restrictTuple_of_notMem hnS]
        rw [hfn]
        exact contMDiff_const
    exact hH_smooth.comp ((contMDiff_cotangentBundleMerge I₂ Q₂).comp hrest)
  have hx_smooth : ∀ s : ℝ,
      MDifferentiableAt 𝓘(ℝ) (cotangentModel (totalConfigModel I₂))
        coupledOscillatorTrajectory s :=
    fun s ↦ (coupledOscillatorTrajectory_hasMFDerivAt s).mdifferentiableAt
  exact (mem_highResDiracFiber_iff_interconnected I₂ Q₂
    (cotangentBundleSplit I₂ Q₂ (coupledOscillatorTrajectory t)) _).mp
    (((isHamiltonianTrajectory_iff_highResDirac I₂ Q₂ z₀ coupledOscillatorHamiltonian
      coupledOscillatorHamiltonian_zero hdiff hx_smooth).mp
        coupledOscillator_isHamiltonianTrajectory) t)

end CoupledOscillator

end Papers.arxiv_2607_20740
