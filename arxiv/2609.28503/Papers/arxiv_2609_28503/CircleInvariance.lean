module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.CountingMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Papers.arxiv_2609_28503.CircleToLine
public import Papers.arxiv_2609_28503.PeriodicEnsemble

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Finite-Circle Gibbs Invariance and Local Laplace Cylinders

Formalization of Section 6.3 and the local-observable support
property for Laplace cylinders of Yan Ru Pei, "Uniform displacement bounds and Gibbs limits for
periodic one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean axioms.

## Main Declarations

- `laplaceCylinder_local`: continuity, unit bound, and local restriction invariance of Laplace
  cylinder functionals `ω ↦ exp (- ∫ x, f x ∂ω)` for `f : C_c(ℝ, ℝ)` supported in `[-R, R]`.
- `integral_finiteCanonicalKernel_eq_periodicEnsembleLaw`: finite-circle Gibbs conditional
  invariance identity $\mathbb{E}_{\mu_N} \gamma_{N,\Lambda} F = \mathbb{E}_{\mu_N} F$ for
  bounded measurable local observables $F$.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory ProbabilityTheory Set
open CountingMeasure (dirac)
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Local Support Property for Laplace Cylinders -/

/-- Continuity, unit bound for nonnegative test functions, and local support dependence of the
Laplace functional `ω ↦ exp (- ∫ x, f x ∂ω)` on `CountingMeasure ℝ`. -/
theorem laplaceCylinder_local (f : CompactlySupportedContinuousMap ℝ ℝ) (hf : ∀ x, 0 ≤ f x)
    {R : ℝ} (hsupp : tsupport f ⊆ Icc (-R) R) :
    Continuous (fun ω : CountingMeasure ℝ ↦ Real.exp (-∫ x, f x ∂(ω : Measure ℝ))) ∧
      (∀ ω : CountingMeasure ℝ, |Real.exp (-∫ x, f x ∂(ω : Measure ℝ))| ≤ 1) ∧
      (∀ ω₁ ω₂ : CountingMeasure ℝ,
        ω₁.restrict (Icc (-R) R) = ω₂.restrict (Icc (-R) R) →
          Real.exp (-∫ x, f x ∂(ω₁ : Measure ℝ)) =
            Real.exp (-∫ x, f x ∂(ω₂ : Measure ℝ))) := by
  refine ⟨CountingMeasure.continuous_exp_neg_integral f, fun ω ↦ ?_, fun ω₁ ω₂ hres ↦ ?_⟩
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact integral_nonneg hf
  · have hint (ω : CountingMeasure ℝ) :
        ∫ x, f x ∂(ω : Measure ℝ) =
          ∫ x, f x ∂((ω.restrict (Icc (-R) R) : CountingMeasure ℝ) : Measure ℝ) := by
      rw [CountingMeasure.toMeasure_restrict]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem)).symm
    rw [hint ω₁, hint ω₂, hres]

/-! ### 2. Symmetric Fundamental Box and Torus Wrapping -/

private def symmBox (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi (fun _ : Fin N ↦ symmCell N)

private lemma mem_symmBox {N : ℕ} {y : Fin N → ℝ} :
    y ∈ symmBox N ↔ ∀ i : Fin N, y i ∈ symmCell N := by
  simp [symmBox]

private lemma measurableSet_symmBox (N : ℕ) : MeasurableSet (symmBox N) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_symmCell N

private lemma measurePreserving_wrapSymm {N : ℕ} (hN : 1 ≤ N) :
    MeasurePreserving (wrapSymm N)
      (volume.restrict (Ico (0 : ℝ) (N : ℝ))) (volume.restrict (symmCell N)) := by
  have hmp1 := measurePreserving_wrapN_add hN ((N : ℝ) / 2)
  have hpre : (fun u : ℝ ↦ u + (-((N : ℝ) / 2))) ⁻¹' symmCell N = Ico (0 : ℝ) (N : ℝ) := by
    ext u
    simp only [mem_preimage, mem_symmCell, mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hmp2 : MeasurePreserving (fun u : ℝ ↦ u + (-((N : ℝ) / 2)))
      (volume.restrict (Ico (0 : ℝ) (N : ℝ))) (volume.restrict (symmCell N)) := by
    have h := (measurePreserving_add_right volume (-((N : ℝ) / 2))).restrict_preimage
      (measurableSet_symmCell N)
    rwa [hpre] at h
  have hcomp :
      (fun u : ℝ ↦ u + (-((N : ℝ) / 2))) ∘ (fun r : ℝ ↦ wrapN N (r + (N : ℝ) / 2)) =
        wrapSymm N := by
    ext r
    simp [wrapSymm_def, sub_eq_add_neg]
  exact hcomp ▸ hmp2.comp hmp1

private lemma measurePreserving_wrapSymm_pi {N : ℕ} (hN : 1 ≤ N) :
    MeasurePreserving (fun x : Fin N → ℝ ↦ fun i ↦ wrapSymm N (x i))
      (volume.restrict (circleBox N)) (volume.restrict (symmBox N)) := by
  have hpi1 : (volume.restrict (circleBox N) : Measure (Fin N → ℝ)) =
      Measure.pi (fun _ : Fin N ↦ volume.restrict (Ico (0 : ℝ) (N : ℝ))) := by
    rw [circleBox_def]
    change (Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ))).restrict
      (Set.univ.pi fun _ ↦ Ico 0 (N : ℝ)) = _
    exact Measure.restrict_pi_pi (fun _ : Fin N ↦ (volume : Measure ℝ))
      (fun _ ↦ Ico 0 (N : ℝ))
  have hpi2 : (volume.restrict (symmBox N) : Measure (Fin N → ℝ)) =
      Measure.pi (fun _ : Fin N ↦ volume.restrict (symmCell N)) := by
    rw [symmBox]
    change (Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ))).restrict
      (Set.univ.pi fun _ ↦ symmCell N) = _
    exact Measure.restrict_pi_pi (fun _ : Fin N ↦ (volume : Measure ℝ))
      (fun _ ↦ symmCell N)
  rw [hpi1, hpi2]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_wrapSymm hN

private lemma labeledEnergy_wrapSymm (a : ℝ) {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    labeledEnergy a N (fun i ↦ wrapSymm N (x i)) = labeledEnergy a N x := by
  choose m hm using fun i : Fin N ↦ exists_int_sub_wrapSymm hN (x i)
  have hx : (fun i ↦ wrapSymm N (x i)) = fun i ↦ x i + (m i : ℝ) * (N : ℝ) := funext hm
  rw [hx, labeledEnergy_add_intCast]

private lemma periodicLift_wrapSymm {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    periodicLift N (fun i ↦ wrapSymm N (x i)) = periodicLift N x := by
  choose m hm using fun i : Fin N ↦ exists_int_sub_wrapSymm hN (x i)
  have hx : (fun i ↦ wrapSymm N (x i)) = fun i ↦ x i + (m i : ℝ) * (N : ℝ) := funext hm
  rw [hx, periodicLift_add_intCast hN]

private lemma integral_periodicEnsembleLaw_eq_symmBox {a β : ℝ} (ha0 : 0 < a) {N : ℕ}
    (hN : 1 ≤ N) {g : CountingMeasure ℝ → ℝ} (hg : Measurable g) :
    ∫ ξ, g ξ ∂(periodicEnsembleLaw a β N) =
      (labeledPartitionFn a β N)⁻¹ *
        ∫ y in symmBox N, Real.exp (-β * labeledEnergy a N y) * g (periodicLift N y) := by
  rw [periodicEnsembleLaw_def,
    integral_map (measurable_periodicLift hN).aemeasurable
      hg.stronglyMeasurable.aestronglyMeasurable,
    integral_labeledEnsembleLaw ha0 β hN]
  congr 1
  let W : (Fin N → ℝ) → (Fin N → ℝ) := fun x i ↦ wrapSymm N (x i)
  let H : (Fin N → ℝ) → ℝ := fun y ↦
    Real.exp (-β * labeledEnergy a N y) * g (periodicLift N y)
  have hH_meas : Measurable H :=
    (Real.measurable_exp.comp (measurable_const.mul (measurable_labeledEnergy ha0 N))).mul
      (hg.comp (measurable_periodicLift hN))
  have hmp := measurePreserving_wrapSymm_pi hN
  have hmap : ∫ y in symmBox N, H y = ∫ x in circleBox N, H (W x) := by
    rw [← hmp.map_eq, integral_map hmp.aemeasurable
      (hmp.map_eq ▸ hH_meas.stronglyMeasurable.aestronglyMeasurable)]
  rw [hmap]
  refine setIntegral_congr_fun (measurableSet_circleBox N) fun x _ ↦ ?_
  dsimp only [H, W]
  rw [labeledEnergy_wrapSymm a hN x, periodicLift_wrapSymm hN x]

/-! ### 3. Sector Partition and Coordinate Decomposition -/

private def sector (N : ℕ) (b c : ℝ) (S : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {y ∈ symmBox N | ∀ i : Fin N, y i ∈ Ioo b c ↔ i ∈ S}

private lemma measurableSet_sector (N : ℕ) (b c : ℝ) (S : Finset (Fin N)) :
    MeasurableSet (sector N b c S) := by
  have heq : sector N b c S = symmBox N ∩
      ⋂ i : Fin N, if i ∈ S then {y : Fin N → ℝ | y i ∈ Ioo b c}
        else {y : Fin N → ℝ | y i ∉ Ioo b c} := by
    ext y
    simp only [sector, mem_sep_iff, mem_inter_iff, mem_iInter]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ S <;> simp [hi]
  rw [heq]
  refine (measurableSet_symmBox N).inter (.iInter fun i ↦ ?_)
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    exact measurable_pi_apply i measurableSet_Ioo
  · simp only [hi, ↓reduceIte]
    exact measurable_pi_apply i measurableSet_Ioo.compl

private lemma pairwise_disjoint_sector (N : ℕ) (b c : ℝ) :
    ((Finset.univ : Finset (Finset (Fin N))) : Set (Finset (Fin N))).Pairwise
      (Function.onFun Disjoint (sector N b c)) := by
  intro S₁ _ S₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  ext i
  exact (hy₁.2 i).symm.trans (hy₂.2 i)

private lemma biUnion_sector_eq_symmBox (N : ℕ) (b c : ℝ) :
    (⋃ S ∈ (Finset.univ : Finset (Finset (Fin N))), sector N b c S) = symmBox N := by
  ext y
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left, sector, mem_sep_iff]
  refine ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ⟨Finset.univ.filter (fun i ↦ y i ∈ Ioo b c), hy,
    fun i ↦ by simp⟩⟩

private def outIdx {N : ℕ} (S : Finset (Fin N)) (j : Fin (N - S.card)) : Fin N :=
  (Sᶜ.orderIsoOfFin (by simp [Finset.card_compl]) j).1

private def inIdx {N : ℕ} (S : Finset (Fin N)) (i : Fin S.card) : Fin N :=
  (S.orderIsoOfFin rfl i).1

private lemma outIdx_notMem {N : ℕ} (S : Finset (Fin N)) (j : Fin (N - S.card)) :
    outIdx S j ∉ S :=
  Finset.mem_compl.mp (Sᶜ.orderIsoOfFin (by simp [Finset.card_compl]) j).2

private lemma inIdx_mem {N : ℕ} (S : Finset (Fin N)) (i : Fin S.card) : inIdx S i ∈ S :=
  (S.orderIsoOfFin rfl i).2

private lemma inIdx_lt_inIdx {N : ℕ} (S : Finset (Fin N)) {i₁ i₂ : Fin S.card} :
    inIdx S i₁ < inIdx S i₂ ↔ i₁ < i₂ :=
  (S.orderIsoOfFin rfl).lt_iff_lt

private lemma outIdx_ne_inIdx {N : ℕ} (S : Finset (Fin N)) (j : Fin (N - S.card))
    (i : Fin S.card) : outIdx S j ≠ inIdx S i :=
  fun h ↦ outIdx_notMem S j (h ▸ inIdx_mem S i)

private def idxSumEquiv {N : ℕ} (S : Finset (Fin N)) :
    Fin (N - S.card) ⊕ Fin S.card ≃ Fin N where
  toFun := Sum.elim (outIdx S) (inIdx S)
  invFun p :=
    if hp : p ∈ S then Sum.inr ((S.orderIsoOfFin rfl).symm ⟨p, hp⟩)
    else Sum.inl ((Sᶜ.orderIsoOfFin (by simp [Finset.card_compl])).symm
      ⟨p, Finset.mem_compl.mpr hp⟩)
  left_inv x := by
    rcases x with j | i
    · have hnot : outIdx S j ∉ S := outIdx_notMem S j
      simp only [Sum.elim_inl, hnot, ↓reduceDIte]
      exact congrArg Sum.inl ((Sᶜ.orderIsoOfFin _).symm_apply_apply j)
    · have hmem : inIdx S i ∈ S := inIdx_mem S i
      simp only [Sum.elim_inr, hmem, ↓reduceDIte]
      exact congrArg Sum.inr ((S.orderIsoOfFin rfl).symm_apply_apply i)
  right_inv p := by
    by_cases hp : p ∈ S
    · simp [hp, inIdx]
    · simp [hp, outIdx]

private def mergeEquiv {N : ℕ} (S : Finset (Fin N)) :
    (Fin (N - S.card) → ℝ) × (Fin S.card → ℝ) ≃ᵐ (Fin N → ℝ) :=
  let eOut : (Fin (N - S.card) → ℝ) ≃ᵐ ({p : Fin N // p ∉ S} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
      ((Sᶜ.orderIsoOfFin (by simp [Finset.card_compl])).toEquiv.trans
        (Equiv.subtypeEquivRight fun p ↦ Finset.mem_compl))
  let eIn : (Fin S.card → ℝ) ≃ᵐ ({p : Fin N // ¬ (p ∉ S)} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
      ((S.orderIsoOfFin rfl).toEquiv.trans
        (Equiv.subtypeEquivRight fun p ↦ not_not.symm))
  let eProd : ({p : Fin N // p ∉ S} → ℝ) × ({p : Fin N // ¬ (p ∉ S)} → ℝ) ≃ᵐ
      (Fin N → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) (fun p : Fin N ↦ p ∉ S)).symm
  (eOut.prodCongr eIn).trans eProd

private lemma measurePreserving_mergeEquiv {N : ℕ} (S : Finset (Fin N)) :
    MeasurePreserving (mergeEquiv S) volume volume := by
  let eOut : (Fin (N - S.card) → ℝ) ≃ᵐ ({p : Fin N // p ∉ S} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
      ((Sᶜ.orderIsoOfFin (by simp [Finset.card_compl])).toEquiv.trans
        (Equiv.subtypeEquivRight fun p ↦ Finset.mem_compl))
  let eIn : (Fin S.card → ℝ) ≃ᵐ ({p : Fin N // ¬ (p ∉ S)} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
      ((S.orderIsoOfFin rfl).toEquiv.trans
        (Equiv.subtypeEquivRight fun p ↦ not_not.symm))
  have hmpOut : MeasurePreserving eOut volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) _
  have hmpIn : MeasurePreserving eIn volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) _
  have hmpProd : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ)
        (fun p : Fin N ↦ p ∉ S)).symm volume volume :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ)
      (fun p : Fin N ↦ p ∉ S)).symm
  have hmpPair : MeasurePreserving (eOut.prodCongr eIn) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact hmpOut.prod hmpIn
  exact hmpProd.comp hmpPair

private lemma mergeEquiv_outIdx {N : ℕ} (S : Finset (Fin N)) (y : Fin (N - S.card) → ℝ)
    (u : Fin S.card → ℝ) (j : Fin (N - S.card)) :
    mergeEquiv S (y, u) (outIdx S j) = y j := by
  let e : Fin (N - S.card) ≃ {p : Fin N // p ∉ S} :=
    (Sᶜ.orderIsoOfFin (by simp [Finset.card_compl])).toEquiv.trans
      (Equiv.subtypeEquivRight fun p ↦ Finset.mem_compl)
  have h1 : mergeEquiv S (y, u) (outIdx S j) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e y) ⟨outIdx S j, outIdx_notMem S j⟩ := by
    change ((Equiv.piEquivPiSubtypeProd (fun p : Fin N ↦ p ∉ S) (fun _ : Fin N ↦ ℝ)).symm
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e y, _)) (outIdx S j) = _
    rw [Equiv.piEquivPiSubtypeProd_symm_apply]
    simp [outIdx_notMem S j]
  rw [h1]
  have h2 : (⟨outIdx S j, outIdx_notMem S j⟩ : {p : Fin N // p ∉ S}) = e j := rfl
  rw [h2, MeasurableEquiv.coe_piCongrLeft]
  exact Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e y j

private lemma mergeEquiv_inIdx {N : ℕ} (S : Finset (Fin N)) (y : Fin (N - S.card) → ℝ)
    (u : Fin S.card → ℝ) (i : Fin S.card) :
    mergeEquiv S (y, u) (inIdx S i) = u i := by
  let e : Fin S.card ≃ {p : Fin N // ¬ (p ∉ S)} :=
    (S.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight fun p ↦ not_not.symm)
  have h1 : mergeEquiv S (y, u) (inIdx S i) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e u)
        ⟨inIdx S i, not_not.mpr (inIdx_mem S i)⟩ := by
    change ((Equiv.piEquivPiSubtypeProd (fun p : Fin N ↦ p ∉ S) (fun _ : Fin N ↦ ℝ)).symm
      (_, MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e u)) (inIdx S i) = _
    rw [Equiv.piEquivPiSubtypeProd_symm_apply]
    simp [inIdx_mem S i]
  rw [h1]
  have h2 : (⟨inIdx S i, not_not.mpr (inIdx_mem S i)⟩ : {p : Fin N // ¬ (p ∉ S)}) = e i := rfl
  rw [h2, MeasurableEquiv.coe_piCongrLeft]
  exact Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e u i

private def extBox (N k : ℕ) (b c : ℝ) : Set (Fin (N - k) → ℝ) :=
  Set.univ.pi (fun _ : Fin (N - k) ↦ symmCell N \ Ioo b c)

private lemma mem_extBox {N k : ℕ} {b c : ℝ} {y : Fin (N - k) → ℝ} :
    y ∈ extBox N k b c ↔ ∀ j : Fin (N - k), y j ∈ symmCell N \ Ioo b c := by
  simp [extBox]

private lemma measurableSet_extBox (N k : ℕ) (b c : ℝ) : MeasurableSet (extBox N k b c) :=
  MeasurableSet.univ_pi fun _ ↦ (measurableSet_symmCell N).diff measurableSet_Ioo

private lemma preimage_mergeEquiv_sector {N : ℕ} (S : Finset (Fin N)) {b c : ℝ}
    (hIoo : Ioo b c ⊆ symmCell N) :
    mergeEquiv S ⁻¹' sector N b c S = extBox N S.card b c ×ˢ canonicalBox b c S.card := by
  ext ⟨y, u⟩
  simp only [mem_preimage, sector, mem_symmBox, mem_prod, mem_extBox,
    mem_canonicalBox, Set.mem_sdiff]
  constructor
  · rintro ⟨hcell, hiff⟩
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have h1 := hcell (outIdx S j)
      have h2 := hiff (outIdx S j)
      rw [mergeEquiv_outIdx] at h1 h2
      exact ⟨h1, fun hmem ↦ outIdx_notMem S j (h2.mp hmem)⟩
    · have h2 := hiff (inIdx S i)
      rw [mergeEquiv_inIdx] at h2
      exact h2.mpr (inIdx_mem S i)
  · rintro ⟨hy, hu⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := (idxSumEquiv S).surjective p
      rcases x with j | i
      · simp only [idxSumEquiv, Equiv.coe_fn_mk, Sum.elim_inl, mergeEquiv_outIdx]
        exact (hy j).1
      · simp only [idxSumEquiv, Equiv.coe_fn_mk, Sum.elim_inr, mergeEquiv_inIdx]
        exact hIoo (hu i)
    · obtain ⟨x, rfl⟩ := (idxSumEquiv S).surjective p
      rcases x with j | i
      · simp only [idxSumEquiv, Equiv.coe_fn_mk, Sum.elim_inl, mergeEquiv_outIdx]
        exact ⟨fun hmem ↦ False.elim ((hy j).2 hmem),
          fun hmem ↦ False.elim (outIdx_notMem S j hmem)⟩
      · simp only [idxSumEquiv, Equiv.coe_fn_mk, Sum.elim_inr, mergeEquiv_inIdx]
        exact ⟨fun _ ↦ inIdx_mem S i, fun _ ↦ hu i⟩

/-! ### 4. Periodic Lift Restriction, Resampling, and Energy Splitting -/

private lemma restrict_dirac_of_mem {z : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hz : z ∈ s) :
    (Measure.dirac z).restrict s = Measure.dirac z := by
  classical
  ext A hA
  rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hs),
    Measure.dirac_apply' _ hA, Set.indicator_apply, Set.indicator_apply]
  by_cases hzA : z ∈ A <;> simp [hzA, hz]

private lemma restrict_dirac_of_notMem {z : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hz : z ∉ s) :
    (Measure.dirac z).restrict s = 0 := by
  rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ hs, indicator_of_notMem hz]

private lemma restrict_finsetSum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, μ i).restrict A = ∑ i ∈ s, (μ i).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.restrict_add, ih]

private lemma integral_sum_dirac {ι : Type*} (s : Finset ι) (y : ι → ℝ) (g : ℝ → ℝ) :
    ∫ w, g w ∂(∑ j ∈ s, Measure.dirac (y j)) = ∑ j ∈ s, g (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hint : Integrable g (∑ j' ∈ s, Measure.dirac (y j')) := by
      clear ih hj
      induction s using Finset.induction_on with
      | empty => simp
      | insert j' s' hj' ih' =>
        rw [Finset.sum_insert hj']
        exact (integrable_dirac eNorm_lt_top).add_measure ih'
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      integral_add_measure (integrable_dirac eNorm_lt_top) hint, integral_dirac, ih]

private lemma restrict_symmCell_periodicLift {N : ℕ} (hN : 1 ≤ N) {x : Fin N → ℝ}
    (hx : ∀ p : Fin N, x p ∈ symmCell N) :
    (periodicLift N x).restrict (symmCell N) = ∑ p : Fin N, dirac (x p) := by
  apply CountingMeasure.toMeasure_injective
  ext A hA
  rw [CountingMeasure.toMeasure_restrict, Measure.restrict_apply hA, periodicLift_toMeasure hN x,
    CountingMeasure.toMeasure_sum, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Measure.sum_apply _ (hA.inter (measurableSet_symmCell N)), tsum_eq_single (0 : ℤ)]
  · simp only [Int.cast_zero, zero_mul, add_zero, CountingMeasure.toMeasure_dirac]
    rw [Measure.dirac_apply' _ (hA.inter (measurableSet_symmCell N)), Measure.dirac_apply' _ hA]
    by_cases hpA : x p ∈ A <;> simp [hpA, hx p]
  · intro m hm
    have hnot : x p + (m : ℝ) * (N : ℝ) ∉ A ∩ symmCell N := fun hmem ↦
      hm (unique_int_add_mem_symmCell hN hmem.2 (by simpa using hx p))
    rw [Measure.dirac_apply' _ (hA.inter (measurableSet_symmCell N)), indicator_of_notMem hnot]

private lemma restrict_symmCell_periodicLift_merge {N : ℕ} (hN : 1 ≤ N) {b c : ℝ}
    (hIoo : Ioo b c ⊆ symmCell N) (S : Finset (Fin N)) {y : Fin (N - S.card) → ℝ}
    {u : Fin S.card → ℝ} (hy : y ∈ extBox N S.card b c) (hu : u ∈ canonicalBox b c S.card) :
    (periodicLift N (mergeEquiv S (y, u))).restrict (symmCell N) =
      (∑ j : Fin (N - S.card), dirac (y j)) + (∑ i : Fin S.card, dirac (u i)) := by
  have hmem : (y, u) ∈ mergeEquiv S ⁻¹' sector N b c S :=
    (preimage_mergeEquiv_sector S hIoo).symm ▸ ⟨hy, hu⟩
  rw [restrict_symmCell_periodicLift hN (mem_symmBox.mp hmem.1)]
  calc ∑ p : Fin N, dirac (mergeEquiv S (y, u) p)
      = ∑ x : Fin (N - S.card) ⊕ Fin S.card,
          dirac (mergeEquiv S (y, u) (idxSumEquiv S x)) :=
        (Fintype.sum_equiv (idxSumEquiv S) _ _ fun _ ↦ rfl).symm
    _ = (∑ j : Fin (N - S.card), dirac (y j)) + (∑ i : Fin S.card, dirac (u i)) := by
        rw [Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [idxSumEquiv]; rw [mergeEquiv_outIdx]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [idxSumEquiv]; rw [mergeEquiv_inIdx]

private lemma countNat_periodicLift_merge {N : ℕ} (hN : 1 ≤ N) {b c : ℝ}
    (hIoo : Ioo b c ⊆ symmCell N) (S : Finset (Fin N)) {y : Fin (N - S.card) → ℝ}
    {u : Fin S.card → ℝ} (hy : y ∈ extBox N S.card b c) (hu : u ∈ canonicalBox b c S.card) :
    (periodicLift N (mergeEquiv S (y, u))).countNat (Ioo b c) = S.card := by
  let ξ := periodicLift N (mergeEquiv S (y, u))
  have hmeas_eq : (ξ : Measure ℝ) (Ioo b c) = (S.card : ℝ≥0∞) := by
    have hinter : Ioo b c ∩ symmCell N = Ioo b c := inter_eq_left.mpr hIoo
    calc (ξ : Measure ℝ) (Ioo b c)
        = ((ξ : Measure ℝ).restrict (symmCell N)) (Ioo b c) := by
          rw [Measure.restrict_apply measurableSet_Ioo, hinter]
      _ = ((ξ.restrict (symmCell N) : CountingMeasure ℝ) : Measure ℝ) (Ioo b c) := by
          rw [CountingMeasure.toMeasure_restrict]
      _ = ((∑ j : Fin (N - S.card), dirac (y j) +
            ∑ i : Fin S.card, dirac (u i) : CountingMeasure ℝ) : Measure ℝ) (Ioo b c) := by
          rw [restrict_symmCell_periodicLift_merge hN hIoo S hy hu]
      _ = (∑ j : Fin (N - S.card), Measure.dirac (y j) (Ioo b c)) +
            ∑ i : Fin S.card, Measure.dirac (u i) (Ioo b c) := by
          simp [CountingMeasure.toMeasure_add, CountingMeasure.toMeasure_sum,
            CountingMeasure.toMeasure_dirac, sum_apply]
      _ = 0 + ∑ _i : Fin S.card, (1 : ℝ≥0∞) := by
          congr 1
          · refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [Measure.dirac_apply' _ measurableSet_Ioo,
              indicator_of_notMem (mem_extBox.mp hy j).2]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Measure.dirac_apply' _ measurableSet_Ioo,
              indicator_of_mem (mem_canonicalBox.mp hu i), Pi.one_apply]
      _ = (S.card : ℝ≥0∞) := by simp
  have hcast : ((ξ.countNat (Ioo b c) : ℕ) : ℝ≥0∞) = (S.card : ℝ≥0∞) :=
    (CountingMeasure.natCast_countNat_eq_measure_of_isCompact_closure
      measurableSet_Ioo isCompact_closure_Ioo).trans hmeas_eq
  exact_mod_cast hcast

private def extPot (a : ℝ) (N : ℕ) (x₀ : ℝ) (S : Finset (Fin N))
    (y : Fin (N - S.card) → ℝ) (z : ℝ) : ℝ :=
  ∑ j : Fin (N - S.card), deltaPeriodic a N z x₀ (y j)

private lemma continuous_extPot {a : ℝ} (ha0 : 0 < a) (N : ℕ) (x₀ : ℝ)
    (S : Finset (Fin N)) (y : Fin (N - S.card) → ℝ) : Continuous (extPot a N x₀ S y) := by
  have heq : extPot a N x₀ S y =
      fun z ↦ ∑ j : Fin (N - S.card), deltaPeriodic a N z x₀ (y j) := funext fun _ ↦ rfl
  rw [heq]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  simp_rw [deltaPeriodic_def]
  exact ((continuous_periodicKernel ha0 N).comp (continuous_id.sub continuous_const)).sub
    continuous_const

private lemma finiteExteriorPotential_periodicLift_merge (a : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {b c : ℝ} (x₀ : ℝ) (hIoo : Ioo b c ⊆ symmCell N) (S : Finset (Fin N))
    {y : Fin (N - S.card) → ℝ} {u : Fin S.card → ℝ}
    (hy : y ∈ extBox N S.card b c) (hu : u ∈ canonicalBox b c S.card) :
    finiteExteriorPotential a N b c x₀ (periodicLift N (mergeEquiv S (y, u))) =
      extPot a N x₀ S y := by
  ext z
  let ξ := periodicLift N (mergeEquiv S (y, u))
  let D : Set ℝ := symmCell N \ Ioo b c
  have hD_meas : MeasurableSet D := (measurableSet_symmCell N).diff measurableSet_Ioo
  have hD_sub : D ⊆ symmCell N := sdiff_subset
  have hres : (ξ : Measure ℝ).restrict D = ∑ j : Fin (N - S.card), Measure.dirac (y j) := by
    calc (ξ : Measure ℝ).restrict D
        = ((ξ : Measure ℝ).restrict (symmCell N)).restrict D := by
          rw [Measure.restrict_restrict hD_meas, inter_eq_left.mpr hD_sub]
      _ = ((ξ.restrict (symmCell N) : CountingMeasure ℝ) : Measure ℝ).restrict D := by
          rw [CountingMeasure.toMeasure_restrict]
      _ = ((∑ j : Fin (N - S.card), Measure.dirac (y j)) +
            (∑ i : Fin S.card, Measure.dirac (u i))).restrict D := by
          rw [restrict_symmCell_periodicLift_merge hN hIoo S hy hu, CountingMeasure.toMeasure_add,
            CountingMeasure.toMeasure_sum, CountingMeasure.toMeasure_sum]
          simp [CountingMeasure.toMeasure_dirac]
      _ = (∑ j : Fin (N - S.card), (Measure.dirac (y j)).restrict D) +
            (∑ i : Fin S.card, (Measure.dirac (u i)).restrict D) := by
          rw [Measure.restrict_add, restrict_finsetSum, restrict_finsetSum]
      _ = (∑ j : Fin (N - S.card), Measure.dirac (y j)) + 0 := by
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦
              restrict_dirac_of_mem hD_meas (mem_extBox.mp hy j)
          · refine Finset.sum_eq_zero fun i _ ↦
              restrict_dirac_of_notMem hD_meas fun hmem ↦ hmem.2 (mem_canonicalBox.mp hu i)
      _ = ∑ j : Fin (N - S.card), Measure.dirac (y j) := add_zero _
  rw [finiteExteriorPotential_def, hres, integral_sum_dirac]
  rfl

private lemma restrict_Icc_resampleMap_periodicLift_merge {N : ℕ} (hN : 1 ≤ N)
    {b c R : ℝ} (hsub : Ioo b c ⊆ Icc (-R) R) (hRN : 2 * R < (N : ℝ))
    (S : Finset (Fin N)) {y : Fin (N - S.card) → ℝ} {u u' : Fin S.card → ℝ}
    (hy : y ∈ extBox N S.card b c) (hu : u ∈ canonicalBox b c S.card)
    (hu' : u' ∈ canonicalBox b c S.card) :
    (resampleMap b c S.card (periodicLift N (mergeEquiv S (y, u))) u').restrict (Icc (-R) R) =
      (periodicLift N (mergeEquiv S (y, u'))).restrict (Icc (-R) R) := by
  have hIcc_sub : Icc (-R) R ⊆ symmCell N := Icc_subset_symmCell hRN
  have hIoo_sub : Ioo b c ⊆ symmCell N := hsub.trans hIcc_sub
  let ξ := periodicLift N (mergeEquiv S (y, u))
  let ξ' := periodicLift N (mergeEquiv S (y, u'))
  let A : Set ℝ := Icc (-R) R ∩ (Ioo b c)ᶜ
  have hA_meas : MeasurableSet A := measurableSet_Icc.inter measurableSet_Ioo.compl
  have hA_sub : A ⊆ symmCell N := inter_subset_left.trans hIcc_sub
  apply CountingMeasure.toMeasure_injective
  rw [CountingMeasure.toMeasure_restrict, CountingMeasure.toMeasure_restrict, resampleMap_def,
    CountingMeasure.toMeasure_add, CountingMeasure.toMeasure_restrict,
    CountingMeasure.toMeasure_sum, Measure.restrict_add,
    Measure.restrict_restrict measurableSet_Icc]
  have hterm1 : (ξ : Measure ℝ).restrict A =
      ∑ j : Fin (N - S.card), (Measure.dirac (y j)).restrict (Icc (-R) R) := by
    calc (ξ : Measure ℝ).restrict A
        = ((ξ : Measure ℝ).restrict (symmCell N)).restrict A := by
          rw [Measure.restrict_restrict hA_meas, inter_eq_left.mpr hA_sub]
      _ = ((ξ.restrict (symmCell N) : CountingMeasure ℝ) : Measure ℝ).restrict A := by
          rw [CountingMeasure.toMeasure_restrict]
      _ = ((∑ j : Fin (N - S.card), Measure.dirac (y j)) +
            (∑ i : Fin S.card, Measure.dirac (u i))).restrict A := by
          rw [restrict_symmCell_periodicLift_merge hN hIoo_sub S hy hu,
            CountingMeasure.toMeasure_add, CountingMeasure.toMeasure_sum,
            CountingMeasure.toMeasure_sum]
          simp [CountingMeasure.toMeasure_dirac]
      _ = (∑ j : Fin (N - S.card), (Measure.dirac (y j)).restrict A) +
            (∑ i : Fin S.card, (Measure.dirac (u i)).restrict A) := by
          rw [Measure.restrict_add, restrict_finsetSum, restrict_finsetSum]
      _ = (∑ j : Fin (N - S.card), (Measure.dirac (y j)).restrict (Icc (-R) R)) + 0 := by
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Measure.restrict_restrict measurableSet_Icc,
              restrict_dirac_of_mem measurableSet_Ioo.compl (mem_extBox.mp hy j).2]
          · refine Finset.sum_eq_zero fun i _ ↦
              restrict_dirac_of_notMem hA_meas fun hmem ↦ hmem.2 (mem_canonicalBox.mp hu i)
      _ = ∑ j : Fin (N - S.card), (Measure.dirac (y j)).restrict (Icc (-R) R) := add_zero _
  have hterm2 : (∑ i : Fin S.card, ((dirac (u' i) : CountingMeasure ℝ) : Measure ℝ)).restrict
      (Icc (-R) R) = ∑ i : Fin S.card, (Measure.dirac (u' i)).restrict (Icc (-R) R) := by
    rw [restrict_finsetSum]
    simp [CountingMeasure.toMeasure_dirac]
  have hrhs : (ξ' : Measure ℝ).restrict (Icc (-R) R) =
      (∑ j : Fin (N - S.card), (Measure.dirac (y j)).restrict (Icc (-R) R)) +
        ∑ i : Fin S.card, (Measure.dirac (u' i)).restrict (Icc (-R) R) := by
    calc (ξ' : Measure ℝ).restrict (Icc (-R) R)
        = ((ξ' : Measure ℝ).restrict (symmCell N)).restrict (Icc (-R) R) := by
          rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hIcc_sub]
      _ = ((ξ'.restrict (symmCell N) : CountingMeasure ℝ) : Measure ℝ).restrict
            (Icc (-R) R) := by
          rw [CountingMeasure.toMeasure_restrict]
      _ = ((∑ j : Fin (N - S.card), Measure.dirac (y j)) +
            (∑ i : Fin S.card, Measure.dirac (u' i))).restrict (Icc (-R) R) := by
          rw [restrict_symmCell_periodicLift_merge hN hIoo_sub S hy hu',
            CountingMeasure.toMeasure_add, CountingMeasure.toMeasure_sum,
            CountingMeasure.toMeasure_sum]
          simp [CountingMeasure.toMeasure_dirac]
      _ = (∑ j : Fin (N - S.card), (Measure.dirac (y j)).restrict (Icc (-R) R)) +
            ∑ i : Fin S.card, (Measure.dirac (u' i)).restrict (Icc (-R) R) := by
          rw [Measure.restrict_add, restrict_finsetSum, restrict_finsetSum]
  change (ξ : Measure ℝ).restrict A + _ = _
  rw [hterm1, hterm2, hrhs]

private def extEnergy (a : ℝ) (N : ℕ) (x₀ : ℝ) (S : Finset (Fin N))
    (y : Fin (N - S.card) → ℝ) : ℝ :=
  (∑ j : Fin (N - S.card), ∑ j' : Fin (N - S.card),
    if outIdx S j < outIdx S j' then periodicKernel a N (y j - y j') else 0) +
  (∑ i : Fin S.card, ∑ i' : Fin S.card, if i < i' then periodicKernel a N 0 else 0) +
  (S.card : ℝ) * ∑ j : Fin (N - S.card), periodicKernel a N (x₀ - y j)

private lemma labeledEnergy_merge (a : ℝ) (N : ℕ) (x₀ : ℝ) (S : Finset (Fin N))
    (y : Fin (N - S.card) → ℝ) (u : Fin S.card → ℝ) :
    labeledEnergy a N (mergeEquiv S (y, u)) =
      extEnergy a N x₀ S y + finiteInsideEnergy a N S.card (extPot a N x₀ S y) u := by
  let x := mergeEquiv S (y, u)
  let G : Fin N → Fin N → ℝ :=
    fun p q ↦ if p < q then periodicKernel a N (x p - x q) else 0
  have hsplit : labeledEnergy a N x =
      (∑ j : Fin (N - S.card), ∑ j' : Fin (N - S.card), G (outIdx S j) (outIdx S j')) +
      (∑ j : Fin (N - S.card), ∑ i : Fin S.card, G (outIdx S j) (inIdx S i)) +
      (∑ i : Fin S.card, ∑ j : Fin (N - S.card), G (inIdx S i) (outIdx S j)) +
      (∑ i : Fin S.card, ∑ i' : Fin S.card, G (inIdx S i) (inIdx S i')) := by
    rw [labeledEnergy_def]
    change (∑ p : Fin N, ∑ q : Fin N, G p q) = _
    have h1 : ∀ p : Fin N, (∑ q : Fin N, G p q) =
        (∑ j' : Fin (N - S.card), G p (outIdx S j')) +
          (∑ i' : Fin S.card, G p (inIdx S i')) := fun p ↦ by
      rw [← (idxSumEquiv S).sum_comp, Fintype.sum_sum_type]
      rfl
    simp_rw [h1]
    rw [← (idxSumEquiv S).sum_comp, Fintype.sum_sum_type]
    simp only [idxSumEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib]
    ring
  have hout : (∑ j : Fin (N - S.card), ∑ j' : Fin (N - S.card), G (outIdx S j) (outIdx S j')) =
      ∑ j : Fin (N - S.card), ∑ j' : Fin (N - S.card),
        if outIdx S j < outIdx S j' then periodicKernel a N (y j - y j') else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    dsimp [G, x]; rw [mergeEquiv_outIdx, mergeEquiv_outIdx]
  have hin : (∑ i : Fin S.card, ∑ i' : Fin S.card, G (inIdx S i) (inIdx S i')) =
      (∑ i : Fin S.card, ∑ i' : Fin S.card,
        if i < i' then periodicKernel a N (u i - u i') - periodicKernel a N 0 else 0) +
      (∑ i : Fin S.card, ∑ i' : Fin S.card, if i < i' then periodicKernel a N 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    dsimp [G, x]
    rw [mergeEquiv_inIdx, mergeEquiv_inIdx]
    by_cases hij : i < i'
    · have hij' : inIdx S i < inIdx S i' := (inIdx_lt_inIdx S).mpr hij
      simp [hij, hij']
    · have hij' : ¬ (inIdx S i < inIdx S i') := fun h ↦ hij ((inIdx_lt_inIdx S).mp h)
      simp [hij, hij']
  have hcross :
      (∑ j : Fin (N - S.card), ∑ i : Fin S.card, G (outIdx S j) (inIdx S i)) +
      (∑ i : Fin S.card, ∑ j : Fin (N - S.card), G (inIdx S i) (outIdx S j)) =
      (∑ i : Fin S.card, extPot a N x₀ S y (u i)) +
      (S.card : ℝ) * ∑ j : Fin (N - S.card), periodicKernel a N (x₀ - y j) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ G (outIdx S j) (inIdx S i))]
    simp_rw [← Finset.sum_add_distrib]
    have hterm : (∑ i : Fin S.card, ∑ j : Fin (N - S.card),
        (G (outIdx S j) (inIdx S i) + G (inIdx S i) (outIdx S j))) =
        ∑ i : Fin S.card, ∑ j : Fin (N - S.card),
          (deltaPeriodic a N (u i) x₀ (y j) + periodicKernel a N (x₀ - y j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [G, x]
      rw [mergeEquiv_outIdx, mergeEquiv_inIdx, deltaPeriodic_def]
      rcases lt_trichotomy (outIdx S j) (inIdx S i) with hlt | heq | hgt
      · have hnot : ¬ (inIdx S i < outIdx S j) := not_lt.mpr hlt.le
        simp only [hlt, hnot, ↓reduceIte, add_zero]
        rw [← periodicKernel_neg a N (y j - u i), neg_sub]
        ring
      · exact False.elim (outIdx_ne_inIdx S j i heq)
      · have hnot : ¬ (outIdx S j < inIdx S i) := not_lt.mpr hgt.le
        simp only [hnot, hgt, ↓reduceIte, zero_add]
        ring
    rw [hterm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rfl
  rw [hsplit, hout, hin, extEnergy, finiteInsideEnergy_def]
  linarith [hcross]

/-! ### 5. Finite-Circle Gibbs Invariance Identity -/

private lemma integrableOn_symmBox_exp {a : ℝ} (ha0 : 0 < a) (β : ℝ) (N : ℕ) :
    IntegrableOn (fun y : Fin N → ℝ ↦ Real.exp (-β * labeledEnergy a N y)) (symmBox N) := by
  rw [symmBox]
  simp_rw [symmCell_def]
  exact ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_labeledEnergy ha0 N))).continuousOn
    ).integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc) |>.mono_set
    (Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self)

private lemma integrableOn_symmBox_mul {a : ℝ} (ha0 : 0 < a) (β : ℝ) (N : ℕ)
    {h : (Fin N → ℝ) → ℝ} (hh_meas : Measurable h) {C : ℝ} (hh_bd : ∀ y, |h y| ≤ C) :
    IntegrableOn (fun y : Fin N → ℝ ↦ Real.exp (-β * labeledEnergy a N y) * h y) (symmBox N) := by
  have hexp := integrableOn_symmBox_exp ha0 β N
  have hprod_meas : Measurable (fun y : Fin N → ℝ ↦ Real.exp (-β * labeledEnergy a N y) * h y) :=
    (Real.measurable_exp.comp (measurable_const.mul (measurable_labeledEnergy ha0 N))).mul hh_meas
  refine (hexp.const_mul (max C 0)).mono' hprod_meas.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left ((hh_bd y).trans (le_max_left C 0))
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- Finite-circle Gibbs conditional invariance identity
$\mathbb{E}_{\mu_N} \gamma_{N,\Lambda} F = \mathbb{E}_{\mu_N} F$ for bounded measurable local
observables $F$ supported in
$[-R, R]$ when $\Lambda = (b, c) \subseteq [-R, R]$ and $2 R < N$. -/
theorem integral_finiteCanonicalKernel_eq_periodicEnsembleLaw
    {a β b c x₀ R : ℝ} (ha0 : 0 < a) (hbc : b < c) (hR : 0 < R)
    (hsub : Ioo b c ⊆ Icc (-R) R) {N : ℕ} (hRN : 2 * R < (N : ℝ))
    {F : CountingMeasure ℝ → ℝ} (hF_meas : Measurable F) {C_F : ℝ}
    (hF_bd : ∀ ω, |F ω| ≤ C_F)
    (hF_loc : ∀ ω₁ ω₂ : CountingMeasure ℝ,
      ω₁.restrict (Icc (-R) R) = ω₂.restrict (Icc (-R) R) → F ω₁ = F ω₂) :
    ∫ ξ, (∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ N ξ))
        ∂(periodicEnsembleLaw a β N) =
      ∫ ξ, F ξ ∂(periodicEnsembleLaw a β N) := by
  have hN : 1 ≤ N := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hNpos
  have hIoo_sub : Ioo b c ⊆ symmCell N := Ioo_subset_symmCell hsub hRN
  let gL : CountingMeasure ℝ → ℝ :=
    fun ξ ↦ ∫ ω', F ω' ∂(finiteCanonicalKernel a β b c x₀ N ξ)
  let κ : ProbabilityTheory.Kernel (CountingMeasure ℝ) (CountingMeasure ℝ) :=
    ⟨finiteCanonicalKernel a β b c x₀ N, measurable_finiteCanonicalKernel ha0 hbc N⟩
  have hgL_meas : Measurable gL :=
    (hF_meas.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hgL_bd : ∀ ξ, |gL ξ| ≤ C_F := fun ξ ↦ by
    have _ := isProbabilityMeasure_finiteCanonicalKernel (β := β) (x₀ := x₀) ha0 hbc N ξ
    refine (abs_integral_le_integral_abs).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_const C_F) (ae_of_all _ hF_bd)).trans_eq ?_)
    simp
  rw [integral_periodicEnsembleLaw_eq_symmBox ha0 hN hgL_meas,
    integral_periodicEnsembleLaw_eq_symmBox ha0 hN hF_meas]
  congr 1
  let ΦL : (Fin N → ℝ) → ℝ :=
    fun y ↦ Real.exp (-β * labeledEnergy a N y) * gL (periodicLift N y)
  let ΦR : (Fin N → ℝ) → ℝ :=
    fun y ↦ Real.exp (-β * labeledEnergy a N y) * F (periodicLift N y)
  have hΦL_int : IntegrableOn ΦL (symmBox N) :=
    integrableOn_symmBox_mul ha0 β N (hgL_meas.comp (measurable_periodicLift hN))
      fun y ↦ hgL_bd (periodicLift N y)
  have hΦR_int : IntegrableOn ΦR (symmBox N) :=
    integrableOn_symmBox_mul ha0 β N (hF_meas.comp (measurable_periodicLift hN))
      fun y ↦ hF_bd (periodicLift N y)
  rw [← biUnion_sector_eq_symmBox N b c,
    integral_biUnion_finset Finset.univ (fun S _ ↦ measurableSet_sector N b c S)
      (pairwise_disjoint_sector N b c) (fun S _ ↦ hΦL_int.mono_set (sep_subset _ _)),
    integral_biUnion_finset Finset.univ (fun S _ ↦ measurableSet_sector N b c S)
      (pairwise_disjoint_sector N b c) (fun S _ ↦ hΦR_int.mono_set (sep_subset _ _))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  let k := S.card
  have hmp := measurePreserving_mergeEquiv S
  have hpre := preimage_mergeEquiv_sector S hIoo_sub
  have hΦL_prod : IntegrableOn (fun p ↦ ΦL (mergeEquiv S p))
      (extBox N k b c ×ˢ canonicalBox b c k) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hpre]
    exact (hmp.integrableOn_comp_preimage (mergeEquiv S).measurableEmbedding).mpr
      (hΦL_int.mono_set (sep_subset _ _))
  have hΦR_prod : IntegrableOn (fun p ↦ ΦR (mergeEquiv S p))
      (extBox N k b c ×ˢ canonicalBox b c k) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hpre]
    exact (hmp.integrableOn_comp_preimage (mergeEquiv S).measurableEmbedding).mpr
      (hΦR_int.mono_set (sep_subset _ _))
  rw [← hmp.setIntegral_preimage_emb (mergeEquiv S).measurableEmbedding ΦL (sector N b c S),
    ← hmp.setIntegral_preimage_emb (mergeEquiv S).measurableEmbedding ΦR (sector N b c S),
    hpre, Measure.volume_eq_prod, setIntegral_prod _ hΦL_prod, setIntegral_prod _ hΦR_prod]
  refine setIntegral_congr_fun (measurableSet_extBox N k b c) fun y hy ↦ ?_
  let W := extPot a N x₀ S y
  have hW_cont : ContinuousOn W (Icc b c) := (continuous_extPot ha0 N x₀ S y).continuousOn
  let Z := finitePartitionFn a β b c N k W
  have hZ_pos : 0 < Z := finitePartitionFn_pos ha0 hbc N k hW_cont
  let IF : ℝ := ∫ u' in canonicalBox b c k,
    finiteInsideWeight a β N k W u' * F (periodicLift N (mergeEquiv S (y, u')))
  have hinnerL : ∀ u ∈ canonicalBox b c k,
      ΦL (mergeEquiv S (y, u)) =
        (Real.exp (-β * extEnergy a N x₀ S y) * (Z⁻¹ * IF)) *
          finiteInsideWeight a β N k W u := by
    intro u hu
    let ξ := periodicLift N (mergeEquiv S (y, u))
    have hcnt : ξ.countNat (Ioo b c) = k :=
      countNat_periodicLift_merge hN hIoo_sub S hy hu
    have hpot : finiteExteriorPotential a N b c x₀ ξ = W :=
      finiteExteriorPotential_periodicLift_merge a hN x₀ hIoo_sub S hy hu
    have hgL_eq : gL ξ = Z⁻¹ * IF := by
      dsimp only [gL]
      rw [integral_finiteCanonicalKernel ha0 hbc N ξ hF_meas, hcnt, hpot]
      congr 1
      refine setIntegral_congr_fun (measurableSet_canonicalBox b c k) fun u' hu' ↦ ?_
      rw [hF_loc _ _ (restrict_Icc_resampleMap_periodicLift_merge hN hsub hRN S hy hu hu')]
    have hexp_eq : Real.exp (-β * labeledEnergy a N (mergeEquiv S (y, u))) =
        Real.exp (-β * extEnergy a N x₀ S y) * finiteInsideWeight a β N k W u := by
      rw [labeledEnergy_merge a N x₀ S y u, mul_add, Real.exp_add, finiteInsideWeight_def]
    dsimp only [ΦL]
    rw [hexp_eq, hgL_eq]
    ring
  rw [setIntegral_congr_fun (measurableSet_canonicalBox b c k) hinnerL, integral_const_mul,
    ← finitePartitionFn_def]
  change (Real.exp (-β * extEnergy a N x₀ S y) * (Z⁻¹ * IF)) * Z = _
  rw [show (Real.exp (-β * extEnergy a N x₀ S y) * (Z⁻¹ * IF)) * Z =
      Real.exp (-β * extEnergy a N x₀ S y) * (Z⁻¹ * Z) * IF by ring,
    inv_mul_cancel₀ hZ_pos.ne', mul_one, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_canonicalBox b c k) fun u' _ ↦ ?_
  dsimp only [ΦR]
  rw [labeledEnergy_merge a N x₀ S y u', mul_add, Real.exp_add, finiteInsideWeight_def]
  ring

end Papers.arxiv_2609_28503
