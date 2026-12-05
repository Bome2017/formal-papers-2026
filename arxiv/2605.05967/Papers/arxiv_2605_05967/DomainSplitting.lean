module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2605_05967.Defs
public import Papers.arxiv_2605_05967.DomainSplittingPartition
public import Papers.arxiv_2605_05967.OnlineConfidence
public import Papers.arxiv_2605_05967.OnlineSupermartingale

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2605_05967.OfflineEstimation

/-!
# Domain-Splitting Misspecified Kernelized Bandits: Confidence and Regret Bound

Formalizes the multi-region high-probability confidence lemma `\label{lem:miss_err}`
(`prob_all_regions_confidence`), the domain-splitting regret theorem `\label{thm:regretbound}`
(`regretbound_piMisspecGPUCB`), and a concrete joint non-vacuity witness
(`exists_witness_regretbound_piMisspecGPUCB`) for Algorithm 1 in
Section 4 and Appendix C.1-C.2 of `main.tex` (`arXiv:2605.05967v1`).
Verified against standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05967

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Multi-Region Online Confidence Bound -/

section MultiRegionConfidence

private lemma root_eq_of_level_zero {m : ℕ} {A : DyadicSubcube m} (h : A.level = 0) :
    A = DyadicSubcube.root m := by
  ext j
  · rw [h, DyadicSubcube.root_level]
  · have hlt := A.coord_lt j
    rw [h, pow_zero, Nat.lt_one_iff] at hlt
    simp [hlt]

private lemma selReg_ne_root_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) {t : ℕ} (ht : 1 ≤ t) :
    ∀ C ∈ tr.activePart t ω, C ≠ DyadicSubcube.root m := by
  have hmem0 := tr.selReg_mem 0 ω
  rw [tr.part_init ω, Finset.mem_singleton] at hmem0
  have hsp : (tr.selReg 0 ω).scale ^ (-b) ≤
      ((localCount tr.selReg (tr.selReg 0 ω) 0 ω + 1 : ℕ) : ℝ) := by
    rw [hmem0, DyadicSubcube.root_scale, Real.one_rpow, localCount_zero]
    norm_num
  intro C hC
  exact hmem0 ▸ (not_ancestor_after_split tr ω hsp t ht C hC).1

private lemma activeQueries_mem_region {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (A : DyadicSubcube m)
    (s : ℕ) (ω : Ω) (hact : regionMask tr.selReg A s ω = true) :
    tr.selPt s ω ∈ A.toSet := by
  rw [regionMask_eq_true_iff] at hact
  exact hact ▸ tr.selPt_mem s ω

private lemma measurable_regionMask {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (A : DyadicSubcube m) (t : ℕ) :
    Measurable[ℱ t] (regionMask tr.selReg A t) := by
  have heq : {ω | tr.selReg t ω = A} =
      {ω | (tr.selReg t ω).level = A.level} ∩
        ⋂ j : Fin m, {ω | (tr.selReg t ω).coord j = A.coord j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨congrArg DyadicSubcube.level h, fun j ↦ congrArg (·.coord j) h⟩,
      fun ⟨hl, hc⟩ ↦ DyadicSubcube.ext hl (funext hc)⟩
  have hmEq : MeasurableSet[ℱ t] {ω | tr.selReg t ω = A} := by
    rw [heq]
    refine ((tr.measurable_selReg t).1 (MeasurableSingletonClass.measurableSet_singleton _)).inter
      (MeasurableSet.iInter fun j ↦ (tr.measurable_selReg t).2 j
        (MeasurableSingletonClass.measurableSet_singleton _))
  have hpre : ∀ bval : Bool, MeasurableSet[ℱ t] ((regionMask tr.selReg A t) ⁻¹' {bval}) := by
    intro bval; cases bval
    · rw [show (regionMask tr.selReg A t) ⁻¹' {false} = {ω | tr.selReg t ω = A}ᶜ by
        ext ω; simp [regionMask_eq_false_iff]]
      exact hmEq.compl
    · rw [show (regionMask tr.selReg A t) ⁻¹' {true} = {ω | tr.selReg t ω = A} by
        ext ω; simp [regionMask_eq_true_iff]]
      exact hmEq
  intro s _
  classical
  have hs_eq : (regionMask tr.selReg A t) ⁻¹' s =
      (if true ∈ s then (regionMask tr.selReg A t) ⁻¹' {true} else ∅) ∪
        (if false ∈ s then (regionMask tr.selReg A t) ⁻¹' {false} else ∅) := by
    ext ω; cases h : regionMask tr.selReg A t ω <;> simp [h]
  rw [hs_eq]
  refine @MeasurableSet.union Ω (ℱ t) _ _ ?_ ?_
  · split_ifs
    · exact hpre true
    · exact @MeasurableSet.empty Ω (ℱ t)
  · split_ifs
    · exact hpre false
    · exact @MeasurableSet.empty Ω (ℱ t)

private lemma measurable_active_kernel_of_subcube {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {m : ℕ} {k : unitCube m → unitCube m → ℝ} {N0 : ℕ}
    {alpha s C3 C4 : ℝ} (hspec : HasSubdomainSpectralDecay k N0 alpha s C3 C4)
    {A : Set (unitCube m)} {rho : ℝ} (hA : IsSubcube A rho)
    (xs : ℕ → Ω → unitCube m) (hxs_meas : ∀ t, Measurable[ℱ t] (xs t))
    (hxs_mem : ∀ t ω, xs t ω ∈ A) (s₁ s₂ : ℕ) :
    Measurable[ℱ (max s₁ s₂)] (fun ω ↦ k (xs s₁ ω) (xs s₂ ω)) := by
  have hk_sub : Measurable (fun p : A × A ↦ k p.1.1 p.2.1) := hspec.measurable_subcube hA
  have hp1 : Measurable[ℱ (max s₁ s₂)] (fun ω ↦ (⟨xs s₁ ω, hxs_mem s₁ ω⟩ : A)) :=
    ((hxs_meas s₁).mono (ℱ.mono (le_max_left s₁ s₂)) le_rfl).subtype_mk
  have hp2 : Measurable[ℱ (max s₁ s₂)] (fun ω ↦ (⟨xs s₂ ω, hxs_mem s₂ ω⟩ : A)) :=
    ((hxs_meas s₂).mono (ℱ.mono (le_max_right s₁ s₂)) le_rfl).subtype_mk
  exact hk_sub.comp (hp1.prodMk hp2)

private lemma activeIdxList_congr_lt {Ω : Type*} (a₁ a₂ : ℕ → Ω → Bool) {n t : ℕ} (ht : t ≤ n)
    (h : ∀ s < n, ∀ ω, a₁ s ω = a₂ s ω) (ω : Ω) :
    activeIdxList a₁ t ω = activeIdxList a₂ t ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [activeIdxList_succ, activeIdxList_succ, ih (Nat.le_of_succ_le ht), h t ht ω]

private lemma activeCount_congr_lt {Ω : Type*} (a₁ a₂ : ℕ → Ω → Bool) {n t : ℕ} (ht : t ≤ n)
    (h : ∀ s < n, ∀ ω, a₁ s ω = a₂ s ω) (ω : Ω) :
    activeCount a₁ t ω = activeCount a₂ t ω := by
  rw [activeCount_def, activeCount_def, activeIdxList_congr_lt a₁ a₂ ht h ω]

private lemma activeIdx_congr_lt {Ω : Type*} (a₁ a₂ : ℕ → Ω → Bool) {n t : ℕ} (ht : t ≤ n)
    (h : ∀ s < n, ∀ ω, a₁ s ω = a₂ s ω) (ω : Ω) (i : Fin (activeCount a₁ t ω)) :
    activeIdx a₁ t ω i =
      activeIdx a₂ t ω (Fin.cast (activeCount_congr_lt a₁ a₂ ht h ω) i) := by
  simp [activeIdx_def, activeIdxList_congr_lt a₁ a₂ ht h ω]

private lemma sampleInfoGain_congr_len {X : Type*} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (z₁ : Fin n₁ → X) (z₂ : Fin n₂ → X) (hz : ∀ i, z₁ i = z₂ (Fin.cast hn i))
    (k : X → X → ℝ) (lam : ℝ) :
    sampleInfoGain k z₁ lam = sampleInfoGain k z₂ lam := by
  subst hn; obtain rfl : z₁ = z₂ := funext hz; rfl

private lemma unnormPosteriorStd_congr_len {X : Type*} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (z₁ : Fin n₁ → X) (z₂ : Fin n₂ → X) (hz : ∀ i, z₁ i = z₂ (Fin.cast hn i))
    (k : X → X → ℝ) (lam : ℝ) (x : X) :
    unnormPosteriorStd k z₁ lam x = unnormPosteriorStd k z₂ lam x := by
  subst hn; obtain rfl : z₁ = z₂ := funext hz; rfl

private lemma krrQuadForm_congr_len {X : Type*} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (z₁ : Fin n₁ → X) (z₂ : Fin n₂ → X) (hz : ∀ i, z₁ i = z₂ (Fin.cast hn i))
    (e₁ : Fin n₁ → ℝ) (e₂ : Fin n₂ → ℝ) (he : ∀ i, e₁ i = e₂ (Fin.cast hn i))
    (k : X → X → ℝ) (lam : ℝ) :
    krrQuadForm k z₁ e₁ lam = krrQuadForm k z₂ e₂ lam := by
  subst hn; obtain rfl : z₁ = z₂ := funext hz; obtain rfl : e₁ = e₂ := funext he; rfl

private lemma unnormKRR_congr_len {X : Type*} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (z₁ : Fin n₁ → X) (z₂ : Fin n₂ → X) (hz : ∀ i, z₁ i = z₂ (Fin.cast hn i))
    (e₁ : Fin n₁ → ℝ) (e₂ : Fin n₂ → ℝ) (he : ∀ i, e₁ i = e₂ (Fin.cast hn i))
    (k : X → X → ℝ) (lam : ℝ) (x : X) :
    unnormKRR k z₁ e₁ lam x = unnormKRR k z₂ e₂ lam x := by
  subst hn; obtain rfl : z₁ = z₂ := funext hz; obtain rfl : e₁ = e₂ := funext he; rfl

private lemma abs_fStar_le_norm_mul_posteriorStd_zero {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : RKHS.IsScalarIdKernel H k) (fStar : H) (zs : Fin 0 → X) (lam : ℝ) (x : X) :
    |unnormKRR k zs (fun _ ↦ 0) lam x - fStar x| ≤
      ‖fStar‖ * unnormPosteriorStd k zs lam x := by
  have h0 : unnormKRR k zs (fun _ ↦ 0) lam x = 0 := by simp [unnormKRR_apply]
  have hvar : unnormPosteriorVar k zs lam x = k x x := by
    simp [unnormPosteriorVar_apply, dotProduct]
  have hf := RKHS.IsScalarIdKernel.norm_apply_le hk fStar x
  rw [Real.norm_eq_abs] at hf
  rw [h0, zero_sub, abs_neg, unnormPosteriorStd_def, hvar, mul_comm]
  exact hf

private lemma abs_unnormKRR_sub_fStar_le_regionBeta {m : ℕ} {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (unitCube m) ℝ]
    {k : unitCube m → unitCube m → ℝ} {κ : ℝ} (hk_stat : IsStationaryBoundedKernel k κ)
    (hk_id : RKHS.IsScalarIdKernel H k) {fStar : H} {B : ℝ} (hB : ‖fStar‖ ≤ B)
    {f : unitCube m → ℝ} {eps : ℝ} (hmisspec : ∀ x : unitCube m, |f x - fStar x| ≤ eps)
    {n : ℕ} {b lam R delta : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    (selReg : ℕ → Ω → DyadicSubcube m) (selPt : ℕ → Ω → unitCube m)
    (obs noise : ℕ → Ω → ℝ) (hselPt : ∀ s ω, selPt s ω ∈ (selReg s ω).toSet)
    (hobs : ∀ s < n, ∀ ω, obs s ω = f (selPt s ω) + noise s ω)
    {A : DyadicSubcube m} {t : ℕ} (ht : t < n) {ω : Ω}
    (hq_le : krrQuadForm k (activeQueries selPt (regionMask selReg A) t ω)
        (activeObs noise (regionMask selReg A) t ω) lam ≤
      2 * R ^ 2 * (Real.log (1 / (delta / (candCount n m b : ℝ))) +
        sampleInfoGain k (activeQueries selPt (regionMask selReg A) t ω) lam))
    {x : unitCube m} :
    |unnormKRR k (activeQueries selPt (regionMask selReg A) t ω)
        (activeObs obs (regionMask selReg A) t ω) lam x - fStar x| ≤
      regionBeta k n b lam R B eps delta A (localCount selReg A t ω) *
        unnormPosteriorStd k (activeQueries selPt (regionMask selReg A) t ω) lam x := by
  have hpsd := fun N (zs : Fin N → unitCube m) ↦
    posSemidef_kernelGramMatrix_of_isScalarIdKernel hk_id zs
  let mask := regionMask selReg A
  let zs := activeQueries selPt mask t ω
  let N_t := activeCount mask t ω
  have hkd : unnormKRR k zs (activeObs obs mask t ω) lam x - fStar x =
      (unnormKRR k zs (fun i ↦ fStar (zs i)) lam x - fStar x) +
        unnormKRR k zs (fun i ↦ f (zs i) - fStar (zs i)) lam x +
        unnormKRR k zs (activeObs noise mask t ω) lam x := by
    have hod : activeObs obs mask t ω =
        (fun i ↦ fStar (zs i)) + (fun i ↦ f (zs i) - fStar (zs i)) + activeObs noise mask t ω := by
      ext i
      have hi := activeIdx_lt_and_active mask t ω i
      simp only [activeObs_apply, Pi.add_apply, hobs _ (hi.1.trans ht) ω]
      have hzs_eq : zs i = selPt (activeIdx mask t ω i) ω := activeQueries_apply selPt mask t ω i
      rw [hzs_eq]; ring
    rw [hod, unnormKRR_add, unnormKRR_add]; ring
  have hsn := unnormPosteriorStd_nonneg k zs lam x
  have hbi := (abs_unnormKRR_sub_le_norm_mul_posteriorStd hk_id fStar zs x hlam).trans
    (mul_le_mul_of_nonneg_right hB hsn)
  have hmi : |unnormKRR k zs (fun i ↦ f (zs i) - fStar (zs i)) lam x| ≤
      eps * Real.sqrt ((N_t : ℝ) / lam) * unnormPosteriorStd k zs lam x :=
    abs_unnormKRR_le_of_abs_le k zs (fun i ↦ f (zs i) - fStar (zs i)) x (hpsd _ _) hlam
      fun i ↦ hmisspec (zs i)
  have hzm : ∀ i : Fin N_t, zs i ∈ A.toSet := fun i ↦ by
    have hi := activeIdx_lt_and_active mask t ω i
    have hreg : selReg (activeIdx mask t ω i) ω = A :=
      (regionMask_eq_true_iff selReg A _ ω).mp hi.2
    have hzs_eq : zs i = selPt (activeIdx mask t ω i) ω := activeQueries_apply selPt mask t ω i
    rw [hzs_eq, ← hreg]
    exact hselPt _ ω
  have hig := sampleInfoGain_le_maxInfoGain_of_mem k A.toSet hzm
    (fun xs' ↦ hpsd _ fun i ↦ (xs' i).1) hlam (fun z _ ↦ hk_stat.diag_le z)
  have hq_le' : krrQuadForm k zs (activeObs noise mask t ω) lam ≤
      R ^ 2 * (2 * (Real.log ((candCount n m b : ℝ) / delta) +
        maxInfoGain k A.toSet lam N_t)) := by
    have hlog_eq : Real.log (1 / (delta / (candCount n m b : ℝ))) =
        Real.log ((candCount n m b : ℝ) / delta) := by rw [one_div_div]
    rw [hlog_eq] at hq_le
    have h2 : 2 * R ^ 2 * (Real.log ((candCount n m b : ℝ) / delta) + sampleInfoGain k zs lam) ≤
        2 * R ^ 2 * (Real.log ((candCount n m b : ℝ) / delta) + maxInfoGain k A.toSet lam N_t) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hig) (by positivity)
    linarith
  have hsq : Real.sqrt (krrQuadForm k zs (activeObs noise mask t ω) lam) ≤
      R * Real.sqrt (2 * (Real.log ((candCount n m b : ℝ) / delta) +
        maxInfoGain k A.toSet lam N_t)) :=
    (Real.sqrt_le_sqrt hq_le').trans_eq (by rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR])
  have hno : |unnormKRR k zs (activeObs noise mask t ω) lam x| ≤
      (R / Real.sqrt lam) * Real.sqrt (2 * (Real.log ((candCount n m b : ℝ) / delta) +
        maxInfoGain k A.toSet lam N_t)) * unnormPosteriorStd k zs lam x :=
    (abs_unnormKRR_le_posteriorStd_mul_quadForm k zs (activeObs noise mask t ω) x
      (hpsd _ _) hlam).trans ((mul_le_mul_of_nonneg_left hsq
        (div_nonneg hsn (Real.sqrt_nonneg _))).trans_eq (by ring))
  have hbeta_eq : regionBeta k n b lam R B eps delta A (localCount selReg A t ω) =
      (R / Real.sqrt lam) * Real.sqrt (2 * (Real.log ((candCount n m b : ℝ) / delta) +
        maxInfoGain k A.toSet lam N_t)) + B + eps * Real.sqrt ((N_t : ℝ) / lam) := by
    rw [regionBeta_def, localCount_def]
  rw [hbeta_eq, hkd]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)

private lemma measurable_matrix_det_local {Ω : Type*} {m₁ : MeasurableSpace Ω} {m : ℕ}
    {M : Ω → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, Measurable[m₁] (fun ω ↦ M ω i j)) :
    Measurable[m₁] (fun ω ↦ (M ω).det) := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hM (σ i) i)

private lemma measurable_matrix_inv_apply_local {Ω : Type*} {m₁ : MeasurableSpace Ω} {m : ℕ}
    {M : Ω → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, Measurable[m₁] (fun ω ↦ M ω i j))
    (i j : Fin m) : Measurable[m₁] (fun ω ↦ (M ω)⁻¹ i j) := by
  have hadj : Measurable[m₁] (fun ω ↦ (M ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]; refine measurable_matrix_det_local fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hr]; exact hM r c
  simp_rw [fun ω ↦ show (M ω)⁻¹ i j = ((M ω).det)⁻¹ * (M ω).adjugate i j by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact (measurable_matrix_det_local hM).inv.mul hadj

private def activeMaskListLocal : ∀ t : ℕ, (Fin t → Bool) → List ℕ
  | 0, _ => []
  | t + 1, b => if b (Fin.last t) then activeMaskListLocal t (b ∘ Fin.castSucc) ++ [t]
                else activeMaskListLocal t (b ∘ Fin.castSucc)

private lemma activeIdxList_eq_mask_local {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeIdxList active t ω = activeMaskListLocal t (fun i ↦ active i.1 ω) := by
  induction t with
  | zero => rw [activeIdxList_zero]; rfl
  | succ t ih =>
    rw [activeIdxList_succ]
    change (if active t ω then activeIdxList active t ω ++ [t] else activeIdxList active t ω) =
      if active t ω then activeMaskListLocal t (fun i ↦ active i.1 ω) ++ [t]
      else activeMaskListLocal t (fun i ↦ active i.1 ω)
    rw [ih]

private lemma lt_of_mem_activeMaskList_local {t : ℕ} {b : Fin t → Bool} {s : ℕ}
    (hs : s ∈ activeMaskListLocal t b) : s < t := by
  induction t with
  | zero => simp [activeMaskListLocal] at hs
  | succ t ih =>
    dsimp [activeMaskListLocal] at hs; split_ifs at hs
    · rcases List.mem_append.mp hs with h | h
      · exact (ih h).trans (Nat.lt_succ_self t)
      · rw [List.mem_singleton.mp h]; exact Nat.lt_succ_self t
    · exact (ih hs).trans (Nat.lt_succ_self t)

private lemma measurable_of_activeMask_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {active : ℕ → Ω → Bool} (hact : ∀ t, Measurable[ℱ t] (active t))
    (t : ℕ) (F : Ω → ℝ) (G : (b : Fin t → Bool) → Ω → ℝ)
    (hG_eq : ∀ ω, F ω = G (fun i ↦ active i.1 ω) ω)
    (hG_meas : ∀ b : Fin t → Bool, Measurable[ℱ t] (G b)) : Measurable[ℱ t] F := by
  have hsum : F = fun ω ↦ ∑ b : Fin t → Bool,
      Set.indicator {ω' | (fun i : Fin t ↦ active i.1 ω') = b} (G b) ω := by
    ext ω; rw [Finset.sum_eq_single (fun i : Fin t ↦ active i.1 ω)]
    · rw [Set.indicator_of_mem rfl, hG_eq]
    · intro b _ hb; exact Set.indicator_of_notMem (fun (h : (fun i : Fin t ↦ active i.1 ω) = b) ↦
        hb h.symm) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]; refine Finset.measurable_sum Finset.univ fun b _ ↦ (hG_meas b).indicator ?_
  rw [show {ω | (fun i : Fin t ↦ active i.1 ω) = b} = ⋂ i : Fin t, {ω | active i.1 ω = b i} by
    ext; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ ℱ.mono i.2.le _
    ((hact i.1) (MeasurableSingletonClass.measurableSet_singleton _))

private lemma measurable_sampleInfoGain_and_quadForm {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (k : X → X → ℝ) {xs : ℕ → Ω → X} {active : ℕ → Ω → Bool}
    {η : ℕ → Ω → ℝ} (hact : ∀ t, Measurable[ℱ t] (active t))
    (hk_meas : ∀ s₁ s₂, Measurable[ℱ (max s₁ s₂)] (fun ω ↦ k (xs s₁ ω) (xs s₂ ω)))
    (hη_meas : ∀ s, Measurable[ℱ (s + 1)] (η s)) (lam : ℝ) (t : ℕ) :
    Measurable[ℱ t] (fun ω ↦ sampleInfoGain k (activeQueries xs active t ω) lam) ∧
    Measurable[ℱ t] (fun ω ↦
      krrQuadForm k (activeQueries xs active t ω) (activeObs η active t ω) lam) := by
  let qm := fun (b : Fin t → Bool) (i : Fin (activeMaskListLocal t b).length) (ω : Ω) ↦
    xs ((activeMaskListLocal t b)[i.1]'i.2) ω
  let em := fun (b : Fin t → Bool) (i : Fin (activeMaskListLocal t b).length) (ω : Ω) ↦
    η ((activeMaskListLocal t b)[i.1]'i.2) ω
  have hk_lt : ∀ {s₁ s₂}, s₁ ≤ t → s₂ ≤ t → Measurable[ℱ t] (fun ω ↦ k (xs s₁ ω) (xs s₂ ω)) :=
    fun h₁ h₂ ↦ (hk_meas _ _).mono (ℱ.mono (max_le h₁ h₂)) le_rfl
  have hqm : ∀ b i j, Measurable[ℱ t] (fun ω ↦ k (qm b i ω) (qm b j ω)) := fun b i j ↦
    hk_lt (lt_of_mem_activeMaskList_local (List.getElem_mem i.2)).le
      (lt_of_mem_activeMaskList_local (List.getElem_mem j.2)).le
  have hemm : ∀ b i, Measurable[ℱ t] (em b i) := fun b i ↦
    (hη_meas _).mono (ℱ.mono (Nat.succ_le_of_lt
      (lt_of_mem_activeMaskList_local (List.getElem_mem i.2)))) le_rfl
  have hinv : ∀ b i j, Measurable[ℱ t] (fun ω ↦ (kernelGramMatrix k (fun r ↦ qm b r ω) +
      lam • (1 : Matrix (Fin (activeMaskListLocal t b).length)
        (Fin (activeMaskListLocal t b).length) ℝ))⁻¹ i j) := fun b ↦
    measurable_matrix_inv_apply_local (fun r c ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, kernelGramMatrix_apply, smul_eq_mul]
      exact (hqm b r c).add measurable_const)
  have hlen : ∀ ω,
      activeCount active t ω = (activeMaskListLocal t fun i ↦ active i.1 ω).length := fun ω ↦ by
    rw [activeCount_def, activeIdxList_eq_mask_local]
  have hq_eq : ∀ ω i, activeQueries xs active t ω i = qm (fun j ↦ active j.1 ω) ⟨i.1,
    hlen ω ▸ i.2⟩ ω := fun ω i ↦ by
    rw [activeQueries_apply, activeIdx_def]
    simp [qm, activeIdxList_eq_mask_local]
  have ho_eq : ∀ ω i, activeObs η active t ω i = em (fun j ↦ active j.1 ω) ⟨i.1,
    hlen ω ▸ i.2⟩ ω := fun ω i ↦ by
    rw [activeObs_apply, activeIdx_def]
    simp [em, activeIdxList_eq_mask_local]
  have hsg_congr : ∀ {n₁ n₂} (hn : n₁ = n₂) (z₁ : Fin n₁ → X) (z₂ : Fin n₂ → X),
      (∀ i, z₁ i = z₂ (Fin.cast hn i)) →
      sampleInfoGain k z₁ lam = sampleInfoGain k z₂ lam := fun hn z₁ z₂ hz ↦
    sampleInfoGain_congr_len hn z₁ z₂ hz k lam
  have hqf_congr : ∀ {n₁ n₂} (hn : n₁ = n₂) (z₁ : Fin n₁ → X) (z₂ : Fin n₂ → X),
      (∀ i, z₁ i = z₂ (Fin.cast hn i)) → ∀ (e₁ : Fin n₁ → ℝ) (e₂ : Fin n₂ → ℝ),
      (∀ i, e₁ i = e₂ (Fin.cast hn i)) →
      krrQuadForm k z₁ e₁ lam = krrQuadForm k z₂ e₂ lam := fun hn z₁ z₂ hz e₁ e₂ he ↦
    krrQuadForm_congr_len hn z₁ z₂ hz e₁ e₂ he k lam
  refine ⟨measurable_of_activeMask_local hact t _
      (fun b ω ↦ sampleInfoGain k (fun i ↦ qm b i ω) lam)
      (fun ω ↦ hsg_congr (hlen ω) _ _ (hq_eq ω)) (fun b ↦ by
        simp only [sampleInfoGain_def]
        exact measurable_const.mul
          (Real.measurable_log.comp (measurable_matrix_det_local fun i j ↦ by
            simp only [Matrix.add_apply, Matrix.smul_apply, kernelGramMatrix_apply, smul_eq_mul]
            exact measurable_const.add (measurable_const.mul (hqm b i j))))),
    measurable_of_activeMask_local hact t _
      (fun b ω ↦ krrQuadForm k (fun i ↦ qm b i ω) (fun i ↦ em b i ω) lam)
      (fun ω ↦ hqf_congr (hlen ω) _ _ (hq_eq ω) _ _ (ho_eq ω)) (fun b ↦ by
        simp only [krrQuadForm_def, dotProduct, Matrix.mulVec, kernelGramMatrix_apply]
        exact Finset.measurable_sum _ fun i _ ↦ (hemm b i).mul (Finset.measurable_sum _ fun j _ ↦
          (hqm b i j).mul (Finset.measurable_sum _ fun r _ ↦ (hinv b j r).mul (hemm b r))))⟩

/-- **Multi-region online confidence bound**:
Under `1 ≤ m`, `1 ≤ n`, `0 < b`, `0 < lam`, `0 ≤ R`, `0 ≤ eps`, `delta ∈ (0, 1)`, a stationary
bounded kernel `k` with `RKHS.IsScalarIdKernel H k`, subdomain spectral decay
`HasSubdomainSpectralDecay k N0 alpha s C3 C4`, `‖fStar‖ ≤ B`, `|f x - fStar x| ≤ eps`,
conditional `R`-sub-Gaussian noise `tr.noise t`, and `tr.obs t ω = f (tr.selPt t ω) + tr.noise t ω`,
with probability at least `1 - delta`, for every round `t < n`, every active region
`A ∈ tr.activePart t ω`, and every point `x ∈ A.toSet`, the regional KRR estimate satisfies
`|μ̂_t^A(x) - fStar(x)| ≤ regionBeta ... A (localCount tr.selReg A t ω) * σ_t^A(x)`. -/
theorem prob_all_regions_confidence {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {m n N0 : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (unitCube m) ℝ]
    {k : unitCube m → unitCube m → ℝ} {κ alpha s C3 C4 : ℝ}
    (hk_stat : IsStationaryBoundedKernel k κ) (hk_id : RKHS.IsScalarIdKernel H k)
    (hspec : HasSubdomainSpectralDecay k N0 alpha s C3 C4)
    {fStar : H} {B : ℝ} (hB : ‖fStar‖ ≤ B) {f : unitCube m → ℝ} {eps : ℝ}
    (hmisspec : ∀ x : unitCube m, |f x - fStar x| ≤ eps)
    {b lam R delta : ℝ} (hb : 0 < b) (hlam : 0 < lam) (hR : 0 ≤ R) (heps : 0 ≤ eps)
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1)
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta)
    (hsubG : ∀ t < n, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (tr.noise t)
      ⟨R ^ 2, sq_nonneg R⟩ P)
    (hobs : ∀ t < n, ∀ ω, tr.obs t ω = f (tr.selPt t ω) + tr.noise t ω) :
    1 - delta ≤ P.real {ω | ∀ t < n, ∀ A ∈ tr.activePart t ω, ∀ x ∈ A.toSet,
      |unnormKRR k (activeQueries tr.selPt (regionMask tr.selReg A) t ω)
          (activeObs tr.obs (regionMask tr.selReg A) t ω) lam x - fStar x| ≤
        regionBeta k n b lam R B eps delta A (localCount tr.selReg A t ω) *
          unnormPosteriorStd k (activeQueries tr.selPt (regionMask tr.selReg A) t ω) lam x} := by
  let _ := hm
  let _ := heps
  let pool := (dyadicSubcubesUpTo m (maxReachableLevel n b)).filter (fun A ↦ 1 ≤ A.level)
  have hcand_gt : 1 < candCount n m b := by
    let bT : Fin m → Bool := fun _ ↦ true
    let r1 : DyadicSubcube m := (DyadicSubcube.root m).child bT
    have hr0_mem : DyadicSubcube.root m ∈ dyadicSubcubesUpTo m (maxReachableLevel n b) :=
      mem_dyadicSubcubesUpTo.mpr (by rw [DyadicSubcube.root_level]; exact Nat.zero_le _)
    have hr1_mem : r1 ∈ dyadicSubcubesUpTo m (maxReachableLevel n b) :=
      mem_dyadicSubcubesUpTo.mpr (by
        simp only [r1, DyadicSubcube.child_level, DyadicSubcube.root_level, zero_add]
        rw [maxReachableLevel_def]; omega)
    have hne : DyadicSubcube.root m ≠ r1 := fun h ↦ by
      have := congrArg DyadicSubcube.level h; simp [r1] at this
    have hpair : ({DyadicSubcube.root m, r1} : Finset (DyadicSubcube m)).card ≤
        candCount n m b := by
      rw [candCount_def]
      exact Finset.card_le_card fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact hr0_mem
        · rw [Finset.mem_singleton.mp hz1]; exact hr1_mem
    rw [Finset.card_pair hne] at hpair
    omega
  have hcand_pos : (0 : ℝ) < candCount n m b := Nat.cast_pos.mpr (candCount_pos n m b)
  have hcand_one : (1 : ℝ) < candCount n m b := by exact_mod_cast hcand_gt
  let delta' : ℝ := delta / (candCount n m b : ℝ)
  have hdelta' : delta' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hdelta.1 hcand_pos,
      (div_lt_one hcand_pos).mpr (lt_trans hdelta.2 hcand_one)⟩
  have hpool_card : (pool.card : ℝ) ≤ candCount n m b := by
    rw [candCount_def]
    exact_mod_cast Finset.card_filter_le _ _
  let active' : DyadicSubcube m → ℕ → Ω → Bool := fun A t ω ↦
    decide (t < n) && regionMask tr.selReg A t ω
  let η' : ℕ → Ω → ℝ := fun t ω ↦ if t < n then tr.noise t ω else 0
  let xsA : DyadicSubcube m → ℕ → Ω → unitCube m := fun A t ω ↦
    if tr.selReg t ω = A then tr.selPt t ω else Classical.choose A.toSet_nonempty
  let Sq : DyadicSubcube m → Set Ω := fun A ↦
    {ω | ∃ t ≤ n, 2 * R ^ 2 * (Real.log (1 / delta') +
        sampleInfoGain k (activeQueries (xsA A) (active' A) t ω) lam) <
      krrQuadForm k (activeQueries (xsA A) (active' A) t ω)
        (activeObs η' (active' A) t ω) lam}
  have hSq_le : ∀ A ∈ pool, P.real (Sq A) ≤ delta' ∧ MeasurableSet (Sq A) := by
    intro A hAp
    have hA_lev : 1 ≤ A.level := (Finset.mem_filter.mp hAp).2
    have hA_sub : IsSubcube A.toSet (2 * A.scale) := A.isSubcube_toSet_of_pos hA_lev
    have hact'_meas : ∀ t, Measurable[ℱ t] (active' A t) := by
      intro t; by_cases ht : t < n
      · simpa [active', ht] using measurable_regionMask tr A t
      · simp [active', ht]
    have hxsA_mem : ∀ t ω, xsA A t ω ∈ A.toSet := by
      intro t ω; dsimp only [xsA]; split_ifs with h
      · exact h ▸ tr.selPt_mem t ω
      · exact Classical.choose_spec A.toSet_nonempty
    have hxsA_meas : ∀ t, Measurable[ℱ t] (xsA A t) := by
      intro t
      have hm_mask := measurable_regionMask tr A t
      have hite : xsA A t = fun ω ↦
          if regionMask tr.selReg A t ω = true then tr.selPt t ω
          else Classical.choose A.toSet_nonempty := by
        ext ω; simp only [xsA, regionMask_eq_true_iff]
      rw [hite]
      exact Measurable.ite (hm_mask (MeasurableSingletonClass.measurableSet_singleton true))
        (tr.measurable_selPt t) measurable_const
    have hkA_meas : ∀ s₁ s₂,
        Measurable[ℱ (max s₁ s₂)] (fun ω ↦ k (xsA A s₁ ω) (xsA A s₂ ω)) :=
      measurable_active_kernel_of_subcube hspec hA_sub (xsA A) hxsA_meas hxsA_mem
    have hη'_meas : ∀ s, Measurable[ℱ (s + 1)] (η' s) := by
      intro s; by_cases hs : s < n
      · simp [η', hs, tr.measurable_noise s]
      · simp [η', hs]
    have hsubG' : ∀ t < n, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η' t) ⟨R ^ 2, sq_nonneg R⟩ P := by
      intro t ht; simpa [η', ht] using hsubG t ht
    have hp := measureReal_exists_krrQuadForm_gt_le k
      (fun _ zs ↦ posSemidef_kernelGramMatrix_of_isScalarIdKernel hk_id zs)
      (xsA A) (active' A) η' hact'_meas hkA_meas hη'_meas hR hlam hdelta' n hsubG'
    have hmSq : MeasurableSet (Sq A) := by
      rw [show Sq A = ⋃ i : Fin (n + 1), {ω | 2 * R ^ 2 * (Real.log (1 / delta') +
          sampleInfoGain k (activeQueries (xsA A) (active' A) i.1 ω) lam) <
            krrQuadForm k (activeQueries (xsA A) (active' A) i.1 ω)
              (activeObs η' (active' A) i.1 ω) lam} by
        ext ω; simp only [Sq, Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_iff, Nat.lt_succ_iff,
          exists_prop]]
      exact MeasurableSet.iUnion fun i ↦ ℱ.le i.1 _ (measurableSet_lt (measurable_const.mul
        (measurable_const.add (measurable_sampleInfoGain_and_quadForm k hact'_meas hkA_meas
          hη'_meas lam i.1).1))
        (measurable_sampleInfoGain_and_quadForm k hact'_meas hkA_meas hη'_meas lam i.1).2)
    exact ⟨hp, hmSq⟩
  let BadAll : Set Ω := ⋃ A ∈ pool, Sq A
  have hBadAll_meas : MeasurableSet BadAll :=
    Finset.measurableSet_biUnion pool fun A hA ↦ (hSq_le A hA).2
  have hBadAll_le : P.real BadAll ≤ delta := by
    have h1 : P.real BadAll ≤ ∑ A ∈ pool, P.real (Sq A) :=
      measureReal_biUnion_finset_le pool Sq
    have h2 : ∑ A ∈ pool, P.real (Sq A) ≤ (pool.card : ℝ) * delta' := by
      calc ∑ A ∈ pool, P.real (Sq A)
          ≤ ∑ _A ∈ pool, delta' := Finset.sum_le_sum fun A hA ↦ (hSq_le A hA).1
        _ = (pool.card : ℝ) * delta' := by simp
    have h3 : (pool.card : ℝ) * delta' ≤ delta := by
      calc (pool.card : ℝ) * delta'
          ≤ (candCount n m b : ℝ) * (delta / (candCount n m b : ℝ)) :=
            mul_le_mul_of_nonneg_right hpool_card hdelta'.1.le
        _ = delta := mul_div_cancel₀ delta hcand_pos.ne'
    exact h1.trans (h2.trans h3)
  have hGood_ge : 1 - delta ≤ P.real BadAllᶜ := by
    have hc : P.real BadAllᶜ = 1 - P.real BadAll := by
      rw [measureReal_def, measure_compl hBadAll_meas (measure_ne_top P _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def]
    linarith
  refine hGood_ge.trans (measureReal_mono (fun ω hω t ht A hAt x _ ↦ ?_) (measure_ne_top P _))
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hcnt0 : localCount tr.selReg A 0 ω = 0 := localCount_zero tr.selReg A ω
    have hac0 : activeCount (regionMask tr.selReg A) 0 ω = 0 := activeCount_zero _ _
    have hzr : ∀ zs : Fin 0 → unitCube m,
        |unnormKRR k zs (fun _ ↦ 0) lam x - fStar x| ≤ B * unnormPosteriorStd k zs lam x :=
      fun zs ↦ (abs_fStar_le_norm_mul_posteriorStd_zero hk_id fStar zs lam x).trans
        (mul_le_mul_of_nonneg_right hB (unnormPosteriorStd_nonneg k zs lam x))
    have hk_eq := unnormKRR_congr_len hac0 (activeQueries tr.selPt (regionMask tr.selReg A) 0 ω)
      Fin.elim0 (fun i ↦ Fin.elim0 (Fin.cast hac0 i))
      (activeObs tr.obs (regionMask tr.selReg A) 0 ω) (fun _ ↦ 0)
      (fun i ↦ Fin.elim0 (Fin.cast hac0 i)) k lam x
    have hs_eq := unnormPosteriorStd_congr_len hac0
      (activeQueries tr.selPt (regionMask tr.selReg A) 0 ω) Fin.elim0
      (fun i ↦ Fin.elim0 (Fin.cast hac0 i)) k lam x
    have hB_le : B ≤ regionBeta k n b lam R B eps delta A (localCount tr.selReg A 0 ω) := by
      rw [hcnt0, regionBeta_def, maxInfoGain_zero, Nat.cast_zero, zero_div, Real.sqrt_zero,
        mul_zero, add_zero]
      have h1 : 0 ≤ (R / Real.sqrt lam) *
          Real.sqrt (2 * (Real.log ((candCount n m b : ℝ) / delta) + 0)) :=
        mul_nonneg (div_nonneg hR (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      linarith
    rw [hk_eq, hs_eq]
    exact (hzr Fin.elim0).trans (mul_le_mul_of_nonneg_right hB_le
      (unnormPosteriorStd_nonneg k Fin.elim0 lam x))
  · have hAne : A ≠ DyadicSubcube.root m := selReg_ne_root_of_pos tr ω ht_pos A hAt
    have hA_lev : 1 ≤ A.level := by
      by_contra h0
      have hl0 : A.level = 0 := by omega
      exact hAne (root_eq_of_level_zero hl0)
    have hA_vis : A ∈ visitedRegions tr ω :=
      (mem_visitedRegions_iff tr ω).mpr ⟨t, ht, hAt⟩
    have hA_pool : A ∈ pool :=
      Finset.mem_filter.mpr ⟨visitedRegions_mem_dyadicSubcubesUpTo hn hb tr ω hA_vis, hA_lev⟩
    have hnotSq : ω ∉ Sq A := fun hsq ↦ hω (Set.mem_biUnion hA_pool hsq)
    have hq_le' : krrQuadForm k (activeQueries (xsA A) (active' A) t ω)
        (activeObs η' (active' A) t ω) lam ≤
        2 * R ^ 2 * (Real.log (1 / delta') +
          sampleInfoGain k (activeQueries (xsA A) (active' A) t ω) lam) :=
      not_lt.mp fun hlt ↦ hnotSq ⟨t, ht.le, hlt⟩
    have hmask_eq : ∀ s < n, ∀ ω', active' A s ω' = regionMask tr.selReg A s ω' := by
      intro s hs ω'; simp [active', hs]
    have hcnt_eq := activeCount_congr_lt (active' A) (regionMask tr.selReg A) ht.le hmask_eq ω
    have hq_pt : ∀ i : Fin (activeCount (active' A) t ω),
        activeQueries (xsA A) (active' A) t ω i =
          activeQueries tr.selPt (regionMask tr.selReg A) t ω (Fin.cast hcnt_eq i) := by
      intro i
      have hi := activeIdx_lt_and_active (active' A) t ω i
      have hreg : tr.selReg (activeIdx (active' A) t ω i) ω = A := by
        simpa [active', hi.1.trans ht] using hi.2
      simp only [activeQueries_apply, xsA, ite_eq_left_iff.mpr fun h ↦ absurd hreg h]
      congr 1
      exact activeIdx_congr_lt (active' A) (regionMask tr.selReg A) ht.le hmask_eq ω i
    have ho_pt : ∀ i : Fin (activeCount (active' A) t ω),
        activeObs η' (active' A) t ω i =
          activeObs tr.noise (regionMask tr.selReg A) t ω (Fin.cast hcnt_eq i) := by
      intro i
      have hi := activeIdx_lt_and_active (active' A) t ω i
      simp only [activeObs_apply, η', ite_eq_left_iff.mpr fun h ↦ absurd (hi.1.trans ht) h]
      congr 1
      exact activeIdx_congr_lt (active' A) (regionMask tr.selReg A) ht.le hmask_eq ω i
    have hsig := sampleInfoGain_congr_len hcnt_eq
      (activeQueries (xsA A) (active' A) t ω)
      (activeQueries tr.selPt (regionMask tr.selReg A) t ω) hq_pt k lam
    have hqf := krrQuadForm_congr_len hcnt_eq
      (activeQueries (xsA A) (active' A) t ω)
      (activeQueries tr.selPt (regionMask tr.selReg A) t ω) hq_pt
      (activeObs η' (active' A) t ω)
      (activeObs tr.noise (regionMask tr.selReg A) t ω) ho_pt k lam
    rw [hsig, hqf] at hq_le'
    exact abs_unnormKRR_sub_fStar_le_regionBeta hk_stat hk_id hB hmisspec hlam hR
      tr.selReg tr.selPt tr.obs tr.noise tr.selPt_mem hobs ht hq_le'

end MultiRegionConfidence

/-! ### 2. Domain-Splitting Regret Bound -/

section RegretBound

private lemma log_exp_one_add_pos_ge_one (y : ℝ) (hy : 0 ≤ y) :
    1 ≤ Real.log (Real.exp 1 + y) :=
  (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by linarith))

private lemma log_candCount_div_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {alpha delta : ℝ}
    (halpha : 0 < alpha) (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log ((candCount n m alpha : ℝ) / delta) ≤
      (3 * (m : ℝ) + (m : ℝ) / alpha + 1) * Real.log (Real.exp 1 + (n : ℝ) / delta) := by
  have hcand_pos : (0 : ℝ) < candCount n m alpha := Nat.cast_pos.mpr (candCount_pos n m alpha)
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnd_pos : 0 < (n : ℝ) / delta := div_pos hnp hdelta.1
  have h_rpow : (candCount n m alpha : ℝ) ≤ (2 : ℝ) ^ (3 * m) * (n : ℝ) ^ ((m : ℝ) / alpha) :=
    candCount_le_rpow hn hm halpha
  have h_n_le : (n : ℝ) ≤ Real.exp 1 + (n : ℝ) / delta := by
    have h1 : (n : ℝ) ≤ (n : ℝ) / delta := le_div_iff₀ hdelta.1 |>.mpr (by nlinarith [hdelta.2])
    linarith [(Real.exp_pos 1).le]
  have h_inv_le : (1 : ℝ) / delta ≤ Real.exp 1 + (n : ℝ) / delta := by
    have h1 : (1 : ℝ) / delta ≤ (n : ℝ) / delta := div_le_div_of_nonneg_right hn1 hdelta.1.le
    linarith [(Real.exp_pos 1).le]
  have h_two_le : (2 : ℝ) ≤ Real.exp 1 + (n : ℝ) / delta := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0), hnd_pos.le]
  have hE_pos : 0 < Real.exp 1 + (n : ℝ) / delta := by positivity
  have hdiv_le : (candCount n m alpha : ℝ) / delta ≤
      (Real.exp 1 + (n : ℝ) / delta) ^ (3 * (m : ℝ) + (m : ℝ) / alpha + 1) := by
    have hm_div_nn : 0 ≤ (m : ℝ) / alpha := div_nonneg (Nat.cast_nonneg m) halpha.le
    have hinv_nn : 0 ≤ (1 : ℝ) / delta := div_nonneg zero_le_one hdelta.1.le
    calc (candCount n m alpha : ℝ) / delta = (candCount n m alpha : ℝ) * (1 / delta) := by ring
      _ ≤ ((2 : ℝ) ^ (3 * m) * (n : ℝ) ^ ((m : ℝ) / alpha)) * (1 / delta) :=
          mul_le_mul_of_nonneg_right h_rpow hinv_nn
      _ ≤ ((Real.exp 1 + (n : ℝ) / delta) ^ (3 * (m : ℝ)) *
            (Real.exp 1 + (n : ℝ) / delta) ^ ((m : ℝ) / alpha)) *
            ((Real.exp 1 + (n : ℝ) / delta) ^ (1 : ℝ)) := by
          refine mul_le_mul (mul_le_mul ?_ (Real.rpow_le_rpow hnp.le h_n_le hm_div_nn)
            (Real.rpow_nonneg hnp.le _) (by positivity))
            (h_inv_le.trans_eq (Real.rpow_one _).symm) hinv_nn (by positivity)
          rw [← Real.rpow_natCast (2 : ℝ) (3 * m)]
          simpa [Nat.cast_mul, Nat.cast_ofNat] using Real.rpow_le_rpow (by norm_num) h_two_le
            (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ))
      _ = (Real.exp 1 + (n : ℝ) / delta) ^ (3 * (m : ℝ) + (m : ℝ) / alpha + 1) := by
          rw [← Real.rpow_add hE_pos, ← Real.rpow_add hE_pos]
  exact (Real.log_le_log (div_pos hcand_pos hdelta.1) hdiv_le).trans_eq (Real.log_rpow hE_pos _)

private lemma maxInfoGain_visitedRegion_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {m n N0 : ℕ} {k : unitCube m → unitCube m → ℝ}
    {κ alpha s C3 C4 lam R B eps delta : ℝ}
    (hk_stat : IsStationaryBoundedKernel k κ)
    (hspec : HasSubdomainSpectralDecay k N0 alpha s C3 C4)
    (hlam : lam = 1) (hb : 0 ≤ alpha) (tr : PiMisspecGPUCBTrace ℱ k n alpha lam R B eps delta)
    (ω : Ω) (A : DyadicSubcube m) :
    maxInfoGain k A.toSet lam (localTotalCount tr.selReg A n ω) ≤
      (subdomainInfoGainConst N0 s C3 C4 κ 1 * (2 ^ (alpha / s) * 2 ^ (1 / s) + 1) +
        (1 / 2 : ℝ) * Real.log (1 + κ)) * Real.log (Real.exp 1 + (n : ℝ)) := by
  subst hlam
  obtain ⟨halpha, hs, hC3, hC4, _⟩ := hasSubdomainSpectralDecay_iff.mp hspec
  have hκp := hk_stat.pos_kappa
  have hCig := subdomainInfoGainConst_pos (N0 := N0) hs hC3 hC4 hκp.le zero_lt_one
  have hpsd : ∀ N (zs : Fin N → A.toSet),
      Matrix.PosSemidef (kernelGramMatrix (fun x y : A.toSet ↦ k x y) zs) :=
    fun N zs ↦ hk_stat.posSemidef N fun i ↦ (zs i).1
  set N_A := localTotalCount tr.selReg A n ω
  have hN_le_n : (N_A : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by
      change localTotalCount tr.selReg A n ω ≤ n
      rw [localTotalCount_def]; exact localCount_le tr.selReg A n ω)
  have hLn1 : 1 ≤ Real.log (Real.exp 1 + (n : ℝ)) :=
    log_exp_one_add_pos_ge_one _ (Nat.cast_nonneg n)
  have hLn_pos : 0 < Real.log (Real.exp 1 + (n : ℝ)) := lt_of_lt_of_le zero_lt_one hLn1
  have hlog_nn : 0 ≤ Real.log (1 + κ) := Real.log_nonneg (by linarith)
  by_cases hA0 : A.level = 0
  · have hrt : A = DyadicSubcube.root m := root_eq_of_level_zero hA0
    have hN1 : N_A ≤ 1 := by
      change localTotalCount tr.selReg A n ω ≤ 1
      rw [hrt, localTotalCount_def, localCount_eq_card_filter]
      refine (Finset.card_le_card (s := _) (t := ({0} : Finset ℕ)) fun t ht ↦ ?_).trans_eq
        (Finset.card_singleton 0)
      rw [Finset.mem_filter, Finset.mem_range] at ht; rw [Finset.mem_singleton]
      by_contra ht0
      exact selReg_ne_root_of_pos tr ω (Nat.pos_of_ne_zero ht0) (tr.selReg t ω)
        (tr.selReg_mem t ω) ht.2
    have hig : maxInfoGain k A.toSet 1 N_A ≤ (1 / 2 : ℝ) * Real.log (1 + κ) := by
      have h1 := maxInfoGain_le_mul_log k A.toSet N_A (hpsd N_A) zero_lt_one hκp.le
        fun x _ ↦ hk_stat.diag_le x
      have hN1r : (N_A : ℝ) / 2 ≤ 1 / 2 := by
        have : (N_A : ℝ) ≤ 1 := by exact_mod_cast hN1
        linarith
      calc maxInfoGain k A.toSet 1 N_A ≤ ((N_A : ℝ) / 2) * Real.log (1 + κ / 1) := h1
        _ = ((N_A : ℝ) / 2) * Real.log (1 + κ) := by simp
        _ ≤ (1 / 2 : ℝ) * Real.log (1 + κ) := mul_le_mul_of_nonneg_right hN1r hlog_nn
    have hnn1 : 0 ≤ subdomainInfoGainConst N0 s C3 C4 κ 1 * (2 ^ (alpha / s) * 2 ^ (1 / s) + 1) :=
      by positivity
    exact (hig.trans (le_mul_of_one_le_right (by positivity) hLn1)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hnn1) hLn_pos.le)
  · have hSub : IsSubcube A.toSet (2 * A.scale) :=
      A.isSubcube_toSet_of_pos (Nat.one_le_iff_ne_zero.mpr hA0)
    have hVac := maxInfoGain_subcube_le hk_stat hspec hSub zero_lt_one N_A
    have hLN_le : Real.log (Real.exp 1 + (N_A : ℝ)) ≤ Real.log (Real.exp 1 + (n : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hLN1 : 1 ≤ Real.log (Real.exp 1 + (N_A : ℝ)) :=
      log_exp_one_add_pos_ge_one _ (Nat.cast_nonneg N_A)
    have hPow_le : Real.log (Real.exp 1 + (N_A : ℝ)) ^ ((s - 1) / s) ≤
        Real.log (Real.exp 1 + (n : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le hLN1
        (div_le_one_of_le₀ (by linarith) (by positivity))).trans
        ((Real.rpow_one _).symm ▸ hLN_le)
    have hN_rpow : (N_A : ℝ) ^ (1 / s) * (2 * A.scale) ^ (alpha / s) ≤
        (2 : ℝ) ^ (alpha / s) * (2 : ℝ) ^ (1 / s) := by
      have hs_pos := A.scale_pos
      have hNr : (N_A : ℝ) ^ (1 / s) ≤ (2 * A.scale ^ (-alpha)) ^ (1 / s) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N_A) (localTotalCount_le_two_mul_scale hb tr ω A)
          (by positivity)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hs_pos.le (-alpha)),
        ← Real.rpow_mul hs_pos.le] at hNr
      rw [Real.mul_rpow (by norm_num) hs_pos.le]
      have hcancel : A.scale ^ (-alpha * (1 / s)) * A.scale ^ (alpha / s) = 1 := by
        rw [← Real.rpow_add hs_pos, show -alpha * (1 / s) + alpha / s = 0 by ring, Real.rpow_zero]
      calc (N_A : ℝ) ^ (1 / s) * ((2 : ℝ) ^ (alpha / s) * A.scale ^ (alpha / s))
          ≤ ((2 : ℝ) ^ (1 / s) * A.scale ^ (-alpha * (1 / s))) *
              ((2 : ℝ) ^ (alpha / s) * A.scale ^ (alpha / s)) :=
            mul_le_mul_of_nonneg_right hNr (by positivity)
        _ = (2 : ℝ) ^ (alpha / s) * (2 : ℝ) ^ (1 / s) := by
            linear_combination (2 : ℝ) ^ (alpha / s) * (2 : ℝ) ^ (1 / s) * hcancel
    have hMain : (Real.log (Real.exp 1 + (N_A : ℝ))) ^ ((s - 1) / s) * (N_A : ℝ) ^ (1 / s) *
          (2 * A.scale) ^ (alpha / s) + Real.log (Real.exp 1 + (N_A : ℝ)) ≤
        (2 ^ (alpha / s) * 2 ^ (1 / s) + 1) * Real.log (Real.exp 1 + (n : ℝ)) := by
      have hr_nn : 0 ≤ Real.log (Real.exp 1 + (N_A : ℝ)) ^ ((s - 1) / s) := by positivity
      calc Real.log (Real.exp 1 + (N_A : ℝ)) ^ ((s - 1) / s) * (N_A : ℝ) ^ (1 / s) *
            (2 * A.scale) ^ (alpha / s) + Real.log (Real.exp 1 + (N_A : ℝ))
          = Real.log (Real.exp 1 + (N_A : ℝ)) ^ ((s - 1) / s) *
              ((N_A : ℝ) ^ (1 / s) * (2 * A.scale) ^ (alpha / s)) +
              Real.log (Real.exp 1 + (N_A : ℝ)) := by ring
        _ ≤ Real.log (Real.exp 1 + (N_A : ℝ)) ^ ((s - 1) / s) *
              ((2 : ℝ) ^ (alpha / s) * (2 : ℝ) ^ (1 / s)) + Real.log (Real.exp 1 + (n : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hN_rpow hr_nn) hLN_le
        _ ≤ Real.log (Real.exp 1 + (n : ℝ)) * ((2 : ℝ) ^ (alpha / s) * (2 : ℝ) ^ (1 / s)) +
              Real.log (Real.exp 1 + (n : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_right hPow_le (by positivity)) le_rfl
        _ = (2 ^ (alpha / s) * 2 ^ (1 / s) + 1) * Real.log (Real.exp 1 + (n : ℝ)) := by ring
    exact ((hVac.trans (mul_le_mul_of_nonneg_left hMain hCig.le)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hLn_pos.le)

private lemma regret_algebraic_sqrt_bound {m n : ℕ} (hn : 1 ≤ n) {alpha delta κ R B eps : ℝ}
    {K_ig K_log C_reg C_miss visCard sumCnt sumTerm : ℝ}
    (halpha : 0 < alpha) (hκ : 0 < κ) (heps : 0 ≤ eps)
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) (hKig : 0 ≤ K_ig) (hKlog : 0 ≤ K_log)
    (hCreg_nn : 0 ≤ C_reg) (hCmiss_nn : 0 ≤ C_miss)
    (hCreg_sq : 24 * (1 + κ) * (9 : ℝ) ^ m * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) ≤
      C_reg ^ 2)
    (hCmiss_sq : 24 * (1 + κ) * K_ig * (3 + 1 / (alpha * Real.log 2)) ≤ C_miss ^ 2)
    (hcard : visCard ≤ (9 : ℝ) ^ m * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + alpha)))
    (hcnt : sumCnt ≤ (3 + 1 / (alpha * Real.log 2)) * (n : ℝ) * Real.log (Real.exp 1 + (n : ℝ)))
    (hsum : sumTerm ≤ 4 * (visCard * (6 * (1 + κ) * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) *
        Real.log (Real.exp 1 + (n : ℝ) / delta) * Real.log (Real.exp 1 + (n : ℝ))) +
      6 * (1 + κ) * K_ig * eps ^ 2 * Real.log (Real.exp 1 + (n : ℝ)) * sumCnt)) :
    Real.sqrt ((n : ℝ) * sumTerm) ≤
      C_reg * Real.log (Real.exp 1 + (n : ℝ) / delta) *
        (n : ℝ) ^ ((2 * (m : ℝ) + alpha) / (2 * (m : ℝ) + 2 * alpha)) +
      C_miss * (Real.log (Real.exp 1 + (n : ℝ))) ^ (3 / 2 : ℝ) * (n : ℝ) * eps := by
  set Ln := Real.log (Real.exp 1 + (n : ℝ))
  set Lnd := Real.log (Real.exp 1 + (n : ℝ) / delta)
  have hLn_ge1 : 1 ≤ Ln := log_exp_one_add_pos_ge_one _ (Nat.cast_nonneg n)
  have hLn_nn : 0 ≤ Ln := zero_le_one.trans hLn_ge1
  have hLn_le_Lnd : Ln ≤ Lnd := Real.log_le_log (by positivity) (by
    have hnd : (n : ℝ) ≤ (n : ℝ) / delta := le_div_iff₀ hdelta.1 |>.mpr (by nlinarith [hdelta.2])
    linarith)
  have hLnd_nn : 0 ≤ Lnd := hLn_nn.trans hLn_le_Lnd
  have hpart1 : 4 * (visCard * (6 * (1 + κ) * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) *
        Lnd * Ln)) ≤
      C_reg ^ 2 * Lnd ^ 2 * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + alpha)) := by
    have hlog_sq : Lnd * Ln ≤ Lnd ^ 2 :=
      (sq Lnd).symm ▸ mul_le_mul_of_nonneg_left hLn_le_Lnd hLnd_nn
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hcard
      (by positivity : 0 ≤ 24 * (1 + κ) * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2)))
      hlog_sq (by positivity) (by positivity)
    have hprod1 : 4 * (visCard * (6 * (1 + κ) * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) *
          Lnd * Ln)) ≤
        24 * (1 + κ) * (9 : ℝ) ^ m * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) *
          Lnd ^ 2 * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + alpha)) :=
      ((by ring : 4 * (visCard * (6 * (1 + κ) * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) *
          Lnd * Ln)) =
        24 * (1 + κ) * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) * visCard *
          (Lnd * Ln)).symm ▸ hm1).trans_eq (by ring)
    exact hprod1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCreg_sq (sq_nonneg Lnd)) (by positivity))
  have hpart2 : 4 * (6 * (1 + κ) * K_ig * eps ^ 2 * Ln * sumCnt) ≤
      C_miss ^ 2 * Ln ^ (3 : ℝ) * (n : ℝ) * eps ^ 2 := by
    have hlog_pow3 : Ln * Ln ≤ Ln ^ (3 : ℝ) := by
      have h3 : Ln ^ (3 : ℝ) = Ln ^ (2 : ℝ) * Ln := by
        rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
      rw [h3, Real.rpow_two, sq]
      exact le_mul_of_one_le_right (mul_nonneg hLn_nn hLn_nn) hLn_ge1
    have h1 := mul_le_mul_of_nonneg_left hcnt
      (by positivity : 0 ≤ 4 * (6 * (1 + κ) * K_ig * eps ^ 2 * Ln))
    have h2 := mul_le_mul_of_nonneg_left hlog_pow3
      (by positivity : 0 ≤ 24 * (1 + κ) * K_ig * (3 + 1 / (alpha * Real.log 2)) * (n : ℝ) *
        eps ^ 2)
    have hprod2 : 4 * (6 * (1 + κ) * K_ig * eps ^ 2 * Ln * sumCnt) ≤
        24 * (1 + κ) * K_ig * (3 + 1 / (alpha * Real.log 2)) * Ln ^ (3 : ℝ) * (n : ℝ) *
          eps ^ 2 :=
      ((by ring : 4 * (6 * (1 + κ) * K_ig * eps ^ 2 * Ln * sumCnt) =
        (4 * (6 * (1 + κ) * K_ig * eps ^ 2 * Ln)) * sumCnt).symm ▸ h1).trans
        (((by ring : (4 * (6 * (1 + κ) * K_ig * eps ^ 2 * Ln)) *
          ((3 + 1 / (alpha * Real.log 2)) * (n : ℝ) * Ln) =
          24 * (1 + κ) * K_ig * (3 + 1 / (alpha * Real.log 2)) * (n : ℝ) * eps ^ 2 *
            (Ln * Ln)).symm ▸ h2).trans_eq (by ring))
    exact hprod2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCmiss_sq (by positivity)) (Nat.cast_nonneg n)) (sq_nonneg eps))
  have hsum_all : sumTerm ≤ C_reg ^ 2 * Lnd ^ 2 * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + alpha)) +
      C_miss ^ 2 * Ln ^ (3 : ℝ) * (n : ℝ) * eps ^ 2 :=
    hsum.trans ((by ring : 4 * (visCard * (6 * (1 + κ) * K_ig *
        (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) * Lnd * Ln) +
      6 * (1 + κ) * K_ig * eps ^ 2 * Ln * sumCnt) =
      4 * (visCard * (6 * (1 + κ) * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) * Lnd * Ln)) +
      4 * (6 * (1 + κ) * K_ig * eps ^ 2 * Ln * sumCnt)).symm ▸ add_le_add hpart1 hpart2)
  have hmul := mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg n)
  set Aterm := (n : ℝ) * (C_reg ^ 2 * Lnd ^ 2 * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + alpha)))
  set Bterm := (n : ℝ) * (C_miss ^ 2 * Ln ^ (3 : ℝ) * (n : ℝ) * eps ^ 2)
  have hsqrt_add : Real.sqrt (Aterm + Bterm) ≤ Real.sqrt Aterm + Real.sqrt Bterm := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by positivity : 0 ≤ Aterm),
      Real.sq_sqrt (by positivity : 0 ≤ Bterm)]
    linarith [show 0 ≤ 2 * Real.sqrt Aterm * Real.sqrt Bterm by positivity]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1_eq : Real.sqrt Aterm = C_reg * Lnd *
      (n : ℝ) ^ ((2 * (m : ℝ) + alpha) / (2 * (m : ℝ) + 2 * alpha)) := by
    have hnpow : (n : ℝ) * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + alpha)) =
        ((n : ℝ) ^ ((2 * (m : ℝ) + alpha) / (2 * (m : ℝ) + 2 * alpha))) ^ 2 := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, sq, ← Real.rpow_add hn_pos]; congr 1
      have hma : (m : ℝ) + alpha ≠ 0 := by positivity
      field_simp [hma]; ring
    rw [show Aterm = (C_reg * Lnd *
        (n : ℝ) ^ ((2 * (m : ℝ) + alpha) / (2 * (m : ℝ) + 2 * alpha))) ^ 2 by
      dsimp only [Aterm]; rw [mul_pow, mul_pow, ← hnpow]; ring]
    exact Real.sqrt_sq (by positivity)
  have h2_eq : Real.sqrt Bterm = C_miss * Ln ^ (3 / 2 : ℝ) * (n : ℝ) * eps := by
    have hlpow : Ln ^ (3 : ℝ) = (Ln ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [sq, ← Real.rpow_add (by linarith)]; norm_num
    rw [show Bterm = (C_miss * Ln ^ (3 / 2 : ℝ) * (n : ℝ) * eps) ^ 2 by
      dsimp only [Bterm]; rw [mul_pow, mul_pow, mul_pow, ← hlpow]; ring]
    exact Real.sqrt_sq (by positivity)
  exact (Real.sqrt_le_sqrt (hmul.trans_eq (mul_add _ _ _))).trans
    (hsqrt_add.trans_eq (by rw [h1_eq, h2_eq]))

/-- **Domain-splitting regret bound (`\label{thm:regretbound}`, Theorem 4.1)**:
Under `1 ≤ m`, `1 ≤ n`, stationary bounded kernel `k` with `RKHS.IsScalarIdKernel H k` and
subdomain spectral decay `HasSubdomainSpectralDecay k N0 alpha s C3 C4`, target `‖fStar‖ ≤ B`,
misspecification `∀ x, |f x - fStar x| ≤ eps`, and conditional `R`-sub-Gaussian noise, running
Algorithm 1 with `lam = 1` and `b = alpha` yields with probability at least `1 - delta`:
`onlineRegret f xStar n (fun t : Fin n ↦ tr.selPt t.1 ω) ≤`
`C_reg * Real.log (Real.exp 1 + n / delta) * (n : ℝ) ^ ((2 * m + alpha) / (2 * m + 2 * alpha))`
`+ C_miss * (Real.log (Real.exp 1 + n)) ^ (3 / 2 : ℝ) * (n : ℝ) * eps + 2 * (n : ℝ) * eps`
for explicit positive constants `C_reg` and `C_miss` depending only on
`(m, N0, alpha, s, C3, C4, κ, R, B)`. -/
theorem regretbound_piMisspecGPUCB {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {m n N0 : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (unitCube m) ℝ]
    {k : unitCube m → unitCube m → ℝ} {κ alpha s C3 C4 : ℝ}
    (hk_stat : IsStationaryBoundedKernel k κ) (hk_id : RKHS.IsScalarIdKernel H k)
    (hspec : HasSubdomainSpectralDecay k N0 alpha s C3 C4)
    {fStar : H} {B : ℝ} (hB : ‖fStar‖ ≤ B) {f : unitCube m → ℝ} {eps : ℝ}
    (hmisspec : ∀ x : unitCube m, |f x - fStar x| ≤ eps)
    {lam b R delta : ℝ} (hlam : lam = 1) (hb : b = alpha) (hR : 0 ≤ R) (heps : 0 ≤ eps)
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1)
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta)
    (hsubG : ∀ t < n, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (tr.noise t)
      ⟨R ^ 2, sq_nonneg R⟩ P)
    (hobs : ∀ t < n, ∀ ω, tr.obs t ω = f (tr.selPt t ω) + tr.noise t ω)
    (xStar : unitCube m) :
    let K_ig : ℝ := subdomainInfoGainConst N0 s C3 C4 κ 1 * (2 ^ (alpha / s) * 2 ^ (1 / s) + 1) +
      (1 / 2 : ℝ) * Real.log (1 + κ)
    let K_log : ℝ := 3 * (m : ℝ) + (m : ℝ) / alpha + 1
    let C_reg : ℝ := Real.sqrt (24 * (1 + κ) * (9 : ℝ) ^ m * K_ig *
      (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) + 1)
    let C_miss : ℝ := Real.sqrt (24 * (1 + κ) * K_ig * (3 + 1 / (alpha * Real.log 2)) + 1)
    0 < C_reg ∧ 0 < C_miss ∧
      1 - delta ≤ P.real {ω | onlineRegret f xStar n (fun t : Fin n ↦ tr.selPt t.1 ω) ≤
        C_reg * Real.log (Real.exp 1 + (n : ℝ) / delta) *
          (n : ℝ) ^ ((2 * (m : ℝ) + alpha) / (2 * (m : ℝ) + 2 * alpha)) +
          C_miss * (Real.log (Real.exp 1 + (n : ℝ))) ^ (3 / 2 : ℝ) * (n : ℝ) * eps +
          2 * (n : ℝ) * eps} := by
  subst hlam
  obtain rfl : alpha = b := hb.symm
  obtain ⟨halpha, hs, hC3, hC4, _⟩ := hasSubdomainSpectralDecay_iff.mp hspec
  have hκp := hk_stat.pos_kappa
  have hCig := subdomainInfoGainConst_pos (N0 := N0) hs hC3 hC4 hκp.le zero_lt_one
  have hlogκ_nn : 0 ≤ Real.log (1 + κ) := Real.log_nonneg (by linarith)
  intro K_ig K_log C_reg C_miss
  have hKig_pos : 0 < K_ig := by dsimp only [K_ig]; positivity
  have hKlog_pos : 0 < K_log := by dsimp only [K_log]; positivity
  have hB_nn : 0 ≤ B := (norm_nonneg fStar).trans hB
  have hCreg_pos : 0 < C_reg := by
    dsimp only [C_reg]; exact Real.sqrt_pos.mpr (by positivity)
  have hCmiss_pos : 0 < C_miss := by
    dsimp only [C_miss]; exact Real.sqrt_pos.mpr (by positivity)
  refine ⟨hCreg_pos, hCmiss_pos, ?_⟩
  have hconf := prob_all_regions_confidence hm hn hk_stat hk_id hspec hB hmisspec
    halpha zero_lt_one hR heps hdelta tr hsubG hobs
  refine hconf.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  have hω' : ∀ t < n, ∀ A ∈ tr.activePart t ω, ∀ x ∈ A.toSet,
      |unnormKRR k (activeQueries tr.selPt (regionMask tr.selReg A) t ω)
          (activeObs tr.obs (regionMask tr.selReg A) t ω) 1 x - fStar x| ≤
        regionBeta k n alpha 1 R B eps delta A (localCount tr.selReg A t ω) *
          unnormPosteriorStd k (activeQueries tr.selPt (regionMask tr.selReg A) t ω) 1 x :=
    hω
  let β_t : ℕ → ℝ := fun t ↦
    regionBeta k n alpha 1 R B eps delta (tr.selReg t ω) (localCount tr.selReg (tr.selReg t ω) t ω)
  let σ_t : ℕ → ℝ := fun t ↦
    unnormPosteriorStd k (activeQueries tr.selPt (regionMask tr.selReg (tr.selReg t ω)) t ω)
      1 (tr.selPt t ω)
  have hinst : ∀ t ∈ Finset.range n,
      f xStar - f (tr.selPt t ω) ≤ 2 * β_t t * σ_t t + 2 * eps := by
    intro t ht
    rw [Finset.mem_range] at ht
    obtain ⟨AStar, hAStar_mem, hxStar_mem⟩ := tr.part_cover t ω xStar
    let μStar := unnormKRR k (activeQueries tr.selPt (regionMask tr.selReg AStar) t ω)
      (activeObs tr.obs (regionMask tr.selReg AStar) t ω) 1 xStar
    let βStar := regionBeta k n alpha 1 R B eps delta AStar (localCount tr.selReg AStar t ω)
    let σStar := unnormPosteriorStd k (activeQueries tr.selPt (regionMask tr.selReg AStar) t ω)
      1 xStar
    let μt := unnormKRR k (activeQueries tr.selPt (regionMask tr.selReg (tr.selReg t ω)) t ω)
      (activeObs tr.obs (regionMask tr.selReg (tr.selReg t ω)) t ω) 1 (tr.selPt t ω)
    have h1 := hω' t ht AStar hAStar_mem xStar hxStar_mem
    have h2 := hω' t ht (tr.selReg t ω) (tr.selReg_mem t ω) (tr.selPt t ω) (tr.selPt_mem t ω)
    have hucb := tr.ucb_opt t ht ω AStar hAStar_mem xStar hxStar_mem
    have hf1 : f xStar - fStar xStar ≤ eps := (le_abs_self _).trans (hmisspec xStar)
    have hf2 : fStar (tr.selPt t ω) - f (tr.selPt t ω) ≤ eps := by
      have := (neg_le_abs _).trans (hmisspec (tr.selPt t ω))
      linarith
    have hfS1 : fStar xStar ≤ μStar + βStar * σStar := by linarith [(abs_le.mp h1).1]
    have hfS2 : μt - β_t t * σ_t t ≤ fStar (tr.selPt t ω) := by linarith [(abs_le.mp h2).2]
    change μStar + βStar * σStar ≤ μt + β_t t * σ_t t at hucb
    linarith
  have hreg_sum : onlineRegret f xStar n (fun t : Fin n ↦ tr.selPt t.1 ω) ≤
      ∑ t ∈ Finset.range n, (2 * β_t t * σ_t t) + 2 * (n : ℝ) * eps := by
    rw [onlineRegret_apply, Fin.sum_univ_eq_sum_range (fun t ↦ f xStar - f (tr.selPt t ω))]
    calc ∑ t ∈ Finset.range n, (f xStar - f (tr.selPt t ω))
        ≤ ∑ t ∈ Finset.range n, (2 * β_t t * σ_t t + 2 * eps) := Finset.sum_le_sum hinst
      _ = ∑ t ∈ Finset.range n, (2 * β_t t * σ_t t) + 2 * (n : ℝ) * eps := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hcs : ∑ t ∈ Finset.range n, (2 * β_t t * σ_t t) ≤
      Real.sqrt ((n : ℝ) * ∑ t ∈ Finset.range n, (2 * β_t t * σ_t t) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ ↦ (1 : ℝ))
      (fun t ↦ 2 * β_t t * σ_t t)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  let overBeta : DyadicSubcube m → ℝ := fun A ↦
    regionBeta k n alpha 1 R B eps delta A (localTotalCount tr.selReg A n ω)
  have hbeta_le : ∀ t ∈ Finset.range n, β_t t ≤ overBeta (tr.selReg t ω) := by
    intro t ht; rw [Finset.mem_range] at ht; dsimp only [β_t, overBeta]
    rw [regionBeta_def, regionBeta_def, localTotalCount_def]
    have hcnt_le : localCount tr.selReg (tr.selReg t ω) t ω ≤
        localCount tr.selReg (tr.selReg t ω) n ω :=
      localCount_mono tr.selReg (tr.selReg t ω) ht.le ω
    have hpsdA : ∀ kN (zs : Fin kN → (tr.selReg t ω).toSet),
        Matrix.PosSemidef (kernelGramMatrix (fun x y : (tr.selReg t ω).toSet ↦ k x y) zs) :=
      fun kN zs ↦ hk_stat.posSemidef kN fun i ↦ (zs i).1
    have hig_mono := maxInfoGain_mono_nat k (tr.selReg t ω).toSet_nonempty hcnt_le hpsdA
      zero_lt_one fun x _ ↦ hk_stat.diag_le x
    have hsqrt1 : Real.sqrt (2 * (Real.log ((candCount n m alpha : ℝ) / delta) +
          maxInfoGain k (tr.selReg t ω).toSet 1 (localCount tr.selReg (tr.selReg t ω) t ω))) ≤
        Real.sqrt (2 * (Real.log ((candCount n m alpha : ℝ) / delta) +
          maxInfoGain k (tr.selReg t ω).toSet 1 (localCount tr.selReg (tr.selReg t ω) n ω))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl hig_mono) (by norm_num))
    have hsqrt2 : Real.sqrt ((localCount tr.selReg (tr.selReg t ω) t ω : ℝ) / 1) ≤
        Real.sqrt ((localCount tr.selReg (tr.selReg t ω) n ω : ℝ) / 1) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hcnt_le) zero_le_one)
    gcongr
  have hβ_nn : ∀ t, 0 ≤ β_t t := fun t ↦ by
    dsimp only [β_t]; rw [regionBeta_def]
    exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg hR (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) hB_nn) (mul_nonneg heps (Real.sqrt_nonneg _))
  have hσ_sq : ∀ t, σ_t t ^ 2 =
      unnormPosteriorVar k (activeQueries tr.selPt (regionMask tr.selReg (tr.selReg t ω)) t ω)
        1 (tr.selPt t ω) := fun t ↦ by
    dsimp only [σ_t]; rw [unnormPosteriorStd_def, Real.sq_sqrt]
    exact unnormPosteriorVar_nonneg k _ _ (hk_stat.posSemidef _ _) zero_lt_one
  have hsum_sq_group : ∑ t ∈ Finset.range n, (2 * β_t t * σ_t t) ^ 2 ≤
      4 * ∑ A ∈ visitedRegions tr ω,
        overBeta A ^ 2 *
          (2 * (1 + κ) * maxInfoGain k A.toSet 1 (localTotalCount tr.selReg A n ω)) := by
    have h1 : ∑ t ∈ Finset.range n, (2 * β_t t * σ_t t) ^ 2 ≤
        ∑ t ∈ Finset.range n, 4 * overBeta (tr.selReg t ω) ^ 2 * σ_t t ^ 2 := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hbt := hbeta_le t ht
      have hsq : β_t t ^ 2 ≤ overBeta (tr.selReg t ω) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (hβ_nn t), abs_of_nonneg ((hβ_nn t).trans hbt)]; exact hbt)
      calc (2 * β_t t * σ_t t) ^ 2 = 4 * β_t t ^ 2 * σ_t t ^ 2 := by ring
        _ ≤ 4 * overBeta (tr.selReg t ω) ^ 2 * σ_t t ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg _)
    have hmap : ∀ t ∈ Finset.range n, tr.selReg t ω ∈ visitedRegions tr ω := fun t ht ↦
      (mem_visitedRegions_iff tr ω).mpr ⟨t, Finset.mem_range.mp ht, tr.selReg_mem t ω⟩
    have h2 : ∑ t ∈ Finset.range n, 4 * overBeta (tr.selReg t ω) ^ 2 * σ_t t ^ 2 =
        4 * ∑ A ∈ visitedRegions tr ω, overBeta A ^ 2 *
          ∑ t ∈ Finset.range n, if regionMask tr.selReg A t ω then
            unnormPosteriorVar k (activeQueries tr.selPt (regionMask tr.selReg A) t ω)
              1 (tr.selPt t ω)
          else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap
          (fun t ↦ 4 * overBeta (tr.selReg t ω) ^ 2 * σ_t t ^ 2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hflt : ∑ t ∈ Finset.range n with tr.selReg t ω = A,
            4 * overBeta (tr.selReg t ω) ^ 2 * σ_t t ^ 2 =
          ∑ t ∈ Finset.range n with tr.selReg t ω = A, 4 * overBeta A ^ 2 *
            unnormPosteriorVar k (activeQueries tr.selPt (regionMask tr.selReg A) t ω)
              1 (tr.selPt t ω) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hσ_sq, (Finset.mem_filter.mp ht).2]
      rw [hflt, ← Finset.mul_sum, Finset.sum_filter]
      have hmask : ∑ t ∈ Finset.range n, (if tr.selReg t ω = A then
            unnormPosteriorVar k (activeQueries tr.selPt (regionMask tr.selReg A) t ω)
              1 (tr.selPt t ω) else 0) =
          ∑ t ∈ Finset.range n, (if regionMask tr.selReg A t ω then
            unnormPosteriorVar k (activeQueries tr.selPt (regionMask tr.selReg A) t ω)
              1 (tr.selPt t ω) else 0) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases h : tr.selReg t ω = A <;> simp [h]
      rw [hmask]; ring
    have h3 : ∀ A ∈ visitedRegions tr ω,
        ∑ t ∈ Finset.range n, (if regionMask tr.selReg A t ω then
            unnormPosteriorVar k (activeQueries tr.selPt (regionMask tr.selReg A) t ω)
              1 (tr.selPt t ω) else 0) ≤
        2 * (1 + κ) * maxInfoGain k A.toSet 1 (localTotalCount tr.selReg A n ω) := by
      intro A _
      have hs1 := sum_active_unnormPosteriorVar_le_sampleInfoGain k tr.selPt
        (regionMask tr.selReg A) hk_stat.posSemidef zero_lt_one hκp.le n ω
        (fun t _ _ ↦ hk_stat.diag_le _)
      have hs2 := sampleInfoGain_le_maxInfoGain_of_mem k A.toSet
        (activeQueries_mem (t := n) (ω := ω) fun s _ hact ↦ activeQueries_mem_region tr A s ω hact)
        (fun zs ↦ hk_stat.posSemidef _ fun i ↦ (zs i).1) zero_lt_one
        (fun x _ ↦ hk_stat.diag_le x)
      exact hs1.trans (mul_le_mul_of_nonneg_left (hs2.trans_eq (congrArg (maxInfoGain k A.toSet 1)
        (by rw [localTotalCount_def, localCount_def]))) (by positivity))
    refine h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A hA ↦
      mul_le_mul_of_nonneg_left (h3 A hA) (sq_nonneg _)) (by norm_num)))
  have hnd_pos : 0 < (n : ℝ) / delta := div_pos (Nat.cast_pos.mpr hn) hdelta.1
  have hLn_ge1 : 1 ≤ Real.log (Real.exp 1 + (n : ℝ)) :=
    log_exp_one_add_pos_ge_one _ (Nat.cast_nonneg n)
  have hLnd_ge1 : 1 ≤ Real.log (Real.exp 1 + (n : ℝ) / delta) :=
    log_exp_one_add_pos_ge_one _ hnd_pos.le
  have hLn_le_Lnd : Real.log (Real.exp 1 + (n : ℝ)) ≤ Real.log (Real.exp 1 + (n : ℝ) / delta) :=
    Real.log_le_log (by positivity) (by
      have hnd : (n : ℝ) ≤ (n : ℝ) / delta := le_div_iff₀ hdelta.1 |>.mpr (by nlinarith [hdelta.2])
      linarith)
  have hoverBeta_sq : ∀ A : DyadicSubcube m, overBeta A ^ 2 ≤
      3 * (2 * R ^ 2 * (K_log + K_ig) * Real.log (Real.exp 1 + (n : ℝ) / delta) + B ^ 2 +
        eps ^ 2 * (localTotalCount tr.selReg A n ω : ℝ)) := by
    intro A; dsimp only [overBeta]; rw [regionBeta_def, Real.sqrt_one, div_one, div_one]
    have hcand_log_nn : 0 ≤ Real.log ((candCount n m alpha : ℝ) / delta) := by
      apply Real.log_nonneg; rw [le_div_iff₀ hdelta.1]
      have hc1 : (1 : ℝ) ≤ candCount n m alpha := by exact_mod_cast candCount_pos n m alpha
      linarith [hdelta.2]
    have hig_nn : 0 ≤ maxInfoGain k A.toSet 1 (localTotalCount tr.selReg A n ω) :=
      maxInfoGain_nonneg k A.toSet _ (fun zs ↦ hk_stat.posSemidef _ fun i ↦ (zs i).1) zero_lt_one
    set a := R * Real.sqrt (2 * (Real.log ((candCount n m alpha : ℝ) / delta) +
      maxInfoGain k A.toSet 1 (localTotalCount tr.selReg A n ω)))
    set c := eps * Real.sqrt (localTotalCount tr.selReg A n ω : ℝ)
    have hsq3 : (a + B + c) ^ 2 ≤ 3 * (a ^ 2 + B ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - B), sq_nonneg (a - c), sq_nonneg (B - c)]
    have ha_sq : a ^ 2 ≤ 2 * R ^ 2 * (K_log + K_ig) * Real.log (Real.exp 1 + (n : ℝ) / delta) := by
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hlogc := log_candCount_div_le hn hm halpha hdelta
      have higA := (maxInfoGain_visitedRegion_le hk_stat hspec rfl halpha.le tr ω A).trans
        (mul_le_mul_of_nonneg_left hLn_le_Lnd hKig_pos.le)
      calc R ^ 2 * (2 * (Real.log ((candCount n m alpha : ℝ) / delta) +
            maxInfoGain k A.toSet 1 (localTotalCount tr.selReg A n ω)))
          ≤ R ^ 2 * (2 * (K_log * Real.log (Real.exp 1 + (n : ℝ) / delta) +
              K_ig * Real.log (Real.exp 1 + (n : ℝ) / delta))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hlogc higA)
              (by norm_num)) (sq_nonneg R)
        _ = 2 * R ^ 2 * (K_log + K_ig) * Real.log (Real.exp 1 + (n : ℝ) / delta) := by ring
    have hc_sq : c ^ 2 = eps ^ 2 * (localTotalCount tr.selReg A n ω : ℝ) := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [hsq3, ha_sq, hc_sq]
  have hB_le : B ^ 2 ≤ B ^ 2 * Real.log (Real.exp 1 + (n : ℝ) / delta) :=
    le_mul_of_one_le_right (sq_nonneg B) hLnd_ge1
  have hterm_A : ∀ A ∈ visitedRegions tr ω,
      overBeta A ^ 2 * (2 * (1 + κ) * maxInfoGain k A.toSet 1 (localTotalCount tr.selReg A n ω)) ≤
        6 * (1 + κ) * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) *
          Real.log (Real.exp 1 + (n : ℝ) / delta) * Real.log (Real.exp 1 + (n : ℝ)) +
        6 * (1 + κ) * K_ig * eps ^ 2 * Real.log (Real.exp 1 + (n : ℝ)) *
          (localTotalCount tr.selReg A n ω : ℝ) := by
    intro A _
    have h1 := hoverBeta_sq A
    have h2 : maxInfoGain k A.toSet 1 (localTotalCount tr.selReg A n ω) ≤
        K_ig * Real.log (Real.exp 1 + (n : ℝ)) :=
      maxInfoGain_visitedRegion_le hk_stat hspec rfl halpha.le tr ω A
    have h2_nn : 0 ≤ maxInfoGain k A.toSet 1 (localTotalCount tr.selReg A n ω) :=
      maxInfoGain_nonneg k A.toSet _ (fun zs ↦ hk_stat.posSemidef _ fun i ↦ (zs i).1) zero_lt_one
    have h2' : 2 * (1 + κ) * maxInfoGain k A.toSet 1 (localTotalCount tr.selReg A n ω) ≤
        2 * (1 + κ) * (K_ig * Real.log (Real.exp 1 + (n : ℝ))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hprod := mul_le_mul h1 h2' (mul_nonneg (by positivity) h2_nn) (by positivity)
    have hexp1 : 3 * (2 * R ^ 2 * (K_log + K_ig) * Real.log (Real.exp 1 + (n : ℝ) / delta) +
          B ^ 2 + eps ^ 2 * (localTotalCount tr.selReg A n ω : ℝ)) *
          (2 * (1 + κ) * (K_ig * Real.log (Real.exp 1 + (n : ℝ)))) =
        (2 * R ^ 2 * (K_log + K_ig) * Real.log (Real.exp 1 + (n : ℝ) / delta) + B ^ 2) *
          (6 * (1 + κ) * K_ig * Real.log (Real.exp 1 + (n : ℝ))) +
        6 * (1 + κ) * K_ig * eps ^ 2 * Real.log (Real.exp 1 + (n : ℝ)) *
          (localTotalCount tr.selReg A n ω : ℝ) := by ring
    have hBsub : 2 * R ^ 2 * (K_log + K_ig) * Real.log (Real.exp 1 + (n : ℝ) / delta) + B ^ 2 ≤
        (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) * Real.log (Real.exp 1 + (n : ℝ) / delta) := by
      linarith [hB_le]
    have hmulB : (2 * R ^ 2 * (K_log + K_ig) * Real.log (Real.exp 1 + (n : ℝ) / delta) + B ^ 2) *
          (6 * (1 + κ) * K_ig * Real.log (Real.exp 1 + (n : ℝ))) ≤
        6 * (1 + κ) * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) *
          Real.log (Real.exp 1 + (n : ℝ) / delta) * Real.log (Real.exp 1 + (n : ℝ)) :=
      (mul_le_mul_of_nonneg_right hBsub (by positivity)).trans_eq (by ring)
    exact (hprod.trans_eq hexp1).trans (add_le_add hmulB le_rfl)
  have hsum1 := Finset.sum_le_sum hterm_A
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum1
  have hlogb_le : Real.logb 2 (n : ℝ) ≤ Real.log (Real.exp 1 + (n : ℝ)) / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith [(Real.exp_pos 1).le]))
      (Real.log_pos (by norm_num)).le
  have htot_cnt : (∑ A ∈ visitedRegions tr ω, (localTotalCount tr.selReg A n ω : ℝ)) ≤
      (3 + 1 / (alpha * Real.log 2)) * (n : ℝ) * Real.log (Real.exp 1 + (n : ℝ)) := by
    have h1 := sum_visitedRegions_localTotalCount_le hn halpha tr ω
    have hdiv : Real.logb 2 (n : ℝ) / alpha ≤
        1 / (alpha * Real.log 2) * Real.log (Real.exp 1 + (n : ℝ)) :=
      (div_le_div_of_nonneg_right hlogb_le halpha.le).trans_eq (by ring)
    have h2 : 3 + Real.logb 2 (n : ℝ) / alpha ≤
        (3 + 1 / (alpha * Real.log 2)) * Real.log (Real.exp 1 + (n : ℝ)) := by
      linarith [le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 3) hLn_ge1]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)).trans_eq (by ring))
  have hCreg_sq : 24 * (1 + κ) * (9 : ℝ) ^ m * K_ig * (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) ≤
      C_reg ^ 2 := by
    dsimp only [C_reg]; rw [Real.sq_sqrt (by positivity)]; linarith
  have hCmiss_sq : 24 * (1 + κ) * K_ig * (3 + 1 / (alpha * Real.log 2)) ≤ C_miss ^ 2 := by
    dsimp only [C_miss]; rw [Real.sq_sqrt (by positivity)]; linarith
  have hsqrt_bound := regret_algebraic_sqrt_bound hn halpha hκp heps hdelta
    hKig_pos.le hKlog_pos.le hCreg_pos.le hCmiss_pos.le hCreg_sq hCmiss_sq
    (card_visitedRegions_le hm hn halpha tr ω) htot_cnt
    (hsum_sq_group.trans (mul_le_mul_of_nonneg_left hsum1 (by norm_num)))
  exact hreg_sum.trans (add_le_add (hcs.trans hsqrt_bound) le_rfl)

end RegretBound

/-! ### 3. Joint Non-Vacuity Witness for `regretbound_piMisspecGPUCB` -/

section JointWitness

private noncomputable def wBaseDS : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

private lemma isProbabilityMeasure_wBaseDS : IsProbabilityMeasure wBaseDS := ⟨by
  rw [wBaseDS, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private instance instConstOneKernelOp :
    Fact (TauCeti.positiveDefiniteKernelOperator
      (fun _ _ : unitCube 1 ↦ (1 : ℝ))).PosSemidef := by
  refine ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator ?_⟩
  exact TauCeti.posSemidef_of_inner_eq (𝕜 := ℝ) (Φ₀ := fun _ ↦ (1 : ℝ)) fun x y ↦ by simp

private abbrev ConstOneRKHS : Type :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator
    (fun _ _ : unitCube 1 ↦ (1 : ℝ)))

private lemma isScalarIdKernel_constOne :
    RKHS.IsScalarIdKernel ConstOneRKHS (fun _ _ : unitCube 1 ↦ (1 : ℝ)) := by
  rw [RKHS.isScalarIdKernel_iff]
  intro x y; refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply]; simp

private def witChoose (x0 : unitCube 1) (part : Finset (DyadicSubcube 1)) : DyadicSubcube 1 := by
  classical
  exact if h : ∃ A ∈ part, x0 ∈ A.toSet then Classical.choose h else DyadicSubcube.root 1

private def witStepFn (x0 : unitCube 1) (_ : ℕ)
    (st : List (DyadicSubcube 1) × Finset (DyadicSubcube 1)) :
    List (DyadicSubcube 1) × Finset (DyadicSubcube 1) :=
  let A := witChoose x0 st.2
  let P' :=
    if A.scale ^ (-(1 : ℝ)) ≤ ((st.1.count A + 1 : ℕ) : ℝ)
    then (st.2.erase A) ∪ A.children else st.2
  (st.1 ++ [A], P')

private def witStepState (x0 : unitCube 1) (t : ℕ) :
    List (DyadicSubcube 1) × Finset (DyadicSubcube 1) :=
  Nat.rec ([], {DyadicSubcube.root 1}) (witStepFn x0) t

private lemma witStepState_zero (x0 : unitCube 1) :
    witStepState x0 0 = ([], {DyadicSubcube.root 1}) := rfl

private lemma witStepState_succ (x0 : unitCube 1) (t : ℕ) :
    witStepState x0 (t + 1) =
      let st := witStepState x0 t
      let A := witChoose x0 st.2
      (st.1 ++ [A], if A.scale ^ (-(1 : ℝ)) ≤ ((st.1.count A + 1 : ℕ) : ℝ)
        then (st.2.erase A) ∪ A.children else st.2) := rfl

private lemma witStepState_cover (x0 : unitCube 1) (t : ℕ) :
    ∀ x : unitCube 1, ∃ A ∈ (witStepState x0 t).2, x ∈ A.toSet := by
  induction t with
  | zero => intro x; exact ⟨DyadicSubcube.root 1, Finset.mem_singleton_self _, by simp⟩
  | succ t ih =>
    rw [witStepState_succ]; dsimp only; split_ifs
    · exact cover_sdiff_insert_children _ ih _
    · exact ih

private lemma witChoose_spec (x0 : unitCube 1) (t : ℕ) :
    witChoose x0 (witStepState x0 t).2 ∈ (witStepState x0 t).2 ∧
      x0 ∈ (witChoose x0 (witStepState x0 t).2).toSet := by
  have hcov := witStepState_cover x0 t x0
  rw [witChoose]; split
  · exact Classical.choose_spec ‹_›
  · exact absurd hcov ‹_›

private lemma witStepState_count_eq {Ω : Type*} (x0 : unitCube 1) (A : DyadicSubcube 1)
    (t : ℕ) (ω : Ω) :
    localCount (fun s (_ : Ω) ↦ witChoose x0 (witStepState x0 s).2) A t ω =
      (witStepState x0 t).1.count A := by
  induction t with
  | zero => rw [localCount_zero, witStepState_zero]; rfl
  | succ t ih =>
    rw [localCount_succ, ih, witStepState_succ, List.count_append, List.count_singleton]
    split_ifs <;> simp_all

/-- **Joint Non-Vacuity Witness for Theorem 4.1 (`regretbound_piMisspecGPUCB`)**:
simultaneously instantiates all hypotheses of `regretbound_piMisspecGPUCB` on `m = 1`, `n = 1`,
constant nontrivial kernel `k(x, y) = 1` (`κ = 1`), `RKHS.OfKernel`, `HasSubdomainSpectralDecay`
(`N0 = 1`, `alpha = 1`, `s = 2`, `C3 = 1`, `C4 = √2`), `‖fStar‖ = 1 > 0` (`B = 1`),
misspecification `eps = 1 / 2 > 0` (`f(x) = fStar(x) + x₀ / 2`), `R = 1 > 0` i.i.d. uniform noise on
`[-1, 1]`, `lam = 1`, `b = 1`, `delta = 1 / 2`, and a valid `PiMisspecGPUCBTrace`. -/
theorem exists_witness_regretbound_piMisspecGPUCB :
    ∃ (Ω H : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (unitCube 1) ℝ)
      (k : unitCube 1 → unitCube 1 → ℝ) (κ alpha s C3 C4 : ℝ)
      (fStar : H) (B : ℝ) (f : unitCube 1 → ℝ) (eps lam b R delta : ℝ)
      (tr : PiMisspecGPUCBTrace ℱ k 1 b lam R B eps delta) (xStar : unitCube 1),
      IsStationaryBoundedKernel k κ ∧
      RKHS.IsScalarIdKernel H k ∧
      HasSubdomainSpectralDecay k 1 alpha s C3 C4 ∧
      ‖fStar‖ ≤ B ∧ 0 < ‖fStar‖ ∧
      (∀ x : unitCube 1, |f x - fStar x| ≤ eps) ∧ 0 < eps ∧
      lam = 1 ∧ b = alpha ∧ 0 < R ∧ delta ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ t < 1, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (tr.noise t)
        ⟨R ^ 2, sq_nonneg R⟩ P) ∧
      (∀ t < 1, ∀ ω, tr.obs t ω = f (tr.selPt t ω) + tr.noise t ω) ∧
      (let K_ig : ℝ := subdomainInfoGainConst 1 s C3 C4 κ 1 *
          (2 ^ (alpha / s) * 2 ^ (1 / s) + 1) + (1 / 2 : ℝ) * Real.log (1 + κ)
       let K_log : ℝ := 3 * (1 : ℝ) + (1 : ℝ) / alpha + 1
       let C_reg : ℝ := Real.sqrt (24 * (1 + κ) * (9 : ℝ) ^ 1 * K_ig *
         (2 * R ^ 2 * (K_log + K_ig) + B ^ 2) + 1)
       let C_miss : ℝ := Real.sqrt (24 * (1 + κ) * K_ig * (3 + 1 / (alpha * Real.log 2)) + 1)
       1 - delta ≤ P.real {ω | onlineRegret f xStar 1 (fun t : Fin 1 ↦ tr.selPt t.1 ω) ≤
         C_reg * Real.log (Real.exp 1 + (1 : ℝ) / delta) *
           (1 : ℝ) ^ ((2 * (1 : ℝ) + alpha) / (2 * (1 : ℝ) + 2 * alpha)) +
           C_miss * (Real.log (Real.exp 1 + (1 : ℝ))) ^ (3 / 2 : ℝ) * (1 : ℝ) * eps +
           2 * (1 : ℝ) * eps}) := by
  let _ : IsProbabilityMeasure wBaseDS := isProbabilityMeasure_wBaseDS
  let k : unitCube 1 → unitCube 1 → ℝ := fun _ _ ↦ 1
  obtain ⟨hk_stat, _, hk_spec⟩ :=
    exists_nonzero_hasSubdomainSpectralDecay (alpha := (1 : ℝ)) (s := (2 : ℝ))
      zero_lt_one (by norm_num)
  let x0 : unitCube 1 := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  let fStar : ConstOneRKHS := RKHS.kerFun ConstOneRKHS x0 1
  let f : unitCube 1 → ℝ := fun z ↦ fStar z + (1 / 2 : ℝ) * z.1 0
  let Ω := ℝ
  let P : Measure Ω := wBaseDS
  let mΩ : MeasurableSpace Ω := inferInstance
  let ℱ : Filtration ℕ mΩ :=
    ⟨fun t ↦ if t = 0 then ⊥ else mΩ,
      fun i j hij ↦ by
        dsimp only; split_ifs with hi hj hj
        · exact le_rfl
        · exact bot_le
        · exfalso; omega
        · exact le_rfl,
      fun t ↦ by split_ifs <;> [exact bot_le; exact le_rfl]⟩
  let noise : ℕ → Ω → ℝ := fun _ ω ↦ ω
  let obs : ℕ → Ω → ℝ := fun _ ω ↦ f x0 + ω
  let st := witStepState x0
  let selReg : ℕ → Ω → DyadicSubcube 1 := fun t _ ↦ witChoose x0 (st t).2
  let activePart : ℕ → Ω → Finset (DyadicSubcube 1) := fun t _ ↦ (st t).2
  let selPt : ℕ → Ω → unitCube 1 := fun _ _ ↦ x0
  have hst0_reg : (st 0).2 = {DyadicSubcube.root 1} :=
    congrArg Prod.snd (witStepState_zero x0)
  have hucb : ∀ t < 1, ∀ ω, ∀ A ∈ activePart t ω, ∀ x ∈ A.toSet,
      unnormKRR k (activeQueries selPt (regionMask selReg A) t ω)
        (activeObs obs (regionMask selReg A) t ω) 1 x +
        regionBeta k 1 1 1 1 1 (1 / 2) (1 / 2) A (localCount selReg A t ω) *
          unnormPosteriorStd k (activeQueries selPt (regionMask selReg A) t ω) 1 x ≤
      unnormKRR k (activeQueries selPt (regionMask selReg (selReg t ω)) t ω)
        (activeObs obs (regionMask selReg (selReg t ω)) t ω) 1 (selPt t ω) +
        regionBeta k 1 1 1 1 1 (1 / 2) (1 / 2) (selReg t ω)
          (localCount selReg (selReg t ω) t ω) *
          unnormPosteriorStd k (activeQueries selPt (regionMask selReg (selReg t ω)) t ω) 1
            (selPt t ω) := by
    intro t ht ω A hA x _
    have ht0 : t = 0 := by omega
    subst ht0
    have hA0 : A = DyadicSubcube.root 1 := by simpa [activePart, hst0_reg] using hA
    have hS0 : selReg 0 ω = DyadicSubcube.root 1 := by
      have hm : selReg 0 ω ∈ (st 0).2 := (witChoose_spec x0 0).1
      rw [hst0_reg, Finset.mem_singleton] at hm; exact hm
    rw [hA0, hS0]
    have h0_eq : unnormKRR k (activeQueries selPt (regionMask selReg (DyadicSubcube.root 1)) 0 ω)
        (activeObs obs (regionMask selReg (DyadicSubcube.root 1)) 0 ω) 1 x = 0 := by
      simp [unnormKRR_apply]
    have h0_eq' : unnormKRR k (activeQueries selPt (regionMask selReg (DyadicSubcube.root 1)) 0 ω)
        (activeObs obs (regionMask selReg (DyadicSubcube.root 1)) 0 ω) 1 (selPt 0 ω) = 0 := by
      simp [unnormKRR_apply]
    have hs_eq : unnormPosteriorStd k
        (activeQueries selPt (regionMask selReg (DyadicSubcube.root 1)) 0 ω) 1 x = 1 := by
      simp [unnormPosteriorStd_def, unnormPosteriorVar_apply, dotProduct, k]
    have hs_eq' : unnormPosteriorStd k
        (activeQueries selPt (regionMask selReg (DyadicSubcube.root 1)) 0 ω) 1 (selPt 0 ω) = 1 := by
      simp [unnormPosteriorStd_def, unnormPosteriorVar_apply, dotProduct, k]
    rw [h0_eq, h0_eq', hs_eq, hs_eq']
  let tr : PiMisspecGPUCBTrace ℱ k 1 1 1 1 1 (1 / 2) (1 / 2) :=
    { activePart := activePart
      selReg := selReg
      selPt := selPt
      obs := obs
      noise := noise
      part_cover := fun t _ ↦ witStepState_cover x0 t
      part_init := fun _ ↦ hst0_reg
      part_step := fun t ω ↦ by
        rw [witStepState_count_eq x0 (selReg t ω) t ω]
        exact congrArg Prod.snd (witStepState_succ x0 t)
      selReg_mem := fun t _ ↦ (witChoose_spec x0 t).1
      selPt_mem := fun t _ ↦ (witChoose_spec x0 t).2
      ucb_opt := hucb
      measurable_selReg := fun t ↦
        ⟨(measurable_const : Measurable[ℱ t] fun _ : Ω ↦ (witChoose x0 (st t).2).level),
          fun j ↦ (measurable_const : Measurable[ℱ t] fun _ : Ω ↦ (witChoose x0 (st t).2).coord j)⟩
      measurable_selPt := fun _ ↦ measurable_const
      measurable_noise := fun t ↦ by
        have hneq : t + 1 ≠ 0 := Nat.succ_ne_zero t
        change Measurable[if t + 1 = 0 then ⊥ else mΩ] fun ω : ℝ ↦ ω
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneq]
        exact measurable_id }
  have hfStar_norm : ‖fStar‖ = 1 := by
    have hsq : ‖fStar‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [fStar]
      rw [RKHS.inner_kerFun, RKHS.kerFun_apply,
        (RKHS.isScalarIdKernel_iff ConstOneRKHS k).mp isScalarIdKernel_constOne]
      simp [k]
    nlinarith [norm_nonneg fStar]
  have hf_miss : ∀ x : unitCube 1, |f x - fStar x| ≤ (1 / 2 : ℝ) := fun x ↦ by
    have hx := abs_le.mpr (x.2 0); dsimp only [f]
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
  have hsubG_0 : HasSubgaussianMGF (fun ω : ℝ ↦ ω) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ P := by
    have hm1 : ∀ᵐ x ∂P, x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; change wBaseDS {x | ¬x ∈ Set.Icc (-1 : ℝ) 1} = 0
      rw [wBaseDS, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ae_iff.mp (ae_restrict_mem measurableSet_Icc), mul_zero]
    have hint : ∫ x, x ∂P = 0 := by
      dsimp only [P, wBaseDS]
      rw [integral_smul_measure, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]; norm_num
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable hm1 hint
    rwa [show ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ from by
      ext; change ((‖(1 : ℝ) - (-1)‖ / 2) ^ 2 : ℝ) = (1 : ℝ) ^ 2; rw [Real.norm_eq_abs]; norm_num]
      at hsg
  have hcond_subG : ∀ t < 1, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (tr.noise t)
      ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ P := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    change Kernel.HasSubgaussianMGF (tr.noise 0) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
      (condExpKernel P (ℱ 0)) (P.trim (ℱ.le 0))
    refine Kernel.HasSubgaussianMGF.of_rat ?_ ?_
    · intro q; rw [condExpKernel_comp_trim (ℱ.le 0)]; exact hsubG_0.integrable_exp_mul q
    · intro q
      have hce1 := condExp_ae_eq_trim_integral_condExpKernel (ℱ.le 0)
        (hsubG_0.integrable_exp_mul q)
      have hce2 : P[fun ω ↦ Real.exp ((q : ℝ) * tr.noise 0 ω) | ℱ 0] =
          fun _ ↦ ∫ x, Real.exp ((q : ℝ) * tr.noise 0 x) ∂P := condExp_bot (μ := P) _
      filter_upwards [hce1] with ω' hω'
      change ∫ x, Real.exp ((q : ℝ) * tr.noise 0 x) ∂condExpKernel P (ℱ 0) ω' ≤
        Real.exp ((⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) * (q : ℝ) ^ 2 / 2)
      rw [← hω', hce2]; exact hsubG_0.mgf_le q
  have hreg := regretbound_piMisspecGPUCB (m := 1) (n := 1) (N0 := 1) le_rfl le_rfl hk_stat
    isScalarIdKernel_constOne hk_spec (B := 1) (by linarith [hfStar_norm]) hf_miss
    (lam := 1) (b := 1) (R := 1) (delta := 1 / 2) rfl rfl zero_le_one (by norm_num)
    ⟨by norm_num, by norm_num⟩ tr hcond_subG (fun t _ ω ↦ rfl) x0
  have hreg' : let K_ig : ℝ := subdomainInfoGainConst 1 2 1 (Real.sqrt 2) 1 1 *
        (2 ^ ((1 : ℝ) / 2) * 2 ^ ((1 : ℝ) / 2) + 1) + (1 / 2 : ℝ) * Real.log (1 + 1)
      let K_log : ℝ := 3 * (1 : ℝ) + (1 : ℝ) / 1 + 1
      let C_reg : ℝ := Real.sqrt (24 * (1 + 1) * (9 : ℝ) ^ 1 * K_ig *
        (2 * (1 : ℝ) ^ 2 * (K_log + K_ig) + 1 ^ 2) + 1)
      let C_miss : ℝ := Real.sqrt (24 * (1 + 1) * K_ig * (3 + 1 / (1 * Real.log 2)) + 1)
      1 - (1 / 2 : ℝ) ≤ P.real {ω | onlineRegret f x0 1 (fun t : Fin 1 ↦ tr.selPt t.1 ω) ≤
        C_reg * Real.log (Real.exp 1 + (1 : ℝ) / (1 / 2)) *
          (1 : ℝ) ^ ((2 * (1 : ℝ) + 1) / (2 * (1 : ℝ) + 2 * 1)) +
          C_miss * (Real.log (Real.exp 1 + (1 : ℝ))) ^ (3 / 2 : ℝ) * (1 : ℝ) * (1 / 2) +
          2 * (1 : ℝ) * (1 / 2)} := by
    simpa only [Nat.cast_one, pow_one] using hreg.2.2
  refine ⟨Ω, ConstOneRKHS, mΩ, inferInstance, P, inferInstance, ℱ, inferInstance, inferInstance,
    inferInstance, inferInstance, k, 1, 1, 2, 1, Real.sqrt 2, fStar, 1, f, 1 / 2, 1, 1, 1,
    1 / 2, tr, x0, hk_stat, isScalarIdKernel_constOne, hk_spec, by linarith [hfStar_norm],
    by linarith [hfStar_norm], hf_miss, by norm_num, rfl, rfl, zero_lt_one,
    ⟨by norm_num, by norm_num⟩, hcond_subG, (fun t _ ω ↦ rfl), hreg'⟩

end JointWitness

end Papers.arxiv_2605_05967

end
