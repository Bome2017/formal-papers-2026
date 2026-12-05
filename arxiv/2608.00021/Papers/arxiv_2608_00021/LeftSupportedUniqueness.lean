module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ceren Özden, Arran Fernandez,
   "Unique axiomatisation of fractional integral operators on the real line",
   arXiv:2608.00021 (v1), https://arxiv.org/abs/2608.00021. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2608_00021.LeftSupportedConv

import PaperLib.Analysis.Convolution.Titchmarsh.Complex
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Step-Function Density and Convolution on $C^k_+(\mathbb{R})$

This module formalizes intermediate results of Section 5 (`\label{Sec:Lploc}`) of *Unique
axiomatisation of fractional integral operators on the real line* by Ceren Özden and Arran Fernandez
(`arXiv:2608.00021v1`) inside `Papers.«arxiv-2608.00021»` under standard Lean axioms, building on
`LeftSupportedSpaces` and `LeftSupportedConv`:

1. **Continuity of $g \mapsto R_g$ and step-function density (`\label{Prop:continuity}`,
   `\label{thm:step_approx}`, `\label{Thm:stepdense}`)**: `polynormableSpace_clm`,
   `convOpLocallyLpCLM`, `convOpLocallyLpCLM_apply`, `ofFiniteStepFunction`,
   `exists_isFiniteStepFunction_compactSeminorm_sub_lt`, and
   `exists_seq_isFiniteStepFunction_tendsto_leftSupportedLocallyLp`.
2. **Riemann--Liouville kernels and interval indicator relation**: `rlKernelLeftSupported` and
   `convOpLocallyLp_indicator_Ioo`.
3. **Convolution on $C^k(\mathbb{R})$ with left-bounded support (`\label{Prop:continuity}`)**:
   `convContDiff`, `compactSeminorm_convContDiff_le`, `toLeftSupportedLocallyLp_injective`,
   `toLeftSupportedLocallyLp_convContDiff`, and `toLeftSupportedLocallyLp_shiftContDiff`.

## Source correspondence

- `arXiv:2608.00021v1`, Section 5 (`\label{Sec:Lploc}`):
  - `\label{Prop:continuity}`: `convOpLocallyLpCLM`, `compactSeminorm_convContDiff_le`
  - `\label{Prop:E_integral_domain}`: `convOpLocallyLpCLM_injective`
  - `\label{thm:step_approx}`: `exists_isFiniteStepFunction_compactSeminorm_sub_lt`
  - `\label{Thm:stepdense}`: `exists_seq_isFiniteStepFunction_tendsto_leftSupportedLocallyLp`

## Formalization notes

- See `README.md#formalization-notes` (Erratum 1 on `\label{Prop:continuity}`: operator-valued
  continuity `convOpLocallyLpCLM` uses the strict inductive limit LF topology; separate continuity
  fails under the `{q_K}`-subspace topology claimed in Section 5).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open Bornology ContinuousLinearMap Filter Function MeasureTheory Set TopologicalSpace
open scoped CompactConvergenceCLM ComplexOrder ContDiff Convolution ENNReal NNReal Pointwise
  Topology Uniformity

/-! ### Continuity of $g \mapsto R_g$ and Step-Function Density
on $L^p_{\mathrm{loc}}(\mathbb{R})$ -/

private def clmOpSeminorm {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [PolynormableSpace ℂ F]
    (B : {B : Set E // IsVonNBounded ℂ B}) (q : {q : Seminorm ℂ F // Continuous q}) :
    Seminorm ℂ (E →L[ℂ] F) :=
  have hbdd : ∀ A : E →L[ℂ] F, BddAbove ((fun f ↦ q.1 (A f)) '' B.1) := fun A ↦ by
    obtain ⟨r, -, hr⟩ :=
      ((PolynormableSpace.withSeminorms ℂ F).isVonNBounded_iff_seminorm_bounded.mp
        (B.2.image A)) q
    refine ⟨r, ?_⟩; rintro _ ⟨f, hf, rfl⟩; exact (hr (A f) ⟨f, hf, rfl⟩).le
  { toFun A := sSup ((fun f ↦ q.1 (A f)) '' B.1)
    map_zero' := by
      rcases B.1.eq_empty_or_nonempty with hB | hB
      · simp [hB]
      · refine le_antisymm (csSup_le (hB.image _) ?_) (Real.sSup_nonneg ?_)
        · rintro _ ⟨f, _, rfl⟩; simp
        · rintro _ ⟨f, _, rfl⟩; exact apply_nonneg _ _
    add_le' A₁ A₂ := by
      rcases B.1.eq_empty_or_nonempty with hB | hB
      · simp [hB]
      · refine csSup_le (hB.image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        calc q.1 ((A₁ + A₂) f)
            ≤ q.1 (A₁ f) + q.1 (A₂ f) := map_add_le_add q.1 (A₁ f) (A₂ f)
          _ ≤ sSup ((fun g ↦ q.1 (A₁ g)) '' B.1) + sSup ((fun g ↦ q.1 (A₂ g)) '' B.1) :=
              add_le_add (le_csSup (hbdd A₁) ⟨f, hf, rfl⟩) (le_csSup (hbdd A₂) ⟨f, hf, rfl⟩)
    neg' A := by simp only [neg_apply, map_neg_eq_map]
    smul' c A := by
      rcases B.1.eq_empty_or_nonempty with hB | hB
      · simp [hB]
      · by_cases hc : c = 0
        · subst hc
          have h0 : (fun f ↦ q.1 (((0 : ℂ) • A) f)) '' B.1 = (fun _ ↦ (0 : ℝ)) '' B.1 := by
            ext y; simp
          rw [h0, norm_zero, zero_mul]
          refine le_antisymm (csSup_le (hB.image _) ?_) (Real.sSup_nonneg ?_)
          · rintro _ ⟨_, _, rfl⟩; exact le_rfl
          · rintro _ ⟨_, _, rfl⟩; exact le_rfl
        · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          refine le_antisymm (csSup_le (hB.image _) ?_) ?_
          · rintro _ ⟨f, hf, rfl⟩
            dsimp only
            rw [smul_apply, map_smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (le_csSup (hbdd A) ⟨f, hf, rfl⟩) hc_pos.le
          · refine (le_div_iff₀' hc_pos).mp ?_
            refine csSup_le (hB.image _) ?_
            rintro _ ⟨f, hf, rfl⟩
            dsimp only
            refine (le_div_iff₀ hc_pos).mpr ?_
            rw [mul_comm, ← map_smul_eq_mul, ← smul_apply]
            exact le_csSup (hbdd (c • A)) ⟨f, hf, rfl⟩ }

/-- Strong operator topology on `E →L[ℂ] F` is polynormable whenever `F` is polynormable. -/
theorem polynormableSpace_clm {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [PolynormableSpace ℂ F] :
    PolynormableSpace ℂ (E →L[ℂ] F) := by
  classical
  let fam : SeminormFamily ℂ (E →L[ℂ] F)
      ({B : Set E // IsVonNBounded ℂ B} × {q : Seminorm ℂ F // Continuous q}) :=
    fun i ↦ clmOpSeminorm i.1 i.2
  refine (SeminormFamily.withSeminorms_iff_nhds_eq_iInf fam).mpr ?_ |>.toPolynormableSpace
  apply le_antisymm
  · refine le_iInf fun ⟨B, q⟩ ↦ tendsto_iff_comap.mp ?_
    rw [(Metric.nhds_basis_ball (x := (0 : ℝ))).tendsto_right_iff]
    intro ε hε
    have hq_mem : {x : F | q.1 x < ε / 2} ∈ 𝓝 (0 : F) := by
      have hlt : q.1 (0 : F) < ε / 2 := by simpa using half_pos hε
      exact (q.2.tendsto (0 : F)).eventually (gt_mem_nhds hlt)
    have hclm_mem : {A : E →L[ℂ] F | ∀ f ∈ B.1, A f ∈ {x : F | q.1 x < ε / 2}} ∈
        𝓝 (0 : E →L[ℂ] F) := by
      rw [(ContinuousLinearMap.hasBasis_nhds_zero).mem_iff]
      exact ⟨(B.1, {x : F | q.1 x < ε / 2}), ⟨B.2, hq_mem⟩, fun A hA f hf ↦ hA f hf⟩
    filter_upwards [hclm_mem] with A hA
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg (fam ⟨B, q⟩) A)]
    rcases B.1.eq_empty_or_nonempty with hB | hB
    · have h0 : fam ⟨B, q⟩ A = 0 := by
        change sSup ((fun f ↦ q.1 (A f)) '' B.1) = 0; simp [hB]
      linarith
    · have hle : fam ⟨B, q⟩ A ≤ ε / 2 := by
        refine csSup_le (hB.image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        exact (hA f hf).le
      linarith
  · rw [Filter.le_def]; intro U hU
    obtain ⟨⟨B, V⟩, ⟨hB, hV⟩, hBVU⟩ := (ContinuousLinearMap.hasBasis_nhds_zero).mem_iff.mp hU
    obtain ⟨W, hW, hWsub⟩ := ((PolynormableSpace.withSeminorms ℂ F).hasBasis).mem_iff.mp hV
    obtain ⟨s, ε, hε, rfl⟩ := (SeminormFamily.basisSets_iff _).mp hW
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine Filter.sets_of_superset _ univ_mem fun A _ ↦ hBVU fun f _ ↦ ?_
      apply hWsub; simp [hs, hε]
    · let qsum : Seminorm ℂ F := ∑ r ∈ s, r.1
      have hqsum_cont : Continuous qsum := by
        have h1 : Continuous (fun x : F ↦ ∑ r ∈ s, r.1 x) :=
          continuous_finsetSum s fun r _ ↦ r.2
        convert h1 using 1; ext x; simp [qsum]
      let idx : {B : Set E // IsVonNBounded ℂ B} × {q : Seminorm ℂ F // Continuous q} :=
        ⟨⟨B, hB⟩, ⟨qsum, hqsum_cont⟩⟩
      refine Filter.sets_of_superset _ (mem_iInf_of_mem idx (mem_comap.mpr
        ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun A hA ↦ by
          rw [mem_ofPred_eq]
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg (fam idx) A)]
            using hA⟩)) fun A hA ↦ hBVU fun f hfB ↦ ?_
      apply hWsub
      simp only [id_eq, Seminorm.mem_ball_zero]
      have hsup_le : (s.sup (fun r : {r : Seminorm ℂ F // Continuous r} ↦ r.1)) (A f) ≤
          qsum (A f) := by
        refine Seminorm.finset_sup_apply_le (apply_nonneg qsum (A f)) fun r hr ↦ ?_
        have hqeq : qsum (A f) = ∑ r ∈ s, r.1 (A f) := by
          dsimp only [qsum]
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha _ => simp [Finset.sum_insert ha, add_apply]
        rw [hqeq]
        exact Finset.single_le_sum (f := fun r : {r : Seminorm ℂ F // Continuous r} ↦ r.1 (A f))
          (fun _ _ ↦ apply_nonneg _ _) hr
      have hq_le : qsum (A f) ≤ fam idx A := by
        have hbdd : BddAbove ((fun g ↦ qsum (A g)) '' B) := by
          obtain ⟨R, -, hR⟩ :=
            ((PolynormableSpace.withSeminorms ℂ F).isVonNBounded_iff_seminorm_bounded.mp
              (hB.image A)) ⟨qsum, hqsum_cont⟩
          refine ⟨R, ?_⟩; rintro _ ⟨g, hg, rfl⟩; exact (hR (A g) ⟨g, hg, rfl⟩).le
        exact le_csSup hbdd ⟨f, hfB, rfl⟩
      exact (hsup_le.trans hq_le).trans_lt hA

private lemma ae_zero_sub_lp' {p : ℝ≥0∞} {a : ℝ} {f g : LeftSupportedLocallyLp p}
    (hf : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0)
    (hg : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0) :
    ((f - g : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
  have hneg : ((-g : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
    filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_smul (-1 : ℂ) g.toLocallyLp), hg]
      with x h1 h2
    change ((-g).toLocallyLp : ℝ → ℂ) x = 0
    rw [LeftSupportedLocallyLp.toLocallyLp_neg, ← neg_one_smul ℂ g.toLocallyLp, h1]; simp [h2]
  filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_add f.toLocallyLp (-g.toLocallyLp)),
    hf, hneg] with x h1 h2 h3
  change ((f - g).toLocallyLp : ℝ → ℂ) x = 0
  rw [LeftSupportedLocallyLp.toLocallyLp_sub, sub_eq_add_neg, h1]
  simp only [Pi.add_apply, Pi.zero_apply] at h2 h3 ⊢
  have hneg' : ((-g).toLocallyLp : ℝ → ℂ) x = 0 := h3
  rw [LeftSupportedLocallyLp.toLocallyLp_neg] at hneg'
  rw [h2, hneg', add_zero]

private def convOpLocallyLpCLMLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LeftSupportedLocallyLp 1 →ₗ[ℂ] (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) where
  toFun := convOpLocallyLp p
  map_add' := convOpLocallyLp_add p
  map_smul' c g := convOpLocallyLp_smul p c g

/-- **Continuity of the kernel map (`\label{Prop:continuity}`)**: continuity of
`g ↦ R_g` from `LeftSupportedLocallyLp 1` into
`LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p`. -/
def convOpLocallyLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LeftSupportedLocallyLp 1 →L[ℂ] (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) where
  toLinearMap := convOpLocallyLpCLMLM p
  cont := by
    have : PolynormableSpace ℂ (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) :=
      polynormableSpace_clm
    exact LeftSupportedLocallyLp.continuous_linearMap_of_stagewise 1 (convOpLocallyLpCLMLM p)
      fun b ↦ by
        classical
        let subG := {g : LeftSupportedLocallyLp 1 // (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0}
        let tG : TopologicalSpace subG :=
          TopologicalSpace.induced (fun g : subG ↦ g.1.toLocallyLp) inferInstance
        rw [continuous_iff_continuousAt]; intro g₀
        change Tendsto (fun g : subG ↦ convOpLocallyLp p g.1) (@nhds subG tG g₀)
          (𝓝 (convOpLocallyLp p g₀.1))
        rw [← tendsto_sub_nhds_zero_iff, (ContinuousLinearMap.hasBasis_nhds_zero).tendsto_right_iff]
        rintro ⟨B, V⟩ ⟨hB, hV⟩
        obtain ⟨a, ha⟩ := LeftSupportedLocallyLp.exists_threshold_of_isVonNBounded p hB
        obtain ⟨W, hW, hWsub⟩ := ((LeftSupportedLocallyLp.withSeminorms p).hasBasis).mem_iff.mp hV
        obtain ⟨s, ε, hε, rfl⟩ :=
          (SeminormFamily.basisSets_iff (LeftSupportedLocallyLp.inductiveSeminormFamily p)).mp hW
        have hK_unif : ∀ K : Compacts ℝ, ∃ (K2 : Compacts ℝ) (Cf : ℝ), 0 ≤ Cf ∧
            ∀ (f : LeftSupportedLocallyLp p) (h : LeftSupportedLocallyLp 1), f ∈ B →
              (h : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0 →
              LeftSupportedLocallyLp.compactSeminorm p K (convLocallyLp p f h) ≤
                Cf * LeftSupportedLocallyLp.compactSeminorm 1 K2 h := fun K ↦ by
          obtain ⟨M₀, hM₀⟩ := K.isCompact.bddAbove; let M := max (a + b) M₀
          let K1 : Compacts ℝ := ⟨Icc a (M - b), isCompact_Icc⟩
          obtain ⟨Cf, -, hCf⟩ :=
            ((LeftSupportedLocallyLp.withSeminorms p).isVonNBounded_iff_seminorm_bounded.mp hB)
              ⟨LeftSupportedLocallyLp.compactSeminorm p K1,
                LeftSupportedLocallyLp.isInductiveSeminorm_compactSeminorm p K1⟩
          simp only [LeftSupportedLocallyLp.inductiveSeminormFamily_apply] at hCf
          refine ⟨⟨Icc b (M - a), isCompact_Icc⟩, max Cf 0, le_max_right _ _, fun f h hfB hh ↦ ?_⟩
          exact (compactSeminorm_convLocallyLp_le p (ha f hfB) hh K
            (fun x hx ↦ (hM₀ hx).trans (le_max_right _ _))).trans
            (mul_le_mul_of_nonneg_right ((hCf f hfB).le.trans (le_max_left _ _)) (apply_nonneg _ _))
        choose K2 Cf hCf0 hK_unif using hK_unif
        have hr_bound : ∀ r ∈ s, ∃ (sr : Finset (Compacts ℝ)) (Cr : ℝ), 0 ≤ Cr ∧
            ∀ (f : LeftSupportedLocallyLp p) (h : LeftSupportedLocallyLp 1), f ∈ B →
              (h : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0 →
              r.1 (convLocallyLp p f h) ≤
                Cr * ∑ K ∈ sr, LeftSupportedLocallyLp.compactSeminorm 1 (K2 K) h := fun r _ ↦ by
          obtain ⟨sr, C0, hC0, hle⟩ :=
            exists_finset_compactSeminorm_le_of_isInductiveSeminorm p r.1 r.2 (a + b)
          refine ⟨sr, C0 * (∑ K ∈ sr, Cf K), mul_nonneg hC0 (Finset.sum_nonneg fun K _ ↦ hCf0 K),
            fun f h hfB hh ↦ ?_⟩
          have hae : (convLocallyLp p f h : ℝ → ℂ) =ᵐ[volume.restrict (Iio (a + b))] 0 := by
            filter_upwards [ae_restrict_of_ae (coeFn_convLocallyLp p f h),
              leftSupported_convolution_mul_complex_ae_eq_zero_Iio (ha f hfB) hh] with x h1 h2
            exact h1.trans h2
          calc r.1 (convLocallyLp p f h)
              ≤ C0 * (sr.sup (LeftSupportedLocallyLp.compactSeminorm p)) (convLocallyLp p f h) :=
                hle _ hae
            _ ≤ C0 * ∑ K ∈ sr, LeftSupportedLocallyLp.compactSeminorm p K (convLocallyLp p f h) :=
                mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le
                  (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
                  fun K hK ↦ Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) hK) hC0
            _ ≤ C0 * ∑ K ∈ sr, Cf K * LeftSupportedLocallyLp.compactSeminorm 1 (K2 K) h :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K _ ↦ hK_unif K f h hfB hh) hC0
            _ ≤ (C0 * ∑ K ∈ sr, Cf K) *
                  ∑ K ∈ sr, LeftSupportedLocallyLp.compactSeminorm 1 (K2 K) h := by
                rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC0
                rw [Finset.sum_mul]; refine Finset.sum_le_sum fun K hK ↦ ?_
                exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
                  (f := fun K ↦ LeftSupportedLocallyLp.compactSeminorm 1 (K2 K) h)
                  (fun _ _ ↦ apply_nonneg _ _) hK) (hCf0 K)
        choose sr Cr hCr0 hr_bound using hr_bound
        let Sall : Finset (Compacts ℝ) := s.attach.biUnion fun r ↦ sr r.1 r.2
        let Ctot : ℝ := (∑ r ∈ s.attach, Cr r.1 r.2) + 1
        have hCtot : 0 < Ctot := by
          have h0 : 0 ≤ ∑ r ∈ s.attach, Cr r.1 r.2 :=
            Finset.sum_nonneg fun r (_ : r ∈ s.attach) ↦ hCr0 r.1 r.2
          linarith
        let semG : LocallyLp 1 → ℝ := fun u ↦ ∑ K ∈ Sall, LocallyLp.compactSeminorm 1 (K2 K) u
        have hopen : {u : LocallyLp 1 | semG (u - g₀.1.toLocallyLp) < ε / Ctot} ∈
            𝓝 g₀.1.toLocallyLp := by
          have hcont : Continuous (fun u : LocallyLp 1 ↦ semG (u - g₀.1.toLocallyLp)) :=
            continuous_finsetSum Sall fun K _ ↦
              ((LocallyLp.withSeminorms_compactSeminorm 1).continuous_seminorm (K2 K)).comp
                (continuous_id.sub continuous_const)
          have h0 : semG (g₀.1.toLocallyLp - g₀.1.toLocallyLp) = 0 := by
            dsimp only [semG]; rw [sub_self]
            exact Finset.sum_eq_zero fun K _ ↦ map_zero (LocallyLp.compactSeminorm 1 (K2 K))
          exact (hcont.tendsto g₀.1.toLocallyLp).eventually
            (gt_mem_nhds (by rw [h0]; exact div_pos hε hCtot))
        rw [nhds_induced]; refine ⟨_, hopen, fun g hg f hfB ↦ hWsub ?_⟩
        simp only [mem_preimage, mem_ofPred_eq] at hg
        have hsub_eq : (convOpLocallyLp p g.1 - convOpLocallyLp p g₀.1) f =
            convLocallyLp p f (g.1 - g₀.1) := by
          rw [sub_apply, convOpLocallyLp_apply, convOpLocallyLp_apply]
          have hsmul : (-1 : ℂ) • (toLeftSupportedDist p f * toLeftSupportedDist 1 g₀.1) =
              toLeftSupportedDist p f * ((-1 : ℂ) • toLeftSupportedDist 1 g₀.1) :=
            (mul_smul_comm (-1 : ℂ) _ _).symm
          exact toLeftSupportedDist_injective p (by
            simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_add,
              sub_eq_add_neg, ← neg_one_smul ℂ g₀.1, ← neg_one_smul ℂ (convLocallyLp p f g₀.1),
              toLeftSupportedDist_smul]; rw [hsmul]; ring)
        rw [hsub_eq]
        simp only [id_eq, Seminorm.mem_ball_zero]
        have hdiff := ae_zero_sub_lp' g.2 g₀.2
        have hsup : (s.sup (LeftSupportedLocallyLp.inductiveSeminormFamily p))
              (convLocallyLp p f (g.1 - g₀.1)) ≤
            ∑ r ∈ s.attach, r.1.1 (convLocallyLp p f (g.1 - g₀.1)) := by
          rw [LeftSupportedLocallyLp.inductiveSeminormFamily_def]
          exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
            fun r hr ↦ Finset.single_le_sum
              (s := s.attach)
              (f := fun x : {x : {q // LeftSupportedLocallyLp.IsInductiveSeminorm p q} // x ∈ s} ↦
                x.1.1 (convLocallyLp p f (g.1 - g₀.1)))
              (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_attach s ⟨r, hr⟩)
        have hsemG_eq : semG (g.1.toLocallyLp - g₀.1.toLocallyLp) =
            ∑ K ∈ Sall, LeftSupportedLocallyLp.compactSeminorm 1 (K2 K) (g.1 - g₀.1) := by
          dsimp only [semG]; refine Finset.sum_congr rfl fun K _ ↦ ?_
          rw [LeftSupportedLocallyLp.compactSeminorm_def, LeftSupportedLocallyLp.toLocallyLp_sub]
        calc (s.sup (LeftSupportedLocallyLp.inductiveSeminormFamily p))
              (convLocallyLp p f (g.1 - g₀.1))
            ≤ ∑ r ∈ s.attach, r.1.1 (convLocallyLp p f (g.1 - g₀.1)) := hsup
          _ ≤ ∑ r ∈ s.attach, (Cr r.1 r.2 *
                ∑ K ∈ sr r.1 r.2, LeftSupportedLocallyLp.compactSeminorm 1 (K2 K) (g.1 - g₀.1)) :=
              Finset.sum_le_sum fun r _ ↦ hr_bound r.1 r.2 f (g.1 - g₀.1) hfB hdiff
          _ ≤ (∑ r ∈ s.attach, Cr r.1 r.2) * semG (g.1.toLocallyLp - g₀.1.toLocallyLp) := by
              rw [hsemG_eq, Finset.sum_mul]; refine Finset.sum_le_sum fun r _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_biUnion_of_mem
                  (u := fun r : {x : {q // LeftSupportedLocallyLp.IsInductiveSeminorm p q} //
                    x ∈ s} ↦ sr r.1 r.2)
                  (Finset.mem_attach s r))
                fun _ _ _ ↦ apply_nonneg _ _) (hCr0 r.1 r.2)
          _ ≤ Ctot * semG (g.1.toLocallyLp - g₀.1.toLocallyLp) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
          _ < Ctot * (ε / Ctot) := mul_lt_mul_of_pos_left hg hCtot
          _ = ε := mul_div_cancel₀ _ hCtot.ne'

@[simp, grind =]
theorem convOpLocallyLpCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : LeftSupportedLocallyLp 1) :
    convOpLocallyLpCLM p g = convOpLocallyLp p g := by rfl

private theorem finiteStepMemLp (p : ℝ≥0∞) {s : ℝ → ℂ}
    (hs : Distribution.IsFiniteStepFunction s) (K : Compacts ℝ) :
    MemLp s p (volume.restrict (K : Set ℝ)) := by
  have : IsFiniteMeasure (volume.restrict (K : Set ℝ)) :=
    ⟨by simpa using K.isCompact.measure_lt_top⟩
  rw [Distribution.isFiniteStepFunction_iff] at hs
  induction hs using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨α, β, _, rfl⟩
    exact MemLp.indicator measurableSet_Ioo.nullMeasurableSet (memLp_const 1)
  | zero => exact MemLp.zero
  | add u v _ _ hu hv => exact hu.add hv
  | smul c u _ hu => exact hu.const_smul c

/-- Embed a left-supported finite step function into `LeftSupportedLocallyLp p`. -/
def ofFiniteStepFunction (p : ℝ≥0∞) (s : ℝ → ℂ) (hs : Distribution.IsFiniteStepFunction s) :
    LeftSupportedLocallyLp p :=
  ⟨LocallyLp.ofMemLp s (finiteStepMemLp p hs), by
    obtain ⟨a, ha⟩ := hs.exists_eq_zero_of_lt
    refine ⟨a, ?_⟩
    filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp s (finiteStepMemLp p hs)),
      ae_restrict_of_forall_mem measurableSet_Iio ha] with x h1 h2
    exact h1.trans h2⟩

theorem coeFn_ofFiniteStepFunction (p : ℝ≥0∞) (s : ℝ → ℂ)
    (hs : Distribution.IsFiniteStepFunction s) :
    (ofFiniteStepFunction p s hs : ℝ → ℂ) =ᵐ[volume] s :=
  LocallyLp.coeFn_ofMemLp s (finiteStepMemLp p hs)

/-- **Injectivity of kernel assignment (`\label{Prop:E_integral_domain}`)**: the kernel
assignment `g ↦ convOpLocallyLpCLM p g` is injective on `LeftSupportedLocallyLp 1`. -/
theorem convOpLocallyLpCLM_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (convOpLocallyLpCLM p) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  let f₀ := ofFiniteStepFunction p ((Ioo (0 : ℝ) 1).indicator 1)
    (Distribution.IsFiniteStepFunction.indicator_Ioo zero_lt_one)
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have h0_ae : (f₀ : ℝ → ℂ) =ᵐ[volume] 0 := by
      rw [h0]; exact LocallyLp.coeFn_zero (p := p)
    have hae : ((Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℂ)) =ᵐ[volume] 0 :=
      (coeFn_ofFiniteStepFunction p _ _).symm.trans h0_ae
    have hmeas : volume {x : ℝ | (Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℂ) x ≠ 0} = 0 := hae
    have hsub : Ioo (0 : ℝ) 1 ⊆ {x : ℝ | (Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℂ) x ≠ 0} :=
      fun x hx ↦ by rw [mem_ofPred_eq, indicator_of_mem hx]; exact one_ne_zero
    have hv : volume (Ioo (0 : ℝ) 1) = 0 := measure_mono_null hsub hmeas
    simp at hv
  have hconv : convLocallyLp p f₀ g = 0 := by
    simpa [convOpLocallyLpCLM, convOpLocallyLpCLMLM, convOpLocallyLp_apply] using
      DFunLike.congr_fun hg f₀
  exact ((convLocallyLp_eq_zero_iff p f₀ g).mp hconv).resolve_left hf₀_ne

/-- **Step-function approximation on compacts (`\label{thm:step_approx}`)**: finite step
functions vanishing to the left of `a` approximate any `f : LeftSupportedLocallyLp p`
($1 \le p < \infty$) supported on `[a, ∞)` in every compact-subset seminorm `q_K`. -/
theorem exists_isFiniteStepFunction_compactSeminorm_sub_lt (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {f : LeftSupportedLocallyLp p} {a : ℝ}
    (ha : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0)
    (K : Compacts ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℝ → ℂ) (hs : Distribution.IsFiniteStepFunction s),
      (∀ x < a, s x = 0) ∧
      LeftSupportedLocallyLp.compactSeminorm p K (f - ofFiniteStepFunction p s hs) < ε := by
  classical
  let B : ℝ := if (K : Set ℝ).Nonempty then max (a + 1) (sSup (K : Set ℝ)) else a + 1
  have hB_gt : a + 1 ≤ B := by
    dsimp only [B]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hKB : ∀ x ∈ (K : Set ℝ), x ≤ B := fun x hx ↦ by
    dsimp only [B]; rw [ite_eq_left_iff.mpr fun hne ↦ absurd ⟨x, hx⟩ hne]
    exact (le_csSup K.isCompact.bddAbove hx).trans (le_max_right _ _)
  have hε4_ne : ENNReal.ofReal (ε / 4) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨g, -, hg_norm, hg_cont, -⟩ := MemLp.exists_hasCompactSupport_eLpNorm_sub_le hp
    (f.toLocallyLp.2 ⟨Icc a B, isCompact_Icc⟩) hε4_ne
  let L := B - a
  have hL : 0 < L := by linarith
  let Mvol : ℝ := (volume (Icc a B)).toReal ^ p.toReal⁻¹ + 1
  have hMvol : 0 < Mvol := by positivity
  let δ := ε / (4 * Mvol)
  have hδ : 0 < δ := by positivity
  obtain ⟨η, hη, hg_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn) δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / η)
  let N := N₀ + 1
  let h := L / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < η := by
    rw [div_lt_iff₀ (by positivity)]
    have : L / η < (N : ℝ) := hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
    exact ((div_lt_iff₀ hη).mp this).trans_eq (mul_comm _ _)
  let s : ℝ → ℂ := ∑ j ∈ Finset.range N,
    (Ioo (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h)).indicator fun _ ↦ g (a + (j : ℝ) * h)
  have hs : Distribution.IsFiniteStepFunction s :=
    Distribution.IsFiniteStepFunction.sum _ fun j _ ↦
      Distribution.IsFiniteStepFunction.indicator_const_Ioo (by linarith) _
  have hs_supp : ∀ x < a, s x = 0 := fun x hx ↦ by
    dsimp only [s]; rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact indicator_of_notMem (fun hmem ↦ by nlinarith [hmem.1, Nat.cast_nonneg (α := ℝ) j]) _
  let grid : Set ℝ := ⋃ j ∈ Finset.range (N + 1), {a + (j : ℝ) * h}
  have hgrid_null : volume grid = 0 := by
    dsimp only [grid]
    exact le_antisymm ((measure_biUnion_finset_le (Finset.range (N + 1)) fun j ↦
      ({a + (j : ℝ) * h} : Set ℝ)).trans_eq
      (by simp only [Real.volume_singleton, Finset.sum_const_zero])) (by simp)
  have hgs_ae : ∀ᵐ x ∂volume.restrict (Icc a B), ‖(g - s) x‖ ≤ δ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hnot : ∀ᵐ x ∂volume, x ∉ grid := compl_mem_ae_iff.mpr hgrid_null
    filter_upwards [hnot] with x hx_grid hxIcc
    let j := Nat.floor ((x - a) / h)
    have h0_le : 0 ≤ (x - a) / h := div_nonneg (sub_nonneg.mpr hxIcc.1) hh_pos.le
    have hj_lt : j < N := by
      rw [Nat.floor_lt h0_le, div_lt_iff₀ hh_pos]
      have hne_N : x ≠ a + (N : ℝ) * h := fun hEq ↦ hx_grid (mem_biUnion
        (Finset.mem_range.mpr (Nat.lt_succ_self N)) (by simp [hEq]))
      have hx_lt_B : x < B := lt_of_le_of_ne hxIcc.2 (by
        convert hne_N using 1; dsimp only [h, L]; field_simp [show (N : ℝ) ≠ 0 by positivity]; ring)
      calc x - a < B - a := sub_lt_sub_right hx_lt_B a
        _ = (N : ℝ) * h := by dsimp only [h, L]; field_simp [show (N : ℝ) ≠ 0 by positivity]
    have hj_le : a + (j : ℝ) * h < x := by
      have hle := (le_div_iff₀ hh_pos).mp (Nat.floor_le h0_le)
      have hne_j : x ≠ a + (j : ℝ) * h := fun hEq ↦ hx_grid (mem_biUnion
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj_lt)) (by simp [hEq]))
      exact lt_of_le_of_ne (by linarith) (Ne.symm hne_j)
    have hx_lt_j1 : x < a + ((j : ℝ) + 1) * h := by
      have hlt := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((x - a) / h))
      linarith
    have hsx : s x = g (a + (j : ℝ) * h) := by
      dsimp only [s]; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · exact indicator_of_mem (mem_Ioo.mpr ⟨hj_le, hx_lt_j1⟩) _
      · intro i _ hij
        refine indicator_of_notMem (fun hi ↦ ?_) _
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          nlinarith [hi.2]
        · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
          nlinarith [hi.1]
      · intro hmem; exact absurd (Finset.mem_range.mpr hj_lt) hmem
    simp only [Pi.sub_apply, hsx, ← dist_eq_norm]
    have hpt_mem : a + (j : ℝ) * h ∈ Icc a B :=
      ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j], hj_le.le.trans hxIcc.2⟩
    refine (hg_unif x hxIcc (a + (j : ℝ) * h) hpt_mem ?_).le
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hj_le)]; linarith
  have hgs_norm : eLpNorm (g - s) p (volume.restrict (Icc a B)) ≤ ENNReal.ofReal (ε / 4) := by
    calc eLpNorm (g - s) p (volume.restrict (Icc a B))
        ≤ (volume.restrict (Icc a B) univ) ^ p.toReal⁻¹ * ENNReal.ofReal δ :=
          eLpNorm_le_of_ae_bound
            (hg_cont.aestronglyMeasurable.sub
              (finiteStepMemLp p hs ⟨Icc a B, isCompact_Icc⟩).aestronglyMeasurable)
            hgs_ae
      _ ≤ ENNReal.ofReal (Mvol * δ) := by
          rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) isCompact_Icc.measure_lt_top.ne),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.toReal_rpow]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (by dsimp only [Mvol]; linarith) hδ.le)
      _ = ENNReal.ofReal (ε / 4) := by congr 1; dsimp only [δ]; field_simp [hMvol.ne']
  have hfs_Icc : eLpNorm ((f : ℝ → ℂ) - s) p (volume.restrict (Icc a B)) ≤
      ENNReal.ofReal (ε / 2) := by
    have heq : (f : ℝ → ℂ) - s = ((f : ℝ → ℂ) - g) + (g - s) := by ext x; simp
    rw [heq]
    calc eLpNorm (((f : ℝ → ℂ) - g) + (g - s)) p (volume.restrict (Icc a B))
        ≤ eLpNorm ((f : ℝ → ℂ) - g) p (volume.restrict (Icc a B)) +
            eLpNorm (g - s) p (volume.restrict (Icc a B)) :=
          eLpNorm_add_le (Fact.out : 1 ≤ p)
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := add_le_add hg_norm hgs_norm
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  refine ⟨s, hs, hs_supp, ?_⟩
  rw [LeftSupportedLocallyLp.compactSeminorm_apply]
  have hind_ae : (K : Set ℝ).indicator
      ((f - ofFiniteStepFunction p s hs : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[volume]
      ((K : Set ℝ) ∩ Icc a B).indicator ((f : ℝ → ℂ) - s) := by
    have hdiff_ae : ((f - ofFiniteStepFunction p s hs : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[
        volume] (f : ℝ → ℂ) - s := by
      filter_upwards [LocallyLp.coeFn_add f.toLocallyLp
          (-(ofFiniteStepFunction p s hs).toLocallyLp),
        LocallyLp.coeFn_smul (-1 : ℂ) (ofFiniteStepFunction p s hs).toLocallyLp,
        coeFn_ofFiniteStepFunction p s hs] with x h1 h2 h3
      change ((f.toLocallyLp - (ofFiniteStepFunction p s hs).toLocallyLp : LocallyLp p) : ℝ → ℂ)
        x = (f : ℝ → ℂ) x - s x
      rw [sub_eq_add_neg, h1, Pi.add_apply,
        ← neg_one_smul ℂ (ofFiniteStepFunction p s hs).toLocallyLp,
        h2, Pi.smul_apply, smul_eq_mul, h3]; ring
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio] at ha
    filter_upwards [hdiff_ae, ha] with x h1 h2
    by_cases hxK : x ∈ (K : Set ℝ)
    · by_cases hxa : a ≤ x
      · rw [indicator_of_mem hxK, indicator_of_mem (mem_inter hxK (mem_Icc.mpr ⟨hxa, hKB x hxK⟩)),
          h1]
      · push Not at hxa
        rw [indicator_of_mem hxK,
          indicator_of_notMem (fun h ↦ not_le.mpr hxa
            (mem_Icc.mp ((Set.mem_inter_iff x _ _).mp h).2).1),
          h1, Pi.sub_apply, h2 hxa, Pi.zero_apply, hs_supp x hxa, sub_zero]
    · rw [indicator_of_notMem hxK,
        indicator_of_notMem (fun h ↦ hxK ((Set.mem_inter_iff x _ _).mp h).1)]
  have hle_K : eLpNorm ((f - ofFiniteStepFunction p s hs : LeftSupportedLocallyLp p) : ℝ → ℂ) p
      (volume.restrict (K : Set ℝ)) ≤ ENNReal.ofReal (ε / 2) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict K.isCompact.measurableSet.nullMeasurableSet,
      eLpNorm_congr_ae hind_ae,
      eLpNorm_indicator_eq_eLpNorm_restrict
        (K.isCompact.measurableSet.inter isCompact_Icc.measurableSet).nullMeasurableSet]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans hfs_Icc
  calc (eLpNorm ((f - ofFiniteStepFunction p s hs : LeftSupportedLocallyLp p) : ℝ → ℂ) p
        (volume.restrict (K : Set ℝ))).toReal
      ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_K
    _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
    _ < ε := by linarith

/-- **Sequential density of step functions (`\label{Thm:stepdense}`)**: left-supported finite
step functions are sequentially dense in `LeftSupportedLocallyLp p` ($1 \le p < \infty$) with
respect to the strict inductive limit topology. -/
theorem exists_seq_isFiniteStepFunction_tendsto_leftSupportedLocallyLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : LeftSupportedLocallyLp p) :
    ∃ (a : ℝ) (s : ℕ → ℝ → ℂ) (hs : ∀ n, Distribution.IsFiniteStepFunction (s n)),
      (∀ n x, x < a → s n x = 0) ∧
      Tendsto (fun n ↦ ofFiniteStepFunction p (s n) (hs n)) atTop (𝓝 f) := by
  obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio
  have hex : ∀ n : ℕ, ∃ (sn : ℝ → ℂ) (hsn : Distribution.IsFiniteStepFunction sn),
      (∀ x < a, sn x = 0) ∧
      LeftSupportedLocallyLp.compactSeminorm p
        ⟨Icc (-(n : ℝ)) (n : ℝ), isCompact_Icc⟩ (f - ofFiniteStepFunction p sn hsn) <
          1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_isFiniteStepFunction_compactSeminorm_sub_lt p hp ha
      ⟨Icc (-(n : ℝ)) (n : ℝ), isCompact_Icc⟩ (by positivity)
  choose s hs hs_supp hs_lt using hex
  refine ⟨a, s, hs, hs_supp, LeftSupportedLocallyLp.tendsto_of_threshold p a (fun n ↦ ?_) ha ?_⟩
  · filter_upwards [ae_restrict_of_ae (coeFn_ofFiniteStepFunction p (s n) (hs n)),
      ae_restrict_of_forall_mem measurableSet_Iio (hs_supp n)] with x h1 h2
    exact h1.trans h2
  · rw [(LocallyLp.withSeminorms_compactSeminorm p).tendsto_nhds]; intro K ε hε
    obtain ⟨M₀, hM₀⟩ := K.isCompact.bddAbove; obtain ⟨m₀, hm₀⟩ := K.isCompact.bddBelow
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (max (-m₀) M₀) (1 / ε))
    rw [Filter.eventually_atTop]; refine ⟨N₁, fun n hn ↦ ?_⟩
    have hn_gt : max (max (-m₀) M₀) (1 / ε) < (n : ℝ) := hN₁.trans_le (by exact_mod_cast hn)
    have hK_sub : (K : Set ℝ) ⊆ Icc (-(n : ℝ)) (n : ℝ) := fun x hx ↦
      ⟨by have := (le_max_left (-m₀) M₀).trans (le_max_left _ (1 / ε)); linarith [hm₀ hx],
       (hM₀ hx).trans ((le_max_right (-m₀) M₀).trans ((le_max_left _ (1 / ε)).trans hn_gt.le))⟩
    have hsem_le : LocallyLp.compactSeminorm p K
          ((ofFiniteStepFunction p (s n) (hs n)).toLocallyLp - f.toLocallyLp) ≤
        LeftSupportedLocallyLp.compactSeminorm p
          ⟨Icc (-(n : ℝ)) (n : ℝ), isCompact_Icc⟩ (f - ofFiniteStepFunction p (s n) (hs n)) := by
      rw [← map_neg_eq_map (LocallyLp.compactSeminorm p K), neg_sub,
        LocallyLp.compactSeminorm_apply, LeftSupportedLocallyLp.compactSeminorm_apply]
      have hlt_top : eLpNorm ((f - ofFiniteStepFunction p (s n) (hs n)).toLocallyLp : ℝ → ℂ) p
          (volume.restrict (Icc (-(n : ℝ)) (n : ℝ))) < ⊤ :=
        ((f - ofFiniteStepFunction p (s n) (hs n)).toLocallyLp.2
          ⟨Icc (-(n : ℝ)) (n : ℝ), isCompact_Icc⟩).eLpNorm_lt_top
      exact ENNReal.toReal_mono hlt_top.ne
        (eLpNorm_mono_measure _ (Measure.restrict_mono hK_sub le_rfl))
    have hinv : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / ε < (n : ℝ) := (le_max_right _ _).trans_lt hn_gt
      have h2 := (div_lt_iff₀ hε).mp h1
      nlinarith
    exact hsem_le.trans_lt ((hs_lt n).trans hinv)

private theorem rlKernelMemLp (α : ℝ) (hα : 0 < α) (K : Compacts ℝ) :
    MemLp (rlKernel α) 1 (volume.restrict (K : Set ℝ)) :=
  memLp_one_iff_integrable.mpr ((locallyIntegrable_rlKernel hα).integrableOn_isCompact K.isCompact)

/-- Embed the Riemann--Liouville kernel `rlKernel α` ($\alpha > 0$) into
`LeftSupportedLocallyLp 1`. -/
def rlKernelLeftSupported (α : ℝ) (hα : 0 < α) : LeftSupportedLocallyLp 1 :=
  ⟨LocallyLp.ofMemLp (rlKernel α) (rlKernelMemLp α hα),
    ⟨0, by
      have h0 : ∀ x ∈ Iio (0 : ℝ), rlKernel α x = (0 : ℝ → ℂ) x := fun x hx ↦ by
        rw [rlKernel_def]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hx.le)
      filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp (rlKernel α) (rlKernelMemLp α hα)),
        ae_restrict_of_forall_mem measurableSet_Iio h0] with x h1 h2
      exact h1.trans h2⟩⟩

theorem coeFn_rlKernelLeftSupported (α : ℝ) (hα : 0 < α) :
    (rlKernelLeftSupported α hα : ℝ → ℂ) =ᵐ[volume] rlKernel α :=
  LocallyLp.coeFn_ofMemLp (rlKernel α) (rlKernelMemLp α hα)

/-- Convolution with a finite interval indicator $\chi_{(\alpha,\beta)}$ equals
$(S_\alpha - S_\beta) R_{h_1}$ on `LeftSupportedLocallyLp p`. -/
theorem convOpLocallyLp_indicator_Ioo (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β : ℝ} (hαβ : α < β) :
    convOpLocallyLp p (ofFiniteStepFunction 1 ((Ioo α β).indicator 1)
      (Distribution.IsFiniteStepFunction.indicator_Ioo hαβ)) =
      (shiftLocallyLp p α - shiftLocallyLp p β).comp
        (convOpLocallyLp p (rlKernelLeftSupported 1 zero_lt_one)) := by
  let h1 := rlKernelLeftSupported 1 zero_lt_one
  let chi := ofFiniteStepFunction 1 ((Ioo α β).indicator 1)
    (Distribution.IsFiniteStepFunction.indicator_Ioo hαβ)
  have hdist : toLeftSupportedDist 1 chi =
      Distribution.LeftSupported.shift α (toLeftSupportedDist 1 h1) -
        Distribution.LeftSupported.shift β (toLeftSupportedDist 1 h1) := by
    have hdiff_lp : chi = (shiftLocallyLp 1 α) h1 + (-1 : ℂ) • (shiftLocallyLp 1 β) h1 := by
      apply LeftSupportedLocallyLp.ext
      have hnot_b : ∀ᵐ x ∂volume, x ≠ β := compl_mem_ae_iff.mpr Real.volume_singleton
      filter_upwards [coeFn_ofFiniteStepFunction 1 _ _,
        LocallyLp.coeFn_add ((shiftLocallyLp 1 α) h1).toLocallyLp
          ((-1 : ℂ) • ((shiftLocallyLp 1 β) h1).toLocallyLp),
        coeFn_shiftLocallyLp 1 α h1,
        LocallyLp.coeFn_smul (-1 : ℂ) ((shiftLocallyLp 1 β) h1).toLocallyLp,
        coeFn_shiftLocallyLp 1 β h1,
        (measurePreserving_sub_right volume α).quasiMeasurePreserving.ae_eq_comp
          (coeFn_rlKernelLeftSupported 1 zero_lt_one),
        (measurePreserving_sub_right volume β).quasiMeasurePreserving.ae_eq_comp
          (coeFn_rlKernelLeftSupported 1 zero_lt_one), hnot_b]
        with x h_chi h_add h_sα h_neg h_sβ h_rα h_rβ hxb
      change (chi : ℝ → ℂ) x =
        (((shiftLocallyLp 1 α) h1).toLocallyLp + (-1 : ℂ) • ((shiftLocallyLp 1 β) h1).toLocallyLp :
          LocallyLp 1) x
      rw [h_chi, h_add, Pi.add_apply, h_sα, h_neg, Pi.smul_apply, smul_eq_mul, h_sβ]
      have hr1 : (h1 : ℝ → ℂ) (x - α) = rlKernel 1 (x - α) := h_rα
      have hr2 : (h1 : ℝ → ℂ) (x - β) = rlKernel 1 (x - β) := h_rβ
      rw [hr1, hr2, rlKernel_def, rlKernel_def]
      by_cases hxα : α < x
      · by_cases hxβ : x < β
        · rw [indicator_of_mem (mem_Ioo.mpr ⟨hxα, hxβ⟩)]
          simp [sub_pos.mpr hxα, not_lt.mpr (sub_nonpos.mpr hxβ.le)]
        · have hβx : β < x := lt_of_le_of_ne (not_lt.mp hxβ) (Ne.symm hxb)
          rw [indicator_of_notMem (fun h ↦ hxβ (mem_Ioo.mp h).2)]
          simp [sub_pos.mpr hxα, sub_pos.mpr hβx]
      · rw [indicator_of_notMem (fun h ↦ hxα (mem_Ioo.mp h).1)]
        simp [not_lt.mpr (sub_nonpos.mpr (not_lt.mp hxα)),
          not_lt.mpr (sub_nonpos.mpr ((not_lt.mp hxα).trans hαβ.le))]
    rw [hdiff_lp, toLeftSupportedDist_add, toLeftSupportedDist_smul,
      toLeftSupportedDist_shiftLocallyLp, toLeftSupportedDist_shiftLocallyLp, neg_one_smul,
      ← sub_eq_add_neg]
  apply ContinuousLinearMap.ext; intro f
  simp only [ContinuousLinearMap.comp_apply, sub_apply, convOpLocallyLp_apply]
  have hshift_comm : ∀ c : ℝ,
      toLeftSupportedDist p f * Distribution.LeftSupported.shift c (toLeftSupportedDist 1 h1) =
        Distribution.LeftSupported.shift c (toLeftSupportedDist p f) * toLeftSupportedDist 1 h1 :=
    fun c ↦ by
      rw [mul_comm, ← Distribution.LeftSupported.shift_mul, mul_comm,
        Distribution.LeftSupported.shift_mul]
  exact toLeftSupportedDist_injective p (by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ ((shiftLocallyLp p β) (convLocallyLp p f h1)),
      toLeftSupportedDist_add, toLeftSupportedDist_smul, toLeftSupportedDist_convLocallyLp,
      toLeftSupportedDist_shiftLocallyLp, toLeftSupportedDist_shiftLocallyLp,
      toLeftSupportedDist_convLocallyLp, hdist, Distribution.LeftSupported.shift_mul,
      Distribution.LeftSupported.shift_mul, neg_one_smul, ← sub_eq_add_neg, mul_sub,
      hshift_comm α, hshift_comm β])

/-! ### Convolution on $C^k(\mathbb{R})$ with Left-Bounded Support (Propositions 5.2 and 5.3) -/

private lemma norm_fourierConv_integrand_le_of_leftSupported {u : ℝ → ℂ} (hu : Continuous u)
    {a b x₀ R : ℝ} (ha : ∀ z < a, u z = 0) {g : LeftSupportedLocallyLp 1}
    (hb : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0) :
    ∃ M : ℝ, 0 ≤ M ∧
      Integrable ((Icc b (x₀ + R - a)).indicator (fun t : ℝ ↦ M * ‖(g : ℝ → ℂ) t‖)) volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.ball x₀ R,
        ‖u (x - t) * (g : ℝ → ℂ) t‖ ≤
          (Icc b (x₀ + R - a)).indicator (fun t : ℝ ↦ M * ‖(g : ℝ → ℂ) t‖) t := by
  let K₀ : Set ℝ := Icc (a - 2 * R) (x₀ + R - b)
  let M : ℝ := max (sSup ((fun z : ℝ ↦ ‖u z‖) '' K₀)) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hbdd : BddAbove ((fun z : ℝ ↦ ‖u z‖) '' K₀) :=
    (isCompact_Icc.image hu.norm).bddAbove
  have hint : Integrable ((Icc b (x₀ + R - a)).indicator (fun t : ℝ ↦ M * ‖(g : ℝ → ℂ) t‖))
      volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (((LocallyLp.locallyIntegrable 1 g.toLocallyLp).integrableOn_isCompact
        isCompact_Icc).norm.const_mul M)
  refine ⟨M, hM0, hint, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hb
  filter_upwards [hb] with t htb x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  by_cases htb_lt : t < b
  · rw [htb htb_lt, Pi.zero_apply, mul_zero, norm_zero]
    exact indicator_nonneg (fun y _ ↦ mul_nonneg hM0 (norm_nonneg _)) t
  · push Not at htb_lt
    by_cases htu : x₀ + R - a < t
    · have hxt : x - t < a := by linarith [hx.2]
      rw [ha (x - t) hxt, zero_mul, norm_zero]
      exact indicator_nonneg (fun y _ ↦ mul_nonneg hM0 (norm_nonneg _)) t
    · push Not at htu
      rw [indicator_of_mem (mem_Icc.mpr ⟨htb_lt, htu⟩), norm_mul]
      have hxtK : x - t ∈ K₀ := mem_Icc.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact mul_le_mul_of_nonneg_right
        ((le_csSup hbdd (mem_image_of_mem _ hxtK)).trans (le_max_left _ _)) (norm_nonneg _)

private lemma integrable_fourierConv_of_leftSupported {u : ℝ → ℂ} (hu : Continuous u)
    {a b : ℝ} (ha : ∀ z < a, u z = 0) {g : LeftSupportedLocallyLp 1}
    (hb : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0) (x : ℝ) :
    Integrable (fun t : ℝ ↦ u (x - t) * (g : ℝ → ℂ) t) volume := by
  obtain ⟨M, _, hint, hbound⟩ :=
    norm_fourierConv_integrand_le_of_leftSupported hu ha hb (x₀ := x) (R := 1)
  refine hint.mono' ?_ ?_
  · exact (hu.aestronglyMeasurable.comp_measurable (measurable_const.sub measurable_id)).mul
      (LocallyLp.locallyIntegrable 1 g.toLocallyLp).aestronglyMeasurable
  · filter_upwards [hbound] with t ht; exact ht x (Metric.mem_ball_self zero_lt_one)

private lemma continuous_fourierConv_of_leftSupported {u : ℝ → ℂ} (hu : Continuous u)
    {a b : ℝ} (ha : ∀ z < a, u z = 0) {g : LeftSupportedLocallyLp 1}
    (hb : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0) :
    Continuous (fourierConv u g) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨M, _, hint, hbound⟩ :=
    norm_fourierConv_integrand_le_of_leftSupported hu ha hb (x₀ := x₀) (R := 1)
  have heq : fourierConv u g = fun x : ℝ ↦ ∫ t : ℝ, u (x - t) * (g : ℝ → ℂ) t :=
    funext fun x ↦ fourierConv_apply u g x
  rw [heq]
  refine MeasureTheory.continuousAt_of_dominated
    (F := fun x t ↦ u (x - t) * (g : ℝ → ℂ) t)
    (bound := (Icc b (x₀ + 1 - a)).indicator (fun t : ℝ ↦ M * ‖(g : ℝ → ℂ) t‖))
    (Eventually.of_forall fun x ↦
      (hu.aestronglyMeasurable.comp_measurable (measurable_const.sub measurable_id)).mul
        (LocallyLp.locallyIntegrable 1 g.toLocallyLp).aestronglyMeasurable)
    ?_ hint (Eventually.of_forall fun t ↦ ?_)
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [hbound] with t ht; exact ht x hx
  · exact ((hu.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousAt

private lemma deriv_fourierConv_of_leftSupported {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    {a b : ℝ} (ha : ∀ z < a, u z = 0) {g : LeftSupportedLocallyLp 1}
    (hb : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0) :
    Differentiable ℝ (fourierConv u g) ∧ deriv (fourierConv u g) = fourierConv (deriv u) g := by
  have hu1 : ContDiff ℝ ((0 : ℕ) + 1 : WithTop ℕ∞) u := by simpa using hu
  have hdu_cont : Continuous (deriv u) := (contDiff_succ_iff_deriv.mp hu1).2.2.continuous
  have hdu_supp : ∀ z < a, deriv u z = 0 := fun z hz ↦ by
    have hev : u =ᶠ[𝓝 z] 0 := by
      filter_upwards [Iio_mem_nhds hz] with w hw; exact ha w hw
    rw [hev.deriv_eq]; simp
  have hdiff_at : ∀ x₀ : ℝ,
      HasDerivAt (fourierConv u g) (fourierConv (deriv u) g x₀) x₀ := fun x₀ ↦ by
    obtain ⟨M, _, hint, hbound⟩ :=
      norm_fourierConv_integrand_le_of_leftSupported hdu_cont hdu_supp hb (x₀ := x₀) (R := 1)
    have heq : fourierConv u g = fun x : ℝ ↦ ∫ t : ℝ, u (x - t) * (g : ℝ → ℂ) t :=
      funext fun x ↦ fourierConv_apply u g x
    rw [heq, fourierConv_apply]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x t ↦ u (x - t) * (g : ℝ → ℂ) t)
      (F' := fun x t ↦ deriv u (x - t) * (g : ℝ → ℂ) t)
      (bound := (Icc b (x₀ + 1 - a)).indicator (fun t : ℝ ↦ M * ‖(g : ℝ → ℂ) t‖))
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun _ ↦
        (hu.continuous.aestronglyMeasurable.comp_measurable
          (measurable_const.sub measurable_id)).mul
          (LocallyLp.locallyIntegrable 1 g.toLocallyLp).aestronglyMeasurable)
      (integrable_fourierConv_of_leftSupported hu.continuous ha hb x₀)
      ((hdu_cont.aestronglyMeasurable.comp_measurable (measurable_const.sub measurable_id)).mul
        (LocallyLp.locallyIntegrable 1 g.toLocallyLp).aestronglyMeasurable)
      hbound hint (Eventually.of_forall fun t x _ ↦ ?_)).2
    have h1 : HasDerivAt u (deriv u (x - t)) (x - t) :=
      (hu.differentiable one_ne_zero (x - t)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℝ ↦ u (z - t)) (deriv u (x - t)) x :=
      h1.comp_sub_const x t
    exact h2.mul_const ((g : ℝ → ℂ) t)
  exact ⟨fun x₀ ↦ (hdiff_at x₀).differentiableAt, funext fun x₀ ↦ (hdiff_at x₀).deriv⟩

private theorem contDiff_fourierConv_of_leftSupported (k : ℕ) {u : ℝ → ℂ} (hu : ContDiff ℝ k u)
    {a b : ℝ} (ha : ∀ z < a, u z = 0) {g : LeftSupportedLocallyLp 1}
    (hb : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0) :
    ContDiff ℝ k (fourierConv u g) := by
  induction k generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_fourierConv_of_leftSupported hu.continuous ha hb
  | succ k ih =>
    have hu' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) u := by
      convert hu using 2; norm_cast
    obtain ⟨_, hdu_cd⟩ := (contDiff_succ_iff_deriv.mp hu').2
    have hdu_supp : ∀ z < a, deriv u z = 0 := fun z hz ↦ by
      have hev : u =ᶠ[𝓝 z] 0 := by
        filter_upwards [Iio_mem_nhds hz] with w hw; exact ha w hw
      rw [hev.deriv_eq]; simp
    have hu1 : ContDiff ℝ 1 u := hu'.of_le (by norm_cast; omega)
    obtain ⟨hdiff, hderiv⟩ := deriv_fourierConv_of_leftSupported hu1 ha hb
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨hdiff, by simp, ?_⟩
    change ContDiff ℝ k (deriv (fourierConv u g))
    rw [hderiv]; exact ih hdu_cd hdu_supp

private theorem iteratedDeriv_fourierConv_of_leftSupported {k j : ℕ} (hjk : j ≤ k)
    {u : ℝ → ℂ} (hu : ContDiff ℝ k u) {a b : ℝ} (ha : ∀ z < a, u z = 0)
    {g : LeftSupportedLocallyLp 1} (hb : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0) :
    iteratedDeriv j (fourierConv u g) = fourierConv (iteratedDeriv j u) g := by
  induction j generalizing u k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hu' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) u := by
        convert hu using 2; norm_cast
      obtain ⟨_, hdu_cd⟩ := (contDiff_succ_iff_deriv.mp hu').2
      have hdu_supp : ∀ z < a, deriv u z = 0 := fun z hz ↦ by
        have hev : u =ᶠ[𝓝 z] 0 := by
          filter_upwards [Iio_mem_nhds hz] with w hw; exact ha w hw
        rw [hev.deriv_eq]; simp
      have hu1 : ContDiff ℝ 1 u := hu'.of_le (by norm_cast; omega)
      rw [iteratedDeriv_succ', (deriv_fourierConv_of_leftSupported hu1 ha hb).2,
        ih (Nat.le_of_succ_le_succ hjk) hdu_cd hdu_supp, ← iteratedDeriv_succ']

/-- Causal Fourier-type convolution `(f, g) ↦ f * g` on `LeftSupportedContDiff k ×
LeftSupportedLocallyLp 1`. -/
def convContDiff (k : ℕ) (f : LeftSupportedContDiff k) (g : LeftSupportedLocallyLp 1) :
    LeftSupportedContDiff k :=
  ⟨⟨fourierConv f g, by
      obtain ⟨a, ha⟩ := f.eq_zero_of_lt
      obtain ⟨b, hb⟩ := g.ae_eq_zero_Iio
      exact contDiff_fourierConv_of_leftSupported k f.contDiff ha hb⟩,
    by
      obtain ⟨a, ha⟩ := f.eq_zero_of_lt
      obtain ⟨b, hb⟩ := g.ae_eq_zero_Iio
      refine ⟨a + b, fun x hx ↦ ?_⟩
      change fourierConv f g x = 0
      rw [fourierConv_def]
      exact leftSupported_convolution_mul_complex_eq_zero_of_le
        (ae_restrict_of_forall_mem measurableSet_Iio ha) hb hx.le⟩

@[simp, grind =]
theorem convContDiff_apply (k : ℕ) (f : LeftSupportedContDiff k)
    (g : LeftSupportedLocallyLp 1) (x : ℝ) :
    convContDiff k f g x = fourierConv f g x := by rfl

/-- **Local $C^k$ convolution seminorm bound (`\label{Prop:continuity}`)**:
`q_K(f * g) ≤ (k + 1) * q_{[a, M-b]}(f) * q_{[b, M-a]}(g)` on `LeftSupportedContDiff k`. -/
theorem compactSeminorm_convContDiff_le (k : ℕ)
    {f : LeftSupportedContDiff k} {g : LeftSupportedLocallyLp 1} {a b M : ℝ}
    (ha : ∀ x < a, f x = 0) (hb : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0)
    (K : Compacts ℝ) (hKM : ∀ x ∈ (K : Set ℝ), x ≤ M) :
    LeftSupportedContDiff.compactSeminorm k K (convContDiff k f g) ≤
      ((k + 1 : ℕ) : ℝ) *
        LeftSupportedContDiff.compactSeminorm k ⟨Icc a (M - b), isCompact_Icc⟩ f *
        LeftSupportedLocallyLp.compactSeminorm 1 ⟨Icc b (M - a), isCompact_Icc⟩ g := by
  let K1 : Compacts ℝ := ⟨Icc a (M - b), isCompact_Icc⟩
  let K2 : Compacts ℝ := ⟨Icc b (M - a), isCompact_Icc⟩
  have hq1_nn : 0 ≤ ContDiffSpace.compactSeminorm k K1 f.toContDiffSpace := apply_nonneg _ _
  have hq2_nn : 0 ≤ LeftSupportedLocallyLp.compactSeminorm 1 K2 g := apply_nonneg _ _
  have hq2_eq : LeftSupportedLocallyLp.compactSeminorm 1 K2 g =
      ∫ t in Icc b (M - a), ‖(g : ℝ → ℂ) t‖ := by
    rw [LeftSupportedLocallyLp.compactSeminorm_def,
      LocallyLp.compactSeminorm_eq_rpow_integral 1 ENNReal.one_ne_top]
    simp [K2]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      sSup ((fun x : ℝ ↦ ‖iteratedDeriv j (convContDiff k f g) x‖) '' (K : Set ℝ)) ≤
        ContDiffSpace.compactSeminorm k K1 f.toContDiffSpace *
          LeftSupportedLocallyLp.compactSeminorm 1 K2 g := fun j hj ↦ by
    have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
    rcases (K : Set ℝ).eq_empty_or_nonempty with hK | hK
    · simp only [hK, image_empty, Real.sSup_empty]; exact mul_nonneg hq1_nn hq2_nn
    · refine csSup_le (hK.image _) ?_
      rintro _ ⟨x, hxK, rfl⟩
      dsimp only
      have hconv_eq : (convContDiff k f g : ℝ → ℂ) = fourierConv f g := by
        ext z; exact convContDiff_apply k f g z
      rw [hconv_eq, iteratedDeriv_fourierConv_of_leftSupported hjk f.contDiff ha hb,
        fourierConv_apply]
      have hpt : ∀ᵐ t ∂volume,
          ‖iteratedDeriv j f (x - t) * (g : ℝ → ℂ) t‖ ≤
            (Icc b (M - a)).indicator
              (fun t : ℝ ↦ ContDiffSpace.compactSeminorm k K1 f.toContDiffSpace *
                ‖(g : ℝ → ℂ) t‖) t := by
        have hb' := hb
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hb'
        filter_upwards [hb'] with t htb
        by_cases htb_lt : t < b
        · rw [htb htb_lt, Pi.zero_apply, mul_zero, norm_zero]
          exact indicator_nonneg (fun y _ ↦ mul_nonneg hq1_nn (norm_nonneg _)) t
        · push Not at htb_lt
          by_cases htu : M - a < t
          · have hxt : x - t < a := by linarith [hKM x hxK]
            have hder0 : iteratedDeriv j f (x - t) = 0 := by
              have hev : (f : ℝ → ℂ) =ᶠ[𝓝 (x - t)] 0 := by
                filter_upwards [Iio_mem_nhds hxt] with w hw; exact ha w hw
              rw [hev.iteratedDeriv_eq]; simp
            rw [hder0, zero_mul, norm_zero]
            exact indicator_nonneg (fun y _ ↦ mul_nonneg hq1_nn (norm_nonneg _)) t
          · push Not at htu
            rw [indicator_of_mem (mem_Icc.mpr ⟨htb_lt, htu⟩), norm_mul]
            by_cases hxa : a ≤ x - t
            · have hxtK1 : x - t ∈ (K1 : Set ℝ) := mem_Icc.mpr ⟨hxa, by linarith [hKM x hxK]⟩
              exact mul_le_mul_of_nonneg_right
                (ContDiffSpace.norm_iteratedDeriv_le_compactSeminorm K1 f.toContDiffSpace hjk hxtK1)
                (norm_nonneg _)
            · push Not at hxa
              have hder0 : iteratedDeriv j f (x - t) = 0 := by
                have hev : (f : ℝ → ℂ) =ᶠ[𝓝 (x - t)] 0 := by
                  filter_upwards [Iio_mem_nhds hxa] with w hw; exact ha w hw
                rw [hev.iteratedDeriv_eq]; simp
              rw [hder0, norm_zero, zero_mul]
              exact mul_nonneg hq1_nn (norm_nonneg _)
      have hint_bound : Integrable ((Icc b (M - a)).indicator
          (fun t : ℝ ↦ ContDiffSpace.compactSeminorm k K1 f.toContDiffSpace *
            ‖(g : ℝ → ℂ) t‖)) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr
          (((LocallyLp.locallyIntegrable 1 g.toLocallyLp).integrableOn_isCompact
            isCompact_Icc).norm.const_mul _)
      calc ‖∫ t : ℝ, iteratedDeriv j f (x - t) * (g : ℝ → ℂ) t‖
          ≤ ∫ t : ℝ, ‖iteratedDeriv j f (x - t) * (g : ℝ → ℂ) t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (Icc b (M - a)).indicator
              (fun t : ℝ ↦ ContDiffSpace.compactSeminorm k K1 f.toContDiffSpace *
                ‖(g : ℝ → ℂ) t‖) t :=
            integral_mono_ae
              ((integrable_fourierConv_of_leftSupported
                (f.contDiff.continuous_iteratedDeriv j (by exact_mod_cast hjk))
                (fun z hz ↦ by
                  have hev : (f : ℝ → ℂ) =ᶠ[𝓝 z] 0 := by
                    filter_upwards [Iio_mem_nhds hz] with w hw; exact ha w hw
                  rw [hev.iteratedDeriv_eq]; simp) hb x).norm) hint_bound hpt
        _ = ContDiffSpace.compactSeminorm k K1 f.toContDiffSpace *
              LeftSupportedLocallyLp.compactSeminorm 1 K2 g := by
            rw [integral_indicator measurableSet_Icc, integral_const_mul, hq2_eq]
  rw [LeftSupportedContDiff.compactSeminorm_apply]
  change ∑ j ∈ Finset.range (k + 1),
      sSup ((fun x : ℝ ↦ ‖iteratedDeriv j (convContDiff k f g) x‖) '' (K : Set ℝ)) ≤ _
  calc ∑ j ∈ Finset.range (k + 1),
        sSup ((fun x : ℝ ↦ ‖iteratedDeriv j (convContDiff k f g) x‖) '' (K : Set ℝ))
      ≤ ∑ _j ∈ Finset.range (k + 1),
          ContDiffSpace.compactSeminorm k K1 f.toContDiffSpace *
            LeftSupportedLocallyLp.compactSeminorm 1 K2 g := Finset.sum_le_sum hterm
    _ = ((k + 1 : ℕ) : ℝ) * LeftSupportedContDiff.compactSeminorm k K1 f *
          LeftSupportedLocallyLp.compactSeminorm 1 K2 g := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← LeftSupportedContDiff.compactSeminorm_def, mul_assoc]

/-- Injectivity of the canonical embedding
`LeftSupportedContDiff k →L[ℂ] LeftSupportedLocallyLp 1`. -/
theorem toLeftSupportedLocallyLp_injective (k : ℕ) :
    Function.Injective (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1) := by
  intro f₁ f₂ h
  have hae : ((LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f₁ : LeftSupportedLocallyLp 1) :
      ℝ → ℂ) =ᵐ[volume]
      (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f₂ : LeftSupportedLocallyLp 1) := by
    rw [h]
  have h1 := LeftSupportedContDiff.coeFn_toLeftSupportedLocallyLp k 1 f₁
  have h2 := LeftSupportedContDiff.coeFn_toLeftSupportedLocallyLp k 1 f₂
  have hae' : (f₁ : ℝ → ℂ) =ᵐ[volume] (f₂ : ℝ → ℂ) := by
    filter_upwards [h1, h2, hae] with x hx1 hx2 hx3
    exact hx1.symm.trans (hx3.trans hx2)
  exact LeftSupportedContDiff.ext fun x ↦
    congrFun ((f₁.contDiff.continuous.ae_eq_iff_eq volume f₂.contDiff.continuous).mp hae') x

/-- Compatibility of `toLeftSupportedLocallyLp k 1` with causal convolution. -/
theorem toLeftSupportedLocallyLp_convContDiff (k : ℕ)
    (f : LeftSupportedContDiff k) (g : LeftSupportedLocallyLp 1) :
    LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 (convContDiff k f g) =
      convLocallyLp 1 (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f) g := by
  apply LeftSupportedLocallyLp.ext
  have h1 := LeftSupportedContDiff.coeFn_toLeftSupportedLocallyLp k 1 (convContDiff k f g)
  have h2 := LeftSupportedContDiff.coeFn_toLeftSupportedLocallyLp k 1 f
  have h3 : fourierConv f g =ᵐ[volume]
      fourierConv (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f) g := by
    have hcongr : ∀ x : ℝ, (fun t : ℝ ↦ f (x - t) * (g : ℝ → ℂ) t) =ᵐ[volume]
        fun t : ℝ ↦ (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f : ℝ → ℂ) (x - t) *
          (g : ℝ → ℂ) t := fun x ↦ by
      filter_upwards
        [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp h2]
        with t ht
      have ht' : (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f : ℝ → ℂ) (x - t) =
          f (x - t) := ht
      exact congrArg (· * (g : ℝ → ℂ) t) ht'.symm
    exact Eventually.of_forall fun x ↦ by
      rw [fourierConv_apply, fourierConv_apply]; exact integral_congr_ae (hcongr x)
  filter_upwards
    [h1, coeFn_convLocallyLp 1 (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f) g, h3]
    with x hx1 hx2 hx3
  exact hx1.trans (hx3.trans hx2.symm)

/-- Compatibility of `toLeftSupportedLocallyLp k 1` with translation operators. -/
theorem toLeftSupportedLocallyLp_shiftContDiff (k : ℕ) (τ : ℝ)
    (f : LeftSupportedContDiff k) :
    LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 (shiftContDiff k τ f) =
      shiftLocallyLp 1 τ (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f) := by
  apply LeftSupportedLocallyLp.ext
  have h1 := LeftSupportedContDiff.coeFn_toLeftSupportedLocallyLp k 1 (shiftContDiff k τ f)
  have h2 := LeftSupportedContDiff.coeFn_toLeftSupportedLocallyLp k 1 f
  have h3 := (measurePreserving_sub_right volume τ).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards
    [h1, coeFn_shiftLocallyLp 1 τ (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f), h3]
    with x hx1 hx2 hx3
  have hx1' :
      (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 (shiftContDiff k τ f) : ℝ → ℂ) x =
        shiftContDiff k τ f x := hx1
  have hx3' : (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f : ℝ → ℂ) (x - τ) =
      f (x - τ) := hx3
  exact hx1'.trans ((shiftContDiff_apply k τ f x).trans (hx3'.symm.trans hx2.symm))

end Papers.arxiv_2608_00021

end
