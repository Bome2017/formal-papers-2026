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

public import Papers.arxiv_2608_00021.DistributionUniqueness
public import Papers.arxiv_2608_00021.LeftSupportedUniqueness

import PaperLib.Analysis.Convolution.Titchmarsh.Complex

/-!
# Convolution Operators and Commutation on Left-Supported Spaces

This module formalizes separate continuity and injectivity of convolution on $C^k_+(\mathbb{R})$
(`\label{Prop:continuity}`, `\label{Prop:E_integral_domain}`) and commutation with convolution
operators (`\label{Thm:commutingRg}`) from *Unique axiomatisation of fractional integral operators
on the real line* by Ceren Özden and Arran Fernandez (`arXiv:2608.00021v1`) inside
`Papers.«arxiv-2608.00021»` under standard Lean axioms:

1. **Continuity & injectivity on $C^k_+(\mathbb{R})$ (`\label{Prop:continuity}`,
   `\label{Prop:E_integral_domain}`)**: `convOpContDiff`, `convOpContDiffCLM`,
   `causalMollifierContDiff`, `causalMollifierContDiff_apply`, `convContDiff_eq_zero_iff`,
   `convOpContDiff_injective`, and `convOpContDiffCLM_injective`.
2. **Commutation with all convolution operators (`\label{Thm:commutingRg}`)**:
   `commute_convOpLocallyLp_of_commute_shift_and_one` and
   `commute_convOpContDiff_of_commute_shift_and_one`.

## Source correspondence

- `arXiv:2608.00021v1`, Section 5 (`\label{Sec:Lploc}`):
  - `\label{Prop:continuity}`: `convOpContDiff`, `convOpContDiffCLM`
  - `\label{Prop:E_integral_domain}`: `convContDiff_eq_zero_iff`, `convOpContDiff_injective`,
    `convOpContDiffCLM_injective`
  - `\label{Thm:commutingRg}`: `commute_convOpLocallyLp_of_commute_shift_and_one`,
    `commute_convOpContDiff_of_commute_shift_and_one`

## Formalization notes

- See `README.md#formalization-notes` (Erratum 1 on `\label{Prop:continuity}`: continuity on
  `LeftSupportedContDiff k` holds in the strict inductive limit LF topology; explicit
  counterexamples for the `{q_K}`-subspace topology are in `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open Bornology ContinuousLinearMap Distribution Filter Function MeasureTheory Set
  TopologicalSpace
open scoped CompactConvergenceCLM ComplexOrder ContDiff Convolution Distributions ENNReal NNReal
  Pointwise Topology Uniformity

/-! ### Continuity and Injectivity of Convolution on $C^k_+(\mathbb{R})$ -/

private theorem exists_finset_compactSeminorm_le_of_isInductiveSeminorm_contDiff
    (k : ℕ) (q : Seminorm ℂ (LeftSupportedContDiff k))
    (hq : LeftSupportedContDiff.IsInductiveSeminorm k q) (a : ℝ) :
    ∃ (s : Finset (Compacts ℝ)) (C : ℝ), 0 ≤ C ∧
      ∀ f : LeftSupportedContDiff k, (∀ x < a, f x = 0) →
        q f ≤ C * (s.sup (LeftSupportedContDiff.compactSeminorm k)) f := by
  let subOut := {h : LeftSupportedContDiff k // ∀ x < a, h x = 0}
  let tOut : TopologicalSpace subOut :=
    TopologicalSpace.induced (fun h : subOut ↦ h.1.toContDiffSpace) inferInstance
  let z0 : subOut := ⟨0, fun _ _ ↦ rfl⟩
  have hqa := (LeftSupportedContDiff.isInductiveSeminorm_def k q).mp hq a
  have hnhds : {h : subOut | q h.1 < 1} ∈ @nhds subOut tOut z0 :=
    (hqa.tendsto z0).eventually (gt_mem_nhds (by simp [z0]))
  rw [nhds_induced] at hnhds; obtain ⟨W, hW, hWsub⟩ := hnhds
  obtain ⟨V, hV, hVsub⟩ :=
    (WithSeminorms.hasBasis (ContDiffSpace.withSeminorms_compactSeminorm k)).mem_iff.mp hW
  obtain ⟨s, δ, hδ, rfl⟩ := (SeminormFamily.basisSets_iff (ContDiffSpace.compactSeminorm k)).mp hV
  refine ⟨s, 2 / δ, by positivity, fun f hf ↦ ?_⟩
  let N := (s.sup (LeftSupportedContDiff.compactSeminorm k)) f
  have hN_nn : 0 ≤ N := apply_nonneg _ f
  have hstep : ∀ η : ℝ, 0 < η → q f ≤ (2 / δ) * (N + η) := fun η hη ↦ by
    let c : ℂ := ((δ / (2 * (N + η)) : ℝ) : ℂ)
    have hc_pos : 0 < δ / (2 * (N + η)) := by positivity
    have hcf_mem : ∀ x < a, (c • f) x = 0 := fun x hx ↦ by
      rw [LeftSupportedContDiff.smul_apply, hf x hx, mul_zero]
    have hsup_eq :
        (s.sup (ContDiffSpace.compactSeminorm k)) (c • f).toContDiffSpace = ‖c‖ * N := by
      rw [LeftSupportedContDiff.toContDiffSpace_smul, map_smul_eq_mul]; dsimp only [N]; congr 1
      exact le_antisymm
        (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun K hK ↦ by
          rw [← LeftSupportedContDiff.compactSeminorm_def k K f]
          exact Seminorm.le_def.mp
            (Finset.le_sup (f := LeftSupportedContDiff.compactSeminorm k) hK) f)
        (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun K hK ↦ by
          rw [LeftSupportedContDiff.compactSeminorm_def k K f]
          exact Seminorm.le_def.mp (Finset.le_sup (f := ContDiffSpace.compactSeminorm k) hK)
            f.toContDiffSpace)
    have hlt : (c • f).toContDiffSpace ∈ (s.sup (ContDiffSpace.compactSeminorm k)).ball 0 δ := by
      rw [Seminorm.mem_ball_zero, hsup_eq, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      calc (δ / (2 * (N + η))) * N ≤ (δ / (2 * (N + η))) * (N + η) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        _ = δ / 2 := by field_simp [show N + η ≠ 0 by linarith]
        _ < δ := by linarith
    have hqcf : q (c • f) < 1 := @hWsub ⟨c • f, hcf_mem⟩ (hVsub hlt)
    rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hqcf
    calc q f = (2 * (N + η) / δ) * ((δ / (2 * (N + η))) * q f) := by
          field_simp [hδ.ne', show N + η ≠ 0 by linarith]
      _ ≤ (2 * (N + η) / δ) * 1 := mul_le_mul_of_nonneg_left hqcf.le (by positivity)
      _ = (2 / δ) * (N + η) := by ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := hstep (ε / (2 / δ)) (div_pos hε (by positivity))
  have h2 : (2 / δ) * (N + ε / (2 / δ)) = (2 / δ) * N + ε := by field_simp [hδ.ne']
  linarith

private theorem exists_threshold_of_isVonNBounded_contDiff (k : ℕ)
    {B : Set (LeftSupportedContDiff k)} (hB : IsVonNBounded ℂ B) :
    ∃ a : ℝ, ∀ f ∈ B, ∀ x < a, f x = 0 := by
  obtain ⟨a, ha⟩ := LeftSupportedLocallyLp.exists_threshold_of_isVonNBounded 1
    (hB.image (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1))
  refine ⟨a, fun f hfB x hx ↦ ?_⟩
  have hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
    have h1 := LeftSupportedContDiff.coeFn_toLeftSupportedLocallyLp k 1 f
    filter_upwards [ae_restrict_of_ae h1, ha _ (mem_image_of_mem _ hfB)] with z hz1 hz2
    exact hz1.symm.trans hz2
  by_contra hne
  have hopen : IsOpen {z : ℝ | z ∈ Iio a ∧ f z ≠ 0} :=
    isOpen_Iio.inter (isOpen_ne_fun f.contDiff.continuous continuous_const)
  have hv_ne : volume {z : ℝ | z ∈ Iio a ∧ f z ≠ 0} ≠ 0 :=
    hopen.measure_ne_zero volume ⟨x, hx, hne⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hae
  exact hv_ne (measure_mono_null
    (fun z hz ↦ by
      simp only [mem_ofPred_eq, Pi.zero_apply, Classical.not_imp] at hz ⊢
      exact ⟨hz.1, hz.2⟩)
    (ae_iff.mp hae))

private def convOpContDiffLM (k : ℕ) (g : LeftSupportedLocallyLp 1) :
    LeftSupportedContDiff k →ₗ[ℂ] LeftSupportedContDiff k where
  toFun f := convContDiff k f g
  map_add' f₁ f₂ := toLeftSupportedLocallyLp_injective k (by
    simp only [toLeftSupportedLocallyLp_convContDiff, map_add]
    exact toLeftSupportedDist_injective 1 (by
      simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_add, add_mul]))
  map_smul' c f := toLeftSupportedLocallyLp_injective k (by
    simp only [RingHom.id_apply, toLeftSupportedLocallyLp_convContDiff, map_smul]
    exact toLeftSupportedDist_injective 1 (by
      simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_smul, smul_mul_assoc]))

/-- **Separate continuity (`\label{Prop:continuity}`)**: continuous convolution operator
`R_g : f ↦ f * g` on `LeftSupportedContDiff k`. -/
def convOpContDiff (k : ℕ) (g : LeftSupportedLocallyLp 1) :
    LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k where
  toLinearMap := convOpContDiffLM k g
  cont := LeftSupportedContDiff.continuous_linearMap_of_stagewise k (convOpContDiffLM k g)
    fun a ↦ by
      let subIn := {f : LeftSupportedContDiff k // ∀ x < a, f x = 0}
      let tIn : TopologicalSpace subIn :=
        TopologicalSpace.induced (fun f : subIn ↦ f.1.toContDiffSpace) inferInstance
      rw [continuous_iff_continuousAt]; intro f₀
      change Tendsto (fun f : subIn ↦ convContDiff k f.1 g) (@nhds subIn tIn f₀)
        (𝓝 (convContDiff k f₀.1 g))
      obtain ⟨b, hb⟩ := g.ae_eq_zero_Iio
      rw [(LeftSupportedContDiff.withSeminorms k).tendsto_nhds]; intro q ε hε
      obtain ⟨s, C, hC0, hq_le⟩ :=
        exists_finset_compactSeminorm_le_of_isInductiveSeminorm_contDiff k q.1 q.2 (a + b)
      have hK_bound : ∀ K : Compacts ℝ, ∃ (K' : Compacts ℝ) (Cg : ℝ), 0 ≤ Cg ∧
          ∀ f : LeftSupportedContDiff k, (∀ x < a, f x = 0) →
            LeftSupportedContDiff.compactSeminorm k K (convContDiff k f g) ≤
              Cg * LeftSupportedContDiff.compactSeminorm k K' f := fun K ↦ by
        obtain ⟨M₀, hM₀⟩ := K.isCompact.bddAbove; let M := max (a + b) M₀
        refine ⟨⟨Icc a (M - b), isCompact_Icc⟩,
          ((k + 1 : ℕ) : ℝ) *
            LeftSupportedLocallyLp.compactSeminorm 1 ⟨Icc b (M - a), isCompact_Icc⟩ g,
          by positivity, fun f hf ↦ ?_⟩
        exact (compactSeminorm_convContDiff_le k hf hb K
          (fun x hx ↦ (hM₀ hx).trans (le_max_right _ _))).trans_eq (by ring)
      choose K' Cg hCg0 hK_le using hK_bound
      let Ctot : ℝ := C * (∑ K ∈ s, Cg K) + 1
      have hCtot : 0 < Ctot := by
        have h0 : 0 ≤ C * (∑ K ∈ s, Cg K) :=
          mul_nonneg hC0 (Finset.sum_nonneg fun K _ ↦ hCg0 K)
        linarith
      let semIn : ContDiffSpace k → ℝ :=
        fun u ↦ ∑ K ∈ s, ContDiffSpace.compactSeminorm k (K' K) u
      have hopen : {u : ContDiffSpace k | semIn (u - f₀.1.toContDiffSpace) < ε / Ctot} ∈
          𝓝 f₀.1.toContDiffSpace := by
        have hcont : Continuous (fun u : ContDiffSpace k ↦ semIn (u - f₀.1.toContDiffSpace)) :=
          continuous_finsetSum s fun K _ ↦
            ((ContDiffSpace.withSeminorms_compactSeminorm k).continuous_seminorm (K' K)).comp
              (continuous_id.sub continuous_const)
        have h0 : semIn (f₀.1.toContDiffSpace - f₀.1.toContDiffSpace) = 0 := by
          dsimp only [semIn]; rw [sub_self]
          exact Finset.sum_eq_zero fun K _ ↦ map_zero (ContDiffSpace.compactSeminorm k (K' K))
        exact (hcont.tendsto f₀.1.toContDiffSpace).eventually
          (gt_mem_nhds (by rw [h0]; exact div_pos hε hCtot))
      rw [nhds_induced]; refine ⟨_, hopen, fun f hf ↦ ?_⟩
      simp only [mem_preimage, mem_ofPred_eq, LeftSupportedContDiff.inductiveSeminormFamily_apply]
        at hf ⊢
      have hdiff_mem : ∀ x < a, (f.1 - f₀.1) x = 0 := fun x hx ↦ by
        simp [f.2 x hx, f₀.2 x hx]
      have hae_diff : ∀ x < a + b, convContDiff k (f.1 - f₀.1) g x = 0 := fun x hx ↦ by
        rw [convContDiff_apply, fourierConv_def]
        exact leftSupported_convolution_mul_complex_eq_zero_of_le
          (ae_restrict_of_forall_mem measurableSet_Iio hdiff_mem) hb hx.le
      have hsup_le : (s.sup (LeftSupportedContDiff.compactSeminorm k))
            (convContDiff k (f.1 - f₀.1) g) ≤
          ∑ K ∈ s, LeftSupportedContDiff.compactSeminorm k K (convContDiff k (f.1 - f₀.1) g) :=
        Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
          fun K hK ↦ Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) hK
      have hsum_le : (∑ K ∈ s, LeftSupportedContDiff.compactSeminorm k K
            (convContDiff k (f.1 - f₀.1) g)) ≤
          (∑ K ∈ s, Cg K) * semIn (f.1.toContDiffSpace - f₀.1.toContDiffSpace) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun K hK ↦ (hK_le K (f.1 - f₀.1) hdiff_mem).trans ?_
        rw [LeftSupportedContDiff.compactSeminorm_def, LeftSupportedContDiff.toContDiffSpace_sub]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun K ↦ ContDiffSpace.compactSeminorm k (K' K)
            (f.1.toContDiffSpace - f₀.1.toContDiffSpace))
          (fun _ _ ↦ apply_nonneg _ _) hK) (hCg0 K)
      rw [show convContDiff k f.1 g - convContDiff k f₀.1 g = convContDiff k (f.1 - f₀.1) g from
        (map_sub (convOpContDiffLM k g) f.1 f₀.1).symm]
      calc q.1 (convContDiff k (f.1 - f₀.1) g)
          ≤ C * (s.sup (LeftSupportedContDiff.compactSeminorm k))
              (convContDiff k (f.1 - f₀.1) g) := hq_le _ hae_diff
        _ ≤ C * ((∑ K ∈ s, Cg K) * semIn (f.1.toContDiffSpace - f₀.1.toContDiffSpace)) :=
            mul_le_mul_of_nonneg_left (hsup_le.trans hsum_le) hC0
        _ ≤ Ctot * semIn (f.1.toContDiffSpace - f₀.1.toContDiffSpace) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith)
              (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
        _ < Ctot * (ε / Ctot) := mul_lt_mul_of_pos_left hf hCtot
        _ = ε := mul_div_cancel₀ _ hCtot.ne'

@[simp, grind =]
theorem convOpContDiff_apply (k : ℕ) (g : LeftSupportedLocallyLp 1)
    (f : LeftSupportedContDiff k) :
    convOpContDiff k g f = convContDiff k f g := by rfl

theorem convOpContDiff_add (k : ℕ) (g₁ g₂ : LeftSupportedLocallyLp 1) :
    convOpContDiff k (g₁ + g₂) = convOpContDiff k g₁ + convOpContDiff k g₂ := by
  apply ContinuousLinearMap.ext; intro f
  exact toLeftSupportedLocallyLp_injective k (by
    rw [add_apply, convOpContDiff_apply, convOpContDiff_apply,
      convOpContDiff_apply, map_add, toLeftSupportedLocallyLp_convContDiff,
      toLeftSupportedLocallyLp_convContDiff, toLeftSupportedLocallyLp_convContDiff]
    exact toLeftSupportedDist_injective 1 (by
      simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_add, mul_add]))

theorem convOpContDiff_smul (k : ℕ) (c : ℂ) (g : LeftSupportedLocallyLp 1) :
    convOpContDiff k (c • g) = c • convOpContDiff k g := by
  apply ContinuousLinearMap.ext; intro f
  exact toLeftSupportedLocallyLp_injective k (by
    simp only [smul_apply, map_smul, convOpContDiff_apply,
      toLeftSupportedLocallyLp_convContDiff]
    exact toLeftSupportedDist_injective 1 (by
      simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_smul, mul_smul_comm]))

theorem convOpContDiff_comp (k : ℕ) (g₁ g₂ : LeftSupportedLocallyLp 1) :
    (convOpContDiff k g₁).comp (convOpContDiff k g₂) =
      convOpContDiff k (convLocallyLp 1 g₁ g₂) := by
  apply ContinuousLinearMap.ext; intro f
  exact toLeftSupportedLocallyLp_injective k (by
    simp only [ContinuousLinearMap.comp_apply, convOpContDiff_apply,
      toLeftSupportedLocallyLp_convContDiff]
    exact toLeftSupportedDist_injective 1 (by simp only [toLeftSupportedDist_convLocallyLp]; ring))

theorem commute_convOpContDiff_shiftContDiff (k : ℕ) (g : LeftSupportedLocallyLp 1) (τ : ℝ) :
    (convOpContDiff k g).comp (shiftContDiff k τ) =
      (shiftContDiff k τ).comp (convOpContDiff k g) := by
  apply ContinuousLinearMap.ext; intro f
  exact toLeftSupportedLocallyLp_injective k (by
    simp only [ContinuousLinearMap.comp_apply, convOpContDiff_apply,
      toLeftSupportedLocallyLp_convContDiff, toLeftSupportedLocallyLp_shiftContDiff]
    exact toLeftSupportedDist_injective 1 (by
      simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_shiftLocallyLp,
        LeftSupported.shift_mul]))

private def convOpContDiffCLMLM (k : ℕ) :
    LeftSupportedLocallyLp 1 →ₗ[ℂ] (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) where
  toFun := convOpContDiff k
  map_add' := convOpContDiff_add k
  map_smul' c g := convOpContDiff_smul k c g

/-- **Separate continuity (`\label{Prop:continuity}`)**: continuity of the kernel map
`g ↦ R_g` from `LeftSupportedLocallyLp 1` into
`LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k`. -/
def convOpContDiffCLM (k : ℕ) :
    LeftSupportedLocallyLp 1 →L[ℂ] (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) where
  toLinearMap := convOpContDiffCLMLM k
  cont := by
    have : PolynormableSpace ℂ (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) :=
      polynormableSpace_clm
    exact LeftSupportedLocallyLp.continuous_linearMap_of_stagewise 1 (convOpContDiffCLMLM k)
      fun b ↦ by
        classical
        let subG := {g : LeftSupportedLocallyLp 1 // (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0}
        let tG : TopologicalSpace subG :=
          TopologicalSpace.induced (fun g : subG ↦ g.1.toLocallyLp) inferInstance
        rw [continuous_iff_continuousAt]; intro g₀
        change Tendsto (fun g : subG ↦ convOpContDiff k g.1) (@nhds subG tG g₀)
          (𝓝 (convOpContDiff k g₀.1))
        rw [← tendsto_sub_nhds_zero_iff, (ContinuousLinearMap.hasBasis_nhds_zero).tendsto_right_iff]
        rintro ⟨B, V⟩ ⟨hB, hV⟩
        obtain ⟨a, ha⟩ := exists_threshold_of_isVonNBounded_contDiff k hB
        obtain ⟨W, hW, hWsub⟩ := ((LeftSupportedContDiff.withSeminorms k).hasBasis).mem_iff.mp hV
        obtain ⟨s, ε, hε, rfl⟩ :=
          (SeminormFamily.basisSets_iff (LeftSupportedContDiff.inductiveSeminormFamily k)).mp hW
        have hK_unif : ∀ K : Compacts ℝ, ∃ (K2 : Compacts ℝ) (Cf : ℝ), 0 ≤ Cf ∧
            ∀ (f : LeftSupportedContDiff k) (h : LeftSupportedLocallyLp 1), f ∈ B →
              (h : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0 →
              LeftSupportedContDiff.compactSeminorm k K (convContDiff k f h) ≤
                Cf * LeftSupportedLocallyLp.compactSeminorm 1 K2 h := fun K ↦ by
          obtain ⟨M₀, hM₀⟩ := K.isCompact.bddAbove; let M := max (a + b) M₀
          let K1 : Compacts ℝ := ⟨Icc a (M - b), isCompact_Icc⟩
          obtain ⟨Cf, -, hCf⟩ :=
            ((LeftSupportedContDiff.withSeminorms k).isVonNBounded_iff_seminorm_bounded.mp hB)
              ⟨LeftSupportedContDiff.compactSeminorm k K1,
                LeftSupportedContDiff.isInductiveSeminorm_compactSeminorm k K1⟩
          simp only [LeftSupportedContDiff.inductiveSeminormFamily_apply] at hCf
          refine ⟨⟨Icc b (M - a), isCompact_Icc⟩, ((k + 1 : ℕ) : ℝ) * max Cf 0,
            by positivity, fun f h hfB hh ↦ ?_⟩
          have h1 := compactSeminorm_convContDiff_le k (M := M) (ha f hfB) hh K
            (fun x hx ↦ (hM₀ hx).trans (le_max_right (a + b : ℝ) M₀))
          exact h1.trans (by
            rw [mul_assoc, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right ((hCf f hfB).le.trans (le_max_left Cf 0))
              (apply_nonneg
                (LeftSupportedLocallyLp.compactSeminorm 1 ⟨Icc b (M - a), isCompact_Icc⟩) h))
        choose K2 Cf hCf0 hK_unif using hK_unif
        have hr_bound : ∀ r ∈ s, ∃ (sr : Finset (Compacts ℝ)) (Cr : ℝ), 0 ≤ Cr ∧
            ∀ (f : LeftSupportedContDiff k) (h : LeftSupportedLocallyLp 1), f ∈ B →
              (h : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0 →
              r.1 (convContDiff k f h) ≤
                Cr * ∑ K ∈ sr, LeftSupportedLocallyLp.compactSeminorm 1 (K2 K) h := fun r _ ↦ by
          obtain ⟨sr, C0, hC0, hle⟩ :=
            exists_finset_compactSeminorm_le_of_isInductiveSeminorm_contDiff k r.1 r.2 (a + b)
          refine ⟨sr, C0 * (∑ K ∈ sr, Cf K), mul_nonneg hC0 (Finset.sum_nonneg fun K _ ↦ hCf0 K),
            fun f h hfB hh ↦ ?_⟩
          have hae : ∀ x < a + b, convContDiff k f h x = 0 := fun x hx ↦ by
            rw [convContDiff_apply, fourierConv_def]
            exact leftSupported_convolution_mul_complex_eq_zero_of_le
              (ae_restrict_of_forall_mem measurableSet_Iio (ha f hfB)) hh hx.le
          calc r.1 (convContDiff k f h)
              ≤ C0 * (sr.sup (LeftSupportedContDiff.compactSeminorm k)) (convContDiff k f h) :=
                hle _ hae
            _ ≤ C0 * ∑ K ∈ sr, LeftSupportedContDiff.compactSeminorm k K (convContDiff k f h) :=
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
        have hsub_eq : (convOpContDiff k g.1 - convOpContDiff k g₀.1) f =
            convContDiff k f (g.1 - g₀.1) := by
          rw [sub_apply, convOpContDiff_apply, convOpContDiff_apply]
          exact toLeftSupportedLocallyLp_injective k (by
            simp only [map_sub, toLeftSupportedLocallyLp_convContDiff]
            exact toLeftSupportedDist_injective 1 (by
              simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_add,
                sub_eq_add_neg, ← neg_one_smul ℂ g₀.1,
                ← neg_one_smul ℂ (convLocallyLp 1
                  (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f) g₀.1),
                toLeftSupportedDist_smul]
              rw [← mul_smul_comm, ← mul_add]))
        rw [hsub_eq]; simp only [id_eq, Seminorm.mem_ball_zero]
        have hdiff : ((g.1 - g₀.1 : LeftSupportedLocallyLp 1) : ℝ → ℂ) =ᵐ[
            volume.restrict (Iio b)] 0 := by
          have hneg : ((-g₀.1 : LeftSupportedLocallyLp 1) : ℝ → ℂ) =ᵐ[
              volume.restrict (Iio b)] 0 := by
            have h1 := LeftSupportedLocallyLp.ae_zero_smul (-1 : ℂ) g₀.2
            simpa [neg_one_smul] using h1
          simpa [sub_eq_add_neg, min_self] using LeftSupportedLocallyLp.ae_zero_add g.2 hneg
        have hsup : (s.sup (LeftSupportedContDiff.inductiveSeminormFamily k))
              (convContDiff k f (g.1 - g₀.1)) ≤
            ∑ r ∈ s.attach, r.1.1 (convContDiff k f (g.1 - g₀.1)) := by
          rw [LeftSupportedContDiff.inductiveSeminormFamily_def]
          exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
            fun r hr ↦ Finset.single_le_sum
              (s := s.attach)
              (f := fun x :
                {x : {q // LeftSupportedContDiff.IsInductiveSeminorm k q} // x ∈ s} ↦
                x.1.1 (convContDiff k f (g.1 - g₀.1)))
              (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_attach s ⟨r, hr⟩)
        have hsemG_eq : semG (g.1.toLocallyLp - g₀.1.toLocallyLp) =
            ∑ K ∈ Sall, LeftSupportedLocallyLp.compactSeminorm 1 (K2 K) (g.1 - g₀.1) := by
          dsimp only [semG]; refine Finset.sum_congr rfl fun K _ ↦ ?_
          rw [LeftSupportedLocallyLp.compactSeminorm_def, LeftSupportedLocallyLp.toLocallyLp_sub]
        calc (s.sup (LeftSupportedContDiff.inductiveSeminormFamily k))
              (convContDiff k f (g.1 - g₀.1))
            ≤ ∑ r ∈ s.attach, r.1.1 (convContDiff k f (g.1 - g₀.1)) := hsup
          _ ≤ ∑ r ∈ s.attach, (Cr r.1 r.2 *
                ∑ K ∈ sr r.1 r.2,
                  LeftSupportedLocallyLp.compactSeminorm 1 (K2 K) (g.1 - g₀.1)) :=
              Finset.sum_le_sum fun r _ ↦ hr_bound r.1 r.2 f (g.1 - g₀.1) hfB hdiff
          _ ≤ (∑ r ∈ s.attach, Cr r.1 r.2) * semG (g.1.toLocallyLp - g₀.1.toLocallyLp) := by
              rw [hsemG_eq, Finset.sum_mul]; refine Finset.sum_le_sum fun r _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_biUnion_of_mem
                  (u := fun r : {x : {q // LeftSupportedContDiff.IsInductiveSeminorm k q} //
                    x ∈ s} ↦ sr r.1 r.2)
                  (Finset.mem_attach s r))
                fun _ _ _ ↦ apply_nonneg _ _) (hCr0 r.1 r.2)
          _ ≤ Ctot * semG (g.1.toLocallyLp - g₀.1.toLocallyLp) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
          _ < Ctot * (ε / Ctot) := mul_lt_mul_of_pos_left hg hCtot
          _ = ε := mul_div_cancel₀ _ hCtot.ne'

@[simp, grind =]
theorem convOpContDiffCLM_apply (k : ℕ) (g : LeftSupportedLocallyLp 1) :
    convOpContDiffCLM k g = convOpContDiff k g := by rfl

/-- Smooth left-supported causal mollifier in `LeftSupportedContDiff k`. -/
def causalMollifierContDiff (k : ℕ) : LeftSupportedContDiff k :=
  ⟨⟨fun x : ℝ ↦ (LeftSupported.causalMollifier 0 x : ℂ),
      Complex.ofRealCLM.contDiff.comp
        ((LeftSupported.causalMollifier 0).contDiff.of_le (WithTop.coe_le_coe.mpr le_top))⟩,
    ⟨0, fun x hx ↦ by
      have hnot : x ∉ tsupport (LeftSupported.causalMollifier 0 : ℝ → ℝ) := fun hm ↦
        not_le_of_gt hx (LeftSupported.tsupport_causalMollifier_subset 0 hm).1
      change ((LeftSupported.causalMollifier 0 x : ℂ)) = 0
      rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]⟩⟩

@[simp, grind =]
theorem causalMollifierContDiff_apply (k : ℕ) (x : ℝ) :
    causalMollifierContDiff k x = (LeftSupported.causalMollifier 0 x : ℂ) := by rfl

theorem causalMollifierContDiff_ne_zero (k : ℕ) : causalMollifierContDiff k ≠ 0 := by
  intro h0
  have hint := LeftSupported.causalMollifier_integral 0
  have hzero : ∀ x : ℝ, LeftSupported.causalMollifier 0 x = 0 := fun x ↦ by
    have hx : ((causalMollifierContDiff k) x).re = ((0 : LeftSupportedContDiff k) x).re :=
      congrArg (fun f : LeftSupportedContDiff k ↦ (f x).re) h0
    rw [LeftSupportedContDiff.zero_apply, Complex.zero_re] at hx
    exact hx
  simp [hzero] at hint

/-- **Integral-domain property (`\label{Prop:E_integral_domain}`)**: `f * g = 0` in
`LeftSupportedContDiff k` implies `f = 0` or `g = 0`. -/
theorem convContDiff_eq_zero_iff (k : ℕ)
    (f : LeftSupportedContDiff k) (g : LeftSupportedLocallyLp 1) :
    convContDiff k f g = 0 ↔ f = 0 ∨ g = 0 := by
  rw [← (toLeftSupportedLocallyLp_injective k).eq_iff, map_zero,
    toLeftSupportedLocallyLp_convContDiff, convLocallyLp_eq_zero_iff,
    ← map_zero (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1),
    (toLeftSupportedLocallyLp_injective k).eq_iff]

/-- **Injectivity (`\label{Prop:E_integral_domain}`)**: for every nonzero kernel
`g : LeftSupportedLocallyLp 1`, `convOpContDiff k g` is injective. -/
theorem convOpContDiff_injective (k : ℕ) {g : LeftSupportedLocallyLp 1} (hg : g ≠ 0) :
    Function.Injective (convOpContDiff k g) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  rw [convOpContDiff_apply, convContDiff_eq_zero_iff] at hf
  exact hf.resolve_right hg

/-- **Injectivity (`\label{Prop:E_integral_domain}`)**: the kernel assignment
`g ↦ convOpContDiffCLM k g` is injective on `LeftSupportedLocallyLp 1`. -/
theorem convOpContDiffCLM_injective (k : ℕ) :
    Function.Injective (convOpContDiffCLM k) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  have hconv : convContDiff k (causalMollifierContDiff k) g = 0 := by
    have h0 := DFunLike.congr_fun hg (causalMollifierContDiff k)
    simpa only [convOpContDiffCLM_apply, convOpContDiff_apply, zero_apply] using h0
  exact ((convContDiff_eq_zero_iff k (causalMollifierContDiff k) g).mp hconv).resolve_left
    (causalMollifierContDiff_ne_zero k)

/-! ### Commutation with All Convolution Operators (`\label{Thm:commutingRg}`) -/

private theorem commute_convOpLocallyLp_of_isFiniteStepFunction
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {T : LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p}
    (hshift : ∀ τ : ℝ, T.comp (shiftLocallyLp p τ) = (shiftLocallyLp p τ).comp T)
    (hone : T.comp (convOpLocallyLp p (rlKernelLeftSupported 1 zero_lt_one)) =
      (convOpLocallyLp p (rlKernelLeftSupported 1 zero_lt_one)).comp T)
    {s : ℝ → ℂ} (hs : Distribution.IsFiniteStepFunction s) :
    T.comp (convOpLocallyLp p (ofFiniteStepFunction 1 s hs)) =
      (convOpLocallyLp p (ofFiniteStepFunction 1 s hs)).comp T := by
  rw [Distribution.isFiniteStepFunction_iff] at hs
  induction hs using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨α, β, hαβ, rfl⟩
    apply ContinuousLinearMap.ext; intro g
    simp only [convOpLocallyLp_indicator_Ioo p hαβ, ContinuousLinearMap.comp_apply, sub_apply,
      map_sub]
    have h1 := DFunLike.congr_fun hone g
    have hsα := DFunLike.congr_fun (hshift α)
      (convOpLocallyLp p (rlKernelLeftSupported 1 zero_lt_one) g)
    have hsβ := DFunLike.congr_fun (hshift β)
      (convOpLocallyLp p (rlKernelLeftSupported 1 zero_lt_one) g)
    simp only [ContinuousLinearMap.comp_apply] at h1 hsα hsβ
    rw [hsα, hsβ, h1]
  | zero =>
    have h0 : ofFiniteStepFunction 1 (0 : ℝ → ℂ) Distribution.IsFiniteStepFunction.zero = 0 := by
      apply LeftSupportedLocallyLp.ext
      exact (coeFn_ofFiniteStepFunction 1 0 _).trans (LocallyLp.coeFn_zero (p := 1)).symm
    have hconv0 : convOpLocallyLp p 0 = 0 := by
      have h := convOpLocallyLp_add p 0 0; simpa using h
    rw [h0, hconv0, comp_zero, zero_comp]
  | add u v hu hv ihu ihv =>
    rw [← Distribution.isFiniteStepFunction_iff] at hu hv
    have hadd :
        ofFiniteStepFunction 1 (u + v) (Distribution.IsFiniteStepFunction.add hu hv) =
          ofFiniteStepFunction 1 u hu + ofFiniteStepFunction 1 v hv := by
      apply LeftSupportedLocallyLp.ext
      filter_upwards [coeFn_ofFiniteStepFunction 1 (u + v) _,
        LocallyLp.coeFn_add (ofFiniteStepFunction 1 u hu).toLocallyLp
          (ofFiniteStepFunction 1 v hv).toLocallyLp,
        coeFn_ofFiniteStepFunction 1 u hu, coeFn_ofFiniteStepFunction 1 v hv] with x h1 h2 h3 h4
      change (ofFiniteStepFunction 1 (u + v) _ : ℝ → ℂ) x =
        ((ofFiniteStepFunction 1 u hu).toLocallyLp +
          (ofFiniteStepFunction 1 v hv).toLocallyLp : LocallyLp 1) x
      rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
    rw [hadd, convOpLocallyLp_add, comp_add, add_comp, ihu, ihv]
  | smul c u hu ihu =>
    rw [← Distribution.isFiniteStepFunction_iff] at hu
    have hsmul :
        ofFiniteStepFunction 1 (c • u) (Distribution.IsFiniteStepFunction.smul c hu) =
          c • ofFiniteStepFunction 1 u hu := by
      apply LeftSupportedLocallyLp.ext
      filter_upwards [coeFn_ofFiniteStepFunction 1 (c • u) _,
        LocallyLp.coeFn_smul c (ofFiniteStepFunction 1 u hu).toLocallyLp,
        coeFn_ofFiniteStepFunction 1 u hu] with x h1 h2 h3
      change (ofFiniteStepFunction 1 (c • u) _ : ℝ → ℂ) x =
        (c • (ofFiniteStepFunction 1 u hu).toLocallyLp : LocallyLp 1) x
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3]
    rw [hsmul, convOpLocallyLp_smul, comp_smul, smul_comp, ihu]

/-- **Commutation with all convolution operators (`\label{Thm:commutingRg}`) on
$L^p_{\mathrm{loc}, +}(\mathbb{R})$**: any continuous linear operator commuting with all shifts and
with $R_{h_1}$ commutes with $R_g$ for every $g \in L^1_{\mathrm{loc}, +}(\mathbb{R})$. -/
theorem commute_convOpLocallyLp_of_commute_shift_and_one
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {T : LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p}
    (hshift : ∀ τ : ℝ, T.comp (shiftLocallyLp p τ) = (shiftLocallyLp p τ).comp T)
    (hone : T.comp (convOpLocallyLp p (rlKernelLeftSupported 1 zero_lt_one)) =
      (convOpLocallyLp p (rlKernelLeftSupported 1 zero_lt_one)).comp T)
    (g : LeftSupportedLocallyLp 1) :
    T.comp (convOpLocallyLp p g) = (convOpLocallyLp p g).comp T := by
  have : T2Space (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) :=
    t2Space_endomorphism (LeftSupportedLocallyLp p)
  obtain ⟨_, s, hs, _, hlim⟩ :=
    exists_seq_isFiniteStepFunction_tendsto_leftSupportedLocallyLp 1 ENNReal.one_ne_top g
  let postT : (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) →L[ℂ]
      (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) :=
    ContinuousLinearMap.postcomp (LeftSupportedLocallyLp p) T
  let preT : (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) →L[ℂ]
      (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p) :=
    ContinuousLinearMap.precomp (LeftSupportedLocallyLp p) T
  have hcont_l : Continuous (fun h : LeftSupportedLocallyLp 1 ↦
      T.comp (convOpLocallyLp p h)) := by
    have heq : (fun h : LeftSupportedLocallyLp 1 ↦ T.comp (convOpLocallyLp p h)) =
        fun h ↦ T.comp (convOpLocallyLpCLM p h) := funext fun h ↦ by
      rw [convOpLocallyLpCLM_apply]
    rw [heq]; exact postT.continuous.comp (convOpLocallyLpCLM p).continuous
  have hcont_r : Continuous (fun h : LeftSupportedLocallyLp 1 ↦
      (convOpLocallyLp p h).comp T) := by
    have heq : (fun h : LeftSupportedLocallyLp 1 ↦ (convOpLocallyLp p h).comp T) =
        fun h ↦ (convOpLocallyLpCLM p h).comp T := funext fun h ↦ by
      rw [convOpLocallyLpCLM_apply]
    rw [heq]; exact preT.continuous.comp (convOpLocallyLpCLM p).continuous
  exact tendsto_nhds_unique (hcont_l.tendsto g |>.comp hlim)
    ((hcont_r.tendsto g |>.comp hlim).congr fun n ↦
      (commute_convOpLocallyLp_of_isFiniteStepFunction p hshift hone (hs n)).symm)

private theorem convOpContDiff_indicator_Ioo (k : ℕ) {α β : ℝ} (hαβ : α < β) :
    convOpContDiff k (ofFiniteStepFunction 1 ((Ioo α β).indicator 1)
      (Distribution.IsFiniteStepFunction.indicator_Ioo hαβ)) =
      (shiftContDiff k α - shiftContDiff k β).comp
        (convOpContDiff k (rlKernelLeftSupported 1 zero_lt_one)) := by
  apply ContinuousLinearMap.ext; intro f
  exact toLeftSupportedLocallyLp_injective k (by
    simp only [ContinuousLinearMap.comp_apply, sub_apply, convOpContDiff_apply,
      toLeftSupportedLocallyLp_convContDiff, map_sub, toLeftSupportedLocallyLp_shiftContDiff]
    simpa [ContinuousLinearMap.comp_apply, sub_apply, convOpLocallyLp_apply] using
      DFunLike.congr_fun (convOpLocallyLp_indicator_Ioo 1 hαβ)
        (LeftSupportedContDiff.toLeftSupportedLocallyLp k 1 f))

private theorem commute_convOpContDiff_of_isFiniteStepFunction (k : ℕ)
    {T : LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k}
    (hshift : ∀ τ : ℝ, T.comp (shiftContDiff k τ) = (shiftContDiff k τ).comp T)
    (hone : T.comp (convOpContDiff k (rlKernelLeftSupported 1 zero_lt_one)) =
      (convOpContDiff k (rlKernelLeftSupported 1 zero_lt_one)).comp T)
    {s : ℝ → ℂ} (hs : Distribution.IsFiniteStepFunction s) :
    T.comp (convOpContDiff k (ofFiniteStepFunction 1 s hs)) =
      (convOpContDiff k (ofFiniteStepFunction 1 s hs)).comp T := by
  rw [Distribution.isFiniteStepFunction_iff] at hs
  induction hs using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨α, β, hαβ, rfl⟩
    apply ContinuousLinearMap.ext; intro g
    simp only [convOpContDiff_indicator_Ioo k hαβ, ContinuousLinearMap.comp_apply, sub_apply,
      map_sub]
    have h1 := DFunLike.congr_fun hone g
    have hsα := DFunLike.congr_fun (hshift α)
      (convOpContDiff k (rlKernelLeftSupported 1 zero_lt_one) g)
    have hsβ := DFunLike.congr_fun (hshift β)
      (convOpContDiff k (rlKernelLeftSupported 1 zero_lt_one) g)
    simp only [ContinuousLinearMap.comp_apply] at h1 hsα hsβ
    rw [hsα, hsβ, h1]
  | zero =>
    have h0 : ofFiniteStepFunction 1 (0 : ℝ → ℂ) Distribution.IsFiniteStepFunction.zero = 0 := by
      apply LeftSupportedLocallyLp.ext
      exact (coeFn_ofFiniteStepFunction 1 0 _).trans (LocallyLp.coeFn_zero (p := 1)).symm
    have hconv0 : convOpContDiff k 0 = 0 := by
      have h := convOpContDiff_add k 0 0; simpa using h
    rw [h0, hconv0, comp_zero, zero_comp]
  | add u v hu hv ihu ihv =>
    rw [← Distribution.isFiniteStepFunction_iff] at hu hv
    have hadd :
        ofFiniteStepFunction 1 (u + v) (Distribution.IsFiniteStepFunction.add hu hv) =
          ofFiniteStepFunction 1 u hu + ofFiniteStepFunction 1 v hv := by
      apply LeftSupportedLocallyLp.ext
      filter_upwards [coeFn_ofFiniteStepFunction 1 (u + v) _,
        LocallyLp.coeFn_add (ofFiniteStepFunction 1 u hu).toLocallyLp
          (ofFiniteStepFunction 1 v hv).toLocallyLp,
        coeFn_ofFiniteStepFunction 1 u hu, coeFn_ofFiniteStepFunction 1 v hv] with x h1 h2 h3 h4
      change (ofFiniteStepFunction 1 (u + v) _ : ℝ → ℂ) x =
        ((ofFiniteStepFunction 1 u hu).toLocallyLp +
          (ofFiniteStepFunction 1 v hv).toLocallyLp : LocallyLp 1) x
      rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
    rw [hadd, convOpContDiff_add, comp_add, add_comp, ihu, ihv]
  | smul c u hu ihu =>
    rw [← Distribution.isFiniteStepFunction_iff] at hu
    have hsmul :
        ofFiniteStepFunction 1 (c • u) (Distribution.IsFiniteStepFunction.smul c hu) =
          c • ofFiniteStepFunction 1 u hu := by
      apply LeftSupportedLocallyLp.ext
      filter_upwards [coeFn_ofFiniteStepFunction 1 (c • u) _,
        LocallyLp.coeFn_smul c (ofFiniteStepFunction 1 u hu).toLocallyLp,
        coeFn_ofFiniteStepFunction 1 u hu] with x h1 h2 h3
      change (ofFiniteStepFunction 1 (c • u) _ : ℝ → ℂ) x =
        (c • (ofFiniteStepFunction 1 u hu).toLocallyLp : LocallyLp 1) x
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3]
    rw [hsmul, convOpContDiff_smul, comp_smul, smul_comp, ihu]

/-- **Commutation with all convolution operators (`\label{Thm:commutingRg}`) on
$C^k_+(\mathbb{R})$**: any continuous linear operator commuting with all shifts and with $R_{h_1}$
commutes with $R_g$ for every $g \in L^1_{\mathrm{loc}, +}(\mathbb{R})$. -/
theorem commute_convOpContDiff_of_commute_shift_and_one (k : ℕ)
    {T : LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k}
    (hshift : ∀ τ : ℝ, T.comp (shiftContDiff k τ) = (shiftContDiff k τ).comp T)
    (hone : T.comp (convOpContDiff k (rlKernelLeftSupported 1 zero_lt_one)) =
      (convOpContDiff k (rlKernelLeftSupported 1 zero_lt_one)).comp T)
    (g : LeftSupportedLocallyLp 1) :
    T.comp (convOpContDiff k g) = (convOpContDiff k g).comp T := by
  have : T2Space (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) :=
    t2Space_endomorphism (LeftSupportedContDiff k)
  obtain ⟨_, s, hs, _, hlim⟩ :=
    exists_seq_isFiniteStepFunction_tendsto_leftSupportedLocallyLp 1 ENNReal.one_ne_top g
  let postT : (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) →L[ℂ]
      (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) :=
    ContinuousLinearMap.postcomp (LeftSupportedContDiff k) T
  let preT : (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) →L[ℂ]
      (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k) :=
    ContinuousLinearMap.precomp (LeftSupportedContDiff k) T
  have hcont_l : Continuous (fun h : LeftSupportedLocallyLp 1 ↦
      T.comp (convOpContDiff k h)) := by
    have heq : (fun h : LeftSupportedLocallyLp 1 ↦ T.comp (convOpContDiff k h)) =
        fun h ↦ T.comp (convOpContDiffCLM k h) := funext fun h ↦ by
      rw [convOpContDiffCLM_apply]
    rw [heq]; exact postT.continuous.comp (convOpContDiffCLM k).continuous
  have hcont_r : Continuous (fun h : LeftSupportedLocallyLp 1 ↦
      (convOpContDiff k h).comp T) := by
    have heq : (fun h : LeftSupportedLocallyLp 1 ↦ (convOpContDiff k h).comp T) =
        fun h ↦ (convOpContDiffCLM k h).comp T := funext fun h ↦ by
      rw [convOpContDiffCLM_apply]
    rw [heq]; exact preT.continuous.comp (convOpContDiffCLM k).continuous
  exact tendsto_nhds_unique (hcont_l.tendsto g |>.comp hlim)
    ((hcont_r.tendsto g |>.comp hlim).congr fun n ↦
      (commute_convOpContDiff_of_isFiniteStepFunction k hshift hone (hs n)).symm)

end Papers.arxiv_2608_00021

end
