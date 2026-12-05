module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.MixingCutoff.LazyCutoffComparison
public import Papers.arxiv_2609_28518.Cutoff
public import Papers.arxiv_2609_28518.LazyUnlazy

/-!
# Discrete-Time Cutoff for Non-Negatively Curved Lazy Chains

Formalizes Section 2.4 and Theorem 1.3 of
Okamura's paper on cutoff without symmetric transition support:

1. **Lazy and unlazied operator and curvature scaling** (`\label{lem:lazy-comparison}` (4)–(6)):
   * Relaxation time scaling `relaxationTime (unlazyKernel κ δ) π = (1 - δ) * relaxationTime κ π`
     and forward counterpart for `lazyKernel δ`.
   * Bakry–Émery curvature scaling `bakryEmeryCurvature (unlazyKernel κ δ) =
     (1 - δ)⁻¹ * bakryEmeryCurvature κ` and forward counterpart for `lazyKernel δ`.
   * Continuous-time heat-semigroup, worst-case total-variation, and mixing-time scaling
     `ctmcMixingTime_unlazyKernel` (`= (1 - δ) * ctmcMixingTime`) and `ctmcMixingTime_lazyKernel`.
2. **Discrete-time cutoff theorem**: under non-negative Bakry–Émery curvature, $\delta$-laziness
   ($\delta \in (0, 1)$), and `\eqref{eq:main-assumption}`, the unlazied continuous-time chain
   exhibits cutoff, the Chen–Saloff-Coste asymptotic ratio
   $t_{\mathrm{mix}}^{Q,(n)}(\varepsilon) / t_{\mathrm{mix}, d}^{(n)}(\varepsilon) \to 1 - \delta$
   holds, the continuous- and discrete-time mixing times of $P_{(n)}$ are asymptotically equivalent
   ($t_{\mathrm{mix}}^{(n)}(\varepsilon) / t_{\mathrm{mix}, d}^{(n)}(\varepsilon) \to 1$), and
   the discrete-time chains exhibit cutoff (`HasDiscreteMixingCutoff`).

## Main declarations

* `Papers.arxiv_2609_28518.markovDiffGenerator_lazyKernel`,
  `Papers.arxiv_2609_28518.markovDiffGenerator_unlazyKernel`,
  `Papers.arxiv_2609_28518.markovCarreDuChamp_lazyKernel`,
  `Papers.arxiv_2609_28518.markovCarreDuChamp_unlazyKernel`,
  `Papers.arxiv_2609_28518.dirichletEnergy_lazyKernel`,
  `Papers.arxiv_2609_28518.dirichletEnergy_unlazyKernel`,
  `Papers.arxiv_2609_28518.relaxationTime_lazyKernel`,
  `Papers.arxiv_2609_28518.relaxationTime_unlazyKernel`.
* `Papers.arxiv_2609_28518.markovCarreDuChampIter_lazyKernel`,
  `Papers.arxiv_2609_28518.markovCarreDuChampIter_unlazyKernel`,
  `Papers.arxiv_2609_28518.bakryEmeryCurvature_lazyKernel`,
  `Papers.arxiv_2609_28518.bakryEmeryCurvature_unlazyKernel`,
  `Papers.arxiv_2609_28518.bakryEmeryCurvature_lazyKernel_nonneg_iff`,
  `Papers.arxiv_2609_28518.bakryEmeryCurvature_unlazyKernel_nonneg_iff`.
* `Papers.arxiv_2609_28518.rateOneGenerator_lazyKernel`,
  `Papers.arxiv_2609_28518.rateOneGenerator_unlazyKernel`,
  `Papers.arxiv_2609_28518.exp_smul_rateOneGenerator_lazyKernel`,
  `Papers.arxiv_2609_28518.exp_smul_rateOneGenerator_unlazyKernel`,
  `Papers.arxiv_2609_28518.ctmcMaxTvDist_lazyKernel`,
  `Papers.arxiv_2609_28518.ctmcMaxTvDist_unlazyKernel`,
  `Papers.arxiv_2609_28518.ctmcMixingTime_lazyKernel`,
  `Papers.arxiv_2609_28518.ctmcMixingTime_unlazyKernel`.
* `Papers.arxiv_2609_28518.hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg`,
  `Papers.arxiv_2609_28518.hasDiscreteMixingCutoff_stationaryDist_of_bakryEmeryCurvature_nonneg`,
  `Papers.arxiv_2609_28518.tendsto_ctmcMixingTime_unlazyKernel_div_discreteMixingTime`,
  `Papers.arxiv_2609_28518.tendsto_ctmcMixingTime_div_discreteMixingTime`,
  `Papers.arxiv_2609_28518.hasDiscreteMixingCutoff_of_three_le_card`,
  `Papers.arxiv_2609_28518.hasDiscreteMixingCutoff_stationaryDist_of_three_le_card`,
  `Papers.arxiv_2609_28518.hasDiscreteMixingCutoff_of_card_sufficient`,
  `Papers.arxiv_2609_28518.hasDiscreteMixingCutoff_stationaryDist_of_card_sufficient`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex` (`arXiv:2609.28518v1`), Section 1.1
  (`\label{subsec:framework}`, lines 222–238):
  `\label{thm:discrete}` (`hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg`).
* `cutoff_asym_arXiv-v1.tex` (`arXiv:2609.28518v1`), Section 2.4
  (`\label{subsec:discrete}`, lines 804–950):
  * `\label{lem:lazy-comparison}` (4): `relaxationTime_unlazyKernel`.
  * `\label{lem:lazy-comparison}` (5): `bakryEmeryCurvature_unlazyKernel`.
  * `\label{lem:lazy-comparison}` (6): `exp_smul_rateOneGenerator_unlazyKernel`,
    `ctmcMaxTvDist_unlazyKernel`, `ctmcMixingTime_unlazyKernel`.
  * `\label{eq:CSC-ratio}`: `tendsto_ctmcMixingTime_unlazyKernel_div_discreteMixingTime`.
  * `\label{rem:discrete-continuous}`: `tendsto_ctmcMixingTime_div_discreteMixingTime`.
* `cutoff_asym_arXiv-v1.tex` (`arXiv:2609.28518v1`), Section 3.2
  (lines 1260–1274): forward `lazyKernel` scaling lemmas
  (`relaxationTime_lazyKernel`, `bakryEmeryCurvature_lazyKernel`, `ctmcMixingTime_lazyKernel`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

/-! ### 1. Operator, energy, relaxation-time, and curvature scaling (`lem:lazy-comparison`) -/

private lemma sSup_image_mul_of_pos {r : ℝ} (hr : 0 < r) (A : Set ℝ) :
    sSup ((fun x : ℝ ↦ r * x) '' A) = r * sSup A := by
  by_cases hne : A.Nonempty
  · by_cases hbdd : BddAbove A
    · have hlub : IsLUB A (sSup A) := isLUB_csSup hne hbdd
      have hlub' : IsLUB ((fun x : ℝ ↦ r * x) '' A) (r * sSup A) := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (hlub.1 hx) hr.le
        · intro u hu
          rw [← le_div_iff₀' hr]
          exact hlub.2 fun x hx ↦ (le_div_iff₀' hr).mpr (hu ⟨x, hx, rfl⟩)
      exact hlub'.csSup_eq (hne.image _)
    · have hnot' : ¬ BddAbove ((fun x : ℝ ↦ r * x) '' A) := fun ⟨u, hu⟩ ↦
        hbdd ⟨u / r, fun x hx ↦ (le_div_iff₀ hr).mpr ((mul_comm r x) ▸ hu ⟨x, hx, rfl⟩)⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnot', mul_zero]
  · have hA0 : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hA0]

private lemma sInf_image_mul_of_pos_of_bddBelow {r : ℝ} (hr : 0 < r) {A : Set ℝ}
    (hbdd : BddBelow A) : sInf ((fun x : ℝ ↦ r * x) '' A) = r * sInf A := by
  by_cases hne : A.Nonempty
  · have hglb : IsGLB A (sInf A) := isGLB_csInf hne hbdd
    have hglb' : IsGLB ((fun x : ℝ ↦ r * x) '' A) (r * sInf A) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (hglb.1 hx) hr.le
      · intro l hl
        rw [← div_le_iff₀' hr]
        exact hglb.2 fun x hx ↦ (div_le_iff₀' hr).mpr (hl ⟨x, hx, rfl⟩)
    exact hglb'.csInf_eq (hne.image _)
  · have hA0 : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hA0]

section LazyOperatorScalingFinite

variable {X : Type*} [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Forward scaling of the Markov difference generator `markovDiffGenerator` under `lazyKernel δ`
(`0 ≤ δ ≤ 1`): $\mathcal{L}_{\delta I + (1 - \delta)\eta} f = (1 - \delta)\,\mathcal{L}_\eta f$. -/
theorem markovDiffGenerator_lazyKernel (η : Kernel X X) [IsMarkovKernel η]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (f : X → ℝ) (x : X) :
    markovDiffGenerator (η.lazyKernel δ) f x = (1 - δ) * markovDiffGenerator η f x := by
  cases nonempty_fintype X
  let _ := isMarkovKernel_lazyKernel (κ := η) hδ₀ hδ₁
  rw [markovDiffGenerator_eq_integral_sub (η.lazyKernel δ) Integrable.of_finite,
    markovDiffGenerator_eq_integral_sub η Integrable.of_finite,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y = x
  · subst hy; simp
  · rw [lazyKernel_real_singleton_of_ne η hδ₁ (Ne.symm hy)]; ring

/-- Scaling of `markovDiffGenerator` under `unlazyKernel δ` (`0 < δ < 1`):
$\mathcal{L}_Q f = (1 - \delta)^{-1} \mathcal{L}_P f$. -/
theorem markovDiffGenerator_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (f : X → ℝ) (x : X) :
    markovDiffGenerator (unlazyKernel κ δ) f x = (1 - δ)⁻¹ * markovDiffGenerator κ f x := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have h := markovDiffGenerator_lazyKernel (unlazyKernel κ δ) hδ₀.le hδ₁.le f x
  rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy] at h
  rw [h, inv_mul_cancel_left₀ h1δ]

/-- Forward scaling of the carré du champ `markovCarreDuChamp` under `lazyKernel δ` (`0 ≤ δ ≤ 1`):
$\Gamma_{\delta I + (1 - \delta)\eta}(f, g) = (1 - \delta)\,\Gamma_\eta(f, g)$. -/
theorem markovCarreDuChamp_lazyKernel (η : Kernel X X) [IsMarkovKernel η]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (f g : X → ℝ) (x : X) :
    markovCarreDuChamp (η.lazyKernel δ) f g x = (1 - δ) * markovCarreDuChamp η f g x := by
  simp only [markovCarreDuChamp_apply, markovDiffGenerator_lazyKernel η hδ₀ hδ₁]
  ring

/-- Scaling of `markovCarreDuChamp` under `unlazyKernel δ` (`0 < δ < 1`):
$\Gamma_Q(f, g) = (1 - \delta)^{-1} \Gamma_P(f, g)$. -/
theorem markovCarreDuChamp_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (f g : X → ℝ) (x : X) :
    markovCarreDuChamp (unlazyKernel κ δ) f g x = (1 - δ)⁻¹ * markovCarreDuChamp κ f g x := by
  simp only [markovCarreDuChamp_apply, markovDiffGenerator_unlazyKernel hδ₀ hδ₁ hlazy]
  ring

/-- Forward scaling of the iterated carré du champ `markovCarreDuChampIter` under `lazyKernel δ`
(`0 ≤ δ ≤ 1`): $\Gamma_{2, \delta I + (1 - \delta)\eta}(f, g) =
(1 - \delta)^2\,\Gamma_{2, \eta}(f, g)$. -/
theorem markovCarreDuChampIter_lazyKernel (η : Kernel X X) [IsMarkovKernel η]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (f g : X → ℝ) (x : X) :
    markovCarreDuChampIter (η.lazyKernel δ) f g x =
      (1 - δ) ^ 2 * markovCarreDuChampIter η f g x := by
  have hΓ : markovCarreDuChamp (η.lazyKernel δ) f g =
      fun y ↦ (1 - δ) * markovCarreDuChamp η f g y :=
    funext fun y ↦ markovCarreDuChamp_lazyKernel η hδ₀ hδ₁ f g y
  have hLf : markovDiffGenerator (η.lazyKernel δ) f =
      (1 - δ) • markovDiffGenerator η f :=
    funext fun y ↦ markovDiffGenerator_lazyKernel η hδ₀ hδ₁ f y
  have hLg : markovDiffGenerator (η.lazyKernel δ) g =
      (1 - δ) • markovDiffGenerator η g :=
    funext fun y ↦ markovDiffGenerator_lazyKernel η hδ₀ hδ₁ g y
  rw [markovCarreDuChampIter_apply, markovCarreDuChampIter_apply, hΓ, hLf, hLg,
    markovDiffGenerator_lazyKernel η hδ₀ hδ₁, markovDiffGenerator_const_mul,
    markovCarreDuChamp_lazyKernel η hδ₀ hδ₁, markovCarreDuChamp_smul_left,
    markovCarreDuChamp_lazyKernel η hδ₀ hδ₁, markovCarreDuChamp_smul_right]
  ring

/-- Scaling of `markovCarreDuChampIter` under `unlazyKernel δ` (`0 < δ < 1`):
$\Gamma_{2, Q}(f, g) = (1 - \delta)^{-2}\,\Gamma_{2, P}(f, g)$. -/
theorem markovCarreDuChampIter_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (f g : X → ℝ) (x : X) :
    markovCarreDuChampIter (unlazyKernel κ δ) f g x =
      (1 - δ)⁻¹ ^ 2 * markovCarreDuChampIter κ f g x := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have h := markovCarreDuChampIter_lazyKernel (unlazyKernel κ δ) hδ₀.le hδ₁.le f g x
  rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy] at h
  rw [h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h1δ, one_pow, one_mul]

/-- Forward scaling of `bakryEmeryCurvature` under `lazyKernel δ` (`0 ≤ δ < 1`):
$\mathrm{BE}(\mathcal{X}, \delta I + (1 - \delta)\eta) =
(1 - \delta)\,\mathrm{BE}(\mathcal{X}, \eta)$. -/
theorem bakryEmeryCurvature_lazyKernel (η : Kernel X X) [IsMarkovKernel η]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    bakryEmeryCurvature (η.lazyKernel δ) = (1 - δ) * bakryEmeryCurvature η := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  let S : Set ℝ := {c : ℝ | ∀ (f : X → ℝ) (x : X),
    c * markovCarreDuChamp η f f x ≤ markovCarreDuChampIter η f f x}
  have hset : {c : ℝ | ∀ (f : X → ℝ) (x : X),
        c * markovCarreDuChamp (η.lazyKernel δ) f f x ≤
          markovCarreDuChampIter (η.lazyKernel δ) f f x} =
      (fun d : ℝ ↦ (1 - δ) * d) '' S := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_image, S,
      markovCarreDuChamp_lazyKernel η hδ₀ hδ₁.le,
      markovCarreDuChampIter_lazyKernel η hδ₀ hδ₁.le]
    constructor
    · intro h
      refine ⟨c / (1 - δ), fun f x ↦ ?_, mul_div_cancel₀ c h1δ.ne'⟩
      refine le_of_mul_le_mul_left ?_ h1δ
      calc (1 - δ) * (c / (1 - δ) * markovCarreDuChamp η f f x)
          = c * markovCarreDuChamp η f f x := by
            rw [← mul_assoc, mul_div_cancel₀ _ h1δ.ne']
        _ ≤ (1 - δ) * markovCarreDuChampIter η f f x := by
            refine le_of_mul_le_mul_left ?_ h1δ
            calc (1 - δ) * (c * markovCarreDuChamp η f f x)
                = c * ((1 - δ) * markovCarreDuChamp η f f x) := by ring
              _ ≤ (1 - δ) ^ 2 * markovCarreDuChampIter η f f x := h f x
              _ = (1 - δ) * ((1 - δ) * markovCarreDuChampIter η f f x) := by ring
    · rintro ⟨d, hd, rfl⟩ f x
      have hf := hd f x
      calc ((1 - δ) * d) * ((1 - δ) * markovCarreDuChamp η f f x)
          = (1 - δ) ^ 2 * (d * markovCarreDuChamp η f f x) := by ring
        _ ≤ (1 - δ) ^ 2 * markovCarreDuChampIter η f f x :=
            mul_le_mul_of_nonneg_left hf (sq_nonneg _)
  rw [bakryEmeryCurvature_eq_sSup_iter, hset, sSup_image_mul_of_pos h1δ S,
    ← bakryEmeryCurvature_eq_sSup_iter]

/-- Equivalence of non-negative Bakry–Émery curvature under `lazyKernel δ` (`0 ≤ δ < 1`). -/
theorem bakryEmeryCurvature_lazyKernel_nonneg_iff (η : Kernel X X) [IsMarkovKernel η]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    0 ≤ bakryEmeryCurvature (η.lazyKernel δ) ↔ 0 ≤ bakryEmeryCurvature η := by
  rw [bakryEmeryCurvature_lazyKernel η hδ₀ hδ₁]
  exact mul_nonneg_iff_of_pos_left (sub_pos.mpr hδ₁)

/-- Scaling of `bakryEmeryCurvature` under `unlazyKernel δ` (`0 < δ < 1`,
`\label{lem:lazy-comparison}` (5)):
$\mathrm{BE}(\mathcal{X}, Q) = (1 - \delta)^{-1}\,\mathrm{BE}(\mathcal{X}, P)$. -/
theorem bakryEmeryCurvature_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    bakryEmeryCurvature (unlazyKernel κ δ) = (1 - δ)⁻¹ * bakryEmeryCurvature κ := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have h := bakryEmeryCurvature_lazyKernel (unlazyKernel κ δ) hδ₀.le hδ₁
  rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy] at h
  rw [h, inv_mul_cancel_left₀ h1δ]

/-- Equivalence of non-negative Bakry–Émery curvature between `unlazyKernel κ δ` and `κ`. -/
theorem bakryEmeryCurvature_unlazyKernel_nonneg_iff {κ : Kernel X X} [IsMarkovKernel κ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    0 ≤ bakryEmeryCurvature (unlazyKernel κ δ) ↔ 0 ≤ bakryEmeryCurvature κ := by
  rw [bakryEmeryCurvature_unlazyKernel hδ₀ hδ₁ hlazy]
  exact mul_nonneg_iff_of_pos_left (inv_pos.mpr (sub_pos.mpr hδ₁))

end LazyOperatorScalingFinite

section LazyOperatorScalingFintype

variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Forward scaling of the Dirichlet energy under `lazyKernel δ` (`0 ≤ δ ≤ 1`):
$\mathcal{E}_{\delta I + (1 - \delta)\eta, \pi}(f) = (1 - \delta)\,\mathcal{E}_{\eta, \pi}(f)$. -/
theorem dirichletEnergy_lazyKernel (η : Kernel X X) [IsMarkovKernel η]
    {π : Measure X} [IsFiniteMeasure π] (hπ : η.Invariant π)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (f : X → ℝ) :
    (η.lazyKernel δ).dirichletEnergy π f = (1 - δ) * η.dirichletEnergy π f := by
  let _ := isMarkovKernel_lazyKernel (κ := η) hδ₀ hδ₁
  have hπ' : (η.lazyKernel δ).Invariant π := hπ.lazyKernel hδ₀ hδ₁
  rw [dirichletEnergy_eq_sum_markovCarreDuChamp hπ' f,
    dirichletEnergy_eq_sum_markovCarreDuChamp hπ f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [markovCarreDuChamp_lazyKernel η hδ₀ hδ₁]
  ring

/-- Scaling of the Dirichlet energy under `unlazyKernel δ` (`0 < δ < 1`):
$\mathcal{E}_{Q, \pi}(f) = (1 - \delta)^{-1}\,\mathcal{E}_{P, \pi}(f)$. -/
theorem dirichletEnergy_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsFiniteMeasure π] (hπ : κ.Invariant π)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (f : X → ℝ) :
    (unlazyKernel κ δ).dirichletEnergy π f = (1 - δ)⁻¹ * κ.dirichletEnergy π f := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  have hπ' : (unlazyKernel κ δ).Invariant π := (invariant_unlazyKernel_iff hδ₀ hδ₁ hlazy).mpr hπ
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have h := dirichletEnergy_lazyKernel (unlazyKernel κ δ) hπ' hδ₀.le hδ₁.le f
  rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy] at h
  rw [h, inv_mul_cancel_left₀ h1δ]

/-- Forward scaling of `relaxationTime` under `lazyKernel δ` (`0 ≤ δ < 1`):
$t_{\mathrm{rel}}(\delta I + (1 - \delta)\eta) = t_{\mathrm{rel}}(\eta) / (1 - \delta)$. -/
theorem relaxationTime_lazyKernel (η : Kernel X X) [IsMarkovKernel η]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : η.Invariant π)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    relaxationTime (η.lazyKernel δ) π = (1 - δ)⁻¹ * relaxationTime η π := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hset :
      ((fun f : X → ℝ ↦ stationaryVar π f / (η.lazyKernel δ).dirichletEnergy π f) ''
          {f : X → ℝ | 0 < (η.lazyKernel δ).dirichletEnergy π f}) =
        (fun r : ℝ ↦ (1 - δ)⁻¹ * r) ''
          ((fun f : X → ℝ ↦ stationaryVar π f / η.dirichletEnergy π f) ''
            {f : X → ℝ | 0 < η.dirichletEnergy π f}) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, dirichletEnergy_lazyKernel η hπ hδ₀ hδ₁.le,
      mul_pos_iff_of_pos_left h1δ]
    constructor
    · rintro ⟨f, hf_pos, rfl⟩
      refine ⟨stationaryVar π f / η.dirichletEnergy π f, ⟨f, hf_pos, rfl⟩, ?_⟩
      field_simp [h1δ.ne', hf_pos.ne']
    · rintro ⟨_, ⟨f, hf_pos, rfl⟩, rfl⟩
      refine ⟨f, hf_pos, ?_⟩
      field_simp [h1δ.ne', hf_pos.ne']
  rw [relaxationTime_def, hset, sSup_image_mul_of_pos (inv_pos.mpr h1δ), relaxationTime_def]

/-- Scaling of `relaxationTime` under `unlazyKernel δ` (`0 < δ < 1`, `\label{lem:lazy-comparison}`
(4)): $t_{\mathrm{rel}}(Q) = (1 - \delta)\,t_{\mathrm{rel}}(P)$. -/
theorem relaxationTime_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    relaxationTime (unlazyKernel κ δ) π = (1 - δ) * relaxationTime κ π := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  have hπ' : (unlazyKernel κ δ).Invariant π := (invariant_unlazyKernel_iff hδ₀ hδ₁ hlazy).mpr hπ
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have h := relaxationTime_lazyKernel (unlazyKernel κ δ) hπ' hδ₀.le hδ₁
  rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy] at h
  rw [h, mul_inv_cancel_left₀ h1δ]

end LazyOperatorScalingFintype

/-! ### 2. Continuous-time semigroup and mixing-time scaling (`lem:lazy-comparison` (6)) -/

section LazyRateOneScaling

/-- Finite-kernel closure of `unlazyKernel κ δ` when `κ` is finite and `δ`-lazy (`0 < δ < 1`). -/
theorem isFiniteKernel_unlazyKernel {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {κ : Kernel X X} [IsFiniteKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    IsFiniteKernel (unlazyKernel κ δ) := by
  obtain ⟨C, hC_top, hC⟩ := IsFiniteKernel.exists_univ_le (κ := κ)
  have h1δ_pos : 0 < ENNReal.ofReal (1 - δ) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hδ₁)
  refine ⟨⟨C / ENNReal.ofReal (1 - δ), ENNReal.div_lt_top hC_top.ne h1δ_pos.ne', fun x ↦ ?_⟩⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl h1δ_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
  have hmul : ENNReal.ofReal (1 - δ) * unlazyKernel κ δ x Set.univ ≤
      ((unlazyKernel κ δ).lazyKernel δ x) Set.univ := by
    rw [lazyKernel_apply_set]
    exact le_add_self
  rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy, mul_comm] at hmul
  exact hmul.trans (hC x)

/-- Scaling of `rateOneGenerator` under `lazyKernel δ` (`0 ≤ δ ≤ 1`):
`rateOneGenerator (η.lazyKernel δ) = (1 - δ) • rateOneGenerator η`. -/
theorem rateOneGenerator_lazyKernel {X : Type*} [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (η : Kernel X X) [IsFiniteKernel η]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    rateOneGenerator (η.lazyKernel δ) = (1 - δ) • rateOneGenerator η := by
  rw [rateOneGenerator_def, toMatrix_lazyKernel_map_toReal η hδ₀ hδ₁, rateOneGenerator_def]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  ring

/-- Scaling of `rateOneGenerator` under `unlazyKernel δ` (`0 < δ < 1`):
`rateOneGenerator (unlazyKernel κ δ) = (1 - δ)⁻¹ • rateOneGenerator κ`. -/
theorem rateOneGenerator_unlazyKernel {X : Type*} [Countable X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {κ : Kernel X X} [IsFiniteKernel κ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    rateOneGenerator (unlazyKernel κ δ) = (1 - δ)⁻¹ • rateOneGenerator κ := by
  let _ := isFiniteKernel_unlazyKernel hδ₀ hδ₁ hlazy
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have h := rateOneGenerator_lazyKernel (unlazyKernel κ δ) hδ₀.le hδ₁.le
  rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy] at h
  rw [h, smul_smul, inv_mul_cancel₀ h1δ, one_smul]

end LazyRateOneScaling

section LazySemigroupScaling

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Forward semigroup identity under `lazyKernel δ`:
$\mathscr{P}_t^{\eta_{\mathrm{lazy}, \delta}} = \mathscr{P}_{(1 - \delta) t}^\eta$. -/
theorem exp_smul_rateOneGenerator_lazyKernel (η : Kernel X X) [IsFiniteKernel η]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (t : ℝ) :
    NormedSpace.exp (t • rateOneGenerator (η.lazyKernel δ)) =
      NormedSpace.exp (((1 - δ) * t) • rateOneGenerator η) := by
  rw [rateOneGenerator_lazyKernel η hδ₀ hδ₁, smul_smul, mul_comm]

/-- Semigroup identity under `unlazyKernel δ` (`\label{lem:lazy-comparison}` (6)):
$\mathscr{P}_t^Q = \mathscr{P}_{t / (1 - \delta)}$ for every `t : ℝ`. -/
theorem exp_smul_rateOneGenerator_unlazyKernel {κ : Kernel X X} [IsFiniteKernel κ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (t : ℝ) :
    NormedSpace.exp (t • rateOneGenerator (unlazyKernel κ δ)) =
      NormedSpace.exp ((t / (1 - δ)) • rateOneGenerator κ) := by
  rw [rateOneGenerator_unlazyKernel hδ₀ hδ₁ hlazy, smul_smul, div_eq_mul_inv]

/-- Forward scaling of continuous-time worst-case total-variation distance under `lazyKernel δ`. -/
theorem ctmcMaxTvDist_lazyKernel (η : Kernel X X) [IsFiniteKernel η]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (π : X → ℝ) (t : ℝ) :
    (rateOneGenerator (η.lazyKernel δ)).ctmcMaxTvDist π t =
      (rateOneGenerator η).ctmcMaxTvDist π ((1 - δ) * t) := by
  simp_rw [Matrix.ctmcMaxTvDist_def, exp_smul_rateOneGenerator_lazyKernel η hδ₀ hδ₁]

/-- Continuous-time worst-case total-variation scaling under `unlazyKernel δ`. -/
theorem ctmcMaxTvDist_unlazyKernel {κ : Kernel X X} [IsFiniteKernel κ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (π : X → ℝ) (t : ℝ) :
    (rateOneGenerator (unlazyKernel κ δ)).ctmcMaxTvDist π t =
      (rateOneGenerator κ).ctmcMaxTvDist π (t / (1 - δ)) := by
  simp_rw [Matrix.ctmcMaxTvDist_def, exp_smul_rateOneGenerator_unlazyKernel hδ₀ hδ₁ hlazy]

/-- Forward scaling of continuous-time mixing times under `lazyKernel δ` (`0 ≤ δ < 1`):
$t_{\mathrm{mix}}^{\eta_{\mathrm{lazy}, \delta}}(\varepsilon) =
t_{\mathrm{mix}}^\eta(\varepsilon) / (1 - \delta)$. -/
theorem ctmcMixingTime_lazyKernel (η : Kernel X X) [IsFiniteKernel η]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (π : X → ℝ) (ε : ℝ) :
    (rateOneGenerator (η.lazyKernel δ)).ctmcMixingTime π ε =
      (rateOneGenerator η).ctmcMixingTime π ε / (1 - δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  let A : Set ℝ := {s : ℝ | 0 ≤ s ∧ ∀ ν : X → ℝ, IsProbDist ν →
    tvDistVec (ν ᵥ* NormedSpace.exp (s • rateOneGenerator η)) π ≤ ε}
  have hbdd : BddBelow A := ⟨0, fun _ hx ↦ hx.1⟩
  have hset : {t : ℝ | 0 ≤ t ∧ ∀ ν : X → ℝ, IsProbDist ν →
        tvDistVec (ν ᵥ* NormedSpace.exp (t • rateOneGenerator (η.lazyKernel δ))) π ≤ ε} =
      (fun s : ℝ ↦ (1 - δ)⁻¹ * s) '' A := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, A,
      exp_smul_rateOneGenerator_lazyKernel η hδ₀ hδ₁.le]
    constructor
    · rintro ⟨ht_nn, htv⟩
      refine ⟨(1 - δ) * t, ⟨mul_nonneg h1δ.le ht_nn, htv⟩, ?_⟩
      rw [inv_mul_cancel_left₀ h1δ.ne']
    · rintro ⟨s, ⟨hs_nn, htv⟩, rfl⟩
      refine ⟨mul_nonneg (inv_nonneg.mpr h1δ.le) hs_nn, ?_⟩
      simpa only [← mul_assoc, mul_inv_cancel₀ h1δ.ne', one_mul] using htv
  rw [Matrix.ctmcMixingTime_def, hset,
    sInf_image_mul_of_pos_of_bddBelow (inv_pos.mpr h1δ) hbdd,
    ← Matrix.ctmcMixingTime_def, inv_mul_eq_div]

/-- Continuous-time mixing-time scaling under `unlazyKernel δ` (`\label{lem:lazy-comparison}` (6)):
$t_{\mathrm{mix}}^Q(\varepsilon) = (1 - \delta)\,t_{\mathrm{mix}}^P(\varepsilon)$. -/
theorem ctmcMixingTime_unlazyKernel {κ : Kernel X X} [IsFiniteKernel κ]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (π : X → ℝ) (ε : ℝ) :
    (rateOneGenerator (unlazyKernel κ δ)).ctmcMixingTime π ε =
      (1 - δ) * (rateOneGenerator κ).ctmcMixingTime π ε := by
  let _ := isFiniteKernel_unlazyKernel hδ₀ hδ₁ hlazy
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have h := ctmcMixingTime_lazyKernel (unlazyKernel κ δ) hδ₀.le hδ₁ π ε
  rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy] at h
  rw [h, mul_div_cancel₀ _ h1δ]

end LazySemigroupScaling

/-! ### 3. Discrete-time mixing cutoff for $\delta$-lazy chains (`thm:discrete`) -/

section DiscreteCutoffBridges

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

omit [DecidableEq X] in
/-- Every probability measure on a finite discrete space yields a probability vector
`fun x ↦ π.real {x}`. -/
theorem isProbDist_measureReal (π : Measure X) [IsProbabilityMeasure π] :
    IsProbDist (fun x : X ↦ π.real {x}) :=
  ⟨fun _ ↦ measureReal_nonneg,
    by rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]⟩

omit [DecidableEq X] in
/-- A `κ`-invariant finite measure `π` gives a stationary vector `fun x ↦ π.real {x}` for the
real transition matrix `κ.toMatrix.map NNReal.toReal`. -/
theorem isStationaryMeasure_toMatrix {κ : Kernel X X} [IsFiniteKernel κ]
    {π : Measure X} [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    IsStationaryMeasure (κ.toMatrix.map NNReal.toReal) (fun x ↦ π.real {x}) := by
  classical
  rw [isStationaryMeasure_iff]
  have h0 := vecMul_toMatrix_sub_one_eq_zero hπ
  rw [rateOneGenerator_def, Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at h0
  exact h0

/-- Entrywise identification of the `k`-th power of the real transition matrix with
`((κ ^ k) x).real {y}`. -/
@[simp]
theorem toMatrix_map_toReal_pow_apply (κ : Kernel X X) [IsFiniteKernel κ] (k : ℕ) (x y : X) :
    ((κ.toMatrix.map NNReal.toReal ^ k) x y) = ((κ ^ k) x).real {y} := by
  have hmap : κ.toMatrix.map NNReal.toReal ^ k = (κ ^ k).toMatrix.map NNReal.toReal := by
    rw [toMatrix_pow]
    induction k with
    | zero => ext i j; by_cases hij : i = j <;> simp [hij]
    | succ m ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]
  rw [hmap, Matrix.map_apply, toMatrix_apply, Measure.real_def]
  rfl

end DiscreteCutoffBridges

section MainDiscreteCutoff

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nontrivial (X n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, DiscreteMeasurableSpace (X n)]
  {κ : ∀ n, Kernel (X n) (X n)} [∀ n, IsMarkovKernel (κ n)]
  [∀ n, IsIrreducible Measure.count (κ n)]

private lemma tendsto_atTop_of_pos_of_div_sqrt_tendsto_zero {a t : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ n, c ≤ a n) (ht_pos : ∀ᶠ n in atTop, 0 < t n)
    (hlim : Tendsto (fun n ↦ a n / Real.sqrt (t n)) atTop (𝓝 0)) :
    Tendsto t atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun M ↦ ?_
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM_le : M ≤ B := le_max_left M 1
  set δ : ℝ := c / (2 * Real.sqrt B)
  have hδ_pos : 0 < δ := div_pos hc (mul_pos zero_lt_two (Real.sqrt_pos.mpr hB_pos))
  filter_upwards [ht_pos, (tendsto_order.mp hlim).2 δ hδ_pos] with n hn_pos hn_lt
  have hsqrt_pos : 0 < Real.sqrt (t n) := Real.sqrt_pos.mpr hn_pos
  have hmul : c < δ * Real.sqrt (t n) := (ha n).trans_lt ((div_lt_iff₀ hsqrt_pos).mp hn_lt)
  have hsqrt_le : Real.sqrt B ≤ Real.sqrt (t n) := by
    have h1 : 2 * Real.sqrt B * c < c * Real.sqrt (t n) := by
      have h2 := mul_lt_mul_of_pos_left hmul (mul_pos zero_lt_two (Real.sqrt_pos.mpr hB_pos))
      rwa [show 2 * Real.sqrt B * (δ * Real.sqrt (t n)) = c * Real.sqrt (t n) by
        dsimp only [δ]; field_simp [(Real.sqrt_pos.mpr hB_pos).ne']] at h2
    have h3 : 2 * Real.sqrt B < Real.sqrt (t n) := lt_of_mul_lt_mul_left (by linarith) hc.le
    linarith [Real.sqrt_nonneg B]
  exact hM_le.trans ((Real.sq_sqrt hB_pos.le).symm.trans_le
    ((pow_le_pow_left₀ (Real.sqrt_nonneg B) hsqrt_le 2).trans_eq (Real.sq_sqrt hn_pos.le)))

private lemma discreteCutoff_unlazy_pipeline
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : ∀ n, IsLazyChain (κ n) δ)
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) :
    (HasMixingCutoff (fun n ε ↦
        (rateOneGenerator (unlazyKernel (κ n) δ)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦
          (rateOneGenerator (unlazyKernel (κ n) δ)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε /
            (((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε : ℝ))
          atTop (𝓝 (1 - δ))) := by
  let Q : ∀ n, Kernel (X n) (X n) := fun n ↦ unlazyKernel (κ n) δ
  let _ : ∀ n, IsMarkovKernel (Q n) := fun n ↦ isMarkovKernel_unlazyKernel hδ₀ hδ₁ (hlazy n)
  let _ : ∀ n, IsIrreducible Measure.count (Q n) :=
    fun n ↦ isIrreducible_unlazyKernel hδ₀ hδ₁ (hlazy n)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hπ_Q : ∀ n, (Q n).Invariant (π n) :=
    fun n ↦ (invariant_unlazyKernel_iff hδ₀ hδ₁ (hlazy n)).mpr (hπ n)
  have hBE_Q : ∀ n, 0 ≤ bakryEmeryCurvature (Q n) :=
    fun n ↦ (bakryEmeryCurvature_unlazyKernel_nonneg_iff hδ₀ hδ₁ (hlazy n)).mpr (hBE n)
  have hmain_Q : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (Q n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (Q n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (Q n))) *
          relaxationTime (Q n) (π n) /
          Real.sqrt ((rateOneGenerator (Q n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0) := by
    intro ε hε
    refine ⟨?_, ?_⟩
    · filter_upwards [(hmain ε hε).1] with n hn
      dsimp only [Q]
      rw [ctmcMixingTime_unlazyKernel hδ₀ hδ₁ (hlazy n)]
      exact mul_pos h1δ hn
    · refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
        (by simpa only [mul_zero] using (hmain ε hε).2.const_mul (Real.sqrt (1 - δ)))
      · have hlog := Real.log_nonneg (one_le_invMinOffDiag (Q n))
        have htrel := (relaxationTime_pos (hπ_Q n)).le
        positivity
      · dsimp only [Q]
        rw [returnPathBound_unlazyKernel hδ₀ hδ₁ (hlazy n),
          relaxationTime_unlazyKernel (hπ n) hδ₀ hδ₁ (hlazy n),
          ctmcMixingTime_unlazyKernel hδ₀ hδ₁ (hlazy n),
          Real.sqrt_mul h1δ.le]
        have hΔ_le := one_add_log_invMinOffDiag_unlazyKernel_le hδ₀ hδ₁ (hlazy n)
        have hlog_Q := Real.log_nonneg (one_le_invMinOffDiag (unlazyKernel (κ n) δ))
        have htrel_P := (relaxationTime_pos (hπ n)).le
        have hs1δ_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1δ
        have hnum_le :
            (returnPathBound (κ n) : ℝ) ^ 2 *
                (1 + Real.log (invMinOffDiag (unlazyKernel (κ n) δ))) *
                ((1 - δ) * relaxationTime (κ n) (π n)) ≤
              (1 - δ) * ((returnPathBound (κ n) : ℝ) ^ 2 *
                (1 + Real.log (invMinOffDiag (κ n))) *
                relaxationTime (κ n) (π n)) := by
          have hk2 : 0 ≤ (returnPathBound (κ n) : ℝ) ^ 2 := sq_nonneg _
          calc (returnPathBound (κ n) : ℝ) ^ 2 *
                  (1 + Real.log (invMinOffDiag (unlazyKernel (κ n) δ))) *
                  ((1 - δ) * relaxationTime (κ n) (π n))
              = (1 - δ) * ((returnPathBound (κ n) : ℝ) ^ 2 *
                  (1 + Real.log (invMinOffDiag (unlazyKernel (κ n) δ))) *
                  relaxationTime (κ n) (π n)) := by ring
            _ ≤ (1 - δ) * ((returnPathBound (κ n) : ℝ) ^ 2 *
                  (1 + Real.log (invMinOffDiag (κ n))) *
                  relaxationTime (κ n) (π n)) := by gcongr
        calc (returnPathBound (κ n) : ℝ) ^ 2 *
                (1 + Real.log (invMinOffDiag (unlazyKernel (κ n) δ))) *
                ((1 - δ) * relaxationTime (κ n) (π n)) /
                (Real.sqrt (1 - δ) * Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
                  (fun x ↦ (π n).real {x}) (1 - ε)))
            ≤ ((1 - δ) * ((returnPathBound (κ n) : ℝ) ^ 2 *
                (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n))) /
                (Real.sqrt (1 - δ) * Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
                  (fun x ↦ (π n).real {x}) (1 - ε))) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ = Real.sqrt (1 - δ) * ((returnPathBound (κ n) : ℝ) ^ 2 *
                (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n) /
                Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
                  (fun x ↦ (π n).real {x}) (1 - ε))) := by
              have h1δ_div : (1 - δ) / Real.sqrt (1 - δ) = Real.sqrt (1 - δ) :=
                (div_eq_iff hs1δ_pos.ne').mpr (Real.mul_self_sqrt h1δ.le).symm
              rw [mul_div_mul_comm, h1δ_div]
  have hQ_cut : HasMixingCutoff (fun n ε ↦
      (rateOneGenerator (Q n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) :=
    hasMixingCutoff_of_bakryEmeryCurvature_nonneg hπ_Q hBE_Q hmain_Q
  let P_mat : ∀ n, Matrix (X n) (X n) ℝ := fun n ↦ (κ n).toMatrix.map NNReal.toReal
  let Q_mat : ∀ n, Matrix (X n) (X n) ℝ := fun n ↦ (Q n).toMatrix.map NNReal.toReal
  let π_vec : ∀ n, X n → ℝ := fun n x ↦ (π n).real {x}
  have hQ_stoch : ∀ n, IsStochasticMatrix (Q_mat n) :=
    fun n ↦ isStochasticMatrix_toMatrix (Q n)
  have hπ_prob : ∀ n, IsProbDist (π_vec n) := fun n ↦ isProbDist_measureReal (π n)
  have hπ_stat : ∀ n, IsStationaryMeasure (Q_mat n) (π_vec n) :=
    fun n ↦ isStationaryMeasure_toMatrix (hπ_Q n)
  have hPQ : ∀ n, P_mat n = deltaLazyMatrix δ (Q_mat n) := fun n ↦ by
    simpa only [P_mat, Q_mat, Q, deltaLazyMatrix_def] using
      toMatrix_map_toReal_eq_add_unlazyKernel hδ₀ hδ₁ (hlazy n)
  have hQ_cont : HasContCutoff (fun n t ↦ (Q_mat n - 1).ctmcMaxTvDist (π_vec n) t)
      (fun n ↦ (Q_mat n - 1).ctmcMixingTime (π_vec n) (1 / 4)) := by
    refine hasContCutoff_ctmcMaxTvDist_of_ctmcMixingTime_ratio
      (fun n ↦ (hQ_stoch n).isMarkovGenerator_sub_one) hπ_prob
      (fun n ↦ (hπ_stat n).vecMul_sub_one_eq_zero) ?_ ?_ ?_
    · intro n ε hε
      simpa only [Q_mat, rateOneGenerator_def] using
        exists_ctmcMaxTvDist_le_of_spectralGap_pos_of_invariant (hπ_Q n)
          (real_singleton_pos_of_isIrreducible (hπ_Q n)) (spectralGap_pos_of_isIrreducible (hπ_Q n))
          hε
    · simpa only [Q_mat, rateOneGenerator_def] using
        tendsto_ctmcMixingTime_atTop_of_main_assumption hπ_Q hmain_Q
          (ε := 1 / 4) ⟨by norm_num, by norm_num⟩
    · intro ε hε
      simpa only [Q_mat, rateOneGenerator_def] using
        ((hasMixingCutoff_iff _).mp hQ_cut) ε hε.1 (by linarith [hε.2])
  refine ⟨hQ_cut, fun ε hε ↦ ?_⟩
  have hcsc := tendsto_ctmcMixingTime_div_mixingTime_of_eq_deltaLazyMatrix
    hQ_stoch hπ_prob hπ_stat hδ₀ hδ₁ hPQ hQ_cont hε.1 hε.2
  simpa only [Q_mat, P_mat, π_vec, rateOneGenerator_def] using hcsc

/-- Chen–Saloff-Coste asymptotic mixing-time ratio `\eqref{eq:CSC-ratio}` for the unlazied
continuous-time chain `Q = unlazyKernel κ δ` and the discrete-time $\delta$-lazy chain `κ`:
$t_{\mathrm{mix}}^{Q,(n)}(\varepsilon) / t_{\mathrm{mix}, d}^{(n)}(\varepsilon) \to 1 - \delta$ for
every $\varepsilon \in (0, 1)$. -/
theorem tendsto_ctmcMixingTime_unlazyKernel_div_discreteMixingTime
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : ∀ n, IsLazyChain (κ n) δ)
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦
        (rateOneGenerator (unlazyKernel (κ n) δ)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε /
          (((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε : ℝ))
      atTop (𝓝 (1 - δ)) :=
  (discreteCutoff_unlazy_pipeline hπ hδ₀ hδ₁ hlazy hBE hmain).2 ε hε

/-- Asymptotic equivalence between the continuous-time and
discrete-time mixing times of a $\delta$-lazy chain under `\label{thm:discrete}`:
$t_{\mathrm{mix}}^{(n)}(\varepsilon) / t_{\mathrm{mix}, d}^{(n)}(\varepsilon) \to 1$ for every
$\varepsilon \in (0, 1)$. -/
theorem tendsto_ctmcMixingTime_div_discreteMixingTime
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : ∀ n, IsLazyChain (κ n) δ)
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦
        (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε /
          (((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε : ℝ))
      atTop (𝓝 1) := by
  have h1δ_ne : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  have hcsc := tendsto_ctmcMixingTime_unlazyKernel_div_discreteMixingTime hπ hδ₀ hδ₁ hlazy hBE hmain
    hε
  have hmul := hcsc.const_mul (1 - δ)⁻¹
  rw [inv_mul_cancel₀ h1δ_ne] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [ctmcMixingTime_unlazyKernel hδ₀ hδ₁ (hlazy n), mul_div_assoc', inv_mul_cancel_left₀ h1δ_ne]

/-- **Theorem 1.3**: Discrete-time mixing-time cutoff for $\delta$-lazy
non-negatively curved finite irreducible Markov chains without symmetric transition support. -/
theorem hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : ∀ n, IsLazyChain (κ n) δ)
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) :
    HasDiscreteMixingCutoff (fun n ε ↦
      ((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε) := by
  obtain ⟨hQ_cut, hcsc⟩ := discreteCutoff_unlazy_pipeline hπ hδ₀ hδ₁ hlazy hBE hmain
  have h1δ_ne : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  rw [hasDiscreteMixingCutoff_iff]
  intro ε hε₀ hε₁
  have h1 := (hcsc ε ⟨hε₀, hε₁⟩).inv₀ h1δ_ne
  have h2 := ((hasMixingCutoff_iff _).mp hQ_cut) ε hε₀ hε₁
  have h3 := hcsc (1 - ε) ⟨sub_pos.mpr hε₁, by linarith⟩
  have hprod := (h1.mul h2).mul h3
  rw [mul_one, inv_mul_cancel₀ h1δ_ne] at hprod
  refine hprod.congr' ?_
  have hQ_top : Tendsto (fun n ↦ (rateOneGenerator (unlazyKernel (κ n) δ)).ctmcMixingTime
      (fun x ↦ (π n).real {x}) (1 - ε)) atTop atTop := by
    have hcont := tendsto_ctmcMixingTime_atTop_of_main_assumption hπ hmain
      (ε := 1 - ε) ⟨sub_pos.mpr hε₁, by linarith⟩
    refine (hcont.const_mul_atTop (sub_pos.mpr hδ₁)).congr fun n ↦ ?_
    rw [ctmcMixingTime_unlazyKernel hδ₀ hδ₁ (hlazy n)]
  have hQ_top_ε : Tendsto (fun n ↦ (rateOneGenerator (unlazyKernel (κ n) δ)).ctmcMixingTime
      (fun x ↦ (π n).real {x}) ε) atTop atTop := by
    have hcont := tendsto_ctmcMixingTime_atTop_of_main_assumption hπ hmain
      (ε := ε) ⟨hε₀, hε₁⟩
    refine (hcont.const_mul_atTop (sub_pos.mpr hδ₁)).congr fun n ↦ ?_
    rw [ctmcMixingTime_unlazyKernel hδ₀ hδ₁ (hlazy n)]
  filter_upwards [hQ_top.eventually (eventually_gt_atTop 0),
    hQ_top_ε.eventually (eventually_gt_atTop 0),
    (hcsc (1 - ε) ⟨sub_pos.mpr hε₁, by linarith⟩).eventually
      (Ioi_mem_nhds (half_lt_self (sub_pos.mpr hδ₁)))] with n hQ1 hQ2 hdt
  have hdt_ne : (((κ n).toMatrix.map NNReal.toReal).mixingTime
      (fun x ↦ (π n).real {x}) (1 - ε) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hdt
    linarith [sub_pos.mpr hδ₁]
  rw [inv_div]
  field_simp [hQ1.ne', hQ2.ne', hdt_ne]

/-- Specialization of `hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg` to
`stationaryDist`. -/
theorem hasDiscreteMixingCutoff_stationaryDist_of_bakryEmeryCurvature_nonneg
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : ∀ n, IsLazyChain (κ n) δ)
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime
          (fun x ↦ (stationaryDist (κ n)).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (stationaryDist (κ n)) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (stationaryDist (κ n)).real {x}) (1 - ε))) atTop (𝓝 0)) :
    HasDiscreteMixingCutoff (fun n ε ↦
      ((κ n).toMatrix.map NNReal.toReal).mixingTime
        (fun x ↦ (stationaryDist (κ n)).real {x}) ε) :=
  hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg
    (fun n ↦ invariant_stationaryDist (κ n)) hδ₀ hδ₁ hlazy hBE hmain

/-- When $|\mathcal{X}_{(n)}| \ge 3$ eventually, the unguarded asymptotic ratio assumption forces
eventual positivity of $t_{\mathrm{mix}}^{(n)}(1 - \varepsilon)$ and yields discrete-time cutoff
for $\delta$-lazy chains (`\label{thm:discrete}` without explicit positivity guard). -/
theorem hasDiscreteMixingCutoff_of_three_le_card
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hcard : ∀ᶠ n in atTop, 3 ≤ Fintype.card (X n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : ∀ n, IsLazyChain (κ n) δ)
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) :
    HasDiscreteMixingCutoff (fun n ε ↦
      ((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε) := by
  have hQ_cut := hasMixingCutoff_of_three_le_card hπ hcard hBE hmain
  have hhalf_top : Tendsto (fun n ↦ (rateOneGenerator (κ n)).ctmcMixingTime
      (fun x ↦ (π n).real {x}) (1 / 2)) atTop atTop := by
    have h512 := hmain (5 / 12) ⟨by norm_num, by norm_num⟩
    rw [show (1 : ℝ) - 5 / 12 = 7 / 12 by norm_num] at h512
    have hk_le : ∀ n, (1 / 2 : ℝ) ≤ (returnPathBound (κ n) : ℝ) ^ 2 *
        (1 + Real.log (invMinOffDiag (κ n))) * relaxationTime (κ n) (π n) := fun n ↦ by
      have hk : (1 : ℝ) ≤ returnPathBound (κ n) := by exact_mod_cast one_le_returnPathBound (κ n)
      have hlog : 0 ≤ Real.log (invMinOffDiag (κ n)) :=
        Real.log_nonneg (one_le_invMinOffDiag (κ n))
      have htrel := one_half_le_relaxationTime (hπ n)
      have h1 : (1 : ℝ) ≤ (returnPathBound (κ n) : ℝ) ^ 2 *
          (1 + Real.log (invMinOffDiag (κ n))) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk (n := 2)) (by linarith)
      nlinarith
    have h712_pos : ∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (7 / 12) := by
      filter_upwards [hcard] with n hn
      have hcard_r : (3 : ℝ) ≤ Fintype.card (X n) := by exact_mod_cast hn
      obtain ⟨x, hx⟩ : ∃ x : X n, (π n).real {x} ≤ 1 / (Fintype.card (X n) : ℝ) := by
        by_contra! hgt
        have hpos : (0 : ℝ) < Fintype.card (X n) := Nat.cast_pos.mpr Fintype.card_pos
        have hlt : ∑ _x : X n, (1 / (Fintype.card (X n) : ℝ)) < ∑ x : X n, (π n).real {x} :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hgt y
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hpos.ne',
          MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ] at hlt
        exact lt_irrefl 1 hlt
      have hx_lt : (π n).real {x} < 1 - (7 / 12 : ℝ) := by
        have h13 : (π n).real {x} ≤ 1 / 3 :=
          hx.trans (one_div_le_one_div_of_le (by norm_num) hcard_r)
        linarith
      have htv0 : 1 - (π n).real {x} ≤
          (rateOneGenerator (κ n)).ctmcMaxTvDist (fun y ↦ (π n).real {y}) 0 := by
        rw [Matrix.ctmcMaxTvDist_eq_sup']
        refine le_trans ?_ (Finset.le_sup'
          (fun z : X n ↦ tvDistVec (NormedSpace.exp ((0 : ℝ) • rateOneGenerator (κ n)) z)
            (fun y ↦ (π n).real {y})) (Finset.mem_univ x))
        rw [zero_smul, NormedSpace.exp_zero]
        have hsum_eq : ∑ y : X n, (1 : Matrix (X n) (X n) ℝ) x y = ∑ y : X n, (π n).real {y} := by
          rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
          simp [Matrix.one_apply]
        have hle := abs_sum_sub_le_tvDistVec hsum_eq ({x} : Finset (X n))
        rw [Finset.sum_singleton, Matrix.one_apply_eq] at hle
        exact (le_abs_self _).trans hle
      have hnn := Matrix.ctmcMixingTime_nonneg (rateOneGenerator (κ n))
        (fun y ↦ (π n).real {y}) (7 / 12)
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exfalso
        have hatt := Matrix.ctmcMaxTvDist_ctmcMixingTime_le
          (exists_ctmcMaxTvDist_le_of_spectralGap_pos_of_invariant (hπ n)
            (real_singleton_pos_of_isIrreducible (hπ n))
            (spectralGap_pos_of_isIrreducible (hπ n)) (by norm_num : (0 : ℝ) < 7 / 12))
        rw [← h0] at hatt
        linarith
      · exact hpos
    have h712_top := tendsto_atTop_of_pos_of_div_sqrt_tendsto_zero (by norm_num) hk_le h712_pos h512
    exact Filter.tendsto_atTop_mono (fun n ↦ ctmcMixingTime_le_of_le (hπ n)
      (by norm_num) (by norm_num)) h712_top
  have hmain_guard : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (π n) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0) := by
    intro ε hε
    refine ⟨?_, hmain ε hε⟩
    have hcut_rat := ((hasMixingCutoff_iff _).mp hQ_cut) (1 - ε)
      (by linarith [hε.2]) (by linarith [hε.1])
    rw [sub_sub_cancel] at hcut_rat
    filter_upwards [hcut_rat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hr
    by_contra! hle
    have h0 : (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε) = 0 :=
      le_antisymm hle (Matrix.ctmcMixingTime_nonneg _ _ _)
    rw [h0, zero_div] at hr
    linarith
  exact hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg hπ hδ₀ hδ₁ hlazy hBE hmain_guard

/-- Specialization of `hasDiscreteMixingCutoff_of_three_le_card` to `stationaryDist`. -/
theorem hasDiscreteMixingCutoff_stationaryDist_of_three_le_card
    (hcard : ∀ᶠ n in atTop, 3 ≤ Fintype.card (X n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : ∀ n, IsLazyChain (κ n) δ)
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦
        (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
          relaxationTime (κ n) (stationaryDist (κ n)) /
          Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
            (fun x ↦ (stationaryDist (κ n)).real {x}) (1 - ε))) atTop (𝓝 0)) :
    HasDiscreteMixingCutoff (fun n ε ↦
      ((κ n).toMatrix.map NNReal.toReal).mixingTime
        (fun x ↦ (stationaryDist (κ n)).real {x}) ε) :=
  hasDiscreteMixingCutoff_of_three_le_card
    (fun n ↦ invariant_stationaryDist (κ n)) hcard hδ₀ hδ₁ hlazy hBE hmain

/-- Discrete-time mixing cutoff under the state-space-size sufficient condition
`\eqref{eq:suff}` (`\label{prop:sufficient}` + `\label{thm:discrete}`). -/
theorem hasDiscreteMixingCutoff_of_card_sufficient
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : ∀ n, IsLazyChain (κ n) δ)
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hsuff : Tendsto (fun n ↦ relaxationTime (κ n) (π n) *
      Real.sqrt (((1 + (returnPathBound (κ n) : ℝ)) ^ 5 *
        (1 + Real.log (invMinOffDiag (κ n))) ^ 3) /
        Real.log (Fintype.card (X n) : ℝ))) atTop (𝓝 0)) :
    HasDiscreteMixingCutoff (fun n ε ↦
      ((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε) :=
  hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg hπ hδ₀ hδ₁ hlazy hBE
    (main_assumption_of_card_sufficient hπ hsuff)

/-- Specialization of `hasDiscreteMixingCutoff_of_card_sufficient` to `stationaryDist`. -/
theorem hasDiscreteMixingCutoff_stationaryDist_of_card_sufficient
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : ∀ n, IsLazyChain (κ n) δ)
    (hBE : ∀ n, 0 ≤ bakryEmeryCurvature (κ n))
    (hsuff : Tendsto (fun n ↦ relaxationTime (κ n) (stationaryDist (κ n)) *
      Real.sqrt (((1 + (returnPathBound (κ n) : ℝ)) ^ 5 *
        (1 + Real.log (invMinOffDiag (κ n))) ^ 3) /
        Real.log (Fintype.card (X n) : ℝ))) atTop (𝓝 0)) :
    HasDiscreteMixingCutoff (fun n ε ↦
      ((κ n).toMatrix.map NNReal.toReal).mixingTime
        (fun x ↦ (stationaryDist (κ n)).real {x}) ε) :=
  hasDiscreteMixingCutoff_of_card_sufficient
    (fun n ↦ invariant_stationaryDist (κ n)) hδ₀ hδ₁ hlazy hBE hsuff

end MainDiscreteCutoff

end Papers.arxiv_2609_28518

end
