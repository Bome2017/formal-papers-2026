module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36306.WithDensityBaire

import PaperLib.Topology.Compactification.Realcompact
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Bases
import Mathlib.Topology.Sion
import Mathlib.Topology.UrysohnsLemma

/-!
# Rainwater's Theorem for Compact Convex Sets of Baire Measures

Formalizes Section "Rainwater's theorem" of David Preiss's note *"A note on Rainwater's Theorem"*
(`arXiv:2609.36306`), under standard Lean axioms:

- Minimax separation lemma (`lemma_rn`): any two mutually singular weak*-compact convex sets
  $M, N \subseteq \mathcal{M}_s(X)$ can be uniformly $\varepsilon$-separated by a continuous
  function $g : X \to [0, 1]$, proved via Sion's minimax theorem (`Sion.minimax'`).
- Rainwater's theorem for compact convex sets of nonnegative Baire measures (`thm_r1`), producing
  disjoint $Z_\sigma$ carriers $B_M, B_N$, together with the singleton signed-measure
  specialization (`thm_r1_singleton`).
- Condition $(\star)$ (`SatisfiesStar`), asserting countable norm-attainability over
  $C(X, [-1, 1])$, and its three canonical instances (`satisfiesStar_of_subset_nonnegMeasures`,
  `satisfiesStar_singleton`, `satisfiesStar_of_separable_metric`).
- Rainwater's theorem for compact convex sets $M \subseteq \mathcal{M}_s(X)$ satisfying $(\star)$
  against compact convex $N \subseteq \mathcal{M}(X)$ (`thm_rl0`).

## Main declarations

- `lemma_rn`: uniform continuous $[0, 1]$-separation of mutually singular compact convex sets in
  $\mathcal{M}_s(X)$.
- `thm_r1`, `thm_r1_singleton`: disjoint $Z_\sigma$ separation for compact convex subsets of
  $\mathcal{M}(X)$ and for a single signed measure.
- `SatisfiesStar`, `satisfiesStar_of_subset_nonnegMeasures`, `satisfiesStar_singleton`,
  `satisfiesStar_of_separable_metric`: countable norming condition $(\star)$ and its three
  particular cases.
- `thm_rl0`: $Z_\sigma$ separation for compact convex $M \subseteq \mathcal{M}_s(X)$ satisfying
  $(\star)$ and compact convex $N \subseteq \mathcal{M}(X)$.

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:90-116` (Lemma `rn`): `lemma_rn`.
- `Remark_on_Rainwaters_Theorem.tex:121-135` (Theorem `r1`): `thm_r1`.
- `Remark_on_Rainwaters_Theorem.tex:137-139` (Singleton remark): `thm_r1_singleton`.
- `Remark_on_Rainwaters_Theorem.tex:145-154` (Condition `sm` and three cases): `SatisfiesStar`,
  `satisfiesStar_of_subset_nonnegMeasures`, `satisfiesStar_singleton`,
  `satisfiesStar_of_separable_metric`.
- `Remark_on_Rainwaters_Theorem.tex:159-191` (Theorem `rl0`): `thm_rl0`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Topology

namespace Papers.arxiv_2609_36306

/-! ### 1. Minimax separation lemma -/

section MinimaxLemma

variable {X : Type*} [TopologicalSpace X]

private def symmConvHull (S : Set (WeakSignedMeasure X)) : Set (WeakSignedMeasure X) :=
  {μ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ μ₁ ∈ S, ∃ μ₂ ∈ S, μ = t • μ₁ - (1 - t) • μ₂}

private lemma subset_symmConvHull {S : Set (WeakSignedMeasure X)} :
    S ⊆ symmConvHull S := fun μ hμ ↦
  ⟨1, ⟨zero_le_one, le_rfl⟩, μ, hμ, μ, hμ, by simp⟩

private lemma neg_mem_symmConvHull {S : Set (WeakSignedMeasure X)} {μ : WeakSignedMeasure X}
    (hμ : μ ∈ symmConvHull S) : -μ ∈ symmConvHull S := by
  rcases hμ with ⟨t, ⟨ht0, ht1⟩, μ₁, hμ₁, μ₂, hμ₂, rfl⟩
  refine ⟨1 - t, ⟨sub_nonneg.mpr ht1, sub_le_self 1 ht0⟩, μ₂, hμ₂, μ₁, hμ₁, ?_⟩
  simp [sub_sub_cancel, neg_sub]

private lemma isCompact_symmConvHull {S : Set (WeakSignedMeasure X)} (hS : IsCompact S) :
    IsCompact (symmConvHull S) := by
  let Φ : ℝ × WeakSignedMeasure X × WeakSignedMeasure X → WeakSignedMeasure X :=
    fun p ↦ p.1 • p.2.1 - (1 - p.1) • p.2.2
  have hcont : Continuous Φ :=
    (continuous_fst.smul (continuous_fst.comp continuous_snd)).sub
      ((continuous_const.sub continuous_fst).smul (continuous_snd.comp continuous_snd))
  have himg : Φ '' (Set.Icc (0 : ℝ) 1 ×ˢ (S ×ˢ S)) = symmConvHull S := by
    ext μ
    simp only [mem_image, Prod.exists, mem_prod, symmConvHull, mem_ofPred_eq, Φ]
    constructor
    · rintro ⟨t, μ₁, μ₂, ⟨ht, hμ₁, hμ₂⟩, rfl⟩
      exact ⟨t, ht, μ₁, hμ₁, μ₂, hμ₂, rfl⟩
    · rintro ⟨t, ht, μ₁, hμ₁, μ₂, hμ₂, rfl⟩
      exact ⟨t, μ₁, μ₂, ⟨ht, hμ₁, hμ₂⟩, rfl⟩
  rw [← himg]
  exact (isCompact_Icc.prod (hS.prod hS)).image hcont

private lemma convex_symmConvHull {S : Set (WeakSignedMeasure X)} (hS : Convex ℝ S) :
    Convex ℝ (symmConvHull S) := by
  rintro x ⟨t₁, ⟨ht₁0, ht₁1⟩, μ₁, hμ₁, μ₂, hμ₂, rfl⟩
    y ⟨t₂, ⟨ht₂0, ht₂1⟩, ν₁, hν₁, ν₂, hν₂, rfl⟩ a b ha hb hab
  let t : ℝ := a * t₁ + b * t₂
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by nlinarith
  have h1t : 1 - t = a * (1 - t₁) + b * (1 - t₂) := by dsimp [t]; linarith
  have hpos_part : ∃ ξ₁ ∈ S, t • ξ₁ = (a * t₁) • μ₁ + (b * t₂) • ν₁ := by
    rcases ht0.eq_or_lt with ht_eq | ht_pos
    · have hat₁ : a * t₁ = 0 := by dsimp [t] at ht_eq; nlinarith
      have hbt₂ : b * t₂ = 0 := by dsimp [t] at ht_eq; nlinarith
      exact ⟨μ₁, hμ₁, by simp [← ht_eq, hat₁, hbt₂]⟩
    · refine ⟨(a * t₁ / t) • μ₁ + (b * t₂ / t) • ν₁,
        hS hμ₁ hν₁ (by positivity) (by positivity) ?_, ?_⟩
      · rw [← add_div, show a * t₁ + b * t₂ = t from rfl, div_self ht_pos.ne']
      · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht_pos.ne',
          mul_div_cancel₀ _ ht_pos.ne']
  have hneg_part : ∃ ξ₂ ∈ S, (1 - t) • ξ₂ =
      (a * (1 - t₁)) • μ₂ + (b * (1 - t₂)) • ν₂ := by
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    rcases h1t_nn.eq_or_lt with h1t_eq | h1t_pos
    · have ha' : a * (1 - t₁) = 0 := by nlinarith [sub_nonneg.mpr ht₁1, sub_nonneg.mpr ht₂1]
      have hb' : b * (1 - t₂) = 0 := by nlinarith [sub_nonneg.mpr ht₁1, sub_nonneg.mpr ht₂1]
      exact ⟨μ₂, hμ₂, by simp [← h1t_eq, ha', hb']⟩
    · refine ⟨(a * (1 - t₁) / (1 - t)) • μ₂ + (b * (1 - t₂) / (1 - t)) • ν₂,
        hS hμ₂ hν₂ (by positivity) (by positivity) ?_, ?_⟩
      · rw [← add_div, ← h1t, div_self h1t_pos.ne']
      · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1t_pos.ne',
          mul_div_cancel₀ _ h1t_pos.ne']
  obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := hpos_part
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := hneg_part
  refine ⟨t, ⟨ht0, ht1⟩, ξ₁, hξ₁, ξ₂, hξ₂, ?_⟩
  rw [hξ₁_eq, hξ₂_eq]
  simp only [smul_sub, mul_smul]
  abel

private lemma mutuallySingular_symmConvHull {M N : Set (WeakSignedMeasure X)}
    (hperp : ∀ μ ∈ M, ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν)
    {μ' ν' : WeakSignedMeasure X} (hμ' : μ' ∈ symmConvHull M) (hν' : ν' ∈ symmConvHull N) :
    toSignedMeasureEquiv X μ' ⟂ᵥ toSignedMeasureEquiv X ν' := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rcases hμ' with ⟨t, -, μ₁, hμ₁, μ₂, hμ₂, rfl⟩
  rcases hν' with ⟨s, -, ν₁, hν₁, ν₂, hν₂, rfl⟩
  simp only [sub_eq_add_neg]
  refine VectorMeasure.MutuallySingular.add_left ?_ ?_
  · exact VectorMeasure.MutuallySingular.add_right
      (((hperp μ₁ hμ₁ ν₁ hν₁).smul_left t).smul_right s)
      ((((hperp μ₁ hμ₁ ν₂ hν₂).smul_left t).smul_right (1 - s)).neg_right)
  · exact VectorMeasure.MutuallySingular.add_right
      ((((hperp μ₂ hμ₂ ν₁ hν₁).smul_left (1 - t)).neg_left).smul_right s)
      (((((hperp μ₂ hμ₂ ν₂ hν₂).smul_left (1 - t)).neg_left).smul_right (1 - s)).neg_right)

private lemma exists_bcf_unitInterval_eval_lt {μ' ν' : WeakSignedMeasure X}
    (hperp : toSignedMeasureEquiv X μ' ⟂ᵥ toSignedMeasureEquiv X ν') {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : X →ᵇ ℝ, (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      evalBCF μ' (1 - g) + evalBCF ν' g < δ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let δ' : ℝ≥0∞ := ENNReal.ofReal (δ / 3)
  have hδ' : 0 < δ' := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hdisj, hZ₁_lt, hZ₂_lt⟩ :=
    exists_disjoint_zeroSets_of_mutuallySingular hperp hδ'
  obtain ⟨u₁, hu₁⟩ := TopologicalSpace.mem_zeroSets_iff_exists_unitInterval.mp hZ₁
  obtain ⟨u₂, hu₂⟩ := TopologicalSpace.mem_zeroSets_iff_exists_unitInterval.mp hZ₂
  have hden_pos : ∀ x : X, 0 < (u₁ x : ℝ) + (u₂ x : ℝ) := fun x ↦ by
    have h1 : (0 : ℝ) ≤ (u₁ x : ℝ) := (u₁ x).2.1
    have h2 : (0 : ℝ) ≤ (u₂ x : ℝ) := (u₂ x).2.1
    by_contra hle
    push Not at hle
    have hsum0 : (u₁ x : ℝ) + (u₂ x : ℝ) = 0 := le_antisymm hle (add_nonneg h1 h2)
    have hu10 : (u₁ x : ℝ) = 0 := by linarith
    have hu20 : (u₂ x : ℝ) = 0 := by linarith
    have hx1 : x ∈ Z₁ := by rw [hu₁]; exact Subtype.ext hu10
    have hx2 : x ∈ Z₂ := by rw [hu₂]; exact Subtype.ext hu20
    exact hdisj.notMem_of_mem_left hx1 hx2
  let gcont : C(X, ℝ) :=
    ⟨fun x ↦ (u₂ x : ℝ) / ((u₁ x : ℝ) + (u₂ x : ℝ)),
      (continuous_subtype_val.comp u₂.continuous).div
        ((continuous_subtype_val.comp u₁.continuous).add
          (continuous_subtype_val.comp u₂.continuous))
        fun x ↦ (hden_pos x).ne'⟩
  have hg_mem : ∀ x : X, gcont x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp only [gcont, ContinuousMap.coe_mk]
    have h1 : (0 : ℝ) ≤ (u₁ x : ℝ) := (u₁ x).2.1
    have h2 : (0 : ℝ) ≤ (u₂ x : ℝ) := (u₂ x).2.1
    exact ⟨div_nonneg h2 (hden_pos x).le, (div_le_one (hden_pos x)).mpr (by linarith)⟩
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound gcont 1 fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    have hx := hg_mem x
    have hy := hg_mem y
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hg_val : ∀ x, g x = gcont x := fun x ↦ rfl
  have hg_Z₁ : ∀ x ∈ Z₁, g x = 1 := fun x hx ↦ by
    rw [hu₁, mem_preimage, mem_singleton_iff] at hx
    have hux : (u₁ x : ℝ) = 0 := congrArg Subtype.val hx
    have hd : 0 < (u₂ x : ℝ) := by simpa [hux] using hden_pos x
    simp [hg_val, gcont, hux, div_self hd.ne']
  have hg_Z₂ : ∀ x ∈ Z₂, g x = 0 := fun x hx ↦ by
    rw [hu₂, mem_preimage, mem_singleton_iff] at hx
    have hux : (u₂ x : ℝ) = 0 := congrArg Subtype.val hx
    simp [hg_val, gcont, hux]
  refine ⟨g, fun x ↦ hg_mem x, ?_⟩
  let ρμ := (toSignedMeasureEquiv X μ').totalVariation
  let ρν := (toSignedMeasureEquiv X ν').totalVariation
  have hZ₁_meas : MeasurableSet Z₁ := measurableSet_baire_of_mem_zeroSets hZ₁
  have hZ₂_meas : MeasurableSet Z₂ := measurableSet_baire_of_mem_zeroSets hZ₂
  have hμ_le : evalBCF μ' (1 - g) ≤ ρμ.real Z₁ᶜ := by
    calc evalBCF μ' (1 - g)
        ≤ |evalBCF μ' (1 - g)| := le_abs_self _
      _ ≤ ∫ x, |(1 - g) x| ∂ρμ :=
          abs_baireSignedIntegral_le_totalVariation _ (integrable_bcf_totalVariation _ (1 - g))
      _ ≤ ∫ x, Z₁ᶜ.indicator 1 x ∂ρμ := by
          refine integral_mono (integrable_bcf_totalVariation _ (1 - g)).abs
            ((integrable_const (1 : ℝ)).indicator hZ₁_meas.compl) fun x ↦ ?_
          by_cases hx : x ∈ Z₁
          · simp [hx, hg_Z₁ x hx]
          · rw [indicator_of_mem hx, Pi.one_apply, FunLike.coe_sub,
              FunLike.coe_one, Pi.sub_apply, Pi.one_apply, hg_val x,
              abs_of_nonneg (sub_nonneg.mpr (hg_mem x).2)]
            linarith [(hg_mem x).1]
      _ = ρμ.real Z₁ᶜ := integral_indicator_one hZ₁_meas.compl
  have hν_le : evalBCF ν' g ≤ ρν.real Z₂ᶜ := by
    calc evalBCF ν' g
        ≤ |evalBCF ν' g| := le_abs_self _
      _ ≤ ∫ x, |g x| ∂ρν :=
          abs_baireSignedIntegral_le_totalVariation _ (integrable_bcf_totalVariation _ g)
      _ ≤ ∫ x, Z₂ᶜ.indicator 1 x ∂ρν := by
          refine integral_mono (integrable_bcf_totalVariation _ g).abs
            ((integrable_const (1 : ℝ)).indicator hZ₂_meas.compl) fun x ↦ ?_
          by_cases hx : x ∈ Z₂
          · simp [hx, hg_Z₂ x hx]
          · rw [indicator_of_mem hx, Pi.one_apply, hg_val x, abs_of_nonneg (hg_mem x).1]
            exact (hg_mem x).2
      _ = ρν.real Z₂ᶜ := integral_indicator_one hZ₂_meas.compl
  have hZ₁_real : ρμ.real Z₁ᶜ < δ / 3 := by
    rw [measureReal_def, ← ENNReal.ofReal_lt_ofReal_iff (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top ρμ Z₁ᶜ)]
    exact hZ₁_lt
  have hZ₂_real : ρν.real Z₂ᶜ < δ / 3 := by
    rw [measureReal_def, ← ENNReal.ofReal_lt_ofReal_iff (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top ρν Z₂ᶜ)]
    exact hZ₂_lt
  linarith

private lemma continuous_evalBCF_right (μ : WeakSignedMeasure X) :
    Continuous (fun g : X →ᵇ ℝ ↦ evalBCF μ g) :=
  (LinearMap.mkContinuous (bairePairing X (toSignedMeasureEquiv X μ))
    ((@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ)))
    fun g ↦ by simpa [Real.norm_eq_abs] using
      abs_baireSignedIntegral_le (toSignedMeasureEquiv X μ) g).continuous

/-- If $M, N \subseteq \mathcal{M}_s(X)$ are weak*-compact convex sets of mutually singular signed
Baire measures, then for every $\varepsilon > 0$ there exists a continuous function
$g : X \to [0, 1]$ such that $|\mu(1 - g)| < \varepsilon$ for all $\mu \in M$ and
$|\nu(g)| < \varepsilon$ for all $\nu \in N$. -/
theorem lemma_rn {M N : Set (WeakSignedMeasure X)}
    (hM_comp : IsCompact M) (hM_conv : Convex ℝ M)
    (hN_comp : IsCompact N) (hN_conv : Convex ℝ N)
    (hperp : ∀ μ ∈ M, ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X →ᵇ ℝ, (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ μ ∈ M, |evalBCF μ (1 - g)| < ε) ∧
      (∀ ν ∈ N, |evalBCF ν g| < ε) := by
  have heval_zero : ∀ σ : WeakSignedMeasure X, evalBCF σ 0 = 0 := fun σ ↦ by
    simpa using evalBCF_smul_bcf σ 0 0
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · exact ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ h ↦ False.elim h,
      fun ν _ ↦ by simpa [heval_zero] using hε⟩
  rcases N.eq_empty_or_nonempty with rfl | hN_ne
  · exact ⟨1, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      fun μ _ ↦ by simpa [sub_self, heval_zero] using hε, fun _ h ↦ False.elim h⟩
  let K : Set (WeakSignedMeasure X × WeakSignedMeasure X) :=
    symmConvHull M ×ˢ symmConvHull N
  let C : Set (X →ᵇ ℝ) := {g : X →ᵇ ℝ | ∀ x, g x ∈ Set.Icc (0 : ℝ) 1}
  let ψ : (WeakSignedMeasure X × WeakSignedMeasure X) → (X →ᵇ ℝ) → ℝ :=
    fun p g ↦ -(evalBCF p.1 (1 - g) + evalBCF p.2 g)
  let φ : (WeakSignedMeasure X × WeakSignedMeasure X) → (X →ᵇ ℝ) → EReal :=
    fun p g ↦ (ψ p g : EReal)
  have hK_ne : K.Nonempty :=
    (hM_ne.mono subset_symmConvHull).prod (hN_ne.mono subset_symmConvHull)
  have hK_conv : Convex ℝ K :=
    (convex_symmConvHull hM_conv).prod (convex_symmConvHull hN_conv)
  have hK_comp : IsCompact K :=
    (isCompact_symmConvHull hM_comp).prod (isCompact_symmConvHull hN_comp)
  have hC_conv : Convex ℝ C := fun g₁ hg₁ g₂ hg₂ a b ha hb hab x ↦ by
    simpa using convex_Icc (0 : ℝ) 1 (hg₁ x) (hg₂ x) ha hb hab
  have hφ_lsc : ∀ g ∈ C, LowerSemicontinuousOn (fun p ↦ φ p g) K := fun g _ ↦ by
    have hcont : Continuous (fun p : WeakSignedMeasure X × WeakSignedMeasure X ↦ φ p g) :=
      continuous_coe_real_ereal.comp
        (((continuous_evalBCF (1 - g)).comp continuous_fst).add
          ((continuous_evalBCF g).comp continuous_snd)).neg
    exact hcont.lowerSemicontinuous.lowerSemicontinuousOn K
  have hφ_qconv : ∀ g ∈ C, QuasiconvexOn ℝ K (fun p ↦ φ p g) := fun g _ ↦ by
    have hconv : ConvexOn ℝ K (fun p ↦ ψ p g) :=
      ⟨hK_conv, fun p₁ _ p₂ _ a b _ _ _ ↦ by
        dsimp [ψ]
        simp only [evalBCF_add, evalBCF_smul]
        linarith⟩
    exact hconv.quasiconvexOn.monotone_comp (g := Real.toEReal) EReal.orderEmbedding.monotone
  have hφ_usc : ∀ p ∈ K, UpperSemicontinuousOn (fun g ↦ φ p g) C := fun p _ ↦ by
    have hcont : Continuous (fun g : X →ᵇ ℝ ↦ φ p g) :=
      continuous_coe_real_ereal.comp
        (((continuous_evalBCF_right p.1).comp (continuous_const.sub continuous_id)).add
          (continuous_evalBCF_right p.2)).neg
    exact hcont.upperSemicontinuous.upperSemicontinuousOn C
  have hφ_qconc : ∀ p ∈ K, QuasiconcaveOn ℝ C (fun g ↦ φ p g) := fun p _ ↦ by
    have hconc : ConcaveOn ℝ C (fun g ↦ ψ p g) :=
      ⟨hC_conv, fun g₁ _ g₂ _ a b _ _ hab ↦ by
        dsimp [ψ]
        have h1 : (1 : X →ᵇ ℝ) - (a • g₁ + b • g₂) = a • (1 - g₁) + b • (1 - g₂) := by
          ext x
          simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_one,
            Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
          linear_combination -hab
        rw [h1, evalBCF_add_bcf, evalBCF_smul_bcf, evalBCF_smul_bcf,
          evalBCF_add_bcf, evalBCF_smul_bcf, evalBCF_smul_bcf]
        linarith⟩
    exact hconc.quasiconcaveOn.monotone_comp (g := Real.toEReal) EReal.orderEmbedding.monotone
  have hminimax : (⨅ p ∈ K, ⨆ g ∈ C, φ p g) = ⨆ g ∈ C, ⨅ p ∈ K, φ p g :=
    Sion.minimax' hK_ne hK_conv hK_comp hφ_lsc hφ_qconv hC_conv hφ_usc hφ_qconc
  have hsup_nonneg : (0 : EReal) ≤ ⨅ p ∈ K, ⨆ g ∈ C, φ p g := by
    refine le_iInf₂ fun p hp ↦ ?_
    have hp_perp : toSignedMeasureEquiv X p.1 ⟂ᵥ toSignedMeasureEquiv X p.2 :=
      mutuallySingular_symmConvHull hperp hp.1 hp.2
    by_contra hlt
    push Not at hlt
    match h_u : (⨆ g ∈ C, φ p g) with
    | ⊥ =>
      obtain ⟨g, hgC, _⟩ := exists_bcf_unitInterval_eval_lt hp_perp zero_lt_one
      have hle : φ p g ≤ ⨆ q ∈ C, φ p q := le_iSup₂ (f := fun q (_ : q ∈ C) ↦ φ p q) g hgC
      rw [h_u] at hle
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
    | (r : ℝ) =>
      rw [h_u] at hlt
      have hr : r < 0 := EReal.coe_lt_coe_iff.mp hlt
      obtain ⟨g, hgC, hgt⟩ := exists_bcf_unitInterval_eval_lt hp_perp (δ := -r / 2) (by linarith)
      have hle : φ p g ≤ ⨆ q ∈ C, φ p q := le_iSup₂ (f := fun q (_ : q ∈ C) ↦ φ p q) g hgC
      rw [h_u] at hle
      have hle' : ψ p g ≤ r := EReal.coe_le_coe_iff.mp hle
      dsimp [ψ] at hle'
      linarith
    | ⊤ =>
      rw [h_u] at hlt
      exact absurd hlt (not_lt_of_gt EReal.zero_lt_top)
  rw [hminimax] at hsup_nonneg
  have hneg_lt : ((-(ε / 2) : ℝ) : EReal) < ⨆ g ∈ C, ⨅ p ∈ K, φ p g :=
    (EReal.coe_lt_coe_iff.mpr (by linarith : -(ε / 2) < (0 : ℝ))).trans_le hsup_nonneg
  simp only [lt_iSup_iff] at hneg_lt
  obtain ⟨g, hgC, hlt_inf⟩ := hneg_lt
  have hbound : ∀ μ' ∈ symmConvHull M, ∀ ν' ∈ symmConvHull N,
      evalBCF μ' (1 - g) + evalBCF ν' g < ε := fun μ' hμ' ν' hν' ↦ by
    have hpK : (μ', ν') ∈ K := ⟨hμ', hν'⟩
    have hlt_p : ((-(ε / 2) : ℝ) : EReal) < φ (μ', ν') g :=
      hlt_inf.trans_le (biInf_le (fun q ↦ φ q g) hpK)
    have hlt_r : -(ε / 2) < ψ (μ', ν') g := EReal.coe_lt_coe_iff.mp hlt_p
    dsimp [ψ] at hlt_r
    linarith
  have habs_mem : ∀ {S : Set (WeakSignedMeasure X)} {σ : WeakSignedMeasure X},
      σ ∈ S → ∀ φ₀ : X →ᵇ ℝ,
        ∃ σ' ∈ symmConvHull S, evalBCF σ' φ₀ = |evalBCF σ φ₀| := fun {S σ} hσ φ₀ ↦ by
    by_cases hnn : 0 ≤ evalBCF σ φ₀
    · exact ⟨σ, subset_symmConvHull hσ, (abs_of_nonneg hnn).symm⟩
    · push Not at hnn
      exact ⟨-σ, neg_mem_symmConvHull (subset_symmConvHull hσ),
        by rw [evalBCF_neg, abs_of_neg hnn]⟩
  obtain ⟨μ₀, hμ₀⟩ := hM_ne
  obtain ⟨ν₀, hν₀⟩ := hN_ne
  refine ⟨g, hgC, fun μ hμ ↦ ?_, fun ν hν ↦ ?_⟩
  · obtain ⟨μ', hμ', hμ'_eq⟩ := habs_mem hμ (1 - g)
    obtain ⟨ν', hν', hν'_eq⟩ := habs_mem hν₀ g
    have h1 := hbound μ' hμ' ν' hν'
    have h2 : 0 ≤ |evalBCF ν₀ g| := abs_nonneg _
    linarith
  · obtain ⟨μ', hμ', hμ'_eq⟩ := habs_mem hμ₀ (1 - g)
    obtain ⟨ν', hν', hν'_eq⟩ := habs_mem hν g
    have h1 := hbound μ' hμ' ν' hν'
    have h2 : 0 ≤ |evalBCF μ₀ (1 - g)| := abs_nonneg _
    linarith

end MinimaxLemma

/-! ### 2. Rainwater's theorem for compact convex sets of nonnegative measures -/

section NonnegRainwater

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
private lemma biInter_ge_eq_iInter_add (Z : ℕ → Set X) (k : ℕ) :
    (⋂ n ≥ k, Z n) = ⋂ m : ℕ, Z (k + m) := by
  ext x
  simp only [mem_iInter]
  exact ⟨fun h m ↦ h (k + m) (Nat.le_add_right k m),
    fun h n hn ↦ by simpa [Nat.add_sub_of_le hn] using h (n - k)⟩

private lemma isZSigma_liminf_zeroSets {Z : ℕ → Set X}
    (hZ : ∀ n, Z n ∈ TopologicalSpace.zeroSets X) :
    IsZSigma (⋃ k : ℕ, ⋂ n ≥ k, Z n) := by
  rw [isZSigma_iff]
  refine ⟨fun k ↦ ⋂ n ≥ k, Z n, fun k ↦ ?_, rfl⟩
  dsimp only
  rw [biInter_ge_eq_iInter_add]
  exact TopologicalSpace.iInter_mem_zeroSets fun m ↦ hZ (k + m)

private lemma measure_compl_liminf_eq_zero (ρ : @Measure X (TauCeti.baire X))
    [@IsFiniteMeasure X (TauCeti.baire X) ρ] {Z : ℕ → Set X}
    (hbound : ∀ n : ℕ, ρ.real (Z n)ᶜ ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    ρ (⋃ k : ℕ, ⋂ n ≥ k, Z n)ᶜ = 0 := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hZ_enn : ∀ n : ℕ, ρ (Z n)ᶜ ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ (Z n)ᶜ)]
    calc ENNReal.ofReal (ρ.real (Z n)ᶜ)
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := ENNReal.ofReal_le_ofReal (hbound n)
      _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
          rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat]
  have htsum_one : ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1) = 1 := by
    rw [ENNReal.tsum_geometric_add_one]
    have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      calc (1 : ℝ≥0∞) - 2⁻¹ = (2⁻¹ + 2⁻¹) - 2⁻¹ := by
            rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
        _ = 2⁻¹ := ENNReal.add_sub_cancel_right (by simp)
    rw [hhalf, inv_inv, ENNReal.inv_mul_cancel (by simp) (by simp)]
  have htail : ∀ k : ℕ, ρ (⋃ j : ℕ, ⋂ n ≥ j, Z n)ᶜ ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    have hsub : (⋃ j : ℕ, ⋂ n ≥ j, Z n)ᶜ ⊆ ⋃ m : ℕ, (Z (k + m))ᶜ := by
      intro x hx
      simp only [compl_iUnion, mem_iInter] at hx
      have hxk := hx k
      rw [biInter_ge_eq_iInter_add, compl_iInter] at hxk
      exact hxk
    calc ρ (⋃ j : ℕ, ⋂ n ≥ j, Z n)ᶜ
        ≤ ρ (⋃ m : ℕ, (Z (k + m))ᶜ) := measure_mono hsub
      _ ≤ ∑' m : ℕ, ρ (Z (k + m))ᶜ := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + m + 1) := tsum_le_tsum fun m ↦ hZ_enn (k + m)
      _ = (2⁻¹ : ℝ≥0∞) ^ k * ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
          simp_rw [Nat.add_assoc, pow_add]
          exact ENNReal.tsum_mul_left
      _ = (2⁻¹ : ℝ≥0∞) ^ k := by rw [htsum_one, mul_one]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  have htend : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.mp htend (ε : ℝ≥0∞) (by exact_mod_cast hε)
  exact (htail k).trans (by simpa using hk k le_rfl)

private lemma markov_compl_le_of_evalBCF_lt {μ : WeakSignedMeasure X} (hμ : μ ∈ nonnegMeasures X)
    {φ : X →ᵇ ℝ} (hφ_nn : ∀ x, 0 ≤ φ x) {n : ℕ}
    (heval : evalBCF μ φ ≤ (1 / 4 : ℝ) ^ (n + 1)) :
    (nonnegToMeasure hμ).real {x : X | φ x ≤ (1 / 2 : ℝ) ^ (n + 1)}ᶜ ≤
      (1 / 2 : ℝ) ^ (n + 1) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let ρ := nonnegToMeasure hμ
  have _ : IsFiniteMeasure ρ := isFiniteMeasure_nonnegToMeasure hμ
  let Z : Set X := {x : X | φ x ≤ (1 / 2 : ℝ) ^ (n + 1)}
  have hZ_zero : Z ∈ TopologicalSpace.zeroSets X :=
    TopologicalSpace.preimage_Iic_mem_zeroSets ⟨φ, φ.continuous⟩ _
  have hZ_meas : MeasurableSet Z := measurableSet_baire_of_mem_zeroSets hZ_zero
  have heval_eq : evalBCF μ φ = ∫ x, φ x ∂ρ := by
    rw [evalBCF_apply, baireSignedIntegral_def, mem_nonnegMeasures_iff_negPart_eq_zero.mp hμ,
      integral_zero_measure, sub_zero]
    rfl
  have hind_le : ((1 / 2 : ℝ) ^ (n + 1)) * ρ.real Zᶜ ≤ ∫ x, φ x ∂ρ := by
    calc ((1 / 2 : ℝ) ^ (n + 1)) * ρ.real Zᶜ
        = ∫ x, ((1 / 2 : ℝ) ^ (n + 1)) * Zᶜ.indicator 1 x ∂ρ := by
          rw [integral_const_mul, integral_indicator_one hZ_meas.compl]
      _ ≤ ∫ x, φ x ∂ρ := by
          refine integral_mono
            (((integrable_const (1 : ℝ)).indicator hZ_meas.compl).const_mul _)
            (integrable_bcf_of_isFiniteMeasure ρ φ) fun x ↦ ?_
          by_cases hx : x ∈ Z
          · simp [hx, hφ_nn x]
          · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
            exact le_of_lt (not_le.mp hx)
  have hquarter : (1 / 4 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) := by
    rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  nlinarith

/-- Variant of Rainwater's theorem for two compact convex sets of nonnegative Baire measures: if
$M, N \subseteq \mathcal{M}(X)$ are weak*-compact convex sets with $\mu \perp \nu$ for all
$\mu \in M$ and $\nu \in N$, then there exist disjoint $Z_\sigma$ sets $B_M, B_N \subseteq X$
such that every $\mu \in M$ sits on $B_M$ and every $\nu \in N$ sits on $B_N$. -/
theorem thm_r1 {M N : Set (WeakSignedMeasure X)}
    (hM_sub : M ⊆ nonnegMeasures X) (hM_comp : IsCompact M) (hM_conv : Convex ℝ M)
    (hN_sub : N ⊆ nonnegMeasures X) (hN_comp : IsCompact N) (hN_conv : Convex ℝ N)
    (hperp : ∀ μ ∈ M, ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν) :
    ∃ B_M B_N : Set X, IsZSigma B_M ∧ IsZSigma B_N ∧ Disjoint B_M B_N ∧
      (∀ μ ∈ M, SitsOn (toSignedMeasureEquiv X μ) B_M) ∧
      (∀ ν ∈ N, SitsOn (toSignedMeasureEquiv X ν) B_N) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  choose g hg_mem hg_M hg_N using fun n : ℕ ↦
    lemma_rn hM_comp hM_conv hN_comp hN_conv hperp (ε := (1 / 4 : ℝ) ^ (n + 1)) (by positivity)
  let E : ℕ → Set X := fun n ↦ {x : X | 1 - (1 / 2 : ℝ) ^ (n + 1) ≤ g n x}
  let F : ℕ → Set X := fun n ↦ {x : X | g n x ≤ (1 / 2 : ℝ) ^ (n + 1)}
  have hE_eq : ∀ n, E n = {x : X | (1 - g n) x ≤ (1 / 2 : ℝ) ^ (n + 1)} := fun n ↦ by
    ext x
    simp only [E, mem_ofPred_eq, FunLike.coe_sub, FunLike.coe_one, Pi.sub_apply, Pi.one_apply]
    constructor <;> intro h <;> linarith
  have hE_zero : ∀ n, E n ∈ TopologicalSpace.zeroSets X := fun n ↦
    TopologicalSpace.preimage_Ici_mem_zeroSets ⟨g n, (g n).continuous⟩ _
  have hF_zero : ∀ n, F n ∈ TopologicalSpace.zeroSets X := fun n ↦
    TopologicalSpace.preimage_Iic_mem_zeroSets ⟨g n, (g n).continuous⟩ _
  let B_M : Set X := ⋃ k : ℕ, ⋂ n ≥ k, E n
  let B_N : Set X := ⋃ k : ℕ, ⋂ n ≥ k, F n
  have hBM_z : IsZSigma B_M := isZSigma_liminf_zeroSets hE_zero
  have hBN_z : IsZSigma B_N := isZSigma_liminf_zeroSets hF_zero
  have hdisj : Disjoint B_M B_N := by
    rw [Set.disjoint_left]
    intro x hxM hxN
    simp only [B_M, B_N, mem_iUnion, mem_iInter] at hxM hxN
    obtain ⟨k₁, hk₁⟩ := hxM
    obtain ⟨k₂, hk₂⟩ := hxN
    let n := max (max k₁ k₂) 1
    have hEn : 1 - (1 / 2 : ℝ) ^ (n + 1) ≤ g n x :=
      hk₁ n ((le_max_left k₁ k₂).trans (le_max_left _ 1))
    have hFn : g n x ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      hk₂ n ((le_max_right k₁ k₂).trans (le_max_left _ 1))
    have hn1 : 1 ≤ n := le_max_right _ 1
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hn1 1)
    norm_num at hpow
    linarith
  refine ⟨B_M, B_N, hBM_z, hBN_z, hdisj, fun μ hμ ↦ ?_, fun ν hν ↦ ?_⟩
  · have hμ_nn : μ ∈ nonnegMeasures X := hM_sub hμ
    rw [sitsOn_iff_totalVariation_compl]
    refine ⟨hBM_z.measurableSet_baire, ?_⟩
    change (toSignedMeasureEquiv X μ).totalVariation B_Mᶜ = 0
    rw [totalVariation_eq_nonnegToMeasure hμ_nn]
    have := isFiniteMeasure_nonnegToMeasure hμ_nn
    refine measure_compl_liminf_eq_zero (nonnegToMeasure hμ_nn) fun n ↦ ?_
    rw [hE_eq n]
    refine markov_compl_le_of_evalBCF_lt hμ_nn
      (fun x ↦ sub_nonneg.mpr (hg_mem n x).2) ?_
    exact (le_abs_self _).trans (hg_M n μ hμ).le
  · have hν_nn : ν ∈ nonnegMeasures X := hN_sub hν
    rw [sitsOn_iff_totalVariation_compl]
    refine ⟨hBN_z.measurableSet_baire, ?_⟩
    change (toSignedMeasureEquiv X ν).totalVariation B_Nᶜ = 0
    rw [totalVariation_eq_nonnegToMeasure hν_nn]
    have := isFiniteMeasure_nonnegToMeasure hν_nn
    refine measure_compl_liminf_eq_zero (nonnegToMeasure hν_nn) fun n ↦ ?_
    refine markov_compl_le_of_evalBCF_lt hν_nn (fun x ↦ (hg_mem n x).1) ?_
    exact (le_abs_self _).trans (hg_N n ν hν).le

/-- Classical Rainwater's theorem for a single signed Baire measure $\mu \in \mathcal{M}_s(X)$ and
a weak*-compact convex set $N \subseteq \mathcal{M}(X)$, obtained from `thm_r1` by replacing
$\mu$ with $|\mu|$. -/
theorem thm_r1_singleton (μ : WeakSignedMeasure X) {N : Set (WeakSignedMeasure X)}
    (hN_sub : N ⊆ nonnegMeasures X) (hN_comp : IsCompact N) (hN_conv : Convex ℝ N)
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν) :
    ∃ B_M B_N : Set X, IsZSigma B_M ∧ IsZSigma B_N ∧ Disjoint B_M B_N ∧
      SitsOn (toSignedMeasureEquiv X μ) B_M ∧
      (∀ ν ∈ N, SitsOn (toSignedMeasureEquiv X ν) B_N) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let ρ := (toSignedMeasureEquiv X μ).totalVariation
  let μ_abs : WeakSignedMeasure X := ofFiniteBaireMeasure ρ
  have hjd : (@Measure.toSignedMeasure X (TauCeti.baire X) ρ _).totalVariation = ρ := by
    have h := SignedMeasure.toJordanDecomposition_eq
      (s := @Measure.toSignedMeasure X (TauCeti.baire X) ρ _)
      (j := ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩)
      (by simp [JordanDecomposition.toSignedMeasure])
    change (@Measure.toSignedMeasure X (TauCeti.baire X) ρ _).toJordanDecomposition.posPart +
      (@Measure.toSignedMeasure X (TauCeti.baire X) ρ _).toJordanDecomposition.negPart = ρ
    rw [h]
    simp
  have hperp' : ∀ m ∈ ({μ_abs} : Set (WeakSignedMeasure X)), ∀ ν ∈ N,
      toSignedMeasureEquiv X m ⟂ᵥ toSignedMeasureEquiv X ν := by
    rintro m rfl ν hν
    rw [SignedMeasure.mutuallySingular_iff]
    change (@Measure.toSignedMeasure X (TauCeti.baire X) ρ _).totalVariation ⟂ₘ _
    rw [hjd, ← SignedMeasure.mutuallySingular_iff]
    exact hperp ν hν
  obtain ⟨B_M, B_N, hBM, hBN, hdisj, hM_sits, hN_sits⟩ :=
    thm_r1 (Set.singleton_subset_iff.mpr (ofFiniteBaireMeasure_mem_nonnegMeasures _))
      isCompact_singleton (convex_singleton μ_abs) hN_sub hN_comp hN_conv hperp'
  refine ⟨B_M, B_N, hBM, hBN, hdisj, ?_, hN_sits⟩
  have hsits := sitsOn_iff_totalVariation_compl.mp (hM_sits μ_abs rfl)
  rw [sitsOn_iff_totalVariation_compl]
  refine ⟨hsits.1, ?_⟩
  simpa [μ_abs, ofFiniteBaireMeasure_def, hjd] using hsits.2

end NonnegRainwater

/-! ### 3. Condition $(\star)$ and its three canonical cases -/

section ConditionStar

variable {X : Type*} [TopologicalSpace X]

/-- Condition $(\star)$ on a subset $M \subseteq \mathcal{M}_s(X)$: there exists a countable set
$H \subseteq C(X, [-1, 1])$ such that $|\mu|(X) = \sup\{\mu(h) : h \in H\}$ for every
$\mu \in M$. -/
def SatisfiesStar (M : Set (WeakSignedMeasure X)) : Prop :=
  ∃ H : Set (X →ᵇ ℝ), H.Countable ∧ (∀ h ∈ H, ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∀ μ ∈ M, IsLUB {y : ℝ | ∃ h ∈ H, evalBCF μ h = y}
      (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ))

/-- Definitional formula for `SatisfiesStar`. -/
theorem satisfiesStar_def (M : Set (WeakSignedMeasure X)) :
    SatisfiesStar M ↔
      ∃ H : Set (X →ᵇ ℝ), H.Countable ∧ (∀ h ∈ H, ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ μ ∈ M, IsLUB {y : ℝ | ∃ h ∈ H, evalBCF μ h = y}
          (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ)) :=
  Iff.rfl

/-- Characterization of `SatisfiesStar`. -/
@[simp, grind =]
theorem satisfiesStar_iff {M : Set (WeakSignedMeasure X)} :
    SatisfiesStar M ↔
      ∃ H : Set (X →ᵇ ℝ), H.Countable ∧ (∀ h ∈ H, ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ μ ∈ M, IsLUB {y : ℝ | ∃ h ∈ H, evalBCF μ h = y}
          (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ)) :=
  Iff.rfl

/-- `SatisfiesStar` passes to subsets. -/
theorem SatisfiesStar.mono {M₁ M₂ : Set (WeakSignedMeasure X)} (hsub : M₁ ⊆ M₂)
    (h : SatisfiesStar M₂) : SatisfiesStar M₁ := by
  rcases h with ⟨H, hH_cnt, hH_bdd, hH_lub⟩
  exact ⟨H, hH_cnt, hH_bdd, fun μ hμ ↦ hH_lub μ (hsub hμ)⟩

/-- First canonical case of $(\star)$: every subset $M \subseteq \mathcal{M}(X)$ of nonnegative
Baire measures satisfies `SatisfiesStar M` (witnessed by $H = \{1\}$). -/
theorem satisfiesStar_of_subset_nonnegMeasures {M : Set (WeakSignedMeasure X)}
    (hM : M ⊆ nonnegMeasures X) : SatisfiesStar M := by
  let _ : MeasurableSpace X := TauCeti.baire X
  refine ⟨{(1 : X →ᵇ ℝ)}, Set.countable_singleton 1,
    fun h hh x ↦ by rw [mem_singleton_iff.mp hh]; exact ⟨by norm_num, le_rfl⟩,
    fun μ hμ ↦ ?_⟩
  have hμ_nn : μ ∈ nonnegMeasures X := hM hμ
  have hset : {y : ℝ | ∃ h ∈ ({(1 : X →ᵇ ℝ)} : Set (X →ᵇ ℝ)), evalBCF μ h = y} =
      {evalBCF μ 1} := by
    ext y; simp
  have hnorm : (toSignedMeasureEquiv X μ).radonNorm = evalBCF μ 1 := by
    rw [SignedMeasure.radonNorm_def, totalVariation_eq_nonnegToMeasure hμ_nn, evalBCF_apply,
      baireSignedIntegral_def, mem_nonnegMeasures_iff_negPart_eq_zero.mp hμ_nn,
      integral_zero_measure, sub_zero, nonnegToMeasure_def]
    change _ = ∫ _ : X, (1 : ℝ) ∂_
    simp
  rw [hset, hnorm]
  exact isLUB_singleton

/-- Second canonical case of $(\star)$: every singleton $\{\mu\} \subseteq \mathcal{M}_s(X)$
satisfies `SatisfiesStar {μ}`. -/
theorem satisfiesStar_singleton (μ : WeakSignedMeasure X) : SatisfiesStar {μ} := by
  have hlub := isLUB_evalBCF_unitBall μ
  have hex : ∀ n : ℕ, ∃ h : X →ᵇ ℝ, (∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) ∧
      (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ)) -
        1 / ((n : ℝ) + 1) < evalBCF μ h := fun n ↦ by
    have hlt : (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ)) -
        1 / ((n : ℝ) + 1) <
        @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X μ) :=
      sub_lt_self _ (by positivity)
    obtain ⟨y, ⟨h, hh, rfl⟩, hy⟩ := (lt_isLUB_iff hlub).mp hlt
    exact ⟨h, hh, hy⟩
  choose h_seq hh_mem hh_gt using hex
  refine ⟨Set.range h_seq, Set.countable_range h_seq, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ x
    exact hh_mem n x
  · intro μ' hμ'
    rw [mem_singleton_iff.mp hμ']
    constructor
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact hlub.1 ⟨h_seq n, hh_mem n, rfl⟩
    · intro u hu
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have h1 := hh_gt n
      have h2 : evalBCF μ (h_seq n) ≤ u := hu ⟨h_seq n, ⟨n, rfl⟩, rfl⟩
      linarith

end ConditionStar

section SeparableMetricStar

/-- Third canonical case of $(\star)$: when $X$ is a separable (pseudo)metric space, every subset
$M \subseteq \mathcal{M}_s(X)$ satisfies `SatisfiesStar M`, witnessed by Urysohn functions for
pairs of finite unions from a countable topological basis with disjoint closures. -/
theorem satisfiesStar_of_separable_metric {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    (M : Set (WeakSignedMeasure X)) : SatisfiesStar M := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨b₀, hb₀_cnt, -, hb₀_basis⟩ := TopologicalSpace.exists_countable_basis (α := X)
  have : Countable b₀ := hb₀_cnt.to_subtype
  let B : Finset b₀ → Set X := fun s ↦ ⋃ u ∈ s, (u : Set X)
  let P := {p : Finset b₀ × Finset b₀ // Disjoint (closure (B p.1)) (closure (B p.2))}
  have hury : ∀ p : P, ∃ h : X →ᵇ ℝ, (∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ B p.1.1, h x = 1) ∧ (∀ x ∈ B p.1.2, h x = -1) := fun p ↦ by
    obtain ⟨f, hf0, hf1, hf_mem⟩ :=
      exists_continuous_zero_one_of_isClosed (s := closure (B p.1.2)) (t := closure (B p.1.1))
        isClosed_closure isClosed_closure p.2.symm
    let hcont : C(X, ℝ) := ⟨fun x ↦ 2 * f x - 1, (continuous_const.mul f.continuous).sub
      continuous_const⟩
    have hh_mem : ∀ x : X, hcont x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦ by
      dsimp only [hcont, ContinuousMap.coe_mk]
      exact ⟨by linarith [(hf_mem x).1], by linarith [(hf_mem x).2]⟩
    let h : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound hcont 2 fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(hh_mem x).1, (hh_mem y).2], by linarith [(hh_mem x).2, (hh_mem y).1]⟩
    refine ⟨h, hh_mem, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · change 2 * f x - 1 = 1
      rw [hf1 (subset_closure hx)]; norm_num
    · change 2 * f x - 1 = -1
      rw [hf0 (subset_closure hx)]; norm_num
  choose hP hhP_mem hhP_pos hhP_neg using hury
  have hex_finset : ∀ (ρ : Measure X) [IsFiniteMeasure ρ] {U : Set X}, IsOpen U →
      ∀ {η : ℝ≥0∞}, 0 < η → ∃ s : Finset b₀, B s ⊆ U ∧ ρ (U \ B s) ≤ η := by
    intro ρ _ U hU η hη
    let S := {u : b₀ // (u : Set X) ⊆ U}
    have hU_eq : U = ⋃ u : S, (u.1 : Set X) := by
      ext x
      simp only [mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨u, hxu⟩ ↦ u.2 hxu⟩
      obtain ⟨v, hv_b, hxv, hvU⟩ := hb₀_basis.exists_subset_of_mem_open hx hU
      exact ⟨⟨⟨v, hv_b⟩, hvU⟩, hxv⟩
    rcases isEmpty_or_nonempty S with hS_emp | hS_ne
    · have hU_empty : U = ∅ := by simpa using hU_eq
      exact ⟨∅, by simp [B], by simp [hU_empty]⟩
    · obtain ⟨e, he⟩ := exists_surjective_nat S
      let s_seq : ℕ → Finset b₀ := fun N ↦ (Finset.range N).image (fun k ↦ (e k).1)
      have hs_sub : ∀ N, B (s_seq N) ⊆ U := fun N x hx ↦ by
        simp only [B, s_seq, Finset.mem_image, Finset.mem_range, mem_iUnion] at hx
        rcases hx with ⟨u, ⟨k, -, rfl⟩, hxu⟩
        exact (e k).2 hxu
      have hs_mono : Monotone (fun N ↦ B (s_seq N)) := fun m n hmn x hx ↦ by
        simp only [B, s_seq, Finset.mem_image, Finset.mem_range, mem_iUnion] at hx ⊢
        rcases hx with ⟨u, ⟨k, hk, rfl⟩, hxu⟩
        exact ⟨_, ⟨k, hk.trans_le hmn, rfl⟩, hxu⟩
      have hdiff_anti : Antitone (fun N ↦ U \ B (s_seq N)) := fun m n hmn ↦
        sdiff_subset_sdiff Subset.rfl (hs_mono hmn)
      have hiInter : (⋂ N : ℕ, U \ B (s_seq N)) = ∅ := by
        ext x
        simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
        intro hx
        have hxU : x ∈ U := (hx 0).1
        rw [hU_eq, mem_iUnion] at hxU
        obtain ⟨u, hxu⟩ := hxU
        obtain ⟨k, rfl⟩ := he u
        refine (hx (k + 1)).2 ?_
        simp only [B, s_seq, Finset.mem_image, Finset.mem_range, mem_iUnion]
        exact ⟨(e k).1, ⟨k, Nat.lt_succ_self k, rfl⟩, hxu⟩
      have hmeas : ∀ N, NullMeasurableSet (U \ B (s_seq N)) ρ := fun N ↦ by
        have hB_open : IsOpen (B (s_seq N)) :=
          isOpen_biUnion fun u _ ↦ hb₀_basis.isOpen u.2
        have hU_m : MeasurableSet[TauCeti.baire X] U := by
          rw [baire_eq_borel X]; exact MeasurableSpace.measurableSet_generateFrom hU
        have hB_m : MeasurableSet[TauCeti.baire X] (B (s_seq N)) := by
          rw [baire_eq_borel X]; exact MeasurableSpace.measurableSet_generateFrom hB_open
        exact (hU_m.diff hB_m).nullMeasurableSet
      have htend : Tendsto (fun N ↦ ρ (U \ B (s_seq N))) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop hmeas hdiff_anti ⟨0, measure_ne_top ρ _⟩
        rwa [hiInter, measure_empty] at h
      obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htend η hη
      exact ⟨s_seq N, hs_sub N, hN N le_rfl⟩
  refine ⟨Set.range hP, Set.countable_range hP, ?_, fun μ _ ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩ x
    exact hhP_mem p x
  · have hlub_all := isLUB_evalBCF_unitBall μ
    constructor
    · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact hlub_all.1 ⟨hP p, hhP_mem p, rfl⟩
    · intro u hu
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let σ := toSignedMeasureEquiv X μ
      let νp := σ.toJordanDecomposition.posPart
      let νn := σ.toJordanDecomposition.negPart
      let η : ℝ≥0∞ := ENNReal.ofReal (ε / 12)
      have hη : 0 < η := ENNReal.ofReal_pos.mpr (by positivity)
      have hjp : (@Measure.toSignedMeasure X (TauCeti.baire X) νp _).totalVariation = νp := by
        have hjd := SignedMeasure.toJordanDecomposition_eq
          (s := @Measure.toSignedMeasure X (TauCeti.baire X) νp _)
          (j := ⟨νp, 0, Measure.MutuallySingular.zero_right⟩)
          (by simp [JordanDecomposition.toSignedMeasure])
        change (@Measure.toSignedMeasure X (TauCeti.baire X) νp _).toJordanDecomposition.posPart +
          (@Measure.toSignedMeasure X (TauCeti.baire X) νp _).toJordanDecomposition.negPart = νp
        rw [hjd]; simp
      have hjn : (@Measure.toSignedMeasure X (TauCeti.baire X) νn _).totalVariation = νn := by
        have hjd := SignedMeasure.toJordanDecomposition_eq
          (s := @Measure.toSignedMeasure X (TauCeti.baire X) νn _)
          (j := ⟨νn, 0, Measure.MutuallySingular.zero_right⟩)
          (by simp [JordanDecomposition.toSignedMeasure])
        change (@Measure.toSignedMeasure X (TauCeti.baire X) νn _).toJordanDecomposition.posPart +
          (@Measure.toSignedMeasure X (TauCeti.baire X) νn _).toJordanDecomposition.negPart = νn
        rw [hjd]; simp
      have hperp : (@Measure.toSignedMeasure X (TauCeti.baire X) νp _) ⟂ᵥ
          (@Measure.toSignedMeasure X (TauCeti.baire X) νn _) := by
        rw [SignedMeasure.mutuallySingular_iff, hjp, hjn]
        exact σ.toJordanDecomposition.mutuallySingular
      obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hdisj_Z, hZ₁_lt, hZ₂_lt⟩ :=
        exists_disjoint_zeroSets_of_mutuallySingular hperp hη
      change (@Measure.toSignedMeasure X (TauCeti.baire X) νp _).totalVariation Z₁ᶜ < η at hZ₁_lt
      change (@Measure.toSignedMeasure X (TauCeti.baire X) νn _).totalVariation Z₂ᶜ < η at hZ₂_lt
      rw [hjp] at hZ₁_lt
      rw [hjn] at hZ₂_lt
      have hZ₁_closed : IsClosed Z₁ := by
        obtain ⟨f, rfl⟩ := hZ₁; exact isClosed_singleton.preimage f.2
      have hZ₂_closed : IsClosed Z₂ := by
        obtain ⟨f, rfl⟩ := hZ₂; exact isClosed_singleton.preimage f.2
      obtain ⟨U₁, hU₁_open, hZ₁_U₁, hclU₁⟩ :=
        normal_exists_closure_subset hZ₁_closed hZ₂_closed.isOpen_compl hdisj_Z.subset_compl_right
      obtain ⟨U₂, hU₂_open, hZ₂_U₂, hclU₂⟩ :=
        normal_exists_closure_subset hZ₂_closed isClosed_closure.isOpen_compl
          (fun x hx hxcl ↦ hclU₁ hxcl hx)
      obtain ⟨s₁, hs₁_sub, hs₁_le⟩ := hex_finset νp hU₁_open hη
      obtain ⟨s₂, hs₂_sub, hs₂_le⟩ := hex_finset νn hU₂_open hη
      have hdisj_cl : Disjoint (closure (B s₁)) (closure (B s₂)) :=
        Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hclU₂ (closure_mono hs₂_sub hx₂) (closure_mono hs₁_sub hx₁)
      let p : P := ⟨(s₁, s₂), hdisj_cl⟩
      have hB₁_meas : MeasurableSet (B s₁) := by
        change MeasurableSet[TauCeti.baire X] (B s₁)
        rw [baire_eq_borel X]
        exact MeasurableSpace.measurableSet_generateFrom
          (isOpen_biUnion fun v _ ↦ hb₀_basis.isOpen v.2)
      have hB₂_meas : MeasurableSet (B s₂) := by
        change MeasurableSet[TauCeti.baire X] (B s₂)
        rw [baire_eq_borel X]
        exact MeasurableSpace.measurableSet_generateFrom
          (isOpen_biUnion fun v _ ↦ hb₀_basis.isOpen v.2)
      have hB₁_real : νp.real (B s₁)ᶜ ≤ ε / 6 := by
        have hcov : (B s₁)ᶜ ⊆ Z₁ᶜ ∪ (U₁ \ B s₁) := fun x hx ↦
          by_cases (fun hxZ : x ∈ Z₁ ↦ Or.inr ⟨hZ₁_U₁ hxZ, hx⟩) Or.inl
        have hle : νp (B s₁)ᶜ ≤ ENNReal.ofReal (ε / 6) := by
          calc νp (B s₁)ᶜ ≤ νp Z₁ᶜ + νp (U₁ \ B s₁) :=
                (measure_mono hcov).trans (measure_union_le _ _)
            _ ≤ η + η := add_le_add hZ₁_lt.le hs₁_le
            _ = ENNReal.ofReal (ε / 6) := by
                dsimp [η]
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
      have hB₂_real : νn.real (B s₂)ᶜ ≤ ε / 6 := by
        have hcov : (B s₂)ᶜ ⊆ Z₂ᶜ ∪ (U₂ \ B s₂) := fun x hx ↦
          by_cases (fun hxZ : x ∈ Z₂ ↦ Or.inr ⟨hZ₂_U₂ hxZ, hx⟩) Or.inl
        have hle : νn (B s₂)ᶜ ≤ ENNReal.ofReal (ε / 6) := by
          calc νn (B s₂)ᶜ ≤ νn Z₂ᶜ + νn (U₂ \ B s₂) :=
                (measure_mono hcov).trans (measure_union_le _ _)
            _ ≤ η + η := add_le_add hZ₂_lt.le hs₂_le
            _ = ENNReal.ofReal (ε / 6) := by
                dsimp [η]
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
      have hp_diff : νp.real Set.univ - ∫ x, hP p x ∂νp ≤ 2 * νp.real (B s₁)ᶜ := by
        have h1 : νp.real Set.univ = ∫ _ : X, (1 : ℝ) ∂νp := by simp
        rw [h1, ← integral_sub (integrable_const 1) (integrable_bcf_of_isFiniteMeasure νp (hP p))]
        calc ∫ x, 1 - hP p x ∂νp
            ≤ ∫ x, (2 : ℝ) * (B s₁)ᶜ.indicator 1 x ∂νp := by
              refine integral_mono
                ((integrable_const 1).sub (integrable_bcf_of_isFiniteMeasure νp (hP p)))
                (((integrable_const (1 : ℝ)).indicator hB₁_meas.compl).const_mul 2) fun x ↦ ?_
              by_cases hx : x ∈ B s₁
              · simp [hx, hhP_pos p x hx]
              · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
                linarith [(hhP_mem p x).1]
          _ = 2 * νp.real (B s₁)ᶜ := by
              rw [integral_const_mul, integral_indicator_one hB₁_meas.compl]
      have hn_sum : νn.real Set.univ + ∫ x, hP p x ∂νn ≤ 2 * νn.real (B s₂)ᶜ := by
        have h1 : νn.real Set.univ = ∫ _ : X, (1 : ℝ) ∂νn := by simp
        rw [h1, ← integral_add (integrable_const 1) (integrable_bcf_of_isFiniteMeasure νn (hP p))]
        calc ∫ x, 1 + hP p x ∂νn
            ≤ ∫ x, (2 : ℝ) * (B s₂)ᶜ.indicator 1 x ∂νn := by
              refine integral_mono
                ((integrable_const 1).add (integrable_bcf_of_isFiniteMeasure νn (hP p)))
                (((integrable_const (1 : ℝ)).indicator hB₂_meas.compl).const_mul 2) fun x ↦ ?_
              by_cases hx : x ∈ B s₂
              · simp [hx, hhP_neg p x hx]
              · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
                linarith [(hhP_mem p x).2]
          _ = 2 * νn.real (B s₂)ᶜ := by
              rw [integral_const_mul, integral_indicator_one hB₂_meas.compl]
      have hnorm_eq : σ.radonNorm = νp.real Set.univ + νn.real Set.univ := by
        rw [SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, measureReal_add_apply]
      have heval_eq : evalBCF μ (hP p) = (∫ x, hP p x ∂νp) - ∫ x, hP p x ∂νn := rfl
      have hu_ge : evalBCF μ (hP p) ≤ u := hu ⟨hP p, ⟨p, rfl⟩, rfl⟩
      linarith

end SeparableMetricStar

/-! ### 4. Rainwater's theorem for sets of signed measures under $(\star)$ -/

section SignedRainwater

variable {X : Type*} [TopologicalSpace X]

/-- Variant of Rainwater's theorem for signed Baire measures satisfying condition $(\star)$: if
$M \subseteq \mathcal{M}_s(X)$ is a weak*-compact convex set satisfying `SatisfiesStar M` and
$N \subseteq \mathcal{M}(X)$ is a weak*-compact convex set of nonnegative Baire measures with
$\mu \perp \nu$ for all $\mu \in M$ and $\nu \in N$, then there exists a $Z_\sigma$ set
$B \subseteq X$ such that every $\mu \in M$ sits on $X \setminus B$ and every $\nu \in N$ sits on
$B$. -/
theorem thm_rl0 {M N : Set (WeakSignedMeasure X)}
    (hM_star : SatisfiesStar M) (hM_comp : IsCompact M) (hM_conv : Convex ℝ M)
    (hN_sub : N ⊆ nonnegMeasures X) (hN_comp : IsCompact N) (hN_conv : Convex ℝ N)
    (hperp : ∀ μ ∈ M, ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν) :
    ∃ B : Set X, IsZSigma B ∧
      (∀ μ ∈ M, SitsOn (toSignedMeasureEquiv X μ) Bᶜ) ∧
      (∀ ν ∈ N, SitsOn (toSignedMeasureEquiv X ν) B) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨H, hH_cnt, hH_bdd, hH_lub⟩ := hM_star
  rcases H.eq_empty_or_nonempty with rfl | hH_ne
  · refine ⟨Set.univ, IsZSigma.univ, fun μ hμ ↦ ?_,
      fun ν _ ↦ ⟨MeasurableSet.univ, fun E hE _ ↦ by
        have hE0 : E = ∅ := subset_empty_iff.mp (by simpa using hE)
        rw [hE0]; simp⟩⟩
    exfalso
    have hlub := hH_lub μ hμ
    have hle : (toSignedMeasureEquiv X μ).radonNorm ≤ -1 :=
      hlub.2 (by rintro _ ⟨_, h, _⟩; exact False.elim h)
    linarith [SignedMeasure.radonNorm_nonneg (toSignedMeasureEquiv X μ)]
  obtain ⟨e, rfl⟩ := hH_cnt.exists_eq_range hH_ne
  let h : ℕ → (X →ᵇ ℝ) := fun i ↦ e (Nat.unpair i).1
  have hh_mem : ∀ i x, h i x ∈ Set.Icc (-1 : ℝ) 1 := fun i x ↦
    hH_bdd (h i) ⟨(Nat.unpair i).1, rfl⟩ x
  have hh_inf : ∀ (m : ℕ) (k : ℕ), ∃ i : ℕ, k ≤ i ∧ h i = e m := fun m k ↦
    ⟨Nat.pair m k, Nat.right_le_pair m k, by simp [h, Nat.unpair_pair]⟩
  have hMi_rn : ∀ i : ℕ, ∃ g : X →ᵇ ℝ, (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ μ ∈ M, |evalBCF μ (h i * (1 - g))| < (1 / 4 : ℝ) ^ (i + 1)) ∧
      (∀ ν ∈ N, |evalBCF ν g| < (1 / 4 : ℝ) ^ (i + 1)) := fun i ↦ by
    obtain ⟨g, hg_mem, hg_M, hg_N⟩ :=
      lemma_rn (M := withDensityBaire (h i) '' M) (N := N)
        (hM_comp.image (continuous_withDensityBaire (h i)))
        (hM_conv.linear_image (withDensityBaire (h i)))
        hN_comp hN_conv
        (by
          rintro _ ⟨μ, hμ, rfl⟩ ν hν
          exact mutuallySingular_withDensityBaire_left (h i) (hperp μ hμ ν hν))
        (ε := (1 / 4 : ℝ) ^ (i + 1)) (by positivity)
    refine ⟨g, hg_mem, fun μ hμ ↦ ?_, hg_N⟩
    simpa only [evalBCF_withDensityBaire] using hg_M (withDensityBaire (h i) μ) ⟨μ, hμ, rfl⟩
  choose g hg_mem hg_M hg_N using hMi_rn
  let D : ℕ → Set X := fun i ↦ {x : X | g i x ≤ (1 / 2 : ℝ) ^ (i + 1)}
  have hD_zero : ∀ i, D i ∈ TopologicalSpace.zeroSets X := fun i ↦
    TopologicalSpace.preimage_Iic_mem_zeroSets ⟨g i, (g i).continuous⟩ _
  let B_seq : ℕ → Set X := fun j ↦ ⋂ i ≥ j, D i
  let B : Set X := ⋃ j : ℕ, B_seq j
  have hB_z : IsZSigma B := isZSigma_liminf_zeroSets hD_zero
  refine ⟨B, hB_z, fun μ hμ ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [sitsOn_iff_totalVariation_compl, compl_compl]
    refine ⟨hB_z.measurableSet_baire.compl, ?_⟩
    let ρ := (toSignedMeasureEquiv X μ).totalVariation
    change ρ B = 0
    have hBk_bound : ∀ k : ℕ, ρ.real (B_seq k) ≤ (1 / 4 : ℝ) ^ (k + 1) := fun k ↦ by
      have hlub := hH_lub μ hμ
      have hlt_lub : (toSignedMeasureEquiv X μ).radonNorm - (1 / 4 : ℝ) ^ (k + 2) <
          (toSignedMeasureEquiv X μ).radonNorm := sub_lt_self _ (by positivity)
      obtain ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, hm_gt⟩ := (lt_isLUB_iff hlub).mp hlt_lub
      obtain ⟨i, hki, hi_eq⟩ := hh_inf m (k + 1)
      have hdiff_hi : (toSignedMeasureEquiv X μ).radonNorm - evalBCF μ (h i) <
          (1 / 4 : ℝ) ^ (k + 2) := by rw [hi_eq]; linarith
      have hpow_le : (1 / 4 : ℝ) ^ (i + 1) ≤ (1 / 4 : ℝ) ^ (k + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hki 1)
      have hM_i : evalBCF μ (h i * (1 - g i)) < (1 / 4 : ℝ) ^ (k + 2) :=
        ((le_abs_self _).trans_lt (hg_M i μ hμ)).trans_le hpow_le
      have hsplit : h i = h i * (1 - g i) + h i * g i := by
        ext x
        simp only [FunLike.coe_add, FunLike.coe_mul, FunLike.coe_sub, FunLike.coe_one,
          Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
        ring
      have heval_split : evalBCF μ (h i) =
          evalBCF μ (h i * (1 - g i)) + evalBCF μ (h i * g i) := by
        conv_lhs => rw [hsplit]
        exact evalBCF_add_bcf μ _ _
      have hhigi_le : evalBCF μ (h i * g i) ≤ ∫ x, g i x ∂ρ := by
        calc evalBCF μ (h i * g i)
            ≤ |evalBCF μ (h i * g i)| := le_abs_self _
          _ ≤ ∫ x, |(h i * g i) x| ∂ρ :=
              abs_baireSignedIntegral_le_totalVariation _
                (integrable_bcf_totalVariation _ (h i * g i))
          _ ≤ ∫ x, g i x ∂ρ := by
              refine integral_mono (integrable_bcf_totalVariation _ (h i * g i)).abs
                (integrable_bcf_totalVariation _ (g i)) fun x ↦ ?_
              simp only [FunLike.coe_mul, Pi.mul_apply, abs_mul,
                abs_of_nonneg (hg_mem i x).1]
              exact mul_le_of_le_one_left (hg_mem i x).1 (abs_le.mpr (hh_mem i x))
      have hint_sub : (∫ x, (1 - g i x) ∂ρ) =
          (toSignedMeasureEquiv X μ).radonNorm - ∫ x, g i x ∂ρ := by
        rw [integral_sub (integrable_const 1) (integrable_bcf_totalVariation _ (g i)),
          integral_const, smul_eq_mul, mul_one, SignedMeasure.radonNorm_def]
      have hint_lt : (∫ x, (1 - g i x) ∂ρ) ≤ 2 * (1 / 4 : ℝ) ^ (k + 2) := by
        linarith
      have hDi_meas : MeasurableSet (D i) := measurableSet_baire_of_mem_zeroSets (hD_zero i)
      have hDi_half : (1 / 2 : ℝ) * ρ.real (D i) ≤ ∫ x, (1 - g i x) ∂ρ := by
        calc (1 / 2 : ℝ) * ρ.real (D i)
            = ∫ x, (1 / 2 : ℝ) * (D i).indicator 1 x ∂ρ := by
              rw [integral_const_mul, integral_indicator_one hDi_meas]
          _ ≤ ∫ x, (1 - g i x) ∂ρ := by
              refine integral_mono
                (((integrable_const (1 : ℝ)).indicator hDi_meas).const_mul _)
                ((integrable_const 1).sub (integrable_bcf_totalVariation _ (g i))) fun x ↦ ?_
              by_cases hx : x ∈ D i
              · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
                have hpow_half : (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
                  pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos i)
                have hgx : g i x ≤ 1 / 2 := (hx : g i x ≤ _).trans (by simpa using hpow_half)
                linarith
              · simp [hx, sub_nonneg.mpr (hg_mem i x).2]
      have hDi_le : ρ.real (D i) ≤ (1 / 4 : ℝ) ^ (k + 1) := by
        have h4 : 4 * (1 / 4 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) ^ (k + 1) := by
          rw [pow_succ (1 / 4 : ℝ) (k + 1)]; ring
        linarith
      have hBk_sub : B_seq k ⊆ D i := fun x hx ↦
        (mem_iInter₂.mp hx) i (Nat.le_of_succ_le hki)
      exact (measureReal_mono hBk_sub).trans hDi_le
    have hB_mono : Monotone B_seq := fun j k hjk x hx ↦ by
      simp only [B_seq, mem_iInter] at hx ⊢
      exact fun i hi ↦ hx i (hjk.trans hi)
    rw [measure_iUnion_null_iff]
    intro j
    have hreal0 : ρ.real (B_seq j) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
      have htend : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      let m := max j k
      have hm_lt : (1 / 4 : ℝ) ^ (m + 1) < ε := by
        have hd := hk m (le_max_right j k)
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
        exact hd
      calc ρ.real (B_seq j)
          ≤ ρ.real (B_seq m) := measureReal_mono (hB_mono (le_max_left j k))
        _ ≤ (1 / 4 : ℝ) ^ (m + 1) := hBk_bound m
        _ ≤ 0 + ε := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ (B_seq j)), ← measureReal_def, hreal0,
      ENNReal.ofReal_zero]
  · have hν_nn : ν ∈ nonnegMeasures X := hN_sub hν
    rw [sitsOn_iff_totalVariation_compl]
    refine ⟨hB_z.measurableSet_baire, ?_⟩
    change (toSignedMeasureEquiv X ν).totalVariation Bᶜ = 0
    rw [totalVariation_eq_nonnegToMeasure hν_nn]
    have := isFiniteMeasure_nonnegToMeasure hν_nn
    refine measure_compl_liminf_eq_zero (nonnegToMeasure hν_nn) fun i ↦ ?_
    refine markov_compl_le_of_evalBCF_lt hν_nn (fun x ↦ (hg_mem i x).1) ?_
    exact (le_abs_self _).trans (hg_N i ν hν).le

end SignedRainwater

end Papers.arxiv_2609_36306
