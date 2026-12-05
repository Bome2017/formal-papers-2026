module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reznichenko E. A., Sadovnichiy Yu., "A New
   Approach to Universal Measurability", arXiv:2609.14414, https://arxiv.org/abs/2609.14414.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14414.MainTheorem

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Alternating Measure Equivalences and Subfunctor Reductions

This module re-exports Theorem `t:main:1` and the separable metrizable pushforward results from
`Papers.arxiv_2609_14414.MainTheorem` and formalizes the full Section 1.5 subfunctor hierarchy
(`p:pmpu:1`, `t:pmpu:2`, `t:pmpu:3`) of `gums-en-corrected.tex` (`arXiv:2609.14414v2`):

1. **Theorem `t:main:1` equivalences and pushforward (`Papers.arxiv_2609_14414.MainTheorem`)**:
   under $M_p(X) \subseteq M_q(X)$, universal $M_{[p,q]}$-measurability, universal
   $M^*_{[p,q]}$-measurability, $G_\delta$-density of $M_p(X)$ in $M_q(X)$, and sequential matching
   on $C(\beta X, \mathbb{R})$ are equivalent (`tfae_universallyM_pq_measurable`),
   $G_\delta$-density of $M_\sigma(X)$ in $M_a(X)$ implies pseudocompactness
   (`gDeltaDense_sigma_a_implies_isPseudocompact`), and for every continuous surjection
   `f : C(X, Y)` onto a separable metrizable space `Y`, `M(β f)(M_q(X)) ⊆ M_p(Y)`
   (`universallyM_pq_measurable_implies_pushforward`) and `M(β f)(M_p(X)) = M(β f)(M_q(X))`
   (`image_measureDualMap_stoneCechMap_eq_of_gDeltaDenseIn`).
2. **Subfunctor reductions (`p:pmpu:1`, `t:pmpu:2`, `t:pmpu:3`)**: $C$-embedding implies
   $C^*$-embedding (`universallyQPQStarMeasurable_of_universallyQPQMeasurable`), $C^*$-embedding
   implies $G_\delta$-density for $Q \in \{M^+, U, P\}$
   (`convex_subfunctor_cStarEmbedded_implies_gDeltaDense`), universal $Q^*_{[p,q]}$-measurability
   implies universal $M_{[p,q]}$-measurability (`universallyM_pq_of_convex_subfunctor_star`), and
   universal $P_{[p,q]}$- and $P^*_{[p,q]}$-measurability agree with their $M^+$-counterparts
   (`universallyP_iff_universallyMPlus`, `universallyPStar_iff_universallyMPlusStar`).

All results depend only on standard Lean axioms.

## Source correspondence

- `gums-en-corrected.tex` (§1.4 `L731-743`, §1.5 `L763-783`, §4
  `L958-971`, `About this version` `L974-983`, `arXiv:2609.14414v2`):
  - Theorem  (`(i)`--`(iv)`) and `About this version` `(a)` (via
    `MainTheorem`): `tfae_universallyM_pq_measurable`,
    `gDeltaDense_sigma_a_implies_isPseudocompact`,
    `universallyM_pq_measurable_implies_pushforward`,
    `image_measureDualMap_stoneCechMap_eq_of_gDeltaDenseIn`.
  - Proposition : `universallyQPQStarMeasurable_of_universallyQPQMeasurable`.
  - Theorem : `universallyM_pq_of_convex_subfunctor_star`.
  - Theorem : `universallyP_iff_universallyMPlus`,
    `universallyPStar_iff_universallyMPlusStar`.
-/

public section

namespace Papers.arxiv_2609_14414

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Section 1.5 subfunctor reductions (`p:pmpu:1` and `t:pmpu:2`) -/

section SubfunctorReductions

private lemma zero_measureDual_apply {K : Type*} [TopologicalSpace K] (f : C(K, ℝ)) :
    (0 : MeasureDual K) f = 0 := by
  rw [← measureDualToStrong_apply, map_zero, zero_apply]

private lemma mem_measureSpace_MPlus_iff {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ measureSpace .MPlus k X ↔ μ ∈ isMeasureClass k X ∧ μ ∈ nonnegMeasures (StoneCech X) := by
  rw [measureSpace_MPlus]; rfl

private lemma mem_measureSpace_U_iff {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ measureSpace .U k X ↔ μ ∈ isMeasureClass k X ∧ μ ∈ unitBallMeasures (StoneCech X) := by
  rw [measureSpace_U]; rfl

private lemma mem_measureSpace_P_iff {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ measureSpace .P k X ↔ μ ∈ isMeasureClass k X ∧ μ ∈ probMeasures (StoneCech X) := by
  rw [measureSpace_P]; rfl

private lemma homeomorph_isGδDense_image_iff {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (e : Z ≃ₜ W) {A : Set Z} : IsGδDense (e '' A) ↔ IsGδDense A := by
  rw [isGδDense_iff, isGδDense_iff]
  refine ⟨fun h G hG hGne ↦ ?_, fun h G hG hGne ↦ ?_⟩
  · obtain ⟨_, ⟨z, hzA, rfl⟩, hyG⟩ := h (e.symm ⁻¹' G) (hG.preimage e.symm.continuous)
      (let ⟨z, hz⟩ := hGne; ⟨e z, by simpa using hz⟩)
    exact ⟨z, hzA, by simpa using hyG⟩
  · obtain ⟨z, hzA, hzG⟩ := h (e ⁻¹' G) (hG.preimage e.continuous)
      (let ⟨w, hw⟩ := hGne; ⟨e.symm w, by simpa using hw⟩)
    exact ⟨e z, mem_image_of_mem e hzA, hzG⟩

private lemma dense_image_homeomorph_iff {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (e : Z ≃ₜ W) {A : Set Z} : Dense (e '' A) ↔ Dense A := by
  rw [dense_iff_closure_eq, dense_iff_closure_eq, ← e.image_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, image_univ, e.range_coe]⟩
  ext z; obtain ⟨w, hw, hwe⟩ : e z ∈ e '' closure A := h ▸ mem_univ (e z)
  exact ⟨fun _ ↦ mem_univ z, fun _ ↦ (e.injective hwe) ▸ hw⟩

private lemma separatingDual_continuousMap_compact (K : Type*) [TopologicalSpace K] :
    SeparatingDual ℝ C(K, ℝ) :=
  ⟨fun f hne ↦ by
    have hpt : ∃ x : K, f x ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (ContinuousMap.ext hall)
    obtain ⟨x, hx⟩ := hpt
    exact ⟨measureDualToStrong K (diracDual K x), fun heq ↦
      hx (by simpa [measureDualToStrong_apply, diracDual_apply] using heq)⟩⟩

private lemma isGδ_eq_eval_seq {K : Type*} [TopologicalSpace K] {S : Set (MeasureDual K)}
    (μ : S) (h : ℕ → C(K, ℝ)) : IsGδ {ν : S | ∀ n : ℕ, ν.1 (h n) = μ.1 (h n)} := by
  rw [show {ν : S | ∀ n : ℕ, ν.1 (h n) = μ.1 (h n)} =
      ⋂ n : ℕ, (fun ν : S ↦ ν.1 (h n)) ⁻¹' {μ.1 (h n)} from by ext ν; simp]
  exact IsGδ.iInter fun n ↦ isClosed_singleton.isGδ.preimage
    ((WeakDual.eval_continuous (𝕜 := ℝ) (h n)).comp continuous_subtype_val)


private lemma exists_pi_box_metric_around {Γ : Type*} {W : Set (Γ → ℝ)} (hW : IsOpen W)
    {z : Γ → ℝ} (hz : z ∈ W) :
    ∃ (F : Finset Γ) (r : ℝ), 0 < r ∧ ∀ x : Γ → ℝ, (∀ i ∈ F, |x i - z i| < r) → x ∈ W := by
  classical
  obtain ⟨F, u, hFu, hsub⟩ := isOpen_pi_iff.mp hW z hz
  choose ε hε_pos hε_sub using fun i hi ↦ Metric.isOpen_iff.mp (hFu i hi).1 (z i) (hFu i hi).2
  by_cases hF : F.Nonempty
  · let r : ℝ := F.inf' hF fun i ↦ if hi : i ∈ F then ε i hi else 1
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hF).mpr fun i hi ↦ by
      simp only [hi, ↓reduceDIte]; exact hε_pos i hi
    refine ⟨F, r, hr_pos, fun x hx ↦ hsub fun i hi ↦ hε_sub i hi ?_⟩
    have h1 := Finset.inf'_le (f := fun j ↦ if hj : j ∈ F then ε j hj else 1) hi
    have hle : r ≤ ε i hi := by rw [dite_eq_left (Finset.mem_coe.mp hi)] at h1; exact h1
    rw [Metric.mem_ball, Real.dist_eq]; exact (hx i hi).trans_le hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hF; subst hF
    exact ⟨∅, 1, zero_lt_one, fun _ _ ↦ hsub fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩

private lemma continuous_finset_sum {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem dense_convex_cStarEmbedded_implies_gDeltaDense {Γ : Type*}
    {K : Set (Γ → ℝ)} (hK : Convex ℝ K) {M : Set K} (hM_dense : Dense M)
    (hC : TopologicalSpace.IsCStarEmbedded M) : IsGδDense M := by
  classical
  rw [isGδDense_iff]; intro G hG ⟨z, hzG⟩; by_contra hdisj
  have hM_disj : ∀ m ∈ M, m ∉ G := fun m hm hg ↦ hdisj ⟨m, hm, hg⟩
  obtain ⟨U, hU_open, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  choose W hWo hW_pre using fun n ↦ isOpen_induced_iff.mp (hU_open n)
  choose F r hr_pos hFr_sub using fun n ↦ exists_pi_box_metric_around (hWo n)
    (by change z ∈ (Subtype.val : K → Γ → ℝ) ⁻¹' W n; rw [hW_pre n]; exact mem_iInter.mp hzG n)
  let φ : ℕ → (Γ → ℝ) → ℝ := fun n x ↦ min 1 (∑ i ∈ F n, |x i - z.1 i| / r n)
  have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n ↦
    continuous_const.min (continuous_finset_sum fun i _ ↦
      ((continuous_apply (A := fun _ : Γ ↦ ℝ) i).sub continuous_const).abs.div_const (r n))
  have hφ_nn : ∀ n x, 0 ≤ φ n x := fun n x ↦
    le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hr_pos n).le)
  have hφ_le1 : ∀ n x, φ n x ≤ 1 := fun n x ↦ min_le_left _ _
  have hφ_mem : ∀ n x, φ n x < 1 → x ∈ W n := fun n x hx ↦ by
    have hsum_lt : (∑ i ∈ F n, |x i - z.1 i| / r n) < 1 := by
      rcases min_cases (1 : ℝ) (∑ i ∈ F n, |x i - z.1 i| / r n) with h1 | h1 <;> linarith [h1.1]
    refine hFr_sub n x fun i hi ↦ (div_lt_one (hr_pos n)).mp ?_
    exact (Finset.single_le_sum (f := fun j ↦ |x j - z.1 j| / r n)
      (fun j _ ↦ div_nonneg (abs_nonneg _) (hr_pos n).le) hi).trans_lt hsum_lt
  let h : (Γ → ℝ) → ℝ := fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * φ n x
  have h_sum : ∀ x, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * φ n x) := fun x ↦
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hφ_nn n x))
      (fun n ↦ mul_le_of_le_one_right (by positivity) (hφ_le1 n x))
      (summable_geometric_two.comp_injective Nat.succ_injective)
  have h_cont : Continuous h := continuous_tsum (fun n ↦ continuous_const.mul (hφ_cont n))
    (summable_geometric_two.comp_injective Nat.succ_injective) fun n x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hφ_nn n x))]
      exact mul_le_of_le_one_right (by positivity) (hφ_le1 n x)
  have h_nn : ∀ x, 0 ≤ h x := fun x ↦ tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hφ_nn n x)
  have h_z : h z.1 = 0 := by simp only [h, φ, sub_self, abs_zero, zero_div, Finset.sum_const_zero,
    min_eq_right zero_le_one, mul_zero, tsum_zero]
  have hm_ne0 : ∀ m : M, h m.1.1 ≠ 0 := fun m hm0 ↦ hM_disj m.1 m.2 (mem_iInter.mpr fun n ↦ by
    rw [← hW_pre n, mem_preimage]; refine hφ_mem n m.1.1 ?_
    have hle := (h_sum m.1.1).le_tsum n fun k _ ↦ mul_nonneg (by positivity) (hφ_nn k m.1.1)
    have hge : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * φ n m.1.1 := mul_nonneg (by positivity) (hφ_nn n m.1.1)
    have hterm : (1 / 2 : ℝ) ^ (n + 1) * φ n m.1.1 = 0 := by linarith
    linarith [(mul_eq_zero.mp hterm).resolve_left (by positivity)])
  obtain ⟨m₁, -, hm₁_mem⟩ := hM_dense.inter_open_nonempty Set.univ isOpen_univ ⟨z, Set.mem_univ z⟩
  let m₁K : K := m₁
  have hm₁_pos : 0 < h m₁K.1 := lt_of_le_of_ne (h_nn m₁K.1) (Ne.symm (hm_ne0 ⟨m₁, hm₁_mem⟩))
  let clamp : ℝ → ℝ := fun t ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ (Set.projIcc 0 1 zero_le_one t).2
  have hγ_mem : ∀ t : ℝ, (1 - clamp t) • z.1 + clamp t • m₁K.1 ∈ K := fun t ↦
    hK z.2 m₁K.2 (sub_nonneg.mpr (hclamp_mem t).2) (hclamp_mem t).1 (by ring)
  let γ : ℝ → K := fun t ↦ ⟨(1 - clamp t) • z.1 + clamp t • m₁K.1, hγ_mem t⟩
  have hclamp_cont : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hγ_cont : Continuous γ := (((continuous_const.sub hclamp_cont).smul continuous_const).add
    (hclamp_cont.smul continuous_const)).subtype_mk hγ_mem
  have hγ_0 : γ 0 = z := Subtype.ext (by simp [γ, clamp])
  have hγ_1 : γ 1 = m₁K := Subtype.ext (by simp [γ, clamp])
  let g : ℝ → ℝ := fun t ↦ h (γ t).1
  have hg_cont : Continuous g := h_cont.comp (continuous_subtype_val.comp hγ_cont)
  have hg_0 : g 0 = 0 := by simp [g, hγ_0, h_z]
  have hg_1 : 0 < g 1 := by simp only [g, hγ_1]; exact hm₁_pos
  let Z₀ : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | g t = 0}
  have hZ₀_bdd : BddAbove Z₀ := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup Z₀
  have ht₀_mem : t₀ ∈ Z₀ := (isClosed_Icc.inter (isClosed_eq hg_cont continuous_const)).csSup_mem
    ⟨0, ⟨le_rfl, zero_le_one⟩, hg_0⟩ hZ₀_bdd
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
    have : g 1 = 0 := heq ▸ ht₀_mem.2; linarith
  have hg_pos : ∀ t ∈ Set.Ioc t₀ 1, 0 < g t := fun t ⟨ht_gt, ht_le⟩ ↦
    lt_of_le_of_ne (h_nn (γ t).1) fun h0 ↦
      ht_gt.not_ge (le_csSup hZ₀_bdd ⟨⟨ht₀_mem.1.1.trans ht_gt.le, ht_le⟩, h0.symm⟩)
  let fM : M →ᵇ ℝ :=
    { toFun := fun m ↦ Real.sin (1 / h m.1.1)
      continuous_toFun := Real.continuous_sin.comp (continuous_const.div
        (h_cont.comp (continuous_subtype_val.comp continuous_subtype_val)) fun m ↦ hm_ne0 m)
      map_bounded' := ⟨2, fun x y ↦ by
        rw [Real.dist_eq, abs_sub_le_iff]
        have hx := Real.sin_mem_Icc (1 / h x.1.1); have hy := Real.sin_mem_Icc (1 / h y.1.1)
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]⟩ }
  obtain ⟨Fext, hFext⟩ := (TopologicalSpace.isCStarEmbedded_iff.mp hC) fM
  have hFext_eq : ∀ x : K, h x.1 ≠ 0 → Fext x = Real.sin (1 / h x.1) := fun x hx0 ↦ by
    have hc : ContinuousAt (fun y : K ↦ Fext y - Real.sin (1 / h y.1)) x :=
      Fext.continuous.continuousAt.sub (Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div (h_cont.comp continuous_subtype_val).continuousAt hx0))
    have : (𝓝[M] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hM_dense x)
    have hconst : ∀ᶠ y in 𝓝[M] x, Fext y - Real.sin (1 / h y.1) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with m hm
      have hval := DFunLike.congr_fun hFext ⟨m, hm⟩
      change Fext m = Real.sin (1 / h m.1) at hval; simp [hval]
    exact sub_eq_zero.mp (tendsto_nhds_unique hc.continuousWithinAt
      (tendsto_const_nhds.congr' (hconst.mono fun _ hy ↦ hy.symm)))
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp
    (Fext.continuous.continuousAt.comp hγ_cont.continuousAt) (1 / 2 : ℝ) (by norm_num)
  let t₁ : ℝ := min 1 (t₀ + δ / 2)
  have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
  have ht₁_pos : 0 < g t₁ := hg_pos t₁ ⟨ht₁_gt, min_le_left _ _⟩
  have hsin : ∀ θ : ℝ, 1 / g t₁ < θ → |Real.sin θ - Fext (γ t₀)| < 1 / 2 := fun θ hθ ↦ by
    have hθ_pos : 0 < θ := lt_trans (one_div_pos.mpr ht₁_pos) hθ
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht₁_gt.le hg_cont.continuousOn
      ⟨by rw [ht₀_mem.2]; exact (one_div_pos.mpr hθ_pos).le,
        ((one_div_lt hθ_pos ht₁_pos).mpr hθ).le⟩
    have hFs : Fext (γ s) = Real.sin θ := by
      rw [hFext_eq (γ s) (by change g s ≠ 0; rw [hs_eq]; exact (one_div_pos.mpr hθ_pos).ne')]
      change Real.sin (1 / g s) = _; rw [hs_eq, one_div_one_div]
    rw [← hFs]; simpa [Real.dist_eq] using hδ_lt (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_mem.1)]
      linarith [hs_mem.2.trans (min_le_right 1 (t₀ + δ / 2))])
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / g t₁ / (2 * Real.pi))
  have hk_mul : 1 / g t₁ < (k : ℝ) * (2 * Real.pi) :=
    (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
  have h1 := hsin (Real.pi / 2 + k * (2 * Real.pi)) (by linarith [Real.pi_pos])
  have h2 := hsin (Real.pi / 2 + Real.pi + k * (2 * Real.pi)) (by linarith [Real.pi_pos])
  rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two] at h1
  rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two] at h2
  rcases abs_lt.mp h1 with ⟨_, _⟩; rcases abs_lt.mp h2 with ⟨_, _⟩; linarith

private lemma convex_nonnegMeasures (K : Type*) [TopologicalSpace K] :
    Convex ℝ (nonnegMeasures K) := fun μ hμ ν hν a b ha hb _ ↦ by
  rw [mem_nonnegMeasures_iff] at hμ hν ⊢
  exact fun f hf ↦ add_nonneg (mul_nonneg ha (hμ f hf)) (mul_nonneg hb (hν f hf))

private lemma convex_unitBallMeasures (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    Convex ℝ (unitBallMeasures K) := fun μ hμ ν hν a b ha hb hab ↦ by
  rw [mem_unitBallMeasures_iff] at hμ hν ⊢
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, measureDualToStrong_apply]
  have h1 := ((measureDualToStrong K μ).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) hμ)
  have h2 := ((measureDualToStrong K ν).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) hν)
  rw [measureDualToStrong_apply, Real.norm_eq_abs] at h1 h2
  change |a * μ f + b * ν f| ≤ ‖f‖
  calc |a * μ f + b * ν f| ≤ |a * μ f| + |b * ν f| := abs_add_le _ _
    _ = a * |μ f| + b * |ν f| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ‖f‖ + b * ‖f‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = ‖f‖ := by rw [← add_mul, hab, one_mul]

private lemma convex_probMeasures (K : Type*) [TopologicalSpace K] :
    Convex ℝ (probMeasures K) := fun μ hμ ν hν a b ha hb hab ↦ by
  rw [mem_probMeasures_iff] at hμ hν ⊢
  refine ⟨convex_nonnegMeasures K hμ.1 hν.1 ha hb hab, ?_⟩
  change a * μ 1 + b * ν 1 = 1; rw [hμ.2, hν.2]; linarith

private lemma convex_measureSpace (Q : FunctorClass) (k : MeasureClass) (X : Type*)
    [TopologicalSpace X] : Convex ℝ (measureSpace Q k X) := by
  have hk : Convex ℝ (isMeasureClass k X) := by
    rw [← coe_measureClassSubmodule k X]; exact (measureClassSubmodule k X).convex
  cases Q
  · rw [measureSpace_M]; exact hk
  · rw [measureSpace_MPlus]; exact hk.inter (convex_nonnegMeasures _)
  · rw [measureSpace_U]; exact hk.inter (convex_unitBallMeasures _)
  · rw [measureSpace_UPlus, unitBallNonnegMeasures_def]
    exact hk.inter ((convex_unitBallMeasures _).inter (convex_nonnegMeasures _))
  · rw [measureSpace_P]; exact hk.inter (convex_probMeasures _)

private lemma measureDual_eq_zero_of_isEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X]
    (μ : MeasureDual (StoneCech X)) : μ = 0 := by
  have hce : IsEmpty (StoneCech X) := by
    by_contra hne; rw [not_isEmpty_iff] at hne; obtain ⟨z⟩ := hne
    have hz : z ∈ closure (Set.range (stoneCechUnit : X → StoneCech X)) :=
      (denseRange_stoneCechUnit (α := X)).closure_range ▸ mem_univ z
    rw [Set.range_eq_empty, closure_empty] at hz; exact hz
  refine DFunLike.ext _ _ fun f ↦ ?_
  have hf0 : f = 0 := ContinuousMap.ext fun z ↦ isEmptyElim z
  change μ f = (0 : MeasureDual (StoneCech X)) f; rw [hf0, map_zero, map_zero]

private lemma zero_mem_measureClass (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    (0 : MeasureDual (StoneCech X)) ∈ isMeasureClass k X :=
  (mem_measureClassSubmodule_iff k X).mp (measureClassSubmodule k X).zero_mem

private lemma probMeasures_subset_closure_convexHull_dirac {X : Type*} [TopologicalSpace X] :
    probMeasures (StoneCech X) ⊆
      closure (convexHull ℝ (Set.range fun x : X ↦ diracDual (StoneCech X) (stoneCechUnit x))) := by
  let W := WeakBilin (topDualPairing ℝ C(StoneCech X, ℝ))
  let S : Set W :=
    convexHull ℝ (Set.range fun x : X ↦ (diracDual (StoneCech X) (stoneCechUnit x) : W))
  intro μ hμ; by_contra hnot
  have hnotW : (μ : W) ∉ closure S := hnot
  have hSc : Convex ℝ (closure S) := (convex_convexHull ℝ _).closure
  obtain ⟨l, u, hlS, huμ⟩ := geometric_hahn_banach_closed_point hSc isClosed_closure hnotW
  obtain ⟨f, hf⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ C(StoneCech X, ℝ)) l
  have hf_le : ∀ x : X, f (stoneCechUnit x) ≤ u := fun x ↦ by
    have hlt := hlS (diracDual (StoneCech X) (stoneCechUnit x) : W)
      (subset_closure (subset_convexHull ℝ _ (mem_range_self x)))
    rw [← hf] at hlt; change (diracDual (StoneCech X) (stoneCechUnit x)) f < u at hlt
    rw [diracDual_apply] at hlt; exact hlt.le
  have hf_all : ∀ z : StoneCech X, f z ≤ u := fun z ↦
    (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
      (Set.range_subset_iff.mpr hf_le)
      ((denseRange_stoneCechUnit (α := X)).closure_range ▸ mem_univ z)
  have hμp := (mem_probMeasures_iff _).mp hμ
  have hnonneg : 0 ≤ μ (u • 1 - f) := (mem_nonnegMeasures_iff _).mp hμp.1 (u • 1 - f)
    fun z ↦ sub_nonneg.mpr (by change f z ≤ u * 1; linarith [hf_all z])
  have hval : μ (u • 1 - f) = u - l (μ : W) := by
    rw [map_sub, map_smul, hμp.2, smul_eq_mul, mul_one, ← hf]; rfl
  linarith [hval ▸ hnonneg]

private lemma dense_measureSpace_in_measureSpace {Q : FunctorClass} {p q : MeasureClass}
    {X : Type*} [TopologicalSpace X] (hQ : Q = .MPlus ∨ Q = .U ∨ Q = .P) :
    Dense ((Subtype.val : measureSpace Q q X → MeasureDual (StoneCech X)) ⁻¹'
      measureSpace Q p X) := by
  rcases isEmpty_or_nonempty X with hXe | hXne
  · rw [dense_iff_inter_open]; rintro U _ ⟨⟨μ, hμq⟩, hμU⟩
    have hμ0 : μ = 0 := measureDual_eq_zero_of_isEmpty μ
    rcases hQ with rfl | rfl | rfl
    · exact ⟨⟨μ, hμq⟩, hμU, hμ0 ▸ mem_measureSpace_MPlus_iff.mpr ⟨zero_mem_measureClass p X,
        (mem_nonnegMeasures_iff _).mpr fun f _ ↦ by rw [zero_measureDual_apply]⟩⟩
    · exact ⟨⟨μ, hμq⟩, hμU, hμ0 ▸ mem_measureSpace_U_iff.mpr ⟨zero_mem_measureClass p X,
        (mem_unitBallMeasures_iff _).mpr
          (by rw [map_zero, ContinuousLinearMap.opNorm_zero]; exact zero_le_one)⟩⟩
    · exfalso
      have h01 : (0 : MeasureDual (StoneCech X)) 1 = 1 :=
        ((mem_probMeasures_iff _).mp (mem_measureSpace_P_iff.mp (hμ0 ▸ hμq)).2).2
      rw [zero_measureDual_apply] at h01; exact zero_ne_one h01
  · let D₀ : Set (MeasureDual (StoneCech X)) :=
      convexHull ℝ (Set.range fun x : X ↦ diracDual (StoneCech X) (stoneCechUnit x))
    have hD₀_sub : ∀ k : MeasureClass, D₀ ⊆ measureSpace .P k X := fun k ↦ convexHull_min
      (Set.range_subset_iff.mpr fun x ↦ diracDual_stoneCechUnit_mem_measureSpace_P k x)
      (convex_measureSpace .P k X)
    have hD₀_dense : probMeasures (StoneCech X) ⊆ closure D₀ :=
      probMeasures_subset_closure_convexHull_dirac
    rw [dense_iff_inter_open]; rintro U hUo ⟨⟨μ, hμq⟩, hμU⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    rcases hQ with rfl | rfl | rfl
    · have hμ_cone : μ ∈ measureSpace .MPlus q X := hμq
      rw [measureSpace_MPlus_eq_cone] at hμ_cone; obtain ⟨η, hηq, t, ht, rfl⟩ := hμ_cone
      obtain ⟨ξ, hξV, hξD⟩ := mem_closure_iff.mp (hD₀_dense (mem_measureSpace_P_iff.mp hηq).2) _
        (hVo.preimage (continuous_const_smul t)) hμU
      exact ⟨⟨t • ξ, (measureSpace_MPlus_eq_cone q X).symm ▸ ⟨ξ, hD₀_sub q hξD, t, ht, rfl⟩⟩,
        hξV, (measureSpace_MPlus_eq_cone p X).symm ▸ ⟨ξ, hD₀_sub p hξD, t, ht, rfl⟩⟩
    · have hμ_conv : μ ∈ measureSpace .U q X := hμq
      rw [measureSpace_U_eq_convex] at hμ_conv
      obtain ⟨η₁, hη₁q, η₂, hη₂q, t, r, ht, hr, hsum, rfl⟩ := hμ_conv
      obtain ⟨ξ₁, hξ₁V, hξ₁D⟩ := mem_closure_iff.mp (hD₀_dense (mem_measureSpace_P_iff.mp hη₁q).2)
        _ (hVo.preimage ((continuous_const_smul t).sub continuous_const)) hμU
      obtain ⟨ξ₂, hξ₂V, hξ₂D⟩ := mem_closure_iff.mp (hD₀_dense (mem_measureSpace_P_iff.mp hη₂q).2)
        _ (hVo.preimage (continuous_const.sub (continuous_const_smul r))) hξ₁V
      exact ⟨⟨t • ξ₁ - r • ξ₂, (measureSpace_U_eq_convex q X).symm ▸
          ⟨ξ₁, hD₀_sub q hξ₁D, ξ₂, hD₀_sub q hξ₂D, t, r, ht, hr, hsum, rfl⟩⟩, hξ₂V,
        (measureSpace_U_eq_convex p X).symm ▸
          ⟨ξ₁, hD₀_sub p hξ₁D, ξ₂, hD₀_sub p hξ₂D, t, r, ht, hr, hsum, rfl⟩⟩
    · obtain ⟨ξ, hξV, hξD⟩ := mem_closure_iff.mp
        (hD₀_dense (mem_measureSpace_P_iff.mp hμq).2) V hVo hμU
      exact ⟨⟨ξ, hD₀_sub q hξD⟩, hξV, hD₀_sub p hξD⟩

/-- Proposition `p:pmpu:1` (`gums-en-corrected.tex:763-766`): every universally
$Q_{[p,q]}$-measurable space is universally $Q^*_{[p,q]}$-measurable. -/
theorem universallyQPQStarMeasurable_of_universallyQPQMeasurable
    {Q : FunctorClass} {p q : MeasureClass} {X : Type*} [TopologicalSpace X]
    (h : IsUniversallyQPQMeasurable Q p q X) : IsUniversallyQPQStarMeasurable Q p q X := by
  rw [isUniversallyQPQMeasurable_iff, isCEmbeddedIn_iff] at h
  rw [isUniversallyQPQStarMeasurable_iff, isCStarEmbeddedIn_iff]
  exact ⟨h.1, h.2.isCStarEmbedded⟩

/-- For $Q \in \{M^+, U, P\}$, if $Q_p(X)$ is $C^*$-embedded in $Q_q(X)$, then $Q_p(X)$ is
$G_\delta$-dense in $Q_q(X)$. -/
theorem convex_subfunctor_cStarEmbedded_implies_gDeltaDense
    {Q : FunctorClass} {p q : MeasureClass} {X : Type*} [TopologicalSpace X]
    (hQ : Q = .MPlus ∨ Q = .U ∨ Q = .P) (h : IsUniversallyQPQStarMeasurable Q p q X) :
    IsGδDenseIn (measureSpace Q p X) (measureSpace Q q X) := by
  rw [isUniversallyQPQStarMeasurable_iff, isCStarEmbeddedIn_iff] at h
  rw [isGδDenseIn_iff]; refine ⟨h.1, ?_⟩
  have hsep : SeparatingDual ℝ C(StoneCech X, ℝ) :=
    separatingDual_continuousMap_compact (StoneCech X)
  let Γ := Module.Basis.ofVectorSpaceIndex ℝ C(StoneCech X, ℝ)
  let b : Module.Basis Γ ℝ C(StoneCech X, ℝ) := Module.Basis.ofVectorSpace ℝ C(StoneCech X, ℝ)
  let φ := weakDualHamelMap b
  have ⟨_, hemb, _⟩ := weakDual_dense_linear_embedding_pi_real b
  let e : ↥(measureSpace Q q X) ≃ₜ φ '' measureSpace Q q X :=
    hemb.homeomorphImage (measureSpace Q q X)
  exact (homeomorph_isGδDense_image_iff e).mp (dense_convex_cStarEmbedded_implies_gDeltaDense
    ((convex_measureSpace Q q X).linear_image φ)
    ((dense_image_homeomorph_iff e).mpr (dense_measureSpace_in_measureSpace hQ))
    ((Homeomorph.isCStarEmbedded_image_iff e).mpr h.2))

private lemma isMeasureClass_subset_of_measureSpace_subset
    {Q : FunctorClass} {p q : MeasureClass} {X : Type*} [TopologicalSpace X]
    (hQ : Q = .MPlus ∨ Q = .U ∨ Q = .P)
    (hsub : measureSpace Q p X ⊆ measureSpace Q q X) :
    isMeasureClass p X ⊆ isMeasureClass q X := by
  rcases isEmpty_or_nonempty X with hXe | hXne
  · intro ξ _; rw [measureDual_eq_zero_of_isEmpty ξ]; exact zero_mem_measureClass q X
  · rcases hQ with rfl | rfl | rfl
    · intro ξ hξ
      obtain ⟨hp, hn⟩ := (mem_isMeasureClass_iff_posPart_negPart p X).mp hξ
      have hp' := mem_measureSpace_MPlus_iff.mpr ⟨hp, posPartDual_mem_nonnegMeasures ξ⟩
      have hn' := mem_measureSpace_MPlus_iff.mpr ⟨hn, negPartDual_mem_nonnegMeasures ξ⟩
      exact (mem_isMeasureClass_iff_posPart_negPart q X).mpr
        ⟨(mem_measureSpace_MPlus_iff.mp (hsub hp')).1, (mem_measureSpace_MPlus_iff.mp (hsub hn')).1⟩
    · intro ξ hξ
      by_cases h0 : ‖measureDualToStrong (StoneCech X) ξ‖ = 0
      · have hξ0 : ξ = 0 := (map_eq_zero_iff _ (measureDualToStrong _).injective).mp
          ((norm_eq_zero (a := measureDualToStrong (StoneCech X) ξ)).mp h0)
        exact hξ0 ▸ zero_mem_measureClass q X
      · let c : ℝ := ‖measureDualToStrong (StoneCech X) ξ‖
        have hc : 0 < c := lt_of_le_of_ne
          (ContinuousLinearMap.opNorm_nonneg (measureDualToStrong (StoneCech X) ξ)) (Ne.symm h0)
        have hsmul_p : c⁻¹ • ξ ∈ measureSpace .U p X := mem_measureSpace_U_iff.mpr
          ⟨(mem_measureClassSubmodule_iff p X).mp ((measureClassSubmodule p X).smul_mem c⁻¹
            ((mem_measureClassSubmodule_iff p X).mpr hξ)), (mem_unitBallMeasures_iff _).mpr (by
              rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
                inv_mul_cancel₀ h0])⟩
        have hsmul_q : c⁻¹ • ξ ∈ isMeasureClass q X := (mem_measureSpace_U_iff.mp (hsub hsmul_p)).1
        rw [show ξ = c • (c⁻¹ • ξ) by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]]
        exact (mem_measureClassSubmodule_iff q X).mp
          ((measureClassSubmodule q X).smul_mem c ((mem_measureClassSubmodule_iff q X).mpr hsmul_q))
    · intro ξ hξ
      rw [isMeasureClass_eq_cone_diff p X] at hξ
      obtain ⟨μ, hμp, ν, hνp, t, r, _, _, rfl⟩ := hξ
      exact (mem_measureClassSubmodule_iff q X).mp ((measureClassSubmodule q X).sub_mem
        ((measureClassSubmodule q X).smul_mem t
          ((mem_measureClassSubmodule_iff q X).mpr (mem_measureSpace_P_iff.mp (hsub hμp)).1))
        ((measureClassSubmodule q X).smul_mem r
          ((mem_measureClassSubmodule_iff q X).mpr (mem_measureSpace_P_iff.mp (hsub hνp)).1)))

/-- Theorem `t:pmpu:2` (`gums-en-corrected.tex:768-771`): for $Q \in \{M^+, U, P\}$, if $X$ is
universally $Q^*_{[p,q]}$-measurable, then $X$ is universally $M_{[p,q]}$-measurable. -/
theorem universallyM_pq_of_convex_subfunctor_star
    {Q : FunctorClass} {p q : MeasureClass} {X : Type*} [TopologicalSpace X]
    (hQ : Q = .MPlus ∨ Q = .U ∨ Q = .P)
    (h : IsUniversallyQPQStarMeasurable Q p q X) : IsUniversallyQPQMeasurable .M p q X := by
  have hgd := convex_subfunctor_cStarEmbedded_implies_gDeltaDense hQ h
  have hpq : isMeasureClass p X ⊆ isMeasureClass q X :=
    isMeasureClass_subset_of_measureSpace_subset hQ (isGδDenseIn_iff.mp hgd).1
  refine ((tfae_universallyM_pq_measurable hpq).out 4 1).mp fun μ hμ hseq ↦ ?_
  have match_in_Q : ∀ η ∈ measureSpace Q q X,
      ∃ ξ ∈ measureSpace Q p X, ∀ n : ℕ, ξ (hseq n) = η (hseq n) := fun η hη ↦ by
    let η' : ↥(measureSpace Q q X) := ⟨η, hη⟩
    let G : Set ↥(measureSpace Q q X) := {ξ | ∀ n : ℕ, ξ.1 (hseq n) = η'.1 (hseq n)}
    obtain ⟨ξ', hξ'p, hξ'G⟩ :=
      (isGδDense_iff.mp (isGδDenseIn_iff.mp hgd).2) G (isGδ_eq_eval_seq η' hseq) ⟨η', fun _ ↦ rfl⟩
    exact ⟨ξ'.1, hξ'p, hξ'G⟩
  rcases isEmpty_or_nonempty X with hXe | hXne
  · exact ⟨0, zero_mem_measureClass p X, fun n ↦ by rw [measureDual_eq_zero_of_isEmpty μ]⟩
  · rcases hQ with rfl | rfl | rfl
    · obtain ⟨hp, hn⟩ := (mem_isMeasureClass_iff_posPart_negPart q X).mp hμ
      obtain ⟨ν₁, hν₁p, hν₁eq⟩ := match_in_Q (posPartDual (StoneCech X) μ)
        (mem_measureSpace_MPlus_iff.mpr ⟨hp, posPartDual_mem_nonnegMeasures μ⟩)
      obtain ⟨ν₂, hν₂p, hν₂eq⟩ := match_in_Q (negPartDual (StoneCech X) μ)
        (mem_measureSpace_MPlus_iff.mpr ⟨hn, negPartDual_mem_nonnegMeasures μ⟩)
      refine ⟨ν₁ - ν₂, (mem_measureClassSubmodule_iff p X).mp ((measureClassSubmodule p X).sub_mem
        ((mem_measureClassSubmodule_iff p X).mpr (mem_measureSpace_MPlus_iff.mp hν₁p).1)
        ((mem_measureClassSubmodule_iff p X).mpr (mem_measureSpace_MPlus_iff.mp hν₂p).1)),
        fun n ↦ ?_⟩
      change ν₁ (hseq n) - ν₂ (hseq n) = μ (hseq n); rw [hν₁eq n, hν₂eq n]
      exact DFunLike.congr_fun (posPartDual_sub_negPartDual (StoneCech X) μ) (hseq n)
    · by_cases h0 : ‖measureDualToStrong (StoneCech X) μ‖ = 0
      · have hμ0 : μ = 0 := (map_eq_zero_iff _ (measureDualToStrong _).injective).mp
          ((norm_eq_zero (a := measureDualToStrong (StoneCech X) μ)).mp h0)
        exact ⟨0, zero_mem_measureClass p X, fun n ↦ by rw [hμ0]⟩
      · let c : ℝ := ‖measureDualToStrong (StoneCech X) μ‖
        have hc : 0 < c := lt_of_le_of_ne
          (ContinuousLinearMap.opNorm_nonneg (measureDualToStrong (StoneCech X) μ)) (Ne.symm h0)
        have hcμ : c⁻¹ • μ ∈ measureSpace .U q X := mem_measureSpace_U_iff.mpr
          ⟨(mem_measureClassSubmodule_iff q X).mp ((measureClassSubmodule q X).smul_mem c⁻¹
            ((mem_measureClassSubmodule_iff q X).mpr hμ)), (mem_unitBallMeasures_iff _).mpr (by
              rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
                inv_mul_cancel₀ h0])⟩
        obtain ⟨η, hηp, hηeq⟩ := match_in_Q (c⁻¹ • μ) hcμ
        refine ⟨c • η, (mem_measureClassSubmodule_iff p X).mp
          ((measureClassSubmodule p X).smul_mem c
            ((mem_measureClassSubmodule_iff p X).mpr (mem_measureSpace_U_iff.mp hηp).1)),
          fun n ↦ ?_⟩
        change c * η (hseq n) = μ (hseq n); rw [hηeq n]
        change c * (c⁻¹ * μ (hseq n)) = μ (hseq n)
        rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    · rw [isMeasureClass_eq_cone_diff q X] at hμ
      obtain ⟨μ₁, hμ₁q, μ₂, hμ₂q, t, r, _, _, rfl⟩ := hμ
      obtain ⟨ν₁, hν₁p, hν₁eq⟩ := match_in_Q μ₁ hμ₁q
      obtain ⟨ν₂, hν₂p, hν₂eq⟩ := match_in_Q μ₂ hμ₂q
      refine ⟨t • ν₁ - r • ν₂, (mem_measureClassSubmodule_iff p X).mp
        ((measureClassSubmodule p X).sub_mem
          ((measureClassSubmodule p X).smul_mem t
            ((mem_measureClassSubmodule_iff p X).mpr (mem_measureSpace_P_iff.mp hν₁p).1))
          ((measureClassSubmodule p X).smul_mem r
            ((mem_measureClassSubmodule_iff p X).mpr (mem_measureSpace_P_iff.mp hν₂p).1))),
        fun n ↦ ?_⟩
      change t * ν₁ (hseq n) - r * ν₂ (hseq n) = t * μ₁ (hseq n) - r * μ₂ (hseq n)
      rw [hν₁eq n, hν₂eq n]

end SubfunctorReductions

/-! ### 2. Equivalence between `P` and `M+` (`t:pmpu:3`) -/

section PAndMPlusEquivalence

private lemma dist_le_two_mul_of_abs_le {α : Type*} {f : α → ℝ} {M : ℝ}
    (hf : ∀ a, |f a| ≤ M) (x y : α) : dist (f x) (f y) ≤ 2 * M := by
  rw [Real.dist_eq, abs_sub_le_iff]
  have hx := abs_le.mp (hf x); have hy := abs_le.mp (hf y); constructor <;> linarith

private noncomputable def preimageSubsetEquiv {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (hAB : A ⊆ B) : ↥((Subtype.val : B → Z) ⁻¹' A) ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, hAB x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma hext_of_cEmbedded {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (hAB : A ⊆ B) (hC : TopologicalSpace.IsCEmbedded ((Subtype.val : B → Z) ⁻¹' A))
    (φ : C(A, ℝ)) : ∃ Φ : C(B, ℝ), ∀ a : A, Φ ⟨a.1, hAB a.2⟩ = φ a := by
  let e := preimageSubsetEquiv hAB
  obtain ⟨Φ, hΦ⟩ := hC (φ.comp ⟨e, e.continuous⟩)
  exact ⟨Φ, fun a ↦ hΦ ⟨⟨a.1, hAB a.2⟩, a.2⟩⟩

private lemma hext_of_cStarEmbedded {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (hAB : A ⊆ B) (hCS : TopologicalSpace.IsCStarEmbedded ((Subtype.val : B → Z) ⁻¹' A))
    {M : ℝ} (hM : 0 ≤ M) (φ : C(A, ℝ)) (hφM : ∀ a : A, |φ a| ≤ M) :
    ∃ Φ : C(B, ℝ), (∀ a : A, Φ ⟨a.1, hAB a.2⟩ = φ a) ∧ ∀ b : B, |Φ b| ≤ M := by
  let e := preimageSubsetEquiv hAB
  let φb : ↥((Subtype.val : B → Z) ⁻¹' A) →ᵇ ℝ :=
    { toFun := fun a ↦ φ (e a)
      continuous_toFun := φ.continuous.comp e.continuous
      map_bounded' := ⟨2 * M, dist_le_two_mul_of_abs_le fun x ↦ hφM (e x)⟩ }
  obtain ⟨Φb, hΦb⟩ := (TopologicalSpace.isCStarEmbedded_iff.mp hCS) φb
  refine ⟨⟨fun b ↦ max (-M) (min M (Φb b)),
    continuous_const.max (continuous_const.min Φb.continuous)⟩, fun a ↦ ?_, fun b ↦ ?_⟩
  · have hval : Φb ⟨a.1, hAB a.2⟩ = φ a := DFunLike.congr_fun hΦb ⟨⟨a.1, hAB a.2⟩, a.2⟩
    have hmem := abs_le.mp (hφM a)
    change max (-M) (min M (Φb ⟨a.1, hAB a.2⟩)) = φ a
    rw [hval, min_eq_right hmem.2, max_eq_right hmem.1]
  · rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma isCEmbedded_of_ext {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (hAB : A ⊆ B)
    (hext : ∀ f : C(A, ℝ), ∃ G : C(B, ℝ), ∀ a : A, G ⟨a.1, hAB a.2⟩ = f a) :
    TopologicalSpace.IsCEmbedded ((Subtype.val : B → Z) ⁻¹' A) := fun f ↦ by
  let e := (preimageSubsetEquiv hAB).symm
  obtain ⟨G, hG⟩ := hext (f.comp ⟨e, e.continuous⟩)
  exact ⟨G, fun a ↦ hG ⟨a.1.1, a.2⟩⟩

private lemma isCStarEmbedded_of_ext {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (hAB : A ⊆ B)
    (hext : ∀ (M : ℝ), 0 ≤ M → ∀ f : C(A, ℝ), (∀ a : A, |f a| ≤ M) →
      ∃ G : C(B, ℝ), (∀ a : A, G ⟨a.1, hAB a.2⟩ = f a) ∧ ∀ b : B, |G b| ≤ M) :
    TopologicalSpace.IsCStarEmbedded ((Subtype.val : B → Z) ⁻¹' A) :=
  TopologicalSpace.isCStarEmbedded_iff.mpr fun f ↦ by
    let e := (preimageSubsetEquiv hAB).symm
    obtain ⟨G, hG, hGM⟩ := hext ‖f‖ (norm_nonneg f)
      ⟨fun a ↦ f (e a), f.continuous.comp e.continuous⟩ fun a ↦ by
        simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f (e a)
    exact ⟨⟨G, ⟨2 * ‖f‖, dist_le_two_mul_of_abs_le hGM⟩⟩,
      DFunLike.ext _ _ fun a ↦ hG ⟨a.1.1, a.2⟩⟩

private noncomputable def normProb {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    (μ : measureSpace .MPlus k X) (hμ : 0 < μ.1 1) : measureSpace .P k X :=
  ⟨(μ.1 1)⁻¹ • μ.1, mem_measureSpace_P_iff.mpr ⟨(mem_measureClassSubmodule_iff k X).mp
    ((measureClassSubmodule k X).smul_mem (μ.1 1)⁻¹
      ((mem_measureClassSubmodule_iff k X).mpr (mem_measureSpace_MPlus_iff.mp μ.2).1)),
    (mem_probMeasures_iff _).mpr ⟨(mem_nonnegMeasures_iff _).mpr fun h hh ↦
      smul_nonneg (inv_nonneg.mpr hμ.le) ((mem_nonnegMeasures_iff _).mp
        (mem_measureSpace_MPlus_iff.mp μ.2).2 h hh),
      by change (μ.1 1)⁻¹ * μ.1 1 = 1; exact inv_mul_cancel₀ hμ.ne'⟩⟩⟩

private lemma continuous_normProb {k : MeasureClass} {X : Type*} [TopologicalSpace X] :
    Continuous (fun μ : {μ : measureSpace .MPlus k X | 0 < μ.1 1} ↦ normProb μ.1 μ.2) := by
  dsimp only [normProb]
  have hev : Continuous (fun μ : measureSpace .MPlus k X ↦ μ.1 1) :=
    (WeakDual.eval_continuous (𝕜 := ℝ) (1 : C(StoneCech X, ℝ))).comp continuous_subtype_val
  exact ((hev.comp continuous_subtype_val).inv₀ fun μ ↦
    (show 0 < μ.1.1 1 from μ.2).ne').smul
    (continuous_subtype_val.comp continuous_subtype_val) |>.subtype_mk _

private noncomputable def coneSmul {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    [Nonempty X] (t : ℝ) (ν : measureSpace .P k X) : measureSpace .MPlus k X :=
  ⟨(max 0 t) • ν.1, (measureSpace_MPlus_eq_cone k X).symm ▸
    ⟨ν.1, ν.2, max 0 t, le_max_left 0 t, rfl⟩⟩

private lemma continuous_coneSmul {k : MeasureClass} {X : Type*} [TopologicalSpace X]
    [Nonempty X] : Continuous (fun p : ℝ × measureSpace .P k X ↦ coneSmul p.1 p.2) :=
  ((continuous_const.max continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private lemma continuousAt_of_eqOn_open {Z : Type*} [TopologicalSpace Z]
    {U : Set Z} (hUo : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U)
    {loc : U → ℝ} (hloc : Continuous loc) {g : Z → ℝ}
    (hg : ∀ z (hz : z ∈ U), g z = loc ⟨z, hz⟩) : ContinuousAt g z₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp (isOpen_lt (hloc.dist continuous_const)
    continuous_const : IsOpen {z : U | dist (loc z) (loc ⟨z₀, hz₀⟩) < ε})
  have hz₀W : z₀ ∈ W ∩ U :=
    ⟨by change (⟨z₀, hz₀⟩ : U) ∈ Subtype.val ⁻¹' W; rw [hWU]; simpa using hε, hz₀⟩
  filter_upwards [(hWo.inter hUo).mem_nhds hz₀W] with z ⟨hzW, hzU⟩
  have hmem : (⟨z, hzU⟩ : U) ∈ Subtype.val ⁻¹' W := hzW; rw [hWU] at hmem
  simpa [hg z hzU, hg z₀ hz₀] using hmem

private lemma extend_P_of_MPlus {p q : MeasureClass} {X : Type*} [TopologicalSpace X]
    (hsub : measureSpace .MPlus p X ⊆ measureSpace .MPlus q X)
    (useBound : Prop) (B : ℝ) (hB0 : 0 ≤ B)
    (hext : ∀ g : C(measureSpace .MPlus p X, ℝ), (useBound → ∀ μ, |g μ| ≤ B) →
      ∃ G : C(measureSpace .MPlus q X, ℝ),
        (∀ μ : measureSpace .MPlus p X, G ⟨μ.1, hsub μ.2⟩ = g μ) ∧
        (useBound → ∀ μ, |G μ| ≤ B)) :
    measureSpace .P p X ⊆ measureSpace .P q X ∧
    ∀ f : C(measureSpace .P p X, ℝ), (useBound → ∀ ν, |f ν| ≤ B) →
      ∃ F : C(measureSpace .P q X, ℝ),
        (∀ ν : measureSpace .P p X, ∀ hq : ν.1 ∈ measureSpace .P q X, F ⟨ν.1, hq⟩ = f ν) ∧
        (useBound → ∀ ν, |F ν| ≤ B) := by
  have hP_sub : measureSpace .P p X ⊆ measureSpace .P q X := fun ν hν ↦ by
    have hν' := mem_measureSpace_P_iff.mp hν
    exact mem_measureSpace_P_iff.mpr ⟨(mem_measureSpace_MPlus_iff.mp
      (hsub (mem_measureSpace_MPlus_iff.mpr ⟨hν'.1, ((mem_probMeasures_iff _).mp hν'.2).1⟩))).1,
      hν'.2⟩
  refine ⟨hP_sub, fun f hfB ↦ ?_⟩
  let χ : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 * t - 1))
  have hχ_cont : Continuous χ := continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_id).sub continuous_const))
  have hχ_01 : ∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_le_half : ∀ t : ℝ, t ≤ 1 / 2 → χ t = 0 := fun t ht ↦
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχ_one : χ 1 = 1 := by norm_num [χ]
  let gFun : measureSpace .MPlus p X → ℝ := fun μ ↦
    if h : 1 / 2 < μ.1 1 then χ (μ.1 1) * f (normProb μ (lt_trans (by norm_num) h)) else 0
  let U_pos : Set (measureSpace .MPlus p X) := {μ | 0 < μ.1 1}
  have hev : Continuous (fun μ : measureSpace .MPlus p X ↦ μ.1 1) :=
    (WeakDual.eval_continuous (𝕜 := ℝ) (1 : C(StoneCech X, ℝ))).comp continuous_subtype_val
  have hU_pos_open : IsOpen U_pos := isOpen_lt continuous_const hev
  have hg_cont : Continuous gFun := continuous_iff_continuousAt.mpr fun μ₀ ↦ by
    by_cases hgt : 1 / 2 < μ₀.1 1
    · let U_half : Set (measureSpace .MPlus p X) := {μ | 1 / 2 < μ.1 1}
      let toPos : U_half → U_pos := fun μ ↦ ⟨μ.1, lt_trans (by norm_num : (0 : ℝ) < 1 / 2) μ.2⟩
      have htoPos : Continuous toPos := continuous_subtype_val.subtype_mk _
      exact continuousAt_of_eqOn_open (U := U_half) (isOpen_lt continuous_const hev) hgt
        ((hχ_cont.comp (hev.comp continuous_subtype_val)).mul
          (f.continuous.comp (continuous_normProb.comp htoPos)))
        fun μ hμ ↦ dite_eq_left hμ
    · push Not at hgt
      rcases lt_or_eq_of_le hgt with hlt | heq
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isOpen_lt hev continuous_const).mem_nhds hlt] with μ hμ
        exact (dite_eq_right (not_lt.mpr hμ.le) : gFun μ = 0).symm
      · have hμ₀_pos : 0 < μ₀.1 1 := by linarith
        let M : ℝ := |f (normProb μ₀ hμ₀_pos)| + 1; have hM_pos : 0 < M := by positivity
        obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp (isOpen_lt
          (f.continuous.comp continuous_normProb).abs continuous_const :
            IsOpen {μ : U_pos | |f (normProb μ.1 μ.2)| < M})
        have hzW : μ₀ ∈ W ∩ U_pos := ⟨by
          change (⟨μ₀, hμ₀_pos⟩ : U_pos) ∈ Subtype.val ⁻¹' W; rw [hWU]; dsimp [M]; linarith,
          hμ₀_pos⟩
        have hV_nhds : {μ | ∃ h : 0 < μ.1 1, |f (normProb μ h)| ≤ M} ∈ 𝓝 μ₀ := by
          filter_upwards [(hWo.inter hU_pos_open).mem_nhds hzW] with μ ⟨hμW, hμ_pos⟩
          have hmem : (⟨μ, hμ_pos⟩ : U_pos) ∈ Subtype.val ⁻¹' W := hμW; rw [hWU] at hmem
          exact ⟨hμ_pos, hmem.le⟩
        have hg0 : gFun μ₀ = 0 := dite_eq_right (not_lt.mpr hgt)
        rw [ContinuousAt, hg0, Metric.tendsto_nhds]; intro ε hε
        have hχ_tend : Tendsto (fun μ : measureSpace .MPlus p X ↦ χ (μ.1 1)) (𝓝 μ₀) (𝓝 0) := by
          rw [← hχ_le_half _ heq.le, heq]
          exact ((hχ_cont.comp hev).tendsto μ₀).trans (by simp [heq])
        filter_upwards [hV_nhds, Metric.tendsto_nhds.mp hχ_tend (ε / M) (div_pos hε hM_pos)]
          with μ ⟨_, hμM⟩ hμχ
        rw [Real.dist_eq, sub_zero] at hμχ ⊢
        by_cases hμ1 : 1 / 2 < μ.1 1
        · rw [show gFun μ = χ (μ.1 1) * f (normProb μ (lt_trans (by norm_num) hμ1)) from
            dite_eq_left hμ1, abs_mul]
          exact (mul_le_mul_of_nonneg_left hμM (abs_nonneg _)).trans_lt
            ((mul_lt_mul_of_pos_right hμχ hM_pos).trans_eq (div_mul_cancel₀ ε hM_pos.ne'))
        · rw [show gFun μ = 0 from dite_eq_right hμ1, abs_zero]; exact hε
  have hgB : useBound → ∀ μ, |gFun μ| ≤ B := fun hub μ ↦ by
    by_cases hμ1 : 1 / 2 < μ.1 1
    · rw [show gFun μ = χ (μ.1 1) * f (normProb μ (lt_trans (by norm_num) hμ1)) from
        dite_eq_left hμ1, abs_mul, abs_of_nonneg (hχ_01 (μ.1 1)).1]
      exact (mul_le_mul (hχ_01 (μ.1 1)).2 (hfB hub _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul B)
    · rw [show gFun μ = 0 from dite_eq_right hμ1, abs_zero]; exact hB0
  obtain ⟨G, hG_ext, hG_B⟩ := hext ⟨gFun, hg_cont⟩ hgB
  let toMPlus (k : MeasureClass) (ν : measureSpace .P k X) : measureSpace .MPlus k X := ⟨ν.1,
    mem_measureSpace_MPlus_iff.mpr ⟨(mem_measureSpace_P_iff.mp ν.2).1,
      ((mem_probMeasures_iff _).mp (mem_measureSpace_P_iff.mp ν.2).2).1⟩⟩
  refine ⟨⟨fun ν ↦ G (toMPlus q ν), G.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
    fun ν hq ↦ ?_, fun hub ν ↦ hG_B hub _⟩
  change G (toMPlus q ⟨ν.1, hq⟩) = f ν
  rw [show toMPlus q ⟨ν.1, hq⟩ = ⟨(toMPlus p ν).1, hsub (toMPlus p ν).2⟩ from rfl,
    hG_ext (toMPlus p ν)]
  change gFun (toMPlus p ν) = f ν
  have hν1 : ν.1 1 = 1 := ((mem_probMeasures_iff _).mp (mem_measureSpace_P_iff.mp ν.2).2).2
  have hgt : 1 / 2 < (toMPlus p ν).1 1 := by change 1 / 2 < ν.1 1; rw [hν1]; norm_num
  rw [show gFun (toMPlus p ν) = χ ((toMPlus p ν).1 1) *
      f (normProb (toMPlus p ν) (lt_trans (by norm_num) hgt)) from dite_eq_left hgt,
    show χ ((toMPlus p ν).1 1) = 1 from by change χ (ν.1 1) = 1; rw [hν1]; exact hχ_one, one_mul]
  congr 1; ext : 1; change (ν.1 1)⁻¹ • ν.1 = ν.1; rw [hν1, inv_one, one_smul]

private lemma continuous_sSup_Icc {Z : Type*} [TopologicalSpace Z] {a b : ℝ} (hab : a ≤ b)
    {φ : Z × Set.Icc a b → ℝ} (hφ : Continuous φ) :
    Continuous (fun z : Z ↦ sSup (Set.range fun t : Set.Icc a b ↦ φ (z, t))) := by
  let K := Set.Icc a b
  have hKne : Nonempty K := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have hKcomp : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let M : Z → ℝ := fun z ↦ sSup (Set.range fun t : K ↦ φ (z, t))
  have hBdd : ∀ z : Z, BddAbove (Set.range fun t : K ↦ φ (z, t)) := fun z ↦
    (isCompact_range (hφ.comp (continuous_const.prodMk continuous_id))).bddAbove
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ :=
      (lt_csSup_iff (hBdd z₀) (Set.range_nonempty _)).mp (by linarith : M z₀ - ε / 2 < M z₀)
    have hW₁_nhds : {z : Z | M z₀ - ε < φ (z, t₀)} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const (hφ.comp (continuous_id.prodMk continuous_const))).mem_nhds
        (by dsimp; linarith)
    choose U V hUo hVo hz₀U htV hUV using fun t : K ↦ isOpen_prod_iff.mp
      (isOpen_lt hφ continuous_const) z₀ t
      ((le_csSup (hBdd z₀) (mem_range_self t)).trans_lt (by linarith : M z₀ < M z₀ + ε / 2))
    obtain ⟨F, hFcov⟩ :=
      isCompact_univ.elim_finite_subcover V hVo fun t _ ↦ mem_iUnion.mpr ⟨t, htV t⟩
    have hW₂_nhds : (⋂ t ∈ F, U t) ∈ 𝓝 z₀ :=
      (F.finite_toSet.isOpen_biInter fun t _ ↦ hUo t).mem_nhds (mem_iInter₂.mpr fun t _ ↦ hz₀U t)
    filter_upwards [hW₁_nhds, hW₂_nhds] with z hz₁ hz₂
    have hlo : M z₀ - ε < M z := lt_of_lt_of_le hz₁ (le_csSup (hBdd z) (mem_range_self t₀))
    have hhi : M z ≤ M z₀ + ε / 2 := csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨s, rfl⟩
      obtain ⟨t, htF, hsV⟩ := mem_iUnion₂.mp (hFcov (mem_univ s))
      exact (hUV t ⟨mem_iInter₂.mp hz₂ t htF, hsV⟩).le)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma continuous_sInf_Icc {Z : Type*} [TopologicalSpace Z] {a b : ℝ} (hab : a ≤ b)
    {φ : Z × Set.Icc a b → ℝ} (hφ : Continuous φ) :
    Continuous (fun z : Z ↦ sInf (Set.range fun t : Set.Icc a b ↦ φ (z, t))) := by
  have hKne : Nonempty (Set.Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have hKcomp : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have heq : (fun z : Z ↦ sInf (Set.range fun t : Set.Icc a b ↦ φ (z, t))) =
      fun z : Z ↦ - sSup (Set.range fun t : Set.Icc a b ↦ - φ (z, t)) := funext fun z ↦ by
    have hb1 : BddBelow (Set.range fun t : Set.Icc a b ↦ φ (z, t)) :=
      (isCompact_range (hφ.comp (continuous_const.prodMk continuous_id))).bddBelow
    have hb2 : BddAbove (Set.range fun t : Set.Icc a b ↦ - φ (z, t)) :=
      (isCompact_range (hφ.neg.comp (continuous_const.prodMk continuous_id))).bddAbove
    refine le_antisymm
      (le_neg.mpr (csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦
        ht ▸ neg_le_neg (csInf_le hb1 (mem_range_self t))))
      (le_csInf (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦
        ht ▸ neg_le.mpr (le_csSup hb2 (mem_range_self t)))
  rw [heq]; exact (continuous_sSup_Icc hab hφ.neg).neg

private lemma weakDual_uniform_ball_on_probMeasures {X : Type*} [TopologicalSpace X]
    {V : Set (MeasureDual (StoneCech X))} (hVo : IsOpen V)
    (h0V : (0 : MeasureDual (StoneCech X)) ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ →
      ∀ ν ∈ probMeasures (StoneCech X), t • ν ∈ V := by
  have hemb : Topology.IsEmbedding
      (fun (ν : MeasureDual (StoneCech X)) (g : C(StoneCech X, ℝ)) ↦ ν g) :=
    WeakBilin.isEmbedding ContinuousLinearMap.coe_injective
  obtain ⟨W, hWo, hWV⟩ := hemb.isInducing.isOpen_iff.mp hVo
  have h0W : (0 : C(StoneCech X, ℝ) → ℝ) ∈ W := by
    change (0 : MeasureDual (StoneCech X)) ∈
      (fun (ν : MeasureDual (StoneCech X)) (g : C(StoneCech X, ℝ)) ↦ ν g) ⁻¹' W
    rw [hWV]; exact h0V
  obtain ⟨F, r, hr_pos, hFr⟩ := exists_pi_box_metric_around hWo h0W
  let B : ℝ := 1 + ∑ g ∈ F, ‖g‖
  have hB_pos : 0 < B :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨r / B, div_pos hr_pos hB_pos, fun t ht_nn ht_lt ν hν ↦ ?_⟩
  have hνp := (mem_probMeasures_iff _).mp hν
  have hmemW : (fun g ↦ (t • ν) g) ∈ W := hFr _ fun g hgF ↦ by
    rw [Pi.zero_apply, sub_zero]
    have hnorm : |ν g| ≤ ‖g‖ := by
      have h := (measureDualToStrong (StoneCech X) ν).le_opNorm g
      rwa [measureDualToStrong_apply, norm_eq_apply_one_of_mem_nonnegMeasures hνp.1,
        hνp.2, one_mul] at h
    have hgB : ‖g‖ < B := by
      have hle := Finset.single_le_sum (fun g' _ ↦ norm_nonneg g') hgF; dsimp [B]; linarith
    change |t * ν g| < r; rw [abs_mul, abs_of_nonneg ht_nn]
    exact (mul_le_mul_of_nonneg_left (hnorm.trans hgB.le) ht_nn).trans_lt
      ((mul_lt_mul_of_pos_right ht_lt hB_pos).trans_eq (div_mul_cancel₀ r hB_pos.ne'))
  change (t • ν) ∈ (fun (ξ : MeasureDual (StoneCech X)) (g : C(StoneCech X, ℝ)) ↦ ξ g) ⁻¹' W
    at hmemW
  rwa [hWV] at hmemW

private lemma extend_MPlus_of_P {p q : MeasureClass} {X : Type*} [TopologicalSpace X] [Nonempty X]
    (hP_gd : IsGδDenseIn (measureSpace .P p X) (measureSpace .P q X))
    (useBound : Prop) (B : ℝ)
    (hext : ∀ φ : C(measureSpace .P p X, ℝ), (useBound → ∀ ν, |φ ν| ≤ B) →
      ∃ Φ : C(measureSpace .P q X, ℝ),
        (∀ ν : measureSpace .P p X, Φ ⟨ν.1, (isGδDenseIn_iff.mp hP_gd).1 ν.2⟩ = φ ν) ∧
        (useBound → ∀ ν, |Φ ν| ≤ B)) :
    measureSpace .MPlus p X ⊆ measureSpace .MPlus q X ∧
    ∀ f : C(measureSpace .MPlus p X, ℝ), (useBound → ∀ μ, |f μ| ≤ B) →
      ∃ G : C(measureSpace .MPlus q X, ℝ),
        (∀ μ : measureSpace .MPlus p X, ∀ hq : μ.1 ∈ measureSpace .MPlus q X, G ⟨μ.1, hq⟩ = f μ) ∧
        (useBound → ∀ μ, |G μ| ≤ B) := by
  have hP_sub : measureSpace .P p X ⊆ measureSpace .P q X := (isGδDenseIn_iff.mp hP_gd).1
  have hM_sub : measureSpace .MPlus p X ⊆ measureSpace .MPlus q X := fun μ hμ ↦ by
    rw [measureSpace_MPlus_eq_cone] at hμ ⊢
    obtain ⟨ν, hνp, t, ht, rfl⟩ := hμ; exact ⟨ν, hP_sub hνp, t, ht, rfl⟩
  have hP_dense : Dense ((Subtype.val : measureSpace .P q X → MeasureDual (StoneCech X)) ⁻¹'
      measureSpace .P p X) := dense_measureSpace_in_measureSpace (Or.inr (Or.inr rfl))
  refine ⟨hM_sub, fun f hfB ↦ ?_⟩
  let chooseExt : ∀ t : ℝ, ∃ Φ : C(measureSpace .P q X, ℝ),
      (∀ ν : measureSpace .P p X, Φ ⟨ν.1, hP_sub ν.2⟩ = f (coneSmul t ν)) ∧
      (useBound → ∀ ν, |Φ ν| ≤ B) := fun t ↦
    hext ⟨fun ν ↦ f (coneSmul t ν), f.continuous.comp (continuous_coneSmul.comp
      (continuous_const.prodMk continuous_id))⟩ (fun hub ν ↦ hfB hub _)
  let F : ℝ → C(measureSpace .P q X, ℝ) := fun t ↦ Classical.choose (chooseExt t)
  have hF_ext : ∀ t (ν : measureSpace .P p X), F t ⟨ν.1, hP_sub ν.2⟩ = f (coneSmul t ν) :=
    fun t ν ↦ (Classical.choose_spec (chooseExt t)).1 ν
  have hF_B : ∀ t, useBound → ∀ ν, |F t ν| ≤ B :=
    fun t hub ν ↦ (Classical.choose_spec (chooseExt t)).2 hub ν
  let zeroM : measureSpace .MPlus p X := ⟨0, mem_measureSpace_MPlus_iff.mpr
    ⟨zero_mem_measureClass p X, (mem_nonnegMeasures_iff _).mpr fun g _ ↦ by
      rw [zero_measureDual_apply]⟩⟩
  let Gfun : measureSpace .MPlus q X → ℝ := fun μ ↦
    if h : 0 < μ.1 1 then F (μ.1 1) (normProb μ h) else f zeroM
  have hG_ext : ∀ μ : measureSpace .MPlus p X, ∀ hq : μ.1 ∈ measureSpace .MPlus q X,
      Gfun ⟨μ.1, hq⟩ = f μ := fun μ hq ↦ by
    by_cases hpos : 0 < μ.1 1
    · have hG : Gfun ⟨μ.1, hq⟩ = F (μ.1 1) (normProb (⟨μ.1, hq⟩ : measureSpace .MPlus q X) hpos) :=
        dite_eq_left hpos
      have hnp : normProb (⟨μ.1, hq⟩ : measureSpace .MPlus q X) hpos =
          ⟨(normProb μ hpos).1, hP_sub (normProb μ hpos).2⟩ := Subtype.ext rfl
      rw [hG, hnp, hF_ext (μ.1 1) (normProb μ hpos)]; congr 1; ext : 1
      change max 0 (μ.1 1) • ((μ.1 1)⁻¹ • μ.1) = μ.1
      rw [max_eq_right hpos.le, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · have h0_le : 0 ≤ μ.1 1 := (mem_nonnegMeasures_iff _).mp
        (mem_measureSpace_MPlus_iff.mp μ.2).2 1 fun _ ↦ zero_le_one
      have hμ0 : μ.1 = 0 := (map_eq_zero_iff _ (measureDualToStrong _).injective).mp
        ((norm_eq_zero (a := measureDualToStrong _ μ.1)).mp
          (by rw [norm_eq_apply_one_of_mem_nonnegMeasures (mem_measureSpace_MPlus_iff.mp μ.2).2,
            le_antisymm (not_lt.mp hpos) h0_le]))
      have hG : Gfun ⟨μ.1, hq⟩ = f zeroM := dite_eq_right hpos
      rw [hG]; exact congrArg f (Subtype.ext hμ0.symm)
  have hG_cont : Continuous Gfun := continuous_iff_continuousAt.mpr fun μ₀ ↦ by
    have hevq : Continuous (fun μ : measureSpace .MPlus q X ↦ μ.1 1) :=
      (WeakDual.eval_continuous (𝕜 := ℝ) (1 : C(StoneCech X, ℝ))).comp continuous_subtype_val
    by_cases hμ₀ : 0 < μ₀.1 1
    · let t₀ : ℝ := μ₀.1 1; let ν₀ : measureSpace .P q X := normProb μ₀ hμ₀
      let δ : ℕ → ℝ := fun k ↦ (t₀ / 2) / ((k : ℝ) + 1)
      let a : ℕ → ℝ := fun k ↦ t₀ - δ k; let b : ℕ → ℝ := fun k ↦ t₀ + δ k
      have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
      have hab : ∀ k, a k ≤ b k := fun k ↦ by dsimp [a, b]; linarith [hδ_pos k]
      have ht₀_mem : ∀ k, t₀ ∈ Set.Icc (a k) (b k) := fun k ↦
        ⟨by dsimp [a]; linarith [hδ_pos k], by dsimp [b]; linarith [hδ_pos k]⟩
      let Mfun : ℕ → C(measureSpace .P p X, ℝ) := fun k ↦
        ⟨fun ν ↦ sSup (Set.range fun t : Set.Icc (a k) (b k) ↦ f (coneSmul t.1 ν)),
          continuous_sSup_Icc (hab k) (f.continuous.comp (continuous_coneSmul.comp
            ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)))⟩
      let mfun : ℕ → C(measureSpace .P p X, ℝ) := fun k ↦
        ⟨fun ν ↦ sInf (Set.range fun t : Set.Icc (a k) (b k) ↦ f (coneSmul t.1 ν)),
          continuous_sInf_Icc (hab k) (f.continuous.comp (continuous_coneSmul.comp
            ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)))⟩
      have hBdd_cone : ∀ k (ν : measureSpace .P p X),
          IsCompact (Set.range fun t : Set.Icc (a k) (b k) ↦ f (coneSmul t.1 ν)) := fun k ν ↦ by
        have : CompactSpace (Set.Icc (a k) (b k)) := isCompact_iff_compactSpace.mp isCompact_Icc
        exact isCompact_range (f.continuous.comp (continuous_coneSmul.comp
          (continuous_subtype_val.prodMk continuous_const)))
      have hM_B : ∀ k, useBound → ∀ ν, |Mfun k ν| ≤ B := fun k hub ν ↦ by
        have hKne : Nonempty (Set.Icc (a k) (b k)) := ⟨⟨t₀, ht₀_mem k⟩⟩; rw [abs_le]
        exact ⟨(abs_le.mp (hfB hub (coneSmul t₀ ν))).1.trans
            (le_csSup (hBdd_cone k ν).bddAbove ⟨⟨t₀, ht₀_mem k⟩, rfl⟩),
          csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦
            ht ▸ (abs_le.mp (hfB hub (coneSmul t.1 ν))).2⟩
      have hm_B : ∀ k, useBound → ∀ ν, |mfun k ν| ≤ B := fun k hub ν ↦ by
        have hKne : Nonempty (Set.Icc (a k) (b k)) := ⟨⟨t₀, ht₀_mem k⟩⟩; rw [abs_le]
        exact ⟨le_csInf (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦
            ht ▸ (abs_le.mp (hfB hub (coneSmul t.1 ν))).1,
          (csInf_le (hBdd_cone k ν).bddBelow ⟨⟨t₀, ht₀_mem k⟩, rfl⟩).trans
            (abs_le.mp (hfB hub (coneSmul t₀ ν))).2⟩
      let Mbar : ℕ → C(measureSpace .P q X, ℝ) := fun k ↦ Classical.choose (hext (Mfun k) (hM_B k))
      let mbar : ℕ → C(measureSpace .P q X, ℝ) := fun k ↦ Classical.choose (hext (mfun k) (hm_B k))
      have hMbar_ext : ∀ k (ν : measureSpace .P p X), Mbar k ⟨ν.1, hP_sub ν.2⟩ = Mfun k ν :=
        fun k ν ↦ (Classical.choose_spec (hext (Mfun k) (hM_B k))).1 ν
      have hmbar_ext : ∀ k (ν : measureSpace .P p X), mbar k ⟨ν.1, hP_sub ν.2⟩ = mfun k ν :=
        fun k ν ↦ (Classical.choose_spec (hext (mfun k) (hm_B k))).1 ν
      have h_sandwich : ∀ k t, t ∈ Set.Icc (a k) (b k) → ∀ ν : measureSpace .P q X,
          mbar k ν ≤ F t ν ∧ F t ν ≤ Mbar k ν := fun k t ht ν ↦ by
        have hl : {ν' : measureSpace .P q X | mbar k ν' ≤ F t ν'} ⊇
            (Subtype.val : measureSpace .P q X → _) ⁻¹' measureSpace .P p X := fun ν' hν' ↦ by
          let νp : measureSpace .P p X := ⟨ν'.1, hν'⟩
          change mbar k ⟨νp.1, hP_sub νp.2⟩ ≤ F t ⟨νp.1, hP_sub νp.2⟩
          rw [hmbar_ext k νp, hF_ext t νp]; exact csInf_le (hBdd_cone k νp).bddBelow ⟨⟨t, ht⟩, rfl⟩
        have hu : {ν' : measureSpace .P q X | F t ν' ≤ Mbar k ν'} ⊇
            (Subtype.val : measureSpace .P q X → _) ⁻¹' measureSpace .P p X := fun ν' hν' ↦ by
          let νp : measureSpace .P p X := ⟨ν'.1, hν'⟩
          change F t ⟨νp.1, hP_sub νp.2⟩ ≤ Mbar k ⟨νp.1, hP_sub νp.2⟩
          rw [hMbar_ext k νp, hF_ext t νp]; exact le_csSup (hBdd_cone k νp).bddAbove ⟨⟨t, ht⟩, rfl⟩
        exact ⟨(isClosed_le (mbar k).continuous (F t).continuous).closure_subset_iff.mpr hl
            (hP_dense.closure_eq ▸ mem_univ ν),
          (isClosed_le (F t).continuous (Mbar k).continuous).closure_subset_iff.mpr hu
            (hP_dense.closure_eq ▸ mem_univ ν)⟩
      let S₀ : Set (measureSpace .P q X) :=
        {ν | F t₀ ν = F t₀ ν₀ ∧ ∀ k : ℕ, Mbar k ν = Mbar k ν₀ ∧ mbar k ν = mbar k ν₀}
      have hS₀_gdelta : IsGδ S₀ := by
        rw [show S₀ = (F t₀ ⁻¹' {F t₀ ν₀}) ∩ ⋂ k : ℕ,
            ((Mbar k ⁻¹' {Mbar k ν₀}) ∩ (mbar k ⁻¹' {mbar k ν₀})) from by ext ν; simp [S₀]]
        exact (isClosed_singleton.isGδ.preimage (F t₀).continuous).inter (IsGδ.iInter fun k ↦
          (isClosed_singleton.isGδ.preimage (Mbar k).continuous).inter
            (isClosed_singleton.isGδ.preimage (mbar k).continuous))
      obtain ⟨ν₁, hν₁p, hν₁S⟩ :=
        (isGδDense_iff.mp (isGδDenseIn_iff.mp hP_gd).2) S₀ hS₀_gdelta ⟨ν₀, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
      let ν₁p : measureSpace .P p X := ⟨ν₁.1, hν₁p⟩
      have hF_ν₁ : F t₀ ν₀ = f (coneSmul t₀ ν₁p) := hν₁S.1 ▸ hF_ext t₀ ν₁p
      rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      obtain ⟨η, hη_pos, hη_lt⟩ := Metric.continuousAt_iff.mp
        (f.continuous.comp (continuous_coneSmul.comp
          (continuous_id.prodMk continuous_const))).continuousAt (ε / 3) (by positivity)
      obtain ⟨k, hk⟩ := exists_nat_gt ((t₀ / 2) / η)
      have hδ_lt : δ k < η := (div_lt_iff₀ (by positivity)).mpr
        ((div_lt_iff₀ hη_pos).mp (hk.trans (lt_add_one _)) |>.trans_eq (mul_comm _ _))
      have hKne : Nonempty (Set.Icc (a k) (b k)) := ⟨⟨t₀, ht₀_mem k⟩⟩
      have h_unif : ∀ t : Set.Icc (a k) (b k),
          |f (coneSmul t.1 ν₁p) - f (coneSmul t₀ ν₁p)| < ε / 3 := fun t ↦ by
        have h1 := t.2.1; have h2 := t.2.2; dsimp [a, b] at h1 h2
        exact hη_lt (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      have hM_lt : Mbar k ν₀ < F t₀ ν₀ + ε / 2 := by
        rw [← (hν₁S.2 k).1, hMbar_ext k ν₁p, hF_ν₁]
        have hle : Mfun k ν₁p ≤ f (coneSmul t₀ ν₁p) + ε / 3 :=
          csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ by
            rw [← ht]; linarith [(abs_lt.mp (h_unif t)).2]
        linarith
      have hm_gt : F t₀ ν₀ - ε / 2 < mbar k ν₀ := by
        rw [← (hν₁S.2 k).2, hmbar_ext k ν₁p, hF_ν₁]
        have hge : f (coneSmul t₀ ν₁p) - ε / 3 ≤ mfun k ν₁p :=
          le_csInf (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ by
            rw [← ht]; linarith [(abs_lt.mp (h_unif t)).1]
        linarith
      let U_pos : Set (measureSpace .MPlus q X) := {μ | 0 < μ.1 1}
      obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp ((isOpen_lt
        ((Mbar k).continuous.comp continuous_normProb) continuous_const).inter (isOpen_lt
        continuous_const ((mbar k).continuous.comp continuous_normProb)) :
          IsOpen {μ : U_pos | Mbar k (normProb μ.1 μ.2) < Mbar k ν₀ + ε / 2 ∧
            mbar k ν₀ - ε / 2 < mbar k (normProb μ.1 μ.2)})
      have hzW : μ₀ ∈ W ∩ U_pos := ⟨by
        change (⟨μ₀, hμ₀⟩ : U_pos) ∈ Subtype.val ⁻¹' W; rw [hWU]
        exact ⟨by change Mbar k ν₀ < _; linarith, by change _ < mbar k ν₀; linarith⟩, hμ₀⟩
      have hW₁_nhds : {μ : measureSpace .MPlus q X | a k < μ.1 1 ∧ μ.1 1 < b k} ∈ 𝓝 μ₀ :=
        ((isOpen_lt continuous_const hevq).inter (isOpen_lt hevq continuous_const)).mem_nhds
          ⟨by dsimp [a, t₀]; linarith [hδ_pos k], by dsimp [b, t₀]; linarith [hδ_pos k]⟩
      filter_upwards [hW₁_nhds, (hWo.inter (isOpen_lt continuous_const hevq)).mem_nhds hzW]
        with μ ⟨ha_lt, hb_lt⟩ ⟨hμW, hμ_pos⟩
      have hmem : (⟨μ, hμ_pos⟩ : U_pos) ∈ Subtype.val ⁻¹' W := hμW; rw [hWU] at hmem
      have hmem1 : Mbar k (normProb μ hμ_pos) < Mbar k ν₀ + ε / 2 := hmem.1
      have hmem2 : mbar k ν₀ - ε / 2 < mbar k (normProb μ hμ_pos) := hmem.2
      have hsw := h_sandwich k (μ.1 1) ⟨ha_lt.le, hb_lt.le⟩ (normProb μ hμ_pos)
      rw [Real.dist_eq, show Gfun μ = F (μ.1 1) (normProb μ hμ_pos) from dite_eq_left hμ_pos,
        show Gfun μ₀ = F t₀ ν₀ from dite_eq_left hμ₀, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · have hGμ₀ : Gfun μ₀ = f zeroM := dite_eq_right hμ₀
      rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      obtain ⟨U_p, hU_p_sub, hU_p_open, h0_U_p⟩ := mem_nhds_iff.mp
        ((isOpen_lt (f.continuous.sub continuous_const).abs continuous_const).mem_nhds
          (by simp [half_pos hε]) :
          {ξ : measureSpace .MPlus p X | |f ξ - f zeroM| < ε / 2} ∈ 𝓝 zeroM)
      obtain ⟨V, hVo, hVU_p⟩ := isOpen_induced_iff.mp hU_p_open
      obtain ⟨δ, hδ_pos, hδ_unif⟩ := weakDual_uniform_ball_on_probMeasures hVo (by
        change zeroM ∈ (Subtype.val : measureSpace .MPlus p X → _) ⁻¹' V
        rw [hVU_p]; exact h0_U_p)
      have heq0 : μ₀.1 1 = 0 := le_antisymm (not_lt.mp hμ₀)
        ((mem_nonnegMeasures_iff _).mp (mem_measureSpace_MPlus_iff.mp μ₀.2).2 1 fun _ ↦ zero_le_one)
      filter_upwards [(isOpen_lt hevq continuous_const).mem_nhds
        (by simpa [heq0] using hδ_pos)] with μ hμδ
      by_cases hμ_pos : 0 < μ.1 1
      · have h_dense_bound : {η : measureSpace .P q X | |F (μ.1 1) η - f zeroM| ≤ ε / 2} ⊇
            (Subtype.val : measureSpace .P q X → _) ⁻¹' measureSpace .P p X := fun η hηp ↦ by
          change |F (μ.1 1) ⟨η.1, hP_sub hηp⟩ - f zeroM| ≤ ε / 2
          rw [hF_ext (μ.1 1) ⟨η.1, hηp⟩]
          have hcone_mem : (coneSmul (μ.1 1) (⟨η.1, hηp⟩ : measureSpace .P p X)).1 ∈ V := by
            change (max 0 (μ.1 1)) • η.1 ∈ V; rw [max_eq_right hμ_pos.le]
            exact hδ_unif (μ.1 1) hμ_pos.le hμδ η.1 (mem_measureSpace_P_iff.mp hηp).2
          exact (hU_p_sub (by rw [← hVU_p]; exact hcone_mem)).le
        have hbound := (isClosed_le ((F (μ.1 1)).continuous.sub continuous_const).abs
          continuous_const).closure_subset_iff.mpr h_dense_bound
          (hP_dense.closure_eq ▸ mem_univ (normProb μ hμ_pos))
        rw [Real.dist_eq, show Gfun μ = F (μ.1 1) (normProb μ hμ_pos) from dite_eq_left hμ_pos,
          hGμ₀]; exact lt_of_le_of_lt hbound (half_lt_self hε)
      · rw [Real.dist_eq, show Gfun μ = f zeroM from dite_eq_right hμ_pos, hGμ₀, sub_self,
          abs_zero]; exact hε
  refine ⟨⟨Gfun, hG_cont⟩, hG_ext, fun hub μ ↦ ?_⟩
  change |Gfun μ| ≤ B; by_cases hμ : 0 < μ.1 1
  · rw [show Gfun μ = F (μ.1 1) (normProb μ hμ) from dite_eq_left hμ]; exact hF_B _ hub _
  · rw [show Gfun μ = f zeroM from dite_eq_right hμ]; exact hfB hub zeroM

private lemma isEmpty_P_MPlus_universal {p q : MeasureClass} {X : Type*} [TopologicalSpace X]
    [IsEmpty X] :
    IsUniversallyQPQMeasurable .P p q X ∧ IsUniversallyQPQMeasurable .MPlus p q X ∧
    IsUniversallyQPQStarMeasurable .P p q X ∧ IsUniversallyQPQStarMeasurable .MPlus p q X := by
  have hemp : ∀ k, measureSpace .P k X = ∅ := fun k ↦ Set.eq_empty_of_forall_notMem fun μ hμ ↦ by
    have h1 := ((mem_probMeasures_iff _).mp (mem_measureSpace_P_iff.mp hμ).2).2
    rw [measureDual_eq_zero_of_isEmpty μ, zero_measureDual_apply] at h1; exact zero_ne_one h1
  have hsing : ∀ k, measureSpace .MPlus k X = {0} := fun k ↦ by
    ext μ; simp only [mem_measureSpace_MPlus_iff, mem_singleton_iff]
    exact ⟨fun _ ↦ measureDual_eq_zero_of_isEmpty μ, fun h0 ↦ h0 ▸ ⟨zero_mem_measureClass k X,
      (mem_nonnegMeasures_iff _).mpr fun f _ ↦ by rw [zero_measureDual_apply]⟩⟩
  have hP_sub : measureSpace .P p X ⊆ measureSpace .P q X := by rw [hemp p, hemp q]
  have hM_sub : measureSpace .MPlus p X ⊆ measureSpace .MPlus q X := by rw [hsing p, hsing q]
  have hP_c : IsUniversallyQPQMeasurable .P p q X := (isUniversallyQPQMeasurable_iff .P p q X).mpr
    (isCEmbeddedIn_iff.mpr ⟨hP_sub, isCEmbedded_of_ext hP_sub fun _ ↦ ⟨ContinuousMap.const _ 0,
      fun ν ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp (hemp p) ν.1 ν.2)⟩⟩)
  have hM_c : IsUniversallyQPQMeasurable .MPlus p q X :=
    (isUniversallyQPQMeasurable_iff .MPlus p q X).mpr (isCEmbeddedIn_iff.mpr ⟨hM_sub,
      isCEmbedded_of_ext hM_sub fun f ↦ ⟨ContinuousMap.const _ (f ⟨0, by rw [hsing p]; rfl⟩),
        fun μ ↦ congrArg f (Subtype.ext (measureDual_eq_zero_of_isEmpty μ.1).symm)⟩⟩)
  exact ⟨hP_c, hM_c, universallyQPQStarMeasurable_of_universallyQPQMeasurable hP_c,
    universallyQPQStarMeasurable_of_universallyQPQMeasurable hM_c⟩

private lemma hext_cStar_bound {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (hAB : A ⊆ B)
    (hCS : TopologicalSpace.IsCStarEmbedded ((Subtype.val : B → Z) ⁻¹' A))
    {M : ℝ} (hM : 0 ≤ M) (φ : C(A, ℝ)) (hφM : True → ∀ a : A, |φ a| ≤ M) :
    ∃ Φ : C(B, ℝ), (∀ a : A, Φ ⟨a.1, hAB a.2⟩ = φ a) ∧ (True → ∀ b : B, |Φ b| ≤ M) :=
  let ⟨Φ, hΦ, hΦM⟩ := hext_of_cStarEmbedded hAB hCS hM φ (hφM trivial)
  ⟨Φ, hΦ, fun _ ↦ hΦM⟩

/-- Theorem `t:pmpu:3`(i) (`gums-en-corrected.tex:773-779, 971`): $X$ is universally
$P_{[p,q]}$-measurable if and only if $X$ is universally $M^+_{[p,q]}$-measurable. -/
theorem universallyP_iff_universallyMPlus {p q : MeasureClass} {X : Type*} [TopologicalSpace X] :
    IsUniversallyQPQMeasurable .P p q X ↔ IsUniversallyQPQMeasurable .MPlus p q X := by
  rcases isEmpty_or_nonempty X with hXe | hXne
  · exact ⟨fun _ ↦ isEmpty_P_MPlus_universal.2.1, fun _ ↦ isEmpty_P_MPlus_universal.1⟩
  · constructor
    · intro hP
      have hgd := convex_subfunctor_cStarEmbedded_implies_gDeltaDense (Or.inr (Or.inr rfl))
        (universallyQPQStarMeasurable_of_universallyQPQMeasurable hP)
      rw [isUniversallyQPQMeasurable_iff, isCEmbeddedIn_iff] at hP ⊢
      obtain ⟨hM_sub, hM_ext⟩ := extend_MPlus_of_P hgd False 0 fun φ _ ↦
        let ⟨Φ, hΦ⟩ := hext_of_cEmbedded (isGδDenseIn_iff.mp hgd).1 hP.2 φ; ⟨Φ, hΦ, fun h ↦ h.elim⟩
      exact ⟨hM_sub, isCEmbedded_of_ext hM_sub fun f ↦
        let ⟨G, hG, _⟩ := hM_ext f (fun h ↦ h.elim); ⟨G, fun μ ↦ hG μ (hM_sub μ.2)⟩⟩
    · intro hM
      rw [isUniversallyQPQMeasurable_iff, isCEmbeddedIn_iff] at hM ⊢
      obtain ⟨hP_sub, hP_ext⟩ := extend_P_of_MPlus hM.1 False 0 le_rfl fun g _ ↦
        let ⟨G, hG⟩ := hext_of_cEmbedded hM.1 hM.2 g; ⟨G, hG, fun h ↦ h.elim⟩
      exact ⟨hP_sub, isCEmbedded_of_ext hP_sub fun f ↦
        let ⟨F, hF, _⟩ := hP_ext f (fun h ↦ h.elim); ⟨F, fun ν ↦ hF ν (hP_sub ν.2)⟩⟩

/-- Theorem `t:pmpu:3`(ii) (`gums-en-corrected.tex:773-783, 971`): $X$ is universally
$P^*_{[p,q]}$-measurable if and only if $X$ is universally $M^{+*}_{[p,q]}$-measurable. -/
theorem universallyPStar_iff_universallyMPlusStar {p q : MeasureClass} {X : Type*}
    [TopologicalSpace X] :
    IsUniversallyQPQStarMeasurable .P p q X ↔ IsUniversallyQPQStarMeasurable .MPlus p q X := by
  rcases isEmpty_or_nonempty X with hXe | hXne
  · exact ⟨fun _ ↦ isEmpty_P_MPlus_universal.2.2.2, fun _ ↦ isEmpty_P_MPlus_universal.2.2.1⟩
  · constructor
    · intro hP
      have hgd := convex_subfunctor_cStarEmbedded_implies_gDeltaDense (Or.inr (Or.inr rfl)) hP
      rw [isUniversallyQPQStarMeasurable_iff, isCStarEmbeddedIn_iff] at hP ⊢
      let hext (B : ℝ) (hB : 0 ≤ B) := hext_cStar_bound (isGδDenseIn_iff.mp hgd).1 hP.2 hB
      have hM_sub := (extend_MPlus_of_P hgd True 0 (hext 0 le_rfl)).1
      refine ⟨hM_sub, isCStarEmbedded_of_ext hM_sub fun B hB f hfB ↦ ?_⟩
      obtain ⟨G, hG, hGB⟩ := (extend_MPlus_of_P hgd True B (hext B hB)).2 f fun _ ↦ hfB
      exact ⟨G, fun μ ↦ hG μ (hM_sub μ.2), hGB trivial⟩
    · intro hM
      rw [isUniversallyQPQStarMeasurable_iff, isCStarEmbeddedIn_iff] at hM ⊢
      let hext (B : ℝ) (hB : 0 ≤ B) := hext_cStar_bound hM.1 hM.2 hB
      have hP_sub := (extend_P_of_MPlus hM.1 True 0 le_rfl (hext 0 le_rfl)).1
      refine ⟨hP_sub, isCStarEmbedded_of_ext hP_sub fun B hB f hfB ↦ ?_⟩
      obtain ⟨F, hF, hFB⟩ := (extend_P_of_MPlus hM.1 True B hB (hext B hB)).2 f fun _ ↦ hfB
      exact ⟨F, fun ν ↦ hF ν (hP_sub ν.2), hFB trivial⟩

end PAndMPlusEquivalence

end Papers.arxiv_2609_14414
