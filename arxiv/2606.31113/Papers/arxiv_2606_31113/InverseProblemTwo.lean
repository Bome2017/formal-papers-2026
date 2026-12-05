module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Masahiro Yamamoto,
   "Uniqueness for an inverse problem of determining order and temporal factor of the source for
   time-fractional evolution equations", arXiv:2606.31113v1, https://arxiv.org/abs/2606.31113v1,
   DOI: https://doi.org/10.1088/1361-6420/aec043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31113.SpectralRemainder

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Inverse Problem 2: Existence, Uniqueness, and Two-Sided Lipschitz Stability

Formalizes Inverse Problem 2 (`\ref{thm3}` and `\eqref{stability}` from
`main.tex`, `arXiv:2606.31113`) for recovering $\{u, p\}$ in
$\partial_t^\alpha u = -A u + p(t) f$, $u \in H_\alpha(0, T; X)$, from the scalar-product
overdetermination $\langle \psi, u(t) \rangle_{\mathbb{k}} = \Psi(t)$ for $0 < t < T$ when
$\partial_t^\alpha \Psi \in C[0, T]$, $\psi \in \mathcal{D}(A)$, and
$\langle \psi, f \rangle_{\mathbb{k}} \neq 0$, for all $0 < \alpha < 2$.

## Main declarations

- `Papers.«arxiv-2606.31113».supNormOnIcc`, `Papers.«arxiv-2606.31113».supNormOnIcc_def`,
  `Papers.«arxiv-2606.31113».supNormOnIcc_zero`, `Papers.«arxiv-2606.31113».supNormOnIcc_neg`,
  `Papers.«arxiv-2606.31113».supNormOnIcc_nonneg`,
  `Papers.«arxiv-2606.31113».norm_le_supNormOnIcc_of_continuousOn`,
  `Papers.«arxiv-2606.31113».supNormOnIcc_le_iff_of_continuousOn`: supremum norm $\|g\|_{C[0, T]}$
  on $[0, T]$.
- `Papers.«arxiv-2606.31113».inverseProblemTwo_exists_unique_stability`: existence, uniqueness, and
  two-sided Lipschitz stability in $C[0, T]$ for Inverse Problem 2 in $H_\alpha$ form.
- `Papers.«arxiv-2606.31113».inverseProblemTwo_pointwise_exists_unique_stability`: pointwise
  overdetermination corollary when $\Psi = J^\alpha g$ with $g \in C[0, T]$.
- `Papers.«arxiv-2606.31113».inverseProblemTwo_harmonicMulOp_witness`: joint intended-domain
  non-vacuity witness on `LinearPMap.harmonicMulOp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31113`, lines 305--323,
Section `\ref{sec5}`, lines 980--1024):
- `\ref{thm3}`, `\eqref{stability}`:
  `Papers.«arxiv-2606.31113».inverseProblemTwo_exists_unique_stability`,
  `Papers.«arxiv-2606.31113».inverseProblemTwo_pointwise_exists_unique_stability`.

## Formalization notes

- Generalizes $\alpha \in (0, 1) \cup (1, 2)$ to all $0 < \alpha < 2$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace Papers.arxiv_2606_31113

/-! ### 1. $C[0, T]$ Supremum Norm (`supNormOnIcc`) -/

section SupNormOnIcc

/-- Supremum norm $\|g\|_{C[0, T]} = \sup_{t \in [0, T]} \|g(t)\|$ on $[0, T]$. -/
noncomputable def supNormOnIcc {𝕜 : Type*} [NormedAddCommGroup 𝕜] (T : ℝ) (g : ℝ → 𝕜) : ℝ :=
  sSup ((fun t ↦ ‖g t‖) '' Icc 0 T)

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».supNormOnIcc`. -/
lemma supNormOnIcc_def {𝕜 : Type*} [NormedAddCommGroup 𝕜] (T : ℝ) (g : ℝ → 𝕜) :
    supNormOnIcc T g = sSup ((fun t ↦ ‖g t‖) '' Icc 0 T) :=
  rfl

/-- The $C[0, T]$ supremum norm of the zero function vanishes. -/
@[simp, grind =] theorem supNormOnIcc_zero {𝕜 : Type*} [NormedAddCommGroup 𝕜] (T : ℝ) :
    supNormOnIcc T (0 : ℝ → 𝕜) = 0 := by
  rw [supNormOnIcc_def]
  rcases (Icc 0 T).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · simp [hne.image_const]

/-- Negating a function leaves its $C[0, T]$ supremum norm unchanged. -/
@[simp, grind =] theorem supNormOnIcc_neg {𝕜 : Type*} [NormedAddCommGroup 𝕜] (T : ℝ) (g : ℝ → 𝕜) :
    supNormOnIcc T (-g) = supNormOnIcc T g := by
  simp [supNormOnIcc_def]

private lemma bddAbove_norm_image_Icc {𝕜 : Type*} [NormedAddCommGroup 𝕜] {T : ℝ} {g : ℝ → 𝕜}
    (hg : ContinuousOn g (Icc 0 T)) :
    BddAbove ((fun t ↦ ‖g t‖) '' Icc 0 T) :=
  (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove

/-- Pointwise norm bound by `supNormOnIcc T g` for $g \in C([0, T]; \mathbb{k})$. -/
theorem norm_le_supNormOnIcc_of_continuousOn {𝕜 : Type*} [NormedAddCommGroup 𝕜] {T t : ℝ}
    {g : ℝ → 𝕜} (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ‖g t‖ ≤ supNormOnIcc T g :=
  le_csSup (bddAbove_norm_image_Icc hg) ⟨t, ht, rfl⟩

/-- For $0 \le T$ and $g$ continuous on $[0, T]$, `supNormOnIcc T g` is nonnegative. -/
theorem supNormOnIcc_nonneg {𝕜 : Type*} [NormedAddCommGroup 𝕜] {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ → 𝕜} (hg : ContinuousOn g (Icc 0 T)) :
    0 ≤ supNormOnIcc T g :=
  (norm_nonneg (g 0)).trans (norm_le_supNormOnIcc_of_continuousOn hg ⟨le_rfl, hT⟩)

/-- Upper-bound equivalence for `supNormOnIcc T g` when $0 \le T$ and $g$ is continuous on
$[0, T]$. -/
theorem supNormOnIcc_le_iff_of_continuousOn {𝕜 : Type*} [NormedAddCommGroup 𝕜] {T M : ℝ}
    (hT : 0 ≤ T) {g : ℝ → 𝕜} (hg : ContinuousOn g (Icc 0 T)) :
    supNormOnIcc T g ≤ M ↔ ∀ t ∈ Icc 0 T, ‖g t‖ ≤ M := by
  rw [supNormOnIcc_def, csSup_le_iff (bddAbove_norm_image_Icc hg) ((nonempty_Icc.mpr hT).image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end SupNormOnIcc

/-! ### 2. Bielecki-Conjugated Volterra Contraction -/

section VolterraContraction

private lemma integrableOn_rpow_neg_exp_Ioo {α γ δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-γ * u) * u ^ (α - 1)) (Ioo 0 δ) := by
  rcases hδ.eq_or_lt with rfl | hpos
  · simp
  · have hcont : Continuous fun u : ℝ ↦ Real.exp (-γ * u) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 δ) hcont.continuousOn
    have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioo 0 δ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hrpow.const_mul B).mono'
      ((hcont.measurable.mul (measurable_id.pow_const (α - 1))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1 := hB u (Ioo_subset_Icc_self hu)
    rw [Real.norm_eq_abs] at h1 ⊢
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _), mul_comm _ (u ^ _), mul_comm B]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu.1.le _)

private lemma integral_rpow_exp_neg_le {α : ℝ} (hα : 0 < α) {t δ γ : ℝ} (ht : 0 ≤ t)
    (hδ : 0 < δ) (hγ : 0 < γ) :
    ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1) ≤
      δ ^ α / α + Real.exp (-γ * δ) * (t ^ α / α) := by
  let m : ℝ := min t δ
  have hm_nn : 0 ≤ m := le_min ht hδ.le
  have hm_le_t : m ≤ t := min_le_left t δ
  have hm_le_d : m ≤ δ := min_le_right t δ
  have hint_t : IntegrableOn (fun u : ℝ ↦ Real.exp (-γ * u) * u ^ (α - 1)) (Ioo 0 t) :=
    integrableOn_rpow_neg_exp_Ioo hα ht
  have hsplit : ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1) =
      (∫ u in Ioo 0 m, Real.exp (-γ * u) * u ^ (α - 1)) +
        ∫ u in Ioo m t, Real.exp (-γ * u) * u ^ (α - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_of_le hm_nn, ← intervalIntegral.integral_of_le hm_le_t]
    have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-γ * u) * u ^ (α - 1)) volume 0 m :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hm_nn).mpr
        (hint_t.mono_set (Ioo_subset_Ioo_right hm_le_t))
    have h2 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-γ * u) * u ^ (α - 1)) volume m t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hm_le_t).mpr
        (hint_t.mono_set (Ioo_subset_Ioo_left hm_nn))
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hrpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hhead : ∫ u in Ioo 0 m, Real.exp (-γ * u) * u ^ (α - 1) ≤ δ ^ α / α := by
    have hle : ∫ u in Ioo 0 m, Real.exp (-γ * u) * u ^ (α - 1) ≤
        ∫ u in Ioo 0 m, u ^ (α - 1) := by
      refine setIntegral_mono_on (hint_t.mono_set (Ioo_subset_Ioo_right hm_le_t))
        (hrpow_int.mono_set (Ioo_subset_Ioo_right hm_le_t)) measurableSet_Ioo fun u hu ↦ ?_
      have hexp : Real.exp (-γ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1, hγ])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu.1.le _)
    have hval : ∫ u in Ioo 0 m, u ^ (α - 1) = m ^ α / α := by
      rcases hm_nn.eq_or_lt with hm_eq | _
      · rw [← hm_eq]; simp [Real.zero_rpow hα.ne']
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm_nn,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
    exact hle.trans (hval.trans_le (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hm_nn hm_le_d hα.le) hα.le))
  have htail : ∫ u in Ioo m t, Real.exp (-γ * u) * u ^ (α - 1) ≤
      Real.exp (-γ * δ) * (t ^ α / α) := by
    rcases _root_.le_or_gt t m with htm | hmt
    · have heq : m = t := le_antisymm hm_le_t htm
      rw [heq, Ioo_self, setIntegral_empty]
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.rpow_nonneg ht _) hα.le)
    · have hmt_d : m = δ := by
        rcases le_total t δ with hle | hle
        · exact absurd (min_eq_left hle) (show m ≠ t from hmt.ne)
        · exact min_eq_right hle
      have hle : ∫ u in Ioo m t, Real.exp (-γ * u) * u ^ (α - 1) ≤
          ∫ u in Ioo m t, Real.exp (-γ * δ) * u ^ (α - 1) := by
        refine setIntegral_mono_on (hint_t.mono_set (Ioo_subset_Ioo_left hm_nn))
          ((hrpow_int.mono_set (Ioo_subset_Ioo_left hm_nn)).const_mul _)
          measurableSet_Ioo fun u hu ↦ ?_
        have hexp : Real.exp (-γ * u) ≤ Real.exp (-γ * δ) := by
          apply Real.exp_le_exp.mpr
          have hdu : δ ≤ u := hmt_d ▸ hu.1.le
          nlinarith [hγ]
        exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (hm_nn.trans hu.1.le) _)
      have hval : ∫ u in Ioo m t, Real.exp (-γ * δ) * u ^ (α - 1) ≤
          Real.exp (-γ * δ) * ∫ u in Ioo 0 t, u ^ (α - 1) := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact setIntegral_mono_set hrpow_int
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              exact Real.rpow_nonneg hu.1.le _)
          (Eventually.of_forall fun u hu ↦ ⟨hm_nn.trans_lt hu.1, hu.2⟩)
      have hint_rpow : ∫ u in Ioo 0 t, u ^ (α - 1) = t ^ α / α := by
        rcases eq_or_lt_of_le ht with rfl | _
        · simp [Real.zero_rpow hα.ne']
        · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
      exact hle.trans (hval.trans_eq (by rw [hint_rpow]))
  exact hsplit.trans_le (add_le_add hhead htail)

private lemma exists_rpow_exp_neg_le {α T K : ℝ} (hα : 0 < α) (hT : 0 < T) (hK : 0 < K) :
    ∃ γ > 0, ∀ t ∈ Icc 0 T,
      K * ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1) ≤ 1 / 2 := by
  let δ : ℝ := (α / (4 * K)) ^ (1 / α)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδ_pow : δ ^ α = α / (4 * K) := by
    dsimp only [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  let ε : ℝ := α / (4 * K * (T ^ α + 1))
  have hε : 0 < ε := by positivity
  let γ : ℝ := max 1 (-Real.log ε / δ)
  have hγ : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_le : Real.exp (-γ * δ) ≤ ε := by
    have hlog : -γ * δ ≤ Real.log ε := by
      have h1 : -Real.log ε / δ ≤ γ := le_max_right _ _
      have h2 : -Real.log ε ≤ γ * δ := (div_le_iff₀ hδ).mp h1
      linarith
    calc Real.exp (-γ * δ) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hlog
      _ = ε := Real.exp_log hε
  refine ⟨γ, hγ, fun t ht ↦ ?_⟩
  have hint := integral_rpow_exp_neg_le hα ht.1 hδ hγ
  have h1 : K * (δ ^ α / α) ≤ 1 / 4 := by
    rw [hδ_pow]; field_simp [hK.ne', hα.ne']; rfl
  have h2 : K * (Real.exp (-γ * δ) * (t ^ α / α)) ≤ 1 / 4 := by
    have ht_pow : t ^ α ≤ T ^ α + 1 :=
      (Real.rpow_le_rpow ht.1 ht.2 hα.le).trans (by linarith)
    have hta_nn : 0 ≤ t ^ α / α := div_nonneg (Real.rpow_nonneg ht.1 _) hα.le
    calc K * (Real.exp (-γ * δ) * (t ^ α / α))
        ≤ K * (ε * ((T ^ α + 1) / α)) := by gcongr
      _ = 1 / 4 := by
          dsimp only [ε]
          field_simp [hK.ne', hα.ne', show T ^ α + 1 ≠ 0 by positivity]
  calc K * ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1)
      ≤ K * (δ ^ α / α + Real.exp (-γ * δ) * (t ^ α / α)) :=
        mul_le_mul_of_nonneg_left hint hK.le
    _ = K * (δ ^ α / α) + K * (Real.exp (-γ * δ) * (t ^ α / α)) := by ring
    _ ≤ 1 / 4 + 1 / 4 := add_le_add h1 h2
    _ = 1 / 2 := by norm_num

private lemma exists_volterra_continuous_sol {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α)
    (hα2 : α < 2) (hT : 0 < T) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    {g : ℝ → 𝕜} (hg : ContinuousOn g (Icc 0 T)) :
    ∃ p : ℝ → 𝕜, ContinuousOn p (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      ⟪(ψ : X), f⟫_𝕜 * p t = g t + ∑' n : ℕ,
        causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let a : ℕ → 𝕜 := fun n ↦ ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜
  let c₀ : 𝕜 := ⟪(ψ : X), f⟫_𝕜
  have ha_sum := LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f
  have ha_le := LinearPMap.tsum_norm_inner_smul_compactInverseEigProj_le A hA hpos hinv ψ f
  obtain ⟨C₀, hC₀, hml_bd, _⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
  let K : ℝ := ‖c₀‖⁻¹ * C₀ * (‖f‖ * ‖A ψ‖ + 1)
  have hK : 0 < K := by
    have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hfψ
    positivity
  obtain ⟨γ, hγ, hγ_bd⟩ := exists_rpow_exp_neg_le hα hT hK
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min T t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc 0 T := fun t ↦
    ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → clamp t = t := fun ht ↦ by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  let ext : C(Icc 0 T, 𝕜) → ℝ → 𝕜 := fun q t ↦ q ⟨clamp t, hclamp_mem t⟩
  have hext_cont : ∀ q : C(Icc 0 T, 𝕜), Continuous (ext q) := fun q ↦
    q.continuous.comp (hclamp_cont.subtype_mk hclamp_mem)
  let unwt : C(Icc 0 T, 𝕜) → ℝ → 𝕜 := fun q t ↦ Real.exp (γ * t) • ext q t
  have hunwt_cont : ∀ q : C(Icc 0 T, 𝕜), Continuous (unwt q) := fun q ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (hext_cont q)
  let term : ℕ → (ℝ → 𝕜) → ℝ → 𝕜 := fun n p t ↦
    causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * a n
  have hterm_cont : ∀ (n : ℕ) {p : ℝ → 𝕜}, ContinuousOn p (Icc 0 T) →
      ContinuousOn (term n p) (Icc 0 T) := fun n p hp ↦
    (continuousOn_causalConv_of_continuousOn hT.le
      (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) T) hp).mul continuousOn_const
  have hterm_bd : ∀ (n : ℕ) {p : ℝ → 𝕜} {M : ℝ}, 0 ≤ M →
      (∀ s ∈ Ioo 0 T, ‖p s‖ ≤ M) → ∀ t ∈ Icc 0 T,
      ‖term n p t‖ ≤ (C₀ / α * T ^ α * M) * ‖a n‖ := fun n p M hM hp t ht ↦ by
    have hbd_t := norm_causalConv_le_integral_abs_mul ht.1
      (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) t)
      (fun s hs ↦ hp s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hker_le : ∫ s in Ioo 0 t, |fractionalEvolutionKernel A hA hpos hinv α n s| ≤
        C₀ / α * T ^ α := by
      have hint_t : ∫ s in Ioo 0 t, |fractionalEvolutionKernel A hA hpos hinv α n s| ≤
          C₀ / α * t ^ α := by
        have hpos_lam := (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le
        calc ∫ s in Ioo 0 t, |fractionalEvolutionKernel A hA hpos hinv α n s|
            ≤ ∫ s in Ioo 0 t, C₀ * s ^ (α - 1) := by
              refine setIntegral_mono_on
                (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) t).abs
                (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp
                  (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C₀)
                measurableSet_Ioo fun s hs ↦ ?_
              rw [fractionalEvolutionKernel_def, abs_mul,
                abs_of_nonneg (Real.rpow_nonneg hs.1.le _), mul_comm C₀]
              have hξ : 0 ≤ lam n * s ^ α := mul_nonneg hpos_lam (Real.rpow_nonneg hs.1.le _)
              have hml := hml_bd (lam n * s ^ α) hξ
              rw [show -(lam n * s ^ α) = -lam n * s ^ α by ring] at hml
              exact mul_le_mul_of_nonneg_left hml (Real.rpow_nonneg hs.1.le _)
          _ = C₀ / α * t ^ α := by
              rcases eq_or_lt_of_le ht.1 with rfl | _
              · simp [Real.zero_rpow hα.ne']
              · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
                  ← intervalIntegral.integral_of_le ht.1,
                  integral_rpow (Or.inl (by linarith)), sub_add_cancel,
                  Real.zero_rpow hα.ne', sub_zero]
                ring
      calc ∫ s in Ioo 0 t, |fractionalEvolutionKernel A hA hpos hinv α n s|
          ≤ C₀ / α * t ^ α := hint_t
        _ ≤ C₀ / α * T ^ α :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hα.le) (by positivity)
    rw [norm_mul]
    calc ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t‖ * ‖a n‖
        ≤ ((∫ s in Ioo 0 t, |fractionalEvolutionKernel A hA hpos hinv α n s|) * M) * ‖a n‖ :=
          mul_le_mul_of_nonneg_right hbd_t (norm_nonneg _)
      _ ≤ ((C₀ / α * T ^ α) * M) * ‖a n‖ := by gcongr
  have hseries_cont : ∀ {p : ℝ → 𝕜}, ContinuousOn p (Icc 0 T) →
      ContinuousOn (fun t ↦ ∑' n : ℕ, term n p t) (Icc 0 T) := fun {p} hp ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
    have hM_nn : 0 ≤ M := (norm_nonneg (p 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
    refine continuousOn_tsum (fun n ↦ hterm_cont n hp)
      (ha_sum.mul_left (C₀ / α * T ^ α * M)) fun n t ht ↦ ?_
    exact (hterm_bd n hM_nn (fun s hs ↦ hM s (Ioo_subset_Icc_self hs)) t ht).trans
      (by dsimp only [a]; rw [mul_comm])
  let S_fun : C(Icc 0 T, 𝕜) → ℝ → 𝕜 := fun q t ↦
    Real.exp (-γ * t) • (c₀⁻¹ * (g t + ∑' n : ℕ, term n (unwt q) t))
  have hS_cont : ∀ q : C(Icc 0 T, 𝕜), ContinuousOn (S_fun q) (Icc 0 T) := fun q ↦ by
    have h1 : ContinuousOn (fun t ↦ g t + ∑' n : ℕ, term n (unwt q) t) (Icc 0 T) :=
      hg.add (hseries_cont (hunwt_cont q).continuousOn)
    have h2 : ContinuousOn (fun t ↦ c₀⁻¹ * (g t + ∑' n : ℕ, term n (unwt q) t)) (Icc 0 T) :=
      continuousOn_const.mul h1
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul h2
  let S : C(Icc 0 T, 𝕜) → C(Icc 0 T, 𝕜) := fun q ↦
    ⟨fun t : Icc 0 T ↦ S_fun q t, (hS_cont q).domRestrict⟩
  have hS_lip : ContractingWith (1 / 2 : ℝ≥0) S := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_⟩
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    rw [← BoundedContinuousFunction.dist_mkOfCompact]
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro ⟨t, ht⟩
    change dist (S_fun q₁ t) (S_fun q₂ t) ≤ (1 / 2 : ℝ) * dist q₁ q₂
    rw [dist_eq_norm]
    let p₁ : ℝ → 𝕜 := unwt q₁
    let p₂ : ℝ → 𝕜 := unwt q₂
    have hp_diff : ∀ s ∈ Ioo 0 t,
        ‖p₁ s - p₂ s‖ ≤ Real.exp (γ * s) * dist q₁ q₂ := fun s hs ↦ by
      dsimp only [p₁, p₂, unwt, ext]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      simpa only [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := q₁) (g := q₂)
        ⟨clamp s, hclamp_mem s⟩
    have hconv_int : ∀ (n : ℕ) {p : ℝ → 𝕜}, ContinuousOn p (Icc 0 T) →
        IntegrableOn (fun s ↦
          fractionalEvolutionKernel A hA hpos hinv α n (t - s) • p s) (Ioo 0 t) := by
      intro n p hp
      obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
      have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
        ext s; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hmp : MeasurePreserving (fun s ↦ t - s)
          (volume.restrict (Ioo 0 t)) (volume.restrict (Ioo 0 t)) := by
        simpa only [hpre] using
          (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
            (s := Ioo 0 t) measurableSet_Ioo
      have hker_rev : IntegrableOn
          (fun s ↦ fractionalEvolutionKernel A hA hpos hinv α n (t - s)) (Ioo 0 t) :=
        hmp.integrable_comp_of_integrable (integrableOn_rpow_mul_mittagLeffler hα hα _ t)
      have hp_meas : AEStronglyMeasurable p (volume.restrict (Ioo 0 t)) :=
        ((hp.mono (Icc_subset_Icc_right ht.2)).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      refine (hker_rev.abs.mul_const Mp).mono' (hker_rev.aestronglyMeasurable.smul hp_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMp s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩) (abs_nonneg _)
    have hS_diff : S_fun q₁ t - S_fun q₂ t =
        Real.exp (-γ * t) • (c₀⁻¹ * ∑' n : ℕ,
          causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t * a n) := by
      have hint_term : ∀ (p : ℝ → 𝕜), ContinuousOn p (Icc 0 T) →
          Summable (fun n ↦ term n p t) := fun p hp ↦ by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
        have hM_nn : 0 ≤ M := (norm_nonneg (p 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
        exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ hterm_bd n hM_nn (fun s hs ↦ hM s (Ioo_subset_Icc_self hs)) t ht)
          (ha_sum.mul_left _)).of_norm
      have hsum1 := hint_term p₁ (hunwt_cont q₁).continuousOn
      have hsum2 := hint_term p₂ (hunwt_cont q₂).continuousOn
      dsimp only [S_fun]
      rw [← smul_sub, ← mul_sub, add_sub_add_left_eq_sub, ← hsum1.tsum_sub hsum2]
      congr 2
      refine tsum_congr fun n ↦ ?_
      dsimp only [term]
      rw [← sub_mul]
      congr 1
      exact (causalConv_sub_right (hconv_int n (hunwt_cont q₁).continuousOn)
        (hconv_int n (hunwt_cont q₂).continuousOn)).symm
    have hterm_diff_le : ∀ n : ℕ,
        ‖Real.exp (-γ * t) • (c₀⁻¹ * (causalConv (fractionalEvolutionKernel A hA hpos hinv α n)
          (p₁ - p₂) t * a n))‖ ≤
        (‖c₀‖⁻¹ * C₀ * ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1)) *
          dist q₁ q₂ * ‖a n‖ := fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_inv, norm_mul]
      have hdom : IntegrableOn (fun s ↦
          (C₀ * (t - s) ^ (α - 1)) * (Real.exp (γ * s) * dist q₁ q₂)) (Ioo 0 t) := by
        have hcont_exp : ContinuousOn (fun s : ℝ ↦ Real.exp (γ * s) * dist q₁ q₂) (Icc 0 t) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            continuous_const).continuousOn
        obtain ⟨Be, hBe⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_exp
        have hpow : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Ioo 0 t) :=
          Real.integrableOn_sub_rpow_Ioo hα t
        refine (hpow.const_mul (C₀ * Be)).mono'
          ((((measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)).mul
            (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
              measurable_const)))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have h1 := hBe s (Ioo_subset_Icc_self hs)
        rw [Real.norm_eq_abs] at h1 ⊢
        rw [abs_mul, abs_mul, abs_of_nonneg hC₀.le,
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)]
        calc C₀ * (t - s) ^ (α - 1) * |Real.exp (γ * s) * dist q₁ q₂|
            ≤ C₀ * (t - s) ^ (α - 1) * Be :=
              mul_le_mul_of_nonneg_left h1
                (mul_nonneg hC₀.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
          _ = C₀ * Be * (t - s) ^ (α - 1) := by ring
      have hconv_le : ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t‖ ≤
          C₀ * dist q₁ q₂ * ∫ s in Ioo 0 t, Real.exp (γ * s) * (t - s) ^ (α - 1) := by
        rw [causalConv_def]
        have hnorm_le : ‖∫ s in Ioo 0 t,
            fractionalEvolutionKernel A hA hpos hinv α n (t - s) • (p₁ - p₂) s‖ ≤
            ∫ s in Ioo 0 t, (C₀ * (t - s) ^ (α - 1)) * (Real.exp (γ * s) * dist q₁ q₂) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [norm_smul, Real.norm_eq_abs]
          have hker_abs : |fractionalEvolutionKernel A hA hpos hinv α n (t - s)| ≤
              C₀ * (t - s) ^ (α - 1) := by
            rw [fractionalEvolutionKernel_def, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _), mul_comm C₀]
            have hξ : 0 ≤ lam n * (t - s) ^ α :=
              mul_nonneg (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le
                (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            have hml := hml_bd (lam n * (t - s) ^ α) hξ
            rw [show -(lam n * (t - s) ^ α) = -lam n * (t - s) ^ α by ring] at hml
            exact mul_le_mul_of_nonneg_left hml (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          have hp_s : ‖(p₁ - p₂) s‖ ≤ Real.exp (γ * s) * dist q₁ q₂ := hp_diff s hs
          exact mul_le_mul hker_abs hp_s (norm_nonneg _)
            (mul_nonneg hC₀.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
        have hrhs_eq : ∫ s in Ioo 0 t,
            (C₀ * (t - s) ^ (α - 1)) * (Real.exp (γ * s) * dist q₁ q₂) =
            C₀ * dist q₁ q₂ * ∫ s in Ioo 0 t, Real.exp (γ * s) * (t - s) ^ (α - 1) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          ring
        exact hnorm_le.trans_eq hrhs_eq
      have hexp_conv : Real.exp (-γ * t) *
          ∫ s in Ioo 0 t, Real.exp (γ * s) * (t - s) ^ (α - 1) =
          ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1) := by
        rw [← integral_const_mul]
        have hcomp : ∫ s in Ioo 0 t, Real.exp (-γ * t) * (Real.exp (γ * s) * (t - s) ^ (α - 1)) =
            ∫ s in Ioo 0 t, Real.exp (-γ * (t - s)) * (t - s) ^ (α - 1) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [hcomp, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le ht.1]
        simpa only [sub_zero, sub_self] using
          intervalIntegral.integral_comp_sub_left
            (fun u ↦ Real.exp (-γ * u) * u ^ (α - 1)) t (a := 0) (b := t)
      calc Real.exp (-γ * t) * (‖c₀‖⁻¹ *
            (‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t‖ * ‖a n‖))
          ≤ Real.exp (-γ * t) * (‖c₀‖⁻¹ *
              ((C₀ * dist q₁ q₂ * ∫ s in Ioo 0 t, Real.exp (γ * s) * (t - s) ^ (α - 1)) *
                ‖a n‖)) := by gcongr
        _ = ‖c₀‖⁻¹ * C₀ * (Real.exp (-γ * t) *
              ∫ s in Ioo 0 t, Real.exp (γ * s) * (t - s) ^ (α - 1)) * dist q₁ q₂ * ‖a n‖ := by
            ring
        _ = (‖c₀‖⁻¹ * C₀ * ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1)) *
              dist q₁ q₂ * ‖a n‖ := by rw [hexp_conv]
    have hsum_norm : Summable (fun n ↦ ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n)
        (p₁ - p₂) t * a n‖) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hunwt_cont q₁).sub (hunwt_cont q₂)).continuousOn
      have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩)
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ hterm_bd n hM_nn (fun s hs ↦ hM s (Ioo_subset_Icc_self hs)) t ht)
        (ha_sum.mul_left _)
    have hsum_scaled : Summable (fun n ↦ ‖Real.exp (-γ * t) • (c₀⁻¹ *
        (causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t * a n))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_diff_le (ha_sum.mul_left _)
    rw [hS_diff]
    have hnorm_pull : ‖Real.exp (-γ * t) • (c₀⁻¹ * ∑' n : ℕ,
          causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t * a n)‖ =
        Real.exp (-γ * t) * (‖c₀‖⁻¹ * ‖∑' n : ℕ,
          causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t * a n‖) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_inv]
    rw [hnorm_pull]
    calc Real.exp (-γ * t) * (‖c₀‖⁻¹ * ‖∑' n : ℕ,
            causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t * a n‖)
        ≤ Real.exp (-γ * t) * (‖c₀‖⁻¹ * ∑' n : ℕ,
            ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t * a n‖) := by
          gcongr
          exact norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' n : ℕ, Real.exp (-γ * t) * (‖c₀‖⁻¹ *
            (‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t‖ * ‖a n‖)) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          rw [norm_mul]
      _ = ∑' n : ℕ, ‖Real.exp (-γ * t) • (c₀⁻¹ *
            (causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p₁ - p₂) t * a n))‖ := by
          refine tsum_congr fun n ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_inv, norm_mul]
      _ ≤ ∑' n : ℕ, (‖c₀‖⁻¹ * C₀ * ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1)) *
            dist q₁ q₂ * ‖a n‖ :=
          hsum_scaled.tsum_le_tsum hterm_diff_le (ha_sum.mul_left _)
      _ = (‖c₀‖⁻¹ * C₀ * ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1)) *
            dist q₁ q₂ * ∑' n : ℕ, ‖a n‖ := by
          rw [tsum_mul_left]
      _ ≤ (‖c₀‖⁻¹ * C₀ * ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1)) *
            dist q₁ q₂ * (‖f‖ * ‖A ψ‖ + 1) := by
          have h_int_nn : 0 ≤ ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1) :=
            setIntegral_nonneg measurableSet_Ioo fun u hu ↦
              mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _)
          gcongr
          exact ha_le.trans (by linarith)
      _ = (K * ∫ u in Ioo 0 t, Real.exp (-γ * u) * u ^ (α - 1)) * dist q₁ q₂ := by
          dsimp only [K]; ring
      _ ≤ (1 / 2) * dist q₁ q₂ := by
          gcongr
          exact hγ_bd t ht
  have : Nonempty (Icc 0 T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  have : CompleteSpace C(Icc 0 T, 𝕜) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Icc 0 T) 𝕜).completeSpace
  obtain ⟨q, hq_fix, _⟩ := hS_lip.exists_fixedPoint 0 (edist_ne_top _ _)
  let p : ℝ → 𝕜 := unwt q
  refine ⟨p, (hunwt_cont q).continuousOn, fun t ht ↦ ?_⟩
  have hqt : S q ⟨t, ht⟩ = q ⟨t, ht⟩ := congrFun (congrArg DFunLike.coe hq_fix) ⟨t, ht⟩
  change S_fun q t = q ⟨t, ht⟩ at hqt
  have hsub_eq : (⟨clamp t, hclamp_mem t⟩ : Icc 0 T) = ⟨t, ht⟩ := Subtype.ext (hclamp_eq ht)
  have hp_eq : p t = Real.exp (γ * t) • q ⟨t, ht⟩ := by
    dsimp only [p, unwt, ext]
    rw [hsub_eq]
  have hmul_exp : Real.exp (γ * t) • S_fun q t =
      c₀⁻¹ * (g t + ∑' n : ℕ, term n p t) := by
    dsimp only [S_fun, p]
    rw [smul_smul, ← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero, one_smul]
  have hp_eq' : p t = c₀⁻¹ * (g t + ∑' n : ℕ, term n p t) := by
    rw [hp_eq, ← hqt, hmul_exp]
  calc c₀ * p t = c₀ * (c₀⁻¹ * (g t + ∑' n : ℕ, term n p t)) := by rw [hp_eq']
    _ = g t + ∑' n : ℕ, term n p t := by rw [← mul_assoc, mul_inv_cancel₀ hfψ, one_mul]

end VolterraContraction

/-! ### 3. Volterra Characterization and Gronwall Stability (`\eqref{stability}`) -/

section VolterraCharacterizationAndStability

private lemma continuousOn_memLp_two_Ioo {𝕜 : Type*} [NormedAddCommGroup 𝕜] {T : ℝ}
    {p : ℝ → 𝕜} (hp : ContinuousOn p (Icc 0 T)) :
    MemLp p 2 (volume.restrict (Ioo 0 T)) := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  exact MemLp.of_bound ((hp.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hM t (Ioo_subset_Icc_self ht))

private lemma continuousOn_volterra_tsum {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α)
    (hα2 : α < 2) (hT : 0 ≤ T) (f : X) (ψ : A.domain) {p : ℝ → 𝕜}
    (hp : ContinuousOn p (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∑' n : ℕ,
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
        ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hM_nn : 0 ≤ M := (norm_nonneg (p 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  obtain ⟨C₀, _, _, hint_bd⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let a : ℕ → 𝕜 := fun n ↦ ⟪(ψ : X), (lam n : 𝕜) •
    LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜
  have ha_sum := LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f
  refine continuousOn_tsum (fun n ↦ (continuousOn_causalConv_of_continuousOn hT
      (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) T) hp).mul continuousOn_const)
    (ha_sum.mul_left (C₀ / α * T ^ α * M)) fun n t ht ↦ ?_
  have hbd_t := norm_causalConv_le_integral_abs_mul
    (g := fractionalEvolutionKernel A hA hpos hinv α n) ht.1
    (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) t)
    (fun s hs ↦ hM s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩)
  have hint_n := hint_bd (lam n) t (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le ht.1
  have ht_pow : C₀ / α * t ^ α ≤ C₀ / α * T ^ α :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hα.le) (by positivity)
  rw [norm_mul]
  calc ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t‖ * ‖a n‖
      ≤ ((C₀ / α * t ^ α) * M) * ‖a n‖ :=
        mul_le_mul_of_nonneg_right (hbd_t.trans (mul_le_mul_of_nonneg_right hint_n hM_nn))
          (norm_nonneg _)
    _ ≤ (C₀ / α * T ^ α * M) * ‖a n‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_pow hM_nn) (norm_nonneg _)

private lemma norm_volterra_tsum_le_integral {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C₀ > 0, ∀ (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
      (hinv : A.HasCompactInverse) {T : ℝ} (f : X) (ψ : A.domain) {p : ℝ → 𝕜},
      ContinuousOn p (Icc 0 T) → ∀ t ∈ Icc 0 T,
      ‖∑' n : ℕ, causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
        ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ ≤
        (C₀ * ‖f‖ * ‖A ψ‖) * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * ‖p s‖ := by
  obtain ⟨C₀, hC₀, hml_bd, _⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
  refine ⟨C₀, hC₀, fun A hA hpos hinv {T} f ψ {p} hp t ht ↦ ?_⟩
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let a : ℕ → 𝕜 := fun n ↦ ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜
  have ha_sum := LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f
  have ha_le := LinearPMap.tsum_norm_inner_smul_compactInverseEigProj_le A hA hpos hinv ψ f
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hdom : IntegrableOn (fun s ↦ (C₀ * (t - s) ^ (α - 1)) * ‖p s‖) (Ioo 0 t) := by
    have hpow : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Ioo 0 t) :=
      Real.integrableOn_sub_rpow_Ioo hα t
    have hp_meas : AEStronglyMeasurable (fun s ↦ ‖p s‖) (volume.restrict (Ioo 0 t)) :=
      (((hp.mono (Icc_subset_Icc_right ht.2)).norm).aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    have hker_meas : Measurable (fun s : ℝ ↦ C₀ * (t - s) ^ (α - 1)) :=
      measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)
    refine (hpow.const_mul (C₀ * Mp)).mono' (hker_meas.aestronglyMeasurable.mul hp_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hps : ‖p s‖ ≤ Mp := hMp s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC₀.le
      (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)) (norm_nonneg _))]
    calc (C₀ * (t - s) ^ (α - 1)) * ‖p s‖
        ≤ (C₀ * (t - s) ^ (α - 1)) * Mp :=
          mul_le_mul_of_nonneg_left hps
            (mul_nonneg hC₀.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
      _ = C₀ * Mp * (t - s) ^ (α - 1) := by ring
  let I_t : ℝ := ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * ‖p s‖
  have hI_nn : 0 ≤ I_t := by
    dsimp only [I_t]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (norm_nonneg _)
  have hterm_le : ∀ n : ℕ,
      ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * a n‖ ≤
        (C₀ * I_t) * ‖a n‖ := fun n ↦ by
    have hc_le : ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t‖ ≤ C₀ * I_t := by
      rw [causalConv_def]
      have h1 : ‖∫ s in Ioo 0 t,
          fractionalEvolutionKernel A hA hpos hinv α n (t - s) • p s‖ ≤
          ∫ s in Ioo 0 t, (C₀ * (t - s) ^ (α - 1)) * ‖p s‖ := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_smul, Real.norm_eq_abs]
        have hts : 0 ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
        have hξ : 0 ≤ lam n * (t - s) ^ α :=
          mul_nonneg (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        have hml := hml_bd (lam n * (t - s) ^ α) hξ
        rw [show -(lam n * (t - s) ^ α) = -lam n * (t - s) ^ α by ring] at hml
        have hk_le : |fractionalEvolutionKernel A hA hpos hinv α n (t - s)| ≤
            C₀ * (t - s) ^ (α - 1) := by
          rw [fractionalEvolutionKernel_def, abs_mul, abs_of_nonneg hts, mul_comm C₀]
          exact mul_le_mul_of_nonneg_left hml hts
        exact mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
      have h2 : ∫ s in Ioo 0 t, (C₀ * (t - s) ^ (α - 1)) * ‖p s‖ = C₀ * I_t := by
        have hcongr : ∫ s in Ioo 0 t, (C₀ * (t - s) ^ (α - 1)) * ‖p s‖ =
            ∫ s in Ioo 0 t, C₀ * ((t - s) ^ (α - 1) * ‖p s‖) :=
          setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ mul_assoc _ _ _
        rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht.1]
      exact h1.trans_eq h2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
  have hsum_norm : Summable (fun n ↦
      ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * a n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (ha_sum.mul_left _)
  calc ‖∑' n : ℕ, causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * a n‖
      ≤ ∑' n : ℕ, ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * a n‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (C₀ * I_t) * ‖a n‖ :=
        hsum_norm.tsum_le_tsum hterm_le (ha_sum.mul_left _)
    _ = (C₀ * I_t) * ∑' n : ℕ, ‖a n‖ := tsum_mul_left
    _ ≤ (C₀ * I_t) * (‖f‖ * ‖A ψ‖) :=
        mul_le_mul_of_nonneg_left ha_le (mul_nonneg hC₀.le hI_nn)
    _ = (C₀ * ‖f‖ * ‖A ψ‖) * I_t := by ring

private lemma volterra_eq_on_Icc_of_isFractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    {f : X} {ψ : A.domain} {p Ψ g : ℝ → 𝕜} {u : ℝ → X}
    (hp : ContinuousOn p (Icc 0 T))
    (hu : IsFractionalEvolutionSol A α T f p u)
    (hobs : (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)] Ψ)
    (hg_eq : rlDeriv α T Ψ =ᵐ[volume.restrict (Ioo 0 T)] g)
    (hg : ContinuousOn g (Icc 0 T)) :
    u =ᵐ[volume.restrict (Ioo 0 T)] fractionalEvolutionSol A hA hpos hinv α f p ∧
      ∀ t ∈ Icc 0 T,
        ⟪(ψ : X), f⟫_𝕜 * p t = g t + ∑' n : ℕ,
          causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
            ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
              LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := by
  have hp2 : MemLp p 2 (volume.restrict (Ioo 0 T)) := continuousOn_memLp_two_Ioo hp
  have hu_sol := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f hp2
  have hu_ae : u =ᵐ[volume.restrict (Ioo 0 T)] fractionalEvolutionSol A hA hpos hinv α f p :=
    eq_ae_of_isFractionalEvolutionSol hA hpos hinv hα hu hu_sol
  refine ⟨hu_ae, ?_⟩
  have hinner_ae : (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)] Ψ :=
    (hu_ae.symm.fun_comp (fun x ↦ ⟪(ψ : X), x⟫_𝕜)).trans hobs
  have hrl_congr := rlDeriv_congr_ae hα hinner_ae
  have hrl_self := rlDeriv_self_inner_fractionalEvolutionSol_ae A hA hpos hinv hα hα2 hT.le
    f ψ hp2
  let lhs : ℝ → 𝕜 := fun t ↦ ⟪(ψ : X), f⟫_𝕜 * p t
  let rhs : ℝ → 𝕜 := fun t ↦ g t + ∑' n : ℕ,
    causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
      ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜
  have hae_Ioo : lhs =ᵐ[volume.restrict (Ioo 0 T)] rhs := by
    filter_upwards [hrl_self, hrl_congr, hg_eq] with t ht1 ht2 ht3
    have heq : ⟪(ψ : X), f⟫_𝕜 * p t - ∑' n : ℕ,
        causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 = g t := by
      have hker_eq : (∑' n : ℕ, causalConv (fun u : ℝ ↦ u ^ (α - 1) *
          Real.mittagLeffler α α
            (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * u ^ α)) p t *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜) =
        ∑' n : ℕ, causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := rfl
      rw [← hker_eq, ← ht1, ht2, ht3]
    dsimp only [lhs, rhs]
    linear_combination heq
  have hae_Icc : lhs =ᵐ[volume.restrict (Icc 0 T)] rhs := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_Ioo
  have hlhs_cont : ContinuousOn lhs (Icc 0 T) := continuousOn_const.mul hp
  have hrhs_cont : ContinuousOn rhs (Icc 0 T) :=
    hg.add (continuousOn_volterra_tsum A hA hpos hinv hα hα2 hT.le f ψ hp)
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hae_Icc hlhs_cont hrhs_cont

private lemma exists_volterra_stability_const {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α)
    (hα2 : α < 2) (hT : 0 < T) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) :
    ∃ C > 0, ∀ {p g : ℝ → 𝕜}, ContinuousOn p (Icc 0 T) → ContinuousOn g (Icc 0 T) →
      (∀ t ∈ Icc 0 T,
        ⟪(ψ : X), f⟫_𝕜 * p t = g t + ∑' n : ℕ,
          causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
            ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
              LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜) →
      C⁻¹ * supNormOnIcc T g ≤ supNormOnIcc T p ∧
        supNormOnIcc T p ≤ C * supNormOnIcc T g := by
  obtain ⟨C₀, hC₀, htsum_bd⟩ := norm_volterra_tsum_le_integral (𝕜 := 𝕜) (X := X) hα hα2
  let c₀ : ℝ := ‖⟪(ψ : X), f⟫_𝕜‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr hfψ
  let w : ℝ := c₀⁻¹ * (C₀ * ‖f‖ * ‖A ψ‖)
  have hw_nn : 0 ≤ w := by positivity
  let C_up : ℝ := c₀⁻¹ * Real.mittagLeffler α 1 (w * Real.Gamma α * T ^ α)
  let C_lo : ℝ := c₀ + C₀ * ‖f‖ * ‖A ψ‖ * (T ^ α / α)
  let C : ℝ := max 1 (max C_up C_lo)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCup_le : C_up ≤ C := (le_max_left C_up C_lo).trans (le_max_right 1 _)
  have hClo_le : C_lo ≤ C := (le_max_right C_up C_lo).trans (le_max_right 1 _)
  refine ⟨C, hC_pos, fun {p g} hp hg hvolt ↦ ?_⟩
  have hg_nn : 0 ≤ supNormOnIcc T g := supNormOnIcc_nonneg hT.le hg
  have hp_nn : 0 ≤ supNormOnIcc T p := supNormOnIcc_nonneg hT.le hp
  have hml1 : 1 ≤ Real.mittagLeffler α 1 (w * Real.Gamma α * T ^ α) := by
    have h0 := mittagLeffler_mono_of_nonneg hα zero_lt_one le_rfl
      (show 0 ≤ w * Real.Gamma α * T ^ α by positivity)
    simpa only [Real.mittagLeffler_zero, Real.Gamma_one, inv_one] using h0
  have h_upper : supNormOnIcc T p ≤ C * supNormOnIcc T g := by
    have hp_pt : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ C_up * supNormOnIcc T g := by
      have hu_int : IntervalIntegrable (fun s ↦ ‖p s‖) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hp.norm.integrableOn_Icc
      have hstep : ∀ r ∈ Ioc 0 T,
          ‖p r‖ ≤ (c₀⁻¹ * supNormOnIcc T g) * r ^ ((1 : ℝ) - 1) +
            w * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * ‖p s‖ := by
        intro r hr
        have hr_icc : r ∈ Icc 0 T := Ioc_subset_Icc_self hr
        have hv_r := hvolt r hr_icc
        have hnorm_eq : c₀ * ‖p r‖ = ‖g r + ∑' n : ℕ,
            causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p r *
              ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
                LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := by
          rw [← norm_mul, hv_r]
        have htri : c₀ * ‖p r‖ ≤ supNormOnIcc T g +
            (C₀ * ‖f‖ * ‖A ψ‖) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * ‖p s‖ := by
          rw [hnorm_eq]
          exact (norm_add_le _ _).trans (add_le_add
            (norm_le_supNormOnIcc_of_continuousOn hg hr_icc)
            (htsum_bd A hA hpos hinv f ψ hp r hr_icc))
        have hdiv := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hc₀_pos.le)
        rw [inv_mul_cancel_left₀ hc₀_pos.ne', mul_add, ← mul_assoc] at hdiv
        simpa only [sub_self, Real.rpow_zero, mul_one, w] using hdiv
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hv_0 := hvolt 0 ⟨le_rfl, hT.le⟩
        simp only [causalConv_same, zero_mul, tsum_zero, add_zero] at hv_0
        have hn0 : c₀ * ‖p 0‖ = ‖g 0‖ := by rw [← norm_mul, hv_0]
        have hp0 : ‖p 0‖ ≤ c₀⁻¹ * supNormOnIcc T g := by
          have h1 : ‖p 0‖ = c₀⁻¹ * ‖g 0‖ := by
            rw [← hn0, inv_mul_cancel_left₀ hc₀_pos.ne']
          rw [h1]
          exact mul_le_mul_of_nonneg_left
            (norm_le_supNormOnIcc_of_continuousOn hg ⟨le_rfl, hT.le⟩)
            (inv_nonneg.mpr hc₀_pos.le)
        calc ‖p 0‖ ≤ c₀⁻¹ * supNormOnIcc T g := hp0
          _ = (c₀⁻¹ * 1) * supNormOnIcc T g := by ring
          _ ≤ C_up * supNormOnIcc T g := by dsimp only [C_up]; gcongr
      · have hgron := fractional_gronwall_rpow_mittagLeffler (β := α) (γ := 1) (b := T)
          (c := c₀⁻¹ * supNormOnIcc T g) (w := w) (u := fun s ↦ ‖p s‖) (g := fun _ ↦ w)
          hα zero_lt_one (by positivity) (fun _ _ ↦ norm_nonneg _) hu_int
          (fun _ _ ↦ hw_nn) (monotoneOn_const) hstep ⟨ht_pos, ht.2⟩ le_rfl
        simp only [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero] at hgron
        have harg_le : w * Real.Gamma α * t ^ α ≤ w * Real.Gamma α * T ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hα.le)
            (mul_nonneg hw_nn (Real.Gamma_pos_of_pos hα).le)
        have hmono := mittagLeffler_mono_of_nonneg hα zero_lt_one (by positivity) harg_le
        calc ‖p t‖ ≤ c₀⁻¹ * supNormOnIcc T g *
              Real.mittagLeffler α 1 (w * Real.Gamma α * t ^ α) := hgron
          _ ≤ c₀⁻¹ * supNormOnIcc T g *
              Real.mittagLeffler α 1 (w * Real.Gamma α * T ^ α) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
          _ = C_up * supNormOnIcc T g := by dsimp only [C_up]; ring
    exact ((supNormOnIcc_le_iff_of_continuousOn hT.le hp).mpr hp_pt).trans
      (mul_le_mul_of_nonneg_right hCup_le hg_nn)
  have h_lower : C⁻¹ * supNormOnIcc T g ≤ supNormOnIcc T p := by
    have hg_pt : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ C * supNormOnIcc T p := fun t ht ↦ by
      have hv_t := hvolt t ht
      have hg_eq : g t = ⟪(ψ : X), f⟫_𝕜 * p t - ∑' n : ℕ,
          causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
            ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
              LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := by
        linear_combination -hv_t
      have hint_p : ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * ‖p s‖ ≤
          (t ^ α / α) * supNormOnIcc T p := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
        have hpow_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Ioo 0 t) :=
          Real.integrableOn_sub_rpow_Ioo hα t
        have hp_int : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * ‖p s‖) (Ioo 0 t) := by
          have hp_meas : AEStronglyMeasurable (fun s ↦ ‖p s‖) (volume.restrict (Ioo 0 t)) :=
            (((hp.mono (Icc_subset_Icc_right ht.2)).norm).aestronglyMeasurable
              measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          refine (hpow_int.mul_const (supNormOnIcc T p)).mono'
            (((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable.mul hp_meas)
            ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left
            (norm_le_supNormOnIcc_of_continuousOn hp ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        have hle := setIntegral_mono_on hp_int (hpow_int.mul_const (supNormOnIcc T p))
          measurableSet_Ioo fun s hs ↦ mul_le_mul_of_nonneg_left
            (norm_le_supNormOnIcc_of_continuousOn hp ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        rwa [integral_mul_const, Real.integral_sub_rpow_Ioo hα ht.1] at hle
      have ht_pow : t ^ α / α ≤ T ^ α / α :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 hα.le) hα.le
      rw [hg_eq]
      calc ‖⟪(ψ : X), f⟫_𝕜 * p t - ∑' n : ℕ,
              causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
                ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
                  LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖
          ≤ ‖⟪(ψ : X), f⟫_𝕜 * p t‖ + ‖∑' n : ℕ,
              causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
                ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
                  LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜‖ := norm_sub_le _ _
        _ ≤ c₀ * supNormOnIcc T p +
              (C₀ * ‖f‖ * ‖A ψ‖) * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * ‖p s‖ := by
            rw [norm_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (norm_le_supNormOnIcc_of_continuousOn hp ht)
                hc₀_pos.le)
              (htsum_bd A hA hpos hinv f ψ hp t ht)
        _ ≤ c₀ * supNormOnIcc T p +
              (C₀ * ‖f‖ * ‖A ψ‖) * ((T ^ α / α) * supNormOnIcc T p) := by
            gcongr
            exact hint_p.trans (mul_le_mul_of_nonneg_right ht_pow hp_nn)
        _ = C_lo * supNormOnIcc T p := by dsimp only [C_lo]; ring
        _ ≤ C * supNormOnIcc T p := mul_le_mul_of_nonneg_right hClo_le hp_nn
    have hg_sup : supNormOnIcc T g ≤ C * supNormOnIcc T p :=
      (supNormOnIcc_le_iff_of_continuousOn hT.le hg).mpr hg_pt
    have hmul := mul_le_mul_of_nonneg_left hg_sup (inv_nonneg.mpr hC_pos.le)
    rwa [inv_mul_cancel_left₀ hC_pos.ne'] at hmul
  exact ⟨h_lower, h_upper⟩

end VolterraCharacterizationAndStability

/-! ### 4. Main Theorems for Inverse Problem 2 -/

section MainTheorems

/-- **Inverse Problem 2: Existence, Uniqueness, and Two-Sided Lipschitz Stability**.
For $0 < \alpha < 2$, $0 < T$, a positive-definite self-adjoint operator $A$ with compact inverse,
$f \in X$, $\psi \in \mathcal{D}(A)$, and $\langle \psi, f \rangle_{\mathbb{k}} \neq 0$, there
exists $C > 0$ (depending only on $A, f, \psi, \alpha, T$) such that for every
$\Psi \in H_\alpha(0, T; \mathbb{k})$ whose fractional derivative $\partial_t^\alpha \Psi$ agrees
a.e. on $(0, T)$ with $g \in C([0, T]; \mathbb{k})$, there exists a unique solution pair $(u, p)$
with $p \in C([0, T]; \mathbb{k})$, $u$ solving $\partial_t^\alpha u = -A u + p(t) f$ in
$H_\alpha(0, T; X) \cap L^2(0, T; \mathcal{D}(A))$, and
$\langle \psi, u \rangle_{\mathbb{k}} = \Psi$ a.e. on $(0, T)$, satisfying
$C^{-1} \|g\|_{C[0, T]} \le \|p\|_{C[0, T]} \le C \|g\|_{C[0, T]}$. -/
theorem inverseProblemTwo_exists_unique_stability {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) :
    ∃ C > 0, ∀ (Ψ g : ℝ → 𝕜),
      ContinuousOn g (Icc 0 T) →
      MemRLSobolev α T Ψ →
      rlDeriv α T Ψ =ᵐ[volume.restrict (Ioo 0 T)] g →
      (∃ (u : ℝ → X) (p : ℝ → 𝕜),
        ContinuousOn p (Icc 0 T) ∧
        IsFractionalEvolutionSol A α T f p u ∧
        (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)] Ψ) ∧
      (∀ (u u' : ℝ → X) (p p' : ℝ → 𝕜),
        ContinuousOn p (Icc 0 T) →
        IsFractionalEvolutionSol A α T f p u →
        (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)] Ψ →
        ContinuousOn p' (Icc 0 T) →
        IsFractionalEvolutionSol A α T f p' u' →
        (fun t ↦ ⟪(ψ : X), u' t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)] Ψ →
        EqOn p p' (Icc 0 T) ∧ u =ᵐ[volume.restrict (Ioo 0 T)] u') ∧
      (∀ (u : ℝ → X) (p : ℝ → 𝕜),
        ContinuousOn p (Icc 0 T) →
        IsFractionalEvolutionSol A α T f p u →
        (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)] Ψ →
        C⁻¹ * supNormOnIcc T g ≤ supNormOnIcc T p ∧
          supNormOnIcc T p ≤ C * supNormOnIcc T g) := by
  obtain ⟨C, hC, hstab⟩ := exists_volterra_stability_const A hA hpos hinv hα hα2 hT f ψ hfψ
  refine ⟨C, hC, fun Ψ g hg hΨ hg_eq ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, hp_cont, hp_volt⟩ := exists_volterra_continuous_sol A hA hpos hinv hα hα2 hT
      f ψ hfψ hg
    have hp2 : MemLp p 2 (volume.restrict (Ioo 0 T)) := continuousOn_memLp_two_Ioo hp_cont
    let u := fractionalEvolutionSol A hA hpos hinv α f p
    have hu_sol := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le
      f hp2
    have hinner_sob := memRLSobolev_inner_fractionalEvolutionSol A hA hpos hinv hα hα2 hα le_rfl
      hT.le f ψ hp2
    have hrl_self := rlDeriv_self_inner_fractionalEvolutionSol_ae A hA hpos hinv hα hα2 hT.le
      f ψ hp2
    have hrl_eq_g : rlDeriv α T (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)] g := by
      filter_upwards [hrl_self, ae_restrict_mem measurableSet_Ioo] with t ht1 ht_mem
      have hv := hp_volt t (Ioo_subset_Icc_self ht_mem)
      have hker_eq : (∑' n : ℕ, causalConv (fun s : ℝ ↦ s ^ (α - 1) *
          Real.mittagLeffler α α
            (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * s ^ α)) p t *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜) =
        ∑' n : ℕ, causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t *
          ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
            LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := rfl
      rw [ht1, hker_eq, hv]
      ring
    have hg2 : MemLp g 2 (volume.restrict (Ioo 0 T)) := continuousOn_memLp_two_Ioo hg
    have hu_rl : (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)]
        riemannLiouvilleIntegral α 0 g :=
      (rlDeriv_eq_iff_ae hα hinner_sob hg2).mp hrl_eq_g
    have hΨ_rl : Ψ =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral α 0 g :=
      (rlDeriv_eq_iff_ae hα hΨ hg2).mp hg_eq
    exact ⟨u, p, hp_cont, hu_sol, hu_rl.trans hΨ_rl.symm⟩
  · intro u u' p p' hp hu hobs hp' hu' hobs'
    obtain ⟨hu_ae, hp_volt⟩ := volterra_eq_on_Icc_of_isFractionalEvolutionSol A hA hpos hinv
      hα hα2 hT hp hu hobs hg_eq hg
    obtain ⟨hu'_ae, hp'_volt⟩ := volterra_eq_on_Icc_of_isFractionalEvolutionSol A hA hpos hinv
      hα hα2 hT hp' hu' hobs' hg_eq hg
    have hdiff_volt : ∀ t ∈ Icc 0 T,
        ⟪(ψ : X), f⟫_𝕜 * (p - p') t = (0 : ℝ → 𝕜) t + ∑' n : ℕ,
          causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p - p') t *
            ⟪(ψ : X), (LinearPMap.compactInverseEigval A hA hpos hinv n : 𝕜) •
              LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 := by
      intro t ht
      let lam := LinearPMap.compactInverseEigval A hA hpos hinv
      let a : ℕ → 𝕜 := fun n ↦ ⟪(ψ : X), (lam n : 𝕜) •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜
      have ha_sum := LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f
      obtain ⟨C₀, _, _, hint_bd⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
      have hsum_q : ∀ {q : ℝ → 𝕜}, ContinuousOn q (Icc 0 T) →
          Summable (fun n ↦
            causalConv (fractionalEvolutionKernel A hA hpos hinv α n) q t * a n) := by
        intro q hq
        obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
        have hMq_nn : 0 ≤ Mq := (norm_nonneg (q 0)).trans (hMq 0 ⟨le_rfl, hT.le⟩)
        refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (ha_sum.mul_left ((C₀ / α * t ^ α) * Mq))).of_norm
        have hbd_t := norm_causalConv_le_integral_abs_mul
          (g := fractionalEvolutionKernel A hA hpos hinv α n) ht.1
          (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) t)
          (fun s hs ↦ hMq s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩)
        have hint_n := hint_bd (lam n) t
          (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le ht.1
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (hbd_t.trans (mul_le_mul_of_nonneg_right hint_n hMq_nn)) (norm_nonneg _)
      have hconv_int : ∀ (n : ℕ) {q : ℝ → 𝕜}, ContinuousOn q (Icc 0 T) →
          IntegrableOn (fun s ↦
            fractionalEvolutionKernel A hA hpos hinv α n (t - s) • q s) (Ioo 0 t) := by
        intro n q hq
        obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
        have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
          ext s; simp only [mem_preimage, mem_Ioo]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        have hmp : MeasurePreserving (fun s ↦ t - s)
            (volume.restrict (Ioo 0 t)) (volume.restrict (Ioo 0 t)) := by
          simpa only [hpre] using
            (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
              (s := Ioo 0 t) measurableSet_Ioo
        have hker_rev : IntegrableOn
            (fun s ↦ fractionalEvolutionKernel A hA hpos hinv α n (t - s)) (Ioo 0 t) :=
          hmp.integrable_comp_of_integrable (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) t)
        have hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 t)) :=
          ((hq.mono (Icc_subset_Icc_right ht.2)).aestronglyMeasurable
            measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        refine (hker_rev.abs.mul_const Mq).mono' (hker_rev.aestronglyMeasurable.smul hq_meas) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMq s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩) (abs_nonneg _)
      have htsum_sub : (∑' n : ℕ,
            causalConv (fractionalEvolutionKernel A hA hpos hinv α n) (p - p') t * a n) =
          (∑' n : ℕ, causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t * a n) -
            ∑' n : ℕ, causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p' t * a n := by
        rw [← (hsum_q hp).tsum_sub (hsum_q hp')]
        refine tsum_congr fun n ↦ ?_
        rw [causalConv_sub_right (hconv_int n hp) (hconv_int n hp'), sub_mul]
      simp only [Pi.sub_apply, Pi.zero_apply, zero_add]
      rw [mul_sub, hp_volt t ht, hp'_volt t ht, htsum_sub]
      ring
    have hstab_diff := (hstab (g := (0 : ℝ → 𝕜)) (hp.sub hp') continuousOn_const hdiff_volt).2
    rw [supNormOnIcc_zero, mul_zero] at hstab_diff
    have hp_eq : EqOn p p' (Icc 0 T) := fun t ht ↦ by
      have hn : ‖(p - p') t‖ ≤ 0 :=
        (norm_le_supNormOnIcc_of_continuousOn (hp.sub hp') ht).trans hstab_diff
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
    refine ⟨hp_eq, ?_⟩
    have hsol_eq : fractionalEvolutionSol A hA hpos hinv α f p =ᵐ[volume.restrict (Ioo 0 T)]
        fractionalEvolutionSol A hA hpos hinv α f p' := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [fractionalEvolutionSol_def, fractionalEvolutionSol_def]
      refine tsum_congr fun n ↦ ?_
      congr 1
      exact causalConv_congr (fun _ _ ↦ rfl)
        (fun s hs ↦ hp_eq ⟨hs.1.le, (hs.2.trans ht.2).le⟩)
    exact hu_ae.trans (hsol_eq.trans hu'_ae.symm)
  · intro u p hp hu hobs
    obtain ⟨_, hp_volt⟩ := volterra_eq_on_Icc_of_isFractionalEvolutionSol A hA hpos hinv
      hα hα2 hT hp hu hobs hg_eq hg
    exact hstab hp hg hp_volt

/-- **Pointwise Overdetermination Form of Inverse Problem 2**: when $g \in C([0, T]; \mathbb{k})$
and $\Psi = I_{0^+}^\alpha g$ on $(0, T)$ ($0 < \alpha < 2$, $0 < T$), there exists a unique
continuous source $p \in C([0, T]; \mathbb{k})$ and continuous state $u \in C([0, T]; X)$ solving
`IsFractionalEvolutionSol A α T f p u` with pointwise observation
$\langle \psi, u(t) \rangle_{\mathbb{k}} = \Psi(t)$ for all $t \in (0, T)$ (and on $[0, T]$ when
$\Psi(0) = 0$ and $\Psi \in C([0, T]; \mathbb{k})$), satisfying the two-sided Lipschitz stability
estimate `C⁻¹ * supNormOnIcc T g ≤ supNormOnIcc T p ∧ supNormOnIcc T p ≤ C * supNormOnIcc T g`. -/
theorem inverseProblemTwo_pointwise_exists_unique_stability {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) :
    ∃ C > 0, ∀ (Ψ g : ℝ → 𝕜),
      ContinuousOn g (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, Ψ t = riemannLiouvilleIntegral α 0 g t) →
      (∃ (u : ℝ → X) (p : ℝ → 𝕜),
        ContinuousOn u (Icc 0 T) ∧
        u 0 = 0 ∧
        ContinuousOn p (Icc 0 T) ∧
        IsFractionalEvolutionSol A α T f p u ∧
        (∀ t ∈ Ioo 0 T, ⟪(ψ : X), u t⟫_𝕜 = Ψ t) ∧
        (Ψ 0 = 0 → ContinuousOn Ψ (Icc 0 T) → ∀ t ∈ Icc 0 T, ⟪(ψ : X), u t⟫_𝕜 = Ψ t)) ∧
      (∀ (u u' : ℝ → X) (p p' : ℝ → 𝕜),
        ContinuousOn p (Icc 0 T) →
        IsFractionalEvolutionSol A α T f p u →
        (∀ t ∈ Ioo 0 T, ⟪(ψ : X), u t⟫_𝕜 = Ψ t) →
        ContinuousOn p' (Icc 0 T) →
        IsFractionalEvolutionSol A α T f p' u' →
        (∀ t ∈ Ioo 0 T, ⟪(ψ : X), u' t⟫_𝕜 = Ψ t) →
        EqOn p p' (Icc 0 T) ∧ u =ᵐ[volume.restrict (Ioo 0 T)] u') ∧
      (∀ (u : ℝ → X) (p : ℝ → 𝕜),
        ContinuousOn p (Icc 0 T) →
        IsFractionalEvolutionSol A α T f p u →
        (∀ t ∈ Ioo 0 T, ⟪(ψ : X), u t⟫_𝕜 = Ψ t) →
        C⁻¹ * supNormOnIcc T g ≤ supNormOnIcc T p ∧
          supNormOnIcc T p ≤ C * supNormOnIcc T g) := by
  obtain ⟨C, hC, hmain⟩ := inverseProblemTwo_exists_unique_stability hα hα2 hT A hA hpos hinv
    f ψ hfψ
  refine ⟨C, hC, fun Ψ g hg hΨ_pt ↦ ?_⟩
  have hg2 : MemLp g 2 (volume.restrict (Ioo 0 T)) := continuousOn_memLp_two_Ioo hg
  have hΨ_ae : Ψ =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral α 0 g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hΨ_pt t ht
  have hΨ_sob : MemRLSobolev α T Ψ := ⟨g, hg2, hΨ_ae⟩
  have hg_eq : rlDeriv α T Ψ =ᵐ[volume.restrict (Ioo 0 T)] g :=
    (rlDeriv_eq_iff_ae hα hΨ_sob hg2).mpr hΨ_ae
  obtain ⟨⟨u₀, p, hp_cont, hu₀_sol, hu₀_obs⟩, huniq, hstab⟩ := hmain Ψ g hg hΨ_sob hg_eq
  refine ⟨?_, ?_, ?_⟩
  · let u := fractionalEvolutionSol A hA hpos hinv α f p
    have hp2 : MemLp p 2 (volume.restrict (Ioo 0 T)) := continuousOn_memLp_two_Ioo hp_cont
    have hu_cont : ContinuousOn u (Icc 0 T) :=
      continuousOn_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f hp_cont
    have hu_sol := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le
      f hp2
    have hu_ae : u₀ =ᵐ[volume.restrict (Ioo 0 T)] u :=
      eq_ae_of_isFractionalEvolutionSol hA hpos hinv hα hu₀_sol hu_sol
    have hu_obs_ae : (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)]
        riemannLiouvilleIntegral α 0 g :=
      ((hu_ae.symm.fun_comp (fun x ↦ ⟪(ψ : X), x⟫_𝕜)).trans hu₀_obs).trans hΨ_ae
    have hinner_cont : ContinuousOn (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) (Icc 0 T) :=
      (innerSL 𝕜 (ψ : X)).continuous.comp_continuousOn hu_cont
    have hrl_cont : ContinuousOn (riemannLiouvilleIntegral α 0 g) (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral hα hT.le hg
    have hae_icc : (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) =ᵐ[volume.restrict (Icc 0 T)]
        riemannLiouvilleIntegral α 0 g := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hu_obs_ae
    have heq_icc := Measure.eqOn_Icc_of_ae_eq volume hT.ne hae_icc hinner_cont hrl_cont
    have hobs_Ioo : ∀ t ∈ Ioo 0 T, ⟪(ψ : X), u t⟫_𝕜 = Ψ t := fun t ht ↦
      (heq_icc (Ioo_subset_Icc_self ht)).trans (hΨ_pt t ht).symm
    refine ⟨u, p, hu_cont, fractionalEvolutionSol_zero A hA hpos hinv α f p, hp_cont, hu_sol,
      hobs_Ioo, fun hΨ0 hΨ_cont t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · dsimp only [u]; rw [fractionalEvolutionSol_zero, inner_zero_right, hΨ0]
    · have hΨ_ae_icc : (fun t ↦ ⟪(ψ : X), u t⟫_𝕜) =ᵐ[volume.restrict (Icc 0 T)] Ψ := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hobs_Ioo s hs
      exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hΨ_ae_icc hinner_cont hΨ_cont ⟨ht0.le, ht.2⟩
  · intro u u' p p' hp hu hobs hp' hu' hobs'
    refine huniq u u' p p' hp hu ?_ hp' hu' ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hobs t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hobs' t ht
  · intro u p hp hu hobs
    refine hstab u p hp hu ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hobs t ht

end MainTheorems

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness on `LinearPMap.harmonicMulOp` -/

section Witness

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R})$ with the unbounded harmonic operator `LinearPMap.harmonicMulOp`,
$\alpha = 1 / 2$, $T = 1$, $f = \psi = e_0 \in \mathcal{D}(A)$, $g(t) = 1$, and
$\Psi(t) = I_{0^+}^{1/2}(1)(t)$: all hypotheses of `inverseProblemTwo_exists_unique_stability`
and `inverseProblemTwo_pointwise_exists_unique_stability` hold simultaneously and produce a
nontrivial continuous source $p \in C[0, 1]$ with $0 < \mathrm{supNormOnIcc}\ 1\ p$. -/
theorem inverseProblemTwo_harmonicMulOp_witness :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let A := LinearPMap.harmonicMulOp
    let α : ℝ := 1 / 2
    let T : ℝ := 1
    let e₀ : X := lp.single 2 0 (1 : ℝ)
    let g : ℝ → ℝ := fun _ ↦ 1
    let Ψ : ℝ → ℝ := riemannLiouvilleIntegral α 0 g
    0 < α ∧ α < 2 ∧ 0 < T ∧
      IsSelfAdjoint A ∧ A.IsPositiveDefinite ∧ A.HasCompactInverse ∧ A.domain ≠ ⊤ ∧
      ∃ (he₀ : e₀ ∈ A.domain),
        ⟪(⟨e₀, he₀⟩ : A.domain).1, e₀⟫_ℝ ≠ 0 ∧
        ContinuousOn g (Icc 0 T) ∧
        MemRLSobolev α T Ψ ∧
        rlDeriv α T Ψ =ᵐ[volume.restrict (Ioo 0 T)] g ∧
        ∃ (C : ℝ) (u : ℝ → X) (p : ℝ → ℝ),
          0 < C ∧
          ContinuousOn u (Icc 0 T) ∧
          ContinuousOn p (Icc 0 T) ∧
          IsFractionalEvolutionSol A α T e₀ p u ∧
          (∀ t ∈ Icc 0 T, ⟪e₀, u t⟫_ℝ = Ψ t) ∧
          0 < supNormOnIcc T p ∧
          C⁻¹ * supNormOnIcc T g ≤ supNormOnIcc T p ∧
          supNormOnIcc T p ≤ C * supNormOnIcc T g := by
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  let A := LinearPMap.harmonicMulOp
  let α : ℝ := 1 / 2
  let T : ℝ := 1
  let e₀ : X := lp.single 2 0 (1 : ℝ)
  let g : ℝ → ℝ := fun _ ↦ 1
  let Ψ : ℝ → ℝ := riemannLiouvilleIntegral α 0 g
  have hα : 0 < α := by norm_num [α]
  have hα2 : α < 2 := by norm_num [α]
  have hT : 0 < T := by norm_num [T]
  have hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_harmonicMulOp
  have hpos : A.IsPositiveDefinite := LinearPMap.isPositiveDefinite_harmonicMulOp
  have hinv : A.HasCompactInverse := LinearPMap.hasCompactInverse_harmonicMulOp
  have hdom_ne : A.domain ≠ ⊤ := LinearPMap.harmonicMulOp_domain_ne_top
  have he₀_dom : e₀ ∈ A.domain := by
    rw [LinearPMap.harmonicMulOp_domain, LinearPMap.mem_harmonicMulDomain_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hkne : k ≠ 0 := Finset.mem_singleton.not.mp hk
    dsimp only [e₀]
    rw [lp.single_apply, Pi.single_eq_of_ne hkne, mul_zero, zero_pow two_ne_zero]
  let ψ : A.domain := ⟨e₀, he₀_dom⟩
  have hfψ : ⟪(ψ : X), e₀⟫_ℝ ≠ 0 := by
    have hnorm : ‖e₀‖ = 1 := by
      dsimp only [e₀]
      rw [lp.norm_single (by norm_num), norm_one]
    rw [show (ψ : X) = e₀ from rfl, real_inner_self_eq_norm_sq, hnorm, one_pow]
    exact one_ne_zero
  have hg_cont : ContinuousOn g (Icc 0 T) := continuousOn_const
  have hg2 : MemLp g 2 (volume.restrict (Ioo 0 T)) := continuousOn_memLp_two_Ioo hg_cont
  have hΨ_sob : MemRLSobolev α T Ψ := MemRLSobolev.riemannLiouvilleIntegral α hg2
  have hg_eq : rlDeriv α T Ψ =ᵐ[volume.restrict (Ioo 0 T)] g :=
    rlDeriv_riemannLiouvilleIntegral_ae hα hg2
  obtain ⟨C, hC, hpt⟩ := inverseProblemTwo_pointwise_exists_unique_stability hα hα2 hT
    A hA hpos hinv e₀ ψ hfψ
  obtain ⟨⟨u, p, hu_cont, _, hp_cont, hu_sol, hobs_Ioo, hobs_Icc⟩, _, hstab⟩ :=
    hpt Ψ g hg_cont (fun _ _ ↦ rfl)
  have hΨ_cont : ContinuousOn Ψ (Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral hα hT.le hg_cont
  have hΨ0 : Ψ 0 = 0 := riemannLiouvilleIntegral_same α 0 g
  have hobs_all : ∀ t ∈ Icc 0 T, ⟪e₀, u t⟫_ℝ = Ψ t := hobs_Icc hΨ0 hΨ_cont
  obtain ⟨h_lo, h_up⟩ := hstab u p hp_cont hu_sol hobs_Ioo
  have hg_sup : supNormOnIcc T g = 1 := by
    refine le_antisymm
      ((supNormOnIcc_le_iff_of_continuousOn hT.le hg_cont).mpr fun _ _ ↦ by simp [g]) ?_
    have h0 := norm_le_supNormOnIcc_of_continuousOn hg_cont ⟨le_rfl, hT.le⟩
    simpa [g] using h0
  have hp_pos : 0 < supNormOnIcc T p := by
    have h1 : 0 < C⁻¹ * supNormOnIcc T g := by rw [hg_sup, mul_one]; positivity
    exact h1.trans_le h_lo
  exact ⟨hα, hα2, hT, hA, hpos, hinv, hdom_ne, he₀_dom, hfψ, hg_cont, hΨ_sob, hg_eq,
    C, u, p, hC, hu_cont, hp_cont, hu_sol, hobs_all, hp_pos, h_lo, h_up⟩

end Witness

end Papers.arxiv_2606_31113
