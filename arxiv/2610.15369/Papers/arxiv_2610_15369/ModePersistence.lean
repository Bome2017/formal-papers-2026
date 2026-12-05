module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15369.BranchCounts
public import Papers.arxiv_2610_15369.BranchFiniteness
public import Papers.arxiv_2610_15369.HessianCriterion

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Mode Finiteness, Persistence Under Perturbation, Sard Genericity, and Generic Mode Bounds

Unconditional mode finiteness, isolation and strictness of modes, lower-semicontinuity of mode
counts under parameter perturbation (Lemma 10), measure-theoretic genericity of nondegenerate
weights via Sard's theorem (Appendix B), and generic obtuse/acute mode upper bounds for Rintaro
Okahara and Kei Kobayashi, *Three Homoscedastic Gaussian Components Have at Most Four Modes*
(`arXiv:2610.15369`, `Four_Modes_arXiv_HTMLfix.tex`):

* **Unconditional finiteness**: finiteness of `modes (homoscedasticThreeMixture S μ w)` for all
  $d \in \mathbb{N}$, positive-definite $S$, means $\mu_i$, and positive weights $w_i > 0$.
* **Persistence of modes (Lemma 10)**: every mode of `homoscedasticThreeMixture 1 μ w` is
  isolated and strict, and sufficiently small perturbations of $(\mu, w)$ preserve every mode
  inside a prescribed radius and satisfy $\mathrm{ncard}(\mathrm{modes}(f)) \le
  \mathrm{ncard}(\mathrm{modes}(f'))$.
* **Generic weight perturbation (Appendix B)**: Sard's theorem in equal and lower dimensions
  shows that arbitrarily small positive weight perturbations $w'$ avoid degenerate Hessians,
  vanishing diagonal Hessian entries $h_r = 0$, and coinciding positive-coordinate barriers.
* **Generic mode bounds**: injective assignment of Euclidean modes to the branch-crossing sets
  `mZero` and `mUpper` yields at most $3$ modes in the generic obtuse regime and at most $4$
  modes in the generic acute regime.

## Main declarations

* `Papers.arxiv_2610_15369.finite_modes_homoscedasticThreeMixture_one`,
  `Papers.arxiv_2610_15369.finite_modes_homoscedasticThreeMixture`: unconditional finiteness of
  modes for isotropic and general positive-definite homoscedastic three-Gaussian mixtures.
* `Papers.arxiv_2610_15369.eventually_notMem_modes_homoscedasticThreeMixture_one`,
  `Papers.arxiv_2610_15369.strictLocalMax_of_mem_modes_homoscedasticThreeMixture_one`,
  `Papers.arxiv_2610_15369.exists_delta_modes_persistence`: isolation, strictness, and
  perturbation persistence of modes (Lemma 10).
* `Papers.arxiv_2610_15369.exists_generic_weight_perturbation`: Sard-based existence of
  arbitrarily close generic weights (Appendix B).
* `Papers.arxiv_2610_15369.ncard_modes_le_three_of_obtuse_generic`,
  `Papers.arxiv_2610_15369.ncard_modes_le_four_of_acute_generic`: generic obtuse ($\le 3$) and
  acute ($\le 4$) mode count bounds.

## Source correspondence

* `Four_Modes_arXiv_HTMLfix.tex`:
  - Appendix B `\label{app:genericity}`, `\label{lem:appendix-finite}` (lines 1146–1159):
    `finite_modes_homoscedasticThreeMixture_one`, `finite_modes_homoscedasticThreeMixture`.
  - Appendix B `\label{lem:appendix-persistence}` (lines 1161–1181):
    `eventually_notMem_modes_homoscedasticThreeMixture_one`,
    `strictLocalMax_of_mem_modes_homoscedasticThreeMixture_one`, `exists_delta_modes_persistence`.
  - Appendix B (lines 1183–1208): `exists_generic_weight_perturbation`.
  - Sections 4–5 and Appendix B (lines 616–774, 1183–1219):
    `ncard_modes_le_three_of_obtuse_generic`, `ncard_modes_le_four_of_acute_generic`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_15369

/-! ### 1. Unconditional Finiteness of Modes -/

/-- Unconditional finiteness of `modes (homoscedasticThreeMixture 1 μ w)` for arbitrary means
$\mu_i \in \mathbb{R}^d$ and positive weights $w_i > 0$. -/
theorem finite_modes_homoscedasticThreeMixture_one {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    (modes (homoscedasticThreeMixture 1 μ w)).Finite := by
  rw [modes_homoscedasticThreeMixture_one_finite_iff_freeEnergy μ hw]
  refine (finite_simplex_stationary_solutions (vertexCoeff μ) w hw).subset ?_
  rintro p ⟨hp, hmin⟩
  have hstat := (isSimplexStationary_freeEnergy_iff_separableFreeEnergy μ w p).mp
    (isSimplexStationary_freeEnergy_of_isLocalMinOn μ w hp hmin)
  obtain ⟨hp', lam, hlam⟩ := (isSimplexStationary_separableFreeEnergy_iff hw).mp hstat
  exact ⟨hp'.1, hp'.2, lam, hlam⟩

/-- Unconditional finiteness of `modes (homoscedasticThreeMixture S μ w)` for any
positive-definite common covariance $S$, means $\mu_i \in \mathbb{R}^d$, and positive weights
$w_i > 0$. -/
theorem finite_modes_homoscedasticThreeMixture {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    (modes (homoscedasticThreeMixture S μ w)).Finite :=
  (modes_homoscedasticThreeMixture_finite_iff hS μ w).mpr
    (finite_modes_homoscedasticThreeMixture_one (whitenedMeans S μ) hw)

/-! ### 2. Isolation, Strictness, and Perturbation Persistence of Modes (Lemma 10) -/

/-- Every point of $\mathbb{R}^d$ has a punctured neighborhood disjoint from
`modes (homoscedasticThreeMixture 1 μ w)` when $w_i > 0$; in particular every mode is isolated. -/
theorem eventually_notMem_modes_homoscedasticThreeMixture_one {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ y in 𝓝[≠] x₀, y ∉ modes (homoscedasticThreeMixture 1 μ w) := by
  have hfin : (modes (homoscedasticThreeMixture 1 μ w) \ {x₀}).Finite :=
    (finite_modes_homoscedasticThreeMixture_one μ hw).sdiff
  have hopen : IsOpen (modes (homoscedasticThreeMixture 1 μ w) \ {x₀})ᶜ :=
    hfin.isClosed.isOpen_compl
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hopen.mem_nhds (by simp)] with y hy hyx hmem
  exact hy ⟨hmem, hyx⟩

/-- **Lemma 10 (strictness)**: every mode of
`homoscedasticThreeMixture 1 μ w` ($w_i > 0$) is a strict local maximum. -/
theorem strictLocalMax_of_mem_modes_homoscedasticThreeMixture_one {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ modes (homoscedasticThreeMixture 1 μ w)) :
    ∀ᶠ y in 𝓝[≠] x₀,
      homoscedasticThreeMixture 1 μ w y < homoscedasticThreeMixture 1 μ w x₀ := by
  obtain ⟨U, hU_max, hU_open, hx₀_U⟩ := eventually_nhds_iff.mp (mem_modes_iff.mp hx₀)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU_open.mem_nhds hx₀_U,
    eventually_nhdsWithin_iff.mp
      (eventually_notMem_modes_homoscedasticThreeMixture_one μ hw x₀)] with y hyU hnot_mode hyx
  refine (hU_max y hyU).lt_of_ne fun heq ↦ hnot_mode hyx ?_
  rw [mem_modes_iff, IsLocalMax, IsMaxFilter, eventually_nhds_iff]
  exact ⟨U, fun z hz ↦ heq ▸ hU_max z hz, hU_open, hyU⟩

private lemma continuous_mixture_family (d : ℕ) :
    Continuous (fun q : ((Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → ℝ)) ×
      EuclideanSpace ℝ (Fin d) ↦ homoscedasticThreeMixture 1 q.1.1 q.1.2 q.2) := by
  have hfun : (fun q : ((Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → ℝ)) ×
      EuclideanSpace ℝ (Fin d) ↦ homoscedasticThreeMixture 1 q.1.1 q.1.2 q.2) =
      fun q ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∑ i : Fin 3, q.1.2 i * Real.exp (-‖q.2 - q.1.1 i‖ ^ 2 / 2) :=
    funext fun q ↦ homoscedasticThreeMixture_one_apply q.1.1 q.1.2 q.2
  rw [hfun]
  have hterm : ∀ i : Fin 3, Continuous (fun q : ((Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → ℝ)) ×
      EuclideanSpace ℝ (Fin d) ↦ q.1.2 i * Real.exp (-‖q.2 - q.1.1 i‖ ^ 2 / 2)) := by
    intro i
    have h1 : Continuous (fun q : ((Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → ℝ)) ×
        EuclideanSpace ℝ (Fin d) ↦ q.1.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_fst)
    have h2 : Continuous (fun q : ((Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → ℝ)) ×
        EuclideanSpace ℝ (Fin d) ↦ q.2 - q.1.1 i) :=
      continuous_snd.sub ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
    exact h1.mul (Real.continuous_exp.comp ((h2.norm.pow 2).neg.div_const 2))
  simp_rw [Fin.sum_univ_three]
  exact continuous_const.mul (((hterm 0).add (hterm 1)).add (hterm 2))

private lemma exists_nhds_uniform_lt_on_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) (p₀ : X) {F : X × Y → ℝ}
    (hF : Continuous F) {η : ℝ} (hη : 0 < η) :
    ∃ U ∈ 𝓝 p₀, ∀ p ∈ U, ∀ y ∈ K, |F (p, y) - F (p₀, y)| < η := by
  have hpt : ∀ y : Y, ∃ V ∈ 𝓝 p₀, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      ∀ p ∈ V, ∀ z ∈ W, |F (p, z) - F (p₀, z)| < η := by
    intro y
    have h1 : ∀ᶠ q in 𝓝 (p₀, y), |F q - F (p₀, y)| < η / 2 :=
      (continuous_abs.continuousAt.comp (hF.continuousAt.sub continuousAt_const)).eventually_mem
        (Iio_mem_nhds (by simpa using half_pos hη))
    have h2 : ∀ᶠ z in 𝓝 y, |F (p₀, z) - F (p₀, y)| < η / 2 :=
      (continuous_abs.continuousAt.comp
        ((hF.comp (continuous_const.prodMk continuous_id)).continuousAt.sub
          continuousAt_const)).eventually_mem (Iio_mem_nhds (by simpa using half_pos hη))
    rw [nhds_prod_eq] at h1
    obtain ⟨V, hV, W', hW', hVW'⟩ := Filter.mem_prod_iff.mp h1
    let W := interior (W' ∩ {z | |F (p₀, z) - F (p₀, y)| < η / 2})
    refine ⟨V, hV, W, isOpen_interior,
      mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hW' h2), fun p hp z hz ↦ ?_⟩
    have hz' := interior_subset hz
    have hA : |F (p, z) - F (p₀, y)| < η / 2 := hVW' (Set.mk_mem_prod hp hz'.1)
    have hB : |F (p₀, z) - F (p₀, y)| < η / 2 := hz'.2
    have htri : |F (p, z) - F (p₀, z)| ≤ |F (p, z) - F (p₀, y)| + |F (p₀, z) - F (p₀, y)| := by
      have hsub : F (p, z) - F (p₀, z) = (F (p, z) - F (p₀, y)) - (F (p₀, z) - F (p₀, y)) := by
        ring
      rw [hsub]
      exact abs_sub _ _
    linarith
  choose V hV W hW_open hyW hVW using hpt
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hW_open fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyW y⟩
  refine ⟨⋂ y ∈ s, V y, (Filter.biInter_finset_mem s).mpr fun y _ ↦ hV y, fun p hp z hz ↦ ?_⟩
  obtain ⟨y, hys, hzW⟩ := Set.mem_iUnion₂.mp (hs hz)
  exact hVW y p (Set.mem_iInter₂.mp hp y hys) z hzW

private lemma exists_radius_and_gap_at_mode {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ modes (homoscedasticThreeMixture 1 μ w)) :
    ∃ r > 0, ∃ gap > 0, r < ε ∧
      (∀ x' ∈ modes (homoscedasticThreeMixture 1 μ w), x' ≠ x → r < dist x x' / 2) ∧
      ∀ y ∈ Metric.sphere x r,
        homoscedasticThreeMixture 1 μ w y ≤ homoscedasticThreeMixture 1 μ w x - 2 * gap := by
  let f := homoscedasticThreeMixture 1 μ w
  have hfin : (modes f \ {x}).Finite := (finite_modes_homoscedasticThreeMixture_one μ hw).sdiff
  have hstrict := eventually_nhdsWithin_iff.mp
    (strictLocalMax_of_mem_modes_homoscedasticThreeMixture_one μ hw hx)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hstrict
  let sep : ℝ := if hne : hfin.toFinset.Nonempty then
    hfin.toFinset.inf' hne (fun x' ↦ dist x x') else 1
  have hsep_pos : 0 < sep := by
    dsimp only [sep]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro x' hx'
      rw [hfin.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at hx'
      exact dist_pos.mpr (Ne.symm hx'.2)
    · exact zero_lt_one
  let r : ℝ := min (min (ε / 2) (r₀ / 2)) (sep / 4)
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hε) (half_pos hr₀_pos)) (by positivity)
  have hr_lt_ε : r < ε :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hr_lt_r₀ : r < r₀ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀_pos))
  have hr_sep : ∀ x' ∈ modes f, x' ≠ x → r < dist x x' / 2 := by
    intro x' hx' hne_x
    have hmem : x' ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hx', hne_x⟩
    have hne : hfin.toFinset.Nonempty := ⟨x', hmem⟩
    have hle : sep ≤ dist x x' := by
      dsimp only [sep]
      simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le _ hmem
    have hr4 : r ≤ sep / 4 := min_le_right _ _
    linarith
  rcases (Metric.sphere x r).eq_empty_or_nonempty with hemp | hsph_ne
  · exact ⟨r, hr_pos, 1, zero_lt_one, hr_lt_ε, hr_sep, fun y hy ↦ by rw [hemp] at hy; simp at hy⟩
  · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := (isCompact_sphere x r).exists_isMaxOn hsph_ne
      (continuous_homoscedasticThreeMixture 1 μ w).continuousOn
    have hy₀_ne : y₀ ≠ x := fun h ↦ by
      rw [Metric.mem_sphere, h, dist_self] at hy₀_mem
      linarith
    have hy₀_lt : f y₀ < f x :=
      hr₀ (by rw [Metric.mem_sphere.mp hy₀_mem]; exact hr_lt_r₀) hy₀_ne
    refine ⟨r, hr_pos, (f x - f y₀) / 2, half_pos (sub_pos.mpr hy₀_lt), hr_lt_ε, hr_sep,
      fun y hy ↦ ?_⟩
    have hle : f y ≤ f y₀ := hy₀_max hy
    dsimp only [f]
    linarith

/-- **Lemma 10 (perturbation persistence)**: for every
$\varepsilon > 0$ and every isotropic three-component mixture with weights $w_i > 0$, there exists
$\delta > 0$ such that any $(\mu', w')$ with $\|\mu'_i - \mu_i\| < \delta$ and
$|w'_i - w_i| < \delta$ has positive weights $w'_i > 0$, places a perturbed mode within distance
$\varepsilon$ of every original mode, and satisfies
$\mathrm{ncard}(\mathrm{modes}(f_{\mu, w})) \le \mathrm{ncard}(\mathrm{modes}(f_{\mu', w'}))$. -/
theorem exists_delta_modes_persistence {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ' : Fin 3 → EuclideanSpace ℝ (Fin d)) (w' : Fin 3 → ℝ),
      (∀ i, ‖μ' i - μ i‖ < δ) → (∀ i, |w' i - w i| < δ) →
      (∀ i, 0 < w' i) ∧
      (∀ x ∈ modes (homoscedasticThreeMixture 1 μ w),
        ∃ x' ∈ modes (homoscedasticThreeMixture 1 μ' w'), dist x' x < ε) ∧
      (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤
        (modes (homoscedasticThreeMixture 1 μ' w')).ncard := by
  classical
  let f := homoscedasticThreeMixture 1 μ w
  have hfin : (modes f).Finite := finite_modes_homoscedasticThreeMixture_one μ hw
  have hfin_sub : Finite (modes f) := hfin.to_subtype
  have hchoice : ∀ x : modes f, ∃ r > 0, ∃ gap > 0, r < ε ∧
      (∀ x' ∈ modes f, x' ≠ x.1 → r < dist x.1 x' / 2) ∧
      ∀ y ∈ Metric.sphere x.1 r, f y ≤ f x.1 - 2 * gap :=
    fun x ↦ exists_radius_and_gap_at_mode μ hw hε x.2
  choose r hr_pos gap hgap_pos hr_lt_ε hr_sep hgap_bound using hchoice
  have hunif : ∀ x : modes f, ∃ U ∈ 𝓝 (μ, w),
      ∀ (μ' : Fin 3 → EuclideanSpace ℝ (Fin d)) (w' : Fin 3 → ℝ),
        (μ', w') ∈ U → ∀ y ∈ Metric.closedBall x.1 (r x),
          |homoscedasticThreeMixture 1 μ' w' y - f y| < gap x := by
    intro x
    obtain ⟨U, hU, hbound⟩ := exists_nhds_uniform_lt_on_compact (isCompact_closedBall x.1 (r x))
      (μ, w) (continuous_mixture_family d) (hgap_pos x)
    exact ⟨U, hU, fun μ' w' hmem y hy ↦ by
      dsimp only at hbound; exact hbound (μ', w') hmem y hy⟩
  choose U hU_nhds hU_bound using hunif
  let U_pos : Set ((Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → ℝ)) :=
    { p | ∀ i, 0 < p.2 i }
  have hU_pos : U_pos ∈ 𝓝 (μ, w) := by
    have hall : ∀ i : Fin 3, ∀ᶠ p : (Fin 3 → EuclideanSpace ℝ (Fin d)) × (Fin 3 → ℝ) in 𝓝 (μ, w),
        0 < p.2 i := fun i ↦
      ((continuous_apply i).comp continuous_snd).continuousAt.eventually_mem (Ioi_mem_nhds (hw i))
    exact Filter.eventually_all.mpr hall
  let U_all := U_pos ∩ ⋂ x : modes f, U x
  have hU_all : U_all ∈ 𝓝 (μ, w) :=
    Filter.inter_mem hU_pos (Filter.iInter_mem.mpr fun x ↦ hU_nhds x)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_all
  refine ⟨δ, hδ_pos, fun μ' w' hμ' hw' ↦ ?_⟩
  have hdist_mem : (μ', w') ∈ Metric.ball (μ, w) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_pi_lt_iff hδ_pos]; intro i; rw [dist_eq_norm]; exact hμ' i
    · rw [dist_pi_lt_iff hδ_pos]; intro i; rw [Real.dist_eq]; exact hw' i
  have hmem_all := hball hdist_mem
  have hw'_pos : ∀ i, 0 < w' i := hmem_all.1
  have hnear : ∀ x : modes f, ∃ x' ∈ modes (homoscedasticThreeMixture 1 μ' w'),
      x' ∈ Metric.ball x.1 (r x) := by
    intro x
    have hUx := Set.mem_iInter.mp hmem_all.2 x
    obtain ⟨x', hx'_cb, hx'_max⟩ := (isCompact_closedBall x.1 (r x)).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr (hr_pos x).le)
      (continuous_homoscedasticThreeMixture 1 μ' w').continuousOn
    have hx'_ball : x' ∈ Metric.ball x.1 (r x) := by
      rw [Metric.mem_ball]
      refine (Metric.mem_closedBall.mp hx'_cb).lt_of_ne fun h_eq ↦ ?_
      have h_sph : x' ∈ Metric.sphere x.1 (r x) := Metric.mem_sphere.mpr h_eq
      have h1 := (abs_lt.mp (hU_bound x μ' w' hUx x' hx'_cb)).2
      have h2 := hgap_bound x x' h_sph
      have h3 := (abs_lt.mp (hU_bound x μ' w' hUx x.1 (Metric.mem_closedBall_self (hr_pos x).le))).1
      have h4 : homoscedasticThreeMixture 1 μ' w' x.1 ≤ homoscedasticThreeMixture 1 μ' w' x' :=
        hx'_max (Metric.mem_closedBall_self (hr_pos x).le)
      linarith
    have hx'_mode : x' ∈ modes (homoscedasticThreeMixture 1 μ' w') :=
      mem_modes_iff.mpr (hx'_max.isLocalMax
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx'_ball)
          Metric.ball_subset_closedBall))
    exact ⟨x', hx'_mode, hx'_ball⟩
  choose φ hφ_mode hφ_ball using hnear
  refine ⟨hw'_pos, fun x hx ↦ ⟨φ ⟨x, hx⟩, hφ_mode ⟨x, hx⟩,
    (Metric.mem_ball.mp (hφ_ball ⟨x, hx⟩)).trans (hr_lt_ε ⟨x, hx⟩)⟩, ?_⟩
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ if hx : x ∈ modes f then φ ⟨x, hx⟩ else x
  have hψ_maps : MapsTo ψ (modes f) (modes (homoscedasticThreeMixture 1 μ' w')) := by
    intro x hx; simp only [ψ, hx, ↓reduceDIte]; exact hφ_mode ⟨x, hx⟩
  have hψ_inj : InjOn ψ (modes f) := by
    intro x₁ hx₁ x₂ hx₂ h_eq
    by_contra hne
    simp only [ψ, hx₁, hx₂, ↓reduceDIte] at h_eq
    have hd1 : dist (φ ⟨x₁, hx₁⟩) x₁ < r ⟨x₁, hx₁⟩ := Metric.mem_ball.mp (hφ_ball ⟨x₁, hx₁⟩)
    have hd2 : dist (φ ⟨x₂, hx₂⟩) x₂ < r ⟨x₂, hx₂⟩ := Metric.mem_ball.mp (hφ_ball ⟨x₂, hx₂⟩)
    have htri : dist x₁ x₂ ≤ dist (φ ⟨x₁, hx₁⟩) x₁ + dist (φ ⟨x₂, hx₂⟩) x₂ := by
      calc dist x₁ x₂ ≤ dist x₁ (φ ⟨x₁, hx₁⟩) + dist (φ ⟨x₁, hx₁⟩) x₂ :=
            dist_triangle x₁ (φ ⟨x₁, hx₁⟩) x₂
        _ = dist (φ ⟨x₁, hx₁⟩) x₁ + dist (φ ⟨x₂, hx₂⟩) x₂ := by
            rw [dist_comm x₁, h_eq]
    have hs1 : r ⟨x₁, hx₁⟩ < dist x₁ x₂ / 2 := hr_sep ⟨x₁, hx₁⟩ x₂ hx₂ (Ne.symm hne)
    have hs2 : r ⟨x₂, hx₂⟩ < dist x₁ x₂ / 2 := by
      rw [dist_comm]; exact hr_sep ⟨x₂, hx₂⟩ x₁ hx₁ hne
    linarith
  exact Set.ncard_le_ncard_of_injOn ψ hψ_maps hψ_inj
    (finite_modes_homoscedasticThreeMixture_one μ' hw'_pos)

/-! ### 3. Generic Weight Perturbation via Sard's Theorem (Appendix B) -/

private noncomputable def perturbedWeights (w : Fin 3 → ℝ) (c : ℝ × ℝ) : Fin 3 → ℝ :=
  ![w 0 * Real.exp c.1, w 1 * Real.exp c.2, w 2]

private lemma perturbedWeights_zero (w : Fin 3 → ℝ) (c : ℝ × ℝ) :
    perturbedWeights w c 0 = w 0 * Real.exp c.1 := rfl

private lemma perturbedWeights_one (w : Fin 3 → ℝ) (c : ℝ × ℝ) :
    perturbedWeights w c 1 = w 1 * Real.exp c.2 := rfl

private lemma perturbedWeights_two (w : Fin 3 → ℝ) (c : ℝ × ℝ) :
    perturbedWeights w c 2 = w 2 := rfl

private lemma perturbedWeights_pos {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (c : ℝ × ℝ) (i : Fin 3) :
    0 < perturbedWeights w c i := by
  fin_cases i <;> simp only [perturbedWeights, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  · exact mul_pos (hw 0) (Real.exp_pos _)
  · exact mul_pos (hw 1) (Real.exp_pos _)
  · exact hw 2

private lemma continuous_perturbedWeights (w : Fin 3 → ℝ) : Continuous (perturbedWeights w) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp only [perturbedWeights, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> fun_prop

private lemma differentiableOn_simplexGradMap (a : Fin 3 → ℝ) :
    DifferentiableOn ℝ (simplexGradMap a) openSimplex2 := by
  intro q hq
  have hq3 : 0 < 1 - q.1 - q.2 := by linarith [(mem_openSimplex2_iff.mp hq).2.2]
  have hd0 : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ Real.log r.1 - a 0 * r.1) q :=
    ((Real.differentiableAt_log (mem_openSimplex2_iff.mp hq).1.ne').comp q
      differentiableAt_fst).sub (differentiableAt_fst.const_mul (a 0))
  have hd1 : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ Real.log r.2 - a 1 * r.2) q :=
    ((Real.differentiableAt_log (mem_openSimplex2_iff.mp hq).2.1.ne').comp q
      differentiableAt_snd).sub (differentiableAt_snd.const_mul (a 1))
  have hsub : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ 1 - r.1 - r.2) q :=
    ((differentiableAt_const (1 : ℝ)).sub differentiableAt_fst).sub differentiableAt_snd
  have hd2_log : DifferentiableAt ℝ (Real.log ∘ fun r : ℝ × ℝ ↦ 1 - r.1 - r.2) q :=
    (Real.differentiableAt_log hq3.ne').comp q hsub
  have hd2 : DifferentiableAt ℝ
      (fun r : ℝ × ℝ ↦ Real.log (1 - r.1 - r.2) - a 2 * (1 - r.1 - r.2)) q :=
    hd2_log.sub (hsub.const_mul (a 2))
  have hfun : simplexGradMap a = fun r : ℝ × ℝ ↦
      (Real.log r.1 - a 0 * r.1 - (Real.log (1 - r.1 - r.2) - a 2 * (1 - r.1 - r.2)),
       Real.log r.2 - a 1 * r.2 - (Real.log (1 - r.1 - r.2) - a 2 * (1 - r.1 - r.2))) :=
    funext (simplexGradMap_def a)
  rw [hfun]
  exact ((hd0.sub hd2).prodMk (hd1.sub hd2)).differentiableWithinAt

private lemma volume_image_critical_simplexGradMap_eq_zero (a : Fin 3 → ℝ) :
    volume (simplexGradMap a ''
      { q ∈ openSimplex2 | ¬ Function.Surjective (fderiv ℝ (simplexGradMap a) q) }) = 0 := by
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  refine TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin
    (volume : Measure (ℝ × ℝ)) rfl (fun q hq ↦ ?_) (fun _ hq ↦ hq.2)
  exact ((differentiableOn_simplexGradMap a q hq.1).differentiableAt
    (isOpen_openSimplex2.mem_nhds hq.1)).hasFDerivAt.hasFDerivWithinAt

private noncomputable def hessZeroLine (a : Fin 3 → ℝ) (r : Fin 3) (t : ℝ) : ℝ × ℝ :=
  match r with
  | 0 => ((a 0)⁻¹, t)
  | 1 => (t, (a 1)⁻¹)
  | 2 => (t, 1 - (a 2)⁻¹ - t)

private lemma differentiable_hessZeroLine (a : Fin 3 → ℝ) (r : Fin 3) :
    Differentiable ℝ (hessZeroLine a r) := by
  fin_cases r
  · exact (differentiable_const _).prodMk differentiable_id
  · exact differentiable_id.prodMk (differentiable_const _)
  · exact differentiable_id.prodMk
      (((differentiable_const _).sub (differentiable_const _)).sub differentiable_id)

private lemma volume_image_zero_coordHessianDiag_eq_zero (a : Fin 3 → ℝ) (r : Fin 3) :
    volume (simplexGradMap a ''
      { q ∈ openSimplex2 | coordHessianDiag a (simplexChart2 q) r = 0 }) = 0 := by
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let Z := { q ∈ openSimplex2 | coordHessianDiag a (simplexChart2 q) r = 0 }
  let I := hessZeroLine a r ⁻¹' openSimplex2
  have hsub : Z ⊆ hessZeroLine a r '' I := by
    rintro ⟨q1, q2⟩ ⟨hq, hdiag0⟩
    rw [coordHessianDiag_def, sub_eq_zero] at hdiag0
    have hp_pos : 0 < simplexChart2 (q1, q2) r :=
      (simplexChart2_mem_openSimplex3_iff.mpr hq).1 r
    have hp_eq : simplexChart2 (q1, q2) r = (a r)⁻¹ := by
      have hinv := congrArg Inv.inv hdiag0
      simpa using hinv
    fin_cases r
    · simp only [Fin.zero_eta, simplexChart2_zero] at hp_eq
      refine ⟨q2, ?_, ?_⟩
      · change hessZeroLine a 0 q2 ∈ openSimplex2
        dsimp [hessZeroLine]; rwa [← hp_eq]
      · dsimp [hessZeroLine]; exact Prod.ext hp_eq.symm rfl
    · simp only [Fin.mk_one, simplexChart2_one] at hp_eq
      refine ⟨q1, ?_, ?_⟩
      · change hessZeroLine a 1 q1 ∈ openSimplex2
        dsimp [hessZeroLine]; rwa [← hp_eq]
      · dsimp [hessZeroLine]; exact Prod.ext rfl hp_eq.symm
    · simp only [Fin.reduceFinMk, simplexChart2_two] at hp_eq
      have hq2 : 1 - (a 2)⁻¹ - q1 = q2 := by linarith
      refine ⟨q1, ?_, ?_⟩
      · change hessZeroLine a 2 q1 ∈ openSimplex2
        dsimp [hessZeroLine]; rw [hq2]; exact hq
      · dsimp [hessZeroLine]; exact Prod.ext rfl hq2
  have hdiff_comp : DifferentiableOn ℝ (simplexGradMap a ∘ hessZeroLine a r) I :=
    (differentiableOn_simplexGradMap a).comp (differentiable_hessZeroLine a r).differentiableOn
      (Set.mapsTo_preimage _ _)
  have hnull : volume ((simplexGradMap a ∘ hessZeroLine a r) '' I) = 0 :=
    hdiff_comp.addHaar_image_eq_zero_of_finrank_lt_finrank (volume : Measure (ℝ × ℝ)) (by simp)
  refine measure_mono_null ?_ hnull
  rw [Set.image_comp]
  exact Set.image_mono hsub

private lemma volume_barrier_coincidence_eq_zero {a w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    {i j : Fin 3} (hij : i ≠ j) (hai : 0 < a i) (haj : 0 < a j) :
    volume { c : ℝ × ℝ |
      coordBarrier (a i) (perturbedWeights w c i) =
        coordBarrier (a j) (perturbedWeights w c j) } = 0 := by
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hbar_shift : ∀ {r : Fin 3}, 0 < a r → ∀ (x : ℝ),
      coordBarrier (a r) (w r * Real.exp x) = coordBarrier (a r) (w r) - x := by
    intro r har x
    rw [coordBarrier_def, coordBarrier_def, one_div, one_div, Real.log_inv, Real.log_inv,
      show a r * (w r * Real.exp x) = (a r * w r) * Real.exp x by ring,
      Real.log_mul (mul_ne_zero har.ne' (hw r).ne') (Real.exp_ne_zero x), Real.log_exp]
    ring
  let d0 := coordBarrier (a 0) (w 0) - coordBarrier (a 1) (w 1)
  let d1 := coordBarrier (a 0) (w 0) - coordBarrier (a 2) (w 2)
  let d2 := coordBarrier (a 1) (w 1) - coordBarrier (a 2) (w 2)
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hai haj
  · have hsub : { c : ℝ × ℝ |
        coordBarrier (a 0) (perturbedWeights w c 0) =
          coordBarrier (a 1) (perturbedWeights w c 1) } ⊆
        Set.range (fun t : ℝ ↦ (t, t - d0)) := by
      rintro ⟨c1, c2⟩ hc
      rw [Set.mem_ofPred_eq, perturbedWeights_zero, perturbedWeights_one,
        hbar_shift hai c1, hbar_shift haj c2] at hc
      exact ⟨c1, Prod.ext rfl (by dsimp [d0]; linarith)⟩
    exact measure_mono_null hsub
      ((differentiable_id.prodMk
        (differentiable_id.sub_const d0)).addHaar_range_eq_zero_of_finrank_lt_finrank
          (volume : Measure (ℝ × ℝ)) (by simp))
  · have hsub : { c : ℝ × ℝ |
        coordBarrier (a 0) (perturbedWeights w c 0) =
          coordBarrier (a 2) (perturbedWeights w c 2) } ⊆
        Set.range (fun t : ℝ ↦ (d1, t)) := by
      rintro ⟨c1, c2⟩ hc
      rw [Set.mem_ofPred_eq, perturbedWeights_zero, perturbedWeights_two, hbar_shift hai c1] at hc
      exact ⟨c2, Prod.ext (by dsimp [d1]; linarith) rfl⟩
    exact measure_mono_null hsub
      (((differentiable_const d1).prodMk
        differentiable_id).addHaar_range_eq_zero_of_finrank_lt_finrank
          (volume : Measure (ℝ × ℝ)) (by simp))
  · have hsub : { c : ℝ × ℝ |
        coordBarrier (a 1) (perturbedWeights w c 1) =
          coordBarrier (a 0) (perturbedWeights w c 0) } ⊆
        Set.range (fun t : ℝ ↦ (t, t - d0)) := by
      rintro ⟨c1, c2⟩ hc
      rw [Set.mem_ofPred_eq, perturbedWeights_zero, perturbedWeights_one,
        hbar_shift haj c1, hbar_shift hai c2] at hc
      exact ⟨c1, Prod.ext rfl (by dsimp [d0]; linarith)⟩
    exact measure_mono_null hsub
      ((differentiable_id.prodMk
        (differentiable_id.sub_const d0)).addHaar_range_eq_zero_of_finrank_lt_finrank
          (volume : Measure (ℝ × ℝ)) (by simp))
  · have hsub : { c : ℝ × ℝ |
        coordBarrier (a 1) (perturbedWeights w c 1) =
          coordBarrier (a 2) (perturbedWeights w c 2) } ⊆
        Set.range (fun t : ℝ ↦ (t, d2)) := by
      rintro ⟨c1, c2⟩ hc
      rw [Set.mem_ofPred_eq, perturbedWeights_one, perturbedWeights_two, hbar_shift hai c2] at hc
      exact ⟨c1, Prod.ext rfl (by dsimp [d2]; linarith)⟩
    exact measure_mono_null hsub
      ((differentiable_id.prodMk
        (differentiable_const d2)).addHaar_range_eq_zero_of_finrank_lt_finrank
          (volume : Measure (ℝ × ℝ)) (by simp))
  · have hsub : { c : ℝ × ℝ |
        coordBarrier (a 2) (perturbedWeights w c 2) =
          coordBarrier (a 0) (perturbedWeights w c 0) } ⊆
        Set.range (fun t : ℝ ↦ (d1, t)) := by
      rintro ⟨c1, c2⟩ hc
      rw [Set.mem_ofPred_eq, perturbedWeights_zero, perturbedWeights_two, hbar_shift haj c1] at hc
      exact ⟨c2, Prod.ext (by dsimp [d1]; linarith) rfl⟩
    exact measure_mono_null hsub
      (((differentiable_const d1).prodMk
        differentiable_id).addHaar_range_eq_zero_of_finrank_lt_finrank
          (volume : Measure (ℝ × ℝ)) (by simp))
  · have hsub : { c : ℝ × ℝ |
        coordBarrier (a 2) (perturbedWeights w c 2) =
          coordBarrier (a 1) (perturbedWeights w c 1) } ⊆
        Set.range (fun t : ℝ ↦ (t, d2)) := by
      rintro ⟨c1, c2⟩ hc
      rw [Set.mem_ofPred_eq, perturbedWeights_one, perturbedWeights_two, hbar_shift haj c2] at hc
      exact ⟨c1, Prod.ext rfl (by dsimp [d2]; linarith)⟩
    exact measure_mono_null hsub
      ((differentiable_id.prodMk
        (differentiable_const d2)).addHaar_range_eq_zero_of_finrank_lt_finrank
          (volume : Measure (ℝ × ℝ)) (by simp))

/-- **Generic weight perturbation (Appendix B)**: for any
$a, w : \mathrm{Fin}\,3 \to \mathbb{R}$ with $w_i > 0$ and any $\delta > 0$, there exists
$w' : \mathrm{Fin}\,3 \to \mathbb{R}$ with $w'_i > 0$ and $|w'_i - w_i| < \delta$ such that:
1. every constrained-stationary point $p \in \mathcal{P}$ of `separableFreeEnergy a w'` has
   nonsingular constrained Hessian ($h_0 h_1 + h_1 h_2 + h_2 h_0 \ne 0$);
2. every constrained-stationary point $p \in \mathcal{P}$ of `separableFreeEnergy a w'` satisfies
   $h_r(p) \ne 0$ for all $r$; and
3. the coordinate barriers $\eta_i(w')$ of all positive coefficients $a_i > 0$ are pairwise
   distinct. -/
theorem exists_generic_weight_perturbation (a : Fin 3 → ℝ) {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w' : Fin 3 → ℝ, (∀ i, 0 < w' i) ∧ (∀ i, |w' i - w i| < δ) ∧
      (∀ p ∈ openSimplex3, IsSimplexStationary (separableFreeEnergy a w') p →
        coordHessianDiag a p 0 * coordHessianDiag a p 1 +
          coordHessianDiag a p 1 * coordHessianDiag a p 2 +
          coordHessianDiag a p 2 * coordHessianDiag a p 0 ≠ 0) ∧
      (∀ p ∈ openSimplex3, IsSimplexStationary (separableFreeEnergy a w') p →
        ∀ r, coordHessianDiag a p r ≠ 0) ∧
      (∀ i j, i ≠ j → 0 < a i → 0 < a j →
        coordBarrier (a i) (w' i) ≠ coordBarrier (a j) (w' j)) := by
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let c₀ : ℝ × ℝ :=
    (Real.log (w 0) - a 0 / 2 - (Real.log (w 2) - a 2 / 2),
     Real.log (w 1) - a 1 / 2 - (Real.log (w 2) - a 2 / 2))
  let S_crit : Set (ℝ × ℝ) := simplexGradMap a ''
    { q ∈ openSimplex2 | ¬ Function.Surjective (fderiv ℝ (simplexGradMap a) q) }
  let S_hess : Set (ℝ × ℝ) := ⋃ r : Fin 3, simplexGradMap a ''
    { q ∈ openSimplex2 | coordHessianDiag a (simplexChart2 q) r = 0 }
  let E_bar : Set (ℝ × ℝ) := ⋃ (i : Fin 3) (j : Fin 3) (_ : i ≠ j) (_ : 0 < a i) (_ : 0 < a j),
    { c : ℝ × ℝ |
      coordBarrier (a i) (perturbedWeights w c i) =
        coordBarrier (a j) (perturbedWeights w c j) }
  have hS_null : volume (S_crit ∪ S_hess) = 0 := by
    refine measure_union_null (volume_image_critical_simplexGradMap_eq_zero a) ?_
    exact measure_iUnion_null fun r ↦ volume_image_zero_coordHessianDiag_eq_zero a r
  let E_sard : Set (ℝ × ℝ) := (fun c : ℝ × ℝ ↦ c₀ + c) ⁻¹' (S_crit ∪ S_hess)
  have hE_sard_null : volume E_sard = 0 :=
    (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) c₀).measure_preimage_emb
      (MeasurableEquiv.addLeft c₀).measurableEmbedding (S_crit ∪ S_hess) ▸ hS_null
  have hE_bar_null : volume E_bar = 0 := by
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
    refine measure_iUnion_null fun hij ↦ measure_iUnion_null fun hai ↦ ?_
    exact measure_iUnion_null fun haj ↦ volume_barrier_coincidence_eq_zero hw hij hai haj
  have hbad_null : volume (E_sard ∪ E_bar) = 0 := measure_union_null hE_sard_null hE_bar_null
  have hw0 : perturbedWeights w 0 = w := by
    ext i; fin_cases i <;> simp [perturbedWeights]
  have hclose : ∀ᶠ c : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), ∀ i, |perturbedWeights w c i - w i| < δ := by
    rw [Filter.eventually_all]
    intro i
    have hcont : Continuous (fun c : ℝ × ℝ ↦ |perturbedWeights w c i - w i|) :=
      ((continuous_apply i).comp (continuous_perturbedWeights w) |>.sub continuous_const).abs
    exact hcont.continuousAt.eventually_mem (Iio_mem_nhds (by simpa [hw0] using hδ))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hclose
  have hball_pos : 0 < volume (Metric.ball (0 : ℝ × ℝ) r) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr_pos⟩
  have hex_good : (Metric.ball (0 : ℝ × ℝ) r \ (E_sard ∪ E_bar)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hball_pos.ne' (measure_mono_null hemp hbad_null)
  obtain ⟨c, hc_ball, hc_good⟩ := hex_good
  have hc_not_sard : c₀ + c ∉ S_crit ∪ S_hess := fun h ↦ hc_good (Or.inl h)
  have hc_not_bar : c ∉ E_bar := fun h ↦ hc_good (Or.inr h)
  let w' := perturbedWeights w c
  have hw'_pos : ∀ i, 0 < w' i := perturbedWeights_pos hw c
  have hgrad_shift :
      (Real.log (w' 0) - a 0 / 2 - (Real.log (w' 2) - a 2 / 2),
       Real.log (w' 1) - a 1 / 2 - (Real.log (w' 2) - a 2 / 2)) = c₀ + c := by
    dsimp only [w', c₀, Prod.add_def]
    rw [perturbedWeights_zero, perturbedWeights_one, perturbedWeights_two,
      Real.log_mul (hw 0).ne' (Real.exp_ne_zero c.1), Real.log_exp,
      Real.log_mul (hw 1).ne' (Real.exp_ne_zero c.2), Real.log_exp]
    ext <;> dsimp only <;> ring
  have hchart_of_mem : ∀ p ∈ openSimplex3,
      ∃ q ∈ openSimplex2, simplexChart2 q = p := by
    intro p hp
    refine ⟨(p 0, p 1), ?_, ?_⟩
    · have hsum := hp.2; rw [Fin.sum_univ_three] at hsum
      exact ⟨hp.1 0, hp.1 1, by linarith [hp.1 2]⟩
    · have hsum := hp.2; rw [Fin.sum_univ_three] at hsum
      ext i
      fin_cases i <;>
        [rfl; rfl; (simp only [Fin.reduceFinMk, simplexChart2_two]; linarith)]
  refine ⟨w', hw'_pos, hr_sub hc_ball, ?_, ?_, ?_⟩
  · intro p hp hstat
    obtain ⟨q, hq, rfl⟩ := hchart_of_mem p hp
    have hgrad := (isSimplexStationary_separableFreeEnergy_simplexChart2_iff hw'_pos hq).mp hstat
    rw [hgrad_shift] at hgrad
    by_contra hdet0
    have hnsurj : ¬ Function.Surjective (fderiv ℝ (simplexGradMap a) q) := by
      rw [surjective_fderiv_simplexGradMap_iff a hq]; exact not_not.mpr hdet0
    exact hc_not_sard (Or.inl ⟨q, ⟨hq, hnsurj⟩, hgrad⟩)
  · intro p hp hstat r
    obtain ⟨q, hq, rfl⟩ := hchart_of_mem p hp
    have hgrad := (isSimplexStationary_separableFreeEnergy_simplexChart2_iff hw'_pos hq).mp hstat
    rw [hgrad_shift] at hgrad
    intro hr0
    exact hc_not_sard (Or.inr (Set.mem_iUnion.mpr ⟨r, q, ⟨hq, hr0⟩, hgrad⟩))
  · intro i j hij hai haj hbar_eq
    exact hc_not_bar (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
      Set.mem_iUnion.mpr ⟨hij, Set.mem_iUnion.mpr ⟨hai, Set.mem_iUnion.mpr ⟨haj, hbar_eq⟩⟩⟩⟩⟩)

/-! ### 4. Generic Planar Mode Upper Bounds -/

private lemma allLowerSum_ηMin_ne_one_of_diag_ne_zero {a w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) (hpos : ∃ r, 0 < a r)
    (hdiag : ∀ p ∈ openSimplex3, IsSimplexStationary (separableFreeEnergy a w) p →
      ∀ r, coordHessianDiag a p r ≠ 0) :
    allLowerSum a w (ηMin a w hpos) ≠ 1 := by
  intro hsum1
  let η := ηMin a w hpos
  let p : Fin 3 → ℝ := fun r ↦ coordLower (a r) (w r) η
  have hp_mem : p ∈ openSimplex3 := ⟨fun r ↦ coordLower_pos (hw r) η, by
    simpa [p, allLowerSum_def] using hsum1⟩
  have hstat : IsSimplexStationary (separableFreeEnergy a w) p := by
    rw [isSimplexStationary_separableFreeEnergy_iff hw]
    refine ⟨hp_mem, η, fun r ↦ ?_⟩
    rcases lt_or_ge 0 (a r) with har | har
    · exact coordLower_spec_of_pos har (hw r) (ηMin_le hpos har)
    · exact coordLower_spec_of_nonpos har (hw r) η
  obtain ⟨r₀, har₀, hr₀_eq⟩ := exists_eq_ηMin a w hpos
  have hp_r₀ : p r₀ = (a r₀)⁻¹ := by
    dsimp only [p, η]
    rw [← hr₀_eq, coordLower_coordBarrier har₀ (w r₀)]
  have hdiag0 : coordHessianDiag a p r₀ = 0 := by
    rw [coordHessianDiag_def, hp_r₀, inv_inv, sub_self]
  exact hdiag p hp_mem hstat r₀ hdiag0

private lemma mode_branch_classification {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hpos : ∃ r, 0 < vertexCoeff μ r)
    (hnondeg : ∀ p ∈ openSimplex3,
      IsSimplexStationary (separableFreeEnergy (vertexCoeff μ) w) p →
      coordHessianDiag (vertexCoeff μ) p 0 * coordHessianDiag (vertexCoeff μ) p 1 +
        coordHessianDiag (vertexCoeff μ) p 1 * coordHessianDiag (vertexCoeff μ) p 2 +
        coordHessianDiag (vertexCoeff μ) p 2 * coordHessianDiag (vertexCoeff μ) p 0 ≠ 0)
    (hdiag : ∀ p ∈ openSimplex3,
      IsSimplexStationary (separableFreeEnergy (vertexCoeff μ) w) p →
      ∀ r, coordHessianDiag (vertexCoeff μ) p r ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ modes (homoscedasticThreeMixture 1 μ w)) :
    let a := vertexCoeff μ
    let η := ηMin a w hpos
    ∃ tag : Option (Fin 3), ∃ lam : ℝ,
      (∀ r : Fin 3, posteriorProb μ w x r =
        coordBranch (a r) (w r) (tag == some r) lam) ∧
      match tag with
      | none => lam ∈ mZero a w η
      | some i => 0 < a i ∧ lam ∈ mUpper a w i η := by
  intro a η
  let p := posteriorProb μ w x
  have hp : p ∈ openSimplex3 := posteriorProb_mem_openSimplex3 μ hw x
  have hbx : barMu μ p = x := (fderiv_homoscedasticThreeMixture_one_eq_zero_iff μ hw x).mp
    (fderiv_homoscedasticThreeMixture_eq_zero_of_mem_modes 1 μ w hx)
  have hstat_fe : IsSimplexStationary (freeEnergy μ w) p :=
    (isSimplexStationary_freeEnergy_iff μ hw).mpr ⟨hp, congrArg (posteriorProb μ w) hbx⟩
  have hmin_fe : IsLocalMinOn (freeEnergy μ w) openSimplex3 p :=
    (isLocalMinOn_freeEnergy_openSimplex3_iff_isLocalMax μ hw hstat_fe).mpr
      (hbx.symm ▸ mem_modes_iff.mp hx)
  have hstat_sep : IsSimplexStationary (separableFreeEnergy a w) p :=
    (isSimplexStationary_freeEnergy_iff_separableFreeEnergy μ w p).mp hstat_fe
  have hmin_sep : IsLocalMinOn (separableFreeEnergy a w) openSimplex3 p :=
    (isLocalMinOn_freeEnergy_openSimplex3_iff_separableFreeEnergy μ w p).mp hmin_fe
  obtain ⟨_, lam, hlam⟩ := (isSimplexStationary_separableFreeEnergy_iff hw).mp hstat_sep
  have hne0 : ∀ r, coordHessianDiag a p r ≠ 0 := hdiag p hp hstat_sep
  by_cases hall_pos : ∀ r, 0 < coordHessianDiag a p r
  · have hlt_bar : ∀ r, 0 < a r → lam < coordBarrier (a r) (w r) := by
      intro r har
      rcases lt_trichotomy lam (coordBarrier (a r) (w r)) with hlt | rfl | hgt
      · exact hlt
      · exfalso
        have hp_eq := (coord_eq_iff_of_pos_of_eq har (hw r)).mp ⟨hp.1 r, hlam r⟩
        have hh0 : coordHessianDiag a p r = 0 := by
          rw [coordHessianDiag_def, hp_eq, inv_inv, sub_self]
        exact hne0 r hh0
      · exact absurd (hlam r) (not_coord_eq_of_pos_of_gt har (hw r) hgt (hp.1 r))
    obtain ⟨hlow, _, _, _, _⟩ :=
      isLocalMinOn_separableFreeEnergy_of_coordHessianDiag_pos hw hp hlam hall_pos
    have hlam_lt_η : lam < η := by
      obtain ⟨r₀, har₀, hr₀_eq⟩ := exists_eq_ηMin a w hpos
      dsimp only [η]; rw [← hr₀_eq]; exact hlt_bar r₀ har₀
    refine ⟨none, lam, fun r ↦ ?_, ?_⟩
    · change p r = coordBranch (a r) (w r) false lam
      rw [coordBranch_false]
      exact hlow r
    · dsimp only
      rw [mZero_def, Set.mem_ofPred_eq, allLowerSum_def]
      refine ⟨hlam_lt_η, ?_⟩
      simp_rw [← hlow]
      exact hp.2
  · push Not at hall_pos
    obtain ⟨i, hi_le⟩ := hall_pos
    have hi_neg : coordHessianDiag a p i < 0 := hi_le.lt_of_ne (hne0 i)
    have hj_pos : ∀ j, j ≠ i → 0 < coordHessianDiag a p j := by
      intro j hji
      by_contra hj_le; push Not at hj_le
      exact not_isLocalMinOn_separableFreeEnergy_of_two_coordHessianDiag_neg hw hstat_sep
        ⟨i, j, hji.symm, hi_neg, hj_le.lt_of_ne (hne0 j)⟩ hmin_sep
    obtain ⟨hai, hlami, hpi, hj_br, hsl_i, hsl_j⟩ :=
      coordUpper_and_coordLower_of_unique_coordHessianDiag_neg hw hp hlam hi_neg hj_pos
    have hlam_lt_η : lam < η := by
      obtain ⟨r₀, har₀, hr₀_eq⟩ := exists_eq_ηMin a w hpos
      dsimp only [η]; rw [← hr₀_eq]
      by_cases hr₀i : r₀ = i
      · subst hr₀i; exact hlami
      · exact (hj_br r₀ hr₀i).1 har₀
    have hsum1 : upperBranchSum a w i lam = 1 := by
      rw [upperBranchSum_def, lowerComplementSum_def, ← hpi]
      have hcongr : ∑ j ∈ Finset.univ.erase i, coordLower (a j) (w j) lam =
          ∑ j ∈ Finset.univ.erase i, p j :=
        Finset.sum_congr rfl fun j hj ↦ (hj_br j (Finset.mem_erase.mp hj).1).2.symm
      rw [hcongr, Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)]
      exact hp.2
    have hdom_comp : ∀ j ≠ i, 0 < a j → lam < coordBarrier (a j) (w j) :=
      fun j hji haj ↦ (hj_br j hji).1 haj
    have hderiv_eq : deriv (upperBranchSum a w i) lam =
        ∑ r : Fin 3, (coordHessianDiag a p r)⁻¹ := by
      rw [(hasDerivAt_upperBranchSum hai (fun j _ ↦ hw j) hlami hdom_comp).deriv,
        (hasDerivAt_lowerComplementSum (fun j _ ↦ hw j) hdom_comp).deriv, ← hsl_i]
      have hcongr : ∑ j ∈ Finset.univ.erase i, coordSlopeLower (a j) (w j) lam =
          ∑ j ∈ Finset.univ.erase i, (coordHessianDiag a p j)⁻¹ :=
        Finset.sum_congr rfl fun j hj ↦ (hsl_j j (Finset.mem_erase.mp hj).1).symm
      rw [hcongr, Finset.add_sum_erase Finset.univ
        (fun r ↦ (coordHessianDiag a p r)⁻¹) (Finset.mem_univ i)]
    have hsum_inv_ne : ∑ r : Fin 3, (coordHessianDiag a p r)⁻¹ ≠ 0 := by
      intro h0
      have hdet0 : coordHessianDiag a p 0 * coordHessianDiag a p 1 +
          coordHessianDiag a p 1 * coordHessianDiag a p 2 +
          coordHessianDiag a p 2 * coordHessianDiag a p 0 = 0 := by
        rw [Fin.sum_univ_three] at h0
        have h0' := hne0 0; have h1' := hne0 1; have h2' := hne0 2
        field_simp [h0', h1', h2'] at h0
        linarith
      exact hnondeg p hp hstat_sep hdet0
    have hsum_inv_neg : ∑ r : Fin 3, (coordHessianDiag a p r)⁻¹ < 0 := by
      by_contra hge; push Not at hge
      exact not_isLocalMinOn_separableFreeEnergy_of_unique_neg_of_sum_inv_pos hw hstat_sep
        hi_neg hj_pos (hge.lt_of_ne' hsum_inv_ne) hmin_sep
    refine ⟨some i, lam, fun r ↦ ?_, hai, ?_⟩
    · by_cases hri : r = i
      · subst hri
        change p r = coordBranch (a r) (w r) (some r == some r) lam
        simp only [beq_self_eq_true, coordBranch_true, hpi]
      · have hne_beq : (some i == some r) = false := by
          rw [Option.some_beq_some, beq_eq_false_iff_ne]
          exact Ne.symm hri
        change p r = coordBranch (a r) (w r) (some i == some r) lam
        rw [hne_beq, coordBranch_false]
        exact (hj_br r hri).2
    · rw [mUpper_def]
      exact ⟨hlam_lt_η, hsum1, hderiv_eq ▸ hsum_inv_neg⟩

private lemma ncard_modes_le_sum_branch_counts {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hpos : ∃ r, 0 < vertexCoeff μ r)
    (hnondeg : ∀ p ∈ openSimplex3,
      IsSimplexStationary (separableFreeEnergy (vertexCoeff μ) w) p →
      coordHessianDiag (vertexCoeff μ) p 0 * coordHessianDiag (vertexCoeff μ) p 1 +
        coordHessianDiag (vertexCoeff μ) p 1 * coordHessianDiag (vertexCoeff μ) p 2 +
        coordHessianDiag (vertexCoeff μ) p 2 * coordHessianDiag (vertexCoeff μ) p 0 ≠ 0)
    (hdiag : ∀ p ∈ openSimplex3,
      IsSimplexStationary (separableFreeEnergy (vertexCoeff μ) w) p →
      ∀ r, coordHessianDiag (vertexCoeff μ) p r ≠ 0)
    (hfin0 : (mZero (vertexCoeff μ) w (ηMin (vertexCoeff μ) w hpos)).Finite)
    (hfinU : ∀ r, 0 < vertexCoeff μ r →
      (mUpper (vertexCoeff μ) w r (ηMin (vertexCoeff μ) w hpos)).Finite) :
    let a := vertexCoeff μ
    let η := ηMin a w hpos
    (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤
      (mZero a w η).ncard +
        ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < a r), (mUpper a w r η).ncard := by
  classical
  intro a η
  have hcl : ∀ x : modes (homoscedasticThreeMixture 1 μ w),
      ∃ tag : Option (Fin 3), ∃ lam : ℝ,
        (∀ r : Fin 3, posteriorProb μ w x.1 r =
          coordBranch (a r) (w r) (tag == some r) lam) ∧
        match tag with
        | none => lam ∈ mZero a w η
        | some i => 0 < a i ∧ lam ∈ mUpper a w i η :=
    fun x ↦ mode_branch_classification μ hw hpos hnondeg hdiag x.2
  choose tag lam hpost hmem using hcl
  let enc : EuclideanSpace ℝ (Fin d) → Option (Fin 3) × ℝ :=
    fun x ↦ if hx : x ∈ modes (homoscedasticThreeMixture 1 μ w) then
      (tag ⟨x, hx⟩, lam ⟨x, hx⟩) else (none, 0)
  let T : Set (Option (Fin 3) × ℝ) :=
    ({(none : Option (Fin 3))} ×ˢ mZero a w η) ∪
      ⋃ r ∈ Finset.univ.filter (fun r ↦ 0 < a r),
        ({some r} ×ˢ mUpper a w r η)
  have hmaps : MapsTo enc (modes (homoscedasticThreeMixture 1 μ w)) T := by
    intro x hx
    simp only [enc, hx, ↓reduceDIte]
    have hm := hmem ⟨x, hx⟩
    cases htag : tag ⟨x, hx⟩ with
    | none =>
      rw [htag] at hm
      exact Set.mem_union_left _ (Set.mk_mem_prod (Set.mem_singleton none) hm)
    | some i =>
      rw [htag] at hm
      refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨i, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm.1⟩
      · exact Set.mk_mem_prod (Set.mem_singleton (some i)) hm.2
  have hinj : InjOn enc (modes (homoscedasticThreeMixture 1 μ w)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [enc, hx₁, hx₂, ↓reduceDIte, Prod.mk.injEq] at heq
    have hp_eq : posteriorProb μ w x₁ = posteriorProb μ w x₂ := by
      ext r
      rw [hpost ⟨x₁, hx₁⟩ r, hpost ⟨x₂, hx₂⟩ r, heq.1, heq.2]
    have hb1 : barMu μ (posteriorProb μ w x₁) = x₁ :=
      (fderiv_homoscedasticThreeMixture_one_eq_zero_iff μ hw x₁).mp
        (fderiv_homoscedasticThreeMixture_eq_zero_of_mem_modes 1 μ w hx₁)
    have hb2 : barMu μ (posteriorProb μ w x₂) = x₂ :=
      (fderiv_homoscedasticThreeMixture_one_eq_zero_iff μ hw x₂).mp
        (fderiv_homoscedasticThreeMixture_eq_zero_of_mem_modes 1 μ w hx₂)
    rw [← hb1, ← hb2, hp_eq]
  have hT_fin : T.Finite := by
    refine (Set.finite_singleton none |>.prod hfin0).union ?_
    refine (Finset.finite_toSet _).biUnion fun r hr ↦ ?_
    exact (Set.finite_singleton (some r)).prod (hfinU r (Finset.mem_filter.mp hr).2)
  have hT_card : T.ncard ≤ (mZero a w η).ncard +
      ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < a r), (mUpper a w r η).ncard := by
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Set.ncard_prod, Set.ncard_singleton, one_mul]
    · refine (Finset.set_ncard_biUnion_le (Finset.univ.filter (fun r ↦ 0 < a r))
        (fun r ↦ ({some r} ×ˢ mUpper a w r η))).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Set.ncard_prod, Set.ncard_singleton, one_mul]
  exact (Set.ncard_le_ncard_of_injOn enc hmaps hinj hT_fin).trans hT_card

/-- **Generic obtuse mode bound**: for any obtuse mean triangle $\mu$ and generic positive weights
$w$ (no degenerate simplex stationary point, no $h_r = 0$, and distinct positive-coordinate
barriers $\eta_i \ne \eta_j$ for distinct positive coefficients $a_i \ne a_j$), the isotropic
mixture `homoscedasticThreeMixture 1 μ w` has at most $3$ modes. -/
theorem ncard_modes_le_three_of_obtuse_generic {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hobt : IsObtuseTriangle μ)
    (hnondeg : ∀ p ∈ openSimplex3,
      IsSimplexStationary (separableFreeEnergy (vertexCoeff μ) w) p →
      coordHessianDiag (vertexCoeff μ) p 0 * coordHessianDiag (vertexCoeff μ) p 1 +
        coordHessianDiag (vertexCoeff μ) p 1 * coordHessianDiag (vertexCoeff μ) p 2 +
        coordHessianDiag (vertexCoeff μ) p 2 * coordHessianDiag (vertexCoeff μ) p 0 ≠ 0)
    (hdiag : ∀ p ∈ openSimplex3,
      IsSimplexStationary (separableFreeEnergy (vertexCoeff μ) w) p →
      ∀ r, coordHessianDiag (vertexCoeff μ) p r ≠ 0)
    (hgen : ∀ i j, i ≠ j → 0 < vertexCoeff μ i → 0 < vertexCoeff μ j →
      vertexCoeff μ i ≠ vertexCoeff μ j ∧
        coordBarrier (vertexCoeff μ i) (w i) ≠ coordBarrier (vertexCoeff μ j) (w j)) :
    (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤ 3 := by
  obtain ⟨hnc, k, hk_neg⟩ := isObtuseTriangle_iff_vertexCoeff.mp hobt
  have hobt_a : ∃ k, vertexCoeff μ k < 0 ∧ ∀ r ≠ k, 0 < vertexCoeff μ r :=
    ⟨k, hk_neg, fun r hrk ↦ vertexCoeff_pos_of_not_collinear_of_le_zero hnc hk_neg.le hrk⟩
  have hgram : 0 < gramCyclicSum (vertexCoeff μ) := gramCyclicSum_vertexCoeff_pos_iff.mpr hnc
  have hjunc : allLowerSum (vertexCoeff μ) w
      (ηMin (vertexCoeff μ) w (exists_pos_of_obtuse hobt_a)) ≠ 1 :=
    allLowerSum_ηMin_ne_one_of_diag_ne_zero hw (exists_pos_of_obtuse hobt_a) hdiag
  obtain ⟨hfin0, hfinU, hbound⟩ := obtuse_generic_branch_bound hw hgram hobt_a hgen hjunc
  exact (ncard_modes_le_sum_branch_counts μ hw (exists_pos_of_obtuse hobt_a)
    hnondeg hdiag hfin0 hfinU).trans hbound

/-- **Generic acute mode bound**: for any acute mean triangle $\mu$ and generic positive weights
$w$ (no degenerate simplex stationary point, no $h_r = 0$, injective vertex coefficients $a_r$, and
injective coordinate barriers $\eta_r$), the isotropic mixture `homoscedasticThreeMixture 1 μ w`
has at most $4$ modes. -/
theorem ncard_modes_le_four_of_acute_generic {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hacute : IsAcuteTriangle μ)
    (hnondeg : ∀ p ∈ openSimplex3,
      IsSimplexStationary (separableFreeEnergy (vertexCoeff μ) w) p →
      coordHessianDiag (vertexCoeff μ) p 0 * coordHessianDiag (vertexCoeff μ) p 1 +
        coordHessianDiag (vertexCoeff μ) p 1 * coordHessianDiag (vertexCoeff μ) p 2 +
        coordHessianDiag (vertexCoeff μ) p 2 * coordHessianDiag (vertexCoeff μ) p 0 ≠ 0)
    (hdiag : ∀ p ∈ openSimplex3,
      IsSimplexStationary (separableFreeEnergy (vertexCoeff μ) w) p →
      ∀ r, coordHessianDiag (vertexCoeff μ) p r ≠ 0)
    (hinj_a : Function.Injective (vertexCoeff μ))
    (hinj_η : Function.Injective
      (fun r ↦ coordBarrier (vertexCoeff μ r) (w r))) :
    (modes (homoscedasticThreeMixture 1 μ w)).ncard ≤ 4 := by
  have ha : ∀ r, 0 < vertexCoeff μ r := isAcuteTriangle_iff_vertexCoeff.mp hacute
  have hjunc : allLowerSum (vertexCoeff μ) w (ηMin (vertexCoeff μ) w ⟨0, ha 0⟩) ≠ 1 :=
    allLowerSum_ηMin_ne_one_of_diag_ne_zero hw ⟨0, ha 0⟩ hdiag
  obtain ⟨hfin0, hfinU, hbound⟩ := acute_generic_branch_bound hw ha hinj_a hinj_η hjunc
  have hle := ncard_modes_le_sum_branch_counts μ hw ⟨0, ha 0⟩ hnondeg hdiag hfin0
    (fun r _ ↦ hfinU r)
  have hfilt : Finset.univ.filter (fun r : Fin 3 ↦ 0 < vertexCoeff μ r) = Finset.univ :=
    Finset.filter_true_of_mem fun r _ ↦ ha r
  dsimp only at hle
  rw [hfilt] at hle
  exact hle.trans hbound

end Papers.arxiv_2610_15369
