module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Radial measures of
   pseudo-cones", arXiv:2601.06594 (v1), https://arxiv.org/abs/2601.06594. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06594.Variational
public import PaperLib.Geometry.Convex.PseudoCone.Convergence

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Order.LiminfLimsup

/-!
# The Dual Minkowski Problem for Pseudo-Cones with Negative Exponents

Formalization of Lemma 2 and Theorem 2 from Section 4 of Rolf Schneider's
*Radial measures of pseudo-cones* (`arXiv:2601.06594v1`):

- **Uniform origin-distance bounds (Lemma 2)**: for $q < 0$ and a proper cone $C$ with
  nonempty interior in a nontrivial finite-dimensional Euclidean space $E$, there exist positive
  constants $c_1, c_2 > 0$ depending only on $(C, q, E)$ such that every $C$-pseudo-cone $K$
  with $\widetilde{V}_q(K) = 1$ satisfies $c_1 \le \mathrm{dist}(o, K) \le c_2$
  (`exists_pos_bounds_pseudoConeDist_of_dualVolume_eq_one`).
- **Variational functional $\Phi$**: for a nonzero finite Borel measure $\varphi$ on
  $\mathrm{cl}\,\Omega_{C^\circ}$ and $q < 0$, the scale-invariant functional
  $\Phi(f) = -|\varphi|^{-1} \int_{\mathrm{cl}\,\Omega_{C^\circ}} \log f\,\mathrm{d}\varphi +
  q^{-1} \log \widetilde{V}_q([f])$ (`dualMinkowskiFunctional`), its positive homogeneity,
  monotonicity under Wulff closure $f \mapsto \overline{h}_{[f]}$, and attainment of its
  minimum on $C$-pseudo-cones via Blaschke selection and Fatou's lemma
  (`exists_minimizer_dualMinkowskiFunctional`).
- **Existence for the dual Minkowski problem with $q < 0$ (Theorem 2)**: for every $q < 0$ and
  every nonzero finite Borel measure $\varphi$ concentrated on $\mathrm{cl}\,\Omega_{C^\circ}$,
  there exists a $C$-pseudo-cone $K \in ps(C)$ satisfying $\widetilde{C}_q(K, \cdot) = \varphi$
  (`exists_dualCurvatureMeasurePC_eq`).

## Main declarations

- `exists_pos_bounds_pseudoConeDist_of_dualVolume_eq_one`.
- `dualMinkowskiFunctional`, `dualMinkowskiFunctional_def`,
  `dualMinkowskiFunctional_smul_pos`,
  `dualMinkowskiFunctional_absPseudoSupportFun_closedWulffShape_le`,
  `exists_minimizer_dualMinkowskiFunctional`.
- `exists_dualCurvatureMeasurePC_eq`.

## Source correspondence

`Radial.measures.tex` (`arXiv:2601.06594v1`):
- Section 4 (Lemma 2, lines 389–413): `exists_pos_bounds_pseudoConeDist_of_dualVolume_eq_one`.
- Section 4 (Theorem 2 and variational proof, lines 383–385, 417–448):
  `dualMinkowskiFunctional`, `exists_minimizer_dualMinkowskiFunctional`,
  `exists_dualCurvatureMeasurePC_eq`.

## Formalization notes

- At `Radial.measures.tex:431`, the source asserts that pointwise convergence of support
  functions $\overline{h}_{K_i} \to \overline{h}_{K_0}$ holds on $\mathrm{cl}\,\Omega_{C^\circ}$
  under pseudo-cone convergence $K_i \to K_0$, which can fail on $\partial\Omega_{C^\circ}$ in
  dimension $n \ge 3$ (see `ErrataCounterexamples.lean`). Here we establish the upper-limit
  inequality $\limsup_{i \to \infty} \overline{h}_{K_i}(u) \le \overline{h}_{K_0}(u)$ for all
  $u \in \mathrm{cl}\,\Omega_{C^\circ}$ and apply Fatou's lemma to obtain lower semicontinuity
  of $\Phi(\overline{h}_{K_i})$ along the Blaschke-convergent minimizing subsequence.
-/

public section

open Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2601_06594

/-! ### Private geometric, convergence, and measure-theoretic helpers -/

private lemma ne_zero_of_mem_sphere''' {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : u.1 ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma smul_mem_interior_cone''' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma exists_mem_omegaCone_of_nonempty'' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) :
    ∃ v : Metric.sphere (0 : E) 1, v ∈ omegaCone C := by
  obtain ⟨p, hp⟩ := hint
  have hq : ∃ q ∈ interior (C : Set E), q ≠ 0 := by
    by_cases hp0 : p = 0
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
      obtain ⟨w, hw0⟩ := exists_ne (0 : E)
      refine ⟨(r / (2 * ‖w‖)) • w, hball ?_,
        smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).ne' hw0⟩
      rw [Metric.mem_ball, hp0, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).le,
        div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]
      linarith
    · exact ⟨p, hp, hp0⟩
  obtain ⟨q, hq_int, hq0⟩ := hq
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨⟨‖q‖⁻¹ • q, by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']⟩, ?_⟩
  exact smul_mem_interior_cone''' (inv_pos.mpr hq_pos) hq_int

private lemma pseudoRadialFun_pos_of_mem_omegaCone''' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    0 < pseudoRadialFun K v.1 :=
  (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)).1

private lemma pseudoConeDist_le_pseudoRadialFun'' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    pseudoConeDist K ≤ pseudoRadialFun K v.1 := by
  obtain ⟨_, hmem, _⟩ :=
    exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)
  have hnorm := pseudoConeDist_le_norm hmem
  rwa [norm_smul, Real.norm_of_nonneg (pseudoRadialFun_nonneg K v.1),
    norm_eq_of_mem_sphere v, mul_one] at hnorm

private lemma absPseudoSupportFun_le_pseudoConeDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ closure (omegaDualCone C)) :
    absPseudoSupportFun K u.1 ≤ pseudoConeDist K := by
  obtain ⟨y₀, hy₀, hnorm, _⟩ := hK.isPseudoCone.exists_norm_eq_pseudoConeDist
  have huP : u.1 ∈ polarCone C := by
    rw [closure_omegaDualCone_eq hsal] at hu
    exact hu
  have hle : ⟪u.1, y₀⟫ ≤ pseudoSupportFun K u.1 :=
    inner_le_pseudoSupportFun hK.subset huP hy₀
  have habs : |⟪u.1, y₀⟫| ≤ pseudoConeDist K := by
    calc |⟪u.1, y₀⟫| ≤ ‖u.1‖ * ‖y₀‖ := abs_real_inner_le_norm u.1 y₀
      _ = pseudoConeDist K := by rw [norm_eq_of_mem_sphere u, one_mul, hnorm]
  rw [absPseudoSupportFun_def]
  have hneg : -⟪u.1, y₀⟫ ≤ |⟪u.1, y₀⟫| := neg_le_abs _
  linarith

private lemma measurable_piecewise_absPseudoSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) :
    Measurable (fun u : Metric.sphere (0 : E) 1 ↦ by
      classical
      exact if u ∈ closure (omegaDualCone C) then absPseudoSupportFun K u.1 else 0) := by
  classical
  set f₀ : Metric.sphere (0 : E) 1 → ℝ :=
    fun u ↦ if u ∈ closure (omegaDualCone C) then absPseudoSupportFun K u.1 else 0
  have husc_on := upperSemicontinuousOn_absPseudoSupportFun hsal hK
  have husc : UpperSemicontinuous f₀ := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc : c ≤ 0
    · have huniv : f₀ ⁻¹' Set.Ici c = Set.univ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
        dsimp [f₀]
        split_ifs with hu
        · have huP : u.1 ∈ polarCone C := by
            rw [closure_omegaDualCone_eq hsal] at hu
            exact hu
          exact hc.trans (absPseudoSupportFun_nonneg hK.subset huP)
        · exact hc
      rw [huniv]
      exact isClosed_univ
    · push Not at hc
      have hsub : f₀ ⁻¹' Set.Ici c =
          {u ∈ closure (omegaDualCone C) | c ≤ absPseudoSupportFun K u.1} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
        dsimp [f₀]
        split_ifs with hu
        · exact ⟨fun h ↦ ⟨hu, h⟩, fun ⟨_, h⟩ ↦ h⟩
        · exact ⟨fun h ↦ False.elim (by linarith), fun ⟨h, _⟩ ↦ False.elim (hu h)⟩
      rw [hsub]
      have hopen_sub : IsOpen ((↑) ⁻¹' {u : Metric.sphere (0 : E) 1 |
          absPseudoSupportFun K u.1 < c} : Set (closure (omegaDualCone C))) := by
        rw [isOpen_iff_mem_nhds]
        rintro ⟨u, hu⟩ hlt
        obtain ⟨U, hU_nhds, hU_sub⟩ :=
          mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (husc_on u hu c hlt)
        refine Filter.mem_of_superset
          (continuous_subtype_val.continuousAt.preimage_mem_nhds hU_nhds) ?_
        rintro ⟨x, hx⟩ hxU
        exact hU_sub ⟨hxU, hx⟩
      have hclosed_sub : IsClosed ((↑) ⁻¹' {u : Metric.sphere (0 : E) 1 |
          c ≤ absPseudoSupportFun K u.1} : Set (closure (omegaDualCone C))) := by
        have hcompl : ((↑) ⁻¹' {u : Metric.sphere (0 : E) 1 |
            c ≤ absPseudoSupportFun K u.1} : Set (closure (omegaDualCone C))) =
            (((↑) ⁻¹' {u : Metric.sphere (0 : E) 1 |
              absPseudoSupportFun K u.1 < c} : Set (closure (omegaDualCone C))))ᶜ := by
          ext ⟨u, hu⟩
          simp [not_lt]
        rw [hcompl]
        exact hopen_sub.isClosed_compl
      have himg :=
        (IsClosed.isClosedEmbedding_subtypeVal isClosed_closure).isClosedMap _ hclosed_sub
      have himg_eq : ((↑) '' ((↑) ⁻¹' {u : Metric.sphere (0 : E) 1 |
          c ≤ absPseudoSupportFun K u.1} : Set (closure (omegaDualCone C)))) =
          {u ∈ closure (omegaDualCone C) | c ≤ absPseudoSupportFun K u.1} := by
        ext u
        constructor
        · rintro ⟨⟨x, hx⟩, hxu, rfl⟩
          exact ⟨hx, hxu⟩
        · intro ⟨hu1, hu2⟩
          exact ⟨⟨u, hu1⟩, hu2, rfl⟩
      rwa [himg_eq] at himg
  exact husc.measurable

private lemma exists_seq_tendsto_of_tendstoPseudoCone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {w : E} (hw : -w ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E} (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C w Kseq K₀) {y : E} (hy : y ∈ K₀) :
    ∃ yseq : ℕ → E, (∀ k, yseq k ∈ Kseq k) ∧ Tendsto yseq atTop (nhds y) := by
  obtain ⟨t₀, ht₀, hseq_ne, _, hcap_lim⟩ := (tendstoPseudoCone_iff).mp hlim
  set t : ℝ := max t₀ (⟪y, w⟫ + 1)
  have ht₀_le : t₀ ≤ t := le_max_left _ _
  have hy_cap : y ∈ K₀ ∩ coneCap C w t :=
    ⟨hy, hK₀.subset hy, by linarith [le_max_right t₀ (⟪y, w⟫ + 1)]⟩
  have hbdd : Bornology.IsBounded (coneCap C w t) := (isCompact_coneCap hw t).isBounded
  have hfin : ∀ k, hausdorffEDist (Kseq k ∩ coneCap C w t) (K₀ ∩ coneCap C w t) ≠ ⊤ := fun k ↦
    hausdorffEDist_ne_top_of_nonempty_of_bounded
      ((hseq_ne k).mono (Set.inter_subset_inter_right _ (coneCap_mono C w ht₀_le)))
      ⟨y, hy_cap⟩ (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right)
  have hex : ∀ k, ∃ z ∈ Kseq k ∩ coneCap C w t,
      dist z y < hausdorffDist (Kseq k ∩ coneCap C w t) (K₀ ∩ coneCap C w t) +
        ((k : ℝ) + 1)⁻¹ := fun k ↦
    exists_dist_lt_of_hausdorffDist_lt' hy_cap (lt_add_of_pos_right _ (by positivity)) (hfin k)
  choose yseq hyseq_mem hyseq_dist using hex
  refine ⟨yseq, fun k ↦ (hyseq_mem k).1, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hyseq_dist k).le) ?_
  have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using (hcap_lim t ht₀_le).add h2

private lemma limsup_absPseudoSupportFun_le_of_tendstoPseudoCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {w : E}
    (hw : -w ∈ interior (polarCone C : Set E)) {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ k, IsCPseudoCone C (Kseq k)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C w Kseq K₀) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ closure (omegaDualCone C)) :
    Filter.limsup (fun k ↦ absPseudoSupportFun (Kseq k) u.1) atTop ≤
      absPseudoSupportFun K₀ u.1 := by
  have huP : u.1 ∈ polarCone C := by
    rw [closure_omegaDualCone_eq hsal] at hu
    exact hu
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ absPseudoSupportFun (Kseq k) u.1) :=
    isCoboundedUnder_le_of_le atTop fun k ↦ absPseudoSupportFun_nonneg (hKseq k).subset huP
  have hle_y : ∀ y ∈ K₀,
      Filter.limsup (fun k ↦ absPseudoSupportFun (Kseq k) u.1) atTop ≤ -⟪u.1, y⟫ := by
    intro y hy
    obtain ⟨yseq, hyseq_mem, hyseq_lim⟩ :=
      exists_seq_tendsto_of_tendstoPseudoCone hw hK₀ hlim hy
    have hbdd_y : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ -⟪u.1, yseq k⟫) :=
      (((continuous_const.inner continuous_id).neg.continuousAt.tendsto.comp
        hyseq_lim).isBoundedUnder_le)
    have hpt : ∀ k, absPseudoSupportFun (Kseq k) u.1 ≤ -⟪u.1, yseq k⟫ := fun k ↦ by
      rw [absPseudoSupportFun_def]
      exact neg_le_neg (inner_le_pseudoSupportFun (hKseq k).subset huP (hyseq_mem k))
    have h1 := limsup_le_limsup (Eventually.of_forall hpt) hcobdd hbdd_y
    have h2 : Filter.limsup (fun k ↦ -⟪u.1, yseq k⟫) atTop = -⟪u.1, y⟫ :=
      (((continuous_const.inner continuous_id).neg.continuousAt.tendsto.comp
        hyseq_lim).limsup_eq)
    rwa [h2] at h1
  rw [absPseudoSupportFun_def, pseudoSupportFun_def]
  have hne_im : ((fun y : E ↦ ⟪u.1, y⟫) '' K₀).Nonempty := hK₀.nonempty.image _
  have hbdd_im : BddAbove ((fun y : E ↦ ⟪u.1, y⟫) '' K₀) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mem_polarCone.mp huP y (hK₀.subset hy)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hgt⟩ :=
    exists_lt_of_lt_csSup hne_im (sub_lt_self (sSup ((fun y : E ↦ ⟪u.1, y⟫) '' K₀)) hε)
  linarith [hle_y y hy]

private lemma tendsto_pseudoRadialFun_of_tendstoPseudoCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {w : E}
    (hw : -w ∈ interior (polarCone C : Set E)) {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ k, IsCPseudoCone C (Kseq k)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C w Kseq K₀) {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C) :
    Tendsto (fun k ↦ pseudoRadialFun (Kseq k) v.1)
      atTop (nhds (pseudoRadialFun K₀ v.1)) := by
  set r₀ : ℝ := pseudoRadialFun K₀ v.1
  have hr₀_pos : 0 < r₀ := pseudoRadialFun_pos_of_mem_omegaCone''' hK₀ hv
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hupper : ∀ᶠ k in atTop, pseudoRadialFun (Kseq k) v.1 < r₀ + ε := by
    have hr₀_mem : r₀ • v.1 ∈ K₀ :=
      (exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone (omegaCone_subset_omegaConeSet hK₀ hv)).2.1
    obtain ⟨xseq, hxseq_mem, hxseq_lim⟩ :=
      exists_seq_tendsto_of_tendstoPseudoCone hw hK₀ hlim hr₀_mem
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hv)
    set ε' : ℝ := ε / 2
    have hε'_pos : 0 < ε' := half_pos hε
    filter_upwards [(Metric.tendsto_nhds.mp hxseq_lim) (ε' * δ) (mul_pos hε'_pos hδ_pos)] with k hk
    have hdiff_ball : v.1 + ε'⁻¹ • (r₀ • v.1 - xseq k) ∈ Metric.ball v.1 δ := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hε'_pos.le)]
      have hdist : ‖r₀ • v.1 - xseq k‖ < ε' * δ := by
        simpa [dist_eq_norm, norm_sub_rev] using hk
      calc ε'⁻¹ * ‖r₀ • v.1 - xseq k‖ < ε'⁻¹ * (ε' * δ) :=
            mul_lt_mul_of_pos_left hdist (inv_pos.mpr hε'_pos)
        _ = δ := inv_mul_cancel_left₀ hε'_pos.ne' δ
    have hcone_mem : (r₀ + ε') • v.1 - xseq k ∈ (C : Set E) := by
      have h1 : ε' • (v.1 + ε'⁻¹ • (r₀ • v.1 - xseq k)) ∈ (C : Set E) :=
        C.smul_mem (interior_subset (hball hdiff_ball)) hε'_pos.le
      have heq : ε' • (v.1 + ε'⁻¹ • (r₀ • v.1 - xseq k)) = (r₀ + ε') • v.1 - xseq k := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hε'_pos.ne', one_smul, add_smul]
        abel
      rwa [heq] at h1
    have hmem_k : (r₀ + ε') • v.1 ∈ Kseq k := by
      have heq : xseq k + ((r₀ + ε') • v.1 - xseq k) = (r₀ + ε') • v.1 := add_sub_cancel _ _
      rw [← heq]
      exact (hKseq k).add_mem_of_mem_cone (hxseq_mem k) hcone_mem
    have hle := (smul_mem_iff_pseudoRadialFun_le (hKseq k).isPseudoCone
      (omegaCone_subset_omegaConeSet (hKseq k) hv) (by positivity)).mp hmem_k
    dsimp [ε'] at hle
    linarith
  have hlower : ∀ᶠ k in atTop, r₀ - ε < pseudoRadialFun (Kseq k) v.1 := by
    by_cases hr₁_nonpos : r₀ - ε ≤ 0
    · refine Eventually.of_forall fun k ↦ ?_
      linarith [pseudoRadialFun_pos_of_mem_omegaCone''' (hKseq k) hv]
    · push Not at hr₁_nonpos
      set r₁ : ℝ := r₀ - ε / 2
      have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
      obtain ⟨t₀, ht₀, _, hne₀, hcap_lim⟩ := (tendstoPseudoCone_iff).mp hlim
      set t : ℝ := max t₀ (⟪r₁ • v.1, w⟫ + 1)
      have ht₀_le : t₀ ≤ t := le_max_left _ _
      have hr₁_notMem : r₁ • v.1 ∉ K₀ ∩ coneCap C w t := by
        rintro ⟨hr₁K₀, _⟩
        have hle := (smul_mem_iff_pseudoRadialFun_le hK₀.isPseudoCone
          (omegaCone_subset_omegaConeSet hK₀ hv) hr₁_pos).mp hr₁K₀
        dsimp [r₀, r₁] at hle
        linarith
      have hcl_cap : IsClosed (K₀ ∩ coneCap C w t) :=
        hK₀.isClosed.inter (isClosed_coneCap C w t)
      have hinf_pos : 0 < Metric.infDist (r₁ • v.1) (K₀ ∩ coneCap C w t) :=
        (hcl_cap.notMem_iff_infDist_pos
          (hne₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C w ht₀_le)))).mp hr₁_notMem
      set δ : ℝ := Metric.infDist (r₁ • v.1) (K₀ ∩ coneCap C w t)
      have hbdd : Bornology.IsBounded (coneCap C w t) := (isCompact_coneCap hw t).isBounded
      filter_upwards [(Metric.tendsto_nhds.mp (hcap_lim t ht₀_le)) δ hinf_pos] with k hk
      by_contra hle_r₁
      push Not at hle_r₁
      have hmem_k : r₁ • v.1 ∈ Kseq k ∩ coneCap C w t := by
        refine ⟨(smul_mem_iff_pseudoRadialFun_le (hKseq k).isPseudoCone
          (omegaCone_subset_omegaConeSet (hKseq k) hv) hr₁_pos).mpr (by dsimp [r₁]; linarith),
          C.smul_mem (interior_subset hv) hr₁_pos.le,
          by linarith [le_max_right t₀ (⟪r₁ • v.1, w⟫ + 1)]⟩
      have hfin : hausdorffEDist (Kseq k ∩ coneCap C w t) (K₀ ∩ coneCap C w t) ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨r₁ • v.1, hmem_k⟩
          (hne₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C w ht₀_le)))
          (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right)
      have hd_lt : hausdorffDist (Kseq k ∩ coneCap C w t) (K₀ ∩ coneCap C w t) < δ := by
        simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hk
      obtain ⟨z, hz_cap, hdist_z⟩ := exists_dist_lt_of_hausdorffDist_lt hmem_k hd_lt hfin
      have hinf_le : δ ≤ dist (r₁ • v.1) z := Metric.infDist_le_dist_of_mem hz_cap
      linarith
  filter_upwards [hupper, hlower] with k hk1 hk2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma measure_eq_of_forall_continuous_integral_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : Metric.sphere (0 : E) 1 → ℝ, Continuous g → ∫ u, g u ∂μ = ∫ u, g u ∂ν) :
    μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  exact h f f.continuous

/-! ### Section 1: Lemma 2 — Uniform origin-distance bounds -/

section OriginDistanceBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Lemma 2** (`Radial.measures.tex`): let $q < 0$ and let $C$ be a proper cone with
nonempty interior in a nontrivial finite-dimensional Euclidean space $E$. There exist positive
constants $c_1, c_2 > 0$, depending only on $(C, q, E)$, such that every $C$-pseudo-cone $K$
with $\widetilde{V}_q(K) = 1$ satisfies $c_1 \le b(K) \le c_2$, where $b(K) = \mathrm{dist}(o, K)$.
-/
theorem exists_pos_bounds_pseudoConeDist_of_dualVolume_eq_one [Nontrivial E]
    {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty)
    {q : ℝ} (hq : q < 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {K : Set E}, IsCPseudoCone C K → dualVolume q C K = 1 →
        c₁ ≤ pseudoConeDist K ∧ pseudoConeDist K ≤ c₂ := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hσ_pos : 0 < sphericalDomainMeasure C Set.univ := sphericalDomainMeasure_univ_pos hint
  have hσ_lt_top : sphericalDomainMeasure C Set.univ < ⊤ :=
    measure_lt_top (sphericalDomainMeasure C) Set.univ
  set σ : ℝ := (sphericalDomainMeasure C Set.univ).toReal
  have hσ_real_pos : 0 < σ := ENNReal.toReal_pos hσ_pos.ne' hσ_lt_top.ne
  set c₂ : ℝ := ((Module.finrank ℝ E : ℝ) / σ) ^ q⁻¹
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (div_pos hn_pos hσ_real_pos) _
  set a : ℝ := ((2 * (Module.finrank ℝ E : ℝ)) / σ) ^ q⁻¹
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos (by positivity) hσ_real_pos) _
  have ha_pow : a ^ q = (2 * (Module.finrank ℝ E : ℝ)) / σ := by
    dsimp [a]
    rw [← Real.rpow_mul (div_nonneg (by positivity) hσ_real_pos.le),
      inv_mul_cancel₀ hq.ne, Real.rpow_one]
  let U : ℕ → Set (Metric.sphere (0 : E) 1) := fun k ↦
    omegaCone C ∩ ⋂ x ∈ (C : Set E) ∩ Metric.ball (0 : E) (((k : ℝ) + 1)⁻¹),
      {v : Metric.sphere (0 : E) 1 | a • v.1 - x ∈ (C : Set E)}
  have hU_meas : ∀ k, MeasurableSet (U k) := fun k ↦ by
    refine (isOpen_omegaCone C).measurableSet.inter ?_
    have hclosed : IsClosed (⋂ x ∈ (C : Set E) ∩ Metric.ball (0 : E) (((k : ℝ) + 1)⁻¹),
        {v : Metric.sphere (0 : E) 1 | a • v.1 - x ∈ (C : Set E)}) :=
      isClosed_biInter fun x _ ↦ C.isClosed.preimage
        ((continuous_const.smul continuous_subtype_val).sub continuous_const)
    exact hclosed.measurableSet
  have hU_mono : Monotone U := by
    intro k m hkm v hv
    refine ⟨hv.1, Set.mem_iInter₂.mpr fun x hx ↦ Set.mem_iInter₂.mp hv.2 x ⟨hx.1, ?_⟩⟩
    have hle : ((m : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
    exact Metric.ball_subset_ball hle hx.2
  have hU_union : (⋃ k : ℕ, U k) = omegaCone C := by
    refine subset_antisymm (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) fun v hv ↦ ?_
    have hav_int : a • v.1 ∈ interior (C : Set E) := smul_mem_interior_cone''' ha_pos hv
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hav_int)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    refine Set.mem_iUnion.mpr ⟨k, hv, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
    have hx_norm : ‖x‖ < ((k : ℝ) + 1)⁻¹ := by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2
    have hmem_ball : a • v.1 - x ∈ Metric.ball (a • v.1) r := by
      rw [Metric.mem_ball, dist_self_sub_left]
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ := one_div _
      linarith
    exact interior_subset (s := (C : Set E)) (hball hmem_ball)
  have hU_tendsto :
      Tendsto (fun k ↦ (sphericalDomainMeasure C (U k)).toReal) atTop (nhds σ) := by
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop (μ := sphericalDomainMeasure C) hU_mono
    rw [hU_union] at h1
    have huniv : sphericalDomainMeasure C Set.univ = sphericalDomainMeasure C (omegaCone C) := by
      rw [sphericalDomainMeasure_def, Measure.restrict_apply_self, Measure.restrict_apply_univ]
    rw [← huniv] at h1
    exact (ENNReal.continuousAt_toReal hσ_lt_top.ne).tendsto.comp h1
  have hlim_gt : 1 < (Module.finrank ℝ E : ℝ)⁻¹ * (a ^ q * σ) := by
    rw [ha_pow]
    have hval : (Module.finrank ℝ E : ℝ)⁻¹ * ((2 * (Module.finrank ℝ E : ℝ)) / σ * σ) = 2 := by
      field_simp [hn_pos.ne', hσ_real_pos.ne']
    linarith
  have hcont_mul :
      Tendsto (fun k ↦ (Module.finrank ℝ E : ℝ)⁻¹ *
        (a ^ q * (sphericalDomainMeasure C (U k)).toReal))
        atTop (nhds ((Module.finrank ℝ E : ℝ)⁻¹ * (a ^ q * σ))) :=
    (hU_tendsto.const_mul (a ^ q)).const_mul _
  obtain ⟨k₀, hk₀⟩ := ((Metric.tendsto_nhds.mp hcont_mul)
    (((Module.finrank ℝ E : ℝ)⁻¹ * (a ^ q * σ) - 1) / 2) (by linarith)).exists
  have hk₀_gt : 1 < (Module.finrank ℝ E : ℝ)⁻¹ *
      (a ^ q * (sphericalDomainMeasure C (U k₀)).toReal) := by
    have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hk₀)).1
    linarith
  set c₁ : ℝ := ((k₀ : ℝ) + 1)⁻¹
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun {K} hK hVK ↦ ⟨?_, ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨x₀, hx₀K, hx₀_norm, _⟩ := hK.isPseudoCone.exists_norm_eq_pseudoConeDist
    have hx₀_ball : x₀ ∈ (C : Set E) ∩ Metric.ball (0 : E) c₁ :=
      ⟨hK.subset hx₀K, by rw [Metric.mem_ball, dist_zero_right, hx₀_norm]; exact hlt⟩
    have hU_sub : U k₀ ⊆ omegaCone C := Set.inter_subset_left
    have hrad_le : ∀ v ∈ U k₀, pseudoRadialFun K v.1 ≤ a := by
      intro v hv
      have hcone_mem : a • v.1 - x₀ ∈ (C : Set E) :=
        Set.mem_iInter₂.mp hv.2 x₀ hx₀_ball
      have hmemK : a • v.1 ∈ K := by
        have heq : x₀ + (a • v.1 - x₀) = a • v.1 := add_sub_cancel _ _
        rw [← heq]
        exact hK.add_mem_of_mem_cone hx₀K hcone_mem
      exact (smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone
        (omegaCone_subset_omegaConeSet hK hv.1) ha_pos).mp hmemK
    have hdist_pos : 0 < pseudoConeDist K := hK.isPseudoCone.pseudoConeDist_pos
    have hinteg_omega :
        IntegrableOn (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1 ^ q)
          (omegaCone C) (volume : Measure E).toSphere :=
      integrableOn_comp_pseudoRadialFun_omegaCone (G := fun x : ℝ ↦ x ^ q)
        (measurable_id.pow_const q) hK (M := pseudoConeDist K ^ q) fun x hx ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (hdist_pos.le.trans hx) q)]
          exact Real.rpow_le_rpow_of_nonpos hdist_pos hx hq.le
    have hint_ge :
        a ^ q * (sphericalDomainMeasure C (U k₀)).toReal ≤
          ∫ v in omegaCone C, pseudoRadialFun K v.1 ^ q ∂(volume : Measure E).toSphere := by
      have h1 : ∫ v in U k₀, a ^ q ∂(volume : Measure E).toSphere ≤
          ∫ v in U k₀, pseudoRadialFun K v.1 ^ q ∂(volume : Measure E).toSphere := by
        refine setIntegral_mono_on (integrableOn_const (hs := by
            have hsub_m := measure_mono hU_sub (μ := (volume : Measure E).toSphere)
            have htop := hσ_lt_top
            rw [sphericalDomainMeasure_def, Measure.restrict_apply_univ] at htop
            exact (hsub_m.trans_lt htop).ne))
          (hinteg_omega.mono_set hU_sub) (hU_meas k₀) fun v hv ↦ ?_
        exact Real.rpow_le_rpow_of_nonpos
          (pseudoRadialFun_pos_of_mem_omegaCone''' hK hv.1) (hrad_le v hv) hq.le
      have h2 : ∫ v in U k₀, pseudoRadialFun K v.1 ^ q ∂(volume : Measure E).toSphere ≤
          ∫ v in omegaCone C, pseudoRadialFun K v.1 ^ q ∂(volume : Measure E).toSphere := by
        refine setIntegral_mono_set hinteg_omega ?_ hU_sub.eventuallySubset
        exact ae_of_all _ fun v ↦ Real.rpow_nonneg (pseudoRadialFun_nonneg K v.1) q
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h1
      rw [sphericalDomainMeasure_def, Measure.restrict_apply (hU_meas k₀),
        Set.inter_eq_left.mpr hU_sub]
      exact h1.trans h2
    have hV_ge := mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hn_pos.le)
    rw [← dualVolume_def, hVK] at hV_ge
    linarith
  · set b : ℝ := pseudoConeDist K
    have hb_pos : 0 < b := hK.isPseudoCone.pseudoConeDist_pos
    have hdist_pos : 0 < pseudoConeDist K := hb_pos
    have hinteg_omega :
        IntegrableOn (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1 ^ q)
          (omegaCone C) (volume : Measure E).toSphere :=
      integrableOn_comp_pseudoRadialFun_omegaCone (G := fun x : ℝ ↦ x ^ q)
        (measurable_id.pow_const q) hK (M := pseudoConeDist K ^ q) fun x hx ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (hdist_pos.le.trans hx) q)]
          exact Real.rpow_le_rpow_of_nonpos hdist_pos hx hq.le
    have hint_le :
        ∫ v in omegaCone C, pseudoRadialFun K v.1 ^ q ∂(volume : Measure E).toSphere ≤
          b ^ q * σ := by
      have h1 : ∫ v in omegaCone C, pseudoRadialFun K v.1 ^ q ∂(volume : Measure E).toSphere ≤
          ∫ v in omegaCone C, b ^ q ∂(volume : Measure E).toSphere := by
        refine setIntegral_mono_on hinteg_omega
          (integrableOn_const (hs := by
            have h := hσ_lt_top.ne
            rw [sphericalDomainMeasure_def, Measure.restrict_apply_univ] at h
            exact h))
          (isOpen_omegaCone C).measurableSet fun v hv ↦ ?_
        exact Real.rpow_le_rpow_of_nonpos hb_pos (pseudoConeDist_le_pseudoRadialFun'' hK hv) hq.le
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h1
      simpa [σ, sphericalDomainMeasure_def, Measure.restrict_apply_univ] using h1
    have hV_le := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hn_pos.le)
    rw [← dualVolume_def, hVK] at hV_le
    have hbq_ge : (Module.finrank ℝ E : ℝ) / σ ≤ b ^ q := by
      rw [div_le_iff₀ hσ_real_pos]
      have h1 := mul_le_mul_of_nonneg_left hV_le hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_one] at h1
      linarith
    have hrpow :=
      Real.rpow_le_rpow_of_nonpos (div_pos hn_pos hσ_real_pos) hbq_ge (inv_nonpos.mpr hq.le)
    rw [← Real.rpow_mul hb_pos.le, mul_inv_cancel₀ hq.ne, Real.rpow_one] at hrpow
    exact hrpow

end OriginDistanceBounds

/-! ### Section 2: The dual Minkowski variational functional $\Phi$ -/

section VariationalFunctional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The variational functional
$\Phi(f) = -|\varphi|^{-1} \int_{\mathrm{cl}\,\Omega_{C^\circ}} \log f(u)\,\varphi(\mathrm{d}u) +
q^{-1} \log \widetilde{V}_q([f]) \in (-\infty, \infty]$
for $f : \mathrm{cl}\,\Omega_{C^\circ} \to [0, \infty)$ not identically zero. When $f = 0$ on a
set of positive $\varphi$-measure or $\log f$ is not $\varphi$-integrable, $\Phi(f) = \top$. -/
noncomputable def dualMinkowskiFunctional [FiniteDimensional ℝ E] [MeasureSpace E]
    (q : ℝ) (C : ProperCone ℝ E) (φ : Measure (Metric.sphere (0 : E) 1))
    (f : Metric.sphere (0 : E) 1 → ℝ) : EReal := by
  classical
  exact if (∀ᵐ u ∂φ, 0 < f u) ∧ Integrable (fun u ↦ Real.log (f u)) φ then
    (-(φ.real Set.univ)⁻¹ * ∫ u, Real.log (f u) ∂φ +
      q⁻¹ * Real.log (dualVolume q C (closedWulffShape C f)) : ℝ)
  else
    ⊤

/-- Definitional unfolding of `dualMinkowskiFunctional`. -/
theorem dualMinkowskiFunctional_def [FiniteDimensional ℝ E] [MeasureSpace E]
    (q : ℝ) (C : ProperCone ℝ E) (φ : Measure (Metric.sphere (0 : E) 1))
    (f : Metric.sphere (0 : E) 1 → ℝ) :
    dualMinkowskiFunctional q C φ f = by
      classical
      exact if (∀ᵐ u ∂φ, 0 < f u) ∧ Integrable (fun u ↦ Real.log (f u)) φ then
        (-(φ.real Set.univ)⁻¹ * ∫ u, Real.log (f u) ∂φ +
          q⁻¹ * Real.log (dualVolume q C (closedWulffShape C f)) : ℝ)
      else
        ⊤ := by
  unfold dualMinkowskiFunctional
  congr

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- Scale invariance $\Phi(\lambda f) = \Phi(f)$ for $\lambda > 0$ whenever $[f]$ is a
$C$-pseudo-cone. -/
theorem dualMinkowskiFunctional_smul_pos [Nontrivial E] {q : ℝ} (hq : q < 0)
    {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty)
    {φ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure φ] (hφ_ne : φ ≠ 0)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hW : IsCPseudoCone C (closedWulffShape C f))
    {c : ℝ} (hc : 0 < c) :
    dualMinkowskiFunctional q C φ (c • f) = dualMinkowskiFunctional q C φ f := by
  have hφ_pos : 0 < φ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hφ_ne) (measure_lt_top φ Set.univ).ne
  have hae_iff : (∀ᵐ u ∂φ, 0 < (c • f) u) ↔ ∀ᵐ u ∂φ, 0 < f u :=
    eventually_congr (Eventually.of_forall fun u ↦ by simp [mul_pos_iff_of_pos_left hc])
  rw [dualMinkowskiFunctional_def, dualMinkowskiFunctional_def]
  split_ifs with h1 h2 h2
  · obtain ⟨hae_c, hint_cf⟩ := h1
    obtain ⟨hae, hint_f⟩ := h2
    have hlog_ae :
        (fun u ↦ Real.log ((c • f) u)) =ᵐ[φ] fun u ↦ Real.log c + Real.log (f u) :=
      hae.mono fun u hu ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact Real.log_mul hc.ne' hu.ne'
    congr 1
    have hint_eq :
        ∫ u, Real.log ((c • f) u) ∂φ = φ.real Set.univ * Real.log c + ∫ u, Real.log (f u) ∂φ := by
      rw [integral_congr_ae hlog_ae, integral_add (integrable_const _) hint_f,
        integral_const, smul_eq_mul]
    have hV_pos : 0 < dualVolume q C (closedWulffShape C f) := dualVolume_pos hq.le hint hW
    have hvol_eq :
        Real.log (dualVolume q C (closedWulffShape C (c • f))) =
          q * Real.log c + Real.log (dualVolume q C (closedWulffShape C f)) := by
      rw [closedWulffShape_smul_pos C f hc, dualVolume_smul_pos q C _ hc,
        Real.log_mul (Real.rpow_pos_of_pos hc q).ne' hV_pos.ne', Real.log_rpow hc]
    rw [hint_eq, hvol_eq]
    field_simp [hφ_pos.ne', hq.ne]
    ring
  · exfalso
    apply h2
    obtain ⟨hae_c, hint_cf⟩ := h1
    have hae : ∀ᵐ u ∂φ, 0 < f u := hae_iff.mp hae_c
    have hlog_ae :
        (fun u ↦ Real.log ((c • f) u)) =ᵐ[φ] fun u ↦ Real.log c + Real.log (f u) :=
      hae.mono fun u hu ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact Real.log_mul hc.ne' hu.ne'
    exact ⟨hae, (integrable_const_add_iff (c := Real.log c)).mp
      ((integrable_congr hlog_ae).mp hint_cf)⟩
  · exfalso
    apply h1
    obtain ⟨hae, hint_f⟩ := h2
    have hae_c : ∀ᵐ u ∂φ, 0 < (c • f) u := hae_iff.mpr hae
    have hlog_ae :
        (fun u ↦ Real.log ((c • f) u)) =ᵐ[φ] fun u ↦ Real.log c + Real.log (f u) :=
      hae.mono fun u hu ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact Real.log_mul hc.ne' hu.ne'
    exact ⟨hae_c, (integrable_congr hlog_ae).mpr ((integrable_const _) |>.add hint_f)⟩
  · rfl

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Monotonicity of $\Phi$ under Wulff closure: $\Phi(\overline{h}_{[f]}) \le \Phi(f)$ whenever
$f \ge 0$ is bounded above on $\mathrm{cl}\,\Omega_{C^\circ}$ and $[f]$ is a $C$-pseudo-cone. -/
theorem dualMinkowskiFunctional_absPseudoSupportFun_closedWulffShape_le
    {q : ℝ} {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {φ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure φ] (hφ_ne : φ ≠ 0)
    (hφ_supp : φ (closure (omegaDualCone C))ᶜ = 0)
    {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_bdd : ∃ M, ∀ u ∈ closure (omegaDualCone C), f u ≤ M)
    (hW : IsCPseudoCone C (closedWulffShape C f)) :
    dualMinkowskiFunctional q C φ
      (fun u ↦ absPseudoSupportFun (closedWulffShape C f) u.1) ≤
      dualMinkowskiFunctional q C φ f := by
  rw [dualMinkowskiFunctional_def, dualMinkowskiFunctional_def]
  split_ifs with h_lhs h_rhs h_rhs
  · obtain ⟨_, hint_lhs⟩ := h_lhs
    obtain ⟨hae_rhs, hint_rhs⟩ := h_rhs
    have hφ_pos : 0 < φ.real Set.univ :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hφ_ne) (measure_lt_top φ Set.univ).ne
    have hae_cl : ∀ᵐ u ∂φ, u ∈ closure (omegaDualCone C) := by
      rw [ae_iff]
      exact hφ_supp
    have hint_le :
        ∫ u, Real.log (f u) ∂φ ≤
          ∫ u, Real.log (absPseudoSupportFun (closedWulffShape C f) u.1) ∂φ := by
      refine integral_mono_ae hint_rhs hint_lhs ?_
      filter_upwards [hae_rhs, hae_cl] with u hu_pos hu_cl
      exact Real.log_le_log hu_pos
        (le_absPseudoSupportFun_closedWulffShape hsal hW.nonempty hu_cl)
    rw [EReal.coe_le_coe_iff, closedWulffShape_absPseudoSupportFun_eq hsal hW]
    have hneg_le :
        -(φ.real Set.univ)⁻¹ *
            ∫ u, Real.log (absPseudoSupportFun (closedWulffShape C f) u.1) ∂φ ≤
          -(φ.real Set.univ)⁻¹ * ∫ u, Real.log (f u) ∂φ := by
      have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hφ_pos.le)
      linarith
    linarith
  · exact le_top
  · exfalso
    apply h_lhs
    obtain ⟨hae_rhs, hint_rhs⟩ := h_rhs
    obtain ⟨M₀, hM₀⟩ := hf_bdd
    set d : ℝ := pseudoConeDist (closedWulffShape C f)
    have hd_pos : 0 < d := hW.isPseudoCone.pseudoConeDist_pos
    set M : ℝ := max (max M₀ d) 1
    have hM_ge_one : 1 ≤ M := le_max_right _ _
    have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_ge_one
    have hae_cl : ∀ᵐ u ∂φ, u ∈ closure (omegaDualCone C) := by
      rw [ae_iff]
      exact hφ_supp
    have hae_lhs :
        ∀ᵐ u ∂φ, 0 < absPseudoSupportFun (closedWulffShape C f) u.1 := by
      filter_upwards [hae_rhs, hae_cl] with u hu_pos hu_cl
      exact hu_pos.trans_le (le_absPseudoSupportFun_closedWulffShape hsal hW.nonempty hu_cl)
    refine ⟨hae_lhs, ?_⟩
    have haes :
        AEStronglyMeasurable
          (fun u : Metric.sphere (0 : E) 1 ↦
            Real.log (absPseudoSupportFun (closedWulffShape C f) u.1)) φ := by
      have hm : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ by
          classical
          exact Real.log (if u ∈ closure (omegaDualCone C) then
            absPseudoSupportFun (closedWulffShape C f) u.1 else 0)) :=
        Real.measurable_log.comp (measurable_piecewise_absPseudoSupportFun hsal hW)
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hae_cl] with u hu_cl
      simp [hu_cl]
    have hdom_int :
        Integrable (fun u : Metric.sphere (0 : E) 1 ↦ ‖Real.log (f u)‖ + Real.log M) φ :=
      hint_rhs.norm.add (integrable_const (Real.log M))
    refine Integrable.mono' hdom_int haes ?_
    filter_upwards [hae_rhs, hae_cl] with u hu_pos hu_cl
    have hle1 : f u ≤ absPseudoSupportFun (closedWulffShape C f) u.1 :=
      le_absPseudoSupportFun_closedWulffShape hsal hW.nonempty hu_cl
    have hle2 : absPseudoSupportFun (closedWulffShape C f) u.1 ≤ M :=
      (absPseudoSupportFun_le_pseudoConeDist hsal hW hu_cl).trans
        ((le_max_right M₀ d).trans (le_max_left _ 1))
    have hlog1 : Real.log (f u) ≤ Real.log (absPseudoSupportFun (closedWulffShape C f) u.1) :=
      Real.log_le_log hu_pos hle1
    have hlog2 : Real.log (absPseudoSupportFun (closedWulffShape C f) u.1) ≤ Real.log M :=
      Real.log_le_log (hu_pos.trans_le hle1) hle2
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -‖Real.log (f u)‖ ≤ Real.log (f u) := neg_abs_le _
      linarith
    · have h1 : 0 ≤ ‖Real.log (f u)‖ := norm_nonneg _
      linarith
  · exact le_rfl

private lemma exists_isCPseudoCone_dualVolume_eq_one_dualMinkowskiFunctional_lt_top
    [Nontrivial E] {q : ℝ} (hq : q < 0)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {φ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure φ]
    (hφ_supp : φ (closure (omegaDualCone C))ᶜ = 0) :
    ∃ L : Set E, IsCPseudoCone C L ∧ dualVolume q C L = 1 ∧
      dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun L u.1) < ⊤ := by
  have ⟨p, hp⟩ := hint
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h0_mem : (0 : E) ∈ interior (C : Set E) := hp0 ▸ hp
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_mem)
    obtain ⟨w, hw0⟩ := exists_ne (0 : E)
    have hscale : 0 < r / (2 * ‖w‖) := by positivity
    let z : E := (r / (2 * ‖w‖)) • w
    have hz_ball : z ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hscale.le,
        div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]
      linarith
    have hneg_ball : -z ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg]
      simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    exact hsal z (interior_subset (hball hz_ball)) (smul_ne_zero hscale.ne' hw0)
      (interior_subset (hball hneg_ball))
  set K₁ : Set E := p +ᵥ (C : Set E)
  have hK₁ : IsCPseudoCone C K₁ := isCPseudoCone_vadd_cone hsal (interior_subset hp) hp_ne
  have hV₁_pos : 0 < dualVolume q C K₁ := dualVolume_pos hq.le hint hK₁
  set c : ℝ := (dualVolume q C K₁) ^ (-q⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hV₁_pos _
  set L : Set E := c • K₁
  have hL : IsCPseudoCone C L := hK₁.smul_pos hc_pos
  have hVL : dualVolume q C L = 1 := by
    rw [dualVolume_smul_pos q C K₁ hc_pos]
    dsimp [c]
    rw [← Real.rpow_mul hV₁_pos.le, neg_mul, inv_mul_cancel₀ hq.ne, Real.rpow_neg_one,
      inv_mul_cancel₀ hV₁_pos.ne']
  refine ⟨L, hL, hVL, ?_⟩
  have hsup_eq_cl :
      ∀ u ∈ closure (omegaDualCone C), pseudoSupportFun L u.1 = ⟪u.1, c • p⟫ := by
    intro u hu
    have huP : u.1 ∈ polarCone C := by
      rw [closure_omegaDualCone_eq hsal] at hu
      exact hu
    refine le_antisymm ?_
      (inner_le_pseudoSupportFun hL.subset huP
        ⟨p, ⟨0, C.zero_mem, by dsimp only; rw [vadd_eq_add, add_zero]⟩, rfl⟩)
    refine (pseudoSupportFun_le_iff hL.nonempty hL.subset huP).mpr fun y hy ↦ ?_
    rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
    rcases Set.mem_vadd_set.mp hz with ⟨w, hw, rfl⟩
    rw [vadd_eq_add, smul_add, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hwu : ⟪u.1, w⟫ ≤ 0 := mem_polarCone.mp huP w hw
    nlinarith
  have hsup_pos :
      ∀ u ∈ closure (omegaDualCone C), 0 < absPseudoSupportFun L u.1 := by
    intro u hu
    have huP : u.1 ∈ polarCone C := by
      rw [closure_omegaDualCone_eq hsal] at hu
      exact hu
    have hp_int : p ∈ interior (polarCone (polarCone C) : Set E) := by
      rwa [polarCone_polarCone]
    have hpu_neg : ⟪p, u.1⟫ < 0 :=
      (interior_polarCone_iff (polarCone C) p).mp hp_int u.1 huP (ne_zero_of_mem_sphere''' u)
    rw [absPseudoSupportFun_def, hsup_eq_cl u hu, real_inner_smul_right, real_inner_comm]
    linarith [mul_neg_of_pos_of_neg hc_pos hpu_neg]
  have hae_cl : ∀ᵐ u ∂φ, u ∈ closure (omegaDualCone C) := by
    rw [ae_iff]
    exact hφ_supp
  have hae_pos : ∀ᵐ u ∂φ, 0 < absPseudoSupportFun L u.1 :=
    hae_cl.mono fun u hu ↦ hsup_pos u hu
  have hcont_sup :
      ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun L u.1)
        (closure (omegaDualCone C)) := by
    have heq :
        Set.EqOn (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun L u.1)
          (fun u : Metric.sphere (0 : E) 1 ↦ -⟪c • p, u.1⟫) (closure (omegaDualCone C)) := by
      intro u hu
      dsimp only
      rw [absPseudoSupportFun_def, hsup_eq_cl u hu, real_inner_comm]
    exact ((continuous_const.inner continuous_subtype_val).neg.continuousOn).congr heq
  have hcont_log :
      ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ Real.log (absPseudoSupportFun L u.1))
        (closure (omegaDualCone C)) :=
    Real.continuousOn_log.comp hcont_sup fun u hu ↦ (hsup_pos u hu).ne'
  obtain ⟨B, hB⟩ := (isClosed_closure.isCompact.image_of_continuousOn hcont_log.norm).bddAbove
  have hint_log :
      Integrable (fun u : Metric.sphere (0 : E) 1 ↦ Real.log (absPseudoSupportFun L u.1)) φ := by
    have haes :
        AEStronglyMeasurable
          (fun u : Metric.sphere (0 : E) 1 ↦ Real.log (absPseudoSupportFun L u.1)) φ := by
      have hm : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ by
          classical
          exact Real.log (if u ∈ closure (omegaDualCone C) then
            absPseudoSupportFun L u.1 else 0)) :=
        Real.measurable_log.comp (measurable_piecewise_absPseudoSupportFun hsal hL)
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hae_cl] with u hu_cl
      simp [hu_cl]
    refine Integrable.mono' (integrable_const (max B 0)) haes ?_
    filter_upwards [hae_cl] with u hu_cl
    exact (hB (mem_image_of_mem _ hu_cl)).trans (le_max_left B 0)
  rw [dualMinkowskiFunctional_def]
  split_ifs with h
  · exact EReal.coe_lt_top _
  · exact absurd ⟨hae_pos, hint_log⟩ h

private lemma tendsto_dualVolume_of_tendstoPseudoCone [Nontrivial E] {q : ℝ} (hq : q < 0)
    {C : ProperCone ℝ E} {w : E} (hw_dir : -w ∈ interior (polarCone C : Set E))
    {K' : ℕ → Set E} {K₀ : Set E} (hK' : ∀ k, IsCPseudoCone C (K' k)) (hK₀ : IsCPseudoCone C K₀)
    (hlim_pc : TendstoPseudoCone C w K' K₀)
    {c₁ : ℝ} (hc₁_pos : 0 < c₁) (hc₁_le : ∀ k, c₁ ≤ pseudoConeDist (K' k))
    (hVK' : ∀ k, dualVolume q C (K' k) = 1) :
    dualVolume q C K₀ = 1 := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  let μ : Measure (Metric.sphere (0 : E) 1) := sphericalDomainMeasure C
  have hmeas : ∀ k,
      AEStronglyMeasurable (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun (K' k) v.1 ^ q) μ :=
    fun k ↦ by
      dsimp [μ]
      rw [sphericalDomainMeasure_def]
      exact ((measurable_id.pow_const q).comp_aemeasurable
        ((continuousOn_pseudoRadialFun_omegaCone (hK' k)).aemeasurable
          (isOpen_omegaCone C).measurableSet)).aestronglyMeasurable
  have hbound : ∀ k, ∀ᵐ v ∂μ,
      ‖pseudoRadialFun (K' k) v.1 ^ q‖ ≤ c₁ ^ q := fun k ↦ by
    dsimp [μ]
    rw [sphericalDomainMeasure_def, ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    refine Eventually.of_forall fun v hv ↦ ?_
    have hpos := pseudoRadialFun_pos_of_mem_omegaCone''' (hK' k) hv
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos q)]
    exact Real.rpow_le_rpow_of_nonpos hc₁_pos
      ((hc₁_le k).trans (pseudoConeDist_le_pseudoRadialFun'' (hK' k) hv)) hq.le
  have hlim_pt : ∀ᵐ v ∂μ,
      Tendsto (fun k ↦ pseudoRadialFun (K' k) v.1 ^ q)
        atTop (nhds (pseudoRadialFun K₀ v.1 ^ q)) := by
    dsimp [μ]
    rw [sphericalDomainMeasure_def, ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    refine Eventually.of_forall fun v hv ↦ ?_
    have hcont := Real.continuousAt_rpow_const (pseudoRadialFun K₀ v.1) q
      (Or.inl (pseudoRadialFun_pos_of_mem_omegaCone''' hK₀ hv).ne')
    exact hcont.tendsto.comp
      (tendsto_pseudoRadialFun_of_tendstoPseudoCone hw_dir hK' hK₀ hlim_pc hv)
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ c₁ ^ q)
    hmeas (integrable_const _) hbound hlim_pt
  have hvol_lim :
      Tendsto (fun k ↦ dualVolume q C (K' k)) atTop (nhds (dualVolume q C K₀)) := by
    have h1 := hdom.const_mul ((Module.finrank ℝ E : ℝ)⁻¹)
    simpa only [dualVolume_def, μ, sphericalDomainMeasure_def] using h1
  have hvol_one : Tendsto (fun k ↦ dualVolume q C (K' k)) atTop (nhds 1) :=
    tendsto_const_nhds.congr fun k ↦ (hVK' k).symm
  exact tendsto_nhds_unique hvol_lim hvol_one

omit [(volume : Measure E).IsAddHaarMeasure] in
private lemma dualMinkowskiFunctional_le_of_tendstoPseudoCone {q : ℝ}
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {w : E} (hw_dir : -w ∈ interior (polarCone C : Set E))
    {φ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure φ] (hφ_ne : φ ≠ 0)
    (hφ_supp : φ (closure (omegaDualCone C))ᶜ = 0)
    {c₂ : ℝ} (hc₂_pos : 0 < c₂)
    {K' : ℕ → Set E} {K₀ : Set E} (hK' : ∀ k, IsCPseudoCone C (K' k)) (hK₀ : IsCPseudoCone C K₀)
    (hlim_pc : TendstoPseudoCone C w K' K₀)
    (hc₂_ge : ∀ k, pseudoConeDist (K' k) ≤ c₂)
    (hc₂_ge₀ : pseudoConeDist K₀ ≤ c₂)
    (hVK' : ∀ k, dualVolume q C (K' k) = 1) (hVK₀ : dualVolume q C K₀ = 1)
    {r' : ℕ → ℝ} {m : ℝ} (hm_ge : -Real.log c₂ ≤ m)
    (hΦK' : ∀ k,
      dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun (K' k) u.1) = (r' k : EReal))
    (hr'_lim : Tendsto r' atTop (nhds m)) :
    dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun K₀ u.1) ≤ (m : EReal) := by
  have hφ_pos : 0 < φ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hφ_ne) (measure_lt_top φ Set.univ).ne
  set M : ℝ := max c₂ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
  have hM_ge_one : 1 ≤ M := le_max_right c₂ 1
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_ge_one
  let fSeq : ℕ → Metric.sphere (0 : E) 1 → ℝ := fun k u ↦ by
    classical
    exact if u ∈ closure (omegaDualCone C) then absPseudoSupportFun (K' k) u.1 else 0
  let f₀ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ by
    classical
    exact if u ∈ closure (omegaDualCone C) then absPseudoSupportFun K₀ u.1 else 0
  let gSeq : ℕ → Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun k u ↦ by
    classical
    exact if u ∈ closure (omegaDualCone C) then
      if 0 < fSeq k u then ENNReal.ofReal (Real.log M - Real.log (fSeq k u)) else ⊤
    else 0
  let g₀ : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun u ↦ by
    classical
    exact if u ∈ closure (omegaDualCone C) then
      if 0 < f₀ u then ENNReal.ofReal (Real.log M - Real.log (f₀ u)) else ⊤
    else 0
  have hgSeq_meas : ∀ k, Measurable (gSeq k) := fun k ↦ by
    have hm_f : Measurable (fSeq k) := measurable_piecewise_absPseudoSupportFun hsal (hK' k)
    refine Measurable.ite isClosed_closure.measurableSet ?_ measurable_const
    refine Measurable.ite (measurableSet_Ioi.preimage hm_f) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.comp hm_f))
  have hg₀_meas : Measurable g₀ := by
    have hm_f : Measurable f₀ := measurable_piecewise_absPseudoSupportFun hsal hK₀
    refine Measurable.ite isClosed_closure.measurableSet ?_ measurable_const
    refine Measurable.ite (measurableSet_Ioi.preimage hm_f) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.comp hm_f))
  have hg_liminf : ∀ u, g₀ u ≤ Filter.liminf (fun k ↦ gSeq k u) atTop := by
    intro u
    by_cases hu : u ∈ closure (omegaDualCone C)
    · set L : ℝ≥0∞ := Filter.liminf (fun k ↦ gSeq k u) atTop
      by_cases hL_top : L = ⊤
      · simp [L, hL_top]
      · have hL_lt : L < L + 1 := ENNReal.lt_add_right hL_top one_ne_zero
        have hfreq : ∃ᶠ k in atTop, gSeq k u < L + 1 :=
          frequently_lt_of_liminf_lt
            (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top) hL_lt
        set δ : ℝ := M * Real.exp (-(L + 1).toReal)
        have hδ_pos : 0 < δ := mul_pos hM_pos (Real.exp_pos _)
        have hfreq_sup : ∃ᶠ k in atTop, δ ≤ absPseudoSupportFun (K' k) u.1 := by
          refine hfreq.mono fun k hk ↦ ?_
          dsimp [gSeq, fSeq] at hk
          simp only [hu, ↓reduceIte] at hk
          split_ifs at hk with hpos
          · have hlt_top : ENNReal.ofReal (Real.log M - Real.log (absPseudoSupportFun (K' k) u.1)) <
                ENNReal.ofReal ((L + 1).toReal) := by
              rwa [ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hL_top, ENNReal.one_ne_top⟩)]
            have hsub_lt :
                Real.log M - Real.log (absPseudoSupportFun (K' k) u.1) < (L + 1).toReal :=
              (ENNReal.ofReal_lt_ofReal_iff
                (ENNReal.toReal_pos (by simp)
                  (ENNReal.add_ne_top.mpr ⟨hL_top, ENNReal.one_ne_top⟩))).mp hlt_top
            have hlog_ge :
                Real.log M - (L + 1).toReal ≤ Real.log (absPseudoSupportFun (K' k) u.1) := by
              linarith
            have hexp := Real.exp_le_exp.mpr hlog_ge
            rw [Real.exp_sub, Real.exp_log hM_pos, Real.exp_log hpos, div_eq_mul_inv,
              ← Real.exp_neg] at hexp
            exact hexp
          · simp at hk
        have hsup_ge_δ : δ ≤ absPseudoSupportFun K₀ u.1 :=
          (le_limsup_of_frequently_le hfreq_sup
            (isBoundedUnder_of_eventually_le (a := c₂) (Eventually.of_forall fun k ↦
              (absPseudoSupportFun_le_pseudoConeDist hsal (hK' k) hu).trans (hc₂_ge k)))).trans
            (limsup_absPseudoSupportFun_le_of_tendstoPseudoCone hsal hw_dir hK' hK₀ hlim_pc hu)
        have hsup₀_pos : 0 < absPseudoSupportFun K₀ u.1 := hδ_pos.trans_le hsup_ge_δ
        dsimp [g₀, f₀]
        simp only [hu, hsup₀_pos, ↓reduceIte]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hcont_at : ContinuousAt (fun t : ℝ ↦ Real.log M - Real.log t)
            (absPseudoSupportFun K₀ u.1) :=
          continuousAt_const.sub (Real.continuousAt_log hsup₀_pos.ne')
        obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
        have hev_lt : ∀ᶠ k in atTop, absPseudoSupportFun (K' k) u.1 <
            absPseudoSupportFun K₀ u.1 + η :=
          eventually_lt_of_limsup_lt
            ((limsup_absPseudoSupportFun_le_of_tendstoPseudoCone
              hsal hw_dir hK' hK₀ hlim_pc hu).trans_lt (lt_add_of_pos_right _ hη_pos))
            ⟨c₂, Filter.eventually_map.mpr (Eventually.of_forall fun k ↦
              (absPseudoSupportFun_le_pseudoConeDist hsal (hK' k) hu).trans (hc₂_ge k))⟩
        have hev_le : ∀ᶠ k in atTop,
            ENNReal.ofReal (Real.log M - Real.log (absPseudoSupportFun K₀ u.1) - ε) ≤ gSeq k u := by
          filter_upwards [hev_lt] with k hk
          dsimp [gSeq, fSeq]
          simp only [hu, ↓reduceIte]
          split_ifs with hpos
          · refine ENNReal.ofReal_le_ofReal ?_
            by_cases hlow : absPseudoSupportFun K₀ u.1 - η < absPseudoSupportFun (K' k) u.1
            · have hdist :
                  dist (absPseudoSupportFun (K' k) u.1) (absPseudoSupportFun K₀ u.1) < η := by
                rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith, by linarith⟩
              have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hη hdist)
              linarith
            · push Not at hlow
              linarith [Real.log_le_log hpos
                (by linarith : absPseudoSupportFun (K' k) u.1 ≤ absPseudoSupportFun K₀ u.1)]
          · exact le_top
        have hliminf_ge :
            ENNReal.ofReal (Real.log M - Real.log (absPseudoSupportFun K₀ u.1) - ε) ≤ L :=
          le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top) hev_le
        have h1 := ENNReal.ofReal_le_iff_le_toReal hL_top |>.mp hliminf_ge
        linarith
    · dsimp [g₀, gSeq, f₀, fSeq]
      simp [hu]
  have hae_cl : ∀ᵐ u ∂φ, u ∈ closure (omegaDualCone C) := by
    rw [ae_iff]
    exact hφ_supp
  have hlint_k : ∀ k,
      ∫⁻ u, gSeq k u ∂φ = ENNReal.ofReal (φ.real Set.univ * (Real.log M + r' k)) := by
    intro k
    have hk_eq := hΦK' k
    rw [dualMinkowskiFunctional_def] at hk_eq
    split_ifs at hk_eq with hcond
    · obtain ⟨hae_pos, hint_log⟩ := hcond
      have hval :
          ∫ u, Real.log (absPseudoSupportFun (K' k) u.1) ∂φ = -(φ.real Set.univ * r' k) := by
        have h1 := EReal.coe_eq_coe_iff.mp hk_eq
        rw [closedWulffShape_absPseudoSupportFun_eq hsal (hK' k), hVK' k, Real.log_one, mul_zero,
          add_zero] at h1
        have h2 := congrArg (fun x : ℝ ↦ -(φ.real Set.univ * x)) h1
        field_simp [hφ_pos.ne'] at h2 ⊢
        linarith
      have hnonneg_ae :
          ∀ᵐ u ∂φ, 0 ≤ Real.log M - Real.log (absPseudoSupportFun (K' k) u.1) := by
        filter_upwards [hae_pos, hae_cl] with u hu_pos hu_cl
        have hle := (absPseudoSupportFun_le_pseudoConeDist hsal (hK' k) hu_cl).trans
          ((hc₂_ge k).trans (le_max_left c₂ 1))
        linarith [Real.log_le_log hu_pos hle]
      have hcongr_ae :
          gSeq k =ᵐ[φ] fun u ↦
            ENNReal.ofReal (Real.log M - Real.log (absPseudoSupportFun (K' k) u.1)) := by
        filter_upwards [hae_pos, hae_cl] with u hu_pos hu_cl
        dsimp [gSeq, fSeq]
        simp only [hu_cl, hu_pos, ↓reduceIte]
      have hint_sub :
          Integrable (fun u : Metric.sphere (0 : E) 1 ↦
            Real.log M - Real.log (absPseudoSupportFun (K' k) u.1)) φ :=
        (integrable_const (Real.log M)).sub hint_log
      rw [lintegral_congr_ae hcongr_ae,
        ← ofReal_integral_eq_lintegral_ofReal hint_sub hnonneg_ae,
        integral_sub (integrable_const _) hint_log, integral_const, smul_eq_mul, hval]
      congr 1
      ring
    · simp at hk_eq
  have hlim_lint :
      Tendsto (fun k ↦ ∫⁻ u, gSeq k u ∂φ) atTop
        (nhds (ENNReal.ofReal (φ.real Set.univ * (Real.log M + m)))) := by
    have hcont :
        Tendsto (fun k ↦ ENNReal.ofReal (φ.real Set.univ * (Real.log M + r' k))) atTop
          (nhds (ENNReal.ofReal (φ.real Set.univ * (Real.log M + m)))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp
        ((tendsto_const_nhds.add hr'_lim).const_mul (φ.real Set.univ))
    exact hcont.congr fun k ↦ (hlint_k k).symm
  have hfatou :
      ∫⁻ u, g₀ u ∂φ ≤ ENNReal.ofReal (φ.real Set.univ * (Real.log M + m)) := by
    calc ∫⁻ u, g₀ u ∂φ
        ≤ ∫⁻ u, Filter.liminf (fun k ↦ gSeq k u) atTop ∂φ := lintegral_mono hg_liminf
      _ ≤ Filter.liminf (fun k ↦ ∫⁻ u, gSeq k u ∂φ) atTop :=
          MeasureTheory.lintegral_liminf_le hgSeq_meas
      _ = ENNReal.ofReal (φ.real Set.univ * (Real.log M + m)) := hlim_lint.liminf_eq
  have hlint₀_lt_top : ∫⁻ u, g₀ u ∂φ < ⊤ :=
    hfatou.trans_lt ENNReal.ofReal_lt_top
  have hae_g₀_lt_top : ∀ᵐ u ∂φ, g₀ u < ⊤ :=
    ae_lt_top' hg₀_meas.aemeasurable hlint₀_lt_top.ne
  have hae_pos₀ : ∀ᵐ u ∂φ, 0 < absPseudoSupportFun K₀ u.1 := by
    filter_upwards [hae_g₀_lt_top, hae_cl] with u hu_lt hu_cl
    dsimp [g₀, f₀] at hu_lt
    simp only [hu_cl, ↓reduceIte] at hu_lt
    split_ifs at hu_lt with hpos
    · exact hpos
    · simp at hu_lt
  have hnonneg₀_ae :
      ∀ᵐ u ∂φ, 0 ≤ Real.log M - Real.log (absPseudoSupportFun K₀ u.1) := by
    filter_upwards [hae_pos₀, hae_cl] with u hu_pos hu_cl
    have hle := (absPseudoSupportFun_le_pseudoConeDist hsal hK₀ hu_cl).trans
      (hc₂_ge₀.trans (le_max_left c₂ 1))
    linarith [Real.log_le_log hu_pos hle]
  have hcongr₀_ae :
      g₀ =ᵐ[φ] fun u ↦
        ENNReal.ofReal (Real.log M - Real.log (absPseudoSupportFun K₀ u.1)) := by
    filter_upwards [hae_pos₀, hae_cl] with u hu_pos hu_cl
    dsimp [g₀, f₀]
    simp only [hu_cl, hu_pos, ↓reduceIte]
  have hint_diff₀ :
      Integrable (fun u ↦ Real.log M - Real.log (absPseudoSupportFun K₀ u.1)) φ := by
    have haes :
        AEStronglyMeasurable
          (fun u : Metric.sphere (0 : E) 1 ↦
            Real.log M - Real.log (absPseudoSupportFun K₀ u.1)) φ := by
      have hm : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ by
          classical
          exact Real.log M - Real.log (if u ∈ closure (omegaDualCone C) then
            absPseudoSupportFun K₀ u.1 else 0)) :=
        measurable_const.sub (Real.measurable_log.comp
          (measurable_piecewise_absPseudoSupportFun hsal hK₀))
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hae_cl] with u hu_cl
      simp [hu_cl]
    refine ⟨haes, ?_⟩
    have h1 :
        ∫⁻ u, ‖Real.log M - Real.log (absPseudoSupportFun K₀ u.1)‖ₑ ∂φ =
          ∫⁻ u, g₀ u ∂φ := by
      rw [lintegral_congr_ae hcongr₀_ae]
      refine lintegral_congr_ae ?_
      filter_upwards [hnonneg₀_ae] with u hnn
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    rw [HasFiniteIntegral, h1]
    exact hlint₀_lt_top
  have hint_log₀ :
      Integrable (fun u : Metric.sphere (0 : E) 1 ↦ Real.log (absPseudoSupportFun K₀ u.1)) φ := by
    have heq :
        (fun u : Metric.sphere (0 : E) 1 ↦ Real.log (absPseudoSupportFun K₀ u.1)) =
          fun u : Metric.sphere (0 : E) 1 ↦
            Real.log M - (Real.log M - Real.log (absPseudoSupportFun K₀ u.1)) := by
      ext u; ring
    rw [heq]
    exact (integrable_const _).sub hint_diff₀
  rw [dualMinkowskiFunctional_def]
  simp only [hae_pos₀, hint_log₀, and_self, ↓reduceIte, EReal.coe_le_coe_iff,
    closedWulffShape_absPseudoSupportFun_eq hsal hK₀, hVK₀, Real.log_one, mul_zero, add_zero]
  have hlint_eq :
      ENNReal.ofReal (∫ u, (Real.log M - Real.log (absPseudoSupportFun K₀ u.1)) ∂φ) ≤
        ENNReal.ofReal (φ.real Set.univ * (Real.log M + m)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_diff₀ hnonneg₀_ae, ← lintegral_congr_ae hcongr₀_ae]
    exact hfatou
  have hlog_c₂_le : Real.log c₂ ≤ Real.log M := Real.log_le_log hc₂_pos (le_max_left c₂ 1)
  have hreal_le :
      ∫ u, (Real.log M - Real.log (absPseudoSupportFun K₀ u.1)) ∂φ ≤
        φ.real Set.univ * (Real.log M + m) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hφ_pos.le (by linarith))).mp hlint_eq
  rw [integral_sub (integrable_const _) hint_log₀, integral_const, smul_eq_mul] at hreal_le
  have h1 := mul_le_mul_of_nonneg_left hreal_le (inv_nonneg.mpr hφ_pos.le)
  rw [mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hφ_pos.ne', one_mul, one_mul] at h1
  linarith

/-- Attainment of the minimum of $\Phi(\overline{h}_L)$ over all $L \in ps(C)$ via Blaschke
selection and Fatou's lemma. -/
theorem exists_minimizer_dualMinkowskiFunctional [Nontrivial E] {q : ℝ} (hq : q < 0)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {φ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure φ] (hφ_ne : φ ≠ 0)
    (hφ_supp : φ (closure (omegaDualCone C))ᶜ = 0) :
    ∃ K₀ : Set E, IsCPseudoCone C K₀ ∧ dualVolume q C K₀ = 1 ∧
      dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun K₀ u.1) < ⊤ ∧
      ∀ {L : Set E}, IsCPseudoCone C L →
        dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun K₀ u.1) ≤
          dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun L u.1) := by
  have hφ_pos : 0 < φ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hφ_ne) (measure_lt_top φ Set.univ).ne
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hbounds⟩ :=
    exists_pos_bounds_pseudoConeDist_of_dualVolume_eq_one hint hq
  let S : Set ℝ := {r : ℝ | ∃ L : Set E, IsCPseudoCone C L ∧ dualVolume q C L = 1 ∧
    dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun L u.1) = (r : EReal)}
  have hS_ne : S.Nonempty := by
    obtain ⟨L₀, hL₀, hVL₀, hlt⟩ :=
      exists_isCPseudoCone_dualVolume_eq_one_dualMinkowskiFunctional_lt_top hq hsal hint hφ_supp
    rw [dualMinkowskiFunctional_def] at hlt
    split_ifs at hlt with hcond
    · refine ⟨-(φ.real Set.univ)⁻¹ * ∫ u, Real.log (absPseudoSupportFun L₀ u.1) ∂φ +
          q⁻¹ * Real.log (dualVolume q C (closedWulffShape C
            (fun u ↦ absPseudoSupportFun L₀ u.1))), L₀, hL₀, hVL₀, ?_⟩
      rw [dualMinkowskiFunctional_def]
      split_ifs
      rfl
    · simp at hlt
  have hS_lb : ∀ r ∈ S, -Real.log c₂ ≤ r := by
    rintro r ⟨L, hL, hVL, hr⟩
    have hb_le : pseudoConeDist L ≤ c₂ := (hbounds hL hVL).2
    rw [dualMinkowskiFunctional_def] at hr
    split_ifs at hr with hcond
    · obtain ⟨hae_pos, hint_log⟩ := hcond
      have hval : r = -(φ.real Set.univ)⁻¹ * ∫ u, Real.log (absPseudoSupportFun L u.1) ∂φ := by
        have h1 := EReal.coe_eq_coe_iff.mp hr
        rw [closedWulffShape_absPseudoSupportFun_eq hsal hL, hVL, Real.log_one, mul_zero,
          add_zero] at h1
        exact h1.symm
      have hae_cl : ∀ᵐ u ∂φ, u ∈ closure (omegaDualCone C) := by
        rw [ae_iff]
        exact hφ_supp
      have hint_le :
          ∫ u, Real.log (absPseudoSupportFun L u.1) ∂φ ≤
            ∫ _ : Metric.sphere (0 : E) 1, Real.log c₂ ∂φ := by
        refine integral_mono_ae hint_log (integrable_const _) ?_
        filter_upwards [hae_pos, hae_cl] with u hu_pos hu_cl
        exact Real.log_le_log hu_pos
          ((absPseudoSupportFun_le_pseudoConeDist hsal hL hu_cl).trans hb_le)
      rw [integral_const, smul_eq_mul] at hint_le
      rw [hval]
      have h1 : (φ.real Set.univ)⁻¹ * ∫ u, Real.log (absPseudoSupportFun L u.1) ∂φ ≤
          (φ.real Set.univ)⁻¹ * (φ.real Set.univ * Real.log c₂) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hφ_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hφ_pos.ne', one_mul] at h1
      linarith
    · simp at hr
  have hS_bdd : BddBelow S := ⟨-Real.log c₂, hS_lb⟩
  set m : ℝ := sInf S
  obtain ⟨rseq, _, hrseq_lim, hrseq_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  dsimp [S] at hrseq_mem
  choose Kseq hKseq hVKseq hΦKseq using hrseq_mem
  obtain ⟨p_pol, hp_pol⟩ := interior_polarCone_nonempty_of_salient hsal
  have hw_dir : -(-p_pol) ∈ interior (polarCone C : Set E) := by simpa using hp_pol
  obtain ⟨K₀, φ_sub, hK₀, hφ_mono, hlim_pc⟩ :=
    pseudoCone_blaschke_selection hw_dir hKseq hc₁_pos
      (fun j ↦ (hbounds (hKseq j) (hVKseq j)).1)
      (fun j ↦ (hbounds (hKseq j) (hVKseq j)).2)
  set K' : ℕ → Set E := Kseq ∘ φ_sub
  set r' : ℕ → ℝ := rseq ∘ φ_sub
  have hK' : ∀ k, IsCPseudoCone C (K' k) := fun k ↦ hKseq (φ_sub k)
  have hVK' : ∀ k, dualVolume q C (K' k) = 1 := fun k ↦ hVKseq (φ_sub k)
  have hΦK' : ∀ k,
      dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun (K' k) u.1) = (r' k : EReal) :=
    fun k ↦ hΦKseq (φ_sub k)
  have hr'_lim : Tendsto r' atTop (nhds m) := hrseq_lim.comp hφ_mono.tendsto_atTop
  have hVK₀ : dualVolume q C K₀ = 1 :=
    tendsto_dualVolume_of_tendstoPseudoCone hq hw_dir hK' hK₀ hlim_pc hc₁_pos
      (fun k ↦ (hbounds (hK' k) (hVK' k)).1) hVK'
  have hΦK₀_le :
      dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun K₀ u.1) ≤ (m : EReal) :=
    dualMinkowskiFunctional_le_of_tendstoPseudoCone hsal hw_dir hφ_ne hφ_supp hc₂_pos hK' hK₀
      hlim_pc (fun k ↦ (hbounds (hK' k) (hVK' k)).2) (hbounds hK₀ hVK₀).2 hVK' hVK₀
      (le_csInf hS_ne hS_lb) hΦK' hr'_lim
  refine ⟨K₀, hK₀, hVK₀, hΦK₀_le.trans_lt (EReal.coe_lt_top m), fun {L} hL ↦ ?_⟩
  have hVL_pos : 0 < dualVolume q C L := dualVolume_pos hq.le hint hL
  set c : ℝ := (dualVolume q C L) ^ (-q⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hVL_pos _
  set L' : Set E := c • L
  have hL' : IsCPseudoCone C L' := hL.smul_pos hc_pos
  have hVL' : dualVolume q C L' = 1 := by
    rw [dualVolume_smul_pos q C L hc_pos]
    dsimp [c]
    rw [← Real.rpow_mul hVL_pos.le, neg_mul, inv_mul_cancel₀ hq.ne, Real.rpow_neg_one,
      inv_mul_cancel₀ hVL_pos.ne']
  have hscale_eq :
      dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun L' u.1) =
        dualMinkowskiFunctional q C φ (fun u ↦ absPseudoSupportFun L u.1) := by
    have hfun :
        (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun L' u.1) =
          c • fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun L u.1 := by
      ext u
      exact absPseudoSupportFun_set_smul L hc_pos u.1
    rw [hfun]
    refine dualMinkowskiFunctional_smul_pos hq hint hφ_ne ?_ hc_pos
    rwa [closedWulffShape_absPseudoSupportFun_eq hsal hL]
  rw [← hscale_eq]
  refine hΦK₀_le.trans ?_
  rw [dualMinkowskiFunctional_def]
  split_ifs with hcond
  · rw [EReal.coe_le_coe_iff]
    refine csInf_le hS_bdd ⟨L', hL', hVL', ?_⟩
    rw [dualMinkowskiFunctional_def]
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
  · exact le_top

end VariationalFunctional

/-! ### Section 3: Theorem 2 — Existence for the dual Minkowski problem ($q < 0$) -/

section DualMinkowskiExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Theorem 2** (`Radial.measures.tex`): let $q < 0$ and let $C$ be a salient proper cone
with nonempty interior in a nontrivial finite-dimensional Euclidean space $E$. If $\varphi$ is a
nonzero finite Borel measure on the unit sphere concentrated on $\mathrm{cl}\,\Omega_{C^\circ}$,
then there exists a $C$-pseudo-cone $K \in ps(C)$ such that $\widetilde{C}_q(K, \cdot) = \varphi$.
-/
theorem exists_dualCurvatureMeasurePC_eq [Nontrivial E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {q : ℝ} (hq : q < 0)
    {φ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure φ] (hφ_ne : φ ≠ 0)
    (hφ_supp : φ (closure (omegaDualCone C))ᶜ = 0) :
    ∃ K : Set E, IsCPseudoCone C K ∧ dualCurvatureMeasurePC q C K = φ := by
  have hφ_pos : 0 < φ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hφ_ne) (measure_lt_top φ Set.univ).ne
  obtain ⟨K₀, hK₀, hVK₀, hΦK₀_lt, hmin⟩ :=
    exists_minimizer_dualMinkowskiFunctional hq hsal hint hφ_ne hφ_supp
  have hcond₀ :
      (∀ᵐ u ∂φ, 0 < absPseudoSupportFun K₀ u.1) ∧
        Integrable (fun u ↦ Real.log (absPseudoSupportFun K₀ u.1)) φ := by
    rw [dualMinkowskiFunctional_def] at hΦK₀_lt
    split_ifs at hΦK₀_lt with h
    · exact h
    · simp at hΦK₀_lt
  obtain ⟨hae_pos₀, hint_log₀⟩ := hcond₀
  have hmeas_eq :
      ENNReal.ofReal (φ.real Set.univ) • dualCurvatureMeasurePC q C K₀ = φ := by
    have : IsFiniteMeasure (dualCurvatureMeasurePC q C K₀) :=
      isFiniteMeasure_dualCurvatureMeasurePC hq.le hK₀
    have : IsFiniteMeasure (ENNReal.ofReal (φ.real Set.univ) • dualCurvatureMeasurePC q C K₀) :=
      ⟨by simp [smul_apply, ENNReal.mul_lt_top, measure_lt_top]⟩
    refine measure_eq_of_forall_continuous_integral_eq fun g hg ↦ ?_
    let ψ : ℝ → ℝ := fun t ↦
      -(φ.real Set.univ)⁻¹ *
          (∫ u, Real.log (absPseudoSupportFun K₀ u.1) ∂φ + t * ∫ u, g u ∂φ) +
        q⁻¹ * Real.log (dualVolume q C (wulffPerturb C K₀ g t))
    have hψ_eq : ∀ t : ℝ,
        dualMinkowskiFunctional q C φ (wulffPerturbFun K₀ g t) = (ψ t : EReal) := by
      intro t
      have hae_t : ∀ᵐ u ∂φ, 0 < wulffPerturbFun K₀ g t u :=
        hae_pos₀.mono fun u hu ↦ by
          rw [wulffPerturbFun_def]
          exact mul_pos hu (Real.exp_pos _)
      have hlog_ae :
          (fun u ↦ Real.log (wulffPerturbFun K₀ g t u)) =ᵐ[φ]
            fun u ↦ Real.log (absPseudoSupportFun K₀ u.1) + t * g u :=
        hae_pos₀.mono fun u hu ↦ by
          dsimp only
          rw [wulffPerturbFun_def]
          dsimp only
          rw [Real.log_mul hu.ne' (Real.exp_ne_zero _), Real.log_exp]
      have hg_int : Integrable (fun u ↦ t * g u) φ :=
        (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)).const_mul t
      have hint_t : Integrable (fun u ↦ Real.log (wulffPerturbFun K₀ g t u)) φ :=
        (hint_log₀.add hg_int).congr hlog_ae.symm
      rw [dualMinkowskiFunctional_def]
      simp only [hae_t, hint_t, and_self, ↓reduceIte, EReal.coe_eq_coe_iff]
      dsimp [ψ]
      rw [integral_congr_ae hlog_ae, integral_add hint_log₀ hg_int,
        integral_const_mul, wulffPerturb_def]
    have hψ_min : IsMinOn ψ Set.univ 0 := by
      intro t _
      change ψ 0 ≤ ψ t
      rw [← EReal.coe_le_coe_iff, ← hψ_eq 0, ← hψ_eq t, wulffPerturbFun_def]
      have hfun0 :
          (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun K₀ u.1 * Real.exp (0 * g u)) =
            fun u ↦ absPseudoSupportFun K₀ u.1 := by
        ext u; simp
      rw [hfun0]
      have hKt := isCPseudoCone_wulffPerturb hsal hint hK₀ hg.continuousOn t
      rw [wulffPerturb_def] at hKt
      have hb_bdd := bddAbove_wulffPerturbFun hsal hK₀ hg.continuousOn t
      have hmono := dualMinkowskiFunctional_absPseudoSupportFun_closedWulffShape_le (q := q)
        hsal hφ_ne hφ_supp hb_bdd hKt
      rw [← wulffPerturb_def] at hKt hmono
      exact (hmin hKt).trans hmono
    have hψ_deriv :
        HasDerivAt ψ
          (-(φ.real Set.univ)⁻¹ * ∫ u, g u ∂φ +
            ∫ u, g u ∂dualCurvatureMeasurePC q C K₀) 0 := by
      have hlin :
          HasDerivAt
            (fun t ↦ -(φ.real Set.univ)⁻¹ *
              (∫ u, Real.log (absPseudoSupportFun K₀ u.1) ∂φ + t * ∫ u, g u ∂φ))
            (-(φ.real Set.univ)⁻¹ * ∫ u, g u ∂φ) 0 := by
        have h1 :
            HasDerivAt
              (fun t ↦ ∫ u, Real.log (absPseudoSupportFun K₀ u.1) ∂φ + t * ∫ u, g u ∂φ)
              (∫ u, g u ∂φ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ u, g u ∂φ)).const_add
            (∫ u, Real.log (absPseudoSupportFun K₀ u.1) ∂φ)
        exact h1.const_mul (-(φ.real Set.univ)⁻¹)
      have hvol := hasDerivAt_dualVolume_wulffPerturb hsal hint hK₀ hq hg.continuousOn
      have hvol0 : dualVolume q C (wulffPerturb C K₀ g 0) ≠ 0 := by
        rw [wulffPerturb_zero hsal hK₀ g, hVK₀]
        exact one_ne_zero
      have hlog_vol :
          HasDerivAt (fun t ↦ q⁻¹ * Real.log (dualVolume q C (wulffPerturb C K₀ g t)))
            (∫ u, g u ∂dualCurvatureMeasurePC q C K₀) 0 := by
        have h1 := (hvol.log hvol0).const_mul q⁻¹
        rw [wulffPerturb_zero hsal hK₀ g, hVK₀, div_one] at h1
        convert h1 using 1
        field_simp [hq.ne]
      exact hlin.add hlog_vol
    have hzero :
        -(φ.real Set.univ)⁻¹ * ∫ u, g u ∂φ +
          ∫ u, g u ∂dualCurvatureMeasurePC q C K₀ = 0 :=
      (hψ_min.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hψ_deriv
    rw [integral_smul_measure, ENNReal.toReal_ofReal hφ_pos.le, smul_eq_mul]
    have h1 : ∫ u, g u ∂dualCurvatureMeasurePC q C K₀ = (φ.real Set.univ)⁻¹ * ∫ u, g u ∂φ := by
      linarith
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hφ_pos.ne', one_mul]
  set c : ℝ := (φ.real Set.univ) ^ q⁻¹
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hφ_pos _
  refine ⟨c • K₀, hK₀.smul_pos hc_pos, ?_⟩
  rw [dualCurvatureMeasurePC_smul_pos q hK₀ hc_pos]
  dsimp [c]
  rw [← Real.rpow_mul hφ_pos.le, inv_mul_cancel₀ hq.ne, Real.rpow_one, hmeas_eq]

end DualMinkowskiExistence

end Papers.arxiv_2601_06594
