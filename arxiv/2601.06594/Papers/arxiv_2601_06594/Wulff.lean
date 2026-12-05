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

public import PaperLib.Geometry.Convex.PseudoCone.Wulff
public import Papers.arxiv_2601_06594.Basic

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Wulff Shapes on the Closed Dual Spherical Domain

Formalization of the Wulff-shape construction and support–radial duality identities from
Section 3 of Rolf Schneider's *Radial measures of pseudo-cones* (`arXiv:2601.06594v1`):

- **Closed-domain Wulff shape $[f]$**: for a continuous function
  $f : \mathrm{cl}\,\Omega_{C^\circ} \to [0, \infty)$ not identically zero,
  $[f] = C \cap \bigcap_{u \in \mathrm{cl}\,\Omega_{C^\circ}} \{y \in E \mid |\langle y, u \rangle|
  \ge f(u)\}$ is a $C$-pseudo-cone (`closedWulffShape`, `isCPseudoCone_closedWulffShape`).
- **Support function properties**: upper semicontinuity of $\overline{h}_K$ on
  $\mathrm{cl}\,\Omega_{C^\circ}$ (`upperSemicontinuousOn_absPseudoSupportFun`), exact recovery
  $[\overline{h}_K] = K$ (`closedWulffShape_absPseudoSupportFun_eq`, `(3.2a)`), and the lower
  bound $f \le \overline{h}_{[f]}$ (`le_absPseudoSupportFun_closedWulffShape`, `(nV2)`).
- **Radial formula and outer normals**: identities `(3.1)`, `(3.2)`, `(3.3)`, `(3.3a)`, `(3.3b)`,
  attainment of $\max_{u \in \mathrm{cl}\,\Omega_{C^\circ}} f(u) / |\langle v, u \rangle|$,
  sufficiency for outer unit normals, and exact equality at smooth directions
  $v \in \Omega_C \setminus \eta_{[f]}$.
- **Radial stability under uniform convergence**: uniform convergence $f_j \to f_0$ on
  $\mathrm{cl}\,\Omega_{C^\circ}$ implies $\varrho_{[f_j]}(v) \to \varrho_{[f_0]}(v)$ for every
  $v \in \Omega_C$ (`tendsto_pseudoRadialFun_closedWulffShape`).

## Main declarations

- `closedWulffShape`, `closedWulffShape_def`, `mem_closedWulffShape`,
  `mem_closedWulffShape_iff_abs_inner`, `closedWulffShape_smul_pos`.
- `upperSemicontinuousOn_absPseudoSupportFun`, `isCPseudoCone_closedWulffShape`,
  `closedWulffShape_absPseudoSupportFun_eq`, `le_absPseudoSupportFun_closedWulffShape`.
- `absPseudoSupportFun_eq_abs_inner_of_isPseudoOuterNormal`, `absPseudoSupportFun_le_abs_inner`,
  `le_abs_inner_closedWulffShape`, `div_le_pseudoRadialFun_closedWulffShape`,
  `exists_isMaxOn_div_inner_closedWulffShape`,
  `pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn`,
  `isPseudoOuterNormal_of_div_eq_pseudoRadialFun`,
  `div_eq_pseudoRadialFun_of_notMem_singularRadialDirs`.
- `tendsto_pseudoRadialFun_closedWulffShape`.

## Source correspondence

`Radial.measures.tex` (`arXiv:2601.06594v1`):
- Section 3 (`(3.1)`, `(3.2)`, `(3.2a)`, `(nV2)`, `(3.3)`,
  `(3.3a)`, `(3.3b)`, lines 248–292, 311): all declarations above.

## Formalization notes

- At `Radial.measures.tex:248`, the source states that $h_K$ is continuous on $C^\circ$ (and
  $\mathrm{cl}\,\Omega_{C^\circ}$), which can fail on $\partial C^\circ$ in dimension $n \ge 3$;
  `upperSemicontinuousOn_absPseudoSupportFun` establishes upper semicontinuity of
  $\overline{h}_K$ on $\mathrm{cl}\,\Omega_{C^\circ}$.
- At `Radial.measures.tex:274-279` and `290-291`, the source asserts that every outer unit
  normal $u_*$ of $[f]$ at $\varrho_{[f]}(v)v$ satisfies $f(u_*) = |\langle \varrho_{[f]}(v)v,
  u_* \rangle|$, which fails at singular boundary points $v \in \eta_{[f]}$ when $f <
  \overline{h}_{[f]}$; `pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn`,
  `isPseudoOuterNormal_of_div_eq_pseudoRadialFun`, and
  `div_eq_pseudoRadialFun_of_notMem_singularRadialDirs` formalize the valid direction,
  maximizer attainment, and smooth-direction characterization.
-/

public section

open Convex Filter MeasureTheory Metric Module Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2601_06594

/-! ### Private analytic and geometric helpers -/

private lemma ne_zero_of_mem_sphere' {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : u.1 ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma isCompact_closure_omegaDualCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ProperCone ℝ E) :
    IsCompact (closure (omegaDualCone C)) :=
  isClosed_closure.isCompact

private lemma inner_neg_of_mem_omegaCone_mem_closure_omegaDualCone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    ⟪v.1, u.1⟫ < 0 := by
  have huP : u.1 ∈ polarCone C := by
    rw [closure_omegaDualCone_eq hsal] at hu
    exact hu
  have hv_int : v.1 ∈ interior (polarCone (polarCone C) : Set E) := by
    rw [polarCone_polarCone]
    exact hv
  exact (interior_polarCone_iff (polarCone C) v.1).mp hv_int u.1 huP (ne_zero_of_mem_sphere' u)

private lemma abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    0 < |⟪v.1, u.1⟫| :=
  abs_pos.mpr (inner_neg_of_mem_omegaCone_mem_closure_omegaDualCone hsal hv hu).ne

private lemma pseudoRadialFun_pos_of_mem_omegaCone' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    0 < pseudoRadialFun K v.1 :=
  (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)).1

private lemma isClosed_closedWulffShape {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) :
    IsClosed (coneWulffShape C (closure (omegaDualCone C)) f) := by
  rw [coneWulffShape_def]
  exact C.isClosed.inter (isClosed_biInter fun u _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const)

private lemma convex_closedWulffShape {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) :
    Convex ℝ (coneWulffShape C (closure (omegaDualCone C)) f) := by
  rw [coneWulffShape_def]
  refine C.convex.inter (convex_iInter fun u ↦ convex_iInter fun _ ↦ ?_)
  intro x hx y hy r s hr hs hrs
  change ⟪r • x + s • y, u.1⟫ ≤ -f u
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc r * ⟪x, u.1⟫ + s * ⟪y, u.1⟫
      ≤ r * (-f u) + s * (-f u) :=
        add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hs)
    _ = -f u := by rw [← add_mul, hrs, one_mul]

private lemma recessionCone_subset_properCone' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : ProperCone ℝ E} {S : Set E} (hne : S.Nonempty) (hSC : S ⊆ (C : Set E)) :
    (Set.recessionCone ℝ S : Set E) ⊆ (C : Set E) := by
  intro w hw
  obtain ⟨x₀, hx₀⟩ := hne
  have hray : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • x₀ + w ∈ (C : Set E) := fun n ↦ by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hmem : x₀ + ((n : ℝ) + 1) • w ∈ S :=
      Set.mem_recessionCone.mp hw x₀ hx₀ ((n : ℝ) + 1) hpos.le
    have hCmem : ((n : ℝ) + 1)⁻¹ • (x₀ + ((n : ℝ) + 1) • w) ∈ (C : Set E) :=
      C.smul_mem (hSC hmem) (inv_nonneg.mpr hpos.le)
    rwa [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hCmem
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x₀ + w) atTop (nhds w) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (hinv.smul_const x₀).add tendsto_const_nhds
  exact C.isClosed.mem_of_tendsto hlim (Eventually.of_forall hray)

/-! ### Section 1: Closed-domain Wulff shapes and support function properties -/

section ClosedWulff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Wulff shape** $[f] = C \cap \bigcap_{u \in \mathrm{cl}\,\Omega_{C^\circ}}
\{y \in E \mid \langle y, u \rangle \le -f(u)\}$ associated with `(C, f)` on
$\mathrm{cl}\,\Omega_{C^\circ}$. -/
def closedWulffShape [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) : Set E :=
  coneWulffShape C (closure (omegaDualCone C)) f

/-- Definitional unfolding of `closedWulffShape`. -/
theorem closedWulffShape_def [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) :
    closedWulffShape C f = coneWulffShape C (closure (omegaDualCone C)) f := by
  unfold closedWulffShape
  rfl

@[simp]
theorem mem_closedWulffShape [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    {f : Metric.sphere (0 : E) 1 → ℝ} {y : E} :
    y ∈ closedWulffShape C f ↔
      y ∈ C ∧ ∀ u ∈ closure (omegaDualCone C), ⟪y, u.1⟫ ≤ -f u := by
  rw [closedWulffShape_def, mem_coneWulffShape]

/-- Equivalent form of membership in `[f]` using $|\langle y, u \rangle| \ge f(u)$. -/
theorem mem_closedWulffShape_iff_abs_inner [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {f : Metric.sphere (0 : E) 1 → ℝ} {y : E} :
    y ∈ closedWulffShape C f ↔
      y ∈ C ∧ ∀ u ∈ closure (omegaDualCone C), f u ≤ |⟪y, u.1⟫| := by
  rw [mem_closedWulffShape]
  refine and_congr_right fun hyC ↦ forall₂_congr fun u hu ↦ ?_
  have huP : u.1 ∈ polarCone C := by
    rw [closure_omegaDualCone_eq hsal] at hu
    exact hu
  have hnonpos : ⟪y, u.1⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact mem_polarCone.mp huP y hyC
  rw [abs_of_nonpos hnonpos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Positive homogeneity of closed-domain Wulff shapes: $[c f] = c [f]$ for $c > 0$. -/
theorem closedWulffShape_smul_pos [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    (f : Metric.sphere (0 : E) 1 → ℝ) {c : ℝ} (hc : 0 < c) :
    closedWulffShape C (c • f) = c • closedWulffShape C f := by
  rw [closedWulffShape_def, closedWulffShape_def, coneWulffShape_smul_pos _ _ _ hc]

/-- For every $C$-pseudo-cone $K$, the unsigned support function $\overline{h}_K$ is upper
semicontinuous on $\mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem upperSemicontinuousOn_absPseudoSupportFun [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) :
    UpperSemicontinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun K u.1)
      (closure (omegaDualCone C)) := by
  intro u hu c hc
  dsimp only at hc
  rw [absPseudoSupportFun_def, neg_lt] at hc
  have hne : ((fun y : E ↦ ⟪u.1, y⟫) '' K).Nonempty := hK.nonempty.image _
  rw [pseudoSupportFun_def] at hc
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hc
  have hcont : ContinuousAt (fun u' : Metric.sphere (0 : E) 1 ↦ -⟪u'.1, y₀⟫) u :=
    (continuous_subtype_val.inner continuous_const).neg.continuousAt
  have hev : ∀ᶠ u' in 𝓝 u, -⟪u'.1, y₀⟫ < c :=
    hcont.eventually (Iio_mem_nhds (by linarith))
  refine ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono ?_
  rintro u' ⟨hu', hu'_mem⟩
  change u' ∈ closure (omegaDualCone C) at hu'_mem
  have hu'P : u'.1 ∈ polarCone C := by
    rw [closure_omegaDualCone_eq hsal] at hu'_mem
    exact hu'_mem
  have hle : ⟪u'.1, y₀⟫ ≤ pseudoSupportFun K u'.1 :=
    inner_le_pseudoSupportFun hK.subset hu'P hy₀
  dsimp only
  rw [absPseudoSupportFun_def]
  linarith

/-- If $C$ is a salient proper cone with nonempty interior and $f : \mathrm{cl}\,\Omega_{C^\circ}
\to [0, \infty)$ is continuous and not identically zero on $\mathrm{cl}\,\Omega_{C^\circ}$, then the
Wulff shape $[f]$ is a $C$-pseudo-cone. -/
theorem isCPseudoCone_closedWulffShape [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f (closure (omegaDualCone C)))
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    (hf_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f u₀) :
    IsCPseudoCone C (closedWulffShape C f) := by
  obtain ⟨u₀, hu₀, hfu₀⟩ := hf_pos
  have hcl_ne : (closure (omegaDualCone C)).Nonempty := ⟨u₀, hu₀⟩
  have hcl_cpt : IsCompact (closure (omegaDualCone C)) := isCompact_closure_omegaDualCone C
  obtain ⟨uMax, huMax, hmax⟩ := hcl_cpt.exists_isMaxOn hcl_ne hf_cont
  set M : ℝ := f uMax
  have hM_pos : 0 < M := hfu₀.trans_le (hmax hu₀)
  obtain ⟨p, hp⟩ := hint
  have hp_int : p ∈ interior (polarCone (polarCone C) : Set E) := by
    rwa [polarCone_polarCone]
  have hp_neg : ∀ u ∈ closure (omegaDualCone C), ⟪p, u.1⟫ < 0 := fun u hu ↦ by
    have huP : u.1 ∈ polarCone C := by
      rw [closure_omegaDualCone_eq hsal] at hu
      exact hu
    exact (interior_polarCone_iff (polarCone C) p).mp hp_int u.1
      huP (ne_zero_of_mem_sphere' u)
  have hg_cont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ -⟪p, u.1⟫)
      (closure (omegaDualCone C)) :=
    (continuous_const.inner continuous_subtype_val).neg.continuousOn
  obtain ⟨uMin, huMin, hmin⟩ := hcl_cpt.exists_isMinOn hcl_ne hg_cont
  set a : ℝ := -⟪p, uMin.1⟫
  have ha_pos : 0 < a := neg_pos.mpr (hp_neg uMin huMin)
  have hne : (closedWulffShape C f).Nonempty := by
    refine ⟨(M / a) • p, mem_closedWulffShape.mpr
      ⟨C.smul_mem (interior_subset hp) (by positivity), fun u hu ↦ ?_⟩⟩
    rw [real_inner_smul_left]
    have ha_le : a ≤ -⟪p, u.1⟫ := hmin hu
    have hmul : (M / a) * a = M := div_mul_cancel₀ M ha_pos.ne'
    have hfu_le : f u ≤ M := hmax hu
    have h1 : (M / a) * (-⟪p, u.1⟫) ≥ M := by
      calc (M / a) * (-⟪p, u.1⟫) ≥ (M / a) * a :=
            mul_le_mul_of_nonneg_left ha_le (by positivity)
        _ = M := hmul
    linarith
  have hsub : closedWulffShape C f ⊆ (C : Set E) := fun _ hy ↦ (mem_closedWulffShape.mp hy).1
  have h0 : (0 : E) ∉ closedWulffShape C f := by
    intro hmem
    have hle := (mem_closedWulffShape.mp hmem).2 u₀ hu₀
    rw [inner_zero_left] at hle
    linarith
  have hsmul : ∀ y ∈ closedWulffShape C f, ∀ r : ℝ, 1 ≤ r → r • y ∈ closedWulffShape C f := by
    intro y hy r hr
    obtain ⟨hyC, hyH⟩ := mem_closedWulffShape.mp hy
    refine mem_closedWulffShape.mpr ⟨C.smul_mem hyC (by linarith), fun u hu ↦ ?_⟩
    rw [real_inner_smul_left]
    have hfu : 0 ≤ f u := hf_nonneg u hu
    nlinarith [hyH u hu]
  rw [closedWulffShape_def] at hne hsub h0 hsmul ⊢
  refine ⟨⟨hne, isClosed_closedWulffShape C f, convex_closedWulffShape C f, h0, hsmul⟩, ?_⟩
  ext w
  refine ⟨fun hw ↦ recessionCone_subset_properCone' hne hsub hw, fun hw ↦ ?_⟩
  rw [Set.mem_recessionCone]
  intro y hy t ht
  obtain ⟨hyC, hyH⟩ := mem_closedWulffShape.mp (closedWulffShape_def C f ▸ hy)
  rw [← closedWulffShape_def]
  refine mem_closedWulffShape.mpr ⟨C.add_mem hyC (C.smul_mem hw ht), fun u hu ↦ ?_⟩
  rw [inner_add_left, real_inner_smul_left]
  have huP : u.1 ∈ polarCone C := by
    rw [closure_omegaDualCone_eq hsal] at hu
    exact hu
  have hwu : ⟪w, u.1⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact mem_polarCone.mp huP w hw
  nlinarith [hyH u hu]

/-- Identity `(3.1)`: if $u_*$ is an outer unit normal of $K$ at $\varrho_K(v)v$, then
$\overline{h}_K(u_*) = |\langle \varrho_K(v)v, u_* \rangle|$. -/
theorem absPseudoSupportFun_eq_abs_inner_of_isPseudoOuterNormal [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    (v : Metric.sphere (0 : E) 1) {u : E}
    (hu : IsPseudoOuterNormal K (pseudoRadialMap K v) u) :
    absPseudoSupportFun K u = |⟪pseudoRadialMap K v, u⟫| := by
  have huP : u ∈ polarCone C := hu.mem_polarCone hK
  have hyC : pseudoRadialMap K v ∈ C := hK.subset (hu.mem hK.isClosed)
  have hnonpos : ⟪pseudoRadialMap K v, u⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact mem_polarCone.mp huP _ hyC
  rw [absPseudoSupportFun_def, ← hu.eq_pseudoSupportFun hK, abs_of_nonpos hnonpos]

/-- Inequality `(3.2)`: for $K \in ps(C)$ and $v \in \Omega_C$,
$\overline{h}_K(u) \le |\langle \varrho_K(v)v, u \rangle|$ on $\mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem absPseudoSupportFun_le_abs_inner [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    absPseudoSupportFun K u.1 ≤ |⟪pseudoRadialMap K v, u.1⟫| := by
  have hr_pos : 0 < pseudoRadialFun K v.1 := pseudoRadialFun_pos_of_mem_omegaCone' hK hv
  have hle := inv_pseudoRadialFun_mul_absPseudoSupportFun_le hK hv hu
  rw [pseudoRadialMap_def, real_inner_smul_left, abs_mul,
    abs_of_pos hr_pos]
  calc absPseudoSupportFun K u.1
      = pseudoRadialFun K v.1 * ((pseudoRadialFun K v.1)⁻¹ * absPseudoSupportFun K u.1) := by
        field_simp [hr_pos.ne']
    _ ≤ pseudoRadialFun K v.1 * |⟪v.1, u.1⟫| :=
        mul_le_mul_of_nonneg_left hle hr_pos.le

/-- Identity `(3.2a)`: every $C$-pseudo-cone $K$ is recovered as the Wulff shape of its unsigned
support function on $\mathrm{cl}\,\Omega_{C^\circ}$, $[\overline{h}_K] = K$. -/
theorem closedWulffShape_absPseudoSupportFun_eq [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) :
    closedWulffShape C (fun u ↦ absPseudoSupportFun K u.1) = K := by
  refine subset_antisymm ?_ ?_
  · intro y hy
    by_contra hyK
    obtain ⟨f, γ, hKf, hγy⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hyK
    set w : E := (InnerProductSpace.toDual ℝ E).symm f
    have hwK : ∀ z ∈ K, ⟪w, z⟫ < γ := fun z hz ↦ by simpa [w] using hKf z hz
    have hwy : γ < ⟪w, y⟫ := by simpa [w] using hγy
    obtain ⟨z₀, hz₀⟩ := hK.nonempty
    have hw0 : w ≠ 0 := fun h0 ↦ by
      have h1 := hwK z₀ hz₀
      simp [h0] at h1 hwy
      linarith
    have hwP : w ∈ polarCone C := by
      rw [mem_polarCone]
      intro c hc
      by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt ((γ - ⟪w, z₀⟫) / ⟪w, c⟫)
      have hmem : z₀ + (n : ℝ) • c ∈ K :=
        hK.add_mem_of_mem_cone hz₀ (C.smul_mem hc (Nat.cast_nonneg n))
      have hlt := hwK _ hmem
      rw [inner_add_right, real_inner_smul_right] at hlt
      have hmul : γ - ⟪w, z₀⟫ < (n : ℝ) * ⟪w, c⟫ := (div_lt_iff₀ hpos).mp hn
      linarith
    have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : Metric.sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hwnorm_pos.le), inv_mul_cancel₀ hwnorm_pos.ne']⟩
    have huP : u.1 ∈ polarCone C := (polarCone C).smul_mem hwP (inv_nonneg.mpr hwnorm_pos.le)
    have hu_cl : u ∈ closure (omegaDualCone C) := by
      rw [closure_omegaDualCone_eq hsal]
      exact huP
    have hsupp_le : pseudoSupportFun K u.1 ≤ ‖w‖⁻¹ * γ := by
      refine (pseudoSupportFun_le_iff hK.nonempty hK.subset huP).mpr fun z hz ↦ ?_
      dsimp [u]
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hwK z hz).le (inv_nonneg.mpr hwnorm_pos.le)
    have hy_le : ⟪y, u.1⟫ ≤ -absPseudoSupportFun K u.1 :=
      (mem_closedWulffShape.mp hy).2 u hu_cl
    rw [absPseudoSupportFun_def, neg_neg] at hy_le
    have hy_gt : ‖w‖⁻¹ * γ < ⟪y, u.1⟫ := by
      rw [real_inner_comm]
      dsimp [u]
      rw [real_inner_smul_left]
      exact mul_lt_mul_of_pos_left hwy (inv_pos.mpr hwnorm_pos)
    linarith
  · rw [closedWulffShape_def, ← coneTrunc_eq_coneWulffShape]
    refine subset_coneTrunc hK.subset fun u hu ↦ ?_
    rw [closure_omegaDualCone_eq hsal] at hu
    exact hu

/-- Inequality `(nV2)`: whenever $[f]$ is nonempty, $f(u) \le \overline{h}_{[f]}(u)$ for all
$u \in \mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem le_absPseudoSupportFun_closedWulffShape [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hne : (closedWulffShape C f).Nonempty)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    f u ≤ absPseudoSupportFun (closedWulffShape C f) u.1 := by
  rw [closedWulffShape_def] at hne ⊢
  refine le_absPseudoSupportFun_coneWulffShape hne hu ?_
  rw [closure_omegaDualCone_eq hsal] at hu
  exact hu

/-! ### Section 2: Radial formula and outer unit normals of closed-domain Wulff shapes -/

/-- Inequality `(3.3)`: $f(u) \le |\langle \varrho_{[f]}(v)v, u \rangle|$ for all
$v \in \Omega_C$ and $u \in \mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem le_abs_inner_closedWulffShape [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f (closure (omegaDualCone C)))
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    (hf_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f u₀)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    f u ≤ |⟪pseudoRadialMap (closedWulffShape C f) v, u.1⟫| := by
  have hW := isCPseudoCone_closedWulffShape hsal hint hf_cont hf_nonneg hf_pos
  exact (le_absPseudoSupportFun_closedWulffShape hsal hW.nonempty hu).trans
    (absPseudoSupportFun_le_abs_inner hW hv hu)

/-- Inequality `(3.3a)`: $f(u) / |\langle v, u \rangle| \le \varrho_{[f]}(v)$ for all
$v \in \Omega_C$ and $u \in \mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem div_le_pseudoRadialFun_closedWulffShape [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f (closure (omegaDualCone C)))
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    (hf_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f u₀)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    f u / |⟪v.1, u.1⟫| ≤ pseudoRadialFun (closedWulffShape C f) v.1 := by
  have hW := isCPseudoCone_closedWulffShape hsal hint hf_cont hf_nonneg hf_pos
  have hr_pos : 0 < pseudoRadialFun (closedWulffShape C f) v.1 :=
    pseudoRadialFun_pos_of_mem_omegaCone' hW hv
  have hden_pos : 0 < |⟪v.1, u.1⟫| :=
    abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone hsal hv hu
  have hle := le_abs_inner_closedWulffShape hsal hint hf_cont hf_nonneg hf_pos hv hu
  rw [pseudoRadialMap_def, real_inner_smul_left, abs_mul, abs_of_pos hr_pos] at hle
  exact (div_le_iff₀ hden_pos).mpr hle

/-- Attainment of the maximum of $u \mapsto f(u) / |\langle v, u \rangle|$ on the compact set
$\mathrm{cl}\,\Omega_{C^\circ}$ for $v \in \Omega_C$. -/
theorem exists_isMaxOn_div_inner_closedWulffShape [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f (closure (omegaDualCone C)))
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    ∃ uStar ∈ closure (omegaDualCone C),
      IsMaxOn (fun u : Metric.sphere (0 : E) 1 ↦ f u / |⟪v.1, u.1⟫|)
        (closure (omegaDualCone C)) uStar := by
  have hcl_ne : (closure (omegaDualCone C)).Nonempty := by
    have : Nontrivial E := ⟨⟨v.1, 0, ne_zero_of_mem_sphere' v⟩⟩
    obtain ⟨q, hq⟩ := interior_polarCone_nonempty_of_salient hsal
    have hq_ex : ∃ q' ∈ interior (polarCone C : Set E), q' ≠ 0 := by
      by_cases hq0 : q = 0
      · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hq)
        obtain ⟨w, hw0⟩ := exists_ne (0 : E)
        refine ⟨(r / (2 * ‖w‖)) • w, hball ?_,
          smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).ne' hw0⟩
        rw [Metric.mem_ball, hq0, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).le,
          div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]
        linarith
      · exact ⟨q, hq, hq0⟩
    obtain ⟨q', hq'_int, hq'0⟩ := hq_ex
    let u' : Metric.sphere (0 : E) 1 := ⟨‖q'‖⁻¹ • q', by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q')),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq'0)]⟩
    have hu'_mem : u' ∈ omegaDualCone C := by
      rw [omegaDualCone_eq_omegaCone_polarCone, mem_omegaCone]
      refine interior_maximal (by
        rintro _ ⟨z, hz, rfl⟩
        exact (polarCone C).smul_mem (interior_subset hz) (inv_nonneg.mpr (norm_nonneg q')))
        ((Homeomorph.smulOfNeZero (‖q'‖⁻¹) (inv_ne_zero (norm_ne_zero_iff.mpr hq'0))).isOpenMap
          _ isOpen_interior) ⟨q', hq'_int, rfl⟩
    exact ⟨u', subset_closure hu'_mem⟩
  have hden_cont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ |⟪v.1, u.1⟫|)
      (closure (omegaDualCone C)) :=
    (continuous_const.inner continuous_subtype_val).abs.continuousOn
  have hq_cont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ f u / |⟪v.1, u.1⟫|)
      (closure (omegaDualCone C)) :=
    hf_cont.div hden_cont fun u hu ↦
      (abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone hsal hv hu).ne'
  exact (isCompact_closure_omegaDualCone C).exists_isMaxOn hcl_ne hq_cont

/-- Identity `(3.3b)` and outer-normal characterization for maximizers: if
$u_* \in \mathrm{cl}\,\Omega_{C^\circ}$ maximizes $u \mapsto f(u) / |\langle v, u \rangle|$ on
$\mathrm{cl}\,\Omega_{C^\circ}$, then $\varrho_{[f]}(v) = f(u_*) / |\langle v, u_* \rangle|$,
$f(u_*) = |\langle \varrho_{[f]}(v)v, u_* \rangle|$, and $u_*$ is an outer unit normal of $[f]$ at
$\varrho_{[f]}(v)v$. -/
theorem pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f (closure (omegaDualCone C)))
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    (hf_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f u₀)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {uStar : Metric.sphere (0 : E) 1} (huStar : uStar ∈ closure (omegaDualCone C))
    (hmax : IsMaxOn (fun u : Metric.sphere (0 : E) 1 ↦ f u / |⟪v.1, u.1⟫|)
      (closure (omegaDualCone C)) uStar) :
    pseudoRadialFun (closedWulffShape C f) v.1 = f uStar / |⟪v.1, uStar.1⟫| ∧
      f uStar = |⟪pseudoRadialMap (closedWulffShape C f) v, uStar.1⟫| ∧
      IsPseudoOuterNormal (closedWulffShape C f)
        (pseudoRadialMap (closedWulffShape C f) v) uStar.1 := by
  have hW := isCPseudoCone_closedWulffShape hsal hint hf_cont hf_nonneg hf_pos
  obtain ⟨u₀, hu₀, hfu₀⟩ := hf_pos
  have hden₀ : 0 < |⟪v.1, u₀.1⟫| :=
    abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone hsal hv hu₀
  have hdenStar : 0 < |⟪v.1, uStar.1⟫| :=
    abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone hsal hv huStar
  set rStar : ℝ := f uStar / |⟪v.1, uStar.1⟫|
  have hrStar_pos : 0 < rStar :=
    lt_of_lt_of_le (div_pos hfu₀ hden₀) (hmax hu₀)
  have hfuStar_pos : 0 < f uStar := (div_pos_iff_of_pos_right hdenStar).mp hrStar_pos
  have hrStar_mem : rStar • v.1 ∈ closedWulffShape C f := by
    rw [mem_closedWulffShape_iff_abs_inner hsal]
    refine ⟨C.smul_mem (interior_subset hv) hrStar_pos.le, fun u hu ↦ ?_⟩
    have hden_u : 0 < |⟪v.1, u.1⟫| :=
      abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone hsal hv hu
    have hqu : f u / |⟪v.1, u.1⟫| ≤ rStar := hmax hu
    rw [real_inner_smul_left, abs_mul, abs_of_pos hrStar_pos]
    exact (div_le_iff₀ hden_u).mp hqu
  have hr_le : pseudoRadialFun (closedWulffShape C f) v.1 ≤ rStar :=
    (smul_mem_iff_pseudoRadialFun_le hW.isPseudoCone
      (omegaCone_subset_omegaConeSet hW hv) hrStar_pos).mp hrStar_mem
  have hr_ge : rStar ≤ pseudoRadialFun (closedWulffShape C f) v.1 :=
    div_le_pseudoRadialFun_closedWulffShape hsal hint hf_cont hf_nonneg ⟨u₀, hu₀, hfu₀⟩ hv huStar
  have hr_eq : pseudoRadialFun (closedWulffShape C f) v.1 = rStar := le_antisymm hr_le hr_ge
  have hf_eq : f uStar = |⟪pseudoRadialMap (closedWulffShape C f) v, uStar.1⟫| := by
    rw [pseudoRadialMap_def, real_inner_smul_left, abs_mul,
      abs_of_pos (pseudoRadialFun_pos_of_mem_omegaCone' hW hv), hr_eq]
    dsimp [rStar]
    exact (div_mul_cancel₀ (f uStar) hdenStar.ne').symm
  have hsup_eq : absPseudoSupportFun (closedWulffShape C f) uStar.1 = f uStar := by
    refine le_antisymm ?_ (le_absPseudoSupportFun_closedWulffShape hsal hW.nonempty huStar)
    rw [hf_eq]
    exact absPseudoSupportFun_le_abs_inner hW hv huStar
  have hnor : IsPseudoOuterNormal (closedWulffShape C f)
      (pseudoRadialMap (closedWulffShape C f) v) uStar.1 := by
    rw [pseudoRadialMap_def, ← inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff hW hv huStar,
      hsup_eq, hr_eq]
    dsimp [rStar]
    field_simp [hrStar_pos.ne', hdenStar.ne', hfuStar_pos.ne']
  exact ⟨hr_eq, hf_eq, hnor⟩

/-- Sufficiency of equality in `(3.3b)` for being an outer unit normal: if
$u_* \in \mathrm{cl}\,\Omega_{C^\circ}$ satisfies
$\varrho_{[f]}(v) = f(u_*) / |\langle v, u_* \rangle|$, then $u_*$ is an outer unit normal of $[f]$
at $\varrho_{[f]}(v)v$. -/
theorem isPseudoOuterNormal_of_div_eq_pseudoRadialFun [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f (closure (omegaDualCone C)))
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    (hf_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f u₀)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {uStar : Metric.sphere (0 : E) 1} (huStar : uStar ∈ closure (omegaDualCone C))
    (heq : pseudoRadialFun (closedWulffShape C f) v.1 = f uStar / |⟪v.1, uStar.1⟫|) :
    IsPseudoOuterNormal (closedWulffShape C f)
      (pseudoRadialMap (closedWulffShape C f) v) uStar.1 := by
  have hmax : IsMaxOn (fun u : Metric.sphere (0 : E) 1 ↦ f u / |⟪v.1, u.1⟫|)
      (closure (omegaDualCone C)) uStar := fun u hu ↦ by
    dsimp only
    rw [← heq]
    exact div_le_pseudoRadialFun_closedWulffShape hsal hint hf_cont hf_nonneg hf_pos hv hu
  exact (pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn hsal hint hf_cont hf_nonneg hf_pos
    hv huStar hmax).2.2

/-- At every smooth direction $v \in \Omega_C \setminus \eta_{[f]}$, the unique outer unit normal
$u_0 = \alpha_{[f]}(v)$ satisfies
$\varrho_{[f]}(v) = f(u_0) / |\langle v, u_0 \rangle|$ and
$f(u_0) = |\langle \varrho_{[f]}(v)v, u_0 \rangle|$. -/
theorem div_eq_pseudoRadialFun_of_notMem_singularRadialDirs [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf_cont : ContinuousOn f (closure (omegaDualCone C)))
    (hf_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f u)
    (hf_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f u₀)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    (hns : v ∉ singularRadialDirs (closedWulffShape C f)) :
    pseudoRadialFun (closedWulffShape C f) v.1 =
        f (radialGaussMapPC (closedWulffShape C f) v) /
          |⟪v.1, (radialGaussMapPC (closedWulffShape C f) v).1⟫| ∧
      f (radialGaussMapPC (closedWulffShape C f) v) =
        |⟪pseudoRadialMap (closedWulffShape C f) v,
          (radialGaussMapPC (closedWulffShape C f) v).1⟫| := by
  have hW := isCPseudoCone_closedWulffShape hsal hint hf_cont hf_nonneg hf_pos
  have : Nontrivial E := ⟨⟨v.1, 0, ne_zero_of_mem_sphere' v⟩⟩
  obtain ⟨uStar, huStar, hmax⟩ := exists_isMaxOn_div_inner_closedWulffShape hsal hf_cont hv
  obtain ⟨hr_eq, hf_eq, hnor⟩ :=
    pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn hsal hint hf_cont hf_nonneg hf_pos
      hv huStar hmax
  have hu_eq : uStar = radialGaussMapPC (closedWulffShape C f) v := by
    rw [radialGaussMapPC_def]
    exact eq_sphericalImageMap_of_isPseudoOuterNormal
      ⟨pseudoRadialMap_mem_frontier hW.isPseudoCone (omegaCone_subset_omegaConeSet hW hv), hns⟩
      hnor
  rw [← hu_eq]
  exact ⟨hr_eq, hf_eq⟩

/-! ### Section 3: Radial convergence of closed-domain Wulff shapes -/

/-- If continuous nonnegative functions $f_j$ on $\mathrm{cl}\,\Omega_{C^\circ}$ (none
identically zero) converge uniformly on $\mathrm{cl}\,\Omega_{C^\circ}$ to a continuous
nonnegative function $f_0$ not identically zero, then $\varrho_{[f_j]}(v) \to \varrho_{[f_0]}(v)$
for every $v \in \Omega_C$. -/
theorem tendsto_pseudoRadialFun_closedWulffShape [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {fseq : ℕ → Metric.sphere (0 : E) 1 → ℝ} {f₀ : Metric.sphere (0 : E) 1 → ℝ}
    (hfseq_cont : ∀ j, ContinuousOn (fseq j) (closure (omegaDualCone C)))
    (hfseq_nonneg : ∀ j, ∀ u ∈ closure (omegaDualCone C), 0 ≤ fseq j u)
    (hfseq_pos : ∀ j, ∃ u₀ ∈ closure (omegaDualCone C), 0 < fseq j u₀)
    (hf₀_cont : ContinuousOn f₀ (closure (omegaDualCone C)))
    (hf₀_nonneg : ∀ u ∈ closure (omegaDualCone C), 0 ≤ f₀ u)
    (hf₀_pos : ∃ u₀ ∈ closure (omegaDualCone C), 0 < f₀ u₀)
    (hunif : TendstoUniformlyOn fseq f₀ atTop (closure (omegaDualCone C)))
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    Tendsto (fun j ↦ pseudoRadialFun (closedWulffShape C (fseq j)) v.1)
      atTop (nhds (pseudoRadialFun (closedWulffShape C f₀) v.1)) := by
  obtain ⟨u₀, hu₀, hfu₀⟩ := hf₀_pos
  have hcl_ne : (closure (omegaDualCone C)).Nonempty := ⟨u₀, hu₀⟩
  have hden_cont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ |⟪v.1, u.1⟫|)
      (closure (omegaDualCone C)) :=
    (continuous_const.inner continuous_subtype_val).abs.continuousOn
  obtain ⟨uMin, huMin, hmin⟩ :=
    (isCompact_closure_omegaDualCone C).exists_isMinOn hcl_ne hden_cont
  set m : ℝ := |⟪v.1, uMin.1⟫|
  have hm_pos : 0 < m :=
    abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone hsal hv huMin
  obtain ⟨u_0, hu_0, hmax_0⟩ :=
    exists_isMaxOn_div_inner_closedWulffShape hsal hf₀_cont hv
  have hr₀_eq : pseudoRadialFun (closedWulffShape C f₀) v.1 = f₀ u_0 / |⟪v.1, u_0.1⟫| :=
    (pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn hsal hint hf₀_cont hf₀_nonneg
      ⟨u₀, hu₀, hfu₀⟩ hv hu_0 hmax_0).1
  choose uMax huMax hmaxSeq using fun j ↦
    exists_isMaxOn_div_inner_closedWulffShape hsal (hfseq_cont j) hv
  have hrj_eq : ∀ j,
      pseudoRadialFun (closedWulffShape C (fseq j)) v.1 = fseq j (uMax j) / |⟪v.1, (uMax j).1⟫| :=
    fun j ↦ (pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn hsal hint (hfseq_cont j)
      (hfseq_nonneg j) (hfseq_pos j) hv (huMax j) (hmaxSeq j)).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (m * (ε / 2))
    (mul_pos hm_pos (half_pos hε))] with j hj
  have hstep : ∀ u ∈ closure (omegaDualCone C),
      abs ((fseq j u - f₀ u) / |⟪v.1, u.1⟫|) < ε / 2 := by
    intro u hu
    have hden_u : 0 < |⟪v.1, u.1⟫| :=
      abs_inner_pos_of_mem_omegaCone_mem_closure_omegaDualCone hsal hv hu
    have hm_le : m ≤ |⟪v.1, u.1⟫| := hmin hu
    have hdiff : |fseq j u - f₀ u| < m * (ε / 2) := by
      simpa [Real.dist_eq, abs_sub_comm] using hj u hu
    rw [abs_div, abs_of_pos hden_u, div_lt_iff₀ hden_u]
    calc |fseq j u - f₀ u| < m * (ε / 2) := hdiff
      _ ≤ |⟪v.1, u.1⟫| * (ε / 2) := mul_le_mul_of_nonneg_right hm_le (half_pos hε).le
      _ = (ε / 2) * |⟪v.1, u.1⟫| := mul_comm _ _
  have hupper : pseudoRadialFun (closedWulffShape C (fseq j)) v.1 ≤
      pseudoRadialFun (closedWulffShape C f₀) v.1 + ε / 2 := by
    rw [hrj_eq j, hr₀_eq]
    have h1 := (abs_lt.mp (hstep (uMax j) (huMax j))).2
    rw [sub_div] at h1
    have h2 : f₀ (uMax j) / |⟪v.1, (uMax j).1⟫| ≤ f₀ u_0 / |⟪v.1, u_0.1⟫| := hmax_0 (huMax j)
    linarith
  have hlower : pseudoRadialFun (closedWulffShape C f₀) v.1 - ε / 2 ≤
      pseudoRadialFun (closedWulffShape C (fseq j)) v.1 := by
    rw [hrj_eq j, hr₀_eq]
    have h1 := (abs_lt.mp (hstep u_0 hu_0)).1
    rw [sub_div] at h1
    have h2 : fseq j u_0 / |⟪v.1, u_0.1⟫| ≤ fseq j (uMax j) / |⟪v.1, (uMax j).1⟫| :=
      hmaxSeq j hu_0
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end ClosedWulff

end Papers.arxiv_2601_06594
