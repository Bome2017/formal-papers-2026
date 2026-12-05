module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.EntropyContinuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Devil's Staircases for Negative-Doubling Dimension, EDLM Entropy, and Affine Rescaling

This module completes, in Lean under standard Lean axioms, the main devil's staircase theorems
and remaining geometric remarks of the paper:

1. **Devil's staircase predicate (`IsDevilsStaircaseOn`)**: continuous, monotone (nondecreasing or
   nonincreasing, including constant maps), and locally constant relative to the domain outside a
   Lebesgue-null subset, together with reflection transfer under $R(x) = 1 - x$.
2. **Negative-doubling Hausdorff dimension staircases**: for fixed
   $a \in (0, 1 / 2]$, $b \mapsto \eta(a, b) = \dim_{\mathrm{H}} S_{-2}(a, b)$ is a nonincreasing
   devil's staircase on $[1 / 2, 1)$; by reflection invariance of $T_{-2}$, for fixed
   $b \in [1 / 2, 1)$, $a \mapsto \eta(a, b)$ is a nondecreasing devil's staircase on $(0, 1 / 2]$.
3. **EDLM entropy staircases**: for every
   $f \in \mathrm{EDLM}$ with critical point $c$, under `PullbackNullCondition` `(P)` the entropy
   map $b \mapsto h_{\mathrm{top}}(S_f(a, b))$ is a devil's staircase on $[c, 1)$ for fixed
   $a \in (0, c]$ (and similarly in $a \in (0, c]$ for fixed $b \in [c, 1)$ under `(P)` for
   $\widehat{f}$), plus unconditional piecewise-linear EDLM staircases for `piecewiseLinearEDLM`
   in both parameters.
4. **Affine endpoint extension and rescaling**: any map $g : [0, 1] \to [0, 1]$ with two continuous
   strictly decreasing branches, an upward jump at $c_0 \in (0, 1)$, and $g(0) \le 1$,
   $0 \le g(1)$ extends affinely to $[-1, 2]$ with swapped endpoints and rescales to a decreasing
   Lorenz map on $[0, 1]$ preserving the original dynamics on $[1 / 3, 2 / 3]$ up to affine
   conjugacy.

## Main declarations

* `Papers.arxiv_2610_03327.IsDevilsStaircaseOn`: paper's devil's staircase predicate.
* `Papers.arxiv_2610_03327.antitoneOn_survivorDim_right`,
  `Papers.arxiv_2610_03327.monotoneOn_survivorDim_left`,
  `Papers.arxiv_2610_03327.isDevilsStaircaseOn_survivorDim_right`,
  `Papers.arxiv_2610_03327.isDevilsStaircaseOn_survivorDim_left`: Theorem `\label{theorem2}` for
  both fixed $a \in (0, 1 / 2]$ and fixed $b \in [1 / 2, 1)$.
* `IsExpansiveDecreasingLorenzMap.isDevilsStaircaseOn_survivorEntropy_right`,
  `IsExpansiveDecreasingLorenzMap.isDevilsStaircaseOn_survivorEntropy_of_nonpos`,
  `IsExpansiveDecreasingLorenzMap.isDevilsStaircaseOn_survivorEntropy_left`:
  Corollary `\label{coco3}` under `PullbackNullCondition` `(P)` and its reflected fixed-$b$
  analogue.
* `Papers.arxiv_2610_03327.isDevilsStaircaseOn_survivorEntropy_piecewiseLinearEDLM`,
  `Papers.arxiv_2610_03327.isDevilsStaircaseOn_survivorEntropy_piecewiseLinearEDLM_left`:
  unconditional devil's staircases for `piecewiseLinearEDLM`.
* `Papers.arxiv_2610_03327.affineEndpointExtend`, `affineEndpointRescale`,
  `isDecreasingLorenzMap_affineEndpointRescale`: affine endpoint extension and rescaling to
  normalized boundary conditions $f(0) = 1$, $f(1) = 0$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1.1 (affine endpoint extension and rescaling remark): `affineEndpointExtend`,
    `affineEndpointRescale`, `isDecreasingLorenzMap_affineEndpointRescale`.
  - Section 1.2 / Section 4.4 (`\label{theorem2}` and reflected fixed-$b$ remark):
    `IsDevilsStaircaseOn`, `isDevilsStaircaseOn_survivorDim_right`,
    `isDevilsStaircaseOn_survivorDim_left`.
  - Section 1.2 / Section 5 (`\label{coco3}`, and reflected
    fixed-$b$ entropy remark):
    `IsExpansiveDecreasingLorenzMap.isDevilsStaircaseOn_survivorEntropy_right`,
    `IsExpansiveDecreasingLorenzMap.isDevilsStaircaseOn_survivorEntropy_left`,
    `isDevilsStaircaseOn_survivorEntropy_piecewiseLinearEDLM`,
    `isDevilsStaircaseOn_survivorEntropy_piecewiseLinearEDLM_left`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Devil's staircase predicate and reflection transfer -/

/-- Devil's staircase property on a set $S \subseteq \mathbb{R}$ (allowing constant maps and
either monotonicity direction): $g$ is continuous on $S$, monotone nondecreasing or nonincreasing
on $S$, and locally constant relative to $S$ outside a Lebesgue-null subset $B \subseteq S$. -/
def IsDevilsStaircaseOn (g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ContinuousOn g S ∧ (MonotoneOn g S ∨ AntitoneOn g S) ∧
    ∃ B ⊆ S, MeasureTheory.volume B = 0 ∧
      ∀ x ∈ S \ B, ∃ δ > 0, ∀ y ∈ S, |x - y| < δ → g y = g x

theorem isDevilsStaircaseOn_def (g : ℝ → ℝ) (S : Set ℝ) :
    IsDevilsStaircaseOn g S =
      (ContinuousOn g S ∧ (MonotoneOn g S ∨ AntitoneOn g S) ∧
        ∃ B ⊆ S, MeasureTheory.volume B = 0 ∧
          ∀ x ∈ S \ B, ∃ δ > 0, ∀ y ∈ S, |x - y| < δ → g y = g x) := rfl

@[simp, grind =] theorem isDevilsStaircaseOn_iff {g : ℝ → ℝ} {S : Set ℝ} :
    IsDevilsStaircaseOn g S ↔
      ContinuousOn g S ∧ (MonotoneOn g S ∨ AntitoneOn g S) ∧
        ∃ B ⊆ S, MeasureTheory.volume B = 0 ∧
          ∀ x ∈ S \ B, ∃ δ > 0, ∀ y ∈ S, |x - y| < δ → g y = g x := Iff.rfl

private theorem measurePreserving_unitReflect :
    MeasurePreserving unitReflect volume volume := by
  refine ⟨continuous_unitReflect.measurable, (Real.measure_ext_Ioo_rat fun p q ↦ ?_).symm⟩
  have hpre : unitReflect ⁻¹' Ioo (p : ℝ) (q : ℝ) = Ioo (1 - (q : ℝ)) (1 - (p : ℝ)) := by
    ext x; simp only [mem_preimage, mem_Ioo, unitReflect_apply]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [Measure.map_apply continuous_unitReflect.measurable measurableSet_Ioo, hpre,
    Real.volume_Ioo, Real.volume_Ioo,
    show (1 - (p : ℝ)) - (1 - (q : ℝ)) = (q : ℝ) - (p : ℝ) by ring]

private theorem isDevilsStaircaseOn_comp_unitReflect {g h : ℝ → ℝ} {S T : Set ℝ}
    (hg : IsDevilsStaircaseOn g T) (hST : MapsTo unitReflect S T)
    (hEq : ∀ x ∈ S, h x = g (unitReflect x)) :
    IsDevilsStaircaseOn h S := by
  obtain ⟨hg_cont, hg_mono, B_g, hBT, hB_null, hB_loc⟩ := hg
  refine ⟨(hg_cont.comp continuous_unitReflect.continuousOn hST).congr fun x hx ↦ hEq x hx,
    ?_, unitReflect ⁻¹' B_g ∩ S, inter_subset_right, ?_, ?_⟩
  · refine hg_mono.elim (fun hm ↦ Or.inr ?_) (fun ha ↦ Or.inl ?_)
    · intro x hx y hy hxy
      rw [hEq x hx, hEq y hy]
      exact hm (hST hy) (hST hx) (by simp only [unitReflect_apply]; linarith)
    · intro x hx y hy hxy
      rw [hEq x hx, hEq y hy]
      exact ha (hST hy) (hST hx) (by simp only [unitReflect_apply]; linarith)
  · obtain ⟨M, hBM, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null hB_null
    have hpre_zero : volume (unitReflect ⁻¹' M) = 0 := by
      rw [measurePreserving_unitReflect.measure_preimage hM_meas.nullMeasurableSet, hM_zero]
    exact measure_mono_null (inter_subset_left.trans (preimage_mono hBM)) hpre_zero
  · intro x ⟨hxS, hx_not⟩
    have hx_not_B : unitReflect x ∉ B_g := fun hmem ↦ hx_not ⟨hmem, hxS⟩
    obtain ⟨δ, hδ, hconst⟩ := hB_loc (unitReflect x) ⟨hST hxS, hx_not_B⟩
    refine ⟨δ, hδ, fun y hyS hxy ↦ ?_⟩
    rw [hEq y hyS, hEq x hxS]
    refine hconst (unitReflect y) (hST hyS) ?_
    simpa only [unitReflect_apply, show 1 - x - (1 - y) = -(x - y) by ring, abs_neg] using hxy

/-! ### 2. Negative-doubling Hausdorff dimension staircases -/

/-- For fixed $a \in (0, 1 / 2]$, $b \mapsto \eta(a, b)$ is antitone on $[1 / 2, 1)$. -/
theorem antitoneOn_survivorDim_right {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) :
    AntitoneOn (survivorDim a) (Ico (1 / 2) 1) :=
  fun _ hb₁ _ hb₂ h12 ↦ survivorDim_anti_right ha hb₁ hb₂ h12

/-- For fixed $b \in [1 / 2, 1)$, $a \mapsto \eta(a, b)$ is monotone nondecreasing on
$(0, 1 / 2]$. -/
theorem monotoneOn_survivorDim_left {b : ℝ} (hb : b ∈ Ico (1 / 2) 1) :
    MonotoneOn (fun a ↦ survivorDim a b) (Ioc 0 (1 / 2)) :=
  fun _ ha₁ _ ha₂ h12 ↦ survivorDim_mono_left ha₁ ha₂ hb h12

/-- Theorem `\label{theorem2}` (fixed left endpoint): for every $a \in (0, 1 / 2]$, the
negative-doubling Hausdorff dimension function
$\eta(a, \cdot) : [1 / 2, 1) \to [0, 1]$, $b \mapsto \dim_{\mathrm{H}} S_{-2}(a, b)$, is a
devil's staircase (continuous, nonincreasing, and locally constant outside a Lebesgue-null
set). -/
theorem isDevilsStaircaseOn_survivorDim_right {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) :
    IsDevilsStaircaseOn (survivorDim a) (Ico (1 / 2) 1) := by
  refine ⟨continuousOn_survivorDim_right ha, Or.inr (antitoneOn_survivorDim_right ha),
    negDoublingEntropyBifurcationSet a, fun _ hb ↦ hb.1,
    volume_negDoublingEntropyBifurcationSet_eq_zero ha.2, ?_⟩
  intro b ⟨hb, hb_not⟩
  obtain ⟨δ, hδ, hconst⟩ := exists_survivorEntropy_eq_of_notMem_geomEntropyBifurcationSet hb hb_not
  refine ⟨δ, hδ, fun b' hb' hdist ↦ ?_⟩
  rw [survivorDim_eq_survivorEntropy_div_log_two ha hb',
    survivorDim_eq_survivorEntropy_div_log_two ha hb, hconst b' hb' hdist]

/-- Theorem `\label{theorem2}` (fixed right endpoint via reflection invariance of $T_{-2}$): for
every $b \in [1 / 2, 1)$, the negative-doubling Hausdorff dimension function
$\eta(\cdot, b) : (0, 1 / 2] \to [0, 1]$, $a \mapsto \dim_{\mathrm{H}} S_{-2}(a, b)$, is a
devil's staircase (continuous, nondecreasing, and locally constant outside a Lebesgue-null set). -/
theorem isDevilsStaircaseOn_survivorDim_left {b : ℝ} (hb : b ∈ Ico (1 / 2) 1) :
    IsDevilsStaircaseOn (fun a ↦ survivorDim a b) (Ioc 0 (1 / 2)) := by
  have h1b : 1 - b ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  refine isDevilsStaircaseOn_comp_unitReflect (isDevilsStaircaseOn_survivorDim_right h1b)
    (fun a ha ↦ ⟨by simp only [unitReflect_apply]; linarith [ha.2],
      by simp only [unitReflect_apply]; linarith [ha.1]⟩)
    fun a _ ↦ (survivorDim_reflect a b).symm

/-! ### 3. EDLM devil's staircases -/

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Corollary `\label{coco3}` (fixed left endpoint): for every $f \in \mathrm{EDLM}$ with critical
point $c$ and fixed $a \in (0, c]$, if `PullbackNullCondition f c a` `(P)` holds, then
$b \mapsto h_{\mathrm{top}}(S_f(a, b))$ is a devil's staircase on $[c, 1)$ (allowing the constant
case). -/
theorem isDevilsStaircaseOn_survivorEntropy_right (hf : IsExpansiveDecreasingLorenzMap f c)
    {a : ℝ} (ha : a ∈ Ioc 0 c) (hP : PullbackNullCondition f c a) :
    IsDevilsStaircaseOn (survivorEntropy f c a) (Ico c 1) := by
  refine ⟨hf.continuousOn_survivorEntropy_right ha.2,
    Or.inr (hf.antitoneOn_survivorEntropy_right ha.2),
    geomEntropyBifurcationSet f c a, fun _ hb ↦ hb.1,
    hf.volume_geomEntropyBifurcationSet_eq_zero_of_pullbackNull ha hP, ?_⟩
  intro b ⟨hb, hb_not⟩
  exact exists_survivorEntropy_eq_of_notMem_geomEntropyBifurcationSet hb hb_not

/-- Corollary `\label{coco3}` (degenerate nonpositive left endpoint $a \le 0$): for any
$f \in \mathrm{EDLM}$ and $a \le 0$, $b \mapsto h_{\mathrm{top}}(S_f(a, b))$ vanishes identically
on $[c, 1)$ and hence is a constant devil's staircase. -/
theorem isDevilsStaircaseOn_survivorEntropy_of_nonpos (hf : IsExpansiveDecreasingLorenzMap f c)
    {a : ℝ} (ha : a ≤ 0) :
    IsDevilsStaircaseOn (survivorEntropy f c a) (Ico c 1) := by
  refine ⟨hf.continuousOn_survivorEntropy_right (ha.trans hf.isDecreasingLorenzMap.c_pos.le),
    Or.inr (hf.antitoneOn_survivorEntropy_right (ha.trans hf.isDecreasingLorenzMap.c_pos.le)),
    ∅, empty_subset _, measure_empty, ?_⟩
  intro b ⟨hb, _⟩
  refine ⟨1, zero_lt_one, fun b' hb' _ ↦ ?_⟩
  rw [hf.survivorEntropy_eq_zero_of_nonpos ha hb', hf.survivorEntropy_eq_zero_of_nonpos ha hb]

/-- Reflected fixed-right-endpoint version of Corollary `\label{coco3}`: for every
$f \in \mathrm{EDLM}$ with critical point $c$ and fixed $b \in [c, 1)$, if the reflected map
$\widehat{f}$ satisfies `PullbackNullCondition (reflectedDLM f) (1 - c) (1 - b)`, then
$a \mapsto h_{\mathrm{top}}(S_f(a, b))$ is a devil's staircase on $(0, c]$. -/
theorem isDevilsStaircaseOn_survivorEntropy_left (hf : IsExpansiveDecreasingLorenzMap f c)
    {b : ℝ} (hb : b ∈ Ico c 1) (hP : PullbackNullCondition (reflectedDLM f) (1 - c) (1 - b)) :
    IsDevilsStaircaseOn (fun a ↦ survivorEntropy f c a b) (Ioc 0 c) := by
  have h1b : 1 - b ∈ Ioc 0 (1 - c) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  refine isDevilsStaircaseOn_comp_unitReflect
    (hf.reflected.isDevilsStaircaseOn_survivorEntropy_right h1b hP)
    (fun a ha ↦ ⟨by simp only [unitReflect_apply]; linarith [ha.2],
      by simp only [unitReflect_apply]; linarith [ha.1]⟩)
    fun a _ ↦ (hf.isDecreasingLorenzMap.survivorEntropy_reflectedDLM a b).symm

end IsExpansiveDecreasingLorenzMap

/-- Unconditional devil's staircase property for negative-doubling survivor entropy
$b \mapsto h_{\mathrm{top}}(S_{-2}(a, b))$ on $[1 / 2, 1)$ for $a \in (0, 1 / 2]$. -/
theorem isDevilsStaircaseOn_survivorEntropy_negDoublingMap_right {a : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) :
    IsDevilsStaircaseOn (survivorEntropy negDoublingMap (1 / 2) a) (Ico (1 / 2) 1) :=
  isExpansiveDecreasingLorenzMap_negDoublingMap.isDevilsStaircaseOn_survivorEntropy_right ha
    (pullbackNullCondition_negDoublingMap ha)

/-- Unconditional devil's staircase property for negative-doubling survivor entropy
$a \mapsto h_{\mathrm{top}}(S_{-2}(a, b))$ on $(0, 1 / 2]$ for $b \in [1 / 2, 1)$. -/
theorem isDevilsStaircaseOn_survivorEntropy_negDoublingMap_left {b : ℝ}
    (hb : b ∈ Ico (1 / 2) 1) :
    IsDevilsStaircaseOn (fun a ↦ survivorEntropy negDoublingMap (1 / 2) a b) (Ioc 0 (1 / 2)) := by
  have h1b : 1 - b ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hP : PullbackNullCondition (reflectedDLM negDoublingMap) (1 - 1 / 2) (1 - b) := by
    rw [reflectedDLM_negDoublingMap, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact pullbackNullCondition_negDoublingMap h1b
  exact isExpansiveDecreasingLorenzMap_negDoublingMap.isDevilsStaircaseOn_survivorEntropy_left
    hb hP

/-- Example `\label{ex:edlm-linear-pullback}` staircase conclusion (fixed left endpoint): for all
slopes $1 < \beta_1, \beta_2 \le 2$ and every $a \in (0, 1 / 2)$, the survivor entropy
$b \mapsto h_{\mathrm{top}}(S_{f_{\beta_1, \beta_2}}(a, b))$ is a devil's staircase on
$[1 / 2, 1)$. -/
theorem isDevilsStaircaseOn_survivorEntropy_piecewiseLinearEDLM {β₁ β₂ a : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2)
    (ha0 : 0 < a) (hac : a < 1 / 2) :
    IsDevilsStaircaseOn (survivorEntropy (piecewiseLinearEDLM β₁ β₂) (1 / 2) a)
      (Ico (1 / 2) 1) :=
  (isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM
    hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le).isDevilsStaircaseOn_survivorEntropy_right ⟨ha0, hac.le⟩
    (pullbackNullCondition_piecewiseLinearEDLM hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le ha0 hac)

private theorem iterate_eq_of_forall_ne {f g : ℝ → ℝ} {c : ℝ}
    (heq : ∀ x ≠ c, f x = g x) (x : ℝ) :
    ∀ j : ℕ, (∀ m < j, f^[m] x ≠ c) → (∀ m < j, g^[m] x ≠ c) ∧ f^[j] x = g^[j] x
  | 0, _ => ⟨fun _ hm ↦ (Nat.not_lt_zero _ hm).elim, rfl⟩
  | j + 1, hno => by
    obtain ⟨hg_no, hj_eq⟩ :=
      iterate_eq_of_forall_ne heq x j fun m hm ↦ hno m (hm.trans (Nat.lt_succ_self j))
    have hjn : f^[j] x ≠ c := hno j (Nat.lt_succ_self j)
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm_lt | rfl
      · exact hg_no m hm_lt
      · exact hj_eq ▸ hjn
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hj_eq]
      exact heq _ hjn

private theorem precriticalSet_eq_of_eqOn_ne {f g : ℝ → ℝ} {c : ℝ}
    (heq : ∀ x ≠ c, f x = g x) :
    precriticalSet f c = precriticalSet g c := by
  rw [precriticalSet_def, precriticalSet_def]
  refine iUnion_congr fun k ↦ ?_
  ext x
  simp only [mem_precriticalLevel_iff]
  refine ⟨fun ⟨hx, hne, hfk⟩ ↦ ?_, fun ⟨hx, hne, hgk⟩ ↦ ?_⟩
  · obtain ⟨hg_no, hk_eq⟩ := iterate_eq_of_forall_ne heq x k hne
    exact ⟨hx, hg_no, hk_eq.symm.trans hfk⟩
  · obtain ⟨hf_no, hk_eq⟩ := iterate_eq_of_forall_ne (fun y hy ↦ (heq y hy).symm) x k hne
    exact ⟨hx, hf_no, hk_eq.symm.trans hgk⟩

private theorem itinerary_eq_of_eqOn_ne {f g : ℝ → ℝ} {c : ℝ}
    (heq : ∀ x ≠ c, f x = g x) {x : ℝ} (hx_not : x ∉ precriticalSet f c)
    (hx01 : x ∈ Icc 0 1) :
    itinerary f c x = itinerary g c x := by
  have hno_all : ∀ m : ℕ, f^[m] x ≠ c := by
    classical
    intro m heqm
    have hex : ∃ k : ℕ, f^[k] x = c := ⟨m, heqm⟩
    exact hx_not (mem_precriticalSet_iff.mpr ⟨Nat.find hex, hx01,
      fun j hj hfj ↦ Nat.find_min hex hj hfj, Nat.find_spec hex⟩)
  ext n
  rw [itinerary_apply, itinerary_apply,
    (iterate_eq_of_forall_ne heq x n fun m _ ↦ hno_all m).2]

private theorem lower_upper_itinerary_eq_of_eqOn_ne {f g : ℝ → ℝ} {c : ℝ}
    (hf : IsDecreasingLorenzMap f c) (hg : IsDecreasingLorenzMap g c)
    (heq : ∀ x ≠ c, f x = g x) {x : ℝ} (hx : x ∈ Icc 0 1) :
    lowerItinerary f c x = lowerItinerary g c x ∧
      upperItinerary f c x = upperItinerary g c x := by
  refine ⟨?_, ?_⟩
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [hf.lowerItinerary_zero, hg.lowerItinerary_zero]
    · ext i
      have htend_f :=
        ((continuous_apply i).tendsto _).comp (hf.tendsto_itinerary_nhdsLT ⟨hx_pos, hx.2⟩)
      have htend_g :=
        ((continuous_apply i).tendsto _).comp (hg.tendsto_itinerary_nhdsLT ⟨hx_pos, hx.2⟩)
      obtain ⟨u₁, hu₁, hsub₁⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx_pos).mp
        (htend_f ((isOpen_discrete ({_} : Set Sym)).mem_nhds rfl))
      obtain ⟨u₂, hu₂, hsub₂⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx_pos).mp
        (htend_g ((isOpen_discrete ({_} : Set Sym)).mem_nhds rfl))
      rw [mem_Iio] at hu₁ hu₂
      let u := max (max u₁ u₂) 0
      have hux : u < x := max_lt (max_lt hu₁ hu₂) hx_pos
      obtain ⟨z, hzIoo, hz_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet hux
      have hz01 : z ∈ Icc 0 1 := ⟨(le_max_right _ _).trans hzIoo.1.le, hzIoo.2.le.trans hx.2⟩
      have hz1 : z ∈ Ioo u₁ x :=
        ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hzIoo.1, hzIoo.2⟩
      have hz2 : z ∈ Ioo u₂ x :=
        ⟨((le_max_right _ _).trans (le_max_left _ _)).trans_lt hzIoo.1, hzIoo.2⟩
      have hval1 := hsub₁ hz1
      have hval2 := hsub₂ hz2
      simp only [Function.comp_apply, mem_preimage, mem_singleton_iff] at hval1 hval2
      rw [← hval1, ← hval2, itinerary_eq_of_eqOn_ne heq hz_not hz01]
  · rcases hx.2.eq_or_lt with rfl | hx_lt1
    · rw [hf.upperItinerary_one, hg.upperItinerary_one]
    · ext i
      have htend_f :=
        ((continuous_apply i).tendsto _).comp (hf.tendsto_itinerary_nhdsGT ⟨hx.1, hx_lt1⟩)
      have htend_g :=
        ((continuous_apply i).tendsto _).comp (hg.tendsto_itinerary_nhdsGT ⟨hx.1, hx_lt1⟩)
      obtain ⟨u₁, hu₁, hsub₁⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx_lt1).mp
        (htend_f ((isOpen_discrete ({_} : Set Sym)).mem_nhds rfl))
      obtain ⟨u₂, hu₂, hsub₂⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx_lt1).mp
        (htend_g ((isOpen_discrete ({_} : Set Sym)).mem_nhds rfl))
      rw [mem_Ioi] at hu₁ hu₂
      let v := min (min u₁ u₂) 1
      have hxv : x < v := lt_min (lt_min hu₁ hu₂) hx_lt1
      obtain ⟨z, hzIoo, hz_not⟩ := hf.nonempty_Ioo_sdiff_precriticalSet hxv
      have hz01 : z ∈ Icc 0 1 := ⟨hx.1.trans hzIoo.1.le, hzIoo.2.le.trans (min_le_right _ _)⟩
      have hz1 : z ∈ Ioo x u₁ :=
        ⟨hzIoo.1, hzIoo.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hz2 : z ∈ Ioo x u₂ :=
        ⟨hzIoo.1, hzIoo.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
      have hval1 := hsub₁ hz1
      have hval2 := hsub₂ hz2
      simp only [Function.comp_apply, mem_preimage, mem_singleton_iff] at hval1 hval2
      rw [← hval1, ← hval2, itinerary_eq_of_eqOn_ne heq hz_not hz01]

/-- Reflected fixed-right-endpoint staircase for `piecewiseLinearEDLM`: for all $1 < \beta_1,
\beta_2 \le 2$ and every
$b \in (1 / 2, 1)$, the survivor entropy
$a \mapsto h_{\mathrm{top}}(S_{f_{\beta_1, \beta_2}}(a, b))$ is a devil's staircase on
$(0, 1 / 2]$. -/
theorem isDevilsStaircaseOn_survivorEntropy_piecewiseLinearEDLM_left {β₁ β₂ b : ℝ}
    (hβ₁_gt : 1 < β₁) (hβ₁_le : β₁ ≤ 2) (hβ₂_gt : 1 < β₂) (hβ₂_le : β₂ ≤ 2)
    (hb : b ∈ Ioo (1 / 2 : ℝ) 1) :
    IsDevilsStaircaseOn (fun a ↦ survivorEntropy (piecewiseLinearEDLM β₁ β₂) (1 / 2) a b)
      (Ioc 0 (1 / 2)) := by
  have hf := isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM hβ₁_gt hβ₁_le hβ₂_gt hβ₂_le
  have hg := isExpansiveDecreasingLorenzMap_piecewiseLinearEDLM hβ₂_gt hβ₂_le hβ₁_gt hβ₁_le
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  have h1b_lt : 1 - b < 1 / 2 := by linarith [hb.1]
  have heq : ∀ x ≠ (1 / 2 : ℝ),
      reflectedDLM (piecewiseLinearEDLM β₁ β₂) x = piecewiseLinearEDLM β₂ β₁ x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [reflectedDLM_apply, piecewiseLinearEDLM_of_gt (by linarith),
        piecewiseLinearEDLM_of_lt hlt]
      ring
    · rw [reflectedDLM_apply, piecewiseLinearEDLM_of_lt (by linarith),
        piecewiseLinearEDLM_of_gt hgt]
      ring
  have hc_eq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hhref : IsDecreasingLorenzMap (reflectedDLM (piecewiseLinearEDLM β₁ β₂)) (1 / 2) := by
    simpa only [hc_eq] using hf.isDecreasingLorenzMap.reflected
  have hP_g : PullbackNullCondition (piecewiseLinearEDLM β₂ β₁) (1 / 2) (1 - b) :=
    pullbackNullCondition_piecewiseLinearEDLM hβ₂_gt hβ₂_le hβ₁_gt hβ₁_le h1b_pos h1b_lt
  have hP_ref :
      PullbackNullCondition (reflectedDLM (piecewiseLinearEDLM β₁ β₂)) (1 - 1 / 2) (1 - b) := by
    rw [hc_eq]
    rw [pullbackNullCondition_iff] at hP_g ⊢
    have hlow : lowerItinerary (reflectedDLM (piecewiseLinearEDLM β₁ β₂)) (1 / 2) (1 - b) =
        lowerItinerary (piecewiseLinearEDLM β₂ β₁) (1 / 2) (1 - b) :=
      (lower_upper_itinerary_eq_of_eqOn_ne hhref hg.isDecreasingLorenzMap heq
        ⟨h1b_pos.le, h1b_lt.le.trans (by norm_num)⟩).1
    have hset :
        {t ∈ Ico (1 / 2) 1 |
          paramTransfer (reflectedDLM (piecewiseLinearEDLM β₁ β₂)) (1 / 2) t ∈
            negDoublingBifurcationSet (piNegTwo
              (lowerItinerary (reflectedDLM (piecewiseLinearEDLM β₁ β₂)) (1 / 2) (1 - b)))} =
        {t ∈ Ico (1 / 2) 1 |
          paramTransfer (piecewiseLinearEDLM β₂ β₁) (1 / 2) t ∈
            negDoublingBifurcationSet (piNegTwo
              (lowerItinerary (piecewiseLinearEDLM β₂ β₁) (1 / 2) (1 - b)))} := by
      ext t; simp only [mem_ofPred_eq, hlow]
      refine and_congr_right fun ht ↦ ?_
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2.le⟩
      have hupp : upperItinerary (reflectedDLM (piecewiseLinearEDLM β₁ β₂)) (1 / 2) t =
          upperItinerary (piecewiseLinearEDLM β₂ β₁) (1 / 2) t :=
        (lower_upper_itinerary_eq_of_eqOn_ne hhref hg.isDecreasingLorenzMap heq ht01).2
      rw [paramTransfer_apply, paramTransfer_apply, hupp]
    rwa [hset]
  exact hf.isDevilsStaircaseOn_survivorEntropy_left ⟨hb.1.le, hb.2⟩ hP_ref

/-! ### 4. Affine endpoint extension and rescaling (`revised.tex:186-194`) -/

/-- Affine extension of a decreasing branch map $g : [0, 1] \to [0, 1]$ to $[-1, 2]$ mapping
$-1 \mapsto 2$ and $2 \mapsto -1$ affinely across the boundary segments $[-1, 0]$ and $[1, 2]$. -/
noncomputable def affineEndpointExtend (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then g 0 - (2 - g 0) * x
  else if x ≤ 1 then g x
  else g 1 - (g 1 + 1) * (x - 1)

theorem affineEndpointExtend_def (g : ℝ → ℝ) (x : ℝ) :
    affineEndpointExtend g x =
      if x < 0 then g 0 - (2 - g 0) * x
      else if x ≤ 1 then g x
      else g 1 - (g 1 + 1) * (x - 1) := rfl

/-- Unit-interval affine rescaling $f(t) = (G(3t - 1) + 1) / 3$ normalizing `affineEndpointExtend g`
to $[0, 1]$ with $f(0) = 1$, $f(1) = 0$. -/
noncomputable def affineEndpointRescale (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (affineEndpointExtend g (3 * t - 1) + 1) / 3

theorem affineEndpointRescale_def (g : ℝ → ℝ) (t : ℝ) :
    affineEndpointRescale g t = (affineEndpointExtend g (3 * t - 1) + 1) / 3 := rfl

@[simp] theorem affineEndpointRescale_conj (g : ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    affineEndpointRescale g ((x + 1) / 3) = (g x + 1) / 3 := by
  rw [affineEndpointRescale_def, show 3 * ((x + 1) / 3) - 1 = x by ring,
    affineEndpointExtend_def, ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]

private theorem sInf_affine_image {S : Set ℝ} (hS_ne : S.Nonempty) (hS_bdd : BddBelow S) :
    sInf ((fun y : ℝ ↦ (y + 1) / 3) '' S) = (sInf S + 1) / 3 := by
  have hbdd_im : BddBelow ((fun y : ℝ ↦ (y + 1) / 3) '' S) :=
    ⟨(hS_bdd.some + 1) / 3, by rintro _ ⟨w, hw, rfl⟩; linarith [hS_bdd.some_mem hw]⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : sInf S < sInf S + 3 * ε)
    have hle := csInf_le hbdd_im (mem_image_of_mem (fun y : ℝ ↦ (y + 1) / 3) hyS)
    linarith
  · exact le_csInf (hS_ne.image _) fun _ ⟨y, hyS, hy_eq⟩ ↦ by
      rw [← hy_eq]; linarith [csInf_le hS_bdd hyS]

private theorem sSup_affine_image {S : Set ℝ} (hS_ne : S.Nonempty) (hS_bdd : BddAbove S) :
    sSup ((fun y : ℝ ↦ (y + 1) / 3) '' S) = (sSup S + 1) / 3 := by
  have hbdd_im : BddAbove ((fun y : ℝ ↦ (y + 1) / 3) '' S) :=
    ⟨(hS_bdd.some + 1) / 3, by rintro _ ⟨w, hw, rfl⟩; linarith [hS_bdd.some_mem hw]⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le (hS_ne.image _) fun _ ⟨y, hyS, hy_eq⟩ ↦ by
      rw [← hy_eq]; linarith [le_csSup hS_bdd hyS]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hyS, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : sSup S - 3 * ε < sSup S)
    have hle := le_csSup hbdd_im (mem_image_of_mem (fun y : ℝ ↦ (y + 1) / 3) hyS)
    linarith

/-- Affine endpoint extension and rescaling (`revised.tex:186-194`): any map $g : [0, 1] \to [0, 1]$
continuous and strictly decreasing on $[0, c_0)$ and $(c_0, 1]$ with an upward jump
$\lim_{x \uparrow c_0} g(x) < \lim_{x \downarrow c_0} g(x)$ (in particular when $g(0) < 1$ and
$g(1) > 0$) rescales via `affineEndpointRescale g` to a decreasing Lorenz map on $[0, 1]$ with
critical point $c = (c_0 + 1) / 3$, satisfying $f(0) = 1$, $f(1) = 0$, invariance of
$[1 / 3, 2 / 3]$, and affine semiconjugacy $\varphi(g(x)) = f(\varphi(x))$ via
$\varphi(x) = (x + 1) / 3$ on $[0, 1]$. -/
theorem isDecreasingLorenzMap_affineEndpointRescale {g : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : c₀ ∈ Ioo 0 1) (hg_maps : MapsTo g (Icc 0 1) (Icc 0 1))
    (hg_contL : ContinuousOn g (Ico 0 c₀)) (hg_antiL : StrictAntiOn g (Ico 0 c₀))
    (hg_contR : ContinuousOn g (Ioc c₀ 1)) (hg_antiR : StrictAntiOn g (Ioc c₀ 1))
    (hg_jump : limLeft g c₀ < limRight g c₀) :
    let f := affineEndpointRescale g
    let c := (c₀ + 1) / 3
    IsDecreasingLorenzMap f c ∧
      MapsTo f (Icc (1 / 3) (2 / 3)) (Icc (1 / 3) (2 / 3)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, f ((x + 1) / 3) = (g x + 1) / 3 := by
  let G := affineEndpointExtend g
  let f := affineEndpointRescale g
  let c := (c₀ + 1) / 3
  have hg0 : g 0 ∈ Icc 0 1 := hg_maps ⟨le_rfl, zero_le_one⟩
  have hg1 : g 1 ∈ Icc 0 1 := hg_maps ⟨zero_le_one, le_rfl⟩
  have hG_maps : MapsTo G (Icc (-1) 2) (Icc (-1) 2) := by
    intro x hx
    rw [mem_Icc]
    dsimp only [G, affineEndpointExtend]
    split_ifs with hx0 hx1
    · have hs : 1 ≤ 2 - g 0 := by linarith [hg0.2]
      exact ⟨by nlinarith [hg0.1, hx.1], by nlinarith [hx.1]⟩
    · have hgx := hg_maps ⟨not_lt.mp hx0, hx1⟩
      exact ⟨by linarith [hgx.1], by linarith [hgx.2]⟩
    · have hs : 1 ≤ g 1 + 1 := by linarith [hg1.1]
      exact ⟨by nlinarith [hx.2], by nlinarith [hg1.2, not_le.mp hx1]⟩
  have hG_contL : ContinuousOn G (Ico (-1) c₀) := by
    intro x hx
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hmem : Iio (0 : ℝ) ∈ 𝓝[Ico (-1) c₀] x :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hx_neg)
      have heq : G =ᶠ[𝓝[Ico (-1) c₀] x] fun y ↦ g 0 - (2 - g 0) * y := by
        filter_upwards [hmem] with y hy
        dsimp only [G, affineEndpointExtend]
        rw [ite_eq_left (mem_Iio.mp hy)]
      exact ContinuousWithinAt.congr_of_eventuallyEq
        (by fun_prop : ContinuousWithinAt (fun y : ℝ ↦ g 0 - (2 - g 0) * y) (Ico (-1) c₀) x)
        heq (by dsimp only [G, affineEndpointExtend]; rw [ite_eq_left hx_neg])
    · have hL : ContinuousWithinAt G (Iic (0 : ℝ)) 0 := by
        have heq : G =ᶠ[𝓝[Iic (0 : ℝ)] 0] fun y ↦ g 0 - (2 - g 0) * y := by
          filter_upwards [self_mem_nhdsWithin] with y (hy : y ≤ 0)
          dsimp only [G, affineEndpointExtend]
          rcases hy.eq_or_lt with rfl | hlt
          · rw [ite_eq_right (lt_irrefl _), ite_eq_left zero_le_one]; ring
          · rw [ite_eq_left hlt]
        exact ContinuousWithinAt.congr_of_eventuallyEq
          (by fun_prop : ContinuousWithinAt (fun y : ℝ ↦ g 0 - (2 - g 0) * y) (Iic 0) 0) heq
          (by dsimp only [G, affineEndpointExtend]
              rw [ite_eq_right (lt_irrefl _), ite_eq_left zero_le_one]; ring)
      have hR : ContinuousWithinAt G (Ici (0 : ℝ)) 0 := by
        have hIco : Ico 0 c₀ ∈ 𝓝[Ici (0 : ℝ)] 0 :=
          mem_nhdsWithin.mpr ⟨Iio c₀, isOpen_Iio, hc₀.1, fun _ hy ↦ ⟨hy.2, hy.1⟩⟩
        have heq : G =ᶠ[𝓝[Ici (0 : ℝ)] 0] g := by
          filter_upwards [hIco] with y hy
          dsimp only [G, affineEndpointExtend]
          rw [ite_eq_right (not_lt.mpr hy.1), ite_eq_left (hy.2.le.trans hc₀.2.le)]
        exact ((hg_contL 0 ⟨le_rfl, hc₀.1⟩).mono_of_mem_nhdsWithin hIco).congr_of_eventuallyEq heq
          (by dsimp only [G, affineEndpointExtend]
              rw [ite_eq_right (lt_irrefl _), ite_eq_left zero_le_one])
      have hU : ContinuousWithinAt G (Iic (0 : ℝ) ∪ Ici 0) 0 := hL.union hR
      rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hU
      exact hU.continuousWithinAt
    · have hmem : Ioo 0 c₀ ∈ 𝓝[Ico (-1) c₀] x :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨hx_pos, hx.2⟩)
      have heq : G =ᶠ[𝓝[Ico (-1) c₀] x] g := by
        filter_upwards [hmem] with y hy
        dsimp only [G, affineEndpointExtend]
        rw [ite_eq_right (not_lt.mpr hy.1.le), ite_eq_left (hy.2.le.trans hc₀.2.le)]
      have hc : ContinuousWithinAt g (Ioo 0 c₀) x :=
        (hg_contL x ⟨hx_pos.le, hx.2⟩).mono Ioo_subset_Ico_self
      exact (hc.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq heq
        (by dsimp only [G, affineEndpointExtend]
            rw [ite_eq_right (not_lt.mpr hx_pos.le), ite_eq_left (hx.2.le.trans hc₀.2.le)])
  have hG_antiL : StrictAntiOn G (Ico (-1) c₀) := by
    intro x hx y hy hxy
    have hGx_lt0 : ∀ z : ℝ, z < 0 → G z = g 0 - (2 - g 0) * z := fun z h ↦ by
      dsimp only [G, affineEndpointExtend]; rw [ite_eq_left h]
    have hGx_ge0 : ∀ z ∈ Ico 0 c₀, G z = g z := fun z hz ↦ by
      dsimp only [G, affineEndpointExtend]
      rw [ite_eq_right (not_lt.mpr hz.1), ite_eq_left (hz.2.le.trans hc₀.2.le)]
    rcases lt_or_ge y 0 with hy_neg | hy_nonneg
    · rw [hGx_lt0 x (hxy.trans hy_neg), hGx_lt0 y hy_neg]
      nlinarith [hg0.2]
    · rcases lt_or_ge x 0 with hx_neg | hx_nonneg
      · rw [hGx_lt0 x hx_neg, hGx_ge0 y ⟨hy_nonneg, hy.2⟩]
        rcases hy_nonneg.eq_or_lt with rfl | hy_pos
        · nlinarith [hg0.2]
        · have hgy : g y < g 0 := hg_antiL ⟨le_rfl, hc₀.1⟩ ⟨hy_pos.le, hy.2⟩ hy_pos
          linarith [show g 0 < g 0 - (2 - g 0) * x by nlinarith [hg0.2]]
      · rw [hGx_ge0 x ⟨hx_nonneg, hx.2⟩, hGx_ge0 y ⟨hy_nonneg, hy.2⟩]
        exact hg_antiL ⟨hx_nonneg, hx.2⟩ ⟨hy_nonneg, hy.2⟩ hxy
  have hG_contR : ContinuousOn G (Ioc c₀ 2) := by
    intro x hx
    rcases lt_trichotomy x 1 with hx_lt1 | rfl | hx_gt1
    · have hmem : Ioo c₀ 1 ∈ 𝓝[Ioc c₀ 2] x :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨hx.1, hx_lt1⟩)
      have heq : G =ᶠ[𝓝[Ioc c₀ 2] x] g := by
        filter_upwards [hmem] with y hy
        dsimp only [G, affineEndpointExtend]
        rw [ite_eq_right (not_lt.mpr (hc₀.1.le.trans hy.1.le)), ite_eq_left hy.2.le]
      have hc : ContinuousWithinAt g (Ioo c₀ 1) x :=
        (hg_contR x ⟨hx.1, hx_lt1.le⟩).mono Ioo_subset_Ioc_self
      exact (hc.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq heq
        (by dsimp only [G, affineEndpointExtend]
            rw [ite_eq_right (not_lt.mpr (hc₀.1.le.trans hx.1.le)), ite_eq_left hx_lt1.le])
    · have hL : ContinuousWithinAt G (Iic (1 : ℝ)) 1 := by
        have hIoc : Ioc c₀ 1 ∈ 𝓝[Iic (1 : ℝ)] 1 :=
          mem_nhdsWithin.mpr ⟨Ioi c₀, isOpen_Ioi, hc₀.2, fun _ hy ↦ ⟨hy.1, hy.2⟩⟩
        have heq : G =ᶠ[𝓝[Iic (1 : ℝ)] 1] g := by
          filter_upwards [hIoc] with y hy
          dsimp only [G, affineEndpointExtend]
          rw [ite_eq_right (not_lt.mpr (hc₀.1.le.trans hy.1.le)), ite_eq_left hy.2]
        exact ((hg_contR 1 ⟨hc₀.2, le_rfl⟩).mono_of_mem_nhdsWithin hIoc).congr_of_eventuallyEq heq
          (by dsimp only [G, affineEndpointExtend]
              rw [ite_eq_right (not_lt.mpr zero_le_one), ite_eq_left le_rfl])
      have hR : ContinuousWithinAt G (Ici (1 : ℝ)) 1 := by
        have heq : G =ᶠ[𝓝[Ici (1 : ℝ)] 1] fun y ↦ g 1 - (g 1 + 1) * (y - 1) := by
          filter_upwards [self_mem_nhdsWithin] with y (hy : 1 ≤ y)
          dsimp only [G, affineEndpointExtend]
          rcases hy.eq_or_lt with rfl | hgt
          · rw [ite_eq_right (not_lt.mpr zero_le_one), ite_eq_left le_rfl]; ring
          · rw [ite_eq_right (not_lt.mpr (zero_le_one.trans hgt.le)), ite_eq_right (not_le.mpr hgt)]
        exact ContinuousWithinAt.congr_of_eventuallyEq
          (by fun_prop : ContinuousWithinAt (fun y : ℝ ↦ g 1 - (g 1 + 1) * (y - 1)) (Ici 1) 1) heq
          (by dsimp only [G, affineEndpointExtend]
              rw [ite_eq_right (not_lt.mpr zero_le_one), ite_eq_left le_rfl]; ring)
      have hU : ContinuousWithinAt G (Iic (1 : ℝ) ∪ Ici 1) 1 := hL.union hR
      rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hU
      exact hU.continuousWithinAt
    · have hmem : Ioi (1 : ℝ) ∈ 𝓝[Ioc c₀ 2] x :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx_gt1)
      have heq : G =ᶠ[𝓝[Ioc c₀ 2] x] fun y ↦ g 1 - (g 1 + 1) * (y - 1) := by
        filter_upwards [hmem] with y hy
        dsimp only [G, affineEndpointExtend]
        rw [ite_eq_right (not_lt.mpr (zero_le_one.trans (mem_Ioi.mp hy).le)),
          ite_eq_right (not_le.mpr (mem_Ioi.mp hy))]
      exact ContinuousWithinAt.congr_of_eventuallyEq
        (by fun_prop : ContinuousWithinAt (fun y : ℝ ↦ g 1 - (g 1 + 1) * (y - 1)) (Ioc c₀ 2) x)
        heq (by dsimp only [G, affineEndpointExtend]
                rw [ite_eq_right (not_lt.mpr (zero_le_one.trans hx_gt1.le)),
                  ite_eq_right (not_le.mpr hx_gt1)])
  have hG_antiR : StrictAntiOn G (Ioc c₀ 2) := by
    intro x hx y hy hxy
    have hG_gt1 : ∀ z : ℝ, 1 < z → G z = g 1 - (g 1 + 1) * (z - 1) := fun z hz ↦ by
      dsimp only [G, affineEndpointExtend]
      rw [ite_eq_right (not_lt.mpr (zero_le_one.trans hz.le)), ite_eq_right (not_le.mpr hz)]
    have hG_le1 : ∀ z ∈ Ioc c₀ 1, G z = g z := fun z hz ↦ by
      dsimp only [G, affineEndpointExtend]
      rw [ite_eq_right (not_lt.mpr (hc₀.1.le.trans hz.1.le)), ite_eq_left hz.2]
    rcases le_or_gt y 1 with hy_le1 | hy_gt1
    · rw [hG_le1 x ⟨hx.1, hxy.le.trans hy_le1⟩, hG_le1 y ⟨hy.1, hy_le1⟩]
      exact hg_antiR ⟨hx.1, hxy.le.trans hy_le1⟩ ⟨hy.1, hy_le1⟩ hxy
    · rcases le_or_gt x 1 with hx_le1 | hx_gt1
      · rw [hG_le1 x ⟨hx.1, hx_le1⟩, hG_gt1 y hy_gt1]
        rcases hx_le1.eq_or_lt with rfl | hx_lt1
        · nlinarith [hg1.1]
        · have hgx : g 1 < g x := hg_antiR ⟨hx.1, hx_lt1.le⟩ ⟨hc₀.2, le_rfl⟩ hx_lt1
          linarith [show g 1 - (g 1 + 1) * (y - 1) < g 1 by nlinarith [hg1.1]]
      · rw [hG_gt1 x hx_gt1, hG_gt1 y hy_gt1]
        nlinarith [hg1.1]
  have hψ_L : MapsTo (fun t : ℝ ↦ 3 * t - 1) (Ico 0 c) (Ico (-1) c₀) := fun t ht ↦
    ⟨by linarith [ht.1], by dsimp [c] at ht; linarith [ht.2]⟩
  have hψ_R : MapsTo (fun t : ℝ ↦ 3 * t - 1) (Ioc c 1) (Ioc c₀ 2) := fun t ht ↦
    ⟨by dsimp [c] at ht; linarith [ht.1], by linarith [ht.2]⟩
  have hf_imgL : f '' Ico 0 c = (fun y : ℝ ↦ (y + 1) / 3) '' (G '' Ico (-1) c₀) := by
    ext z; simp only [mem_image, f, affineEndpointRescale_def]
    refine ⟨fun ⟨t, ht, htz⟩ ↦ ⟨G (3 * t - 1), ⟨3 * t - 1, hψ_L ht, rfl⟩, htz⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxz⟩ ↦ ⟨(x + 1) / 3,
        ⟨by linarith [hx.1], by dsimp [c]; linarith [hx.2]⟩,
        by rwa [show 3 * ((x + 1) / 3) - 1 = x by ring]⟩⟩
  have hf_imgR : f '' Ioc c 1 = (fun y : ℝ ↦ (y + 1) / 3) '' (G '' Ioc c₀ 2) := by
    ext z; simp only [mem_image, f, affineEndpointRescale_def]
    refine ⟨fun ⟨t, ht, htz⟩ ↦ ⟨G (3 * t - 1), ⟨3 * t - 1, hψ_R ht, rfl⟩, htz⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxz⟩ ↦ ⟨(x + 1) / 3,
        ⟨by dsimp [c]; linarith [hx.1], by linarith [hx.2]⟩,
        by rwa [show 3 * ((x + 1) / 3) - 1 = x by ring]⟩⟩
  have hbdd_GL : BddBelow (G '' Ico (-1) c₀) :=
    ⟨-1, by rintro _ ⟨y, hy, rfl⟩; exact (hG_maps ⟨hy.1, hy.2.le.trans (by linarith [hc₀.2])⟩).1⟩
  have hbdd_GR : BddAbove (G '' Ioc c₀ 2) :=
    ⟨2, by rintro _ ⟨y, hy, rfl⟩; exact (hG_maps ⟨by linarith [hc₀.1, hy.1], hy.2⟩).2⟩
  have hsInf_G : sInf (G '' Ico (-1) c₀) = limLeft g c₀ := by
    have hbdd_g : BddBelow (g '' Ico 0 c₀) :=
      ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (hg_maps ⟨hy.1, hy.2.le.trans hc₀.2.le⟩).1⟩
    have hne_g : (g '' Ico 0 c₀).Nonempty := ⟨g 0, mem_image_of_mem g ⟨le_rfl, hc₀.1⟩⟩
    have hsub_g : g '' Ico 0 c₀ ⊆ G '' Ico (-1) c₀ := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, ⟨by linarith [hy.1], hy.2⟩, ?_⟩
      dsimp only [G, affineEndpointExtend]
      rw [ite_eq_right (not_lt.mpr hy.1), ite_eq_left (hy.2.le.trans hc₀.2.le)]
    refine le_antisymm ((csInf_le_csInf hbdd_GL hne_g hsub_g).trans_eq rfl) ?_
    refine le_csInf ⟨G (-1), mem_image_of_mem G ⟨le_rfl, by linarith [hc₀.1]⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : x < 0
    · have hle_g0 : limLeft g c₀ ≤ g 0 := csInf_le hbdd_g (mem_image_of_mem g ⟨le_rfl, hc₀.1⟩)
      have hGx : G x = g 0 - (2 - g 0) * x := by
        dsimp only [G, affineEndpointExtend]; rw [ite_eq_left hx0]
      nlinarith [hg0.2]
    · have hgx : G x = g x := by
        dsimp only [G, affineEndpointExtend]
        rw [ite_eq_right hx0, ite_eq_left (hx.2.le.trans hc₀.2.le)]
      rw [hgx]
      exact csInf_le hbdd_g (mem_image_of_mem g ⟨not_lt.mp hx0, hx.2⟩)
  have hsSup_G : sSup (G '' Ioc c₀ 2) = limRight g c₀ := by
    have hbdd_g : BddAbove (g '' Ioc c₀ 1) :=
      ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (hg_maps ⟨hc₀.1.le.trans hy.1.le, hy.2⟩).2⟩
    have hne_g : (g '' Ioc c₀ 1).Nonempty := ⟨g 1, mem_image_of_mem g ⟨hc₀.2, le_rfl⟩⟩
    have hsub_g : g '' Ioc c₀ 1 ⊆ G '' Ioc c₀ 2 := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, ⟨hy.1, by linarith [hy.2]⟩, ?_⟩
      dsimp only [G, affineEndpointExtend]
      rw [ite_eq_right (not_lt.mpr (hc₀.1.le.trans hy.1.le)), ite_eq_left hy.2]
    refine le_antisymm ?_ ((csSup_le_csSup hbdd_GR hne_g hsub_g).trans_eq rfl)
    refine csSup_le ⟨G 2, mem_image_of_mem G ⟨by linarith [hc₀.2], le_rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx1 : x ≤ 1
    · have hgx : G x = g x := by
        dsimp only [G, affineEndpointExtend]
        rw [ite_eq_right (not_lt.mpr (hc₀.1.le.trans hx.1.le)), ite_eq_left hx1]
      rw [hgx]
      exact le_csSup hbdd_g (mem_image_of_mem g ⟨hx.1, hx1⟩)
    · have hle_g1 : g 1 ≤ limRight g c₀ := le_csSup hbdd_g (mem_image_of_mem g ⟨hc₀.2, le_rfl⟩)
      have hGx : G x = g 1 - (g 1 + 1) * (x - 1) := by
        dsimp only [G, affineEndpointExtend]
        rw [ite_eq_right (not_lt.mpr (zero_le_one.trans (not_le.mp hx1).le)), ite_eq_right hx1]
      nlinarith [hg1.1, not_le.mp hx1]
  have hD : IsDecreasingLorenzMap f c := by
    refine ⟨⟨by dsimp [c]; linarith [hc₀.1], by dsimp [c]; linarith [hc₀.2]⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro t ht
      have hG := hG_maps (x := 3 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨by dsimp [f, affineEndpointRescale]; linarith [hG.1],
        by dsimp [f, affineEndpointRescale]; linarith [hG.2]⟩
    · exact ((hG_contL.comp (by fun_prop) hψ_L).add continuousOn_const).div_const 3
    · intro t₁ ht₁ t₂ ht₂ h12
      have hlt := hG_antiL (hψ_L ht₁) (hψ_L ht₂) (by linarith)
      dsimp only [f, affineEndpointRescale]; linarith
    · exact ((hG_contR.comp (by fun_prop) hψ_R).add continuousOn_const).div_const 3
    · intro t₁ ht₁ t₂ ht₂ h12
      have hlt := hG_antiR (hψ_R ht₁) (hψ_R ht₂) (by linarith)
      dsimp only [f, affineEndpointRescale]; linarith
    · dsimp only [f, affineEndpointRescale, affineEndpointExtend]
      rw [show (3 : ℝ) * 0 - 1 = -1 by norm_num, ite_eq_left (by norm_num)]; ring
    · dsimp only [f, affineEndpointRescale, affineEndpointExtend]
      rw [show (3 : ℝ) * 1 - 1 = 2 by norm_num, ite_eq_right (by norm_num),
        ite_eq_right (by norm_num)]; ring
    · have hne_GL : (G '' Ico (-1) c₀).Nonempty :=
        ⟨G (-1), mem_image_of_mem G ⟨le_rfl, by linarith [hc₀.1]⟩⟩
      have hne_GR : (G '' Ioc c₀ 2).Nonempty :=
        ⟨G 2, mem_image_of_mem G ⟨by linarith [hc₀.2], le_rfl⟩⟩
      have hlimL : limLeft f c = (limLeft g c₀ + 1) / 3 := by
        rw [limLeft_def, hf_imgL, sInf_affine_image hne_GL hbdd_GL, hsInf_G]
      have hlimR : limRight f c = (limRight g c₀ + 1) / 3 := by
        rw [limRight_def, hf_imgR, sSup_affine_image hne_GR hbdd_GR, hsSup_G]
      rw [hlimL, hlimR]; linarith
  refine ⟨hD, fun t ht ↦ ?_, fun x hx ↦ affineEndpointRescale_conj g x hx⟩
  let x := 3 * t - 1
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [x]; linarith [ht.1], by dsimp [x]; linarith [ht.2]⟩
  have hgx := hg_maps hx
  have ht_eq : (x + 1) / 3 = t := by dsimp [x]; ring
  rw [← ht_eq, affineEndpointRescale_conj g x hx]
  exact ⟨by linarith [hgx.1], by linarith [hgx.2]⟩

end Papers.arxiv_2610_03327
