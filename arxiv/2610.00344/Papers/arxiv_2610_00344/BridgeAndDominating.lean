module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Canel, "A Metric Extension Theorem",
   arXiv:2610.00344, https://arxiv.org/abs/2610.00344. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CompatibleMetric.Defs
public import PaperLib.Topology.MetricSpace.CompatibleMetric.Extension

import Mathlib.Topology.TietzeExtension

/-!
# Dominating Compatible Metrics, Quotient Metrizability, and Tunnel Metrics

This module formalizes the foundational constructions and auxiliary lemmas from Section 2 of
Jacob Canel's preprint *A Metric Extension Theorem* (`arXiv:2610.00344`):

- `Papers.arxiv_2610_00344.setoidOfRel` and
  `Papers.arxiv_2610_00344.IsContinuousFiberwiseMetric`: equivalence relation `Setoid` packaging
  and continuous fiberwise metric predicate for a map `d : R → ℝ` on a closed equivalence relation
  `R ⊆ X × X`.
- `Papers.arxiv_2610_00344.exists_dominating_compatibleMetric`: given a compatible metric `r` on
  `X / R` and a continuous family of fiberwise metrics `d` on `R`, constructs via the Tietze
  extension theorem a compatible metric `g` on `X` dominating `r([x], [y])` everywhere,
  dominating `d(x, y)` on `R`, and satisfying the four-point oscillation bound
  `|d(a, b) - d(x, y)| ≤ g(a, y) + g(x, b)` for all `(a, b), (x, y) ∈ R`.
- `Papers.arxiv_2610_00344.metrizableSpace_iff_metrizableSpace_quotient`: for a compact space `X`
  and closed equivalence relation `R ⊆ X × X` carrying a continuous family of fiberwise metrics,
  `X` is metrizable if and only if `X / R` is metrizable.
- `Papers.arxiv_2610_00344.bridgeDist`, `Papers.arxiv_2610_00344.bridgeCompatibleMetric`,
  and `Papers.arxiv_2610_00344.bridgeMetricSpace`: attaching a tunnel of length
  `0 < r < g(a, b)` between `a` and `b` yields a metric `f(x, y) = min(g(x, y),
  g(x, a) + r + g(b, y), g(x, b) + r + g(a, y))` generating the same topology.

## Main declarations

- `Papers.arxiv_2610_00344.setoidOfRel`: canonical `Setoid X` of an equivalence relation
  `R ⊆ X × X`.
- `Papers.arxiv_2610_00344.IsContinuousFiberwiseMetric`,
  `Papers.arxiv_2610_00344.isContinuousFiberwiseMetric_def`,
  `Papers.arxiv_2610_00344.isContinuousFiberwiseMetric_iff`: fiberwise metric predicate.
- `Papers.arxiv_2610_00344.exists_dominating_compatibleMetric`: existence of a dominating
  compatible metric on `X`.
- `Papers.arxiv_2610_00344.metrizableSpace_iff_metrizableSpace_quotient`: quotient
  metrizability characterization for `X` and `X / R`.
- `Papers.arxiv_2610_00344.bridgeDist`, `Papers.arxiv_2610_00344.bridgeCompatibleMetric`,
  `Papers.arxiv_2610_00344.bridgeMetricSpace`: metric tunnel construction and compatibility.

## Source correspondence

- Preprint: `main.tex` (`arXiv:2610.00344`).
- Section 2 fiberwise metric definition: `Papers.arxiv_2610_00344.IsContinuousFiberwiseMetric`.
- `\label{lem:dominatingmetric}`:
  `Papers.arxiv_2610_00344.exists_dominating_compatibleMetric`.
- `\label{cor:metformet}`:
  `Papers.arxiv_2610_00344.metrizableSpace_iff_metrizableSpace_quotient`.
- `\label{lem:metricbridge}`:
  `Papers.arxiv_2610_00344.bridgeDist`,
  `Papers.arxiv_2610_00344.bridgeCompatibleMetric`,
  `Papers.arxiv_2610_00344.bridgeMetricSpace`.

## Formalization Notes

None in the statements of `\label{lem:dominatingmetric}`, or
`\label{lem:metricbridge}` (note that `\label{cor:metformet}` requires `X` to be compact, matching
the standing assumption on `X` in Section 2).
-/

@[expose] public section

open Filter Set Topology PaperLib

namespace Papers.arxiv_2610_00344

section FiberwiseMetric

/-- Canonical `Setoid X` associated with an equivalence relation `R ⊆ X × X`. -/
def setoidOfRel {X : Type*} (R : Set (X × X))
    (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) : Setoid X where
  r x y := (x, y) ∈ R
  iseqv := hRe

@[simp]
lemma setoidOfRel_r {X : Type*} (R : Set (X × X))
    (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) (x y : X) :
    (setoidOfRel R hRe).r x y ↔ (x, y) ∈ R :=
  Iff.rfl

/-- A map `d : R → ℝ` on an equivalence relation `R ⊆ X × X` is a *continuous family of metrics on
the fibers* if `d` is continuous with respect to the subspace topology on `R` and restricts to a
metric on each equivalence class `[x]`. -/
def IsContinuousFiberwiseMetric {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) (d : R → ℝ) : Prop :=
  Continuous d ∧
    (∀ x, d ⟨(x, x), hRe.refl x⟩ = 0) ∧
    (∀ x y (hxy : (x, y) ∈ R), d ⟨(x, y), hxy⟩ = 0 → x = y) ∧
    (∀ x y (hxy : (x, y) ∈ R), d ⟨(x, y), hxy⟩ = d ⟨(y, x), hRe.symm hxy⟩) ∧
    (∀ x y z (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R),
      d ⟨(x, z), hRe.trans hxy hyz⟩ ≤ d ⟨(x, y), hxy⟩ + d ⟨(y, z), hyz⟩)

/-- Definitional unfolding of `IsContinuousFiberwiseMetric`. -/
lemma isContinuousFiberwiseMetric_def {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) (d : R → ℝ) :
    IsContinuousFiberwiseMetric hRe d =
      (Continuous d ∧
        (∀ x, d ⟨(x, x), hRe.refl x⟩ = 0) ∧
        (∀ x y (hxy : (x, y) ∈ R), d ⟨(x, y), hxy⟩ = 0 → x = y) ∧
        (∀ x y (hxy : (x, y) ∈ R), d ⟨(x, y), hxy⟩ = d ⟨(y, x), hRe.symm hxy⟩) ∧
        (∀ x y z (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R),
          d ⟨(x, z), hRe.trans hxy hyz⟩ ≤ d ⟨(x, y), hxy⟩ + d ⟨(y, z), hyz⟩)) :=
  rfl

/-- Characterization of `IsContinuousFiberwiseMetric`. -/
@[grind =]
lemma isContinuousFiberwiseMetric_iff {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ} :
    IsContinuousFiberwiseMetric hRe d ↔
      Continuous d ∧
        (∀ x, d ⟨(x, x), hRe.refl x⟩ = 0) ∧
        (∀ x y (hxy : (x, y) ∈ R), d ⟨(x, y), hxy⟩ = 0 → x = y) ∧
        (∀ x y (hxy : (x, y) ∈ R), d ⟨(x, y), hxy⟩ = d ⟨(y, x), hRe.symm hxy⟩) ∧
        (∀ x y z (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R),
          d ⟨(x, z), hRe.trans hxy hyz⟩ ≤ d ⟨(x, y), hxy⟩ + d ⟨(y, z), hyz⟩) :=
  Iff.rfl

lemma IsContinuousFiberwiseMetric.continuous {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) : Continuous d :=
  hd.1

lemma IsContinuousFiberwiseMetric.dist_self {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) (x : X) :
    d ⟨(x, x), hRe.refl x⟩ = 0 :=
  hd.2.1 x

lemma IsContinuousFiberwiseMetric.eq_of_dist_eq_zero {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) {x y : X} (hxy : (x, y) ∈ R)
    (h0 : d ⟨(x, y), hxy⟩ = 0) : x = y :=
  hd.2.2.1 x y hxy h0

lemma IsContinuousFiberwiseMetric.dist_comm {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) {x y : X} (hxy : (x, y) ∈ R) :
    d ⟨(x, y), hxy⟩ = d ⟨(y, x), hRe.symm hxy⟩ :=
  hd.2.2.2.1 x y hxy

lemma IsContinuousFiberwiseMetric.dist_triangle {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) {x y z : X}
    (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R) :
    d ⟨(x, z), hRe.trans hxy hyz⟩ ≤ d ⟨(x, y), hxy⟩ + d ⟨(y, z), hyz⟩ :=
  hd.2.2.2.2 x y z hxy hyz

lemma IsContinuousFiberwiseMetric.dist_nonneg {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) {x y : X} (hxy : (x, y) ∈ R) :
    0 ≤ d ⟨(x, y), hxy⟩ := by
  have htri := hd.dist_triangle hxy (hRe.symm hxy)
  rw [hd.dist_self x, ← hd.dist_comm hxy] at htri
  linarith

lemma IsContinuousFiberwiseMetric.dist_pos {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) {x y : X} (hxy : (x, y) ∈ R) (hne : x ≠ y) :
    0 < d ⟨(x, y), hxy⟩ :=
  lt_of_le_of_ne (hd.dist_nonneg hxy) fun h0 ↦ hne (hd.eq_of_dist_eq_zero hxy h0.symm)

end FiberwiseMetric

section DominatingMetricAndQuotientMetrizability

private lemma t2Space_of_quotient_compatibleMetric {X : Type*} [TopologicalSpace X]
    {R : Set (X × X)} (hRe : Equivalence (fun x y ↦ (x, y) ∈ R))
    {d : R → ℝ} (hd : IsContinuousFiberwiseMetric hRe d)
    (r : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe))) :
    T2Space X := by
  let _ : MetricSpace (Quotient (setoidOfRel R hRe)) := r.toMetricSpace
  refine ⟨fun {x y} hne ↦ ?_⟩
  by_cases hxy : (x, y) ∈ R
  · have hpos : 0 < d ⟨(x, y), hxy⟩ := hd.dist_pos hxy hne
    let ε : ℝ := d ⟨(x, y), hxy⟩ / 2
    have hε : 0 < ε := half_pos hpos
    have hSopen : IsOpen {p : R | ε < d p} := isOpen_Ioi.preimage hd.continuous
    obtain ⟨W, hWo, hWS⟩ := isOpen_induced_iff.mp hSopen
    have hxyW : (x, y) ∈ W := by
      have hmem : (⟨(x, y), hxy⟩ : R) ∈ Subtype.val ⁻¹' W := by
        rw [hWS]
        change ε < d ⟨(x, y), hxy⟩
        dsimp [ε]
        linarith
      exact hmem
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hWo x y hxyW
    refine ⟨U, V, hUo, hVo, hxU, hyV, Set.disjoint_left.mpr fun z hzU hzV ↦ ?_⟩
    have hzzW : (z, z) ∈ W := hUV (mk_mem_prod hzU hzV)
    have hzzS : (⟨(z, z), hRe.refl z⟩ : R) ∈ {p : R | ε < d p} := by
      rw [← hWS]
      exact hzzW
    have hzz0 : d ⟨(z, z), hRe.refl z⟩ = 0 := hd.dist_self z
    change ε < d ⟨(z, z), hRe.refl z⟩ at hzzS
    linarith
  · have hqne : (⟦x⟧ : Quotient (setoidOfRel R hRe)) ≠ ⟦y⟧ := fun h ↦ hxy (Quotient.exact h)
    obtain ⟨U', V', hU'o, hV'o, hxU', hyV', hU'V'⟩ := t2_separation hqne
    exact ⟨Quotient.mk (setoidOfRel R hRe) ⁻¹' U', Quotient.mk (setoidOfRel R hRe) ⁻¹' V',
      hU'o.preimage continuous_quotient_mk', hV'o.preimage continuous_quotient_mk',
      hxU', hyV', hU'V'.preimage _⟩

/-- Given a compatible metric `r` on the quotient `X / R` of a compact space `X` by a closed
equivalence relation `R ⊆ X × X` carrying a continuous family of fiberwise metrics `d`, there
exists a compatible metric `g` on `X` dominating `r([x], [y])` everywhere, dominating `d(x, y)` on
`R`, and satisfying `|d(a, b) - d(x, y)| ≤ g(a, y) + g(x, b)` for all `(a, b), (x, y) ∈ R`. -/
theorem exists_dominating_compatibleMetric {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {R : Set (X × X)} (hRc : IsClosed R) (hRe : Equivalence (fun x y ↦ (x, y) ∈ R))
    {d : R → ℝ} (hd : IsContinuousFiberwiseMetric hRe d)
    (r : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe))) :
    ∃ g : TopologicalSpace.CompatibleMetric X,
      (∀ x y : X, r ⟦x⟧ ⟦y⟧ ≤ g x y) ∧
      (∀ (x y : X) (hxy : (x, y) ∈ R), d ⟨(x, y), hxy⟩ ≤ g x y) ∧
      (∀ (a b x y : X) (hab : (a, b) ∈ R) (hxy : (x, y) ∈ R),
        |d ⟨(a, b), hab⟩ - d ⟨(x, y), hxy⟩| ≤ g a y + g x b) := by
  by_cases hne : Nonempty X
  · have _ : T2Space X := t2Space_of_quotient_compatibleMetric hRe hd r
    obtain ⟨dHat, hdHat⟩ := ContinuousMap.exists_restrict_eq hRc ⟨d, hd.continuous⟩
    have hdHat_eq : ∀ (u v : X) (huv : (u, v) ∈ R), dHat (u, v) = d ⟨(u, v), huv⟩ :=
      fun u v huv ↦ DFunLike.congr_fun hdHat ⟨(u, v), huv⟩
    let fL : X × X → X → ℝ := fun p z ↦ |dHat (p.1, z) - dHat (p.2, z)|
    let fR : X × X → X → ℝ := fun p z ↦ |dHat (z, p.1) - dHat (z, p.2)|
    let hL : X → X → ℝ := fun x y ↦ sSup (fL (x, y) '' univ)
    let hR : X → X → ℝ := fun x y ↦ sSup (fR (x, y) '' univ)
    let gDist : X → X → ℝ := fun x y ↦ hL x y + hR x y + r ⟦x⟧ ⟦y⟧
    have hfL_cont : Continuous ↿fL := by
      change Continuous (fun q : (X × X) × X ↦ |dHat (q.1.1, q.2) - dHat (q.1.2, q.2)|)
      fun_prop
    have hfR_cont : Continuous ↿fR := by
      change Continuous (fun q : (X × X) × X ↦ |dHat (q.2, q.1.1) - dHat (q.2, q.1.2)|)
      fun_prop
    have hhL_cont : Continuous (fun p : X × X ↦ hL p.1 p.2) :=
      isCompact_univ.continuous_sSup hfL_cont
    have hhR_cont : Continuous (fun p : X × X ↦ hR p.1 p.2) :=
      isCompact_univ.continuous_sSup hfR_cont
    have hr_cont : Continuous (fun p : X × X ↦ r ⟦p.1⟧ ⟦p.2⟧) := by
      let mQ : MetricSpace (Quotient (setoidOfRel R hRe)) := r.toMetricSpace
      have hmQ : Continuous (fun q : Quotient (setoidOfRel R hRe) × Quotient (setoidOfRel R hRe) ↦
          r q.1 q.2) := @continuous_dist _ mQ.toPseudoMetricSpace
      exact hmQ.comp (continuous_quotient_mk'.prodMap continuous_quotient_mk')
    have hg_cont : Continuous (fun p : X × X ↦ gDist p.1 p.2) :=
      (hhL_cont.add hhR_cont).add hr_cont
    have hL_bdd : ∀ x y : X, BddAbove (fL (x, y) '' univ) := fun x y ↦
      isCompact_univ.bddAbove_image (hfL_cont.comp (.prodMk_right (x, y))).continuousOn
    have hR_bdd : ∀ x y : X, BddAbove (fR (x, y) '' univ) := fun x y ↦
      isCompact_univ.bddAbove_image (hfR_cont.comp (.prodMk_right (x, y))).continuousOn
    have hL_le : ∀ x y z : X, |dHat (x, z) - dHat (y, z)| ≤ hL x y := fun x y z ↦
      le_csSup (hL_bdd x y) (mem_image_of_mem _ (mem_univ z))
    have hR_le : ∀ x y z : X, |dHat (z, x) - dHat (z, y)| ≤ hR x y := fun x y z ↦
      le_csSup (hR_bdd x y) (mem_image_of_mem _ (mem_univ z))
    have hL_nonneg : ∀ x y : X, 0 ≤ hL x y := fun x y ↦
      (abs_nonneg _).trans (hL_le x y x)
    have hR_nonneg : ∀ x y : X, 0 ≤ hR x y := fun x y ↦
      (abs_nonneg _).trans (hR_le x y x)
    have hL_self : ∀ x : X, hL x x = 0 := fun x ↦
      le_antisymm (csSup_le (univ_nonempty.image _) (by rintro _ ⟨z, _, rfl⟩; simp [fL]))
        (hL_nonneg x x)
    have hR_self : ∀ x : X, hR x x = 0 := fun x ↦
      le_antisymm (csSup_le (univ_nonempty.image _) (by rintro _ ⟨z, _, rfl⟩; simp [fR]))
        (hR_nonneg x x)
    have hL_comm : ∀ x y : X, hL x y = hL y x := fun x y ↦ by
      simp only [hL, fL, abs_sub_comm]
    have hR_comm : ∀ x y : X, hR x y = hR y x := fun x y ↦ by
      simp only [hR, fR, abs_sub_comm]
    have hL_tri : ∀ x y z : X, hL x z ≤ hL x y + hL y z := fun x y z ↦ by
      refine csSup_le (univ_nonempty.image _) ?_
      rintro _ ⟨w, _, rfl⟩
      calc
        |dHat (x, w) - dHat (z, w)|
          ≤ |dHat (x, w) - dHat (y, w)| + |dHat (y, w) - dHat (z, w)| := abs_sub_le _ _ _
        _ ≤ hL x y + hL y z := add_le_add (hL_le x y w) (hL_le y z w)
    have hR_tri : ∀ x y z : X, hR x z ≤ hR x y + hR y z := fun x y z ↦ by
      refine csSup_le (univ_nonempty.image _) ?_
      rintro _ ⟨w, _, rfl⟩
      calc
        |dHat (w, x) - dHat (w, z)|
          ≤ |dHat (w, x) - dHat (w, y)| + |dHat (w, y) - dHat (w, z)| := abs_sub_le _ _ _
        _ ≤ hR x y + hR y z := add_le_add (hR_le x y w) (hR_le y z w)
    have hg_self : ∀ x : X, gDist x x = 0 := fun x ↦ by
      simp [gDist, hL_self, hR_self]
    have hg_comm : ∀ x y : X, gDist x y = gDist y x := fun x y ↦ by
      simp only [gDist, hL_comm x y, hR_comm x y, r.dist_comm ⟦x⟧ ⟦y⟧]
    have hg_tri : ∀ x y z : X, gDist x z ≤ gDist x y + gDist y z := fun x y z ↦ by
      have h1 := hL_tri x y z
      have h2 := hR_tri x y z
      have h3 := r.dist_triangle ⟦x⟧ ⟦y⟧ ⟦z⟧
      dsimp only [gDist]
      linarith
    have hg_eq : ∀ ⦃x y : X⦄, gDist x y = 0 → x = y := fun x y h0 ↦ by
      have hL0 : 0 ≤ hL x y := hL_nonneg x y
      have hR0 : 0 ≤ hR x y := hR_nonneg x y
      have hr0 : 0 ≤ r ⟦x⟧ ⟦y⟧ := r.dist_nonneg ⟦x⟧ ⟦y⟧
      have hr_eq : r ⟦x⟧ ⟦y⟧ = 0 := by
        dsimp only [gDist] at h0
        linarith
      have hL_eq : hL x y = 0 := by
        dsimp only [gDist] at h0
        linarith
      have hxy : (x, y) ∈ R := Quotient.exact (r.eq_of_dist_eq_zero hr_eq)
      have hle0 : |dHat (x, x) - dHat (y, x)| ≤ 0 := hL_eq ▸ hL_le x y x
      have habs0 : dHat (x, x) - dHat (y, x) = 0 := abs_nonpos_iff.mp hle0
      rw [hdHat_eq x x (hRe.refl x), hdHat_eq y x (hRe.symm hxy), hd.dist_self x,
        ← hd.dist_comm hxy, zero_sub, neg_eq_zero] at habs0
      exact hd.eq_of_dist_eq_zero hxy habs0
    refine ⟨TopologicalSpace.CompatibleMetric.ofContinuous gDist hg_self hg_eq hg_comm hg_tri
      hg_cont, fun x y ↦ ?_, fun x y hxy ↦ ?_, fun a b x y hab hxy ↦ ?_⟩
    · change r ⟦x⟧ ⟦y⟧ ≤ hL x y + hR x y + r ⟦x⟧ ⟦y⟧
      linarith [hL_nonneg x y, hR_nonneg x y]
    · change d ⟨(x, y), hxy⟩ ≤ hL x y + hR x y + r ⟦x⟧ ⟦y⟧
      have hd_le : d ⟨(x, y), hxy⟩ ≤ hL x y := by
        calc
          d ⟨(x, y), hxy⟩ = |dHat (x, x) - dHat (y, x)| := by
            rw [hdHat_eq x x (hRe.refl x), hdHat_eq y x (hRe.symm hxy), hd.dist_self x,
              ← hd.dist_comm hxy, zero_sub, abs_neg, abs_of_nonneg (hd.dist_nonneg hxy)]
          _ ≤ hL x y := hL_le x y x
      linarith [hR_nonneg x y, r.dist_nonneg ⟦x⟧ ⟦y⟧]
    · change |d ⟨(a, b), hab⟩ - d ⟨(x, y), hxy⟩| ≤
        (hL a y + hR a y + r ⟦a⟧ ⟦y⟧) + (hL x b + hR x b + r ⟦x⟧ ⟦b⟧)
      have h4 : |d ⟨(a, b), hab⟩ - d ⟨(x, y), hxy⟩| ≤ hL a y + hR x b := by
        calc
          |d ⟨(a, b), hab⟩ - d ⟨(x, y), hxy⟩|
            = |dHat (a, b) - dHat (y, x)| := by
              rw [hdHat_eq a b hab, hdHat_eq y x (hRe.symm hxy), ← hd.dist_comm hxy]
          _ ≤ |dHat (a, b) - dHat (y, b)| + |dHat (y, b) - dHat (y, x)| := abs_sub_le _ _ _
          _ = |dHat (a, b) - dHat (y, b)| + |dHat (y, x) - dHat (y, b)| := by
              rw [abs_sub_comm (dHat (y, b)) (dHat (y, x))]
          _ ≤ hL a y + hR x b := add_le_add (hL_le a y b) (hR_le x b y)
      linarith [hR_nonneg a y, r.dist_nonneg ⟦a⟧ ⟦y⟧, hL_nonneg x b, r.dist_nonneg ⟦x⟧ ⟦b⟧]
  · have _ : IsEmpty X := not_nonempty_iff.mp hne
    refine ⟨TopologicalSpace.CompatibleMetric.ofContinuous (fun _ _ ↦ 0)
      (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)
      (fun x ↦ isEmptyElim x) continuous_const,
      fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x, fun a ↦ isEmptyElim a⟩

/-- A compact space `X` equipped with a closed equivalence relation `R ⊆ X × X` carrying a
continuous family of fiberwise metrics is metrizable if and only if the quotient `X / R` is
metrizable. -/
theorem metrizableSpace_iff_metrizableSpace_quotient {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {R : Set (X × X)} (hRc : IsClosed R)
    (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) :
    TopologicalSpace.MetrizableSpace X ↔
      TopologicalSpace.MetrizableSpace (Quotient (setoidOfRel R hRe)) where
  mp _ := TopologicalSpace.CompatibleMetric.metrizableSpace_quotient_of_isClosed
    (setoidOfRel R hRe) hRc
  mpr _ := by
    obtain ⟨r⟩ := (TopologicalSpace.CompatibleMetric.nonempty_iff_metrizableSpace
      (X := Quotient (setoidOfRel R hRe))).mpr inferInstance
    obtain ⟨g, -⟩ := exists_dominating_compatibleMetric hRc hRe hd r
    exact (TopologicalSpace.CompatibleMetric.nonempty_iff_metrizableSpace (X := X)).mp ⟨g⟩

end DominatingMetricAndQuotientMetrizability

section MetricBridge

/-- Tunnel-shortened distance function attaching a bridge of length `r` between `a` and `b`:
`min(g(x, y), g(x, a) + r + g(b, y), g(x, b) + r + g(a, y))`. -/
def bridgeDist {X : Type*} (g : X → X → ℝ) (a b : X) (r : ℝ) (x y : X) : ℝ :=
  min (g x y) (min (g x a + r + g b y) (g x b + r + g a y))

@[simp]
lemma bridgeDist_def {X : Type*} (g : X → X → ℝ) (a b : X) (r : ℝ) (x y : X) :
    bridgeDist g a b r x y = min (g x y) (min (g x a + r + g b y) (g x b + r + g a y)) :=
  rfl

lemma bridgeDist_le {X : Type*} (g : X → X → ℝ) (a b : X) (r : ℝ) (x y : X) :
    bridgeDist g a b r x y ≤ g x y :=
  min_le_left _ _

lemma bridgeDist_self {X : Type*} {g : X → X → ℝ}
    (hself : ∀ x, g x x = 0) (hnonneg : ∀ x y, 0 ≤ g x y)
    (a b : X) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    bridgeDist g a b r x x = 0 := by
  refine le_antisymm ((min_le_left _ _).trans_eq (hself x)) ?_
  refine le_min ((hself x).symm.le) (le_min ?_ ?_)
  · linarith [hnonneg x a, hnonneg b x]
  · linarith [hnonneg x b, hnonneg a x]

lemma eq_of_bridgeDist_eq_zero {X : Type*} {g : X → X → ℝ}
    (heq : ∀ ⦃x y : X⦄, g x y = 0 → x = y) (hnonneg : ∀ x y, 0 ≤ g x y)
    (a b : X) {r : ℝ} (hr : 0 < r) {x y : X} (h0 : bridgeDist g a b r x y = 0) :
    x = y := by
  have h1 : 0 < g x a + r + g b y := by linarith [hnonneg x a, hnonneg b y]
  have h2 : 0 < g x b + r + g a y := by linarith [hnonneg x b, hnonneg a y]
  have hg0 : g x y = 0 := by
    by_contra hne
    rcases eq_or_lt_of_le (hnonneg x y) with hg | hgpos
    · exact hne hg.symm
    · have hpos : 0 < bridgeDist g a b r x y := lt_min hgpos (lt_min h1 h2)
      linarith
  exact heq hg0

lemma bridgeDist_comm {X : Type*} {g : X → X → ℝ} (hcomm : ∀ x y, g x y = g y x)
    (a b : X) (r : ℝ) (x y : X) :
    bridgeDist g a b r x y = bridgeDist g a b r y x := by
  simp only [bridgeDist_def, hcomm x y, hcomm x a, hcomm b y, hcomm x b, hcomm a y]
  rw [min_comm (g a x + r + g y b) (g b x + r + g y a)]
  ring_nf

lemma bridgeDist_triangle {X : Type*} {g : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ g x y)
    (htri : ∀ x y z, g x z ≤ g x y + g y z)
    (a b : X) {r : ℝ} (hr : 0 ≤ r) (x y z : X) :
    bridgeDist g a b r x z ≤ bridgeDist g a b r x y + bridgeDist g a b r y z := by
  simp only [bridgeDist_def, min_add, add_min, le_min_iff]
  refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
  · exact (min_le_left _ _).trans (htri x y z)
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    linarith [htri b y z]
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    linarith [htri a y z]
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    linarith [htri x y a]
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    linarith [hnonneg b y, hnonneg y a]
  · refine (min_le_left _ _).trans ?_
    linarith [htri x b z, htri b y z, hnonneg a y, hnonneg y a]
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    linarith [htri x y b]
  · refine (min_le_left _ _).trans ?_
    linarith [htri x a z, htri a y z, hnonneg b y, hnonneg y b]
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    linarith [hnonneg a y, hnonneg y b]

/-- Attaching a tunnel of length `0 < r` to a compatible metric `g` produces a compatible metric
on `X`. -/
def bridgeCompatibleMetric {X : Type*} [TopologicalSpace X]
    (g : TopologicalSpace.CompatibleMetric X) (a b : X) {r : ℝ} (hr0 : 0 < r) :
    TopologicalSpace.CompatibleMetric X where
  dist := bridgeDist g a b r
  dist_self := bridgeDist_self g.dist_self g.dist_nonneg a b hr0.le
  eq_of_dist_eq_zero _ _ h :=
    eq_of_bridgeDist_eq_zero g.eq_of_dist_eq_zero g.dist_nonneg a b hr0 h
  dist_comm := bridgeDist_comm g.dist_comm a b r
  dist_triangle := bridgeDist_triangle g.dist_nonneg g.dist_triangle a b hr0.le
  isOpen_iff s := by
    rw [g.isOpen_iff]
    refine forall₂_congr fun x _ ↦ ⟨fun ⟨ε, hε, hs⟩ ↦ ?_, fun ⟨ε, hε, hs⟩ ↦ ?_⟩
    · refine ⟨min ε r, lt_min hε hr0, fun y hy ↦ hs y ?_⟩
      have hyε : bridgeDist g a b r x y < ε := hy.trans_le (min_le_left _ _)
      have hyr : bridgeDist g a b r x y < r := hy.trans_le (min_le_right _ _)
      have h1 : r ≤ g x a + r + g b y := by linarith [g.dist_nonneg x a, g.dist_nonneg b y]
      have h2 : r ≤ g x b + r + g a y := by linarith [g.dist_nonneg x b, g.dist_nonneg a y]
      rcases min_lt_iff.mp hyr with hgx | hmin
      · have hmin_eq : bridgeDist g a b r x y = g x y :=
          min_eq_left (le_min (hgx.le.trans h1) (hgx.le.trans h2))
        exact hmin_eq ▸ hyε
      · rcases min_lt_iff.mp hmin with h' | h' <;> linarith
    · exact ⟨ε, hε, fun y hy ↦ hs y ((bridgeDist_le g a b r x y).trans_lt hy)⟩

@[simp]
lemma bridgeCompatibleMetric_apply {X : Type*} [TopologicalSpace X]
    (g : TopologicalSpace.CompatibleMetric X) (a b : X) {r : ℝ} (hr0 : 0 < r) (x y : X) :
    bridgeCompatibleMetric g a b hr0 x y = bridgeDist g a b r x y :=
  rfl

lemma bridgeCompatibleMetric_le {X : Type*} [TopologicalSpace X]
    (g : TopologicalSpace.CompatibleMetric X) (a b : X) {r : ℝ} (hr0 : 0 < r) (x y : X) :
    bridgeCompatibleMetric g a b hr0 x y ≤ g x y :=
  bridgeDist_le g a b r x y

lemma bridgeCompatibleMetric_apply_endpoints {X : Type*} [TopologicalSpace X]
    (g : TopologicalSpace.CompatibleMetric X) (a b : X) {r : ℝ} (hr0 : 0 < r) :
    bridgeCompatibleMetric g a b hr0 a b ≤ r := by
  rw [bridgeCompatibleMetric_apply, bridgeDist_def]
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (by simp))

/-- When `0 < r < g a b`, attaching a tunnel of length `r` between `a` and `b` strictly
decreases the distance between `a` and `b`. -/
lemma bridgeCompatibleMetric_apply_endpoints_lt {X : Type*} [TopologicalSpace X]
    (g : TopologicalSpace.CompatibleMetric X) (a b : X) {r : ℝ} (hr0 : 0 < r)
    (hrg : r < g a b) :
    bridgeCompatibleMetric g a b hr0 a b < g a b :=
  (bridgeCompatibleMetric_apply_endpoints g a b hr0).trans_lt hrg

/-- Attaching a tunnel of length `0 < r` on a metric space `X` produces a `MetricSpace X` whose
underlying topology agrees definitionally with the ambient topology of `X`. -/
@[instance_reducible]
noncomputable def bridgeMetricSpace {X : Type*} [MetricSpace X] (a b : X) {r : ℝ}
    (hr0 : 0 < r) : MetricSpace X :=
  (bridgeCompatibleMetric (TopologicalSpace.CompatibleMetric.ofSelf X) a b hr0).toMetricSpace

/-- Distance evaluation for `bridgeMetricSpace`. -/
@[simp]
lemma bridgeMetricSpace_dist {X : Type*} [MetricSpace X] (a b : X) {r : ℝ}
    (hr0 : 0 < r) (x y : X) :
    @Dist.dist X (bridgeMetricSpace a b hr0).toDist x y =
      bridgeDist (TopologicalSpace.CompatibleMetric.ofSelf X) a b r x y :=
  (bridgeCompatibleMetric (TopologicalSpace.CompatibleMetric.ofSelf X) a b
    hr0).toMetricSpace_dist x y

/-- The topology induced by `bridgeMetricSpace` coincides with the ambient topology on `X`. -/
lemma bridgeMetricSpace_toTopologicalSpace {X : Type*} [m : MetricSpace X] (a b : X) {r : ℝ}
    (hr0 : 0 < r) :
    (bridgeMetricSpace a b hr0).toUniformSpace.toTopologicalSpace =
      m.toUniformSpace.toTopologicalSpace :=
  (bridgeCompatibleMetric (TopologicalSpace.CompatibleMetric.ofSelf X) a b
    hr0).toMetricSpace_toTopologicalSpace

/-- When `0 < r < dist a b`, the tunnel metric strictly decreases the distance between `a` and
`b`. -/
lemma bridgeMetricSpace_dist_lt {X : Type*} [MetricSpace X] (a b : X) {r : ℝ}
    (hr0 : 0 < r) (hrg : r < dist a b) :
    @Dist.dist X (bridgeMetricSpace a b hr0).toDist a b < dist a b :=
  calc
    @Dist.dist X (bridgeMetricSpace a b hr0).toDist a b
      = bridgeCompatibleMetric (TopologicalSpace.CompatibleMetric.ofSelf X) a b hr0 a b :=
        (bridgeCompatibleMetric (TopologicalSpace.CompatibleMetric.ofSelf X) a b
          hr0).toMetricSpace_dist a b
    _ < TopologicalSpace.CompatibleMetric.ofSelf X a b :=
        bridgeCompatibleMetric_apply_endpoints_lt (TopologicalSpace.CompatibleMetric.ofSelf X)
          a b hr0 (by simpa [TopologicalSpace.CompatibleMetric.ofSelf_apply] using hrg)
    _ = dist a b := TopologicalSpace.CompatibleMetric.ofSelf_apply a b

end MetricBridge

end Papers.arxiv_2610_00344
