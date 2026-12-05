module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Canel, "A Metric Extension Theorem",
   arXiv:2610.00344, https://arxiv.org/abs/2610.00344. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00344.PathMetricExtension

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Section 2 Erratum Counterexamples and Repairs

This module formalizes explicit counterexamples and sharp repairs for two mathematical
discrepancies in Section 2 of Jacob Canel's preprint *A Metric Extension Theorem*
(`arXiv:2610.00344`, compiled source `main.tex`):

- `Papers.arxiv_2610_00344.erratum_dist_to_rel_not_well_defined` and
  `Papers.arxiv_2610_00344.repaired_quotient_compact_metrizable`: counterexample on
  `{0, 10, 40, 100} ⊆ ℝ` showing that `(x, y) ↦ dist_m((x, y), R)` is not `R`-invariant
  (Section 2, line 178), alongside the repaired compact metrizability statement for `X / R`.
- `Papers.arxiv_2610_00344.InCanelZornSet` and
  `Papers.arxiv_2610_00344.erratum_zorn_minimal_bridge_not_in_set`: six-point counterexample
  showing that a pointwise minimal metric `dBar` in Canel's poset `A` need not agree with `d`
  on `R`, and attaching a single tunnel bridge `k` at `(a, b)` with `d(a, b) < dBar(a, b)`
  can violate the four-point condition defining `A` (Section 2, lines 250–251).

## Main declarations

- `Papers.arxiv_2610_00344.ErratumFourPoint`: the four-point space `{0, 10, 40, 100} ⊆ ℝ`.
- `Papers.arxiv_2610_00344.erratum_dist_to_rel_not_well_defined`: counterexample to the quotient
  metric formula `r([x], [y]) = dist_m((x, y), R)`.
- `Papers.arxiv_2610_00344.repaired_quotient_compact_metrizable`: repaired compact
  metrizability statement for `X / R`.
- `Papers.arxiv_2610_00344.InCanelZornSet`: membership predicate for Canel's poset `A`.
- `Papers.arxiv_2610_00344.erratum_zorn_minimal_bridge_not_in_set`: counterexample to the
  single-bridge Zorn reduction step.

## Source correspondence

- Preprint: `main.tex` (`arXiv:2610.00344`).
- Section 2, line 178 quotient metric formula `r([x], [y]) = dist_m((x, y), R)`:
  `Papers.arxiv_2610_00344.erratum_dist_to_rel_not_well_defined`,
  `Papers.arxiv_2610_00344.repaired_quotient_compact_metrizable`.
- Section 2, lines 231–254 single-bridge Zorn reduction in the proof of `\label{thm:maintheorem}`:
  `Papers.arxiv_2610_00344.InCanelZornSet`,
  `Papers.arxiv_2610_00344.erratum_zorn_minimal_bridge_not_in_set`.

## Formalization Notes

- Section 2, line 178 of `main.tex` (`arXiv:2610.00344`) states
  that `X / R` carries the metric `r([x], [y]) = dist_m((x, y), R)`. On
  `X = {0, 10, 40, 100} ⊆ ℝ` with equivalence classes `{0, 100}` and `{10, 40}`,
  `infDist (0, 10) R = 10 ≠ 40 = infDist (100, 40) R` (`erratum_dist_to_rel_not_well_defined`).
- Section 2, lines 250–251 of `main.tex` (`arXiv:2610.00344`)
  claims that for a pointwise minimal element `dBar` of the poset `A` defined by the four-point
  oscillation inequality, the single-bridge metric `k` at `(a, b)` with `d(a, b) < dBar(a, b)`
  remains in `A`. On `Fin 6` with equivalence classes `{0, 1}`, `{2, 3}`, `{4, 5}`, a strictly
  pointwise minimal `dBar ∈ A` has `d(4, 5) = 1 < 3 = dBar(4, 5)` while the bridge metric `k`
  at `(4, 5)` fails the four-point inequality (`erratum_zorn_minimal_bridge_not_in_set`).
-/

@[expose] public section

open Filter Set Topology PaperLib

namespace Papers.arxiv_2610_00344

section Section2Errata

/-- Four-point compact metric subset `{0, 10, 40, 100} ⊆ ℝ` witnessing that
`dist_m((x, y), R)` fails to be `R`-invariant. -/
abbrev ErratumFourPoint : Type :=
  ({0, 10, 40, 100} : Set ℝ)

private lemma compactSpace_erratumFourPoint : CompactSpace ErratumFourPoint := by
  have hfin : ({0, 10, 40, 100} : Set ℝ).Finite := by
    refine (((Set.finite_singleton 100).insert 40).insert 10).insert 0
  exact isCompact_iff_compactSpace.mp hfin.isCompact

private def erratumFourPointRel : Set (ErratumFourPoint × ErratumFourPoint) :=
  {p | ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 100) ∧ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 100) ∨
    ((p.1 : ℝ) = 10 ∨ (p.1 : ℝ) = 40) ∧ ((p.2 : ℝ) = 10 ∨ (p.2 : ℝ) = 40)}

private lemma erratumFourPointRel_equiv :
    Equivalence (fun x y : ErratumFourPoint ↦ (x, y) ∈ erratumFourPointRel) where
  refl x := by
    rcases x.2 with h | h | h | h
    · left; exact ⟨Or.inl h, Or.inl h⟩
    · right; exact ⟨Or.inl h, Or.inl h⟩
    · right; exact ⟨Or.inr h, Or.inr h⟩
    · left; exact ⟨Or.inr (by simpa using h), Or.inr (by simpa using h)⟩
  symm := by
    rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨h2, h1⟩
    · right; exact ⟨h2, h1⟩
  trans := by
    rintro x y z (⟨hx, hy⟩ | ⟨hx, hy⟩) (⟨hy', hz⟩ | ⟨hy', hz⟩)
    · left; exact ⟨hx, hz⟩
    · exfalso; rcases hy with h | h <;> rcases hy' with h' | h' <;> linarith
    · exfalso; rcases hy with h | h <;> rcases hy' with h' | h' <;> linarith
    · right; exact ⟨hx, hz⟩

private lemma dist_erratumFourPoint_prod (a b : ErratumFourPoint × ErratumFourPoint) :
    dist a b = max |(a.1 : ℝ) - (b.1 : ℝ)| |(a.2 : ℝ) - (b.2 : ℝ)| := by
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]

/-- Counterexample to the quotient-distance formula `r([x], [y]) = dist_m((x, y), R)` in Section 2
(line 178) of `arXiv:2610.00344`: on the compact metric space `{0, 10, 40, 100} ⊆ ℝ` with closed
equivalence classes `{0, 100}` and `{10, 40}`, `infDist (0, 10) R = 10 ≠ 40 = infDist (100, 40) R`
even though `[0] = [100]` and `[10] = [40]`. -/
theorem erratum_dist_to_rel_not_well_defined :
    ∃ (R : Set (ErratumFourPoint × ErratumFourPoint))
      (x₁ x₂ y₁ y₂ : ErratumFourPoint),
      IsClosed R ∧
      Equivalence (fun x y ↦ (x, y) ∈ R) ∧
      (x₁, x₂) ∈ R ∧ (y₁, y₂) ∈ R ∧
      Metric.infDist (x₁, y₁) R = 10 ∧
      Metric.infDist (x₂, y₂) R = 40 ∧
      Metric.infDist (x₁, y₁) R ≠ Metric.infDist (x₂, y₂) R := by
  have _ : CompactSpace ErratumFourPoint := compactSpace_erratumFourPoint
  let p0 : ErratumFourPoint := ⟨0, by simp⟩
  let p10 : ErratumFourPoint := ⟨10, by simp⟩
  let p40 : ErratumFourPoint := ⟨40, by simp⟩
  let p100 : ErratumFourPoint := ⟨100, by simp⟩
  have hR_fin : ({0, 10, 40, 100} : Set ℝ).Finite :=
    (((Set.finite_singleton 100).insert 40).insert 10).insert 0
  have _ : Finite ErratumFourPoint := hR_fin.to_subtype
  have hR_closed : IsClosed erratumFourPointRel :=
    (Set.toFinite erratumFourPointRel).isClosed
  have h0_100 : (p0, p100) ∈ erratumFourPointRel := by
    left; exact ⟨Or.inl rfl, Or.inr rfl⟩
  have h10_40 : (p10, p40) ∈ erratumFourPointRel := by
    right; exact ⟨Or.inl rfl, Or.inr rfl⟩
  have hR_ne : erratumFourPointRel.Nonempty := ⟨(p0, p0), erratumFourPointRel_equiv.refl p0⟩
  have hinf1 : Metric.infDist (p0, p10) erratumFourPointRel = 10 := by
    refine le_antisymm ?_ ?_
    · have h00 : (p0, p0) ∈ erratumFourPointRel := erratumFourPointRel_equiv.refl p0
      calc
        Metric.infDist (p0, p10) erratumFourPointRel
          ≤ dist (p0, p10) (p0, p0) := Metric.infDist_le_dist_of_mem h00
        _ = 10 := by
            rw [dist_erratumFourPoint_prod]
            norm_num [p0, p10]
    · refine (Metric.le_infDist hR_ne).mpr ?_
      rintro ⟨a, b⟩ hab
      dsimp only [erratumFourPointRel, Set.mem_ofPred_eq] at hab
      rw [dist_erratumFourPoint_prod]
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [p0, p10, ha, hb] <;> norm_num
  have hinf2 : Metric.infDist (p100, p40) erratumFourPointRel = 40 := by
    refine le_antisymm ?_ ?_
    · have h100_0 : (p100, p0) ∈ erratumFourPointRel := erratumFourPointRel_equiv.symm h0_100
      calc
        Metric.infDist (p100, p40) erratumFourPointRel
          ≤ dist (p100, p40) (p100, p0) := Metric.infDist_le_dist_of_mem h100_0
        _ = 40 := by
            rw [dist_erratumFourPoint_prod]
            norm_num [p0, p40, p100]
    · refine (Metric.le_infDist hR_ne).mpr ?_
      rintro ⟨a, b⟩ hab
      dsimp only [erratumFourPointRel, Set.mem_ofPred_eq] at hab
      rw [dist_erratumFourPoint_prod]
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [p40, p100, ha, hb] <;> norm_num
  exact ⟨erratumFourPointRel, p0, p100, p10, p40,
    hR_closed, erratumFourPointRel_equiv, h0_100, h10_40, hinf1, hinf2,
    by rw [hinf1, hinf2]; norm_num⟩

/-- Repaired quotient metrizability theorem (Section 2, line 178): for a compact metrizable space
`X` and a closed equivalence relation `R ⊆ X × X`, the quotient `X / R` is compact and
metrizable. -/
theorem repaired_quotient_compact_metrizable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] {R : Set (X × X)} (hRc : IsClosed R)
    (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) :
    CompactSpace (Quotient (setoidOfRel R hRe)) ∧
      TopologicalSpace.MetrizableSpace (Quotient (setoidOfRel R hRe)) :=
  ⟨Quotient.compactSpace,
    TopologicalSpace.CompatibleMetric.metrizableSpace_quotient_of_isClosed (setoidOfRel R hRe) hRc⟩

private def sixRel : Set (Fin 6 × Fin 6) :=
  {p | p.1.1 / 2 = p.2.1 / 2}

private lemma sixRel_equiv : Equivalence (fun x y : Fin 6 ↦ (x, y) ∈ sixRel) where
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2

private def sixFiberNat (x y : Fin 6) : ℕ :=
  if x = y then 0 else if x.1 / 2 = 0 then 10 else 1

private def sixFiberDist (p : sixRel) : ℝ :=
  (sixFiberNat p.1.1 p.1.2 : ℝ)

private lemma isContinuousFiberwiseMetric_sixFiberDist :
    IsContinuousFiberwiseMetric sixRel_equiv sixFiberDist := by
  refine ⟨continuous_of_discreteTopology, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [sixFiberDist, sixFiberNat]
  · intro x y _ h0
    have hnat : sixFiberNat x y = 0 := by
      dsimp only [sixFiberDist] at h0
      exact_mod_cast h0
    by_contra hne
    simp only [sixFiberNat, hne, ↓reduceIte] at hnat
    split_ifs at hnat
  · intro x y hxy
    have hnat : sixFiberNat x y = sixFiberNat y x := by
      have hdiv : x.1 / 2 = y.1 / 2 := hxy
      fin_cases x <;> fin_cases y <;> simp_all [sixFiberNat]
    simp [sixFiberDist, hnat]
  · intro x y z hxy hyz
    have hdiv1 : x.1 / 2 = y.1 / 2 := hxy
    have hdiv2 : y.1 / 2 = z.1 / 2 := hyz
    have hnat : sixFiberNat x z ≤ sixFiberNat x y + sixFiberNat y z := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [sixFiberNat]
    change (sixFiberNat x z : ℝ) ≤ (sixFiberNat x y : ℝ) + (sixFiberNat y z : ℝ)
    exact_mod_cast hnat

private def sixDBarNat (i j : Fin 6) : ℕ :=
  match i.1, j.1 with
  | 0, 0 => 0  | 0, 1 => 10 | 0, 2 => 5 | 0, 3 => 2 | 0, 4 => 7 | 0, 5 => 8
  | 1, 0 => 10 | 1, 1 => 0  | 1, 2 => 7 | 1, 3 => 8 | 1, 4 => 5 | 1, 5 => 2
  | 2, 0 => 5  | 2, 1 => 7  | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 2 | 2, 5 => 5
  | 3, 0 => 2  | 3, 1 => 8  | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 5 | 3, 5 => 6
  | 4, 0 => 7  | 4, 1 => 5  | 4, 2 => 2 | 4, 3 => 5 | 4, 4 => 0 | 4, 5 => 3
  | 5, 0 => 8  | 5, 1 => 2  | 5, 2 => 5 | 5, 3 => 6 | 5, 4 => 3 | 5, 5 => 0
  | _, _ => 0

private lemma sixDBarNat_self : ∀ i : Fin 6, sixDBarNat i i = 0 := by decide

private lemma sixDBarNat_eq_zero : ∀ i j : Fin 6, sixDBarNat i j = 0 → i = j := by decide

private lemma sixDBarNat_comm : ∀ i j : Fin 6, sixDBarNat i j = sixDBarNat j i := by decide

private lemma sixDBarNat_tri :
    ∀ i j k : Fin 6, sixDBarNat i k ≤ sixDBarNat i j + sixDBarNat j k := by
  decide

private lemma sixDBarNat_ge_one_of_ne :
    ∀ i j : Fin 6, i ≠ j → 1 ≤ sixDBarNat i j := by
  decide

private noncomputable def sixDBarMetric : TopologicalSpace.CompatibleMetric (Fin 6) :=
  TopologicalSpace.CompatibleMetric.ofDiscrete (fun i j ↦ (sixDBarNat i j : ℝ))
    (fun i ↦ by simp [sixDBarNat_self i])
    (fun i j h ↦ sixDBarNat_eq_zero i j (by exact_mod_cast h))
    (fun i j ↦ by simp [sixDBarNat_comm i j])
    (fun i j k ↦ by exact_mod_cast sixDBarNat_tri i j k)
    (fun i ↦ ⟨1, zero_lt_one, fun j hj ↦ by exact_mod_cast sixDBarNat_ge_one_of_ne i j hj.symm⟩)

private noncomputable def sixQuotientDist :
    Quotient (setoidOfRel sixRel sixRel_equiv) →
    Quotient (setoidOfRel sixRel sixRel_equiv) → ℝ :=
  Quotient.lift₂ (fun x y : Fin 6 ↦ if x.1 / 2 = y.1 / 2 then (0 : ℝ) else 1)
    fun a₁ b₁ a₂ b₂ ha hb ↦ by
      have ha' : a₁.1 / 2 = a₂.1 / 2 := ha
      have hb' : b₁.1 / 2 = b₂.1 / 2 := hb
      simp [ha', hb']

private noncomputable def sixQuotientMetric :
    TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel sixRel sixRel_equiv)) :=
  let _ : DiscreteTopology (Quotient (setoidOfRel sixRel sixRel_equiv)) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun a ↦ ?_
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    exact isOpen_discrete _
  TopologicalSpace.CompatibleMetric.ofDiscrete sixQuotientDist
    (fun a ↦ Quotient.inductionOn a fun x ↦ by simp [sixQuotientDist])
    (fun a b ↦ Quotient.inductionOn₂ a b fun x y hxy ↦ by
      dsimp only [sixQuotientDist, Quotient.lift₂_mk] at hxy
      split_ifs at hxy with heq
      · exact Quotient.sound heq
      · norm_num at hxy)
    (fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ by
      simp only [sixQuotientDist, Quotient.lift₂_mk, eq_comm])
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun x y z ↦ by
      dsimp only [sixQuotientDist, Quotient.lift₂_mk]
      split_ifs <;> norm_num at *
      omega)
    (fun a ↦ Quotient.inductionOn a fun x ↦ ⟨1, zero_lt_one, fun b ↦
      Quotient.inductionOn b fun y hne ↦ by
        have hne_div : x.1 / 2 ≠ y.1 / 2 := fun h ↦ hne (Quotient.sound h.symm)
        simp [sixQuotientDist, hne_div]⟩)

private noncomputable def sixDomMetric : TopologicalSpace.CompatibleMetric (Fin 6) :=
  TopologicalSpace.CompatibleMetric.ofDiscrete
    (fun i j ↦ if i = j then (0 : ℝ) else 10)
    (fun i ↦ by simp)
    (fun i j h ↦ by by_contra hne; simp [hne] at h)
    (fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm])
    (fun i j k ↦ by
      by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;>
        simp_all)
    (fun i ↦ ⟨10, by norm_num, fun j hj ↦ by simp [hj.symm]⟩)

/-- Membership predicate for Canel's Zorn poset `A` (Section 2, line 232): metrics on `X`
dominating `r([x], [y])`, dominated by `g(x, y)`, and satisfying the four-point oscillation
condition `|d(a, b) - d(x, y)| ≤ e(a, y) + e(x, b)` for all `(a, b), (x, y) ∈ R`. -/
def InCanelZornSet {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} (d : R → ℝ)
    (r : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    (g e : TopologicalSpace.CompatibleMetric X) : Prop :=
  (∀ x y : X, r ⟦x⟧ ⟦y⟧ ≤ e x y) ∧
  (∀ x y : X, e x y ≤ g x y) ∧
  (∀ (a b x y : X) (hab : (a, b) ∈ R) (hxy : (x, y) ∈ R),
    |d ⟨(a, b), hab⟩ - d ⟨(x, y), hxy⟩| ≤ e a y + e x b)

/-- Definitional unfolding of `InCanelZornSet`. -/
lemma inCanelZornSet_def {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} (d : R → ℝ)
    (r : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    (g e : TopologicalSpace.CompatibleMetric X) :
    InCanelZornSet d r g e =
      ((∀ x y : X, r ⟦x⟧ ⟦y⟧ ≤ e x y) ∧
      (∀ x y : X, e x y ≤ g x y) ∧
      (∀ (a b x y : X) (hab : (a, b) ∈ R) (hxy : (x, y) ∈ R),
        |d ⟨(a, b), hab⟩ - d ⟨(x, y), hxy⟩| ≤ e a y + e x b)) :=
  rfl

/-- Characterization of `InCanelZornSet`. -/
@[simp]
lemma inCanelZornSet_iff {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} {d : R → ℝ}
    {r : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe))}
    {g e : TopologicalSpace.CompatibleMetric X} :
    InCanelZornSet d r g e ↔
      (∀ x y : X, r ⟦x⟧ ⟦y⟧ ≤ e x y) ∧
      (∀ x y : X, e x y ≤ g x y) ∧
      (∀ (a b x y : X) (hab : (a, b) ∈ R) (hxy : (x, y) ∈ R),
        |d ⟨(a, b), hab⟩ - d ⟨(x, y), hxy⟩| ≤ e a y + e x b) :=
  Iff.rfl

/-- Counterexample to the single-bridge step in Section 2 (lines 250–251) of `arXiv:2610.00344`:
on `X = Fin 6` with equivalence classes `{0, 1}`, `{2, 3}`, `{4, 5}`, `g ∈ A` dominates both `r`
and `d`, there exists a compatible metric `dBar` in Canel's poset `A` that is strictly pointwise
minimal in `A` (`∀ e ∈ A, e ≤ dBar → e = dBar`), yet `d(4, 5) = 1 < 3 = dBar(4, 5)` and the
single-bridge metric `k` attached at `(4, 5)` violates the four-point condition for `A`. -/
theorem erratum_zorn_minimal_bridge_not_in_set :
    ∃ (R : Set (Fin 6 × Fin 6))
      (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) (d : R → ℝ),
      IsClosed R ∧
      IsContinuousFiberwiseMetric hRe d ∧
      ∃ (r : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
        (g dBar : TopologicalSpace.CompatibleMetric (Fin 6))
        (a b : Fin 6) (hab : (a, b) ∈ R) (hd_pos : 0 < d ⟨(a, b), hab⟩),
        (∀ (x y : Fin 6) (hxy : (x, y) ∈ R), d ⟨(x, y), hxy⟩ ≤ g x y) ∧
        InCanelZornSet d r g g ∧
        d ⟨(a, b), hab⟩ < dBar a b ∧
        InCanelZornSet d r g dBar ∧
        (∀ e : TopologicalSpace.CompatibleMetric (Fin 6),
          InCanelZornSet d r g e → (∀ x y : Fin 6, e x y ≤ dBar x y) → e = dBar) ∧
        ¬ InCanelZornSet d r g (bridgeCompatibleMetric dBar a b hd_pos) := by
  have hRc : IsClosed sixRel := isClosed_discrete _
  have hd := isContinuousFiberwiseMetric_sixFiberDist
  have hg_d : ∀ (x y : Fin 6) (hxy : (x, y) ∈ sixRel),
      sixFiberDist ⟨(x, y), hxy⟩ ≤ sixDomMetric x y := by
    intro x y _
    change (sixFiberNat x y : ℝ) ≤ if x = y then (0 : ℝ) else 10
    by_cases hxy : x = y
    · subst hxy; simp [sixFiberNat]
    · simp only [sixFiberNat, hxy, ↓reduceIte]
      split_ifs <;> norm_num
  have hg_r : ∀ x y : Fin 6, sixQuotientMetric ⟦x⟧ ⟦y⟧ ≤ sixDomMetric x y := by
    intro x y
    change sixQuotientDist ⟦x⟧ ⟦y⟧ ≤ if x = y then (0 : ℝ) else 10
    dsimp only [sixQuotientDist, Quotient.lift₂_mk]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      split_ifs <;> norm_num
  have hg_4pt : ∀ (a b x y : Fin 6) (hab : (a, b) ∈ sixRel) (hxy : (x, y) ∈ sixRel),
      |sixFiberDist ⟨(a, b), hab⟩ - sixFiberDist ⟨(x, y), hxy⟩| ≤
        sixDomMetric a y + sixDomMetric x b := by
    intro a b x y hab hxy
    have hle10 : ∀ u v : Fin 6, sixFiberNat u v ≤ 10 := by decide
    have hdiff_le : |sixFiberDist ⟨(a, b), hab⟩ - sixFiberDist ⟨(x, y), hxy⟩| ≤ 10 := by
      have ha0 : 0 ≤ sixFiberDist ⟨(a, b), hab⟩ := hd.dist_nonneg hab
      have hx0 : 0 ≤ sixFiberDist ⟨(x, y), hxy⟩ := hd.dist_nonneg hxy
      have ha10 : sixFiberDist ⟨(a, b), hab⟩ ≤ 10 := by
        change (sixFiberNat a b : ℝ) ≤ 10
        exact_mod_cast hle10 a b
      have hx10 : sixFiberDist ⟨(x, y), hxy⟩ ≤ 10 := by
        change (sixFiberNat x y : ℝ) ≤ 10
        exact_mod_cast hle10 x y
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    by_cases hay : a = y
    · by_cases hxb : x = b
      · rcases hay with rfl; rcases hxb with rfl
        rw [hd.dist_comm hab, sub_self, abs_zero]
        exact add_nonneg (sixDomMetric.dist_nonneg a a) (sixDomMetric.dist_nonneg x x)
      · have hxb10 : sixDomMetric x b = 10 := by
          change (if x = b then (0 : ℝ) else 10) = 10
          simp [hxb]
        linarith [sixDomMetric.dist_nonneg a y]
    · have hay10 : sixDomMetric a y = 10 := by
        change (if a = y then (0 : ℝ) else 10) = 10
        simp [hay]
      linarith [sixDomMetric.dist_nonneg x b]
  have hg_in : InCanelZornSet sixFiberDist sixQuotientMetric sixDomMetric sixDomMetric :=
    ⟨hg_r, fun _ _ ↦ le_rfl, hg_4pt⟩
  have hdBar_r : ∀ x y : Fin 6, sixQuotientMetric ⟦x⟧ ⟦y⟧ ≤ sixDBarMetric x y := by
    intro x y
    change sixQuotientDist ⟦x⟧ ⟦y⟧ ≤ (sixDBarNat x y : ℝ)
    dsimp only [sixQuotientDist, Quotient.lift₂_mk]
    by_cases hdiv : x.1 / 2 = y.1 / 2
    · simp [hdiv]
    · simp only [hdiv, ↓reduceIte]
      have h1 : ∀ i j : Fin 6, i.1 / 2 ≠ j.1 / 2 → 1 ≤ sixDBarNat i j := by decide
      exact_mod_cast h1 x y hdiv
  have hdBar_g : ∀ x y : Fin 6, sixDBarMetric x y ≤ sixDomMetric x y := by
    intro x y
    change (sixDBarNat x y : ℝ) ≤ if x = y then (0 : ℝ) else 10
    by_cases hxy : x = y
    · subst hxy; simp [sixDBarNat_self]
    · simp only [hxy, ↓reduceIte]
      have h10 : ∀ i j : Fin 6, sixDBarNat i j ≤ 10 := by decide
      exact_mod_cast h10 x y
  have hdBar_4pt : ∀ (a b x y : Fin 6) (hab : (a, b) ∈ sixRel) (hxy : (x, y) ∈ sixRel),
      |sixFiberDist ⟨(a, b), hab⟩ - sixFiberDist ⟨(x, y), hxy⟩| ≤
        sixDBarMetric a y + sixDBarMetric x b := by
    intro a b x y hab hxy
    have hd_le_dBar : ∀ i j : Fin 6, i.1 / 2 = j.1 / 2 → sixFiberNat i j ≤ sixDBarNat i j := by
      decide
    change |(sixFiberNat a b : ℝ) - (sixFiberNat x y : ℝ)| ≤
      (sixDBarNat a y : ℝ) + (sixDBarNat x b : ℝ)
    by_cases h_ab : a = b
    · subst h_ab
      have hd_xy : sixFiberNat x y ≤ sixDBarNat x y := hd_le_dBar x y hxy
      have htri : sixDBarNat x y ≤ sixDBarNat x a + sixDBarNat a y := sixDBarNat_tri x a y
      have hcomm : sixDBarNat x a = sixDBarNat a x := sixDBarNat_comm x a
      have hle : sixFiberNat x y ≤ sixDBarNat a y + sixDBarNat x a := by omega
      have haa : sixFiberNat a a = 0 := by simp [sixFiberNat]
      rw [haa, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hle
    · by_cases h_xy : x = y
      · subst h_xy
        have hd_ab : sixFiberNat a b ≤ sixDBarNat a b := hd_le_dBar a b hab
        have htri : sixDBarNat a b ≤ sixDBarNat a x + sixDBarNat x b := sixDBarNat_tri a x b
        have hle : sixFiberNat a b ≤ sixDBarNat a x + sixDBarNat x b := hd_ab.trans htri
        have hxx : sixFiberNat x x = 0 := by simp [sixFiberNat]
        rw [hxx, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hle
      · let partner : Fin 6 → Fin 6 := fun i ↦
          ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by have := i.isLt; split_ifs <;> omega⟩
        have hpart_eq : ∀ u v : Fin 6, u ≠ v → u.1 / 2 = v.1 / 2 → v = partner u := by
          decide
        have hcross₁ : ∀ u v : Fin 6, u.1 / 2 = 0 → v.1 / 2 ≠ 0 →
            9 ≤ sixDBarNat u (partner v) + sixDBarNat v (partner u) := by
          decide
        have hcross₂ : ∀ u v : Fin 6, u.1 / 2 ≠ 0 → v.1 / 2 = 0 →
            9 ≤ sixDBarNat u (partner v) + sixDBarNat v (partner u) := by
          decide
        have hb_eq : b = partner a := hpart_eq a b h_ab hab
        have hy_eq : y = partner x := hpart_eq x y h_xy hxy
        have hbound : Int.natAbs ((sixFiberNat a b : ℤ) - (sixFiberNat x y : ℤ)) ≤
            sixDBarNat a y + sixDBarNat x b := by
          by_cases ha0 : a.1 / 2 = 0 <;> by_cases hx0 : x.1 / 2 = 0
          · have hnat : sixFiberNat a b = sixFiberNat x y := by
              simp [sixFiberNat, h_ab, h_xy, ha0, hx0]
            simp [hnat]
          · have hfab : sixFiberNat a b = 10 := by simp [sixFiberNat, h_ab, ha0]
            have hfxy : sixFiberNat x y = 1 := by simp [sixFiberNat, h_xy, hx0]
            rw [hfab, hfxy, hb_eq, hy_eq]
            exact hcross₁ a x ha0 hx0
          · have hfab : sixFiberNat a b = 1 := by simp [sixFiberNat, h_ab, ha0]
            have hfxy : sixFiberNat x y = 10 := by simp [sixFiberNat, h_xy, hx0]
            rw [hfab, hfxy, hb_eq, hy_eq]
            exact hcross₂ a x ha0 hx0
          · have hnat : sixFiberNat a b = sixFiberNat x y := by
              simp [sixFiberNat, h_ab, h_xy, ha0, hx0]
            simp [hnat]
        have hlhs : (sixFiberNat a b : ℝ) - (sixFiberNat x y : ℝ) =
            (((sixFiberNat a b : ℤ) - (sixFiberNat x y : ℤ) : ℤ) : ℝ) := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        have hrhs : (sixDBarNat a y : ℝ) + (sixDBarNat x b : ℝ) =
            ((sixDBarNat a y + sixDBarNat x b : ℕ) : ℝ) := by
          rw [Nat.cast_add]
        rw [hlhs, hrhs, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hbound
  have hdBar_in : InCanelZornSet sixFiberDist sixQuotientMetric sixDomMetric sixDBarMetric :=
    ⟨hdBar_r, hdBar_g, hdBar_4pt⟩
  have hdBar_min : ∀ e : TopologicalSpace.CompatibleMetric (Fin 6),
      InCanelZornSet sixFiberDist sixQuotientMetric sixDomMetric e →
      (∀ x y : Fin 6, e x y ≤ sixDBarMetric x y) → e = sixDBarMetric := by
    intro e ⟨_, _, he4⟩ hle
    have hsDB : ∀ i j : Fin 6, sixDBarMetric i j = (sixDBarNat i j : ℝ) := fun _ _ ↦ rfl
    have h01 : e 0 1 = 10 := by
      have hlo := he4 0 1 0 0 (rfl : ((0 : Fin 6), (1 : Fin 6)) ∈ sixRel) (sixRel_equiv.refl 0)
      have h0 : sixFiberDist ⟨(0, 0), sixRel_equiv.refl 0⟩ = 0 := by
        simp [sixFiberDist, sixFiberNat]
      have h10 : sixFiberDist ⟨(0, 1), rfl⟩ = 10 := by simp [sixFiberDist, sixFiberNat]
      rw [h0, h10, sub_zero, abs_of_nonneg (by norm_num), e.dist_self 0, zero_add] at hlo
      have hle01 : e 0 1 ≤ 10 := by simpa [hsDB, sixDBarNat] using hle 0 1
      linarith
    have h03 : e 0 3 = 2 ∧ e 2 1 = 7 := by
      have hlo := he4 0 1 2 3 (rfl : ((0 : Fin 6), (1 : Fin 6)) ∈ sixRel)
        (rfl : ((2 : Fin 6), (3 : Fin 6)) ∈ sixRel)
      have hv1 : sixFiberDist ⟨(0, 1), rfl⟩ = 10 := by simp [sixFiberDist, sixFiberNat]
      have hv2 : sixFiberDist ⟨(2, 3), rfl⟩ = 1 := by simp [sixFiberDist, sixFiberNat]
      rw [hv1, hv2] at hlo
      have hle03 : e 0 3 ≤ 2 := by simpa [hsDB, sixDBarNat] using hle 0 3
      have hle21 : e 2 1 ≤ 7 := by simpa [hsDB, sixDBarNat] using hle 2 1
      have h9 : (9 : ℝ) ≤ e 0 3 + e 2 1 := by
        have : |(10 : ℝ) - 1| = 9 := by norm_num
        linarith
      exact ⟨by linarith, by linarith⟩
    have h04 : e 0 4 = 7 ∧ e 5 1 = 2 := by
      have hlo := he4 0 1 5 4 (rfl : ((0 : Fin 6), (1 : Fin 6)) ∈ sixRel)
        (rfl : ((5 : Fin 6), (4 : Fin 6)) ∈ sixRel)
      have hv1 : sixFiberDist ⟨(0, 1), rfl⟩ = 10 := by simp [sixFiberDist, sixFiberNat]
      have hv2 : sixFiberDist ⟨(5, 4), rfl⟩ = 1 := by simp [sixFiberDist, sixFiberNat]
      rw [hv1, hv2] at hlo
      have hle04 : e 0 4 ≤ 7 := by simpa [hsDB, sixDBarNat] using hle 0 4
      have hle51 : e 5 1 ≤ 2 := by simpa [hsDB, sixDBarNat] using hle 5 1
      have h9 : (9 : ℝ) ≤ e 0 4 + e 5 1 := by
        have : |(10 : ℝ) - 1| = 9 := by norm_num
        linarith
      exact ⟨by linarith, by linarith⟩
    have h24_45 : e 2 4 = 2 ∧ e 4 5 = 3 := by
      have htri : e 2 1 ≤ e 2 4 + e 4 5 + e 5 1 := by
        linarith [e.dist_triangle 2 4 1, e.dist_triangle 4 5 1]
      have hle24 : e 2 4 ≤ 2 := by simpa [hsDB, sixDBarNat] using hle 2 4
      have hle45 : e 4 5 ≤ 3 := by simpa [hsDB, sixDBarNat] using hle 4 5
      exact ⟨by linarith [h03.2, h04.2], by linarith [h03.2, h04.2]⟩
    have h32 : e 3 2 = 3 := by
      have htri : e 0 4 ≤ e 0 3 + e 3 2 + e 2 4 := by
        linarith [e.dist_triangle 0 3 4, e.dist_triangle 3 2 4]
      have hle32 : e 3 2 ≤ 3 := by simpa [hsDB, sixDBarNat] using hle 3 2
      linarith [h04.1, h03.1, h24_45.1]
    have h02 : e 0 2 = 5 := by
      have htri : e 0 4 ≤ e 0 2 + e 2 4 := e.dist_triangle 0 2 4
      have hle02 : e 0 2 ≤ 5 := by simpa [hsDB, sixDBarNat] using hle 0 2
      linarith [h04.1, h24_45.1]
    have h41 : e 4 1 = 5 := by
      have htri : e 2 1 ≤ e 2 4 + e 4 1 := e.dist_triangle 2 4 1
      have hle41 : e 4 1 ≤ 5 := by simpa [hsDB, sixDBarNat] using hle 4 1
      linarith [h03.2, h24_45.1]
    have h05 : e 0 5 = 8 := by
      have htri : e 0 1 ≤ e 0 5 + e 5 1 := e.dist_triangle 0 5 1
      have hle05 : e 0 5 ≤ 8 := by simpa [hsDB, sixDBarNat] using hle 0 5
      linarith [h01, h04.2]
    have h31 : e 3 1 = 8 := by
      have htri : e 0 1 ≤ e 0 3 + e 3 1 := e.dist_triangle 0 3 1
      have hle31 : e 3 1 ≤ 8 := by simpa [hsDB, sixDBarNat] using hle 3 1
      linarith [h01, h03.1]
    have h25 : e 2 5 = 5 := by
      have htri : e 2 1 ≤ e 2 5 + e 5 1 := e.dist_triangle 2 5 1
      have hle25 : e 2 5 ≤ 5 := by simpa [hsDB, sixDBarNat] using hle 2 5
      linarith [h03.2, h04.2]
    have h35 : e 3 5 = 6 := by
      have htri : e 3 1 ≤ e 3 5 + e 5 1 := e.dist_triangle 3 5 1
      have hle35 : e 3 5 ≤ 6 := by simpa [hsDB, sixDBarNat] using hle 3 5
      linarith [h31, h04.2]
    have h34 : e 3 4 = 5 := by
      have htri : e 0 4 ≤ e 0 3 + e 3 4 := e.dist_triangle 0 3 4
      have hle34 : e 3 4 ≤ 5 := by simpa [hsDB, sixDBarNat] using hle 3 4
      linarith [h04.1, h03.1]
    have hsymm : ∀ {a b : Fin 6} {v : ℝ}, e a b = v → e b a = v := fun h ↦ by
      rw [e.dist_comm, h]
    refine TopologicalSpace.CompatibleMetric.ext_iff'.mpr fun x y ↦ ?_
    change e x y = (sixDBarNat x y : ℝ)
    fin_cases x <;> fin_cases y
    · simp [sixDBarNat]
    · simpa [sixDBarNat] using h01
    · simpa [sixDBarNat] using h02
    · simpa [sixDBarNat] using h03.1
    · simpa [sixDBarNat] using h04.1
    · simpa [sixDBarNat] using h05
    · simpa [sixDBarNat] using hsymm h01
    · simp [sixDBarNat]
    · simpa [sixDBarNat] using hsymm h03.2
    · simpa [sixDBarNat] using hsymm h31
    · simpa [sixDBarNat] using hsymm h41
    · simpa [sixDBarNat] using hsymm h04.2
    · simpa [sixDBarNat] using hsymm h02
    · simpa [sixDBarNat] using h03.2
    · simp [sixDBarNat]
    · simpa [sixDBarNat] using hsymm h32
    · simpa [sixDBarNat] using h24_45.1
    · simpa [sixDBarNat] using h25
    · simpa [sixDBarNat] using hsymm h03.1
    · simpa [sixDBarNat] using h31
    · simpa [sixDBarNat] using h32
    · simp [sixDBarNat]
    · simpa [sixDBarNat] using h34
    · simpa [sixDBarNat] using h35
    · simpa [sixDBarNat] using hsymm h04.1
    · simpa [sixDBarNat] using h41
    · simpa [sixDBarNat] using hsymm h24_45.1
    · simpa [sixDBarNat] using hsymm h34
    · simp [sixDBarNat]
    · simpa [sixDBarNat] using h24_45.2
    · simpa [sixDBarNat] using hsymm h05
    · simpa [sixDBarNat] using h04.2
    · simpa [sixDBarNat] using hsymm h25
    · simpa [sixDBarNat] using hsymm h35
    · simpa [sixDBarNat] using hsymm h24_45.2
    · simp [sixDBarNat]
  have hab : ((4 : Fin 6), (5 : Fin 6)) ∈ sixRel := rfl
  have hd_pos : 0 < sixFiberDist ⟨(4, 5), hab⟩ := by
    simp [sixFiberDist, sixFiberNat]
  have hgt : sixFiberDist ⟨(4, 5), hab⟩ < sixDBarMetric 4 5 := by
    simp only [sixFiberDist, sixFiberNat, sixDBarMetric,
      TopologicalSpace.CompatibleMetric.ofDiscrete_apply, sixDBarNat]
    norm_num
  refine ⟨sixRel, sixRel_equiv, sixFiberDist, hRc, hd, sixQuotientMetric, sixDomMetric,
    sixDBarMetric, 4, 5, hab, hd_pos, hg_d, hg_in, hgt, hdBar_in, hdBar_min, ?_⟩
  intro ⟨_, _, hk4⟩
  have hbad := hk4 0 1 2 3 (rfl : ((0 : Fin 6), (1 : Fin 6)) ∈ sixRel)
    (rfl : ((2 : Fin 6), (3 : Fin 6)) ∈ sixRel)
  have hv1 : sixFiberDist ⟨(0, 1), rfl⟩ = 10 := by simp [sixFiberDist, sixFiberNat]
  have hv2 : sixFiberDist ⟨(2, 3), rfl⟩ = 1 := by simp [sixFiberDist, sixFiberNat]
  have hk03 : bridgeCompatibleMetric sixDBarMetric 4 5 hd_pos 0 3 ≤ 2 := by
    rw [bridgeCompatibleMetric_apply, bridgeDist_def]
    refine (min_le_left _ _).trans ?_
    simp only [sixDBarMetric, TopologicalSpace.CompatibleMetric.ofDiscrete_apply, sixDBarNat]
    norm_num
  have hk21 : bridgeCompatibleMetric sixDBarMetric 4 5 hd_pos 2 1 ≤ 5 := by
    rw [bridgeCompatibleMetric_apply, bridgeDist_def]
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    simp only [sixDBarMetric, TopologicalSpace.CompatibleMetric.ofDiscrete_apply, sixDBarNat,
      sixFiberDist, sixFiberNat]
    norm_num
  rw [hv1, hv2] at hbad
  have : |(10 : ℝ) - 1| = 9 := by norm_num
  linarith

end Section2Errata

end Papers.arxiv_2610_00344
