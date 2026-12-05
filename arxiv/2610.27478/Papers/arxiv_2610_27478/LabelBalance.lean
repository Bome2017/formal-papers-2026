module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuang Zhong, Masaki Kashima, Yaping Mao,
   "A Solution to the Kohayakawa–Prömel–Rödl Conjecture", arXiv:2610.27478,
   https://arxiv.org/abs/2610.27478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27478.CountingLemmas
public import Papers.arxiv_2610_27478.ProjectivePlaneHost

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Label Balance and Deterministic Red Edge Density of the Random Host

This module formalizes the label-balance property of the projective-plane random incidence labeling
and its deterministic red-edge density consequence under standard Lean axioms, following Section 4
of Chuang Zhong, Masaki Kashima, and Yaping Mao, *A Solution to the Kohayakawa–Prömel–Rödl
Conjecture* (`arXiv:2610.27478`).

1. **Balanced lines and label-balanced hosts**:
   defines `IsLineBalanced ω U l`, asserting that every label class `U ∩ lineClass ω l i` has
   cardinality at least `|U| / (8 * t * p)`, together with `lineLabeling`-invariance, and defines
   `IsLabelBalanced b ω`, requiring every vertex subset `U ⊆ P` with `|P| / t ^ b ≤ |U|` to admit
   at least `|P| / 2` balanced lines under `ω`.
2. **High-probability label balance**:
   proves that for `2 ≤ t` and `512 * t ^ (b + 2) ≤ p`, the product probability measure
   `incidenceMeasure P L t` fails `IsLabelBalanced b` with probability at most `exp (-2 * |P|)`, and
   satisfies `IsLabelBalanced b` with probability at least `1 - exp (-2 * |P|)`.
3. **Deterministic red-edge density**:
   proves that whenever `ω` satisfies `IsLabelBalanced b ω` and a two-coloring `C` of
   `hostGraph H ω` contains no color-`1` (blue) induced copy of `H`, every vertex set `U ⊆ P` with
   `|P| / t ^ b ≤ |U|` spans at least `|U| ^ 2 / (128 * t ^ 2)` color-`0` (red) edges in
   `C.labelGraph 0`.

## Main declarations

* `Papers.arxiv_2610_27478.IsLineBalanced`, `Papers.arxiv_2610_27478.isLineBalanced_def`,
  `Papers.arxiv_2610_27478.isLineBalanced_iff`,
  `Papers.arxiv_2610_27478.isLineBalanced_iff_of_lineLabeling_eq`
* `Papers.arxiv_2610_27478.IsLabelBalanced`, `Papers.arxiv_2610_27478.isLabelBalanced_def`,
  `Papers.arxiv_2610_27478.isLabelBalanced_iff`
* `Papers.arxiv_2610_27478.incidenceMeasure_not_isLabelBalanced_le`,
  `Papers.arxiv_2610_27478.one_sub_exp_le_incidenceMeasure_isLabelBalanced`
* `Papers.arxiv_2610_27478.inducedEdgeCount_ge_of_isLabelBalanced`

## Source correspondence (`ver_final.tex`)

* Balanced-line condition (Eq. `\label{eq:balanced-line}`, lines 730–734): `IsLineBalanced`,
  `isLineBalanced_def`, `isLineBalanced_iff`, `isLineBalanced_iff_of_lineLabeling_eq`,
  `IsLabelBalanced`, `isLabelBalanced_def`, `isLabelBalanced_iff`.
* Lemma 4.1 (`\label{lem:labels}`, lines 727–799): `incidenceMeasure_not_isLabelBalanced_le`,
  `one_sub_exp_le_incidenceMeasure_isLabelBalanced` (generalized to all `b : ℕ` without needing
  `1 ≤ b`).
* Lemma 4.2 (`\label{lem:red-density}`, lines 806–842): `inducedEdgeCount_ge_of_isLabelBalanced`.

## Formalization Notes

None.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2610_27478

/-! ### 1. Balanced Lines and Label-Balanced Host Predicates -/

section BalancedPredicates

/-- A line `l` is balanced for a vertex subset `U` under incidence labeling `ω` if every label
class `U ∩ lineClass ω l i` (`i : Fin t`) contains at least `|U| / (8 * t * p)` points, where `p`
is the order of the projective plane. -/
@[expose]
def IsLineBalanced {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] {t : ℕ}
    (ω : IncidenceLabeling P L t) (U : Set P) (l : L) : Prop :=
  ∀ i : Fin t,
    (U.ncard : ℝ) / (8 * (t : ℝ) * (Configuration.ProjectivePlane.order P L : ℝ)) ≤
      ((U ∩ lineClass ω l i).ncard : ℝ)

/-- Definitional unfolding of `IsLineBalanced`. -/
lemma isLineBalanced_def {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    {t : ℕ} (ω : IncidenceLabeling P L t) (U : Set P) (l : L) :
    IsLineBalanced ω U l =
      (∀ i : Fin t,
        (U.ncard : ℝ) / (8 * (t : ℝ) * (Configuration.ProjectivePlane.order P L : ℝ)) ≤
          ((U ∩ lineClass ω l i).ncard : ℝ)) := by rfl

/-- Characterization of `IsLineBalanced`. -/
@[simp, grind =]
theorem isLineBalanced_iff {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    {t : ℕ} {ω : IncidenceLabeling P L t} {U : Set P} {l : L} :
    IsLineBalanced ω U l ↔
      ∀ i : Fin t,
        (U.ncard : ℝ) / (8 * (t : ℝ) * (Configuration.ProjectivePlane.order P L : ℝ)) ≤
          ((U ∩ lineClass ω l i).ncard : ℝ) := Iff.rfl

/-- `IsLineBalanced ω U l` depends on `ω` solely through the line restriction `lineLabeling l ω`.
-/
theorem isLineBalanced_iff_of_lineLabeling_eq {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {t : ℕ} {ω ω' : IncidenceLabeling P L t}
    {U : Set P} {l : L} (h : lineLabeling l ω = lineLabeling l ω') :
    IsLineBalanced ω U l ↔ IsLineBalanced ω' U l := by
  simp only [isLineBalanced_iff]
  exact forall_congr' fun i ↦ by rw [lineClass_eq_of_lineLabeling_eq h i]

/-- An incidence labeling `ω` is label-balanced at threshold exponent `b` if every vertex subset
`U ⊆ P` of size at least `|P| / t ^ b` admits at least `|P| / 2` balanced lines for `U` under
`ω`. -/
@[expose]
def IsLabelBalanced {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] {t : ℕ} (b : ℕ) (ω : IncidenceLabeling P L t) : Prop :=
  ∀ U : Set P, (Fintype.card P : ℝ) / (t : ℝ) ^ b ≤ (U.ncard : ℝ) →
    (Fintype.card P : ℝ) / 2 ≤ (({l : L | IsLineBalanced (P := P) ω U l}).ncard : ℝ)

/-- Definitional unfolding of `IsLabelBalanced`. -/
lemma isLabelBalanced_def {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] {t : ℕ} (b : ℕ) (ω : IncidenceLabeling P L t) :
    IsLabelBalanced b ω =
      (∀ U : Set P, (Fintype.card P : ℝ) / (t : ℝ) ^ b ≤ (U.ncard : ℝ) →
        (Fintype.card P : ℝ) / 2 ≤ (({l : L | IsLineBalanced (P := P) ω U l}).ncard : ℝ)) := by
  rfl

/-- Characterization of `IsLabelBalanced`. -/
@[simp, grind =]
theorem isLabelBalanced_iff {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] {t : ℕ} {b : ℕ} {ω : IncidenceLabeling P L t} :
    IsLabelBalanced b ω ↔
      ∀ U : Set P, (Fintype.card P : ℝ) / (t : ℝ) ^ b ≤ (U.ncard : ℝ) →
        (Fintype.card P : ℝ) / 2 ≤ (({l : L | IsLineBalanced (P := P) ω U l}).ncard : ℝ) :=
  Iff.rfl

end BalancedPredicates

/-! ### 2. High-Probability Label Balance -/

section LabelBalanceProbability

private def lineUnbalancedFiber {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {t : ℕ} (U : Set P) (l : L) :
    Set ({x : P // x ∈ l} → Fin t) :=
  {g | ∃ i : Fin t,
    ((U ∩ {x : P | ∃ hx : x ∈ l, g ⟨x, hx⟩ = i}).ncard : ℝ) <
      (U.ncard : ℝ) / (8 * (t : ℝ) * (Configuration.ProjectivePlane.order P L : ℝ))}

private lemma preimage_lineUnbalancedFiber {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {t : ℕ} (U : Set P) (l : L) :
    {ω : IncidenceLabeling P L t | ¬ IsLineBalanced (P := P) ω U l} =
      lineLabeling l ⁻¹' lineUnbalancedFiber U l := by
  ext ω
  simp only [Set.mem_ofPred_eq, isLineBalanced_iff, not_forall, not_le, Set.mem_preimage,
    lineUnbalancedFiber, lineClass_def, lineLabeling_apply]

private lemma threshold_mul_order_le_ncard {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Finite L] {t b : ℕ} (ht : 1 ≤ t)
    (hp : 512 * t ^ (b + 2) ≤ Configuration.ProjectivePlane.order P L) {U : Set P}
    (hU : (Fintype.card P : ℝ) / (t : ℝ) ^ b ≤ (U.ncard : ℝ)) :
    (512 : ℝ) * (t : ℝ) ^ 2 * (Configuration.ProjectivePlane.order P L : ℝ) ≤ (U.ncard : ℝ) := by
  set p : ℕ := Configuration.ProjectivePlane.order P L
  have hcardP : Fintype.card P = p ^ 2 + p + 1 := Configuration.ProjectivePlane.card_points P L
  have hN_ge : (p : ℝ) ^ 2 ≤ (Fintype.card P : ℝ) :=
    by exact_mod_cast (by omega : p ^ 2 ≤ Fintype.card P)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hp_r : 512 * (t : ℝ) ^ (b + 2) ≤ (p : ℝ) := by exact_mod_cast hp
  have htb_pos : (0 : ℝ) < (t : ℝ) ^ b := pow_pos ht_pos b
  have hmul : (512 : ℝ) * (t : ℝ) ^ 2 * (p : ℝ) * (t : ℝ) ^ b ≤ (Fintype.card P : ℝ) := by
    calc
      (512 : ℝ) * (t : ℝ) ^ 2 * (p : ℝ) * (t : ℝ) ^ b
        = (512 * (t : ℝ) ^ (b + 2)) * (p : ℝ) := by rw [pow_add]; ring
      _ ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hp_r (Nat.cast_nonneg p)
      _ = (p : ℝ) ^ 2 := (sq _).symm
      _ ≤ (Fintype.card P : ℝ) := hN_ge
  exact ((le_div_iff₀ htb_pos).mpr hmul).trans hU

private lemma incidenceMeasure_not_mem_lineClass_lt_le {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} (ht : 1 ≤ t)
    {U : Set P} {l : L}
    (hU : (512 : ℝ) * (t : ℝ) ^ 2 * (Configuration.ProjectivePlane.order P L : ℝ) ≤
      (U.ncard : ℝ))
    (hl : (U.ncard : ℝ) / (4 * (Configuration.ProjectivePlane.order P L : ℝ)) ≤
      ((U ∩ linePoints l).ncard : ℝ))
    (i : Fin t) :
    (incidenceMeasure P L t).real
        {ω : IncidenceLabeling P L t |
          ((U ∩ lineClass ω l i).ncard : ℝ) <
            (U.ncard : ℝ) / (8 * (t : ℝ) * (Configuration.ProjectivePlane.order P L : ℝ))} ≤
      Real.exp (-16 * (t : ℝ)) := by
  classical
  let _ : NeZero t := ⟨by omega⟩
  let _ : Fintype {x : P // x ∈ l} := Fintype.ofFinite _
  let _ : Fintype P := Fintype.ofFinite P
  set p : ℕ := Configuration.ProjectivePlane.order P L
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (by have := Configuration.ProjectivePlane.one_lt_order P L; omega : 0 < p)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  let X : {x : P // x ∈ l} → IncidenceLabeling P L t → ℝ :=
    fun x ω ↦ if ω ⟨(x.1, l), x.2⟩ = i then 1 else 0
  let s : Finset {x : P // x ∈ l} := Finset.univ.filter fun x ↦ x.1 ∈ U
  have hindep : ProbabilityTheory.iIndepFun X (incidenceMeasure P L t) :=
    (iIndepFun_linePointEval_incidenceMeasure (P := P) (L := L) (t := t) l).comp
      (fun _ k ↦ if k = i then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  have hX : ∀ x ∈ s, AEMeasurable (X x) (incidenceMeasure P L t) :=
    fun _ _ ↦ (measurable_of_incidenceLabeling _).aemeasurable
  have h01 : ∀ x ∈ s, ∀ᵐ ω ∂(incidenceMeasure P L t), X x ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun x _ ↦ Filter.Eventually.of_forall fun ω ↦ by dsimp [X]; split_ifs <;> simp
  have hint : ∀ x : {x : P // x ∈ l},
      ∫ ω, X x ω ∂(incidenceMeasure P L t) = 1 / (t : ℝ) := fun x ↦ by
    have hind_eq : X x = {ω : IncidenceLabeling P L t | ω ⟨(x.1, l), x.2⟩ = i}.indicator
        (1 : IncidenceLabeling P L t → ℝ) := by
      funext ω; simp only [X, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [hind_eq, integral_indicator_one (measurableSet_of_incidenceLabeling _),
      incidenceMeasure_real_eval_eq]
  have hm_eq : (∑ x ∈ s, ∫ ω, X x ω ∂(incidenceMeasure P L t)) =
      (s.card : ℝ) / (t : ℝ) := by
    simp_rw [hint, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hs_card : s.card = (U ∩ linePoints l).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Set.mem_toFinset.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ by
        obtain ⟨hyU, hyl⟩ := Set.mem_toFinset.mp hy
        exact ⟨⟨y, hyl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyU⟩, rfl⟩)
  have hsum_eq : ∀ ω : IncidenceLabeling P L t,
      (∑ x ∈ s, X x ω) = ((U ∩ lineClass ω l i).ncard : ℝ) := fun ω ↦ by
    have hcard_eq : (s.filter fun x ↦ ω ⟨(x.1, l), x.2⟩ = i).card =
        (U ∩ lineClass ω l i).ncard := by
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ by
          obtain ⟨hxs, hxi⟩ := Finset.mem_filter.mp hx
          exact Set.mem_toFinset.mpr ⟨(Finset.mem_filter.mp hxs).2, x.2, hxi⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ by
          obtain ⟨hyU, hyl, hyi⟩ := Set.mem_toFinset.mp hy
          exact ⟨⟨y, hyl⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyU⟩, hyi⟩, rfl⟩)
    rw [← hcard_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [X]; split_ifs <;> simp
  set m : ℝ := ∑ x ∈ s, ∫ ω, X x ω ∂(incidenceMeasure P L t)
  have hm_ge : (U.ncard : ℝ) / (4 * (t : ℝ) * (p : ℝ)) ≤ m := by
    rw [hm_eq, hs_card, div_le_div_iff₀ (by positivity) ht_pos]
    have hl' := (div_le_iff₀ (by positivity)).mp hl
    nlinarith [ht_pos]
  have hsub :
      {ω : IncidenceLabeling P L t |
        ((U ∩ lineClass ω l i).ncard : ℝ) < (U.ncard : ℝ) / (8 * (t : ℝ) * (p : ℝ))} ⊆
      {ω : IncidenceLabeling P L t |
        ∑ x ∈ s, X x ω ≤ (1 - (1 / 2 : ℝ)) * m} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hsum_eq ω]
    have hhalf_eq : (U.ncard : ℝ) / (8 * (t : ℝ) * (p : ℝ)) =
        (1 - (1 / 2 : ℝ)) * ((U.ncard : ℝ) / (4 * (t : ℝ) * (p : ℝ))) := by ring
    have hhalf : (U.ncard : ℝ) / (8 * (t : ℝ) * (p : ℝ)) ≤ (1 - (1 / 2 : ℝ)) * m := by
      rw [hhalf_eq]; linarith
    exact hω.le.trans hhalf
  have hcher := hindep.measureReal_sum_le_one_sub_mul_le_exp hX h01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hexp_le : Real.exp (-m * (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-16 * (t : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hU_div : 16 * (t : ℝ) ≤ (U.ncard : ℝ) / (32 * (t : ℝ) * (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hdiv_eq : (U.ncard : ℝ) / (32 * (t : ℝ) * (p : ℝ)) =
        ((U.ncard : ℝ) / (4 * (t : ℝ) * (p : ℝ))) / 8 := by ring
    have hm_div_eq : (-m * (1 / 2 : ℝ) ^ 2 / 2) = -(m / 8) := by ring
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hcher.trans hexp_le)

private lemma incidenceMeasure_not_isLineBalanced_le {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} (ht : 1 ≤ t)
    {U : Set P} {l : L}
    (hU : (512 : ℝ) * (t : ℝ) ^ 2 * (Configuration.ProjectivePlane.order P L : ℝ) ≤
      (U.ncard : ℝ))
    (hl : (U.ncard : ℝ) / (4 * (Configuration.ProjectivePlane.order P L : ℝ)) ≤
      ((U ∩ linePoints l).ncard : ℝ)) :
    (incidenceMeasure P L t).real
        {ω : IncidenceLabeling P L t | ¬ IsLineBalanced (P := P) ω U l} ≤
      (t : ℝ) * Real.exp (-16 * (t : ℝ)) := by
  let _ : NeZero t := ⟨by omega⟩
  have hunion :
      {ω : IncidenceLabeling P L t | ¬ IsLineBalanced (P := P) ω U l} =
        ⋃ i ∈ (Finset.univ : Finset (Fin t)),
          {ω : IncidenceLabeling P L t |
            ((U ∩ lineClass ω l i).ncard : ℝ) <
              (U.ncard : ℝ) / (8 * (t : ℝ) * (Configuration.ProjectivePlane.order P L : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isLineBalanced_iff, not_forall, not_le, Set.mem_iUnion,
      Finset.mem_univ, exists_true_left]
  rw [hunion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    ∑ i ∈ (Finset.univ : Finset (Fin t)),
        (incidenceMeasure P L t).real
          {ω | ((U ∩ lineClass ω l i).ncard : ℝ) <
            (U.ncard : ℝ) / (8 * (t : ℝ) * (Configuration.ProjectivePlane.order P L : ℝ))}
      ≤ ∑ _i ∈ (Finset.univ : Finset (Fin t)), Real.exp (-16 * (t : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ incidenceMeasure_not_mem_lineClass_lt_le ht hU hl i
    _ = (t : ℝ) * Real.exp (-16 * (t : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma incidenceMeasure_ncard_balanced_lt_le {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Finite L] {t b : ℕ} (ht : 2 ≤ t)
    (hp : 512 * t ^ (b + 2) ≤ Configuration.ProjectivePlane.order P L) {U : Set P}
    (hU : (Fintype.card P : ℝ) / (t : ℝ) ^ b ≤ (U.ncard : ℝ)) :
    (incidenceMeasure P L t).real
        {ω : IncidenceLabeling P L t |
          (({l : L | IsLineBalanced (P := P) ω U l}).ncard : ℝ) < (Fintype.card P : ℝ) / 2} ≤
      (2 : ℝ) ^ Fintype.card P *
        ((t : ℝ) * Real.exp (-16 * (t : ℝ))) ^ ((Fintype.card P : ℝ) / 4) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let _ : NeZero t := ⟨by omega⟩
  let _ : ∀ l : L, Fintype {x : P // x ∈ l} := fun l ↦ Fintype.ofFinite _
  set p : ℕ := Configuration.ProjectivePlane.order P L
  set N : ℕ := Fintype.card P
  have ht1 : 1 ≤ t := by omega
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have h512 : (512 : ℝ) * (t : ℝ) ^ 2 * (p : ℝ) ≤ (U.ncard : ℝ) :=
    threshold_mul_order_le_ncard ht1 hp hU
  have h64 : (64 : ℝ) * (p : ℝ) ≤ (U.ncard : ℝ) := by
    have h4 : (4 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  let Q : Set L := {l : L | (U.ncard : ℝ) / (4 * (p : ℝ)) ≤ ((U ∩ linePoints l).ncard : ℝ)}
  have hQ_card : 3 * (N : ℝ) / 4 ≤ (Q.ncard : ℝ) := ncard_lines_large_inter_ge h64
  set r : ℕ := Nat.ceil ((N : ℝ) / 4)
  let Ffam : Finset (Finset L) := Q.toFinset.powersetCard r
  have hsub :
      {ω : IncidenceLabeling P L t |
        (({l : L | IsLineBalanced (P := P) ω U l}).ncard : ℝ) < (N : ℝ) / 2} ⊆
      ⋃ F ∈ Ffam, ⋂ l ∈ F, {ω : IncidenceLabeling P L t | ¬ IsLineBalanced (P := P) ω U l} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    let goodQ : Finset L := Q.toFinset.filter fun l ↦ IsLineBalanced (P := P) ω U l
    let badQ : Finset L := Q.toFinset.filter fun l ↦ ¬ IsLineBalanced (P := P) ω U l
    have hdisj_gb : Disjoint goodQ badQ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion_gb : goodQ ∪ badQ = Q.toFinset := by
      ext l; simp only [goodQ, badQ, Finset.mem_union, Finset.mem_filter]; tauto
    have hpart : goodQ.card + badQ.card = Q.ncard := by
      rw [← Finset.card_union_of_disjoint hdisj_gb, hunion_gb, ← Set.ncard_coe_finset,
        Set.coe_toFinset]
    have hgood_lt : (goodQ.card : ℝ) < (N : ℝ) / 2 := by
      have hsub_good : goodQ ⊆ ({l : L | IsLineBalanced (P := P) ω U l}).toFinset := by
        intro l hl
        exact Set.mem_toFinset.mpr (Finset.mem_filter.mp hl).2
      have hle_good : (goodQ.card : ℝ) ≤
          (({l : L | IsLineBalanced (P := P) ω U l}).ncard : ℝ) := by
        rw [Set.ncard_eq_toFinset_card']
        exact_mod_cast Finset.card_le_card hsub_good
      exact hle_good.trans_lt hω
    have hbad_ge : (N : ℝ) / 4 ≤ (badQ.card : ℝ) := by
      have hpart_r : (goodQ.card : ℝ) + (badQ.card : ℝ) = (Q.ncard : ℝ) := by exact_mod_cast hpart
      linarith
    have hr_le : r ≤ badQ.card := Nat.ceil_le.mpr hbad_ge
    obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hr_le
    refine Set.mem_iUnion₂.mpr ⟨F, Finset.mem_powersetCard.mpr ⟨?_, hFcard⟩, ?_⟩
    · exact hFsub.trans (Finset.filter_subset _ _)
    · exact Set.mem_iInter₂.mpr fun l hl ↦ (Finset.mem_filter.mp (hFsub hl)).2
  set η₀ : ℝ := (t : ℝ) * Real.exp (-16 * (t : ℝ))
  have hη₀_pos : 0 < η₀ := mul_pos (by positivity) (Real.exp_pos _)
  have hη₀_le_one : η₀ ≤ 1 := by
    have hte : (t : ℝ) ≤ Real.exp (16 * (t : ℝ)) := by
      linarith [Real.add_one_le_exp (16 * (t : ℝ))]
    calc
      η₀ = (t : ℝ) * Real.exp (-16 * (t : ℝ)) := rfl
      _ ≤ Real.exp (16 * (t : ℝ)) * Real.exp (-16 * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hte (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hF_bound : ∀ F ∈ Ffam,
      (incidenceMeasure P L t).real
          (⋂ l ∈ F, {ω : IncidenceLabeling P L t | ¬ IsLineBalanced (P := P) ω U l}) ≤
        η₀ ^ ((N : ℝ) / 4) := fun F hF ↦ by
    have hind :=
      (iIndepFun_lineLabeling_incidenceMeasure (P := P) (L := L)
          (t := t)).measure_inter_preimage_eq_mul
        F (sets := fun l ↦ lineUnbalancedFiber (P := P) U l)
        (fun l _ ↦ (Set.toFinite _).measurableSet)
    have hinter_eq :
        (⋂ l ∈ F, {ω : IncidenceLabeling P L t | ¬ IsLineBalanced (P := P) ω U l}) =
          ⋂ l ∈ F, lineLabeling l ⁻¹' lineUnbalancedFiber (P := P) U l := by
      refine Set.iInter₂_congr fun l _ ↦ preimage_lineUnbalancedFiber U l
    rw [hinter_eq, Measure.real, hind, ENNReal.toReal_prod]
    have hprod_le :
        (∏ l ∈ F,
          ((incidenceMeasure P L t) (lineLabeling l ⁻¹' lineUnbalancedFiber (P := P) U l)).toReal) ≤
          ∏ _l ∈ F, η₀ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun l hl ↦ ?_
      rw [← preimage_lineUnbalancedFiber U l, ← Measure.real]
      have hlQ : l ∈ Q := Set.mem_toFinset.mp ((Finset.mem_powersetCard.mp hF).1 hl)
      exact incidenceMeasure_not_isLineBalanced_le ht1 h512 hlQ
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hF).2] at hprod_le
    refine hprod_le.trans ?_
    rw [← Real.rpow_natCast η₀ r]
    exact Real.rpow_le_rpow_of_exponent_ge hη₀_pos hη₀_le_one (Nat.le_ceil _)
  have hFfam_card : (Ffam.card : ℝ) ≤ (2 : ℝ) ^ N := by
    have hsub_pow : Ffam ⊆ (Finset.univ : Finset L).powerset := fun F _ ↦
      Finset.mem_powerset.mpr (Finset.subset_univ F)
    have hcard_le : Ffam.card ≤ 2 ^ Fintype.card L := by
      simpa [Finset.card_powerset, Finset.card_univ] using Finset.card_le_card hsub_pow
    rw [← Configuration.ProjectivePlane.card_points_eq_card_lines P L] at hcard_le
    exact_mod_cast hcard_le
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    ∑ F ∈ Ffam,
        (incidenceMeasure P L t).real
          (⋂ l ∈ F, {ω : IncidenceLabeling P L t | ¬ IsLineBalanced (P := P) ω U l})
      ≤ ∑ _F ∈ Ffam, η₀ ^ ((N : ℝ) / 4) := Finset.sum_le_sum hF_bound
    _ = (Ffam.card : ℝ) * η₀ ^ ((N : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ N * η₀ ^ ((N : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hFfam_card (Real.rpow_nonneg hη₀_pos.le _)

/-- Under `2 ≤ t` and `512 * t ^ (b + 2) ≤ order P L`, the probability that the uniform random
incidence labeling `incidenceMeasure P L t` fails `IsLabelBalanced b` is at most
`Real.exp (-2 * Fintype.card P)`. -/
theorem incidenceMeasure_not_isLabelBalanced_le {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Finite L] {t b : ℕ}
    (ht : 2 ≤ t) (hp : 512 * t ^ (b + 2) ≤ Configuration.ProjectivePlane.order P L) :
    (incidenceMeasure P L t).real {ω | ¬ IsLabelBalanced (P := P) (L := L) b ω} ≤
      Real.exp (-2 * (Fintype.card P : ℝ)) := by
  classical
  let _ : NeZero t := ⟨by omega⟩
  set N : ℕ := Fintype.card P
  let Ufam : Finset (Finset P) :=
    Finset.univ.filter fun U : Finset P ↦ (N : ℝ) / (t : ℝ) ^ b ≤ (U.card : ℝ)
  have hsub :
      {ω : IncidenceLabeling P L t | ¬ IsLabelBalanced (P := P) (L := L) b ω} ⊆
        ⋃ U ∈ Ufam,
          {ω : IncidenceLabeling P L t |
            (({l : L | IsLineBalanced (P := P) ω (U : Set P) l}).ncard : ℝ) < (N : ℝ) / 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, isLabelBalanced_iff, not_forall, not_le] at hω
    obtain ⟨U, hU, hlt⟩ := hω
    refine Set.mem_iUnion₂.mpr ⟨U.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rwa [← Set.ncard_eq_toFinset_card']
    · simpa [Set.coe_toFinset] using hlt
  have hUfam_card : (Ufam.card : ℝ) ≤ (2 : ℝ) ^ N := by
    have hle : Ufam.card ≤ 2 ^ N :=
      (Finset.card_filter_le (Finset.univ : Finset (Finset P)) _).trans_eq
        (by rw [Finset.card_univ, Fintype.card_finset])
    exact_mod_cast hle
  set η₀ : ℝ := (t : ℝ) * Real.exp (-16 * (t : ℝ))
  have hη₀_pos : 0 < η₀ := mul_pos (by positivity) (Real.exp_pos _)
  have hunion :
      (incidenceMeasure P L t).real {ω | ¬ IsLabelBalanced (P := P) (L := L) b ω} ≤
        (4 : ℝ) ^ N * η₀ ^ ((N : ℝ) / 4) := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    calc
      ∑ U ∈ Ufam,
          (incidenceMeasure P L t).real
            {ω | (({l : L | IsLineBalanced (P := P) ω (U : Set P) l}).ncard : ℝ) <
              (N : ℝ) / 2}
        ≤ ∑ _U ∈ Ufam, (2 : ℝ) ^ N * η₀ ^ ((N : ℝ) / 4) := by
          refine Finset.sum_le_sum fun U hU ↦ ?_
          have hU' : (N : ℝ) / (t : ℝ) ^ b ≤ ((U : Set P).ncard : ℝ) := by
            rw [Set.ncard_coe_finset]
            exact (Finset.mem_filter.mp hU).2
          exact incidenceMeasure_ncard_balanced_lt_le ht hp hU'
      _ = (Ufam.card : ℝ) * ((2 : ℝ) ^ N * η₀ ^ ((N : ℝ) / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ N * η₀ ^ ((N : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hUfam_card (by positivity)
      _ = (4 : ℝ) ^ N * η₀ ^ ((N : ℝ) / 4) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  have h4_eq : (4 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 4) := by
    rw [← Real.rpow_natCast (4 : ℝ) N, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
  have hη_eq : η₀ ^ ((N : ℝ) / 4) =
      Real.exp (((N : ℝ) / 4) * (Real.log (t : ℝ) - 16 * (t : ℝ))) := by
    rw [Real.rpow_def_of_pos hη₀_pos, mul_comm]
    congr 1; congr 1
    dsimp [η₀]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlog4 : Real.log 4 < 2 := by
    have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h2 : Real.exp 2 = (Real.exp (1 / 2)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hpow : (81 / 16 : ℝ) ≤ (Real.exp (1 / 2)) ^ 4 := by
        calc
          (81 / 16 : ℝ) = (3 / 2 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp (1 / 2)) ^ 4 := pow_le_pow_left₀ (by norm_num) hhalf 4
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4)).mpr hexp2
  have hlogt : Real.log (t : ℝ) ≤ (t : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hexp_coef : Real.log 4 + Real.log (t : ℝ) / 4 - 4 * (t : ℝ) ≤ -2 := by linarith
  refine hunion.trans ?_
  rw [h4_eq, hη_eq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have halg : (N : ℝ) * Real.log 4 + (N : ℝ) / 4 * (Real.log (t : ℝ) - 16 * (t : ℝ)) =
      (N : ℝ) * (Real.log 4 + Real.log (t : ℝ) / 4 - 4 * (t : ℝ)) := by ring
  rw [halg]
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

/-- Complementary success probability bound: under `2 ≤ t` and `512 * t ^ (b + 2) ≤ order P L`,
`incidenceMeasure P L t` satisfies `IsLabelBalanced b` with probability at least
`1 - Real.exp (-2 * Fintype.card P)`. -/
theorem one_sub_exp_le_incidenceMeasure_isLabelBalanced {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Finite L] {t b : ℕ}
    (ht : 2 ≤ t) (hp : 512 * t ^ (b + 2) ≤ Configuration.ProjectivePlane.order P L) :
    1 - Real.exp (-2 * (Fintype.card P : ℝ)) ≤
      (incidenceMeasure P L t).real {ω | IsLabelBalanced (P := P) (L := L) b ω} := by
  let _ : NeZero t := ⟨by omega⟩
  have hcompl :
      {ω : IncidenceLabeling P L t | ¬ IsLabelBalanced (P := P) (L := L) b ω} =
        {ω : IncidenceLabeling P L t | IsLabelBalanced (P := P) (L := L) b ω}ᶜ := rfl
  have hprob := incidenceMeasure_not_isLabelBalanced_le (P := P) (L := L) ht hp
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_of_incidenceLabeling _)] at hprob
  linarith

end LabelBalanceProbability

/-! ### 3. Deterministic Red-Edge Density in Label-Balanced Hosts -/

section RedDensity

private lemma sum_inducedEdgeCount_inter_linePoints_le {P L : Type*} [Membership P L]
    [Configuration.HasLines P L] [Finite P] (R : SimpleGraph P) (U : Set P) (S : Finset L) :
    ∑ l ∈ S, inducedEdgeCount R (U ∩ linePoints l) ≤ inducedEdgeCount R U := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let mapEdge {A : Set P} (e : Sym2 A) : Sym2 P := e.map Subtype.val
  have hinj_map : ∀ {A : Set P}, Function.Injective (mapEdge (A := A)) := by
    intro A e₁ e₂ h
    induction e₁ using Sym2.inductionOn with | hf x₁ y₁ =>
    induction e₂ using Sym2.inductionOn with | hf x₂ y₂ =>
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext h1) (Subtype.ext h2)
    · rw [Sym2.eq_swap]
      exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext h2) (Subtype.ext h1)
  let E_U : Finset (Sym2 P) := (R.induce U).edgeFinset.image mapEdge
  let E_line (l : L) : Finset (Sym2 P) :=
    (R.induce (U ∩ linePoints l)).edgeFinset.image mapEdge
  have hEU_card : E_U.card = inducedEdgeCount R U := by
    rw [Finset.card_image_of_injective _ hinj_map, inducedEdgeCount_def,
      SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have hEl_card : ∀ l : L, (E_line l).card = inducedEdgeCount R (U ∩ linePoints l) := fun l ↦ by
    rw [Finset.card_image_of_injective _ hinj_map, inducedEdgeCount_def,
      SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have hsub : ∀ l ∈ S, E_line l ⊆ E_U := fun l _ f hf ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    induction e using Sym2.inductionOn with | hf x y =>
    have hadj : R.Adj x.1 y.1 := by simpa using he
    refine Finset.mem_image.mpr ⟨s(⟨x.1, x.2.1⟩, ⟨y.1, y.2.1⟩), ?_, rfl⟩
    simpa using hadj
  have hdisj : (S : Set L).PairwiseDisjoint E_line := by
    intro l₁ _ l₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hf₁
    obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hf₂
    induction e₁ using Sym2.inductionOn with | hf x₁ y₁ =>
    induction e₂ using Sym2.inductionOn with | hf x₂ y₂ =>
    have hadj₁ : R.Adj x₁.1 y₁.1 := by simpa using he₁
    have hxy₁ : x₁.1 ≠ y₁.1 := R.ne_of_adj hadj₁
    have hline₁ : Configuration.HasLines.mkLine hxy₁ = l₁ :=
      mkLine_eq_of_mem hxy₁ x₁.2.2 y₁.2.2
    have hseq : s(x₂.1, y₂.1) = s(x₁.1, y₁.1) := by simpa [mapEdge] using heq
    have hline₂ : Configuration.HasLines.mkLine hxy₁ = l₂ := by
      rcases Sym2.eq_iff.mp hseq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact mkLine_eq_of_mem hxy₁ (hx ▸ x₂.2.2) (hy ▸ y₂.2.2)
      · exact mkLine_eq_of_mem hxy₁ (hy ▸ y₂.2.2) (hx ▸ x₂.2.2)
    exact hne (hline₁.symm.trans hline₂)
  rw [← hEU_card]
  calc
    ∑ l ∈ S, inducedEdgeCount R (U ∩ linePoints l)
      = ∑ l ∈ S, (E_line l).card := Finset.sum_congr rfl fun l _ ↦ (hEl_card l).symm
    _ = (S.biUnion E_line).card := (Finset.card_biUnion hdisj).symm
    _ ≤ E_U.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

private lemma red_edgeCount_line_ge {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} (ht : 1 ≤ t)
    {ω : IncidenceLabeling P L t} (H : SimpleGraph (Fin t))
    (C : (hostGraph H ω).EdgeLabeling (Fin 2))
    (hno_blue : ¬ HasMonoInducedCopy (hostGraph H ω) C 1 H) {U : Set P} {l : L}
    (hl : IsLineBalanced (P := P) ω U l) (hU_pos : 0 < (U.ncard : ℝ)) :
    ((U.ncard : ℝ) / (8 * (t : ℝ) * (Configuration.ProjectivePlane.order P L : ℝ))) ^ 2 ≤
      (inducedEdgeCount (C.labelGraph 0) (U ∩ linePoints l) : ℝ) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  set p : ℕ := Configuration.ProjectivePlane.order P L
  set R : SimpleGraph P := C.labelGraph 0
  set q : ℝ := (U.ncard : ℝ) / (8 * (t : ℝ) * (p : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have := Configuration.ProjectivePlane.one_lt_order P L
    exact_mod_cast (by omega : 0 < p)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hq_pos : 0 < q := by positivity
  let W : Fin t → Finset P := fun i ↦ (U ∩ lineClass ω l i).toFinset
  have hW_ge : ∀ i : Fin t, q ≤ ((W i).card : ℝ) := fun i ↦ by
    rw [← Set.ncard_eq_toFinset_card']
    exact hl i
  have hW_pos : ∀ i : Fin t, 0 < (W i).card := fun i ↦ by
    exact_mod_cast (hq_pos.trans_le (hW_ge i))
  let T : Finset (Fin t → P) := Fintype.piFinset W
  have hT_card : T.card = ∏ i : Fin t, (W i).card := Fintype.card_piFinset W
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
    rw [hT_card, Nat.cast_prod]
    exact Finset.prod_pos fun i _ ↦ by exact_mod_cast hW_pos i
  let badT (e : Sym2 (Fin t)) : Finset (Fin t → P) :=
    T.filter fun τ ↦ ∃ u v : Fin t, e = s(u, v) ∧ R.Adj (τ u) (τ v)
  have hT_cover : T ⊆ H.edgeFinset.biUnion badT := fun τ hτ ↦ by
    have hτW : ∀ i : Fin t, τ i ∈ lineClass ω l i := fun i ↦
      (Set.mem_toFinset.mp ((Fintype.mem_piFinset.mp hτ) i)).2
    let f : H ↪g hostGraph H ω := hostGraph_embedding_of_lineClass H ω hτW
    have hnot_blue : ¬ ∀ ⦃u v : Fin t⦄, H.Adj u v → (C.labelGraph 1).Adj (f u) (f v) :=
      fun hall ↦ hno_blue (hasMonoInducedCopy_iff_embedding.mpr ⟨f, hall⟩)
    push Not at hnot_blue
    obtain ⟨u, v, huv, hnot1⟩ := hnot_blue
    have hadj_host : (hostGraph H ω).Adj (τ u) (τ v) := f.map_rel_iff.mpr huv
    have hcol0 : R.Adj (τ u) (τ v) := by
      refine (SimpleGraph.EdgeLabeling.labelGraph_adj (τ u) (τ v)).mpr ⟨hadj_host, ?_⟩
      by_cases hc : C ⟨s(τ u, τ v), hadj_host⟩ = 1
      · exfalso
        exact hnot1 ((SimpleGraph.EdgeLabeling.labelGraph_adj (τ u) (τ v)).mpr ⟨hadj_host, hc⟩)
      · exact Fin.ext (by have := (C ⟨s(τ u, τ v), hadj_host⟩).isLt; omega)
    exact Finset.mem_biUnion.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv,
      Finset.mem_filter.mpr ⟨hτ, u, v, rfl, hcol0⟩⟩
  let redPairs (i j : Fin t) : Finset (P × P) :=
    (W i ×ˢ W j).filter fun p ↦ R.Adj p.1 p.2
  have hredPairs_symm : ∀ i j : Fin t, (redPairs i j).card = (redPairs j i).card := fun i j ↦ by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        obtain ⟨hpW, hadj⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpW
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, R.adj_symm hadj⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ by
        obtain ⟨hqW, hadj⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqW
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, R.adj_symm hadj⟩, Prod.ext rfl rfl⟩)
  let edgeRedCount : Sym2 (Fin t) → ℕ :=
    Sym2.lift ⟨fun i j ↦ (redPairs i j).card, hredPairs_symm⟩
  have hbad_le : ∀ e ∈ H.edgeFinset,
      ((badT e).card : ℝ) / (T.card : ℝ) ≤ (edgeRedCount e : ℝ) / q ^ 2 := fun e he ↦ by
    induction e using Sym2.inductionOn with | hf i j =>
    have hij : i ≠ j := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    let rest : Finset (Fin t) := (Finset.univ.erase i).erase j
    let Trest : Finset (rest → P) := Fintype.piFinset fun k : rest ↦ W k.1
    let splitMap : (Fin t → P) → (P × P) × (rest → P) :=
      fun τ ↦ ((τ i, τ j), fun k ↦ τ k.1)
    have hmaps : ∀ τ ∈ badT s(i, j), splitMap τ ∈ redPairs i j ×ˢ Trest := fun τ hτ ↦ by
      obtain ⟨hτT, u, v, huv, hadj⟩ := Finset.mem_filter.mp hτ
      have hτW := Fintype.mem_piFinset.mp hτT
      have hadj_ij : R.Adj (τ i) (τ j) := by
        rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact R.adj_symm hadj
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hτW i, hτW j⟩, hadj_ij⟩,
        Fintype.mem_piFinset.mpr fun k ↦ hτW k.1⟩
    have hinj : Set.InjOn splitMap (badT s(i, j)) := by
      intro τ₁ _ τ₂ _ h
      funext k
      by_cases hki : k = i
      · subst hki; exact congrArg (fun p ↦ p.1.1) h
      · by_cases hkj : k = j
        · subst hkj; exact congrArg (fun p ↦ p.1.2) h
        · have hk : k ∈ rest :=
            Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩⟩
          exact congrFun (congrArg Prod.snd h) ⟨k, hk⟩
    have hcard_bad : (badT s(i, j)).card ≤ (redPairs i j).card * Trest.card := by
      simpa [Finset.card_product] using Finset.card_le_card_of_injOn splitMap hmaps hinj
    have hT_split : T.card = (W i).card * (W j).card * Trest.card := by
      have hi : i ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ i
      have hj : j ∈ (Finset.univ : Finset (Fin t)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hTrest_card : Trest.card = ∏ k ∈ rest, (W k).card := by
        rw [Fintype.card_piFinset, Finset.prod_coe_sort rest fun k ↦ (W k).card]
      rw [hT_card, hTrest_card, ← Finset.mul_prod_erase Finset.univ (fun k ↦ (W k).card) hi,
        ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin t)).erase i)
          (fun k ↦ (W k).card) hj]
      ring
    have hbad_r : ((badT s(i, j)).card : ℝ) ≤
        (edgeRedCount s(i, j) : ℝ) * (Trest.card : ℝ) := by
      change ((badT s(i, j)).card : ℝ) ≤ ((redPairs i j).card : ℝ) * (Trest.card : ℝ)
      exact_mod_cast hcard_bad
    have hT_split_r : (T.card : ℝ) = ((W i).card : ℝ) * ((W j).card : ℝ) * (Trest.card : ℝ) := by
      exact_mod_cast hT_split
    have hWij_pos : (0 : ℝ) < ((W i).card : ℝ) * ((W j).card : ℝ) :=
      mul_pos (by exact_mod_cast hW_pos i) (by exact_mod_cast hW_pos j)
    have hTrest_pos : (0 : ℝ) < (Trest.card : ℝ) := by nlinarith
    have hdiv_step : ((badT s(i, j)).card : ℝ) / (T.card : ℝ) ≤
        (edgeRedCount s(i, j) : ℝ) / (((W i).card : ℝ) * ((W j).card : ℝ)) := by
      rw [hT_split_r, div_le_div_iff₀ (mul_pos hWij_pos hTrest_pos) hWij_pos]
      calc
        ((badT s(i, j)).card : ℝ) * (((W i).card : ℝ) * ((W j).card : ℝ))
          ≤ ((edgeRedCount s(i, j) : ℝ) * (Trest.card : ℝ)) *
              (((W i).card : ℝ) * ((W j).card : ℝ)) :=
            mul_le_mul_of_nonneg_right hbad_r (by positivity)
        _ = (edgeRedCount s(i, j) : ℝ) *
              (((W i).card : ℝ) * ((W j).card : ℝ) * (Trest.card : ℝ)) := by ring
    have hq_sq : q ^ 2 ≤ ((W i).card : ℝ) * ((W j).card : ℝ) := by
      have hi := hW_ge i
      have hj := hW_ge j
      nlinarith
    exact hdiv_step.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hq_sq)
  let edgeClass (f : Sym2 P) : Sym2 (Fin t) :=
    f.map fun x ↦ if hx : x ∈ l then ω ⟨(x, l), hx⟩ else ⟨0, ht⟩
  let E_line : Finset (Sym2 P) :=
    (R.induce (U ∩ linePoints l)).edgeFinset.image (Sym2.map Subtype.val)
  have hinj_sub : Function.Injective (Sym2.map (Subtype.val : ↥(U ∩ linePoints l) → P)) := by
    intro e₁ e₂ h
    induction e₁ using Sym2.inductionOn with | hf x₁ y₁ =>
    induction e₂ using Sym2.inductionOn with | hf x₂ y₂ =>
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext h1) (Subtype.ext h2)
    · rw [Sym2.eq_swap]
      exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext h2) (Subtype.ext h1)
  have hEl_card : E_line.card = inducedEdgeCount R (U ∩ linePoints l) := by
    rw [Finset.card_image_of_injective _ hinj_sub,
      inducedEdgeCount_def, SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have hcount_le : ∀ e ∈ H.edgeFinset,
      edgeRedCount e ≤ (E_line.filter fun f ↦ edgeClass f = e).card := fun e he ↦ by
    induction e using Sym2.inductionOn with | hf i j =>
    have hij : i ≠ j := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    change (redPairs i j).card ≤ (E_line.filter fun f ↦ edgeClass f = s(i, j)).card
    refine Finset.card_le_card_of_injOn (fun (p : P × P) ↦ s(p.1, p.2)) ?_ ?_
    · intro p hp
      obtain ⟨hpW, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpW
      obtain ⟨hxU, hxl, hxi⟩ := Set.mem_toFinset.mp hp1
      obtain ⟨hyU, hyl, hyj⟩ := Set.mem_toFinset.mp hp2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨s(⟨p.1, hxU, hxl⟩, ⟨p.2, hyU, hyl⟩), by simpa using hadj, rfl⟩, ?_⟩
      simp [edgeClass, hxl, hyl, hxi, hyj]
    · intro p₁ hp₁ p₂ hp₂ hseq
      obtain ⟨hp1W, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨hp2W, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
      obtain ⟨hx1, hy1⟩ := Finset.mem_product.mp hp1W
      obtain ⟨hx2, hy2⟩ := Finset.mem_product.mp hp2W
      rcases Sym2.eq_iff.mp hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hdisj := disjoint_lineClass ω l hij
        exact Set.disjoint_left.mp hdisj
          (Set.mem_toFinset.mp hx1).2 (h1 ▸ (Set.mem_toFinset.mp hy2).2)
  have hsum_red : ∑ e ∈ H.edgeFinset, edgeRedCount e ≤ inducedEdgeCount R (U ∩ linePoints l) := by
    rw [← hEl_card]
    calc
      ∑ e ∈ H.edgeFinset, edgeRedCount e
        ≤ ∑ e ∈ H.edgeFinset, (E_line.filter fun f ↦ edgeClass f = e).card :=
          Finset.sum_le_sum hcount_le
      _ = (H.edgeFinset.biUnion fun e ↦ E_line.filter fun f ↦ edgeClass f = e).card := by
          refine (Finset.card_biUnion ?_).symm
          intro e₁ _ e₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro f hf₁ hf₂
          exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
      _ ≤ E_line.card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have h1_le : (1 : ℝ) ≤ (∑ e ∈ H.edgeFinset, ((badT e).card : ℝ)) / (T.card : ℝ) := by
    rw [le_div_iff₀ hT_pos, one_mul]
    have hcard_sum : T.card ≤ ∑ e ∈ H.edgeFinset, (badT e).card :=
      (Finset.card_le_card hT_cover).trans Finset.card_biUnion_le
    exact_mod_cast hcard_sum
  calc
    q ^ 2 = 1 * q ^ 2 := (one_mul _).symm
    _ ≤ ((∑ e ∈ H.edgeFinset, ((badT e).card : ℝ)) / (T.card : ℝ)) * q ^ 2 :=
        mul_le_mul_of_nonneg_right h1_le (sq_nonneg q)
    _ = (∑ e ∈ H.edgeFinset, ((badT e).card : ℝ) / (T.card : ℝ)) * q ^ 2 := by
        rw [Finset.sum_div]
    _ ≤ (∑ e ∈ H.edgeFinset, (edgeRedCount e : ℝ) / q ^ 2) * q ^ 2 :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum hbad_le) (sq_nonneg q)
    _ = ∑ e ∈ H.edgeFinset, (edgeRedCount e : ℝ) := by
        rw [← Finset.sum_div, div_mul_cancel₀ _ (pow_ne_zero 2 hq_pos.ne')]
    _ ≤ (inducedEdgeCount R (U ∩ linePoints l) : ℝ) := by exact_mod_cast hsum_red

/-- If an incidence labeling `ω` is label-balanced at exponent `b` and a two-coloring `C` of
`hostGraph H ω` avoids color-`1` (blue) induced copies of `H`, then every vertex set `U ⊆ P` with
`|P| / t ^ b ≤ |U|` spans at least `|U| ^ 2 / (128 * t ^ 2)` color-`0` (red) edges in
`C.labelGraph 0`. -/
theorem inducedEdgeCount_ge_of_isLabelBalanced {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Finite L] {t b : ℕ}
    {ω : IncidenceLabeling P L t} (hbal : IsLabelBalanced (P := P) (L := L) b ω)
    (H : SimpleGraph (Fin t)) (C : (hostGraph H ω).EdgeLabeling (Fin 2))
    (hno_blue : ¬ HasMonoInducedCopy (hostGraph H ω) C 1 H) {U : Set P}
    (hU : (Fintype.card P : ℝ) / (t : ℝ) ^ b ≤ (U.ncard : ℝ)) :
    ((U.ncard : ℝ) ^ 2) / (128 * (t : ℝ) ^ 2) ≤ (inducedEdgeCount (C.labelGraph 0) U : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exfalso
    refine hno_blue (hasMonoInducedCopy_iff_embedding.mpr
      ⟨⟨⟨isEmptyElim, fun {u} ↦ isEmptyElim u⟩, fun {u} ↦ isEmptyElim u⟩,
        fun u ↦ isEmptyElim u⟩)
  let _ : Fintype L := Fintype.ofFinite L
  set p : ℕ := Configuration.ProjectivePlane.order P L
  set N : ℕ := Fintype.card P
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have := Configuration.ProjectivePlane.one_lt_order P L
    exact_mod_cast (by omega : 0 < p)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hcardP : N = p ^ 2 + p + 1 := Configuration.ProjectivePlane.card_points P L
  have hN_ge : (p : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast (by omega : p ^ 2 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := (pow_pos hp_pos 2).trans_le hN_ge
  have hU_pos : (0 : ℝ) < (U.ncard : ℝ) := (div_pos hN_pos (pow_pos ht_pos b)).trans_le hU
  let goodLines : Finset L := Finset.univ.filter fun l ↦ IsLineBalanced (P := P) ω U l
  have hgood_card : (N : ℝ) / 2 ≤ (goodLines.card : ℝ) := by
    have hcard_eq : (goodLines.card : ℝ) =
        (({l : L | IsLineBalanced (P := P) ω U l}).ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1; congr 1; ext l; simp [goodLines]
    rw [hcard_eq]
    exact hbal U hU
  set q : ℝ := (U.ncard : ℝ) / (8 * (t : ℝ) * (p : ℝ))
  have hline : ∀ l ∈ goodLines,
      q ^ 2 ≤ (inducedEdgeCount (C.labelGraph 0) (U ∩ linePoints l) : ℝ) := fun l hl ↦
    red_edgeCount_line_ge ht H C hno_blue (Finset.mem_filter.mp hl).2 hU_pos
  have hsum_le :
      ∑ l ∈ goodLines, (inducedEdgeCount (C.labelGraph 0) (U ∩ linePoints l) : ℝ) ≤
        (inducedEdgeCount (C.labelGraph 0) U : ℝ) := by
    exact_mod_cast sum_inducedEdgeCount_inter_linePoints_le (C.labelGraph 0) U goodLines
  have halg : ((U.ncard : ℝ) ^ 2) / (128 * (t : ℝ) ^ 2) = ((p : ℝ) ^ 2 / 2) * q ^ 2 := by
    dsimp [q]
    field_simp [hp_pos.ne', ht_pos.ne']
    ring
  calc
    ((U.ncard : ℝ) ^ 2) / (128 * (t : ℝ) ^ 2)
      = ((p : ℝ) ^ 2 / 2) * q ^ 2 := halg
    _ ≤ ((N : ℝ) / 2) * q ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
    _ ≤ (goodLines.card : ℝ) * q ^ 2 := mul_le_mul_of_nonneg_right hgood_card (sq_nonneg q)
    _ = ∑ _l ∈ goodLines, q ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ goodLines, (inducedEdgeCount (C.labelGraph 0) (U ∩ linePoints l) : ℝ) :=
        Finset.sum_le_sum hline
    _ ≤ (inducedEdgeCount (C.labelGraph 0) U : ℝ) := hsum_le

end RedDensity

end Papers.arxiv_2610_27478
