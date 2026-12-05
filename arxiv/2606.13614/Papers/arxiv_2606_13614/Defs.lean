module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divit Rawal, Nikita Zhivotovskiy,
   "Majority-of-Three is Optimal", arXiv:2606.13614 (v1), https://arxiv.org/abs/2606.13614v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.DisjointVCTail

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Majority-of-Three Realizable PAC Learning

This module defines the fundamental quantities for the majority-of-three realizable PAC
analysis of Divit Rawal and Nikita Zhivotovskiy (*Majority-of-Three is Optimal*,
`arXiv:2606.13614v1`):

## Main declarations

- `Papers.arxiv_2606_13614.errProb`: population misclassification probability
  $\mathrm{err}_P(f) = \mathbb{P}_{X \sim P}[f(X) \ne f^\star(X)]$.
- `Papers.arxiv_2606_13614.majThree`: pointwise majority vote
  $\mathrm{Maj}(f_1, f_2, f_3)(x) = \mathbf{1}\{f_1(x) + f_2(x) + f_3(x) > 3/2\}$ of three binary
  classifiers, with its two-out-of-three disagreement characterization and union bound.
- `Papers.arxiv_2606_13614.errorSetSelector`: disagreement set
  $\{x \mid \widehat f_S(x) \ne f^\star(x)\}$ associated with a deterministic sample selector.
- `Papers.arxiv_2606_13614.condEvent`, `Papers.arxiv_2606_13614.jointInclusionProb`,
  `Papers.arxiv_2606_13614.condInclusionProb`: prefix inclusion events
  $\mathcal{E}_z = \{z_1, \dots, z_r \in A(S)\}$, joint inclusion probabilities
  $p_k(x_{1:k})$, and conditional inclusion probabilities
  $\alpha_z(x) = \mathbb{P}_S(x \in A(S) \mid \mathcal{E}_z)$.
- `Papers.arxiv_2606_13614.momentIntegrand`, `Papers.arxiv_2606_13614.weightedOverlapMoment`:
  weighted overlap moment functional $M_k$ and its exact boundary evaluations at $k = 0$ and
  $k = q$.

## Source correspondence

- `main.tex` (`arXiv:2606.13614v1`): Section 2 (majority vote,
  error sets, and two-of-three error union bound) and Section 3 (joint and conditional inclusion
  probabilities and weighted overlap moments $M_k$).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_13614

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Misclassification Probability, Majority Vote, and Selector Error Sets -/

section Classifiers

/-- Population misclassification probability $\mathrm{err}_P(f) = \mathbb{P}_{X \sim P}[f(X) \ne
f^\star(X)]$ of a binary classifier $f : \alpha \to \mathrm{Fin}\,2$ relative to $f^\star$. -/
def errProb {α : Type*} [MeasurableSpace α] (P : Measure α) (f fStar : α → Fin 2) : ℝ :=
  P.real {x | f x ≠ fStar x}

/-- Definitional expansion of `errProb`. -/
theorem errProb_def {α : Type*} [MeasurableSpace α] (P : Measure α) (f fStar : α → Fin 2) :
    errProb P f fStar = P.real {x | f x ≠ fStar x} := by
  rw [errProb]

/-- Zero error of a classifier against itself. -/
@[simp] theorem errProb_self {α : Type*} [MeasurableSpace α] (P : Measure α)
    (f : α → Fin 2) : errProb P f f = 0 := by
  simp [errProb]

/-- Nonnegativity of `errProb`. -/
theorem errProb_nonneg {α : Type*} [MeasurableSpace α] (P : Measure α)
    (f fStar : α → Fin 2) : 0 ≤ errProb P f fStar :=
  measureReal_nonneg

/-- Upper bound `errProb ≤ 1` for probability measures. -/
theorem errProb_le_one {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (f fStar : α → Fin 2) : errProb P f fStar ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Pointwise majority vote $\mathrm{Maj}(f_1, f_2, f_3)(x) = \mathbf{1}\{f_1(x) + f_2(x) +
f_3(x) > 3/2\}$ of three binary classifiers valued in `Fin 2`. -/
def majThree {α : Type*} (f₁ f₂ f₃ : α → Fin 2) (x : α) : Fin 2 :=
  if 2 ≤ (f₁ x : ℕ) + (f₂ x : ℕ) + (f₃ x : ℕ) then 1 else 0

/-- Definitional expansion of `majThree`. -/
theorem majThree_def {α : Type*} (f₁ f₂ f₃ : α → Fin 2) (x : α) :
    majThree f₁ f₂ f₃ x = if 2 ≤ (f₁ x : ℕ) + (f₂ x : ℕ) + (f₃ x : ℕ) then 1 else 0 := by
  rw [majThree]

/-- Pointwise evaluation of `majThree`. -/
@[simp, grind =] theorem majThree_apply {α : Type*} (f₁ f₂ f₃ : α → Fin 2) (x : α) :
    majThree f₁ f₂ f₃ x = if 2 ≤ (f₁ x : ℕ) + (f₂ x : ℕ) + (f₃ x : ℕ) then 1 else 0 := by
  rw [majThree_def]

/-- The majority vote of three binary classifiers disagrees with $f^\star(x)$ if and only if at
least two of the three classifiers disagree with $f^\star(x)$. -/
theorem majThree_ne_iff {α : Type*} (f₁ f₂ f₃ fStar : α → Fin 2) (x : α) :
    majThree f₁ f₂ f₃ x ≠ fStar x ↔
      (f₁ x ≠ fStar x ∧ f₂ x ≠ fStar x) ∨
      (f₂ x ≠ fStar x ∧ f₃ x ≠ fStar x) ∨
      (f₁ x ≠ fStar x ∧ f₃ x ≠ fStar x) := by
  rcases (by omega : f₁ x = 0 ∨ f₁ x = 1) with h1 | h1 <;>
    rcases (by omega : f₂ x = 0 ∨ f₂ x = 1) with h2 | h2 <;>
    rcases (by omega : f₃ x = 0 ∨ f₃ x = 1) with h3 | h3 <;>
    rcases (by omega : fStar x = 0 ∨ fStar x = 1) with hs | hs <;>
    simp [majThree, h1, h2, h3, hs]

/-- Union bound on the misclassification error of the majority-of-three classifier in terms of
pairwise error-set overlaps:
\[
  \mathrm{err}_P(\mathrm{Maj}(f_1, f_2, f_3))
  \le P(E_1 \cap E_2) + P(E_2 \cap E_3) + P(E_1 \cap E_3).
\] -/
theorem errProb_majThree_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (f₁ f₂ f₃ fStar : α → Fin 2) :
    errProb P (majThree f₁ f₂ f₃) fStar ≤
      P.real ({x | f₁ x ≠ fStar x} ∩ {x | f₂ x ≠ fStar x}) +
      P.real ({x | f₂ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x}) +
      P.real ({x | f₁ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x}) := by
  have hsub : {x | majThree f₁ f₂ f₃ x ≠ fStar x} ⊆
      ({x | f₁ x ≠ fStar x} ∩ {x | f₂ x ≠ fStar x}) ∪
      (({x | f₂ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x}) ∪
        ({x | f₁ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x})) := fun x hx ↦ by
    rw [mem_ofPred_eq, majThree_ne_iff] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h1, h3⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h3⟩)
  have h1 : P.real {x | majThree f₁ f₂ f₃ x ≠ fStar x} ≤
      P.real (({x | f₁ x ≠ fStar x} ∩ {x | f₂ x ≠ fStar x}) ∪
        (({x | f₂ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x}) ∪
          ({x | f₁ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x}))) :=
    measureReal_mono hsub (measure_ne_top P _)
  have h2 := measureReal_union_le (μ := P)
    ({x | f₁ x ≠ fStar x} ∩ {x | f₂ x ≠ fStar x})
    (({x | f₂ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x}) ∪
      ({x | f₁ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x}))
  have h3 := measureReal_union_le (μ := P)
    ({x | f₂ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x})
    ({x | f₁ x ≠ fStar x} ∩ {x | f₃ x ≠ fStar x})
  rw [errProb_def]
  linarith

/-- Disagreement (error) set $\{x \in \alpha \mid \widehat f_S(x) \ne f^\star(x)\}$ associated
with a deterministic sample-to-classifier selector `sel` and target $f^\star$. -/
def errorSetSelector {α : Type*} {m : ℕ}
    (sel : (Fin m → α) → (α → Fin 2)) (fStar : α → Fin 2)
    (S : Fin m → α) : Set α :=
  {x | sel S x ≠ fStar x}

/-- Definitional expansion of `errorSetSelector`. -/
theorem errorSetSelector_def {α : Type*} {m : ℕ}
    (sel : (Fin m → α) → (α → Fin 2)) (fStar : α → Fin 2)
    (S : Fin m → α) :
    errorSetSelector sel fStar S = {x | sel S x ≠ fStar x} := by
  rw [errorSetSelector]

/-- Membership characterization for `errorSetSelector`. -/
@[simp, grind =] theorem mem_errorSetSelector_iff {α : Type*} {m : ℕ}
    (sel : (Fin m → α) → (α → Fin 2)) (fStar : α → Fin 2)
    (S : Fin m → α) (x : α) :
    x ∈ errorSetSelector sel fStar S ↔ sel S x ≠ fStar x := by
  rw [errorSetSelector_def]; rfl

/-- If `sel S ∈ ℱ`, then `errorSetSelector sel fStar S ∈ errorSetFamily ℱ fStar`. -/
theorem errorSetSelector_mem_errorSetFamily {α : Type*} {m : ℕ} {ℱ : Set (α → Fin 2)}
    {sel : (Fin m → α) → (α → Fin 2)} (hsel : ∀ S, sel S ∈ ℱ) (fStar : α → Fin 2)
    (S : Fin m → α) :
    errorSetSelector sel fStar S ∈ ProbabilityTheory.errorSetFamily ℱ fStar :=
  ProbabilityTheory.mem_errorSetFamily_iff.mpr ⟨sel S, hsel S, by rw [errorSetSelector_def]⟩

/-- If `sel S` is consistent with $f^\star$ on $S$, then `errorSetSelector sel fStar S` avoids
every point of $S$. -/
theorem notMem_errorSetSelector {α : Type*} {m : ℕ}
    {sel : (Fin m → α) → (α → Fin 2)} {fStar : α → Fin 2}
    (hcons : ∀ S (i : Fin m), sel S (S i) = fStar (S i))
    (S : Fin m → α) (i : Fin m) :
    S i ∉ errorSetSelector sel fStar S := by
  simp [hcons S i]

/-- Joint measurability of `errorSetSelector sel fStar` from joint measurability of `sel` and
measurability of `fStar`. -/
theorem measurableSet_errorSetSelector {α : Type*} [MeasurableSpace α] {m : ℕ}
    {sel : (Fin m → α) → (α → Fin 2)}
    (hsel_meas : Measurable (fun p : (Fin m → α) × α ↦ sel p.1 p.2))
    {fStar : α → Fin 2} (hfStar_meas : Measurable fStar) :
    MeasurableSet {p : (Fin m → α) × α | p.2 ∈ errorSetSelector sel fStar p.1} := by
  have heq : {p : (Fin m → α) × α | p.2 ∈ errorSetSelector sel fStar p.1} =
      ((fun p : (Fin m → α) × α ↦ sel p.1 p.2) ⁻¹' {0} ∩
        (fStar ∘ Prod.snd) ⁻¹' {1}) ∪
      ((fun p : (Fin m → α) × α ↦ sel p.1 p.2) ⁻¹' {1} ∩
        (fStar ∘ Prod.snd) ⁻¹' {0}) := by
    ext p
    simp only [mem_ofPred_eq, mem_errorSetSelector_iff, mem_union, mem_inter_iff, mem_preimage,
      Function.comp_apply, mem_singleton_iff]
    omega
  rw [heq]
  exact ((hsel_meas (measurableSet_singleton 0)).inter
      ((hfStar_meas.comp measurable_snd) (measurableSet_singleton 1))).union
    ((hsel_meas (measurableSet_singleton 1)).inter
      ((hfStar_meas.comp measurable_snd) (measurableSet_singleton 0)))

end Classifiers

/-! ### 2. Prefix Inclusion Probabilities and Weighted Overlap Moments -/

section InclusionAndMoments

/-- Prefix inclusion event $\mathcal{E}_z = \{S \in \alpha^m \mid \forall j,\ z_j \in A(S)\}$ for
a prefix tuple $z : \mathrm{Fin}\,r \to \alpha$. -/
def condEvent {α : Type*} {m r : ℕ} (A : (Fin m → α) → Set α) (z : Fin r → α) :
    Set (Fin m → α) :=
  {S | ∀ j : Fin r, z j ∈ A S}

/-- Definitional expansion of `condEvent`. -/
theorem condEvent_def {α : Type*} {m r : ℕ} (A : (Fin m → α) → Set α) (z : Fin r → α) :
    condEvent A z = {S | ∀ j : Fin r, z j ∈ A S} := by
  rw [condEvent]

/-- Membership characterization for `condEvent`. -/
@[simp, grind =] theorem mem_condEvent_iff {α : Type*} {m r : ℕ}
    (A : (Fin m → α) → Set α) (z : Fin r → α) (S : Fin m → α) :
    S ∈ condEvent A z ↔ ∀ j : Fin r, z j ∈ A S := by
  rw [condEvent_def]; rfl

/-- For the empty prefix $r = 0$, `condEvent A z` is all of $\alpha^m$. -/
@[simp] theorem condEvent_zero {α : Type*} {m : ℕ}
    (A : (Fin m → α) → Set α) (z : Fin 0 → α) :
    condEvent A z = Set.univ := by
  ext S; simp

/-- Decomposition of `condEvent A x` on a $(k + 1)$-tuple into its length-$k$ prefix `Fin.init x`
and its last coordinate `x (Fin.last k)`. -/
theorem condEvent_succ {α : Type*} {m k : ℕ}
    (A : (Fin m → α) → Set α) (x : Fin (k + 1) → α) :
    condEvent A x = condEvent A (Fin.init x) ∩ {S | x (Fin.last k) ∈ A S} := by
  ext S
  simp only [mem_condEvent_iff, mem_inter_iff, mem_ofPred_eq, Fin.forall_fin_succ']
  rfl

/-- Measurability of the fiber $\{S \mid x \in A(S)\}$ for any $x \in \alpha$ when $A$ is jointly
measurable. -/
theorem measurableSet_mem_selector {α : Type*} [MeasurableSpace α] {m : ℕ}
    {A : (Fin m → α) → Set α}
    (hA : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1}) (x : α) :
    MeasurableSet {S : Fin m → α | x ∈ A S} :=
  hA.preimage (measurable_id.prodMk measurable_const)

/-- Measurability of `condEvent A z` when $A$ is jointly measurable. -/
theorem measurableSet_condEvent {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A : (Fin m → α) → Set α}
    (hA : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1}) (z : Fin r → α) :
    MeasurableSet (condEvent A z) := by
  have heq : condEvent A z = ⋂ j : Fin r, {S : Fin m → α | z j ∈ A S} := by
    ext S; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ measurableSet_mem_selector hA (z j)

/-- Joint inclusion probability $p_r(z) = \mathbb{P}_{S \sim P^{\otimes m}}(z_1, \dots, z_r \in
A(S))$. -/
def jointInclusionProb {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) (A : (Fin m → α) → Set α) (z : Fin r → α) : ℝ :=
  (Measure.pi fun _ : Fin m ↦ P).real (condEvent A z)

/-- Definitional expansion of `jointInclusionProb`. -/
theorem jointInclusionProb_def {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) (A : (Fin m → α) → Set α) (z : Fin r → α) :
    jointInclusionProb P A z = (Measure.pi fun _ : Fin m ↦ P).real (condEvent A z) := by
  rw [jointInclusionProb]

/-- Nonnegativity of `jointInclusionProb`. -/
theorem jointInclusionProb_nonneg {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) (A : (Fin m → α) → Set α) (z : Fin r → α) :
    0 ≤ jointInclusionProb P A z :=
  measureReal_nonneg

/-- Upper bound `jointInclusionProb ≤ 1` for probability measures. -/
theorem jointInclusionProb_le_one {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) [IsProbabilityMeasure P] (A : (Fin m → α) → Set α) (z : Fin r → α) :
    jointInclusionProb P A z ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- For the empty prefix $r = 0$, $p_0(z) = 1$. -/
@[simp] theorem jointInclusionProb_zero {α : Type*} [MeasurableSpace α] {m : ℕ}
    (P : Measure α) [IsProbabilityMeasure P] (A : (Fin m → α) → Set α) (z : Fin 0 → α) :
    jointInclusionProb P A z = 1 := by
  simp [jointInclusionProb]

/-- Measurability of $z \mapsto p_r(z)$ on $\alpha^r$ when $A$ is jointly measurable. -/
theorem measurable_jointInclusionProb {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) [IsProbabilityMeasure P] {A : (Fin m → α) → Set α}
    (hA : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1}) :
    Measurable (jointInclusionProb P A : (Fin r → α) → ℝ) := by
  let μm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
  let E : Set ((Fin m → α) × (Fin r → α)) :=
    {p | ∀ j : Fin r, p.2 j ∈ A p.1}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ j : Fin r,
        (fun p : (Fin m → α) × (Fin r → α) ↦ (p.1, p.2 j)) ⁻¹'
          {q : (Fin m → α) × α | q.2 ∈ A q.1} := by
      ext p; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      hA.preimage (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have heq : (jointInclusionProb P A : (Fin r → α) → ℝ) = fun z ↦
      (∫⁻ S : Fin m → α, E.indicator (1 : (Fin m → α) × (Fin r → α) → ℝ≥0∞) (S, z) ∂μm).toReal := by
    ext z
    have hlint : ∫⁻ S : Fin m → α,
        E.indicator (1 : (Fin m → α) × (Fin r → α) → ℝ≥0∞) (S, z) ∂μm =
        μm (condEvent A z) := by
      rw [← lintegral_indicator_one (measurableSet_condEvent hA z)]
      refine lintegral_congr_ae (ae_of_all μm fun S ↦ ?_)
      by_cases hS : S ∈ condEvent A z
      · have hE : (S, z) ∈ E := (mem_condEvent_iff A z S).mp hS
        simp [hS, hE]
      · have hE : (S, z) ∉ E := fun h ↦ hS ((mem_condEvent_iff A z S).mpr h)
        simp [hS, hE]
    rw [jointInclusionProb_def, hlint, measureReal_def]
  rw [heq]
  exact (Measurable.lintegral_prod_left' (measurable_const.indicator hE_meas)).ennreal_toReal

/-- Conditional inclusion probability $\alpha_z(x) = \mathbb{P}_S(x \in A(S) \mid \mathcal{E}_z)$
for a prefix $z : \mathrm{Fin}\,r \to \alpha$ and point $x \in \alpha$. -/
def condInclusionProb {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) (A : (Fin m → α) → Set α) (z : Fin r → α) (x : α) : ℝ :=
  (Measure.pi fun _ : Fin m ↦ P).real (condEvent A z ∩ {S | x ∈ A S}) /
    jointInclusionProb P A z

/-- Definitional expansion of `condInclusionProb`. -/
theorem condInclusionProb_def {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) (A : (Fin m → α) → Set α) (z : Fin r → α) (x : α) :
    condInclusionProb P A z x =
      (Measure.pi fun _ : Fin m ↦ P).real (condEvent A z ∩ {S | x ∈ A S}) /
        jointInclusionProb P A z := by
  rw [condInclusionProb]

/-- Nonnegativity of `condInclusionProb`. -/
theorem condInclusionProb_nonneg {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) (A : (Fin m → α) → Set α) (z : Fin r → α) (x : α) :
    0 ≤ condInclusionProb P A z x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- Upper bound `condInclusionProb ≤ 1` for probability measures. -/
theorem condInclusionProb_le_one {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) [IsProbabilityMeasure P] (A : (Fin m → α) → Set α) (z : Fin r → α)
    (x : α) :
    condInclusionProb P A z x ≤ 1 := by
  rw [condInclusionProb_def]
  by_cases hp : jointInclusionProb P A z = 0
  · simp [hp]
  · have hp_pos : 0 < jointInclusionProb P A z :=
      lt_of_le_of_ne (jointInclusionProb_nonneg P A z) (Ne.symm hp)
    rw [div_le_one hp_pos, jointInclusionProb_def]
    exact measureReal_mono inter_subset_left

/-- Chain-rule factorization $p_{k+1}(x) = \alpha_{x_{\le k}}(x_{k+1}) \, p_k(x_{\le k})$ for
all $x : \mathrm{Fin}\,(k + 1) \to \alpha$. -/
theorem jointInclusionProb_succ {α : Type*} [MeasurableSpace α] {m k : ℕ}
    (P : Measure α) [IsProbabilityMeasure P] (A : (Fin m → α) → Set α)
    (x : Fin (k + 1) → α) :
    jointInclusionProb P A x =
      condInclusionProb P A (Fin.init x) (x (Fin.last k)) *
        jointInclusionProb P A (Fin.init x) := by
  by_cases hp : jointInclusionProb P A (Fin.init x) = 0
  · have hle : jointInclusionProb P A x ≤ 0 := by
      rw [← hp, jointInclusionProb_def, jointInclusionProb_def, condEvent_succ]
      exact measureReal_mono inter_subset_left
    have heq0 : jointInclusionProb P A x = 0 :=
      le_antisymm hle (jointInclusionProb_nonneg P A x)
    simp [heq0, hp]
  · rw [condInclusionProb_def, div_mul_cancel₀ _ hp, jointInclusionProb_def, condEvent_succ]

/-- Measurability of $x \mapsto \alpha_z(x)$ when $A$ is jointly measurable. -/
theorem measurable_condInclusionProb {α : Type*} [MeasurableSpace α] {m r : ℕ}
    (P : Measure α) [IsProbabilityMeasure P] {A : (Fin m → α) → Set α}
    (hA : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1}) (z : Fin r → α) :
    Measurable (condInclusionProb P A z) := by
  let μm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
  let F : Set ((Fin m → α) × α) :=
    (condEvent A z ×ˢ (Set.univ : Set α)) ∩ {p : (Fin m → α) × α | p.2 ∈ A p.1}
  have hF_meas : MeasurableSet F :=
    ((measurableSet_condEvent hA z).prod MeasurableSet.univ).inter hA
  have heq : (fun x : α ↦ μm.real (condEvent A z ∩ {S | x ∈ A S})) = fun x : α ↦
      (∫⁻ S : Fin m → α, F.indicator (1 : (Fin m → α) × α → ℝ≥0∞) (S, x) ∂μm).toReal := by
    ext x
    have hsec_meas : MeasurableSet (condEvent A z ∩ {S | x ∈ A S}) :=
      (measurableSet_condEvent hA z).inter (measurableSet_mem_selector hA x)
    have hlint : ∫⁻ S : Fin m → α, F.indicator (1 : (Fin m → α) × α → ℝ≥0∞) (S, x) ∂μm =
        μm (condEvent A z ∩ {S | x ∈ A S}) := by
      rw [← lintegral_indicator_one hsec_meas]
      refine lintegral_congr_ae (ae_of_all μm fun S ↦ ?_)
      by_cases hS : S ∈ condEvent A z ∩ {S | x ∈ A S}
      · have hF : (S, x) ∈ F := ⟨⟨hS.1, mem_univ x⟩, hS.2⟩
        dsimp only; rw [indicator_of_mem hS, indicator_of_mem hF]; rfl
      · have hF : (S, x) ∉ F := fun ⟨⟨h1, _⟩, h2⟩ ↦ hS ⟨h1, h2⟩
        dsimp only; rw [indicator_of_notMem hS, indicator_of_notMem hF]
    rw [hlint, measureReal_def]
  have heq2 : condInclusionProb P A z =
      fun x : α ↦ μm.real (condEvent A z ∩ {S | x ∈ A S}) / jointInclusionProb P A z := by
    ext x; rw [condInclusionProb_def]
  rw [heq2]
  refine Measurable.div_const ?_ _
  rw [heq]
  exact (Measurable.lintegral_prod_left'
    (measurable_const.indicator hF_meas)).ennreal_toReal

/-- Integrand of the weighted overlap moment $M_k$:
\[
  w_{d, q, k}(p) = \mathbf{1}_{\{p > 0\}} \, p^2
    \left(64(d + q) + \log\frac{e}{p}\right)^{q - k}.
\] -/
def momentIntegrand (d q k : ℕ) (p : ℝ) : ℝ :=
  if 0 < p then p ^ 2 * (64 * ((d : ℝ) + (q : ℝ)) + Real.log (Real.exp 1 / p)) ^ (q - k)
  else 0

/-- Definitional expansion of `momentIntegrand`. -/
theorem momentIntegrand_def (d q k : ℕ) (p : ℝ) :
    momentIntegrand d q k p =
      if 0 < p then p ^ 2 * (64 * ((d : ℝ) + (q : ℝ)) + Real.log (Real.exp 1 / p)) ^ (q - k)
      else 0 := by
  rw [momentIntegrand]

/-- Evaluation of `momentIntegrand` at $p = 0$. -/
@[simp] theorem momentIntegrand_zero (d q k : ℕ) :
    momentIntegrand d q k 0 = 0 := by
  simp [momentIntegrand]

/-- Evaluation of `momentIntegrand` for positive $p > 0$. -/
theorem momentIntegrand_of_pos (d q k : ℕ) {p : ℝ} (hp : 0 < p) :
    momentIntegrand d q k p =
      p ^ 2 * (64 * ((d : ℝ) + (q : ℝ)) + Real.log (Real.exp 1 / p)) ^ (q - k) := by
  simp [momentIntegrand, hp]

/-- Evaluation of `momentIntegrand` for nonpositive $p \le 0$. -/
theorem momentIntegrand_of_nonpos (d q k : ℕ) {p : ℝ} (hp : p ≤ 0) :
    momentIntegrand d q k p = 0 := by
  simp [momentIntegrand, not_lt.mpr hp]

/-- Nonnegativity of `momentIntegrand` for any $p \le 1$. -/
theorem momentIntegrand_nonneg (d q k : ℕ) {p : ℝ} (hp : p ≤ 1) :
    0 ≤ momentIntegrand d q k p := by
  by_cases hp0 : 0 < p
  · rw [momentIntegrand_of_pos d q k hp0]
    have hlog : 0 ≤ Real.log (Real.exp 1 / p) := by
      apply Real.log_nonneg
      rw [one_le_div hp0]
      exact hp.trans (Real.one_le_exp zero_le_one)
    positivity
  · simp [momentIntegrand, hp0]

/-- At level $k = q$, `momentIntegrand d q q p = p ^ 2` for all $p \ge 0$. -/
theorem momentIntegrand_eq_sq (d q : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    momentIntegrand d q q p = p ^ 2 := by
  rcases eq_or_lt_of_le hp with rfl | hp0
  · simp [momentIntegrand]
  · simp [momentIntegrand, hp0]

/-- Measurability of `momentIntegrand d q k`. -/
theorem measurable_momentIntegrand (d q k : ℕ) :
    Measurable (momentIntegrand d q k) := by
  have heq : momentIntegrand d q k = fun p : ℝ ↦
      if 0 < p then p ^ 2 * (64 * ((d : ℝ) + (q : ℝ)) + Real.log (Real.exp 1 / p)) ^ (q - k)
      else 0 := by
    ext p; rw [momentIntegrand_def]
  rw [heq]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_id.pow_const 2).mul
    ((measurable_const.add
      (Real.measurable_log.comp (measurable_const.div measurable_id))).pow_const (q - k))

/-- Weighted overlap moment $M_k$ at level $k$:
\[
  M_k = \mathbb{E}_{X \sim P^{\otimes k}}\bigl[w_{d, q, k}(p_k(X))\bigr].
\] -/
def weightedOverlapMoment {α : Type*} [MeasurableSpace α] {m : ℕ}
    (P : Measure α) (A : (Fin m → α) → Set α) (d q k : ℕ) : ℝ :=
  ∫ x : Fin k → α, momentIntegrand d q k (jointInclusionProb P A x)
    ∂(Measure.pi fun _ : Fin k ↦ P)

/-- Definitional expansion of `weightedOverlapMoment`. -/
theorem weightedOverlapMoment_def {α : Type*} [MeasurableSpace α] {m : ℕ}
    (P : Measure α) (A : (Fin m → α) → Set α) (d q k : ℕ) :
    weightedOverlapMoment P A d q k =
      ∫ x : Fin k → α, momentIntegrand d q k (jointInclusionProb P A x)
        ∂(Measure.pi fun _ : Fin k ↦ P) := by
  rw [weightedOverlapMoment]

/-- Exact evaluation $M_0 = (64(d + q) + 1)^q$ at level $k = 0$. -/
theorem weightedOverlapMoment_zero {α : Type*} [MeasurableSpace α] {m : ℕ}
    (P : Measure α) [IsProbabilityMeasure P] (A : (Fin m → α) → Set α) (d q : ℕ) :
    weightedOverlapMoment P A d q 0 = (64 * ((d : ℝ) + (q : ℝ)) + 1) ^ q := by
  rw [weightedOverlapMoment_def]
  have hconst : (fun x : Fin 0 → α ↦ momentIntegrand d q 0 (jointInclusionProb P A x)) =
      fun _ : Fin 0 → α ↦ (64 * ((d : ℝ) + (q : ℝ)) + 1) ^ q := by
    ext x
    rw [jointInclusionProb_zero, momentIntegrand_of_pos d q 0 zero_lt_one]
    simp
  rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]

end InclusionAndMoments

end Papers.arxiv_2606_13614
