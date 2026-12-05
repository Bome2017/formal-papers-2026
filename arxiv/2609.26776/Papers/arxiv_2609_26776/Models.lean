module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Enrique Lincovil Curivil, Alexandre
   Galvão Patriota, "Birnbaum's principles in Venn diagrams: Extended version with Lean
   verification", arXiv:2609.26776, https://arxiv.org/abs/2609.26776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Data.Finset.Max

/-!
# Finite Effective Statistical Models, Sufficiency, and Ancillarity

Formalizes finite statistical models with effective sample spaces and injective outcome codes,
inference bases `(E, x)`, induced models of statistics, ancillary statistics, sufficiency (both
conditional-distribution and Neyman–Fisher factorization characterizations), and minimal sufficiency
including the canonical likelihood-class minimal sufficient statistic (`arXiv:2609.26776`,
Section 2).

## Main declarations

- `Papers.arxiv_2609_26776.pmfOfReal`: builds a `PMF` on a finite type from nonnegative real
  weights summing to `1`.
- `Papers.arxiv_2609_26776.StatisticalModel`, `Papers.arxiv_2609_26776.StatisticalModel.mass`,
  `Papers.arxiv_2609_26776.StatisticalModel.eventProb`,
  `Papers.arxiv_2609_26776.InferenceBase`: finite statistical models with effective support and
  injective `ℕ`-valued outcome codes, and inference base pairs `(E, x)`.
- `Papers.arxiv_2609_26776.inducedMass`, `Papers.arxiv_2609_26776.inducedModel`,
  `Papers.arxiv_2609_26776.canonicalCode`, `Papers.arxiv_2609_26776.canonicalCode_mem`:
  induced PMFs, statistical models of statistics, and canonical fiber-minimum outcome codes.
- `Papers.arxiv_2609_26776.IsAncillary`, `Papers.arxiv_2609_26776.IsAncillarySet`: ancillary
  statistics and ancillary events.
- `Papers.arxiv_2609_26776.IsSufficient`, `Papers.arxiv_2609_26776.IsMinimalSufficient`,
  `Papers.arxiv_2609_26776.likPropRel`, `Papers.arxiv_2609_26776.likClassStat`,
  `Papers.arxiv_2609_26776.likClassFinset`: sufficient and minimal sufficient statistics and their
  likelihood-proportionality characterizations.

## Source correspondence

- Section 2 (`\label{Evans-construal}`): `StatisticalModel`, `InferenceBase`.
- Section 2.1 (`\label{statistical_relations}`): `inducedMass`, `inducedModel`, `IsAncillary`,
  `IsSufficient`, `IsMinimalSufficient`, `likPropRel`, `likClassStat`, `likClassFinset`,
  `isSufficient_iff_likProp`, `isSufficient_iff_neyman_fisher`,
  `isMinimalSufficient_iff_likProp`, `isMinimalSufficient_likClassStat`,
  `isMinimalSufficient_likClassFinset`, `isMinimalSufficient_iff_exists_equiv`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_26776

section PMFHelper

/-- Construct a `PMF` on a finite type `X` from nonnegative real weights summing to `1`. -/
noncomputable def pmfOfReal {X : Type*} [Fintype X] (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x : X, f x = 1) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (f x)) (by
    have hsum : ∑ x : X, ENNReal.ofReal (f x) = ENNReal.ofReal (∑ x : X, f x) :=
      (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hf0 x).symm
    rw [hsum, hf1, ENNReal.ofReal_one])

/-- Unfolding lemma for `pmfOfReal`. -/
lemma pmfOfReal_def {X : Type*} [Fintype X] (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x : X, f x = 1) (x : X) :
    pmfOfReal f hf0 hf1 x = ENNReal.ofReal (f x) := rfl

/-- Pointwise evaluation of `pmfOfReal` in `ℝ≥0∞`. -/
@[simp, grind =]
lemma pmfOfReal_apply {X : Type*} [Fintype X] (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x : X, f x = 1) (x : X) :
    pmfOfReal f hf0 hf1 x = ENNReal.ofReal (f x) := rfl

/-- Real mass of `pmfOfReal` equals the defining weight `f x`. -/
@[grind =]
lemma pmfOfReal_toReal {X : Type*} [Fintype X] (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x : X, f x = 1) (x : X) :
    (pmfOfReal f hf0 hf1 x).toReal = f x :=
  ENNReal.toReal_ofReal (hf0 x)

end PMFHelper

section ModelsAndInferenceBases

universe u w

/-- A finite statistical model indexed by a nonempty finite parameter space `Θ`, carrying a
nonempty finite effective sample space `X`, a `Θ`-indexed family of probability mass functions,
and an injective outcome code `code : X → ℕ`. -/
structure StatisticalModel (Θ : Type w) [Fintype Θ] [Nonempty Θ] where
  /-- Sample space of the statistical model. -/
  X : Type u
  [fintypeX : Fintype X]
  [nonemptyX : Nonempty X]
  /-- Parameter-indexed probability mass functions on `X`. -/
  pmf : Θ → PMF X
  /-- Effective support: every point in `X` has positive probability for some parameter. -/
  effective : ∀ x : X, ∃ θ : Θ, 0 < pmf θ x
  /-- Injective outcome code `X → ℕ` for comparing inherited sample labels. -/
  code : X → ℕ
  /-- Injectivity of the outcome code. -/
  code_injective : Function.Injective code

/-- Typeclass instance providing `Fintype E.X` for a `StatisticalModel`. -/
instance StatisticalModel.instFintypeX {Θ : Type w} [Fintype Θ] [Nonempty Θ]
    (E : StatisticalModel.{u, w} Θ) : Fintype E.X :=
  E.fintypeX

/-- Typeclass instance providing `Nonempty E.X` for a `StatisticalModel`. -/
instance StatisticalModel.instNonemptyX {Θ : Type w} [Fintype Θ] [Nonempty Θ]
    (E : StatisticalModel.{u, w} Θ) : Nonempty E.X :=
  E.nonemptyX

/-- An inference base `I = (E, x)` pairs a statistical model `E` with an observed outcome
`x ∈ E.X`. -/
structure InferenceBase (Θ : Type w) [Fintype Θ] [Nonempty Θ] where
  /-- Underlying statistical model. -/
  model : StatisticalModel.{u, w} Θ
  /-- Observed outcome in the effective sample space. -/
  obs : model.X

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

/-- Real-valued probability mass `f_{E, θ}(x) = (E.pmf θ x).toReal`. -/
noncomputable def StatisticalModel.mass (E : StatisticalModel.{u, w} Θ)
    (θ : Θ) (x : E.X) : ℝ :=
  (E.pmf θ x).toReal

/-- Definitional unfolding of `StatisticalModel.mass`. -/
lemma StatisticalModel.mass_def (E : StatisticalModel.{u, w} Θ) (θ : Θ) (x : E.X) :
    E.mass θ x = (E.pmf θ x).toReal := rfl

/-- Nonnegativity of `StatisticalModel.mass`. -/
lemma StatisticalModel.mass_nonneg (E : StatisticalModel.{u, w} Θ) (θ : Θ) (x : E.X) :
    0 ≤ E.mass θ x :=
  ENNReal.toReal_nonneg

/-- Upper bound `E.mass θ x ≤ 1`. -/
lemma StatisticalModel.mass_le_one (E : StatisticalModel.{u, w} Θ) (θ : Θ) (x : E.X) :
    E.mass θ x ≤ 1 := by
  rw [StatisticalModel.mass_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((E.pmf θ).coe_le_one x)

/-- Total mass sums to `1` over the finite sample space `E.X`. -/
@[simp, grind =]
theorem StatisticalModel.sum_mass_eq_one (E : StatisticalModel.{u, w} Θ) (θ : Θ) :
    ∑ x : E.X, E.mass θ x = 1 :=
  (E.pmf θ).sum_toReal_eq_one

/-- Positivity characterization for `StatisticalModel.mass`. -/
@[simp, grind =]
lemma StatisticalModel.mass_pos_iff (E : StatisticalModel.{u, w} Θ) (θ : Θ) (x : E.X) :
    0 < E.mass θ x ↔ 0 < E.pmf θ x :=
  ENNReal.toReal_pos_iff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, (E.pmf θ).apply_lt_top x⟩⟩

/-- Effective support in terms of `StatisticalModel.mass`. -/
theorem StatisticalModel.effective_mass (E : StatisticalModel.{u, w} Θ) (x : E.X) :
    ∃ θ : Θ, 0 < E.mass θ x := by
  obtain ⟨θ, hθ⟩ := E.effective x
  exact ⟨θ, (E.mass_pos_iff θ x).mpr hθ⟩

/-- Equality of PMFs follows from pointwise equality of `StatisticalModel.mass`. -/
theorem StatisticalModel.pmf_eq_of_mass_eq {E : StatisticalModel.{u, w} Θ}
    {θ₁ θ₂ : Θ} (h : ∀ x : E.X, E.mass θ₁ x = E.mass θ₂ x) :
    E.pmf θ₁ = E.pmf θ₂ := by
  ext x
  exact (ENNReal.toReal_eq_toReal_iff' ((E.pmf θ₁).apply_ne_top x)
    ((E.pmf θ₂).apply_ne_top x)).mp (h x)

/-- Probability of a set event `s ⊆ E.X` under parameter `θ`. -/
noncomputable def StatisticalModel.eventProb (E : StatisticalModel.{u, w} Θ)
    (θ : Θ) (s : Set E.X) : ℝ :=
  by classical exact ∑ x : E.X, if x ∈ s then E.mass θ x else 0

/-- Definitional unfolding of `StatisticalModel.eventProb` for any decidability predicate. -/
lemma StatisticalModel.eventProb_def (E : StatisticalModel.{u, w} Θ)
    (θ : Θ) (s : Set E.X) [DecidablePred (· ∈ s)] :
    E.eventProb θ s = ∑ x : E.X, if x ∈ s then E.mass θ x else 0 := by
  dsimp only [StatisticalModel.eventProb]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- Nonnegativity of `StatisticalModel.eventProb`. -/
lemma StatisticalModel.eventProb_nonneg (E : StatisticalModel.{u, w} Θ)
    (θ : Θ) (s : Set E.X) : 0 ≤ E.eventProb θ s := by
  classical
  rw [StatisticalModel.eventProb_def]
  exact Finset.sum_nonneg fun x _ ↦ by
    split_ifs <;> [exact E.mass_nonneg θ x; exact le_rfl]

/-- Event probability of `Set.univ` is `1`. -/
@[simp, grind =]
lemma StatisticalModel.eventProb_univ (E : StatisticalModel.{u, w} Θ) (θ : Θ) :
    E.eventProb θ Set.univ = 1 := by
  classical
  simp [StatisticalModel.eventProb_def]

/-- Event probability of `∅` is `0`. -/
@[simp, grind =]
lemma StatisticalModel.eventProb_empty (E : StatisticalModel.{u, w} Θ) (θ : Θ) :
    E.eventProb θ ∅ = 0 := by
  classical
  simp [StatisticalModel.eventProb_def]

/-- Upper bound `E.eventProb θ s ≤ 1`. -/
lemma StatisticalModel.eventProb_le_one (E : StatisticalModel.{u, w} Θ)
    (θ : Θ) (s : Set E.X) : E.eventProb θ s ≤ 1 := by
  classical
  rw [StatisticalModel.eventProb_def, ← E.sum_mass_eq_one θ]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact E.mass_nonneg θ x]

/-- Complement formula `E.eventProb θ sᶜ = 1 - E.eventProb θ s`. -/
lemma StatisticalModel.eventProb_compl (E : StatisticalModel.{u, w} Θ)
    (θ : Θ) (s : Set E.X) :
    E.eventProb θ sᶜ = 1 - E.eventProb θ s := by
  classical
  rw [eq_sub_iff_add_eq, StatisticalModel.eventProb_def, StatisticalModel.eventProb_def,
    ← Finset.sum_add_distrib, ← E.sum_mass_eq_one θ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- Additivity over finite partition into `s ∩ t` and `s ∩ tᶜ`. -/
lemma StatisticalModel.eventProb_inter_add_compl (E : StatisticalModel.{u, w} Θ)
    (θ : Θ) (s t : Set E.X) :
    E.eventProb θ (s ∩ t) + E.eventProb θ (s ∩ tᶜ) = E.eventProb θ s := by
  classical
  simp only [StatisticalModel.eventProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]

/-- Lower bound on `eventProb` from membership of a single outcome. -/
lemma StatisticalModel.mass_le_eventProb_of_mem (E : StatisticalModel.{u, w} Θ)
    (θ : Θ) {s : Set E.X} {x : E.X} (hx : x ∈ s) :
    E.mass θ x ≤ E.eventProb θ s := by
  classical
  rw [StatisticalModel.eventProb_def]
  have hle := Finset.single_le_sum (f := fun y : E.X ↦ if y ∈ s then E.mass θ y else 0)
    (fun y _ ↦ by split_ifs <;> [exact E.mass_nonneg θ y; exact le_rfl]) (Finset.mem_univ x)
  simpa [hx] using hle

/-- Congruence of `eventProb` on singletons. -/
@[simp, grind =]
lemma StatisticalModel.eventProb_singleton (E : StatisticalModel.{u, w} Θ)
    (θ : Θ) (x : E.X) : E.eventProb θ {x} = E.mass θ x := by
  classical
  simp [StatisticalModel.eventProb_def]

end ModelsAndInferenceBases

section InducedAndStatistics

universe u v w

variable {Θ : Type w} [Fintype Θ] [Nonempty Θ]

/-- Real-valued probability mass of the statistic `T : E.X → Y` at value `t` under `θ`. -/
noncomputable def inducedMass (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) (θ : Θ) (t : Y) : ℝ :=
  by classical exact ∑ x : E.X, if T x = t then E.mass θ x else 0

/-- Definitional unfolding of `inducedMass` for any decidability predicate. -/
lemma inducedMass_def (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) (θ : Θ) (t : Y) [DecidablePred (fun x ↦ T x = t)] :
    inducedMass E T θ t = ∑ x : E.X, if T x = t then E.mass θ x else 0 := by
  dsimp only [inducedMass]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : T x = t <;> simp [hx]

/-- Connection between `inducedMass` and `StatisticalModel.eventProb` of the fiber. -/
lemma inducedMass_eq_eventProb (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) (θ : Θ) (t : Y) :
    inducedMass E T θ t = E.eventProb θ {x | T x = t} := by
  classical
  simp [inducedMass_def, StatisticalModel.eventProb_def]

/-- Nonnegativity of `inducedMass`. -/
lemma inducedMass_nonneg (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) (θ : Θ) (t : Y) : 0 ≤ inducedMass E T θ t := by
  rw [inducedMass_eq_eventProb]
  exact E.eventProb_nonneg θ _

/-- Lower bound `E.mass θ x ≤ inducedMass E T θ (T x)`. -/
lemma mass_le_inducedMass (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) (θ : Θ) (x : E.X) :
    E.mass θ x ≤ inducedMass E T θ (T x) := by
  rw [inducedMass_eq_eventProb]
  exact E.mass_le_eventProb_of_mem θ (x := x) rfl

/-- Positivity of `inducedMass` on every value in the image of `T` for some parameter `θ`. -/
theorem exists_pos_inducedMass_of_mem_range (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) {t : Y} (ht : t ∈ Set.range T) :
    ∃ θ : Θ, 0 < inducedMass E T θ t := by
  obtain ⟨x, rfl⟩ := ht
  obtain ⟨θ, hθ⟩ := E.effective_mass x
  exact ⟨θ, lt_of_lt_of_le hθ (mass_le_inducedMass E T θ x)⟩

/-- Total induced mass over a finite codomain `Y` equals `1`. -/
@[simp, grind =]
theorem sum_inducedMass_eq_one (E : StatisticalModel.{u, w} Θ) {Y : Type v} [Fintype Y]
    (T : E.X → Y) (θ : Θ) :
    ∑ t : Y, inducedMass E T θ t = 1 := by
  classical
  simp only [inducedMass_def]
  rw [Finset.sum_comm]
  calc ∑ x : E.X, ∑ t : Y, (if T x = t then E.mass θ x else 0)
      = ∑ x : E.X, E.mass θ x := Finset.sum_congr rfl fun x _ ↦ by
          simp
    _ = 1 := E.sum_mass_eq_one θ

/-- Equality between `(E.pmf θ).map T` evaluated in `ℝ` and `inducedMass`. -/
@[grind =]
theorem map_pmf_toReal_eq_inducedMass (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) (θ : Θ) (t : Y) :
    ((E.pmf θ).map T t).toReal = inducedMass E T θ t := by
  classical
  rw [PMF.map_apply, inducedMass_def]
  have htsum : (∑' x : E.X, if t = T x then E.pmf θ x else 0) =
      ∑ x : E.X, if t = T x then E.pmf θ x else 0 :=
    tsum_fintype _
  rw [htsum, ENNReal.toReal_sum fun x _ ↦ by
    split_ifs <;> [exact (E.pmf θ).apply_ne_top x; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxt : T x = t
  · simp [hxt, StatisticalModel.mass_def]
  · have htx : t ≠ T x := Ne.symm hxt
    simp [hxt, htx]

/-- Induced PMF equals `pmfOfReal (inducedMass E T θ)` when `Y` is finite. -/
theorem inducedPMF_eq_pmfOfReal (E : StatisticalModel.{u, w} Θ) {Y : Type v} [Fintype Y]
    (T : E.X → Y) (θ : Θ) :
    (E.pmf θ).map T = pmfOfReal (inducedMass E T θ)
      (inducedMass_nonneg E T θ) (sum_inducedMass_eq_one E T θ) := by
  ext t
  rw [← ENNReal.ofReal_toReal (((E.pmf θ).map T).apply_ne_top t),
    map_pmf_toReal_eq_inducedMass, pmfOfReal_apply]

/-- Canonical injective code `Y → ℕ` induced by taking the minimum `E.code` on each nonempty
fiber of a surjective statistic `T : E.X → Y`. -/
noncomputable def canonicalCode (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) (hT : Function.Surjective T) : Y → ℕ :=
  by classical exact fun t ↦
    let fib := Finset.univ.filter (fun x ↦ T x = t)
    have hne : fib.Nonempty := by
      obtain ⟨x, hx⟩ := hT t
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    (fib.image E.code).min' (hne.image E.code)

/-- For each `t : Y`, `canonicalCode E T hT t` is the `E.code` of some outcome in the `T`-fiber
over `t`. -/
theorem canonicalCode_mem (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) (hT : Function.Surjective T) (t : Y) :
    ∃ x : E.X, T x = t ∧ canonicalCode E T hT t = E.code x := by
  classical
  dsimp only [canonicalCode]
  let fib := Finset.univ.filter (fun x ↦ T x = t)
  have hne : fib.Nonempty := by
    obtain ⟨x, hx⟩ := hT t
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hmem : (fib.image E.code).min' (hne.image E.code) ∈ fib.image E.code :=
    Finset.min'_mem (fib.image E.code) (hne.image E.code)
  rcases Finset.mem_image.mp hmem with ⟨x, hx, hcx⟩
  exact ⟨x, (Finset.mem_filter.mp hx).2, hcx.symm⟩

/-- The canonical fiber-minimum code is injective. -/
theorem canonicalCode_injective (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) (hT : Function.Surjective T) :
    Function.Injective (canonicalCode E T hT) := by
  intro t₁ t₂ hEq
  obtain ⟨x₁, hx₁, hc₁⟩ := canonicalCode_mem E T hT t₁
  obtain ⟨x₂, hx₂, hc₂⟩ := canonicalCode_mem E T hT t₂
  have hxEq : x₁ = x₂ := E.code_injective (hc₁.symm.trans (hEq.trans hc₂))
  rw [← hx₁, ← hx₂, hxEq]

/-- The statistical model `E_T` induced on a finite codomain `Y` by a surjective statistic
`T : E.X → Y` equipped with an injective code `codeY : Y → ℕ`. -/
noncomputable def inducedModel (E : StatisticalModel.{u, w} Θ) {Y : Type u} [Fintype Y]
    (T : E.X → Y) (hT : Function.Surjective T)
    (codeY : Y → ℕ) (hcode : Function.Injective codeY) : StatisticalModel.{u, w} Θ where
  X := Y
  fintypeX := inferInstance
  nonemptyX := let ⟨x₀⟩ := E.nonemptyX; ⟨T x₀⟩
  pmf θ := (E.pmf θ).map T
  effective t := by
    obtain ⟨x, rfl⟩ := hT t
    obtain ⟨θ, hθ⟩ := E.effective_mass x
    refine ⟨θ, ?_⟩
    exact (ENNReal.toReal_pos_iff.mp (by
      rw [map_pmf_toReal_eq_inducedMass]
      exact lt_of_lt_of_le hθ (mass_le_inducedMass E T θ x))).1
  code := codeY
  code_injective := hcode

/-- Sample space of `inducedModel` is `Y`. -/
@[simp, grind =]
lemma inducedModel_X (E : StatisticalModel.{u, w} Θ) {Y : Type u} [Fintype Y]
    (T : E.X → Y) (hT : Function.Surjective T)
    (codeY : Y → ℕ) (hcode : Function.Injective codeY) :
    (inducedModel E T hT codeY hcode).X = Y := rfl

/-- Mass function of `inducedModel` equals `inducedMass`. -/
@[simp, grind =]
theorem inducedModel_mass (E : StatisticalModel.{u, w} Θ) {Y : Type u} [Fintype Y]
    (T : E.X → Y) (hT : Function.Surjective T)
    (codeY : Y → ℕ) (hcode : Function.Injective codeY) (θ : Θ) (t : Y) :
    (inducedModel E T hT codeY hcode).mass θ t = inducedMass E T θ t := by
  simpa [StatisticalModel.mass_def, inducedModel] using map_pmf_toReal_eq_inducedMass E T θ t

/-- Code of `inducedModel` equals `codeY`. -/
@[simp, grind =]
lemma inducedModel_code (E : StatisticalModel.{u, w} Θ) {Y : Type u} [Fintype Y]
    (T : E.X → Y) (hT : Function.Surjective T)
    (codeY : Y → ℕ) (hcode : Function.Injective codeY) (t : Y) :
    (inducedModel E T hT codeY hcode).code t = codeY t := rfl

/-- A statistic `A : E.X → α` is ancillary for `E` if its induced probability mass function does
not depend on `θ ∈ Θ`. -/
def IsAncillary (E : StatisticalModel.{u, w} Θ) {α : Type v} (A : E.X → α) : Prop :=
  ∀ (a : α) (θ₁ θ₂ : Θ), inducedMass E A θ₁ a = inducedMass E A θ₂ a

/-- Definitional unfolding of `IsAncillary`. -/
lemma isAncillary_def (E : StatisticalModel.{u, w} Θ) {α : Type v} (A : E.X → α) :
    IsAncillary E A = ∀ (a : α) (θ₁ θ₂ : Θ), inducedMass E A θ₁ a = inducedMass E A θ₂ a := rfl

/-- Characterization of `IsAncillary` via constancy of the pushforward PMF `(E.pmf θ).map A`. -/
theorem isAncillary_iff_map_eq (E : StatisticalModel.{u, w} Θ) {α : Type v} (A : E.X → α) :
    IsAncillary E A ↔ ∀ θ₁ θ₂ : Θ, (E.pmf θ₁).map A = (E.pmf θ₂).map A := by
  constructor
  · intro h θ₁ θ₂
    ext a
    exact (ENNReal.toReal_eq_toReal_iff' (((E.pmf θ₁).map A).apply_ne_top a)
      (((E.pmf θ₂).map A).apply_ne_top a)).mp (by
        simpa only [map_pmf_toReal_eq_inducedMass] using h a θ₁ θ₂)
  · intro h a θ₁ θ₂
    rw [← map_pmf_toReal_eq_inducedMass, ← map_pmf_toReal_eq_inducedMass, h θ₁ θ₂]

/-- Every constant statistic is ancillary. -/
theorem isAncillary_const (E : StatisticalModel.{u, w} Θ) {α : Type v} (a₀ : α) :
    IsAncillary E (fun _ : E.X ↦ a₀) := by
  classical
  intro a θ₁ θ₂
  simp only [inducedMass_def]
  by_cases ha : a₀ = a
  · simp [ha]
  · simp [ha]

/-- Any observed fiber of an ancillary statistic has strictly positive probability for every
parameter `θ ∈ Θ`. -/
theorem isAncillary_fiber_pos (E : StatisticalModel.{u, w} Θ) {α : Type v} {A : E.X → α}
    (hA : IsAncillary E A) (x : E.X) (θ : Θ) :
    0 < inducedMass E A θ (A x) := by
  obtain ⟨θ₀, hθ₀⟩ := E.effective_mass x
  rw [hA (A x) θ θ₀]
  exact lt_of_lt_of_le hθ₀ (mass_le_inducedMass E A θ₀ x)

/-- An event `s ⊆ E.X` is ancillary for `E` if `E.eventProb θ s` is independent of `θ ∈ Θ`. -/
def IsAncillarySet (E : StatisticalModel.{u, w} Θ) (s : Set E.X) : Prop :=
  ∀ θ₁ θ₂ : Θ, E.eventProb θ₁ s = E.eventProb θ₂ s

/-- Definitional unfolding of `IsAncillarySet`. -/
lemma isAncillarySet_def (E : StatisticalModel.{u, w} Θ) (s : Set E.X) :
    IsAncillarySet E s = ∀ θ₁ θ₂ : Θ, E.eventProb θ₁ s = E.eventProb θ₂ s := rfl

/-- Characterization of `IsAncillarySet` via ancillarity of its indicator statistic. -/
theorem isAncillarySet_iff_isAncillary_indicator (E : StatisticalModel.{u, w} Θ) (s : Set E.X)
    [DecidablePred (· ∈ s)] :
    IsAncillarySet E s ↔ IsAncillary E (fun x : E.X ↦ decide (x ∈ s)) := by
  have htrue : ∀ θ, inducedMass E (fun x ↦ decide (x ∈ s)) θ true = E.eventProb θ s := by
    intro θ
    rw [inducedMass_def, StatisticalModel.eventProb_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  constructor
  · intro h b θ₁ θ₂
    cases b
    · have hfalse : ∀ θ, inducedMass E (fun x ↦ decide (x ∈ s)) θ false =
          E.eventProb θ sᶜ := by
        classical
        intro θ
        rw [inducedMass_def, StatisticalModel.eventProb_def]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ s <;> simp [hx]
      rw [hfalse θ₁, hfalse θ₂, E.eventProb_compl, E.eventProb_compl, h θ₁ θ₂]
    · rw [htrue θ₁, htrue θ₂, h θ₁ θ₂]
  · intro h θ₁ θ₂
    rw [← htrue θ₁, ← htrue θ₂]
    exact h true θ₁ θ₂

/-- Likelihood-proportionality relation on `E.X`: `x` and `y` have positively proportional
likelihood functions across `Θ`. -/
def likPropRel (E : StatisticalModel.{u, w} Θ) (x y : E.X) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ θ : Θ, E.mass θ x = k * E.mass θ y

/-- Definitional unfolding of `likPropRel`. -/
lemma likPropRel_def (E : StatisticalModel.{u, w} Θ) (x y : E.X) :
    likPropRel E x y = ∃ k : ℝ, 0 < k ∧ ∀ θ : Θ, E.mass θ x = k * E.mass θ y := rfl

/-- Characterization of `likPropRel`. -/
@[simp, grind =]
lemma likPropRel_iff (E : StatisticalModel.{u, w} Θ) (x y : E.X) :
    likPropRel E x y ↔ ∃ k : ℝ, 0 < k ∧ ∀ θ : Θ, E.mass θ x = k * E.mass θ y := Iff.rfl

/-- `likPropRel E` is an equivalence relation on `E.X`. -/
theorem equivalence_likPropRel (E : StatisticalModel.{u, w} Θ) : Equivalence (likPropRel E) where
  refl x := ⟨1, zero_lt_one, fun θ ↦ (one_mul _).symm⟩
  symm := by
    rintro x y ⟨k, hk, hxy⟩
    refine ⟨k⁻¹, inv_pos.mpr hk, fun θ ↦ ?_⟩
    rw [hxy θ, inv_mul_cancel_left₀ hk.ne']
  trans := by
    rintro x y z ⟨k₁, hk₁, hxy⟩ ⟨k₂, hk₂, hyz⟩
    refine ⟨k₁ * k₂, mul_pos hk₁ hk₂, fun θ ↦ ?_⟩
    rw [hxy θ, hyz θ, mul_assoc]

/-- Setoid induced by likelihood proportionality on `E.X`. -/
def likPropSetoid (E : StatisticalModel.{u, w} Θ) : Setoid E.X :=
  ⟨likPropRel E, equivalence_likPropRel E⟩

/-- Canonical quotient minimal sufficient statistic `x ↦ [x]` for `E`. -/
def likClassStat (E : StatisticalModel.{u, w} Θ) (x : E.X) : Quotient (likPropSetoid E) :=
  Quotient.mk (likPropSetoid E) x

/-- Surjectivity of `likClassStat E`. -/
theorem likClassStat_surjective (E : StatisticalModel.{u, w} Θ) :
    Function.Surjective (likClassStat E) :=
  Quotient.mk_surjective

/-- Kernel characterization of `likClassStat E`. -/
@[simp, grind =]
theorem likClassStat_eq_iff (E : StatisticalModel.{u, w} Θ) (x y : E.X) :
    likClassStat E x = likClassStat E y ↔ likPropRel E x y :=
  Quotient.eq (r := likPropSetoid E)

/-- The set-valued likelihood-class statistic `T_E(x) = {y | ∃ k > 0, ∀ θ, f_{E,θ}(y) =
k * f_{E,θ}(x)}` represented as a `Finset E.X`. -/
noncomputable def likClassFinset (E : StatisticalModel.{u, w} Θ) (x : E.X) : Finset E.X :=
  by classical exact Finset.univ.filter (fun y ↦ likPropRel E y x)

/-- Membership characterization for `likClassFinset`. -/
@[simp, grind =]
theorem mem_likClassFinset_iff (E : StatisticalModel.{u, w} Θ) (x y : E.X) :
    y ∈ likClassFinset E x ↔ likPropRel E y x := by
  classical
  simp [likClassFinset]

/-- Kernel characterization of `likClassFinset`. -/
@[simp, grind =]
theorem likClassFinset_eq_iff (E : StatisticalModel.{u, w} Θ) (x y : E.X) :
    likClassFinset E x = likClassFinset E y ↔ likPropRel E x y := by
  have heq := equivalence_likPropRel E
  constructor
  · intro h
    have hx : x ∈ likClassFinset E x := (mem_likClassFinset_iff E x x).mpr (heq.refl x)
    rw [h, mem_likClassFinset_iff] at hx
    exact hx
  · intro hxy
    ext z
    simp only [mem_likClassFinset_iff]
    exact ⟨fun hzx ↦ heq.trans hzx hxy, fun hzy ↦ heq.trans hzy (heq.symm hxy)⟩

/-- A statistic `T : E.X → Y` is sufficient for `E` if for every value `y` in its range there
exists a parameter-free conditional distribution `q : E.X → ℝ` factoring `E.mass θ x =
q x * inducedMass E T θ y` whenever `T x = y`. -/
def IsSufficient (E : StatisticalModel.{u, w} Θ) {Y : Type v} (T : E.X → Y) : Prop :=
  ∀ y ∈ Set.range T, ∃ q : E.X → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x : E.X, q x = 1) ∧
    ∀ θ : Θ, ∀ x : E.X, T x = y → E.mass θ x = q x * inducedMass E T θ y

/-- Definitional unfolding of `IsSufficient`. -/
lemma isSufficient_def (E : StatisticalModel.{u, w} Θ) {Y : Type v} (T : E.X → Y) :
    IsSufficient E T =
      ∀ y ∈ Set.range T, ∃ q : E.X → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x : E.X, q x = 1) ∧
        ∀ θ : Θ, ∀ x : E.X, T x = y → E.mass θ x = q x * inducedMass E T θ y := rfl

/-- Characterization of sufficiency via likelihood proportionality on fibers of `T`:
`T` is sufficient iff `T x = T y` implies `likPropRel E x y`. -/
theorem isSufficient_iff_likProp (E : StatisticalModel.{u, w} Θ) {Y : Type v} (T : E.X → Y) :
    IsSufficient E T ↔ ∀ x y : E.X, T x = T y → likPropRel E x y := by
  classical
  constructor
  · intro hT x y hxy
    obtain ⟨q, hq0, _, hfac⟩ := hT (T y) ⟨y, rfl⟩
    obtain ⟨θx, hθx⟩ := E.effective_mass x
    obtain ⟨θy, hθy⟩ := E.effective_mass y
    have hqx : 0 < q x := by
      have hx := hfac θx x hxy
      have hpos : 0 < q x * inducedMass E T θx (T y) := hx ▸ hθx
      rcases lt_or_ge 0 (q x) with hposq | hle0
      · exact hposq
      · have hle : q x * inducedMass E T θx (T y) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (inducedMass_nonneg E T θx (T y))
        exact absurd hpos (not_lt_of_ge hle)
    have hqy : 0 < q y := by
      have hy := hfac θy y rfl
      have hpos : 0 < q y * inducedMass E T θy (T y) := hy ▸ hθy
      rcases lt_or_ge 0 (q y) with hposq | hle0
      · exact hposq
      · have hle : q y * inducedMass E T θy (T y) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (inducedMass_nonneg E T θy (T y))
        exact absurd hpos (not_lt_of_ge hle)
    refine ⟨q x / q y, div_pos hqx hqy, fun θ ↦ ?_⟩
    rw [hfac θ x hxy, hfac θ y rfl]
    field_simp [hqy.ne']
  · intro hprop y ⟨x₀, hx₀⟩
    have hfib_c : ∀ x : E.X, T x = y →
        ∃ c : ℝ, 0 < c ∧ ∀ θ : Θ, E.mass θ x = c * E.mass θ x₀ := by
      intro x hx
      exact hprop x x₀ (hx.trans hx₀.symm)
    choose c hcpos hceq using fun x (hx : T x = y) ↦ hfib_c x hx
    let c₀ : E.X → ℝ := fun x ↦ if hx : T x = y then c x hx else 0
    have hc₀_nonneg : ∀ x, 0 ≤ c₀ x := fun x ↦ by
      by_cases hx : T x = y
      · simp [c₀, hx, (hcpos x hx).le]
      · simp [c₀, hx]
    let C : ℝ := ∑ x : E.X, c₀ x
    have hC_pos : 0 < C := by
      have hx₀pos : 0 < c₀ x₀ := by
        simpa [c₀, hx₀] using hcpos x₀ hx₀
      exact lt_of_lt_of_le hx₀pos (Finset.single_le_sum (fun x _ ↦ hc₀_nonneg x)
        (Finset.mem_univ x₀))
    refine ⟨fun x ↦ c₀ x / C, fun x ↦ div_nonneg (hc₀_nonneg x) hC_pos.le, ?_, fun θ x hx ↦ ?_⟩
    · rw [← Finset.sum_div]
      exact div_self hC_pos.ne'
    · have hind : inducedMass E T θ y = C * E.mass θ x₀ := by
        dsimp only [C]
        rw [inducedMass_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : T z = y
        · simp [c₀, hz, hceq z hz]
        · simp [c₀, hz]
      have hmx : E.mass θ x = c₀ x * E.mass θ x₀ := by
        simpa [c₀, hx] using hceq x hx θ
      rw [hind, hmx]
      field_simp [hC_pos.ne']

/-- Neyman–Fisher factorization characterization of sufficiency on finite effective models. -/
theorem isSufficient_iff_neyman_fisher (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) :
    IsSufficient E T ↔
      ∃ (h : E.X → ℝ) (g : Θ → Y → ℝ), (∀ x, 0 ≤ h x) ∧ (∀ θ y, 0 ≤ g θ y) ∧
        ∀ θ : Θ, ∀ x : E.X, E.mass θ x = h x * g θ (T x) := by
  constructor
  · intro hT
    rw [isSufficient_iff_likProp] at hT
    classical
    have hrep : ∀ y ∈ Set.range T, ∃ x₀ : E.X, T x₀ = y := fun _ h ↦ h
    choose rep hrep_eq using fun y (hy : y ∈ Set.range T) ↦ hrep y hy
    have hfac : ∀ x : E.X, ∃ c : ℝ, 0 < c ∧
        ∀ θ : Θ, E.mass θ x = c * E.mass θ (rep (T x) ⟨x, rfl⟩) := by
      intro x
      exact hT x (rep (T x) ⟨x, rfl⟩) (hrep_eq (T x) ⟨x, rfl⟩).symm
    choose c hcpos hceq using hfac
    refine ⟨c, fun θ y ↦ if hy : y ∈ Set.range T then E.mass θ (rep y hy) else 0,
      fun x ↦ (hcpos x).le,
      fun θ y ↦ by dsimp only; split_ifs <;> [exact E.mass_nonneg θ _; exact le_rfl],
      fun θ x ↦ ?_⟩
    have hxmem : T x ∈ Set.range T := ⟨x, rfl⟩
    simp [hxmem, hceq x θ]
  · rintro ⟨h, g, hh0, hg0, hfac⟩
    rw [isSufficient_iff_likProp]
    intro x y hxy
    obtain ⟨θx, hθx⟩ := E.effective_mass x
    obtain ⟨θy, hθy⟩ := E.effective_mass y
    have hhx : 0 < h x := by
      have hx := hfac θx x
      rw [hx] at hθx
      rcases lt_or_ge 0 (h x) with hpos | hle
      · exact hpos
      · exact absurd hθx (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle (hg0 θx (T x))))
    have hhy : 0 < h y := by
      have hy := hfac θy y
      rw [hy] at hθy
      rcases lt_or_ge 0 (h y) with hpos | hle
      · exact hpos
      · exact absurd hθy (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle (hg0 θy (T y))))
    refine ⟨h x / h y, div_pos hhx hhy, fun θ ↦ ?_⟩
    rw [hfac θ x, hfac θ y, hxy]
    field_simp [hhy.ne']

/-- Strictly positive parameter-free factorization for a sufficient statistic on finite effective
supports: `E.mass θ x = c * inducedMass E T θ (T x)` with `0 < c`. -/
theorem isSufficient_factor_pos (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    {T : E.X → Y} (hT : IsSufficient E T) (x : E.X) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : Θ, E.mass θ x = c * inducedMass E T θ (T x) := by
  obtain ⟨q, hq0, _, hfac⟩ := hT (T x) ⟨x, rfl⟩
  obtain ⟨θ₀, hθ₀⟩ := E.effective_mass x
  have hqx : 0 < q x := by
    have hx := hfac θ₀ x rfl
    rw [hx] at hθ₀
    rcases lt_or_ge 0 (q x) with hpos | hle
    · exact hpos
    · exact absurd hθ₀ (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle
        (inducedMass_nonneg E T θ₀ (T x))))
  exact ⟨q x, hqx, fun θ ↦ hfac θ x rfl⟩

/-- A statistic `T : E.X → Y` is minimal sufficient for `E` if it is sufficient and is a function
of every sufficient statistic `U : E.X → Z` (where `Z : Type u` matches the universe of `E.X`,
which is equivalent to arbitrary universes). -/
def IsMinimalSufficient (E : StatisticalModel.{u, w} Θ) {Y : Type v} (T : E.X → Y) : Prop :=
  IsSufficient E T ∧
    ∀ {Z : Type u} (U : E.X → Z), IsSufficient E U → ∀ x y : E.X, U x = U y → T x = T y

/-- Definitional unfolding of `IsMinimalSufficient`. -/
lemma isMinimalSufficient_def (E : StatisticalModel.{u, w} Θ) {Y : Type v} (T : E.X → Y) :
    IsMinimalSufficient E T =
      (IsSufficient E T ∧
        ∀ {Z : Type u} (U : E.X → Z), IsSufficient E U → ∀ x y : E.X, U x = U y → T x = T y) :=
  rfl

/-- `likClassStat E` is sufficient for `E`. -/
theorem isSufficient_likClassStat (E : StatisticalModel.{u, w} Θ) :
    IsSufficient E (likClassStat E) := by
  rw [isSufficient_iff_likProp]
  intro x y hxy
  exact (likClassStat_eq_iff E x y).mp hxy

/-- Characterization of minimal sufficiency: `T` is minimal sufficient iff its fibers are
precisely the likelihood-proportionality equivalence classes (`T x = T y ↔ likPropRel E x y`). -/
theorem isMinimalSufficient_iff_likProp (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    (T : E.X → Y) :
    IsMinimalSufficient E T ↔ ∀ x y : E.X, T x = T y ↔ likPropRel E x y := by
  constructor
  · rintro ⟨hTsuff, hTmin⟩ x y
    constructor
    · exact (isSufficient_iff_likProp E T).mp hTsuff x y
    · intro hprop
      exact hTmin (likClassStat E) (isSufficient_likClassStat E) x y
        ((likClassStat_eq_iff E x y).mpr hprop)
  · intro hiff
    refine ⟨(isSufficient_iff_likProp E T).mpr fun x y hxy ↦ (hiff x y).mp hxy, ?_⟩
    intro Z U hUsuff x y hUxy
    exact (hiff x y).mpr ((isSufficient_iff_likProp E U).mp hUsuff x y hUxy)

/-- Universe-polymorphic minimality: a minimal sufficient statistic `T` factors through every
sufficient statistic `U : E.X → Z` in an arbitrary universe `Type v'`. -/
theorem isMinimalSufficient_universality (E : StatisticalModel.{u, w} Θ) {Y : Type v}
    {T : E.X → Y} (hT : IsMinimalSufficient E T) {Z : Type*} (U : E.X → Z)
    (hU : IsSufficient E U) {x y : E.X} (hUxy : U x = U y) : T x = T y :=
  ((isMinimalSufficient_iff_likProp E T).mp hT x y).mpr
    ((isSufficient_iff_likProp E U).mp hU x y hUxy)

/-- The canonical likelihood-class statistic `likClassStat E` is minimal sufficient. -/
theorem isMinimalSufficient_likClassStat (E : StatisticalModel.{u, w} Θ) :
    IsMinimalSufficient E (likClassStat E) :=
  (isMinimalSufficient_iff_likProp E (likClassStat E)).mpr (likClassStat_eq_iff E)

/-- The set-valued likelihood-class statistic `likClassFinset E` is minimal sufficient. -/
theorem isMinimalSufficient_likClassFinset (E : StatisticalModel.{u, w} Θ) :
    IsMinimalSufficient E (likClassFinset E) :=
  (isMinimalSufficient_iff_likProp E (likClassFinset E)).mpr (likClassFinset_eq_iff E)

/-- Every injective relabelling of a minimal sufficient statistic is minimal sufficient. -/
theorem isMinimalSufficient_comp_of_injective (E : StatisticalModel.{u, w} Θ) {Y Z : Type*}
    {T : E.X → Y} (hT : IsMinimalSufficient E T) {f : Y → Z} (hf : Function.Injective f) :
    IsMinimalSufficient E (f ∘ T) := by
  rw [isMinimalSufficient_iff_likProp] at hT ⊢
  intro x y
  simp only [Function.comp_apply, hf.eq_iff]
  exact hT x y

/-- Characterization of minimal sufficiency on a reduced space `Y` for a surjective statistic:
`T` is minimal sufficient iff `T` factors as `e ∘ likClassStat E` for a bijection
`e : Quotient (likPropSetoid E) ≃ Y`. -/
theorem isMinimalSufficient_iff_exists_equiv (E : StatisticalModel.{u, w} Θ) {Y : Type*}
    (T : E.X → Y) (hTsurj : Function.Surjective T) :
    IsMinimalSufficient E T ↔
      ∃ e : Quotient (likPropSetoid E) ≃ Y, ∀ x : E.X, T x = e (likClassStat E x) := by
  constructor
  · intro hT
    have hker : ∀ x y : E.X, likPropRel E x y → T x = T y :=
      fun x y hxy ↦ ((isMinimalSufficient_iff_likProp E T).mp hT x y).mpr hxy
    let g : Quotient (likPropSetoid E) → Y := Quotient.lift T hker
    have hginj : Function.Injective g := by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | h x₁ =>
        induction q₂ using Quotient.inductionOn with
        | h x₂ =>
          have hx : T x₁ = T x₂ := hq
          exact (likClassStat_eq_iff E x₁ x₂).mpr
            (((isMinimalSufficient_iff_likProp E T).mp hT x₁ x₂).mp hx)
    have hgsurj : Function.Surjective g := by
      intro y
      obtain ⟨x, rfl⟩ := hTsurj y
      exact ⟨likClassStat E x, rfl⟩
    exact ⟨Equiv.ofBijective g ⟨hginj, hgsurj⟩, fun _ ↦ rfl⟩
  · rintro ⟨e, he⟩
    rw [isMinimalSufficient_iff_likProp]
    intro x y
    rw [he x, he y, e.apply_eq_iff_eq, likClassStat_eq_iff]

end InducedAndStatistics

end Papers.arxiv_2609_26776

