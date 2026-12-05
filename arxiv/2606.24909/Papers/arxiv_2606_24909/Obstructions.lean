module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehwan Kim, "Closure Atlases and
   Local-to-Global Obstructions in Finite Closure Systems", arXiv:2606.24909 (v1),
   https://arxiv.org/abs/2606.24909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24909.ClosureAtlases
public import Papers.arxiv_2606_24909.ConservativeExtensions
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local-to-Global Obstructions in Finite Closure Atlases

Formalizes Section 7 (`sec:obstructions`) of Jaehwan Kim, *Closure Atlases and Local-to-Global
Obstructions in Finite Closure Systems* (`arXiv:2606.24909v1`).

## Main declarations

* `IsGlobalConservativeRealization`,
  `isGlobalConservativeRealization_iff_forall_isConservativeExt`,
  `IsGlobalConservativeRealization.extendsChartClosures`: global conservative realizations `D`
  recovering every local chart closure `D(S) ∩ Σ_α = cl_α(S)`.
* `chartExcess`, `obstructionSet`, `chartExcess_eq_empty_iff`, `obstructionSet_eq_empty_iff`:
  chart excess `E_{α,S} = (C_A(S) ∩ Σ_α) \ cl_α(S)` and the atlas obstruction set `Obs(A)`.
* `local_to_global_obstruction_criterion`, `isGlobalConservativeRealization_atlasClosure_iff`:
  equivalence between existence of a global conservative realization, conservativity of `C_A`,
  and emptiness of `Obs(A)`.
* `iterateUntilFixed`, `iterateUntilFixed_atlasStep_eq_atlasClosure`,
  `computeObstructionFinset`, `mem_computeObstructionFinset_iff`,
  `exists_globalConservativeRealization_iff_computeObstructionFinset_eq_empty`: computable
  finite obstruction algorithm via bounded fixed-point iteration.
* `card_sigma_powerset_eq`, `stabilizationSteps`, `sum_stabilization_steps_le`,
  `total_atlasStep_rounds_le`: finite complexity bounds `∑_{α ∈ A} 2^{|Σ_α|}` and
  `|Σ_A| ∑_{α ∈ A} 2^{|Σ_α|}`.
* `ObsChart`, `obsCharts`, `obsChartCl`, `obsCharts_overlaps`, `obsCharts_pairwise_compatible`,
  `obsCharts_witness_mem_obstructionSet`, `obsCharts_not_realizable`: three-chart counterexample
  with pairwise compatible singleton overlaps and obstruction witness `(pr, {p}, r)`.

## Source correspondence

* Definition (Global conservative realization): `IsGlobalConservativeRealization`,
  `isGlobalConservativeRealization_iff_forall_isConservativeExt`,
  `IsGlobalConservativeRealization.extendsChartClosures`.
* Definition `def:atlas-obstruction-set`: `chartExcess`, `obstructionSet`,
  `mem_chartExcess_iff`, `mem_obstructionSet_iff`, `chartExcess_eq_empty_iff`,
  `obstructionSet_eq_empty_iff`.
* Theorem `thm:complete-closure-atlas-obstruction`: `local_to_global_obstruction_criterion`,
  `isGlobalConservativeRealization_atlasClosure_iff`,
  `exists_globalConservativeRealization_iff_obstructionSet_eq_empty`.
* Corollary `cor:finite-obstruction-algorithm` and Pseudocode Remark: `iterateUntilFixed`,
  `iterateUntilFixed_atlasStep_eq_atlasClosure`, `computeObstructionFinset`,
  `mem_computeObstructionFinset_iff`, `computeObstructionFinset_eq_empty_iff`,
  `exists_globalConservativeRealization_iff_computeObstructionFinset_eq_empty`.
* Finite complexity Remark: `card_sigma_powerset_eq`, `stabilizationSteps`,
  `stabilizationSteps_le`, `sum_stabilization_steps_le`, `total_atlasStep_rounds_le`.
* Example `ex:pairwise-compatible-atlas-not-realizable`, Figure `fig:chart-visible-obstruction`,
  and Remark (Pairwise compatibility is insufficient): `ObsChart`, `obsCharts`, `obsChartCl`,
  `obsCharts_overlaps`, `obsCharts_pairwise_compatible`, `obsCharts_propagation_p`,
  `obsCharts_closure_inter_pr`, `obsCharts_witness_mem_obstructionSet`,
  `obsCharts_obstructionSet_ne_empty`, `obsCharts_not_realizable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24909

section RealizationAndObstruction

variable {U A : Type*}

/-- A global closure operator `D` on `Σ_A` is a *global conservative realization* of the closure
atlas `(chart, cl)` if `D(S) ∩ chart α = cl α S` for every chart `α` and every `S ⊆ chart α`. -/
def IsGlobalConservativeRealization (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (D : ClosureOperator (Set.Iic (atlasUniv chart))) : Prop :=
  ∀ (α : A) (S : Set.Iic (chart α)),
    (D ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) ∩ chart α = (cl α S : Set U)

/-- Definitional characterization of `IsGlobalConservativeRealization`. -/
theorem isGlobalConservativeRealization_def (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (D : ClosureOperator (Set.Iic (atlasUniv chart))) :
    IsGlobalConservativeRealization chart cl D ↔
      ∀ (α : A) (S : Set.Iic (chart α)),
        (D ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) ∩ chart α =
          (cl α S : Set U) :=
  Iff.rfl

@[simp]
theorem isGlobalConservativeRealization_iff {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))}
    {D : ClosureOperator (Set.Iic (atlasUniv chart))} :
    IsGlobalConservativeRealization chart cl D ↔
      ∀ (α : A) (S : Set.Iic (chart α)),
        (D ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) ∩ chart α =
          (cl α S : Set U) :=
  Iff.rfl

/-- `D` is a global conservative realization of `(chart, cl)` iff `D` is a conservative extension
of `cl α` along `chart α ⊆ Σ_A` for every chart `α`. -/
theorem isGlobalConservativeRealization_iff_forall_isConservativeExt (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (D : ClosureOperator (Set.Iic (atlasUniv chart))) :
    IsGlobalConservativeRealization chart cl D ↔
      ∀ α : A, IsConservativeExt (subset_atlasUniv chart α) (cl α) D :=
  ⟨fun h α ↦ isConservativeExt_iff.mpr (h α), fun h α ↦ isConservativeExt_iff.mp (h α)⟩

/-- Every global conservative realization extends all local chart closures. -/
theorem IsGlobalConservativeRealization.extendsChartClosures {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))}
    {D : ClosureOperator (Set.Iic (atlasUniv chart))}
    (hD : IsGlobalConservativeRealization chart cl D) :
    ExtendsChartClosures chart cl D :=
  extendsChartClosures_iff.mpr fun α S ↦ by
    rw [← hD α S]
    exact Set.inter_subset_left

/-- The chart excess `E_{α,S} = (C_A(S) ∩ chart α) \ cl α S` (`def:atlas-obstruction-set`) of
chart-visible consequences forced by global propagation that are not locally valid in `α`. -/
def chartExcess (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (α : A) (S : Set.Iic (chart α)) : Set U :=
  ((atlasClosure chart cl hfin ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) ∩
    chart α) \ (cl α S : Set U)

/-- Definitional characterization of `chartExcess`. -/
theorem chartExcess_def (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (α : A) (S : Set.Iic (chart α)) :
    chartExcess chart cl hfin α S =
      ((atlasClosure chart cl hfin ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) ∩
        chart α) \ (cl α S : Set U) := by
  rfl

@[simp]
theorem mem_chartExcess_iff {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))}
    {hfin : (atlasUniv chart).Finite} {α : A} {S : Set.Iic (chart α)} {φ : U} :
    φ ∈ chartExcess chart cl hfin α S ↔
      φ ∈ (atlasClosure chart cl hfin
        ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) ∧
      φ ∈ chart α ∧ φ ∉ (cl α S : Set U) := by
  simp [chartExcess, and_assoc]

/-- The obstruction set `Obs(A) = {(α, S, φ) : S ⊆ chart α, φ ∈ E_{α,S}}`
(`def:atlas-obstruction-set`). -/
def obstructionSet (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) : Set ((α : A) × Set.Iic (chart α) × U) :=
  {t | t.2.2 ∈ chartExcess chart cl hfin t.1 t.2.1}

/-- Definitional characterization of `obstructionSet`. -/
theorem obstructionSet_def (chart : A → Set U) (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) :
    obstructionSet chart cl hfin = {t | t.2.2 ∈ chartExcess chart cl hfin t.1 t.2.1} := by
  rfl

@[simp]
theorem mem_obstructionSet_iff {chart : A → Set U}
    {cl : ∀ α, ClosureOperator (Set.Iic (chart α))}
    {hfin : (atlasUniv chart).Finite} {t : (α : A) × Set.Iic (chart α) × U} :
    t ∈ obstructionSet chart cl hfin ↔
      t.2.2 ∈ (atlasClosure chart cl hfin
        ⟨(t.2.1 : Set U), t.2.1.2.trans (subset_atlasUniv chart t.1)⟩ : Set U) ∧
      t.2.2 ∈ chart t.1 ∧ t.2.2 ∉ (cl t.1 t.2.1 : Set U) :=
  mem_chartExcess_iff

/-- `chartExcess` vanishes at `(α, S)` iff `C_A(S) ∩ chart α = cl α S`. -/
theorem chartExcess_eq_empty_iff (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (α : A) (S : Set.Iic (chart α)) :
    chartExcess chart cl hfin α S = ∅ ↔
      (atlasClosure chart cl hfin
        ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) ∩ chart α =
        (cl α S : Set U) := by
  have hext : (cl α S : Set U) ⊆
      (atlasClosure chart cl hfin
        ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) :=
    extendsChartClosures_iff.mp (atlasClosure_extendsChartClosures chart cl hfin) α S
  constructor
  · intro hempty
    apply Set.Subset.antisymm
    · rintro φ ⟨hCA, hα⟩
      by_contra hcl
      have hmem : φ ∈ chartExcess chart cl hfin α S :=
        mem_chartExcess_iff.mpr ⟨hCA, hα, hcl⟩
      rw [hempty] at hmem
      exact hmem
    · intro φ hcl
      exact ⟨hext hcl, (cl α S).2 hcl⟩
  · intro heq
    rw [chartExcess, heq, sdiff_self]
    rfl

/-- `obstructionSet` is empty iff `chartExcess` vanishes for every chart `α` and local set `S`. -/
theorem obstructionSet_eq_empty_iff (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) :
    obstructionSet chart cl hfin = ∅ ↔
      ∀ (α : A) (S : Set.Iic (chart α)), chartExcess chart cl hfin α S = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, obstructionSet, Set.mem_ofPred_eq, Sigma.forall,
    Prod.forall]

/-- Local-to-global obstruction criterion (`thm:complete-closure-atlas-obstruction`):
existence of a global conservative realization, conservativity of `C_A`, and emptiness of
`Obs(A)` are pairwise equivalent. -/
theorem local_to_global_obstruction_criterion (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) :
    ((∃ D, IsGlobalConservativeRealization chart cl D) ↔
        IsGlobalConservativeRealization chart cl (atlasClosure chart cl hfin)) ∧
      (IsGlobalConservativeRealization chart cl (atlasClosure chart cl hfin) ↔
        obstructionSet chart cl hfin = ∅) := by
  have h_ii_i : IsGlobalConservativeRealization chart cl (atlasClosure chart cl hfin) →
      ∃ D, IsGlobalConservativeRealization chart cl D :=
    fun h ↦ ⟨_, h⟩
  have h_i_iii : (∃ D, IsGlobalConservativeRealization chart cl D) →
      obstructionSet chart cl hfin = ∅ := by
    rintro ⟨D, hD⟩
    have hle := atlasClosure_le_of_extends chart cl hfin hD.extendsChartClosures
    ext ⟨α, S, φ⟩
    simp only [mem_obstructionSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hCA hα hcl
    have hDφ : φ ∈ (D ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) :=
      hle ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ hCA
    have hmem : φ ∈ (cl α S : Set U) := by
      rw [← hD α S]
      exact ⟨hDφ, hα⟩
    exact hcl hmem
  have h_iii_ii : obstructionSet chart cl hfin = ∅ →
      IsGlobalConservativeRealization chart cl (atlasClosure chart cl hfin) := by
    intro hobs α S
    rw [← chartExcess_eq_empty_iff chart cl hfin α S]
    exact (obstructionSet_eq_empty_iff chart cl hfin).mp hobs α S
  exact ⟨⟨fun h ↦ h_iii_ii (h_i_iii h), h_ii_i⟩, ⟨fun h ↦ h_i_iii (h_ii_i h), h_iii_ii⟩⟩

/-- Chart-restriction characterization (`thm:complete-closure-atlas-obstruction`): `C_A` is a
global conservative realization iff `C_A(S) ∩ chart α = cl α S` for all `α` and `S ⊆ chart α`. -/
theorem isGlobalConservativeRealization_atlasClosure_iff (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) :
    IsGlobalConservativeRealization chart cl (atlasClosure chart cl hfin) ↔
      ∀ (α : A) (S : Set.Iic (chart α)),
        (atlasClosure chart cl hfin
          ⟨(S : Set U), S.2.trans (subset_atlasUniv chart α)⟩ : Set U) ∩ chart α =
          (cl α S : Set U) :=
  Iff.rfl

/-- Direct equivalence between existence of a global conservative realization and emptiness of
`Obs(A)`. -/
theorem exists_globalConservativeRealization_iff_obstructionSet_eq_empty (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) :
    (∃ D, IsGlobalConservativeRealization chart cl D) ↔ obstructionSet chart cl hfin = ∅ :=
  (local_to_global_obstruction_criterion chart cl hfin).1.trans
    (local_to_global_obstruction_criterion chart cl hfin).2

end RealizationAndObstruction

section FiniteAlgorithmAndComplexity

variable {U A : Type*}

/-- Bounded fixed-point iteration modeling the `repeat ... until Y = X` loop of the finite
obstruction algorithm (`cor:finite-obstruction-algorithm`, Pseudocode Remark). -/
def iterateUntilFixed {α : Type*} [DecidableEq α] (f : α → α) : ℕ → α → α
  | 0, x => x
  | fuel + 1, x =>
    let y := f x
    if y = x then x else iterateUntilFixed f fuel y

/-- `iterateUntilFixed f fuel x` agrees with `f^[fuel] x`. -/
theorem iterateUntilFixed_eq_iterate {α : Type*} [DecidableEq α] (f : α → α) (fuel : ℕ) (x : α) :
    iterateUntilFixed f fuel x = f^[fuel] x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    simp only [iterateUntilFixed, Function.iterate_succ_apply]
    split_ifs with h
    · rw [h]
      exact (Function.iterate_fixed h fuel).symm
    · exact ih (f x)

/-- For `fuel ≥ |Σ_A| - |X|`, `iterateUntilFixed (atlasStep chart cl) fuel X` reaches `C_A(X)`. -/
theorem iterateUntilFixed_atlasStep_eq_atlasClosure_of_sub_le (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) [DecidableEq (Set.Iic (atlasUniv chart))]
    (X : Set.Iic (atlasUniv chart)) {fuel : ℕ}
    (hfuel : (atlasUniv chart).ncard - (X : Set U).ncard ≤ fuel) :
    iterateUntilFixed (atlasStep chart cl) fuel X = atlasClosure chart cl hfin X := by
  obtain ⟨N, hNle, -, hconst, hUnion⟩ := exists_stabilize_atlasStep chart cl hfin X
  rw [iterateUntilFixed_eq_iterate, hconst fuel (hNle.trans hfuel)]
  apply Subtype.ext
  simpa [coe_atlasClosure] using hUnion.symm

/-- For `fuel ≥ |Σ_A|`, `iterateUntilFixed (atlasStep chart cl) fuel X` equals `C_A(X)`. -/
theorem iterateUntilFixed_atlasStep_eq_atlasClosure (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) [DecidableEq (Set.Iic (atlasUniv chart))]
    (X : Set.Iic (atlasUniv chart)) {fuel : ℕ} (hfuel : (atlasUniv chart).ncard ≤ fuel) :
    iterateUntilFixed (atlasStep chart cl) fuel X = atlasClosure chart cl hfin X :=
  iterateUntilFixed_atlasStep_eq_atlasClosure_of_sub_le chart cl hfin X
    ((Nat.sub_le _ _).trans hfuel)

/-- Embed a finite subset `S : Finset (chart α)` into `Set.Iic (chart α)`. -/
def finsetToIic {chart : A → Set U} {α : A} (S : Finset (chart α)) : Set.Iic (chart α) :=
  ⟨Subtype.val '' (S : Set (chart α)), Subtype.coe_image_subset (chart α) (S : Set (chart α))⟩

@[simp]
theorem coe_finsetToIic {chart : A → Set U} {α : A} (S : Finset (chart α)) :
    (finsetToIic S : Set U) = Subtype.val '' (S : Set (chart α)) := by rfl

/-- Membership characterization for `finsetToIic`. -/
theorem mem_finsetToIic_iff {chart : A → Set U} {α : A} {S : Finset (chart α)} {x : U} :
    x ∈ (finsetToIic S : Set U) ↔ ∃ y ∈ S, (y : U) = x := Iff.rfl

/-- Finite representation of `chart α` as a `Finset U`. -/
def chartFinset (chart : A → Set U) (α : A) [Fintype (chart α)] : Finset U :=
  (Finset.univ : Finset (chart α)).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
theorem coe_chartFinset (chart : A → Set U) (α : A) [Fintype (chart α)] :
    (chartFinset chart α : Set U) = chart α := by ext x; simp [chartFinset]

@[simp]
theorem mem_chartFinset_iff {chart : A → Set U} {α : A} [Fintype (chart α)] {x : U} :
    x ∈ chartFinset chart α ↔ x ∈ chart α := by simp [chartFinset]

/-- Finite representation of the global universe `Σ_A = ⋃ α, chart α` as a `Finset U`. -/
def atlasUnivFinset (chart : A → Set U) [DecidableEq U] [Fintype A] [∀ α, Fintype (chart α)] :
    Finset U :=
  Finset.univ.biUnion fun α ↦ chartFinset chart α

@[simp]
theorem coe_atlasUnivFinset (chart : A → Set U) [DecidableEq U] [Fintype A]
    [∀ α, Fintype (chart α)] :
    (atlasUnivFinset chart : Set U) = atlasUniv chart := by ext x; simp [atlasUnivFinset]

theorem atlasUnivFinset_card_eq_ncard (chart : A → Set U) [DecidableEq U] [Fintype A]
    [∀ α, Fintype (chart α)] :
    (atlasUnivFinset chart).card = (atlasUniv chart).ncard := by
  rw [← Set.ncard_coe_finset, coe_atlasUnivFinset]

/-- Computable single step `G_A(X)` on `Finset U` given computable local closures `clFun`. -/
def atlasStepFinset (chart : A → Set U) [DecidableEq U] [Fintype A] [∀ α, Fintype (chart α)]
    (clFun : ∀ α, Finset (chart α) → Finset (chart α)) (X : Finset U) : Finset U :=
  X ∪ Finset.univ.biUnion fun α ↦
    (clFun α ((Finset.univ : Finset (chart α)).filter fun y ↦ (y : U) ∈ X)).map
      ⟨Subtype.val, Subtype.val_injective⟩

/-- Computable atlas closure `C_A(S)` on `Finset U` via bounded fixed-point iteration of
`atlasStepFinset`. -/
def atlasClosureFinset (chart : A → Set U) [DecidableEq U] [Fintype A] [∀ α, Fintype (chart α)]
    (clFun : ∀ α, Finset (chart α) → Finset (chart α)) (α : A) (S : Finset (chart α)) :
    Finset U :=
  iterateUntilFixed (atlasStepFinset chart clFun) (atlasUnivFinset chart).card
    (S.map ⟨Subtype.val, Subtype.val_injective⟩)

/-- Computable chart excess `E_{α,S}` as a `Finset U`. -/
def chartExcessFinset (chart : A → Set U) [DecidableEq U] [Fintype A] [∀ α, Fintype (chart α)]
    (clFun : ∀ α, Finset (chart α) → Finset (chart α)) (α : A) (S : Finset (chart α)) :
    Finset U :=
  (atlasClosureFinset chart clFun α S ∩ chartFinset chart α) \
    (clFun α S).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Computable obstruction algorithm (`cor:finite-obstruction-algorithm`, Pseudocode Remark)
enumerating all `(α, S, φ)` with `S : Finset (chart α)` and `φ ∈ E_{α,S}`. -/
def computeObstructionFinset (chart : A → Set U) [DecidableEq U] [DecidableEq A] [Fintype A]
    [∀ α, Fintype (chart α)] (clFun : ∀ α, Finset (chart α) → Finset (chart α)) :
    Finset ((α : A) × Finset (chart α) × U) :=
  Finset.univ.biUnion fun α : A ↦
    Finset.univ.biUnion fun S : Finset (chart α) ↦
      (chartExcessFinset chart clFun α S).image fun φ ↦ ⟨α, S, φ⟩

private lemma coe_atlasStepFinset_eq (chart : A → Set U) [DecidableEq U] [Fintype A]
    [∀ α, Fintype (chart α)] (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (clFun : ∀ α, Finset (chart α) → Finset (chart α))
    (hcl : ∀ (α : A) (S : Finset (chart α)) (x : chart α),
      x ∈ clFun α S ↔ (x : U) ∈ (cl α (finsetToIic S) : Set U))
    (X : Finset U) (hX : (X : Set U) ⊆ atlasUniv chart) :
    (atlasStepFinset chart clFun X : Set U) =
      (atlasStep chart cl ⟨(X : Set U), hX⟩ : Set U) := by
  ext x
  simp only [atlasStepFinset, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ,
    Set.mem_univ, Set.iUnion_true, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_union,
    Set.mem_iUnion, Set.mem_image, Finset.mem_coe, mem_atlasStep_iff]
  refine or_congr_right (exists_congr fun α ↦ ?_)
  have hS : finsetToIic ((Finset.univ : Finset (chart α)).filter fun y ↦ (y : U) ∈ X) =
      ⟨(X : Set U) ∩ chart α, Set.inter_subset_right⟩ := by
    apply Subtype.ext
    ext z
    simp [finsetToIic]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hcl] at hy
    rwa [hS] at hy
  · intro hx
    have hxα : x ∈ chart α := (cl α _).2 hx
    refine ⟨⟨x, hxα⟩, ?_, rfl⟩
    rw [hcl, hS]
    exact hx

private lemma coe_iterate_atlasStepFinset_eq (chart : A → Set U) [DecidableEq U] [Fintype A]
    [∀ α, Fintype (chart α)] (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (clFun : ∀ α, Finset (chart α) → Finset (chart α))
    (hcl : ∀ (α : A) (S : Finset (chart α)) (x : chart α),
      x ∈ clFun α S ↔ (x : U) ∈ (cl α (finsetToIic S) : Set U))
    (X : Finset U) (hX : (X : Set U) ⊆ atlasUniv chart) (n : ℕ) :
    (((atlasStepFinset chart clFun)^[n] X : Finset U) : Set U) =
      ((atlasStep chart cl)^[n] ⟨(X : Set U), hX⟩ : Set U) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep_sub : ((atlasStepFinset chart clFun X : Finset U) : Set U) ⊆ atlasUniv chart := by
      rw [coe_atlasStepFinset_eq chart cl clFun hcl X hX]
      exact (atlasStep chart cl ⟨(X : Set U), hX⟩).2
    rw [ih (atlasStepFinset chart clFun X) hstep_sub]
    congr 2
    apply Subtype.ext
    exact coe_atlasStepFinset_eq chart cl clFun hcl X hX

private lemma coe_atlasClosureFinset_eq (chart : A → Set U) [DecidableEq U] [Fintype A]
    [∀ α, Fintype (chart α)] (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite)
    (clFun : ∀ α, Finset (chart α) → Finset (chart α))
    (hcl : ∀ (α : A) (S : Finset (chart α)) (x : chart α),
      x ∈ clFun α S ↔ (x : U) ∈ (cl α (finsetToIic S) : Set U))
    (α : A) (S : Finset (chart α)) :
    (atlasClosureFinset chart clFun α S : Set U) =
      (atlasClosure chart cl hfin
        ⟨(finsetToIic S : Set U), (finsetToIic S).2.trans (subset_atlasUniv chart α)⟩ : Set U) := by
  let S₀ : Finset U := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS₀ : (S₀ : Set U) = (finsetToIic S : Set U) := by
    ext x
    simp [S₀, finsetToIic]
  have hS₀_sub : (S₀ : Set U) ⊆ atlasUniv chart := by
    rw [hS₀]
    exact (finsetToIic S).2.trans (subset_atlasUniv chart α)
  rw [atlasClosureFinset, iterateUntilFixed_eq_iterate,
    coe_iterate_atlasStepFinset_eq chart cl clFun hcl S₀ hS₀_sub,
    atlasClosure_eq_iterate_card chart cl hfin, atlasUnivFinset_card_eq_ncard]
  congr 2
  exact Subtype.ext hS₀

/-- Soundness and completeness of `computeObstructionFinset` with respect to `obstructionSet`
(`cor:finite-obstruction-algorithm`). -/
theorem mem_computeObstructionFinset_iff (chart : A → Set U) [DecidableEq U] [DecidableEq A]
    [Fintype A] [∀ α, Fintype (chart α)] (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite)
    (clFun : ∀ α, Finset (chart α) → Finset (chart α))
    (hcl : ∀ (α : A) (S : Finset (chart α)) (x : chart α),
      x ∈ clFun α S ↔ (x : U) ∈ (cl α (finsetToIic S) : Set U))
    (t : (α : A) × Finset (chart α) × U) :
    t ∈ computeObstructionFinset chart clFun ↔
      (⟨t.1, finsetToIic t.2.1, t.2.2⟩ : (α : A) × Set.Iic (chart α) × U) ∈
        obstructionSet chart cl hfin := by
  rcases t with ⟨α, S, φ⟩
  simp only [computeObstructionFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨α', S', φ', hφ', hEq⟩
    cases hEq
    rw [← Finset.mem_coe, chartExcessFinset, Finset.coe_sdiff, Finset.coe_inter,
      coe_chartFinset, coe_atlasClosureFinset_eq chart cl hfin clFun hcl] at hφ'
    rw [mem_obstructionSet_iff]
    refine ⟨hφ'.1.1, hφ'.1.2, ?_⟩
    intro hclφ
    apply hφ'.2
    rw [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image]
    refine ⟨⟨φ, hφ'.1.2⟩, ?_, rfl⟩
    rw [Finset.mem_coe, hcl]
    exact hclφ
  · intro hobs
    rw [mem_obstructionSet_iff] at hobs
    refine ⟨α, S, φ, ?_, rfl⟩
    rw [← Finset.mem_coe, chartExcessFinset, Finset.coe_sdiff, Finset.coe_inter,
      coe_chartFinset, coe_atlasClosureFinset_eq chart cl hfin clFun hcl]
    refine ⟨⟨hobs.1, hobs.2.1⟩, ?_⟩
    rw [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image]
    rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_coe, hcl] at hy
    exact hobs.2.2 hy

/-- `computeObstructionFinset chart clFun` is empty iff `obstructionSet chart cl hfin` is empty. -/
theorem computeObstructionFinset_eq_empty_iff (chart : A → Set U) [DecidableEq U] [DecidableEq A]
    [Fintype A] [∀ α, Fintype (chart α)] (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite)
    (clFun : ∀ α, Finset (chart α) → Finset (chart α))
    (hcl : ∀ (α : A) (S : Finset (chart α)) (x : chart α),
      x ∈ clFun α S ↔ (x : U) ∈ (cl α (finsetToIic S) : Set U)) :
    computeObstructionFinset chart clFun = ∅ ↔ obstructionSet chart cl hfin = ∅ := by
  classical
  simp only [Finset.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem, Sigma.forall,
    Prod.forall, mem_computeObstructionFinset_iff chart cl hfin clFun hcl]
  constructor
  · intro h α S φ
    let Sfin : Finset (chart α) := (Finset.univ : Finset (chart α)).filter fun y ↦ (y : U) ∈ S.1
    have hS : finsetToIic Sfin = S := by
      apply Subtype.ext
      ext x
      simp only [coe_finsetToIic, Sfin, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨S.2 hx, hx⟩⟩
    simpa [hS] using h α Sfin φ
  · intro h α S φ
    exact h α (finsetToIic S) φ

/-- Decidable realizability criterion (`cor:finite-obstruction-algorithm`): a finite closure
atlas admits a global conservative realization iff `computeObstructionFinset` returns `∅`. -/
theorem exists_globalConservativeRealization_iff_computeObstructionFinset_eq_empty
    (chart : A → Set U) [DecidableEq U] [DecidableEq A] [Fintype A] [∀ α, Fintype (chart α)]
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (hfin : (atlasUniv chart).Finite)
    (clFun : ∀ α, Finset (chart α) → Finset (chart α))
    (hcl : ∀ (α : A) (S : Finset (chart α)) (x : chart α),
      x ∈ clFun α S ↔ (x : U) ∈ (cl α (finsetToIic S) : Set U)) :
    (∃ D, IsGlobalConservativeRealization chart cl D) ↔
      computeObstructionFinset chart clFun = ∅ :=
  (exists_globalConservativeRealization_iff_obstructionSet_eq_empty chart cl hfin).trans
    (computeObstructionFinset_eq_empty_iff chart cl hfin clFun hcl).symm

/-- Total number of local subsets `(α, S)` with `S ⊆ chart α` tested by the finite obstruction
algorithm (`∑_{α ∈ A} 2^{|Σ_α|}`). -/
theorem card_sigma_powerset_eq (A : Type*) [Fintype A] (chart : A → Set U)
    [∀ α, Fintype (chart α)] :
    Fintype.card ((α : A) × Finset (chart α)) = ∑ α : A, 2 ^ Fintype.card (chart α) := by
  simp [Fintype.card_sigma, Fintype.card_finset]

/-- Minimal number of `G_A` step applications required for `(atlasStep chart cl)^[N] X` to
stabilize (`Nat.find` on `exists_stabilize_atlasStep`). -/
noncomputable def stabilizationSteps (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (X : Set.Iic (atlasUniv chart)) : ℕ := by
  classical
  exact Nat.find (p := fun N ↦ (atlasStep chart cl)^[N + 1] X = (atlasStep chart cl)^[N] X)
    (by
      obtain ⟨N, -, hstep, -⟩ := exists_stabilize_atlasStep chart cl hfin X
      exact ⟨N, hstep⟩)

/-- Each local subset `X` stabilizes in at most `|Σ_A| - |X|` strict growth stages. -/
theorem stabilizationSteps_le (chart : A → Set U)
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α)))
    (hfin : (atlasUniv chart).Finite) (X : Set.Iic (atlasUniv chart)) :
    stabilizationSteps chart cl hfin X ≤ (atlasUniv chart).ncard - (X : Set U).ncard := by
  classical
  obtain ⟨N, hNle, hstep, -⟩ := exists_stabilize_atlasStep chart cl hfin X
  exact (Nat.find_min' _ hstep).trans hNle

/-- General global step-count bound (Finite complexity Remark): if each local subset `(α, S)`
requires at most `|Σ_A| - |S|` steps, total rounds are bounded by `|Σ_A| ∑_{α ∈ A} 2^{|Σ_α|}`. -/
theorem sum_stabilization_steps_le (chart : A → Set U) [Fintype A] [∀ α, Fintype (chart α)]
    (steps : (α : A) × Finset (chart α) → ℕ)
    (hsteps : ∀ p : (α : A) × Finset (chart α),
      steps p ≤ (atlasUniv chart).ncard - p.2.card) :
    (∑ p : (α : A) × Finset (chart α), steps p) ≤
      (atlasUniv chart).ncard * ∑ α : A, 2 ^ Fintype.card (chart α) := by
  calc
    (∑ p : (α : A) × Finset (chart α), steps p)
        ≤ ∑ _p : (α : A) × Finset (chart α), (atlasUniv chart).ncard :=
          Finset.sum_le_sum fun p _ ↦ (hsteps p).trans (Nat.sub_le _ _)
    _ = Fintype.card ((α : A) × Finset (chart α)) * (atlasUniv chart).ncard := by
          simp
    _ = (atlasUniv chart).ncard * ∑ α : A, 2 ^ Fintype.card (chart α) := by
          rw [card_sigma_powerset_eq, Nat.mul_comm]

/-- Global iteration round bound for `stabilizationSteps` (Finite complexity Remark):
`∑_{(α, S)} stabilizationSteps(S) ≤ |Σ_A| ∑_{α ∈ A} 2^{|Σ_α|}`. -/
theorem total_atlasStep_rounds_le (chart : A → Set U) [Fintype A] [∀ α, Fintype (chart α)]
    (cl : ∀ α, ClosureOperator (Set.Iic (chart α))) (hfin : (atlasUniv chart).Finite) :
    (∑ p : (α : A) × Finset (chart α),
      stabilizationSteps chart cl hfin
        ⟨(finsetToIic p.2 : Set U), (finsetToIic p.2).2.trans (subset_atlasUniv chart p.1)⟩) ≤
      (atlasUniv chart).ncard * ∑ α : A, 2 ^ Fintype.card (chart α) := by
  refine sum_stabilization_steps_le chart _ fun p ↦ ?_
  have hncard : (finsetToIic p.2 : Set U).ncard = p.2.card := by
    have himg : (finsetToIic p.2 : Set U) =
        ((p.2.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset U) : Set U) := by
      ext x
      simp [finsetToIic]
    rw [himg, Set.ncard_coe_finset, Finset.card_map]
  rw [← hncard]
  exact stabilizationSteps_le chart cl hfin
    ⟨(finsetToIic p.2 : Set U), (finsetToIic p.2).2.trans (subset_atlasUniv chart p.1)⟩

end FiniteAlgorithmAndComplexity

section Counterexample

/-- Three-chart index type `{pq, qr, pr}` for `ex:pairwise-compatible-atlas-not-realizable`. -/
inductive ObsChart : Type
  | pq
  | qr
  | pr
  deriving DecidableEq, Repr

instance : Fintype ObsChart where
  elems := {.pq, .qr, .pr}
  complete α := by cases α <;> simp

private def obsRuleFun (L : Set ThreeSent) (a b : ThreeSent) (hb : b ∈ L)
    (S : Set.Iic L) : Set.Iic L :=
  ⟨{x | x ∈ (S : Set ThreeSent) ∨ (a ∈ (S : Set ThreeSent) ∧ x = b)}, by
    intro x hx
    rcases hx with hxS | ⟨_, rfl⟩
    · exact S.2 hxS
    · exact hb⟩

private def obsRuleClosure (L : Set ThreeSent) (a b : ThreeSent) (hb : b ∈ L) :
    ClosureOperator (Set.Iic L) :=
  ClosureOperator.mk' (obsRuleFun L a b hb)
    (fun _ _ hST _ hx ↦ hx.elim (fun h ↦ Or.inl (hST h)) (fun ⟨ha, hx⟩ ↦ Or.inr ⟨hST ha, hx⟩))
    (fun _ _ hx ↦ Or.inl hx)
    (fun _ _ hx ↦ by
      rcases hx with hx1 | ⟨ha1, rfl⟩
      · exact hx1
      · rcases ha1 with haS | ⟨haS, _⟩
        · exact Or.inr ⟨haS, rfl⟩
        · exact Or.inr ⟨haS, rfl⟩)

/-- Chart universes `Σ_{pq} = {p, q}`, `Σ_{qr} = {q, r}`, `Σ_{pr} = {p, r}` for
`ex:pairwise-compatible-atlas-not-realizable`. -/
def obsCharts : ObsChart → Set ThreeSent
  | .pq => {.p, .q}
  | .qr => {.q, .r}
  | .pr => {.p, .r}

@[simp] theorem obsCharts_pq : obsCharts .pq = {.p, .q} := by rfl
@[simp] theorem obsCharts_qr : obsCharts .qr = {.q, .r} := by rfl
@[simp] theorem obsCharts_pr : obsCharts .pr = {.p, .r} := by rfl

@[simp]
theorem atlasUniv_obsCharts : atlasUniv obsCharts = Set.univ := by
  apply Set.eq_univ_of_forall; intro x; rw [mem_atlasUniv_iff]
  cases x with
  | p => exact ⟨.pq, by simp⟩
  | q => exact ⟨.pq, by simp⟩
  | r => exact ⟨.qr, by simp⟩

/-- Finiteness of `atlasUniv obsCharts`. -/
theorem atlasUniv_obsCharts_finite : (atlasUniv obsCharts).Finite :=
  atlasUniv_finite fun α ↦ Set.toFinite (obsCharts α)

/-- Local chart closures for `ex:pairwise-compatible-atlas-not-realizable`: `p ⊢_{pq} q`,
`q ⊢_{qr} r`, and identity closure on `{p, r}`. -/
def obsChartCl : ∀ α : ObsChart, ClosureOperator (Set.Iic (obsCharts α))
  | .pq => obsRuleClosure (obsCharts .pq) .p .q (by simp)
  | .qr => obsRuleClosure (obsCharts .qr) .q .r (by simp)
  | .pr => ClosureOperator.id (Set.Iic (obsCharts .pr))

@[simp]
theorem mem_obsChartCl_pq_iff (S : Set.Iic (obsCharts .pq)) (x : ThreeSent) :
    x ∈ (obsChartCl .pq S : Set ThreeSent) ↔
      x ∈ (S : Set ThreeSent) ∨ (ThreeSent.p ∈ (S : Set ThreeSent) ∧ x = .q) := by rfl

@[simp]
theorem mem_obsChartCl_qr_iff (S : Set.Iic (obsCharts .qr)) (x : ThreeSent) :
    x ∈ (obsChartCl .qr S : Set ThreeSent) ↔
      x ∈ (S : Set ThreeSent) ∨ (ThreeSent.q ∈ (S : Set ThreeSent) ∧ x = .r) := by rfl

@[simp]
theorem coe_obsChartCl_pr (S : Set.Iic (obsCharts .pr)) :
    (obsChartCl .pr S : Set ThreeSent) = (S : Set ThreeSent) := by rfl

/-- Pairwise overlaps in `ex:pairwise-compatible-atlas-not-realizable` are singletons
`Σ_{pq} ∩ Σ_{qr} = {q}`, `Σ_{qr} ∩ Σ_{pr} = {r}`, and `Σ_{pq} ∩ Σ_{pr} = {p}`. -/
theorem obsCharts_overlaps :
    overlapLang obsCharts .pq .qr = {.q} ∧
    overlapLang obsCharts .qr .pr = {.r} ∧
    overlapLang obsCharts .pq .pr = {.p} := by
  rw [overlapLang_def, overlapLang_def, overlapLang_def]
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> cases x <;> simp

private lemma obsChartCl_inter_overlap_eq {α β : ObsChart} (hne : α ≠ β)
    (S : Set.Iic (overlapLang obsCharts α β)) :
    (obsChartCl α ⟨(S : Set ThreeSent),
      S.2.trans ((overlapLang_def obsCharts α β).le.trans Set.inter_subset_left)⟩ :
        Set ThreeSent) ∩ overlapLang obsCharts α β = (S : Set ThreeSent) := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(obsChartCl α).le_closure _ hx, S.2 hx⟩⟩
  rintro ⟨hxcl, hxov⟩
  have hxov' : x ∈ obsCharts α ∩ obsCharts β := by rwa [← overlapLang_def]
  cases α <;> cases β
  · exact absurd rfl hne
  · rw [mem_obsChartCl_pq_iff] at hxcl
    rcases hxcl with hxS | ⟨hpS, rfl⟩
    · exact hxS
    · have hpov : ThreeSent.p ∈ obsCharts .pq ∩ obsCharts .qr := by
        rw [← overlapLang_def]; exact S.2 hpS
      simp at hpov
  · rw [mem_obsChartCl_pq_iff] at hxcl
    rcases hxcl with hxS | ⟨_, rfl⟩
    · exact hxS
    · simp at hxov'
  · rw [mem_obsChartCl_qr_iff] at hxcl
    rcases hxcl with hxS | ⟨_, rfl⟩
    · exact hxS
    · simp at hxov'
  · exact absurd rfl hne
  · rw [mem_obsChartCl_qr_iff] at hxcl
    rcases hxcl with hxS | ⟨hqS, rfl⟩
    · exact hxS
    · have hqov : ThreeSent.q ∈ obsCharts .qr ∩ obsCharts .pr := by
        rw [← overlapLang_def]; exact S.2 hqS
      simp at hqov
  · exact hxcl
  · exact hxcl
  · exact absurd rfl hne

/-- Pairwise overlap compatibility in `ex:pairwise-compatible-atlas-not-realizable`: for any
distinct charts `α ≠ β`, restricting either adjacent chart closure to the singleton overlap
`Σ_{αβ}` yields the identity closure on `Σ_{αβ}`. -/
theorem obsCharts_pairwise_compatible {α β : ObsChart} (hne : α ≠ β)
    (S : Set.Iic (overlapLang obsCharts α β)) :
    (obsChartCl α ⟨(S : Set ThreeSent),
      S.2.trans ((overlapLang_def obsCharts α β).le.trans Set.inter_subset_left)⟩ :
        Set ThreeSent) ∩ overlapLang obsCharts α β = (S : Set ThreeSent) ∧
    (obsChartCl β ⟨(S : Set ThreeSent),
      S.2.trans ((overlapLang_def obsCharts α β).le.trans Set.inter_subset_right)⟩ :
        Set ThreeSent) ∩ overlapLang obsCharts α β = (S : Set ThreeSent) := by
  refine ⟨obsChartCl_inter_overlap_eq hne S, ?_⟩
  have hsym : overlapLang obsCharts α β = overlapLang obsCharts β α := by
    rw [overlapLang_def, overlapLang_def, Set.inter_comm]
  let S' : Set.Iic (overlapLang obsCharts β α) := ⟨(S : Set ThreeSent), hsym ▸ S.2⟩
  simpa [S', hsym] using obsChartCl_inter_overlap_eq hne.symm S'

/-- Multi-chart propagation in `ex:pairwise-compatible-atlas-not-realizable`
(`fig:chart-visible-obstruction`): starting from `X₀ = {p}`, `G_A({p}) = {p, q}`,
`G_A²({p}) = {p, q, r}`, and `C_A({p}) = {p, q, r}`. -/
theorem obsCharts_propagation_p :
    let X₀ : Set.Iic (atlasUniv obsCharts) :=
      ⟨{.p}, by rw [atlasUniv_obsCharts]; exact Set.subset_univ _⟩
    (atlasStep obsCharts obsChartCl X₀ : Set ThreeSent) = {.p, .q} ∧
    ((atlasStep obsCharts obsChartCl)^[2] X₀ : Set ThreeSent) = {.p, .q, .r} ∧
    (atlasClosure obsCharts obsChartCl atlasUniv_obsCharts_finite X₀ : Set ThreeSent) =
      {.p, .q, .r} := by
  intro X₀
  have h1 : (atlasStep obsCharts obsChartCl X₀ : Set ThreeSent) = {.p, .q} := by
    ext x
    rw [mem_atlasStep_iff]
    cases x <;> constructor <;> intro h
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr ⟨.pq, by simp [X₀]⟩
    · rcases h with hp | ⟨α, hα⟩
      · cases hp
      · cases α <;> simp [X₀] at hα
    · rcases h with h1 | h2 <;> cases ‹_›
  have hstep2 : (atlasStep obsCharts obsChartCl)^[2] X₀ =
      atlasStep obsCharts obsChartCl (atlasStep obsCharts obsChartCl X₀) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
  have h2 : ((atlasStep obsCharts obsChartCl)^[2] X₀ : Set ThreeSent) = {.p, .q, .r} := by
    rw [hstep2]
    ext x
    rw [mem_atlasStep_iff]
    cases x <;> constructor <;> intro h
    · exact Or.inl rfl
    · exact Or.inl (h1 ▸ Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (h1 ▸ Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · refine Or.inr ⟨.qr, ?_⟩
      rw [mem_obsChartCl_qr_iff]
      right
      refine ⟨?_, rfl⟩
      change ThreeSent.q ∈
        (atlasStep obsCharts obsChartCl X₀ : Set ThreeSent) ∩ obsCharts .qr
      rw [h1]; simp
  refine ⟨h1, h2, ?_⟩
  apply Set.Subset.antisymm
  · intro x _; cases x <;> simp
  · intro x hx
    rw [← h2] at hx
    exact iterate_atlasStep_le_atlasClosure obsCharts obsChartCl
      atlasUniv_obsCharts_finite X₀ 2 hx

/-- Chart restriction vs local closure on `Σ_{pr}` at `{p}`:
`C_A({p}) ∩ Σ_{pr} = {p, r}` while `cl_{pr}({p}) = {p}`. -/
theorem obsCharts_closure_inter_pr :
    let Sp : Set.Iic (obsCharts .pr) := ⟨{.p}, Set.singleton_subset_iff.mpr (by simp)⟩
    (atlasClosure obsCharts obsChartCl atlasUniv_obsCharts_finite
      ⟨(Sp : Set ThreeSent), Sp.2.trans (subset_atlasUniv obsCharts .pr)⟩ : Set ThreeSent) ∩
      obsCharts .pr = {.p, .r} ∧
    (obsChartCl .pr Sp : Set ThreeSent) = {.p} := by
  intro Sp
  refine ⟨?_, rfl⟩
  rw [obsCharts_propagation_p.2.2]
  ext x; cases x <;> simp

/-- Explicit chart-visible obstruction witness `(pr, {p}, r) ∈ Obs(A)`
(`ex:pairwise-compatible-atlas-not-realizable`, `fig:chart-visible-obstruction`). -/
theorem obsCharts_witness_mem_obstructionSet :
    (⟨.pr, ⟨{.p}, Set.singleton_subset_iff.mpr (by simp)⟩, .r⟩ :
      (α : ObsChart) × Set.Iic (obsCharts α) × ThreeSent) ∈
      obstructionSet obsCharts obsChartCl atlasUniv_obsCharts_finite := by
  rw [mem_obstructionSet_iff]
  refine ⟨?_, by simp, by simp⟩
  rw [obsCharts_propagation_p.2.2]
  simp

/-- The obstruction set of `obsCharts` is non-empty. -/
theorem obsCharts_obstructionSet_ne_empty :
    obstructionSet obsCharts obsChartCl atlasUniv_obsCharts_finite ≠ ∅ := by
  intro hempty
  have hw := obsCharts_witness_mem_obstructionSet
  rw [hempty] at hw
  exact hw

/-- Non-realizability (`ex:pairwise-compatible-atlas-not-realizable`): despite pairwise overlap
compatibility on all singleton overlaps, `obsCharts` has no global conservative realization. -/
theorem obsCharts_not_realizable :
    ¬ ∃ D, IsGlobalConservativeRealization obsCharts obsChartCl D := by
  rw [exists_globalConservativeRealization_iff_obstructionSet_eq_empty obsCharts obsChartCl
    atlasUniv_obsCharts_finite]
  exact obsCharts_obstructionSet_ne_empty

end Counterexample

end Papers.arxiv_2606_24909
