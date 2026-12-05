module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07097.OMinimalVC
public import PaperLib.Analysis.AnalyticOMinimality.OpenProjections
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.McDiarmid.Basic

/-!
# Borel Measurability of Definable Objects, Double-Sample Symmetrization, and i.i.d. Law Transfer

Formalizes the measure-theoretic and probabilistic symmetrization backbone supporting the finite
sample complexity bounds of Kratsios, Cousins, Sáez de Ocáriz Borde, Kim, and Brugiapaglia
(`arXiv:2605.07097v1`):

1. **Borel measurability of o-minimal definable sets and maps**: every `C^k` smooth cell is locally
   closed and hence Borel measurable; by finite `C⁰` cell decomposition, every `S`-definable set,
   every indicator-extended `S`-definable function or map, every fixed-parameter slice on
   `jointDomain Set.univ X`, and the double-sample bad discrepancy locus `doubleSampleBadSet` are
   Borel measurable.
2. **Rademacher law, McDiarmid/Hoeffding concentration, and double-sample symmetrization**: defines
   the symmetric discrete Rademacher sign measure `radSignMeasure` on `ℤˣ`, derives the centered
   McDiarmid tail bound and Rademacher sum Hoeffding bound via
   `TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin`, proves the Chebyshev
   ghost-sample slice bound `doubleSampleChebyshevSlice`, and proves the full definable
   double-sample Rademacher symmetrization theorem `definable_doubleSample_symmetrization_le`.
3. **i.i.d. random-variable law bridge**: lifts measurable product-measure guarantees on
   `Measure.pi (fun _ : Fin N ↦ P)` to arbitrary probability spaces `(Ω, μ)` carrying i.i.d.
   random variables `Z` with `HasLaw (Z i) P μ` (`iid_measureReal_event_ge` and
   `iid_seq_measureReal_event_ge`).

## Main declarations

- **Definable Borel measurability**: `measurableSet_of_isSmoothCell`,
  `measurableSet_of_isDefinable`, `measurable_of_isDefinableFun_univ`,
  `measurable_of_isDefinableFun`, `measurable_slice_of_isDefinableFun`,
  `measurable_of_isDefinableMap`, `measurable_of_isDefinableMap_univ`,
  `singleSampleHomeomorph`, `doubleSampleHomeomorph`, `doubleSampleBadSet`,
  `isDefinable_doubleSampleBadSet`, `measurableSet_doubleSampleBadSet`.
- **Rademacher & symmetrization bounds**: `radSignMeasure`,
  `instIsProbabilityMeasureRadSignMeasure`, `integral_radSignMeasure`,
  `integral_radSignMeasure_pi_eq_expect`, `rademacher_mcDiarmid_tail_fin`,
  `rademacher_sum_hoeffding`, `empiricalExpectation_chebyshev_half`, `doubleSampleChebyshevSlice`,
  `definable_doubleSample_symmetrization_le`,
  `definable_doubleSample_symmetrization_measureReal_ge`.
- **i.i.d. law transfer**: `iid_measureReal_event_ge`, `iid_seq_measureReal_event_ge`,
  `definable_iid_symmetrization_ge`, `definable_iid_seq_symmetrization_ge`.

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - Borel measurability of definable functions and uniform-deviation projections (`Lemmas 3.1/B.4`
    permissibility via o-minimal cell decomposition and quantifier elimination).
  - Double-sample ghost-sample symmetrization, Chebyshev slice argument, coordinate-swap sign
    randomization, and Rademacher Hoeffding tail (`thrm:class`, `thrm:class___generalized`,
    `lem:Pd_2_Gen`, `thrm:definability__2__generalizability___regression`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open MeasureTheory Set Function
open Real (OMinimalStructure)
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Borel Measurability of O-Minimal Definable Sets, Functions, and Maps -/

/-- Every `C^k` smooth cell in `Fin n → ℝ` is locally closed and therefore Borel measurable. -/
theorem measurableSet_of_isSmoothCell {S : OMinimalStructure} {k n : ℕ}
    {τ : OMinimalStructure.CellType n} {C : Set (Fin n → ℝ)}
    (hC : S.IsSmoothCell k τ C) : MeasurableSet C := by
  obtain ⟨U, Z, hUo, hZc, rfl⟩ := Real.IsProjOpenCompact.isLocallyClosed_of_isSmoothCell hC
  exact hUo.measurableSet.inter hZc.measurableSet

/-- Every `S`-definable subset `A ⊆ Fin n → ℝ` is Borel measurable, via finite `C⁰` cell
decomposition. -/
theorem measurableSet_of_isDefinable {S : OMinimalStructure} {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : S.IsDefinable A) : MeasurableSet A := by
  classical
  obtain ⟨𝒟, h𝒟, hcompat⟩ := Real.OMinimalStructure.exists_cellPartition_zero
    ({A} : Finset (Set (Fin n → ℝ))) fun B hB ↦ by rwa [Finset.mem_singleton.mp hB]
  have hEq : A = ⋃ C ∈ 𝒟.filter (fun C ↦ C ⊆ A), C := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨C, ⟨_, hCA⟩, hxC⟩ ↦ hCA hxC⟩
    have hxU : x ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ Set.mem_univ x
    obtain ⟨C, hC𝒟, hxC⟩ := Set.mem_iUnion₂.mp hxU
    rcases hcompat C hC𝒟 A (Finset.mem_singleton_self A) with hCA | hdisj
    · exact ⟨C, ⟨hC𝒟, hCA⟩, hxC⟩
    · exact False.elim (Set.disjoint_left.mp hdisj hxC hx)
  rw [hEq]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun C hC ↦ ?_
  obtain ⟨_, hCcell⟩ := h𝒟.1 C (Finset.mem_filter.mp hC).1
  exact measurableSet_of_isSmoothCell hCcell

/-- Every globally `S`-definable real-valued function on `Fin n → ℝ` is Borel measurable. -/
theorem measurable_of_isDefinableFun_univ {S : OMinimalStructure} {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} (hg : S.IsDefinableFun Set.univ g) : Measurable g := by
  refine measurable_of_Ioi fun t ↦ measurableSet_of_isDefinable (S := S) ?_
  exact (OMinimalStructure.IsDefinable.lt_fun
    (OMinimalStructure.IsDefinableFun.const hg.definable_domain t) hg).of_eq
    (by ext x; simp)

/-- Every `S`-definable function `f` on `U ⊆ Fin n → ℝ` agrees on `U` with the globally Borel
measurable indicator extension `U.indicator f`. -/
theorem measurable_of_isDefinableFun {S : OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : S.IsDefinableFun U f) :
    Measurable (U.indicator f) := by
  have hUniv : S.IsDefinableFun (U ∪ Set.univ) (U.indicator f) :=
    hf.glue (OMinimalStructure.IsDefinableFun.const (OMinimalStructure.IsDefinable.univ S n) 0)
      (h := U.indicator f)
      (fun _ hx ↦ Set.indicator_of_mem hx f)
      (fun _ hx ↦ Set.indicator_of_notMem hx.2 f)
  rw [Set.union_eq_right.mpr (Set.subset_univ U)] at hUniv
  exact measurable_of_isDefinableFun_univ hUniv

/-- Fixing any parameter `θ ∈ X` in a function `g` definable on `jointDomain Set.univ X` yields a
Borel measurable slice `a ↦ g (Fin.append a θ)` on `Fin k → ℝ`. -/
theorem measurable_slice_of_isDefinableFun {S : OMinimalStructure} {k m : ℕ}
    {X : Set (Fin m → ℝ)} {g : (Fin (k + m) → ℝ) → ℝ}
    (hg : S.IsDefinableFun (jointDomain Set.univ X) g)
    {θ : Fin m → ℝ} (hθ : θ ∈ X) :
    Measurable (fun a : Fin k → ℝ ↦ g (Fin.append a θ)) := by
  have happ : Measurable (fun a : Fin k → ℝ ↦ Fin.append a θ) := by
    refine Measurable.of_eval fun r ↦ Fin.addCases ?_ ?_ r
    · intro i
      simpa only [Fin.append_left] using measurable_pi_apply i
    · intro j
      simpa only [Fin.append_right] using measurable_const
  have hEq : (fun a : Fin k → ℝ ↦ g (Fin.append a θ)) =
      (jointDomain Set.univ X).indicator g ∘ (fun a : Fin k → ℝ ↦ Fin.append a θ) := by
    ext a
    rw [Function.comp_apply,
      Set.indicator_of_mem (append_mem_jointDomain_iff.mpr ⟨Set.mem_univ a, hθ⟩)]
  rw [hEq]
  exact (measurable_of_isDefinableFun hg).comp happ

/-- Every coordinate `x ↦ f x i` of an `S`-definable map `f` on `U` has a Borel measurable
indicator extension `U.indicator (fun x ↦ f x i)`. -/
theorem measurable_coord_indicator_of_isDefinableMap {S : OMinimalStructure} {n k : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin k → ℝ)} (hf : S.IsDefinableMap U f)
    (i : Fin k) : Measurable (U.indicator (fun x ↦ f x i)) :=
  measurable_of_isDefinableFun (hf.2 i)

/-- Every `S`-definable map `f : (Fin n → ℝ) → (Fin k → ℝ)` on `U` has a Borel measurable
indicator extension `U.indicator f`. -/
theorem measurable_of_isDefinableMap {S : OMinimalStructure} {n k : ℕ}
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin k → ℝ)} (hf : S.IsDefinableMap U f) :
    Measurable (U.indicator f) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hEq : (fun x ↦ U.indicator f x i) = U.indicator (fun y ↦ f y i) := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hEq]
  exact measurable_coord_indicator_of_isDefinableMap hf i

/-- Every globally `S`-definable map `f : (Fin n → ℝ) → (Fin k → ℝ)` is Borel measurable. -/
theorem measurable_of_isDefinableMap_univ {S : OMinimalStructure} {n k : ℕ}
    {f : (Fin n → ℝ) → (Fin k → ℝ)} (hf : S.IsDefinableMap Set.univ f) : Measurable f := by
  simpa using measurable_of_isDefinableMap hf

/-- Canonical homeomorphism flattening a sample tuple `Fin N → Fin k → ℝ` into `Fin (N * k) → ℝ`. -/
def singleSampleHomeomorph (N k : ℕ) : (Fin N → Fin k → ℝ) ≃ₜ (Fin (N * k) → ℝ) where
  toFun z := fun idx ↦ z (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun v := fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv z := by ext i j; simp
  right_inv v := by ext idx; dsimp only; rw [Equiv.apply_symm_apply]
  continuous_toFun :=
    continuous_pi fun idx ↦ (continuous_apply _).comp (continuous_apply _)
  continuous_invFun :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply _

@[simp] theorem singleSampleHomeomorph_apply {N k : ℕ} (z : Fin N → Fin k → ℝ)
    (idx : Fin (N * k)) :
    singleSampleHomeomorph N k z idx =
      z (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

@[simp] theorem singleSampleHomeomorph_symm_apply {N k : ℕ} (v : Fin (N * k) → ℝ)
    (i : Fin N) (j : Fin k) :
    (singleSampleHomeomorph N k).symm v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- Canonical homeomorphism flattening a double sample `(z, z')` in
`(Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ)` into `Fin (N * k + N * k) → ℝ`. -/
def doubleSampleHomeomorph (N k : ℕ) :
    ((Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ)) ≃ₜ (Fin (N * k + N * k) → ℝ) where
  toFun p := Fin.append (singleSampleHomeomorph N k p.1) (singleSampleHomeomorph N k p.2)
  invFun w :=
    ((singleSampleHomeomorph N k).symm (OMinimalStructure.splitLeft w),
     (singleSampleHomeomorph N k).symm (OMinimalStructure.splitRight w))
  left_inv p := by
    ext i j <;> simp
  right_inv w := by
    dsimp only
    rw [(singleSampleHomeomorph N k).apply_symm_apply,
      (singleSampleHomeomorph N k).apply_symm_apply,
      OMinimalStructure.append_splitLeft_splitRight]
  continuous_toFun := by
    refine continuous_pi fun idx ↦ Fin.addCases ?_ ?_ idx
    · intro a
      change Continuous (fun p : (Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ) ↦
        Fin.append (singleSampleHomeomorph N k p.1) (singleSampleHomeomorph N k p.2)
          (Fin.castAdd (N * k) a))
      simp_rw [Fin.append_left]
      exact (continuous_apply a).comp
        ((singleSampleHomeomorph N k).continuous.comp continuous_fst)
    · intro b
      change Continuous (fun p : (Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ) ↦
        Fin.append (singleSampleHomeomorph N k p.1) (singleSampleHomeomorph N k p.2)
          (Fin.natAdd (N * k) b))
      simp_rw [Fin.append_right]
      exact (continuous_apply b).comp
        ((singleSampleHomeomorph N k).continuous.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine (singleSampleHomeomorph N k).symm.continuous.comp ?_
      exact continuous_pi fun a ↦ continuous_apply (Fin.castAdd (N * k) a)
    · refine (singleSampleHomeomorph N k).symm.continuous.comp ?_
      exact continuous_pi fun b ↦ continuous_apply (Fin.natAdd (N * k) b)

@[simp] theorem doubleSampleHomeomorph_apply_left {N k : ℕ}
    (p : (Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ)) (i : Fin N) (j : Fin k) :
    doubleSampleHomeomorph N k p (Fin.castAdd (N * k) (finProdFinEquiv (i, j))) = p.1 i j := by
  change Fin.append (singleSampleHomeomorph N k p.1) (singleSampleHomeomorph N k p.2)
    (Fin.castAdd (N * k) (finProdFinEquiv (i, j))) = p.1 i j
  rw [Fin.append_left, singleSampleHomeomorph_apply, Equiv.symm_apply_apply]

@[simp] theorem doubleSampleHomeomorph_apply_right {N k : ℕ}
    (p : (Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ)) (i : Fin N) (j : Fin k) :
    doubleSampleHomeomorph N k p ((finProdFinEquiv (i, j)).addNat (N * k)) = p.2 i j := by
  rw [← Fin.natAdd_eq_addNat]
  change Fin.append (singleSampleHomeomorph N k p.1) (singleSampleHomeomorph N k p.2)
    (Fin.natAdd (N * k) (finProdFinEquiv (i, j))) = p.2 i j
  rw [Fin.append_right, singleSampleHomeomorph_apply, Equiv.symm_apply_apply]

@[simp] theorem doubleSampleHomeomorph_symm_fst {N k : ℕ} (w : Fin (N * k + N * k) → ℝ)
    (i : Fin N) (j : Fin k) :
    ((doubleSampleHomeomorph N k).symm w).1 i j =
      w (Fin.castAdd (N * k) (finProdFinEquiv (i, j))) := by rfl

@[simp] theorem doubleSampleHomeomorph_symm_snd {N k : ℕ} (w : Fin (N * k + N * k) → ℝ)
    (i : Fin N) (j : Fin k) :
    ((doubleSampleHomeomorph N k).symm w).2 i j =
      w (Fin.natAdd (N * k) (finProdFinEquiv (i, j))) := by rfl

/-- The double-sample bad discrepancy locus of pairs `(z, z')` on which some parameter `θ ∈ X`
exhibits empirical difference exceeding `η` in magnitude. -/
def doubleSampleBadSet {k m : ℕ} (X : Set (Fin m → ℝ)) (g : (Fin (k + m) → ℝ) → ℝ)
    (N : ℕ) (η : ℝ) : Set ((Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ)) :=
  {p | ∃ θ ∈ X, η < |(1 / (N : ℝ)) *
    ∑ i : Fin N, (g (Fin.append (p.1 i) θ) - g (Fin.append (p.2 i) θ))|}

lemma doubleSampleBadSet_def {k m : ℕ} (X : Set (Fin m → ℝ)) (g : (Fin (k + m) → ℝ) → ℝ)
    (N : ℕ) (η : ℝ) :
    doubleSampleBadSet X g N η = {p | ∃ θ ∈ X, η < |(1 / (N : ℝ)) *
      ∑ i : Fin N, (g (Fin.append (p.1 i) θ) - g (Fin.append (p.2 i) θ))|} := by rfl

@[simp] theorem mem_doubleSampleBadSet_iff {k m : ℕ} {X : Set (Fin m → ℝ)}
    {g : (Fin (k + m) → ℝ) → ℝ} {N : ℕ} {η : ℝ}
    {p : (Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ)} :
    p ∈ doubleSampleBadSet X g N η ↔ ∃ θ ∈ X, η < |(1 / (N : ℝ)) *
      ∑ i : Fin N, (g (Fin.append (p.1 i) θ) - g (Fin.append (p.2 i) θ))| := by rfl

/-- Under `doubleSampleHomeomorph N k`, the double-sample bad discrepancy set `doubleSampleBadSet`
for an `S`-definable `g` on `jointDomain Set.univ X` is `S`-definable in `ℝ^{N k + N k}`. -/
theorem isDefinable_doubleSampleBadSet {S : OMinimalStructure} {k m : ℕ}
    {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X)
    {g : (Fin (k + m) → ℝ) → ℝ} (hg : S.IsDefinableFun (jointDomain Set.univ X) g)
    (N : ℕ) (η : ℝ) :
    S.IsDefinable (doubleSampleHomeomorph N k '' doubleSampleBadSet X g N η) := by
  let d₂ : ℕ := (N * k + N * k) + m
  let U : Set (Fin d₂ → ℝ) := jointDomain Set.univ X
  have hU : S.IsDefinable U :=
    isDefinable_jointDomain (OMinimalStructure.IsDefinable.univ S (N * k + N * k)) hX
  let σ₁ : Fin N → Fin (k + m) → Fin d₂ := fun i ↦ Fin.addCases
    (fun j ↦ Fin.castAdd m (Fin.castAdd (N * k) (finProdFinEquiv (i, j))))
    (fun r ↦ Fin.natAdd (N * k + N * k) r)
  let σ₂ : Fin N → Fin (k + m) → Fin d₂ := fun i ↦ Fin.addCases
    (fun j ↦ Fin.castAdd m (Fin.natAdd (N * k) (finProdFinEquiv (i, j))))
    (fun r ↦ Fin.natAdd (N * k + N * k) r)
  have hm₁ : ∀ i : Fin N, S.IsDefinableMap U (fun u : Fin d₂ → ℝ ↦ u ∘ σ₁ i) :=
    fun i ↦ isDefinableMap_reindex (isDefinableMap_id S hU) (σ₁ i)
  have hm₂ : ∀ i : Fin N, S.IsDefinableMap U (fun u : Fin d₂ → ℝ ↦ u ∘ σ₂ i) :=
    fun i ↦ isDefinableMap_reindex (isDefinableMap_id S hU) (σ₂ i)
  have hMaps₁ : ∀ i : Fin N, Set.MapsTo (fun u : Fin d₂ → ℝ ↦ u ∘ σ₁ i) U
      (jointDomain Set.univ X) := fun i u hu ↦ by
    refine mem_jointDomain_iff.mpr ⟨Set.mem_univ _, ?_⟩
    have hEq : OMinimalStructure.splitRight (u ∘ σ₁ i) = OMinimalStructure.splitRight u := by
      ext r
      change u (σ₁ i (Fin.natAdd k r)) = u (Fin.natAdd (N * k + N * k) r)
      simp only [σ₁, Fin.addCases_right]
    rw [hEq]
    exact (mem_jointDomain_iff.mp hu).2
  have hMaps₂ : ∀ i : Fin N, Set.MapsTo (fun u : Fin d₂ → ℝ ↦ u ∘ σ₂ i) U
      (jointDomain Set.univ X) := fun i u hu ↦ by
    refine mem_jointDomain_iff.mpr ⟨Set.mem_univ _, ?_⟩
    have hEq : OMinimalStructure.splitRight (u ∘ σ₂ i) = OMinimalStructure.splitRight u := by
      ext r
      change u (σ₂ i (Fin.natAdd k r)) = u (Fin.natAdd (N * k + N * k) r)
      simp only [σ₂, Fin.addCases_right]
    rw [hEq]
    exact (mem_jointDomain_iff.mp hu).2
  have hdiff : ∀ i : Fin N,
      S.IsDefinableFun U (fun u : Fin d₂ → ℝ ↦ g (u ∘ σ₁ i) - g (u ∘ σ₂ i)) := fun i ↦
    (hg.comp_map (hm₁ i) (hMaps₁ i)).sub (hg.comp_map (hm₂ i) (hMaps₂ i))
  have hsum : S.IsDefinableFun U (fun u : Fin d₂ → ℝ ↦
      ∑ i : Fin N, (g (u ∘ σ₁ i) - g (u ∘ σ₂ i))) :=
    isDefinableFun_sum Finset.univ hU fun i _ ↦ hdiff i
  have hscaled : S.IsDefinableFun U (fun u : Fin d₂ → ℝ ↦
      |(1 / (N : ℝ)) * ∑ i : Fin N, (g (u ∘ σ₁ i) - g (u ∘ σ₂ i))|) :=
    ((OMinimalStructure.IsDefinableFun.const hU (1 / (N : ℝ))).mul hsum).abs
  have hlt : S.IsDefinable {u : Fin d₂ → ℝ | u ∈ U ∧ η <
      |(1 / (N : ℝ)) * ∑ i : Fin N, (g (u ∘ σ₁ i) - g (u ∘ σ₂ i))|} :=
    OMinimalStructure.IsDefinable.lt_fun (OMinimalStructure.IsDefinableFun.const hU η) hscaled
  refine hlt.exists_append.of_eq (Set.ext fun w ↦ ?_)
  rw [(doubleSampleHomeomorph N k).image_eq_preimage_symm]
  simp only [Set.mem_preimage, mem_doubleSampleBadSet_iff, Set.mem_ofPred_eq, U]
  refine exists_congr fun θ ↦ ?_
  change (Fin.append w θ ∈ jointDomain Set.univ X ∧ η < |(1 / (N : ℝ)) *
    ∑ i : Fin N, (g (Fin.append w θ ∘ σ₁ i) - g (Fin.append w θ ∘ σ₂ i))|) ↔ _
  rw [append_mem_jointDomain_iff]
  simp only [Set.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ?_
  have h1 : ∀ i : Fin N, Fin.append w θ ∘ σ₁ i =
      Fin.append (((doubleSampleHomeomorph N k).symm w).1 i) θ := fun i ↦ by
    ext r
    refine Fin.addCases (fun j ↦ ?_) (fun s ↦ ?_) r
    · simp [σ₁, Fin.append_left]
    · simp [σ₁, Fin.append_right]
  have h2 : ∀ i : Fin N, Fin.append w θ ∘ σ₂ i =
      Fin.append (((doubleSampleHomeomorph N k).symm w).2 i) θ := fun i ↦ by
    ext r
    refine Fin.addCases (fun j ↦ ?_) (fun s ↦ ?_) r
    · simp [σ₂, Fin.append_left]
    · simp [σ₂, Fin.append_right]
  simp_rw [h1, h2]

/-- The double-sample bad discrepancy locus `doubleSampleBadSet X g N η` is Borel measurable for
every `S`-definable `X` and `g` on `jointDomain Set.univ X`. -/
theorem measurableSet_doubleSampleBadSet {S : OMinimalStructure} {k m : ℕ}
    {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X)
    {g : (Fin (k + m) → ℝ) → ℝ} (hg : S.IsDefinableFun (jointDomain Set.univ X) g)
    (N : ℕ) (η : ℝ) :
    MeasurableSet (doubleSampleBadSet X g N η) := by
  have hImg : MeasurableSet (doubleSampleHomeomorph N k '' doubleSampleBadSet X g N η) :=
    measurableSet_of_isDefinable (isDefinable_doubleSampleBadSet hX hg N η)
  have hPre := (doubleSampleHomeomorph N k).continuous.measurable hImg
  rwa [Homeomorph.preimage_image] at hPre

/-! ### 2. Rademacher Law, McDiarmid Tail, Chebyshev Slice, and Double-Sample Symmetrization -/

private lemma measurableSet_unitsInt (s : Set ℤˣ) : MeasurableSet s := by
  have hs : s = Units.val ⁻¹' (Units.val '' s) := by
    ext x
    simp [Units.val_inj]
  rw [hs]
  exact ⟨Units.val '' s, trivial, rfl⟩

private lemma measurableSet_fin_unitsInt (N : ℕ) (A : Set (Fin N → ℤˣ)) : MeasurableSet A := by
  have hA : A = ⋃ ε ∈ A, Set.univ.pi fun i ↦ ({ε i} : Set ℤˣ) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, true_implies]
    exact ⟨fun hω ↦ ⟨ω, hω, fun _ ↦ rfl⟩, fun ⟨ε, hε, h⟩ ↦ (funext h) ▸ hε⟩
  rw [hA]
  exact MeasurableSet.biUnion (Set.to_countable A) fun ε _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_unitsInt _

private lemma measurable_from_fin_unitsInt (N : ℕ) {β : Type*} [MeasurableSpace β]
    (f : (Fin N → ℤˣ) → β) : Measurable f :=
  fun _ _ ↦ measurableSet_fin_unitsInt N _

/-- Symmetric Rademacher probability measure on `ℤˣ = {1, -1}` assigning mass `1 / 2` to `1` and
`-1`. -/
def radSignMeasure : Measure ℤˣ :=
  (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℤˣ) + (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℤˣ)

lemma radSignMeasure_def :
    radSignMeasure =
      (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℤˣ) + (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℤˣ) := by
  rfl

instance instIsProbabilityMeasureRadSignMeasure : IsProbabilityMeasure radSignMeasure := by
  refine ⟨?_⟩
  rw [radSignMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]
  simp only [Set.indicator_univ, Pi.one_apply]
  norm_num [ENNReal.coe_div]
  exact ENNReal.inv_two_add_inv_two

@[simp] theorem radSignMeasure_singleton (u : ℤˣ) :
    radSignMeasure {u} = (2⁻¹ : ℝ≥0∞) := by
  have hm : MeasurableSet ({u} : Set ℤˣ) := measurableSet_unitsInt _
  rw [radSignMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [one_div]

/-- Integration against `radSignMeasure` averages evaluation at `1` and `-1`. -/
theorem integral_radSignMeasure (f : ℤˣ → ℝ) :
    ∫ σ, f σ ∂radSignMeasure = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  have hf : StronglyMeasurable f := by
    have hEq : f = fun u ↦ if u = 1 then f 1 else f (-1) := by
      ext u
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [hEq]
    exact StronglyMeasurable.ite (measurableSet_unitsInt _) stronglyMeasurable_const
      stronglyMeasurable_const
  rw [radSignMeasure_def, integral_add_measure, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac' f 1 hf, integral_dirac' f (-1) hf]
  · simp [NNReal.smul_def, smul_eq_mul]
  · exact (integrable_dirac' hf eNorm_lt_top).smul_measure (by simp)
  · exact (integrable_dirac' hf eNorm_lt_top).smul_measure (by simp)

private lemma lintegral_radSignMeasure_pi_eq_sum {N : ℕ} (f : (Fin N → ℤˣ) → ℝ≥0∞) :
    ∫⁻ σ : Fin N → ℤˣ, f σ ∂(Measure.pi fun _ ↦ radSignMeasure) =
      ∑ σ : Fin N → ℤˣ, f σ * (2⁻¹ : ℝ≥0∞) ^ N := by
  have hsum_meas : ∀ σ : Fin N → ℤˣ,
      (Measure.pi fun _ ↦ radSignMeasure) {σ} = (2⁻¹ : ℝ≥0∞) ^ N := fun σ ↦ by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp
  have huniv : (Set.univ : Set (Fin N → ℤˣ)) =
      ⋃ σ ∈ (Finset.univ : Finset (Fin N → ℤˣ)), ({σ} : Set (Fin N → ℤˣ)) := by
    ext x; simp
  rw [← setLIntegral_univ, huniv,
    lintegral_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.2 h)
      (fun σ _ ↦ measurableSet_fin_unitsInt N {σ})]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_from_fin_unitsInt N f), smul_eq_mul, mul_comm, hsum_meas σ]

/-- Expectation against the product Rademacher sign measure `Measure.pi (fun _ ↦ radSignMeasure)`
on `Fin N → ℤˣ` equals the uniform finite average `Finset.univ.expect F`. -/
theorem integral_radSignMeasure_pi_eq_expect {N : ℕ} (F : (Fin N → ℤˣ) → ℝ) :
    ∫ σ : Fin N → ℤˣ, F σ ∂(Measure.pi fun _ ↦ radSignMeasure) = Finset.univ.expect F := by
  let ρ : Measure (Fin N → ℤˣ) := Measure.pi fun _ ↦ radSignMeasure
  have hsm : StronglyMeasurable F := (measurable_from_fin_unitsInt N F).stronglyMeasurable
  have hInt : Integrable F ρ := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_radSignMeasure_pi_eq_sum fun σ ↦ ‖F σ‖ₑ]
    exact ENNReal.sum_lt_top.mpr fun σ _ ↦ ENNReal.mul_lt_top eNorm_lt_top
      (ENNReal.pow_lt_top (by norm_num))
  have huniv : (Set.univ : Set (Fin N → ℤˣ)) =
      ⋃ σ ∈ (Finset.univ : Finset (Fin N → ℤˣ)), ({σ} : Set (Fin N → ℤˣ)) := by
    ext x; simp
  have hset : ∫ σ, F σ ∂ρ = ∑ σ : Fin N → ℤˣ, ρ.real {σ} • F σ := by
    rw [← setIntegral_univ, huniv,
      integral_biUnion_finset Finset.univ (fun σ _ ↦ measurableSet_fin_unitsInt N {σ})
        (fun _ _ _ _ h ↦ Set.disjoint_singleton.2 h) (fun _ _ ↦ hInt.integrableOn)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac' _ _ hsm, measureReal_def]
  have hmeas : ∀ σ : Fin N → ℤˣ, ρ.real {σ} = ((2 : ℝ) ^ N)⁻¹ := fun σ ↦ by
    have h1 : ρ {σ} = (2⁻¹ : ℝ≥0∞) ^ N := by
      rw [show ρ = Measure.pi fun _ ↦ radSignMeasure from rfl, ← Set.univ_pi_singleton,
        Measure.pi_pi]
      simp
    rw [measureReal_def, h1, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  have hcard : (Fintype.card (Fin N → ℤˣ) : ℝ) = (2 : ℝ) ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h2 : Fintype.card ℤˣ = 2 := by
      have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
      rw [← Finset.card_univ, hu, Finset.card_pair (by decide)]
    rw [h2]
    norm_num
  rw [hset, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hmeas σ, smul_eq_mul]
  refine congrArg (· * F σ) (congrArg Inv.inv ?_)
  convert hcard.symm

/-- Centered upper tail bound on `Fin N → ℤˣ` under `Measure.pi (fun _ ↦ radSignMeasure)` via
`TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin`. -/
theorem rademacher_mcDiarmid_tail_fin {N : ℕ} (hN : 0 < N)
    (F : (Fin N → ℤˣ) → ℝ) {c : ℝ} (hc : 0 < c)
    (hosc : ∀ (σ : Fin N → ℤˣ) (i : Fin N) (b : ℤˣ), |F (Function.update σ i b) - F σ| ≤ c)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N ↦ radSignMeasure).real
        {σ | (∫ τ, F τ ∂(Measure.pi fun _ : Fin N ↦ radSignMeasure)) + t ≤ F σ} ≤
      Real.exp (-2 * t ^ 2 / ((N : ℝ) * c ^ 2)) := by
  let ρ : Measure (Fin N → ℤˣ) := Measure.pi fun _ ↦ radSignMeasure
  have hSub := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
    (fun _ : Fin N ↦ radSignMeasure) F (measurable_from_fin_unitsInt N F) c hosc
  have hTail := hSub.measure_ge_le ht
  have hEqSet : {σ : Fin N → ℤˣ | (∫ τ, F τ ∂ρ) + t ≤ F σ} =
      {σ : Fin N → ℤˣ | t ≤ F σ - ∫ τ, F τ ∂ρ} := by
    ext σ
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hExp : -t ^ 2 / (2 * (((N : ℝ≥0) * (c.toNNReal / 2) ^ 2 : ℝ≥0) : ℝ)) =
      -2 * t ^ 2 / ((N : ℝ) * c ^ 2) := by
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_ofNat, Real.coe_toNNReal _ hc.le]
    field_simp [hNR.ne', hc.ne']
  rw [hEqSet, ← hExp]
  exact hTail

/-- Two-sided Hoeffding tail inequality for Rademacher averages
`(1 / N) * ∑ i, σ_i d_i` (`|d_i| ≤ 1`), derived from `rademacher_mcDiarmid_tail_fin`. -/
theorem rademacher_sum_hoeffding {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ)
    (hd : ∀ i, |d i| ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : Fin N ↦ radSignMeasure).real
        {σ | η ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * d i|} ≤
      2 * Real.exp (-(N : ℝ) * η ^ 2 / 2) := by
  let ρ : Measure (Fin N → ℤˣ) := Measure.pi fun _ ↦ radSignMeasure
  let F : (Fin N → ℤˣ) → ℝ := fun σ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * d i
  have hmean : ∫ τ, F τ ∂ρ = 0 := by
    rw [integral_radSignMeasure_pi_eq_expect]
    have hneg : Finset.univ.expect F = -Finset.univ.expect F := by
      rw [← Finset.expect_neg_distrib]
      refine Fintype.expect_equiv (Equiv.neg (Fin N → ℤˣ)) _ _ fun σ ↦ ?_
      simp [Finset.sum_neg_distrib]
    linarith
  have hmean_neg : ∫ τ, (-F) τ ∂ρ = 0 := by
    rw [show (-F) = fun τ ↦ -F τ from rfl, integral_neg, hmean, neg_zero]
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcpos : 0 < 2 / (N : ℝ) := div_pos zero_lt_two hNR
  have hosc : ∀ (σ : Fin N → ℤˣ) (i : Fin N) (b : ℤˣ),
      |F (Function.update σ i b) - F σ| ≤ 2 / (N : ℝ) := by
    intro σ i b
    have hdiff : F (Function.update σ i b) - F σ =
        (1 / (N : ℝ)) * (((b : ℤ) : ℝ) - ((σ i : ℤ) : ℝ)) * d i := by
      dsimp only [F]
      rw [← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i (fun j _ hji ↦ by simp [Function.update_of_ne hji])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ i)))]
      simp only [Function.update_self]
      ring
    have hub : ∀ u : ℤˣ, |((u : ℤ) : ℝ)| = 1 := fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
    have htwo : |((b : ℤ) : ℝ) - ((σ i : ℤ) : ℝ)| ≤ 2 := by
      linarith [abs_sub ((b : ℤ) : ℝ) ((σ i : ℤ) : ℝ), hub b, hub (σ i)]
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hNR.le)]
    calc (1 / (N : ℝ)) * |((b : ℤ) : ℝ) - ((σ i : ℤ) : ℝ)| * |d i|
        ≤ (1 / (N : ℝ)) * 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left htwo (one_div_nonneg.mpr hNR.le)) (hd i)
            (abs_nonneg _) (mul_nonneg (one_div_nonneg.mpr hNR.le) zero_le_two)
      _ = 2 / (N : ℝ) := by ring
  have hosc_neg : ∀ (σ : Fin N → ℤˣ) (i : Fin N) (b : ℤˣ),
      |(-F) (Function.update σ i b) - (-F) σ| ≤ 2 / (N : ℝ) := fun σ i b ↦ by
    simp only [Pi.neg_apply]
    rw [show -F (Function.update σ i b) - -F σ = -(F (Function.update σ i b) - F σ) by ring,
      abs_neg]
    exact hosc σ i b
  have hExpEq : -2 * η ^ 2 / ((N : ℝ) * (2 / (N : ℝ)) ^ 2) = -(N : ℝ) * η ^ 2 / 2 := by
    field_simp [hNR.ne']
  have hPosTail : ρ.real {σ | η ≤ F σ} ≤ Real.exp (-(N : ℝ) * η ^ 2 / 2) := by
    have h1 := rademacher_mcDiarmid_tail_fin hN F hcpos hosc hη
    rw [show ∫ τ, F τ ∂(Measure.pi fun _ : Fin N ↦ radSignMeasure) = 0 from hmean,
      zero_add, hExpEq] at h1
    exact h1
  have hNegTail : ρ.real {σ | η ≤ (-F) σ} ≤ Real.exp (-(N : ℝ) * η ^ 2 / 2) := by
    have h1 := rademacher_mcDiarmid_tail_fin hN (-F) hcpos hosc_neg hη
    rw [show ∫ τ, (-F) τ ∂(Measure.pi fun _ : Fin N ↦ radSignMeasure) = 0 from hmean_neg,
      zero_add, hExpEq] at h1
    exact h1
  have hSub : {σ : Fin N → ℤˣ | η ≤ |F σ|} ⊆ {σ | η ≤ F σ} ∪ {σ | η ≤ (-F) σ} :=
    fun σ hσ ↦ (le_abs.mp (show η ≤ |F σ| from hσ)).elim Or.inl fun h ↦
      Or.inr (show η ≤ (-F) σ from h)
  calc ρ.real {σ | η ≤ |F σ|}
      ≤ ρ.real ({σ | η ≤ F σ} ∪ {σ | η ≤ (-F) σ}) := measureReal_mono hSub
    _ ≤ ρ.real {σ | η ≤ F σ} + ρ.real {σ | η ≤ (-F) σ} := measureReal_union_le _ _
    _ ≤ Real.exp (-(N : ℝ) * η ^ 2 / 2) + Real.exp (-(N : ℝ) * η ^ 2 / 2) :=
        add_le_add hPosTail hNegTail
    _ = 2 * Real.exp (-(N : ℝ) * η ^ 2 / 2) := by ring

/-- Chebyshev slice lower bound for any `[0, 1]`-valued measurable function under an i.i.d.
product probability measure: when `2 ≤ N * ε ^ 2`, empirical means on `Fin N` fall within
`ε / 2` of `∫ h dP` with probability at least `1 / 2`. -/
theorem empiricalExpectation_chebyshev_half {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (h : α → ℝ) (hm : Measurable h)
    (hh : ∀ a : α, h a ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hNε : 2 ≤ (N : ℝ) * ε ^ 2) :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z' | |(1 / (N : ℝ)) * ∑ i : Fin N, h (z' i) - ∫ a, h a ∂P| ≤ ε / 2} := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let π : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ P
  have hMemLp : MemLp h 2 P := MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all P fun a ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hh a).1], (hh a).2⟩)
  have hInt : Integrable h P := hMemLp.integrable one_le_two
  let X : (Fin N → α) → ℝ := fun z' ↦ ProbabilityTheory.empiricalExpectation z' h
  have hX_meas : Measurable X := ProbabilityTheory.measurable_empiricalExpectation hm
  have hX_memLp : MemLp X 2 π := ProbabilityTheory.memLp_empiricalExpectation
    (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ P) i).map_eq) hMemLp
  have hX_mean : ∫ z', X z' ∂π = ∫ a, h a ∂P :=
    ProbabilityTheory.integral_empiricalExpectation_pi hInt
  have hX_var : Var[X; π] = Var[h; P] / (N : ℝ) := by
    simpa [X, Fintype.card_fin] using
      ProbabilityTheory.variance_empiricalExpectation_pi (κ := Fin N) (P := P) hMemLp
  have hh_var : Var[h; P] ≤ 1 / 4 := by
    have hPop := ProbabilityTheory.variance_le_sq_of_bounded (ae_of_all P hh) hm.aemeasurable
    norm_num at hPop
    exact hPop
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hX_var_le : Var[X; π] ≤ 1 / (4 * (N : ℝ)) := by
    rw [hX_var]
    calc Var[h; P] / (N : ℝ) ≤ (1 / 4) / (N : ℝ) := div_le_div_of_nonneg_right hh_var hNR.le
      _ = 1 / (4 * (N : ℝ)) := by ring
  have hCheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX_memLp (half_pos hε)
  rw [hX_mean] at hCheb
  have hChebReal : π.real {z' | ε / 2 ≤ |X z' - ∫ a, h a ∂P|} ≤ 1 / 2 := by
    have h1 : π.real {z' | ε / 2 ≤ |X z' - ∫ a, h a ∂P|} ≤ Var[X; π] / (ε / 2) ^ 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)) hCheb
    have h2 : Var[X; π] / (ε / 2) ^ 2 ≤ 1 / ((N : ℝ) * ε ^ 2) := by
      calc Var[X; π] / (ε / 2) ^ 2
          ≤ (1 / (4 * (N : ℝ))) / (ε / 2) ^ 2 :=
            div_le_div_of_nonneg_right hX_var_le (sq_nonneg _)
        _ = 1 / ((N : ℝ) * ε ^ 2) := by field_simp [hNR.ne', hε.ne']; ring
    have h3 : 1 / ((N : ℝ) * ε ^ 2) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) zero_lt_two]
      exact hNε
    exact h1.trans (h2.trans h3)
  let A : Set (Fin N → α) := {z' | |X z' - ∫ a, h a ∂P| ≤ ε / 2}
  have hAm : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp (hX_meas.sub measurable_const))
      measurable_const
  have hSubCompl : Aᶜ ⊆ {z' | ε / 2 ≤ |X z' - ∫ a, h a ∂P|} := fun z' hz' ↦ by
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz' ⊢
    exact hz'.le
  have hCompl : π.real Aᶜ ≤ 1 / 2 := (measureReal_mono hSubCompl).trans hChebReal
  have hMain : (1 / 2 : ℝ) ≤ π.real A := by
    have hsum : π.real A = 1 - π.real Aᶜ := by
      rw [probReal_compl_eq_one_sub hAm]
      ring
    linarith
  have hX_eq : ∀ z' : Fin N → α, X z' = (1 / (N : ℝ)) * ∑ i : Fin N, h (z' i) := fun z' ↦ by
    simp [X, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, one_div]
  simpa only [A, hX_eq] using hMain

/-- Specialization of `empiricalExpectation_chebyshev_half` to a fixed-parameter slice
`a ↦ g (Fin.append a θ)`. -/
theorem doubleSampleChebyshevSlice {k m : ℕ} (P : Measure (Fin k → ℝ))
    [IsProbabilityMeasure P] (g : (Fin (k + m) → ℝ) → ℝ) (θ : Fin m → ℝ)
    (hgm : Measurable (fun a : Fin k → ℝ ↦ g (Fin.append a θ)))
    (hg01 : ∀ a : Fin k → ℝ, g (Fin.append a θ) ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hNε : 2 ≤ (N : ℝ) * ε ^ 2) :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z' | |(1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z' i) θ) -
        ∫ a, g (Fin.append a θ) ∂P| ≤ ε / 2} :=
  empiricalExpectation_chebyshev_half P (fun a ↦ g (Fin.append a θ)) hgm hg01 hN hε hNε

private def coordSwap {α κ : Type*} (ε : κ → ℤˣ) (p : (κ → α) × (κ → α)) :
    (κ → α) × (κ → α) :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private lemma mp_coordSwap {α κ : Type*} [MeasurableSpace α] [Fintype κ] (P : Measure α)
    [IsProbabilityMeasure P] (ε : κ → ℤˣ) : MeasurePreserving (coordSwap (α := α) ε)
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P))
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α κ
  let f (i : κ) : α × α → α × α := if ε i = 1 then id else Prod.swap
  have mp_f : ∀ i : κ, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases hεi : ε i = 1 <;>
      simp [f, hεi, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α κ (fun _ ↦ P) (fun _ ↦ P)
  rw [← show (e1 ∘ (fun (z : κ → α × α) i ↦ f i (z i)) ∘ e1.symm) = coordSwap ε by
    ext p i <;> by_cases hεi : ε i = 1 <;> simp [e1, f, coordSwap, hεi,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

/-- **Definable Double-Sample Rademacher Symmetrization Theorem**: given a `[0, 1]`-valued
`S`-definable family on `jointDomain Set.univ X`, a uniform Rademacher tail bound `δ_sym` on all
double samples `(z, z')`, and `2 ≤ N * ε ^ 2`, there exists a Borel measurable good event `E` with
`π.real Eᶜ ≤ 2 * δ_sym` on which every `θ ∈ X` has empirical error at most `ε`. -/
theorem definable_doubleSample_symmetrization_le {S : OMinimalStructure} {k m : ℕ}
    (P : Measure (Fin k → ℝ)) [IsProbabilityMeasure P]
    {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X)
    {g : (Fin (k + m) → ℝ) → ℝ} (hg : S.IsDefinableFun (jointDomain Set.univ X) g)
    (hg01 : ∀ z ∈ jointDomain Set.univ X, g z ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hNε : 2 ≤ (N : ℝ) * ε ^ 2)
    {δ_sym : ℝ}
    (hSym : ∀ z z' : Fin N → Fin k → ℝ,
      (Measure.pi fun _ : Fin N ↦ radSignMeasure).real
        {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N,
          ((σ i : ℤ) : ℝ) * (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ))|} ≤ δ_sym) :
    ∃ E : Set (Fin N → Fin k → ℝ),
      MeasurableSet E ∧
      (Measure.pi fun _ : Fin N ↦ P).real Eᶜ ≤ 2 * δ_sym ∧
      1 - 2 * δ_sym ≤ (Measure.pi fun _ : Fin N ↦ P).real E ∧
      ∀ z ∈ E, ∀ θ ∈ X,
        |∫ a, g (Fin.append a θ) ∂P - (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z i) θ)| ≤ ε :=
  by
  let π : Measure (Fin N → Fin k → ℝ) := Measure.pi fun _ : Fin N ↦ P
  let ρ : Measure (Fin N → ℤˣ) := Measure.pi fun _ : Fin N ↦ radSignMeasure
  let B : Set ((Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ)) := doubleSampleBadSet X g N (ε / 2)
  have hB : MeasurableSet B := measurableSet_doubleSampleBadSet hX hg N (ε / 2)
  let E : Set (Fin N → Fin k → ℝ) := {z | π.real (Prod.mk z ⁻¹' B) < 1 / 2}
  have hMeasSlice : Measurable (fun z : Fin N → Fin k → ℝ ↦ π (Prod.mk z ⁻¹' B)) :=
    measurable_measure_prodMk_left hB
  have hEm : MeasurableSet E := by
    have hEqE : E = (fun z ↦ π (Prod.mk z ⁻¹' B)) ⁻¹' Set.Iio (2⁻¹ : ℝ≥0∞) := by
      ext z
      have hne : π (Prod.mk z ⁻¹' B) ≠ ⊤ := measure_ne_top π _
      have hhalf : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
      have h1 : (π (Prod.mk z ⁻¹' B)).toReal < (2⁻¹ : ℝ≥0∞).toReal ↔
          π (Prod.mk z ⁻¹' B) < (2⁻¹ : ℝ≥0∞) := ENNReal.toReal_lt_toReal hne hhalf
      simpa [E, measureReal_def] using h1
    rw [hEqE]
    exact measurableSet_Iio.preimage hMeasSlice
  have hHalf_le_prod : (2⁻¹ : ℝ≥0∞) * π Eᶜ ≤ (π.prod π) B := by
    have hle_on : ∀ z ∈ Eᶜ, (2⁻¹ : ℝ≥0∞) ≤ π (Prod.mk z ⁻¹' B) := fun z hz ↦ by
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, measureReal_def] at hz
      have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      rw [h2, ← ENNReal.ofReal_toReal (measure_ne_top π _)]
      exact ENNReal.ofReal_le_ofReal hz
    calc (2⁻¹ : ℝ≥0∞) * π Eᶜ
        = ∫⁻ _ in Eᶜ, (2⁻¹ : ℝ≥0∞) ∂π := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in Eᶜ, π (Prod.mk z ⁻¹' B) ∂π := setLIntegral_mono' hEm.compl hle_on
      _ ≤ ∫⁻ z, π (Prod.mk z ⁻¹' B) ∂π := setLIntegral_le_lintegral Eᶜ _
      _ = (π.prod π) B := (Measure.prod_apply hB).symm
  have hProd_le : (π.prod π) B ≤ ENNReal.ofReal δ_sym := by
    have hswap_meas : ∀ σ : Fin N → ℤˣ, (π.prod π) B = (π.prod π) (coordSwap σ ⁻¹' B) :=
      fun σ ↦ by
        have hmp := mp_coordSwap P σ
        have hmap : ((π.prod π).map (coordSwap σ)) B = (π.prod π) B := by rw [hmp.map_eq]
        rw [← hmap, Measure.map_apply hmp.measurable hB]
    have hconst : (π.prod π) B = ∫⁻ σ : Fin N → ℤˣ, (π.prod π) (coordSwap σ ⁻¹' B) ∂ρ :=
      calc (π.prod π) B
          = ∫⁻ _ : Fin N → ℤˣ, (π.prod π) B ∂ρ := by rw [lintegral_const, measure_univ, mul_one]
        _ = ∫⁻ σ : Fin N → ℤˣ, (π.prod π) (coordSwap σ ⁻¹' B) ∂ρ :=
            lintegral_congr fun σ ↦ hswap_meas σ
    have hBσ : ∀ σ : Fin N → ℤˣ, MeasurableSet (coordSwap σ ⁻¹' B) :=
      fun σ ↦ (mp_coordSwap P σ).measurable hB
    have hsum_eq : (π.prod π) B = ∫⁻ p, (∑ σ : Fin N → ℤˣ,
        (2⁻¹ : ℝ≥0∞) ^ N * (coordSwap σ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ∂(π.prod π) :=
      by
      rw [hconst, lintegral_radSignMeasure_pi_eq_sum]
      have hterm : ∀ σ : Fin N → ℤˣ, (π.prod π) (coordSwap σ ⁻¹' B) * (2⁻¹ : ℝ≥0∞) ^ N =
          ∫⁻ p, (2⁻¹ : ℝ≥0∞) ^ N *
            (coordSwap σ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(π.prod π) := fun σ ↦ by
        rw [lintegral_const_mul _ (measurable_const.indicator (hBσ σ)),
          show (fun _ ↦ (1 : ℝ≥0∞)) = 1 from rfl,
          lintegral_indicator_one (hBσ σ), mul_comm]
      simp_rw [hterm]
      rw [← lintegral_finsetSum Finset.univ fun σ _ ↦
        (measurable_const.indicator (hBσ σ)).const_mul _]
    have hpt : ∀ p : (Fin N → Fin k → ℝ) × (Fin N → Fin k → ℝ),
        (∑ σ : Fin N → ℤˣ,
          (2⁻¹ : ℝ≥0∞) ^ N * (coordSwap σ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ≤
          ENNReal.ofReal δ_sym := fun p ↦ by
      let T : Set (Fin N → ℤˣ) := {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N,
        ((σ i : ℤ) : ℝ) * (g (Fin.append (p.1 i) θ) - g (Fin.append (p.2 i) θ))|}
      have hiff : ∀ σ : Fin N → ℤˣ, p ∈ coordSwap σ ⁻¹' B ↔ σ ∈ T := fun σ ↦ by
        simp only [Set.mem_preimage, B, mem_doubleSampleBadSet_iff, T, Set.mem_ofPred_eq]
        refine exists_congr fun θ ↦ and_congr_right fun _ ↦ iff_of_eq ?_
        congr 3
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases Int.units_eq_one_or (σ i) with hσ | hσ
        · simp [coordSwap, hσ]
        · simp [coordSwap, hσ]
      have hsumT : (∑ σ : Fin N → ℤˣ,
            (2⁻¹ : ℝ≥0∞) ^ N * (coordSwap σ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) =
          ρ T := by
        rw [← lintegral_indicator_one (measurableSet_fin_unitsInt N T),
          lintegral_radSignMeasure_pi_eq_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hp : p ∈ coordSwap σ ⁻¹' B
        · have hσT : σ ∈ T := (hiff σ).mp hp
          simp [hp, hσT, mul_comm]
        · have hσT : σ ∉ T := fun h ↦ hp ((hiff σ).mpr h)
          simp [hp, hσT]
      rw [hsumT, ← ENNReal.ofReal_toReal (measure_ne_top ρ T)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [measureReal_def] using hSym p.1 p.2)
    rw [hsum_eq]
    calc ∫⁻ p, (∑ σ : Fin N → ℤˣ,
            (2⁻¹ : ℝ≥0∞) ^ N * (coordSwap σ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ∂(π.prod π)
        ≤ ∫⁻ _, ENNReal.ofReal δ_sym ∂(π.prod π) := lintegral_mono hpt
      _ = ENNReal.ofReal δ_sym := by rw [lintegral_const, measure_univ, mul_one]
  have hδ_nn : 0 ≤ δ_sym := measureReal_nonneg.trans (hSym (fun _ _ ↦ 0) (fun _ _ ↦ 0))
  have hHalfReal : (1 / 2 : ℝ) * π.real Eᶜ ≤ δ_sym := by
    have hcomb := hHalf_le_prod.trans hProd_le
    have htoReal := ENNReal.toReal_le_of_le_ofReal hδ_nn hcomb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def,
      ← one_div] at htoReal
  have hEc_le : π.real Eᶜ ≤ 2 * δ_sym := by linarith
  have hE_ge : 1 - 2 * δ_sym ≤ π.real E := by
    have hc : π.real Eᶜ = 1 - π.real E := probReal_compl_eq_one_sub hEm
    linarith
  refine ⟨E, hEm, hEc_le, hE_ge, fun z hz θ hθ ↦ ?_⟩
  have hCheb := doubleSampleChebyshevSlice P g θ (measurable_slice_of_isDefinableFun hg hθ)
    (fun a ↦ hg01 _ (append_mem_jointDomain_iff.mpr ⟨Set.mem_univ a, hθ⟩)) hN hε hNε
  have hnot_sub : ¬ ({z' : Fin N → Fin k → ℝ | |(1 / (N : ℝ)) *
      ∑ i : Fin N, g (Fin.append (z' i) θ) - ∫ a, g (Fin.append a θ) ∂P| ≤ ε / 2} ⊆
      Prod.mk z ⁻¹' B) := by
    intro hsub
    have hle := hCheb.trans (measureReal_mono hsub)
    exact not_lt_of_ge hle hz
  rw [Set.not_subset] at hnot_sub
  obtain ⟨z', hz'Cheb, hz'NotBad⟩ := hnot_sub
  simp only [Set.mem_preimage, B, mem_doubleSampleBadSet_iff, not_exists, not_and, not_lt]
    at hz'NotBad
  have hdiff_le := hz'NotBad θ hθ
  have hrewrite : (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z i) θ) -
      (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z' i) θ) =
      (1 / (N : ℝ)) * ∑ i : Fin N, (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ)) := by
    rw [← mul_sub, Finset.sum_sub_distrib]
  have h1 : |∫ a, g (Fin.append a θ) ∂P - (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z' i) θ)| ≤
      ε / 2 := by
    rw [abs_sub_comm]
    exact hz'Cheb
  have h2 : |(1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z' i) θ) -
      (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z i) θ)| ≤ ε / 2 := by
    rw [abs_sub_comm, hrewrite]
    exact hdiff_le
  calc |∫ a, g (Fin.append a θ) ∂P - (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z i) θ)|
      ≤ |∫ a, g (Fin.append a θ) ∂P - (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z' i) θ)| +
        |(1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z' i) θ) -
          (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z i) θ)| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Product-measure uniform concentration corollary of
`definable_doubleSample_symmetrization_le`. -/
theorem definable_doubleSample_symmetrization_measureReal_ge {S : OMinimalStructure} {k m : ℕ}
    (P : Measure (Fin k → ℝ)) [IsProbabilityMeasure P]
    {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X)
    {g : (Fin (k + m) → ℝ) → ℝ} (hg : S.IsDefinableFun (jointDomain Set.univ X) g)
    (hg01 : ∀ z ∈ jointDomain Set.univ X, g z ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hNε : 2 ≤ (N : ℝ) * ε ^ 2)
    {δ_sym : ℝ}
    (hSym : ∀ z z' : Fin N → Fin k → ℝ,
      (Measure.pi fun _ : Fin N ↦ radSignMeasure).real
        {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N,
          ((σ i : ℤ) : ℝ) * (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ))|} ≤ δ_sym) :
    1 - 2 * δ_sym ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z | ∀ θ ∈ X,
        |∫ a, g (Fin.append a θ) ∂P - (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z i) θ)| ≤ ε} :=
  by
  obtain ⟨E, _, _, hE_ge, hE_good⟩ :=
    definable_doubleSample_symmetrization_le P hX hg hg01 hN hε hNε hSym
  exact hE_ge.trans (measureReal_mono fun z hz ↦ hE_good z hz)

/-! ### 3. i.i.d. Random Variable Law Bridge -/

/-- Transfers a lower probability bound on a measurable event `E ⊆ S_ev` under `P^{\otimes N}` to
any probability space `(Ω, μ)` carrying `N` independent random variables `Z : Fin N → Ω → α` with
marginal law `P`. -/
theorem iid_measureReal_event_ge {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure α}
    {N : ℕ} {Z : Fin N → Ω → α}
    (hZm : ∀ i, Measurable (Z i)) (hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
    (hZind : ProbabilityTheory.iIndepFun Z μ)
    {E S_ev : Set (Fin N → α)} (hEm : MeasurableSet E) (hES : E ⊆ S_ev)
    {r : ℝ} (hπ : r ≤ (Measure.pi fun _ : Fin N ↦ P).real E) :
    r ≤ μ.real {ω | (fun i : Fin N ↦ Z i ω) ∈ S_ev} := by
  have hMeasPi : Measurable (fun ω i ↦ Z i ω) := measurable_pi_iff.mpr hZm
  have hLawPi : ProbabilityTheory.HasLaw (fun ω i ↦ Z i ω) (Measure.pi fun _ : Fin N ↦ P) μ :=
    ⟨hMeasPi.aemeasurable, (hZind.hasLaw_pi hZlaw).map_eq⟩
  have hEq : μ.real {ω | (fun i : Fin N ↦ Z i ω) ∈ E} =
      (Measure.pi fun _ : Fin N ↦ P).real E :=
    hLawPi.measureReal_eq (p := (· ∈ E)) hEm
  have hSub : {ω | (fun i : Fin N ↦ Z i ω) ∈ E} ⊆ {ω | (fun i : Fin N ↦ Z i ω) ∈ S_ev} :=
    fun _ hω ↦ hES hω
  exact (hπ.trans_eq hEq.symm).trans (measureReal_mono hSub)

/-- Sequence (`ℕ → Ω → α`) specialization of `iid_measureReal_event_ge` for the initial prefix
`Fin N`. -/
theorem iid_seq_measureReal_event_ge {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure α}
    {Z : ℕ → Ω → α}
    (hZm : ∀ i, Measurable (Z i)) (hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
    (hZind : ProbabilityTheory.iIndepFun Z μ)
    (N : ℕ) {E S_ev : Set (Fin N → α)} (hEm : MeasurableSet E) (hES : E ⊆ S_ev)
    {r : ℝ} (hπ : r ≤ (Measure.pi fun _ : Fin N ↦ P).real E) :
    r ≤ μ.real {ω | (fun i : Fin N ↦ Z i.1 ω) ∈ S_ev} :=
  iid_measureReal_event_ge (fun i ↦ hZm i.1) (fun i ↦ hZlaw i.1)
    (hZind.precomp Fin.val_injective) hEm hES hπ

/-- Combines `definable_doubleSample_symmetrization_le` with `iid_measureReal_event_ge` for a
finite i.i.d. tuple `Z : Fin N → Ω → Fin k → ℝ` with law `P`. -/
theorem definable_iid_symmetrization_ge {S : OMinimalStructure} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k m : ℕ} (P : Measure (Fin k → ℝ))
    [IsProbabilityMeasure P] {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X)
    {g : (Fin (k + m) → ℝ) → ℝ} (hg : S.IsDefinableFun (jointDomain Set.univ X) g)
    (hg01 : ∀ z ∈ jointDomain Set.univ X, g z ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hNε : 2 ≤ (N : ℝ) * ε ^ 2)
    {Z : Fin N → Ω → Fin k → ℝ} (hZm : ∀ i, Measurable (Z i))
    (hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ) (hZind : ProbabilityTheory.iIndepFun Z μ)
    {δ_sym : ℝ}
    (hSym : ∀ z z' : Fin N → Fin k → ℝ,
      (Measure.pi fun _ : Fin N ↦ radSignMeasure).real
        {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N,
          ((σ i : ℤ) : ℝ) * (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ))|} ≤ δ_sym) :
    1 - 2 * δ_sym ≤ μ.real {ω | ∀ θ ∈ X,
      |∫ a, g (Fin.append a θ) ∂P - (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (Z i ω) θ)| ≤ ε} :=
  by
  obtain ⟨E, hEm, _, hE_ge, hE_good⟩ :=
    definable_doubleSample_symmetrization_le P hX hg hg01 hN hε hNε hSym
  refine iid_measureReal_event_ge hZm hZlaw hZind hEm
    (S_ev := {z : Fin N → Fin k → ℝ | ∀ θ ∈ X,
      |∫ a, g (Fin.append a θ) ∂P - (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (z i) θ)| ≤ ε})
    ?_ hE_ge
  exact fun z hz θ hθ ↦ hE_good z hz θ hθ

/-- Combines `definable_doubleSample_symmetrization_le` with `iid_seq_measureReal_event_ge` for an
infinite i.i.d. sequence `Z : ℕ → Ω → Fin k → ℝ` with law `P`. -/
theorem definable_iid_seq_symmetrization_ge {S : OMinimalStructure} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k m : ℕ} (P : Measure (Fin k → ℝ))
    [IsProbabilityMeasure P] {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X)
    {g : (Fin (k + m) → ℝ) → ℝ} (hg : S.IsDefinableFun (jointDomain Set.univ X) g)
    (hg01 : ∀ z ∈ jointDomain Set.univ X, g z ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hNε : 2 ≤ (N : ℝ) * ε ^ 2)
    {Z : ℕ → Ω → Fin k → ℝ} (hZm : ∀ i, Measurable (Z i))
    (hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ) (hZind : ProbabilityTheory.iIndepFun Z μ)
    {δ_sym : ℝ}
    (hSym : ∀ z z' : Fin N → Fin k → ℝ,
      (Measure.pi fun _ : Fin N ↦ radSignMeasure).real
        {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N,
          ((σ i : ℤ) : ℝ) * (g (Fin.append (z i) θ) - g (Fin.append (z' i) θ))|} ≤ δ_sym) :
    1 - 2 * δ_sym ≤ μ.real {ω | ∀ θ ∈ X, |∫ a, g (Fin.append a θ) ∂P -
      (1 / (N : ℝ)) * ∑ i : Fin N, g (Fin.append (Z i.1 ω) θ)| ≤ ε} :=
  definable_iid_symmetrization_ge P hX hg hg01 hN hε hNε
    (fun i ↦ hZm i.1) (fun i ↦ hZlaw i.1) (hZind.precomp Fin.val_injective) hSym

end Papers.arxiv_2605_07097
