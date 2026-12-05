module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Deng, Kenneth W. Shum, "From Lecture
   Notes to Lean: Formalizing a Textbook on Probability Theory", arXiv:2607.27298,
   https://arxiv.org/abs/2607.27298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Textbook Simple Functions, Lower Lebesgue Integral, and Monotone Convergence

Formalizes the Section 3.1 Lebesgue integration interface bridge in
`main.tex` (`main.tex:225-269`, `arXiv:2607.27298`):

* A function `f` is *simple* (`IsSimpleFun f`) iff it is measurable and has finite range
  (`main.tex:238`).
* Every nonnegative simple function admits a finite disjoint measurable indicator decomposition
  `f = ∑ i, aᵢ · 1_{Aᵢ}` (`SimpleDecomposition`, `main.tex:239-242`), and its textbook integral
  `∑ i, aᵢ μ(Aᵢ)` (`main.tex:243-245`) is independent of the decomposition and agrees with
  Mathlib's `SimpleFunc.lintegral` and `lintegral`.
* The textbook lower Lebesgue integral `textbookLintegral μ X` (and its finite-valued simple
  function variant `textbookFiniteSimpleLintegral μ X`, `main.tex:246-256`) agrees with
  Mathlib's lower Lebesgue integral `∫⁻ ω, X ω ∂μ` (`main.tex:259-260`).
* Via this bridge, the textbook monotone convergence theorem is deduced directly from
  `MeasureTheory.lintegral_iSup` (`main.tex:261-265`).

## Main definitions

* `Papers.arxiv_2607_27298.IsSimpleFun`: measurable function with finite range.
* `Papers.arxiv_2607_27298.SimpleDecomposition`: finite disjoint measurable indicator
  representation `f = ∑ i : Fin n, aᵢ · 1_{Aᵢ}` with `0 < n`.
* `Papers.arxiv_2607_27298.SimpleDecomposition.integral`: the finite sum `∑ i, aᵢ * μ (Aᵢ)`.
* `Papers.arxiv_2607_27298.simpleIntegral`: canonical integral of an `IsSimpleFun` function.
* `Papers.arxiv_2607_27298.textbookLintegral`: supremum of `simpleIntegral` over simple
  functions `f ≤ X`.
* `Papers.arxiv_2607_27298.textbookFiniteSimpleLintegral`: supremum of `simpleIntegral` over
  finite-valued nonnegative simple functions `f : Ω → NNReal` with `(f · : ENNReal) ≤ X`.

## Main results

* `Papers.arxiv_2607_27298.isSimpleFun_iff_exists_simpleFunc`: equivalence between
  `IsSimpleFun` and Mathlib's `MeasureTheory.SimpleFunc`.
* `Papers.arxiv_2607_27298.exists_simpleDecomposition_of_isSimpleFun`: every `IsSimpleFun`
  admits a `SimpleDecomposition`.
* `Papers.arxiv_2607_27298.SimpleDecomposition.integral_eq_simpleIntegral`: well-definedness of
  `∑ i, aᵢ * μ (Aᵢ)` across all disjoint measurable decompositions.
* `Papers.arxiv_2607_27298.textbookLintegral_eq_lintegral`: agreement with
  `MeasureTheory.lintegral`.
* `Papers.arxiv_2607_27298.textbookFiniteSimpleLintegral_eq_lintegral`: agreement of the
  finite-valued simple function supremum with `MeasureTheory.lintegral` for measurable `X`.
* `Papers.arxiv_2607_27298.textbookLintegral_iSup`: textbook monotone convergence theorem
  bridged to `MeasureTheory.lintegral_iSup`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Function

namespace Papers.arxiv_2607_27298

section SimpleFunctions

variable {Ω β : Type*} [MeasurableSpace Ω]

/-- A function is *simple* in the textbook sense if it is measurable and has finite range
(`main.tex:238`). -/
def IsSimpleFun [MeasurableSpace β] (f : Ω → β) : Prop :=
  Measurable f ∧ (range f).Finite

/-- Convert an `IsSimpleFun` function to Mathlib's `MeasureTheory.SimpleFunc`. -/
noncomputable def IsSimpleFun.toSimpleFunc [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : Ω → β} (hf : IsSimpleFun f) : SimpleFunc Ω β where
  toFun := f
  measurableSet_fiber' y := hf.1 (measurableSet_singleton y)
  finite_range' := hf.2

@[simp]
theorem IsSimpleFun.coe_toSimpleFunc [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : Ω → β} (hf : IsSimpleFun f) :
    (hf.toSimpleFunc : Ω → β) = f := by
  rfl

/-- Every Mathlib `SimpleFunc` is a textbook simple function. -/
theorem isSimpleFun_of_simpleFunc [MeasurableSpace β] (s : SimpleFunc Ω β) :
    IsSimpleFun (s : Ω → β) :=
  ⟨s.measurable, by simpa [SimpleFunc.coe_range] using s.range.finite_toSet⟩

/-- Textbook simple functions coincide with Mathlib's `SimpleFunc` whenever singletons in the
codomain are measurable. -/
theorem isSimpleFun_iff_exists_simpleFunc [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : Ω → β) :
    IsSimpleFun f ↔ ∃ s : SimpleFunc Ω β, (s : Ω → β) = f := by
  constructor
  · intro hf
    exact ⟨hf.toSimpleFunc, rfl⟩
  · rintro ⟨s, rfl⟩
    exact isSimpleFun_of_simpleFunc s

end SimpleFunctions

/-- A finite disjoint measurable indicator decomposition `f = ∑ i : Fin n, aᵢ · 1_{Aᵢ}` with
positive integer `n` (`main.tex:239-242`). -/
structure SimpleDecomposition (Ω : Type*) [MeasurableSpace Ω] (f : Ω → ℝ≥0∞) where
  /-- Positive number of indicator summands. -/
  n : ℕ
  /-- Positivity of `n`. -/
  hn : 0 < n
  /-- Nonnegative extended-real coefficients `aᵢ`. -/
  coeff : Fin n → ℝ≥0∞
  /-- Measurable domain pieces `Aᵢ`. -/
  sets : Fin n → Set Ω
  /-- Each `Aᵢ` is measurable. -/
  measurable_sets : ∀ i, MeasurableSet (sets i)
  /-- The sets `Aᵢ` are mutually disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on sets)
  /-- Pointwise indicator sum representation `f ω = ∑ i, aᵢ · 1_{Aᵢ}(ω)`. -/
  eq_sum : ∀ ω, f ω = ∑ i : Fin n, (sets i).indicator (fun _ ↦ coeff i) ω

section SimpleDecompositions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The textbook integral `∑ i, aᵢ * μ (Aᵢ)` associated with a `SimpleDecomposition`
(`main.tex:243-245`). -/
noncomputable def SimpleDecomposition.integral {f : Ω → ℝ≥0∞}
    (d : SimpleDecomposition Ω f) (μ : Measure Ω) : ℝ≥0∞ :=
  ∑ i : Fin d.n, d.coeff i * μ (d.sets i)

/-- Every function admitting a `SimpleDecomposition` is simple (`IsSimpleFun`). -/
theorem SimpleDecomposition.isSimpleFun {f : Ω → ℝ≥0∞} (d : SimpleDecomposition Ω f) :
    IsSimpleFun f := by
  have heq : f = fun ω ↦ ∑ i : Fin d.n, (d.sets i).indicator (fun _ ↦ d.coeff i) ω :=
    funext d.eq_sum
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.indicator (d.measurable_sets i)
  · have hsub : range f ⊆ insert 0 (range d.coeff) := by
      rintro y ⟨ω, rfl⟩
      rw [d.eq_sum ω]
      by_cases hmem : ∃ i : Fin d.n, ω ∈ d.sets i
      · obtain ⟨i₀, hi₀⟩ := hmem
        have hsum : (∑ i : Fin d.n, (d.sets i).indicator (fun _ ↦ d.coeff i) ω) = d.coeff i₀ := by
          rw [Finset.sum_eq_single i₀]
          · simp [Set.indicator_of_mem hi₀]
          · intro j _ hji
            have hnot : ω ∉ d.sets j :=
              Set.disjoint_left.mp (d.pairwise_disjoint hji.symm) hi₀
            simp [Set.indicator_of_notMem hnot]
          · intro habs
            exact absurd (Finset.mem_univ i₀) habs
        rw [hsum]
        exact mem_insert_of_mem 0 ⟨i₀, rfl⟩
      · push Not at hmem
        have hsum : (∑ i : Fin d.n, (d.sets i).indicator (fun _ ↦ d.coeff i) ω) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [Set.indicator_of_notMem (hmem j)]
        rw [hsum]
        exact mem_insert 0 _
    exact ((finite_range d.coeff).insert 0).subset hsub

/-- Every textbook simple function `f : Ω → ℝ≥0∞` admits a finite disjoint measurable indicator
decomposition `f = ∑ i : Fin n, aᵢ · 1_{Aᵢ}` with `0 < n` (`main.tex:239-242`). -/
theorem exists_simpleDecomposition_of_isSimpleFun {f : Ω → ℝ≥0∞} (hf : IsSimpleFun f) :
    Nonempty (SimpleDecomposition Ω f) := by
  classical
  let S : Finset ℝ≥0∞ := hf.2.toFinset
  by_cases hS : S.Nonempty
  · let e : Fin S.card ≃ S := S.equivFin.symm
    refine ⟨{
      n := S.card
      hn := Finset.card_pos.mpr hS
      coeff := fun i ↦ (e i).1
      sets := fun i ↦ f ⁻¹' {(e i).1}
      measurable_sets := fun i ↦ hf.1 (measurableSet_singleton _)
      pairwise_disjoint := fun i j hij ↦ by
        refine Disjoint.preimage f (Set.disjoint_singleton.mpr ?_)
        intro hval
        exact hij (e.injective (Subtype.ext hval))
      eq_sum := fun ω ↦ by
        have hmem : f ω ∈ S := hf.2.mem_toFinset.mpr ⟨ω, rfl⟩
        let i₀ : Fin S.card := e.symm ⟨f ω, hmem⟩
        have hi₀ : (e i₀).1 = f ω := by
          simp [i₀]
        symm
        rw [Finset.sum_eq_single i₀]
        · rw [Set.indicator_of_mem]
          · exact hi₀
          · exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hi₀.symm)
        · intro j _ hji
          apply Set.indicator_of_notMem
          intro hj
          have hjeq : f ω = (e j).1 := Set.mem_singleton_iff.mp hj
          exact hji (e.injective (Subtype.ext (hjeq.symm.trans hi₀.symm)))
        · intro habs
          exact absurd (Finset.mem_univ i₀) habs
    }⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨{
      n := 1
      hn := zero_lt_one
      coeff := fun _ ↦ 0
      sets := fun _ ↦ ∅
      measurable_sets := fun _ ↦ MeasurableSet.empty
      pairwise_disjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
      eq_sum := fun ω ↦ by
        have hmem : f ω ∈ S := hf.2.mem_toFinset.mpr ⟨ω, rfl⟩
        rw [hS] at hmem
        exact absurd hmem (Finset.notMem_empty _)
    }⟩

/-- Canonical textbook integral of a simple function `f : Ω → ℝ≥0∞` (`main.tex:243-245`). -/
noncomputable def simpleIntegral (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : IsSimpleFun f) : ℝ≥0∞ :=
  ∑ y ∈ hf.2.toFinset, y * μ (f ⁻¹' {y})

/-- The canonical `simpleIntegral` agrees with Mathlib's `SimpleFunc.lintegral`. -/
theorem simpleIntegral_eq_simpleFunc_lintegral (μ : Measure Ω) {f : Ω → ℝ≥0∞}
    (hf : IsSimpleFun f) :
    simpleIntegral μ hf = hf.toSimpleFunc.lintegral μ := by
  classical
  rw [simpleIntegral, SimpleFunc.lintegral]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y
  simp [IsSimpleFun.toSimpleFunc, SimpleFunc.mem_range]

/-- The canonical `simpleIntegral` agrees with Mathlib's `lintegral`. -/
theorem simpleIntegral_eq_lintegral (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : IsSimpleFun f) :
    simpleIntegral μ hf = ∫⁻ ω, f ω ∂μ := by
  rw [simpleIntegral_eq_simpleFunc_lintegral, ← SimpleFunc.lintegral_eq_lintegral]
  rfl

/-- Any disjoint measurable indicator decomposition `f = ∑ i, aᵢ · 1_{Aᵢ}` evaluates to the
lower Lebesgue integral `∫⁻ ω, f ω ∂μ`. -/
theorem SimpleDecomposition.integral_eq_lintegral {f : Ω → ℝ≥0∞}
    (d : SimpleDecomposition Ω f) (μ : Measure Ω) :
    d.integral μ = ∫⁻ ω, f ω ∂μ := by
  have heq : f = fun ω ↦ ∑ i : Fin d.n, (d.sets i).indicator (fun _ ↦ d.coeff i) ω :=
    funext d.eq_sum
  conv_rhs => rw [heq]
  rw [lintegral_finsetSum Finset.univ fun i _ ↦
      measurable_const.indicator (d.measurable_sets i)]
  rw [SimpleDecomposition.integral]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator_const (d.measurable_sets i)]

/-- Well-definedness of the textbook simple-function integral: every `SimpleDecomposition` of
`f` produces the same value `simpleIntegral μ hf` (`main.tex:243-245`). -/
theorem SimpleDecomposition.integral_eq_simpleIntegral {f : Ω → ℝ≥0∞}
    (d : SimpleDecomposition Ω f) (μ : Measure Ω) (hf : IsSimpleFun f) :
    d.integral μ = simpleIntegral μ hf := by
  rw [d.integral_eq_lintegral, simpleIntegral_eq_lintegral]

/-- Representation independence: any two `SimpleDecomposition`s of the same function have the
same textbook integral. -/
theorem SimpleDecomposition.integral_eq_of_eq {f : Ω → ℝ≥0∞}
    (d₁ d₂ : SimpleDecomposition Ω f) (μ : Measure Ω) :
    d₁.integral μ = d₂.integral μ := by
  rw [d₁.integral_eq_lintegral, d₂.integral_eq_lintegral]

end SimpleDecompositions

section TextbookLintegral

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Textbook definition of the lower Lebesgue integral of a nonnegative function `X : Ω → ℝ≥0∞`
as the supremum of integrals of nonnegative simple functions bounded above by `X`
(`main.tex:246-256`). -/
noncomputable def textbookLintegral (μ : Measure Ω) (X : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ (f : Ω → ℝ≥0∞) (hf : IsSimpleFun f), f ≤ X ∧ v = simpleIntegral μ hf}

/-- Variant of the textbook lower Lebesgue integral taking the supremum over finite-valued
nonnegative simple functions `f : Ω → ℝ≥0` bounded above by `X` (`main.tex:246-256`). -/
noncomputable def textbookFiniteSimpleLintegral (μ : Measure Ω) (X : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ (f : Ω → ℝ≥0) (hf : IsSimpleFun (fun ω ↦ (f ω : ℝ≥0∞))),
    (fun ω ↦ (f ω : ℝ≥0∞)) ≤ X ∧ v = simpleIntegral μ hf}

/-- **Bridge Theorem 1 (extended simple functions)**: the textbook supremum definition
`textbookLintegral μ X` agrees identically with Mathlib's `MeasureTheory.lintegral`
(`main.tex:259-260`). -/
theorem textbookLintegral_eq_lintegral (μ : Measure Ω) (X : Ω → ℝ≥0∞) :
    textbookLintegral μ X = ∫⁻ ω, X ω ∂μ := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro v ⟨f, hf, hle, rfl⟩
    rw [simpleIntegral_eq_lintegral]
    exact lintegral_mono hle
  · rw [MeasureTheory.lintegral_def]
    refine iSup₂_le fun s hs ↦ ?_
    have hs_simple : IsSimpleFun (s : Ω → ℝ≥0∞) := isSimpleFun_of_simpleFunc s
    refine le_sSup ⟨s, hs_simple, hs, ?_⟩
    rw [simpleIntegral_eq_lintegral, SimpleFunc.lintegral_eq_lintegral]

/-- **Bridge Theorem 2 (finite-valued simple functions)**: for every measurable nonnegative
function `X : Ω → ℝ≥0∞`, the supremum over finite-valued nonnegative simple functions `f : Ω → ℝ≥0`
bounded above by `X` agrees with Mathlib's `MeasureTheory.lintegral` (`main.tex:246-260`). -/
theorem textbookFiniteSimpleLintegral_eq_lintegral (μ : Measure Ω) {X : Ω → ℝ≥0∞}
    (hX : Measurable X) :
    textbookFiniteSimpleLintegral μ X = ∫⁻ ω, X ω ∂μ := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro v ⟨f, hf, hle, rfl⟩
    rw [simpleIntegral_eq_lintegral]
    exact lintegral_mono hle
  · rw [MeasureTheory.lintegral_eq_iSup_eapprox_lintegral hX]
    refine iSup_le fun n ↦ ?_
    let fn : Ω → ℝ≥0 := fun ω ↦ (SimpleFunc.eapprox X n ω).toNNReal
    have hcoe : (fun ω ↦ (fn ω : ℝ≥0∞)) = SimpleFunc.eapprox X n := by
      ext ω
      exact ENNReal.coe_toNNReal (SimpleFunc.eapprox_lt_top X n ω).ne
    have hsimple : IsSimpleFun (fun ω ↦ (fn ω : ℝ≥0∞)) := by
      rw [hcoe]
      exact isSimpleFun_of_simpleFunc (SimpleFunc.eapprox X n)
    have hle : (fun ω ↦ (fn ω : ℝ≥0∞)) ≤ X := by
      intro ω
      rw [hcoe]
      simpa only [← SimpleFunc.iSup_eapprox_apply hX ω] using
        le_iSup (fun k ↦ SimpleFunc.eapprox X k ω) n
    refine le_sSup ⟨fn, hsimple, hle, ?_⟩
    rw [simpleIntegral_eq_lintegral]
    simp_rw [hcoe]
    rw [SimpleFunc.lintegral_eq_lintegral]

/-- **Textbook Monotone Convergence Theorem**: deduced from the identification
`textbookLintegral_eq_lintegral` and Mathlib's `MeasureTheory.lintegral_iSup`
(`main.tex:257-265`). -/
theorem textbookLintegral_iSup (μ : Measure Ω) {X : ℕ → Ω → ℝ≥0∞}
    (hX : ∀ n, Measurable (X n)) (hmono : Monotone X) :
    textbookLintegral μ (fun ω ↦ ⨆ n, X n ω) = ⨆ n, textbookLintegral μ (X n) := by
  simp_rw [textbookLintegral_eq_lintegral]
  exact MeasureTheory.lintegral_iSup hX hmono

/-- **Textbook Monotone Convergence Theorem (finite-valued simple-function formulation)**:
deduced from `textbookFiniteSimpleLintegral_eq_lintegral` and `MeasureTheory.lintegral_iSup`
(`main.tex:257-265`). -/
theorem textbookFiniteSimpleLintegral_iSup (μ : Measure Ω) {X : ℕ → Ω → ℝ≥0∞}
    (hX : ∀ n, Measurable (X n)) (hmono : Monotone X) :
    textbookFiniteSimpleLintegral μ (fun ω ↦ ⨆ n, X n ω) =
      ⨆ n, textbookFiniteSimpleLintegral μ (X n) := by
  have hsup_meas : Measurable (fun ω ↦ ⨆ n, X n ω) := Measurable.iSup hX
  rw [textbookFiniteSimpleLintegral_eq_lintegral μ hsup_meas]
  simp_rw [fun n ↦ textbookFiniteSimpleLintegral_eq_lintegral μ (hX n)]
  exact MeasureTheory.lintegral_iSup hX hmono

/-- Concrete non-degenerate evaluation of a two-step simple function
`2 · 1_{[0, 1]} + 5 · 1_{(1, 3]}` on `(ℝ, volume)` via `SimpleDecomposition`, verifying integral
value `12`. -/
theorem textbookLintegral_two_step_example :
    ∃ (f : ℝ → ℝ≥0∞) (d : SimpleDecomposition ℝ f),
      d.integral volume = 12 ∧ textbookLintegral volume f = 12 := by
  let A₀ : Set ℝ := Icc 0 1
  let A₁ : Set ℝ := Ioc 1 3
  let coeff : Fin 2 → ℝ≥0∞ := ![2, 5]
  let sets : Fin 2 → Set ℝ := ![A₀, A₁]
  let f : ℝ → ℝ≥0∞ := fun x ↦ ∑ i : Fin 2, (sets i).indicator (fun _ ↦ coeff i) x
  have hdisj : Pairwise (Disjoint on sets) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx0 hx1
      linarith [hx0.2, hx1.1]
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx0
      linarith [hx0.2, hx1.1]
    · exact absurd rfl hij
  let d : SimpleDecomposition ℝ f := {
    n := 2
    hn := by decide
    coeff := coeff
    sets := sets
    measurable_sets := fun i ↦ by
      fin_cases i
      · exact measurableSet_Icc
      · exact measurableSet_Ioc
    pairwise_disjoint := hdisj
    eq_sum := fun _ ↦ rfl
  }
  have hd : d.integral volume = 12 := by
    rw [SimpleDecomposition.integral, Fin.sum_univ_two]
    simp [d, coeff, sets, A₀, A₁, Real.volume_Icc, Real.volume_Ioc]
    norm_num
  refine ⟨f, d, hd, ?_⟩
  rw [textbookLintegral_eq_lintegral, ← d.integral_eq_lintegral, hd]

end TextbookLintegral

end Papers.arxiv_2607_27298
