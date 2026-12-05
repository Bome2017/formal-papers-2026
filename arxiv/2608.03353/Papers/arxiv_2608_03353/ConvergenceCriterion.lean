module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.Contiguity.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2608_03353.LebesgueSingMass

/-!
# The `(P)` and `(S)` Convergence Criterion and Separation Examples

This module formalizes the verifiable minorant-density hypothesis `(P)` and asymptotic absolute
continuity hypothesis `(S)`, their relation to uniform overlap `(U)`, regularisation `(R)`, and
Le Cam contiguity, the main total-variation convergence and uniqueness theorem on an arbitrary
measurable space `(𝓧, 𝓑_𝓧)`, the uniform-minorant geometric criterion for `(S)`, and the two
canonical examples separating `(P)` and `(S)`.

## Main declarations

* `Papers.arxiv_2608_03353.HasMinorantDensity` and
  `Papers.arxiv_2608_03353.HasMinorantDensity.hasUniformOverlap`: eventual positive minorant
  transition density `(P)` and proof that `(P)` implies uniform overlap `(U)`.
* `Papers.arxiv_2608_03353.HasAsymptoticAbsContAt`,
  `Papers.arxiv_2608_03353.HasAsymptoticAbsCont`,
  `Papers.arxiv_2608_03353.hasAsymptoticAbsContAt_iff_hasRegularisationAt`, and
  `Papers.arxiv_2608_03353.hasAsymptoticAbsCont_iff_hasRegularisation`: asymptotic absolute
  continuity `(S)` and its equivalence with regularisation `(R)` under invariance.
* `Papers.arxiv_2608_03353.IsContiguousToConst` and
  `Papers.arxiv_2608_03353.hasAsymptoticAbsCont_iff_forall_isContiguousToConst`: equivalence of
  `(S)` with Le Cam contiguity `(T ^ n)_x ◁ π` (`MeasureTheory.IsContiguous atTop`) for every
  starting state `x`.
* `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_PS`,
  `Papers.arxiv_2608_03353.hasAsymptoticAbsContAt_of_UR`, and
  `Papers.arxiv_2608_03353.hasRegularisationAt_of_PS`: total-variation convergence and uniqueness
  under `(A)`, `(P)`, and `(S)`, together with the a posteriori upgrade to arbitrary initial laws.
* `Papers.arxiv_2608_03353.singularMass_comp_pow_le_of_uniform_minorant` and
  `Papers.arxiv_2608_03353.hasAsymptoticAbsCont_of_uniform_minorant`: quantitative geometric decay
  of singular mass under an everywhere uniform minorant density.
* `Papers.arxiv_2608_03353.uniformFin2`,
  `Papers.arxiv_2608_03353.hasAsymptoticAbsCont_id_uniformFin2`, and
  `Papers.arxiv_2608_03353.not_hasMinorantDensity_id_uniformFin2`: two-point identity chain
  satisfying `(A)` and `(S)` while violating `(P)`, `(L)`, and total-variation convergence.
* `Papers.arxiv_2608_03353.unitIntervalLebesgue`,
  `Papers.arxiv_2608_03353.escapeNullKernel`, `Papers.arxiv_2608_03353.escapeXSeq`,
  `Papers.arxiv_2608_03353.escapeASeq`, and
  `Papers.arxiv_2608_03353.escapeNullKernel_concrete_separation`: unit-interval chain with null
  escape set satisfying `(A)` and `(P)` while violating `(S)` and total-variation convergence.

## Source correspondence

* `\label{ssec:PS}`, and `\label{lem:PimpliesU}` — `HasMinorantDensity` and
  `HasMinorantDensity.hasUniformOverlap`.
* `\label{ass:S}`, and `\label{rem:whymonotone}` — `HasAsymptoticAbsContAt`,
  `HasAsymptoticAbsCont`, `hasAsymptoticAbsContAt_iff_hasRegularisationAt`,
  `hasAsymptoticAbsCont_iff_hasRegularisation`, and `hasAsymptoticAbsCont_of_forall_exists_ac`.
* `\label{rem:contiguity}` — `IsContiguousToConst`,
  `hasAsymptoticAbsContAt_iff_isContiguousToConst`,
  `hasAsymptoticAbsCont_iff_forall_isContiguousToConst`, and
  `tendsto_singularMass_target_iff_forall_null_seq`.
* `\label{thm:criterion}` and `\label{rem:aposteriori}` — `tendsto_supTVDist_and_unique_of_PS`,
  `hasAsymptoticAbsContAt_of_UR`, `hasRegularisationAt_of_UR`, `hasAsymptoticAbsContAt_of_PS`,
  `hasRegularisationAt_of_PS`, and `hasAsymptoticAbsCont_iff_forall_tendsto_supTVDist_of_PS`.
* `\label{lem:uniformminorant}` — `singularMass_comp_pow_block_le_of_uniform_minorant`,
  `singularMass_comp_pow_le_of_uniform_minorant`, and `hasAsymptoticAbsCont_of_uniform_minorant`.
* `\label{ssec:examples}` and `\label{ex:RnotU}` — `uniformFin2` and the `Fin 2` separation results.
* `\label{ex:UnotR}` — `unitIntervalLebesgue`, `escapeNullKernel`, `escapeXSeq`, `escapeASeq`, and
  the `[0, 1]` separation results.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Eventual Positive Minorant Density and Uniform Overlap -/

section MinorantDensityAndOverlap

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Eventual positive minorant transition density: for every tolerance `ε ∈ (0, 1)` there exist a
positive step count `N ≥ 1`, measurable sets `Y` and `Y'` with `π`-complements of mass at most `ε`,
and a jointly measurable nonnegative kernel density `s` minorizing `(T ^ N)_x` on `Y` whose zero
set in `Y` has `π`-measure at most `ε` for every `y ∈ Y'`. -/
def HasMinorantDensity (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ N : ℕ, 1 ≤ N ∧ ∃ Y Y' : Set 𝓧, MeasurableSet Y ∧ MeasurableSet Y' ∧
      ∃ s : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry s) ∧
        π.real Yᶜ ≤ ε ∧ π.real Y'ᶜ ≤ ε ∧
        (∀ x ∈ Y, ∀ A : Set 𝓧, MeasurableSet A →
          ∫⁻ y in A, (s x y : ℝ≥0∞) ∂π ≤ (T ^ N : Kernel 𝓧 𝓧) x A) ∧
        (∀ y ∈ Y', π.real {x ∈ Y | s x y = 0} ≤ ε)

theorem hasMinorantDensity_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasMinorantDensity T π = (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ N : ℕ, 1 ≤ N ∧ ∃ Y Y' : Set 𝓧, MeasurableSet Y ∧ MeasurableSet Y' ∧
        ∃ s : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry s) ∧
          π.real Yᶜ ≤ ε ∧ π.real Y'ᶜ ≤ ε ∧
          (∀ x ∈ Y, ∀ A : Set 𝓧, MeasurableSet A →
            ∫⁻ y in A, (s x y : ℝ≥0∞) ∂π ≤ (T ^ N : Kernel 𝓧 𝓧) x A) ∧
          (∀ y ∈ Y', π.real {x ∈ Y | s x y = 0} ≤ ε)) := rfl

theorem hasMinorantDensity_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasMinorantDensity T π ↔ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ N : ℕ, 1 ≤ N ∧ ∃ Y Y' : Set 𝓧, MeasurableSet Y ∧ MeasurableSet Y' ∧
        ∃ s : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry s) ∧
          π.real Yᶜ ≤ ε ∧ π.real Y'ᶜ ≤ ε ∧
          (∀ x ∈ Y, ∀ A : Set 𝓧, MeasurableSet A →
            ∫⁻ y in A, (s x y : ℝ≥0∞) ∂π ≤ (T ^ N : Kernel 𝓧 𝓧) x A) ∧
          (∀ y ∈ Y', π.real {x ∈ Y | s x y = 0} ≤ ε) := Iff.rfl

/-- An eventual positive minorant transition density implies the uniform overlap property. -/
theorem HasMinorantDensity.hasUniformOverlap {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hP : HasMinorantDensity T π) :
    HasUniformOverlap T π := by
  intro M hM
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  set ε : ℝ := 1 / (16 * M)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_one : ε < 1 := by
    have hle : ε ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨N, hN, Y, Y', hY, hY', s, hs, hYc, hY'c, hminor, hzero⟩ := hP ε hε_pos hε_lt_one
  have hYc' : π.real Yᶜ ≤ 1 / (4 * M) :=
    hYc.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  obtain ⟨γ, hγ_pos, hγ_le, hov⟩ :=
    exists_overlap_of_minorant hM N hY hY' hs hYc' hY'c hminor hzero
  exact ⟨N, hN, γ, hγ_pos, hγ_le, hov⟩

end MinorantDensityAndOverlap

/-! ### Asymptotic Absolute Continuity and Equivalence with Regularisation -/

section AsymptoticAbsContAndRegularisation

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Asymptotic absolute continuity at a fixed initial measure `μ`: the singular mass of
`(T ^ n) ∘ₘ μ` with respect to `π` vanishes as `n → ∞`. -/
def HasAsymptoticAbsContAt (T : Kernel 𝓧 𝓧) (π μ : Measure 𝓧) : Prop :=
  Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)

theorem hasAsymptoticAbsContAt_def (T : Kernel 𝓧 𝓧) (π μ : Measure 𝓧) :
    HasAsymptoticAbsContAt T π μ =
      Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) := rfl

theorem hasAsymptoticAbsContAt_iff {T : Kernel 𝓧 𝓧} {π μ : Measure 𝓧} :
    HasAsymptoticAbsContAt T π μ ↔
      Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) := Iff.rfl

/-- Pointwise asymptotic absolute continuity: for every starting point `x : 𝓧`, the singular mass
of `(T ^ n) x` with respect to `π` converges to `0` as `n → ∞`. -/
def HasAsymptoticAbsCont (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)

theorem hasAsymptoticAbsCont_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasAsymptoticAbsCont T π =
      (∀ x : 𝓧, Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) := rfl

theorem hasAsymptoticAbsCont_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasAsymptoticAbsCont T π ↔
      ∀ x : 𝓧, Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) := Iff.rfl

/-- Pointwise asymptotic absolute continuity is equivalent to asymptotic absolute continuity at
every Dirac initial measure. -/
theorem hasAsymptoticAbsCont_iff_forall_dirac {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasAsymptoticAbsCont T π ↔ ∀ x : 𝓧, HasAsymptoticAbsContAt T π (Measure.dirac x) :=
  forall_congr' fun x ↦ by
    simp only [HasAsymptoticAbsContAt, Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x]

private theorem ac_of_le_smul {ρ π : Measure 𝓧} {M : ℝ} (hdom : ρ ≤ ENNReal.ofReal M • π) :
    ρ ≪ π :=
  Measure.AbsolutelyContinuous.mk fun A _ hπA ↦
    le_antisymm ((hdom A).trans (by simp [hπA])) zero_le

/-- Asymptotic absolute continuity at a probability measure `μ` implies regularisation at `μ`. -/
theorem HasAsymptoticAbsContAt.hasRegularisationAt {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π μ : Measure 𝓧} [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (hS : HasAsymptoticAbsContAt T π μ) :
    HasRegularisationAt T π μ := by
  intro ε hε₀ hε₁
  obtain ⟨n₁, hn₁⟩ := ((tendsto_order.mp hS).2 (ε / 2) (half_pos hε₀)).exists
  obtain ⟨γ, hγ_prob, hγ_ac, hγ_dist⟩ :=
    exists_prob_ac_supTVDist_eq_singularMass ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ μ) π
  let _ := hγ_prob
  obtain ⟨M, hM, ρ, hρ_prob, hρ_dom, hρ_dist⟩ :=
    exists_dominated_prob_supTVDist_le hγ_ac (half_pos hε₀) (by linarith)
  let _ := hρ_prob
  refine ⟨n₁, M, hM, ρ, hρ_prob, hρ_dom, ?_⟩
  linarith [supTVDist_triangle ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ μ) γ ρ]

/-- Under `T`-invariance of `π`, regularisation at a probability measure `μ` implies asymptotic
absolute continuity at `μ`. -/
theorem HasRegularisationAt.hasAsymptoticAbsContAt {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π μ : Measure 𝓧} [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (hπ : T.Invariant π) (hR : HasRegularisationAt T π μ) :
    HasAsymptoticAbsContAt T π μ := by
  rw [HasAsymptoticAbsContAt, tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦ hc.trans_le (singularMass_nonneg _ _),
    fun ε hε ↦ ?_⟩
  set ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_lt_one : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨n₁, M, _, ρ, hρ_prob, hρ_dom, hρ_dist⟩ := hR ε' hε'_pos hε'_lt_one
  let _ := hρ_prob
  have hsing_n₁ : singularMass ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ μ) π ≤ ε' :=
    (singularMass_le_supTVDist_of_ac (ac_of_le_smul hρ_dom)).trans hρ_dist
  refine eventually_atTop.mpr ⟨n₁, fun n hn ↦ ?_⟩
  have hmono := antitone_singularMass_comp_pow T hπ μ hn
  have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  exact (hmono.trans hsing_n₁).trans_lt hε'_lt

/-- Under `T`-invariance of `π`, asymptotic absolute continuity at `μ` is equivalent to
regularisation at `μ`. -/
theorem hasAsymptoticAbsContAt_iff_hasRegularisationAt {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π μ : Measure 𝓧} [IsProbabilityMeasure π] [IsProbabilityMeasure μ] (hπ : T.Invariant π) :
    HasAsymptoticAbsContAt T π μ ↔ HasRegularisationAt T π μ :=
  ⟨HasAsymptoticAbsContAt.hasRegularisationAt, HasRegularisationAt.hasAsymptoticAbsContAt hπ⟩

/-- Under `T`-invariance of `π`, pointwise asymptotic absolute continuity is equivalent to
pointwise regularisation. -/
theorem hasAsymptoticAbsCont_iff_hasRegularisation {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) :
    HasAsymptoticAbsCont T π ↔ HasRegularisation T π := by
  rw [hasAsymptoticAbsCont_iff_forall_dirac, hasRegularisation_iff_forall_dirac]
  exact forall_congr' fun _ ↦ hasAsymptoticAbsContAt_iff_hasRegularisationAt hπ

/-- If `(T ^ n₀) ∘ₘ μ ≪ π` at a single step `n₀`, then `HasAsymptoticAbsContAt T π μ` holds under
`T`-invariance of `π`. -/
theorem hasAsymptoticAbsContAt_of_exists_ac {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π μ : Measure 𝓧} [IsProbabilityMeasure π] [IsProbabilityMeasure μ] (hπ : T.Invariant π)
    (hac : ∃ n₀ : ℕ, ((T ^ n₀ : Kernel 𝓧 𝓧) ∘ₘ μ) ≪ π) :
    HasAsymptoticAbsContAt T π μ := by
  obtain ⟨n₀, hn₀⟩ := hac
  have h0 : singularMass ((T ^ n₀ : Kernel 𝓧 𝓧) ∘ₘ μ) π = 0 :=
    (singularMass_eq_zero_iff _ _).mpr hn₀
  refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ le_antisymm ?_
    (singularMass_nonneg _ _)
  exact (antitone_singularMass_comp_pow T hπ μ hn).trans_eq h0

/-- If from every starting state `x` some iterate `(T ^ n₀) x` is absolutely continuous with
respect to `π`, then `HasAsymptoticAbsCont T π` holds under `T`-invariance of `π`. -/
theorem hasAsymptoticAbsCont_of_forall_exists_ac {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hac : ∀ x : 𝓧, ∃ n₀ : ℕ, (T ^ n₀ : Kernel 𝓧 𝓧) x ≪ π) :
    HasAsymptoticAbsCont T π := by
  rw [hasAsymptoticAbsCont_iff_forall_dirac]
  intro x
  obtain ⟨n₀, hn₀⟩ := hac x
  refine hasAsymptoticAbsContAt_of_exists_ac hπ ⟨n₀, ?_⟩
  rwa [Measure.dirac_bind (T ^ n₀ : Kernel 𝓧 𝓧).measurable x]

end AsymptoticAbsContAndRegularisation

/-! ### Characterization via Le Cam Contiguity -/

section ContiguityCharacterization

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Contiguity `Q_n ◁ P` of a sequence of measures `Q` with respect to a fixed measure `P`,
specializing `MeasureTheory.IsContiguous` along `atTop`. -/
abbrev IsContiguousToConst (Q : ℕ → Measure 𝓧) (P : Measure 𝓧) : Prop :=
  MeasureTheory.IsContiguous atTop Q (fun _ ↦ P)

theorem isContiguousToConst_def (Q : ℕ → Measure 𝓧) (P : Measure 𝓧) :
    IsContiguousToConst Q P = MeasureTheory.IsContiguous atTop Q (fun _ ↦ P) := rfl

theorem isContiguousToConst_iff {Q : ℕ → Measure 𝓧} {P : Measure 𝓧}
    [∀ n, IsFiniteMeasure (Q n)] [IsFiniteMeasure P] :
    IsContiguousToConst Q P ↔ ∀ A : ℕ → Set 𝓧, (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ (Q n).real (A n)) atTop (𝓝 0) :=
  MeasureTheory.isContiguous_iff_tendsto_measureReal

private theorem pow_add_comp_measure' (T : Kernel 𝓧 𝓧) (m n : ℕ) (μ : Measure 𝓧) :
    (T ^ (m + n) : Kernel 𝓧 𝓧) ∘ₘ μ = (T ^ m : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) := by
  rw [pow_add]; exact Measure.comp_assoc.symm

/-- Under `T`-invariance of `π`, asymptotic absolute continuity at `μ` implies Le Cam contiguity of
`(T ^ n) ∘ₘ μ` to `π`. -/
theorem HasAsymptoticAbsContAt.isContiguousToConst {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π μ : Measure 𝓧} [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    (hπ : T.Invariant π) (hS : HasAsymptoticAbsContAt T π μ) :
    IsContiguousToConst (fun n ↦ (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π := by
  rw [isContiguousToConst_iff]
  intro A hA hπA
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦ hc.trans_le measureReal_nonneg, fun ε hε ↦ ?_⟩
  set ε' : ℝ := min (ε / 3) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_lt_one : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨n₁, M, hM, ρ, hρ_prob, hρ_dom, hρ_dist⟩ :=
    hS.hasRegularisationAt ε' hε'_pos hε'_lt_one
  let _ := hρ_prob
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hMπ_tendsto : Tendsto (fun n ↦ M * π.real (A n)) atTop (𝓝 0) := by
    simpa using hπA.const_mul M
  obtain ⟨n₂, hn₂⟩ := ((tendsto_order.mp hMπ_tendsto).2 ε' hε'_pos).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  have hn₁ : n₁ ≤ n := (le_max_left n₁ n₂).trans hn
  have hn₂' : n₂ ≤ n := (le_max_right n₁ n₂).trans hn
  have hsplit : (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ =
      (T ^ (n - n₁) : Kernel 𝓧 𝓧) ∘ₘ ((T ^ n₁ : Kernel 𝓧 𝓧) ∘ₘ μ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn₁, pow_add_comp_measure']
  have htv_le : supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) ((T ^ (n - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ) ≤ ε' :=
    hsplit ▸ (supTVDist_comp_pow_le T (n - n₁) _ ρ).trans hρ_dist
  have hdiff_le : ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ).real (A n) -
      ((T ^ (n - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ).real (A n) ≤ ε' :=
    ((le_abs_self _).trans (abs_measureReal_sub_le_supTVDist _ _ (hA n))).trans htv_le
  have hdom_n := comp_pow_le_smul_of_invariant hπ hρ_dom (n - n₁)
  have hρ_le : ((T ^ (n - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ).real (A n) ≤ M * π.real (A n) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top π (A n))) (hdom_n (A n))
    change ((T ^ (n - n₁) : Kernel 𝓧 𝓧) ∘ₘ ρ).real (A n) ≤ (ENNReal.ofReal M * π (A n)).toReal at h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le] at h
  have hMπ_lt : M * π.real (A n) < ε' := hn₂ n hn₂'
  have h2ε' : 2 * ε' < ε := by linarith [min_le_left (ε / 3) (1 / 2)]
  linarith

/-- Contiguity of a sequence of finite measures `Q n` to a finite measure `P` forces the singular
mass `singularMass (Q n) P` to converge to `0`. -/
theorem IsContiguousToConst.tendsto_singularMass {Q : ℕ → Measure 𝓧} {P : Measure 𝓧}
    [∀ n, IsFiniteMeasure (Q n)] [IsFiniteMeasure P] (hC : IsContiguousToConst Q P) :
    Tendsto (fun n ↦ singularMass (Q n) P) atTop (𝓝 0) := by
  classical
  choose A hAm hPA hsing using fun n ↦ exists_carrier_singPart (Q n) P
  have hP0 : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 0) := by
    have hzero : (fun n ↦ P.real (A n)) = fun _ ↦ 0 := by
      ext n; simp [Measure.real, hPA n]
    rw [hzero]; exact tendsto_const_nhds
  have hQ0 := isContiguousToConst_iff.mp hC A hAm hP0
  refine hQ0.congr' (Eventually.of_forall fun n ↦ ?_)
  exact measureReal_carrier_eq_singularMass (hAm n) (hPA n) (hsing n)

/-- Under `T`-invariance of `π`, asymptotic absolute continuity at `μ` is equivalent to Le Cam
contiguity of `(T ^ n) ∘ₘ μ` to `π`. -/
theorem hasAsymptoticAbsContAt_iff_isContiguousToConst {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π μ : Measure 𝓧} [IsProbabilityMeasure π] [IsProbabilityMeasure μ] (hπ : T.Invariant π) :
    HasAsymptoticAbsContAt T π μ ↔
      MeasureTheory.IsContiguous atTop (fun n ↦ (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (fun _ ↦ π) :=
  ⟨HasAsymptoticAbsContAt.isContiguousToConst hπ, IsContiguousToConst.tendsto_singularMass⟩

/-- Under `T`-invariance of `π`, pointwise asymptotic absolute continuity is equivalent to Le Cam
contiguity `(T ^ n) x ◁ π` for every starting state `x : 𝓧`. -/
theorem hasAsymptoticAbsCont_iff_forall_isContiguousToConst {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) :
    HasAsymptoticAbsCont T π ↔
      ∀ x : 𝓧, MeasureTheory.IsContiguous atTop (fun n ↦ (T ^ n : Kernel 𝓧 𝓧) x) (fun _ ↦ π) := by
  rw [hasAsymptoticAbsCont_iff_forall_dirac]
  refine forall_congr' fun x ↦ (hasAsymptoticAbsContAt_iff_isContiguousToConst hπ).trans ?_
  simp only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x]

/-- Null-set characterization of vanishing reversed singular mass: `singularMass P (Q n) → 0` if
and only if `P(A n) → 0` for every sequence of measurable events `A n` with `Q n (A n) = 0`. -/
theorem tendsto_singularMass_target_iff_forall_null_seq {Q : ℕ → Measure 𝓧} {P : Measure 𝓧}
    [∀ n, IsFiniteMeasure (Q n)] [IsFiniteMeasure P] :
    Tendsto (fun n ↦ singularMass P (Q n)) atTop (𝓝 0) ↔
      ∀ A : ℕ → Set 𝓧, (∀ n, MeasurableSet (A n)) → (∀ n, Q n (A n) = 0) →
        Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 0) := by
  refine ⟨fun hlim A _ hQA ↦ ?_, fun hnull ↦ ?_⟩
  · exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_le_singularMass_of_null (hQA n)) hlim
  · classical
    choose A hAm hQA hsing using fun n ↦ exists_carrier_singPart P (Q n)
    refine (hnull A hAm hQA).congr' (Eventually.of_forall fun n ↦ ?_)
    exact measureReal_carrier_eq_singularMass (hAm n) (hQA n) (hsing n)

end ContiguityCharacterization

/-! ### Main Convergence Theorem and A Posteriori Upgrade -/

section ConvergenceTheoremAndAPosteriori

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **The convergence theorem**: if `π` is an invariant probability measure of a Markov kernel `T`
satisfying `HasMinorantDensity T π` and `HasAsymptoticAbsCont T π`, then `(T ^ n) ∘ₘ μ` converges
to `π` in supremum total variation distance from every initial probability measure `μ`, and `π` is
the unique invariant probability measure of `T`. -/
theorem tendsto_supTVDist_and_unique_of_PS {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) :=
  tendsto_supTVDist_and_unique_of_UR hπ hP.hasUniformOverlap
    ((hasAsymptoticAbsCont_iff_hasRegularisation hπ).mp hS)

/-- Total-variation convergence from any initial probability measure `μ` under `T.Invariant π`,
`HasMinorantDensity T π`, and `HasAsymptoticAbsCont T π`. -/
theorem tendsto_supTVDist_of_PS {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) :=
  (tendsto_supTVDist_and_unique_of_PS hπ hP hS).1 μ inferInstance

/-- Uniqueness of the invariant probability measure under `T.Invariant π`,
`HasMinorantDensity T π`, and `HasAsymptoticAbsCont T π`. -/
theorem unique_invariant_of_PS {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π π' : Measure 𝓧} [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (hπ : T.Invariant π) (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π)
    (hπ' : T.Invariant π') : π' = π :=
  (tendsto_supTVDist_and_unique_of_PS hπ hP hS).2 π' inferInstance hπ'

/-- **A posteriori upgrade**: under `T`-invariance of `π`, uniform overlap, and pointwise
regularisation, asymptotic absolute continuity holds at every initial probability measure `μ`. -/
theorem hasAsymptoticAbsContAt_of_UR {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    HasAsymptoticAbsContAt T π μ :=
  (tendsto_singularMass_comp_of_tendsto_supTVDist T π μ
    ((tendsto_supTVDist_and_unique_of_UR hπ hU hR).1 μ inferInstance)).1

/-- **A posteriori upgrade**: under `T`-invariance of `π`, uniform overlap, and pointwise
regularisation, regularisation holds at every initial probability measure `μ`. -/
theorem hasRegularisationAt_of_UR {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hU : HasUniformOverlap T π) (hR : HasRegularisation T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    HasRegularisationAt T π μ :=
  (hasAsymptoticAbsContAt_of_UR hπ hU hR μ).hasRegularisationAt

/-- **A posteriori upgrade**: under `T.Invariant π`, `HasMinorantDensity T π`, and
`HasAsymptoticAbsCont T π`, asymptotic absolute continuity holds at every initial probability
measure `μ`. -/
theorem hasAsymptoticAbsContAt_of_PS {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    HasAsymptoticAbsContAt T π μ :=
  hasAsymptoticAbsContAt_of_UR hπ hP.hasUniformOverlap
    ((hasAsymptoticAbsCont_iff_hasRegularisation hπ).mp hS) μ

/-- **A posteriori upgrade**: under `T.Invariant π`, `HasMinorantDensity T π`, and
`HasAsymptoticAbsCont T π`, regularisation holds at every initial probability measure `μ`. -/
theorem hasRegularisationAt_of_PS {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hP : HasMinorantDensity T π) (hS : HasAsymptoticAbsCont T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    HasRegularisationAt T π μ :=
  (hasAsymptoticAbsContAt_of_PS hπ hP hS μ).hasRegularisationAt

/-- Under `T`-invariance of `π` and `HasMinorantDensity T π`, pointwise asymptotic absolute
continuity is equivalent to global asymptotic absolute continuity and to total-variation
convergence from every initial probability measure. -/
theorem hasAsymptoticAbsCont_iff_forall_tendsto_supTVDist_of_PS {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hP : HasMinorantDensity T π) :
    (HasAsymptoticAbsCont T π ↔
      ∀ μ : Measure 𝓧, IsProbabilityMeasure μ → HasAsymptoticAbsContAt T π μ) ∧
    (HasAsymptoticAbsCont T π ↔
      ∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) := by
  refine ⟨⟨fun hS μ hμ ↦ @hasAsymptoticAbsContAt_of_PS _ _ T _ π _ hπ hP hS μ hμ, fun hall ↦ ?_⟩,
    ⟨fun hS μ hμ ↦ @tendsto_supTVDist_of_PS _ _ T _ π _ hπ hP hS μ hμ, fun hconv x ↦ ?_⟩⟩
  · rw [hasAsymptoticAbsCont_iff_forall_dirac]
    exact fun x ↦ hall (Measure.dirac x) inferInstance
  · have hdirac := hconv (Measure.dirac x) inferInstance
    simp only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] at hdirac
    exact (tendsto_singularMass_of_tendsto_supTVDist T π x hdirac).1

end ConvergenceTheoremAndAPosteriori

/-! ### Uniform Minorant Criterion for Asymptotic Absolute Continuity -/

section UniformMinorantCriterion

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem comp_real_univ_eq (κ : Kernel 𝓧 𝓧) [IsMarkovKernel κ] (α : Measure 𝓧) :
    (κ ∘ₘ α).real Set.univ = α.real Set.univ := by
  rw [Measure.real, Measure.real, Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp

/-- One `N`-step block of a uniform minorant of mass at least `c` contracts the singular mass of
any finite measure `α` with respect to an invariant probability measure `π` by at least `1 - c`. -/
theorem singularMass_comp_pow_block_le_of_uniform_minorant {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    {N : ℕ} {c : ℝ} (hc₀ : 0 < c)
    {u : 𝓧 → 𝓧 → ℝ≥0} (hu : Measurable (Function.uncurry u))
    (hminor : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      ∫⁻ y in A, (u x y : ℝ≥0∞) ∂π ≤ (T ^ N : Kernel 𝓧 𝓧) x A)
    (hmass : ∀ x : 𝓧, ENNReal.ofReal c ≤ ∫⁻ y, (u x y : ℝ≥0∞) ∂π)
    (α : Measure 𝓧) [IsFiniteMeasure α] :
    singularMass ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ α) π ≤ (1 - c) * singularMass α π := by
  set α_ac : Measure 𝓧 := acPart α π
  set σ : Measure 𝓧 := singPart α π
  set γ₁ : Measure 𝓧 := (T ^ N : Kernel 𝓧 𝓧) ∘ₘ α_ac
  set γ₂ : Measure 𝓧 := π.withDensity fun y ↦ ∫⁻ x, (u x y : ℝ≥0∞) ∂σ
  have hγ₁_ac : γ₁ ≪ π :=
    ac_comp_of_invariant (hπ.pow N) (acPart_absolutelyContinuous α π)
  have hγ₂_ac : γ₂ ≪ π := withDensity_absolutelyContinuous π _
  have hswap : Measurable (Function.uncurry fun y x : 𝓧 ↦ (u x y : ℝ≥0∞)) :=
    hu.coe_nnreal_ennreal.comp measurable_swap
  have hγ₂_le : γ₂ ≤ (T ^ N : Kernel 𝓧 𝓧) ∘ₘ σ := Measure.le_iff.mpr fun A hA ↦ by
    calc
      γ₂ A = ∫⁻ y in A, (∫⁻ x, (u x y : ℝ≥0∞) ∂σ) ∂π := withDensity_apply _ hA
      _ = ∫⁻ x, (∫⁻ y in A, (u x y : ℝ≥0∞) ∂π) ∂σ := by
        rw [lintegral_lintegral_swap hswap.aemeasurable]
      _ ≤ ∫⁻ x, (T ^ N : Kernel 𝓧 𝓧) x A ∂σ := lintegral_mono fun x ↦ hminor x A hA
      _ = ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ σ) A :=
        (Measure.bind_apply hA (T ^ N : Kernel 𝓧 𝓧).aemeasurable).symm
  let _ : IsFiniteMeasure γ₂ := isFiniteMeasure_of_le ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ σ) hγ₂_le
  have hsum_le : γ₁ + γ₂ ≤ (T ^ N : Kernel 𝓧 𝓧) ∘ₘ α := by
    have hα_split : (T ^ N : Kernel 𝓧 𝓧) ∘ₘ α = γ₁ + (T ^ N : Kernel 𝓧 𝓧) ∘ₘ σ := by
      conv_lhs => rw [eq_acPart_add_singPart α π, Measure.comp_add]
    rw [hα_split]
    exact add_le_add le_rfl hγ₂_le
  have hsum_ac : γ₁ + γ₂ ≪ π := hγ₁_ac.add_left hγ₂_ac
  have hγ₂_univ_ge : c * singularMass α π ≤ γ₂.real Set.univ := by
    have hlin : ENNReal.ofReal c * σ Set.univ ≤ γ₂ Set.univ := by
      calc
        ENNReal.ofReal c * σ Set.univ = ∫⁻ _, ENNReal.ofReal c ∂σ := by
          rw [lintegral_const, mul_comm]
        _ ≤ ∫⁻ x, (∫⁻ y, (u x y : ℝ≥0∞) ∂π) ∂σ := lintegral_mono hmass
        _ = ∫⁻ y, (∫⁻ x, (u x y : ℝ≥0∞) ∂σ) ∂π := by
          rw [lintegral_lintegral_swap hu.coe_nnreal_ennreal.aemeasurable]
        _ = γ₂ Set.univ := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hreal := ENNReal.toReal_mono (measure_ne_top γ₂ Set.univ) hlin
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀.le] at hreal
    rwa [singularMass_eq_singPart_real_univ α π]
  have hγ₁_univ : γ₁.real Set.univ = α.real Set.univ - singularMass α π := by
    rw [comp_real_univ_eq, singularMass_eq_univ_sub_acPart α π]
    ring
  have hsum_univ : (γ₁ + γ₂).real Set.univ = γ₁.real Set.univ + γ₂.real Set.univ := by
    simp only [Measure.real, add_apply]
    exact ENNReal.toReal_add (measure_ne_top γ₁ Set.univ) (measure_ne_top γ₂ Set.univ)
  have hsup : (γ₁ + γ₂).real Set.univ ≤
      sSup (singularMassAdmissible ((T ^ N : Kernel 𝓧 𝓧) ∘ₘ α) π) :=
    le_csSup (bddAbove_singularMassAdmissible _ _) ⟨γ₁ + γ₂, ⟨hsum_le, hsum_ac⟩, rfl⟩
  rw [singularMass_def, comp_real_univ_eq]
  linarith

/-- **Uniform minorant criterion**: if `(T ^ N)_x` admits a jointly measurable nonnegative
`π`-minorant `u` of mass at least `c ∈ (0, 1]` at every starting point `x : 𝓧`, then
`singularMass ((T ^ n) ∘ₘ μ) π ≤ (1 - c) ^ (n / N)` uniformly over all probability measures `μ`
and step counts `n : ℕ`. -/
theorem singularMass_comp_pow_le_of_uniform_minorant {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {u : 𝓧 → 𝓧 → ℝ≥0} (hu : Measurable (Function.uncurry u))
    (hminor : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      ∫⁻ y in A, (u x y : ℝ≥0∞) ∂π ≤ (T ^ N : Kernel 𝓧 𝓧) x A)
    (hmass : ∀ x : 𝓧, ENNReal.ofReal c ≤ ∫⁻ y, (u x y : ℝ≥0∞) ∂π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] (n : ℕ) :
    singularMass ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π ≤ (1 - c) ^ (n / N) := by
  have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc₁
  have hblock : ∀ k : ℕ,
      singularMass ((T ^ (k * N) : Kernel 𝓧 𝓧) ∘ₘ μ) π ≤ (1 - c) ^ k := fun k ↦ by
    induction k with
    | zero =>
      simpa [pow_zero, Kernel.one_def] using singularMass_le_one μ π
    | succ k ih =>
      have hstep : (T ^ ((k + 1) * N) : Kernel 𝓧 𝓧) ∘ₘ μ =
          (T ^ N : Kernel 𝓧 𝓧) ∘ₘ ((T ^ (k * N) : Kernel 𝓧 𝓧) ∘ₘ μ) := by
        rw [show (k + 1) * N = N + k * N by ring, pow_add_comp_measure']
      calc
        singularMass ((T ^ ((k + 1) * N) : Kernel 𝓧 𝓧) ∘ₘ μ) π
            ≤ (1 - c) * singularMass ((T ^ (k * N) : Kernel 𝓧 𝓧) ∘ₘ μ) π := by
          rw [hstep]
          exact singularMass_comp_pow_block_le_of_uniform_minorant hπ hc₀ hu hminor hmass _
        _ ≤ (1 - c) * (1 - c) ^ k := mul_le_mul_of_nonneg_left ih h1c_nn
        _ = (1 - c) ^ (k + 1) := by ring
  exact (antitone_singularMass_comp_pow T hπ μ ((Nat.le_div_iff_mul_le hN).mp le_rfl)).trans
    (hblock (n / N))

/-- Pointwise geometric decay of `singularMass ((T ^ n) x) π` under an everywhere uniform minorant
density. -/
theorem singularMass_pow_apply_le_of_uniform_minorant {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {u : 𝓧 → 𝓧 → ℝ≥0} (hu : Measurable (Function.uncurry u))
    (hminor : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      ∫⁻ y in A, (u x y : ℝ≥0∞) ∂π ≤ (T ^ N : Kernel 𝓧 𝓧) x A)
    (hmass : ∀ x : 𝓧, ENNReal.ofReal c ≤ ∫⁻ y, (u x y : ℝ≥0∞) ∂π)
    (x : 𝓧) (n : ℕ) :
    singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π ≤ (1 - c) ^ (n / N) := by
  simpa only [Measure.dirac_bind (T ^ n : Kernel 𝓧 𝓧).measurable x] using
    singularMass_comp_pow_le_of_uniform_minorant hπ hN hc₀ hc₁ hu hminor hmass (Measure.dirac x) n

/-- An everywhere uniform minorant density of mass at least `c ∈ (0, 1]` implies
`HasAsymptoticAbsCont T π`. -/
theorem hasAsymptoticAbsCont_of_uniform_minorant {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {u : 𝓧 → 𝓧 → ℝ≥0} (hu : Measurable (Function.uncurry u))
    (hminor : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      ∫⁻ y in A, (u x y : ℝ≥0∞) ∂π ≤ (T ^ N : Kernel 𝓧 𝓧) x A)
    (hmass : ∀ x : 𝓧, ENNReal.ofReal c ≤ ∫⁻ y, (u x y : ℝ≥0∞) ∂π) :
    HasAsymptoticAbsCont T π := by
  intro x
  have hdiv : Tendsto (fun n : ℕ ↦ n / N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * N, fun n hn ↦ (Nat.le_div_iff_mul_le hN).mpr hn⟩
  have hgeom : Tendsto (fun n : ℕ ↦ (1 - c) ^ (n / N)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hc₁) (sub_lt_self 1 hc₀)).comp hdiv
  exact squeeze_zero (fun _ ↦ singularMass_nonneg _ _)
    (singularMass_pow_apply_le_of_uniform_minorant hπ hN hc₀ hc₁ hu hminor hmass x) hgeom

end UniformMinorantCriterion

/-! ### Separation Example: Asymptotic Absolute Continuity Without Minorant Density -/

section SeparationExampleSWithoutP

/-- The uniform probability distribution `(1 / 2) (δ_0 + δ_1)` on the two-element space `Fin 2`. -/
noncomputable def uniformFin2 : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

theorem uniformFin2_def :
    uniformFin2 = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) := rfl

@[simp] theorem uniformFin2_singleton (x : Fin 2) :
    uniformFin2 {x} = (2 : ℝ≥0∞)⁻¹ := by
  fin_cases x <;> simp [uniformFin2]

@[simp] theorem uniformFin2_real_singleton (x : Fin 2) :
    uniformFin2.real {x} = 1 / 2 := by
  rw [Measure.real, uniformFin2_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

instance instIsProbabilityMeasureUniformFin2 : IsProbabilityMeasure uniformFin2 := by
  refine ⟨?_⟩
  rw [uniformFin2, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private theorem id_pow_eq (α : Type*) [MeasurableSpace α] (n : ℕ) :
    ((Kernel.id : Kernel α α) ^ n : Kernel α α) = Kernel.id := by
  rw [← Kernel.one_def, one_pow]

/-- The uniform distribution on `Fin 2` is invariant under the identity kernel. -/
theorem id_invariant_uniformFin2 : (Kernel.id : Kernel (Fin 2) (Fin 2)).Invariant uniformFin2 :=
  Measure.id_comp

/-- Every probability measure `μ` on `Fin 2` satisfies `μ ≤ 2 • uniformFin2`. -/
theorem le_two_smul_uniformFin2 (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    μ ≤ ENNReal.ofReal 2 • uniformFin2 := by
  have h2 : ENNReal.ofReal 2 • uniformFin2 = Measure.dirac 0 + Measure.dirac 1 := by
    rw [uniformFin2, smul_smul, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
  rw [h2]
  refine Measure.le_iff.mpr fun A _ ↦ ?_
  have hsplit : A = (A ∩ {0}) ∪ (A ∩ {1}) := by
    ext x; fin_cases x <;> simp
  calc
    μ A ≤ μ (A ∩ {0}) + μ (A ∩ {1}) := by
      conv_lhs => rw [hsplit]
      exact measure_union_le _ _
    _ ≤ Measure.dirac (0 : Fin 2) A + Measure.dirac (1 : Fin 2) A := by
      refine add_le_add ?_ ?_
      · by_cases h0 : (0 : Fin 2) ∈ A
        · rw [Measure.dirac_apply_of_mem h0]; exact prob_le_one
        · have he : A ∩ {(0 : Fin 2)} = ∅ := by
            ext x
            simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
            rintro ⟨hxA, rfl⟩; exact h0 hxA
          simp [he]
      · by_cases h1 : (1 : Fin 2) ∈ A
        · rw [Measure.dirac_apply_of_mem h1]; exact prob_le_one
        · have he : A ∩ {(1 : Fin 2)} = ∅ := by
            ext x
            simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
            rintro ⟨hxA, rfl⟩; exact h1 hxA
          simp [he]
    _ = ((Measure.dirac 0 + Measure.dirac 1 : Measure (Fin 2)) A) := (add_apply _ _ A).symm

/-- Every measure on `Fin 2` is absolutely continuous with respect to `uniformFin2`. -/
theorem absolutelyContinuous_uniformFin2 (μ : Measure (Fin 2)) : μ ≪ uniformFin2 := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
  have h0 : (0 : Fin 2) ∉ A := fun hx ↦ by
    have hle := measure_mono (singleton_subset_iff.mpr hx) (μ := uniformFin2)
    rw [uniformFin2_singleton, hA] at hle
    exact absurd hle (by simp)
  have h1 : (1 : Fin 2) ∉ A := fun hx ↦ by
    have hle := measure_mono (singleton_subset_iff.mpr hx) (μ := uniformFin2)
    rw [uniformFin2_singleton, hA] at hle
    exact absurd hle (by simp)
  have hempty : A = ∅ := by
    ext x; fin_cases x <;> simp [h0, h1]
  simp [hempty]

/-- Every finite measure on `Fin 2` has zero singular mass relative to `uniformFin2` along all
iterates of `Kernel.id`. -/
@[simp] theorem singularMass_id_pow_uniformFin2 (μ : Measure (Fin 2)) [IsFiniteMeasure μ] (n : ℕ) :
    singularMass (((Kernel.id : Kernel (Fin 2) (Fin 2)) ^ n) ∘ₘ μ) uniformFin2 = 0 := by
  rw [id_pow_eq, Measure.id_comp, singularMass_eq_zero_iff]
  exact absolutelyContinuous_uniformFin2 μ

/-- The identity kernel on `Fin 2` satisfies `HasAsymptoticAbsCont` with respect to `uniformFin2`.
-/
theorem hasAsymptoticAbsCont_id_uniformFin2 :
    HasAsymptoticAbsCont (Kernel.id : Kernel (Fin 2) (Fin 2)) uniformFin2 := by
  rw [hasAsymptoticAbsCont_iff_forall_dirac]
  intro x
  simp [HasAsymptoticAbsContAt]

/-- The identity kernel on `Fin 2` does **not** satisfy `HasMinorantDensity` with respect to
`uniformFin2`. -/
theorem not_hasMinorantDensity_id_uniformFin2 :
    ¬ HasMinorantDensity (Kernel.id : Kernel (Fin 2) (Fin 2)) uniformFin2 := by
  intro hP
  obtain ⟨N, _, Y, Y', _, _, s, _, hYc, hY'c, hminor, hzero⟩ :=
    hP (1 / 4) (by norm_num) (by norm_num)
  have hmem_of_compl : ∀ {S : Set (Fin 2)}, uniformFin2.real Sᶜ ≤ 1 / 4 → ∀ x : Fin 2, x ∈ S := by
    intro S hSc x
    by_contra hx
    have hle : uniformFin2.real {x} ≤ uniformFin2.real Sᶜ :=
      measureReal_mono (singleton_subset_iff.mpr hx)
    rw [uniformFin2_real_singleton] at hle
    linarith
  have h0Y : (0 : Fin 2) ∈ Y := hmem_of_compl hYc 0
  have h1Y' : (1 : Fin 2) ∈ Y' := hmem_of_compl hY'c 1
  have hs01_ne : s 0 1 ≠ 0 := by
    intro hs0
    have hle : uniformFin2.real {(0 : Fin 2)} ≤ uniformFin2.real {x ∈ Y | s x 1 = 0} :=
      measureReal_mono (singleton_subset_iff.mpr ⟨h0Y, hs0⟩)
    have hz := hzero 1 h1Y'
    rw [uniformFin2_real_singleton] at hle
    linarith
  have hbound := hminor 0 h0Y {1} (measurableSet_singleton 1)
  have hdirac01 : (Measure.dirac (0 : Fin 2)) {1} = 0 := by simp
  rw [id_pow_eq, Kernel.id_apply, hdirac01,
    lintegral_singleton' Measurable.of_discrete, uniformFin2_singleton] at hbound
  have hpos : 0 < (s 0 1 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hs01_ne) (by simp)
  exact not_lt_of_ge hbound hpos

/-- The reversed singular mass `singularMass uniformFin2 (((Kernel.id ^ n) x))` equals `1 / 2` for
every state `x : Fin 2` and step count `n : ℕ`. -/
theorem singularMass_uniformFin2_id_pow (n : ℕ) (x : Fin 2) :
    singularMass uniformFin2 (((Kernel.id : Kernel (Fin 2) (Fin 2)) ^ n) x) = 1 / 2 := by
  rw [id_pow_eq, Kernel.id_apply]
  set y : Fin 2 := x + 1
  have hyx : y ≠ x := by fin_cases x <;> decide
  have hunif_eq : uniformFin2 =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac x + (2 : ℝ≥0∞)⁻¹ • Measure.dirac y := by
    rw [uniformFin2, smul_add]
    fin_cases x
    · rfl
    · change (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 =
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0
      exact add_comm _ _
  have hac : (2 : ℝ≥0∞)⁻¹ • Measure.dirac x ≪ Measure.dirac x :=
    Measure.AbsolutelyContinuous.rfl.smul_left _
  have hsg : ∃ S : Set (Fin 2), MeasurableSet S ∧ Measure.dirac x S = 0 ∧
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac y) Sᶜ = 0 := by
    refine ⟨{y}, measurableSet_singleton y, ?_, ?_⟩
    · simp [hyx.symm]
    · simp
  obtain ⟨-, hsing_eq⟩ := eq_acPart_and_singPart_of_add hunif_eq hac hsg
  rw [singularMass_eq_singPart_real_univ, ← hsing_eq, measureReal_ennreal_smul_apply]
  simp only [probReal_univ, mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- The reversed singular mass `singularMass uniformFin2 (((Kernel.id ^ n) x))` does not converge
to `0` as `n → ∞`. -/
theorem not_tendsto_singularMass_uniformFin2_id_pow (x : Fin 2) :
    ¬ Tendsto (fun n : ℕ ↦ singularMass uniformFin2
        (((Kernel.id : Kernel (Fin 2) (Fin 2)) ^ n) x)) atTop (𝓝 0) := by
  simp_rw [singularMass_uniformFin2_id_pow]
  intro h
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at heq

/-- For every state `x : Fin 2` and step `n : ℕ`, the total variation distance between
`((Kernel.id ^ n) ∘ₘ Measure.dirac x)` and `uniformFin2` equals `1 / 2`. -/
theorem supTVDist_id_pow_dirac_uniformFin2 (n : ℕ) (x : Fin 2) :
    supTVDist (((Kernel.id : Kernel (Fin 2) (Fin 2)) ^ n) ∘ₘ Measure.dirac x) uniformFin2 =
      1 / 2 := by
  rw [id_pow_eq, Measure.id_comp]
  refine le_antisymm ?_ ?_
  · refine supTVDist_le_iff.mpr fun A _ ↦ ?_
    set y : Fin 2 := x + 1
    have hunif_A : uniformFin2.real A =
        (1 / 2 : ℝ) * ((Measure.dirac x).real A + (Measure.dirac y).real A) := by
      have hunif_eq : uniformFin2 =
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac x + (2 : ℝ≥0∞)⁻¹ • Measure.dirac y := by
        rw [uniformFin2, smul_add]
        fin_cases x
        · rfl
        · exact add_comm _ _
      rw [hunif_eq]
      simp only [Measure.real, add_apply, smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      ring
    rw [hunif_A]
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;>
      simp [Measure.real, hxA, hyA] <;> norm_num
  · have hge := abs_measureReal_sub_le_supTVDist (Measure.dirac x) uniformFin2
      (measurableSet_singleton x)
    rw [uniformFin2_real_singleton] at hge
    have hdirac : (Measure.dirac x).real {x} = 1 := by simp [Measure.real]
    rw [hdirac] at hge
    norm_num at hge
    exact hge

/-- Starting from `Measure.dirac 0`, the iterates of `Kernel.id` on `Fin 2` do not converge in
total variation to `uniformFin2`. -/
theorem not_tendsto_supTVDist_id_dirac_zero :
    ¬ Tendsto (fun n : ℕ ↦ supTVDist
        (((Kernel.id : Kernel (Fin 2) (Fin 2)) ^ n) ∘ₘ Measure.dirac (0 : Fin 2)) uniformFin2)
      atTop (𝓝 0) := by
  simp_rw [supTVDist_id_pow_dirac_uniformFin2]
  intro h
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at heq

end SeparationExampleSWithoutP

/-! ### Separation Example: Minorant Density Without Asymptotic Absolute Continuity -/

section SeparationExamplePWithoutS

/-- Restricted Lebesgue probability measure on the compact unit interval `Set.Icc (0 : ℝ) 1`,
realized on the subtype via `Measure.comap Subtype.val volume`. -/
noncomputable def unitIntervalLebesgue : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

theorem unitIntervalLebesgue_def :
    unitIntervalLebesgue = Measure.comap Subtype.val (volume : Measure ℝ) := rfl

/-- Evaluation of `unitIntervalLebesgue` on any subset of `Set.Icc (0 : ℝ) 1` as the ambient
Lebesgue measure of its image in `ℝ`. -/
theorem unitIntervalLebesgue_apply (t : Set (Set.Icc (0 : ℝ) 1)) :
    unitIntervalLebesgue t = volume (Subtype.val '' t) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume t

/-- Pushing `unitIntervalLebesgue` forward along `Subtype.val` recovers `(volume : Measure ℝ)`
restricted to `Set.Icc (0 : ℝ) 1`. -/
theorem map_unitIntervalLebesgue_subtype_val :
    unitIntervalLebesgue.map Subtype.val = (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitIntervalLebesgue, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,
    Subtype.range_coe]

instance instIsProbabilityMeasureUnitIntervalLebesgue :
    IsProbabilityMeasure unitIntervalLebesgue := by
  refine ⟨?_⟩
  rw [unitIntervalLebesgue_apply, image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

instance instNullSingletonClassUnitIntervalLebesgue :
    NullSingletonClass unitIntervalLebesgue :=
  ⟨fun x ↦ by rw [unitIntervalLebesgue_apply, image_singleton, Real.volume_singleton]⟩

private theorem measurable_tsum_ennreal {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ i : ℕ, Measurable (f i)) :
    Measurable fun x ↦ ∑' i : ℕ, f i x := by
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ s.measurable_sum fun i _ ↦ hf i

/-- Disjointification `{xSeq i} \ ⋃_{j < i} {xSeq j}` partitioning `Set.range xSeq` into
measurable cells (reducing to `{xSeq i}` whenever `xSeq` is injective). -/
def escapeCell (xSeq : ℕ → Set.Icc (0 : ℝ) 1) (i : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  {xSeq i} \ ⋃ j ∈ Finset.range i, {xSeq j}

private theorem measurableSet_escapeCell (xSeq : ℕ → Set.Icc (0 : ℝ) 1) (i : ℕ) :
    MeasurableSet (escapeCell xSeq i) :=
  (measurableSet_singleton (xSeq i)).diff
    (Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_singleton (xSeq j))

private theorem escapeCell_subset_singleton (xSeq : ℕ → Set.Icc (0 : ℝ) 1) (i : ℕ) :
    escapeCell xSeq i ⊆ {xSeq i} :=
  Set.sdiff_subset

private theorem escapeCell_subset_range (xSeq : ℕ → Set.Icc (0 : ℝ) 1) (i : ℕ) :
    escapeCell xSeq i ⊆ Set.range xSeq :=
  (escapeCell_subset_singleton xSeq i).trans (singleton_subset_iff.mpr ⟨i, rfl⟩)

private theorem pairwise_disjoint_escapeCell (xSeq : ℕ → Set.Icc (0 : ℝ) 1) :
    Pairwise fun i j ↦ Disjoint (escapeCell xSeq i) (escapeCell xSeq j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hx_eq : x = xSeq i := hxi.1
    exact hxj.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hx_eq⟩)
  · have hx_eq : x = xSeq j := hxj.1
    exact hxi.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hgt, hx_eq⟩)

private theorem iUnion_escapeCell_eq_range (xSeq : ℕ → Set.Icc (0 : ℝ) 1) :
    (⋃ i : ℕ, escapeCell xSeq i) = Set.range xSeq := by
  classical
  ext x
  simp only [mem_iUnion, mem_range]
  refine ⟨fun ⟨i, hxi⟩ ↦
      ⟨i, (mem_singleton_iff.mp (escapeCell_subset_singleton xSeq i hxi)).symm⟩,
    fun hx ↦ ?_⟩
  refine ⟨Nat.find hx, (Nat.find_spec hx).symm, ?_⟩
  simp only [mem_iUnion, Finset.mem_range, mem_singleton_iff]
  rintro ⟨j, hj, rfl⟩
  exact Nat.find_min hx hj rfl

private theorem escapeCell_eq_singleton_of_injective {xSeq : ℕ → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective xSeq) (i : ℕ) :
    escapeCell xSeq i = {xSeq i} := by
  ext x
  simp only [escapeCell, Set.mem_sdiff, mem_singleton_iff, mem_iUnion, Finset.mem_range]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro ⟨j, hj, hxj⟩
  exact (Nat.ne_of_lt hj) (hx (hxj.symm.trans h))

/-- One-step transition measure `(1 - aSeq i) • δ_{xSeq (i + 1)} + aSeq i • unitIntervalLebesgue`
at the `i`-th state of `xSeq`. -/
noncomputable def escapeStepMeasure (xSeq : ℕ → Set.Icc (0 : ℝ) 1) (aSeq : ℕ → ℝ)
    (i : ℕ) : Measure (Set.Icc (0 : ℝ) 1) :=
  ENNReal.ofReal (1 - aSeq i) • Measure.dirac (xSeq (i + 1)) +
    ENNReal.ofReal (aSeq i) • unitIntervalLebesgue

/-- The Markov kernel on `Set.Icc (0 : ℝ) 1` that moves from `xSeq i` to `xSeq (i + 1)` with
probability `1 - aSeq i` and refreshes from `unitIntervalLebesgue` with probability `aSeq i`, while
immediately refreshing from `unitIntervalLebesgue` off `Set.range xSeq`. -/
noncomputable def escapeNullKernel (xSeq : ℕ → Set.Icc (0 : ℝ) 1) (aSeq : ℕ → ℝ) :
    Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) where
  toFun x :=
    (Set.range xSeq)ᶜ.indicator (fun _ ↦ unitIntervalLebesgue) x +
      Measure.sum fun i : ℕ ↦
        (escapeCell xSeq i).indicator (fun _ ↦ escapeStepMeasure xSeq aSeq i) x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hmeas_compl : MeasurableSet (Set.range xSeq)ᶜ :=
      (Set.countable_range xSeq).measurableSet.compl
    have heq : (fun x ↦ ((Set.range xSeq)ᶜ.indicator (fun _ ↦ unitIntervalLebesgue) x +
        Measure.sum fun i : ℕ ↦
          (escapeCell xSeq i).indicator (fun _ ↦ escapeStepMeasure xSeq aSeq i) x) A) =
        fun x ↦ (Set.range xSeq)ᶜ.indicator (fun _ ↦ unitIntervalLebesgue A) x +
          ∑' i : ℕ, (escapeCell xSeq i).indicator (fun _ ↦ escapeStepMeasure xSeq aSeq i A) x := by
      ext x
      rw [add_apply, Measure.sum_apply _ hA]
      congr 1
      · by_cases hx : x ∈ (Set.range xSeq)ᶜ <;> simp [hx]
      · refine tsum_congr fun i ↦ ?_
        by_cases hx : x ∈ escapeCell xSeq i <;> simp [hx]
    rw [heq]
    exact (measurable_const.indicator hmeas_compl).add
      (measurable_tsum_ennreal fun i ↦
        measurable_const.indicator (measurableSet_escapeCell xSeq i))

/-- Off `Set.range xSeq`, `escapeNullKernel xSeq aSeq` transitions directly to
`unitIntervalLebesgue`. -/
theorem escapeNullKernel_apply_of_notMem (xSeq : ℕ → Set.Icc (0 : ℝ) 1) (aSeq : ℕ → ℝ)
    {x : Set.Icc (0 : ℝ) 1} (hx : x ∉ Set.range xSeq) :
    escapeNullKernel xSeq aSeq x = unitIntervalLebesgue := by
  change (Set.range xSeq)ᶜ.indicator (fun _ ↦ unitIntervalLebesgue) x +
      (Measure.sum fun i : ℕ ↦
        (escapeCell xSeq i).indicator (fun _ ↦ escapeStepMeasure xSeq aSeq i) x) =
    unitIntervalLebesgue
  have hcell : ∀ i : ℕ, x ∉ escapeCell xSeq i := fun i hxi ↦
    hx (escapeCell_subset_range xSeq i hxi)
  have hsum : (Measure.sum fun i : ℕ ↦
      (escapeCell xSeq i).indicator (fun _ ↦ escapeStepMeasure xSeq aSeq i) x) = 0 := by
    simp [hcell]
  rw [indicator_of_mem hx, hsum, add_zero]

private theorem escapeNullKernel_apply_of_mem_escapeCell (xSeq : ℕ → Set.Icc (0 : ℝ) 1)
    (aSeq : ℕ → ℝ) {x : Set.Icc (0 : ℝ) 1} {i : ℕ} (hxi : x ∈ escapeCell xSeq i) :
    escapeNullKernel xSeq aSeq x =
      ENNReal.ofReal (1 - aSeq i) • Measure.dirac (xSeq (i + 1)) +
        ENNReal.ofReal (aSeq i) • unitIntervalLebesgue := by
  change (Set.range xSeq)ᶜ.indicator (fun _ ↦ unitIntervalLebesgue) x +
      (Measure.sum fun j : ℕ ↦
        (escapeCell xSeq j).indicator (fun _ ↦ escapeStepMeasure xSeq aSeq j) x) =
    escapeStepMeasure xSeq aSeq i
  have hxr : x ∈ Set.range xSeq := escapeCell_subset_range xSeq i hxi
  have hnotcompl : x ∉ (Set.range xSeq)ᶜ := fun h ↦ h hxr
  rw [indicator_of_notMem hnotcompl, zero_add]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_single i]
  · rw [indicator_of_mem hxi]
  · intro j hji
    have hxj : x ∉ escapeCell xSeq j :=
      Set.disjoint_left.mp (pairwise_disjoint_escapeCell xSeq hji.symm) hxi
    simp [hxj]

/-- For an injective sequence `xSeq`, `escapeNullKernel xSeq aSeq` at `xSeq i` equals
`(1 - aSeq i) • δ_{xSeq (i + 1)} + aSeq i • unitIntervalLebesgue`. -/
theorem escapeNullKernel_apply_xSeq {xSeq : ℕ → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective xSeq) (aSeq : ℕ → ℝ) (i : ℕ) :
    escapeNullKernel xSeq aSeq (xSeq i) =
      ENNReal.ofReal (1 - aSeq i) • Measure.dirac (xSeq (i + 1)) +
        ENNReal.ofReal (aSeq i) • unitIntervalLebesgue := by
  apply escapeNullKernel_apply_of_mem_escapeCell
  rw [escapeCell_eq_singleton_of_injective hx i]
  exact mem_singleton (xSeq i)

/-- Whenever `0 < aSeq i ∧ aSeq i < 1` for every `i`, `escapeNullKernel xSeq aSeq` is a Markov
kernel. -/
theorem isMarkovKernel_escapeNullKernel (xSeq : ℕ → Set.Icc (0 : ℝ) 1) {aSeq : ℕ → ℝ}
    (ha : ∀ i : ℕ, 0 < aSeq i ∧ aSeq i < 1) :
    IsMarkovKernel (escapeNullKernel xSeq aSeq) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hxr : x ∈ Set.range xSeq
  · rw [← iUnion_escapeCell_eq_range, mem_iUnion] at hxr
    obtain ⟨i, hxi⟩ := hxr
    rw [escapeNullKernel_apply_of_mem_escapeCell xSeq aSeq hxi, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (ha i).2.le) (ha i).1.le, sub_add_cancel,
      ENNReal.ofReal_one]
  · rw [escapeNullKernel_apply_of_notMem xSeq aSeq hxr, measure_univ]

/-- `unitIntervalLebesgue` is invariant under `escapeNullKernel xSeq aSeq`, since `Set.range xSeq`
is countable and hence `unitIntervalLebesgue`-null. -/
theorem escapeNullKernel_invariant (xSeq : ℕ → Set.Icc (0 : ℝ) 1) (aSeq : ℕ → ℝ) :
    (escapeNullKernel xSeq aSeq).Invariant unitIntervalLebesgue := by
  ext A hA
  rw [Measure.bind_apply hA (escapeNullKernel xSeq aSeq).aemeasurable]
  have hae : ∀ᵐ x ∂unitIntervalLebesgue,
      escapeNullKernel xSeq aSeq x A = unitIntervalLebesgue A := by
    filter_upwards [(Set.countable_range xSeq).ae_notMem unitIntervalLebesgue] with x hx
    rw [escapeNullKernel_apply_of_notMem xSeq aSeq hx]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- When `xSeq` is injective and `0 < aSeq i ∧ aSeq i < 1` for all `i`, `escapeNullKernel xSeq aSeq`
satisfies `HasMinorantDensity` with respect to `unitIntervalLebesgue` at step `N = 1` with an
everywhere strictly positive minorant density. -/
theorem hasMinorantDensity_escapeNullKernel {xSeq : ℕ → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective xSeq) {aSeq : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < aSeq i ∧ aSeq i < 1) :
    HasMinorantDensity (escapeNullKernel xSeq aSeq) unitIntervalLebesgue := by
  intro ε hε₀ _
  set sVal : Set.Icc (0 : ℝ) 1 → ℝ≥0∞ := fun x ↦
    (Set.range xSeq)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
      ∑' i : ℕ, (escapeCell xSeq i).indicator (fun _ ↦ ENNReal.ofReal (aSeq i)) x
  set s : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ≥0 := fun x _ ↦ (sVal x).toNNReal
  have hsVal_meas : Measurable sVal :=
    (measurable_const.indicator (Set.countable_range xSeq).measurableSet.compl).add
      (measurable_tsum_ennreal fun i ↦
        measurable_const.indicator (measurableSet_escapeCell xSeq i))
  have hs_meas : Measurable (Function.uncurry s) :=
    hsVal_meas.ennreal_toNNReal.comp measurable_fst
  have hs_eval_notMem : ∀ {x : Set.Icc (0 : ℝ) 1}, x ∉ Set.range xSeq → sVal x = 1 := by
    intro x hxr
    have hcell : ∀ i : ℕ, x ∉ escapeCell xSeq i := fun i hxi ↦
      hxr (escapeCell_subset_range xSeq i hxi)
    simp [sVal, hxr, hcell]
  have hs_eval_xSeq : ∀ i : ℕ, sVal (xSeq i) = ENNReal.ofReal (aSeq i) := fun i ↦ by
    have hxr : xSeq i ∈ Set.range xSeq := ⟨i, rfl⟩
    have hnotc : xSeq i ∉ (Set.range xSeq)ᶜ := fun h ↦ h hxr
    have htsum : (∑' j : ℕ, (escapeCell xSeq j).indicator
        (fun _ ↦ ENNReal.ofReal (aSeq j)) (xSeq i)) = ENNReal.ofReal (aSeq i) := by
      rw [tsum_eq_single i]
      · rw [escapeCell_eq_singleton_of_injective hx i, indicator_of_mem (mem_singleton _)]
      · intro j hji
        rw [escapeCell_eq_singleton_of_injective hx j,
          indicator_of_notMem (fun h ↦ hji.symm (hx h))]
    simp [sVal, hnotc, htsum]
  refine ⟨1, le_rfl, Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, s, hs_meas,
    by simp [hε₀.le], by simp [hε₀.le], ?_, ?_⟩
  · intro x _ A hA
    rw [pow_one]
    by_cases hxr : x ∈ Set.range xSeq
    · obtain ⟨i, rfl⟩ := hxr
      have hcoe : ∀ y, (s (xSeq i) y : ℝ≥0∞) = ENNReal.ofReal (aSeq i) := fun _ ↦ by
        dsimp [s]; rw [hs_eval_xSeq i, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
      simp_rw [hcoe]
      rw [setLIntegral_const, escapeNullKernel_apply_xSeq hx aSeq i, add_apply, smul_apply,
        smul_eq_mul]
      exact le_add_self
    · have hcoe : ∀ y, (s x y : ℝ≥0∞) = 1 := fun _ ↦ by
        dsimp [s]; rw [hs_eval_notMem hxr]; simp
      simp_rw [hcoe]
      rw [setLIntegral_one, escapeNullKernel_apply_of_notMem xSeq aSeq hxr]
  · intro y _
    have hempty : {x ∈ (Set.univ : Set (Set.Icc (0 : ℝ) 1)) | s x y = 0} = ∅ := by
      ext x
      simp only [mem_univ, true_and, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      by_cases hxr : x ∈ Set.range xSeq
      · obtain ⟨i, rfl⟩ := hxr
        dsimp [s]
        rw [hs_eval_xSeq i]
        exact (ENNReal.toNNReal_pos (ENNReal.ofReal_pos.mpr (ha i).1).ne' ENNReal.ofReal_ne_top).ne'
      · dsimp [s]
        rw [hs_eval_notMem hxr]; norm_num
    rw [hempty]
    simp [hε₀.le]

/-- The survival probability `∏_{i < n} (1 - aSeq i)` of staying inside `Set.range xSeq` for `n`
steps starting from `xSeq 0`. -/
noncomputable def escapeSurvProb (aSeq : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - aSeq i)

theorem escapeSurvProb_def (aSeq : ℕ → ℝ) (n : ℕ) :
    escapeSurvProb aSeq n = ∏ i ∈ Finset.range n, (1 - aSeq i) := rfl

@[simp] theorem escapeSurvProb_zero (aSeq : ℕ → ℝ) : escapeSurvProb aSeq 0 = 1 :=
  Finset.prod_range_zero _

theorem escapeSurvProb_succ (aSeq : ℕ → ℝ) (n : ℕ) :
    escapeSurvProb aSeq (n + 1) = escapeSurvProb aSeq n * (1 - aSeq n) :=
  Finset.prod_range_succ _ n

private theorem escapeSurvProb_pos {aSeq : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < aSeq i ∧ aSeq i < 1)
    (n : ℕ) : 0 < escapeSurvProb aSeq n :=
  Finset.prod_pos fun i _ ↦ sub_pos.mpr (ha i).2

/-- At every step `n : ℕ`, the `n`-step distribution of `escapeNullKernel xSeq aSeq` started at
`xSeq 0` decomposes as `escapeSurvProb aSeq n • δ_{xSeq n} + σ` with `σ ≪ unitIntervalLebesgue`. -/
theorem exists_dirac_add_ac_escapeNullKernel_pow {xSeq : ℕ → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective xSeq) {aSeq : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < aSeq i ∧ aSeq i < 1)
    (n : ℕ) :
    ∃ σ : Measure (Set.Icc (0 : ℝ) 1), σ ≪ unitIntervalLebesgue ∧
      ((escapeNullKernel xSeq aSeq ^ n : Kernel _ _) (xSeq 0)) =
        ENNReal.ofReal (escapeSurvProb aSeq n) • Measure.dirac (xSeq n) + σ := by
  let _ : IsMarkovKernel (escapeNullKernel xSeq aSeq) := isMarkovKernel_escapeNullKernel xSeq ha
  induction n with
  | zero =>
    refine ⟨0, Measure.AbsolutelyContinuous.zero _, ?_⟩
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, escapeSurvProb_zero, ENNReal.ofReal_one,
      one_smul, add_zero]
  | succ n ih =>
    obtain ⟨σ, hσ_ac, hpow_n⟩ := ih
    set T := escapeNullKernel xSeq aSeq
    set σ' : Measure (Set.Icc (0 : ℝ) 1) :=
      ENNReal.ofReal (escapeSurvProb aSeq n) • (ENNReal.ofReal (aSeq n) • unitIntervalLebesgue) +
        T ∘ₘ σ
    have hσ'_ac : σ' ≪ unitIntervalLebesgue :=
      ((Measure.AbsolutelyContinuous.rfl.smul_left _).smul_left _).add_left
        (ac_comp_of_invariant (escapeNullKernel_invariant xSeq aSeq) hσ_ac)
    refine ⟨σ', hσ'_ac, ?_⟩
    have hstep : (T ^ (n + 1) : Kernel _ _) (xSeq 0) = T ∘ₘ ((T ^ n : Kernel _ _) (xSeq 0)) := by
      rw [Nat.add_comm n 1, ProbabilityTheory.Kernel.pow_add, pow_one,
        ProbabilityTheory.Kernel.comp_apply]
    rw [hstep, hpow_n, Measure.comp_add, Measure.comp_smul,
      Measure.dirac_bind T.measurable (xSeq n), escapeNullKernel_apply_xSeq hx aSeq n, smul_add,
      smul_smul, ← ENNReal.ofReal_mul (escapeSurvProb_pos ha n).le, ← escapeSurvProb_succ,
      add_assoc]

/-- Exact evaluation `singularMass (((escapeNullKernel xSeq aSeq ^ n) (xSeq 0)))
unitIntervalLebesgue = escapeSurvProb aSeq n`. -/
theorem singularMass_escapeNullKernel_pow_xSeq_zero {xSeq : ℕ → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective xSeq) {aSeq : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < aSeq i ∧ aSeq i < 1)
    (n : ℕ) :
    singularMass (((escapeNullKernel xSeq aSeq ^ n : Kernel _ _) (xSeq 0))) unitIntervalLebesgue =
      escapeSurvProb aSeq n := by
  let _ : IsMarkovKernel (escapeNullKernel xSeq aSeq) := isMarkovKernel_escapeNullKernel xSeq ha
  obtain ⟨σ, hσ_ac, hdecomp⟩ := exists_dirac_add_ac_escapeNullKernel_pow hx ha n
  have hadd : ((escapeNullKernel xSeq aSeq ^ n : Kernel _ _) (xSeq 0)) =
      σ + ENNReal.ofReal (escapeSurvProb aSeq n) • Measure.dirac (xSeq n) :=
    hdecomp.trans (add_comm _ _)
  have hsg : ∃ S : Set (Set.Icc (0 : ℝ) 1), MeasurableSet S ∧ unitIntervalLebesgue S = 0 ∧
      (ENNReal.ofReal (escapeSurvProb aSeq n) • Measure.dirac (xSeq n)) Sᶜ = 0 := by
    refine ⟨{xSeq n}, measurableSet_singleton (xSeq n), measure_singleton (xSeq n), ?_⟩
    simp
  obtain ⟨-, hsing_eq⟩ := eq_acPart_and_singPart_of_add hadd hσ_ac hsg
  rw [singularMass_eq_singPart_real_univ, ← hsing_eq, measureReal_ennreal_smul_apply,
    probReal_univ, mul_one, ENNReal.toReal_ofReal (escapeSurvProb_pos ha n).le]

private theorem exists_pos_inf_escapeSurvProb {aSeq : ℕ → ℝ}
    (ha : ∀ i : ℕ, 0 < aSeq i ∧ aSeq i < 1) (hsum : Summable aSeq) :
    ∃ pInf : ℝ, 0 < pInf ∧ ∀ n : ℕ, pInf ≤ escapeSurvProb aSeq n := by
  set b : ℕ → ℝ := fun i ↦ -Real.log (1 - aSeq i)
  have hb_nonneg : ∀ i : ℕ, 0 ≤ b i := fun i ↦ by
    dsimp [b]
    exact neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr (ha i).2).le (sub_le_self 1 (ha i).1.le))
  obtain ⟨N₀, hN₀⟩ :=
    ((tendsto_order.mp hsum.tendsto_atTop_zero).2 (1 / 2) (by norm_num)).exists_forall_of_atTop
  have hb_le_two : ∀ k : ℕ, b (k + N₀) ≤ 2 * aSeq (k + N₀) := fun k ↦ by
    set x := aSeq (k + N₀)
    have hx₀ : 0 < x := (ha (k + N₀)).1
    have hx_half : x < 1 / 2 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hprod_ge : 1 ≤ (1 - x) * Real.exp (2 * x) := by
      have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
        linarith [Real.add_one_le_exp (2 * x)]
      have hquad : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
      exact hquad.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
    have hexp_le : Real.exp (-2 * x) ≤ 1 - x := by
      rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * x))).mpr
        (mul_comm (1 - x) (Real.exp (2 * x)) ▸ hprod_ge)
    have hlog := Real.log_le_log (Real.exp_pos (-2 * x)) hexp_le
    rw [Real.log_exp] at hlog
    dsimp [b, x]
    linarith
  have hb_shift_sum : Summable (fun k : ℕ ↦ b (k + N₀)) :=
    Summable.of_nonneg_of_le (fun k ↦ hb_nonneg (k + N₀)) hb_le_two
      ((summable_nat_add_iff N₀).mpr (hsum.mul_left 2))
  have hb_sum : Summable b := (summable_nat_add_iff N₀).mp hb_shift_sum
  refine ⟨Real.exp (-∑' i : ℕ, b i), Real.exp_pos _, fun n ↦ ?_⟩
  have hsum_le : ∑ i ∈ Finset.range n, b i ≤ ∑' i : ℕ, b i :=
    hb_sum.sum_le_tsum (Finset.range n) fun i _ ↦ hb_nonneg i
  have hexp_eq : Real.exp (-∑ i ∈ Finset.range n, b i) = escapeSurvProb aSeq n := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, escapeSurvProb]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [b]
    rw [neg_neg, Real.exp_log (sub_pos.mpr (ha i).2)]
  rw [← hexp_eq]
  exact Real.exp_le_exp.mpr (neg_le_neg hsum_le)

/-- When `xSeq` is injective, `0 < aSeq i ∧ aSeq i < 1`, and `Summable aSeq`, there is a strictly
positive constant `pInf > 0` bounding both the singular mass and the total-variation distance of
`escapeNullKernel xSeq aSeq` from `xSeq 0` below at all steps `n : ℕ`. -/
theorem exists_pos_lower_bound_escapeNullKernel {xSeq : ℕ → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective xSeq) {aSeq : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < aSeq i ∧ aSeq i < 1)
    (hsum : Summable aSeq) :
    ∃ pInf : ℝ, 0 < pInf ∧ ∀ n : ℕ,
      pInf ≤ singularMass (((escapeNullKernel xSeq aSeq ^ n : Kernel _ _) (xSeq 0)))
          unitIntervalLebesgue ∧
        pInf ≤ supTVDist
          (((escapeNullKernel xSeq aSeq ^ n : Kernel _ _) ∘ₘ Measure.dirac (xSeq 0)))
          unitIntervalLebesgue := by
  let _ : IsMarkovKernel (escapeNullKernel xSeq aSeq) := isMarkovKernel_escapeNullKernel xSeq ha
  obtain ⟨pInf, hpInf_pos, hpInf_le⟩ := exists_pos_inf_escapeSurvProb ha hsum
  refine ⟨pInf, hpInf_pos, fun n ↦ ?_⟩
  have hsing_ge : pInf ≤ singularMass
      (((escapeNullKernel xSeq aSeq ^ n : Kernel _ _) (xSeq 0))) unitIntervalLebesgue :=
    (hpInf_le n).trans_eq (singularMass_escapeNullKernel_pow_xSeq_zero hx ha n).symm
  refine ⟨hsing_ge, hsing_ge.trans ?_⟩
  rw [Measure.dirac_bind (escapeNullKernel xSeq aSeq ^ n : Kernel _ _).measurable (xSeq 0)]
  exact singularMass_le_supTVDist_left _ _

/-- Under `Function.Injective xSeq`, `0 < aSeq i ∧ aSeq i < 1`, and `Summable aSeq`,
`escapeNullKernel xSeq aSeq` fails `HasAsymptoticAbsCont` with respect to `unitIntervalLebesgue`. -/
theorem not_hasAsymptoticAbsCont_escapeNullKernel {xSeq : ℕ → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective xSeq) {aSeq : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < aSeq i ∧ aSeq i < 1)
    (hsum : Summable aSeq) :
    ¬ HasAsymptoticAbsCont (escapeNullKernel xSeq aSeq) unitIntervalLebesgue := by
  intro hS
  obtain ⟨pInf, hpInf_pos, hge⟩ := exists_pos_lower_bound_escapeNullKernel hx ha hsum
  exact not_lt_of_ge (ge_of_tendsto' (hS (xSeq 0)) fun n ↦ (hge n).1) hpInf_pos

/-- Under `Function.Injective xSeq`, `0 < aSeq i ∧ aSeq i < 1`, and `Summable aSeq`, the iterates of
`escapeNullKernel xSeq aSeq` started at `Measure.dirac (xSeq 0)` do not converge in total variation
to `unitIntervalLebesgue`. -/
theorem not_tendsto_supTVDist_escapeNullKernel_xSeq_zero {xSeq : ℕ → Set.Icc (0 : ℝ) 1}
    (hx : Function.Injective xSeq) {aSeq : ℕ → ℝ} (ha : ∀ i : ℕ, 0 < aSeq i ∧ aSeq i < 1)
    (hsum : Summable aSeq) :
    ¬ Tendsto (fun n : ℕ ↦ supTVDist
        (((escapeNullKernel xSeq aSeq ^ n : Kernel _ _) ∘ₘ Measure.dirac (xSeq 0)))
        unitIntervalLebesgue) atTop (𝓝 0) := by
  intro hconv
  obtain ⟨pInf, hpInf_pos, hge⟩ := exists_pos_lower_bound_escapeNullKernel hx ha hsum
  exact not_lt_of_ge (ge_of_tendsto' hconv fun n ↦ (hge n).2) hpInf_pos

/-- Concrete injective escape sequence `x_i = 1 / (i + 2)` in `Set.Icc (0 : ℝ) 1`. -/
noncomputable def escapeXSeq (i : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / ((i : ℝ) + 2), by
    refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)⟩

/-- Concrete summable refresh probabilities `a_i = (1 / 2) ^ (i + 2) ∈ (0, 1)`. -/
noncomputable def escapeASeq (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ (i + 2)

theorem escapeXSeq_injective : Function.Injective escapeXSeq := by
  intro i j hij
  have hval : (escapeXSeq i : ℝ) = (escapeXSeq j : ℝ) := congrArg Subtype.val hij
  dsimp [escapeXSeq] at hval
  have hi_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have heq : (i : ℝ) + 2 = (j : ℝ) + 2 := by
    field_simp [hi_pos.ne', hj_pos.ne'] at hval
    linarith
  exact Nat.cast_injective (add_right_cancel heq)

theorem escapeASeq_mem_Ioo (i : ℕ) : 0 < escapeASeq i ∧ escapeASeq i < 1 := by
  dsimp [escapeASeq]
  refine ⟨by positivity, ?_⟩
  have hle : (1 / 2 : ℝ) ^ (i + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

theorem summable_escapeASeq : Summable escapeASeq := by
  have hgeom : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact hgeom.congr fun i ↦ by dsimp [escapeASeq]; ring

instance instIsMarkovKernelEscapeNullKernelConcrete :
    IsMarkovKernel (escapeNullKernel escapeXSeq escapeASeq) :=
  isMarkovKernel_escapeNullKernel escapeXSeq escapeASeq_mem_Ioo

/-- Unconditional concrete separation witness on `Set.Icc (0 : ℝ) 1`:
`escapeNullKernel escapeXSeq escapeASeq` is a `unitIntervalLebesgue`-invariant Markov kernel
satisfying `HasMinorantDensity` while failing both `HasAsymptoticAbsCont` and total-variation
convergence from `Measure.dirac (escapeXSeq 0)`. -/
theorem escapeNullKernel_concrete_separation :
    IsMarkovKernel (escapeNullKernel escapeXSeq escapeASeq) ∧
      (escapeNullKernel escapeXSeq escapeASeq).Invariant unitIntervalLebesgue ∧
      HasMinorantDensity (escapeNullKernel escapeXSeq escapeASeq) unitIntervalLebesgue ∧
      ¬ HasAsymptoticAbsCont (escapeNullKernel escapeXSeq escapeASeq) unitIntervalLebesgue ∧
      ¬ Tendsto (fun n : ℕ ↦ supTVDist
          (((escapeNullKernel escapeXSeq escapeASeq ^ n : Kernel _ _) ∘ₘ
            Measure.dirac (escapeXSeq 0)))
          unitIntervalLebesgue) atTop (𝓝 0) :=
  ⟨instIsMarkovKernelEscapeNullKernelConcrete,
    escapeNullKernel_invariant escapeXSeq escapeASeq,
    hasMinorantDensity_escapeNullKernel escapeXSeq_injective escapeASeq_mem_Ioo,
    not_hasAsymptoticAbsCont_escapeNullKernel escapeXSeq_injective escapeASeq_mem_Ioo
      summable_escapeASeq,
    not_tendsto_supTVDist_escapeNullKernel_xSeq_zero escapeXSeq_injective escapeASeq_mem_Ioo
      summable_escapeASeq⟩

end SeparationExamplePWithoutS

end Papers.arxiv_2608_03353
