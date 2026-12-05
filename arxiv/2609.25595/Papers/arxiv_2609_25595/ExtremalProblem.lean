module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roy Hermann,
"Reflection of optimal supports for k-wise independent bits",
arXiv:2609.25595 (v1), https://arxiv.org/abs/2609.25595v1.
Original paper copyright (c) 2026 Roy Hermann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.Independence.Tuplewise

/-!
# Extremal All-Ones Probability and Moment Reduction for $k$-Wise Independent Bits

Given $n$ Bernoulli($p$) random variables $X_1, \ldots, X_n$ that are $k$-tuplewise independent, a
classical extremal problem asks for the largest possible joint probability
$M(n, k, p) = \sup \mathbb{P}(X_1 = \cdots = X_n = 1)$.

Because uniform coordinate symmetrization over the symmetric group $S_n$ preserves both the
all-ones probability and $k$-tuplewise independence of Bernoulli($p$) laws, the extremal problem
reduces to optimizing the final weight $w_n$ over nonnegative count distributions
$(w_0, \ldots, w_n)$ of $S = \sum_{i=1}^n X_i$ satisfying the falling-factorial moment constraints
$\sum_{s=0}^n w_s \binom{s}{r} = \binom{n}{r} p^r$ for all $0 \le r \le k$. Conversely, any
nonnegative solution $(w_s)$ of these moment constraints defines a genuine exchangeable
$k$-tuplewise independent Bernoulli($p$) law on `Fin n → ℝ` with all-ones probability $w_n$ by
placing mass $w_s / \binom{n}{s}$ on each `{0, 1}`-string of Hamming weight $s$.

## Main declarations

- `Papers.arxiv_2609_25595.IsKWiseBernoulli`, `Papers.arxiv_2609_25595.isKWiseBernoulli_iff`,
  `Papers.arxiv_2609_25595.isKWiseBernoulli_of_measureReal`,
  `Papers.arxiv_2609_25595.IsKWiseBernoulli.hasLaw_bernoulliMeasure`: $k$-tuplewise independent
  Bernoulli($p$) random vectors and their marginal law `Ber((1 : ℝ), 0, ⟨p, hp⟩)`.
- `Papers.arxiv_2609_25595.IsKWiseBernoulli.map_coord`,
  `symmetrizeBernoulliLaw`, `IsKWiseBernoulli.symmetrize`:
  coordinate pushforward to `Fin n → ℝ` (with coordinate projections clamped to `{0, 1}`) and
  $S_n$-symmetrization preserving feasibility and the all-ones objective.
- `Papers.arxiv_2609_25595.maxAllOnesProb`,
  `IsKWiseBernoulli.measureReal_allOnes_le_maxAllOnesProb`: extremal all-ones
  probability $M(n, k, p)$ and its universe-polymorphic upper-bound property.
- `IsFeasibleCountDist`, `isFeasibleCountDist_binomial`:
  nonnegative count distributions satisfying the binomial moment system up to order $k$, witnessed
  by the independent binomial distribution.
- `countDist`, `IsKWiseBernoulli.isFeasibleCountDist_countDist`,
  `Papers.arxiv_2609_25595.IsKWiseBernoulli.countDist_last`: forward reduction from a $k$-tuplewise
  independent Bernoulli($p$) family to its total-count distribution.
- `Papers.arxiv_2609_25595.symmetrizedCountMeasure`,
  `Papers.arxiv_2609_25595.isKWiseBernoulli_symmetrizedCountMeasure`,
  `symmetrizedCountMeasure_allOnes`: converse uniform-slice reconstruction of a
  $k$-tuplewise independent Bernoulli($p$) measure on `Fin n → ℝ` from a feasible count
  distribution.
- `Papers.arxiv_2609_25595.maxAllOnesProb_eq_sSup_feasibleCountDist`,
  `pow_le_maxAllOnesProb`: exact equality between $M(n, k, p)$ and the moment
  linear-program supremum $\sup w_n$, together with the binomial lower bound $p^n \le M(n, k, p)$.

## Source correspondence

- `reflection-note.tex`, Section 1 (lines 25–39):
  - Problem formulation $M(n, k, p)$ (lines 27–31): `Papers.arxiv_2609_25595.IsKWiseBernoulli`,
    `Papers.arxiv_2609_25595.IsKWiseBernoulli.hasLaw_bernoulliMeasure`,
    `Papers.arxiv_2609_25595.maxAllOnesProb`,
    `Papers.arxiv_2609_25595.IsKWiseBernoulli.measureReal_allOnes_le_maxAllOnesProb`.
  - Symmetrization and moment system `\label{eq:moments}` (lines 32–36):
    `IsKWiseBernoulli.map_coord`, `symmetrizeBernoulliLaw`,
    `IsKWiseBernoulli.symmetrize`, `IsFeasibleCountDist`,
    `Papers.arxiv_2609_25595.countDist`,
    `Papers.arxiv_2609_25595.IsKWiseBernoulli.isFeasibleCountDist_countDist`,
    `Papers.arxiv_2609_25595.IsKWiseBernoulli.countDist_last`.
  - Uniform-slice reconstruction and extremal equivalence (lines 37–38):
    `Papers.arxiv_2609_25595.symmetrizedCountMeasure`,
    `Papers.arxiv_2609_25595.isKWiseBernoulli_symmetrizedCountMeasure`,
    `Papers.arxiv_2609_25595.symmetrizedCountMeasure_allOnes`,
    `Papers.arxiv_2609_25595.maxAllOnesProb_eq_sSup_feasibleCountDist`,
    `Papers.arxiv_2609_25595.pow_le_maxAllOnesProb`.

## Implementation notes

- On `Ω = Fin n → ℝ`, coordinate laws are paired with the binary indicator projections
  `Papers.arxiv_2609_25595.bernoulliCoord` (`fun i x ↦ if x i = 1 then 1 else 0`), which agree with
  `x i` on `{0, 1}^n` and satisfy `{x | ∀ i, bernoulliCoord i x = 1} = {x | ∀ i, x i = 1}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2609_25595

/-! ### $k$-wise independent Bernoulli($p$) laws and coordinate symmetrization -/

section KWiseBernoulli

/-- A family `X : Fin n → Ω → ℝ` is a $k$-tuplewise independent Bernoulli($p$) family under `P`
if `P` is a probability measure, `X` is $k$-tuplewise independent under `P`, and every coordinate
`X i` is measurable, `{0, 1}`-valued, and has expectation `p`. -/
def IsKWiseBernoulli (n k : ℕ) (p : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ IsTuplewiseIndepFun k X P ∧
    ∀ i : Fin n, Measurable (X i) ∧ (∀ ω, X i ω = 0 ∨ X i ω = 1) ∧ ∫ ω, X i ω ∂P = p

/-- Definitional expansion of `Papers.arxiv_2609_25595.IsKWiseBernoulli`. -/
lemma isKWiseBernoulli_def (n k : ℕ) (p : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (P : Measure Ω) :
    IsKWiseBernoulli n k p X P =
      (IsProbabilityMeasure P ∧ IsTuplewiseIndepFun k X P ∧
        ∀ i : Fin n, Measurable (X i) ∧ (∀ ω, X i ω = 0 ∨ X i ω = 1) ∧ ∫ ω, X i ω ∂P = p) :=
  rfl

/-- Characterization of `Papers.arxiv_2609_25595.IsKWiseBernoulli`. -/
@[simp, grind =]
lemma isKWiseBernoulli_iff {n k : ℕ} {p : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {P : Measure Ω} :
    IsKWiseBernoulli n k p X P ↔
      IsProbabilityMeasure P ∧ IsTuplewiseIndepFun k X P ∧
        ∀ i : Fin n, Measurable (X i) ∧ (∀ ω, X i ω = 0 ∨ X i ω = 1) ∧ ∫ ω, X i ω ∂P = p :=
  Iff.rfl

section Accessors

variable {n k : ℕ} {p : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω}

/-- Underlying probability-measure witness of `Papers.arxiv_2609_25595.IsKWiseBernoulli`. -/
theorem IsKWiseBernoulli.isProbabilityMeasure (hX : IsKWiseBernoulli n k p X P) :
    IsProbabilityMeasure P := hX.1

/-- Underlying $k$-tuplewise independence witness of `Papers.arxiv_2609_25595.IsKWiseBernoulli`. -/
theorem IsKWiseBernoulli.isTuplewiseIndepFun (hX : IsKWiseBernoulli n k p X P) :
    IsTuplewiseIndepFun k X P := hX.2.1

/-- Coordinate measurability for a `Papers.arxiv_2609_25595.IsKWiseBernoulli` family. -/
theorem IsKWiseBernoulli.measurable (hX : IsKWiseBernoulli n k p X P) (i : Fin n) :
    Measurable (X i) := (hX.2.2 i).1

/-- Pointwise `{0, 1}`-valuedness of each coordinate in a `Papers.arxiv_2609_25595.IsKWiseBernoulli`
family. -/
theorem IsKWiseBernoulli.eq_zero_or_one (hX : IsKWiseBernoulli n k p X P) (i : Fin n) (ω : Ω) :
    X i ω = 0 ∨ X i ω = 1 := (hX.2.2 i).2.1 ω

/-- Coordinate expectation `∫ ω, X i ω ∂P = p` for a `IsKWiseBernoulli` family. -/
theorem IsKWiseBernoulli.integral_eq (hX : IsKWiseBernoulli n k p X P) (i : Fin n) :
    ∫ ω, X i ω ∂P = p := (hX.2.2 i).2.2

private lemma eq_indicator_one_of_zero_or_one {α : Type*} {Y : α → ℝ}
    (hY : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    Y = {ω | Y ω = 1}.indicator (1 : α → ℝ) := by
  ext ω
  rcases hY ω with h0 | h1
  · rw [h0, Set.indicator_of_notMem (by simp [h0])]
  · rw [h1, Set.indicator_of_mem (by simp [h1]), Pi.one_apply]

/-- For a `Papers.arxiv_2609_25595.IsKWiseBernoulli` family, each coordinate equals `1` with real
probability `p`. -/
theorem IsKWiseBernoulli.measureReal_eq_one_eq (hX : IsKWiseBernoulli n k p X P) {i : Fin n} :
    P.real {ω | X i ω = 1} = p := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hs : MeasurableSet {ω | X i ω = 1} := measurableSet_eq_fun (hX.measurable i) measurable_const
  have h_int := hX.integral_eq i
  have h_ind : X i = {ω | X i ω = 1}.indicator (fun _ ↦ (1 : ℝ)) :=
    eq_indicator_one_of_zero_or_one (hX.eq_zero_or_one i)
  rwa [h_ind, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] at h_int

/-- For a `Papers.arxiv_2609_25595.IsKWiseBernoulli` family, each coordinate equals `0` with real
probability `1 - p`. -/
theorem IsKWiseBernoulli.measureReal_eq_zero_eq (hX : IsKWiseBernoulli n k p X P) {i : Fin n} :
    P.real {ω | X i ω = 0} = 1 - p := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hs : MeasurableSet {ω | X i ω = 1} := measurableSet_eq_fun (hX.measurable i) measurable_const
  have hcompl : ({ω | X i ω = 0} : Set Ω) = ({ω | X i ω = 1})ᶜ := by
    ext ω; change X i ω = 0 ↔ X i ω ≠ 1
    rcases hX.eq_zero_or_one i ω with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hcompl, probReal_compl_eq_one_sub hs, hX.measureReal_eq_one_eq]

/-- Whenever `1 ≤ n`, the mean parameter `p` of any `IsKWiseBernoulli` family
belongs to `Set.Icc 0 1`. -/
theorem IsKWiseBernoulli.mem_Icc (hX : IsKWiseBernoulli n k p X P) (hn : 1 ≤ n) :
    p ∈ Set.Icc (0 : ℝ) 1 := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let i₀ : Fin n := ⟨0, hn⟩
  rw [← hX.measureReal_eq_one_eq (i := i₀)]
  exact ⟨measureReal_nonneg,
    (measureReal_mono (Set.subset_univ {ω | X i₀ ω = 1})).trans_eq probReal_univ⟩

/-- Each coordinate `X i` of a `Papers.arxiv_2609_25595.IsKWiseBernoulli` family has marginal law
`Ber((1 : ℝ), 0, ⟨p, hp⟩)`. -/
theorem IsKWiseBernoulli.hasLaw_bernoulliMeasure (hX : IsKWiseBernoulli n k p X P)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp⟩) P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hs : MeasurableSet {ω | X i ω = 1} :=
    measurableSet_eq_fun (hX.measurable i) measurable_const
  have h_ind : HasLaw ({ω | X i ω = 1}.indicator (1 : Ω → ℝ))
      Ber((1 : ℝ), 0, ⟨P.real {ω | X i ω = 1}, by simp⟩) P :=
    hasLaw_indicator_one_bernoulliMeasure hs.nullMeasurableSet
  have hp_eq : (⟨P.real {ω | X i ω = 1}, by simp⟩ : unitInterval) = ⟨p, hp⟩ :=
    Subtype.ext hX.measureReal_eq_one_eq
  rwa [hp_eq, ← eq_indicator_one_of_zero_or_one (hX.eq_zero_or_one i)] at h_ind

/-- Constructor for `Papers.arxiv_2609_25595.IsKWiseBernoulli` from `{0, 1}`-valued coordinates
and marginal probability `P.real {ω | X i ω = 1} = p`. -/
theorem isKWiseBernoulli_of_measureReal (hP : IsProbabilityMeasure P)
    (hind : IsTuplewiseIndepFun k X P) (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hone : ∀ i, P.real {ω | X i ω = 1} = p) :
    IsKWiseBernoulli n k p X P := by
  refine ⟨hP, hind, fun i ↦ ⟨hmeas i, h01 i, ?_⟩⟩
  have hs : MeasurableSet {ω | X i ω = 1} := measurableSet_eq_fun (hmeas i) measurable_const
  have h_ind : X i = {ω | X i ω = 1}.indicator (fun _ ↦ (1 : ℝ)) :=
    eq_indicator_one_of_zero_or_one (h01 i)
  rw [h_ind, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, hone i]

end Accessors

/-- Canonical `{0, 1}`-valued coordinate indicator family on `Fin n → ℝ`, sending `(i, x)` to `1`
when `x i = 1` and `0` otherwise. -/
noncomputable def bernoulliCoord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  if x i = 1 then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2609_25595.bernoulliCoord`. -/
lemma bernoulliCoord_def {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    bernoulliCoord i x = if x i = 1 then 1 else 0 := rfl

/-- Evaluation of `Papers.arxiv_2609_25595.bernoulliCoord`. -/
@[simp, grind =]
lemma bernoulliCoord_apply {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    bernoulliCoord i x = if x i = 1 then 1 else 0 := rfl

private lemma measurable_bernoulliCoord {n : ℕ} (i : Fin n) :
    Measurable (bernoulliCoord (n := n) i) := by
  have h_eq : bernoulliCoord (n := n) i =
      ({x : Fin n → ℝ | x i = 1}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x i = 1 <;> simp [hx]
  rw [h_eq]
  exact measurable_const.indicator (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)

private lemma bernoulliCoord_eq_zero_or_one {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    bernoulliCoord i x = 0 ∨ bernoulliCoord i x = 1 := by
  by_cases hx : x i = 1 <;> simp [hx]

private lemma setOf_allOnes_bernoulliCoord (n : ℕ) :
    {x : Fin n → ℝ | ∀ i : Fin n, bernoulliCoord i x = 1} =
      {x : Fin n → ℝ | ∀ i : Fin n, x i = 1} := by
  ext x; simp

private lemma measurableSet_allOnes (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ∀ i : Fin n, x i = 1} := by
  have h_eq : {x : Fin n → ℝ | ∀ i : Fin n, x i = 1} =
      ⋂ i : Fin n, {x : Fin n → ℝ | x i = 1} := by ext; simp
  rw [h_eq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (measurable_pi_apply i) measurable_const

private lemma iIndepFun_of_map_eq_pi {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {Y : κ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) {ν : κ → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν j)]
    (hmap : P.map (fun ω j ↦ Y j ω) = Measure.pi ν) :
    iIndepFun Y P := by
  let Ψ : Ω → (κ → ℝ) := fun ω j ↦ Y j ω
  have hΨ : Measurable Ψ := Measurable.of_eval hY
  have h_pi : iIndepFun (fun (j : κ) (z : κ → ℝ) ↦ z j) (Measure.pi ν) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h_inter : MeasurableSet (⋂ j ∈ S, (fun z : κ → ℝ ↦ z j) ⁻¹' sets j) :=
    MeasurableSet.biInter S.countable_toSet fun j hj ↦ measurable_pi_apply j (hsets j hj)
  have h_pre : Ψ ⁻¹' (⋂ j ∈ S, (fun z : κ → ℝ ↦ z j) ⁻¹' sets j) =
      ⋂ j ∈ S, Y j ⁻¹' sets j := by ext; simp [Ψ]
  calc P (⋂ j ∈ S, Y j ⁻¹' sets j)
      = (P.map Ψ) (⋂ j ∈ S, (fun z : κ → ℝ ↦ z j) ⁻¹' sets j) := by
          rw [Measure.map_apply hΨ h_inter, h_pre]
    _ = (Measure.pi ν) (⋂ j ∈ S, (fun z : κ → ℝ ↦ z j) ⁻¹' sets j) := by rw [hmap]
    _ = ∏ j ∈ S, (Measure.pi ν) ((fun z : κ → ℝ ↦ z j) ⁻¹' sets j) :=
          h_pi.measure_inter_preimage_eq_mul S hsets
    _ = ∏ j ∈ S, P (Y j ⁻¹' sets j) := Finset.prod_congr rfl fun j hj ↦ by
          rw [← hmap, Measure.map_apply hΨ (measurable_pi_apply j (hsets j hj))]; rfl

private lemma map_eq_pi_of_iIndepFun {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} {Y : κ → Ω → ℝ} (hY : ∀ j, Measurable (Y j))
    {ν : κ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    (hind : iIndepFun Y P) (hlaw : ∀ j, HasLaw (Y j) (ν j) P) :
    P.map (fun ω j ↦ Y j ω) = Measure.pi ν := by
  let Ψ : Ω → (κ → ℝ) := fun ω j ↦ Y j ω
  have hΨ : Measurable Ψ := Measurable.of_eval hY
  refine (Measure.pi_eq fun sets hsets ↦ ?_).symm
  rw [Measure.map_apply hΨ (MeasurableSet.univ_pi hsets)]
  have h_pre : Ψ ⁻¹' Set.univ.pi sets = ⋂ j ∈ (Finset.univ : Finset κ), Y j ⁻¹' sets j := by
    ext; simp [Ψ]
  rw [h_pre, hind.measure_inter_preimage_eq_mul Finset.univ (fun j _ ↦ hsets j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← (hlaw j).map_eq, Measure.map_apply (hY j) (hsets j)]

/-- Pushing a `IsKWiseBernoulli` family forward along its joint coordinate map
`fun ω i ↦ X i ω` produces a `Papers.arxiv_2609_25595.IsKWiseBernoulli` law for `bernoulliCoord` on
`Fin n → ℝ`. -/
theorem IsKWiseBernoulli.map_coord {n k : ℕ} {p : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {P : Measure Ω} (hX : IsKWiseBernoulli n k p X P) :
    IsKWiseBernoulli n k p bernoulliCoord (P.map (fun ω i ↦ X i ω)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Φ : Ω → (Fin n → ℝ) := fun ω i ↦ X i ω
  have hΦ : Measurable Φ := Measurable.of_eval hX.measurable
  have hcomp : ∀ (i : Fin n) (ω : Ω), bernoulliCoord i (Φ ω) = X i ω := fun i ω ↦ by
    rcases hX.eq_zero_or_one i ω with h0 | h1
    · simp [Φ, h0]
    · simp [Φ, h1]
  refine isKWiseBernoulli_of_measureReal
    ((Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr hX.isProbabilityMeasure)
    ?_ measurable_bernoulliCoord bernoulliCoord_eq_zero_or_one ?_
  · rw [isTuplewiseIndepFun_iff]
    intro s hs
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets hsets
    have h_inter : MeasurableSet (⋂ j ∈ T, bernoulliCoord j.1 ⁻¹' sets j) :=
      MeasurableSet.biInter T.countable_toSet fun j hj ↦ measurable_bernoulliCoord j.1 (hsets j hj)
    have h_pre : Φ ⁻¹' (⋂ j ∈ T, bernoulliCoord j.1 ⁻¹' sets j) = ⋂ j ∈ T, X j.1 ⁻¹' sets j := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iInter, hcomp]
    rw [Measure.map_apply hΦ h_inter, h_pre,
      (hX.isTuplewiseIndepFun.iIndepFun_finset hs).measure_inter_preimage_eq_mul T hsets]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Measure.map_apply hΦ (measurable_bernoulliCoord j.1 (hsets j hj))]
    congr 1; ext ω; exact Iff.of_eq (congrArg (· ∈ sets j) (hcomp j.1 ω).symm)
  · intro i
    have hs : MeasurableSet {x : Fin n → ℝ | bernoulliCoord i x = 1} :=
      measurableSet_eq_fun (measurable_bernoulliCoord i) measurable_const
    rw [map_measureReal_apply hΦ hs]
    have h_pre : Φ ⁻¹' {x : Fin n → ℝ | bernoulliCoord i x = 1} = {ω | X i ω = 1} := by
      ext ω; change bernoulliCoord i (Φ ω) = 1 ↔ X i ω = 1; rw [hcomp]
    rw [h_pre]; exact hX.measureReal_eq_one_eq

/-- Pushing forward along `fun ω i ↦ X i ω` preserves the real all-ones probability. -/
theorem IsKWiseBernoulli.map_coord_allOnes {n k : ℕ} {p : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {P : Measure Ω} (hX : IsKWiseBernoulli n k p X P) :
    (P.map (fun ω i ↦ X i ω)).real {x | ∀ i, x i = 1} = P.real {ω | ∀ i, X i ω = 1} := by
  rw [map_measureReal_apply (Measurable.of_eval hX.measurable) (measurableSet_allOnes n)]; rfl

/-- Uniform permutation symmetrization of a measure `μ` on `Fin n → ℝ`, averaging the coordinate
pushforwards `μ.map (fun x i ↦ x (π i))` over all `π : Equiv.Perm (Fin n)`. -/
noncomputable def symmetrizeBernoulliLaw (n : ℕ) (μ : Measure (Fin n → ℝ)) :
    Measure (Fin n → ℝ) :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) •
    ∑ π : Equiv.Perm (Fin n), μ.map (fun x i ↦ x (π i))

/-- Definitional expansion of `Papers.arxiv_2609_25595.symmetrizeBernoulliLaw`. -/
lemma symmetrizeBernoulliLaw_def (n : ℕ) (μ : Measure (Fin n → ℝ)) :
    symmetrizeBernoulliLaw n μ =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) •
        ∑ π : Equiv.Perm (Fin n), μ.map (fun x i ↦ x (π i)) := rfl

/-- Evaluation of `Papers.arxiv_2609_25595.symmetrizeBernoulliLaw` on a measurable set
`s : Set (Fin n → ℝ)`. -/
@[simp, grind =]
lemma symmetrizeBernoulliLaw_apply {n : ℕ} (μ : Measure (Fin n → ℝ)) {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) :
    symmetrizeBernoulliLaw n μ s =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) *
        ∑ π : Equiv.Perm (Fin n), μ ((fun x i ↦ x (π i)) ⁻¹' s) := by
  rw [symmetrizeBernoulliLaw_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun π _ ↦
    Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (π i)) hs)

private lemma card_perm_ne_zero (n : ℕ) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

private lemma card_perm_ne_top (n : ℕ) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _

/-- Coordinate permutation symmetrization preserves the measure of the all-ones event
`{x | ∀ i, x i = 1}`. -/
@[simp, grind =]
theorem symmetrizeBernoulliLaw_allOnes (n : ℕ) (μ : Measure (Fin n → ℝ)) :
    symmetrizeBernoulliLaw n μ {x | ∀ i, x i = 1} = μ {x | ∀ i, x i = 1} := by
  rw [symmetrizeBernoulliLaw_apply μ (measurableSet_allOnes n)]
  have h_pre : ∀ π : Equiv.Perm (Fin n),
      (fun x : Fin n → ℝ ↦ fun i ↦ x (π i)) ⁻¹' {x | ∀ i, x i = 1} = {x | ∀ i, x i = 1} :=
    fun π ↦ Set.ext fun x ↦ π.forall_congr_right (q := fun i ↦ x i = 1)
  simp_rw [h_pre, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (card_perm_ne_zero n) (card_perm_ne_top n), one_mul]

/-- Coordinate permutation symmetrization preserves the real probability of the all-ones event
`{x | ∀ i, x i = 1}`. -/
@[simp, grind =]
theorem symmetrizeBernoulliLaw_real_allOnes (n : ℕ) (μ : Measure (Fin n → ℝ)) :
    (symmetrizeBernoulliLaw n μ).real {x | ∀ i, x i = 1} = μ.real {x | ∀ i, x i = 1} := by
  simp [measureReal_def]

/-- If `μ` is a probability measure on `Fin n → ℝ`, then `symmetrizeBernoulliLaw n μ` is also a
probability measure. -/
instance instIsProbabilityMeasureSymmetrizeBernoulliLaw (n : ℕ) (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (symmetrizeBernoulliLaw n μ) := by
  refine ⟨?_⟩
  rw [symmetrizeBernoulliLaw_apply μ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (card_perm_ne_zero n) (card_perm_ne_top n)

/-- Uniform $S_n$-symmetrization preserves `Papers.arxiv_2609_25595.IsKWiseBernoulli` for
`bernoulliCoord` on `Fin n → ℝ`: every permutation induces the identical product law
`Ber((1 : ℝ), 0, ⟨p, hp⟩)^s` on every $k$-element subset `s` of coordinates, so averaging over
`Equiv.Perm (Fin n)` preserves both the marginal laws and $k$-tuplewise independence. -/
theorem IsKWiseBernoulli.symmetrize {n k : ℕ} {p : ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsKWiseBernoulli n k p bernoulliCoord μ) :
    IsKWiseBernoulli n k p bernoulliCoord (symmetrizeBernoulliLaw n μ) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine isKWiseBernoulli_of_measureReal inferInstance ?_
    measurable_bernoulliCoord bernoulliCoord_eq_zero_or_one ?_
  · rcases eq_or_ne k 0 with rfl | hk0
    · exact isTuplewiseIndepFun_zero _ _
    · rcases lt_or_ge n k with hnk | hkn
      · exact isTuplewiseIndepFun_of_card_lt (by simpa using hnk)
      · have hp : p ∈ Set.Icc (0 : ℝ) 1 := hμ.mem_Icc (by omega)
        let q : unitInterval := ⟨p, hp⟩
        rw [isTuplewiseIndepFun_iff]
        intro s hs
        let Ψ : (Fin n → ℝ) → (s → ℝ) := fun x j ↦ bernoulliCoord j.1 x
        have hΨ : Measurable Ψ := Measurable.of_eval fun j : s ↦ measurable_bernoulliCoord j.1
        refine iIndepFun_of_map_eq_pi (fun j : s ↦ measurable_bernoulliCoord j.1)
          (ν := fun _ : s ↦ Ber((1 : ℝ), 0, q)) ?_
        rw [symmetrizeBernoulliLaw_def, Measure.map_smul _ hΨ.aemeasurable,
          Measure.map_finset_sum hΨ.aemeasurable]
        have h_term : ∀ π : Equiv.Perm (Fin n),
            (μ.map (fun x i ↦ x (π i))).map Ψ = Measure.pi (fun _ : s ↦ Ber((1 : ℝ), 0, q)) := by
          intro π
          rw [Measure.map_map hΨ (Measurable.of_eval fun i ↦ measurable_pi_apply (π i))]
          exact map_eq_pi_of_iIndepFun (fun j : s ↦ measurable_bernoulliCoord (π j.1))
            ((hμ.isTuplewiseIndepFun.precomp π.injective).iIndepFun_finset hs)
            (fun j : s ↦ hμ.hasLaw_bernoulliMeasure hp (π j.1))
        simp_rw [h_term, Finset.sum_const, Finset.card_univ]
        ext t ht
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
          Pi.natCast_apply]
        rw [← mul_assoc, ENNReal.inv_mul_cancel (card_perm_ne_zero n) (card_perm_ne_top n),
          one_mul]
  · intro i
    have hs : MeasurableSet {x : Fin n → ℝ | bernoulliCoord i x = 1} :=
      measurableSet_eq_fun (measurable_bernoulliCoord i) measurable_const
    have h_prob : ∀ π : Equiv.Perm (Fin n),
        μ ((fun x j ↦ x (π j)) ⁻¹' {x : Fin n → ℝ | bernoulliCoord i x = 1}) =
          ENNReal.ofReal p := fun π ↦ by
      change μ {x : Fin n → ℝ | bernoulliCoord (π i) x = 1} = ENNReal.ofReal p
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
        hμ.measureReal_eq_one_eq]
    rw [measureReal_def, symmetrizeBernoulliLaw_apply μ hs]
    simp_rw [h_prob, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (card_perm_ne_zero n) (card_perm_ne_top n), one_mul]
    by_cases hn : 1 ≤ n
    · exact ENNReal.toReal_ofReal (hμ.mem_Icc hn).1
    · exact Fin.elim0 (Nat.eq_zero_of_not_pos hn ▸ i)

/-- The extremal all-ones probability $M(n, k, p)$ over all $k$-tuplewise independent Bernoulli($p$)
laws on `Fin n → ℝ`. -/
noncomputable def maxAllOnesProb (n k : ℕ) (p : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ μ : Measure (Fin n → ℝ),
    IsKWiseBernoulli n k p bernoulliCoord μ ∧ q = μ.real {x | ∀ i, x i = 1}}

/-- Definitional expansion of `Papers.arxiv_2609_25595.maxAllOnesProb`. -/
lemma maxAllOnesProb_def (n k : ℕ) (p : ℝ) :
    maxAllOnesProb n k p =
      sSup {q : ℝ | ∃ μ : Measure (Fin n → ℝ),
        IsKWiseBernoulli n k p bernoulliCoord μ ∧ q = μ.real {x | ∀ i, x i = 1}} := rfl

private lemma bddAbove_maxAllOnesProbSet (n k : ℕ) (p : ℝ) :
    BddAbove {q : ℝ | ∃ μ : Measure (Fin n → ℝ),
      IsKWiseBernoulli n k p bernoulliCoord μ ∧ q = μ.real {x | ∀ i, x i = 1}} := by
  refine ⟨1, ?_⟩
  rintro q ⟨μ, hμ, rfl⟩
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact (measureReal_mono (Set.subset_univ {x : Fin n → ℝ | ∀ i, x i = 1})).trans_eq probReal_univ

/-- For any universe-polymorphic probability space `(Ω, P)` and any $k$-tuplewise independent
Bernoulli($p$) family `X : Fin n → Ω → ℝ`, the all-ones probability `P.real {ω | ∀ i, X i ω = 1}`
is bounded above by `Papers.arxiv_2609_25595.maxAllOnesProb n k p`. -/
theorem IsKWiseBernoulli.measureReal_allOnes_le_maxAllOnesProb {n k : ℕ} {p : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hX : IsKWiseBernoulli n k p X P) :
    P.real {ω | ∀ i, X i ω = 1} ≤ maxAllOnesProb n k p := by
  rw [maxAllOnesProb_def]
  exact le_csSup (bddAbove_maxAllOnesProbSet n k p)
    ⟨P.map (fun ω i ↦ X i ω), hX.map_coord, hX.map_coord_allOnes.symm⟩

end KWiseBernoulli

/-! ### Count distributions and the binomial moment system -/

section CountDistAndMoments

/-- A real sequence `w : ℕ → ℝ` is a feasible count distribution of parameters `(n, k, p)` if it
is supported on `{0, ..., n}`, nonnegative on `{0, ..., n}`, and satisfies the binomial falling
moment equations `∑ s ∈ Finset.range (n + 1), w s * s.choose r = n.choose r * p ^ r` for all
`r ≤ k`. -/
def IsFeasibleCountDist (n k : ℕ) (p : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ s, n < s → w s = 0) ∧ (∀ s ≤ n, 0 ≤ w s) ∧
    ∀ r ≤ k, ∑ s ∈ Finset.range (n + 1), w s * (s.choose r : ℝ) = (n.choose r : ℝ) * p ^ r

/-- Definitional expansion of `Papers.arxiv_2609_25595.IsFeasibleCountDist`. -/
lemma isFeasibleCountDist_def (n k : ℕ) (p : ℝ) (w : ℕ → ℝ) :
    IsFeasibleCountDist n k p w =
      ((∀ s, n < s → w s = 0) ∧ (∀ s ≤ n, 0 ≤ w s) ∧
        ∀ r ≤ k, ∑ s ∈ Finset.range (n + 1), w s * (s.choose r : ℝ) =
          (n.choose r : ℝ) * p ^ r) := rfl

/-- Characterization of `Papers.arxiv_2609_25595.IsFeasibleCountDist`. -/
@[simp, grind =]
lemma isFeasibleCountDist_iff {n k : ℕ} {p : ℝ} {w : ℕ → ℝ} :
    IsFeasibleCountDist n k p w ↔
      (∀ s, n < s → w s = 0) ∧ (∀ s ≤ n, 0 ≤ w s) ∧
        ∀ r ≤ k, ∑ s ∈ Finset.range (n + 1), w s * (s.choose r : ℝ) =
          (n.choose r : ℝ) * p ^ r := Iff.rfl

/-- Support vanishing above `n` for a `Papers.arxiv_2609_25595.IsFeasibleCountDist`. -/
theorem IsFeasibleCountDist.eq_zero_of_gt {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsFeasibleCountDist n k p w) {s : ℕ} (hs : n < s) : w s = 0 := hw.1 s hs

/-- Global nonnegativity `0 ≤ w s` for every `s : ℕ` when `w` satisfies
`Papers.arxiv_2609_25595.IsFeasibleCountDist`. -/
theorem IsFeasibleCountDist.nonneg {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsFeasibleCountDist n k p w) (s : ℕ) : 0 ≤ w s := by
  rcases le_or_gt s n with hs | hs
  · exact hw.2.1 s hs
  · rw [hw.eq_zero_of_gt hs]

/-- Falling-moment identity of order `r ≤ k` for a `Papers.arxiv_2609_25595.IsFeasibleCountDist`. -/
theorem IsFeasibleCountDist.moment_eq {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsFeasibleCountDist n k p w) {r : ℕ} (hr : r ≤ k) :
    ∑ s ∈ Finset.range (n + 1), w s * (s.choose r : ℝ) = (n.choose r : ℝ) * p ^ r := hw.2.2 r hr

/-- Total-mass normalization `∑ s ∈ Finset.range (n + 1), w s = 1` for any
`Papers.arxiv_2609_25595.IsFeasibleCountDist` (from the `r = 0` moment constraint). -/
theorem IsFeasibleCountDist.sum_eq_one {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsFeasibleCountDist n k p w) :
    ∑ s ∈ Finset.range (n + 1), w s = 1 := by simpa using hw.moment_eq (Nat.zero_le k)

/-- Every weight `w s` of a `Papers.arxiv_2609_25595.IsFeasibleCountDist` satisfies `w s ≤ 1`. -/
theorem IsFeasibleCountDist.le_one {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsFeasibleCountDist n k p w) (s : ℕ) : w s ≤ 1 := by
  rcases le_or_gt s n with hs | hs
  · rw [← hw.sum_eq_one]
    exact Finset.single_le_sum (fun t _ ↦ hw.nonneg t) (Finset.mem_range.mpr (by omega))
  · rw [hw.eq_zero_of_gt hs]; exact zero_le_one

/-- Whenever `1 ≤ k`, `k ≤ n`, and `IsFeasibleCountDist n k p w` holds, the first-moment equation
forces `p ∈ Set.Icc 0 1`. -/
theorem IsFeasibleCountDist.mem_Icc {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsFeasibleCountDist n k p w) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) :
    p ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm1 := hw.moment_eq hk₁
  simp only [Nat.choose_one_right, pow_one] at hm1
  refine ⟨?_, ?_⟩
  · have h_nn : 0 ≤ ∑ s ∈ Finset.range (n + 1), w s * (s : ℝ) :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (hw.nonneg s) (Nat.cast_nonneg s)
    rw [hm1] at h_nn; exact nonneg_of_mul_nonneg_right h_nn hn_pos
  · have h_ub : ∑ s ∈ Finset.range (n + 1), w s * (s : ℝ) ≤
        ∑ s ∈ Finset.range (n + 1), w s * (n : ℝ) :=
      Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) (hw.nonneg s)
    rw [hm1, ← Finset.sum_mul, hw.sum_eq_one, one_mul] at h_ub
    exact le_of_mul_le_mul_left (by simpa [mul_comm] using h_ub) hn_pos

/-- For `p ∈ Set.Icc 0 1`, the binomial weight sequence
`fun s ↦ if s ≤ n then n.choose s * p ^ s * (1 - p) ^ (n - s) else 0` is a feasible count
distribution at every order `k`. -/
theorem isFeasibleCountDist_binomial {n k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsFeasibleCountDist n k p
      (fun s ↦ if s ≤ n then (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) else 0) := by
  rcases hp with ⟨hp0, hp1⟩
  refine ⟨fun s hs ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hs),
    fun s hs ↦ ?_, fun r _ ↦ ?_⟩
  · dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (sub_nonneg.mpr hp1) _)
  · have h_ite : ∑ s ∈ Finset.range (n + 1),
        (if s ≤ n then (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) else 0) * (s.choose r : ℝ) =
          ∑ s ∈ Finset.range (n + 1),
            (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * (s.choose r : ℝ) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [ite_eq_left_iff.mpr fun hnot ↦
          absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hnot]
    rw [h_ite]
    rcases lt_or_ge n r with hnr | hrn
    · rw [Nat.choose_eq_zero_of_lt hnr, Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp [Nat.choose_eq_zero_of_lt
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hnr)]
    · rw [show n + 1 = r + (n - r + 1) by omega, Finset.sum_range_add]
      have h_low : ∑ s ∈ Finset.range r,
          (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * (s.choose r : ℝ) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs)]
      rw [h_low, zero_add]
      have h_term : ∀ j ∈ Finset.range (n - r + 1),
          (n.choose (r + j) : ℝ) * p ^ (r + j) * (1 - p) ^ (n - (r + j)) *
            ((r + j).choose r : ℝ) =
          ((n.choose r : ℝ) * p ^ r) *
            (p ^ j * (1 - p) ^ (n - r - j) * ((n - r).choose j : ℝ)) := by
        intro j _
        have h_ch : (n.choose (r + j) : ℝ) * ((r + j).choose r : ℝ) =
            (n.choose r : ℝ) * ((n - r).choose j : ℝ) := by
          have h_nat := Nat.choose_mul (n := n) (k := r + j) (s := r) (Nat.le_add_right r j)
          rw [Nat.add_sub_cancel_left] at h_nat; exact_mod_cast h_nat
        rw [Nat.sub_add_eq n r j, pow_add p r j]
        linear_combination (p ^ r * p ^ j * (1 - p) ^ (n - r - j)) * h_ch
      rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum]
      have h_binom := (add_pow p (1 - p) (n - r)).symm
      rw [add_sub_cancel, one_pow] at h_binom
      rw [h_binom, mul_one]

/-- Total-count probability distribution `w_s = P.real {ω | ∑ i, X i ω = s}` (for `s ≤ n`, and `0`
for `n < s`) associated with a family `X : Fin n → Ω → ℝ`. -/
noncomputable def countDist {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (P : Measure Ω) (s : ℕ) : ℝ :=
  if s ≤ n then P.real {ω | ∑ i : Fin n, X i ω = (s : ℝ)} else 0

/-- Definitional expansion of `Papers.arxiv_2609_25595.countDist`. -/
lemma countDist_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (P : Measure Ω) (s : ℕ) :
    countDist X P s = if s ≤ n then P.real {ω | ∑ i : Fin n, X i ω = (s : ℝ)} else 0 := rfl

/-- Evaluation of `Papers.arxiv_2609_25595.countDist` for `s ≤ n`. -/
lemma countDist_of_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (P : Measure Ω) {s : ℕ} (hs : s ≤ n) :
    countDist X P s = P.real {ω | ∑ i : Fin n, X i ω = (s : ℝ)} :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot

/-- Vanishing of `Papers.arxiv_2609_25595.countDist` for `n < s`. -/
@[simp, grind =]
lemma countDist_of_gt {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (P : Measure Ω) {s : ℕ} (hs : n < s) :
    countDist X P s = 0 :=
  ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hs)

private lemma sum_eq_card_ones_of_zero_or_one {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i : Fin n, v i = 0 ∨ v i = 1) :
    ∑ i : Fin n, v i = ((Finset.univ.filter (fun i : Fin n ↦ v i = 1)).card : ℝ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ v i = 1)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v i = 1), v i =
      ((Finset.univ.filter (fun i : Fin n ↦ v i = 1)).card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]; simp
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ v i = 1), v i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (hv i).resolve_right (Finset.mem_filter.mp hi).2
  rw [h1, h0, add_zero]

private lemma sum_powersetCard_prod_eq_choose_of_zero_or_one {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i : Fin n, v i = 0 ∨ v i = 1) (r : ℕ) :
    ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), ∏ i ∈ T, v i =
      (((Finset.univ.filter (fun i : Fin n ↦ v i = 1)).card.choose r) : ℝ) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ v i = 1)
  have h_prod : ∀ T : Finset (Fin n), ∏ i ∈ T, v i = if T ⊆ S then (1 : ℝ) else 0 := fun T ↦ by
    split_ifs with hTS
    · exact Finset.prod_eq_one fun i hi ↦ (Finset.mem_filter.mp (hTS hi)).2
    · obtain ⟨i₀, hi₀T, hi₀S⟩ := Finset.not_subset.mp hTS
      exact Finset.prod_eq_zero hi₀T
        ((hv i₀).resolve_right fun h1 ↦ hi₀S (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h1⟩))
  simp_rw [h_prod]
  rw [← Finset.sum_filter]
  have h_filt : (Finset.powersetCard r (Finset.univ : Finset (Fin n))).filter (· ⊆ S) =
      Finset.powersetCard r S := by ext T; simp [Finset.mem_powersetCard, and_comm]
  rw [h_filt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]

/-- For any `IsKWiseBernoulli` family `X : Fin n → Ω → ℝ`, the final count weight
`countDist X P n` equals the all-ones probability `P.real {ω | ∀ i, X i ω = 1}`. -/
theorem IsKWiseBernoulli.countDist_last {n k : ℕ} {p : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {P : Measure Ω} (hX : IsKWiseBernoulli n k p X P) :
    countDist X P n = P.real {ω | ∀ i, X i ω = 1} := by
  classical
  rw [countDist_of_le X P le_rfl]
  congr 1; ext ω; simp only [Set.mem_ofPred]
  rw [sum_eq_card_ones_of_zero_or_one (fun i ↦ hX.eq_zero_or_one i ω)]
  norm_cast
  have h_iff := Finset.card_filter_eq_iff
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ X i ω = 1)
  rw [Finset.card_fin] at h_iff
  simpa using h_iff

private lemma integrable_and_integral_prod_subset {n k r : ℕ} {p : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω}
    (hk : k ≤ n) (hr : r ≤ k) (hX : IsKWiseBernoulli n k p X P)
    {T : Finset (Fin n)} (hT : T.card = r) :
    Integrable (fun ω ↦ ∏ i ∈ T, X i ω) P ∧ ∫ ω, (∏ i ∈ T, X i ω) ∂P = p ^ r := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let B : Set Ω := ⋂ i ∈ T, X i ⁻¹' {(1 : ℝ)}
  have hB_meas : MeasurableSet B :=
    MeasurableSet.biInter T.countable_toSet fun i _ ↦ hX.measurable i (measurableSet_singleton 1)
  have h_ind_eq : (fun ω ↦ ∏ i ∈ T, X i ω) = B.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hmem : ω ∈ B
    · rw [Set.indicator_of_mem hmem]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp only [B, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hmem
      exact hmem i hi
    · rw [Set.indicator_of_notMem hmem]
      simp only [B, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hmem
      push Not at hmem
      obtain ⟨i₀, hi₀T, hi₀1⟩ := hmem
      exact Finset.prod_eq_zero hi₀T ((hX.eq_zero_or_one i₀ ω).resolve_right hi₀1)
  refine ⟨h_ind_eq ▸ (integrable_const (1 : ℝ)).indicator hB_meas, ?_⟩
  rw [h_ind_eq, integral_indicator_const (1 : ℝ) hB_meas, smul_eq_mul, mul_one]
  have hr_ind : IsTuplewiseIndepFun r X P :=
    hX.isTuplewiseIndepFun.mono_of_le_card hr (by simpa using hk)
  rw [measureReal_def, hr_ind.measure_inter_preimage_eq_mul hT fun _ _ ↦ measurableSet_singleton 1,
    ENNReal.toReal_prod]
  have h_fac : ∀ i ∈ T, (P (X i ⁻¹' {(1 : ℝ)})).toReal = p := fun _ _ ↦ hX.measureReal_eq_one_eq
  rw [Finset.prod_congr rfl h_fac, Finset.prod_const, hT]

/-- Forward moment reduction: when `k ≤ n`, the count distribution `countDist X P` of any
$k$-tuplewise independent Bernoulli($p$) family `X` satisfies
`Papers.arxiv_2609_25595.IsFeasibleCountDist`. -/
theorem IsKWiseBernoulli.isFeasibleCountDist_countDist {n k : ℕ} {p : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω}
    (hk : k ≤ n) (hX : IsKWiseBernoulli n k p X P) :
    IsFeasibleCountDist n k p (countDist X P) := by
  classical
  refine ⟨fun s hs ↦ countDist_of_gt X P hs, fun s hs ↦ ?_, fun r hr ↦ ?_⟩
  · rw [countDist_of_le X P hs]; exact measureReal_nonneg
  · let A : ℕ → Set Ω := fun s ↦ {ω | ∑ i : Fin n, X i ω = (s : ℝ)}
    have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
    have hA_meas : ∀ s, MeasurableSet (A s) := fun s ↦
      measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ hX.measurable i) measurable_const
    have h_lhs_int : ∫ ω, (∑ s ∈ Finset.range (n + 1),
          (A s).indicator (fun _ ↦ (s.choose r : ℝ)) ω) ∂P =
        ∑ s ∈ Finset.range (n + 1), countDist X P s * (s.choose r : ℝ) := by
      rw [integral_finsetSum _ fun s _ ↦ (integrable_const (s.choose r : ℝ)).indicator (hA_meas s)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [integral_indicator_const _ (hA_meas s), smul_eq_mul,
        countDist_of_le X P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
    have h_pt_eq : (fun ω ↦ ∑ s ∈ Finset.range (n + 1),
          (A s).indicator (fun _ ↦ (s.choose r : ℝ)) ω) =
        (fun ω ↦ ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), ∏ i ∈ T, X i ω) := by
      ext ω
      have hω : ∀ i : Fin n, X i ω = 0 ∨ X i ω = 1 := fun i ↦ hX.eq_zero_or_one i ω
      rw [sum_powersetCard_prod_eq_choose_of_zero_or_one hω r]
      let c := (Finset.univ.filter (fun i : Fin n ↦ X i ω = 1)).card
      have hc_le : c ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n ↦ X i ω = 1))
      have hsum : ∑ i : Fin n, X i ω = (c : ℝ) := sum_eq_card_ones_of_zero_or_one hω
      rw [Finset.sum_eq_single c]
      · rw [Set.indicator_of_mem (show ω ∈ A c from hsum)]
      · intro s _ hsc
        refine Set.indicator_of_notMem (fun hmem ↦ hsc ?_) _
        exact_mod_cast (hsum.symm.trans hmem).symm
      · exact fun hc_not ↦ False.elim (hc_not (Finset.mem_range.mpr (by omega)))
    rw [← h_lhs_int, h_pt_eq, integral_finsetSum _ fun T hT ↦
      (integrable_and_integral_prod_subset hk hr hX (Finset.mem_powersetCard.mp hT).2).1]
    rw [Finset.sum_congr rfl fun T hT ↦
      (integrable_and_integral_prod_subset hk hr hX (Finset.mem_powersetCard.mp hT).2).2,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]

end CountDistAndMoments

/-! ### Uniform-slice reconstruction and extremal equivalence -/

section SliceReconstruction

private def boolWeight {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i ↦ b i)).card

private lemma boolWeight_le (n : ℕ) (b : Fin n → Bool) : boolWeight b ≤ n := by
  simpa [boolWeight] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n ↦ b i))

/-- Exchangeable binary measure on `Fin n → ℝ` reconstructed from a count weight sequence
`w : ℕ → ℝ` by assigning mass `w s / n.choose s` to every `{0, 1}`-vector of Hamming weight `s`. -/
noncomputable def symmetrizedCountMeasure (n : ℕ) (w : ℕ → ℝ) : Measure (Fin n → ℝ) :=
  ∑ b : Fin n → Bool,
    ENNReal.ofReal (w (Finset.univ.filter (fun i ↦ b i)).card /
      (n.choose (Finset.univ.filter (fun i ↦ b i)).card : ℝ)) •
      Measure.dirac (fun i ↦ if b i then (1 : ℝ) else 0)

/-- Definitional expansion of `Papers.arxiv_2609_25595.symmetrizedCountMeasure`. -/
lemma symmetrizedCountMeasure_def (n : ℕ) (w : ℕ → ℝ) :
    symmetrizedCountMeasure n w =
      ∑ b : Fin n → Bool,
        ENNReal.ofReal (w (Finset.univ.filter (fun i ↦ b i)).card /
          (n.choose (Finset.univ.filter (fun i ↦ b i)).card : ℝ)) •
          Measure.dirac (fun i ↦ if b i then (1 : ℝ) else 0) := rfl

/-- Evaluation of `Papers.arxiv_2609_25595.symmetrizedCountMeasure` on a measurable set
`s : Set (Fin n → ℝ)`. -/
@[simp, grind =]
lemma symmetrizedCountMeasure_apply {n : ℕ} (w : ℕ → ℝ) {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) :
    symmetrizedCountMeasure n w s =
      ∑ b : Fin n → Bool,
        ENNReal.ofReal (w (Finset.univ.filter (fun i ↦ b i)).card /
          (n.choose (Finset.univ.filter (fun i ↦ b i)).card : ℝ)) *
          s.indicator 1 (fun i ↦ if b i then (1 : ℝ) else 0) := by
  rw [symmetrizedCountMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]

/-- Under `symmetrizedCountMeasure`, any feasible count distribution `w` assigns
real probability `w n` to the all-ones vector `{x | ∀ i, x i = 1}`. -/
theorem symmetrizedCountMeasure_allOnes {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsFeasibleCountDist n k p w) :
    (symmetrizedCountMeasure n w).real {x | ∀ i, x i = 1} = w n := by
  rw [measureReal_def, symmetrizedCountMeasure_apply w (measurableSet_allOnes n)]
  rw [Finset.sum_eq_single (fun _ : Fin n ↦ true)]
  · simp [ENNReal.toReal_ofReal (hw.nonneg n)]
  · intro b _ hb_ne
    have h_not : (fun i : Fin n ↦ if b i then (1 : ℝ) else 0) ∉
        {x : Fin n → ℝ | ∀ i : Fin n, x i = 1} := fun hmem ↦ hb_ne <| funext fun i ↦ by
      have hi : (if b i then (1 : ℝ) else 0) = 1 := hmem i
      cases hbi : b i <;> simp [hbi] at hi ⊢
    rw [Set.indicator_of_notMem h_not, mul_zero]
  · exact fun h_abs ↦ False.elim (h_abs (Finset.mem_univ _))

private def boolEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun b := Finset.univ.filter (fun i ↦ b i)
  invFun B i := decide (i ∈ B)
  left_inv b := by ext i; simp
  right_inv B := by ext i; simp

private lemma card_bool_slice_superset {n : ℕ} (T : Finset (Fin n)) (s : ℕ) :
    ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun b ↦ boolWeight b = s ∧ ∀ i ∈ T, b i = true)).card =
      if T.card ≤ s then (n - T.card).choose (s - T.card) else 0 := by
  classical
  have h_bij : ((Finset.univ : Finset (Fin n → Bool)).filter
        (fun b ↦ boolWeight b = s ∧ ∀ i ∈ T, b i = true)).card =
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun B ↦ B.card = s ∧ T ⊆ B)).card := by
    refine Finset.card_bij (fun b _ ↦ boolEquivFinset n b) ?_ ?_ ?_
    · intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨hcard, hsub⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard,
        fun i hi ↦ by simpa [boolEquivFinset] using hsub i hi⟩
    · exact fun _ _ _ _ h_eq ↦ (boolEquivFinset n).injective h_eq
    · intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨hcard, hsub⟩
      refine ⟨(boolEquivFinset n).symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        (boolEquivFinset n).apply_symm_apply B⟩
      · simpa [boolWeight, boolEquivFinset] using
          ((boolEquivFinset n).apply_symm_apply B).symm ▸ hcard
      · exact fun i hi ↦ by simpa [boolEquivFinset] using hsub hi
  rw [h_bij]
  split_ifs with hrs
  · rw [← show (Tᶜ : Finset (Fin n)).card = n - T.card by rw [Finset.card_compl, Fintype.card_fin],
      ← Finset.card_powersetCard]
    refine Finset.card_bij (fun B _ ↦ B \ T) ?_ ?_ ?_
    · intro B hB
      rcases (Finset.mem_filter.mp hB).2 with ⟨hcard, hsub⟩
      exact Finset.mem_powersetCard.mpr ⟨fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2,
        by rw [Finset.card_sdiff_of_subset hsub, hcard]⟩
    · intro B₁ hB₁ B₂ hB₂ h_eq
      rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hB₁).2.2,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hB₂).2.2, h_eq]
    · intro C hC
      rcases Finset.mem_powersetCard.mp hC with ⟨hCT, hCcard⟩
      have hdisj : Disjoint T C :=
        Finset.disjoint_left.mpr fun i hiT hiC ↦ (Finset.mem_compl.mp (hCT hiC)) hiT
      refine ⟨T ∪ C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hCcard, Nat.add_sub_of_le hrs]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun B _ ⟨hcard, hsub⟩ ↦ hrs (hcard ▸ Finset.card_le_card hsub)

private lemma sum_bool_slice_superset_eq_pow {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hk₂ : k ≤ n) (hw : IsFeasibleCountDist n k p w) {T : Finset (Fin n)} (hT : T.card ≤ k) :
    ∑ b : Fin n → Bool,
      (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
        (∏ i ∈ T, if b i then (1 : ℝ) else 0) = p ^ T.card := by
  classical
  let r := T.card
  have h_nr_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (hT.trans hk₂)
  have h_prod : ∀ b : Fin n → Bool,
      (∏ i ∈ T, if b i then (1 : ℝ) else 0) = if ∀ i ∈ T, b i = true then 1 else 0 := fun b ↦ by
    split_ifs with hall
    · exact Finset.prod_eq_one fun i hi ↦ by simp [hall i hi]
    · push Not at hall; obtain ⟨i₀, hi₀T, hi₀f⟩ := hall
      exact Finset.prod_eq_zero hi₀T (by simp [hi₀f])
  simp_rw [h_prod]
  let f : (Fin n → Bool) → ℝ := fun b ↦
    (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
      (if ∀ i ∈ T, b i = true then (1 : ℝ) else 0)
  have h_part : ∑ b ∈ (Finset.univ : Finset (Fin n → Bool)), f b =
      ∑ s ∈ Finset.range (n + 1),
        ∑ b ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun b ↦ boolWeight b = s), f b :=
    (Finset.sum_fiberwise_of_maps_to (g := boolWeight)
      (fun b _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (boolWeight_le n b))) f).symm
  change ∑ b ∈ (Finset.univ : Finset (Fin n → Bool)), f b = p ^ r
  rw [h_part]
  have h_slice : ∀ s ∈ Finset.range (n + 1),
      (∑ b ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun b ↦ boolWeight b = s), f b) =
        w s * (s.choose r : ℝ) / (n.choose r : ℝ) := by
    intro s hs
    have h_ns_pos : (0 : ℝ) < (n.choose s : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    have h_congr : (∑ b ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun b ↦ boolWeight b = s),
          f b) =
        (w s / (n.choose s : ℝ)) *
          ((((Finset.univ : Finset (Fin n → Bool)).filter
            (fun b ↦ boolWeight b = s ∧ ∀ i ∈ T, b i = true)).card) : ℝ) := by
      have h_eq1 : (∑ b ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun b ↦ boolWeight b = s),
            f b) =
          ∑ b ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun b ↦ boolWeight b = s),
            if ∀ i ∈ T, b i = true then w s / (n.choose s : ℝ) else 0 :=
        Finset.sum_congr rfl fun b hb ↦ by
          dsimp only [f]; rw [(Finset.mem_filter.mp hb).2]; split_ifs <;> ring
      rw [h_eq1, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    rw [h_congr, card_bool_slice_superset T s]
    change (w s / (n.choose s : ℝ)) *
        ((if r ≤ s then (n - r).choose (s - r) else 0 : ℕ) : ℝ) =
      w s * (s.choose r : ℝ) / (n.choose r : ℝ)
    split_ifs with hrs
    · have h_ch : (n.choose r : ℝ) * ((n - r).choose (s - r) : ℝ) =
          (n.choose s : ℝ) * (s.choose r : ℝ) := by
        exact_mod_cast (Nat.choose_mul (n := n) (k := s) (s := r) hrs).symm
      rw [div_mul_eq_mul_div, div_eq_div_iff h_ns_pos.ne' h_nr_pos.ne']
      linear_combination w s * h_ch
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hrs)]
  rw [Finset.sum_congr rfl h_slice, ← Finset.sum_div, hw.moment_eq hT,
    mul_div_cancel_left₀ _ h_nr_pos.ne']

private lemma prod_one_sub_eq_sum_powerset {ι : Type*} (S : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ S, (1 - g i) = ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * ∏ i ∈ U, g i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_powerset_insert ha]
    have h_img : ∑ U ∈ S.powerset, (-1 : ℝ) ^ (insert a U).card * ∏ i ∈ insert a U, g i =
        (-g a) * ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * ∏ i ∈ U, g i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have haU : a ∉ U := fun hmem ↦ ha (Finset.mem_powerset.mp hU hmem)
      rw [Finset.card_insert_of_notMem haU, Finset.prod_insert haU, pow_succ]; ring
    rw [h_img]; ring

private lemma bool_pattern_indicator_eq_prod {n : ℕ} (K : Finset (Fin n)) (u : K → Bool)
    (b : Fin n → Bool) :
    (if ∀ j : K, b j.1 = u j then (1 : ℝ) else 0) =
      (∏ i ∈ (K.attach.filter (fun j ↦ u j = true)).image Subtype.val,
        if b i then (1 : ℝ) else 0) *
      (∏ i ∈ (K.attach.filter (fun j ↦ u j = false)).image Subtype.val,
        (1 - if b i then (1 : ℝ) else 0)) := by
  by_cases h_match : ∀ j : K, b j.1 = u j
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h_match hnot]
    have hp1 : (∏ i ∈ (K.attach.filter (fun j ↦ u j = true)).image Subtype.val,
        if b i then (1 : ℝ) else 0) = 1 := Finset.prod_eq_one fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      simp [h_match j, (Finset.mem_filter.mp hj).2]
    have hp0 : (∏ i ∈ (K.attach.filter (fun j ↦ u j = false)).image Subtype.val,
        (1 - if b i then (1 : ℝ) else 0)) = 1 := Finset.prod_eq_one fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      simp [h_match j, (Finset.mem_filter.mp hj).2]
    rw [hp1, hp0, mul_one]
  · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h_match]
    push Not at h_match; obtain ⟨j, hj_ne⟩ := h_match
    cases huj : u j
    · have hb_true : b j.1 = true := by
        cases hbj : b j.1
        · exact False.elim (hj_ne (hbj.trans huj.symm))
        · rfl
      have hj₀ : j.1 ∈ (K.attach.filter (fun j ↦ u j = false)).image Subtype.val :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_attach K j, huj⟩, rfl⟩
      rw [Finset.prod_eq_zero hj₀ (by simp [hb_true]), mul_zero]
    · have hb_false : b j.1 = false := by
        cases hbj : b j.1
        · rfl
        · exact False.elim (hj_ne (hbj.trans huj.symm))
      have hj₁ : j.1 ∈ (K.attach.filter (fun j ↦ u j = true)).image Subtype.val :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_attach K j, huj⟩, rfl⟩
      rw [Finset.prod_eq_zero hj₁ (by simp [hb_false]), zero_mul]

private lemma sum_bool_pattern_eq_bernoulli_prod {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hk₂ : k ≤ n) (hw : IsFeasibleCountDist n k p w) {K : Finset (Fin n)} (hK : K.card = k)
    (u : K → Bool) :
    ∑ b ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun b ↦ ∀ j : K, b j.1 = u j),
      (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) =
      ∏ j : K, (if u j then p else 1 - p) := by
  classical
  let K₁ : Finset (Fin n) := (K.attach.filter (fun j ↦ u j = true)).image Subtype.val
  let K₀ : Finset (Fin n) := (K.attach.filter (fun j ↦ u j = false)).image Subtype.val
  have hK₁_sub : K₁ ⊆ K := fun i hi ↦ by rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact j.2
  have hK₀_sub : K₀ ⊆ K := fun i hi ↦ by rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact j.2
  have hdisj : Disjoint K₁ K₀ := Finset.disjoint_left.mpr fun i hi₁ hi₀ ↦ by
    rcases Finset.mem_image.mp hi₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hi₀ with ⟨j₀, hj₀, hj_eq⟩
    rcases Subtype.ext hj_eq with rfl
    exact Bool.false_ne_true ((Finset.mem_filter.mp hj₀).2.symm.trans (Finset.mem_filter.mp hj₁).2)
  have h_lhs : ∑ b ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun b ↦ ∀ j : K, b j.1 = u j),
        (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) =
      ∑ b : Fin n → Bool, (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
        ((∏ i ∈ K₁, if b i then (1 : ℝ) else 0) *
          (∏ i ∈ K₀, (1 - if b i then (1 : ℝ) else 0))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← bool_pattern_indicator_eq_prod K u b]; split_ifs <;> ring
  rw [h_lhs]
  simp_rw [prod_one_sub_eq_sum_powerset K₀, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h_U : ∀ U ∈ K₀.powerset,
      (∑ b : Fin n → Bool, (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
        ((∏ i ∈ K₁, if b i then (1 : ℝ) else 0) *
          ((-1 : ℝ) ^ U.card * ∏ i ∈ U, if b i then (1 : ℝ) else 0))) =
      p ^ K₁.card * ((-1 : ℝ) ^ U.card * ∏ _ ∈ U, p) := by
    intro U hU
    have hUK₀ : U ⊆ K₀ := Finset.mem_powerset.mp hU
    have hdisjU : Disjoint K₁ U := Disjoint.mono_right hUK₀ hdisj
    have h_card_le : (K₁ ∪ U).card ≤ k :=
      hK ▸ Finset.card_le_card (Finset.union_subset hK₁_sub (hUK₀.trans hK₀_sub))
    have h_rearr : ∀ b : Fin n → Bool,
        (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
          ((∏ i ∈ K₁, if b i then (1 : ℝ) else 0) *
            ((-1 : ℝ) ^ U.card * ∏ i ∈ U, if b i then (1 : ℝ) else 0)) =
        (-1 : ℝ) ^ U.card * ((w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
          ∏ i ∈ K₁ ∪ U, if b i then (1 : ℝ) else 0) := fun b ↦ by
      rw [Finset.prod_union hdisjU]; ring
    simp_rw [h_rearr, ← Finset.mul_sum]
    rw [sum_bool_slice_superset_eq_pow hk₂ hw h_card_le, Finset.card_union_of_disjoint hdisjU,
      pow_add, Finset.prod_const]; ring
  rw [Finset.sum_congr rfl h_U, ← Finset.mul_sum, ← prod_one_sub_eq_sum_powerset K₀ (fun _ ↦ p),
    Finset.prod_const,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : K ↦ u j = true)]
  have hc1 : ((Finset.univ : Finset K).filter (fun j ↦ u j = true)).card = K₁.card := by
    dsimp only [K₁]; rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_bij (fun j _ ↦ j) (fun j hj ↦ by simpa using (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ h) (fun j hj ↦ ⟨j, by simpa using (Finset.mem_filter.mp hj).2, rfl⟩)
  have hc0 : ((Finset.univ : Finset K).filter (fun j ↦ ¬ u j = true)).card = K₀.card := by
    dsimp only [K₀]; rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_bij (fun j _ ↦ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach K j, by
        have hnot := (Finset.mem_filter.mp hj).2; cases huj : u j <;> simp_all⟩)
      (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        simp [(Finset.mem_filter.mp hj).2]⟩, rfl⟩)
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ ↦ p) fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2],
      Finset.prod_const, hc1]
  · rw [Finset.prod_congr rfl (g := fun _ ↦ 1 - p)
        fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2],
      Finset.prod_const, hc0]

private lemma pi_bernoulliMeasure_eq_sum_dirac {κ : Type*} [Fintype κ]
    (s : Finset (κ → Bool)) (hs_univ : ∀ u : κ → Bool, u ∈ s) (q : unitInterval) :
    Measure.pi (fun _ : κ ↦ Ber((1 : ℝ), 0, q)) =
      ∑ u ∈ s,
        ENNReal.ofReal (∏ j : κ, if u j then (q : ℝ) else 1 - (q : ℝ)) •
          Measure.dirac (fun j : κ ↦ if u j then (1 : ℝ) else 0) := by
  classical
  rw [show s = Finset.univ from Finset.ext fun u ↦ ⟨fun _ ↦ Finset.mem_univ u, fun _ ↦ hs_univ u⟩]
  refine Measure.pi_eq fun sets hsets ↦ ?_
  have h_meas : MeasurableSet (Set.univ.pi sets) := MeasurableSet.univ_pi hsets
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have h_term : ∀ u : κ → Bool,
      (ENNReal.ofReal (∏ j : κ, if u j then (q : ℝ) else 1 - (q : ℝ)) •
        Measure.dirac (fun j : κ ↦ if u j then (1 : ℝ) else 0)) (Set.univ.pi sets) =
      ∏ j : κ, (ENNReal.ofReal (if u j then (q : ℝ) else 1 - (q : ℝ)) *
        (sets j).indicator 1 (if u j then (1 : ℝ) else 0)) := by
    intro u
    rw [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ h_meas, smul_eq_mul,
      Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by cases u j <;> simp [q.2.1, q.2.2])]
    congr 1
    by_cases hu : ∀ j : κ, (if u j then (1 : ℝ) else 0) ∈ sets j
    · rw [Set.indicator_of_mem (by simpa using hu),
        Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hu j) 1]; rfl
    · push Not at hu; obtain ⟨j₀, hj₀⟩ := hu
      rw [Set.indicator_of_notMem (by simpa using ⟨j₀, hj₀⟩)]
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ 1)).symm
  simp_rw [h_term]
  rw [← (Fintype.prod_sum fun (j : κ) (b : Bool) ↦
    ENNReal.ofReal (if b then (q : ℝ) else 1 - (q : ℝ)) *
      (sets j).indicator 1 (if b then (1 : ℝ) else 0))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  have hq : ENNReal.ofReal (q : ℝ) = (unitInterval.toNNReal q : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal q.2.1]; rfl
  have hq' : ENNReal.ofReal (1 - (q : ℝ)) =
      (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr q.2.2)]; rfl
  rw [bernoulliMeasure_def]
  simp only [Bool.false_eq_true, ↓reduceIte, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, Measure.dirac_apply' _ (hsets j), ENNReal.smul_def, smul_eq_mul, hq, hq']

/-- Any `IsFeasibleCountDist` induces a probability measure on `Fin n → ℝ` via
`Papers.arxiv_2609_25595.symmetrizedCountMeasure`. -/
theorem isProbabilityMeasure_symmetrizedCountMeasure {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsFeasibleCountDist n k p w) :
    IsProbabilityMeasure (symmetrizedCountMeasure n w) := by
  refine ⟨?_⟩
  rw [symmetrizedCountMeasure_apply w MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ div_nonneg (hw.nonneg _) (Nat.cast_nonneg _))]
  have h_sum := sum_bool_slice_superset_eq_pow (n := n) (k := 0) (p := p) (w := w)
    (Nat.zero_le n) ⟨hw.1, hw.2.1, fun r hr ↦ hw.moment_eq (hr.trans (Nat.zero_le k))⟩
    (T := ∅) (by simp)
  simpa [boolWeight] using congrArg ENNReal.ofReal h_sum

private lemma map_symmetrizedCountMeasure_eq_pi {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hk₂ : k ≤ n) (hw : IsFeasibleCountDist n k p w) (q : unitInterval) (hq : (q : ℝ) = p)
    {K : Finset (Fin n)} (hK : K.card = k) :
    (symmetrizedCountMeasure n w).map (fun (x : Fin n → ℝ) (j : K) ↦ bernoulliCoord j.1 x) =
      Measure.pi (fun _ : K ↦ Ber((1 : ℝ), 0, q)) := by
  classical
  let Ψ : (Fin n → ℝ) → (K → ℝ) := fun x j ↦ bernoulliCoord j.1 x
  have hΨ : Measurable Ψ := Measurable.of_eval fun j : K ↦ measurable_bernoulliCoord j.1
  rw [pi_bernoulliMeasure_eq_sum_dirac Finset.univ (fun u ↦ Finset.mem_univ u) q]
  ext s hs
  rw [Measure.map_apply hΨ hs, symmetrizedCountMeasure_apply w (hΨ hs)]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul, hq]
  have h_pre : ∀ b : Fin n → Bool,
      (Ψ ⁻¹' s).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (fun i ↦ if b i then (1 : ℝ) else 0) =
        s.indicator 1 (fun j : K ↦ if b j.1 then (1 : ℝ) else 0) := by
    intro b
    have hΨb : Ψ (fun i ↦ if b i then (1 : ℝ) else 0) =
        fun j : K ↦ if b j.1 then (1 : ℝ) else 0 := by ext j; cases hbj : b j.1 <;> simp [Ψ, hbj]
    by_cases hmem : (fun j : K ↦ if b j.1 then (1 : ℝ) else 0) ∈ s
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by simpa [hΨb] using hmem)]; rfl
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (by simpa [hΨb] using hmem)]
  simp_rw [h_pre]
  have h_rew : (∑ b : Fin n → Bool,
        ENNReal.ofReal (w (Finset.univ.filter (fun i ↦ b i)).card /
          (n.choose (Finset.univ.filter (fun i ↦ b i)).card : ℝ)) *
          s.indicator 1 (fun j : K ↦ if b j.1 then (1 : ℝ) else 0)) =
      ∑ b : Fin n → Bool,
        ENNReal.ofReal (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
          s.indicator 1 (fun j : K ↦ if b j.1 then (1 : ℝ) else 0) := rfl
  rw [h_rew, ← Finset.sum_fiberwise_of_maps_to
    (g := fun (b : Fin n → Bool) (j : K) ↦ b j.1) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h_fiber : ∑ b ∈ (Finset.univ : Finset (Fin n → Bool)).filter
        (fun b ↦ (fun j : K ↦ b j.1) = u),
      ENNReal.ofReal (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
        s.indicator 1 (fun j : K ↦ if b j.1 then (1 : ℝ) else 0) =
      (∑ b ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun b ↦ ∀ j : K, b j.1 = u j),
        ENNReal.ofReal (w (boolWeight b) / (n.choose (boolWeight b) : ℝ))) *
        s.indicator 1 (fun j : K ↦ if u j then (1 : ℝ) else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun b _ ↦ b)
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j ↦ congrFun (Finset.mem_filter.mp hb).2 j⟩)
      (fun _ _ _ _ h ↦ h)
      (fun b hb ↦ ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        funext (Finset.mem_filter.mp hb).2⟩, rfl⟩) ?_
    intro b hb
    have hbu : ∀ j : K, b j.1 = u j := congrFun (Finset.mem_filter.mp hb).2
    simp_rw [hbu]
  rw [h_fiber, ← ENNReal.ofReal_sum_of_nonneg
    (fun b _ ↦ div_nonneg (hw.nonneg _) (Nat.cast_nonneg _)),
    sum_bool_pattern_eq_bernoulli_prod hk₂ hw hK u]

/-- Converse uniform-slice reconstruction: when `1 ≤ k` and `k ≤ n`, any feasible count
distribution `w` satisfying `IsFeasibleCountDist n k p w` defines a genuine $k$-tuplewise
independent Bernoulli($p$) law `symmetrizedCountMeasure n w` on `Fin n → ℝ`. -/
theorem isKWiseBernoulli_symmetrizedCountMeasure {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) (hw : IsFeasibleCountDist n k p w) :
    IsKWiseBernoulli n k p bernoulliCoord (symmetrizedCountMeasure n w) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := hw.mem_Icc hk₁ hk₂
  let q : unitInterval := ⟨p, hp⟩
  refine isKWiseBernoulli_of_measureReal (isProbabilityMeasure_symmetrizedCountMeasure hw) ?_
    measurable_bernoulliCoord bernoulliCoord_eq_zero_or_one ?_
  · rw [isTuplewiseIndepFun_iff]
    intro K hK
    exact iIndepFun_of_map_eq_pi (fun j : K ↦ measurable_bernoulliCoord j.1)
      (map_symmetrizedCountMeasure_eq_pi hk₂ hw q rfl hK)
  · intro i
    have hs : MeasurableSet {x : Fin n → ℝ | bernoulliCoord i x = 1} :=
      measurableSet_eq_fun (measurable_bernoulliCoord i) measurable_const
    rw [measureReal_def, symmetrizedCountMeasure_apply w hs]
    have h_ind_one : ∀ b : Fin n → Bool,
        ENNReal.ofReal (w (Finset.univ.filter (fun j ↦ b j)).card /
          (n.choose (Finset.univ.filter (fun j ↦ b j)).card : ℝ)) *
          ({x : Fin n → ℝ | bernoulliCoord i x = 1}).indicator 1
            (fun j ↦ if b j then (1 : ℝ) else 0) =
        ENNReal.ofReal ((w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
          ∏ j ∈ ({i} : Finset (Fin n)), if b j then (1 : ℝ) else 0) := by
      intro b
      change ENNReal.ofReal (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
          ({x : Fin n → ℝ | bernoulliCoord i x = 1}).indicator 1
            (fun j ↦ if b j then (1 : ℝ) else 0) = _
      cases hbi : b i
      · rw [Set.indicator_of_notMem (by simp [hbi])]; simp [hbi]
      · rw [Set.indicator_of_mem (by simp [hbi])]; simp [hbi]
    simp_rw [h_ind_one]
    have h_prod_nn : ∀ b : Fin n → Bool,
        0 ≤ (w (boolWeight b) / (n.choose (boolWeight b) : ℝ)) *
          ∏ j ∈ ({i} : Finset (Fin n)), if b j then (1 : ℝ) else 0 := fun b ↦ by
      refine mul_nonneg (div_nonneg (hw.nonneg _) (Nat.cast_nonneg _)) ?_
      rw [Finset.prod_singleton]; cases b i <;> norm_num
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ h_prod_nn b),
      sum_bool_slice_superset_eq_pow hk₂ hw (T := {i}) (by simpa using hk₁),
      Finset.card_singleton, pow_one, ENNReal.toReal_ofReal hp.1]

/-- For `1 ≤ k` and `k ≤ n`, the extremal all-ones probability `maxAllOnesProb n k p` equals the
supremum of `w n` over all feasible count distributions `IsFeasibleCountDist n k p w`. -/
theorem maxAllOnesProb_eq_sSup_feasibleCountDist {n k : ℕ} {p : ℝ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) :
    maxAllOnesProb n k p = sSup {q : ℝ | ∃ w, IsFeasibleCountDist n k p w ∧ q = w n} := by
  rw [maxAllOnesProb_def]
  congr 1; ext q
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨countDist bernoulliCoord μ, hμ.isFeasibleCountDist_countDist hk₂, ?_⟩
    rw [hμ.countDist_last, setOf_allOnes_bernoulliCoord]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨symmetrizedCountMeasure n w, isKWiseBernoulli_symmetrizedCountMeasure hk₁ hk₂ hw,
      (symmetrizedCountMeasure_allOnes hw).symm⟩

/-- For `1 ≤ k`, `k ≤ n`, and `p ∈ Set.Icc 0 1`, the independent binomial witness gives the lower
bound `p ^ n ≤ maxAllOnesProb n k p`. -/
theorem pow_le_maxAllOnesProb {n k : ℕ} {p : ℝ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p ^ n ≤ maxAllOnesProb n k p := by
  rw [maxAllOnesProb_eq_sSup_feasibleCountDist hk₁ hk₂]
  refine le_csSup ⟨1, fun _ ⟨w, hw, hq⟩ ↦ hq ▸ hw.le_one n⟩
    ⟨_, isFeasibleCountDist_binomial hp, ?_⟩
  simp

end SliceReconstruction

end Papers.arxiv_2609_25595

end
