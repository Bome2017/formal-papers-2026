module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_15974.Defs

/-!
# Spatial Random-Field Mixing and Group-by-Group Serialization

Defines finite-subset spatial $\alpha$-mixing coefficients (`spatialAlphaMixing`), well-separated
sampling designs (`IsWellSeparatedDesign`), group-by-group serialization (`serializedField`), and
the one-dimensional strong-mixing reduction (`arXiv:2610.15974v1`, Proposition 6.1).

## Main declarations

* `Papers.«arxiv-2610.15974».fieldSetSigma`, `Papers.«arxiv-2610.15974».spatialAlphaMixing`
* `Papers.«arxiv-2610.15974».IsWellSeparatedDesign`, `Papers.«arxiv-2610.15974».serializedField`
* `Papers.«arxiv-2610.15974».natProcessAlphaMixing_serializedField_le`
* `Papers.«arxiv-2610.15974».alphaMixing_blockSigma_serializedField_le`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 6
(`\label{eq:spatial_mixing}`, `\label{eq:spatial_gap}`, `\label{eq:serial}`,
`\label{prop:serial}`).

-/

@[expose] public section

open Filter Finset Function MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section SpatialMixing

/-- Sub-$\sigma$-algebra $\sigma(C(x) : x \in A)$ generated on `Ω` by the evaluations of a random
field `C : H → Ω → α` on a finite point set `A : Finset H`. -/
@[instance_reducible]
def fieldSetSigma {Ω H α : Type*} [MeasurableSpace α] (C : H → Ω → α) (A : Finset H) :
    MeasurableSpace Ω := ⨆ x ∈ A, MeasurableSpace.comap (C x) inferInstance

/-- Definitional equality for `Papers.«arxiv-2610.15974».fieldSetSigma`. -/
lemma fieldSetSigma_def {Ω H α : Type*} [MeasurableSpace α] (C : H → Ω → α) (A : Finset H) :
    fieldSetSigma C A = ⨆ x ∈ A, MeasurableSpace.comap (C x) inferInstance := rfl

/-- On the empty point set, `fieldSetSigma C ∅` is `⊥`. -/
@[simp]
theorem fieldSetSigma_empty {Ω H α : Type*} [MeasurableSpace α] (C : H → Ω → α) :
    fieldSetSigma C ∅ = ⊥ := by simp [fieldSetSigma_def]

/-- On a singleton `{x}`, `fieldSetSigma C {x}` is the pullback $\sigma$-algebra of `C x`. -/
@[simp]
theorem fieldSetSigma_singleton {Ω H α : Type*} [MeasurableSpace α] (C : H → Ω → α) (x : H) :
    fieldSetSigma C {x} = MeasurableSpace.comap (C x) inferInstance := by simp [fieldSetSigma_def]

/-- Every field coordinate `C x` with `x ∈ A` is measurable with respect to `fieldSetSigma C A`. -/
lemma measurable_coord_fieldSetSigma {Ω H α : Type*} [MeasurableSpace α]
    {C : H → Ω → α} {A : Finset H} {x : H} (hx : x ∈ A) :
    Measurable[fieldSetSigma C A] (C x) :=
  Measurable.of_comap_le (le_iSup₂
    (f := fun z (_ : z ∈ A) ↦ MeasurableSpace.comap (C z) inferInstance) x hx)

/-- Monotonicity of `fieldSetSigma C` with respect to finite-set inclusion. -/
lemma fieldSetSigma_mono {Ω H α : Type*} [MeasurableSpace α]
    {C : H → Ω → α} {A₁ A₂ : Finset H} (hsub : A₁ ⊆ A₂) :
    fieldSetSigma C A₁ ≤ fieldSetSigma C A₂ :=
  iSup₂_le fun x hx ↦ le_iSup₂_of_le x (hsub hx) le_rfl

/-- If `C x` is measurable on `(Ω, mΩ)` for every `x ∈ A`, then `fieldSetSigma C A ≤ mΩ`. -/
lemma fieldSetSigma_le {Ω H α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {C : H → Ω → α} {A : Finset H} (hC : ∀ x ∈ A, Measurable (C x)) :
    fieldSetSigma C A ≤ mΩ :=
  iSup₂_le fun x hx ↦ (hC x hx).comap_le

/-- Spatial strong ($\alpha$-) mixing coefficient $\alpha^C_N(D)$ of a random field `C : H → Ω → α`
indexed by a pseudometric space `H`: the supremum of
$\alpha(\sigma(C(x) : x \in A), \sigma(C(x) : x \in A'); \mu)$ over all pairs of finite subsets
`A, A' : Finset H` with `A.card + A'.card ≤ N` and `D ≤ dist a a'` for all `a ∈ A` and `a' ∈ A'`. -/
noncomputable def spatialAlphaMixing {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] (C : H → Ω → α) (μ : Measure Ω) (N : ℕ) (D : ℝ) : ℝ :=
  sSup ((fun p : Finset H × Finset H ↦
      alphaMixing (fieldSetSigma C p.1) (fieldSetSigma C p.2) μ) ''
    {p : Finset H × Finset H | p.1.card + p.2.card ≤ N ∧ ∀ a ∈ p.1, ∀ a' ∈ p.2, D ≤ dist a a'})

/-- Definitional equality for `Papers.«arxiv-2610.15974».spatialAlphaMixing`. -/
lemma spatialAlphaMixing_def {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] (C : H → Ω → α) (μ : Measure Ω) :
    spatialAlphaMixing C μ = fun N D ↦
      sSup ((fun p : Finset H × Finset H ↦
          alphaMixing (fieldSetSigma C p.1) (fieldSetSigma C p.2) μ) ''
        {p : Finset H × Finset H |
          p.1.card + p.2.card ≤ N ∧ ∀ a ∈ p.1, ∀ a' ∈ p.2, D ≤ dist a a'}) := rfl

@[simp, grind =]
lemma spatialAlphaMixing_apply {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] (C : H → Ω → α) (μ : Measure Ω) (N : ℕ) (D : ℝ) :
    spatialAlphaMixing C μ N D =
      sSup ((fun p : Finset H × Finset H ↦
          alphaMixing (fieldSetSigma C p.1) (fieldSetSigma C p.2) μ) ''
        {p : Finset H × Finset H |
          p.1.card + p.2.card ≤ N ∧ ∀ a ∈ p.1, ∀ a' ∈ p.2, D ≤ dist a a'}) := rfl

private lemma bddAbove_spatialAlphaMixing_set {Ω H α : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] [MeasurableSpace α] (C : H → Ω → α) (μ : Measure Ω) [IsFiniteMeasure μ]
    (N : ℕ) (D : ℝ) :
    BddAbove ((fun p : Finset H × Finset H ↦
        alphaMixing (fieldSetSigma C p.1) (fieldSetSigma C p.2) μ) ''
      {p : Finset H × Finset H |
        p.1.card + p.2.card ≤ N ∧ ∀ a ∈ p.1, ∀ a' ∈ p.2, D ≤ dist a a'}) := by
  refine ⟨μ.real Set.univ + μ.real Set.univ * μ.real Set.univ, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  refine alphaMixing_le_iff.mpr fun A B _ _ ↦ ?_
  have hAB : μ.real (A ∩ B) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have hmul : μ.real A * μ.real B ≤ μ.real Set.univ * μ.real Set.univ :=
    mul_le_mul (measureReal_mono (Set.subset_univ _)) (measureReal_mono (Set.subset_univ _))
      measureReal_nonneg measureReal_nonneg
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]; linarith

/-- Pointwise upper bound on `alphaMixing (fieldSetSigma C A) (fieldSetSigma C A') μ` by
`spatialAlphaMixing C μ N D` whenever `A.card + A'.card ≤ N` and `A, A'` are `D`-separated. -/
theorem le_spatialAlphaMixing {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] {C : H → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    {A A' : Finset H} {N : ℕ} {D : ℝ}
    (hcard : A.card + A'.card ≤ N) (hsep : ∀ a ∈ A, ∀ a' ∈ A', D ≤ dist a a') :
    alphaMixing (fieldSetSigma C A) (fieldSetSigma C A') μ ≤ spatialAlphaMixing C μ N D :=
  le_csSup (bddAbove_spatialAlphaMixing_set C μ N D) ⟨(A, A'), ⟨hcard, hsep⟩, rfl⟩

/-- Least-upper-bound characterization of `spatialAlphaMixing C μ N D ≤ c` under a finite measure
`μ`. -/
theorem spatialAlphaMixing_le_iff {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] {C : H → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    {N : ℕ} {D c : ℝ} :
    spatialAlphaMixing C μ N D ≤ c ↔
      ∀ A A' : Finset H, A.card + A'.card ≤ N → (∀ a ∈ A, ∀ a' ∈ A', D ≤ dist a a') →
        alphaMixing (fieldSetSigma C A) (fieldSetSigma C A') μ ≤ c := by
  rw [spatialAlphaMixing_apply, csSup_le_iff (bddAbove_spatialAlphaMixing_set C μ N D)
    ⟨_, (∅, ∅), ⟨by simp, by simp⟩, rfl⟩]
  simp only [Set.forall_mem_image, Set.mem_ofPred_eq, Prod.forall, and_imp]

/-- Nonnegativity of `spatialAlphaMixing C μ N D`. -/
theorem spatialAlphaMixing_nonneg {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] (C : H → Ω → α) (μ : Measure Ω) (N : ℕ) (D : ℝ) :
    0 ≤ spatialAlphaMixing C μ N D :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ alphaMixing_nonneg _ _ μ

/-- Universal upper bound `spatialAlphaMixing C μ N D ≤ 1 / 4` for a measurable field on a
probability space. -/
theorem spatialAlphaMixing_le_quarter {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] {C : H → Ω → α} (hC : ∀ z, Measurable (C z))
    {μ : Measure Ω} [IsProbabilityMeasure μ] (N : ℕ) (D : ℝ) :
    spatialAlphaMixing C μ N D ≤ 1 / 4 :=
  spatialAlphaMixing_le_iff.mpr fun _ _ _ _ ↦
    alphaMixing_le_quarter (fieldSetSigma_le fun z _ ↦ hC z)

/-- At cardinality budget `N = 0`, `spatialAlphaMixing C μ 0 D = 0` on a probability space. -/
theorem spatialAlphaMixing_zero_left {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] (C : H → Ω → α) (μ : Measure Ω) [IsProbabilityMeasure μ] (D : ℝ) :
    spatialAlphaMixing C μ 0 D = 0 := by
  refine le_antisymm (spatialAlphaMixing_le_iff.mpr fun A _ hcard _ ↦ ?_)
    (spatialAlphaMixing_nonneg C μ 0 D)
  obtain rfl : A = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [fieldSetSigma_empty, alphaMixing_bot_left]

/-- `spatialAlphaMixing C μ N D` is nondecreasing in the total cardinality budget `N`. -/
theorem spatialAlphaMixing_mono_left {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] {C : H → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (D : ℝ) :
    spatialAlphaMixing C μ N₁ D ≤ spatialAlphaMixing C μ N₂ D :=
  spatialAlphaMixing_le_iff.mpr fun _ _ hcard hsep ↦ le_spatialAlphaMixing (hcard.trans hN) hsep

/-- `spatialAlphaMixing C μ N D` is nonincreasing in the separation threshold `D`. -/
theorem spatialAlphaMixing_anti_right {Ω H α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [MeasurableSpace α] {C : H → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (N : ℕ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    spatialAlphaMixing C μ N D₂ ≤ spatialAlphaMixing C μ N D₁ :=
  spatialAlphaMixing_le_iff.mpr fun _ _ hcard hsep ↦
    le_spatialAlphaMixing hcard fun a ha a' ha' ↦ hD.trans (hsep a ha a' ha')

/-- On a pseudometric space `H`, if the coordinates `(C z)_{z : H}` are mutually independent on a
probability space, then `spatialAlphaMixing C μ N D = 0` for every `N : ℕ` and `0 < D`. -/
theorem spatialAlphaMixing_eq_zero_of_iIndepFun {Ω H α : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] [MeasurableSpace α] {C : H → Ω → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hC : ∀ z, Measurable (C z)) (hindep : iIndepFun C μ) (N : ℕ)
    {D : ℝ} (hD : 0 < D) :
    spatialAlphaMixing C μ N D = 0 := by
  refine le_antisymm (spatialAlphaMixing_le_iff.mpr fun A A' _ hsep ↦ ?_)
    (spatialAlphaMixing_nonneg C μ N D)
  have hdisj : Disjoint (A : Set H) (A' : Set H) :=
    Set.disjoint_left.mpr fun z hzA hzA' ↦
      (hD.trans_le (hsep z (Finset.mem_coe.mp hzA) z (Finset.mem_coe.mp hzA'))).ne' (dist_self z)
  have hind : Indep (fieldSetSigma C A) (fieldSetSigma C A') μ := by
    simpa only [fieldSetSigma_def, Finset.mem_coe] using
      indep_iSup_of_disjoint (fun z ↦ (hC z).comap_le) hindep hdisj
  rw [alphaMixing_eq_zero_iff_indep.mpr hind]

/-- Pairwise coordinate $\sigma$-algebra $\alpha$-mixing is bounded by
`spatialAlphaMixing C μ 2`. -/
lemma alphaMixing_comap_coord_le_spatialAlphaMixing_two {Ω H α : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace H] [MeasurableSpace α]
    (C : H → Ω → α) (μ : Measure Ω) [IsFiniteMeasure μ] (z₁ z₂ : H) :
    alphaMixing (MeasurableSpace.comap (C z₁) inferInstance)
        (MeasurableSpace.comap (C z₂) inferInstance) μ ≤
      spatialAlphaMixing C μ 2 (dist z₁ z₂) := by
  rw [← fieldSetSigma_singleton C z₁, ← fieldSetSigma_singleton C z₂]
  refine le_spatialAlphaMixing (by simp) fun a ha a' ha' ↦ ?_
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp ha']

end SpatialMixing

/-! ### 2. Well-Separated Group Sampling Design and One-Dimensional Serialization -/

section Serialization

/-- A group sampling design `x : Fin K → Fin B → H` of `K` groups of `B` increments is
`D`-well-separated if increments belonging to distinct groups `l ≠ l'` are at distance at least `D`:
$d(x_{l,j}, x_{l',j'}) \ge D$ whenever $l \ne l'$. -/
def IsWellSeparatedDesign {H : Type*} [PseudoMetricSpace H] {K B : ℕ}
    (D : ℝ) (x : Fin K → Fin B → H) : Prop :=
  ∀ l l' : Fin K, l ≠ l' → ∀ j j' : Fin B, D ≤ dist (x l j) (x l' j')

/-- Definitional equality for `Papers.«arxiv-2610.15974».IsWellSeparatedDesign`. -/
lemma isWellSeparatedDesign_def {H : Type*} [PseudoMetricSpace H] {K B : ℕ}
    (D : ℝ) (x : Fin K → Fin B → H) :
    IsWellSeparatedDesign D x =
      (∀ l l' : Fin K, l ≠ l' → ∀ j j' : Fin B, D ≤ dist (x l j) (x l' j')) := rfl

@[simp, grind =]
lemma isWellSeparatedDesign_iff {H : Type*} [PseudoMetricSpace H] {K B : ℕ}
    {D : ℝ} {x : Fin K → Fin B → H} :
    IsWellSeparatedDesign D x ↔
      ∀ l l' : Fin K, l ≠ l' → ∀ j j' : Fin B, D ≤ dist (x l j) (x l' j') := Iff.rfl

/-- Antitonicity of `IsWellSeparatedDesign D x` in the separation threshold `D`. -/
theorem IsWellSeparatedDesign.anti_left {H : Type*} [PseudoMetricSpace H] {K B : ℕ}
    {D₁ D₂ : ℝ} {x : Fin K → Fin B → H} (hD : D₁ ≤ D₂) (hx : IsWellSeparatedDesign D₂ x) :
    IsWellSeparatedDesign D₁ x :=
  fun l l' hne j j' ↦ hD.trans (hx l l' hne j j')

/-- Group-by-group 1-indexed serialization $Y_{lB + j} = C(x_{l, j})$ ($0 \le l < K$,
$1 \le j \le B$) of a real-valued spatial field `C : H → Ω → ℝ` along a group design
`x : Fin K → Fin B → H`, extended by `0` at `i = 0` and for `i > K * B`. -/
def serializedField {Ω H : Type*} (K B : ℕ) (C : H → Ω → ℝ)
    (x : Fin K → Fin B → H) (i : ℕ) (ω : Ω) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ K * B then
    have hB : 0 < B := Nat.pos_of_ne_zero fun hB0 ↦ by simp [hB0] at hi; omega
    C (x ⟨(i - 1) / B, (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩
      ⟨(i - 1) % B, Nat.mod_lt (i - 1) hB⟩) ω
  else 0

/-- Definitional equality for `Papers.«arxiv-2610.15974».serializedField`. -/
lemma serializedField_def {Ω H : Type*} (K B : ℕ) (C : H → Ω → ℝ) (x : Fin K → Fin B → H) :
    serializedField K B C x = fun i ω ↦
      if hi : 1 ≤ i ∧ i ≤ K * B then
        have hB : 0 < B := Nat.pos_of_ne_zero fun hB0 ↦ by simp [hB0] at hi; omega
        C (x ⟨(i - 1) / B, (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩
          ⟨(i - 1) % B, Nat.mod_lt (i - 1) hB⟩) ω
      else 0 := rfl

/-- Evaluation of `serializedField` on the `j`-th increment (`0 ≤ j < B`, 1-indexed as `j.1 + 1`)
of the `l`-th group (`0 ≤ l < K`): `serializedField K B C x (l.1 * B + (j.1 + 1)) ω = C (x l j) ω`.
-/
@[simp]
theorem serializedField_block_index {Ω H : Type*} (K B : ℕ) (C : H → Ω → ℝ)
    (x : Fin K → Fin B → H) (l : Fin K) (j : Fin B) (ω : Ω) :
    serializedField K B C x (l.1 * B + (j.1 + 1)) ω = C (x l j) ω := by
  have hB : 0 < B := Nat.zero_le j.1 |>.trans_lt j.2
  have hi : 1 ≤ l.1 * B + (j.1 + 1) ∧ l.1 * B + (j.1 + 1) ≤ K * B := ⟨by omega,
    (Nat.add_le_add_left j.2 _).trans ((by ring : l.1 * B + B = (l.1 + 1) * B).le.trans
      (Nat.mul_le_mul_right B l.2))⟩
  have hsub : l.1 * B + (j.1 + 1) - 1 = j.1 + B * l.1 := by
    rw [show l.1 * B + (j.1 + 1) - 1 = l.1 * B + j.1 by omega, mul_comm, add_comm]
  have hdiv : (l.1 * B + (j.1 + 1) - 1) / B = l.1 := by
    rw [hsub, Nat.add_mul_div_left j.1 l.1 hB, Nat.div_eq_of_lt j.2, zero_add]
  have hmod : (l.1 * B + (j.1 + 1) - 1) % B = j.1 := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  have hl_eq : (⟨(l.1 * B + (j.1 + 1) - 1) / B,
      (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩ : Fin K) = l := Fin.ext hdiv
  have hj_eq : (⟨(l.1 * B + (j.1 + 1) - 1) % B,
      Nat.mod_lt (l.1 * B + (j.1 + 1) - 1) hB⟩ : Fin B) = j := Fin.ext hmod
  rw [serializedField_def]; change (if h : _ then _ else _) = _
  rw [dite_eq_left_of_eq_true (eq_true hi)]; dsimp only; rw [hl_eq, hj_eq]

private lemma exists_fin_block_index_of_mem_Icc {K B i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ K * B) :
    ∃ (l : Fin K) (j : Fin B), l.1 * B + (j.1 + 1) = i := by
  have hB : 0 < B := Nat.pos_of_ne_zero fun hB0 ↦ by simp [hB0] at hi2; omega
  refine ⟨⟨(i - 1) / B, (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩,
    ⟨(i - 1) % B, Nat.mod_lt (i - 1) hB⟩, ?_⟩
  dsimp only
  have hdm := Nat.div_add_mod (i - 1) B
  have hmul : ((i - 1) / B) * B = B * ((i - 1) / B) := mul_comm _ _
  omega

/-- At index `0`, `serializedField K B C x 0 ω = 0`. -/
@[simp]
theorem serializedField_zero {Ω H : Type*} (K B : ℕ) (C : H → Ω → ℝ)
    (x : Fin K → Fin B → H) (ω : Ω) :
    serializedField K B C x 0 ω = 0 := by rw [serializedField_def]; simp

/-- Beyond the finite horizon `K * B`, `serializedField K B C x i ω = 0`. -/
theorem serializedField_of_gt {Ω H : Type*} (K B : ℕ) (C : H → Ω → ℝ)
    (x : Fin K → Fin B → H) {i : ℕ} (hi : K * B < i) (ω : Ω) :
    serializedField K B C x i ω = 0 := by
  have hnot : ¬ (1 ≤ i ∧ i ≤ K * B) := by omega
  rw [serializedField_def]; simp [hnot]

/-- Measurability of every coordinate of `serializedField K B C x` when every `C z` is measurable.
-/
theorem measurable_serializedField {Ω H : Type*} [MeasurableSpace Ω]
    {K B : ℕ} {C : H → Ω → ℝ} (hC : ∀ z, Measurable (C z))
    (x : Fin K → Fin B → H) (i : ℕ) :
    Measurable (serializedField K B C x i) := by
  by_cases hi : 1 ≤ i ∧ i ≤ K * B
  · obtain ⟨l, j, rfl⟩ := exists_fin_block_index_of_mem_Icc hi.1 hi.2
    rw [show serializedField K B C x (l.1 * B + (j.1 + 1)) = C (x l j) from
      funext (serializedField_block_index K B C x l j)]
    exact hC (x l j)
  · rw [show serializedField K B C x i = fun _ ↦ 0 from funext fun ω ↦ by
      rw [serializedField_def]; simp [hi]]
    exact measurable_const

/-- Exact identification of the `l`-th sequential block average of `serializedField K B C x` with
the `l`-th spatial group average $B^{-1} \sum_{j=1}^B C(x_{l,j})$. -/
theorem seqBlockAvg_serializedField {Ω H : Type*} (K B : ℕ) (C : H → Ω → ℝ)
    (x : Fin K → Fin B → H) (l : Fin K) (ω : Ω) :
    seqBlockAvg B (serializedField K B C x) l.1 ω =
      (B : ℝ)⁻¹ * ∑ j : Fin B, C (x l j) ω := by
  rw [seqBlockAvg_apply]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · have hB_pos : 0 < B := Nat.pos_of_ne_zero hB
    congr 1
    refine Finset.sum_nbij (fun m ↦ (⟨(m - 1) % B, Nat.mod_lt (m - 1) hB_pos⟩ : Fin B))
      (fun _ _ ↦ Finset.mem_univ _) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
      (fun j _ ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, j.2⟩,
        Fin.ext (by dsimp only; rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt j.2])⟩)
      fun m hm ↦ ?_
    · obtain ⟨h1₁, h2₁⟩ := Finset.mem_Icc.mp hm₁
      obtain ⟨h1₂, h2₂⟩ := Finset.mem_Icc.mp hm₂
      have hm1_mod : (m₁ - 1) % B = m₁ - 1 := Nat.mod_eq_of_lt (by omega)
      have hm2_mod : (m₂ - 1) % B = m₂ - 1 := Nat.mod_eq_of_lt (by omega)
      have hval := congrArg Fin.val heq; dsimp only at hval; omega
    · obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      let j : Fin B := ⟨(m - 1) % B, Nat.mod_lt (m - 1) hB_pos⟩
      have hmod : (m - 1) % B = m - 1 := Nat.mod_eq_of_lt (by omega)
      have hmj : m = j.1 + 1 := by dsimp [j]; omega
      conv_lhs => rw [hmj]
      exact serializedField_block_index K B C x l j ω

/-- Finite-horizon representation of the past $\sigma$-algebra of `serializedField`. -/
theorem natPastSigma_serializedField_eq {Ω H : Type*} (K B : ℕ) (C : H → Ω → ℝ)
    (x : Fin K → Fin B → H) (k : ℕ) :
    natPastSigma (serializedField K B C x) k =
      ⨆ i ∈ Finset.Icc 1 k,
        MeasurableSpace.comap (serializedField K B C x i) inferInstance := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦
    (measurable_natPastSigma_of_le _ (Finset.mem_Icc.mp hi).2).comap_le)
  rw [natPastSigma_def]
  refine sSup_le fun _ ⟨i, hik, hm⟩ ↦ ?_
  subst hm
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [show serializedField K B C x 0 = fun _ ↦ (0 : ℝ) from funext (serializedField_zero K B C x)]
    exact (@measurable_const ℝ Ω _ ⊥ 0).comap_le.trans bot_le
  · exact le_iSup₂_of_le i (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi0, hik⟩) le_rfl

/-- Finite-horizon representation of the future $\sigma$-algebra of `serializedField`. -/
theorem natFutureSigma_serializedField_eq {Ω H : Type*} (K B : ℕ) (C : H → Ω → ℝ)
    (x : Fin K → Fin B → H) (t : ℕ) :
    natFutureSigma (serializedField K B C x) t =
      ⨆ i ∈ Finset.Icc t (K * B),
        MeasurableSpace.comap (serializedField K B C x i) inferInstance := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦
    (measurable_natFutureSigma_of_le _ (Finset.mem_Icc.mp hi).1).comap_le)
  rw [natFutureSigma_def]; refine sSup_le fun _ ⟨i, hti, hm⟩ ↦ ?_
  subst hm
  by_cases hi : i ≤ K * B
  · exact le_iSup₂_of_le i (Finset.mem_Icc.mpr ⟨hti, hi⟩) le_rfl
  · rw [show serializedField K B C x i = fun _ ↦ (0 : ℝ) from
      funext (serializedField_of_gt K B C x (not_le.mp hi))]
    exact (@measurable_const ℝ Ω _ ⊥ 0).comap_le.trans bot_le

/-- Finite-horizon characterization of `natProcessAlphaMixing (serializedField K B C x) μ m` for
positive lags `1 ≤ m` on a probability space: the supremum over all `k : ℕ` coincides with the
supremum over `k ∈ Finset.Ico 1 (K * B)`. -/
theorem natProcessAlphaMixing_serializedField_eq_sSup_Ico {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (K B : ℕ) (C : H → Ω → ℝ)
    (x : Fin K → Fin B → H) {m : ℕ} (hm : 1 ≤ m) :
    natProcessAlphaMixing (serializedField K B C x) μ m =
      sSup ((fun k : ℕ ↦ alphaMixing
          (⨆ i ∈ Finset.Icc 1 k,
            MeasurableSpace.comap (serializedField K B C x i) inferInstance)
          (⨆ i ∈ Finset.Icc (k + m) (K * B),
            MeasurableSpace.comap (serializedField K B C x i) inferInstance) μ) ''
        (Finset.Ico 1 (K * B) : Set ℕ)) := by
  let Y := serializedField K B C x
  let f : ℕ → ℝ := fun k ↦ alphaMixing
    (⨆ i ∈ Finset.Icc 1 k, MeasurableSpace.comap (Y i) inferInstance)
    (⨆ i ∈ Finset.Icc (k + m) (K * B), MeasurableSpace.comap (Y i) inferInstance) μ
  have hf_eq : ∀ k : ℕ, alphaMixing (natPastSigma Y k) (natFutureSigma Y (k + m)) μ = f k :=
    fun k ↦ by rw [natPastSigma_serializedField_eq, natFutureSigma_serializedField_eq]
  have hnn : 0 ≤ sSup (f '' (Finset.Ico 1 (K * B) : Set ℕ)) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ alphaMixing_nonneg _ _ μ
  refine le_antisymm (natProcessAlphaMixing_le_iff.mpr fun k ↦ ?_) ?_
  · rw [hf_eq k]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show f 0 = 0 by dsimp only [f]; rw [show Finset.Icc 1 0 = ∅ by simp]; simp]; exact hnn
    · by_cases hk : k < K * B
      · exact le_csSup (((Finset.Ico 1 (K * B)).finite_toSet.image f).bddAbove)
          ⟨k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩), rfl⟩
      · rw [show f k = 0 by
          dsimp only [f]; rw [Finset.Icc_eq_empty_of_lt (by omega : K * B < k + m)]; simp]
        exact hnn
  · rcases (Finset.Ico 1 (K * B)).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.coe_empty, Set.image_empty, Real.sSup_empty]
      exact natProcessAlphaMixing_nonneg Y μ m
    · refine csSup_le (hne.to_set.image f) ?_
      rintro _ ⟨k, _, rfl⟩
      exact (hf_eq k).symm.trans_le (alphaMixing_natPastSigma_natFutureSigma_le Y μ k m)

/-- Nonempty `Finset.sup'` formulation of `natProcessAlphaMixing_serializedField_eq_sSup_Ico` when
`1 < K * B`. -/
theorem natProcessAlphaMixing_serializedField_eq_sup'_Ico {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B : ℕ} (hKB : 1 < K * B)
    (C : H → Ω → ℝ) (x : Fin K → Fin B → H) {m : ℕ} (hm : 1 ≤ m) :
    natProcessAlphaMixing (serializedField K B C x) μ m =
      (Finset.Ico 1 (K * B)).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hKB⟩⟩ (fun k ↦
        alphaMixing
          (⨆ i ∈ Finset.Icc 1 k,
            MeasurableSpace.comap (serializedField K B C x i) inferInstance)
          (⨆ i ∈ Finset.Icc (k + m) (K * B),
            MeasurableSpace.comap (serializedField K B C x i) inferInstance) μ) := by
  rw [natProcessAlphaMixing_serializedField_eq_sSup_Ico K B C x hm]
  set f : ℕ → ℝ := fun k ↦ alphaMixing
    (⨆ i ∈ Finset.Icc 1 k, MeasurableSpace.comap (serializedField K B C x i) inferInstance)
    (⨆ i ∈ Finset.Icc (k + m) (K * B),
      MeasurableSpace.comap (serializedField K B C x i) inferInstance) μ
  have hne : (Finset.Ico 1 (K * B)).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hKB⟩⟩
  refine le_antisymm (csSup_le (hne.to_set.image f) ?_) ((Finset.sup'_le_iff hne f).mpr fun k hk ↦
    le_csSup (((Finset.Ico 1 (K * B)).finite_toSet.image f).bddAbove)
      ⟨k, Finset.mem_coe.mpr hk, rfl⟩)
  rintro _ ⟨k, hk, rfl⟩; exact Finset.le_sup' f (Finset.mem_coe.mp hk)

end Serialization

/-! ### 3. One-Dimensional Mixing Reduction -/

section MixingReduction

/-- **One-dimensional reduction of process mixing coefficients**: for any `D`-well-separated design
`x : Fin K → Fin B → H` with `[NeZero B]` on a probability space,
`natProcessAlphaMixing (serializedField K B C x) μ m ≤ spatialAlphaMixing C μ (K * B) D` for every
lag `m ≥ B`. -/
theorem natProcessAlphaMixing_serializedField_le {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero B] {D : ℝ} {C : H → Ω → ℝ} {x : Fin K → Fin B → H}
    (hx : IsWellSeparatedDesign D x) {m : ℕ} (hm : B ≤ m) :
    natProcessAlphaMixing (serializedField K B C x) μ m ≤ spatialAlphaMixing C μ (K * B) D := by
  classical
  have hm1 : 1 ≤ m := NeZero.one_le.trans hm
  let Y := serializedField K B C x
  refine natProcessAlphaMixing_le_iff.mpr fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [natPastSigma_serializedField_eq, show Finset.Icc 1 0 = ∅ by simp]
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, alphaMixing_bot_left]
    exact spatialAlphaMixing_nonneg C μ (K * B) D
  · by_cases hkm : k + m ≤ K * B
    · let I_past : Finset (Fin K × Fin B) :=
        Finset.univ.filter fun p ↦ p.1.1 * B + (p.2.1 + 1) ≤ k
      let I_fut : Finset (Fin K × Fin B) :=
        Finset.univ.filter fun p ↦ k + m ≤ p.1.1 * B + (p.2.1 + 1)
      let A : Finset H := I_past.image fun p ↦ x p.1 p.2
      let A' : Finset H := I_fut.image fun p ↦ x p.1 p.2
      have hdisj : Disjoint I_past I_fut := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2; omega
      have hcard : A.card + A'.card ≤ K * B :=
        (add_le_add Finset.card_image_le Finset.card_image_le).trans <|
          (Finset.card_union_of_disjoint hdisj).symm.le.trans <|
            (Finset.card_le_univ (I_past ∪ I_fut)).trans_eq (by simp [Fintype.card_fin])
      have hsep : ∀ a ∈ A, ∀ a' ∈ A', D ≤ dist a a' := by
        intro a ha a' ha'
        obtain ⟨⟨l, j⟩, hp1, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨⟨l', j'⟩, hp2, rfl⟩ := Finset.mem_image.mp ha'
        have h1 : l.1 * B + (j.1 + 1) ≤ k := (Finset.mem_filter.mp hp1).2
        have h2 : k + m ≤ l'.1 * B + (j'.1 + 1) := (Finset.mem_filter.mp hp2).2
        exact hx l l' (fun heq ↦ by subst heq; have := j'.2; omega) j j'
      have hpast_le : natPastSigma Y k ≤ fieldSetSigma C A := by
        rw [natPastSigma_serializedField_eq]; refine iSup₂_le fun i hi ↦ ?_
        obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
        obtain ⟨l, j, rfl⟩ :=
          exists_fin_block_index_of_mem_Icc hi1 (hik.trans ((Nat.le_add_right k m).trans hkm))
        have hxA : x l j ∈ A :=
          Finset.mem_image.mpr ⟨(l, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩
        rw [show serializedField K B C x (l.1 * B + (j.1 + 1)) = C (x l j) from
          funext (serializedField_block_index K B C x l j)]
        exact (measurable_coord_fieldSetSigma hxA).comap_le
      have hfut_le : natFutureSigma Y (k + m) ≤ fieldSetSigma C A' := by
        rw [natFutureSigma_serializedField_eq]; refine iSup₂_le fun i hi ↦ ?_
        obtain ⟨hikm, hiKB⟩ := Finset.mem_Icc.mp hi
        obtain ⟨l', j', rfl⟩ := exists_fin_block_index_of_mem_Icc (by omega) hiKB
        have hxA' : x l' j' ∈ A' :=
          Finset.mem_image.mpr ⟨(l', j'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hikm⟩, rfl⟩
        rw [show serializedField K B C x (l'.1 * B + (j'.1 + 1)) = C (x l' j') from
          funext (serializedField_block_index K B C x l' j')]
        exact (measurable_coord_fieldSetSigma hxA').comap_le
      exact (alphaMixing_mono hpast_le hfut_le).trans (le_spatialAlphaMixing hcard hsep)
    · rw [natFutureSigma_serializedField_eq,
        Finset.Icc_eq_empty_of_lt (by omega : K * B < k + m)]
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, alphaMixing_bot_right]
      exact spatialAlphaMixing_nonneg C μ (K * B) D

/-- **Pairwise-group $\sigma$-algebra mixing bound**: for any `D`-well-separated design
`x : Fin K → Fin B → H` and `l ≠ l'`, the strong mixing coefficient between the `l`-th and `l'`-th
block $\sigma$-algebras of `serializedField K B C x` is at most `spatialAlphaMixing C μ (2 * B) D`.
-/
theorem alphaMixing_blockSigma_serializedField_le {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} {D : ℝ} {C : H → Ω → ℝ} {x : Fin K → Fin B → H}
    (hx : IsWellSeparatedDesign D x) {l l' : Fin K} (hne : l ≠ l') :
    alphaMixing (blockSigma B (serializedField K B C x) l.1)
        (blockSigma B (serializedField K B C x) l'.1) μ ≤
      spatialAlphaMixing C μ (2 * B) D := by
  classical
  let A : Finset H := Finset.univ.image (x l)
  let A' : Finset H := Finset.univ.image (x l')
  have hcard : A.card + A'.card ≤ 2 * B := by
    have h1 : A.card ≤ B := Finset.card_image_le.trans_eq (by simp [Fintype.card_fin])
    have h2 : A'.card ≤ B := Finset.card_image_le.trans_eq (by simp [Fintype.card_fin]); omega
  have hsep : ∀ a ∈ A, ∀ a' ∈ A', D ≤ dist a a' := fun a ha a' ha' ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp ha'
    exact hx l l' hne j j'
  have hblock_le : ∀ g : Fin K,
      blockSigma B (serializedField K B C x) g.1 ≤ fieldSetSigma C (Finset.univ.image (x g)) :=
    fun g ↦ by
      rw [blockSigma_def]; refine iSup₂_le fun m hm ↦ ?_
      obtain ⟨hm1, hmB⟩ := Finset.mem_Icc.mp hm
      let j : Fin B := ⟨m - 1, by omega⟩
      have hxg : x g j ∈ Finset.univ.image (x g) := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      rw [show m = j.1 + 1 by dsimp [j]; omega,
        show serializedField K B C x (g.1 * B + (j.1 + 1)) = C (x g j) from
          funext (serializedField_block_index K B C x g j)]
      exact (measurable_coord_fieldSetSigma hxg).comap_le
  exact (alphaMixing_mono (hblock_le l) (hblock_le l')).trans (le_spatialAlphaMixing hcard hsep)

end MixingReduction

end Papers.arxiv_2610_15974
