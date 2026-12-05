module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Jinxia Liang, Yaping Mao,
   Chenxu Yang, and Ayun Zhang, "On the minimum number of monochromatic solutions to the strict
   Schur inequality in 2-colored integer intervals with negative left endpoint",
   arXiv:2604.04553 (v1), https://arxiv.org/abs/2604.04553. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Binomial

/-!
# Definitions for Strict Schur Multiplicity on Integer Intervals

Core definitions and foundational APIs for monochromatic solutions to the strict Schur inequality
system $x_1 \le x_2 \le x_3$ and $x_1 + x_2 < x_3$ on $2$-colored integer intervals $[a, b]$,
following Gang Yang, Jinxia Liang, Yaping Mao, Chenxu Yang, and Ayun Zhang (`arXiv:2604.04553v1`).

## Main declarations

- **Strict Schur predicate and uncolored counts**: `Int.IsStrictSchurTriple`,
  `Int.instDecidableIsStrictSchurTriple`, `Int.setStrictSchurTriples`, `Int.setStrictSchurCount`,
  `Int.strictSchurTriples`, `Int.strictSchurCount`.
- **Color classes, monochromatic counts, and multiplicity**: `Int.colorClass`,
  `Int.monoStrictSchurTriples`, `Int.monoStrictSchurCount`, `Int.strictSchurMultiplicity`.
- **Complement coloring**: `Int.complementColoring`, together with color-class and solution-count
  invariance lemmas.
- **Interval sign decomposition, parameters, objective, and asymptotic constant**:
  `Int.negColorZeroCount`, `Int.posColorZeroCount`, `Int.zeroColorParam`, `Int.monoTriplesPPP`,
  `Int.monoTriplesQQQ`, `Int.monoTriplesQQP`, `Int.monoTriplesQPP`, `Int.countPPP`, `Int.countQQQ`,
  `Int.countQQP`, `Int.countQPP`, `Int.twoBlockColoring`, `Int.IsPosTwoBlockColoring`,
  `Int.reductionObjective`, `Int.strictSchurAsymptoticConst`.

## Source correspondence

- Introduction & Section 2: `Int.IsStrictSchurTriple`,
  `Int.setStrictSchurTriples`, `Int.setStrictSchurCount`, `Int.strictSchurTriples`,
  `Int.strictSchurCount`, `Int.colorClass`, `Int.monoStrictSchurTriples`,
  `Int.monoStrictSchurCount`, `Int.strictSchurMultiplicity`, `Int.strictSchurAsymptoticConst`.
- Section 4: `Int.complementColoring`, `Int.negColorZeroCount`,
  `Int.posColorZeroCount`, `Int.zeroColorParam`, `Int.monoTriplesPPP`, `Int.monoTriplesQQQ`,
  `Int.monoTriplesQQP`, `Int.monoTriplesQPP`, `Int.countPPP`, `Int.countQQQ`, `Int.countQQP`,
  `Int.countQPP`, `Int.twoBlockColoring`, `Int.IsPosTwoBlockColoring`, `Int.reductionObjective`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_04553.Int

@[expose] public section

/-! ### 1. Strict Schur triple predicate -/

/-- A triple `(x₁, x₂, x₃)` of integers satisfies the strict Schur inequality system if
`x₁ ≤ x₂`, `x₂ ≤ x₃`, and `x₁ + x₂ < x₃`. -/
def IsStrictSchurTriple (x₁ x₂ x₃ : ℤ) : Prop :=
  x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₁ + x₂ < x₃

/-- Decidability of `Int.IsStrictSchurTriple`. -/
instance instDecidableIsStrictSchurTriple (x₁ x₂ x₃ : ℤ) :
    Decidable (IsStrictSchurTriple x₁ x₂ x₃) :=
  inferInstanceAs (Decidable (x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₁ + x₂ < x₃))

/-- Definitional unfolding of `Int.IsStrictSchurTriple`. -/
theorem isStrictSchurTriple_def (x₁ x₂ x₃ : ℤ) :
    IsStrictSchurTriple x₁ x₂ x₃ = (x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₁ + x₂ < x₃) := rfl

/-- Characterization of `Int.IsStrictSchurTriple`. -/
@[simp, grind =]
theorem isStrictSchurTriple_iff {x₁ x₂ x₃ : ℤ} :
    IsStrictSchurTriple x₁ x₂ x₃ ↔ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₁ + x₂ < x₃ := Iff.rfl

/-- The zero triple `(0, 0, 0)` does not satisfy the strict Schur inequality. -/
theorem not_isStrictSchurTriple_zero : ¬ IsStrictSchurTriple 0 0 0 := by
  decide

/-! ### 2. Uncolored solution sets and counts -/

/-- The finite set of strict Schur triples with all three coordinates in `X : Finset ℤ`. -/
def setStrictSchurTriples (X : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (X ×ˢ (X ×ˢ X)).filter fun t ↦ IsStrictSchurTriple t.1 t.2.1 t.2.2

/-- The number of strict Schur triples in `X : Finset ℤ`. -/
def setStrictSchurCount (X : Finset ℤ) : ℕ :=
  (setStrictSchurTriples X).card

/-- The finite set of strict Schur triples in the integer interval `[a, b]`. -/
def strictSchurTriples (a b : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  setStrictSchurTriples (Finset.Icc a b)

/-- The number `S(a, b)` of strict Schur triples in the integer interval `[a, b]`. -/
def strictSchurCount (a b : ℤ) : ℕ :=
  (strictSchurTriples a b).card

/-- Definitional unfolding of `Int.setStrictSchurTriples`. -/
theorem setStrictSchurTriples_def (X : Finset ℤ) :
    setStrictSchurTriples X =
      (X ×ˢ (X ×ˢ X)).filter fun t ↦ IsStrictSchurTriple t.1 t.2.1 t.2.2 := rfl

/-- Definitional unfolding of `Int.setStrictSchurCount`. -/
theorem setStrictSchurCount_def (X : Finset ℤ) :
    setStrictSchurCount X = (setStrictSchurTriples X).card := rfl

/-- Definitional unfolding of `Int.strictSchurTriples`. -/
theorem strictSchurTriples_def (a b : ℤ) :
    strictSchurTriples a b = setStrictSchurTriples (Finset.Icc a b) := rfl

/-- Definitional unfolding of `Int.strictSchurCount`. -/
theorem strictSchurCount_def (a b : ℤ) :
    strictSchurCount a b = (strictSchurTriples a b).card := rfl

/-- Membership characterization for `Int.setStrictSchurTriples`. -/
@[simp, grind =]
theorem mem_setStrictSchurTriples {X : Finset ℤ} {t : ℤ × ℤ × ℤ} :
    t ∈ setStrictSchurTriples X ↔
      t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.2.2 ∈ X ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 < t.2.2 := by
  simp [setStrictSchurTriples_def, and_assoc]

/-- Membership characterization for `Int.strictSchurTriples`. -/
@[simp, grind =]
theorem mem_strictSchurTriples {a b : ℤ} {t : ℤ × ℤ × ℤ} :
    t ∈ strictSchurTriples a b ↔
      a ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 ≤ b ∧ t.1 + t.2.1 < t.2.2 := by
  simp only [strictSchurTriples_def, mem_setStrictSchurTriples, Finset.mem_Icc]
  omega

/-- There are no strict Schur triples in the empty set. -/
@[simp]
theorem setStrictSchurTriples_empty : setStrictSchurTriples ∅ = ∅ := by
  simp [setStrictSchurTriples_def]

/-- The strict Schur count of the empty set is `0`. -/
@[simp]
theorem setStrictSchurCount_empty : setStrictSchurCount ∅ = 0 := by
  simp [setStrictSchurCount_def]

/-- Monotonicity of `Int.setStrictSchurTriples` with respect to subset inclusion. -/
theorem setStrictSchurTriples_mono {X Y : Finset ℤ} (hXY : X ⊆ Y) :
    setStrictSchurTriples X ⊆ setStrictSchurTriples Y := by
  intro t ht
  simp only [mem_setStrictSchurTriples] at ht ⊢
  exact ⟨hXY ht.1, hXY ht.2.1, hXY ht.2.2.1, ht.2.2.2⟩

/-- Monotonicity of `Int.setStrictSchurCount` with respect to subset inclusion. -/
theorem setStrictSchurCount_mono {X Y : Finset ℤ} (hXY : X ⊆ Y) :
    setStrictSchurCount X ≤ setStrictSchurCount Y :=
  Finset.card_le_card (setStrictSchurTriples_mono hXY)

/-- Specialization of `Int.setStrictSchurTriples` to an integer interval `Finset.Icc a b`. -/
@[simp]
theorem setStrictSchurTriples_Icc (a b : ℤ) :
    setStrictSchurTriples (Finset.Icc a b) = strictSchurTriples a b := rfl

/-- Specialization of `Int.setStrictSchurCount` to an integer interval `Finset.Icc a b`. -/
@[simp]
theorem setStrictSchurCount_Icc (a b : ℤ) :
    setStrictSchurCount (Finset.Icc a b) = strictSchurCount a b := rfl

/-- When `b < a`, the set of strict Schur triples in `[a, b]` is empty. -/
@[simp]
theorem strictSchurTriples_of_gt {a b : ℤ} (h : b < a) :
    strictSchurTriples a b = ∅ := by
  simp [strictSchurTriples_def, Finset.Icc_eq_empty_of_lt h]

/-- By convention, `strictSchurCount a b = 0` when `b < a`. -/
@[simp]
theorem strictSchurCount_of_gt {a b : ℤ} (h : b < a) :
    strictSchurCount a b = 0 := by
  simp [strictSchurCount_def, h]

/-! ### 3. Color classes and monochromatic solution counts -/

/-- The finset of integers in `[a, b]` receiving color `c : Fin 2` under `Δ`. -/
def colorClass (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) (c : Fin 2) : Finset ℤ :=
  (Finset.univ.filter fun x ↦ Δ x = c).map ⟨Subtype.val, Subtype.val_injective⟩

/-- The finite set of monochromatic strict Schur triples in `[a, b]` under coloring `Δ`. -/
def monoStrictSchurTriples (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.univ :
      Finset (↥(Finset.Icc a b) × ↥(Finset.Icc a b) × ↥(Finset.Icc a b))).filter
    fun t ↦ IsStrictSchurTriple (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ) ∧
      Δ t.1 = Δ t.2.1 ∧ Δ t.2.1 = Δ t.2.2).map
    ⟨fun t ↦ ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)), fun s t h ↦ by
      rcases s with ⟨s₁, s₂, s₃⟩
      rcases t with ⟨t₁, t₂, t₃⟩
      simp only [Prod.mk.injEq, Subtype.coe_inj] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl⟩

/-- The number `s(Δ; a, b)` of monochromatic strict Schur triples in `[a, b]` under `Δ`. -/
def monoStrictSchurCount (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : ℕ :=
  (monoStrictSchurTriples a b Δ).card

/-- Definitional unfolding of `Int.colorClass`. -/
theorem colorClass_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) (c : Fin 2) :
    colorClass a b Δ c =
      (Finset.univ.filter fun x ↦ Δ x = c).map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

/-- Definitional unfolding of `Int.monoStrictSchurTriples`. -/
theorem monoStrictSchurTriples_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    monoStrictSchurTriples a b Δ =
      ((Finset.univ :
          Finset (↥(Finset.Icc a b) × ↥(Finset.Icc a b) × ↥(Finset.Icc a b))).filter
        fun t ↦ IsStrictSchurTriple (t.1 : ℤ) (t.2.1 : ℤ) (t.2.2 : ℤ) ∧
          Δ t.1 = Δ t.2.1 ∧ Δ t.2.1 = Δ t.2.2).map
        ⟨fun t ↦ ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)), fun s t h ↦ by
          rcases s with ⟨s₁, s₂, s₃⟩
          rcases t with ⟨t₁, t₂, t₃⟩
          simp only [Prod.mk.injEq, Subtype.coe_inj] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rfl⟩ := rfl

/-- Definitional unfolding of `Int.monoStrictSchurCount`. -/
theorem monoStrictSchurCount_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    monoStrictSchurCount a b Δ = (monoStrictSchurTriples a b Δ).card := rfl

/-- Membership characterization for `Int.colorClass`. -/
@[simp, grind =]
theorem mem_colorClass {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} {c : Fin 2} {x : ℤ} :
    x ∈ colorClass a b Δ c ↔ ∃ hx : x ∈ Finset.Icc a b, Δ ⟨x, hx⟩ = c := by
  simp only [colorClass_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨y, hy⟩, hΔ, hyx⟩ ↦ by subst hyx; exact ⟨hy, hΔ⟩,
    fun ⟨hx, hΔ⟩ ↦ ⟨⟨x, hx⟩, hΔ, rfl⟩⟩

/-- Every color class lies inside the ambient interval `[a, b]`. -/
theorem colorClass_subset_Icc {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} {c : Fin 2} :
    colorClass a b Δ c ⊆ Finset.Icc a b := by
  intro x hx
  exact (mem_colorClass.mp hx).1

/-- The color-`0` and color-`1` classes of `Δ` are disjoint. -/
theorem disjoint_colorClass_zero_one {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} :
    Disjoint (colorClass a b Δ 0) (colorClass a b Δ 1) := by
  rw [Finset.disjoint_left]
  intro x hx₀ hx₁
  obtain ⟨h, h₀⟩ := mem_colorClass.mp hx₀
  obtain ⟨_, h₁⟩ := mem_colorClass.mp hx₁
  have h01 : (0 : Fin 2) = 1 := h₀.symm.trans h₁
  cases h01

/-- The color-`0` and color-`1` classes partition `[a, b]`. -/
theorem colorClass_zero_union_one {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} :
    colorClass a b Δ 0 ∪ colorClass a b Δ 1 = Finset.Icc a b := by
  ext x
  simp only [Finset.mem_union, mem_colorClass]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    by_cases hΔ : Δ ⟨x, hx⟩ = 0
    · exact Or.inl ⟨hx, hΔ⟩
    · exact Or.inr ⟨hx, by omega⟩

/-- Cardinality of a color class expressed via `Finset.univ.filter`. -/
theorem card_colorClass_eq {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} {c : Fin 2} :
    (colorClass a b Δ c).card = (Finset.univ.filter fun x ↦ Δ x = c).card := by
  rw [colorClass_def, Finset.card_map]

/-- The integer sum of the two color-class sizes on a nonempty interval `[a, b]` is `b - a + 1`. -/
theorem card_colorClass_zero_add_one {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} (hab : a ≤ b) :
    ((colorClass a b Δ 0).card : ℤ) + ((colorClass a b Δ 1).card : ℤ) = b - a + 1 := by
  have hcard :
      (colorClass a b Δ 0).card + (colorClass a b Δ 1).card = (Finset.Icc a b).card := by
    rw [← Finset.card_union_of_disjoint disjoint_colorClass_zero_one, colorClass_zero_union_one]
  have hIcc : ((Finset.Icc a b).card : ℤ) = b + 1 - a :=
    Int.card_Icc_of_le a b (by lia)
  omega

/-- Membership characterization for `Int.monoStrictSchurTriples`. -/
theorem mem_monoStrictSchurTriples {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} {t : ℤ × ℤ × ℤ} :
    t ∈ monoStrictSchurTriples a b Δ ↔
      ∃ h₁ : t.1 ∈ Finset.Icc a b, ∃ h₂ : t.2.1 ∈ Finset.Icc a b,
        ∃ h₃ : t.2.2 ∈ Finset.Icc a b,
          IsStrictSchurTriple t.1 t.2.1 t.2.2 ∧
            Δ ⟨t.1, h₁⟩ = Δ ⟨t.2.1, h₂⟩ ∧ Δ ⟨t.2.1, h₂⟩ = Δ ⟨t.2.2, h₃⟩ := by
  simp only [monoStrictSchurTriples_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ⟨x₃, hx₃⟩⟩, htr, hxy⟩
    rcases Prod.ext_iff.mp hxy with ⟨rfl, hxy'⟩
    rcases Prod.ext_iff.mp hxy' with ⟨rfl, rfl⟩
    exact ⟨hx₁, hx₂, hx₃, htr⟩
  · rintro ⟨h₁, h₂, h₃, htr⟩
    exact ⟨⟨⟨t.1, h₁⟩, ⟨t.2.1, h₂⟩, ⟨t.2.2, h₃⟩⟩, htr, rfl⟩

/-- Every monochromatic strict Schur triple is a strict Schur triple in `[a, b]`. -/
theorem monoStrictSchurTriples_subset_strictSchurTriples {a b : ℤ}
    {Δ : ↥(Finset.Icc a b) → Fin 2} :
    monoStrictSchurTriples a b Δ ⊆ strictSchurTriples a b := by
  intro t ht
  obtain ⟨h₁, h₂, h₃, htr, _⟩ := mem_monoStrictSchurTriples.mp ht
  rw [isStrictSchurTriple_iff] at htr
  rw [Finset.mem_Icc] at h₁ h₃
  exact mem_strictSchurTriples.mpr ⟨h₁.1, htr.1, htr.2.1, h₃.2, htr.2.2⟩

/-- The strict Schur triple sets of color `0` and color `1` are disjoint. -/
theorem disjoint_setStrictSchurTriples_colorClass {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} :
    Disjoint (setStrictSchurTriples (colorClass a b Δ 0))
      (setStrictSchurTriples (colorClass a b Δ 1)) := by
  rw [Finset.disjoint_left]
  intro t ht₀ ht₁
  exact (Finset.disjoint_left.mp disjoint_colorClass_zero_one)
    (mem_setStrictSchurTriples.mp ht₀).1 (mem_setStrictSchurTriples.mp ht₁).1

/-- Monochromatic strict Schur triples split as the union of color-`0` and color-`1` triples. -/
theorem monoStrictSchurTriples_eq_union {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} :
    monoStrictSchurTriples a b Δ =
      setStrictSchurTriples (colorClass a b Δ 0) ∪
        setStrictSchurTriples (colorClass a b Δ 1) := by
  ext t
  simp only [Finset.mem_union, mem_monoStrictSchurTriples, mem_setStrictSchurTriples,
    mem_colorClass, isStrictSchurTriple_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃, htr, h₁₂, h₂₃⟩
    by_cases hc : Δ ⟨t.1, h₁⟩ = 0
    · exact Or.inl
        ⟨⟨h₁, hc⟩, ⟨h₂, h₁₂.symm.trans hc⟩, ⟨h₃, h₂₃.symm.trans (h₁₂.symm.trans hc)⟩, htr⟩
    · have hc1 : Δ ⟨t.1, h₁⟩ = 1 := by omega
      exact Or.inr
        ⟨⟨h₁, hc1⟩, ⟨h₂, h₁₂.symm.trans hc1⟩, ⟨h₃, h₂₃.symm.trans (h₁₂.symm.trans hc1)⟩, htr⟩
  · rintro (⟨⟨h₁, hc₁⟩, ⟨h₂, hc₂⟩, ⟨h₃, hc₃⟩, htr⟩ | ⟨⟨h₁, hc₁⟩, ⟨h₂, hc₂⟩, ⟨h₃, hc₃⟩, htr⟩)
    · exact ⟨h₁, h₂, h₃, htr, hc₁.trans hc₂.symm, hc₂.trans hc₃.symm⟩
    · exact ⟨h₁, h₂, h₃, htr, hc₁.trans hc₂.symm, hc₂.trans hc₃.symm⟩

/-- The monochromatic strict Schur count is the sum of the two uncolored color-class counts. -/
theorem monoStrictSchurCount_eq_add_setStrictSchurCount {a b : ℤ}
    {Δ : ↥(Finset.Icc a b) → Fin 2} :
    monoStrictSchurCount a b Δ =
      setStrictSchurCount (colorClass a b Δ 0) + setStrictSchurCount (colorClass a b Δ 1) := by
  rw [monoStrictSchurCount_def, monoStrictSchurTriples_eq_union,
    Finset.card_union_of_disjoint disjoint_setStrictSchurTriples_colorClass,
    setStrictSchurCount_def, setStrictSchurCount_def]

/-! ### 4. Multiplicity -/

/-- The Ramsey multiplicity `M_k(n)` of strict Schur triples in `2`-colorings of
`[k + 1, k + n]`. -/
def strictSchurMultiplicity (k n : ℤ) : ℕ :=
  (Finset.univ.image (monoStrictSchurCount (k + 1) (k + n))).min'
    (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `Int.strictSchurMultiplicity`. -/
theorem strictSchurMultiplicity_def (k n : ℤ) :
    strictSchurMultiplicity k n =
      (Finset.univ.image (monoStrictSchurCount (k + 1) (k + n))).min'
        (Finset.univ_nonempty.image _) := rfl

/-- The multiplicity `M_k(n)` bounds the monochromatic count of every `2`-coloring from below. -/
theorem strictSchurMultiplicity_le (k n : ℤ) (Δ : ↥(Finset.Icc (k + 1) (k + n)) → Fin 2) :
    strictSchurMultiplicity k n ≤ monoStrictSchurCount (k + 1) (k + n) Δ :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ Δ))

/-- There exists an optimal `2`-coloring attaining the multiplicity `M_k(n)`. -/
theorem exists_monoStrictSchurCount_eq_strictSchurMultiplicity (k n : ℤ) :
    ∃ Δ : ↥(Finset.Icc (k + 1) (k + n)) → Fin 2,
      monoStrictSchurCount (k + 1) (k + n) Δ = strictSchurMultiplicity k n := by
  have hmem :
      strictSchurMultiplicity k n ∈
        Finset.univ.image (monoStrictSchurCount (k + 1) (k + n)) :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨Δ, _, hΔ⟩
  exact ⟨Δ, hΔ⟩

/-- Lower-bound characterization of `Int.strictSchurMultiplicity`. -/
theorem le_strictSchurMultiplicity_iff {k n : ℤ} {m : ℕ} :
    m ≤ strictSchurMultiplicity k n ↔
      ∀ Δ : ↥(Finset.Icc (k + 1) (k + n)) → Fin 2,
        m ≤ monoStrictSchurCount (k + 1) (k + n) Δ := by
  rw [strictSchurMultiplicity_def, Finset.le_min'_iff]
  simp

/-- Exact equality characterization of `Int.strictSchurMultiplicity`. -/
theorem strictSchurMultiplicity_eq_iff {k n : ℤ} {m : ℕ} :
    strictSchurMultiplicity k n = m ↔
      (∃ Δ : ↥(Finset.Icc (k + 1) (k + n)) → Fin 2,
        monoStrictSchurCount (k + 1) (k + n) Δ = m) ∧
      ∀ Δ : ↥(Finset.Icc (k + 1) (k + n)) → Fin 2,
        m ≤ monoStrictSchurCount (k + 1) (k + n) Δ := by
  rw [strictSchurMultiplicity_def, Finset.min'_eq_iff]
  simp

/-- On nonpositive-length intervals (`n ≤ 0`), the multiplicity is `0`. -/
@[simp]
theorem strictSchurMultiplicity_of_nonpos {k n : ℤ} (hn : n ≤ 0) :
    strictSchurMultiplicity k n = 0 := by
  have hle : strictSchurMultiplicity k n ≤
      monoStrictSchurCount (k + 1) (k + n) (fun _ ↦ 0) :=
    strictSchurMultiplicity_le k n (fun _ ↦ 0)
  have hzero : monoStrictSchurCount (k + 1) (k + n) (fun _ ↦ 0) = 0 := by
    rw [monoStrictSchurCount_eq_add_setStrictSchurCount]
    have hsub0 : colorClass (k + 1) (k + n) (fun _ ↦ (0 : Fin 2)) 0 = ∅ := by
      rw [← Finset.subset_empty]
      intro x hx
      have hmem := colorClass_subset_Icc hx
      rw [Finset.Icc_eq_empty_of_lt (by omega)] at hmem
      exact hmem
    have hsub1 : colorClass (k + 1) (k + n) (fun _ ↦ (0 : Fin 2)) 1 = ∅ := by
      rw [← Finset.subset_empty]
      intro x hx
      have hmem := colorClass_subset_Icc hx
      rw [Finset.Icc_eq_empty_of_lt (by omega)] at hmem
      exact hmem
    simp [hsub0, hsub1]
  omega

/-! ### 5. Complement coloring -/

/-- The color-complement coloring `1 - Δ` exchanging colors `0` and `1`. -/
def complementColoring {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    ↥(Finset.Icc a b) → Fin 2 :=
  fun x ↦ 1 - Δ x

/-- Definitional unfolding of `Int.complementColoring`. -/
theorem complementColoring_def {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    complementColoring Δ = fun x ↦ 1 - Δ x := rfl

/-- Pointwise evaluation of `Int.complementColoring`. -/
@[simp, grind =]
theorem complementColoring_apply {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2)
    (x : ↥(Finset.Icc a b)) :
    complementColoring Δ x = 1 - Δ x := rfl

/-- Taking the complement coloring twice recovers the original coloring. -/
@[simp]
theorem complementColoring_complementColoring {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    complementColoring (complementColoring Δ) = Δ := by
  ext x
  simp only [complementColoring_apply]
  have hx : Δ x = 0 ∨ Δ x = 1 := by omega
  rcases hx with h | h <;> simp [h]

/-- Color `0` under the complement coloring is color `1` under the original coloring. -/
@[simp]
theorem colorClass_complementColoring_zero {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    colorClass a b (complementColoring Δ) 0 = colorClass a b Δ 1 := by
  ext x
  simp only [mem_colorClass, complementColoring_apply]
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩
  · omega
  · rw [h]; decide

/-- Color `1` under the complement coloring is color `0` under the original coloring. -/
@[simp]
theorem colorClass_complementColoring_one {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    colorClass a b (complementColoring Δ) 1 = colorClass a b Δ 0 := by
  ext x
  simp only [mem_colorClass, complementColoring_apply]
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩
  · omega
  · rw [h]; decide

/-- Monochromatic strict Schur triples are invariant under taking the complement coloring. -/
@[simp]
theorem monoStrictSchurTriples_complementColoring {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    monoStrictSchurTriples a b (complementColoring Δ) = monoStrictSchurTriples a b Δ := by
  rw [monoStrictSchurTriples_eq_union, monoStrictSchurTriples_eq_union,
    colorClass_complementColoring_zero, colorClass_complementColoring_one, Finset.union_comm]

/-- Monochromatic strict Schur counts are invariant under taking the complement coloring. -/
@[simp]
theorem monoStrictSchurCount_complementColoring {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    monoStrictSchurCount a b (complementColoring Δ) = monoStrictSchurCount a b Δ := by
  rw [monoStrictSchurCount_def, monoStrictSchurCount_def,
    monoStrictSchurTriples_complementColoring]

/-! ### 6. Parameters, four triple types, two-block colorings, objective, and constant -/

/-- The parameter `a`, counting negative integers of color `0` in `[a, b]`. -/
def negColorZeroCount {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) : ℤ :=
  ((Finset.univ.filter fun x : ↥(Finset.Icc a b) ↦ (x : ℤ) < 0 ∧ Δ x = 0).card : ℤ)

/-- The parameter `q`, counting positive integers of color `0` in `[a, b]`. -/
def posColorZeroCount {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) : ℤ :=
  ((Finset.univ.filter fun x : ↥(Finset.Icc a b) ↦ 0 < (x : ℤ) ∧ Δ x = 0).card : ℤ)

/-- The indicator parameter `ε ∈ {0, 1}`, equal to `1` if `0 ∈ [a, b]` has color `0`, else `0`. -/
def zeroColorParam {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) : ℤ :=
  ((Finset.univ.filter fun x : ↥(Finset.Icc a b) ↦ (x : ℤ) = 0 ∧ Δ x = 0).card : ℤ)

/-- Definitional unfolding of `Int.negColorZeroCount`. -/
theorem negColorZeroCount_def {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    negColorZeroCount Δ =
      ((Finset.univ.filter fun x : ↥(Finset.Icc a b) ↦ (x : ℤ) < 0 ∧ Δ x = 0).card : ℤ) := rfl

/-- Definitional unfolding of `Int.posColorZeroCount`. -/
theorem posColorZeroCount_def {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    posColorZeroCount Δ =
      ((Finset.univ.filter fun x : ↥(Finset.Icc a b) ↦ 0 < (x : ℤ) ∧ Δ x = 0).card : ℤ) := rfl

/-- Definitional unfolding of `Int.zeroColorParam`. -/
theorem zeroColorParam_def {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    zeroColorParam Δ =
      ((Finset.univ.filter fun x : ↥(Finset.Icc a b) ↦ (x : ℤ) = 0 ∧ Δ x = 0).card : ℤ) := rfl

/-- When `0 ∈ [a, b]`, `zeroColorParam Δ` equals `1` if `Δ 0 = 0` and `0` otherwise. -/
theorem zeroColorParam_eq_ite {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (Δ : ↥(Finset.Icc a b) → Fin 2) :
    zeroColorParam Δ = if Δ ⟨0, Finset.mem_Icc.mpr ⟨ha, hb⟩⟩ = 0 then 1 else 0 := by
  rw [zeroColorParam_def]
  have hmem : (0 : ℤ) ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨ha, hb⟩
  by_cases h0 : Δ ⟨0, hmem⟩ = 0
  · simp only [h0, ↓reduceIte]
    have hfilt : (Finset.univ.filter fun x : ↥(Finset.Icc a b) ↦ (x : ℤ) = 0 ∧ Δ x = 0) =
        {⟨0, hmem⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, _⟩
        exact Subtype.ext hx
      · rintro rfl
        exact ⟨rfl, h0⟩
    rw [hfilt, Finset.card_singleton, Int.ofNat_one]
  · simp only [h0, ↓reduceIte]
    have hfilt : (Finset.univ.filter fun x : ↥(Finset.Icc a b) ↦ (x : ℤ) = 0 ∧ Δ x = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro x _ ⟨hx, hΔ⟩
      have hx0 : x = ⟨0, hmem⟩ := Subtype.ext hx
      rw [hx0] at hΔ
      exact h0 hΔ
    rw [hfilt, Finset.card_empty, Int.ofNat_zero]

/-- For every interval `[a, b]` and coloring `Δ`, `zeroColorParam Δ ∈ {0, 1}`. -/
theorem zeroColorParam_mem_pair {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    zeroColorParam Δ ∈ ({0, 1} : Finset ℤ) := by
  by_cases h0 : (0 : ℤ) ∈ Finset.Icc a b
  · rw [Finset.mem_Icc] at h0
    rw [zeroColorParam_eq_ite h0.1 h0.2 Δ]
    split_ifs <;> simp
  · have hfilt : (Finset.univ.filter fun x : ↥(Finset.Icc a b) ↦ (x : ℤ) = 0 ∧ Δ x = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro x _ ⟨hx, _⟩
      exact h0 (hx ▸ x.2)
    rw [zeroColorParam_def, hfilt, Finset.card_empty, Int.ofNat_zero]
    simp

/-- `Int.negColorZeroCount` is always nonnegative. -/
theorem negColorZeroCount_nonneg {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    0 ≤ negColorZeroCount Δ :=
  Int.natCast_nonneg _

/-- Expresses `Int.negColorZeroCount` as the cardinality of `colorClass a b Δ 0 ∩ [a, -1]`. -/
theorem negColorZeroCount_eq_card_inter {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    negColorZeroCount Δ = ((colorClass a b Δ 0 ∩ Finset.Icc a (-1)).card : ℤ) := by
  rw [negColorZeroCount_def]
  congr 1
  refine Finset.card_bij (fun x _ ↦ (x : ℤ)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_inter, mem_colorClass]
    have hxIcc := Finset.mem_Icc.mp x.2
    exact ⟨⟨x.2, hx.2⟩, Finset.mem_Icc.mpr ⟨hxIcc.1, by omega⟩⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro y hy
    rw [Finset.mem_inter, mem_colorClass] at hy
    obtain ⟨⟨hyIcc, hΔ⟩, hyneg⟩ := hy
    have hyneg' := (Finset.mem_Icc.mp hyneg).2
    exact ⟨⟨y, hyIcc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show y < 0 by omega, hΔ⟩, rfl⟩

/-- Expresses `Int.posColorZeroCount` as the cardinality of `colorClass a b Δ 0 ∩ [1, b]`. -/
theorem posColorZeroCount_eq_card_inter {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    posColorZeroCount Δ = ((colorClass a b Δ 0 ∩ Finset.Icc 1 b).card : ℤ) := by
  rw [posColorZeroCount_def]
  congr 1
  refine Finset.card_bij (fun x _ ↦ (x : ℤ)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_inter, mem_colorClass]
    have hxIcc := Finset.mem_Icc.mp x.2
    exact ⟨⟨x.2, hx.2⟩, Finset.mem_Icc.mpr ⟨by omega, hxIcc.2⟩⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro y hy
    rw [Finset.mem_inter, mem_colorClass] at hy
    obtain ⟨⟨hyIcc, hΔ⟩, hypos⟩ := hy
    have hypos' := (Finset.mem_Icc.mp hypos).1
    exact ⟨⟨y, hyIcc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < y by omega, hΔ⟩, rfl⟩

/-- Upper bound `negColorZeroCount Δ ≤ t - 1` on `[1 - t, n - t]` for `1 ≤ t ≤ n`. -/
theorem negColorZeroCount_le {t n : ℤ} (ht : 1 ≤ t) (hn : t ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    negColorZeroCount Δ ≤ t - 1 := by
  rw [negColorZeroCount_eq_card_inter]
  have hfilt : (Finset.Icc (1 - t) (n - t)).filter (· < 0) = Finset.Icc (1 - t) (-1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hsub : colorClass (1 - t) (n - t) Δ 0 ∩ Finset.Icc (1 - t) (-1) ⊆
      (Finset.Icc (1 - t) (n - t)).filter (· < 0) := by
    rw [hfilt]
    exact Finset.inter_subset_right
  have hcard : (colorClass (1 - t) (n - t) Δ 0 ∩ Finset.Icc (1 - t) (-1)).card ≤
      ((Finset.Icc (1 - t) (n - t)).filter (· < 0)).card :=
    Finset.card_le_card hsub
  rw [hfilt] at hcard
  have hIcc : ((Finset.Icc (1 - t) (-1)).card : ℤ) = t - 1 := by
    rw [Int.card_Icc_of_le (1 - t) (-1) (by omega)]
    omega
  exact (Int.ofNat_le.mpr hcard).trans_eq hIcc

/-- `Int.posColorZeroCount` is always nonnegative. -/
theorem posColorZeroCount_nonneg {a b : ℤ} (Δ : ↥(Finset.Icc a b) → Fin 2) :
    0 ≤ posColorZeroCount Δ :=
  Int.natCast_nonneg _

/-- Upper bound `posColorZeroCount Δ ≤ n - t` on `[1 - t, n - t]` for `t ≤ n`. -/
theorem posColorZeroCount_le {t n : ℤ} (hn : t ≤ n)
    (Δ : ↥(Finset.Icc (1 - t) (n - t)) → Fin 2) :
    posColorZeroCount Δ ≤ n - t := by
  rw [posColorZeroCount_eq_card_inter]
  have hcard : (colorClass (1 - t) (n - t) Δ 0 ∩ Finset.Icc 1 (n - t)).card ≤
      (Finset.Icc 1 (n - t)).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hIcc : ((Finset.Icc 1 (n - t)).card : ℤ) = n - t := by
    rw [Int.card_Icc_of_le 1 (n - t) (by omega)]
    omega
  exact (Int.ofNat_le.mpr hcard).trans_eq hIcc

/-- Type-`PPP` monochromatic strict Schur triples (`0 < x₁, x₂, x₃`). -/
def monoTriplesPPP (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : Finset (ℤ × ℤ × ℤ) :=
  (monoStrictSchurTriples a b Δ).filter fun t ↦ 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2

/-- Type-`QQQ` monochromatic strict Schur triples (`x₁, x₂, x₃ ≤ 0`). -/
def monoTriplesQQQ (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : Finset (ℤ × ℤ × ℤ) :=
  (monoStrictSchurTriples a b Δ).filter fun t ↦ t.1 ≤ 0 ∧ t.2.1 ≤ 0 ∧ t.2.2 ≤ 0

/-- Type-`QQP` monochromatic strict Schur triples (`x₁, x₂ ≤ 0 < x₃`). -/
def monoTriplesQQP (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : Finset (ℤ × ℤ × ℤ) :=
  (monoStrictSchurTriples a b Δ).filter fun t ↦ t.1 ≤ 0 ∧ t.2.1 ≤ 0 ∧ 0 < t.2.2

/-- Type-`QPP` monochromatic strict Schur triples (`x₁ ≤ 0 < x₂, x₃`). -/
def monoTriplesQPP (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : Finset (ℤ × ℤ × ℤ) :=
  (monoStrictSchurTriples a b Δ).filter fun t ↦ t.1 ≤ 0 ∧ 0 < t.2.1 ∧ 0 < t.2.2

/-- Count `N_PPP` of type-`PPP` monochromatic strict Schur triples. -/
def countPPP (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : ℕ :=
  (monoTriplesPPP a b Δ).card

/-- Count `N_QQQ` of type-`QQQ` monochromatic strict Schur triples. -/
def countQQQ (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : ℕ :=
  (monoTriplesQQQ a b Δ).card

/-- Count `N_QQP` of type-`QQP` monochromatic strict Schur triples. -/
def countQQP (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : ℕ :=
  (monoTriplesQQP a b Δ).card

/-- Count `N_QPP` of type-`QPP` monochromatic strict Schur triples. -/
def countQPP (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : ℕ :=
  (monoTriplesQPP a b Δ).card

/-- Definitional unfolding of `Int.monoTriplesPPP`. -/
theorem monoTriplesPPP_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    monoTriplesPPP a b Δ =
      (monoStrictSchurTriples a b Δ).filter fun t ↦ 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 := rfl

/-- Definitional unfolding of `Int.monoTriplesQQQ`. -/
theorem monoTriplesQQQ_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    monoTriplesQQQ a b Δ =
      (monoStrictSchurTriples a b Δ).filter fun t ↦ t.1 ≤ 0 ∧ t.2.1 ≤ 0 ∧ t.2.2 ≤ 0 := rfl

/-- Definitional unfolding of `Int.monoTriplesQQP`. -/
theorem monoTriplesQQP_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    monoTriplesQQP a b Δ =
      (monoStrictSchurTriples a b Δ).filter fun t ↦ t.1 ≤ 0 ∧ t.2.1 ≤ 0 ∧ 0 < t.2.2 := rfl

/-- Definitional unfolding of `Int.monoTriplesQPP`. -/
theorem monoTriplesQPP_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    monoTriplesQPP a b Δ =
      (monoStrictSchurTriples a b Δ).filter fun t ↦ t.1 ≤ 0 ∧ 0 < t.2.1 ∧ 0 < t.2.2 := rfl

/-- Membership characterization for `Int.monoTriplesPPP`. -/
theorem mem_monoTriplesPPP {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} {t : ℤ × ℤ × ℤ} :
    t ∈ monoTriplesPPP a b Δ ↔
      t ∈ monoStrictSchurTriples a b Δ ∧ 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 := by
  simp [monoTriplesPPP_def]

/-- Membership characterization for `Int.monoTriplesQQQ`. -/
theorem mem_monoTriplesQQQ {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} {t : ℤ × ℤ × ℤ} :
    t ∈ monoTriplesQQQ a b Δ ↔
      t ∈ monoStrictSchurTriples a b Δ ∧ t.1 ≤ 0 ∧ t.2.1 ≤ 0 ∧ t.2.2 ≤ 0 := by
  simp [monoTriplesQQQ_def]

/-- Membership characterization for `Int.monoTriplesQQP`. -/
theorem mem_monoTriplesQQP {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} {t : ℤ × ℤ × ℤ} :
    t ∈ monoTriplesQQP a b Δ ↔
      t ∈ monoStrictSchurTriples a b Δ ∧ t.1 ≤ 0 ∧ t.2.1 ≤ 0 ∧ 0 < t.2.2 := by
  simp [monoTriplesQQP_def]

/-- Membership characterization for `Int.monoTriplesQPP`. -/
theorem mem_monoTriplesQPP {a b : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} {t : ℤ × ℤ × ℤ} :
    t ∈ monoTriplesQPP a b Δ ↔
      t ∈ monoStrictSchurTriples a b Δ ∧ t.1 ≤ 0 ∧ 0 < t.2.1 ∧ 0 < t.2.2 := by
  simp [monoTriplesQPP_def]

/-- Definitional unfolding of `Int.countPPP`. -/
theorem countPPP_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    countPPP a b Δ = (monoTriplesPPP a b Δ).card := rfl

/-- Definitional unfolding of `Int.countQQQ`. -/
theorem countQQQ_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    countQQQ a b Δ = (monoTriplesQQQ a b Δ).card := rfl

/-- Definitional unfolding of `Int.countQQP`. -/
theorem countQQP_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    countQQP a b Δ = (monoTriplesQQP a b Δ).card := rfl

/-- Definitional unfolding of `Int.countQPP`. -/
theorem countQPP_def (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    countQPP a b Δ = (monoTriplesQPP a b Δ).card := rfl

/-- Decomposition of the monochromatic strict Schur count into the four sign types. -/
theorem monoStrictSchurCount_eq_add_four_types (a b : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    monoStrictSchurCount a b Δ =
      countPPP a b Δ + countQQQ a b Δ + countQQP a b Δ + countQPP a b Δ := by
  have hd₁ : Disjoint (monoTriplesPPP a b Δ) (monoTriplesQQQ a b Δ) := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [mem_monoTriplesPPP] at ht₁
    rw [mem_monoTriplesQQQ] at ht₂
    omega
  have hd₂ : Disjoint (monoTriplesPPP a b Δ ∪ monoTriplesQQQ a b Δ) (monoTriplesQQP a b Δ) := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_union, mem_monoTriplesPPP, mem_monoTriplesQQQ] at ht₁
    rw [mem_monoTriplesQQP] at ht₂
    rcases ht₁ with ht₁ | ht₁ <;> omega
  have hd₃ :
      Disjoint (monoTriplesPPP a b Δ ∪ monoTriplesQQQ a b Δ ∪ monoTriplesQQP a b Δ)
        (monoTriplesQPP a b Δ) := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_union, Finset.mem_union, mem_monoTriplesPPP, mem_monoTriplesQQQ,
      mem_monoTriplesQQP] at ht₁
    rw [mem_monoTriplesQPP] at ht₂
    rcases ht₁ with (ht₁ | ht₁) | ht₁ <;> omega
  have hunion :
      monoStrictSchurTriples a b Δ =
        monoTriplesPPP a b Δ ∪ monoTriplesQQQ a b Δ ∪ monoTriplesQQP a b Δ ∪
          monoTriplesQPP a b Δ := by
    ext t
    simp only [Finset.mem_union, mem_monoTriplesPPP, mem_monoTriplesQQQ, mem_monoTriplesQQP,
      mem_monoTriplesQPP]
    constructor
    · intro ht
      have htri := mem_strictSchurTriples.mp (monoStrictSchurTriples_subset_strictSchurTriples ht)
      by_cases h1 : 0 < t.1
      · exact Or.inl (Or.inl (Or.inl ⟨ht, h1, by omega, by omega⟩))
      · by_cases h2 : 0 < t.2.1
        · exact Or.inr ⟨ht, by omega, h2, by omega⟩
        · by_cases h3 : 0 < t.2.2
          · exact Or.inl (Or.inr ⟨ht, by omega, by omega, h3⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨ht, by omega, by omega, by omega⟩))
    · rintro (((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
  rw [monoStrictSchurCount_def, hunion, Finset.card_union_of_disjoint hd₃,
    Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁,
    countPPP_def, countQQQ_def, countQQP_def, countQPP_def]

/-- The two-block `2`-coloring of `[a, b]` assigning `0` to `x ≤ cut` and `1` to `cut < x`. -/
def twoBlockColoring (a b cut : ℤ) : ↥(Finset.Icc a b) → Fin 2 :=
  fun x ↦ if (x : ℤ) ≤ cut then 0 else 1

/-- Definitional unfolding of `Int.twoBlockColoring`. -/
theorem twoBlockColoring_def (a b cut : ℤ) :
    twoBlockColoring a b cut = fun x : ↥(Finset.Icc a b) ↦ if (x : ℤ) ≤ cut then 0 else 1 := rfl

/-- Pointwise evaluation of `Int.twoBlockColoring`. -/
@[simp, grind =]
theorem twoBlockColoring_apply (a b cut : ℤ) (x : ↥(Finset.Icc a b)) :
    twoBlockColoring a b cut x = if (x : ℤ) ≤ cut then 0 else 1 := rfl

/-- The color-`0` class of `Int.twoBlockColoring a b cut` is `Finset.Icc a (min b cut)`. -/
theorem colorClass_twoBlockColoring_zero (a b cut : ℤ) :
    colorClass a b (twoBlockColoring a b cut) 0 = Finset.Icc a (min b cut) := by
  ext x
  simp only [mem_colorClass, twoBlockColoring_apply, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hax, hxb⟩, h0⟩
    split_ifs at h0 with hxc
    · exact ⟨hax, le_min hxb hxc⟩
    · cases h0
  · rintro ⟨hax, hxmin⟩
    have hxb : x ≤ b := hxmin.trans (min_le_left b cut)
    have hxc : x ≤ cut := hxmin.trans (min_le_right b cut)
    exact ⟨⟨hax, hxb⟩, by simp [hxc]⟩

/-- The color-`1` class of `Int.twoBlockColoring a b cut` is `Finset.Icc (max a (cut + 1)) b`. -/
theorem colorClass_twoBlockColoring_one (a b cut : ℤ) :
    colorClass a b (twoBlockColoring a b cut) 1 = Finset.Icc (max a (cut + 1)) b := by
  ext x
  simp only [mem_colorClass, twoBlockColoring_apply, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hax, hxb⟩, h1⟩
    split_ifs at h1 with hxc
    · cases h1
    · exact ⟨max_le hax (by omega), hxb⟩
  · rintro ⟨hmax, hxb⟩
    have hax : a ≤ x := (le_max_left a (cut + 1)).trans hmax
    have hcx : cut + 1 ≤ x := (le_max_right a (cut + 1)).trans hmax
    exact ⟨⟨hax, hxb⟩, by simp [show ¬ x ≤ cut by omega]⟩

/-- Predicate asserting that `Δ` restricts on positive elements to the two-block coloring
`[1, q]` in color `0` and `[q + 1, ...]` in color `1`. -/
def IsPosTwoBlockColoring {a b : ℤ} (q : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) : Prop :=
  ∀ x : ↥(Finset.Icc a b), 0 < (x : ℤ) → Δ x = if (x : ℤ) ≤ q then 0 else 1

/-- Definitional unfolding of `Int.IsPosTwoBlockColoring`. -/
theorem isPosTwoBlockColoring_def {a b : ℤ} (q : ℤ) (Δ : ↥(Finset.Icc a b) → Fin 2) :
    IsPosTwoBlockColoring q Δ =
      (∀ x : ↥(Finset.Icc a b), 0 < (x : ℤ) → Δ x = if (x : ℤ) ≤ q then 0 else 1) := rfl

/-- Characterization of `Int.IsPosTwoBlockColoring`. -/
@[simp, grind =]
theorem isPosTwoBlockColoring_iff {a b : ℤ} {q : ℤ} {Δ : ↥(Finset.Icc a b) → Fin 2} :
    IsPosTwoBlockColoring q Δ ↔
      ∀ x : ↥(Finset.Icc a b), 0 < (x : ℤ) → Δ x = if (x : ℤ) ≤ q then 0 else 1 := Iff.rfl

/-- The exact reduction objective `G_{t,N,a,ε}(q)` for `n ≥ t + 1`, `N = n - t`. -/
def reductionObjective (t N a ε q : ℤ) : ℤ :=
  (strictSchurCount 1 q : ℤ) + (strictSchurCount (q + 1) N : ℤ) +
    Ring.choose (a + ε + 1) 2 * q +
    Ring.choose (t - a - ε + 1) 2 * (N - q) +
    a * Ring.choose (q + 1) 2 +
    (t - 1 - a) * Ring.choose (N - q + 1) 2 +
    ε * Ring.choose q 2 +
    (1 - ε) * Ring.choose (N - q) 2 +
    Ring.choose (a + ε + 2) 3 +
    Ring.choose (t - a - ε + 2) 3 - 1

/-- Definitional unfolding of `Int.reductionObjective`. -/
theorem reductionObjective_def (t N a ε q : ℤ) :
    reductionObjective t N a ε q =
      (strictSchurCount 1 q : ℤ) + (strictSchurCount (q + 1) N : ℤ) +
        Ring.choose (a + ε + 1) 2 * q +
        Ring.choose (t - a - ε + 1) 2 * (N - q) +
        a * Ring.choose (q + 1) 2 +
        (t - 1 - a) * Ring.choose (N - q + 1) 2 +
        ε * Ring.choose q 2 +
        (1 - ε) * Ring.choose (N - q) 2 +
        Ring.choose (a + ε + 2) 3 +
        Ring.choose (t - a - ε + 2) 3 - 1 := rfl

/-- The cubic asymptotic constant `C = 1 / (12 * (1 + 2 * √2)^2)`. -/
noncomputable def strictSchurAsymptoticConst : ℝ :=
  1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2)

/-- Definitional unfolding of `Int.strictSchurAsymptoticConst`. -/
theorem strictSchurAsymptoticConst_def :
    strictSchurAsymptoticConst = 1 / (12 * (1 + 2 * Real.sqrt 2) ^ 2) := rfl

/-- The cubic asymptotic constant `Int.strictSchurAsymptoticConst` is strictly positive. -/
theorem strictSchurAsymptoticConst_pos : 0 < strictSchurAsymptoticConst := by
  rw [strictSchurAsymptoticConst_def]
  positivity

/-! ### 7. Small-value sanity checks -/

/-- Benchmark check: there are `3` strict Schur triples in `[1, 4]`, namely
`(1, 1, 3)`, `(1, 1, 4)`, and `(1, 2, 4)`. -/
theorem strictSchurCount_one_four : strictSchurCount 1 4 = 3 := by
  decide

/-- Benchmark check: `M_{-2}(2) = 1` on the interval `[-1, 0]`. -/
theorem strictSchurMultiplicity_neg_two_two : strictSchurMultiplicity (-2) 2 = 1 := by
  rw [strictSchurMultiplicity_eq_iff]
  constructor
  · refine ⟨fun x ↦ if (x : ℤ) = -1 then 0 else 1, ?_⟩
    decide
  · intro Δ
    have hmem : (-1 : ℤ) ∈ Finset.Icc (-2 + 1 : ℤ) (-2 + 2) := by decide
    have htri : ((-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) ∈
        monoStrictSchurTriples (-2 + 1) (-2 + 2) Δ := by
      rw [mem_monoStrictSchurTriples]
      exact ⟨hmem, hmem, hmem, by decide, rfl, rfl⟩
    rw [monoStrictSchurCount_def]
    exact Finset.card_pos.mpr ⟨_, htri⟩

end

end Papers.arxiv_2604_04553.Int
