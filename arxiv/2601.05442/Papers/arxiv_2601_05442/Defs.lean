module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Elvin, Alexis Gonzales, Alejandro
   Rodriguez, Israel Wilbur, "Bounds on Arithmetic Rainbow Ramsey Multiplicities",
   arXiv:2601.05442, https://arxiv.org/abs/2601.05442. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup

/-!
# Definitions for Arithmetic Rainbow Ramsey Multiplicities (`arXiv:2601.05442`)

This module formalizes the core definitions from Section 1 and Section 3 of
*Bounds on Arithmetic Rainbow Ramsey Multiplicities* (`arXiv:2601.05442v1`):

* `ThreeTermEq`: a 3-term linear equation $a x + b y = c z$ with positive integer coefficients
  $a, b, c > 0$ (`arXiv_rainbow_ramsey.tex:235`), together with the special equations
  `apEq` ($x + y = 2z$, corresponding to 3-term arithmetic progressions),
  `schurEq` ($x + y = z$, Schur triples), and `unitCoeffEq c hc` ($x + y = c z$).
* `IsRColoring`: a surjective coloring $f : X \to \mathrm{Fin}\, r$
  (`arXiv_rainbow_ramsey.tex:236`).
* `IsRainbowTriple` and `IsMonochromaticTriple`: rainbow and monochromatic triples under a coloring
  (`arXiv_rainbow_ramsey.tex:237-247`).
* `solutionsIcc`, `rainbowSolutionsIcc`, `monochromaticSolutionsIcc`, `rbIccOf`, `monoPropIccOf`,
  `rbIcc`, `rbSurjIcc`: solution sets and rainbow/monochromatic proportions over
  $[n] = \{1, \dots, n\}$ (`arXiv_rainbow_ramsey.tex:244-250`).
* `solutionsZMod`, `rainbowSolutionsZMod`, `monochromaticSolutionsZMod`, `rbZModOf`,
  `monoPropZModOf`, `rbZMod`, `rbSurjZMod`, `minMonoPropZMod`, `minMonoPropSurjZMod`:
  solution sets and rainbow/monochromatic proportions over $\mathbb{Z}_n$
  (`arXiv_rainbow_ramsey.tex:244-250, 488-498`).
* `IsBigOmega`, `IsThreeRainbowUncommonIcc`, `IsThreeRainbowUncommonZMod`, `IsThreeUncommonZMod`:
  asymptotic notation and rainbow-uncommon / uncommon predicates
  (`arXiv_rainbow_ramsey.tex:252-270, 302-304, 483-489`).

## Main declarations

* `Papers.arxiv_2601_05442.ThreeTermEq`
* `Papers.arxiv_2601_05442.apEq`
* `Papers.arxiv_2601_05442.schurEq`
* `Papers.arxiv_2601_05442.unitCoeffEq`
* `Papers.arxiv_2601_05442.IsRColoring`
* `Papers.arxiv_2601_05442.IsRainbowTriple`
* `Papers.arxiv_2601_05442.IsMonochromaticTriple`
* `Papers.arxiv_2601_05442.solutionsIcc`
* `Papers.arxiv_2601_05442.rainbowSolutionsIcc`
* `Papers.arxiv_2601_05442.monochromaticSolutionsIcc`
* `Papers.arxiv_2601_05442.rbIccOf`
* `Papers.arxiv_2601_05442.rbIcc`
* `Papers.arxiv_2601_05442.rbSurjIcc`
* `Papers.arxiv_2601_05442.solutionsZMod`
* `Papers.arxiv_2601_05442.rainbowSolutionsZMod`
* `Papers.arxiv_2601_05442.monochromaticSolutionsZMod`
* `Papers.arxiv_2601_05442.rbZModOf`
* `Papers.arxiv_2601_05442.monoPropZModOf`
* `Papers.arxiv_2601_05442.rbZMod`
* `Papers.arxiv_2601_05442.rbSurjZMod`
* `Papers.arxiv_2601_05442.minMonoPropZMod`
* `Papers.arxiv_2601_05442.minMonoPropSurjZMod`
* `Papers.arxiv_2601_05442.IsThreeRainbowUncommonIcc`
* `Papers.arxiv_2601_05442.IsThreeRainbowUncommonZMod`
* `Papers.arxiv_2601_05442.IsThreeUncommonZMod`
-/

public section

namespace Papers.arxiv_2601_05442

open Finset Filter Asymptotics

/-! ### 3-Term Equations -/

/-- A 3-term linear equation $a x + b y = c z$ where $a, b, c$ are positive integers
(`arXiv_rainbow_ramsey.tex:235`). -/
@[ext]
structure ThreeTermEq where
  /-- Coefficient $a$ of $x$ in $a x + b y = c z$. -/
  a : ℕ
  /-- Coefficient $b$ of $y$ in $a x + b y = c z$. -/
  b : ℕ
  /-- Coefficient $c$ of $z$ in $a x + b y = c z$. -/
  c : ℕ
  /-- Positivity hypothesis $0 < a$. -/
  ha : 0 < a
  /-- Positivity hypothesis $0 < b$. -/
  hb : 0 < b
  /-- Positivity hypothesis $0 < c$. -/
  hc : 0 < c
deriving DecidableEq

/-- The 3-term equation $x + y = c z$ for a positive integer $c$
(`arXiv_rainbow_ramsey.tex:313`). -/
def unitCoeffEq (c : ℕ) (hc : 0 < c) : ThreeTermEq where
  a := 1
  b := 1
  c := c
  ha := Nat.zero_lt_one
  hb := Nat.zero_lt_one
  hc := hc

@[simp] theorem unitCoeffEq_a (c : ℕ) (hc : 0 < c) : (unitCoeffEq c hc).a = 1 := by rfl
@[simp] theorem unitCoeffEq_b (c : ℕ) (hc : 0 < c) : (unitCoeffEq c hc).b = 1 := by rfl
@[simp] theorem unitCoeffEq_c (c : ℕ) (hc : 0 < c) : (unitCoeffEq c hc).c = c := by rfl

/-- The 3-term equation $x + y = 2z$ characterizing 3-term arithmetic progressions
(`arXiv_rainbow_ramsey.tex:278-288`). -/
def apEq : ThreeTermEq := unitCoeffEq 2 Nat.zero_lt_two

@[simp] theorem apEq_a : apEq.a = 1 := by rfl
@[simp] theorem apEq_b : apEq.b = 1 := by rfl
@[simp] theorem apEq_c : apEq.c = 2 := by rfl
theorem unitCoeffEq_two : unitCoeffEq 2 Nat.zero_lt_two = apEq := by rfl

/-- The Schur equation $x + y = z$ (`arXiv_rainbow_ramsey.tex:207, 302, 488`). -/
def schurEq : ThreeTermEq := unitCoeffEq 1 Nat.zero_lt_one

@[simp] theorem schurEq_a : schurEq.a = 1 := by rfl
@[simp] theorem schurEq_b : schurEq.b = 1 := by rfl
@[simp] theorem schurEq_c : schurEq.c = 1 := by rfl
theorem unitCoeffEq_one : unitCoeffEq 1 Nat.zero_lt_one = schurEq := by rfl

/-- The condition $\gcd(a, b, c) = 1$ that a 3-term equation $a x + b y = c z$ is fully reduced
(`arXiv_rainbow_ramsey.tex:365, 386`). -/
def ThreeTermEq.IsReduced (E : ThreeTermEq) : Prop :=
  Nat.gcd (Nat.gcd E.a E.b) E.c = 1

theorem ThreeTermEq.isReduced_def (E : ThreeTermEq) :
    E.IsReduced ↔ Nat.gcd (Nat.gcd E.a E.b) E.c = 1 := Iff.rfl

@[simp] theorem isReduced_unitCoeffEq (c : ℕ) (hc : 0 < c) : (unitCoeffEq c hc).IsReduced := by
  simp [ThreeTermEq.IsReduced]

@[simp] theorem isReduced_apEq : apEq.IsReduced := isReduced_unitCoeffEq 2 Nat.zero_lt_two
@[simp] theorem isReduced_schurEq : schurEq.IsReduced := isReduced_unitCoeffEq 1 Nat.zero_lt_one

/-! ### Colorings, Rainbow Triples, and Monochromatic Triples -/

/-- An $r$-coloring of a set $X$ is a surjective function $f : X \to [r]$
(`arXiv_rainbow_ramsey.tex:236`). -/
def IsRColoring {X : Type*} {r : ℕ} (f : X → Fin r) : Prop := Function.Surjective f

@[simp] theorem isRColoring_iff {X : Type*} {r : ℕ} (f : X → Fin r) :
    IsRColoring f ↔ Function.Surjective f := Iff.rfl

/-- A triple $(x, y, z)$ is rainbow under $f$ if $f(x) \neq f(y)$, $f(x) \neq f(z)$,
and $f(y) \neq f(z)$ (`arXiv_rainbow_ramsey.tex:237-239`). -/
def IsRainbowTriple {X α : Type*} (f : X → α) (t : X × X × X) : Prop :=
  f t.1 ≠ f t.2.1 ∧ f t.1 ≠ f t.2.2 ∧ f t.2.1 ≠ f t.2.2

@[simp] theorem isRainbowTriple_iff {X α : Type*} (f : X → α) (t : X × X × X) :
    IsRainbowTriple f t ↔ f t.1 ≠ f t.2.1 ∧ f t.1 ≠ f t.2.2 ∧ f t.2.1 ≠ f t.2.2 := Iff.rfl

instance instDecidableIsRainbowTriple {X α : Type*} [DecidableEq α]
    (f : X → α) (t : X × X × X) : Decidable (IsRainbowTriple f t) :=
  inferInstanceAs (Decidable (f t.1 ≠ f t.2.1 ∧ f t.1 ≠ f t.2.2 ∧ f t.2.1 ≠ f t.2.2))

/-- A triple $(x, y, z)$ is monochromatic under $f$ if $f(x) = f(y) = f(z)$
(`arXiv_rainbow_ramsey.tex:246-247`). -/
def IsMonochromaticTriple {X α : Type*} (f : X → α) (t : X × X × X) : Prop :=
  f t.1 = f t.2.1 ∧ f t.2.1 = f t.2.2

@[simp] theorem isMonochromaticTriple_iff {X α : Type*} (f : X → α) (t : X × X × X) :
    IsMonochromaticTriple f t ↔ f t.1 = f t.2.1 ∧ f t.2.1 = f t.2.2 := Iff.rfl

instance instDecidableIsMonochromaticTriple {X α : Type*} [DecidableEq α]
    (f : X → α) (t : X × X × X) : Decidable (IsMonochromaticTriple f t) :=
  inferInstanceAs (Decidable (f t.1 = f t.2.1 ∧ f t.2.1 = f t.2.2))

theorem not_isRainbowTriple_of_isMonochromaticTriple {X α : Type*}
    (f : X → α) (t : X × X × X) (hm : IsMonochromaticTriple f t) :
    ¬ IsRainbowTriple f t := by
  intro hr
  exact hr.1 hm.1

/-- Any coloring $f : X \to \mathrm{Fin}\, 3$ that admits a rainbow triple is surjective. -/
theorem isRColoring_of_isRainbowTriple_fin_three {X : Type*}
    {f : X → Fin 3} {t : X × X × X} (hr : IsRainbowTriple f t) :
    IsRColoring f := by
  intro c
  rcases hr with ⟨h12, h13, h23⟩
  have h12' : (f t.1).1 ≠ (f t.2.1).1 := fun h => h12 (Fin.ext h)
  have h13' : (f t.1).1 ≠ (f t.2.2).1 := fun h => h13 (Fin.ext h)
  have h23' : (f t.2.1).1 ≠ (f t.2.2).1 := fun h => h23 (Fin.ext h)
  have hmem : c.1 = (f t.1).1 ∨ c.1 = (f t.2.1).1 ∨ c.1 = (f t.2.2).1 := by
    have := c.2; have := (f t.1).2; have := (f t.2.1).2; have := (f t.2.2).2; omega
  rcases hmem with h | h | h
  · exact ⟨t.1, Fin.ext h.symm⟩
  · exact ⟨t.2.1, Fin.ext h.symm⟩
  · exact ⟨t.2.2, Fin.ext h.symm⟩

/-! ### Solutions and Rainbow / Monochromatic Proportions over $[n] = \{1, \dots, n\}$ -/

/-- The set of solutions $T_{[n]}(E) = \{(x, y, z) \in [n]^3 : a x + b y = c z\}$
over $[n] = \{1, \dots, n\}$ (`arXiv_rainbow_ramsey.tex:244`). -/
def solutionsIcc (E : ThreeTermEq) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ (Icc 1 n ×ˢ Icc 1 n)).filter
    (fun t => E.a * t.1 + E.b * t.2.1 = E.c * t.2.2)

theorem solutionsIcc_def (E : ThreeTermEq) (n : ℕ) :
    solutionsIcc E n =
      (Icc 1 n ×ˢ (Icc 1 n ×ˢ Icc 1 n)).filter
        (fun t => E.a * t.1 + E.b * t.2.1 = E.c * t.2.2) := by rfl

@[simp]
theorem mem_solutionsIcc {E : ThreeTermEq} {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ solutionsIcc E n ↔
      (1 ≤ t.1 ∧ t.1 ≤ n) ∧ (1 ≤ t.2.1 ∧ t.2.1 ≤ n) ∧ (1 ≤ t.2.2 ∧ t.2.2 ≤ n) ∧
        E.a * t.1 + E.b * t.2.1 = E.c * t.2.2 := by
  simp only [solutionsIcc, mem_filter, mem_product, mem_Icc, and_assoc]

/-- The set of rainbow solutions $\mathrm{Rb}_{f, [n]}(E)$ over $[n]$ under a coloring $f$
(`arXiv_rainbow_ramsey.tex:245`). -/
def rainbowSolutionsIcc (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α]
    (f : ℕ → α) : Finset (ℕ × ℕ × ℕ) :=
  (solutionsIcc E n).filter (IsRainbowTriple f)

theorem rainbowSolutionsIcc_def (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α]
    (f : ℕ → α) :
    rainbowSolutionsIcc E n f = (solutionsIcc E n).filter (IsRainbowTriple f) := by rfl

@[simp]
theorem mem_rainbowSolutionsIcc {E : ThreeTermEq} {n : ℕ} {α : Type*} [DecidableEq α]
    {f : ℕ → α} {t : ℕ × ℕ × ℕ} :
    t ∈ rainbowSolutionsIcc E n f ↔ t ∈ solutionsIcc E n ∧ IsRainbowTriple f t :=
  mem_filter

theorem rainbowSolutionsIcc_subset (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α]
    (f : ℕ → α) :
    rainbowSolutionsIcc E n f ⊆ solutionsIcc E n :=
  filter_subset _ _

/-- The set of monochromatic solutions $\mathrm{M}_{f, [n]}(E)$ over $[n]$ under a coloring $f$
(`arXiv_rainbow_ramsey.tex:246-247`). -/
def monochromaticSolutionsIcc (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α]
    (f : ℕ → α) : Finset (ℕ × ℕ × ℕ) :=
  (solutionsIcc E n).filter (IsMonochromaticTriple f)

theorem monochromaticSolutionsIcc_def (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α]
    (f : ℕ → α) :
    monochromaticSolutionsIcc E n f =
      (solutionsIcc E n).filter (IsMonochromaticTriple f) := by rfl

@[simp]
theorem mem_monochromaticSolutionsIcc {E : ThreeTermEq} {n : ℕ} {α : Type*} [DecidableEq α]
    {f : ℕ → α} {t : ℕ × ℕ × ℕ} :
    t ∈ monochromaticSolutionsIcc E n f ↔
      t ∈ solutionsIcc E n ∧ IsMonochromaticTriple f t :=
  mem_filter

theorem monochromaticSolutionsIcc_subset (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α]
    (f : ℕ → α) :
    monochromaticSolutionsIcc E n f ⊆ solutionsIcc E n :=
  filter_subset _ _

theorem disjoint_rainbow_monochromatic_Icc (E : ThreeTermEq) (n : ℕ)
    {α : Type*} [DecidableEq α] (f : ℕ → α) :
    Disjoint (rainbowSolutionsIcc E n f) (monochromaticSolutionsIcc E n f) := by
  rw [Finset.disjoint_left]
  intro t hrt hmt
  exact not_isRainbowTriple_of_isMonochromaticTriple f t
    (mem_monochromaticSolutionsIcc.mp hmt).2 (mem_rainbowSolutionsIcc.mp hrt).2

/-- The rainbow proportion $\mathrm{rb}_{f, [n]}(E) = |\mathrm{Rb}_{f, [n]}(E)| / |T_{[n]}(E)|$
(`arXiv_rainbow_ramsey.tex:248`). -/
noncomputable def rbIccOf (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α]
    (f : ℕ → α) : ℝ :=
  ((rainbowSolutionsIcc E n f).card : ℝ) / ((solutionsIcc E n).card : ℝ)

theorem rbIccOf_def (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α] (f : ℕ → α) :
    rbIccOf E n f =
      ((rainbowSolutionsIcc E n f).card : ℝ) / ((solutionsIcc E n).card : ℝ) := by rfl

theorem rbIccOf_nonneg (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α] (f : ℕ → α) :
    0 ≤ rbIccOf E n f :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rbIccOf_le_one (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α] (f : ℕ → α) :
    rbIccOf E n f ≤ 1 := by
  rw [rbIccOf]
  by_cases h : (solutionsIcc E n).card = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact Nat.cast_le.mpr (card_le_card (rainbowSolutionsIcc_subset E n f))

/-- The monochromatic proportion $|\mathrm{M}_{f, [n]}(E)| / |T_{[n]}(E)|$ over $[n]$
(`arXiv_rainbow_ramsey.tex:212, 247`). -/
noncomputable def monoPropIccOf (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α]
    (f : ℕ → α) : ℝ :=
  ((monochromaticSolutionsIcc E n f).card : ℝ) / ((solutionsIcc E n).card : ℝ)

theorem monoPropIccOf_def (E : ThreeTermEq) (n : ℕ) {α : Type*} [DecidableEq α] (f : ℕ → α) :
    monoPropIccOf E n f =
      ((monochromaticSolutionsIcc E n f).card : ℝ) / ((solutionsIcc E n).card : ℝ) := by rfl

/-- Canonical extension of a coloring $g : [n] \to \mathrm{Fin}\, r$ to $\mathbb{N} \to \mathbb{N}$
agreeing with $g$ on $[n] = \{1, \dots, n\}$. -/
def iccColoringToNat {n r : ℕ} (g : ↥(Icc 1 n) → Fin r) (x : ℕ) : ℕ :=
  if hx : x ∈ Icc 1 n then (g ⟨x, hx⟩).1 else 0

theorem rainbowSolutionsIcc_iccColoringToNat (E : ThreeTermEq) {n r : ℕ}
    (f : ℕ → Fin r) :
    rainbowSolutionsIcc E n (iccColoringToNat (fun x : ↥(Icc 1 n) => f x.1)) =
      rainbowSolutionsIcc E n f := by
  ext t
  simp only [mem_rainbowSolutionsIcc, and_congr_right_iff]
  intro ht
  rcases mem_solutionsIcc.mp ht with ⟨h1, h2, h3, _⟩
  have hx : t.1 ∈ Icc 1 n := mem_Icc.mpr h1
  have hy : t.2.1 ∈ Icc 1 n := mem_Icc.mpr h2
  have hz : t.2.2 ∈ Icc 1 n := mem_Icc.mpr h3
  simp [IsRainbowTriple, iccColoringToNat, hx, hy, hz, Fin.ext_iff]

theorem rbIccOf_iccColoringToNat (E : ThreeTermEq) {n r : ℕ} (f : ℕ → Fin r) :
    rbIccOf E n (iccColoringToNat (fun x : ↥(Icc 1 n) => f x.1)) = rbIccOf E n f := by
  simp [rbIccOf, rainbowSolutionsIcc_iccColoringToNat]

/-- The maximum rainbow proportion
$\mathrm{rb}_{[n]}(E) = \max_{f : [n] \to [r]} \mathrm{rb}_{f, [n]}(E)$
(`arXiv_rainbow_ramsey.tex:249`). -/
noncomputable def rbIcc (E : ThreeTermEq) (r n : ℕ) : ℝ :=
  sSup (Set.range (fun g : ↥(Icc 1 n) → Fin r => rbIccOf E n (iccColoringToNat g)))

theorem rbIcc_def (E : ThreeTermEq) (r n : ℕ) :
    rbIcc E r n =
      sSup (Set.range (fun g : ↥(Icc 1 n) → Fin r => rbIccOf E n (iccColoringToNat g))) := by rfl

/-- The maximum rainbow proportion over surjective $r$-colorings $f : [n] \to [r]$
(`arXiv_rainbow_ramsey.tex:236, 249`). -/
noncomputable def rbSurjIcc (E : ThreeTermEq) (r n : ℕ) : ℝ :=
  sSup ((fun g : ↥(Icc 1 n) → Fin r => rbIccOf E n (iccColoringToNat g)) ''
    {g | IsRColoring g})

theorem rbSurjIcc_def (E : ThreeTermEq) (r n : ℕ) :
    rbSurjIcc E r n =
      sSup ((fun g : ↥(Icc 1 n) → Fin r => rbIccOf E n (iccColoringToNat g)) ''
        {g | IsRColoring g}) := by rfl

theorem rbIccOf_le_rbIcc (E : ThreeTermEq) {r n : ℕ} (f : ℕ → Fin r) :
    rbIccOf E n f ≤ rbIcc E r n := by
  rw [← rbIccOf_iccColoringToNat E f, rbIcc]
  exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) (Set.mem_range_self _)

theorem rbIccOf_le_rbSurjIcc (E : ThreeTermEq) {r n : ℕ} (f : ℕ → Fin r)
    (hsurj : IsRColoring (fun x : ↥(Icc 1 n) => f x.1)) :
    rbIccOf E n f ≤ rbSurjIcc E r n := by
  rw [← rbIccOf_iccColoringToNat E f, rbSurjIcc]
  exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨_, hsurj, rfl⟩

theorem rbIcc_nonneg (E : ThreeTermEq) (r n : ℕ) : 0 ≤ rbIcc E r n := by
  by_cases hne : Nonempty (↥(Icc 1 n) → Fin r)
  · obtain ⟨g⟩ := hne
    exact le_trans (rbIccOf_nonneg E n (iccColoringToNat g))
      (le_csSup (Set.Finite.bddAbove (Set.toFinite _)) (Set.mem_range_self g))
  · have : IsEmpty (↥(Icc 1 n) → Fin r) := not_nonempty_iff.mp hne
    rw [rbIcc, Set.range_eq_empty, Real.sSup_empty]

theorem rbIcc_le_one (E : ThreeTermEq) (r n : ℕ) : rbIcc E r n ≤ 1 := by
  by_cases hne : Nonempty (↥(Icc 1 n) → Fin r)
  · rw [rbIcc]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    exact rbIccOf_le_one E n (iccColoringToNat g)
  · have : IsEmpty (↥(Icc 1 n) → Fin r) := not_nonempty_iff.mp hne
    rw [rbIcc, Set.range_eq_empty, Real.sSup_empty]
    norm_num

/-- When $n \ge 3$, a surjective 3-coloring of $[n]$ exists, and any non-surjective 3-coloring has
0 rainbow solutions; thus `rbSurjIcc E 3 n = rbIcc E 3 n`. -/
theorem rbSurjIcc_eq_rbIcc (E : ThreeTermEq) {n : ℕ} (hn : 3 ≤ n) :
    rbSurjIcc E 3 n = rbIcc E 3 n := by
  have hsurj0 :
      IsRColoring (fun x : ↥(Icc 1 n) => (⟨x.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) := by
    intro ⟨c, hc⟩
    have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc3 with rfl | rfl | rfl
    · refine ⟨⟨3, mem_Icc.mpr ⟨by omega, hn⟩⟩, ?_⟩; ext; simp
    · refine ⟨⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩; ext; simp
    · refine ⟨⟨2, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩; ext; simp
  rw [rbSurjIcc, rbIcc]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨_, hsurj0, rfl⟩⟩ ?_
    rintro _ ⟨g, _, rfl⟩
    exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) (Set.mem_range_self g)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    by_cases hg : IsRColoring g
    · exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨g, hg, rfl⟩
    · have hempty : rainbowSolutionsIcc E n (iccColoringToNat g) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        rcases mem_rainbowSolutionsIcc.mp ht with ⟨htsol, htrb⟩
        rcases mem_solutionsIcc.mp htsol with ⟨h1, h2, h3, _⟩
        have hx : t.1 ∈ Icc 1 n := mem_Icc.mpr h1
        have hy : t.2.1 ∈ Icc 1 n := mem_Icc.mpr h2
        have hz : t.2.2 ∈ Icc 1 n := mem_Icc.mpr h3
        have htrb' : IsRainbowTriple g (⟨t.1, hx⟩, ⟨t.2.1, hy⟩, ⟨t.2.2, hz⟩) := by
          rcases htrb with ⟨h12, h13, h23⟩
          refine ⟨?_, ?_, ?_⟩ <;>
            intro heq <;>
            [apply h12; apply h13; apply h23] <;>
            simp [iccColoringToNat, hx, hy, hz, heq]
        exact hg (isRColoring_of_isRainbowTriple_fin_three htrb')
      have hzero : rbIccOf E n (iccColoringToNat g) = 0 := by
        simp [rbIccOf, hempty]
      dsimp only
      rw [hzero]
      exact le_trans (rbIccOf_nonneg E n _)
        (le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨_, hsurj0, rfl⟩)

/-! ### Solutions and Rainbow / Monochromatic Proportions over $\mathbb{Z}_n$ -/

/-- The set of solutions $T_{\mathbb{Z}_n}(E) = \{(x, y, z) \in \mathbb{Z}_n^3 : a x + b y = c z\}$
over $\mathbb{Z}_n$ (`arXiv_rainbow_ramsey.tex:244`). -/
def solutionsZMod (E : ThreeTermEq) (n : ℕ) [NeZero n] :
    Finset (ZMod n × ZMod n × ZMod n) :=
  Finset.univ.filter
    (fun t => (E.a : ZMod n) * t.1 + (E.b : ZMod n) * t.2.1 = (E.c : ZMod n) * t.2.2)

theorem solutionsZMod_def (E : ThreeTermEq) (n : ℕ) [NeZero n] :
    solutionsZMod E n =
      Finset.univ.filter
        (fun t => (E.a : ZMod n) * t.1 + (E.b : ZMod n) * t.2.1 = (E.c : ZMod n) * t.2.2) := by rfl

@[simp]
theorem mem_solutionsZMod {E : ThreeTermEq} {n : ℕ} [NeZero n]
    {t : ZMod n × ZMod n × ZMod n} :
    t ∈ solutionsZMod E n ↔
      (E.a : ZMod n) * t.1 + (E.b : ZMod n) * t.2.1 = (E.c : ZMod n) * t.2.2 := by
  simp [solutionsZMod]

theorem solutionsZMod_nonempty (E : ThreeTermEq) (n : ℕ) [NeZero n] :
    (solutionsZMod E n).Nonempty :=
  ⟨(0, 0, 0), by simp⟩

/-- The set of rainbow solutions $\mathrm{Rb}_{f, \mathbb{Z}_n}(E)$ over $\mathbb{Z}_n$
(`arXiv_rainbow_ramsey.tex:245`). -/
def rainbowSolutionsZMod (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    Finset (ZMod n × ZMod n × ZMod n) :=
  (solutionsZMod E n).filter (IsRainbowTriple f)

theorem rainbowSolutionsZMod_def (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    rainbowSolutionsZMod E n f = (solutionsZMod E n).filter (IsRainbowTriple f) := by rfl

@[simp]
theorem mem_rainbowSolutionsZMod {E : ThreeTermEq} {n : ℕ} [NeZero n]
    {α : Type*} [DecidableEq α] {f : ZMod n → α} {t : ZMod n × ZMod n × ZMod n} :
    t ∈ rainbowSolutionsZMod E n f ↔ t ∈ solutionsZMod E n ∧ IsRainbowTriple f t :=
  mem_filter

theorem rainbowSolutionsZMod_subset (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    rainbowSolutionsZMod E n f ⊆ solutionsZMod E n :=
  filter_subset _ _

/-- The set of monochromatic solutions $\mathrm{M}_{f, \mathbb{Z}_n}(E)$ over $\mathbb{Z}_n$
(`arXiv_rainbow_ramsey.tex:246-247`). -/
def monochromaticSolutionsZMod (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    Finset (ZMod n × ZMod n × ZMod n) :=
  (solutionsZMod E n).filter (IsMonochromaticTriple f)

theorem monochromaticSolutionsZMod_def (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    monochromaticSolutionsZMod E n f =
      (solutionsZMod E n).filter (IsMonochromaticTriple f) := by rfl

@[simp]
theorem mem_monochromaticSolutionsZMod {E : ThreeTermEq} {n : ℕ} [NeZero n]
    {α : Type*} [DecidableEq α] {f : ZMod n → α} {t : ZMod n × ZMod n × ZMod n} :
    t ∈ monochromaticSolutionsZMod E n f ↔
      t ∈ solutionsZMod E n ∧ IsMonochromaticTriple f t :=
  mem_filter

theorem monochromaticSolutionsZMod_subset (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    monochromaticSolutionsZMod E n f ⊆ solutionsZMod E n :=
  filter_subset _ _

/-- The rainbow proportion
$\mathrm{rb}_{f, \mathbb{Z}_n}(E) = |\mathrm{Rb}_{f, \mathbb{Z}_n}(E)| / |T_{\mathbb{Z}_n}(E)|$
(`arXiv_rainbow_ramsey.tex:248`). -/
noncomputable def rbZModOf (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) : ℝ :=
  ((rainbowSolutionsZMod E n f).card : ℝ) / ((solutionsZMod E n).card : ℝ)

theorem rbZModOf_def (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    rbZModOf E n f =
      ((rainbowSolutionsZMod E n f).card : ℝ) / ((solutionsZMod E n).card : ℝ) := by rfl

theorem rbZModOf_nonneg (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    0 ≤ rbZModOf E n f :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rbZModOf_le_one (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    rbZModOf E n f ≤ 1 := by
  rw [rbZModOf, div_le_one (Nat.cast_pos.mpr (solutionsZMod_nonempty E n).card_pos)]
  exact Nat.cast_le.mpr (card_le_card (rainbowSolutionsZMod_subset E n f))

/-- The monochromatic proportion
$|\mathrm{M}_{f, \mathbb{Z}_n}(E)| / |T_{\mathbb{Z}_n}(E)|$ over $\mathbb{Z}_n$
(`arXiv_rainbow_ramsey.tex:247, 493`). -/
noncomputable def monoPropZModOf (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) : ℝ :=
  ((monochromaticSolutionsZMod E n f).card : ℝ) / ((solutionsZMod E n).card : ℝ)

theorem monoPropZModOf_def (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    monoPropZModOf E n f =
      ((monochromaticSolutionsZMod E n f).card : ℝ) / ((solutionsZMod E n).card : ℝ) := by rfl

theorem monoPropZModOf_nonneg (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    0 ≤ monoPropZModOf E n f :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem monoPropZModOf_le_one (E : ThreeTermEq) (n : ℕ) [NeZero n]
    {α : Type*} [DecidableEq α] (f : ZMod n → α) :
    monoPropZModOf E n f ≤ 1 := by
  rw [monoPropZModOf, div_le_one (Nat.cast_pos.mpr (solutionsZMod_nonempty E n).card_pos)]
  exact Nat.cast_le.mpr (card_le_card (monochromaticSolutionsZMod_subset E n f))

/-- The maximum rainbow proportion
$\mathrm{rb}_{\mathbb{Z}_n}(E) = \max_{f : \mathbb{Z}_n \to [r]} \mathrm{rb}_{f, \mathbb{Z}_n}(E)$
(`arXiv_rainbow_ramsey.tex:249`). -/
noncomputable def rbZMod (E : ThreeTermEq) (r n : ℕ) : ℝ :=
  if hn : n = 0 then 0
  else
    have : NeZero n := ⟨hn⟩
    sSup (Set.range (fun f : ZMod n → Fin r => rbZModOf E n f))

@[simp] theorem rbZMod_zero (E : ThreeTermEq) (r : ℕ) : rbZMod E r 0 = 0 := by rfl

@[simp] theorem rbZMod_eq_sSup (E : ThreeTermEq) (r n : ℕ) [NeZero n] :
    rbZMod E r n = sSup (Set.range (fun f : ZMod n → Fin r => rbZModOf E n f)) := by
  simp [rbZMod, NeZero.ne n]

/-- The maximum rainbow proportion over surjective $r$-colorings $f : \mathbb{Z}_n \to [r]$
(`arXiv_rainbow_ramsey.tex:236, 249`). -/
noncomputable def rbSurjZMod (E : ThreeTermEq) (r n : ℕ) : ℝ :=
  if hn : n = 0 then 0
  else
    have : NeZero n := ⟨hn⟩
    sSup ((fun f : ZMod n → Fin r => rbZModOf E n f) '' {f | IsRColoring f})

@[simp] theorem rbSurjZMod_zero (E : ThreeTermEq) (r : ℕ) : rbSurjZMod E r 0 = 0 := by rfl

@[simp] theorem rbSurjZMod_eq_sSup (E : ThreeTermEq) (r n : ℕ) [NeZero n] :
    rbSurjZMod E r n =
      sSup ((fun f : ZMod n → Fin r => rbZModOf E n f) '' {f | IsRColoring f}) := by
  simp [rbSurjZMod, NeZero.ne n]

theorem rbZModOf_le_rbZMod (E : ThreeTermEq) {r n : ℕ} [NeZero n] (f : ZMod n → Fin r) :
    rbZModOf E n f ≤ rbZMod E r n := by
  rw [rbZMod_eq_sSup]
  exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) (Set.mem_range_self f)

theorem rbZModOf_le_rbSurjZMod (E : ThreeTermEq) {r n : ℕ} [NeZero n]
    (f : ZMod n → Fin r) (hf : IsRColoring f) :
    rbZModOf E n f ≤ rbSurjZMod E r n := by
  rw [rbSurjZMod_eq_sSup]
  exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨f, hf, rfl⟩

theorem rbZMod_le_iff (E : ThreeTermEq) {r n : ℕ} [NeZero n] (hr : 0 < r) {B : ℝ} :
    rbZMod E r n ≤ B ↔ ∀ f : ZMod n → Fin r, rbZModOf E n f ≤ B := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [rbZMod_eq_sSup]
  constructor
  · intro h f
    exact le_trans (le_csSup (Set.Finite.bddAbove (Set.toFinite _)) (Set.mem_range_self f)) h
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    exact h f

theorem rbZMod_nonneg (E : ThreeTermEq) (r n : ℕ) : 0 ≤ rbZMod E r n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have : NeZero n := ⟨hn⟩
    by_cases hr : r = 0
    · subst hr
      have : IsEmpty (ZMod n → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
      rw [rbZMod_eq_sSup, Set.range_eq_empty, Real.sSup_empty]
    · have f0 : ZMod n → Fin r := fun _ => ⟨0, Nat.pos_of_ne_zero hr⟩
      exact le_trans (rbZModOf_nonneg E n f0) (rbZModOf_le_rbZMod E f0)

theorem rbZMod_le_one (E : ThreeTermEq) (r n : ℕ) : rbZMod E r n ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; norm_num
  · have : NeZero n := ⟨hn⟩
    by_cases hr : r = 0
    · subst hr
      have : IsEmpty (ZMod n → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
      rw [rbZMod_eq_sSup, Set.range_eq_empty, Real.sSup_empty]
      norm_num
    · rw [rbZMod_le_iff E (Nat.pos_of_ne_zero hr)]
      intro f
      exact rbZModOf_le_one E n f

/-- When $n \ge 3$, a surjective 3-coloring of $\mathbb{Z}_n$ exists, and any non-surjective
3-coloring has 0 rainbow solutions; thus `rbSurjZMod E 3 n = rbZMod E 3 n`. -/
theorem rbSurjZMod_eq_rbZMod (E : ThreeTermEq) {n : ℕ} (hn : 3 ≤ n) :
    rbSurjZMod E 3 n = rbZMod E 3 n := by
  have : NeZero n := ⟨by omega⟩
  have hsurj0 :
      IsRColoring (fun x : ZMod n => (⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) := by
    intro ⟨c, hc⟩
    have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc3 with rfl | rfl | rfl
    · refine ⟨(0 : ZMod n), ?_⟩; simp
    · refine ⟨(1 : ZMod n), ?_⟩
      have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
      ext; simp [h1]
    · refine ⟨(2 : ZMod n), ?_⟩
      have h2 : (2 : ZMod n).val = 2 := by
        change ((2 : ℕ) : ZMod n).val = 2
        exact ZMod.val_natCast_of_lt (by omega)
      ext; simp [h2]
  rw [rbSurjZMod_eq_sSup, rbZMod_eq_sSup]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨_, hsurj0, rfl⟩⟩ ?_
    rintro _ ⟨f, _, rfl⟩
    exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) (Set.mem_range_self f)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    by_cases hf : IsRColoring f
    · exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨f, hf, rfl⟩
    · have hempty : rainbowSolutionsZMod E n f = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        exact hf (isRColoring_of_isRainbowTriple_fin_three (mem_rainbowSolutionsZMod.mp ht).2)
      have hzero : rbZModOf E n f = 0 := by
        simp [rbZModOf, hempty]
      dsimp only
      rw [hzero]
      exact le_trans (rbZModOf_nonneg E n _)
        (le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨_, hsurj0, rfl⟩)

/-- The minimum monochromatic proportion over colorings $f : \mathbb{Z}_n \to [r]$
(`arXiv_rainbow_ramsey.tex:493`). -/
noncomputable def minMonoPropZMod (E : ThreeTermEq) (r n : ℕ) : ℝ :=
  if hn : n = 0 then 0
  else
    have : NeZero n := ⟨hn⟩
    sInf (Set.range (fun f : ZMod n → Fin r => monoPropZModOf E n f))

@[simp] theorem minMonoPropZMod_zero (E : ThreeTermEq) (r : ℕ) : minMonoPropZMod E r 0 = 0 := by rfl

@[simp] theorem minMonoPropZMod_eq_sInf (E : ThreeTermEq) (r n : ℕ) [NeZero n] :
    minMonoPropZMod E r n =
      sInf (Set.range (fun f : ZMod n → Fin r => monoPropZModOf E n f)) := by
  simp [minMonoPropZMod, NeZero.ne n]

/-- The minimum monochromatic proportion over surjective $r$-colorings $f : \mathbb{Z}_n \to [r]$
(`arXiv_rainbow_ramsey.tex:236, 493`). -/
noncomputable def minMonoPropSurjZMod (E : ThreeTermEq) (r n : ℕ) : ℝ :=
  if hn : n = 0 then 0
  else
    have : NeZero n := ⟨hn⟩
    sInf ((fun f : ZMod n → Fin r => monoPropZModOf E n f) '' {f | IsRColoring f})

@[simp] theorem minMonoPropSurjZMod_zero (E : ThreeTermEq) (r : ℕ) :
    minMonoPropSurjZMod E r 0 = 0 := by rfl

@[simp] theorem minMonoPropSurjZMod_eq_sInf (E : ThreeTermEq) (r n : ℕ) [NeZero n] :
    minMonoPropSurjZMod E r n =
      sInf ((fun f : ZMod n → Fin r => monoPropZModOf E n f) '' {f | IsRColoring f}) := by
  simp [minMonoPropSurjZMod, NeZero.ne n]

theorem minMonoPropZMod_le_of (E : ThreeTermEq) {r n : ℕ} [NeZero n]
    (f : ZMod n → Fin r) : minMonoPropZMod E r n ≤ monoPropZModOf E n f := by
  rw [minMonoPropZMod_eq_sInf]
  exact csInf_le (Set.Finite.bddBelow (Set.toFinite _)) (Set.mem_range_self f)

theorem minMonoPropSurjZMod_le_of (E : ThreeTermEq) {r n : ℕ} [NeZero n]
    (f : ZMod n → Fin r) (hf : IsRColoring f) :
    minMonoPropSurjZMod E r n ≤ monoPropZModOf E n f := by
  rw [minMonoPropSurjZMod_eq_sInf]
  exact csInf_le (Set.Finite.bddBelow (Set.toFinite _)) ⟨f, hf, rfl⟩

theorem minMonoPropZMod_nonneg (E : ThreeTermEq) (r n : ℕ) : 0 ≤ minMonoPropZMod E r n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have : NeZero n := ⟨hn⟩
    by_cases hr : r = 0
    · subst hr
      have : IsEmpty (ZMod n → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
      rw [minMonoPropZMod_eq_sInf, Set.range_eq_empty, Real.sInf_empty]
    · have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
      rw [minMonoPropZMod_eq_sInf]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨f, rfl⟩
      exact monoPropZModOf_nonneg E n f

theorem minMonoPropZMod_le_one (E : ThreeTermEq) (r n : ℕ) : minMonoPropZMod E r n ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; norm_num
  · have : NeZero n := ⟨hn⟩
    by_cases hr : r = 0
    · subst hr
      have : IsEmpty (ZMod n → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
      rw [minMonoPropZMod_eq_sInf, Set.range_eq_empty, Real.sInf_empty]
      norm_num
    · have f0 : ZMod n → Fin r := fun _ => ⟨0, Nat.pos_of_ne_zero hr⟩
      exact le_trans (minMonoPropZMod_le_of E f0) (monoPropZModOf_le_one E n f0)

/-! ### Asymptotic Notation and Rainbow-Uncommon / Uncommon Predicates -/

/-- Big-Omega asymptotic notation $f = \Omega(g)$, defined by $g = O(f)$ as $n \to \infty$
(`arXiv_rainbow_ramsey.tex:253`). -/
def IsBigOmega {E F : Type*} [Norm E] [Norm F] (f : ℕ → E) (g : ℕ → F) : Prop := g =O[atTop] f

theorem isBigOmega_def {E F : Type*} [Norm E] [Norm F] (f : ℕ → E) (g : ℕ → F) :
    IsBigOmega f g ↔ g =O[atTop] f := Iff.rfl

/-- An equation $E$ is $3$-rainbow-uncommon over $[n]$ if
$\liminf_{n \to \infty} \mathrm{rb}_{[n]}(E) = 2 / 9 + \Omega(1)$, i.e., the asymptotic lower limit
is strictly above the random 3-coloring rainbow threshold $2 / 9$
(`arXiv_rainbow_ramsey.tex:260-270`). -/
def IsThreeRainbowUncommonIcc (E : ThreeTermEq) : Prop :=
  (2 / 9 : ℝ) < Filter.liminf (rbIcc E 3) Filter.atTop

theorem isThreeRainbowUncommonIcc_def (E : ThreeTermEq) :
    IsThreeRainbowUncommonIcc E ↔ (2 / 9 : ℝ) < Filter.liminf (rbIcc E 3) Filter.atTop := Iff.rfl

/-- An equation $E$ is $3$-rainbow-uncommon over $\mathbb{Z}_n$ if
$\liminf_{n \to \infty} \mathrm{rb}_{\mathbb{Z}_n}(E) = 2 / 9 + \Omega(1)$, i.e., strictly above
the random 3-coloring rainbow threshold $2 / 9$ (`arXiv_rainbow_ramsey.tex:260-270`). -/
def IsThreeRainbowUncommonZMod (E : ThreeTermEq) : Prop :=
  (2 / 9 : ℝ) < Filter.liminf (rbZMod E 3) Filter.atTop

theorem isThreeRainbowUncommonZMod_def (E : ThreeTermEq) :
    IsThreeRainbowUncommonZMod E ↔ (2 / 9 : ℝ) < Filter.liminf (rbZMod E 3) Filter.atTop := Iff.rfl

/-- An equation $E$ is $3$-uncommon over $\mathbb{Z}_n$ if the asymptotic upper limit of the
minimum monochromatic proportion over 3-colorings of $\mathbb{Z}_n$ is strictly below the random
3-coloring monochromatic threshold $1 / 9$ (`arXiv_rainbow_ramsey.tex:302-304, 483-489`). -/
def IsThreeUncommonZMod (E : ThreeTermEq) : Prop :=
  Filter.limsup (minMonoPropZMod E 3) Filter.atTop < (1 / 9 : ℝ)

theorem isThreeUncommonZMod_def (E : ThreeTermEq) :
    IsThreeUncommonZMod E ↔ Filter.limsup (minMonoPropZMod E 3) Filter.atTop < (1 / 9 : ℝ) :=
  Iff.rfl

theorem isBoundedUnder_ge_rbIcc (E : ThreeTermEq) (r : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (rbIcc E r) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall (rbIcc_nonneg E r))⟩

theorem isCoboundedUnder_ge_rbIcc (E : ThreeTermEq) (r : ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (rbIcc E r) :=
  IsBoundedUnder.isCoboundedUnder_ge
    ⟨1, eventually_map.mpr (Eventually.of_forall (rbIcc_le_one E r))⟩

theorem isBoundedUnder_ge_rbZMod (E : ThreeTermEq) (r : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (rbZMod E r) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall (rbZMod_nonneg E r))⟩

theorem isCoboundedUnder_ge_rbZMod (E : ThreeTermEq) (r : ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (rbZMod E r) :=
  IsBoundedUnder.isCoboundedUnder_ge
    ⟨1, eventually_map.mpr (Eventually.of_forall (rbZMod_le_one E r))⟩

theorem isBoundedUnder_le_minMonoPropZMod (E : ThreeTermEq) (r : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (minMonoPropZMod E r) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall (minMonoPropZMod_le_one E r))⟩

theorem isCoboundedUnder_le_minMonoPropZMod (E : ThreeTermEq) (r : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop (minMonoPropZMod E r) :=
  IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr (Eventually.of_forall (minMonoPropZMod_nonneg E r))⟩

theorem le_liminf_rbIcc_of_eventually_le (E : ThreeTermEq) {r : ℕ} {c : ℝ}
    (h : ∀ᶠ n in atTop, c ≤ rbIcc E r n) : c ≤ Filter.liminf (rbIcc E r) atTop :=
  le_liminf_of_le (isCoboundedUnder_ge_rbIcc E r) h

theorem le_liminf_rbZMod_of_eventually_le (E : ThreeTermEq) {r : ℕ} {c : ℝ}
    (h : ∀ᶠ n in atTop, c ≤ rbZMod E r n) : c ≤ Filter.liminf (rbZMod E r) atTop :=
  le_liminf_of_le (isCoboundedUnder_ge_rbZMod E r) h

theorem limsup_minMonoPropZMod_le_of_eventually_le (E : ThreeTermEq) {r : ℕ} {c : ℝ}
    (h : ∀ᶠ n in atTop, minMonoPropZMod E r n ≤ c) :
    Filter.limsup (minMonoPropZMod E r) atTop ≤ c :=
  limsup_le_of_le (isCoboundedUnder_le_minMonoPropZMod E r) h

end Papers.arxiv_2601_05442
