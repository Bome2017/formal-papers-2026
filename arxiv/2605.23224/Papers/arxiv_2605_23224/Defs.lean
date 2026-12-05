module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "On APN Exponents and the Differential and Boomerang Properties of Binomials in
   Characteristic 3", arXiv:2605.23224 (v1), https://arxiv.org/abs/2605.23224v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Definitions for Differential and Boomerang Properties of Binomials in Characteristic 3

This module defines all finite-field differential, boomerang, and quadratic-character partition
objects introduced in Sections 1, 2, and 5 of `arXiv:2605.23224v1`, together with their `@[simp]`
evaluation/characterization APIs and untagged unfolding lemmas.

## Main declarations

* `Papers.arxiv_2605_23224.differentialCount`,
  `Papers.arxiv_2605_23224.differentialUniformity`,
  `Papers.arxiv_2605_23224.IsPN`, `Papers.arxiv_2605_23224.IsAPN`
* `Papers.arxiv_2605_23224.boomerangCount`,
  `Papers.arxiv_2605_23224.boomerangUniformity`
* `Papers.arxiv_2605_23224.HasDiffEquivOne`,
  `Papers.arxiv_2605_23224.IsLocallyPN`, `Papers.arxiv_2605_23224.IsLocallyAPN`
* `Papers.arxiv_2605_23224.differentialSpectrum`,
  `Papers.arxiv_2605_23224.boomerangSpectrum`
* `Papers.arxiv_2605_23224.quadPairSet`,
  `Papers.arxiv_2605_23224.binomialMap`, `Papers.arxiv_2605_23224.unitBinomialMap`,
  `Papers.arxiv_2605_23224.diffPairCount`, `Papers.arxiv_2605_23224.boomerangQuadCount`

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 1, Def 1.1 (`OnAPNexponentsArxiv.tex:110-117`): `differentialCount`,
  `differentialUniformity`, `IsPN`, `IsAPN`.
* Sec 1, Def 1.2 (`OnAPNexponentsArxiv.tex:122-134`): `boomerangCount`,
  `boomerangUniformity`.
* Sec 1 & Sec 2.1 (`OnAPNexponentsArxiv.tex:139-142`): `binomialMap`, `unitBinomialMap`.
* Sec 2.1, Eq. `\eqref{locallyapn_cordef_eqn}` & Def `\ref{locallyapn_cordef}`
  (`OnAPNexponentsArxiv.tex:435-447`): `HasDiffEquivOne`, `IsLocallyPN`, `IsLocallyAPN`.
* Sec 2.2 (`OnAPNexponentsArxiv.tex:473-477`): `quadPairSet`.
* Sec 2.3 (`OnAPNexponentsArxiv.tex:528-573`): `diffPairCount`, `boomerangQuadCount`,
  `differentialSpectrum`.
* Sec 5 (`OnAPNexponentsArxiv.tex:1307-1310`): `boomerangSpectrum`.

## Formalization notes

None in definitions; see companion modules and `Papers/arxiv_2605_23224/README.md`
(`## Formalization Notes`) for statement clarifications in later sections.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2605_23224

section DifferentialAndBoomerang

variable {F : Type*} [Field F] [Fintype F]

/-- The differential entry $\delta_f(a, b) = \#\{x \in F : f(x + a) - f(x) = b\}$ for a
function $f : F \to F$ and $a, b \in F$. -/
noncomputable def differentialCount (f : F → F) (a b : F) : ℕ :=
  let _ := Classical.decEq F
  (univ.filter fun x : F ↦ f (x + a) - f x = b).card

/-- Definitional unfolding of `differentialCount`. -/
theorem differentialCount_def (f : F → F) (a b : F) :
    differentialCount f a b =
      let _ := Classical.decEq F
      (univ.filter fun x : F ↦ f (x + a) - f x = b).card := rfl

@[simp, grind =]
theorem differentialCount_eq_card [DecidableEq F] (f : F → F) (a b : F) :
    differentialCount f a b = (univ.filter fun x : F ↦ f (x + a) - f x = b).card := by
  dsimp only [differentialCount]; congr 1; apply filter_congr_decidable

/-- The differential uniformity $\delta_f = \max_{a \in F^\times,\, b \in F} \delta_f(a, b)$
over a finite field $F$. -/
noncomputable def differentialUniformity (f : F → F) : ℕ :=
  sSup {n : ℕ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, differentialCount f a b = n}

/-- Definitional unfolding of `differentialUniformity`. -/
theorem differentialUniformity_def (f : F → F) :
    differentialUniformity f =
      sSup {n : ℕ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, differentialCount f a b = n} := rfl

private lemma diffCount_bddAbove (f : F → F) :
    BddAbove {n : ℕ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, differentialCount f a b = n} := by
  classical
  refine ⟨Fintype.card F, ?_⟩
  rintro n ⟨a, _, b, rfl⟩
  rw [differentialCount_eq_card]
  exact card_filter_le _ _

private lemma diffCount_nonempty (f : F → F) :
    {n : ℕ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, differentialCount f a b = n}.Nonempty :=
  ⟨differentialCount f 1 0, 1, one_ne_zero, 0, rfl⟩

/-- Every differential count $\delta_f(a, b)$ with $a \neq 0$ is at most $\delta_f$. -/
theorem differentialCount_le_differentialUniformity {f : F → F} {a b : F} (ha : a ≠ 0) :
    differentialCount f a b ≤ differentialUniformity f := by
  rw [differentialUniformity_def]
  exact le_csSup (diffCount_bddAbove f) ⟨a, ha, b, rfl⟩

/-- Upper-bound characterization of `differentialUniformity`: $\delta_f \le k$ if and only if
$\delta_f(a, b) \le k$ for all $a \neq 0$ and $b \in F$. -/
theorem differentialUniformity_le_iff {f : F → F} {k : ℕ} :
    differentialUniformity f ≤ k ↔ ∀ a : F, a ≠ 0 → ∀ b : F, differentialCount f a b ≤ k := by
  rw [differentialUniformity_def]
  refine ⟨fun h a ha b ↦ (le_csSup (diffCount_bddAbove f) ⟨a, ha, b, rfl⟩).trans h,
    fun h ↦ csSup_le (diffCount_nonempty f) ?_⟩
  rintro n ⟨a, ha, b, rfl⟩
  exact h a ha b

/-- Attainability of the differential uniformity: there exist $a \neq 0$ and $b \in F$ with
$\delta_f(a, b) = \delta_f$. -/
theorem exists_differentialCount_eq_differentialUniformity (f : F → F) :
    ∃ a : F, a ≠ 0 ∧ ∃ b : F, differentialCount f a b = differentialUniformity f := by
  rw [differentialUniformity_def]
  exact Nat.sSup_mem (diffCount_nonempty f) (diffCount_bddAbove f)

/-- A function $f : F \to F$ is perfect nonlinear (PN) if $\delta_f = 1$. -/
def IsPN (f : F → F) : Prop :=
  differentialUniformity f = 1

@[simp, grind =]
theorem isPN_iff (f : F → F) : IsPN f ↔ differentialUniformity f = 1 := Iff.rfl

/-- A function $f : F \to F$ is almost perfect nonlinear (APN) if $\delta_f = 2$. -/
def IsAPN (f : F → F) : Prop :=
  differentialUniformity f = 2

@[simp, grind =]
theorem isAPN_iff (f : F → F) : IsAPN f ↔ differentialUniformity f = 2 := Iff.rfl

/-- The boomerang connectivity table entry
$\beta_f(a, b) = \#\{(x, y) \in F^2 : f(x) - f(y) = b,\; f(x + a) - f(y + a) = b\}$. -/
noncomputable def boomerangCount (f : F → F) (a b : F) : ℕ :=
  let _ := Classical.decEq F
  (univ.filter fun xy : F × F ↦ f xy.1 - f xy.2 = b ∧ f (xy.1 + a) - f (xy.2 + a) = b).card

/-- Definitional unfolding of `boomerangCount`. -/
theorem boomerangCount_def (f : F → F) (a b : F) :
    boomerangCount f a b =
      let _ := Classical.decEq F
      (univ.filter fun xy : F × F ↦
        f xy.1 - f xy.2 = b ∧ f (xy.1 + a) - f (xy.2 + a) = b).card := rfl

@[simp, grind =]
theorem boomerangCount_eq_card [DecidableEq F] (f : F → F) (a b : F) :
    boomerangCount f a b =
      (univ.filter fun xy : F × F ↦
        f xy.1 - f xy.2 = b ∧ f (xy.1 + a) - f (xy.2 + a) = b).card := by
  dsimp only [boomerangCount]; congr 1; apply filter_congr_decidable

/-- The boomerang uniformity $\beta_f = \max_{a, b \in F^\times} \beta_f(a, b)$. -/
noncomputable def boomerangUniformity (f : F → F) : ℕ :=
  sSup {n : ℕ | ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ boomerangCount f a b = n}

/-- Definitional unfolding of `boomerangUniformity`. -/
theorem boomerangUniformity_def (f : F → F) :
    boomerangUniformity f =
      sSup {n : ℕ | ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ boomerangCount f a b = n} := rfl

private lemma boomCount_bddAbove (f : F → F) :
    BddAbove {n : ℕ | ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ boomerangCount f a b = n} := by
  classical
  refine ⟨Fintype.card (F × F), ?_⟩
  rintro n ⟨a, b, _, _, rfl⟩
  rw [boomerangCount_eq_card]
  exact card_filter_le _ _

private lemma boomCount_nonempty (f : F → F) :
    {n : ℕ | ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ boomerangCount f a b = n}.Nonempty :=
  ⟨boomerangCount f 1 1, 1, 1, one_ne_zero, one_ne_zero, rfl⟩

/-- Every boomerang count $\beta_f(a, b)$ with $a \neq 0$ and $b \neq 0$ is at most $\beta_f$. -/
theorem boomerangCount_le_boomerangUniformity {f : F → F} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    boomerangCount f a b ≤ boomerangUniformity f := by
  rw [boomerangUniformity_def]
  exact le_csSup (boomCount_bddAbove f) ⟨a, b, ha, hb, rfl⟩

/-- Upper-bound characterization of `boomerangUniformity`: $\beta_f \le k$ if and only if
$\beta_f(a, b) \le k$ for all nonzero $a, b \in F$. -/
theorem boomerangUniformity_le_iff {f : F → F} {k : ℕ} :
    boomerangUniformity f ≤ k ↔
      ∀ a b : F, a ≠ 0 → b ≠ 0 → boomerangCount f a b ≤ k := by
  rw [boomerangUniformity_def]
  refine ⟨fun h a b ha hb ↦ (le_csSup (boomCount_bddAbove f) ⟨a, b, ha, hb, rfl⟩).trans h,
    fun h ↦ csSup_le (boomCount_nonempty f) ?_⟩
  rintro n ⟨a, b, ha, hb, rfl⟩
  exact h a b ha hb

/-- Attainability of the boomerang uniformity: there exist $a \neq 0$ and $b \neq 0$ with
$\beta_f(a, b) = \beta_f$. -/
theorem exists_boomerangCount_eq_boomerangUniformity (f : F → F) :
    ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ boomerangCount f a b = boomerangUniformity f := by
  rw [boomerangUniformity_def]
  exact Nat.sSup_mem (boomCount_nonempty f) (boomCount_bddAbove f)

/-- A function $f : F \to F$ satisfies the differential scaling/permutation reduction property if
for every $a \in F^\times$ there exists a bijection $g_a : F \simeq F$ with
$\delta_f(a, b) = \delta_f(1, g_a(b))$ for all $b \in F$. -/
def HasDiffEquivOne (f : F → F) : Prop :=
  ∀ a : F, a ≠ 0 →
    ∃ g : F ≃ F, ∀ b : F, differentialCount f a b = differentialCount f 1 (g b)

/-- Definitional unfolding of `HasDiffEquivOne`. -/
theorem hasDiffEquivOne_def (f : F → F) :
    HasDiffEquivOne f ↔
      ∀ a : F, a ≠ 0 →
        ∃ g : F ≃ F, ∀ b : F, differentialCount f a b = differentialCount f 1 (g b) := Iff.rfl

/-- A function $f : F \to F$ is locally-PN if it satisfies `HasDiffEquivOne f` and
$\delta_f(1, b) \le 1$ for all $b \in F \setminus \mathbb{F}_p$, where $\mathbb{F}_p$ is the
prime subfield `(⊥ : Subfield F)`. -/
def IsLocallyPN (f : F → F) : Prop :=
  HasDiffEquivOne f ∧ ∀ b : F, b ∉ (⊥ : Subfield F) → differentialCount f 1 b ≤ 1

@[simp, grind =]
theorem isLocallyPN_iff (f : F → F) :
    IsLocallyPN f ↔
      HasDiffEquivOne f ∧ ∀ b : F, b ∉ (⊥ : Subfield F) → differentialCount f 1 b ≤ 1 := Iff.rfl

/-- A function $f : F \to F$ is locally-APN if it satisfies `HasDiffEquivOne f` and
$\delta_f(1, b) \le 2$ for all $b \in F \setminus \mathbb{F}_p$, where $\mathbb{F}_p$ is the
prime subfield `(⊥ : Subfield F)`. -/
def IsLocallyAPN (f : F → F) : Prop :=
  HasDiffEquivOne f ∧ ∀ b : F, b ∉ (⊥ : Subfield F) → differentialCount f 1 b ≤ 2

@[simp, grind =]
theorem isLocallyAPN_iff (f : F → F) :
    IsLocallyAPN f ↔
      HasDiffEquivOne f ∧ ∀ b : F, b ∉ (⊥ : Subfield F) → differentialCount f 1 b ≤ 2 := Iff.rfl

/-- The differential spectrum multiplicity $\omega_i = \#\{b \in F : \delta_f(1, b) = i\}$. -/
noncomputable def differentialSpectrum (f : F → F) (i : ℕ) : ℕ :=
  (univ.filter fun b : F ↦ differentialCount f 1 b = i).card

/-- Definitional unfolding of `differentialSpectrum`. -/
theorem differentialSpectrum_def (f : F → F) (i : ℕ) :
    differentialSpectrum f i = (univ.filter fun b : F ↦ differentialCount f 1 b = i).card := rfl

@[simp, grind =]
theorem differentialSpectrum_eq_card (f : F → F) (i : ℕ) :
    differentialSpectrum f i = (univ.filter fun b : F ↦ differentialCount f 1 b = i).card := rfl

/-- The boomerang spectrum multiplicity $\nu_i = \#\{b \in F^\times : \beta_f(1, b) = i\}$. -/
noncomputable def boomerangSpectrum (f : F → F) (i : ℕ) : ℕ :=
  let _ := Classical.decEq F
  ((univ.erase (0 : F)).filter fun b : F ↦ boomerangCount f 1 b = i).card

/-- Definitional unfolding of `boomerangSpectrum`. -/
theorem boomerangSpectrum_def (f : F → F) (i : ℕ) :
    boomerangSpectrum f i =
      let _ := Classical.decEq F
      ((univ.erase (0 : F)).filter fun b : F ↦ boomerangCount f 1 b = i).card := rfl

@[simp, grind =]
theorem boomerangSpectrum_eq_card [DecidableEq F] (f : F → F) (i : ℕ) :
    boomerangSpectrum f i =
      ((univ.erase (0 : F)).filter fun b : F ↦ boomerangCount f 1 b = i).card := by
  dsimp only [boomerangSpectrum]
  congr 1
  ext b
  simp

end DifferentialAndBoomerang

section BinomialAndQuadraticPartitions

variable (F : Type*) [Field F] [Fintype F]

/-- The quadratic-character sign $s \in \mathrm{Bool}$ interpreted as $(-1)^i \in \mathbb{Z}$
(so `false` corresponds to $i = 0$, i.e. $+1$, and `true` to $i = 1$, i.e. $-1$). -/
def quadSign (i : Bool) : ℤ :=
  if i then -1 else 1

@[simp, grind =]
theorem quadSign_false : quadSign false = 1 := rfl

@[simp, grind =]
theorem quadSign_true : quadSign true = -1 := rfl

/-- The quadratic-character partition finset
$S_{ij} = \{x \in F : \chi(x) = (-1)^i,\; \chi(x + 1) = (-1)^j\}$, where `false` encodes
$0$ ($+1$) and `true` encodes $1$ ($-1$). -/
noncomputable def quadPairSet (i j : Bool) : Finset F :=
  let _ := Classical.decEq F
  univ.filter fun x : F ↦
    quadraticChar F x = quadSign i ∧ quadraticChar F (x + 1) = quadSign j

/-- Definitional unfolding of `quadPairSet`. -/
theorem quadPairSet_def (i j : Bool) :
    quadPairSet F i j =
      let _ := Classical.decEq F
      univ.filter fun x : F ↦
        quadraticChar F x = quadSign i ∧ quadraticChar F (x + 1) = quadSign j := rfl

private lemma quadraticChar_congr_decidable
    (d₁ d₂ : DecidableEq F) (x : F) :
    @quadraticChar F _ _ d₁ x = @quadraticChar F _ _ d₂ x := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  cases h
  rfl

@[simp, grind =]
theorem mem_quadPairSet [DecidableEq F]
    {i j : Bool} {x : F} :
    x ∈ quadPairSet F i j ↔
      quadraticChar F x = quadSign i ∧ quadraticChar F (x + 1) = quadSign j := by
  classical
  rw [quadPairSet_def]
  simp only [mem_filter, mem_univ, true_and]
  simp only [quadraticChar_congr_decidable F (Classical.decEq F) ‹DecidableEq F›]

/-- The parametric binomial $F_{r, u}(x) = x^r (1 + u \chi(x))$ on $F$ (with $\chi(x)$ coerced
into $F$ from $\mathbb{Z}$). -/
noncomputable def binomialMap (r : ℕ) (u : F) (x : F) : F :=
  let _ := Classical.decEq F
  x ^ r * (1 + u * (quadraticChar F x : F))

/-- Definitional unfolding of `binomialMap`. -/
theorem binomialMap_def (r : ℕ) (u : F) :
    binomialMap F r u = fun x : F ↦
      let _ := Classical.decEq F
      x ^ r * (1 + u * (quadraticChar F x : F)) := rfl

@[simp, grind =]
theorem binomialMap_apply [DecidableEq F] (r : ℕ) (u x : F) :
    binomialMap F r u x = x ^ r * (1 + u * (quadraticChar F x : F)) := by
  rw [binomialMap_def]
  dsimp only
  rw [quadraticChar_congr_decidable F (Classical.decEq F) ‹DecidableEq F›]

/-- The unit binomial $F_r(x) = x^r (1 + \chi(x))$ on $F$. -/
noncomputable def unitBinomialMap (r : ℕ) (x : F) : F :=
  binomialMap F r 1 x

/-- Definitional unfolding of `unitBinomialMap`. -/
theorem unitBinomialMap_def (r : ℕ) :
    unitBinomialMap F r = binomialMap F r 1 := rfl

@[simp, grind =]
theorem unitBinomialMap_apply [DecidableEq F] (r : ℕ) (x : F) :
    unitBinomialMap F r x = x ^ r * (1 + (quadraticChar F x : F)) := by
  rw [unitBinomialMap_def, binomialMap_apply, one_mul]

/-- The differential solution count $D_{ij}(b) = \#\{x \in S_{ij} : F_r(x + 1) - F_r(x) = b\}$. -/
noncomputable def diffPairCount (r : ℕ) (i j : Bool) (b : F) : ℕ :=
  let _ := Classical.decEq F
  ((quadPairSet F i j).filter fun x : F ↦
    unitBinomialMap F r (x + 1) - unitBinomialMap F r x = b).card

/-- Definitional unfolding of `diffPairCount`. -/
theorem diffPairCount_def (r : ℕ) (i j : Bool) (b : F) :
    diffPairCount F r i j b =
      let _ := Classical.decEq F
      ((quadPairSet F i j).filter fun x : F ↦
        unitBinomialMap F r (x + 1) - unitBinomialMap F r x = b).card := rfl

@[simp, grind =]
theorem diffPairCount_eq_card [DecidableEq F] (r : ℕ) (i j : Bool) (b : F) :
    diffPairCount F r i j b =
      ((quadPairSet F i j).filter fun x : F ↦
        unitBinomialMap F r (x + 1) - unitBinomialMap F r x = b).card := by
  dsimp only [diffPairCount]; congr 1; apply filter_congr_decidable

/-- The boomerang solution count $B_{ijkl}(b)$ over $(x, y) \in S_{ij} \times S_{kl}$ satisfying
$F_r(x) - F_r(y) = b$ and $F_r(x + 1) - F_r(y + 1) = b$. -/
noncomputable def boomerangQuadCount (r : ℕ) (i j k l : Bool) (b : F) : ℕ :=
  let _ := Classical.decEq F
  ((quadPairSet F i j ×ˢ quadPairSet F k l).filter fun xy : F × F ↦
    unitBinomialMap F r xy.1 - unitBinomialMap F r xy.2 = b ∧
      unitBinomialMap F r (xy.1 + 1) - unitBinomialMap F r (xy.2 + 1) = b).card

/-- Definitional unfolding of `boomerangQuadCount`. -/
theorem boomerangQuadCount_def (r : ℕ) (i j k l : Bool) (b : F) :
    boomerangQuadCount F r i j k l b =
      let _ := Classical.decEq F
      ((quadPairSet F i j ×ˢ quadPairSet F k l).filter fun xy : F × F ↦
        unitBinomialMap F r xy.1 - unitBinomialMap F r xy.2 = b ∧
          unitBinomialMap F r (xy.1 + 1) - unitBinomialMap F r (xy.2 + 1) = b).card := rfl

@[simp, grind =]
theorem boomerangQuadCount_eq_card [DecidableEq F] (r : ℕ) (i j k l : Bool) (b : F) :
    boomerangQuadCount F r i j k l b =
      ((quadPairSet F i j ×ˢ quadPairSet F k l).filter fun xy : F × F ↦
        unitBinomialMap F r xy.1 - unitBinomialMap F r xy.2 = b ∧
          unitBinomialMap F r (xy.1 + 1) - unitBinomialMap F r (xy.2 + 1) = b).card := by
  dsimp only [boomerangQuadCount]; congr 1; apply filter_congr_decidable

end BinomialAndQuadraticPartitions

end Papers.arxiv_2605_23224
