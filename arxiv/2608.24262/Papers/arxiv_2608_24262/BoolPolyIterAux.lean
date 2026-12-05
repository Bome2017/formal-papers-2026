module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24262.Defs
public import Papers.arxiv_2608_24262.BoolPolyGrowth
public import Mathlib.Algebra.MvPolynomial.Monad

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Infrastructure for Iterated `BoolPoly` Polynomial Systems

This module defines the asymptotic growth-rate predicates (`IsZeroSeq`, `IsSuperlinearSeq`,
`IsAffineSeq`, `SatisfiesTrichotomy`), the 3-class polynomial classifier `classifyPoly`, active
monomial evaluation identities, active dependency closure under `iterPoly`, and the 1-step
polynomial transfer theorem `boolPoly_eval_trichotomy`, supporting Section 5.2 (Proposition 5.3)
of Olle Torstensson, *Weighted Alternating Tree Automata* (`arXiv:2608.24262`).

## Main definitions

- `iterPolyVec`: iterative evaluation of a finite polynomial system over `BoolPoly`.
- `IsZeroSeq`, `IsSuperlinearSeq`, `IsAffineSeq`, `SatisfiesTrichotomy`: the three asymptotic
  regimes along a progression of `BoolPoly`-valued sequences.
- `iterPoly`, `classifyPoly`, `activeMonomials`, `DepRel`: symbolic iteration, 3-class stability,
  and active dependency graph of a `BoolPoly` polynomial system.

## Main results

- `depRel_iterPoly_subset`: active dependencies of `iterPoly H R` lie in the reflexive-transitive
  closure of the single-step active dependency relation.
- `boolPoly_eval_trichotomy`: applying one additional polynomial map `G` preserves the Zero /
  Superlinear / Affine trichotomy after shifting the starting index.
-/

public section

namespace Papers.arxiv_2608_24262

universe q

/-- Iterative evaluation of a polynomial system `F : Q → MvPolynomial Q BoolPoly` from `w₀`. -/
noncomputable def iterPolyVec {Q : Type q} (F : Q → MvPolynomial Q BoolPoly)
    (w₀ : Q → BoolPoly) : ℕ → Q → BoolPoly
  | 0, r => w₀ r
  | j + 1, r => MvPolynomial.eval (iterPolyVec F w₀ j) (F r)

theorem iterPolyVec_zero {Q : Type q} (F : Q → MvPolynomial Q BoolPoly)
    (w₀ : Q → BoolPoly) (r : Q) :
    iterPolyVec F w₀ 0 r = w₀ r := by rfl

theorem iterPolyVec_succ {Q : Type q} (F : Q → MvPolynomial Q BoolPoly)
    (w₀ : Q → BoolPoly) (j : ℕ) (r : Q) :
    iterPolyVec F w₀ (j + 1) r = MvPolynomial.eval (iterPolyVec F w₀ j) (F r) := by rfl

/-- The sequence `f : ℕ → BoolPoly` is identically zero. -/
def IsZeroSeq (f : ℕ → BoolPoly) : Prop :=
  ∀ t : ℕ, f t = 0

/-- The sequence `f : ℕ → BoolPoly` is eventually nonzero with superlinear maximum degree. -/
def IsSuperlinearSeq (f : ℕ → BoolPoly) : Prop :=
  ∀ C : ℕ, ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → f t ≠ 0 ∧ C * t < polyHi (f t)

/-- The sequence `f : ℕ → BoolPoly` is nonzero with exact affine `polyHi` and `polyLo`. -/
def IsAffineSeq (f : ℕ → BoolPoly) : Prop :=
  ∃ aH bH aL bL : ℕ, ∀ t : ℕ,
    f t ≠ 0 ∧ polyHi (f t) = aH * t + bH ∧ polyLo (f t) = aL * t + bL

/-- A `BoolPoly`-valued sequence satisfies the Zero / Superlinear / Affine trichotomy. -/
def SatisfiesTrichotomy (f : ℕ → BoolPoly) : Prop :=
  IsZeroSeq f ∨ IsSuperlinearSeq f ∨ IsAffineSeq f

theorem isZeroSeq_iff (f : ℕ → BoolPoly) : IsZeroSeq f ↔ ∀ t : ℕ, f t = 0 := Iff.rfl

theorem isSuperlinearSeq_iff (f : ℕ → BoolPoly) :
    IsSuperlinearSeq f ↔ ∀ C : ℕ, ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → f t ≠ 0 ∧ C * t < polyHi (f t) :=
  Iff.rfl

theorem isAffineSeq_iff (f : ℕ → BoolPoly) :
    IsAffineSeq f ↔ ∃ aH bH aL bL : ℕ, ∀ t : ℕ,
      f t ≠ 0 ∧ polyHi (f t) = aH * t + bH ∧ polyLo (f t) = aL * t + bL :=
  Iff.rfl

theorem satisfiesTrichotomy_iff (f : ℕ → BoolPoly) :
    SatisfiesTrichotomy f ↔ IsZeroSeq f ∨ IsSuperlinearSeq f ∨ IsAffineSeq f :=
  Iff.rfl

/-! ### Polynomial iteration, 3-class classification, and active monomials -/

/-- `n`-fold substitution iterate of `F : Q → MvPolynomial Q BoolPoly`. -/
noncomputable def iterPoly {Q : Type q} (F : Q → MvPolynomial Q BoolPoly) :
    ℕ → Q → MvPolynomial Q BoolPoly
  | 0, r => MvPolynomial.X r
  | n + 1, r => MvPolynomial.bind₁ F (iterPoly F n r)

theorem iterPoly_zero {Q : Type q} (F : Q → MvPolynomial Q BoolPoly) (r : Q) :
    iterPoly F 0 r = MvPolynomial.X r := by rfl

theorem iterPoly_succ {Q : Type q} (F : Q → MvPolynomial Q BoolPoly) (n : ℕ) (r : Q) :
    iterPoly F (n + 1) r = MvPolynomial.bind₁ F (iterPoly F n r) := by rfl

theorem eval_iterPoly {Q : Type q} (F : Q → MvPolynomial Q BoolPoly)
    (w₀ : Q → BoolPoly) (n j : ℕ) (r : Q) :
    MvPolynomial.eval (iterPolyVec F w₀ j) (iterPoly F n r) = iterPolyVec F w₀ (j + n) r := by
  induction n generalizing j with
  | zero => simp [iterPoly_zero]
  | succ n ih =>
    rw [iterPoly_succ]
    have hbind : MvPolynomial.eval (iterPolyVec F w₀ j) (MvPolynomial.bind₁ F (iterPoly F n r)) =
        MvPolynomial.eval (fun s ↦ MvPolynomial.eval (iterPolyVec F w₀ j) (F s))
          (iterPoly F n r) :=
      MvPolynomial.eval₂Hom_bind₁ (RingHom.id BoolPoly) (iterPolyVec F w₀ j) F (iterPoly F n r)
    rw [hbind]
    have hstep : (fun s ↦ MvPolynomial.eval (iterPolyVec F w₀ j) (F s)) =
        iterPolyVec F w₀ (j + 1) := funext fun _ ↦ rfl
    rw [hstep, ih (j + 1), Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]

theorem iterPoly_mul {Q : Type q} (F : Q → MvPolynomial Q BoolPoly) (P R : ℕ) (r : Q) :
    iterPoly F (P * R) r = iterPoly (iterPoly F P) R r := by
  have hadd : ∀ a b s, iterPoly F (a + b) s =
      MvPolynomial.bind₁ (iterPoly F b) (iterPoly F a s) := by
    intro a b
    induction b with
    | zero =>
      intro s
      have h0 : iterPoly F 0 = MvPolynomial.X := funext (iterPoly_zero F)
      rw [add_zero, h0, MvPolynomial.bind₁_X_left]; rfl
    | succ b ihb =>
      intro s
      rw [← Nat.add_assoc, iterPoly_succ, ihb s, MvPolynomial.bind₁_bind₁]
      rfl
  induction R with
  | zero => simp [iterPoly_zero]
  | succ R ih =>
    rw [Nat.mul_succ, hadd (P * R) P r, ih, iterPoly_succ]

/-- 3-element classification of a `BoolPoly`: `0` (zero), `1` (constant `1`), `2` (`polyHi ≥ 1`). -/
noncomputable def classifyPoly (p : BoolPoly) : Fin 3 := by
  classical
  exact if p = 0 then 0 else if polyHi p = 0 then 1 else 2

theorem classifyPoly_eq_zero_iff (p : BoolPoly) : classifyPoly p = 0 ↔ p = 0 := by
  classical
  dsimp only [classifyPoly]
  split_ifs with h0 h1 <;> simp [h0]

theorem classifyPoly_eq_one_iff (p : BoolPoly) : classifyPoly p = 1 ↔ p = 1 := by
  classical
  dsimp only [classifyPoly]
  split_ifs with h0 h1
  · constructor
    · intro h; exact absurd h (by decide)
    · intro hp; rw [hp] at h0; exact absurd h0 one_ne_zero
  · constructor
    · intro _; exact eq_one_of_ne_zero_of_polyHi_eq_zero h0 h1
    · intro _; rfl
  · constructor
    · intro h; exact absurd h (by decide)
    · intro hp; subst hp; exact absurd polyHi_one h1

theorem classifyPoly_eq_two_iff (p : BoolPoly) :
    classifyPoly p = 2 ↔ p ≠ 0 ∧ 1 ≤ polyHi p := by
  classical
  dsimp only [classifyPoly]
  split_ifs with h0 h1
  · constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨hp, _⟩; exact absurd h0 hp
  · constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨_, hge⟩; omega
  · constructor
    · intro _; exact ⟨h0, by omega⟩
    · intro _; rfl

private lemma classifyPoly_add_congr {p₁ p₂ q₁ q₂ : BoolPoly}
    (hp : classifyPoly p₁ = classifyPoly p₂) (hq : classifyPoly q₁ = classifyPoly q₂) :
    classifyPoly (p₁ + q₁) = classifyPoly (p₂ + q₂) := by
  have hzero : p₁ + q₁ = 0 ↔ p₂ + q₂ = 0 := by
    rw [boolPoly_add_eq_zero_iff, boolPoly_add_eq_zero_iff,
      ← classifyPoly_eq_zero_iff, ← classifyPoly_eq_zero_iff,
      ← classifyPoly_eq_zero_iff, ← classifyPoly_eq_zero_iff, hp, hq]
  have hhi0 : polyHi (p₁ + q₁) = 0 ↔ polyHi (p₂ + q₂) = 0 := by
    have hp0 : polyHi p₁ = 0 ↔ polyHi p₂ = 0 := by
      have h2 := congrArg (· = 2) hp
      simp only [classifyPoly_eq_two_iff] at h2
      constructor <;> intro h
      · by_contra hne
        have : p₂ ≠ 0 := fun hz ↦ hne (by rw [hz]; exact polyHi_zero)
        have hlt := h2.mpr ⟨this, by omega⟩
        omega
      · by_contra hne
        have : p₁ ≠ 0 := fun hz ↦ hne (by rw [hz]; exact polyHi_zero)
        have hlt := h2.mp ⟨this, by omega⟩
        omega
    have hq0 : polyHi q₁ = 0 ↔ polyHi q₂ = 0 := by
      have h2 := congrArg (· = 2) hq
      simp only [classifyPoly_eq_two_iff] at h2
      constructor <;> intro h
      · by_contra hne
        have : q₂ ≠ 0 := fun hz ↦ hne (by rw [hz]; exact polyHi_zero)
        have hlt := h2.mpr ⟨this, by omega⟩
        omega
      · by_contra hne
        have : q₁ ≠ 0 := fun hz ↦ hne (by rw [hz]; exact polyHi_zero)
        have hlt := h2.mp ⟨this, by omega⟩
        omega
    rw [polyHi_add, polyHi_add, Nat.max_eq_zero_iff, Nat.max_eq_zero_iff, hp0, hq0]
  classical
  dsimp only [classifyPoly]
  by_cases h : p₁ + q₁ = 0
  · simp only [h, hzero.mp h, ↓reduceIte]
  · have h' : p₂ + q₂ ≠ 0 := fun hz ↦ h (hzero.mpr hz)
    simp only [h, h', ↓reduceIte]
    by_cases hh : polyHi (p₁ + q₁) = 0
    · simp only [hh, hhi0.mp hh, ↓reduceIte]
    · have hh' : polyHi (p₂ + q₂) ≠ 0 := fun hz ↦ hh (hhi0.mpr hz)
      simp only [hh, hh', ↓reduceIte]

private lemma classifyPoly_mul_congr {p₁ p₂ q₁ q₂ : BoolPoly}
    (hp : classifyPoly p₁ = classifyPoly p₂) (hq : classifyPoly q₁ = classifyPoly q₂) :
    classifyPoly (p₁ * q₁) = classifyPoly (p₂ * q₂) := by
  have hp0 : p₁ = 0 ↔ p₂ = 0 := by
    rw [← classifyPoly_eq_zero_iff, ← classifyPoly_eq_zero_iff, hp]
  have hq0 : q₁ = 0 ↔ q₂ = 0 := by
    rw [← classifyPoly_eq_zero_iff, ← classifyPoly_eq_zero_iff, hq]
  have hzero : p₁ * q₁ = 0 ↔ p₂ * q₂ = 0 := by
    rw [boolPoly_mul_eq_zero_iff, boolPoly_mul_eq_zero_iff, hp0, hq0]
  classical
  dsimp only [classifyPoly]
  by_cases h : p₁ * q₁ = 0
  · simp only [h, hzero.mp h, ↓reduceIte]
  · have h' : p₂ * q₂ ≠ 0 := fun hz ↦ h (hzero.mpr hz)
    have hp1_ne : p₁ ≠ 0 := fun hz ↦ h (by rw [hz, zero_mul])
    have hq1_ne : q₁ ≠ 0 := fun hz ↦ h (by rw [hz, mul_zero])
    have hp2_ne : p₂ ≠ 0 := fun hz ↦ hp1_ne (hp0.mpr hz)
    have hq2_ne : q₂ ≠ 0 := fun hz ↦ hq1_ne (hq0.mpr hz)
    have hp1 : polyHi p₁ = 0 ↔ polyHi p₂ = 0 := by
      have h1 := congrArg (· = 1) hp
      simp only [classifyPoly_eq_one_iff] at h1
      constructor <;> intro hz
      · have : p₁ = 1 := eq_one_of_ne_zero_of_polyHi_eq_zero hp1_ne hz
        rw [h1.mp this]; exact polyHi_one
      · have : p₂ = 1 := eq_one_of_ne_zero_of_polyHi_eq_zero hp2_ne hz
        rw [h1.mpr this]; exact polyHi_one
    have hq1 : polyHi q₁ = 0 ↔ polyHi q₂ = 0 := by
      have h1 := congrArg (· = 1) hq
      simp only [classifyPoly_eq_one_iff] at h1
      constructor <;> intro hz
      · have : q₁ = 1 := eq_one_of_ne_zero_of_polyHi_eq_zero hq1_ne hz
        rw [h1.mp this]; exact polyHi_one
      · have : q₂ = 1 := eq_one_of_ne_zero_of_polyHi_eq_zero hq2_ne hz
        rw [h1.mpr this]; exact polyHi_one
    have hhi0 : polyHi (p₁ * q₁) = 0 ↔ polyHi (p₂ * q₂) = 0 := by
      rw [polyHi_mul hp1_ne hq1_ne, polyHi_mul hp2_ne hq2_ne, Nat.add_eq_zero_iff,
        Nat.add_eq_zero_iff, hp1, hq1]
    simp only [h, h', ↓reduceIte]
    by_cases hh : polyHi (p₁ * q₁) = 0
    · simp only [hh, hhi0.mp hh, ↓reduceIte]
    · have hh' : polyHi (p₂ * q₂) ≠ 0 := fun hz ↦ hh (hhi0.mpr hz)
      simp only [hh, hh', ↓reduceIte]

theorem classifyPoly_eval_congr {Q : Type q} (P : MvPolynomial Q BoolPoly)
    {v₁ v₂ : Q → BoolPoly} (hv : ∀ r : Q, classifyPoly (v₁ r) = classifyPoly (v₂ r)) :
    classifyPoly (MvPolynomial.eval v₁ P) = classifyPoly (MvPolynomial.eval v₂ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq =>
    rw [map_add, map_add]
    exact classifyPoly_add_congr ihp ihq
  | mul_X p r ihp =>
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    exact classifyPoly_mul_congr ihp (hv r)

/-! ### Monomial evaluation identities in `BoolPoly` -/

theorem eval_mvPoly_eq_sum {Q : Type q} (v : Q → BoolPoly) (P : MvPolynomial Q BoolPoly) :
    MvPolynomial.eval v P =
      ∑ μ ∈ P.support, P.coeff μ * ∏ r ∈ μ.support, (v r) ^ (μ r) := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  congr 1

theorem boolPoly_sum_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → BoolPoly) :
    (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, boolPoly_add_eq_zero_iff, ih]
    simp

theorem boolPoly_prod_ne_zero {ι : Type*} (s : Finset ι) (f : ι → BoolPoly)
    (hf : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ne_eq, boolPoly_mul_eq_zero_iff]
    push Not
    exact ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

theorem polyHi_sum_eq_sup {ι : Type*} (s : Finset ι) (f : ι → BoolPoly) :
    polyHi (∑ i ∈ s, f i) = s.sup (fun i ↦ polyHi (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyHi_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, polyHi_add, ih]

theorem polyLo_sum_eq_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → BoolPoly)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    polyLo (∑ i ∈ s, f i) = s.inf' hs (fun i ↦ polyLo (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs_ne : s.Nonempty
    · have hsum_ne : (∑ i ∈ s, f i) ≠ 0 := by
        intro h0
        rcases hs_ne with ⟨b, hb⟩
        exact hf b (Finset.mem_insert_of_mem hb) ((boolPoly_sum_eq_zero_iff s f).mp h0 b hb)
      rw [Finset.sum_insert ha, Finset.inf'_insert hs_ne,
        polyLo_add (hf a (Finset.mem_insert_self a s)) hsum_ne,
        ih hs_ne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      simp

theorem polyHi_prod {ι : Type*} (s : Finset ι) (f : ι → BoolPoly)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    polyHi (∏ i ∈ s, f i) = ∑ i ∈ s, polyHi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyHi_one]
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      polyHi_mul (hf a (Finset.mem_insert_self a s)) (boolPoly_prod_ne_zero s f hf'), ih hf']

theorem polyLo_prod {ι : Type*} (s : Finset ι) (f : ι → BoolPoly)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    polyLo (∏ i ∈ s, f i) = ∑ i ∈ s, polyLo (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyLo_one]
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      polyLo_mul (hf a (Finset.mem_insert_self a s)) (boolPoly_prod_ne_zero s f hf'), ih hf']

theorem monomial_eval_ne_zero {Q : Type q} {P : MvPolynomial Q BoolPoly} {v : Q → BoolPoly}
    {μ : Q →₀ ℕ} (hμ : μ ∈ P.support) (hv : ∀ r ∈ μ.support, v r ≠ 0) :
    P.coeff μ * ∏ r ∈ μ.support, (v r) ^ (μ r) ≠ 0 := by
  rw [ne_eq, boolPoly_mul_eq_zero_iff]
  push Not
  refine ⟨MvPolynomial.mem_support_iff.mp hμ, boolPoly_prod_ne_zero _ _ fun r hr ↦ ?_⟩
  exact boolPoly_pow_ne_zero (hv r hr) (μ r)

theorem monomial_eval_eq_zero {Q : Type q} {P : MvPolynomial Q BoolPoly} {v : Q → BoolPoly}
    {μ : Q →₀ ℕ} {r : Q} (hr : r ∈ μ.support) (hvr : v r = 0) :
    P.coeff μ * ∏ s ∈ μ.support, (v s) ^ (μ s) = 0 := by
  have hpow0 : (v r) ^ (μ r) = 0 := by
    have hpos : μ r ≠ 0 := Finsupp.mem_support_iff.mp hr
    rw [hvr, zero_pow hpos]
  rw [Finset.prod_eq_zero hr hpow0, mul_zero]

/-- Active monomials of `H r` relative to a zero-set `Z₀`. -/
noncomputable def activeMonomials {Q : Type q} [DecidableEq Q]
    (H : Q → MvPolynomial Q BoolPoly) (Z₀ : Finset Q) (r : Q) : Finset (Q →₀ ℕ) := by
  classical
  exact (H r).support.filter (fun μ ↦ ∀ s ∈ μ.support, s ∉ Z₀)

theorem mem_activeMonomials_iff {Q : Type q} [DecidableEq Q]
    (H : Q → MvPolynomial Q BoolPoly) (Z₀ : Finset Q) (r : Q) (μ : Q →₀ ℕ) :
    μ ∈ activeMonomials H Z₀ r ↔ μ ∈ (H r).support ∧ ∀ s ∈ μ.support, s ∉ Z₀ := by
  classical
  simp [activeMonomials]

theorem eval_mvPoly_eq_sum_active {Q : Type q} [DecidableEq Q]
    (H : Q → MvPolynomial Q BoolPoly) (r : Q) (v : Q → BoolPoly) (Z₀ : Finset Q)
    (hZ₀ : ∀ s : Q, s ∈ Z₀ ↔ v s = 0) :
    MvPolynomial.eval v (H r) =
      ∑ μ ∈ activeMonomials H Z₀ r,
        (H r).coeff μ * ∏ s ∈ μ.support, (v s) ^ (μ s) := by
  classical
  rw [eval_mvPoly_eq_sum]
  symm
  refine Finset.sum_subset (fun μ hμ ↦ ((mem_activeMonomials_iff H Z₀ r μ).mp hμ).1)
    fun μ hμ hnot ↦ ?_
  rw [mem_activeMonomials_iff] at hnot
  push Not at hnot
  rcases hnot hμ with ⟨s, hs, hsZ⟩
  exact monomial_eval_eq_zero hs ((hZ₀ s).mp hsZ)

theorem polyHi_monomial_eval {Q : Type q} {P : MvPolynomial Q BoolPoly} {v : Q → BoolPoly}
    {μ : Q →₀ ℕ} (hμ : μ ∈ P.support) (hv : ∀ r ∈ μ.support, v r ≠ 0) :
    polyHi (P.coeff μ * ∏ r ∈ μ.support, (v r) ^ (μ r)) =
      polyHi (P.coeff μ) + ∑ r ∈ μ.support, μ r * polyHi (v r) := by
  have hc_ne : P.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
  have hp_ne : (∏ r ∈ μ.support, (v r) ^ (μ r)) ≠ 0 :=
    boolPoly_prod_ne_zero _ _ fun r hr ↦ boolPoly_pow_ne_zero (hv r hr) (μ r)
  rw [polyHi_mul hc_ne hp_ne,
    polyHi_prod _ _ (fun r hr ↦ boolPoly_pow_ne_zero (hv r hr) (μ r))]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ polyHi_pow (hv r hr) (μ r)

theorem polyLo_monomial_eval {Q : Type q} {P : MvPolynomial Q BoolPoly} {v : Q → BoolPoly}
    {μ : Q →₀ ℕ} (hμ : μ ∈ P.support) (hv : ∀ r ∈ μ.support, v r ≠ 0) :
    polyLo (P.coeff μ * ∏ r ∈ μ.support, (v r) ^ (μ r)) =
      polyLo (P.coeff μ) + ∑ r ∈ μ.support, μ r * polyLo (v r) := by
  have hc_ne : P.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
  have hp_ne : (∏ r ∈ μ.support, (v r) ^ (μ r)) ≠ 0 :=
    boolPoly_prod_ne_zero _ _ fun r hr ↦ boolPoly_pow_ne_zero (hv r hr) (μ r)
  rw [polyLo_mul hc_ne hp_ne,
    polyLo_prod _ _ (fun r hr ↦ boolPoly_pow_ne_zero (hv r hr) (μ r))]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ polyLo_pow (hv r hr) (μ r)

/-! ### Active dependency relation and closure under iteration -/

/-- Active dependency relation on the positive-degree states `Zpos`. -/
def DepRel {Q : Type q} [DecidableEq Q] (H : Q → MvPolynomial Q BoolPoly)
    (Z₀ Zpos : Finset Q) (u v : Q) : Prop :=
  u ∈ Zpos ∧ v ∈ Zpos ∧ ∃ μ ∈ activeMonomials H Z₀ u, v ∈ μ.support

theorem depRel_iff {Q : Type q} [DecidableEq Q] (H : Q → MvPolynomial Q BoolPoly)
    (Z₀ Zpos : Finset Q) (u v : Q) :
    DepRel H Z₀ Zpos u v ↔
      u ∈ Zpos ∧ v ∈ Zpos ∧ ∃ μ ∈ activeMonomials H Z₀ u, v ∈ μ.support :=
  Iff.rfl

/-- If `v` is nonzero outside `Z₀`, equals `0` on `Z₀`, equals `1` on `Z₁`, and has `polyHi ≥ 1`
on `Zpos`, then for any `H` preserving this 3-class partition, `DepRel (iterPoly H R)` is
contained in the reflexive-transitive closure of `DepRel H`. -/
theorem depRel_iterPoly_subset {Q : Type q} [DecidableEq Q]
    (H : Q → MvPolynomial Q BoolPoly) (v : Q → BoolPoly) (Z₀ Zpos : Finset Q)
    (hZ₀ : ∀ r, r ∈ Z₀ ↔ v r = 0)
    (hZpos : ∀ r, r ∈ Zpos ↔ v r ≠ 0 ∧ 1 ≤ polyHi (v r))
    (hpres : ∀ r, classifyPoly (MvPolynomial.eval v (H r)) = classifyPoly (v r))
    (R : ℕ) :
    ∀ {u w : Q}, DepRel (iterPoly H R) Z₀ Zpos u w →
      Relation.ReflTransGen (DepRel H Z₀ Zpos) u w := by
  classical
  have hH_no_active_Z₀ : ∀ s ∈ Z₀, activeMonomials H Z₀ s = ∅ := by
    intro s hs
    rw [Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    have h0 : MvPolynomial.eval v (H s) = 0 := by
      rw [← classifyPoly_eq_zero_iff, hpres s, classifyPoly_eq_zero_iff]
      exact (hZ₀ s).mp hs
    rw [eval_mvPoly_eq_sum_active H s v Z₀ hZ₀] at h0
    have hterm0 := (boolPoly_sum_eq_zero_iff _ _).mp h0 μ hμ
    have hμ' := (mem_activeMonomials_iff H Z₀ s μ).mp hμ
    have hμ_nz : ∀ t ∈ μ.support, v t ≠ 0 := fun t ht hvt ↦
      hμ'.2 t ht ((hZ₀ t).mpr hvt)
    exact monomial_eval_ne_zero hμ'.1 hμ_nz hterm0
  have hH_no_Zpos_from_Z₁ : ∀ s : Q, s ∉ Z₀ → s ∉ Zpos →
      ∀ μ ∈ activeMonomials H Z₀ s, ∀ w ∈ μ.support, w ∉ Zpos := by
    intro s hs0 hspos μ hμ w hw hwpos
    have h1 : MvPolynomial.eval v (H s) = 1 := by
      have hvs_ne : v s ≠ 0 := fun h ↦ hs0 ((hZ₀ s).mpr h)
      have hvs_hi : polyHi (v s) = 0 := by
        by_contra hne; exact hspos ((hZpos s).mpr ⟨hvs_ne, by omega⟩)
      have hvs1 : v s = 1 := eq_one_of_ne_zero_of_polyHi_eq_zero hvs_ne hvs_hi
      rw [← classifyPoly_eq_one_iff, hpres s, classifyPoly_eq_one_iff]
      exact hvs1
    have hhi0 : polyHi (MvPolynomial.eval v (H s)) = 0 := by rw [h1]; exact polyHi_one
    rw [eval_mvPoly_eq_sum_active H s v Z₀ hZ₀, polyHi_sum_eq_sup] at hhi0
    have hterm_le : polyHi ((H s).coeff μ * ∏ t ∈ μ.support, (v t) ^ (μ t)) ≤ 0 := by
      rw [← hhi0]
      exact Finset.le_sup
        (f := fun μ ↦ polyHi ((H s).coeff μ * ∏ t ∈ μ.support, (v t) ^ (μ t))) hμ
    have hμ' := (mem_activeMonomials_iff H Z₀ s μ).mp hμ
    have hμ_nz : ∀ t ∈ μ.support, v t ≠ 0 := fun t ht hvt ↦
      hμ'.2 t ht ((hZ₀ t).mpr hvt)
    rw [polyHi_monomial_eval hμ'.1 hμ_nz] at hterm_le
    have hge1 : 1 ≤ μ w * polyHi (v w) := by
      have hw1 : 1 ≤ μ w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
      have hw2 : 1 ≤ polyHi (v w) := ((hZpos w).mp hwpos).2
      exact Nat.mul_pos hw1 hw2
    have hsum_ge : μ w * polyHi (v w) ≤ ∑ t ∈ μ.support, μ t * polyHi (v t) :=
      Finset.single_le_sum (f := fun t ↦ μ t * polyHi (v t)) (fun _ _ ↦ Nat.zero_le _) hw
    omega
  have hbind_step : ∀ (P : MvPolynomial Q BoolPoly) (μ : Q →₀ ℕ),
      μ ∈ (MvPolynomial.bind₁ H P).support → (∀ t ∈ μ.support, t ∉ Z₀) →
      ∃ ν ∈ P.support, (∀ s ∈ ν.support, s ∉ Z₀) ∧
        ∀ w ∈ μ.support, ∃ s ∈ ν.support, ∃ η ∈ activeMonomials H Z₀ s, w ∈ η.support := by
    intro P μ hμ hμ_act
    have hexp : MvPolynomial.bind₁ H P =
        ∑ ν ∈ P.support, MvPolynomial.C (P.coeff ν) * ∏ s ∈ ν.support, (H s) ^ (ν s) := by
      conv_lhs => rw [MvPolynomial.as_sum P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun s _ ↦ by rw [map_pow, MvPolynomial.bind₁_X_right]
    rw [hexp] at hμ
    have hcoeff_ne : (∑ ν ∈ P.support, MvPolynomial.C (P.coeff ν) *
        ∏ s ∈ ν.support, (H s) ^ (ν s)).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    have hex_ν : ∃ ν ∈ P.support,
        (MvPolynomial.C (P.coeff ν) * ∏ s ∈ ν.support, (H s) ^ (ν s)).coeff μ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hcoeff_ne
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero hall
    rcases hex_ν with ⟨ν, hν, hν_coeff⟩
    have hprod_mem : ∀ (T : Finset Q) (e : Q → ℕ) (σ : Q →₀ ℕ),
        (∏ s ∈ T, (H s) ^ (e s)).coeff σ ≠ 0 → (∀ t ∈ σ.support, t ∉ Z₀) →
        (∀ s ∈ T, e s ≠ 0 → s ∉ Z₀) ∧
          ∀ w ∈ σ.support, ∃ s ∈ T, e s ≠ 0 ∧
            ∃ η ∈ activeMonomials H Z₀ s, w ∈ η.support := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro e σ hσ _
        rw [Finset.prod_empty, MvPolynomial.coeff_one] at hσ
        split_ifs at hσ with h0
        · subst h0; simp
        · exact absurd rfl hσ
      | insert a T ha ihT =>
        intro e σ hσ hσ_act
        rw [Finset.prod_insert ha, MvPolynomial.coeff_mul] at hσ
        have hex_pair : ∃ ab ∈ Finset.antidiagonal σ,
            ((H a) ^ (e a)).coeff ab.1 * (∏ s ∈ T, (H s) ^ (e s)).coeff ab.2 ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hσ (Finset.sum_eq_zero hall)
        rcases hex_pair with ⟨⟨σ₁, σ₂⟩, hadd, hpair_ne⟩
        have hσ_eq : σ₁ + σ₂ = σ := Finset.mem_antidiagonal.mp hadd
        have h1_ne : ((H a) ^ (e a)).coeff σ₁ ≠ 0 := fun h ↦ hpair_ne (by rw [h, zero_mul])
        have h2_ne : (∏ s ∈ T, (H s) ^ (e s)).coeff σ₂ ≠ 0 :=
          fun h ↦ hpair_ne (by rw [h, mul_zero])
        have hσ₁_act : ∀ t ∈ σ₁.support, t ∉ Z₀ := fun t ht ↦ by
          refine hσ_act t ?_
          rw [Finsupp.mem_support_iff, ← hσ_eq, Finsupp.add_apply]
          have hpos : σ₁ t ≠ 0 := Finsupp.mem_support_iff.mp ht
          omega
        have hσ₂_act : ∀ t ∈ σ₂.support, t ∉ Z₀ := fun t ht ↦ by
          refine hσ_act t ?_
          rw [Finsupp.mem_support_iff, ← hσ_eq, Finsupp.add_apply]
          have hpos : σ₂ t ≠ 0 := Finsupp.mem_support_iff.mp ht
          omega
        have hpow_lem : ∀ (m : ℕ) (τ : Q →₀ ℕ),
            ((H a) ^ m).coeff τ ≠ 0 → (∀ t ∈ τ.support, t ∉ Z₀) →
            (m ≠ 0 → a ∉ Z₀) ∧
              ∀ w ∈ τ.support, m ≠ 0 ∧ ∃ η ∈ activeMonomials H Z₀ a, w ∈ η.support := by
          intro m
          induction m with
          | zero =>
            intro τ hτ _
            rw [pow_zero, MvPolynomial.coeff_one] at hτ
            split_ifs at hτ with h0
            · subst h0; simp
            · exact absurd rfl hτ
          | succ m ihm =>
            intro τ hτ hτ_act
            rw [pow_succ, MvPolynomial.coeff_mul] at hτ
            have hex_p : ∃ ab ∈ Finset.antidiagonal τ,
                ((H a) ^ m).coeff ab.1 * (H a).coeff ab.2 ≠ 0 := by
              by_contra hall; push Not at hall; exact hτ (Finset.sum_eq_zero hall)
            rcases hex_p with ⟨⟨τ₁, τ₂⟩, hadd', hp_ne⟩
            have hτ_eq : τ₁ + τ₂ = τ := Finset.mem_antidiagonal.mp hadd'
            have hτ1_ne : ((H a) ^ m).coeff τ₁ ≠ 0 := fun h ↦ hp_ne (by rw [h, zero_mul])
            have hτ2_ne : (H a).coeff τ₂ ≠ 0 := fun h ↦ hp_ne (by rw [h, mul_zero])
            have hτ1_act : ∀ t ∈ τ₁.support, t ∉ Z₀ := fun t ht ↦ by
              refine hτ_act t ?_
              rw [Finsupp.mem_support_iff, ← hτ_eq, Finsupp.add_apply]
              have hpos : τ₁ t ≠ 0 := Finsupp.mem_support_iff.mp ht; omega
            have hτ2_act : ∀ t ∈ τ₂.support, t ∉ Z₀ := fun t ht ↦ by
              refine hτ_act t ?_
              rw [Finsupp.mem_support_iff, ← hτ_eq, Finsupp.add_apply]
              have hpos : τ₂ t ≠ 0 := Finsupp.mem_support_iff.mp ht; omega
            have hτ2_mem : τ₂ ∈ activeMonomials H Z₀ a :=
              (mem_activeMonomials_iff H Z₀ a τ₂).mpr
                ⟨MvPolynomial.mem_support_iff.mpr hτ2_ne, hτ2_act⟩
            have ha_notZ₀ : a ∉ Z₀ := fun haZ ↦ by
              have hemp := hH_no_active_Z₀ a haZ
              rw [hemp] at hτ2_mem
              exact Finset.notMem_empty _ hτ2_mem
            refine ⟨fun _ ↦ ha_notZ₀, fun w hw ↦ ⟨Nat.succ_ne_zero m, ?_⟩⟩
            have hw_sum : τ₁ w + τ₂ w ≠ 0 := by
              rw [← Finsupp.add_apply, hτ_eq]; exact Finsupp.mem_support_iff.mp hw
            by_cases hw2 : τ₂ w ≠ 0
            · exact ⟨τ₂, hτ2_mem, Finsupp.mem_support_iff.mpr hw2⟩
            · have hw1 : w ∈ τ₁.support := Finsupp.mem_support_iff.mpr (by omega)
              exact ((ihm τ₁ hτ1_ne hτ1_act).2 w hw1).2
        have ha_res := hpow_lem (e a) σ₁ h1_ne hσ₁_act
        have hT_res := ihT e σ₂ h2_ne hσ₂_act
        refine ⟨fun s hs hes ↦ ?_, fun w hw ↦ ?_⟩
        · rcases Finset.mem_insert.mp hs with rfl | hsT
          · exact ha_res.1 hes
          · exact hT_res.1 s hsT hes
        · have hw_sum : σ₁ w + σ₂ w ≠ 0 := by
            rw [← Finsupp.add_apply, hσ_eq]; exact Finsupp.mem_support_iff.mp hw
          by_cases hw1 : σ₁ w ≠ 0
          · rcases ha_res.2 w (Finsupp.mem_support_iff.mpr hw1) with ⟨hea, η, hη, hwη⟩
            exact ⟨a, Finset.mem_insert_self a T, hea, η, hη, hwη⟩
          · rcases hT_res.2 w (Finsupp.mem_support_iff.mpr (by omega)) with
              ⟨s, hsT, hes, η, hη, hwη⟩
            exact ⟨s, Finset.mem_insert_of_mem hsT, hes, η, hη, hwη⟩
    rw [MvPolynomial.coeff_C_mul] at hν_coeff
    have hprod_ne : (∏ s ∈ ν.support, (H s) ^ (ν s)).coeff μ ≠ 0 :=
      fun h ↦ hν_coeff (by rw [h, mul_zero])
    rcases hprod_mem ν.support ν μ hprod_ne hμ_act with ⟨hν_act, hw_hit⟩
    refine ⟨ν, hν, fun s hs ↦ hν_act s hs (Finsupp.mem_support_iff.mp hs), fun w hw ↦ ?_⟩
    rcases hw_hit w hw with ⟨s, hs, _, η, hη, hwη⟩
    exact ⟨s, hs, η, hη, hwη⟩
  induction R with
  | zero =>
    intro u w ⟨hu, hw, μ, hμ, hwμ⟩
    have hμ_supp : μ ∈ (MvPolynomial.X u : MvPolynomial Q BoolPoly).support :=
      ((mem_activeMonomials_iff (iterPoly H 0) Z₀ u μ).mp hμ).1
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hμ_supp
    subst hμ_supp
    have : w = u := by
      have := Finsupp.mem_support_iff.mp hwμ
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at this
      exact this rfl
    subst this
    exact Relation.ReflTransGen.refl
  | succ R ih =>
    intro u w ⟨hu, hw, μ, hμ, hwμ⟩
    have hμ' := (mem_activeMonomials_iff (iterPoly H (R + 1)) Z₀ u μ).mp hμ
    rcases hbind_step (iterPoly H R u) μ hμ'.1 hμ'.2 with ⟨ν, hν_supp, hν_act, hw_hit⟩
    rcases hw_hit w hwμ with ⟨s, hsν, η, hη, hwη⟩
    have hs_notZ₀ : s ∉ Z₀ := hν_act s hsν
    have hs_inZpos : s ∈ Zpos := by
      by_contra hs_notZpos
      exact hH_no_Zpos_from_Z₁ s hs_notZ₀ hs_notZpos η hη w hwη hw
    have hν_mem : ν ∈ activeMonomials (iterPoly H R) Z₀ u :=
      (mem_activeMonomials_iff (iterPoly H R) Z₀ u ν).mpr ⟨hν_supp, hν_act⟩
    exact Relation.ReflTransGen.tail (ih ⟨hu, hs_inZpos, ν, hν_mem, hsν⟩)
      ⟨hs_inZpos, hw, η, hη, hwη⟩

/-! ### Superlinear growth helper -/

theorem exists_pow_two_gt_linear (C M : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → C * ((k + 1) * M) < 2 ^ k := by
  have hquad : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h4 : k < 4
      · have hk4 : k = 3 := by omega
        subst hk4; decide
      · have ih' := ih (by omega)
        have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
        calc (k + 1) * (k + 1) ≤ 2 * (k * k) := hstep
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih'
          _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  refine ⟨max 4 (2 * C * M + 1), fun k hk ↦ ?_⟩
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
  have hk_big : 2 * C * M + 1 ≤ k := le_trans (le_max_right _ _) hk
  have h1 : C * ((k + 1) * M) < k * k := by nlinarith
  exact lt_of_lt_of_le h1 (hquad k hk4)

/-! ### 1-Step Transfer Lemma (`boolPoly_eval_trichotomy`) -/

/-- Evaluating any polynomial map `G : Q → MvPolynomial Q BoolPoly` on a finite family of
`BoolPoly` sequences satisfying the Zero / Superlinear / Affine trichotomy yields (after shifting
the index by a finite offset `T₀`) a family satisfying the exact same trichotomy. -/
theorem boolPoly_eval_trichotomy {Q : Type q} [Finite Q]
    (G : Q → MvPolynomial Q BoolPoly) (w : ℕ → Q → BoolPoly)
    (hw : ∀ r : Q, SatisfiesTrichotomy (fun t ↦ w t r)) :
    ∃ T₀ : ℕ, ∀ q : Q,
      SatisfiesTrichotomy (fun t ↦ MvPolynomial.eval (w (T₀ + t)) (G q)) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hT_ex : ∀ r : Q, ∃ T : ℕ,
      (IsZeroSeq (fun t ↦ w t r)) ∨
      (IsSuperlinearSeq (fun t ↦ w t r) ∧ ∀ t, T ≤ t → w t r ≠ 0 ∧ 1 * t < polyHi (w t r)) ∨
      (IsAffineSeq (fun t ↦ w t r)) := by
    intro r
    rcases hw r with h0 | hSup | hAff
    · exact ⟨0, Or.inl h0⟩
    · rcases hSup 1 with ⟨T, hT⟩
      exact ⟨T, Or.inr (Or.inl ⟨hSup, hT⟩)⟩
    · exact ⟨0, Or.inr (Or.inr hAff)⟩
  choose Tr hTr using hT_ex
  let T₁ : ℕ := Finset.univ.sup Tr
  let Z₀ : Finset Q := Finset.univ.filter (fun r ↦ IsZeroSeq (fun t ↦ w t r))
  have hZ₀_iff : ∀ t, T₁ ≤ t → ∀ r, r ∈ Z₀ ↔ w t r = 0 := by
    intro t ht r
    have hTr_le : Tr r ≤ t := le_trans (Finset.le_sup (f := Tr) (Finset.mem_univ r)) ht
    constructor
    · intro hr; exact (Finset.mem_filter.mp hr).2 t
    · intro h0
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      rcases hTr r with hz | ⟨_, hnz⟩ | ⟨_, _, _, _, haff⟩
      · exact hz
      · exact absurd h0 (hnz t hTr_le).1
      · exact absurd h0 (haff t).1
  have haff_ex : ∀ r : Q, ∃ p : ℕ × ℕ × ℕ × ℕ,
      IsAffineSeq (fun t ↦ w t r) →
        ∀ t, w t r ≠ 0 ∧ polyHi (w t r) = p.1 * t + p.2.1 ∧
          polyLo (w t r) = p.2.2.1 * t + p.2.2.2 := by
    intro r
    by_cases h : IsAffineSeq (fun t ↦ w t r)
    · rcases h with ⟨aH, bH, aL, bL, hfit⟩
      exact ⟨(aH, bH, aL, bL), fun _ ↦ hfit⟩
    · exact ⟨(0, 0, 0, 0), fun h' ↦ absurd h' h⟩
  choose affP haffP using haff_ex
  have hper_q : ∀ q : Q, ∃ Tq : ℕ,
      SatisfiesTrichotomy (fun t ↦ MvPolynomial.eval (w (T₁ + Tq + t)) (G q)) := by
    intro q
    let Act : Finset (Q →₀ ℕ) := activeMonomials G Z₀ q
    by_cases hAct : Act = ∅
    · refine ⟨0, Or.inl fun t ↦ ?_⟩
      dsimp only
      rw [eval_mvPoly_eq_sum_active G q (w (T₁ + 0 + t)) Z₀ (hZ₀_iff _ (by omega))]
      change ∑ μ ∈ Act, _ = 0
      rw [hAct, Finset.sum_empty]
    · have hAct_ne : Act.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAct
      by_cases hSup : ∃ μ ∈ Act, ∃ r ∈ μ.support, IsSuperlinearSeq (fun t ↦ w t r)
      · rcases hSup with ⟨μ, hμ, r, hrμ, hrSup⟩
        refine ⟨0, Or.inr (Or.inl fun K ↦ ?_)⟩
        rcases hrSup K with ⟨T_K, hT_K⟩
        refine ⟨T_K, fun t ht ↦ ?_⟩
        dsimp only
        have hμ' := (mem_activeMonomials_iff G Z₀ q μ).mp hμ
        have hμ_nz : ∀ s ∈ μ.support, w (T₁ + 0 + t) s ≠ 0 := fun s hs hvs ↦
          hμ'.2 s hs ((hZ₀_iff _ (by omega) s).mpr hvs)
        have heval_ne : MvPolynomial.eval (w (T₁ + 0 + t)) (G q) ≠ 0 := by
          rw [eval_mvPoly_eq_sum_active G q (w (T₁ + 0 + t)) Z₀ (hZ₀_iff _ (by omega))]
          intro h0
          have hm0 := (boolPoly_sum_eq_zero_iff Act _).mp h0 μ hμ
          exact monomial_eval_ne_zero hμ'.1 hμ_nz hm0
        refine ⟨heval_ne, ?_⟩
        rw [eval_mvPoly_eq_sum_active G q (w (T₁ + 0 + t)) Z₀ (hZ₀_iff _ (by omega)),
          polyHi_sum_eq_sup]
        have hterm_ge : polyHi (w (T₁ + 0 + t) r) ≤
            polyHi ((G q).coeff μ * ∏ s ∈ μ.support, (w (T₁ + 0 + t) s) ^ (μ s)) := by
          rw [polyHi_monomial_eval hμ'.1 hμ_nz]
          have hr_pos : 1 ≤ μ r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrμ)
          exact le_trans (Nat.le_mul_of_pos_left _ hr_pos)
            (le_trans (Finset.single_le_sum (f := fun s ↦ μ s * polyHi (w (T₁ + 0 + t) s))
              (fun _ _ ↦ Nat.zero_le _) hrμ) (Nat.le_add_left _ _))
        have hgt := (hT_K (T₁ + 0 + t) (by omega)).2
        have hle_K : K * t ≤ K * (T₁ + 0 + t) := Nat.mul_le_mul_left K (by omega)
        exact lt_of_le_of_lt hle_K (lt_of_lt_of_le hgt (le_trans hterm_ge
          (Finset.le_sup (f := fun μ ↦
            polyHi ((G q).coeff μ * ∏ s ∈ μ.support, (w (T₁ + 0 + t) s) ^ (μ s))) hμ)))
      · push Not at hSup
        have hall_aff : ∀ μ ∈ Act, ∀ r ∈ μ.support, IsAffineSeq (fun t ↦ w t r) := by
          intro μ hμ r hrμ
          have hr_notZ₀ : r ∉ Z₀ := ((mem_activeMonomials_iff G Z₀ q μ).mp hμ).2 r hrμ
          rcases hw r with h0 | hS | hA
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h0⟩) hr_notZ₀
          · exact absurd hS (hSup μ hμ r hrμ)
          · exact hA
        let aHμ : (Q →₀ ℕ) → ℕ := fun μ ↦ ∑ r ∈ μ.support, μ r * (affP r).1
        let bHμ : (Q →₀ ℕ) → ℕ := fun μ ↦
          polyHi ((G q).coeff μ) + ∑ r ∈ μ.support, μ r * ((affP r).1 * T₁ + (affP r).2.1)
        let aLμ : (Q →₀ ℕ) → ℕ := fun μ ↦ ∑ r ∈ μ.support, μ r * (affP r).2.2.1
        let bLμ : (Q →₀ ℕ) → ℕ := fun μ ↦
          polyLo ((G q).coeff μ) + ∑ r ∈ μ.support, μ r * ((affP r).2.2.1 * T₁ + (affP r).2.2.2)
        have heval_hi : ∀ t : ℕ,
            polyHi (MvPolynomial.eval (w (T₁ + t)) (G q)) =
              Act.sup (fun μ ↦ aHμ μ * t + bHμ μ) := by
          intro t
          rw [eval_mvPoly_eq_sum_active G q (w (T₁ + t)) Z₀ (hZ₀_iff _ (by omega)),
            polyHi_sum_eq_sup]
          refine Finset.sup_congr rfl fun μ hμ ↦ ?_
          have hμ' := (mem_activeMonomials_iff G Z₀ q μ).mp hμ
          have hμ_nz : ∀ s ∈ μ.support, w (T₁ + t) s ≠ 0 := fun s hs hvs ↦
            hμ'.2 s hs ((hZ₀_iff _ (by omega) s).mpr hvs)
          rw [polyHi_monomial_eval hμ'.1 hμ_nz]
          dsimp only [aHμ, bHμ]
          rw [Finset.sum_mul, add_left_comm, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [(haffP r (hall_aff μ hμ r hr) (T₁ + t)).2.1]; ring
        have heval_lo : ∀ t : ℕ,
            polyLo (MvPolynomial.eval (w (T₁ + t)) (G q)) =
              Act.inf' hAct_ne (fun μ ↦ aLμ μ * t + bLμ μ) := by
          intro t
          rw [eval_mvPoly_eq_sum_active G q (w (T₁ + t)) Z₀ (hZ₀_iff _ (by omega))]
          rw [polyLo_sum_eq_inf' Act hAct_ne _ (fun μ hμ ↦ by
            have hμ' := (mem_activeMonomials_iff G Z₀ q μ).mp hμ
            exact monomial_eval_ne_zero hμ'.1 (fun s hs hvs ↦
              hμ'.2 s hs ((hZ₀_iff _ (by omega) s).mpr hvs)))]
          refine Finset.inf'_congr hAct_ne rfl fun μ hμ ↦ ?_
          have hμ' := (mem_activeMonomials_iff G Z₀ q μ).mp hμ
          have hμ_nz : ∀ s ∈ μ.support, w (T₁ + t) s ≠ 0 := fun s hs hvs ↦
            hμ'.2 s hs ((hZ₀_iff _ (by omega) s).mpr hvs)
          rw [polyLo_monomial_eval hμ'.1 hμ_nz]
          dsimp only [aLμ, bLμ]
          rw [Finset.sum_mul, add_left_comm, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [(haffP r (hall_aff μ hμ r hr) (T₁ + t)).2.2]; ring
        rcases sup_affine_eventually_affine Act hAct_ne aHμ bHμ with ⟨M₁, μ₁, _, hM₁⟩
        rcases inf_affine_eventually_affine Act hAct_ne aLμ bLμ with ⟨M₂, μ₂, _, hM₂⟩
        let Tq := max M₁ M₂
        refine ⟨Tq, Or.inr (Or.inr ⟨aHμ μ₁, aHμ μ₁ * Tq + bHμ μ₁, aLμ μ₂, aLμ μ₂ * Tq + bLμ μ₂,
          fun t ↦ ?_⟩)⟩
        dsimp only
        have hne : MvPolynomial.eval (w (T₁ + Tq + t)) (G q) ≠ 0 := by
          rw [eval_mvPoly_eq_sum_active G q (w (T₁ + Tq + t)) Z₀ (hZ₀_iff _ (by omega))]
          intro h0
          rcases hAct_ne with ⟨μ, hμ⟩
          have hm0 := (boolPoly_sum_eq_zero_iff Act _).mp h0 μ hμ
          have hμ' := (mem_activeMonomials_iff G Z₀ q μ).mp hμ
          exact monomial_eval_ne_zero hμ'.1 (fun s hs hvs ↦
            hμ'.2 s hs ((hZ₀_iff _ (by omega) s).mpr hvs)) hm0
        refine ⟨hne, ?_, ?_⟩
        · rw [Nat.add_assoc, heval_hi (Tq + t),
            hM₁ (Tq + t) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))]
          ring
        · rw [Nat.add_assoc, heval_lo (Tq + t),
            hM₂ (Tq + t) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))]
          ring
  choose Tq hTq using hper_q
  let T₂ : ℕ := Finset.univ.sup Tq
  refine ⟨T₁ + T₂, fun q ↦ ?_⟩
  have hTq_le : Tq q ≤ T₂ := Finset.le_sup (f := Tq) (Finset.mem_univ q)
  let δ : ℕ := T₂ - Tq q
  have hshift_eq : ∀ t : ℕ, T₁ + T₂ + t = T₁ + Tq q + (δ + t) := fun t ↦ by dsimp only [δ]; omega
  rcases hTq q with h0 | hSup | ⟨aH, bH, aL, bL, hAff⟩
  · exact Or.inl fun t ↦ by dsimp only; rw [hshift_eq t]; exact h0 (δ + t)
  · refine Or.inr (Or.inl fun K ↦ ?_)
    rcases hSup K with ⟨T_K, hT_K⟩
    refine ⟨T_K, fun t ht ↦ ?_⟩
    dsimp only
    rw [hshift_eq t]
    have hboth := hT_K (δ + t) (by omega)
    exact ⟨hboth.1, lt_of_le_of_lt (Nat.mul_le_mul_left K (by omega)) hboth.2⟩
  · refine Or.inr (Or.inr ⟨aH, aH * δ + bH, aL, aL * δ + bL, fun t ↦ ?_⟩)
    dsimp only
    rw [hshift_eq t]
    have hboth := hAff (δ + t)
    exact ⟨hboth.1, by rw [hboth.2.1]; ring, by rw [hboth.2.2]; ring⟩

end Papers.arxiv_2608_24262
