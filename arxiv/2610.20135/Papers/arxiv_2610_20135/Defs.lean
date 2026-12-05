module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Definitions for Odd Unimodal Sequences and Third-Order Mock Theta Series

Combinatorial structures for odd unimodal and odd strongly unimodal sequences of size `n`,
their counting functions `ou` and `ouStar`, generating series `ouSeries` and `ouStarSeries`,
Ramanujan's third-order mock theta functions `mockThetaF`, `mockThetaOmega`, `mockThetaNu`,
and `mockThetaPsi`, arithmetic divisor and representation functions `D3` and `r2`, the square-class
sets `S1Set`, `S2SetEps`, and `S2Set`, and the arithmetic progression parameter `RParam`.

## Main declarations

* `OddUnimodalSeq`, `ou`, `ou_zero`, `ou_one`.
* `OddStronglyUnimodalSeq`, `ouStar`, `ouStar_zero`, `ouStar_one`.
* `ouSeries`, `ouStarSeries`, `coeff_ouSeries`, `coeff_ouStarSeries`.
* `mockThetaF`, `mockThetaOmega`, `mockThetaNu`, `mockThetaPsi`, `cPsi`, `c1`, `cOmega`, `c2`.
* `chiNeg4`, `chiNeg3`, `D3`, `r2`, `S1Set`, `S2SetEps`, `S2Set`, `RParam`, `conjectureA`,
  `conjectureB`.

## Source correspondence

Section 1 (`eq:unimodal`, `eq:gf`, `setdef`, `R_{M,\ell,j}`), Section 2 (`D_3(n)`,
`f(q)`, `\omega(q)`, `\nu(q)`, `\psi(q)`, `r_2(n)`, `c_\psi`, `c_1`, `c_\omega`), Section 4
(`c_2`), and Section 5 (`con1`, `conj2`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).
-/

@[expose] public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology NumberTheorySymbols

/-! ### Odd Unimodal and Odd Strongly Unimodal Sequences -/

/-- An odd unimodal sequence of size `n`: a sequence of positive odd integers
`a₁ ≤ a₂ ≤ ... ≤ aᵣ ≤ c ≥ b₁ ≥ b₂ ≥ ... ≥ bₛ` whose entries sum to `n`. -/
@[ext]
structure OddUnimodalSeq (n : ℕ) where
  /-- Left weakly increasing wing `a₁ ≤ ... ≤ aᵣ`. -/
  left : List ℕ
  /-- Peak element `c`. -/
  peak : ℕ
  /-- Right weakly decreasing wing `b₁ ≥ ... ≥ bₛ`. -/
  right : List ℕ
  /-- Every entry in the left wing is odd (and hence positive). -/
  left_odd : ∀ x ∈ left, Odd x
  /-- The peak `c` is odd (and hence positive). -/
  peak_odd : Odd peak
  /-- Every entry in the right wing is odd (and hence positive). -/
  right_odd : ∀ x ∈ right, Odd x
  /-- The left wing is weakly increasing. -/
  left_sorted : left.Pairwise (· ≤ ·)
  /-- Every left-wing entry is at most the peak. -/
  left_le_peak : ∀ x ∈ left, x ≤ peak
  /-- The right wing is weakly decreasing. -/
  right_sorted : right.Pairwise (· ≥ ·)
  /-- Every right-wing entry is at most the peak. -/
  right_le_peak : ∀ x ∈ right, x ≤ peak
  /-- Total size equals `n`. -/
  sum_eq : left.sum + peak + right.sum = n

/-- An odd strongly unimodal sequence of size `n`: a sequence of positive odd integers
`a₁ < a₂ < ... < aᵣ < c > b₁ > b₂ > ... > bₛ` whose entries sum to `n`. -/
@[ext]
structure OddStronglyUnimodalSeq (n : ℕ) where
  /-- Left strictly increasing wing `a₁ < ... < aᵣ`. -/
  left : List ℕ
  /-- Peak element `c`. -/
  peak : ℕ
  /-- Right strictly decreasing wing `b₁ > ... > bₛ`. -/
  right : List ℕ
  /-- Every entry in the left wing is odd (and hence positive). -/
  left_odd : ∀ x ∈ left, Odd x
  /-- The peak `c` is odd (and hence positive). -/
  peak_odd : Odd peak
  /-- Every entry in the right wing is odd (and hence positive). -/
  right_odd : ∀ x ∈ right, Odd x
  /-- The left wing is strictly increasing. -/
  left_sorted : left.Pairwise (· < ·)
  /-- Every left-wing entry is strictly less than the peak. -/
  left_lt_peak : ∀ x ∈ left, x < peak
  /-- The right wing is strictly decreasing. -/
  right_sorted : right.Pairwise (· > ·)
  /-- Every right-wing entry is strictly less than the peak. -/
  right_lt_peak : ∀ x ∈ right, x < peak
  /-- Total size equals `n`. -/
  sum_eq : left.sum + peak + right.sum = n

private lemma length_le_sum_of_odd {l : List ℕ} (hl : ∀ x ∈ l, Odd x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := (hl a List.mem_cons_self).pos
    have ht := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma mem_le_sum_of_odd {l : List ℕ} (hl : ∀ x ∈ l, Odd x) {x : ℕ} (hx : x ∈ l) :
    x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · omega
    · have := ih (fun y hy ↦ hl y (List.mem_cons_of_mem a hy)) hxt
      omega

private def buildOddUnimodal? (n : ℕ)
    (p : Σ lenL : Fin (n + 1), Σ lenR : Fin (n + 1),
      (Fin lenL → Fin (n + 1)) × Fin (n + 1) × (Fin lenR → Fin (n + 1))) :
    Option (OddUnimodalSeq n) :=
  let left := List.ofFn fun i ↦ (p.2.2.1 i).1
  let peak := p.2.2.2.1.1
  let right := List.ofFn fun i ↦ (p.2.2.2.2 i).1
  if h : (∀ x ∈ left, Odd x) ∧ Odd peak ∧ (∀ x ∈ right, Odd x) ∧
      left.Pairwise (· ≤ ·) ∧ (∀ x ∈ left, x ≤ peak) ∧
      right.Pairwise (· ≥ ·) ∧ (∀ x ∈ right, x ≤ peak) ∧
      left.sum + peak + right.sum = n then
    some ⟨left, peak, right, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  else none

private lemma buildOddUnimodal?_surj (n : ℕ) :
    Function.Surjective (buildOddUnimodal? n) := by
  intro y
  rcases y with _ | s
  · refine ⟨⟨0, 0, fun i ↦ Fin.elim0 i, ⟨0, Nat.zero_lt_succ n⟩, fun i ↦ Fin.elim0 i⟩, ?_⟩
    simp [buildOddUnimodal?]
  · have hs := s.sum_eq
    have hl_len : s.left.length < n + 1 :=
      Nat.lt_succ_of_le ((length_le_sum_of_odd s.left_odd).trans (by omega))
    have hr_len : s.right.length < n + 1 :=
      Nat.lt_succ_of_le ((length_le_sum_of_odd s.right_odd).trans (by omega))
    refine ⟨⟨⟨s.left.length, hl_len⟩, ⟨s.right.length, hr_len⟩,
      (fun i ↦ ⟨s.left[i], Nat.lt_succ_of_le
        ((mem_le_sum_of_odd s.left_odd (List.getElem_mem _)).trans (by omega))⟩),
      ⟨s.peak, Nat.lt_succ_of_le (by omega)⟩,
      (fun i ↦ ⟨s.right[i], Nat.lt_succ_of_le
        ((mem_le_sum_of_odd s.right_odd (List.getElem_mem _)).trans (by omega))⟩)⟩, ?_⟩
    have hL : List.ofFn (fun i : Fin s.left.length ↦ s.left[i]) = s.left :=
      List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
    have hR : List.ofFn (fun i : Fin s.right.length ↦ s.right[i]) = s.right :=
      List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
    simp only [buildOddUnimodal?, hL, hR]
    split_ifs with h
    · rfl
    · exact absurd ⟨s.left_odd, s.peak_odd, s.right_odd, s.left_sorted, s.left_le_peak,
        s.right_sorted, s.right_le_peak, s.sum_eq⟩ h

private def buildOddStronglyUnimodal? (n : ℕ)
    (p : Σ lenL : Fin (n + 1), Σ lenR : Fin (n + 1),
      (Fin lenL → Fin (n + 1)) × Fin (n + 1) × (Fin lenR → Fin (n + 1))) :
    Option (OddStronglyUnimodalSeq n) :=
  let left := List.ofFn fun i ↦ (p.2.2.1 i).1
  let peak := p.2.2.2.1.1
  let right := List.ofFn fun i ↦ (p.2.2.2.2 i).1
  if h : (∀ x ∈ left, Odd x) ∧ Odd peak ∧ (∀ x ∈ right, Odd x) ∧
      left.Pairwise (· < ·) ∧ (∀ x ∈ left, x < peak) ∧
      right.Pairwise (· > ·) ∧ (∀ x ∈ right, x < peak) ∧
      left.sum + peak + right.sum = n then
    some ⟨left, peak, right, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  else none

private lemma buildOddStronglyUnimodal?_surj (n : ℕ) :
    Function.Surjective (buildOddStronglyUnimodal? n) := by
  intro y
  rcases y with _ | s
  · refine ⟨⟨0, 0, fun i ↦ Fin.elim0 i, ⟨0, Nat.zero_lt_succ n⟩, fun i ↦ Fin.elim0 i⟩, ?_⟩
    simp [buildOddStronglyUnimodal?]
  · have hs := s.sum_eq
    have hl_len : s.left.length < n + 1 :=
      Nat.lt_succ_of_le ((length_le_sum_of_odd s.left_odd).trans (by omega))
    have hr_len : s.right.length < n + 1 :=
      Nat.lt_succ_of_le ((length_le_sum_of_odd s.right_odd).trans (by omega))
    refine ⟨⟨⟨s.left.length, hl_len⟩, ⟨s.right.length, hr_len⟩,
      (fun i ↦ ⟨s.left[i], Nat.lt_succ_of_le
        ((mem_le_sum_of_odd s.left_odd (List.getElem_mem _)).trans (by omega))⟩),
      ⟨s.peak, Nat.lt_succ_of_le (by omega)⟩,
      (fun i ↦ ⟨s.right[i], Nat.lt_succ_of_le
        ((mem_le_sum_of_odd s.right_odd (List.getElem_mem _)).trans (by omega))⟩)⟩, ?_⟩
    have hL : List.ofFn (fun i : Fin s.left.length ↦ s.left[i]) = s.left :=
      List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
    have hR : List.ofFn (fun i : Fin s.right.length ↦ s.right[i]) = s.right :=
      List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
    simp only [buildOddStronglyUnimodal?, hL, hR]
    split_ifs with h
    · rfl
    · exact absurd ⟨s.left_odd, s.peak_odd, s.right_odd, s.left_sorted, s.left_lt_peak,
        s.right_sorted, s.right_lt_peak, s.sum_eq⟩ h

/-- Finiteness of the set of odd unimodal sequences of size `n`. -/
theorem nonempty_fintype_oddUnimodalSeq (n : ℕ) : Nonempty (Fintype (OddUnimodalSeq n)) := by
  classical
  exact ⟨Fintype.ofList (Finset.univ.toList.filterMap (buildOddUnimodal? n)) fun s ↦ by
    rw [List.mem_filterMap]
    obtain ⟨p, hp⟩ := buildOddUnimodal?_surj n (some s)
    exact ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), hp⟩⟩

/-- Finiteness of the set of odd strongly unimodal sequences of size `n`. -/
theorem nonempty_fintype_oddStronglyUnimodalSeq (n : ℕ) :
    Nonempty (Fintype (OddStronglyUnimodalSeq n)) := by
  classical
  exact ⟨Fintype.ofList (Finset.univ.toList.filterMap (buildOddStronglyUnimodal? n)) fun s ↦ by
    rw [List.mem_filterMap]
    obtain ⟨p, hp⟩ := buildOddStronglyUnimodal?_surj n (some s)
    exact ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), hp⟩⟩

noncomputable instance instFintypeOddUnimodalSeq (n : ℕ) : Fintype (OddUnimodalSeq n) :=
  Classical.choice (nonempty_fintype_oddUnimodalSeq n)

noncomputable instance instFintypeOddStronglyUnimodalSeq (n : ℕ) :
    Fintype (OddStronglyUnimodalSeq n) :=
  Classical.choice (nonempty_fintype_oddStronglyUnimodalSeq n)

/-- Number `ou(n)` of odd unimodal sequences of size `n` (with `ou(0) = 0`). -/
noncomputable def ou (n : ℕ) : ℕ := Fintype.card (OddUnimodalSeq n)

/-- Number `ou*(n)` of odd strongly unimodal sequences of size `n` (with `ou*(0) = 0`). -/
noncomputable def ouStar (n : ℕ) : ℕ := Fintype.card (OddStronglyUnimodalSeq n)

/-- `ou(0) = 0`. -/
@[simp] theorem ou_zero : ou 0 = 0 := by
  rw [ou, Fintype.card_eq_zero_iff]
  refine ⟨fun s ↦ ?_⟩
  have hp := s.peak_odd.pos
  have hs := s.sum_eq
  omega

/-- `ou*(0) = 0`. -/
@[simp] theorem ouStar_zero : ouStar 0 = 0 := by
  rw [ouStar, Fintype.card_eq_zero_iff]
  refine ⟨fun s ↦ ?_⟩
  have hp := s.peak_odd.pos
  have hs := s.sum_eq
  omega

/-- Unique odd unimodal sequence of size `1` is `[1]`. -/
theorem ou_one : ou 1 = 1 := by
  rw [ou, Fintype.card_eq_one_iff]
  refine ⟨⟨[], 1, [], by simp, odd_one, by simp, List.Pairwise.nil, by simp,
    List.Pairwise.nil, by simp, rfl⟩, fun s ↦ ?_⟩
  have hp := s.peak_odd.pos
  have hs := s.sum_eq
  have hl : s.left = [] := List.length_eq_zero_iff.mp (by
    have := length_le_sum_of_odd s.left_odd; omega)
  have hr : s.right = [] := List.length_eq_zero_iff.mp (by
    have := length_le_sum_of_odd s.right_odd; omega)
  ext <;> simp_all

/-- Unique odd strongly unimodal sequence of size `1` is `[1]`. -/
theorem ouStar_one : ouStar 1 = 1 := by
  rw [ouStar, Fintype.card_eq_one_iff]
  refine ⟨⟨[], 1, [], by simp, odd_one, by simp, List.Pairwise.nil, by simp,
    List.Pairwise.nil, by simp, rfl⟩, fun s ↦ ?_⟩
  have hp := s.peak_odd.pos
  have hs := s.sum_eq
  have hl : s.left = [] := List.length_eq_zero_iff.mp (by
    have := length_le_sum_of_odd s.left_odd; omega)
  have hr : s.right = [] := List.length_eq_zero_iff.mp (by
    have := length_le_sum_of_odd s.right_odd; omega)
  ext <;> simp_all

/-! ### Generating Functions and Third-Order Mock Theta Series -/

/-- Ordinary generating function `OU(q) = ∑_{n ≥ 0} ou(n) q^n`. -/
noncomputable def ouSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (ou n : R)

/-- Ordinary generating function `OU*(q) = ∑_{n ≥ 0} ou*(n) q^n`. -/
noncomputable def ouStarSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (ouStar n : R)

lemma ouSeries_def (R : Type*) [CommRing R] :
    ouSeries R = PowerSeries.mk fun n ↦ (ou n : R) := rfl

lemma ouStarSeries_def (R : Type*) [CommRing R] :
    ouStarSeries R = PowerSeries.mk fun n ↦ (ouStar n : R) := rfl

@[simp, grind =] theorem coeff_ouSeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (ouSeries R) = (ou n : R) := by
  rw [ouSeries_def, coeff_mk]

@[simp, grind =] theorem coeff_ouStarSeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (ouStarSeries R) = (ouStar n : R) := by
  rw [ouStarSeries_def, coeff_mk]

@[simp] theorem constantCoeff_ouSeries (R : Type*) [CommRing R] :
    constantCoeff (ouSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ouSeries, ou_zero, Nat.cast_zero]

@[simp] theorem constantCoeff_ouStarSeries (R : Type*) [CommRing R] :
    constantCoeff (ouStarSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ouStarSeries, ouStar_zero, Nat.cast_zero]

/-- Ramanujan's third-order mock theta function `f(q) = ∑_{n ≥ 0} q^{n^2} / (-q; q)_n^2`. -/
noncomputable def mockThetaF (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, (X : R⟦X⟧) ^ (n ^ 2) * Ring.inverse (qPochhammer (-X : R⟦X⟧) X n ^ 2)

/-- Ramanujan's third-order mock theta function
`ω(q) = ∑_{n ≥ 0} q^{2n(n+1)} / (q; q^2)_{n+1}^2`. -/
noncomputable def mockThetaOmega (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
    Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2)

/-- Ramanujan's third-order mock theta function `ν(q) = ∑_{n ≥ 0} (q; q^2)_n (-q)^n`. -/
noncomputable def mockThetaNu (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, qPochhammer (X : R⟦X⟧) (X ^ 2) n * (-X : R⟦X⟧) ^ n

/-- Ramanujan's third-order mock theta function `ψ(q) = ∑_{n ≥ 1} q^{n^2} / (q; q^2)_n`. -/
noncomputable def mockThetaPsi (R : Type*) [CommRing R] [TopologicalSpace R] : R⟦X⟧ :=
  ∑' n : ℕ, if n = 0 then 0 else (X : R⟦X⟧) ^ (n ^ 2) *
    Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) n)

/-- Fourier coefficient `c_ψ(n) := [q^n](ψ(q))`. -/
noncomputable def cPsi (n : ℕ) : ℤ :=
  let _ : TopologicalSpace ℤ := ⊥
  coeff n (mockThetaPsi ℤ)

/-- Fourier coefficient `c_1(n) := [q^n]((q^2; q^2)_∞^3 / (q)_∞^2)`. -/
noncomputable def c1 (n : ℕ) : ℤ :=
  coeff n (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
    Ring.inverse (pentagonalSeries ℤ ^ 2))

/-- Fourier coefficient `c_ω(n) := [q^n](q ω(q))`. -/
noncomputable def cOmega (n : ℕ) : ℤ :=
  let _ : TopologicalSpace ℤ := ⊥
  coeff n ((X : ℤ⟦X⟧) * mockThetaOmega ℤ)

/-- Fourier coefficient `c_2(n) := [q^n]((q)_∞ (q^4; q^4)_∞)`. -/
noncomputable def c2 (n : ℕ) : ℤ :=
  coeff n (pentagonalSeries ℤ * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ))

/-! ### Arithmetic Functions, Square-Class Sets, and Progression Parameters -/

/-- Kronecker character `χ_{-4}(d) = (-4 / d)` for positive integers `d`. -/
def chiNeg4 (d : ℕ) : ℤ :=
  if d % 2 = 0 then 0 else if d % 4 = 1 then 1 else -1

/-- Kronecker character `χ_{-3}(d) = (-3 / d)` for positive integers `d`. -/
def chiNeg3 (d : ℕ) : ℤ :=
  if d % 3 = 0 then 0 else if d % 3 = 1 then 1 else -1

/-- Twisted divisor sum `D_3(n) = ∑_{d ∣ n} χ_{-3}(d)`. -/
def D3 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, chiNeg3 d

/-- Number `r_2(n)` of integer representations `n = n₁^2 + n₂^2`. -/
def r2 (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)).card

/-- Set `S_1 := {2 m^2 : m ∈ ℕ}`. -/
def S1Set : Set ℕ := {k : ℕ | ∃ m : ℕ, 0 < m ∧ k = 2 * m ^ 2}

/-- Set `S_2^{[ε]} := {ε p^{4k+1} m^2 : (-2/p) = -1, k ∈ ℕ_0, p ∤ m, m ∈ ℕ}` for `ε ∈ {1, 2}`. -/
def S2SetEps (ε : ℕ) : Set ℕ :=
  {n : ℕ | ∃ (p k m : ℕ), p.Prime ∧ J(-2 | p) = -1 ∧ ¬ p ∣ m ∧ 0 < m ∧
    n = ε * p ^ (4 * k + 1) * m ^ 2}

/-- Combined set `S_2 := S_2^{[1]} ∪ S_2^{[2]}`. -/
def S2Set : Set ℕ := S2SetEps 1 ∪ S2SetEps 2

/-- Progression offset `R_{M, ℓ, j} := 2 M^2 ℓ j + (2 M^2 ℓ^2 + 1) / 3`. -/
def RParam (M l j : ℕ) : ℕ :=
  2 * M ^ 2 * l * j + (2 * M ^ 2 * l ^ 2 + 1) / 3

/-- Conjecture 1 of Section 5 (`\label{con1}`): existence of an arithmetic progression
`A_α n + B_α` (`A_α, B_α ≥ 1`) along which `ou(A_α n + B_α) ≡ 0 (mod 2^α)` for all `n ≥ 0`,
given `α ≥ 3`. -/
def conjectureA (α : ℕ) : Prop :=
  3 ≤ α → ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, 2 ^ α ∣ ou (A * n + B)

lemma conjectureA_def (α : ℕ) :
    conjectureA α ↔
      (3 ≤ α → ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, 2 ^ α ∣ ou (A * n + B)) := Iff.rfl

/-- Conjecture B of Section 5 (`\label{conj2}`): for every `α ≥ 3`, there is no arithmetic
progression `C_α n + D_α` (`C_α, D_α ≥ 1`) along which `ou*(C_α n + D_α) ≡ 0 (mod 2^α)` for all
`n ≥ 0`. -/
def conjectureB : Prop :=
  ∀ α : ℕ, 3 ≤ α → ¬ ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ ∀ n : ℕ, 2 ^ α ∣ ouStar (C * n + D)

lemma conjectureB_def :
    conjectureB ↔
      ∀ α : ℕ, 3 ≤ α → ¬ ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ ∀ n : ℕ, 2 ^ α ∣ ouStar (C * n + D) :=
  Iff.rfl

lemma mockThetaF_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaF R =
      ∑' n : ℕ, (X : R⟦X⟧) ^ (n ^ 2) * Ring.inverse (qPochhammer (-X : R⟦X⟧) X n ^ 2) := rfl

lemma mockThetaOmega_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaOmega R =
      ∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2) := rfl

lemma mockThetaNu_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaNu R = ∑' n : ℕ, qPochhammer (X : R⟦X⟧) (X ^ 2) n * (-X : R⟦X⟧) ^ n := rfl

lemma mockThetaPsi_def (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaPsi R =
      ∑' n : ℕ, if n = 0 then 0 else (X : R⟦X⟧) ^ (n ^ 2) *
        Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) n) := rfl

lemma cPsi_def (n : ℕ) :
    cPsi n = let _ : TopologicalSpace ℤ := ⊥; coeff n (mockThetaPsi ℤ) := rfl

lemma c1_def (n : ℕ) :
    c1 n = coeff n (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
      Ring.inverse (pentagonalSeries ℤ ^ 2)) := rfl

lemma cOmega_def (n : ℕ) :
    cOmega n = let _ : TopologicalSpace ℤ := ⊥; coeff n ((X : ℤ⟦X⟧) * mockThetaOmega ℤ) := rfl

lemma c2_def (n : ℕ) :
    c2 n = coeff n (pentagonalSeries ℤ * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) := rfl

lemma chiNeg4_def (d : ℕ) :
    chiNeg4 d = if d % 2 = 0 then 0 else if d % 4 = 1 then 1 else -1 := rfl

lemma chiNeg3_def (d : ℕ) :
    chiNeg3 d = if d % 3 = 0 then 0 else if d % 3 = 1 then 1 else -1 := rfl

lemma D3_def (n : ℕ) : D3 n = ∑ d ∈ n.divisors, chiNeg3 d := rfl

lemma r2_def (n : ℕ) :
    r2 n = ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
      fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)).card := rfl

lemma S1Set_def : S1Set = {k : ℕ | ∃ m : ℕ, 0 < m ∧ k = 2 * m ^ 2} := rfl

lemma S2SetEps_def (ε : ℕ) :
    S2SetEps ε = {n : ℕ | ∃ (p k m : ℕ), p.Prime ∧ J(-2 | p) = -1 ∧ ¬ p ∣ m ∧ 0 < m ∧
      n = ε * p ^ (4 * k + 1) * m ^ 2} := rfl

lemma S2Set_def : S2Set = S2SetEps 1 ∪ S2SetEps 2 := rfl

lemma RParam_def (M l j : ℕ) :
    RParam M l j = 2 * M ^ 2 * l * j + (2 * M ^ 2 * l ^ 2 + 1) / 3 := rfl

end Papers.arxiv_2610_20135
