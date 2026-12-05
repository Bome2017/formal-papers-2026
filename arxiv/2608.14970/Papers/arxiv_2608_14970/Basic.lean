module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Churchill, Dakota Williams, "A
   Discretization of Bertrand's Paradox", arXiv:2608.14970v1, https://arxiv.org/abs/2608.14970v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Chords of the Unit Circle, Midpoints, Roots of Unity, and Uniform Chord Probability

Foundational definitions and geometric lemmas for the discretized Bertrand paradox models in
Churchill and Williams (`arXiv:2608.14970`, Section 1):

## Main declarations

- `Chord`: non-degenerate chords $\overline{AB}$ ($A \neq B$) of the unit circle $S^1$.
- `chordLength`, `IsLongChord`, `IsShortChord`: Euclidean chord length and the inscribed
  equilateral triangle threshold $\sqrt{3}$.
- `chordMidpoint`, `chordOfMidpoint`: midpoint map on chords and the unique chord with a
  given non-origin midpoint in the open unit disk.
- `isLongChord_iff_norm_midpoint_lt_half`: characterization of long chords via $\|M\| < 1/2$.
- `nthRootsOfUnityCircle`: the finite set $R_n \subset S^1$ of $n$-th roots of unity.
- `uniformChordProb`: uniform probability of selecting a long chord from a finite sample space
  of chords.

## Source correspondence

- `pmetemplate03.tex`, Section 1 (lines 128–137), Section 2
  (line 162), Section 3 (line 236), and Section 4 (line 301).
-/

public section

namespace Papers.arxiv_2608_14970

open Complex Real Filter Topology

/-- A non-degenerate chord $\overline{AB}$ of the unit circle $S^1$, represented as an
unordered pair of distinct points on `Circle`. -/
abbrev Chord : Type := {c : Sym2 Circle // ¬ c.IsDiag}

/-- Construct the chord $\overline{AB}$ from distinct points $A, B \in S^1$. -/
@[expose] def mkChord {A B : Circle} (hAB : A ≠ B) : Chord :=
  ⟨s(A, B), by simp [hAB]⟩

theorem mkChord_symm {A B : Circle} (hAB : A ≠ B) :
    mkChord hAB.symm = mkChord hAB :=
  Subtype.ext Sym2.eq_swap

/-- The Euclidean length $|(A : \mathbb{C}) - (B : \mathbb{C})|$ of a chord $\overline{AB}$ of
the unit circle $S^1$. -/
@[expose] noncomputable def chordLength (c : Chord) : ℝ :=
  Sym2.lift ⟨fun A B : Circle ↦ dist (A : ℂ) (B : ℂ), fun _ _ ↦ dist_comm _ _⟩ c.1

@[simp]
theorem chordLength_mk {A B : Circle} (hAB : A ≠ B) :
    chordLength (mkChord hAB) = dist (A : ℂ) (B : ℂ) :=
  rfl

theorem chordLength_pos (c : Chord) : 0 < chordLength c := by
  rcases c with ⟨c, hc⟩
  induction c using Sym2.ind with
  | _ A B =>
    rw [Sym2.mk_isDiag_iff] at hc
    have hAB : (A : ℂ) ≠ (B : ℂ) := fun h ↦ hc (Subtype.ext h)
    exact dist_pos.mpr hAB

/-- A chord of $S^1$ is *long* if its length exceeds $\sqrt{3}$, the side length of an
inscribed equilateral triangle. -/
def IsLongChord (c : Chord) : Prop :=
  Real.sqrt 3 < chordLength c

/-- A chord of $S^1$ is *short* if its length is at most $\sqrt{3}$. -/
def IsShortChord (c : Chord) : Prop :=
  chordLength c ≤ Real.sqrt 3

theorem isLongChord_def (c : Chord) : IsLongChord c ↔ Real.sqrt 3 < chordLength c :=
  Iff.rfl

theorem isShortChord_def (c : Chord) : IsShortChord c ↔ chordLength c ≤ Real.sqrt 3 :=
  Iff.rfl

@[simp]
theorem isShortChord_iff_not_isLongChord (c : Chord) :
    IsShortChord c ↔ ¬ IsLongChord c :=
  not_lt.symm

theorem isLongChord_iff_sq (c : Chord) :
    IsLongChord c ↔ 3 < chordLength c ^ 2 := by
  rw [isLongChord_def]
  constructor
  · intro h
    calc (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < chordLength c ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
  · intro h
    have hpos : 0 ≤ chordLength c := le_of_lt (chordLength_pos c)
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (by norm_num) h

/-- The midpoint $\frac{A + B}{2} \in \mathbb{C}$ of a chord $\overline{AB}$ of $S^1$. -/
@[expose] noncomputable def chordMidpoint (c : Chord) : ℂ :=
  Sym2.lift ⟨fun A B : Circle ↦ ((A : ℂ) + (B : ℂ)) / 2, fun A B ↦ by ring⟩ c.1

@[simp]
theorem chordMidpoint_mk {A B : Circle} (hAB : A ≠ B) :
    chordMidpoint (mkChord hAB) = ((A : ℂ) + (B : ℂ)) / 2 :=
  rfl

private lemma complex_normSq_parallelogram (a b : ℂ) :
    Complex.normSq (a + b) + Complex.normSq (a - b) =
      2 * (Complex.normSq a + Complex.normSq b) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- Parallelogram identity relating the midpoint modulus and length of a chord of $S^1$:
$\|M\|^2 + L^2 / 4 = 1$. -/
theorem norm_chordMidpoint_sq_add_length_sq (c : Chord) :
    ‖chordMidpoint c‖ ^ 2 + chordLength c ^ 2 / 4 = 1 := by
  rcases c with ⟨c, hc⟩
  induction c using Sym2.ind with
  | _ A B =>
    change ‖((A : ℂ) + (B : ℂ)) / 2‖ ^ 2 + dist (A : ℂ) (B : ℂ) ^ 2 / 4 = 1
    rw [Complex.dist_eq, norm_div, Complex.norm_ofNat]
    have hA : Complex.normSq (A : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    have hB : Complex.normSq (B : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    have h1 : ‖(A : ℂ) + (B : ℂ)‖ ^ 2 = Complex.normSq ((A : ℂ) + (B : ℂ)) :=
      (Complex.normSq_eq_norm_sq _).symm
    have h2 : ‖(A : ℂ) - (B : ℂ)‖ ^ 2 = Complex.normSq ((A : ℂ) - (B : ℂ)) :=
      (Complex.normSq_eq_norm_sq _).symm
    rw [div_pow, h1, h2]
    have hpar := complex_normSq_parallelogram (A : ℂ) (B : ℂ)
    linarith

theorem norm_chordMidpoint_lt_one (c : Chord) : ‖chordMidpoint c‖ < 1 := by
  have hpar := norm_chordMidpoint_sq_add_length_sq c
  have hlen : 0 < chordLength c ^ 2 := sq_pos_of_pos (chordLength_pos c)
  have hsq : ‖chordMidpoint c‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (chordMidpoint c)]

/-- A chord of $S^1$ is long if and only if its midpoint has distance strictly less than $1/2$
from the origin. -/
theorem isLongChord_iff_norm_midpoint_lt_half (c : Chord) :
    IsLongChord c ↔ ‖chordMidpoint c‖ < 1 / 2 := by
  rw [isLongChord_iff_sq]
  have hpar := norm_chordMidpoint_sq_add_length_sq c
  have hnonneg : 0 ≤ ‖chordMidpoint c‖ := norm_nonneg _
  constructor
  · intro h
    have hsq : ‖chordMidpoint c‖ ^ 2 < (1 / 2) ^ 2 := by linarith
    nlinarith
  · intro h
    have hsq : ‖chordMidpoint c‖ ^ 2 < (1 / 2) ^ 2 := by nlinarith
    linarith

private lemma midpoint_endpoint_norm_eq_one {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (s : ℝ) (hs : s ^ 2 = 1) :
    ‖z + s * Real.sqrt (1 - ‖z‖ ^ 2) * Complex.I * (z / ‖z‖)‖ = 1 := by
  have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hfac :
      z + s * Real.sqrt (1 - ‖z‖ ^ 2) * Complex.I * (z / ‖z‖) =
        ((‖z‖ : ℂ) + (s * Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) * Complex.I) * (z / ‖z‖) := by
    push_cast
    field_simp [hzn]
  rw [hfac, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz0), mul_one]
  have hsq : ‖(‖z‖ : ℂ) + (s * Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) * Complex.I‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    calc ‖z‖ ^ 2 + (s * Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2
        = ‖z‖ ^ 2 + s ^ 2 * (Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2 := by ring
      _ = ‖z‖ ^ 2 + 1 * (1 - ‖z‖ ^ 2) := by rw [hs, Real.sq_sqrt h1]
      _ = 1 := by ring
  nlinarith [norm_nonneg ((‖z‖ : ℂ) + (s * Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) * Complex.I)]

private noncomputable def midpointEndpointPlus {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) : Circle :=
  ⟨z + Real.sqrt (1 - ‖z‖ ^ 2) * Complex.I * (z / ‖z‖),
    mem_sphere_zero_iff_norm.2 (by simpa using midpoint_endpoint_norm_eq_one hz0 hz1 1 (one_pow 2))⟩

private noncomputable def midpointEndpointMinus {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) : Circle :=
  ⟨z + (-1 : ℝ) * Real.sqrt (1 - ‖z‖ ^ 2) * Complex.I * (z / ‖z‖),
    mem_sphere_zero_iff_norm.2 (midpoint_endpoint_norm_eq_one hz0 hz1 (-1) (by norm_num))⟩

private lemma midpointEndpoint_ne {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    midpointEndpointPlus hz0 hz1 ≠ midpointEndpointMinus hz0 hz1 := by
  intro h
  have hval : (midpointEndpointPlus hz0 hz1 : ℂ) = (midpointEndpointMinus hz0 hz1 : ℂ) :=
    congrArg Subtype.val h
  simp only [midpointEndpointPlus, midpointEndpointMinus, ofReal_neg, ofReal_one] at hval
  have hdiff : (2 : ℂ) * Real.sqrt (1 - ‖z‖ ^ 2) * Complex.I * (z / ‖z‖) = 0 := by
    linear_combination hval
  have h1 : (2 : ℂ) ≠ 0 := two_ne_zero
  have h2 : (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z]))
  have h3 : (z / ‖z‖ : ℂ) ≠ 0 :=
    div_ne_zero hz0 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
  simp [h1, h2, Complex.I_ne_zero, h3] at hdiff

/-- The unique chord of $S^1$ whose midpoint is a given non-origin point $z$ with $\|z\| < 1$. -/
noncomputable def chordOfMidpoint (z : ℂ) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) : Chord :=
  mkChord (midpointEndpoint_ne hz0 hz1)

@[simp]
theorem chordMidpoint_chordOfMidpoint (z : ℂ) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    chordMidpoint (chordOfMidpoint z hz0 hz1) = z := by
  change ((midpointEndpointPlus hz0 hz1 : ℂ) + (midpointEndpointMinus hz0 hz1 : ℂ)) / 2 = z
  simp only [midpointEndpointPlus, midpointEndpointMinus, ofReal_neg, ofReal_one]
  ring

/-- Uniqueness of the chord of $S^1$ with a given non-origin midpoint: if two chords have the
same non-origin midpoint, they are equal. -/
theorem chordMidpoint_injOn_ne_zero {c₁ c₂ : Chord}
    (hc₁ : chordMidpoint c₁ ≠ 0) (hmid : chordMidpoint c₁ = chordMidpoint c₂) :
    c₁ = c₂ := by
  rcases c₁ with ⟨s₁, hs₁⟩
  rcases c₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ A₁ B₁ =>
    induction s₂ using Sym2.ind with
    | _ A₂ B₂ =>
      apply Subtype.ext
      dsimp only
      simp only [chordMidpoint, Sym2.lift_mk] at hc₁ hmid
      set z : ℂ := ((A₁ : ℂ) + (B₁ : ℂ)) / 2
      set w₁ : ℂ := ((A₁ : ℂ) - (B₁ : ℂ)) / 2
      set w₂ : ℂ := ((A₂ : ℂ) - (B₂ : ℂ)) / 2
      have hA₁ : (A₁ : ℂ) = z + w₁ := by simp [z, w₁]; ring
      have hB₁ : (B₁ : ℂ) = z - w₁ := by simp [z, w₁]; ring
      have hA₂ : (A₂ : ℂ) = z + w₂ := by simp [z, w₂, hmid]; ring
      have hB₂ : (B₂ : ℂ) = z - w₂ := by simp [z, w₂, hmid]; ring
      have hzw₁ : Complex.normSq (z + w₁) = 1 ∧ Complex.normSq (z - w₁) = 1 := by
        rw [← hA₁, ← hB₁, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
          Circle.norm_coe, Circle.norm_coe]
        exact ⟨one_pow 2, one_pow 2⟩
      have hzw₂ : Complex.normSq (z + w₂) = 1 ∧ Complex.normSq (z - w₂) = 1 := by
        rw [← hA₂, ← hB₂, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
          Circle.norm_coe, Circle.norm_coe]
        exact ⟨one_pow 2, one_pow 2⟩
      have horth₁ : (z * starRingEnd ℂ w₁).re = 0 := by
        have h1 := hzw₁.1
        have h2 := hzw₁.2
        rw [Complex.normSq_add] at h1
        rw [Complex.normSq_sub] at h2
        linarith
      have horth₂ : (z * starRingEnd ℂ w₂).re = 0 := by
        have h1 := hzw₂.1
        have h2 := hzw₂.2
        rw [Complex.normSq_add] at h1
        rw [Complex.normSq_sub] at h2
        linarith
      have hnormw : Complex.normSq w₁ = Complex.normSq w₂ := by
        have h1 := hzw₁.1
        have h2 := hzw₂.1
        rw [Complex.normSq_add, horth₁] at h1
        rw [Complex.normSq_add, horth₂] at h2
        linarith
      have hre1 : (w₁ * starRingEnd ℂ z).re = 0 := by
        have hconj : starRingEnd ℂ (z * starRingEnd ℂ w₁) = w₁ * starRingEnd ℂ z := by
          simp [mul_comm]
        rw [← hconj, Complex.conj_re, horth₁]
      have hre2 : (w₂ * starRingEnd ℂ z).re = 0 := by
        have hconj : starRingEnd ℂ (z * starRingEnd ℂ w₂) = w₂ * starRingEnd ℂ z := by
          simp [mul_comm]
        rw [← hconj, Complex.conj_re, horth₂]
      have hq1 : w₁ / z = (((w₁ / z).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [Complex.div_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self]
          have hmul : (w₁ * starRingEnd ℂ z).re = w₁.re * z.re + w₁.im * z.im := by
            simp [Complex.mul_re, sub_eq_add_neg]
          rw [← add_div, ← hmul, hre1, zero_div]
        · simp
      have hq2 : w₂ / z = (((w₂ / z).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [Complex.div_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self]
          have hmul : (w₂ * starRingEnd ℂ z).re = w₂.re * z.re + w₂.im * z.im := by
            simp [Complex.mul_re, sub_eq_add_neg]
          rw [← add_div, ← hmul, hre2, zero_div]
        · simp
      have him_sq : (w₁ / z).im ^ 2 = (w₂ / z).im ^ 2 := by
        have hnsq : Complex.normSq (w₁ / z) = Complex.normSq (w₂ / z) := by
          calc Complex.normSq (w₁ / z)
              = Complex.normSq w₁ / Complex.normSq z := Complex.normSq_div w₁ z
            _ = Complex.normSq w₂ / Complex.normSq z := by rw [hnormw]
            _ = Complex.normSq (w₂ / z) := (Complex.normSq_div w₂ z).symm
        rw [hq1, hq2, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
          Complex.normSq_ofReal, Complex.normSq_ofReal] at hnsq
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
      · have hw : w₁ = w₂ := by
          have : w₁ / z = w₂ / z := by rw [hq1, hq2, him]
          exact (div_left_inj₀ hc₁).mp this
        have hA : A₁ = A₂ := Subtype.ext (by rw [hA₁, hA₂, hw])
        have hB : B₁ = B₂ := Subtype.ext (by rw [hB₁, hB₂, hw])
        rw [hA, hB]
      · have hw : w₁ = -w₂ := by
          have : w₁ / z = -(w₂ / z) := by rw [hq1, hq2, him]; push_cast; ring
          rw [← neg_div] at this
          exact (div_left_inj₀ hc₁).mp this
        have hA : A₁ = B₂ := Subtype.ext (by rw [hA₁, hB₂, hw]; ring)
        have hB : B₁ = A₂ := Subtype.ext (by rw [hB₁, hA₂, hw]; ring)
        rw [hA, hB, Sym2.eq_swap]

theorem chordOfMidpoint_chordMidpoint (c : Chord) (hc : chordMidpoint c ≠ 0) :
    chordOfMidpoint (chordMidpoint c) hc (norm_chordMidpoint_lt_one c) = c :=
  chordMidpoint_injOn_ne_zero (by simp [hc]) (chordMidpoint_chordOfMidpoint _ _ _)

private noncomputable def circleRootPoint (n : ℕ) (k : Fin n) : Circle :=
  Circle.exp (2 * Real.pi * (k : ℝ) / n)

private lemma circleRootPoint_injective (n : ℕ) [NeZero n] :
    Function.Injective (circleRootPoint n) := by
  intro k₁ k₂ hk
  have h1 : Complex.exp (2 * Real.pi * (k₁ : ℝ) / n * Complex.I) =
      Complex.exp (2 * Real.pi * (k₂ : ℝ) / n * Complex.I) := by
    simpa [circleRootPoint, Circle.coe_exp] using congrArg Subtype.val hk
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  rcases h1 with ⟨m, hm⟩
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hm' : (k₁ : ℝ) / n = (k₂ : ℝ) / n + m := by
    have : ((k₁ : ℂ) / n - (k₂ : ℂ) / n - m) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination hm
    have hzero : (k₁ : ℂ) / n - (k₂ : ℂ) / n - m = 0 := (mul_eq_zero.mp this).resolve_right hpi
    have hre := congrArg Complex.re hzero
    have hcast1 : (((k₁ : ℝ) / n : ℝ) : ℂ) = (k₁ : ℂ) / n := by push_cast; rfl
    have hcast2 : (((k₂ : ℝ) / n : ℝ) : ℂ) = (k₂ : ℂ) / n := by push_cast; rfl
    rw [← hcast1, ← hcast2] at hre
    simp only [sub_re, ofReal_re, intCast_re, zero_re] at hre
    linarith
  have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) + m * n := by
    field_simp [hn] at hm'
    linarith
  have hm0 : m = 0 := by
    have hk1 : (0 : ℝ) ≤ k₁ ∧ (k₁ : ℝ) < n := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k₁.2⟩
    have hk2 : (0 : ℝ) ≤ k₂ ∧ (k₂ : ℝ) < n := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k₂.2⟩
    have hm_gt : ((-1 : ℤ) : ℝ) < m := by
      rw [Int.cast_neg, Int.cast_one]
      nlinarith
    have hm_lt : (m : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [Int.cast_one]
      nlinarith
    have hm1 : (-1 : ℤ) < m := Int.cast_lt.mp hm_gt
    have hm2 : m < (1 : ℤ) := Int.cast_lt.mp hm_lt
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul, add_zero, Nat.cast_inj] at hk_eq
  exact Fin.ext hk_eq

/-- The finite set $R_n = \{z \in S^1 : z^n = 1\}$ of $n$-th roots of unity on the unit
circle. -/
noncomputable def nthRootsOfUnityCircle (n : ℕ) : Finset Circle := by
  classical
  exact Finset.univ.image (circleRootPoint n)

theorem card_nthRootsOfUnityCircle (n : ℕ) [NeZero n] :
    (nthRootsOfUnityCircle n).card = n := by
  classical
  rw [nthRootsOfUnityCircle, Finset.card_image_of_injective _ (circleRootPoint_injective n),
    Finset.card_fin]

private lemma circleRootPoint_pow_eq_one (n : ℕ) [NeZero n] (k : Fin n) :
    ((circleRootPoint n k : Circle) : ℂ) ^ n = 1 := by
  rw [circleRootPoint, Circle.coe_exp, ← Complex.exp_nat_mul]
  have hmul : (n : ℂ) * (((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) =
      (k : ℕ) * (2 * Real.pi * Complex.I) := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    push_cast
    field_simp [hn]
  rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

theorem mem_nthRootsOfUnityCircle_iff (n : ℕ) [NeZero n] (z : Circle) :
    z ∈ nthRootsOfUnityCircle n ↔ (z : ℂ) ^ n = 1 := by
  classical
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    exact circleRootPoint_pow_eq_one n k
  · intro hzn
    let img : Finset ℂ := Finset.univ.image (fun k : Fin n ↦ ((circleRootPoint n k : Circle) : ℂ))
    have hinj : Function.Injective (fun k : Fin n ↦ ((circleRootPoint n k : Circle) : ℂ)) :=
      fun k₁ k₂ h ↦ circleRootPoint_injective n (Subtype.ext h)
    have hcard : img.card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hsub : img ⊆ (Polynomial.nthRoots n (1 : ℂ)).toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (NeZero.pos n)]
      exact circleRootPoint_pow_eq_one n k
    have hle : (Polynomial.nthRoots n (1 : ℂ)).toFinset.card ≤ n :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots n (1 : ℂ))
    have heq : img = (Polynomial.nthRoots n (1 : ℂ)).toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle)
    have hzmem : (z : ℂ) ∈ img := by
      rw [heq, Multiset.mem_toFinset, Polynomial.mem_nthRoots (NeZero.pos n)]
      exact hzn
    rcases Finset.mem_image.mp hzmem with ⟨k, _, hk⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Subtype.ext hk⟩

theorem one_mem_nthRootsOfUnityCircle (n : ℕ) [NeZero n] :
    (1 : Circle) ∈ nthRootsOfUnityCircle n := by
  rw [mem_nthRootsOfUnityCircle_iff]
  simp

theorem mul_mem_nthRootsOfUnityCircle {n : ℕ} [NeZero n] {A B : Circle}
    (hA : A ∈ nthRootsOfUnityCircle n) (hB : B ∈ nthRootsOfUnityCircle n) :
    A * B ∈ nthRootsOfUnityCircle n := by
  rw [mem_nthRootsOfUnityCircle_iff] at hA hB ⊢
  simp [mul_pow, hA, hB]

theorem inv_mem_nthRootsOfUnityCircle {n : ℕ} [NeZero n] {A : Circle}
    (hA : A ∈ nthRootsOfUnityCircle n) :
    A⁻¹ ∈ nthRootsOfUnityCircle n := by
  rw [mem_nthRootsOfUnityCircle_iff] at hA ⊢
  simp [inv_pow, hA]

/-- The uniform probability of selecting a long chord from a finite sample space $\Omega$ of
chords of $S^1$, defined via `MeasureTheory.Measure.uniformOfFinset`. -/
noncomputable def uniformChordProb (Ω : Finset Chord) : ℝ :=
  (@MeasureTheory.Measure.uniformOfFinset Chord ⊤ Ω).real {c | IsLongChord c}

theorem uniformChordProb_eq_card_div (Ω : Finset Chord) :
    uniformChordProb Ω = ((@Finset.filter _ IsLongChord (Classical.decPred _) Ω).card : ℝ) /
      Ω.card := by
  classical
  rw [uniformChordProb, MeasureTheory.measureReal_def,
    @MeasureTheory.Measure.uniformOfFinset_apply Chord ⊤ _ _ {c | IsLongChord c},
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rfl

end Papers.arxiv_2608_14970
