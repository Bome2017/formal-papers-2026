module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.Scheme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Known-Key Membership Test, Residue Counts, and Tail Bounds (`arXiv:2609.38668v1`)

Formalizes the known-key membership test, the exact `1666 / 3329` residue counting at `q = 3329`,
and the quantitative false-negative (`\eqref{eq:fn}`) and false-positive (`\eqref{eq:fp}`) tail
expressions from Section 9.2 (Proposition 9.3, `\label{prop:membership}`) of Andrea Rondelli,
*"Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice
Keys"* (`arXiv:2609.38668v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_38668`.

* **Membership predicate, counts, and margin acceptance (Section 9.2)**:
  `defaultMembershipThreshold`, `defaultMembershipThreshold_eq`, `isNearZeroOrDelta`,
  `isNearZeroOrDelta_def`, `isNearZeroOrDelta_eq_true_iff`, `isNearZeroOrDelta_iff_real_lt`,
  `membershipCount`, `membershipCount_def`, `membershipCount_le`, `membershipTest`,
  `membershipTest_def`, `membershipTest_eq_true_iff`, `membershipTest_eq_false_iff`,
  `card_nearZero_default`, `card_nearDelta_default`, `disjoint_nearZero_nearDelta_default`,
  `card_isNearZeroOrDelta_default`, `card_not_isNearZeroOrDelta_default`,
  `isNearZeroOrDelta_encode_add_of_natAbs`, `membershipCount_encBlock_eq_of_margin`,
  `membershipTest_encBlock_eq_true_of_margin`.
* **Tail expressions and numerical verifications (`\eqref{eq:fn}`, `\eqref{eq:fp}`)**:
  `rhoFnBound`, `rhoFnBound_def`, `rhoFnDefault`, `rhoFnDefault_def`, `rhoFnBound_default`,
  `rhoFnDefault_lt`, `rhoFpTail`, `rhoFpTail_def`, `rhoFpDefault`, `rhoFpDefault_def`,
  `rhoFpTail_default`, `rhoFpDefault_lt`.

## Source correspondence

* Section 9.2, Proposition 9.3 (`\label{prop:membership}`, `\eqref{eq:fn}`, `\eqref{eq:fp}`,
  lines 903–919): all membership predicates, `833` / `1666` / `1663` residue counts at `q = 3329`,
  Bernstein false-negative expression, and binomial false-positive tail verification.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2609_38668

/-! ### Section 9.2: Known-key membership test and residue counts at `q = 3329` -/

section MembershipTestAndCounts

/-- Default membership acceptance threshold `192 = 3 * 256 / 4` (Section 9.2). -/
abbrev defaultMembershipThreshold : ℕ := 192

/-- Numeric value of `defaultMembershipThreshold`. -/
theorem defaultMembershipThreshold_eq : defaultMembershipThreshold = 192 := rfl

/-- Coefficient membership predicate: `true` iff `x : ZMod q` lies within circular distance
strictly less than `q / 8` of `0` or `Δ = bitDelta q` (`8 * circDist q x 0 < q ∨ ...`). -/
def isNearZeroOrDelta (q : ℕ) (x : ZMod q) : Bool :=
  decide (8 * circDist q x 0 < q ∨ 8 * circDist q x (bitDelta q) < q)

/-- Definitional expansion of `isNearZeroOrDelta`. -/
theorem isNearZeroOrDelta_def (q : ℕ) (x : ZMod q) :
    isNearZeroOrDelta q x =
      decide (8 * circDist q x 0 < q ∨ 8 * circDist q x (bitDelta q) < q) := by rfl

/-- Characterization of `isNearZeroOrDelta q x = true`. -/
@[simp] theorem isNearZeroOrDelta_eq_true_iff (q : ℕ) (x : ZMod q) :
    isNearZeroOrDelta q x = true ↔
      8 * circDist q x 0 < q ∨ 8 * circDist q x (bitDelta q) < q := by
  rw [isNearZeroOrDelta_def, decide_eq_true_eq]

/-- Equivalence of `isNearZeroOrDelta` with the real `< q / 8` circular distance test. -/
theorem isNearZeroOrDelta_iff_real_lt (q : ℕ) (x : ZMod q) :
    isNearZeroOrDelta q x = true ↔
      (circDist q x 0 : ℝ) < (q : ℝ) / 8 ∨
        (circDist q x (bitDelta q) : ℝ) < (q : ℝ) / 8 := by
  rw [isNearZeroOrDelta_eq_true_iff]
  constructor
  · rintro (h | h)
    · left
      have hr : ((8 * circDist q x 0 : ℕ) : ℝ) < q := by exact_mod_cast h
      push_cast at hr; linarith
    · right
      have hr : ((8 * circDist q x (bitDelta q) : ℕ) : ℝ) < q := by exact_mod_cast h
      push_cast at hr; linarith
  · rintro (h | h)
    · left
      exact_mod_cast (show ((8 * circDist q x 0 : ℕ) : ℝ) < (q : ℝ) by push_cast; linarith)
    · right
      exact_mod_cast
        (show ((8 * circDist q x (bitDelta q) : ℕ) : ℝ) < (q : ℝ) by push_cast; linarith)

/-- Membership count `C_t` of residual coefficients `v - ⟨s, u⟩` within circular distance `< q / 8`
of `0` or `Δ` (Section 9.2). -/
def membershipCount (q n : ℕ) {k : ℕ} (hn : 1 ≤ n)
    (s u : Fin k → NegacyclicRing q n) (v : NegacyclicRing q n) : ℕ :=
  (Finset.univ.filter fun c : Fin n ↦
    isNearZeroOrDelta q (coeffEquiv q n hn (v - vecInner s u) c)).card

/-- Definitional expansion of `membershipCount`. -/
theorem membershipCount_def (q n : ℕ) {k : ℕ} (hn : 1 ≤ n)
    (s u : Fin k → NegacyclicRing q n) (v : NegacyclicRing q n) :
    membershipCount q n hn s u v =
      (Finset.univ.filter fun c : Fin n ↦
        isNearZeroOrDelta q (coeffEquiv q n hn (v - vecInner s u) c)).card := by rfl

/-- `membershipCount` is at most `n`. -/
theorem membershipCount_le (q n : ℕ) {k : ℕ} (hn : 1 ≤ n)
    (s u : Fin k → NegacyclicRing q n) (v : NegacyclicRing q n) :
    membershipCount q n hn s u v ≤ n := by
  rw [membershipCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- Known-key membership decision `C_t ≥ threshold` (Section 9.2). -/
def membershipTest (q n : ℕ) {k : ℕ} (hn : 1 ≤ n) (threshold : ℕ)
    (s u : Fin k → NegacyclicRing q n) (v : NegacyclicRing q n) : Bool :=
  decide (threshold ≤ membershipCount q n hn s u v)

/-- Definitional expansion of `membershipTest`. -/
theorem membershipTest_def (q n : ℕ) {k : ℕ} (hn : 1 ≤ n) (threshold : ℕ)
    (s u : Fin k → NegacyclicRing q n) (v : NegacyclicRing q n) :
    membershipTest q n hn threshold s u v =
      decide (threshold ≤ membershipCount q n hn s u v) := by rfl

/-- Characterization of `membershipTest = true`. -/
@[simp] theorem membershipTest_eq_true_iff (q n : ℕ) {k : ℕ} (hn : 1 ≤ n) (threshold : ℕ)
    (s u : Fin k → NegacyclicRing q n) (v : NegacyclicRing q n) :
    membershipTest q n hn threshold s u v = true ↔
      threshold ≤ membershipCount q n hn s u v := by
  rw [membershipTest_def, decide_eq_true_eq]

/-- Characterization of `membershipTest = false`. -/
@[simp] theorem membershipTest_eq_false_iff (q n : ℕ) {k : ℕ} (hn : 1 ≤ n) (threshold : ℕ)
    (s u : Fin k → NegacyclicRing q n) (v : NegacyclicRing q n) :
    membershipTest q n hn threshold s u v = false ↔
      membershipCount q n hn s u v < threshold := by
  rw [membershipTest_def, decide_eq_false_iff_not, not_le]

private lemma mem_Icc_zero_iff_nearZero_default (x : ZMod defaultQ) :
    8 * circDist defaultQ x 0 < defaultQ ↔
      ∃ z ∈ Finset.Icc (-416 : ℤ) 416, (z : ZMod defaultQ) = x := by
  constructor
  · intro hx
    rw [circDist_zero_right] at hx
    have hlt : 8 * (centerRep defaultQ x).natAbs < 3329 := lt_of_lt_of_eq hx defaultQ_eq
    refine ⟨centerRep defaultQ x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, centerRep_intCast _ x⟩
  · rintro ⟨z, hz, rfl⟩
    rw [Finset.mem_Icc] at hz
    rw [circDist_zero_right,
      centerRep_intCast_of_bounds (q := defaultQ) (by rw [defaultQ_eq]; omega)]
    rw [defaultQ_eq]; omega

private lemma mem_Icc_delta_iff_nearDelta_default (x : ZMod defaultQ) :
    8 * circDist defaultQ x (bitDelta defaultQ) < defaultQ ↔
      ∃ z ∈ Finset.Icc (1248 : ℤ) 2080, (z : ZMod defaultQ) = x := by
  constructor
  · intro hx
    rw [circDist_def] at hx
    have hlt : 8 * (centerRep defaultQ (x - (bitDelta defaultQ : ZMod defaultQ))).natAbs < 3329 :=
      lt_of_lt_of_eq hx defaultQ_eq
    refine ⟨1664 + centerRep defaultQ (x - (bitDelta defaultQ : ZMod defaultQ)),
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hΔ : ((1664 : ℤ) : ZMod defaultQ) = (bitDelta defaultQ : ZMod defaultQ) := by
      simp [bitDelta_default]
    rw [Int.cast_add, hΔ, centerRep_intCast]
    ring
  · rintro ⟨z, hz, rfl⟩
    rw [Finset.mem_Icc] at hz
    have hsub : (z : ZMod defaultQ) - (bitDelta defaultQ : ZMod defaultQ) =
        ((z - 1664 : ℤ) : ZMod defaultQ) := by
      rw [bitDelta_default]; push_cast; ring
    rw [circDist_def, hsub,
      centerRep_intCast_of_bounds (q := defaultQ) (by rw [defaultQ_eq]; omega)]
    rw [defaultQ_eq]; omega

/-- At `q = 3329`, the radius-`q / 8` ball around `0` contains `833` residues (in bijection with
`[-416, 416]`, Proposition 9.3 proof). -/
theorem card_nearZero_default :
    (Finset.univ.filter fun x : ZMod defaultQ ↦ 8 * circDist defaultQ x 0 < defaultQ).card =
      833 := by
  have hcard : (Finset.Icc (-416 : ℤ) 416).card = 833 := by simp [Int.card_Icc]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun z _ ↦ (z : ZMod defaultQ)) (fun z hz ↦ ?_)
    (fun z₁ hz₁ z₂ hz₂ h ↦ ?_) (fun x hx ↦ ?_)
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (mem_Icc_zero_iff_nearZero_default _).2 ⟨z, hz, rfl⟩⟩
  · rw [Finset.mem_Icc] at hz₁ hz₂
    exact intCast_inj_of_centerBounds (q := defaultQ) (by rw [defaultQ_eq]; omega)
      (by rw [defaultQ_eq]; omega) h
  · rw [Finset.mem_filter] at hx
    obtain ⟨z, hz, rfl⟩ := (mem_Icc_zero_iff_nearZero_default x).1 hx.2
    exact ⟨z, hz, rfl⟩

/-- At `q = 3329`, the radius-`q / 8` ball around `Δ = 1664` contains `833` residues (in bijection
with `[1248, 2080]`, Proposition 9.3 proof). -/
theorem card_nearDelta_default :
    (Finset.univ.filter fun x : ZMod defaultQ ↦
      8 * circDist defaultQ x (bitDelta defaultQ) < defaultQ).card = 833 := by
  have hcard : (Finset.Icc (1248 : ℤ) 2080).card = 833 := by simp [Int.card_Icc]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun z _ ↦ (z : ZMod defaultQ)) (fun z hz ↦ ?_)
    (fun z₁ hz₁ z₂ hz₂ h ↦ ?_) (fun x hx ↦ ?_)
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (mem_Icc_delta_iff_nearDelta_default _).2 ⟨z, hz, rfl⟩⟩
  · rw [Finset.mem_Icc] at hz₁ hz₂
    have hsub : ((z₁ - 1664 : ℤ) : ZMod defaultQ) = ((z₂ - 1664 : ℤ) : ZMod defaultQ) := by
      push_cast; rw [h]
    have heq := intCast_inj_of_centerBounds (q := defaultQ) (by rw [defaultQ_eq]; omega)
      (by rw [defaultQ_eq]; omega) hsub
    omega
  · rw [Finset.mem_filter] at hx
    obtain ⟨z, hz, rfl⟩ := (mem_Icc_delta_iff_nearDelta_default x).1 hx.2
    exact ⟨z, hz, rfl⟩

/-- At `q = 3329`, the radius-`q / 8` balls around `0` and `Δ = 1664` are disjoint
(Proposition 9.3 proof). -/
theorem disjoint_nearZero_nearDelta_default :
    Disjoint
      (Finset.univ.filter fun x : ZMod defaultQ ↦ 8 * circDist defaultQ x 0 < defaultQ)
      (Finset.univ.filter fun x : ZMod defaultQ ↦
        8 * circDist defaultQ x (bitDelta defaultQ) < defaultQ) := by
  rw [Finset.disjoint_left]
  intro x hx0 hxΔ
  rw [Finset.mem_filter] at hx0 hxΔ
  obtain ⟨z₁, hz₁, rfl⟩ := (mem_Icc_zero_iff_nearZero_default x).1 hx0.2
  obtain ⟨z₂, hz₂, heq⟩ := (mem_Icc_delta_iff_nearDelta_default _).1 hxΔ.2
  rw [Finset.mem_Icc] at hz₁ hz₂
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (z₂ - z₁) defaultQ).mp
      (by push_cast; rw [heq, sub_self]) with ⟨m, hm⟩
  have hpos : (0 : ℤ) < z₂ - z₁ := by omega
  have hlt : z₂ - z₁ < defaultQ := by rw [defaultQ_eq]; omega
  have hm0 : m = 0 := by nlinarith
  subst hm0; omega

/-- At `q = 3329`, exactly `1666` residues pass `isNearZeroOrDelta` (`\eqref{eq:fp}` proof). -/
theorem card_isNearZeroOrDelta_default :
    (Finset.univ.filter fun x : ZMod defaultQ ↦ isNearZeroOrDelta defaultQ x = true).card =
      1666 := by
  have hunion :
      (Finset.univ.filter fun x : ZMod defaultQ ↦ isNearZeroOrDelta defaultQ x = true) =
        (Finset.univ.filter fun x : ZMod defaultQ ↦ 8 * circDist defaultQ x 0 < defaultQ) ∪
          (Finset.univ.filter fun x : ZMod defaultQ ↦
            8 * circDist defaultQ x (bitDelta defaultQ) < defaultQ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
      isNearZeroOrDelta_eq_true_iff]
  rw [hunion, Finset.card_union_of_disjoint disjoint_nearZero_nearDelta_default,
    card_nearZero_default, card_nearDelta_default]

/-- At `q = 3329`, exactly `1663` residues fail `isNearZeroOrDelta` (`\eqref{eq:fp}` proof). -/
theorem card_not_isNearZeroOrDelta_default :
    (Finset.univ.filter fun x : ZMod defaultQ ↦ isNearZeroOrDelta defaultQ x = false).card =
      1663 := by
  have hcompl :
      (Finset.univ.filter fun x : ZMod defaultQ ↦ isNearZeroOrDelta defaultQ x = false) =
        (Finset.univ.filter fun x : ZMod defaultQ ↦ isNearZeroOrDelta defaultQ x = true)ᶜ := by
    ext x
    cases h : isNearZeroOrDelta defaultQ x <;>
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, h,
        Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true]
  rw [hcompl, Finset.card_compl, ZMod.card, card_isNearZeroOrDelta_default, defaultQ_eq]

/-- If `8 * δ.natAbs < q`, then `(if bit then Δ else 0) + δ` passes `isNearZeroOrDelta q`. -/
theorem isNearZeroOrDelta_encode_add_of_natAbs (q : ℕ) [NeZero q] (bit : Bool) (δ : ℤ)
    (hδ : 8 * δ.natAbs < q) :
    isNearZeroOrDelta q ((if bit then (bitDelta q : ZMod q) else 0) + (δ : ZMod q)) = true := by
  rw [isNearZeroOrDelta_eq_true_iff]
  cases bit
  · left
    simpa using lt_of_le_of_lt (Nat.mul_le_mul_left 8 (circDist_intCast_zero_le q δ)) hδ
  · right
    simp only [↓reduceIte]
    have hdiff : ((bitDelta q : ZMod q) + (δ : ZMod q)) - (bitDelta q : ZMod q) = (δ : ZMod q) :=
      by ring
    rw [circDist_def, hdiff, ← circDist_zero_right q (δ : ZMod q)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 8 (circDist_intCast_zero_le q δ)) hδ

/-- At `q = 3329`, if every coefficient error satisfies `|δ_c| < 417`, then `membershipCount = n`.
-/
theorem membershipCount_encBlock_eq_of_margin {n k : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing defaultQ n))
    (b : Fin k → NegacyclicRing defaultQ n)
    (s_int e_int r_int f_int : Fin k → NegacyclicIntRing n) (g_int : NegacyclicIntRing n)
    (κ μ : Fin n → Bool)
    (hb : b = A *ᵥ redModqVec defaultQ n s_int + redModqVec defaultQ n e_int)
    (hmargin : ∀ c : Fin n,
      |(intCoeffEquiv n hn (unreducedError s_int e_int r_int f_int g_int) c : ℝ)| < 417) :
    let uv := encBlock hn A b (redModqVec defaultQ n r_int) (redModqVec defaultQ n f_int)
      (redModq defaultQ n g_int) κ μ
    membershipCount defaultQ n hn (redModqVec defaultQ n s_int) uv.1 uv.2 = n := by
  intro uv
  have huniv : (Finset.univ.filter fun c : Fin n ↦
      isNearZeroOrDelta defaultQ
        (coeffEquiv defaultQ n hn (uv.2 - vecInner (redModqVec defaultQ n s_int) uv.1) c)) =
      Finset.univ := by
    rw [Finset.filter_eq_self]
    intro c _
    have hres := decResidual_eq_encode_add_error hn A b s_int e_int r_int f_int g_int κ μ hb
    dsimp only at hres
    change isNearZeroOrDelta defaultQ
      (coeffEquiv defaultQ n hn (uv.2 - vecInner (redModqVec defaultQ n s_int) uv.1) c) = true
    rw [hres, coeffEquiv_add, Pi.add_apply, coeffEquiv_encodeBitPoly, coeffEquiv_redModq]
    refine isNearZeroOrDelta_encode_add_of_natAbs defaultQ (xor (μ c) (κ c)) _ ?_
    have hcast : ((intCoeffEquiv n hn
        (unreducedError s_int e_int r_int f_int g_int) c).natAbs : ℝ) < 417 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact hmargin c
    have hlt : (intCoeffEquiv n hn
        (unreducedError s_int e_int r_int f_int g_int) c).natAbs < 417 := by
      exact_mod_cast hcast
    rw [defaultQ_eq]; omega
  rw [membershipCount_def, huniv, Finset.card_univ, Fintype.card_fin]

/-- At `q = 3329` with `threshold ≤ n`, `|δ_c| < 417` for all `c` implies `membershipTest = true`.
-/
theorem membershipTest_encBlock_eq_true_of_margin {n k : ℕ} (hn : 1 ≤ n)
    {threshold : ℕ} (hth : threshold ≤ n)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing defaultQ n))
    (b : Fin k → NegacyclicRing defaultQ n)
    (s_int e_int r_int f_int : Fin k → NegacyclicIntRing n) (g_int : NegacyclicIntRing n)
    (κ μ : Fin n → Bool)
    (hb : b = A *ᵥ redModqVec defaultQ n s_int + redModqVec defaultQ n e_int)
    (hmargin : ∀ c : Fin n,
      |(intCoeffEquiv n hn (unreducedError s_int e_int r_int f_int g_int) c : ℝ)| < 417) :
    let uv := encBlock hn A b (redModqVec defaultQ n r_int) (redModqVec defaultQ n f_int)
      (redModq defaultQ n g_int) κ μ
    membershipTest defaultQ n hn threshold (redModqVec defaultQ n s_int) uv.1 uv.2 = true := by
  intro uv
  rw [membershipTest_eq_true_iff,
    membershipCount_encBlock_eq_of_margin hn A b s_int e_int r_int f_int g_int κ μ hb hmargin]
  exact hth

end MembershipTestAndCounts

/-! ### Section 9.2: False-negative and false-positive tail bounds (`\eqref{eq:fn}`,
`\eqref{eq:fp}`) -/

section MembershipTailBounds

/-- General Bernstein false-negative bound `2 n exp(-417^2 / (2 (k n η^2 / 2 + η / 2 + η^2 417 /
3)))` (`\eqref{eq:fn}`). -/
def rhoFnBound (n k η : ℕ) : ℝ :=
  2 * (n : ℝ) * Real.exp (-(417 : ℝ) ^ 2 /
    (2 * ((k : ℝ) * (n : ℝ) * (η : ℝ) ^ 2 / 2 + (η : ℝ) / 2 + (η : ℝ) ^ 2 * 417 / 3)))

/-- Definitional expansion of `rhoFnBound`. -/
theorem rhoFnBound_def (n k η : ℕ) :
    rhoFnBound n k η =
      2 * (n : ℝ) * Real.exp (-(417 : ℝ) ^ 2 /
        (2 * ((k : ℝ) * (n : ℝ) * (η : ℝ) ^ 2 / 2 + (η : ℝ) / 2 +
          (η : ℝ) ^ 2 * 417 / 3))) := by rfl

/-- Default-parameter false-negative bound `ρ_fn = 2 * 256 * exp(-417^2 / (2 * (1537 + 4 * 417 /
3)))` (`\eqref{eq:fn}`). -/
def rhoFnDefault : ℝ :=
  2 * (defaultN : ℝ) * Real.exp (-(417 : ℝ) ^ 2 / (2 * (1537 + 4 * 417 / 3)))

/-- Definitional expansion of `rhoFnDefault`. -/
theorem rhoFnDefault_def :
    rhoFnDefault =
      2 * (defaultN : ℝ) * Real.exp (-(417 : ℝ) ^ 2 / (2 * (1537 + 4 * 417 / 3))) := by rfl

/-- Specialization of `rhoFnBound` to `(256, 3, 2)` equals `rhoFnDefault`. -/
theorem rhoFnBound_default : rhoFnBound defaultN defaultK defaultEta = rhoFnDefault := by
  rw [rhoFnBound_def, rhoFnDefault_def]
  congr 2; norm_num

/-- Numerical verification for `\eqref{eq:fn}`: `rhoFnDefault < 10 ^ (-15 : ℤ)` (paper gives
`4.66028... × 10^{-16}`). -/
theorem rhoFnDefault_lt : rhoFnDefault < (10 : ℝ) ^ (-15 : ℤ) := by
  rw [rhoFnDefault_def]
  have hlog : Real.log ((2 : ℝ) ^ (-59 : ℤ)) = -(59 : ℝ) * Real.log 2 := by
    rw [Real.log_zpow]; push_cast; ring
  have hcmp : -(417 : ℝ) ^ 2 / (2 * (1537 + 4 * 417 / 3)) < Real.log ((2 : ℝ) ^ (-59 : ℤ)) := by
    rw [hlog]
    have h2 := Real.log_two_lt_d9
    linarith
  have hexp : Real.exp (-(417 : ℝ) ^ 2 / (2 * (1537 + 4 * 417 / 3))) < (2 : ℝ) ^ (-59 : ℤ) := by
    calc Real.exp (-(417 : ℝ) ^ 2 / (2 * (1537 + 4 * 417 / 3)))
        < Real.exp (Real.log ((2 : ℝ) ^ (-59 : ℤ))) := Real.exp_lt_exp.mpr hcmp
      _ = (2 : ℝ) ^ (-59 : ℤ) := Real.exp_log (by positivity)
  have h512 : 2 * (defaultN : ℝ) * Real.exp (-(417 : ℝ) ^ 2 / (2 * (1537 + 4 * 417 / 3))) <
      2 * (defaultN : ℝ) * (2 : ℝ) ^ (-59 : ℤ) :=
    mul_lt_mul_of_pos_left hexp (by norm_num [defaultN_eq])
  exact h512.trans_le (by norm_num [defaultN_eq])

/-- Binomial tail probability `∑_{a=threshold}^n C(n, a) (|S|/q)^a (1 - |S|/q)^{n-a}` where `S` is
the set of residues in `ZMod q` passing `isNearZeroOrDelta q` (`\eqref{eq:fp}`). -/
def rhoFpTail (q n threshold : ℕ) [NeZero q] : ℝ :=
  let m := (Finset.univ.filter fun z : ZMod q ↦ isNearZeroOrDelta q z = true).card
  ∑ a ∈ Finset.Icc threshold n,
    (Nat.choose n a : ℝ) * ((m : ℝ) / q) ^ a * (((q - m : ℕ) : ℝ) / q) ^ (n - a)

/-- Definitional expansion of `rhoFpTail`. -/
theorem rhoFpTail_def (q n threshold : ℕ) [NeZero q] :
    rhoFpTail q n threshold =
      let m := (Finset.univ.filter fun z : ZMod q ↦ isNearZeroOrDelta q z = true).card
      ∑ a ∈ Finset.Icc threshold n,
        (Nat.choose n a : ℝ) * ((m : ℝ) / q) ^ a * (((q - m : ℕ) : ℝ) / q) ^ (n - a) := by rfl

/-- Default-parameter false-positive binomial tail `ρ_fp` (`\eqref{eq:fp}`). -/
def rhoFpDefault : ℝ :=
  ∑ a ∈ Finset.Icc 192 256,
    (Nat.choose 256 a : ℝ) * (1666 / 3329 : ℝ) ^ a * (1663 / 3329 : ℝ) ^ (256 - a)

/-- Definitional expansion of `rhoFpDefault`. -/
theorem rhoFpDefault_def :
    rhoFpDefault =
      ∑ a ∈ Finset.Icc 192 256,
        (Nat.choose 256 a : ℝ) * (1666 / 3329 : ℝ) ^ a * (1663 / 3329 : ℝ) ^ (256 - a) := by rfl

/-- Specialization of `rhoFpTail` at default parameters `(3329, 256, 192)` equals
`rhoFpDefault`. -/
theorem rhoFpTail_default :
    rhoFpTail defaultQ defaultN defaultMembershipThreshold = rhoFpDefault := by
  rw [rhoFpTail_def, rhoFpDefault_def, card_isNearZeroOrDelta_default,
    defaultQ_eq, defaultN_eq, defaultMembershipThreshold_eq]
  norm_num

private lemma rhoFp_term_step {a : ℕ} (ha0 : 192 ≤ a) (ha1 : a < 256) :
    (Nat.choose 256 (a + 1) : ℝ) * (1666 / 3329 : ℝ) ^ (a + 1) *
        (1663 / 3329 : ℝ) ^ (256 - (a + 1)) ≤
      (1 / 3 : ℝ) *
        ((Nat.choose 256 a : ℝ) * (1666 / 3329 : ℝ) ^ a * (1663 / 3329 : ℝ) ^ (256 - a)) := by
  have hch : (Nat.choose 256 (a + 1) : ℝ) * ((a : ℝ) + 1) =
      (Nat.choose 256 a : ℝ) * (256 - (a : ℝ)) := by
    have hnat := Nat.choose_succ_right_eq 256 a
    have hcast : ((Nat.choose 256 (a + 1) * (a + 1) : ℕ) : ℝ) =
        ((Nat.choose 256 a * (256 - a) : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [Nat.le_of_lt ha1] at hcast
    exact hcast
  have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hch' : (Nat.choose 256 (a + 1) : ℝ) =
      (Nat.choose 256 a : ℝ) * ((256 - (a : ℝ)) / ((a : ℝ) + 1)) := by
    field_simp; exact hch
  have hexp : 256 - a = (256 - (a + 1)) + 1 := by omega
  have hratio : ((256 - (a : ℝ)) / ((a : ℝ) + 1)) * (1666 / 1663 : ℝ) ≤ 1 / 3 := by
    have h1 : (a : ℝ) ≥ 192 := by exact_mod_cast ha0
    have h2 : (256 - (a : ℝ)) / ((a : ℝ) + 1) ≤ 64 / 193 := by
      rw [div_le_div_iff₀ ha_pos (by norm_num)]
      linarith
    have h3 : (64 / 193 : ℝ) * (1666 / 1663 : ℝ) ≤ 1 / 3 := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_right h2 (by norm_num)) h3
  rw [hch', hexp, pow_succ, pow_succ]
  have hterm : (Nat.choose 256 a : ℝ) * ((256 - (a : ℝ)) / ((a : ℝ) + 1)) *
      ((1666 / 3329 : ℝ) ^ a * (1666 / 3329 : ℝ)) * (1663 / 3329 : ℝ) ^ (256 - (a + 1)) =
      (((256 - (a : ℝ)) / ((a : ℝ) + 1)) * (1666 / 1663 : ℝ)) *
        ((Nat.choose 256 a : ℝ) * (1666 / 3329 : ℝ) ^ a *
          ((1663 / 3329 : ℝ) ^ (256 - (a + 1)) * (1663 / 3329 : ℝ))) := by ring
  rw [hterm]
  exact mul_le_mul_of_nonneg_right hratio (by positivity)

/-- Numerical verification for `\eqref{eq:fp}`: `rhoFpDefault < 10 ^ (-15 : ℤ)` (paper gives
`2.75003... × 10^{-16}`). -/
theorem rhoFpDefault_lt : rhoFpDefault < (10 : ℝ) ^ (-15 : ℤ) := by
  let term : ℕ → ℝ := fun a ↦
    (Nat.choose 256 a : ℝ) * (1666 / 3329 : ℝ) ^ a * (1663 / 3329 : ℝ) ^ (256 - a)
  have hpow : ∀ d : ℕ, 192 + d ≤ 256 → term (192 + d) ≤ (1 / 3 : ℝ) ^ d * term 192 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := rhoFp_term_step (a := 192 + d) (by omega) (by omega)
      have h2 := ih (by omega)
      rw [show 192 + (d + 1) = (192 + d) + 1 by omega]
      calc term ((192 + d) + 1)
          ≤ (1 / 3 : ℝ) * term (192 + d) := h1
        _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ d * term 192) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (1 / 3 : ℝ) ^ (d + 1) * term 192 := by rw [pow_succ']; ring
  have hsum : rhoFpDefault = ∑ d ∈ Finset.range 65, term (192 + d) := by
    rw [rhoFpDefault_def]
    refine Finset.sum_bij (fun a _ ↦ a - 192) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
      (fun d hd ↦ ?_) (fun a ha ↦ ?_)
    · rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at ha₁ ha₂; omega
    · rw [Finset.mem_range] at hd
      exact ⟨192 + d, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at ha
      dsimp only [term]
      rw [show 192 + (a - 192) = a by omega]
  have htail : rhoFpDefault ≤ (3 / 2 : ℝ) * term 192 := by
    rw [hsum]
    have hle : ∑ d ∈ Finset.range 65, term (192 + d) ≤
        ∑ d ∈ Finset.range 65, (1 / 3 : ℝ) ^ d * term 192 :=
      Finset.sum_le_sum fun d hd ↦ hpow d (by rw [Finset.mem_range] at hd; omega)
    have hgeom : ∑ d ∈ Finset.range 65, (1 / 3 : ℝ) ^ d ≤ 3 / 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hnonneg : 0 ≤ (1 / 3 : ℝ) ^ 65 := by positivity
      linarith
    have hterm_nn : 0 ≤ term 192 := by dsimp only [term]; positivity
    rw [← Finset.sum_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hgeom hterm_nn)
  have hchoose : Nat.choose 256 192 < 2 ^ 204 := by
    rw [← Nat.choose_symm (by decide : 192 ≤ 256), show 256 - 192 = 64 by decide]
    apply Nat.lt_of_mul_lt_mul_left (a := Nat.factorial 64)
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    decide
  have hp1 : (1666 / 3329 : ℝ) ≤ 1001 / 2000 := by norm_num
  have hp2 : (1663 / 3329 : ℝ) ≤ 1 / 2 := by norm_num
  have hterm192 : term 192 ≤ (2 ^ 204 : ℝ) * ((1001 / 2000 : ℝ) ^ 192 * (1 / 2 : ℝ) ^ 64) := by
    dsimp only [term]
    have hc : (Nat.choose 256 192 : ℝ) ≤ (2 ^ 204 : ℝ) := by exact_mod_cast hchoose.le
    have hpow1 : (1666 / 3329 : ℝ) ^ 192 ≤ (1001 / 2000 : ℝ) ^ 192 :=
      pow_le_pow_left₀ (by norm_num) hp1 192
    have hsub : 256 - 192 = 64 := by decide
    have hpow2 : (1663 / 3329 : ℝ) ^ (256 - 192) ≤ (1 / 2 : ℝ) ^ 64 := by
      rw [hsub]
      exact pow_le_pow_left₀ (by norm_num) hp2 64
    have h12 : (Nat.choose 256 192 : ℝ) * (1666 / 3329 : ℝ) ^ 192 ≤
        (2 ^ 204 : ℝ) * (1001 / 2000 : ℝ) ^ 192 :=
      mul_le_mul hc hpow1 (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
    calc (Nat.choose 256 192 : ℝ) * (1666 / 3329 : ℝ) ^ 192 * (1663 / 3329 : ℝ) ^ (256 - 192)
        ≤ ((2 ^ 204 : ℝ) * (1001 / 2000 : ℝ) ^ 192) * (1 / 2 : ℝ) ^ 64 :=
          mul_le_mul h12 hpow2 (pow_nonneg (by norm_num) _)
            (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
      _ = (2 ^ 204 : ℝ) * ((1001 / 2000 : ℝ) ^ 192 * (1 / 2 : ℝ) ^ 64) := by ring
  have h1001 : (1001 / 1000 : ℝ) ^ 192 < 5 / 4 := by norm_num
  have hp204 : (2 : ℝ) ^ 204 * ((1 / 2 : ℝ) ^ 192 * (1 / 2 : ℝ) ^ 64) = (2 : ℝ) ^ (-52 : ℤ) := by
    rw [one_div, inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_neg, ← zpow_neg, ← zpow_add₀ (two_ne_zero), ← zpow_add₀ (two_ne_zero)]
    norm_num
  have hnum_eval : (3 / 2 : ℝ) * (5 / 4 : ℝ) * (2 : ℝ) ^ (-52 : ℤ) < (10 : ℝ) ^ (-15 : ℤ) := by
    rw [show (-52 : ℤ) = -50 + -2 by omega, zpow_add₀ two_ne_zero]
    have h250 : (10 : ℝ) ^ 15 < (2 : ℝ) ^ 50 := by
      have h10 : (10 : ℝ) ^ 3 < (2 : ℝ) ^ 10 := by norm_num
      have h5 := pow_lt_pow_left₀ h10 (by positivity) (by decide : 5 ≠ 0)
      simpa [← pow_mul] using h5
    have hinv : (2 : ℝ) ^ (-50 : ℤ) < (10 : ℝ) ^ (-15 : ℤ) := by
      rw [zpow_neg, zpow_neg]
      exact inv_strictAnti₀ (by positivity) h250
    have hconst : (3 / 2 : ℝ) * (5 / 4 : ℝ) * (2 : ℝ) ^ (-2 : ℤ) < 1 := by norm_num
    calc (3 / 2 : ℝ) * (5 / 4 : ℝ) * ((2 : ℝ) ^ (-50 : ℤ) * (2 : ℝ) ^ (-2 : ℤ))
        = ((3 / 2 : ℝ) * (5 / 4 : ℝ) * (2 : ℝ) ^ (-2 : ℤ)) * (2 : ℝ) ^ (-50 : ℤ) := by ring
      _ ≤ 1 * (2 : ℝ) ^ (-50 : ℤ) :=
          mul_le_mul_of_nonneg_right hconst.le (by positivity)
      _ < 1 * (10 : ℝ) ^ (-15 : ℤ) :=
          mul_lt_mul_of_pos_left hinv zero_lt_one
      _ = (10 : ℝ) ^ (-15 : ℤ) := one_mul _
  have hnum : (3 / 2 : ℝ) * ((2 ^ 204 : ℝ) * ((1001 / 2000 : ℝ) ^ 192 * (1 / 2 : ℝ) ^ 64)) <
      (10 : ℝ) ^ (-15 : ℤ) := by
    have hsplit : (1001 / 2000 : ℝ) ^ 192 = (1001 / 1000 : ℝ) ^ 192 * (1 / 2 : ℝ) ^ 192 := by ring
    calc (3 / 2 : ℝ) * ((2 ^ 204 : ℝ) * ((1001 / 2000 : ℝ) ^ 192 * (1 / 2 : ℝ) ^ 64))
        = (3 / 2 : ℝ) * (1001 / 1000 : ℝ) ^ 192 *
            ((2 : ℝ) ^ 204 * ((1 / 2 : ℝ) ^ 192 * (1 / 2 : ℝ) ^ 64)) := by
          rw [hsplit]; ring
      _ = (3 / 2 : ℝ) * (1001 / 1000 : ℝ) ^ 192 * (2 : ℝ) ^ (-52 : ℤ) := by rw [hp204]
      _ < (3 / 2 : ℝ) * (5 / 4 : ℝ) * (2 : ℝ) ^ (-52 : ℤ) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1001 (by norm_num)) (by positivity)
      _ < (10 : ℝ) ^ (-15 : ℤ) := hnum_eval
  exact htail.trans_lt ((mul_le_mul_of_nonneg_left hterm192 (by norm_num)).trans_lt hnum)

end MembershipTailBounds

end Papers.arxiv_2609_38668

end
