module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoro Okubo, Yuzuri Kashiwagi, Nobumitsu
   Niida, "Recursive Patterns in the Chocolate Game", arXiv:2602.20182,
   https://arxiv.org/abs/2602.20182. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20182.SierpinskiOctahedron

import Mathlib.Data.Nat.Bitwise

/-!
# Similarity of Horizontal Cross-Sections of the Sierpinski Octahedron

This module formalizes Theorem 5.2 in Section 5 (*Self-Similar Structure and Cellular Automata*) of
Tomoro Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida, *"Recursive Patterns in the Chocolate Game"*
(`arXiv:2602.20182`), proved in Lean under standard Lean axioms.

## Mathematical Overview

1. **Affine Embedding and Symmetries (`phiMap`, `reflectZ`, `pattern_pow_two_eq_box`)**:
   - The `45°`-rotated affine map `phiMap n m : ℝ² → ℝ³` maps `[0, m]²` onto the horizontal
     plane `{z = 1 - m / 2 ^ n}` with exact Euclidean scaling `Real.sqrt 2 / 2 ^ n`
     (`dist_phiMap`).
   - Vertical reflection `reflectZ` preserves `sierpinskiOctahedron n`
     (`reflectZ_image_sierpinskiOctahedron`).
   - For powers of two, `pattern (2 ^ n) (2 ^ n)` fills the square `[0, 2 ^ n]²`
     (`pattern_pow_two_eq_box`).

2. **Similarity of Horizontal Sections (Theorem 5.2) and Proof-Step Scaling**:
   - By induction on `n` using the binary decomposition of Theorem 3.4, for `0 < m ≤ 2 ^ n`,
     `sectionH n m = phiMap n m '' pattern m m` (`sectionH_eq_image_pattern`), yielding geometric
     similarity `Set.AreSimilar (pattern m m) (sectionH n m)` (`pattern_areSimilar_sectionH`) and
     the binary cross-section decomposition `sectionH_decomposition` into four translated corner
     copies of `sectionH n s` and one central translated copy of `sectionH n t`.
   - For `m = 2 ^ k` (`k ≤ n`), `sectionH n (2 ^ k)` is congruent to
     `scaleSet (Real.sqrt 2 / 2 ^ n) (pattern (2 ^ k) (2 ^ k))` (`sectionH_pow_two_areCongruent`),
     disproving the paper's proof-step scaling `1 / 2 ^ (n - 1)` at `n = k = 1`
     (`sectionH_pow_two_not_areCongruent_paper_scale`).

## Main declarations

- `Papers.arxiv_2602_20182.phiMap`, `Papers.arxiv_2602_20182.phiMap_def`,
  `Papers.arxiv_2602_20182.dist_phiMap`, `Papers.arxiv_2602_20182.phiMap_injective`
- `Papers.arxiv_2602_20182.reflectZ`, `Papers.arxiv_2602_20182.reflectZ_involutive`,
  `Papers.arxiv_2602_20182.reflectZ_image_sierpinskiOctahedron`
- `Papers.arxiv_2602_20182.pattern_pow_two_eq_box`
- `Papers.arxiv_2602_20182.sectionH_eq_image_pattern`,
  `Papers.arxiv_2602_20182.pattern_areSimilar_sectionH`,
  `Papers.arxiv_2602_20182.sectionH_decomposition`,
  `Papers.arxiv_2602_20182.sectionH_pow_two_areCongruent`,
  `Papers.arxiv_2602_20182.sectionH_pow_two_not_areCongruent_paper_scale`,
  `Papers.arxiv_2602_20182.sierpinskiSections_nonvacuity_witness`

## Source correspondence

- `main.tex` (Section 5, lines 526–548):
  - Theorem 5.2: `phiMap`, `dist_phiMap`, `sectionH_eq_image_pattern`,
    `pattern_areSimilar_sectionH`, `sectionH_decomposition`, `sectionH_pow_two_areCongruent`.
  - Figure 4 (`H_{4,11}`): `sierpinskiSections_nonvacuity_witness`.

## Formalization Notes

- Theorem 5.2 proof (line 544) states that `H_{n, 2^k}` is congruent to
  `(1 / 2 ^ (n - 1)) R_{2^k, 2^k}`; the true scaling factor is `Real.sqrt 2 / 2 ^ n`
  (`sectionH_pow_two_areCongruent`), and `1 / 2 ^ (n - 1)` fails at `n = k = 1`
  (`sectionH_pow_two_not_areCongruent_paper_scale`).
-/

@[expose] public section

namespace Papers.arxiv_2602_20182

open Function Set

/-! ### Private Euclidean and Bitwise Helpers -/

section Helpers

private lemma vec3_eq_iff (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    (!₂[a₁, a₂, a₃] : EuclideanSpace ℝ (Fin 3)) = !₂[b₁, b₂, b₃] ↔
      a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) h
  · simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) h
  · simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma dist_vec3 (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

private lemma dist_vec2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma abs_add_abs_sub_le_one_iff (a b : ℝ) :
    |a| + |b| ≤ 1 ↔ |a + b| ≤ 1 ∧ |a - b| ≤ 1 := by
  rw [abs_le, abs_le]
  constructor
  · intro h
    rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      constructor <;> constructor <;> linarith
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;> linarith

private lemma testBit_two_mul_add (b : Bool) (a k : ℕ) :
    (2 * a + b.toNat).testBit k = match k with
      | 0 => b
      | k + 1 => a.testBit k := by
  cases k with
  | zero => cases b <;> simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_succ]
    cases b
    · simp
    · simp [show (2 * a + 1) / 2 = a by omega]

private lemma two_mul_xor_two_mul_add_one (a b : ℕ) :
    (2 * a) ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 := testBit_two_mul_add false a k
  have h2 := testBit_two_mul_add true b k
  have h3 := testBit_two_mul_add true (a ^^^ b) k
  simp only [Bool.toNat_true, Bool.toNat_false, add_zero] at h1 h2 h3
  rw [Nat.testBit_xor, h1, h2, h3]
  cases k <;> simp

private lemma two_mul_add_one_xor_two_mul (a b : ℕ) :
    (2 * a + 1) ^^^ (2 * b) = 2 * (a ^^^ b) + 1 := by
  rw [Nat.xor_comm, two_mul_xor_two_mul_add_one, Nat.xor_comm]

private lemma xor_eq_two_pow_sub_one {n u v : ℕ} (h : u + v = 2 ^ n - 1) :
    u ^^^ v = 2 ^ n - 1 := by
  induction n generalizing u v with
  | zero =>
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    subst hu hv
    rfl
  | succ n ih =>
    have hp_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by omega
    rw [hpow] at h ⊢
    rcases Nat.even_or_odd u with ⟨u', rfl⟩ | ⟨u', rfl⟩ <;>
      rcases Nat.even_or_odd v with ⟨v', rfl⟩ | ⟨v', rfl⟩
    · omega
    · have huv : u' + v' = 2 ^ n - 1 := by omega
      rw [show u' + u' = 2 * u' by ring, two_mul_xor_two_mul_add_one, ih huv]
    · have huv : u' + v' = 2 ^ n - 1 := by omega
      rw [show v' + v' = 2 * v' by ring, two_mul_add_one_xor_two_mul, ih huv]
    · omega

private lemma eq_top_of_mem_octahedron_zero_one {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ octahedron 0 1) (hz : p 2 = 1) : p = !₂[0, 0, 1] := by
  rw [mem_octahedron_iff] at hp
  simp only [PiLp.zero_apply, sub_zero, hz, abs_one] at hp
  have h0 : p 0 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p 1)])
  have h1 : p 1 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p 0)])
  ext d
  fin_cases d <;> simp [h0, h1, hz]

private lemma eq_bot_of_mem_octahedron_zero_one {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ octahedron 0 1) (hz : p 2 = -1) : p = !₂[0, 0, -1] := by
  rw [mem_octahedron_iff] at hp
  simp only [PiLp.zero_apply, sub_zero, hz, abs_neg, abs_one] at hp
  have h0 : p 0 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p 1)])
  have h1 : p 1 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p 0)])
  ext d
  fin_cases d <;> simp [h0, h1, hz]

private lemma ifs_apply_two (k : Fin 6) (p : EuclideanSpace ℝ (Fin 3)) :
    sierpinskiOctahedronIFS k p 2 = (p 2 + octVertex k 2) / 2 := by
  simp only [sierpinskiOctahedronIFS_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

private lemma vec2_zero (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl

private lemma vec2_one (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl

end Helpers

/-! ### 1. Affine Embedding, Reflection Symmetry, and Power-of-Two Box -/

section AffineAndSymmetry

/-- The canonical `45°`-rotated affine embedding `phiMap n m : ℝ² → ℝ³` mapping `[0, m]²` onto
the horizontal plane `{z = 1 - m / 2 ^ n}` with Euclidean metric scaling factor
`Real.sqrt 2 / 2 ^ n`. -/
noncomputable def phiMap (n m : ℕ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(q 0 + q 1 - m) / 2 ^ n, (q 0 - q 1) / 2 ^ n, 1 - (m : ℝ) / 2 ^ n]

/-- Definitional unfolding of `phiMap`. -/
lemma phiMap_def (n m : ℕ) (q : EuclideanSpace ℝ (Fin 2)) :
    phiMap n m q =
      !₂[(q 0 + q 1 - m) / 2 ^ n, (q 0 - q 1) / 2 ^ n, 1 - (m : ℝ) / 2 ^ n] := rfl

private lemma phiMap_coord (n m : ℕ) (q : EuclideanSpace ℝ (Fin 2)) :
    phiMap n m q 0 = (q 0 + q 1 - m) / 2 ^ n ∧
    phiMap n m q 1 = (q 0 - q 1) / 2 ^ n ∧
    phiMap n m q 2 = 1 - (m : ℝ) / 2 ^ n :=
  ⟨rfl, rfl, rfl⟩

/-- `phiMap n m` scales Euclidean distances by the exact factor `Real.sqrt 2 / 2 ^ n`. -/
theorem dist_phiMap (n m : ℕ) (q₁ q₂ : EuclideanSpace ℝ (Fin 2)) :
    dist (phiMap n m q₁) (phiMap n m q₂) = (Real.sqrt 2 / 2 ^ n) * dist q₁ q₂ := by
  rw [dist_vec3, dist_vec2]
  rcases phiMap_coord n m q₁ with ⟨a0, a1, a2⟩
  rcases phiMap_coord n m q₂ with ⟨b0, b1, b2⟩
  rw [a0, a1, a2, b0, b1, b2]
  have hsq :
      ((q₁ 0 + q₁ 1 - m) / 2 ^ n - (q₂ 0 + q₂ 1 - m) / 2 ^ n) ^ 2 +
        ((q₁ 0 - q₁ 1) / 2 ^ n - (q₂ 0 - q₂ 1) / 2 ^ n) ^ 2 +
        (1 - (m : ℝ) / 2 ^ n - (1 - (m : ℝ) / 2 ^ n)) ^ 2 =
      (2 / (2 ^ n : ℝ) ^ 2) * ((q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2) := by
    field_simp
    ring
  rw [hsq, Real.sqrt_mul (by positivity),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ n)]

/-- `phiMap n m` is injective. -/
theorem phiMap_injective (n m : ℕ) : Injective (phiMap n m) := by
  intro q₁ q₂ h
  have hd : dist (phiMap n m q₁) (phiMap n m q₂) = 0 := by rw [h, dist_self]
  rw [dist_phiMap, mul_eq_zero] at hd
  rcases hd with h0 | h0
  · exfalso
    have hpos : 0 < Real.sqrt 2 / (2 : ℝ) ^ n := by positivity
    linarith
  · exact dist_eq_zero.mp h0

/-- Vertical reflection `(x, y, z) ↦ (x, y, -z)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def reflectZ (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, -p 2]

/-- Definitional unfolding of `reflectZ`. -/
lemma reflectZ_def (p : EuclideanSpace ℝ (Fin 3)) :
    reflectZ p = !₂[p 0, p 1, -p 2] := rfl

/-- `reflectZ` is an involution. -/
theorem reflectZ_involutive : Involutive reflectZ := by
  intro p
  ext d
  fin_cases d <;> simp [reflectZ]

/-- Vertical reflection `reflectZ` maps `sierpinskiOctahedron n` onto itself. -/
theorem reflectZ_image_sierpinskiOctahedron (n : ℕ) :
    reflectZ '' sierpinskiOctahedron n = sierpinskiOctahedron n := by
  induction n with
  | zero =>
    ext p
    simp only [sierpinskiOctahedron_zero, Set.mem_image, mem_octahedron_iff,
      PiLp.zero_apply, sub_zero]
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa [reflectZ] using hq
    · intro hp
      refine ⟨reflectZ p, ?_, reflectZ_involutive p⟩
      simpa [reflectZ] using hp
  | succ n ih =>
    rw [sierpinskiOctahedron_succ]
    ext p
    simp only [Set.mem_image, Set.mem_iUnion]
    let swap45 : Fin 6 → Fin 6
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 5
      | 5 => 4
    have hcomm : ∀ k x, reflectZ (sierpinskiOctahedronIFS k x) =
        sierpinskiOctahedronIFS (swap45 k) (reflectZ x) := by
      intro k x
      fin_cases k <;> ext d <;> fin_cases d <;>
        simp [swap45, reflectZ, sierpinskiOctahedronIFS_apply, octVertex_zero, octVertex_one,
          octVertex_two, octVertex_three, octVertex_four, octVertex_five] <;> ring
    constructor
    · rintro ⟨q, ⟨k, x, hx, rfl⟩, rfl⟩
      refine ⟨swap45 k, reflectZ x, ih ▸ ⟨x, hx, rfl⟩, ?_⟩
      exact (hcomm k x).symm
    · rintro ⟨k, y, hy, rfl⟩
      rw [← ih] at hy
      rcases hy with ⟨x, hx, rfl⟩
      refine ⟨sierpinskiOctahedronIFS (swap45 k) x, ⟨swap45 k, x, hx, rfl⟩, ?_⟩
      rw [hcomm]
      fin_cases k <;> rfl

/-- For every `n : ℕ`, the pattern `pattern (2 ^ n) (2 ^ n)` equals the full square
`[0, 2 ^ n] × [0, 2 ^ n]`. -/
theorem pattern_pow_two_eq_box (n : ℕ) :
    pattern (2 ^ n) (2 ^ n) =
      {q : EuclideanSpace ℝ (Fin 2) |
        0 ≤ q 0 ∧ q 0 ≤ (2 ^ n : ℕ) ∧ 0 ≤ q 1 ∧ q 1 ≤ (2 ^ n : ℕ)} := by
  ext q
  constructor
  · intro hq
    have hb := pattern_subset_box hq
    exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2⟩
  · rintro ⟨hq0, hq0', hq1, hq1'⟩
    have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hi_ex : ∃ i : ℤ, 1 ≤ i ∧ i ≤ 2 ^ n ∧ 0 ≤ (i : ℝ) - q 0 ∧ (i : ℝ) - q 0 ≤ 1 := by
      let i : ℤ := max 1 ⌈q 0⌉
      refine ⟨i, le_max_left _ _, max_le (by exact_mod_cast hN) (Int.ceil_le.mpr hq0'), ?_, ?_⟩
      · have hle : q 0 ≤ (i : ℝ) :=
          (Int.le_ceil (q 0)).trans (by exact_mod_cast le_max_right (1 : ℤ) ⌈q 0⌉)
        linarith
      · dsimp only [i]
        rcases le_total 1 ⌈q 0⌉ with h1 | h1
        · rw [max_eq_right h1]
          have := Int.ceil_lt_add_one (q 0)
          linarith
        · rw [max_eq_left h1]
          push_cast
          linarith
    have hj_ex : ∃ j : ℤ, 1 ≤ j ∧ j ≤ 2 ^ n ∧ 0 ≤ (j : ℝ) - q 1 ∧ (j : ℝ) - q 1 ≤ 1 := by
      let j : ℤ := max 1 ⌈q 1⌉
      refine ⟨j, le_max_left _ _, max_le (by exact_mod_cast hN) (Int.ceil_le.mpr hq1'), ?_, ?_⟩
      · have hle : q 1 ≤ (j : ℝ) :=
          (Int.le_ceil (q 1)).trans (by exact_mod_cast le_max_right (1 : ℤ) ⌈q 1⌉)
        linarith
      · dsimp only [j]
        rcases le_total 1 ⌈q 1⌉ with h1 | h1
        · rw [max_eq_right h1]
          have := Int.ceil_lt_add_one (q 1)
          linarith
        · rw [max_eq_left h1]
          push_cast
          linarith
    rcases hi_ex with ⟨i, hi1, hin, hix0, hix1⟩
    rcases hj_ex with ⟨j, hj1, hjn, hjy0, hjy1⟩
    have hb : (i, j) ∈ board (2 ^ n) (2 ^ n) := mem_board_iff.mpr ⟨hi1, hin, hj1, hjn⟩
    have hp : (i, j) ∈ pPositions (2 ^ n) (2 ^ n) := by
      rw [nimCriterion hb]
      have hpowZ : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
      have hi_le : i ≤ ((2 ^ n : ℕ) : ℤ) := by rw [hpowZ]; exact hin
      have hj_le : j ≤ ((2 ^ n : ℕ) : ℤ) := by rw [hpowZ]; exact hjn
      have hx_xor : (i - 1).toNat ^^^ (((2 ^ n : ℕ) : ℤ) - i).toNat = 2 ^ n - 1 :=
        xor_eq_two_pow_sub_one (by omega)
      have hy_xor : (j - 1).toNat ^^^ (((2 ^ n : ℕ) : ℤ) - j).toNat = 2 ^ n - 1 :=
        xor_eq_two_pow_sub_one (by omega)
      calc (i - 1).toNat ^^^ (j - 1).toNat ^^^
              (((2 ^ n : ℕ) : ℤ) - i).toNat ^^^ (((2 ^ n : ℕ) : ℤ) - j).toNat
          = ((i - 1).toNat ^^^ (((2 ^ n : ℕ) : ℤ) - i).toNat) ^^^
              ((j - 1).toNat ^^^ (((2 ^ n : ℕ) : ℤ) - j).toNat) := by ac_rfl
        _ = (2 ^ n - 1) ^^^ (2 ^ n - 1) := by rw [hx_xor, hy_xor]
        _ = 0 := Nat.xor_self _
    refine mem_pattern_iff.mpr ⟨i, j, hp, (i : ℝ) - q 0, (j : ℝ) - q 1,
      hix0, hix1, hjy0, hjy1, ?_⟩
    ext d
    fin_cases d <;> simp

private lemma mem_pattern_pow_two_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ pattern (2 ^ n) (2 ^ n) ↔
      0 ≤ q 0 ∧ q 0 ≤ (2 ^ n : ℕ) ∧ 0 ≤ q 1 ∧ q 1 ≤ (2 ^ n : ℕ) := by
  rw [pattern_pow_two_eq_box]
  rfl

end AffineAndSymmetry

/-! ### 2. Similarity of Horizontal Sections (Theorem 5.2) -/

section SectionsAndSimilarity

private lemma phiMap_ifs_four (n m : ℕ) (q : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiOctahedronIFS 4 (phiMap n m q) = phiMap (n + 1) m q := by
  ext d
  fin_cases d <;>
    simp [sierpinskiOctahedronIFS_apply, phiMap_def, octVertex_four, pow_succ] <;>
    field_simp ; ring

private lemma phiMap_ifs_four_reflectZ {n m s t : ℕ} (hm : m = 2 ^ n + s)
    (ht : t = 2 ^ n - s) (hs : s ≤ 2 ^ n) (q : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiOctahedronIFS 4 (reflectZ (phiMap n t q)) =
      phiMap (n + 1) m (!₂[q 0 + s, q 1 + s]) := by
  have htR : (t : ℝ) = 2 ^ n - s := by rw [ht, Nat.cast_sub hs]; push_cast; rfl
  have hmR : (m : ℝ) = 2 ^ n + s := by rw [hm]; push_cast; rfl
  ext d
  fin_cases d <;>
    simp [sierpinskiOctahedronIFS_apply, reflectZ, phiMap_def, octVertex_four,
      pow_succ, htR, hmR] <;>
    field_simp <;> ring

private lemma phiMap_ifs_zero {n m s : ℕ} (hm : m = 2 ^ n + s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiOctahedronIFS 0 (phiMap n s q) =
      phiMap (n + 1) m (!₂[q 0 + 2 ^ n, q 1 + 2 ^ n]) := by
  have hmR : (m : ℝ) = 2 ^ n + s := by rw [hm]; push_cast; rfl
  ext d
  fin_cases d <;>
    simp [sierpinskiOctahedronIFS_apply, phiMap_def, octVertex_zero, pow_succ, hmR] <;>
    field_simp <;> ring

private lemma phiMap_ifs_one {n m s : ℕ} (hm : m = 2 ^ n + s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiOctahedronIFS 1 (phiMap n s q) = phiMap (n + 1) m q := by
  have hmR : (m : ℝ) = 2 ^ n + s := by rw [hm]; push_cast; rfl
  ext d
  fin_cases d <;>
    simp [sierpinskiOctahedronIFS_apply, phiMap_def, octVertex_one, pow_succ, hmR] <;>
    field_simp <;> ring

private lemma phiMap_ifs_two {n m s : ℕ} (hm : m = 2 ^ n + s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiOctahedronIFS 2 (phiMap n s q) =
      phiMap (n + 1) m (!₂[q 0 + 2 ^ n, q 1]) := by
  have hmR : (m : ℝ) = 2 ^ n + s := by rw [hm]; push_cast; rfl
  ext d
  fin_cases d <;>
    simp [sierpinskiOctahedronIFS_apply, phiMap_def, octVertex_two, pow_succ, hmR] <;>
    field_simp <;> ring

private lemma phiMap_ifs_three {n m s : ℕ} (hm : m = 2 ^ n + s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiOctahedronIFS 3 (phiMap n s q) =
      phiMap (n + 1) m (!₂[q 0, q 1 + 2 ^ n]) := by
  have hmR : (m : ℝ) = 2 ^ n + s := by rw [hm]; push_cast; rfl
  ext d
  fin_cases d <;>
    simp [sierpinskiOctahedronIFS_apply, phiMap_def, octVertex_three, pow_succ, hmR] <;>
    field_simp <;> ring

private lemma sectionH_succ_of_le_lateral {n m : ℕ} (hmn : m ≤ 2 ^ n)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ sierpinskiOctahedron n)
    (hz : (p 2 + 0) / 2 = 1 - (m : ℝ) / 2 ^ (n + 1)) :
    p = !₂[0, 0, 1] ∧ m = 2 ^ n := by
  have hp_oct := mem_octahedron_iff.mp (sierpinskiOctahedron_subset_octahedron_zero_one n hp)
  simp only [PiLp.zero_apply, sub_zero] at hp_oct
  have hp2_le : p 2 ≤ 1 := by linarith [abs_nonneg (p 0), abs_nonneg (p 1), le_abs_self (p 2)]
  have hmRn : (m : ℝ) ≤ 2 ^ n := by exact_mod_cast hmn
  have hpow_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hz_ge : (1 / 2 : ℝ) ≤ 1 - (m : ℝ) / 2 ^ (n + 1) := by
    rw [pow_succ]
    have hdiv : (m : ℝ) / (2 ^ n * 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hp2_eq : p 2 = 1 := by linarith
  have hm_eq : m = 2 ^ n := by
    have hreal : (m : ℝ) = 2 ^ n := by
      rw [hp2_eq, pow_succ] at hz
      field_simp at hz
      linarith
    exact_mod_cast hreal
  exact ⟨eq_top_of_mem_octahedron_zero_one (sierpinskiOctahedron_subset_octahedron_zero_one n hp)
    hp2_eq, hm_eq⟩

private lemma sectionH_succ_of_le {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ 2 ^ n)
    (ih : sectionH n m = phiMap n m '' pattern m m) :
    sectionH (n + 1) m = phiMap (n + 1) m '' pattern m m := by
  have hsub := sierpinskiOctahedron_subset_octahedron_zero_one n
  have hpow_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hmRn : (m : ℝ) ≤ 2 ^ n := by exact_mod_cast hmn
  have hz_ge : (1 / 2 : ℝ) ≤ 1 - (m : ℝ) / 2 ^ (n + 1) := by
    rw [pow_succ]
    have hdiv : (m : ℝ) / (2 ^ n * 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  ext x
  rw [sectionH_def, sierpinskiOctahedron_succ, Set.mem_inter_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, p, hp, rfl⟩, hz⟩
    rw [ifs_apply_two] at hz
    have hp_oct := mem_octahedron_iff.mp (hsub hp)
    simp only [PiLp.zero_apply, sub_zero] at hp_oct
    have hp2_le : p 2 ≤ 1 := by linarith [abs_nonneg (p 0), abs_nonneg (p 1), le_abs_self (p 2)]
    have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> decide
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show octVertex 0 2 = 0 from rfl] at hz
      obtain ⟨rfl, rfl⟩ := sectionH_succ_of_le_lateral hmn hp hz
      have hq : (!₂[(2 ^ n : ℝ), (2 ^ n : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
          pattern (2 ^ n) (2 ^ n) := by
        rw [mem_pattern_pow_two_iff, vec2_zero, vec2_one]
        push_cast
        exact ⟨by positivity, le_rfl, by positivity, le_rfl⟩
      refine ⟨_, hq, ?_⟩
      ext d; fin_cases d <;>
        simp [phiMap_def, sierpinskiOctahedronIFS_apply, octVertex_zero, pow_succ] <;>
        field_simp [hpow_pos.ne'] ; ring
    · rw [show octVertex 1 2 = 0 from rfl] at hz
      obtain ⟨rfl, rfl⟩ := sectionH_succ_of_le_lateral hmn hp hz
      have hq : (!₂[(0 : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
          pattern (2 ^ n) (2 ^ n) := by
        rw [mem_pattern_pow_two_iff, vec2_zero, vec2_one]
        push_cast
        exact ⟨le_rfl, by positivity, le_rfl, by positivity⟩
      refine ⟨_, hq, ?_⟩
      ext d; fin_cases d <;>
        simp [phiMap_def, sierpinskiOctahedronIFS_apply, octVertex_one, pow_succ] <;>
        field_simp [hpow_pos.ne'] ; ring
    · rw [show octVertex 2 2 = 0 from rfl] at hz
      obtain ⟨rfl, rfl⟩ := sectionH_succ_of_le_lateral hmn hp hz
      have hq : (!₂[(2 ^ n : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
          pattern (2 ^ n) (2 ^ n) := by
        rw [mem_pattern_pow_two_iff, vec2_zero, vec2_one]
        push_cast
        exact ⟨by positivity, le_rfl, le_rfl, by positivity⟩
      refine ⟨_, hq, ?_⟩
      ext d; fin_cases d <;>
        simp [phiMap_def, sierpinskiOctahedronIFS_apply, octVertex_two, pow_succ] <;>
        field_simp [hpow_pos.ne'] ; ring
    · rw [show octVertex 3 2 = 0 from rfl] at hz
      obtain ⟨rfl, rfl⟩ := sectionH_succ_of_le_lateral hmn hp hz
      have hq : (!₂[(0 : ℝ), (2 ^ n : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈
          pattern (2 ^ n) (2 ^ n) := by
        rw [mem_pattern_pow_two_iff, vec2_zero, vec2_one]
        push_cast
        exact ⟨le_rfl, by positivity, by positivity, le_rfl⟩
      refine ⟨_, hq, ?_⟩
      ext d; fin_cases d <;>
        simp [phiMap_def, sierpinskiOctahedronIFS_apply, octVertex_three, pow_succ] <;>
        field_simp [hpow_pos.ne'] ; ring
    · rw [show octVertex 4 2 = 1 from rfl] at hz
      have hp2 : p 2 = 1 - (m : ℝ) / 2 ^ n := by
        rw [pow_succ] at hz
        field_simp at hz ⊢
        linarith
      have hp_sec : p ∈ sectionH n m := ⟨hp, hp2⟩
      rw [ih] at hp_sec
      rcases hp_sec with ⟨q, hq, rfl⟩
      exact ⟨q, hq, (phiMap_ifs_four n m q).symm⟩
    · rw [show octVertex 5 2 = -1 from rfl] at hz
      have hlt : (p 2 + -1) / 2 ≤ 0 := by linarith
      have hm_lt : (0 : ℝ) < (m : ℝ) / 2 ^ (n + 1) := by
        have hmR0 : (0 : ℝ) < m := by exact_mod_cast hm0
        positivity
      linarith
  · rintro ⟨q, hq, rfl⟩
    have hphi_mem : phiMap n m q ∈ sectionH n m := ih ▸ ⟨q, hq, rfl⟩
    rw [sectionH_def] at hphi_mem
    refine ⟨⟨4, phiMap n m q, hphi_mem.1, phiMap_ifs_four n m q⟩, ?_⟩
    simp [phiMap_def]

private lemma sectionH_succ_of_gt_lt {n m : ℕ} (hgt : 2 ^ n < m) (hlt : m < 2 ^ (n + 1))
    (ih_s : sectionH n (m - 2 ^ n) = phiMap n (m - 2 ^ n) '' pattern (m - 2 ^ n) (m - 2 ^ n))
    (ih_t : sectionH n (2 ^ n - (m - 2 ^ n)) =
      phiMap n (2 ^ n - (m - 2 ^ n)) ''
        pattern (2 ^ n - (m - 2 ^ n)) (2 ^ n - (m - 2 ^ n))) :
    sectionH (n + 1) m = phiMap (n + 1) m '' pattern m m := by
  set s := m - 2 ^ n
  set t := 2 ^ n - s
  have hm_eq : m = 2 ^ n + s := by omega
  have hs_lt : s < 2 ^ n := by
    have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega
  have hsub := sierpinskiOctahedron_subset_octahedron_zero_one n
  have hpow_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hmR : (m : ℝ) = 2 ^ n + s := by rw [hm_eq]; push_cast; rfl
  have htR : (t : ℝ) = 2 ^ n - s := by rw [Nat.cast_sub hs_lt.le]; push_cast; rfl
  have hz_pos : 0 < 1 - (m : ℝ) / 2 ^ (n + 1) := by
    rw [pow_succ, hmR]
    have : (2 : ℝ) ^ n + s < 2 ^ n * 2 := by
      have : (s : ℝ) < 2 ^ n := by exact_mod_cast hs_lt
      linarith
    have : ((2 : ℝ) ^ n + s) / (2 ^ n * 2) < 1 := (div_lt_one (by positivity)).mpr this
    linarith
  ext x
  rw [sectionH_def, sierpinskiOctahedron_succ, Set.mem_inter_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, p, hp, rfl⟩, hz⟩
    rw [ifs_apply_two] at hz
    have hp_oct := mem_octahedron_iff.mp (hsub hp)
    simp only [PiLp.zero_apply, sub_zero] at hp_oct
    have hp2_le : p 2 ≤ 1 := by linarith [abs_nonneg (p 0), abs_nonneg (p 1), le_abs_self (p 2)]
    have hz_lat : ∀ (hv : octVertex k 2 = 0), p 2 = 1 - (s : ℝ) / 2 ^ n := by
      intro hv
      rw [hv, add_zero, pow_succ, hmR] at hz
      field_simp at hz ⊢
      linarith
    have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> decide
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hp_sec : p ∈ sectionH n s := ⟨hp, hz_lat rfl⟩
      rw [ih_s] at hp_sec
      rcases hp_sec with ⟨q, hq, rfl⟩
      refine ⟨!₂[q 0 + 2 ^ n, q 1 + 2 ^ n], ?_, (phiMap_ifs_zero hm_eq q).symm⟩
      rw [pattern_decomposition hm_eq hs_lt rfl]
      exact .inl (.inr ⟨q, hq, by ext d; fin_cases d <;> simp <;> ring⟩)
    · have hp_sec : p ∈ sectionH n s := ⟨hp, hz_lat rfl⟩
      rw [ih_s] at hp_sec
      rcases hp_sec with ⟨q, hq, rfl⟩
      refine ⟨q, ?_, (phiMap_ifs_one hm_eq q).symm⟩
      rw [pattern_decomposition hm_eq hs_lt rfl]
      exact .inl (.inl (.inl (.inl hq)))
    · have hp_sec : p ∈ sectionH n s := ⟨hp, hz_lat rfl⟩
      rw [ih_s] at hp_sec
      rcases hp_sec with ⟨q, hq, rfl⟩
      refine ⟨!₂[q 0 + 2 ^ n, q 1], ?_, (phiMap_ifs_two hm_eq q).symm⟩
      rw [pattern_decomposition hm_eq hs_lt rfl]
      exact .inl (.inl (.inr ⟨q, hq, by ext d; fin_cases d <;> simp ; ring⟩))
    · have hp_sec : p ∈ sectionH n s := ⟨hp, hz_lat rfl⟩
      rw [ih_s] at hp_sec
      rcases hp_sec with ⟨q, hq, rfl⟩
      refine ⟨!₂[q 0, q 1 + 2 ^ n], ?_, (phiMap_ifs_three hm_eq q).symm⟩
      rw [pattern_decomposition hm_eq hs_lt rfl]
      exact .inl (.inl (.inl (.inr ⟨q, hq, by ext d; fin_cases d <;> simp ; ring⟩)))
    · rw [show octVertex 4 2 = 1 from rfl] at hz
      have hp2 : (reflectZ p) 2 = 1 - (t : ℝ) / 2 ^ n := by
        have hrz2 : reflectZ p 2 = -p 2 := rfl
        rw [hrz2]
        rw [pow_succ, hmR] at hz
        rw [htR]
        field_simp at hz ⊢
        linarith
      have hrp_mem : reflectZ p ∈ sectionH n t :=
        ⟨reflectZ_image_sierpinskiOctahedron n ▸ ⟨p, hp, rfl⟩, hp2⟩
      rw [ih_t] at hrp_mem
      rcases hrp_mem with ⟨q, hq, hrq⟩
      have hp_eq : p = reflectZ (phiMap n t q) := by
        calc p = reflectZ (reflectZ p) := (reflectZ_involutive p).symm
          _ = reflectZ (phiMap n t q) := by rw [hrq]
      refine ⟨!₂[q 0 + s, q 1 + s], ?_, ?_⟩
      · rw [pattern_decomposition hm_eq hs_lt rfl]
        exact .inr ⟨q, hq, by ext d; fin_cases d <;> simp <;> ring⟩
      · rw [hp_eq]
        exact (phiMap_ifs_four_reflectZ hm_eq rfl hs_lt.le q).symm
    · rw [show octVertex 5 2 = -1 from rfl] at hz
      linarith
  · rintro ⟨q, hq, rfl⟩
    rw [pattern_decomposition hm_eq hs_lt rfl] at hq
    refine ⟨?_, by simp [phiMap_def]⟩
    rcases hq with (((hq | ⟨q₀, hq₀, rfl⟩) | ⟨q₀, hq₀, rfl⟩) | ⟨q₀, hq₀, rfl⟩) |
        ⟨q₀, hq₀, rfl⟩
    · have hp_mem : phiMap n s q ∈ sectionH n s := ih_s ▸ ⟨q, hq, rfl⟩
      exact ⟨1, phiMap n s q, hp_mem.1, phiMap_ifs_one hm_eq q⟩
    · have hp_mem : phiMap n s q₀ ∈ sectionH n s := ih_s ▸ ⟨q₀, hq₀, rfl⟩
      have hv : (!₂[0, (2 ^ n : ℝ)] +ᵥ q₀) = !₂[q₀ 0, q₀ 1 + 2 ^ n] := by
        ext d; fin_cases d <;> simp ; ring
      dsimp only
      rw [hv]
      exact ⟨3, phiMap n s q₀, hp_mem.1, phiMap_ifs_three hm_eq q₀⟩
    · have hp_mem : phiMap n s q₀ ∈ sectionH n s := ih_s ▸ ⟨q₀, hq₀, rfl⟩
      have hv : (!₂[(2 ^ n : ℝ), 0] +ᵥ q₀) = !₂[q₀ 0 + 2 ^ n, q₀ 1] := by
        ext d; fin_cases d <;> simp ; ring
      dsimp only
      rw [hv]
      exact ⟨2, phiMap n s q₀, hp_mem.1, phiMap_ifs_two hm_eq q₀⟩
    · have hp_mem : phiMap n s q₀ ∈ sectionH n s := ih_s ▸ ⟨q₀, hq₀, rfl⟩
      have hv : (!₂[(2 ^ n : ℝ), (2 ^ n : ℝ)] +ᵥ q₀) = !₂[q₀ 0 + 2 ^ n, q₀ 1 + 2 ^ n] := by
        ext d; fin_cases d <;> simp <;> ring
      dsimp only
      rw [hv]
      exact ⟨0, phiMap n s q₀, hp_mem.1, phiMap_ifs_zero hm_eq q₀⟩
    · have hp_mem : phiMap n t q₀ ∈ sectionH n t := ih_t ▸ ⟨q₀, hq₀, rfl⟩
      have hrp : reflectZ (phiMap n t q₀) ∈ sierpinskiOctahedron n :=
        reflectZ_image_sierpinskiOctahedron n ▸ ⟨phiMap n t q₀, hp_mem.1, rfl⟩
      have hv : (!₂[(s : ℝ), (s : ℝ)] +ᵥ q₀) = !₂[q₀ 0 + s, q₀ 1 + s] := by
        ext d; fin_cases d <;> simp <;> ring
      dsimp only
      rw [hv]
      exact ⟨4, reflectZ (phiMap n t q₀), hrp, phiMap_ifs_four_reflectZ hm_eq rfl hs_lt.le q₀⟩

private lemma sectionH_succ_two_pow (n : ℕ)
    (ih : sectionH n (2 ^ n) = phiMap n (2 ^ n) '' pattern (2 ^ n) (2 ^ n)) :
    sectionH (n + 1) (2 ^ (n + 1)) =
      phiMap (n + 1) (2 ^ (n + 1)) '' pattern (2 ^ (n + 1)) (2 ^ (n + 1)) := by
  have hm_eq : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hsub := sierpinskiOctahedron_subset_octahedron_zero_one n
  have hpow_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hpow1_pos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  ext x
  rw [sectionH_def, sierpinskiOctahedron_succ, Set.mem_inter_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, p, hp, rfl⟩, hz⟩
    rw [ifs_apply_two] at hz
    have hcast1 : ((2 ^ (n + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) := by push_cast; rfl
    have hz0 : (p 2 + octVertex k 2) / 2 = 0 := by
      rw [hz, hcast1, div_self hpow1_pos.ne', sub_self]
    have hp_oct := hsub hp
    have hz_lat : ∀ (hv : octVertex k 2 = 0), p 2 = 1 - ((2 ^ n : ℕ) : ℝ) / 2 ^ n := by
      intro hv
      rw [hv, add_zero] at hz0
      push_cast
      rw [div_self hpow_pos.ne', sub_self]
      linarith
    have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> decide
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hp_sec : p ∈ sectionH n (2 ^ n) := ⟨hp, hz_lat rfl⟩
      rw [ih] at hp_sec
      rcases hp_sec with ⟨q, hq, rfl⟩
      rw [mem_pattern_pow_two_iff] at hq
      push_cast at hq
      refine ⟨!₂[q 0 + 2 ^ n, q 1 + 2 ^ n], ?_, (phiMap_ifs_zero hm_eq q).symm⟩
      rw [mem_pattern_pow_two_iff, hm_eq, vec2_zero, vec2_one]
      push_cast
      exact ⟨by linarith [hq.1], by linarith [hq.2.1], by linarith [hq.2.2.1],
        by linarith [hq.2.2.2]⟩
    · have hp_sec : p ∈ sectionH n (2 ^ n) := ⟨hp, hz_lat rfl⟩
      rw [ih] at hp_sec
      rcases hp_sec with ⟨q, hq, rfl⟩
      rw [mem_pattern_pow_two_iff] at hq
      push_cast at hq
      refine ⟨q, ?_, (phiMap_ifs_one hm_eq q).symm⟩
      rw [mem_pattern_pow_two_iff, hm_eq]
      push_cast
      exact ⟨hq.1, by linarith [hq.2.1], hq.2.2.1, by linarith [hq.2.2.2]⟩
    · have hp_sec : p ∈ sectionH n (2 ^ n) := ⟨hp, hz_lat rfl⟩
      rw [ih] at hp_sec
      rcases hp_sec with ⟨q, hq, rfl⟩
      rw [mem_pattern_pow_two_iff] at hq
      push_cast at hq
      refine ⟨!₂[q 0 + 2 ^ n, q 1], ?_, (phiMap_ifs_two hm_eq q).symm⟩
      rw [mem_pattern_pow_two_iff, hm_eq, vec2_zero, vec2_one]
      push_cast
      exact ⟨by linarith [hq.1], by linarith [hq.2.1], hq.2.2.1, by linarith [hq.2.2.2]⟩
    · have hp_sec : p ∈ sectionH n (2 ^ n) := ⟨hp, hz_lat rfl⟩
      rw [ih] at hp_sec
      rcases hp_sec with ⟨q, hq, rfl⟩
      rw [mem_pattern_pow_two_iff] at hq
      push_cast at hq
      refine ⟨!₂[q 0, q 1 + 2 ^ n], ?_, (phiMap_ifs_three hm_eq q).symm⟩
      rw [mem_pattern_pow_two_iff, hm_eq, vec2_zero, vec2_one]
      push_cast
      exact ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩
    · rw [show octVertex 4 2 = 1 from rfl] at hz0
      have hp_eq := eq_bot_of_mem_octahedron_zero_one hp_oct (by linarith)
      refine ⟨!₂[(2 ^ n : ℝ), (2 ^ n : ℝ)], ?_, ?_⟩
      · rw [mem_pattern_pow_two_iff, hm_eq, vec2_zero, vec2_one]
        push_cast
        exact ⟨by positivity, by linarith, by positivity, by linarith⟩
      · subst hp_eq
        ext d; fin_cases d <;>
          simp [phiMap_def, sierpinskiOctahedronIFS_apply, octVertex_four, pow_succ] ;
          field_simp; ring
    · rw [show octVertex 5 2 = -1 from rfl] at hz0
      have hp_eq := eq_top_of_mem_octahedron_zero_one hp_oct (by linarith)
      refine ⟨!₂[(2 ^ n : ℝ), (2 ^ n : ℝ)], ?_, ?_⟩
      · rw [mem_pattern_pow_two_iff, hm_eq, vec2_zero, vec2_one]
        push_cast
        exact ⟨by positivity, by linarith, by positivity, by linarith⟩
      · subst hp_eq
        ext d; fin_cases d <;>
          simp [phiMap_def, sierpinskiOctahedronIFS_apply, octVertex_five, pow_succ] ;
          field_simp; ring
  · rintro ⟨q, hq, rfl⟩
    rw [mem_pattern_pow_two_iff, hm_eq] at hq
    push_cast at hq
    refine ⟨?_, by simp [phiMap_def]⟩
    by_cases hq0 : q 0 ≤ (2 : ℝ) ^ n
    · by_cases hq1 : q 1 ≤ (2 : ℝ) ^ n
      · have hq_n : q ∈ pattern (2 ^ n) (2 ^ n) := by
          rw [mem_pattern_pow_two_iff]
          push_cast
          exact ⟨hq.1, hq0, hq.2.2.1, hq1⟩
        have hp_mem : phiMap n (2 ^ n) q ∈ sectionH n (2 ^ n) := ih ▸ ⟨q, hq_n, rfl⟩
        exact ⟨1, phiMap n (2 ^ n) q, hp_mem.1, phiMap_ifs_one hm_eq q⟩
      · let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[q 0, q 1 - 2 ^ n]
        have hq₀_n : q₀ ∈ pattern (2 ^ n) (2 ^ n) := by
          rw [mem_pattern_pow_two_iff]
          push_cast
          have h0 : q₀ 0 = q 0 := rfl
          have h1 : q₀ 1 = q 1 - 2 ^ n := rfl
          rw [h0, h1]
          exact ⟨hq.1, hq0, by linarith, by linarith [hq.2.2.2]⟩
        have hp_mem : phiMap n (2 ^ n) q₀ ∈ sectionH n (2 ^ n) := ih ▸ ⟨q₀, hq₀_n, rfl⟩
        have hq_eq : (!₂[q₀ 0, q₀ 1 + 2 ^ n] : EuclideanSpace ℝ (Fin 2)) = q := by
          ext d; fin_cases d <;> simp [q₀]
        refine ⟨3, phiMap n (2 ^ n) q₀, hp_mem.1, ?_⟩
        rw [phiMap_ifs_three hm_eq q₀, hq_eq]
    · by_cases hq1 : q 1 ≤ (2 : ℝ) ^ n
      · let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[q 0 - 2 ^ n, q 1]
        have hq₀_n : q₀ ∈ pattern (2 ^ n) (2 ^ n) := by
          rw [mem_pattern_pow_two_iff]
          push_cast
          have h0 : q₀ 0 = q 0 - 2 ^ n := rfl
          have h1 : q₀ 1 = q 1 := rfl
          rw [h0, h1]
          exact ⟨by linarith, by linarith [hq.2.1], hq.2.2.1, hq1⟩
        have hp_mem : phiMap n (2 ^ n) q₀ ∈ sectionH n (2 ^ n) := ih ▸ ⟨q₀, hq₀_n, rfl⟩
        have hq_eq : (!₂[q₀ 0 + 2 ^ n, q₀ 1] : EuclideanSpace ℝ (Fin 2)) = q := by
          ext d; fin_cases d <;> simp [q₀]
        refine ⟨2, phiMap n (2 ^ n) q₀, hp_mem.1, ?_⟩
        rw [phiMap_ifs_two hm_eq q₀, hq_eq]
      · let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[q 0 - 2 ^ n, q 1 - 2 ^ n]
        have hq₀_n : q₀ ∈ pattern (2 ^ n) (2 ^ n) := by
          rw [mem_pattern_pow_two_iff]
          push_cast
          have h0 : q₀ 0 = q 0 - 2 ^ n := rfl
          have h1 : q₀ 1 = q 1 - 2 ^ n := rfl
          rw [h0, h1]
          exact ⟨by linarith, by linarith [hq.2.1], by linarith, by linarith [hq.2.2.2]⟩
        have hp_mem : phiMap n (2 ^ n) q₀ ∈ sectionH n (2 ^ n) := ih ▸ ⟨q₀, hq₀_n, rfl⟩
        have hq_eq : (!₂[q₀ 0 + 2 ^ n, q₀ 1 + 2 ^ n] : EuclideanSpace ℝ (Fin 2)) = q := by
          ext d; fin_cases d <;> simp [q₀]
        refine ⟨0, phiMap n (2 ^ n) q₀, hp_mem.1, ?_⟩
        rw [phiMap_ifs_zero hm_eq q₀, hq_eq]

/-- **Exact Image Formula for Horizontal Sections.** For `0 < m ≤ 2 ^ n`, the `m`-th horizontal
cross-section `sectionH n m` of `S_n` is the image of `pattern m m` under the similarity
embedding `phiMap n m`. -/
theorem sectionH_eq_image_pattern {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ 2 ^ n) :
    sectionH n m = phiMap n m '' pattern m m := by
  induction n generalizing m with
  | zero =>
    have hm1 : m = 1 := by omega
    subst hm1
    have hbox := pattern_pow_two_eq_box 0
    simp only [pow_zero, Nat.cast_one] at hbox
    ext x
    rw [sectionH_def, sierpinskiOctahedron_zero, Set.mem_inter_iff, mem_octahedron_iff,
      Set.mem_ofPred_eq, Set.mem_image, hbox]
    simp only [PiLp.zero_apply, sub_zero, pow_zero, Nat.cast_one, div_one, sub_self,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hoct, hz⟩
      rw [hz, abs_zero, add_zero] at hoct
      let q : EuclideanSpace ℝ (Fin 2) := !₂[(x 0 + x 1 + 1) / 2, (x 0 - x 1 + 1) / 2]
      have hiff := (abs_add_abs_sub_le_one_iff (x 0) (x 1)).mp hoct
      rw [abs_le, abs_le] at hiff
      refine ⟨q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [q]; linarith [hiff.1.1]
      · simp [q]; linarith [hiff.1.2]
      · simp [q]; linarith [hiff.2.1]
      · simp [q]; linarith [hiff.2.2]
      · ext d
        fin_cases d <;> simp [q, phiMap_def, hz] <;> ring
    · rintro ⟨q, ⟨hq0, hq0', hq1, hq1'⟩, rfl⟩
      refine ⟨?_, by simp [phiMap_def]⟩
      rcases phiMap_coord 0 1 q with ⟨c0, c1, c2⟩
      rw [c0, c1, c2]
      simp only [pow_zero, div_one, Nat.cast_one, sub_self, abs_zero, add_zero]
      rw [abs_add_abs_sub_le_one_iff, abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  | succ n ih =>
    rcases le_or_gt m (2 ^ n) with hle | hgt
    · exact sectionH_succ_of_le hm0 hle (ih hm0 hle)
    · rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact sectionH_succ_two_pow n (ih (by positivity) le_rfl)
      · have hs_pos : 0 < m - 2 ^ n := by omega
        have hs_le : m - 2 ^ n ≤ 2 ^ n := by
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
        have ht_pos : 0 < 2 ^ n - (m - 2 ^ n) := by omega
        have ht_le : 2 ^ n - (m - 2 ^ n) ≤ 2 ^ n := Nat.sub_le _ _
        exact sectionH_succ_of_gt_lt hgt hlt (ih hs_pos hs_le) (ih ht_pos ht_le)

/-- **Theorem 5.2 (Geometric Similarity of Horizontal Sections).** For any positive integer `m`
with `m ≤ 2 ^ n`, the chocolate game pattern `pattern m m` is geometrically similar to the
horizontal cross-section `sectionH n m` of `S_n`. -/
theorem pattern_areSimilar_sectionH {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ 2 ^ n) :
    Set.AreSimilar (pattern m m) (sectionH n m) := by
  rw [sectionH_eq_image_pattern hm0 hmn]
  let r : NNReal := ⟨(2 ^ n : ℝ) / Real.sqrt 2, by positivity⟩
  have hr0 : r ≠ 0 := NNReal.coe_ne_zero.mp (by
    change ((2 ^ n : ℝ) / Real.sqrt 2) ≠ 0
    positivity)
  refine ⟨Equiv.Set.image (phiMap n m) (pattern m m) (phiMap_injective n m), r, hr0, fun x y ↦ ?_⟩
  simp only [Equiv.Set.image_apply, edist_dist, dist_phiMap]
  have hcancel : (r : ℝ) * ((Real.sqrt 2 / (2 : ℝ) ^ n) * dist x.1 y.1) = dist x.1 y.1 := by
    change ((2 ^ n : ℝ) / Real.sqrt 2) * ((Real.sqrt 2 / (2 : ℝ) ^ n) * dist x.1 y.1) = dist x.1 y.1
    field_simp
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg r), hcancel]

/-- **Sharp Scaling Congruence for Power-of-Two Sections.** For `k ≤ n`, `sectionH n (2 ^ k)` is
congruent to `scaleSet (Real.sqrt 2 / 2 ^ n) (pattern (2 ^ k) (2 ^ k))`. -/
theorem sectionH_pow_two_areCongruent {n k : ℕ} (hkn : k ≤ n) :
    Set.AreCongruent (sectionH n (2 ^ k))
      (scaleSet (Real.sqrt 2 / 2 ^ n) (pattern (2 ^ k) (2 ^ k))) := by
  have hm0 : 0 < 2 ^ k := by positivity
  have hmn : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hkn
  rw [sectionH_eq_image_pattern hm0 hmn]
  let c : ℝ := Real.sqrt 2 / 2 ^ n
  have hc0 : c ≠ 0 := by dsimp [c]; positivity
  let e₀ := Equiv.Set.image (phiMap n (2 ^ k)) (pattern (2 ^ k) (2 ^ k))
    (phiMap_injective n (2 ^ k))
  let e₁ := e₀.symm
  let e₂ := Equiv.Set.image (c • ·) (pattern (2 ^ k) (2 ^ k))
    (smul_right_injective _ hc0)
  refine ⟨e₁.trans e₂, fun x y ↦ ?_⟩
  rcases x with ⟨_, q₁, hq₁, rfl⟩
  rcases y with ⟨_, q₂, hq₂, rfl⟩
  have he₁ : e₁ ⟨phiMap n (2 ^ k) q₁, ⟨q₁, hq₁, rfl⟩⟩ = ⟨q₁, hq₁⟩ :=
    Equiv.symm_apply_apply e₀ ⟨q₁, hq₁⟩
  have he₂ : e₁ ⟨phiMap n (2 ^ k) q₂, ⟨q₂, hq₂, rfl⟩⟩ = ⟨q₂, hq₂⟩ :=
    Equiv.symm_apply_apply e₀ ⟨q₂, hq₂⟩
  change edist (phiMap n (2 ^ k) q₁) (phiMap n (2 ^ k) q₂) =
    edist ((e₂ (e₁ ⟨phiMap n (2 ^ k) q₁, ⟨q₁, hq₁, rfl⟩⟩) : EuclideanSpace ℝ (Fin 2)))
      ((e₂ (e₁ ⟨phiMap n (2 ^ k) q₂, ⟨q₂, hq₂, rfl⟩⟩) : EuclideanSpace ℝ (Fin 2)))
  rw [he₁, he₂]
  change edist (phiMap n (2 ^ k) q₁) (phiMap n (2 ^ k) q₂) = edist (c • q₁) (c • q₂)
  rw [edist_dist, edist_dist, dist_phiMap, dist_eq_norm q₁ q₂, dist_eq_norm (c • q₁) (c • q₂),
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [c]; positivity : 0 < c)]

/-- **Erratum Counterexample for Proof-Step Scaling.** At `n = k = 1`, the paper's proof-step
formula `(1 / 2 ^ (n - 1)) R_{2^k, 2^k}` gives `1 • pattern 2 2` (diameter `2 * Real.sqrt 2`),
whereas `sectionH 1 2` has diameter `2`, so the two sets are not congruent. -/
theorem sectionH_pow_two_not_areCongruent_paper_scale :
    ¬ Set.AreCongruent (sectionH 1 (2 ^ 1))
      (scaleSet (1 / (2 : ℝ) ^ (1 - 1)) (pattern (2 ^ 1) (2 ^ 1))) := by
  intro hcong
  have hbox := pattern_pow_two_eq_box 1
  have h00 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ pattern (2 ^ 1) (2 ^ 1) := by
    rw [hbox]
    norm_num
  have h22 : (!₂[(2 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) ∈ pattern (2 ^ 1) (2 ^ 1) := by
    rw [hbox]
    norm_num
  have hs00 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      scaleSet (1 / (2 : ℝ) ^ (1 - 1)) (pattern (2 ^ 1) (2 ^ 1)) :=
    ⟨!₂[0, 0], h00, by simp⟩
  have hs22 : (!₂[(2 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) ∈
      scaleSet (1 / (2 : ℝ) ^ (1 - 1)) (pattern (2 ^ 1) (2 ^ 1)) :=
    ⟨!₂[2, 2], h22, by simp⟩
  obtain ⟨e, he⟩ := hcong.symm
  have hd := he.dist_eq ⟨!₂[0, 0], hs00⟩ ⟨!₂[2, 2], hs22⟩
  dsimp only at hd
  have hd_left : dist (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 2] =
      2 * Real.sqrt 2 := by
    rw [dist_vec2]
    have h0a : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h0b : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    have h2a : (!₂[(2 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) 0 = 2 := rfl
    have h2b : (!₂[(2 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) 1 = 2 := rfl
    rw [h0a, h0b, h2a, h2b]
    have h8 : (0 - 2 : ℝ) ^ 2 + (0 - 2 : ℝ) ^ 2 = (2 : ℝ) ^ 2 * 2 := by ring
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  set p₁ := (e ⟨!₂[0, 0], hs00⟩ : EuclideanSpace ℝ (Fin 3))
  set p₂ := (e ⟨!₂[2, 2], hs22⟩ : EuclideanSpace ℝ (Fin 3))
  have hp₁_mem : p₁ ∈ sectionH 1 (2 ^ 1) := (e ⟨!₂[0, 0], hs00⟩).2
  have hp₂_mem : p₂ ∈ sectionH 1 (2 ^ 1) := (e ⟨!₂[2, 2], hs22⟩).2
  rw [sectionH_eq_image_pattern (by norm_num) (by norm_num)] at hp₁_mem hp₂_mem
  rcases hp₁_mem with ⟨q₁, hq₁, hq₁_eq⟩
  rcases hp₂_mem with ⟨q₂, hq₂, hq₂_eq⟩
  rw [hbox] at hq₁ hq₂
  simp only [Set.mem_ofPred_eq] at hq₁ hq₂
  norm_num at hq₁ hq₂
  have hq_dist : dist q₁ q₂ ≤ 2 * Real.sqrt 2 := by
    rw [dist_vec2]
    have hsq : (q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 ≤ (2 : ℝ) ^ 2 * 2 := by
      nlinarith [hq₁.1, hq₁.2.1, hq₁.2.2.1, hq₁.2.2.2, hq₂.1, hq₂.2.1, hq₂.2.2.1, hq₂.2.2.2]
    calc Real.sqrt ((q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2)
        ≤ Real.sqrt ((2 : ℝ) ^ 2 * 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt 2 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hp_dist : dist p₁ p₂ ≤ 2 := by
    rw [← hq₁_eq, ← hq₂_eq, dist_phiMap]
    have hscale : Real.sqrt 2 / (2 : ℝ) ^ 1 * dist q₁ q₂ ≤
        Real.sqrt 2 / 2 * (2 * Real.sqrt 2) := by
      gcongr
      norm_num
    have htwo : Real.sqrt 2 / 2 * (2 * Real.sqrt 2) = 2 := by
      calc Real.sqrt 2 / 2 * (2 * Real.sqrt 2) = Real.sqrt 2 * Real.sqrt 2 := by ring
        _ = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma top_mem_sierpinskiOctahedron (n : ℕ) :
    (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ sierpinskiOctahedron n := by
  induction n with
  | zero =>
    rw [sierpinskiOctahedron_zero, mem_octahedron_iff]
    norm_num
  | succ n ih =>
    rw [sierpinskiOctahedron_succ, Set.mem_iUnion]
    refine ⟨4, !₂[0, 0, 1], ih, ?_⟩
    ext d
    fin_cases d <;> simp [sierpinskiOctahedronIFS_apply, octVertex_four] ; norm_num

private lemma sectionH_zero (n : ℕ) :
    sectionH n 0 = {(!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3))} := by
  ext p
  rw [sectionH_def, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  simp only [Nat.cast_zero, zero_div, sub_zero]
  constructor
  · rintro ⟨hp, hz⟩
    exact eq_top_of_mem_octahedron_zero_one
      (sierpinskiOctahedron_subset_octahedron_zero_one n hp) hz
  · rintro rfl
    exact ⟨top_mem_sierpinskiOctahedron n, rfl⟩

private lemma phiMap_vadd_ll {n m p s : ℕ} (hm : m = 2 ^ p + s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    phiMap n m q =
      !₂[-(2 ^ p : ℝ) / 2 ^ n, 0, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ phiMap n s q := by
  have hmR : (m : ℝ) = 2 ^ p + s := by rw [hm]; push_cast; rfl
  ext d
  fin_cases d <;> simp [phiMap_def, hmR] <;> ring

private lemma phiMap_vadd_lh {n m p s : ℕ} (hm : m = 2 ^ p + s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    phiMap n m (!₂[0, (2 ^ p : ℝ)] +ᵥ q) =
      !₂[0, -(2 ^ p : ℝ) / 2 ^ n, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ phiMap n s q := by
  have hmR : (m : ℝ) = 2 ^ p + s := by rw [hm]; push_cast; rfl
  ext d
  fin_cases d <;> simp [phiMap_def, hmR] <;> ring

private lemma phiMap_vadd_hl {n m p s : ℕ} (hm : m = 2 ^ p + s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    phiMap n m (!₂[(2 ^ p : ℝ), 0] +ᵥ q) =
      !₂[0, (2 ^ p : ℝ) / 2 ^ n, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ phiMap n s q := by
  have hmR : (m : ℝ) = 2 ^ p + s := by rw [hm]; push_cast; rfl
  ext d
  fin_cases d <;> simp [phiMap_def, hmR] <;> ring

private lemma phiMap_vadd_hh {n m p s : ℕ} (hm : m = 2 ^ p + s)
    (q : EuclideanSpace ℝ (Fin 2)) :
    phiMap n m (!₂[(2 ^ p : ℝ), (2 ^ p : ℝ)] +ᵥ q) =
      !₂[(2 ^ p : ℝ) / 2 ^ n, 0, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ phiMap n s q := by
  have hmR : (m : ℝ) = 2 ^ p + s := by rw [hm]; push_cast; rfl
  ext d
  fin_cases d <;> simp [phiMap_def, hmR] <;> ring

private lemma phiMap_vadd_center {n m p s t : ℕ} (hm : m = 2 ^ p + s)
    (hs : s ≤ 2 ^ p) (ht : t = 2 ^ p - s) (q : EuclideanSpace ℝ (Fin 2)) :
    phiMap n m (!₂[(s : ℝ), (s : ℝ)] +ᵥ q) =
      !₂[0, 0, -(2 * (s : ℝ)) / 2 ^ n] +ᵥ phiMap n t q := by
  have hmR : (m : ℝ) = 2 ^ p + s := by rw [hm]; push_cast; rfl
  have htR : (t : ℝ) = 2 ^ p - s := by rw [ht, Nat.cast_sub hs]; push_cast; rfl
  ext d
  fin_cases d <;> simp [phiMap_def, hmR, htR] <;> ring

/-- **Binary Decomposition of Horizontal Sections (Theorem 5.2).** For `m = 2 ^ p + s ≤ 2 ^ n`
with `s < 2 ^ p` and `t = 2 ^ p - s`, the horizontal section `sectionH n m` decomposes into four
translated corner copies of `sectionH n s` and one central translated copy of `sectionH n t`. -/
theorem sectionH_decomposition {n m p s t : ℕ} (hmn : m ≤ 2 ^ n)
    (hm : m = 2 ^ p + s) (hs : s < 2 ^ p) (ht : t = 2 ^ p - s) :
    sectionH n m =
      ((!₂[-(2 ^ p : ℝ) / 2 ^ n, 0, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ ·) '' sectionH n s) ∪
      ((!₂[0, -(2 ^ p : ℝ) / 2 ^ n, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ ·) '' sectionH n s) ∪
      ((!₂[0, (2 ^ p : ℝ) / 2 ^ n, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ ·) '' sectionH n s) ∪
      ((!₂[(2 ^ p : ℝ) / 2 ^ n, 0, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ ·) '' sectionH n s) ∪
      ((!₂[0, 0, -(2 * (s : ℝ)) / 2 ^ n] +ᵥ ·) '' sectionH n t) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · have hm_eq : m = 2 ^ p := by omega
    have ht_eq : t = 2 ^ p := by omega
    subst hm_eq ht_eq
    rw [sectionH_zero]
    simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, Set.image_singleton]
    have hzero_shift : ∀ x : EuclideanSpace ℝ (Fin 3),
        (!₂[(0 : ℝ), 0, 0] +ᵥ x) = x := fun x ↦ by
      ext d
      fin_cases d <;> simp
    have hcenter : ((!₂[(0 : ℝ), 0, 0] +ᵥ ·) '' sectionH n (2 ^ p)) = sectionH n (2 ^ p) := by
      simpa using Set.image_congr (s := sectionH n (2 ^ p)) fun x _ ↦ hzero_shift x
    rw [hcenter]
    have hm_pos : 0 < 2 ^ p := by positivity
    rw [sectionH_eq_image_pattern hm_pos hmn]
    have hbox := pattern_pow_two_eq_box p
    have hcorner : ∀ a b : ℝ, 0 ≤ a → a ≤ ((2 ^ p : ℕ) : ℝ) →
        0 ≤ b → b ≤ ((2 ^ p : ℕ) : ℝ) →
        phiMap n (2 ^ p) !₂[a, b] ∈ phiMap n (2 ^ p) '' pattern (2 ^ p) (2 ^ p) := by
      intro a b ha0 hap hb0 hbp
      refine ⟨!₂[a, b], ?_, rfl⟩
      rw [hbox]
      exact ⟨ha0, hap, hb0, hbp⟩
    have hc1 : !₂[-(2 ^ p : ℝ) / 2 ^ n, 0, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ
        (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) = phiMap n (2 ^ p) !₂[0, 0] := by
      ext d; fin_cases d <;> simp [phiMap_def] ; ring
    have hc2 : !₂[0, -(2 ^ p : ℝ) / 2 ^ n, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ
        (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) =
        phiMap n (2 ^ p) !₂[0, ((2 ^ p : ℕ) : ℝ)] := by
      ext d; fin_cases d <;> simp [phiMap_def] ; ring
    have hc3 : !₂[0, (2 ^ p : ℝ) / 2 ^ n, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ
        (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) =
        phiMap n (2 ^ p) !₂[((2 ^ p : ℕ) : ℝ), 0] := by
      ext d; fin_cases d <;> simp [phiMap_def] ; ring
    have hc4 : !₂[(2 ^ p : ℝ) / 2 ^ n, 0, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ
        (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) =
        phiMap n (2 ^ p) !₂[((2 ^ p : ℕ) : ℝ), ((2 ^ p : ℕ) : ℝ)] := by
      ext d; fin_cases d <;> simp [phiMap_def] ; ring
    have h0le : (0 : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by positivity
    have h1 : (!₂[-(2 ^ p : ℝ) / 2 ^ n, 0, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ
        (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3))) ∈
        phiMap n (2 ^ p) '' pattern (2 ^ p) (2 ^ p) := by
      rw [hc1]
      exact hcorner 0 0 le_rfl h0le le_rfl h0le
    have h2 : (!₂[0, -(2 ^ p : ℝ) / 2 ^ n, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ
        (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3))) ∈
        phiMap n (2 ^ p) '' pattern (2 ^ p) (2 ^ p) := by
      rw [hc2]
      exact hcorner 0 ((2 ^ p : ℕ) : ℝ) le_rfl h0le h0le le_rfl
    have h3 : (!₂[0, (2 ^ p : ℝ) / 2 ^ n, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ
        (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3))) ∈
        phiMap n (2 ^ p) '' pattern (2 ^ p) (2 ^ p) := by
      rw [hc3]
      exact hcorner ((2 ^ p : ℕ) : ℝ) 0 h0le le_rfl le_rfl h0le
    have h4 : (!₂[(2 ^ p : ℝ) / 2 ^ n, 0, -(2 ^ p : ℝ) / 2 ^ n] +ᵥ
        (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3))) ∈
        phiMap n (2 ^ p) '' pattern (2 ^ p) (2 ^ p) := by
      rw [hc4]
      exact hcorner ((2 ^ p : ℕ) : ℝ) ((2 ^ p : ℕ) : ℝ) h0le le_rfl h0le le_rfl
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff]
    constructor
    · exact fun hx ↦ .inr hx
    · rintro ((((rfl | rfl) | rfl) | rfl) | hx)
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact hx
  · have hm0 : 0 < m := by omega
    have hsn : s ≤ 2 ^ n := by omega
    have ht0 : 0 < t := by omega
    have htn : t ≤ 2 ^ n := by omega
    rw [sectionH_eq_image_pattern hm0 hmn, sectionH_eq_image_pattern hs0 hsn,
      sectionH_eq_image_pattern ht0 htn, pattern_decomposition hm hs ht]
    simp only [Set.image_union, Set.image_image]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · exact Set.image_congr fun q _ ↦ phiMap_vadd_ll hm q
          · exact Set.image_congr fun q _ ↦ phiMap_vadd_lh hm q
        · exact Set.image_congr fun q _ ↦ phiMap_vadd_hl hm q
      · exact Set.image_congr fun q _ ↦ phiMap_vadd_hh hm q
    · exact Set.image_congr fun q _ ↦ phiMap_vadd_center hm hs.le ht q

/-- Concrete intended-domain non-vacuity witness matching Figure 4 (`H_{4, 11}`) of the paper:
`H_{4, 11}` is nonempty, similar to `pattern 11 11`, decomposes into four corner translates of
`H_{4, 3}` and one central translate of `H_{4, 5}`, satisfies the sharp `Real.sqrt 2 / 2 ^ 4`
congruence at `k = 3`, and refutes the paper's proof-step scaling `1 / 2 ^ (n - 1)` at
`n = k = 1`. -/
theorem sierpinskiSections_nonvacuity_witness :
    (sectionH 4 11).Nonempty ∧
      Set.AreSimilar (pattern 11 11) (sectionH 4 11) ∧
      sectionH 4 11 =
        ((!₂[-(2 ^ 3 : ℝ) / 2 ^ 4, 0, -(2 ^ 3 : ℝ) / 2 ^ 4] +ᵥ ·) '' sectionH 4 3) ∪
        ((!₂[0, -(2 ^ 3 : ℝ) / 2 ^ 4, -(2 ^ 3 : ℝ) / 2 ^ 4] +ᵥ ·) '' sectionH 4 3) ∪
        ((!₂[0, (2 ^ 3 : ℝ) / 2 ^ 4, -(2 ^ 3 : ℝ) / 2 ^ 4] +ᵥ ·) '' sectionH 4 3) ∪
        ((!₂[(2 ^ 3 : ℝ) / 2 ^ 4, 0, -(2 ^ 3 : ℝ) / 2 ^ 4] +ᵥ ·) '' sectionH 4 3) ∪
        ((!₂[0, 0, -(2 * (3 : ℝ)) / 2 ^ 4] +ᵥ ·) '' sectionH 4 5) ∧
      Set.AreCongruent (sectionH 4 (2 ^ 3))
        (scaleSet (Real.sqrt 2 / 2 ^ 4) (pattern (2 ^ 3) (2 ^ 3))) ∧
      ¬ Set.AreCongruent (sectionH 1 (2 ^ 1))
        (scaleSet (1 / (2 : ℝ) ^ (1 - 1)) (pattern (2 ^ 1) (2 ^ 1))) := by
  have hne : (sectionH 4 11).Nonempty := by
    rw [sectionH_eq_image_pattern (by decide) (by decide)]
    have hb11 : ((1 : ℤ), (1 : ℤ)) ∈ board 11 11 := by simp
    have hp11 : ((1 : ℤ), (1 : ℤ)) ∈ pPositions 11 11 := by
      rw [nimCriterion hb11]
      decide
    have hpat : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ pattern 11 11 := by
      refine mem_pattern_iff.mpr ⟨1, 1, hp11, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, ?_⟩
      ext d
      fin_cases d <;> simp
    exact ⟨phiMap 4 11 !₂[0, 0], !₂[0, 0], hpat, rfl⟩
  refine ⟨hne, pattern_areSimilar_sectionH (by decide) (by decide), ?_,
    sectionH_pow_two_areCongruent (by decide), sectionH_pow_two_not_areCongruent_paper_scale⟩
  simpa using sectionH_decomposition (n := 4) (m := 11) (p := 3) (s := 3) (t := 5)
    (by decide) (by decide) (by decide) (by decide)

end SectionsAndSimilarity

end Papers.arxiv_2602_20182
