module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "Formal Foundations and
   Proof-Carrying Certificates for q-ary Covering Codes in Lean 4", arXiv:2606.09600 (v1),
   https://arxiv.org/abs/2606.09600v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09600.CoveringNumber

/-!
# Hamming Ball Volume and the Sphere-Covering Lower Bound

Formalizes Section 5 (`sec:sphere-bound`, `subsec:ball-volume-proof`, `subsec:sphere-bound`,
`subsec:ceiling-division`) and the shell/ball volume formulas of Section 2.5
(`subsec:cardinalities-and-volume`) of Andreas Florath, *Formal Foundations and Proof-Carrying
Certificates for q-ary Covering Codes in Lean 4* (`arXiv:2606.09600v1`).

## Main declarations
* `Papers.arxiv_2606_09600.qaryBallVolume`,
  `Papers.arxiv_2606_09600.qaryBallVolume_eq_tauCeti`,
  `Papers.arxiv_2606_09600.qaryBallVolume_succ_succ`,
  `Papers.arxiv_2606_09600.qaryBallVolume_eq_card`,
  `Papers.arxiv_2606_09600.card_shellFinset`.
* `Papers.arxiv_2606_09600.sphere_covering_bound`.
* `Papers.arxiv_2606_09600.natCeilDiv`,
  `Papers.arxiv_2606_09600.natCeilDiv_le_of_le_mul`,
  `Papers.arxiv_2606_09600.le_natCeilDiv_of_mul_lt`,
  `Papers.arxiv_2606_09600.sphereLower`,
  `Papers.arxiv_2606_09600.sphereLower_valid`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`,
  Section 2.5,
  Section 5.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

section BallVolume

/-- Closed-form `q`-ary Hamming ball volume `V_q(n, r) = ∑_{i=0}^{min(r, n)} C(n, i) (q - 1)^i`.
For `q = 0`, truncated natural subtraction sets `q - 1 = 0`, agreeing with `0 ^ 0 = 1` at `i = 0`.
-/
def qaryBallVolume (q n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (min r n + 1), Nat.choose n i * (q - 1) ^ i

/-- Definitional expansion of `qaryBallVolume`. -/
theorem qaryBallVolume_def (q n r : ℕ) :
    qaryBallVolume q n r =
      ∑ i ∈ Finset.range (min r n + 1), Nat.choose n i * (q - 1) ^ i := by
  rfl

/-- Exact agreement between `qaryBallVolume` and `TauCeti.hammingBallVolume` for all
parameters. -/
theorem qaryBallVolume_eq_tauCeti (q n r : ℕ) :
    qaryBallVolume q n r = TauCeti.hammingBallVolume q n r := by
  rw [qaryBallVolume_def, TauCeti.hammingBallVolume_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left r n))) ?_
  intro i hi₁ hi₂
  rw [Finset.mem_range] at hi₁ hi₂
  have hni : n < i := by omega
  simp [Nat.choose_eq_zero_of_lt hni]

/-- Express `qaryBallVolume q n r` as the unclipped sum over `0 ≤ i ≤ r`. -/
theorem qaryBallVolume_eq_sum_range (q n r : ℕ) :
    qaryBallVolume q n r = ∑ i ∈ Finset.range (r + 1), Nat.choose n i * (q - 1) ^ i := by
  rw [qaryBallVolume_eq_tauCeti, TauCeti.hammingBallVolume_def]

/-- Ball volume in length `0` is `1` for any alphabet size and radius. -/
@[simp]
theorem qaryBallVolume_zero_length (q r : ℕ) : qaryBallVolume q 0 r = 1 := by
  simp [qaryBallVolume_def]

/-- Ball volume of radius `0` is `1` for any alphabet size and word length. -/
@[simp]
theorem qaryBallVolume_zero_radius (q n : ℕ) : qaryBallVolume q n 0 = 1 := by
  simp [qaryBallVolume_def]

/-- Ball volume for the empty alphabet `q = 0` evaluates to `1`. -/
@[simp]
theorem qaryBallVolume_zero_alphabet (n r : ℕ) : qaryBallVolume 0 n r = 1 := by
  rw [qaryBallVolume_eq_tauCeti, TauCeti.hammingBallVolume_def]
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; simp

/-- Ball volume for the unary alphabet `q = 1` evaluates to `1`. -/
@[simp]
theorem qaryBallVolume_one_alphabet (n r : ℕ) : qaryBallVolume 1 n r = 1 := by
  rw [qaryBallVolume_eq_tauCeti, TauCeti.hammingBallVolume_def]
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; simp

/-- Closed-form radius-`1` Hamming ball volume `V_q(n, 1) = 1 + n * (q - 1)`. -/
theorem qaryBallVolume_one_radius (q n : ℕ) : qaryBallVolume q n 1 = 1 + n * (q - 1) := by
  rw [qaryBallVolume_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Positivity of `qaryBallVolume` for all parameters `q`, `n`, `r`. -/
theorem qaryBallVolume_pos (q n r : ℕ) : 0 < qaryBallVolume q n r := by
  rw [qaryBallVolume_eq_tauCeti]
  exact TauCeti.hammingBallVolume_pos q n r

/-- Single-step radius increment of `qaryBallVolume`. -/
theorem qaryBallVolume_succ_radius (q n r : ℕ) :
    qaryBallVolume q n (r + 1) =
      qaryBallVolume q n r + Nat.choose n (r + 1) * (q - 1) ^ (r + 1) := by
  simp only [qaryBallVolume_eq_tauCeti, TauCeti.hammingBallVolume_succ,
    TauCeti.hammingSphereVolume_def]

/-- Pascal-type recurrence for `qaryBallVolume` in length and radius (Section 5.1):
`V_q(n + 1, r + 1) = V_q(n, r + 1) + (q - 1) * V_q(n, r)`. -/
theorem qaryBallVolume_succ_succ (q n r : ℕ) :
    qaryBallVolume q (n + 1) (r + 1) =
      qaryBallVolume q n (r + 1) + (q - 1) * qaryBallVolume q n r := by
  rw [qaryBallVolume_eq_sum_range, qaryBallVolume_eq_sum_range, qaryBallVolume_eq_sum_range]
  rw [Finset.sum_range_succ' _ (r + 1)]
  have hsplit :
      (∑ i ∈ Finset.range (r + 1), Nat.choose (n + 1) (i + 1) * (q - 1) ^ (i + 1)) =
        (∑ i ∈ Finset.range (r + 1), Nat.choose n (i + 1) * (q - 1) ^ (i + 1)) +
          ∑ i ∈ Finset.range (r + 1), (q - 1) * (Nat.choose n i * (q - 1) ^ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ, pow_succ]
    ring
  rw [hsplit]
  have hzero : Nat.choose (n + 1) 0 * (q - 1) ^ 0 = Nat.choose n 0 * (q - 1) ^ 0 := by simp
  rw [← Finset.mul_sum, add_right_comm, hzero]
  conv_rhs => rw [Finset.sum_range_succ' _ (r + 1)]

/-- Monotonicity of `qaryBallVolume` in the radius `r`. -/
theorem qaryBallVolume_mono_radius {q n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    qaryBallVolume q n r₁ ≤ qaryBallVolume q n r₂ := by
  rw [qaryBallVolume_eq_sum_range, qaryBallVolume_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr))

/-- Monotonicity of `qaryBallVolume` in the word length `n`. -/
theorem qaryBallVolume_mono_length {q n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (r : ℕ) :
    qaryBallVolume q n₁ r ≤ qaryBallVolume q n₂ r := by
  rw [qaryBallVolume_eq_tauCeti, qaryBallVolume_eq_tauCeti]
  exact TauCeti.hammingBallVolume_mono_length hn r

/-- Monotonicity of `qaryBallVolume` in the alphabet size `q`. -/
theorem qaryBallVolume_mono_alphabet {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (n r : ℕ) :
    qaryBallVolume q₁ n r ≤ qaryBallVolume q₂ n r := by
  rw [qaryBallVolume_eq_sum_range, qaryBallVolume_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_right hq 1) i)

/-- When `1 ≤ q` and `n ≤ r`, the ball volume equals the full space cardinality `q ^ n`. -/
theorem qaryBallVolume_eq_pow_of_le {q : ℕ} (hq : 1 ≤ q) {n r : ℕ} (hnr : n ≤ r) :
    qaryBallVolume q n r = q ^ n := by
  have hmin : min r n = n := min_eq_right hnr
  rw [qaryBallVolume_def, hmin, ← TauCeti.hammingBallVolume_def,
    TauCeti.hammingBallVolume_self hq]

/-- Full-radius identity `V_q(n, n) = q ^ n` for `1 ≤ q`. -/
theorem qaryBallVolume_self {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : qaryBallVolume q n n = q ^ n :=
  qaryBallVolume_eq_pow_of_le hq le_rfl

/-- Ball volume never exceeds `q ^ n` when `1 ≤ q`. -/
theorem qaryBallVolume_le_pow {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) : qaryBallVolume q n r ≤ q ^ n := by
  rw [qaryBallVolume_eq_tauCeti]
  exact TauCeti.hammingBallVolume_le_pow hq n r

/-- Exact cardinality of a `q`-ary exact-distance shell `shellFinset c i` (Section 2.5). -/
theorem card_shellFinset {q n : ℕ} (c : QaryWord q n) (i : ℕ) :
    (shellFinset c i).card = Nat.choose n i * (q - 1) ^ i := by
  rw [shellFinset_eq_tauCeti_hammingSphere, TauCeti.card_hammingSphere,
    TauCeti.hammingSphereVolume_def, Fintype.card_fin, Fintype.card_fin]

/-- Exact cardinality of a `q`-ary closed Hamming ball `ballFinset c r` (Theorem
`qaryBallVolume_eq_card` in Section 5.1). -/
theorem qaryBallVolume_eq_card {q n r : ℕ} (c : QaryWord q n) :
    (ballFinset c r).card = qaryBallVolume q n r := by
  rw [ballFinset_eq_tauCeti_hammingBall, TauCeti.card_hammingBall, Fintype.card_fin,
    Fintype.card_fin, qaryBallVolume_eq_tauCeti]

/-- First-coordinate ball-cardinality recurrence matching `qaryBallVolume_succ_succ`. -/
theorem card_ballFinset_succ_succ {q n r : ℕ} (c : QaryWord q (n + 1)) :
    (ballFinset c (r + 1)).card =
      (ballFinset (Fin.tail c) (r + 1)).card + (q - 1) * (ballFinset (Fin.tail c) r).card := by
  rw [qaryBallVolume_eq_card, qaryBallVolume_eq_card, qaryBallVolume_eq_card,
    qaryBallVolume_succ_succ]

end BallVolume

section SphereCoveringBound

/-- Sphere-covering lower bound in product form (Section 5.2): any finite radius-`r` covering code
`C` in `QaryWord q n` satisfies `q ^ n ≤ C.card * qaryBallVolume q n r`. -/
theorem sphere_covering_bound {q n r : ℕ} (C : Finset (QaryWord q n)) (hC : CoversFinset C r) :
    q ^ n ≤ C.card * qaryBallVolume q n r := by
  have hcover : (Finset.univ : Finset (QaryWord q n)) ⊆ C.biUnion fun c ↦ ballFinset c r := by
    intro x _
    obtain ⟨c, hc, hdist⟩ := (coversFinset_def C r).mp hC x
    exact Finset.mem_biUnion.mpr ⟨c, hc, mem_ballFinset_iff.mpr hdist⟩
  calc
    q ^ n = (Finset.univ : Finset (QaryWord q n)).card := by
      rw [Finset.card_univ, qaryWord_card]
    _ ≤ (C.biUnion fun c ↦ ballFinset c r).card := Finset.card_le_card hcover
    _ ≤ ∑ c ∈ C, (ballFinset c r).card := Finset.card_biUnion_le
    _ = ∑ _c ∈ C, qaryBallVolume q n r := Finset.sum_congr rfl fun c _ ↦ qaryBallVolume_eq_card c
    _ = C.card * qaryBallVolume q n r := by rw [Finset.sum_const, smul_eq_mul]

/-- Set-valued sphere-covering lower bound in product form using `Nat.card`. -/
theorem sphere_covering_bound_set {q n r : ℕ} {C : Set (QaryWord q n)} (hC : Covers C r) :
    q ^ n ≤ Nat.card C * qaryBallVolume q n r := by
  classical
  have hcov : CoversFinset C.toFinset r := by
    rw [coversFinset_iff_coe, Set.coe_toFinset]
    exact hC
  simpa [Set.toFinset_card, ← Nat.card_eq_fintype_card] using
    sphere_covering_bound C.toFinset hcov

end SphereCoveringBound

section CeilingDivision

/-- Ceiling division `(a + b - 1) / b` on natural numbers, returning `0` when `b = 0`. -/
def natCeilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Definitional expansion of `natCeilDiv`. -/
theorem natCeilDiv_def (a b : ℕ) : natCeilDiv a b = (a + b - 1) / b := by
  rfl

/-- Ceiling division by `0` evaluates to `0`. -/
@[simp]
theorem natCeilDiv_zero (a : ℕ) : natCeilDiv a 0 = 0 := by
  simp [natCeilDiv_def]

/-- Ceiling division of `0` by a positive denominator evaluates to `0`. -/
theorem natCeilDiv_zero_left {b : ℕ} (hb : 0 < b) : natCeilDiv 0 b = 0 := by
  rw [natCeilDiv_def, zero_add]
  exact Nat.div_eq_of_lt (Nat.sub_lt hb Nat.zero_lt_one)

/-- Ceiling division of `0` by any natural number evaluates to `0`. -/
@[simp]
theorem zero_natCeilDiv (b : ℕ) : natCeilDiv 0 b = 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact natCeilDiv_zero 0
  · exact natCeilDiv_zero_left hb

/-- Ceiling division by `1` is the identity. -/
@[simp]
theorem natCeilDiv_one (a : ℕ) : natCeilDiv a 1 = a := by
  simp [natCeilDiv_def]

/-- Ceiling division of a positive integer by itself equals `1`. -/
theorem natCeilDiv_self {a : ℕ} (ha : 0 < a) : natCeilDiv a a = 1 := by
  rw [natCeilDiv_def]
  have hle : a ≤ a + a - 1 := by omega
  have hlt : a + a - 1 < 2 * a := by omega
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul ha).mpr hlt))
    (Nat.div_pos hle ha)

/-- Exact characterization `natCeilDiv a b ≤ c ↔ a ≤ c * b` for `0 < b`. -/
theorem natCeilDiv_le_iff {a b c : ℕ} (hb : 0 < b) : natCeilDiv a b ≤ c ↔ a ≤ c * b := by
  rw [natCeilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  omega

/-- Upper bound criterion for ceiling division: `a ≤ c * b` implies `natCeilDiv a b ≤ c` when
`0 < b` (Section 5.3). -/
theorem natCeilDiv_le_of_le_mul {a b c : ℕ} (hb : 0 < b) (h : a ≤ c * b) : natCeilDiv a b ≤ c :=
  (natCeilDiv_le_iff hb).mpr h

/-- Exact strict lower bound characterization `c < natCeilDiv a b ↔ c * b < a` for `0 < b`. -/
theorem lt_natCeilDiv_iff {a b c : ℕ} (hb : 0 < b) : c < natCeilDiv a b ↔ c * b < a := by
  rw [← not_le, natCeilDiv_le_iff hb, not_le]

/-- Strict lower bound criterion for ceiling division: `c * b < a` implies `c < natCeilDiv a b`
when `0 < b`. -/
theorem le_natCeilDiv_of_mul_lt {a b c : ℕ} (hb : 0 < b) (h : c * b < a) : c < natCeilDiv a b :=
  (lt_natCeilDiv_iff hb).mpr h

/-- Multiplication by the denominator dominates the numerator when `0 < b`. -/
theorem le_mul_natCeilDiv {a b : ℕ} (hb : 0 < b) : a ≤ natCeilDiv a b * b :=
  (natCeilDiv_le_iff hb).mp le_rfl

/-- Positivity characterization for `natCeilDiv` with positive denominator. -/
theorem natCeilDiv_pos_iff {a b : ℕ} (hb : 0 < b) : 0 < natCeilDiv a b ↔ 0 < a := by
  simpa using lt_natCeilDiv_iff (a := a) (b := b) (c := 0) hb

/-- Monotonicity of `natCeilDiv` in the numerator. -/
theorem natCeilDiv_mono_left {a₁ a₂ b : ℕ} (ha : a₁ ≤ a₂) :
    natCeilDiv a₁ b ≤ natCeilDiv a₂ b := by
  rw [natCeilDiv_def, natCeilDiv_def]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right ha b) 1)

/-- Antitonicity of `natCeilDiv` in positive denominators. -/
theorem natCeilDiv_anti_right {a b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    natCeilDiv a b₂ ≤ natCeilDiv a b₁ := by
  rw [natCeilDiv_le_iff (lt_of_lt_of_le hb₁ hb)]
  exact (le_mul_natCeilDiv hb₁).trans (Nat.mul_le_mul_left _ hb)

/-- Ceiling division cancels exact multiples on the right when `0 < b`. -/
theorem natCeilDiv_mul_cancel_left {a b : ℕ} (hb : 0 < b) : natCeilDiv (a * b) b = a := by
  refine Nat.le_antisymm (natCeilDiv_le_of_le_mul hb le_rfl) ?_
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  · have hlt : (a - 1) * b < a * b := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt ha zero_lt_one) hb
    have hle : (a - 1) + 1 ≤ natCeilDiv (a * b) b :=
      Nat.succ_le_of_lt (le_natCeilDiv_of_mul_lt hb hlt)
    rwa [Nat.sub_add_cancel ha] at hle

/-- Ceiling division by a denominator `b ≥ 1` never exceeds the numerator. -/
theorem natCeilDiv_le_self (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : natCeilDiv a b ≤ a :=
  natCeilDiv_le_of_le_mul hb (Nat.le_mul_of_pos_right a hb)

end CeilingDivision

section SphereLower

/-- Computable sphere-covering lower bound `⌈q ^ n / V_q(n, r)⌉` (Section 5.3). -/
def sphereLower (q n r : ℕ) : ℕ :=
  natCeilDiv (q ^ n) (qaryBallVolume q n r)

/-- Definitional expansion of `sphereLower`. -/
theorem sphereLower_def (q n r : ℕ) :
    sphereLower q n r = natCeilDiv (q ^ n) (qaryBallVolume q n r) := by
  rfl

/-- Validity of `sphereLower q n r` as a `QaryKLower` certificate (Section 5.3). -/
theorem sphereLower_valid (q n r : ℕ) : QaryKLower q n r (sphereLower q n r) := by
  rw [qaryKLower_def, sphereLower_def]
  intro C hC
  exact natCeilDiv_le_of_le_mul (qaryBallVolume_pos q n r) (sphere_covering_bound C hC)

/-- Compatibility of `sphereLower` with `TauCeti.minCoveringCard` for `1 ≤ q`. -/
theorem sphereLower_le_minCoveringCard {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    sphereLower q n r ≤ TauCeti.minCoveringCard q n r :=
  (qaryKLower_iff_le_minCoveringCard hq n r (sphereLower q n r)).mp (sphereLower_valid q n r)

/-- Sphere-covering lower bound at length `0` is `1`. -/
@[simp]
theorem sphereLower_zero_length (q r : ℕ) : sphereLower q 0 r = 1 := by
  simp [sphereLower_def]

/-- Sphere-covering lower bound at radius `0` is `q ^ n`. -/
@[simp]
theorem sphereLower_zero_radius (q n : ℕ) : sphereLower q n 0 = q ^ n := by
  simp [sphereLower_def]

/-- Sphere-covering lower bound for the empty space (`q = 0`, `0 < n`) is `0`. -/
theorem sphereLower_zero_alphabet {n : ℕ} (hn : 0 < n) (r : ℕ) : sphereLower 0 n r = 0 := by
  simp [sphereLower_def, Nat.zero_pow hn]

/-- When `1 ≤ q` and `n ≤ r`, the sphere-covering lower bound equals `1`. -/
theorem sphereLower_eq_one_of_le {q : ℕ} (hq : 1 ≤ q) {n r : ℕ} (hnr : n ≤ r) :
    sphereLower q n r = 1 := by
  rw [sphereLower_def, qaryBallVolume_eq_pow_of_le hq hnr]
  exact natCeilDiv_self (pow_pos hq n)

/-- Positivity of `sphereLower q n r` whenever `QaryWord q n` is nonempty (`0 < q ∨ n = 0`). -/
theorem sphereLower_pos {q n : ℕ} (h : 0 < q ∨ n = 0) (r : ℕ) : 0 < sphereLower q n r := by
  rw [sphereLower_def, natCeilDiv_pos_iff (qaryBallVolume_pos q n r)]
  rcases h with hq | rfl
  · exact pow_pos hq n
  · simp

/-- The sphere-covering lower bound never exceeds `q ^ n`. -/
theorem sphereLower_le_pow (q n r : ℕ) : sphereLower q n r ≤ q ^ n := by
  rw [sphereLower_def]
  exact natCeilDiv_le_self (q ^ n) (qaryBallVolume_pos q n r)

/-- Antitonicity of `sphereLower` in the covering radius `r`. -/
theorem sphereLower_anti_radius {q n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    sphereLower q n r₂ ≤ sphereLower q n r₁ := by
  rw [sphereLower_def, sphereLower_def]
  exact natCeilDiv_anti_right (qaryBallVolume_pos q n r₁) (qaryBallVolume_mono_radius hr)

end SphereLower

end Papers.arxiv_2606_09600
