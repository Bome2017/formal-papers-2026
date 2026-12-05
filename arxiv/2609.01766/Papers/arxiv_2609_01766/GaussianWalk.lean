module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Erik Kalviainen, "An infinite
   small-step $\mathbb Z^3$-walk with no collinear triple", arXiv:2609.01766,
   https://arxiv.org/abs/2609.01766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Gaussian-Lattice Walk and Lifted Two-Adic Valuation Identities

This module formalizes, under standard Lean axioms, the binary-digit Gaussian-lattice walk and
its state-tagged lift used by Stijn Cambie and Erik Kalviainen to construct an infinite bounded-step
walk in $\mathbb{Z}^3$ with no three collinear vertices.

For each natural number $n$, let $s_2(n)$ denote the number of ones in the binary expansion of $n$.
Setting $u_n = i^{s_2(n)} \in \mathbb{Z}[i]$ and $z_n = \sum_{0 \le r < n} u_r \in \mathbb{Z}[i]$
yields a nearest-neighbor walk on the Gaussian lattice satisfying the binary-shift recurrence
$u_{2n+\varepsilon} = i^\varepsilon u_n$ and $z_{2n+\varepsilon} = (1 + i) z_n + \varepsilon u_n$
for $\varepsilon \in \{0, 1\}$. Whenever $m < n$ and $u_m = u_n$, iterated parity reduction shows
that the $2$-adic valuation of the squared modulus $|z_n - z_m|^2$ agrees with $\nu_2(n - m)$.

Tagging the four residue states $\alpha_n = s_2(n) \bmod 4 \in \{0, 1, 2, 3\}$ by the cyclic
unit-square corners $c_0 = 0$, $c_1 = i$, $c_2 = -1 + i$, $c_3 = -1$ in $\mathbb{Z}[i]$, the lifted
planar sequence $w_n = 2 z_n + c_{\alpha_n}$ and strictly increasing height sequence
$h_n = 4n + \alpha_n$ satisfy the unconditional all-pairs $2$-adic identity
$\nu_2(|w_n - w_m|^2) = \nu_2(h_n - h_m)$ for every $m < n$, together with explicit step formulas
depending only on $(\alpha_n, \alpha_{n+1})$ and surjectivity onto all sixteen state transitions.

## Main declarations

* `Papers.arxiv_2609_01766.binaryOnes`: the binary digit sum $s_2(n)$, proved equal to the count
  of $1$s in `Nat.digits 2 n` (`binaryOnes_eq_count_one`).
* `Papers.arxiv_2609_01766.gaussianI`, `Papers.arxiv_2609_01766.walkUnit`,
  `Papers.arxiv_2609_01766.gaussianWalk`: the Gaussian unit $i \in \mathbb{Z}[i]$, unit step
  $u_n = i^{s_2(n)}$, and partial-sum walk $z_n = \sum_{0 \le r < n} u_r$.
* `Papers.arxiv_2609_01766.walkUnit_two_mul_add`,
  `Papers.arxiv_2609_01766.gaussianWalk_two_mul_add`: the binary-shift recurrence for $u_n$ and
  $z_n$.
* `Papers.arxiv_2609_01766.multiplicity_two_norm_gaussianWalk_sub`,
  `Papers.arxiv_2609_01766.padicValInt_two_norm_gaussianWalk_sub`: the same-state $2$-adic
  valuation identity $\nu_2(|z_n - z_m|^2) = \nu_2(n - m)$ when $m < n$ and $u_m = u_n$.
* `Papers.arxiv_2609_01766.walkState`, `Papers.arxiv_2609_01766.squareCorner`,
  `Papers.arxiv_2609_01766.liftedPlanar`, `Papers.arxiv_2609_01766.walkHeight`: the state
  residue $\alpha_n$, unit-square corners $c_k$, lifted planar coordinate $w_n$, and height $h_n$.
* `Papers.arxiv_2609_01766.exists_walkState_succ_eq`: surjectivity of $(\alpha_n, \alpha_{n+1})$
  onto all sixteen pairs in $\{0, 1, 2, 3\}^2$.
* `Papers.arxiv_2609_01766.liftedPlanar_succ_sub`,
  `Papers.arxiv_2609_01766.walkHeight_succ_sub`: successive step formulas for $w_{n+1} - w_n$ and
  $h_{n+1} - h_n$.
* `Papers.arxiv_2609_01766.padicValInt_two_norm_liftedPlanar_sub`,
  `Papers.arxiv_2609_01766.multiplicity_two_norm_liftedPlanar_sub`: the all-pairs $2$-adic
  valuation identity $\nu_2(|w_n - w_m|^2) = \nu_2(h_n - h_m)$ for all $m < n$.

## Source correspondence

* `erdos193.tex` (`arXiv:2609.01766`), `\label{eq:recurrence}`: `walkUnit_two_mul_add`,
  `walkUnit_two_mul`, `walkUnit_two_mul_add_one`, `gaussianWalk_two_mul_add`,
  `gaussianWalk_two_mul`, `gaussianWalk_two_mul_add_one`.
* `erdos193.tex` (`arXiv:2609.01766`), `\label{eq:same-state}`: `odd_natAbs_norm_gaussianWalk_sub`,
  `norm_gaussianWalk_sub_pos_of_lt_of_walkUnit_eq`, `multiplicity_two_norm_gaussianWalk_sub`,
  `padicValInt_two_norm_gaussianWalk_sub`.
* `erdos193.tex` (`arXiv:2609.01766`), `\label{eq:points}`: `walkState`, `squareCorner`,
  `liftedPlanar`, `walkHeight`.
* `erdos193.tex` (`arXiv:2609.01766`), `\label{eq:all-pairs}`: `norm_liftedPlanar_sub_pos`,
  `padicValInt_two_norm_liftedPlanar_sub`, `multiplicity_two_norm_liftedPlanar_sub`.
* `erdos193.tex` (`arXiv:2609.01766`), `\label{eq:steps}`: `liftedPlanar_succ_sub`,
  `walkHeight_succ_sub`, `exists_walkState_succ_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_01766

/-! ### Binary digit 1-count $s_2(n)$ -/

/-- The number $s_2(n)$ of ones in the binary expansion of a natural number $n$, defined as the sum
of its base-$2$ digits. -/
def binaryOnes (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- Unfolding identity expressing `binaryOnes` as the sum of `Nat.digits 2 n`. -/
theorem binaryOnes_def (n : ℕ) : binaryOnes n = (Nat.digits 2 n).sum := by
  rfl

/-- Zero has no ones in its binary expansion. -/
@[simp]
theorem binaryOnes_zero : binaryOnes 0 = 0 := by
  simp [binaryOnes]

/-- One has a single one in its binary expansion. -/
@[simp]
theorem binaryOnes_one : binaryOnes 1 = 1 := by
  simp [binaryOnes]

private lemma list_sum_eq_count_one_of_lt_two :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < 2) → L.sum = L.count 1
  | [], _ => rfl
  | d :: L, h => by
    have hd : d < 2 := h d List.mem_cons_self
    have ih := list_sum_eq_count_one_of_lt_two (fun x hx ↦ h x (List.mem_cons_of_mem d hx))
    interval_cases d <;> simp [ih, add_comm]

/-- Because every base-$2$ digit lies in $\{0, 1\}$, `binaryOnes n` equals the number of occurrences
of the digit $1$ in `Nat.digits 2 n`. -/
theorem binaryOnes_eq_count_one (n : ℕ) : binaryOnes n = (Nat.digits 2 n).count 1 :=
  list_sum_eq_count_one_of_lt_two (fun _ hd ↦ Nat.digits_lt_base Nat.one_lt_two hd)

/-- Multiplying a natural number by $2$ preserves the number of ones in its binary expansion. -/
@[simp]
theorem binaryOnes_two_mul (n : ℕ) : binaryOnes (2 * n) = binaryOnes n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [binaryOnes, Nat.digits_base_mul Nat.one_lt_two (Nat.pos_of_ne_zero hn), List.sum_cons,
      zero_add, ← binaryOnes]

/-- Appending a least-significant binary digit $1$ increments the binary $1$-count by one. -/
@[simp]
theorem binaryOnes_two_mul_add_one (n : ℕ) : binaryOnes (2 * n + 1) = binaryOnes n + 1 := by
  rw [binaryOnes, add_comm (2 * n) 1,
    Nat.digits_add 2 Nat.one_lt_two 1 n (by decide) (Or.inl (by decide)),
    List.sum_cons, add_comm, ← binaryOnes]

/-- Binary-shift identity $s_2(2n + \varepsilon) = s_2(n) + \varepsilon$ for
$\varepsilon \in \{0, 1\}$. -/
theorem binaryOnes_two_mul_add {n ε : ℕ} (hε : ε = 0 ∨ ε = 1) :
    binaryOnes (2 * n + ε) = binaryOnes n + ε := by
  rcases hε with rfl | rfl <;> simp

/-- Binary-shift identity $s_2(2n + \varepsilon) = s_2(n) + \varepsilon$ for any $\varepsilon < 2$.
-/
theorem binaryOnes_two_mul_add_of_lt_two {n ε : ℕ} (hε : ε < 2) :
    binaryOnes (2 * n + ε) = binaryOnes n + ε := by
  interval_cases ε <;> simp

/-- Multiplying by any power of $2$ preserves the binary $1$-count: $s_2(2^t n) = s_2(n)$. -/
theorem binaryOnes_two_pow_mul (t n : ℕ) : binaryOnes (2 ^ t * n) = binaryOnes n := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', mul_assoc, binaryOnes_two_mul, ih]

private lemma binaryOnes_two_pow_mul_add_sub_one (t : ℕ) :
    ∀ m : ℕ, binaryOnes (2 ^ t * m + (2 ^ t - 1)) = binaryOnes m + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro m
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hshift : 2 ^ (t + 1) * m + (2 ^ (t + 1) - 1) = 2 ^ t * (2 * m + 1) + (2 ^ t - 1) := by
      have h1 : 2 ^ (t + 1) * m = 2 * (2 ^ t * m) := by ring
      have h2 : 2 ^ t * (2 * m + 1) = 2 * (2 ^ t * m) + 2 ^ t := by ring
      have h3 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      omega
    rw [hshift, ih (2 * m + 1), binaryOnes_two_mul_add_one]
    omega

/-- The binary expansion of $2^b - 1$ consists of $b$ ones, so $s_2(2^b - 1) = b$. -/
theorem binaryOnes_two_pow_sub_one (b : ℕ) : binaryOnes (2 ^ b - 1) = b := by
  simpa using binaryOnes_two_pow_mul_add_sub_one b 0

/-! ### Gaussian unit $i$, unit step sequence $u_n$, and Gaussian walk $z_n$ -/

/-- The imaginary unit $i = \langle 0, 1 \rangle$ in the ring of Gaussian integers $\mathbb{Z}[i]$.
-/
def gaussianI : GaussianInt :=
  ⟨0, 1⟩

/-- Unfolding identity for `gaussianI`. -/
theorem gaussianI_def : gaussianI = ⟨0, 1⟩ := by rfl

/-- The real part of the Gaussian unit $i$ is $0$. -/
@[simp] theorem gaussianI_re : gaussianI.re = 0 := by rfl

/-- The imaginary part of the Gaussian unit $i$ is $1$. -/
@[simp] theorem gaussianI_im : gaussianI.im = 1 := by rfl

/-- Under the canonical embedding $\mathbb{Z}[i] \hookrightarrow \mathbb{C}$, `gaussianI` maps to
`Complex.I`. -/
@[simp]
theorem toComplex_gaussianI : (gaussianI : ℂ) = Complex.I := by
  simp [gaussianI, GaussianInt.toComplex_def]

/-- The algebraic norm $|i|^2$ of `gaussianI` in $\mathbb{Z}[i]$ equals $1$. -/
@[simp]
theorem norm_gaussianI : gaussianI.norm = 1 := by
  simp [gaussianI, Zsqrtd.norm]

/-- In $\mathbb{Z}[i]$, the square of $i$ is $-1$. -/
theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  ext <;> simp [sq]

/-- In $\mathbb{Z}[i]$, the cube of $i$ is $-i$. -/
theorem gaussianI_pow_three : gaussianI ^ 3 = -gaussianI := by
  rw [show 3 = 2 + 1 from rfl, pow_add, pow_one, gaussianI_sq, neg_one_mul]

/-- In $\mathbb{Z}[i]$, the fourth power of $i$ is $1$. -/
theorem gaussianI_pow_four : gaussianI ^ 4 = 1 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, gaussianI_sq, neg_one_mul, neg_neg]

/-- Powers of $i$ in $\mathbb{Z}[i]$ depend only on the exponent modulo $4$. -/
theorem gaussianI_pow_mod_four (k : ℕ) : gaussianI ^ (k % 4) = gaussianI ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, gaussianI_pow_four, one_pow, one_mul]

/-- Two natural-number powers of $i$ in $\mathbb{Z}[i]$ are equal if and only if their exponents are
congruent modulo $4$. -/
theorem gaussianI_pow_eq_iff {a b : ℕ} : gaussianI ^ a = gaussianI ^ b ↔ a % 4 = b % 4 := by
  constructor
  · intro h
    rw [← gaussianI_pow_mod_four a, ← gaussianI_pow_mod_four b] at h
    have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
    have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
    generalize a % 4 = ra at ha h
    generalize b % 4 = rb at hb h
    interval_cases ra <;> interval_cases rb <;>
      simp_all [Zsqrtd.ext_iff, gaussianI_sq, gaussianI_pow_three]
  · intro h
    rw [← gaussianI_pow_mod_four a, ← gaussianI_pow_mod_four b, h]

/-- The $n$-th Gaussian unit step $u_n = i^{s_2(n)} \in \mathbb{Z}[i]$. -/
def walkUnit (n : ℕ) : GaussianInt :=
  gaussianI ^ binaryOnes n

/-- The $n$-th position $z_n = \sum_{0 \le r < n} u_r \in \mathbb{Z}[i]$ of the Gaussian-lattice
walk. -/
def gaussianWalk (n : ℕ) : GaussianInt :=
  ∑ r ∈ Finset.range n, walkUnit r

/-- Unfolding identity for `walkUnit`. -/
theorem walkUnit_def (n : ℕ) : walkUnit n = gaussianI ^ binaryOnes n := by rfl

/-- Unfolding identity for `gaussianWalk`. -/
theorem gaussianWalk_def (n : ℕ) : gaussianWalk n = ∑ r ∈ Finset.range n, walkUnit r := by rfl

/-- The initial step direction is $u_0 = 1$. -/
@[simp] theorem walkUnit_zero : walkUnit 0 = 1 := by simp [walkUnit]

/-- The Gaussian walk starts at the origin $z_0 = 0$. -/
@[simp] theorem gaussianWalk_zero : gaussianWalk 0 = 0 := by simp [gaussianWalk]

/-- Advancing one step in the Gaussian walk adds the step unit $u_n$: $z_{n+1} = z_n + u_n$. -/
theorem gaussianWalk_succ (n : ℕ) : gaussianWalk (n + 1) = gaussianWalk n + walkUnit n := by
  simp [gaussianWalk, Finset.sum_range_succ]

/-- Successive displacement identity $z_{n+1} - z_n = u_n$ for the Gaussian walk. -/
@[simp]
theorem gaussianWalk_succ_sub (n : ℕ) : gaussianWalk (n + 1) - gaussianWalk n = walkUnit n := by
  rw [gaussianWalk_succ, add_sub_cancel_left]

/-- Every step vector $u_n$ has Gaussian norm $|u_n|^2 = 1$. -/
theorem norm_walkUnit (n : ℕ) : (walkUnit n).norm = 1 := by
  change Zsqrtd.normMonoidHom (gaussianI ^ binaryOnes n) = 1
  rw [map_pow]
  simp [Zsqrtd.normMonoidHom]

/-- Consecutive terms of `gaussianWalk` differ by a Gaussian integer of norm $1$, making $(z_n)$ a
nearest-neighbor walk in $\mathbb{Z}[i]$. -/
theorem norm_gaussianWalk_succ_sub (n : ℕ) :
    (gaussianWalk (n + 1) - gaussianWalk n).norm = 1 := by
  rw [gaussianWalk_succ_sub, norm_walkUnit]

/-- Binary-shift recurrence $u_{2n+\varepsilon} = i^\varepsilon u_n$ for $\varepsilon \in \{0, 1\}$.
-/
theorem walkUnit_two_mul_add {n ε : ℕ} (hε : ε = 0 ∨ ε = 1) :
    walkUnit (2 * n + ε) = gaussianI ^ ε * walkUnit n := by
  rw [walkUnit, binaryOnes_two_mul_add hε, add_comm, pow_add, ← walkUnit]

/-- Even-index step recurrence $u_{2n} = u_n$. -/
@[simp]
theorem walkUnit_two_mul (n : ℕ) : walkUnit (2 * n) = walkUnit n := by
  simpa using walkUnit_two_mul_add (n := n) (ε := 0) (Or.inl rfl)

/-- Odd-index step recurrence $u_{2n+1} = i u_n$. -/
@[simp]
theorem walkUnit_two_mul_add_one (n : ℕ) : walkUnit (2 * n + 1) = gaussianI * walkUnit n := by
  simpa using walkUnit_two_mul_add (n := n) (ε := 1) (Or.inr rfl)

/-- Even-index Gaussian-walk recurrence $z_{2n} = (1 + i) z_n$. -/
@[simp]
theorem gaussianWalk_two_mul (n : ℕ) :
    gaussianWalk (2 * n) = (1 + gaussianI) * gaussianWalk n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep, gaussianWalk_succ, gaussianWalk_succ, ih, walkUnit_two_mul, walkUnit_two_mul_add_one,
      gaussianWalk_succ]
    ring

/-- Odd-index Gaussian-walk recurrence $z_{2n+1} = (1 + i) z_n + u_n$. -/
@[simp]
theorem gaussianWalk_two_mul_add_one (n : ℕ) :
    gaussianWalk (2 * n + 1) = (1 + gaussianI) * gaussianWalk n + walkUnit n := by
  rw [gaussianWalk_succ, gaussianWalk_two_mul, walkUnit_two_mul]

/-- Binary-shift recurrence $z_{2n+\varepsilon} = (1 + i) z_n + \varepsilon u_n$ for
$\varepsilon \in \{0, 1\}$. -/
theorem gaussianWalk_two_mul_add {n ε : ℕ} (hε : ε = 0 ∨ ε = 1) :
    gaussianWalk (2 * n + ε) =
      (1 + gaussianI) * gaussianWalk n + (ε : GaussianInt) * walkUnit n := by
  rcases hε with rfl | rfl <;> simp

/-! ### Same-state 2-adic valuation identity -/

private lemma walkUnit_re_add_im_emod_two (n : ℕ) :
    ((walkUnit n).re + (walkUnit n).im) % 2 = 1 := by
  rw [walkUnit, ← gaussianI_pow_mod_four (binaryOnes n)]
  have hm : binaryOnes n % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize binaryOnes n % 4 = r at hm
  interval_cases r <;> simp [gaussianI_sq, gaussianI_pow_three]

private lemma gaussianWalk_re_add_im_emod_two (n : ℕ) :
    ((gaussianWalk n).re + (gaussianWalk n).im) % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gaussianWalk_succ, Zsqrtd.re_add, Zsqrtd.im_add]
    have hu := walkUnit_re_add_im_emod_two n
    have hsum :
        (gaussianWalk n).re + (walkUnit n).re + ((gaussianWalk n).im + (walkUnit n).im) =
          ((gaussianWalk n).re + (gaussianWalk n).im) + ((walkUnit n).re + (walkUnit n).im) := by
      ring
    rw [hsum, Int.add_emod, ih, hu]
    push_cast
    omega

private lemma norm_emod_two_eq_re_add_im_emod_two (z : GaussianInt) :
    z.norm % 2 = (z.re + z.im) % 2 := by
  have hsq : z.norm = (z.re + z.im) * (z.re + z.im) - 2 * (z.re * z.im) := by
    simp only [Zsqrtd.norm]
    ring
  set s : ℤ := z.re + z.im
  have hs : s * s % 2 = s % 2 := by
    have hdiv : s = 2 * (s / 2) + s % 2 := by omega
    have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have : s * s = 2 * (2 * (s / 2) * (s / 2)) := by
        conv_lhs => rw [hdiv, h0]
        ring
      omega
    · have : s * s = 2 * (2 * (s / 2) * (s / 2) + 2 * (s / 2)) + 1 := by
        conv_lhs => rw [hdiv, h1]
        ring
      omega
  omega

/-- Whenever $m < n$ and $n - m$ is odd, the squared distance $|z_n - z_m|^2$ is an odd natural
number, because $z_n - z_m$ is a sum of an odd number of Gaussian units. -/
theorem odd_natAbs_norm_gaussianWalk_sub {m n : ℕ} (hmn : m < n) (hodd : Odd (n - m)) :
    Odd (gaussianWalk n - gaussianWalk m).norm.natAbs := by
  set z : GaussianInt := gaussianWalk n - gaussianWalk m
  have hmod : z.norm % 2 = 1 := by
    rw [norm_emod_two_eq_re_add_im_emod_two]
    have hreim :
        z.re + z.im =
          ((gaussianWalk n).re + (gaussianWalk n).im) -
            ((gaussianWalk m).re + (gaussianWalk m).im) := by
      simp only [z, Zsqrtd.re_sub, Zsqrtd.im_sub]
      ring
    have hn := gaussianWalk_re_add_im_emod_two n
    have hm := gaussianWalk_re_add_im_emod_two m
    have hd : (n - m) % 2 = 1 := Nat.odd_iff.mp hodd
    have hsub_cast : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Int.ofNat_sub (le_of_lt hmn)
    omega
  rw [Nat.odd_iff]
  have hnorm : (z.norm.natAbs : ℤ) = z.norm := GaussianInt.abs_natCast_norm z
  omega

private lemma neg_gaussianI_mul_gaussianI_mul (z : GaussianInt) :
    (-gaussianI) * (gaussianI * z) = z := by
  calc
    (-gaussianI) * (gaussianI * z) = -(gaussianI ^ 2) * z := by ring
    _ = z := by rw [gaussianI_sq, neg_neg, one_mul]

private lemma norm_pos_and_multiplicity_two_gaussianWalk_sub :
    ∀ {n m : ℕ}, m < n → walkUnit m = walkUnit n →
      0 < (gaussianWalk n - gaussianWalk m).norm ∧
        multiplicity 2 (gaussianWalk n - gaussianWalk m).norm.natAbs = multiplicity 2 (n - m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hmn hu
    by_cases hdvd : 2 ∣ n - m
    · set a : ℕ := m / 2
      set b : ℕ := n / 2
      set ε : ℕ := m % 2
      have hε : ε = 0 ∨ ε = 1 := by omega
      have hm_eq : m = 2 * a + ε := by omega
      have hn_eq : n = 2 * b + ε := by omega
      have hab : a < b := by omega
      have hbn : b < n := by omega
      have hsub : n - m = 2 * (b - a) := by omega
      have hua : walkUnit a = walkUnit b := by
        rw [hm_eq, hn_eq, walkUnit_two_mul_add hε, walkUnit_two_mul_add hε] at hu
        rcases hε with h0 | h1
        · simpa [h0] using hu
        · rw [h1, pow_one] at hu
          simpa only [neg_gaussianI_mul_gaussianI_mul] using congr_arg ((-gaussianI) * ·) hu
      have hwalk :
          gaussianWalk n - gaussianWalk m =
            (1 + gaussianI) * (gaussianWalk b - gaussianWalk a) := by
        rw [hm_eq, hn_eq, gaussianWalk_two_mul_add hε, gaussianWalk_two_mul_add hε, hua]
        ring
      have hnorm_one_add_i : (1 + gaussianI).norm = 2 := by
        simp [Zsqrtd.norm, gaussianI]
      have hnorm_eq :
          (gaussianWalk n - gaussianWalk m).norm = 2 * (gaussianWalk b - gaussianWalk a).norm := by
        rw [hwalk, Zsqrtd.norm_mul, hnorm_one_add_i]
      obtain ⟨hpos_ba, hmult_ba⟩ := ih b hbn hab hua
      refine ⟨by omega, ?_⟩
      have hnatAbs_eq :
          (gaussianWalk n - gaussianWalk m).norm.natAbs =
            2 * (gaussianWalk b - gaussianWalk a).norm.natAbs := by
        rw [hnorm_eq, Int.natAbs_mul]
        rfl
      have hba_ne : (gaussianWalk b - gaussianWalk a).norm.natAbs ≠ 0 := by
        have := GaussianInt.abs_natCast_norm (gaussianWalk b - gaussianWalk a)
        omega
      have hd_ne : b - a ≠ 0 := by omega
      rw [hnatAbs_eq, hsub, Nat.multiplicity_mul (by decide) hba_ne,
        Nat.multiplicity_mul (by decide) hd_ne, hmult_ba]
    · have hodd_nm : Odd (n - m) := by
        rw [Nat.odd_iff]
        omega
      have hodd_norm : Odd (gaussianWalk n - gaussianWalk m).norm.natAbs :=
        odd_natAbs_norm_gaussianWalk_sub hmn hodd_nm
      have hnorm_mod : (gaussianWalk n - gaussianWalk m).norm.natAbs % 2 = 1 :=
        Nat.odd_iff.mp hodd_norm
      have hpos : 0 < (gaussianWalk n - gaussianWalk m).norm := by
        have := GaussianInt.abs_natCast_norm (gaussianWalk n - gaussianWalk m)
        omega
      have hnot_dvd_norm : ¬ 2 ∣ (gaussianWalk n - gaussianWalk m).norm.natAbs := by
        omega
      rw [multiplicity_eq_zero_of_not_dvd hnot_dvd_norm, multiplicity_eq_zero_of_not_dvd hdvd]
      exact ⟨hpos, rfl⟩

/-- Whenever $m < n$ and $u_m = u_n$, the squared modulus $|z_n - z_m|^2$ is strictly positive. -/
theorem norm_gaussianWalk_sub_pos_of_lt_of_walkUnit_eq {m n : ℕ} (hmn : m < n)
    (hu : walkUnit m = walkUnit n) : 0 < (gaussianWalk n - gaussianWalk m).norm :=
  (norm_pos_and_multiplicity_two_gaussianWalk_sub hmn hu).1

/-- Whenever $m < n$ and $u_m = u_n$, the walk positions $z_m$ and $z_n$ are distinct. -/
theorem gaussianWalk_sub_ne_zero_of_lt_of_walkUnit_eq {m n : ℕ} (hmn : m < n)
    (hu : walkUnit m = walkUnit n) : gaussianWalk n - gaussianWalk m ≠ 0 :=
  GaussianInt.norm_pos.mp (norm_gaussianWalk_sub_pos_of_lt_of_walkUnit_eq hmn hu)

/-- Same-state $2$-adic valuation identity (natural-number multiplicity form): if $m < n$ and
$u_m = u_n$, then $\nu_2(|z_n - z_m|^2) = \nu_2(n - m)$. -/
theorem multiplicity_two_norm_gaussianWalk_sub {m n : ℕ} (hmn : m < n)
    (hu : walkUnit m = walkUnit n) :
    multiplicity 2 (gaussianWalk n - gaussianWalk m).norm.natAbs = multiplicity 2 (n - m) :=
  (norm_pos_and_multiplicity_two_gaussianWalk_sub hmn hu).2

/-- Same-state $2$-adic valuation identity (`padicValInt` form): if $m < n$ and $u_m = u_n$, then
$\nu_2(|z_n - z_m|^2) = \nu_2(n - m)$. -/
theorem padicValInt_two_norm_gaussianWalk_sub {m n : ℕ} (hmn : m < n)
    (hu : walkUnit m = walkUnit n) :
    padicValInt 2 (gaussianWalk n - gaussianWalk m).norm = multiplicity 2 (n - m) := by
  rw [padicValInt, multiplicity_two_norm_gaussianWalk_sub hmn hu]

/-! ### State tags, unit-square corners, lifted walk, and all-pairs 2-adic valuation -/

/-- The state tag $\alpha_n = s_2(n) \bmod 4 \in \{0, 1, 2, 3\}$ uniquely determined by
$u_n = i^{\alpha_n}$. -/
def walkState (n : ℕ) : ℕ :=
  binaryOnes n % 4

/-- Unfolding identity for `walkState`. -/
theorem walkState_def (n : ℕ) : walkState n = binaryOnes n % 4 := by
  rfl

/-- At $n = 0$, the state tag is $\alpha_0 = 0$. -/
@[simp]
theorem walkState_zero : walkState 0 = 0 := by
  simp [walkState]

/-- Every state tag $\alpha_n$ belongs to $\{0, 1, 2, 3\}$. -/
theorem walkState_lt_four (n : ℕ) : walkState n < 4 :=
  Nat.mod_lt _ (by decide)

/-- Raising $i$ to the state tag $\alpha_n$ recovers the step unit $u_n$. -/
@[simp]
theorem gaussianI_pow_walkState (n : ℕ) : gaussianI ^ walkState n = walkUnit n :=
  gaussianI_pow_mod_four (binaryOnes n)

/-- Two indices have equal step units $u_m = u_n$ if and only if they have equal state tags
$\alpha_m = \alpha_n$. -/
theorem walkUnit_eq_walkUnit_iff {m n : ℕ} : walkUnit m = walkUnit n ↔ walkState m = walkState n :=
  gaussianI_pow_eq_iff

/-- Uniqueness of the state tag $\alpha_n \in \{0, 1, 2, 3\}$ satisfying $u_n = i^{\alpha_n}$. -/
theorem eq_walkState_of_lt_four {n a : ℕ} (ha : a < 4) (hu : walkUnit n = gaussianI ^ a) :
    a = walkState n := by
  have h := gaussianI_pow_eq_iff.mp hu.symm
  simpa [walkState, Nat.mod_eq_of_lt ha] using h

/-- Every ordered pair $(j, k) \in \{0, 1, 2, 3\}^2$ occurs infinitely often (in particular, at
least once) as a consecutive state transition $(\alpha_n, \alpha_{n+1})$. -/
theorem exists_walkState_succ_eq {j k : ℕ} (hj : j < 4) (hk : k < 4) :
    ∃ n : ℕ, walkState n = j ∧ walkState (n + 1) = k := by
  let b : ℕ := k + 3
  let t : ℕ := 3 * k + j + 1
  let n : ℕ := 2 ^ t * (2 * (2 ^ b - 1)) + (2 ^ t - 1)
  refine ⟨n, ?_, ?_⟩
  · have hbn : binaryOnes n = 4 * (k + 1) + j := by
      rw [binaryOnes_two_pow_mul_add_sub_one, binaryOnes_two_mul, binaryOnes_two_pow_sub_one]
      omega
    rw [walkState, hbn]
    omega
  · have hb_pow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have ht_pow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hsucc_b : 2 * (2 ^ b - 1) + 1 = 2 ^ (b + 1) - 1 := by
      have hb_mul : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
      omega
    have hn1 : n + 1 = 2 ^ t * (2 ^ (b + 1) - 1) := by
      calc
        n + 1 = 2 ^ t * (2 * (2 ^ b - 1)) + ((2 ^ t - 1) + 1) := by omega
        _ = 2 ^ t * (2 * (2 ^ b - 1)) + 2 ^ t * 1 := by rw [Nat.sub_add_cancel ht_pow, mul_one]
        _ = 2 ^ t * (2 * (2 ^ b - 1) + 1) := by rw [← mul_add]
        _ = 2 ^ t * (2 ^ (b + 1) - 1) := by rw [hsucc_b]
    have hbn1 : binaryOnes (n + 1) = k + 4 := by
      rw [hn1, binaryOnes_two_pow_mul, binaryOnes_two_pow_sub_one]
    rw [walkState, hbn1]
    omega

/-- The four unit-square corner offsets in $\mathbb{Z}[i]$ in cyclic order, indexed modulo $4$:
$c_0 = 0$, $c_1 = i$, $c_2 = -1 + i$, and $c_3 = -1$. -/
def squareCorner (k : ℕ) : GaussianInt :=
  match k % 4 with
  | 0 => 0
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 1⟩
  | _ => ⟨-1, 0⟩

/-- Unfolding identity for `squareCorner`. -/
theorem squareCorner_def (k : ℕ) :
    squareCorner k =
      match k % 4 with
      | 0 => 0
      | 1 => ⟨0, 1⟩
      | 2 => ⟨-1, 1⟩
      | _ => ⟨-1, 0⟩ := by
  rfl

/-- Corner $c_0 = 0$. -/
@[simp] theorem squareCorner_zero : squareCorner 0 = 0 := by rfl

/-- Corner $c_1 = i = \langle 0, 1 \rangle$. -/
@[simp] theorem squareCorner_one : squareCorner 1 = ⟨0, 1⟩ := by rfl

/-- Corner $c_2 = -1 + i = \langle -1, 1 \rangle$. -/
@[simp] theorem squareCorner_two : squareCorner 2 = ⟨-1, 1⟩ := by rfl

/-- Corner $c_3 = -1 = \langle -1, 0 \rangle$. -/
@[simp] theorem squareCorner_three : squareCorner 3 = ⟨-1, 0⟩ := by rfl

/-- The corner sequence $c_k$ depends only on $k \bmod 4$. -/
@[simp]
theorem squareCorner_mod_four (k : ℕ) : squareCorner (k % 4) = squareCorner k := by
  simp [squareCorner]

/-- The lifted planar coordinate $w_n = 2 z_n + c_{\alpha_n} \in \mathbb{Z}[i]$. -/
def liftedPlanar (n : ℕ) : GaussianInt :=
  2 * gaussianWalk n + squareCorner (walkState n)

/-- The lifted height coordinate $h_n = 4n + \alpha_n \in \mathbb{Z}$. -/
def walkHeight (n : ℕ) : ℤ :=
  4 * (n : ℤ) + (walkState n : ℤ)

/-- Unfolding identity for `liftedPlanar`. -/
theorem liftedPlanar_def (n : ℕ) :
    liftedPlanar n = 2 * gaussianWalk n + squareCorner (walkState n) := by rfl

/-- Unfolding identity for `walkHeight`. -/
theorem walkHeight_def (n : ℕ) : walkHeight n = 4 * (n : ℤ) + (walkState n : ℤ) := by rfl

/-- At $n = 0$, the lifted planar coordinate is $w_0 = 0$. -/
@[simp] theorem liftedPlanar_zero : liftedPlanar 0 = 0 := by simp [liftedPlanar]

/-- At $n = 0$, the lifted height coordinate is $h_0 = 0$. -/
@[simp] theorem walkHeight_zero : walkHeight 0 = 0 := by simp [walkHeight]

/-- Chord difference formula $w_n - w_m = 2(z_n - z_m) + c_{\alpha_n} - c_{\alpha_m}$ for the lifted
planar sequence. -/
theorem liftedPlanar_sub (m n : ℕ) :
    liftedPlanar n - liftedPlanar m =
      2 * (gaussianWalk n - gaussianWalk m) +
        squareCorner (walkState n) - squareCorner (walkState m) := by
  rw [liftedPlanar, liftedPlanar]
  ring

/-- Chord difference formula $h_n - h_m = 4(n - m) + \alpha_n - \alpha_m$ for the height sequence.
-/
theorem walkHeight_sub (m n : ℕ) :
    walkHeight n - walkHeight m =
      4 * ((n : ℤ) - (m : ℤ)) + (walkState n : ℤ) - (walkState m : ℤ) := by
  rw [walkHeight, walkHeight]
  ring

/-- Successive planar displacement identity
$w_{n+1} - w_n = 2 i^{\alpha_n} + c_{\alpha_{n+1}} - c_{\alpha_n}$. -/
theorem liftedPlanar_succ_sub (n : ℕ) :
    liftedPlanar (n + 1) - liftedPlanar n =
      2 * gaussianI ^ walkState n +
        squareCorner (walkState (n + 1)) - squareCorner (walkState n) := by
  rw [liftedPlanar_sub, gaussianWalk_succ_sub, gaussianI_pow_walkState]

/-- Successive height displacement identity $h_{n+1} - h_n = 4 + \alpha_{n+1} - \alpha_n$. -/
theorem walkHeight_succ_sub (n : ℕ) :
    walkHeight (n + 1) - walkHeight n =
      4 + (walkState (n + 1) : ℤ) - (walkState n : ℤ) := by
  rw [walkHeight_sub]
  push_cast
  ring

/-- For every $m < n$, the height increment $h_n - h_m$ is strictly positive. -/
theorem walkHeight_sub_pos {m n : ℕ} (hmn : m < n) : 0 < walkHeight n - walkHeight m := by
  have hm : walkState m < 4 := walkState_lt_four m
  have hn : walkState n < 4 := walkState_lt_four n
  rw [walkHeight, walkHeight]
  omega

/-- The height sequence $n \mapsto h_n$ is strictly increasing. -/
theorem strictMono_walkHeight : StrictMono walkHeight :=
  fun _ _ hmn ↦ sub_pos.mp (walkHeight_sub_pos hmn)

private lemma norm_two_mul_add_emod_four (z c : GaussianInt) :
    (2 * z + c).norm % 4 = c.norm % 4 := by
  have hexpand :
      (2 * z + c).norm = 4 * (z.re * z.re + z.re * c.re + z.im * z.im + z.im * c.im) + c.norm := by
    simp only [Zsqrtd.norm, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
    ring
  omega

private lemma padicValInt_two_eq_zero_of_emod_two_eq_one {w : ℤ} (hw : w % 2 = 1) :
    padicValInt 2 w = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  omega

private lemma padicValInt_two_eq_one_of_emod_four_eq_two {w : ℤ} (hw : w % 4 = 2) :
    padicValInt 2 w = 1 := by
  set q : ℤ := 2 * (w / 4) + 1
  have hw_eq : w = q * ((2 : ℕ) : ℤ) := by
    push_cast
    omega
  have hq_ne : q ≠ 0 := by omega
  have hq_mod : q % 2 = 1 := by omega
  rw [hw_eq, padicValInt_mul_eq_succ q hq_ne, padicValInt_two_eq_zero_of_emod_two_eq_one hq_mod]

private lemma padicValInt_two_eq_of_emod_four_cases {x y : ℤ}
    (h : (x % 2 = 1 ∧ y % 2 = 1) ∨ (x % 4 = 2 ∧ y % 4 = 2)) :
    padicValInt 2 x = padicValInt 2 y := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [padicValInt_two_eq_zero_of_emod_two_eq_one hx,
      padicValInt_two_eq_zero_of_emod_two_eq_one hy]
  · rw [padicValInt_two_eq_one_of_emod_four_eq_two hx,
      padicValInt_two_eq_one_of_emod_four_eq_two hy]

/-- For every $m < n$, the lifted planar squared distance $|w_n - w_m|^2$ is strictly positive. -/
theorem norm_liftedPlanar_sub_pos {m n : ℕ} (hmn : m < n) :
    0 < (liftedPlanar n - liftedPlanar m).norm := by
  by_cases hab : walkState m = walkState n
  · have hu : walkUnit m = walkUnit n := walkUnit_eq_walkUnit_iff.mpr hab
    have hpos := norm_gaussianWalk_sub_pos_of_lt_of_walkUnit_eq hmn hu
    have hdiff : liftedPlanar n - liftedPlanar m = 2 * (gaussianWalk n - gaussianWalk m) := by
      rw [liftedPlanar_sub, hab]
      ring
    have hnorm2 : (2 : GaussianInt).norm = 4 := by simp [Zsqrtd.norm]
    rw [hdiff, Zsqrtd.norm_mul, hnorm2]
    omega
  · have hrewrite :
        liftedPlanar n - liftedPlanar m =
          2 * (gaussianWalk n - gaussianWalk m) +
            (squareCorner (walkState n) - squareCorner (walkState m)) := by
      rw [liftedPlanar_sub]
      ring
    have hmod :=
      norm_two_mul_add_emod_four (gaussianWalk n - gaussianWalk m)
        (squareCorner (walkState n) - squareCorner (walkState m))
    rw [← hrewrite] at hmod
    have ha : walkState m < 4 := walkState_lt_four m
    have hb : walkState n < 4 := walkState_lt_four n
    have hnonneg : 0 ≤ (liftedPlanar n - liftedPlanar m).norm :=
      GaussianInt.norm_nonneg _
    have hcnorm :
        (squareCorner (walkState n) - squareCorner (walkState m)).norm % 4 ≠ 0 := by
      generalize walkState m = a at ha hab ⊢
      generalize walkState n = b at hb hab ⊢
      interval_cases a <;> interval_cases b <;> simp_all [Zsqrtd.norm]
    omega

/-- For every $m < n$, the lifted planar positions $w_m$ and $w_n$ are distinct. -/
theorem liftedPlanar_sub_ne_zero {m n : ℕ} (hmn : m < n) :
    liftedPlanar n - liftedPlanar m ≠ 0 :=
  GaussianInt.norm_pos.mp (norm_liftedPlanar_sub_pos hmn)

/-- All-pairs $2$-adic valuation identity (`padicValInt` form): for every $m < n$,
$\nu_2(|w_n - w_m|^2) = \nu_2(h_n - h_m)$. -/
theorem padicValInt_two_norm_liftedPlanar_sub {m n : ℕ} (hmn : m < n) :
    padicValInt 2 (liftedPlanar n - liftedPlanar m).norm =
      padicValInt 2 (walkHeight n - walkHeight m) := by
  by_cases hab : walkState m = walkState n
  · have hu : walkUnit m = walkUnit n := walkUnit_eq_walkUnit_iff.mpr hab
    have hz_pos := norm_gaussianWalk_sub_pos_of_lt_of_walkUnit_eq hmn hu
    have hz_ne : (gaussianWalk n - gaussianWalk m).norm ≠ 0 := ne_of_gt hz_pos
    have hdiff_w : liftedPlanar n - liftedPlanar m = 2 * (gaussianWalk n - gaussianWalk m) := by
      rw [liftedPlanar_sub, hab]
      ring
    have hnorm2 : (2 : GaussianInt).norm = 4 := by simp [Zsqrtd.norm]
    have hnorm_w :
        (liftedPlanar n - liftedPlanar m).norm = 4 * (gaussianWalk n - gaussianWalk m).norm := by
      rw [hdiff_w, Zsqrtd.norm_mul, hnorm2]
    have hdiff_h : walkHeight n - walkHeight m = 4 * ((n - m : ℕ) : ℤ) := by
      rw [walkHeight_sub, hab]
      omega
    have hd_ne : ((n - m : ℕ) : ℤ) ≠ 0 := by omega
    rw [hnorm_w, hdiff_h, padicValInt.mul (by decide) hz_ne, padicValInt.mul (by decide) hd_ne,
      padicValInt_two_norm_gaussianWalk_sub hmn hu, padicValInt.of_nat]
  · apply padicValInt_two_eq_of_emod_four_cases
    have hrewrite :
        liftedPlanar n - liftedPlanar m =
          2 * (gaussianWalk n - gaussianWalk m) +
            (squareCorner (walkState n) - squareCorner (walkState m)) := by
      rw [liftedPlanar_sub]
      ring
    have hmod_w :=
      norm_two_mul_add_emod_four (gaussianWalk n - gaussianWalk m)
        (squareCorner (walkState n) - squareCorner (walkState m))
    rw [← hrewrite] at hmod_w
    have hdiff_h :
        walkHeight n - walkHeight m =
          4 * ((n : ℤ) - (m : ℤ)) + (walkState n : ℤ) - (walkState m : ℤ) :=
      walkHeight_sub m n
    generalize (liftedPlanar n - liftedPlanar m).norm = wNorm at hmod_w ⊢
    generalize walkHeight n - walkHeight m = hDiff at hdiff_h ⊢
    have ha : walkState m < 4 := walkState_lt_four m
    have hb : walkState n < 4 := walkState_lt_four n
    generalize walkState m = a at ha hab hmod_w hdiff_h
    generalize walkState n = b at hb hab hmod_w hdiff_h
    interval_cases a <;> interval_cases b
    all_goals
      first
      | contradiction
      | simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, squareCorner_zero, squareCorner_one,
          squareCorner_two, squareCorner_three, Zsqrtd.norm, Zsqrtd.re_sub, Zsqrtd.im_sub,
          Zsqrtd.re_zero, Zsqrtd.im_zero] at hmod_w hdiff_h
        omega

/-- All-pairs $2$-adic valuation identity (natural-number multiplicity form): for every $m < n$,
$\nu_2(|w_n - w_m|^2) = \nu_2(h_n - h_m)$. -/
theorem multiplicity_two_norm_liftedPlanar_sub {m n : ℕ} (hmn : m < n) :
    multiplicity 2 (liftedPlanar n - liftedPlanar m).norm.natAbs =
      multiplicity 2 (walkHeight n - walkHeight m).natAbs :=
  padicValInt_two_norm_liftedPlanar_sub hmn

end Papers.arxiv_2609_01766
