module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Function Growth and Input-Size Transformations

This module formalizes Appendix A (`appendix.tex`) of Ježil and Tsintsilidas (`arXiv:2602.19934`):

- **Section A.1 (`sec:input`)**: Existence of fixed points `k = g (n * k)` for sublinear,
  unbounded, monotone functions `g : ℕ → ℕ`, together with the polynomial upper bound under strong
  sublinearity (`g m ^ d ≤ m ^ (d - 1)`) and an explicit witness showing that bare `g m = o(m)`
  sublinearity can produce exponentially large fixed points.
- **Section A.2 (`sec:growth`)**: Analysis of the growth separation inequality
  `b₂ (n * b₁ n) ^ k < b₁ n` for monotone sub-identity functions `b₁, b₂` with `b₁`
  super-polynomially dominating `b₂`. We provide a counterexample to the literal inequality
  without a uniform polynomial-doubling assumption on `b₁`, prove the sharp repaired theorem under
  uniform polynomial doubling (`∀ᶠ n, b₁ (n * b₁ n) ≤ (b₁ n + 1) ^ k₀`), and verify polynomial
  doubling for standard bounds (`id`, `Nat.sqrt`, `Nat.log 2`, `Nat.log 2 ∘ Nat.log 2`).
-/

public section

namespace Papers.arxiv_2602_19934

/-! ### Section A.1: Transformation of Input Sizes -/

/-- A function `g : ℕ → ℕ` is *sublinear* (`g m = o(m)`) if for every positive constant `c`,
`c * g m < m` holds for all sufficiently large `m`. -/
@[expose] def IsSublinear (g : ℕ → ℕ) : Prop :=
  ∀ c ≥ 1, ∃ M, ∀ m ≥ M, c * g m < m

theorem IsSublinear.exists_bound {g : ℕ → ℕ} (hg : IsSublinear g) {c : ℕ} (hc : 1 ≤ c) :
    ∃ M, ∀ m ≥ M, c * g m < m := hg c hc

/-- A function `g : ℕ → ℕ` is *strongly sublinear* (`g m = O(m ^ (1 - 1 / d))`) if there exists
`d ≥ 2` such that `g m ^ d ≤ m ^ (d - 1)` for all sufficiently large `m`. -/
@[expose] def IsStronglySublinear (g : ℕ → ℕ) : Prop :=
  ∃ d ≥ 2, ∃ M, ∀ m ≥ M, g m ^ d ≤ m ^ (d - 1)

theorem IsStronglySublinear.exists_bound {g : ℕ → ℕ} (hg : IsStronglySublinear g) :
    ∃ d ≥ 2, ∃ M, ∀ m ≥ M, g m ^ d ≤ m ^ (d - 1) := hg

/-- A function `g : ℕ → ℕ` is *unbounded* if it exceeds every natural threshold. -/
@[expose] def IsUnbounded (g : ℕ → ℕ) : Prop :=
  ∀ B, ∃ m, B ≤ g m

theorem IsUnbounded.exists_ge {g : ℕ → ℕ} (hg : IsUnbounded g) (B : ℕ) :
    ∃ m, B ≤ g m := hg B

/-- Every strongly sublinear function is sublinear. -/
theorem IsStronglySublinear.isSublinear {g : ℕ → ℕ} (hg : IsStronglySublinear g) :
    IsSublinear g := by
  obtain ⟨d, hd, M, hM⟩ := hg
  intro c hc
  refine ⟨max M ((c + 1) ^ d), fun m hm => ?_⟩
  have hmM : M ≤ m := (le_max_left _ _).trans hm
  have hmc : (c + 1) ^ d ≤ m := (le_max_right _ _).trans hm
  have hpow : (c * g m) ^ d < m ^ d := by
    calc (c * g m) ^ d = c ^ d * g m ^ d := mul_pow c (g m) d
      _ ≤ c ^ d * m ^ (d - 1) := Nat.mul_le_mul_left _ (hM m hmM)
      _ < (c + 1) ^ d * m ^ (d - 1) := by
          have hmpos : 0 < m ^ (d - 1) := by
            have h1 : 1 ≤ m := le_trans (Nat.one_le_pow d (c + 1) (by omega)) hmc
            exact Nat.pow_pos (by omega)
          exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by omega)) hmpos
      _ ≤ m * m ^ (d - 1) := Nat.mul_le_mul_right _ hmc
      _ = m ^ d := by
          conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  by_contra hle
  push Not at hle
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hle d) hpow

/-- **Appendix A.1 (`appendix.tex:5-29`)**: For any monotone, unbounded, sublinear function
`g : ℕ → ℕ`, for all sufficiently large `n` there exists a positive natural number `k` solving
`g (n * k) = k`. -/
theorem exists_fixedPoint_mul {g : ℕ → ℕ} (hmono : Monotone g) (hunbdd : IsUnbounded g)
    (hsub : IsSublinear g) :
    ∃ n₀, ∀ n ≥ n₀, ∃ k ≥ 1, g (n * k) = k := by
  classical
  obtain ⟨m₂, hm₂⟩ := hunbdd 2
  refine ⟨max m₂ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hgn : 2 ≤ g n := hm₂.trans (hmono ((le_max_left _ _).trans hn))
  obtain ⟨M, hM⟩ := hsub n hn1
  have hex : ∃ k, 1 ≤ k ∧ g (n * k) ≤ k := by
    refine ⟨max M 1, le_max_right _ _, ?_⟩
    have hge : M ≤ n * max M 1 := by
      have : max M 1 ≤ n * max M 1 := Nat.le_mul_of_pos_left _ (by omega)
      exact (le_max_left _ _).trans this
    have hlt := hM (n * max M 1) hge
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  let k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ g (n * k) ≤ k := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    have := hk_spec.2
    rw [hk1, mul_one] at this
    omega
  have hprev : ¬(1 ≤ k - 1 ∧ g (n * (k - 1)) ≤ k - 1) :=
    Nat.find_min hex (by omega : k - 1 < k)
  have hgt : k ≤ g (n * (k - 1)) := by
    have : ¬g (n * (k - 1)) ≤ k - 1 := fun h => hprev ⟨by omega, h⟩
    omega
  have hle_step : g (n * (k - 1)) ≤ g (n * k) :=
    hmono (Nat.mul_le_mul_left n (by omega))
  exact ⟨k, hk_spec.1, le_antisymm hk_spec.2 (hgt.trans hle_step)⟩

/-- Under strong sublinearity `g m ^ d ≤ m ^ (d - 1)` for `m ≥ M` (`d ≥ 2`), every positive
solution `k` to `g (n * k) = k` is polynomially bounded in `n`: `k ≤ max M (n ^ (d - 1))`. -/
theorem fixedPoint_mul_le_poly {g : ℕ → ℕ} {d M : ℕ} (hd : 2 ≤ d)
    (hM : ∀ m ≥ M, g m ^ d ≤ m ^ (d - 1)) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hfix : g (n * k) = k) :
    k ≤ max M (n ^ (d - 1)) := by
  by_cases hsmall : n * k < M
  · have : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
    exact le_trans (by omega) (le_max_left _ _)
  · push Not at hsmall
    have hpow : k ^ d ≤ n ^ (d - 1) * k ^ (d - 1) := by
      calc k ^ d = g (n * k) ^ d := by rw [hfix]
        _ ≤ (n * k) ^ (d - 1) := hM (n * k) hsmall
        _ = n ^ (d - 1) * k ^ (d - 1) := mul_pow n k (d - 1)
    have hpow' : k * k ^ (d - 1) ≤ n ^ (d - 1) * k ^ (d - 1) := by
      rwa [show k ^ d = k * k ^ (d - 1) by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']] at hpow
    have hpos : 0 < k ^ (d - 1) := Nat.pow_pos (by omega)
    exact le_trans (Nat.le_of_mul_le_mul_right hpow' hpos) (le_max_right _ _)

/-- Witness function `m ↦ 2 ^ ⌊log₂ m⌋ / (⌊log₂ m⌋ + 1)` showing that mere sublinearity
(`g m = o(m)`) is insufficient for polynomially bounded fixed points `k = g (n * k)`. -/
def logSublinearFn (m : ℕ) : ℕ :=
  if m = 0 then 0 else 2 ^ Nat.log 2 m / (Nat.log 2 m + 1)

private theorem two_pow_div_succ_mono : Monotone (fun t : ℕ => 2 ^ t / (t + 1)) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 : (2 ^ t / (t + 1)) * (t + 1) ≤ 2 ^ t := Nat.div_mul_le_self _ _
  have h2 : t + 2 ≤ 2 * (t + 1) := by omega
  calc (2 ^ t / (t + 1)) * (t + 2)
      ≤ (2 ^ t / (t + 1)) * (2 * (t + 1)) := Nat.mul_le_mul_left _ h2
    _ = 2 * ((2 ^ t / (t + 1)) * (t + 1)) := by ring
    _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 h1
    _ = 2 ^ (t + 1) := by rw [pow_succ']

/-- `logSublinearFn` is monotone, unbounded, and sublinear, yet every positive solution to
`logSublinearFn (n * k) = k` satisfies `2 ^ (n / 4) ≤ 2 * (n * k)` (exponential in `n`). -/
theorem logSublinearFn_properties :
    Monotone logSublinearFn ∧ IsUnbounded logSublinearFn ∧ IsSublinear logSublinearFn ∧
      ∀ n ≥ 4, ∀ k ≥ 1, logSublinearFn (n * k) = k → 2 ^ (n / 4) ≤ 2 * (n * k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = 0
    · subst ha; simp [logSublinearFn]
    · have hb : b ≠ 0 := by omega
      simp only [logSublinearFn, ha, hb, ↓reduceIte]
      exact two_pow_div_succ_mono (Nat.log_mono_right hab)
  · intro B
    refine ⟨2 ^ (2 * B + 2), ?_⟩
    have hne : 2 ^ (2 * B + 2) ≠ 0 := by positivity
    simp only [logSublinearFn, hne, ↓reduceIte, Nat.log_pow (by norm_num : 1 < 2)]
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hpow : ∀ t, (t + 1) * (2 * t + 3) ≤ 2 ^ (2 * t + 2) := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih =>
        have h1 : 2 ^ (2 * (t + 1) + 2) = 4 * 2 ^ (2 * t + 2) := by
          rw [show 2 * (t + 1) + 2 = (2 * t + 2) + 2 by omega, pow_add]; ring
        rw [h1]
        nlinarith
    have := hpow B
    nlinarith
  · intro c hc
    refine ⟨2 ^ (c + 1), fun m hm => ?_⟩
    have hm_pos : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos _) hm
    have hm_ne : m ≠ 0 := by omega
    simp only [logSublinearFn, hm_ne, ↓reduceIte]
    have hlog : c + 1 ≤ Nat.log 2 m := by
      have := Nat.log_mono_right (b := 2) hm
      rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
    have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm_ne
    have hdiv : (Nat.log 2 m + 1) * (2 ^ Nat.log 2 m / (Nat.log 2 m + 1)) ≤ 2 ^ Nat.log 2 m :=
      Nat.mul_div_le _ _
    have hc_lt : c < Nat.log 2 m + 1 := by omega
    have hq_pos : 0 < 2 ^ Nat.log 2 m / (Nat.log 2 m + 1) := by
      rw [Nat.div_pos_iff]
      refine ⟨by omega, ?_⟩
      have : ∀ t, t + 1 ≤ 2 ^ t := by
        intro t
        induction t with
        | zero => norm_num
        | succ t ih => rw [pow_succ']; omega
      exact this _
    calc c * (2 ^ Nat.log 2 m / (Nat.log 2 m + 1))
        < (Nat.log 2 m + 1) * (2 ^ Nat.log 2 m / (Nat.log 2 m + 1)) :=
          Nat.mul_lt_mul_of_pos_right hc_lt hq_pos
      _ ≤ 2 ^ Nat.log 2 m := hdiv
      _ ≤ m := h2
  · intro n hn k hk hfix
    have hnk_ne : n * k ≠ 0 := by positivity
    simp only [logSublinearFn, hnk_ne, ↓reduceIte] at hfix
    set t := Nat.log 2 (n * k) with ht
    have hlt_pow : n * k < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n * k)
    have hdiv_upper : 2 ^ t < (k + 1) * (t + 1) := by
      have hrem : 2 ^ t = (t + 1) * (2 ^ t / (t + 1)) + 2 ^ t % (t + 1) :=
        (Nat.div_add_mod (2 ^ t) (t + 1)).symm
      have hmod : 2 ^ t % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
      rw [hfix] at hrem
      nlinarith
    have hnk_lt : n * k < 2 * (k + 1) * (t + 1) := by
      have h2t : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
      calc n * k < 2 ^ (t + 1) := hlt_pow
        _ = 2 * 2 ^ t := h2t
        _ < 2 * ((k + 1) * (t + 1)) := Nat.mul_lt_mul_of_pos_left hdiv_upper (by norm_num)
        _ = 2 * (k + 1) * (t + 1) := by ring
    have hk_le : k + 1 ≤ 2 * k := by omega
    have hnk_lt2 : n * k < 4 * k * (t + 1) := by
      calc n * k < 2 * (k + 1) * (t + 1) := hnk_lt
        _ ≤ 2 * (2 * k) * (t + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk_le)
        _ = 4 * k * (t + 1) := by ring
    have hn_lt : n < 4 * (t + 1) := by
      have : n * k < (4 * (t + 1)) * k := by linarith
      exact Nat.lt_of_mul_lt_mul_right this
    have ht_ge : n / 4 ≤ t + 1 := by omega
    calc 2 ^ (n / 4) ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) ht_ge
      _ = 2 * 2 ^ t := by rw [pow_succ']
      _ ≤ 2 * (n * k) := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hnk_ne)

/-! ### Section A.2: Growth of Sublinear Functions -/

/-- A function `b₁ : ℕ → ℕ` *super-polynomially dominates* `b₂ : ℕ → ℕ` if for every exponent
`k : ℕ`, `b₂ x ^ k < b₁ x` holds for all sufficiently large `x`. -/
@[expose] def SuperPolyDominates (b₁ b₂ : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∃ x₀, ∀ x ≥ x₀, b₂ x ^ k < b₁ x

theorem SuperPolyDominates.eventually_gt {b₁ b₂ : ℕ → ℕ} (h : SuperPolyDominates b₁ b₂) (k : ℕ) :
    ∃ x₀, ∀ x ≥ x₀, b₂ x ^ k < b₁ x := h k

/-- A function `b : ℕ → ℕ` satisfies *uniform polynomial doubling* if there exists `k₀ ≥ 1` such
that `b (n * b n) ≤ b n ^ k₀` for all sufficiently large `n`. -/
@[expose] def HasPolyDoubling (b : ℕ → ℕ) : Prop :=
  ∃ k₀ ≥ 1, ∃ n₀, ∀ n ≥ n₀, b (n * b n) ≤ b n ^ k₀

theorem HasPolyDoubling.exists_exp {b : ℕ → ℕ} (h : HasPolyDoubling b) :
    ∃ k₀ ≥ 1, ∃ n₀, ∀ n ≥ n₀, b (n * b n) ≤ b n ^ k₀ := h

/-- A stronger sufficient condition for polynomial doubling: `b (n ^ 2) ≤ b n ^ k₀` eventually. -/
@[expose] def HasSquarePolyDoubling (b : ℕ → ℕ) : Prop :=
  ∃ k₀ ≥ 1, ∃ n₀, ∀ n ≥ n₀, b (n ^ 2) ≤ b n ^ k₀

theorem HasSquarePolyDoubling.exists_exp {b : ℕ → ℕ} (h : HasSquarePolyDoubling b) :
    ∃ k₀ ≥ 1, ∃ n₀, ∀ n ≥ n₀, b (n ^ 2) ≤ b n ^ k₀ := h

/-- For a monotone sub-identity function, square polynomial doubling implies `HasPolyDoubling`. -/
theorem HasSquarePolyDoubling.hasPolyDoubling {b : ℕ → ℕ} (hmono : Monotone b)
    (hle : ∀ x, b x ≤ x) (hsq : HasSquarePolyDoubling b) : HasPolyDoubling b := by
  obtain ⟨k₀, hk₀, n₀, hn₀⟩ := hsq
  refine ⟨k₀, hk₀, n₀, fun n hn => ?_⟩
  have hmul : n * b n ≤ n ^ 2 := by
    calc n * b n ≤ n * n := Nat.mul_le_mul_left n (hle n)
      _ = n ^ 2 := (sq n).symm
  exact (hmono hmul).trans (hn₀ n hn)

/-- **Repaired Appendix A.2 (`appendix.tex:31-53`)**: If `b₁` is unbounded, super-polynomially
dominates `b₂`, and satisfies uniform polynomial doubling (`b₁ (n * b₁ n) ≤ b₁ n ^ k₀`
eventually), then for every `k : ℕ`, `b₂ (n * b₁ n) ^ k < b₁ n` for all sufficiently large `n`. -/
theorem growth_inequality_of_polyDoubling {b₁ b₂ : ℕ → ℕ} (hmono₁ : Monotone b₁)
    (hunbdd₁ : IsUnbounded b₁) (hdom : SuperPolyDominates b₁ b₂)
    (hdbl : HasPolyDoubling b₁) :
    ∀ k : ℕ, ∃ n₀, ∀ n ≥ n₀, b₂ (n * b₁ n) ^ k < b₁ n := by
  obtain ⟨k₀, hk₀, n₁, hn₁⟩ := hdbl
  obtain ⟨m₁, hm₁⟩ := hunbdd₁ 1
  intro k
  obtain ⟨x₀, hx₀⟩ := hdom (k * k₀)
  refine ⟨max (max n₁ m₁) x₀, fun n hn => ?_⟩
  have hn_n₁ : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_m₁ : m₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_x₀ : x₀ ≤ n := le_trans (le_max_right _ _) hn
  have hb₁_pos : 1 ≤ b₁ n := hm₁.trans (hmono₁ hn_m₁)
  have harg : x₀ ≤ n * b₁ n := hn_x₀.trans (Nat.le_mul_of_pos_right n (by omega))
  have hlt : b₂ (n * b₁ n) ^ (k * k₀) < b₁ (n * b₁ n) := hx₀ (n * b₁ n) harg
  have hle : b₁ (n * b₁ n) ≤ b₁ n ^ k₀ := hn₁ n hn_n₁
  have hpow : (b₂ (n * b₁ n) ^ k) ^ k₀ < b₁ n ^ k₀ := by
    rw [← pow_mul]
    exact lt_of_lt_of_le hlt hle
  by_contra hge
  push Not at hge
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hge k₀) hpow

/-- Standard sublinear/linear bounds satisfy `HasSquarePolyDoubling`:
identity `n ↦ n`, `n ↦ √n`, `n ↦ ⌊log₂ n⌋`, and `n ↦ ⌊log₂ ⌊log₂ n⌋⌋`. -/
theorem standard_bounds_hasSquarePolyDoubling :
    HasSquarePolyDoubling id ∧ HasSquarePolyDoubling Nat.sqrt ∧
      HasSquarePolyDoubling (Nat.log 2) ∧
      HasSquarePolyDoubling (fun x => Nat.log 2 (Nat.log 2 x)) := by
  refine ⟨⟨2, by omega, 0, fun n _ => le_rfl⟩, ⟨3, by omega, 4, fun n hn => ?_⟩,
    ⟨2, by omega, 8, fun n hn => ?_⟩, ⟨2, by omega, 16, fun n hn => ?_⟩⟩
  · have hsq : Nat.sqrt (n ^ 2) = n := by rw [sq, Nat.sqrt_eq]
    rw [hsq]
    set s := Nat.sqrt n
    have hs2 : 2 ≤ s := by
      have := Nat.sqrt_le_sqrt hn
      have h4 : Nat.sqrt 4 = 2 := by simpa using Nat.sqrt_eq 2
      omega
    have hn_lt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have hpow : s ^ 3 = s * s * s := by ring
    nlinarith
  · have hlog3 : 3 ≤ Nat.log 2 n := by
      have := Nat.log_mono_right (b := 2) hn
      have h8 : Nat.log 2 8 = 3 := by simpa using Nat.log_pow (by norm_num : 1 < 2) 3
      omega
    have hlt_n : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hlt_sq : n ^ 2 < 2 ^ (2 * Nat.log 2 n + 2) := by
      calc n ^ 2 = n * n := sq n
        _ < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul'' hlt_n hlt_n
        _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← pow_add]; congr 1; ring
    have hlog_sq : Nat.log 2 (n ^ 2) ≤ 2 * Nat.log 2 n + 1 :=
      Nat.le_pred_of_lt (Nat.log_lt_of_lt_pow (by positivity) hlt_sq)
    nlinarith
  · have hlog4 : 4 ≤ Nat.log 2 n := by
      have := Nat.log_mono_right (b := 2) hn
      have h16 : Nat.log 2 16 = 4 := by simpa using Nat.log_pow (by norm_num : 1 < 2) 4
      omega
    have hllog2 : 2 ≤ Nat.log 2 (Nat.log 2 n) := by
      have := Nat.log_mono_right (b := 2) hlog4
      have h4 : Nat.log 2 4 = 2 := by simpa using Nat.log_pow (by norm_num : 1 < 2) 2
      omega
    have hlt_n : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hlt_sq : n ^ 2 < 2 ^ (2 * Nat.log 2 n + 2) := by
      calc n ^ 2 = n * n := sq n
        _ < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul'' hlt_n hlt_n
        _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← pow_add]; congr 1; ring
    have hlog_sq : Nat.log 2 (n ^ 2) ≤ 2 * Nat.log 2 n + 1 :=
      Nat.le_pred_of_lt (Nat.log_lt_of_lt_pow (by positivity) hlt_sq)
    have hle_mul : Nat.log 2 (n ^ 2) ≤ 4 * Nat.log 2 n := by omega
    have hlt_4 : 4 * Nat.log 2 n < 2 ^ (Nat.log 2 (Nat.log 2 n) + 3) := by
      have h1 : Nat.log 2 n < 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (Nat.log 2 n)
      have hpow : 2 ^ (Nat.log 2 (Nat.log 2 n) + 3) = 4 * 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) := by
        rw [show Nat.log 2 (Nat.log 2 n) + 3 = (Nat.log 2 (Nat.log 2 n) + 1) + 2 by omega,
          pow_add]
        ring
      omega
    have hllog_sq : Nat.log 2 (Nat.log 2 (n ^ 2)) ≤ Nat.log 2 (Nat.log 2 n) + 2 :=
      Nat.le_pred_of_lt (Nat.log_lt_of_lt_pow (by
        have : 1 ≤ Nat.log 2 (n ^ 2) := by
          have := Nat.log_mono_right (b := 2) (show 2 ≤ n ^ 2 by nlinarith)
          have h2 : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (by norm_num : 1 < 2) 1
          omega
        omega) (lt_of_le_of_lt hle_mul hlt_4))
    nlinarith

/-! #### Counterexample to the literal Appendix A.2 claim without polynomial doubling -/

private def doubleLog (x : ℕ) : ℕ := Nat.log 2 (Nat.log 2 x)

private def stepIdx (x : ℕ) : ℕ := Nat.sqrt (doubleLog x)

/-- Step function `b₁(x) = 2 ^ (2 ^ (⌊√(⌊log₂ ⌊log₂ x⌋⌋)⌋ ^ 2))` for `x ≥ 4` (and `0` for
`x < 4`). It is monotone, unbounded, bounded by `x`, and jumps super-polynomially across
`x = 2 ^ (2 ^ ((r + 1) ^ 2) - 1)`. -/
def counterexampleB1 (x : ℕ) : ℕ :=
  if x < 4 then 0 else 2 ^ (2 ^ (stepIdx x ^ 2))

/-- Companion function `b₂(x) = 2 ^ (2 ^ (r ^ 2) / max 1 r)` where `r = stepIdx x`. -/
def counterexampleB2 (x : ℕ) : ℕ :=
  if x < 4 then 0 else 2 ^ (2 ^ (stepIdx x ^ 2) / max 1 (stepIdx x))

private theorem counterexampleB1_le (x : ℕ) : counterexampleB1 x ≤ x := by
  unfold counterexampleB1
  split_ifs with hx
  · exact Nat.zero_le x
  · have hx4 : 4 ≤ x := by omega
    have hlogx : 2 ≤ Nat.log 2 x := by
      have := Nat.log_mono_right (b := 2) hx4
      have h4 : Nat.log 2 4 = 2 := by simpa using Nat.log_pow (by norm_num : 1 < 2) 2
      omega
    have hsq : stepIdx x ^ 2 ≤ doubleLog x := by
      simpa [stepIdx, sq] using Nat.sqrt_le (doubleLog x)
    have hpow1 : 2 ^ (stepIdx x ^ 2) ≤ Nat.log 2 x :=
      (Nat.pow_le_pow_right (by norm_num) hsq).trans
        (Nat.pow_log_le_self 2 (by omega : Nat.log 2 x ≠ 0))
    exact (Nat.pow_le_pow_right (by norm_num) hpow1).trans
      (Nat.pow_log_le_self 2 (by omega : x ≠ 0))

private theorem stepIdx_mono : Monotone stepIdx := fun _ _ h =>
  Nat.sqrt_le_sqrt (Nat.log_mono_right (Nat.log_mono_right h))

private theorem counterexampleB1_mono : Monotone counterexampleB1 := by
  intro a b hab
  unfold counterexampleB1
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (stepIdx_mono hab) 2))

private theorem counterexampleB2_exp_mono :
    Monotone (fun r : ℕ => 2 ^ (r ^ 2) / max 1 r) := by
  refine monotone_nat_of_le_succ fun r => ?_
  by_cases hr : r = 0
  · subst hr; decide
  · have hr1 : 1 ≤ r := by omega
    have hmax1 : max 1 r = r := max_eq_right hr1
    have hmax2 : max 1 (r + 1) = r + 1 := max_eq_right (by omega)
    rw [hmax1, hmax2, Nat.le_div_iff_mul_le (by omega)]
    have hdiv : (2 ^ (r ^ 2) / r) * r ≤ 2 ^ (r ^ 2) := Nat.div_mul_le_self _ _
    have h2 : r + 1 ≤ r * 2 ^ (2 * r + 1) := by
      have h8 : 8 ≤ 2 ^ (2 * r + 1) := by
        have : 3 ≤ 2 * r + 1 := by omega
        exact le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) this)
      nlinarith
    have hmul : (2 ^ (r ^ 2) / r) * (r + 1) ≤ (2 ^ (r ^ 2) / r) * (r * 2 ^ (2 * r + 1)) :=
      Nat.mul_le_mul_left _ h2
    calc (2 ^ (r ^ 2) / r) * (r + 1)
        ≤ (2 ^ (r ^ 2) / r) * (r * 2 ^ (2 * r + 1)) := hmul
      _ = ((2 ^ (r ^ 2) / r) * r) * 2 ^ (2 * r + 1) := by ring
      _ ≤ 2 ^ (r ^ 2) * 2 ^ (2 * r + 1) := Nat.mul_le_mul_right _ hdiv
      _ = 2 ^ ((r + 1) ^ 2) := by
          rw [← pow_add]
          congr 1
          ring

private theorem counterexampleB2_mono : Monotone counterexampleB2 := by
  intro a b hab
  unfold counterexampleB2
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.pow_le_pow_right (by norm_num) (counterexampleB2_exp_mono (stepIdx_mono hab))

private theorem counterexampleB2_le (x : ℕ) : counterexampleB2 x ≤ x := by
  refine le_trans ?_ (counterexampleB1_le x)
  unfold counterexampleB2 counterexampleB1
  split_ifs with hx
  · exact le_rfl
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)

/-- **Counterexample to the literal claim of Appendix A.2 (`appendix.tex:33-53`)**:
There exist monotone sub-identity functions `b₁, b₂ : ℕ → ℕ` such that `b₁` super-polynomially
dominates `b₂` (`∀ k, ∃ x₀, ∀ x ≥ x₀, b₂ x ^ k < b₁ x`), yet `b₂ (n * b₁ n) > b₁ n` for
arbitrarily large `n`. Thus the claim in Appendix A.2 requires a uniform polynomial-doubling
hypothesis on `b₁` as formalized in `growth_inequality_of_polyDoubling`. -/
theorem growth_inequality_counterexample :
    Monotone counterexampleB1 ∧ Monotone counterexampleB2 ∧
      (∀ x, counterexampleB1 x ≤ x) ∧ (∀ x, counterexampleB2 x ≤ x) ∧
      IsUnbounded counterexampleB1 ∧ SuperPolyDominates counterexampleB1 counterexampleB2 ∧
      ∀ N, ∃ n ≥ N, counterexampleB1 n < counterexampleB2 (n * counterexampleB1 n) := by
  refine ⟨counterexampleB1_mono, counterexampleB2_mono, counterexampleB1_le, counterexampleB2_le,
    ?_, ?_, ?_⟩
  · intro B
    let x := 2 ^ (2 ^ ((B + 2) ^ 2))
    have hx4 : 4 ≤ x := by
      have h1 : 2 ≤ 2 ^ ((B + 2) ^ 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ((B + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by
            have : 1 ≤ B + 2 := by omega
            exact Nat.one_le_pow 2 (B + 2) this)
      exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) h1)
    have hdl : doubleLog x = (B + 2) ^ 2 := by
      simp [doubleLog, x, Nat.log_pow (by norm_num : 1 < 2)]
    have hsi : stepIdx x = B + 2 := by
      rw [stepIdx, hdl, sq, Nat.sqrt_eq]
    refine ⟨x, ?_⟩
    simp only [counterexampleB1, show ¬x < 4 by omega, ↓reduceIte, hsi]
    calc B ≤ (B + 2) ^ 2 := by nlinarith
      _ ≤ 2 ^ ((B + 2) ^ 2) := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ 2 ^ (2 ^ ((B + 2) ^ 2)) := Nat.le_of_lt Nat.lt_two_pow_self
  · intro k
    let x₀ := 2 ^ (2 ^ ((k + 1) ^ 2))
    refine ⟨max x₀ 4, fun x hx => ?_⟩
    have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
    have hxx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
    have hdl : (k + 1) ^ 2 ≤ doubleLog x := by
      have h1 := Nat.log_mono_right (b := 2) (Nat.log_mono_right (b := 2) hxx₀)
      simpa [doubleLog, x₀, Nat.log_pow (by norm_num : 1 < 2)] using h1
    have hr : k + 1 ≤ stepIdx x := by
      have h1 := Nat.sqrt_le_sqrt hdl
      rw [sq, Nat.sqrt_eq] at h1
      exact h1
    set r := stepIdx x
    have hr1 : 1 ≤ r := by omega
    simp only [counterexampleB1, counterexampleB2, show ¬x < 4 by omega, ↓reduceIte]
    change (2 ^ (2 ^ (r ^ 2) / max 1 r)) ^ k < 2 ^ (2 ^ (r ^ 2))
    rw [max_eq_right hr1, ← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num : 1 < 2)
    have hq_pos : 0 < 2 ^ (r ^ 2) / r := by
      rw [Nat.div_pos_iff]
      refine ⟨by omega, ?_⟩
      exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    have hmul : (k + 1) * (2 ^ (r ^ 2) / r) ≤ 2 ^ (r ^ 2) :=
      (Nat.mul_le_mul_right _ hr).trans (Nat.mul_div_le _ _)
    have hlt_exp : (2 ^ (r ^ 2) / r) * k < 2 ^ (r ^ 2) := by
      have : k * (2 ^ (r ^ 2) / r) + 2 ^ (r ^ 2) / r = (k + 1) * (2 ^ (r ^ 2) / r) := by ring
      linarith
    exact hlt_exp
  · intro N
    let r := max 2 (N + 1)
    let e := 2 ^ ((r + 1) ^ 2) - 1
    let n := 2 ^ e
    have hr2 : 2 ≤ r := le_max_left _ _
    have hrN : N + 1 ≤ r := le_max_right _ _
    have hr_sq_ge : 9 ≤ (r + 1) ^ 2 := by nlinarith
    have he_ge : 2 ^ ((r + 1) ^ 2 - 1) ≤ e := by
      have hhalf : 2 * 2 ^ ((r + 1) ^ 2 - 1) = 2 ^ ((r + 1) ^ 2) := by
        conv_rhs => rw [show (r + 1) ^ 2 = ((r + 1) ^ 2 - 1) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 2 ^ ((r + 1) ^ 2 - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have he_lt : e < 2 ^ ((r + 1) ^ 2) := by
      have : 1 ≤ 2 ^ ((r + 1) ^ 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hn_ge_N : N ≤ n := by
      have h1 : N ≤ (r + 1) ^ 2 - 1 := by
        have hsq : N + 1 ≤ (r + 1) ^ 2 := by nlinarith
        omega
      calc N ≤ (r + 1) ^ 2 - 1 := h1
        _ ≤ 2 ^ ((r + 1) ^ 2 - 1) := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ e := he_ge
        _ ≤ 2 ^ e := Nat.le_of_lt Nat.lt_two_pow_self
    have hn4 : 4 ≤ n := by
      have h3 : 2 ≤ e := by
        have : 2 ≤ 2 ^ ((r + 1) ^ 2 - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ ((r + 1) ^ 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) h3)
    have hlog_n : Nat.log 2 n = e := Nat.log_pow (by norm_num : 1 < 2) e
    have hdl_n : doubleLog n = (r + 1) ^ 2 - 1 := by
      rw [doubleLog, hlog_n]
      have he_pos : e ≠ 0 := by
        have h1 : 1 ≤ 2 ^ ((r + 1) ^ 2 - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      exact le_antisymm (Nat.le_pred_of_lt (Nat.log_lt_of_lt_pow he_pos he_lt))
        (Nat.le_log_of_pow_le (by norm_num) he_ge)
    have hsi_n : stepIdx n = r := by
      rw [stepIdx, hdl_n]
      have hlow : r ^ 2 ≤ (r + 1) ^ 2 - 1 := by
        have : r ^ 2 + 1 ≤ (r + 1) ^ 2 := by nlinarith
        omega
      have hhigh : (r + 1) ^ 2 - 1 < (r + 1) ^ 2 := by
        have : 1 ≤ (r + 1) ^ 2 := by nlinarith
        omega
      exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hhigh))
        (Nat.le_sqrt'.mpr hlow)
    have hb1_n : counterexampleB1 n = 2 ^ (2 ^ (r ^ 2)) := by
      simp [counterexampleB1, show ¬n < 4 by omega, hsi_n]
    have hprod_ge : 2 ^ (2 ^ ((r + 1) ^ 2)) ≤ n * counterexampleB1 n := by
      rw [hb1_n]
      change 2 ^ (2 ^ ((r + 1) ^ 2)) ≤ 2 ^ e * 2 ^ (2 ^ (r ^ 2))
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      have hpos : 1 ≤ 2 ^ (r ^ 2) := Nat.one_le_pow _ _ (by norm_num)
      have hpos2 : 1 ≤ 2 ^ ((r + 1) ^ 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hprod4 : 4 ≤ n * counterexampleB1 n := by
      have h1 : 2 ≤ 2 ^ ((r + 1) ^ 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ((r + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) h1))
        hprod_ge
    have hsi_prod : r + 1 ≤ stepIdx (n * counterexampleB1 n) := by
      have h1 := Nat.log_mono_right (b := 2) (Nat.log_mono_right (b := 2) hprod_ge)
      simp only [Nat.log_pow (by norm_num : 1 < 2)] at h1
      have h2 := Nat.sqrt_le_sqrt h1
      rw [sq, Nat.sqrt_eq] at h2
      exact h2
    refine ⟨n, hn_ge_N, ?_⟩
    have hb2_ge :
        2 ^ (2 ^ ((r + 1) ^ 2) / (r + 1)) ≤ counterexampleB2 (n * counterexampleB1 n) := by
      have hmono_exp : 2 ^ ((r + 1) ^ 2) / max 1 (r + 1) ≤
          2 ^ (stepIdx (n * counterexampleB1 n) ^ 2) / max 1 (stepIdx (n * counterexampleB1 n)) :=
        counterexampleB2_exp_mono hsi_prod
      rw [max_eq_right (by omega : 1 ≤ r + 1)] at hmono_exp
      simp only [counterexampleB2, show ¬n * counterexampleB1 n < 4 by omega, ↓reduceIte]
      exact Nat.pow_le_pow_right (by norm_num) hmono_exp
    refine lt_of_lt_of_le ?_ hb2_ge
    rw [hb1_n]
    apply Nat.pow_lt_pow_right (by norm_num : 1 < 2)
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega : 0 < r + 1)]
    have hpow_split : 2 ^ ((r + 1) ^ 2) = 2 ^ (r ^ 2) * 2 ^ (2 * r + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow_split]
    have h1 : 2 ^ (r ^ 2) + 1 ≤ 2 * 2 ^ (r ^ 2) := by
      have : 1 ≤ 2 ^ (r ^ 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have h2 : 2 * (r + 1) ≤ 2 ^ (2 * r + 1) := by
      have hlt : r + 1 < 2 ^ (r + 1) := Nat.lt_two_pow_self
      have hle : 2 ^ (r + 2) ≤ 2 ^ (2 * r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 * (r + 1) ≤ 2 * 2 ^ (r + 1) := Nat.mul_le_mul_left 2 (le_of_lt hlt)
        _ = 2 ^ (r + 2) := by ring
        _ ≤ 2 ^ (2 * r + 1) := hle
    calc (2 ^ (r ^ 2) + 1) * (r + 1)
        ≤ (2 * 2 ^ (r ^ 2)) * (r + 1) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (r ^ 2) * (2 * (r + 1)) := by ring
      _ ≤ 2 ^ (r ^ 2) * 2 ^ (2 * r + 1) := Nat.mul_le_mul_left _ h2

end Papers.arxiv_2602_19934
