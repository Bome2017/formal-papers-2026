module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.Basic
public import PaperLib.NumberTheory.SmoothNumbers.Dickman
public import PaperLib.NumberTheory.SmoothNumbers.Asymptotics

/-!
# Smooth Elements in Arithmetic Semigroups: Definitions and Dickman Recursion

This module formalizes Section 3.1 (Definition 3.2) and Section 3.2 (Definition 3.3, Dickman $\rho$
recursion and interval bounds) of Giovanna De Lauri, Dan Fretwell, and Jack Ye,
*"On smooth elements in arithmetic semigroups"* (`arXiv:2609.29748`), built on
`NumberTheory.ArithmeticSemigroup` and `dickmanRho` under standard Lean axioms.

## Main declarations

- `IsSmooth`: $y$-smoothness predicate on an arithmetic semigroup ($1 \le y$ and $|p| \le y$ for
  all primes $p \mid g$)
- `smoothFinset`, `smoothCount`: smooth-element set $S_G(x, y)$ and counting function
  $\Psi_G(x, y) = \#S_G(x, y)$ with boundary, monotonicity, and $\Psi_G(x, y) = N_G(x)$ ($x \le y$)
  identities
- `dickmanRho_sub_dickmanRho_natCast`, `dickmanRho_eq_one_sub_log_of_Icc`,
  `dickmanRho_bounds_on_Icc`: Dickman $\rho$ step recursion, $[1, 2]$ closed form, and uniform
  interval bounds

## Source correspondence

Corresponds to `arXiv:2609.29748`:
- Section 3.1, Definition 3.2: `IsSmooth`, `smoothFinset`, `smoothCount`
- Section 3.2, Definition 3.3 (`\label{def:dickman}`, `\eqref{rho-recursion}`):
  `dickmanRho_sub_dickmanRho_natCast`, `dickmanRho_eq_one_sub_log_of_Icc`,
  `dickmanRho_bounds_on_Icc`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_29748

open MeasureTheory intervalIntegral

/-! ### Section 3.1 (`def:smooth`): Smooth Elements in Arithmetic Semigroups -/

section SmoothElements

variable {G : Type*} [CommMonoid G] (A : NumberTheory.ArithmeticSemigroup G)

/-- Definition 3.2 (`def:smooth`): for an arithmetic semigroup `A` and `y ≥ 1`, an element `g : G`
is `y`-smooth if every prime element `p ∈ A.primes` dividing `g` satisfies `A.norm p ≤ y`. -/
def IsSmooth (y : ℝ) (g : G) : Prop :=
  1 ≤ y ∧ ∀ p ∈ A.primes, p ∣ g → A.norm p ≤ y

/-- Unfolding characterization of `IsSmooth`. -/
theorem isSmooth_def (y : ℝ) (g : G) :
    IsSmooth A y g = (1 ≤ y ∧ ∀ p ∈ A.primes, p ∣ g → A.norm p ≤ y) :=
  rfl

/-- When `1 ≤ y`, `g : G` is `y`-smooth if and only if every prime in the support of
`A.factorization g` has norm at most `y`. -/
theorem isSmooth_iff_forall_mem_support {y : ℝ} (hy : 1 ≤ y) (g : G) :
    IsSmooth A y g ↔ ∀ p ∈ (A.factorization g).support, A.norm (p : G) ≤ y := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ ⟨hy, fun p hp hpg ↦ ?_⟩⟩
  · have hexp : 0 < A.primeExponent g p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact h.2 (p : G) p.2 ((A.prime_dvd_iff_primeExponent_pos p.2 g).mpr hexp)
  · have hexp : 0 < A.primeExponent g ⟨p, hp⟩ :=
      (A.prime_dvd_iff_primeExponent_pos hp g).mp hpg
    exact h ⟨p, hp⟩ (Finsupp.mem_support_iff.mpr hexp.ne')

/-- Subtype-indexed version of `isSmooth_iff_forall_mem_support`. -/
theorem isSmooth_iff_forall_subtype_support {y : ℝ} (hy : 1 ≤ y) (g : G) :
    IsSmooth A y g ↔ ∀ p : (A.factorization g).support, A.norm ((p : A.primes) : G) ≤ y := by
  rw [isSmooth_iff_forall_mem_support A hy g]
  exact ⟨fun h p ↦ h p.1 p.2, fun h p hp ↦ h ⟨p, hp⟩⟩

/-- For every `y ≥ 1`, the identity element `1 : G` is `y`-smooth. -/
theorem isSmooth_one {y : ℝ} (hy : 1 ≤ y) : IsSmooth A y 1 := by
  refine ⟨hy, fun p hp h1 ↦ ?_⟩
  have hexp := (A.prime_dvd_iff_primeExponent_pos hp 1).mp h1
  rw [A.primeExponent_one] at hexp
  exact absurd hexp (Nat.lt_irrefl 0)

/-- A `y`-smooth element witnesses `1 ≤ y`. -/
theorem IsSmooth.one_le {y : ℝ} {g : G} (h : IsSmooth A y g) : 1 ≤ y :=
  h.1

/-- Every prime divisor `p ∈ A.primes` of a `y`-smooth element `g` satisfies `A.norm p ≤ y`. -/
theorem IsSmooth.norm_le_of_prime_dvd {y : ℝ} {g p : G} (h : IsSmooth A y g)
    (hp : p ∈ A.primes) (hpg : p ∣ g) : A.norm p ≤ y :=
  h.2 p hp hpg

/-- Smoothness is monotone in the smoothness threshold `y`. -/
theorem IsSmooth.mono {y₁ y₂ : ℝ} {g : G} (h : IsSmooth A y₁ g) (hy : y₁ ≤ y₂) :
    IsSmooth A y₂ g :=
  ⟨h.1.trans hy, fun p hp hpg ↦ (h.2 p hp hpg).trans hy⟩

/-- Any element of norm at most `y` is `y`-smooth whenever `1 ≤ y`. -/
theorem isSmooth_of_norm_le {y : ℝ} {g : G} (hy : 1 ≤ y) (hgy : A.norm g ≤ y) :
    IsSmooth A y g := by
  refine ⟨hy, fun p _ hpg ↦ ?_⟩
  rcases hpg with ⟨c, rfl⟩
  have hp_nonneg : 0 ≤ A.norm p := (A.norm_pos p).le
  have hc_ge1 : 1 ≤ A.norm c := A.one_le_norm c
  calc A.norm p = A.norm p * 1 := (mul_one _).symm
    _ ≤ A.norm p * A.norm c := mul_le_mul_of_nonneg_left hc_ge1 hp_nonneg
    _ = A.norm (p * c) := (A.norm_mul p c).symm
    _ ≤ y := hgy

/-- For `1 ≤ y`, a prime element `p ∈ A.primes` is `y`-smooth if and only if `A.norm p ≤ y`. -/
theorem isSmooth_prime_iff {y : ℝ} (hy : 1 ≤ y) {p : G} (hp : p ∈ A.primes) :
    IsSmooth A y p ↔ A.norm p ≤ y := by
  refine ⟨fun h ↦ h.2 p hp dvd_rfl, fun hpy ↦ ?_⟩
  exact isSmooth_of_norm_le A hy hpy

/-- Any divisor of a `y`-smooth element is `y`-smooth. -/
theorem isSmooth_of_dvd {y : ℝ} {f g : G} (hg : IsSmooth A y g) (hfg : f ∣ g) :
    IsSmooth A y f :=
  ⟨hg.1, fun p hp hpf ↦ hg.2 p hp (dvd_trans hpf hfg)⟩

/-- Multiplicativity of `y`-smoothness: for `1 ≤ y`, `f * g` is `y`-smooth if and only if both
`f` and `g` are `y`-smooth. -/
theorem isSmooth_mul_iff {y : ℝ} (hy : 1 ≤ y) (f g : G) :
    IsSmooth A y (f * g) ↔ IsSmooth A y f ∧ IsSmooth A y g := by
  refine ⟨fun hfg ↦ ⟨isSmooth_of_dvd A hfg (dvd_mul_right f g),
      isSmooth_of_dvd A hfg (dvd_mul_left g f)⟩, fun ⟨hf, hg⟩ ↦ ⟨hy, fun p hp hpfg ↦ ?_⟩⟩
  have hexp : 0 < A.primeExponent (f * g) ⟨p, hp⟩ :=
    (A.prime_dvd_iff_primeExponent_pos hp (f * g)).mp hpfg
  rw [A.primeExponent_mul] at hexp
  rcases Nat.pos_iff_ne_zero.mp hexp with hne
  by_cases hfp : A.primeExponent f ⟨p, hp⟩ = 0
  · have hgp : 0 < A.primeExponent g ⟨p, hp⟩ := by omega
    exact hg.2 p hp ((A.prime_dvd_iff_primeExponent_pos hp g).mpr hgp)
  · exact hf.2 p hp ((A.prime_dvd_iff_primeExponent_pos hp f).mpr (Nat.pos_of_ne_zero hfp))

/-- Any natural power of a `y`-smooth element is `y`-smooth. -/
theorem isSmooth_pow {y : ℝ} {g : G} (hg : IsSmooth A y g) (k : ℕ) :
    IsSmooth A y (g ^ k) := by
  induction k with
  | zero => simpa using isSmooth_one A hg.1
  | succ k ih =>
    rw [pow_succ]
    exact (isSmooth_mul_iff A hg.1 (g ^ k) g).mpr ⟨ih, hg⟩

/-- A finite product of `y`-smooth elements is `y`-smooth for `1 ≤ y`. -/
theorem isSmooth_prod {ι : Type*} {y : ℝ} (hy : 1 ≤ y) (s : Finset ι) (f : ι → G)
    (hf : ∀ i ∈ s, IsSmooth A y (f i)) : IsSmooth A y (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isSmooth_one A hy
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (isSmooth_mul_iff A hy (f a) (∏ i ∈ s, f i)).mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

end SmoothElements

/-! ### Smooth Element Counting Sets and Functions -/

section SmoothCounting

variable {G : Type*} [CommMonoid G] (A : NumberTheory.ArithmeticSemigroup G)

/-- The finite set $S_G(x, y) = \{g \in G : |g| \le x,\ g \text{ is } y\text{-smooth}\}$ of
`y`-smooth elements of `G` with norm at most `x`. -/
noncomputable def smoothFinset (x y : ℝ) : Finset G := by
  classical
  exact (A.elemFinset x).filter (IsSmooth A y)

/-- Membership characterization for `smoothFinset`. -/
@[simp]
theorem mem_smoothFinset {x y : ℝ} {g : G} :
    g ∈ smoothFinset A x y ↔ A.norm g ≤ x ∧ IsSmooth A y g := by
  classical
  simp [smoothFinset]

/-- The smooth-element counting function $\Psi_G(x, y) = \#S_G(x, y)$. -/
noncomputable def smoothCount (x y : ℝ) : ℕ :=
  (smoothFinset A x y).card

/-- Unfolding definition of `smoothCount`. -/
theorem smoothCount_def (x y : ℝ) : smoothCount A x y = (smoothFinset A x y).card :=
  rfl

/-- For `x < 1`, $S_G(x, y) = \varnothing$. -/
theorem smoothFinset_eq_empty_of_lt_one {x y : ℝ} (hx : x < 1) :
    smoothFinset A x y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  linarith [A.one_le_norm g, (mem_smoothFinset A).mp hg]

/-- For `x < 1`, $\Psi_G(x, y) = 0$. -/
theorem smoothCount_eq_zero_of_lt_one {x y : ℝ} (hx : x < 1) :
    smoothCount A x y = 0 := by
  rw [smoothCount_def, smoothFinset_eq_empty_of_lt_one A hx, Finset.card_empty]

/-- For `y < 1`, $S_G(x, y) = \varnothing$. -/
theorem smoothFinset_eq_empty_of_lt_one_right {x y : ℝ} (hy : y < 1) :
    smoothFinset A x y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  linarith [((mem_smoothFinset A).mp hg).2.1]

/-- For `y < 1`, $\Psi_G(x, y) = 0$. -/
theorem smoothCount_eq_zero_of_lt_one_right {x y : ℝ} (hy : y < 1) :
    smoothCount A x y = 0 := by
  rw [smoothCount_def, smoothFinset_eq_empty_of_lt_one_right A hy, Finset.card_empty]

/-- For `1 ≤ x` and `1 ≤ y`, the identity element `1 : G` lies in $S_G(x, y)$. -/
theorem one_mem_smoothFinset {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (1 : G) ∈ smoothFinset A x y :=
  (mem_smoothFinset A).mpr ⟨by simpa [A.norm_one] using hx, isSmooth_one A hy⟩

/-- For `1 ≤ x` and `1 ≤ y`, $\Psi_G(x, y) \ge 1$. -/
theorem one_le_smoothCount {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 ≤ smoothCount A x y :=
  Finset.card_pos.mpr ⟨1, one_mem_smoothFinset A hx hy⟩

/-- Positivity characterization: $0 < \Psi_G(x, y)$ if and only if $1 \le x$ and $1 \le y$. -/
theorem smoothCount_pos_iff {x y : ℝ} :
    0 < smoothCount A x y ↔ 1 ≤ x ∧ 1 ≤ y := by
  refine ⟨fun hpos ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ one_le_smoothCount A hx hy⟩
  · by_contra hx
    push Not at hx
    rw [smoothCount_eq_zero_of_lt_one A hx] at hpos
    exact Nat.lt_irrefl 0 hpos
  · by_contra hy
    push Not at hy
    rw [smoothCount_eq_zero_of_lt_one_right A hy] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Subset inclusion $S_G(x, y) \subseteq \{g \in G : |g| \le x\}$. -/
theorem smoothFinset_subset_elemFinset (x y : ℝ) :
    smoothFinset A x y ⊆ A.elemFinset x := by
  intro g hg
  exact A.mem_elemFinset.mpr ((mem_smoothFinset A).mp hg).1

/-- Upper bound $\Psi_G(x, y) \le N_G(x)$ for all $x, y \in \mathbb{R}$. -/
theorem smoothCount_le_elemCount (x y : ℝ) :
    smoothCount A x y ≤ A.elemCount x :=
  Finset.card_le_card (smoothFinset_subset_elemFinset A x y)

/-- Monotonicity of $S_G(x, y)$ in the norm bound `x`. -/
theorem smoothFinset_mono_left {x₁ x₂ y : ℝ} (hx : x₁ ≤ x₂) :
    smoothFinset A x₁ y ⊆ smoothFinset A x₂ y := by
  intro g hg
  obtain ⟨hgx, hgy⟩ := (mem_smoothFinset A).mp hg
  exact (mem_smoothFinset A).mpr ⟨hgx.trans hx, hgy⟩

/-- Monotonicity of $\Psi_G(x, y)$ in the norm bound `x`. -/
theorem smoothCount_mono_left {x₁ x₂ y : ℝ} (hx : x₁ ≤ x₂) :
    smoothCount A x₁ y ≤ smoothCount A x₂ y :=
  Finset.card_le_card (smoothFinset_mono_left A hx)

/-- Monotonicity of $S_G(x, y)$ in the smoothness threshold `y`. -/
theorem smoothFinset_mono_right {x y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    smoothFinset A x y₁ ⊆ smoothFinset A x y₂ := by
  intro g hg
  obtain ⟨hgx, hgy⟩ := (mem_smoothFinset A).mp hg
  exact (mem_smoothFinset A).mpr ⟨hgx, hgy.mono A hy⟩

/-- Monotonicity of $\Psi_G(x, y)$ in the smoothness threshold `y`. -/
theorem smoothCount_mono_right {x y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    smoothCount A x y₁ ≤ smoothCount A x y₂ :=
  Finset.card_le_card (smoothFinset_mono_right A hy)

/-- When `x ≤ y`, every element of norm at most `x` is automatically `y`-smooth, so
$S_G(x, y) = \{g \in G : |g| \le x\}$. -/
theorem smoothFinset_eq_elemFinset_of_le {x y : ℝ} (hxy : x ≤ y) :
    smoothFinset A x y = A.elemFinset x := by
  by_cases hx1 : x < 1
  · rw [smoothFinset_eq_empty_of_lt_one A hx1]
    symm
    rw [Finset.eq_empty_iff_forall_notMem]
    intro g hg
    linarith [A.one_le_norm g, A.mem_elemFinset.mp hg]
  · push Not at hx1
    have hy1 : 1 ≤ y := hx1.trans hxy
    ext g
    simp only [mem_smoothFinset, A.mem_elemFinset]
    exact ⟨fun h ↦ h.1, fun hgx ↦ ⟨hgx, isSmooth_of_norm_le A hy1 (hgx.trans hxy)⟩⟩

/-- When `x ≤ y`, $\Psi_G(x, y) = N_G(x)$ (covering the range $0 < u \le 1$ of Theorem 4.1). -/
theorem smoothCount_eq_elemCount_of_le {x y : ℝ} (hxy : x ≤ y) :
    smoothCount A x y = A.elemCount x := by
  rw [smoothCount_def, A.elemCount_def, smoothFinset_eq_elemFinset_of_le A hxy]

/-- Real-valued nonnegativity `0 ≤ (smoothCount A x y : ℝ)`. -/
theorem smoothCount_cast_nonneg (x y : ℝ) : 0 ≤ (smoothCount A x y : ℝ) :=
  Nat.cast_nonneg _

/-- Real-valued bound `(smoothCount A x y : ℝ) ≤ (A.elemCount x : ℝ)`. -/
theorem smoothCount_cast_le_elemCount (x y : ℝ) :
    (smoothCount A x y : ℝ) ≤ (A.elemCount x : ℝ) := by
  exact_mod_cast smoothCount_le_elemCount A x y

end SmoothCounting

/-! ### Section 3.2 (`def:dickman`): Dickman $\rho$ Recursion and Interval Bounds -/

section DickmanRecursion

/-- Step recursion (`\eqref{rho-recursion}`) for the Dickman $\rho$ function: for every integer
`N ≥ 1` and every `u ≥ N`,
$$\rho(u) = \rho(N) - \int_N^u \frac{\rho(v - 1)}{v}\,\mathrm{d}v.$$ -/
theorem dickmanRho_sub_dickmanRho_natCast {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu1 : (N : ℝ) ≤ u) :
    dickmanRho u = dickmanRho N - ∫ v in (N : ℝ)..u, dickmanRho (v - 1) / v := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hu_ge1 : 1 ≤ u := hN1.trans hu1
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge1
  rw [dickmanRho_eq_one_sub_integral hu_ge1, dickmanRho_eq_one_sub_integral hN1]
  have hint1 := intervalIntegrable_dickmanRho_sub_one_div zero_lt_one hN_pos
  have hint2 := intervalIntegrable_dickmanRho_sub_one_div hN_pos hu_pos
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith

/-- Closed form of the Dickman $\rho$ function on `[1, 2]`: $\rho(u) = 1 - \log u$ for
`1 ≤ u ≤ 2`. -/
theorem dickmanRho_eq_one_sub_log_of_Icc {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    dickmanRho u = 1 - Real.log u :=
  dickmanRho_eq_one_sub_log hu1 hu2

/-- Uniform positivity and monotonicity bounds for the Dickman $\rho$ function:
for every `u ≤ U`, $0 < \rho(U) \le \rho(u) \le 1$. -/
theorem dickmanRho_bounds_on_Icc {U u : ℝ} (huU : u ≤ U) :
    0 < dickmanRho U ∧ dickmanRho U ≤ dickmanRho u ∧ dickmanRho u ≤ 1 :=
  ⟨dickmanRho_pos U, antitone_dickmanRho huU, dickmanRho_le_one u⟩

end DickmanRecursion

end Papers.arxiv_2609_29748
