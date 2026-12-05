module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
# Bounded-Radix Factorisations, Depth and Width Bounds, and Multi-Resolution Layout

This module formalizes the bounded-radix factorisation theory, sequential layer depth and real
block width bounds, multi-resolution constant-Q frequency band layout, reference short-time
Fourier transform coefficient counts, and dependency-cone layer lower bounds for the ragged
Fourier factorisation of invertible Constant-Q Transforms under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_29119.IsRadixFactorisation`: Predicate asserting that a list of factors
  decomposes a transform length `n` into radices `m` satisfying `2 ≤ m ≤ r`.
* `Papers.arxiv_2609_29119.IsRadixFactorable`: Existence of a bounded-radix factorisation of
  length `n` with radix cap `r`.
* `Papers.arxiv_2609_29119.radixDepth`: Minimum number of factors $\tau_r(n)$ in a radix-$r$
  factorisation of `n`.
* `Papers.arxiv_2609_29119.radixDepth_two_pow`: Exact formula
  $\tau_{2^k}(2^a) = \lceil a / k \rceil = (a + k - 1) / k$ for power-of-two transform lengths.
* `Papers.arxiv_2609_29119.radixDepth_32_two_pow`: Specialisation
  $\tau_{32}(2^a) = (a + 4) / 5$ for radix cap $r = 32$.
* `Papers.arxiv_2609_29119.factorisationDepthBound`: Total sequential layer depth
  $d = \tau_r(L) + 1 + \max_\lambda \tau_r(M_\lambda)$ of the three-stage factorisation.
* `Papers.arxiv_2609_29119.factorisationWidthBound`: Real block width bound
  $w = \max\{2r, 4, 2D\}$ across Fourier blocks and packed-pair router blocks.
* `Papers.arxiv_2609_29119.OctaveBandSpec` and
  `Papers.arxiv_2609_29119.principalOctaveSpecs`: The nine-octave multi-resolution band
  configuration for slice length $N = 65{,}536$ at $44.1\text{ kHz}$ with DC and Nyquist
  sidebands.
* `Papers.arxiv_2609_29119.principalFactorisationDepthBound_eq` and
  `Papers.arxiv_2609_29119.principalFactorisationWidthBound_eq`: Proofs that the principal
  configuration has depth $3 + 1 + 3 = 7$ and real block width $64$ at $r = 32$ and $D = 7$.
* `Papers.arxiv_2609_29119.principalTotalCoeffCount_eq` and
  `Papers.arxiv_2609_29119.principalStftRelativeDiff_lt`: Proofs that the 154 retained CQT
  bands produce $132{,}992$ complex coefficients, within $0.6\%$ of the reference STFT count
  $132{,}225$.
* `Papers.arxiv_2609_29119.dependencyCone`,
  `Papers.arxiv_2609_29119.card_dependencyCone_le_pow`,
  `Papers.arxiv_2609_29119.seven_layers_necessary_of_radix32`, and
  `Papers.arxiv_2609_29119.seven_layers_necessary_of_dependencyCone_radix32_witness`: Finite-set
  dependency-cone cardinality bound $\le r^d$ after $d$ radix-$r$ layers, $7$-layer necessity
  under radix cap $32$, and an explicit mixed-radix witness inhabiting the joint hypotheses.

## Source correspondence

* Section 3, Section 3.1 ("Depth and block width", lines 350–417):
  `IsRadixFactorisation`, `IsRadixFactorable`, `radixDepth`, `radixDepth_two_pow`,
  `radixDepth_32_two_pow`, `radixDepth_32_32768`.
* Theorem 1, equation (11), and equation (12): `factorisationDepthBound`,
  `factorisationWidthBound`, and their
  component bound theorems.
* Section 4, Table 1 (`\label{tab:radix}`, lines 444–493):
  `OctaveBandSpec`, `principalOctaveSpecs`, `principalBandLen`,
  `principalPositiveBandCount_eq`, `principalOctaveSpecs_valid_radixFactorisation`,
  `principalOctaveSpecs_minimal_radixDepth`, `principalFactorisationDepthBound_eq`,
  `principalFactorisationWidthBound_eq`.
* Section 4 (lines 494–498, 7-layer arithmetic necessity under radix cap 32):
  `dependencyCone`, `card_dependencyCone_le_pow`, `three_le_layers_of_sq_lt_support`,
  `seven_layers_necessary_of_radix32`, `seven_layers_necessary_of_dependencyCone_radix32`.
* Section 5 (`\label{sec:measurements}`, Table 2 `\label{tab:snr-mem}`, line 525):
  `principalTotalCoeffCount_eq`, `sum_principalBandLen_eq`, `principalStftTotalCoeffs_eq`,
  `principalStftRelativeDiff_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_29119

/-! ### Bounded-Radix Factorisations and Minimum Factor Count $\tau_r(n)$ -/

/-- A list `factors` is a radix-`r` factorisation of `n` if every factor lies between `2` and `r`
inclusive and the product of the factors equals `n`. -/
def IsRadixFactorisation (r n : ℕ) (factors : List ℕ) : Prop :=
  (∀ m ∈ factors, 2 ≤ m ∧ m ≤ r) ∧ factors.prod = n

/-- Decidability of `IsRadixFactorisation r n factors`. -/
instance instDecidableIsRadixFactorisation (r n : ℕ) (factors : List ℕ) :
    Decidable (IsRadixFactorisation r n factors) :=
  inferInstanceAs (Decidable ((∀ m ∈ factors, 2 ≤ m ∧ m ≤ r) ∧ factors.prod = n))

/-- A natural number `n` is radix-`r` factorable if it admits at least one radix-`r`
factorisation. -/
def IsRadixFactorable (r n : ℕ) : Prop :=
  ∃ factors : List ℕ, IsRadixFactorisation r n factors

/-- The radix depth $\tau_r(n)$ is the least number of factors in a radix-`r` factorisation of
`n`. -/
noncomputable def radixDepth (r n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ factors : List ℕ, IsRadixFactorisation r n factors ∧ factors.length = d}

/-- Unfolding characterisation of `IsRadixFactorisation`. -/
@[simp, grind =]
theorem isRadixFactorisation_iff (r n : ℕ) (factors : List ℕ) :
    IsRadixFactorisation r n factors ↔
      (∀ m ∈ factors, 2 ≤ m ∧ m ≤ r) ∧ factors.prod = n := by
  rfl

/-- Unfolding characterisation of `IsRadixFactorable`. -/
@[simp, grind =]
theorem isRadixFactorable_iff (r n : ℕ) :
    IsRadixFactorable r n ↔ ∃ factors : List ℕ, IsRadixFactorisation r n factors := by
  rfl

/-- Definitional unfolding of `radixDepth`. -/
theorem radixDepth_def (r n : ℕ) :
    radixDepth r n =
      sInf {d : ℕ | ∃ factors : List ℕ, IsRadixFactorisation r n factors ∧ factors.length = d} := by
  rfl

/-- The empty list is a radix-`r` factorisation of `1` for any radix cap `r`. -/
theorem isRadixFactorisation_nil (r : ℕ) : IsRadixFactorisation r 1 [] := by
  simp [IsRadixFactorisation]

/-- The unit length `1` is radix-`r` factorable for every `r`. -/
theorem isRadixFactorable_one (r : ℕ) : IsRadixFactorable r 1 :=
  ⟨[], isRadixFactorisation_nil r⟩

/-- A single factor `n` forms a length-one radix-`r` factorisation whenever `2 ≤ n ≤ r`. -/
theorem isRadixFactorisation_singleton {r n : ℕ} (h2 : 2 ≤ n) (hr : n ≤ r) :
    IsRadixFactorisation r n [n] := by
  simp [IsRadixFactorisation, h2, hr]

/-- Any integer `n` with `2 ≤ n ≤ r` is radix-`r` factorable in a single layer. -/
theorem isRadixFactorable_of_bounds {r n : ℕ} (h2 : 2 ≤ n) (hr : n ≤ r) :
    IsRadixFactorable r n :=
  ⟨[n], isRadixFactorisation_singleton h2 hr⟩

/-- Prepending a valid radix `m` with `2 ≤ m ≤ r` multiplies the factored length by `m`. -/
theorem isRadixFactorisation_cons {r m n : ℕ} {factors : List ℕ}
    (h2 : 2 ≤ m) (hr : m ≤ r) (hf : IsRadixFactorisation r n factors) :
    IsRadixFactorisation r (m * n) (m :: factors) := by
  rcases hf with ⟨hmem, hprod⟩
  refine ⟨?_, by simp [hprod]⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ⟨h2, hr⟩
  · exact hmem x hx'

/-- Concatenating two radix-`r` factorisations yields a radix-`r` factorisation of the product. -/
theorem isRadixFactorisation_append {r m n : ℕ} {l₁ l₂ : List ℕ}
    (h₁ : IsRadixFactorisation r m l₁) (h₂ : IsRadixFactorisation r n l₂) :
    IsRadixFactorisation r (m * n) (l₁ ++ l₂) := by
  rcases h₁ with ⟨hmem₁, hprod₁⟩
  rcases h₂ with ⟨hmem₂, hprod₂⟩
  refine ⟨?_, by simp [List.prod_append, hprod₁, hprod₂]⟩
  intro x hx
  rcases List.mem_append.mp hx with hx₁ | hx₂
  · exact hmem₁ x hx₁
  · exact hmem₂ x hx₂

/-- The product of two radix-`r` factorable lengths is radix-`r` factorable. -/
theorem isRadixFactorable_mul {r m n : ℕ}
    (h₁ : IsRadixFactorable r m) (h₂ : IsRadixFactorable r n) :
    IsRadixFactorable r (m * n) := by
  rcases h₁ with ⟨l₁, hl₁⟩
  rcases h₂ with ⟨l₂, hl₂⟩
  exact ⟨l₁ ++ l₂, isRadixFactorisation_append hl₁ hl₂⟩

/-- Repeating a valid radix `m` (`2 ≤ m ≤ r`) `k` times factors `m ^ k`. -/
theorem isRadixFactorisation_replicate {r m : ℕ} (k : ℕ) (h2 : 2 ≤ m) (hr : m ≤ r) :
    IsRadixFactorisation r (m ^ k) (List.replicate k m) := by
  refine ⟨?_, by simp⟩
  intro x hx
  have hxm : x = m := List.eq_of_mem_replicate hx
  subst hxm
  exact ⟨h2, hr⟩

/-- Monotonicity of radix factorisations with respect to the radix cap `r`. -/
theorem isRadixFactorisation_mono {r₁ r₂ n : ℕ} {factors : List ℕ}
    (hr : r₁ ≤ r₂) (h : IsRadixFactorisation r₁ n factors) :
    IsRadixFactorisation r₂ n factors := by
  rcases h with ⟨hmem, hprod⟩
  refine ⟨?_, hprod⟩
  intro m hm
  exact ⟨(hmem m hm).1, le_trans (hmem m hm).2 hr⟩

/-- Monotonicity of radix factorability with respect to the radix cap `r`. -/
theorem isRadixFactorable_mono {r₁ r₂ n : ℕ} (hr : r₁ ≤ r₂) (h : IsRadixFactorable r₁ n) :
    IsRadixFactorable r₂ n := by
  rcases h with ⟨factors, hf⟩
  exact ⟨factors, isRadixFactorisation_mono hr hf⟩

/-- Every radix-`r` factorable length `n` admits a radix-`r` factorisation achieving the minimum
length `radixDepth r n`. -/
theorem radixDepth_spec {r n : ℕ} (h : IsRadixFactorable r n) :
    ∃ factors : List ℕ, IsRadixFactorisation r n factors ∧ factors.length = radixDepth r n := by
  rcases h with ⟨factors, hf⟩
  have hne :
      {d : ℕ | ∃ l : List ℕ, IsRadixFactorisation r n l ∧ l.length = d}.Nonempty :=
    ⟨factors.length, factors, hf, rfl⟩
  exact Nat.sInf_mem hne

/-- The minimum radix depth `radixDepth r n` is bounded above by the length of any valid
radix-`r` factorisation of `n`. -/
theorem radixDepth_le_length {r n : ℕ} {factors : List ℕ}
    (h : IsRadixFactorisation r n factors) :
    radixDepth r n ≤ factors.length :=
  Nat.sInf_le ⟨factors, h, rfl⟩

/-- Increasing the radix cap can only decrease or preserve the minimum radix depth. -/
theorem radixDepth_anti_radix {r₁ r₂ n : ℕ} (hr : r₁ ≤ r₂) (h : IsRadixFactorable r₁ n) :
    radixDepth r₂ n ≤ radixDepth r₁ n := by
  rcases radixDepth_spec h with ⟨factors, hf, hlen⟩
  rw [← hlen]
  exact radixDepth_le_length (isRadixFactorisation_mono hr hf)

/-- The product `n` of a radix-`r` factorisation of length `d` is at most `r ^ d`. -/
theorem prod_le_pow_length_of_isRadixFactorisation {r n : ℕ} {factors : List ℕ}
    (h : IsRadixFactorisation r n factors) :
    n ≤ r ^ factors.length := by
  rcases h with ⟨hmem, rfl⟩
  induction factors with
  | nil => simp
  | cons m rest ih =>
    have hm : m ≤ r := (hmem m List.mem_cons_self).2
    have hrest : ∀ x ∈ rest, 2 ≤ x ∧ x ≤ r := fun x hx ↦ hmem x (List.mem_cons_of_mem m hx)
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul hm (ih hrest)

/-- The product `n` of a radix-`r` factorisation of length `d` is at least `2 ^ d`. -/
theorem two_pow_length_le_prod_of_isRadixFactorisation {r n : ℕ} {factors : List ℕ}
    (h : IsRadixFactorisation r n factors) :
    2 ^ factors.length ≤ n := by
  rcases h with ⟨hmem, rfl⟩
  induction factors with
  | nil => simp
  | cons m rest ih =>
    have hm : 2 ≤ m := (hmem m List.mem_cons_self).1
    have hrest : ∀ x ∈ rest, 2 ≤ x ∧ x ≤ r := fun x hx ↦ hmem x (List.mem_cons_of_mem m hx)
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul hm (ih hrest)

/-- Any radix-factorable natural number is strictly positive. -/
theorem pos_of_isRadixFactorisation {r n : ℕ} {factors : List ℕ}
    (h : IsRadixFactorisation r n factors) :
    0 < n := by
  have h2 : 0 < 2 ^ factors.length := Nat.pos_of_ne_zero (by positivity)
  exact lt_of_lt_of_le h2 (two_pow_length_le_prod_of_isRadixFactorisation h)

/-- Any radix-`r` factorable length `n` satisfies `n ≤ r ^ radixDepth r n`. -/
theorem le_pow_radixDepth {r n : ℕ} (h : IsRadixFactorable r n) :
    n ≤ r ^ radixDepth r n := by
  rcases radixDepth_spec h with ⟨factors, hf, hlen⟩
  rw [← hlen]
  exact prod_le_pow_length_of_isRadixFactorisation hf

/-- Any radix-`r` factorable length `n` satisfies `2 ^ radixDepth r n ≤ n`. -/
theorem two_pow_radixDepth_le {r n : ℕ} (h : IsRadixFactorable r n) :
    2 ^ radixDepth r n ≤ n := by
  rcases radixDepth_spec h with ⟨factors, hf, hlen⟩
  rw [← hlen]
  exact two_pow_length_le_prod_of_isRadixFactorisation hf

/-- A non-empty radix-`r` factorisation forces the radix cap `r` to be at least `2`. -/
theorem two_le_radix_of_isRadixFactorisation_of_length_pos {r n : ℕ} {factors : List ℕ}
    (hf : IsRadixFactorisation r n factors) (hd : 0 < factors.length) :
    2 ≤ r := by
  cases factors with
  | nil => simp at hd
  | cons m rest =>
    have hm := hf.1 m List.mem_cons_self
    exact le_trans hm.1 hm.2

/-- If `n` is radix-`r` factorable and `r ^ d < n` with `1 ≤ r`, then the minimum factor count
exceeds `d`. -/
theorem radixDepth_gt_of_pow_lt {r n d : ℕ} (hr : 1 ≤ r) (h : IsRadixFactorable r n)
    (hlt : r ^ d < n) :
    d < radixDepth r n := by
  by_contra! hle
  have hpow : r ^ radixDepth r n ≤ r ^ d := Nat.pow_le_pow_right hr hle
  have hn : n ≤ r ^ radixDepth r n := le_pow_radixDepth h
  exact not_lt_of_ge (le_trans hn hpow) hlt

/-- If `factors` is a non-empty radix-`r` factorisation of `n` and `r ^ (factors.length - 1) < n`,
then `factors` achieves the minimum radix depth `radixDepth r n = factors.length`. -/
theorem radixDepth_eq_of_isRadixFactorisation_of_pow_lt {r n : ℕ} {factors : List ℕ}
    (hf : IsRadixFactorisation r n factors) (hd : 0 < factors.length)
    (hlt : r ^ (factors.length - 1) < n) :
    radixDepth r n = factors.length := by
  have hr2 : 2 ≤ r := two_le_radix_of_isRadixFactorisation_of_length_pos hf hd
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) hr2
  have hle : radixDepth r n ≤ factors.length := radixDepth_le_length hf
  have hgt : factors.length - 1 < radixDepth r n :=
    radixDepth_gt_of_pow_lt hr1 ⟨factors, hf⟩ hlt
  omega

/-- The radix depth of `1` is `0` for any radix cap `r`. -/
@[simp]
theorem radixDepth_one (r : ℕ) : radixDepth r 1 = 0 := by
  have hle : radixDepth r 1 ≤ ([] : List ℕ).length :=
    radixDepth_le_length (isRadixFactorisation_nil r)
  simpa using hle

/-- A radix-`r` factorisation of `n ≥ 2` cannot be the empty list. -/
theorem length_pos_of_isRadixFactorisation_of_two_le {r n : ℕ} {factors : List ℕ}
    (h2 : 2 ≤ n) (hf : IsRadixFactorisation r n factors) :
    0 < factors.length := by
  cases factors with
  | nil =>
    have hprod : ([] : List ℕ).prod = n := hf.2
    simp at hprod
    omega
  | cons m rest => simp

/-- Any integer `n` satisfying `2 ≤ n ≤ r` has radix depth `1`. -/
theorem radixDepth_eq_one {r n : ℕ} (h2 : 2 ≤ n) (hr : n ≤ r) :
    radixDepth r n = 1 := by
  have hf : IsRadixFactorisation r n [n] := isRadixFactorisation_singleton h2 hr
  apply radixDepth_eq_of_isRadixFactorisation_of_pow_lt hf (by simp)
  simpa using lt_of_lt_of_le (by decide : 1 < 2) h2

/-! ### Power-of-Two Radix Depth Formula $\tau_{2^k}(2^a) = \lceil a / k \rceil$ -/

/-- Explicit radix-`2^k` factorisation of `2^a` for `a > 0` and `k ≥ 1`, formed by one remainder
factor `2 ^ ((a - 1) % k + 1)` followed by `(a - 1) / k` factors of `2 ^ k`. -/
private theorem isRadixFactorisation_two_pow_pos {k a : ℕ} (hk : 1 ≤ k) (ha : 0 < a) :
    IsRadixFactorisation (2 ^ k) (2 ^ a)
      ((2 ^ ((a - 1) % k + 1)) :: List.replicate ((a - 1) / k) (2 ^ k)) := by
  set q := (a - 1) / k
  set rem := (a - 1) % k + 1
  have hmod : (a - 1) % k < k := Nat.mod_lt (a - 1) (by omega)
  have hrem1 : 1 ≤ rem := Nat.succ_le_succ (Nat.zero_le _)
  have hremk : rem ≤ k := Nat.succ_le_of_lt hmod
  have hrem_low : 2 ≤ 2 ^ rem := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hrem1
  have hrem_high : 2 ^ rem ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hremk
  have hk_low : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  have hrep : IsRadixFactorisation (2 ^ k) ((2 ^ k) ^ q) (List.replicate q (2 ^ k)) :=
    isRadixFactorisation_replicate q hk_low (le_refl _)
  have hcons := isRadixFactorisation_cons hrem_low hrem_high hrep
  have hdiv : k * q + (a - 1) % k = a - 1 := Nat.div_add_mod (a - 1) k
  have hexp : rem + k * q = a := by omega
  have hprod : 2 ^ rem * (2 ^ k) ^ q = 2 ^ a := by
    rw [← pow_mul, ← pow_add, hexp]
  simpa [hprod] using hcons

/-- Every power of two `2 ^ a` is radix-`2 ^ k` factorable whenever `1 ≤ k`. -/
theorem isRadixFactorable_two_pow {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    IsRadixFactorable (2 ^ k) (2 ^ a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using isRadixFactorable_one (2 ^ k)
  · exact ⟨_, isRadixFactorisation_two_pow_pos hk ha⟩

/-- For any power-of-two radix cap `2 ^ k` (`1 ≤ k`) and exponent `a`, the minimum radix depth is
$\tau_{2^k}(2^a) = \lceil a / k \rceil = (a + k - 1) / k$. -/
theorem radixDepth_two_pow {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    radixDepth (2 ^ k) (2 ^ a) = (a + k - 1) / k := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.div_eq_of_lt (by omega : k - 1 < k)]
  · set q := (a - 1) / k
    set rem := (a - 1) % k + 1
    set factors := (2 ^ rem) :: List.replicate q (2 ^ k)
    have hf : IsRadixFactorisation (2 ^ k) (2 ^ a) factors :=
      isRadixFactorisation_two_pow_pos hk ha
    have hlen : factors.length = q + 1 := by simp [factors]
    have hlen_pos : 0 < factors.length := by simp [factors]
    have hdiv : k * q + (a - 1) % k = a - 1 := Nat.div_add_mod (a - 1) k
    have hlt_exp : k * q < a := by omega
    have hlt_pow : (2 ^ k) ^ (factors.length - 1) < 2 ^ a := by
      rw [hlen, Nat.add_sub_cancel, ← pow_mul]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_exp
    have hdepth :=
      radixDepth_eq_of_isRadixFactorisation_of_pow_lt hf hlen_pos hlt_pow
    have hq_eq : (a + k - 1) / k = q + 1 := by
      have hrewrite : a + k - 1 = (a - 1) + k := by omega
      rw [hrewrite, Nat.add_div_right (a - 1) (by omega : 0 < k)]
    rw [hdepth, hlen, hq_eq]

/-- Every power of two `2 ^ a` is radix-`32` factorable. -/
theorem isRadixFactorable_32_two_pow (a : ℕ) : IsRadixFactorable 32 (2 ^ a) := by
  have h := isRadixFactorable_two_pow (k := 5) (by decide) a
  simpa using h

/-- For radix cap `32 = 2 ^ 5`, the minimum factor count of `2 ^ a` is
$\tau_{32}(2^a) = \lceil a / 5 \rceil = (a + 4) / 5$. -/
theorem radixDepth_32_two_pow (a : ℕ) : radixDepth 32 (2 ^ a) = (a + 4) / 5 := by
  have h := radixDepth_two_pow (k := 5) (by decide) a
  simpa using h

/-- The packed transform length `32768 = 2 ^ 15 = 32 ^ 3` has radix-`32` depth `3`. -/
@[simp]
theorem radixDepth_32_32768 : radixDepth 32 32768 = 3 := by
  have h := radixDepth_32_two_pow 15
  norm_num at h
  exact h

/-- Band length `32 = 2 ^ 5` has radix-`32` depth `1`. -/
@[simp]
theorem radixDepth_32_32 : radixDepth 32 32 = 1 := by
  have h := radixDepth_32_two_pow 5
  norm_num at h
  exact h

/-- Band length `64 = 2 ^ 6` has radix-`32` depth `2`. -/
@[simp]
theorem radixDepth_32_64 : radixDepth 32 64 = 2 := by
  have h := radixDepth_32_two_pow 6
  norm_num at h
  exact h

/-- Band length `128 = 2 ^ 7` has radix-`32` depth `2`. -/
@[simp]
theorem radixDepth_32_128 : radixDepth 32 128 = 2 := by
  have h := radixDepth_32_two_pow 7
  norm_num at h
  exact h

/-- Band length `256 = 2 ^ 8` has radix-`32` depth `2`. -/
@[simp]
theorem radixDepth_32_256 : radixDepth 32 256 = 2 := by
  have h := radixDepth_32_two_pow 8
  norm_num at h
  exact h

/-- Band length `512 = 2 ^ 9` has radix-`32` depth `2`. -/
@[simp]
theorem radixDepth_32_512 : radixDepth 32 512 = 2 := by
  have h := radixDepth_32_two_pow 9
  norm_num at h
  exact h

/-- Band length `1024 = 2 ^ 10` has radix-`32` depth `2`. -/
@[simp]
theorem radixDepth_32_1024 : radixDepth 32 1024 = 2 := by
  have h := radixDepth_32_two_pow 10
  norm_num at h
  exact h

/-- Band length `2048 = 2 ^ 11` has radix-`32` depth `3`. -/
@[simp]
theorem radixDepth_32_2048 : radixDepth 32 2048 = 3 := by
  have h := radixDepth_32_two_pow 11
  norm_num at h
  exact h

/-! ### Sequential Depth and Real Block Width Formulas -/

/-- Total sequential layer depth $d = \tau_r(L) + 1 + \max_\lambda \tau_r(M_\lambda)$ of the
ragged Fourier factorisation with radix cap `r`, packed transform length `L`, and band
transform lengths `M`. -/
noncomputable def factorisationDepthBound (r L : ℕ) {Λ : Type*} [Fintype Λ] (M : Λ → ℕ) : ℕ :=
  radixDepth r L + 1 + Finset.sup Finset.univ (fun l ↦ radixDepth r (M l))

/-- Real block width bound $w = \max\{2r, 4, 2D\}$ across complex Fourier blocks of radix at
most `r` ($2r$ real entries) and packed-pair router blocks ($4$ real inputs and at most $2D$
real outputs, where $D$ is the maximum packed-pair fan-out). -/
def factorisationWidthBound (r D : ℕ) : ℕ :=
  max (2 * r) (max 4 (2 * D))

/-- Definitional unfolding of `factorisationDepthBound`. -/
theorem factorisationDepthBound_def (r L : ℕ) {Λ : Type*} [Fintype Λ] (M : Λ → ℕ) :
    factorisationDepthBound r L M =
      radixDepth r L + 1 + Finset.sup Finset.univ (fun l ↦ radixDepth r (M l)) := by
  rfl

/-- Definitional unfolding of `factorisationWidthBound`. -/
theorem factorisationWidthBound_def (r D : ℕ) :
    factorisationWidthBound r D = max (2 * r) (max 4 (2 * D)) := by
  rfl

/-- Every Fourier block of real width at most `2 * r` fits within `factorisationWidthBound r D`. -/
theorem two_mul_radix_le_factorisationWidthBound (r D : ℕ) :
    2 * r ≤ factorisationWidthBound r D :=
  le_max_left _ _

/-- Every packed-pair router block input of `4` real entries fits within
`factorisationWidthBound r D`. -/
theorem four_le_factorisationWidthBound (r D : ℕ) :
    4 ≤ factorisationWidthBound r D :=
  le_trans (le_max_left 4 (2 * D)) (le_max_right (2 * r) _)

/-- Every packed-pair router block output of `2 * D` real entries fits within
`factorisationWidthBound r D`. -/
theorem two_mul_fanOut_le_factorisationWidthBound (r D : ℕ) :
    2 * D ≤ factorisationWidthBound r D :=
  le_trans (le_max_right 4 (2 * D)) (le_max_right (2 * r) _)

/-- The radix depth of each individual band `l` is bounded by the supremum over all bands. -/
theorem radixDepth_band_le_sup (r : ℕ) {Λ : Type*} [Fintype Λ] (M : Λ → ℕ) (l : Λ) :
    radixDepth r (M l) ≤ Finset.sup Finset.univ (fun i ↦ radixDepth r (M i)) :=
  Finset.le_sup (f := fun i ↦ radixDepth r (M i)) (Finset.mem_univ l)

/-- The packed transform stage depth is strictly less than the total factorisation depth bound. -/
theorem radixDepth_packed_lt_factorisationDepthBound (r L : ℕ) {Λ : Type*} [Fintype Λ]
    (M : Λ → ℕ) :
    radixDepth r L < factorisationDepthBound r L M := by
  unfold factorisationDepthBound
  omega

/-- Each band transform stage depth is strictly less than the total factorisation depth bound. -/
theorem radixDepth_band_lt_factorisationDepthBound (r L : ℕ) {Λ : Type*} [Fintype Λ]
    (M : Λ → ℕ) (l : Λ) :
    radixDepth r (M l) < factorisationDepthBound r L M := by
  have hsup := radixDepth_band_le_sup r M l
  unfold factorisationDepthBound
  omega

/-- Evaluation of `factorisationDepthBound` when the maximum band radix depth equals `B`. -/
theorem factorisationDepthBound_eq_of_max (r L : ℕ) {Λ : Type*} [Fintype Λ] (M : Λ → ℕ) {B : ℕ}
    (hle : ∀ l : Λ, radixDepth r (M l) ≤ B)
    (hmem : ∃ l : Λ, radixDepth r (M l) = B) :
    factorisationDepthBound r L M = radixDepth r L + 1 + B := by
  unfold factorisationDepthBound
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun l _ ↦ hle l
  · rcases hmem with ⟨l, hl⟩
    rw [← hl]
    exact radixDepth_band_le_sup r M l

/-! ### Principal Multi-Resolution Frequency Band Layout ($N = 65{,}536$, $44.1\text{ kHz}$) -/

/-- Specification of an octave in the multi-resolution Constant-Q layout, recording the octave
index, number of positive-frequency bands, minimum and maximum rounded centre frequencies in hertz,
shared band transform length $M_\lambda$, and mixed-radix factorisation plan. -/
structure OctaveBandSpec where
  /-- Octave index (1 through 9). -/
  octave : ℕ
  /-- Number of positive-frequency bands in the octave. -/
  numBands : ℕ
  /-- Minimum rounded band centre frequency in hertz. -/
  minCentreHz : ℕ
  /-- Maximum rounded band centre frequency in hertz. -/
  maxCentreHz : ℕ
  /-- Shared band coefficient transform length $M_\lambda$. -/
  bandLen : ℕ
  /-- Mixed-radix factorisation plan for the band transform of length $M_\lambda$. -/
  radixPlan : List ℕ
  deriving DecidableEq, Repr

/-- Signal slice length $N = 65{,}536$ of the principal configuration. -/
def principalSliceLen : ℕ := 65536

/-- Packed half-length $L = N / 2 = 32{,}768$ of the principal configuration. -/
def principalPackedLen : ℕ := 32768

/-- Audio sample rate $44{,}100\text{ Hz}$ of the principal configuration. -/
def principalSampleRateHz : ℕ := 44100

/-- Radix cap $r = 32$ of the principal implementation. -/
def principalRadixCap : ℕ := 32

/-- Maximum packed-pair router fan-out $D = 7$ of the principal layout (attained at packed pairs
59 through 63). -/
def principalFanOut : ℕ := 7

/-- Transform length $M_{\mathrm{DC}} = 128$ of the zero-frequency (DC) sideband. -/
def dcSidebandLen : ℕ := 128

/-- Mixed-radix plan `[16, 8]` for the length-128 DC sideband. -/
def dcSidebandPlan : List ℕ := [16, 8]

/-- Transform length $M_{\mathrm{Nyq}} = 2048$ of the Nyquist sideband. -/
def nyquistSidebandLen : ℕ := 2048

/-- Mixed-radix plan `[32, 8, 8]` for the length-2048 Nyquist sideband. -/
def nyquistSidebandPlan : List ℕ := [32, 8, 8]

/-- Packed factorisation plan `[32, 32, 32]` for the length-32,768 packed Fourier transform. -/
def principalPackedPlan : List ℕ := [32, 32, 32]

/-- The nine-octave multi-resolution band specification at $N = 65{,}536$ and $44.1\text{ kHz}$,
combining three CQT resolutions (3 octaves at 8 bands/octave, 4 octaves at 16 bands/octave, and
2 octaves at 32 bands/octave). -/
def principalOctaveSpecs : List OctaveBandSpec :=
  [ { octave := 1, numBands := 8,  minCentreHz := 43,    maxCentreHz := 81,
      bandLen := 32,   radixPlan := [32] },
    { octave := 2, numBands := 8,  minCentreHz := 88,    maxCentreHz := 165,
      bandLen := 64,   radixPlan := [8, 8] },
    { octave := 3, numBands := 8,  minCentreHz := 180,   maxCentreHz := 337,
      bandLen := 128,  radixPlan := [16, 8] },
    { octave := 4, numBands := 16, minCentreHz := 345,   maxCentreHz := 666,
      bandLen := 128,  radixPlan := [16, 8] },
    { octave := 5, numBands := 16, minCentreHz := 695,   maxCentreHz := 1342,
      bandLen := 256,  radixPlan := [16, 16] },
    { octave := 6, numBands := 16, minCentreHz := 1402,  maxCentreHz := 2708,
      bandLen := 512,  radixPlan := [32, 16] },
    { octave := 7, numBands := 16, minCentreHz := 2830,  maxCentreHz := 5464,
      bandLen := 1024, radixPlan := [32, 32] },
    { octave := 8, numBands := 32, minCentreHz := 5512,  maxCentreHz := 10905,
      bandLen := 1024, radixPlan := [32, 32] },
    { octave := 9, numBands := 32, minCentreHz := 11147, maxCentreHz := 21810,
      bandLen := 2048, radixPlan := [32, 8, 8] } ]

/-- Complete list of transform lengths $M_\lambda$ across all 154 retained bands (DC sideband,
152 positive-frequency bands across 9 octaves, and Nyquist sideband). -/
def principalAllBandLengths : List ℕ :=
  [dcSidebandLen] ++
    (principalOctaveSpecs.flatMap fun s ↦ List.replicate s.numBands s.bandLen) ++
    [nyquistSidebandLen]

/-- Helper lemma for the sum of a `flatMap` of replicated natural numbers. -/
private theorem sum_flatMap_replicate {α : Type*} (l : List α) (count val : α → ℕ) :
    (l.flatMap fun s ↦ List.replicate (count s) (val s)).sum =
      (l.map fun s ↦ count s * val s).sum := by
  induction l with
  | nil => simp
  | cons s rest ih => simp [List.flatMap_cons, ih]

/-- The packed length $L = 32{,}768$ is exactly half the slice length $N = 65{,}536$. -/
theorem principalSliceLen_eq_two_mul_packedLen :
    principalSliceLen = 2 * principalPackedLen := by
  rfl

/-- The principal layout contains 9 octaves. -/
@[simp]
theorem principalOctaveSpecs_length : principalOctaveSpecs.length = 9 := by
  rfl

/-- The 9 octaves contain $8 + 8 + 8 + 16 + 16 + 16 + 16 + 32 + 32 = 152$ positive-frequency
bands. -/
theorem principalPositiveBandCount_eq :
    (principalOctaveSpecs.map OctaveBandSpec.numBands).sum = 152 := by
  rfl

/-- Including the DC and Nyquist sidebands yields $152 + 2 = 154$ retained bands. -/
theorem principalTotalRetainedBands_eq :
    (principalOctaveSpecs.map OctaveBandSpec.numBands).sum + 2 = 154 := by
  rfl

/-- The list of all retained band transform lengths has length 154. -/
@[simp]
theorem principalAllBandLengths_length : principalAllBandLengths.length = 154 := by
  simp [principalAllBandLengths, principalPositiveBandCount_eq]

/-- Band transform length function $M : \mathrm{Fin}\,154 \to \mathbb{N}$ indexing all 154 retained
bands of the principal configuration. -/
def principalBandLen (i : Fin 154) : ℕ :=
  principalAllBandLengths[i.1]'(by rw [principalAllBandLengths_length]; exact i.2)

/-- Definitional unfolding of `principalBandLen`. -/
theorem principalBandLen_def (i : Fin 154) :
    principalBandLen i =
      principalAllBandLengths[i.1]'(by rw [principalAllBandLengths_length]; exact i.2) := by
  rfl

/-- The packed transform plan `[32, 32, 32]` is a valid radix-32 factorisation of
$L = 32{,}768 = 32^3$. -/
theorem isRadixFactorisation_principalPackedPlan :
    IsRadixFactorisation 32 principalPackedLen principalPackedPlan := by
  decide

/-- The packed transform plan `[32, 32, 32]` achieves the minimum radix-32 depth `3`. -/
theorem length_principalPackedPlan_eq_radixDepth :
    principalPackedPlan.length = radixDepth 32 principalPackedLen := by
  rw [principalPackedLen, radixDepth_32_32768]
  rfl

/-- The DC sideband plan `[16, 8]` is a valid radix-32 factorisation of $M_{\mathrm{DC}} = 128$. -/
theorem isRadixFactorisation_dcSideband :
    IsRadixFactorisation 32 dcSidebandLen dcSidebandPlan := by
  decide

/-- The DC sideband plan `[16, 8]` achieves the minimum radix-32 depth `2`. -/
theorem radixDepth_dcSideband :
    dcSidebandPlan.length = radixDepth 32 dcSidebandLen := by
  rw [dcSidebandLen, radixDepth_32_128]
  rfl

/-- The Nyquist sideband plan `[32, 8, 8]` is a valid radix-32 factorisation of
$M_{\mathrm{Nyq}} = 2048$. -/
theorem isRadixFactorisation_nyquistSideband :
    IsRadixFactorisation 32 nyquistSidebandLen nyquistSidebandPlan := by
  decide

/-- The Nyquist sideband plan `[32, 8, 8]` achieves the minimum radix-32 depth `3`. -/
theorem radixDepth_nyquistSideband :
    nyquistSidebandPlan.length = radixDepth 32 nyquistSidebandLen := by
  rw [nyquistSidebandLen, radixDepth_32_2048]
  rfl

/-- Every octave in the principal layout has strictly ordered centre frequency bounds within the
Nyquist limit $22{,}050\text{ Hz}$. -/
theorem principalOctaveSpecs_centreHz_bounds :
    ∀ spec ∈ principalOctaveSpecs,
      0 < spec.minCentreHz ∧ spec.minCentreHz < spec.maxCentreHz ∧
        2 * spec.maxCentreHz ≤ principalSampleRateHz := by
  decide

/-- Every radix plan in the principal 9-octave layout is a valid radix-32 factorisation of its
octave band length $M_\lambda$. -/
theorem principalOctaveSpecs_valid_radixFactorisation :
    ∀ spec ∈ principalOctaveSpecs, IsRadixFactorisation 32 spec.bandLen spec.radixPlan := by
  decide

/-- Every radix plan in the principal 9-octave layout achieves the theoretical minimum radix-32
depth $\tau_{32}(M_\lambda)$. -/
theorem principalOctaveSpecs_minimal_radixDepth :
    ∀ spec ∈ principalOctaveSpecs, spec.radixPlan.length = radixDepth 32 spec.bandLen := by
  intro spec hspec
  fin_cases hspec <;> simp

/-- Every octave band length in `principalOctaveSpecs` belongs to
`[32, 64, 128, 256, 512, 1024, 2048]`. -/
theorem mem_bandLengthSet_of_mem_principalOctaveSpecs :
    ∀ spec ∈ principalOctaveSpecs,
      spec.bandLen ∈ ([32, 64, 128, 256, 512, 1024, 2048] : List ℕ) := by
  decide

/-- Every retained band length in `principalAllBandLengths` belongs to the power-of-two set
`{32, 64, 128, 256, 512, 1024, 2048}`. -/
theorem mem_bandLengthSet_of_mem_principalAllBandLengths :
    ∀ m ∈ principalAllBandLengths, m ∈ ([32, 64, 128, 256, 512, 1024, 2048] : List ℕ) := by
  intro m hm
  simp only [principalAllBandLengths, List.mem_append, List.mem_singleton,
    List.mem_flatMap, List.mem_replicate] at hm
  rcases hm with (rfl | ⟨spec, hspec, -, rfl⟩) | rfl
  · decide
  · exact mem_bandLengthSet_of_mem_principalOctaveSpecs spec hspec
  · decide

/-- Every band length `m ∈ {32, 64, 128, 256, 512, 1024, 2048}` is radix-32 factorable. -/
theorem isRadixFactorable_32_of_mem_bandLengthSet :
    ∀ m ∈ ([32, 64, 128, 256, 512, 1024, 2048] : List ℕ), IsRadixFactorable 32 m := by
  intro m hm
  fin_cases hm
  · exact isRadixFactorable_32_two_pow 5
  · exact isRadixFactorable_32_two_pow 6
  · exact isRadixFactorable_32_two_pow 7
  · exact isRadixFactorable_32_two_pow 8
  · exact isRadixFactorable_32_two_pow 9
  · exact isRadixFactorable_32_two_pow 10
  · exact isRadixFactorable_32_two_pow 11

/-- Every band length `m ∈ {32, 64, 128, 256, 512, 1024, 2048}` has radix-32 depth at most `3`. -/
theorem radixDepth_32_le_three_of_mem_bandLengthSet :
    ∀ m ∈ ([32, 64, 128, 256, 512, 1024, 2048] : List ℕ), radixDepth 32 m ≤ 3 := by
  intro m hm
  fin_cases hm <;> simp

/-- Every band `i : Fin 154` in the principal layout is radix-32 factorable. -/
theorem isRadixFactorable_principalBandLen (i : Fin 154) :
    IsRadixFactorable 32 (principalBandLen i) := by
  have hmem : principalBandLen i ∈ principalAllBandLengths :=
    List.getElem_mem _
  exact isRadixFactorable_32_of_mem_bandLengthSet _
    (mem_bandLengthSet_of_mem_principalAllBandLengths _ hmem)

/-- Every band `i : Fin 154` in the principal layout has radix-32 depth at most `3`. -/
theorem radixDepth_32_principalBandLen_le_three (i : Fin 154) :
    radixDepth 32 (principalBandLen i) ≤ 3 := by
  have hmem : principalBandLen i ∈ principalAllBandLengths :=
    List.getElem_mem _
  exact radixDepth_32_le_three_of_mem_bandLengthSet _
    (mem_bandLengthSet_of_mem_principalAllBandLengths _ hmem)

/-- Helper lemma indexing the trailing element of `l ++ [x]`. -/
private theorem getElem_append_singleton_last {α : Type*} (l : List α) (x : α)
    (i : ℕ) (hi : i = l.length) (h : i < (l ++ [x]).length) :
    (l ++ [x])[i]'h = x := by
  subst hi
  simp

/-- The Nyquist band at index `153` has transform length `2048`. -/
theorem principalBandLen_nyquist :
    principalBandLen ⟨153, by decide⟩ = 2048 := by
  change (([dcSidebandLen] ++
    (principalOctaveSpecs.flatMap fun s ↦ List.replicate s.numBands s.bandLen)) ++
    [nyquistSidebandLen])[153]'(by simp [principalPositiveBandCount_eq]) = 2048
  apply getElem_append_singleton_last
  simp [principalPositiveBandCount_eq]

/-- The maximum band radix-32 depth across all 154 retained bands of the principal layout is `3`. -/
@[simp]
theorem principalMaxBandRadixDepth_eq :
    Finset.sup Finset.univ (fun i : Fin 154 ↦ radixDepth 32 (principalBandLen i)) = 3 := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ ↦ radixDepth_32_principalBandLen_le_three i
  · have hnyq : radixDepth 32 (principalBandLen ⟨153, by decide⟩) = 3 := by
      rw [principalBandLen_nyquist, radixDepth_32_2048]
    rw [← hnyq]
    exact radixDepth_band_le_sup 32 principalBandLen ⟨153, by decide⟩

/-- For the principal configuration ($r = 32$, $L = 32{,}768$), the ragged Fourier factorisation
depth bound is $\tau_{32}(32{,}768) + 1 + \max_\lambda \tau_{32}(M_\lambda) = 3 + 1 + 3 = 7$. -/
theorem principalFactorisationDepthBound_eq :
    factorisationDepthBound 32 32768 principalBandLen = 7 := by
  unfold factorisationDepthBound
  rw [radixDepth_32_32768, principalMaxBandRadixDepth_eq]

/-- For the principal configuration ($r = 32$, fan-out $D = 7$), the real block width bound is
$\max\{2 \cdot 32, 4, 2 \cdot 7\} = 64$. -/
theorem principalFactorisationWidthBound_eq :
    factorisationWidthBound 32 7 = 64 := by
  rfl

/-! ### Total Coefficient Count and Reference STFT Comparison -/

/-- Total complex coefficients across the 152 positive-frequency bands of the principal 9-octave
layout equals $130{,}816$. -/
theorem principalPositiveCoeffCount_eq :
    (principalOctaveSpecs.map fun s ↦ s.numBands * s.bandLen).sum = 130816 := by
  rfl

/-- Total complex coefficients across all 154 retained bands (DC sideband of length 128, 152
positive-frequency bands totaling $130{,}816$, and Nyquist sideband of length 2048) equals
$132{,}992$. -/
theorem principalTotalCoeffCount_eq :
    dcSidebandLen +
      (principalOctaveSpecs.map fun s ↦ s.numBands * s.bandLen).sum +
      nyquistSidebandLen = 132992 := by
  rfl

/-- The sum of `principalAllBandLengths` equals $132{,}992$. -/
theorem principalAllBandLengths_sum_eq :
    principalAllBandLengths.sum = 132992 := by
  simp [principalAllBandLengths, sum_flatMap_replicate,
    principalPositiveCoeffCount_eq, dcSidebandLen, nyquistSidebandLen]

/-- General sum identity for indexing a list `l : List ℕ` over `Fin n` when `l.length = n`. -/
private theorem sum_fin_getElem_eq_list_sum (l : List ℕ) (n : ℕ) (h : l.length = n) :
    (∑ i : Fin n, l[i.1]'(by rw [h]; exact i.2)) = l.sum := by
  subst h
  rw [Fin.sum_univ_def]
  have hmap : List.map (fun i : Fin l.length ↦ l[i.1]'i.2) (List.finRange l.length) = l := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hmap]

/-- The sum of `principalBandLen i` over all `i : Fin 154` equals $132{,}992$ complex
coefficients. -/
theorem sum_principalBandLen_eq :
    (∑ i : Fin 154, principalBandLen i) = 132992 := by
  unfold principalBandLen
  rw [sum_fin_getElem_eq_list_sum principalAllBandLengths 154 principalAllBandLengths_length,
    principalAllBandLengths_sum_eq]

/-- Reference STFT Hann window length ($2048$ samples). -/
def stftWindowLen : ℕ := 2048

/-- Reference STFT hop size ($512$ samples). -/
def stftHopLen : ℕ := 512

/-- Number of non-redundant real-input frequency bins $\lfloor W / 2 \rfloor + 1$ for an STFT of
window length `windowLen`. -/
def stftFreqBins (windowLen : ℕ) : ℕ := windowLen / 2 + 1

/-- Number of centred STFT time frames $\lfloor N / H \rfloor + 1$ for signal length `signalLen`
and hop size `hopLen`. -/
def stftCentredFrames (signalLen hopLen : ℕ) : ℕ := signalLen / hopLen + 1

/-- Total number of complex coefficients produced by a real-input centred STFT. -/
def stftTotalCoeffs (signalLen windowLen hopLen : ℕ) : ℕ :=
  stftFreqBins windowLen * stftCentredFrames signalLen hopLen

/-- Definitional unfolding of `stftFreqBins`. -/
theorem stftFreqBins_def (windowLen : ℕ) :
    stftFreqBins windowLen = windowLen / 2 + 1 := by
  rfl

/-- Definitional unfolding of `stftCentredFrames`. -/
theorem stftCentredFrames_def (signalLen hopLen : ℕ) :
    stftCentredFrames signalLen hopLen = signalLen / hopLen + 1 := by
  rfl

/-- Definitional unfolding of `stftTotalCoeffs`. -/
theorem stftTotalCoeffs_def (signalLen windowLen hopLen : ℕ) :
    stftTotalCoeffs signalLen windowLen hopLen =
      stftFreqBins windowLen * stftCentredFrames signalLen hopLen := by
  rfl

/-- A 2048-sample real-input STFT window has $1025$ non-redundant frequency bins. -/
theorem principalStftFreqBins_eq : stftFreqBins stftWindowLen = 1025 := by
  rfl

/-- Centred framing with hop size 512 on a 65,536-sample slice produces $129$ time frames. -/
theorem principalStftFrames_eq :
    stftCentredFrames principalSliceLen stftHopLen = 129 := by
  rfl

/-- The reference STFT with 2048-sample Hann window, 512-sample hop, and centred framing on
$N = 65{,}536$ produces $1025 \times 129 = 132{,}225$ complex coefficients. -/
theorem principalStftTotalCoeffs_eq :
    stftTotalCoeffs principalSliceLen stftWindowLen stftHopLen = 132225 := by
  rfl

/-- The difference in complex coefficient count between the 154-band CQT ($132{,}992$) and the
reference STFT ($132{,}225$) is $767$ coefficients. -/
theorem principalCoeffDiff_eq :
    principalAllBandLengths.sum -
      stftTotalCoeffs principalSliceLen stftWindowLen stftHopLen = 767 := by
  rw [principalAllBandLengths_sum_eq, principalStftTotalCoeffs_eq]

/-- Cross-multiplied integer bound certifying that the relative difference
$(132{,}992 - 132{,}225) / 132{,}992 = 767 / 132{,}992$ is strictly below $0.6\% = 6 / 1000$. -/
theorem principalStftRelativeDiff_nat_lt :
    (principalAllBandLengths.sum -
        stftTotalCoeffs principalSliceLen stftWindowLen stftHopLen) * 1000 <
      6 * principalAllBandLengths.sum := by
  rw [principalAllBandLengths_sum_eq, principalStftTotalCoeffs_eq]
  decide

/-- Rational inequality certifying that the reference STFT coefficient count $132{,}225$ is within
$0.6\%$ ($6 / 1000$) of the CQT's $132{,}992$ complex coefficients. -/
theorem principalStftRelativeDiff_lt :
    ((principalAllBandLengths.sum : ℚ) -
        (stftTotalCoeffs principalSliceLen stftWindowLen stftHopLen : ℚ)) /
      (principalAllBandLengths.sum : ℚ) < 6 / 1000 := by
  rw [principalAllBandLengths_sum_eq, principalStftTotalCoeffs_eq]
  norm_num

/-! ### Dependency-Cone Cardinality Bound and 7-Layer Arithmetic Necessity -/

/-- The input dependency cone of output slot `j` through a sequence of block layers
`layers : List (α → Finset α)`, where `L :: rest` means the final layer `L` reads for each output
`j` a finite set `L j` of intermediate entries produced by the preceding layers `rest`. -/
def dependencyCone {α : Type*} [DecidableEq α] :
    List (α → Finset α) → α → Finset α
  | [], j => {j}
  | L :: rest, j => (L j).biUnion (dependencyCone rest)

/-- With zero layers (identity wiring), output `j` depends only on input `{j}`. -/
@[simp, grind =]
theorem dependencyCone_nil {α : Type*} [DecidableEq α] (j : α) :
    dependencyCone ([] : List (α → Finset α)) j = {j} := by
  rfl

/-- Adding a layer `L` takes the union of the dependency cones of the intermediate entries
`i ∈ L j` read by output `j`. -/
@[simp, grind =]
theorem dependencyCone_cons {α : Type*} [DecidableEq α]
    (L : α → Finset α) (rest : List (α → Finset α)) (j : α) :
    dependencyCone (L :: rest) j = (L j).biUnion (dependencyCone rest) := by
  rfl

/-- After `d = layers.length` layers in which every block reads at most `r` complex inputs from the
previous layer (`∀ L ∈ layers, ∀ i, (L i).card ≤ r`), each output `j` depends on at most `r ^ d`
stage inputs. -/
theorem card_dependencyCone_le_pow {α : Type*} [DecidableEq α] (r : ℕ)
    (layers : List (α → Finset α))
    (hr : ∀ L ∈ layers, ∀ i : α, (L i).card ≤ r) (j : α) :
    (dependencyCone layers j).card ≤ r ^ layers.length := by
  induction layers generalizing j with
  | nil =>
    simp [dependencyCone]
  | cons L rest ih =>
    simp only [dependencyCone_cons, List.length_cons, pow_succ']
    have hL : (L j).card ≤ r := hr L List.mem_cons_self j
    have hrest : ∀ L' ∈ rest, ∀ i : α, (L' i).card ≤ r :=
      fun L' hL' i ↦ hr L' (List.mem_cons_of_mem L hL') i
    calc
      ((L j).biUnion (dependencyCone rest)).card
          ≤ ∑ i ∈ L j, (dependencyCone rest i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ L j, r ^ rest.length := Finset.sum_le_sum fun i _ ↦ ih hrest i
      _ = (L j).card * r ^ rest.length := by simp
      _ ≤ r * r ^ rest.length := Nat.mul_le_mul_right (r ^ rest.length) hL

/-- If an output depends on `K` stage inputs (`K ≤ r ^ d`), `1 ≤ r`, and `r ^ 2 < K`, then at
least `3` sequential radix-`r` layers are required (`3 ≤ d`). -/
theorem three_le_layers_of_sq_lt_support {r d K : ℕ} (hr : 1 ≤ r)
    (hcone : K ≤ r ^ d) (hK : r ^ 2 < K) :
    3 ≤ d := by
  by_contra! hlt
  have hd2 : d ≤ 2 := by omega
  have hpow : r ^ d ≤ r ^ 2 := Nat.pow_le_pow_right hr hd2
  exact not_lt_of_ge (le_trans hcone hpow) hK

/-- If every layer in `layers` has radix at most `r` (`1 ≤ r`) and an output `j` depends on more
than `r ^ 2` inputs, then the stage requires at least `3` layers. -/
theorem three_le_length_of_sq_lt_card_dependencyCone {α : Type*} [DecidableEq α]
    {r : ℕ} {layers : List (α → Finset α)} (hr1 : 1 ≤ r)
    (hr : ∀ L ∈ layers, ∀ i : α, (L i).card ≤ r) {j : α}
    (hK : r ^ 2 < (dependencyCone layers j).card) :
    3 ≤ layers.length :=
  three_le_layers_of_sq_lt_support hr1 (card_dependencyCone_le_pow r layers hr j) hK

/-- Number of complex inputs ($32{,}768$) on which every output of the packed DFT of length
$L = 32{,}768$ depends. -/
def principalPackedDftSupport : ℕ := 32768

/-- Maximum number of nonzero complex inputs ($1{,}411$) on which every output of a length-2048
band inverse DFT depends in the principal layout. -/
def principalMaxBandIfftSupport : ℕ := 1411

/-- Both the packed DFT input support ($32{,}768$) and the length-2048 band inverse DFT nonzero
support ($1{,}411$) strictly exceed $32^2 = 1{,}024$. -/
theorem sq_32_lt_principalSupports :
    32 ^ 2 < principalPackedDftSupport ∧ 32 ^ 2 < principalMaxBandIfftSupport := by
  decide

/-- Under radix cap `32`, any stage whose output depends on all `32768` packed inputs
(`32768 ≤ 32^d`) requires at least `3` layers. -/
theorem three_le_packed_layers_of_radix32 {dPacked : ℕ}
    (hPacked : principalPackedDftSupport ≤ 32 ^ dPacked) :
    3 ≤ dPacked :=
  three_le_layers_of_sq_lt_support (by decide : 1 ≤ 32) hPacked sq_32_lt_principalSupports.1

/-- Under radix cap `32`, any stage whose output depends on all `1411` nonzero inputs of a
length-2048 band spectrum (`1411 ≤ 32^d`) requires at least `3` layers. -/
theorem three_le_band2048_layers_of_radix32 {dBand : ℕ}
    (hBand : principalMaxBandIfftSupport ≤ 32 ^ dBand) :
    3 ≤ dBand :=
  three_le_layers_of_sq_lt_support (by decide : 1 ≤ 32) hBand sq_32_lt_principalSupports.2

/-- Seven-layer arithmetic necessity under radix cap `32`: any three-stage decomposition retaining
the packed spectrum $Z$ (where an output depends on $32{,}768$ complex inputs), a separate router
stage ($d_{\mathrm{router}} \ge 1$), and the band spectra $u_\lambda$ (where a length-2048 band
inverse DFT output depends on $1{,}411$ nonzero inputs) has total depth at least $3 + 1 + 3 = 7$. -/
theorem seven_layers_necessary_of_radix32 {dPacked dRouter dBand : ℕ}
    (hPacked : principalPackedDftSupport ≤ 32 ^ dPacked)
    (hRouter : 1 ≤ dRouter)
    (hBand : principalMaxBandIfftSupport ≤ 32 ^ dBand) :
    7 ≤ dPacked + dRouter + dBand := by
  have hp : 3 ≤ dPacked := three_le_packed_layers_of_radix32 hPacked
  have hb : 3 ≤ dBand := three_le_band2048_layers_of_radix32 hBand
  omega

/-- Finite-set dependency-cone formulation of seven-layer necessity under radix cap `32`: if the
packed Fourier stage `packedLayers` and the band inverse Fourier stage `bandLayers` each use
blocks reading at most `32` complex inputs per layer, a packed output `jPacked` depends on at
least `32768` inputs, a length-2048 band output `jBand` depends on at least `1411` inputs, and the
router occupies `1 ≤ dRouter` layers, then the total layer count is at least `7`. -/
theorem seven_layers_necessary_of_dependencyCone_radix32
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (packedLayers : List (α → Finset α)) (dRouter : ℕ) (bandLayers : List (β → Finset β))
    (hPackedRadix : ∀ L ∈ packedLayers, ∀ i : α, (L i).card ≤ 32)
    (hBandRadix : ∀ L ∈ bandLayers, ∀ i : β, (L i).card ≤ 32)
    {jPacked : α}
    (hPackedSupp : principalPackedDftSupport ≤ (dependencyCone packedLayers jPacked).card)
    (hRouter : 1 ≤ dRouter)
    {jBand : β}
    (hBandSupp : principalMaxBandIfftSupport ≤ (dependencyCone bandLayers jBand).card) :
    7 ≤ packedLayers.length + dRouter + bandLayers.length := by
  have hPackedPow : principalPackedDftSupport ≤ 32 ^ packedLayers.length :=
    le_trans hPackedSupp (card_dependencyCone_le_pow 32 packedLayers hPackedRadix jPacked)
  have hBandPow : principalMaxBandIfftSupport ≤ 32 ^ bandLayers.length :=
    le_trans hBandSupp (card_dependencyCone_le_pow 32 bandLayers hBandRadix jBand)
  exact seven_layers_necessary_of_radix32 hPackedPow hRouter hBandPow

/-- Combined optimality of the 7-layer depth bound for the principal configuration under radix cap
`32`: the upper bound `factorisationDepthBound 32 32768 principalBandLen = 7` matches the 7-layer
dependency-cone lower bound. -/
theorem principalDepth_eq_seven_and_necessary {dPacked dRouter dBand : ℕ}
    (hPacked : principalPackedDftSupport ≤ 32 ^ dPacked)
    (hRouter : 1 ≤ dRouter)
    (hBand : principalMaxBandIfftSupport ≤ 32 ^ dBand) :
    factorisationDepthBound 32 32768 principalBandLen = 7 ∧
      factorisationDepthBound 32 32768 principalBandLen ≤ dPacked + dRouter + dBand := by
  refine ⟨principalFactorisationDepthBound_eq, ?_⟩
  rw [principalFactorisationDepthBound_eq]
  exact seven_layers_necessary_of_radix32 hPacked hRouter hBand

/-- Mixed-radix index recombination `(q, m, r) ↦ q * (b * c) + m * c + r` on
`Fin a × Fin b × Fin c → Fin (a * b * c)`. -/
private def mixCombine (a b c : ℕ) (q : Fin a) (m : Fin b) (r : Fin c) :
    Fin (a * b * c) :=
  ⟨q.1 * (b * c) + m.1 * c + r.1, by
    have h1 : m.1 * c + r.1 < b * c := by
      calc
        m.1 * c + r.1 < m.1 * c + c := Nat.add_lt_add_left r.2 _
        _ = (m.1 + 1) * c := by ring
        _ ≤ b * c := Nat.mul_le_mul_right c m.2
    calc
      q.1 * (b * c) + m.1 * c + r.1
          = q.1 * (b * c) + (m.1 * c + r.1) := Nat.add_assoc _ _ _
      _ < q.1 * (b * c) + b * c := Nat.add_lt_add_left h1 _
      _ = (q.1 + 1) * (b * c) := by ring
      _ ≤ a * (b * c) := Nat.mul_le_mul_right (b * c) q.2
      _ = a * b * c := (Nat.mul_assoc a b c).symm⟩

/-- Most-significant mixed-radix digit `i / (b * c) : Fin a` for `i : Fin (a * b * c)`. -/
private def mixDigit2 {a b c : ℕ} (i : Fin (a * b * c)) : Fin a :=
  ⟨i.1 / (b * c), Nat.div_lt_of_lt_mul (by
    calc
      i.1 < a * b * c := i.2
      _ = b * c * a := by ring)⟩

/-- Middle mixed-radix digit `(i % (b * c)) / c : Fin b` for `i : Fin (a * b * c)`. -/
private def mixDigit1 {a b c : ℕ} (i : Fin (a * b * c)) : Fin b :=
  ⟨(i.1 % (b * c)) / c, by
    have hbc : 0 < b * c := Nat.pos_of_ne_zero fun h ↦ by
      have hi : i.1 < 0 := by
        calc
          i.1 < a * b * c := i.2
          _ = a * (b * c) := Nat.mul_assoc a b c
          _ = a * 0 := by rw [h]
          _ = 0 := Nat.mul_zero a
      exact Nat.not_lt_zero _ hi
    exact Nat.div_lt_of_lt_mul (by
      calc
        i.1 % (b * c) < b * c := Nat.mod_lt _ hbc
        _ = c * b := Nat.mul_comm b c)⟩

/-- Least-significant mixed-radix digit `(i % (b * c)) % c : Fin c` for `i : Fin (a * b * c)`. -/
private def mixDigit0 {a b c : ℕ} (i : Fin (a * b * c)) : Fin c :=
  ⟨(i.1 % (b * c)) % c, by
    have hc : 0 < c := Nat.pos_of_ne_zero fun h ↦ by
      have hi : i.1 < 0 := by
        calc
          i.1 < a * b * c := i.2
          _ = a * b * 0 := by rw [h]
          _ = 0 := Nat.mul_zero (a * b)
      exact Nat.not_lt_zero _ hi
    exact Nat.mod_lt _ hc⟩

private theorem mixCombine_digits {a b c : ℕ} (i : Fin (a * b * c)) :
    mixCombine a b c (mixDigit2 i) (mixDigit1 i) (mixDigit0 i) = i := by
  ext
  simp only [mixCombine, mixDigit2, mixDigit1, mixDigit0]
  rw [Nat.add_assoc, Nat.div_add_mod', Nat.div_add_mod']

private theorem mixDigit2_mixCombine {a b c : ℕ} (q : Fin a) (m : Fin b) (r : Fin c) :
    mixDigit2 (mixCombine a b c q m r) = q := by
  ext
  have hbc : 0 < b * c := Nat.mul_pos (Nat.zero_lt_of_lt m.2) (Nat.zero_lt_of_lt r.2)
  have h1 : m.1 * c + r.1 < b * c := by
    calc
      m.1 * c + r.1 < m.1 * c + c := Nat.add_lt_add_left r.2 _
      _ = (m.1 + 1) * c := by ring
      _ ≤ b * c := Nat.mul_le_mul_right c m.2
  simp only [mixDigit2, mixCombine]
  rw [Nat.add_assoc, Nat.add_comm (q.1 * (b * c)), Nat.add_mul_div_right _ _ hbc,
    Nat.div_eq_of_lt h1, Nat.zero_add]

private theorem mixDigit1_mixCombine {a b c : ℕ} (q : Fin a) (m : Fin b) (r : Fin c) :
    mixDigit1 (mixCombine a b c q m r) = m := by
  ext
  have hc : 0 < c := Nat.zero_lt_of_lt r.2
  have h1 : m.1 * c + r.1 < b * c := by
    calc
      m.1 * c + r.1 < m.1 * c + c := Nat.add_lt_add_left r.2 _
      _ = (m.1 + 1) * c := by ring
      _ ≤ b * c := Nat.mul_le_mul_right c m.2
  simp only [mixDigit1, mixCombine]
  rw [Nat.add_assoc, Nat.add_comm (q.1 * (b * c)), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt h1, Nat.add_comm (m.1 * c), Nat.add_mul_div_right _ _ hc,
    Nat.div_eq_of_lt r.2, Nat.zero_add]

private theorem mixDigit0_mixCombine {a b c : ℕ} (q : Fin a) (m : Fin b) (r : Fin c) :
    mixDigit0 (mixCombine a b c q m r) = r := by
  ext
  have h1 : m.1 * c + r.1 < b * c := by
    calc
      m.1 * c + r.1 < m.1 * c + c := Nat.add_lt_add_left r.2 _
      _ = (m.1 + 1) * c := by ring
      _ ≤ b * c := Nat.mul_le_mul_right c m.2
  simp only [mixDigit0, mixCombine]
  rw [Nat.add_assoc, Nat.add_comm (q.1 * (b * c)), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt h1, Nat.add_comm (m.1 * c), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt r.2]

/-- Layer varying the most-significant `Fin a` digit of `Fin (a * b * c)` (fan-in `≤ a`). -/
private def mixLayer2 (a b c : ℕ) (i : Fin (a * b * c)) : Finset (Fin (a * b * c)) :=
  Finset.univ.image fun x : Fin a ↦ mixCombine a b c x (mixDigit1 i) (mixDigit0 i)

/-- Layer varying the middle `Fin b` digit of `Fin (a * b * c)` (fan-in `≤ b`). -/
private def mixLayer1 (a b c : ℕ) (i : Fin (a * b * c)) : Finset (Fin (a * b * c)) :=
  Finset.univ.image fun x : Fin b ↦ mixCombine a b c (mixDigit2 i) x (mixDigit0 i)

/-- Layer varying the least-significant `Fin c` digit of `Fin (a * b * c)` (fan-in `≤ c`). -/
private def mixLayer0 (a b c : ℕ) (i : Fin (a * b * c)) : Finset (Fin (a * b * c)) :=
  Finset.univ.image fun x : Fin c ↦ mixCombine a b c (mixDigit2 i) (mixDigit1 i) x

private theorem card_mixLayer2_le (a b c : ℕ) (i : Fin (a * b * c)) :
    (mixLayer2 a b c i).card ≤ a := by
  simpa [mixLayer2] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin a))))

private theorem card_mixLayer1_le (a b c : ℕ) (i : Fin (a * b * c)) :
    (mixLayer1 a b c i).card ≤ b := by
  simpa [mixLayer1] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin b))))

private theorem card_mixLayer0_le (a b c : ℕ) (i : Fin (a * b * c)) :
    (mixLayer0 a b c i).card ≤ c := by
  simpa [mixLayer0] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin c))))

/-- Three mixed-radix digit-mixing layers `[mixLayer2 a b c, mixLayer1 a b c, mixLayer0 a b c]`
connect any output `j : Fin (a * b * c)` to all `a * b * c` inputs. -/
private theorem card_dependencyCone_mixLayers (a b c : ℕ) (j : Fin (a * b * c)) :
    (dependencyCone [mixLayer2 a b c, mixLayer1 a b c, mixLayer0 a b c] j).card =
      a * b * c := by
  have huniv :
      dependencyCone [mixLayer2 a b c, mixLayer1 a b c, mixLayer0 a b c] j = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro k
    let y : Fin (a * b * c) := mixCombine a b c (mixDigit2 k) (mixDigit1 j) (mixDigit0 j)
    let z : Fin (a * b * c) := mixCombine a b c (mixDigit2 k) (mixDigit1 k) (mixDigit0 j)
    have hy : y ∈ mixLayer2 a b c j :=
      Finset.mem_image.mpr ⟨mixDigit2 k, Finset.mem_univ _, rfl⟩
    have hz : z ∈ mixLayer1 a b c y := by
      refine Finset.mem_image.mpr ⟨mixDigit1 k, Finset.mem_univ _, ?_⟩
      simp only [y, mixDigit2_mixCombine, mixDigit0_mixCombine]
      rfl
    have hk : k ∈ mixLayer0 a b c z := by
      refine Finset.mem_image.mpr ⟨mixDigit0 k, Finset.mem_univ _, ?_⟩
      simp only [z, mixDigit2_mixCombine, mixDigit1_mixCombine]
      exact mixCombine_digits k
    simp only [dependencyCone_cons, dependencyCone_nil, Finset.mem_biUnion,
      Finset.mem_singleton]
    exact ⟨y, hy, z, hz, k, hk, rfl⟩
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Unconditional, non-degenerate joint-hypothesis witness for
`seven_layers_necessary_of_dependencyCone_radix32`, constructed via mixed-radix digit-mixing
layers of shapes `[32, 32, 32]` on `Fin 32768` and `[32, 8, 8]` on `Fin 2048` together with a
1-layer router. -/
theorem seven_layers_necessary_of_dependencyCone_radix32_witness :
    ∃ (packedLayers : List (Fin 32768 → Finset (Fin 32768)))
      (dRouter : ℕ)
      (bandLayers : List (Fin 2048 → Finset (Fin 2048)))
      (jPacked : Fin 32768) (jBand : Fin 2048),
      (∀ L ∈ packedLayers, ∀ i, (L i).card ≤ 32) ∧
      (∀ L ∈ bandLayers, ∀ i, (L i).card ≤ 32) ∧
      principalPackedDftSupport ≤ (dependencyCone packedLayers jPacked).card ∧
      1 ≤ dRouter ∧
      principalMaxBandIfftSupport ≤ (dependencyCone bandLayers jBand).card ∧
      packedLayers.length = 3 ∧
      dRouter = 1 ∧
      bandLayers.length = 3 ∧
      7 ≤ packedLayers.length + dRouter + bandLayers.length := by
  let packedLayers : List (Fin 32768 → Finset (Fin 32768)) :=
    [mixLayer2 32 32 32, mixLayer1 32 32 32, mixLayer0 32 32 32]
  let bandLayers : List (Fin 2048 → Finset (Fin 2048)) :=
    [mixLayer2 32 8 8, mixLayer1 32 8 8, mixLayer0 32 8 8]
  have hPackedRadix : ∀ L ∈ packedLayers, ∀ i, (L i).card ≤ 32 := by
    intro L hL i
    simp only [packedLayers, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact card_mixLayer2_le 32 32 32 i
    · exact card_mixLayer1_le 32 32 32 i
    · exact card_mixLayer0_le 32 32 32 i
  have hBandRadix : ∀ L ∈ bandLayers, ∀ i, (L i).card ≤ 32 := by
    intro L hL i
    simp only [bandLayers, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact card_mixLayer2_le 32 8 8 i
    · exact (card_mixLayer1_le 32 8 8 i).trans (by decide)
    · exact (card_mixLayer0_le 32 8 8 i).trans (by decide)
  have hPackedSupp :
      principalPackedDftSupport ≤ (dependencyCone packedLayers 0).card := by
    rw [card_dependencyCone_mixLayers 32 32 32 0]
    decide
  have hBandSupp :
      principalMaxBandIfftSupport ≤ (dependencyCone bandLayers 0).card := by
    rw [card_dependencyCone_mixLayers 32 8 8 0]
    decide
  refine ⟨packedLayers, 1, bandLayers, 0, 0,
    hPackedRadix, hBandRadix, hPackedSupp, le_rfl, hBandSupp, rfl, rfl, rfl, ?_⟩
  exact seven_layers_necessary_of_dependencyCone_radix32
    packedLayers 1 bandLayers hPackedRadix hBandRadix hPackedSupp le_rfl hBandSupp

end Papers.arxiv_2609_29119
