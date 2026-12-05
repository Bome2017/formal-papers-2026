module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, "Permutation polynomials from the trace functions", arXiv:2608.10776v1,
   https://arxiv.org/abs/2608.10776v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10776.Basic
public import Papers.arxiv_2608_10776.LowDegreeExtensions
public import Papers.arxiv_2608_10776.OddExtensions
public import Papers.arxiv_2608_10776.TraceCubicExtensions

/-!
# Compositional Inverses for Trace-Cubic Permutation Polynomials (Section 4)

This module formalizes Section 4 of Sartaj Ul Hasan, Ramandeep Kaur, and Hridesh Kumar,
*Permutation polynomials from the trace functions* (`arXiv:2608.10776`, lines 614–735),
determining the explicit compositional inverse of the permutation polynomials
$$f(X) = X + \gamma
  \mathrm{Tr}_{L/K}\!\left(c_1 X + c_2 X^2 + X^2 \mathrm{Tr}_{L/K}(X)\right)
  \in L[X]$$
over a finite field extension $L / K$ in characteristic $2$, together with intended-domain
non-vacuity witnesses on explicit finite field extensions.

## Main declarations

* `Papers.«arxiv-2608.10776».traceCubicPoly`: the polynomial
  $f(X) = X + \gamma \mathrm{Tr}_{L/K}(c_1 X + c_2 X^2 + X^2 \mathrm{Tr}_{L/K}(X))$.
* `Papers.«arxiv-2608.10776».traceCubicInversePoly`: the explicit inverse polynomial $g(X)$
  (`PPs_Trace.tex`, Proposition 4.1, lines 681–685).
* `Papers.«arxiv-2608.10776».lemma4_1`: composition identity for
  $\mathrm{Tr}_{L/K}((1+\gamma)X) \circ f(X)$ (`\label{L41}`).
* `Papers.«arxiv-2608.10776».lemma4_2`: composition identity
  $((c_1 + c_2^2)\mathrm{Tr}_{L/K}(X) + c_2^3) \circ f(X) \equiv
  (\mathrm{Tr}_{L/K}(X) + c_2)^3 \pmod{X^{|L|} - X}$ (`\label{L42}`).
* `Papers.«arxiv-2608.10776».lemma4_3`: invariance of the off-diagonal Frobenius sum
  $\sum_{1 \le i \neq j \le n-1} \gamma^{q^i} X^{q^j}$ under composition with $f(X)$
  (`\label{L43}`).
* `Papers.«arxiv-2608.10776».proposition4_1`: complete piecewise compositional inverse of $f(X)$
  (`f(X)` when $\mathrm{Tr}_{L/K}(\gamma) = 0$, and `traceCubicInversePoly` when
  $\mathrm{Tr}_{L/K}(\gamma)(c_1 + c_2^2) = 1$ and $m$ is odd) (`\label{P41}`).
* `Papers.«arxiv-2608.10776».nonvacuity_odd_degree_extension`: explicit intended-domain witnesses
  showing joint satisfiability of the non-trivial hypotheses across Sections 3 and 4.

## Source correspondence

* `PPs_Trace.tex`, Section 4:
  * Lemma 4.5 (`\label{L41}`, lines 620–633)
  * Lemma 4.6 (`\label{L42}`, lines 635–650)
  * Lemma 4.7 (`\label{L43}`, lines 651–667)
  * Proposition 4.8 (`\label{P41}`, lines 669–732)
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2608_10776

section Definitions

variable (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]

/-- The trace-cubic polynomial
$$f(X) = X + \gamma
  \mathrm{Tr}_{L/K}\!\left(c_1 X + c_2 X^2 + X^2 \mathrm{Tr}_{L/K}(X)\right)
  \in L[X]$$
from Theorem 3.6 and Section 4 of `arXiv:2608.10776`. -/
noncomputable def traceCubicPoly (c₁ c₂ : K) (γ : L) : L[X] :=
  X + C γ * relTracePoly K L
    (C (algebraMap K L c₁) * X + C (algebraMap K L c₂) * X ^ 2 + X ^ 2 * relTracePoly K L X)

/-- The explicit compositional inverse polynomial $g(X) \in L[X]$ for `traceCubicPoly`
when $\mathrm{Tr}_{L/K}(\gamma)(c_1 + c_2^2) = 1$ and $m$ is odd
(`PPs_Trace.tex`, Proposition 4.1, lines 681–685). -/
noncomputable def traceCubicInversePoly (c₁ c₂ : K) (γ : L) (t : ℕ) : L[X] :=
  let q := Nat.card K
  let n := Module.finrank K L
  let d := c₁ + c₂ ^ 2
  let U : L[X] := C (algebraMap K L d) * relTracePoly K L X + C (algebraMap K L (c₂ ^ 3))
  relTracePoly K L (C (1 + γ) * X) +
    C γ * U ^ t +
    C (γ * algebraMap K L c₂) +
    (∑ i ∈ Finset.Ico 1 n, ∑ j ∈ (Finset.Ico 1 n).erase i,
      C (γ ^ (q ^ i)) * X ^ (q ^ j)) +
    (∑ j ∈ Finset.Ico 1 n, C (algebraMap K L (d⁻¹ + 1)) * X ^ (q ^ j)) +
    C (algebraMap K L (d⁻¹ + 1) * (∑ j ∈ Finset.Ico 1 n, γ ^ (q ^ j)) +
      algebraMap K L ((d + 1) / d ^ 2)) *
      (C (algebraMap K L d) * U ^ t + U + C (algebraMap K L (c₁ * c₂)))

end Definitions

section Helpers

private lemma eq_of_add_eq_two_mul {R : Type*} [Ring R] [CharP R 2] {a b : R}
    (w : R) (h : a + b = 2 * w) : a = b := by
  rw [CharTwo.two_eq_zero, zero_mul] at h
  exact CharTwo.add_eq_zero.mp h

private lemma add_pow_natCard
    (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L] (a b : L) :
    (a + b) ^ Nat.card K = a ^ Nat.card K + b ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom K L) a b

private lemma add_pow_natCard_pow
    (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    (a b : L) (j : ℕ) :
    (a + b) ^ (Nat.card K ^ j) = a ^ (Nat.card K ^ j) + b ^ (Nat.card K ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, add_pow_natCard K L, ← pow_mul, ← pow_mul]

private lemma algebraMap_pow_natCard_pow
    (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    (c : K) (j : ℕ) :
    (algebraMap K L c) ^ (Nat.card K ^ j) = algebraMap K L c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, algebraMap_pow_natCard K L]

private lemma trace_pow_two_eq
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (y : L) :
    Algebra.trace K L (y ^ 2) = (Algebra.trace K L y) ^ 2 := by
  apply FaithfulSMul.algebraMap_injective K L
  rw [FiniteField.algebraMap_trace_eq_sum_pow K L (y ^ 2), map_pow,
    FiniteField.algebraMap_trace_eq_sum_pow K L y]
  have hterm : ∀ i : ℕ, (y ^ 2) ^ (Nat.card K ^ i) = (y ^ (Nat.card K ^ i)) ^ 2 := fun i ↦ by
    rw [← pow_mul, mul_comm 2, pow_mul]
  simp_rw [hterm]
  induction (Finset.range (Module.finrank K L)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two, ih]
    exact eq_of_add_eq_two_mul
      ((y ^ (Nat.card K ^ a)) ^ 2 +
        (y ^ (Nat.card K ^ a)) * ∑ x ∈ s, y ^ (Nat.card K ^ x) +
        (∑ x ∈ s, y ^ (Nat.card K ^ x)) ^ 2) (by ring)

private lemma trace_algebraMap_mul_left
    (K L : Type*) [Field K] [Field L] [Algebra K L] (c : K) (y : L) :
    Algebra.trace K L (algebraMap K L c * y) = c * Algebra.trace K L y := by
  have hsmul : algebraMap K L c * y = c • y := (Algebra.smul_def c y).symm
  rw [hsmul, map_smul, smul_eq_mul]

private lemma trace_algebraMap_mul_right
    (K L : Type*) [Field K] [Field L] [Algebra K L] (y : L) (c : K) :
    Algebra.trace K L (y * algebraMap K L c) = Algebra.trace K L y * c := by
  rw [mul_comm, trace_algebraMap_mul_left, mul_comm]

private lemma eval_traceCubicPoly_eq
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (c₁ c₂ : K) (γ x : L) :
    (traceCubicPoly K L c₁ c₂ γ).eval x =
      x + γ * algebraMap K L
        (c₁ * Algebra.trace K L x + c₂ * (Algebra.trace K L x) ^ 2 +
          (Algebra.trace K L x) ^ 3) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  unfold traceCubicPoly
  simp only [eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly, eval_pow]
  congr 3
  rw [map_add (Algebra.trace K L), map_add (Algebra.trace K L),
    trace_algebraMap_mul_left K L c₁, trace_algebraMap_mul_left K L c₂,
    trace_algebraMap_mul_right K L (x ^ 2), trace_pow_two_eq K L x]
  ring

private lemma pow_three_mul_eq_self_of_modEq
    (K : Type*) [Field K] [Finite K] {t : ℕ} (ht_pos : 0 < t)
    (ht : 3 * t ≡ 1 [MOD (Nat.card K - 1)]) (y : K) :
    (y ^ 3) ^ t = y := by
  rw [← pow_mul]
  by_cases hy0 : y = 0
  · subst hy0
    exact zero_pow (by positivity)
  · have hq_gt1 : 1 < Nat.card K := Finite.one_lt_card
    have hdvd : Nat.card K - 1 ∣ 3 * t - 1 := by
      have hmod : (3 * t) % (Nat.card K - 1) = 1 % (Nat.card K - 1) := ht
      rcases eq_or_ne (Nat.card K - 1) 1 with h1 | hne1
      · rw [h1]
        exact one_dvd _
      · have hlt : 1 < Nat.card K - 1 := by omega
        have h1mod : 1 % (Nat.card K - 1) = 1 := Nat.mod_eq_of_lt hlt
        rw [h1mod] at hmod
        have hdivmod := (Nat.div_add_mod (3 * t) (Nat.card K - 1)).symm
        exact ⟨3 * t / (Nat.card K - 1), by omega⟩
    rcases hdvd with ⟨k, hk⟩
    have hsplit : 3 * t = 1 + (Nat.card K - 1) * k := by omega
    let _ := Fintype.ofFinite K
    have hfermat : y ^ (Nat.card K - 1) = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one y hy0
    rw [hsplit, pow_add, pow_one, pow_mul, hfermat, one_pow, mul_one]

private lemma offDiag_frobenius_sum_eq_zero
    (K L : Type*) [Field K] [Field L] [Algebra K L] [CharP L 2]
    (γ : L) :
    ∑ i ∈ Finset.Ico 1 (Module.finrank K L),
      ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
        γ ^ (Nat.card K ^ i + Nat.card K ^ j) = 0 := by
  let S := Finset.Ico 1 (Module.finrank K L)
  have hrewrite :
      ∑ i ∈ S, ∑ j ∈ S.erase i, γ ^ (Nat.card K ^ i + Nat.card K ^ j) =
        ∑ p ∈ S ×ˢ S,
          if p.2 ≠ p.1 then γ ^ (Nat.card K ^ p.1 + Nat.card K ^ p.2) else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.filter_ne', Finset.sum_filter]
  rw [hrewrite]
  refine Finset.sum_involution (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · intro p _
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    split_ifs with h1 h2 h3
    · rw [add_comm (Nat.card K ^ p.2), CharTwo.add_self_eq_zero]
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · exact add_zero _
  · intro p _ hne hswap
    exfalso
    apply hne
    split_ifs with h1
    · exact absurd (congrArg Prod.fst hswap) h1
    · rfl
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Finset.mem_product.mpr ⟨h2, h1⟩
  · intro p _
    exact Prod.swap_swap p

end Helpers

section Section4Results

/-- Pointwise form of **Lemma 4.1 (`\label{L41}`)**: when $\mathrm{Tr}_{L/K}(\gamma)
(c_1 + c_2^2) = 1$ in characteristic $2$,
$$\mathrm{Tr}_{L/K}((1+\gamma) f(x)) = \mathrm{Tr}_{L/K}((1+\gamma) x) +
  \frac{c_1 + c_2^2 + 1}{(c_1 + c_2^2)^2} \cdot \frac{f(x) + x}{\gamma}$$
for every $x \in L$. -/
theorem lemma4_1_eval
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    {c₁ c₂ : K} {γ : L} (hcond : Algebra.trace K L γ * (c₁ + c₂ ^ 2) = 1) (x : L) :
    (relTracePoly K L (C (1 + γ) * X)).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) =
      (relTracePoly K L (C (1 + γ) * X)).eval x +
        algebraMap K L ((c₁ + c₂ ^ 2 + 1) / (c₁ + c₂ ^ 2) ^ 2) *
          (((traceCubicPoly K L c₁ c₂ γ).eval x + x) / γ) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  set d : K := c₁ + c₂ ^ 2
  have hd_ne : d ≠ 0 := right_ne_zero_of_mul_eq_one hcond
  have hTγ : Algebra.trace K L γ = d⁻¹ := eq_inv_of_mul_eq_one_left hcond
  have hγ_ne : γ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hTγ
    exact inv_ne_zero hd_ne hTγ.symm
  set u : K :=
    c₁ * Algebra.trace K L x + c₂ * (Algebra.trace K L x) ^ 2 + (Algebra.trace K L x) ^ 3
  have hfx : (traceCubicPoly K L c₁ c₂ γ).eval x = x + γ * algebraMap K L u :=
    eval_traceCubicPoly_eq K L c₁ c₂ γ x
  have hdiv : ((traceCubicPoly K L c₁ c₂ γ).eval x + x) / γ = algebraMap K L u := by
    rw [hfx]
    have hsum : x + γ * algebraMap K L u + x = γ * algebraMap K L u := by
      calc x + γ * algebraMap K L u + x
          = γ * algebraMap K L u + (x + x) := by ring
        _ = γ * algebraMap K L u := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [hsum, mul_div_cancel_left₀ _ hγ_ne]
  have htr_quad : Algebra.trace K L (γ + γ ^ 2) = (d + 1) / d ^ 2 := by
    rw [map_add, trace_pow_two_eq K L γ, hTγ]
    field_simp [hd_ne]
  have hprod : (1 + γ) * (x + γ * algebraMap K L u) =
      (1 + γ) * x + (γ + γ ^ 2) * algebraMap K L u := by
    ring
  simp only [eval_relTracePoly, eval_mul, eval_C, eval_X]
  rw [hdiv, hfx, hprod, map_add, trace_algebraMap_mul_right K L (γ + γ ^ 2) u, htr_quad,
    map_add (algebraMap K L), map_mul (algebraMap K L)]

/-- **Lemma 4.1 (`\label{L41}`)**: for $q = 2^m$ and $f(X) = X + \gamma \mathrm{Tr}_{L/K}
(c_1 X + c_2 X^2 + X^2 \mathrm{Tr}_{L/K}(X)) \in L[X]$ with
$\mathrm{Tr}_{L/K}(\gamma)(c_1 + c_2^2) = 1$,
$$\mathrm{Tr}_{L/K}((1+\gamma)X) \circ f(X) \equiv \mathrm{Tr}_{L/K}((1+\gamma)X) +
  \frac{c_1 + c_2^2 + 1}{(c_1 + c_2^2)^2}\left(\frac{f(X) + X}{\gamma}\right)
  \pmod{X^{|L|} - X}.$$ -/
theorem lemma4_1
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    {c₁ c₂ : K} {γ : L} (hcond : Algebra.trace K L γ * (c₁ + c₂ ^ 2) = 1) :
    let f := traceCubicPoly K L c₁ c₂ γ
    ((relTracePoly K L (C (1 + γ) * X)).comp f) %ₘ (X ^ Nat.card L - X) =
      (relTracePoly K L (C (1 + γ) * X) +
        C (algebraMap K L ((c₁ + c₂ ^ 2 + 1) / (c₁ + c₂ ^ 2) ^ 2)) *
          (C γ⁻¹ * (f + X))) %ₘ (X ^ Nat.card L - X) := by
  intro f
  let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, ← FiniteField.eval_eq_iff_modByMonic_eq]
  intro x
  have h := lemma4_1_eval K L hcond x
  simpa only [eval_comp, eval_add, eval_mul, eval_C, eval_X, div_eq_inv_mul] using h

/-- Pointwise form of **Lemma 4.2 (`\label{L42}`)**: when $\mathrm{Tr}_{L/K}(\gamma)
(c_1 + c_2^2) = 1$ in characteristic $2$,
$$(c_1 + c_2^2) \mathrm{Tr}_{L/K}(f(x)) + c_2^3 = (\mathrm{Tr}_{L/K}(x) + c_2)^3$$
for every $x \in L$. -/
theorem lemma4_2_eval
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    {c₁ c₂ : K} {γ : L} (hcond : Algebra.trace K L γ * (c₁ + c₂ ^ 2) = 1) (x : L) :
    (C (algebraMap K L (c₁ + c₂ ^ 2)) * relTracePoly K L X +
      C (algebraMap K L (c₂ ^ 3))).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) =
      ((relTracePoly K L X + C (algebraMap K L c₂)) ^ 3).eval x := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  set d : K := c₁ + c₂ ^ 2
  have hd_ne : d ≠ 0 := right_ne_zero_of_mul_eq_one hcond
  have hTγ : Algebra.trace K L γ = d⁻¹ := eq_inv_of_mul_eq_one_left hcond
  set Tx : K := Algebra.trace K L x
  set u : K := c₁ * Tx + c₂ * Tx ^ 2 + Tx ^ 3
  have hfx : (traceCubicPoly K L c₁ c₂ γ).eval x = x + γ * algebraMap K L u :=
    eval_traceCubicPoly_eq K L c₁ c₂ γ x
  have hTr_fx : Algebra.trace K L ((traceCubicPoly K L c₁ c₂ γ).eval x) = Tx + d⁻¹ * u := by
    rw [hfx, map_add, trace_algebraMap_mul_right K L γ u, hTγ]
  simp only [eval_add, eval_mul, eval_C, eval_relTracePoly, eval_X, eval_pow]
  rw [hTr_fx, ← map_mul, ← map_add, ← map_add, ← map_pow]
  congr 1
  have hdu : d * (Tx + d⁻¹ * u) + c₂ ^ 3 = d * Tx + u + c₂ ^ 3 := by
    calc d * (Tx + d⁻¹ * u) + c₂ ^ 3
        = d * Tx + (d * d⁻¹) * u + c₂ ^ 3 := by ring
      _ = d * Tx + u + c₂ ^ 3 := by rw [mul_inv_cancel₀ hd_ne, one_mul]
  rw [hdu]
  dsimp only [d, u]
  refine eq_of_add_eq_two_mul
    (c₁ * Tx + c₂ ^ 2 * Tx + c₂ * Tx ^ 2 + Tx ^ 3 + c₂ ^ 3 + Tx ^ 2 * c₂ + Tx * c₂ ^ 2) ?_
  ring

/-- **Lemma 4.2 (`\label{L42}`)**: when $\mathrm{Tr}_{L/K}(\gamma)(c_1 + c_2^2) = 1$ in
characteristic $2$,
$$\left((c_1 + c_2^2)\mathrm{Tr}_{L/K}(X) + c_2^3\right) \circ f(X) \equiv
  (\mathrm{Tr}_{L/K}(X) + c_2)^3 \pmod{X^{|L|} - X}.$$ -/
theorem lemma4_2
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    {c₁ c₂ : K} {γ : L} (hcond : Algebra.trace K L γ * (c₁ + c₂ ^ 2) = 1) :
    let f := traceCubicPoly K L c₁ c₂ γ
    ((C (algebraMap K L (c₁ + c₂ ^ 2)) * relTracePoly K L X +
      C (algebraMap K L (c₂ ^ 3))).comp f) %ₘ (X ^ Nat.card L - X) =
      ((relTracePoly K L X + C (algebraMap K L c₂)) ^ 3) %ₘ (X ^ Nat.card L - X) := by
  intro f
  let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, ← FiniteField.eval_eq_iff_modByMonic_eq]
  intro x
  rw [eval_comp]
  exact lemma4_2_eval K L hcond x

/-- Pointwise form of **Lemma 4.3 (`\label{L43}`)**: in characteristic $2$,
$$\sum_{i=1}^{n-1} \sum_{\substack{j=1 \\ j \neq i}}^{n-1} \gamma^{q^i} f(x)^{q^j} =
  \sum_{i=1}^{n-1} \sum_{\substack{j=1 \\ j \neq i}}^{n-1} \gamma^{q^i} x^{q^j}$$
for every $x \in L$. -/
theorem lemma4_3_eval
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (c₁ c₂ : K) (γ x : L) :
    (∑ i ∈ Finset.Ico 1 (Module.finrank K L),
      ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
        C (γ ^ (Nat.card K ^ i)) * X ^ (Nat.card K ^ j)).eval
      ((traceCubicPoly K L c₁ c₂ γ).eval x) =
      (∑ i ∈ Finset.Ico 1 (Module.finrank K L),
        ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
          C (γ ^ (Nat.card K ^ i)) * X ^ (Nat.card K ^ j)).eval x := by
  set u : K :=
    c₁ * Algebra.trace K L x + c₂ * (Algebra.trace K L x) ^ 2 + (Algebra.trace K L x) ^ 3
  have hfx : (traceCubicPoly K L c₁ c₂ γ).eval x = x + γ * algebraMap K L u :=
    eval_traceCubicPoly_eq K L c₁ c₂ γ x
  have hfrob : ∀ j : ℕ, ((x + γ * algebraMap K L u) ^ (Nat.card K ^ j)) =
      x ^ (Nat.card K ^ j) + γ ^ (Nat.card K ^ j) * algebraMap K L u := by
    intro j
    rw [add_pow_natCard_pow K L, mul_pow, algebraMap_pow_natCard_pow K L]
  have heval_sum : ∀ y : L,
      (∑ i ∈ Finset.Ico 1 (Module.finrank K L),
        ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
          C (γ ^ (Nat.card K ^ i)) * X ^ (Nat.card K ^ j)).eval y =
        ∑ i ∈ Finset.Ico 1 (Module.finrank K L),
          ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
            γ ^ (Nat.card K ^ i) * y ^ (Nat.card K ^ j) := by
    intro y
    change (Polynomial.evalRingHom y) _ = _
    simp only [map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
  rw [heval_sum _, heval_sum _, hfx]
  have hterm :
      ∀ i ∈ Finset.Ico 1 (Module.finrank K L),
        ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
          γ ^ (Nat.card K ^ i) * (x + γ * algebraMap K L u) ^ (Nat.card K ^ j) =
          (∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
            γ ^ (Nat.card K ^ i) * x ^ (Nat.card K ^ j)) +
          algebraMap K L u *
            ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
              γ ^ (Nat.card K ^ i + Nat.card K ^ j) := by
    intro i _
    have h1 :
        ∀ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
          γ ^ (Nat.card K ^ i) * (x + γ * algebraMap K L u) ^ (Nat.card K ^ j) =
            γ ^ (Nat.card K ^ i) * x ^ (Nat.card K ^ j) +
              algebraMap K L u * γ ^ (Nat.card K ^ i + Nat.card K ^ j) := by
      intro j _
      rw [hfrob j, pow_add]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    exact (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    offDiag_frobenius_sum_eq_zero K L, mul_zero, add_zero]

/-- **Lemma 4.3 (`\label{L43}`)**: for $q = 2^m$ and $f(X) = X + \gamma \mathrm{Tr}_{L/K}
(c_1 X + c_2 X^2 + X^2 \mathrm{Tr}_{L/K}(X)) \in L[X]$,
$$\left(\sum_{\substack{i=1 \\ i \neq j}}^{n-1} \sum_{j=1}^{n-1} \gamma^{q^i} X^{q^j}\right)
  \circ f(X) \equiv
  \sum_{\substack{i=1 \\ i \neq j}}^{n-1} \sum_{j=1}^{n-1} \gamma^{q^i} X^{q^j}
  \pmod{X^{|L|} - X}.$$ -/
theorem lemma4_3
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (c₁ c₂ : K) (γ : L) :
    let P : L[X] :=
      ∑ i ∈ Finset.Ico 1 (Module.finrank K L),
        ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
          C (γ ^ (Nat.card K ^ i)) * X ^ (Nat.card K ^ j)
    (P.comp (traceCubicPoly K L c₁ c₂ γ)) %ₘ (X ^ Nat.card L - X) =
      P %ₘ (X ^ Nat.card L - X) := by
  intro P
  let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, ← FiniteField.eval_eq_iff_modByMonic_eq]
  intro x
  rw [eval_comp]
  exact lemma4_3_eval K L c₁ c₂ γ x

/-- **Proposition 4.1 (`\label{P41}`)**: let $q = |K| = 2^m$ ($m \ge 1$) and
$f(X) = X + \gamma \mathrm{Tr}_{L/K}(c_1 X + c_2 X^2 + X^2 \mathrm{Tr}_{L/K}(X))
\in L[X]$ with $c_1, c_2 \in K$. Let $t \ge 1$ satisfy $3t \equiv 1 \pmod{2^m - 1}$. Then the
compositional inverse $f^{-1}(X)$ modulo $X^{|L|} - X$ is:
1. $f(X)$ when $\mathrm{Tr}_{L/K}(\gamma) = 0$;
2. `traceCubicInversePoly K L c₁ c₂ γ t` when
   $\mathrm{Tr}_{L/K}(\gamma)(c_1 + c_2^2) = 1$ and $m$ is odd. -/
theorem proposition4_1
    (K L : Type*) [Field K] [Finite K] [DecidableEq K] [Field L] [Finite L] [Algebra K L]
    [CharP L 2] {m : ℕ} (hq : Nat.card K = 2 ^ m) (c₁ c₂ : K) (γ : L) {t : ℕ} (ht_pos : 0 < t)
    (ht : 3 * t ≡ 1 [MOD (2 ^ m - 1)])
    (hperm : Algebra.trace K L γ = 0 ∨
      (Algebra.trace K L γ * (c₁ + c₂ ^ 2) = 1 ∧ Odd m)) :
    IsCompInverseMod L (traceCubicPoly K L c₁ c₂ γ)
      (if Algebra.trace K L γ = 0 then traceCubicPoly K L c₁ c₂ γ
        else traceCubicInversePoly K L c₁ c₂ γ t) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  by_cases hTγ0 : Algebra.trace K L γ = 0
  · simp only [hTγ0, ↓reduceIte]
    refine isCompInverseMod_of_left_inv L fun x ↦ ?_
    set u : K :=
      c₁ * Algebra.trace K L x + c₂ * (Algebra.trace K L x) ^ 2 + (Algebra.trace K L x) ^ 3
    have hfx : (traceCubicPoly K L c₁ c₂ γ).eval x = x + γ * algebraMap K L u :=
      eval_traceCubicPoly_eq K L c₁ c₂ γ x
    have htr_fx : Algebra.trace K L ((traceCubicPoly K L c₁ c₂ γ).eval x) =
        Algebra.trace K L x := by
      rw [hfx, map_add, trace_algebraMap_mul_right K L γ u, hTγ0, zero_mul, add_zero]
    have hffx : (traceCubicPoly K L c₁ c₂ γ).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) =
        (traceCubicPoly K L c₁ c₂ γ).eval x + γ * algebraMap K L u := by
      rw [eval_traceCubicPoly_eq K L c₁ c₂ γ, htr_fx]
    rw [hffx, hfx, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · simp only [hTγ0, ↓reduceIte]
    have hbranch := hperm.resolve_left hTγ0
    have hcond : Algebra.trace K L γ * (c₁ + c₂ ^ 2) = 1 := hbranch.1
    have ht_q : 3 * t ≡ 1 [MOD (Nat.card K - 1)] := by rwa [hq]
    set d : K := c₁ + c₂ ^ 2
    have hd_ne : d ≠ 0 := right_ne_zero_of_mul_eq_one hcond
    have hTγ : Algebra.trace K L γ = d⁻¹ := eq_inv_of_mul_eq_one_left hcond
    have hγ_ne : γ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hTγ
      exact inv_ne_zero hd_ne hTγ.symm
    refine isCompInverseMod_of_left_inv L fun x ↦ ?_
    set Tx : K := Algebra.trace K L x
    set u : K := c₁ * Tx + c₂ * Tx ^ 2 + Tx ^ 3
    have hfx : (traceCubicPoly K L c₁ c₂ γ).eval x = x + γ * algebraMap K L u :=
      eval_traceCubicPoly_eq K L c₁ c₂ γ x
    have hdiv : ((traceCubicPoly K L c₁ c₂ γ).eval x + x) / γ = algebraMap K L u := by
      rw [hfx]
      have hsum : x + γ * algebraMap K L u + x = γ * algebraMap K L u := by
        calc x + γ * algebraMap K L u + x
            = γ * algebraMap K L u + (x + x) := by ring
          _ = γ * algebraMap K L u := by rw [CharTwo.add_self_eq_zero, add_zero]
      rw [hsum, mul_div_cancel_left₀ _ hγ_ne]
    -- Evaluate A, B, C, D at f(x) following Equations (e410) of PPs_Trace.tex
    have hA :
        (relTracePoly K L (C (1 + γ) * X)).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) =
          algebraMap K L (Algebra.trace K L ((1 + γ) * x)) +
            algebraMap K L ((d + 1) / d ^ 2) * algebraMap K L u := by
      have h1 := lemma4_1_eval K L hcond x
      rw [hdiv] at h1
      simpa only [eval_relTracePoly, eval_mul, eval_C, eval_X] using h1
    set U : L[X] := C (algebraMap K L d) * relTracePoly K L X + C (algebraMap K L (c₂ ^ 3))
    have hU_fx : U.eval ((traceCubicPoly K L c₁ c₂ γ).eval x) =
        algebraMap K L ((Tx + c₂) ^ 3) := by
      have h2 := lemma4_2_eval K L hcond x
      simpa only [U, d, eval_pow, eval_add, eval_relTracePoly, eval_X, eval_C, ← map_add,
        ← map_pow] using h2
    have hUt_fx : (U ^ t).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) =
        algebraMap K L (Tx + c₂) := by
      rw [eval_pow, hU_fx, ← map_pow, pow_three_mul_eq_self_of_modEq K ht_pos ht_q]
    have hB :
        (C γ * U ^ t + C (γ * algebraMap K L c₂)).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) =
          γ * algebraMap K L Tx := by
      simp only [eval_add, eval_mul, eval_C]
      rw [hUt_fx, map_add, mul_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hC₁ :
        (∑ i ∈ Finset.Ico 1 (Module.finrank K L),
          ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
            C (γ ^ (Nat.card K ^ i)) * X ^ (Nat.card K ^ j)).eval
          ((traceCubicPoly K L c₁ c₂ γ).eval x) =
          ∑ i ∈ Finset.Ico 1 (Module.finrank K L),
            ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
              γ ^ (Nat.card K ^ i) * x ^ (Nat.card K ^ j) := by
      have h := lemma4_3_eval K L c₁ c₂ γ x
      have heval_x :
          (∑ i ∈ Finset.Ico 1 (Module.finrank K L),
            ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
              C (γ ^ (Nat.card K ^ i)) * X ^ (Nat.card K ^ j)).eval x =
            ∑ i ∈ Finset.Ico 1 (Module.finrank K L),
              ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
                γ ^ (Nat.card K ^ i) * x ^ (Nat.card K ^ j) := by
        change (Polynomial.evalRingHom x) _ = _
        simp only [map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
      rwa [heval_x] at h
    have hC₂ :
        (∑ j ∈ Finset.Ico 1 (Module.finrank K L),
          C (algebraMap K L (d⁻¹ + 1)) * X ^ (Nat.card K ^ j)).eval
          ((traceCubicPoly K L c₁ c₂ γ).eval x) =
          (∑ j ∈ Finset.Ico 1 (Module.finrank K L),
            algebraMap K L (d⁻¹ + 1) * x ^ (Nat.card K ^ j)) +
          algebraMap K L (d⁻¹ + 1) *
            (∑ j ∈ Finset.Ico 1 (Module.finrank K L), γ ^ (Nat.card K ^ j)) *
            algebraMap K L u := by
      have heval_s : ∀ y : L,
          (∑ j ∈ Finset.Ico 1 (Module.finrank K L),
            C (algebraMap K L (d⁻¹ + 1)) * X ^ (Nat.card K ^ j)).eval y =
            ∑ j ∈ Finset.Ico 1 (Module.finrank K L),
              algebraMap K L (d⁻¹ + 1) * y ^ (Nat.card K ^ j) := by
        intro y
        change (Polynomial.evalRingHom y) _ = _
        simp only [map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
      rw [heval_s ((traceCubicPoly K L c₁ c₂ γ).eval x), hfx]
      have hterm :
          ∀ j ∈ Finset.Ico 1 (Module.finrank K L),
            algebraMap K L (d⁻¹ + 1) * (x + γ * algebraMap K L u) ^ (Nat.card K ^ j) =
              algebraMap K L (d⁻¹ + 1) * x ^ (Nat.card K ^ j) +
                (algebraMap K L (d⁻¹ + 1) * γ ^ (Nat.card K ^ j)) * algebraMap K L u := by
        intro j _
        rw [add_pow_natCard_pow K L, mul_pow, algebraMap_pow_natCard_pow K L]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
    have hD_factor :
        (C (algebraMap K L d) * U ^ t + U + C (algebraMap K L (c₁ * c₂))).eval
          ((traceCubicPoly K L c₁ c₂ γ).eval x) = algebraMap K L u := by
      simp only [eval_add, eval_mul, eval_C]
      rw [hUt_fx, hU_fx, ← map_mul, ← map_add, ← map_add]
      congr 1
      dsimp only [d, u]
      refine eq_of_add_eq_two_mul
        (c₁ * c₂ + c₁ * Tx + c₂ * Tx ^ 2 * 2 + c₂ ^ 2 * Tx * 2 + c₂ ^ 3 + Tx ^ 3) ?_
      ring
    have hD :
        (C (algebraMap K L (d⁻¹ + 1) *
            (∑ j ∈ Finset.Ico 1 (Module.finrank K L), γ ^ (Nat.card K ^ j)) +
          algebraMap K L ((d + 1) / d ^ 2)) *
          (C (algebraMap K L d) * U ^ t + U + C (algebraMap K L (c₁ * c₂)))).eval
          ((traceCubicPoly K L c₁ c₂ γ).eval x) =
          (algebraMap K L (d⁻¹ + 1) *
            (∑ j ∈ Finset.Ico 1 (Module.finrank K L), γ ^ (Nat.card K ^ j)) +
            algebraMap K L ((d + 1) / d ^ 2)) * algebraMap K L u := by
      rw [eval_mul, eval_C, hD_factor]
    -- Unfold traceCubicInversePoly and assemble A + B + C + D
    have hg_eval :
        (traceCubicInversePoly K L c₁ c₂ γ t).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) =
          algebraMap K L (Algebra.trace K L ((1 + γ) * x)) +
            γ * algebraMap K L Tx +
            (∑ i ∈ Finset.Ico 1 (Module.finrank K L),
              ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
                γ ^ (Nat.card K ^ i) * x ^ (Nat.card K ^ j)) +
            ∑ j ∈ Finset.Ico 1 (Module.finrank K L),
              algebraMap K L (d⁻¹ + 1) * x ^ (Nat.card K ^ j) := by
      have hdecomp :
          (traceCubicInversePoly K L c₁ c₂ γ t).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) =
            (relTracePoly K L (C (1 + γ) * X)).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) +
            (C γ * U ^ t + C (γ * algebraMap K L c₂)).eval ((traceCubicPoly K L c₁ c₂ γ).eval x) +
            (∑ i ∈ Finset.Ico 1 (Module.finrank K L),
              ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
                C (γ ^ (Nat.card K ^ i)) * X ^ (Nat.card K ^ j)).eval
              ((traceCubicPoly K L c₁ c₂ γ).eval x) +
            (∑ j ∈ Finset.Ico 1 (Module.finrank K L),
              C (algebraMap K L (d⁻¹ + 1)) * X ^ (Nat.card K ^ j)).eval
              ((traceCubicPoly K L c₁ c₂ γ).eval x) +
            (C (algebraMap K L (d⁻¹ + 1) *
              (∑ j ∈ Finset.Ico 1 (Module.finrank K L), γ ^ (Nat.card K ^ j)) +
              algebraMap K L ((d + 1) / d ^ 2)) *
              (C (algebraMap K L d) * U ^ t + U + C (algebraMap K L (c₁ * c₂)))).eval
              ((traceCubicPoly K L c₁ c₂ γ).eval x) := by
        dsimp only [U, d]
        unfold traceCubicInversePoly
        simp only [eval_add]
        ring
      rw [hdecomp, hA, hB, hC₁, hC₂, hD]
      set W₁ := algebraMap K L ((d + 1) / d ^ 2) * algebraMap K L u
      set W₂ := algebraMap K L (d⁻¹ + 1) *
        (∑ j ∈ Finset.Ico 1 (Module.finrank K L), γ ^ (Nat.card K ^ j)) * algebraMap K L u
      have hW_split :
          (algebraMap K L (d⁻¹ + 1) *
            (∑ j ∈ Finset.Ico 1 (Module.finrank K L), γ ^ (Nat.card K ^ j)) +
            algebraMap K L ((d + 1) / d ^ 2)) * algebraMap K L u = W₂ + W₁ :=
        add_mul _ _ _
      rw [hW_split]
      set R := algebraMap K L (Algebra.trace K L ((1 + γ) * x)) +
        γ * algebraMap K L Tx +
        (∑ i ∈ Finset.Ico 1 (Module.finrank K L),
          ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
            γ ^ (Nat.card K ^ i) * x ^ (Nat.card K ^ j)) +
        ∑ j ∈ Finset.Ico 1 (Module.finrank K L),
          algebraMap K L (d⁻¹ + 1) * x ^ (Nat.card K ^ j)
      have hcancel : R + W₁ + W₂ + (W₂ + W₁) = R := by
        calc R + W₁ + W₂ + (W₂ + W₁)
            = R + (W₁ + W₁) + (W₂ + W₂) := by ring
          _ = R := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
      calc algebraMap K L (Algebra.trace K L ((1 + γ) * x)) + W₁ +
            γ * algebraMap K L Tx +
            (∑ i ∈ Finset.Ico 1 (Module.finrank K L),
              ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
                γ ^ (Nat.card K ^ i) * x ^ (Nat.card K ^ j)) +
            ((∑ j ∈ Finset.Ico 1 (Module.finrank K L),
              algebraMap K L (d⁻¹ + 1) * x ^ (Nat.card K ^ j)) + W₂) +
            (W₂ + W₁)
          = R + W₁ + W₂ + (W₂ + W₁) := by dsimp only [R]; ring
        _ = R := hcancel
    rw [hg_eval]
    -- Expand Frobenius sums from j = 0 to n - 1 and telescope using Tr(γ) = d⁻¹
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := K) (M := L)).ne'
    have hsum_split : ∀ g : ℕ → L,
        ∑ j ∈ Finset.range (Module.finrank K L), g j =
          g 0 + ∑ j ∈ Finset.Ico 1 (Module.finrank K L), g j := by
      intro g
      rw [hr, Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico]
        omega
      · intro _ _ _ _ h
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    have hTγ_sum :
        γ + ∑ j ∈ Finset.Ico 1 (Module.finrank K L), γ ^ (Nat.card K ^ j) =
          algebraMap K L d⁻¹ := by
      have h := FiniteField.algebraMap_trace_eq_sum_pow K L γ
      rw [hTγ, hsum_split] at h
      simpa using h.symm
    have htr1γ :
        algebraMap K L (Algebra.trace K L ((1 + γ) * x)) =
          (1 + γ) * x +
            ∑ j ∈ Finset.Ico 1 (Module.finrank K L),
              (1 + γ ^ (Nat.card K ^ j)) * x ^ (Nat.card K ^ j) := by
      rw [FiniteField.algebraMap_trace_eq_sum_pow K L ((1 + γ) * x), hsum_split]
      simp only [pow_zero, pow_one]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, add_pow_natCard_pow K L, one_pow]
    have htr_x :
        γ * algebraMap K L Tx =
          γ * x + ∑ j ∈ Finset.Ico 1 (Module.finrank K L), γ * x ^ (Nat.card K ^ j) := by
      dsimp only [Tx]
      rw [FiniteField.algebraMap_trace_eq_sum_pow K L x, hsum_split, mul_add, Finset.mul_sum]
      simp only [pow_zero, pow_one]
    rw [htr1γ, htr_x]
    have hswap_off :
        ∑ i ∈ Finset.Ico 1 (Module.finrank K L),
          ∑ j ∈ (Finset.Ico 1 (Module.finrank K L)).erase i,
            γ ^ (Nat.card K ^ i) * x ^ (Nat.card K ^ j) =
          ∑ j ∈ Finset.Ico 1 (Module.finrank K L),
            (∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j,
              γ ^ (Nat.card K ^ i)) * x ^ (Nat.card K ^ j) := by
      let S := Finset.Ico 1 (Module.finrank K L)
      have hL :
          ∑ i ∈ S, ∑ j ∈ S.erase i, γ ^ (Nat.card K ^ i) * x ^ (Nat.card K ^ j) =
            ∑ p ∈ S ×ˢ S,
              if p.2 ≠ p.1 then γ ^ (Nat.card K ^ p.1) * x ^ (Nat.card K ^ p.2) else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.filter_ne', Finset.sum_filter]
      have hR :
          ∑ j ∈ S, (∑ i ∈ S.erase j, γ ^ (Nat.card K ^ i)) * x ^ (Nat.card K ^ j) =
            ∑ p ∈ S ×ˢ S,
              if p.2 ≠ p.1 then γ ^ (Nat.card K ^ p.2) * x ^ (Nat.card K ^ p.1) else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.filter_ne', Finset.sum_filter]
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_product.mpr ⟨h2, h1⟩
      · intro _ _ _ _ h
        exact Prod.swap_injective h
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact ⟨p.swap, Finset.mem_product.mpr ⟨h2, h1⟩, Prod.swap_swap p⟩
      · intro p _
        dsimp only [Prod.fst_swap, Prod.snd_swap]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h3.symm h1
        · rfl
    rw [hswap_off]
    have hcoeff_j :
        ∀ j ∈ Finset.Ico 1 (Module.finrank K L),
          (1 + γ ^ (Nat.card K ^ j)) * x ^ (Nat.card K ^ j) +
            γ * x ^ (Nat.card K ^ j) +
            (∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j,
              γ ^ (Nat.card K ^ i)) * x ^ (Nat.card K ^ j) +
            algebraMap K L (d⁻¹ + 1) * x ^ (Nat.card K ^ j) = 0 := by
      intro j hj
      have herase :
          γ ^ (Nat.card K ^ j) +
            ∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j, γ ^ (Nat.card K ^ i) =
            ∑ i ∈ Finset.Ico 1 (Module.finrank K L), γ ^ (Nat.card K ^ i) :=
        Finset.add_sum_erase (Finset.Ico 1 (Module.finrank K L))
          (fun i ↦ γ ^ (Nat.card K ^ i)) hj
      have hsum_coeff :
          (1 + γ ^ (Nat.card K ^ j)) + γ +
            (∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j, γ ^ (Nat.card K ^ i)) +
            algebraMap K L (d⁻¹ + 1) = 0 := by
        rw [map_add, map_one]
        calc (1 + γ ^ (Nat.card K ^ j)) + γ +
              (∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j, γ ^ (Nat.card K ^ i)) +
              (algebraMap K L d⁻¹ + 1)
            = (γ + (γ ^ (Nat.card K ^ j) +
                ∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j, γ ^ (Nat.card K ^ i))) +
                algebraMap K L d⁻¹ + (1 + 1) := by ring
          _ = (γ + ∑ i ∈ Finset.Ico 1 (Module.finrank K L), γ ^ (Nat.card K ^ i)) +
                algebraMap K L d⁻¹ + (1 + 1) := by rw [herase]
          _ = (algebraMap K L d⁻¹ + algebraMap K L d⁻¹) + (1 + 1) := by rw [hTγ_sum]
          _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
      calc (1 + γ ^ (Nat.card K ^ j)) * x ^ (Nat.card K ^ j) +
            γ * x ^ (Nat.card K ^ j) +
            (∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j,
              γ ^ (Nat.card K ^ i)) * x ^ (Nat.card K ^ j) +
            algebraMap K L (d⁻¹ + 1) * x ^ (Nat.card K ^ j)
          = ((1 + γ ^ (Nat.card K ^ j)) + γ +
              (∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j, γ ^ (Nat.card K ^ i)) +
              algebraMap K L (d⁻¹ + 1)) * x ^ (Nat.card K ^ j) := by ring
        _ = 0 * x ^ (Nat.card K ^ j) := by rw [hsum_coeff]
        _ = 0 := zero_mul _
    calc (1 + γ) * x +
          (∑ j ∈ Finset.Ico 1 (Module.finrank K L),
            (1 + γ ^ (Nat.card K ^ j)) * x ^ (Nat.card K ^ j)) +
          (γ * x + ∑ j ∈ Finset.Ico 1 (Module.finrank K L), γ * x ^ (Nat.card K ^ j)) +
          (∑ j ∈ Finset.Ico 1 (Module.finrank K L),
            (∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j,
              γ ^ (Nat.card K ^ i)) * x ^ (Nat.card K ^ j)) +
          ∑ j ∈ Finset.Ico 1 (Module.finrank K L),
            algebraMap K L (d⁻¹ + 1) * x ^ (Nat.card K ^ j)
        = (x + (γ * x + γ * x)) +
            ∑ j ∈ Finset.Ico 1 (Module.finrank K L),
              ((1 + γ ^ (Nat.card K ^ j)) * x ^ (Nat.card K ^ j) +
                γ * x ^ (Nat.card K ^ j) +
                (∑ i ∈ (Finset.Ico 1 (Module.finrank K L)).erase j,
                  γ ^ (Nat.card K ^ i)) * x ^ (Nat.card K ^ j) +
                algebraMap K L (d⁻¹ + 1) * x ^ (Nat.card K ^ j)) := by
          simp only [Finset.sum_add_distrib]
          ring
      _ = x := by
          rw [Finset.sum_eq_zero hcoeff_j, add_zero, CharTwo.add_self_eq_zero, add_zero]

end Section4Results

section NonVacuity

/-- Intended-domain non-vacuity witness for cubic and odd-degree extensions in Sections 3 and 4:
for any cubic extension $L / K$ in characteristic $2$ with $q = |K| = 2^m$ and $m > 1$ odd
(such as $\mathbb{F}_{512} / \mathbb{F}_8$), there exist non-trivial elements
$\gamma_0, \gamma_1 \in L \setminus K$ with $\mathrm{Tr}_{L/K}(\gamma_0) = 0$ and
$\mathrm{Tr}_{L/K}(\gamma_1) = 1$, jointly inhabiting `theorem3_1`, `theorem3_4`,
`theorem3_5`, `theorem3_6`, and `proposition4_1`. -/
theorem nonvacuity_cubic_extension
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 3)
    {m : ℕ} (hm : 1 < m) (hq : Nat.card K = 2 ^ m) (hodd_m : Odd m)
    {t : ℕ} (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD (2 ^ m - 1)]) :
    ∃ (γ₀ γ₁ : L) (c : K),
      γ₀ ∉ Set.range (algebraMap K L) ∧
      γ₁ ∉ Set.range (algebraMap K L) ∧
      c ≠ 0 ∧ c ≠ 1 ∧
      (X + C (algebraMap K L c) * relTracePoly K L (X ^ 2 + X ^ (Nat.card K + 1))).IsPermutation ∧
      (X + C (algebraMap K L c) *
        relTracePoly K L (X ^ ((Nat.card K + Nat.card K ^ 2) / 2))).IsPermutation ∧
      (X + C (algebraMap K L c) *
        relTracePoly K L (X ^ 3 + X ^ (Nat.card K + 2))).IsPermutation ∧
      (traceCubicPoly K L 1 0 γ₀).IsPermutation ∧
      (traceCubicPoly K L 1 0 γ₁).IsPermutation ∧
      IsCompInverseMod L (traceCubicPoly K L 1 0 γ₁)
        (traceCubicInversePoly K L 1 0 γ₁ t) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  have hodd_n : Odd (Module.finrank K L) := ⟨1, by omega⟩
  have hex_α : ∃ α : L, α ∉ Set.range (algebraMap K L) := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective (algebraMap K L) := fun y ↦ hall y
    let _ := Fintype.ofFinite K
    let _ := Fintype.ofFinite L
    have hle : Fintype.card L ≤ Fintype.card K := Fintype.card_le_of_surjective _ hsurj
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := K) (V := L), hdeg] at hle
    have hq_gt1 : 1 < Nat.card K := by
      rw [hq]
      exact Nat.one_lt_pow (by omega) (by omega)
    have hstrict : Nat.card K ^ 1 < Nat.card K ^ 3 :=
      Nat.pow_lt_pow_right hq_gt1 (by omega)
    rw [pow_one] at hstrict
    omega
  obtain ⟨α, hα⟩ := hex_α
  set γ₀ : L := α + α ^ Nat.card K
  have hTr0 : Algebra.trace K L γ₀ = 0 := by
    dsimp only [γ₀]
    rw [map_add, trace_pow_natCard K L α, CharTwo.add_self_eq_zero]
  have hγ₀_not_mem : γ₀ ∉ Set.range (algebraMap K L) := by
    intro hmem
    have hq_eq : γ₀ ^ Nat.card K = γ₀ :=
      (mem_range_algebraMap_iff_pow_natCard_eq K L).mp hmem
    have hα_q2 : α ^ (Nat.card K ^ 2) = α := by
      have h1 : (α + α ^ Nat.card K) ^ Nat.card K = α + α ^ Nat.card K := hq_eq
      rw [add_pow_natCard K L, ← pow_mul, ← sq] at h1
      calc α ^ (Nat.card K ^ 2)
          = (α ^ Nat.card K + α ^ (Nat.card K ^ 2)) + α ^ Nat.card K := by
            rw [add_comm (α ^ Nat.card K), add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = (α + α ^ Nat.card K) + α ^ Nat.card K := by rw [h1]
        _ = α := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hα_q3 : α ^ (Nat.card K ^ 3) = α ^ Nat.card K := by
      calc α ^ (Nat.card K ^ 3)
          = (α ^ (Nat.card K ^ 2)) ^ Nat.card K := pow_mul α (Nat.card K ^ 2) (Nat.card K)
        _ = α ^ Nat.card K := by rw [hα_q2]
    let _ := Fintype.ofFinite L
    have hfin : α ^ (Nat.card K ^ 3) = α := by
      rw [← hdeg, ← Module.natCard_eq_pow_finrank (K := K) (V := L), Nat.card_eq_fintype_card]
      exact FiniteField.pow_card α
    rw [hfin] at hα_q3
    exact hα ((mem_range_algebraMap_iff_pow_natCard_eq K L).mpr hα_q3.symm)
  set γ₁ : L := γ₀ + 1
  have hTr1 : Algebra.trace K L γ₁ = 1 := by
    dsimp only [γ₁]
    rw [map_add, hTr0, zero_add, ← map_one (algebraMap K L), trace_algebraMap_eq, hdeg]
    calc 3 • (1 : K) = (1 + 2) • (1 : K) := rfl
      _ = 1 • (1 : K) + 2 • (1 : K) := add_nsmul (1 : K) 1 2
      _ = 1 := by rw [one_nsmul, two_nsmul, CharTwo.add_self_eq_zero, add_zero]
  have hγ₁_not_mem : γ₁ ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    refine hγ₀_not_mem ⟨c + 1, ?_⟩
    rw [map_add, map_one, hc]
    dsimp only [γ₁]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let _ := Fintype.ofFinite K
  let _ := Classical.decEq K
  have hK_gt2 : 2 < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, hq]
    exact lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hm)
  obtain ⟨c, hc0, hc1⟩ : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
    have hlt : ({(0 : K), (1 : K)} : Finset K).card < (Finset.univ : Finset K).card :=
      lt_of_le_of_lt Finset.card_le_two hK_gt2
    obtain ⟨c, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨c, hnot.1, hnot.2⟩
  have hcond1 : Algebra.trace K L γ₁ * ((1 : K) + (0 : K) ^ 2) = 1 := by
    rw [hTr1]
    ring
  have hne1 : Algebra.trace K L γ₁ ≠ 0 := by
    rw [hTr1]
    exact one_ne_zero
  have hp41 := proposition4_1 K L hq 1 0 γ₁ ht_pos ht (Or.inr ⟨hcond1, hodd_m⟩)
  simp only [hne1, ↓reduceIte] at hp41
  refine ⟨γ₀, γ₁, c, hγ₀_not_mem, hγ₁_not_mem, hc0, hc1, ?_, ?_, ?_, ?_, ?_, hp41⟩
  · exact (theorem3_1 K L hdeg (algebraMap K L c)).mpr ⟨c, rfl⟩
  · exact (theorem3_4 K L hodd_n (algebraMap K L c)).mpr ⟨⟨c, rfl⟩, fun h ↦
      hc1 ((FaithfulSMul.algebraMap_injective K L) (h.trans (map_one _).symm))⟩
  · exact (theorem3_5 K L hm hq (algebraMap K L c)).mpr ⟨c, rfl⟩
  · exact (theorem3_6 K L hq 1 0 γ₀).mpr (Or.inl hTr0)
  · exact (theorem3_6 K L hq 1 0 γ₁).mpr (Or.inr ⟨hcond1, hodd_m⟩)

end NonVacuity

end Papers.arxiv_2608_10776
