module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Spin-Permutation Decomposition Dimensions

This module formalizes the spin-permutation dimension formulas of Section 8
of Andrew Lesniewski, *"Consistent histories and the ultrametric on infinite tensor products of
Hilbert spaces"* (`arXiv:2609.37375v1`).

## Main declarations

* `collectiveSpinDim`, `permutationMultiplicityDim`, `permutationMultiplicityDim_zero`,
  `permutationMultiplicityDim_of_pos`, `add_one_mul_permutationMultiplicityDim`,
  `permutationMultiplicityDim_eq_div_mul_choose`,
  `sum_collectiveSpinDim_mul_permutationMultiplicityDim`,
  `tendsto_permutationMultiplicityDim_asymptotic`: for $N$ spin-$1/2$ particles in the
  total-spin sector $S = (N - k) / 2$ with even $k = 2m$, the collective spin factor has
  dimension $\dim \mathcal{S} = 2S + 1 = N - 2m + 1$, the permutation multiplicity bath
  $\mathcal{P}$ has dimension $d_{\mathcal{P}}(N, 0) = 1$ and
  $$d_{\mathcal{P}} = \binom{N}{k/2} - \binom{N}{k/2 - 1}
    = \frac{N - k + 1}{N + 1} \binom{N + 1}{k / 2}
    \sim \frac{N^{k/2}}{(k/2)!} \quad (k / 2 \ge 1),$$
  and summing over all spin sectors recovers the full $N$-spin Hilbert space dimension
  $\sum_{m = 0}^{\lfloor N / 2 \rfloor} \dim \mathcal{S}_S \cdot \dim \mathcal{P}_S = 2^N$.

## Source correspondence

* Section 8, Equations `\eqref{eq:spin permutation-decomp}` and
  `\eqref{eq:P-dimension}`:
  `collectiveSpinDim`, `permutationMultiplicityDim`, `add_one_mul_permutationMultiplicityDim`,
  `permutationMultiplicityDim_eq_div_mul_choose`,
  `sum_collectiveSpinDim_mul_permutationMultiplicityDim`,
  `tendsto_permutationMultiplicityDim_asymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped BigOperators Topology

/-! ### Spin-Permutation Decomposition Dimensions -/

/-- Dimension $\dim \mathcal{S} = 2S + 1 = N - 2m + 1$ of the irreducible collective spin-$S$
representation of $\mathrm{SU}(2)$ for $N$ spin-$1/2$ particles in the sector $S = (N - k) / 2$
with even $k = 2m$. -/
def collectiveSpinDim (N m : ℕ) : ℕ :=
  N - 2 * m + 1

/-- Definitional unfolding of `collectiveSpinDim`. -/
theorem collectiveSpinDim_def (N m : ℕ) :
    collectiveSpinDim N m = N - 2 * m + 1 := rfl

/-- Dimension $d_{\mathcal{P}}(N, m)$ of the permutation multiplicity space $\mathcal{P}_S$ for
$N$ spin-$1/2$ particles in the total-spin sector $S = (N - k) / 2$ with even $k = 2m$: equal to
$1$ in the symmetric top-spin sector $m = 0$ ($S = N / 2$) and
$\binom{N}{m} - \binom{N}{m - 1}$ for $m \ge 1$. -/
def permutationMultiplicityDim (N m : ℕ) : ℕ :=
  if m = 0 then 1 else Nat.choose N m - Nat.choose N (m - 1)

/-- Definitional unfolding of `permutationMultiplicityDim`. -/
theorem permutationMultiplicityDim_def (N m : ℕ) :
    permutationMultiplicityDim N m =
      if m = 0 then 1 else Nat.choose N m - Nat.choose N (m - 1) := rfl

/-- In the totally symmetric maximal-spin sector $m = 0$ ($S = N / 2$), the permutation
multiplicity dimension is $1$. -/
@[simp]
theorem permutationMultiplicityDim_zero (N : ℕ) :
    permutationMultiplicityDim N 0 = 1 := rfl

/-- For $m \ge 1$, the permutation multiplicity dimension is
$\binom{N}{m} - \binom{N}{m - 1}$. -/
theorem permutationMultiplicityDim_of_pos {N m : ℕ} (hm : 1 ≤ m) :
    permutationMultiplicityDim N m = Nat.choose N m - Nat.choose N (m - 1) := by
  have hm0 : m ≠ 0 := by omega
  simp [permutationMultiplicityDim, hm0]

/-- For $1 \le m$ and $2m \le N$, $\binom{N}{m - 1} \le \binom{N}{m}$. -/
theorem choose_pred_le_choose {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m ≤ N) :
    Nat.choose N (m - 1) ≤ Nat.choose N m := by
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hlt : m - 1 < N / 2 := by omega
  simpa [hm_eq] using Nat.choose_le_succ_of_lt_half_left hlt

/-- Hook-length / ballot identity in $\mathbb{N}$ for the spin-permutation multiplicity dimension
across all spin sectors $0 \le m \le \lfloor N / 2 \rfloor$ ($2m \le N$):
$(N + 1) d_{\mathcal{P}}(N, m) = (N - 2m + 1) \binom{N + 1}{m}$. -/
theorem add_one_mul_permutationMultiplicityDim {N m : ℕ} (hN : 2 * m ≤ N) :
    (N + 1) * permutationMultiplicityDim N m =
      collectiveSpinDim N m * Nat.choose (N + 1) m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [collectiveSpinDim]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [permutationMultiplicityDim_of_pos hm, collectiveSpinDim_def]
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have h1 : (N + 1) * Nat.choose N m = (N + 1 - m) * Nat.choose (N + 1) m := by
      linarith [Nat.choose_mul_succ_eq N m]
    have h2 : (N + 1) * Nat.choose N (m - 1) = m * Nat.choose (N + 1) m := by
      have h := Nat.add_one_mul_choose_eq N (m - 1)
      rw [hm_eq] at h
      linarith
    rw [Nat.mul_sub_left_distrib, h1, h2, ← Nat.sub_mul]
    congr 1
    omega

/-- Hook-length / ballot formula for the permutation multiplicity dimension in $\mathbb{R}$:
for $2m \le N$,
$d_{\mathcal{P}}(N, m) = \frac{N - 2m + 1}{N + 1} \binom{N + 1}{m}$. -/
theorem permutationMultiplicityDim_eq_div_mul_choose {N m : ℕ} (hN : 2 * m ≤ N) :
    (permutationMultiplicityDim N m : ℝ) =
      ((collectiveSpinDim N m : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (Nat.choose (N + 1) m : ℝ) := by
  have hnat := congrArg (fun k : ℕ => (k : ℝ)) (add_one_mul_permutationMultiplicityDim hN)
  push_cast at hnat ⊢
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hN1]
  linarith

/-- Telescoping partial sum in $\mathbb{Z}$ for the spin-permutation sector dimensions up to
sector index $m$ ($2m \le N$). -/
private lemma sum_spinPerm_int {N m : ℕ} (hm : 2 * m ≤ N) :
    (∑ j ∈ Finset.range (m + 1),
        ((collectiveSpinDim N j * permutationMultiplicityDim N j : ℕ) : ℤ)) =
      ((N : ℤ) - 2 * (m : ℤ) + 1) * (Nat.choose N m : ℤ) +
        2 * ∑ j ∈ Finset.range m, (Nat.choose N j : ℤ) := by
  induction m with
  | zero =>
    simp [collectiveSpinDim]
  | succ m ih =>
    have hm_prev : 2 * m ≤ N := by omega
    rw [Finset.sum_range_succ, ih hm_prev, Finset.sum_range_succ]
    have hspin : ((collectiveSpinDim N (m + 1) : ℕ) : ℤ) =
        (N : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) + 1 := by
      rw [collectiveSpinDim_def]
      omega
    have hperm : ((permutationMultiplicityDim N (m + 1) : ℕ) : ℤ) =
        (Nat.choose N (m + 1) : ℤ) - (Nat.choose N m : ℤ) := by
      rw [permutationMultiplicityDim_of_pos (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
      exact Nat.cast_sub (choose_pred_le_choose (by omega : 1 ≤ m + 1) hm)
    rw [Nat.cast_mul, hspin, hperm]
    push_cast
    ring

/-- Binomial symmetry identity folding $\sum_{j = 0}^N \binom{N}{j} = 2^N$ onto the lower half
$0 \le j \le \lfloor N / 2 \rfloor$. -/
private lemma sum_choose_symm_half (N : ℕ) :
    (N - 2 * (N / 2) + 1) * Nat.choose N (N / 2) +
      2 * ∑ j ∈ Finset.range (N / 2), Nat.choose N j = 2 ^ N := by
  have htotal : ∑ j ∈ Finset.range (N + 1), Nat.choose N j = 2 ^ N := Nat.sum_range_choose N
  set K := N / 2
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · have hN_eq : N = 2 * K := by omega
    have hcoeff : N - 2 * K + 1 = 1 := by omega
    have hsplit : ∑ j ∈ Finset.range (N + 1), Nat.choose N j =
        (∑ j ∈ Finset.range K, Nat.choose N j) + Nat.choose N K +
          ∑ j ∈ Finset.Ico (K + 1) (N + 1), Nat.choose N j := by
      have hle : K + 1 ≤ N + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hle, Finset.sum_range_succ]
    have hbij : ∑ i ∈ Finset.range K, Nat.choose N i =
        ∑ j ∈ Finset.Ico (K + 1) (N + 1), Nat.choose N j := by
      refine Finset.sum_bij (fun i _ => N - i) (fun i hi => ?_)
        (fun i₁ hi₁ i₂ hi₂ heq => ?_) (fun j hj => ?_) (fun i hi => ?_)
      · rw [Finset.mem_range] at hi
        rw [Finset.mem_Ico]
        omega
      · rw [Finset.mem_range] at hi₁ hi₂
        omega
      · rw [Finset.mem_Ico] at hj
        refine ⟨N - j, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · omega
      · rw [Finset.mem_range] at hi
        exact (Nat.choose_symm (by omega : i ≤ N)).symm
    rw [hcoeff, one_mul, ← htotal, hsplit, ← hbij]
    ring
  · have hN_eq : N = 2 * K + 1 := by omega
    have hcoeff : N - 2 * K + 1 = 2 := by omega
    have hsplit : ∑ j ∈ Finset.range (N + 1), Nat.choose N j =
        (∑ j ∈ Finset.range (K + 1), Nat.choose N j) +
          ∑ j ∈ Finset.Ico (K + 1) (N + 1), Nat.choose N j := by
      have hle : K + 1 ≤ N + 1 := by omega
      exact (Finset.sum_range_add_sum_Ico _ hle).symm
    have hbij : ∑ i ∈ Finset.range (K + 1), Nat.choose N i =
        ∑ j ∈ Finset.Ico (K + 1) (N + 1), Nat.choose N j := by
      refine Finset.sum_bij (fun i _ => N - i) (fun i hi => ?_)
        (fun i₁ hi₁ i₂ hi₂ heq => ?_) (fun j hj => ?_) (fun i hi => ?_)
      · rw [Finset.mem_range] at hi
        rw [Finset.mem_Ico]
        omega
      · rw [Finset.mem_range] at hi₁ hi₂
        omega
      · rw [Finset.mem_Ico] at hj
        refine ⟨N - j, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · omega
      · rw [Finset.mem_range] at hi
        exact (Nat.choose_symm (by omega : i ≤ N)).symm
    rw [hcoeff, ← htotal, hsplit, ← hbij, Finset.sum_range_succ]
    ring

/-- **Spin-permutation Hilbert-space dimension identity**: summing
$(\dim \mathcal{S}_S)(\dim \mathcal{P}_S)$ over all
total-spin sectors $S = (N - 2m) / 2$ ($0 \le m \le \lfloor N / 2 \rfloor$) recovers
$\dim((\mathbb{C}^2)^{\otimes N}) = 2^N$. -/
theorem sum_collectiveSpinDim_mul_permutationMultiplicityDim (N : ℕ) :
    ∑ m ∈ Finset.range (N / 2 + 1),
      collectiveSpinDim N m * permutationMultiplicityDim N m = 2 ^ N := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum]
  have hle : 2 * (N / 2) ≤ N := by omega
  rw [sum_spinPerm_int hle]
  have hhalf := congrArg (fun k : ℕ => (k : ℤ)) (sum_choose_symm_half N)
  have hsub : ((N - 2 * (N / 2) + 1 : ℕ) : ℤ) = (N : ℤ) - 2 * ((N / 2 : ℕ) : ℤ) + 1 := by
    omega
  push_cast at hhalf ⊢
  rw [← hhalf]
  push_cast [Nat.cast_sub hle]
  ring

/-- For fixed $k \in \mathbb{N}$, the descending factorial satisfies
$N^{\underline{k}} / N^k \to 1$ as $N \to \infty$. -/
private lemma tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun N : ℕ => (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hfactor : Tendsto (fun N : ℕ => 1 - (k : ℝ) * ((N : ℝ))⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ => (k : ℝ) * ((N : ℝ))⁻¹) atTop (𝓝 ((k : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    have hprod : Tendsto (fun N : ℕ =>
        (1 - (k : ℝ) * ((N : ℝ))⁻¹) * ((Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k))
        atTop (𝓝 1) := by
      simpa using hfactor.mul ih
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hkN : k ≤ N := by omega
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkN, pow_succ']
    field_simp [hN_pos.ne']

/-- For fixed $k \in \mathbb{N}$, $\binom{N}{k} / (N^k / k!) \to 1$ as $N \to \infty$. -/
theorem tendsto_choose_div_pow_div_factorial (k : ℕ) :
    Tendsto (fun N : ℕ => (Nat.choose N k : ℝ) / ((N : ℝ) ^ k / (Nat.factorial k : ℝ)))
      atTop (𝓝 1) := by
  refine (tendsto_descFactorial_div_pow k).congr fun N => ?_
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp [hfac]

/-- Asymptotic scaling of the permutation multiplicity dimension:
for every fixed $m = k / 2 \ge 1$,
$$d_{\mathcal{P}}(N, m) = \binom{N}{m} - \binom{N}{m - 1} \sim \frac{N^m}{m!}
  \quad (N \to \infty),$$
i.e. $d_{\mathcal{P}}(N, m) / (N^m / m!) \to 1$ as $N \to \infty$. -/
theorem tendsto_permutationMultiplicityDim_asymptotic {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ =>
      (permutationMultiplicityDim N m : ℝ) / ((N : ℝ) ^ m / (Nat.factorial m : ℝ)))
      atTop (𝓝 1) := by
  have hmain := tendsto_choose_div_pow_div_factorial m
  have hsub_term : Tendsto (fun N : ℕ =>
      ((m : ℝ) * ((N : ℝ))⁻¹) *
        ((Nat.choose N (m - 1) : ℝ) / ((N : ℝ) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => (m : ℝ) * ((N : ℝ))⁻¹) atTop (𝓝 ((m : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have h1 := tendsto_choose_div_pow_div_factorial (m - 1)
    simpa using h0.mul h1
  have hdiff : Tendsto (fun N : ℕ =>
      (Nat.choose N m : ℝ) / ((N : ℝ) ^ m / (Nat.factorial m : ℝ)) -
        ((m : ℝ) * ((N : ℝ))⁻¹) *
          ((Nat.choose N (m - 1) : ℝ) / ((N : ℝ) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))))
      atTop (𝓝 1) := by
    simpa using hmain.sub hsub_term
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * m)] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hle : Nat.choose N (m - 1) ≤ Nat.choose N m := choose_pred_le_choose hm hN
  rw [permutationMultiplicityDim_of_pos hm, Nat.cast_sub hle, sub_div]
  congr 1
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hfac_nat : Nat.factorial m = m * Nat.factorial (m - 1) := by
    conv_lhs => rw [← hm_eq, Nat.factorial_succ]
    rw [hm_eq]
  have hfac_eq : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
    exact_mod_cast hfac_nat
  have hpow_eq : (N : ℝ) ^ m = (N : ℝ) * (N : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← hm_eq, pow_succ']
  have hfac_ne : (Nat.factorial (m - 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (m - 1)
  have hm_ne : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    exact_mod_cast this.ne'
  rw [hfac_eq, hpow_eq]
  field_simp [hN_pos.ne', hfac_ne, hm_ne]

end Papers.arxiv_2609_37375
