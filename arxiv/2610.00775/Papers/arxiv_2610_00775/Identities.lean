module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi and Madjid Mirzavaziri,
   "Riordan Arrays and Shifted Hankel Determinants of OEIS A005773", arXiv:2610.00775 (v1,
   2026-09-30), https://arxiv.org/abs/2610.00775. Original paper copyright (c) 2026 Daniel Yaqubi
   and Madjid Mirzavaziri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Sym.Card
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2610_00775.GeneratingFunctions

import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Algebraic, Combinatorial, Multiset, and Asymptotic Identities for OEIS A005773

Real-analytic quadratic functional equations, Motzkin-weighted composition expansions, forward and
inverse binomial transforms, Catalan power-series substitutions and alternating sums, base-$3$
digit-sum and trinomial coefficient representations, $n$-multiset enumerations on $[n]$, and
Gaussian asymptotics for the shifted perfect lattice sequence $a_n$ (OEIS A005773) and Motzkin
prefixes $\mathcal{MP}_n$ in Section 3 of Yaqubi and Mirzavaziri (`arXiv:2610.00775v1`).

## Main declarations

- **Quadratic and Motzkin-convolution complements**: `perfectLatticeRealGenFun_sq_sub_eq`,
  `perfectLatticeRealGenFun_sq_eq`, `tsum_perfectLatticeCount_sq_sub_eq`,
  `perfectLatticeCount_eq_sum_motzkin_mul_of_pos`.
- **Motzkin-weighted compositions**: `perfectLatticeCount_eq_sum_composition`.
- **Binomial and inverse-binomial transforms**: `motzkinPrefixCount_eq_coeff_one_add_X_mul`,
  `motzkinPrefixCount_eq_coeff_one_add_X_mul_self`, `motzkinPrefixCount_eq_sum_choose_half`,
  `perfectLatticeCount_succ_eq_sum_choose_half`, `sum_choose_mul_motzkinPrefixCount`,
  `perfectLatticeCount_succ_eq_sum_alt_choose`.
- **Catalan generating-series and alternating-sum identities**:
  `perfectLatticeSeries_eq_one_add_catalanSeries_subst`,
  `perfectLatticeCount_succ_eq_sum_catalan`, `perfectLatticeCount_eq_sum_catalan_of_pos`.
- **Base-$3$ digit sums and trinomial binomial sums**: `perfectLatticeCount_eq_coeff_trinomial`,
  `card_baseThreeTuple_eq_perfectLatticeCount`, `card_Ico_digits_three_eq_perfectLatticeCount`,
  `perfectLatticeCount_eq_sum_choose_sub`, `perfectLatticeCount_eq_sum_choose_sub_succ`.
- **Multiset models on `Sym (Fin n) n`**: `card_sym_nonconsecutive_eq_perfectLatticeCount`,
  `card_sym_no_singleton_below_top_eq_perfectLatticeCount`.
- **Asymptotic equivalence and ratio limit**: `tendsto_perfectLatticeCount_succ_div`,
  `tendsto_perfectLatticeCount_div_asymptotic`, `isEquivalent_perfectLatticeCount`.

## Source correspondence

Source:
`Generating_functions_for_I_m_n_,_D_m_n,k_,_and_D_n_n,n_.tex`
(`arXiv:2610.00775v1`, Section 3 `\label{sec:further-connections}`, lines 861–959):
- Proposition 3.1: `perfectLatticeRealGenFun_sq_sub_eq`,
  `perfectLatticeRealGenFun_sq_eq`, `tsum_perfectLatticeCount_sq_sub_eq` (with formal and
  coefficient forms in `GeneratingFunctions.lean`).
- Proposition 3.2:
  `perfectLatticeCount_eq_sum_motzkin_mul_of_pos` (with formal generating-series forms in
  `GeneratingFunctions.lean`).
- Proposition 3.3:
  `perfectLatticeCount_eq_sum_composition`.
- Proposition 3.4:
  `motzkinPrefixCount_eq_sum_choose_half`, `perfectLatticeCount_succ_eq_sum_choose_half`.
- Proposition 3.5:
  `sum_choose_mul_motzkinPrefixCount`, `perfectLatticeCount_succ_eq_sum_alt_choose`.
- Proposition 3.6:
  `perfectLatticeSeries_eq_one_add_catalanSeries_subst`,
  `perfectLatticeCount_succ_eq_sum_catalan`, `perfectLatticeCount_eq_sum_catalan_of_pos`.
- Proposition 3.7:
  `perfectLatticeCount_eq_coeff_trinomial`, `card_baseThreeTuple_eq_perfectLatticeCount`,
  `card_Ico_digits_three_eq_perfectLatticeCount`, `perfectLatticeCount_eq_sum_choose_sub`.
- Proposition 3.13:
  `card_sym_nonconsecutive_eq_perfectLatticeCount`,
  `card_sym_no_singleton_below_top_eq_perfectLatticeCount`.
- Proposition 3.14:
  `tendsto_perfectLatticeCount_succ_div`, `tendsto_perfectLatticeCount_div_asymptotic`,
  `isEquivalent_perfectLatticeCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_00775

open Asymptotics Combinatorics Filter Finset PowerSeries
open scoped PowerSeries Topology

/-! ### Real quadratic equation and positive-index Motzkin convolution -/

/-- **Real-analytic quadratic equation for $A(x)$** on $(-1, 1 / 3)$:
$A(x)^2 - A(x) = \frac{x}{1 - 3x}$. -/
theorem perfectLatticeRealGenFun_sq_sub_eq {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (1 / 3)) :
    perfectLatticeRealGenFun x ^ 2 - perfectLatticeRealGenFun x = x / (1 - 3 * x) := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - 3 * x := by linarith [hx.2]
  have hpos : 0 ≤ (1 + x) / (1 - 3 * x) := (div_pos h1 h2).le
  rw [perfectLatticeRealGenFun_def]
  set r := Real.sqrt ((1 + x) / (1 - 3 * x))
  have hr2 : r ^ 2 = (1 + x) / (1 - 3 * x) := Real.sq_sqrt hpos
  calc
    ((1 + r) / 2) ^ 2 - (1 + r) / 2 = (r ^ 2 - 1) / 4 := by ring
    _ = ((1 + x) / (1 - 3 * x) - 1) / 4 := by rw [hr2]
    _ = x / (1 - 3 * x) :=
      (div_eq_div_iff (by norm_num) h2.ne').mpr (by rw [sub_mul, div_mul_cancel₀ _ h2.ne']; ring)

/-- Additive form $A(x)^2 = A(x) + \frac{x}{1 - 3x}$ for `perfectLatticeRealGenFun` on
$(-1, 1 / 3)$. -/
theorem perfectLatticeRealGenFun_sq_eq {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (1 / 3)) :
    perfectLatticeRealGenFun x ^ 2 = perfectLatticeRealGenFun x + x / (1 - 3 * x) := by
  linarith [perfectLatticeRealGenFun_sq_sub_eq hx]

/-- Convergent power-series form of the quadratic identity
$\left(\sum_{n=0}^{\infty} a_n x^n\right)^2 - \sum_{n=0}^{\infty} a_n x^n = \frac{x}{1 - 3x}$
for $|x| < 1 / 3$. -/
theorem tsum_perfectLatticeCount_sq_sub_eq {x : ℝ} (hx : |x| < 1 / 3) :
    (∑' n : ℕ, (perfectLatticeCount n : ℝ) * x ^ n) ^ 2 -
        (∑' n : ℕ, (perfectLatticeCount n : ℝ) * x ^ n) =
      x / (1 - 3 * x) := by
  rw [tsum_perfectLatticeCount hx, ← perfectLatticeRealGenFun_def]
  exact perfectLatticeRealGenFun_sq_sub_eq ⟨by linarith [(abs_lt.mp hx).1], (abs_lt.mp hx).2⟩

/-- Positive-index Motzkin convolution $a_n = \sum_{k=0}^{n - 1} M_k\, a_{n - 1 - k}$ for
$n \ge 1$. -/
theorem perfectLatticeCount_eq_sum_motzkin_mul_of_pos {n : ℕ} (hn : 1 ≤ n) :
    perfectLatticeCount n =
      ∑ k ∈ Finset.range n, Nat.motzkin k * perfectLatticeCount (n - 1 - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using perfectLatticeCount_succ_eq_sum_motzkin_mul m

/-! ### Motzkin-weighted integer compositions -/

private def consComposition {m k : ℕ} (hk : k ≤ m) (c : Composition (m - k)) :
    Composition (m + 1) where
  blocks := (k + 1) :: c.blocks
  blocks_pos {x} hx := by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.succ_pos k
    · exact c.blocks_pos hmem
  blocks_sum := by
    rw [List.sum_cons, c.blocks_sum]; omega

private lemma consComposition_blocks {m k : ℕ} (hk : k ≤ m) (c : Composition (m - k)) :
    (consComposition hk c).blocks = (k + 1) :: c.blocks := rfl

private lemma prod_motzkin_consComposition {m k : ℕ} (hk : k ≤ m) (c : Composition (m - k)) :
    (∏ i : Fin (consComposition hk c).length,
        Nat.motzkin ((consComposition hk c).blocksFun i - 1)) =
      Nat.motzkin k * ∏ i : Fin c.length, Nat.motzkin (c.blocksFun i - 1) := by
  change (∏ i : Fin (c.length + 1),
      Nat.motzkin (((k + 1) :: c.blocks).get i - 1)) = _
  rw [Fin.prod_univ_succ]
  rfl

private def headPartSubOne {m : ℕ} (c : Composition (m + 1)) : ℕ :=
  c.blocksFun ⟨0, c.length_pos_of_pos m.succ_pos⟩ - 1

private lemma headPartSubOne_mem_range {m : ℕ} (c : Composition (m + 1)) :
    headPartSubOne c ∈ Finset.range (m + 1) := by
  rw [Finset.mem_range]
  have hle := c.blocksFun_le ⟨0, c.length_pos_of_pos m.succ_pos⟩
  have hge := c.one_le_blocksFun ⟨0, c.length_pos_of_pos m.succ_pos⟩
  unfold headPartSubOne; omega

private lemma headPartSubOne_consComposition {m k : ℕ} (hk : k ≤ m) (c : Composition (m - k)) :
    headPartSubOne (consComposition hk c) = k := by
  unfold headPartSubOne Composition.blocksFun consComposition
  simp

/-- **Motzkin-weighted composition expansion:** for every $n \in \mathbb{N}$,
$a_n = \sum_{\lambda \models n} \prod_{i=1}^{\ell(\lambda)} M_{\lambda_i - 1}$, with the unique
empty composition yielding $a_0 = 1$. -/
theorem perfectLatticeCount_eq_sum_composition (n : ℕ) :
    perfectLatticeCount n =
      ∑ c : Composition n, ∏ i : Fin c.length, Nat.motzkin (c.blocksFun i - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      let c₀ : Composition 0 :=
        { blocks := [], blocks_pos := by simp, blocks_sum := rfl }
      have huniv : (Finset.univ : Finset (Composition 0)) = {c₀} := by
        ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext1; exact c.blocks_eq_nil.mpr rfl
      rw [huniv, Finset.sum_singleton]
      simp [c₀]
    | succ m =>
      rw [perfectLatticeCount_succ_eq_sum_motzkin_mul,
        ← Finset.sum_fiberwise_of_maps_to (g := headPartSubOne)
          (t := Finset.range (m + 1)) (fun c _ ↦ headPartSubOne_mem_range c)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ih (m - k) (by omega), Finset.mul_sum]
      refine Finset.sum_bij (fun c' _ ↦ consComposition hkm c')
        (fun c' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          headPartSubOne_consComposition hkm c'⟩)
        (fun c₁ _ c₂ _ h ↦ by
          apply Composition.ext
          have hb := congrArg Composition.blocks h
          simpa [consComposition_blocks] using hb)
        (fun c hc ↦ ?_)
        (fun c' _ ↦ (prod_motzkin_consComposition hkm c').symm)
      obtain ⟨_, hhead⟩ := Finset.mem_filter.mp hc
      have hne : c.blocks ≠ [] := by
        intro hnil; exact Nat.succ_ne_zero m (c.blocks_eq_nil.mp hnil)
      rcases hblk : c.blocks with _ | ⟨b, rest⟩
      · exact absurd hblk hne
      · have hb_pos : 1 ≤ b := c.blocks_pos (by simp [hblk])
        have hb_eq : b - 1 = k := by
          unfold headPartSubOne Composition.blocksFun at hhead
          simpa [hblk] using hhead
        have hb_val : b = k + 1 := by omega
        have hsum_c := c.blocks_sum
        rw [hblk, List.sum_cons, hb_val] at hsum_c
        let c' : Composition (m - k) :=
          { blocks := rest
            blocks_pos := fun hx ↦ c.blocks_pos (by simp [hblk, hx])
            blocks_sum := by omega }
        refine ⟨c', Finset.mem_univ _, ?_⟩
        apply Composition.ext
        simp [consComposition_blocks, c', hblk, hb_val]

/-! ### Polynomial trinomial kernel and Propositions 3.4 & 3.5 -/

private lemma coeff_trinomial_palindromic (m k : ℕ) (hk : k ≤ 2 * m) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ m).coeff (2 * m - k) =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ m).coeff k := by
  rw [Nat.coeff_one_add_X_add_X_sq_pow, Nat.coeff_one_add_X_add_X_sq_pow]
  let flip (w : Fin m → Fin 3) : Fin m → Fin 3 := fun i ↦ ⟨2 - (w i : ℕ), by omega⟩
  have hflip_inv : ∀ w : Fin m → Fin 3, flip (flip w) = w := fun w ↦ by
    ext i; dsimp [flip]; have := (w i).isLt; omega
  have hflip_sum : ∀ w : Fin m → Fin 3, ∑ i : Fin m, (flip w i : ℕ) + ∑ i : Fin m, (w i : ℕ) =
      2 * m := fun w ↦ by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin m, (flip w i : ℕ) + (w i : ℕ) = 2 := fun i ↦ by
      dsimp [flip]; have := (w i).isLt; omega
    simp [hpt, mul_comm]
  refine Finset.card_bij (fun w _ ↦ flip w)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have := hflip_sum w; omega)
    (fun w₁ _ w₂ _ h ↦ by simpa [hflip_inv] using congrArg flip h)
    (fun v hv ↦ ⟨flip v, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have := hflip_sum v; omega, hflip_inv v⟩)

/-- Trinomial polynomial representation of Motzkin prefixes at degree $m + 1$:
$\mathcal{MP}_m = [X^{m+1}](1 + X)(1 + X + X^2)^m$. -/
theorem motzkinPrefixCount_eq_coeff_one_add_X_mul (m : ℕ) :
    motzkinPrefixCount m =
      (((1 + Polynomial.X) *
        (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ m)).coeff (m + 1) := by
  let P : Polynomial ℕ := 1 + Polynomial.X + Polynomial.X ^ 2
  have h2 := two_mul_motzkinPrefixCount m
  rw [Nat.centralTrinomial_def, Nat.centralTrinomial_def] at h2
  change 2 * motzkinPrefixCount m = (P ^ m).coeff m + (P ^ (m + 1)).coeff (m + 1) at h2
  have hmul1 : ((1 + Polynomial.X) * P ^ m).coeff (m + 1) =
      (P ^ m).coeff (m + 1) + (P ^ m).coeff m := by
    rw [add_mul, one_mul, Polynomial.coeff_add, mul_comm Polynomial.X, Polynomial.coeff_mul_X]
  cases m with
  | zero =>
    have hc0 : motzkinPrefixCount 0 = 1 := motzkinPrefixCount_zero
    rw [hc0, pow_zero, mul_one]; simp [Polynomial.coeff_one]
  | succ r =>
    have hP_succ : (P ^ (r + 1 + 1)).coeff (r + 1 + 1) =
        (P ^ (r + 1)).coeff (r + 1 + 1) + (P ^ (r + 1)).coeff (r + 1) +
          (P ^ (r + 1)).coeff r := by
      have hexp : P ^ (r + 1 + 1) =
          P ^ (r + 1) + P ^ (r + 1) * Polynomial.X + P ^ (r + 1) * Polynomial.X ^ 2 := by
        rw [pow_succ]; dsimp [P]; ring
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_X_pow']
      simp
    have hpal : (P ^ (r + 1)).coeff r = (P ^ (r + 1)).coeff (r + 1 + 1) := by
      have h := coeff_trinomial_palindromic (r + 1) (r + 1 + 1) (by omega)
      rwa [show 2 * (r + 1) - (r + 1 + 1) = r by omega] at h
    change motzkinPrefixCount (r + 1) = ((1 + Polynomial.X) * P ^ (r + 1)).coeff (r + 1 + 1)
    rw [hmul1]; omega

/-- Palindromic trinomial polynomial representation of Motzkin prefixes at degree $m$:
$\mathcal{MP}_m = [X^m](1 + X)(1 + X + X^2)^m$. -/
theorem motzkinPrefixCount_eq_coeff_one_add_X_mul_self (m : ℕ) :
    motzkinPrefixCount m =
      (((1 + Polynomial.X) *
        (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ m)).coeff m := by
  rw [motzkinPrefixCount_eq_coeff_one_add_X_mul]
  let P : Polynomial ℕ := 1 + Polynomial.X + Polynomial.X ^ 2
  change ((1 + Polynomial.X) * P ^ m).coeff (m + 1) = ((1 + Polynomial.X) * P ^ m).coeff m
  cases m with
  | zero =>
    rw [pow_zero, mul_one]; simp [Polynomial.coeff_one]
  | succ r =>
    have h1 : ((1 + Polynomial.X) * P ^ (r + 1)).coeff (r + 1 + 1) =
        (P ^ (r + 1)).coeff (r + 1 + 1) + (P ^ (r + 1)).coeff (r + 1) := by
      rw [add_mul, one_mul, Polynomial.coeff_add, mul_comm Polynomial.X, Polynomial.coeff_mul_X]
    have h2 : ((1 + Polynomial.X) * P ^ (r + 1)).coeff (r + 1) =
        (P ^ (r + 1)).coeff (r + 1) + (P ^ (r + 1)).coeff r := by
      rw [add_mul, one_mul, Polynomial.coeff_add, mul_comm Polynomial.X, Polynomial.coeff_mul_X]
    have hpal : (P ^ (r + 1)).coeff r = (P ^ (r + 1)).coeff (r + 1 + 1) := by
      have h := coeff_trinomial_palindromic (r + 1) (r + 1 + 1) (by omega)
      rwa [show 2 * (r + 1) - (r + 1 + 1) = r by omega] at h
    rw [h1, h2, hpal, add_comm]

private lemma sum_range_two_mul (f : ℕ → ℕ) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), f k = ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma two_mul_choose_odd_half (j : ℕ) :
    2 * (2 * j + 1).choose j = (2 * j + 2).choose (j + 1) := by
  have h1 := Nat.choose_succ_succ (2 * j + 1) j
  simp only [Nat.succ_eq_add_one] at h1
  rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega] at h1
  have h2 : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
    simpa [show 2 * j + 1 - (j + 1) = j by omega] using
      (Nat.choose_symm (hk := show j + 1 ≤ 2 * j + 1 by omega)).symm
  omega

/-- **Binomial transform of central binomial coefficients (OEIS A001405):**
$\mathcal{MP}_n = \sum_{k=0}^n \binom{n}{k} \binom{k}{\lfloor k / 2 \rfloor}$ for all
$n \in \mathbb{N}$. -/
theorem motzkinPrefixCount_eq_sum_choose_half (n : ℕ) :
    motzkinPrefixCount n = ∑ k ∈ Finset.range (n + 1), n.choose k * k.choose (k / 2) := by
  let M := n + 1
  have hext_lhs : ∑ k ∈ Finset.range (n + 1), n.choose k * k.choose (k / 2) =
      ∑ k ∈ Finset.range (2 * M), n.choose k * k.choose (k / 2) :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ by
      rw [Finset.mem_range] at hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have hC0 : Nat.centralTrinomial n =
      ∑ j ∈ Finset.range M, n.choose (2 * j) * (2 * j).choose j := by
    rw [Nat.centralTrinomial_eq_sum_choose]
    exact Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ by
      rw [Finset.mem_range] at hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have hC1 : Nat.centralTrinomial (n + 1) =
      ∑ j ∈ Finset.range (M + 1), (n + 1).choose (2 * j) * (2 * j).choose j := by
    rw [Nat.centralTrinomial_eq_sum_choose]
    exact Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ by
      rw [Finset.mem_range] at hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have h2S : 2 * ∑ k ∈ Finset.range (n + 1), n.choose k * k.choose (k / 2) =
      Nat.centralTrinomial n + Nat.centralTrinomial (n + 1) := by
    rw [hext_lhs, sum_range_two_mul, Finset.mul_sum, hC0, hC1]
    have hterm : ∀ j,
        2 * (n.choose (2 * j) * (2 * j).choose (2 * j / 2) +
          n.choose (2 * j + 1) * (2 * j + 1).choose ((2 * j + 1) / 2)) =
        n.choose (2 * j) * (2 * j).choose j +
          (n.choose (2 * j) * (2 * j).choose j +
            n.choose (2 * j + 1) * (2 * j + 2).choose (j + 1)) := fun j ↦ by
      rw [show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
      linear_combination n.choose (2 * j + 1) * two_mul_choose_odd_half j
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [add_assoc]; congr 1
    have hlast : n.choose (2 * M) * (2 * M).choose M = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    have hshift0 : ∑ j ∈ Finset.range M, n.choose (2 * j) * (2 * j).choose j =
        1 + ∑ j ∈ Finset.range M, n.choose (2 * (j + 1)) * (2 * (j + 1)).choose (j + 1) := by
      have h0 := Finset.sum_range_succ' (fun j ↦ n.choose (2 * j) * (2 * j).choose j) M
      have h1 := Finset.sum_range_succ (fun j ↦ n.choose (2 * j) * (2 * j).choose j) M
      rw [hlast, add_zero] at h1
      rw [← h1, h0, mul_zero, Nat.choose_zero_right, Nat.choose_zero_right, mul_one, add_comm]
    have hshift1 : ∑ j ∈ Finset.range (M + 1), (n + 1).choose (2 * j) * (2 * j).choose j =
        1 + ∑ j ∈ Finset.range M,
          (n + 1).choose (2 * (j + 1)) * (2 * (j + 1)).choose (j + 1) := by
      rw [Finset.sum_range_succ' (fun j ↦ (n + 1).choose (2 * j) * (2 * j).choose j) M,
        mul_zero, Nat.choose_zero_right, Nat.choose_zero_right, mul_one, add_comm]
    rw [hshift0, show n + (1 + 1) = M + 1 from rfl, hshift1, add_assoc]; congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, Nat.choose_succ_succ n (2 * j + 1),
      Nat.succ_eq_add_one, add_mul, add_comm]
  have h2M := two_mul_motzkinPrefixCount n
  omega

/-- Shifted central-binomial transform $a_{n + 1} = \sum_{k=0}^n \binom{n}{k}
\binom{k}{\lfloor k / 2 \rfloor}$ for OEIS A005773. -/
theorem perfectLatticeCount_succ_eq_sum_choose_half (n : ℕ) :
    perfectLatticeCount (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * k.choose (k / 2) := by
  rw [perfectLatticeCount_succ, motzkinPrefixCount_eq_sum_choose_half]

/-- Forward binomial transform identity $\sum_{j=0}^k \binom{k}{j} \mathcal{MP}_j =
\binom{2k + 1}{k + 1}$ connecting Motzkin prefixes with OEIS A001700. -/
theorem sum_choose_mul_motzkinPrefixCount (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), k.choose j * motzkinPrefixCount j =
      (2 * k + 1).choose (k + 1) := by
  let P : Polynomial ℕ := 1 + Polynomial.X + Polynomial.X ^ 2
  have hpoly : (1 + Polynomial.X : Polynomial ℕ) ^ (2 * k + 1) =
      ∑ j ∈ Finset.range (k + 1),
        ((1 + Polynomial.X) * P ^ j) * Polynomial.X ^ (k - j) * Polynomial.C (k.choose j) := by
    have hP_add : P + Polynomial.X = (1 + Polynomial.X) ^ 2 := by dsimp [P]; ring
    calc
      (1 + Polynomial.X : Polynomial ℕ) ^ (2 * k + 1)
          = (1 + Polynomial.X) * ((1 + Polynomial.X) ^ 2) ^ k := by
            rw [← pow_mul, ← pow_succ']
      _ = (1 + Polynomial.X) * (P + Polynomial.X) ^ k := by rw [hP_add]
      _ = (1 + Polynomial.X) * ∑ j ∈ Finset.range (k + 1),
            P ^ j * Polynomial.X ^ (k - j) * Polynomial.C (k.choose j) := by
            rw [add_pow]; simp
      _ = ∑ j ∈ Finset.range (k + 1),
            ((1 + Polynomial.X) * P ^ j) * Polynomial.X ^ (k - j) *
              Polynomial.C (k.choose j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcoeff := congrArg (fun q : Polynomial ℕ ↦ q.coeff (k + 1)) hpoly
  rw [Polynomial.coeff_one_add_X_pow, Nat.cast_id, Polynomial.finsetSum_coeff] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
  simp only [show k - j ≤ k + 1 by omega, ↓reduceIte, show k + 1 - (k - j) = j + 1 by omega]
  rw [motzkinPrefixCount_eq_coeff_one_add_X_mul j, mul_comm]

private lemma alternating_binomial_orthogonality {n j : ℕ} (hjn : j ≤ n) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose j : ℤ)) =
      if j = n then 1 else 0 := by
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose j : ℤ) =
      ∑ r ∈ Finset.range (n - j + 1),
        (-1 : ℤ) ^ (n - (j + r)) * (n.choose (j + r) : ℤ) * ((j + r).choose j : ℤ) := by
    have hlow : ∑ k ∈ Finset.range j,
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose j : ℤ) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero]
    have hadd := Finset.sum_range_add
      (fun k ↦ (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose j : ℤ)) j (n - j + 1)
    rw [show j + (n - j + 1) = n + 1 by omega, hlow, zero_add] at hadd
    exact hadd
  rw [hsplit]
  have hterm : ∀ r ∈ Finset.range (n - j + 1),
      (-1 : ℤ) ^ (n - (j + r)) * (n.choose (j + r) : ℤ) * ((j + r).choose j : ℤ) =
        (n.choose j : ℤ) * ((1 : ℤ) ^ r * (-1 : ℤ) ^ (n - j - r) * ((n - j).choose r : ℤ)) := by
    intro r hr
    have hr_le : r ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hmul : n.choose (j + r) * (j + r).choose j = n.choose j * (n - j).choose r := by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul (n := n) (k := j + r) (s := j) (Nat.le_add_right j r)
    rw [one_pow, one_mul, show n - (j + r) = n - j - r by omega, mul_assoc, ← Nat.cast_mul, hmul,
      Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin := add_pow (1 : ℤ) (-1 : ℤ) (n - j)
  simp only [add_neg_cancel] at hbin
  rw [← hbin]
  split_ifs with hjeq
  · subst hjeq; simp
  · rw [zero_pow (by omega), mul_zero]

/-- **Inverse binomial transform of $\binom{2k + 1}{k + 1}$ (OEIS A001700):**
$a_{n + 1} = \sum_{k=0}^n (-1)^{n - k} \binom{n}{k} \binom{2k + 1}{k + 1}$ for all $n \in
\mathbb{N}$. -/
theorem perfectLatticeCount_succ_eq_sum_alt_choose (n : ℕ) :
    (perfectLatticeCount (n + 1) : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((2 * k + 1).choose (k + 1) : ℤ) := by
  have hsub : ∀ k ∈ Finset.range (n + 1),
      ((2 * k + 1).choose (k + 1) : ℤ) =
        ∑ j ∈ Finset.range (n + 1), (k.choose j : ℤ) * (motzkinPrefixCount j : ℤ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← sum_choose_mul_motzkinPrefixCount k, Nat.cast_sum]
    push_cast
    exact Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ by
      rw [Finset.mem_range] at hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  calc
    (perfectLatticeCount (n + 1) : ℤ) = (motzkinPrefixCount n : ℤ) := by simp
    _ = ∑ j ∈ Finset.range (n + 1),
          (if j = n then (1 : ℤ) else 0) * (motzkinPrefixCount j : ℤ) := by
          simp [Finset.mem_range]
    _ = ∑ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose j : ℤ)) *
            (motzkinPrefixCount j : ℤ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [alternating_binomial_orthogonality (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    _ = ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) *
            ∑ j ∈ Finset.range (n + 1), (k.choose j : ℤ) * (motzkinPrefixCount j : ℤ) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((2 * k + 1).choose (k + 1) : ℤ) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [← hsub k hk]

/-! ### Proposition 3.6: Catalan generating-series substitution and alternating sums -/

/-- **Catalan generating-series identity:** over any commutative ring `R`,
$A(X) = 1 + \frac{X}{1 - 3X} C\!\left(-\frac{X}{1 - 3X}\right)$, where $C(Z)$ is the Catalan
power series. -/
theorem perfectLatticeSeries_eq_one_add_catalanSeries_subst (R : Type*) [CommRing R] :
    perfectLatticeSeries R =
      1 + (X * invOneSubThreeX R) *
        (PowerSeries.catalanSeries.map (Nat.castRingHom R)).subst (-(X * invOneSubThreeX R)) := by
  let CR : R⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom R)
  let Y : R⟦X⟧ := X * invOneSubThreeX R
  let G : R⟦X⟧ := CR.subst (-Y)
  let B : R⟦X⟧ := 1 + Y * G
  have hY : HasSubst (-Y) := HasSubst.of_constantCoeff_zero' (by simp [Y])
  have hCR : CR ^ 2 * X + 1 = CR := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom R))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa [CR] using h
  have hG : G ^ 2 * (-Y) + 1 = G := by
    have h := congrArg (PowerSeries.subst (-Y)) hCR
    rwa [subst_add hY, subst_mul hY, subst_pow hY, subst_X hY, subst_one] at h
  have hB_sq : B ^ 2 - B = Y := by
    dsimp [B]; linear_combination -Y * hG
  have hdiff : (perfectLatticeSeries R - B) * (perfectLatticeSeries R + B - 1) = 0 := by
    linear_combination perfectLatticeSeries_sq_sub_eq R - hB_sq
  have hunit : IsUnit (perfectLatticeSeries R + B - 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [B, Y]
  exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hdiff)

private lemma coeff_invOneSubThreeX_pow_succ (k m : ℕ) :
    coeff m (invOneSubThreeX ℤ ^ (k + 1)) = ((m + k).choose k : ℤ) * (3 : ℤ) ^ m := by
  induction k generalizing m with
  | zero => simp
  | succ k ihk =>
    induction m with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ m ihm =>
      have hrel : (1 - 3 * X : ℤ⟦X⟧) * invOneSubThreeX ℤ ^ (k + 2) =
          invOneSubThreeX ℤ ^ (k + 1) := by
        rw [pow_succ' (invOneSubThreeX ℤ) (k + 1), ← mul_assoc,
          one_sub_three_mul_X_mul_invOneSubThreeX, one_mul]
      have hc := congrArg (coeff (m + 1)) hrel
      have hexp : (1 - 3 * X : ℤ⟦X⟧) * invOneSubThreeX ℤ ^ (k + 2) =
          invOneSubThreeX ℤ ^ (k + 2) - C 3 * (X * invOneSubThreeX ℤ ^ (k + 2)) := by
        rw [show (3 * X : ℤ⟦X⟧) = C 3 * X by simp]; ring
      rw [hexp, map_sub, coeff_C_mul, coeff_succ_X_mul, ihm, ihk (m + 1)] at hc
      have hval : coeff (m + 1) (invOneSubThreeX ℤ ^ (k + 2)) =
          3 * (((m + (k + 1)).choose (k + 1) : ℤ) * 3 ^ m) +
            ((m + 1 + k).choose k : ℤ) * 3 ^ (m + 1) := by linarith
      rw [hval, show 3 * (((m + (k + 1)).choose (k + 1) : ℤ) * 3 ^ m) =
        ((m + k + 1).choose (k + 1) : ℤ) * 3 ^ (m + 1) by
          rw [show m + (k + 1) = m + k + 1 by omega, pow_succ']; ring,
        show m + 1 + k = m + k + 1 by omega, ← add_mul, ← Nat.cast_add,
        add_comm ((m + k + 1).choose (k + 1)), ← Nat.choose_succ_succ (m + k + 1) k,
        show (m + k + 1).succ = m + 1 + (k + 1) by omega]

/-- **Catalan alternating binomial formula (`n + 1` form):**
$a_{n + 1} = \sum_{k=0}^n (-1)^k 3^{n - k} \binom{n}{k} C_k$ for all $n \in \mathbb{N}$. -/
theorem perfectLatticeCount_succ_eq_sum_catalan (n : ℕ) :
    (perfectLatticeCount (n + 1) : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * (3 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (catalan k : ℤ) := by
  let Y : ℤ⟦X⟧ := X * invOneSubThreeX ℤ
  let CZ : ℤ⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom ℤ)
  have h0 : constantCoeff (-Y) = 0 := by simp [Y]
  have hps := congrArg (coeff (n + 1)) (perfectLatticeSeries_eq_one_add_catalanSeries_subst ℤ)
  rw [coeff_perfectLatticeSeries, map_add, coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h n.succ_ne_zero), zero_add] at hps
  change (perfectLatticeCount (n + 1) : ℤ) = coeff (n + 1) (Y * CZ.subst (-Y)) at hps
  have hmul : Y * CZ.subst (-Y) = X * (invOneSubThreeX ℤ * CZ.subst (-Y)) := by
    dsimp [Y]; ring
  rw [hmul, coeff_succ_X_mul, coeff_mul] at hps
  have hinner : ∀ ij ∈ Finset.antidiagonal n,
      coeff ij.1 (invOneSubThreeX ℤ) * coeff ij.2 (CZ.subst (-Y)) =
        ∑ k ∈ Finset.range (n + 1),
          (catalan k : ℤ) * (coeff ij.1 (invOneSubThreeX ℤ) * coeff ij.2 ((-Y) ^ k)) := by
    intro ij hij
    have hij_le : ij.2 ≤ n := by have := Finset.mem_antidiagonal.mp hij; omega
    rw [PowerSeries.coeff_subst_eq_sum_range CZ h0 ij.2]
    have hex : ∑ k ∈ Finset.range (ij.2 + 1), coeff k CZ • coeff ij.2 ((-Y) ^ k) =
        ∑ k ∈ Finset.range (n + 1), (catalan k : ℤ) * coeff ij.2 ((-Y) ^ k) := by
      have hsub : ∑ k ∈ Finset.range (ij.2 + 1), coeff k CZ • coeff ij.2 ((-Y) ^ k) =
          ∑ k ∈ Finset.range (ij.2 + 1), (catalan k : ℤ) * coeff ij.2 ((-Y) ^ k) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [CZ]
      rw [hsub]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      have hpow : (-Y) ^ k = X ^ k * (-invOneSubThreeX ℤ) ^ k := by
        rw [show -Y = X * (-invOneSubThreeX ℤ) by dsimp [Y]; ring, mul_pow]
      rw [hpow, coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
    rw [hex, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm] at hps
  rw [hps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.mul_sum, ← coeff_mul]
  have hprod : invOneSubThreeX ℤ * (-Y) ^ k =
      C ((-1 : ℤ) ^ k) * (X ^ k * invOneSubThreeX ℤ ^ (k + 1)) := by
    have hY_pow : (-Y) ^ k = C ((-1 : ℤ) ^ k) * X ^ k * invOneSubThreeX ℤ ^ k := by
      have hneg : -Y = C (-1 : ℤ) * X * invOneSubThreeX ℤ := by dsimp [Y]; simp
      rw [hneg, mul_pow, mul_pow, ← map_pow]
    rw [hY_pow, pow_succ' (invOneSubThreeX ℤ) k]; ring
  rw [hprod, coeff_C_mul, coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hkn h),
    coeff_invOneSubThreeX_pow_succ, Nat.sub_add_cancel hkn]
  ring

/-- **Catalan alternating binomial formula (`1 ≤ n` form):**
$a_n = \sum_{k=0}^{n - 1} (-1)^k 3^{n - 1 - k} \binom{n - 1}{k} C_k$ for $n \ge 1$. -/
theorem perfectLatticeCount_eq_sum_catalan_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (perfectLatticeCount n : ℤ) =
      ∑ k ∈ Finset.range n,
        (-1 : ℤ) ^ k * (3 : ℤ) ^ (n - 1 - k) * ((n - 1).choose k : ℤ) * (catalan k : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using perfectLatticeCount_succ_eq_sum_catalan m

/-! ### Proposition 3.7: base-3 digit sums and trinomial polynomial formulas -/

/-- **Trinomial polynomial coefficient formula:** for $n \ge 1$,
$a_n = [t^n](t + t^2)(1 + t + t^2)^{n - 1}$. -/
theorem perfectLatticeCount_eq_coeff_trinomial {n : ℕ} (hn : 1 ≤ n) :
    perfectLatticeCount n =
      ((Polynomial.X + Polynomial.X ^ 2) *
        (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (n - 1)).coeff n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, perfectLatticeCount_succ]
  rw [show (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) *
        (1 + Polynomial.X + Polynomial.X ^ 2) ^ m =
      ((1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2) ^ m) * Polynomial.X by ring,
    Polynomial.coeff_mul_X]
  exact motzkinPrefixCount_eq_coeff_one_add_X_mul_self m

/-- **Base-$3$ tuple enumeration without leading zero:** for $n \ge 1$, $a_n$ counts ternary
tuples `w : Fin n → Fin 3` with `w 0 ≠ 0` and coordinate sum `n`. -/
theorem card_baseThreeTuple_eq_perfectLatticeCount {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun w : Fin n → Fin 3 ↦
        w ⟨0, hn⟩ ≠ 0 ∧ ∑ i : Fin n, (w i : ℕ) = n).card =
      perfectLatticeCount n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [perfectLatticeCount_succ, motzkinPrefixCount_eq_coeff_one_add_X_mul_self]
  let P : Polynomial ℕ := 1 + Polynomial.X + Polynomial.X ^ 2
  let S := Finset.univ.filter fun w : Fin (m + 1) → Fin 3 ↦
    w 0 ≠ 0 ∧ ∑ i : Fin (m + 1), (w i : ℕ) = m + 1
  let S₁ := S.filter fun w ↦ w 0 = 1
  let S₂ := S.filter fun w ↦ w 0 = 2
  have hunion : S = S₁ ∪ S₂ := by
    ext w; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    have hlt := (w 0).isLt
    have hne : (w 0 : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hw).2.1 (Fin.ext h0)
    rcases (show (w 0 : ℕ) = 1 ∨ (w 0 : ℕ) = 2 by omega) with h1 | h2
    · exact Or.inl ⟨hw, Fin.ext h1⟩
    · exact Or.inr ⟨hw, Fin.ext h2⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    exact absurd this (by decide)
  change S.card = ((1 + Polynomial.X) * P ^ m).coeff m
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard1 : S₁.card = (P ^ m).coeff m := by
    rw [Nat.coeff_one_add_X_add_X_sq_pow]
    refine Finset.card_bij (fun w _ i ↦ w i.succ)
      (fun w hw ↦ by
        obtain ⟨hwS, hw0⟩ := Finset.mem_filter.mp hw
        obtain ⟨_, _, hsum⟩ := Finset.mem_filter.mp hwS
        rw [Fin.sum_univ_succ, hw0, Fin.val_one] at hsum
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun w₁ hw₁ w₂ hw₂ h ↦ by
        funext i; refine Fin.cases ?_ (fun j ↦ congrFun h j) i
        exact (Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm)
      (fun v hv ↦
        ⟨Fin.cons (α := fun _ ↦ Fin 3) 1 v,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by simp, by
              have := (Finset.mem_filter.mp hv).2
              rw [Fin.sum_univ_succ]; simp [this, add_comm]⟩⟩, rfl⟩,
          funext fun _ ↦ rfl⟩)
  rw [hcard1]
  cases m with
  | zero =>
    have hS2 : S₂ = ∅ := Finset.filter_eq_empty_iff.mpr fun w hw hw2 ↦ by
      have hsum := (Finset.mem_filter.mp hw).2.2
      rw [Fin.sum_univ_one, hw2] at hsum; simp at hsum
    rw [hS2, Finset.card_empty, pow_zero, mul_one]; simp
  | succ r =>
    have hcard2 : S₂.card = (P ^ (r + 1)).coeff r := by
      rw [Nat.coeff_one_add_X_add_X_sq_pow]
      refine Finset.card_bij (fun w _ i ↦ w i.succ)
        (fun w hw ↦ by
          obtain ⟨hwS, hw0⟩ := Finset.mem_filter.mp hw
          obtain ⟨_, _, hsum⟩ := Finset.mem_filter.mp hwS
          rw [Fin.sum_univ_succ, hw0, Fin.val_two] at hsum
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun w₁ hw₁ w₂ hw₂ h ↦ by
          funext i; refine Fin.cases ?_ (fun j ↦ congrFun h j) i
          exact (Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm)
        (fun v hv ↦
          ⟨Fin.cons (α := fun _ ↦ Fin 3) 2 v,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨by simp, by
                have := (Finset.mem_filter.mp hv).2
                rw [Fin.sum_univ_succ]
                simp only [Fin.cons_zero, Fin.val_two, Fin.cons_succ, this]
                omega⟩⟩, rfl⟩,
            funext fun _ ↦ rfl⟩)
    rw [hcard2, add_mul, one_mul, Polynomial.coeff_add, mul_comm Polynomial.X,
      Polynomial.coeff_mul_X]

private def ternaryEval {r : ℕ} (w : Fin r → Fin 3) : ℕ :=
  ∑ i : Fin r, (w i : ℕ) * 3 ^ (i : ℕ)

private lemma ternaryEval_succ {r : ℕ} (w : Fin (r + 1) → Fin 3) :
    ternaryEval w = (w 0 : ℕ) + 3 * ternaryEval (fun i : Fin r ↦ w i.succ) := by
  unfold ternaryEval
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_succ, pow_succ']; ring

private lemma ternaryEval_lt {r : ℕ} (w : Fin r → Fin 3) : ternaryEval w < 3 ^ r := by
  induction r with
  | zero => simp [ternaryEval]
  | succ r ih =>
    rw [ternaryEval_succ, pow_succ']
    have := (w 0).isLt; have := ih (fun i ↦ w i.succ); omega

private lemma digits_three_sum_ternaryEval {r : ℕ} (w : Fin r → Fin 3) :
    (Nat.digits 3 (ternaryEval w)).sum = ∑ i : Fin r, (w i : ℕ) := by
  induction r with
  | zero => simp [ternaryEval]
  | succ r ih =>
    rw [ternaryEval_succ, Fin.sum_univ_succ, ← ih]
    let q := ternaryEval (fun i : Fin r ↦ w i.succ)
    change (Nat.digits 3 ((w 0 : ℕ) + 3 * q)).sum = (w 0 : ℕ) + (Nat.digits 3 q).sum
    rcases eq_or_ne (w 0 : ℕ) 0 with hd0 | hd0
    · rw [hd0]; rcases eq_or_ne q 0 with hq0 | hq0
      · simp [hq0]
      · rw [Nat.digits_add 3 (by decide) 0 q (by decide) (Or.inr hq0), List.sum_cons]
    · rw [Nat.digits_add 3 (by decide) (w 0 : ℕ) q (w 0).isLt (Or.inl hd0), List.sum_cons]

private lemma ternaryEval_inj {r : ℕ} : Function.Injective (@ternaryEval r) := by
  induction r with
  | zero => intro w₁ w₂ _; ext i; exact i.elim0
  | succ r ih =>
    intro w₁ w₂ h
    rw [ternaryEval_succ w₁, ternaryEval_succ w₂] at h
    have h0 : (w₁ 0 : ℕ) = (w₂ 0 : ℕ) := by have := (w₁ 0).isLt; have := (w₂ 0).isLt; omega
    have htail := ih (by omega : ternaryEval (fun i : Fin r ↦ w₁ i.succ) =
      ternaryEval (fun i : Fin r ↦ w₂ i.succ))
    ext i; exact Fin.cases h0 (fun j ↦ congrArg (fun f : Fin r → Fin 3 ↦ (f j : ℕ)) htail) i

private lemma ternaryEval_surj {r m : ℕ} (hm : m < 3 ^ r) :
    ∃ w : Fin r → Fin 3, ternaryEval w = m := by
  induction r generalizing m with
  | zero => exact ⟨Fin.elim0, by simp [ternaryEval, show m = 0 by simpa using hm]⟩
  | succ r ih =>
    obtain ⟨v, hv⟩ := ih (m := m / 3) (by rw [pow_succ'] at hm; omega)
    let d0 : Fin 3 := ⟨m % 3, Nat.mod_lt m (by decide)⟩
    refine ⟨Fin.cons d0 v, ?_⟩
    rw [ternaryEval_succ]
    have hcons : (fun i : Fin r ↦ (Fin.cons d0 v : Fin (r + 1) → Fin 3) i.succ) = v :=
      funext fun _ ↦ rfl
    rw [hcons, hv]; change m % 3 + 3 * (m / 3) = m; omega

private lemma card_range_digits_three_eq_coeff (r k : ℕ) :
    ((Finset.range (3 ^ r)).filter fun m ↦ (Nat.digits 3 m).sum = k).card =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ r).coeff k := by
  rw [Nat.coeff_one_add_X_add_X_sq_pow]; symm
  refine Finset.card_bij (fun w _ ↦ ternaryEval w)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ternaryEval_lt w), by
      rw [digits_three_sum_ternaryEval]; exact (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ _ _ h ↦ ternaryEval_inj h)
    (fun m hm ↦ by
      obtain ⟨hm_lt, hsum⟩ := Finset.mem_filter.mp hm
      obtain ⟨w, rfl⟩ := ternaryEval_surj (Finset.mem_range.mp hm_lt)
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rwa [digits_three_sum_ternaryEval] at hsum⟩, rfl⟩)

/-- **Base-$3$ integer enumeration without leading zero:** for $n \ge 1$, $a_n$ counts integers
$m \in [3^{n - 1}, 3^n)$ whose base-$3$ digit sum equals $n$. -/
theorem card_Ico_digits_three_eq_perfectLatticeCount {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Ico (3 ^ (n - 1)) (3 ^ n)).filter fun m ↦ (Nat.digits 3 m).sum = n).card =
      perfectLatticeCount n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, perfectLatticeCount_succ]
  have hunion : Finset.range (3 ^ (r + 1)) =
      Finset.range (3 ^ r) ∪ Finset.Ico (3 ^ r) (3 ^ (r + 1)) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.pow_le_pow_right (by decide) r.le_succ)]
  have hdisj : Disjoint (Finset.range (3 ^ r)) (Finset.Ico (3 ^ r) (3 ^ (r + 1))) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega
  have hfilt := congrArg (fun s : Finset ℕ ↦
    (s.filter fun m ↦ (Nat.digits 3 m).sum = r + 1).card) hunion
  rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)), card_range_digits_three_eq_coeff,
    card_range_digits_three_eq_coeff] at hfilt
  have h2 := two_mul_motzkinPrefixCount r
  rw [Nat.centralTrinomial_def, Nat.centralTrinomial_def] at h2
  have hm := motzkinPrefixCount_eq_coeff_one_add_X_mul r
  rw [add_mul, one_mul, Polynomial.coeff_add, mul_comm Polynomial.X, Polynomial.coeff_mul_X] at hm
  omega

private lemma one_add_X_mul_trinomial_pow (m : ℕ) :
    (1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        (1 + Polynomial.X : Polynomial ℕ) ^ (m + 1 - k) * Polynomial.X ^ (2 * k) *
          Polynomial.C (m.choose k) := by
  rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) =
    Polynomial.X ^ 2 + (1 + Polynomial.X) by ring, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← pow_mul, show m + 1 - k = m - k + 1 by omega, pow_succ' (1 + Polynomial.X) (m - k),
    show Polynomial.C (m.choose k) = (m.choose k : Polynomial ℕ) by simp]
  ring

/-- **Compact binomial sum for OEIS A005773:** for $n \ge 1$,
$a_n = \sum_{k=0}^{\lfloor n / 2 \rfloor} \binom{n - 1}{k} \binom{n - k}{k}$. -/
theorem perfectLatticeCount_eq_sum_choose_sub {n : ℕ} (hn : 1 ≤ n) :
    perfectLatticeCount n =
      ∑ k ∈ Finset.range (n / 2 + 1), (n - 1).choose k * (n - k).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, perfectLatticeCount_succ]
  rw [motzkinPrefixCount_eq_coeff_one_add_X_mul, one_add_X_mul_trinomial_pow,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((1 + Polynomial.X : Polynomial ℕ) ^ (m + 1 - k) * Polynomial.X ^ (2 * k) *
        Polynomial.C (m.choose k)).coeff (m + 1) =
        if 2 * k ≤ m + 1 then m.choose k * (m + 1 - k).choose k else 0 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs with h2k
    · rw [Polynomial.coeff_one_add_X_pow, Nat.cast_id,
        show m + 1 - 2 * k = (m + 1 - k) - k by omega,
        Nat.choose_symm (by omega : k ≤ m + 1 - k), mul_comm]
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · symm
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega : (m + 1) / 2 + 1 ≤ m + 1))
        fun k _ hnot ↦ ?_)
    · have hk_le : 2 * k ≤ m + 1 := by rw [Finset.mem_range] at hk; omega
      simp [hk_le]
    · rw [Finset.mem_range] at hnot
      simp [show ¬ 2 * k ≤ m + 1 by omega]

/-- Palindromic companion binomial sum for $n \ge 1$:
$a_n = \sum_{k=0}^{\lfloor (n - 1) / 2 \rfloor} \binom{n - 1}{k} \binom{n - k}{k + 1}$. -/
theorem perfectLatticeCount_eq_sum_choose_sub_succ {n : ℕ} (hn : 1 ≤ n) :
    perfectLatticeCount n =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1), (n - 1).choose k * (n - k).choose (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, perfectLatticeCount_succ]
  rw [motzkinPrefixCount_eq_coeff_one_add_X_mul_self, one_add_X_mul_trinomial_pow,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((1 + Polynomial.X : Polynomial ℕ) ^ (m + 1 - k) * Polynomial.X ^ (2 * k) *
        Polynomial.C (m.choose k)).coeff m =
        if 2 * k ≤ m then m.choose k * (m + 1 - k).choose (k + 1) else 0 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs with h2k
    · rw [Polynomial.coeff_one_add_X_pow, Nat.cast_id,
        show m - 2 * k = (m + 1 - k) - (k + 1) by omega,
        Nat.choose_symm (by omega : k + 1 ≤ m + 1 - k), mul_comm]
    · simp
  rw [Finset.sum_congr rfl hterm]; symm
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
    (Finset.sum_subset (Finset.range_mono (by omega : m / 2 + 1 ≤ m + 1)) fun k _ hnot ↦ ?_)
  · have hk_le : 2 * k ≤ m := by rw [Finset.mem_range] at hk; omega
    simp [hk_le]
  · rw [Finset.mem_range] at hnot
    simp [show ¬ 2 * k ≤ m by omega]

/-! ### Proposition 3.13: multiset models on `Sym (Fin n) n` -/

private def isNonConsecFinset {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, j.val ≠ i.val + 1

private instance instDecidableIsNonConsecFinset {n : ℕ} (S : Finset (Fin n)) :
    Decidable (isNonConsecFinset S) := by
  unfold isNonConsecFinset; infer_instance

private lemma card_nonConsecFinset :
    ∀ n k : ℕ,
      ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter isNonConsecFinset).card =
        (n + 1 - k).choose k
  | n, 0 => by
    have h : (Finset.powersetCard 0 (Finset.univ : Finset (Fin n))).filter isNonConsecFinset =
        {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; simp [isNonConsecFinset]⟩⟩
    rw [h, Finset.card_singleton, Nat.sub_zero, Nat.choose_zero_right]
  | 0, k + 1 => by
    have hempty : Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin 0)) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    rw [hempty, show 0 + 1 - (k + 1) = 0 by omega]; simp
  | 1, 1 => by
    have h : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 1))).filter isNonConsecFinset =
        {Finset.univ} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨hc, _⟩ ↦ Finset.eq_univ_of_card S (by simpa using hc), ?_⟩
      rintro rfl; exact ⟨by simp, fun i _ j _ ↦ by have := i.isLt; have := j.isLt; omega⟩
    rw [h, Finset.card_singleton]; rfl
  | 1, k + 2 => by
    rw [show 1 + 1 - (k + 2) = 0 by omega, Nat.choose_eq_zero_of_lt (by omega)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS; exfalso
    have hc := (Finset.mem_powersetCard.mp hS).2
    have hle : S.card ≤ 1 := (Finset.card_le_univ S).trans (by simp)
    omega
  | n + 2, k + 1 => by
    let U := (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (n + 2)))).filter
      isNonConsecFinset
    let U₀ := U.filter fun S ↦ Fin.last (n + 1) ∉ S
    let U₁ := U.filter fun S ↦ Fin.last (n + 1) ∈ S
    have hpart : U.card = U₀.card + U₁.card :=
      (Finset.card_filter_add_card_filter_not (fun S ↦ Fin.last (n + 1) ∈ S)).symm.trans
        (add_comm _ _)
    have hU₀ : U₀.card = (n + 1 - k).choose (k + 1) := by
      rw [show n + 1 - k = (n + 1) + 1 - (k + 1) by omega, ← card_nonConsecFinset (n + 1) (k + 1)]
      symm
      refine Finset.card_bij (fun T _ ↦ T.map Fin.castSuccEmb)
        (fun T hT ↦ by
          obtain ⟨hT_card, hT_nc⟩ := Finset.mem_filter.mp hT
          have hc := (Finset.mem_powersetCard.mp hT_card).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hc]⟩, ?_⟩, ?_⟩
          · intro i hi j hj
            rcases Finset.mem_map.mp hi with ⟨i', hi', rfl⟩
            rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
            exact hT_nc i' hi' j' hj'
          · intro hmem
            rcases Finset.mem_map.mp hmem with ⟨i', _, hi_eq⟩
            exact (Fin.castSucc_lt_last i').ne hi_eq)
        (fun T₁ _ T₂ _ h ↦ Finset.map_inj.mp h)
        (fun S hS ↦ by
          obtain ⟨hSU, hlast⟩ := Finset.mem_filter.mp hS
          obtain ⟨hS_card, hS_nc⟩ := Finset.mem_filter.mp hSU
          let T : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ i.castSucc ∈ S
          have hmap : T.map Fin.castSuccEmb = S := by
            ext x; simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.castSuccEmb_apply]
            refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
            have hne : x ≠ Fin.last (n + 1) := fun h ↦ hlast (h ▸ hx)
            exact ⟨x.castPred hne, by simpa using hx, Fin.castSucc_castPred x hne⟩
          refine ⟨T, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, hmap⟩
          · have hc := (Finset.mem_powersetCard.mp hS_card).2
            rw [← hmap, Finset.card_map] at hc; exact hc
          · intro i hi j hj
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            exact hS_nc i.castSucc hi j.castSucc hj)
    have hU₁ : U₁.card = (n + 1 - k).choose k := by
      rw [← card_nonConsecFinset n k]; symm
      let emb : Fin n ↪ Fin (n + 2) := Fin.castSuccEmb.trans Fin.castSuccEmb
      have hnot_emb : ∀ T : Finset (Fin n), Fin.last (n + 1) ∉ T.map emb := fun T hmem ↦ by
        rcases Finset.mem_map.mp hmem with ⟨i, _, hi_eq⟩
        have hlt : (emb i).val < n := i.isLt
        rw [hi_eq, Fin.val_last] at hlt; omega
      refine Finset.card_bij (fun T _ ↦ insert (Fin.last (n + 1)) (T.map emb))
        (fun T hT ↦ by
          obtain ⟨hT_card, hT_nc⟩ := Finset.mem_filter.mp hT
          have hc := (Finset.mem_powersetCard.mp hT_card).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              by rw [Finset.card_insert_of_notMem (hnot_emb T), Finset.card_map, hc]⟩, ?_⟩,
            Finset.mem_insert_self _ _⟩
          intro i hi j hj
          rcases Finset.mem_insert.mp hi with rfl | hi' <;>
            rcases Finset.mem_insert.mp hj with rfl | hj'
          · simp
          · rcases Finset.mem_map.mp hj' with ⟨j₀, _, rfl⟩
            have := j₀.isLt; simp [emb]; omega
          · rcases Finset.mem_map.mp hi' with ⟨i₀, _, rfl⟩
            have := i₀.isLt; simp [emb]; omega
          · rcases Finset.mem_map.mp hi' with ⟨i₀, hi₀, rfl⟩
            rcases Finset.mem_map.mp hj' with ⟨j₀, hj₀, rfl⟩
            exact hT_nc i₀ hi₀ j₀ hj₀)
        (fun T₁ _ T₂ _ h ↦ by
          have he := congrArg (fun A ↦ A.erase (Fin.last (n + 1))) h
          rw [Finset.erase_insert (hnot_emb T₁), Finset.erase_insert (hnot_emb T₂)] at he
          exact Finset.map_inj.mp he)
        (fun S hS ↦ by
          obtain ⟨hSU, hlast⟩ := Finset.mem_filter.mp hS
          obtain ⟨hS_card, hS_nc⟩ := Finset.mem_filter.mp hSU
          let T : Finset (Fin n) := Finset.univ.filter fun i ↦ emb i ∈ S
          have hn_not : (⟨n, by omega⟩ : Fin (n + 2)) ∉ S := fun hn_mem ↦
            hS_nc ⟨n, by omega⟩ hn_mem (Fin.last (n + 1)) hlast rfl
          have hmap : insert (Fin.last (n + 1)) (T.map emb) = S := by
            ext x; simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
              Finset.mem_univ, true_and]
            refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ hlast) fun ⟨_, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
            by_cases hxl : x = Fin.last (n + 1)
            · exact Or.inl hxl
            · right
              have hxn : x ≠ ⟨n, by omega⟩ := fun h ↦ hn_not (h ▸ hx)
              have hlt : x.val < n := by
                have := x.isLt
                have hv1 : x.val ≠ n + 1 := fun h ↦ hxl (Fin.ext h)
                have hv2 : x.val ≠ n := fun h ↦ hxn (Fin.ext h)
                omega
              have hx_eq : emb ⟨x.val, hlt⟩ = x := Fin.ext rfl
              exact ⟨⟨x.val, hlt⟩, hx_eq.symm ▸ hx, hx_eq⟩
          refine ⟨T, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, hmap⟩
          · have hc := (Finset.mem_powersetCard.mp hS_card).2
            rw [← hmap, Finset.card_insert_of_notMem (hnot_emb T), Finset.card_map] at hc; omega
          · intro i hi j hj
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            exact hS_nc (emb i) hi (emb j) hj)
    change U.card = (n + 2 + 1 - (k + 1)).choose (k + 1)
    rw [hpart, hU₀, hU₁]
    by_cases hkn : k ≤ n + 1
    · rw [show n + 2 + 1 - (k + 1) = (n + 1 - k) + 1 by omega,
        Nat.choose_succ_succ (n + 1 - k) k, add_comm]
    · rw [show n + 1 - k = 0 by omega, show n + 2 + 1 - (k + 1) = 0 by omega,
        Nat.choose_eq_zero_of_lt (show 0 < k + 1 by omega),
        Nat.choose_eq_zero_of_lt (show 0 < k by omega)]

private lemma card_sym_support_eq {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) (hS0 : S.Nonempty)
    (hS_le : S.card ≤ n) :
    (Finset.univ.filter fun s : Sym (Fin n) n ↦ (s : Multiset (Fin n)).toFinset = S).card =
      (n - 1).choose (S.card - 1) := by
  have hSc : 1 ≤ S.card := Finset.Nonempty.card_pos hS0
  have hcard_sym : Fintype.card (Sym ↥S (n - S.card)) = (n - 1).choose (S.card - 1) := by
    rw [Sym.card_sym_eq_choose, Fintype.card_coe,
      show S.card + (n - S.card) - 1 = n - 1 by omega,
      show n - S.card = (n - 1) - (S.card - 1) by omega,
      Nat.choose_symm (by omega : S.card - 1 ≤ n - 1)]
  rw [← hcard_sym, ← Finset.card_univ]; symm
  refine Finset.card_bij
    (fun r _ ↦ Sym.mk ((r : Multiset ↥S).map Subtype.val + S.val) (by
      rw [Multiset.card_add, Multiset.card_map, Sym.card_coe, ← Finset.card_def]; omega))
    (fun r _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym.coe_mk]
      ext x; simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map, Finset.mem_val]
      exact ⟨fun h ↦ h.elim (fun ⟨y, _, hy⟩ ↦ hy ▸ y.2) id, fun hx ↦ Or.inr hx⟩)
    (fun r₁ _ r₂ _ h ↦ by
      apply Sym.ext
      have hm : (r₁ : Multiset ↥S).map Subtype.val + S.val =
          (r₂ : Multiset ↥S).map Subtype.val + S.val := by
        simpa [Sym.coe_mk] using congrArg Sym.toMultiset h
      exact Multiset.map_injective Subtype.val_injective (add_right_cancel hm))
    (fun s hs ↦ by
      have hsup : (s : Multiset (Fin n)).toFinset = S := (Finset.mem_filter.mp hs).2
      let r_m : Multiset ↥S :=
        ∑ x ∈ S.attach, Multiset.replicate (Multiset.count x.val (s : Multiset (Fin n)) - 1) x
      have hcount_r : ∀ x : ↥S,
          Multiset.count x r_m = Multiset.count x.val (s : Multiset (Fin n)) - 1 := fun x ↦ by
        change Multiset.count x (∑ y ∈ S.attach, _) = _
        rw [Multiset.count_sum', Finset.sum_eq_single x
          (fun b _ hbx ↦ by
            rw [Multiset.count_replicate, ite_eq_right_iff.mpr (fun h ↦ absurd h hbx)])
          (fun hx ↦ absurd (Finset.mem_attach S x) hx), Multiset.count_replicate_self]
      have hadd : r_m.map Subtype.val + S.val = (s : Multiset (Fin n)) := by
        ext a
        rw [Multiset.count_add]
        by_cases ha : a ∈ S
        · have ha_pos : 1 ≤ Multiset.count a (s : Multiset (Fin n)) :=
            Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hsup.symm ▸ ha))
          have h1 : Multiset.count a (r_m.map Subtype.val) =
              Multiset.count (⟨a, ha⟩ : ↥S) r_m :=
            Multiset.count_map_eq_count' Subtype.val r_m Subtype.val_injective ⟨a, ha⟩
          rw [h1, hcount_r, Multiset.count_eq_one_of_mem S.nodup ha]
          dsimp only; omega
        · have ha0 : Multiset.count a (s : Multiset (Fin n)) = 0 :=
            Multiset.count_eq_zero.mpr (fun hm ↦ ha (hsup ▸ Multiset.mem_toFinset.mpr hm))
          have hm0 : Multiset.count a (r_m.map Subtype.val) = 0 :=
            Multiset.count_eq_zero.mpr fun hm ↦ by
              rcases Multiset.mem_map.mp hm with ⟨y, _, rfl⟩; exact ha y.2
          rw [ha0, hm0, Multiset.count_eq_zero.mpr ha]
      have hcard_r : Multiset.card r_m = n - S.card := by
        have hc := congrArg Multiset.card hadd
        rw [Multiset.card_add, Multiset.card_map, Sym.card_coe, ← Finset.card_def] at hc; omega
      exact ⟨Sym.mk r_m hcard_r, Finset.mem_univ _, Sym.ext (by simpa [Sym.coe_mk] using hadd)⟩)

/-- **Nonconsecutive $n$-multiset model on $[n]$:** for $n \ge 1$, $a_n$ counts $n$-element
multisets of `Fin n` containing no pair of consecutive integers. -/
theorem card_sym_nonconsecutive_eq_perfectLatticeCount {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun m : Sym (Fin n) n ↦
        ∀ i j : Fin n, i ∈ m → j ∈ m → j.val ≠ i.val + 1).card =
      perfectLatticeCount n := by
  let ValidFinsets : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦ S.Nonempty ∧ isNonConsecFinset S
  have hmaps : ∀ m ∈ (Finset.univ.filter fun m : Sym (Fin n) n ↦
      ∀ i j : Fin n, i ∈ m → j ∈ m → j.val ≠ i.val + 1),
      (m : Multiset (Fin n)).toFinset ∈ ValidFinsets := by
    intro m hm
    have hnc := (Finset.mem_filter.mp hm).2
    have hne : (m : Multiset (Fin n)).toFinset.Nonempty := by
      have hc : (m : Multiset (Fin n)) ≠ 0 := by
        intro h0; have := Sym.card_coe (s := m); rw [h0, Multiset.card_zero] at this; omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hc
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, fun i hi j hj ↦
      hnc i j (Sym.mem_coe.mp (Multiset.mem_toFinset.mp hi))
        (Sym.mem_coe.mp (Multiset.mem_toFinset.mp hj))⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ ValidFinsets,
      ((Finset.univ.filter fun m : Sym (Fin n) n ↦
          ∀ i j : Fin n, i ∈ m → j ∈ m → j.val ≠ i.val + 1).filter
        (fun m : Sym (Fin n) n ↦ (m : Multiset (Fin n)).toFinset = S)).card =
        (n - 1).choose (S.card - 1) := by
    intro S hS
    obtain ⟨_, hS_ne, hS_nc⟩ := Finset.mem_filter.mp hS
    have hS_le : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
    have hfeq : ((Finset.univ.filter fun m : Sym (Fin n) n ↦
          ∀ i j : Fin n, i ∈ m → j ∈ m → j.val ≠ i.val + 1).filter
        (fun m : Sym (Fin n) n ↦ (m : Multiset (Fin n)).toFinset = S)) =
        Finset.univ.filter (fun m : Sym (Fin n) n ↦ (m : Multiset (Fin n)).toFinset = S) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.2, fun hm ↦ ⟨fun i j hi hj ↦ ?_, hm⟩⟩
      exact hS_nc i (hm ▸ Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr hi))
        j (hm ▸ Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr hj))
    rw [hfeq, card_sym_support_eq hn S hS_ne hS_le]
  rw [Finset.sum_congr rfl hfib]
  have hcard_map : ∀ S ∈ ValidFinsets, S.card - 1 ∈ Finset.range n := fun S _ ↦ by
    rw [Finset.mem_range]
    have hle : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hcard_map]
  have houter : ∀ j ∈ Finset.range n,
      (∑ S ∈ ValidFinsets.filter (fun S ↦ S.card - 1 = j), (n - 1).choose (S.card - 1)) =
        (n - 1).choose j * (n - j).choose (j + 1) := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hset : ValidFinsets.filter (fun S ↦ S.card - 1 = j) =
        (Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n))).filter
          isNonConsecFinset := by
      ext S
      simp only [ValidFinsets, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ]
      refine ⟨fun ⟨⟨hne, hnc⟩, hc⟩ ↦ ⟨?_, hnc⟩, fun ⟨hc, hnc⟩ ↦ ⟨⟨?_, hnc⟩, by omega⟩⟩
      · have := hne.card_pos; omega
      · exact Finset.card_pos.mp (by omega)
    rw [Finset.sum_congr hset (fun S hS ↦ by
      have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      rw [hc, Nat.add_sub_cancel]),
      Finset.sum_const, smul_eq_mul, mul_comm, card_nonConsecFinset n (j + 1),
      show n + 1 - (j + 1) = n - j by omega]
  rw [Finset.sum_congr rfl houter, perfectLatticeCount_eq_sum_choose_sub_succ hn]; symm
  refine Finset.sum_subset (Finset.range_mono (by omega : (n - 1) / 2 + 1 ≤ n)) fun j _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot
  rw [Nat.choose_eq_zero_of_lt (show n - j < j + 1 by omega), mul_zero]

/-- **Singleton-restricted $n$-multiset model on $[n]$:** for $n \ge 1$, $a_n$ counts $n$-element
multisets of `Fin n` in which no element below the top element `n - 1` occurs with multiplicity
exactly `1`. -/
theorem card_sym_no_singleton_below_top_eq_perfectLatticeCount {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun m : Sym (Fin n) n ↦
        ∀ i : Fin n, i.val + 1 < n → Multiset.count i (m : Multiset (Fin n)) ≠ 1).card =
      perfectLatticeCount n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let Good := Finset.univ.filter fun m : Sym (Fin (r + 1)) (r + 1) ↦
    ∀ i : Fin (r + 1), i.val + 1 < r + 1 →
      Multiset.count i (m : Multiset (Fin (r + 1))) ≠ 1
  let lowSupp (m : Sym (Fin (r + 1)) (r + 1)) : Finset (Fin r) :=
    Finset.univ.filter fun j : Fin r ↦ j.castSucc ∈ m
  have hlow_bound : ∀ m ∈ Good, 2 * (lowSupp m).card ≤ r + 1 := by
    intro m hm
    have hcond := (Finset.mem_filter.mp hm).2
    have hge2 : ∀ j ∈ lowSupp m,
        2 ≤ Multiset.count j.castSucc (m : Multiset (Fin (r + 1))) := fun j hj ↦ by
      have hmem : j.castSucc ∈ (m : Multiset (Fin (r + 1))) :=
        Sym.mem_coe.mpr (Finset.mem_filter.mp hj).2
      have hpos : 1 ≤ Multiset.count j.castSucc (m : Multiset (Fin (r + 1))) :=
        Multiset.count_pos.mpr hmem
      have hne1 := hcond j.castSucc (by simp)
      omega
    calc
      2 * (lowSupp m).card = ∑ _ ∈ lowSupp m, 2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ lowSupp m, Multiset.count j.castSucc (m : Multiset (Fin (r + 1))) :=
            Finset.sum_le_sum hge2
      _ = ∑ i ∈ (lowSupp m).map Fin.castSuccEmb,
            Multiset.count i (m : Multiset (Fin (r + 1))) := by simp
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (r + 1))),
            Multiset.count i (m : Multiset (Fin (r + 1))) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = (m : Multiset (Fin (r + 1))).card := by simp
      _ = r + 1 := Sym.card_coe
  let SmallSets : Finset (Finset (Fin r)) :=
    (Finset.univ : Finset (Finset (Fin r))).filter fun S ↦ 2 * S.card ≤ r + 1
  have hmaps : ∀ m ∈ Good, lowSupp m ∈ SmallSets := fun m hm ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow_bound m hm⟩
  change Good.card = perfectLatticeCount (r + 1)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ SmallSets,
      (Good.filter fun m ↦ lowSupp m = S).card = (r + 1 - S.card).choose S.card := by
    intro S hS
    have h2S : 2 * S.card ≤ r + 1 := (Finset.mem_filter.mp hS).2
    let S' : Finset (Fin (r + 1)) := S.map Fin.castSuccEmb
    let TS : Finset (Fin (r + 1)) := insert (Fin.last r) S'
    have hlast_not : Fin.last r ∉ S' := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩
      exact (Fin.castSucc_lt_last j).ne hj
    have hTS_card : TS.card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hlast_not]; exact congrArg (· + 1) (Finset.card_map _)
    have hsym_card : Fintype.card (Sym ↥TS (r + 1 - 2 * S.card)) =
        (r + 1 - S.card).choose S.card := by
      rw [Sym.card_sym_eq_choose, Fintype.card_coe, hTS_card,
        show S.card + 1 + (r + 1 - 2 * S.card) - 1 = r + 1 - S.card by omega,
        show r + 1 - 2 * S.card = (r + 1 - S.card) - S.card by omega,
        Nat.choose_symm (by omega : S.card ≤ r + 1 - S.card)]
    rw [← hsym_card, ← Finset.card_univ]; symm
    let base : Multiset (Fin (r + 1)) := S'.val + S'.val
    have hbase_card : Multiset.card base = 2 * S.card := by
      have hc : S'.val.card = S.card := (Finset.card_def S').symm.trans (Finset.card_map _)
      dsimp only [base]; rw [Multiset.card_add, hc]; omega
    have hbase_count : ∀ i : Fin (r + 1), Multiset.count i base =
        if i ∈ S' then 2 else 0 := fun i ↦ by
      change Multiset.count i (S'.val + S'.val) = _
      rw [Multiset.count_add]
      by_cases hi : i ∈ S'
      · rw [Multiset.count_eq_one_of_mem S'.nodup hi,
          ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      · rw [Multiset.count_eq_zero.mpr hi, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    refine Finset.card_bij
      (fun u _ ↦ Sym.mk ((u : Multiset ↥TS).map Subtype.val + base) (by
        rw [Multiset.card_add, Multiset.card_map, Sym.card_coe, hbase_card]; omega))
      (fun u _ ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro i hi_lt
          have hne_last : i ≠ Fin.last r := Fin.ne_of_lt (Fin.lt_def.mpr (by simp; omega))
          simp only [Sym.coe_mk, Multiset.count_add, hbase_count]
          split_ifs with hiS
          · omega
          · have hnotTS : i ∉ TS := by simp [TS, hne_last, hiS]
            have h0 : Multiset.count i ((u : Multiset ↥TS).map Subtype.val) = 0 :=
              Multiset.count_eq_zero.mpr fun hm ↦ by
                rcases Multiset.mem_map.mp hm with ⟨y, _, rfl⟩; exact hnotTS y.2
            rw [h0]; decide
        · ext j
          simp only [lowSupp, Finset.mem_filter, Finset.mem_univ, true_and, ← Sym.mem_coe,
            Sym.coe_mk, Multiset.mem_add]
          refine ⟨fun h ↦ ?_, fun hj ↦ Or.inr ?_⟩
          · rcases h with hm | hb
            · rcases Multiset.mem_map.mp hm with ⟨y, _, hy⟩
              have hyTS := y.2; rw [hy] at hyTS
              simpa [TS, S', (Fin.castSucc_lt_last j).ne] using hyTS
            · have hc : 0 < Multiset.count j.castSucc base := Multiset.count_pos.mpr hb
              rw [hbase_count] at hc
              by_contra hnot
              have hnot' : j.castSucc ∉ S' := by simp [S', hnot]
              simp [hnot'] at hc
          · rw [← Multiset.count_pos, hbase_count]
            have hj' : j.castSucc ∈ S' := Finset.mem_map_of_mem Fin.castSuccEmb hj
            simp [hj'])
      (fun u₁ _ u₂ _ h ↦ by
        apply Sym.ext
        have hm : (u₁ : Multiset ↥TS).map Subtype.val + base =
            (u₂ : Multiset ↥TS).map Subtype.val + base := by
          simpa [Sym.coe_mk] using congrArg Sym.toMultiset h
        exact Multiset.map_injective Subtype.val_injective (add_right_cancel hm))
      (fun m hm ↦ by
        obtain ⟨hm_good, hlow_eq⟩ := Finset.mem_filter.mp hm
        have hcond := (Finset.mem_filter.mp hm_good).2
        let u_m : Multiset ↥TS :=
          ∑ x ∈ TS.attach,
            Multiset.replicate
              (Multiset.count x.val (m : Multiset (Fin (r + 1))) -
                if x.val ∈ S' then 2 else 0) x
        have hcount_u : ∀ x : ↥TS, Multiset.count x u_m =
            Multiset.count x.val (m : Multiset (Fin (r + 1))) -
              if x.val ∈ S' then 2 else 0 := fun x ↦ by
          change Multiset.count x (∑ y ∈ TS.attach, _) = _
          rw [Multiset.count_sum', Finset.sum_eq_single x
            (fun b _ hbx ↦ by
              rw [Multiset.count_replicate, ite_eq_right_iff.mpr (fun h ↦ absurd h hbx)])
            (fun hx ↦ absurd (Finset.mem_attach TS x) hx), Multiset.count_replicate_self]
        have hadd : u_m.map Subtype.val + base = (m : Multiset (Fin (r + 1))) := by
          ext i
          rw [Multiset.count_add, hbase_count]
          by_cases hiTS : i ∈ TS
          · have h1 : Multiset.count i (u_m.map Subtype.val) =
                Multiset.count (⟨i, hiTS⟩ : ↥TS) u_m :=
              Multiset.count_map_eq_count' Subtype.val u_m Subtype.val_injective ⟨i, hiTS⟩
            rw [h1, hcount_u]
            dsimp only
            split_ifs with hiS
            · rcases Finset.mem_map.mp hiS with ⟨j, hj, rfl⟩
              have hj_in : j ∈ lowSupp m := hlow_eq ▸ hj
              have hpos : 1 ≤ Multiset.count j.castSucc (m : Multiset (Fin (r + 1))) :=
                Multiset.count_pos.mpr (Sym.mem_coe.mpr (Finset.mem_filter.mp hj_in).2)
              have hne1 := hcond j.castSucc (by simp)
              change Multiset.count j.castSucc (m : Multiset (Fin (r + 1))) - 2 + 2 =
                Multiset.count j.castSucc (m : Multiset (Fin (r + 1)))
              omega
            · omega
          · have hi_notS : i ∉ S' := fun h ↦ hiTS (Finset.mem_insert_of_mem h)
            have hi_lt : i.val + 1 < r + 1 := by
              have := i.isLt
              have hne : i ≠ Fin.last r := fun h ↦ hiTS (h ▸ Finset.mem_insert_self _ _)
              have hv : i.val ≠ r := fun h ↦ hne (Fin.ext h)
              omega
            have hm0 : Multiset.count i (m : Multiset (Fin (r + 1))) = 0 := by
              by_contra hpos
              have hmem : i ∈ m :=
                Sym.mem_coe.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hpos))
              let j : Fin r := ⟨i.val, by omega⟩
              have hj_eq : j.castSucc = i := Fin.ext rfl
              have hj_low : j ∈ lowSupp m :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq ▸ hmem⟩
              exact hi_notS (hj_eq ▸ Finset.mem_map_of_mem Fin.castSuccEmb (hlow_eq ▸ hj_low))
            have hu0 : Multiset.count i (u_m.map Subtype.val) = 0 :=
              Multiset.count_eq_zero.mpr fun hm' ↦ by
                rcases Multiset.mem_map.mp hm' with ⟨y, _, rfl⟩; exact hiTS y.2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_notS), hm0, hu0]
        have hcard_u : Multiset.card u_m = r + 1 - 2 * S.card := by
          have hc := congrArg Multiset.card hadd
          rw [Multiset.card_add, Multiset.card_map, hbase_card, Sym.card_coe] at hc; omega
        exact ⟨Sym.mk u_m hcard_u, Finset.mem_univ _,
          Sym.ext (by simpa [Sym.coe_mk] using hadd)⟩)
  rw [Finset.sum_congr rfl hfib]
  have hcard_range : ∀ S ∈ SmallSets, S.card ∈ Finset.range ((r + 1) / 2 + 1) := fun S hS ↦ by
    have := (Finset.mem_filter.mp hS).2
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hcard_range,
    perfectLatticeCount_eq_sum_choose_sub hn]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ r + 1 := by rw [Finset.mem_range] at hk; omega
  have hset : SmallSets.filter (fun S ↦ S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin r)) := by
    ext S; simp only [SmallSets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  rw [Finset.sum_congr hset (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### Proposition 3.14: asymptotic approximation and consecutive ratio limit -/

private lemma tendsto_sqrt_succ_div_nat :
    Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (((m + 1 : ℕ) : ℝ) / (m : ℝ))) Filter.atTop (𝓝 1) := by
  have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (m : ℝ)) Filter.atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h0
  have h1 : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (𝓝 1) := by
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hm_ne]
  exact (((Real.continuous_sqrt.tendsto 1).comp h1).congr fun _ ↦ rfl).trans_eq
    (congrArg 𝓝 Real.sqrt_one)

/-- **Consecutive ratio limit:** $\lim_{n \to \infty} \frac{a_{n + 1}}{a_n} = 3$. -/
theorem tendsto_perfectLatticeCount_succ_div :
    Filter.Tendsto
      (fun n : ℕ ↦ (perfectLatticeCount (n + 1) : ℝ) / (perfectLatticeCount n : ℝ))
      Filter.atTop (𝓝 3) := by
  have hM_div_C : Filter.Tendsto
      (fun m : ℕ ↦ (motzkinPrefixCount m : ℝ) / (Nat.centralTrinomial m : ℝ))
      Filter.atTop (𝓝 2) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
      Nat.tendsto_centralTrinomial_succ_div).div_const 2
    rw [show ((1 : ℝ) + 3) / 2 = 2 by norm_num] at h
    refine h.congr fun m ↦ ?_
    have h2M : (2 : ℝ) * (motzkinPrefixCount m : ℝ) =
        (Nat.centralTrinomial m : ℝ) + (Nat.centralTrinomial (m + 1) : ℝ) := by
      exact_mod_cast two_mul_motzkinPrefixCount m
    have hC : (Nat.centralTrinomial m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralTrinomial_ne_zero m)
    field_simp [hC]; linarith
  have hshift : Filter.Tendsto
      (fun m : ℕ ↦ (perfectLatticeCount (m + 1 + 1) : ℝ) / (perfectLatticeCount (m + 1) : ℝ))
      Filter.atTop (𝓝 3) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hM_div_C
    have h2 := (h1.mul Nat.tendsto_centralTrinomial_succ_div).div hM_div_C
      (by norm_num : (2 : ℝ) ≠ 0)
    rw [show (2 * 3 : ℝ) / 2 = 3 by norm_num] at h2
    refine h2.congr fun m ↦ ?_
    simp only [perfectLatticeCount_succ]
    have hC0 : (Nat.centralTrinomial m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralTrinomial_ne_zero m)
    have hC1 : (Nat.centralTrinomial (m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralTrinomial_ne_zero (m + 1))
    have hMm : (motzkinPrefixCount m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (motzkinPrefixCount_pos m).ne'
    dsimp only [Pi.div_apply]; field_simp [hC0, hC1, hMm]
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Normalized asymptotic ratio limit for OEIS A005773:**
$\lim_{n \to \infty} \frac{a_n}{3^{n - 1 / 2} / \sqrt{\pi n}} = 1$. -/
theorem tendsto_perfectLatticeCount_div_asymptotic :
    Filter.Tendsto
      (fun n : ℕ ↦
        (perfectLatticeCount n : ℝ) /
          ((3 : ℝ) ^ ((n : ℝ) - 1 / 2) / Real.sqrt (Real.pi * (n : ℝ))))
      Filter.atTop (𝓝 1) := by
  have hC0 := Nat.tendsto_sqrt_mul_centralTrinomial_div_three_pow
  have hC1 := (tendsto_add_atTop_iff_nat 1).mpr hC0
  have hcomb := (((hC0.mul tendsto_sqrt_succ_div_nat).const_mul (1 / 3 : ℝ)).add hC1).const_mul
    (Real.sqrt 3 * Real.sqrt Real.pi / 2)
  have hlim : (Real.sqrt 3 * Real.sqrt Real.pi / 2) *
      ((1 / 3 : ℝ) * (Real.sqrt 3 / (2 * Real.sqrt Real.pi) * 1) +
        Real.sqrt 3 / (2 * Real.sqrt Real.pi)) = 1 := by
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [hlim] at hcomb
  have hshift : Filter.Tendsto
      (fun m : ℕ ↦
        (perfectLatticeCount (m + 1) : ℝ) /
          ((3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ))))
      Filter.atTop (𝓝 1) := by
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h2M : (2 : ℝ) * (motzkinPrefixCount m : ℝ) =
        (Nat.centralTrinomial m : ℝ) + (Nat.centralTrinomial (m + 1) : ℝ) := by
      exact_mod_cast two_mul_motzkinPrefixCount m
    have hrpow : (3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) =
        (3 : ℝ) ^ (m + 1) / Real.sqrt 3 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [perfectLatticeCount_succ, hrpow, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_div (Nat.cast_nonneg _), pow_succ (3 : ℝ) m]
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsm1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hsm, hsm1, hs3, hsp, h3m]; linarith
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Asymptotic approximation of OEIS A005773:**
$a_n \sim \frac{3^{n - 1 / 2}}{\sqrt{\pi n}}$ as $n \to \infty$. -/
theorem isEquivalent_perfectLatticeCount :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (perfectLatticeCount n : ℝ))
      (fun n : ℕ ↦ (3 : ℝ) ^ ((n : ℝ) - 1 / 2) / Real.sqrt (Real.pi * (n : ℝ))) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_perfectLatticeCount_div_asymptotic

end Papers.arxiv_2610_00775
