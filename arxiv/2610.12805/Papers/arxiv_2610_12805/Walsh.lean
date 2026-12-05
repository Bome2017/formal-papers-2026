module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Yu Lin, "A Sklar-Type Decomposition for
   Positive Binary Distributions and a Gibbs Interpretation", arXiv:2610.12805 (v1),
   https://arxiv.org/abs/2610.12805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12805.Bipartite

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.SymmDiff

/-!
# Walsh Log-Linear Expansion and Complete Coordinates of Dependence Nuclei

This module formalizes the Fourier–Walsh characters on $\{-1, +1\}^N$, their orthogonality and
inversion formula, the saturated log-linear expansion $\log p(x) = \sum_{S} J_S(p) \chi_S(x)$,
Theorem 3.1 characterizing the dependence nucleus $[p]$ via the higher-order coordinates
$\{J_S : |S| \ge 2\}$, and the tripartite conditional odds-ratio identities of Section 3.

## Main declarations

* `Papers.«arxiv-2610.12805».walshChar`: Walsh character $\chi_S(x) = \prod_{i \in S} x_i$.
* `Papers.«arxiv-2610.12805».walshChar_orthogonality` and
  `Papers.«arxiv-2610.12805».walsh_inversion`: orthogonality and Fourier–Walsh inversion on
  $\{-1, +1\}^N$.
* `Papers.«arxiv-2610.12805».walshCoeff` and
  `Papers.«arxiv-2610.12805».log_prob_eq_walsh_expansion`: Walsh log-linear coefficients $J_S(p)$
  and the saturated expansion of $\log p(x)$.
* `Papers.«arxiv-2610.12805».walshCoeff_univ_two_eq`: the bipartite identity
  $J_{12}(p) = \frac{1}{4}\log\omega(p)$.
* `Papers.«arxiv-2610.12805».complete_loglinear_coordinates`: Theorem 3.1, proving
  $p \sim q \iff \forall |S| \ge 2,\ J_S(p) = J_S(q)$.
* `Papers.«arxiv-2610.12805».condOddsRatio3` and
  `Papers.«arxiv-2610.12805».log_condOddsRatio3_eq`: conditional odds ratios
  $\omega_{12\mid u}$ and their log-linear expressions in terms of $J_{12}$ and $J_{123}$.

## Source correspondence

* Section 3.1 (`subsec:loglinear-review`, `eq:linear-reweighting`, `eq:two-body-loglinear`,
  `eq:J12-odds-ratio`, `eq:walsh-character`, `eq:walsh-loglinear-expansion`, `eq:JS-coefficient`,
  `eq:walsh-orthogonality`): Walsh characters, orthogonality, and log-linear expansion.
* Section 3.2 (`subsec:completeness-JS`, `thm:complete-loglinear-coordinates`,
  `eq:conditional-odds-ratio`, `eq:conditional-odds-J`): completeness of $\{J_S : |S| \ge 2\}$ and
  three-variable conditional odds ratios.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12805

open scoped BigOperators symmDiff

/-- Cardinality of the binary spin set $\mathbb{Z}^\times = \{+1, -1\}$ is $2$. -/
theorem card_units_int : Fintype.card ℤˣ = 2 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or s
  rw [← Finset.card_univ, huniv, Finset.card_pair (by decide)]

/-- Cardinality of the binary configuration space $\{-1, +1\}^N$ is $2^N$. -/
theorem card_binaryConfig (N : ℕ) : Fintype.card (BinaryConfig N) = 2 ^ N := by
  change Fintype.card (Fin N → ℤˣ) = 2 ^ N
  rw [Fintype.card_fun, Fintype.card_fin, card_units_int]

/-- Walsh character $\chi_S(x) = \prod_{i \in S} x_i$ for $S \subseteq \{0, \dots, N-1\}$. -/
def walshChar {N : ℕ} (S : Finset (Fin N)) (x : BinaryConfig N) : ℝ :=
  ∏ i ∈ S, spinVal (x i)

theorem walshChar_def {N : ℕ} (S : Finset (Fin N)) (x : BinaryConfig N) :
    walshChar S x = ∏ i ∈ S, spinVal (x i) := rfl

@[simp]
theorem walshChar_empty {N : ℕ} (x : BinaryConfig N) : walshChar ∅ x = 1 := by
  simp [walshChar]

@[simp]
theorem walshChar_singleton {N : ℕ} (i : Fin N) (x : BinaryConfig N) :
    walshChar {i} x = spinVal (x i) := by
  simp [walshChar]

@[simp]
theorem walshChar_sq {N : ℕ} (S : Finset (Fin N)) (x : BinaryConfig N) :
    walshChar S x ^ 2 = 1 := by
  unfold walshChar
  rw [← Finset.prod_pow]
  simp

@[simp]
theorem walshChar_mul_self {N : ℕ} (S : Finset (Fin N)) (x : BinaryConfig N) :
    walshChar S x * walshChar S x = 1 := by
  rw [← sq, walshChar_sq]

/-- Product of two Walsh characters equals the Walsh character of the symmetric difference:
$\chi_S(x) \chi_T(x) = \chi_{S \triangle T}(x)$. -/
theorem walshChar_mul_walshChar {N : ℕ} (S T : Finset (Fin N)) (x : BinaryConfig N) :
    walshChar S x * walshChar T x = walshChar (S ∆ T) x := by
  classical
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter T S).symm
  have hdS : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hdT : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter T S
  have hdST : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.2 fun i hi1 hi2 =>
    (Finset.mem_sdiff.1 hi2).2 (Finset.mem_sdiff.1 hi1).1
  have hsymm : S ∆ T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  unfold walshChar
  have hprodS : ∏ i ∈ S, spinVal (x i) =
      (∏ i ∈ S \ T, spinVal (x i)) * ∏ i ∈ S ∩ T, spinVal (x i) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union hdS
  have hprodT : ∏ i ∈ T, spinVal (x i) =
      (∏ i ∈ T \ S, spinVal (x i)) * ∏ i ∈ S ∩ T, spinVal (x i) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union hdT
  rw [hprodS, hprodT, hsymm, Finset.prod_union hdST]
  have hinter : (∏ i ∈ S ∩ T, spinVal (x i)) * (∏ i ∈ S ∩ T, spinVal (x i)) = 1 :=
    walshChar_mul_self (S ∩ T) x
  calc
    ((∏ i ∈ S \ T, spinVal (x i)) * ∏ i ∈ S ∩ T, spinVal (x i)) *
        ((∏ i ∈ T \ S, spinVal (x i)) * ∏ i ∈ S ∩ T, spinVal (x i)) =
      ((∏ i ∈ S \ T, spinVal (x i)) * ∏ i ∈ T \ S, spinVal (x i)) *
        ((∏ i ∈ S ∩ T, spinVal (x i)) * ∏ i ∈ S ∩ T, spinVal (x i)) := by ring
    _ = (∏ i ∈ S \ T, spinVal (x i)) * ∏ i ∈ T \ S, spinVal (x i) := by rw [hinter, mul_one]

/-- Sum of a nonempty Walsh character over $\{-1, +1\}^N$ vanishes. -/
theorem sum_walshChar_eq_zero {N : ℕ} {U : Finset (Fin N)} (hU : U.Nonempty) :
    ∑ x : BinaryConfig N, walshChar U x = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hU
  let flip : BinaryConfig N → BinaryConfig N := fun x => Function.update x i₀ (-x i₀)
  have hflip_inv : Function.Involutive flip := by
    intro x
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hflip_char : ∀ x : BinaryConfig N, walshChar U (flip x) = -walshChar U x := by
    intro x
    unfold walshChar
    rw [← Finset.mul_prod_erase U _ hi₀, ← Finset.mul_prod_erase U _ hi₀]
    have h0 : spinVal (flip x i₀) = -spinVal (x i₀) := by simp [flip]
    have hrest : ∏ i ∈ U.erase i₀, spinVal (flip x i) = ∏ i ∈ U.erase i₀, spinVal (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
      simp [flip, hne]
    rw [h0, hrest]
    ring
  have hsum_eq :
      ∑ x : BinaryConfig N, walshChar U (flip x) = ∑ x : BinaryConfig N, walshChar U x :=
    Fintype.sum_bijective flip hflip_inv.bijective _ _ fun _ => rfl
  have hneg :
      ∑ x : BinaryConfig N, walshChar U (flip x) = -∑ x : BinaryConfig N, walshChar U x := by
    simp_rw [hflip_char, Finset.sum_neg_distrib]
  linarith

/-- Orthogonality of Walsh characters:
$2^{-N} \sum_{x \in \{-1, +1\}^N} \chi_S(x) \chi_T(x) = \delta_{S, T}$. -/
theorem walshChar_orthogonality {N : ℕ} (S T : Finset (Fin N)) :
    (2 : ℝ)⁻¹ ^ N * ∑ x : BinaryConfig N, walshChar S x * walshChar T x =
      if S = T then 1 else 0 := by
  simp_rw [walshChar_mul_walshChar]
  split_ifs with hST
  · subst hST
    simp only [symmDiff_self, Finset.bot_eq_empty, walshChar_empty, Finset.sum_const,
      Finset.card_univ, card_binaryConfig, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    rw [← mul_pow]
    norm_num
  · have hne : (S ∆ T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hST
      ext i
      have hi := Finset.notMem_empty i
      rw [← hemp, Finset.mem_symmDiff] at hi
      tauto
    rw [sum_walshChar_eq_zero hne, mul_zero]

private theorem sum_powerset_prod {α : Type*} (s : Finset α) (a : α → ℝ) :
    ∑ t ∈ s.powerset, ∏ i ∈ t, a i = ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.prod_insert hx]
    · have hmul : ∑ t ∈ s.powerset, ∏ i ∈ insert x t, a i =
          a x * ∑ t ∈ s.powerset, ∏ i ∈ t, a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hxt : x ∉ t := fun hmem => hx (Finset.mem_powerset.1 ht hmem)
        rw [Finset.prod_insert hxt]
      rw [hmul, ih]
      ring
    · intro t₁ ht₁ t₂ ht₂ heq
      have hx₁ : x ∉ t₁ := fun hmem => hx (Finset.mem_powerset.1 ht₁ hmem)
      have hx₂ : x ∉ t₂ := fun hmem => hx (Finset.mem_powerset.1 ht₂ hmem)
      have := congrArg (fun u => u.erase x) heq
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_image] at hu2
      rcases hu2 with ⟨t, _, rfl⟩
      exact hx (Finset.mem_powerset.1 hu1 (Finset.mem_insert_self x t))

/-- Dual orthogonality over subsets $S \subseteq \{0, \dots, N-1\}$:
$2^{-N} \sum_{S} \chi_S(x) \chi_S(y) = \delta_{x, y}$. -/
theorem sum_walshChar_mul_eq {N : ℕ} (x y : BinaryConfig N) :
    (2 : ℝ)⁻¹ ^ N * ∑ S : Finset (Fin N), walshChar S x * walshChar S y =
      if x = y then 1 else 0 := by
  have hprod : ∑ S : Finset (Fin N), walshChar S x * walshChar S y =
      ∏ i : Fin N, (1 + spinVal (x i * y i)) := by
    have h1 : ∑ S : Finset (Fin N), walshChar S x * walshChar S y =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset, ∏ i ∈ S, spinVal (x i * y i) := by
      simp only [Finset.powerset_univ, walshChar, ← Finset.prod_mul_distrib, spinVal_mul]
    rw [h1, sum_powerset_prod]
  rw [hprod]
  split_ifs with hxy
  · subst hxy
    have h2 : ∏ i : Fin N, (1 + spinVal (x i * x i)) = (2 : ℝ) ^ N := by
      have hterm : ∀ i : Fin N, 1 + spinVal (x i * x i) = 2 := fun i => by
        simp; norm_num
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h2, ← mul_pow]
    norm_num
  · have hdiff : ∃ i : Fin N, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hdiff
    have hzero : 1 + spinVal (x i₀ * y i₀) = 0 := by
      rcases Int.units_eq_one_or (x i₀) with hx0 | hx0 <;>
        rcases Int.units_eq_one_or (y i₀) with hy0 | hy0 <;>
        simp [hx0, hy0] at hi₀ ⊢
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]

/-- Fourier–Walsh inversion formula on $\{-1, +1\}^N$: every function
$g : \{-1, +1\}^N \to \mathbb{R}$ equals its Walsh expansion. -/
theorem walsh_inversion {N : ℕ} (g : BinaryConfig N → ℝ) (x : BinaryConfig N) :
    g x = ∑ S : Finset (Fin N),
      ((2 : ℝ)⁻¹ ^ N * ∑ y : BinaryConfig N, walshChar S y * g y) * walshChar S x := by
  calc
    g x = ∑ y : BinaryConfig N, g y * (if y = x then 1 else 0) := by simp
    _ = ∑ y : BinaryConfig N,
          g y * ((2 : ℝ)⁻¹ ^ N * ∑ S : Finset (Fin N), walshChar S y * walshChar S x) := by
      simp_rw [sum_walshChar_mul_eq]
    _ = ∑ S : Finset (Fin N), ∑ y : BinaryConfig N,
          g y * ((2 : ℝ)⁻¹ ^ N * (walshChar S y * walshChar S x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ S : Finset (Fin N),
          ((2 : ℝ)⁻¹ ^ N * ∑ y : BinaryConfig N, walshChar S y * g y) * walshChar S x := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring

/-- Uniqueness of Walsh coefficients: if $g(x) = \sum_S c_S \chi_S(x)$, then
$c_S = 2^{-N} \sum_x \chi_S(x) g(x)$. -/
theorem walsh_coeff_unique {N : ℕ} {g : BinaryConfig N → ℝ} {c : Finset (Fin N) → ℝ}
    (hg : ∀ x : BinaryConfig N, g x = ∑ T : Finset (Fin N), c T * walshChar T x)
    (S : Finset (Fin N)) :
    c S = (2 : ℝ)⁻¹ ^ N * ∑ x : BinaryConfig N, walshChar S x * g x := by
  calc
    c S = ∑ T : Finset (Fin N), c T * (if S = T then 1 else 0) := by simp
    _ = ∑ T : Finset (Fin N),
          c T * ((2 : ℝ)⁻¹ ^ N * ∑ x : BinaryConfig N, walshChar S x * walshChar T x) := by
      simp_rw [walshChar_orthogonality]
    _ = (2 : ℝ)⁻¹ ^ N * ∑ x : BinaryConfig N,
          ∑ T : Finset (Fin N), c T * (walshChar S x * walshChar T x) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    _ = (2 : ℝ)⁻¹ ^ N * ∑ x : BinaryConfig N, walshChar S x * g x := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hg x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring

/-- Walsh log-linear coefficient
$J_S(p) = 2^{-N} \sum_{x \in \{-1, +1\}^N} \chi_S(x) \log p(x)$. -/
noncomputable def walshCoeff {N : ℕ} (p : PMF (BinaryConfig N)) (S : Finset (Fin N)) : ℝ :=
  (2 : ℝ)⁻¹ ^ N * ∑ x : BinaryConfig N, walshChar S x * Real.log (prob p x)

theorem walshCoeff_def {N : ℕ} (p : PMF (BinaryConfig N)) (S : Finset (Fin N)) :
    walshCoeff p S = (2 : ℝ)⁻¹ ^ N * ∑ x : BinaryConfig N, walshChar S x * Real.log (prob p x) :=
  rfl

/-- Saturated Walsh log-linear expansion $\log p(x) = \sum_{S \subseteq \{0, \dots, N-1\}}
J_S(p) \chi_S(x)$. -/
theorem log_prob_eq_walsh_expansion {N : ℕ} (p : PMF (BinaryConfig N)) (x : BinaryConfig N) :
    Real.log (prob p x) = ∑ S : Finset (Fin N), walshCoeff p S * walshChar S x :=
  walsh_inversion (fun y => Real.log (prob p y)) x

/-- Explicit two-body log-linear expansion (`eq:two-body-loglinear`):
$\log p(s, t) = J_\varnothing + J_1 s + J_2 t + J_{12} s t$. -/
theorem log_prob_two_body_expansion (p : PMF (BinaryConfig 2)) (s t : ℤˣ) :
    Real.log (prob p (config2 s t)) =
      walshCoeff p ∅ + walshCoeff p {0} * spinVal s + walshCoeff p {1} * spinVal t +
        walshCoeff p Finset.univ * (spinVal s * spinVal t) := by
  rw [log_prob_eq_walsh_expansion]
  have huniv2 : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
    decide
  rw [huniv2]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, walshChar_empty, walshChar_singleton, walshChar_singleton]
  have hpair : walshChar (Finset.univ : Finset (Fin 2)) (config2 s t) =
      spinVal s * spinVal t := by
    have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [walshChar_def, h01, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      config2_zero, config2_one]
  rw [hpair, config2_zero, config2_one]
  ring

/-- Bipartite log-linear identity $J_{12}(p) = \frac{1}{4}\log\omega(p)$. -/
theorem walshCoeff_univ_two_eq {p : PMF (BinaryConfig 2)} (hp : IsPositiveTable p) :
    walshCoeff p Finset.univ = (1 / 4) * Real.log (oddsRatio p) := by
  have hPP : 0 < pPP p := hp.prob_pos _
  have hPM : 0 < pPM p := hp.prob_pos _
  have hMP : 0 < pMP p := hp.prob_pos _
  have hMM : 0 < pMM p := hp.prob_pos _
  have hlog_odds : Real.log (oddsRatio p) =
      Real.log (pPP p) + Real.log (pMM p) - Real.log (pPM p) - Real.log (pMP p) := by
    rw [oddsRatio_def]
    rw [Real.log_div (mul_pos hPP hMM).ne' (mul_pos hPM hMP).ne',
      Real.log_mul hPP.ne' hMM.ne', Real.log_mul hPM.ne' hMP.ne']
    ring
  rw [walshCoeff_def, sum_binaryConfig2, hlog_odds]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i; fin_cases i <;> simp
  simp only [huniv, walshChar, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    config2_zero, config2_one, spinVal_one, spinVal_neg_one, pPP_def, pPM_def, pMP_def, pMM_def]
  ring

/-- Logarithmic difference under local positive reweighting (`eq:log-reweighting`,
`eq:linear-reweighting`): $\log q(x) - \log p(x) = c + \sum_i b_i x_i$ with
$b_i = \frac{1}{2}(\log f_i(+1) - \log f_i(-1))$. -/
theorem log_reweightTable_sub {N : ℕ} (p : PMF (BinaryConfig N)) (hp : IsPositiveTable p)
    (f : Fin N → ℤˣ → ℝ) (hf : ∀ i s, 0 < f i s) (x : BinaryConfig N) :
    Real.log (prob (reweightTable p hp f hf) x) - Real.log (prob p x) =
      (-Real.log (reweightPartition p f) +
          ∑ i : Fin N, (Real.log (f i 1) + Real.log (f i (-1))) / 2) +
        ∑ i : Fin N, ((Real.log (f i 1) - Real.log (f i (-1))) / 2) * spinVal (x i) := by
  have hZ : 0 < reweightPartition p f := reweightPartition_pos hp hf
  rw [prob_reweightTable,
    Real.log_div (mul_pos (hp.prob_pos x) (Finset.prod_pos fun i _ => hf i (x i))).ne' hZ.ne',
    Real.log_mul (hp.prob_pos x).ne' (Finset.prod_pos fun i _ => hf i (x i)).ne',
    Real.log_prod fun i _ => (hf i (x i)).ne']
  have haff : ∀ i : Fin N, Real.log (f i (x i)) =
      (Real.log (f i 1) + Real.log (f i (-1))) / 2 +
        ((Real.log (f i 1) - Real.log (f i (-1))) / 2) * spinVal (x i) := fun i =>
    units_affine_decomp (fun s => Real.log (f i s)) (x i)
  simp_rw [haff, Finset.sum_add_distrib]
  ring

/-- Invariance of higher-order Walsh coefficients $J_S$ ($|S| \ge 2$) under local positive
reweighting. -/
theorem walshCoeff_reweightTable_of_two_le {N : ℕ} (p : PMF (BinaryConfig N))
    (hp : IsPositiveTable p) (f : Fin N → ℤˣ → ℝ) (hf : ∀ i s, 0 < f i s)
    {S : Finset (Fin N)} (hS : 2 ≤ S.card) :
    walshCoeff (reweightTable p hp f hf) S = walshCoeff p S := by
  have hZ : 0 < reweightPartition p f := reweightPartition_pos hp hf
  have hlog : ∀ x : BinaryConfig N,
      Real.log (prob (reweightTable p hp f hf) x) =
        Real.log (prob p x) - Real.log (reweightPartition p f) +
          ∑ i : Fin N, Real.log (f i (x i)) := by
    intro x
    rw [prob_reweightTable,
      Real.log_div (mul_pos (hp.prob_pos x) (Finset.prod_pos fun i _ => hf i (x i))).ne' hZ.ne',
      Real.log_mul (hp.prob_pos x).ne' (Finset.prod_pos fun i _ => hf i (x i)).ne',
      Real.log_prod fun i _ => (hf i (x i)).ne']
    ring
  have hS_ne_empty : S ≠ ∅ := by
    intro h0; simp [h0] at hS
  have hS_ne_singleton : ∀ i : Fin N, S ≠ {i} := by
    intro i hi; simp [hi] at hS
  have horth_const : ∑ x : BinaryConfig N, walshChar S x = 0 :=
    sum_walshChar_eq_zero (Finset.nonempty_iff_ne_empty.2 hS_ne_empty)
  have horth_single : ∀ i : Fin N, ∑ x : BinaryConfig N, walshChar S x * spinVal (x i) = 0 := by
    intro i
    have h1 : (2 : ℝ)⁻¹ ^ N * ∑ x : BinaryConfig N, walshChar S x * walshChar {i} x = 0 := by
      rw [walshChar_orthogonality, ite_eq_right (hS_ne_singleton i)]
    simp only [walshChar_singleton] at h1
    have hpow : ((2 : ℝ)⁻¹ ^ N) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h1).resolve_left hpow
  rw [walshCoeff_def, walshCoeff_def]
  congr 1
  simp_rw [hlog, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm1 : ∑ x : BinaryConfig N, walshChar S x * Real.log (reweightPartition p f) = 0 := by
    rw [← Finset.sum_mul, horth_const, zero_mul]
  have hterm2 : ∑ x : BinaryConfig N, walshChar S x * ∑ i : Fin N, Real.log (f i (x i)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have haff : ∀ x : BinaryConfig N, walshChar S x * Real.log (f i (x i)) =
        ((Real.log (f i 1) + Real.log (f i (-1))) / 2) * walshChar S x +
          ((Real.log (f i 1) - Real.log (f i (-1))) / 2) *
            (walshChar S x * spinVal (x i)) := by
      intro x
      rw [units_affine_decomp (fun s => Real.log (f i s)) (x i)]
      ring
    simp_rw [haff, Finset.sum_add_distrib, ← Finset.mul_sum, horth_const, horth_single, mul_zero,
      add_zero]
  rw [hterm1, hterm2, sub_zero, add_zero]

/-- Theorem 3.1 (Complete log-linear coordinates of the dependence nucleus): two strictly positive
binary probability tables $p$ and $q$ belong to the same local-reweighting equivalence class
$p \sim q$ if and only if $J_S(p) = J_S(q)$ for every subset $S$ with $|S| \ge 2$. -/
theorem complete_loglinear_coordinates {N : ℕ} {p q : PMF (BinaryConfig N)}
    (hp : IsPositiveTable p) (hq : IsPositiveTable q) :
    LocalReweightRel p q ↔
      ∀ S : Finset (Fin N), 2 ≤ S.card → walshCoeff p S = walshCoeff q S := by
  constructor
  · rintro ⟨_, _, f, hf, rfl⟩ S hS
    exact (walshCoeff_reweightTable_of_two_le p hp f hf hS).symm
  · intro hJ
    let c : ℝ := walshCoeff q ∅ - walshCoeff p ∅
    let b : Fin N → ℝ := fun i => walshCoeff q {i} - walshCoeff p {i}
    have hdiff : ∀ x : BinaryConfig N,
        Real.log (prob q x) - Real.log (prob p x) = c + ∑ i : Fin N, b i * spinVal (x i) := by
      intro x
      rw [log_prob_eq_walsh_expansion q x, log_prob_eq_walsh_expansion p x,
        ← Finset.sum_sub_distrib]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin N)))
        (fun S => 2 ≤ S.card)
        (fun S => walshCoeff q S * walshChar S x - walshCoeff p S * walshChar S x)).symm
      rw [hsplit]
      have hhi : ∑ S : Finset (Fin N) with 2 ≤ S.card,
          (walshCoeff q S * walshChar S x - walshCoeff p S * walshChar S x) = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        rw [Finset.mem_filter] at hS
        rw [hJ S hS.2, sub_self]
      rw [hhi, zero_add]
      have hlow_set : (Finset.univ.filter fun S : Finset (Fin N) => ¬2 ≤ S.card) =
          insert ∅ ((Finset.univ : Finset (Fin N)).image singleton) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · intro hlt
          have hcases : S.card = 0 ∨ S.card = 1 := by omega
          rcases hcases with h0 | h1
          · exact Or.inl (Finset.card_eq_zero.1 h0)
          · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
            exact Or.inr ⟨i, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩) <;> simp
      rw [hlow_set, Finset.sum_insert]
      · rw [Finset.sum_image]
        · simp [c, b, sub_mul]
        · intro i _ j _ hij
          exact Finset.singleton_injective hij
      · simp
    let f : Fin N → ℤˣ → ℝ := fun i s => Real.exp (b i * spinVal s)
    have hf : ∀ i s, 0 < f i s := fun i s => Real.exp_pos _
    have hq_unnorm : ∀ x : BinaryConfig N,
        prob q x = Real.exp c * (prob p x * ∏ i : Fin N, f i (x i)) := by
      intro x
      have hlogq : Real.log (prob q x) =
          Real.log (prob p x) + c + ∑ i : Fin N, b i * spinVal (x i) := by
        linarith [hdiff x]
      calc
        prob q x = Real.exp (Real.log (prob q x)) := (Real.exp_log (hq.prob_pos x)).symm
        _ = Real.exp (Real.log (prob p x) + c + ∑ i : Fin N, b i * spinVal (x i)) := by rw [hlogq]
        _ = Real.exp c * (Real.exp (Real.log (prob p x)) *
              Real.exp (∑ i : Fin N, b i * spinVal (x i))) := by
          rw [Real.exp_add, Real.exp_add]; ring
        _ = Real.exp c * (prob p x * ∏ i : Fin N, f i (x i)) := by
          rw [Real.exp_log (hp.prob_pos x), Real.exp_sum]
    have hZ_eq : Real.exp c * reweightPartition p f = 1 := by
      calc
        Real.exp c * reweightPartition p f =
          ∑ x : BinaryConfig N, Real.exp c * (prob p x * ∏ i : Fin N, f i (x i)) := by
          rw [reweightPartition_def, Finset.mul_sum]
        _ = ∑ x : BinaryConfig N, prob q x := by simp_rw [← hq_unnorm]
        _ = 1 := sum_prob q
    refine ⟨hp, hq, f, hf, ?_⟩
    apply pmf_ext_prob
    intro x
    rw [prob_reweightTable, hq_unnorm]
    have hexp_eq : Real.exp c = (reweightPartition p f)⁻¹ :=
      eq_inv_of_mul_eq_one_left hZ_eq
    rw [hexp_eq, inv_mul_eq_div]

/-- Construct a tripartite binary configuration $(s, t, u) \in \{-1, +1\}^3$. -/
def config3 (s t u : ℤˣ) : BinaryConfig 3 :=
  fun i => if i = 0 then s else if i = 1 then t else u

@[simp]
theorem config3_zero (s t u : ℤˣ) : config3 s t u 0 = s := rfl

@[simp]
theorem config3_one (s t u : ℤˣ) : config3 s t u 1 = t := rfl

@[simp]
theorem config3_two (s t u : ℤˣ) : config3 s t u 2 = u := rfl

private theorem sum_fin3_subsets (g : Finset (Fin 3) → ℝ) :
    ∑ S : Finset (Fin 3), g S =
      g ∅ + g {0} + g {1} + g {2} + g {0, 1} + g {0, 2} + g {1, 2} + g {0, 1, 2} := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private theorem walshChar_pair_01 (x : BinaryConfig 3) :
    walshChar {0, 1} x = spinVal (x 0) * spinVal (x 1) := by
  simp [walshChar, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]

private theorem walshChar_pair_02 (x : BinaryConfig 3) :
    walshChar {0, 2} x = spinVal (x 0) * spinVal (x 2) := by
  simp [walshChar, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]

private theorem walshChar_pair_12 (x : BinaryConfig 3) :
    walshChar {1, 2} x = spinVal (x 1) * spinVal (x 2) := by
  simp [walshChar, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]

private theorem walshChar_triple_012 (x : BinaryConfig 3) :
    walshChar {0, 1, 2} x = spinVal (x 0) * spinVal (x 1) * spinVal (x 2) := by
  have h012 : ({0, 1, 2} : Finset (Fin 3)) = insert 0 ({1, 2} : Finset (Fin 3)) := rfl
  rw [walshChar, h012, Finset.prod_insert (by decide), Finset.prod_pair (by decide), mul_assoc]

/-- Conditional odds ratio $\omega_{12 \mid u} = \frac{p(+,+,u) p(-,-,u)}{p(+,-,u) p(-,+,u)}$
of spins $0$ and $1$ given $X_2 = u \in \{-1, +1\}$. -/
noncomputable def condOddsRatio3 (p : PMF (BinaryConfig 3)) (u : ℤˣ) : ℝ :=
  (prob p (config3 1 1 u) * prob p (config3 (-1) (-1) u)) /
    (prob p (config3 1 (-1) u) * prob p (config3 (-1) 1 u))

/-- Log-linear identity $\log \omega_{12 \mid u} = 4(J_{12} + u J_{123})$ for a strictly positive
tripartite binary table. -/
theorem log_condOddsRatio3_eq {p : PMF (BinaryConfig 3)} (hp : IsPositiveTable p) (u : ℤˣ) :
    Real.log (condOddsRatio3 p u) =
      4 * (walshCoeff p {0, 1} + spinVal u * walshCoeff p {0, 1, 2}) := by
  have h1 : 0 < prob p (config3 1 1 u) := hp.prob_pos _
  have h2 : 0 < prob p (config3 (-1) (-1) u) := hp.prob_pos _
  have h3 : 0 < prob p (config3 1 (-1) u) := hp.prob_pos _
  have h4 : 0 < prob p (config3 (-1) 1 u) := hp.prob_pos _
  have hlog : Real.log (condOddsRatio3 p u) =
      Real.log (prob p (config3 1 1 u)) + Real.log (prob p (config3 (-1) (-1) u)) -
        Real.log (prob p (config3 1 (-1) u)) - Real.log (prob p (config3 (-1) 1 u)) := by
    dsimp [condOddsRatio3]
    rw [Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne',
      Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne']
    ring
  rw [hlog, log_prob_eq_walsh_expansion p (config3 1 1 u),
    log_prob_eq_walsh_expansion p (config3 (-1) (-1) u),
    log_prob_eq_walsh_expansion p (config3 1 (-1) u),
    log_prob_eq_walsh_expansion p (config3 (-1) 1 u)]
  simp_rw [sum_fin3_subsets, walshChar_empty, walshChar_singleton, walshChar_pair_01,
    walshChar_pair_02, walshChar_pair_12, walshChar_triple_012, config3_zero, config3_one,
    config3_two, spinVal_one, spinVal_neg_one]
  ring

/-- Pairwise interaction $J_{12} = \frac{1}{8}(\log \omega_{12\mid +1} + \log \omega_{12\mid -1})$
recovered from conditional odds ratios. -/
theorem walshCoeff_pair_eq_condOddsRatio3 {p : PMF (BinaryConfig 3)} (hp : IsPositiveTable p) :
    walshCoeff p {0, 1} =
      (1 / 8) * (Real.log (condOddsRatio3 p 1) + Real.log (condOddsRatio3 p (-1))) := by
  rw [log_condOddsRatio3_eq hp 1, log_condOddsRatio3_eq hp (-1)]
  simp only [spinVal_one, spinVal_neg_one]
  ring

/-- Three-body interaction
$J_{123} = \frac{1}{8}(\log \omega_{12\mid +1} - \log \omega_{12\mid -1})$
recovered from conditional odds ratios. -/
theorem walshCoeff_triple_eq_condOddsRatio3 {p : PMF (BinaryConfig 3)} (hp : IsPositiveTable p) :
    walshCoeff p {0, 1, 2} =
      (1 / 8) * (Real.log (condOddsRatio3 p 1) - Real.log (condOddsRatio3 p (-1))) := by
  rw [log_condOddsRatio3_eq hp 1, log_condOddsRatio3_eq hp (-1)]
  simp only [spinVal_one, spinVal_neg_one]
  ring

end Papers.arxiv_2610_12805
