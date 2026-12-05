module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang, "Exact Online Rank Recycling
   in Floyd's Uniform Subset Sampler", arXiv:2607.14302, https://arxiv.org/abs/2607.14302.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang,
"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler",
arXiv:2607.14302 (v1), https://arxiv.org/abs/2607.14302.
Original paper copyright (c) 2026 Yingqi Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2607.14302/README.md.
-/

public import Papers.arxiv_2607_14302.FloydBijection
public import Papers.arxiv_2607_14302.UniformState

/-!
# Combinatorial Entropy Accounting, Divisible Product Bijection, and Non-Overflow Bounds

This module formalizes Section 5 (`\ref{sec:entropy}`) and Section 6 (`\ref{sec:implementation}`,
Item 2, Equation 23) of Yingqi Zhang, *"Exact Online Rank Recycling in Floyd's Uniform Subset
Sampler"* (`arXiv:2607.14302v1`):

1. **Section 5 — Combinatorial entropy accounting (Equations 18–20)**:
   * Product of the $k$ Floyd draw ranges $n - k + 1, \ldots, n$ equals the falling factorial
     $P(n, k) = \mathrm{descFactorial}\, n\, k$ (`prod_Icc_floydRange_eq_descFactorial`,
     `prod_range_floydRange_eq_descFactorial`).
   * Product of the recycled rank radices $1, \ldots, k$ equals $k!$
     (`prod_Icc_rankRadix_eq_factorial`, `prod_range_rankRadix_eq_factorial`).
   * Net combinatorial state-space factor $P(n, k) / k! = \binom{n}{k} = \binom{n}{m}$ for
     $k = \min(m, n - m)$ (Equation 19, `descFactorial_div_factorial_eq_choose`,
     `choose_min_sub_eq_choose`, `netCombinationFactor_eq_choose`).
   * Logarithmic subset-entropy identity
     $\sum_{r=1}^k \log_2 \frac{n - k + r}{r} = \log_2 \binom{n}{k} = H_{n,k}$ (Equation 20,
     `sum_logb_floydRatio_eq_subsetEntropy`, `sum_logb_floydRatio_min_eq_subsetEntropy`).

2. **Section 5 — Exact divisible global product bijection (Equation 21)**:
   * Round-local divisible step equivalence `divisibleFloydRoundEquiv` between
     `kSubsets j (r - 1) × Fin M` and `kSubsets (j + 1) r × Fin (r * (M / (j + 1)))`
     when $(j + 1) \mid M$.
   * Executable no-rejection / divisible Floyd sampler (`divisibleFloydStep`, `divisibleFloydRun`,
     `divisibleFloydSample`) and multi-round product bijections (`floydMultiRoundEquiv`,
     `divisibleFloydRunEquiv`, `exactGlobalProductEquiv`, `exactGlobalProductDecompEquiv`,
     `divisibleFloydSampleEquiv`).

3. **Section 6 — Finite-width $W$-bit modulus non-overflow bounds (Item 2, Equation 23)**:
   * `round_le_floydRange`, `floydRange_eq_sub_add`, `recycledModulus_le_workingModulus`,
     `recycledModulus_lt_two_pow`, `recycledState_lt_recycledModulus`, and
     `recycledState_lt_two_pow`.

## Main declarations

* `Papers.arxiv_2607_14302.prod_Icc_floydRange_eq_descFactorial`,
  `Papers.arxiv_2607_14302.prod_range_floydRange_eq_descFactorial`: product of Floyd draw ranges
  equals $P(n, k)$.
* `Papers.arxiv_2607_14302.prod_Icc_rankRadix_eq_factorial`,
  `Papers.arxiv_2607_14302.prod_range_rankRadix_eq_factorial`: product of recycled rank radices
  equals $k!$.
* `Papers.arxiv_2607_14302.descFactorial_div_factorial_eq_choose`,
  `Papers.arxiv_2607_14302.choose_min_sub_eq_choose`,
  `Papers.arxiv_2607_14302.netCombinationFactor_eq_choose`: Equation 19.
* `Papers.arxiv_2607_14302.sum_logb_floydRatio_eq_subsetEntropy`,
  `Papers.arxiv_2607_14302.sum_logb_floydRatio_min_eq_subsetEntropy`: Equation 20.
* `Papers.arxiv_2607_14302.divisibleFloydRoundEquiv`,
  `Papers.arxiv_2607_14302.floydMultiRoundEquiv`,
  `Papers.arxiv_2607_14302.divisibleFloydRunEquiv`,
  `Papers.arxiv_2607_14302.exactGlobalProductEquiv`,
  `Papers.arxiv_2607_14302.exactGlobalProductDecompEquiv`: Equation 21.
* `Papers.arxiv_2607_14302.divisibleFloydStep`,
  `Papers.arxiv_2607_14302.divisibleFloydLoop`,
  `Papers.arxiv_2607_14302.divisibleFloydRun`,
  `Papers.arxiv_2607_14302.divisibleFloydSample`,
  `Papers.arxiv_2607_14302.divisibleFloydSampleEquiv`: executable divisible Floyd sampler and
  its product bijection.
* `Papers.arxiv_2607_14302.round_le_floydRange`,
  `Papers.arxiv_2607_14302.floydRange_eq_sub_add`,
  `Papers.arxiv_2607_14302.recycledModulus_le_workingModulus`,
  `Papers.arxiv_2607_14302.recycledModulus_lt_two_pow`,
  `Papers.arxiv_2607_14302.recycledState_lt_recycledModulus`,
  `Papers.arxiv_2607_14302.recycledState_lt_two_pow`: Section 6 Item 2 (Equation 23).

## Source correspondence

* Section 5 (`\label{sec:entropy}`), Equations (18)–(21) (`\label{eq:net-combination-factor}`,
  `\label{eq:exact-global-product}`).
* Section 6 (`\label{sec:implementation}`), Item 2, Equation (23).
-/

public section

namespace Papers.arxiv_2607_14302

/-! ### Section 5: Combinatorial entropy accounting (Equations 18–20) -/

/-- For any base offset $b$ and round count $r$, the product of the shifted ranges
$b + 1, b + 2, \ldots, b + r$ indexed over `Finset.range r` equals $(b + r)^{\underline{r}}$. -/
theorem prod_range_add_floydRange_eq_descFactorial (b r : ℕ) :
    ∏ i ∈ Finset.range r, (b + 1 + i) = (b + r).descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    have hsucc : (b + (r + 1)).descFactorial (r + 1) =
        (b + r + 1) * (b + r).descFactorial r := by
      simpa [Nat.add_assoc] using Nat.succ_descFactorial_succ (b + r) r
    rw [hsucc]
    ring

/-- Product of the $k$ Floyd draw ranges $n - k + 1, n - k + 2, \ldots, n$ indexed over
`Finset.range k` equals the falling factorial $P(n, k) = n^{\underline{k}}$ for $k \le n$
(Section 5, Equation 18). -/
theorem prod_range_floydRange_eq_descFactorial {n k : ℕ} (hk : k ≤ n) :
    ∏ i ∈ Finset.range k, (n - k + 1 + i) = n.descFactorial k := by
  have h := prod_range_add_floydRange_eq_descFactorial (n - k) k
  rwa [Nat.sub_add_cancel hk] at h

/-- Helper relating products over `Finset.Icc 1 r` and `Finset.range r` via $i \mapsto i + 1$. -/
private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (r : ℕ) :
    ∏ j ∈ Finset.Icc 1 r, f j = ∏ i ∈ Finset.range r, f (i + 1) := by
  refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    congr 1
    omega

/-- Reindex a sum over `Finset.Icc 1 r` to a sum over `Finset.range r` via $i \mapsto i + 1$. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, f j = ∑ i ∈ Finset.range r, f (i + 1) := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    congr 1
    omega

/-- Product of the $k$ Floyd draw ranges $n - k + 1, n - k + 2, \ldots, n$ indexed over
$r \in \{1, \ldots, k\}$ equals the falling factorial $P(n, k) = n^{\underline{k}}$ for $k \le n$
(Section 5, Equation 18). -/
theorem prod_Icc_floydRange_eq_descFactorial {n k : ℕ} (hk : k ≤ n) :
    ∏ r ∈ Finset.Icc 1 k, (n - k + r) = n.descFactorial k := by
  rw [prod_Icc_one_eq_prod_range (fun r ↦ n - k + r) k]
  have hcongr : (∏ i ∈ Finset.range k, (n - k + (i + 1))) =
      ∏ i ∈ Finset.range k, (n - k + 1 + i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    omega
  rw [hcongr, prod_range_floydRange_eq_descFactorial hk]

/-- Product of the recycled rank radices $1, 2, \ldots, k$ indexed over `Finset.range k` equals
$k!$ (Section 5). -/
theorem prod_range_rankRadix_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.range k, (i + 1) = k.factorial := by
  simp

/-- Product of the recycled rank radices $1, 2, \ldots, k$ indexed over $r \in \{1, \ldots, k\}$
equals $k!$ (Section 5). -/
theorem prod_Icc_rankRadix_eq_factorial (k : ℕ) :
    ∏ r ∈ Finset.Icc 1 k, r = k.factorial := by
  rw [prod_Icc_one_eq_prod_range (fun r ↦ r) k]
  exact prod_range_rankRadix_eq_factorial k

/-- First equality of Equation 19 (`\label{eq:net-combination-factor}`): the net state-space factor
consumed by $k$ rounds of the combinatorial layer is $P(n, k) / k! = \binom{n}{k}$. -/
theorem descFactorial_div_factorial_eq_choose (n k : ℕ) :
    n.descFactorial k / k.factorial = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Second equality of Equation 19 (`\label{eq:net-combination-factor}`): for $k = \min(m, n - m)$
and $m \le n$, $\binom{n}{k} = \binom{n}{m}$. -/
theorem choose_min_sub_eq_choose {n m : ℕ} (hm : m ≤ n) :
    n.choose (min m (n - m)) = n.choose m := by
  rcases min_cases m (n - m) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, Nat.choose_symm hm]

/-- Equation 19 (`\label{eq:net-combination-factor}`): for $k = \min(m, n - m)$ and $m \le n$, the
net state-space factor consumed by the combinatorial layer is $P(n, k) / k! = \binom{n}{m}$. -/
theorem netCombinationFactor_eq_choose {n m : ℕ} (hm : m ≤ n) :
    n.descFactorial (min m (n - m)) / (min m (n - m)).factorial = n.choose m := by
  rw [descFactorial_div_factorial_eq_choose, choose_min_sub_eq_choose hm]

/-- Equation 20 (Section 5): the sum of per-round net logarithmic bit costs
$\sum_{r=1}^k \log_2 \frac{n - k + r}{r}$ equals the subset entropy
$H_{n,k} = \log_2 \binom{n}{k}$ for $k \le n$. -/
theorem sum_logb_floydRatio_eq_subsetEntropy {n k : ℕ} (hk : k ≤ n) :
    ∑ r ∈ Finset.Icc 1 k, Real.logb 2 ((n - k + r : ℝ) / (r : ℝ)) = subsetEntropy n k := by
  have hcast_num : ∀ r : ℕ, (n - k + r : ℝ) = ((n - k + r : ℕ) : ℝ) := by
    intro r
    rw [Nat.cast_add, Nat.cast_sub hk]
  have hpos_num : ∀ r ∈ Finset.Icc 1 k, (0 : ℝ) < (n - k + r : ℝ) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [hcast_num]
    have : 0 < n - k + r := by omega
    exact_mod_cast this
  have hpos_den : ∀ r ∈ Finset.Icc 1 k, (0 : ℝ) < (r : ℝ) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have : 0 < r := by omega
    exact_mod_cast this
  have hpos_div : ∀ r ∈ Finset.Icc 1 k, (n - k + r : ℝ) / (r : ℝ) ≠ 0 := by
    intro r hr
    exact div_ne_zero (hpos_num r hr).ne' (hpos_den r hr).ne'
  rw [← Real.logb_prod (Finset.Icc 1 k) (fun r ↦ (n - k + r : ℝ) / (r : ℝ)) hpos_div,
    Finset.prod_div_distrib]
  have hnum : (∏ r ∈ Finset.Icc 1 k, (n - k + r : ℝ)) = (n.descFactorial k : ℝ) := by
    simp_rw [hcast_num]
    rw [← Nat.cast_prod, prod_Icc_floydRange_eq_descFactorial hk]
  have hden : (∏ r ∈ Finset.Icc 1 k, (r : ℝ)) = (k.factorial : ℝ) := by
    rw [← Nat.cast_prod, prod_Icc_rankRadix_eq_factorial k]
  rw [hnum, hden, descFactorial_eq_choose_mul_factorial, Nat.cast_mul]
  have hfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_div_cancel_right₀ _ hfact_ne, subsetEntropy_def]

/-- Equation 20 specialized to $k = \min(m, n - m)$ for $m \le n$: the sum of per-round net
logarithmic bit costs equals $H_{n,m} = \log_2 \binom{n}{m}$. -/
theorem sum_logb_floydRatio_min_eq_subsetEntropy {n m : ℕ} (hm : m ≤ n) :
    ∑ r ∈ Finset.Icc 1 (min m (n - m)),
      Real.logb 2 ((n - min m (n - m) + r : ℝ) / (r : ℝ)) = subsetEntropy n m := by
  have hk : min m (n - m) ≤ n := (Nat.min_le_left m (n - m)).trans hm
  rw [sum_logb_floydRatio_eq_subsetEntropy hk, subsetEntropy_def, subsetEntropy_def,
    choose_min_sub_eq_choose hm]

/-! ### Section 5: Exact divisible global product bijection (Equation 21) -/

/-- Round-local divisible Floyd step equivalence: when $(j + 1) \mid M$ and $1 \le r$, splitting a
uniform state $z \in [M]$ by $j + 1$ via `acceptedSplitEquiv`, applying the Floyd rank bijection
`floydRankEquiv j r hr`, and merging the recycled rank digit $d \in [r]$ via `mergeDigitEquiv`
yields a bijection between $\binom{[j]}{r - 1} \times [M]$ and
$\binom{[j + 1]}{r} \times [r \cdot (M / (j + 1))]$. -/
def divisibleFloydRoundEquiv (j r M : ℕ) (hr : 1 ≤ r) (hdvd : (j + 1) ∣ M) :
    kSubsets j (r - 1) × Fin M ≃ kSubsets (j + 1) r × Fin (r * (M / (j + 1))) :=
  let q := M / (j + 1)
  have hM : M = q * (j + 1) := (Nat.div_mul_cancel hdvd).symm
  let splitZ : Fin M ≃ Fin (j + 1) × Fin q :=
    (finCongr hM).trans (acceptedSplitEquiv q (j + 1))
  let mergeZ : Fin q × Fin r ≃ Fin (r * q) :=
    (mergeDigitEquiv q r).trans (finCongr (Nat.mul_comm q r))
  (Equiv.prodCongr (Equiv.refl (kSubsets j (r - 1))) splitZ).trans <|
    (Equiv.prodAssoc (kSubsets j (r - 1)) (Fin (j + 1)) (Fin q)).symm.trans <|
    (Equiv.prodCongr (floydRankEquiv j r hr) (Equiv.refl (Fin q))).trans <|
    (Equiv.prodAssoc (kSubsets (j + 1) r) (Fin r) (Fin q)).trans <|
    Equiv.prodCongr (Equiv.refl (kSubsets (j + 1) r))
      ((Equiv.prodComm (Fin r) (Fin q)).trans mergeZ)

/-- First component of `divisibleFloydRoundEquiv`: the updated subset is
`floydTransition j S.1 (z.val % (j + 1))`. -/
@[simp, grind =]
theorem divisibleFloydRoundEquiv_apply_fst (j r M : ℕ) (hr : 1 ≤ r) (hdvd : (j + 1) ∣ M)
    (p : kSubsets j (r - 1) × Fin M) :
    ((divisibleFloydRoundEquiv j r M hr hdvd p).1 : Finset ℕ) =
      floydTransition j p.1.1 (p.2.val % (j + 1)) := by
  simp [divisibleFloydRoundEquiv]

/-- Second component of `divisibleFloydRoundEquiv`: the updated residual state value is
$r \lfloor z / (j + 1) \rfloor + \mathrm{rank}_{F(S, z \bmod (j + 1))}(z \bmod (j + 1))$. -/
@[simp, grind =]
theorem divisibleFloydRoundEquiv_apply_snd (j r M : ℕ) (hr : 1 ≤ r) (hdvd : (j + 1) ∣ M)
    (p : kSubsets j (r - 1) × Fin M) :
    ((divisibleFloydRoundEquiv j r M hr hdvd p).2 : ℕ) =
      r * (p.2.val / (j + 1)) +
        setRank (floydTransition j p.1.1 (p.2.val % (j + 1))) (p.2.val % (j + 1)) := by
  simp [divisibleFloydRoundEquiv]

/-- One deterministic round of Floyd subset sampling with immediate online rank recycling in the
exact divisible (no-rejection, no-refill) regime:
1. split `(Z, M)` by `j + 1` into `t = Z % (j + 1)` and `(Z', M') = (Z / (j + 1), M / (j + 1))`;
2. update the working set to `S' = floydTransition j S t`;
3. compute the zero-based rank `d = setRank S' t` of the original draw `t` in `S'`;
4. merge `(d, r)` into the residual state pool to obtain `(r * Z' + d, r * M')`. -/
def divisibleFloydStep (j r : ℕ) (st : Finset ℕ × ℕ × ℕ) : Finset ℕ × ℕ × ℕ :=
  let (S, Z, M) := st
  let t := Z % (j + 1)
  let Z' := Z / (j + 1)
  let M' := M / (j + 1)
  let S' := floydTransition j S t
  let d := setRank S' t
  (S', r * Z' + d, r * M')

/-- Definitional expansion of `divisibleFloydStep`. -/
theorem divisibleFloydStep_def (j r : ℕ) (st : Finset ℕ × ℕ × ℕ) :
    divisibleFloydStep j r st =
      let (S, Z, M) := st
      let t := Z % (j + 1)
      let Z' := Z / (j + 1)
      let M' := M / (j + 1)
      let S' := floydTransition j S t
      let d := setRank S' t
      (S', r * Z' + d, r * M') := by rfl

/-- Auxiliary $r$-round loop running `divisibleFloydStep (b + i) (i + 1)` for $i = 0, \ldots, r - 1$
starting from `(∅, z₀, M₀)` with base offset `b`. -/
def divisibleFloydLoop (b r z₀ M₀ : ℕ) : Finset ℕ × ℕ × ℕ :=
  (List.range r).foldl (fun st i ↦ divisibleFloydStep (b + i) (i + 1) st) (∅, z₀, M₀)

/-- Definitional expansion of `divisibleFloydLoop`. -/
theorem divisibleFloydLoop_def (b r z₀ M₀ : ℕ) :
    divisibleFloydLoop b r z₀ M₀ =
      (List.range r).foldl (fun st i ↦ divisibleFloydStep (b + i) (i + 1) st) (∅, z₀, M₀) := by
  rfl

/-- Base case $r = 0$ of `divisibleFloydLoop`. -/
@[simp, grind =]
theorem divisibleFloydLoop_zero (b z₀ M₀ : ℕ) :
    divisibleFloydLoop b 0 z₀ M₀ = (∅, z₀, M₀) := by rfl

/-- Step equation for `divisibleFloydLoop` at $r + 1$ rounds. -/
theorem divisibleFloydLoop_succ (b r z₀ M₀ : ℕ) :
    divisibleFloydLoop b (r + 1) z₀ M₀ =
      divisibleFloydStep (b + r) (r + 1) (divisibleFloydLoop b r z₀ M₀) := by
  rw [divisibleFloydLoop_def, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    ← divisibleFloydLoop_def]

/-- Run $k$ rounds ($r = 1, \ldots, k$ with $j = n - k + r - 1$) of the deterministic divisible
Floyd sampler with online rank recycling starting from `(∅, z₀, M₀)`. -/
def divisibleFloydRun (n k z₀ M₀ : ℕ) : Finset ℕ × ℕ × ℕ :=
  divisibleFloydLoop (n - k) k z₀ M₀

/-- Definitional expansion of `divisibleFloydRun`. -/
theorem divisibleFloydRun_def (n k z₀ M₀ : ℕ) :
    divisibleFloydRun n k z₀ M₀ =
      (List.range k).foldl
        (fun st i ↦ divisibleFloydStep (n - k + i) (i + 1) st) (∅, z₀, M₀) := by rfl

/-- Full deterministic divisible Floyd subset sampler (Algorithm 2 in the no-rejection regime):
runs $k = \min(m, n - m)$ rounds via `divisibleFloydRun` and returns $[n] \setminus S$ when
$k \ne m$. -/
def divisibleFloydSample (n m z₀ M₀ : ℕ) : Finset ℕ × ℕ × ℕ :=
  let k := min m (n - m)
  let res := divisibleFloydRun n k z₀ M₀
  if k = m then res else (Finset.range n \ res.1, res.2.1, res.2.2)

/-- Definitional expansion of `divisibleFloydSample`. -/
theorem divisibleFloydSample_def (n m z₀ M₀ : ℕ) :
    divisibleFloydSample n m z₀ M₀ =
      let k := min m (n - m)
      let res := divisibleFloydRun n k z₀ M₀
      if k = m then res else (Finset.range n \ res.1, res.2.1, res.2.2) := by rfl

/-- The unique element $\varnothing$ of `kSubsets b 0`, giving `kSubsets b 0 ≃ Unit`. -/
def kSubsetsZeroEquivUnit (b : ℕ) : kSubsets b 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨∅, by simp [mem_kSubsets]⟩
  left_inv S := by
    ext x
    have hcard : S.1.card = 0 := (mem_kSubsets.mp S.2).2
    rw [Finset.card_eq_zero.mp hcard]
  right_inv _ := rfl

/-- Equivalence `Fin M ≃ kSubsets b 0 × Fin M` pairing any state $z \in [M]$ with $\varnothing$. -/
private def finEquivKSubsetsZeroProd (b M : ℕ) : Fin M ≃ kSubsets b 0 × Fin M where
  toFun z := (⟨∅, by simp [mem_kSubsets]⟩, z)
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := by
    ext x
    · have hcard : p.1.1.card = 0 := (mem_kSubsets.mp p.1.2).2
      simp [Finset.card_eq_zero.mp hcard]
    · rfl

/-- Divisibility helper for the multi-round modulus recurrence: if
$(b + (r + 1))^{\underline{r + 1}} \mid M_0$, then $(b + r)^{\underline{r}} \mid M_0$. -/
private theorem descFactorial_dvd_of_succ {b r M₀ : ℕ}
    (hdvd : (b + (r + 1)).descFactorial (r + 1) ∣ M₀) :
    (b + r).descFactorial r ∣ M₀ := by
  have hsucc : (b + (r + 1)).descFactorial (r + 1) =
      (b + r + 1) * (b + r).descFactorial r := by
    simpa [Nat.add_assoc] using Nat.succ_descFactorial_succ (b + r) r
  rw [hsucc] at hdvd
  exact dvd_of_mul_left_dvd hdvd

/-- Divisibility helper for step $r + 1$: if $(b + (r + 1))^{\underline{r + 1}} \mid M_0$, then
$(b + r + 1)$ divides $r! M_0 / (b + r)^{\underline{r}}$. -/
private theorem stepRange_dvd_loopModulus {b r M₀ : ℕ}
    (hdvd : (b + (r + 1)).descFactorial (r + 1) ∣ M₀) :
    (b + r + 1) ∣ (r.factorial * M₀ / (b + r).descFactorial r) := by
  have hsucc : (b + (r + 1)).descFactorial (r + 1) =
      (b + r + 1) * (b + r).descFactorial r := by
    simpa [Nat.add_assoc] using Nat.succ_descFactorial_succ (b + r) r
  rw [hsucc] at hdvd
  rcases hdvd with ⟨c, hc⟩
  have hpos : 0 < (b + r).descFactorial r :=
    Nat.descFactorial_pos.mpr (Nat.le_add_left r b)
  have hdiv : r.factorial * M₀ / (b + r).descFactorial r =
      (b + r + 1) * (r.factorial * c) := by
    rw [hc]
    have hmul : r.factorial * ((b + r + 1) * (b + r).descFactorial r * c) =
        ((b + r + 1) * (r.factorial * c)) * (b + r).descFactorial r := by ring
    rw [hmul, Nat.mul_div_cancel _ hpos]
  exact ⟨r.factorial * c, hdiv⟩

/-- Arithmetic recurrence for the residual modulus after round $r + 1$:
$(r + 1) \cdot ((r! M_0 / (b + r)^{\underline{r}}) / (b + r + 1)) =
(r + 1)! M_0 / (b + (r + 1))^{\underline{r + 1}}$. -/
private theorem loopModulus_succ_eq {b r M₀ : ℕ}
    (hdvd : (b + (r + 1)).descFactorial (r + 1) ∣ M₀) :
    (r + 1) * ((r.factorial * M₀ / (b + r).descFactorial r) / (b + r + 1)) =
      (r + 1).factorial * M₀ / (b + (r + 1)).descFactorial (r + 1) := by
  have hsucc : (b + (r + 1)).descFactorial (r + 1) =
      (b + r + 1) * (b + r).descFactorial r := by
    simpa [Nat.add_assoc] using Nat.succ_descFactorial_succ (b + r) r
  have hpos_r : 0 < (b + r).descFactorial r :=
    Nat.descFactorial_pos.mpr (Nat.le_add_left r b)
  have hpos_succ : 0 < (b + (r + 1)).descFactorial (r + 1) :=
    Nat.descFactorial_pos.mpr (Nat.le_add_left (r + 1) b)
  rcases hdvd with ⟨c, hc⟩
  have h1 : r.factorial * M₀ / (b + r).descFactorial r =
      (r.factorial * c) * (b + r + 1) := by
    rw [hc, hsucc]
    have hmul : r.factorial * ((b + r + 1) * (b + r).descFactorial r * c) =
        ((r.factorial * c) * (b + r + 1)) * (b + r).descFactorial r := by ring
    rw [hmul, Nat.mul_div_cancel _ hpos_r]
  rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos (b + r))]
  have h2 : (r + 1).factorial * M₀ =
      ((r + 1) * (r.factorial * c)) * (b + (r + 1)).descFactorial (r + 1) := by
    rw [hc, Nat.factorial_succ]
    ring
  rw [h2, Nat.mul_div_cancel _ hpos_succ]

/-- Cast equivalence `kSubsets n₁ k ≃ kSubsets n₂ k` when $n_1 = n_2$. -/
def kSubsetsCongrLeft {n₁ n₂ k : ℕ} (h : n₁ = n₂) : kSubsets n₁ k ≃ kSubsets n₂ k where
  toFun S := ⟨S.1, h ▸ S.2⟩
  invFun S := ⟨S.1, h.symm ▸ S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `kSubsetsCongrLeft` preserves the underlying finset. -/
@[simp, grind =]
theorem kSubsetsCongrLeft_apply {n₁ n₂ k : ℕ} (h : n₁ = n₂) (S : kSubsets n₁ k) :
    ((kSubsetsCongrLeft h S) : Finset ℕ) = S.1 := by rfl

/-- Cast equivalence `kSubsets n k₁ ≃ kSubsets n k₂` when $k_1 = k_2$. -/
def kSubsetsCongrRight {n k₁ k₂ : ℕ} (h : k₁ = k₂) : kSubsets n k₁ ≃ kSubsets n k₂ where
  toFun S := ⟨S.1, h ▸ S.2⟩
  invFun S := ⟨S.1, h.symm ▸ S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `kSubsetsCongrRight` preserves the underlying finset. -/
@[simp, grind =]
theorem kSubsetsCongrRight_apply {n k₁ k₂ : ℕ} (h : k₁ = k₂) (S : kSubsets n k₁) :
    ((kSubsetsCongrRight h S) : Finset ℕ) = S.1 := by rfl

/-- Multi-round divisible Floyd loop bijection by induction on $r$ with base offset $b$:
when $(b + r)^{\underline{r}} \mid M_0$, the $r$-round loop defines a bijection
`Fin M₀ ≃ kSubsets (b + r) r × Fin (r.factorial * M₀ / (b + r).descFactorial r)`. -/
def divisibleFloydLoopEquiv (b r M₀ : ℕ) (hdvd : (b + r).descFactorial r ∣ M₀) :
    Fin M₀ ≃ kSubsets (b + r) r × Fin (r.factorial * M₀ / (b + r).descFactorial r) :=
  match r with
  | 0 =>
    have hmod : M₀ = (0 : ℕ).factorial * M₀ / (b + 0).descFactorial 0 := by simp
    (finEquivKSubsetsZeroProd (b + 0) M₀).trans
      (Equiv.prodCongr (Equiv.refl _) (finCongr hmod))
  | r + 1 =>
    let ih := divisibleFloydLoopEquiv b r M₀ (descFactorial_dvd_of_succ hdvd)
    let step := divisibleFloydRoundEquiv (b + r) (r + 1)
      (r.factorial * M₀ / (b + r).descFactorial r) (Nat.succ_pos r)
      (stepRange_dvd_loopModulus hdvd)
    ih.trans (step.trans
      (Equiv.prodCongr (kSubsetsCongrLeft (Nat.add_assoc b r 1))
        (finCongr (loopModulus_succ_eq hdvd))))

/-- The residual modulus produced by `divisibleFloydLoop b r z₀ M₀` after $r$ rounds is
$r! M_0 / (b + r)^{\underline{r}}$ whenever $(b + r)^{\underline{r}} \mid M_0$. -/
theorem divisibleFloydLoop_modulus_eq (b r z₀ M₀ : ℕ)
    (hdvd : (b + r).descFactorial r ∣ M₀) :
    (divisibleFloydLoop b r z₀ M₀).2.2 = r.factorial * M₀ / (b + r).descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [divisibleFloydLoop_succ, divisibleFloydStep_def]
    dsimp only
    rw [ih (descFactorial_dvd_of_succ hdvd)]
    exact loopModulus_succ_eq hdvd

private theorem divisibleFloydLoopEquiv_zero_apply (b M₀ : ℕ)
    (hdvd : (b + 0).descFactorial 0 ∣ M₀) (z₀ : Fin M₀) :
    ((divisibleFloydLoopEquiv b 0 M₀ hdvd z₀).1 : Finset ℕ) = ∅ ∧
      ((divisibleFloydLoopEquiv b 0 M₀ hdvd z₀).2 : ℕ) = z₀.val :=
  ⟨rfl, rfl⟩

private theorem divisibleFloydLoopEquiv_succ_apply (b r M₀ : ℕ)
    (hdvd : (b + (r + 1)).descFactorial (r + 1) ∣ M₀) (z₀ : Fin M₀) :
    let p := divisibleFloydLoopEquiv b r M₀ (descFactorial_dvd_of_succ hdvd) z₀
    ((divisibleFloydLoopEquiv b (r + 1) M₀ hdvd z₀).1 : Finset ℕ) =
        floydTransition (b + r) p.1.1 (p.2.val % (b + r + 1)) ∧
      ((divisibleFloydLoopEquiv b (r + 1) M₀ hdvd z₀).2 : ℕ) =
        (r + 1) * (p.2.val / (b + r + 1)) +
          setRank (floydTransition (b + r) p.1.1 (p.2.val % (b + r + 1)))
            (p.2.val % (b + r + 1)) :=
  ⟨divisibleFloydRoundEquiv_apply_fst (b + r) (r + 1)
      (r.factorial * M₀ / (b + r).descFactorial r) (Nat.succ_pos r)
      (stepRange_dvd_loopModulus hdvd) _,
    divisibleFloydRoundEquiv_apply_snd (b + r) (r + 1)
      (r.factorial * M₀ / (b + r).descFactorial r) (Nat.succ_pos r)
      (stepRange_dvd_loopModulus hdvd) _⟩

/-- The first and second components of `divisibleFloydLoopEquiv b r M₀ hdvd z₀` agree with the
executable loop output `divisibleFloydLoop b r z₀.val M₀`. -/
theorem divisibleFloydLoopEquiv_apply (b r M₀ : ℕ) (hdvd : (b + r).descFactorial r ∣ M₀)
    (z₀ : Fin M₀) :
    ((divisibleFloydLoopEquiv b r M₀ hdvd z₀).1 : Finset ℕ) =
        (divisibleFloydLoop b r z₀.val M₀).1 ∧
      ((divisibleFloydLoopEquiv b r M₀ hdvd z₀).2 : ℕ) =
        (divisibleFloydLoop b r z₀.val M₀).2.1 := by
  induction r with
  | zero =>
    exact divisibleFloydLoopEquiv_zero_apply b M₀ hdvd z₀
  | succ r ih =>
    rcases ih (descFactorial_dvd_of_succ hdvd) with ⟨ih1, ih2⟩
    rcases divisibleFloydLoopEquiv_succ_apply b r M₀ hdvd z₀ with ⟨h1, h2⟩
    rw [divisibleFloydLoop_succ, divisibleFloydStep_def, h1, h2, ih1, ih2]
    exact ⟨rfl, rfl⟩

/-- Executable $k$-round divisible Floyd bijection (`\label{eq:exact-global-product}`): when
$k \le n$ and $P(n, k) \mid M_0$, the $k$-round run `divisibleFloydRun n k · M₀` defines a
bijection $[M_0] \xrightarrow{\sim} \binom{[n]}{k} \times [k! M_0 / P(n, k)]$. -/
def divisibleFloydRunEquiv (n k M₀ : ℕ) (hk : k ≤ n) (hdvd : n.descFactorial k ∣ M₀) :
    Fin M₀ ≃ kSubsets n k × Fin (k.factorial * M₀ / n.descFactorial k) :=
  have hnk : n - k + k = n := Nat.sub_add_cancel hk
  have hdvd' : (n - k + k).descFactorial k ∣ M₀ := hnk.symm ▸ hdvd
  have hmod : k.factorial * M₀ / (n - k + k).descFactorial k =
      k.factorial * M₀ / n.descFactorial k := by rw [hnk]
  (divisibleFloydLoopEquiv (n - k) k M₀ hdvd').trans
    (Equiv.prodCongr (kSubsetsCongrLeft hnk) (finCongr hmod))

/-- First component of `divisibleFloydRunEquiv`: the output subset on $z_0 \in [M_0]$ is
`(divisibleFloydRun n k z₀.val M₀).1`. -/
@[simp, grind =]
theorem divisibleFloydRunEquiv_apply_fst (n k M₀ : ℕ) (hk : k ≤ n)
    (hdvd : n.descFactorial k ∣ M₀) (z₀ : Fin M₀) :
    ((divisibleFloydRunEquiv n k M₀ hk hdvd z₀).1 : Finset ℕ) =
      (divisibleFloydRun n k z₀.val M₀).1 :=
  (divisibleFloydLoopEquiv_apply (n - k) k M₀ _ z₀).1

/-- Second component of `divisibleFloydRunEquiv`: the residual state value on $z_0 \in [M_0]$ is
`(divisibleFloydRun n k z₀.val M₀).2.1`. -/
@[simp, grind =]
theorem divisibleFloydRunEquiv_apply_snd (n k M₀ : ℕ) (hk : k ≤ n)
    (hdvd : n.descFactorial k ∣ M₀) (z₀ : Fin M₀) :
    ((divisibleFloydRunEquiv n k M₀ hk hdvd z₀).2 : ℕ) =
      (divisibleFloydRun n k z₀.val M₀).2.1 :=
  (divisibleFloydLoopEquiv_apply (n - k) k M₀ _ z₀).2

/-- The residual modulus after $k$ rounds of `divisibleFloydRun n k z₀ M₀` is
$k! M_0 / P(n, k)$ whenever $k \le n$ and $P(n, k) \mid M_0$. -/
theorem divisibleFloydRun_modulus_eq (n k z₀ M₀ : ℕ) (hk : k ≤ n)
    (hdvd : n.descFactorial k ∣ M₀) :
    (divisibleFloydRun n k z₀ M₀).2.2 = k.factorial * M₀ / n.descFactorial k := by
  have hnk : n - k + k = n := Nat.sub_add_cancel hk
  have hdvd' : (n - k + k).descFactorial k ∣ M₀ := hnk.symm ▸ hdvd
  simpa [divisibleFloydRun, hnk] using divisibleFloydLoop_modulus_eq (n - k) k z₀ M₀ hdvd'

/-- Fundamental combinatorial multi-round Floyd bijection for $M_0 = P(n, k)$ ($k \le n$):
$[P(n, k)] \xrightarrow{\sim} \binom{[n]}{k} \times [k!]$. -/
def floydMultiRoundEquiv (n k : ℕ) (hk : k ≤ n) :
    Fin (n.descFactorial k) ≃ kSubsets n k × Fin k.factorial :=
  have hmod : k.factorial * n.descFactorial k / n.descFactorial k = k.factorial :=
    Nat.mul_div_left k.factorial (Nat.descFactorial_pos.mpr hk)
  (divisibleFloydRunEquiv n k (n.descFactorial k) hk dvd_rfl).trans
    (Equiv.prodCongr (Equiv.refl _) (finCongr hmod))

/-- First component of `floydMultiRoundEquiv`. -/
@[simp, grind =]
theorem floydMultiRoundEquiv_apply_fst (n k : ℕ) (hk : k ≤ n) (z₀ : Fin (n.descFactorial k)) :
    ((floydMultiRoundEquiv n k hk z₀).1 : Finset ℕ) =
      (divisibleFloydRun n k z₀.val (n.descFactorial k)).1 := by
  simp [floydMultiRoundEquiv]

/-- Second component of `floydMultiRoundEquiv`. -/
@[simp, grind =]
theorem floydMultiRoundEquiv_apply_snd (n k : ℕ) (hk : k ≤ n) (z₀ : Fin (n.descFactorial k)) :
    ((floydMultiRoundEquiv n k hk z₀).2 : ℕ) =
      (divisibleFloydRun n k z₀.val (n.descFactorial k)).2.1 := by
  simp [floydMultiRoundEquiv]

/-- Equation 21 (`\label{eq:exact-global-product}`): when $k \le n$ and $P(n, k) \mid M_0$,
repeated range splits and the round-local Floyd rank bijections give an exact global product
bijection $[M_0] \xrightarrow{\sim} \binom{[n]}{k} \times [k! M_0 / P(n, k)]$. -/
def exactGlobalProductEquiv (n k M₀ : ℕ) (hk : k ≤ n) (hdvd : n.descFactorial k ∣ M₀) :
    Fin M₀ ≃ kSubsets n k × Fin (k.factorial * M₀ / n.descFactorial k) :=
  divisibleFloydRunEquiv n k M₀ hk hdvd

/-- First component of `exactGlobalProductEquiv`. -/
@[simp, grind =]
theorem exactGlobalProductEquiv_apply_fst (n k M₀ : ℕ) (hk : k ≤ n)
    (hdvd : n.descFactorial k ∣ M₀) (z₀ : Fin M₀) :
    ((exactGlobalProductEquiv n k M₀ hk hdvd z₀).1 : Finset ℕ) =
      (divisibleFloydRun n k z₀.val M₀).1 :=
  divisibleFloydRunEquiv_apply_fst n k M₀ hk hdvd z₀

/-- Second component of `exactGlobalProductEquiv`. -/
@[simp, grind =]
theorem exactGlobalProductEquiv_apply_snd (n k M₀ : ℕ) (hk : k ≤ n)
    (hdvd : n.descFactorial k ∣ M₀) (z₀ : Fin M₀) :
    ((exactGlobalProductEquiv n k M₀ hk hdvd z₀).2 : ℕ) =
      (divisibleFloydRun n k z₀.val M₀).2.1 :=
  divisibleFloydRunEquiv_apply_snd n k M₀ hk hdvd z₀

/-- Decomposed form of Equation 21 (`\label{eq:exact-global-product}`): the residual state space
$[k! M_0 / P(n, k)]$ factors further into $[k!] \times [M_0 / P(n, k)]$ via `mergeDigitEquiv`,
giving $[M_0] \xrightarrow{\sim} \binom{[n]}{k} \times [k!] \times [M_0 / P(n, k)]$. -/
def exactGlobalProductDecompEquiv (n k M₀ : ℕ) (hk : k ≤ n) (hdvd : n.descFactorial k ∣ M₀) :
    Fin M₀ ≃ kSubsets n k × Fin k.factorial × Fin (M₀ / n.descFactorial k) :=
  have hmod : k.factorial * M₀ / n.descFactorial k =
      (M₀ / n.descFactorial k) * k.factorial := by
    rw [Nat.mul_div_assoc k.factorial hdvd, Nat.mul_comm]
  let splitRes : Fin (k.factorial * M₀ / n.descFactorial k) ≃
      Fin k.factorial × Fin (M₀ / n.descFactorial k) :=
    (finCongr hmod).trans
      ((mergeDigitEquiv (M₀ / n.descFactorial k) k.factorial).symm.trans
        (Equiv.prodComm _ _))
  (exactGlobalProductEquiv n k M₀ hk hdvd).trans
    (Equiv.prodCongr (Equiv.refl _) splitRes)

/-- Full-sampler divisible equivalence (including the complement branch when
$\min(m, n - m) \ne m$): when $m \le n$ and $P(n, \min(m, n - m)) \mid M_0$,
`divisibleFloydSample n m · M₀` defines a bijection
$[M_0] \xrightarrow{\sim} \binom{[n]}{m} \times [\min(m, n - m)! M_0 / P(n, \min(m, n - m))]$. -/
def divisibleFloydSampleEquiv (n m M₀ : ℕ) (hm : m ≤ n)
    (hdvd : n.descFactorial (min m (n - m)) ∣ M₀) :
    Fin M₀ ≃
      kSubsets n m ×
        Fin ((min m (n - m)).factorial * M₀ / n.descFactorial (min m (n - m))) :=
  let k := min m (n - m)
  have hk : k ≤ n := (Nat.min_le_left m (n - m)).trans hm
  let runEquiv := divisibleFloydRunEquiv n k M₀ hk hdvd
  let subsetEquiv : kSubsets n k ≃ kSubsets n m :=
    if hkm : k = m then
      kSubsetsCongrRight hkm
    else
      have hsub : n - k = m := by
        have hk_eq : k = n - m := by
          rcases min_cases m (n - m) with ⟨h, _⟩ | ⟨h, _⟩
          · exact False.elim (hkm h)
          · exact h
        omega
      (complKSubsetsEquiv n k hk).trans (kSubsetsCongrRight hsub)
  runEquiv.trans (Equiv.prodCongr subsetEquiv (Equiv.refl _))

/-- First component of `divisibleFloydSampleEquiv`: the output subset on $z_0 \in [M_0]$ is
`(divisibleFloydSample n m z₀.val M₀).1`. -/
@[simp, grind =]
theorem divisibleFloydSampleEquiv_apply_fst (n m M₀ : ℕ) (hm : m ≤ n)
    (hdvd : n.descFactorial (min m (n - m)) ∣ M₀) (z₀ : Fin M₀) :
    ((divisibleFloydSampleEquiv n m M₀ hm hdvd z₀).1 : Finset ℕ) =
      (divisibleFloydSample n m z₀.val M₀).1 := by
  have hk : min m (n - m) ≤ n := (Nat.min_le_left m (n - m)).trans hm
  dsimp [divisibleFloydSampleEquiv, divisibleFloydSample]
  split_ifs with hkm
  · exact divisibleFloydRunEquiv_apply_fst n (min m (n - m)) M₀ hk hdvd z₀
  · simp [kSubsetsCongrRight, divisibleFloydRunEquiv_apply_fst]

/-- Second component of `divisibleFloydSampleEquiv`: the residual state value on $z_0 \in [M_0]$
is `(divisibleFloydSample n m z₀.val M₀).2.1`. -/
@[simp, grind =]
theorem divisibleFloydSampleEquiv_apply_snd (n m M₀ : ℕ) (hm : m ≤ n)
    (hdvd : n.descFactorial (min m (n - m)) ∣ M₀) (z₀ : Fin M₀) :
    ((divisibleFloydSampleEquiv n m M₀ hm hdvd z₀).2 : ℕ) =
      (divisibleFloydSample n m z₀.val M₀).2.1 := by
  have hk : min m (n - m) ≤ n := (Nat.min_le_left m (n - m)).trans hm
  dsimp [divisibleFloydSampleEquiv, divisibleFloydSample]
  split_ifs <;> exact divisibleFloydRunEquiv_apply_snd n (min m (n - m)) M₀ hk hdvd z₀

/-- The final residual modulus of `divisibleFloydSample n m z₀ M₀` is
$\min(m, n - m)! M_0 / P(n, \min(m, n - m))$ whenever $m \le n$ and
$P(n, \min(m, n - m)) \mid M_0$. -/
theorem divisibleFloydSample_modulus_eq_of_dvd (n m z₀ M₀ : ℕ) (hm : m ≤ n)
    (hdvd : n.descFactorial (min m (n - m)) ∣ M₀) :
    (divisibleFloydSample n m z₀ M₀).2.2 =
      (min m (n - m)).factorial * M₀ / n.descFactorial (min m (n - m)) := by
  have hk : min m (n - m) ≤ n := (Nat.min_le_left m (n - m)).trans hm
  dsimp [divisibleFloydSample]
  split_ifs <;> exact divisibleFloydRun_modulus_eq n (min m (n - m)) z₀ M₀ hk hdvd

/-- Exact subset multiplicity for `divisibleFloydSample` under any divisible initial modulus $M_0$:
every $m$-subset $S \in \binom{[n]}{m}$ occurs exactly
$\min(m, n - m)! M_0 / P(n, \min(m, n - m))$ times across $z \in [M_0]$. -/
theorem card_divisibleFloydSample_eq_of_dvd {n m M₀ : ℕ} (hm : m ≤ n)
    (hdvd : n.descFactorial (min m (n - m)) ∣ M₀) {S : Finset ℕ} (hS : S ∈ kSubsets n m) :
    ((Finset.range M₀).filter (fun z ↦ (divisibleFloydSample n m z M₀).1 = S)).card =
      (min m (n - m)).factorial * M₀ / n.descFactorial (min m (n - m)) := by
  let e := divisibleFloydSampleEquiv n m M₀ hm hdvd
  let S₀ : kSubsets n m := ⟨S, hS⟩
  have hbij1 :
      ((Finset.univ : Finset (Fin M₀)).filter (fun z ↦ (e z).1 = S₀)).card =
        ((Finset.range M₀).filter (fun z ↦ (divisibleFloydSample n m z M₀).1 = S)).card := by
    refine Finset.card_bij (fun (z : Fin M₀) _ ↦ z.val) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_range.mpr z.isLt, ?_⟩
      have h1 : ((e z).1 : Finset ℕ) = S := congrArg Subtype.val hz.2
      rwa [divisibleFloydSampleEquiv_apply_fst] at h1
    · intro z₁ _ z₂ _ h
      exact Fin.ext h
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_range] at hz
      refine ⟨⟨z, hz.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      ext x
      rw [divisibleFloydSampleEquiv_apply_fst, hz.2]
  rw [← hbij1]
  let M_res := (min m (n - m)).factorial * M₀ / n.descFactorial (min m (n - m))
  have hbij2 :
      ((Finset.univ : Finset (Fin M₀)).filter (fun z ↦ (e z).1 = S₀)).card =
        (Finset.univ : Finset (Fin M_res)).card := by
    refine Finset.card_bij (fun (z : Fin M₀) _ ↦ (e z).2) ?_ ?_ ?_
    · intro z _
      exact Finset.mem_univ _
    · intro z₁ hz₁ z₂ hz₂ h
      rw [Finset.mem_filter] at hz₁ hz₂
      apply e.injective
      exact Prod.ext (hz₁.2.trans hz₂.2.symm) h
    · intro w _
      refine ⟨e.symm (S₀, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp
      · simp
  rw [hbij2, Finset.card_fin]

/-- Uniqueness of output--residual-value pairs for `divisibleFloydSample` under any divisible
initial modulus $M_0$. -/
theorem divisibleFloydSample_pair_injective_of_dvd {n m M₀ : ℕ} (hm : m ≤ n)
    (hdvd : n.descFactorial (min m (n - m)) ∣ M₀) {z₁ z₂ : ℕ}
    (hz₁ : z₁ < M₀) (hz₂ : z₂ < M₀)
    (hS : (divisibleFloydSample n m z₁ M₀).1 = (divisibleFloydSample n m z₂ M₀).1)
    (hZ : (divisibleFloydSample n m z₁ M₀).2.1 = (divisibleFloydSample n m z₂ M₀).2.1) :
    z₁ = z₂ := by
  let e := divisibleFloydSampleEquiv n m M₀ hm hdvd
  have heq : e ⟨z₁, hz₁⟩ = e ⟨z₂, hz₂⟩ := by
    refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_)
    · simpa [e, divisibleFloydSampleEquiv_apply_fst] using hS
    · simpa [e, divisibleFloydSampleEquiv_apply_snd] using hZ
  exact congrArg Fin.val (e.injective heq)

/-! ### Section 6: Finite-width $W$-bit modulus non-overflow bounds (Item 2, Equation 23) -/

/-- In every Floyd round $r$ with $j = n - k + r - 1$, the rank radix $r$ satisfies
$r \le j + 1$. -/
theorem round_le_floydRange (n k r : ℕ) :
    r ≤ (n - k + r - 1) + 1 := by omega

/-- For $1 \le r$, the round-$r$ Floyd draw range $(n - k + r - 1) + 1$ equals $n - k + r$. -/
theorem floydRange_eq_sub_add (n k r : ℕ) (hr : 1 ≤ r) :
    (n - k + r - 1) + 1 = n - k + r := by omega

/-- Section 6, Item 2, Equation 23 (first inequality): for $r \le j + 1$ and working modulus
$M_{\mathrm{work}}$, the post-recycling modulus $r \lfloor M_{\mathrm{work}} / (j + 1) \rfloor$
never exceeds $M_{\mathrm{work}}$. -/
theorem recycledModulus_le_workingModulus {r j M_work : ℕ} (hrj : r ≤ j + 1) :
    r * (M_work / (j + 1)) ≤ M_work := by
  calc r * (M_work / (j + 1))
    _ ≤ (j + 1) * (M_work / (j + 1)) := Nat.mul_le_mul_right _ hrj
    _ ≤ M_work := Nat.mul_div_le M_work (j + 1)

/-- Section 6, Item 2, Equation 23 (second inequality): if $r \le j + 1$ and the pre-split working
modulus fits in a $W$-bit word ($M_{\mathrm{work}} < 2^W$), then the post-recycling modulus
$r \lfloor M_{\mathrm{work}} / (j + 1) \rfloor$ also fits in a $W$-bit word ($< 2^W$). -/
theorem recycledModulus_lt_two_pow {r j M_work W : ℕ}
    (hrj : r ≤ j + 1) (hM : M_work < 2 ^ W) :
    r * (M_work / (j + 1)) < 2 ^ W :=
  (recycledModulus_le_workingModulus hrj).trans_lt hM

/-- Section 6, Item 2: for $Z < q$ and $d < r$, the merged state value satisfies
$rZ + d < rq$. -/
theorem recycledState_lt_recycledModulus {r q Z d : ℕ} (hZ : Z < q) (hd : d < r) :
    r * Z + d < r * q := by
  calc r * Z + d
    _ < r * Z + r := Nat.add_lt_add_left hd _
    _ = r * (Z + 1) := by ring
    _ ≤ r * q := Nat.mul_le_mul_left r hZ

/-- Section 6, Item 2: if $r \le j + 1$, $M_{\mathrm{work}} < 2^W$,
$Z < M_{\mathrm{work}} / (j + 1)$, and $d < r$, then the recycled state value $rZ + d$ fits
strictly within a $W$-bit word ($< 2^W$). -/
theorem recycledState_lt_two_pow {r j M_work W Z d : ℕ}
    (hrj : r ≤ j + 1) (hM : M_work < 2 ^ W) (hZ : Z < M_work / (j + 1)) (hd : d < r) :
    r * Z + d < 2 ^ W :=
  (recycledState_lt_recycledModulus hZ hd).trans (recycledModulus_lt_two_pow hrj hM)

end Papers.arxiv_2607_14302
end
