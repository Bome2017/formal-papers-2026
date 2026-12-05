module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "A generalization of
   the Erdős-Sierpiński conjecture", arXiv:2605.21524, https://arxiv.org/abs/2605.21524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh,
"A generalization of the Erdős-Sierpiński conjecture", arXiv:2605.21524,
https://arxiv.org/abs/2605.21524. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2605_21524/README.md.
-/

public import Papers.arxiv_2605_21524.Preliminaries

/-!
# Truncated Log-Abundancy Differences and Error-Set Bounds

This module formalizes the prime-exponent truncation decomposition and explicit error-set upper
bounds from Section 3 of `arXiv:2605.21524v1`, proved under standard Lean axioms:

1. **Truncated log-abundancy $h_{y,r}(n)$, prime tail $g_{>y}(n)$, and consecutive difference
   $D_{y,r}(n)$**:
   `truncLogAbundancy`, `tailLogAbundancy`, `truncDiff`, and the exact decomposition
   $g(n) = h_{y,r}(n) + g_{>y}(n)$ whenever $n \ge 1$ and $v_p(n) \le r$ for all $p \le y$.
2. **Error sets $E_0, E_1, E_2$ and main small-difference set $S$**:
   `errorSetE0`, `errorSetE1`, `errorSetE2`, `mainSetS`, the covering inclusion
   `erdosSierpinskiGenFinset_subset_union_errorSets`, and the counting bound
   $A_k(x) \le \#E_0 + \#E_1 + \#E_2 + \#S$.
3. **Explicit quantitative upper bounds on $\#E_0$, $\#E_1$, and $\#E_2$**:
   - `card_errorSetE0_le`: $\#E_0(x, \varepsilon) \le 1 / \varepsilon$.
   - `sum_Icc_tailLogAbundancy_le` and `card_errorSetE1_le`: first-moment bound
     $\sum_{n=1}^{\lfloor x \rfloor + 1} g_{>y}(n) \le \frac{16 \log 4 \cdot (x + 1)}{y \log y}$
     and Markov union bound $\#E_1(x, y, \varepsilon) \le \frac{64 \log 4 \cdot (x + 1)}
     {\varepsilon y \log y}$.
   - `sum_primesLE_one_div_pow_succ_le` and `card_errorSetE2_le`: higher-power prime bound
     $\sum_{p \le y} p^{-(r+1)} \le 2 \cdot 2^{-r}$ and $\#E_2(x, y, r) \le 6 x \cdot 2^{-r}$.

## Main declarations

- `truncLogAbundancy`, `tailLogAbundancy`, `truncDiff`,
  `logAbundancy_eq_truncLogAbundancy_add_tailLogAbundancy`
- `errorSetE0`, `errorSetE1`, `errorSetE2`, `mainSetS`,
  `erdosSierpinskiGenFinset_subset_union_errorSets`, `erdosSierpinskiGenCount_le_card_errorSets`
- `card_errorSetE0_le`, `sum_Icc_tailLogAbundancy_le`, `card_errorSetE1_le`,
  `sum_primesLE_one_div_pow_succ_le`, `card_errorSetE2_le`

## Source correspondence

- `arXiv:2605.21524v1`, Section 3 (truncation parameters $y, r$, definitions of $h_{y,r}$,
  $D_{y,r}$, $E_0, E_1, E_2, S$, and explicit upper bounds for $\#E_0$, $\#E_1$,
  and $\#E_2$).

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2605_21524

/-! ### 1. Truncated Log-Abundancy, Prime Tail, and Consecutive Difference -/

section Truncation

/-- Prime-and-exponent truncated log-abundancy
$h_{y,r}(n) := \sum_{p \le y} \ell(p^{\min(v_p(n), r)})$. -/
noncomputable def truncLogAbundancy (y : ℝ) (r n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊y⌋₊, logAbundancy (p ^ min (n.factorization p) r)

/-- Defining equation for `truncLogAbundancy`. -/
theorem truncLogAbundancy_def (y : ℝ) (r n : ℕ) :
    truncLogAbundancy y r n =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, logAbundancy (p ^ min (n.factorization p) r) := rfl

/-- Expression for `truncLogAbundancy` in terms of `primePowLogAbundancy`. -/
theorem truncLogAbundancy_eq_sum_primePowLogAbundancy (y : ℝ) (r n : ℕ) :
    truncLogAbundancy y r n =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, primePowLogAbundancy p (min (n.factorization p) r) := by
  rw [truncLogAbundancy_def]
  refine sum_congr rfl fun p hp ↦ ?_
  exact (primePowLogAbundancy_eq_logAbundancy_pow (Nat.prime_of_mem_primesLE hp) _).symm

/-- `truncLogAbundancy y r n` is unconditionally nonnegative. -/
theorem truncLogAbundancy_nonneg (y : ℝ) (r n : ℕ) : 0 ≤ truncLogAbundancy y r n :=
  sum_nonneg fun _p _ ↦ logAbundancy_nonneg _

/-- Prime-tail log-abundancy $g_{>y}(n) := \sum_{p \mid n,\, p > y} \ell(p^{v_p(n)})$. -/
noncomputable def tailLogAbundancy (y : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ)), logAbundancy (p ^ n.factorization p)

/-- Defining equation for `tailLogAbundancy`. -/
theorem tailLogAbundancy_def (y : ℝ) (n : ℕ) :
    tailLogAbundancy y n =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ)),
        logAbundancy (p ^ n.factorization p) := rfl

/-- `tailLogAbundancy y n` is unconditionally nonnegative. -/
theorem tailLogAbundancy_nonneg (y : ℝ) (n : ℕ) : 0 ≤ tailLogAbundancy y n :=
  sum_nonneg fun _p _ ↦ logAbundancy_nonneg _

/-- When `n ≠ 0` and `n.factorization p ≤ r` for every prime `p ≤ y`, `logAbundancy n` decomposes
exactly as `truncLogAbundancy y r n + tailLogAbundancy y n`. -/
theorem logAbundancy_eq_truncLogAbundancy_add_tailLogAbundancy {y : ℝ} {r n : ℕ} (hn : n ≠ 0)
    (hr : ∀ p ∈ Nat.primesLE ⌊y⌋₊, n.factorization p ≤ r) :
    logAbundancy n = truncLogAbundancy y r n + tailLogAbundancy y n := by
  rw [logAbundancy_eq_sum_primesLE_add_sum_gt hn y, truncLogAbundancy_def, tailLogAbundancy_def]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  rw [Nat.min_eq_left (hr p hp)]

/-- Consecutive difference of truncated log-abundancy:
$D_{y,r}(n) := h_{y,r}(n + 1) - h_{y,r}(n)$. -/
noncomputable def truncDiff (y : ℝ) (r n : ℕ) : ℝ :=
  truncLogAbundancy y r (n + 1) - truncLogAbundancy y r n

/-- Defining equation for `truncDiff`. -/
theorem truncDiff_def (y : ℝ) (r n : ℕ) :
    truncDiff y r n = truncLogAbundancy y r (n + 1) - truncLogAbundancy y r n := rfl

end Truncation

/-! ### 2. Error Sets $E_0, E_1, E_2$, Main Set $S$, and Covering Inequality (`eq:1`) -/

section ErrorSets

/-- Small-`n` logarithmic remainder error set
$E_0(x, \varepsilon) := \{n \in [1, \lfloor x \rfloor] : \log(1 + 1 / n) > \varepsilon\}$. -/
noncomputable def errorSetE0 (x ε : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter (fun n ↦ ε < Real.log (1 + 1 / (n : ℝ)))

/-- Large-prime tail error set
$E_1(x, y, \varepsilon) := \{n \in [1, \lfloor x \rfloor] : g_{>y}(n) > \varepsilon \lor
g_{>y}(n + 1) > \varepsilon\}$. -/
noncomputable def errorSetE1 (x y ε : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter (fun n ↦ ε < tailLogAbundancy y n ∨ ε < tailLogAbundancy y (n + 1))

/-- High-prime-power error set
$E_2(x, y, r) := \{n \in [1, \lfloor x \rfloor] : \exists p \le y,\; v_p(n) > r \lor
v_p(n + 1) > r\}$. -/
noncomputable def errorSetE2 (x y : ℝ) (r : ℕ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter (fun n ↦
    ∃ p ∈ Nat.primesLE ⌊y⌋₊, r < n.factorization p ∨ r < (n + 1).factorization p)

/-- Main small-concentration set
$S(x, y, r, \varepsilon) := \{n \in [1, \lfloor x \rfloor] : |D_{y,r}(n) - \log k| \le
3\varepsilon\}$. -/
noncomputable def mainSetS (k : ℕ) (x y : ℝ) (r : ℕ) (ε : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter (fun n ↦ |truncDiff y r n - Real.log (k : ℝ)| ≤ 3 * ε)

/-- Membership characterization for `mainSetS`. -/
@[simp]
theorem mem_mainSetS {k : ℕ} {x y : ℝ} {r : ℕ} {ε : ℝ} {n : ℕ} :
    n ∈ mainSetS k x y r ε ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ |truncDiff y r n - Real.log (k : ℝ)| ≤ 3 * ε := by
  simp only [mainSetS, mem_filter, mem_Icc, and_assoc]

/-- Covering inclusion $A_k \cap [1, \lfloor x \rfloor] \subseteq E_0 \cup E_1 \cup E_2 \cup S$
for `1 ≤ k` and `0 ≤ ε`. -/
theorem erdosSierpinskiGenFinset_subset_union_errorSets {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) (r : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    erdosSierpinskiGenFinset k ⌊x⌋₊ ⊆
      errorSetE0 x ε ∪ errorSetE1 x y ε ∪ errorSetE2 x y r ∪ mainSetS k x y r ε := by
  intro n hn
  rw [mem_erdosSierpinskiGenFinset_iff_mem_erdosSierpinskiGenSet] at hn
  obtain ⟨hn_le, hn_sol⟩ := hn
  have hn1 : 1 ≤ n := (mem_erdosSierpinskiGenSet_iff.mp hn_sol).1
  have hn_Icc : n ∈ Icc 1 ⌊x⌋₊ := mem_Icc.mpr ⟨hn1, hn_le⟩
  simp only [mem_union]
  by_cases hE0 : n ∈ errorSetE0 x ε
  · exact Or.inl (Or.inl (Or.inl hE0))
  by_cases hE1 : n ∈ errorSetE1 x y ε
  · exact Or.inl (Or.inl (Or.inr hE1))
  by_cases hE2 : n ∈ errorSetE2 x y r
  · exact Or.inl (Or.inr hE2)
  refine Or.inr ?_
  rw [errorSetE0, mem_filter] at hE0
  rw [errorSetE1, mem_filter] at hE1
  rw [errorSetE2, mem_filter] at hE2
  have hlog1 : Real.log (1 + 1 / (n : ℝ)) ≤ ε := by
    by_contra hlt; exact hE0 ⟨hn_Icc, lt_of_not_ge hlt⟩
  have htail_le : tailLogAbundancy y n ≤ ε ∧ tailLogAbundancy y (n + 1) ≤ ε := by
    by_contra hnot
    apply hE1; refine ⟨hn_Icc, ?_⟩
    rw [not_and_or] at hnot
    exact hnot.imp lt_of_not_ge lt_of_not_ge
  have hexp_le : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      n.factorization p ≤ r ∧ (n + 1).factorization p ≤ r := by
    intro p hp
    by_contra hnot
    apply hE2; refine ⟨hn_Icc, p, hp, ?_⟩
    rw [not_and_or] at hnot
    exact hnot.imp lt_of_not_ge lt_of_not_ge
  have hgn : logAbundancy n = truncLogAbundancy y r n + tailLogAbundancy y n :=
    logAbundancy_eq_truncLogAbundancy_add_tailLogAbundancy (by omega)
      (fun p hp ↦ (hexp_le p hp).1)
  have hgn1 : logAbundancy (n + 1) = truncLogAbundancy y r (n + 1) + tailLogAbundancy y (n + 1) :=
    logAbundancy_eq_truncLogAbundancy_add_tailLogAbundancy (by omega)
      (fun p hp ↦ (hexp_le p hp).2)
  have hdiff := logAbundancy_sub_of_mem_erdosSierpinskiGenSet hk hn_sol
  have h1n_ge : 1 ≤ 1 + 1 / (n : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hlog1_nonneg : 0 ≤ Real.log (1 + 1 / (n : ℝ)) := Real.log_nonneg h1n_ge
  have ht0 := tailLogAbundancy_nonneg y n
  have ht1 := tailLogAbundancy_nonneg y (n + 1)
  rw [mainSetS, mem_filter]
  refine ⟨hn_Icc, ?_⟩
  rw [truncDiff_def, abs_le]
  constructor <;> linarith

/-- Decomposition counting bound (`eq:1`):
$A_k(x) \le \#E_0(x, \varepsilon) + \#E_1(x, y, \varepsilon) + \#E_2(x, y, r) +
\#S(x, y, r, \varepsilon)$. -/
theorem erdosSierpinskiGenCount_le_card_errorSets {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) (r : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    erdosSierpinskiGenCount k x ≤
      (errorSetE0 x ε).card + (errorSetE1 x y ε).card + (errorSetE2 x y r).card +
        (mainSetS k x y r ε).card := by
  rw [erdosSierpinskiGenCount_def]
  calc (erdosSierpinskiGenFinset k ⌊x⌋₊).card
      ≤ (errorSetE0 x ε ∪ errorSetE1 x y ε ∪ errorSetE2 x y r ∪ mainSetS k x y r ε).card :=
        card_le_card (erdosSierpinskiGenFinset_subset_union_errorSets hk x y r hε)
    _ ≤ (errorSetE0 x ε ∪ errorSetE1 x y ε ∪ errorSetE2 x y r).card +
          (mainSetS k x y r ε).card := card_union_le _ _
    _ ≤ (errorSetE0 x ε ∪ errorSetE1 x y ε).card + (errorSetE2 x y r).card +
          (mainSetS k x y r ε).card := by gcongr; exact card_union_le _ _
    _ ≤ (errorSetE0 x ε).card + (errorSetE1 x y ε).card + (errorSetE2 x y r).card +
          (mainSetS k x y r ε).card := by gcongr; exact card_union_le _ _

end ErrorSets

/-! ### 3. Explicit Quantitative Upper Bounds on $\#E_0$, $\#E_1$, and $\#E_2$ -/

section ErrorBounds

/-- Explicit upper bound on $\#E_0(x, \varepsilon)$: for every `ε > 0`,
`((errorSetE0 x ε).card : ℝ) ≤ 1 / ε`. -/
theorem card_errorSetE0_le (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((errorSetE0 x ε).card : ℝ) ≤ 1 / ε := by
  have hsub : errorSetE0 x ε ⊆ Icc 1 ⌊1 / ε⌋₊ := by
    intro n hn
    rw [errorSetE0, mem_filter, mem_Icc] at hn
    rw [mem_Icc]
    refine ⟨hn.1.1, Nat.le_floor ?_⟩
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := log_one_add_le (by positivity)
    have hlt : ε < 1 / (n : ℝ) := hn.2.trans_le hlog
    rw [lt_div_iff₀ hn_pos] at hlt
    rw [le_div_iff₀ hε]
    linarith
  have hcard : (errorSetE0 x ε).card ≤ ⌊1 / ε⌋₊ := by
    simpa using (card_le_card hsub)
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))

private lemma card_Icc_filter_dvd_le (N d : ℕ) (hd : 0 < d) :
    ((Icc 1 N).filter (fun n ↦ d ∣ n)).card ≤ N / d := by
  have hsub : (Icc 1 N).filter (fun n ↦ d ∣ n) ⊆ (Icc 1 (N / d)).image (fun m ↦ d * m) := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    rcases hn.2 with ⟨m, rfl⟩
    rw [mem_image]
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hm0
      have : m = 0 := by omega
      subst this; simp at hn
    · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith [hn.1.2])
  calc ((Icc 1 N).filter (fun n ↦ d ∣ n)).card
      ≤ ((Icc 1 (N / d)).image (fun m ↦ d * m)).card := card_le_card hsub
    _ ≤ (Icc 1 (N / d)).card := card_image_le
    _ = N / d := by simp

private lemma card_Icc_filter_succ_dvd_le (N d : ℕ) (hd : 0 < d) :
    ((Icc 1 N).filter (fun n ↦ d ∣ n + 1)).card ≤ (N + 1) / d := by
  have himg : ((Icc 1 N).filter (fun n ↦ d ∣ n + 1)).image (fun n ↦ n + 1) ⊆
      (Icc 1 (N + 1)).filter (fun m ↦ d ∣ m) := by
    intro m hm
    rcases mem_image.mp hm with ⟨n, hn, rfl⟩
    rw [mem_filter, mem_Icc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  calc ((Icc 1 N).filter (fun n ↦ d ∣ n + 1)).card
      = (((Icc 1 N).filter (fun n ↦ d ∣ n + 1)).image (fun n ↦ n + 1)).card :=
        (card_image_of_injective _ fun _ _ h ↦ Nat.succ.inj h).symm
    _ ≤ ((Icc 1 (N + 1)).filter (fun m ↦ d ∣ m)).card := card_le_card himg
    _ ≤ (N + 1) / d := card_Icc_filter_dvd_le (N + 1) d hd

/-- First-moment upper bound on the prime tail $g_{>y}(n)$ over `[1, N]`:
$\sum_{n=1}^N g_{>y}(n) \le 2 N \sum_{p > y} \frac{1}{p(p - 1)}$. -/
theorem sum_Icc_tailLogAbundancy_le (N : ℕ) (y : ℝ) :
    ∑ n ∈ Icc 1 N, tailLogAbundancy y n ≤
      2 * (N : ℝ) *
        ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
  let P := (Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ y < (p : ℝ))
  have hswap : ∑ n ∈ Icc 1 N, tailLogAbundancy y n ≤
      ∑ p ∈ P, ∑ _n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), (2 / (p : ℝ)) := by
    calc ∑ n ∈ Icc 1 N, tailLogAbundancy y n
        = ∑ n ∈ Icc 1 N, ∑ p ∈ P,
            if p ∣ n then logAbundancy (p ^ n.factorization p) else 0 := by
          refine sum_congr rfl fun n hn ↦ ?_
          rw [tailLogAbundancy_def, sum_filter]
          have hn1 : 1 ≤ n ∧ n ≤ N := mem_Icc.mp hn
          have hsub : n.primeFactors ⊆ Icc 1 N := fun p hp ↦ by
            rw [Nat.mem_primeFactors] at hp
            exact mem_Icc.mpr ⟨hp.1.pos, (Nat.le_of_dvd (by omega) hp.2.1).trans hn1.2⟩
          have hsub_eq : (∑ a ∈ n.primeFactors,
              if y < (a : ℝ) then logAbundancy (a ^ n.factorization a) else 0) =
              ∑ a ∈ Icc 1 N,
                if a ∈ n.primeFactors ∧ y < (a : ℝ) then
                  logAbundancy (a ^ n.factorization a)
                else 0 := by
            rw [← sum_filter, ← sum_filter]
            refine sum_congr (by ext a; simp only [mem_filter]; tauto) fun _ _ ↦ rfl
          rw [hsub_eq, sum_filter]
          refine sum_congr rfl fun p hp ↦ ?_
          simp only [mem_Icc] at hp
          by_cases hP : p.Prime ∧ y < (p : ℝ)
          · by_cases hdvd : p ∣ n
            · have hp_mem : p ∈ n.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hP.1, hdvd, by omega⟩
              simp [hP, hp_mem, hdvd]
            · have hp_nmem : p ∉ n.primeFactors :=
                fun hmem ↦ hdvd (Nat.dvd_of_mem_primeFactors hmem)
              simp [hP, hp_nmem, hdvd]
          · simp only [Nat.mem_primeFactors]; split_ifs <;> tauto
      _ = ∑ p ∈ P, ∑ n ∈ Icc 1 N,
            if p ∣ n then logAbundancy (p ^ n.factorization p) else 0 := sum_comm
      _ ≤ ∑ p ∈ P, ∑ _n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), (2 / (p : ℝ)) := by
          refine sum_le_sum fun p hp ↦ ?_
          rw [← sum_filter]
          have hp_prime : p.Prime := (mem_filter.mp hp).2.1
          exact sum_le_sum fun n _ ↦ logAbundancy_prime_pow_le_two_div hp_prime _
  have hterm : ∀ p ∈ P,
      (∑ _n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), (2 / (p : ℝ))) ≤
        2 * (N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hp_prime : p.Prime := (mem_filter.mp hp).2.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : 0 < (p : ℝ) := by linarith
    have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
    rw [sum_const, nsmul_eq_mul]
    have hcard : (((Icc 1 N).filter (fun n ↦ p ∣ n)).card : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
      calc (((Icc 1 N).filter (fun n ↦ p ∣ n)).card : ℝ)
          ≤ ((N / p : ℕ) : ℝ) := Nat.cast_le.mpr (card_Icc_filter_dvd_le N p hp_prime.pos)
        _ ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
        _ ≤ (N : ℝ) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg N) hp1_pos (by linarith)
    calc (((Icc 1 N).filter (fun n ↦ p ∣ n)).card : ℝ) * (2 / (p : ℝ))
        ≤ ((N : ℝ) / ((p : ℝ) - 1)) * (2 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          field_simp [hp_pos.ne', hp1_pos.ne']
  have hfin : ∑ p ∈ P, (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
    have heq : ∑ p ∈ P, (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
        ∑ p ∈ P, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [ite_eq_left (mem_filter.mp hp).2]
    rw [heq]
    refine (summable_prime_gt_one_div_mul_sub_one y).sum_le_tsum P fun p _ ↦ ?_
    split_ifs with hp
    · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    · exact le_rfl
  calc ∑ n ∈ Icc 1 N, tailLogAbundancy y n
      ≤ ∑ p ∈ P, ∑ _n ∈ (Icc 1 N).filter (fun n ↦ p ∣ n), (2 / (p : ℝ)) := hswap
    _ ≤ ∑ p ∈ P, (2 * (N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)))) := sum_le_sum hterm
    _ = 2 * (N : ℝ) * ∑ p ∈ P, (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by rw [← Finset.mul_sum]
    _ ≤ 2 * (N : ℝ) *
          ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0 :=
        mul_le_mul_of_nonneg_left hfin (by positivity)

/-- Explicit upper bound on $\#E_1(x, y, \varepsilon)$: for `0 ≤ x`, `Real.exp 1 < y`, and `0 < ε`,
`((errorSetE1 x y ε).card : ℝ) ≤ (64 * Real.log 4 * (x + 1)) / (ε * y * Real.log y)`. -/
theorem card_errorSetE1_le {x y ε : ℝ} (hx : 0 ≤ x) (hy : Real.exp 1 < y) (hε : 0 < ε) :
    ((errorSetE1 x y ε).card : ℝ) ≤ (64 * Real.log 4 * (x + 1)) / (ε * y * Real.log y) := by
  let N := ⌊x⌋₊ + 1
  let A₀ := (Icc 1 N).filter (fun n ↦ ε < tailLogAbundancy y n)
  let A₁ := (Icc 1 N).filter (fun n ↦ ε < tailLogAbundancy y (n + 1))
  have hsub : errorSetE1 x y ε ⊆ A₀ ∪ A₁ := by
    intro n hn
    rw [errorSetE1, mem_filter, mem_Icc] at hn
    have hnN : n ∈ Icc 1 N := mem_Icc.mpr ⟨hn.1.1, by omega⟩
    rw [mem_union]
    exact hn.2.imp (fun h ↦ mem_filter.mpr ⟨hnN, h⟩) (fun h ↦ mem_filter.mpr ⟨hnN, h⟩)
  have hA₀ : ε * (A₀.card : ℝ) ≤ ∑ n ∈ Icc 1 N, tailLogAbundancy y n := by
    calc ε * (A₀.card : ℝ)
        = ∑ _n ∈ A₀, ε := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ A₀, tailLogAbundancy y n := sum_le_sum fun n hn ↦ (mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ Icc 1 N, tailLogAbundancy y n :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ tailLogAbundancy_nonneg y _
  have hA₁ : ε * (A₁.card : ℝ) ≤ ∑ n ∈ Icc 1 N, tailLogAbundancy y (n + 1) := by
    calc ε * (A₁.card : ℝ)
        = ∑ _n ∈ A₁, ε := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ A₁, tailLogAbundancy y (n + 1) :=
          sum_le_sum fun n hn ↦ (mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ Icc 1 N, tailLogAbundancy y (n + 1) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ tailLogAbundancy_nonneg y _
  have hshift : ∑ n ∈ Icc 1 N, tailLogAbundancy y (n + 1) ≤
      ∑ m ∈ Icc 1 (N + 1), tailLogAbundancy y m := by
    have himg : ∑ n ∈ Icc 1 N, tailLogAbundancy y (n + 1) =
        ∑ m ∈ (Icc 1 N).image (fun n ↦ n + 1), tailLogAbundancy y m := by
      rw [sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
    rw [himg]
    refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ tailLogAbundancy_nonneg y _)
    rcases mem_image.mp hm with ⟨n, hn, rfl⟩
    have hn1 := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (x + 1) := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have : ((N + 1 : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) + 2 := by simp [N]; ring
    linarith
  have htsum_nonneg : 0 ≤
      ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0 :=
    tsum_nonneg fun p ↦ by
      split_ifs with hp
      · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      · exact le_rfl
  have hmom0 : ∑ n ∈ Icc 1 N, tailLogAbundancy y n ≤
      2 * ((N + 1 : ℕ) : ℝ) *
        ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0 :=
    (sum_Icc_tailLogAbundancy_le N y).trans (by gcongr; exact_mod_cast Nat.le_succ N)
  have hmom1 : ∑ m ∈ Icc 1 (N + 1), tailLogAbundancy y m ≤
      2 * ((N + 1 : ℕ) : ℝ) *
        ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0 :=
    sum_Icc_tailLogAbundancy_le (N + 1) y
  have hcard_le : ((errorSetE1 x y ε).card : ℝ) ≤ (A₀.card : ℝ) + (A₁.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have htsum := tsum_prime_gt_one_div_mul_sub_one_le hy
  have hy_pos : 0 < y := (Real.exp_pos 1).trans hy
  have hlogy_pos : 0 < Real.log y := by
    have h1 : 1 < Real.log y := by
      have := Real.log_lt_log (Real.exp_pos 1) hy
      rwa [Real.log_exp] at this
    linarith
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hx1_pos : 0 < x + 1 := by linarith
  have hmul : ε * ((errorSetE1 x y ε).card : ℝ) ≤
      (64 * Real.log 4 * (x + 1)) / (y * Real.log y) := by
    calc ε * ((errorSetE1 x y ε).card : ℝ)
        ≤ ε * (A₀.card : ℝ) + ε * (A₁.card : ℝ) := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hcard_le hε.le
      _ ≤ 4 * ((N + 1 : ℕ) : ℝ) *
            ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
          linarith
      _ ≤ 4 * (2 * (x + 1)) * ((8 * Real.log 4) / (y * Real.log y)) := by gcongr
      _ = (64 * Real.log 4 * (x + 1)) / (y * Real.log y) := by ring
  rw [le_div_iff₀ (mul_pos (mul_pos hε hy_pos) hlogy_pos)]
  have hmul' := (le_div_iff₀ (mul_pos hy_pos hlogy_pos)).mp hmul
  linarith [show ε * ((errorSetE1 x y ε).card : ℝ) * (y * Real.log y) =
    ((errorSetE1 x y ε).card : ℝ) * (ε * y * Real.log y) by ring]

private lemma one_div_pow_succ_le_sub_pow {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    (1 / ((m + 1 : ℕ) : ℝ) ^ (r + 1)) ≤
      (1 / (r : ℝ)) * (1 / (m : ℝ) ^ r - 1 / ((m + 1 : ℕ) : ℝ) ^ r) := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hbinom : r * m ^ (r - 1) ≤ (m + 1) ^ r - m ^ r := by
    have h1 : m ^ r + r * m ^ (r - 1) ≤ (m + 1) ^ r := by
      have hexp := add_pow m 1 r
      have hmem1 : r - 1 ∈ range (r + 1) := mem_range.mpr (by omega)
      have hmem2 : r ∈ range (r + 1) := mem_range.mpr (by omega)
      have hne : r - 1 ≠ r := by omega
      have hsum : (∑ i ∈ ({r - 1, r} : Finset ℕ), m ^ i * 1 ^ (r - i) * r.choose i) ≤
          ∑ i ∈ range (r + 1), m ^ i * 1 ^ (r - i) * r.choose i :=
        sum_le_sum_of_subset fun i hi ↦ by
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl <;> assumption
      rw [sum_pair hne] at hsum
      have hch1 : r.choose (r - 1) = r := by
        have hsub1 : r - (r - 1) = 1 := by omega
        calc r.choose (r - 1) = r.choose (r - (r - 1)) :=
              (Nat.choose_symm (by omega : r - 1 ≤ r)).symm
          _ = r.choose 1 := by rw [hsub1]
          _ = r := Nat.choose_one_right r
      rw [hch1, Nat.choose_self] at hsum
      simp only [one_pow, mul_one] at hexp hsum
      linarith [hexp, show r * m ^ (r - 1) = m ^ (r - 1) * r by ring]
    omega
  have hbinom_r : (r : ℝ) * (m : ℝ) ^ (r - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ r - (m : ℝ) ^ r := by
    have hle : m ^ r ≤ (m + 1) ^ r := Nat.pow_le_pow_left (by omega) r
    exact_mod_cast hbinom
  have hpow_m : (m : ℝ) ^ r = (m : ℝ) * (m : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hpow_m1 : ((m + 1 : ℕ) : ℝ) ^ (r + 1) =
      ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ r := pow_succ' _ r
  have hsub_eq : (1 / (r : ℝ)) * (1 / (m : ℝ) ^ r - 1 / ((m + 1 : ℕ) : ℝ) ^ r) =
      (((m + 1 : ℕ) : ℝ) ^ r - (m : ℝ) ^ r) /
        ((r : ℝ) * ((m : ℝ) ^ r * ((m + 1 : ℕ) : ℝ) ^ r)) := by
    field_simp [hr_pos.ne', hm_pos.ne', hm1_pos.ne']
  rw [hsub_eq,
    div_le_div_iff₀ (pow_pos hm1_pos (r + 1))
      (mul_pos hr_pos (mul_pos (pow_pos hm_pos r) (pow_pos hm1_pos r)))]
  have h1 : 1 * ((r : ℝ) * ((m : ℝ) ^ r * ((m + 1 : ℕ) : ℝ) ^ r)) =
      (r : ℝ) * (m : ℝ) ^ (r - 1) * ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ r) := by
    rw [hpow_m]; ring
  have h2 : (((m + 1 : ℕ) : ℝ) ^ r - (m : ℝ) ^ r) * ((m + 1 : ℕ) : ℝ) ^ (r + 1) =
      (((m + 1 : ℕ) : ℝ) ^ r - (m : ℝ) ^ r) * (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ r) := by
    rw [hpow_m1]
  rw [h1, h2]
  have hm_le : (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ r ≤
      ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ r := by
    gcongr; exact_mod_cast Nat.le_succ m
  exact mul_le_mul hbinom_r hm_le (by positivity)
    (sub_nonneg.mpr (pow_le_pow_left₀ hm_pos.le (by exact_mod_cast Nat.le_succ m) r))

private lemma sum_Ico_sub_rev (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Ico a b, (f m - f (m + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

/-- Higher-power prime reciprocal sum bound: for `y : ℝ` and `1 ≤ r`,
$\sum_{p \le y} p^{-(r + 1)} \le 2 \cdot 2^{-r}$. -/
theorem sum_primesLE_one_div_pow_succ_le (y : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ) ^ (r + 1)) ≤ 2 * (1 / (2 : ℝ) ^ r) := by
  let M := max 2 ⌊y⌋₊
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Icc 2 M := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, hp.1.trans (le_max_right _ _)⟩
  have hle_Icc : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ) ^ (r + 1)) ≤
      ∑ n ∈ Icc 2 M, (1 / (n : ℝ) ^ (r + 1)) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hsplit : Icc 2 M = insert 2 (Icc 3 M) := by
    ext n; simp only [mem_Icc, mem_insert]; omega
  have h2_not : (2 : ℕ) ∉ Icc 3 M := by simp
  have htele : ∑ n ∈ Icc 3 M, (1 / (n : ℝ) ^ (r + 1)) ≤
      (1 / (r : ℝ)) * (1 / (2 : ℝ) ^ r - 1 / (M : ℝ) ^ r) := by
    have himg : Icc 3 M = (Ico 2 M).image (fun m ↦ m + 1) := by
      ext n; simp only [mem_Icc, mem_image, mem_Ico]
      refine ⟨fun ⟨h3, hM⟩ ↦ ⟨n - 1, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨m, ⟨h2, hM⟩, hn⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [himg, sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
    calc ∑ m ∈ Ico 2 M, (1 / ((m + 1 : ℕ) : ℝ) ^ (r + 1))
        ≤ ∑ m ∈ Ico 2 M,
            (1 / (r : ℝ)) * (1 / (m : ℝ) ^ r - 1 / ((m + 1 : ℕ) : ℝ) ^ r) :=
          sum_le_sum fun m hm ↦ one_div_pow_succ_le_sub_pow (mem_Ico.mp hm).1 hr
      _ = (1 / (r : ℝ)) *
            ∑ m ∈ Ico 2 M, (1 / (m : ℝ) ^ r - 1 / ((m + 1 : ℕ) : ℝ) ^ r) := by
          rw [← Finset.mul_sum]
      _ = (1 / (r : ℝ)) * (1 / (2 : ℝ) ^ r - 1 / (M : ℝ) ^ r) := by
          rw [sum_Ico_sub_rev (fun m ↦ 1 / (m : ℝ) ^ r) (le_max_left 2 ⌊y⌋₊)]
          simp only [M, Nat.cast_ofNat]
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hbound : (1 / (2 : ℝ) ^ (r + 1)) +
      (1 / (r : ℝ)) * (1 / (2 : ℝ) ^ r - 1 / (M : ℝ) ^ r) ≤ 2 * (1 / (2 : ℝ) ^ r) := by
    have h1 : (1 / (2 : ℝ) ^ (r + 1)) ≤ 1 / (2 : ℝ) ^ r :=
      one_div_le_one_div_of_le (pow_pos (by norm_num) r)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ r))
    have h2 : (1 / (r : ℝ)) * (1 / (2 : ℝ) ^ r - 1 / (M : ℝ) ^ r) ≤
        1 * (1 / (2 : ℝ) ^ r) := by
      refine mul_le_mul ((div_le_one hr_pos).mpr hr_ge1) ?_
        (sub_nonneg.mpr ?_) zero_le_one
      · linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) ^ r by positivity]
      · gcongr; exact_mod_cast le_max_left 2 ⌊y⌋₊
    linarith
  calc ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ) ^ (r + 1))
      ≤ ∑ n ∈ Icc 2 M, (1 / (n : ℝ) ^ (r + 1)) := hle_Icc
    _ = (1 / (2 : ℝ) ^ (r + 1)) + ∑ n ∈ Icc 3 M, (1 / (n : ℝ) ^ (r + 1)) := by
        rw [hsplit, sum_insert h2_not]; norm_num
    _ ≤ (1 / (2 : ℝ) ^ (r + 1)) +
          (1 / (r : ℝ)) * (1 / (2 : ℝ) ^ r - 1 / (M : ℝ) ^ r) := by gcongr
    _ ≤ 2 * (1 / (2 : ℝ) ^ r) := hbound

/-- Explicit upper bound on $\#E_2(x, y, r)$: for `0 ≤ x`, `y : ℝ`, and `1 ≤ r`,
`((errorSetE2 x y r).card : ℝ) ≤ 6 * x * (1 / (2 : ℝ) ^ r)`. -/
theorem card_errorSetE2_le {x y : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    ((errorSetE2 x y r).card : ℝ) ≤ 6 * x * (1 / (2 : ℝ) ^ r) := by
  by_cases hx1 : x < 1
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    have hempty : errorSetE2 x y r = ∅ := by
      ext n; simp only [errorSetE2, hfl, mem_filter, mem_Icc, notMem_empty, iff_false]; omega
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  push Not at hx1
  let N := ⌊x⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx1)
  have hsub : errorSetE2 x y r ⊆ (Nat.primesLE ⌊y⌋₊).biUnion (fun p ↦
      ((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n)) ∪
        ((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n + 1))) := by
    intro n hn
    rw [errorSetE2, mem_filter, mem_Icc] at hn
    obtain ⟨hn_Icc, p, hp, hexp⟩ := hn
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    rw [mem_biUnion]
    refine ⟨p, hp, mem_union.mpr ?_⟩
    rcases hexp with h1 | h2
    · refine Or.inl (mem_filter.mpr ⟨mem_Icc.mpr hn_Icc, ?_⟩)
      exact (hp_prime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    · refine Or.inr (mem_filter.mpr ⟨mem_Icc.mpr hn_Icc, ?_⟩)
      exact (hp_prime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have hcard : ((errorSetE2 x y r).card : ℝ) ≤
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, (3 * x * (1 / (p : ℝ) ^ (r + 1))) := by
    have hnat : (errorSetE2 x y r).card ≤
        ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          (((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n)).card +
            ((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n + 1)).card) :=
      (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun p _ ↦ card_union_le _ _))
    have hcast : ((errorSetE2 x y r).card : ℝ) ≤
        ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          ((((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n)).card : ℝ) +
            (((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n + 1)).card : ℝ)) := by
      exact_mod_cast hnat
    refine hcast.trans (sum_le_sum fun p hp ↦ ?_)
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hd_pos : 0 < p ^ (r + 1) := pow_pos hp_prime.pos (r + 1)
    have hN1_le : (N : ℝ) + 1 ≤ 2 * x := by
      linarith [Nat.floor_le hx]
    have hc1 : (((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n)).card : ℝ) ≤
        x * (1 / (p : ℝ) ^ (r + 1)) := by
      calc (((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n)).card : ℝ)
          ≤ ((N / p ^ (r + 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr (card_Icc_filter_dvd_le N (p ^ (r + 1)) hd_pos)
        _ ≤ (N : ℝ) / ((p ^ (r + 1) : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ x / (p : ℝ) ^ (r + 1) := by
            push_cast; exact div_le_div_of_nonneg_right (Nat.floor_le hx) (by positivity)
        _ = x * (1 / (p : ℝ) ^ (r + 1)) := by ring
    have hc2 : (((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n + 1)).card : ℝ) ≤
        2 * x * (1 / (p : ℝ) ^ (r + 1)) := by
      calc (((Icc 1 N).filter (fun n ↦ p ^ (r + 1) ∣ n + 1)).card : ℝ)
          ≤ (((N + 1) / p ^ (r + 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr (card_Icc_filter_succ_dvd_le N (p ^ (r + 1)) hd_pos)
        _ ≤ ((N + 1 : ℕ) : ℝ) / ((p ^ (r + 1) : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ (2 * x) / (p : ℝ) ^ (r + 1) := by
            push_cast; exact div_le_div_of_nonneg_right hN1_le (by positivity)
        _ = 2 * x * (1 / (p : ℝ) ^ (r + 1)) := by ring
    linarith
  calc ((errorSetE2 x y r).card : ℝ)
      ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, (3 * x * (1 / (p : ℝ) ^ (r + 1))) := hcard
    _ = 3 * x * ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ) ^ (r + 1)) := by rw [← Finset.mul_sum]
    _ ≤ 3 * x * (2 * (1 / (2 : ℝ) ^ r)) :=
        mul_le_mul_of_nonneg_left (sum_primesLE_one_div_pow_succ_le y hr) (by positivity)
    _ = 6 * x * (1 / (2 : ℝ) ^ r) := by ring

end ErrorBounds

end Papers.arxiv_2605_21524
