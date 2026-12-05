module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20201.MajBijection

/-!
# Uniform-Multiset $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ Equidistribution and Worked Table

Establishes the uniform-multiset $r$-Euler-Mahonian equidistribution of
$(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ in Lean with standard Lean axioms, records the
repaired fiberwise threshold identity and concrete counterexample for the uniform-multiset
induction step, and verifies the complete 30-multipermutation statistic table and bivariate
generating polynomials on $M = \{1, 2^2, 3^2\}$:

1. **Uniform-multiset $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ equidistribution**:
   `bivGenPoly_gDes_gMaj_eq_rDes_rMaj_of_lt`, `bivGenPoly_gDes_gMaj_const_eq_rDes_rMaj`,
   `isREulerMahonian_gDes_gMaj_const`, `sum_pow_gDes_gMaj_const_eq`, the repaired fiberwise
   threshold expansion `sum_pow_gMaj_filter_gDes_const_eq_rMaj_sum` and
   `sum_pow_rMaj_filter_rDes_const_eq`, and the permutation specializations
   `isREulerMahonian_gDes_gMaj_permWords` and `sum_pow_gDes_gMaj_perm_eq`.
2. **Threshold counterexample on $M = \{1^2, 2^2, 3^2\}$**:
   `regular_proof_k_sub_one_threshold_counterexample` and
   `regular_proof_r_sub_one_threshold_counterexample` showing that replacing $(g + \ell - 2) k$
   by $(g + \ell - 2)(k - 1)$ (or $(r - 1)(k - 1)$) changes the fiber generating polynomial at
   $n = 3$, $k = 2$, $g = 2$, $\ell = 1$, $t = 1$.
3. **Complete 30-row table and bivariate polynomials on $\mathfrak{S}_{\{1, 2^2, 3^2\}}$**:
   `table1Entries`, `table1Entries_nodup`, `table1Entries_toFinset_eq_multiPerms`,
   `table1_verification`, `example_bivGenPoly_desLevel2_1_22_32`,
   `remark_1_9_bivGenPoly_rDes2_eq`, and `remark_1_9_bivGenPoly_ne`.

## Main declarations

- `Papers.arxiv_2601_20201.bivGenPoly_gDes_gMaj_const_eq_rDes_rMaj`,
  `Papers.arxiv_2601_20201.isREulerMahonian_gDes_gMaj_const`,
  `Papers.arxiv_2601_20201.sum_pow_gDes_gMaj_const_eq`: $(g + \ell - 1)$-Euler-Mahonian
  equidistribution of $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ over uniform multisets
  $M = \{1^c, \dots, n^c\}$.
- `Papers.arxiv_2601_20201.sum_pow_gMaj_filter_gDes_const_eq_rMaj_sum`,
  `Papers.arxiv_2601_20201.regular_proof_k_sub_one_threshold_counterexample`: sharp fiberwise
  uniform-multiset recurrence with threshold $t + (g + \ell - 2) c$ and concrete counterexample
  for the $(k - 1)$-scaled expression.
- `Papers.arxiv_2601_20201.isREulerMahonian_gDes_gMaj_permWords`,
  `Papers.arxiv_2601_20201.sum_pow_gDes_gMaj_perm_eq`: permutation specialization over
  $\mathfrak{S}_n$.
- `Papers.arxiv_2601_20201.table1Entries`, `Papers.arxiv_2601_20201.table1_verification`,
  `Papers.arxiv_2601_20201.example_bivGenPoly_desLevel2_1_22_32`,
  `Papers.arxiv_2601_20201.remark_1_9_bivGenPoly_rDes2_eq`,
  `Papers.arxiv_2601_20201.remark_1_9_bivGenPoly_ne`: complete evaluation on
  $\mathfrak{S}_{\{1, 2^2, 3^2\}}$ and failure of $2$-Euler-Mahonianity on non-uniform multisets.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Section 1 (lines
261–265 and 447–543) and Section 2 (lines 667–694):
- Section 1, lines 261–265: `isREulerMahonian_gDes_gMaj_permWords`,
  `sum_pow_gDes_gMaj_perm_eq`.
- Section 1, lines 447–518 (Table 1 `\label{table1}` and polynomial display): `table1Entries`,
  `table1Entries_nodup`, `table1Entries_toFinset_eq_multiPerms`, `table1_verification`,
  `example_bivGenPoly_desLevel2_1_22_32`.
- Section 1, lines 531–543 (Remark 1.9): `remark_1_9_bivGenPoly_rDes2_eq`,
  `remark_1_9_bivGenPoly_ne`.
- Section 2, lines 667–694 (Proof of Theorem 1.8 `\label{th-regular}` and Equation `(2.8)`):
  `bivGenPoly_gDes_gMaj_eq_rDes_rMaj_of_lt`, `bivGenPoly_gDes_gMaj_const_eq_rDes_rMaj`,
  `isREulerMahonian_gDes_gMaj_const`, `sum_pow_gDes_gMaj_const_eq`,
  `sum_pow_gMaj_filter_gDes_const_eq_rMaj_sum`, `sum_pow_rMaj_filter_rDes_const_eq`,
  `regular_proof_k_sub_one_threshold_counterexample`,
  `regular_proof_r_sub_one_threshold_counterexample`.

## Formalization Notes

- **Multiplicity factor `(k - 1)` vs. `k` in displayed Equation `(2.8)` of the Proof of Theorem
  1.8 (`den1.31.tex`, Section 2, lines 684 and 687, `arXiv:2601.20201v1`)**: For a uniform
  multiset $M = \{1^k, 2^k, \dots, n^k\}$ with $n \ge g + \ell$, line 676 notes that
  $\kappa = \delta_\ell + \gamma_g = (g + \ell - 2) k$, whereas lines 684 and 687 substitute
  $t + (g + \ell - 2)(k - 1)$ and $t + (r - 1)(k - 1)$ into the partition diagonal bounds. On
  $M = \{1^2, 2^2, 3^2\}$ (`n = 3`, `k = 2`, `g = 2`, `\ell = 1`, `r = 2`, `t = 1`), the fiber
  generating polynomial $\sum_{w \in \mathfrak{S}_M,\, g\mathrm{des}_\ell(w) = 1}
  q^{g\mathrm{maj}_\ell(w)}$ has value $48$ at $q = 1$, while the $(k - 1)$-scaled sum has value
  $54$ (`regular_proof_k_sub_one_threshold_counterexample`,
  `regular_proof_r_sub_one_threshold_counterexample`). Retaining $\kappa = (g + \ell - 2) k =
  (r - 1) k$ yields the exact identity (`sum_pow_gMaj_filter_gDes_const_eq_rMaj_sum`,
  `sum_pow_rMaj_filter_rDes_const_eq`) and completes the induction for Theorem 1.8.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

/-! ### 1. Uniform-Multiset `(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)` Equidistribution -/

section UniformMajEquidistribution

private lemma initMults_const_succ (n₀ c : ℕ) :
    initMults (fun _ : Fin (n₀ + 1) ↦ c) = fun _ : Fin n₀ ↦ c := by
  ext i
  rw [initMults_apply]

private lemma lastMult_const_succ (n₀ c : ℕ) :
    lastMult (fun _ : Fin (n₀ + 1) ↦ c) = c := by
  rw [lastMult_of_one_le _ (Nat.succ_pos n₀)]

private lemma rDes_eq_gDes (r : ℕ) : rDes r = gDes r 1 := by
  funext w; exact rDes_def r w

private lemma rMaj_eq_gMaj (r : ℕ) : rMaj r = gMaj r 1 := by
  funext w; exact rMaj_def r w

private lemma fiber_sum_pow_eq_of_bivGenPoly_eq {n : ℕ} {k : Fin n → ℕ}
    {st₁ st₂ st₃ st₄ : List ℕ → ℕ}
    (h : bivGenPoly k st₁ st₂ = bivGenPoly k st₃ st₄)
    {R : Type*} [CommSemiring R] (q : R) (s : ℕ) :
    (∑ w ∈ (multiPerms k).filter (fun w ↦ st₁ w = s), q ^ st₂ w) =
      ∑ w ∈ (multiPerms k).filter (fun w ↦ st₃ w = s), q ^ st₄ w := by
  have hcard := bivGenPoly_eq_iff_card_filter.mp h
  let S₁ := (multiPerms k).filter (fun w ↦ st₁ w = s)
  let S₂ := (multiPerms k).filter (fun w ↦ st₃ w = s)
  let D : Finset ℕ := S₁.image st₂ ∪ S₂.image st₄
  have h1 : (∑ w ∈ S₁, q ^ st₂ w) = ∑ d ∈ D, (S₁.filter fun w ↦ st₂ w = d).card • q ^ d := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun w hw ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem st₂ hw))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun w hw ↦ congrArg (q ^ ·) (Finset.mem_filter.mp hw).2
  have h2 : (∑ w ∈ S₂, q ^ st₄ w) = ∑ d ∈ D, (S₂.filter fun w ↦ st₄ w = d).card • q ^ d := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun w hw ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem st₄ hw))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun w hw ↦ congrArg (q ^ ·) (Finset.mem_filter.mp hw).2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd : (S₁.filter fun w ↦ st₂ w = d).card = (S₂.filter fun w ↦ st₄ w = d).card := by
    simpa only [S₁, S₂, Finset.filter_filter] using hcard s d
  rw [hd]

/-- When `n < g + l`, both `(gDes g l, gMaj g l)` and
`(rDes (g + l - 1), rMaj (g + l - 1))` collapse to `(0, inv)` on `multiPerms k`, so their
bivariate generating polynomials coincide on any multiset `k : Fin n → ℕ`. -/
theorem bivGenPoly_gDes_gMaj_eq_rDes_rMaj_of_lt {n : ℕ} (k : Fin n → ℕ) {g l : ℕ}
    (hn : n < g + l) :
    bivGenPoly k (gDes g l) (gMaj g l) =
      bivGenPoly k (rDes (g + l - 1)) (rMaj (g + l - 1)) := by
  have hr_lt : n < (g + l - 1) + 1 := by omega
  rw [bivGenPoly_def, bivGenPoly_def]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [gDes_eq_zero_of_lt hw hn, gMaj_eq_inv_of_lt hw hn, rDes_def, rMaj_def,
    gDes_eq_zero_of_lt hw hr_lt, gMaj_eq_inv_of_lt hw hr_lt]

/-- On any uniform multiset $M = \{1^c, 2^c, \dots, n^c\}$ with `1 ≤ g` and `1 ≤ l`, the
bivariate generating polynomial of $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ coincides with that
of $(r\mathrm{des}, r\mathrm{maj})$ where $r = g + \ell - 1$. -/
theorem bivGenPoly_gDes_gMaj_const_eq_rDes_rMaj {n : ℕ} (c : ℕ) {g l : ℕ}
    (hg : 1 ≤ g) (hl : 1 ≤ l) :
    bivGenPoly (fun _ : Fin n ↦ c) (gDes g l) (gMaj g l) =
      bivGenPoly (fun _ : Fin n ↦ c) (rDes (g + l - 1)) (rMaj (g + l - 1)) := by
  induction n with
  | zero =>
    exact bivGenPoly_gDes_gMaj_eq_rDes_rMaj_of_lt _ (by omega)
  | succ n₀ ih =>
    by_cases hlt : n₀ + 1 < g + l
    · exact bivGenPoly_gDes_gMaj_eq_rDes_rMaj_of_lt _ hlt
    · have hgl : g + l ≤ n₀ + 1 := Nat.le_of_not_lt hlt
      rw [bivGenPoly_eq_iff_fiber_poly_eq]
      intro t
      rw [sum_pow_gMaj_filter_gDes_eq (Polynomial.X : Polynomial ℤ)
          (fun _ : Fin (n₀ + 1) ↦ c) hg hgl t,
        rDes_eq_gDes (g + l - 1), rMaj_eq_gMaj (g + l - 1),
        sum_pow_gMaj_filter_gDes_eq (Polynomial.X : Polynomial ℤ)
          (fun _ : Fin (n₀ + 1) ↦ c) (by omega) (by omega) t,
        initMults_const_succ, lastMult_const_succ,
        deltaSum_add_gammaSum_const_eq_r c hg hl hgl]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hfib := fiber_poly_eq_of_bivGenPoly_eq ih s
      rw [rDes_eq_gDes (g + l - 1), rMaj_eq_gMaj (g + l - 1)] at hfib
      rw [hfib]

/-- For all `n, c : ℕ` and `1 ≤ g`, `1 ≤ l`, the pair $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$
is $(g + \ell - 1)$-Euler-Mahonian over the uniform multiset $M = \{1^c, 2^c, \dots, n^c\}$. -/
theorem isREulerMahonian_gDes_gMaj_const {n : ℕ} (c : ℕ) {g l : ℕ}
    (hg : 1 ≤ g) (hl : 1 ≤ l) :
    IsREulerMahonian (g + l - 1) (fun _ : Fin n ↦ c) (gDes g l) (gMaj g l) := by
  rw [isREulerMahonian_def]
  exact bivGenPoly_gDes_gMaj_const_eq_rDes_rMaj c hg hl

/-- Universal commutative-semiring bivariate generating-sum identity for
$(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ and $(r\mathrm{des}, r\mathrm{maj})$ ($r = g + \ell - 1$)
over any uniform multiset $M = \{1^c, 2^c, \dots, n^c\}$. -/
theorem sum_pow_gDes_gMaj_const_eq {R : Type*} [CommSemiring R] (t q : R) {n : ℕ} (c : ℕ)
    {g l : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) :
    (∑ w ∈ multiPerms (fun _ : Fin n ↦ c), t ^ gDes g l w * q ^ gMaj g l w) =
      ∑ w ∈ multiPerms (fun _ : Fin n ↦ c),
        t ^ rDes (g + l - 1) w * q ^ rMaj (g + l - 1) w :=
  (isREulerMahonian_gDes_gMaj_const c hg hl).sum_pow_mul_pow_eq t q

/-- Repaired fiberwise expansion on a uniform multiset $M = \{1^c, \dots, (n_0 + 1)^c\}$ with
`1 ≤ g`, `1 ≤ l`, and `g + l ≤ n₀ + 1`, expressing the $g\mathrm{des}_\ell(w) = t$ fiber sum of
$q^{g\mathrm{maj}_\ell(w)}$ in terms of lower-alphabet $r\mathrm{des}$-fibers ($r = g + \ell - 1$)
and bounded partitions with diagonal threshold $t + (g + \ell - 2) c$. -/
theorem sum_pow_gMaj_filter_gDes_const_eq_rMaj_sum {R : Type*} [CommSemiring R] (q : R)
    {n₀ : ℕ} (c : ℕ) {g l : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) (hgl : g + l ≤ n₀ + 1) (t : ℕ) :
    (∑ w ∈ (multiPerms (fun _ : Fin (n₀ + 1) ↦ c)).filter (fun w ↦ gDes g l w = t),
        q ^ gMaj g l w) =
      ∑ s ∈ Finset.Iic t,
        (∑ w' ∈ (multiPerms (fun _ : Fin n₀ ↦ c)).filter
            (fun w' ↦ rDes (g + l - 1) w' = s),
          q ^ rMaj (g + l - 1) w') *
        (∑ lam ∈ (boundedPartitions c (multSum (fun _ : Fin n₀ ↦ c))).filter
            (fun lam ↦ PartDiagCond lam (t - s) (t + (g + l - 2) * c)),
          q ^ partWeight lam) := by
  rw [sum_pow_gMaj_filter_gDes_eq q (fun _ : Fin (n₀ + 1) ↦ c) hg hgl t,
    initMults_const_succ, lastMult_const_succ,
    deltaSum_add_gammaSum_const c hg hl hgl]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fiber_sum_pow_eq_of_bivGenPoly_eq
    (bivGenPoly_gDes_gMaj_const_eq_rDes_rMaj (n := n₀) c hg hl) q s]

/-- Companion identity collapsing the $(r - 1) c$-threshold sum ($r = g + \ell - 1$) back to the
$r\mathrm{des}(w) = t$ fiber sum of $q^{r\mathrm{maj}(w)}$ on $M = \{1^c, \dots, (n_0 + 1)^c\}$. -/
theorem sum_pow_rMaj_filter_rDes_const_eq {R : Type*} [CommSemiring R] (q : R)
    {n₀ : ℕ} (c : ℕ) {g l : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) (hgl : g + l ≤ n₀ + 1) (t : ℕ) :
    (∑ s ∈ Finset.Iic t,
        (∑ w' ∈ (multiPerms (fun _ : Fin n₀ ↦ c)).filter
            (fun w' ↦ rDes (g + l - 1) w' = s),
          q ^ rMaj (g + l - 1) w') *
        (∑ lam ∈ (boundedPartitions c (multSum (fun _ : Fin n₀ ↦ c))).filter
            (fun lam ↦ PartDiagCond lam (t - s) (t + ((g + l - 1) - 1) * c)),
          q ^ partWeight lam)) =
      ∑ w ∈ (multiPerms (fun _ : Fin (n₀ + 1) ↦ c)).filter
          (fun w ↦ rDes (g + l - 1) w = t),
        q ^ rMaj (g + l - 1) w := by
  have hsub : ((g + l - 1) - 1) * c =
      deltaSum (fun _ : Fin (n₀ + 1) ↦ c) 1 +
        gammaSum (fun _ : Fin (n₀ + 1) ↦ c) (g + l - 1) := by
    rw [deltaSum_one, zero_add, gammaSum_const c (by omega) (by omega)]
  rw [rDes_eq_gDes (g + l - 1), rMaj_eq_gMaj (g + l - 1),
    sum_pow_gMaj_filter_gDes_eq q (fun _ : Fin (n₀ + 1) ↦ c) (by omega) (by omega) t,
    initMults_const_succ, lastMult_const_succ, ← hsub]

private lemma sum_perm_eq_sum_multiPerms_const_one {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : List ℕ → R) :
    (∑ π : Equiv.Perm (Fin n), f (permToWord π)) =
      ∑ w ∈ multiPerms (fun _ : Fin n ↦ 1), f w := by
  have hcoe : (∑ π : Equiv.Perm (Fin n), f (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n), f (permEquivPermWords n π : List ℕ) :=
    Finset.sum_congr rfl fun π _ ↦ by rw [permEquivPermWords_apply_coe]
  rw [hcoe, Equiv.sum_comp (permEquivPermWords n) (fun w : permWords n ↦ f w.1),
    Finset.sum_coe_sort (permWords n), permWords_def]

/-- Permutation specialization: for `1 ≤ g` and `1 ≤ l`, $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$
is $(g + \ell - 1)$-Euler-Mahonian over `permWords n` (`multiPerms (fun _ : Fin n ↦ 1)`). -/
theorem isREulerMahonian_gDes_gMaj_permWords {n g l : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l) :
    IsREulerMahonian (g + l - 1) (fun _ : Fin n ↦ 1) (gDes g l) (gMaj g l) :=
  isREulerMahonian_gDes_gMaj_const 1 hg hl

/-- Permutation bivariate generating-sum identity over `Equiv.Perm (Fin n)`: for `1 ≤ g` and
`1 ≤ l`, $(g\mathrm{des}_\ell, g\mathrm{maj}_\ell)$ and $(r\mathrm{des}, r\mathrm{maj})$ with
$r = g + \ell - 1$ have identical bivariate sums over $\mathfrak{S}_n$. -/
theorem sum_pow_gDes_gMaj_perm_eq {R : Type*} [CommSemiring R] (t q : R) (n : ℕ) {g l : ℕ}
    (hg : 1 ≤ g) (hl : 1 ≤ l) :
    (∑ π : Equiv.Perm (Fin n), t ^ gDes g l (permToWord π) * q ^ gMaj g l (permToWord π)) =
      ∑ π : Equiv.Perm (Fin n),
        t ^ rDes (g + l - 1) (permToWord π) * q ^ rMaj (g + l - 1) (permToWord π) := by
  rw [sum_perm_eq_sum_multiPerms_const_one n
      (fun w ↦ t ^ gDes g l w * q ^ gMaj g l w),
    sum_perm_eq_sum_multiPerms_const_one n
      (fun w ↦ t ^ rDes (g + l - 1) w * q ^ rMaj (g + l - 1) w)]
  exact sum_pow_gDes_gMaj_const_eq t q 1 hg hl

end UniformMajEquidistribution

/-! ### 2. Threshold Counterexample on `M = \{1^2, 2^2, 3^2\}` -/

section ThresholdCounterexample

private lemma card_multiPerms_2_2 : (multiPerms (fun _ : Fin 2 ↦ 2)).card = 6 := by
  have hsnoc1 : (fun _ : Fin 2 ↦ 2) = Fin.snoc (fun _ : Fin 1 ↦ 2) 2 := by
    ext i; fin_cases i <;> rfl
  have hsnoc0 : (fun _ : Fin 1 ↦ 2) = Fin.snoc (fun _ : Fin 0 ↦ 2) 2 := by
    ext i; fin_cases i; rfl
  have hm0 : (multiPerms (fun _ : Fin 0 ↦ 2)).card = 1 := by
    have heq : multiPerms (fun _ : Fin 0 ↦ 2) = {[]} := by
      ext w; simp [mem_multiPerms_iff]
    rw [heq, Finset.card_singleton]
  have hm1 : multSum (fun _ : Fin 1 ↦ 2) = 2 := by
    rw [multSum_def, Fin.sum_univ_one]
  rw [hsnoc1, card_multiPerms_snoc, hm1, hsnoc0, card_multiPerms_snoc, multSum_zero, hm0]
  decide

private lemma card_partDiagCond_2_4_thresh_3 :
    ((boundedPartitions 2 4).filter (fun lam ↦ PartDiagCond lam 1 3)).card = 8 := by
  rw [boundedPartitions_def]
  decide

private lemma card_partDiagCond_2_4_thresh_2 :
    ((boundedPartitions 2 4).filter (fun lam ↦ PartDiagCond lam 1 2)).card = 9 := by
  rw [boundedPartitions_def]
  decide

/-- Concrete counterexample on $M = \{1^2, 2^2, 3^2\}$ (`n = 3`, `c = 2`, `g = 2`, `l = 1`,
`t = 1`) showing that scaling the partition threshold by `c - 1` (`1 + (2 + 1 - 2) * (2 - 1) = 2`)
instead of `c` (`1 + (2 + 1 - 2) * 2 = 3`) alters the fiber generating polynomial (`48 ≠ 54` at
$X = 1$). -/
theorem regular_proof_k_sub_one_threshold_counterexample :
    (∑ w ∈ (multiPerms (fun _ : Fin 3 ↦ 2)).filter (fun w ↦ gDes 2 1 w = 1),
        (Polynomial.X : Polynomial ℤ) ^ gMaj 2 1 w) ≠
      ∑ s ∈ Finset.Iic 1,
        (∑ w' ∈ (multiPerms (fun _ : Fin 2 ↦ 2)).filter (fun w' ↦ rDes 2 w' = s),
          (Polynomial.X : Polynomial ℤ) ^ rMaj 2 w') *
        (∑ lam ∈ (boundedPartitions 2 (multSum (fun _ : Fin 2 ↦ 2))).filter
            (fun lam ↦ PartDiagCond lam (1 - s) (1 + (2 + 1 - 2) * (2 - 1))),
          (Polynomial.X : Polynomial ℤ) ^ partWeight lam) := by
  intro heq
  have h1 := sum_pow_gMaj_filter_gDes_const_eq_rMaj_sum (Polynomial.X : Polynomial ℤ) 2
    (g := 2) (l := 1) (n₀ := 2) (by decide) (by decide) (by decide) 1
  rw [h1] at heq
  have heval := congrArg (Polynomial.evalRingHom 1) heq
  simp only [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, one_pow, Finset.sum_const] at heval
  have hm_sum : multSum (fun _ : Fin 2 ↦ 2) = 4 := by
    rw [multSum_def, Fin.sum_univ_two]
  have hf0 : ((multiPerms (fun _ : Fin 2 ↦ 2)).filter (fun w' ↦ rDes 2 w' = 0)) =
      multiPerms (fun _ : Fin 2 ↦ 2) := by
    rw [Finset.filter_eq_self]
    intro w' hw'
    rw [rDes_def]
    exact gDes_eq_zero_of_lt hw' (by decide)
  have hf1 : ((multiPerms (fun _ : Fin 2 ↦ 2)).filter (fun w' ↦ rDes 2 w' = 1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w' hw'
    rw [rDes_def, gDes_eq_zero_of_lt hw' (by decide)]
    decide
  have hIic : (Finset.Iic 1 : Finset ℕ) = insert 0 {1} := by decide
  rw [hm_sum, hIic, Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton, hf0, hf1, card_multiPerms_2_2,
    Finset.card_empty] at heval
  change ((6 : ℤ) * ↑((boundedPartitions 2 4).filter (fun lam ↦ PartDiagCond lam 1 3)).card +
      0 * _) =
    (6 : ℤ) * ↑((boundedPartitions 2 4).filter (fun lam ↦ PartDiagCond lam 1 2)).card +
      0 * _ at heval
  rw [card_partDiagCond_2_4_thresh_3, card_partDiagCond_2_4_thresh_2] at heval
  omega

/-- Companion counterexample for the $(r - 1)(c - 1)$ threshold expression on
$M = \{1^2, 2^2, 3^2\}$ (`r = 2`, `c = 2`, `t = 1`). -/
theorem regular_proof_r_sub_one_threshold_counterexample :
    (∑ w ∈ (multiPerms (fun _ : Fin 3 ↦ 2)).filter (fun w ↦ gDes 2 1 w = 1),
        (Polynomial.X : Polynomial ℤ) ^ gMaj 2 1 w) ≠
      ∑ s ∈ Finset.Iic 1,
        (∑ w' ∈ (multiPerms (fun _ : Fin 2 ↦ 2)).filter (fun w' ↦ rDes 2 w' = s),
          (Polynomial.X : Polynomial ℤ) ^ rMaj 2 w') *
        (∑ lam ∈ (boundedPartitions 2 (multSum (fun _ : Fin 2 ↦ 2))).filter
            (fun lam ↦ PartDiagCond lam (1 - s) (1 + (2 - 1) * (2 - 1))),
          (Polynomial.X : Polynomial ℤ) ^ partWeight lam) :=
  regular_proof_k_sub_one_threshold_counterexample

end ThresholdCounterexample

/-! ### 3. Complete 30-Row Statistic Table and Bivariate Polynomials on `\{1, 2^2, 3^2\}` -/

section Table1AndRemark

/-- The 30 multipermutations of $M = \{1, 2^2, 3^2\}$ paired with their five statistic pairs
`((2des, 2maj), (des_2, maj_2), (exc_2, den_2), (exc_2, den), (exc_2, den_3))`. -/
def table1Entries :
    List (List ℕ × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  [([1, 2, 2, 3, 3], (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)),
   ([1, 2, 3, 2, 3], (0, 1), (1, 3), (1, 3), (1, 3), (1, 3)),
   ([1, 2, 3, 3, 2], (0, 2), (1, 4), (1, 4), (1, 4), (1, 4)),
   ([1, 3, 2, 2, 3], (0, 2), (1, 2), (1, 2), (1, 2), (1, 2)),
   ([1, 3, 2, 3, 2], (0, 3), (2, 6), (1, 3), (1, 3), (1, 3)),
   ([1, 3, 3, 2, 2], (0, 4), (1, 3), (2, 6), (2, 6), (2, 6)),
   ([2, 1, 2, 3, 3], (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)),
   ([2, 1, 3, 2, 3], (0, 2), (1, 4), (1, 4), (1, 4), (1, 4)),
   ([2, 1, 3, 3, 2], (0, 3), (1, 5), (1, 5), (1, 5), (1, 5)),
   ([2, 2, 1, 3, 3], (0, 2), (0, 2), (0, 2), (0, 2), (0, 2)),
   ([2, 2, 3, 1, 3], (1, 5), (0, 3), (1, 5), (1, 5), (1, 5)),
   ([2, 2, 3, 3, 1], (1, 6), (0, 4), (1, 6), (1, 6), (1, 6)),
   ([2, 3, 1, 2, 3], (1, 4), (0, 2), (1, 3), (1, 3), (1, 3)),
   ([2, 3, 1, 3, 2], (1, 5), (1, 6), (1, 4), (1, 4), (1, 4)),
   ([2, 3, 2, 1, 3], (0, 3), (1, 5), (1, 4), (1, 4), (1, 4)),
   ([2, 3, 2, 3, 1], (1, 7), (1, 6), (1, 5), (1, 5), (1, 5)),
   ([2, 3, 3, 1, 2], (1, 6), (0, 3), (2, 7), (2, 7), (2, 7)),
   ([2, 3, 3, 2, 1], (0, 4), (1, 7), (2, 8), (2, 8), (2, 8)),
   ([3, 1, 2, 2, 3], (1, 3), (0, 1), (0, 1), (0, 1), (0, 1)),
   ([3, 1, 2, 3, 2], (1, 4), (1, 5), (0, 2), (0, 2), (0, 2)),
   ([3, 1, 3, 2, 2], (1, 5), (1, 4), (1, 5), (1, 5), (1, 5)),
   ([3, 2, 1, 2, 3], (0, 3), (1, 3), (0, 2), (0, 2), (0, 2)),
   ([3, 2, 1, 3, 2], (0, 4), (2, 7), (0, 3), (0, 3), (0, 3)),
   ([3, 2, 2, 1, 3], (0, 4), (1, 4), (0, 3), (0, 3), (0, 3)),
   ([3, 2, 2, 3, 1], (1, 8), (1, 5), (0, 4), (0, 4), (0, 4)),
   ([3, 2, 3, 1, 2], (1, 7), (1, 4), (1, 6), (1, 6), (1, 6)),
   ([3, 2, 3, 2, 1], (0, 5), (2, 8), (1, 7), (1, 7), (1, 7)),
   ([3, 3, 1, 2, 2], (1, 6), (0, 2), (1, 4), (1, 4), (1, 4)),
   ([3, 3, 2, 1, 2], (0, 5), (1, 5), (1, 5), (1, 5), (1, 5)),
   ([3, 3, 2, 2, 1], (0, 6), (1, 6), (1, 6), (1, 6), (1, 6))]

/-- Explicit unfolding of `table1Entries`. -/
theorem table1Entries_def :
    table1Entries =
      [([1, 2, 2, 3, 3], (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)),
       ([1, 2, 3, 2, 3], (0, 1), (1, 3), (1, 3), (1, 3), (1, 3)),
       ([1, 2, 3, 3, 2], (0, 2), (1, 4), (1, 4), (1, 4), (1, 4)),
       ([1, 3, 2, 2, 3], (0, 2), (1, 2), (1, 2), (1, 2), (1, 2)),
       ([1, 3, 2, 3, 2], (0, 3), (2, 6), (1, 3), (1, 3), (1, 3)),
       ([1, 3, 3, 2, 2], (0, 4), (1, 3), (2, 6), (2, 6), (2, 6)),
       ([2, 1, 2, 3, 3], (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)),
       ([2, 1, 3, 2, 3], (0, 2), (1, 4), (1, 4), (1, 4), (1, 4)),
       ([2, 1, 3, 3, 2], (0, 3), (1, 5), (1, 5), (1, 5), (1, 5)),
       ([2, 2, 1, 3, 3], (0, 2), (0, 2), (0, 2), (0, 2), (0, 2)),
       ([2, 2, 3, 1, 3], (1, 5), (0, 3), (1, 5), (1, 5), (1, 5)),
       ([2, 2, 3, 3, 1], (1, 6), (0, 4), (1, 6), (1, 6), (1, 6)),
       ([2, 3, 1, 2, 3], (1, 4), (0, 2), (1, 3), (1, 3), (1, 3)),
       ([2, 3, 1, 3, 2], (1, 5), (1, 6), (1, 4), (1, 4), (1, 4)),
       ([2, 3, 2, 1, 3], (0, 3), (1, 5), (1, 4), (1, 4), (1, 4)),
       ([2, 3, 2, 3, 1], (1, 7), (1, 6), (1, 5), (1, 5), (1, 5)),
       ([2, 3, 3, 1, 2], (1, 6), (0, 3), (2, 7), (2, 7), (2, 7)),
       ([2, 3, 3, 2, 1], (0, 4), (1, 7), (2, 8), (2, 8), (2, 8)),
       ([3, 1, 2, 2, 3], (1, 3), (0, 1), (0, 1), (0, 1), (0, 1)),
       ([3, 1, 2, 3, 2], (1, 4), (1, 5), (0, 2), (0, 2), (0, 2)),
       ([3, 1, 3, 2, 2], (1, 5), (1, 4), (1, 5), (1, 5), (1, 5)),
       ([3, 2, 1, 2, 3], (0, 3), (1, 3), (0, 2), (0, 2), (0, 2)),
       ([3, 2, 1, 3, 2], (0, 4), (2, 7), (0, 3), (0, 3), (0, 3)),
       ([3, 2, 2, 1, 3], (0, 4), (1, 4), (0, 3), (0, 3), (0, 3)),
       ([3, 2, 2, 3, 1], (1, 8), (1, 5), (0, 4), (0, 4), (0, 4)),
       ([3, 2, 3, 1, 2], (1, 7), (1, 4), (1, 6), (1, 6), (1, 6)),
       ([3, 2, 3, 2, 1], (0, 5), (2, 8), (1, 7), (1, 7), (1, 7)),
       ([3, 3, 1, 2, 2], (1, 6), (0, 2), (1, 4), (1, 4), (1, 4)),
       ([3, 3, 2, 1, 2], (0, 5), (1, 5), (1, 5), (1, 5), (1, 5)),
       ([3, 3, 2, 2, 1], (0, 6), (1, 6), (1, 6), (1, 6), (1, 6))] := rfl

/-- The 30 words listed in `table1Entries` are pairwise distinct. -/
theorem table1Entries_nodup : (table1Entries.map Prod.fst).Nodup := by
  decide

private lemma card_multiPerms_1_2_2 : (multiPerms ![1, 2, 2]).card = 30 := by
  have hs2 : (![1, 2, 2] : Fin 3 → ℕ) = Fin.snoc (![1, 2] : Fin 2 → ℕ) 2 := by
    ext i; fin_cases i <;> rfl
  have hs1 : (![1, 2] : Fin 2 → ℕ) = Fin.snoc (![1] : Fin 1 → ℕ) 2 := by
    ext i; fin_cases i <;> rfl
  have hs0 : (![1] : Fin 1 → ℕ) = Fin.snoc (fun _ : Fin 0 ↦ 0) 1 := by
    ext i; fin_cases i; rfl
  have hm0 : (multiPerms (fun _ : Fin 0 ↦ 0)).card = 1 := by
    have heq : multiPerms (fun _ : Fin 0 ↦ 0) = {[]} := by
      ext w; simp [mem_multiPerms_iff]
    rw [heq, Finset.card_singleton]
  have hms2 : multSum (![1, 2] : Fin 2 → ℕ) = 3 := by
    rw [multSum_def, Fin.sum_univ_two]; rfl
  have hms1 : multSum (![1] : Fin 1 → ℕ) = 1 := by
    rw [multSum_def, Fin.sum_univ_one]; rfl
  rw [hs2, card_multiPerms_snoc, hms2, hs1, card_multiPerms_snoc, hms1, hs0,
    card_multiPerms_snoc, multSum_zero, hm0]
  decide

/-- The words in `table1Entries` exhaust `multiPerms ![1, 2, 2]` ($\mathfrak{S}_{\{1, 2^2, 3^2\}}$).
-/
theorem table1Entries_toFinset_eq_multiPerms :
    (table1Entries.map Prod.fst).toFinset = multiPerms ![1, 2, 2] := by
  have hsub : (table1Entries.map Prod.fst).toFinset ⊆ multiPerms ![1, 2, 2] := by
    have hall : ∀ w ∈ table1Entries.map Prod.fst,
        w.count 1 = 1 ∧ w.count 2 = 2 ∧ w.count 3 = 2 ∧ ∀ c ∈ w, 1 ≤ c ∧ c ≤ 3 := by
      decide
    intro w hw
    obtain ⟨hc1, hc2, hc3, hbnd⟩ := hall w (List.mem_toFinset.mp hw)
    rw [mem_multiPerms_iff_count]
    refine ⟨fun i ↦ ?_, hbnd⟩
    fin_cases i
    · exact hc1
    · exact hc2
    · exact hc3
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [List.toFinset_card_of_nodup table1Entries_nodup, card_multiPerms_1_2_2]
  decide

private def listInv : List ℕ → ℕ
  | [] => 0
  | a :: xs => xs.countP (· < a) + listInv xs

private lemma inv_eq_listInv : ∀ L : List ℕ, inv L = listInv L
  | [] => inv_nil
  | a :: xs => by rw [inv_cons, inv_eq_listInv xs]; rfl

private def listImv : List ℕ → ℕ
  | [] => 0
  | a :: xs => xs.countP (· ≤ a) + listImv xs

private lemma imv_eq_listImv : ∀ L : List ℕ, imv L = listImv L
  | [] => imv_nil
  | a :: xs => by rw [imv_cons, imv_eq_listImv xs]; rfl

private def fastGDesList (g l : ℕ) (w : List ℕ) : List ℕ :=
  ((List.finRange (w.length - 1)).filter fun idx ↦
    decide (w[idx.1 + 1]'(by have := idx.2; omega) + g ≤ w[idx.1]'(by have := idx.2; omega) ∧
      l ≤ w[idx.1 + 1]'(by have := idx.2; omega))).map fun idx ↦ idx.1 + 1

private def fastGInvCount (g l : ℕ) (w : List ℕ) : ℕ :=
  ((List.finRange w.length).map fun i ↦
    ((List.finRange w.length).filter fun j ↦
      decide ((i < j ∧ w[j.1]'j.2 < w[i.1]'i.2) ∧
        (w[j.1]'j.2 < l ∨ w[i.1]'i.2 < w[j.1]'j.2 + g))).length).sum

private def fastGDesMajPair (g l : ℕ) (w : List ℕ) : ℕ × ℕ :=
  let D := fastGDesList g l w
  (D.length, D.sum + fastGInvCount g l w)

private def fastGExcWithSorted (g l : ℕ) (w u : List ℕ) : ℕ :=
  ((List.finRange w.length).filter fun idx ↦
    decide (u.getD idx.1 0 + g ≤ w[idx.1] ∧ l ≤ u.getD idx.1 0)).length

private def fastGDen1WithSorted (h : ℕ) (w u : List ℕ) : ℕ :=
  let E := (List.finRange w.length).filter fun idx ↦
    decide (u.getD idx.1 0 + 1 ≤ w[idx.1] ∧ h ≤ w[idx.1])
  let N := (List.finRange w.length).filter fun idx ↦
    !decide (u.getD idx.1 0 + 1 ≤ w[idx.1] ∧ h ≤ w[idx.1])
  (E.map fun idx ↦ idx.1 + 1).sum +
    listImv (E.map fun idx ↦ w[idx.1]) +
    listInv (N.map fun idx ↦ w[idx.1])

private def evalTable1Row (w : List ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  let u := [1, 2, 2, 3, 3]
  let e2 := fastGExcWithSorted 1 2 w u
  (fastGDesMajPair 2 1 w,
   fastGDesMajPair 1 2 w,
   (e2, fastGDen1WithSorted 2 w u),
   (e2, fastGDen1WithSorted 1 w u),
   (e2, fastGDen1WithSorted 3 w u))

private lemma gDesSet_eq_toFinset_fastGDesList (g l : ℕ) (w : List ℕ) :
    gDesSet g l w = (fastGDesList g l w).toFinset := by
  ext x
  simp [gDesSet_def, fastGDesList]

private lemma nodup_fastGDesList (g l : ℕ) (w : List ℕ) : (fastGDesList g l w).Nodup :=
  ((List.nodup_finRange _).filter _).map fun _ _ h ↦ Fin.ext (Nat.succ.inj h)

private lemma univ_filter_card_eq_filter_length {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ((List.finRange m).filter fun x ↦ decide (p x)).length := by
  let L := (List.finRange m).filter fun x ↦ decide (p x)
  have hto : L.toFinset = Finset.univ.filter p := by ext x; simp [L]
  rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]

private lemma card_gInvSet_eq_fastGInvCount (g l : ℕ) (w : List ℕ) :
    (gInvSet g l w).card = fastGInvCount g l w := by
  have hinj : Function.Injective (fun p : Fin w.length × Fin w.length ↦
      ((p.1 : ℕ) + 1, (p.2 : ℕ) + 1)) :=
    fun _ _ h ↦ Prod.ext (Fin.ext (Nat.succ.inj (Prod.ext_iff.mp h).1))
      (Fin.ext (Nat.succ.inj (Prod.ext_iff.mp h).2))
  rw [gInvSet_def, Finset.card_image_of_injective _ hinj, Finset.card_filter,
    Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  rw [Fin.sum_univ_def, fastGInvCount]
  exact congrArg List.sum (List.map_congr_left fun _ _ ↦ univ_filter_card_eq_filter_length _)

private lemma gDes_gMaj_eq_fastGDesMajPair (g l : ℕ) (w : List ℕ) :
    (gDes g l w, gMaj g l w) = fastGDesMajPair g l w := by
  have hnod := nodup_fastGDesList g l w
  rw [fastGDesMajPair, gDes_def, gMaj_def, gDesSet_eq_toFinset_fastGDesList,
    List.toFinset_card_of_nodup hnod, List.sum_toFinset _ hnod, card_gInvSet_eq_fastGInvCount]
  simp

private lemma gExc_eq_fastGExcWithSorted (g l : ℕ) {w u : List ℕ}
    (hu : w.lexNormalForm = u) (hlen : w.length = u.length) :
    gExc g l w = fastGExcWithSorted g l w u := by
  rw [gExc_def, univ_filter_card_eq_filter_length, fastGExcWithSorted]
  refine congrArg List.length (List.filter_congr fun idx _ ↦ ?_)
  have hlt : idx.1 < u.length := hlen ▸ idx.2
  rw [List.getElem_of_eq hu, List.getD_eq_getElem u 0 hlt]

private lemma gDen_one_eq_fastGDen1WithSorted (h : ℕ) {w u : List ℕ}
    (hu : w.lexNormalForm = u) (hlen : w.length = u.length) :
    gDen 1 h w = fastGDen1WithSorted h w u := by
  let p : Fin w.length → Prop := fun idx ↦
    u.getD idx.1 0 + 1 ≤ w[idx.1] ∧ h ≤ w[idx.1]
  have hfin : gExcpFinSet 1 h w = Finset.univ.filter p := by
    ext idx
    have hlt : idx.1 < u.length := hlen ▸ idx.2
    simp only [mem_gExcpFinSet_iff, Finset.mem_filter, Finset.mem_univ, true_and, p]
    rw [List.getElem_of_eq hu, List.getD_eq_getElem u 0 hlt]
  let E := (List.finRange w.length).filter fun idx ↦ decide (p idx)
  let N := (List.finRange w.length).filter fun idx ↦ !decide (p idx)
  have hE_to : (E.map fun idx ↦ idx.1 + 1).toFinset = gExcpSet 1 h w := by
    ext x
    simp [E, gExcpSet_def, hfin]
  have hE_nod : (E.map fun idx ↦ idx.1 + 1).Nodup :=
    ((List.nodup_finRange _).filter _).map fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
  have hexcw : gExcWord 1 h w = E.map fun idx ↦ w[idx.1] := by
    rw [gExcWord_def, hfin, extractSubword_eq_map_filter_finRange]
    exact congrArg (List.map _) (List.filter_congr fun _ _ ↦ by simp)
  have hnexcw : gNexcWord 1 h w = N.map fun idx ↦ w[idx.1] := by
    rw [gNexcWord_def, hfin, extractSubword_eq_map_filter_finRange]
    exact congrArg (List.map _) (List.filter_congr fun _ _ ↦ by simp)
  have hsum : (∑ i ∈ gExcpSet 1 h w, (i + denGapCount 1 w i)) =
      (E.map fun idx ↦ idx.1 + 1).sum := by
    simp only [denGapCount_one, add_zero, ← hE_to, List.sum_toFinset _ hE_nod, List.map_id']
  rw [gDen_def, hsum, hexcw, hnexcw, imv_eq_listImv, inv_eq_listInv]
  rfl

private lemma stats_eq_evalTable1Row {w : List ℕ} (hw : w ∈ multiPerms ![1, 2, 2]) :
    ((rDes 2 w, rMaj 2 w),
     (desLevel 2 w, majLevel 2 w),
     (excLevel 2 w, denLevel 2 w),
     (excLevel 2 w, den w),
     (excLevel 2 w, denLevel 3 w)) = evalTable1Row w := by
  have hsw : sortedWord ![1, 2, 2] = [1, 2, 2, 3, 3] := by
    rw [sortedWord_def]; decide
  have hlex : w.lexNormalForm = [1, 2, 2, 3, 3] :=
    (lexNormalForm_of_mem_multiPerms hw).trans hsw
  have hlen : w.length = ([1, 2, 2, 3, 3] : List ℕ).length := by
    rw [length_of_mem_multiPerms hw, ← length_sortedWord, hsw]
  have hpos : ∀ x ∈ w, 1 ≤ x := fun x hx ↦ (mem_of_mem_multiPerms hw hx).1
  rw [rDes_def, rMaj_def, desLevel_def, majLevel_def, excLevel_def, denLevel_def, denLevel_def,
    ← gDen_one_one hpos, gDes_gMaj_eq_fastGDesMajPair 2 1 w,
    gDes_gMaj_eq_fastGDesMajPair 1 2 w, gExc_eq_fastGExcWithSorted 1 2 hlex hlen,
    gDen_one_eq_fastGDen1WithSorted 2 hlex hlen, gDen_one_eq_fastGDen1WithSorted 1 hlex hlen,
    gDen_one_eq_fastGDen1WithSorted 3 hlex hlen]
  rfl

/-- Complete verification of all 30 rows and all five statistic-pair columns of
`table1Entries` on $\mathfrak{S}_{\{1, 2^2, 3^2\}}$. -/
theorem table1_verification :
    ∀ row ∈ table1Entries,
      row.2 =
        ((rDes 2 row.1, rMaj 2 row.1),
         (desLevel 2 row.1, majLevel 2 row.1),
         (excLevel 2 row.1, denLevel 2 row.1),
         (excLevel 2 row.1, den row.1),
         (excLevel 2 row.1, denLevel 3 row.1)) := by
  have hfast : ∀ row ∈ table1Entries, row.2 = evalTable1Row row.1 := by decide
  intro row hrow
  have hw_mem : row.1 ∈ multiPerms ![1, 2, 2] := by
    rw [← table1Entries_toFinset_eq_multiPerms, List.mem_toFinset]
    exact List.mem_map_of_mem hrow
  rw [stats_eq_evalTable1Row hw_mem]
  exact hfast row hrow

private lemma bivGenPoly_table1_eq_sum_map (st₁ st₂ : List ℕ → ℕ)
    (proj : List ℕ × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ)
    (hproj : ∀ row ∈ table1Entries, proj row = (st₁ row.1, st₂ row.1)) :
    bivGenPoly ![1, 2, 2] st₁ st₂ =
      (table1Entries.map fun row ↦
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (proj row).1) *
          (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (proj row).2).sum := by
  rw [bivGenPoly_def, ← table1Entries_toFinset_eq_multiPerms,
    List.sum_toFinset _ table1Entries_nodup, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun row hrow ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hproj row hrow]

/-- Explicit bivariate generating polynomial of $(\mathrm{des}_2, \mathrm{maj}_2)$,
$(\mathrm{exc}_2, \mathrm{den})$, and $(\mathrm{exc}_2, \mathrm{den}_h)$ ($1 \le h \le 3$) over
$\mathfrak{S}_{\{1, 2^2, 3^2\}}$. -/
theorem example_bivGenPoly_desLevel2_1_22_32 :
    let t : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X
    let q : Polynomial (Polynomial ℤ) := Polynomial.X
    let P : Polynomial (Polynomial ℤ) :=
      (1 + 2 * q + 3 * q ^ 2 + 2 * q ^ 3 + q ^ 4) +
        t * (q ^ 2 + 3 * q ^ 3 + 5 * q ^ 4 + 5 * q ^ 5 + 3 * q ^ 6 + q ^ 7) +
        t ^ 2 * (q ^ 6 + q ^ 7 + q ^ 8)
    bivGenPoly ![1, 2, 2] (desLevel 2) (majLevel 2) = P ∧
      bivGenPoly ![1, 2, 2] (excLevel 2) den = P ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ 3 → bivGenPoly ![1, 2, 2] (excLevel 2) (denLevel h) = P := by
  dsimp only
  have hdes : bivGenPoly ![1, 2, 2] (desLevel 2) (majLevel 2) =
      (1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
          Polynomial.X ^ 4) +
        Polynomial.C Polynomial.X *
          (Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 4 +
            5 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 + Polynomial.X ^ 7) +
        Polynomial.C Polynomial.X ^ 2 *
          (Polynomial.X ^ 6 + Polynomial.X ^ 7 + Polynomial.X ^ 8) := by
    rw [bivGenPoly_table1_eq_sum_map (desLevel 2) (majLevel 2) (fun row ↦ row.2.2.1)
      (fun row hrow ↦ by rw [table1_verification row hrow])]
    simp only [table1Entries_def, List.map, List.sum_cons, List.sum_nil, Polynomial.C_pow]
    ring
  have hden : bivGenPoly ![1, 2, 2] (excLevel 2) den =
      bivGenPoly ![1, 2, 2] (desLevel 2) (majLevel 2) := by
    rw [bivGenPoly_table1_eq_sum_map (excLevel 2) den (fun row ↦ row.2.2.2.2.1)
        (fun row hrow ↦ by rw [table1_verification row hrow]),
      hdes]
    simp only [table1Entries_def, List.map, List.sum_cons, List.sum_nil, Polynomial.C_pow]
    ring
  have hden2 : bivGenPoly ![1, 2, 2] (excLevel 2) (denLevel 2) =
      bivGenPoly ![1, 2, 2] (desLevel 2) (majLevel 2) := by
    rw [bivGenPoly_table1_eq_sum_map (excLevel 2) (denLevel 2) (fun row ↦ row.2.2.2.1)
        (fun row hrow ↦ by rw [table1_verification row hrow]),
      hdes]
    simp only [table1Entries_def, List.map, List.sum_cons, List.sum_nil, Polynomial.C_pow]
    ring
  have hden3 : bivGenPoly ![1, 2, 2] (excLevel 2) (denLevel 3) =
      bivGenPoly ![1, 2, 2] (desLevel 2) (majLevel 2) := by
    rw [bivGenPoly_table1_eq_sum_map (excLevel 2) (denLevel 3) (fun row ↦ row.2.2.2.2.2)
        (fun row hrow ↦ by rw [table1_verification row hrow]),
      hdes]
    simp only [table1Entries_def, List.map, List.sum_cons, List.sum_nil, Polynomial.C_pow]
    ring
  refine ⟨hdes, hden.trans hdes, fun h hh1 hh3 ↦ ?_⟩
  rcases (by omega : h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl
  · have h1 : bivGenPoly ![1, 2, 2] (excLevel 2) (denLevel 1) =
        bivGenPoly ![1, 2, 2] (excLevel 2) den := by
      rw [bivGenPoly_def, bivGenPoly_def]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hpos : ∀ x ∈ w, 1 ≤ x := fun x hx ↦ (mem_of_mem_multiPerms hw hx).1
      rw [denLevel_def, gDen_one_one hpos]
    exact h1.trans (hden.trans hdes)
  · exact hden2.trans hdes
  · exact hden3.trans hdes

/-- Explicit bivariate generating polynomial of $(2\mathrm{des}, 2\mathrm{maj})$ over the
non-uniform multiset $\mathfrak{S}_{\{1, 2^2, 3^2\}}$. -/
theorem remark_1_9_bivGenPoly_rDes2_eq :
    let t : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X
    let q : Polynomial (Polynomial ℤ) := Polynomial.X
    bivGenPoly ![1, 2, 2] (rDes 2) (rMaj 2) =
      (1 + 2 * q + 4 * q ^ 2 + 4 * q ^ 3 + 4 * q ^ 4 + 2 * q ^ 5 + q ^ 6) +
        t * (q ^ 3 + 2 * q ^ 4 + 3 * q ^ 5 + 3 * q ^ 6 + 2 * q ^ 7 + q ^ 8) := by
  dsimp only
  rw [bivGenPoly_table1_eq_sum_map (rDes 2) (rMaj 2) (fun row ↦ row.2.1)
    (fun row hrow ↦ by rw [table1_verification row hrow])]
  simp only [table1Entries_def, List.map, List.sum_cons, List.sum_nil, Polynomial.C_pow]
  ring

/-- On the non-uniform multiset $M = \{1, 2^2, 3^2\}$, $(\mathrm{exc}_2, \mathrm{den}_2)$ is not
$2$-Euler-Mahonian: `bivGenPoly ![1, 2, 2] (rDes 2) (rMaj 2) ≠
bivGenPoly ![1, 2, 2] (excLevel 2) (denLevel 2)`. -/
theorem remark_1_9_bivGenPoly_ne :
    bivGenPoly ![1, 2, 2] (rDes 2) (rMaj 2) ≠
        bivGenPoly ![1, 2, 2] (excLevel 2) (denLevel 2) ∧
      ¬ IsREulerMahonian 2 ![1, 2, 2] (excLevel 2) (denLevel 2) := by
  have hne : bivGenPoly ![1, 2, 2] (rDes 2) (rMaj 2) ≠
      bivGenPoly ![1, 2, 2] (excLevel 2) (denLevel 2) := by
    intro heq
    have h1 := remark_1_9_bivGenPoly_rDes2_eq
    have h2 := example_bivGenPoly_desLevel2_1_22_32.2.2 2 (by decide) (by decide)
    dsimp only at h1 h2
    rw [h1, h2] at heq
    have hc := congrArg (fun p : Polynomial (Polynomial ℤ) ↦ (p.eval 2).eval 0) heq
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at hc
    omega
  refine ⟨hne, ?_⟩
  rw [isREulerMahonian_def]
  exact hne.symm

end Table1AndRemark

end Papers.arxiv_2601_20201
