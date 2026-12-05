module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02839.FullBinaryTrees
public import Mathlib.NumberTheory.Bernoulli

/-!
# Tree Weights $\mu_t$, Coefficients $J_k$, and Generating Series Identities

This module formalizes the unmarked-tree ($\mathcal{T}_s$) coefficients and Proposition 8.2 from
Section 2.5 and Section 8 of D. Treschev, *Combinatorics of Hamiltonian Normal Forms*
(`arXiv:2605.02839` v2). The full marked-tree ($\mathcal{T}_s^\circ$) theory for Lemma 8.1 and
Proposition 8.1 is formalized in
`MarkedTreeWeights.lean`:

- The Bernoulli-derived sequence $J_{m+1} = B_m / m!$ (`coeffJ`) and its recursion
  (`coeffJ_recursion`, `sum_coeffJ_div_factorial`).
- The unmarked tree weights $\mu_t$ (`muFBT`), the unmarked-tree restrictions of Proposition 8.1
  (`muFBT_eq_prod_coeffJ`, `muFBT_unique_of_recursion_unmarked`), the basic right factorization
  formula (`muFBT_basicRightFactors`), and the unmarked recursion (`muFBT_recursion_unmarked`).
- The generating power series $\mathbf{N}(x) = \sum_{s \ge 1} N_s x^s$ (`sumMuFBT`,
  `sumMuPowerSeries`) and Proposition 8.2 (`\label{prop:1/s}`, `prop_sum_muFBT_eq_inv`).
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators

public section

/-! ## Section 2.5 & Section 8: Coefficients $J_k$, Unmarked $\mu_t$, and Proposition 8.2 -/

/-- The rational sequence $J_{m+1} = \frac{B_m}{m!}$ (with $J_0 = 0$), where $B_m$ is the $m$-th
Bernoulli number `bernoulli' m` ($\sum_{m=0}^\infty \frac{B_m x^m}{m!} = \frac{x}{1 - e^{-x}}$). -/
def coeffJ : ℕ → ℚ
  | 0 => 0
  | m + 1 => bernoulli' m / (m.factorial : ℚ)

@[simp]
theorem coeffJ_zero : coeffJ 0 = 0 := by
  rfl

@[simp]
theorem coeffJ_succ (m : ℕ) : coeffJ (m + 1) = bernoulli' m / (m.factorial : ℚ) := by
  rfl

theorem coeffJ_one : coeffJ 1 = 1 := by
  simp [coeffJ]

theorem coeffJ_two : coeffJ 2 = 1 / 2 := by
  simp [coeffJ]

theorem coeffJ_three : coeffJ 3 = 1 / 12 := by
  simp [coeffJ, Nat.factorial]
  norm_num

theorem coeffJ_four : coeffJ 4 = 0 := by
  simp [coeffJ]

theorem coeffJ_five : coeffJ 5 = -1 / 720 := by
  simp [coeffJ, Nat.factorial]
  norm_num

/-- Binomial-factorial identity in $\mathbb{Q}$:
for $j \le n$, $\frac{\binom{n}{j}}{(n - j + 1)\, n!} = \frac{1}{j!\, (n + 1 - j)!}$. -/
private theorem choose_div_sub_add_one_div_factorial {n j : ℕ} (hj : j ≤ n) :
    ((n.choose j : ℚ) / ((n : ℚ) - (j : ℚ) + 1) * bernoulli' j) / (n.factorial : ℚ) =
      coeffJ (j + 1) / ((n + 1 - j).factorial : ℚ) := by
  have hchoose : (n.factorial : ℚ) =
      (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm
  have hsub : n + 1 - j = (n - j) + 1 := by omega
  have hfact : ((n + 1 - j).factorial : ℚ) =
      ((n : ℚ) - (j : ℚ) + 1) * ((n - j).factorial : ℚ) := by
    rw [hsub, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub hj]
  have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
  have hnjf : ((n - j).factorial : ℚ) ≠ 0 := by positivity
  have hsub_ne : (n : ℚ) - (j : ℚ) + 1 ≠ 0 := by
    rw [← Nat.cast_sub hj]
    positivity
  have hchoose_ne : (n.choose j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  rw [coeffJ_succ, hchoose, hfact]
  field_simp

/-- Recursion for the Bernoulli-derived coefficients $J_k$:
for all $k \ge 2$,
$$J_k = \frac{1}{(k-1)!} - \sum_{m=1}^{k-1} \frac{J_m}{(k+1-m)!}.$$ -/
theorem coeffJ_recursion {k : ℕ} (hk : 2 ≤ k) :
    coeffJ k =
      1 / ((k - 1).factorial : ℚ) -
        ∑ m ∈ Finset.Icc 1 (k - 1), coeffJ m / ((k + 1 - m).factorial : ℚ) := by
  rcases k with _ | n
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [coeffJ_succ, bernoulli'_def, sub_div, Finset.sum_div]
    congr 1
    change _ = ∑ x ∈ Finset.Ico (0 + 1) (n + 1), coeffJ x / ((n + 2 - x).factorial : ℚ)
    rw [← Finset.sum_Ico_add' (fun m => coeffJ m / ((n + 2 - m).factorial : ℚ)) 0 n 1]
    simp only [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have h1 : n + 2 - (j + 1) = n + 1 - j := by omega
    rw [h1]
    exact choose_div_sub_add_one_div_factorial (le_of_lt hj_lt)

/-- Equivalent convolution form of the recursion for $J_k$: for all $r \ge 0$,
$\sum_{q=0}^r \frac{J_{q+1}}{(r + 1 - q)!} = \frac{1}{r!}$. -/
theorem sum_coeffJ_div_factorial (r : ℕ) :
    ∑ q ∈ Finset.Icc 0 r, coeffJ (q + 1) / ((r + 1 - q).factorial : ℚ) =
      1 / (r.factorial : ℚ) := by
  rcases r with _ | n
  · simp
  · rw [Finset.sum_Icc_succ_top (by omega : 0 ≤ n + 1)]
    have hrec := coeffJ_recursion (by omega : 2 ≤ n + 2)
    have h21 : n + 2 - 1 = n + 1 := by omega
    have h22 : n + 2 + 1 = n + 3 := by omega
    rw [h21, h22] at hrec
    have hsum : ∑ x ∈ Finset.Icc 0 n, coeffJ (x + 1) / ((n + 2 - x).factorial : ℚ) =
        ∑ m ∈ Finset.Icc 1 (n + 1), coeffJ m / ((n + 3 - m).factorial : ℚ) := by
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Icc] at hx ⊢
        omega
      · intro a _ b _ hab
        dsimp only at hab
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro x _
        have hx : n + 3 - (x + 1) = n + 2 - x := by omega
        rw [hx]
    have hsub : n + 1 + 1 - (n + 1) = 1 := by omega
    rw [hsub, hsum, hrec]
    simp [Nat.factorial]

/-- The tree coefficient $\mu_t = \prod_{j=1}^s J_{k_j}$ associated with a full binary tree
$t = \backslash k_1, \ldots, k_s \backslash \in \mathcal{T}_s$. -/
def muFBT (t : FBT) : ℚ :=
  ((backslashCode t).map coeffJ).prod

/-- Unmarked-tree ($\mathcal{T}_s$) restriction of Proposition 8.1:
for any $t = \backslash k_1, \ldots, k_s \backslash \in \mathcal{T}_s$,
$\mu_t = \prod_{j=1}^s J_{k_j}$. The full marked-tree ($\mathcal{T}^\circ$) version is formalized
in `MarkedTreeWeights.lean`. -/
theorem muFBT_eq_prod_coeffJ (t : FBT) :
    muFBT t = ((backslashCode t).map coeffJ).prod := by
  rfl

@[simp]
theorem muFBT_nil : muFBT .nil = 1 := by
  simp [muFBT]

@[simp]
theorem muFBT_tauFBT : muFBT tauFBT = 1 := by
  simp [tauFBT_def]

/-- Basic right factorization formula for $\mu_t$:
for any full binary tree $t = t_k \cdots t_1$ ($t_1 = \tau$),
$\mu_t = J_k \prod_{j=1}^k \mu_{t_j}$. -/
theorem muFBT_basicRightFactors (t : FBT) :
    muFBT t = coeffJ t.rightBackslashLen * ((basicRightFactors t).map muFBT).prod := by
  have hflat : ∀ L : List (List ℕ),
      (L.flatten.map coeffJ).prod = (L.map fun l => (l.map coeffJ).prod).prod := by
    intro L
    induction L with
    | nil => simp
    | cons l L ih =>
      simp only [List.flatten_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons, ih]
  rw [muFBT_eq_prod_coeffJ, lem_exp_code_unmarked, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, hflat, List.map_map, mul_comm]
  rfl

/-- Unmarked-tree ($\mathcal{T}_s$) restriction of Lemma 8.1 (eq. `(\ref{mu})`):
for any $t$ with basic right factorization $t = t_k \cdots t_1$ ($t_1 = \tau$, $k \ge 2$),
$$\mu_t = \frac{\mu_{t_k} \cdots \mu_{t_1}}{(k-1)!}
  - \sum_{m=1}^{k-1} \frac{\mu_{t_k} \cdots \mu_{t_{m+1}} \mu_{\hat t_m}}{(k+1-m)!},
\qquad \hat t_m = t_m \cdots t_1.$$
The full marked-tree ($\mathcal{T}^\circ$) version of Lemma 8.1 is formalized in
`MarkedTreeWeights.lean`. -/
theorem muFBT_recursion_unmarked (t : FBT) (hk : 2 ≤ t.rightBackslashLen) :
    muFBT t =
      ((basicRightFactors t).map muFBT).prod / ((t.rightBackslashLen - 1).factorial : ℚ) -
        ∑ m ∈ Finset.Icc 1 (t.rightBackslashLen - 1),
          (((basicRightFactors t).take (t.rightBackslashLen - m)).map muFBT).prod *
            muFBT (rightProduct ((basicRightFactors t).drop (t.rightBackslashLen - m)) .nil) /
              ((t.rightBackslashLen + 1 - m).factorial : ℚ) := by
  set k := t.rightBackslashLen
  have hlen : (basicRightFactors t).length = k - 1 := by
    have := lem_right_length_unmarked t
    omega
  rw [muFBT_basicRightFactors, coeffJ_recursion hk, sub_mul, div_mul_eq_mul_div, one_mul,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_le : m ≤ k - 1 := (Finset.mem_Icc.mp hm).2
  set tHat := rightProduct ((basicRightFactors t).drop (k - m)) .nil
  have hbf_tHat : basicRightFactors tHat = (basicRightFactors t).drop (k - m) := by
    simp [tHat]
  have hlen_tHat : tHat.rightBackslashLen = m := by
    have h1 := lem_right_length_unmarked tHat
    rw [hbf_tHat, List.length_drop, hlen] at h1
    omega
  rw [muFBT_basicRightFactors tHat, hlen_tHat, hbf_tHat]
  have hprod :
      (((basicRightFactors t).take (k - m)).map muFBT).prod *
        (coeffJ m * (((basicRightFactors t).drop (k - m)).map muFBT).prod) =
      coeffJ m * ((basicRightFactors t).map muFBT).prod := by
    calc
      (((basicRightFactors t).take (k - m)).map muFBT).prod *
          (coeffJ m * (((basicRightFactors t).drop (k - m)).map muFBT).prod)
          = coeffJ m *
              ((((basicRightFactors t).take (k - m)).map muFBT).prod *
                (((basicRightFactors t).drop (k - m)).map muFBT).prod) := by ring
      _ = coeffJ m * ((basicRightFactors t).map muFBT).prod := by
          rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  rw [hprod, div_mul_eq_mul_div]

/-- Unmarked-tree ($\mathcal{T}_s$) characterization from Lemma 8.1 eq. `(\ref{mu})`:
any rational weight function $\mu : \mathcal{T} \to \mathbb{Q}$ with $\mu(\tau) = 1$ satisfying
eq. `(\ref{mu})` for all unmarked trees with $k \ge 2$ right-backslash vertices equals
$\mu_t = \prod_{j=1}^s J_{k_j}$ (`muFBT t`). The full marked-tree ($\mathcal{T}^\circ$)
version of Proposition 8.1 is formalized in `MarkedTreeWeights.lean`. -/
theorem muFBT_unique_of_recursion_unmarked (μ : FBT → ℚ) (hleaf : μ .nil = 1)
    (hrec : ∀ t : FBT, 2 ≤ t.rightBackslashLen →
      μ t =
        ((basicRightFactors t).map μ).prod / ((t.rightBackslashLen - 1).factorial : ℚ) -
          ∑ m ∈ Finset.Icc 1 (t.rightBackslashLen - 1),
            (((basicRightFactors t).take (t.rightBackslashLen - m)).map μ).prod *
              μ (rightProduct ((basicRightFactors t).drop (t.rightBackslashLen - m)) .nil) /
                ((t.rightBackslashLen + 1 - m).factorial : ℚ)) :
    ∀ t : FBT, μ t = ((backslashCode t).map coeffJ).prod := by
  intro t
  suffices h : ∀ n : ℕ, ∀ u : FBT, u.numLeaves = n → μ u = muFBT u from
    h t.numLeaves t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    cases u with
    | nil => simp [hleaf]
    | node v t₁ t₂ =>
      cases v
      have hk : 2 ≤ FBT.rightBackslashLen (.node () t₁ t₂) := by
        simpa [FBT.rightBackslashLen_node] using FBT.rightBackslashLen_pos t₂
      have hfactor_lt : ∀ v ∈ basicRightFactors (.node () t₁ t₂), v.numLeaves < n := by
        have hsum : ∀ w : FBT,
            ((basicRightFactors w).map BinaryTree.numLeaves).sum + 1 = w.numLeaves := by
          intro w
          induction w with
          | nil => simp
          | node uw a b ihb =>
            cases uw
            simp only [basicRightFactors_node, List.map_cons, List.sum_cons,
              BinaryTree.numLeaves]
            omega
        have hsum_u := hsum (.node () t₁ t₂)
        rw [hu] at hsum_u
        intro v hv
        have hle : v.numLeaves ≤
            ((basicRightFactors (.node () t₁ t₂)).map BinaryTree.numLeaves).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)
        omega
      have hmap_eq : (basicRightFactors (.node () t₁ t₂)).map μ =
          (basicRightFactors (.node () t₁ t₂)).map muFBT :=
        List.map_congr_left fun v hv => ih v.numLeaves (hfactor_lt v hv) v rfl
      rw [hrec (.node () t₁ t₂) hk, muFBT_recursion_unmarked (.node () t₁ t₂) hk, hmap_eq]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_le : m ≤ FBT.rightBackslashLen (.node () t₁ t₂) - 1 :=
        (Finset.mem_Icc.mp hm).2
      have htake_eq :
          ((basicRightFactors (.node () t₁ t₂)).take
            (FBT.rightBackslashLen (.node () t₁ t₂) - m)).map μ =
          ((basicRightFactors (.node () t₁ t₂)).take
            (FBT.rightBackslashLen (.node () t₁ t₂) - m)).map muFBT :=
        List.map_congr_left fun v hv =>
          ih v.numLeaves (hfactor_lt v (List.mem_of_mem_take hv)) v rfl
      have hdrop_lt :
          (rightProduct ((basicRightFactors (.node () t₁ t₂)).drop
            (FBT.rightBackslashLen (.node () t₁ t₂) - m)) .nil).numLeaves < n := by
        have hlen : (basicRightFactors (.node () t₁ t₂)).length =
            FBT.rightBackslashLen (.node () t₁ t₂) - 1 := by
          have := lem_right_length_unmarked (.node () t₁ t₂); omega
        have hrp : ∀ fs : List FBT, (rightProduct fs .nil).numLeaves =
            (fs.map BinaryTree.numLeaves).sum + 1 := by
          intro fs; induction fs with
          | nil => simp
          | cons a r ihr =>
            simp only [rightProduct_cons, BinaryTree.numLeaves, List.map_cons, List.sum_cons]
            omega
        have hpos_take : 1 ≤ (((basicRightFactors (.node () t₁ t₂)).take
            (FBT.rightBackslashLen (.node () t₁ t₂) - m)).map BinaryTree.numLeaves).sum := by
          have hne : ((basicRightFactors (.node () t₁ t₂)).take
              (FBT.rightBackslashLen (.node () t₁ t₂) - m)) ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            simp only [List.length_take, hlen, List.length_nil] at this
            omega
          rcases List.exists_cons_of_ne_nil hne with ⟨a, r, har⟩
          rw [har]; simp only [List.map_cons, List.sum_cons]; have := a.numLeaves_pos; omega
        have hsplit := congrArg (fun l => (l.map BinaryTree.numLeaves).sum)
          (List.take_append_drop (FBT.rightBackslashLen (.node () t₁ t₂) - m)
            (basicRightFactors (.node () t₁ t₂)))
        rw [List.map_append, List.sum_append] at hsplit
        have htot : ((basicRightFactors (.node () t₁ t₂)).map BinaryTree.numLeaves).sum + 1 =
            n := by
          rw [← hu, ← hrp, rightProduct_basicRightFactors]
        rw [hrp]; omega
      rw [htake_eq, ih _ hdrop_lt _ rfl]

/-! ### Proposition 8.2 on Unmarked Full Binary Trees -/

/-- Sum $N_s = \sum_{t \in \mathcal{T}_s} \mu_t$ of $\mu_t$ over all full binary trees with $s$
leaves (with $N_0 = 0$). -/
def sumMuFBT (s : ℕ) : ℚ :=
  ∑ t ∈ treesOfLeaves s, muFBT t

@[simp]
theorem sumMuFBT_zero : sumMuFBT 0 = 0 := by
  simp [sumMuFBT]

@[simp]
theorem sumMuFBT_one : sumMuFBT 1 = 1 := by
  simp [sumMuFBT]

/-- Product $\prod_{j=2}^k \mu_{t_j}$ of the non-$\tau$ basic right factors of $t$. -/
def prodRightFactors : FBT → ℚ
  | .nil => 1
  | .node _ t₁ t₂ => muFBT t₁ * prodRightFactors t₂

@[simp]
theorem prodRightFactors_nil : prodRightFactors .nil = 1 := by
  rfl

@[simp]
theorem prodRightFactors_node (t₁ t₂ : FBT) :
    prodRightFactors (.node () t₁ t₂) = muFBT t₁ * prodRightFactors t₂ := by
  rfl

theorem prodRightFactors_eq_prod_map (t : FBT) :
    prodRightFactors t = ((basicRightFactors t).map muFBT).prod := by
  induction t with
  | nil => simp [prodRightFactors_nil, basicRightFactors_nil]
  | node u t₁ t₂ _ ih₂ => cases u; simp [ih₂]

theorem muFBT_eq_coeffJ_mul_prodRightFactors (t : FBT) :
    muFBT t = coeffJ t.rightBackslashLen * prodRightFactors t := by
  rw [muFBT_basicRightFactors, prodRightFactors_eq_prod_map]

/-- Formal power series
$\mathbf{N}(x) = \sum_{s=1}^\infty N_s x^s \in \mathbb{Q}\llbracket x\rrbracket$. -/
noncomputable def sumMuPowerSeries : PowerSeries ℚ :=
  PowerSeries.mk sumMuFBT

@[simp]
theorem coeff_sumMuPowerSeries (s : ℕ) :
    PowerSeries.coeff s sumMuPowerSeries = sumMuFBT s := by
  simp [sumMuPowerSeries]

@[simp]
theorem constantCoeff_sumMuPowerSeries :
    PowerSeries.constantCoeff sumMuPowerSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_sumMuPowerSeries, sumMuFBT_zero]

private theorem sum_Icc_succ_bot' {α : Type*} [AddCommMonoid α] {a b : ℕ} (h : a ≤ b)
    (f : ℕ → α) :
    ∑ x ∈ Finset.Icc a b, f x = f a + ∑ x ∈ Finset.Icc (a + 1) b, f x := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc h, Finset.sum_insert]
  simp

private theorem sum_Icc_one_succ {α : Type*} [AddCommMonoid α] (s : ℕ) (f : ℕ → α) :
    ∑ r ∈ Finset.Icc 1 (s + 1), f r = ∑ p ∈ Finset.Icc 0 s, f (p + 1) := by
  refine (Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_Icc] at hp ⊢
    omega
  · intro a _ b _ hab
    dsimp only at hab
    omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_Icc] at hr
    exact ⟨r - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      by dsimp only; omega⟩
  · intro p _
    rfl

/-- For any $r, s \ge 0$, the sum of $\prod_{j=2}^{r+1} \mu_{t_j}$ over all trees
$t \in \mathcal{T}_{s+1}$ with `t.rightBackslashLen = r + 1` equals the $x^s$-coefficient of
$\mathbf{N}(x)^r$. -/
theorem sum_prodRightFactors_eq_coeff_pow (r s : ℕ) :
    (∑ t ∈ treesOfLeaves (s + 1),
      if t.rightBackslashLen = r + 1 then prodRightFactors t else 0) =
      PowerSeries.coeff s (sumMuPowerSeries ^ r) := by
  induction r generalizing s with
  | zero =>
    rcases s with _ | s
    · simp
    · rw [pow_zero, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h => absurd h (Nat.succ_ne_zero s)]
      refine Finset.sum_eq_zero fun t ht => ?_
      refine ite_eq_right_iff.mpr fun hlen => ?_
      exfalso
      cases t with
      | nil =>
        have h := (mem_treesOfLeaves_iff (s + 2) .nil).mp ht
        simp at h
      | node u t₁ t₂ =>
        cases u
        have := FBT.rightBackslashLen_pos t₂
        simp at hlen
        omega
  | succ r ih =>
    rcases s with _ | s
    · simp only [Nat.zero_add, treesOfLeaves_one, Finset.sum_singleton, FBT.rightBackslashLen_nil]
      rw [ite_eq_right_iff.mpr (by omega), pow_succ', PowerSeries.coeff_mul]
      simp
    · rw [sum_treesOfLeaves_succ_succ, pow_succ', PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_succ, coeff_sumMuPowerSeries, sumMuFBT_zero, zero_mul,
        zero_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [FBT.rightBackslashLen_node, Nat.add_right_cancel_iff, prodRightFactors_node,
        coeff_sumMuPowerSeries, ← ih (s - i.val)]
      rw [sumMuFBT, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      split_ifs <;> ring

/-- Tree-decomposition identity:
$N_{s+1} = \sum_{r=0}^s J_{r+1} [x^s] \mathbf{N}(x)^r$. -/
theorem sumMuFBT_succ_eq_sum_coeffJ (s : ℕ) :
    sumMuFBT (s + 1) =
      ∑ r ∈ Finset.Icc 0 s, coeffJ (r + 1) * PowerSeries.coeff s (sumMuPowerSeries ^ r) := by
  simp_rw [← sum_prodRightFactors_eq_coeff_pow, Finset.mul_sum]
  rw [Finset.sum_comm, sumMuFBT]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hleaves : t.numLeaves = s + 1 := (mem_treesOfLeaves_iff (s + 1) t).mp ht
  have hpos : 1 ≤ t.rightBackslashLen := t.rightBackslashLen_pos
  have hle : t.rightBackslashLen ≤ s + 1 := by
    rw [← hleaves]
    exact t.rightBackslashLen_le_numLeaves
  rw [Finset.sum_eq_single (t.rightBackslashLen - 1)]
  · have hsub : t.rightBackslashLen - 1 + 1 = t.rightBackslashLen := by omega
    rw [ite_eq_left_iff.mpr fun h => absurd hsub.symm h, hsub,
      ← muFBT_eq_coeffJ_mul_prodRightFactors]
  · intro r _ hr
    rw [ite_eq_right_iff.mpr fun h => absurd (by omega) hr, mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_Icc]
    omega

/-- If $f \in \mathbb{Q}\llbracket x\rrbracket$ has $f(0) = 0$, then $[x^s] f^r = 0$ whenever
$r > s$. -/
theorem coeff_pow_eq_zero_of_lt {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) {r s : ℕ} (h : s < r) :
    PowerSeries.coeff s (f ^ r) = 0 := by
  induction r generalizing s with
  | zero => omega
  | succ r ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hij_eq : ij.1 + ij.2 = s := Finset.mem_antidiagonal.mp hij
    rcases eq_or_ne ij.1 0 with h0 | hne
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hf, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- For $g = \mathbf{N}(x)$ and any $p, s \ge 0$,
$[x^{s+1}] g^{p+1} = \sum_{q=0}^s J_{q+1} [x^s] g^{q+p}$. -/
private theorem coeff_succ_pow_succ_sumMuPowerSeries (p s : ℕ) :
    PowerSeries.coeff (s + 1) (sumMuPowerSeries ^ (p + 1)) =
      ∑ q ∈ Finset.Icc 0 s, coeffJ (q + 1) * PowerSeries.coeff s (sumMuPowerSeries ^ (q + p)) := by
  rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    coeff_sumMuPowerSeries, sumMuFBT_zero, zero_mul, zero_add]
  have hterm : ∀ ij ∈ Finset.antidiagonal s,
      PowerSeries.coeff (ij.1 + 1) sumMuPowerSeries *
        PowerSeries.coeff ij.2 (sumMuPowerSeries ^ p) =
      ∑ q ∈ Finset.Icc 0 s,
        coeffJ (q + 1) *
          (PowerSeries.coeff ij.1 (sumMuPowerSeries ^ q) *
            PowerSeries.coeff ij.2 (sumMuPowerSeries ^ p)) := by
    intro ij hij
    have hij_le : ij.1 ≤ s := by
      have h := Finset.mem_antidiagonal.mp hij
      omega
    rw [coeff_sumMuPowerSeries, sumMuFBT_succ_eq_sum_coeffJ ij.1, Finset.sum_mul]
    symm
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hij_le)]
    · refine Finset.sum_congr rfl fun q _ => by ring
    · intro q hq hnot
      simp only [Finset.mem_Icc] at hq hnot
      rw [coeff_pow_eq_zero_of_lt constantCoeff_sumMuPowerSeries (by omega), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, ← PowerSeries.coeff_mul, ← pow_add]

/-- Exponential composition coefficient $\sum_{r=0}^s \frac{1}{r!} [x^s] f^r$ of a formal power
series $f \in \mathbb{Q}\llbracket x\rrbracket$ with $f(0) = 0$. -/
noncomputable def expSeriesCoeff (f : PowerSeries ℚ) (s : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 0 s, (1 / (r.factorial : ℚ)) * PowerSeries.coeff s (f ^ r)

/-- For $g = \mathbf{N}(x)$, $\mathrm{expSeriesCoeff}\ g\ s = 1$ for all $s \ge 0$
(representing $e^{\mathbf{N}(x)} = \frac{1}{1 - x} = \sum_{s=0}^\infty x^s$). -/
theorem expSeriesCoeff_sumMuPowerSeries (s : ℕ) :
    expSeriesCoeff sumMuPowerSeries s = 1 := by
  induction s with
  | zero =>
    simp [expSeriesCoeff]
  | succ s ih =>
    rw [← ih]
    unfold expSeriesCoeff
    rw [sum_Icc_succ_bot' (Nat.zero_le (s + 1)), pow_zero,
      PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h => absurd h (Nat.succ_ne_zero s), mul_zero, zero_add]
    rw [sum_Icc_one_succ]
    simp_rw [coeff_succ_pow_succ_sumMuPowerSeries, Finset.mul_sum]
    have hdouble :
        ∑ p ∈ Finset.Icc 0 s, ∑ q ∈ Finset.Icc 0 s,
          (1 / ((p + 1).factorial : ℚ)) *
            (coeffJ (q + 1) * PowerSeries.coeff s (sumMuPowerSeries ^ (q + p))) =
        ∑ r ∈ Finset.Icc 0 s,
          (∑ q ∈ Finset.Icc 0 r, coeffJ (q + 1) / ((r + 1 - q).factorial : ℚ)) *
            PowerSeries.coeff s (sumMuPowerSeries ^ r) := by
      trans ∑ p ∈ Finset.Icc 0 s, ∑ q ∈ Finset.Icc 0 (s - p),
          (1 / ((p + 1).factorial : ℚ)) *
            (coeffJ (q + 1) * PowerSeries.coeff s (sumMuPowerSeries ^ (q + p)))
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hp_le : p ≤ s := (Finset.mem_Icc.mp hp).2
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun q hq hnot => ?_
        simp only [Finset.mem_Icc] at hq hnot
        rw [coeff_pow_eq_zero_of_lt constantCoeff_sumMuPowerSeries (by omega), mul_zero, mul_zero]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun pq _ => ⟨pq.2 + pq.1, pq.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨p, q⟩ hpq
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hpq ⊢
          omega
        · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          rcases h with ⟨h1, h2⟩
          subst h2
          have hp : p₁ = p₂ := by omega
          subst hp
          rfl
        · rintro ⟨r, q⟩ hrq
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hrq ⊢
          refine ⟨⟨r - q, q⟩, ?_, ?_⟩
          · dsimp only
            omega
          · simp only [Sigma.mk.injEq, heq_eq_eq]
            exact ⟨by omega, trivial⟩
        · rintro ⟨p, q⟩ hpq
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hpq
          have hsub : q + p + 1 - q = p + 1 := by omega
          rw [hsub]
          ring
    rw [hdouble]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_coeffJ_div_factorial r]

/-- Logarithmic series
$-\ln(1 - x) = \sum_{s=1}^\infty \frac{x^s}{s} \in \mathbb{Q}\llbracket x\rrbracket$. -/
noncomputable def logInvSeries : PowerSeries ℚ :=
  PowerSeries.mk fun s => if s = 0 then 0 else 1 / (s : ℚ)

@[simp]
theorem coeff_logInvSeries (s : ℕ) :
    PowerSeries.coeff s logInvSeries = if s = 0 then 0 else 1 / (s : ℚ) := by
  simp [logInvSeries]

@[simp]
theorem constantCoeff_logInvSeries :
    PowerSeries.constantCoeff logInvSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_logInvSeries]
  simp

/-- The Euler degree operator $(x \frac{d}{dx} f)(x) = \sum_{s=0}^\infty s f_s x^s$ on
$\mathbb{Q}\llbracket x\rrbracket$. -/
noncomputable def eulerOp (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun s => (s : ℚ) * PowerSeries.coeff s f

@[simp]
theorem coeff_eulerOp (f : PowerSeries ℚ) (s : ℕ) :
    PowerSeries.coeff s (eulerOp f) = (s : ℚ) * PowerSeries.coeff s f := by
  simp [eulerOp]

theorem eulerOp_mul (f g : PowerSeries ℚ) :
    eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  ext s
  simp only [coeff_eulerOp, map_add, PowerSeries.coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hs : (s : ℚ) = (ij.1 : ℚ) + (ij.2 : ℚ) := by
    exact_mod_cast (Finset.mem_antidiagonal.mp hij).symm
  rw [hs]
  ring

theorem eulerOp_pow_succ (f : PowerSeries ℚ) (r : ℕ) :
    eulerOp (f ^ (r + 1)) = ((r + 1 : ℕ) : ℚ) • (eulerOp f * f ^ r) := by
  induction r with
  | zero =>
    ext s
    simp
  | succ r ih =>
    rw [pow_succ' f (r + 1), eulerOp_mul, ih]
    ext s
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hcomm : f * (eulerOp f * f ^ r) = eulerOp f * f ^ (r + 1) := by
      rw [pow_succ' f r]
      ring
    have hmul : PowerSeries.coeff s (f * ((r + 1 : ℚ) • (eulerOp f * f ^ r))) =
        (r + 1 : ℚ) * PowerSeries.coeff s (eulerOp f * f ^ (r + 1)) := by
      rw [mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul, hcomm]
    rw [hmul]
    ring

theorem coeff_eulerOp_logInvSeries (s : ℕ) :
    PowerSeries.coeff s (eulerOp logInvSeries) = if s = 0 then 0 else 1 := by
  rw [coeff_eulerOp, coeff_logInvSeries]
  split_ifs with h
  · simp
  · have hs : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
    exact mul_one_div_cancel hs

private theorem mul_expSeriesCoeff_logInvSeries (s : ℕ) :
    (s : ℚ) * expSeriesCoeff logInvSeries s =
      ∑ i ∈ Finset.range s, expSeriesCoeff logInvSeries i := by
  rcases s with _ | s
  · simp [expSeriesCoeff]
  · unfold expSeriesCoeff
    rw [Finset.mul_sum, sum_Icc_succ_bot' (Nat.zero_le (s + 1)),
      pow_zero, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h => absurd h (Nat.succ_ne_zero s),
      mul_zero, mul_zero, zero_add]
    have hshift :
        ∑ r ∈ Finset.Icc 1 (s + 1),
          ((s + 1 : ℕ) : ℚ) *
            ((1 / (r.factorial : ℚ)) * PowerSeries.coeff (s + 1) (logInvSeries ^ r)) =
        ∑ p ∈ Finset.Icc 0 s,
          (1 / ((p + 1).factorial : ℚ)) *
            (((s + 1 : ℕ) : ℚ) * PowerSeries.coeff (s + 1) (logInvSeries ^ (p + 1))) := by
      rw [sum_Icc_one_succ]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hshift]
    have hterm : ∀ p ∈ Finset.Icc 0 s,
        (1 / ((p + 1).factorial : ℚ)) *
          (((s + 1 : ℕ) : ℚ) * PowerSeries.coeff (s + 1) (logInvSeries ^ (p + 1))) =
        ∑ i ∈ Finset.range (s + 1),
          (1 / (p.factorial : ℚ)) * PowerSeries.coeff i (logInvSeries ^ p) := by
      intro p _
      rw [← coeff_eulerOp, eulerOp_pow_succ, PowerSeries.coeff_smul, smul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul]
      have hp1 : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hfac :
          (1 / (((p + 1 : ℕ) : ℚ) * (p.factorial : ℚ))) *
            (((p + 1 : ℕ) : ℚ) *
              PowerSeries.coeff (s + 1) (eulerOp logInvSeries * logInvSeries ^ p)) =
          (1 / (p.factorial : ℚ)) *
            PowerSeries.coeff (s + 1) (eulerOp logInvSeries * logInvSeries ^ p) := by
        field_simp
      rw [hfac, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        coeff_eulerOp_logInvSeries, ite_eq_left_iff.mpr fun h => absurd rfl h, zero_mul, zero_add,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      rw [← Finset.sum_flip]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_eulerOp_logInvSeries,
        ite_eq_right_iff.mpr fun h => absurd h (Nat.succ_ne_zero _), one_mul,
        Nat.sub_sub_self hi_le]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hi_le) fun p hp hnot => ?_
    simp only [Finset.mem_Icc] at hp hnot
    rw [coeff_pow_eq_zero_of_lt constantCoeff_logInvSeries (by omega), mul_zero]

/-- For $f(x) = -\ln(1 - x) = \sum_{s=1}^\infty \frac{x^s}{s}$,
$\mathrm{expSeriesCoeff}\ f\ s = 1$ for all $s \ge 0$
(representing $e^{-\ln(1-x)} = \frac{1}{1-x} = \sum_{s=0}^\infty x^s$). -/
theorem expSeriesCoeff_logInvSeries (s : ℕ) :
    expSeriesCoeff logInvSeries s = 1 := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | s
    · simp [expSeriesCoeff]
    · have hmul := mul_expSeriesCoeff_logInvSeries (s + 1)
      have hsum : ∑ i ∈ Finset.range (s + 1), expSeriesCoeff logInvSeries i =
          ((s + 1 : ℕ) : ℚ) := by
        calc
          ∑ i ∈ Finset.range (s + 1), expSeriesCoeff logInvSeries i
              = ∑ _i ∈ Finset.range (s + 1), (1 : ℚ) :=
                Finset.sum_congr rfl fun i hi => ih i (Finset.mem_range.mp hi)
          _ = ((s + 1 : ℕ) : ℚ) := by simp
      rw [hsum] at hmul
      have hs_ne : ((s + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hs_ne (hmul.trans (mul_one _).symm)

/-- When $f(0) = g(0) = 0$ and $[x^i] f = [x^i] g$ for all $i < s$, we have
$[x^s] f^r = [x^s] g^r$ for all $r \ge 2$. -/
private theorem coeff_pow_congr_of_lt {f g : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0)
    {r s : ℕ} (hr : 2 ≤ r)
    (hfg : ∀ i < s, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    PowerSeries.coeff s (f ^ r) = PowerSeries.coeff s (g ^ r) := by
  have haux : ∀ m ≥ 1, ∀ u ≤ s,
      (m = 1 → u < s) → PowerSeries.coeff u (f ^ m) = PowerSeries.coeff u (g ^ m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ihm =>
      intro u hu hlt
      rcases eq_or_ne m 0 with rfl | hm_pos
      · simp only [zero_add, pow_one]
        exact hfg u (hlt rfl)
      · rw [pow_succ' f m, pow_succ' g m, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hij_eq : ij.1 + ij.2 = u := Finset.mem_antidiagonal.mp hij
        rcases eq_or_ne ij.1 0 with h1 | h1
        · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hf, hg, zero_mul, zero_mul]
        · rcases eq_or_ne ij.2 0 with h2 | h2
          · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_pos
            rw [h2, coeff_pow_eq_zero_of_lt hf (by omega),
              coeff_pow_eq_zero_of_lt hg (by omega), mul_zero, mul_zero]
          · rw [hfg ij.1 (by omega),
              ihm (Nat.pos_of_ne_zero hm_pos) ij.2 (by omega) (fun _ => by omega)]
  exact haux r (by omega) s le_rfl (fun h => by omega)

/-- **Proposition 8.2 (`\label{prop:1/s}`, `hamcomb05.tex:1435-1441`)**: for any $s \ge 1$, the
sum of tree weights over all $s$-leaf unmarked full binary trees satisfies
$$\sum_{t \in \mathcal{T}_s} \mu_t = \frac{1}{s}.$$ -/
theorem prop_sum_muFBT_eq_inv {s : ℕ} (hs : 1 ≤ s) :
    ∑ t ∈ treesOfLeaves s, muFBT t = 1 / (s : ℚ) := by
  suffices h : ∀ m : ℕ, PowerSeries.coeff m sumMuPowerSeries = PowerSeries.coeff m logInvSeries by
    have hm := h s
    simpa [sumMuFBT, Nat.ne_of_gt hs] using hm
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp
    · have h1 := expSeriesCoeff_sumMuPowerSeries (m + 2)
      have h2 := expSeriesCoeff_logInvSeries (m + 2)
      have heq : expSeriesCoeff sumMuPowerSeries (m + 2) =
          expSeriesCoeff logInvSeries (m + 2) := h1.trans h2.symm
      unfold expSeriesCoeff at heq
      rw [sum_Icc_succ_bot' (Nat.zero_le (m + 2)),
        sum_Icc_succ_bot' (Nat.zero_le (m + 2)),
        sum_Icc_succ_bot' (by omega : 1 ≤ m + 2),
        sum_Icc_succ_bot' (by omega : 1 ≤ m + 2)] at heq
      simp only [pow_zero, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h => absurd h (Nat.succ_ne_zero (m + 1)),
        mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_one, one_mul] at heq
      have htail :
          ∑ x ∈ Finset.Icc 2 (m + 2),
            (1 / (x.factorial : ℚ)) * PowerSeries.coeff (m + 2) (sumMuPowerSeries ^ x) =
          ∑ x ∈ Finset.Icc 2 (m + 2),
            (1 / (x.factorial : ℚ)) * PowerSeries.coeff (m + 2) (logInvSeries ^ x) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_ge : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [coeff_pow_congr_of_lt constantCoeff_sumMuPowerSeries constantCoeff_logInvSeries
          hr_ge ih]
      linarith

end

end Papers.arxiv_2605_02839
