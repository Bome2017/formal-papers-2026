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

public import Papers.arxiv_2605_02839.Defs
public import Papers.arxiv_2605_02839.FullBinaryTrees
public import Papers.arxiv_2605_02839.MarkedBinaryTrees
public import Papers.arxiv_2605_02839.MarkedBackslashCodes
public import Papers.arxiv_2605_02839.TreeWeights
public import Mathlib.NumberTheory.Bernoulli

/-!
# Marked Tree Weights $\mu_t$, Coefficients $L_k$, Lemma 8.1, and Proposition 8.1

This module formalizes the marked-tree ($\mathcal{T}^\circ$) weights from Section 2.5 and
Section 8 of D. Treschev, *Combinatorics of Hamiltonian Normal Forms* (`arXiv:2605.02839` v2):

- The Bernoulli-derived sequence $L_k = -B_k / k!$ for $k \ge 1$ (`coeffL`), its explicit low
  values (`coeffL_one`, `coeffL_two`, `coeffL_three`, `coeffL_four`), and its recursion eq.
  `(\ref{F+})` (`coeffL_recursion`, `sum_coeffL_div_factorial`).
- Block weights (`blockWeight`) and marked tree weights $\mu_t$ (`muMFBT`), agreement with
  `muFBT` on unmarked trees (`muMFBT_toMFBT`), and the multiplicative factorizations eq.
  `(\ref{mumu})` (`muMFBT_rightFactors_unmarked`) and eq. `(\ref{mumu+})`
  (`muMFBT_rightFactors_cmul`).
- **Lemma 8.1** (`\label{lem:muQ}`, `muMFBT_recursion` for eq. `(\ref{mu})` and
  `muMFBT_cmul_recursion` for eq. `(\ref{mu+})`).
- **Proposition 8.1** (`\label{prop:mu=FF}`, `prop_mu_eq_prod_coeff`,
  `prop_mu_eq_prod_coeff_list`, and uniqueness `prop_mu_unique_of_recursion`).
- Explicit weight values for the ten small marked trees $t_1, \ldots, t_{10}$
  (`hamcomb05.tex:1237-1312`).
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators

public section

/-! ## Section 1: Coefficients $L_k = -B_k / k!$ and Recursion `(\ref{F+})` -/

/-- The rational sequence $L_k = -\frac{B_k}{k!}$ for $k \ge 1$ (with $L_0 = 0$), where $B_k$
is the $k$-th Bernoulli number `bernoulli k` ($B_0 = 1$, $B_1 = -1/2$, $B_2 = 1/6$, $B_3 = 0$,
$B_4 = -1/30$). -/
def coeffL : ℕ → ℚ
  | 0 => 0
  | k + 1 => -bernoulli (k + 1) / ((k + 1).factorial : ℚ)

@[simp]
theorem coeffL_zero : coeffL 0 = 0 := by
  rfl

@[simp]
theorem coeffL_succ (k : ℕ) :
    coeffL (k + 1) = -bernoulli (k + 1) / ((k + 1).factorial : ℚ) := by
  rfl

theorem coeffL_one : coeffL 1 = 1 / 2 := by
  rw [coeffL_succ, bernoulli_one, Nat.factorial_one, Nat.cast_one, div_one]
  norm_num

theorem coeffL_two : coeffL 2 = -1 / 12 := by
  rw [coeffL_succ, bernoulli_two, show (2 : ℕ).factorial = 2 from rfl]
  norm_num

theorem coeffL_three : coeffL 3 = 0 := by
  rw [coeffL_succ, show (2 + 1 : ℕ) = 2 * 1 + 1 from rfl,
    bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide : 1 < 2 * 1 + 1)]
  simp

theorem coeffL_four : coeffL 4 = 1 / 720 := by
  rw [coeffL_succ, bernoulli_eq_bernoulli'_of_ne_one (by decide : (4 : ℕ) ≠ 1), bernoulli'_four,
    show (4 : ℕ).factorial = 24 from rfl]
  norm_num

private theorem choose_mul_bernoulli_div_factorial {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n) :
    ((n.choose m : ℚ) * bernoulli m) / (n.factorial : ℚ) =
      -(coeffL m / ((n - m).factorial : ℚ)) := by
  rcases m with _ | m
  · omega
  · have hchoose : (n.factorial : ℚ) =
        (n.choose (m + 1) : ℚ) * ((m + 1).factorial : ℚ) *
          ((n - (m + 1)).factorial : ℚ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hm2).symm
    have hchoose_ne : (n.choose (m + 1) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hm2).ne'
    calc
      ((n.choose (m + 1) : ℚ) * bernoulli (m + 1)) / (n.factorial : ℚ)
          = ((n.choose (m + 1) : ℚ) * bernoulli (m + 1)) /
              ((n.choose (m + 1) : ℚ) * (((m + 1).factorial : ℚ) *
                ((n - (m + 1)).factorial : ℚ))) := by rw [hchoose, mul_assoc]
      _ = bernoulli (m + 1) /
            (((m + 1).factorial : ℚ) * ((n - (m + 1)).factorial : ℚ)) := by
            rw [mul_div_mul_left _ _ hchoose_ne]
      _ = -(coeffL (m + 1) / ((n - (m + 1)).factorial : ℚ)) := by
            rw [coeffL_succ, neg_div, neg_div, neg_neg, div_div]

/-- Equivalent convolution form of eq. `(\ref{F+})`: for all $r \ge 0$,
$\sum_{q=1}^{r+1} \frac{L_q}{(r + 2 - q)!} = \frac{1}{(r + 2)!}$. -/
theorem sum_coeffL_div_factorial (r : ℕ) :
    ∑ q ∈ Finset.Icc 1 (r + 1), coeffL q / ((r + 2 - q).factorial : ℚ) =
      1 / ((r + 2).factorial : ℚ) := by
  have hsum := sum_bernoulli (r + 2)
  have hne1 : r + 2 ≠ 1 := by omega
  rw [ite_eq_right_iff.mpr fun h => absurd h hne1, Finset.sum_range_succ',
    Nat.choose_zero_right, Nat.cast_one, one_mul, bernoulli_zero] at hsum
  have hdiv :
      (∑ k ∈ Finset.range (r + 1), ((r + 2).choose (k + 1) : ℚ) * bernoulli (k + 1)) /
          ((r + 2).factorial : ℚ) +
        1 / ((r + 2).factorial : ℚ) = 0 := by
    rw [← add_div, hsum, zero_div]
  rw [Finset.sum_div] at hdiv
  have hneg :
      ∑ k ∈ Finset.range (r + 1),
          ((r + 2).choose (k + 1) : ℚ) * bernoulli (k + 1) / ((r + 2).factorial : ℚ) =
        -(∑ q ∈ Finset.Icc 1 (r + 1), coeffL q / ((r + 2 - q).factorial : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (· + 1)
      (fun k hk => by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
      (fun a _ b _ hab => by dsimp only at hab; omega)
      (fun q hq => by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hq
        exact ⟨q - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
          by dsimp only; omega⟩)
      (fun k hk => by
        have hk_lt : k < r + 1 := Finset.mem_range.mp hk
        exact choose_mul_bernoulli_div_factorial (by omega) (by omega))
  rw [hneg] at hdiv
  linarith

/-- Recursion for $L_k$ (eq. `(\ref{F+})`, `hamcomb05.tex:1353-1355`):
for all $k \ge 2$,
$$L_k = \frac{1}{(k+1)!} - \sum_{m=1}^{k-1} \frac{L_m}{(k+1-m)!}.$$ -/
theorem coeffL_recursion {k : ℕ} (hk : 2 ≤ k) :
    coeffL k =
      1 / ((k + 1).factorial : ℚ) -
        ∑ m ∈ Finset.Icc 1 (k - 1), coeffL m / ((k + 1 - m).factorial : ℚ) := by
  rcases k with _ | _ | r
  · omega
  · omega
  · have hsum := sum_coeffL_div_factorial (r + 1)
    have hsplit : r + 1 + 1 = r + 2 := by omega
    have hsub : r + 1 + 2 = r + 3 := by omega
    rw [hsplit, hsub, Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 2)] at hsum
    have h1 : r + 3 - (r + 2) = 1 := by omega
    have h2 : r + 2 - 1 = r + 1 := by omega
    have h3 : r + 2 + 1 = r + 3 := by omega
    rw [h1, Nat.factorial_one, Nat.cast_one, div_one] at hsum
    rw [h2, h3]
    linarith

/-! ## Section 2: Block Weights, Marked Tree Weights $\mu_t$, and Factorizations -/

/-- Product of $L$ and $J$ weights for a single tuple $(c_1, \ldots, c_i, c_{i+1})$ in
`backslashCodeM t`: $\bigl(\prod_{r=1}^i L_{c_r}\bigr) J_{c_{i+1}}$. -/
def blockWeight (c : List ℕ) : ℚ :=
  (c.dropLast.map coeffL).prod * coeffJ (c.getLastD 0)

theorem blockWeight_def (c : List ℕ) :
    blockWeight c = (c.dropLast.map coeffL).prod * coeffJ (c.getLastD 0) := by
  rfl

@[simp]
theorem blockWeight_nil : blockWeight [] = 0 := by
  simp [blockWeight, coeffJ_zero]

@[simp]
theorem blockWeight_singleton (k : ℕ) : blockWeight [k] = coeffJ k := by
  simp [blockWeight]

@[simp]
theorem blockWeight_cons_cons (k₁ k₂ : ℕ) (cs : List ℕ) :
    blockWeight (k₁ :: k₂ :: cs) = coeffL k₁ * blockWeight (k₂ :: cs) := by
  have hlast : (k₁ :: k₂ :: cs).getLastD 0 = (k₂ :: cs).getLastD 0 := by
    cases cs <;> simp
  simp only [blockWeight, List.dropLast_cons_cons, List.map_cons, List.prod_cons, mul_assoc, hlast]

theorem blockWeight_cons_of_ne_nil (k : ℕ) {cs : List ℕ} (hcs : cs ≠ []) :
    blockWeight (k :: cs) = coeffL k * blockWeight cs := by
  rcases List.exists_cons_of_ne_nil hcs with ⟨k₂, cs', rfl⟩
  exact blockWeight_cons_cons k k₂ cs'

/-- The rational tree weight $\mu_t$ associated with a marked full binary tree
$t \in \mathcal{T}_s^\circ$ via Proposition 8.1 (`\label{prop:mu=FF}`, eq. `(\ref{mu=FF})`). -/
def muMFBT (t : MFBT) : ℚ :=
  ((backslashCodeM t).map blockWeight).prod

@[simp]
theorem muMFBT_nil : muMFBT .nil = 1 := by
  simp [muMFBT]

@[simp]
theorem muMFBT_tauMFBT : muMFBT tauMFBT = 1 := by
  simp [tauMFBT_def]

/-- For an unmarked tree `t : FBT`, the marked weight `muMFBT t.toMFBT` agrees with `muFBT t`. -/
theorem muMFBT_toMFBT (t : FBT) : muMFBT t.toMFBT = muFBT t := by
  rw [muMFBT, backslashCodeM_toMFBT, List.map_map, muFBT_eq_prod_coeffJ]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  dsimp only [Function.comp_def]
  exact blockWeight_singleton k

private theorem prod_map_flatten_blockWeight (L : List (List (List ℕ))) :
    (L.flatten.map blockWeight).prod = (L.map fun l => (l.map blockWeight).prod).prod := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.flatten_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]

/-- General decomposition of `muMFBT t` along the basic right factorization of `t` via
Lemma 7.2 (`lem_exp_code`). -/
theorem muMFBT_basicRightFactors (t : MFBT) :
    muMFBT t =
      ((basicRightFactorsM t).map fun p => muMFBT p.1).prod *
        blockWeight (rightMarkRuns ((basicRightFactorsM t).map Prod.snd)) := by
  rw [muMFBT, lem_exp_code t, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, prod_map_flatten_blockWeight, List.map_map]
  congr 1

private theorem map_const_false (fs : List MFBT) :
    fs.map (fun _ => false) = List.replicate fs.length false := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp [List.replicate_succ, ih]

private theorem rightMarkRuns_replicate_false (k : ℕ) :
    rightMarkRuns (List.replicate k false) = [k + 1] := by
  induction k with
  | zero => simp
  | succ _ ih => simp only [List.replicate_succ, rightMarkRuns_false, ih, incHead_cons]

private theorem rightMarkRuns_replicate_false_append_true (k : ℕ) (bs : List Bool) :
    rightMarkRuns (List.replicate k false ++ true :: bs) = (k + 1) :: rightMarkRuns bs := by
  induction k with
  | zero => simp
  | succ _ ih =>
    simp only [List.replicate_succ, List.cons_append, rightMarkRuns_false, ih, incHead_cons]

private theorem eq_map_false_of_forall_snd_false {l : List (MFBT × Bool)}
    (hfalse : ∀ p ∈ l, p.2 = false) :
    l = (l.map Prod.fst).map (·, false) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp : p.2 = false := hfalse p (by simp)
    have hl := ih fun q hq => hfalse q (List.mem_cons_of_mem p hq)
    cases p with
    | mk a _ =>
      dsimp only at hp; subst hp
      simp only [List.map_cons]
      exact congrArg ((a, false) :: ·) hl

/-- Multiplicative factorization of $\mu_t$ when the right backslash line of $t$ is unmarked
(eq. `(\ref{mumu})`, `hamcomb05.tex:1317`): for $t = t_k \cdots t_2 \tau$
(`k = fs.length + 1`), $\mu_t = J_k \prod_{j=1}^k \mu_{t_j}$. -/
theorem muMFBT_rightFactors_unmarked (fs : List MFBT) :
    muMFBT (rightProductM (fs.map (·, false)) .nil) =
      coeffJ (fs.length + 1) * (fs.map muMFBT).prod := by
  rw [muMFBT_basicRightFactors]
  simp only [basicRightFactorsM_rightProductM, basicRightFactorsM_nil, List.append_nil,
    List.map_map, Function.comp_def, map_const_false, rightMarkRuns_replicate_false,
    blockWeight_singleton]
  rw [mul_comm]

/-- Basic right factorization form of eq. `(\ref{mumu})` for any tree `t : MFBT` whose right
backslash line has no $\circ$-marks. -/
theorem muMFBT_basicRightFactors_unmarked (t : MFBT)
    (hfalse : ∀ p ∈ basicRightFactorsM t, p.2 = false) :
    muMFBT t =
      coeffJ (rightBackslashLenM t) * ((basicRightFactorsM t).map fun p => muMFBT p.1).prod := by
  set fs := (basicRightFactorsM t).map Prod.fst
  have hbf : basicRightFactorsM t = fs.map (·, false) := eq_map_false_of_forall_snd_false hfalse
  have ht : t = rightProductM (fs.map (·, false)) .nil := by
    rw [← hbf, rightProductM_basicRightFactorsM]
  have hlen : fs.length + 1 = rightBackslashLenM t := by
    have h1 := lem_right_length t
    simpa [fs] using h1
  have hrhs : ((basicRightFactorsM t).map fun p => muMFBT p.1) = fs.map muMFBT := by
    rw [hbf, List.map_map]; rfl
  rw [hrhs]
  conv_lhs => rw [ht, muMFBT_rightFactors_unmarked, hlen]

/-- Multiplicative factorization of $\mu_t$ when the right factorization ends with a $\circ$-product
(eq. `(\ref{mumu+})`, `hamcomb05.tex:1348`): for $t = t_k \cdots t_1 \circ t_0$
($k = \mathrm{fs.length} + 1 \ge 1$), $\mu_t = L_k \mu_{t_k} \cdots \mu_{t_1} \mu_{t_0}$. -/
theorem muMFBT_rightFactors_cmul (fs : List MFBT) (t₁ t₀ : MFBT) :
    muMFBT (rightProductM (fs.map (·, false) ++ [(t₁, true)]) t₀) =
      coeffL (fs.length + 1) * (fs.map muMFBT).prod * muMFBT t₁ * muMFBT t₀ := by
  rw [muMFBT_basicRightFactors]
  simp only [basicRightFactorsM_rightProductM, List.append_assoc, List.singleton_append,
    List.map_append, List.map_cons, List.prod_append, List.prod_cons, List.map_map,
    Function.comp_def, map_const_false, rightMarkRuns_replicate_false_append_true]
  rw [blockWeight_cons_of_ne_nil (fs.length + 1) (rightMarkRuns_ne_nil _),
    muMFBT_basicRightFactors t₀]
  ring

/-! ## Section 3: Lemma 8.1 -/

/-- **Lemma 8.1 (eq. `(\ref{mu})`, `hamcomb05.tex:1167-1177`)**:
for any $t \in \mathcal{T}^\circ$ whose right backslash line is $\circ$-free with
$k = \mathrm{rightBackslashLenM}\ t \ge 2$,
$$\mu_t = \frac{\mu_{t_k} \cdots \mu_{t_1}}{(k-1)!}
  - \sum_{m=1}^{k-1} \frac{\mu_{t_k} \cdots \mu_{t_{m+1}} \mu_{\hat t_m}}{(k+1-m)!},
\qquad \hat t_m = t_m \cdots t_1.$$ -/
theorem muMFBT_recursion (t : MFBT)
    (hfalse : ∀ p ∈ basicRightFactorsM t, p.2 = false)
    (hk : 2 ≤ rightBackslashLenM t) :
    muMFBT t =
      ((basicRightFactorsM t).map fun p => muMFBT p.1).prod /
          ((rightBackslashLenM t - 1).factorial : ℚ) -
        ∑ m ∈ Finset.Icc 1 (rightBackslashLenM t - 1),
          (((basicRightFactorsM t).take (rightBackslashLenM t - m)).map
            fun p => muMFBT p.1).prod *
            muMFBT (rightProductM
              ((basicRightFactorsM t).drop (rightBackslashLenM t - m)) .nil) /
              ((rightBackslashLenM t + 1 - m).factorial : ℚ) := by
  set k := rightBackslashLenM t
  have hlen : (basicRightFactorsM t).length = k - 1 := by
    have := lem_right_length t; omega
  rw [muMFBT_basicRightFactors_unmarked t hfalse, coeffJ_recursion hk, sub_mul,
    div_mul_eq_mul_div, one_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_le : m ≤ k - 1 := (Finset.mem_Icc.mp hm).2
  set tHat := rightProductM ((basicRightFactorsM t).drop (k - m)) .nil
  have hbf_tHat : basicRightFactorsM tHat = (basicRightFactorsM t).drop (k - m) := by simp [tHat]
  have hfalse_tHat : ∀ p ∈ basicRightFactorsM tHat, p.2 = false := fun p hp =>
    hfalse p (List.mem_of_mem_drop (hbf_tHat ▸ hp))
  have hlen_tHat : rightBackslashLenM tHat = m := by
    have h1 := lem_right_length tHat
    rw [hbf_tHat, List.length_drop, hlen] at h1; omega
  rw [muMFBT_basicRightFactors_unmarked tHat hfalse_tHat, hlen_tHat, hbf_tHat]
  have hprod :
      (((basicRightFactorsM t).take (k - m)).map fun p => muMFBT p.1).prod *
          (coeffJ m *
            (((basicRightFactorsM t).drop (k - m)).map fun p => muMFBT p.1).prod) =
        coeffJ m * ((basicRightFactorsM t).map fun p => muMFBT p.1).prod := by
    rw [mul_left_comm, ← List.prod_append, ← List.map_append, List.take_append_drop]
  rw [hprod, div_mul_eq_mul_div]

/-- **Lemma 8.1 (eq. `(\ref{mu+})`, `hamcomb05.tex:1179-1187`)**:
for any $t = t_k \cdots t_1 \circ t_0$ ($k = \mathrm{fs.length} + 1 \ge 1$) with a marked
product at the end of the ordinary right-factor prefix,
$$\mu_t = \frac{\mu_{t_k} \cdots \mu_{t_1} \mu_{t_0}}{(k+1)!}
  - \sum_{m=1}^{k-1} \frac{\mu_{t_k} \cdots \mu_{t_{m+1}} \mu_{\hat t_m}}{(k+1-m)!},
\qquad \hat t_m = t_m \cdots t_1 \circ t_0.$$ -/
theorem muMFBT_cmul_recursion (fs : List MFBT) (t₁ t₀ : MFBT) :
    let k := fs.length + 1
    muMFBT (rightProductM (fs.map (·, false) ++ [(t₁, true)]) t₀) =
      ((fs.map muMFBT).prod * muMFBT t₁ * muMFBT t₀) / ((k + 1).factorial : ℚ) -
        ∑ m ∈ Finset.Icc 1 (k - 1),
          (((fs.take (k - m)).map muMFBT).prod *
            muMFBT (rightProductM (((fs.drop (k - m)).map (·, false)) ++ [(t₁, true)]) t₀)) /
              ((k + 1 - m).factorial : ℚ) := by
  intro k
  cases fs with
  | nil =>
    rw [muMFBT_rightFactors_cmul [] t₁ t₀]
    have hk1 : k = 1 := by rfl
    have hIcc : Finset.Icc 1 (k - 1) = ∅ := by rw [hk1]; decide
    have hfac : ((k + 1).factorial : ℚ) = 2 := by rw [hk1]; norm_num [Nat.factorial]
    simp only [hIcc, Finset.sum_empty, sub_zero, List.length_nil, Nat.zero_add, List.map_nil,
      List.prod_nil, mul_one, one_mul, coeffL_one, hfac]
    ring
  | cons a fs' =>
    have hk2 : 2 ≤ k := by simp only [k, List.length_cons]; omega
    have hk_eq : (a :: fs').length + 1 = k := by rfl
    rw [muMFBT_rightFactors_cmul (a :: fs') t₁ t₀, hk_eq, coeffL_recursion hk2]
    set P : ℚ := ((a :: fs').map muMFBT).prod * muMFBT t₁ * muMFBT t₀
    have hmul : (1 / ((k + 1).factorial : ℚ) -
        ∑ m ∈ Finset.Icc 1 (k - 1), coeffL m / ((k + 1 - m).factorial : ℚ)) *
        ((a :: fs').map muMFBT).prod * muMFBT t₁ * muMFBT t₀ =
        P / ((k + 1).factorial : ℚ) -
          ∑ m ∈ Finset.Icc 1 (k - 1), coeffL m * P / ((k + 1 - m).factorial : ℚ) := by
      have hP : (1 / ((k + 1).factorial : ℚ) -
          ∑ m ∈ Finset.Icc 1 (k - 1), coeffL m / ((k + 1 - m).factorial : ℚ)) *
          ((a :: fs').map muMFBT).prod * muMFBT t₁ * muMFBT t₀ =
          (1 / ((k + 1).factorial : ℚ) -
            ∑ m ∈ Finset.Icc 1 (k - 1), coeffL m / ((k + 1 - m).factorial : ℚ)) * P := by
        simp only [P]; ring
      rw [hP, sub_mul, div_mul_eq_mul_div, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [div_mul_eq_mul_div]
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : m ≤ k - 1 := (Finset.mem_Icc.mp hm).2
    have hdrop_len : ((a :: fs').drop (k - m)).length + 1 = m := by
      have hlen : (a :: fs').length = fs'.length + 1 := rfl
      rw [List.length_drop]
      dsimp only [k]
      rw [hlen]
      omega
    rw [muMFBT_rightFactors_cmul ((a :: fs').drop (k - m)) t₁ t₀, hdrop_len]
    have hprod :
        (((a :: fs').take (k - m)).map muMFBT).prod *
          (coeffL m * (((a :: fs').drop (k - m)).map muMFBT).prod * muMFBT t₁ * muMFBT t₀) =
        coeffL m * P := by
      have htake_drop :
          (((a :: fs').take (k - m)).map muMFBT).prod *
            (((a :: fs').drop (k - m)).map muMFBT).prod = ((a :: fs').map muMFBT).prod := by
        rw [← List.prod_append, ← List.map_append, List.take_append_drop]
      simp only [P]
      calc
        (((a :: fs').take (k - m)).map muMFBT).prod *
            (coeffL m * (((a :: fs').drop (k - m)).map muMFBT).prod * muMFBT t₁ * muMFBT t₀)
            = coeffL m *
                ((((a :: fs').take (k - m)).map muMFBT).prod *
                  (((a :: fs').drop (k - m)).map muMFBT).prod) *
                muMFBT t₁ * muMFBT t₀ := by ring
        _ = coeffL m * (((a :: fs').map muMFBT).prod * muMFBT t₁ * muMFBT t₀) := by
              rw [htake_drop]; ring
    rw [hprod]

/-! ## Section 4: Proposition 8.1 -/

private theorem getLast_eq_getLastD_zero : ∀ (c : List ℕ) (hc : c ≠ []),
    c.getLast hc = c.getLastD 0
  | [], hc => absurd rfl hc
  | [_], _ => by simp
  | _ :: y :: cs, _ => by
    rw [List.getLast_cons (List.cons_ne_nil y cs),
      getLast_eq_getLastD_zero (y :: cs) (List.cons_ne_nil y cs)]
    cases cs <;> rfl

/-- **Proposition 8.1 (`\label{prop:mu=FF}`, eq. `(\ref{mu=FF})`, `hamcomb05.tex:1373-1389`)**:
for any $t \in \mathcal{T}^\circ$, $\mu_t = \prod_{c \in b(t)} \mathrm{blockWeight}(c)$. -/
theorem prop_mu_eq_prod_coeff (t : MFBT) :
    muMFBT t = ((backslashCodeM t).map blockWeight).prod := by
  rfl

/-- Explicit factor form of Proposition 8.1 (`\label{prop:mu=FF}`, eq. `(\ref{mu=FF})`):
$$\mu_t = \prod_{c \in b(t)} \left(\prod_{r=1}^{|c|-1} L_{c_r}\right) J_{c_{|c|}}.$$ -/
theorem prop_mu_eq_prod_coeff_list (t : MFBT) :
    muMFBT t =
      ((backslashCodeM t).attach.map fun c =>
        (c.1.dropLast.map coeffL).prod *
          coeffJ (c.1.getLast (all_ne_nil_backslashCodeM t c.1 c.2))).prod := by
  rw [prop_mu_eq_prod_coeff]
  congr 1
  conv_lhs => rw [← List.attach_map_subtype_val (l := backslashCodeM t), List.map_map]
  refine List.map_congr_left fun c _ => ?_
  dsimp only [Function.comp_def]
  rw [blockWeight_def, getLast_eq_getLastD_zero c.1 (all_ne_nil_backslashCodeM t c.1 c.2)]

private theorem sum_numLeaves_basicRightFactorsM (w : MFBT) :
    ((basicRightFactorsM w).map fun p => p.1.numLeaves).sum + 1 = w.numLeaves := by
  induction w with
  | nil => simp
  | node _ _ _ _ ihr =>
    simp only [basicRightFactorsM_node, List.map_cons, List.sum_cons, BinaryTree.numLeaves]; omega

private theorem numLeaves_rightProductM (fs : List (MFBT × Bool)) (base : MFBT) :
    (rightProductM fs base).numLeaves =
      (fs.map fun p => p.1.numLeaves).sum + base.numLeaves := by
  induction fs with
  | nil => simp
  | cons _ _ ih =>
    simp only [rightProductM_cons, BinaryTree.numLeaves, List.map_cons, List.sum_cons, ih]; omega

private theorem numLeaves_rightProductM_cmul (fs : List MFBT) (t₁ t₀ : MFBT) :
    (rightProductM (fs.map (·, false) ++ [(t₁, true)]) t₀).numLeaves =
      (fs.map BinaryTree.numLeaves).sum + t₁.numLeaves + t₀.numLeaves := by
  rw [numLeaves_rightProductM, List.map_append, List.sum_append, List.map_map,
    List.map_singleton, List.sum_singleton]
  have hmap : (fs.map ((fun p : MFBT × Bool => p.1.numLeaves) ∘ (·, false))) =
      fs.map BinaryTree.numLeaves := List.map_congr_left fun _ _ => rfl
  rw [hmap]

private theorem exists_cmul_split_of_not_forall_false (t : MFBT)
    (h : ¬ ∀ p ∈ basicRightFactorsM t, p.2 = false) :
    ∃ (fs : List MFBT) (t₁ t₀ : MFBT),
      t = rightProductM (fs.map (·, false) ++ [(t₁, true)]) t₀ := by
  induction t with
  | nil => exfalso; exact h fun p hp => by simp at hp
  | node b a r _ ihr =>
    cases b with
    | true => exact ⟨[], a, r, by simp⟩
    | false =>
      have hr : ¬ ∀ p ∈ basicRightFactorsM r, p.2 = false := by
        intro hall; apply h; intro p hp
        simp only [basicRightFactorsM_node, List.mem_cons] at hp
        rcases hp with rfl | hp
        · rfl
        · exact hall p hp
      rcases ihr hr with ⟨fs, t₁, t₀, hEq⟩
      exact ⟨a :: fs, t₁, t₀, by
        simp only [List.map_cons, List.cons_append, rightProductM_cons, ← hEq]⟩

private theorem numLeaves_drop_basicRightFactorsM_lt (b : Bool) (a r : MFBT) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ rightBackslashLenM (.node b a r) - 1) :
    (rightProductM ((basicRightFactorsM (.node b a r)).drop
      (rightBackslashLenM (.node b a r) - m)) .nil).numLeaves <
      (BinaryTree.node b a r).numLeaves := by
  have hlen : (basicRightFactorsM (.node b a r)).length =
      rightBackslashLenM (.node b a r) - 1 := by
    have := lem_right_length (.node b a r); omega
  have htake_ne : (basicRightFactorsM (.node b a r)).take
      (rightBackslashLenM (.node b a r) - m) ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_take, hlen, List.length_nil] at this; omega
  rcases List.exists_cons_of_ne_nil htake_ne with ⟨p₀, _, hp₀⟩
  have hpos_take : 1 ≤ (((basicRightFactorsM (.node b a r)).take
      (rightBackslashLenM (.node b a r) - m)).map fun p => p.1.numLeaves).sum := by
    rw [hp₀]; simp only [List.map_cons, List.sum_cons]
    have := p₀.1.numLeaves_pos; omega
  have hsplit := congrArg (fun l => (l.map fun p : MFBT × Bool => p.1.numLeaves).sum)
    (List.take_append_drop (rightBackslashLenM (.node b a r) - m)
      (basicRightFactorsM (.node b a r)))
  rw [List.map_append, List.sum_append] at hsplit
  have htot := sum_numLeaves_basicRightFactorsM (.node b a r)
  rw [numLeaves_rightProductM, BinaryTree.numLeaves]; omega

private theorem numLeaves_drop_cmul_lt (fs : List MFBT) (t₁ t₀ : MFBT) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ fs.length) :
    (rightProductM (((fs.drop (fs.length + 1 - m)).map (·, false)) ++ [(t₁, true)]) t₀).numLeaves <
      (rightProductM (fs.map (·, false) ++ [(t₁, true)]) t₀).numLeaves := by
  have htake_ne : fs.take (fs.length + 1 - m) ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_take, List.length_nil] at this; omega
  rcases List.exists_cons_of_ne_nil htake_ne with ⟨v₀, _, hv₀⟩
  have hpos_take : 1 ≤ ((fs.take (fs.length + 1 - m)).map BinaryTree.numLeaves).sum := by
    rw [hv₀]; simp only [List.map_cons, List.sum_cons]; have := v₀.numLeaves_pos; omega
  have hsplit_sum := congrArg (fun l => (l.map BinaryTree.numLeaves).sum)
    (List.take_append_drop (fs.length + 1 - m) fs)
  rw [List.map_append, List.sum_append] at hsplit_sum
  rw [numLeaves_rightProductM_cmul, numLeaves_rightProductM_cmul]; omega

/-- **Proposition 8.1 (`\label{prop:mu=FF}`, uniqueness from Lemma 8.1 recursions)**:
any rational weight function $\mu : \mathcal{T}^\circ \to \mathbb{Q}$ with $\mu(\tau) = 1$
satisfying both eq. `(\ref{mu})` (on trees with $\circ$-free right backslash line and $k \ge 2$)
and eq. `(\ref{mu+})` (for all right-factor decompositions $t_k \cdots t_1 \circ t_0$) equals
$\mu_t = \prod_{c \in b(t)} \mathrm{blockWeight}(c)$. -/
theorem prop_mu_unique_of_recursion (μ : MFBT → ℚ) (hleaf : μ .nil = 1)
    (hrec : ∀ t : MFBT, (∀ p ∈ basicRightFactorsM t, p.2 = false) →
      2 ≤ rightBackslashLenM t →
      μ t =
        ((basicRightFactorsM t).map fun p => μ p.1).prod /
            ((rightBackslashLenM t - 1).factorial : ℚ) -
          ∑ m ∈ Finset.Icc 1 (rightBackslashLenM t - 1),
            (((basicRightFactorsM t).take (rightBackslashLenM t - m)).map
              fun p => μ p.1).prod *
              μ (rightProductM
                ((basicRightFactorsM t).drop (rightBackslashLenM t - m)) .nil) /
                ((rightBackslashLenM t + 1 - m).factorial : ℚ))
    (hrec_cmul : ∀ (fs : List MFBT) (t₁ t₀ : MFBT),
      let k := fs.length + 1
      μ (rightProductM (fs.map (·, false) ++ [(t₁, true)]) t₀) =
        ((fs.map μ).prod * μ t₁ * μ t₀) / ((k + 1).factorial : ℚ) -
          ∑ m ∈ Finset.Icc 1 (k - 1),
            (((fs.take (k - m)).map μ).prod *
              μ (rightProductM (((fs.drop (k - m)).map (·, false)) ++ [(t₁, true)]) t₀)) /
                ((k + 1 - m).factorial : ℚ)) :
    ∀ t : MFBT, μ t = ((backslashCodeM t).map blockWeight).prod := by
  intro t
  suffices h : ∀ n : ℕ, ∀ u : MFBT, u.numLeaves = n → μ u = muMFBT u from
    h t.numLeaves t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    cases u with
    | nil => simp [hleaf]
    | node b a r =>
      by_cases hfalse : ∀ p ∈ basicRightFactorsM (.node b a r), p.2 = false
      · have hk : 2 ≤ rightBackslashLenM (.node b a r) := by
          simpa [rightBackslashLenM_node] using rightBackslashLenM_pos r
        have hfactor_lt : ∀ p ∈ basicRightFactorsM (.node b a r), p.1.numLeaves < n := by
          have hsum := sum_numLeaves_basicRightFactorsM (.node b a r)
          intro p hp
          have hle : p.1.numLeaves ≤
              ((basicRightFactorsM (.node b a r)).map fun q => q.1.numLeaves).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
          omega
        have hmap_eq : (basicRightFactorsM (.node b a r)).map (fun p => μ p.1) =
            (basicRightFactorsM (.node b a r)).map (fun p => muMFBT p.1) :=
          List.map_congr_left fun p hp => ih p.1.numLeaves (hfactor_lt p hp) p.1 rfl
        rw [hrec (.node b a r) hfalse hk, muMFBT_recursion (.node b a r) hfalse hk, hmap_eq]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have htake_eq :
            ((basicRightFactorsM (.node b a r)).take
              (rightBackslashLenM (.node b a r) - m)).map (fun p => μ p.1) =
            ((basicRightFactorsM (.node b a r)).take
              (rightBackslashLenM (.node b a r) - m)).map (fun p => muMFBT p.1) :=
          List.map_congr_left fun p hp =>
            ih p.1.numLeaves (hfactor_lt p (List.mem_of_mem_take hp)) p.1 rfl
        have hdrop_lt := numLeaves_drop_basicRightFactorsM_lt b a r
          (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
        rw [hu] at hdrop_lt
        rw [htake_eq, ih _ hdrop_lt _ rfl]
      · rcases exists_cmul_split_of_not_forall_false (.node b a r) hfalse with
          ⟨fs, t₁, t₀, hsplit⟩
        rw [hsplit] at hu ⊢
        have htot : (fs.map BinaryTree.numLeaves).sum + t₁.numLeaves + t₀.numLeaves = n := by
          rw [← hu, numLeaves_rightProductM_cmul]
        have ht₁_lt : t₁.numLeaves < n := by have := t₀.numLeaves_pos; omega
        have ht₀_lt : t₀.numLeaves < n := by have := t₁.numLeaves_pos; omega
        have hfs_lt : ∀ v ∈ fs, v.numLeaves < n := by
          intro v hv
          have hle : v.numLeaves ≤ (fs.map BinaryTree.numLeaves).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)
          have := t₁.numLeaves_pos; have := t₀.numLeaves_pos; omega
        have hfs_eq : fs.map μ = fs.map muMFBT :=
          List.map_congr_left fun v hv => ih v.numLeaves (hfs_lt v hv) v rfl
        rw [hrec_cmul fs t₁ t₀, muMFBT_cmul_recursion fs t₁ t₀, hfs_eq,
          ih t₁.numLeaves ht₁_lt t₁ rfl, ih t₀.numLeaves ht₀_lt t₀ rfl]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have htake_eq : (fs.take (fs.length + 1 - m)).map μ =
            (fs.take (fs.length + 1 - m)).map muMFBT :=
          List.map_congr_left fun v hv =>
            ih v.numLeaves (hfs_lt v (List.mem_of_mem_take hv)) v rfl
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm2 : m ≤ fs.length := by have := (Finset.mem_Icc.mp hm).2; omega
        have hdrop_lt := numLeaves_drop_cmul_lt fs t₁ t₀ hm1 hm2
        rw [hu] at hdrop_lt
        rw [htake_eq, ih _ hdrop_lt _ rfl]

/-! ## Section 5: Explicit Weights for Small Marked Trees $t_1, \ldots, t_{10}$ -/

/-- Small marked tree $t_1 = \tau \tau$ (`hamcomb05.tex:1237-1241`). -/
def muExampleTree1 : MFBT := mulMFBT tauMFBT tauMFBT

/-- Small marked tree $t_2 = \tau \circ \tau$ (`hamcomb05.tex:1242-1247`). -/
def muExampleTree2 : MFBT := cmulMFBT tauMFBT tauMFBT

/-- Small marked tree $t_3 = \tau(\tau\tau)$ (`hamcomb05.tex:1250-1255`). -/
def muExampleTree3 : MFBT := mulMFBT tauMFBT (mulMFBT tauMFBT tauMFBT)

/-- Small marked tree $t_4 = \tau(\tau \circ \tau)$ (`hamcomb05.tex:1256-1262`). -/
def muExampleTree4 : MFBT := mulMFBT tauMFBT (cmulMFBT tauMFBT tauMFBT)

/-- Small marked tree $t_5 = \tau \circ (\tau\tau)$ (`hamcomb05.tex:1263-1269`). -/
def muExampleTree5 : MFBT := cmulMFBT tauMFBT (mulMFBT tauMFBT tauMFBT)

/-- Small marked tree $t_6 = \tau \circ (\tau \circ \tau)$ (`hamcomb05.tex:1270-1277`). -/
def muExampleTree6 : MFBT := cmulMFBT tauMFBT (cmulMFBT tauMFBT tauMFBT)

/-- Small marked tree $t_7 = (\tau\tau)\tau$ (`hamcomb05.tex:1278-1283`). -/
def muExampleTree7 : MFBT := mulMFBT (mulMFBT tauMFBT tauMFBT) tauMFBT

/-- Small marked tree $t_8 = (\tau \circ \tau)\tau$ (`hamcomb05.tex:1284-1290`). -/
def muExampleTree8 : MFBT := mulMFBT (cmulMFBT tauMFBT tauMFBT) tauMFBT

/-- Small marked tree $t_9 = (\tau\tau) \circ \tau$ (`hamcomb05.tex:1291-1297`). -/
def muExampleTree9 : MFBT := cmulMFBT (mulMFBT tauMFBT tauMFBT) tauMFBT

/-- Small marked tree $t_{10} = (\tau \circ \tau) \circ \tau$ (`hamcomb05.tex:1298-1305`). -/
def muExampleTree10 : MFBT := cmulMFBT (cmulMFBT tauMFBT tauMFBT) tauMFBT

private theorem muMFBT_mul_tau_right (a : MFBT) :
    muMFBT (mulMFBT a tauMFBT) = coeffJ 2 * muMFBT a := by
  have h : mulMFBT a tauMFBT = rightProductM ([a].map (·, false)) .nil := by
    simp only [mulMFBT_apply, List.map_cons, List.map_nil, rightProductM_cons, rightProductM_nil,
      tauMFBT_def]
  rw [h, muMFBT_rightFactors_unmarked, show ([a] : List MFBT).length + 1 = 2 from rfl]
  simp

private theorem muMFBT_cmul (a b : MFBT) :
    muMFBT (cmulMFBT a b) = coeffL 1 * muMFBT a * muMFBT b := by
  have h : cmulMFBT a b = rightProductM (([] : List MFBT).map (·, false) ++ [(a, true)]) b := by
    simp only [cmulMFBT_apply, List.map_nil, List.nil_append, rightProductM_cons,
      rightProductM_nil]
  rw [h, muMFBT_rightFactors_cmul, show ([] : List MFBT).length + 1 = 1 from rfl]
  simp

theorem muMFBT_muExampleTree1 : muMFBT muExampleTree1 = 1 / 2 := by
  rw [muExampleTree1, muMFBT_mul_tau_right, coeffJ_two, muMFBT_tauMFBT, mul_one]

theorem muMFBT_muExampleTree2 : muMFBT muExampleTree2 = 1 / 2 := by
  rw [muExampleTree2, muMFBT_cmul, coeffL_one, muMFBT_tauMFBT, mul_one, mul_one]

theorem muMFBT_muExampleTree3 : muMFBT muExampleTree3 = 1 / 12 := by
  have h : muExampleTree3 = rightProductM ([tauMFBT, tauMFBT].map (·, false)) .nil := by
    simp only [muExampleTree3, mulMFBT_apply, List.map_cons, List.map_nil, rightProductM_cons,
      rightProductM_nil, tauMFBT_def]
  rw [h, muMFBT_rightFactors_unmarked,
    show ([tauMFBT, tauMFBT] : List MFBT).length + 1 = 3 from rfl, coeffJ_three]
  simp

theorem muMFBT_muExampleTree4 : muMFBT muExampleTree4 = -1 / 12 := by
  have h : muExampleTree4 =
      rightProductM ([tauMFBT].map (·, false) ++ [(tauMFBT, true)]) tauMFBT := by
    simp only [muExampleTree4, mulMFBT_apply, cmulMFBT_apply, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, rightProductM_cons, rightProductM_nil]
  rw [h, muMFBT_rightFactors_cmul, show ([tauMFBT] : List MFBT).length + 1 = 2 from rfl,
    coeffL_two]
  simp

theorem muMFBT_muExampleTree5 : muMFBT muExampleTree5 = 1 / 4 := by
  rw [muExampleTree5, muMFBT_cmul, coeffL_one, muMFBT_tauMFBT, mul_one]
  change (1 / 2 : ℚ) * muMFBT muExampleTree1 = 1 / 4
  rw [muMFBT_muExampleTree1]; norm_num

theorem muMFBT_muExampleTree6 : muMFBT muExampleTree6 = 1 / 4 := by
  rw [muExampleTree6, muMFBT_cmul, coeffL_one, muMFBT_tauMFBT, mul_one]
  change (1 / 2 : ℚ) * muMFBT muExampleTree2 = 1 / 4
  rw [muMFBT_muExampleTree2]; norm_num

theorem muMFBT_muExampleTree7 : muMFBT muExampleTree7 = 1 / 4 := by
  rw [muExampleTree7, muMFBT_mul_tau_right, coeffJ_two]
  change (1 / 2 : ℚ) * muMFBT muExampleTree1 = 1 / 4
  rw [muMFBT_muExampleTree1]; norm_num

theorem muMFBT_muExampleTree8 : muMFBT muExampleTree8 = 1 / 4 := by
  rw [muExampleTree8, muMFBT_mul_tau_right, coeffJ_two]
  change (1 / 2 : ℚ) * muMFBT muExampleTree2 = 1 / 4
  rw [muMFBT_muExampleTree2]; norm_num

theorem muMFBT_muExampleTree9 : muMFBT muExampleTree9 = 1 / 4 := by
  rw [muExampleTree9, muMFBT_cmul, coeffL_one, muMFBT_tauMFBT, mul_one]
  change (1 / 2 : ℚ) * muMFBT muExampleTree1 = 1 / 4
  rw [muMFBT_muExampleTree1]; norm_num

theorem muMFBT_muExampleTree10 : muMFBT muExampleTree10 = 1 / 4 := by
  rw [muExampleTree10, muMFBT_cmul, coeffL_one, muMFBT_tauMFBT, mul_one]
  change (1 / 2 : ℚ) * muMFBT muExampleTree2 = 1 / 4
  rw [muMFBT_muExampleTree2]; norm_num

end

end Papers.arxiv_2605_02839
